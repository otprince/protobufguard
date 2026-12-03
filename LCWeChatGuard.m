// LCWeChatGuard.m — 微信 / LiveContainer 崩溃循环修复补丁
//
// 根因（实测自 Matrix 崩溃报告 WeChat-report-*.json）：
//   划掉后台 → 微信 terminate → 主线程在 owl::v9::looper::join()
//   等 udr::download_callback::thread，卡 2.234s
//   → Matrix Block Monitor（阈值 2000ms）判定主线程卡死
//   → KSCrash reportUserException(... terminateProgram:YES) → SIGABRT
//   → CrashState.json 写 "crashedLastLaunch": true
//   → 下次启动 SafeMode.dat 计数 +1 并主动退出，三次后进修复
//
// 重要：owl 的 C++ 符号 没有进导出表（trie 里查不到），
//       只能用 dlsym 之外的办法：读 __LINKEDIT 符号表 + ASLR slide 定位。
//
// 编译：
//   clang -dynamiclib -arch arm64 -miphoneos-version-min=15.0 -fobjc-arc \
//         -framework Foundation -o LCWeChatGuard.dylib LCWeChatGuard.m
//   ldid -S LCWeChatGuard.dylib
//
// 安装：LiveContainer 沙盒 /Documents/Tweaks/wechat/LCWeChatGuard.dylib

#import <Foundation/Foundation.h>
#import <objc/runtime.h>
#import <dlfcn.h>
#import <mach/mach.h>
#import <mach/vm_map.h>
#import <mach-o/dyld.h>
#import <mach-o/nlist.h>
#import <mach-o/loader.h>
#import <libkern/OSCacheControl.h>
#import <unistd.h>
#import <pthread.h>
#import <string.h>

// ========================= 日志 =========================

static NSString *gLogPath = nil;
static pthread_mutex_t gLogLock = PTHREAD_MUTEX_INITIALIZER;

static void LCWLog(NSString *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    NSString *msg = [[NSString alloc] initWithFormat:fmt arguments:ap];
    va_end(ap);
    NSLog(@"[LCWeChatGuard] %@", msg);

    if (!gLogPath) {
        NSString *docs = [NSSearchPathForDirectoriesInDomains(NSDocumentDirectory, NSUserDomainMask, YES) firstObject];
        if (docs) gLogPath = [docs stringByAppendingPathComponent:@"lcguard.log"];
    }
    if (!gLogPath) return;

    pthread_mutex_lock(&gLogLock);
    NSString *line = [NSString stringWithFormat:@"%.3f %@\n", [[NSDate date] timeIntervalSince1970], msg];
    NSFileHandle *fh = [NSFileHandle fileHandleForWritingAtPath:gLogPath];
    if (!fh) {
        [line writeToFile:gLogPath atomically:YES encoding:NSUTF8StringEncoding error:nil];
    } else {
        @try {
            [fh seekToEndOfFile];
            [fh writeData:[line dataUsingEncoding:NSUTF8StringEncoding]];
            [fh closeFile];
        } @catch (NSException *e) { (void)e; }
    }
    pthread_mutex_unlock(&gLogLock);
}

// ========================= arm64 内联打桩 =========================

static BOOL LCWPatchBranch(void *target, void *replacement) {
    if (!target || !replacement) return NO;
    size_t gs = (size_t)getpagesize();
    vm_address_t page = (vm_address_t)target & ~(vm_address_t)(gs - 1);
    kern_return_t kr = vm_protect(mach_task_self(), page, gs * 2, false,
                                  VM_PROT_READ | VM_PROT_WRITE | VM_PROT_EXECUTE | VM_PROT_COPY);
    if (kr != KERN_SUCCESS) {
        LCWLog(@"vm_protect 失败 kr=%d target=%p", kr, target);
        return NO;
    }
    uint32_t *p = (uint32_t *)target;
    p[0] = 0x58000050;             // ldr x16, #8
    p[1] = 0xD61F0200;             // br  x16
    *(uint64_t *)&p[2] = (uint64_t)replacement;
    sys_icache_invalidate(target, 16);
    __builtin___clear_cache((char *)target, (char *)target + 16);
    return YES;
}

// ========================= 在已加载镜像里按名字查符号 =========================
// owl 的符号没导出，dlsym 找不到，只能在 __LINKEDIT 的符号表里查

static const struct mach_header_64 *gOwlHdr = NULL;
static intptr_t gOwlSlide = 0;

static BOOL LCWLocateOwl(void) {
    uint32_t cnt = _dyld_image_count();
    for (uint32_t i = 0; i < cnt; i++) {
        const char *name = _dyld_get_image_name(i);
        if (!name) continue;
        if (strstr(name, "owl") && strstr(name, "framework")) {
            const struct mach_header *h = _dyld_get_image_header(i);
            if (h && h->magic == MH_MAGIC_64) {
                gOwlHdr = (const struct mach_header_64 *)h;
                gOwlSlide = _dyld_get_image_vmaddr_slide(i);
                LCWLog(@"找到 owl 镜像: %s slide=0x%lx", name, (long)gOwlSlide);
                return YES;
            }
        }
    }
    return NO;
}

static void *LCWLookupInOwl(const char *symName) {
    if (!gOwlHdr) return NULL;

    uint32_t symoff = 0, nsyms = 0, stroff = 0, strsize = 0;
    uint64_t link_vmaddr = 0, link_fileoff = 0;
    BOOL haveSym = NO, haveLink = NO;

    const uint8_t *lc = (const uint8_t *)(gOwlHdr + 1);
    for (uint32_t i = 0; i < gOwlHdr->ncmds; i++) {
        const struct load_command *cmd = (const struct load_command *)lc;
        if (cmd->cmd == LC_SYMTAB) {
            const struct symtab_command *sc = (const struct symtab_command *)lc;
            symoff = sc->symoff; nsyms = sc->nsyms;
            stroff = sc->stroff; strsize = sc->strsize;
            haveSym = YES;
        } else if (cmd->cmd == LC_SEGMENT_64) {
            const struct segment_command_64 *sg = (const struct segment_command_64 *)lc;
            if (strcmp(sg->segname, "__LINKEDIT") == 0) {
                link_vmaddr = sg->vmaddr; link_fileoff = sg->fileoff;
                haveLink = YES;
            }
        }
        lc += cmd->cmdsize;
    }
    if (!haveSym || !haveLink || nsyms == 0) return NULL;

    // __LINKEDIT 在内存中的起点 = slide + vmaddr - fileoff
    uintptr_t linkBase = (uintptr_t)(gOwlSlide + (intptr_t)link_vmaddr - (intptr_t)link_fileoff);
    const struct nlist_64 *nl = (const struct nlist_64 *)(linkBase + symoff);
    const char *strs = (const char *)(linkBase + stroff);

    for (uint32_t i = 0; i < nsyms; i++) {
        uint32_t strx = nl[i].n_un.n_strx;
        if (strx == 0 || strx >= strsize) continue;
        if (nl[i].n_type & N_STAB) continue;
        if (strcmp(strs + strx, symName) != 0) continue;
        if ((nl[i].n_type & N_TYPE) != N_SECT) continue;
        return (void *)((uintptr_t)gOwlSlide + nl[i].n_value);
    }
    return NULL;
}

// ========================= [A] owl looper::join 限时 =========================

static volatile int gJoinHooked = 0;
static volatile int gJoinCount = 0;

static void lcw_join_stub(void *self) {
    int n = __sync_add_and_fetch((int *)&gJoinCount, 1);
    if (n <= 20) LCWLog(@"[A] 拦截 owl::looper::join (#%d)，不等线程结束", n);
    usleep(30000);            // 30ms 让对端收尾，之后强制返回
}

static void *LCWHookThread(void *arg) {
    (void)arg;
    for (int i = 0; i < 600; i++) {          // 最多轮询 60s，等 owl 加载
        if (gJoinHooked) return NULL;

        if (!gOwlHdr && !LCWLocateOwl()) { usleep(100000); continue; }

        if (!gJoinHooked) {
            void *joinFn = LCWLookupInOwl("__ZN3owl2v96looper4joinEv");
            if (!joinFn) joinFn = LCWLookupInOwl("__ZN3owl2v96looper13quit_and_joinEv");
            if (joinFn && LCWPatchBranch(joinFn, (void *)lcw_join_stub)) {
                gJoinHooked = 1;
                LCWLog(@"[A] 已给 owl::looper::join (%p) 打上限时返回", joinFn);
                return NULL;
            }
            if (joinFn) LCWLog(@"[A] 找到符号 %p 但打桩失败", joinFn);
        }
        usleep(100000);
    }
    LCWLog(@"[A] 60 秒内未能给 join 打桩（符号=%p）", LCWLookupInOwl("__ZN3owl2v96looper4joinEv"));
    return NULL;
}

// ========================= [B] INVocabulary entitlement 兜底 =========================

static id lcw_nil_sharedVocabulary(id self, SEL _cmd) { return nil; }
static id lcw_nil_init(id self, SEL _cmd) { return nil; }

static void LCWPatchINVocabulary(void) {
    Class cls = NSClassFromString(@"INVocabulary");
    if (!cls) { LCWLog(@"[B] 未找到 INVocabulary，跳过"); return; }
    Method m = class_getClassMethod(cls, @selector(sharedVocabulary));
    if (m) { method_setImplementation(m, (IMP)lcw_nil_sharedVocabulary); LCWLog(@"[B] +sharedVocabulary → nil"); }
    Method im = class_getInstanceMethod(cls, @selector(init));
    if (im) { method_setImplementation(im, (IMP)lcw_nil_init); LCWLog(@"[B] -init → nil"); }
}

// ========================= [C] CrashState.json 复位 =========================

static void LCWResetCrashState(void) {
    NSString *docs = [NSSearchPathForDirectoriesInDomains(NSDocumentDirectory, NSUserDomainMask, YES) firstObject];
    if (!docs) return;
    NSString *container = [docs stringByDeletingLastPathComponent];
    NSString *path = [container stringByAppendingPathComponent:
                      @"Library/Caches/Matrix/CrashBlock/WeChat/Data/CrashState.json"];
    if (![[NSFileManager defaultManager] fileExistsAtPath:path]) {
        LCWLog(@"[C] 未找到 CrashState.json，跳过");
        return;
    }
    NSData *old = [NSData dataWithContentsOfFile:path];
    NSMutableDictionary *dict = nil;
    if (old) {
        id o = [NSJSONSerialization JSONObjectWithData:old options:NSJSONReadingMutableContainers error:nil];
        if ([o isKindOfClass:[NSMutableDictionary class]]) dict = o;
    }
    if (!dict) { LCWLog(@"[C] CrashState.json 解析失败，跳过"); return; }

    BOOL wasCrashed = [dict[@"crashedLastLaunch"] boolValue];
    dict[@"crashedLastLaunch"] = @NO;
    dict[@"launchesSinceLastCrash"] = @0;
    dict[@"sessionsSinceLastCrash"] = @0;
    dict[@"activeDurationSinceLastCrash"] = @0;
    dict[@"backgroundDurationSinceLastCrash"] = @0;

    NSData *nd = [NSJSONSerialization dataWithJSONObject:dict options:NSJSONWritingPrettyPrinted error:nil];
    if (nd && [nd writeToFile:path atomically:YES])
        LCWLog(@"[C] CrashState.json 已复位（原 crashedLastLaunch=%s）", wasCrashed ? "true" : "false");
    else
        LCWLog(@"[C] CrashState.json 写入失败");
}

// ========================= 入口 =========================

__attribute__((constructor))
static void LCWInit(void) {
    LCWLog(@"===== LCWeChatGuard 载入 pid=%d =====", getpid());
    LCWResetCrashState();
    LCWPatchINVocabulary();

    pthread_t th;
    if (pthread_create(&th, NULL, LCWHookThread, NULL) == 0) pthread_detach(th);
    LCWLog(@"初始化完成");
}
