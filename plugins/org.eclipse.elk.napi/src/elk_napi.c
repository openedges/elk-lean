/*
 * elk-lean Node.js native addon (org.eclipse.elk.napi), port of elk-rs
 * plugins/org.eclipse.elk.napi/src/lib.rs over the plain C API of org.eclipse.elk.ffi
 * (include/elk_lean.h). Written against the Node-API C interface only (no C++ wrapper).
 *
 * Exports (all synchronous, elk-rs names and semantics):
 *   layout_json(graphJson: string, optionsJson: string, threads?: number) -> string
 *       (threads: elk-lean addition, the cap of the parallel sibling layout for this call; omitted
 *       = the process default, 1 = sequential; the result does not depend on it)
 *   known_layout_algorithms() -> string
 *   known_layout_options() -> string
 *   known_layout_categories() -> string
 *   convert_elkt(elkt: string, flags?: number) -> string   (elk-lean addition: ELK Text -> ELK
 *       JSON like `elk convert`; flags = ELK_LEAN_CONVERT_* bits of elk_lean.h, default 0)
 * An engine error is thrown as a JavaScript `Error(message)` (napi::Error::from_reason).
 *
 * Threading: the module is context aware, so worker_threads may load it. elk_lean_init runs
 * once per process, on the thread that loads the addon first. Any other thread registers
 * itself with the Lean runtime (elk_lean_thread_init) before its first call and unregisters
 * when its Node environment is torn down. Every engine call holds one process-wide mutex
 * because the layout engine keeps process-global registries. The engine is initialised with
 * elk_lean_init_threads(0): the Lean task manager runs and one call may lay out independent
 * sibling sub-graphs on Lean worker threads (ELK_LEAN_THREADS or min(hardware threads, 8)); those
 * are Lean's own threads, the JS thread that made the call waits for them inside the call.
 *
 * SPDX-License-Identifier: EPL-2.0 OR GPL-3.0-or-later
 */
/* glibc hides sigaction, sigaltstack and the other POSIX/XSI declarations under -std=c11 unless
 * a feature macro asks for them (macOS and the BSDs expose them regardless) */
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif
#define NAPI_VERSION 8
#include <node_api.h>

#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#else
#include <pthread.h>
#include <signal.h>
#endif
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "elk_lean.h"

#ifdef _WIN32
/* Dynamic Node-API symbol resolution on Windows: avoids linking node.lib / delay-load hooks and
 * works regardless of whether the host binary is node.exe, electron.exe, bun.exe or deno.exe. */
typedef napi_status (NAPI_CDECL *pfn_napi_add_env_cleanup_hook)(napi_env, napi_cleanup_hook, void *);
typedef napi_status (NAPI_CDECL *pfn_napi_create_string_utf8)(napi_env, const char *, size_t, napi_value *);
typedef napi_status (NAPI_CDECL *pfn_napi_define_properties)(napi_env, napi_value, size_t,
                                                              const napi_property_descriptor *);
typedef napi_status (NAPI_CDECL *pfn_napi_get_cb_info)(napi_env, napi_callback_info, size_t *,
                                                       napi_value *, napi_value *, void **);
typedef napi_status (NAPI_CDECL *pfn_napi_get_undefined)(napi_env, napi_value *);
typedef napi_status (NAPI_CDECL *pfn_napi_get_value_double)(napi_env, napi_value, double *);
typedef napi_status (NAPI_CDECL *pfn_napi_get_value_int32)(napi_env, napi_value, int32_t *);
typedef napi_status (NAPI_CDECL *pfn_napi_get_value_string_utf8)(napi_env, napi_value, char *,
                                                                 size_t, size_t *);
typedef napi_status (NAPI_CDECL *pfn_napi_set_named_property)(napi_env, napi_value, const char *,
                                                              napi_value);
typedef napi_status (NAPI_CDECL *pfn_napi_throw_error)(napi_env, const char *, const char *);
typedef napi_status (NAPI_CDECL *pfn_napi_throw_type_error)(napi_env, const char *, const char *);
typedef napi_status (NAPI_CDECL *pfn_napi_typeof)(napi_env, napi_value, napi_valuetype *);

static pfn_napi_add_env_cleanup_hook elk_napi_add_env_cleanup_hook;
static pfn_napi_create_string_utf8 elk_napi_create_string_utf8;
static pfn_napi_define_properties elk_napi_define_properties;
static pfn_napi_get_cb_info elk_napi_get_cb_info;
static pfn_napi_get_undefined elk_napi_get_undefined;
static pfn_napi_get_value_double elk_napi_get_value_double;
static pfn_napi_get_value_int32 elk_napi_get_value_int32;
static pfn_napi_get_value_string_utf8 elk_napi_get_value_string_utf8;
static pfn_napi_set_named_property elk_napi_set_named_property;
static pfn_napi_throw_error elk_napi_throw_error;
static pfn_napi_throw_type_error elk_napi_throw_type_error;
static pfn_napi_typeof elk_napi_typeof;

static int g_napi_resolved = 0;

static FARPROC lookup_napi_sym(const char *name) {
    HMODULE mods[3];
    mods[0] = GetModuleHandleW(NULL);
    mods[1] = GetModuleHandleA("node.dll");
    mods[2] = GetModuleHandleA("libnode.dll");
    for (size_t i = 0; i < 3; i++) {
        if (mods[i] != NULL) {
            FARPROC p = GetProcAddress(mods[i], name);
            if (p != NULL) {
                return p;
            }
        }
    }
    return NULL;
}

static int resolve_napi_symbols_locked(void) {
    if (g_napi_resolved != 0) {
        return g_napi_resolved == 1 ? 0 : -1;
    }
#define ELK_LOAD_NAPI(sym)                                      \
    do {                                                        \
        FARPROC p_ = lookup_napi_sym(#sym);                     \
        if (p_ == NULL) {                                       \
            g_napi_resolved = -1;                               \
            return -1;                                          \
        }                                                       \
        memcpy(&elk_##sym, &p_, sizeof elk_##sym);              \
    } while (0)
    ELK_LOAD_NAPI(napi_add_env_cleanup_hook);
    ELK_LOAD_NAPI(napi_create_string_utf8);
    ELK_LOAD_NAPI(napi_define_properties);
    ELK_LOAD_NAPI(napi_get_cb_info);
    ELK_LOAD_NAPI(napi_get_undefined);
    ELK_LOAD_NAPI(napi_get_value_double);
    ELK_LOAD_NAPI(napi_get_value_int32);
    ELK_LOAD_NAPI(napi_get_value_string_utf8);
    ELK_LOAD_NAPI(napi_set_named_property);
    ELK_LOAD_NAPI(napi_throw_error);
    ELK_LOAD_NAPI(napi_throw_type_error);
    ELK_LOAD_NAPI(napi_typeof);
#undef ELK_LOAD_NAPI
    g_napi_resolved = 1;
    return 0;
}

#define napi_add_env_cleanup_hook elk_napi_add_env_cleanup_hook
#define napi_create_string_utf8 elk_napi_create_string_utf8
#define napi_define_properties elk_napi_define_properties
#define napi_get_cb_info elk_napi_get_cb_info
#define napi_get_undefined elk_napi_get_undefined
#define napi_get_value_double elk_napi_get_value_double
#define napi_get_value_int32 elk_napi_get_value_int32
#define napi_get_value_string_utf8 elk_napi_get_value_string_utf8
#define napi_set_named_property elk_napi_set_named_property
#define napi_throw_error elk_napi_throw_error
#define napi_throw_type_error elk_napi_throw_type_error
#define napi_typeof elk_napi_typeof

static SRWLOCK g_lock = SRWLOCK_INIT;
static DWORD g_init_thread;
#define LOCK() AcquireSRWLockExclusive(&g_lock)
#define UNLOCK() ReleaseSRWLockExclusive(&g_lock)
#define THREAD_SELF() GetCurrentThreadId()
#define THREAD_EQUAL(a, b) ((a) == (b))
#else
/* Serialises elk_lean_init and every engine call across all threads. */
static pthread_mutex_t g_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_t g_init_thread;
#define LOCK() pthread_mutex_lock(&g_lock)
#define UNLOCK() pthread_mutex_unlock(&g_lock)
#define THREAD_SELF() pthread_self()
#define THREAD_EQUAL(a, b) pthread_equal((a), (b))
#endif

static int g_init_state = 0; /* 0: not attempted, 1: ready, -1: failed (guarded by g_lock) */
/* 1 when the calling thread is registered with the Lean runtime (init thread or after
 * elk_lean_thread_init). */
static _Thread_local int t_registered = 0;

#ifdef _WIN32
/* On Windows, Lean registers a vectored exception handler that only handles
 * EXCEPTION_STACK_OVERFLOW and returns EXCEPTION_CONTINUE_SEARCH otherwise, so V8's SEH handlers
 * stay intact. */
typedef struct {
    int unused;
} saved_signals;
static void save_signals(saved_signals *s) { (void)s; }
static void restore_signals(const saved_signals *s) { (void)s; }
#else
/* The Lean runtime installs its own SIGSEGV/SIGBUS handlers (stack overflow detection) while
 * initialising; Node.js/V8 rely on theirs (WebAssembly trap handling), so they are restored. */
static const int k_saved_signals[] = {SIGSEGV, SIGBUS};
#define K_SAVED_SIGNALS (sizeof k_saved_signals / sizeof k_saved_signals[0])

typedef struct {
    struct sigaction actions[K_SAVED_SIGNALS];
} saved_signals;

static void save_signals(saved_signals *s) {
    for (size_t i = 0; i < K_SAVED_SIGNALS; i++) {
        sigaction(k_saved_signals[i], NULL, &s->actions[i]);
    }
}

static void restore_signals(const saved_signals *s) {
    for (size_t i = 0; i < K_SAVED_SIGNALS; i++) {
        sigaction(k_saved_signals[i], &s->actions[i], NULL);
    }
}
#endif

/* Runs elk_lean_init once per process; must hold g_lock. */
static int ensure_engine_locked(void) {
    if (g_init_state == 0) {
        saved_signals saved;
        save_signals(&saved);
        int rc = elk_lean_init_threads(0);
        restore_signals(&saved);
        g_init_state = rc == 0 ? 1 : -1;
        if (rc == 0) {
            g_init_thread = THREAD_SELF();
            t_registered = 1;
        }
    }
    return g_init_state == 1 ? 0 : -1;
}

/* Registers the calling thread with the Lean runtime on first use; must hold g_lock. */
static void ensure_thread_locked(void) {
    if (!t_registered) {
        saved_signals saved;
        save_signals(&saved);
        elk_lean_thread_init();
        restore_signals(&saved);
        t_registered = 1;
    }
}

/* Environment teardown of a worker thread: unregister it from the Lean runtime. */
static void env_cleanup(void *arg) {
    (void)arg;
    LOCK();
    if (t_registered && g_init_state == 1 && !THREAD_EQUAL(THREAD_SELF(), g_init_thread)) {
        elk_lean_thread_finalize();
        t_registered = 0;
    }
    UNLOCK();
}

/* Converts a C string result into a JS string, or throws it as an Error; frees `out`. */
static napi_value finish(napi_env env, char *out, int is_error) {
    napi_value result = NULL;
    if (out == NULL) {
        napi_throw_error(env, NULL, "elk-lean: out of memory");
        return NULL;
    }
    if (is_error) {
        napi_throw_error(env, NULL, out);
    } else if (napi_create_string_utf8(env, out, NAPI_AUTO_LENGTH, &result) != napi_ok) {
        napi_throw_error(env, NULL, "elk-lean: cannot create the result string");
        result = NULL;
    }
    elk_lean_free(out);
    return result;
}

/* Copies a JS string argument into a malloc'd UTF-8 buffer; throws a TypeError otherwise.
 * When `optional` is set, undefined/null become "". */
static char *get_string_arg(napi_env env, napi_value value, const char *name, int optional) {
    napi_valuetype type;
    if (napi_typeof(env, value, &type) != napi_ok) {
        napi_throw_error(env, NULL, "elk-lean: cannot inspect argument");
        return NULL;
    }
    if (optional && (type == napi_undefined || type == napi_null)) {
        char *empty = (char *)malloc(1);
        if (empty != NULL) {
            empty[0] = 0;
        }
        return empty;
    }
    if (type != napi_string) {
        char msg[128];
        snprintf(msg, sizeof msg, "elk-lean: argument '%s' must be a string", name);
        napi_throw_type_error(env, NULL, msg);
        return NULL;
    }
    size_t len = 0;
    if (napi_get_value_string_utf8(env, value, NULL, 0, &len) != napi_ok) {
        napi_throw_error(env, NULL, "elk-lean: cannot read string argument");
        return NULL;
    }
    char *buf = (char *)malloc(len + 1);
    if (buf == NULL) {
        napi_throw_error(env, NULL, "elk-lean: out of memory");
        return NULL;
    }
    if (napi_get_value_string_utf8(env, value, buf, len + 1, &len) != napi_ok) {
        free(buf);
        napi_throw_error(env, NULL, "elk-lean: cannot read string argument");
        return NULL;
    }
    return buf;
}

typedef char *(*metadata_fn)(int *is_error);

/* Runs one metadata query under the engine lock. */
static napi_value call_metadata(napi_env env, metadata_fn fn) {
    int is_error = 1;
    char *out;
    LOCK();
    if (ensure_engine_locked() != 0) {
        UNLOCK();
        napi_throw_error(env, NULL, "elk-lean: engine initialisation failed");
        return NULL;
    }
    ensure_thread_locked();
    out = fn(&is_error);
    UNLOCK();
    return finish(env, out, is_error);
}

/* layout_json(graphJson, optionsJson, threads?): elk-rs layout_api::layout_json; `threads`
 * (elk-lean) is the per-call cap of the parallel sibling layout (a positive integer). */
static napi_value js_layout_json(napi_env env, napi_callback_info info) {
    size_t argc = 3;
    napi_value argv[3];
    if (napi_get_cb_info(env, info, &argc, argv, NULL, NULL) != napi_ok) {
        napi_throw_error(env, NULL, "elk-lean: cannot read arguments");
        return NULL;
    }
    napi_value undef;
    napi_get_undefined(env, &undef);
    int32_t threads = 0;
    if (argc > 2) {
        napi_valuetype type;
        if (napi_typeof(env, argv[2], &type) != napi_ok) {
            napi_throw_error(env, NULL, "elk-lean: cannot inspect argument");
            return NULL;
        }
        if (type == napi_number) {
            double v = 0;
            napi_get_value_double(env, argv[2], &v);
            if (!(v >= 1 && v <= 4096) || v != (double)(int32_t)v) {
                napi_throw_type_error(env, NULL, "elk-lean: argument 'threads' must be a positive integer");
                return NULL;
            }
            threads = (int32_t)v;
        } else if (type != napi_undefined && type != napi_null) {
            napi_throw_type_error(env, NULL, "elk-lean: argument 'threads' must be a positive integer");
            return NULL;
        }
    }
    char *graph = get_string_arg(env, argc > 0 ? argv[0] : undef, "graphJson", 0);
    if (graph == NULL) {
        return NULL;
    }
    char *options = get_string_arg(env, argc > 1 ? argv[1] : undef, "optionsJson", 1);
    if (options == NULL) {
        free(graph);
        return NULL;
    }
    int is_error = 1;
    char *out;
    LOCK();
    if (ensure_engine_locked() != 0) {
        UNLOCK();
        free(graph);
        free(options);
        napi_throw_error(env, NULL, "elk-lean: engine initialisation failed");
        return NULL;
    }
    ensure_thread_locked();
    out = threads > 0 ? elk_lean_layout_json_object_threads(graph, options, threads, &is_error)
                      : elk_lean_layout_json_object(graph, options, &is_error);
    UNLOCK();
    free(graph);
    free(options);
    return finish(env, out, is_error);
}

/* convert_elkt(elkt, flags = 0): elk_lean_convert_elkt_flags (ELK Text -> ELK JSON). */
static napi_value js_convert_elkt(napi_env env, napi_callback_info info) {
    size_t argc = 2;
    napi_value argv[2];
    if (napi_get_cb_info(env, info, &argc, argv, NULL, NULL) != napi_ok) {
        napi_throw_error(env, NULL, "elk-lean: cannot read arguments");
        return NULL;
    }
    napi_value undef;
    napi_get_undefined(env, &undef);
    int32_t flags = 0;
    if (argc > 1) {
        napi_valuetype type;
        if (napi_typeof(env, argv[1], &type) != napi_ok) {
            napi_throw_error(env, NULL, "elk-lean: cannot inspect argument");
            return NULL;
        }
        if (type == napi_number) {
            napi_get_value_int32(env, argv[1], &flags);
        } else if (type != napi_undefined && type != napi_null) {
            napi_throw_type_error(env, NULL, "elk-lean: argument 'flags' must be a number");
            return NULL;
        }
    }
    char *text = get_string_arg(env, argc > 0 ? argv[0] : undef, "elkt", 0);
    if (text == NULL) {
        return NULL;
    }
    int is_error = 1;
    char *out;
    LOCK();
    if (ensure_engine_locked() != 0) {
        UNLOCK();
        free(text);
        napi_throw_error(env, NULL, "elk-lean: engine initialisation failed");
        return NULL;
    }
    ensure_thread_locked();
    out = elk_lean_convert_elkt_flags(text, (int)flags, &is_error);
    UNLOCK();
    free(text);
    return finish(env, out, is_error);
}

static napi_value js_known_layout_algorithms(napi_env env, napi_callback_info info) {
    (void)info;
    return call_metadata(env, elk_lean_known_layout_algorithms);
}

static napi_value js_known_layout_options(napi_env env, napi_callback_info info) {
    (void)info;
    return call_metadata(env, elk_lean_known_layout_options);
}

static napi_value js_known_layout_categories(napi_env env, napi_callback_info info) {
    (void)info;
    return call_metadata(env, elk_lean_known_layout_categories);
}

NAPI_MODULE_INIT(/* napi_env env, napi_value exports */) {
    LOCK();
#ifdef _WIN32
    if (resolve_napi_symbols_locked() != 0) {
        UNLOCK();
        return NULL;
    }
#endif
    int rc = ensure_engine_locked();
    int is_init_thread = rc == 0 && THREAD_EQUAL(THREAD_SELF(), g_init_thread);
    UNLOCK();
    if (rc != 0) {
        napi_throw_error(env, NULL,
                         "elk-lean: elk_lean_init() failed (see stderr for the module error)");
        return NULL;
    }
    if (!is_init_thread) {
        napi_add_env_cleanup_hook(env, env_cleanup, NULL);
    }
    napi_property_descriptor props[] = {
        {"layout_json", NULL, js_layout_json, NULL, NULL, NULL, napi_enumerable, NULL},
        {"known_layout_algorithms", NULL, js_known_layout_algorithms, NULL, NULL, NULL,
         napi_enumerable, NULL},
        {"known_layout_options", NULL, js_known_layout_options, NULL, NULL, NULL,
         napi_enumerable, NULL},
        {"known_layout_categories", NULL, js_known_layout_categories, NULL, NULL, NULL,
         napi_enumerable, NULL},
        {"convert_elkt", NULL, js_convert_elkt, NULL, NULL, NULL, napi_enumerable, NULL},
    };
    napi_value version;
    if (napi_define_properties(env, exports, sizeof props / sizeof props[0], props) != napi_ok ||
        napi_create_string_utf8(env, elk_lean_version(), NAPI_AUTO_LENGTH, &version) != napi_ok ||
        napi_set_named_property(env, exports, "version", version) != napi_ok) {
        napi_throw_error(env, NULL, "elk-lean: cannot define the module exports");
        return NULL;
    }
    return exports;
}
