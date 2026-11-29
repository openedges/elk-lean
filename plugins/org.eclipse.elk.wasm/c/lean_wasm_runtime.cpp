/*
 * Runtime glue for the WebAssembly build (org.eclipse.elk.wasm):
 *
 * 1. LEAN_MIMALLOC on top of emscripten's `-sMALLOC=mimalloc` (mimalloc 3.x):
 *    Mirrors Lean's `src/runtime/mimalloc.cpp`, caching the default `mi_theap_t` in `lean_g_tls`
 *    and routing small-object allocations through `lean_alloc_small_object_core` ->
 *    `mi_theap_malloc_small`. Compared to the non-`LEAN_MIMALLOC` fallback (`lean.h`), this drops
 *    the 8-byte size prefix on every small Lean object and collapses every inline constructor
 *    allocation site (`lean_inc_heartbeat` + `malloc(sz + 8)` + OOM check + size store + `m_cs_sz`
 *    store) to a single call.
 *
 * 2. C / C++ ABI bridges for LTO (`-flto=thin` / `-flto`) without patching Lean 4.35.0 sources:
 *    - `lean_byte_array_copy_slice`: Lean's C codegen declares parameter 6 (`exact : Bool`) as
 *      `uint8_t` (LLVM `i8`), because the function is not declared in `lean.h`, while Lean's
 *      `src/runtime/object.cpp` defines it in C++ with `bool exact` (LLVM `i1`). Under LTO,
 *      LLVM InstCombine treats the `i8` vs `i1` signature mismatch on direct calls as UB and
 *      replaces call sites (`HyperedgeCrossingsCounter_markNodes`, `Elk_Json_Parser_pushChar`, ...)
 *      with `unreachable`. `object.cpp` is compiled with
 *      `-Dlean_byte_array_copy_slice=lean_byte_array_copy_slice_cpp_bool` and this wrapper exposes
 *      the `uint8_t` signature expected by generated C.
 *    - `lean_io_create_tempfile` / `lean_io_create_tempdir`: Lean 4.35.0 erases the `RealWorld`
 *      token in `Init/System/IO.c` (0-argument call), while `src/runtime/io.cpp` still defines
 *      them with a 1-argument `lean_object *` parameter. `io.cpp` is compiled with `-D...=..._w`
 *      and these wrappers expose the 0-argument signature, eliminating `wasm-ld` signature
 *      mismatch warnings as well.
 *
 * SPDX-License-Identifier: EPL-2.0 OR GPL-3.0-or-later
 */
#include <stdint.h>
#include <lean/lean.h>
#include "runtime/alloc_tls.h"

extern "C" const mi_theap_t _mi_theap_empty;

/* Single-threaded build (no `-pthread`): `__thread` lowers to a plain linear-memory global. */
extern "C" __thread lean_runtime_tls lean_g_tls = { 0, (mi_theap_t *)&_mi_theap_empty };

extern "C" void lean_mi_theap_cache_init(void) {
    lean_g_tls.mi_theap_default = mi_theap_get_default();
}

extern "C" LEAN_EXPORT LEAN_ATTR_MALLOC lean_object * lean_alloc_small_object_core(unsigned sz) {
    lean_runtime_tls * tls = &lean_g_tls;
    tls->heartbeat++;
    void * mem = mi_theap_malloc_small(tls->mi_theap_default, sz);
    if (LEAN_UNLIKELY(mem == NULL)) lean_internal_panic_out_of_memory();
    lean_object * o = (lean_object *)mem;
    o->m_cs_sz = sz;
    return o;
}

extern "C" lean_object * lean_byte_array_copy_slice_cpp_bool(
    b_lean_obj_arg src, lean_obj_arg o_src_off, lean_obj_arg dest,
    lean_obj_arg o_dest_off, lean_obj_arg o_len, bool exact);
extern "C" lean_object * lean_io_create_tempfile_w(lean_object * w);
extern "C" lean_object * lean_io_create_tempdir_w(lean_object * w);

extern "C" LEAN_EXPORT lean_object * lean_byte_array_copy_slice(
    b_lean_obj_arg src, lean_obj_arg o_src_off, lean_obj_arg dest,
    lean_obj_arg o_dest_off, lean_obj_arg o_len, uint8_t exact) {
    return lean_byte_array_copy_slice_cpp_bool(src, o_src_off, dest, o_dest_off, o_len, exact != 0);
}

extern "C" LEAN_EXPORT lean_object * lean_io_create_tempfile(void) {
    return lean_io_create_tempfile_w(lean_box(0));
}

extern "C" LEAN_EXPORT lean_object * lean_io_create_tempdir(void) {
    return lean_io_create_tempdir_w(lean_box(0));
}
