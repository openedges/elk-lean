#!/bin/sh
# Builds the elk-lean C library for embedding hosts (NAPI addon, WASM, others):
#   .lake/build/ffi/libelklean.a   every Elk.* module object + C shims + include/elk_lean.h glue
#   .lake/build/ffi/include/elk_lean.h
#   .lake/build/ffi/smoke          native smoke test (tests/ffi/smoke.c)
#   .lake/build/ffi/ldflags        extra linker flags (Lean runtime libraries) for hosts
#   .lake/build/ffi/ld             the link driver those flags are for (`cc`; Linux no-GMP: `c++`)
#   .lake/build/ffi/runtime        `gmp` (toolchain libleanrt.a + libgmp.a) or `nogmp`
#   .lake/build/ffi/libleanrt_nogmp.a   (ELK_NO_GMP=1 only) the Lean runtime the ldflags refer to
# usage: sh scripts/build_ffi.sh [--check]   (--check: compare the smoke output with `elk layout`)
# env: ELK_NO_GMP=1  link the Lean runtime rebuilt without GMP (scripts/build_runtime_nogmp.sh,
#                    docs/gmp-licensing.md) instead of the toolchain's -lleanrt -lgmp; libelklean.a
#                    itself is the same in both modes, only ldflags (and the smoke binary) change.
set -eu
IS_WIN=0
case "$(uname -s)" in MINGW*|MSYS*|CYGWIN*) IS_WIN=1 ;; esac
to_host_path() {
  if [ "$IS_WIN" = 1 ]; then cygpath -m "$1"; else printf '%s\n' "$1"; fi
}
HERE=$(to_host_path "$(cd "$(dirname "$0")/.." && pwd)")
cd "$HERE"
export PATH="$HOME/.elan/bin:$PATH"
if [ "$IS_WIN" = 1 ] && ! command -v clang++ >/dev/null 2>&1 && [ -d /c/msys64/clang64/bin ]; then
  export PATH="/c/msys64/clang64/bin:$PATH"
fi
LEAN_PREFIX=$(to_host_path "$(lean --print-prefix)")
OUT="$HERE/.lake/build/ffi"
mkdir -p "$OUT/include" "$OUT/obj"
if [ "$IS_WIN" = 1 ]; then
  EXE=".exe"
  CC_TOOL=${CC:-clang}
  AR_TOOL=${AR:-$(command -v llvm-ar 2>/dev/null || command -v ar)}
  NM_TOOL=${NM:-$(command -v llvm-nm 2>/dev/null || command -v nm)}
  PIC_FLAG=""
else
  EXE=""
  CC_TOOL=${CC:-cc}
  AR_TOOL=${AR:-ar}
  NM_TOOL=${NM:-nm}
  PIC_FLAG="-fPIC"
fi
# `elk` links every Elk.* module; `ElkFfi:static` adds the objects of Elk.Ffi itself
lake build elk ElkFfi:static >/dev/null
cp plugins/org.eclipse.elk.ffi/include/elk_lean.h "$OUT/include/"
CFLAGS="-O3 -DNDEBUG $PIC_FLAG -std=c11 -I $LEAN_PREFIX/include -I plugins/org.eclipse.elk.ffi/include"
# shellcheck disable=SC2086
"$CC_TOOL" $CFLAGS -c plugins/org.eclipse.elk.ffi/c/elk_lean.c -o "$OUT/obj/elk_lean.o"
if [ "$IS_WIN" = 1 ]; then OBJ_GLOB='*.c.o.noexport'; else OBJ_GLOB='*.c.o.export'; fi
find .lake/build/ir/Elk -name "$OBJ_GLOB" | LC_ALL=C sort > "$OUT/objects.txt"
[ -s "$OUT/objects.txt" ] || { echo "error: no Lean objects matching $OBJ_GLOB under .lake/build/ir/Elk" >&2; exit 1; }
echo "$HERE/.lake/build/c/elk_core_ffi.o" >> "$OUT/objects.txt"
echo "$OUT/obj/elk_lean.o" >> "$OUT/objects.txt"
rm -f "$OUT/libelklean.a"
if [ "$IS_WIN" = 1 ]; then
  # Windows CreateProcess has a 32 KB argv limit; llvm-ar reads object paths from @objects.txt
  "$AR_TOOL" rcs "$OUT/libelklean.a" "@$OUT/objects.txt"
else
  # shellcheck disable=SC2046
  "$AR_TOOL" rcs "$OUT/libelklean.a" $(cat "$OUT/objects.txt")
fi
if [ "${ELK_NO_GMP:-0}" = 1 ]; then
  sh scripts/build_runtime_nogmp.sh
  RUNTIME=nogmp
  # next to libelklean.a, so that the directory is a self-contained C library bundle
  cp .lake/build/runtime-nogmp/lib/libleanrt_nogmp.a "$OUT/"
  LEANRT="-L$OUT -lleanrt_nogmp"
  GMP=""
else
  RUNTIME=gmp
  rm -f "$OUT/libleanrt_nogmp.a"
  LEANRT="-lleanrt"
  GMP="-lgmp"
fi
# Linux: the C++ runtime is linked with the system C++ driver (`c++`), libstdc++ and libgcc static
# so that a host needs nothing beyond glibc; the toolchain's libleanrt.a (GMP mode) is built with
# the toolchain's libc++, so that mode links it with the toolchain's static libc++ instead.
# Windows (MSYS2 clang64): static libc++/libc++abi/libunwind/libpthread + System32 import libs.
SMOKE_EXTRA=""
case "$(uname -s)" in
  Darwin) LD=cc; LDFLAGS="-L$LEAN_PREFIX/lib/lean -L$LEAN_PREFIX/lib -lInit -lStd $LEANRT $GMP -luv -lc++ -Wl,-dead_strip" ;;
  MINGW*|MSYS*|CYGWIN*)
    LD=${CXX_LD:-clang++}
    WIN_ICU="$LEAN_PREFIX/lib/libicu.a"
    [ -f "$WIN_ICU" ] || WIN_ICU="-licu"
    WIN_SYS_LIBS="-lpsapi -liphlpapi -luserenv -lws2_32 -ldbghelp -lole32 -lbcrypt $WIN_ICU -lcrypt32 -lgdi32 -ladvapi32 -lshell32 -luser32 -lkernel32 -lm"
    if [ "$RUNTIME" = nogmp ]; then
      LDFLAGS="-fuse-ld=lld -L$LEAN_PREFIX/lib/lean -Wl,--start-group -lInit -lStd $OUT/libleanrt_nogmp.a -Wl,--end-group $LEAN_PREFIX/lib/libuv.a -Wl,-Bstatic -lc++ -lc++abi -lunwind -lpthread -Wl,-Bdynamic $WIN_SYS_LIBS -Wl,--gc-sections"
    else
      LDFLAGS="-fuse-ld=lld -L$LEAN_PREFIX/lib/lean -L$LEAN_PREFIX/lib -Wl,--start-group -lInit -lStd -lleanrt -Wl,--end-group -Wl,-Bstatic -lgmp -luv -lc++ -lc++abi -lunwind -lpthread -Wl,-Bdynamic $WIN_SYS_LIBS -Wl,--gc-sections"
    fi
    SMOKE_EXTRA="-Wl,--stack,104857600"
    ;;
  *)
    if [ "$RUNTIME" = nogmp ]; then
      LD=${CXX_LD:-c++}; CXXLIBS="-static-libstdc++ -static-libgcc"
    else
      LD=cc; CXXLIBS="-Wl,-Bstatic -lc++ -lc++abi -lunwind -Wl,-Bdynamic"
    fi
    LDFLAGS="-L$LEAN_PREFIX/lib/lean -L$LEAN_PREFIX/lib -Wl,--start-group -lInit -lStd $LEANRT -Wl,--end-group $GMP -luv -lm -lpthread -ldl $CXXLIBS -Wl,--gc-sections" ;;
esac
LDFLAGS=$(echo "$LDFLAGS" | tr -s ' ')
echo "$LDFLAGS" > "$OUT/ldflags"
echo "$LD" > "$OUT/ld"
echo "$RUNTIME" > "$OUT/runtime"
# shellcheck disable=SC2086
"$CC_TOOL" $CFLAGS -c tests/ffi/smoke.c -o "$OUT/obj/smoke.o"
# shellcheck disable=SC2086
$LD "$OUT/obj/smoke.o" "$OUT/libelklean.a" $LDFLAGS $SMOKE_EXTRA -o "$OUT/smoke$EXE"
echo "built $OUT/libelklean.a ($(wc -l < "$OUT/objects.txt" | tr -d ' ') objects), $OUT/smoke$EXE (Lean runtime: $RUNTIME)"
if [ "$RUNTIME" = nogmp ] && "$NM_TOOL" "$OUT/smoke$EXE" 2>/dev/null | grep -q '__gmp'; then
  echo "error: $OUT/smoke$EXE contains GMP symbols" >&2; exit 1
fi
if [ "${1:-}" = "--check" ]; then
  PY=$(command -v python3 2>/dev/null || command -v python)
  T=$(to_host_path "$(mktemp -d)")
  printf '%s' '{"id":"root","children":[{"id":"a","width":30,"height":20},{"id":"b","width":30,"height":20}],"edges":[{"id":"e","sources":["a"],"targets":["b"]}]}' > "$T/g.json"
  "$OUT/smoke$EXE" "$T/g.json" '{}' > "$T/ffi.json"
  .lake/build/bin/elk$EXE layout "$T/g.json" --sort-keys > "$T/cli.json"
  if cmp -s "$T/ffi.json" "$T/cli.json"; then echo "smoke: layout identical to elk layout --sort-keys"; else echo "smoke: MISMATCH"; diff "$T/ffi.json" "$T/cli.json" | head; exit 1; fi
  # parallel sibling layout (elk_lean_init_threads, every sibling sub-graph on a task): thread caps 1
  # and 4 give the bytes of `elk layout --sort-keys`
  "$PY" -c "import json; print(json.dumps({'id':'root','children':[{'id':'c%d'%c,'children':[{'id':'c%d_%d'%(c,i),'width':20,'height':10+i} for i in range(6)],'edges':[{'id':'c%d_e%d'%(c,i),'sources':['c%d_%d'%(c,i-1)],'targets':['c%d_%d'%(c,i)]} for i in range(1,6)]} for c in range(5)]}))" > "$T/h.json"
  ELK_LEAN_PAR_MIN_WORK=0 "$OUT/smoke$EXE" --threads 1 "$T/h.json" '{}' > "$T/h1.json"
  ELK_LEAN_PAR_MIN_WORK=0 "$OUT/smoke$EXE" --threads 4 "$T/h.json" '{}' > "$T/h4.json"
  .lake/build/bin/elk$EXE layout "$T/h.json" --sort-keys > "$T/hcli.json"
  if cmp -s "$T/h1.json" "$T/hcli.json" && cmp -s "$T/h4.json" "$T/hcli.json"; then echo "smoke: threads 1 and 4 identical to elk layout --sort-keys"
  else echo "smoke: threads MISMATCH"; exit 1; fi
  "$OUT/smoke$EXE" --algorithms > "$T/algs.json"
  "$PY" -c "import json,sys; a=json.load(open(sys.argv[1])); print('smoke: algorithms', len(a))" "$T/algs.json"
  if "$OUT/smoke$EXE" "$T/g.json" '{"elk.algorithm":"doesNotExist"}' 2> "$T/err.txt"; then echo "smoke: expected an error"; exit 1; fi
  echo "smoke: error path ok: $(head -c 100 "$T/err.txt")"
  printf 'algorithm: layered\nnode a { label "A" }\nnode b { port p }\nedge a -> b.p\n' > "$T/g.elkt"
  "$OUT/smoke$EXE" --convert "$T/g.elkt" > "$T/ffi_convert.json"
  .lake/build/bin/elk$EXE convert "$T/g.elkt" > "$T/cli_convert.json"
  "$OUT/smoke$EXE" --convert "$T/g.elkt" 5 > "$T/ffi_convert_ds.json"
  .lake/build/bin/elk$EXE convert "$T/g.elkt" --defaults --sort-keys > "$T/cli_convert_ds.json"
  if cmp -s "$T/ffi_convert.json" "$T/cli_convert.json" && cmp -s "$T/ffi_convert_ds.json" "$T/cli_convert_ds.json"; then
    echo "smoke: convert identical to elk convert (plain, --defaults --sort-keys)"
  else echo "smoke: convert MISMATCH"; diff "$T/ffi_convert.json" "$T/cli_convert.json" | head; exit 1; fi
  printf 'node a\nedge a -> \n' > "$T/bad.elkt"
  if "$OUT/smoke$EXE" --convert "$T/bad.elkt" 2> "$T/cerr.txt"; then echo "smoke: expected a convert error"; exit 1; fi
  .lake/build/bin/elk$EXE convert "$T/bad.elkt" 2> "$T/cli_cerr.txt" || true
  if cmp -s "$T/cerr.txt" "$T/cli_cerr.txt"; then echo "smoke: convert error ok: $(head -c 100 "$T/cerr.txt")"
  else echo "smoke: convert error MISMATCH"; cat "$T/cerr.txt" "$T/cli_cerr.txt"; exit 1; fi
  rm -rf "$T"
fi
