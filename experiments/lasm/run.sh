#!/bin/sh
# Lasm experiment (docs/wasm-lasm-experiment.md): builds elk-lean with Lasm
# (https://github.com/Millillion/lasm, npm @lasm/cli) next to the current WASM build
# (scripts/build_wasm.sh) and compares the two. Nothing outside experiments/lasm/ changes.
#
# usage: sh experiments/lasm/run.sh [setup] [build] [compare] [--out DIR] [--artifacts CHECKOUT]
#   setup    installs @lasm/cli $LASM_VERSION into <main checkout>/.reference/lasm/cli; Lasm keeps its
#            toolchains (Lean 4.35.0, Emscripten, Binaryen; about 3 GB) in .reference/lasm/cache
#   build    `lake build ElkFfi elk` with elan's Lake first (Lasm runs its Lean with an 8 MiB stack,
#            on which Elk/Alg/Layered/Options/LayeredMetaDataProvider.lean overflows; Lasm then
#            reuses Lake's up-to-date .olean/.c files), then `lasm build` of batch/ (Node target,
#            dist/) and api/ (Deno edge target, deno/); build times and sizes in <out>/build.txt
#   compare  every comparison of the experiment into <out>/report.md (about 5 minutes)
#   no step: build compare
#   --out DIR            default tests/tmp/lasm
#   --artifacts CHECKOUT where the native CLI (.lake/build/bin/elk), the current WASM build
#                        (plugins/org.eclipse.elk.wasm/dist) and the models (external/elk-models)
#                        come from; default this checkout (a worktree without them can name the main
#                        checkout, at the same commit)
# Requirements: Node 24 (mise.toml), the current WASM build (scripts/build_wasm.sh), elk-models;
# Deno is optional (the Deno timing is skipped without it).
# SPDX-License-Identifier: EPL-2.0 OR GPL-3.0-or-later
set -eu

LASM_VERSION=0.11.0
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
# `.reference/` lives in the main checkout; git worktrees find it through the common git dir
REF="$ROOT/.reference"
if [ ! -d "$REF" ]; then
  COMMON=$(git -C "$ROOT" rev-parse --path-format=absolute --git-common-dir 2>/dev/null || true)
  if [ -n "$COMMON" ]; then REF="$(dirname "$COMMON")/.reference"; fi
fi
LASM_CLI_DIR="$REF/lasm/cli"
LASM="$LASM_CLI_DIR/node_modules/.bin/lasm"
export LASM_TOOLCHAIN_CACHE="$REF/lasm/cache"
export PATH="$HOME/.elan/bin:$PATH"

OUT="$ROOT/tests/tmp/lasm"
ART="$ROOT"
DO_SETUP=0
DO_BUILD=0
DO_COMPARE=0
while [ $# -gt 0 ]; do
  case "$1" in
    setup) DO_SETUP=1 ;;
    build) DO_BUILD=1 ;;
    compare) DO_COMPARE=1 ;;
    --out) OUT=$2; shift ;;
    --artifacts) ART=$(cd "$2" && pwd); shift ;;
    -h|--help) awk 'NR > 1 && /^#/ { sub(/^# ?/, ""); print; next } NR > 1 { exit }' "$0"; exit 0 ;;
    *) echo "unknown argument: $1" >&2; exit 2 ;;
  esac
  shift
done
if [ $DO_SETUP -eq 0 ] && [ $DO_BUILD -eq 0 ] && [ $DO_COMPARE -eq 0 ]; then DO_BUILD=1; DO_COMPARE=1; fi
mkdir -p "$OUT"
OUT=$(cd "$OUT" && pwd)

if [ $DO_SETUP -eq 1 ]; then
  mkdir -p "$LASM_CLI_DIR" "$LASM_TOOLCHAIN_CACHE"
  [ -f "$LASM_CLI_DIR/package.json" ] || printf '{ "name": "lasm-cli-host", "private": true }\n' > "$LASM_CLI_DIR/package.json"
  npm install --prefix "$LASM_CLI_DIR" --save-exact "@lasm/cli@$LASM_VERSION"
  "$LASM" --version
fi

[ $DO_BUILD -eq 0 ] && [ $DO_COMPARE -eq 0 ] && exit 0
if [ ! -x "$LASM" ]; then echo "lasm is not installed: sh $0 setup" >&2; exit 1; fi

if [ $DO_BUILD -eq 1 ]; then
  BUILD="$OUT/build.txt"
  : > "$BUILD"
  t0=$(date +%s)
  (cd "$ROOT" && lake build ElkFfi elk)
  echo "lake build ElkFfi elk: $(( $(date +%s) - t0 )) s" >> "$BUILD"
  t0=$(date +%s)
  (cd "$HERE/batch" && "$LASM" build Main.lean)
  echo "lasm build batch/Main.lean (Node target): $(( $(date +%s) - t0 )) s" >> "$BUILD"
  t0=$(date +%s)
  (cd "$HERE/api" && "$LASM" build Main.lean --target deno)
  echo "lasm build api/Main.lean --target deno: $(( $(date +%s) - t0 )) s" >> "$BUILD"
  cat "$BUILD"
fi

[ $DO_COMPARE -eq 0 ] && exit 0
ELK="$ART/.lake/build/bin/elk"
DIST="$ART/plugins/org.eclipse.elk.wasm/dist"
MODELS="$ART/external/elk-models"
BATCH="$HERE/batch"
API="$HERE/api/deno"
C="$HERE/compare"
for f in "$ELK" "$DIST/wasm-node/elk_lean.cjs" "$MODELS/realworld" "$BATCH/dist/main.mjs" "$API/lasm/program.wasm"; do
  if [ ! -e "$f" ]; then echo "missing $f (build steps: scripts/build_wasm.sh, sh $0 build)" >&2; exit 1; fi
done

REPORT="$OUT/report.md"
LIST="$OUT/models.txt"
NATIVE="$OUT/native"
find "$MODELS/realworld" -name '*.json' | LC_ALL=C sort > "$LIST"
rm -rf "$NATIVE" "$OUT/batch1" "$OUT/batch8" "$OUT/deep"
rm -f "$OUT"/*.tsv
mkdir -p "$NATIVE"
i=0
while IFS= read -r f; do
  if "$ELK" layout "$f" --sort-keys > "$NATIVE/$i.json" 2> "$NATIVE/$i.err"; then rm -f "$NATIVE/$i.err"; else rm -f "$NATIVE/$i.json"; fi
  i=$((i + 1))
done < "$LIST"

# section TITLE COMMAND…: runs the command, copies its output into the report (a failing command
# is recorded, not fatal: a mismatch is a result; the step functions below return 1 when any of
# their commands failed)
section() {
  title=$1
  shift
  echo "== $title" >&2
  printf '\n## %s\n\n```\n' "$title" >> "$REPORT"
  "$@" > "$OUT/section.log" 2>&1 || echo "(exit status $?)" >> "$OUT/section.log"
  cat "$OUT/section.log" | tee -a "$REPORT" >&2
  printf '```\n' >> "$REPORT"
}
info() {
  dirty() { [ -n "$(git -C "$1" status --porcelain --untracked-files=no 2>/dev/null)" ] && echo ", modified" || true; }
  echo "date: $(date '+%Y-%m-%d %H:%M %Z')"
  echo "commit: $(git -C "$ROOT" rev-parse --short HEAD) ($(git -C "$ROOT" rev-parse --abbrev-ref HEAD)$(dirty "$ROOT"))"
  [ "$ART" = "$ROOT" ] || echo "artifacts: ~/${ART#"$HOME"/} at $(git -C "$ART" rev-parse --short HEAD)$(dirty "$ART")"
  echo "elk-models: $(git -C "$MODELS" rev-parse --short HEAD 2>/dev/null || echo '?')"
  echo "host: $(uname -sm), $(sysctl -n machdep.cpu.brand_string 2>/dev/null || uname -p)"
  echo "node: $(node --version); deno: $(command -v deno >/dev/null && deno --version | head -1 || echo none)"
  echo "lasm: $("$LASM" --version)"
  node -e 'const b=require(process.argv[1]); console.log(`lasm build: Lean ${b.lean}, Emscripten ${b.emscripten}, profile ${b.profile}, memoryMode ${b.memoryMode} (batch/, Node target)`)' "$BATCH/dist/build-info.json"
  node -e 'const b=require(process.argv[1]); console.log(`lasm build: Lean ${b.lean}, target ${b.target}, profile ${b.profile}/${b.buildProfile} (api/)`)' "$API/build-info.json"
  node -e 'const b=require(process.argv[1]); console.log(`current WASM: elk-lean ${b.elk_lean_version}, ${b.emscripten.replace(/^emcc \(.*?\) /, "Emscripten ")}`)' "$DIST/BUILD_INFO.json"
  echo "models: $(wc -l < "$LIST" | tr -d ' ') realworld models, $(ls "$NATIVE"/*.err 2>/dev/null | wc -l | tr -d ' ') native errors"
  [ -f "$OUT/build.txt" ] && cat "$OUT/build.txt"
  return 0
}
sizes() {
  for f in "$DIST/wasm-node/elk_lean.wasm" "$DIST/wasm-node/elk_lean.cjs" "$DIST/wasm/elk_lean_core.wasm" "$DIST/wasm/elk_lean_core.mjs" \
           "$API/lasm/program.wasm" "$API/lasm/program.mjs" "$API/lasm/edge-start.mjs" "$API/lasm/edge-host.mjs" "$API/lasm/edge-js.mjs" \
           "$BATCH/dist/program.wasm" "$BATCH/dist/program.cjs"; do
    [ -f "$f" ] || continue
    case "$f" in
      "$HERE"/*) shown="experiments/lasm/${f#"$HERE"/}" ;;
      "$ART"/*) shown="${f#"$ART"/}" ;;
      *) shown=$f ;;
    esac
    br='?'
    command -v brotli >/dev/null && br=$(brotli -c -q 11 "$f" | wc -c | tr -d ' ')
    printf '%-58s raw %10d  gzip -9 %9d  brotli %9s\n' "$shown" "$(wc -c < "$f" | tr -d ' ')" "$(gzip -9c "$f" | wc -c | tr -d ' ')" "${br:-?}"
  done
  echo "toolchains on disk:"
  du -sh "$LASM_TOOLCHAIN_CACHE" "$LASM_CLI_DIR/node_modules" "$REF/emsdk" "$REF"/lean4-v* 2>/dev/null | sed "s|$REF/|.reference/|"
}
realworld() {
  rc=0
  for r in 1 2; do
    node "$C/realworld.mjs" --backend current --dist "$DIST" --models "$LIST" --native "$NATIVE" --out "$OUT/rw_current_$r.tsv" || rc=1
    node "$C/realworld.mjs" --backend lasm --lasm "$API" --models "$LIST" --native "$NATIVE" --out "$OUT/rw_lasm_$r.tsv" || rc=1
    node "$C/realworld.mjs" --backend lasm-text --lasm "$API" --models "$LIST" --native "$NATIVE" --out "$OUT/rw_lasmtext_$r.tsv" || rc=1
    node "$C/realworld.mjs" --backend lasm --jspi false --lasm "$API" --models "$LIST" --native "$NATIVE" --out "$OUT/rw_lasmnojspi_$r.tsv" || rc=1
  done
  for r in 1 2; do
    node "$C/ratios.mjs" "$OUT/rw_current_$r.tsv" "$OUT/rw_lasm_$r.tsv" "round $r lasm (object path) / current" || rc=1
    node "$C/ratios.mjs" "$OUT/rw_current_$r.tsv" "$OUT/rw_lasmnojspi_$r.tsv" "round $r lasm (object path, no JSPI) / current" || rc=1
    node "$C/ratios.mjs" "$OUT/rw_lasm_$r.tsv" "$OUT/rw_lasmtext_$r.tsv" "round $r lasm text path / lasm object path" || rc=1
  done
  return $rc
}
node_target() {
  rc=0
  for t in 1 8; do
    (cd "$BATCH" && node dist/main.mjs "$LIST" "$OUT/batch$t" 3 $t) || rc=1
    node "$C/batch_check.mjs" --models "$LIST" --native "$NATIVE" --batch "$OUT/batch$t" --label "lasm Node target, $t thread(s)" --out "$OUT/rw_node$t.tsv" || rc=1
    # same entry (text API) as the edge build's text path, but timed inside Lean (no JS<->Wasm string copies)
    node "$C/ratios.mjs" "$OUT/rw_lasmtext_1.tsv" "$OUT/rw_node$t.tsv" "lasm Node target, $t thread(s) / lasm edge text path" || rc=1
    node "$C/ratios.mjs" "$OUT/rw_current_1.tsv" "$OUT/rw_node$t.tsv" "lasm Node target, $t thread(s) / current (object path)" || rc=1
  done
  return $rc
}
deno_timing() {
  if ! command -v deno >/dev/null; then echo "deno not found: skipped"; return 0; fi
  rc=0
  deno run -A "$C/realworld.mjs" --backend current --dist "$DIST" --models "$LIST" --native "$NATIVE" --out "$OUT/deno_current.tsv" || rc=1
  deno run -A "$C/realworld.mjs" --backend lasm --lasm "$API" --models "$LIST" --native "$NATIVE" --out "$OUT/deno_lasm.tsv" || rc=1
  node "$C/ratios.mjs" "$OUT/deno_current.tsv" "$OUT/deno_lasm.tsv" "Deno: lasm / current" || rc=1
  return $rc
}

: > "$REPORT"
printf '# Lasm experiment: raw results\n\nGenerated by `sh experiments/lasm/run.sh compare`; analysis in `docs/wasm-lasm-experiment.md`.\n' >> "$REPORT"
section "Environment" info
section "Current WASM vs native CLI (plugins/org.eclipse.elk.wasm/test/parity.cjs)" \
  node "$ROOT/plugins/org.eclipse.elk.wasm/test/parity.cjs" --models "$MODELS/realworld" --elk "$ELK" --module "$DIST/wasm-node/elk_lean.cjs"
section "Realworld: correctness and time on Node (two rounds)" realworld
section "Realworld: lasm Node target (wasm64, pthreads)" node_target
section "Realworld: Deno" deno_timing
section "Full npm backend API: lasm edge vs current" \
  node "$C/api.mjs" --dist "$DIST" --lasm "$API" --models "$LIST" --elkt "$MODELS"
section "Startup and memory: current" node "$C/memory.mjs" --backend current --dist "$DIST" --models "$LIST"
section "Startup and memory: lasm edge" node "$C/memory.mjs" --backend lasm --lasm "$API" --models "$LIST"
section "Deep recursion (mrtree chain)" node "$C/deep.mjs" --dist "$DIST" --lasm "$API" --batch "$BATCH" --elk "$ELK" --work "$OUT/deep"
section "Memory ceiling (node with n ports)" node "$C/ports.mjs" --dist "$DIST" --lasm "$API"
section "Sizes" sizes
rm -f "$OUT/section.log"
echo "report: $REPORT (keep a run with: cp $REPORT experiments/lasm/results/<date>-<host>.md)" >&2
