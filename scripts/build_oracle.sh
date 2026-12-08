#!/bin/sh
# Build the elk-rs oracle (release) out of tree, always from the pinned commit (VERSIONING.md).
# ../elk-rs is read-only: when it is at another commit or has local changes, the pinned commit is
# exported with `git archive` into .reference/elk-rs-src/<commit> and built from there, so a newer
# or edited sibling checkout never ends up as the oracle. ELK_RS_DIR may also name a plain source
# tree without git (built as it is, with a warning). Rust comes from mise, or from PATH with
# ELK_ORACLE_NO_MISE=1 (scripts/setup_dev.sh --no-mise, CI).
set -eu
HERE=$(cd "$(dirname "$0")/.." && pwd)
# `.reference/` lives in the main checkout; git worktrees find it through the common git dir
REF="$HERE/.reference"
if [ ! -d "$REF" ]; then
  COMMON=$(git -C "$HERE" rev-parse --path-format=absolute --git-common-dir 2>/dev/null || true)
  if [ -n "$COMMON" ]; then REF="$(dirname "$COMMON")/.reference"; fi
fi
ELK_RS=${ELK_RS_DIR:-"$HERE/../elk-rs"}
TARGET=${ORACLE_TARGET_DIR:-"$REF/elk-rs-target"}
EXPECTED=be2f07700e0b1f5588fe7305a59e85c0d8f6d8f0
SRC=$ELK_RS
if [ -e "$ELK_RS/.git" ] && ACTUAL=$(git -C "$ELK_RS" rev-parse HEAD 2>/dev/null); then
  DIRTY=$(git -C "$ELK_RS" status --porcelain --untracked-files=no)
  if [ "$ACTUAL" != "$EXPECTED" ] || [ -n "$DIRTY" ]; then
    SRC="$REF/elk-rs-src/$EXPECTED"
    if [ ! -f "$SRC/.elk-lean-export-complete" ]; then
      git -C "$ELK_RS" cat-file -e "$EXPECTED^{commit}" 2>/dev/null || {
        echo "error: $ELK_RS has no commit $EXPECTED; fetch it (VERSIONING.md)" >&2; exit 1; }
      mkdir -p "$SRC"
      git -C "$ELK_RS" archive "$EXPECTED" | tar -x -C "$SRC"
      : > "$SRC/.elk-lean-export-complete"
    fi
    echo "note: $ELK_RS is at ${ACTUAL}${DIRTY:+ with local changes}; building the pinned $EXPECTED from $SRC" >&2
  fi
else
  echo "warning: $ELK_RS is no git checkout; building it as it is (expected commit $EXPECTED)" >&2
fi
cd "$SRC"
if [ "${ELK_ORACLE_NO_MISE:-0}" = 1 ]; then
  CARGO_TARGET_DIR="$TARGET" cargo build --release --workspace --bins
else
  mise trust "$SRC/mise.toml" >/dev/null 2>&1 || true
  CARGO_TARGET_DIR="$TARGET" mise exec -- cargo build --release --workspace --bins
fi
echo "oracle binaries: $TARGET/release/{model_parity_layout_runner,perf_benchmark}"
