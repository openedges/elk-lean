#!/usr/bin/env python3
"""Set or check the elk-lean package version in every file that carries it (VERSIONING.md).
Usage:
    python3 scripts/bump_version.py <version>
    python3 scripts/bump_version.py --check
<version> is the bare package version, for example 0.12.2: no leading `v` and no `+lean.N`
build metadata (git tags are `v<version>` and `v<version>+lean.<N>`; npm strips build metadata,
so the registry only ever sees <version>).
Files (all must agree; `--check` verifies that and prints the version, exit 1 on a mismatch):
  lakefile.lean                                      `version := v!"<version>"`, header/description ELK `<base>`
  plugins/org.eclipse.elk.api/Elk/Api.lean           `def version : String := "<version>"`, `def elkVersion : String := "<base>"`
  plugins/org.eclipse.elk.ffi/c/elk_lean.c           `elk_lean_version(void) { return "<version>"; }`
  plugins/org.eclipse.elk.js/package.json            version + optionalDependencies (@openedges/elk-lean-*)
  plugins/org.eclipse.elk.js/npm/*/package.json      version
  plugins/org.eclipse.elk.live/package.json          version (private demo)
  plugins/org.eclipse.elk.live/package-lock.json     root and linked @openedges/elk-lean version entries
  plugins/org.eclipse.elk.live/src/app/chrome.ts     `export const ELK_VERSION = '<base>';`
  plugins/org.eclipse.elk.live/index.html            ELK `<base>` text references
  scripts/java/pom.xml                               `<version>`, `<elk.version>`, and header comment `<base>`
Run from the repository root.
"""
import glob
import json
import os
import re
import sys

LAKEFILE = "lakefile.lean"
API = "plugins/org.eclipse.elk.api/Elk/Api.lean"
FFI_C = "plugins/org.eclipse.elk.ffi/c/elk_lean.c"
JS = "plugins/org.eclipse.elk.js/package.json"
PLATFORMS = sorted(glob.glob("plugins/org.eclipse.elk.js/npm/*/package.json"))
LIVE = "plugins/org.eclipse.elk.live/package.json"
LIVE_LOCK = "plugins/org.eclipse.elk.live/package-lock.json"
LIVE_CHROME = "plugins/org.eclipse.elk.live/src/app/chrome.ts"
LIVE_INDEX = "plugins/org.eclipse.elk.live/index.html"
POM = "scripts/java/pom.xml"
LAKE_RE = re.compile(r'^(\s*version\s*:=\s*v!")([^"]+)(")', re.M)
LAKE_DOC_RE = re.compile(r'^(Pure Lean 4 port of the Eclipse Layout Kernel \(ELK\) )(\d+\.\d+\.\d+)(\.)', re.M)
LAKE_DESC_RE = re.compile(r'^(\s*description\s*:=\s*"Eclipse Layout Kernel \(ELK\) )(\d+\.\d+\.\d+)( ported to pure Lean 4)', re.M)
API_RE = re.compile(r'^(def version : String := ")([^"]+)(")', re.M)
API_ELK_RE = re.compile(r'^(def elkVersion : String := ")([^"]+)(")', re.M)
FFI_C_RE = re.compile(r'^(const char \*elk_lean_version\(void\) \{ return ")([^"]+)("; \})', re.M)
CHROME_ELK_RE = re.compile(r"^(export const ELK_VERSION = ')([^']+)(';)", re.M)
LIVE_INDEX_LEAD_RE = re.compile(r'^(\s*Kernel )(\d+\.\d+\.\d+)( ported to pure Lean 4)', re.M)
LIVE_INDEX_TECH_RE = re.compile(r'^(\s*<dd>Java-based implementations of automatic layout algorithms; elk-lean ports its version )(\d+\.\d+\.\d+)(\.</dd>)', re.M)
POM_COMMENT_RE = re.compile(r'^(<!-- elk-lean: ELK Java )(\d+\.\d+\.\d+)( reference layouts)', re.M)
POM_VER_RE = re.compile(r'^(  <version>)(\d+\.\d+\.\d+)(</version>)', re.M)
POM_ELK_RE = re.compile(r'^(\s*<elk\.version>)(\d+\.\d+\.\d+)(</elk\.version>)', re.M)
VERSION_RE = re.compile(r"^\d+\.\d+\.\d+(-[0-9A-Za-z.-]+)?$")


def read(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


def write(path, text):
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)


def read_json(path):
    return json.loads(read(path))


def write_json(path, data):
    write(path, json.dumps(data, indent=2, ensure_ascii=False) + "\n")


def collect():
    """Every (file, description, version) the repository carries."""
    found = []
    m = LAKE_RE.search(read(LAKEFILE))
    found.append((LAKEFILE, "version :=", m.group(2) if m else None))
    m = API_RE.search(read(API))
    found.append((API, "Elk.Api.version", m.group(2) if m else None))
    m = FFI_C_RE.search(read(FFI_C))
    found.append((FFI_C, "elk_lean_version", m.group(2) if m else None))
    js = read_json(JS)
    found.append((JS, "version", js.get("version")))
    for name, dep in (js.get("optionalDependencies") or {}).items():
        found.append((JS, f"optionalDependencies[{name}]", dep))
    for p in PLATFORMS:
        found.append((p, "version", read_json(p).get("version")))
    found.append((LIVE, "version", read_json(LIVE).get("version")))
    if os.path.exists(LIVE_LOCK):
        lock = read_json(LIVE_LOCK)
        found.append((LIVE_LOCK, "version", lock.get("version")))
        pkgs = lock.get("packages") or {}
        root = pkgs.get("")
        if root is not None:
            found.append((LIVE_LOCK, 'packages[""].version', root.get("version")))
        linked = pkgs.get("../org.eclipse.elk.js")
        if linked is not None:
            found.append((LIVE_LOCK, 'packages["../org.eclipse.elk.js"].version', linked.get("version")))
            for name, dep in (linked.get("optionalDependencies") or {}).items():
                found.append((LIVE_LOCK, f'packages["../org.eclipse.elk.js"].optionalDependencies[{name}]', dep))
    return found


def collect_elk():
    """Every (file, description, elk_version) that tracks the base X.Y.Z ELK version."""
    found = []
    lake_text = read(LAKEFILE)
    m = LAKE_DOC_RE.search(lake_text)
    found.append((LAKEFILE, "header ELK version", m.group(2) if m else None))
    m = LAKE_DESC_RE.search(lake_text)
    found.append((LAKEFILE, "description ELK version", m.group(2) if m else None))
    m = API_ELK_RE.search(read(API))
    found.append((API, "Elk.Api.elkVersion", m.group(2) if m else None))
    m = CHROME_ELK_RE.search(read(LIVE_CHROME))
    found.append((LIVE_CHROME, "ELK_VERSION", m.group(2) if m else None))
    idx_text = read(LIVE_INDEX)
    m = LIVE_INDEX_LEAD_RE.search(idx_text)
    found.append((LIVE_INDEX, "lead ELK version", m.group(2) if m else None))
    m = LIVE_INDEX_TECH_RE.search(idx_text)
    found.append((LIVE_INDEX, "technologies ELK version", m.group(2) if m else None))
    pom_text = read(POM)
    m = POM_COMMENT_RE.search(pom_text)
    found.append((POM, "header comment ELK version", m.group(2) if m else None))
    m = POM_VER_RE.search(pom_text)
    found.append((POM, "<version>", m.group(2) if m else None))
    m = POM_ELK_RE.search(pom_text)
    found.append((POM, "<elk.version>", m.group(2) if m else None))
    return found


def check():
    found = collect()
    versions = {v for _, _, v in found}
    if len(versions) != 1 or None in versions:
        print("bump_version: the version differs between files:", file=sys.stderr)
        for path, what, v in found:
            print(f"  {path}: {what} = {v}", file=sys.stderr)
        return 1
    version = versions.pop()
    base = version.split("-", 1)[0]
    elk_found = collect_elk()
    if any(v != base for _, _, v in elk_found):
        print(f"bump_version: ELK version does not match base version {base}:", file=sys.stderr)
        for path, what, v in elk_found:
            print(f"  {path}: {what} = {v}", file=sys.stderr)
        return 1
    print(version)
    return 0


def set_version(version):
    if not VERSION_RE.match(version):
        print(f"bump_version: not a bare version: {version}", file=sys.stderr)
        return 2
    base = version.split("-", 1)[0]
    text, n = LAKE_RE.subn(lambda m: m.group(1) + version + m.group(3), read(LAKEFILE))
    assert n == 1, LAKEFILE
    text, n = LAKE_DOC_RE.subn(lambda m: m.group(1) + base + m.group(3), text)
    assert n == 1, LAKEFILE
    text, n = LAKE_DESC_RE.subn(lambda m: m.group(1) + base + m.group(3), text)
    assert n == 1, LAKEFILE
    write(LAKEFILE, text)
    text, n = API_RE.subn(lambda m: m.group(1) + version + m.group(3), read(API))
    assert n == 1, API
    text, n = API_ELK_RE.subn(lambda m: m.group(1) + base + m.group(3), text)
    assert n == 1, API
    write(API, text)
    text, n = FFI_C_RE.subn(lambda m: m.group(1) + version + m.group(3), read(FFI_C))
    assert n == 1, FFI_C
    write(FFI_C, text)
    text, n = CHROME_ELK_RE.subn(lambda m: m.group(1) + base + m.group(3), read(LIVE_CHROME))
    assert n == 1, LIVE_CHROME
    write(LIVE_CHROME, text)
    text, n = LIVE_INDEX_LEAD_RE.subn(lambda m: m.group(1) + base + m.group(3), read(LIVE_INDEX))
    assert n == 1, LIVE_INDEX
    text, n = LIVE_INDEX_TECH_RE.subn(lambda m: m.group(1) + base + m.group(3), text)
    assert n == 1, LIVE_INDEX
    write(LIVE_INDEX, text)
    text, n = POM_COMMENT_RE.subn(lambda m: m.group(1) + base + m.group(3), read(POM))
    assert n == 1, POM
    text, n = POM_VER_RE.subn(lambda m: m.group(1) + base + m.group(3), text)
    assert n == 1, POM
    text, n = POM_ELK_RE.subn(lambda m: m.group(1) + base + m.group(3), text)
    assert n == 1, POM
    write(POM, text)
    js = read_json(JS)
    js["version"] = version
    for name in list((js.get("optionalDependencies") or {}).keys()):
        js["optionalDependencies"][name] = version
    write_json(JS, js)
    for p in PLATFORMS:
        d = read_json(p)
        d["version"] = version
        write_json(p, d)
    d = read_json(LIVE)
    d["version"] = version
    write_json(LIVE, d)
    if os.path.exists(LIVE_LOCK):
        lock = read_json(LIVE_LOCK)
        lock["version"] = version
        pkgs = lock.get("packages") or {}
        root = pkgs.get("")
        if root is not None:
            root["version"] = version
        linked = pkgs.get("../org.eclipse.elk.js")
        if linked is not None:
            linked["version"] = version
            for name in list((linked.get("optionalDependencies") or {}).keys()):
                linked["optionalDependencies"][name] = version
        write_json(LIVE_LOCK, lock)
    print(
        f"bump_version: set {version} in {LAKEFILE}, {API}, {FFI_C}, {JS}, "
        f"{len(PLATFORMS)} platform packages, {LIVE}, {LIVE_LOCK}, {LIVE_CHROME}, {LIVE_INDEX}, {POM}"
    )
    return check()


def main(argv):
    if len(argv) != 2 or argv[1] in ("-h", "--help"):
        print(__doc__.strip())
        return 0 if len(argv) == 2 else 2
    if not os.path.exists(LAKEFILE):
        print("bump_version: run from the repository root", file=sys.stderr)
        return 2
    if argv[1] == "--check":
        return check()
    return set_version(argv[1])


if __name__ == "__main__":
    sys.exit(main(sys.argv))
