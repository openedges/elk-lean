# elk-lean Versioning and Reference Policy

## Version alignment

elk-lean `MAJOR.MINOR.PATCH` matches the ELK release it ports when upstream
cuts a patch release (and `vX.Y.Z+lean.N` git tags cover build-only revisions):

```
elk-lean 0.12.0 = ELK 0.12.0 port
elk-lean 0.12.1 = ELK 0.12.1 port
elk-lean 0.12.2 = ELK 0.12.2 port
```

The package version lives in `lakefile.lean` (`version := v!"0.12.2"`, plus ELK base
version in header/description), `plugins/org.eclipse.elk.api/Elk/Api.lean`
(`Elk.Api.version` and `Elk.Api.elkVersion`), `plugins/org.eclipse.elk.ffi/c/elk_lean.c`
(`elk_lean_version`), `scripts/java/pom.xml` (`<version>`, `<elk.version>`), the browser
demo (`plugins/org.eclipse.elk.live/src/app/chrome.ts` `ELK_VERSION`, `index.html`,
`package.json`, `package-lock.json`), and the npm manifests
(`plugins/org.eclipse.elk.js/package.json` with its `optionalDependencies`,
`npm/*/package.json`). They must always agree: `python3 scripts/bump_version.py --check`
verifies it and `python3 scripts/bump_version.py <version>` sets a new one everywhere.

Git tags: the first release of a base version is `vX.Y.Z`; later build-only
revisions of the same version use `vX.Y.Z+lean.N` (npm strips build metadata,
so the registry only ever sees `X.Y.Z`; `release.yml` skips versions that exist).

## Releases (GitHub, `openedges/elk-lean`)

The repository lives at https://github.com/openedges/elk-lean; CI, releases and
the demo site run on GitHub Actions (`.github/workflows/`):

| workflow | trigger | does |
|---|---|---|
| `ci.yml` | every push and pull request | Lean build/test, GMP-free C API, Node addon, npm tests (Linux x64, macOS arm64, Windows x64); WASM build and tests; browser demo build and headless Chrome tests |
| `release.yml` | tag `v*`, or manual | native bundles (release CLI, C API, addon) for darwin-arm64, darwin-x64, linux-x64-gnu, linux-arm64-gnu, win32-x64-msvc and the WASM bundle; on a release tag also `npm publish` through Trusted Publishing and a GitHub Release with the bundles |
| `pages.yml` | push to `main` | the browser demo at https://openedges.github.io/elk-lean/ |
| `parity.yml` | manual, weekly | ELK Java result / ELK Text parity, elk-rs model parity (and traces on request) |
| `perf.yml` | manual | `elk bench` vs the elk-rs oracle (informational on shared runners) |

Linux bundles and addons are linked on the `ubuntu-latest` runners with libstdc++ static: they
need that image's glibc or newer; macOS bundles are ThinLTO + PGO + Fast TLS builds of the release script.

Release steps (TESTING.md § 3): bump the version, update `CHANGELOG.md`, commit,
`git tag -a vX.Y.Z -m "elk-lean X.Y.Z" && git push github main vX.Y.Z`. The tag
must name the version the manifests carry (`release.yml` checks it); a
prerelease version (`X.Y.Z-rc.1`) only builds.

npm packages: `@openedges/elk-lean` and `@openedges/elk-lean-<triple>` for the
five platforms the release builds (`linux-x64-musl` keeps its template in `npm/`
until an official musl Lean toolchain exists). Publishing uses npm Trusted
Publishing: on npmjs.com each package trusts the repository `openedges/elk-lean`,
the workflow file `release.yml` and the GitHub environment `npm`; no token is
stored in the repository. A package that is not on the registry yet cannot be
trusted before its first version exists, so the maintainer publishes the first
version from a machine (`npm login`, then `sh scripts/publish_npm.sh` with the
built artefacts in place, platform packages first) and registers the trusted
publisher afterwards; every later version comes from the workflow.

Lean: the package needs no upload. [Reservoir](https://reservoir.lean-lang.org/)
indexes public GitHub Lake packages that have a root `lake-manifest.json`, a
GitHub-recognised OSI licence (`LICENSE` is the plain EPL-2.0 text for that
reason; the dual licensing is declared in `NOTICE` and the SPDX headers) and at
least two stars; the `description`, `keywords`, `homepage`, `license`,
`licenseFiles` and `readmeFile` fields of `lakefile.lean` feed its listing and
it builds the `v*` tags with new toolchain releases. Lean users depend on the
repository directly:

```
require «elk-lean» from git "https://github.com/openedges/elk-lean" @ "v0.12.2"
```

## Pinned references

| Reference | Path | Commit |
|-----------|------|--------|
| ELK Java 0.12.2 | `external/elk` | `cd287dc28adc79628ebaaee93d4e47b9e54f4622` |
| elkjs 0.12.2 | `external/elkjs` | `4ef2a1def157aab8a5ba6ae0807f888c982f8f7d` |
| elk-models | `external/elk-models` | `ac5af2ba511c0037e4f347e8bd91f013950951c7` |
| elk-live | `external/elk-live` | `cbf63a2437ff4b82bebbe548881ca6bc11417e8e` |
| elk-rs 0.12.2 (performance reference, secondary trace oracle) | `../elk-rs` | `be2f07700e0b1f5588fe7305a59e85c0d8f6d8f0` (local sibling may track newer commits; record actual SHA in `HISTORY.md`) |
| Lean | `lean-toolchain` | `leanprover/lean4:v4.35.0` |
| **ELK Java 0.12.2 (result reference)** | Maven Central `org.eclipse.elk:*:0.12.2`, cached in `.reference/m2` | release artifacts, unmodified (`scripts/java/pom.xml`) |
| JDK / Maven (Java baseline), Node.js, Rust, Python | `mise.toml` (`java@temurin-21.0.13+9.0.LTS`, `maven@3.9.16`, `node@24.22.1`, `rust@1.97.1`, `python@3.14.6`) | `mise trust && mise install`; `scripts/run_java_baseline.sh` names its own tools (`ELK_JAVA_TOOL`, `ELK_MAVEN_TOOL`) |
| emscripten (WASM build) | `.reference/emsdk` | emsdk `6.0.13` (emsdk repo `d7b41306`), `scripts/build_wasm.sh` |
| Lean 4 source for the WASM runtime | `.reference/lean4-v4.35.0` | tag `v4.35.0` (`eb6cafb7`) |

The submodules were created as shallow clones of exactly these commits
(`git fetch --depth 1 origin <sha>`); `git submodule update --init` reproduces
them. Never edit files under `external/`.

The elk-rs oracle is built out of tree (`CARGO_TARGET_DIR=.reference/elk-rs-target`)
so the sibling `../elk-rs` checkout stays untouched. If `../elk-rs` moves to a
different commit, rebuild the oracle and record the new commit here and in
`HISTORY.md`; performance and elk-rs trace numbers are only comparable against the same oracle.

`.reference/` (gitignored, shared by all git worktrees of this repository) holds every
generated reference: the elk-rs build, the Maven cache and compiled Java driver, the ELK Java
baseline outputs (`.reference/java-baseline/corpus`, `corpus_reverse`), emsdk and the Lean source.
`scripts/setup_dev.sh` (`mise run setup`; `--only oracle|java-baseline|wasm-toolchain`) recreates every
pinned reference on a fresh machine and `--check` reports which ones are present (README "Setup").

## Upgrading to a new ELK release
1. Update the four submodule pins and the oracle commit (here, `scripts/build_oracle.sh`,
   `scripts/setup_dev.sh`), and `mise.toml` when a tool version changes (the workflows read
   every pin from `lean-toolchain`, `mise.toml` and `scripts/build_wasm.sh`).
2. Diff `external/elk` between the releases; port the changes plugin by plugin.
3. Rerun the full parity gates (`TESTING.md` § 2) and record the numbers.
4. Bump the version, update `CHANGELOG.md`, tag.
