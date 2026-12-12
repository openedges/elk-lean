# Lasm 실험: elk-lean을 Lasm으로 WebAssembly 빌드

[Lasm](https://github.com/Millillion/lasm)(npm `@lasm/cli`, MIT)으로 elk-lean을 빌드해 지금의 WASM 빌드
(`scripts/build_wasm.sh`, `plugins/org.eclipse.elk.wasm`)와 비교하는 실험이다. 결과와 판단은
[`docs/wasm-lasm-experiment.md`](../../docs/wasm-lasm-experiment.md)에 있다. 이 디렉터리는 제품 빌드에
쓰이지 않는다(루트 `lakefile.lean`의 라이브러리는 `plugins/` 아래만 본다). 지금 빌드를 바꾸지 않는다.

## 구성

| 경로 | 내용 |
|---|---|
| `batch/` | Node 타깃(`lasm build Main.lean` → `dist/`, wasm64 + pthreads). 목록의 모델을 `Elk.Api.layoutJson`(= `elk layout --sort-keys`)으로 배치해 `<i>.json`·`report.tsv`를 쓰는 프로그램 |
| `api/` | edge 타깃(`lasm build Main.lean --target deno` → `deno/`, 단일 스레드·32비트 메모리로 낮춘 wasm64). npm WASM 백엔드의 함수 전부(`layout_json`, `layout_json_object`, `convert_elkt`, `known_layout_*`, `version`)를 기본 내보내기로 공개 |
| `compare/backends.mjs` | 두 백엔드 로더(지금 WASM: `dist/wasm-node/elk_lean.cjs`, Lasm: 생성된 `deno/main.mjs`처럼 인스턴스 시작), 인자·TSV 도우미 |
| `compare/realworld.mjs` | 모델 목록의 결과를 네이티브 CLI 출력과 바이트 비교하고 모델별 평균 시간(워밍업 1회 뒤 3회)을 TSV로 기록 (Node·Deno) |
| `compare/batch_check.mjs` | `batch/` 실행 결과를 같은 TSV 형식으로 검사 |
| `compare/ratios.mjs` | 두 TSV의 모델별 시간 비(총합·기하평균·중앙값·p90·최대) |
| `compare/api.mjs` | Lasm edge 빌드의 API 전부를 지금 WASM과 출력 단위로 비교(메타데이터 3종, 객체 경로 레이아웃, `.elkt` 변환 × 플래그 0·1) |
| `compare/memory.mjs` | 시작 비용과 라운드별 Wasm 메모리 |
| `compare/deep.mjs` | 깊은 재귀(mrtree 체인): 주 스레드, 64 MB Worker, JSPI 끔, Node 타깃 |
| `compare/ports.mjs` | 메모리 상한(포트 n개 노드) |
| `run.sh` | 설치·빌드·비교 전체 실행, 결과 `report.md` |
| `results/` | 기록한 실행 결과(`run.sh compare`의 `report.md` 사본) |

## 재현

```sh
sh experiments/lasm/run.sh setup             # @lasm/cli 0.11.0 → <메인 체크아웃>/.reference/lasm/cli (처음 한 번)
sh scripts/build_wasm.sh                     # 비교 대상인 지금 WASM 빌드 (없을 때)
sh experiments/lasm/run.sh build             # lake build ElkFfi elk + lasm build 두 개 (각 약 5~7분)
sh experiments/lasm/run.sh compare           # 비교 전체 → tests/tmp/lasm/report.md (약 5분)
```

- Lasm은 툴체인(Lean 4.35.0 공식 빌드, Emscripten 6.0.9, Binaryen; 약 3 GB)을
  `<메인 체크아웃>/.reference/lasm/cache`에 받는다(`LASM_TOOLCHAIN_CACHE`). worktree에서도 메인 체크아웃의
  `.reference/`를 쓴다.
- `build`가 먼저 elan의 Lake로 `lake build ElkFfi elk`를 하는 이유: Lasm은 자기 Lean을 8 MiB 스택
  (`LEAN_STACK_SIZE_KB=8192`, 바꾸는 옵션 없음)으로 돌리는데
  `Elk/Alg/Layered/Options/LayeredMetaDataProvider.lean`이 그 스택에서 넘친다(16 MiB면 통과). Lake가
  최신으로 만든 `.olean`·`.c`는 Lasm이 다시 컴파일하지 않는다(같은 Lean 커밋 `eb6cafb7`).
- 네이티브 CLI·지금 WASM·elk-models가 없는 worktree에서는 `--artifacts <메인 체크아웃>`으로 같은 커밋의
  산출물을 가리킨다.
- Deno가 없으면 Deno 시간 측정만 건너뛴다.
