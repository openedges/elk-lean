# Lasm으로 만든 WebAssembly 빌드 실험 (2026-12-13)

> 사용자 요청(2026-12-13 "지금 wasm 을 어떻게 만들고 있나요? lasm 으로 변경하는 것이 가능한가요?" → "네 하나
> 만들어보고 비교한 결과를 보겠습니다" → "이 실험내용을 정리하고 기록해서 브랜치 하나로 만들어 주세요")에 따른
> 실험 기록이다. 지금의 WASM 빌드(`scripts/build_wasm.sh`)는 바꾸지 않았다. 재현 방법과 스크립트는
> [`experiments/lasm/`](../experiments/lasm/README.md), 측정 원자료는
> [`experiments/lasm/results/2026-12-13-darwin-arm64.md`](../experiments/lasm/results/2026-12-13-darwin-arm64.md)에 있다.

## 1. 요약

- **결과는 같다.** Lasm 빌드(edge 타깃의 객체·텍스트 경로, Node 타깃 1·8스레드) 모두 realworld 550개가 네이티브
  CLI와 바이트 동일하고, npm WASM 백엔드의 API 전부(`version`, 메타데이터 3종, 객체 경로 레이아웃 550개, `.elkt`
  변환 898개 × 2플래그)가 지금 WASM과 출력 단위로 같다.
- **크기는 비슷하다**(`.wasm` gzip 4.16 MB vs 4.15 MB, brotli 2.36 MB vs 2.38 MB).
- **속도는 약 8~10% 느리다**(같은 객체 경로, 모델별 기하평균 Node 1.09~1.11배, Deno 1.03~1.10배).
- **메모리**: 시작 직후 Wasm 메모리는 Lasm이 작지만(8.3 MiB vs 41.9 MiB) 대부분 설정 차이다(지금 빌드는
  스택 16 MiB + 초기 힙 16 MB로 시작). 큰 그래프에서는 Lasm이 25~28% 더 쓰고, edge 타깃의 상한이 2 GiB라
  지금 WASM(4 GB)이 되는 10,000 포트 노드에서 실패한다.
- **막히는 점**: (1) Lasm이 Lean 컴파일러를 8 MiB 스택으로 돌려 `LayeredMetaDataProvider.lean`이 넘친다(먼저
  Lake로 빌드해 우회), (2) edge 메모리 상한 2 GiB, (3) JSPI가 켜진 기본 실행에서는 Worker의 큰 스택이 소용없다
  (`jspi: false`로 해결), (4) 브라우저 로더·Worker 모드·실패 인스턴스 교체를 다시 짜야 한다, (5) 0.11.0인 제3자
  도구와 그 Emscripten 버전(6.0.9)에 묶인다.
- **판단**: 지금 빌드를 유지한다. 다시 볼 조건은 6장.
- **부수 발견**: 메인의 게이트 테스트 `testWasmMemory.test.mjs`(`ELK_LEAN_TEST_LARGE_MEMORY=1`)가 실패하고 있었다
  (4.7; 메인 `56b458c`에서 고침).

## 2. Lasm과 지금 빌드

| | 지금 WASM (`scripts/build_wasm.sh`) | Lasm 0.11.0 |
|---|---|---|
| Lean C | Lake가 만든 Elk C 767개 + 툴체인 소스에서 다시 만든 Init/Std C 793개 | Lake가 만든 C(`lake query <module>:c`) 중 프로그램이 닿는 것 |
| 런타임 | `.reference/lean4-v4.35.0` 소스의 런타임, GMP 없음, `LEAN_MIMALLOC`, LTO ABI 브리지, `uv_compat` | Lasm이 미리 빌드한 Lean 4.35.0 wasm64 런타임, GMP 없음 |
| 툴체인 | emsdk 6.0.13 (`.reference/emsdk`) | Lasm 캐시의 clang·wasm-ld·Binaryen(`wasm-opt -Oz`)·Emscripten 6.0.9 JS glue |
| 메모리 | `-sMEMORY64=2`(64비트 C를 32비트 메모리로), 초기 41.9 MiB(스택 16 MiB·초기 힙 16 MB), 최대 4 GB | Node 타깃: 진짜 wasm64(`MEMORY64=1`), 최대 8 GiB, pthreads·`PROXY_TO_PTHREAD`; edge 타깃: `MEMORY64=2`, 4 MiB에서 2 MiB씩 증가, 최대 2 GiB, C 스택 1 MiB, 단일 스레드 |
| 최적화 | Elk `-Os -flto=thin`, Init/Std `-Oz`, 링크 `-Oz -flto=thin`, `-ffp-contract=off` | release 프로필(`wasm-opt -Oz`; 세부 플래그는 Lasm이 정함, 확인 안 함) |
| JS 쪽 | `elk_lean_api.js`: 동기 함수 `layout_json` 등, 실패 시 `Error(message)`, 실패 인스턴스 교체 | `Lasm.JS`: `Function.ofFn2`로 만든 Promise 반환 함수를 `exportDefault`로 공개 |
| C shim | `elk_core_ffi.c`를 emcc로 | Lake `.trace`에서 컴파일 명령을 읽어 Lean의 clang으로 다시 컴파일(자동) |

Lasm이 쓰는 Lean은 공식 4.35.0(커밋 `eb6cafb7`)으로 elan의 툴체인과 같다. Lasm 빌드는 재현된다: 이 브랜치의 edge
빌드는 docstring만 다른 소스를 다른 디렉터리에서 먼저 빌드한 것과 `program.wasm`의 SHA-256까지 같았다.

## 3. 실험 구성

- `experiments/lasm/api/`(edge 타깃, `--target deno`): npm 백엔드와 같은 함수를 `Elk.Ffi` 그대로 내보낸다.
  npm 백엔드 대체 후보로 본 빌드다. 생성된 `deno/main.mjs`처럼 `startLean`으로 인스턴스를 띄워 Node·Deno에서
  부른다(`compare/backends.mjs`). edge 런타임은 웹 표준 JS만 써서 Node에서도 플래그 없이 돈다.
- `experiments/lasm/batch/`(Node 타깃): 목록을 배치하는 Lean `main`(텍스트 API, 시간은 Lean 안에서 잼). 비교용이다
  (npm 패키지는 Node에서 네이티브 애드온을 쓰므로 Node 전용 WASM은 실제 쓰임이 없다).
- 비교 기준: 네이티브 CLI `elk layout --sort-keys`, 지금 WASM `plugins/org.eclipse.elk.wasm/dist`(둘 다 메인
  체크아웃 `b0c06fe`의 산출물, `run.sh --artifacts`).
- 환경: Apple M3 Pro, macOS, Node 24.22.1(V8 13.6), Deno 2.9.8(V8 15.0), elk-models `ac5af2b`. 시간은 모델별로
  워밍업 1회 뒤 3회 평균의 합이다. 아래 수치는 `run.sh build compare` 최종 실행(2026-12-13 01:37)이고, 같은 날
  앞선 두 실행(수동 실행, 01:20 실행)과 결론이 같다.

## 4. 결과

### 4.1 정확도

| 비교 | 결과 |
|---|---|
| realworld 550개 vs 네이티브 CLI | 지금 WASM 550/550, Lasm edge 객체 경로 550/550(JSPI 켬·끔), 텍스트 경로 550/550, Lasm Node 타깃 1·8스레드 550/550, Deno에서 두 빌드 550/550 |
| npm 백엔드 API, Lasm edge vs 지금 WASM | `version` 1/1, `known_layout_algorithms`·`options`·`categories` 3/3, `layout_json_object` 550/550, `convert_elkt` 1,796/1,796, 인스턴스 재시작 0 |
| 깊은 재귀·포트 많은 노드 | 성공한 모든 경우 네이티브(또는 지금 WASM)와 같은 출력 |

### 4.2 크기

| 파일 | 원본 | gzip -9 | brotli |
|---|---|---|---|
| 지금 `elk_lean.wasm` | 21.76 MB | 4.15 MB | 2.38 MB |
| 지금 `elk_lean.cjs`(JS glue) | 69 KB | 19 KB | 17 KB |
| Lasm edge `program.wasm`(npm 백엔드 API 전부) | 22.55 MB | 4.16 MB | 2.36 MB |
| Lasm edge JS(`program.mjs`·`edge-start/host/js.mjs`) | 67 KB | 22 KB | 19 KB |
| Lasm Node `program.wasm`(`layoutJson`만) | 19.40 MB | 4.00 MB | 2.29 MB |
| Lasm Node JS(`program.cjs` + `host/`) | 265 KB + 8.7 MB | | |

### 4.3 속도 (realworld 550개, 모델별 3회 평균의 합; `/`의 앞뒤는 두 라운드)

| 비교 | 기준 | 대상 | 대상 / 기준 |
|---|---|---|---|
| Node: Lasm edge 객체 경로 / 지금 WASM(같은 경로) | 1.683 / 1.679 s | 1.922 / 1.817 s | 총합 1.142 / 1.082배(1라운드에 6.98배 모델 하나), 모델별 기하평균 1.111 / 1.090배, 중앙값 1.086 / 1.084배, p90 1.17 / 1.15배 |
| Node: 같은 것, Lasm `jspi: false` | 1.683 / 1.679 s | 1.816 / 1.820 s | 1.079 / 1.084배, 기하평균 1.090 / 1.091배 |
| Node: Lasm 텍스트 경로 / Lasm 객체 경로 | 1.922 / 1.817 s | 1.882 / 1.870 s | 0.979 / 1.029배(입구 차이는 작다) |
| Deno: Lasm edge / 지금 WASM | 1.940 s | 2.099 s | 1.082배, 기하평균 1.099배(앞선 실행 1.040배·1.07배) |
| Lasm Node 타깃 1스레드 / Lasm edge 텍스트 경로(같은 입구) | 1.882 s | 2.154 s | 1.144배, 기하평균 1.180배 |
| Lasm Node 타깃 8스레드 / Lasm edge 텍스트 경로 | 1.882 s | 1.798 s | 0.956배, 기하평균 1.108배(큰 계층 모델만 병렬 이득) |

- 네이티브 CLI는 같은 모델에서 1.16 s(지금 WASM 1.44배, `parity.cjs`).
- Node 타깃은 시간을 Lean 안에서 재므로 JS↔Wasm 문자열 복사가 빠져 있는데도 edge 텍스트 경로보다 14~18%
  느리다. 진짜 wasm64(`MEMORY64=1`)의 경계 검사 비용으로 추정한다(확인 안 함). 지금 WASM 대비로는 1스레드
  1.280배, 8스레드 1.069배(입구·측정 위치가 달라 참고값).
- 느린 원인은 조사하지 않았다(최적화 플래그·mimalloc 유무·`-ffp-contract`·ThinLTO 차이가 후보).

### 4.4 시작 비용과 메모리

| | 지금 WASM | Lasm edge |
|---|---|---|
| 모듈 로드·인스턴스화 | 79.3 ms | 컴파일 23.0 ms + 시작 61.8 ms |
| 첫 레이아웃(노드 2개·간선 1개; 둘 다 레이아웃 메타데이터 초기화 포함) | 119.3 ms | 116.4 ms |
| Wasm 메모리: 시작 직후 / realworld 3회 반복 | 41.9 / 41.9 MiB(평탄) | 8.3 / 17.9 MiB(평탄) |
| 프로세스 RSS(3회 뒤, 입력 문자열 포함) | 513 MiB | 443 MiB |
| 포트 5,000 / 8,000개 노드 | 555 / 1,372 MiB | 691 / 1,751 MiB(+25% / +28%; 할당기 차이로 추정) |
| 포트 10,000개 노드 | 성공, 3,853 MiB, 10.2 s | 실패(상한 2 GiB) |
| 포트 12,000개 노드 | 실패: `the WASM instance terminated … most likely out of memory (4096 MiB in use); create a new instance` | 실패 |

Lasm은 메모리가 바닥나면 Lean이 `INTERNAL PANIC: out of memory`를 출력하고 인스턴스가 멈춘다. 이때 JS가 받는
거부 값은 메시지가 `[object Object]`인 `Error`다. 다음 호출에서 인스턴스를 새로 띄우면(`compare/backends.mjs`가
생성된 `deno/main.mjs`처럼 함) 다시 동작한다. npm 백엔드로 쓰려면 지금 `elk_lean_api.js`처럼 알아볼 수 있는
메시지로 바꿔야 한다.

### 4.5 깊은 재귀 (mrtree 체인, 노드 수)

| 실행 | 지금 WASM | Lasm edge |
|---|---|---|
| Node 주 스레드(~1 MB 스택) | 2,000 성공, 4,000 넘침 | JSPI 켬·끔 모두 같음 |
| 64 MB Worker(npm Worker 모드의 스택) | 64,000 성공(580 ms) | **JSPI 기본값: 2,000 성공, 4,000 넘침**; `jspi: false`: 64,000 성공(646 ms) |
| Lasm Node 타깃 | — | 64,000 성공(엔진 스택 1 GiB, Worker 불필요) |

Lasm edge는 JSPI가 있는 엔진에서 Lean 호출을 JSPI 보조 스택(약 1 MiB 고정) 위에서 돌린다. 이 레이아웃은
JS Promise를 기다리지 않으므로 JSPI가 필요 없다. 실행 시 `startLean({ jspi: false })` 또는 빌드 시
`lasm build --suspend none`으로 끌 수 있다(후자는 시험하지 않음). C 스택 1 MiB는 64,000 노드에서도 넘치지
않았다.

### 4.6 빌드

| | 지금 WASM | Lasm |
|---|---|---|
| 빌드 시간 | 증분 약 4분(HISTORY 기록; 이번에 다시 재지 않음) | 처음 Node 타깃 5분 40초·edge 6분 8초, 소스만 바꾼 재빌드 2분 2초·4분 1초(`lake build` 뒤) |
| 툴체인 디스크 | emsdk 1.8 GB + Lean 소스 785 MB | Lasm 캐시 3.0 GB + `@lasm/cli` 714 MB |
| 막힌 점 | — | Lasm이 Lean을 `LEAN_STACK_SIZE_KB=8192`(`src/application-sources.mjs`, 옵션 없음)로 돌려 `LayeredMetaDataProvider.lean`에서 `Stack overflow detected. Aborting.`(16 MiB면 통과, `LEAN_NUM_THREADS=1`은 무관). elan의 Lake로 먼저 빌드하면 Lasm은 최신 `.olean`·`.c`를 그대로 쓴다 |
| 기타 | — | Lake 패키지 이름에 하이픈을 쓰면 `lake-manifest.json`에서 `«…»`가 필요(실험 프로젝트는 하이픈 없는 이름) |

### 4.7 부수 발견: 메인의 게이트 테스트

`plugins/org.eclipse.elk.js/test/testWasmMemory.test.mjs`의 게이트 테스트(`ELK_LEAN_TEST_LARGE_MEMORY=1`)는 새
인스턴스에서 포트 10,000개 노드가 메모리 부족으로 실패한다고 단정한다. 그런데 지금 WASM은 이 그래프를
3,853 MiB로 배치한다(4.4). 메인 체크아웃에서 이 테스트를 돌리면 `Missing expected rejection`으로 실패한다
(2026-12-13 확인). W3(2026-10-29, `-sMAXIMUM_MEMORY=4GB`) 때는 8,000 포트 통과·8,500 포트 실패였는데, 이후 메모리
개선으로 한계가 올라간 것으로 보인다. `plugins/org.eclipse.elk.js/README.md`의 "Limits"도 같은 내용이다.

메인 `56b458c`(2026-12-13)에서 고쳤고 이 브랜치에 병합했다: 다시 재 보니 10,500 포트까지 통과(4,096 MiB),
11,000부터 실패해, 테스트의 메모리 부족 그래프를 20,000 포트(약 8초 만에 실패)로 올리고 두 README의 한계를
지금 값으로 고쳤다. 같은 날 이 브랜치와 메인의 Windows CI가 fixture의 CRLF 체크아웃으로 실패한 것도 메인
`c0ba033`(`.gitattributes`)으로 고쳐 병합했다.

## 5. 판단

지금 빌드를 유지한다.

- 얻는 것: 직접 관리하는 emscripten 빌드(`tools/build.py`, ABI 브리지 `lean_wasm_runtime.cpp`, Init/Std C
  재생성, mimalloc 설정)가 없어지고 Lean 버전 갱신을 Lasm이 맡는다. 작은 그래프에서 Wasm 메모리가 적고(대부분
  초기 설정 차이), Node 타깃은 Lean `Task` 병렬을 쓸 수 있다(다만 npm 패키지의 Node 경로는 네이티브 애드온이라
  의미가 작다).
- 잃는 것: 약 8~10% 느림, 큰 그래프에서 메모리 25~28% 증가와 상한 절반(2 GiB), Lasm 쪽 고정값(Lean 컴파일러
  스택 8 MiB, C 스택 1 MiB, Emscripten 6.0.9)에 묶임, 브라우저용 로더·Worker 모드·실패 인스턴스 교체
  (`elk_lean_api.js`·`load-wasm.js`·`elk-worker.js`) 재작성, 빌드에 `lake build` 선행 단계 필요.

## 6. 다시 볼 조건과 남은 일

- Lasm에서 Lean 컴파일러 스택 크기를 정할 수 있게 되면(또는 기본값이 16 MiB 이상) 선행 `lake build`가
  필요 없다 — Lasm 이슈 후보.
- edge 타깃의 최대 메모리를 4 GB로 둘 수 있으면 지금 WASM과 같은 상한이 된다 — Lasm 이슈 후보.
- 메모리 부족 때의 거부 값(`Error("[object Object]")`) — Lasm 이슈 후보.
- 속도 차이(8~10%)와 큰 그래프의 메모리 차이(25~28%)의 원인: Lasm의 컴파일 플래그·할당기 확인.
- 시험하지 않은 것: 브라우저(Chrome)에서의 실행, `lasm build --suspend none`, `--target browser`·`wasi`,
  Linux 호스트, 데모(`plugins/org.eclipse.elk.live`) 연결.
