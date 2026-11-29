# ELK Layout Kernel for Pure Lean 4 (elk-lean) — AGENTS.md

## 프로젝트 목표
- ELK Layout Kernel Java 0.12.0(및 elkjs 0.12.0, elk-rs 0.12.1)을 순수 Lean 4로 포팅한다.
- 기능, API(JSON 입출력·옵션 메타데이터), 알고리즘을 동일하게 이식하고 데이터 모델/파일 구조를 Java 플러그인 구조와 대응시킨다.
- 동일 입력에 동일 출력, layered 프로세서 단계별 중간 상태도 동일하게 유지한다(elk-rs oracle 기준).
- 빌드/테스트/parity를 항상 통과 상태로 유지하고, 성능·메모리 회귀를 방지한다.
- CLI, NAPI(Node.js), WASM(브라우저/Node), elkjs 호환 npm 패키지를 제공한다.
- elk-live(ElkGraph Web)를 대체하는 서버 없는 브라우저 데모를 제공한다(Phase 10, 2026-11-01 사용자 승인: elk-lean WASM + 새 `.elkt` 변환 API `convertElkt`, `PLAN.md` 8.1).
- 라이선스는 Java 버전과 동일하게 유지한다(EPL-2.0 OR GPL-3.0-or-later).

## 문서 운영 원칙
- `PLAN.md`: 포팅 계획(목표, 기준 버전, 아키텍처 결정, 단계, 검증, 리스크). 설계 변경 시 함께 갱신한다.
- `AGENTS.md`(이 문서): 작업 방식, 품질 게이트, 작업 할당 규칙, 현재 핵심 우선순위만 관리한다. 심볼릭 링크나 `CLAUDE.md` 사본을 두지 않는다.
- `HISTORY.md`: 단계별 구현/검증/수치 변화/이슈 분석 등 진행 이력을 모두 기록한다.
- `TESTING.md`: 검증 환경 준비, 항목 명세, 절차, 릴리즈 체크리스트.
- `VERSIONING.md`: 버전 관리, 서브모듈/oracle 고정 정책.
- `PORTING.md`: Rust/Java → Lean 포팅 규약(타입 대응·모나드·속성·열거형·수치 의미론·정렬). `CHANGELOG.md`: 릴리스 노트. `docs/`: 설계·분석 노트(빌드 최적화, GMP, 병렬 레이아웃, 릴리스 예행, 무작위 그래프 견고성). `scripts/README.md`·`tests/README.md`: 디렉터리 안내. 환경 핀은 `mise.toml`(도구)·`lean-toolchain`(Lean), 셋업은 `scripts/setup_dev.sh`.
- 새 단계 완료 시 `HISTORY.md`를 먼저 갱신하고, 필요 시 `AGENTS.md`의 핵심 스냅샷만 동기화한다.
- 본문 설명은 한글로 작성한다(코드/명령어/식별자/경로는 원문 영문 유지).

## 자동 진행 규칙
- 사용자가 "계속 진행" 또는 "끝까지 진행"을 요청하면, `PLAN.md`의 현재 Phase 작업을 순서대로 진행한다.
- 막힘/불확실성만 짧게 질문하고, 그 외에는 추가 질문 없이 진행한다.
- 완전 구현이 어려운 항목은 최소 동작 + TODO(파일/테스트/명령 포함)를 남기고 다음 항목으로 진행한다.
- 테스트/빌드 실패 시 우선 수정하고 재시도한 뒤 계속 진행한다.
- 서브에이전트에 작업을 분배할 때는 "작업 할당 규칙"의 모델·effort 추정과 브리프 형식을 따른다.

## 작업 할당 규칙 (에이전트 모델·노력 추정)
- **작업 시작 시** 각 작업 항목을 아래 순서로 처리한다: (1) 범위·난이도·위험·의존성을 평가 → (2) 적절한 **에이전트 모델**과 **노력 수준(effort)** 을 추정해 기록 → (3) 서브에이전트에 할당(의존성 없는 항목은 병렬) → (4) 결과를 주 에이전트가 빌드·테스트·parity로 재검증한 뒤 수용.
- 추정 결과는 `HISTORY.md`의 해당 단계 "작업 할당표"(작업 / 대응 원본 파일 / 모델 / effort / 담당 / 결과)에 기록한다. 추정이 빗나가면(재작업, 시간 초과) 표에 실제값과 사유를 남기고 다음 추정에 반영한다.

| 모델 | 적합한 작업 | 기본 effort |
|---|---|---|
| `haiku` | 기계적 변환(상수/enum 목록, 파일 복사·이동, 포맷 변환), 단순 검색·집계, 스크립트 반복 실행, 문서 표 갱신 | low ~ medium |
| `sonnet` | 레퍼런스 코드와 규약이 확정된 **1:1 포팅**(한 작업당 Rust 500~3,000줄), 단위 테스트 이식, 메타데이터 등록 코드, 파서(elkt) 등 명세가 분명한 구현 | medium ~ high |
| `opus` | 복잡한 알고리즘 포팅(layered P3~P5, network simplex, spline/orthogonal routing, 노드 크기 계산), 설계 판단이 필요한 모듈, parity drift 원인 분석·디버깅, 코드리뷰 | high ~ xhigh |
| `fable`(주 에이전트) / `fork` | 아키텍처·규약 결정, 공통 기반 모듈, 서브에이전트 산출물 통합·최종 검증, 난해한 drift·성능 분석. `fork`는 현재 대화 컨텍스트(규약·결정 사항)를 공유해야 하는 작업에만 사용 | xhigh ~ max |

| effort | 기준 |
|---|---|
| `low` | 기계적 작업, 결과가 자동 검증되는 작업 |
| `medium` | 표준 1:1 포팅, 독립 모듈, 명확한 테스트 존재 |
| `high` | 여러 파일에 걸친 로직, 상태 모나드 설계가 필요한 프로세서, 테스트 보강 필요 |
| `xhigh` | 알고리즘 핵심부, 정밀 parity(단계별 trace 일치) 요구, 수치/순서 민감 코드 |
| `max` | 설계 결정, 원인 불명 drift, 성능 병목 분석 |

- **브리프 형식**(할당 시 반드시 포함): 목표와 범위, 대응 Rust/Java 파일 목록(경로), 따라야 할 규약 문서(`AGENTS.md`, `PLAN.md` 4장, 해당 플러그인 `PORTING.md`), 이미 확정된 설계·제외 사항, 빌드/테스트/parity 명령, 보고 형식.
- **보고 형식**(서브에이전트 → 주 에이전트): 변경 파일 목록, `lake build` 경고/오류 수, `lake test` 결과, parity 수치(모델 수/일치/드리프트), 남은 TODO와 사유, 규약 위반 가능성(`import Lean`, `panic!`, 불안정 정렬, 스냅샷 보유 갱신).
- 병렬화: 서로 의존하지 않는 플러그인/서브패키지는 동시에 할당한다. 규약(속성 시스템, 모나드, 그래프 모델)을 바꾸는 작업은 직렬로 주 에이전트가 수행한다.
- 하나의 할당은 한 번에 검증 가능한 크기(Rust 기준 ≤ 3,000줄, 프로세서 ≤ 10개)로 나눈다. 더 크면 분할한다.

## 단계별 상시 체크 (매 작업 단계)
1. 코드/문서 변경 직후 `lake build`를 실행한다.
2. 빌드 출력의 error/warning을 0건으로 맞춘 뒤 다음 단계로 진행한다(`set_option linter.* false`로 숨기지 않는다).
3. `lake test`를 실행한다.

## 품질 게이트 (단계 종료 시 필수)
1. 코드 변경 후 코드리뷰 실행
2. `lake build` (error/warning 0건)
3. `lake test` (failure 0건)
4. Parity 실행 및 통과률 확인 — 아래 두 가지 모두 필수 (상세: `TESTING.md`):
   - **Model parity**: 최종 레이아웃 출력 비교 (oracle elk-rs vs Lean layout JSON)
   - **Phase-step trace**: layered 프로세서별 중간 상태 비교
5. 성능 게이트: 기준선 대비 5% 이상 느려지면 원인 분석 후 진행
6. 문서 갱신: `AGENTS.md` 핵심 스냅샷의 parity 수치, `HISTORY.md` 변경 내역/수치
7. 커밋 (`<scope>: <summary>`)
8. 불가/예외 사항은 `HISTORY.md`에 사유와 대안을 기록

## Lean 코딩 규약 (핵심)
- 그래프 요소는 arena 배열 + typed id(`NodeId` 등)로만 참조한다. `IO.Ref` 상호 참조 객체 그래프 금지(순환 → 누수).
- 알고리즘 상태는 `StateRefT σ IO` 모나드로 다룬다. 상태 전체를 바인딩(`let g ← get`)한 채로 `modify`하지 않는다(배열 복사 발생). 요소 갱신은 `modifyNode id f` 류 헬퍼만 사용한다.
- `List` 대신 `Array`, 불안정 `Array.qsort` 대신 `stableSort`. 음수가 될 수 있는 정수는 `Int`.
- `panic!`/`unsafe`/`sorry` 금지, 예외는 `throw (IO.userError "<JavaExceptionClass>: msg")`.
- Java 클래스 1개 = Lean 파일 1개, 경로는 Java 패키지를 CamelCase 모듈로 변환. 공개 선언에는 docstring(원본 클래스/메서드명 포함).
- 열거형은 `elk_enum` 매크로로 선언한다(ordinal/Java 이름/`EnumSet` 코덱 자동 생성).
- 부동소수점 출력은 `Float.toShortest`(C shim), 파싱은 `strtod` 바인딩. Java 의미론이 다른 연산은 `Elk.Core.Util.Java` 헬퍼 사용.
- `import Lean` 금지(런타임 바이너리에 컴파일러가 링크됨). 매크로는 `Init` 수준 API만 사용한다.

## 현재 핵심 스냅샷 (2026-11-29 수치: ELK 0.12.1 포팅·전수 검증·성능 최적화 완료, `0.12.1` 릴리스 준비; Phase 0~10 완료, 0.12.0 게시 2026-11-02)
- **버전**: elk-lean `0.12.1`(릴리스 준비 완료; 직전 게시 `0.12.0` 2026-11-02: npm `@openedges/elk-lean` + 플랫폼 4개, 태그 `v0.12.0`), 레퍼런스 ELK/elkjs `0.12.1`, oracle elk-rs `0.12.1`(핀 `eb586b6d`; 로컬 `../elk-rs` HEAD `be2f0770` v0.12.3).
- **툴체인**: Lean `v4.35.0` / Lake 5.0(`lean-toolchain`, elan; `~/.elan/bin`은 셸 PATH 미수정: `export PATH=$HOME/.elan/bin:$PATH`, 활성화된 mise는 `mise.toml`의 `[env]`로 추가). JDK temurin 21.0.13+9·Maven 3.9.16·Node 24.22.1·Rust 1.97.1·Python 3.14.6은 루트 `mise.toml`에 고정(`mise trust && mise install`). 초기 셋업은 `sh scripts/setup_dev.sh`(= `mise run setup`; elan·툴체인·서브모듈·`lake build`·`lake test`를 멱등하게 수행, `--check`는 상태 보고만, `--only oracle|java-baseline|wasm-toolchain`은 `.reference/`·`../elk-rs`의 참조 환경 준비, `--no-mise`는 PATH의 도구 사용).
- **서브모듈 고정**: `external/elk` → `3aa3b9fb`(v0.12.1), `external/elkjs` → `624ae90a`(0.12.1), `external/elk-models` → `ac5af2ba`, `external/elk-live` → `cbf63a24`.
- **기준**: 결과(최종 출력·layered 단계별 상태)는 **ELK Java 0.12.1 미수정 아티팩트**(`scripts/run_java_baseline.sh`, JDK 21·Maven via mise, 기준값 `.reference/java-baseline/`), 성능은 **elk-rs**(`perf_benchmark`). elk-rs trace/model parity는 보조 검사로 유지(`.reference/elk-rs-target/release/`, `scripts/build_oracle.sh`). 스크립트는 worktree에서도 메인 체크아웃의 `.reference/`를 자동으로 찾는다.
- **완료**: Phase 0~10(7은 16차 라운드로 마감, 8은 `linux-x64-musl`·Windows 빌드 제외) + ELK `0.12.1` 업그레이드(`#1188` opposing self-loop 결정적 순서·`#1202` `GraphFeature.COMPOUND` 설명 검증·추가 성능 최적화 3파). layered 전 프로세서(P1~P5, intermediate 59개, components/compound/wrapping/self loops), Phase 5 전 알고리즘(force/stress, mrtree, radial, rectpacking, spore, disco, topdownpacking, vertiflex), `.elkt` 파서·`elk convert`, `elk bench`(elk-rs `perf_benchmark` rust_api와 동일 시나리오·CSV).
- **빌드 상태**: `lake build` 경고 0, `lake test` 17343 통과/0 실패(1 skip: BK oracle replay, `ELK_BK_ORACLE_TRACES` 필요; `lake test -- --suite <prefix>`로 부분 실행). npm `node --test` 73개 중 72 통과·1 skip(`ELK_LEAN_TEST_LARGE_MEMORY=1` 게이트; `convertElkt` 898개 × 2플래그 바이트 동일, `threads` 옵션 5개 포함), 브라우저 데모 `elk-lean-live@0.12.1` Node 테스트 106/106(예제 45/45 CLI 일치). Lean 변경 뒤 npm 테스트는 `build_ffi.sh` + `build_napi.sh --skip-ffi`로 애드온을, WASM 관련 테스트는 `build_wasm.sh`(증분 약 4분)로 WASM을 먼저 다시 만든다.
- **Java 정렬 재현**: `Elk.Core.Util.JavaSort`(`javaSortBy`/`javaSortByM`)는 JDK 21 `TimSort`를 비교 호출 순서까지 재현한다(차분 13,767/13,767, `scripts/run_timsort_diff.sh`). 비일관·부작용·예외 던지는 비교자(Java `Collections.sort` 유래)에만 쓰고 일관 비교자는 `stableSort`를 유지한다. elk-rs 재현용 `rustSortBy`는 결과 기준이 Java인 지점에서는 `javaSortBy`로 바꾼다.
- **Parity(ELK Java 0.12.1 기준)**: 코퍼스 1,998개 중 1,997개 비교(1건은 양쪽 동일 예외): 최종 출력 정확 일치(tol 0) **1,996/1,997**(유일한 드리프트 1건은 Java가 NaN을 내는 의도적 예외 ticket 213뿐; `#1188`로 Java 0.12.1 정방향 vs 역순 기하 변동 0건). 병렬 3모드(`ELK_LEAN_THREADS=1`·기본·`ELK_LEAN_PAR_MIN_WORK=0`) 및 ThinLTO 릴리스 CLI 출력 1,997/1,997 바이트 동일. 단계별 trace(tol 0, 엄격 순서): **1,823/1,997** 전 단계 정확 일치(self-loop trace 드리프트 0건; 나머지 174는 모두 Java 측 요인: 170 비유한 중간 포트 좌표·4 `PartitionMidprocessor` 포트 순서). ELK Text 경로(`mise run parity:elkt`): 로더 **897/897**, end-to-end **894/897**(남은 2건은 Java EMF/JSON 경로 차이 `701_portLabels`·`724_includeChildrenModelOrder`). 무작위 그래프 9종(`s,v,d,o,p,c,h,w,x`, 49,802개): **36,078/36,248(99.53%)** 정확 일치(`s` 100%·`p` 100%·`v`/`d` 99.97%·`w` 99.79%·`h` 99.69%·`o` 99.77%·`c` 99.35%·`x` 97.37%).
- **Parity(elk-rs 보조)**: 핀 `eb586b6d` 기준 model parity(1e-6) 1447/1447, strict trace 1447/1447(로컬 `../elk-rs` `be2f0770` v0.12.3/ELK 0.12.2 기준으로는 model 1446/1447 — 유일한 1건 `273_insideSelfLoopsWithLabels`는 0.12.2 변경이며 ELK Java 0.12.1과는 tol 0 일치 — strict trace 1447/1447). 바이트 일치는 1060/1447이며 나머지 차이는 `-0.0`/스냅·≤4e-12 값 차이뿐 — elk-rs 바이트 일치는 더 이상 게이트가 아니다.
- **성능**: 합성 26개 시나리오 lean/rust_api 기하평균 **0.70~0.71배**(16차 마감 유휴 기준 0.71배; 0.12.1 추가 최적화 3파: 1파 `StressMajorization` CSR/단일삽입 Dijkstra/증명 `uget`으로 유휴 A/B `stress_xlarge` 186.73→174.19 ms(−6.7%, 0.96배; 전 26시나리오 `rust_api` 우세 달성), 2파 P5 Orthogonal `FloatArray`·바이어스 `Nat` 사이클 검출·위상 번호, 3파 `BinaryIndexedTree` unchecked 루프·`CrossingsCounter` 스탬프 `Nat`·`AbstractBarycenterPortDistributor` EW/밀집 특수화로 `layered_xlarge` 명령 수 47.66B→43.86B(2파 대비 −8.0%, 0.12.0 대비 10%+ 절감)·ThinLTO 무-GMP 릴리스 CLI 부하 중에도 `layered_xlarge` 249.6 ms·`stress_xlarge` 166.9 ms; 2026-11-29 전체 벤치마크 시점 호스트 외부 부하 8~10 때문에 `tests/perf/report.md`·`baseline_lean_api.csv`는 16차 유휴 최솟값 기준선 유지). 메모리: 50 vs 500회(1,000 레이아웃) RSS 18.32→18.38 MB 평탄; 직교 라우터 의존성 표 패킹(ORM)으로 포트 N개 노드 최대 RSS 1,000개 60→48 MB·2,000개 191→126 MB·5,000개 1,182→648 MB.
- **Phase 8**: C API(`elk_lean.h`)·NAPI 애드온·npm 패키지(JS 테스트 72/73(1 skip), WASM 3모드·깊은 재귀 Worker 모드·`threads` 옵션 포함; 애드온 vs CLI 1447/1448 바이트 일치)·WASM(realworld 550/550, 네이티브 대비 약 1.4배, npm 로더 연결 완료, `MEMORY64=2` 유지 결정, 최대 메모리 4 GB + 실패 인스턴스 자동 교체)·릴리스 문서(`CHANGELOG.md` 0.12.0, `docs/release-dry-run-0.12.0.md`) 완료; CI·릴리스는 2026-11-02 GitHub Actions로(아래 **CI·릴리스** 항목). GMP(LGPL) 검토 완료(`docs/gmp-licensing.md`): 배포 산출물은 `ELK_NO_GMP=1`(GMP 없는 Lean 런타임, `scripts/build_runtime_nogmp.sh`)로 만들고 `__gmp` 심볼 0건을 게이트로 둔다. 남은 일: `linux-x64-musl`·Windows 빌드(툴체인·스크립트 분기 없음). npm 첫 게시와 trusted publisher 등록은 2026-11-02 완료(아래 **CI·릴리스** 항목).
- **Phase 10(브라우저 데모, 2026-11-01 완료)**: 새 공개 API `convertElkt`(`.elkt` → ELK JSON; Lean `Elk.Api.ConvertApi` = CLI `elk convert`의 구현, C `elk_lean_convert_elkt(_flags)`, NAPI `convert_elkt`, WASM `backend.convert_elkt`, npm `elk.convertElkt(text, { defaults })` 4모드; 898개 `.elkt` × 2플래그가 애드온·WASM에서 `elk convert`와 바이트 동일)와 `elk options --choices`(ENUM 리터럴, 기본 출력 불변). 데모 `plugins/org.eclipse.elk.live`(TypeScript 5.9·Vite 8·monaco-editor 0.57·sprotty 1.4, `elk-lean` WASM `workerUrl` 모드): `.elkt` 강조·파서 오류 마커·옵션/값 자동완성(hover 카드는 원본에 없어 두지 않음), 디바운스 편집→변환→레이아웃→sprotty, elk-models 예제 45개 메뉴, JSON 입력 모드, elk-live 호환 링크, SVG/JSON export, 다크 모드; `npm test` = Node 스모크(예제 45/45 CLI와 동일) + Playwright(스크래치 설치 `PLAYWRIGHT_CORE=`, 저장소 미추가) = 122/122(Xtext 접기 fixture 94 포함); 지원 브라우저는 README(Chrome 156 검증, Firefox·Safari 미검증); 데모는 `pages.yml`이 `main` 푸시마다 GitHub Pages(`https://openedges.github.io/elk-lean/`)에 배포한다. Lean 변경 뒤에는 `build_ffi.sh`·`build_napi.sh --skip-ffi`·`build_wasm.sh` 재빌드 뒤 `plugins/org.eclipse.elk.live`에서 `npm ci && npm run build && npm test`. 2026-11-02 LIVE3: elk-live와 같은 4페이지 구성(`index.html` 랜딩·`elkgraph.html`·`json.html`(JSON5)·`examples.html`(카테고리 TOC·`?e=`)), 공통 모듈 `src/app/*`, 옛 단일 페이지 링크는 리다이렉트; 비교용 elk-live 원본은 `.reference/elk-live/`에서 로컬 실행(공식 사이트 점검 모드; 서버 Temurin 17 + ELK 0.12.0 릴리스, 포트 8080). 같은 날 LIVE3 후속 8~11(`HISTORY.md`): 편집기·다이어그램의 보이는 동작과 모양을 로컬 원본과 **계산 스타일 단위**로 맞춤 — Monaco 0.14 동작(원본 `.elkt` 문법 그대로, occurrence 강조·괄호 쌍 색·sticky scroll·공백 점·hover 카드 없음), 접기 범위는 Xtext 언어 서버의 `textDocument/foldingRange`와 동일(`src/editor/elkt-folding.ts`; 서버 응답 fixture 유효 85/85 정확, 아이콘은 Monaco 0.14 상자, 접힌 줄 배경 없음), 다크 모드는 원본처럼 편집기·사이드바 CSS 반전(`vs-dark` 아님), 브랜드·사이드패널 링크(모서리·포커스 halo)·다이어그램 포커스 링은 Bootstrap 5.0.0 값; examples 사이드패널 들여쓰기는 원본(Bootstrap 5.0.0, `pl-N` 무효)과 같이 없음 — Bootstrap 4 시절 모습은 사용자 결정(2026-11-02)으로 미채택.
- **CI·릴리스(GitHub, 2026-11-02 사용자 지시 — `gitlab.chipsketch.com` 대신 `github.com/openedges/elk-lean`; 배포는 GitHub Release·npm, Lean은 Reservoir 색인, cargo 없음)**: `.github/workflows/` — `ci.yml`(푸시·PR: Linux x64·macOS arm64 `lake build` 경고 0·`lake test`·no-GMP C API·애드온·npm 테스트, WASM, 데모 헤드리스 Chrome), `release.yml`(`v*` 태그: darwin-arm64/x64·linux-x64/arm64 번들(릴리스 CLI·C API·애드온)·WASM 번들, npm trusted publishing(환경 `npm`), GitHub Release; 수동 실행 = dry run), `pages.yml`(`main` → Pages 데모), `parity.yml`(수동·주간, `.github/scripts/parity_gate.sh` 최소 일치 수: Java exact ≥ 1,870, ELK Text 로더 정확, end-to-end ≥ 890, elk-rs 1,447), `perf.yml`(수동, 정보용). 공통 핀은 composite action `pins`가 `lean-toolchain`·`mise.toml`·`build_wasm.sh`에서 읽는다. npm 이름은 `@openedges/elk-lean`·`@openedges/elk-lean-<triple>`(darwin-arm64·darwin-x64·linux-x64-gnu·linux-arm64-gnu; musl·win32는 템플릿), `private` 제거, `scripts/bump_version.py --check`가 lakefile·`Api.lean`·매니페스트 버전 일치를 검사, `scripts/publish_npm.sh`가 등록된 버전을 건너뛴다. 첫 게시(0.12.0, 2026-11-02)는 사용자가 수동으로 했고(trusted publisher는 기존 패키지에만 등록 가능) 이후 버전은 워크플로가 게시한다. `LICENSE`는 EPL-2.0 본문만(GitHub·Reservoir 라이선스 인식; ELK 상류 notice는 `NOTICE`로), `lakefile.lean`에 Reservoir 메타데이터(description·keywords·homepage·license·licenseFiles·readmeFile). 유지보수자 수동 단계(2026-11-02 완료): npm 첫 게시·trusted publisher 5개 등록·GitHub 환경 `npm`·Pages 소스 Actions·별 2개(Reservoir 색인 조건 충족). Linux 산출물은 시스템 `c++` + 정적 libstdc++/libgcc 링크(런타임 initial-exec TLS)라 ubuntu-latest의 glibc 이상 필요(`PLAN.md` 8.2). 상태(2026-11-02): `ci.yml` 4차 녹색(Lean linux-x64·darwin-arm64, WASM, 데모), `parity.yml` 녹색, Pages 배포 성공, 릴리스 리허설 3(`db20b23`) 전부 통과(네 플랫폼 번들·WASM·npm dry run), 태그 `v0.12.0`의 `release.yml`(run 41426107992) 성공·GitHub Release 자산 9개(npm 잡은 게시된 버전을 건너뜀); 그 뒤 `main`의 `ci.yml`·`pages.yml` 녹색(`d225ba3`), 주간 `parity.yml` 2026-11-09 녹색. 미해결: musl·Windows 빌드, 릴리스 CLI PGO(CI는 ThinLTO만), Linux glibc 하한 낮추기.
- **무작위 입력 Java parity(최우선, HX 발견·RJ2 분류)**: `sh scripts/run_random_java_parity.sh <out>`(seed 1~10 × 600, s/v/d 세트, 약 5분)로 잰다. v 세트 양쪽 성공 5,761 중 정확 일치 616(10.7%) → RJ1 1,995 → SEC 2,383 → OPT 4,374 → LNODE·LEDGE 5,090 → FEL 5,287 → P3J 5,297 → RJ3 5,709 → SPV **5,711(99.1%)**; s 세트 1,197/1,205(99.3%), o(옵션 중심) 5,224/5,236(99.8%), p(P3 변형) 1,359/1,373(HMO 뒤 Java와 결과 집합 동일: 1,373 ok/428 예외), c(DisCo) 5,067~5,073/5,104(99.4%; Java를 다시 실행할 때마다 DisCo `HashMap` identity 순서로 바뀌고 Lean 출력은 동일), h(계층 model order, HMO가 편입) 2,175/2,271 정확·예외 문구 3,718/3,721·StackOverflow 8/8(남은 99건은 전부 Java 실행 컨텍스트 의존: 새 JVM·역순·`-XX:hashCode=N` 중 적어도 한 컨텍스트와 Lean이 일치), **w(wrapping·comment box·hypernode·edge/end 라벨·spline·BK 정렬, 15차 COV가 편입) 5,481/5,652 정확·예외 문구 347/348·결과 종류 불일치 0**(남은 171건은 `SelfHyperLoop.slPortsBySide`·`EndLabelSorter`의 identity hash 순서, 3건은 Java `NaN` 표기·fast-throw), **x(external port: 복합 노드 포트·제약·라벨·계층 교차 간선·inside self loop·interactive, 16차 EXT가 편입) 3,577/3,885 정확·예외 문구 2,098/2,108(재실행 1,876: 차이는 HotSpot fast-throw NPE 226건)·결과 종류 불일치 7(전부 Java NaN 유래)**(남은 차이는 self loop identity hash 194+13, 크기 0 복합 노드 FIXED_RATIO 외부 포트의 Java ±∞/NaN 98 — 정책상 비재현)(`--sets s,v,d,o,p,c,h,w,x`); Java 예외의 클래스·문구 일치 s 4,793/4,793·v 227/227·d 227/227·o 745/745·p 428/428(전부; c는 병렬 스트림 워커·JIT fast-throw(문구 없는 NPE) 46~66건만 제외); 합성 26개 vs Java 23/26(radial 3). **정책**: Java의 JSON 경로처럼 엔진은 옵션 범위를 검증하지 않는다(DIS); 결정적·사용자 가시 Java 예외는 문구까지 재현하고 JVM 컨텍스트·identity hash·스레드 경쟁·힙 크기 의존 결과만 "재현 불가"로 문서화한다(ticket 213 NaN은 유한 결과 유지 예외). 남은 차이(`tests/random_parity/report.md`, `docs/robustness-random-graphs.md` §8~§20): 재현 불가 — radial 다음 레벨 `HashSet` identity 순서(합성 3·o 4), layered의 JVM 실행 컨텍스트/identity hash(단일 JVM에서는 일치), Gson `NaN` vs `null` 표기, `WEDGE_COMPACTION` 비종료(Java도), SPOrE 동일 중심 노드의 `Math.random()` 지터, DisCo extension 간선 2개 이상 포트의 `HashMap` identity 순서·병렬 스트림 워커의 예외 문구; greedy switch `BetweenLayerEdgeTwoNodeCrossingsCounter.addAdjacencyOf` NPE는 GS에서, 계층 model-order 세트 `h`의 결정적 잔여(`SCCNodeTypeCycleBreaker`의 선호 group id가 박싱 `Integer` `==` — 미설정은 절대 불일치, 설정값은 `[-128,127]` 캐시 안에서만 일치; `BKCompactor` 놓이지 않은 클래스의 `null` 시프트 NPE; Coffman–Graham·longest path DFS 순환의 `StackOverflowError`; 빈 중첩 그래프 층 sweep AIOOBE; 계층 간선 offset의 Java 덧셈 순서)는 HMO에서 Java와 같게 고쳐 **무작위·변형·계층 세트 전부에서 결정적 차이는 소진**되었고(§20; 의심 사례는 새 JVM과 `-XX:+UnlockExperimentalVMOptions -XX:hashCode=N`으로 컨텍스트 의존 여부를 가장 싸게 가른다), 15차 COV는 코퍼스·무작위 세트가 쓰지 않던 기능(wrapping·comment box·hypernode·edge/end 라벨·spline·BK 정렬·객체형 옵션 거부)의 결정적 차이 20여 종(§21: `applyCuts` 원래 층 인덱스, aspect ratio 기본 `1.6f`, `EndLabelSorter` Java 클래스, `LabelDummySwitcher`·`LongEdgeJoiner`·`Spacings`·P3 빈 층의 Java 예외, comment 포트 스캔, ORIGIN 간선 두께, hypernode 첫 junction point 등)을 고쳐 모듈의 "elk-rs 동작을 따름" 메모 17건을 모두 해소했다(Java 변경 11·공개 API 도달 불가 3(`labelManager`는 Java JSON importer도 거부)·관측 불가 2·이미 Java 1). 계층 노드 변환은 Java의 BFS 순서로 바꿨고 출력 변화는 없다(16,008개 추가 입력 바이트 동일). 수치 함수는 `Core/Util/Java.lean`의 `javaLog/javaSin/javaCos/javaAsin/javaAtan/javaAtan2/javaAcos`(fdlibm·HotSpot 스텁 비트 일치; ELK Java의 trig 호출 24곳 전부 경유)와 Java `HashSet` 순회 순서가 결과를 정하는 곳에서는 `Elk.Core.Util.JavaHashSet`을 쓴다. 약 94%는 elk-rs도 같은 결과를 내는 상속 차이다. 결과 기준은 Java이므로 elk-rs 보조 parity가 떨어지더라도 Java를 따르고 그 지점을 "oracle 특이점"으로 기록한다.
- **릴리스 빌드(16차 BLD)**: `scripts/build_release.sh`는 Lake의 생성 C와 no-GMP 런타임을 ThinLTO로 묶고 `.reference/pgo/`의 프로파일로 PGO를 적용한다(Force 플러그인은 `ELK_PGO_EXCLUDE` 기본 제외). Lake 개발 빌드 대비 합성 벽시계 0.857·명령 수 0.833, 코퍼스 총합 0.80, 출력 바이트 동일, `__gmp` 0; 릴리스 바이너리의 elk-rs 대비 수치는 `tests/perf/release/report.md`(16차 마감 0.60배, 코퍼스 총합 0.72배·기하평균 0.65배), Lake 빌드 수치는 `tests/perf/report.md`(두 기준선은 따로 유지). WASM은 링크만 `-Oz`(−6%), LTO/closure는 불가. 상세·시도 목록 `docs/build-optimization.md`.
- **병렬 레이아웃(16차 PAR, `docs/parallel-layout.md`)**: `RecursiveGraphLayoutEngine`의 형제 루프가 독립 형제 하위 트리를 Lean `Task`에서 레이아웃하고 형제 순서대로 검사·병합한다(`Elk.Core.Parallel`; arena 값 포크, O(N) 소유 표, `withPtrEq` 검사, 위반 시 순차 폴백; layered 연결 성분은 공유 `Random` 때문에 불가로 종결). 결과는 모드와 무관하게 바이트 동일(순차 `ELK_LEAN_THREADS=1`·기본·강제 `ELK_LEAN_PAR_MIN_WORK=0`: Java 코퍼스 1,997·trace 196,407 파일; 무작위 9세트 49,802개는 PAR 이전 순차 실행과 기본 모드가 동일, h·w·v 18,000개는 강제 모드도 동일). 기본값: CLI `layout`/`batch` 병렬(`ELK_LEAN_THREADS` 또는 `min(코어, 8)`, `--threads N`; trace 모드·디버그 출력·비 null 모니터는 순차), `elk bench` 순차(elk-rs `rust_api`가 단일 스레드), C API `elk_lean_init_threads(n)`/`elk_lean_layout_json_threads`, NAPI 병렬·npm `threads` 옵션, WASM·Lean 라이브러리 순차. 임계값 25요소. 성능(유휴, `--threads 8` bench): 코퍼스 총합 시간 순차의 0.85배(1.17배 빠름)·ptolemy 계층 531개 0.71배(1.40배); 에이전트 측정 ptolemy 계층 256개 1.39배(20 ms 이상 1.93배)·생성 큰 계층 2.3~3.2배, 순차 명령 수 ±0.5%, 기본 모드 코퍼스 명령 수 +1.6%, RSS 최대 +22%. 남은 일: `INCLUDE_CHILDREN` BFS 안의 단위, 구간별 O(N) 표, Linux 성능 측정(동작·스레드 수별 바이트 동일은 Linux x64 CI에서 확인).
- **다음 우선순위**(4~12차 라운드 전부 병합: P3L·FL·HX·W3·TS·RJ1·RJ2·SEC·OPT·LNODE·LEDGE·FEL·PR·P3J·NIK·RJ3·SPV·LM·DIS·GS·JSN·HMO·P3P·ORM): (1) **16차 라운드 완료(사용자 지시 2026-11-01, 마감 2026-11-02 유휴 측정)**: 성능 라운드 종료 결정을 철회하고 가능한 최적화를 모두 적용했다(결과 동일·순수 Lean 유지): 1파 BLD(빌드·런타임: ThinLTO+PGO 릴리스 빌드·WASM `-Oz`; 병합 `5962504`) + FIX(작은 모델 고정 비용: assembler 캐시·`PropertyMap`·LabelAndNodeSize arena fast path·16번 잔여; `a0ec151`), 2파 EXT(external port Java parity 세트 `x`, 결정적 차이 13건; `df4cffe`) + P3R(P3 잔여·ticket 213 `combine`·P5 직교; `6018547`), 3파 PAR(독립 형제 하위 그래프의 병렬 레이아웃, 순차·기본·강제 모드 바이트 동일; `299a23b`; layered 연결 성분은 Java처럼 `Random` 하나를 공유해 병렬화 불가로 종결). 남은 선택 TODO: PAR `docs/parallel-layout.md` §9(`INCLUDE_CHILDREN` BFS 안의 단위, 구간별 O(N) 소유 표·검사, 청크 균형 가중, Linux 성능 측정), Forster `processConstraints` SoA, hyperedge counter 잔여, P5 직교 `breakNonCriticalCycles`, `ForsterM.lastIndexOf` vs Java `indexOf` 확인, Darwin TLS 런타임 패치 아이디어(`docs/build-optimization.md`). 14차 마감 때의 종료 결정 기록: 15차 후보였던 그래프당 고정 비용 약 7%(`AlgorithmAssembler`·`LayoutProcessorConfiguration`), P3 잔여(`411`의 Forster `processConstraints` 10%·스냅샷 경로 층 간 계수 4%·`process` 끝 상태 해제), `PropertyMap.indexFrom` 호출 지점(2.7%), 16번 계열 잔여 14지점(`scripts/perf/scan_modify_order.py`), LabelAndNodeSize 어댑터 경로의 arena fast path, ticket 213 `ComponentsProcessor.combine` 잔여 30%, P5 직교 잔여(`breakNonCriticalCycles`/`HyperEdgeCycleDetector`·`createDependencies`), `Initializable` 직접 디스패치는 착수하지 않는다(이 목록은 16차 FIX·P3R에서 다뤘고 남은 잔여는 위 선택 TODO). 당시 보류한 릴리스 결정은 Phase 9에서 정리됐다: GitHub 호스트 러너(러너 태그·이미지 레지스트리 불필요), `linux-x64-musl`·`win32-x64-msvc`는 템플릿 유지, `"private": true` 제거·0.12.0 게시. 남은 보류: 루트/npm `NOTICE` 분기·`LICENSE.md` GPL 전문. (2) 선택 항목 완료(사용자 승인 2026-11-01, 병합본 `7d9bdd4`): trace 단계 이름은 전부 Java 클래스 이름(TRN: `BFSNodeOrderCycleBreaker`/`DFSNodeOrderCycleBreaker`/`SCCNodeTypeCycleBreaker`/`SCConnectivity`/`HypernodesProcessor`; elk-rs 보조 비교는 `scripts/compare_phase_traces.py`의 `_PROCESSOR_ALIASES`로 양쪽을 Java 이름으로 정규화, 1447/1447 유지; 다섯 전략 입력의 Java 단계별 비교 5/5 일치), Float 리터럴 상수는 공용 `Elk.Core.Util.FloatConst`(FLC; 관용구 8·17번의 모듈별 `private def fl…` 대신 import, 생성 C `ofSciImpl` 0건 유지). (2b) 15차 커버리지 라운드 완료(병합본 `fb91609`): 세트 `w` 편입, 결정적 차이 수정, 모듈 메모 17건 해소, `CHANGELOG.md` "Known differences" 갱신. 남은 TODO(선택): `.elkt` 로더의 객체형 옵션 처리(Java 텍스트 포맷 동작 확인 필요), compaction `SpecialSpacingsHandler`의 미설정 spacing(Java NPE)·외부 포트 세로 spacing(post-compaction은 생성기 밖). 비유한 수 표기(`null` vs Gson `NaN`)와 ticket 213 유한 결과는 사용자 결정 없음 → 현행 유지. (2c) Phase 10 브라우저 데모 완료(병합본 `29f0306`; GitHub Pages 배포는 2026-11-02부터 `pages.yml`; 남은 것: Firefox·Safari 검증). (3) 릴리스 0.12.0 완료(2026-11-02: npm 게시, 태그 `v0.12.0` → `release.yml`); 다음 릴리스는 `bump_version.py` → CHANGELOG → 태그만(`VERSIONING.md` "Releases"). 남은 릴리스 과제: musl·Windows 빌드, Linux glibc 하한, 릴리스 CLI PGO. (4) 검증 공백 해소(2026-11-02): `.elkt` 로더 parity(`run_elkt_loader_parity.sh`, 897/897)와 end-to-end parity(`run_elkt_layout_parity.sh`, elk-live와 같은 EMF 직접 레이아웃, 893/897; 드리프트 3 = self-loop identity hash 1 + Java EMF/JSON 경로 자체 차이 2(`701_portLabels`·`724_includeChildrenModelOrder`: 단계별 trace 일치, 최종 굽힘점만 다름 — ELK 후처리/export 조사 TODO))가 게이트에 추가됐다(`mise run parity:elkt`). 이 기계에는 컨테이너 런타임(Docker/Podman/Colima)이 없어 Linux 빌드는 CI 러너에서만 검증할 수 있다. interactive 모델 3개의 trace 모드 차이는 루트 알고리즘 강제(layered)에 의한 의도된 동작으로 종결.
- **작업 위치 규칙**: 서브에이전트는 worktree에서만 작업한다. worktree가 사라지면 메인 체크아웃으로 옮기지 말고 보고하게 한다(공유 체크아웃에서의 동시 작업은 커밋 범위 혼동을 일으킨다).

## 기본 실행 명령
- 초기 셋업: `mise trust && mise install && mise run setup`(또는 `sh scripts/setup_dev.sh`; `--check` 상태 확인, `--only oracle|java-baseline|wasm-toolchain` 참조 환경, `--no-mise` PATH 도구 사용)
- 빌드/테스트: `lake build && lake test`
- CLI: `.lake/build/bin/elk --version`
- 병렬 레이아웃: `elk layout --threads N INPUT`(기본 `ELK_LEAN_THREADS` 또는 `min(코어, 8)`, `1` = 순차; `elk bench`는 기본 순차), 모드 간 동일성 확인은 `ELK_LEAN_THREADS=1`·`ELK_LEAN_PAR_MIN_WORK=0`으로 `run_java_parity.sh`를 다시 돌려 `lean/*.json` md5 비교, `ELK_LEAN_PAR_STATS=1`로 병렬 구간 수 출력
- 릴리스 빌드(ThinLTO+PGO, no-GMP): `sh scripts/build_release.sh [--check]` → `.lake/build/release/bin/elk`(프로파일 `.reference/pgo/*.profdata`는 `sh scripts/build_pgo.sh`로 재생성, 약 7분); 애드온 릴리스 `sh scripts/build_napi.sh --release`; 릴리스 성능 `ELK_LEAN_BIN=.lake/build/release/bin/elk sh scripts/run_perf_benchmark.sh 20 3 tests/perf/release`(기준선은 `tests/perf/release/`에 별도)
- 릴리스: `python3 scripts/bump_version.py --check`(버전 일치) / `python3 scripts/bump_version.py X.Y.Z`; 태그 `git tag -a vX.Y.Z -m "elk-lean X.Y.Z" && git push github main vX.Y.Z` → `release.yml`; npm 리허설 `sh scripts/publish_npm.sh --dry-run --expect-version X.Y.Z`; CI 상태 `gh run list -R openedges/elk-lean`
- oracle 재빌드: `sh scripts/build_oracle.sh`
- oracle 단일 모델 실행: `sh scripts/oracle_layout.sh <input.json> <out.json> [trace_dir]`
- Java 기준값: `sh scripts/run_java_baseline.sh external/elk-models .reference/java-baseline/corpus [--trace true] [--reverse true]`
- Java 결과 parity: `sh scripts/run_java_parity.sh .reference/java-baseline/corpus tests/tmp/java_parity`; 단계별: `sh scripts/run_java_trace_parity.sh external/elk-models tests/tmp/java_trace`
- ELK Text 경로 parity(로더·end-to-end, elk-live 기본값): `mise run parity:elkt` = `sh scripts/run_elkt_loader_parity.sh external/elk-models .reference/java-baseline/corpus tests/tmp/elkt_loader` + `sh scripts/run_elkt_layout_parity.sh external/elk-models tests/tmp/elkt_layout`
- elk-rs model parity: `sh scripts/run_model_parity.sh external/elk-models tests/model_parity` + `sh scripts/compare_bytes.sh tests/model_parity`
- elk-rs phase-step trace parity: `sh scripts/run_trace_parity.sh external/elk-models tests/tmp/trace_corpus [--limit N --filter S]`(단일 모델: `scripts/run_phase_trace_parity.sh`)
- 성능: `sh scripts/run_perf_benchmark.sh [iterations] [warmup] [out_dir]`(oracle rust_api/rust_native vs `elk bench`, `tests/perf/report.md`; `baseline_lean_api.csv`가 있으면 5% 회귀 게이트)

## 외부 모듈 정책
- `external/*`는 상류 레퍼런스 서브모듈이며 수정하지 않는다.
- `../elk-rs`는 읽기 전용 레퍼런스다. 빌드 산출물은 `CARGO_TARGET_DIR=.reference/elk-rs-target`으로 격리한다.

## 진행 기록 위치
- 상세 진행 이력/완료 단계/드리프트 분석/실험 로그/TODO: `HISTORY.md`
