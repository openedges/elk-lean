# elk-lean 포팅 계획서

- 문서 버전: 2026-11-30 (ELK 0.12.2 업그레이드·최적화·전수 검증 완료, `0.12.2` 릴리스 준비; Phase 0~10 완료, `0.12.1` Windows 포함 게시 2026-11-30)
- 대상: Eclipse Layout Kernel(ELK) **0.12.2**의 순수 Lean 4 포팅
- 관련 문서: `AGENTS.md`(작업 방식·품질 게이트·작업 할당 규칙), `HISTORY.md`(진행 이력), `TESTING.md`(검증 절차), `VERSIONING.md`(버전/핀 정책), `PORTING.md`(포팅 규약), `CHANGELOG.md`(릴리스 노트), `docs/`(설계·분석 노트), `scripts/README.md`·`tests/README.md`(디렉터리 안내), 환경 핀 `mise.toml`·`lean-toolchain`

---

## 1. 목표

1. **기능 동등성**: ELK Java 0.12.2 / elkjs 0.12.2 / elk-rs 0.12.2가 제공하는 레이아웃 알고리즘과 옵션 메타데이터를 동일하게 제공한다.
2. **출력 동등성(기준: ELK Java 0.12.2)**: 동일한 ELK JSON 입력에 대해 노드 좌표, 엣지 섹션/벤드포인트/정션포인트, 라벨 위치, 그래프 크기를 수정하지 않은 ELK Java 0.12.2(Maven Central 아티팩트)과 값 단위로 정확히(허용오차 0) 산출한다. Java 자체가 실행 컨텍스트(identity hash 순서)에 따라 결과가 달라지는 모델은 Java가 내는 결과 중 하나(열거형 순서)로 고정한다.
3. **단계별 동등성(기준: ELK Java)**: layered 알고리즘의 모든 프로세서(20~140단계) 실행 직후 중간 상태(phase-step trace)가 ELK Java의 상태와 일치한다. elk-rs trace는 보조 기준(엄격 순서 비교)으로 유지한다.
4. **성능·메모리(기준: elk-rs)**: elk-rs 수준을 목표로 한다. 순환 참조 없는 arena 설계로 메모리 누수를 구조적으로 배제하고, hot path는 SoA 배열로 처리한다.
5. **배포**: 네이티브 CLI(`elk`), Node.js NAPI 애드온, WASM(브라우저/Node), elkjs 호환 npm 패키지(`layout()`, `knownLayoutAlgorithms()`, `knownLayoutOptions()`, `knownLayoutCategories()`, Web Worker 모드).

### 비목표
- Eclipse/EMF/Xtext 통합 플러그인(`core.service`, `*.ui`, `*.debug`, `core.meta`, `conn.gmf`)은 포팅하지 않는다(elk-rs도 최소 스텁). elk-live의 Java Xtext 언어 서버도 포팅하지 않는다 — 브라우저 데모(Phase 10)는 클라이언트 전용으로 대체한다.
- Graphviz(`alg.graphviz.*`)와 libavoid(`alg.libavoid`)는 외부 바이너리 연동이므로 메타데이터 등록과 스텁만 유지한다(elk-rs와 동일).
- Java 원본의 동작을 "개선"하지 않는다. elk-rs가 Java 기준값 생성 시 적용한 패치 3건(`../elk-rs/scripts/java/patches`)의 취급: (1) self-loop 포트 변 순서 — Java는 `HashMultimap`의 identity hash 순서라 실행마다 달라진다 → Java가 내는 결과 중 하나인 열거형 순서로 고정(elk-rs와 동일); (2) zero-size resize — Java는 중간 포트 좌표가 비유한이 되지만 뒤에 덮어써 최종 출력은 같다 → 최종 출력 기준으로 Java와 일치; (3) zero-height scanline(ticket 213) — 수정 전 Java는 최종 출력에 NaN을 낸다 → **유일한 의도적 예외**로 유한한 결과를 유지하고 `HISTORY.md`에 기록.

## 2. 기준 버전과 레퍼런스

| 레퍼런스 | 위치 | 핀 | 용도 |
|---|---|---|---|
| **ELK Java 0.12.2 (결과 기준)** | Maven Central `org.eclipse.elk:*:0.12.2` (`.reference/m2`), 드라이버 `scripts/java/` | 릴리스 아티팩트(미수정) | **결과·단계별 기준값**(`scripts/run_java_baseline.sh`, JDK 21·Maven 3.9.16은 `mise.toml`) |
| elk-rs 0.12.2 (성능 기준) | `../elk-rs` (HEAD `be2f0770`) | ELK 0.12.2 포팅 | 주 코드 레퍼런스, 성능 기준(`perf_benchmark`), 보조 trace oracle |
| oracle 바이너리 | `.reference/elk-rs-target/release/` | elk-rs 위 커밋의 release 빌드 | elk-rs 출력/trace 생성 |
| ELK Java 소스 | `external/elk` | `cd287dc2` (v0.12.2) | 알고리즘 의미론 확인, 메타데이터(`*.melk`) |
| elkjs | `external/elkjs` | `4ef2a1de` (0.12.2) | npm API/typings, JS 테스트 |
| elk-models | `external/elk-models` | `ac5af2ba` | 검증 코퍼스(1,998 모델) |
| elk-live | `external/elk-live` | `cbf63a24` | 브라우저 통합 예제, elkt 파서 참고 |
| Lean | `lean-toolchain` | v4.35.0 / Lake 5.0 | 툴체인(elan이 관리, `scripts/setup_dev.sh`가 설치) |
| 개발 도구 | `mise.toml`, `scripts/setup_dev.sh` | JDK temurin 21.0.13+9·Maven 3.9.16·Node 24.22.1·Rust 1.97.1·Python 3.14.6 | `mise trust && mise install`, `mise run setup`(elan·툴체인·서브모듈·`lake build`·`lake test`, 멱등), `--only oracle\|java-baseline\|wasm-toolchain`(참조 환경), `--check`(상태 보고) |

**기준의 역할 분담**: 결과(최종 출력·단계별 상태)의 기준은 수정하지 않은 ELK Java 0.12.2이다(JDK 21·Maven은 `mise`로 설치, 아티팩트는 Maven Central; `scripts/run_java_baseline.sh`가 코퍼스 기준값과 layered 단계별 trace를 생성한다). elk-rs는 코드 레퍼런스이자 성능 기준이며, elk-rs trace 비교(엄격 순서)는 Java trace가 담지 않는 저장 순서까지 보는 보조 검사로 유지한다. elk-rs가 Java 비교에 쓴 패치 3건은 적용하지 않는다(1장 비목표 참조). Java 결과가 실행 컨텍스트에 따라 달라지는 모델은 `--reverse`/`--shuffle` 실행으로 식별해 따로 집계한다.

## 3. 규모 산정 (elk-rs src 기준, 테스트 제외)

| 플러그인 | Rust 파일 | Rust 줄 | Java 줄 | 비고 |
|---|---:|---:|---:|---|
| org.eclipse.elk.graph | 11 | 3,637 | 11,449 | Java는 EMF 생성 코드 포함 |
| org.eclipse.elk.core | 135 | 21,293 | 20,414 | 옵션 메타데이터 1,966줄 포함 |
| org.eclipse.elk.graph.json | 15 | 7,269 | 244(+Xtend) | importer 3,116줄 |
| org.eclipse.elk.alg.common | 89 | 17,172 | 14,677 | nodespacing, networksimplex, compaction, polyomino, spore |
| org.eclipse.elk.alg.layered | 245 | 76,200 | 64,082 | 전체의 50% |
| org.eclipse.elk.alg.force | 27 | 3,098 | 2,236 | force + stress |
| org.eclipse.elk.alg.mrtree | 53 | 6,455 | 5,790 | |
| org.eclipse.elk.alg.radial | 53 | 3,514 | 2,752 | |
| org.eclipse.elk.alg.rectpacking | 53 | 4,897 | 4,688 | |
| org.eclipse.elk.alg.spore | 34 | 2,171 | 1,326 | |
| org.eclipse.elk.alg.disco | 25 | 2,307 | 2,409 | |
| org.eclipse.elk.alg.topdownpacking | 18 | 1,032 | 1,113 | |
| org.eclipse.elk.alg.vertiflex | 29 | 2,341 | 1,693 | |
| org.eclipse.elk.alg.libavoid | 12 | 952 | 1,548 | 스텁 |
| org.eclipse.elk.alg.graphviz.* | 24 | 1,154 | 18,281 | 스텁 |
| **합계** | **823** | **≈153,500** | | 테스트 코드 별도 ≈52,600줄 |

Lean은 Rust보다 간결한 편이지만 do-notation 상태 접근이 추가되므로 산출 코드 규모는 Rust와 비슷한 12만~15만 줄로 예상한다.

## 4. 아키텍처

### 4.1 핵심 설계 결정

**D1. 그래프 표현 = arena(배열) + typed id, 객체 참조 금지**
- Java/Rust는 노드↔포트↔엣지가 서로를 참조하는 객체 그래프다. Lean은 참조 카운팅만 하고 순환을 수집하지 않으므로 `IO.Ref` 상호 참조는 레이아웃마다 누수된다(elk-rs도 Weak 참조로 같은 문제를 수습했다).
- 모든 요소를 `Array`에 보관하고 `structure NodeId where idx : Nat` 같은 typed id로 참조한다. 순환이 없으므로 그래프를 버리면 즉시 해제된다.
- 측정(2026-10-27, Lean 4.35, `StateRefT` 상태 갱신 20만 회): naive `{ g with edges := g.edges.push i }` 6ms, 중첩 `g.nodes.modify i (fun n => {n with x := ..})` 38ms, `set!` 2ms. Lean의 reset/reuse 최적화로 유일 참조 배열은 복사 없이 in-place 갱신된다. 따라서 Rust의 `Arc<Mutex<T>>`/CSR snapshot 같은 우회가 필요 없다.
- 요소 삭제가 필요한 곳(LGraph의 더미 노드 제거 등)은 Java처럼 리스트에서 제거하고 arena 슬롯은 남긴다(`alive` 플래그 없이 레이어/그래프의 노드 리스트가 소속을 정의).

**D2. 알고리즘 모나드 = `StateRefT σ IO`**
- ElkGraph 수준: `abbrev ElkM := StateRefT ElkGraph IO`. 각 알고리즘은 자체 arena(`LGraph`, `FGraph`, `TGraph`...)를 상태로 하는 모나드를 가진다(`LayeredM := StateRefT LGraph IO`).
- `modify`는 ref에서 값을 꺼내(take) 유일 참조로 만든 뒤 갱신하므로 in-place가 보장된다.
- 예외: `throw (IO.userError "org.eclipse.elk.core.UnsupportedGraphException: ...")` 형태로 Java 예외 클래스명을 접두어로 둔다. elk-rs의 JSON API 오류 메시지 규약과 동일하다. `panic!`은 사용하지 않는다(Lean의 panic은 중단되지 않고 기본값을 반환한다).

**D3. 속성 시스템 = 닫힌 `PropValue` 합타입 + 타입 코덱**
- Java `IProperty<T>`/`Object` 맵, Rust `Arc<dyn Any>`에 대응해 `inductive PropValue | bool | int | double | string | enum (ordinal) | enumSet (bits) | vector | vectorChain | padding | margins | individualSpacings | intList | stringList | algorithm (id) | dynamic (Dynamic)`를 정의한다.
- `structure Property (α) where key : PropKey; default : Option α; lower/upper : Option α` + `class PropCodec (α)`로 타입 안전 접근. 열거형은 `ElkEnum` 타입클래스(ordinal, Java 이름, values)를 통해 공통 코덱을 쓴다.
- `PropertyMap`은 `Array (PropKey × PropValue)`(선형 탐색, 사전 계산된 해시 비교). ELK 요소의 옵션 수는 보통 10개 이하이므로 HashMap보다 빠르고 삽입 순서가 결정적이다.
- **내부 속성**(`InternalProperties`, 알고리즘 전용 `Object` 값)은 generic 맵이 아니라 요소 구조체의 **typed 필드**로 둔다(예: `LNode.inLayerLayoutUnit : Option NodeId`). Rust의 `get_property(InternalProperties::X)` 호출은 필드 접근으로 변환한다. 변환 대응표는 layered 포팅 착수 시 `plugins/org.eclipse.elk.alg.layered/PORTING.md`에 정리한다.

**D4. 중첩 그래프 = 단일 arena**
- layered의 계층 처리(`nestedGraph`/`parentNode`)는 그래프마다 별도 arena를 두지 않고, 하나의 arena 안에 `graphs : Array LGraphData`를 두고 노드가 `graph : GraphId`를 갖는다. 그래프 간 참조(외부 포트 더미, 계층 교차 엣지)가 모두 전역 id로 표현된다.

**D5. 부동소수점과 Java 의미론**
- `Float`(C double)로 계산한다. 출력 포맷은 Lean `Float.toString`(소수 6자리 고정)을 쓰지 않고 C shim `elk_float_to_shortest`(최단 round-trip, serde_json/ryu 스타일: `12.0`, `0.1`, `1e21`, `1.5e-7`)를 쓴다. 파싱은 C `strtod`(정확한 반올림).
- Java 의미론 헬퍼를 `Elk.Core.Util.Java`에 모은다: `Math.round`(floor(x+0.5), NaN→0), `Math.min/max`(NaN 전파; 단 elk-rs가 Rust 의미론을 쓴 지점은 elk-rs를 따름), int 나눗셈/나머지(`Int.tdiv`/`Int.tmod`), 32비트 wrap(`Int32`), `Double.compare`, `Math.signum`, `Math.hypot`.
- `Nat` 뺄셈 절단을 피하기 위해 음수가 될 수 있는 정수는 `Int`로 포팅한다.

**D6. 정렬**: Java `Collections.sort`(TimSort, 안정)와 Rust `sort_by`(안정)에 맞춰 `Elk.Core.Util.Sort.stableSort`(병합 정렬)를 사용한다. Lean `Array.qsort`는 불안정하므로 사용 금지. 비교자는 Java 비교자를 `α → α → Ordering`으로 1:1 이식한다.

**D7. 난수**: `java.util.Random`(48비트 LCG, `nextDouble/nextInt(bound)/nextBoolean/nextFloat/nextLong`)을 elk-rs `core/util/mod.rs::Random`과 동일하게 이식한다. `ELK_RANDOM_TRACE` 디버그 출력도 유지한다.

**D8. 메타데이터 레지스트리**: `LayoutMetaDataService`는 전역 `IO.Ref`(`builtin_initialize`)로 둔다. 알고리즘/옵션/카테고리 등록은 `Elk.Api.ensureInitialized`에서 한 번 수행한다. FFI 진입점은 C에서 모듈 initializer를 호출한 뒤 사용한다.

**D9. JSON**: 자체 `Elk.Json.Value`(객체는 삽입 순서 보존 배열, 숫자는 정수/실수 구분 보존)와 파서/프린터를 구현한다. elkjs처럼 입력 객체를 그대로 유지하면서 레이아웃 결과 키(`x`, `y`, `width`, `height`, `sections`, `junctionPoints`, 라벨 좌표)를 Java `JsonImporter.transferLayout` 순서로 추가한다. JSON 텍스트 입력(CLI `elk layout`/`elk batch`, C API 텍스트 함수, Lean `layoutJson`)은 ELK Java의 텍스트 API `ElkGraphJson.forGraph(String).lenient(L).toElk()`와 같게 읽는다(GSON, 2026-12-12): Gson 2.15.0 `JsonReader`(`Elk.Json.Gson.JsonReader`, 기본 `lenient(true)` = `LENIENT`, `--strict` = `LEGACY_STRICT`)와 `JsonElementTypeAdapter`(같은 이름이 다시 나오면 첫 자리의 값을 바꿈, 숫자는 어휘 보존, 값 하나만 읽고 뒤는 무시, 중첩 255단계 제한), Gson 접근자 예외(`GsonImportCheck`)와 예외 문구(`Throwable.toString()`)까지 같다. RFC 8259 JSON(중복 이름·255단계 초과·1024자 이상 숫자 없음)은 빠른 파서(`parseGsonFast?`)가 같은 트리를 만들고(`json.gson.differential`), 나머지만 Gson 포팅으로 읽는다. elk-rs의 json5 lenient 모드는 없앴다. npm `layout(graph)`(NAPI·WASM)은 객체 입력이라 `layoutJsonObject`(RFC 파서, 중첩 제한 없음, elk-lean 자체 importer)를 쓴다. 출력 숫자 규칙은 oracle(elk-rs `f64_to_number`)과 동일하게 한다: 유한값이 정수와 1e-6 이내면 정수로 출력(`"x": 12`), 그 외는 최단 round-trip 실수(`27.5`). elk-rs는 serde_json 기본 맵(BTreeMap)이라 키가 정렬되어 출력되므로, 바이트 단위 비교가 필요할 때를 위해 `--sort-keys` 옵션을 제공한다(기본은 삽입 순서 = elkjs 방식). 결과 전달은 `JsonImporter.transferLayoutOverlay`(JSN)가 `transferLayout`과 같은 순서·같은 importer 부작용·같은 예외로 계산하되 문서를 다시 쓰지 않고 평탄한 표(도형별 x/y/w/h, 간선별 section·junction·container)에 적고, 기본 출력(압축·문서 키 순서)은 `OverlayPrinter`가 입력 문서를 한 번 걸으며 표의 값을 그 자리에 찍는다(`--pretty`/`--sort-keys`와 `layoutValue`는 `Overlay.materialize`로 `transferLayout`과 같은 문서를 만든 뒤 기존 프린터). 노드 id 중복·간선 `sections` 밖의 section 경로·부모 크기 보정(`fixParent*`)이 걸리면 `transferLayout`으로 되돌아간다.

**D10. 빌드/배포**: Lake 멀티-lib 단일 패키지. C shim은 정적 라이브러리로 링크한다. NAPI/WASM은 Lake가 생성한 모듈별 C 코드(`.lake/build/ir/**/*.c`)와 Lean 런타임(`libleanrt`, `libInit`, `libStd`)을 전용 스크립트로 링크한다(WASM은 Lean 런타임·stdlib C를 emscripten으로 빌드).

### 4.2 모듈 구조

```
elk-lean/
├─ lakefile.lean, lean-toolchain
├─ plugins/
│  ├─ org.eclipse.elk.graph/Elk/Graph/…           lib ElkGraph   (Ids, Enum, Properties, Model, Util)
│  ├─ org.eclipse.elk.core/Elk/Core/…             lib ElkCore    (Math, Util, Options, Data, Alg, Validation, Labels, Engine, Providers)
│  │   └─ c/elk_core_ffi.c                        C shim (정적 라이브러리 libelkcoreffi)
│  ├─ org.eclipse.elk.graph.json/Elk/Json/…       lib ElkJson    (Value, Parser, Printer, Importer, Exporter, Adapter, MetaDataConverter)
│  ├─ org.eclipse.elk.alg.common/Elk/Alg/Common/… lib ElkAlgCommon
│  ├─ org.eclipse.elk.alg.layered/Elk/Alg/Layered/… lib ElkAlgLayered (Graph, P1Cycles…P5Edges, Intermediate, Components, Compound, Options, Trace)
│  ├─ org.eclipse.elk.alg.{force,mrtree,radial,rectpacking,spore,disco,topdownpacking,vertiflex,libavoid,graphviz}/
│  ├─ org.eclipse.elk.api/Elk/Api/…               lib ElkApi     (등록, layoutJson, knownLayout*, trace 제어)
│  ├─ org.eclipse.elk.ffi/Elk/Ffi/…               lib ElkFfi     (@[export] C 진입점)
│  ├─ org.eclipse.elk.cli/Main.lean               exe elk
│  ├─ org.eclipse.elk.napi/                        node-addon-api C++ 셸 + 빌드 스크립트 (Phase 8)
│  ├─ org.eclipse.elk.wasm/                        emscripten 빌드 스크립트 (Phase 8)
│  └─ org.eclipse.elk.js/                          npm 패키지(elkjs 호환 로더, typings, vitest) (Phase 8)
├─ tests/lean/Tests/…                              exe elktest (`lake test`)
├─ tests/model_parity*/                            parity 산출물(대부분 gitignore)
├─ scripts/                                        oracle 실행, 입력 생성, 비교 스크립트
├─ external/{elk,elkjs,elk-models,elk-live}        서브모듈(수정 금지)
└─ .reference/                                     elk-rs oracle 빌드 산출물(gitignore)
```

레이어 규칙(import는 아래 방향으로만): `Elk.Core.Math`(leaf) ← `Elk.Graph` ← `Elk.Core` ← `Elk.Alg.Common` ← `Elk.Alg.*` ← `Elk.Json` ← `Elk.Api` ← CLI/FFI. `Elk.Core.Math`는 `Elk.Graph.Properties`가 KVector 등을 담아야 하므로 예외적으로 Graph보다 아래에 둔다(Java 패키지 위치는 유지).

Java/Rust 파일과 Lean 모듈은 1:1로 대응시킨다: `org.eclipse.elk.alg.layered.p3order.LayerSweepCrossingMinimizer` → `plugins/org.eclipse.elk.alg.layered/Elk/Alg/Layered/P3Order/LayerSweepCrossingMinimizer.lean`.

### 4.3 Rust → Lean 변환 규칙

| Rust(elk-rs) | Lean(elk-lean) |
|---|---|
| `Arc<Mutex<LNode>>`, `LNodeRef`, `Rc<RefCell<ElkNode>>` | `NodeId` (arena 인덱스) |
| `node.lock().get_property(X)` (옵션) | `(← getNode n).props.get X` 또는 typed 접근자 `nodePortConstraints n` |
| `get_property(InternalProperties::X)` | typed 필드 `(← getNode n).x` |
| `set_property(X, v)` | `modifyNode n fun nd => { nd with x := v }` |
| `Vec<T>` | `Array T` (List 사용 금지) |
| `FxHashMap<K,V>` / `HashSet` | `Std.HashMap` / `Std.HashSet`; 순회 순서가 결과에 영향을 주면 삽입 순서 구조로 대체 |
| `sort_by(cmp)` | `stableSort cmp` |
| `f64`, `i32`, `usize` | `Float`, `Int`(또는 `Int32`), `Nat` |
| `panic!/unwrap` (Java 예외) | `throw (IO.userError "<JavaExceptionClass>: msg")` |
| trait `ILayoutProcessor` | `structure LayoutProcessor where name : String; process : GraphId → LayeredM Unit` |
| enum + `impl` | `elk_enum` 매크로(ordinal/Java 이름/EnumSet 코덱 자동 생성) |
| `Option<T>` | `Option T` |
| 클로저 비교자 | `fun a b => …` (`Ordering`) |

### 4.4 데이터 모델 스케치

```lean
-- Elk.Graph (org.eclipse.elk.graph)
structure NodeId where idx : Nat      -- PortId, EdgeId, LabelId, SectionId 동일
inductive ConnectableId | node (n : NodeId) | port (p : PortId)
structure ElkNode where
  identifier : Option String; x y width height : Float
  props : PropertyMap; labels : Array LabelId
  parent : Option NodeId; children ports containedEdges incomingEdges outgoingEdges : Array …
structure ElkGraph where nodes ports edges labels sections : Array …

-- Elk.Alg.Layered.Graph
structure LNode where
  graph : GraphId; type : NodeType; pos size : KVector; margin : LMargin; padding : LPadding
  layer : Option LayerId; ports labels : Array …; nestedGraph : Option GraphId; props : PropertyMap
  -- InternalProperties (typed)
  origin : Option Origin; inLayerLayoutUnit : Option NodeId; longEdgeSource longEdgeTarget : Option PortId; …
structure LGraph where
  graphs : Array LGraphData   -- 중첩 그래프(루트는 0)
  nodes : Array LNode; ports : Array LPort; edges : Array LEdge; labels : Array LLabel; layers : Array Layer
```

### 4.5 in-place 갱신 규약 (성능 핵심)
1. 상태 전체를 바인딩한 뒤 `modify`를 호출하지 않는다. `let g ← get` 후 `g`를 갱신 이후에도 사용하면 배열이 복사된다. 필요한 값(id, 좌표)만 꺼낸다. (Lean은 마지막 사용 직후 참조를 해제하므로, 갱신 전에 `g`의 사용이 끝나면 안전하다.)
2. 요소 갱신은 `modifyNode id f` 헬퍼로만 한다(`Array.modify`가 요소를 swap-out 해 유일성을 보장).
3. 배열 필드 갱신은 `{ s with arr := s.arr.push x }` 형태를 허용한다(측정상 in-place).
4. hot loop(교차 계산, BK 배치, 네트워크 심플렉스, force 반복)는 `FloatArray`/`Array Nat` SoA 로컬 배열로 계산하고 결과를 한 번에 기록한다.
5. 프로세서 간에는 arena 외의 전역 가변 상태를 두지 않는다(trace 카운터 제외).

### 4.6 phase trace 포맷
elk-rs HEAD `trace_recorder.rs`와 동일한 `<trace_dir>/<model>/step_NNN_<Processor>.json`(nodes/layers/edges(sourceNode·sourcePort·targetNode·targetPort·bendPoints·labels)/externalNodes/graphSize/padding/offset/size, NaN·Infinity 센티널, 단일 노드 압축 보정 포함)을 `ELK_TRACE_DIR` 환경변수로 출력한다. oracle 스모크(2노드 1엣지 layered)는 19단계(`step_000_EdgeAndLayerConstraintEdgeReverser` … `step_018_ReversedEdgeRestorer`)를 생성한다. 비교는 elk-rs `compare_phase_traces.py`(위치 기반, ID 무시, tolerance 0.001)를 그대로 사용한다.

### 4.7 구조적 병렬 레이아웃 (16차 PAR, 2026-11-02; 상세 `docs/parallel-layout.md`)
ELK Java에는 없는 elk-lean 확장이다. 출력·단계별 trace·예외 문구는 순차 실행과 바이트 동일해야 하며, 순수 Lean 원칙은 유지한다(새 C는 task manager 시작 글루 `elk_lean_init_threads`뿐).
- **적용 지점**: `RecursiveGraphLayoutEngine.layoutRecursively`의 형제 루프(따로 레이아웃되는 노드의 자식들)와 `INCLUDE_CHILDREN` BFS 안의 독립 별도 단위(`stopHierarchy || algorithmSwitch`, 0.12.1 OPT-PAR). layered 연결 성분(`ComponentsProcessor`)은 Java처럼 성분들이 `InternalProperties.RANDOM` 참조 하나를 공유하므로 성분 k의 시작 상태가 앞 성분들의 난수 소비량에 달려 있어 병렬화하지 않는다(의미 변경 없이는 불가).
- **포크**: 하위 트리를 복사하지 않고 arena 값(영속 배열 5개)을 청크마다 넘긴다(첫 쓰기에서만 복사). `computeOwnership`(O(N))이 노드·포트·간선·라벨·섹션을 단위(자식 하위 트리)에 배정하고, 단위는 하위 트리 안에서 밖으로 나가는 간선이 없을 때만 적격이다(radial·vertiflex·disco·spore는 자손↔단위 루트 간선도 없어야 하고, 감사 목록 밖 알고리즘은 장벽). 적격 단위의 연속 구간을 작업량 균형 청크로 나눠 호출 스레드가 첫 청크, 나머지는 `IO.asTask`가 맡는다(보조 슬롯 `cap − 1`을 레벨·호출 간에 공유).
- **조인(순서대로)**: 청크 결과의 도메인 밖 요소가 원래와 같은 객체인지 `withPtrEq`(`Init`, 안전)로 확인하고 포인터가 다를 때만 무손실 지문을 비교한다. 위반이면 구간 전체를 원래 arena에서 순차 재실행한다. 청크가 만든 요소(간선 섹션, rectpacking 사본)는 청크 순서로 덧붙여 재번호(`Remap`)하므로 순차 실행과 id가 같다.
- **결정성·실패 순서**: trace 모드(`ELK_TRACE_DIR`, `--trace-dir`), `ELK_TRACE_*`/난수 trace 환경 변수, 비 null 진행 모니터는 순차 강제; 난수 생성기는 실행별; 레지스트리는 초기화 뒤 읽기 전용; 전역 `IO.Ref`는 영속(초기화 시 생성)이라 Lean 런타임이 원자적 `exchange` 경로를 쓴다(`modify`/`modifyGet`만 사용, `get`+`set` 금지). 예외는 형제 순서의 첫 단위 것을 던지고 실패 청크까지 검사·병합해 남는 arena가 순차와 같다; 뒤 청크는 취소 뒤 기다리지 않는다(CLI는 버려진 task가 남으면 `IO.Process.exit`).
- **진입점 기본값**: CLI `layout`/`batch` 병렬(`ELK_LEAN_THREADS` 또는 `min(코어, 8)`, `--threads N`), `elk bench` 순차(elk-rs `rust_api`와 비교 가능), C API `elk_lean_init` 순차·`elk_lean_init_threads(n)` 병렬(`elk_lean_layout_json_threads`), NAPI 병렬(npm `threads`), WASM·Lean 라이브러리 순차. 임계값 25요소(`ELK_LEAN_PAR_MIN_WORK`).
- **게이트**: 순차·기본·강제(`ELK_LEAN_PAR_MIN_WORK=0`) 세 모드에서 Java 코퍼스·trace·합성·무작위 세트 바이트 동일; 순차 모드 명령 수는 기준의 ±0.5% 안; 병렬 효과는 계층 모델(ptolemy 계층 256개 1.39배, 생성 큰 계층 2.3~3.2배).

## 5. 단계별 계획

| Phase | 범위 | 산출물 | 완료 기준(게이트) |
|---|---|---|---|
| **0. 초기 설정** (완료) | 툴체인, lakefile(17 lib + 2 exe + C shim), 서브모듈 핀, oracle 빌드, 문서, 스크립트 골격 | 본 문서, `AGENTS.md`, `HISTORY.md`, `TESTING.md`, `VERSIONING.md`, `scripts/` | `lake build`·`lake test` 통과, oracle 실행 가능 |
| **1. 기반 계층** | `Elk.Graph`(ids, enum 매크로, PropValue/Property/PropertyMap, ElkGraph arena, ElkGraphUtil), `Elk.Core.Math`(KVector, KVectorChain, Spacing/Padding/Margin, Rectangle, ElkMath, BezierSpline, CubicSplineInterpolator), `Elk.Core.Util`(Random, Sort, Java 헬퍼, EnumSet, IndividualSpacings, ProgressMonitor, ElkUtil, ElkSpacings), `Elk.Core.Options`(열거형 전부, CoreOptions, 메타데이터), `Elk.Core.Data`(LayoutMetaDataService, Option/Algorithm/CategoryData, Resolver, DeprecatedReplacer), `Elk.Core.Alg`(AlgorithmAssembler, LayoutProcessorConfiguration), validation, labels | 단위 테스트(elk-rs `core/tests` 중 해당분) | `lake test` 통과, 옵션 메타데이터 수/ID/기본값이 elk-rs `known_layout_options()` 출력과 일치 |
| **2. JSON·엔진·CLI** | `Elk.Json`(Value/Parser/Printer, Importer, Exporter, Adapter, MetaDataConverter), `RecursiveGraphLayoutEngine`, Fixed/Box/Random/Topdown provider, GraphValidator, `Elk.Api.layoutJson`, CLI(`layout`, `algorithms/options/categories`, `--trace-dir`), parity 파이프라인(입력 생성→oracle→lean→비교) | `elk layout in.json` 동작, `scripts/run_model_parity.sh` | fixed/box/random 알고리즘 모델에서 model parity 100% |
| **3. alg.common** | nodespacing(cellsystem, NodeLabelAndSizeCalculator, NodeDimensionCalculation), networksimplex, compaction(oned, polyomino, recthull), spore(상호 모듈), overlaps, utils(SVGImage 제외), `ElkGraphAdapters` | 단위 테스트 | elk-rs `alg.common/tests` 이식분 통과 |
| **4. layered** | 4a 그래프 모델·importer/exporter·GraphConfigurator·ElkLayered 드라이버·trace recorder, 4b P1 cycles·P2 layers, 4c intermediate 프로세서(≈60), 4d P3 crossing minimization, 4e P4 node placement(BK, NetworkSimplex, Linear, Simple, Interactive), 4f P5 edge routing(orthogonal/polyline/splines)·self loops·components·compound·wrapping | trace parity 리포트 | 1,998 모델 중 layered 모델 전부 model parity + phase-step 일치 |
| **5. 기타 알고리즘** | force/stress, mrtree, radial, rectpacking, spore, disco, topdownpacking, vertiflex, libavoid/graphviz 스텁 | 알고리즘별 parity | 해당 알고리즘 모델 model parity 100%, `known_layout_algorithms()` 일치 |
| **6. 텍스트 포맷** | `.elkt` 파서(elk-rs `elkt_test_loader` + elk-live TS 파서 참고), CLI `convert` | `elk convert x.elkt --to json` | 898개 `.elkt` 변환 성공, Java export와 의미 동일 |
| **7. 전수 검증·최적화** (16차 라운드까지 완료, 2026-11-02 마감) | ELK Java 기준값·단계별 trace(`scripts/run_java_*`), elk-rs 보조 parity, 메모리 수명 검사, 성능 최적화(FastFloat·파서·zmij·force/stress·P3·P5·mrtree/rectpacking) | `HISTORY.md` 수치, `tests/perf/report.md` | Java 결과 정확 일치 1,878/1,997(나머지는 Java 컨텍스트 의존·NaN 예외), Java 단계별 1,817/1,997(나머지 Java 측 요인), elk-rs 1,447/1,447; 성능은 2차 최적화(PF2·PN·PJ·PL5·PL3b)와 전역 `Array.modifyIn`으로 합성 26개 기하평균 0.91배, 3차 라운드(PS 스플라인·PH hierarchy/공통 경로·PJ2 JSON)로 0.82배, JSN(오버레이 전달·문서 순서 프린터)로 0.77배, P3P·ORM으로 **0.75배**(26개 중 최악 stress_xlarge 1.03배), 코퍼스 1,447개 총합 0.98배·기하평균 0.95배, P3C(순수 model-order 비교자·`ofArena` 1패스)로 코퍼스 A/B 0.992·모델 예제 1.31→1.16배, CMP(순수 스캔라인 커널·꼬리 재귀 `stableSort`)로 ticket 213 0.81(1.64→약 1.3배)·compaction_oned 0.95~0.97, JIM(importer 멤버 마스크·출력 버퍼 추정)으로 import −13~16%, SMF(실행당 설정 1회 읽기·holder/포트 컨텍스트 제자리 갱신·`UInt64` 시드)로 작은 모델 −3~7%·코퍼스 기하평균 0.926→0.898, M16(16번 계열 176→7지점·importer 부모별 캐시·`getRaw?` 인라인)로 작은 모델 명령 수 −1~2.3%, P3H(융합 holder 초기화·직접 디스패치)로 −3.2~−4.1%·sameLayerEdges P3 점유 23.6→19.3%(7.1 참조). 16차 라운드(BLD 릴리스 빌드 ThinLTO+PGO·FIX 작은 모델 고정 비용·EXT external port 세트 `x`·P3R P3/압축 잔여·PAR 독립 형제 하위 그래프 병렬 레이아웃)로 합성 기하평균 **0.71배**, 코퍼스 1,447개 총합 0.88배·기하평균 0.83배, 릴리스 빌드 합성 0.60배·코퍼스 0.72배, 8 스레드 코퍼스 총합 순차의 0.85배·계층 ptolemy 0.71배(출력은 모드와 무관하게 바이트 동일). 남은 선택 TODO(착수 안 함)는 `AGENTS.md` "다음 우선순위"(PAR `docs/parallel-layout.md` §9, Forster `processConstraints` SoA, hyperedge counter 잔여, P5 직교 `breakNonCriticalCycles`) |
| **7b. 무작위 입력 Java parity** (완료: 결정적 차이 소진, 16차 EXT 세트 `x`까지) | `scripts/run_random_java_parity.sh`(seed 1~10 × 600, s/v/d 세트)로 코퍼스 밖 입력의 ELK Java 일치율을 재고 불일치 클래스(NML·SEC·LNODE·DEF·LEDGE·POS)를 하나씩 Java 동작으로 수정, Java `TimSort`(`JavaSort`)·노드 크기 검증·오류 문구 이식 | `tests/random_parity/report.md`, `docs/robustness-random-graphs.md` | v 세트 정확 일치 616/5,761(10.7%) → RJ1·SEC·OPT·LNODE·LEDGE·FEL·P3J·NIK·RJ3·SPV·LM·DIS·GS 후 **5,711/5,761(99.1%)**, s 1,197/1,205, o 5,224/5,236, p 1,359/1,373, c(DisCo) 5,067~5,073/5,104, h(계층 model order) 2,175/2,271·예외 문구 3,718/3,721, w(wrapping·comment box·hypernode·라벨·spline·BK 정렬; 15차 COV) 5,481/5,652·예외 문구 347/348, x(external port; 16차 EXT) 3,577/3,885·예외 문구 2,098/2,108(재실행 1,876: 차이는 HotSpot fast-throw NPE 226건), Java 예외 문구 s 4,793/4,793·v 227/227·d 227/227·o 745/745·p 428/428(남은 차이는 Java 실행 컨텍스트·identity hash·`HashSet`/`HashMap` 순서·스레드 경쟁·NaN 표기·비종료; 결정적 잔여는 GS·HMO로 전 세트에서, COV로 미비교 기능 영역에서 소진 — 모듈의 elk-rs 추종 메모 17건 해소); 목표: Java 자체 결함(AIOOBE·NPE·StackOverflow)과 실행 컨텍스트 의존 입력을 제외한 전 입력 정확 일치; 코퍼스 Java 정확 1,878/1,997 유지(유지됨). Java의 실제 작업을 따르면서 느려진 mrtree·radial은 PR로 회복(합성 기하평균 0.82배, 코퍼스 1.01배) |
| **8. 배포** (완료, `linux-x64-musl` 제외 — Windows `win32-x64-msvc` 포함 5개 플랫폼 완성) | `Elk.Ffi`+`elk_lean.h` C API, NAPI C 애드온, WASM(emscripten, MEMORY64=2, `LEAN_MIMALLOC` + 선택적 ThinLTO), npm 패키지(elkjs 호환 로더/Worker/typings, WASM 폴백, 깊은 재귀용 `workerStackSizeMb` Worker 모드), `node:test` 73개(`threads` 포함), GitHub Actions(8.2)·`CHANGELOG.md`·릴리스 예행 문서 | `@openedges/elk-lean` npm 패키지(0.12.0 게시 2026-11-02; `0.12.1` Windows 포함 6개 패키지 게시 2026-11-30) | NAPI vs CLI 1,447/1,448 바이트 일치, WASM 550/550; GMP 검토 완료(G1: 배포 산출물은 no-GMP 런타임, `__gmp` 0건 게이트), 릴리스 빌드(ThinLTO+전 모듈 PGO+Fast TLS)·병렬 레이아웃 API(`elk_lean_init_threads`, npm `threads`) 완료; Linux(glibc x64·arm64) 및 Windows(`win32-x64-msvc`) 빌드와 게시 완료; 남은 일: `linux-x64-musl` 빌드 |
| **9. 릴리스** (2026-11-02 GitHub로 전환, 8.2: `github.com/openedges/elk-lean`의 Actions — `ci.yml`·`release.yml`·`pages.yml`·`parity.yml`·`perf.yml`; npm `@openedges/elk-lean` trusted publishing, GitHub Release 번들, Pages 데모, Reservoir 색인 조건 충족(라이선스 인식 EPL-2.0·별 2개); `0.12.1`은 2026-11-30 게시 완료 — npm `@openedges/elk-lean` + 플랫폼 5개(Windows 포함), 태그 `v0.12.1`; `0.12.2` 준비 완료) | CHANGELOG, 문서, 태그 | `v0.12.0`, `v0.12.1`, `v0.12.2` | CI·parity 워크플로 녹색, `release.yml` 리허설 통과 |
| **10. 브라우저 데모(elk-live 대체)** (2026-11-01 완료: `convertElkt` 898개 × 2플래그 바이트 동일, 예제 45/45 CLI와 동일, `npm test` 122/122(Node + Playwright); 2026-11-02 편집기·다이어그램의 외관·동작을 elk-live 로컬 빌드와 계산 스타일 단위로 일치시킴; Firefox·Safari 미검증; 2026-11-02부터 `pages.yml`이 GitHub Pages에 배포) | `plugins/org.eclipse.elk.live`: 서버 없는 정적 웹 앱 — Monaco 편집기(`.elkt` 문법 강조, Lean 파서 오류 마커, `knownLayoutOptions()` 메타데이터 기반 옵션 키 자동완성), sprotty 그래프 뷰(elk-live `client/src`의 시각 모델 참고), elk-models 예제 선택, 편집-레이아웃 동기화; 레이아웃은 elk-lean WASM(Web Worker 모드), `.elkt` → JSON은 새 API `convertElkt`(Lean `Elk.Text.parseElkt` + JSON exporter → C `elk_lean_convert_elkt` → NAPI·WASM·npm `elk.convertElkt(text)`) | `npm run dev`/`build`(정적 `dist/`), `pages.yml`이 GitHub Pages에 배포 | `convertElkt`가 CLI `elk convert`와 898개 `.elkt` 전부 바이트 동일, 데모 빌드 성공·브라우저 스모크(가능하면 Playwright, 아니면 Node에서 번들 로딩) 통과, 데모의 레이아웃 = CLI 결과(같은 WASM) |

병렬화: Phase 1~2는 규약을 정하는 단계이므로 직렬로 진행한다. Phase 3 이후는 플러그인/서브패키지 단위로 서브에이전트에 분배한다(각 작업은 "대응 Rust 파일 목록 + 규약 문서 + parity 명령"을 받고, 빌드 경고 0·테스트 통과·parity 수치를 보고한다).

## 6. 검증 체계

1. **코드 품질**: `lake build`(오류/경고 0), `lake test`(실패 0). Lean에는 clippy가 없으므로 린터 옵션(`linter.unusedVariables` 등 기본 린터)을 경고 0으로 유지한다.
2. **Model parity**: `scripts/run_model_parity.sh <models> <out>` — (a) `.json` 모델은 그대로, `.elkt`는 Phase 6까지 oracle 측 변환 결과로 입력 생성, (b) oracle(`model_parity_layout_runner`)로 기준 출력, (c) `elk layout`으로 Lean 출력, (d) `compare_model_parity_layouts.py`(semantic, abs-tol 1e-6)로 비교, `report.md`/`diff_details.tsv` 생성.
3. **Phase-step trace**: `ELK_TRACE_DIR`로 양측 trace 생성 후 `compare_phase_traces.py --batch`. 첫 불일치 단계를 보고한다.
3b. **ELK Text 경로 parity**(2026-11-02): 코퍼스 parity는 Java의 EMF→JSON export를 양쪽 입력으로 쓰므로 Lean 텍스트 로더를 검사하지 못한다. `scripts/run_elkt_loader_parity.sh`(`elk convert` vs Java export, 898개 의미 비교, 허용오차 0)와 `scripts/run_elkt_layout_parity.sh`(`elk layout --defaults X.elkt` vs `ElkJavaBaseline --live-defaults true` = elk-live 서버와 같은 EMF 직접 레이아웃, 기하 비교)가 이를 메운다(`mise run parity:elkt`).
4. **메타데이터 parity**: `elk algorithms|options|categories` 출력과 oracle `perf_benchmark`/elk-rs API 출력의 JSON 비교(ID, 이름, 설명, 타입, 대상, 기본값, 의존성, 지원 기능).
5. **JS parity**(Phase 8): elk-rs `test/parity/run.mjs`를 이식해 NAPI/WASM/elkjs 3자 비교.
6. **성능**: elk-rs `perf_benchmark --engine rust_native|rust_api --mode synthetic` 시나리오 26개를 Lean CLI/API로 재현(동일 LCG 그래프 생성기), 머신 정보와 함께 기록.
7. **메모리**: 반복 레이아웃(동일 입력 1,000회) 후 RSS 증가 0 확인(`/usr/bin/time -l`), Lean `LEAN_ABORT_ON_PANIC=1`로 panic 0 확인.

## 7. 성능·메모리 전략
- arena/SoA(D1), in-place 규약(4.5), `@[inline]`/`@[specialize]`로 모나드 헬퍼 오버헤드 제거.
- 속성 조회: `PropKey`에 사전 계산 해시, 자주 쓰는 옵션은 typed 캐시 필드(elk-rs Phase A-2와 동일 발상).
- 문자열 비교·생성 최소화(요소 ID 문자열은 import 시 한 번만 생성).
- `Nat`/`Float` 스칼라는 박싱되지 않으므로 구조체 필드로 유지; `Array Float`는 박싱되므로 hot path는 `FloatArray`.
- 메모리: 순환 없음 → 누수 없음. 큰 중간 구조(trace 스냅샷, SoA)는 프로세서 종료 시 해제.
- 측정 후 결정: 프로파일(`perf`/Instruments)에서 상위 항목만 최적화하고 elk-rs와 동일한 벤치마크 표로 기록한다.

### 7.1 Lean 성능 관용구 (프로파일로 확인된 함정, 2026-10-27)
측정·분석 도구: `elk bench`(시나리오별 시간), `sh scripts/perf/profile_bench.sh <scenario>`(macOS `sample`), `scripts/perf/sample_inclusive.py`(단계별 포함 시간), `scripts/perf/sample_callers.py`(할당·배열 복사 호출자), `sh scripts/perf/scan_generated_c.sh [경로]`(생성 C 정적 검사). 모든 최적화는 출력 비트 일치가 조건이다(`lake test`, 코퍼스 model parity, layered는 strict trace parity).

1. **Float 변환·리터럴**: 코어 `Float.ofScientific`/`ofNat`/`ofInt`/`Nat.toFloat`는 호출마다 GMP 문자열 파싱을 한다. `Elk.Core.Util.FastFloat`의 `@[csimp]`·고우선 인스턴스가 모든 모듈에서 이를 비트 동일한 빠른 경로로 바꾼다(leaf 모듈이 import). 새 leaf 모듈을 만들면 `import Elk.Core.Util.FastFloat`를 넣는다. 코어의 `Nat.toFloat`/`Int.toFloat`는 `Float.ofNat`/`Float.ofInt`의 abbrev라 csimp 뒤에 인라인되어 느린 경로가 드러나므로 둘 다 별도 csimp 보조정리로 잡는다(`(i : Int).toFloat` 호출 5개 모듈이 GMP 경로였음). 생성 C에서 `l_Float_ofInt(`·`l_Float_ofNat(`·`l_Float_ofScientific(` 호출이 `FastFloat.c` 밖에 없어야 한다(`scan_generated_c.sh`).
2. **2^32 이상 `Nat`/`Int` 리터럴 금지(런타임 경로)**: C 백엔드가 `lean_cstr_to_nat("…")`로 매번 파싱한다. `UInt32`/`UInt64` 연산, 시프트(`n >>> 32 != 0`)로 쓴다.
3. **`for` 루프의 가변 상태**: 가변 변수가 2개 이상이면 상태가 `MProd`로 묶여 반복마다 분해·재구성되고 `Float`는 박싱된다(`lean_box_float` 할당). 핫 루프는 상태를 인자로 받는 꼬리 재귀 `partial def`로 쓴다(`Float`/`UInt*`/`Bool` 인자는 unboxed, 결과 튜플은 끝에서 한 번). 예: `FruchtermanReingoldModel.scanForces`, `StressMajorization.newPositionSums`.
4. **변환·조회는 루프 밖으로**: `Float.ofInt`, 속성 조회(`getD`), `HashMap` 조회는 루프 전에 `FloatArray`/`Array`로 미리 만든다. id로 인덱싱하는 배열이 해시맵보다 빠르다.
5. **모나드 안의 내부 루프**: `StateRefT` 위의 반복은 반복마다 클로저 호출이 생긴다. 필요한 배열을 한 번 꺼내 순수 함수로 계산하고 결과를 한 번에 쓴다. 상태 전체를 바인딩(`let g ← get`)한 채 수정하면 배열 복사(`lean_copy_expand_array`)가 생긴다.
6. **작은 할당 줄이기**: 핫 경로에서 `Option`/튜플/`KVector` 반환을 피하고(인자로 분해), 작은 도우미에는 `@[inline]`을 붙인다. `Array`에서 원소를 꺼내 고칠 때는 `modify`(소유권 이전)를 쓴다.
7. **NaN 판정**: `Float.isNaN`/`isFinite`/`isInf`도 FastFloat가 인라인 비교로 바꾼다(코어는 out-of-line C 호출). 핫 루프에서는 `x != x`가 가장 확실하다.
8. **루프 안의 Float 리터럴**: 컴파일러가 추출하지 못한 리터럴은 반복마다 `FastFloat.ofScientificImpl`을 부른다 → 최상위 `def` 상수(단순 load)로 뺀다. 두 모듈 이상에서 쓰는 값(`fl0p0`·`fl1p0`·`fl2p0`·`fl0p5`·`flIntMax` 등 17개)은 공용 `Elk.Core.Util.FloatConst`에 있고(FLC: 172모듈의 중복 정의 333개 제거, 생성 C는 `lp_…FloatConst_fl*` 전역 load), 한 모듈만 쓰는 값만 `private def`로 둔다. 공용 상수는 `@[inline]`/`abbrev`/`@[reducible]`로 바꾸면 리터럴이 호출자로 돌아가므로 최상위 `def`를 유지한다.
9. **`Int`와 리터럴 `0` 비교**는 평가마다 `lean_obj_once`(전역 `Int` 상수의 초기화 검사)를 거친다. `Int` 생성자 매칭(`.ofNat`/`.negSucc`)도 Lean 4.35에서는 같은 `lean_int_dec_lt(x, lean_obj_once(0))`로 컴파일되므로 대안이 아니다(PL5·주 에이전트가 생성 C로 확인). 핫 경로는 값을 `UInt64`/`Nat`로 바꾸거나 부호를 별도 `Bool`로 들고 다닌다.
10. **열거형 `BEq`**(derived)는 `ctorIdx`를 거치는 out-of-line 호출 → 핫 경로는 `match`나 `UInt8` 비교.
11. **중첩 구조체의 배열 필드를 루프/분기 안에서 `{ d with f := d.f.modify … }`로 갱신**하면 바깥·안쪽 배열이 복사될 수 있다(참조가 남는 경우). `match d with | ⟨a, b, …⟩ => ⟨…⟩`로 분해해 필드를 유일 소유로 유지한다(PL3 `BarycenterData`/`ForsterData`).
12. **전역 `stableSort`/`rustSortBy`는 특수화되지 않아** 비교마다 클로저 호출·박싱이 든다 → 핫 경로는 키를 미리 뽑아 전용 정렬(같은 비교 순서)로 처리한다(PL3 삽입 정렬, PT 키 정렬).
13. **분기·조인 뒤의 `{ s with … }` 갱신은 객체를 재사용하지 못한다**: 모든 필드를 투영해 새 객체를 할당한다(26필드 `ImporterState`는 갱신마다 재할당). 직선 코드의 `{ g with … }`(`ElkGraph.modifyNode`)는 괜찮다. 핫 갱신은 분기 없는 생성자 매치(`match s with | ⟨a, b, …⟩ => ⟨a', b, …⟩`)로 쓴다(PJ `ImporterState.addNode` 등).
14. **double 비트 패턴을 `Int`로 비교하지 않는다**: 대부분의 비트 패턴이 small-`Int` 범위 밖이라 비교마다 GMP 수가 할당된다(`Float.compareTotal`/`compareJava`, P5 정렬). 부호 비트를 뒤집은 `UInt64` 키를 비교한다. `2^64`/`2^32` 리터럴을 쓰는 부호 변환도 `~~~`(보수)로 바꾼다(PJ, 차분 테스트 `core.util.java`).
15. **증명된 인덱스로 unchecked 접근**: `USize` 인덱스와 `i < a.usize` 증명(`usize_lt_size`)으로 `uget`/`uset`을 쓰면 `Nat` 박싱 검사 없는 직접 load가 된다. 배열 크기 동치는 루프 밖에서 한 번 검사하고(`scanForces`), 실패 시 checked 복사본으로 간다(PF2 force 쌍 루프, rectpacking 스캔). 어댑터 읽기(부작용 없음)는 한 번 읽어 재사용하고, 빈 컨테이너(라벨 없는 셀·스트립)는 생성하지 않는다(PN).
16. **`Array.modify`에 인라인된 직선 갱신 람다는 원소를 매번 재할당한다**(Lean 4.35): 컴파일러가 원소의 필드 읽기와 exclusivity 검사를 `modify`가 슬롯을 비우기(`fset dummy`) *전에* 두어(배열이 아직 원소를 참조) 재사용이 항상 실패한다. 분기가 있는 갱신과 `@[noinline]` 갱신 함수는 괜찮다. 모든 arena 헬퍼(`ElkGraph.modifyNode`, `LGraphArena.modifyNode/Port/Edge/…`, 각 알고리즘 arena)는 `Array.modifyIn`(`Elk.Graph.ArrayModify`: 슬롯을 비운 뒤 경계 재검사 분기 안에서 갱신)을 쓴다 — 생성 C에서 `lean_array_fset(.., box(0))`가 `lean_is_exclusive` 앞에 와야 한다. 새 arena 헬퍼도 `modifyIn`으로 쓴다.
17. **분기 안의 Float 리터럴은 closed term에서 빠질 수 있다**(PS): `if h : j < xs.size then … 1.0 …` 같은 분기 안에서 컴파일러가 리터럴의 부호 플래그(`true`)를 참으로 알려진 비교 결과 변수로 CSE 치환하면 `FastFloat_ofScientificImpl(10, v_cond, 1)`처럼 평가마다 파싱된다(`getPointOnBezierSegment`의 `1.0`, `binomialdU`의 `0.0`, `calculateControlPointsStraight`의 `/ 2.0`). 분기 밖으로 끌어내거나(`1 - t`를 인자로) 최상위 상수로 둔다. `scan_generated_c.sh`가 `_init_` 밖의 `FastFloat_ofScientificImpl(` 호출을 `ofSciImpl`로 보고한다(FastFloat.c 자신의 폴백은 정상). 상수 자리는 8번의 `Elk.Core.Util.FloatConst`.
18. **`FloatArray`의 `xs[i]!`는 out-of-line 경계 검사 람다를 부른다**: `xs.get!`는 인라인 검사이고, 증명된 `USize` 인덱스의 `uget`(15번)이 가장 빠르다(효과는 작음). 프로파일 읽기 메모: 특수화된 함수 이름은 그 특수화를 처음 만든 함수를 따르므로(`…arenaIncomingEdges_spec__N`이 라우터의 `HashSet LPortId` 연산일 수 있음) 호출자 기준으로 확인한다.
19. **루프 진입마다 range 객체**(PJ2): `for h : i in [0:n]`는 들어갈 때마다 `Std.Legacy.Range`(`lean_alloc_ctor(0,3,0)`)를 할당한다 — 재귀 프린터처럼 작은 루프를 객체마다 도는 곳에서는 꼬리 재귀로 바꾼다. `Id.run do`에서 여러 `let mut`을 루프가 아닌 `if` 분기 안에서 갱신해도 join point마다 튜플이 할당된다(`parseNumber`) → `let` 체인으로.
20. **모나드 헬퍼의 `Float` 반환·`Option` 인자**: `StateRefT`에서 `Float`을 반환하는 헬퍼가 inline되지 않으면 호출마다 box/unbox(`globalX`), inline되지 않은 함수에 `some x`를 넘기면 호출마다 `some` 할당+박싱(`doubleValueValid`). 상태를 한 번 읽고 순수 함수로 계산하거나 인자를 분해한다. `let st ← get`를 쥔 채 `modify`로 모델을 갱신하면 상태와 JSON 트리가 공유되어 경로 배열이 복사된다(`transferLayoutPort` compaction 분기, 수정됨).
21. **문자열 바이트 루프**: ASCII 한 글자 `String.push`도 out-of-line UTF-8 인코더를 거친다 → 구두점은 `++ "리터럴"`로 합치거나 미리 렌더한 표로 append 횟수를 줄인다. `String.Internal.ugetUTF8Byte`에 `USize` 인덱스를 쓰면 문자열도 scalar 바이트 루프가 된다(15번의 String판; 범위 증명은 `Nat.toUSize`가 mod이므로 `Nat.mod_le`로 충분). Internal API라 `Elk.Json.Value`의 `Utf8.uget` 한 곳에만 둔다.
22. **인라인·특수화 뒤의 리터럴과 콜백**(PH): 인라인/`@[specialize]`된 코드에서는 Float 리터럴의 `Nat`/`Bool` 인자가 무관한 상수(배열 인덱스 `1`, join point를 지난 `true`)와 CSE로 공유되어 루프 밖에서도 런타임 `ofScientificImpl` 호출이 된다(셀 레이아웃 인라인으로 `CellDispatch`에 180곳) → 전역 `def` 상수(`cellZero`/`cellTwo`). 자기 자신을 넘기는 `partial def` 콜백을 받는 고차 코드는 소비자에 `@[specialize]`를 붙이면 직접 재귀 호출·unboxed `Float` 반환이 되고, 클로저로 두면 호출마다 `lean_apply`+박싱이다. `Float × Float × Float` 반환은 할당 5번, Float 필드 구조체는 1번(인라인되면 0).
23. **구조체 갱신 시 생존 참조와 해제 귀속**: `{ s with f := g s.f }`는 `s`가 아직 살아 있으면(예: 직전에 borrowed 인자로 넘김) 필드 배열을 복사하고, 그 뒤의 갱신은 16필드 `NodeContext`를 재사용하지 못하고 새로 할당한다 → 필드를 먼저 꺼낸다. 큰 노드별 구조체의 해제는 마지막 참조를 놓는 함수에 귀속되어 프로파일에 엉뚱한 함수(`applyPortPositions`)로 나타난다. `IO Float`를 반환하는 헬퍼(`Spacings.getVerticalSpacing`)는 결과가 박싱된다.
24. **리터럴 상수화의 세부**(FL): 리터럴의 부호/지수 인자는 람다 리프팅으로 클로저 인자나 join point 인자로도 전달된다(`…___lam__5(…, x_264, x_265)`가 `ofScientificImpl(20, x_264, x_265)`); 구조체 필드 기본값(`width : Float := 0.0`)은 `{ … }` 생성 지점마다 인라인되어 런타임 리터럴이 되므로 전역 상수로 둔다; 인라인된 헬퍼의 리터럴은 스캔에서 호출자 밑에 나타나므로 헬퍼를 고친다; 같은 모듈 안의 상수 사용은 `lean_float_once`(load+분기)로 다시 인라인되고 다른 모듈에서만 plain load다; 인자 없는 모나드 액션(`def initState : M Unit := do … 0.0`) 안의 리터럴은 상수가 아니라 호출마다 평가된다. 제거되는 비용은 C 빠른 경로 1회(GMP 아님)라 측정 가능한 효과는 핫 루프에서만 난다(FL 전체 효과 ≈0).
25. **핫 알고리즘 코어의 모나드와 컨테이너**(P3L): `ExceptT String (StateM σ)`로 짠 핵심(Forster)은 표를 순수 꼬리 재귀로 전달하는 것보다 약 3.4배 느렸다 — 드문 실패는 상태 플래그+실패 시점 상태로 정확히 재현할 수 있다. 호출마다 만드는 `HashSet`/`HashMap`은 객체에 보관한 scratch `ByteArray`/`Array`(arena 인덱스로 접근, 건드린 항목만 0으로)로 바꾼다. 작은 상태 구조체(`BarycenterData`+`Random`)를 원소마다 넘기면 원소당 객체 2개가 할당되므로 핫 필드만 전달하는 전용 run을 쓴다. `Array.shrink 0`은 저장 공간을 유지하지만(Rust `Vec::clear`) 원소를 하나씩 pop해 O(len)이다.
26. **`Nat` 왼쪽 시프트와 인라인 헬퍼의 join point**(P3L): `lean_nat_shiftl`은 작은 값에서도 out-of-line(GMP 경로 의심)이라 `Nat <<<`로 53비트 키를 패킹하면 느려진다(`UInt64` 시프트 사용; 오른쪽 시프트는 인라인). 인라인된 헬퍼 안의 join point(분기 있는 람다의 `Array.modify` 등)는 바깥 구조체의 생성자 재사용을 깨뜨려 `{ s with … }`가 매번 재할당된다(29필드 `CrossMinSnapshot`) → 생성자 매치 갱신을 `@[noinline]` 함수로 둔다(13·16번과 같은 계열).
27. **참조를 살려 두는 패턴은 복사를 부른다**(PR): 순수 헬퍼의 `Except` 결과를 `| .error _ => g`처럼 갱신 전 값을 돌려주는 분기로 매치하면 그 값이 살아 있어 성공 분기가 배열을 복사한다(`applyVectorChain`, 간선마다 section 복사 → 2차) → 전제 조건을 먼저 검사하고 무조건 갱신한다. `if (a.node n).f.contains e then a else a.modifyNode n …`는 원소 참조를 하나 더 들고 있어 `modifyIn`이 공유로 보고 노드와 배열을 복사한다 → 검사를 갱신 람다 안에서 한다. `HashMap.insert k ((m.getD k #[]).push v)`는 push마다 저장된 배열을 복사(키당 O(degree²)) → 슬롯별 `Array (Array _)`에 `modify`.
28. **부분 조건을 공유하는 `if … && … else if …`**(PR): 공유 부분 조건이 클로저로 묶여 루프마다 박싱된 Float와 `lean_apply_1`이 생긴다(`overlapBounds`) → 비교를 strict `let` Bool로 묶어 조합한다.
29. **결과는 루트 경로가 아니라 오버레이로 쓴다**(JSN): 불변 문서에 결과를 `modifyAtFrom`으로 하나씩 쓰면 쓸 때마다 루트에서 클로저로 내려가고 프린터가 해제할 새 값이 생긴다 → 평탄한 표에 모았다가 문서 순서 한 번의 순회로 double에서 바로 찍는다(transfer 1.31→0.41 ms; 옛 writer는 폴백·테스트 기준으로 유지). `(Number.ofFloatElk x).toFloat`는 `x`와 비트 동일(2^63 미만 정수값은 정확히 복원)이라 "쓴 값 읽기"에 `Number` 할당이 필요 없다. 할당 횟수가 늘 병목은 아니다: 세그먼트 배열을 부모 링크(`JPath`)로 바꾸고 append를 C 한 번(`append3`/`appendPoint`)으로 합쳐도 측정 가능한 차이가 없었고, 프린터의 남은 비용은 C 숫자 포맷·트리 순회·입력 트리 해제·새 출력 버퍼의 첫 접촉 페이지 폴트(`_platform_memmove`)다. `HashMap`은 세는 패스 뒤 `emptyWithCapacity`로 미리 잡아 `expand_go` 재해시를 없애고, 핫 루프의 `s!"{id}_s{i}"` 같은 보간은 필요할 때 출력에 바로 찍는다.
30. **`Nat` 비트 집합의 `1 <<< j`는 `lean_nat_shiftl`로 작은 `j`에서도 GMP `mpz`를 거치고**, 키가 62개를 넘으면 행 자체가 큰 수가 된다(P3P, 26번과 같은 계열) → 32비트 워드를 작은 `Nat`로 `Array Nat`에 두고 `UInt64`로 계산한 뒤 `.toNat`(model order 관계 표: 모델 예제의 비교자 점유 958 → 약 640 샘플).
31. **키가 몇 개뿐인 곳의 `Std.HashMap`은 리셋마다 새로 만드는 비용이 선형 탐색보다 크다** → 임계값(여기서는 32)까지는 키 배열의 선형 탐색, 넘으면 맵(인덱스는 첫 사용 순서 유지).
32. **분기 있는 `@[inline]` 갱신기를 구조체를 분해·재구성하는 호출자 안에 인라인하면 셀 재사용이 막힌다**(13·16·26번 계열, `BarycenterData`) → 그 지점에만 별도 `@[specialize]` 사본을 둔다. 공용 갱신기를 전역 `@[specialize]`로 만들지 않는다: 특수화기가 못 다루는 람다를 넘기는 호출 지점은 클로저+박싱 Float로 떨어진다(Forster `setNodeBary`).
33. **저장된 커서 구조체를 질의마다 복사·수정하지 않는다**(greedy switch 인접 리스트): 저장본은 리셋만 되므로 커서(인덱스·카디널리티·크기)는 스칼라 인자로 넘긴다.
34. **키가 전부 다른 stable 정렬은 결과가 하나뿐**이므로 짧은 배열은 삽입 정렬로 정확히 같다; Java `TreeSet` 키 중복 제거도 작은 집합은 선형 스캔으로 충분하다(위치 16개까지 스캔, 그 뒤 해시 집합).
35. **`IInitializable` 레벨 중 읽히지 않는 필드만 채우거나 no-op인 레벨은 건너뛴다**(`usesEdgeLevel := false`; `AllCrossingsCounter`의 `inLayerEdgeCounts`는 Java도 무시). 순회 자체는 4중 `for` 대신 같은 호출 순서의 꼬리 재귀로.
36. **N² 개가 생기는 작은 레코드는 구조체 배열이 아니라 스칼라 워드 컬럼으로 둔다**(ORM, 직교 라우터 `HyperEdgeSegmentDependency`): 필드 6개를 각각 한 컬럼으로 두면 의존성당 48 B(박싱 전에는 약 96 B)이고, 양끝·위치·가중치(+critical 플래그)를 세 개의 `UInt64` 워드로 패킹하면 24 B다(포트 5,000개 노드 최대 RSS 1,182→648 MB). 컬럼은 2^20−2 워드의 평탄한 머리 뒤에 청크로 이어 두 배 확장 복사를 없앤다(머리 안에서는 읽기 비용 변화 없음, 청크 구간은 약 3%·2,000포트 단일 노드 약 1.15배; 더 큰 청크·균등 분할은 더 느렸다). 컬럼 갱신은 생성자 매치 밖에서 분기한다 — 매치 안에서 분기하면 push마다 표가 해제·재할당된다(13·26번 계열). 옛 표현은 차분 테스트(110만 의존성, 청크 구간 포함)의 기준으로 유지.
37. **어댑터 클로저를 거치는 계산에는 arena 직접 읽기 fast path를 둔다**(ORM, `NodeMarginCalculator.processElkGraph`): `GraphAdapter` 콜백 호출마다 생기는 박싱·클로저 비용은 ElkGraph를 직접 읽는 순수 함수로 없애고(`NodeMicroLayout.forGraph`), 일반 경로(`forAdapter`)는 다른 어댑터와 차분 테스트(300 그래프×16 설정, 예외 포함)의 기준으로 남긴다. rectpacking 0.86~0.89·radial 0.92~0.94·mrtree 0.94~0.96배.
38. **arena만 읽는 상태 비교자는 `StateT σ LayeredM` 대신 arena의 순수 함수로 둔다**(P3C, `ModelOrderPortComparator`/`ModelOrderNodeComparator`): 읽기 전용 필드는 env 구조체(`PortCmpEnv`/`NodeCmpEnv`)로, 가변 상태(관계 표)는 인자로 넘긴다. 결정은 상태를 건드리기 전에 작은 스칼라 코드(`UInt8`: 갱신 순서·반전·결과)로 계산해 관계 갱신을 한 번만 한다. 드문 예외는 센티널 결과로 올려 같은 문구로 다시 던진다. 모나드 판(`compareM`)은 차분 테스트의 기준으로 유지. model-order 포트 계수 800→375·노드 계수 377→194 샘플, 모델 예제 0.887.
39. **재귀 호출 전에 넣고 뒤에 빼는 `visiting` `HashSet`은 둘러싼 호출의 스택이다**(P3C): 배열을 아래로 넘기고 현재 쌍은 재귀 지점(5곳)에서만 push한다 — 재귀하지 않는 호출은 할당이 없다.
40. **키별 행 배열(`Array (Array Nat)`)의 비트 집합 관계 표는 평탄한 한 배열에 stride로 둔다**(P3C, `ModelOrderRelations`): 행 배열의 할당·확장·해제가 키마다 생기던 것이, 키 32개까지는 행이 스칼라 워드 하나가 되어 `record`가 스칼라만 다룬다(stride는 두 배로 늘려 재배치).
41. **`index : σ → κ → Nat × σ`는 호출마다 쌍을 할당한다**(P3C): 할당 없는 `find`(없으면 `size`)와 새 키일 때만 넣는 `ensure`로 나눈다. 쌍을 돌려주는 작은 순수 비교는 `@[inline]`으로 호출자의 분해에 녹인다(생성 C에서 `lean_alloc_ctor` 없음 확인). 노드별 작은 맵은 쌍 배열을 뒤에서부터 선형 탐색(마지막 쌍이 이김 = `foldl insert`)하고 32쌍을 넘을 때만 해시맵을 만든다.
42. **뒤 패스를 위해 요소별 검사 튜플을 쌓지 않는다**(P3C, `CrossMinSnapshot.ofArena`): arena를 같은 순서로 다시 읽을 수 있으면(순수 읽기, 플래그는 0→1만) 그렇게 하고, id는 `filterMap`·`map` 대신 간선에서 바로 push, 노드별 fold는 스칼라 루프 인자의 1패스로 합쳐 구조체 하나를 돌려준다. `ofArena` 178→108 샘플(옛 판 `ofArenaRef`는 차분 테스트 기준, 600 그래프×3 포트 수).
43. **`{ t with a := #[] }`로 배열을 꺼내 갱신 뒤 되넣으면 갱신마다 셀 2개를 할당한다**(P3C, `BinaryIndexedTree`): 생성자 매치(`⟨sums, nums, …⟩`)로 셀을 재사용한다. 계수마다 `new n` 대신 같은 크기의 스크래치 트리를 제자리에서 0으로 지워 재사용한다(`renew`; north/south 계수 포함 4곳).
44. **스캔라인·정렬의 키는 미리 계산해 정수 이벤트 코드로 정렬한다**(CMP, `ScanlineConstraintCalculator.sweep`·layered `EdgeAwareScanlineConstraintCalculation`): 핸들러가 읽는 hitbox·그룹은 sweep 중 바뀌지 않으므로 키(이벤트 코드 `2i+low`의 y와 동률 순위)를 배열에 한 번 넣고 `Array Nat` 코드를 같은 `stableSort`로 정렬한다 — 모든 쌍에 같은 답을 주는 비교자는 같은 순열을 준다.
45. **추가만 하는 핸들러는 순수 커널로 만들고 추가를 (from, to) 쌍으로 기록해 순서대로 재생한다**(CMP, `Kernel.run`): 예외(`Invalid hitboxes`)는 그 앞의 추가를 재생한 뒤 같은 문구로 던진다.
46. **정렬의 `Id.run` 안 `while`/`let mut` 루프는 반복마다 루프 상태 튜플을 만든다**(CMP, 전역 `stableSort`): 같은 알고리즘(16개 run 삽입 정렬 + 상향식 병합)을 꼬리 재귀 `@[specialize]` 함수(`StableSortTR`)로 쓰면 비교자 호출 순서가 같아 비일관 비교자에도 결과가 같다(차분 90 사례, 옛 판 `stableSortReference`). 합성 26개 전부 명령 수 중립 또는 개선.
47. **번호를 다시 매기는 투영은 복사 대신 이동한다**(CMP, 패커 `fastPath`의 `rebuild`/`sync`): 요소를 `set i default`로 꺼내 뒤에 되넣으면 번호 갱신이 제자리에서 된다 — 그 사이에 원본을 읽지 않을 때만 유효하고 멤버가 두 번 나오면 복사로 폴백. 효과 약 1%.
48. **바로 반복되는 멱등 재계산은 건너뛴다**(CMP, `compactPass`의 `changeDirection(UP)` 직후 제약 재계산): 두 번째 실행이 첫 실행이 쓴 것을 읽지 않거나 같게 다시 쓴다는 것을 보인 뒤에만(`fastPath` 플래그에 묶어 참조 판은 유지). ticket 213 명령 수 −3.5%.
49. **읽히기 전에 반드시 덮어쓰이는 쓰기는 하지 않는다**(CMP, `calculateGroupOffsets`의 0 오프셋·중간 참조 값). `let mut x : Option _`와 `let mut f : Float`를 함께 쓰는 루프는 반복마다 Float를 박싱한다 — 인덱스를 돌려주는 꼬리 재귀 스캔으로. 선택적 클로저(lock 함수)는 스캔 전에 매치한다(`none`이면 노드마다 클로저를 부르지 않고 결과 `false`).
50. **macOS에서 부하 중 A/B는 `/usr/bin/time -l`의 instructions retired로 본다**(CMP): 벽시계 A/B는 10%까지 흔들렸지만 명령 수 비율은 약 0.1% 안에서 안정했다(ticket 213 1,000회 19.74G→15.54G).
51. **JSON 객체의 멤버 조회는 객체별 멤버 마스크로 답한다**(JIM, `Value.keyMask`/`lookupK`/`getK`, `JsonAdapter.*K`): 멤버를 한 번 훑어 `Key.all[j]`와 같은 이름이 있으면 비트 j를 켠다(`candidateIndex` + 문자열 동등). 없는 이름은 마스크로 답하고 있는 이름은 옛 첫 출현 스캔을 그대로 타므로 중복 키·예외 문구가 바뀌지 않는다. 정확성은 `candidateIndex(all[j]) = j`에 달려 있고 테스트로 고정한다(importer 멤버 스캔 16% → import 비용 −13~16%).
52. **`Option`을 돌려주는 작은 비인라인 접근자(`lookup`, `get?`, `getArr?`)는 히트마다 `some`을 할당한다**(JIM): `@[inline]`으로 호출자의 매치에 녹이면 사라진다. `Option Float`의 박싱은 호출자 쪽으로 옮겨 가 `scan_generated_c`에 새 `boxFloat`로 보이지만 실행 시 상자 수는 같다(재배치, 새 상자가 아님).
53. **작은 정수의 공유 영속 `Value` 표**(JIM, `Parser.smallIntValues` 0..1023): 값은 불변이므로 수마다 셀 2개의 할당·해제를 모듈 초기화 약 0.4M 명령과 맞바꾼다. 반대로 파서의 값별 결과 레코드(`PR`) 제거는 이득이 없었다(+0.2% 명령): 파서는 제어 흐름·바이트 접근에 묶여 있고 Lean의 작은 할당은 싸다.
54. **Lean 4.35 C에서 `{ x with f := … }`도 생성자 매치 갱신도 배타성 검사 전에 모든 필드를 증가시키고 재사용 때 다시 감소시킨다**(JIM, `ElkNode` 13필드의 `addOutgoing`): 큰 arena 셀의 제자리 갱신도 필드 객체 전부를 건드리는 캐시 미스를 내며 소스 수준 해법은 없다 — 셀을 작게 두거나(스칼라 컬럼, 36번) 갱신 횟수를 줄이는 것만 남는다.
55. **상호 꼬리 호출은 C 백엔드에서 루프가 아니다**(JIM, `parseArrayItems`): 자기 재귀 배열 루프를 두 함수로 나누면 깊이 = 배열 길이의 진짜 재귀가 된다. `next`가 자기 호출인 `@[inline]` 연속 헬퍼로 쓴다(생성 C로 확인).
56. **출력 버퍼는 입력 배수가 아니라 레이아웃된 그래프의 수치로 잡는다**(JIM, `transferBytesEstimate`/`outputCapacity`): 64·도형+32·간선+128·section+40·굴곡점(+입력, pretty 3배; 합성 26+코퍼스 153개에서 압축 ≤1.03·pretty ≤2.6배). RSS는 touched 페이지만 세므로 넉넉한 `stringWithCapacity`는 가상 메모리만 쓰지만, WASM 선형 메모리 예약을 묶고(500 MB 입력의 4 GB 예약 제거) 추정이 모자랄 때의 두 배 복사(옛 4배는 layered에서 4.8배·pretty 10배라 재확장)를 없애려면 수치로 잡아야 한다.
57. **부하 중 벽시계 A/B는 무의미할 수 있다**(JIM, 부하 8~19에서 26 시나리오 ±15%, 바뀌지 않은 force/stress 포함): `/usr/bin/time -l`의 명령 수(50번)와 함께, 코퍼스는 단일 프로세스 명령 수에서 시작 비용(약 ±0.5M 명령 잡음)을 빼고 5M 명령 미만 모델은 판단에서 제외한다.
58. **비인라인 `IO`/`StateRefT` 함수는 반환마다 결과 객체(`lean_alloc_ctor(0,1,0)`)를 할당한다**(SMF, SweepM의 `holderAt`): 작은 핫 접근자는 `@[inline]`. 같은 이유로 모나드 `for`는 범위와 루프 상태를 호출마다 만든다 — 순수 꼬리 루프로(`randomHolderIn`, 최대 64홉 동일).
59. **`Inhabited`가 없어 `modifyIn`을 쓸 수 없는 요소의 `Array.modify`/`Array.map`에 인라인 레코드 갱신 람다를 넘기면 슬롯을 비우기 전에 요소의 배타성을 검사해 갱신마다 재할당한다**(SMF, P3 `modifyHolder`의 17필드 holder, `PortContext.with*`): 갱신자를 `@[noinline]` 바깥 함수로 넘긴다(`Array.map`(`mapMUnsafe`)도 같은 결함). `scripts/perf/scan_modify_order.py`가 생성 C에서 이런 16번 계열 지점을 찾는다(Layered/Common/Core 192→176; 남은 것은 `JavaTreeBin` 약 100·`BreakingPointInserter`·`LinearSegmentsNodePlacer`·`KVectorChain.offset/scale`·`LayoutConfigurator`·Spacings 빌더).
60. **`let h ← get…; modify …; return h.f`는 갱신 동안 `h`를 살려 두어 복사를 강제한다**(SMF): 필드를 먼저 투영한다(`takeOrder`), 갱신 뒤에 쓸 사본(`SweepCopy`)은 갱신 전에 만든다.
61. **실행 중 고정인 설정(`getenv`, 시작 시 trace 플래그)은 프로세서마다가 아니라 실행 범위마다 한 번 읽는다**(SMF, `TraceRecorder.runTraceDir`: 프로세서마다의 `getenv`가 2노드 레이아웃의 1.5%). 플래그가 꺼져 있을 때 호출만 전달하는 래퍼(`AlgorithmAssembler.traced`)는 원래 값을 그대로 돌려준다.
62. **Java `long`을 `Int`로 뽑으면 대개 small-Int 범위를 벗어나 GMP를 탄다**(SMF, `Random.nextLongBits`/`setSeedBits`, 최소화기 `randomSeed : UInt64`): 두 보수 비트 패턴으로 유지하고 trace 출력만 `toInt64.toInt`로 바꾼다(비트·생성기 상태 동일, 차분 2,000 생성기).
63. **Java가 빈 입력에서 증명 가능하게 0을 계산하는 곳은 같은 검증을 거친 뒤 건너뛴다**(SMF, 라벨 없는 노드의 `computeInsideNodeLabelPadding`: `validatePlacements`와 그 예외 문구는 먼저 실행, 전체 판은 `…Ref`로 테스트 기준; 2노드 레이아웃의 1.3%).
64. **0.1~0.3 ms 모델의 명령 수 A/B는 같은 바이너리끼리도 부하 중 0.5~0.8% 흔들린다**(SMF): 1% 미만 차이는 잡음으로 본다. 2노드 레이아웃의 약 40%는 mimalloc 할당/해제와 TLS 조회(`_tlv_get_addr`)가 수백 호출 지점에 흩어진 것이라 단일 큰 해법이 없다 — 남은 큰 조각은 P3 holder 생성(약 12%: `Initializable` 클로저 4개·스냅샷·holder 2개)이다.
65. **`modifyIn`의 장벽은 갱신 직전에 같은 요소를 읽었을 때 무너진다**(M16, `xs[i]?`·`back?`·조건의 `xs[i].f`): 컴파일러가 그 읽기와 `modifyIn`의 읽기를 합쳐 배타성 검사를 슬롯 비우기 위로 올리므로 갱신마다 재할당된다(GreedySwitch `removeFirst`/`addAdjacencyOf`, greedy 겹침 제거). 그 경우 `@[noinline]` 갱신자 + 일반 `modify`가 견고하다.
66. **같은 타입의 셀 둘을 받는 `@[noinline]` 갱신자는 엉뚱한 셀을 재사용할 수 있다**(M16, `addTo (o v : KVector)`): 모든 호출이 공유하는 `o`를 재사용해 매번 할당했다 — 다른 인자는 스칼라로 넘긴다(`addTo ox oy v`).
67. **같은 람다의 `Array.map` 특수화는 모듈 간에 공유된다**(M16): 헬퍼(`KVectorChain.offset/scale`)의 map을 고치면 사용자(ElkUtil, MrTree, RecursiveGraphLayoutEngine, Disco)가 자기 특수화를 얻어 hit가 사용자 파일 아래 다시 나타난다. `scan_modify_order.py`는 전체 트리로 돌리고 사용자를 고친 헬퍼로 돌린다(Layered/Common/Core 176→7, 전체 183→14; 남은 것은 `HyperedgeCrossingsCounter` 참조 경로 4·`InteractiveCycleBreaker` 2·`SelfLoopPreprocessor` 1·Disco/Force/RectPacking 7).
68. **루프 안에서 반복되는 옵션 유래 결정은 1칸 캐시에 둔다**(M16, `needsModelOrderBasedOnParent`: 자식마다 8회 조회 ×2): 부모 키의 1칸 캐시를 각 노드 루프 시작마다 비운다 — 루프가 그 옵션을 쓰지 않음을 확인한 뒤에만. 조회 샘플 22→11.
69. **실제 모델의 속성 맵은 항목 2~5개라 `indexFrom` 비용은 스캔 길이가 아니라 호출 횟수다**(M16): Bloom 마스크 필드는 단일 필드 `PropertyMap`을 bare array로 저장하지 못하게 해 set마다 할당·조회마다 포인터 홉을 더한다. 호출 지점을 줄이고 `getRaw?`를 인라인한다(52번 계열; 남은 2.7%는 GraphConfigurator·P3 `readSettings`·`NodeContext.new`·`getDirection`에 흩어져 있다).
70. **`let nd ← getNode n; modifyNode n …; … nd.f`는 갱신 동안 `nd`를 살려 노드를 복사한다**(M16, `GraphConfigurator.copyPortConstraints`; 27·60번 계열): 갱신 전에 `nd.f`를 투영한다. BK `checkOrderConstraint`의 층 스캔은 `pos`를 언박싱 Float로 유지하는 순수 꼬리 루프로(로그 호출 순서·문구 동일).
71. **`IInitializable`식 콜백 체인은 꺼낸 arena 위의 순수 1패스로 바꿀 수 있다**(P3H, `GraphInfoHolder.FusedInit.run`): 구현체 넷의 표를 값으로 만들어 ref에 한 번 쓰고 `initAfterTraversal`은 리스트 순서로 돌린다. 증명 의무 — 콜백은 id와 자기 상태만 쓰고 실패하지 않는다; 같은 id 쓰기는 사이에 읽기가 없으면 합칠 수 있다; 서로 다른 필드를 만지는 패스는 교환 가능하다(`cachePortSides` vs id 쓰기). 일반 경로는 플래그(`fused := false`) 뒤에 두고 전체 상태 지문을 비교한다(2,000 holder; 고의로 깨뜨린 판은 794 실패). 2노드 레이아웃 명령 수 −2.7%.
72. **메서드 클로저 레코드(`toHeuristic`, `toSweepPortDistributor`)는 holder마다 클로저 20~30개와 호출마다 박싱 인자의 `lean_apply`를 낸다**(P3H): 구체 구현의 inductive(`HeuristicImpl`/`PortDistributorImpl`)와 `match` 디스패치로 바꾸고 레코드는 일반·참조 코드에만 만든다(−0.9~−1.4%). 난수 소비(`PortDistributorImpl.create`의 `nextBoolean` 1회)와 상수(`isDeterministic`·`alwaysImproves`)는 그대로.
73. **작은 할당만 줄이는 변경(스크래치 버퍼·선크기 배열·공유 빈 배열)은 명령 수를 거의 바꾸지 않는다**(P3H, ≤0.15%): mimalloc의 작은 할당은 싸다. 호출·패스·클로저를 없애는 것이 이득이고, 할당만 줄이는 변경은 자명하게 안전할 때만 둔다(`CrossingsCounter` 스크래치는 −0.03%로 철회).
74. **증명 가능하게 현재인 캐시는 할당 없이 확인하고 그대로 둔다**(P3H, `sideCacheCurrent`: 각 side의 마지막 run을 `findPortIndices`와 대조): 다시 만들고 옛것을 해제하는 대신(−0.25%).
75. **부하 중 A/B의 레이아웃당 명령 수는 (min₃ ins(N) − min₃ ins(1)) / (N−1), N = 5000으로 잰다**(P3H): 부하 7~17에서 약 ±0.1%로 안정. 단일 프로세스 시작 비용은 부하에서 최대 50M 명령까지 흔들려 0.1~0.3 ms 모델 1회 실행을 덮는다(57·64번 계열). 벽시계 A/B는 시나리오별로 교차 실행한다 — 부하 10 이상에서 전체 묶음 라운드는 바뀌지 않은 코드에서 1.5배까지 흔들렸다.
76. **ordinal로 정렬·중복 제거되는 프로세서 슬롯은 비트 집합이다**(FIX, `GraphConfigurator.assembleFast`): 슬롯별 `UInt64`(ordinal 61개)의 켜진 비트를 오름차순으로 돌며 불변 레지스트리에서 프로세서를 꺼내면 일반 조립과 같은 리스트가 된다. 일반 조립기는 trace 스위치·미등록 항목의 폴백이자 차분 기준으로 유지(2,000 옵션 맵). 작은 모델 −4.3%.
77. **오래 사는 작은 객체가 할당기를 받치고 있을 수 있다**(FIX): 조립기의 phase 객체를 없애자 mimalloc이 P3 sweep마다 페이지를 해제·재할당했다(grav 모델 100회에 페이지 할당 29→68.6K, `madvise`·`mi_page_free_list_extend`가 프로파일에, 다른 모델 뒤 실행 시 벽시계 +80%). `MIMALLOC_SHOW_STATS=1`의 `pages` 합계와 `MIMALLOC_PURGE_DELAY=0`(증폭)으로 진단한다. Java의 `setPhase` 상태를 조립기에 그대로 둔다.
78. **어댑터 없는 fast path의 빌더는 공유한다**(FIX, `NodeContext.build`): 어댑터를 읽는 단계와 컨텍스트 빌더를 분리하고 `defaultOverride`를 `@[specialize]` 함수 인자로 받으면, arena 경로는 상수를 넘겨 클로저 호출이 사라지고 논리는 일반 경로와 공유된다(37번 계열; 차분 3,000 그래프).
79. **핫 스캔의 `USize` 인덱스**(FIX, `PropertyMap.indexFrom`): 증명된 `USize` 인덱스와 `uget`으로 바꾼 키 스캔이 작은 모델에서 −1.5%(15번 관용구를 가장 뜨거운 스캔에 적용).
80. **null 모니터의 인라인 디스패치**(FIX, `ProgressMonitor`): `begin/done/subTask/isCanceled`를 `ProgressMonitor.state`에 대한 `@[inline]` 디스패치로 두면 null 모니터에서는 호출도 `IO` 결과 객체도 없다(−1.4%; 58번 계열). 기본 모니터 경로(`beginBasic` 등)는 의미 불변.
81. **`let mut g` + `modifyCNode`/`modifyCGroup` + `continue`/분기의 `for` 루프는 join마다 arena 레코드와 요소를 재구성한다**(P3R, `LongestPathCompaction.Pure`): 언팩 배열 위의 꼬리 재귀 루프로 쓰고 레코드는 클로저가 필요한 곳에서만 만든다(ticket 213 −4.2%).
82. **자주 쓰는 데이터 모양의 경우가 있는 전략 클로저는 데이터형이 있는 inductive로 둔다**(P3R, `LockFunction.flags`, `SpacingsHandler.individualMin`): 데이터형은 클로저·박싱 결과·그래프 값 없이 인라인 평가되고 루프 불변 호이스팅(`isLockedGroup` 그룹마다 1회)이 가능하다. 클로저형은 일반 사용자용으로 유지.
83. **사전식 정렬의 소비자가 키에서 유도되는 성질만 읽으면 키를 2^62 미만 `Nat`으로 패킹해 키 자체를 정렬한다**(P3R, 겹침 코너): 같은 키는 소비자에게 구별되지 않으므로 어떤 정렬이든 결과가 같다(범위 밖 값은 참조 경로 폴백; InverseKinematics −4.9%·CounterMachine −2.9%). `stableSort … compare`보다 keyed `Nat` 패스가 낫다(`Ordering`+`Ordering.ctorIdx` 비용 −1.2%).
84. **정렬이 여전히 구조체를 옮겨야 하고 비교자가 싼 3필드라면 패킹은 손해다**(P3R, 하이퍼엣지 정렬 키: +0.4%).
85. **모나드 접근자를 핸들러 형태 `match`로 나눌 때는 분기마다 `return` 하나씩 쓴다**(P3R): join 뒤에 클로저의 박싱된 `Float` 결과를 풀었다 다시 싸는 대신 그대로 전달된다.
86. **독립 하위 트리의 병렬화는 arena 값 포크 + 소유 표 + 순서 병합으로 한다**(PAR, 4.7): 하위 트리를 추출·복사하지 않고 영속 배열의 값을 task에 넘기면 첫 쓰기에서만 복사되고, 도메인 밖 요소의 불변은 `withPtrEq`(같은 객체)로 거의 공짜로 확인된다. 병렬 모드의 추가 명령 수는 코퍼스 전체 +1.6%(소유 표·검사·병합·MT 표시).
87. **task에 넘긴 객체는 MT로 표시되어 참조 카운트가 원자적이 되고, 전역 `IO.Ref`는 영속이라 항상 원자적 경로를 탄다**(PAR): 전역 카운터·캐시는 `modify`/`modifyGet`(take 뒤 set)만 쓰고 `get` 뒤 `set`은 쓰지 않는다; MT 객체는 배타적이지 않으므로 병렬 구간 뒤 첫 쓰기에서 한 번 복사된다.

## 8. 배포 설계
- **CLI**: `elk layout [-f json|elkt] [-a <algorithm>] [-o out] [--pretty] [--sort-keys] [--trace-dir DIR] [--lenient | --strict] input`, `elk convert`, `elk algorithms|options|categories`, `elk --version`.
- **FFI**: `@[export elk_layout_json] (graph options : String) : String`(오류는 JSON `{"error": "..."}`), `elk_known_layout_algorithms/options/categories`, `elk_init`(모듈 initializer + `ensureInitialized`).
- **NAPI**: Node-API C 애드온(`plugins/org.eclipse.elk.napi/src/elk_napi.c`)이 `libelklean.a`(`elk_lean.h` C API, `scripts/build_ffi.sh`)를 링크, elk-rs와 같은 6개 플랫폼 패키지 구조(`scripts/build_napi.sh`).
- **GMP(LGPL v3) 배제**(`docs/gmp-licensing.md`, G1): 툴체인 `libleanrt.a`는 GMP를 정적으로 포함하므로 배포되는 네이티브 산출물(릴리스 CLI, C 라이브러리 번들, NAPI 애드온)은 Lean v4.35.0 소스의 런타임을 `LEAN_USE_GMP` 없이 다시 컴파일한 `libleanrt_nogmp.a`로 링크한다(`scripts/build_runtime_nogmp.sh`, `ELK_NO_GMP=1`; Init/Std는 `lean.h`에 GMP 의존 코드가 없어 재생성 불필요). 큰 수 차분 테스트·코퍼스·trace·`lake test`·npm 테스트가 GMP 빌드와 바이트 동일하고 성능 차이는 측정 오차 안(0.96~1.02). 개발용 `lake build` 산출물은 배포하지 않으므로 그대로 둔다. WASM은 처음부터 GMP 없음.
- **WASM**(`plugins/org.eclipse.elk.wasm`, `scripts/build_wasm.sh`): Lean 런타임 `src/runtime`(v4.35.0 소스, 단일 스레드, GMP 없음, libuv 호환 셈 `c/uv_compat`)과 Init/Std C(툴체인 `lean -c`로 재생성, 릴리스 오브젝트와 793/793 바이트 일치 검증) + 모든 Elk 모듈 C + `elk_lean.c`를 emscripten 6.0.13으로 컴파일. **`-sMEMORY64=2`**(64비트 C를 wasm32로 낮춤): Lean 생성 C는 32비트 타깃에서 `2^31` 이상 리터럴을 매번 힙 bignum으로 만들고 해제하지 않아(누수·느림) 순수 wasm32는 쓰지 않는다. 산출물: Node CJS(동기 초기화) + 브라우저 ESM, `.wasm` 18.9 MB(brotli 2.0 MB), mimalloc. 깊은 재귀(JSON 중첩·compound 계층·mrtree/radial 트리 순회)는 호출 스레드의 JS 엔진 스택(V8 기본 약 1 MB)에 걸리므로 npm 패키지의 `workerUrl` 모드는 `worker_threads` Worker를 `resourceLimits.stackSizeMb`(옵션 `workerStackSizeMb`, 기본 64 MB)로 만들고 그래프를 JSON 문자열로 전달한다(구조화 복제는 약 1,000단계, `JSON.stringify`는 약 3,000단계가 한계; W2 측정표는 `plugins/org.eclipse.elk.js/README.md` "Limits"). 브라우저 Web Worker의 스택은 JS에서 바꿀 수 없어 응답성 확보용이다. 메모리는 `-sMAXIMUM_MEMORY=4GB -sINITIAL_HEAP=16MB`(W3; 초기 41.9 MiB, 포트 8,000개 노드까지 네이티브와 동일 출력)이고, Lean의 `lean_internal_panic`(`exit(1)`)로 죽은 인스턴스는 명확한 Error를 던지며 npm 로더·Worker가 다음 호출에서 새 인스턴스로 바꾼다. `MEMORY64=2`는 emsdk 6.0.13에서 deprecated 경고(#27952)만 있고 제거 일정이 없으며 `MEMORY64=1`(진짜 wasm64)은 1.95배로 느려서 **유지**(emsdk 올릴 때 재확인, `plugins/org.eclipse.elk.wasm/README.md`).
- **릴리스 빌드(16차 BLD + 0.12.1 OPT-BUILD/OPT-WASM)**: `scripts/build_release.sh` — Lake가 만든 `.lake/build/ir/**.c`를 같은 플래그 + `-flto=thin`(+ `-fprofile-use`)으로 다시 컴파일하고 no-GMP 런타임(LTO ABI 브리지 + macOS arm64 자기검증 Fast TLS `ELK_DARWIN_FAST_TLS=1`)도 ThinLTO 비트코드로 빌드해 한 번에 링크(툴체인 clang + ld64.lld, ThinLTO 캐시). PGO 프로파일은 `scripts/build_pgo.sh`가 합성·코퍼스·무작위 표본으로 훈련해 `.reference/pgo/`에 둔다(git 밖, 재생성). 전 모듈 PGO(`ELK_PGO_EXCLUDE=""`)를 기본 적용하며, 부동소수점 플래그는 그대로(`-ffp-contract=off`)이고 출력은 Lake 빌드와 바이트 동일이 게이트. WASM은 Lean 4.35.0 C/C++ LTO ABI 브리지 + `LEAN_MIMALLOC` + 선택적 ThinLTO(Elk `-Os -flto=thin`, Runtime `-O3 -flto=thin`, Init·Std `-Oz` 비-LTO)를 적용한다. 상세 `docs/build-optimization.md`.
- **npm**: elk-rs `plugins/org.eclipse.elk.js`의 로더(플랫폼 NAPI → 로컬 .node → WASM 폴백, Worker 모드)와 typings 구조를 그대로 이식.

### 8.1 브라우저 데모(elk-live 대체) 설계 (Phase 10)
- **대상**: `external/elk-live`(ElkGraph Web: Java Xtext 언어 서버 + Monaco/sprotty/elkjs 클라이언트)의 사용자 기능 — `.elkt` 텍스트 편집과 동기화된 그래프 보기, 예제 선택 — 를 **서버 없이** 제공한다. Java 언어 서버(Xtext LSP: 파싱·검증·자동완성·포매팅)는 포팅하지 않고 클라이언트 안에서 대체한다(비목표 참조).
- **위치·스택**: `plugins/org.eclipse.elk.live`(elk-live `client/`에 대응; Java 플러그인 대응은 없음). TypeScript + Vite, Monaco Editor(최신 안정판, Monarch 토크나이저로 `.elkt` 강조), sprotty(최신; elk-live의 노드·포트·라벨·간선 섹션·junction point 시각 모델을 참고), 로컬 npm 패키지 `elk-lean`(`plugins/org.eclipse.elk.js`, `file:` 의존)의 WASM 백엔드를 Web Worker 모드(`workerUrl`)로 사용. elk-live의 오래된 의존(sprotty 0.8, monaco 0.14)은 쓰지 않되, 보이는 동작과 모양(Monaco 0.14의 편집기 옵션·접기 아이콘, Xtext 서버의 접기 범위, Bootstrap 5.0.0의 링크·버튼 상태)은 그 버전에 맞춘다(2026-11-02).
- **`.elkt` 변환 API(새 공개 API)**: Lean `Elk.Text.parseElkt`(+ `applyDefaults`)와 JSON exporter를 묶은 `convertElkt`를 C API `elk_lean_convert_elkt(const char* elkt, int* is_error)`(`elk_lean.h`), `Elk.Ffi` export, NAPI 애드온, WASM `EXPORTS`/`elk_lean_api.js`, npm 로더·typings(`elk.convertElkt(text) → ElkNode JSON`)에 모두 노출한다. 결과는 CLI `elk convert --to json`과 바이트 동일해야 하며, 파서 오류는 Lean 파서의 행·열 메시지를 그대로 전달한다(Xtext 메시지와 같을 필요 없음).
- **편집기 기능 수준**: 문법 강조, 파서 오류 마커(행·열), 옵션 키 자동완성(`knownLayoutOptions()`의 id·그룹·열거형 값), 예제 페이지 `examples.html`(`external/elk-models`의 examples `.elkt`를 빌드 시 복사; 카테고리 트리 TOC·설명·`?e=` 링크·히스토리). 페이지 구성은 elk-live와 같은 4개 — `index.html`(ELK Demonstrators 랜딩), `elkgraph.html`(ELKT 편집기), `json.html`(ELK JSON 편집기, JSON5 입력), `examples.html` — 이고 ELK 버전 선택 메뉴는 단일 엔진이라 배지로 대체한다(2026-11-02 LIVE3). 포매팅·리네임 등 LSP 고급 기능은 비목표. 접기 범위는 Xtext 서버의 `textDocument/foldingRange`를 클라이언트에서 재현한다(`src/editor/elkt-folding.ts`, 서버 응답 fixture로 검증); hover 카드는 원본에 없으므로 두지 않는다.
- **동작**: 편집 뒤 디바운스 → `convertElkt` → `layout`(Worker) → sprotty 모델 갱신; 오류는 편집기 마커와 상태줄에. WASM(약 19 MB)은 Worker에서 비동기 로딩하고 로딩 상태를 표시한다. `MEMORY64=2` 빌드이므로 지원 브라우저(Chrome·Firefox 최신, Safari는 확인)를 문서화한다.
- **호스팅**: 정적 산출물(`dist/`)만. `pages.yml`이 `main` 푸시마다 WASM을 빌드해 GitHub Pages(`https://openedges.github.io/elk-lean/`)에 배포한다(2026-11-02). 로컬은 `npm run dev`.
- **라이선스**: elk-lean과 같은 EPL-2.0 OR GPL-3.0-or-later. elk-live 코드를 가져오면 EPL-2.0 헤더와 `NOTICE`에 출처를 적는다(sprotty EPL-2.0, Monaco MIT).
- **검증**: (1) `convertElkt` vs `elk convert` 898개 `.elkt` 바이트 동일(npm 테스트에 추가, NAPI·WASM 양쪽), (2) 데모 빌드 성공과 브라우저 스모크(Playwright가 설치 가능하면 편집→렌더 1회; 아니면 Node에서 번들·Worker 로딩 테스트), (3) 레이아웃 수치는 같은 WASM이므로 CLI와 자동 동일. 품질 게이트(`lake build` 경고 0, `lake test`, npm 테스트)는 그대로.

### 8.2 CI·릴리스 설계 (Phase 9, GitHub, 2026-11-02 사용자 지시)
- **위치**: `github.com/openedges/elk-lean`(리모트 `github`, `main`의 upstream). GitLab(`gitlab.chipsketch.com`)의 `.gitlab-ci.yml` 초안은 제거. 러너는 GitHub 호스트만(ubuntu x64·arm64, macOS arm64·Intel, windows-latest) — 자체 러너·Docker 이미지 결정이 필요 없다.
- **워크플로**(`.github/workflows/`, 공통 composite action `.github/actions/{pins,setup-lean,lean-sources,setup-emsdk}`가 `lean-toolchain`·`mise.toml`·`scripts/build_wasm.sh`의 핀을 읽는다): `ci.yml`(푸시·PR: Linux x64·macOS arm64·Windows x64에서 `lake build` 경고 0·`lake test`·no-GMP C API·애드온·npm 테스트, WASM 빌드·테스트, 데모 빌드·Node·헤드리스 Chrome 테스트), `release.yml`(`v*` 태그·수동: darwin-arm64/x64(ThinLTO + 전 모듈 PGO + Fast TLS)·linux-x64/arm64·win32-x64-msvc 네이티브 번들(릴리스 CLI·C API·애드온, `__gmp` 0 게이트)과 WASM 번들, npm trusted publishing(`scripts/publish_npm.sh`, 환경 `npm`), GitHub Release 첨부; 수동 실행은 dry run), `pages.yml`(`main` → GitHub Pages 데모), `parity.yml`(수동·주간: ELK Java 결과·ELK Text·elk-rs parity, 게이트는 `.github/scripts/parity_gate.sh`의 최소 일치 수), `perf.yml`(수동: 공유 러너라 정보용).
- **배포 채널**: GitHub Release(플랫폼별 `elk-lean-<v>-<triple>.tar.gz` = `bin/elk(.exe)`+`lib/libelklean.a`+`lib/libleanrt_nogmp.a`+`include/elk_lean.h`+`ldflags`, `elk-lean-<v>-wasm.tar.gz`, 애드온 `.node`), npm(`@openedges/elk-lean` + 플랫폼 5개(`darwin-arm64`·`darwin-x64`·`linux-x64-gnu`·`linux-arm64-gnu`·`win32-x64-msvc`); `linux-x64-musl`은 툴체인이 생길 때까지 템플릿), Lean은 Reservoir 자동 색인(업로드 없음; 조건: 공개 저장소·루트 `lake-manifest.json`·GitHub 인식 OSI 라이선스·별 2개 이상; `lakefile.lean` 메타데이터). cargo 배포는 없음(사용자 결정: Lean 프로젝트라 크레이트를 만들지 않음).
- **버전**: `scripts/bump_version.py`(`--check`/설정)가 `lakefile.lean`·`Api.lean`·`elk_lean.c`·`chrome.ts`·`index.html`·`scripts/java/pom.xml`·npm 매니페스트 및 lockfile을 맞춘다. 태그는 `VERSIONING.md`대로(`vX.Y.Z`, `+lean.N`), `release.yml`이 태그와 매니페스트 버전의 일치를 검사한다.
- **유지보수자 수동 단계**(2026-11-02 완료, `v0.12.1` 2026-11-30 Windows 포함 6개 패키지 OIDC 검증 완료): npmjs.com에 패키지별 trusted publisher 등록(첫 버전은 수동 게시 뒤), GitHub 환경 `npm` 생성, Pages 소스 = GitHub Actions, 저장소 별 2개. 추후 새 플랫폼 패키지(`linux-x64-musl`)를 추가하면 그 패키지만 같은 절차를 다시 밟는다.
- **Linux/Windows 링크**: Linux no-GMP 런타임은 시스템 g++로 컴파일(initial-exec TLS)하고 C API 스모크·애드온·relink된 CLI를 시스템 `c++` + 정적 libstdc++/libgcc로 링크한다(툴체인 libc++ 헤더 미동봉, `HISTORY.md` Phase 9 메모). 따라서 Linux 번들·애드온은 빌드 러너(ubuntu-latest)의 glibc 이상을 요구한다. Windows(`win32-x64-msvc`)는 MSYS2 CLANG64에서 `ELK_NO_GMP=1`로 빌드하고 `libc++`/`libc++abi`/`libunwind`/`libpthread`를 정적 링크해 System32 DLL만 임포트한다.
- **미해결·후속**: `linux-x64-musl`(musl Lean 툴체인 없음), Linux 릴리스 CLI의 ThinLTO/PGO 프로파일, Intel macOS 러너 퇴역(2027) 뒤 darwin-x64 빌드 방법, Linux 바이너리의 glibc 하한을 Lean 바이너리 수준으로 낮추기(툴체인 sysroot 스텁 + 옛 glibc 헤더로 런타임 컴파일).

## 9. 리스크와 대응

| 리스크 | 영향 | 대응 |
|---|---|---|
| WASM: Lean 런타임의 emscripten 빌드가 현재 CI에서 비활성(libuv/pthread 의존) | 브라우저 배포 지연 | **해결(W1)**: libuv 호환 셈 + `MEMORY64=2`로 빌드, realworld 550/550 일치, 네이티브 대비 1.5배. `MEMORY64=2` deprecated(W2 조사): 제거 일정 없음, 대안 `MEMORY64=1`은 1.95배로 느림 → emsdk 6.0.13 고정 유지, 제거가 잡히면 `-m64` + `wasm-opt --memory64-lowering` 자체 수행 검토 |
| Lean 컴파일 시간(대형 do-block 느린 elaboration) | 개발 속도 | 파일당 1 클래스 유지, 긴 함수 분할, `maxHeartbeats` 상향, 모듈 병렬 빌드 |
| in-place 규약 위반으로 O(n²) 복사 | 성능 | 코드리뷰 체크리스트, 벤치마크 회귀 게이트(5%) |
| 안정 정렬에서 비일관 비교자의 결과 차이(TimSort vs 병합) | parity 드리프트 | drift 발생 시 해당 비교자에 한해 TimSort 동작 재현 |
| HashMap 순회 순서 의존 | 비결정성 | 삽입 순서 구조 사용, elk-rs가 정렬한 지점은 동일하게 정렬 |
| Java 부동소수점(`float` 캐스팅, `Math.round`) 미세 차이 | parity 드리프트 | Java 헬퍼 1:1, trace 비교로 단계 특정 |
| `Nat` 뺄셈 절단, 배열 범위 밖 접근 시 panic 후 계속 진행 | 잘못된 결과 | 음수 가능 값은 `Int`, 테스트 시 `LEAN_ABORT_ON_PANIC=1` |
| 내부 속성 typed 필드 전환 누락 | 포팅 오류 | 대응표 문서 + 컴파일 타임 타입 검사가 누락을 드러냄 |
| Java 기준값 부재(JDK 없음) | 3자 검증 불가 | **해결**: JDK 21·Maven을 mise로 설치, Maven Central ELK 0.12.2로 `scripts/run_java_baseline.sh` 기준값·trace 생성(2장) |
| ELK Java 결과의 컨텍스트 의존(identity hash 순서) | 모델 ~6%에서 Java 자체가 실행마다 다른 결과 | `--reverse`/`--shuffle`/단일 실행으로 변동 모델을 식별하고, elk-lean 결과가 Java 결과 집합에 속하는지로 판정 |

## 10. 코딩 규약 요약 (상세: `AGENTS.md`)
- 파일 1개 = Java 클래스 1개, 모듈 경로는 Java 패키지 경로를 CamelCase로 변환.
- `namespace Elk.<Plugin>...`; 공개 API에는 docstring, Java 원본 클래스명을 docstring 첫 줄에 기재.
- `partial def`는 종료 증명이 비자명한 루프에 한해 허용. `panic!`, `unsafe`, `sorry` 금지(`Dynamic`의 `TypeName`은 예외).
- `List` 대신 `Array`, `String.append` 대신 보간, 재귀 대신 `for`/`while`.
- 경고 0 유지(`set_option linter.* false` 금지).

## 11. 작업 할당과 진행 기록

### 11.1 에이전트 모델·노력 추정 (규칙: `AGENTS.md` "작업 할당 규칙")
작업 시작 시 항목별로 모델과 effort를 추정해 할당하고, 결과를 `HISTORY.md`의 작업 할당표에 기록한다. Phase별 초기 추정:

| Phase / 작업 | 대응 원본 | 모델 | effort | 비고 |
|---|---|---|---|---|
| 1. 기반 규약(ids, enum 매크로, 속성 시스템, 그래프 arena, 모나드, 정렬, Random) | `graph/*`, `core/util/mod.rs` | fable(주) | max | 규약 확정 작업, 직렬 |
| 1. `Elk.Core.Options` 열거형 전부 + `CoreOptions` + 메타데이터 등록 | `core/options/*` (2.9K줄) | sonnet | high | 기계적이나 양이 많음, 메타데이터 수치 검증 필수 |
| 1. `Elk.Core.Data` 레지스트리·resolver·validation | `core/data/*`, `core/validation/*` (1.9K줄) | opus | high | 전역 상태·조회 규칙 |
| 1. `Elk.Core.Math` 나머지(ElkMath, BezierSpline, CubicSpline) | `core/math/elk_math.rs` 등 (1.2K줄) | sonnet | medium | 수치 1:1 |
| 1. `Elk.Core.Util` 나머지(ElkUtil, ElkSpacings, adapters, progress monitor, IndividualSpacings) | `core/util/*` (4K줄) | opus | high | ElkGraph arena API에 밀접 |
| 1. 단위 테스트 이식(core/graph) | `core/tests`, `graph/tests` (6K줄) | sonnet | medium | 통과 기준 동일 |
| 2. JSON Value/파서/프린터 | (자체 설계) | fable(주) | high | 출력 포맷 규약 |
| 2. JSON importer/exporter/transferLayout | `graph.json/*` (7.3K줄) | opus | xhigh | 좌표 모드·섹션 처리 세밀 |
| 2. `RecursiveGraphLayoutEngine`, Fixed/Box/Random/Topdown provider | `core/*.rs`, `core/util/*_layout_provider.rs` (2.6K줄) | opus | high | |
| 2. CLI·parity 파이프라인 스크립트 | elk-rs `scripts/` | sonnet | medium | |
| 3. alg.common nodespacing | `alg.common/nodespacing/*` (6K줄) | opus | xhigh | 라벨/포트 배치 수치 민감 |
| 3. alg.common networksimplex, compaction, polyomino, spore, utils | 나머지 11K줄 | sonnet/opus | high | 모듈별 분할 |
| 4a. layered 그래프 모델·importer/exporter·드라이버·trace | `layered/graph/*`, `elk_layered.rs`, `trace_recorder.rs` (10K줄) | fable(주)+opus | xhigh | 내부 속성 typed 필드 대응표 작성 |
| 4b. P1 cycles, P2 layers | `p1cycles/*`, `p2layers/*` (6K줄) | sonnet | high | |
| 4c. intermediate 프로세서 ≈60개 | `intermediate/*` (30K줄) | opus ×4~6 (10개씩 분할) | high~xhigh | 프로세서 간 의존 순서 고려 |
| 4d. P3 crossing minimization | `p3order/*` (12K줄) | opus | xhigh | 순서 민감 |
| 4e. P4 node placement | `p4nodes/*` (8K줄) | opus | xhigh | BK/NS 수치 민감 |
| 4f. P5 edge routing, self loops, components, compound | `p5edges/*`, `loops/*`, `components/*`, `compound/*` (12K줄) | opus ×3 | xhigh | |
| 5. force/stress, mrtree, radial, rectpacking, spore, disco, topdownpacking, vertiflex | 각 플러그인 | sonnet(소형)/opus(mrtree·rectpacking) | medium~high | 플러그인 단위 병렬 |
| 6. elkt 파서 | `elkt_test_loader.rs` (3.3K줄), elk-live TS 파서 | sonnet | high | 명세 명확 |
| 10. 브라우저 데모(elk-live 대체) | elk-live `client/src`(TS), 새 C/WASM/npm API `convertElkt` | opus | high | 웹 앱 통합(Monaco·sprotty·Worker)과 API 설계 판단 |
| 7. 전수 parity·drift 분석·성능 | 전체 | fable(주)+opus | max | |
| 8. FFI/NAPI/WASM/npm | elk-rs `js/`, `napi/`, `wasm/` | opus | xhigh | 런타임 빌드 리스크 |

### 11.2 진행 기록
- 단계 완료 시 `HISTORY.md`에 범위/수치/이슈와 작업 할당표(추정 vs 실제)를 기록하고 `AGENTS.md`의 "현재 핵심 스냅샷"을 갱신한다.
- parity 수치는 항상 "모델 수 / 비교 수 / 일치 수 / 드리프트 / 스킵"으로 기록한다.
