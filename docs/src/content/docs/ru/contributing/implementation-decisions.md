---
title: "Решения по реализации"
source_hash: "7b6591ba321288bc"
---

## Архитектура компилятора

Компилятор написан на Rust вокруг однопроходного фронтенда анализа: `flick-core`
разбирает исходный текст, раскрывает блоки плагинов, разрешает контракты модулей
и проверяет каждый модуль один раз, передавая таблицы `Typing`, метаданные
`.iface` и пониженный IR всем последующим подсистемам. Генераторы кода, решатель
доказательств и контрактов, генератор объявлений TypeScript, языковой сервер,
браузерная песочница и виртуальная машина никогда не выводят заново типы Flick,
строки эффектов или захваты регионов. Единственный источник истины о типах,
эффектах, регионах и диагностике — проверка Flick; инструментарий TypeScript и
Go проверяет лишь проекции и целевые артефакты, построенные по результатам этого
анализа.

<figure class="arch-figure">
<div class="arch-scroll">
<svg viewBox="0 0 820 524" role="img" aria-label="Конвейер компилятора Flick от исходных файлов и расширения плагинов через единую проверку типов к доказательствам, проекциям TypeScript, LSP, изолированным WebAssembly-бэкендам и виртуальной машине с IR владения">
  <path class="arch-rail arch-violet" d="M 170 68 L 188 68 M 384 68 L 402 68 M 592 68 L 610 68"/>
  <path class="arch-rail-thin arch-violet" d="M 181 63 L 187 68 L 181 73 M 395 63 L 401 68 L 395 73 M 603 63 L 609 68 L 603 73"/>
  <path class="arch-rail arch-violet" d="M 708 118 L 708 128 Q 708 136 700 136 L 44 136 Q 36 136 36 144 L 36 456"/>
  <path class="arch-rail arch-cobalt" d="M 36 179 Q 36 187 44 187 L 72 187 M 430 187 L 448 187"/>
  <path class="arch-rail arch-amber" d="M 36 261 Q 36 269 44 269 L 72 269 M 430 269 L 448 269"/>
  <path class="arch-rail arch-violet" d="M 36 354 Q 36 362 44 362 L 72 362"/>
  <path class="arch-rail arch-coral" d="M 324 362 L 342 362"/>
  <path class="arch-rail arch-green" d="M 520 362 L 538 362"/>
  <path class="arch-rail-thin arch-coral" d="M 335 357 L 341 362 L 335 367"/>
  <path class="arch-rail-thin arch-green" d="M 531 357 L 537 362 L 531 367"/>
  <path class="arch-rail arch-coral" d="M 36 456 Q 36 464 44 464 L 72 464"/>
  <path class="arch-rail arch-green" d="M 358 464 L 376 464"/>
  <path class="arch-rail-thin arch-green" d="M 369 459 L 375 464 L 369 469"/>
  <rect class="arch-box" x="14" y="20" width="156" height="96"/>
  <rect class="arch-bar-violet" x="14" y="20" width="4" height="96"/>
  <text class="arch-title" x="26" y="40">Исходники</text>
  <text class="arch-mono" x="26" y="60">.fl, .test.fl</text>
  <text class="arch-mono" x="26" y="78">.fln, plugin load</text>
  <text class="arch-sub" x="26" y="97">диапазоны UTF-8</text>
  <rect class="arch-box" x="188" y="20" width="196" height="96"/>
  <rect class="arch-bar-amber" x="188" y="20" width="4" height="96"/>
  <text class="arch-title" x="200" y="40">Синтаксис и плагины</text>
  <text class="arch-mono" x="200" y="60">CST + AST · HeadCatalog</text>
  <text class="arch-sub" x="200" y="78">plugins/* · WASM 0.7.0</text>
  <text class="arch-sub" x="200" y="97">@attributes, expand, derive</text>
  <rect class="arch-box" x="402" y="20" width="190" height="96"/>
  <rect class="arch-bar-violet" x="402" y="20" width="4" height="96"/>
  <text class="arch-title" x="414" y="40">Проект и модули</text>
  <text class="arch-mono" x="414" y="60">project::load (DAG)</text>
  <text class="arch-sub" x="414" y="78">ModuleStore и шаблоны</text>
  <text class="arch-sub" x="414" y="97">импорты и компаньоны</text>
  <rect class="arch-box-hub" x="610" y="14" width="196" height="104"/>
  <rect class="arch-bar-violet" x="610" y="14" width="5" height="104"/>
  <text class="arch-title" x="623" y="36">Проверка (types)</text>
  <text class="arch-sub" x="623" y="55">Высшие ранги и строки</text>
  <text class="arch-sub" x="623" y="72">Сервисы и Layer.run</text>
  <text class="arch-sub" x="623" y="89">Классы, GADT, T.prove</text>
  <text class="arch-mono" x="623" y="107">Регионы ^c · Typing</text>
  <rect class="arch-box" x="72" y="152" width="358" height="70"/>
  <rect class="arch-bar-cobalt" x="72" y="152" width="4" height="70"/>
  <text class="arch-title" x="84" y="172">Доказательства и контракты (logic)</text>
  <text class="arch-sub" x="84" y="191">PureTotalV1: proof … where …, law, lawful</text>
  <text class="arch-sub" x="84" y="209">PureTotalV2 + omega: flick prove (require / ensure)</text>
  <rect class="arch-box" x="448" y="152" width="358" height="70"/>
  <rect class="arch-bar-cobalt" x="448" y="152" width="4" height="70"/>
  <text class="arch-title" x="460" y="172">Интерфейсы и TypeScript</text>
  <text class="arch-sub" x="460" y="191">.iface v35: типы, шаблоны, ABI данных и словарей</text>
  <text class="arch-sub" x="460" y="209">codegen/ts: строгий .d.ts, --typescript, фасады</text>
  <rect class="arch-box" x="72" y="234" width="358" height="70"/>
  <rect class="arch-bar-amber" x="72" y="234" width="4" height="70"/>
  <text class="arch-title" x="84" y="254">Языковой сервер (ide, flick/src/lsp)</text>
  <text class="arch-sub" x="84" y="273">Инкрементальный текст, фоновый поток, UTF-16</text>
  <text class="arch-sub" x="84" y="291">Hover, определения, rename, правки, .fln и хуки</text>
  <rect class="arch-box" x="448" y="234" width="358" height="70"/>
  <rect class="arch-bar-amber" x="448" y="234" width="4" height="70"/>
  <text class="arch-title" x="460" y="254">Проекции и браузерное ядро</text>
  <text class="arch-sub" x="460" y="273">js:content-mapper: карты позиций .d.fl.ts</text>
  <text class="arch-sub" x="460" y="291">flick-wasm (/play/): embedded-std, ide и воркеры</text>
  <rect class="arch-box" x="72" y="318" width="252" height="88"/>
  <rect class="arch-bar-violet" x="72" y="318" width="4" height="88"/>
  <text class="arch-title" x="84" y="338">Переносимый IR 0.20 и opt</text>
  <text class="arch-sub" x="84" y="357">ir/lower и пул типов IrType</text>
  <text class="arch-sub" x="84" y="374">opt: inline, fuse, SRA, lazy</text>
  <text class="arch-mono" x="84" y="392">decision, layout, specialize</text>
  <rect class="arch-box-sandbox" x="342" y="318" width="178" height="88"/>
  <text class="arch-title" x="354" y="338">WASM-хост 0.1.0</text>
  <text class="arch-mono" x="354" y="357">только inputs.read</text>
  <text class="arch-sub" x="354" y="374">2x generate сверка</text>
  <text class="arch-sub" x="354" y="392">SHA-256 и [tools]</text>
  <rect class="arch-box" x="538" y="318" width="268" height="88"/>
  <rect class="arch-bar-green" x="538" y="318" width="4" height="88"/>
  <text class="arch-title" x="550" y="338">Компонентные таргеты</text>
  <text class="arch-mono" x="550" y="357">flick/js: ESM/CJS · rt | effect</text>
  <text class="arch-mono" x="550" y="374">flick/go: Go без бокса + flickrt</text>
  <text class="arch-mono" x="550" y="392">[build.backend]: внешние WASM</text>
  <rect class="arch-box" x="72" y="420" width="286" height="88"/>
  <rect class="arch-bar-coral" x="72" y="420" width="4" height="88"/>
  <text class="arch-title" x="84" y="440">IR владения (фаза M)</text>
  <text class="arch-mono" x="84" y="459">opt/perceus -&gt; flick-ir/memory</text>
  <text class="arch-sub" x="84" y="476">dup/drop, FBIP Reuse, ValueRep</text>
  <text class="arch-sub" x="84" y="493">Арены и области C0-C6 (LIFO)</text>
  <rect class="arch-box" x="376" y="420" width="430" height="88"/>
  <rect class="arch-bar-green" x="376" y="420" width="4" height="88"/>
  <text class="arch-title" x="388" y="440">Встроенная ВМ и формальные оракулы</text>
  <text class="arch-mono" x="388" y="459">flick-vm (.fvm): Движок и оракул Эталон</text>
  <text class="arch-sub" x="388" y="476">ядро stdlib · repl · hot swap · flick-vm-wasm</text>
  <text class="arch-sub" x="388" y="493">Сверка семантики: flick-model и Lean 4 (formal/)</text>
  <circle class="arch-station" cx="708" cy="118" r="5"/>
  <circle class="arch-station" cx="36" cy="179" r="4.5"/>
  <circle class="arch-station" cx="36" cy="261" r="4.5"/>
  <circle class="arch-station" cx="36" cy="354" r="4.5"/>
  <circle class="arch-station" cx="36" cy="456" r="4.5"/>
</svg>
</div>
<figcaption><b>Разветвление одного анализа.</b> От проверенного модуля в <code>flick-core/src/types</code> расходятся все выходные тракты: доказательства и контракты, <code>.iface</code> v35 и строгие проекции TypeScript, запросы IDE и браузерные воркеры, переносимый IR <code>0.28.0</code> для изолированных WebAssembly-бэкендов и IR владения Perceus для <code>flick-vm</code>.</figcaption>
</figure>

| Компонент | Где | Ответственность |
| - | - | - |
| Диагностика и диапазоны | `flick-diagnostics/src/` | карты исходников, байтовые диапазоны UTF-8, автоматические правки кода, реестр `codes!` и объяснения `explain/<CODE>.md` |
| Парсер, CST и `.fln` | `flick-syntax/src/syntax/`, `flick-core/src/fmt`, `flick/src/fln_files.rs`, `packages/std/src/Fln*` | рекурсивный спуск с учётом отступов и метод Пратта, строящие CST без потерь и типизированный AST; `fmt` форматирует CST с проверкой совпадения AST; кодек нотации `.fln` (`fln`/`fln-literals`) для CLI/LSP и чистые модули `Fln` в `std` |
| Система плагинов | `flick-plugin/`, `flick-core/src/plugin`, `plugins/*`, `flick/src/plugins/` | встроенные Rust-плагины (`cli`, `derive`, `refined`, `sql`, `test`, `ui`) и изолированные WebAssembly-компоненты `flick:plugin@0.7.0`: `metadata` (`heads`, `watch`, `derives`, `@attributes`, `projections`, `own_codes`), `load`, `collect`/`publish`, `expand`, `derive`, проверки `check` / `check-calls` / `check-structure` / `project-facts`, `transform` над IR, `emit` после сборки, хуки IDE/форматтера и команды `flick:command@0.1.0` (см. [Плагины](../../reference/plugins/)) |
| Загрузчик проекта и модули | `flick-core/src/project`, `flick-core/src/resolve`, `flick/src/package_cache.rs` | рабочие области, `flick.lock`, предварительная проверка таргета, параллельная поуровневая проверка DAG модулей на нативных хостах, кеши `PackageCache` и `ModuleStore`, инстанциация параметризованных и высокоуровневых модулей, видимость компаньонов (`Foo.test.fl`) и предупреждения о неиспользуемом коде |
| Проверка типов, эффектов и регионов | `flick-core/src/types` | кинды и явная/выводимая вариантность; двунаправленный вывод с высшими рангами; открытые строки записей и эффектов; сервисы и время жизни провайдеров `Layer.run` (`FLICK-G003`); классы, функциональные зависимости, `deriving` и GADT; проверка уточнений `T.prove`; множества захватов и лексические регионы |
| Доказательства и контракты | `flick-core/src/logic` | завершимое ядро `PureTotalV1` для объявлений `proof … where …`, `law` и `lawful` (стираются до кодогенерации); `PureTotalV2`, решатель линейной целочисленной арифметики `omega` и проверка сертификатов `ContractCert` для контрактов `where require … ensure …` в `flick prove` (см. [Доказательства](../../reference/proofs/)) |
| Переносимый IR (`0.28.0`) | `flick-ir/`, `flick-core/src/ir` | пониженный модуль с явными стадиями применения, словарями, `Lift`, дедуплицированным пулом `IrType`, IR владения `memory` (`dup`, `drop`, `DropReuse`, `Reuse`), кодеками CBOR/JSON и валидатором `flick_ir::validate` |
| Поддержка бэкендов и оптимизатор | `flick-backend-support/src/{consteval,opt,decision,layout,specialize,kernel}` | свёртка констант по точной семантике JS; переносимые проходы `release` (специализация, встраивание, слияние потоков и списков, скалярная замена, вычисление замкнутых выражений, перезаписи ленивых ячеек O1–O4, воркеры, прямые вызовы словарей); деревья решений сопоставления с образцом; упаковка ниш и полей в `LayoutEngine`; реестр примитивов `flick.kernel@0.1.0` (см. [Профиль выпуска](../../reference/codegen/#профиль-выпуска)) |
| Понижение владения Perceus | `flick-core/src/opt/perceus` | обратный анализ живости над пониженным IR, расстановка `dup`/`drop` с учётом раскладки, внутрикадровое переиспользование конструкторов FBIP (`DropReuse`/`Reuse`/`ReuseRecord`) и встроенные проекции распакованных `ValueRep` |
| Хост компонентов и бэкенды | `flick-wasmtime-host/`, `flick-backend/`, `flick/src/{component.rs,backends/}`, `backends/{js,go}` | Wasmtime-хост `flick:backend@0.1.0` (единственный импорт `inputs.read`, двойной прогон `generate`, запуск шагов `[tools]` в изолированном каталоге, кооперативная отмена по `SIGINT`) и автономные WASM-генераторы: `flick/js` (`runtime/` RT по умолчанию, опционально `packages/effect-ts/`), `flick/go` (`runtime-go/flickrt` со структурами записей, значенческими ADT и `Opt*`) и внешние компоненты `[build.backend]` (см. [Бэкенды](../../reference/backends/)) |
| Виртуальная машина и REPL | `vm/flick-vm/`, `vm/c/`, `vm/wasm/`, `flick-core/src/repl`, `flick/src/{vm,repl}/` | самоописываемые образы `.fvm` (`FLKM`); регистровая байткодовая ВМ Движок, при необходимости исполняющий нативный код (по умолчанию для `run`/`test --target vm`), и счётный оракул Эталон, исполняемая спецификация (по умолчанию для `flick repl`), поверх общей `stdlib`; `CapabilitySet` и лимиты топлива, кучи, времени и стека; горячая замена в безопасных точках с двухверсионной миграцией `Ref`; сессия `VmSession` на `wasm32` |
| TypeScript и интерфейсы | `flick-core/src/codegen/ts`, `flick-core/src/iface.rs`, `flick-core/src/build` | версионируемый JSON `.iface` (`IFACE_VERSION = 35`) с шаблонами модулей `template`, ABI данных и словарей и транзитивными отпечатками (см. [Интерфейсы](../../reference/iface/)); строгие `.d.ts`, `--typescript` и `--promise-facade` без подстановки `any` |
| FFI и инспекция внешних пакетов | `flick-ffi/`, `tools/dts-importer`, `backends/js/src/component/ffi.rs`, `backends/go/src/component/ffi/` | `js:ffi import` / `js:ffi check` по `.d.ts` через TypeScript и `go:ffi import` / `go:ffi check` через встроенный инспектор `go/types`; адаптеры `foreign-adapters`, таблицы `value-abi` (`FLICK-F013`/`FLICK-F014`), переопределения `@native` и атрибуты `@ts` / `@go` (см. [FFI](../../reference/ffi/)) |
| Редактор, LSP и песочница | `flick-core/src/{ide,projection.rs}`, `flick/src/lsp`, `backends/js/src/component/mapper.rs`, `flick-wasm/` | инкрементальный `flick lsp --stdio` с фоновым потоком анализа; карты позиций `.d.fl.ts` для TypeScript через `js:content-mapper`; `flick-wasm` и `backend.worker.ts`, запускающие компилятор и штатный компонент `flick/js` прямо в браузере (см. [Редакторы](../../reference/editor/)) |

### Граф крейтов и внутренние слои

Листовые подсистемы, не зависящие от проверки типов, вынесены в отдельные крейты
(`flick-diagnostics`, `flick-syntax`, `flick-pretty`, `flick-ffi`, `flick-ir`,
`flick-plugin`, `flick-wasmtime-host`): это сужает область пересборки и позволяет компилировать
генераторы кода без линковки фронтенда. Внутри `flick-core` тест
`src/layer_tests.rs` при каждом прогоне разбирает все не-тестовые импорты
`crate::` и проверяет соблюдение строгого ациклического графа из семи уровней
(`L0`–`L6`), а также барьер импортов, запрещающий не-TypeScript адаптерам в
`codegen` обращаться к `types`, `iface`, `opt`, `project`, `build`, `syntax` и
`std::fs`.

<figure class="arch-figure">
<div class="arch-scroll">
<svg viewBox="0 0 820 444" role="img" aria-label="Разделение рабочего пространства на крейты, 7 уровней L0–L6 внутри flick-core, автономные крейты бэкендов, крейты виртуальной машины и листовые крейты основания">
  <path class="arch-rail-thin arch-violet" d="M 96 62 L 96 78 M 270 62 L 270 78 M 435 62 L 435 78 M 272 354 L 272 374 M 676 132 L 676 146 M 676 354 L 676 374"/>
  <rect class="arch-box" x="14" y="16" width="164" height="46"/>
  <rect class="arch-bar-violet" x="14" y="16" width="4" height="46"/>
  <text class="arch-mono" x="26" y="36">flick</text>
  <text class="arch-sub" x="26" y="53">CLI, LSP, Wasmtime</text>
  <rect class="arch-box" x="188" y="16" width="164" height="46"/>
  <rect class="arch-bar-amber" x="188" y="16" width="4" height="46"/>
  <text class="arch-mono" x="200" y="36">flick-wasm</text>
  <text class="arch-sub" x="200" y="53">embedded-std, ide</text>
  <rect class="arch-box" x="362" y="16" width="168" height="46"/>
  <rect class="arch-bar-cobalt" x="362" y="16" width="4" height="46"/>
  <text class="arch-mono" x="374" y="36">flick-model</text>
  <text class="arch-sub" x="374" y="53">Оракул ядра и RT</text>
  <rect class="arch-box-hub" x="14" y="78" width="516" height="276"/>
  <text class="arch-title" x="28" y="98">flick-core · 7 уровней DAG (src/layer_tests.rs)</text>
  <rect class="arch-box-panel" x="28" y="108" width="488" height="30"/>
  <rect class="arch-sign" x="28" y="108" width="34" height="30"/>
  <text class="arch-badge" x="37" y="127">L6</text>
  <text class="arch-mono" x="72" y="127">ide</text>
  <text class="arch-sub" x="112" y="127">hover, автодополнение, rename, правки, подсветка</text>
  <rect class="arch-box-panel" x="28" y="142" width="488" height="30"/>
  <rect class="arch-sign" x="28" y="142" width="34" height="30"/>
  <text class="arch-badge" x="37" y="161">L5</text>
  <text class="arch-mono" x="72" y="161">build · projection · repl</text>
  <text class="arch-sub" x="258" y="161">артефакты, карты TS, REPL</text>
  <rect class="arch-box-panel" x="28" y="176" width="488" height="30"/>
  <rect class="arch-sign" x="28" y="176" width="34" height="30"/>
  <text class="arch-badge" x="37" y="195">L4</text>
  <text class="arch-mono" x="72" y="195">project</text>
  <text class="arch-sub" x="136" y="195">граф load, ModuleStore, пакеты, flick.lock</text>
  <rect class="arch-box-panel" x="28" y="210" width="488" height="30"/>
  <rect class="arch-sign" x="28" y="210" width="34" height="30"/>
  <text class="arch-badge" x="37" y="229">L3</text>
  <text class="arch-mono" x="72" y="229">ir · opt · codegen · effects</text>
  <text class="arch-sub" x="272" y="229">понижение, perceus, ts</text>
  <rect class="arch-box-panel" x="28" y="244" width="488" height="30"/>
  <rect class="arch-sign" x="28" y="244" width="34" height="30"/>
  <text class="arch-badge" x="37" y="263">L2</text>
  <text class="arch-layer-mods" x="72" y="263">types, resolve, fmt, iface, plugin, doc, numeric, api_diff, logic</text>
  <rect class="arch-box-panel" x="28" y="278" width="488" height="30"/>
  <rect class="arch-sign" x="28" y="278" width="34" height="30"/>
  <text class="arch-badge" x="37" y="297">L1</text>
  <text class="arch-mono" x="72" y="297">syntax · consteval · ffi · builtin_source</text>
  <rect class="arch-box-panel" x="28" y="312" width="488" height="30"/>
  <rect class="arch-sign" x="28" y="312" width="34" height="30"/>
  <text class="arch-badge" x="37" y="331">L0</text>
  <text class="arch-layer-mods" x="72" y="331">source, diagnostics, clock, implicit_packages, manifest, markdown</text>
  <rect class="arch-box" x="546" y="16" width="260" height="116"/>
  <rect class="arch-bar-green" x="546" y="16" width="4" height="116"/>
  <text class="arch-title" x="558" y="36">Автономные генераторы</text>
  <text class="arch-mono" x="558" y="56">backends/{js, go}</text>
  <text class="arch-sub" x="558" y="75">WASM-гости без flick-core</text>
  <text class="arch-sub" x="558" y="93">Линкуют flick-backend (0.1.0),</text>
  <text class="arch-sub" x="558" y="111">backend-support и flick-ir</text>
  <rect class="arch-box" x="546" y="146" width="260" height="112"/>
  <rect class="arch-bar-cobalt" x="546" y="146" width="4" height="112"/>
  <text class="arch-title" x="558" y="166">Крейты виртуальной машины</text>
  <text class="arch-mono" x="558" y="186">flick-vm · flick-vm-wasm</text>
  <text class="arch-sub" x="558" y="205">Движок и оракул Эталон</text>
  <text class="arch-sub" x="558" y="222">Общая stdlib и CapabilitySet</text>
  <text class="arch-sub" x="558" y="239">пошаговый step() на wasm32</text>
  <rect class="arch-box-sandbox" x="546" y="272" width="260" height="82"/>
  <text class="arch-title" x="558" y="292">Нарезка флагами Cargo</text>
  <text class="arch-sub" x="558" y="311">ide · native-project · native-js</text>
  <text class="arch-sub" x="558" y="328">contracts · embedded-std · commands</text>
  <text class="arch-muted" x="558" y="344">Проверка: just feature-check</text>
  <rect class="arch-box" x="14" y="374" width="126" height="54"/>
  <text class="arch-mono" x="24" y="395">diagnostics</text>
  <text class="arch-muted" x="24" y="413">spans, codes!</text>
  <rect class="arch-box" x="150" y="374" width="124" height="54"/>
  <text class="arch-mono" x="160" y="395">flick-syntax</text>
  <text class="arch-muted" x="160" y="413">CST и AST</text>
  <rect class="arch-box" x="284" y="374" width="124" height="54"/>
  <text class="arch-mono" x="294" y="395">flick-pretty</text>
  <text class="arch-muted" x="294" y="413">Wadler layout</text>
  <rect class="arch-box" x="418" y="374" width="120" height="54"/>
  <text class="arch-mono" x="428" y="395">flick-ffi</text>
  <text class="arch-muted" x="428" y="413">.d.ts и review</text>
  <rect class="arch-box" x="548" y="374" width="122" height="54"/>
  <text class="arch-mono" x="558" y="395">flick-ir</text>
  <text class="arch-muted" x="558" y="413">IR 0.20 + mem</text>
  <rect class="arch-box" x="680" y="374" width="126" height="54"/>
  <text class="arch-mono" x="690" y="395">flick-plugin</text>
  <text class="arch-muted" x="690" y="413">SDK + WIT 0.6</text>
</svg>
</div>
<figcaption><b>Границы крейтов рабочего пространства.</b> Модули внутри <code>flick-core</code> импортируют только свой или более низкий уровень (<code>L6 -&gt; L0</code>). Генераторы в <code>backends/*</code> собираются в WebAssembly-компоненты поверх <code>flick-ir</code> и <code>flick-backend-support</code> без зависимости от <code>flick-core</code>.</figcaption>
</figure>

Флаги возможностей Cargo нарезают `flick-core` под конкретный хост (`ide`,
`native-project`, `native-js`, `contracts`, `embedded-std`, `commands`):
например, `flick-wasm` собирается с `--no-default-features --features embedded-std,ide`,
удерживая компилятор интерактивной песочницы в пределах байтового бюджета и
исключая работу с диском, запуск Go/Node, подключаемые CLI-команды и движок
`flick prove`. Скрипт `flick-core/build.rs` отслеживает исходники неявных
пакетов стандартной библиотеки только при включённом `embedded-std`, поэтому
правка `packages/std` не вызывает перекомпиляцию нативного `flick-core`.

Закреплённые версии внешних инструментов принадлежат тем подсистемам, которые с
ними работают. В `flick/src/toolchain.rs` хранятся только версия компилятора,
версия ABI среды выполнения (`"0.2.0"`) и отпечаток бинарного файла компилятора.
Минимальная версия Node.js (`24.18.0`) и закреплённый `pnpm` (`12.16.1`),
проверяемые командой `flick js:doctor`, заданы внутри `backends/js`, а точная
версия Effect — в `packages/effect-ts/package.json` (`FLICK-P015`; сборки в
режиме `rt` адаптер не проверяют).

### Модули высшего порядка, ядро примитивов и целевые представления

Модульные абстракции и структуры данных стандартной библиотеки раскрываются и
компилируются один раз во фронтенде, а не дублируются в каждом бэкенде.

<figure class="arch-figure">
<div class="arch-scroll">
<svg viewBox="0 0 820 356" role="img" aria-label="Статические модули высшего порядка, граница из 70 примитивов flick.kernel@0.1.0 и представления значений в таргетах flick/js, flick/go и flick/vm">
  <path class="arch-rail arch-violet" d="M 264 68 L 284 68 M 536 68 L 556 68"/>
  <path class="arch-rail-thin arch-violet" d="M 277 63 L 283 68 L 277 73 M 549 63 L 555 68 L 549 73"/>
  <path class="arch-rail arch-cobalt" d="M 410 120 L 410 138 M 139 138 L 681 138 M 139 138 L 139 156 M 410 138 L 410 156 M 681 138 L 681 156"/>
  <path class="arch-rail-thin arch-cobalt" d="M 134 149 L 139 155 L 144 149 M 405 149 L 410 155 L 415 149 M 676 149 L 681 155 L 686 149"/>
  <rect class="arch-box" x="14" y="18" width="250" height="102"/>
  <rect class="arch-bar-violet" x="14" y="18" width="4" height="102"/>
  <text class="arch-title" x="26" y="38">Статические модули (.iface v35)</text>
  <text class="arch-sub" x="26" y="57">Контракты type module и функторы</text>
  <text class="arch-sub" x="26" y="74">Генеративные и упакованные типы</text>
  <text class="arch-mono" x="26" y="92">ModuleTemplate внутри .iface</text>
  <text class="arch-muted" x="26" y="109">Formal/HigherModules.lean</text>
  <rect class="arch-box-hub" x="284" y="18" width="252" height="102"/>
  <rect class="arch-bar-cobalt" x="284" y="18" width="5" height="102"/>
  <text class="arch-title" x="297" y="38">Ядро примитивов (0.1.0)</text>
  <text class="arch-mono" x="297" y="57">70 примитивов kernel (обязат.)</text>
  <text class="arch-sub" x="297" y="74">2 428 определений stdlib на Flick</text>
  <text class="arch-sub" x="297" y="92">366 host · 135 adapter-привязок</text>
  <text class="arch-muted" x="297" y="109">Рукопожатие ABI: FLICK-P013</text>
  <rect class="arch-box" x="556" y="18" width="250" height="102"/>
  <rect class="arch-bar-amber" x="556" y="18" width="4" height="102"/>
  <text class="arch-title" x="568" y="38">Foreign ABI и LayoutEngine</text>
  <text class="arch-sub" x="568" y="57">Типы @native и @native when …</text>
  <text class="arch-sub" x="568" y="74">@ts / @go и таблицы value-abi</text>
  <text class="arch-mono" x="568" y="92">Ниши, упаковка полей, разрез SCC</text>
  <text class="arch-muted" x="568" y="109">FLICK-F013 / FLICK-F014</text>
  <rect class="arch-box" x="14" y="156" width="250" height="122"/>
  <rect class="arch-bar-violet" x="14" y="156" width="4" height="122"/>
  <text class="arch-title" x="26" y="176">Таргет flick/js</text>
  <text class="arch-sub" x="26" y="195">Многостадийные функции ESM/CJS</text>
  <text class="arch-sub" x="26" y="212">rt (штатно): файберы, области, атомы</text>
  <text class="arch-sub" x="26" y="229">effect: адаптер Effect 4.1.2</text>
  <text class="arch-mono" x="26" y="248">6 КБ pure-rt · 80 КБ counter-rt</text>
  <text class="arch-muted" x="26" y="266">Ноль импортов Effect в режиме rt</text>
  <rect class="arch-box" x="284" y="156" width="252" height="122"/>
  <rect class="arch-bar-green" x="284" y="156" width="4" height="122"/>
  <text class="arch-title" x="296" y="176">Таргет flick/go</text>
  <text class="arch-sub" x="296" y="195">Закрытые записи -&gt; структуры R_…</text>
  <text class="arch-sub" x="296" y="212">&lt;=64 Б ADT -&gt; A_… · 0 Б struct{}</text>
  <text class="arch-sub" x="296" y="229">Нишевые OptBool, OptRef, Opt[T]</text>
  <text class="arch-mono" x="296" y="248">Мономорфизация + упакованный откат</text>
  <text class="arch-muted" x="296" y="266">Прямой go:ffi поверх flickrt</text>
  <rect class="arch-box" x="556" y="156" width="250" height="122"/>
  <rect class="arch-bar-coral" x="556" y="156" width="4" height="122"/>
  <text class="arch-title" x="568" y="176">Таргет flick/vm</text>
  <text class="arch-sub" x="568" y="195">Perceus dup/drop (без трасс. GC)</text>
  <text class="arch-sub" x="568" y="212">Встроенные скаляры и ValueRep</text>
  <text class="arch-sub" x="568" y="229">Переиспользование DropReuse / Reuse</text>
  <text class="arch-mono" x="568" y="248">Движок и оракул Эталон</text>
  <text class="arch-muted" x="568" y="266">Области LIFO C0-C6 и Arena</text>
  <rect class="arch-box" x="14" y="292" width="792" height="50"/>
  <rect class="arch-bar-cobalt" x="14" y="292" width="4" height="50"/>
  <text class="arch-title" x="28" y="312">Единая стандартная библиотека на самом Flick</text>
  <text class="arch-sub" x="28" y="331">HAMT HashMap/HashSet, EqHash, таблицы Unicode String.CaseData, числовые кодеки и парсер Fln едины для JS, Go и ВМ</text>
  <circle class="arch-station" cx="410" cy="120" r="4.5"/>
</svg>
</div>
<figcaption><b>Одна стандартная библиотека и специализированная раскладка на таргетах.</b> Параметризованные модули раскрываются статически, а 81% привязок <code>foreign</code> в <code>packages/*/src</code> выражены на чистом Flick поверх 70 примитивов <code>flick.kernel@0.1.0</code> до отображения значений в нативные структуры каждого таргета.</figcaption>
</figure>

- **Параметризованные модули и модули высшего порядка:** контракты модулей
  (`type module`), параметризованные модули, генеративные результирующие типы и
  упакованные экзистенциальные модули раскрываются статически до кодогенерации
  (см. [Контракты модулей и параметризованные модули](../../reference/modules/#контракты-модулей-и-параметризованные-модули)).
  Схема `.iface` версии `34` сохраняет определения `ModuleTemplate` и лексические
  области `capture.scopes`, поэтому зависимые пакеты инстанциируют
  параметризованные модули автономно по одному `.iface`, не перечитывая исходные
  файлы `.fl`.
- **Ядро примитивов (`flick.kernel@0.1.0`):** каждая пара `(specifier, export)`,
  на которую ссылаются объявления `foreign` в `packages/*/src`, классифицирована
  в `flick-backend-support/src/kernel/manifest.txt` и проверяется тестом `cargo test`
  (см. [Ядро примитивов](../../reference/kernel/)). Из 2 999 пар лишь **70**
  относятся к классу `kernel` и обязательны для каждого бэкенда (`366` —
  возможности `host`, `135` — библиотечные привязки `adapter`), тогда как
  **2 428** имеют класс `flick` и реализованы или выразимы на самом Flick —
  включая персистентные HAMT-коллекции `HashMap`/`HashSet`, `EqHash`, таблицы
  Unicode `String.CaseData` и лексер/парсер `Fln`.
- **Метаданные внешних типов и распакованная раскладка Go:** дескрипторы
  бэкендов объявляют `foreign-adapters`, атрибуты формы типа (`@ts`, `@go`) и
  таблицы `value-abi` (`FLICK-F013`, `FLICK-F014`). Типы с `@native` или
  `@native when …` на подходящем таргете отображаются в нативные типы хоста, а на
  остальных остаются обычными конструкторами Flick. В `flick/go` движок
  `LayoutEngine` и мономорфизация порождают для закрытых записей типизированные
  структуры `R_…` по значению, для закрытых ADT размером до 64 байт — структуры
  `A_…` по значению, для конструкторов без полей — нулевые `struct{}`, а для
  опций — `OptBool`, `OptRef[T]` и `Opt[T]` без аллокаций в куче, откатываясь к
  упакованному представлению только на динамических и экзистенциальных границах
  (см. [Go-target](../../reference/codegen/#go-target)).

### Песочница компонентов и многоуровневое кеширование

И расширения компилятора (`flick:plugin@0.7.0`), и целевые генераторы кода
(`flick:backend@0.1.0`) исполняются в Wasmtime (`flick/src/component.rs`) через
узкие миры WebAssembly Component Model. Гостевые модули не получают прямого
WASI-доступа к файловой системе, сети, часам, генератору случайных чисел и
дочерним процессам, а сигналы `SIGINT` / `SIGTERM` кооперативно останавливают
вызовы компонентов и внешние утилиты до публикации артефактов.

Если у импортированной функции меняется строка ошибок, инструкции и соглашение
о вызове могут остаться прежними. Тогда кеш модулей перепроверяет вызывающий
код по новому интерфейсу. Поля, от которых зависит повторная проверка,
и тестовый пример приведены в [карте зависимостей чекера](https://github.com/bondiano/flick-lang/blob/main/docs/architecture/checker-dependencies.md).

В нативном компиляторе у локального тела, замкнутой группы кода и действия бэкенда разные типы Rust. В сериализованном адресе указаны алгоритм, домен и версия схемы. [Домены идентификаторов и контрольные векторы](https://github.com/bondiano/flick-lang/blob/main/docs/architecture/semantic-code-identities.md)

<figure class="arch-figure">
<div class="arch-scroll">
<svg viewBox="0 0 820 342" role="img" aria-label="Пользовательские и проектные кеши, валидация BuildRequest, изолированный WASM-бэкенд с двойной проверкой детерминизма, запуск разрешённых утилит и паритет с браузерным воркером">
  <path class="arch-rail arch-amber" d="M 200 110 L 218 110"/>
  <path class="arch-rail arch-violet" d="M 400 110 L 418 110"/>
  <path class="arch-rail arch-coral" d="M 614 110 L 632 110"/>
  <path class="arch-rail-thin arch-amber" d="M 211 105 L 217 110 L 211 115"/>
  <path class="arch-rail-thin arch-violet" d="M 411 105 L 417 110 L 411 115"/>
  <path class="arch-rail-thin arch-coral" d="M 625 105 L 631 110 L 625 115"/>
  <path class="arch-rail-dash arch-amber" d="M 107 202 L 107 234 L 719 234 L 719 202"/>
  <path class="arch-rail-thin arch-amber" d="M 714 210 L 719 203 L 724 210"/>
  <rect class="arch-box" x="14" y="20" width="186" height="182"/>
  <rect class="arch-bar-amber" x="14" y="20" width="4" height="182"/>
  <text class="arch-title" x="26" y="40">1. Уровни кеширования</text>
  <text class="arch-mono" x="26" y="61">~/.cache/flick/ (юзер)</text>
  <text class="arch-sub" x="26" y="78">packages/ и modules/ (1024)</text>
  <text class="arch-sub" x="26" y="95">wasmtime/ и descriptors/</text>
  <text class="arch-mono" x="26" y="121">.flick/cache/ (проект)</text>
  <text class="arch-sub" x="26" y="138">128-бит FNV-ключ входов</text>
  <text class="arch-sub" x="26" y="155">Возврат готовой сборки</text>
  <text class="arch-muted" x="26" y="182">причины в --timings</text>
  <rect class="arch-box" x="218" y="20" width="182" height="182"/>
  <rect class="arch-bar-violet" x="218" y="20" width="4" height="182"/>
  <text class="arch-title" x="230" y="40">2. BuildRequest</text>
  <text class="arch-mono" x="230" y="61">CBOR Program 0.28.0</text>
  <text class="arch-sub" x="230" y="78">Пул IrType и роли lang</text>
  <text class="arch-sub" x="230" y="95">ABI flick.kernel 0.1.0</text>
  <text class="arch-mono" x="230" y="121">Манифест входов</text>
  <text class="arch-sub" x="230" y="138">Блобы по SHA-256</text>
  <text class="arch-sub" x="230" y="155">Хост проверяет</text>
  <text class="arch-muted" x="230" y="182">flick_ir::validate</text>
  <rect class="arch-box-sandbox" x="418" y="20" width="196" height="182"/>
  <text class="arch-title" x="430" y="40">3. WASM-гость</text>
  <text class="arch-mono" x="430" y="61">flick:backend@0.1.0</text>
  <text class="arch-sub" x="430" y="78">SHA-256 по flick.lock</text>
  <text class="arch-sub" x="430" y="95">Импорт: inputs.read</text>
  <text class="arch-sub" x="430" y="112">Без диска, сети и часов</text>
  <text class="arch-mono" x="430" y="138">Барьер детерминизма</text>
  <text class="arch-sub" x="430" y="155">describe -&gt; check-target</text>
  <text class="arch-muted" x="430" y="182">2x generate (FLICK-P013)</text>
  <rect class="arch-box" x="632" y="20" width="174" height="182"/>
  <rect class="arch-bar-green" x="632" y="20" width="4" height="182"/>
  <text class="arch-title" x="644" y="40">4. Утилиты и запись</text>
  <text class="arch-mono" x="644" y="61">Граф шагов [tools]</text>
  <text class="arch-sub" x="644" y="78">Чистое окружение и хеш</text>
  <text class="arch-sub" x="644" y="95">Изолированный каталог</text>
  <text class="arch-mono" x="644" y="121">Атомарная публикация</text>
  <text class="arch-sub" x="644" y="138">Staging -&gt; out-dir</text>
  <text class="arch-sub" x="644" y="155">.flick/artifacts.json</text>
  <text class="arch-muted" x="644" y="182">.flick/run/&lt;pid&gt;-&lt;n&gt;/</text>
  <circle class="arch-station" cx="107" cy="202" r="4"/>
  <circle class="arch-station" cx="719" cy="202" r="4"/>
  <text class="arch-sub" x="128" y="252">Попадание в .flick/cache/: пропускает сериализацию IR, вызов Wasmtime и внешние утилиты</text>
  <rect class="arch-box" x="14" y="268" width="792" height="58"/>
  <rect class="arch-bar-cobalt" x="14" y="268" width="4" height="58"/>
  <text class="arch-title" x="28" y="289">Паритет браузера и CLI (/play/)</text>
  <text class="arch-sub" x="28" y="309">flick-wasm prepare_emit -&gt; backend.worker.ts исполняет тот же backends/js component.wasm -&gt; finish_emit</text>
</svg>
</div>
<figcaption><b>Чистая компонентная кодогенерация и постоянные кеши.</b> В пользовательском кеше хранятся проверенные пакеты зависимостей (<code>PackageCache</code>), до 1 024 недавних модулей проекта (<code>ModuleStore</code>) и скомпилированные компоненты Wasmtime, а <code>.flick/cache/</code> мгновенно отдаёт готовые сборки. При промахе гостевой бэкенд вызывается дважды в чистых экземплярах для побайтовой проверки детерминизма перед записью в кеш.</figcaption>
</figure>

- **Песочница плагинов (`flick:plugin@0.7.0`):** внешние WASM-плагины
  (`flick/src/plugins/wasm.rs`) по умолчанию ограничены 64 МиБ памяти и
  детерминированным запасом топлива, если секция `[plugins.<name>]` в
  `flick.toml` явно не расширяет права (`read`, `env`, `fuel`, `memory`). В
  `metadata` плагин объявляет блочные конструкции `heads`, генераторы `derives`,
  отслеживаемые значения, сервисы и теги модулей (`watch`), атрибуты с
  пространством имён (`@myplugin:attr`, `@derive:field`), схемы проекций
  `projections` и собственные коды диагностики `own_codes`. В зависимости от
  объявленных хуков плагин умеет переводить внешние форматы в `load`
  (`load = ["ext"]`), обмениваться межмодульными сводками в `collect`/`publish`
  (до восьми вложенных раундов раскрытия, `FLICK-P036`), возвращать проверяемые
  арены базового синтаксиса в `expand` и `derive`, добавлять диагностику после
  проверки типов в `check`, `check-calls` и `check-structure`, формировать
  контентно-адресуемые проекции `TargetFacts` в `project-facts`, переписывать
  CBOR-представление IR до
  оптимизации в `transform` (`hooks = ["ir"]`), обрабатывать выходные файлы
  сборки в `emit` (`hooks = ["emit"]`), обслуживать запросы редактора
  `complete`/`hover`/`highlight`/`format` и добавлять подкоманды
  `flick:command@0.1.0`.
- **Песочница бэкендов (`flick:backend@0.1.0`):** штатные таргеты (`flick/js`,
  `flick/go`) и внешние сторонние генераторы (`[build.backend]`, внешние реестры) поставляются как
  пакеты `component.wasm`, сверяемые по SHA-256 с `flick.lock`. Единственный
  импорт гостя — чтение входных блобов по дайджесту (`inputs.read`). При
  кодогенерации (`flick-backend/src/driver.rs`) хост проверяет `describe` и
  `check-target`, а затем вызывает `generate` дважды в независимых экземплярах
  Wasmtime: любое расхождение байтов между первым прогоном и повтором отклоняется
  как `Failure::Unstable` (`FLICK-P013`) с отключением кеширования. Шаги нативных
  компиляторов и бандлеров (`go build` и др.) описываются декларативным графом
  `[tools]` и исполняются хостом в изолированном временном каталоге с очищенным
  окружением только при наличии разрешения в `flick.toml`.

### IR владения, виртуальная машина и формальная сверка

Наряду с генерацией кода для сред со сборщиком мусора (`@flick-lang/runtime` и
`flickrt`), компилятор понижает типизированный IR в явный IR владения и памяти
(`flick-ir/src/memory/`), который `flick-vm` и `flick-vm-wasm` исполняют
напрямую без трассирующего сборщика мусора.

<figure class="arch-figure">
<div class="arch-scroll">
<svg viewBox="0 0 820 376" role="img" aria-label="Движок раскладки данных и понижение Perceus в IR памяти и образы .fvm, исполнение в Движке и Эталоне flick-vm поверх общей stdlib, а также механизация в Lean 4 и дифференциальные тесты">
  <path class="arch-rail arch-violet" d="M 266 67 L 284 67"/>
  <path class="arch-rail arch-coral" d="M 536 67 L 554 67"/>
  <path class="arch-rail-thin arch-violet" d="M 277 62 L 283 67 L 277 72"/>
  <path class="arch-rail-thin arch-coral" d="M 547 62 L 553 67 L 547 72"/>
  <path class="arch-rail-thin arch-green" d="M 680 116 L 680 136"/>
  <rect class="arch-box" x="14" y="18" width="252" height="98"/>
  <rect class="arch-bar-violet" x="14" y="18" width="4" height="98"/>
  <text class="arch-title" x="26" y="38">Раскладка и специализация</text>
  <text class="arch-sub" x="26" y="57">LayoutEngine: ниши и упаковка</text>
  <text class="arch-sub" x="26" y="74">Двухфазный разрез рекурсии SCC</text>
  <text class="arch-mono" x="26" y="94">specialize + упакованный откат</text>
  <rect class="arch-box" x="284" y="18" width="252" height="98"/>
  <rect class="arch-bar-coral" x="284" y="18" width="4" height="98"/>
  <text class="arch-title" x="296" y="38">Понижение opt/perceus</text>
  <text class="arch-sub" x="296" y="57">Живость -&gt; точные dup / drop</text>
  <text class="arch-sub" x="296" y="74">FBIP в кадре: DropReuse / Reuse</text>
  <text class="arch-mono" x="296" y="94">Встроенные ValueRep и CellLayout</text>
  <rect class="arch-box" x="554" y="18" width="252" height="98"/>
  <rect class="arch-bar-green" x="554" y="18" width="4" height="98"/>
  <text class="arch-title" x="566" y="38">IR памяти и .fvm (FLKM)</text>
  <text class="arch-sub" x="566" y="57">Арены и области C0-C6 (LIFO)</text>
  <text class="arch-sub" x="566" y="74">Закрытые .iface и дайджесты</text>
  <text class="arch-mono" x="566" y="94">verify_image и verify_bytecode</text>
  <rect class="arch-box" x="14" y="136" width="252" height="116"/>
  <rect class="arch-bar-green" x="14" y="136" width="4" height="116"/>
  <text class="arch-title" x="26" y="156">Регистровая ВМ Движка</text>
  <text class="arch-sub" x="26" y="175">Слияние инструкций и TCO кадра</text>
  <text class="arch-sub" x="26" y="192">Эффекты, файберы, слои, Cli</text>
  <text class="arch-sub" x="26" y="209">Вне подмножества -&gt; FLICK-P012</text>
  <text class="arch-muted" x="26" y="232">Без скрытого отката на Эталон</text>
  <rect class="arch-box" x="284" y="136" width="252" height="116"/>
  <rect class="arch-bar-cobalt" x="284" y="136" width="4" height="116"/>
  <text class="arch-title" x="296" y="156">Общая stdlib и песочница</text>
  <text class="arch-mono" x="296" y="175">flick.kernel@0.1.0 + Host.*</text>
  <text class="arch-sub" x="296" y="192">CapabilitySet (fs, net, ffi, …)</text>
  <text class="arch-sub" x="296" y="209">Лимиты fuel, кучи, времени, стека</text>
  <text class="arch-muted" x="296" y="232">Пошаговый step() в flick-vm-wasm</text>
  <rect class="arch-box" x="554" y="136" width="252" height="116"/>
  <rect class="arch-bar-violet" x="554" y="136" width="4" height="116"/>
  <text class="arch-title" x="566" y="156">Оракул Эталон и hot swap</text>
  <text class="arch-sub" x="566" y="175">Эталон: куча со счётчиками и repl</text>
  <text class="arch-sub" x="566" y="192">Проверка 0 утечек кучи и дескр.</text>
  <text class="arch-sub" x="566" y="209">Проверка поглощения схем типов</text>
  <text class="arch-muted" x="566" y="232">Двухверсионная миграция Ref</text>
  <rect class="arch-box" x="14" y="270" width="386" height="90"/>
  <rect class="arch-bar-cobalt" x="14" y="270" width="4" height="90"/>
  <text class="arch-title" x="26" y="290">Механизация в Lean 4 (formal/, без sorry)</text>
  <text class="arch-sub" x="26" y="309">Доказывает исчисления: типы, регионы и модули λFlick,</text>
  <text class="arch-sub" x="26" y="326">области/файберы/lazy λRT, HotSwap, MemorySoundness</text>
  <text class="arch-muted" x="26" y="346">just lean · lake build --wfail</text>
  <rect class="arch-box" x="418" y="270" width="388" height="90"/>
  <rect class="arch-bar-green" x="418" y="270" width="4" height="90"/>
  <text class="arch-title" x="430" y="290">Исполнимая сверка и фаззинг</text>
  <text class="arch-sub" x="430" y="309">Проверяет код Rust/JS/Go: just model, just kernel,</text>
  <text class="arch-sub" x="430" y="326">just language (JS = Go = ВМ), фаззеры верификаторов</text>
  <text class="arch-muted" x="430" y="346">Ночной мутационный прогон на 1 000 000 входов</text>
</svg>
</div>
<figcaption><b>Детерминированное исполнение по владению и граница верификации.</b> Lean 4 механизирует абстрактные исчисления (типизацию, регионы, модули высшего порядка, области рантайма, сохранение типов при горячей замене и корректность Perceus/FBIP M1–M4), а дифференциальные наборы и фаззеры проверяют рабочие реализации на Rust, JS и Go.</figcaption>
</figure>

- **Perceus, переиспользование FBIP и распакованная раскладка:** `LayoutEngine`
  один раз вычисляет каноническую упаковку полей, нишевые представления
  `Option`/`Result` и точки косвенности в рекурсивных компонентах связности (SCC)
  для бэкендов и ВМ. Проход `flick-core/src/opt/perceus` расставляет точные
  операции подсчёта ссылок `dup`/`drop`, связывает освобождаемые уникальные
  ячейки с аллокациями того же `CellLayout` (`DropReuse` / `Reuse` /
  `ReuseRecord` / `Update`) и передаёт скаляры и малые агрегаты `ValueRep` по
  значению без боксинга.
- **Тиры ВМ, структурная верификация и горячая замена:** `flick-vm` упаковывает
  закрытые `.iface`, IR памяти и метаданные подготовки в самоописываемые образы
  `FLKM` (`.fvm`). Хеши заголовка `compiler_hash` и `memory_ir_hash` служат
  только проверкой совместимости версий, а границей безопасности для недоверенных
  образов выступают структурные верификаторы `verify_image` и `verify_bytecode`.
  Движок, регистровая байткодовая ВМ, при необходимости компилирующая горячие
  циклы и чистые регионы в нативный код, используется по умолчанию в `flick run`
  и `flick test --target vm` (любая операция вне поддерживаемого подмножества
  явно отклоняется с кодом `FLICK-P012` без скрытого отката на Эталон), а Эталон,
  исполняемая спецификация, правила которой один к одному соответствуют Lean,
  служит интерпретатором со счётной кучей (и тиром по умолчанию в
  `flick repl`), проверяющим отсутствие живых ячеек кучи и незакрытых
  дескрипторов хоста по завершении набора тестов. Оба тира делят реализацию
  `stdlib`, управляемую набором прав `CapabilitySet` (`fs`, `net`, `process`,
  `env`, `clock`, `random`, `ffi`, `plugins`) и лимитами ресурсов (`fuel`,
  `heap_bytes`, `wall_time_ms`, `max_stack_depth`) с корректным LIFO-закрытием
  областей. Горячая замена в `VmSession` (`swap_definitions`,
  `swap_with_migration`) проверяет поглощение полиморфных схем типов
  (`check_scheme_subsumes`) и атомарно выполняет двухверсионную миграцию ячеек
  `Ref` (`Old -> New`), откатывая все ячейки при ошибке или исчерпании топлива.
  Полный конвейер уровней, карта доказательств Lean и дифференциальных проверок,
  графики производительности и сравнение с другими средами выполнения приведены
  в главе [Уровни исполнения ВМ](../../handbook/vm-tiers/).
- **Явная граница доказательств:** пакет Lean 4 (`formal/`, сборка
  `lake build --wfail` без единой аксиомы `sorry`) механизирует систему типов,
  уточнений, регионов и модулей высшего порядка
  ([`docs/formal/core.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/core.md)),
  построение словарей классов, конкурентность и перезаписи ленивых ячеек
  `O1`–`O4` в $\lambda_{\text{RT}}$
  ([`docs/formal/runtime.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/runtime.md)),
  горячую замену кода (`Formal/HotSwap.lean`), гарантии уровней ВМ, сессий и
  образов
  ([`docs/formal/sessions.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/sessions.md)),
  а также теоремы M1–M4 о подсчёте ссылок,
  переиспользовании распакованных агрегатов и областях арен LIFO
  ([`docs/formal/memory.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/memory.md)).
  Доказательства в Lean относятся к математическим моделям, а не к исходному коду
  на Rust, JS или Go; соответствие самих реализаций проверяют оракул
  `flick-model`, трёхсторонняя сверка примитивов (`just kernel`), сквозной прогон
  на всех таргетах (`just language`) и фаззеры парсера и байткода.

<div id="решения-которые-спецификация-оставляет-реализации"></div>

## Решения, оставленные на усмотрение реализации

| Вопрос | Решение |
| - | - |
| Парсер | Рукописный рекурсивный спуск и метод Пратта для операторов в `flick-syntax/src/syntax/`; CST без потерь сохраняет пробелы и комментарии для `fmt` и LSP, а файлы `.fln` обрабатываются крейтами `fln`/`fln-literals` (`flick/src/fln_files.rs`) и чистыми модулями `Fln` из `std` |
| Инкрементальность и кеширование | Многоуровневые постоянные кеши вместо тяжёлого фреймворка запросов: пользовательский каталог `$XDG_CACHE_HOME/flick` (`~/.cache/flick` или `%LOCALAPPDATA%\flick`) хранит проверенные встроенные модули (`builtins-*`; релиз привозит их и сам, в `seed/builtins/`), проверенные пакеты зависимостей (`packages/`), до 1 024 недавних модулей проекта (`modules/` и `module-inputs/` через `ModuleStore`, с отчётом причин промаха в `--timings`), скомпилированные компоненты Wasmtime (`wasmtime/`) и скачанные пакеты (`pkg/`), а проектный каталог `.flick/cache/` кеширует готовую сборку целиком по 128-битному помеченному FNV-ключу (см. [Выходные файлы и кеш](../../reference/cli/#выходные-файлы-и-кеш) и [Тайминги](../../reference/cli/#тайминги)). На нативных хостах независимые уровни DAG модулей проверяются параллельно; `flick lsp` использует инкрементальную синхронизацию текста и фоновый воркер с подавлением дребезга |
| Диапазоны исходного кода | Байтовые диапазоны UTF-8 во всех таблицах компилятора и JSON-диагностике (см. [Потоки и коды выхода](../../reference/cli/#потоки-и-коды-выхода)); LSP и браузерная песочница переводят их в кодовые единицы UTF-16 |
| Снимочные и дифференциальные тесты | Снимки `insta` для диагностики, IR и сгенерированного кода в сочетании со сквозной сверкой исполнения между JS (`rt` и `effect`), Go (`flickrt`), `flick-vm` (Движок и Эталон) и `flick-model` (см. [Тестирование](../testing/)) |
| Платформа Node | Node.js `24.18.0` — минимальная поддерживаемая версия для JS-таргета; закреплена в `backends/js` и проверяется командой `flick js:doctor` |
| Браузерная среда | `@flick-lang/runtime`, `@flick-lang/effect-ts`, `flick-wasm` (бюджет `4 963 000` байт сырого WASM после `wasm-opt -Oz`) и `flick-vm-wasm` (бюджет `2 000 000` байт после gzip) загружаются без Node.js. Встроенные модули Node подгружаются лениво при вызове конкретной операции, а в браузере выдают явную ошибку о необходимости Node.js |
| pnpm | Версия закреплена через `packageManager` (`pnpm@12.16.1`) в шаблонах `backends/js` и сверяется в `flick js:doctor`. Команды управления зависимостями отключают автозагрузку Corepack и перезапись поля менеджера до запуска pnpm, поэтому отказ установки с `--frozen-lockfile` не меняет `package.json` и `pnpm-lock.yaml` |
| Effect | Точная версия `4.1.2`, коммит `506eef143bcc1750ce58920aac1e45da7265d103`, закреплённая в `packages/effect-ts/package.json` (см. [Сложный Cause](../../spec/05-errors-and-concurrency/#сложный-cause-что-обещает-строка-ошибок), [Архитектура компилятора](#архитектура-компилятора) и [Версия Effect](../../reference/runtime/#версия-effect)) |
| Покрытие Effect API | Каждый экспорт `effect`, `effect/cli`, `effect/http` и `effect/http-api` классифицирован в `flick-effect-surface`; тест-линтер в `cargo test` падает при появлении неклассифицированного, устаревшего или сменившего сигнатуру экспорта (см. [Покрытие Effect](../../reference/runtime/#покрытие-effect)) |
| Бэкенды и таргеты | Контрактом служат правила выполнения Flick. `flick/js` по умолчанию использует собственную среду `rt` (`[target.js] runtime = "effect"` или `--runtime effect` включает адаптер Effect); `flick/go` генерирует код поверх `runtime-go/flickrt` с распакованными структурами закрытых записей, значенческими ADT и нишевыми опциями (`OptBool`, `OptRef`, `Opt[T]`); внешние таргеты подключаются через `[build.backend]`; `flick/vm` (`--target vm`) собирает образы `.fvm` для `flick-vm` без внешних компиляторов (см. [Бэкенды](../../reference/backends/) и [Переносимый IR](../../reference/codegen/#переносимый-ir)) |
| Числа фиксированной и произвольной ширины | Переносимый IR сохраняет точные значения литералов (`Int`, `Float`, `BigInt`, а также `Int8`…`Int64`, `UInt8`…`UInt64`, `Float32`) и исполняет арифметику и преобразования по единой спецификации `flick.kernel@0.1.0` в JS, Go и ВМ (см. [Ядро примитивов](../../reference/kernel/)) |
| Платформа Node для Effect | Серверный HTTP и `Terminal`/`FileSystem`/`Path` в режиме Effect приходят из `@effect/platform-node`, закреплённого на `4.1.2` вместе с Effect в `@flick-lang/effect-ts`; штатная среда `rt`, Go и ВМ используют собственные реализации сервисов хоста |
| Драйвер PostgreSQL | `pg` (`node-postgres`) на JS (необязательная peer-зависимость `@flick-lang/effect-ts`, привязанная в `Database.pg`) и нативный стек `database/sql` с протоколом PostgreSQL на Go для одних и тех же проверенных блоков `sql { … }` |
| React | React 19 и `react-dom/client` — необязательные peer-зависимости `@flick-lang/runtime` и `@flick-lang/effect-ts`: общие узлы VDOM, формы, маршрутизатор и DOM-мост живут в `@flick-lang/runtime`, а адаптер Effect добавляет собственную политику монтирования файберов |
| Состояние UI | Штатная среда Flick использует собственный реактивный реестр атомов в `runtime/src/rt/atoms/`, а адаптер Effect — `effect/reactivity` в `packages/effect-ts/src/atoms.ts`. Каждый смонтированный корень или SSR-запрос владеет изолированным реестром, чтобы гидратация и параллельные запросы не делили состояние (см. [Пользовательские интерфейсы](../../reference/ui/)) |
| Обработчики UI | Обработчики событий запускают задачи со строкой `{Atom.Write}` и типом ошибки `Void`, избавляя `Ui`, `Action` и `View` от сквозных параметров сервисов и ошибок; нужные сервисы и обработка ошибок описываются внутри самой задачи action, а необработанные дефекты поступают в супервизор корня |
| Трейсинг UI и бюджеты бандлов | Каждый запуск action оборачивается в именованный span, а каждая запись `Atom.Write` логируется на уровне debug с причиной и позицией `Module:line`, подставляемой компилятором. Механизм включён постоянно (~4,4 КБ gzip) и укладывается в проверяемые gzip-бюджеты в `tools/bundle-size/programs.mjs` (Effect: `pure` — 13 КБ, `counter` — 118 КБ, `atoms` — 117 КБ, `playground` — 150 КБ, `rpc` — 56 КБ, `email` — 48 КБ, `fullstack` — 56 КБ; `rt` без Effect: `pure-rt` — 6 КБ, `rpc-rt` — 8 КБ, `email-rt` — 12 КБ, `counter-rt` — 80 КБ, `atoms-rt` — 80 КБ, `playground-rt` — 150 КБ; чанк `codemirror` сайта — 109 КБ) |
| Точки входа | Приложение перечисляет исполняемые входы в `entries` (`entry` — сокращение для `main`); каждый получает раннер `flick-<name>.js` (либо отдельный бинарный файл Go / вход `.fvm`) рядом с общими модулями. Реэкспорт `main` допустим и ведёт в модуль определения, тогда как реэкспорт `tests` не дублирует тестовый модуль. Браузерные страницы бандлеры (`@flick-lang/astro`, Vite) импортируют напрямую без CLI-раннера |
| Разработка страниц | `flick dev` перезапускает серверные входы при правке исходников и ведёт HMR через Vite для браузерных входов: `hotDispose` в `Runner.Browser` снимает значения помеченных top-level атомов и черновиков форм перед прерыванием файберов и размонтированием корней, а `hotCarry` переносит сохранённые значения в одноимённые метки нового модуля и перезапускает task-атомы; для образов `.fvm` `flick-vm` также поддерживает горячую замену `swap_definitions` с типизированной миграцией ячеек `Ref` |
| Сборка документации | Интерактивная песочница и виджеты курсов написаны на Flick, собираются в ESM-воркеры и проверяются скриптом `docs/scripts/chunks.mjs` на ленивую загрузку и gzip-лимиты чанков. Отдельная страница 404 в Starlight содержит ссылки возврата для русской и английской версий и не попадает в навигацию и поиск |
| Блокировки поколений запуска | `flick run` атомарно резервирует каталог `.flick/run/<pid>-<n>/` до появления блокировки дочернего процесса; в Unix живость владельца и потомка проверяется без отправки сигнала, а повреждённые или недоступные блокировки консервативно сохраняются |
| Инспекция внешних типов | `js:ffi` разбирает `.d.ts` с помощью TypeScript во вспомогательном пакете `@flick-lang/dts-importer` (JSON через stdio), а `go:ffi` извлекает экспорты и раскладку структур Go встроенным инспектором на `go/types` внутри `backends/go` (см. [FFI](../../reference/ffi/)) |
| Пакеты npm и устройство stdlib | Опубликованные npm-пакеты живут в области `@flick-lang/*`: `runtime`, `effect-ts`, `dts-importer`, `astro` и `content-mapper`. Стандартная библиотека разделена на встроенный `packages/core` (`Prelude`, `Eff`, `Schema`, `Failure`, а также `Fiber`, `Scope`, `Layer`, `Exit`, в которые раскрываются `scope`, `defer`, `errdefer` и `provide`, …) и девять неявных исходных пакетов в порядке зависимостей (`std`, `stream`, `process`, `ui`, `http`, `rpc`, `observability`, `cli`, `js`), загружаемых по тегу `std-v<версия>` и закрепляемых в `flick.lock` (внутрь бинарного файла компилятора они вшиваются только с флагом `embedded-std`) |
| Сгенерированные имена | Простые заголовки экземпляров из имён через пробел получают имя `$i_<Класс>_<Тип>` (`$i_Show_Float`), а составные (`Show (List a)`) — 8-символьный hex-суффикс FNV. Теги конструкторов сохраняют 48-битный хеш идентичности (`Circle#d930eed2c811`) и в debug, и в release между пакетами (цена в gzip — около 138 Б в песочнице и не более 24 Б в остальных отслеживаемых программах), чтобы `derive`, `show`, `equals` и кодеки не расходились между профилями |
| Проверки релиза | Выпуск по тегу запускает полную общую матрицу CI; сборка нативных архивов, WASM-компонентов и публикация пакетов ждут её успешного завершения |

<div id="решения-по-пробелам-спецификации"></div>

## Детали, не заданные спецификацией

Спецификация фиксирует семантику ядра, оставляя ряд деталей поверхностного
синтаксиса и библиотечных соглашений за реализацией. Принятые решения сведены в
таблицу ниже и подробно описаны в справочнике.

| Вопрос | Решение |
| - | - |
| Комментарии | Строчные `//`, вложенные блочные `/* … */` и документирующие `///` для `flick doc` и подсказок LSP; внутри `sql { … }` также работает `//` (см. [Пробельные символы и комментарии](../../reference/syntax/#пробельные-символы-и-комментарии)) |
| Строки | Экранирования `\n \t \r \\ \" \0 \u{…}` (фигурные скобки от 1 до 6 hex-цифр, без суррогатов UTF-16, без цифры сразу после `\0`); сырые строки `r"…"`, `r#"…"#`, …; многострочные `"""…"""` со снятием общего отступа; типизированные подстановки `\{e}` через `Display` (см. [Строковые литералы](../../reference/syntax/#строковые-литералы)) |
| Операторы | Фиксированная таблица приоритетов без пользовательских инфиксных операторов. От самого слабого к самому сильному: постфиксный `catch \| pat -> …` (`-1`, неассоц.), `<\|` (`0`, прав., не смешивается с `\|>`), `orelse` (`0½`, прав., слабее `\|>`, поэтому `x \|> find orelse d` разбирается как `(x \|> find) orelse d`), `\|>` (`1`, лев.), `\|\|` (`2`, прав.), `&&` (`3`, прав.), `== != < <= > >=` (`4`, неассоц.), диапазоны `a..b`, `a..<b`, `a..` (`4½`, неассоц.), `++` (`5`, прав.), `+ -` (`6`, лев.), `* / %` (`7`, лев.), `**` (`8`, прав.), префиксные `-` / `not` / `await` / `ignore` / `echo` (`9`), композиция `>>` (`9½`, лев.) и `<<` (`9½`, прав., не смешиваются), применение функции `f x y` вместе с дырами выражений `_` (`10`, лев.), постфиксный `?`, доступ `.field`, опциональный `.?field`, `M.x` и краткие аксессоры полей `.a.b` / `.a.?b` (`11`, лев.). Побитовые операции — функции модулей `Int` и целых фиксированной ширины (см. [Таблица операторов](../../reference/syntax/#таблица-операторов)) |
| Bool и `if` | У `Bool` литералы `true` и `false` (допустимы и в образцах); `if c then a else b` — выражение, в котором ветвь `else` можно опустить при типе `Unit`; поддерживаются цепочки `else if` и многострочная запись по отступам (см. [Правила отступов](../../reference/syntax/#правила-отступов) и [Выражения](../../reference/syntax/#выражения)) |
| Числовые литералы | Грамматика JS `NumericLiteral`: десятичные числа, экспонента `1e-3`, `0x`/`0o`/`0b`, одиночные внутренние разделители `_` и суффикс `n` для `BigInt`; восьмеричная запись `010`, ведущий ноль `09`, а также `.5` и `5.` запрещены, чтобы точка однозначно читалась как доступ к полю; числа фиксированной ширины поддерживают проверяемые литералы и конверсии `Int8`…`UInt64` / `Float32` (см. [Числовые литералы](../../reference/syntax/#числовые-литералы)) |
| Нотация `.fln` | Штатный типизированный формат конфигураций и фикстур (`.fln` — Flick Literal Notation), проверяемый и форматируемый командами `flick check` / `flick fmt` / `flick lsp` (`flick/src/fln_files.rs` поверх `fln`) и разбираемый из программ через чистые модули `Fln` в `packages/std` |
| Параметризованные модули и модули высшего порядка | Структурные контракты модулей (`type module`), параметризованные модули, генеративные результирующие типы и упакованные экзистенциальные модули раскрываются статически, а шаблон `ModuleTemplate` сохраняется в `.iface` v35 для автономной межпакетной инстанциации (см. [Контракты модулей и параметризованные модули](../../reference/modules/#контракты-модулей-и-параметризованные-модули)) |
| Тесты и модули-компаньоны | Декларативные блоки `suite "…" { … }` и `test "…" { … }` (встроенный плагин `plugins/test`) с матчерами `expect … \|> to.equal …`, хуками жизненного цикла, фикстурами и `test.each`, наряду со списком `tests : List Test.Test`, `Test.property` и генераторами `Gen.*`. Модуль-компаньон `src/Foo.test.fl` видит приватные объявления `src/Foo.fl`, не расширяя его публичный `.iface` (см. [Тестирование](../../reference/testing/) и [Тесты в stdlib](../../reference/stdlib/#тесты)) |
| Сервисы хоста и платформы | Взаимодействие с окружением выражено явными сервисами `Host.*` (`Host.Console`, `Host.Clock`, `Host.Random`, `Host.Environment`, `Host.Arguments`, `Host.Process`, `Host.Live`, `Host.BrowserLive`) рядом со вспомогательным модулем `Platform`, что даёт детерминированную подмену в тестах и контроль возможностей в JS, Go и ВМ (см. [Модули](../../reference/stdlib/#модули)) |
| `AppError` | Тип Prelude `type error AppError = AppError { message : String; details : Option String }` и `App.fail : String ->{; AppError} a`; средство запуска входа безопасно печатает `error: <message>` и завершает процесс с кодом `1` (см. [Средство запуска точки входа](../../reference/runtime/#средство-запуска-точки-входа)) |
| Доказательства, уточнения и контракты | Объявления `proof имя параметры where цель = …` (`equal`, `holds`, `same_type`), `law` и `proof … where lawful C T = { … }` проверяются в завершимом ядре `PureTotalV1` (`flick prove` для `proofs/`, открытые буферы в `flick lsp`) и стираются до кодогенерации; обязательства уточнённых типов (`refined type`, `T.prove e`) доказываются из фактов ветвления во время обычной проверки типов; контракты функций `where require … ensure …` всегда проходят проверку типов и статически верифицируются в `flick prove` (`PureTotalV2`, решатель `omega` и сертификаты `ContractCert`) с построением конкретного контрпримера при нарушении (см. [Доказательства](../../reference/proofs/)) |
| Расширяемые атрибуты | Встроенные (`@native`, `@native when …`, `@deprecated`) и объявленные плагинами или бэкендами атрибуты с пространством имён (`@ts`, `@go`, `@derive:…`) ставятся на объявления, конструкторы и поля записей и валидируются по `PluginMetadata.attributes` и дескриптору таргета |
| Метаданные таблиц SQL | Блок `sql table Name "table" { col : sql_type [not null \| null] [primary key] [unique] [default] [generated always \| generated by default] as T [via codec] }` порождает тип строки `Name` и метаданные таблицы `Name$table : Sql.Table "table" { … }`, совпадающие по форме со схемами из миграций (см. [Таблицы](../../reference/sql/#таблицы)) |
| Переопределения FFI | `js:ffi import` и `go:ffi import` перезаписывают только `<Pkg>/Generated.fl`; ручной модуль-обёртка (`<Pkg>.fl`) хранит идиоматичные или `@native`-привязки со штампом `reviewed "<pkg>@<ver> sha256:…"` и реэкспортирует остальное, а `js:ffi check` / `go:ffi check` проверяют актуальность отпечатка в CI (см. [Проверенные привязки и `ffi check`](../../reference/ffi/#проверенные-привязки-и-ffi-check)) |
| Затенение и неоднозначность | Локальные связывания затеняют внешние имена без диагностики. Совпадение имени верхнего уровня с явным `import … exposing (name)` даёт `FLICK-R009`, а имена из `exposing (..)` затеняются молча. Два явных импорта разных сущностей под одним именем сразу дают `FLICK-R010`; конфликт между `(..)`-импортами даёт `FLICK-R010` только в месте обращения; повторный экспорт одной и той же сущности конфликта не создаёт, и порядок строк `import` ни на что не влияет (см. [Затенение и неоднозначность](../../reference/modules/#затенение-и-неоднозначность)) |
| HTTP | Библиотечные комбинаторы (`Http.*`, `HttpApi.*`) без отдельной грамматики в ядре языка (см. [Граница языкового ядра](../../spec/05-errors-and-concurrency/#граница-языкового-ядра)); кодеки пути, параметров запроса, заголовков и тела строятся из `Schema a` (см. [Типизированные HTTP API](../../reference/http-api/)) |
| CLI eDSL | Блок `cli "name" { … }` (`plugins/cli`) с секциями `description`, `flag`, `arg`, `subcommand` и `handle` раскрывается в библиотечные комбинаторы `Cli.*`, которые штатно исполняются в среде `rt`, с адаптером Effect, на Go (`flickrt`) и в Движке `flick-vm` (см. [CLI eDSL](../../reference/cli-dsl/) и [спецификацию](../../spec/08-type-programming-and-edsl/#cli-edsl-флаги-аргументы-и-подкоманды)) |
| Методы класса | Метод объявляется обычной сигнатурой `name : T` (устаревшее `val` отвергается с кодом `FLICK-S010`). Определение `let name … =` сразу под сигнатурой внутри `class` задаёт реализацию по умолчанию; сигнатура без тела остаётся абстрактной и обязательна в каждом `instance` (`FLICK-C011`, см. [Экземпляры классов](../../reference/classes/#экземпляры-классов)) |
| Пакеты с модулями Flick | Зависимый проект компилирует библиотеки Flick напрямую из исходников (по пути, git-тегу или tar-архиву с `sha256`, скачанному `flick install` в хранилище пакетов и закреплённому в `flick.lock`), не доверяя чужим предсобранным `.iface`; проверенные пакеты и модули текущего рабочего пространства переиспользуются локально через `PackageCache` и `ModuleStore` (см. [Зависимости Flick](../../reference/project/#зависимости-flick)) |
| Неявные блоки `mut` | Отложено: локальное состояние используется внутри явного блока `mut { … }` или локальной стрелки `->{mut s}`, а использование вне их — `FLICK-E001`. Сравнительный корпус, проверенный эталонной моделью (`tests/check/fail/regions/implicit/`), испытал три правила вставки. Маскирование на границе каждой функции меняет типы локальных вспомогательных функций, которые принимаются сейчас, а наименьший охватывающий блок сдвигается при ещё одном использовании, поэтому оба правила отброшены. Блок вокруг всего тела функции с чистой сигнатурой сохраняет публичные типы и результаты, но последующие ошибки указывали бы внутрь блока, которого нет в исходном тексте; он возвращается только как безопасное исправление для `FLICK-E001`, которое записывает этот блок, если обёрнутая функция проходит проверку без ошибок ([#2197](https://github.com/bondiano/flick-lang/issues/2197)). Вложенные регионы не выводит ни одно правило (см. [Локальная изменяемая память](../../reference/regions/#локальная-изменяемая-память)) |

## Экземпляры пользовательских типов

[Пример MTL](https://github.com/bondiano/flick-lang/tree/main/examples/mtl)
определяет экземпляры `Functor`, `Applicative` и `Monad` на самом Flick для
[Identity](https://github.com/bondiano/flick-lang/blob/main/examples/mtl/src/Mtl/Identity.fl),
[MaybeT](https://github.com/bondiano/flick-lang/blob/main/examples/mtl/src/Mtl/MaybeT.fl),
[StateT](https://github.com/bondiano/flick-lang/blob/main/examples/mtl/src/Mtl/StateT.fl),
[ReaderT](https://github.com/bondiano/flick-lang/blob/main/examples/mtl/src/Mtl/ReaderT.fl),
[WriterT](https://github.com/bondiano/flick-lang/blob/main/examples/mtl/src/Mtl/WriterT.fl)
и [ExceptT](https://github.com/bondiano/flick-lang/blob/main/examples/mtl/src/Mtl/ExceptT.fl).
Все они написаны через обычные конструкторы, сопоставление с образцом и `do`,
без примитивов компилятора и без `foreign`-реализаций.

При типизации по использованию выразимость этих экземпляров опирается на три
правила:

- Обобщённая граница `a^c` ограничивает всё значение целиком вместе с уже
  присутствующими в нём квалификаторами, а не дописывает `c` к неизвестному
  множеству захватов. Функции или номинальной обёртке при этом всё равно может
  потребоваться явный квалификатор скрытого захвата.
- Следующая стадия вычисления ничего не удерживает неявно: ей нужно живым лишь
  то, до чего дотягиваются параметры предыдущих стадий, и именно это опускание
  читает в сигнатуре. Конструкторы сохраняют захваты своих полей, а образцы
  проецируют внешнюю границу обратно на поля, включая отложенные вычисления.
  Чистый колбэк вправе удерживать регион, к которому сам не обращается.
- Колбэки Prelude полиморфны по захватам на каждый вызов: например, `flat_map`
  принимает `(forall v. a^v -> (m b)^(c + v))^c`. Переменная `v` не зависит от
  границы самого вычисления `d`: состояние `StateT` или окружение `ReaderT`
  могут появиться только в момент запуска стека, а результат колбэка ничего не
  удерживает от своего входа.

Это именно верхние границы, а не стирание: конкретные лексические регионы и
явно сохранённые квалификаторы переживают подстановку, а изменяемые ячейки
остаются инвариантными. Подробнее см. в разделе
[Регионы и захваты](../../reference/regions/).

Сборка слоёв показана в модуле
[App.Plan](https://github.com/bondiano/flick-lang/blob/main/examples/mtl/src/App/Plan.fl):

```flick
# import Mtl.Identity exposing (Identity)
# import Mtl.MaybeT exposing (MaybeT)
# import Mtl.StateT exposing (StateT)
# import Mtl.ReaderT exposing (ReaderT)
# type alias Config = { budget : Float; overhead : Float }
# type alias PlanState = { remaining : Float; completed : List String }
#
type alias Planner a = MaybeT (StateT PlanState (ReaderT Config Identity)) a
```

Его блок `do` импортирует `ask`, `get` и `put` из `Mtl.Classes`; унаследованные
экземпляры возможностей проходят сквозь промежуточные слои автоматически. Общий
метод `MonadTrans.lift` намеренно поднимает явно типизированное внутреннее
действие. Стек запускается снаружи внутрь: `MaybeT.run`, `StateT.run` с
начальным состоянием, `ReaderT.run` с конфигурацией и затем `Identity.run`.
Отказ сохраняет состояние уже выполненных шагов; внешний CLI планировщика при
этом не меняется.

Классы `MonadState`, `MonadReader`, `MonadWriter` и `MonadError` ставят монаду
первым параметром и связывают её функциональной зависимостью с типом состояния,
окружения, журнала или ошибки. Проверка покрытия замыкает определяющие
переменные головы по зависимостям контекста и подставленным суперклассам.
Когерентный выбор экземпляра по-прежнему идёт только по полной голове без
поиска в контексте; структурные ограничения контекста и лимиты решателя
остаются обязательными. Каждый трансформер владеет своими экземплярами, а при
повторении одноимённой возможности побеждает самый внешний собственный слой.

Метод `pass` хранит модификатор первого ранга `(w -> w)^c` независимо от
границы самого действия: помещение полиморфного `forall` внутрь кортежа
потребовало бы непредикативной инстанциации. Явные локальные аннотации при
переупаковке сохраняют этот квалификатор, а захваты состояния или окружения,
переданных на более поздней стадии, по-прежнему попадают в итоговый тип.
`catch_error` принимает обработчик первым аргументом и перехватывает только
доменную ошибку, не затрагивая типизированные ошибки `Eff`, дефекты и
прерывания. Если `StateT` обёрнут поверх `ExceptT`, обработчик стартует с
входного состояния; если `WriterT` стоит поверх `ExceptT`, при ошибке пара из
значения и журнала теряется. Обратный порядок слоёв сохраняет накопленное
состояние или журнал до момента доменной ошибки.

Пример MTL включает все пять экземпляров `MonadTrans`, 20 маршрутов проброса
возможностей, проверяемые законы и сценарий `App.Capabilities` поверх `Identity`
и холодной базы `Eff`. Это конечный перечисленный набор, а не перенос всех
трансформеров Haskell: ни квантифицированный суперкласс `MonadTrans`, ни
рантайм-адаптер ошибок `Eff` для него не требуются.
