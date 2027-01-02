---
title: Уровни исполнения ВМ
description: Как виртуальная машина Flick сочетает оракул Эталон, плоскую регистровую байткод-ВМ Движок и нативные регионы WebAssembly/Cranelift, что доказывает Lean, а что проверяется дифференциально, измерения производительности, сравнение сред выполнения и выбор флагов.
source_hash: "8c12d89f0d2ca1f6"
---

Виртуальная машина Flick (`flick-vm`, включается флагом `--target vm`)
исполняет IR владения Perceus (`flick-ir/src/memory/`) без трассирующего
сборщика мусора. Вместо того чтобы один интерпретатор одновременно служил и
формальной спецификацией, и быстрым рабочим рантаймом, ВМ разделяет исполнение
на два именованных уровня: **Эталон** (`reference`) и **Движок** (`engine`),
внутри которого опционально компилируется **нативный код**.

В этой главе разобрано, зачем нужны эти уровни, как инструкции проходят по
конвейеру и безопасно деоптимизируются при откате, где заканчиваются
механизированные доказательства в Lean 4 и начинаются дифференциальные тесты,
насколько быстро работает ВМ по сравнению с рукописным Rust и другими средами
выполнения, как она соотносится с семью промышленными и исследовательскими
рантаймами и какие флаги выбирать в работе. Полный справочник CLI, манифеста,
встраивания и песочницы находится на странице
[Виртуальная машина](../../reference/vm/).

## Зачем два уровня и как устроен конвейер

У одного исполнителя неизбежен конфликт требований. Формальной верификации
нужны компактные, композиционные правила переходов, которые один к одному
ложатся на механизированную операционную семантику и проверяют инварианты
подсчёта ссылок на каждом шаге. Промышленному исполнению нужны плотные
8-байтовые регистры, интернированные таблицы тегов и полей, специализированные
соглашения вызова и скомпилированный нативный код для горячих чистых циклов и
регионов.

Flick разделяет эти роли поверх одного общего семантического ядра:

- **Общее ядро ВМ (`vm/core`, `vm/stdlib`, `vm/kernel`):** оба уровня делят
  одно семантическое ядро без `unsafe` (`#![forbid(unsafe_code)]`, совместимое
  с `wasm32`) для файберов, групп файберов, обработчиков эффектов,
  однократных продолжений, слоёв, областей и арен C0–C6, ленивых ячеек,
  ресурсов, кооперативного планировщика, песочницы и отладчика, а также
  уровнево-нейтральную библиотеку примитивов `flick.kernel@0.1.0`.
- **Эталон (`vm/reference/src/`, `--vm-tier reference`):** пошагово исполняет
  проверенные блоки AST/CFG из `flick_ir::memory::Program` над счётной кучей
  `reference::Heap` (`Value`/`Data`). Его правила переходов один к одному
  соответствуют машине памяти в Lean (`Flick.MemoryMachine`), а `Heap::finish`
  проверяет отсутствие утечек слотов кучи и дескрипторов хоста. Эталон служит
  уровнем по умолчанию (и единственным уровнем) в `flick repl`, а также
  исполняемым оракулом для дифференциальных тестов и сертификатов трасс Lean.
- **Движок (`vm/engine/src/`, `--vm-tier engine`, по умолчанию):** понижает
  достижимые функции IR памяти через базовую трансляцию `prepare_base`,
  двенадцать проходов подготовки с гардами (одиннадцать смоделированы в
  `optimizeAll` в Lean плюс `dict_spec`) и внутриблочное слияние инструкций,
  после чего прогоняет `verify_bytecode` до начала исполнения. Любая
  достижимая операция вне контракта Движка отклоняется на этапе подготовки с
  кодом `FLICK-P012` и точным спаном исходника; **Движок никогда не откатывается
  скрыто на Эталон**. При исполнении интерпретатор Движка работает с
  непрерывным стеком 8-байтовых NaN-boxed регистров `FlatVal` над `FlatHeap` с
  интернированными таблицами `TagId`/`FieldId`/`ShapeId` (ноль строковых
  аллокаций на горячих путях конструирования, сопоставления и доступа к полям),
  маршалируя значения в холодные `Heap`/`Value` только на границах хоста, FFI,
  плагинов, сессий и образов `.fvm`. При провале любого гарда оптимизации
  исполнение чисто переходит к неспециализированному байткоду. `List.set`,
  `List.map` и `List.map_indexed` меняют список, который больше никому не нужен,
  а не создают новый. Обновление записи в функции, переданной в `map`, тогда тоже
  меняет саму запись, если она была только в этом списке. Список записей,
  кортежей или значений типа с одним конструктором, у которых не больше 8 полей,
  хранит поля всех элементов подряд, без отдельного объекта на каждый элемент.
  Движок выбирает такое размещение по первому элементу во время исполнения,
  поэтому с такими списками работают и обобщённые функции. Элемент другого вида
  превращает список в обычный. Эталон всегда создаёт новые объекты.
- **Нативный код Движка (`vm/engine/src/native/`, `--native on`, по умолчанию в
  сборках с `native-regions` и в `flick-vm-wasm`):** компилирует только
  проверенные `verify_bytecode` 32-битные целочисленные циклы (`IntLoopPlan`,
  включая побитовые операции и сдвиги, структурированные прямые ветвления и
  развёртку периода) и подходящие чистые регионы (включая арифметику
  `Int`/`Int64`, `ListGetBranch` и `CompareOrdBranch`) в core WebAssembly с
  импортами только из `"flick_vm"`. Регионы читают объекты кучи ВМ на месте и
  создают там новые, ничего не копируя. На нативных хостах модуль проверяет
  `wasmparser` и компилирует Wasmtime + Cranelift; в браузере и Node на `wasm32` крейт `flick-vm-wasm` инстанциирует
  его синхронным движком `WebAssembly` хоста. `flick run`, `flick test` и `flick-vm run` без
  ограничений ресурсов и без `--stats-json` сразу запускают программу в
  интерпретаторе. Когда вызовов набирается по четыре на каждую инструкцию
  программы, другой поток компилирует её целиком, и программа переходит на
  нативный код, как только он готов. Браузер компилирует в тот же момент, но
  программа ждёт. Если функция доходит до того, что нативный код не покрывает,
  с этого места продолжает интерпретатор. Задача, которую хост исполняет шагами,
  выходит из долгого нативного цикла в конце шага. Отладчик, подключённый во
  время такой паузы, остановится посреди цикла.

<figure class="arch-figure">
<div class="arch-scroll">
<svg viewBox="0 0 860 456" role="img" aria-label="Конвейер исполнения ВМ Flick от IR памяти и образов .fvm к оракулу Эталон и к регистровому интерпретатору Движка и нативному коду WebAssembly/Cranelift с деоптимизацией без утечек поверх общих крейтов vm/core, vm/stdlib и vm/kernel">
  <path class="arch-rail arch-cobalt" d="M 246 62 L 276 62"/>
  <path class="arch-rail-thin arch-cobalt" d="M 269 57 L 275 62 L 269 67"/>
  <path class="arch-rail arch-violet" d="M 130 108 L 130 130 M 270 202 L 294 202"/>
  <path class="arch-rail-thin arch-violet" d="M 125 123 L 130 129 L 135 123 M 287 197 L 293 202 L 287 207"/>
  <path class="arch-rail arch-green" d="M 568 172 L 604 172"/>
  <path class="arch-rail-thin arch-green" d="M 597 167 L 603 172 L 597 177"/>
  <path class="arch-rail-dash arch-coral" d="M 604 232 L 568 232"/>
  <path class="arch-rail-thin arch-coral" d="M 575 227 L 569 232 L 575 237"/>
  <path class="arch-rail-dash arch-coral" d="M 725 274 L 725 288 M 431 288 L 431 274"/>
  <path class="arch-rail-thin arch-coral" d="M 426 281 L 431 275 L 436 281"/>
  <path class="arch-rail-thin arch-cobalt" d="M 142 274 L 142 362 M 431 346 L 431 362 M 725 346 L 725 362"/>
  <rect class="arch-box" x="14" y="16" width="232" height="92"/>
  <rect class="arch-bar-violet" x="14" y="16" width="4" height="92"/>
  <text class="arch-title" x="26" y="37">IR памяти и .fvm</text>
  <text class="arch-mono" x="26" y="56">flick-ir/src/memory/</text>
  <text class="arch-sub" x="26" y="75">dup/drop, FBIP Reuse, C0–C6</text>
  <text class="arch-muted" x="26" y="95">Проверенный Program · FLKM</text>
  <rect class="arch-box" x="276" y="16" width="570" height="92"/>
  <rect class="arch-bar-cobalt" x="276" y="16" width="4" height="92"/>
  <text class="arch-title" x="288" y="37">Эталон (--vm-tier reference, по умолчанию в REPL)</text>
  <text class="arch-mono" x="288" y="56">vm/reference/src/ · пошаговый AST/CFG над счётной reference::Heap</text>
  <text class="arch-sub" x="288" y="75">1:1 с Lean Flick.MemoryMachine · проверка 0 живых слотов и дескрипторов</text>
  <text class="arch-muted" x="288" y="95">Исполняемая спецификация и оракул дифференциальных тестов и just model-certs</text>
  <rect class="arch-box" x="14" y="130" width="256" height="144"/>
  <rect class="arch-bar-violet" x="14" y="130" width="4" height="144"/>
  <text class="arch-title" x="26" y="151">Подготовка и проверка</text>
  <text class="arch-mono" x="26" y="170">prepare_base -&gt; 12 проходов</text>
  <text class="arch-sub" x="26" y="189">11 в модели Lean (optimizeAll)</text>
  <text class="arch-sub" x="26" y="207">+ dict_spec + слияние блоков</text>
  <text class="arch-sub" x="26" y="225">verify_bytecode проверяет</text>
  <text class="arch-sub" x="26" y="243">границы, арность, обработчики</text>
  <text class="arch-muted" x="26" y="261">Вне подмножества -&gt; FLICK-P012</text>
  <rect class="arch-box-hub" x="294" y="130" width="274" height="144"/>
  <rect class="arch-bar-violet" x="294" y="130" width="5" height="144"/>
  <text class="arch-title" x="308" y="151">Интерпретатор Движка</text>
  <text class="arch-mono" x="308" y="170">vm/engine/src/ (--native off)</text>
  <text class="arch-sub" x="308" y="189">Регистры FlatVal 8 Б (NaN-box)</text>
  <text class="arch-sub" x="308" y="207">FlatHeap + интерн. теги и поля</text>
  <text class="arch-sub" x="308" y="225">0 строковых аллокаций на пути</text>
  <text class="arch-sub" x="308" y="243">Провал гарда -&gt; базовый байткод</text>
  <text class="arch-muted" x="308" y="261">Без скрытого отката на Эталон</text>
  <text class="arch-muted" x="586" y="162" text-anchor="middle">hot</text>
  <text class="arch-muted" x="586" y="250" text-anchor="middle">откат</text>
  <rect class="arch-box" x="604" y="130" width="242" height="144"/>
  <rect class="arch-bar-green" x="604" y="130" width="4" height="144"/>
  <text class="arch-title" x="616" y="151">Нативный код (--native on)</text>
  <text class="arch-mono" x="616" y="170">vm/engine/src/native/</text>
  <text class="arch-sub" x="616" y="189">IntLoopPlan (i32) и чистые рег.</text>
  <text class="arch-sub" x="616" y="207">Core Wasm (только "flick_vm")</text>
  <text class="arch-sub" x="616" y="225">Нативно: Wasmtime + Cranelift</text>
  <text class="arch-sub" x="616" y="243">Браузер: WebAssembly хоста</text>
  <text class="arch-muted" x="616" y="261">Регионы работают в самой FlatHeap</text>
  <rect class="arch-box-sandbox" x="294" y="288" width="552" height="58"/>
  <text class="arch-title" x="308" y="308">Откат без утечек и адаптивный backoff</text>
  <text class="arch-sub" x="308" y="325">После гарда или топлива Движок продолжает, после ловушки повторяет</text>
  <text class="arch-muted" x="308" y="339">Частые откаты или слишком мало работы за вызов отключают вход до конца</text>
  <rect class="arch-box" x="14" y="362" width="832" height="80"/>
  <rect class="arch-bar-cobalt" x="14" y="362" width="4" height="80"/>
  <text class="arch-title" x="26" y="383">Общее ядро ВМ (#![forbid(unsafe_code)], совместимо с wasm32)</text>
  <text class="arch-mono" x="26" y="401">vm/core (Heap, FlatVal/FlatHeap, формы, песочница) · vm/stdlib (flick.kernel@0.1.0, CLI, швы хоста)</text>
  <text class="arch-sub" x="26" y="418">vm/kernel: файберы, группы, обработчики, однократные продолжения, слои, области C0–C6, lazy, отладчик</text>
  <text class="arch-muted" x="26" y="434">Маршалинг (FlatHeap &lt;-&gt; Heap/Value) на границах vm/host (ОС, HTTP, SQLite, C FFI), плагинов, сессий и .fvm</text>
  <circle class="arch-station" cx="130" cy="108" r="4.5"/>
  <circle class="arch-station" cx="246" cy="62" r="4.5"/>
</svg>
</div>
<figcaption><b>Архитектура уровней ВМ и конвейер исполнения.</b> Проверенный IR памяти либо исполняется напрямую на Эталоне, либо подготавливается в проверенный байткод Движка над <code>FlatVal</code>/<code>FlatHeap</code>. Нативный код компилирует подходящие целочисленные циклы и чистые регионы из проверенного байткода и откатывается без утечек в интерпретатор Движка при срабатывании любого гарда или ресурсной границы.</figcaption>
</figure>

### Деоптимизация и адаптивный backoff

Нативный код никогда не изменяет объекты, которые были до вызова. Ссылки он
считает только на те объекты, что создаёт сам: в свободных блоках и за концом
кучи.

Если не прошёл гард или кончился срез топлива, нативный код останавливается на
месте. Каждая функция от этого места до самой первой сохраняет содержимое своих
регистров, куча принимает новые объекты, и интерпретатор Движка продолжает
работу с кадром на каждую функцию. Ничего не выполняется дважды.

Некоторые места передать нельзя: ловушку WebAssembly, переполненный стек и
середину инструкции, которая уже что-то изменила. Тогда куча забывает новые
объекты, прежние переменные и `Ref` получают назад то, что в них было, а
интерпретатор Движка выполняет вызов заново с исходными входами.

Чтобы нативные вызовы не замедляли мелкие функции, таблица `RegionBackoffTable`
(`vm/engine/src/machine_native_region.rs`) отслеживает для каждого входа число
откатов и потраченное топливо. Входы, которые откатываются три раза подряд,
превышают 50% откатов после восьми вызовов или выполняют слишком мало работы на
высокочастотных вызовах, отключаются и до конца запуска исполняются
интерпретатором Движка.

## Что доказывает Lean и что проверяется дифференциально

Ниже для каждого свойства ВМ явно разделены **механизированные доказательства
над формальными моделями** и **дифференциальные или тестовые проверки
реализации на Rust**:

- **Доказано в Lean (только формальная модель):** проверяется командой
  `just lean` (`lake build --wfail` в `formal/`, без `sorry`) и опирается
  только на три стандартные аксиомы Lean (`propext`, `Classical.choice`, `Quot.sound`),
  закреплённые через `#guard_msgs` в
  [`Formal/Axioms.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/Axioms.lean),
  [`Formal/Axioms/Memory.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/Axioms/Memory.lean)
  и
  [`Formal/Axioms/Bytecode.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/Axioms/Bytecode.lean).
  **Теорема Lean доказывает свойство абстрактной математической модели, но не
  компилятора на Rust (`flick-core`), самой ВМ (`flick-vm` / `flick-vm-wasm`),
  кодогенерации Cranelift или рантаймов JS и Go.**
- **Дифференциально (не доказано в Lean):** сверяет работу Rust-ВМ с
  Эталоном, `flick-model`, другими таргетами или по-программными сертификатами
  Lean (`just model-certs`). Дифференциальные наборы ловят расхождения
  реализации на проверенных и сгенерированных программах, но не заменяют
  механизированного доказательства для Rust-кода.
- **Протестировано (не доказано в Lean):** интеграционные, CLI-, браузерные
  E2E-тесты, проверки безопасности и мутационный фаззер на 1 000 000 входов для
  частей рантайма вне формальных исчислений.

<figure class="arch-figure">
<div class="arch-scroll">
<svg viewBox="0 0 860 468" role="img" aria-label="Карта формальных доказательств Lean 4 над абстрактными моделями и дифференциальных проверок, сертификатов Lean и тестов над реализацией ВМ на Rust">
  <rect class="arch-bar-cobalt" x="14" y="18" width="14" height="14"/>
  <text class="arch-sub" x="34" y="29">Доказано в Lean 4 (модель)</text>
  <rect class="arch-box-diff" x="276" y="18" width="14" height="14"/>
  <text class="arch-sub" x="296" y="29">Дифференциально / сертификаты</text>
  <rect class="arch-box-sandbox" x="556" y="18" width="14" height="14"/>
  <text class="arch-sub" x="576" y="29">Вне моделей Lean (дифф. и тесты)</text>
  <path class="arch-rail-dash arch-amber" d="M 416 96 L 444 96 M 416 198 L 444 198 M 416 311 L 444 311"/>
  <path class="arch-rail-thin arch-amber" d="M 437 91 L 443 96 L 437 101 M 437 193 L 443 198 L 437 203 M 437 306 L 443 311 L 437 316"/>
  <rect class="arch-box" x="14" y="52" width="402" height="88"/>
  <rect class="arch-bar-cobalt" x="14" y="52" width="4" height="88"/>
  <text class="arch-title" x="26" y="72">Ядро, владение, области и hot swap (модель)</text>
  <text class="arch-sub" x="26" y="91">λFlick (T1, T2a, T2b, T4') · λRT (T5, R9)</text>
  <text class="arch-sub" x="26" y="109">Perceus dup/drop, FBIP, области C0–C6 (Memory*)</text>
  <text class="arch-mono" x="26" y="128">HotSwap: SchemeSubsumes, 2 версии, откат</text>
  <rect class="arch-box" x="14" y="154" width="402" height="88"/>
  <rect class="arch-bar-cobalt" x="14" y="154" width="4" height="88"/>
  <text class="arch-title" x="26" y="174">Машина памяти Эталона (модель)</text>
  <text class="arch-mono" x="26" y="193">Formal/MemoryMachine.lean (Axioms/Memory.lean)</text>
  <text class="arch-sub" x="26" y="211">Детерминизм, прогресс, LIFO C0–C6 на всех выходах</text>
  <text class="arch-sub" x="26" y="229">Однократный control, 50 операций, проверка трасс</text>
  <rect class="arch-box" x="14" y="256" width="402" height="110"/>
  <rect class="arch-bar-cobalt" x="14" y="256" width="4" height="110"/>
  <text class="arch-title" x="26" y="276">Байткод Движка и FlatHeap (модель)</text>
  <text class="arch-mono" x="26" y="295">Formal/Bytecode.lean: translate_correct (база)</text>
  <text class="arch-mono" x="26" y="313">Bytecode/Opt/Pipeline.lean: 11 проходов</text>
  <text class="arch-mono" x="26" y="331">Formal/FlatHeap.lean: flatBytecode_run_refines</text>
  <text class="arch-sub" x="26" y="350">Инъективность тегов FlatVal 8 Б · 0 строковых аллок.</text>
  <rect class="arch-box-diff" x="444" y="52" width="402" height="88"/>
  <text class="arch-title" x="456" y="72">Трассы Эталона и hot swap — дифференциально</text>
  <text class="arch-mono" x="456" y="91">just model-certs: Lean переигрывает трассы</text>
  <text class="arch-sub" x="456" y="109">lean_rules_coverage.rs: все 50 операций IR -&gt; Lean</text>
  <text class="arch-sub" x="456" y="128">hotswap_vm_diff: ВМ против оракула flick-model</text>
  <rect class="arch-box-diff" x="444" y="154" width="402" height="104"/>
  <text class="arch-title" x="456" y="174">Байткод Движка и FlatHeap — дифференциально</text>
  <text class="arch-mono" x="456" y="193">bytecode_certs.rs: Lean сверяет prepare_base</text>
  <text class="arch-sub" x="456" y="211">Слияние блоков, dict_spec (12-й), гарды, FlatHeap</text>
  <text class="arch-sub" x="456" y="229">memory_tier1_diff*, just language-vm, just vm-cases</text>
  <text class="arch-sub" x="456" y="246">just kernel · just vm-wasm (браузер против Эталона)</text>
  <rect class="arch-box-sandbox" x="444" y="272" width="402" height="94"/>
  <text class="arch-title" x="456" y="292">Вне моделей Lean — дифференциально и тесты</text>
  <text class="arch-sub" x="456" y="311">Нативный код (Cranelift и Wasm): native_loops,</text>
  <text class="arch-sub" x="456" y="328">native_regions, native_region_backoff, int64_native_diff</text>
  <text class="arch-sub" x="456" y="346">.fvm (350 зёрен) · vm/host, FFI, плагины, 1M fuzz</text>
  <rect class="arch-box-hub" x="14" y="384" width="832" height="68"/>
  <rect class="arch-bar-violet" x="14" y="384" width="5" height="68"/>
  <text class="arch-title" x="28" y="405">Явная граница между моделью и реализацией</text>
  <text class="arch-sub" x="28" y="424">Lean 4 доказывает абстрактные модели (formal/, аксиомы в Formal/Axioms/*.lean: propext, Classical.choice, Quot.sound).</text>
  <text class="arch-sub" x="28" y="441">Rust-код flick-core, flick-vm, flick-vm-wasm, Cranelift и среды JS/Go проверяются дифференциально и тестами.</text>
</svg>
</div>
<figcaption><b>Доказанные гарантии модели и дифференциальные проверки реализации.</b> Сплошные синие блоки находятся в <code>formal/</code> и проверяются командой <code>just lean</code>; пунктирные янтарные и коралловые блоки сверяют Rust-компилятор и уровни ВМ дифференциально с Эталоном, <code>flick-model</code> и по-программными сертификатами Lean.</figcaption>
</figure>

| Слой | Статус | Область действия и ссылка |
| - | - | - |
| Ядро типов, регионы, владение и области C0–C6 | **Доказано в Lean (модель)** | [`docs/formal/core.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/core.md), [`docs/formal/regions.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/regions.md), [`docs/formal/memory.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/memory.md), [`formal/README.md`](https://github.com/bondiano/flick-lang/blob/main/formal/README.md) |
| Машина IR памяти Эталона (50 операций, детерминизм, прогресс, LIFO-финализация, однократный `control`, проверка трасс) | **Доказано в Lean (модель)** | [`docs/formal/memory.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/memory.md), [`docs/formal/sessions.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/sessions.md), [`Formal/MemoryMachine.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/MemoryMachine.lean) |
| Базовая трансляция Движка (`translate_correct`), одиннадцать моделируемых проходов подготовки (`optimizeAll_sim`, `optimizeAll_translate_correct`) и уточнение `FlatHeap` (`flatBytecode_run_refines`) | **Доказано в Lean (модель)** | [`docs/formal/sessions.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/sessions.md), [`Formal/Bytecode/Opt/Pipeline.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/Bytecode/Opt/Pipeline.lean), [`Formal/FlatHeap.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/FlatHeap.lean) |
| Поглощение схем горячей замены (`SchemeSubsumes`), типизация двухверсионных кадров и атомарный откат миграций | **Доказано в Lean (модель)** | [`docs/formal/hot-swap.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/hot-swap.md), [`docs/formal/sessions.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/sessions.md), [`Formal/HotSwap.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/HotSwap.lean) |
| Переигровка трасс Rust-Эталона в Lean и полнота правил операций IR | **Дифференциально** | `just model-certs` (`memory_certs.rs`, `lean_rules_coverage.rs`) |
| Сертификаты `prepare_base` Движка, слияние блоков, 12-й проход (`dict_spec`), откаты гардов, `FlatHeap` и паритет браузерной Wasm-ВМ | **Дифференциально** | `just model-certs` (`bytecode_certs.rs`), `just model-vm`, `memory_tier1_diff*`, `just language-vm`, `just vm-cases`, `just kernel`, `just vm-wasm` |
| Нативный код Движка (циклы и регионы Cranelift и браузерного Wasm, откаты, backoff, границы `Int64`) | **Дифференциально** | `native_loops.rs`, `native_regions.rs`, `native_region_backoff.rs`, `int64_native_diff.rs`, `vm_native.rs` |
| Цикл сохранения/загрузки `.fvm` (350 сгенерированных зёрен, DAG, циклы `Ref`, ноль утечек) и паритет горячей замены с оракулом | **Дифференциально** | `memory_image_roundtrip.rs`, `hotswap_vm_diff` |
| Лимиты песочницы, HTTP-сервер, SQLite, C FFI, плагины ВМ, упаковка Quickbin и мутационный фаззер на 1 млн входов | **Протестировано** | `sandbox*.rs`, `http_*.rs`, `sqlite.rs`, `c_ffi*.rs`, `vm_plugins.rs`, `vm_exe.rs`, `just fuzz` |

## Производительность: цена инструкции и сравнение нагрузок

Производительность отслеживается на корпусе
[flick-bench](https://github.com/bondiano/flick-bench) (закреплён в
[`tools/perf/bench-pin.json`](https://github.com/bondiano/flick-lang/blob/main/tools/perf/bench-pin.json),
коммит `1327182`) и на внутренних бенчмарках ВМ в репозитории
(`vm/bench/perf/`). Целевые ориентиры
[#1805](https://github.com/bondiano/flick-lang/issues/1805): **≤ 5 нс на
интерпретируемую инструкцию** и **≤ 1,5× к рукописному Rust** на нативном коде.

### Методика, машина и ревизии

- **Машина:** Linux 6.6 `x86_64`, AMD Ryzen 9 9950X3D (16 ядер / 32 потока).
- **Дата и ревизия:** измерено **2026-12-16 (UTC)** на коммите Flick `main`
  `1e16defed`, в сравнении с зафиксированным базовым замером `#1817` на той же
  модели процессора (`09be0b43b`, 2026-12-09).
- **Корпус и запуск:** `flick-bench` коммит `1327182` (уровень `fast`, масштабы
  `small` и `small2`, 1 поток). Поскольку коммит `bd22a9fd2` в `main` сделал
  зависимость `std` явной до обновления манифестов в `flick-bench`, во
  временной копии добавлены `[dependencies] std = "0.3.0"`,
  `[lint] no-let-assert = false` и недостающие строки `import` командой
  `flick check --fix` без изменений алгоритмов задач.
- **Среды на этой машине:** `rustc 1.100.1`, `go 1.27.4`, Node.js `v24.22.3`,
  Erlang/OTP `29` (BEAM с отключённым активным ожиданием: `+sbwt none +sbwtdcpu none +sbwtdio none`),
  CPython `3.13.18` и Lua `5.5.1` (измерен тем же однопроцессным прогоном через
  `wait4` на тех же скриптах `lua/fast.lua` с проверкой ответов по
  `expected.toml`).
- **Основная метрика:** один свежий процесс ОС на прогон с учётом старта;
  берётся минимум суммарного пользовательского и системного времени CPU через
  `wait4` для однопоточных задач (`aoc2024-d06`, `render-keyed-diff`) и минимум
  астрономического времени для `mt-histogram` (`threads = 1`).
- **Наносекунды на инструкцию:** вычисляются по наклону
  `(CPU(small2) - CPU(small)) / (dispatched(small2) - dispatched(small))` с
  флагом `--native off`. Наклон между масштабами исключает запуск процесса и
  загрузку `.fvm`; инструкции, вызывающие `stdlib` (например, сортировку или
  хеширование), считаются за один шаг, поэтому наклон корпуса измеряет **ВМ +
  stdlib** на инструкцию, тогда как `vm-dispatch.fl` (`fib 22 + count 500000 0`)
  изолирует чистую диспетчеризацию байткода.

### Наносекунды на интерпретируемую инструкцию

На трёх задачах `flick-bench` среднее геометрическое цены инструкции
интерпретатора Движка снизилось с **63,1 нс/инстр.** на `09be0b43b` до
**16,5 нс/инстр.** на `1e16defed` (в 3,8× быстрее на инструкцию), а суммарное
число диспетчеризаций на двух однопоточных задачах (`aoc2024-d06` +
`render-keyed-diff`) сократилось с `872 490 826` до `208 672 124` (в 4,2×
меньше инструкций). На чистой диспетчеризации байткода
(`vm/bench/perf/vm-dispatch.fl`, `4 930 038` инструкций, 36 аллокаций в куче)
медиана астрономического времени с учётом старта и загрузки образа составляет
**25,8 мс** (**5,2 нс/инстр.**) против 386,6 мс до пакетных проверок и
58,5–61,8 мс (11,9–12,5 нс/инстр.) до плоской раскладки `FlatVal`/`FlatHeap`.

<figure class="arch-figure">
<div class="arch-scroll">
<svg viewBox="0 0 860 344" role="img" aria-label="Горизонтальная диаграмма наносекунд на интерпретируемую инструкцию ВМ между базовым коммитом 09be0b43b и текущим 1e16defed относительно цели 5 нс на инструкцию">
  <rect class="arch-chart-bar-muted" x="220" y="14" width="14" height="10"/>
  <text class="arch-sub" x="240" y="23">База (#1817, 09be0b43b / после #1819 для vm-dispatch)</text>
  <rect class="arch-bar-violet" x="606" y="14" width="14" height="10"/>
  <text class="arch-sub" x="626" y="23">Текущий main (1e16defed, 2026-12-16)</text>
  <line class="arch-chart-grid" x1="220" y1="42" x2="220" y2="306"/>
  <line class="arch-chart-grid" x1="292" y1="42" x2="292" y2="306"/>
  <line class="arch-chart-grid" x1="364" y1="42" x2="364" y2="306"/>
  <line class="arch-chart-grid" x1="436" y1="42" x2="436" y2="306"/>
  <line class="arch-chart-grid" x1="508" y1="42" x2="508" y2="306"/>
  <line class="arch-chart-grid" x1="580" y1="42" x2="580" y2="306"/>
  <line class="arch-chart-grid" x1="652" y1="42" x2="652" y2="306"/>
  <line class="arch-chart-grid" x1="724" y1="42" x2="724" y2="306"/>
  <line class="arch-chart-axis" x1="220" y1="306" x2="760" y2="306"/>
  <line class="arch-chart-target" x1="256" y1="38" x2="256" y2="306"/>
  <text class="arch-chart-target-label" x="261" y="47">Цель #1805 &lt;= 5 нс</text>
  <text class="arch-chart-label" x="14" y="74">Геом. среднее (3 задачи)</text>
  <text class="arch-chart-sublabel" x="14" y="88">наклон small -&gt; small2</text>
  <rect class="arch-chart-track" x="220" y="61" width="540" height="12"/>
  <rect class="arch-chart-bar-muted" x="220" y="61" width="454.3" height="12"/>
  <text class="arch-chart-tick" x="680" y="71">63.1 нс</text>
  <rect class="arch-chart-track" x="220" y="76" width="540" height="13"/>
  <rect class="arch-bar-violet" x="220" y="76" width="118.8" height="13"/>
  <text class="arch-chart-val" x="345" y="87">16.5 нс (3.8x)</text>
  <text class="arch-chart-label" x="14" y="122">aoc2024-d06</text>
  <text class="arch-chart-sublabel" x="14" y="136">симуляция сетки, fast</text>
  <rect class="arch-chart-track" x="220" y="109" width="540" height="12"/>
  <rect class="arch-chart-bar-muted" x="220" y="109" width="402.5" height="12"/>
  <text class="arch-chart-tick" x="628" y="119">55.9 нс</text>
  <rect class="arch-chart-track" x="220" y="124" width="540" height="13"/>
  <rect class="arch-bar-violet" x="220" y="124" width="95.8" height="13"/>
  <text class="arch-chart-val" x="322" y="135">13.3 нс (4.2x)</text>
  <text class="arch-chart-label" x="14" y="170">mt-histogram</text>
  <text class="arch-chart-sublabel" x="14" y="184">map-reduce, 1 поток</text>
  <rect class="arch-chart-track" x="220" y="157" width="540" height="12"/>
  <rect class="arch-chart-bar-muted" x="220" y="157" width="463.7" height="12"/>
  <text class="arch-chart-tick" x="690" y="167">64.4 нс</text>
  <rect class="arch-chart-track" x="220" y="172" width="540" height="13"/>
  <rect class="arch-bar-violet" x="220" y="172" width="103.7" height="13"/>
  <text class="arch-chart-val" x="330" y="183">14.4 нс (4.5x)</text>
  <text class="arch-chart-label" x="14" y="218">render-keyed-diff</text>
  <text class="arch-chart-sublabel" x="14" y="232">сверка UI-списков, fast</text>
  <rect class="arch-chart-track" x="220" y="205" width="540" height="12"/>
  <rect class="arch-chart-bar-muted" x="220" y="205" width="502.6" height="12"/>
  <text class="arch-chart-tick" x="729" y="215">69.8 нс</text>
  <rect class="arch-chart-track" x="220" y="220" width="540" height="13"/>
  <rect class="arch-bar-violet" x="220" y="220" width="169.2" height="13"/>
  <text class="arch-chart-val" x="395" y="231">23.5 нс (3.0x)</text>
  <line class="arch-chart-grid" x1="14" y1="248" x2="846" y2="248"/>
  <text class="arch-chart-label" x="14" y="271">vm-dispatch.fl (чистая)</text>
  <text class="arch-chart-sublabel" x="14" y="285">4.93M инстр., со стартом</text>
  <rect class="arch-chart-track" x="220" y="258" width="540" height="12"/>
  <rect class="arch-chart-bar-muted" x="220" y="258" width="90.0" height="12"/>
  <text class="arch-chart-tick" x="316" y="268">12.5 нс (после #1819)</text>
  <rect class="arch-chart-track" x="220" y="273" width="540" height="13"/>
  <rect class="arch-bar-cobalt" x="220" y="273" width="37.4" height="13"/>
  <text class="arch-chart-val" x="264" y="284">5.2 нс (медиана 25.8 мс)</text>
  <text class="arch-chart-tick" x="216" y="324">0</text>
  <text class="arch-chart-tick" x="285" y="324">10</text>
  <text class="arch-chart-tick" x="357" y="324">20</text>
  <text class="arch-chart-tick" x="429" y="324">30</text>
  <text class="arch-chart-tick" x="501" y="324">40</text>
  <text class="arch-chart-tick" x="573" y="324">50</text>
  <text class="arch-chart-tick" x="645" y="324">60</text>
  <text class="arch-chart-tick" x="717" y="324">70 нс/инстр.</text>
</svg>
</div>
<figcaption><b>Наносекунды на интерпретируемую инструкцию на AMD Ryzen 9 9950X3D (<code>--vm-tier engine --native off</code>).</b> Линейная шкала; чем короче полоса, тем быстрее. Строки корпуса используют наклон времени CPU от <code>small</code> к <code>small2</code> (<code>flick-bench</code> <code>1327182</code>, 2026-12-16 по сравнению с <code>09be0b43b</code> от 2026-12-09). <code>vm-dispatch.fl</code> измеряет медиану астрономического времени на 4 930 038 инструкциях с учётом запуска.</figcaption>
</figure>

### Нагрузки против CPython, Lua, BEAM, Go и JS

На той же машине AMD Ryzen 9 9950X3D (`1e16defed`, 2026-12-16) график ниже
сопоставляет таргеты Flick (интерпретатор ВМ, ВМ с нативным кодом, Go и JS) с
рукописными решениями на Go, Node.js, Lua 5.5.1, CPython 3.13 и BEAM
(Erlang/OTP 29) как кратность времени рукописного Rust (`1,0×`) в
логарифмической шкале. Еженедельные кросс-платформенные прогоны (включая Java
и OCaml на раннерах GitHub) публикуются на
[bondiano.github.io/flick-bench](https://bondiano.github.io/flick-bench/).

<figure class="arch-figure">
<div class="arch-scroll">
<svg viewBox="0 0 860 442" role="img" aria-label="Логарифмическая сгруппированная диаграмма отношения времени выполнения к рукописному Rust на задачах aoc2024-d06, render-keyed-diff и mt-histogram для Go, Flick Go, Node.js, Lua, Flick JS, CPython, BEAM, интерпретатора ВМ Flick и нативного кода ВМ Flick">
  <rect class="arch-bar-cobalt" x="210" y="14" width="12" height="10"/>
  <text class="arch-sub" x="228" y="23">aoc2024-d06</text>
  <rect class="arch-bar-violet" x="342" y="14" width="12" height="10"/>
  <text class="arch-sub" x="360" y="23">render-keyed-diff</text>
  <rect class="arch-bar-amber" x="506" y="14" width="12" height="10"/>
  <text class="arch-sub" x="524" y="23">mt-histogram (1T)</text>
  <line class="arch-chart-grid" x1="210" y1="42" x2="210" y2="394"/>
  <line class="arch-chart-grid" x1="291.1" y1="42" x2="291.1" y2="394"/>
  <line class="arch-chart-grid" x1="380" y1="42" x2="380" y2="394"/>
  <line class="arch-chart-grid" x1="461.1" y1="42" x2="461.1" y2="394"/>
  <line class="arch-chart-grid" x1="550" y1="42" x2="550" y2="394"/>
  <line class="arch-chart-grid" x1="631.1" y1="42" x2="631.1" y2="394"/>
  <line class="arch-chart-grid" x1="720" y1="42" x2="720" y2="394"/>
  <line class="arch-chart-axis" x1="210" y1="394" x2="720" y2="394"/>
  <line class="arch-chart-target" x1="239.9" y1="38" x2="239.9" y2="394"/>
  <text class="arch-chart-target-label" x="245" y="47">Цель #1805 &lt;= 1.5x</text>
  <text class="arch-chart-label" x="14" y="76">Go (рукописный)</text>
  <rect class="arch-bar-cobalt" x="210" y="59" width="40.0" height="7"/>
  <rect class="arch-bar-violet" x="210" y="68" width="68.5" height="7"/>
  <rect class="arch-bar-amber" x="210" y="77" width="4.0" height="7"/>
  <text class="arch-chart-val" x="732" y="75">1.6x gm</text>
  <text class="arch-chart-label" x="14" y="114">Таргет Flick Go</text>
  <rect class="arch-bar-cobalt" x="210" y="97" width="72.0" height="7"/>
  <rect class="arch-bar-violet" x="210" y="106" width="132.2" height="7"/>
  <rect class="arch-bar-amber" x="210" y="115" width="67.6" height="7"/>
  <text class="arch-chart-val" x="732" y="113">3.4x gm</text>
  <text class="arch-chart-label" x="14" y="152">JS (Node.js 24)</text>
  <rect class="arch-bar-cobalt" x="210" y="135" width="217.0" height="7"/>
  <rect class="arch-bar-violet" x="210" y="144" width="151.1" height="7"/>
  <rect class="arch-bar-amber" x="210" y="153" width="142.9" height="7"/>
  <text class="arch-chart-val" x="732" y="151">10.0x gm</text>
  <text class="arch-chart-label" x="14" y="190">Lua 5.5.1</text>
  <rect class="arch-bar-cobalt" x="210" y="173" width="222.1" height="7"/>
  <rect class="arch-bar-violet" x="210" y="182" width="151.5" height="7"/>
  <rect class="arch-bar-amber" x="210" y="191" width="143.0" height="7"/>
  <text class="arch-chart-val" x="732" y="189">10.3x gm</text>
  <text class="arch-chart-label" x="14" y="228">Таргет Flick JS</text>
  <rect class="arch-bar-cobalt" x="210" y="211" width="279.9" height="7"/>
  <rect class="arch-bar-violet" x="210" y="220" width="207.6" height="7"/>
  <rect class="arch-bar-amber" x="210" y="229" width="144.7" height="7"/>
  <text class="arch-chart-val" x="732" y="227">17.4x gm</text>
  <text class="arch-chart-label" x="14" y="266">CPython 3.13</text>
  <rect class="arch-bar-cobalt" x="210" y="249" width="315.0" height="7"/>
  <rect class="arch-bar-violet" x="210" y="258" width="169.2" height="7"/>
  <rect class="arch-bar-amber" x="210" y="267" width="311.1" height="7"/>
  <text class="arch-chart-val" x="732" y="265">36.3x gm</text>
  <text class="arch-chart-label" x="14" y="304">BEAM (Erlang OTP 29)</text>
  <rect class="arch-bar-cobalt" x="210" y="287" width="399.3" height="7"/>
  <rect class="arch-bar-violet" x="210" y="296" width="265.5" height="7"/>
  <rect class="arch-bar-amber" x="210" y="305" width="212.2" height="7"/>
  <text class="arch-chart-val" x="732" y="303">52.4x gm</text>
  <text class="arch-chart-label" x="14" y="342">Flick ВМ (--native off)</text>
  <rect class="arch-bar-cobalt" x="210" y="325" width="448.8" height="7"/>
  <rect class="arch-bar-violet" x="210" y="334" width="425.1" height="7"/>
  <rect class="arch-bar-amber" x="210" y="343" width="407.7" height="7"/>
  <text class="arch-chart-val" x="732" y="341">325.7x gm</text>
  <text class="arch-chart-label" x="14" y="380">Flick ВМ (--native on)</text>
  <rect class="arch-bar-cobalt" x="210" y="363" width="458.0" height="7"/>
  <rect class="arch-bar-violet" x="210" y="372" width="428.2" height="7"/>
  <rect class="arch-bar-amber" x="210" y="381" width="415.1" height="7"/>
  <text class="arch-chart-val" x="732" y="379">356.1x gm</text>
  <text class="arch-chart-tick" x="200" y="412">1x (Rust)</text>
  <text class="arch-chart-tick" x="284" y="412">3x</text>
  <text class="arch-chart-tick" x="370" y="412">10x</text>
  <text class="arch-chart-tick" x="451" y="412">30x</text>
  <text class="arch-chart-tick" x="537" y="412">100x</text>
  <text class="arch-chart-tick" x="618" y="412">300x</text>
  <text class="arch-chart-tick" x="703" y="412">1000x</text>
  <text class="arch-chart-sublabel" x="210" y="430">Шкала log10 · короче = быстрее · справа геом. среднее по 3 задачам к Rust (1.0x)</text>
</svg>
</div>
<figcaption><b>Задачи <code>flick-bench</code> относительно рукописного Rust (уровень <code>fast</code>, масштаб <code>small</code>, 1 поток, AMD Ryzen 9 9950X3D, Flick <code>1e16defed</code>, 2026-12-16).</b> На базовом замере #1817 (<code>09be0b43b</code>, 2026-12-09) ВМ Flick показывала 2 807× (интерпретатор) и 3 761× (нативный код) по двум однопоточным задачам; на <code>1e16defed</code> те же две задачи занимают 371,7× и 404,2× (в 7,6× и 9,3× быстрее).</figcaption>
</figure>

| Среда выполнения | `aoc2024-d06` (`small`) | `render-keyed-diff` (`small`) | `mt-histogram` (`small`, 1T) | Геом. среднее (3 задачи) |
| - | -: | -: | -: | -: |
| Rust `1.100.1` (база) | `1.5 ms` (`1.0×`) | `12.4 ms` (`1.0×`) | `8.7 ms` (`1.0×`) | `1.0×` |
| Go `1.27.4` (рукописный) | `2.6 ms` (`1.7×`) | `31.4 ms` (`2.5×`) | `8.4 ms` (`1.0×`) | `1.6×` |
| Таргет Flick Go (`1e16defed`) | `4.0 ms` (`2.6×`) | `74.2 ms` (`6.0×`) | `21.7 ms` (`2.5×`) | `3.4×` |
| JS (Node.js `24.22.3`) | `28.7 ms` (`18.9×`) | `95.9 ms` (`7.7×`) | `60.3 ms` (`6.9×`) | `10.0×` |
| Lua `5.5.1` | `30.8 ms` (`20.2×`) | `96.5 ms` (`7.8×`) | `60.4 ms` (`6.9×`) | `10.3×` |
| Таргет Flick JS (`1e16defed`) | `67.4 ms` (`44.3×`) | `206.3 ms` (`16.6×`) | `61.8 ms` (`7.1×`) | `17.4×` |
| CPython `3.13.18` | `108.3 ms` (`71.3×`) | `122.7 ms` (`9.9×`) | `588.6 ms` (`67.6×`) | `36.3×` |
| BEAM (Erlang/OTP `29`) | `339.5 ms` (`223.4×`) | `452.1 ms` (`36.4×`) | `154.1 ms` (`17.7×`) | `52.4×` |
| ВМ Flick (`engine --native off`) | `663.5 ms` (`436.5×`) | `3925.7 ms` (`316.5×`) | `2177.3 ms` (`250.2×`) | `325.7×` |
| ВМ Flick (`engine --native on`) | `751.9 ms` (`494.7×`) | `4095.9 ms` (`330.2×`) | `2405.8 ms` (`276.4×`) | `356.1×` |
| База ВМ Flick (`09be0b43b`, interp) | `2128×` | `3703×` | `1837×` | `2437×` |

### Что выполняется нативно, а что остаётся в интерпретаторе

Функция выполняется нативно, если хотя бы на одном пути через неё нет эффектов, а
на остальных путях — до первого эффекта. Изменяемые переменные,
`Ref`, типизированные ошибки под `try` и итераторы по спискам входят в нативный
код. Цикл функции, которая сама выполняет эффекты, тоже входит, если эффектов
нет в его итерациях: Движок запускает цикл нативно и получает его обратно
примерно через каждый миллион единиц топлива, поэтому прерывание срабатывает
быстро.

Вызов операции, объявленной без `control`, тоже остаётся в нативном коде, если
он может выполнить её ветвь в обработчике до конца. Такая ветвь не бросает
ошибок, не содержит циклов, сама не вызывает операций и не вызывает функций,
полученных извне; состояние она может хранить в `Ref`. Цикл из миллиона таких
операций занимает 0,36 с вместо 0,80 с, столько же, сколько тот же цикл без
эффекта, а со счётчиком в `Ref` — 0,15 с вместо 1,28 с (29.12.2026).

Нативный код и сам выполняет `try … with` для эффекта, в том числе с операциями
`control` и `abort`. Ветвь может вызвать `resume` в любом месте, один раз или ни
разу, но не может сохранить его или передать дальше. Миллион операций под 62 500
обработчиков, чьим ветвям ещё есть что делать после `resume`, занимает 0,31 с
вместо 1,25 с (29.12.2026). Остальное делает интерпретатор: обработчик, который
ловит и ошибки; операцию внутри `try` для ошибок, внутри спискового выражения или
функции, которую вызывают `List.map` и подобные; обработчик, установленный до
того, как у его функции появился нативный код, например вокруг всей программы.

Релизная сборка (`--profile release`) делает копию обобщённой функции для
экземпляров, с которыми её вызывают, и вызывает эту копию. `List.sort` по
кортежам тогда сравнивает сами поля, а не вызывает методы словаря, и вся
сортировка выполняется нативно: 200 000 пар сортируются за 0,1 с вместо 6,0 с
(29.12.2026, машина под нагрузкой). Сортировка нативна, только если нативный код
покрывает её сравнение. Отладочные сборки, REPL и браузер передают словари.

Функция, переданная в `List.map`, `List.fold_left` и подобные, часто известна
там, где используется: это `fun`, секция или функция верхнего уровня. Такую
функцию нативный код вызывает для каждого элемента напрямую, а в свёртке сразу
с обоими аргументами.

В списке, который хранит поля элементов подряд, нативный код читает и заменяет
их на месте. Так работают короткие функции, переданные в функции списков, если им
нужны только поля элемента, образцы записей и кортежей, а также чтения полей
элемента, найденного циклом `for` или `List.at`, в том числе в ветках после
этого. Если элемент нужен целиком, чтобы сохранить его или передать дальше, для
него в этот момент создаётся отдельный объект. 10 000 записей занимают 25
объектов вместо 20 025, а проход, который меняет поле в каждой и складывает их,
занимает вдвое меньше времени, чем с объектом на каждую. `List.sort_by` переносит
поля один раз, когда порядок уже известен, и занимает на треть меньше времени.
`List.set` с новой записью работает в 1,25 раза дольше, потому что эта запись на
мгновение становится объектом, а без нативного кода работа с такими списками
занимает до 1,2 раза больше времени (30.12.2026). Записи, у которых в поле лежит
`Ref`, остаются объектами: меняется в них только содержимое `Ref`.

Строка или `BigInt`, записанные в коде, — тоже объект. Нативный код создаёт его за
вызов не больше двух раз, сколько бы раз вызов к нему ни возвращался.

В интерпретаторе остаются:

- код с остальными эффектами вместе со списковыми выражениями, написанными прямо
  в нём, и ленивые последовательности;
- операции над числами `BigInt`, в которых несколько сотен цифр и больше;
- вызовы, которые создают `Ref` и занимают новыми объектами больше 64 МиБ: `Ref`,
  которые держат сами себя, освобождаются только вне нативного кода;
- функции настолько маленькие, что вход в нативный код дороже их самих.

Таблица выше снята до того, как нативный код стал охватывать `Ref`, такие циклы
и списки длиннее 65 533 элементов. Теперь `aoc2024-d06` занимает с нативным
кодом 95 мс вместо 599 мс, `mt-histogram` 195 мс вместо 2 024 мс, а
`render-keyed-diff`, где в списках по 80 401 элементу, 933 мс вместо 3 131 мс
(`fast`, `small`, 2026-12-27, машина под нагрузкой).

На чистых вычислительных циклах и внутренних задачах ВМ (`vm/bench/perf/`)
сравнение всех трёх режимов показывает, где каждый уровень даёт выигрыш:

<figure class="arch-figure">
<div class="arch-scroll">
<svg viewBox="0 0 860 286" role="img" aria-label="Логарифмическая диаграмма времени выполнения в миллисекундах для Эталона, интерпретатора Движка и нативного кода Движка на задачах numeric, vm-dispatch, validation и mtl">
  <rect class="arch-chart-bar-muted" x="210" y="14" width="12" height="10"/>
  <text class="arch-sub" x="228" y="23">Эталон (--vm-tier reference)</text>
  <rect class="arch-bar-violet" x="456" y="14" width="12" height="10"/>
  <text class="arch-sub" x="474" y="23">Движок (--native off)</text>
  <rect class="arch-bar-green" x="636" y="14" width="12" height="10"/>
  <text class="arch-sub" x="654" y="23">Движок (--native on)</text>
  <line class="arch-chart-grid" x1="210" y1="40" x2="210" y2="238"/>
  <line class="arch-chart-grid" x1="364.5" y1="40" x2="364.5" y2="238"/>
  <line class="arch-chart-grid" x1="519.0" y1="40" x2="519.0" y2="238"/>
  <line class="arch-chart-grid" x1="673.5" y1="40" x2="673.5" y2="238"/>
  <line class="arch-chart-axis" x1="210" y1="238" x2="720" y2="238"/>
  <text class="arch-chart-label" x="14" y="68">numeric (1M цикл i32)</text>
  <rect class="arch-chart-bar-muted" x="210" y="48" width="481.0" height="9"/>
  <text class="arch-chart-tick" x="697" y="56">1298.9 мс</text>
  <rect class="arch-bar-violet" x="210" y="60" width="313.4" height="9"/>
  <text class="arch-chart-tick" x="529" y="68">106.8 мс (12.2x)</text>
  <rect class="arch-bar-green" x="210" y="72" width="145.2" height="9"/>
  <text class="arch-chart-val" x="361" y="80">8.7 мс (150x к Эталону)</text>
  <text class="arch-chart-label" x="14" y="116">vm-dispatch (fib + цикл)</text>
  <rect class="arch-chart-bar-muted" x="210" y="96" width="430.1" height="9"/>
  <text class="arch-chart-tick" x="646" y="104">608.1 мс</text>
  <rect class="arch-bar-violet" x="210" y="108" width="218.1" height="9"/>
  <text class="arch-chart-val" x="434" y="116">25.8 мс (23.6x)</text>
  <rect class="arch-bar-green" x="210" y="120" width="253.6" height="9"/>
  <text class="arch-chart-tick" x="469" y="128">43.8 мс (компиляция JIT)</text>
  <text class="arch-chart-label" x="14" y="164">validation (10k проверок)</text>
  <rect class="arch-chart-bar-muted" x="210" y="144" width="400.2" height="9"/>
  <text class="arch-chart-tick" x="616" y="152">389.5 мс</text>
  <rect class="arch-bar-violet" x="210" y="156" width="166.7" height="9"/>
  <text class="arch-chart-val" x="383" y="164">12.0 мс (32.4x)</text>
  <rect class="arch-bar-green" x="210" y="168" width="230.2" height="9"/>
  <text class="arch-chart-tick" x="446" y="176">30.9 мс (10 009 регионов)</text>
  <text class="arch-chart-label" x="14" y="212">mtl (1k планов монад)</text>
  <rect class="arch-chart-bar-muted" x="210" y="192" width="449.7" height="9"/>
  <text class="arch-chart-tick" x="666" y="200">814.5 мс</text>
  <rect class="arch-bar-violet" x="210" y="204" width="341.2" height="9"/>
  <text class="arch-chart-val" x="557" y="212">161.7 мс (5.0x)</text>
  <rect class="arch-bar-green" x="210" y="216" width="365.6" height="9"/>
  <text class="arch-chart-tick" x="582" y="224">232.6 мс (в 74x меньше аллок.)</text>
  <text class="arch-chart-tick" x="200" y="256">1 мс</text>
  <text class="arch-chart-tick" x="352" y="256">10 мс</text>
  <text class="arch-chart-tick" x="503" y="256">100 мс</text>
  <text class="arch-chart-tick" x="655" y="256">1000 мс</text>
  <text class="arch-chart-sublabel" x="210" y="274">Шкала log10 · медиана астрономического времени (AMD Ryzen 9 9950X3D, flick-vm 1e16defed, 2026-12-16)</text>
</svg>
</div>
<figcaption><b>Эталон, интерпретатор Движка и нативный код Движка на внутренних задачах ВМ (<code>vm/bench/perf/</code>).</b> На задаче <code>numeric</code> подходящий цикл <code>IntLoopPlan</code> проходит 1 000 000 итераций за 8,7 мс (189 шагов байткода, в 150× быстрее Эталона). На коротких запусках (12–162 мс) разовая компиляция Cranelift и пограничный маршалинг пока перевешивают экономию, даже когда нативные регионы сокращают число аллокаций в 74 раза (<code>mtl</code>: 13 626 против 1 003 260 аллокаций).</figcaption>
</figure>

## Сравнение с другими средами выполнения

Промышленные и исследовательские среды выполнения делают разные инженерные
ставки в тиринге, управлении памятью, горячей замене кода, формальной
верификации и работе в браузере.

| Среда | Исполнение и тиры | Управление памятью | Горячая загрузка кода и образы | Формальные гарантии | Браузер |
| - | - | - | - | - | - |
| **ВМ Flick** | Оракул Эталон (AST/CFG) + регистровый байткод Движка (`FlatVal`/`FlatHeap`) + нативные циклы и регионы core Wasm (Cranelift нативно, Wasm хоста в браузере) с откатом без утечек | Детерминированный подсчёт ссылок Perceus `dup`/`drop`, переиспользование FBIP `Reuse`, LIFO-области и арены C0–C6, проверка нуля утечек в `finish` (без трассирующего GC) | Холодные и тёплые образы `.fvm` (`FLKM`); живая замена в `VmSession` по `SchemeSubsumes`, двухверсионные кадры и атомарная чистая миграция `Ref` (`Old -> New`) | Lean 4 механизирует модели ядра, регионов, `MemoryMachine`, базового байткода + 11 проходов, `FlatHeap` и `HotSwap` (только модели; Rust-ВМ сверяется дифференциально) | Штатный `flick-vm-wasm` (`wasm32`, ноль зависимостей ОС/Cranelift), кооперативный пошаговый `step()`, браузерные нативные регионы `WebAssembly` |
| **BEAM** (Erlang/Elixir) | Регистровый интерпретатор + нативный direct-threaded JIT BEAMAsm (x86_64/arm64, без спекулятивной деоптимизации) с вытесняющим планировщиком по редукциям | Попроцессный поколенческий копирующий GC + счётные внекучные бинарники; нет глобальной паузы stop-the-world | Двухверсионная горячая загрузка модулей (`current` / `old`), колбэк `code_change`, ETS/Mnesia (без снимков всей кучи) | Нет механизированного доказательства BEAM; конкурентность и распределённость проверяются Concuerror, QuickCheck и моделями TLA+ | Нет официального браузерного BEAM; отдельные проекты сообщества (AtomVM на Wasm, Lumen/Firefly) |
| **JVM** (HotSpot / GraalVM) | Стековый интерпретатор + многоуровневый JIT (C1 / C2 или Graal) со спекулятивными гардами и OSR/деоптимизацией | Поколенческие конкурентные трассирующие GC с малыми паузами (G1, ZGC, Shenandoah); Valhalla добавляет классы-значения | ClassLoader, JVMTI `RedefineClasses` (только тела методов), CRaC / Leyden CDS (без типизированной миграции состояния) | Формальная спецификация JVMS и академические подмножества (Jinja); рабочий C++-код HotSpot не доказан | Нет официальной браузерной JVM; внешние AOT/Wasm-решения (TeaVM, CheerpJ, эксперименты GraalVM WasmGC) |
| **CLR** (.NET) | Стековый IL + многоуровневый RyuJIT (QuickJIT -> оптимизирующий JIT с PGO и OSR) плюс NativeAOT | Поколенческий конкурентный трассирующий GC (Gen 0/1/2 + LOH/POH) с распакованными `struct` и `Span<T>` | Выгружаемые `AssemblyLoadContext`, Edit-and-Continue / Hot Reload (в разработке), ReadyToRun (без типизированной миграции живой кучи) | Стандарт ECMA-335; рантайм CoreCLR и JIT тестируются, но не механизированы | Официальный Blazor WebAssembly (интерпретатор Mono Wasm + опциональный Wasm AOT) |
| **GHC** (Haskell) | Абстрактная машина STG, AOT-компиляция в машинный код (NCG / LLVM) плюс байткод-интерпретатор (`GHCi`) для REPL и TH | Поколенческий параллельный копирующий/неперемещающий трассирующий GC под высокую скорость аллокации замыканий и санков | `:reload` в `GHCi` и динамические плагины; нет промышленной двухверсионной замены живого состояния или тёплых образов кучи | Ядро `System FC` глубоко исследовано формально; рабочий RTS и кодогенератор STG не доказаны | Официальный бэкенд `wasm32-wasi` (компиляция в Wasm, без живой ВМ с горячей заменой) |
| **OCaml 5** | Стековая байткод-ВМ (`ocamlrun`) + AOT-компилятор в нативный код (`ocamlopt`, без runtime-JIT) | Многопоточная доменная малая куча + конкурентный mark-and-sweep старшей кучи | `Dynlink` для динамической подгрузки модулей (без двухверсионной замены и миграции состояния); сериализация `Marshal` | Механизированные подмножества (CakeML, исследования OxCaml); рабочий компилятор и GC OCaml 5 тестируются и аудируются | Зрелые компиляторы `js_of_ocaml` и `wasm_of_ocaml` (WasmGC) из байткода |
| **Lean 4** | Компиляция в C (`lean` -> нативный бинарник) плюс байткод-интерпретатор для тактик и `#eval` | Подсчёт ссылок с переиспользованием FBIP в духе Perceus и выводом заимствуемых параметров (без трассирующего GC) | Динамические разделяемые библиотеки для Lake/тактик; снимки скомпилированных сред `.olean` (без горячей замены живого процесса) | Доверенное ядро проверяет доказательства пользователя; сам компилятор Lean 4, C-рантайм и оптимизатор RC не самоверифицированы | Сборки сообщества через Emscripten/Wasm для веб-редакторов (`lean4web`) |
| **Koka** | AOT-компиляция с Perceus RC и передачей свидетельств алгебраических эффектов в C (и JS) — без отдельной тированной ВМ | Первопроходец точного подсчёта ссылок Perceus и переиспользования конструкторов на месте FBIP без трассирующего GC | AOT-сборки в нативный код и JS; нет тёплых образов кучи вроде `.fvm` и горячей замены | Опубликованные формальные работы и механизированные исчисления Perceus/эффектов; C-кодогенератор и рантайм тестируются | Официальный JS-бэкенд и сборка C-вывода в Wasm |

### Ключевые инженерные компромиссы

1. **Исполнение и тиры:** HotSpot и RyuJIT дают пиковую пропускную способность
   вблизи C/Rust за счёт зрелых спекулятивных JIT-компиляторов, а GHC, OCaml,
   Lean и Koka компилируют AOT напрямую в машинный код. Движок Flick занимает
   компактную, удобную для встраивания нишу: проверенный регистровый байткод и
   небольшой эмиттер core WebAssembly на чистом Rust, который нативно работает
   на Cranelift, а в браузере использует штатный WebAssembly-движок без C++-JIT.
   Интерпретатор (`16,5 нс/инстр.` по корпусу, `5,2 нс/инстр.` на чистой
   диспетчеризации) пока уступает Lua и V8 на задачах с изменяемым состоянием;
   работа над расширением нативного кода за пределы чистых регионов продолжается
   в задаче `#1805`.
2. **Управление памятью:** как Lean 4 и Koka, Flick использует подсчёт ссылок
   Perceus и переиспользование на месте FBIP вместо трассирующего сборщика,
   добавляя области и арены C0–C6 для детерминированной очистки без пауз
   stop-the-world. На графах с активным разделением ссылок накладные расходы
   счётчиков выше, чем у поколенческого аллокатора (что видно в
   `render-keyed-diff`), зато пиковый RSS остаётся низким, а завершение
   детерминированно проверяет ноль живых объектов.
3. **Горячая загрузка кода и образы:** двухверсионная загрузка модулей в BEAM —
   отраслевой эталон обновлений без простоя, опирающийся на динамическую
   типизацию и изоляцию процессов. Flick переносит двухверсионные кадры в
   статически типизированный язык с контролем эффектов: замена проверяется
   полиморфным поглощением схем `SchemeSubsumes`, чистые миграции `Ref`
   (`Old -> New`) выполняются атомарно с откатом, а холодные и тёплые живые
   кучи сохраняются в образы `.fvm` (см.
   [Горячая перезагрузка HTTP-сервера на ВМ](../hot-reload-http/)).
4. **Формальные гарантии:** в отличие от сред, чья семантика описана только в
   текстовой спецификации или C/C++-коде, Flick поддерживает механизированную
   модель в Lean 4 от типов и регионов до машины памяти, базовой трансляции
   байткода, одиннадцати проходов подготовки, уточнения `FlatHeap` и горячей
   замены, связанную с Rust-ВМ через `just model-certs` и дифференциальные
   наборы. Граница при этом остаётся явной: доказательства относятся к
   математическим моделям, а не к извлечению проверенного Rust-бинарника.
5. **Поддержка браузера:** поскольку `flick-vm-core`, `flick-vm-stdlib`,
   `flick-vm-kernel`, `flick-vm-reference` и `flick-vm-engine` запрещают
   `unsafe` и не тянут крейты ОС на `wasm32`, `flick-vm-wasm` запускает те же
   уровни Эталон и Движок (включая браузерные нативные регионы `WebAssembly` и
   кооперативное пошаговое исполнение `step()`) прямо в веб-воркерах.

## Выбор уровня и флагов

В обычной работе используйте Движок с нативным кодом по умолчанию; переключайте
флаги только при профилировании байткода, изоляции поведения нативных регионов
или сверке с формальным оракулом.

| Сценарий | Флаги / манифест | Зачем |
| - | - | - |
| Рабочий запуск CLI, HTTP-серверы, образы `.fvm`, бинарники Quickbin (`--exe`), тесты в CI | `--vm-tier engine` (по умолчанию, `--native on`, где собрано) | Исполняет проверенный плоский регистровый байткод (`FlatVal`/`FlatHeap`) плюс нативные циклы и чистые регионы Cranelift/WebAssembly с автоматическим откатом без утечек и адаптивным backoff. |
| Измерение цены байткод-инструкции, профилирование горячих мест интерпретатора, изоляция отличий нативных регионов или сборки без `native-regions` | `--vm-tier engine --native off` | Исполняет тот же проверенный байткод Движка и `FlatHeap` без компиляции Cranelift и входа в нативные регионы; удобно сочетается с `--stats-json` и `just profile-vm`. |
| Интерактивный REPL, дифференциальная отладка, проверка точного числа слотов и дескрипторов `reference::Heap`, инспекция трасс правил Lean | `--vm-tier reference` | Исполняет `flick_ir::memory::Program` напрямую на `reference::Heap` по правилам Lean `MemoryMachine` один к одному. Уровень по умолчанию (и единственный поддерживаемый) в `flick repl`. |

### Точные команды CLI и настройка манифеста

```sh
# Default: Engine with native code enabled
flick run --target vm
flick test --target vm
flick build --target vm --exe

# Engine bytecode interpreter only (no Cranelift/Wasm native regions)
flick run --target vm --vm-tier engine --native off
flick test --target vm --vm-tier engine --native off
flick build --target vm --tier engine --native off

# Reference tier (AST/CFG executable specification; default for flick repl)
flick run --target vm --vm-tier reference
flick test --target vm --vm-tier reference
flick repl --vm-tier reference

# Standalone flick-vm runtime with deterministic counters
flick-vm run --vm-tier engine --native off --stats-json - dist/main.fvm
flick-vm run --vm-tier engine --native on --stats-json - dist/main.fvm
flick-vm run --vm-tier reference --stats-json - dist/main.fvm

# Sampling CPU profile on Linux (profiling profile with frame pointers)
just profile-vm dist/main.fvm engine off
```

Постоянное значение по умолчанию задаётся в `flick.toml` в секции `[target.vm]`
(флаги CLI всегда переопределяют манифест):

```toml
[build]
target = "vm"
environment = "vm/native"

[target.vm]
tier = "engine"   # "engine" (default) or "reference"
native = true     # true (default with native-regions) or false; ignored by Reference
```

Прежние числовые имена уровней (`0`, `tier0`, `1`, `tier1`, `2`, `tier2`)
отклоняются с ошибкой `FLICK-P058`, которая указывает точную замену
(`reference`, `engine --native off` или `engine`).

## Связанные страницы

- [Справочник виртуальной машины](../../reference/vm/#уровни-исполнения) —
  полная таблица CLI, Cargo-фичи, границы крейтов, формат образов `.fvm`,
  лимиты песочницы, API встраивания и матрица гарантий.
- [Горячая перезагрузка HTTP-сервера на ВМ](../hot-reload-http/) — пошаговый
  разбор `--attach`, `:redef`, `:migrate` и тёплых образов `.fvm`.
- [Решения по реализации](../../contributing/implementation-decisions/#ir-владения-виртуальная-машина-и-формальная-сверка) — общая архитектура компилятора, понижение Perceus и границы верификации.
- [Справочник REPL](../../reference/repl/) — интерактивные команды `:bc`,
  `:alloc`, `:time`, `:redef` и отладчик.
- [`docs/formal/sessions.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/sessions.md)
  и
  [`docs/formal/memory.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/memory.md) — формальные контракты уровней ВМ, горячей замены, образов `.fvm` и владения фазы M.
