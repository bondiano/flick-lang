// Shared metadata, domain categorization, deterministic anchors, and search-index
// builder for the Flick API portal (imported by both `docs/scripts/api.mjs` and
// Astro build modules under `docs/src/api/`).

export const OFFICIAL_DOC_PACKAGES = [
  "core",
  "std",
  "stream",
  "http",
  "ui",
  "cli",
  "rpc",
  "machine",
  "process",
  "observability",
  "js",
  "vm-host",
  "device",
  "plugin-sdk",
];

/** Packages declared in the temporary manifest passed to `flick doc --std`. */
export const MANIFEST_PACKAGES = OFFICIAL_DOC_PACKAGES.filter((name) => name !== "core");

export const PACKAGE_META = {
  core: {
    en: "Language core",
    ru: "Ядро языка",
    descEn: "Built-in compiler modules available without dependencies: Prelude, Scope, Layer, Fiber, Exit, Row, Symbol, and numeric/ownership primitives.",
    descRu: "Встроенные модули компилятора без объявления зависимостей: Prelude, Scope, Layer, Fiber, Exit, Row, Symbol и базовые примитивы.",
    line: "violet",
  },
  std: {
    en: "Standard library",
    ru: "Стандартная библиотека",
    descEn: "Everyday data structures, strings, numbers, effects, concurrency, STM, time, schemas, JSON, FLN, SQL, cryptography, IO, and testing.",
    descRu: "Коллекции, строки, числа, эффекты, конкурентность, STM, время, схемы, JSON, FLN, SQL, криптография, ввод-вывод и тестирование.",
    line: "amber",
  },
  stream: {
    en: "Streams & channels",
    ru: "Потоки и каналы",
    descEn: "Pull-based streams, sinks, typed channels, keyed reactive aggregations, and streaming transforms.",
    descRu: "Потоки данных (Stream), приёмники (Sink), типизированные каналы (Channel) и реактивные агрегации.",
    line: "cobalt",
  },
  http: {
    en: "HTTP client & server",
    ru: "HTTP-клиент и сервер",
    descEn: "Typed HTTP clients, servers, routers, middleware, cookies, multipart, and declarative HttpApi contracts.",
    descRu: "Типизированные HTTP-клиенты и серверы, маршрутизация, middleware и декларативные контракты HttpApi.",
    line: "cobalt",
  },
  ui: {
    en: "User interfaces",
    ru: "Интерфейсы (UI)",
    descEn: "Portable MVU architecture, HTML/DOM nodes, browser mounting, typed forms, routing, stores, and UI components.",
    descRu: "Переносимая архитектура MVU, узлы DOM, формы, маршрутизация, хранилища и компоненты интерфейса.",
    line: "violet",
  },
  cli: {
    en: "CLI applications",
    ru: "CLI-приложения",
    descEn: "Declarative command-line parsing, subcommands, help generation, and interactive terminal prompts.",
    descRu: "Декларативный разбор аргументов командной строки, подкоманды, справка и интерактивные запросы в терминале.",
    line: "green",
  },
  rpc: {
    en: "Typed RPC",
    ru: "Типизированный RPC",
    descEn: "Typed remote procedures with schema codecs, groups, servers, and clients over HTTP, WebSocket, TCP, and stdio.",
    descRu: "Типизированные удалённые вызовы процедур с кодеками поверх HTTP, WebSocket, TCP и стандартных потоков.",
    line: "cobalt",
  },
  machine: {
    en: "State machines",
    ru: "Конечные автоматы",
    descEn: "Declarative state machines checked against formal specifications and model exploration.",
    descRu: "Декларативные конечные автоматы с проверкой спецификаций и исследованием состояний.",
    line: "violet",
  },
  process: {
    en: "Child processes",
    ru: "Дочерние процессы",
    descEn: "Spawning, piping, and managing child processes with bounded output draining and scoped lifecycles.",
    descRu: "Запуск дочерних процессов, каналы ввода-вывода, ограничение буферов и управление временем жизни через scope.",
    line: "green",
  },
  observability: {
    en: "Observability",
    ru: "Наблюдаемость",
    descEn: "OTLP trace/log/metric exporters, Prometheus endpoints, and developer tooling integration.",
    descRu: "Экспортёры трассировок, логов и метрик OTLP, эндпоинты Prometheus и интеграция с DevTools.",
    line: "coral",
  },
  js: {
    en: "JavaScript interop",
    ru: "Интероп с JavaScript",
    descEn: "Typed JavaScript arrays, ArrayBuffers, SharedArrayBuffers, error adapters, and host FFI helpers.",
    descRu: "Типизированные массивы и буферы JS, адаптеры ошибок и утилиты взаимодействия с хостом JavaScript.",
    line: "amber",
  },
  "vm-host": {
    en: "VM host services",
    ru: "Сервисы хоста VM",
    descEn: "Native host bindings for the Flick VM: windows, graphics, input devices, and SQLite.",
    descRu: "Нативные привязки хоста для Flick VM: окна, графика, устройства ввода и SQLite.",
    line: "green",
  },
  device: {
    en: "Embedded & devices",
    ru: "Устройства и периферия",
    descEn: "Hardware pins, sensors, serial buses, timers, and memory-mapped device abstractions.",
    descRu: "Аппаратные пины, датчики, последовательные шины, таймеры и абстракции для работы с памятью устройств.",
    line: "coral",
  },
  "plugin-sdk": {
    en: "Plugin SDK",
    ru: "SDK плагинов",
    descEn: "Authoring tools, AST cursors, quoting, diagnostics, and host bindings for Flick compiler plugins.",
    descRu: "Инструменты разработки плагинов компилятора Flick: курсоры AST, цитирование, диагностики и привязки.",
    line: "violet",
  },
};

export const STD_CATEGORIES = [
  {
    id: "prelude",
    en: "Prelude & Algebra",
    ru: "Прелюдия и алгебра",
    descEn: "Auto-imported helpers, monoids, ordering, equivalence, predicates, optics, generics, and stack-safe loops.",
    descRu: "Базовые хелперы, моноиды, порядок, эквивалентность, предикаты, оптики, дженерики и безопасные циклы.",
  },
  {
    id: "primitives",
    en: "Numbers, Booleans & Random",
    ru: "Числа, логика и случайность",
    descEn: "Booleans, signed and unsigned fixed-width integers, floats, arbitrary-precision BigInt/BigDecimal, byte sizes, and PRNG.",
    descRu: "Булевы значения, целые фиксированной ширины, числа с плавающей точкой, BigInt/BigDecimal, размеры в байтах и генераторы случайных чисел.",
  },
  {
    id: "text",
    en: "Text, Strings & Formatting",
    ru: "Текст, строки и форматирование",
    descEn: "UTF-16 string operations, regular expressions, safe Markdown rendering, formatting, and value inspection.",
    descRu: "Операции над строками, регулярные выражения, безопасный рендеринг Markdown и форматирование.",
  },
  {
    id: "collections",
    en: "Collections & Data Structures",
    ru: "Коллекции и структуры данных",
    descEn: "Lists, lazy sequences, non-empty lists, chunks, hash and ordered maps/sets, priority queues, tries, graphs, and consistent hash rings.",
    descRu: "Списки, ленивые последовательности, чанки, хеш- и упорядоченные таблицы/множества, очереди с приоритетом, префиксные деревья и графы.",
  },
  {
    id: "control",
    en: "Control, Errors, Effects & Layers",
    ru: "Поток, ошибки, эффекты и слои",
    descEn: "Option, Result, accumulating Validation, structured Failure/Cause, Effect combinators, contexts, dynamic layers, resources, and batched requests.",
    descRu: "Option, Result, Validation, причины отказов (Cause), комбинаторы эффектов, контексты, слои, ресурсы и батчинг запросов.",
  },
  {
    id: "concurrency",
    en: "Concurrency, Fibers & Atomics",
    ru: "Конкурентность, файберы и атомики",
    descEn: "Mutable references, atomics, queues, pub-sub, semaphores, latches, caches, pools, fiber supervision, and data-parallel execution.",
    descRu: "Ссылки, атомики, очереди, pub-sub, семафоры, барьеры, кеши, пулы, супервизия файберов и параллельные вычисления.",
  },
  {
    id: "stm",
    en: "Transactional Memory (STM)",
    ru: "Транзакционная память (STM)",
    descEn: "Composable atomic transactions over transactional references, queues, maps, sets, semaphores, and locks.",
    descRu: "Композируемые атомарные транзакции над ссылками, очередями, таблицами, множествами, семафорами и блокировками.",
  },
  {
    id: "memory",
    en: "Memory, Bytes, Buffers & Arrays",
    ru: "Память, байты, буферы и массивы",
    descEn: "Packed immutable byte sequences, arenas, stack and pooled buffers, memory layouts, mutable and linear owned arrays.",
    descRu: "Упакованные неизменяемые байты, арены, стековые и пуловые буферы, раскладка памяти и владеемые массивы.",
  },
  {
    id: "time",
    en: "Time & Scheduling",
    ru: "Время и расписания",
    descEn: "Monotonic and wall clocks, checked durations, UTC and zoned date-times, cron expressions, and retry/repeat schedules.",
    descRu: "Часы, безопасные длительности, даты и часовые пояса, cron-расписания и стратегии повторов.",
  },
  {
    id: "data",
    en: "Schema, Codecs, JSON & FLN",
    ru: "Схемы, кодеки, JSON и FLN",
    descEn: "Declarative schemas, bidirectional codecs, JSON/JSON Pointer/JSON Patch/JSON Schema, typed URL routes, and Flick Literal Notation (FLN).",
    descRu: "Декларативные схемы, двунаправленные кодеки, JSON/Pointer/Patch/Schema, типизированные маршруты URL и формат FLN.",
  },
  {
    id: "sql",
    en: "SQL & Databases",
    ru: "SQL и базы данных",
    descEn: "Typed SQL queries, composable scopes and orderings, PostgreSQL database service, and schema migrations.",
    descRu: "Типизированные SQL-запросы, скоупы, сортировки, сервис базы данных и миграции.",
  },
  {
    id: "crypto",
    en: "Cryptography & Security",
    ru: "Криптография и безопасность",
    descEn: "Web Crypto hashing, HMAC, PBKDF2 password hashing, UUID/ULID generation, HMAC-SHA256 JWTs, and redacted secrets.",
    descRu: "Хеширование, HMAC, PBKDF2 для паролей, UUID/ULID, токены JWT и скрытые значения (Redacted).",
  },
  {
    id: "platform",
    en: "Platform, Host, IO & Observability",
    ru: "Платформа, хост, ввод-вывод и логи",
    descEn: "Host services, filesystem, paths, networking, console/terminal, config providers, structured logging, metrics, and tracing.",
    descRu: "Сервисы хоста, файловая система, пути, сеть, консоль и терминал, конфигурация, логирование, метрики и трассировка.",
  },
  {
    id: "testing",
    en: "Testing & Property Checking",
    ru: "Тестирование и генераторы",
    descEn: "Unit, effect, virtual-clock, and property-based tests, fixtures, assertions, and arbitrary value generators.",
    descRu: "Модульные, эффектные, часовые и property-based тесты, фикстуры, проверки и генераторы данных.",
  },
  {
    id: "other",
    en: "Other Modules",
    ru: "Прочие модули",
    descEn: "Additional standard library modules.",
    descRu: "Дополнительные модули стандартной библиотеки.",
  },
];

const STD_MODULE_CATEGORY = new Map([
  // 1. Prelude & Algebra
  ["Std.Prelude", "prelude"],
  ["Std.Base", "prelude"],
  ["Monoids", "prelude"],
  ["Function", "prelude"],
  ["Combiner", "prelude"],
  ["Reducer", "prelude"],
  ["Ordering", "prelude"],
  ["Order", "prelude"],
  ["Equivalence", "prelude"],
  ["Hash", "prelude"],
  ["EqHash", "prelude"],
  ["Predicate", "prelude"],
  ["Filter", "prelude"],
  ["Optic", "prelude"],
  ["Generic", "prelude"],
  ["Open", "prelude"],
  ["Loop", "prelude"],
  ["Differ", "prelude"],
  // 2. Primitives & Numbers
  ["Bool", "primitives"],
  ["Int", "primitives"],
  ["Int8", "primitives"],
  ["Int16", "primitives"],
  ["Int32", "primitives"],
  ["Int64", "primitives"],
  ["UInt8", "primitives"],
  ["UInt16", "primitives"],
  ["UInt32", "primitives"],
  ["UInt64", "primitives"],
  ["Byte", "primitives"],
  ["Float", "primitives"],
  ["Float32", "primitives"],
  ["BigInt", "primitives"],
  ["BigDecimal", "primitives"],
  ["ByteSize", "primitives"],
  ["Random", "primitives"],
  // 3. Text
  ["String", "text"],
  ["RegExp", "text"],
  ["Markdown", "text"],
  ["Formatter", "text"],
  ["Inspectable", "text"],
  // 4. Collections
  ["Collections", "collections"],
  ["List", "collections"],
  ["NonEmpty", "collections"],
  ["Seq", "collections"],
  ["Chunk", "collections"],
  ["HashMap", "collections"],
  ["HashSet", "collections"],
  ["OrderedMap", "collections"],
  ["OrderedSet", "collections"],
  ["PriorityQueue", "collections"],
  ["Trie", "collections"],
  ["Graph", "collections"],
  ["HashRing", "collections"],
  // 5. Control, Errors, Effects & Layers
  ["Option", "control"],
  ["Result", "control"],
  ["Validation", "control"],
  ["Failure", "control"],
  ["RawCause", "control"],
  ["Cause", "control"],
  ["Effect", "control"],
  ["ExecutionPlan", "control"],
  ["Context", "control"],
  ["References", "control"],
  ["Layer.Trace", "control"],
  ["LayerMap", "control"],
  ["LayerRef", "control"],
  ["Resource", "control"],
  ["Request", "control"],
  ["RequestResolver", "control"],
  // 6. Concurrency
  ["Ref", "concurrency"],
  ["Atomic", "concurrency"],
  ["Atomic.Ordered", "concurrency"],
  ["Atomic.Progress", "concurrency"],
  ["AtomicRef", "concurrency"],
  ["SynchronizedRef", "concurrency"],
  ["SubscriptionRef", "concurrency"],
  ["Deferred", "concurrency"],
  ["Latch", "concurrency"],
  ["Semaphore", "concurrency"],
  ["PartitionedSemaphore", "concurrency"],
  ["Queue", "concurrency"],
  ["PubSub", "concurrency"],
  ["Cache", "concurrency"],
  ["ScopedCache", "concurrency"],
  ["ScopedRef", "concurrency"],
  ["RcRef", "concurrency"],
  ["RcMap", "concurrency"],
  ["Pool", "concurrency"],
  ["Scheduler", "concurrency"],
  ["FiberHandle", "concurrency"],
  ["FiberMap", "concurrency"],
  ["FiberSet", "concurrency"],
  ["Events", "concurrency"],
  ["Parallel", "concurrency"],
  // 7. STM
  ["Tx", "stm"],
  ["TxRef", "stm"],
  ["TxChunk", "stm"],
  ["TxDeferred", "stm"],
  ["TxHashMap", "stm"],
  ["TxHashSet", "stm"],
  ["TxPriorityQueue", "stm"],
  ["TxPubSub", "stm"],
  ["TxQueue", "stm"],
  ["TxReentrantLock", "stm"],
  ["TxSemaphore", "stm"],
  ["TxSubscriptionRef", "stm"],
  // 8. Memory & Bytes
  ["Bytes", "memory"],
  ["Buffer", "memory"],
  ["Buffer.Frame", "memory"],
  ["Buffer.Local", "memory"],
  ["Buffer.Range", "memory"],
  ["Buffer.Stack", "memory"],
  ["BufferPool", "memory"],
  ["Arena", "memory"],
  ["Static", "memory"],
  ["Memory.Layout", "memory"],
  ["Memory.Placement", "memory"],
  ["MutableArray", "memory"],
  ["OwnedArray", "memory"],
  // 9. Time & Scheduling
  ["Clock", "time"],
  ["Duration", "time"],
  ["DateTime", "time"],
  ["Cron", "time"],
  ["Schedule", "time"],
  // 10. Data, Schema, JSON & FLN
  ["Schema", "data"],
  ["Codec", "data"],
  ["Codec.Derive", "data"],
  ["Json", "data"],
  ["JsonPointer", "data"],
  ["JsonPatch", "data"],
  ["JsonSchema", "data"],
  ["Route", "data"],
  ["Fln", "data"],
  ["Fln.Codec", "data"],
  ["Fln.Entity", "data"],
  ["Fln.Lex", "data"],
  // 11. SQL & Databases
  ["Sql", "sql"],
  ["Sql.Order", "sql"],
  ["Sql.Scope", "sql"],
  ["Sql.Derive", "sql"],
  ["Sql.Derive.Ext", "sql"],
  ["Database", "sql"],
  ["Database.Migrate", "sql"],
  // 12. Crypto & Security
  ["Crypto", "crypto"],
  ["Jwt", "crypto"],
  ["Redacted", "crypto"],
  // 13. Platform, Host, IO & Observability
  ["App", "platform"],
  ["Host", "platform"],
  ["Platform", "platform"],
  ["PlatformError", "platform"],
  ["Runner.Node", "platform"],
  ["Runner.Browser", "platform"],
  ["File", "platform"],
  ["FileSystem", "platform"],
  ["Path", "platform"],
  ["Net", "platform"],
  ["Console", "platform"],
  ["Stdio", "platform"],
  ["Terminal", "platform"],
  ["ConfigProvider", "platform"],
  ["Log", "platform"],
  ["LogLevel", "platform"],
  ["Logger", "platform"],
  ["ErrorReporter", "platform"],
  ["Metric", "platform"],
  ["Tracer", "platform"],
  ["Version", "platform"],
  // 14. Testing
  ["Test", "testing"],
  ["Fixture", "testing"],
  ["Gen", "testing"],
  ["Check", "testing"],
  ["Checks", "testing"],
  ["Arbitrary", "testing"],
]);

/** Assigns a `std` module to one of the curated domain categories. */
export function assignStdCategory(moduleName) {
  const direct = STD_MODULE_CATEGORY.get(moduleName);
  if (direct) return direct;
  const root = moduleName.split(".")[0];
  return STD_MODULE_CATEGORY.get(root) ?? "other";
}

/** First plain-text summary sentence from a Markdown doc comment (<= 160 chars). */
export function summarizeDoc(doc) {
  if (!doc) return "";
  const lines = doc.split("\n");
  const para = [];
  let inFence = false;
  for (const raw of lines) {
    const line = raw.trim();
    if (line.startsWith("```")) {
      inFence = !inFence;
      continue;
    }
    if (inFence) continue;
    if (line === "") {
      if (para.length > 0) break;
      continue;
    }
    if (line.startsWith("#")) {
      if (para.length > 0) break;
      continue;
    }
    para.push(line);
  }
  const plain = para
    .join(" ")
    .replace(/\[([^\]]+)\]\([^)]+\)/g, "$1")
    .replace(/`([^`]+)`/g, "$1")
    .replace(/\*\*([^*]+)\*\*/g, "$1")
    .replace(/\*([^*]+)\*/g, "$1")
    .replace(/\s+/g, " ")
    .trim();
  if (plain.length <= 160) return plain;
  return `${plain.slice(0, 157).trimEnd()}…`;
}

/**
 * Computes deterministic, collision-free HTML anchor IDs for every exported
 * symbol inside `mod`. Preserves clean lowercase names (`map`, `option`,
 * `length`) when unique, prefixing `type-`/`class-`/`service-`/`val-` only
 * on collision with a reserved section ID or another item in the same module.
 */
export function computeModuleAnchors(mod) {
  const reserved = new Set(["_top", "overview", "types", "classes", "services", "values"]);
  const used = new Set(reserved);
  const anchors = {
    types: new Map(),
    classes: new Map(),
    services: new Map(),
    values: new Map(),
  };

  const slug = (name) => name.toLowerCase().replace(/[^a-z0-9_.-]+/g, "-");
  const claim = (prefix, name) => {
    const base = slug(name);
    if (!used.has(base)) {
      used.add(base);
      return base;
    }
    const prefixed = `${prefix}-${base}`;
    if (!used.has(prefixed)) {
      used.add(prefixed);
      return prefixed;
    }
    let n = 2;
    while (used.has(`${prefixed}-${n}`)) n += 1;
    const unique = `${prefixed}-${n}`;
    used.add(unique);
    return unique;
  };

  // Values claim plain slugs first so `#map` / `#length` stay canonical.
  for (const item of mod.values ?? []) anchors.values.set(item.name, claim("val", item.name));
  for (const item of mod.types ?? []) anchors.types.set(item.name, claim("type", item.name));
  for (const item of mod.classes ?? []) anchors.classes.set(item.name, claim("class", item.name));
  for (const item of mod.services ?? []) anchors.services.set(item.name, claim("service", item.name));

  return anchors;
}

/**
 * Builds the compact client-side search index (`api-search.json`) consumed by
 * `docs/src/widgets/ApiSearch.fl` and `api-search.ts`.
 */
export function buildSearchIndex(catalog) {
  const modules = [];
  const items = [];

  for (const mod of catalog.modules) {
    if (mod.hidden) continue;
    const cat = mod.package === "std" ? assignStdCategory(mod.name) : "";
    modules.push({
      n: mod.name,
      p: mod.package,
      c: cat,
      s: summarizeDoc(mod.doc),
    });
    const anchors = computeModuleAnchors(mod);
    const modRoute = mod.name.toLowerCase();

    for (const ty of mod.types ?? []) {
      if (ty.hidden) continue;
      items.push({
        m: mod.name,
        r: modRoute,
        p: mod.package,
        k: "t",
        n: ty.name,
        a: anchors.types.get(ty.name),
        t: ty.alias_body ? ty.alias_body.text : ty.kind.text,
        s: summarizeDoc(ty.doc),
      });
    }
    for (const cls of mod.classes ?? []) {
      if (cls.hidden) continue;
      items.push({
        m: mod.name,
        r: modRoute,
        p: mod.package,
        k: "c",
        n: cls.name,
        a: anchors.classes.get(cls.name),
        t: `class ${cls.name} ${(cls.params ?? []).join(" ")}`.trim(),
        s: summarizeDoc(cls.doc),
      });
    }
    for (const svc of mod.services ?? []) {
      if (svc.hidden) continue;
      items.push({
        m: mod.name,
        r: modRoute,
        p: mod.package,
        k: svc.effect ? "e" : "s",
        n: svc.name,
        a: anchors.services.get(svc.name),
        t: `${svc.effect ? "effect" : "service"} ${svc.name} ${(svc.params ?? []).join(" ")}`.trim(),
        s: summarizeDoc(svc.doc),
      });
    }
    for (const val of mod.values ?? []) {
      if (val.hidden) continue;
      items.push({
        m: mod.name,
        r: modRoute,
        p: mod.package,
        k: "v",
        n: val.name,
        a: anchors.values.get(val.name),
        t: val.signature.text,
        s: summarizeDoc(val.doc),
      });
    }
  }

  return { v: 1, m: modules, i: items };
}
