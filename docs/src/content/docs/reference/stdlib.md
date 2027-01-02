---
title: "Standard library"
---

The standard library is Flick code over the runtime adapter (see [Higher-order functions and collection traversal](../../spec/04-higher-order/), [Schema and standard data types](../../spec/07-schema/), [Compiler CLI](../cli/)).
Its modules are organized into official source packages, which a project
declares in `[dependencies]` (see [Flick dependencies](../project/#flick-dependencies)).
A module imports one of their modules before it names it qualified
(`import Duration`, then `Duration.seconds`), or imports names from it like
from any module (`import File exposing (FileSystem, OpenError)`); naming one
without an import is `FLICK-R022`, whose safe fix adds the import. The modules
`Std.Prelude` exposes (`List`, `String`, `Option`, `Result`, `Int`, `Float` and
`Seq`) and the language's own (`Scope`, `Layer`, `Fiber`, `Exit`) need no
import, and the code a `deriving` or a block generates reaches the modules it
names without one. The Prelude is seen by every module without
qualification, and so are the names of `Std.Prelude` in a project that
declares `std`. A service or type of
a program shadows a built-in module of the same name for its operations:
with `service Log` declared, `Log.write` is the operation.

Signatures the specification gives are declared word for word;
`flick-core/tests/stdlib_signatures.rs` checks it.

[Generated package API](../../api/) is the complete, source-backed reference for every module in `core`, `std`, and the other official packages — with clickable signatures, typeclass instances, symbol/type-signature search, and verified examples from `flick doc --std`.

For `Js.Array`, `Js.Buffer`, `Js.Shared` and `JsError`, see [JavaScript interop](../ffi/).

## Language and `std`

The language package (`core`) is part of the compiler, and every module sees
it with no dependency: its [Prelude](../../api/prelude/) and the modules
[Instances](../../api/instances/), [Row](../../api/row/), [Symbol](../../api/symbol/),
[Services](../../api/services/), [Errors](../../api/errors/), [Record](../../api/record/),
[Enum](../../api/enum/), [TypeEq](../../api/typeeq/), [Numeric](../../api/numeric/),
[CallSite](../../api/callsite/), [Fail](../../api/fail/), [FuncRef](../../api/funcref/),
[Flick.Defect](../../api/flick.defect/), [Flick.Debug](../../api/flick.debug/),
[Flick.Seq](../../api/flick.seq/), [Local.Array](../../api/local.array/),
[Fiber](../../api/fiber/), [Scope](../../api/scope/), [Layer](../../api/layer/) and
[Exit](../../api/exit/). Everything else lives in an official package, `std`
among them: `List`, `String`, `Option`, `Result`, `Int`, `Float`, `Seq`,
`NonEmpty`, `Collections`, `Validation` and `Ref` too.

A project without `std` has the types and constructors of the Prelude, such as
`List`, `Option` and `Some`, but not `List.map` or `identity`: naming one is
`FLICK-R021`, whose fix declares `std`. Outside a project (standalone `.fl`
files and the REPL without a manifest), the host graph provides `core` plus
`std` and `Std.Prelude` alone; optional official packages (`stream`, `http`,
`ui`, `cli`, `rpc`, `machine`, `process`, `observability`, `js`, `vm-host`,
`device`, `plugin-sdk`) always require a project declaring them in
`[dependencies]`.

## Prelude

Every module sees [Prelude](../../api/prelude/) without an import:

| Name | What it is |
| - | - |
| `Eq`, `Ord`, `Hash`, `Show` | canonical equality, the total order, hashing, display |
| `Display` | text for a reader, what a hole `\{e}` of a string inserts: a `String` without quotes |
| `Functor`, `Applicative`, `Monad` | classes over `f : Type -> Type`: `map`, `pure` and `map2`, `flat_map` |
| `Alternative` | `nothing` and `or_else` |
| `from_result` | `Result (Errors e) a ->{; e} a` |
| `Failure`, `Exit`, `RawCause`, `CauseReport` | opaque outcomes |

## `Std.Prelude`

A project that declares `std` sees the names of [Std.Prelude](../../api/std.prelude/)
in every module without an import, unless the dependency says `prelude = false`.
The module [Std.Base](../../api/std.base/) declares them.

| Name | What it is |
| - | - |
| `Into` | `into`, a conversion that loses nothing to the type its place expects: `Int` to `Float` or `BigInt` |
| `Foldable`, `Traversable` | `fold` and `fold_map`, `traverse` |
| `Semigroup`, `Monoid` | `combine` and `empty` (`String`, `List a`, and the wrappers of [Monoids](../../api/monoids/)) |
| `identity` | the function that returns its argument |
| `bind`, `bind_eff` | sequencing for any monad, and for `Eff` with the rows joined |
| `parallel`, `parallel_all`, `parallel_results`, `parallel_exits`, `race_success`, `race_first`, `timeout`, `timeout_option`, `TimeoutError` | structured concurrency, see [runtime.md](../runtime/) |
| `field`, `optional_field`, `option_as_null`, `option_as_nullish`, `on_missing`, `ignore_extra_fields`, `FieldCodec` | the fields of a `codec` block (`field` and `on_missing` accept both pure and effectful codecs/factories) |

`Option`, `Result`, `List`, `Seq`, `NonEmpty`, `Chunk`, `NonEmptyChunk`,
`HashMap`, `HashSet`, `Trie`, `PriorityQueue`, `OrderedMap`, `OrderedSet`,
`Bytes` and `Eff r e` have instances of the classes above and of
[Collections](../../api/collections/) whose laws they satisfy; see
[collection type classes](../collections/) for the full hierarchy, laws,
instance matrix and complexity bounds.

## Modules

Browse the complete catalog by package and category in the
[API portal](../../api/) (or jump directly to
[core](../../api/packages/core/) and [std](../../api/packages/std/)).

| Area | Key modules |
| - | - |
| Language & type-level core | [Prelude](../../api/prelude/), [Row](../../api/row/), [Symbol](../../api/symbol/), [Record](../../api/record/), [Numeric](../../api/numeric/), [Enum](../../api/enum/), [TypeEq](../../api/typeeq/), [FuncRef](../../api/funcref/), [Scope](../../api/scope/), [Layer](../../api/layer/), [Fiber](../../api/fiber/), [Exit](../../api/exit/), [Local.Array](../../api/local.array/), [Flick.Defect](../../api/flick.defect/) |
| Prelude & algebra | [Std.Prelude](../../api/std.prelude/), [Monoids](../../api/monoids/), [Order](../../api/order/), [Equivalence](../../api/equivalence/), [EqHash](../../api/eqhash/), [Predicate](../../api/predicate/), [Optic](../../api/optic/), [Generic](../../api/generic/), [Loop](../../api/loop/) |
| Numbers & random | [Bool](../../api/bool/), [Int](../../api/int/), [Int8](../../api/int8/)…[UInt64](../../api/uint64/), [Float](../../api/float/), [Float32](../../api/float32/), [BigInt](../../api/bigint/), [BigDecimal](../../api/bigdecimal/), [ByteSize](../../api/bytesize/), [Random](../../api/random/) |
| Text & formatting | [String](../../api/string/), [RegExp](../../api/regexp/), [Markdown](../../api/markdown/), [Formatter](../../api/formatter/), [Inspectable](../../api/inspectable/) |
| Collections | [Collections](../../api/collections/), [List](../../api/list/), [NonEmpty](../../api/nonempty/), [Seq](../../api/seq/), [Chunk](../../api/chunk/), [HashMap](../../api/hashmap/), [HashSet](../../api/hashset/), [OrderedMap](../../api/orderedmap/), [OrderedSet](../../api/orderedset/), [PriorityQueue](../../api/priorityqueue/), [Trie](../../api/trie/), [Graph](../../api/graph/), [HashRing](../../api/hashring/) |
| Control, errors & effects | [Option](../../api/option/), [Result](../../api/result/), [Validation](../../api/validation/), [Failure](../../api/failure/), [Cause](../../api/cause/), [Effect](../../api/effect/), [ExecutionPlan](../../api/executionplan/), [Context](../../api/context/), [LayerMap](../../api/layermap/), [LayerRef](../../api/layerref/), [Resource](../../api/resource/), [Request](../../api/request/), [RequestResolver](../../api/requestresolver/) |
| Concurrency, fibers & STM | [Ref](../../api/ref/), [Atomic](../../api/atomic/), [SynchronizedRef](../../api/synchronizedref/), [SubscriptionRef](../../api/subscriptionref/), [Deferred](../../api/deferred/), [Latch](../../api/latch/), [Semaphore](../../api/semaphore/), [Queue](../../api/queue/), [PubSub](../../api/pubsub/), [Cache](../../api/cache/), [Pool](../../api/pool/), [FiberHandle](../../api/fiberhandle/), [FiberMap](../../api/fibermap/), [Parallel](../../api/parallel/), [Tx](../../api/tx/) (`Tx*`) |
| Memory, bytes & buffers | [Bytes](../../api/bytes/), [Buffer](../../api/buffer/), [Buffer.Local](../../api/buffer.local/), [Buffer.Stack](../../api/buffer.stack/), [BufferPool](../../api/bufferpool/), [Arena](../../api/arena/), [OwnedArray](../../api/ownedarray/), [MutableArray](../../api/mutablearray/) |
| Time & scheduling | [Clock](../../api/clock/), [Duration](../../api/duration/), [DateTime](../../api/datetime/), [Cron](../../api/cron/), [Schedule](../../api/schedule/) |
| Schema, codecs, JSON, FLN & SQL | [Schema](../../api/schema/), [Codec](../../api/codec/), [Json](../../api/json/), [JsonPointer](../../api/jsonpointer/), [JsonPatch](../../api/jsonpatch/), [JsonSchema](../../api/jsonschema/), [Route](../../api/route/), [Fln](../../api/fln/), [Sql](../../api/sql/), [Database](../../api/database/), [Database.Migrate](../../api/database.migrate/) |
| Crypto & security | [Crypto](../../api/crypto/), [Jwt](../../api/jwt/), [Redacted](../../api/redacted/) |
| Platform, host, IO & observability | [Host](../../api/host/), [Platform](../../api/platform/), [File](../../api/file/), [FileSystem](../../api/filesystem/), [Path](../../api/path/), [Net](../../api/net/), [Console](../../api/console/), [Terminal](../../api/terminal/), [ConfigProvider](../../api/configprovider/), [Log](../../api/log/), [Logger](../../api/logger/), [Metric](../../api/metric/), [Tracer](../../api/tracer/) |
| Testing | [Test](../../api/test/), [Fixture](../../api/fixture/), [Gen](../../api/gen/), [Check](../../api/check/), [Arbitrary](../../api/arbitrary/) |
| Optional official packages | [stream](../../api/packages/stream/), [http](../../api/packages/http/), [ui](../../api/packages/ui/), [cli](../../api/packages/cli/), [rpc](../../api/packages/rpc/), [machine](../../api/packages/machine/), [process](../../api/packages/process/), [observability](../../api/packages/observability/), [js](../../api/packages/js/), [vm-host](../../api/packages/vm-host/), [device](../../api/packages/device/), [plugin-sdk](../../api/packages/plugin-sdk/) |

Module-specific details — such as `List.group_on`, type-level `Row`/`Symbol`
functions, `BigDecimal` rounding modes, `Bytes` slice storage, `Crypto`
password hashing, and `Jwt` verification — live directly in each module's
[API page](../../api/). Every export of the pinned Effect runtime is wrapped
or decided in a manifest that a linter checks; see
[Effect coverage](../runtime/#effect-coverage).

## Hash collections

A [HashSet](../../api/hashset/) (`HashSet w a`) or [HashMap](../../api/hashmap/)
(`HashMap w k v`) keeps the witness of equality and hashing it was made with,
and its identity `w` is part of the type. `HashSet.empty` uses the canonical
instances (`w` is `EqHash.Canonical`); `EqHash.with eq hash body` (in
[EqHash](../../api/eqhash/)) makes a witness of a fresh identity and passes it
to `body`, which cannot return anything mentioning it. `HashMap.from_seq` and
`HashSet.from_seq` consume a finite sequence once without building a temporary
list, and `to_seq` returns a lazy, restartable traversal as a source of `for`.
Insertion and lookup use the set's own witness, and `HashSet.union` of sets of
two witnesses is a type error: `HashSet.rehash witness set` moves a set to
another witness first.

```flick
import EqHash
import HashSet

case_blind : Int
let case_blind =
  EqHash.with
    (fun a b -> String.to_lower a == String.to_lower b)
    (fun s -> hash (String.to_lower s))
    (fun witness -> HashSet.size (HashSet.insert "ADA" (HashSet.insert "ada" (HashSet.with witness))))
```

## Child processes

A process's `stdout` and `stderr` are pipes (see
[ChildProcess](../../api/childprocess/) in the `process` package). Both targets
bound unread buffering and drain unread output on `wait` and `exit_code`:

| | JS target (Node) | Go target |
| - | - | - |
| before `wait` / reading | Node pauses the stream once the pipe buffer (~64 KiB) fills | `outputQueue` buffers up to 64 KiB per stream, then pauses the writer |
| on `wait` / `exit_code` | concurrently drains `stdout` and `stderr` and returns exit code without deadlocking | discards queued/incoming output (`drain()`) and returns exit code in bounded memory |

Cases:

```flick
import Host
import PlatformError
import ChildProcess

// a. spawn, then only wait: 1 MiB nobody reads
waits : Unit ->{Host.Process, Async; PlatformError.PlatformError} Int
let waits () = scope {
  let p = ChildProcess.spawn (ChildProcess.make "sh" ["-c", "head -c 1048576 /dev/zero"])
  ChildProcess.wait p // JS: 0; Go: 0 (drains unread output)
}

// b. exit_code of a command with much output: the same
chatty : Unit ->{Host.Process, Async; PlatformError.PlatformError} Int
let chatty () =
  ChildProcess.exit_code (ChildProcess.make "sh" ["-c", "head -c 1048576 /dev/zero"]) // JS: 0; Go: 0

// c. endless output nobody reads, e.g. `yes`: bounded to ~64 KiB before `wait`;
//    during `wait`, both targets drain output in bounded memory until `kill` or scope close
```

Read what a child writes (`stdout`, `stderr`, `string`, `lines`), or let it
write to the program's own streams with `inherit_output`; both targets behave
alike. On rt these bounds are the runtime's own: `ChildProcess` needs no
adapter, and the JS target column above is rt's behavior. This is pinned by
`tests/run/stdlib/process/wait_large_output.fl` and
`TestChildProcessUnreadOutputDoesNotBlock` in `runtime-go/flickrt/process_test.go`.

## Tests

A module of the test root exports `tests : List Test.Test`, which `suite`
and `test` blocks declare (see [testing](../testing/)), or which it builds
by hand with [Test](../../api/test/), [Fixture](../../api/fixture/), and
[Gen](../../api/gen/):

```flick
module Test.Text exposing (tests)

import Test
import Gen

tests : List Test.Test
let tests =
  [
    Test.test "trims" (fun () -> Test.equal "a" (String.trim " a ")),
    Test.effect_test "reads" (task { Test.check (Test.equal 1 1) }),
    Test.property "reverse twice" (Gen.list 10 (Gen.int 0 9)) (fun xs ->
      Test.equal xs (List.reverse (List.reverse xs))),
    Test.group "numbers" [Test.test "adds" (fun () -> Test.equal 2 (1 + 1))],
  ]
```

See [Test](../../api/test/) for the full list of constructors (`test`,
`effect_test`, `clock_test`, `property`, `expect` matchers, hooks, fixtures,
`suite`, and `it`). A suite of end-to-end tests starts shared services once in
a layer and sends requests to the server's own router with `HttpApi.Inject.call`
(see [HttpApi](../http-api/#clients-and-documents)):

```flick
# import Conduit.Api as Api
# import Conduit.Server.App as Server
# import Conduit.Server.Postgres as Postgres
# import Conduit.Server.ApiTest exposing (send, at, ada)
# import Crypto
# import Test
#
# let example = task {
let services = Layer.merge Postgres.layer (Layer.merge (Server.keys "test") Crypto.system)

tests : List Test.Test
let tests = [
  Test.suite "the API" services [
    Test.it "signing up answers a token" (task {
      let user = (send (at None () { user = ada }) Api.Public.endpoints.register).user
      Test.check (Test.is_true "a token" (user.token != ""))
    }),
  ],
]
# ()
# }
```

`examples/conduit/server/test` runs the RealWorld API this way, its
PostgreSQL started from Flick with `ChildProcess`.

`flick test` builds the project with its test root into `.flick/test/` and
runs every test; the full name of a test is `Module > group > name`.

| Option | Meaning |
| - | - |
| `--filter <text>` | only tests whose full name contains `text` |
| `--jobs <n>` | at most `n` tests at a time, `1` by default |
| `--seed <n>` | the seed of the generators; a failed run prints the one it used |
| `--reporter human\|json` | lines per test and a summary, or one JSON object |
| `--watch` | run again when a file of the project changes |
| `--target js\|go` | run on Node or as one Go executable, `.flick/test/flick-test`; by default by `build.target` |

Each result is `passed` or `failed` with its declaration place (`Module:line`,
captured via `CallSite` on `Test.test`, `Test.effect_test`, `Test.clock_test`,
`Test.property` and `Test.it`, printed under the failure in human output and
included as `"place"` in `--reporter json`) and what failed: `assertion`,
`failure` (a typed error), `defect`, `cleanup` (the test's scope did not close
cleanly; a test whose body passed fails too) or `interrupted`. The exit code
is `0` when every test passed, `1` otherwise. SIGINT interrupts the running
tests, and every one of them closes its scope before the runner exits; under
`--watch` a change stops the run the same way (the watcher closes the
runner's stdin, so it works on every platform) and starts the next run only
after that.
