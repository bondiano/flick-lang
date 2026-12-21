# Flick compiler plugin SDK

A Flick package can implement the `flick:plugin/plugin@0.7.0` component
world. Add the SDK to the plugin's `[dependencies]`, set
`[build] environment = "wasm/component"`, and select `world = "plugin"`
in `[target.wasm]`.

The plugin world requires five positional parameters for the generated
`derive` export. Give just that export a higher limit in `flick.toml`,
using the entry module's full name. All other functions keep the default
limit of four.

```toml
[lint.max-params-by-function]
"Hello.Entry.derive" = 5
```

The hook module below replaces every expansion with a string literal whose
source origin covers the original block.

```flick
module Hello.Hooks exposing (expand)

import Bytes
import Plugin.Bindings as B
import Plugin.Quote as Quote
import Plugin.Source as Source

expand : B.Block -> Bytes.Bytes -> Result (List B.Diagnostic) B.Arena
let expand block _ =
  Ok (Quote.finish (Quote.text (Source.whole block) "hello" Quote.empty))
```

Generate the export module in the plugin's source directory. From a Flick
checkout, with the plugin project as `$plugin`, run:

```sh
mkdir -p "$plugin/src/Hello"
cargo run -p flick-wit -- --plugin-entry flick-plugin/wit plugin Hello.Entry Hello.Hooks expand > "$plugin/src/Hello/Entry.fl"
```

This module delegates `expand` to `Hello.Hooks`. It exports the remaining
hooks using `Plugin.Defaults`. Select further overrides by appending their
hook names. A hook that calls `B.compiler_read_file` declares the
`B.ReadFile` effect and uses `expand=ReadFile` in this command. File,
environment and network access require both author declarations and caller
grants.

The generated entry passes a single `Plugin.Requests.DeriveRequest` to
the `derive` hook. Its fields are `target`, `class_name`, `args`,
`module_types` and `state`. Regenerate the entry when migrating a plugin
that used five positional arguments.

`Plugin.Source.checked_span` validates both UTF-8 boundaries and returns an
opaque `Span`. Use `span_text` for the selected Flick string and `to_wit`
for the byte offsets a diagnostic or quoted node needs. `Plugin.Cursor` moves across
tokens using compiler-parsed hole spans. `Plugin.Quote` assigns node indices
in child-first order and retains the supplied origin for every node.
`Plugin.Bindings` contains the host operations and all records and variants
for this version of the world.

`Plugin.Quote.binding` takes the span, a `BindingSpec` record with `name`,
`params`, `annotation` and `value`, then the builder. For an IR walk, pass
`Plugin.Ir.fold_bodies` a `BodyScope` record with `snapshot`, `module_` and
`instances`, followed by the visitor and its initial state. Set `instances`
to `true` to include instance methods.

To regenerate the SDK's bindings from the checked-in WIT, run:

```sh
cargo run -p flick-wit -- flick-plugin/wit plugin Plugin.Bindings > packages/plugin-sdk/src/Plugin/Bindings.fl
```

## Implementing the hook class

`Plugin.Author.CompilerPlugin` provides a default method for each of the
24 plugin and command exports. Define a type for the plugin, expose a value
named `plugin`, and override the methods that describe its behavior. Each
method receives the instance as its first argument. For instance:

```flick
module Hello.Guest exposing (Greeting, plugin)

import Plugin.Author exposing (CompilerPlugin, Instance(..))
import Plugin.Quote as Quote
import Plugin.Source as Source

type Greeting = Greeting

plugin : Instance Greeting {}
let plugin = Instance Greeting

instance CompilerPlugin Greeting {} =
  let expand _ block _ =
    Ok (Quote.finish (Quote.text (Source.whole block) "hello from Flick" Quote.empty))
```

Generate entry points that dispatch to the instance, then compile the
[executable sample](examples/hello/src/Hello/Guest.fl):

```sh
cargo run -p flick-wit -- --plugin-class-entry flick-plugin/wit plugin Hello.Entry Hello.Guest > packages/plugin-sdk/examples/hello/src/Hello/Entry.fl
flick --offline --project packages/plugin-sdk/examples/hello build
```

The `complete`, `hover` and `derive` methods take the instance and a request
record from `Plugin.Requests`. A `CompletionRequest` has `block`, `state`,
`offset` and `member`. A `HoverRequest` has `facts` in place of `member`.
The `derive` method takes the same `DeriveRequest` as a standalone hook.

The instance's service row covers all its methods. `{}` gives synchronous
hooks with no service requirements. An instance using file and environment
access declares `instance CompilerPlugin MyPlugin {ReadFile, Env}` and
imports the two service names from `Plugin.Bindings`. The value named
`plugin` has the matching type `Instance MyPlugin {ReadFile, Env}`. Supply `ReadFile+Env`
as the final argument to `--plugin-class-entry` and declare both permissions
in the author package. The resulting component uses the same WIT world and
host grants as a plugin with explicit exported functions.
