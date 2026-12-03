# Flick compiler plugin SDK

A Flick package can implement the `flick:plugin/plugin@0.6.0` component
world. Add the SDK to the plugin's `[dependencies]`, set
`[build] environment = "wasm/component"`, and select `world = "plugin"`
in `[target.wasm]`.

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

`Plugin.Source` maps WIT byte ranges to Flick strings, validates UTF-8
boundaries and constructs source diagnostics. `Plugin.Cursor` moves across
tokens using compiler-parsed hole spans. `Plugin.Quote` assigns node indices
in child-first order and retains the supplied origin for every node.
`Plugin.Bindings` contains the host operations and all records and variants
for this version of the world.

To regenerate the SDK's bindings from the checked-in WIT, run:

```sh
cargo run -p flick-wit -- flick-plugin/wit plugin Plugin.Bindings > packages/plugin-sdk/src/Plugin/Bindings.fl
```
