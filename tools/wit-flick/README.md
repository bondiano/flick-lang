# Flick component bindings

Generate a module from a WIT file or package directory, selecting a world by name.
For example, from the repository root run

```sh
cargo run --locked -p flick-wit -- flick-plugin/wit plugin Plugin.Bindings
cargo run --locked -p flick-wit -- flick-backend/wit backend Backend.Bindings
```

To check both generated modules against their fixtures and verify Flick formatting, run

```sh
cargo test --locked -p flick-wit --test bindings
flick fmt --check packages/plugin-sdk/src/Plugin/Bindings.fl tests/backends/flick/src/Backend/Bindings.fl
```

The generated module contains the data types, callable guest imports, and a typed
`Exports` record. A guest implementation declares each export with the WIT name
in `@export`. World functions use their own name and interface functions use
`namespace:package/interface@version#function`. The library's symbol table
supplies those names, record labels, and variant constructors to the component
adapter.

WIT integer widths map to Flick's fixed-width types. A WIT `char` uses its
Unicode scalar value as a `UInt32`. Lists of octets use `Bytes.Bytes`; other
lists use `List`. WIT `result<ok, err>` becomes `Result err ok`. An absent
result or missing result-arm payload uses `Unit`. Component imports are
synchronous. In the compiler interface, deterministic queries have pure
signatures. The operations that request file, environment, and network access
carry distinct `ReadFile`, `Env`, and `Fetch` services.

Flick strings count UTF-16 code units. A plugin `span` names a half-open range
of UTF-8 bytes in the original source block. For example, the source character
`🌱` occupies four UTF-8 bytes and two UTF-16 code units. Compiler parsing
callbacks expect the byte offsets carried by the block's tokens.

For a Flick compiler plugin, add a dependency on the `plugin-sdk` package.
Implement each desired hook in an ordinary module using the types in
`Plugin.Bindings`. Generate the component entry module with the hook names
your project implements. For example, a plugin implementing only `expand`
and reading a file can generate a complete entry module with:

```sh
flick-wit --plugin-entry flick-plugin/wit plugin Sample.Entry Sample.Hooks expand=ReadFile > src/Sample/Entry.fl
```

The generated entry exports every function of the selected plugin world.
Unspecified hooks use `Plugin.Defaults`. A pure override is given by name.
Effects are spelled `hook=ReadFile+Env+Fetch`, listing the capabilities that
hook uses. The package must declare matching permissions and the caller must
grant the resources the plugin requests.

For instance-based plugins, `--plugin-class <wit-path> plugin` emits the
`Plugin.Author` SDK module. Regenerate an author's entry module with
`--plugin-class-entry <wit-path> plugin <entry-module> <instance-module>`.
The instance module exposes a value named `plugin`. A final argument such
as `ReadFile+Env` selects the instance's service row. The generated entry
exports every canonical WIT function, including versioned command names,
and dispatches each one to the corresponding class method on that value.

Both entry generators keep positional WIT exports and pack the five
`derive` arguments into a `Plugin.Requests.DeriveRequest`. The class entry
also packs the four arguments of `complete` and `hover` into a
`CompletionRequest` and a `HoverRequest` respectively. Standalone editor
hooks still receive the four positional arguments.
