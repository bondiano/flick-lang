# Editor support

| Directory | What |
| - | - |
| `vscode/` | VS Code extension: TextMate grammar, language file icons, LSP client, Proof Goals view, and project REPL client |
| `tree-sitter-flick/` | Token-level tree-sitter grammar (brackets nest, everything else is flat) |
| `zed/` | Zed extension built on `tree-sitter-flick` with LSP launcher, `Flick (Dark)` / `Flick (Light)` icon themes, `/flick-repl` slash command, and REPL tasks |
| `emacs/` | Emacs package (`flick-repl.el`) connecting `*Flick: <project>*` comint buffers to the project REPL |

Both highlight lexically; precise highlighting (types vs constructors,
definitions) is meant to come from the language server's semantic tokens.

## VS Code

Requires VS Code 1.91.0 or later, matching `vscode-languageclient`.

The Release workflow builds `flick-<version>.vsix`, versioned with the
compiler, and attaches it to the release. Install that file:

```sh
code --install-extension flick-<version>.vsix
```

The VSIX holds `dist/extension.js`, the extension with its language client
bundled, so it needs no `node_modules` and no npm package.

To work on the extension, link the directory instead and install the client
from the workspace:

```sh
ln -s "$PWD/editors/vscode" ~/.vscode/extensions/flick
pnpm install --frozen-lockfile
```

Restart VS Code. To package by hand:
`node editors/vscode/scripts/package.mjs` (esbuild and `vsce` are pinned and
fetched by npx); `--out FILE` names the archive. It writes
`target/vsix/flick-<version>.vsix` and checks that the archive carries the
bundled client, the grammar and the version of `editors/vscode/package.json`.

## Zed

Zed builds the grammar from git, so `rev` in `zed/extension.toml` must name a
pushed commit that contains `editors/tree-sitter-flick` (or set `repository`
to `file:///path/to/flick-lang` while developing). Then run
`zed: install dev extension` and pick `editors/zed`.

After changing `grammar.js` or `src/scanner.c`, run `just tree-sitter`
(needs the `tree-sitter` CLI) and commit the regenerated `src/`.
The command also checks `test/highlight` assertions against Zed's
`highlights.scm`; parser corpus tests alone do not validate that query.
The `cli` clause words (`description`, `flag`, `arg`, …) still highlight as
plain variables: a keyword capture on the same identifier collides with the
generic identifier rule, so precise coloring belongs to the language server's
semantic tokens instead.

The `Release` workflow publishes `flick` archives for macOS, Linux and Windows
(aarch64 and x86_64) when a `v*` tag is pushed. The tag must match the versions
in `flick/Cargo.toml`, `zed/Cargo.toml` and `zed/extension.toml`: the extension
downloads that exact release, not the latest one.

Copy `editors/zed/tasks.json` into your Zed tasks configuration to open a
streaming project REPL terminal (`flick repl --connect --start`) and send the
phrase at cursor, selection, file, interrupt, or restart. The extension also
provides the `/flick-repl` slash command (`eval`, `status`, `interrupt`,
`restart`, `backend`).

The extension bundles `Flick (Dark)` and `Flick (Light)` icon themes
(`icon_themes/flick.json`) with icons for `.fl`, `.fln`, `flick.toml`,
`flick.lock`, and `.fvm` while falling back to `Zed (Default)` for all other
files and folders. Select them from `icon theme selector: toggle` or set
`"icon_theme": { "mode": "system", "light": "Flick (Light)", "dark": "Flick (Dark)" }`.

## Emacs

`editors/emacs/flick-repl.el` targets GNU Emacs 29.1+ using only built-in
libraries (`comint`, `json`, `project`, optional `treesit`). Load it and enable
`flick-repl-mode` in `.fl` buffers:

```elisp
(add-to-list 'load-path "/path/to/flick-lang/editors/emacs")
(require 'flick-repl)
```

It attaches to the project's `flick repl --listen` socket/TCP endpoint (found by
nearest `flick.toml`) or spawns `flick repl --listen stdio`, provides the
`*Flick: <project>*` comint buffer, shows backend and busy state in the mode
line, renders inline result overlays and exact buffer-line diagnostic overlays,
and binds `C-c C-z`, `C-c C-e`, `C-c C-n`, `C-c C-r`, `C-c C-b`, `C-c C-c`, and
`C-c C-k`. Run `just emacs` (or `FLICK_BIN=$PWD/target/e2e/flick just emacs`)
to byte-compile with warnings as errors into `target/emacs/` and run ERT tests.

## Language server

`flick lsp --stdio` serves diagnostics (errors and warnings, as `flick
check` reports them, when a document is opened, changed or saved), hover with the source type and the
`///` documentation of public and private values (including inferred locals
and the `ignore` keyword), generic type aliases and decoded `codec` fields,
definition, type definition, references, completion,
signature help, rename, quick fixes and refactors, document and workspace
symbols, semantic tokens, folding, inlay hints and formatting (see
`docs/src/content/docs/reference/editor.md`). Both editors format on save
with it: VS Code through the extension's defaults, Zed by its default
`format_on_save` with the language server as formatter.

- VS Code: `extension.js` starts it with `vscode-languageclient` (installed
  by `pnpm install` at the repository root, as a workspace package).
  `flick.path` names the executable.
- Zed: `src/lib.rs` uses an explicit `lsp.flick.binary.path`, then the
  worktree's `PATH`, otherwise a matching release, with an offline cache.
  See [local configuration](../docs/src/content/docs/reference/editor.md#zed).
  Zed builds the extension itself when installed as a dev extension;
  `just zed` checks that it compiles.

Hover on a resolved class method keeps its inferred type and the class member's
`///` documentation alongside the selected instance. Definition still opens the
implementation in that instance.
Hover on `..` inside `Type(..)` or `Class(..)` lists the imported or exported
constructors or methods, with their full signatures and available documentation.
Constructor patterns keep their signatures and available `///` documentation
even for private constructors; payload binders show their own inferred types.
Generated companions such as `Page.url` show their value type and purpose on
the member name, while definition still opens the owning type.

Built-in module definitions open as real read-only `.fl` files in both
editors. The server writes its embedded sources to a content-keyed system
temporary directory; no virtual-document provider is needed. Hover on a
module qualifier shows its `///` documentation. SQL blocks complete tables,
aliases, columns and parameters, with the same nullable types as the checker.
