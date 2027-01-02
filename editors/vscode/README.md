# Flick for VS Code

Flick language support: a TextMate grammar for highlighting, and a client of
`flick lsp --stdio` for diagnostics, hover, navigation, completion, rename,
quick fixes, formatting, symbols, semantic tokens, folding and inlay hints.
The Explorer's [Proof Goals view](https://github.com/bondiano/flick-lang/blob/main/docs/src/content/docs/reference/editor.md#proof-goals)
follows the cursor in Flick proofs.

## Requirements

- VS Code 1.91.0 or later.
- The `flick` executable, either on `PATH` or named by `flick.path`. The
  extension starts it as `flick lsp --stdio`; `flick doctor` checks the
  toolchain.

## Install

Download `flick-<version>.vsix` from the
[releases](https://github.com/bondiano/flick-lang/releases) of the matching
Flick version, then:

```sh
code --install-extension flick-<version>.vsix
```

The VSIX contains the language client bundled with the extension, so it needs
no `node_modules` and no other npm package.

## Settings

| Setting | Default | What |
| - | - | - |
| `flick.path` | `flick` | the executable that serves `flick lsp --stdio` |
| `flick.trace.server` | `off` | traces communication between VS Code and the language server (`off`, `messages`, `verbose`) |

## Commands

- **Flick: Restart Language Server** (`flick.restartServer`) restarts the language server process.
- **Flick: Show Language Server Output** (`flick.showOutput`) opens the Flick output channel.
- **Flick: Find Proof** (`flick.searchProof`) previews checked proof terms for the goal at the cursor. Select a term to insert it.
- **Flick: Show Statechart** (`flick.showStatechart`) draws the [state machines](https://github.com/bondiano/flick-lang/blob/main/docs/src/content/docs/reference/machine.md#the-chart-of-a-machine) of the active file beside the editor, runs one by hand, and goes through a counterexample or a recorded run.
- **Flick: Open Result in Statechart** (`flick.openResult`) opens what `flick spec verify` or `flick spec trace` wrote, the active JSON file or one that you pick, [on the chart of its machine](https://github.com/bondiano/flick-lang/blob/main/docs/src/content/docs/reference/machine-spec.md#opening-what-was-found-on-the-chart) at the first condition that does not hold. It is also in the menu of an `evidence.json`.
- **Flick: Start REPL** (`flick.repl.start`) attaches to the project's running `flick repl --listen` server or spawns `flick repl --listen stdio`.
- **Flick: Send Phrase** (`flick.repl.sendPhrase`, `Shift+Enter`) sends the enclosing top-level declaration or expression at the cursor and shows the result inline and in the **Flick REPL** output channel.
- **Flick: Send Selection** (`flick.repl.sendSelection`) evaluates the active selection (or phrase at cursor when empty).
- **Flick: Send File** (`flick.repl.sendFile`) evaluates all top-level declarations and bare expressions in the file.
- **Flick: Interrupt** (`flick.repl.interrupt`) interrupts an active REPL evaluation without stopping the session.
- **Flick: Restart** (`flick.repl.restart`) restarts the REPL session, restoring declarations and clearing stale inline results and diagnostics.

Files ending in `.fl` and `.fln` are recognized as Flick and Flick Notation,
carry light and dark file icons, use spaces-only indentation, and are formatted
by the server on save.

## Development

The extension directory is a workspace package of the Flick repository:

```sh
ln -s "$PWD/editors/vscode" ~/.vscode/extensions/flick
pnpm install --frozen-lockfile   # the language client
```

Restart VS Code. The page of the statechart is a Flick program. Build it with
`node editors/vscode/scripts/bundle.mjs --page`, after `pnpm -C runtime build`
and with `FLICK_BIN` set to a `flick` of this checkout or one on `PATH`.

To package: `node editors/vscode/scripts/package.mjs`, which needs the same,
bundles `dist/extension.js`, runs the pinned `vsce` and checks the archive.
