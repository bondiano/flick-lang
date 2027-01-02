---
title: "Portable UI and rendering contract"
description: "Design for per-component MVU, stores as services, compiled templates, the host interface, and native metadata."
---

**The portable MVU core and web hosts are implemented.** The [UI guide](../../reference/ui/) documents the public API. [flick-ui](https://github.com/bondiano/flick-ui) contains the reference implementation and cross-backend tests. This contract also describes future optimizations and native targets.

## Components and messages

A `Ui.Core.Program model msg view cmd` has a name, an initial model, an `update` and a `view`. Each instance owns its model. Children receive props and send outputs through a mapping supplied by the parent. The instance scope owns its commands, subscriptions and services.

- **Update.** The pure function `model -> msg -> Ui.Core.Next model cmd` returns `stay`, `with_cmd` or `with_cmds`. The host starts effects after committing the view.
- **Events.** `Ui.Node.on_click` takes a message. `Ui.Node.on_input` maps an input snapshot to a message. Building the tree leaves the model unchanged.
- **Commands.** Policies apply per instance and command name. `Exhaust` ignores a start while busy, `Latest` cancels the previous run, `Queue n` bounds the queue and `Concurrent n` bounds active runs.
- **Subscriptions.** The host stops removed keys, starts new keys and keeps sources whose keys remain. Values from these sources enter the log as messages.

## Stores and services

A `Ui.Store.Definition model msg` has a name, an initial model and a pure `model -> msg -> model` reducer. The host calls `Ui.Store.create` for the lifetime of a root, child, route or request. `with_provider` supplies the `Read` and `Write` services. After `close`, reads yield `None`, dispatch returns `false` and the release callback has run exactly once.

The [router](../../reference/route/) receives addresses from a subscription and emits browser history commands. For [forms](../../reference/form/), `deriving Schema, Form` generates field descriptors and typed record validation. `Ui.Form` uses that specification for the model, messages, updates and submission. Both modules work without a server framework.

## Views

A view returns a tree of portable elements. The core vocabulary is what every host supports: `text`, `button`, `input`, `stack`, `row`, `list`, `image`, `link`, `scroll`, and `keyed`. HTML tags, raw attributes and explicitly trusted HTML belong to a `Web` capability module. A native profile or the terminal host reports a reachable `Web` construct at its use site. The tree still distinguishes escaped text, safe URLs and trusted HTML.

Layout and style are typed props: direction, gap, padding, alignment, and color and size tokens. Each host maps them: the DOM to CSS variables and classes, the terminal to box properties, SwiftUI to modifiers, and Compose to `Modifier`. A `class` string or a stylesheet is a `Web` feature. A constraint solver can later supply layout through the same props. [Constraint systems #386](https://github.com/bondiano/flick-lang/issues/386)

**Current renderer.** The markup plugin expands `ui {}` into Flick expressions. The DOM host projects a complete view after each batch, reuses keyed nodes and updates the changed text, attributes and children. Event bindings become active when the patch commits.

**Future optimization.** Static templates with dynamic holes could skip expressions whose input paths have not changed. For every model, store and props value, the result must match a fresh render of the complete view.

## Host interface

The following operations describe the host contract. Each renderer maps them to its platform.

```text
Host<Node>
  createElement(ElementKind) -> Node
  createText(String) -> Node
  setText(Node, String)
  setAttr(Node, Name, Option<String>)
  setProp(Node, Name, Value)
  insertBefore(parent: Node, node: Node, ref: Option<Node>)
  remove(Node)
  setEvents(Node, List<RenderBinding>, EventSink)
  commit()                                   // once per flush and after mount
  supports: ElementKinds, Events, Capabilities
  // optional
  clone(Template) -> Node                    // e.g. a cloned <template> on the DOM
  adopt(Node, Template) -> Adoption          // hydration: reuse existing nodes

RenderBinding = { id: BindingId, event: EventKind<S> }
EventSink.dispatch(BindingId, S) -> AllowDefault | PreventDefault
```

The host owns its handles and listeners. A binding stores its handler as data. The host calls `dispatch` for the innermost element with a handler for the event. The host copies the typed snapshot while its callback is valid. Dispatch evaluates a pure `prevent_default` predicate synchronously and returns its decision before the callback returns. A revoked sink or an inactive binding sends no message and returns `AllowDefault`. A host releases what it acquired on unmount and rolls back a failed attach, including on error paths.

The imperative hosts are the DOM, the server HTML writer, the in-memory test host and the terminal. SwiftUI and Compose do not implement this interface. They consume the checked facts below and generate their own views.

## Identity, ownership, and close

- **Identity.** Siblings match within the same parent and slot. A keyed node matches by explicit key and element kind or component declaration. An unkeyed node matches by position and kind. An instance's path is the chain of component names and keys from the root, `Name[key]`. A second unkeyed child of the same component at one position is a render error for that update. Changing props or reordering keyed siblings keeps their instances and Models. Changing the kind, key or parent, or removing the node, ends the instance, and reinsertion starts a new one with `init`.
- **Delivery.** Messages to one instance are applied in the order they were sent, one `update` at a time. After a batch of updates, the runtime applies the changed holes in one flush, parents before children, and then calls `commit`. A child whose props are unchanged keeps its holes.
- **Ownership.** Each instance owns its Model, its subscriptions, its command runs and the stores it provides. Commands that started remain with their instance. Closing the instance interrupts and joins them before its scope releases resources.
- **Close.** Closing a root first stops dispatch and rejects further flushes. It detaches stream observers and asks the host to unmount. Then it closes the instances from the leaves up: subscriptions, queued messages, command runs, then provided stores. It waits for tasks and supervisors before the enclosing scope releases resources. Close is idempotent, and a cleanup failure does not skip later releases. A partial mount follows the same order for the resources that exist.

## Server rendering and hydration

The server renders the view of the root model to escaped HTML. A request owns its data loads and stream. Event handlers, browser subscriptions and mount commands start on the client.

The **snapshot** contains a version, root identifier, application name and the state encoded by the application’s model schema. Include any store data or query results needed for hydration in that model. A streamed response sends the snapshot before the markup that uses it. Automatic collection of per-instance models, stores and query caches is a future extension.

The client validates the snapshot before its first render. Hydration walks the server nodes with `adopt` and compares them with the projected tree. A host that opts into markup-only hydration uses its supplied initial model.

| Result | Root behavior |
| - | - |
| The host adopts the server nodes | Commit one live attachment. Keep supported pre-boot input, focus and selection, and let the DOM host move that input into the Model through messages. |
| The structure mismatches and the snapshot is valid | Report the root and reason. The host releases what the failed attach acquired. The root makes one fresh mount in the same container with the already applied Models. Browser state that lived only in the replaced nodes is reset. |
| The snapshot is invalid or belongs to another root | A snapshot targeted at this root with an incompatible entry is reported, and none of its entries is applied. The root mounts fresh with `init`. A snapshot addressed to another root stays with its owner. |
| The host fails, or the one fresh mount fails | Report the failure through the root's error channel, release the acquired resources, and end the root. |

A remount ends the original stream delivery, including when the first attachment never became live. Later chunks of the abandoned stream are ignored. The root validates each live state chunk as a unit. An incompatible chunk is reported, applies no entries, and ends that stream. The tree keeps its last committed state, and unresolved loads restart from the client. Recovery never applies a snapshot twice and never dispatches an event from an abandoned attachment.

## Message log and tooling

The runtime writes one log per root. An entry records the instance path, the message and its source (a handler, a command result, a subscription or a store), the commands it started, and when each run ended and how. Models are not copied into entries. A Model at an entry is recomputed by folding `update` over the log from the last snapshot.

- **Story tests** run against the in-memory test host. A test gives a Model, sends a message, expects the commands that `update` returned, and resolves a command with the message its result would produce. No effect runs. Scene tests add the view: they find elements by role or label, click or type, and check text. Play tests run real commands on a test clock.
- **Replay.** A recorded session is a test fixture. Replaying it on the test host checks that the same messages give the same Models and commands.
- **Devtools.** `flick dev` shows the log, the causal chain of a message, each instance's Model, props and store reads at any entry, and time travel that paints the page at an entry and returns to the live state.
- **MCP.** The dev server exposes the log to agents on loopback only: list sessions, instances and entries, get an entry or its chain, get or diff the state at an entry, show an entry, resume, get the JSON Schema of an instance's messages, wait for command runs, and dispatch messages. The message schema is derived from the type. Dispatch is off unless enabled.

## Checked facts for native targets

Collect these facts after expansion and type checking, while marks, types and source ranges are available. A native consumer sees them before UI calls become generic IR. A target profile decides support from them and reports an unsupported construct at its use site. [Checked call facts](https://github.com/bondiano/flick-lang/blob/main/flick-plugin/src/facts.rs) · [Backend projection contract](https://github.com/bondiano/flick-lang/blob/main/docs/backends/contract.md)

| Checked fact | SwiftUI consumer | Compose consumer |
| - | - | - |
| Component declaration ID, props and slot types, element kinds, keys | A `View` per component, `ForEach` with stable IDs | A `@Composable` per component, `key` in lazy lists |
| Model and Msg types, the `update` function | An `@Observable` model owned by the native core, messages as Swift enums | A state holder owned by the native core, messages as sealed classes |
| Template holes and their read paths | Property reads that SwiftUI observation tracks | State reads that recomposition tracks |
| Commands with their rows and policies, subscriptions | Run in the Flick core; the bridge never runs them | Run in the Flick core; the bridge never runs them |
| Store declarations, provide points, read effects | Environment values scoped to the subtree | `CompositionLocal` scoped to the subtree |
| Style props and tokens, capability tags, model version, source ranges | Modifiers; profile check | `Modifier`; profile check |

The bridge carries **messages in and snapshots out**. The native view sends a message value across the ABI. The Flick core applies `update`, runs commands, and publishes a versioned snapshot of the changed paths. SwiftUI calls the core through a Swift ABI on the main actor. Compose calls it through JNI. Neither side keeps an independently mutable copy of the Model. A web capability or an HTML tag is rejected by these profiles at its source location. The versioned checker projection in `BuildRequest` is a candidate transport. [Native metadata #496](https://github.com/bondiano/flick-lang/issues/496) · [Apple bridge #498](https://github.com/bondiano/flick-lang/issues/498)

### Mobile VM embedding profile

The first implementation uses a native static library built with `dist-mobile`. The [C interface](https://github.com/bondiano/flick-lang/blob/main/vm/c/include/flick_ui.h) is version 1. Its module exports three pure functions. `init` constructs the model, `dispatch` applies a UTF-8 message and `snapshot` serializes the result to JSON. A failed update or serialization leaves the previous snapshot readable. Copy the borrowed bytes before the next mutation. Keep the handle on its creating thread, close it on teardown and free it once. A host schedules a cancellable provider only after the core publishes a request and sends completion back as a message with the same token.

Run `just vm-embed` to test the C contract, including invalid versions, failed renders and handle counts. The [mobile examples](https://github.com/bondiano/flick-ui/tree/main/targets) use the same schema with SwiftUI and Compose. Their initial profile covers a counter, keyed editable rows, conditional navigation and latest-request cancellation. This profile executes a mobile VM image. LLVM AOT, device signing, arbitrary HTML, custom stores and style adapters are outside its scope.

## Hosts and backends

The UI core is written in Flick over the kernel, and only host operations are foreign code. The same loop, commands, stores and templates therefore run on each backend.

| Backend | Hosts in the first milestone |
| - | - |
| JS | DOM, server HTML with streaming and hydration, terminal |
| VM | In-memory test host for Story, Scene and replay; the REPL |
| Go | Server HTML |
| Swift, Kotlin | Generated SwiftUI and Compose views over the native core, from the checked facts |

A headless kit in the UI package provides keyboard, focus and ARIA behavior for select and listbox, tabs, field and form, dialog, menu, popover, combobox, toast, tooltip, checkbox, radio and switch. The author supplies the markup and the style.

## Acceptance examples

| Example | Expected observations |
| - | - |
| **Counter.** Mount a label and a button whose click sends `Increment`. Click once. | The label goes from `0` to `1`. Building the tree sends no message. Mount registers one binding, the flush touches one text hole, and close leaves zero live bindings. The log holds one entry. [Counter fixture](https://github.com/bondiano/flick-lang/blob/main/tests/run/ui/counter.fl) |
| **Keyed rows.** Reorder two keyed rows, change one row's props, then remove that row and insert it again under a new key. | Reorder and props keep both instances and their Models. Only the changed row's holes update. The removed row's subscriptions and command runs end, and the new key starts with `init`. [Keyed example](https://github.com/bondiano/flick-lang/blob/main/docs/tour/app/app-ui.fl) |
| **Shared store.** Provide a cart store over two subtrees. A command in one subtree sends `Added`. | Only the holes that read the cart count update, in both subtrees. A component outside the provider that reads the cart fails to type check. Unmounting the provider closes the store once. |
| **SSR and hydration.** Render root A with `count = 5` and root B with `count = 9`, then change only A's server markup. | B adopts its nodes and starts at `9`. A reports the mismatch and ends with one live attachment showing `5`. Its first click shows `6`, and the click is applied once. A malformed snapshot for A gives a fresh mount with `init`. [SSR fixture](https://github.com/bondiano/flick-lang/blob/main/tests/run/ui/server.fl) |
| **Replay.** Record a session of three clicks and one resolved command, then replay it on the test host. | The replay produces the same Models and the same command starts in the same order, and it runs no effect. |

Four lifecycle transitions are also part of acceptance:

- Re-render a button while its `exhaust` command runs, then click again. The click's message is applied, and the command does not start a second run.
- Fail an initial mount after the host acquired a node and delivered a premature event. The event sends no message. The host and the instance release their resources once, and the failure is reported.
- Replace a streamed root that has a pending load. The client restarts the load once, and a late server chunk leaves the new tree unchanged. A live chunk with one invalid entry applies none of its entries.
- Close a root with a running command and a queued message. The command finishes its cleanup before the enclosing scope releases resources. The queued message is never applied, and a second close releases nothing.

## Formal obligations

The reference model executes the UI runtime: per-instance message delivery, command policies, subscription keys, store and scope lifetimes, close order and the hydration decision. Lean states and proves four properties over the model:

- Folding `update` over a recorded log gives the recorded Models and command starts.
- Every acquired resource is released exactly once on close, mismatch recovery or failed mount.
- The policy invariants hold: `exhaust` and `latest` each have at most one run at a time, and `queue n` and `concurrent n` keep their bounds.
- The consistency rule holds: hole updates give the same tree as a full view render.

A model proof is not a proof of the compiler or the runtimes. Differential tests compare each runtime with the model.
