// The programs `just bundle-size` tracks, apart from the tool so that
// tools/perf/ratchet.mjs reads the budgets of a base ref without rolldown.

/** Programs and their gzip budgets in KB; raising a budget takes a `reason` beside it. */
export const PROGRAMS = [
  { name: "pure", source: "tools/bundle-size/pure.fl", budget: 13 },
  // Identical source, effects and observable output on the native runtime.
  {
    name: "pure-rt",
    source: "tools/bundle-size/pure.fl",
    rt: true,
    budget: 6,
    effectFree: true,
    reason: "withOwnerEvidence always returns Under so Effect legacy factories stay Instructions",
  },

  // A portable counter and store use the same commands on both JS runtimes.
  { name: "counter", source: "tests/run/ui/counter.fl", dom: true, budget: 45, unused: ["effect/dist/Graph.js"] },
  // the same counter on Flick's own runtime: the kernel, no Effect at all
  {
    name: "counter-rt", source: "tests/run/ui/counter.fl", dom: true, rt: true, budget: 22, effectFree: true,
  },
  {
    name: "playground", source: "docs/src/playground/Playground.fl", module: "Playground.js", budget: 80,
    unused: ["effect/dist/Graph.js"],
  },
  // the same playground on Flick's own runtime: the kernel, no Effect at all
  {
    name: "playground-rt",
    source: "docs/src/playground/Playground.fl", module: "Playground.js",
    rt: true,
    budget: 52,
    effectFree: true,
  },

  { name: "store", source: "tests/run/ui/store.fl", budget: 21, unused: ["effect/dist/Graph.js"] },
  // the same store on Flick's own runtime, no Effect at all
  {
    name: "store-rt",
    source: "tests/run/ui/store.fl",
    rt: true,
    budget: 12,
    effectFree: true,
  },
  // a state machine keeps its rules and not what the tools read of it: no trace,
  // no explanation of a decision, no spec
  {
    name: "machine-rt",
    source: "tests/run/machine/upload.fl",
    rt: true,
    budget: 9,
    effectFree: true,
    unused: ["Machine/Inspect.js", "Machine/Live.js", "Machine/Spec.js", "Machine/System.js", "Machine/Trace.js"],
  },
  // a browser client of a procedure keeps no Node server
  {
    name: "rpc",
    source: "tools/bundle-size/rpc.fl",
    budget: 56,
    unused: ["effect/dist/Graph.js", "platform-node/dist/NodeHttpServer.js", "platform-node-shared/dist/NodeSocketServer.js"],
  },
  // the same client on Flick's own runtime: a POST over fetch, no Effect at all
  {
    name: "rpc-rt",
    source: "tools/bundle-size/rpc.fl",
    rt: true,
    budget: 8,
    effectFree: true,
    reason: "withOwnerEvidence always returns Under so Effect legacy factories stay Instructions",
  },

  // Portable HTML uses the same escaped writer in every host.
  {
    name: "email",
    source: "tests/run/ui/email.fl",
    budget: 48,
    unused: ["effect/dist/Graph.js", "react-dom/cjs/react-dom-server.browser.production.js", "react-dom/cjs/react-dom-server-legacy.browser.production.js"],
  },
  // the same template on Flick's own runtime: no Effect, with no renderer
  { name: "email-rt", source: "tests/run/ui/email.fl", rt: true, budget: 12, effectFree: true },
  // the client entry of a project with a server entry keeps no server module, and of a
  // server function only its call: not its body, what the body uses or the Node server
  {
    name: "fullstack",
    source: "tools/bundle-size/fullstack",
    entry: "web",
    // the call of a server function is an RPC client over fetch, as the `rpc` program's
    budget: 56,
    unused: [
      "effect/dist/Graph.js",
      "App/Db.js",
      "App/Api.js",
      "effect/server/FunctionsNode.js",
      "rpc/server.js",
      "platform-node/dist/NodeHttpServer.js",
    ],
  },
];

/** Chunks of the documentation site that load apart from its pages, by the name of their
 * group in docs/astro.config.mjs, and their gzip budgets in KB; docs/scripts/chunks.mjs
 * checks them in docs/dist. */
export const CHUNKS = [
  // the playground's editor: CodeMirror's state, view, commands, lint and autocompletion
  // with @codemirror/language, which commands and autocompletion import; 105.8 KB plus 3%
  { name: "codemirror", budget: 109 },
];
