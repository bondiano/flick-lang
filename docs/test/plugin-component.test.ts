import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { PluginComponent, type PluginCompilerHost } from "../src/playground/plugin-component.ts";

const repoRoot = fileURLToPath(new URL("../../", import.meta.url));
const uiComponentPath = path.join(repoRoot, "packages/ui/plugin/component.wasm");

const mockHost = (bodySpan: { start: number; end: number }, patSpan?: { start: number; end: number }): PluginCompilerHost => ({
  parse_hole(kind, start, end) {
    if (kind === "Pat" && patSpan !== undefined) {
      return JSON.stringify({ Ok: { kind: "Pat", span: patSpan } });
    }
    const holeKind = kind === "Lines" ? "Lines" : kind === "Body" ? "Expr" : kind;
    return JSON.stringify({ Ok: { kind: holeKind, span: { start, end: Math.min(end, bodySpan.end) } } });
  },
  read_file: () => JSON.stringify({ Err: { Denied: "denied" } }),
  env: () => JSON.stringify({ Err: { Denied: "denied" } }),
  fetch: () => JSON.stringify({ Err: { Denied: "denied" } }),
  literal_of: () => "null",
  published: () => "null",
  published_names: () => "[]",
  in_scope: () => "[]",
});

test("PluginComponent loads packages/ui/plugin/component.wasm and answers metadata, expand, format, hover, and check-calls", async () => {
  const bytes = new Uint8Array(fs.readFileSync(uiComponentPath));
  const plugin = await PluginComponent.load("ui", bytes);

  const meta = JSON.parse(plugin.metadata()) as {
    heads: Array<{ head: string; module: string; named: boolean }>;
    watch: Array<string>;
    own_codes: Array<string>;
  };
  assert.deepEqual(
    meta.heads.map((h) => [h.head, h.module, h.named]),
    [
      ["component", "Ui", true],
      ["ui", "Ui", false],
    ],
  );
  assert.deepEqual(meta.own_codes, []);
  assert.ok(meta.watch.includes("Ui.Event.queue"));

  // Expand `ui { text "hi" }`
  const uiBlock = {
    head: "ui",
    text: 'text "hi"',
    body: 0,
    place: "Expression",
    tokens: [
      { kind: "Ident", span: { start: 0, end: 4 } },
      { kind: "String", span: { start: 5, end: 9 } },
    ],
    docs: "",
    signature: null,
    module: "Main",
  };
  const expanded = JSON.parse(plugin.expand(JSON.stringify(uiBlock), "[]", mockHost({ start: 0, end: 9 }))) as {
    Ok: { nodes: Array<{ kind: Record<string, unknown> }>; root: number };
  };
  assert.ok("Ok" in expanded, JSON.stringify(expanded));
  const rootNode = expanded.Ok.nodes[expanded.Ok.root]!;
  assert.equal((rootNode.kind.Expr as { Open: { module: string } }).Open.module, "Ui");

  // Format `ui { text "hi" }`
  const formatted = JSON.parse(plugin.format(JSON.stringify(uiBlock), "[]", mockHost({ start: 0, end: 9 }))) as Array<{
    Hole: { kind: string; span: { start: number; end: number } };
  }>;
  assert.equal(formatted.length, 1);
  assert.equal(formatted[0]!.Hole.kind, "Lines");

  // Hover on `ui` head
  const hovered = JSON.parse(plugin.hover(JSON.stringify(uiBlock), "[]", 10, "[]")) as {
    markdown: string;
    span: { start: number; end: number };
  };
  assert.match(hovered.markdown, /user interface/i);

  // check-calls catches U001 for `Ui.Event.queue 0`
  const calls = [
    {
      module: "Ui.Event",
      name: "queue",
      span: { start: 10, end: 26 },
      arguments: [
        {
          span: { start: 25, end: 26 },
          ty: { shown: "Int", exact: "Int", literal_of: null },
          fields: null,
          constant: { Number: 0 },
          lambda: false,
        },
      ],
      refinement: null,
      binding: null,
      generated: false,
      tagged: null,
      lacking: null,
    },
  ];
  const diags = JSON.parse(plugin.check_calls(JSON.stringify(calls), "[]")) as Array<{
    code: string;
    message: string;
  }>;
  assert.equal(diags.length, 1);
  assert.equal(diags[0]!.code, "U001");
  assert.match(diags[0]!.message, /positive integer/);

  // Digest mismatch is rejected
  await assert.rejects(() => PluginComponent.load("ui", bytes, "0".repeat(64)), /digest mismatch/);
});
