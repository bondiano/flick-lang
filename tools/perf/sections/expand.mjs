// The explicit form of Flick sources: every section and operator section
// written as the `fun` it stands for, by the language server's own editor
// action ("write `…` as a function"). Sections are taken from the last `(`
// to the first, so an inner section is written out before the one around
// it and no earlier offset moves. Application holes, which predate
// sections, keep their form.
//
//   node tools/perf/sections/expand.mjs <flick binary> <file.fl>... (each rewritten in place)
import { readFileSync, writeFileSync } from "node:fs";
import { resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

import { connect } from "../../lsp-bench/client.mjs";

/** The LSP position of UTF-16 offset `at` of `text`. */
export const position = (text, at) => {
  const line = text.slice(0, at).split("\n").length - 1;
  return { line, character: at - (text.lastIndexOf("\n", at - 1) + 1) };
};

/** The UTF-16 offset of LSP position `p` of `text`. */
export const offset = (text, p) => {
  let at = 0;
  for (let line = 0; line < p.line; line++) at = text.indexOf("\n", at) + 1;
  return at + p.character;
};

/** `text` with the LSP text edits `edits` made, the last first. */
export const applyEdits = (text, edits) =>
  [...edits]
    .map((e) => ({ start: offset(text, e.range.start), end: offset(text, e.range.end), newText: e.newText }))
    .sort((a, b) => b.start - a.start)
    .reduce((t, e) => t.slice(0, e.start) + e.newText + t.slice(e.end), text);

/** The offsets of every `(` of `text`, the last first. */
export const parens = (text) => [...text.matchAll(/\(/g)].map((m) => m.index).reverse();

/**
 * The edits of the action that writes the section starting at `at` as a
 * function, or null: only a section's own range starts at its `(`; an
 * application hole's does not, and neither does an enclosing section's.
 */
export const sectionEdits = (actions, uri, text, at) => {
  for (const action of actions ?? []) {
    if (action.kind !== "refactor.rewrite" || !action.title.startsWith("write `") || !action.title.endsWith("` as a function")) continue;
    const edits = action.edit?.changes?.[uri] ?? [];
    if (edits.length === 1 && offset(text, edits[0].range.start) === at) return edits;
  }
  return null;
};

/** Rewrites each of `files` in place in its explicit form; returns how many sections each had. */
export const expandFiles = async (binary, files, env = process.env) => {
  const { server, send, request, diagnostics } = connect(binary, { env });
  await request("initialize", { capabilities: {} });
  send({ method: "initialized", params: {} });
  const counts = [];
  try {
    for (const file of files) {
      const uri = pathToFileURL(resolve(file)).href;
      let text = readFileSync(file, "utf8");
      let version = 1;
      const opened = diagnostics(uri);
      send({ method: "textDocument/didOpen", params: { textDocument: { uri, languageId: "flick", version, text } } });
      await opened;
      let count = 0;
      for (const at of parens(text)) {
        const here = position(text, at);
        const reply = await request("textDocument/codeAction", {
          textDocument: { uri },
          range: { start: here, end: here },
          context: { diagnostics: [] },
        });
        const edits = sectionEdits(reply.result, uri, text, at);
        if (!edits) continue;
        text = applyEdits(text, edits);
        count++;
        version++;
        send({ method: "textDocument/didChange", params: { textDocument: { uri, version }, contentChanges: [{ text }] } });
      }
      // a second sweep finds nothing when every section was written out
      for (const at of parens(text)) {
        const here = position(text, at);
        const reply = await request("textDocument/codeAction", { textDocument: { uri }, range: { start: here, end: here }, context: { diagnostics: [] } });
        if (sectionEdits(reply.result, uri, text, at)) throw new Error(`${file}: a section is left at ${here.line + 1}:${here.character + 1}`);
      }
      send({ method: "textDocument/didClose", params: { textDocument: { uri } } });
      writeFileSync(file, text);
      counts.push(count);
    }
  } finally {
    server.kill();
  }
  return counts;
};

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const [binary, ...files] = process.argv.slice(2);
  if (!binary || files.length === 0) {
    console.error("usage: expand.mjs <flick binary> <file.fl>...");
    process.exit(2);
  }
  const counts = await expandFiles(resolve(binary), files);
  files.forEach((f, i) => console.log(`${f}: ${counts[i]} sections written as functions`));
}
