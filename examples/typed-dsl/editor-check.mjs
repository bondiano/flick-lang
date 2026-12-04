import assert from "node:assert/strict";
import path from "node:path";
import { pathToFileURL } from "node:url";
import { connect } from "../../tools/lsp-bench/client.mjs";

export async function checkEditor(binary, env, app, original) {
  const source = original.replace("positive 42", "positive ({ value = 42 }).value");
  const { server, request, send, diagnostics } = connect(binary, { env });
  const closed = new Promise((resolve) => server.once("close", resolve));
  const rootUri = pathToFileURL(app).href;
  const uri = pathToFileURL(path.join(app, "src/Main.fl")).href;
  const lines = source.split("\n");
  const line = lines.findIndex((text) => text.includes("validate { positive"));
  const start = lines[line].indexOf("positive");
  const params = (character) => ({ textDocument: { uri }, position: { line, character } });

  async function check() {
    await request("initialize", { processId: process.pid, rootUri, capabilities: {} });
    send({ method: "initialized", params: {} });
    const ready = diagnostics(uri);
    send({ method: "textDocument/didOpen", params: { textDocument: { uri, languageId: "flick", version: 1, text: source } } });
    assert.deepEqual((await ready).params.diagnostics, []);

    const choices = (await request("textDocument/completion", params(start))).result;
    const completion = choices.find((item) => item.label === "positive");
    assert.equal(completion?.detail, "Int -> Result ValidationError Int");
    const hover = (await request("textDocument/hover", params(start + 1))).result;
    assert.equal(hover.contents.value, "`positive`: an Int greater than zero, or `NotPositive`. No I/O.");
    const member = lines[line].indexOf(".value") + 1;
    const afterDot = await request("textDocument/completion", {
      ...params(member), context: { triggerKind: 2, triggerCharacter: "." },
    });
    assert.ok(afterDot.result.every((item) => item.label !== "positive"));
    assert.deepEqual(hover.range, { start: { line, character: start }, end: { line, character: start + 8 } });
    assert.equal((await request("textDocument/hover", params(start + 9))).result, null);
  }

  let deadline;
  try {
    await Promise.race([
      check(),
      new Promise((_, reject) => {
        deadline = setTimeout(() => reject(new Error("Timed out waiting for the validation language server")), 60_000);
        server.once("error", reject);
        server.once("exit", (code) => reject(new Error(`Validation language server exited with code ${code}`)));
      }),
    ]);
  } finally {
    clearTimeout(deadline);
    server.kill();
    await closed;
  }
}
