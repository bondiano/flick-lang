// A client of `flick mcp --stdio`: one JSON message on each line.

import { spawn } from "node:child_process";
import { createInterface } from "node:readline";

export async function connect(flick, cwd) {
  const server = spawn(flick, ["mcp", "--stdio", "--allow-fix"], { cwd, stdio: ["pipe", "pipe", "ignore"] });
  const lines = createInterface({ input: server.stdout })[Symbol.asyncIterator]();
  const send = (message) => server.stdin.write(`${JSON.stringify({ jsonrpc: "2.0", ...message })}\n`);
  let id = 0;
  const request = async (method, params) => {
    send({ id: ++id, method, params });
    for (;;) {
      const { value, done } = await lines.next();
      if (done) throw new Error(`the server ended before it answered ${method}`);
      const message = JSON.parse(value);
      if (message.id !== id) continue;
      if (message.error) throw new Error(`${method}: ${message.error.message}`);
      return message.result;
    }
  };
  const { instructions } = await request("initialize", {
    protocolVersion: "2025-06-18",
    capabilities: {},
    clientInfo: { name: "agent-bench", version: "0" },
  });
  send({ method: "notifications/initialized" });
  const { tools } = await request("tools/list", {});
  return {
    instructions,
    tools,
    /** The text of the answer, which is what a model reads. */
    call: async (name, args) =>
      (await request("tools/call", { name, arguments: args })).content[0].text,
    close: () => server.stdin.end(),
  };
}
