// What an agent spends on the same edits with more and more help from Flick.
// See README.md: the model is a script, no request leaves the computer.
// Usage: node tools/agent-bench/index.mjs <flick>

import { execFile } from "node:child_process";
import { cp, mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import { connect } from "./mcp.mjs";
import { scenarios, version } from "./scenarios.mjs";
import { Session } from "./session.mjs";

const EXAMPLE = fileURLToPath(new URL("../../examples/agent-journal", import.meta.url));

const READING = [
  "flick_hover",
  "flick_signature",
  "flick_definition",
  "flick_references",
  "flick_symbols",
  "flick_diagnostics",
  "flick_code_actions",
  "flick_buffer",
];
const EFFECTS = ["flick_context", "flick_effects", "flick_dependencies", "flick_impact"];

/** Each mode has all of the one before it. */
export const modes = {
  "short guide": { tools: [], fixes: false },
  "read-only MCP": { tools: READING, fixes: false },
  "automatic fixes": { tools: READING, fixes: true },
  "effect context": { tools: [...READING, ...EFFECTS], fixes: true },
};

/** The tools of any coding agent. */
const string = { type: "string" };
const HOST_TOOLS = [
  {
    name: "read",
    description: "Returns the text of a file.",
    inputSchema: { type: "object", properties: { path: string }, required: ["path"] },
  },
  {
    name: "edit",
    description: "Replaces each `old`, which is in the file once, with its `new`.",
    inputSchema: {
      type: "object",
      properties: {
        path: string,
        edits: { type: "array", items: { type: "object", properties: { old: string, new: string } } },
      },
      required: ["path", "edits"],
    },
  },
  {
    name: "shell",
    description: "Runs a command in the project and returns its output.",
    inputSchema: { type: "object", properties: { command: string }, required: ["command"] },
  },
];

const call = (name, args) => ({ name, arguments: args });
const TEST = "flick test --target vm";

/** The same script for every mode: it takes the best tool that the mode has. */
async function solve(session, scenario, mode, project, afterFirst) {
  const example = (path) => readFile(join(EXAMPLE, path), "utf8");
  const read = (paths) => session.turn(paths.map((path) => call("read", { path })));
  const edit = async (versions) => {
    const calls = [];
    for (const [path, replacements] of Object.entries(versions)) {
      const now = await readFile(join(project, path), "utf8");
      const edits = session.edits(now, version(await example(path), replacements));
      if (edits.length > 0) calls.push(call("edit", { path, edits }));
    }
    if (calls.length === 0) throw new Error("there is nothing left to edit");
    return (await session.turn(calls)).at(-1);
  };
  const verify = () => {
    if (mode.fixes) return session.turn([call("shell", { command: TEST })]);
    if (mode.tools.includes("flick_diagnostics"))
      return session.turn([call("flick_diagnostics", {}), call("shell", { command: TEST })]);
    return session.turn([call("shell", { command: `flick check && ${TEST}` })]);
  };

  await read(scenario.read);
  let told = await edit(scenario.first);
  await afterFirst();
  for (;;) {
    let step = scenario.then.find((step) => step.when.test(told));
    if (!step) {
      told = (await verify()).join("\n");
      if (/ 0 failed/.test(told) && !/FLICK-[A-Z]\d/.test(told)) break;
      step = scenario.then.find((step) => step.when.test(told));
    }
    if (!step) throw new Error(`the script has no answer to: ${told}`);
    if (step.ask && mode.tools.includes(step.ask.tool)) {
      [told] = await session.turn([call(step.ask.tool, step.ask.arguments)]);
      step = scenario.then.find((step) => step.when.test(told));
      if (!step) throw new Error(`the script has no answer to: ${told}`);
    }
    if (step.read.length > 0) await read(step.read);
    told = await edit(step.to);
  }
  await session.turn("Done: the tests pass.");
}

export async function measure(flick, scenario, mode) {
  const project = await mkdtemp(join(tmpdir(), "agent-bench-"));
  let server;
  try {
    await cp(EXAMPLE, project, { recursive: true });
    for (const [path, replacements] of Object.entries(scenario.stub)) {
      const file = join(project, path);
      await writeFile(file, version(await readFile(file, "utf8"), replacements));
    }
    const run = (command) => {
      const [, ...args] = command.split(" ");
      return new Promise((done) =>
        execFile(flick, args, { cwd: project }, (error, stdout, stderr) =>
          done({ ok: !error, text: stdout + stderr }),
        ),
      );
    };
    const correct = async () => (await run("flick check")).ok && (await run(TEST)).ok;
    const prepared = await run("flick agent init");
    if (!prepared.ok) throw new Error(prepared.text);
    if (mode.tools.length > 0) server = await connect(flick, project);
    const offered = (server?.tools ?? []).filter((tool) => mode.tools.includes(tool.name));
    if (offered.length !== mode.tools.length) throw new Error("the server misses a tool of the mode");

    const session = new Session(
      [
        await readFile(join(project, "AGENTS.md"), "utf8"),
        server?.instructions,
        ...HOST_TOOLS,
        ...offered.map(({ name, description, inputSchema }) => ({ name, description, inputSchema })),
        scenario.task,
      ],
      async ({ name, arguments: args }) => {
        if (name === "read") return readFile(join(project, args.path), "utf8");
        if (name === "shell") {
          let said = "";
          for (const command of args.command.split(" && ")) {
            const { ok, text } = await run(command);
            said += text;
            if (!ok) break;
          }
          return said;
        }
        if (name !== "edit") return server.call(name, args);
        const file = join(project, args.path);
        const text = args.edits.reduce(
          (text, edit) => version(text, [[edit.old, edit.new]]),
          await readFile(file, "utf8"),
        );
        await writeFile(file, text);
        if (!mode.fixes) return "The file is changed.";
        const hook = JSON.parse(await server.call("flick_fix", { path: args.path, hook: true }));
        const said = hook.reason ?? hook.hookSpecificOutput?.additionalContext ?? "";
        return `The file is changed.\n${said}`;
      },
    );
    let first;
    await solve(session, scenario, mode, project, async () => {
      first = await correct();
    });
    return { first, final: await correct(), ...session.counts };
  } finally {
    server?.close();
    await rm(project, { recursive: true, force: true });
  }
}

/** The turns of a run that needs no repair: read, edit, test, answer. */
export const SHORTEST = 4;

async function main() {
  if (!process.argv[2]) throw new Error("usage: node tools/agent-bench/index.mjs <flick>");
  const flick = resolve(process.argv[2]);
  const kb = (bytes) => (bytes / 1000).toFixed(1);
  const right = (value) => (value ? "yes" : "no");
  console.log("| Task | Mode | Right at first | Right at the end | Model turns | Repeated | Tool calls | Input, kB | Cached input, kB | Output, kB |");
  console.log("| - | - | - | - | -: | -: | -: | -: | -: | -: |");
  for (const [task, scenario] of Object.entries(scenarios))
    for (const [name, mode] of Object.entries(modes)) {
      const m = await measure(flick, scenario, mode);
      const cells = [task, name, right(m.first), right(m.final), m.turns, m.turns - SHORTEST, m.calls, kb(m.input), kb(m.cached), kb(m.output)];
      console.log(`| ${cells.join(" | ")} |`);
    }
}

if (process.argv[1] === fileURLToPath(import.meta.url)) await main();
