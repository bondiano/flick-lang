// Binds a theorem that Agda checked to one published machine of Flick.
//
//   node cubical/bind/bind.mjs            check `record.json` against everything it names
//   node cubical/bind/bind.mjs --write    make the statement and the record anew, then check
//
// Needs `agda` of `shell.nix` and a built `flick` (`FLICK_BIN`, by default
// `target/debug/flick`). The last line is one of OUTCOMES; only `holds` exits with 0.
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { cpSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { Stop, statement, table } from "./statement.mjs";

const HERE = dirname(fileURLToPath(import.meta.url));
const ROOT = resolve(HERE, "../..");

export const OUTCOMES = [
  "holds",
  "refuted", // the table itself breaks a law
  "unproved", // Agda does not accept the proof for this statement
  "assumption", // the proof uses an axiom, or a module that may have one
  "stale", // the model, the statement or a source is another one than in the record
  "unbound", // the table and the graph that the compiler publishes disagree
  "other-checker", // the record was made with another Agda or library
  "no-checker",
  "no-compiler",
  "timeout",
  "malformed", // the record cannot be read
];

/** The options that Agda gets, whatever a proof asks for in its own files. */
const AGDA_OPTIONS = ["--cubical", "--safe", "--guardedness", "-WnoUnsupportedIndexedMatch"];

const sha256 = (text) => createHash("sha256").update(text).digest("hex");

const run = (command, args, options = {}) =>
  spawnSync(command, args, { encoding: "utf8", stdio: ["ignore", "pipe", "pipe"], maxBuffer: 1 << 26, ...options });

/** What the compiler publishes of the machine, and the rows that the machine makes. */
const exported = (model, flick) => {
  const env = {
    FLICK_STD_PATH: join(ROOT, "packages/std"),
    FLICK_BACKENDS_PATH: join(ROOT, "backends"),
    ...process.env,
  };
  const ask = (cwd, args, otherwise = "no-compiler") => {
    const done = run(flick, args, { cwd, env });
    if (done.status !== 0) throw new Stop(otherwise, (done.error?.message ?? done.stderr).slice(0, 600));
    return done.stdout;
  };
  const inspect = (cwd, otherwise) => JSON.parse(ask(cwd, ["inspect", "Shop.Upload", "--emit", "machine"], otherwise));
  const published = inspect(model);
  // A copy where `Table.fl` may call the machine's own functions. Its digest
  // says that it is the same machine.
  const copy = mkdtempSync(join(tmpdir(), "flick-bind-"));
  try {
    cpSync(model, copy, { recursive: true, filter: (path) => !/\/(\.flick|dist|node_modules)$/.test(path) });
    const source = join(copy, "src/Shop/Upload.fl");
    const opened = readFileSync(source, "utf8").replace(/^module Shop\.Upload exposing \([^]*?^\)$/m, "module Shop.Upload exposing (..)");
    writeFileSync(source, opened);
    cpSync(join(HERE, "Table.fl"), join(copy, "src/Shop/Table.fl"));
    const project = join(copy, "flick.toml");
    writeFileSync(project, readFileSync(project, "utf8").replace(/^entry = .*$/m, 'entry = "Shop.Table"'));
    if (inspect(copy, "unbound").digest !== published.digest) throw new Stop("unbound", "the copy is another machine");
    return { ...published, text: ask(copy, ["run", "--target", "vm"], "unbound") };
  } finally {
    rmSync(copy, { recursive: true, force: true });
  }
};

/** A file of `src/` and all that it imports from there, by name. */
const closure = (sources, first) => {
  const found = new Map();
  const visit = (module) => {
    if (found.has(module)) return;
    const text = readFileSync(join(sources, `${module.replace(".", "/")}.agda`), "utf8");
    found.set(module, text);
    for (const [, next] of text.matchAll(/^\s*(?:open )?import (Flick\.\w+)/gm)) visit(next);
  };
  visit(first);
  return found;
};

const checker = (agda) => {
  const version = run(agda, ["--version"]);
  if (version.status !== 0) throw new Stop("no-checker", `cannot run ${agda}`);
  const found = run("sh", ["-c", 'command -v "$1"', "sh", agda]).stdout.trim();
  return {
    name: "agda",
    version: version.stdout.split("\n")[0].replace("Agda version ", ""),
    // The hash of Nix over Agda, its library and all that they were built from.
    build: realpathSync(found).split("/")[3] ?? "",
    options: AGDA_OPTIONS,
  };
};

/** Agda gets only the files of the record, in a new directory, and the goal from here. */
const prove = (files, agda, timeout) => {
  const box = mkdtempSync(join(tmpdir(), "flick-bind-"));
  try {
    mkdirSync(join(box, "Flick"));
    for (const [module, text] of files) writeFileSync(join(box, `${module.replace(".", "/")}.agda`), text);
    writeFileSync(join(box, "bound.agda-lib"), "name: bound\ninclude: .\ndepend: cubical-0.9\n");
    writeFileSync(
      join(box, "Bound.agda"),
      "module Bound where\n\nopen import Flick.Published using (Statement)\nopen import Flick.PublishedProof using (proof)\n\nbound : Statement\nbound = proof\n",
    );
    const done = run(agda, [...AGDA_OPTIONS, "Bound.agda"], { cwd: box, timeout });
    if (done.error?.code === "ETIMEDOUT") throw new Stop("timeout", `no answer in ${timeout} ms`);
    if (done.status === 0) return;
    const said = done.stdout.split("\n").filter((line) => !/^\s*(Checking|Loading)/.test(line)).join("\n").replaceAll(`${box}/`, "");
    throw new Stop(/\[(SafeFlag\w*|CoInfectiveImport|Unsolved\w*)\]/.test(said) ? "assumption" : "unproved", said.slice(0, 600));
  } finally {
    rmSync(box, { recursive: true, force: true });
  }
};

const same = (kind, what, now, then) => {
  if (JSON.stringify(now) !== JSON.stringify(then)) throw new Stop(kind, `${what}: ${JSON.stringify(now)}, in the record ${JSON.stringify(then)}`);
};

const readRecord = (text) => {
  let record;
  try {
    record = JSON.parse(text);
  } catch (error) {
    throw new Stop("malformed", error.message);
  }
  if (record?.format !== "flick-external-theorem" || record.version !== 1) throw new Stop("malformed", "not a record of this version");
  for (const field of ["subject", "domain", "table", "statement", "sources", "checker", "assumptions"])
    if (record[field] === undefined) throw new Stop("malformed", `no \`${field}\``);
  return record;
};

const defaults = () => ({
  model: join(ROOT, "examples/traced-upload"),
  sources: resolve(HERE, "../src"),
  record: join(HERE, "record.json"),
  flick: process.env.FLICK_BIN ?? join(ROOT, "target/debug/flick"),
  agda: process.env.AGDA ?? "agda",
  timeout: 120_000,
});

const now = (options) => {
  const machine = exported(options.model, options.flick);
  const rows = table(machine);
  const goal = statement(machine, rows);
  return { machine, rows, goal };
};

const describe = ({ machine, rows, goal }, options) => ({
  format: "flick-external-theorem",
  version: 1,
  subject: { module: "Shop.Upload", machine: machine.graph.name, digest: machine.digest, semantics: machine.semantics },
  domain: { inputs: { "Append.count": [0, 1, 2, 3, 4, 5] }, states: new Set(rows.map((row) => row.from)).size, rows: rows.length },
  table: sha256(machine.text),
  statement: sha256(goal),
  sources: Object.fromEntries([...closure(options.sources, "Flick.PublishedProof")].map(([module, text]) => [module, sha256(text)]).sort()),
  checker: checker(options.agda),
  assumptions: [],
  trusted: [
    "the compiler and its virtual machine, which made the rows",
    "the names of `statement.mjs`, from Flick to Agda",
    "the checker of Agda with the library",
  ],
  uncovered: [
    "`Append` with other counts than those of `domain`",
    "states that no run reaches",
    "that a program follows the machine",
  ],
});

/** Everything is made again from the sources; the record is only compared. */
export const check = (given = {}) => {
  const options = { ...defaults(), ...given };
  try {
    const record = readRecord(options.text ?? readFileSync(options.record, "utf8"));
    const made = now(options);
    const fresh = describe(made, options);
    same("stale", "the machine", fresh.subject, record.subject);
    same("stale", "the domain", fresh.domain, record.domain);
    same("stale", "the table", fresh.table, record.table);
    same("stale", "the statement", fresh.statement, record.statement);
    same("other-checker", "the checker", fresh.checker, record.checker);
    same("assumption", "the assumptions", fresh.assumptions, record.assumptions);
    for (const module of new Set([...Object.keys(fresh.sources), ...Object.keys(record.sources)]))
      same("stale", module, fresh.sources[module], record.sources[module]);
    const files = closure(options.sources, "Flick.PublishedProof");
    // The goal is the one made here, whatever the file beside the proof says.
    files.set("Flick.Published", made.goal);
    prove(files, options.agda, options.timeout);
    return { kind: "holds", why: `${fresh.domain.rows} rows of ${fresh.subject.machine} ${fresh.subject.digest.slice(0, 12)}` };
  } catch (error) {
    if (error instanceof Stop) return { kind: error.kind, why: error.message };
    throw error;
  }
};

/** Makes the statement, and with it the record of what is there now. */
export const write = (given = {}) => {
  const options = { ...defaults(), ...given };
  const made = now(options);
  writeFileSync(join(options.sources, "Flick/Published.agda"), made.goal);
  writeFileSync(options.record, `${JSON.stringify(describe(made, options), null, 2)}\n`);
};

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  if (process.argv.includes("--write")) write();
  const { kind, why } = check();
  console.log(`${kind}: ${why}`);
  process.exitCode = kind === "holds" ? 0 : 1;
}
