// Read the report of `flick prove --against` and say whether it is one of the
// comparison a job asked for: whole, of these two commits, of a clean tree, and
// of the same opinion as the exit code. Anything else is no evidence, however
// green the process was.
//
//   flick prove --against "$base" --diagnostics json 2> report.jsonl; status=$?
//   node .github/scripts/revision-report.mjs --report report.jsonl \
//     --status "$status" --baseline "$base" --candidate "$head" \
//     --compiler 0.5.0 [--again second.jsonl]
//
// `--again` is the report of another run, which has to be the same. The exit
// code is 0 for a `preserved` comparison, 1 for another outcome and 2 for a
// report that is no evidence.
import { existsSync, readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { isDeepStrictEqual, parseArgs } from "node:util";

const SCHEMA_VERSION = 1;
const DOMAIN = "PureTotalV2";
const COUNTED = ["unchanged", "preserved", "changed", "incomplete", "added"];
const OBLIGATIONS = ["own", "domain", "guarantee", "body"];

/** The one comparison of a stream of events, or why there is none. */
export function comparison(stream) {
  if (stream.trim() === "") return { problems: ["the report is empty"] };
  const events = [];
  for (const [index, line] of stream.trimEnd().split("\n").entries()) {
    try {
      events.push(JSON.parse(line));
    } catch {
      return { problems: [`line ${index + 1} is no JSON: the report is cut off or damaged`] };
    }
  }
  const found = events.filter((event) => event?.type === "comparison");
  if (found.length !== 1) return { problems: [`${found.length} comparisons in the report, not 1`] };
  return { event: found[0], problems: [] };
}

function functionProblems({ module, name, outcome, obligations, counterexample }) {
  const wrong = (what) => [`${module}.${name}: ${what}`];
  if (!module || !name) return ["a function has no name"];
  if (outcome === "unchanged" || !COUNTED.includes(outcome)) return wrong(`outcome ${outcome}`);
  const statuses = obligations && OBLIGATIONS.map((key) => obligations[key]);
  if (outcome === "preserved" && !statuses?.every((status) => status === "proved")) {
    return wrong("preserved, and an obligation is not proved");
  }
  if (outcome === "changed" && statuses && !(statuses.includes("refuted") && counterexample)) {
    return wrong("changed, and nothing shows it");
  }
  return [];
}

/** What keeps `event`, of a process that ended with `status`, from being evidence. */
export function problems(event, { status, baseline, candidate, compiler }) {
  const out = [];
  const same = (what, found, wanted) => {
    if (found !== wanted) out.push(`${what} is ${found}, not ${wanted}`);
  };
  same("schema-version", event["schema-version"], SCHEMA_VERSION);
  same("domain", event.domain, DOMAIN);
  same("compiler", event.compiler, compiler);
  same("baseline.commit", event.baseline?.commit, baseline);
  same("candidate.commit", event.candidate?.commit, candidate);
  same("candidate.dirty", event.candidate?.dirty, false);
  if (!/^sha256:[0-9a-f]{64}$/.test(event.candidate?.digest ?? "")) {
    out.push("candidate.digest is no digest");
  }

  const functions = Array.isArray(event.functions) ? event.functions : [];
  out.push(...functions.flatMap(functionProblems));
  const names = functions.map(({ module, name }) => `${module}.${name}`);
  if (new Set(names).size !== names.length) out.push("a function is listed twice");
  for (const outcome of COUNTED.slice(1)) {
    const listed = functions.filter((found) => found.outcome === outcome).length;
    same(`counts.${outcome}`, event.counts?.[outcome], listed);
  }
  const counted = COUNTED.reduce((sum, outcome) => sum + (event.counts?.[outcome] ?? NaN), 0);
  same("selected", event.selected, counted);

  const has = (outcome) => functions.some((found) => found.outcome === outcome);
  const incomplete = event.selected === 0 || has("incomplete");
  const outcome = has("changed") ? "changed" : incomplete ? "incomplete" : "preserved";
  same("outcome", event.outcome, outcome);
  same("the exit code", status, outcome === "preserved" ? 0 : 1);
  return out;
}

/** The problems of a stream, and of a second one that has to say the same. */
export function check(stream, expected, again) {
  const { event, problems: broken } = comparison(stream);
  if (!event) return { problems: broken };
  const found = problems(event, expected);
  if (again !== undefined) {
    const second = comparison(again);
    if (!second.event) found.push(...second.problems.map((problem) => `second run: ${problem}`));
    else if (!isDeepStrictEqual(event, second.event)) found.push("the second run says something else");
  }
  return { event, problems: found };
}

function main() {
  const text = { type: "string" };
  const { values } = parseArgs({
    options: {
      report: text,
      status: text,
      baseline: text,
      candidate: text,
      compiler: text,
      again: text,
    },
  });
  for (const name of ["report", "status", "baseline", "candidate", "compiler"]) {
    if (!values[name]) throw new Error(`missing --${name}`);
  }
  // a run that was stopped may have left no file
  const textOf = (file) => (existsSync(file) ? readFileSync(file, "utf8") : "");
  const expected = { ...values, status: Number(values.status) };
  const found = check(textOf(values.report), expected, values.again && textOf(values.again));
  for (const problem of found.problems) console.error(`::error::${problem}`);
  if (found.problems.length > 0) return 2;
  console.log(`${found.event.outcome}: ${found.event.selected} functions selected`);
  return found.event.outcome === "preserved" ? 0 : 1;
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  process.exitCode = main();
}
