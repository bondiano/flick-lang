import { writeSync } from "node:fs";
const [, , dir, from, to] = process.argv;
const right = await import(`${dir}/App/Upload.js`);
const ints = [-2147483648, -7, -1, 0, 1, 2, 3, 5, 6, 2147483646, 2147483647];
const bools = [false, true];
const lights = [right.Red, right.Green, right.Blue];
const show = (x) => JSON.stringify(x, (_, v) =>
  typeof v === "bigint" ? `${v}n` : typeof v === "function" ? "function" : Object.is(v, -0) ? "-0"
    : typeof v === "number" && !Number.isFinite(v) ? String(v) : v === undefined ? "undefined" : v);
const call = (f, given) => f.length > 1 ? f(...given) : given.reduce((g, x) => g(x), f);
const events = [right.Report, right.Seal, right.Publish, right.Cancel,
  right.Append({ size: right.One }), right.Append({ size: right.Two })];
const states = [right.initial];
const seen = new Set([show(right.initial)]);
for (const state of states) {
  for (const event of events) {
    const next = call(right.step, [state, event])._0;
    const key = show(next);
    if (key.includes("State$Make") && !seen.has(key)) { seen.add(key); states.push(next); }
  }
}
const domains = { states, lights, bools, ints };
const list = JSON.parse((await import("node:fs")).readFileSync(`${dir}/list.json`, "utf8"));
for (let i = Number(from); i < Number(to); i++) {
  writeSync(1, `run ${i}\n`);
  const [name, of] = list[i];
  try {
    const other = await import(`${dir}/App/Upload_${i}.js`);
    const all = of.split(", ").map((d) => domains[d]);
    const runs = all.length === 1 ? all[0].map((x) => [x]) : all[0].flatMap((x) => all[1].map((y) => [x, y]));
    for (const given of runs) {
      const [want, got] = [right[name], other[name]].map((f) => { try { return show(call(f, given)); } catch (e) { return `throws ${e}`; } });
      if (want !== got) { writeSync(1, `bad ${i} ${show(given)}: ${want} and ${got}\n`); break; }
    }
  } catch (e) { writeSync(1, `bad ${i} ${String(e).slice(0, 160)}\n`); }
}
writeSync(1, `states ${states.length}\n`);
