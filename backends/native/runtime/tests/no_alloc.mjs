// Holds `runtime/no_alloc.txt` to the C code: a function of the list reaches no
// allocator, no function pointer and no function of the host that may allocate.
import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import { join } from "node:path";

/** What the list says about itself: these leave the function, or only free. */
const TERMINAL = new Set([
  "flick_rc_release",
  "flick_rc_drop_reuse",
  "flick_defect_ascii",
  "flick_defect_todo",
  "flick_defect_utf16",
  "flick_effect_die",
  "flick_par_check_interrupt",
]);

/** Functions of libc that allocate nothing. */
const HOST = new Set([
  "abort", "free", "memcmp", "memcpy", "memmove", "memset", "strlen",
  "pthread_getspecific", "pthread_mutex_destroy", "pthread_mutex_lock", "pthread_mutex_unlock",
  "pthread_once", "pthread_setspecific",
]);

export function listed(runtimeRoot) {
  return readFileSync(join(runtimeRoot, "no_alloc.txt"), "utf8")
    .split("\n")
    .filter((line) => line !== "" && !line.startsWith("#"));
}

/** The calls of each function in the LLVM IR of `units`, by name. */
export function callGraph(units) {
  const calls = new Map();
  for (const [unit, ir] of units) {
    const own = new Set([...ir.matchAll(/^define internal [^@]*@([\w.$]+)\(/gm)].map((m) => m[1]));
    const named = (name) => (own.has(name) ? `${unit}:${name}` : name);
    let current;
    for (const line of ir.split("\n")) {
      const start = /^define [^@]*@([\w.$]+)\(/.exec(line);
      if (start) {
        current = new Set();
        calls.set(named(start[1]), current);
      } else if (line === "}") {
        current = undefined;
      } else if (current && /\b(call|callbr|invoke)\b/.test(line)) {
        const callee = /\bcall [^(]*?@([\w.$]+)\(/.exec(line) ?? /@([\w.$]+)\(/.exec(line);
        current.add(callee ? named(callee[1]) : "a function pointer");
      }
    }
  }
  return calls;
}

/** The first path from `name` to something that may allocate. */
export function allocating(calls, name) {
  const from = new Map([[name, undefined]]);
  for (const at of from.keys()) {
    const next = calls.get(at);
    if (next === undefined && at !== name) {
      if (HOST.has(at) || at.startsWith("llvm.") || TERMINAL.has(at)) continue;
      const path = [];
      for (let step = at; step !== undefined; step = from.get(step)) path.unshift(step);
      return path.join(" -> ");
    }
    if (TERMINAL.has(at)) continue;
    for (const callee of next ?? []) if (!from.has(callee)) from.set(callee, at);
  }
  return undefined;
}

/** The C files a program of `target` may link. */
export function unitsOf(src, target) {
  const other = target === "wasm32" ? /^(par_|host_|effects\.c|arena\.c)/ : /^wasm_/;
  return readdirSync(src).filter((file) => file.endsWith(".c") && !other.test(file));
}

export function checkNoAlloc(runtimeRoot, compile) {
  const list = listed(runtimeRoot);
  assert.deepEqual(list, [...new Set(list)].sort(), "no_alloc.txt is sorted and names a function once");
  const seen = new Set();
  const src = join(runtimeRoot, "src");
  for (const target of ["host", "wasm32"]) {
    const calls = callGraph(unitsOf(src, target).map((unit) => [unit, compile(join(src, unit), target)]));
    const here = list.filter((name) => calls.has(name));
    for (const name of here) seen.add(name);
    const wrong = here.map((name) => allocating(calls, name)).filter((path) => path !== undefined);
    assert.deepEqual(wrong, [], `functions of no_alloc.txt that may allocate on ${target}`);
  }
  assert.deepEqual(list.filter((name) => !seen.has(name)), [], "functions of no_alloc.txt that the runtime lacks");
  return list.length;
}
