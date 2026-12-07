import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { test } from "node:test";

// Both sides are called through `any`: the cases call them as compiled code does, not as their types say.
// oxlint-disable typescript/no-explicit-any, typescript/no-unsafe-call, typescript/no-unsafe-member-access, typescript/no-unsafe-return, typescript/no-unsafe-argument
export type Impl = any;
export type Case = (m: Impl) => unknown;

/** Effect's Option and Result as the plain data of `core`, recursively. */
export const plain = (v: unknown): unknown => {
  if (Array.isArray(v)) return v.map(plain);
  if (typeof v !== "object" || v === null) return v;
  const field = (k: string): unknown => plain(Reflect.get(v, k));
  switch (Reflect.get(v, "_tag")) {
    case "None":
      return { _tag: "None" };
    case "Some":
      return { _tag: "Some", value: field("value") };
    case "Success":
      return { _tag: "Success", success: field("success") };
    case "Failure":
      return { _tag: "Failure", failure: field("failure") };
    default:
      return Object.fromEntries(Object.entries(v).map(([k, x]) => [k, plain(x)]));
  }
};

export const ok = (success: unknown) => ({ _tag: "Success", success });
export const err = (failure: unknown) => ({ _tag: "Failure", failure });
export const some = (value: unknown) => ({ _tag: "Some", value });
export const none = { _tag: "None" };

export const each = <A>(xs: ReadonlyArray<A>, f: (x: A) => Case): Array<Case> => xs.map(f);

export const indices = [0, 1, 2, -1, -3, 10, 1.7, -0.5, Number.NaN];
export const counts = [0, 1, 2, 3, -1, 1.5, 100, Number.NaN, Infinity];
export const finite = counts.filter(Number.isFinite);

/** A built-in module's file: of the core package, else of std. */
const builtin = (file: string): URL => {
  const core = new URL(`../../../packages/core/src/${file}`, import.meta.url);
  return existsSync(core) ? core : new URL(`../../../packages/std/src/${file}`, import.meta.url);
};

/** The JS names the `.fl` files bind from `flick:<module>`. */
const bound = (files: ReadonlyArray<string>, module: string): Array<string> => {
  // a `foreign` declaration, or an `@native` clause over a Flick body
  const re = new RegExp(`(?:foreign \\w+ \\w+ from|@native) "flick:${module}" "(\\w+)"`, "g");
  const names = files.flatMap((f) => [...readFileSync(builtin(f), "utf8").matchAll(re)].map((m) => m[1] ?? ""));
  return [...new Set(names)].toSorted();
};

const legacyAliases = (module: string, names: ReadonlyArray<string>): Array<string> =>
  names.flatMap((n) => {
    if (n === "flickArrayMatchLeft") return ["flickMatchLeft"];
    if (n === "flickArrayMatchRight") return ["flickMatchRight"];
    if (module === "Iterable") return [];
    if (
      n.startsWith("flick") &&
      n.length > 5 &&
      !["flickLocaleCompare", "flickNormalize", "flickLines", "flickLinesWithSeparators"].includes(n)
    ) {
      return [n.charAt(5).toLowerCase() + n.slice(6)];
    }
    return [];
  });

export interface ParityGroup {
  readonly module: string;
  readonly files: ReadonlyArray<string>;
  readonly core: Readonly<Record<string, unknown>>;
  readonly effect: Readonly<Record<string, unknown>>;
  readonly cases: Readonly<Record<string, ReadonlyArray<Case>>>;
}

export const registerParityTests = (groups: ReadonlyArray<ParityGroup>): void => {
  for (const g of groups) {
    test(`core/${g.module} exports exactly the names the .fl files bind (plus retained curried aliases)`, () => {
      const names = bound(g.files, g.module);
      const expected = [...new Set([...names, ...legacyAliases(g.module, names)])].toSorted();
      assert.deepEqual(Object.keys(g.core).toSorted(), expected);
      assert.deepEqual(Object.keys(g.cases).toSorted(), expected);
    });

    for (const [name, fns] of Object.entries(g.cases)) {
      test(`core/${g.module}.${name} matches effect`, () => {
        for (const [i, run] of fns.entries()) {
          assert.deepEqual(plain(run(g.core)), plain(run(g.effect)), `${name} case ${i}`);
        }
      });
    }
  }
};
