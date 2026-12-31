// `Bytes` inside other data at a foreign call: which parts of a value are
// bytes, the compiler knows from the signature and writes down as a plan.
import { item } from "../internal.ts";
import { bytesFromHost, bytesToHost } from "./bytes.ts";

/** Where the bytes are: `0` is a part without any, `1` is the bytes. */
export type Plan =
  | 0
  | 1
  | readonly ["list" | "option" | "task", Plan]
  | readonly ["result", Plan, Plan]
  | readonly ["tuple", ReadonlyArray<Plan>]
  | readonly ["record", Readonly<Record<string, Plan>>]
  /** A curried function, and whether its last call may return a task that runs. */
  | readonly ["function", ReadonlyArray<Plan>, Plan, boolean];

/** How a runtime builds the values around the bytes. */
export interface Forms {
  readonly some: (value: unknown) => unknown;
  readonly ok: (value: unknown) => unknown;
  readonly err: (value: unknown) => unknown;
  /** `f` of what a call that may still run gives. */
  readonly after: (ran: unknown, f: (value: unknown) => unknown) => unknown;
  readonly task: (task: unknown, f: (value: unknown) => unknown) => unknown;
}

type Fields = Readonly<Record<string, unknown>>;
type Curried = (value: unknown) => unknown;

/** The conversion of the bytes in a value: to the host when `out`, or from it. */
export const bytesWithin = (forms: Forms) => {
  const convert = (plan: Plan, out: boolean, value: unknown): unknown => {
    if (plan === 0) return value;
    // oxlint-disable typescript/no-unsafe-type-assertion -- the plan is of the type of the value
    if (plan === 1) return out ? bytesToHost(value as Parameters<typeof bytesToHost>[0]) : bytesFromHost(value);
    switch (plan[0]) {
      case "list":
        return (value as ReadonlyArray<unknown>).map((x) => convert(plan[1], out, x));
      case "option": {
        const option = value as Fields;
        return option["_tag"] === "Some" ? forms.some(convert(plan[1], out, option["value"])) : value;
      }
      case "result": {
        const result = value as Fields;
        return result["_tag"] === "Success"
          ? forms.ok(convert(plan[2], out, result["success"]))
          : forms.err(convert(plan[1], out, result["failure"]));
      }
      case "tuple":
        return plan[1].map((part, i) => convert(part, out, item(value as ReadonlyArray<unknown>, i)));
      case "record": {
        const record = { ...(value as Fields) };
        for (const [name, part] of Object.entries(plan[1])) record[name] = convert(part, out, record[name]);
        return record;
      }
      case "task":
        return forms.task(value, (result) => convert(plan[1], out, result));
      default:
        return curried(plan, out, value as Curried, 0);
    }
    // oxlint-enable typescript/no-unsafe-type-assertion
  };
  const curried = (plan: Extract<Plan, readonly ["function", ...unknown[]]>, out: boolean, f: Curried, i: number): Curried => {
    const [, args, result, runs] = plan;
    return (value) => {
      // an argument goes the other way
      const given = f(convert(item(args, i), !out, value));
      // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- the plan has an argument for each call
      if (i + 1 < args.length) return curried(plan, out, given as Curried, i + 1);
      return runs ? forms.after(given, (v) => convert(result, out, v)) : convert(result, out, given);
    };
  };
  return convert;
};
