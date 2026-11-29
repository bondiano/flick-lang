// JSON patch differ for Flick's pure codecs. Patches use RFC 6902 paths and
// apply in order, so a patch and its inverse can be combined.
import { sameValue } from "../../core/data.ts";
import { applyJsonPatchOp, escapeToken, type JsonPatchOp } from "../json_pointer.ts";
import { type Codec } from "../schema.ts";
export type Patch = JsonPatchOp;
export interface Differ<A> { readonly codec: Codec<A> }
const record = (value: unknown): value is Readonly<Record<string, unknown>> =>
  typeof value === "object" && value !== null && !Array.isArray(value);
const escape = escapeToken;
const diff = (oldValue: unknown, newValue: unknown, path: string): Array<Patch> => {
  if (sameValue(oldValue, newValue)) return [];
  if (Array.isArray(oldValue) && Array.isArray(newValue)) {
    const result: Array<Patch> = [];
    const common = Math.min(oldValue.length, newValue.length);
    for (let index = 0; index < common; index++) result.push(...diff(oldValue[index], newValue[index], `${path}/${index}`));
    for (let index = oldValue.length - 1; index >= newValue.length; index--) result.push({ op: "remove", path: `${path}/${index}` });
    for (let index = common; index < newValue.length; index++) result.push({ op: "add", path: `${path}/${index}`, value: newValue[index] });
    return result;
  }
  if (record(oldValue) && record(newValue)) {
    const result: Array<Patch> = [];
    const keys = [...new Set([...Object.keys(oldValue), ...Object.keys(newValue)])].toSorted();
    for (const name of keys) {
      const nextPath = `${path}/${escape(name)}`;
      const inOld = Object.hasOwn(oldValue, name);
      const inNew = Object.hasOwn(newValue, name);
      if (inOld && inNew) result.push(...diff(oldValue[name], newValue[name], nextPath));
      else if (inNew) result.push({ op: "add", path: nextPath, value: newValue[name] });
      else result.push({ op: "remove", path: nextPath });
    }
    return result;
  }
  return [{ op: "replace", path, value: newValue }];
};
const encoded = <A>(differ: Differ<A>, value: A): unknown => {
  const result = differ.codec.encode(value);
  if (result._tag === "Failure") throw new Error("cannot encode the value for JSON diff");
  return result.success;
};
export const flickEmpty = <A>(_differ: Differ<A>): Array<Patch> => [];
export const flickDiff = <A>(oldValue: A, newValue: A, differ: Differ<A>): Array<Patch> =>
  diff(encoded(differ, oldValue), encoded(differ, newValue), "");
export const flickCombine = <A>(first: ReadonlyArray<Patch>, second: ReadonlyArray<Patch>, _differ: Differ<A>): Array<Patch> =>
  [...first, ...second];
export const flickPatch = <A>(oldValue: A, patches: ReadonlyArray<Patch>, differ: Differ<A>): A => {
  let value = encoded(differ, oldValue);
  for (const patch of patches) value = applyJsonPatchOp(value, patch);
  const result = differ.codec.decode(value);
  if (result._tag === "Failure") throw new Error("JSON patch produced an invalid value");
  return result.success;
};
