// RFC 6902's add/remove/replace subset over plain JSON values.
import { err, ok, type Result } from "../../core/data.ts";
import { tag, constructorName } from "../../tags.ts";
import { applyJsonPatchOp } from "../json_pointer.ts";
import { flickDiff, type Patch } from "./Differ.ts";

type Operation = Readonly<{ _tag: string; _0: string; _1?: unknown }>;
const ADD = tag("JsonPatch.Operation.Add");
const REMOVE = tag("JsonPatch.Operation.Remove");
const REPLACE = tag("JsonPatch.Operation.Replace");
const PATCH_ERROR = tag("JsonPatch.PatchError.PatchError");
const same = { encode: (value: unknown) => ok(value), decode: (value: unknown) => ok(value) };
const differ = { codec: { kind: "json", ...same } };
export const flickGet = (before: unknown, after: unknown): Array<Operation> =>
  flickDiff(before, after, differ).map((patch) => patch.op === "remove"
    ? { _tag: REMOVE, _0: patch.path }
    : { _tag: patch.op === "add" ? ADD : REPLACE, _0: patch.path, _1: patch.value });
export const flickApply = (operations: ReadonlyArray<Operation>, source: unknown): Result<unknown, Readonly<{ _tag: string; _0: string }>> => {
  try {
    let value = source;
    for (const operation of operations) {
      const name = constructorName(operation._tag);
      const op: Patch = { op: name === "Add" ? "add" : name === "Remove" ? "remove" : "replace", path: operation._0, value: operation._1 };
      value = applyJsonPatchOp(value, op);
    }
    return ok(value);
  } catch (error) {
    return err({ _tag: PATCH_ERROR, _0: error instanceof Error ? error.message : String(error) });
  }
};
