// A VM plugin for the browser build of the VM (`run_image_with_plugins` of
// flick-vm-wasm) over the `runtime` export of a component jco transpiled.
// Values cross as JSON in the form jco gives the WIT variant `value`; a
// 64-bit integer keeps every digit (`JSON.rawJSON`, the reviver's source).
// shortcut: NaN and the infinities do not cross, as JSON has none; carry
// them as strings when a plugin needs them.

const WIDE = new Set(["int64", "uint64"]);
const NUMERIC = new Set(["int", "int8", "int16", "uint8", "uint16", "uint32", "float", "float32"]);

function fromJson(text) {
  const values = JSON.parse(text, (key, value, context) =>
    key === "val" && typeof value === "number" ? context.source : value,
  );
  return values.map(({ tag, val }) => {
    if (WIDE.has(tag)) return { tag, val: BigInt(val) };
    if (NUMERIC.has(tag)) return { tag, val: Number(val) };
    if (tag === "bytes") return { tag, val: Uint8Array.from(val) };
    return val === undefined ? { tag } : { tag, val };
  });
}

function toJson(value) {
  return JSON.stringify(value, (_, v) => {
    if (typeof v === "bigint") return JSON.rawJSON(v.toString());
    if (v instanceof Uint8Array) return Array.from(v);
    return v;
  });
}

export function vmPlugin(runtime) {
  return {
    describe: () => JSON.stringify(runtime.describe()),
    invoke: (intrinsic, name, args) => {
      const call = intrinsic ? runtime.invokeIntrinsic : runtime.invokeHostFunction;
      return toJson(call(name, fromJson(args)));
    },
    runPass: (name, bytecode) => runtime.runPass(name, bytecode),
  };
}
