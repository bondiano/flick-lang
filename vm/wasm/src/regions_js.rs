//! Inline JavaScript bridge that instantiates the WebAssembly modules of native
//! loops and regions in a browser and calls them.

use wasm_bindgen::prelude::*;

#[wasm_bindgen(inline_js = r#"
const loopHandles = new Map();
const regionHandles = new Map();
let nextHandleId = 1;

function allocHandleId() {
  let id = nextHandleId;
  nextHandleId = (nextHandleId + 1) >>> 0;
  if (nextHandleId === 0) nextHandleId = 1;
  while (loopHandles.has(id) || regionHandles.has(id)) {
    id = nextHandleId;
    nextHandleId = (nextHandleId + 1) >>> 0;
    if (nextHandleId === 0) nextHandleId = 1;
  }
  return id;
}

export function loop_instantiate(bytes) {
  try {
    const mod = new WebAssembly.Module(bytes);
    const inst = new WebAssembly.Instance(mod);
    const run = inst.exports.run;
    if (typeof run !== "function") return 0;
    const id = allocHandleId();
    loopHandles.set(id, { run });
    return id;
  } catch (_err) {
    return 0;
  }
}

export function loop_run(id, v0, v1, v2, v3, v4, v5, v6, v7, budget, forceTrap, out) {
  const h = loopHandles.get(id);
  if (!h) return undefined;
  try {
    const res = h.run(v0, v1, v2, v3, v4, v5, v6, v7, budget, forceTrap ? 1 : 0);
    if (!Array.isArray(res) || res.length !== 10) return undefined;
    for (let i = 0; i < 9; i++) {
      out[i] = res[i] | 0;
    }
    return res[9];
  } catch (_err) {
    return undefined;
  }
}

export function loop_drop(id) {
  loopHandles.delete(id);
}

const IMPORTS = ["field_slot", "closure_code", "grow", "log_full", "method", "text", "number"];

export function region_instantiate(bytes, memory, vm, globalIds, entryCodes) {
  try {
    // the raw exports of the VM: calls between modules need no JS numbers
    const flick_vm = { memory };
    for (const name of IMPORTS) flick_vm[name] = vm[`region_${name}`];
    const inst = new WebAssembly.Instance(new WebAssembly.Module(bytes), { flick_vm });
    const ex = inst.exports;
    const id = allocHandleId();
    regionHandles.set(id, {
      base: ex.__heap_base,
      reset: ex.__reset_state,
      bailout: ex.__bailout_code,
      unwindLoop: ex.__unwind_loop,
      evaluated: ex.__evaluated,
      fuel: ex.__fuel,
      globals: Array.from(globalIds, (at) => ex[`__g_${at}`]),
      entries: Array.from(entryCodes, (code) => ex[`entry_${code}`]),
    });
    return id;
  } catch (_err) {
    return 0;
  }
}

export function region_drop(id) {
  regionHandles.delete(id);
}

export function region_set_base(id, base) {
  regionHandles.get(id).base.value = base | 0;
}

export function region_reset(id, execution, state, fuel, hookFlags, stackBudget) {
  regionHandles.get(id).reset(execution, state, fuel, hookFlags, stackBudget);
}

export function region_set_global(id, at, value) {
  regionHandles.get(id).globals[at].value = value;
}

export function region_global(id, at) {
  return regionHandles.get(id).globals[at].value;
}

export function region_call(id, entry, args) {
  try {
    return regionHandles.get(id).entries[entry](...args);
  } catch (_err) {
    return undefined;
  }
}

export function region_end(id, out) {
  const h = regionHandles.get(id);
  out[0] = h.bailout.value;
  out[1] = h.unwindLoop.value;
  out[2] = h.evaluated.value;
  return h.fuel.value;
}

export function active_handle_count() {
  return (loopHandles.size + regionHandles.size) >>> 0;
}
"#)]
extern "C" {
    pub(crate) fn loop_instantiate(bytes: &[u8]) -> u32;
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn loop_run(
        id: u32,
        v0: i32,
        v1: i32,
        v2: i32,
        v3: i32,
        v4: i32,
        v5: i32,
        v6: i32,
        v7: i32,
        budget: i64,
        force_trap: bool,
        out: &mut [i32],
    ) -> Option<i64>;
    pub(crate) fn loop_drop(id: u32);
    pub(crate) fn region_instantiate(
        bytes: &[u8],
        memory: JsValue,
        vm: JsValue,
        global_ids: &[u32],
        entry_codes: &[u32],
    ) -> u32;
    pub(crate) fn region_drop(id: u32);
    pub(crate) fn region_set_base(id: u32, base: u32);
    pub(crate) fn region_reset(
        id: u32,
        execution: i32,
        state: i32,
        fuel: i64,
        hook_flags: i32,
        stack_budget: i32,
    );
    pub(crate) fn region_set_global(id: u32, at: usize, value: u64);
    pub(crate) fn region_global(id: u32, at: usize) -> u64;
    pub(crate) fn region_call(id: u32, entry: usize, args: &[u64]) -> Option<u64>;
    pub(crate) fn region_end(id: u32, out: &mut [i32]) -> i64;
    pub(crate) fn active_handle_count() -> u32;
}
