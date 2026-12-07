//! Inline JavaScript bridge for browser WebAssembly Tier-2 loop and
//! pure-region module instantiation and arena memory access.

use wasm_bindgen::prelude::*;

use crate::regions::RegionPrimBridge;

#[wasm_bindgen(inline_js = r#"
const loopHandles = new Map();
const regionHandles = new Map();
let nextHandleId = 1;
let primBridge = null;

export function register_region_bridge(bridge) {
  primBridge = bridge;
}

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

function ensureViews(h) {
  const buf = h.memory.buffer;
  if (h.dv.buffer !== buf) {
    h.dv = new DataView(buf);
    h.u8 = new Uint8Array(buf);
  }
  return h;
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

export function region_instantiate(bytes, globalIds, entryCodes) {
  try {
    const mod = new WebAssembly.Module(bytes);
    const id = allocHandleId();
    const imports = {
      flick_vm: {
        prim_binary(opIdx, left, right) {
          return primBridge ? primBridge.dispatch(id, 0, opIdx | 0, left, right, 0) : 0n;
        },
        prim_intrinsic(kindIdx, argc) {
          return primBridge ? primBridge.dispatch(id, 1, kindIdx | 0, 0n, 0n, argc | 0) : 0n;
        },
        prim_match(patIdx, obj, flagOnly) {
          return primBridge ? primBridge.dispatch(id, 2, patIdx | 0, obj, 0n, flagOnly | 0) : 0n;
        },
        prim_record_update(uid, obj, count) {
          return primBridge ? primBridge.dispatch(id, 3, uid | 0, obj, 0n, count | 0) : 0n;
        },
      },
    };
    const inst = new WebAssembly.Instance(mod, imports);
    const ex = inst.exports;
    const memory = ex.memory;
    const alloc = ex.__arena_alloc;
    const reset = ex.__reset_state;
    const gArenaPtr = ex.__arena_ptr;
    const gBailout = ex.__bailout_code;
    const gUnwindLoop = ex.__unwind_loop;
    const gFuel = ex.__fuel;
    if (
      !(memory instanceof WebAssembly.Memory) ||
      typeof alloc !== "function" ||
      typeof reset !== "function" ||
      !gArenaPtr ||
      !gBailout ||
      !gUnwindLoop ||
      !gFuel
    ) {
      return 0;
    }
    const userGlobals = new Map();
    for (let i = 0; i < globalIds.length; i++) {
      const gid = globalIds[i] >>> 0;
      const g = ex[`__g_${gid}`];
      if (g) userGlobals.set(gid, g);
    }
    const entries = new Map();
    for (let i = 0; i < entryCodes.length; i++) {
      const code = entryCodes[i] >>> 0;
      const fn = ex[`entry_${code}`];
      if (typeof fn === "function") entries.set(code, fn);
    }
    const buf = memory.buffer;
    regionHandles.set(id, {
      instance: inst,
      memory,
      dv: new DataView(buf),
      u8: new Uint8Array(buf),
      alloc,
      reset,
      initialArenaPtr: gArenaPtr.value | 0,
      gBailout,
      gUnwindLoop,
      gFuel,
      userGlobals,
      entries,
    });
    return id;
  } catch (_err) {
    return 0;
  }
}

export function region_drop(id) {
  regionHandles.delete(id);
}

export function region_reset_state(id, fuel, hookFlags, stackBudget) {
  const h = regionHandles.get(id);
  if (!h) return false;
  try {
    ensureViews(h);
    h.reset(
      h.initialArenaPtr,
      h.u8.byteLength | 0,
      fuel,
      hookFlags | 0,
      stackBudget | 0,
    );
    return true;
  } catch (_err) {
    return false;
  }
}

export function region_set_user_global(id, gid, val) {
  const h = regionHandles.get(id);
  if (!h) return;
  const g = h.userGlobals.get(gid >>> 0);
  if (g) g.value = val;
}

export function region_call_entry(id, code, args) {
  const h = regionHandles.get(id);
  if (!h) return undefined;
  const fn = h.entries.get(code >>> 0);
  if (!fn) return undefined;
  try {
    switch (args.length) {
      case 0:
        return fn();
      case 1:
        return fn(args[0]);
      case 2:
        return fn(args[0], args[1]);
      case 3:
        return fn(args[0], args[1], args[2]);
      case 4:
        return fn(args[0], args[1], args[2], args[3]);
      default:
        return fn(...args);
    }
  } catch (_err) {
    return undefined;
  }
}

export function region_alloc(id, size) {
  const h = regionHandles.get(id);
  if (!h) return undefined;
  try {
    const ptr = h.alloc(size | 0) | 0;
    ensureViews(h);
    return ptr;
  } catch (_err) {
    return undefined;
  }
}

export function region_read_u32(id, off) {
  const h = regionHandles.get(id);
  if (!h) return undefined;
  ensureViews(h);
  const o = off >>> 0;
  if (o + 4 > h.u8.byteLength) return undefined;
  return h.dv.getUint32(o, true);
}

export function region_read_u64(id, off) {
  const h = regionHandles.get(id);
  if (!h) return undefined;
  ensureViews(h);
  const o = off >>> 0;
  if (o + 8 > h.u8.byteLength) return undefined;
  return h.dv.getBigUint64(o, true);
}

export function region_read_bytes_into(id, off, dst) {
  const h = regionHandles.get(id);
  if (!h) return false;
  ensureViews(h);
  const o = off >>> 0;
  if (o + dst.length > h.u8.byteLength) return false;
  dst.set(h.u8.subarray(o, o + dst.length));
  return true;
}

export function region_write_u32(id, off, val) {
  const h = regionHandles.get(id);
  if (!h) return;
  ensureViews(h);
  const o = off >>> 0;
  if (o + 4 <= h.u8.byteLength) {
    h.dv.setUint32(o, val >>> 0, true);
  }
}

export function region_write_u64(id, off, val) {
  const h = regionHandles.get(id);
  if (!h) return;
  ensureViews(h);
  const o = off >>> 0;
  if (o + 8 <= h.u8.byteLength) {
    h.dv.setBigUint64(o, val, true);
  }
}

export function region_write_bytes(id, off, bytes) {
  const h = regionHandles.get(id);
  if (!h) return;
  ensureViews(h);
  const o = off >>> 0;
  if (o + bytes.length <= h.u8.byteLength) {
    h.u8.set(bytes, o);
  }
}

export function region_get_bailout(id) {
  const h = regionHandles.get(id);
  return h ? (h.gBailout.value | 0) : 0;
}

export function region_set_bailout(id, code) {
  const h = regionHandles.get(id);
  if (h) h.gBailout.value = code | 0;
}

export function region_get_unwind_loop(id) {
  const h = regionHandles.get(id);
  return h ? (h.gUnwindLoop.value | 0) : -1;
}

export function region_get_fuel(id) {
  const h = regionHandles.get(id);
  return h ? h.gFuel.value : 0n;
}

export function region_set_fuel(id, val) {
  const h = regionHandles.get(id);
  if (h) h.gFuel.value = val;
}

export function active_handle_count() {
  return (loopHandles.size + regionHandles.size) >>> 0;
}
"#)]
extern "C" {
    pub(crate) fn register_region_bridge(bridge: RegionPrimBridge);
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
    pub(crate) fn region_instantiate(bytes: &[u8], global_ids: &[u32], entry_codes: &[u32]) -> u32;
    pub(crate) fn region_drop(id: u32);
    pub(crate) fn region_reset_state(
        id: u32,
        fuel: i64,
        hook_flags: i32,
        stack_budget: i32,
    ) -> bool;
    pub(crate) fn region_set_user_global(id: u32, gid: u32, val: i64);
    pub(crate) fn region_call_entry(id: u32, code: u32, args: &[i64]) -> Option<i64>;
    pub(crate) fn region_alloc(id: u32, size: i32) -> Option<i32>;
    pub(crate) fn region_read_u32(id: u32, off: u32) -> Option<u32>;
    pub(crate) fn region_read_u64(id: u32, off: u32) -> Option<u64>;
    pub(crate) fn region_read_bytes_into(id: u32, off: u32, dst: &mut [u8]) -> bool;
    pub(crate) fn region_write_u32(id: u32, off: u32, val: u32);
    pub(crate) fn region_write_u64(id: u32, off: u32, val: u64);
    pub(crate) fn region_write_bytes(id: u32, off: u32, bytes: &[u8]);
    pub(crate) fn region_get_bailout(id: u32) -> i32;
    pub(crate) fn region_set_bailout(id: u32, code: i32);
    pub(crate) fn region_get_unwind_loop(id: u32) -> i32;
    pub(crate) fn region_get_fuel(id: u32) -> i64;
    pub(crate) fn region_set_fuel(id: u32, val: i64);
    pub(crate) fn active_handle_count() -> u32;
}
