//! Shared manual scope ownership (`OwnerNew`, `OwnerRun`, `OwnerClose`) and
//! captured service/fiber-ref environment helpers (`EnvCapture`, `EnvRun`).

use std::collections::BTreeMap;

use flick_vm_core::{Error, Value};

use crate::kernel_heap_rt::KernelRuntimeHeap;

/// Unpacked services, fiber-refs, and rooted task from `CapturedEnv`.
pub struct CapturedEnvRun<V = Value> {
    pub services: Vec<V>,
    pub refs: BTreeMap<String, V>,
    pub task: V,
}

/// Validates a `CapturedEnv` object and duplicates its captured services
/// and fiber-refs for restoration onto the active fiber.
pub fn unpack_captured_env<H: KernelRuntimeHeap>(
    heap: &mut H,
    env_val: H::Val,
    task: H::Val,
) -> Result<CapturedEnvRun<H::Val>, Error> {
    let (services, refs) = match heap.k_captured_env_parts(&env_val) {
        Ok(parts) => parts,
        Err(err) => {
            heap.k_drop_values(vec![env_val, task])?;
            return Err(err);
        }
    };
    heap.k_drop(env_val)?;
    Ok(CapturedEnvRun {
        services,
        refs,
        task,
    })
}
