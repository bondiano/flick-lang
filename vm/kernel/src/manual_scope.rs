//! Shared manual scope ownership (`OwnerNew`, `OwnerRun`, `OwnerClose`) and
//! captured service/fiber-ref environment helpers (`EnvCapture`, `EnvRun`).

use std::collections::BTreeMap;

use flick_vm_core::{Data, Error, Heap, Value};

/// Unpacked services, fiber-refs, and rooted task from `Data::CapturedEnv`.
pub struct CapturedEnvRun {
    pub services: Vec<Value>,
    pub refs: BTreeMap<String, Value>,
    pub task: Value,
}

/// Validates a `Data::CapturedEnv` object and duplicates its captured services
/// and fiber-refs for restoration onto the active fiber.
pub fn unpack_captured_env(
    heap: &mut Heap,
    env_val: Value,
    task: Value,
) -> Result<CapturedEnvRun, Error> {
    let (svc_reps, ref_reps) = {
        let Value::Object(tok) = &env_val else {
            heap.drop_values(vec![env_val, task])?;
            return Err(Error::ExpectedContext);
        };
        let Data::CapturedEnv { services, refs } = &heap.object(tok.id())?.data else {
            heap.drop_values(vec![env_val, task])?;
            return Err(Error::ExpectedContext);
        };
        (
            services
                .iter()
                .map(Value::representation)
                .collect::<Vec<_>>(),
            refs.iter()
                .map(|(k, v)| (k.clone(), v.representation()))
                .collect::<Vec<_>>(),
        )
    };
    let mut services = Vec::with_capacity(svc_reps.len());
    for rep in svc_reps {
        match heap.dup(&rep) {
            Ok(v) => services.push(v),
            Err(err) => {
                heap.drop_values(services)?;
                heap.drop_values(vec![env_val, task])?;
                return Err(err);
            }
        }
    }
    let mut refs = BTreeMap::new();
    for (k, rep) in ref_reps {
        match heap.dup(&rep) {
            Ok(v) => {
                refs.insert(k, v);
            }
            Err(err) => {
                heap.drop_values(services)?;
                heap.drop_values(refs.into_values().collect())?;
                heap.drop_values(vec![env_val, task])?;
                return Err(err);
            }
        }
    }
    heap.drop_value(env_val)?;
    Ok(CapturedEnvRun {
        services,
        refs,
        task,
    })
}
