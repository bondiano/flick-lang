//! Embedder host-function registry, signature validation, and `reference` callback bridge.

use std::collections::{BTreeMap, BTreeSet};

use flick_core::iface::Interface;
use flick_core::ir::memory::ForeignCallSpec;
use flick_core::types::Type;

use super::device::Service;
use super::error::{EmbedError, HostCallContext, HostCallOutcome, HostTaskId};
use super::lease::{Flight, HostLease};
use super::marshal::to_heap_value;
use super::signature::{RequiredHostBinding, same_signature};
use super::value::{EmbedValue, from_heap_value};
use crate::reference::{EmbedHostBridge, EmbedHostResult, Error, Heap, Value};
use crate::sandbox::is_embed_host_module;

type HostCallback =
    Box<dyn FnMut(&mut HostCallContext<'_>, &[EmbedValue]) -> Result<HostCallOutcome, String>>;

struct RegisteredHostFn {
    signature: String,
    callback: HostCallback,
}

/// A host task the program waits for.
struct PendingTask {
    return_type: Option<Type>,
    /// What the host works with until it ends each.
    flights: Vec<Flight>,
}

type CancelListener = Box<dyn FnMut(HostTaskId)>;

/// Registry of host callbacks (`"host"` / `"host:<ns>"`) and loaded image
/// binding metadata for [`super::EmbeddedVm`].
pub(crate) struct HostRegistry {
    registered: BTreeMap<(String, String), RegisteredHostFn>,
    required_bindings: Vec<RequiredHostBinding>,
    next_task_id: u64,
    pending_tasks: BTreeMap<u64, PendingTask>,
    pub(crate) on_cancel: Option<CancelListener>,
    /// The namespaces of the manifest, once the host has set one.
    offered: Option<BTreeSet<&'static str>>,
}

impl Default for HostRegistry {
    fn default() -> Self {
        Self::new()
    }
}

impl HostRegistry {
    pub(crate) fn new() -> Self {
        Self {
            registered: BTreeMap::new(),
            required_bindings: Vec::new(),
            next_task_id: 1,
            pending_tasks: BTreeMap::new(),
            on_cancel: None,
            offered: None,
        }
    }

    /// Whether every function of `services` is registered with its type.
    pub(crate) fn check_registered(&self, services: &[Service]) -> Result<(), EmbedError> {
        for service in services {
            for &(function, signature) in service.functions {
                let key = (service.namespace.to_owned(), function.to_owned());
                let Some(registered) = self.registered.get(&key) else {
                    return Err(EmbedError::IncompleteService {
                        service: key.0,
                        function: key.1,
                    });
                };
                if !same_signature(signature, &registered.signature) {
                    return Err(EmbedError::SignatureMismatch {
                        binding: format!("{}.{}", key.0, key.1),
                        expected: signature.to_owned(),
                        actual: registered.signature.clone(),
                    });
                }
            }
        }
        Ok(())
    }

    /// Lets programs call `services` and no others.
    pub(crate) fn offer(&mut self, services: &[Service]) {
        self.offered = Some(services.iter().map(|it| it.namespace).collect());
    }

    /// Refuses a call the host cannot answer, before the program runs.
    pub(crate) fn check_call(&self, from: String, name: String) -> Result<(), EmbedError> {
        let offered = self.offered.as_ref();
        if offered.is_some_and(|offered| !offered.contains(from.as_str())) {
            return Err(EmbedError::MissingService {
                service: from,
                function: name,
            });
        }
        let key = (from, name);
        if self.registered.contains_key(&key) {
            return Ok(());
        }
        Err(EmbedError::UnboundHostFunction {
            from: key.0,
            name: key.1,
        })
    }

    pub(crate) fn register<F>(
        &mut self,
        from: String,
        name: String,
        signature: String,
        callback: F,
    ) -> Result<(), EmbedError>
    where
        F: FnMut(&mut HostCallContext<'_>, &[EmbedValue]) -> Result<HostCallOutcome, String>
            + 'static,
    {
        self.validate_registration(&from, &name, &signature)?;
        self.registered.insert(
            (from, name),
            RegisteredHostFn {
                signature,
                callback: Box::new(callback),
            },
        );
        Ok(())
    }

    pub(super) fn validate_registration(
        &self,
        from: &str,
        name: &str,
        signature: &str,
    ) -> Result<(), EmbedError> {
        if !is_embed_host_module(Some(from)) {
            return Err(EmbedError::HostError(format!(
                "invalid host module `{from}`: expected `host` or `host:<namespace>`"
            )));
        }
        if name.is_empty() {
            return Err(EmbedError::HostError(
                "host function name must not be empty".to_owned(),
            ));
        }
        if signature.trim().is_empty() {
            return Err(EmbedError::HostError(format!(
                "host function `{from}`.`{name}` requires a non-empty Flick signature"
            )));
        }
        for binding in &self.required_bindings {
            if binding.from == from
                && binding.name == name
                && let Some(expected) = &binding.display_type
                && !same_signature(expected, signature)
            {
                return Err(EmbedError::SignatureMismatch {
                    binding: format!("{}.{}", binding.module, binding.flick_name),
                    expected: expected.clone(),
                    actual: signature.to_owned(),
                });
            }
        }
        Ok(())
    }

    /// Validates all host bindings required by an incoming image against any
    /// already-registered host callbacks BEFORE loading the image.
    pub(crate) fn validate_image_bindings(
        &self,
        bindings: &[RequiredHostBinding],
    ) -> Result<(), EmbedError> {
        for binding in bindings {
            if binding.dicts != 0 {
                return Err(EmbedError::HostError(format!(
                    "host binding `{}.{}` takes class dictionaries, which are not supported across the embedder boundary",
                    binding.module, binding.flick_name
                )));
            }
            if let Some(reg) = self
                .registered
                .get(&(binding.from.clone(), binding.name.clone()))
                && let Some(expected) = &binding.display_type
                && !same_signature(expected, &reg.signature)
            {
                return Err(EmbedError::SignatureMismatch {
                    binding: format!("{}.{}", binding.module, binding.flick_name),
                    expected: expected.clone(),
                    actual: reg.signature.clone(),
                });
            }
        }
        Ok(())
    }

    pub(crate) fn add_required_bindings(&mut self, bindings: Vec<RequiredHostBinding>) {
        self.required_bindings.extend(bindings);
    }

    pub(crate) fn return_type_for(&self, from: &str, name: &str, module: &str) -> Option<Type> {
        self.required_bindings
            .iter()
            .find(|b| b.from == from && b.name == name && b.module == module)
            .or_else(|| {
                self.required_bindings
                    .iter()
                    .find(|b| b.from == from && b.name == name)
            })
            .and_then(|b| b.return_type.clone())
    }

    pub(crate) fn pending_return_type(&self, task_id: u64) -> Option<&Type> {
        self.pending_tasks
            .get(&task_id)
            .and_then(|task| task.return_type.as_ref())
    }

    /// Refuses the answer to a task whose host operation still has a lease:
    /// the program would use the slot at the same time.
    pub(crate) fn check_leases(&self, id: HostTaskId, heap: &mut Heap) -> Result<(), EmbedError> {
        let task = self.pending_tasks.get(&id.as_u64());
        let mut flights = task.into_iter().flat_map(|task| &task.flights);
        if flights.any(|flight| flight.goes_on(heap)) {
            return Err(EmbedError::HostError(format!(
                "{id} still has a lease; call complete_lease() first"
            )));
        }
        Ok(())
    }

    pub(crate) fn remove_pending_task(&mut self, task_id: u64) {
        self.pending_tasks.remove(&task_id);
    }

    pub(crate) fn clear_pending_tasks(&mut self) {
        self.pending_tasks.clear();
    }
}

/// Short-lived dispatcher pairing `&mut HostRegistry` with loaded module
/// interfaces during one bounded VM step slice.
pub(crate) struct HostDispatch<'a> {
    pub(crate) registry: &'a mut HostRegistry,
    pub(crate) interfaces: &'a BTreeMap<String, Interface>,
    /// Whether the call goes on later, so that a host function may suspend it.
    pub(crate) resumes: bool,
}

impl EmbedHostBridge for HostDispatch<'_> {
    fn cancelled(&mut self, task_id: u64) {
        self.registry.remove_pending_task(task_id);
        if let Some(listener) = &mut self.registry.on_cancel {
            listener(HostTaskId::new(task_id));
        }
    }

    fn invoke(
        &mut self,
        heap: &mut Heap,
        spec: &ForeignCallSpec,
        args: &[Value],
    ) -> Result<EmbedHostResult, Error> {
        let from = spec.from.as_deref().unwrap_or("host");
        let expected_ret = self
            .registry
            .return_type_for(from, &spec.name, &spec.module);
        let key = (from.to_owned(), spec.name.clone());
        if !self.registry.registered.contains_key(&key) {
            return Err(Error::UnboundHostFunction {
                from: from.to_owned(),
                name: spec.name.clone(),
            });
        }
        let mut flights = Vec::new();
        let embed_args = (args.iter())
            .map(|arg| match arg {
                Value::ArenaView(lease) => {
                    let lease = HostLease::hand_over(heap, lease)?;
                    flights.push(lease.flight);
                    Ok(EmbedValue::Lease(lease))
                }
                _ => from_heap_value(heap, arg),
            })
            .collect::<Result<Vec<_>, _>>()
            .map_err(|err| Error::HostCall(err.to_string()));
        let outcome = embed_args.map(|embed_args| {
            let next_task_id = &mut self.registry.next_task_id;
            let entry = self
                .registry
                .registered
                .get_mut(&key)
                .expect("checked registered host function");
            let mut ctx = HostCallContext::new(from, &spec.name, next_task_id);
            (entry.callback)(&mut ctx, &embed_args)
        });
        // Only a call that suspends leaves the host at work with a slot.
        if !matches!(outcome, Ok(Ok(HostCallOutcome::Suspend(_)))) {
            for flight in flights.drain(..) {
                flight.end(heap, &[]);
            }
        }
        let call_outcome = match outcome? {
            Ok(o) => o,
            Err(msg) => return Ok(EmbedHostResult::Fault(msg)),
        };
        match call_outcome {
            HostCallOutcome::Ready(val) => {
                let context = format!("return value of host function `{from}`.`{}`", spec.name);
                let heap_val =
                    to_heap_value(heap, &val, expected_ret.as_ref(), self.interfaces, &context)
                        .map_err(embed_err_to_reference)?;
                Ok(EmbedHostResult::Ready(heap_val))
            }
            HostCallOutcome::TypedError(err_val) => {
                let context = format!("typed error of host function `{from}`.`{}`", spec.name);
                let heap_val = to_heap_value(heap, &err_val, None, self.interfaces, &context)
                    .map_err(embed_err_to_reference)?;
                Ok(EmbedHostResult::TypedError(heap_val))
            }
            HostCallOutcome::Suspend(_) if !self.resumes => Ok(EmbedHostResult::Fault(format!(
                "`{from}`.`{}` suspended a call that the host gave up",
                spec.name
            ))),
            HostCallOutcome::Suspend(task_id) => {
                let raw = task_id.as_u64();
                if raw == 0 {
                    return Err(Error::HostCall("host task id must be non-zero".to_owned()));
                }
                if self.registry.pending_tasks.contains_key(&raw) {
                    return Err(Error::HostCall(format!(
                        "duplicate pending host task id {raw}"
                    )));
                }
                let task = PendingTask {
                    return_type: expected_ret,
                    flights,
                };
                self.registry.pending_tasks.insert(raw, task);
                Ok(EmbedHostResult::Suspend(raw))
            }
            HostCallOutcome::Fault(msg) => Ok(EmbedHostResult::Fault(msg)),
        }
    }
}

fn embed_err_to_reference(err: EmbedError) -> Error {
    match err {
        EmbedError::LimitExceeded(kind) => Error::LimitExceeded(kind),
        EmbedError::CapabilityDenied {
            capability,
            binding,
        } => Error::CapabilityDenied {
            capability,
            binding,
        },
        EmbedError::UnboundHostFunction { from, name } => Error::UnboundHostFunction { from, name },
        other => Error::HostCall(other.to_string()),
    }
}
