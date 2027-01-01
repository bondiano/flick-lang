//! A compiled backend component with its linkers, kept per process by digest,
//! and how one call instantiates it in a fresh store.

use std::sync::{Arc, Mutex, PoisonError};
use std::time::Instant;

use flick_wasmtime_host::{Cancellation, describe_trap, prepare};
use wasmtime::component::{Component, HasSelf, Linker};
use wasmtime::{Engine, Store};

use super::super::runtime::on_call_stack;
use super::super::session as host_session;
use super::super::units::{self as host_units, bindings::UnitEmissionPre};
use super::cpu::thread_time;
use super::{Budget, State, bindings, convert};
use crate::{BackendPin, CallTimings, Descriptor};

pub(super) struct Image {
    sha256: String,
    pub(super) component: Component,
    /// The component linked once; each call instantiates it in a fresh store.
    pre: bindings::BackendPre<State>,
    pub(super) session_linker: Option<Linker<State>>,
    /// The same component, linked for its calls in units.
    pub(super) units: Option<UnitEmissionPre<State>>,
}

impl Image {
    pub(super) fn load(engine: &Engine, digest: &str, bytes: &[u8]) -> Result<Arc<Self>, String> {
        static KEPT: Mutex<Vec<Arc<Image>>> = Mutex::new(Vec::new());
        let find = |images: &mut Vec<Arc<Image>>| {
            images
                .iter()
                .position(|image| {
                    image.sha256 == digest && Engine::same(image.component.engine(), engine)
                })
                .map(|at| images.remove(at))
        };
        {
            let mut images = KEPT.lock().unwrap_or_else(PoisonError::into_inner);
            if let Some(image) = find(&mut images) {
                images.insert(0, image.clone());
                return Ok(image);
            }
        }
        let component =
            Component::new(engine, bytes).map_err(|e| format!("not a backend component: {e}"))?;
        let inputs_abi = format!("flick:backend/inputs@{}", crate::VERSION);
        let types_abi = format!("flick:backend/types@{}", crate::VERSION);
        let spans_abi = format!("flick:backend/spans@{}", crate::VERSION);
        let known = [inputs_abi, types_abi, spans_abi];
        for (name, _) in component.component_type().imports(engine) {
            if name.starts_with("flick:backend/") && known.iter().all(|abi| name != abi) {
                return Err(format!("incompatible backend import `{name}`"));
            }
        }
        let mut linker = Linker::new(engine);
        linker.allow_shadowing(true);
        linker
            .define_unknown_imports_as_traps(&component)
            .map_err(|e| e.to_string())?;
        bindings::Backend::add_to_linker::<State, HasSelf<State>>(&mut linker, |s| s)
            .map_err(|e| e.to_string())?;
        let session_linker = host_session::build_linker(engine, &component)?;
        let units = host_units::link(engine, &component, &linker)?;
        let pre = linker
            .instantiate_pre(&component)
            .and_then(bindings::BackendPre::new)
            .map_err(|e| e.to_string())?;
        let image = Arc::new(Self {
            sha256: digest.into(),
            component,
            pre,
            session_linker,
            units,
        });
        let mut images = KEPT.lock().unwrap_or_else(PoisonError::into_inner);
        let image = find(&mut images).unwrap_or(image);
        images.insert(0, image.clone());
        images.truncate(8);
        Ok(image)
    }

    pub(super) fn resolve_descriptor(
        &self,
        pin: &BackendPin,
        cached: Option<Descriptor>,
        budget: Budget,
        cancellation: &Cancellation,
    ) -> Result<Descriptor, String> {
        if let Some(d) = cached
            && d.identity == pin.identity
            && crate::validate_options(&d).is_ok()
        {
            return Ok(d);
        }
        let state = State::empty(budget, cancellation)?;
        let d =
            convert::descriptor(self.call(state, budget, cancellation, |i, s| i.call_describe(s))?);
        if d.identity != pin.identity {
            return Err("backend descriptor does not match its pinned id and version".into());
        }
        crate::validate_options(&d)?;
        Ok(d)
    }

    pub(super) fn call<T: Send>(
        &self,
        state: State,
        budget: Budget,
        cancellation: &Cancellation,
        call: impl FnOnce(&bindings::Backend, &mut Store<State>) -> wasmtime::Result<T> + Send,
    ) -> Result<T, String> {
        self.call_timed(
            state,
            budget,
            cancellation,
            call,
            describe_trap,
            &mut CallTimings::default(),
        )
    }

    /// [`Self::call`], recording its instantiation and the guest's own work.
    /// The guest runs on a thread of its own, whatever stack the caller has.
    pub(super) fn call_timed<T: Send>(
        &self,
        state: State,
        budget: Budget,
        cancellation: &Cancellation,
        call: impl FnOnce(&bindings::Backend, &mut Store<State>) -> wasmtime::Result<T> + Send,
        trap: impl Fn(&wasmtime::Error) -> String + Sync,
        timed: &mut CallTimings,
    ) -> Result<T, String> {
        on_call_stack(|| {
            let started = Instant::now();
            let mut store = Store::new(self.component.engine(), state);
            store.limiter(|state| state);
            prepare(&mut store, budget.fuel, budget.output).map_err(|e| trap(&e))?;
            let _active = cancellation.enter(&mut store)?;
            let instance = self.pre.instantiate(&mut store).map_err(|e| trap(&e))?;
            timed.instantiate = started.elapsed();
            let ran = thread_time();
            let called = Instant::now();
            if let Some(listener) = &mut store.data_mut().listener {
                listener.start(called);
            }
            let result = call(&instance, &mut store);
            timed.guest = called.elapsed();
            timed.cpu = ran.and_then(|ran| thread_time()?.checked_sub(ran));
            let listener = store.data_mut().listener.take();
            timed.spans = listener.map(|listener| listener.end(timed.guest));
            let result =
                result.map_err(|e| store.data().violation.clone().unwrap_or_else(|| trap(&e)))?;
            if let Some(violation) = store.data().violation.as_ref() {
                return Err(violation.clone());
            }
            Ok(result)
        })
    }
}
