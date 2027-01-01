//! The calls of `flick:backend/units@0.1.0`.

use std::mem;
use std::num::NonZeroU64;
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

use flick_wasmtime_host::{describe_trap, prepare};
use wasmtime::Store;

use super::super::runtime::on_call_stack;
use super::super::units::bindings::UnitEmission;
use super::super::units::bindings::exports::flick::backend::units as wire;
use super::{State, WasmBackend, bindings, convert};
use crate::units::{
    BackendUnits, Conclusion, EmissionPlan, EmittedUnit, ModuleOutline, ModuleSummary, Offer,
    PlannedUnit, Remainder, UNITS_CAPABILITY, UnitReport,
};
use crate::{Artifact, BuildRequest, Descriptor, Diagnostic, Inputs, VERSION};

type Answer<T> = Result<T, Vec<bindings::flick::backend::types::Diagnostic>>;

/// The instances that wait for another unit of their build.
pub(super) type Idle = Mutex<Vec<(Store<State>, UnitEmission)>>;

impl State {
    /// The state of the next call of an instance, which keeps its memory.
    fn renew(&mut self, mut next: Self) {
        mem::swap(&mut self.limits, &mut next.limits);
        *self = next;
    }
}

impl WasmBackend {
    /// The same component for the units of one build, which has thousands of
    /// them: an instance serves one after another, and goes with this value.
    #[must_use]
    pub fn for_build(&self) -> Self {
        Self {
            pin: self.pin.clone(),
            descriptor: self.descriptor.clone(),
            image: Arc::clone(&self.image),
            budget: self.budget,
            generation_fuel: self.generation_fuel,
            cancellation: self.cancellation.clone(),
            last_call: Mutex::new(None),
            idle: Idle::default(),
        }
    }

    /// Share the verified image without changing the backend cached by pin.
    /// Only the generation, whole or in units, uses the new fuel limit.
    #[must_use]
    pub fn with_generation_fuel(&self, fuel: NonZeroU64) -> Self {
        Self {
            generation_fuel: fuel.get(),
            ..self.for_build()
        }
    }

    fn idle(&self) -> MutexGuard<'_, Vec<(Store<State>, UnitEmission)>> {
        self.idle.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn unit_call<T: Send>(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
        call: impl FnOnce(&UnitEmission, &mut Store<State>) -> wasmtime::Result<Answer<T>> + Send,
    ) -> Result<T, Vec<Diagnostic>> {
        let Some(units) = &self.image.units else {
            return Err(self.failure("unit", "the component exports no units"));
        };
        let state = self.prepare_generation(request, inputs)?.state;
        let trap = |e: &wasmtime::Error| describe_trap(e);
        let answer = on_call_stack(|| {
            let waiting = self.idle().pop();
            let (mut store, instance) = if let Some((mut store, instance)) = waiting {
                store.data_mut().renew(state);
                (store, Some(instance))
            } else {
                let mut store = Store::new(self.image.component.engine(), state);
                store.limiter(|state| &mut state.limits);
                (store, None)
            };
            let output = self.budget.output;
            prepare(&mut store, self.generation_fuel, output).map_err(|e| trap(&e))?;
            let active = self.cancellation.enter(&mut store)?;
            let instance = match instance {
                Some(instance) => instance,
                None => units.instantiate(&mut store).map_err(|e| trap(&e))?,
            };
            let answer = call(&instance, &mut store);
            drop(active);
            let violation = store.data().violation.clone();
            let answer = answer.map_err(|e| violation.clone().unwrap_or_else(|| trap(&e)))?;
            if let Some(violation) = violation {
                return Err(violation);
            }
            // one that failed is not used again
            self.idle().push((store, instance));
            Ok(answer)
        });
        match answer {
            Ok(Ok(answer)) => Ok(answer),
            Ok(Err(diagnostics)) => Err(convert::diagnostics(diagnostics)),
            Err(error) => Err(self.failure("unit", &error)),
        }
    }
}

impl BackendUnits for WasmBackend {
    fn summarize(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> Result<ModuleOutline, Vec<Diagnostic>> {
        let wire = convert::request(request);
        let outline = self.unit_call(request, inputs, |i, store| {
            i.flick_backend_units().call_summarize(store, &wire)
        })?;
        Ok(ModuleOutline {
            summary: outline.summary,
            offers: offers(outline.offers),
        })
    }

    fn plan(
        &self,
        request: &BuildRequest,
        summaries: &[ModuleSummary],
        inputs: &mut dyn Inputs,
    ) -> Result<EmissionPlan, Vec<Diagnostic>> {
        let wire = convert::request(request);
        let summaries: Vec<_> = (summaries.iter())
            .map(|s| wire::ModuleSummary {
                module: s.module.clone(),
                summary: s.summary.clone(),
            })
            .collect();
        self.unit_call(request, inputs, |i, store| {
            i.flick_backend_units().call_plan(store, &wire, &summaries)
        })
        .map(plan)
    }

    fn emit(
        &self,
        request: &BuildRequest,
        facts: &[u8],
        inputs: &mut dyn Inputs,
    ) -> Result<EmittedUnit, Vec<Diagnostic>> {
        let wire = convert::request(request);
        let unit = self.unit_call(request, inputs, |i, store| {
            i.flick_backend_units().call_emit(store, &wire, facts)
        })?;
        let artifacts: Vec<Artifact> = convert::artifacts(unit.artifacts);
        Ok(EmittedUnit {
            artifacts,
            needs: unit.needs,
            report: unit.report,
            offers: offers(unit.offers),
        })
    }

    fn conclude(
        &self,
        request: &BuildRequest,
        facts: &[u8],
        reports: &[UnitReport],
        inputs: &mut dyn Inputs,
    ) -> Result<Conclusion, Vec<Diagnostic>> {
        let wire = convert::request(request);
        let reports: Vec<_> = (reports.iter())
            .map(|r| wire::UnitReport {
                module: r.module.clone(),
                report: r.report.clone(),
            })
            .collect();
        let concluded = self.unit_call(request, inputs, |i, store| {
            i.flick_backend_units()
                .call_conclude(store, &wire, facts, &reports)
        })?;
        Ok(match concluded {
            wire::Conclusion::Finished(result) => Conclusion::Finished(convert::result(result)),
            wire::Conclusion::More(more) => Conclusion::More(plan(more)),
        })
    }
}

fn offers(offers: Vec<wire::Offer>) -> Vec<Offer> {
    (offers.into_iter())
        .map(|wire::Offer { name, value }| Offer { name, value })
        .collect()
}

fn plan(plan: wire::EmissionPlan) -> EmissionPlan {
    EmissionPlan {
        units: (plan.units.into_iter())
            .map(|unit| PlannedUnit {
                module: unit.module,
                facts: unit.facts,
            })
            .collect(),
        roots: plan.roots,
        rest: match plan.rest {
            wire::Remainder::Known(result) => Remainder::Known(convert::result(result)),
            wire::Remainder::Closing(facts) => Remainder::Closing(facts),
        },
    }
}

/// A component that says it emits in units has to export their calls.
pub(super) fn check(descriptor: &Descriptor, exported: bool) -> Result<(), String> {
    let promised = (descriptor.capabilities.iter()).find(|c| c.name.starts_with(UNITS_CAPABILITY));
    match promised {
        Some(promised) if !exported => Err(format!(
            "backend `{}` declares the capability `{}` but does not export `flick:backend/units@{VERSION}`",
            descriptor.identity.id, promised.name
        )),
        _ => Ok(()),
    }
}
