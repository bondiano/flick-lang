//! Kernel-facing `FlatHeap` runtime operations for recovery markers, cause
//! combinators, concurrency handles, and layer evaluation.

use flick_core::ir::memory::{CodeId, LayerIntrinsic};

use super::cold::{ColdObject, FlatExitData, FlatLayerData, FlatStoredReason};
use super::heap::{FlatCause, FlatHeap};
use super::interners::{FieldId, ShapeId};
use super::layout::{
    OBJ_COLD, OBJ_CONTEXT, OBJ_FLAG_COLD_PAYLOAD, OBJ_LAYER, OBJ_RECORD, OBJ_RECOVERY, word0_flags,
    word0_kind, word1_aux_id,
};
use super::ops_runtime::FlatReason;
use super::val::FlatVal;
use crate::heap::{Data, Error};

pub(crate) const HOST_CTX_KEY: &str = "flick/bridge/HostContext";

#[derive(Clone, Debug)]
pub enum FlatLayerStep {
    Static,
    ForeignHandle { execution: usize, host_id: u64 },
    Dynamic { memo: bool, build: FlatVal },
    Fresh(FlatVal),
    Merge { left: FlatVal, right: FlatVal },
    MergeAll(Vec<FlatVal>),
    OrDie(FlatVal),
}

impl FlatHeap {
    pub fn recovery_marker(
        &self,
        execution: usize,
        value: FlatVal,
        id: usize,
        active: bool,
    ) -> Result<Option<FlatVal>, Error> {
        let ptr = self
            .check_ptr(value)
            .map_err(|_| Error::ExpectedRecoveryResult)?;
        if word0_kind(self.word0(ptr)) != OBJ_RECOVERY {
            return Err(Error::ExpectedRecoveryResult);
        }
        match self.cold_get(word1_aux_id(self.word1(ptr))) {
            Some(ColdObject::RecoveryResult {
                execution: ex,
                recovery_id,
                selected,
            }) => {
                if *ex != execution || *recovery_id != id || !active {
                    return Err(Error::ForeignRecoveryResult);
                }
                Ok(*selected)
            }
            _ => Err(Error::ExpectedRecoveryResult),
        }
    }

    pub fn alloc_cold_leaf(&mut self, data: Data) -> FlatVal {
        self.alloc_cold(OBJ_COLD, 0, ColdObject::Leaf(Box::new(data)))
    }

    pub fn leaf_id_of<F, E>(&self, val: FlatVal, mk_err: E, f: F) -> Result<usize, Error>
    where
        F: FnOnce(&Data) -> Option<usize>,
        E: FnOnce() -> Error,
    {
        let Ok(ptr) = self.check_ptr(val) else {
            return Err(mk_err());
        };
        if word0_kind(self.word0(ptr)) != OBJ_COLD {
            return Err(mk_err());
        }
        match self.cold_get(word1_aux_id(self.word1(ptr))) {
            Some(ColdObject::Leaf(d)) => f(d).ok_or_else(mk_err),
            _ => Err(mk_err()),
        }
    }

    pub fn alloc_masked_task(&mut self, target_mask: usize, task: FlatVal) -> FlatVal {
        self.alloc_cold(OBJ_COLD, 0, ColdObject::MaskedTask { target_mask, task })
    }

    pub fn alloc_task(
        &mut self,
        execution: usize,
        code: CodeId,
        captures: Vec<FlatVal>,
    ) -> FlatVal {
        self.alloc_cold(
            OBJ_COLD,
            0,
            ColdObject::Task {
                execution,
                code,
                captures,
            },
        )
    }

    pub fn alloc_captured_env(
        &mut self,
        services: Vec<FlatVal>,
        refs: crate::StringMap<FlatVal>,
    ) -> FlatVal {
        self.alloc_cold(OBJ_COLD, 0, ColdObject::CapturedEnv { services, refs })
    }

    pub fn captured_env_parts(
        &mut self,
        val: FlatVal,
    ) -> Result<(Vec<FlatVal>, crate::StringMap<FlatVal>), Error> {
        let ptr = self.check_ptr(val)?;
        if word0_kind(self.word0(ptr)) != OBJ_COLD {
            return Err(Error::ExpectedObject);
        }
        let (sv_reps, ref_reps) = match self.cold_get(word1_aux_id(self.word1(ptr))) {
            Some(ColdObject::CapturedEnv { services, refs }) => (services.clone(), refs.clone()),
            _ => return Err(Error::ExpectedObject),
        };
        let mut sv = Vec::with_capacity(sv_reps.len());
        for s in sv_reps {
            sv.push(self.dup(s)?);
        }
        let mut rv = crate::StringMap::new();
        for (k, v) in ref_reps {
            rv.insert(k, self.dup(v)?);
        }
        Ok((sv, rv))
    }

    pub fn alloc_exit_task(&mut self, ok: bool, payload: FlatVal) -> FlatVal {
        let ex = if ok {
            FlatExitData::Success(payload)
        } else {
            FlatExitData::Failure(payload)
        };
        self.alloc_cold(OBJ_COLD, 0, ColdObject::ExitTask(ex))
    }

    pub fn record_bool_field(&self, val: FlatVal, name: &str) -> bool {
        let Ok(ptr) = self.check_ptr(val) else {
            return false;
        };
        let w0 = self.word0(ptr);
        if word0_kind(w0) != OBJ_RECORD {
            return false;
        }
        let fid = FieldId::intern(name);
        if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
            let shape = ShapeId::from_raw(word1_aux_id(self.word1(ptr))).get();
            if let Some(slot) = shape.slot_of(fid) {
                return self.slot(ptr, slot).as_bool() == Some(true);
            }
        }
        false
    }

    pub fn join_causes(
        &mut self,
        left: &FlatCause,
        right: &FlatCause,
        fuel: &mut u64,
    ) -> Result<FlatCause, Error> {
        self.combine_causes_with(left, right, true, fuel)
    }

    pub fn concat_causes(
        &mut self,
        left: &FlatCause,
        right: &FlatCause,
        fuel: &mut u64,
    ) -> Result<FlatCause, Error> {
        self.combine_causes_with(left, right, false, fuel)
    }

    fn combine_causes_with(
        &mut self,
        left: &FlatCause,
        right: &FlatCause,
        dedup: bool,
        fuel: &mut u64,
    ) -> Result<FlatCause, Error> {
        if dedup {
            if self.cause_reasons(left)?.is_empty() {
                if *fuel == 0 {
                    return Err(Error::OutOfFuel);
                }
                *fuel -= 1;
                return self.dup_cause(right);
            }
            if self.cause_reasons(right)?.is_empty() {
                if *fuel == 0 {
                    return Err(Error::OutOfFuel);
                }
                *fuel -= 1;
                return self.dup_cause(left);
            }
        }
        let l: Vec<FlatStoredReason> = self.cause_reasons(left)?.to_vec();
        let r: Vec<FlatStoredReason> = self.cause_reasons(right)?.to_vec();
        let mut unique: Vec<FlatStoredReason> = Vec::with_capacity(l.len() + r.len());
        for sr in l.iter().chain(r.iter()) {
            if dedup && unique.iter().any(|ex| self.same_stored_reason(ex, sr)) {
                continue;
            }
            unique.push(sr.clone());
        }
        let mut reasons = Vec::with_capacity(unique.len());
        for sr in &unique {
            reasons.push(match sr {
                FlatStoredReason::Fail(v) => FlatReason::Fail(*v),
                FlatStoredReason::Die(v) => FlatReason::Die(*v),
                FlatStoredReason::Interrupt { fiber_id } => FlatReason::Interrupt {
                    fiber_id: *fiber_id,
                },
            });
        }
        self.cause(&reasons, fuel)
    }

    pub fn fails_to_dies_cause(
        &mut self,
        cause: &FlatCause,
        fuel: &mut u64,
    ) -> Result<FlatCause, Error> {
        let unwinds = self.cause_unwinds(cause)?;
        let src: Vec<FlatStoredReason> = self.cause_reasons(cause)?.to_vec();
        let mut reasons = Vec::with_capacity(src.len());
        for sr in &src {
            let signal = self.is_signal(sr);
            reasons.push(match sr {
                FlatStoredReason::Fail(_) if signal && !unwinds => continue,
                FlatStoredReason::Fail(v) if signal => FlatReason::Fail(*v),
                FlatStoredReason::Fail(v) | FlatStoredReason::Die(v) => FlatReason::Die(*v),
                FlatStoredReason::Interrupt { fiber_id } => FlatReason::Interrupt {
                    fiber_id: *fiber_id,
                },
            });
        }
        self.cause(&reasons, fuel)
    }

    pub fn without_interrupts_cause(
        &mut self,
        cause: &FlatCause,
        fuel: &mut u64,
    ) -> Result<Option<FlatCause>, Error> {
        let src: Vec<FlatStoredReason> = self.cause_reasons(cause)?.to_vec();
        let mut reasons = Vec::new();
        for sr in &src {
            match sr {
                FlatStoredReason::Fail(v) => reasons.push(FlatReason::Fail(*v)),
                FlatStoredReason::Die(v) => reasons.push(FlatReason::Die(*v)),
                FlatStoredReason::Interrupt { .. } => {}
            }
        }
        if reasons.is_empty() {
            return Ok(None);
        }
        self.cause(&reasons, fuel).map(Some)
    }

    pub fn strip_fail_and_add_interrupt(
        &mut self,
        prev: Option<&FlatCause>,
        fiber_id: Option<usize>,
        fuel: &mut u64,
    ) -> Result<FlatCause, Error> {
        let mut reasons = Vec::new();
        let mut has_int = false;
        let mut prev_reasons = Vec::new();
        if let Some(c) = prev {
            prev_reasons = self.cause_reasons(c)?.to_vec();
        }
        for sr in &prev_reasons {
            match sr {
                FlatStoredReason::Die(v) => reasons.push(FlatReason::Die(*v)),
                FlatStoredReason::Interrupt { fiber_id: fid } => {
                    if *fid == fiber_id {
                        has_int = true;
                    }
                    reasons.push(FlatReason::Interrupt { fiber_id: *fid });
                }
                FlatStoredReason::Fail(_) => {}
            }
        }
        if !has_int {
            reasons.push(FlatReason::Interrupt { fiber_id });
        }
        self.cause(&reasons, fuel)
    }

    pub fn ensure_layer(&self, val: FlatVal) -> Result<(), Error> {
        let ptr = self.check_ptr(val).map_err(|_| Error::ExpectedLayer)?;
        match word0_kind(self.word0(ptr)) {
            OBJ_LAYER => Ok(()),
            OBJ_COLD => match self.cold_get(word1_aux_id(self.word1(ptr))) {
                Some(ColdObject::Leaf(d)) if matches!(**d, Data::ForeignHandle { .. }) => Ok(()),
                _ => Err(Error::ExpectedLayer),
            },
            _ => Err(Error::ExpectedLayer),
        }
    }

    pub fn layer_is_static(&self, layer: FlatVal) -> Result<bool, Error> {
        let mut pending = vec![layer];
        while let Some(v) = pending.pop() {
            let ptr = self.check_ptr(v).map_err(|_| Error::ExpectedLayer)?;
            match word0_kind(self.word0(ptr)) {
                OBJ_COLD => match self.cold_get(word1_aux_id(self.word1(ptr))) {
                    Some(ColdObject::Leaf(d)) if matches!(**d, Data::ForeignHandle { .. }) => {
                        return Ok(false);
                    }
                    _ => return Err(Error::ExpectedLayer),
                },
                OBJ_LAYER => match self.cold_get(word1_aux_id(self.word1(ptr))) {
                    Some(ColdObject::Layer(data)) => match data {
                        FlatLayerData::Succeed { .. }
                        | FlatLayerData::Empty
                        | FlatLayerData::Context(_) => {}
                        FlatLayerData::Merge { left, right } => {
                            pending.push(*left);
                            pending.push(*right);
                        }
                        FlatLayerData::Dynamic { .. }
                        | FlatLayerData::Fresh(_)
                        | FlatLayerData::MergeAll(_)
                        | FlatLayerData::OrDie(_) => return Ok(false),
                    },
                    _ => return Err(Error::ExpectedLayer),
                },
                _ => return Err(Error::ExpectedLayer),
            }
        }
        Ok(true)
    }

    pub fn service_tag_key(&self, val: FlatVal) -> Result<String, Error> {
        let ptr = self.check_ptr(val).map_err(|_| Error::ExpectedServiceTag)?;
        match self.cold_get(word1_aux_id(self.word1(ptr))) {
            Some(ColdObject::ServiceTag { key } | ColdObject::ContextRef { key, .. }) => {
                Ok(key.clone())
            }
            _ => Err(Error::ExpectedServiceTag),
        }
    }

    pub fn lookup_layer_service(
        &mut self,
        layer: FlatVal,
        effect: &str,
        fuel: &mut u64,
    ) -> Result<Option<FlatVal>, Error> {
        enum Found {
            Hit(FlatVal),
            Push(FlatVal),
            PushTwo(FlatVal, FlatVal),
            CheckTag(FlatVal, FlatVal),
            None,
        }
        let mut pending = vec![layer];
        while let Some(cur) = pending.pop() {
            if *fuel == 0 {
                return Err(Error::OutOfFuel);
            }
            *fuel -= 1;
            let ptr = self.check_ptr(cur).map_err(|_| Error::ExpectedLayer)?;
            let kind = word0_kind(self.word0(ptr));
            let cold_idx = word1_aux_id(self.word1(ptr));
            let act = match kind {
                OBJ_CONTEXT => match self.cold_get(cold_idx) {
                    Some(ColdObject::Context(map)) => {
                        map.get(effect).copied().map_or(Found::None, Found::Hit)
                    }
                    _ => Found::None,
                },
                OBJ_COLD => Found::None,
                OBJ_LAYER => match self.cold_get(cold_idx) {
                    Some(ColdObject::Layer(FlatLayerData::Empty)) => Found::None,
                    Some(ColdObject::Layer(FlatLayerData::Context(ctx))) => Found::Push(*ctx),
                    Some(ColdObject::Layer(FlatLayerData::Merge { left, right })) => {
                        Found::PushTwo(*left, *right)
                    }
                    Some(ColdObject::Layer(FlatLayerData::Succeed {
                        tag,
                        implementation,
                    })) => Found::CheckTag(*tag, *implementation),
                    _ => return Err(Error::ExpectedLayer),
                },
                _ => return Err(Error::ExpectedLayer),
            };
            match act {
                Found::Hit(v) => return self.dup(v).map(Some),
                Found::Push(c) => pending.push(c),
                Found::PushTwo(l, r) => {
                    pending.push(l);
                    pending.push(r);
                }
                Found::CheckTag(tag, imp) => {
                    if self.service_tag_key(tag)? == effect {
                        return self.dup(imp).map(Some);
                    }
                }
                Found::None => {}
            }
        }
        Ok(None)
    }

    pub fn layer_build_step(&mut self, layer: FlatVal) -> Result<FlatLayerStep, Error> {
        let ptr = self.check_ptr(layer).map_err(|_| Error::ExpectedLayer)?;
        match word0_kind(self.word0(ptr)) {
            OBJ_COLD => match self.cold_get(word1_aux_id(self.word1(ptr))) {
                Some(ColdObject::Leaf(d)) => {
                    if let Data::ForeignHandle { execution, host_id } = &**d {
                        Ok(FlatLayerStep::ForeignHandle {
                            execution: *execution,
                            host_id: *host_id,
                        })
                    } else {
                        Err(Error::ExpectedLayer)
                    }
                }
                _ => Err(Error::ExpectedLayer),
            },
            OBJ_LAYER => {
                let raw = match self.cold_get(word1_aux_id(self.word1(ptr))) {
                    Some(ColdObject::Layer(l)) => l.clone(),
                    _ => return Err(Error::ExpectedLayer),
                };
                Ok(match raw {
                    FlatLayerData::Succeed { .. }
                    | FlatLayerData::Empty
                    | FlatLayerData::Context(_) => FlatLayerStep::Static,
                    FlatLayerData::Dynamic { memo, build } => FlatLayerStep::Dynamic {
                        memo,
                        build: self.dup(build)?,
                    },
                    FlatLayerData::Fresh(inner) => FlatLayerStep::Fresh(self.dup(inner)?),
                    FlatLayerData::OrDie(inner) => FlatLayerStep::OrDie(self.dup(inner)?),
                    FlatLayerData::Merge { left, right } => FlatLayerStep::Merge {
                        left: self.dup(left)?,
                        right: self.dup(right)?,
                    },
                    FlatLayerData::MergeAll(items) => {
                        let mut out = Vec::with_capacity(items.len());
                        for it in items {
                            out.push(self.dup(it)?);
                        }
                        FlatLayerStep::MergeAll(out)
                    }
                })
            }
            _ => Err(Error::ExpectedLayer),
        }
    }

    pub fn eval_layer_ctor(
        &mut self,
        op: LayerIntrinsic,
        scratch: &mut Vec<FlatVal>,
    ) -> Result<FlatVal, Error> {
        let data = match op {
            LayerIntrinsic::LayerEmpty => FlatLayerData::Empty,
            LayerIntrinsic::LayerSucceedContext => {
                let ctx = scratch.pop().expect("context");
                self.expect_context_map(ctx)?;
                FlatLayerData::Context(ctx)
            }
            LayerIntrinsic::LayerFromBuild => {
                let build = scratch.pop().expect("build fn");
                let Some(memo) = scratch.pop().expect("memo bool").as_bool() else {
                    self.drop_val(build)?;
                    return Err(Error::ExpectedBoolean);
                };
                FlatLayerData::Dynamic { memo, build }
            }
            LayerIntrinsic::LayerFresh => FlatLayerData::Fresh(scratch.pop().expect("layer")),
            LayerIntrinsic::LayerOrDie => FlatLayerData::OrDie(scratch.pop().expect("layer")),
            LayerIntrinsic::LayerMergeAll => {
                let rest = scratch.pop().expect("rest layers");
                let first = scratch.pop().expect("first layer");
                let mut all = vec![first];
                all.extend(self.clone_list_values(rest)?);
                self.drop_val(rest)?;
                FlatLayerData::MergeAll(all)
            }
            _ => unreachable!("non-constructor layer intrinsic"),
        };
        Ok(self.alloc_cold(OBJ_LAYER, 0, ColdObject::Layer(data)))
    }

    pub fn alloc_layer_succeed(&mut self, tag: FlatVal, implementation: FlatVal) -> FlatVal {
        self.alloc_cold(
            OBJ_LAYER,
            0,
            ColdObject::Layer(FlatLayerData::Succeed {
                tag,
                implementation,
            }),
        )
    }

    pub fn alloc_layer_merge(&mut self, left: FlatVal, right: FlatVal) -> FlatVal {
        self.alloc_cold(
            OBJ_LAYER,
            0,
            ColdObject::Layer(FlatLayerData::Merge { left, right }),
        )
    }
}
