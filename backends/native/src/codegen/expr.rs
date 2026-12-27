//! Shared LLVM IR expression, statement, Perceus ownership, and tail-call lowering
//! used identically by both `native/linux-x86_64` and freestanding `native/wasm32`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::rc::Rc;

use flick_backend_support::specialize::loop_range::LoopRangeProof;
use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SpecializedProgram, SymbolId};
use flick_ir::{OwnershipEvidence, Program, Span, StorageOp};

use super::CodegenError;
use super::collections::GenAccumulator;
use super::cps_analyze::CpsPlan;
use super::cps_handle::ResumeHandle;
use super::dense_simd::{ActiveDenseLoop, DenseScope};
use super::escape::DirectClosure;
use super::ir_writer::{FuncWriter, ModuleWriter};
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val, emit_retain_val};
use super::pattern::{InlineOpArm, TypeRegistry};
use super::runtime_calls::RuntimeEmitter;
use super::tail_trampoline::{FnSig, TailMode, TailPlan, extract_direct_call};
use super::types::LlvmType;
use super::unboxed::{UnboxedCatalog, emit_box_value, emit_unbox_value};

/// Tail-call dispatch context for the function currently being lowered.
pub enum TailContext {
    None,
    MustTail {
        scc_id: usize,
    },
    LoopSelf {
        self_sym: SymbolId,
        header_lbl: String,
        param_slots: Vec<(String, LlvmType)>,
    },
    TrampolineScc {
        scc_id: usize,
        dispatch_lbl: String,
        tag_slot: String,
        param_slots: Vec<(String, LlvmType)>,
    },
}

/// Active loop targets for `ControlLoop` / `LoopExit`.
pub(super) struct LoopTarget {
    pub cond_lbl: String,
    pub exit_lbl: String,
    pub res_slot: String,
    pub res_ty: LlvmType,
    pub var_scope_depth: usize,
}

/// Per-function lowering environment shared across expression helper modules.
pub struct FnLower<'a> {
    pub program: &'a Program,
    pub specialized: &'a SpecializedProgram,
    pub sigs: &'a BTreeMap<SymbolId, FnSig>,
    pub tail_plan: &'a TailPlan,
    pub registry: &'a TypeRegistry,
    pub cps_plan: &'a CpsPlan,
    pub catalog: &'a mut UnboxedCatalog,
    pub mw: &'a mut ModuleWriter,
    pub rt: &'a mut RuntimeEmitter,
    pub fw: FuncWriter,
    pub locals: BTreeMap<String, LlvmVal>,
    /// Currently live locals holding owned heap references (`Ptr` or `Agg` with `has_ptr`).
    pub owned: BTreeMap<String, LlvmVal>,
    /// Scalar-replaced (non-escaping) local closures in scope.
    pub direct_closures: BTreeMap<String, DirectClosure>,
    /// Mutable `var` stack slots: `name -> (alloca_ptr, LlvmType)`.
    pub vars: BTreeMap<String, (String, LlvmType)>,
    /// Lexical stack of `var` names declared per active block for deterministic LIFO drop.
    pub var_scopes: Vec<Vec<String>>,
    /// Outer-loop owned local sets (protected from moves/trims inside loop iterations).
    pub loop_outer_owned: Vec<BTreeSet<String>>,
    /// Guaranteed-consumed Perceus `DropReuse` token inside a matched heap-ADT arm.
    pub pending_reuse: Option<LlvmVal>,
    /// Active direct one-shot `resume` handles inside selective-CPS handler arms.
    pub resume_handles: BTreeMap<String, ResumeHandle>,
    pub tail_ctx: TailContext,
    pub(super) loops: BTreeMap<String, LoopTarget>,
    pub(super) inline_handlers: BTreeMap<(String, String), Rc<InlineOpArm>>,
    /// Whether `#2535` bounded `Int` loop range specialization is enabled.
    pub range_opt_enabled: bool,
    /// Active `#2535` loop range proof while lowering a guarded fast-path loop body.
    pub active_range_proof: Option<LoopRangeProof>,
    /// Whether `#2562` dense collection SIMD loop lowering is enabled.
    pub dense_simd_enabled: bool,
    /// Active `#2562` dense loop state while lowering a proved fast-path loop body.
    pub(super) active_dense_loop: Option<ActiveDenseLoop>,
    /// Lexical facts (`zero_vars`, `len_bindings`, `fresh_buffers`) for `#2562` proofs.
    pub(super) dense_scope: DenseScope,
    /// Validated ownership evidence from `TypedMemoryProgram` and module exports.
    pub ownership_evidence: &'a [OwnershipEvidence],
    /// Current top-level Flick item name for matching `OwnershipEvidence`.
    pub current_item: Option<String>,
    /// Active `Generate` list-builder stack for `Yield` expressions.
    pub(super) gen_stack: Vec<GenAccumulator>,
}

impl<'a> FnLower<'a> {
    #[expect(
        clippy::too_many_arguments,
        reason = "constructs per-function lowering context borrowing module state"
    )]
    pub fn new(
        program: &'a Program,
        specialized: &'a SpecializedProgram,
        sigs: &'a BTreeMap<SymbolId, FnSig>,
        tail_plan: &'a TailPlan,
        registry: &'a TypeRegistry,
        cps_plan: &'a CpsPlan,
        catalog: &'a mut UnboxedCatalog,
        mw: &'a mut ModuleWriter,
        rt: &'a mut RuntimeEmitter,
        tail_ctx: TailContext,
    ) -> Self {
        Self {
            program,
            specialized,
            sigs,
            tail_plan,
            registry,
            cps_plan,
            catalog,
            mw,
            rt,
            fw: FuncWriter::new(),
            locals: BTreeMap::new(),
            owned: BTreeMap::new(),
            direct_closures: BTreeMap::new(),
            vars: BTreeMap::new(),
            var_scopes: Vec::new(),
            loop_outer_owned: Vec::new(),
            pending_reuse: None,
            resume_handles: BTreeMap::new(),
            tail_ctx,
            loops: BTreeMap::new(),
            inline_handlers: BTreeMap::new(),
            range_opt_enabled: true,
            active_range_proof: None,
            dense_simd_enabled: true,
            active_dense_loop: None,
            dense_scope: DenseScope::default(),
            ownership_evidence: &[],
            current_item: None,
            gen_stack: Vec::new(),
        }
    }

    /// Configures loop specialization toggles and ownership evidence for this function.
    pub fn configure_loop_opts(
        &mut self,
        options: super::EmitOptions,
        ownership_evidence: &'a [OwnershipEvidence],
        current_item: Option<String>,
    ) {
        self.range_opt_enabled = options.range_opt;
        self.dense_simd_enabled = options.dense_simd.is_enabled();
        self.ownership_evidence = ownership_evidence;
        self.current_item = current_item;
    }

    /// Registers an incoming owned function parameter.
    pub fn bind_param(&mut self, name: String, val: LlvmVal) {
        if self.catalog.is_managed(val.ty) {
            self.owned.insert(name.clone(), val.clone());
        }
        self.locals.insert(name, val);
    }

    /// Whether `name` was declared outside an enclosing loop and must remain intact
    /// across loop iterations.
    #[must_use]
    pub fn is_protected_outer(&self, name: &str) -> bool {
        self.loop_outer_owned.iter().any(|set| set.contains(name))
    }

    /// Produces an owned [`LlvmVal`] for local `name`, moving it with zero RC ops
    /// when this is its proven last use or emitting `flick_rc_retain` otherwise.
    pub fn use_local_owned(
        &mut self,
        name: &str,
        live_after: &BTreeSet<String>,
        span: Span,
    ) -> Result<LlvmVal, CodegenError> {
        let val = self
            .locals
            .get(name)
            .cloned()
            .ok_or_else(|| CodegenError::at(span, format!("unresolved local `{name}`")))?;
        if self.catalog.is_managed(val.ty) {
            if self.owned.contains_key(name)
                && !live_after.contains(name)
                && !self.is_protected_outer(name)
            {
                self.owned.remove(name);
            } else {
                emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &val);
            }
        }
        Ok(val)
    }

    /// Releases every owned local not in `keep` and not protected by an enclosing loop.
    pub fn trim_owned(&mut self, keep: &BTreeSet<String>) {
        let dead: Vec<(String, LlvmVal)> = self
            .owned
            .iter()
            .filter(|(k, _)| !keep.contains(k.as_str()) && !self.is_protected_outer(k))
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        for (name, val) in dead {
            self.owned.remove(&name);
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &val);
        }
    }

    /// Releases all remaining owned locals and all active mutable `var` slots before a
    /// function return or tail call.
    pub(super) fn release_all_owned_and_vars(&mut self) {
        let remaining: Vec<(String, LlvmVal)> = self
            .owned
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        self.owned.clear();
        for (_, val) in remaining {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &val);
        }
        let var_names: Vec<String> = self
            .var_scopes
            .iter()
            .rev()
            .flat_map(|scope| scope.iter().rev().cloned())
            .collect();
        for name in var_names {
            self.emit_release_var_slot(&name);
        }
    }

    pub(super) fn emit_release_var_slot(&mut self, name: &str) {
        let Some((slot, ty)) = self.vars.get(name).cloned() else {
            return;
        };
        if !self.catalog.is_managed(ty) {
            return;
        }
        let cur = self.fw.fresh_reg("vdrop");
        self.fw
            .emit(&format!("{cur} = load {}, ptr {slot}", ty.ir_name()));
        let val = LlvmVal::new(ty, cur);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &val);
    }

    /// Evaluates `expr` for a strictly borrowing consumer (e.g. `String.length`,
    /// `flick_utf16_concat`, `FieldOffset`), avoiding a retain/release pair when
    /// `expr` is a live owned local. Returns `(val, release_after_use)`.
    pub(super) fn borrow_expr(
        &mut self,
        expr: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<(LlvmVal, bool), CodegenError> {
        let stripped = strip_noop_lift(expr);
        if let SpecExprKind::Local(name) = &stripped.kind
            && let Some(val) = self.locals.get(name).cloned()
        {
            if !self.catalog.is_managed(val.ty) {
                return Ok((val, false));
            }
            if self.owned.contains_key(name) {
                if !live_after.contains(name) && !self.is_protected_outer(name) {
                    self.owned.remove(name);
                    return Ok((val, true));
                }
                return Ok((val, false));
            }
        }
        let val = self.lower_expr_live(expr, live_after)?;
        let release = self.catalog.is_managed(val.ty);
        Ok((val, release))
    }

    /// Lowers a function body in tail position and emits its `ret` (or tail branch),
    /// ensuring zero leaked owned locals on every exit path.
    pub fn lower_tail(
        &mut self,
        expr: &SpecExpr,
        expected_ret: LlvmType,
    ) -> Result<(), CodegenError> {
        let empty = BTreeSet::new();
        match &expr.kind {
            SpecExprKind::Block(stmts, tail) => {
                let _ = self.lower_block_impl(stmts, tail, &empty, Some(expected_ret))?;
                Ok(())
            }
            SpecExprKind::If(cond, then_br, else_br) => {
                let mut then_used = BTreeSet::new();
                let mut else_used = BTreeSet::new();
                collect_used_locals(then_br, &self.direct_closures, &mut then_used);
                collect_used_locals(else_br, &self.direct_closures, &mut else_used);
                let mut cond_live = then_used.clone();
                cond_live.extend(else_used.iter().cloned());

                let c = self.lower_expr_live(cond, &cond_live)?;
                let lbl_t = self.fw.fresh_label("if.t");
                let lbl_e = self.fw.fresh_label("if.e");
                self.fw
                    .emit_term(&format!("br i1 {}, label %{lbl_t}, label %{lbl_e}", c.repr));

                let saved_owned = self.owned.clone();
                self.fw.start_block(&lbl_t);
                self.trim_owned(&then_used);
                self.lower_tail(then_br, expected_ret)?;

                self.owned = saved_owned;
                self.fw.start_block(&lbl_e);
                self.trim_owned(&else_used);
                self.lower_tail(else_br, expected_ret)?;
                Ok(())
            }
            SpecExprKind::Storage(StorageOp::AtOnce, args, _) if args.len() == 1 => {
                self.lower_tail(&args[0], expected_ret)
            }
            SpecExprKind::Lift(inner, _) => self.lower_tail(inner, expected_ret),
            SpecExprKind::App { .. } => {
                if let Some((target, args)) = extract_direct_call(expr, self.sigs)
                    && self.try_emit_tail_call(target, &args, expected_ret)?
                {
                    return Ok(());
                }
                let val = self.lower_expr_live(expr, &empty)?;
                if !self.fw.terminated {
                    let coerced = self.coerce(val, expected_ret);
                    self.release_all_owned_and_vars();
                    self.fw.emit_ret(expected_ret, &coerced.repr);
                }
                Ok(())
            }
            _ => {
                let val = self.lower_expr_live(expr, &empty)?;
                if !self.fw.terminated {
                    let coerced = self.coerce(val, expected_ret);
                    self.release_all_owned_and_vars();
                    self.fw.emit_ret(expected_ret, &coerced.repr);
                }
                Ok(())
            }
        }
    }

    fn try_emit_tail_call(
        &mut self,
        target: &SymbolId,
        args: &[&SpecExpr],
        expected_ret: LlvmType,
    ) -> Result<bool, CodegenError> {
        let empty = BTreeSet::new();
        match &self.tail_ctx {
            TailContext::MustTail { scc_id } => {
                if self.tail_plan.mode(target) != (TailMode::MustTail { scc_id: *scc_id }) {
                    return Ok(false);
                }
                let sig = &self.sigs[target];
                let evaled = self.eval_args(args, &sig.params, &empty)?;
                self.release_all_owned_and_vars();
                let callee = format!("@__flick_tail_{}", sig.llvm_name);
                let res = self.fw.fresh_reg("tcall");
                let args_str = format_call_args(&evaled);
                self.fw.emit(&format!(
                    "{res} = musttail call tailcc {} {callee}({args_str})",
                    expected_ret.ir_name()
                ));
                self.fw.emit_ret(expected_ret, &res);
                Ok(true)
            }
            TailContext::LoopSelf {
                self_sym,
                header_lbl,
                param_slots,
            } => {
                if target != self_sym {
                    return Ok(false);
                }
                let header = header_lbl.clone();
                let slots = param_slots.clone();
                let sig = &self.sigs[target];
                let evaled = self.eval_args(args, &sig.params, &empty)?;
                self.release_all_owned_and_vars();
                for ((slot, ty), val) in slots.iter().zip(evaled) {
                    let c = self.coerce(val, *ty);
                    self.fw
                        .emit(&format!("store {} {}, ptr {slot}", ty.ir_name(), c.repr));
                }
                self.fw.emit_term(&format!("br label %{header}"));
                Ok(true)
            }
            TailContext::TrampolineScc {
                scc_id,
                dispatch_lbl,
                tag_slot,
                param_slots,
            } => {
                let Some(tag) = self.tail_plan.scc_tag(*scc_id, target) else {
                    return Ok(false);
                };
                let dispatch = dispatch_lbl.clone();
                let tslot = tag_slot.clone();
                let slots = param_slots.clone();
                let sig = &self.sigs[target];
                let evaled = self.eval_args(args, &sig.params, &empty)?;
                self.release_all_owned_and_vars();
                for ((slot, ty), val) in slots.iter().zip(evaled) {
                    let c = self.coerce(val, *ty);
                    self.fw
                        .emit(&format!("store {} {}, ptr {slot}", ty.ir_name(), c.repr));
                }
                self.fw.emit(&format!("store i32 {tag}, ptr {tslot}"));
                self.fw.emit_term(&format!("br label %{dispatch}"));
                Ok(true)
            }
            TailContext::None => Ok(false),
        }
    }

    pub(super) fn eval_args(
        &mut self,
        args: &[&SpecExpr],
        params: &[(String, LlvmType)],
        live_after: &BTreeSet<String>,
    ) -> Result<Vec<LlvmVal>, CodegenError> {
        let mut live_after_arg = vec![BTreeSet::new(); args.len()];
        let mut acc = live_after.clone();
        for idx in (0..args.len()).rev() {
            live_after_arg[idx].clone_from(&acc);
            collect_used_locals(args[idx], &self.direct_closures, &mut acc);
        }
        let mut out = Vec::with_capacity(args.len());
        for ((arg, (_, pty)), arg_live) in args.iter().zip(params).zip(&live_after_arg) {
            let v = self.lower_expr_live(arg, arg_live)?;
            out.push(self.coerce(v, *pty));
        }
        Ok(out)
    }

    pub(super) fn coerce(&mut self, val: LlvmVal, target: LlvmType) -> LlvmVal {
        if val.ty == target {
            return val;
        }
        match (val.ty, target) {
            (a, b) if a.int_bits().is_some() && b.int_bits().is_some() => {
                let ab = a.int_bits().unwrap_or(32);
                let bb = b.int_bits().unwrap_or(32);
                let reg = self.fw.fresh_reg("cast");
                let op = if ab < bb { "sext" } else { "trunc" };
                self.fw.emit(&format!(
                    "{reg} = {op} {} {} to {}",
                    a.ir_name(),
                    val.repr,
                    b.ir_name()
                ));
                LlvmVal::new(b, reg)
            }
            (_, LlvmType::Ptr) => {
                emit_box_value(self.catalog, self.mw, self.rt, &mut self.fw, &val)
            }
            (LlvmType::Ptr, target) => emit_unbox_value(
                self.catalog,
                self.mw,
                self.rt,
                &mut self.fw,
                &val,
                target,
                true,
            ),
            _ => val,
        }
    }
}

fn strip_noop_lift(mut expr: &SpecExpr) -> &SpecExpr {
    while let SpecExprKind::Lift(inner, _) = &expr.kind {
        expr = inner;
    }
    expr
}

pub(super) fn expand_direct_closure_captures(
    live: &mut BTreeSet<String>,
    direct_closures: &BTreeMap<String, DirectClosure>,
) {
    let extras: Vec<String> = live
        .iter()
        .filter_map(|name| direct_closures.get(name))
        .flat_map(|dc| dc.captures.iter().map(|(c, _)| c.clone()))
        .collect();
    live.extend(extras);
}

pub fn format_call_args(args: &[LlvmVal]) -> String {
    let mut s = String::new();
    for (i, a) in args.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        let _ = write!(s, "{} {}", a.ty.ir_name(), a.repr);
    }
    s
}
