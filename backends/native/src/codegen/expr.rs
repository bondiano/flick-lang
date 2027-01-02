//! Shared LLVM IR expression, statement, Perceus ownership, and tail-call lowering
//! used identically by both `native/linux-x86_64` and freestanding `native/wasm32`.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use flick_backend_support::specialize::arena_infer::FnArenaPlan;
use flick_backend_support::specialize::loop_range::LoopRangeProof;
use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SpecializedProgram, SymbolId};
use flick_ir::{OwnershipEvidence, Program, Span, StorageOp};

use super::CodegenError;
use super::collections::GenAccumulator;
use super::cps_analyze::CpsPlan;
use super::cps_handle::ResumeHandle;
use super::dense_simd::{ActiveDenseLoop, DenseScope};
use super::escape::DirectClosure;
pub use super::expr_util::format_call_args;
pub(super) use super::expr_util::{expand_direct_closure_captures, strip_noop_lift};
use super::ir_writer::{FuncWriter, ModuleWriter};
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val, emit_retain_val};
use super::pattern::{InlineOpArm, TypeRegistry};
use super::pgo::CodegenProfile;
use super::runtime_calls::RuntimeEmitter;
use super::tail_trampoline::{FnSig, TailPlan, extract_direct_call};
use super::types::LlvmType;
use super::unboxed::UnboxedCatalog;
use super::wasm_err::{WasmErrHandler, WasmFailPlan};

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
    LoopLocal {
        self_name: String,
        header_lbl: String,
        param_slots: Vec<(String, LlvmType)>,
        capture_names: BTreeSet<String>,
    },
    TrampolineScc {
        scc_id: usize,
        dispatch_lbl: String,
        tag_slot: String,
        member_slots: Vec<Vec<(String, LlvmType)>>,
    },
}

/// Active loop targets for `ControlLoop` / `LoopExit`.
pub(super) struct LoopTarget {
    pub cond_lbl: String,
    pub exit_lbl: String,
    pub res_slot: String,
    pub res_ty: LlvmType,
    pub var_scope_depth: usize,
    pub arena_depth: usize,
    pub local_region_depth: usize,
    pub loop_arena_reg: Option<String>,
}

/// Calling-convention ABI mode of the function currently being lowered.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum FnAbiMode {
    Specialized,
    Fallback,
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
    pub owned: BTreeMap<String, LlvmVal>,
    pub direct_closures: BTreeMap<String, DirectClosure>,
    pub vars: BTreeMap<String, (String, LlvmType)>,
    pub boxed_vars: BTreeMap<String, LlvmType>,
    pub var_scopes: Vec<Vec<String>>,
    pub loop_outer_owned: Vec<BTreeSet<String>>,
    pub pending_reuse: Option<LlvmVal>,
    pub resume_handles: BTreeMap<String, ResumeHandle>,
    pub tail_ctx: TailContext,
    pub(super) loops: BTreeMap<String, LoopTarget>,
    pub(super) loop_stack: Vec<(String, bool)>,
    pub(super) current_inst: Option<(SymbolId, Vec<String>, String)>,
    pub(super) inline_handlers: BTreeMap<(String, String), Rc<InlineOpArm>>,
    pub range_opt_enabled: bool,
    pub active_range_proof: Option<LoopRangeProof>,
    pub dense_simd_enabled: bool,
    pub handler_fast_path: bool,
    pub(super) active_dense_loop: Option<ActiveDenseLoop>,
    pub(super) dense_scope: DenseScope,
    pub ownership_evidence: &'a [OwnershipEvidence],
    pub current_item: Option<String>,
    pub(super) gen_stack: Vec<GenAccumulator>,
    pub(super) fn_arena_plan: Option<FnArenaPlan>,
    pub(super) active_arenas: Vec<(usize, String)>,
    pub(super) arena_locals: BTreeSet<String>,
    /// The scope each enclosing owner swap replaced, for the wasm32 unwinder.
    pub wasm_scope_swaps: Vec<String>,
    pub local_region_depth: usize,
    pub host_stack_buffer_count: usize,
    pub(super) wasm_err_handlers: Vec<WasmErrHandler>,
    pub(super) wasm_err_temps: Vec<LlvmVal>,
    pub fn_ret_ty: LlvmType,
    pub wasm_fail_plan: Option<&'a WasmFailPlan>,
    pub(super) vm_profile: Option<&'a CodegenProfile>,
    pub(super) current_source: Option<(String, String)>,
    pub(super) next_branch_site: u32,
    pub(super) next_match_site: u32,
    pub(super) local_schemas: BTreeMap<String, super::schema_plan::NativeSchemaPlan>,
    pub(super) local_codecs: BTreeMap<String, super::schema_plan::NativeCodecKind>,
    pub(super) moved_vars: BTreeMap<String, LlvmVal>,
    pub(super) moved_record_field: Option<(String, String, usize, LlvmVal)>,
    pub(super) borrowed_locals: BTreeSet<String>,
    pub(super) readonly_tail_self: Option<(SymbolId, BTreeSet<usize>)>,
    pub(super) abi_mode: FnAbiMode,
    pub(super) boxed_params: BTreeSet<String>,
    pub(super) local_lambda_abis: BTreeMap<String, (LlvmType, LlvmType)>,
    pub(super) loop_scope_prefix: String,
    pub(super) iterable_loop_catch: Vec<(String, String, LlvmType)>,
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
            boxed_vars: BTreeMap::new(),
            var_scopes: Vec::new(),
            loop_outer_owned: Vec::new(),
            pending_reuse: None,
            resume_handles: BTreeMap::new(),
            tail_ctx,
            loops: BTreeMap::new(),
            loop_stack: Vec::new(),
            current_inst: None,
            inline_handlers: BTreeMap::new(),
            range_opt_enabled: true,
            active_range_proof: None,
            dense_simd_enabled: true,
            handler_fast_path: false,
            active_dense_loop: None,
            dense_scope: DenseScope::default(),
            ownership_evidence: &[],
            current_item: None,
            gen_stack: Vec::new(),
            fn_arena_plan: None,
            active_arenas: Vec::new(),
            arena_locals: BTreeSet::new(),
            wasm_scope_swaps: Vec::new(),
            local_region_depth: 0,
            host_stack_buffer_count: 0,
            wasm_err_handlers: Vec::new(),
            wasm_err_temps: Vec::new(),
            fn_ret_ty: LlvmType::I32,
            wasm_fail_plan: None,
            vm_profile: None,
            current_source: None,
            next_branch_site: 0,
            next_match_site: 0,
            local_schemas: BTreeMap::new(),
            local_codecs: BTreeMap::new(),
            moved_vars: BTreeMap::new(),
            moved_record_field: None,
            borrowed_locals: BTreeSet::new(),
            readonly_tail_self: None,
            abi_mode: FnAbiMode::Specialized,
            boxed_params: BTreeSet::new(),
            local_lambda_abis: BTreeMap::new(),
            loop_scope_prefix: String::new(),
            iterable_loop_catch: Vec::new(),
        }
    }

    pub(super) fn loop_scope_key(&self, id: &str) -> String {
        if self.loop_scope_prefix.is_empty() {
            id.to_owned()
        } else {
            format!("{}::{id}", self.loop_scope_prefix)
        }
    }

    pub(super) const fn is_fallback_abi(&self) -> bool {
        matches!(self.abi_mode, FnAbiMode::Fallback)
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
        self.handler_fast_path = options.fuse_pipelines;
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
        if self.catalog.is_managed(val.ty) && !self.arena_locals.contains(name) {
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

    /// Releases all remaining owned locals and active `var` slots (without destroying arenas).
    pub(super) fn release_owned_and_vars_only(&mut self) {
        if let Some(unused_tok) = self.pending_reuse.take() {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &unused_tok);
        }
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

    /// Releases all remaining owned locals, active mutable `var` slots, and active
    /// inferred bump arenas before a function return or tail call.
    pub(super) fn release_all_owned_and_vars(&mut self) {
        self.release_owned_and_vars_only();
        self.emit_destroy_all_arenas();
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
            if !self.catalog.is_managed(val.ty)
                || self.arena_locals.contains(name)
                || self.borrowed_locals.contains(name)
            {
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
        let is_arena = self.is_arena_value_expr(stripped);
        let val = self.lower_expr_live(expr, live_after)?;
        let release = self.catalog.is_managed(val.ty) && !(is_arena && val.ty == LlvmType::Ptr);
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
                let c = self.coerce(c, LlvmType::I1);
                let lbl_t = self.fw.fresh_label("if.t");
                let lbl_e = self.fw.fresh_label("if.e");
                self.emit_cond_br(&c.repr, &lbl_t, &lbl_e);

                let saved_owned = self.owned.clone();
                let saved_reuse = self.pending_reuse.take();
                self.fw.start_block(&lbl_t);
                self.pending_reuse.clone_from(&saved_reuse);
                self.trim_owned(&then_used);
                self.lower_tail(then_br, expected_ret)?;

                self.owned = saved_owned;
                self.pending_reuse = saved_reuse;
                self.fw.start_block(&lbl_e);
                self.trim_owned(&else_used);
                self.lower_tail(else_br, expected_ret)?;
                Ok(())
            }
            SpecExprKind::Binary(op @ (flick_ir::BinOp::And | flick_ir::BinOp::Or), lhs, rhs) => {
                self.lower_tail_short_circuit(*op, lhs, rhs, expected_ret)
            }
            SpecExprKind::Storage(StorageOp::AtOnce | StorageOp::RegionParam { .. }, args, _)
                if args.len() == 1 =>
            {
                self.lower_tail(&args[0], expected_ret)
            }
            SpecExprKind::Lift(inner, _) => self.lower_tail(inner, expected_ret),
            SpecExprKind::Box { expr: inner, .. } if expected_ret != LlvmType::Ptr => {
                self.lower_tail(inner, expected_ret)
            }
            SpecExprKind::Match(scrut, arms) => {
                let _ = self.lower_match_tail(scrut, arms, expr, expected_ret)?;
                Ok(())
            }
            SpecExprKind::App { .. } => {
                if let Some((target, args)) = extract_direct_call(expr, self.sigs)
                    && self.try_emit_tail_call(target, &args, expected_ret)?
                {
                    return Ok(());
                }
                if self.try_emit_local_tail_loop(expr)? {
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

    fn lower_tail_short_circuit(
        &mut self,
        op: flick_ir::BinOp,
        lhs: &SpecExpr,
        rhs: &SpecExpr,
        expected_ret: LlvmType,
    ) -> Result<(), CodegenError> {
        let mut rhs_used = BTreeSet::new();
        collect_used_locals(rhs, &self.direct_closures, &mut rhs_used);
        let l = self.lower_expr_live(lhs, &rhs_used)?;
        let l = self.coerce(l, LlvmType::I1);
        let lbl_rhs = self.fw.fresh_label("sc.rhs");
        let lbl_short = self.fw.fresh_label("sc.short");
        if matches!(op, flick_ir::BinOp::And) {
            self.emit_cond_br(&l.repr, &lbl_rhs, &lbl_short);
        } else {
            self.emit_cond_br(&l.repr, &lbl_short, &lbl_rhs);
        }
        let saved_owned = self.owned.clone();
        let saved_reuse = self.pending_reuse.take();
        self.fw.start_block(&lbl_short);
        let short_lit = if matches!(op, flick_ir::BinOp::And) {
            "false"
        } else {
            "true"
        };
        let coerced = self.coerce(LlvmVal::new(LlvmType::I1, short_lit), expected_ret);
        self.release_all_owned_and_vars();
        self.fw.emit_ret(expected_ret, &coerced.repr);

        self.owned = saved_owned;
        self.pending_reuse = saved_reuse;
        self.fw.start_block(&lbl_rhs);
        self.trim_owned(&rhs_used);
        self.lower_tail(rhs, expected_ret)
    }
}
