//! Shared LLVM IR expression, statement, and tail-call lowering used
//! identically by both `native/linux-x86_64` and freestanding `native/wasm32`.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use flick_backend_support::specialize::{
    SpecExpr, SpecExprKind, SpecStmt, SpecializedProgram, SymbolId,
};
use flick_ir::{BinOp, IrType, Lang, Lit, Program, StorageOp};

use super::CodegenError;
use super::closure::lower_lambda;
use super::expr_ctrl::expr_kind_name;
use super::ir_writer::{FuncWriter, ModuleWriter};
use super::numeric::{LlvmVal, emit_binary_scalar, emit_neg, emit_not, emit_scalar_lit};
use super::pattern::{InlineOpArm, TypeRegistry, aggregate_field_types};
use super::runtime_calls::RuntimeEmitter;
use super::tail_trampoline::{FnSig, TailMode, TailPlan, extract_direct_call};
use super::types::{LlvmType, lang_of, llvm_type_of_rep, num_of_type};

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
}

/// Per-function lowering environment shared across expression helper modules.
pub struct FnLower<'a> {
    pub program: &'a Program,
    pub specialized: &'a SpecializedProgram,
    pub sigs: &'a BTreeMap<SymbolId, FnSig>,
    pub tail_plan: &'a TailPlan,
    pub registry: &'a TypeRegistry,
    pub mw: &'a mut ModuleWriter,
    pub rt: &'a mut RuntimeEmitter,
    pub fw: FuncWriter,
    pub locals: BTreeMap<String, LlvmVal>,
    pub vars: BTreeMap<String, (String, LlvmType)>,
    pub tail_ctx: TailContext,
    pub(super) loops: BTreeMap<String, LoopTarget>,
    pub(super) inline_handlers: BTreeMap<(String, String), InlineOpArm>,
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
            mw,
            rt,
            fw: FuncWriter::new(),
            locals: BTreeMap::new(),
            vars: BTreeMap::new(),
            tail_ctx,
            loops: BTreeMap::new(),
            inline_handlers: BTreeMap::new(),
        }
    }

    /// Lowers a function body in tail position and emits its `ret` (or tail branch).
    pub fn lower_tail(
        &mut self,
        expr: &SpecExpr,
        expected_ret: LlvmType,
    ) -> Result<(), CodegenError> {
        match &expr.kind {
            SpecExprKind::Block(stmts, tail) => {
                let saved = self.locals.clone();
                for stmt in stmts {
                    self.lower_stmt(stmt)?;
                    if self.fw.terminated {
                        self.locals = saved;
                        return Ok(());
                    }
                }
                self.lower_tail(tail, expected_ret)?;
                self.locals = saved;
                Ok(())
            }
            SpecExprKind::If(cond, then_br, else_br) => {
                let c = self.lower_expr(cond)?;
                let lbl_t = self.fw.fresh_label("if.t");
                let lbl_e = self.fw.fresh_label("if.e");
                self.fw
                    .emit_term(&format!("br i1 {}, label %{lbl_t}, label %{lbl_e}", c.repr));
                self.fw.start_block(&lbl_t);
                self.lower_tail(then_br, expected_ret)?;
                self.fw.start_block(&lbl_e);
                self.lower_tail(else_br, expected_ret)?;
                Ok(())
            }
            SpecExprKind::Storage(StorageOp::AtOnce, args, _) if args.len() == 1 => {
                self.lower_tail(&args[0], expected_ret)
            }
            SpecExprKind::Box { expr: inner, .. }
            | SpecExprKind::Unbox { expr: inner, .. }
            | SpecExprKind::Lift(inner, _) => self.lower_tail(inner, expected_ret),
            SpecExprKind::App { .. } => {
                if let Some((target, args)) = extract_direct_call(expr, self.sigs)
                    && self.try_emit_tail_call(target, &args, expected_ret)?
                {
                    return Ok(());
                }
                let val = self.lower_expr(expr)?;
                let coerced = self.coerce(val, expected_ret);
                self.fw.emit_ret(expected_ret, &coerced.repr);
                Ok(())
            }
            _ => {
                let val = self.lower_expr(expr)?;
                if !self.fw.terminated {
                    let coerced = self.coerce(val, expected_ret);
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
        match &self.tail_ctx {
            TailContext::MustTail { scc_id } => {
                if self.tail_plan.mode(target) != (TailMode::MustTail { scc_id: *scc_id }) {
                    return Ok(false);
                }
                let sig = &self.sigs[target];
                let evaled = self.eval_args(args, &sig.params)?;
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
                let evaled = self.eval_args(args, &sig.params)?;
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
                let evaled = self.eval_args(args, &sig.params)?;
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
    ) -> Result<Vec<LlvmVal>, CodegenError> {
        let mut out = Vec::with_capacity(args.len());
        for (arg, (_, pty)) in args.iter().zip(params) {
            let v = self.lower_expr(arg)?;
            out.push(self.coerce(v, *pty));
        }
        Ok(out)
    }

    /// Lowers an expression to an SSA [`LlvmVal`].
    #[expect(
        clippy::too_many_lines,
        reason = "expression dispatch across Flick specialized IR variants"
    )]
    pub fn lower_expr(&mut self, expr: &SpecExpr) -> Result<LlvmVal, CodegenError> {
        match &expr.kind {
            SpecExprKind::Lit(Lit::String(s)) => {
                Ok(self.rt.emit_utf16_literal(self.mw, &mut self.fw, s))
            }
            SpecExprKind::Lit(lit) => emit_scalar_lit(lit, expr.span)?
                .ok_or_else(|| CodegenError::at(expr.span, "unsupported literal on native target")),
            SpecExprKind::Local(name) => {
                self.locals.get(name).cloned().ok_or_else(|| {
                    CodegenError::at(expr.span, format!("unresolved local `{name}`"))
                })
            }
            SpecExprKind::Var(name) => {
                let Some((slot, ty)) = self.vars.get(name).cloned() else {
                    return Err(CodegenError::at(
                        expr.span,
                        format!("unresolved mutable variable `{name}`"),
                    ));
                };
                let reg = self.fw.fresh_reg("var");
                self.fw
                    .emit(&format!("{reg} = load {}, ptr {slot}", ty.ir_name()));
                Ok(LlvmVal::new(ty, reg))
            }
            SpecExprKind::Block(stmts, tail) => {
                let saved = self.locals.clone();
                for stmt in stmts {
                    self.lower_stmt(stmt)?;
                    if self.fw.terminated {
                        self.locals = saved;
                        let ty = llvm_type_of_rep(self.program, &expr.rep, expr.ty.as_ref());
                        return Ok(LlvmVal::new(ty, ty.zero_lit()));
                    }
                }
                let res = self.lower_expr(tail)?;
                self.locals = saved;
                Ok(res)
            }
            SpecExprKind::If(cond, then_br, else_br) => self.lower_if(cond, then_br, else_br, expr),
            SpecExprKind::Binary(BinOp::And, lhs, rhs) => self.lower_short_circuit(lhs, rhs, true),
            SpecExprKind::Binary(BinOp::Or, lhs, rhs) => self.lower_short_circuit(lhs, rhs, false),
            SpecExprKind::Binary(BinOp::Concat, lhs, rhs) => {
                let l = self.lower_expr(lhs)?;
                let r = self.lower_expr(rhs)?;
                Ok(self.rt.emit_utf16_concat(self.mw, &mut self.fw, &l, &r))
            }
            SpecExprKind::Binary(op, lhs, rhs) => {
                let l = self.lower_expr(lhs)?;
                let r = self.lower_expr(rhs)?;
                if matches!(op, BinOp::Eq | BinOp::NotEq | BinOp::Same | BinOp::NotSame)
                    && self.is_string_expr(lhs)
                {
                    let negate = matches!(op, BinOp::NotEq | BinOp::NotSame);
                    return Ok(self.rt.emit_utf16_eq(self.mw, &mut self.fw, &l, &r, negate));
                }
                let operand_num = lhs.ty.as_ref().and_then(|t| num_of_type(self.program, t));
                emit_binary_scalar(&mut self.fw, *op, &l, &r, operand_num, expr.span)
            }
            SpecExprKind::Neg(num, inner) => {
                let v = self.lower_expr(inner)?;
                emit_neg(&mut self.fw, *num, &v, expr.span)
            }
            SpecExprKind::Not(inner) => {
                let v = self.lower_expr(inner)?;
                Ok(emit_not(&mut self.fw, &v))
            }
            SpecExprKind::Ignore(inner) => {
                let _ = self.lower_expr(inner)?;
                Ok(LlvmVal::unit())
            }
            SpecExprKind::Loop { condition, body } => self.lower_while(condition, body),
            SpecExprKind::ControlLoop {
                id,
                condition,
                body,
                ..
            } => self.lower_control_loop(id, condition.as_deref(), body, expr),
            SpecExprKind::LoopExit { id, value } => {
                self.lower_loop_exit(id, value.as_deref(), expr)
            }
            SpecExprKind::Match(scrut, arms) => self.lower_match(scrut, arms, expr),
            SpecExprKind::Tuple(elems) => self.lower_tuple(elems),
            SpecExprKind::Record { fields, .. } => self.lower_record(fields),
            SpecExprKind::FieldOffset { record, index, .. } => {
                let rec = self.lower_expr(record)?;
                let ftypes =
                    aggregate_field_types(self.program, record.ty.as_ref()).ok_or_else(|| {
                        CodegenError::at(expr.span, "cannot resolve record layout for field read")
                    })?;
                Ok(self
                    .rt
                    .emit_load_aggregate_field(&mut self.fw, &rec, &ftypes, *index))
            }
            SpecExprKind::Construct { ctor, .. } => self.lower_nullary_ctor(ctor, expr.span),
            SpecExprKind::CallDirect { target, dicts } => {
                if !dicts.is_empty() {
                    return Err(CodegenError::at(
                        expr.span,
                        "runtime dictionary specialization calls are not yet supported on native",
                    ));
                }
                let sig = self.sigs.get(target).ok_or_else(|| {
                    CodegenError::at(expr.span, format!("unknown direct target `{target}`"))
                })?;
                if sig.params.is_empty() {
                    let reg = self.fw.fresh_reg("call");
                    self.fw.emit(&format!(
                        "{reg} = call {} @{}()",
                        sig.ret.ir_name(),
                        sig.llvm_name
                    ));
                    Ok(LlvmVal::new(sig.ret, reg))
                } else {
                    Err(CodegenError::at(
                        expr.span,
                        format!("unsaturated first-class reference to `{target}`"),
                    ))
                }
            }
            SpecExprKind::App { .. } => self.lower_app(expr),
            SpecExprKind::Lambda { params, body } => lower_lambda(self, params, body, expr),
            SpecExprKind::Handle(handler) => self.lower_handle(handler, expr.span),
            SpecExprKind::Storage(StorageOp::AtOnce, args, _) if args.len() == 1 => {
                self.lower_expr(&args[0])
            }
            SpecExprKind::Box { expr: inner, .. }
            | SpecExprKind::Unbox { expr: inner, .. }
            | SpecExprKind::Lift(inner, _) => self.lower_expr(inner),
            _ => Err(CodegenError::at(
                expr.span,
                format!(
                    "expression form `{}` is not yet supported on native target `{}`",
                    expr_kind_name(&expr.kind),
                    self.rt.profile.triple
                ),
            )),
        }
    }

    pub(super) fn lower_stmt(&mut self, stmt: &SpecStmt) -> Result<(), CodegenError> {
        match stmt {
            SpecStmt::Let { pat, value, .. } => {
                let val = self.lower_expr(value)?;
                self.bind_irrefutable_pat(pat, val, value.ty.as_ref(), value.span)
            }
            SpecStmt::Var { name, rep, value } => {
                let val = self.lower_expr(value)?;
                let ty = llvm_type_of_rep(self.program, rep, value.ty.as_ref());
                let coerced = self.coerce(val, ty);
                let slot = self.fw.fresh_reg(&format!("slot_{name}"));
                self.fw.emit(&format!("{slot} = alloca {}", ty.ir_name()));
                self.fw.emit(&format!(
                    "store {} {}, ptr {slot}",
                    ty.ir_name(),
                    coerced.repr
                ));
                self.vars.insert(name.clone(), (slot, ty));
                Ok(())
            }
            SpecStmt::Assign(name, value) => {
                let val = self.lower_expr(value)?;
                let Some((slot, ty)) = self.vars.get(name).cloned() else {
                    return Err(CodegenError::at(
                        value.span,
                        format!("assignment to unknown mutable variable `{name}`"),
                    ));
                };
                let coerced = self.coerce(val, ty);
                self.fw.emit(&format!(
                    "store {} {}, ptr {slot}",
                    ty.ir_name(),
                    coerced.repr
                ));
                Ok(())
            }
            SpecStmt::Expr(expr) => {
                let _ = self.lower_expr(expr)?;
                Ok(())
            }
            SpecStmt::Fun {
                name,
                rec: false,
                dicts,
                value,
                ..
            } if dicts.is_empty() => {
                let val = self.lower_expr(value)?;
                self.locals.insert(name.clone(), val);
                Ok(())
            }
            SpecStmt::Fun { value, .. } => Err(CodegenError::at(
                value.span,
                "recursive or polymorphic local function definitions are not yet supported on native",
            )),
        }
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
            _ => val,
        }
    }

    fn is_string_expr(&self, expr: &SpecExpr) -> bool {
        if matches!(expr.kind, SpecExprKind::Lit(Lit::String(_))) {
            return true;
        }
        expr.ty.as_ref().is_some_and(|ty| {
            matches!(
                &**ty,
                IrType::Named { module, name, .. }
                    if lang_of(self.program, module, name) == Some(Lang::String)
            )
        })
    }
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
