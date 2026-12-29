//! Direct POSIX `Host.*` service classification and zero-CPS lowering for `flick/native`.

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SpecStmt, SpecializedProgram};

use super::CodegenError;
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::target::TargetProfile;
use super::types::LlvmType;

const DIRECT_POSIX_SERVICES: &[&str] = &[
    "Host.Console",
    "Host.Arguments",
    "Host.Environment",
    "Host.Clock",
    "Host.Random",
    "Http.Router.RouteContext",
];

/// Returns the built-in POSIX host services that are NOT overridden by any
/// `handle` or `ServiceTag`/`provide` in `specialized`, so their operations
/// compile directly to zero-overhead C99 calls without selective CPS frames.
#[must_use]
pub(super) fn collect_direct_host_services(
    specialized: &SpecializedProgram,
    profile: TargetProfile,
) -> BTreeSet<String> {
    if !profile.supports_posix_host {
        return BTreeSet::new();
    }
    let mut overridden = BTreeSet::new();
    for def in specialized.definitions.values() {
        scan_overridden_services(&def.body, &mut overridden);
    }
    DIRECT_POSIX_SERVICES
        .iter()
        .filter(|&&svc| !overridden.contains(svc))
        .map(|&svc| svc.to_owned())
        .collect()
}

#[expect(
    clippy::too_many_lines,
    reason = "structural AST scan over SpecExprKind to detect overridden services"
)]
fn scan_overridden_services(expr: &SpecExpr, out: &mut BTreeSet<String>) {
    match &expr.kind {
        SpecExprKind::ServiceTag(tag) => {
            out.insert(tag.clone());
        }
        SpecExprKind::Handle(h) => {
            for eff in &h.effects {
                out.insert(eff.effect.clone());
                for op in &eff.operations {
                    scan_overridden_services(&op.function, out);
                }
            }
            scan_overridden_services(&h.body, out);
            if let Some(r) = &h.ret {
                scan_overridden_services(r, out);
            }
            for arm in &h.errors {
                if let Some(g) = &arm.guard {
                    scan_overridden_services(g, out);
                }
                scan_overridden_services(&arm.body, out);
            }
        }
        SpecExprKind::App { func, arg, .. }
        | SpecExprKind::Binary(_, func, arg)
        | SpecExprKind::RecordOverlay(func, arg)
        | SpecExprKind::WithOwnerEvidence(func, arg) => {
            scan_overridden_services(func, out);
            scan_overridden_services(arg, out);
        }
        SpecExprKind::If(c, t, e) => {
            scan_overridden_services(c, out);
            scan_overridden_services(t, out);
            scan_overridden_services(e, out);
        }
        SpecExprKind::Block(stmts, tail) => {
            for s in stmts {
                let val = match s {
                    SpecStmt::Let { value, .. }
                    | SpecStmt::Var { value, .. }
                    | SpecStmt::Assign(_, value)
                    | SpecStmt::Expr(value)
                    | SpecStmt::Fun { value, .. } => value,
                };
                scan_overridden_services(val, out);
            }
            scan_overridden_services(tail, out);
        }
        SpecExprKind::Match(s, arms) => {
            scan_overridden_services(s, out);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    scan_overridden_services(g, out);
                }
                scan_overridden_services(&arm.body, out);
            }
        }
        SpecExprKind::Loop { condition, body } => {
            scan_overridden_services(condition, out);
            scan_overridden_services(body, out);
        }
        SpecExprKind::ControlLoop {
            condition, body, ..
        } => {
            if let Some(c) = condition {
                scan_overridden_services(c, out);
            }
            scan_overridden_services(body, out);
        }
        SpecExprKind::LoopExit { value: Some(v), .. } => scan_overridden_services(v, out),
        SpecExprKind::Each {
            stop, source, body, ..
        } => {
            if let Some(s) = stop {
                scan_overridden_services(s, out);
            }
            scan_overridden_services(source, out);
            scan_overridden_services(body, out);
        }
        SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e)
        | SpecExprKind::Unwrap(e)
        | SpecExprKind::Await(e)
        | SpecExprKind::Task(e)
        | SpecExprKind::Yield(e)
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Dicts(e, _)
        | SpecExprKind::Within(_, e)
        | SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::FieldOffset { record: e, .. }
        | SpecExprKind::FieldByLabel { record: e, .. }
        | SpecExprKind::Lambda { body: e, .. }
        | SpecExprKind::Abstract(_, e)
        | SpecExprKind::Generate { body: e, .. } => scan_overridden_services(e, out),
        SpecExprKind::Tuple(es) | SpecExprKind::List(es) | SpecExprKind::Storage(_, es, _) => {
            for e in es {
                scan_overridden_services(e, out);
            }
        }
        SpecExprKind::Record { fields, .. }
        | SpecExprKind::Dictionary(fields)
        | SpecExprKind::UpdateByLabel { fields, .. } => {
            if let SpecExprKind::UpdateByLabel { record, .. } = &expr.kind {
                scan_overridden_services(record, out);
            }
            for (_, e) in fields {
                scan_overridden_services(e, out);
            }
        }
        SpecExprKind::UpdateOffset { record, fields } => {
            scan_overridden_services(record, out);
            for (_, _, _, e) in fields {
                scan_overridden_services(e, out);
            }
        }
        _ => {}
    }
}

impl FnLower<'_> {
    /// Lowers an unhandled built-in POSIX `Host.*` service operation directly to C99.
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches built-in POSIX Host and RouteContext operations"
    )]
    pub(super) fn try_lower_direct_host_perform(
        &mut self,
        effect: &str,
        op: &str,
        args: &[&SpecExpr],
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        if !self.cps_plan.direct_host_services.contains(effect) {
            return Ok(None);
        }
        match (effect, op) {
            ("Host.Console", "stdout_line") if args.len() == 1 => {
                let (s, rel) = self.borrow_expr(args[0], live_after)?;
                self.rt.emit_posix_println_utf16(self.mw, &mut self.fw, &s);
                if rel {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &s);
                }
                Ok(Some(LlvmVal::unit()))
            }
            ("Host.Console", "stderr_line") if args.len() == 1 => {
                let (s, rel) = self.borrow_expr(args[0], live_after)?;
                self.rt.usage.mark_posix();
                self.rt.require_utf16(self.mw);
                self.mw.declare_extern(
                    "flick_posix_eprintln_utf16",
                    "declare i32 @flick_posix_eprintln_utf16(ptr nocapture readonly) nounwind",
                );
                self.fw.emit(&format!(
                    "call i32 @flick_posix_eprintln_utf16(ptr {})",
                    s.repr
                ));
                if rel {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &s);
                }
                Ok(Some(LlvmVal::unit()))
            }
            ("Host.Console", "stdout_write") if args.len() == 1 => {
                let (s, rel) = self.borrow_expr(args[0], live_after)?;
                self.rt.usage.mark_posix();
                self.rt.require_utf16(self.mw);
                self.mw.declare_extern(
                    "flick_posix_write_stdout_utf16",
                    "declare i32 @flick_posix_write_stdout_utf16(ptr nocapture readonly) nounwind",
                );
                self.fw.emit(&format!(
                    "call i32 @flick_posix_write_stdout_utf16(ptr {})",
                    s.repr
                ));
                if rel {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &s);
                }
                Ok(Some(LlvmVal::unit()))
            }
            ("Host.Arguments", "args") => {
                for a in args {
                    let v = self.lower_expr_live(a, live_after)?;
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &v);
                }
                Ok(Some(self.emit_posix_args()))
            }
            ("Host.Environment", "env") if args.len() == 1 => {
                let (s, rel) = self.borrow_expr(args[0], live_after)?;
                let out = self.emit_posix_env_lookup(&s, whole.ty.as_ref());
                if rel {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &s);
                }
                Ok(Some(out))
            }
            ("Host.Environment", "vars") => {
                for a in args {
                    let v = self.lower_expr_live(a, live_after)?;
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &v);
                }
                Ok(Some(self.emit_posix_env_vars(whole.ty.as_ref())))
            }
            ("Host.Clock", "current_time_millis") => {
                for a in args {
                    let v = self.lower_expr_live(a, live_after)?;
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &v);
                }
                self.rt.usage.mark_posix();
                self.mw.declare_extern(
                    "flick_posix_current_time_millis",
                    "declare double @flick_posix_current_time_millis() nounwind",
                );
                let out = self.fw.fresh_reg("nowms");
                self.fw.emit(&format!(
                    "{out} = call double @flick_posix_current_time_millis()"
                ));
                Ok(Some(LlvmVal::new(LlvmType::F64, out)))
            }
            ("Host.Clock", "current_time_nanos" | "monotonic_time_nanos") => {
                for a in args {
                    let v = self.lower_expr_live(a, live_after)?;
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &v);
                }
                Ok(Some(
                    self.emit_posix_time_nanos(op == "monotonic_time_nanos"),
                ))
            }
            ("Host.Random", "next") => {
                for a in args {
                    let v = self.lower_expr_live(a, live_after)?;
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &v);
                }
                self.rt.usage.mark_posix();
                self.mw.declare_extern(
                    "flick_posix_random_next",
                    "declare double @flick_posix_random_next() nounwind",
                );
                let out = self.fw.fresh_reg("rnd");
                self.fw
                    .emit(&format!("{out} = call double @flick_posix_random_next()"));
                Ok(Some(LlvmVal::new(LlvmType::F64, out)))
            }
            ("Http.Router.RouteContext", "params") => {
                for a in args {
                    let v = self.lower_expr_live(a, live_after)?;
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &v);
                }
                Ok(Some(self.emit_http_route_params_list(whole.ty.as_ref())))
            }
            _ => Ok(None),
        }
    }

    pub(super) fn emit_posix_args(&mut self) -> LlvmVal {
        self.rt.usage.mark_posix();
        self.rt.require_utf16(self.mw);
        self.rt.require_array(self.mw);
        self.mw.declare_extern(
            "flick_posix_arg_count",
            "declare i32 @flick_posix_arg_count() nounwind",
        );
        self.mw.declare_extern(
            "flick_posix_arg_at",
            "declare noalias ptr @flick_posix_arg_at(i32) nounwind",
        );
        let ptr_sz = u32::from(self.rt.profile.pointer_bits) / 8;
        let count = self.fw.fresh_reg("pargs.n");
        self.fw
            .emit(&format!("{count} = call i32 @flick_posix_arg_count()"));
        let arr = self.fw.fresh_reg("pargs.a");
        self.fw.emit(&format!(
            "{arr} = call ptr @flick_array_new(i32 {count}, i32 {count}, i32 {ptr_sz}, i32 1, i16 11)"
        ));
        let idx_slot = self.fw.fresh_reg("pargs.ip");
        self.fw.emit_alloca(&idx_slot, "i32");
        self.fw.emit(&format!("store i32 0, ptr {idx_slot}"));
        let lbl_cond = self.fw.fresh_label("pargs.cond");
        let lbl_body = self.fw.fresh_label("pargs.body");
        let lbl_done = self.fw.fresh_label("pargs.done");
        self.fw.emit_term(&format!("br label %{lbl_cond}"));
        self.fw.start_block(&lbl_cond);
        let i = self.fw.fresh_reg("pargs.i");
        let ok = self.fw.fresh_reg("pargs.lt");
        self.fw.emit(&format!("{i} = load i32, ptr {idx_slot}"));
        self.fw.emit(&format!("{ok} = icmp slt i32 {i}, {count}"));
        self.fw
            .emit_term(&format!("br i1 {ok}, label %{lbl_body}, label %{lbl_done}"));
        self.fw.start_block(&lbl_body);
        let item = self.fw.fresh_reg("pargs.s");
        self.fw
            .emit(&format!("{item} = call ptr @flick_posix_arg_at(i32 {i})"));
        self.fw.emit(&format!(
            "call void @flick_array_store_ptr(ptr {arr}, i32 {i}, ptr {item})"
        ));
        let next = self.fw.fresh_reg("pargs.ni");
        self.fw.emit(&format!("{next} = add i32 {i}, 1"));
        self.fw.emit(&format!("store i32 {next}, ptr {idx_slot}"));
        self.fw.emit_term(&format!("br label %{lbl_cond}"));
        self.fw.start_block(&lbl_done);
        LlvmVal::new(LlvmType::Ptr, arr)
    }

    pub(super) fn emit_posix_env_lookup(
        &mut self,
        name: &LlvmVal,
        ret_ty: Option<&flick_ir::TypeRef>,
    ) -> LlvmVal {
        self.rt.usage.mark_posix();
        self.rt.require_utf16(self.mw);
        self.mw.declare_extern(
            "flick_posix_env",
            "declare i32 @flick_posix_env(ptr nocapture readonly, ptr nocapture writeonly) nounwind",
        );
        let out_slot = self.fw.fresh_reg("env.out");
        self.fw.emit_alloca(&out_slot, "ptr");
        self.fw.emit(&format!("store ptr null, ptr {out_slot}"));
        let found = self.fw.fresh_reg("env.ok");
        let is_ok = self.fw.fresh_reg("env.b");
        self.fw.emit(&format!(
            "{found} = call i32 @flick_posix_env(ptr {}, ptr {out_slot})",
            name.repr
        ));
        self.fw.emit(&format!("{is_ok} = icmp ne i32 {found}, 0"));
        let out_ty = ret_ty.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let res_slot = self.fw.fresh_reg("env.res");
        self.fw.emit_alloca(&res_slot, &out_ty.ir_name());
        let lbl_some = self.fw.fresh_label("env.some");
        let lbl_none = self.fw.fresh_label("env.none");
        let lbl_end = self.fw.fresh_label("env.done");
        self.fw.emit_term(&format!(
            "br i1 {is_ok}, label %{lbl_some}, label %{lbl_none}"
        ));
        self.fw.start_block(&lbl_some);
        let s_ptr = self.fw.fresh_reg("env.s");
        self.fw.emit(&format!("{s_ptr} = load ptr, ptr {out_slot}"));
        let some_val = self.emit_option_some(LlvmVal::new(LlvmType::Ptr, s_ptr), ret_ty);
        let some_c = self.coerce(some_val, out_ty);
        self.fw.emit(&format!(
            "store {} {}, ptr {res_slot}",
            out_ty.ir_name(),
            some_c.repr
        ));
        self.fw.emit_term(&format!("br label %{lbl_end}"));
        self.fw.start_block(&lbl_none);
        let none_val = self.emit_option_none(ret_ty);
        let none_c = self.coerce(none_val, out_ty);
        self.fw.emit(&format!(
            "store {} {}, ptr {res_slot}",
            out_ty.ir_name(),
            none_c.repr
        ));
        self.fw.emit_term(&format!("br label %{lbl_end}"));
        self.fw.start_block(&lbl_end);
        let final_v = self.fw.fresh_reg("env.v");
        self.fw.emit(&format!(
            "{final_v} = load {}, ptr {res_slot}",
            out_ty.ir_name()
        ));
        LlvmVal::new(out_ty, final_v)
    }
}
