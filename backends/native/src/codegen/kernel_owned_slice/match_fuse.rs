//! Zero-allocation `match OwnedArray.slice_get s i with | Ok x -> ... | Err _ -> ...`
//! fusion lowering for `flick/native`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use flick_backend_support::specialize::{SpecArm, SpecExpr, SpecExprKind, SpecPat};
use flick_ir::Constructor;

use super::super::CodegenError;
use super::super::collections::{collection_elem_layout, collection_item_type};
use super::super::expr::{FnLower, expand_direct_closure_captures};
use super::super::numeric::LlvmVal;
use super::super::ownership::{collect_used_locals, emit_release_val};
use super::super::types::{LlvmType, llvm_type_of_rep_unboxed};

fn match_ok_arm(arm: &SpecArm) -> Option<(&Constructor, Option<&str>)> {
    if arm.guard.is_some() {
        return None;
    }
    let SpecPat::Con { ctor, args, .. } = &arm.pat else {
        return None;
    };
    if ctor.name != "Ok" || args.len() != 1 {
        return None;
    }
    match &args[0] {
        SpecPat::Bind(name) => Some((ctor, Some(name.as_str()))),
        SpecPat::Wild => Some((ctor, None)),
        _ => None,
    }
}

fn is_wild_err_arm(arm: &SpecArm) -> bool {
    if arm.guard.is_some() {
        return false;
    }
    match &arm.pat {
        SpecPat::Wild => true,
        SpecPat::Con { ctor, args, .. } => {
            ctor.name == "Err" && args.len() == 1 && matches!(args[0], SpecPat::Wild)
        }
        _ => false,
    }
}

impl FnLower<'_> {
    /// Fuses `match OwnedArray.slice_get s i with | Ok x -> ... | Err _ -> ...`
    /// directly into an inline bounds check + element load with zero `Result`
    /// or scalar boxing allocations.
    #[expect(
        clippy::too_many_lines,
        reason = "fuses match-on-slice_get with exact Perceus arm ownership and tail support"
    )]
    pub(in super::super) fn try_lower_match_owned_slice_get(
        &mut self,
        scrut: &SpecExpr,
        arms: &[SpecArm],
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
        tail_ret: Option<LlvmType>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        if arms.len() != 2 {
            return Ok(None);
        }
        let (ok_arm, ok_ctor, ok_binder, err_arm) = if let Some((ctor, var)) =
            match_ok_arm(&arms[0])
            && is_wild_err_arm(&arms[1])
        {
            (&arms[0], ctor, var, &arms[1])
        } else if is_wild_err_arm(&arms[0])
            && let Some((ctor, var)) = match_ok_arm(&arms[1])
        {
            (&arms[1], ctor, var, &arms[0])
        } else {
            return Ok(None);
        };
        if let Some(var) = ok_binder
            && live_after.contains(var)
        {
            return Ok(None);
        }
        let mut args = Vec::new();
        let mut arg_first_flags = Vec::new();
        let mut head = scrut;
        while let SpecExprKind::App {
            func,
            arg,
            arg_first,
            ..
        } = &head.kind
        {
            args.push(arg.as_ref());
            arg_first_flags.push(*arg_first);
            head = func;
        }
        args.reverse();
        if args.len() != 2 || arg_first_flags.iter().any(|&f| f) {
            return Ok(None);
        }
        let SpecExprKind::CallDirect { target, dicts } = &head.kind else {
            return Ok(None);
        };
        if !dicts.is_empty() || self.current_item.as_deref() == Some(target.as_str()) {
            return Ok(None);
        }
        let Some(def) = self.specialized.definitions.get(target) else {
            return Ok(None);
        };
        let Some(sig) = self.sigs.get(target) else {
            return Ok(None);
        };
        if def.source.0 != "OwnedArray.Core" || def.source.1 != "slice_get" || sig.params.len() != 2
        {
            return Ok(None);
        }

        let (s_expr, idx_expr) = (args[0], args[1]);
        let mut arms_live = live_after.clone();
        for arm in arms {
            collect_used_locals(&arm.body, &self.direct_closures, &mut arms_live);
        }
        expand_direct_closure_captures(&mut arms_live, &self.direct_closures);
        let mut s_live = arms_live.clone();
        collect_used_locals(idx_expr, &self.direct_closures, &mut s_live);
        expand_direct_closure_captures(&mut s_live, &self.direct_closures);

        let (s, rel_s) = self.eval_slice_arg(s_expr, &s_live, &arms_live)?;
        let tmark = self.wasm_temps_mark();
        if rel_s {
            self.wasm_push_temp(&s);
        }
        let raw_idx = self.lower_expr_live(idx_expr, &arms_live)?;
        self.wasm_truncate_temps(tmark);
        let idx = self.coerce(raw_idx, LlvmType::I32);

        let mut res_ty =
            llvm_type_of_rep_unboxed(self.program, self.catalog, &whole.rep, whole.ty.as_ref());
        if whole.ty.is_none() && res_ty == LlvmType::Ptr {
            let arm_ty = llvm_type_of_rep_unboxed(
                self.program,
                self.catalog,
                &ok_arm.body.rep,
                ok_arm.body.ty.as_ref(),
            );
            if arm_ty != LlvmType::Ptr {
                res_ty = arm_ty;
            }
        }
        let elem_ref = collection_item_type(s_expr.ty.as_ref())
            .or_else(|| collection_item_type(scrut.ty.as_ref()));
        let (et, es, ek) = collection_elem_layout(
            self.program,
            self.catalog,
            elem_ref,
            self.rt.profile.pointer_bits,
        );
        let binder_ty = self
            .catalog
            .resolve_ctor_fields(self.program, ok_ctor, scrut.ty.as_ref())
            .first()
            .copied()
            .unwrap_or(et);

        self.rt.require_array(self.mw);
        let len = self.emit_owned_len_i32(&s.repr);
        let in_bounds = self.fw.fresh_reg("mosg.ok");
        self.fw
            .emit(&format!("{in_bounds} = icmp ult i32 {}, {len}", idx.repr));
        let l_fast = self.fw.fresh_label("mosg.fast");
        let l_oob = self.fw.fresh_label("mosg.oob");
        let l_done = self.fw.fresh_label("mosg.done");
        self.fw.emit_term(&format!(
            "br i1 {in_bounds}, label %{l_fast}, label %{l_oob}"
        ));

        let saved_locals = self.locals.clone();
        let saved_owned = self.owned.clone();
        let saved_borrowed = self.borrowed_locals.clone();
        let saved_direct = self.direct_closures.clone();
        let saved_arena_locals = self.arena_locals.clone();
        let mut incoming: Vec<(String, String)> = Vec::new();
        let mut post_owned = None;

        self.fw.start_block(&l_fast);
        let loaded = self.emit_owned_elem_load(&s, &idx, et, es, ek);
        if rel_s {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &s);
        }
        let mut ok_used = BTreeSet::new();
        collect_used_locals(&ok_arm.body, &self.direct_closures, &mut ok_used);
        let mut ok_outer_keep = live_after.clone();
        ok_outer_keep.extend(ok_used.iter().cloned());
        expand_direct_closure_captures(&mut ok_outer_keep, &self.direct_closures);
        if let Some(var) = ok_binder {
            ok_outer_keep.remove(var);
        }
        self.trim_owned(&ok_outer_keep);
        if let Some(var) = ok_binder
            && ok_used.contains(var)
        {
            let bound = self.coerce(loaded, binder_ty);
            self.arena_locals.remove(var);
            self.borrowed_locals.remove(var);
            self.locals.insert(var.to_owned(), bound.clone());
            if self.catalog.is_managed(bound.ty) {
                self.owned.insert(var.to_owned(), bound);
            }
        } else if self.catalog.is_managed(loaded.ty) {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &loaded);
        }
        self.lower_fused_arm_body(
            &ok_arm.body,
            live_after,
            tail_ret,
            res_ty,
            &l_done,
            &mut incoming,
            &mut post_owned,
        )?;

        self.locals = saved_locals;
        self.owned = saved_owned;
        self.borrowed_locals = saved_borrowed;
        self.direct_closures = saved_direct;
        self.arena_locals = saved_arena_locals;

        self.fw.start_block(&l_oob);
        if rel_s {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &s);
        }
        let mut err_used = BTreeSet::new();
        collect_used_locals(&err_arm.body, &self.direct_closures, &mut err_used);
        let mut err_outer_keep = live_after.clone();
        err_outer_keep.extend(err_used.iter().cloned());
        expand_direct_closure_captures(&mut err_outer_keep, &self.direct_closures);
        self.trim_owned(&err_outer_keep);
        self.lower_fused_arm_body(
            &err_arm.body,
            live_after,
            tail_ret,
            res_ty,
            &l_done,
            &mut incoming,
            &mut post_owned,
        )?;

        if let Some(expected_ret) = tail_ret {
            return Ok(Some(LlvmVal::new(expected_ret, expected_ret.zero_lit())));
        }
        self.fw.start_block(&l_done);
        if let Some(joined) = post_owned {
            self.owned = joined;
        }
        if incoming.is_empty() {
            return Ok(Some(LlvmVal::new(res_ty, res_ty.zero_lit())));
        }
        let out = self.fw.fresh_reg("mosg.res");
        let mut phi = format!("{out} = phi {} ", res_ty.ir_name());
        for (i, (v, blk)) in incoming.iter().enumerate() {
            if i > 0 {
                phi.push_str(", ");
            }
            let _ = write!(phi, "[ {v}, %{blk} ]");
        }
        self.fw.emit(&phi);
        Ok(Some(LlvmVal::new(res_ty, out)))
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "shared tail/value arm emission for fused slice_get match"
    )]
    fn lower_fused_arm_body(
        &mut self,
        body: &SpecExpr,
        live_after: &BTreeSet<String>,
        tail_ret: Option<LlvmType>,
        res_ty: LlvmType,
        l_done: &str,
        incoming: &mut Vec<(String, String)>,
        post_owned: &mut Option<BTreeMap<String, LlvmVal>>,
    ) -> Result<(), CodegenError> {
        if let Some(expected_ret) = tail_ret {
            self.lower_tail(body, expected_ret)?;
            if let Some(tok) = self.pending_reuse.take()
                && !self.fw.terminated
            {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &tok);
            }
        } else {
            let body_val = self.lower_expr_live(body, live_after)?;
            if let Some(tok) = self.pending_reuse.take() {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &tok);
            }
            if !self.fw.terminated {
                let coerced = self.coerce(body_val, res_ty);
                self.trim_owned(live_after);
                incoming.push((coerced.repr, self.fw.current_block.clone()));
                if post_owned.is_none() {
                    *post_owned = Some(self.owned.clone());
                }
                self.fw.emit_term(&format!("br label %{l_done}"));
            }
        }
        Ok(())
    }
}
