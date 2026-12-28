//! Tail-call emission helpers (`MustTail`, `LoopSelf`, `LoopLocal`, `TrampolineScc`)
//! for [`FnLower`].

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SymbolId};

use super::CodegenError;
use super::expr::{FnLower, TailContext, format_call_args};
use super::tail_trampoline::TailMode;
use super::types::LlvmType;

impl FnLower<'_> {
    pub(super) fn try_emit_tail_call(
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
                self.release_owned_and_vars_only();
                self.emit_reset_for_self_tail();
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
                self.release_owned_and_vars_only();
                self.emit_reset_for_self_tail();
                for ((slot, ty), val) in slots.iter().zip(evaled) {
                    let c = self.coerce(val, *ty);
                    self.fw
                        .emit(&format!("store {} {}, ptr {slot}", ty.ir_name(), c.repr));
                }
                self.fw.emit(&format!("store i32 {tag}, ptr {tslot}"));
                self.fw.emit_term(&format!("br label %{dispatch}"));
                Ok(true)
            }
            TailContext::None | TailContext::LoopLocal { .. } => Ok(false),
        }
    }

    pub(super) fn try_emit_local_tail_loop(
        &mut self,
        expr: &SpecExpr,
    ) -> Result<bool, CodegenError> {
        let TailContext::LoopLocal {
            self_name,
            header_lbl,
            param_slots,
            capture_names,
        } = &self.tail_ctx
        else {
            return Ok(false);
        };
        let mut args = Vec::new();
        let mut head = expr;
        while let SpecExprKind::App { func, arg, .. } = &head.kind {
            args.push(arg.as_ref());
            let mut next = func.as_ref();
            while let SpecExprKind::Lift(inner, _)
            | SpecExprKind::Box { expr: inner, .. }
            | SpecExprKind::Unbox { expr: inner, .. } = &next.kind
            {
                next = inner.as_ref();
            }
            head = next;
        }
        let SpecExprKind::Local(name) = &head.kind else {
            return Ok(false);
        };
        if name != self_name || args.len() != param_slots.len() {
            return Ok(false);
        }
        args.reverse();
        let header = header_lbl.clone();
        let slots = param_slots.clone();
        let caps = capture_names.clone();
        let param_sig: Vec<(String, LlvmType)> = slots
            .iter()
            .enumerate()
            .map(|(i, (_, t))| (format!("lp{i}"), *t))
            .collect();
        let evaled = self.eval_args(&args, &param_sig, &caps)?;
        self.trim_owned(&caps);
        let var_names: Vec<String> = self
            .var_scopes
            .iter()
            .rev()
            .flat_map(|scope| scope.iter().rev().cloned())
            .collect();
        for vname in var_names {
            self.emit_release_var_slot(&vname);
        }
        for ((slot, ty), val) in slots.iter().zip(evaled) {
            let c = self.coerce(val, *ty);
            self.fw
                .emit(&format!("store {} {}, ptr {slot}", ty.ir_name(), c.repr));
        }
        self.fw.emit_term(&format!("br label %{header}"));
        Ok(true)
    }
}
