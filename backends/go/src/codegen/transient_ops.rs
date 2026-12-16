//! Per-operation argument evaluation and in-place method call emission for
//! active Go transient collection sessions (`#1055`).

use std::slice;

use flick_backend_support::opt::transient::UpdateOp;
use flick_backend_support::opt::transient::ops::UpdateCall;
use flick_ir::Expr;
use flick_pretty::Document;

use super::Gen;
use super::arith::Native;
use super::closures::quiet;
use super::go_type::{GoType, OptPayload, OptRepr, Typed};
use super::hash_ops::key_want_for;
use super::hash_spec::HashKeyKind;
use super::layout::{Code, call};
use super::list_cb_emit::{cb_is_pure, has_var_assign};
use super::transient_emit::{ActiveSession, SessionRepr};

/// Pre-evaluated arguments for one single-step collection update.
pub(super) enum EvaldUpdateArgs<'a> {
    HashMapInsert(Document<'a>, Document<'a>),
    HashMapRemove(Document<'a>),
    HashMapModify(Document<'a>, Document<'a>),
    HashSetOp(Document<'a>),
    TrieInsert(Document<'a>, Document<'a>),
    TrieRemove(Document<'a>),
    TrieModify(Document<'a>, Document<'a>),
    HashRingAdd(Document<'a>, Document<'a>),
    HashRingRemove(Document<'a>),
}

impl<'a> Gen<'a> {
    /// Evaluates the non-collection arguments of `upd` in exact left-to-right
    /// order, spilling temporaries when `spill_for_later` is `true` (used when
    /// inner updates or target expressions still need to run afterwards).
    pub(super) fn eval_update_args(
        &mut self,
        repr: &SessionRepr,
        upd: &UpdateCall<'_>,
        spill_for_later: bool,
    ) -> EvaldUpdateArgs<'a> {
        match (repr, upd.op) {
            (SessionRepr::HashMap { key, val }, UpdateOp::Insert) => {
                let k_want = key_want_for(key);
                let vs =
                    self.ordered_into(&[upd.args[0], upd.args[1]], &[k_want.clone(), val.clone()]);
                let k_doc = self.maybe_spill(vs[0], k_want, spill_for_later);
                let v_doc = self.maybe_spill(vs[1], val.clone(), spill_for_later);
                EvaldUpdateArgs::HashMapInsert(k_doc, v_doc)
            }
            (SessionRepr::HashMap { key, .. }, UpdateOp::Remove) => {
                let k_want = key_want_for(key);
                let k = self.expr_into(upd.args[0], k_want.as_ref());
                let k_doc = self.maybe_spill(k, k_want, spill_for_later);
                EvaldUpdateArgs::HashMapRemove(k_doc)
            }
            (SessionRepr::HashMap { key, val }, UpdateOp::Modify) => {
                let k_want = key_want_for(key);
                let k_code = self.expr_into(upd.args[0], k_want.as_ref());
                let k_doc =
                    self.maybe_spill(k_code, k_want, spill_for_later || !quiet(upd.args[1]));
                let cb_doc = if matches!(key, HashKeyKind::Dynamic) {
                    let f = self.expr(upd.args[1]);
                    self.maybe_spill(f, None, spill_for_later)
                } else {
                    self.eval_modify_cb(upd.args[1], val.as_ref(), spill_for_later)
                };
                EvaldUpdateArgs::HashMapModify(k_doc, cb_doc)
            }
            (SessionRepr::HashSet { key }, UpdateOp::Insert | UpdateOp::Remove) => {
                let k_want = key_want_for(key);
                let k = self.expr_into(upd.args[0], k_want.as_ref());
                let k_doc = self.maybe_spill(k, k_want, spill_for_later);
                EvaldUpdateArgs::HashSetOp(k_doc)
            }
            (SessionRepr::Trie { val }, UpdateOp::Insert) => {
                let str_gt = Some(GoType::Scalar(Native::String));
                let vs =
                    self.ordered_into(&[upd.args[0], upd.args[1]], &[str_gt.clone(), val.clone()]);
                let k_doc = self.maybe_spill(vs[0], str_gt, spill_for_later);
                let v_doc = self.maybe_spill(vs[1], val.clone(), spill_for_later);
                EvaldUpdateArgs::TrieInsert(k_doc, v_doc)
            }
            (SessionRepr::Trie { .. }, UpdateOp::Remove) => {
                let str_gt = Some(GoType::Scalar(Native::String));
                let k = self.expr_into(upd.args[0], str_gt.as_ref());
                let k_doc = self.maybe_spill(k, str_gt, spill_for_later);
                EvaldUpdateArgs::TrieRemove(k_doc)
            }
            (SessionRepr::Trie { val }, UpdateOp::Modify) => {
                let str_gt = Some(GoType::Scalar(Native::String));
                let k_code = self.expr_into(upd.args[0], str_gt.as_ref());
                let k_doc =
                    self.maybe_spill(k_code, str_gt, spill_for_later || !quiet(upd.args[1]));
                let cb_doc = if val.is_none() {
                    let f = self.expr(upd.args[1]);
                    self.maybe_spill(f, None, spill_for_later)
                } else {
                    self.eval_modify_cb(upd.args[1], val.as_ref(), spill_for_later)
                };
                EvaldUpdateArgs::TrieModify(k_doc, cb_doc)
            }
            (SessionRepr::HashRing { val }, UpdateOp::Add) => {
                if let Some(v_gt) = val {
                    let opt_f = GoType::Opt(OptRepr::Flag(OptPayload::Float));
                    let w_code = self.eval_ring_weight_opt(upd.args[0]);
                    let w_doc = self.maybe_spill(
                        w_code,
                        Some(opt_f),
                        spill_for_later || !quiet(upd.args[1]),
                    );
                    let n_code = self.expr_into(upd.args[1], Some(v_gt));
                    let n_doc = self.maybe_spill(n_code, Some(v_gt.clone()), spill_for_later);
                    EvaldUpdateArgs::HashRingAdd(w_doc, n_doc)
                } else {
                    let vs = self.ordered(&[upd.args[0], upd.args[1]]);
                    let o_doc = self.maybe_spill(vs[0], None, spill_for_later);
                    let n_doc = self.maybe_spill(vs[1], None, spill_for_later);
                    EvaldUpdateArgs::HashRingAdd(o_doc, n_doc)
                }
            }
            (SessionRepr::HashRing { val }, UpdateOp::Remove) => {
                let n_code = self.expr_into(upd.args[0], val.as_ref());
                let n_doc = self.maybe_spill(n_code, val.clone(), spill_for_later);
                EvaldUpdateArgs::HashRingRemove(n_doc)
            }
            _ => unreachable!("mismatched collection/op in transient update"),
        }
    }

    fn eval_modify_cb(
        &mut self,
        f_expr: &Expr,
        val_go: Option<&GoType>,
        spill_for_later: bool,
    ) -> Document<'a> {
        let v_opt = val_go.cloned();
        if cb_is_pure(f_expr, 1) && !spill_for_later {
            if self.cb_is_quiet(f_expr) {
                return self.compile_cb1(f_expr, v_opt, val_go);
            }
            if let Some(cb) = self.try_partial_direct_cb(f_expr, slice::from_ref(&v_opt), val_go) {
                return cb;
            }
        } else if cb_is_pure(f_expr, 1) && self.cb_is_quiet(f_expr) && !has_var_assign(f_expr) {
            return self.compile_cb1(f_expr, v_opt, val_go);
        }
        let cb_t = self.eval_cb_spilled(f_expr);
        self.finish_cb1_doc(cb_t, v_opt, val_go)
    }

    fn maybe_spill(
        &mut self,
        code: Code<'a>,
        ty: Option<GoType>,
        need_spill: bool,
    ) -> Document<'a> {
        if need_spill && !code.atomic {
            self.spill_typed(Typed { code, ty }).code.doc
        } else {
            code.doc
        }
    }

    /// Emits one in-place update method call on `sess` using pre-evaluated args.
    pub(super) fn emit_session_call(
        &mut self,
        sess: &ActiveSession<'a>,
        op: UpdateOp,
        args: EvaldUpdateArgs<'a>,
    ) {
        let a = self.a;
        let sv = sess.sess_var;
        let doc = match (op, args) {
            (UpdateOp::Insert, EvaldUpdateArgs::HashMapInsert(k, v)) => {
                let fb = self.context();
                call(a, a.alloc_str(&format!("{sv}.Set")), [fb, k, v])
            }
            (
                UpdateOp::Remove,
                EvaldUpdateArgs::HashMapRemove(k)
                | EvaldUpdateArgs::HashSetOp(k)
                | EvaldUpdateArgs::HashRingRemove(k),
            ) => {
                let fb = self.context();
                call(a, a.alloc_str(&format!("{sv}.Remove")), [fb, k])
            }
            (
                UpdateOp::Modify,
                EvaldUpdateArgs::HashMapModify(k, f) | EvaldUpdateArgs::TrieModify(k, f),
            ) => {
                let fb = self.context();
                call(a, a.alloc_str(&format!("{sv}.Modify")), [fb, k, f])
            }
            (UpdateOp::Insert, EvaldUpdateArgs::HashSetOp(k)) => {
                let fb = self.context();
                call(a, a.alloc_str(&format!("{sv}.Insert")), [fb, k])
            }
            (UpdateOp::Insert, EvaldUpdateArgs::TrieInsert(k, v)) => {
                call(a, a.alloc_str(&format!("{sv}.Set")), [k, v])
            }
            (UpdateOp::Remove, EvaldUpdateArgs::TrieRemove(k)) => {
                call(a, a.alloc_str(&format!("{sv}.Remove")), [k])
            }
            (UpdateOp::Add, EvaldUpdateArgs::HashRingAdd(w, n)) => {
                let fb = self.context();
                call(a, a.alloc_str(&format!("{sv}.Add")), [fb, w, n])
            }
            _ => unreachable!("mismatched transient op and evaluated args"),
        };
        self.emit(doc);
    }
}
