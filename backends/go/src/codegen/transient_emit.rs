//! Low-level Go emission primitives for edit-token transient collection
//! sessions (`#1055`): session setup (`Begin`), linear step traversal,
//! `Finish`, and loop IIFE wrapping.

use flick_backend_support::opt::transient::CollectionKind;
use flick_backend_support::opt::transient::ops::match_update_call;
use flick_ir::{Expr, ExprKind, IrType, Pat, Stmt};
use flick_pretty::{Document, docvec};

use super::Gen;
use super::decide::ArmOut;
use super::go_type::GoType;
use super::hash_ops::key_want_for;
use super::hash_spec::{HashKeyKind, classify_hash_key, key_box_fn_expr, map_val_go_type};
use super::hashring_ops::hashring_val_go_type;
use super::layout::{Code, block, call, if_else, statement};
use super::trie_ops::trie_val_go_type;

/// Concrete Go session representation for an active transient session.
#[derive(Clone)]
pub(super) enum SessionRepr {
    HashMap {
        key: HashKeyKind,
        val: Option<GoType>,
    },
    HashSet {
        key: HashKeyKind,
    },
    Trie {
        val: Option<GoType>,
    },
    HashRing {
        val: Option<GoType>,
    },
}

/// Live transient session variable tracked during Go block/loop emission.
#[derive(Clone)]
pub(super) struct ActiveSession<'a> {
    pub(super) sess_var: &'a str,
    pub(super) repr: SessionRepr,
    pub(super) collection: CollectionKind,
    pub(super) is_var: bool,
    /// When this entry is a single-use `let` alias of an active `let mut`
    /// variable, stores the owning `let mut` variable name.
    pub(super) alias_of: Option<String>,
}

impl<'a> Gen<'a> {
    /// Selects the typed or dynamic Go session representation for `coll` at `ir_ty`.
    pub(super) fn resolve_session_repr(
        &mut self,
        coll: CollectionKind,
        ir_ty: Option<&IrType>,
    ) -> SessionRepr {
        match coll {
            CollectionKind::HashMap => {
                if let Some((k_go, v_go)) = self.hashmap_kv_types(ir_ty) {
                    let key = classify_hash_key(k_go.as_ref());
                    if let Some(kt) = key_want_for(&key) {
                        self.register_go_type(&kt);
                    }
                    let val = map_val_go_type(v_go.as_ref());
                    if let Some(ref vt) = val {
                        self.register_go_type(vt);
                    }
                    SessionRepr::HashMap { key, val }
                } else {
                    SessionRepr::HashMap {
                        key: HashKeyKind::Dynamic,
                        val: None,
                    }
                }
            }
            CollectionKind::HashSet => {
                let e_go = self.hashset_elem_type(ir_ty);
                let key = classify_hash_key(e_go.as_ref());
                if let Some(kt) = key_want_for(&key) {
                    self.register_go_type(&kt);
                }
                SessionRepr::HashSet { key }
            }
            CollectionKind::Trie => {
                let val = trie_val_go_type(self.trie_val_type(ir_ty).as_ref());
                if let Some(ref vt) = val {
                    self.register_go_type(vt);
                }
                SessionRepr::Trie { val }
            }
            CollectionKind::HashRing => {
                let val = self
                    .hashring_elem_type(ir_ty)
                    .and_then(|v| hashring_val_go_type(Some(&v)));
                if let Some(ref vt) = val {
                    self.register_go_type(vt);
                }
                SessionRepr::HashRing { val }
            }
        }
    }

    /// Emits `tS := flickrt.<Begin>(...)` (plus optional `defer tS.Abort()`).
    pub(super) fn emit_begin_session(
        &mut self,
        coll: CollectionKind,
        ir_ty: Option<&IrType>,
        init_doc: Document<'a>,
        is_var: bool,
        defer_abort: bool,
    ) -> ActiveSession<'a> {
        let repr = self.resolve_session_repr(coll, ir_ty);
        let a = self.a;
        let sess_var = self.temp();
        let begin_call = match &repr {
            SessionRepr::HashMap { key, val } => {
                let fb = self.context();
                let v_ty = self.go_type_name(val.as_ref());
                match key {
                    HashKeyKind::Int => {
                        let callee = a.alloc_str(&format!("flickrt.HashMapBeginInt[{v_ty}]"));
                        call(a, callee, [fb, init_doc])
                    }
                    HashKeyKind::String => {
                        let callee = a.alloc_str(&format!("flickrt.HashMapBeginString[{v_ty}]"));
                        call(a, callee, [fb, init_doc])
                    }
                    HashKeyKind::Comparable(kt) => {
                        let k_ty = kt.go_type();
                        let box_k = a.text(a.alloc_str(&key_box_fn_expr(kt)));
                        let callee =
                            a.alloc_str(&format!("flickrt.HashMapBeginComparable[{k_ty}, {v_ty}]"));
                        call(a, callee, [fb, init_doc, box_k])
                    }
                    HashKeyKind::Dynamic => call(a, "flickrt.HashMapBeginDyn", [fb, init_doc]),
                }
            }
            SessionRepr::HashSet { key } => {
                let fb = self.context();
                match key {
                    HashKeyKind::Int => call(a, "flickrt.HashSetBeginInt", [fb, init_doc]),
                    HashKeyKind::String => call(a, "flickrt.HashSetBeginString", [fb, init_doc]),
                    HashKeyKind::Comparable(kt) => {
                        let k_ty = kt.go_type();
                        let box_k = a.text(a.alloc_str(&key_box_fn_expr(kt)));
                        let callee =
                            a.alloc_str(&format!("flickrt.HashSetBeginComparable[{k_ty}]"));
                        call(a, callee, [fb, init_doc, box_k])
                    }
                    HashKeyKind::Dynamic => call(a, "flickrt.HashSetBeginDyn", [fb, init_doc]),
                }
            }
            SessionRepr::Trie { val } => match val {
                Some(vt) => {
                    let v_ty = vt.go_type();
                    let callee = a.alloc_str(&format!("flickrt.TrieBegin[{v_ty}]"));
                    call(a, callee, [init_doc])
                }
                None => call(a, "flickrt.TrieBeginDyn", [init_doc]),
            },
            SessionRepr::HashRing { val } => match val {
                Some(vt) => {
                    let v_ty = vt.go_type();
                    let callee = a.alloc_str(&format!("flickrt.HashRingBegin[{v_ty}]"));
                    call(a, callee, [init_doc])
                }
                None => call(a, "flickrt.HashRingBeginDyn", [init_doc]),
            },
        };
        self.emit(docvec![a, sess_var, " := ", begin_call]);
        if defer_abort {
            self.emit(docvec![a, "defer ", sess_var, ".Abort()"]);
        }
        ActiveSession {
            sess_var,
            repr,
            collection: coll,
            is_var,
            alias_of: None,
        }
    }

    /// Returns `<sess_var>.Finish()` as a `Code`.
    pub(super) fn emit_finish_call(&self, sess: &ActiveSession<'a>) -> Code<'a> {
        let callee = self.a.alloc_str(&format!("{}.Finish", sess.sess_var));
        Code::call(call(self.a, callee, []))
    }

    /// Emits an approved linear update expression `e` directly into `sess`,
    /// threading binding `name` (`is_var` selects `ExprKind::Var` vs `Local`)
    /// while preserving exact Flick evaluation order.
    pub(super) fn emit_linear_step(
        &mut self,
        sess: &ActiveSession<'a>,
        e: &Expr,
        name: &str,
        is_var: bool,
    ) {
        match &e.kind {
            ExprKind::Local(n) if !is_var && n == name => return,
            ExprKind::Var(n) if is_var && n == name => return,
            _ => {}
        }
        if let Some(upd) = match_update_call(e, self.input.builtins, self.module) {
            if upd.piped {
                self.emit_linear_step(sess, upd.target, name, is_var);
                let evald = self.eval_update_args(&sess.repr, &upd, false);
                self.emit_session_call(sess, upd.op, evald);
            } else {
                let target_is_leaf = match &upd.target.kind {
                    ExprKind::Local(n) => !is_var && n == name,
                    ExprKind::Var(n) => is_var && n == name,
                    _ => false,
                };
                let evald = self.eval_update_args(&sess.repr, &upd, !target_is_leaf);
                if !target_is_leaf {
                    self.emit_linear_step(sess, upd.target, name, is_var);
                }
                self.emit_session_call(sess, upd.op, evald);
            }
            return;
        }
        match &e.kind {
            ExprKind::If(cond, then_e, else_e) => {
                let test = self.expr_bool(cond).doc;
                let saved_funcs = self.local_funcs.clone();
                let (then_stmts, ()) =
                    self.block(|g| g.emit_linear_step(sess, then_e, name, is_var));
                self.local_funcs = saved_funcs.clone();
                let (else_stmts, ()) =
                    self.block(|g| g.emit_linear_step(sess, else_e, name, is_var));
                self.local_funcs = saved_funcs;
                self.emit(if_else(self.a, test, then_stmts, else_stmts));
            }
            ExprKind::Match(scrut, arms) => {
                let s = self.expr_typed(scrut);
                let s = self.spill_typed(s);
                let out = ArmOut::Linear(Box::new(sess.clone()), self.a.alloc_str(name), is_var);
                self.arms(s.code.doc, s.ty.as_ref(), arms, &out);
            }
            ExprKind::Block(stmts, res) => {
                let mut cur_name = name.to_owned();
                let mut cur_is_var = is_var;
                for stmt in stmts {
                    if let Stmt::Let {
                        pat: Pat::Bind(alias),
                        value,
                        ..
                    } = stmt
                        && expr_uses_binding(value, &cur_name, cur_is_var)
                    {
                        self.line(value.span);
                        self.emit_linear_step(sess, value, &cur_name, cur_is_var);
                        cur_name.clone_from(alias);
                        cur_is_var = false;
                        continue;
                    }
                    self.stmt(stmt);
                }
                self.emit_linear_step(sess, res, &cur_name, cur_is_var);
            }
            _ => unreachable!("safety analysis approved only linear update forms"),
        }
    }

    /// Wraps an effectful session inside a Go loop in a self-calling closure so
    /// `defer sess.Abort()` runs per iteration rather than leaking until return.
    pub(super) fn wrap_loop_iife(&mut self, f: impl FnOnce(&mut Self) -> Code<'a>) -> Code<'a> {
        let a = self.a;
        let saved_loop = self.in_go_loop;
        self.in_go_loop = false;
        let (mut stmts, res) = self.block(f);
        self.in_go_loop = saved_loop;
        stmts.push(statement(a, docvec![a, "return ", res]).into());
        Code::call(docvec![a, "func() flickrt.Value ", block(a, stmts), "()"])
    }
}

pub(super) fn expr_uses_binding(e: &Expr, name: &str, is_var: bool) -> bool {
    match &e.kind {
        ExprKind::Local(n) if !is_var && n == name => true,
        ExprKind::Var(n) if is_var && n == name => true,
        ExprKind::Block(stmts, res) => {
            stmts.iter().any(|s| match s {
                Stmt::Let { value, .. }
                | Stmt::Var { value, .. }
                | Stmt::Expr(value)
                | Stmt::Fun { value, .. } => expr_uses_binding(value, name, is_var),
                Stmt::Assign(lhs, value) => {
                    (is_var && lhs == name) || expr_uses_binding(value, name, is_var)
                }
            }) || expr_uses_binding(res, name, is_var)
        }
        _ => {
            let mut found = false;
            e.each_child(&mut |c| found |= expr_uses_binding(c, name, is_var));
            found
        }
    }
}
