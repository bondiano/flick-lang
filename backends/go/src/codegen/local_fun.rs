//! Direct typed Go function variables for local `Stmt::Fun` bindings.
//!
//! A monomorphic-parameter/result local function (`dicts.is_empty()` with a
//! `Lambda` body whose shape has `types.any()`) is emitted as a typed Go
//! function variable (`var l_f func(*flickrt.Fiber, ...) ...`) instead of an
//! erased `flickrt.Value`. Saturated calls emit direct typed Go calls; partial
//! applications and first-class value uses wrap the variable on demand via
//! `curried(...)`.

use std::mem;

use flick_backend_support::tail::{Callee, Target};
use flick_ir::{Expr, ExprKind, Param, Stmt};
use flick_pretty::{Document, docvec};

use super::closures::{Call, callee, curried, poly};
use super::go_type::{GoType, Typed, Want};
use super::layout::{Code, block, typed_signature};
use super::shape::{self, Shape, Types};
use super::{Gen, names};

/// Metadata for an in-scope typed local `Stmt::Fun` Go function variable.
#[derive(Debug, Clone)]
pub(super) struct LocalFunc<'a> {
    pub(super) var: &'a str,
    pub(super) params: usize,
    pub(super) effects: u64,
    pub(super) types: Types,
}

impl LocalFunc<'_> {
    pub(super) fn effectful(&self) -> bool {
        self.params > 0 && (self.effects >> (self.params - 1)) & 1 == 1
    }
}

/// Go function type signature for a typed local function variable (`dicts == 0`).
pub(super) fn local_func_go_type(types: &Types, params: usize) -> String {
    let mut param_tys = vec!["*flickrt.Fiber".to_owned()];
    if !types.nullary {
        for i in 0..params {
            param_tys.push(
                types
                    .param(i)
                    .map_or_else(|| "flickrt.Value".to_owned(), GoType::go_type),
            );
        }
    }
    let ret = types
        .result()
        .map_or_else(|| "flickrt.Value".to_owned(), GoType::go_type);
    format!("func({}) {ret}", param_tys.join(", "))
}

impl<'a> Gen<'a> {
    /// Returns `(params, effects, types)` when a `Stmt::Fun` qualifies for
    /// direct typed local emission.
    pub(super) fn typed_local_fun_shape(
        &self,
        dicts: &[String],
        value: &Expr,
    ) -> Option<(usize, u64, Types)> {
        if !dicts.is_empty() {
            return None;
        }
        let ExprKind::Lambda { params, body } = &value.kind else {
            return None;
        };
        if params.is_empty() || params.len() > 64 {
            return None;
        }
        let decls = self.decls?;
        let Shape::Func {
            params: count,
            effects,
            types,
            ..
        } = shape::function(self.input, decls, 0, params, body)
        else {
            return None;
        };
        if !types.any() || (effects & !(1u64 << (count - 1))) != 0 {
            return None;
        }
        Some((count, effects, types))
    }

    /// Looks up a typed local function callable directly in the current fiber context.
    pub(super) fn local_direct_shape(&self, name: &str) -> Option<LocalFunc<'a>> {
        let lf = self.local_funcs.get(name)?;
        (self.fiber.is_some() || !lf.effectful()).then(|| lf.clone())
    }

    /// Wraps a typed local Go function variable as a first-class curried `flickrt.Value`.
    pub(super) fn local_func_value(&mut self, lf: &LocalFunc<'a>) -> Code<'a> {
        self.register_types(&lf.types);
        self.record_types_conv(&lf.types, 0);
        let nullary = lf.types.nullary;
        curried(
            self.a,
            &callee(self.a, lf.var, 0, lf.types.clone()),
            Vec::new(),
            lf.params,
            lf.effects,
            nullary,
            &mut || self.temp(),
        )
    }

    /// Evaluates `ExprKind::Local(name)`, wrapping typed local functions on demand.
    pub(super) fn local_expr(&mut self, name: &str, want: Want<'_>) -> Typed<'a> {
        if let Some(lf) = self.local_funcs.get(name).cloned() {
            return Typed {
                code: self.local_func_value(&lf),
                ty: None,
            };
        }
        match want {
            Want::Value if self.raw_origins.contains_key(name) => Typed {
                code: self.code(self.raw_origins[name]),
                ty: None,
            },
            _ => Typed {
                code: self.code(&names::local(name)),
                ty: self.go_types.get(name).cloned(),
            },
        }
    }

    /// Resolves `ExprKind::Local(name)` as an application head.
    pub(super) fn local_app_target(&mut self, name: &str) -> (Call<'a>, Vec<Code<'a>>, usize, u64) {
        if let Some(lf) = self.local_direct_shape(name) {
            self.register_types(&lf.types);
            let make = callee(self.a, lf.var, 0, lf.types);
            (make, Vec::new(), lf.params, lf.effects)
        } else {
            let f = self.local_expr(name, Want::Value).code;
            let f = self.spill(f);
            (Box::new(move |_, _: &[Code<'a>]| f), Vec::new(), 0, 0)
        }
    }

    /// Emits a contiguous run of `rec: true` `Stmt::Fun` statements, pre-declaring
    /// every function variable before emitting any body so mutual recursion works.
    pub(super) fn emit_rec_fun_run(&mut self, run: &[Stmt]) {
        let a = self.a;
        let mut plans = Vec::with_capacity(run.len());
        for stmt in run {
            let Stmt::Fun {
                name, dicts, value, ..
            } = stmt
            else {
                unreachable!("rec fun run contains only Stmt::Fun");
            };
            self.go_types.remove(name);
            self.raw_origins.remove(name);
            self.forget_schema_local(name);
            let l = a.alloc_str(&names::local(name));
            if let Some((params, effects, types)) = self.typed_local_fun_shape(dicts, value) {
                self.register_types(&types);
                let fn_ty = a.alloc_str(&local_func_go_type(&types, params));
                self.emit(docvec![a, "var ", l, " ", fn_ty]);
                self.emit_guard(l);
                self.local_funcs.insert(
                    name.clone(),
                    LocalFunc {
                        var: l,
                        params,
                        effects,
                        types: types.clone(),
                    },
                );
                plans.push(Some((l, effects, types)));
            } else {
                self.local_funcs.remove(name);
                self.emit(docvec![a, "var ", l, " flickrt.Value"]);
                self.emit_guard(l);
                plans.push(None);
            }
        }
        for (stmt, plan) in run.iter().zip(plans) {
            let Stmt::Fun {
                name, dicts, value, ..
            } = stmt
            else {
                unreachable!("rec fun run contains only Stmt::Fun");
            };
            self.line(value.span);
            if let Some((l, effects, types)) = plan {
                let ExprKind::Lambda { params, body } = &value.kind else {
                    unreachable!("typed local fun has Lambda body");
                };
                let closure_doc =
                    self.compile_typed_local_closure(name, true, params, body, effects, &types);
                self.emit(docvec![a, l, " = ", closure_doc]);
            } else {
                let l = a.alloc_str(&names::local(name));
                self.emit_untyped_fun_assign(name, l, true, dicts, value);
            }
        }
    }

    /// Emits a non-recursive `Stmt::Fun` statement.
    pub(super) fn emit_nonrec_fun(&mut self, name: &str, dicts: &[String], value: &Expr) {
        let a = self.a;
        if let Some((params_n, effects, types)) = self.typed_local_fun_shape(dicts, value) {
            let ExprKind::Lambda { params, body } = &value.kind else {
                unreachable!("typed local fun has Lambda body");
            };
            self.register_types(&types);
            let closure_doc =
                self.compile_typed_local_closure(name, false, params, body, effects, &types);
            let l = a.alloc_str(&names::local(name));
            let fn_ty = a.alloc_str(&local_func_go_type(&types, params_n));
            self.emit(docvec![a, "var ", l, " ", fn_ty, " = ", closure_doc]);
            self.emit_guard(l);
            self.go_types.remove(name);
            self.raw_origins.remove(name);
            self.forget_schema_local(name);
            self.local_funcs.insert(
                name.to_owned(),
                LocalFunc {
                    var: l,
                    params: params_n,
                    effects,
                    types,
                },
            );
            return;
        }
        self.go_types.remove(name);
        self.raw_origins.remove(name);
        self.forget_schema_local(name);
        self.local_funcs.remove(name);
        let l = a.alloc_str(&names::local(name));
        self.emit(docvec![a, "var ", l, " flickrt.Value"]);
        self.emit_guard(l);
        self.emit_untyped_fun_assign(name, l, false, dicts, value);
    }

    fn compile_typed_local_closure(
        &mut self,
        name: &str,
        rec: bool,
        params: &[Param],
        body: &Expr,
        effects: u64,
        types: &Types,
    ) -> Document<'a> {
        let a = self.a;
        let effectful = !params.is_empty() && (effects >> (params.len() - 1)) & 1 == 1;
        let saved = (
            mem::replace(&mut self.fiber, effectful.then_some("fb")),
            self.context.replace("fb"),
        );
        let target = rec.then(|| Target {
            callee: Callee::Local(name.to_owned()),
            dicts: Vec::new(),
        });
        let (heads, stmts) = self.function_body(params, body, target, types);
        (self.fiber, self.context) = saved;
        let sig = typed_signature(&heads, 0, types);
        let ret = self.go_type_name(types.result());
        docvec![a, "func(", sig, ") ", ret, " ", block(a, stmts)]
    }

    fn emit_untyped_fun_assign(
        &mut self,
        name: &str,
        l: &'a str,
        rec: bool,
        dicts: &[String],
        value: &Expr,
    ) {
        let a = self.a;
        let mark = self.givens.len();
        let ds = self.bind_givens(dicts);
        let target = rec.then(|| Target {
            callee: Callee::Local(name.to_owned()),
            dicts: dicts.to_vec(),
        });
        let saved = (!ds.is_empty()).then(|| {
            (
                self.tail.take(),
                mem::replace(&mut self.generator, false),
                self.fiber.take(),
                self.context.replace("fb"),
                self.returns.take(),
            )
        });
        let (stmts, v) = self.block(|g| match &value.kind {
            ExprKind::Lambda { params, body } => g.lambda(params, body, target),
            _ => g.expr(value),
        });
        if let Some(saved) = saved {
            (
                self.tail,
                self.generator,
                self.fiber,
                self.context,
                self.returns,
            ) = saved;
        }
        self.givens.truncate(mark);
        if ds.is_empty() {
            self.buf.extend(stmts);
            self.emit(docvec![a, l, " = ", v]);
        } else {
            self.emit(docvec![a, l, " = ", poly(a, &ds, stmts, v)]);
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use flick_backend_support::Known;
    use flick_ir::{
        Arith, BinOp, Exports, Expr, ExprKind, FileId, Initialization, Item, ItemKind, Lang,
        LangItem, Lit, Module, Namespace, Num, Param, Pat, Span, Stage, Stmt, TypeInterner,
        TypeRef,
    };

    use super::super::{Bindings, Input, go_module};

    fn parity_stmt(
        sp: Span,
        int_ty: &TypeRef,
        bool_ty: &TypeRef,
        name: &str,
        other: &str,
        base: bool,
    ) -> Stmt {
        let n_ref = Expr::with_ty(ExprKind::Local("n".into()), sp, Some(int_ty.clone()));
        let cond = Expr::with_ty(
            ExprKind::Binary(
                BinOp::Eq,
                Box::new(n_ref.clone()),
                Box::new(Expr::with_ty(
                    ExprKind::Lit(Lit::Int(0)),
                    sp,
                    Some(int_ty.clone()),
                )),
            ),
            sp,
            Some(bool_ty.clone()),
        );
        let dec = Expr::with_ty(
            ExprKind::Binary(
                BinOp::Arith(Arith::Sub, Num::Int),
                Box::new(n_ref),
                Box::new(Expr::with_ty(
                    ExprKind::Lit(Lit::Int(1)),
                    sp,
                    Some(int_ty.clone()),
                )),
            ),
            sp,
            Some(int_ty.clone()),
        );
        let call_other = Expr::with_ty(
            ExprKind::App {
                func: Box::new(Expr::new(ExprKind::Local(other.into()), sp)),
                arg: Box::new(dec),
                stage: Stage::Pure,
                arg_first: false,
            },
            sp,
            Some(bool_ty.clone()),
        );
        let body = Expr::with_ty(
            ExprKind::If(
                Box::new(cond),
                Box::new(Expr::with_ty(
                    ExprKind::Lit(Lit::Bool(base)),
                    sp,
                    Some(bool_ty.clone()),
                )),
                Box::new(call_other),
            ),
            sp,
            Some(bool_ty.clone()),
        );
        Stmt::Fun {
            name: name.into(),
            rec: true,
            type_params: Vec::new(),
            dicts: Vec::new(),
            dict_constraints: Vec::new(),
            ty: None,
            value: Expr::new(
                ExprKind::Lambda {
                    params: vec![Param {
                        pat: Pat::Bind("n".into()),
                        stage: Stage::Pure,
                        ty: Some(int_ty.clone()),
                        binder_types: Vec::new(),
                    }],
                    body: Box::new(body),
                },
                sp,
            ),
        }
    }

    #[test]
    fn mutually_recursive_typed_local_funs_are_predeclared_and_called_directly() {
        let sp = Span::new(FileId::new(0), 0, 0);
        let mut types = TypeInterner::new();
        let int_ty = types.named("Prelude", "Int", Vec::new());
        let bool_ty = types.named("Prelude", "Bool", Vec::new());
        let res = Expr::with_ty(
            ExprKind::App {
                func: Box::new(Expr::new(ExprKind::Local("even".into()), sp)),
                arg: Box::new(Expr::with_ty(
                    ExprKind::Lit(Lit::Int(6)),
                    sp,
                    Some(int_ty.clone()),
                )),
                stage: Stage::Pure,
                arg_first: false,
            },
            sp,
            Some(bool_ty.clone()),
        );
        let block = Expr::with_ty(
            ExprKind::Block(
                vec![
                    parity_stmt(sp, &int_ty, &bool_ty, "even", "odd", true),
                    parity_stmt(sp, &int_ty, &bool_ty, "odd", "even", false),
                ],
                Box::new(res),
            ),
            sp,
            Some(bool_ty.clone()),
        );
        let lang_items = [(Lang::Int, "Int"), (Lang::Bool, "Bool")]
            .into_iter()
            .map(|(role, name)| LangItem {
                lang: role.name().into(),
                module: "Prelude".into(),
                namespace: Namespace::Type,
                name: name.into(),
                package: None,
            })
            .collect::<Vec<_>>();
        let lang = Known::of(&lang_items);
        let module = Module {
            builtin: false,
            name: "App".into(),
            items: vec![Item {
                span: sp,
                kind: ItemKind::Value {
                    name: "result".into(),
                    type_params: Vec::new(),
                    dicts: Vec::new(),
                    dict_constraints: Vec::new(),
                    ty: Some(bool_ty),
                    body: block,
                },
            }],
            types: Vec::new(),
            preambles: Vec::new(),
            labels: BTreeMap::new(),
            initialization: Initialization::default(),
            records: BTreeMap::new(),
            package: None,
            exports: Exports::default(),
        };
        let empty = BTreeMap::new();
        let bindings = Bindings::parse([]);
        let own = [&module];
        let out = go_module(
            &Input {
                own: &own,
                builtins: &[],
                entry: "App",
                suites: &[],
                test: false,
                paths: &empty,
                lines: &[],
                sources: &[],
                foreign: &BTreeMap::new(),
                bindings: &bindings,
                lang: &lang,
            },
            "App",
        );
        assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
        let code = out.files.into_iter().next().expect("App Go file").1;
        let decl_even = code
            .find("var l_even func(*flickrt.Fiber, int32) bool")
            .unwrap_or_else(|| panic!("missing typed var l_even:\n{code}"));
        let decl_odd = code
            .find("var l_odd func(*flickrt.Fiber, int32) bool")
            .unwrap_or_else(|| panic!("missing typed var l_odd:\n{code}"));
        let assign_even = code
            .find("l_even = func(")
            .unwrap_or_else(|| panic!("missing l_even assignment:\n{code}"));
        assert!(
            decl_even < assign_even && decl_odd < assign_even,
            "both rec vars must be pre-declared before first body:\n{code}"
        );
        assert!(
            code.contains("l_odd(fb,") && code.contains("l_even(fb,"),
            "mutual calls must be direct typed calls:\n{code}"
        );
    }
}
