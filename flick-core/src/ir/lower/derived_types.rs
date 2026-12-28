//! The types of the methods that `derived` writes. A backend that lays
//! values out reads them, as it reads the types of written code.

use std::collections::HashMap;
use std::iter;

use flick_ir::TypeDecl;

use crate::ir::{Expr, ExprKind, IrType, Lit, Pat, Stage, Stmt, TypeRef};
use crate::types::Constructor;

struct Typer<'a> {
    module: &'a str,
    decl: &'a TypeDecl,
    locals: HashMap<String, TypeRef>,
}

/// Gives the expressions of `method`, called `name`, of the instance that
/// `decl` of `module` derives their types.
pub(super) fn fill(module: &str, decl: &TypeDecl, name: &str, method: &mut Expr) {
    let of = decl.alias.clone().unwrap_or_else(|| {
        TypeRef::new(IrType::Named {
            module: module.to_owned(),
            name: decl.name.clone(),
            args: vars(&decl.params),
        })
    });
    let ty = match name {
        "default" => of,
        "hash" | "show" => fun(of, result(name)),
        _ => fun(of.clone(), fun(of, result(name))),
    };
    let mut typer = Typer {
        module,
        decl,
        locals: HashMap::new(),
    };
    typer.expr(method, ty);
}

impl Typer<'_> {
    fn expr(&mut self, e: &mut Expr, ty: TypeRef) {
        match &mut e.kind {
            ExprKind::Lambda { params, body } => {
                let mut rest = ty.clone();
                for p in params {
                    let IrType::Fun { param, result, .. } = &*rest else {
                        break;
                    };
                    p.binder_types = self.bind(&mut p.pat, param);
                    p.ty = Some(param.clone());
                    rest = result.clone();
                }
                self.expr(body, rest);
            }
            ExprKind::Match(subject, arms) => {
                let of = self.known(subject);
                self.expr(subject, of.clone());
                for arm in arms {
                    arm.binder_types = self.bind(&mut arm.pat, &of);
                    self.expr(&mut arm.body, ty.clone());
                }
            }
            ExprKind::Block(stmts, body) => {
                for stmt in stmts {
                    if let Stmt::Let {
                        pat,
                        binder_types,
                        value,
                        ..
                    } = stmt
                    {
                        // the index of a constructor
                        self.expr(value, prelude("Int"));
                        *binder_types = self.bind(pat, &prelude("Int"));
                    }
                }
                self.expr(body, ty.clone());
            }
            ExprKind::Binary(_, lhs, rhs) => {
                self.expr(lhs, ty.clone());
                self.expr(rhs, ty.clone());
            }
            ExprKind::App { func, arg, .. } => {
                let of = match &arg.kind {
                    ExprKind::Method { .. } => self.next_field(func),
                    _ => self.known(arg),
                };
                self.expr(arg, of.clone());
                self.expr(func, fun(of, ty.clone()));
            }
            ExprKind::Con(c) => self.constructor(c),
            _ => {}
        }
        e.ty = Some(ty);
    }

    /// The type of a local, of the index of a constructor, or of what a
    /// method gives.
    fn known(&self, e: &Expr) -> TypeRef {
        match &e.kind {
            ExprKind::Local(name) => self.locals[name].clone(),
            ExprKind::Lit(Lit::Int(_)) => prelude("Int"),
            ExprKind::App { func, .. } => self.known(func),
            ExprKind::Method { name, .. } => result(name),
            _ => unreachable!("a derived method matches on and passes no other expression"),
        }
    }

    /// The type of the field that `built`, a constructor with some of its
    /// arguments, takes next.
    fn next_field(&self, mut built: &Expr) -> TypeRef {
        let mut given = 0;
        while let ExprKind::App { func, .. } = &built.kind {
            (built, given) = (func, given + 1);
        }
        let ExprKind::Con(c) = &built.kind else {
            unreachable!("only a constructor takes a method without arguments")
        };
        let mut c = c.clone();
        self.constructor(&mut c);
        c.fields[given].clone()
    }

    fn constructor(&self, c: &mut Constructor) {
        if c.module == self.module
            && c.ty == self.decl.name
            && let Some(declared) = self.decl.constructors.iter().find(|d| d.name == c.name)
        {
            c.fields.clone_from(&declared.fields);
            c.type_args = vars(&self.decl.params);
        }
    }

    fn bind(&mut self, pat: &mut Pat, ty: &TypeRef) -> Vec<(String, TypeRef)> {
        match pat {
            Pat::Bind(name) => {
                self.locals.insert(name.clone(), ty.clone());
                vec![(name.clone(), ty.clone())]
            }
            Pat::Con(c, fields) => {
                self.constructor(c);
                let fields = iter::zip(fields, &c.fields);
                fields.flat_map(|(pat, ty)| self.bind(pat, ty)).collect()
            }
            _ => Vec::new(),
        }
    }
}

/// What the method `name` gives for a value.
fn result(name: &str) -> TypeRef {
    prelude(match name {
        "eq" => "Bool",
        "compare" => "Ordering",
        "hash" => "Int",
        _ => "String",
    })
}

fn prelude(name: &str) -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Prelude".to_owned(),
        name: name.to_owned(),
        args: Vec::new(),
    })
}

fn vars(params: &[String]) -> Vec<TypeRef> {
    let var = |p: &String| TypeRef::new(IrType::Var(p.clone()));
    params.iter().map(var).collect()
}

fn fun(param: TypeRef, result: TypeRef) -> TypeRef {
    TypeRef::new(IrType::Fun {
        param,
        stage: Stage::Pure,
        result,
    })
}
