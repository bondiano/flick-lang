//! Release specialization of `==` and `!=` on closed types (#1068):
//! type classification, closedness/inlining checks, and typed-operand dispatch.
//! Open, polymorphic, function, `Ref`, opaque/foreign, GADT-dictionary and
//! `untagged` types keep `$rt.equals`.

use std::collections::{HashMap, HashSet};

use flick_ir::{BinOp, Constructor, Expr, ExprKind, IrType, Lang, Lit, Rep, TypeDecl, TypeRef};

use super::Gen;
use super::doc::Js;
use super::names;

/// What a closed type compares as in JS release code.
pub(super) enum ClosedKind {
    /// Strict JS `===` (`Int`, fixed-width ints, `String`, `Bool`, `BigInt`, `Unit`, literal enums).
    Identity,
    /// `SameValueZero` on IEEE-754 floats (`Float`, `Float32`).
    Float,
    /// All constructors are nullary tagged objects (`a._tag === b._tag`).
    NullaryTagged,
    /// `Option T` (`_tag: "None" | "Some"`, `value`).
    Option(TypeRef),
    /// `Result E A` (`_tag: "Failure" | "Success"`, `failure`, `success`).
    Result(TypeRef, TypeRef),
    /// `List T`.
    List(TypeRef),
    /// Closed record with fields in canonical UTF-16 order.
    Record(Vec<(String, TypeRef)>),
    /// Tuple `(T0, T1, ...)`.
    Tuple(Vec<TypeRef>),
    /// Single-constructor `unboxed` wrapper: represented as its single field.
    Unboxed(TypeRef),
    /// Closed tagged ADT with at least one constructor holding fields.
    TaggedAdt(Vec<(String, Vec<TypeRef>)>),
}

impl<'a, 'd> Gen<'a, 'd> {
    /// Looks up a type declaration across the program (or the current module).
    fn lookup_type(&self, module: &str, name: &str) -> Option<&'a TypeDecl> {
        if let Some(decls) = self.options.types
            && let Some(&decl) = decls.get(&(module, name))
        {
            return Some(decl);
        }
        if module == self.module {
            return self.module_types.get(name).copied();
        }
        None
    }

    /// True when `ty` compares via ECMAScript `SameValueZero` (`Array.prototype.includes`).
    pub(super) fn is_same_value_zero_eq(&self, ty: &IrType) -> bool {
        matches!(
            self.classify_eq(ty),
            Some(ClosedKind::Identity | ClosedKind::Float)
        )
    }

    /// True when `ty` compares by JS `===` without `NaN` (`Int`, `String`, `Bool`, `BigInt`, etc.).
    pub(super) fn is_identity_eq(&self, ty: &IrType) -> bool {
        matches!(self.classify_eq(ty), Some(ClosedKind::Identity))
    }

    /// Release: compares two already-evaluated operands of `==` / `!=` by type
    /// when their type is closed.
    pub(super) fn typed_eq(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        l: Js<'d>,
        r: Js<'d>,
    ) -> Option<Js<'d>> {
        if !self.options.release {
            return None;
        }
        let ty = lhs
            .ty
            .as_deref()
            .filter(|t| self.is_closed_eq(t))
            .or_else(|| rhs.ty.as_deref().filter(|t| self.is_closed_eq(t)))?;
        match self.classify_eq(ty)? {
            ClosedKind::Identity => {
                let sym = if op == BinOp::NotEq { "!==" } else { "===" };
                Some(self.infix_op(l, sym, r))
            }
            ClosedKind::NullaryTagged => {
                let sym = if op == BinOp::NotEq { "!==" } else { "===" };
                let lt = self.member(l, "_tag");
                let rt = self.member(r, "_tag");
                Some(self.infix_op(lt, sym, rt))
            }
            ClosedKind::Float => {
                let non_nan_lit = |e: &Expr| {
                    matches!(
                        &e.kind,
                        ExprKind::Lit(Lit::Float(v)) if !v.is_nan()
                    ) || matches!(
                        &e.kind,
                        ExprKind::Lit(Lit::Float32(v)) if !v.is_nan()
                    )
                };
                if non_nan_lit(lhs) || non_nan_lit(rhs) {
                    let sym = if op == BinOp::NotEq { "!==" } else { "===" };
                    return Some(self.infix_op(l, sym, r));
                }
                let l = self.stabilize_operand(lhs, l);
                let r = self.stabilize_operand(rhs, r);
                let eq = self.emit_float_eq(l, r);
                Some(if op == BinOp::NotEq {
                    self.negate_bool(eq)
                } else {
                    self.wrap_parens(eq)
                })
            }
            _ => {
                let l = if self.needs_stable_operand(ty) {
                    self.stabilize_operand(lhs, l)
                } else {
                    l
                };
                let r = if self.needs_stable_operand(ty) {
                    self.stabilize_operand(rhs, r)
                } else {
                    r
                };
                let eq = self.emit_closed_eq(ty, l, r);
                if op == BinOp::NotEq {
                    return Some(self.negate_bool(eq));
                }
                Some(if eq.paren { self.wrap_parens(eq) } else { eq })
            }
        }
    }

    pub(super) fn list_elem_type(&self, ty: Option<&IrType>) -> Option<TypeRef> {
        let Some(IrType::Named { module, name, args }) = ty else {
            return None;
        };
        (self.options.lang.is(Lang::List, module, name) && args.len() == 1).then(|| args[0].clone())
    }

    /// Whether `ty` is a closed type supported by specialized JS equality.
    pub(super) fn is_closed_eq(&self, ty: &IrType) -> bool {
        let mut visiting = HashSet::new();
        self.check_closed(ty, &mut visiting)
    }

    fn check_closed(&self, ty: &IrType, visiting: &mut HashSet<IrType>) -> bool {
        if !visiting.insert(ty.clone()) {
            // Recursive reference to an already-open closed nominal type.
            return matches!(ty, IrType::Named { .. });
        }
        let ok = match self.classify_eq(ty) {
            None => false,
            Some(ClosedKind::Identity | ClosedKind::Float | ClosedKind::NullaryTagged) => true,
            Some(ClosedKind::Option(t) | ClosedKind::List(t) | ClosedKind::Unboxed(t)) => {
                self.check_closed(&t, visiting)
            }
            Some(ClosedKind::Result(e, a)) => {
                self.check_closed(&e, visiting) && self.check_closed(&a, visiting)
            }
            Some(ClosedKind::Record(fields)) => {
                fields.iter().all(|(_, t)| self.check_closed(t, visiting))
            }
            Some(ClosedKind::Tuple(elems)) => elems.iter().all(|t| self.check_closed(t, visiting)),
            Some(ClosedKind::TaggedAdt(variants)) => variants
                .iter()
                .all(|(_, fields)| fields.iter().all(|t| self.check_closed(t, visiting))),
        };
        visiting.remove(ty);
        ok
    }

    /// Whether comparing values of `ty` inline reads its operands more than once.
    pub(super) fn needs_stable_operand(&self, ty: &IrType) -> bool {
        !matches!(
            self.classify_eq(ty),
            Some(ClosedKind::Identity | ClosedKind::NullaryTagged | ClosedKind::List(_))
        )
    }

    /// True when comparing `ty` emits a single expression with no spilled locals.
    pub(super) fn is_simple_eq(&self, ty: &IrType) -> bool {
        matches!(
            self.classify_eq(ty),
            Some(ClosedKind::Identity | ClosedKind::NullaryTagged)
        )
    }

    /// Whether `ty` is small and non-recursive enough to inline at a comparison site.
    pub(super) fn is_inline_eq(
        &self,
        ty: &IrType,
        depth: usize,
        visiting: &mut HashSet<IrType>,
    ) -> bool {
        if depth > 2 || !visiting.insert(ty.clone()) {
            return false;
        }
        let ok = match self.classify_eq(ty) {
            Some(ClosedKind::Identity | ClosedKind::Float | ClosedKind::NullaryTagged) => true,
            Some(ClosedKind::Unboxed(t)) => self.is_inline_eq(&t, depth + 1, visiting),
            Some(ClosedKind::Option(t)) => self.is_simple_eq(&t),
            Some(ClosedKind::Result(e, a)) => self.is_simple_eq(&e) && self.is_simple_eq(&a),
            Some(ClosedKind::Record(fields)) => {
                fields.len() <= 4
                    && fields
                        .iter()
                        .all(|(_, t)| self.is_inline_eq(t, depth + 1, visiting))
            }
            Some(ClosedKind::Tuple(elems)) => {
                elems.len() <= 4
                    && elems
                        .iter()
                        .all(|t| self.is_inline_eq(t, depth + 1, visiting))
            }
            Some(ClosedKind::List(_) | ClosedKind::TaggedAdt(_)) | None => false,
        };
        visiting.remove(ty);
        ok
    }

    pub(super) fn classify_eq(&self, ty: &IrType) -> Option<ClosedKind> {
        let lang = self.options.lang;
        match ty {
            IrType::Record { fields, tail: None } => Some(ClosedKind::Record(fields.clone())),
            IrType::Tuple(elems) => Some(ClosedKind::Tuple(elems.clone())),
            IrType::Named { module, name, args } => {
                if [
                    Lang::Int,
                    Lang::Int8,
                    Lang::Int16,
                    Lang::Int64,
                    Lang::UInt8,
                    Lang::UInt16,
                    Lang::UInt32,
                    Lang::UInt64,
                    Lang::String,
                    Lang::Bool,
                    Lang::BigInt,
                    Lang::Unit,
                ]
                .iter()
                .any(|&role| lang.is(role, module, name))
                {
                    return Some(ClosedKind::Identity);
                }
                if lang.is(Lang::Float, module, name) || lang.is(Lang::Float32, module, name) {
                    return Some(ClosedKind::Float);
                }
                if lang.is(Lang::Option, module, name) && args.len() == 1 {
                    return Some(ClosedKind::Option(args[0].clone()));
                }
                if lang.is(Lang::Result, module, name) && args.len() == 2 {
                    return Some(ClosedKind::Result(args[0].clone(), args[1].clone()));
                }
                if lang.is(Lang::List, module, name) && args.len() == 1 {
                    return Some(ClosedKind::List(args[0].clone()));
                }
                self.classify_named_decl(module, name, args)
            }
            IrType::Var(_)
            | IrType::App { .. }
            | IrType::Fun { .. }
            | IrType::Record { tail: Some(_), .. }
            | IrType::Forall { .. }
            | IrType::Exists { .. } => None,
        }
    }

    fn classify_named_decl(
        &self,
        module: &str,
        name: &str,
        args: &[TypeRef],
    ) -> Option<ClosedKind> {
        let decl = self.lookup_type(module, name)?;
        if decl.params.len() != args.len() || !decl.foreign_forms.is_empty() {
            return None;
        }
        if decl.constructors.is_empty() {
            if let Some(alias) = &decl.alias {
                let resolved = subst_type(alias, &decl.params, args);
                return self.classify_eq(&resolved);
            }
            return None;
        }
        if decl.constructors.iter().any(|c| {
            !c.constraints.is_empty()
                || !c.existentials.is_empty()
                || c.result_args.is_some()
                || matches!(c.rep, Rep::Typeof(_))
        }) {
            return None;
        }
        if decl
            .constructors
            .iter()
            .all(|c| matches!(c.rep, Rep::Literal(_)))
        {
            return Some(ClosedKind::Identity);
        }
        if decl.constructors.len() == 1 && decl.constructors[0].rep == Rep::Unboxed {
            let field = decl.constructors[0].fields.first()?;
            return Some(ClosedKind::Unboxed(subst_type(field, &decl.params, args)));
        }
        if !decl.constructors.iter().all(|c| c.rep == Rep::Tagged) {
            return None;
        }
        if decl.constructors.iter().all(|c| c.fields.is_empty()) {
            return Some(ClosedKind::NullaryTagged);
        }
        let package = self.options.package(module);
        let variants = decl
            .constructors
            .iter()
            .map(|c| {
                let ctor = Constructor {
                    module: module.to_owned(),
                    ty: name.to_owned(),
                    name: c.name.clone(),
                    arity: c.fields.len(),
                    rep: c.rep.clone(),
                    dicts: 0,
                    fields: Vec::new(),
                    type_args: Vec::new(),
                };
                let fields = c
                    .fields
                    .iter()
                    .map(|f| subst_type(f, &decl.params, args))
                    .collect();
                (names::tag(&ctor, package), fields)
            })
            .collect();
        Some(ClosedKind::TaggedAdt(variants))
    }
}

/// Substitutes `params[i] -> args[i]` in a type declaration's field or alias type.
fn subst_type(ty: &TypeRef, params: &[String], args: &[TypeRef]) -> TypeRef {
    if params.is_empty() {
        return ty.clone();
    }
    let map: HashMap<&str, &TypeRef> = params.iter().map(String::as_str).zip(args.iter()).collect();
    subst_inner(ty, &map)
}

fn subst_inner(ty: &TypeRef, map: &HashMap<&str, &TypeRef>) -> TypeRef {
    match &**ty {
        IrType::Var(v) => map
            .get(v.as_str())
            .map_or_else(|| ty.clone(), |t| (*t).clone()),
        IrType::Named { module, name, args } => {
            if args.is_empty() {
                return ty.clone();
            }
            TypeRef::new(IrType::Named {
                module: module.clone(),
                name: name.clone(),
                args: args.iter().map(|a| subst_inner(a, map)).collect(),
            })
        }
        IrType::Tuple(elems) => TypeRef::new(IrType::Tuple(
            elems.iter().map(|e| subst_inner(e, map)).collect(),
        )),
        IrType::Record { fields, tail } => TypeRef::new(IrType::Record {
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), subst_inner(v, map)))
                .collect(),
            tail: tail.clone(),
        }),
        IrType::App { head, args } => TypeRef::new(IrType::App {
            head: subst_inner(head, map),
            args: args.iter().map(|a| subst_inner(a, map)).collect(),
        }),
        IrType::Fun {
            param,
            stage,
            result,
        } => TypeRef::new(IrType::Fun {
            param: subst_inner(param, map),
            stage: *stage,
            result: subst_inner(result, map),
        }),
        IrType::Forall { .. } | IrType::Exists { .. } => ty.clone(),
    }
}
