//! What one new part of a function is held to.
//!
//! A lowered program may leave a type out, and [`validate`](super::validate)
//! compares only those that are there. Whoever puts a part into a program because
//! of what its terms say has nobody to answer for its types, and a backend chooses
//! instructions by them. So a new part is made of the forms that are listed here,
//! and each of them has the types that it needs.

use std::{mem, ptr};

use super::Validator;
use super::agree::unfold_opaque_alias;
use crate::{
    BinOp, Constructor, ConstructorDecl, Expr, ExprKind, Handler, IrType, Lang, Lift, Num, Pat,
    Rep, Stmt, TypeInterner, TypeRef,
};

/// How many aliases one type is read through.
const ALIASES: usize = 128;

/// The part that is looked at, while its function is gone through.
pub(super) struct Part<'p> {
    expr: &'p Expr,
    inside: bool,
    /// The `gadt_depth` around it.
    around: usize,
    /// What is wrong with it, once it was gone through.
    pub(super) problems: Vec<String>,
}

impl<'p> Part<'p> {
    pub(super) fn new(expr: &'p Expr) -> Self {
        Self {
            expr,
            inside: false,
            around: 0,
            problems: Vec::new(),
        }
    }
}

type Fields = Vec<(String, TypeRef)>;

impl Validator<'_> {
    pub(super) fn in_part(&self) -> bool {
        self.part.as_ref().is_some_and(|part| part.inside)
    }

    /// Whether the part starts with `e`. What was found before is not about it.
    pub(super) fn enters_part(&mut self, e: &Expr) -> bool {
        let Some(part) = (self.part.as_mut()).filter(|part| ptr::eq(part.expr, e)) else {
            return false;
        };
        part.inside = true;
        // in the branch of an indexed constructor a type variable agrees with
        // every type, and nothing says which one it is
        part.around = mem::take(&mut self.gadt_depth);
        self.problems.clear();
        true
    }

    pub(super) fn leaves_part(&mut self) {
        if let Some(part) = &mut self.part {
            part.inside = false;
            self.gadt_depth = part.around;
            part.problems.append(&mut self.problems);
        }
    }

    /// Whether a pattern of `c` for a value of `ty` says no more of the types inside
    /// than that there are some. An indexed constructor says what the variables
    /// around it are, and that is not followed.
    fn opens(&self, c: &Constructor, ty: &IrType) -> bool {
        let Some((_, decl)) = self.types.constructor(c) else {
            return false;
        };
        let results = decl.result_args.as_deref().unwrap_or_default();
        let indexed = |(at, arg): (usize, &TypeRef)| {
            !matches!(**arg, IrType::Var(_)) || results[..at].contains(arg)
        };
        // the name of a hidden type is new, or it would be a known one
        let new = |arg: &IrType| {
            let IrType::Var(name) = arg else { return false };
            let mut locals = self
                .local_types
                .iter()
                .filter_map(|local| local.ty.as_ref());
            let uses = c.type_args.iter().filter(|other| mentions(other, name));
            uses.count() == 1 && !mentions(ty, name) && !locals.any(|ty| mentions(ty, name))
        };
        let mut args = decl.type_params.iter().zip(&c.type_args);
        !results.iter().enumerate().any(indexed)
            && args.all(|(name, arg)| !decl.existentials.contains(name) || new(arg))
    }

    /// What is asked of a use of `c`, whose declaration is `decl`.
    pub(super) fn check_new_constructor(&mut self, c: &Constructor, decl: &ConstructorDecl) {
        if c.type_args.len() != decl.type_params.len() || c.fields.len() != decl.fields.len() {
            let why = format!("`{}.{}` does not say its types", c.module, c.name);
            self.problems.push(why);
        }
    }

    /// The type that a handler takes an error as.
    pub(super) fn error_type(&self) -> TypeRef {
        let (module, name) = self.types.lang_con(Lang::Errors);
        TypeInterner::new().named(module, name, Vec::new())
    }

    /// `pat`, which takes values of `ty`, when it is in the part.
    pub(super) fn check_new_pattern(&mut self, pat: &Pat, ty: Option<&TypeRef>) {
        if !self.in_part() {
            return;
        }
        let ty = ty.map(|ty| self.bare(ty));
        let whole = match (pat, ty.as_deref()) {
            (Pat::Wild, _) => true,
            (_, None) => false,
            (Pat::Con(c, _), Some(ty)) => self.opens(c, ty),
            (Pat::List(..), Some(ty)) => self.types.is_lang_named(ty, Lang::List).is_some(),
            (Pat::Record(parts), Some(ty)) => {
                (parts.iter()).all(|(label, _)| ty.record_field_type(label).is_some())
            }
            _ => true,
        };
        if !whole {
            self.problems
                .push("a pattern is not of the type that it takes".into());
        }
    }

    /// `e` of the part, after its own parts and while their names are bound.
    pub(super) fn check_new(&mut self, e: &Expr) {
        if let Err(why) = self.new_part(e) {
            self.problems.push(why);
        }
    }

    fn new_part(&mut self, e: &Expr) -> Result<(), String> {
        let refused = |what: &str| Err(format!("a new part has no {what}"));
        let ty = self.type_of(e)?;
        match &e.kind {
            // what these are is compared with their types where they are validated.
            // Nothing of the program says the types of a method and an operation:
            // whoever asks for the check compares them with the uses there were
            ExprKind::Lit(_)
            | ExprKind::Local(_)
            | ExprKind::Con(_)
            | ExprKind::If(..)
            | ExprKind::Match(..)
            | ExprKind::Tuple(_)
            | ExprKind::RecordOverlay(..)
            | ExprKind::Not(_)
            | ExprKind::Neg(..)
            | ExprKind::Method { .. }
            | ExprKind::Perform { .. } => Ok(()),
            ExprKind::Global { module, name, .. } => match self.types.global(module, name) {
                Some((_, Some(_))) => Ok(()),
                _ => Err(format!("nothing says the type of `{module}.{name}`")),
            },
            ExprKind::Lambda { params, .. } => {
                ensure(params.iter().all(|p| p.ty.is_some()), || {
                    "a parameter has no type".into()
                })
            }
            ExprKind::App {
                func, arg, stage, ..
            } => {
                let whole = IrType::Fun {
                    param: self.type_of(arg)?,
                    stage: *stage,
                    result: ty,
                };
                let func = self.type_of(func)?;
                self.expect_agree(&whole, &func, "called function");
                Ok(())
            }
            ExprKind::Block(stmts, _) => stmts.iter().try_for_each(|stmt| match stmt {
                Stmt::Let { .. } | Stmt::Expr(_) => Ok(()),
                Stmt::Fun {
                    type_params, dicts, ..
                } if type_params.is_empty() && dicts.is_empty() => Ok(()),
                Stmt::Fun { .. } => refused("local function of any type"),
                Stmt::Var { .. } | Stmt::Assign(..) => refused("variable"),
            }),
            ExprKind::List(_) => match self.types.is_lang_named(&self.bare(&ty), Lang::List) {
                Some([_]) => Ok(()),
                _ => Err(format!("a list has the type `{ty}`")),
            },
            ExprKind::Record(fields) => {
                let (known, open) = self.fields(&ty)?;
                if open || known.len() != fields.len() {
                    return Err(format!("a record has other fields than `{ty}`"));
                }
                self.values(fields, &known)
            }
            ExprKind::Update(base, fields) => {
                let base = self.type_of(base)?;
                self.expect_agree(&base, &ty, "updated record");
                let (known, _) = self.fields(&base)?;
                self.values(fields, &known)
            }
            ExprKind::Field(base, field) => {
                let base = self.type_of(base)?;
                let (known, _) = self.fields(&base)?;
                let (_, own) = (known.iter().find(|(label, _)| *label == field.label))
                    .ok_or_else(|| format!("`{base}` has no field `{}`", field.label))?;
                self.expect_agree(own, &ty, &format!("field `{}`", field.label));
                Ok(())
            }
            ExprKind::Binary(op, left, right) => {
                let (left, right) = (self.type_of(left)?, self.type_of(right)?);
                self.operator(*op, [&left, &right], &ty)
            }
            ExprKind::Ignore(_) => self.role(&ty, Lang::Unit, "an ignored value"),
            ExprKind::Lift(inner, lift) => {
                let inner = self.type_of(inner)?;
                ensure(self.lifts(lift, &inner, &ty), || {
                    format!("`{inner}` does not become `{ty}` in this way")
                })
            }
            ExprKind::Handle(handler) => self.new_handler(handler, &ty),
            ExprKind::Var(_) => refused("variable"),
            ExprKind::Dicts(..)
            | ExprKind::Abstract(..)
            | ExprKind::Dictionary(_)
            | ExprKind::ServiceTag(_)
            | ExprKind::Label(_) => refused("dictionary, service or label"),
            ExprKind::Generate { .. } | ExprKind::Each { .. } | ExprKind::Yield(_) => {
                refused("sequence")
            }
            ExprKind::Loop { .. } | ExprKind::ControlLoop { .. } | ExprKind::LoopExit { .. } => {
                refused("loop")
            }
            ExprKind::Storage(_) => refused("memory that it writes to"),
            ExprKind::Unwrap(_) => refused("way out of its function"),
            ExprKind::Await(_)
            | ExprKind::Task(_)
            | ExprKind::Within(..)
            | ExprKind::ReadOwnerEvidence
            | ExprKind::WithOwnerEvidence(..) => refused("task and no owner"),
        }
    }

    fn type_of(&self, e: &Expr) -> Result<TypeRef, String> {
        (self.effective_expr_type(e)).ok_or_else(|| "an expression has no type".into())
    }

    /// `ty` without the names that stand for it.
    fn bare(&self, ty: &TypeRef) -> TypeRef {
        let mut ty = ty.clone();
        for _ in 0..ALIASES {
            match unfold_opaque_alias(self.types, &ty) {
                Some(unfolded) => ty = unfolded,
                None => break,
            }
        }
        ty
    }

    fn role(&self, ty: &TypeRef, role: Lang, what: &str) -> Result<(), String> {
        ensure(self.types.is_lang_con(&self.bare(ty), role), || {
            format!("{what} has the type `{ty}`, and not {role:?}")
        })
    }

    /// The fields that a value of `ty` has, and whether it may have others.
    fn fields(&self, ty: &TypeRef) -> Result<(Fields, bool), String> {
        match &*self.bare(ty) {
            IrType::Record { fields, tail } => Ok((fields.clone(), tail.is_some())),
            _ => Err(format!("`{ty}` is no record")),
        }
    }

    /// Whether `fields` are of `known`, each once.
    fn values(&mut self, fields: &[(String, Expr)], known: &Fields) -> Result<(), String> {
        for (at, (label, value)) in fields.iter().enumerate() {
            let twice = fields[..at].iter().any(|(other, _)| other == label);
            let own = known.iter().find(|(other, _)| other == label);
            let Some((_, own)) = own.filter(|_| !twice) else {
                return Err(format!("a record has no such field, or twice: `{label}`"));
            };
            let value = self.type_of(value)?;
            self.expect_agree(own, &value, &format!("field `{label}`"));
        }
        Ok(())
    }

    fn operator(&mut self, op: BinOp, sides: [&TypeRef; 2], ty: &TypeRef) -> Result<(), String> {
        let what = format!("a side of `{}`", op.symbol());
        let both = |role| {
            sides
                .iter()
                .try_for_each(|side| self.role(side, role, &what))
        };
        match op {
            BinOp::Or | BinOp::And => both(Lang::Bool)?,
            BinOp::Concat => both(Lang::String)?,
            BinOp::Arith(_, num) => both(num.lang())?,
            _ => {
                let [left, right] = sides;
                self.expect_agree(left, right, &what);
            }
        }
        let side = self.bare(sides[0]);
        let known = match op {
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => self.is_scalar(&side, true),
            BinOp::Same | BinOp::NotSame => self.is_scalar(&side, false) || self.is_enum(&side),
            _ => true,
        };
        ensure(known, || format!("{what} has the type `{}`", sides[0]))?;
        match op {
            BinOp::Concat => self.role(ty, Lang::String, "a text"),
            BinOp::Arith(_, num) => self.role(ty, num.lang(), "a number"),
            BinOp::ListConcat => {
                self.expect_agree(sides[0], ty, &what);
                match self.types.is_lang_named(&self.bare(ty), Lang::List) {
                    Some(_) => Ok(()),
                    None => Err(format!("a list has the type `{ty}`")),
                }
            }
            _ => self.role(ty, Lang::Bool, "a comparison"),
        }
    }

    /// Whether the values of `ty` are in an order, or else whether those that are
    /// equal are the same.
    fn is_scalar(&self, ty: &IrType, order: bool) -> bool {
        let float = |num: &Num| matches!(num, Num::Float | Num::Float32);
        let mut numbers = Num::ALL.iter().filter(|num| order || !float(num));
        numbers.any(|num| self.types.is_lang_con(ty, num.lang()))
            || self.types.is_lang_con(ty, Lang::String)
            || (!order && self.types.is_lang_con(ty, Lang::Bool))
    }

    /// Whether a value of `ty` is a literal at run time.
    fn is_enum(&self, ty: &IrType) -> bool {
        let IrType::Named { module, name, .. } = ty else {
            return false;
        };
        let literal = |c: &ConstructorDecl| matches!(c.rep, Rep::Literal(_));
        (self.types.type_decl(module, name)).is_some_and(|decl| {
            !decl.constructors.is_empty() && decl.constructors.iter().all(literal)
        })
    }

    fn lifts(&self, lift: &Lift, from: &TypeRef, to: &TypeRef) -> bool {
        let same = |from: &TypeRef, to: &TypeRef, inner: &Option<Box<Lift>>| match inner {
            Some(lift) => self.lifts(lift, from, to),
            None => super::agree::types_agree(self.types, from, to, false),
        };
        match (lift, &*self.bare(from), &*self.bare(to)) {
            (
                Lift::Stage {
                    param,
                    from,
                    to,
                    result,
                },
                IrType::Fun {
                    param: taken,
                    stage,
                    result: given,
                },
                IrType::Fun {
                    param: new,
                    stage: other,
                    result: answer,
                },
            ) => {
                (from, to) == (stage, other)
                    && from <= to
                    && same(new, taken, param)
                    && same(given, answer, result)
            }
            (
                Lift::Eff(inner),
                IrType::Named { module, name, args },
                IrType::Named {
                    module: other,
                    name: n,
                    args: others,
                },
            ) => match (&args[..], &others[..]) {
                ([a], [b]) => (module, name) == (other, n) && self.lifts(inner, a, b),
                _ => false,
            },
            _ => false,
        }
    }

    /// Only one that catches errors: nothing of the program says what an operation
    /// takes, so its arms cannot be compared with it.
    fn new_handler(&mut self, handler: &Handler, ty: &TypeRef) -> Result<(), String> {
        if !handler.effects.is_empty() {
            return Err("a new part has no handler of operations".into());
        }
        let body = self.type_of(&handler.body)?;
        match &handler.ret {
            Some(ret) => {
                let (mut interner, ret) = (TypeInterner::new(), self.type_of(ret)?);
                let stage = match &*ret {
                    IrType::Fun { stage, .. } => *stage,
                    _ => return Err("what becomes of a value is no function".into()),
                };
                let whole = interner.fun(body, stage, ty.clone());
                self.expect_agree(&ret, &whole, "function of the value");
            }
            None => self.expect_agree(ty, &body, "handled value"),
        }
        Ok(())
    }
}

fn ensure(holds: bool, why: impl FnOnce() -> String) -> Result<(), String> {
    if holds { Ok(()) } else { Err(why()) }
}

/// Whether a value of `actual` may stand where one of `expected` does, where one
/// of the two is of any type. Elsewhere a function of `Int` agrees with one of any
/// type, as the checker looked at it before it was lowered.
pub(super) fn fits_any(expected: &IrType, actual: &IrType) -> bool {
    let instance = matches!(actual, IrType::Forall { .. }) && !of_any(expected);
    expected == actual || instance || !(of_any(expected) || of_any(actual))
}

/// Whether a value of any type is in `ty`.
fn of_any(ty: &IrType) -> bool {
    let mut found = matches!(ty, IrType::Forall { .. });
    ty.each_child(&mut |part| found = found || of_any(part));
    found
}

fn mentions(ty: &IrType, var: &str) -> bool {
    let mut found = match ty {
        IrType::Var(name) => name == var,
        IrType::Record { tail, .. } => tail.as_deref() == Some(var),
        _ => false,
    };
    ty.each_child(&mut |part| found = found || mentions(part, var));
    found
}
