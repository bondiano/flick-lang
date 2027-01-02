//! Rewrites of numbers, for which the kernel has no terms.
//!
//! The optimizer and the backends compute with the functions of
//! `flick_backend_support`. Nothing here calls them: a certificate says what
//! each operator gave, and it is computed a second time from
//! `docs/backends/numeric-policy.md`, in integers that are wide enough.

use std::ops::{Add, Div, Mul, Sub};
use std::rc::Rc;

use flick_ir::{Arith, BinOp, Expr, ExprKind, Lit, Num, NumKind, Pat, Stmt};

use super::decide::{Asked, Basis, Evidence, Undecided, Verdict, Witness, spend};
use super::registry::Variant;
use super::{NUMBERS, Refusal, Region};
use crate::logic::contract::{
    AdmittedV2, Budgets, Closed, ContractFailure, ContractSpec, Difference, LangTypes, Value,
    Verdict as Decided, extract, prim_hint_of_ty, same_value,
};
use crate::logic::eval::Nf;
use crate::logic::{Data, Literal, Program, Refused, Term, Ty};

mod code;

/// An operator of literals is the literal that it gives.
pub const LITERALS: Variant = Variant {
    name: "RW-N01/literal",
    version: 1,
    profile: &NUMBERS,
};

/// The version of the rules that say what an operator gives. Every target keeps
/// the same ones.
pub const POLICY: u32 = 1;

/// An operator with its type, which says the width and that it wraps.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Operator {
    Binary(BinOp),
    Neg(Num),
}

/// What one operator gives.
#[derive(Debug, Clone, PartialEq)]
pub struct Fold {
    pub operator: Operator,
    pub operands: Vec<Lit>,
    pub result: Lit,
}

/// A certificate that a region of literals is a literal.
#[derive(Debug, Clone, PartialEq)]
pub struct Folds {
    /// The [`POLICY`] that it was computed with.
    pub policy: u32,
    /// Each operator of the region, in the order in which they run.
    pub steps: Vec<Fold>,
}

impl Folds {
    /// What `region` gives, with a step for each of its operators.
    ///
    /// # Errors
    ///
    /// When it is more than operators of numbers that this compiler can check.
    pub fn of(region: &Expr) -> Result<(Self, Lit), Undecided> {
        let mut steps = Vec::new();
        let result = run(region, &mut |fold| {
            steps.push(fold.clone());
            Ok(())
        })?;
        let policy = POLICY;
        Ok((Self { policy, steps }, result))
    }

    /// Whether each step says what its operator gives, and the last one is
    /// `candidate`.
    pub(super) fn check(&self, region: &Expr, candidate: &Expr) -> Result<(), Undecided> {
        let wrong = |why: String| Err(Undecided::Numbers(why));
        if self.policy != POLICY {
            return wrong(format!("it is of version {} of the policy", self.policy));
        }
        let mut steps = self.steps.iter();
        let result = run(region, &mut |fold| match steps.next() {
            Some(step) if step.is(fold) => Ok(()),
            step => wrong(format!("a step says {step:?}, and it is {fold:?}")),
        })?;
        if let Some(step) = steps.next() {
            return wrong(format!("the region has no operator for {step:?}"));
        }
        match &candidate.kind {
            ExprKind::Lit(literal) if is(literal, &result) => Ok(()),
            _ => wrong(format!("the region gives {result:?}, and not this")),
        }
    }
}

impl Fold {
    fn is(&self, other: &Self) -> bool {
        let operands = self.operands.iter().zip(&other.operands);
        self.operator == other.operator
            && self.operands.len() == other.operands.len()
            && operands.into_iter().all(|(a, b)| is(a, b))
            && is(&self.result, &other.result)
    }
}

/// Whether two literals are one value.
fn is(a: &Lit, b: &Lit) -> bool {
    Literal::of(a) == Literal::of(b)
}

/// The value of `e`. Each operator goes to `step` after its operands.
fn run(e: &Expr, step: &mut dyn FnMut(&Fold) -> Result<(), Undecided>) -> Result<Lit, Undecided> {
    let (operator, operands) = match &e.kind {
        ExprKind::Lit(literal) => return Ok(literal.clone()),
        ExprKind::Neg(num, inner) => (Operator::Neg(*num), vec![run(inner, step)?]),
        // these two may leave their second operand out
        ExprKind::Binary(op, a, b) if !matches!(op, BinOp::And | BinOp::Or) => {
            (Operator::Binary(*op), vec![run(a, step)?, run(b, step)?])
        }
        _ => {
            let why = "the region is more than operators of literals";
            return Err(Undecided::Unsupported(why.into()));
        }
    };
    let result = compute(operator, &operands).ok_or_else(|| {
        let why = format!("no rule says what {operator:?} gives for {operands:?}");
        Undecided::Unsupported(why)
    })?;
    let fold = Fold {
        operator,
        operands,
        result: result.clone(),
    };
    step(&fold).map(|()| result)
}

/// What `operator` gives, or `None` for one that is not in the list.
fn compute(operator: Operator, operands: &[Lit]) -> Option<Lit> {
    match (operator, operands) {
        (Operator::Neg(Num::Float), [Lit::Float(x)]) => Some(Lit::Float(-x)),
        (Operator::Neg(Num::Float32), [Lit::Float32(x)]) => Some(Lit::Float32(-x)),
        (Operator::Neg(num), [x]) => integer(-held(x, num)?, num),
        (Operator::Binary(BinOp::Arith(op, num)), [a, b]) => match (num, a, b) {
            (Num::Float, Lit::Float(a), Lit::Float(b)) => ieee(op, *a, *b).map(Lit::Float),
            (Num::Float32, Lit::Float32(a), Lit::Float32(b)) => ieee(op, *a, *b).map(Lit::Float32),
            _ => integer(whole(op, held(a, num)?, held(b, num)?)?, num),
        },
        (Operator::Binary(op), [Lit::Float(a), Lit::Float(b)]) => compare(op, a, b),
        (Operator::Binary(op), [Lit::Float32(a), Lit::Float32(b)]) => compare(op, a, b),
        (Operator::Binary(op), [a, b]) => {
            let num = Num::ALL.into_iter().find(|num| held(a, *num).is_some())?;
            let (a, b) = (held(a, num)?, held(b, num)?);
            match op {
                BinOp::Same => Some(Lit::Bool(a == b)),
                BinOp::NotSame => Some(Lit::Bool(a != b)),
                _ => compare(op, &a, &b),
            }
        }
        _ => None,
    }
}

/// An operator of two integers, before the result wraps.
fn whole(op: Arith, a: i128, b: i128) -> Option<i128> {
    Some(match op {
        Arith::Add => a + b,
        Arith::Sub => a - b,
        // of a product only the low bits are read, and those are right
        Arith::Mul => a.wrapping_mul(b),
        // zero for a divisor of zero
        Arith::Div => a.checked_div(b).unwrap_or(0),
        Arith::Rem => a.checked_rem(b).unwrap_or(0),
        Arith::Pow => return None,
    })
}

fn ieee<T>(op: Arith, a: T, b: T) -> Option<T>
where
    T: Add<Output = T> + Sub<Output = T> + Mul<Output = T> + Div<Output = T>,
{
    match op {
        Arith::Add => Some(a + b),
        Arith::Sub => Some(a - b),
        Arith::Mul => Some(a * b),
        Arith::Div => Some(a / b),
        Arith::Rem | Arith::Pow => None,
    }
}

/// `==` has `NaN` equal to itself, and `0.0` to `-0.0`. An order has no place
/// for `NaN`.
fn compare<T: PartialOrd>(op: BinOp, a: &T, b: &T) -> Option<Lit> {
    let nan = |x: &T| x.partial_cmp(x).is_none();
    let same = a == b || (nan(a) && nan(b));
    Some(Lit::Bool(match op {
        BinOp::Eq => same,
        BinOp::NotEq => !same,
        BinOp::Lt => a < b,
        BinOp::Le => a <= b,
        BinOp::Gt => a > b,
        BinOp::Ge => a >= b,
        _ => return None,
    }))
}

/// The integer that `literal` is, if it is one of the type `num`.
fn held(literal: &Lit, num: Num) -> Option<i128> {
    match (literal, num) {
        (Lit::Int(n), Num::Int) => Some((*n).into()),
        (Lit::Int8(n), Num::Int8) => Some((*n).into()),
        (Lit::Int16(n), Num::Int16) => Some((*n).into()),
        (Lit::Int64(n), Num::Int64) => Some((*n).into()),
        (Lit::UInt8(n), Num::UInt8) => Some((*n).into()),
        (Lit::UInt16(n), Num::UInt16) => Some((*n).into()),
        (Lit::UInt32(n), Num::UInt32) => Some((*n).into()),
        (Lit::UInt64(n), Num::UInt64) => Some((*n).into()),
        _ => None,
    }
}

/// `n` in the type `num`, which keeps its low bits.
fn integer(n: i128, num: Num) -> Option<Lit> {
    let NumKind::Integer { bits, signed } = num.kind() else {
        return None;
    };
    let size = 1_i128 << bits;
    let low = n.rem_euclid(size);
    let n = if signed && low >= size / 2 {
        low - size
    } else {
        low
    };
    match num {
        Num::Int => n.try_into().ok().map(Lit::Int),
        Num::Int8 => n.try_into().ok().map(Lit::Int8),
        Num::Int16 => n.try_into().ok().map(Lit::Int16),
        Num::Int64 => n.try_into().ok().map(Lit::Int64),
        Num::UInt8 => n.try_into().ok().map(Lit::UInt8),
        Num::UInt16 => n.try_into().ok().map(Lit::UInt16),
        Num::UInt32 => n.try_into().ok().map(Lit::UInt32),
        Num::UInt64 => n.try_into().ok().map(Lit::UInt64),
        Num::Float | Num::Float32 | Num::BigInt => None,
    }
}

impl Region<'_> {
    /// Whether `candidate` stands for a region that computes with numbers. `work`
    /// is as in [`Admission::decide`](super::Admission::decide).
    ///
    /// # Errors
    ///
    /// When `evidence` does not show it.
    pub fn compute(
        &self,
        candidate: &Expr,
        evidence: Evidence<'_>,
        asked: &Asked<'_>,
        names: (&dyn Program, &LangTypes),
        work: &mut u64,
    ) -> Result<Verdict, Undecided> {
        match evidence {
            Evidence::Folds(folds) => {
                let Variant { name, version, .. } = LITERALS;
                if asked.permit(name, version).is_none() {
                    let why = format!("`{name}` is not allowed here");
                    return Err(Undecided::Unsupported(why));
                }
                spend(work, folds.steps.len() as u64)?;
                folds.check(self.body, candidate)?;
                Ok(Verdict::Equal(Basis::Folds(folds.steps.len())))
            }
            Evidence::Linear => {
                // the prover does not say how much of it was done
                spend(work, Budgets::default().max_steps)?;
                self.linear(candidate, names)
            }
            Evidence::Proof(_)
            | Evidence::EveryCase
            | Evidence::Samples(_)
            | Evidence::Steps(_) => {
                let why = "the evidence is not about numbers";
                Err(Undecided::Unsupported(why.into()))
            }
        }
    }

    /// Asks the prover of contracts, whose integers have no end, and which shows
    /// that each step of both sides stays in the range of `Int`. Where one does
    /// not, the program wraps and nothing is known.
    fn linear(
        &self,
        candidate: &Expr,
        (program, lang): (&dyn Program, &LangTypes),
    ) -> Result<Verdict, Undecided> {
        let params: Vec<_> = (self.locals.iter())
            .filter(|(_, ty)| matches!(ty, Ty::Int | Ty::Bool))
            .cloned()
            .collect();
        let hints: Vec<_> = (params.iter())
            .map(|(name, ty)| (name.clone(), prim_hint_of_ty(ty, lang)))
            .collect();
        let spec = ContractSpec {
            module: String::new(),
            name: String::new(),
            decl_span: self.body.span,
            contract_span: self.body.span,
            params,
            result_ty: self.ty.clone(),
            requires: Vec::new(),
            ensures: Vec::new(),
        };
        let side = |e: &Expr| {
            let mut locals = self.locals.clone();
            if linear(e, &mut locals, lang)? != self.ty {
                return Err(outside(e, "it has another type"));
            }
            let term = extract(e, &hints, program, lang).map_err(|failure| match failure {
                ContractFailure::Refused(why) => Undecided::Refused(Refusal::Outside(why)),
                _ => Undecided::Exhausted,
            })?;
            let none = AdmittedV2::default();
            Closed::new(&spec, &term, &none, &Data::new(), "", lang)
                .map_err(|_| outside(e, "it is no term of a contract"))
        };
        let (region, candidate) = (side(self.body)?, side(candidate)?);
        let found = same_value(&region, &candidate, &[], lang, Budgets::default());
        let open = |why: &str| Err(Undecided::Numbers(why.into()));
        match found {
            Decided::Proved => Ok(Verdict::Equal(Basis::Linear)),
            Decided::Refuted(found) => match witness(&spec, &found) {
                Some(witness) => Ok(Verdict::Different(witness)),
                None => open("a step of the candidate leaves the range of `Int`"),
            },
            Decided::Unproved => open("nothing shows one value and that each step is in range"),
            Decided::Refused(why) => Err(Undecided::Refused(Refusal::Outside(why))),
            Decided::Exhausted => Err(Undecided::Exhausted),
            Decided::Invalid(why) => Err(Undecided::Numbers(why)),
        }
    }
}

/// The values of `found` as the kernel writes them, if both sides have one.
fn witness(spec: &ContractSpec, found: &Difference) -> Option<Witness> {
    let literal = |value: &Value| match value {
        Value::Int(n) => integer(*n, Num::Int).map(Literal),
        Value::Bool(b) => Some(Literal(Lit::Bool(*b))),
        _ => None,
    };
    let locals = (spec.params.iter().zip(&found.input))
        .map(|((name, _), value)| Some((name.clone(), Term::Lit(literal(value)?))));
    Some(Witness {
        locals: locals.collect::<Option<_>>()?,
        region: Nf::Lit(literal(&found.baseline)?),
        candidate: Nf::Lit(literal(found.candidate.as_ref()?)?),
    })
}

fn outside(e: &Expr, why: &str) -> Undecided {
    Undecided::Refused(Refusal::Outside(Refused {
        span: e.span,
        why: why.into(),
    }))
}

/// The type of `e`, which may only add, subtract, compare and choose between
/// values of `Int` and `Bool`. Nobody has checked the types of a candidate.
fn linear(e: &Expr, locals: &mut Vec<(Rc<str>, Ty)>, lang: &LangTypes) -> Result<Ty, Undecided> {
    let mut of = |e: &Expr, expected: &[Ty]| {
        let ty = linear(e, locals, lang)?;
        let fits = expected.contains(&ty);
        (fits.then_some(ty)).ok_or_else(|| outside(e, "it has another type"))
    };
    let ty = match &e.kind {
        ExprKind::Lit(Lit::Int(_)) => Ty::Int,
        ExprKind::Lit(Lit::Bool(_)) => Ty::Bool,
        ExprKind::Local(name) => {
            let found = locals.iter().rfind(|(local, _)| **local == **name);
            match found {
                Some((_, ty @ (Ty::Int | Ty::Bool))) => ty.clone(),
                Some(_) => return Err(outside(e, "a local that is no `Int` and no `Bool`")),
                None => {
                    let local = name.clone();
                    return Err(Undecided::Refused(Refusal::Unbound { local }));
                }
            }
        }
        ExprKind::Neg(Num::Int, x) => of(x, &[Ty::Int])?,
        ExprKind::Not(x) => of(x, &[Ty::Bool])?,
        ExprKind::Binary(BinOp::Arith(Arith::Add | Arith::Sub, Num::Int), a, b) => {
            of(a, &[Ty::Int])?;
            of(b, &[Ty::Int])?
        }
        ExprKind::Binary(BinOp::And | BinOp::Or, a, b) => {
            of(a, &[Ty::Bool])?;
            of(b, &[Ty::Bool])?
        }
        ExprKind::Binary(op, a, b) => {
            let of_int = matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge);
            if !of_int && !matches!(op, BinOp::Same | BinOp::NotSame) {
                return Err(outside(e, "this operator is not linear"));
            }
            let ty = of(
                a,
                if of_int {
                    &[Ty::Int]
                } else {
                    &[Ty::Int, Ty::Bool]
                },
            )?;
            of(b, &[ty])?;
            Ty::Bool
        }
        ExprKind::If(condition, yes, no) => {
            of(condition, &[Ty::Bool])?;
            let ty = of(yes, &[Ty::Int, Ty::Bool])?;
            of(no, &[ty])?
        }
        ExprKind::Block(stmts, result) => {
            let depth = locals.len();
            for stmt in stmts {
                let Stmt::Let {
                    pat: Pat::Bind(name),
                    value,
                    ..
                } = stmt
                else {
                    return Err(outside(e, "only `let name = value` is linear"));
                };
                let ty = linear(value, locals, lang)?;
                locals.push((name.as_str().into(), ty));
            }
            let ty = linear(result, locals, lang);
            locals.truncate(depth);
            ty?
        }
        _ => return Err(outside(e, "this form is not linear")),
    };
    // a backend reads the type that is written there
    let written = (e.ty.as_ref())
        .is_none_or(|written| lang.classify_ty(written) == prim_hint_of_ty(&ty, lang));
    written
        .then_some(ty)
        .ok_or_else(|| outside(e, "its type is not the one in the IR"))
}
