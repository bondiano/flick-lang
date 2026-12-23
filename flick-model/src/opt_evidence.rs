//! Replays what the release optimizer did to the guarded reads of a function.
//!
//! The optimizer turns `if i >= 0 && i < List.length xs then A else B`, where
//! `A` reads `List.get_proven i xs`, into `match List.get i xs with | Some x ->
//! A' | _ -> B`. [`verify`] takes the function before and after and trusts
//! nothing the pass concluded. It finds each change itself, reads the guard and
//! what the names in it hold, and proves, with a certificate `logic::omega`
//! checks apart from its search, that the guard holds exactly where `i` is an
//! index of `xs`: one direction makes the read safe, the other makes `B` run
//! for the same indices. Then it does the substitution again and compares the
//! results. A guard with arithmetic is refused, since an `Int` may wrap where
//! the integers of the proof do not. What it trusts is that the function before
//! is well scoped and that `List.length` and `List.get` agree on what an index
//! of a list is.

use flick_core::ir::{Arm, BinOp, Expr, ExprKind, LangItem, Lit, Pat, Stmt};
use flick_core::logic::omega::{Linear, Outcome, check, decide};
use flick_core::types::lang::Lang;
use serde::{Deserialize, Serialize};
use std::collections::HashSet;
use std::slice;

/// A function before and after, as the optimizer's telemetry reports it.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Rewrite {
    pub module: String,
    pub before: Expr,
    pub after: Expr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    /// The function is the same.
    Unchanged,
    /// Every change is a guarded read that became one checked read.
    Verified,
    /// A change of a guarded read that the evidence does not support.
    Rejected(String),
    /// A change this check has no rule for.
    Unsupported(String),
}

/// Derivations one proof may take; a guard has two comparisons.
const BUDGET: u32 = 1_000;

/// Whether `rewrite` keeps what the function computes. `items` are the lang
/// items of the compiler and `definition` is the body of `List.get_proven`.
pub fn verify(rewrite: &Rewrite, items: &[LangItem], definition: &Expr) -> Verdict {
    let (before, after) = (&rewrite.before, &rewrite.after);
    if before == after {
        return Verdict::Unchanged;
    }
    let names = Names::of(before, items);
    if let Some(name) = names.bound_twice() {
        return Verdict::Unsupported(format!("`{name}` is bound twice"));
    }
    match changes(before, after, &names) {
        Err(verdict) => verdict,
        Ok(()) if names.reads_checked(definition) => Verdict::Verified,
        Ok(()) => rejected("`List.get_proven` is not the element `List.get` gives"),
    }
}

fn rejected(why: &str) -> Verdict {
    Verdict::Rejected(why.to_owned())
}

/// Checks each place where the two differ.
fn changes(before: &Expr, after: &Expr, names: &Names<'_>) -> Result<(), Verdict> {
    if before == after {
        return Ok(());
    }
    if let (ExprKind::If(guard, yes, no), ExprKind::Match(read, arms)) = (&before.kind, &after.kind)
    {
        if before.ty != after.ty {
            return Err(rejected("the type of the result changed"));
        }
        return guarded_read([guard, yes, no], read, arms, names);
    }
    let (old, new) = (children(before), children(after));
    if old.len() != new.len() || shell(before) != shell(after) {
        let what = "a change that is not of an `if` into a `match`";
        return Err(Verdict::Unsupported(what.to_owned()));
    }
    (old.iter().zip(new)).try_for_each(|(old, new)| changes(old, new, names))
}

fn children(e: &Expr) -> Vec<&Expr> {
    let mut children = Vec::new();
    e.each_child(&mut |child| children.push(child));
    children
}

/// `e` without what its children hold.
fn shell(e: &Expr) -> Expr {
    let mut e = e.clone();
    e.each_child_mut(&mut |child| *child = Expr::new(ExprKind::Lit(Lit::Unit), child.span));
    e
}

fn guarded_read(
    [guard, yes, no]: [&Expr; 3],
    read: &Expr,
    arms: &[Arm],
    names: &Names<'_>,
) -> Result<(), Verdict> {
    let (index, list) = (names.call(read, Lang::ListGet))
        .ok_or_else(|| rejected("the `match` is not on `List.get` of two locals"))?;
    let [found, absent] = arms else {
        return Err(rejected("the `match` has not two arms"));
    };
    let element =
        (names.element(found)).ok_or_else(|| rejected("the first arm is not `Some` of a name"))?;
    if absent.guard.is_some() || !matches!(absent.pat, Pat::Wild) {
        return Err(rejected("the second arm does not take every other result"));
    }
    equivalent(guard, (index, list), names).map_err(|why| rejected(&why))?;
    if names.used.contains(&element) || names.bound.contains(&element) {
        return Err(rejected("the element has a name of the function before"));
    }
    let mut expected = yes.clone();
    let mut reads = 0usize;
    expected.walk_postorder_mut(&mut |e| {
        if names.call(e, Lang::ListGetProven) == Some((index, list)) {
            reads += 1;
            e.kind = ExprKind::Local(element.to_owned());
        }
    });
    if reads == 0 {
        return Err(rejected("the branch has no read of that index"));
    }
    let in_arm = |why: &'static str| {
        move |verdict| match verdict {
            Verdict::Unsupported(_) => rejected(why),
            other => other,
        }
    };
    changes(&expected, &found.body, names).map_err(in_arm(
        "the first arm is not the branch with its reads replaced",
    ))?;
    changes(no, &absent.body, names).map_err(in_arm("the second arm is not the other branch"))
}

/// Whether `guard` holds exactly where `index` is an index of `list`.
fn equivalent(guard: &Expr, read: (&str, &str), names: &Names<'_>) -> Result<(), String> {
    let mut facts = Vec::new();
    let mut pending = vec![guard];
    while let Some(e) = pending.pop() {
        match &e.kind {
            ExprKind::Binary(BinOp::And, a, b) => pending.extend([&**a, &**b]),
            ExprKind::Binary(op @ (BinOp::Ge | BinOp::Gt | BinOp::Le | BinOp::Lt), a, b) => {
                let (a, b) = (names.term(a, read)?, names.term(b, read)?);
                let (high, low) = match op {
                    BinOp::Ge | BinOp::Gt => (a, b),
                    _ => (b, a),
                };
                let gap = i128::from(matches!(op, BinOp::Gt | BinOp::Lt));
                facts.push(at_least(&high, &low, gap).ok_or("overflow")?);
            }
            _ => return Err("the guard is not a conjunction of comparisons".to_owned()),
        }
    }
    let (index, length) = (INDEX.build(), LENGTH.build());
    let zero = Linear::constant(0);
    let bounds = [at_least(&index, &zero, 0), at_least(&length, &index, 1)];
    let bounds: Vec<Linear> = (bounds.into_iter().collect::<Option<_>>()).ok_or("overflow")?;
    let with_length = |known: &[Linear]| [known, slice::from_ref(&length)].concat();
    if !bounds.iter().all(|b| entails(&with_length(&facts), b)) {
        return Err("the guard does not prove that the index is within the list".to_owned());
    }
    if !facts.iter().all(|f| entails(&with_length(&bounds), f)) {
        return Err("the guard refuses an index that is within the list".to_owned());
    }
    Ok(())
}

/// A variable of the proof: the index, or the length of the list.
struct Var(usize);
const INDEX: Var = Var(0);
const LENGTH: Var = Var(1);

impl Var {
    fn build(&self) -> Linear {
        Linear::new([(self.0, 1)], 0).expect("one term")
    }
}

/// `a >= b + gap` as a form that is at least zero.
fn at_least(a: &Linear, b: &Linear, gap: i128) -> Option<Linear> {
    Linear::combine([(a, 1), (&b.neg()?, 1), (&Linear::constant(-gap), 1)])
}

/// Whether `known` proves `goal >= 0`, by a certificate that is checked.
fn entails(known: &[Linear], goal: &Linear) -> bool {
    let Some(denied) = at_least(&Linear::constant(-1), goal, 0) else {
        return false;
    };
    let facts = [known, &[denied]].concat();
    matches!(decide(&facts, 2, BUDGET), Outcome::Refuted(proof) if check(&facts, 2, &proof))
}

/// The names of the function before, and the declared entity of each role by
/// the compiler's own table.
struct Names<'a> {
    items: &'a [LangItem],
    /// The locals it reads.
    used: Vec<&'a str>,
    /// The names it binds.
    bound: Vec<&'a str>,
    /// The immutable locals bound to one expression.
    values: Vec<(&'a str, &'a Expr)>,
}

impl<'a> Names<'a> {
    fn of(e: &'a Expr, items: &'a [LangItem]) -> Self {
        let mut names = Names {
            items,
            used: Vec::new(),
            bound: Vec::new(),
            values: Vec::new(),
        };
        e.walk_preorder(&mut |e| names.add(e));
        names
    }

    fn add(&mut self, e: &'a Expr) {
        let bound = &mut self.bound;
        match &e.kind {
            ExprKind::Local(name) | ExprKind::Var(name) | ExprKind::Within(name, _) => {
                self.used.push(name);
            }
            ExprKind::Lambda { params, .. } => params.iter().for_each(|p| p.pat.binders(bound)),
            ExprKind::Match(_, arms) => arms.iter().for_each(|arm| arm.pat.binders(bound)),
            ExprKind::Handle(h) => h.errors.iter().for_each(|arm| arm.pat.binders(bound)),
            ExprKind::Each { pat, .. } => pat.binders(bound),
            ExprKind::Block(stmts, _) => {
                for stmt in stmts {
                    match stmt {
                        Stmt::Let { pat, value, .. } => {
                            pat.binders(bound);
                            if let Pat::Bind(name) = pat {
                                self.values.push((name, value));
                            }
                        }
                        Stmt::Var { name, .. } | Stmt::Fun { name, .. } => bound.push(name),
                        Stmt::Assign(name, _) => self.used.push(name),
                        Stmt::Expr(_) => {}
                    }
                }
            }
            _ => {}
        }
    }

    /// A name with two binders could mean two values in one guard and read.
    fn bound_twice(&self) -> Option<&'a str> {
        let mut seen = HashSet::new();
        self.bound.iter().copied().find(|name| !seen.insert(*name))
    }

    fn is(&self, role: Lang, module: &str, name: &str) -> bool {
        (self.items.iter())
            .any(|item| item.lang == role.name() && item.module == module && item.name == name)
    }

    fn global(&self, e: &Expr, role: Lang) -> bool {
        matches!(&e.kind, ExprKind::Global { module, name, .. } if self.is(role, module, name))
    }

    /// The index and the list where `e` is `role i xs` of two locals.
    fn call<'e>(&self, e: &'e Expr, role: Lang) -> Option<(&'e str, &'e str)> {
        let (head, args) = e.pure_spine();
        match args[..] {
            [index, list] if self.global(head, role) => Some((local(index)?, local(list)?)),
            _ => None,
        }
    }

    fn term(&self, e: &Expr, (index, list): (&str, &str)) -> Result<Linear, String> {
        if local(e) == Some(index) {
            return Ok(INDEX.build());
        }
        if let ExprKind::Lit(Lit::Int(k)) = e.kind {
            return Ok(Linear::constant(k.into()));
        }
        // a name of a length is that length
        let value = local(e).and_then(|name| {
            let (_, value) = self.values.iter().find(|(bound, _)| *bound == name)?;
            Some(*value)
        });
        let (head, args) = value.unwrap_or(e).pure_spine();
        if let [of] = args[..]
            && self.global(head, Lang::ListLength)
            && local(of) == Some(list)
        {
            return Ok(LENGTH.build());
        }
        Err(match e.kind {
            ExprKind::Binary(BinOp::Arith(..), ..) => "the guard has arithmetic, which may wrap",
            _ => "the guard compares another value",
        }
        .to_owned())
    }

    /// The name an arm `Some x` binds.
    fn element<'e>(&self, arm: &'e Arm) -> Option<&'e str> {
        match &arm.pat {
            Pat::Con(c, fields) if self.is(Lang::Some, &c.module, &c.name) => match &fields[..] {
                [Pat::Bind(name)] if arm.guard.is_none() => Some(name),
                _ => None,
            },
            _ => None,
        }
    }

    /// Whether `definition` is `fun i xs -> match List.get i xs with | Some x
    /// -> x | …`, so a read within the list gives what `List.get` holds.
    fn reads_checked(&self, definition: &Expr) -> bool {
        let ExprKind::Lambda { params, body } = &definition.kind else {
            return false;
        };
        let ([Pat::Bind(index), Pat::Bind(list)], ExprKind::Match(read, arms)) = (
            &params.iter().map(|p| p.pat.clone()).collect::<Vec<_>>()[..],
            &body.kind,
        ) else {
            return false;
        };
        self.call(read, Lang::ListGet) == Some((index, list))
            && (arms.first()).is_some_and(|arm| {
                let element = self.element(arm);
                element.is_some() && element == local(&arm.body)
            })
    }
}

/// An immutable local; a mutable one is another kind of expression.
fn local(e: &Expr) -> Option<&str> {
    match &e.kind {
        ExprKind::Local(name) => Some(name),
        _ => None,
    }
}
