//! Matches that read what a pattern binds where it is, not through the tuple
//! [`Operation::Match`] builds of it.

use flick_ir::Constructor;

use crate::ir::memory::{Intrinsic, ListIntrinsic, Name};
use crate::ir::{Arm, BinOp, Expr, ExprKind, IrType, ItemKind, Lit, Pat, Rep, Stage};
use crate::source::Span;

use super::{Code, Env, Local, Lower, LowerError, Operation, ValueRep};

/// The values of a tuple that `arms` only take apart, so that it is not built.
pub(super) fn columns<'a>(value: &'a Expr, arms: &[Arm]) -> Option<&'a [Expr]> {
    let ExprKind::Tuple(values) = &value.kind else {
        return None;
    };
    let apart = |arm: &Arm| match &arm.pat {
        Pat::Wild => true,
        Pat::Tuple(items) => items.len() == values.len() && items.iter().all(reads_in_place),
        _ => false,
    };
    (values.len() > 1 && arms.iter().all(apart)).then_some(values)
}

/// The patterns `pattern` has for `count` values matched together.
pub(super) fn column_patterns(pattern: &Pat, count: usize) -> Vec<&Pat> {
    match pattern {
        Pat::Tuple(items) if count > 1 => items.iter().collect(),
        _ => vec![pattern; count],
    }
}

/// `Some` with the pattern of its value, and the arms for a value and for none,
/// where the first takes any value.
fn option_arms(arms: &[Arm]) -> Option<(&Constructor, &Pat, &Arm, &Arm)> {
    let is = |arm: &Arm, name: &str| {
        matches!(&arm.pat, Pat::Con(con, _)
            if con.module == "Prelude" && con.ty == "Option" && con.name == name)
    };
    let (found, missing) = match arms {
        [found, none] if is(none, "None") || none.pat == Pat::Wild => (found, none),
        [none, found] if is(none, "None") => (found, none),
        _ => return None,
    };
    let Pat::Con(some, items) = &found.pat else {
        return None;
    };
    let [item] = &items[..] else {
        return None;
    };
    let plain = found.guard.is_none() && missing.guard.is_none();
    (is(found, "Some") && plain && item.irrefutable()).then_some((some, item, found, missing))
}

/// Whether every name of `pattern` has one place that a projection reads.
pub(super) fn reads_in_place(pattern: &Pat) -> bool {
    match pattern {
        Pat::Wild | Pat::Bind(_) | Pat::Lit(_) => true,
        Pat::List(..) | Pat::Or(_) => !binds(pattern),
        Pat::As(inner, _) => reads_in_place(inner),
        Pat::Tuple(items) | Pat::Con(_, items) => items.iter().all(reads_in_place),
        Pat::Record(fields) => fields.iter().all(|(_, item)| reads_in_place(item)),
    }
}

fn binds(pattern: &Pat) -> bool {
    match pattern {
        Pat::Wild | Pat::Lit(_) => false,
        Pat::Bind(_) | Pat::As(..) => true,
        Pat::Tuple(items) | Pat::Con(_, items) | Pat::Or(items) => items.iter().any(binds),
        Pat::List(items, rest) => items.iter().chain(rest.as_deref()).any(binds),
        Pat::Record(fields) => fields.iter().any(|(_, item)| binds(item)),
    }
}

/// `pattern` without its names.
fn nameless(pattern: &Pat) -> Pat {
    let all = |items: &[Pat]| items.iter().map(nameless).collect();
    match pattern {
        Pat::Wild | Pat::Bind(_) => Pat::Wild,
        Pat::Lit(lit) => Pat::Lit(lit.clone()),
        Pat::As(inner, _) => nameless(inner),
        Pat::Tuple(items) => Pat::Tuple(all(items)),
        Pat::Con(con, items) => Pat::Con(con.clone(), all(items)),
        Pat::Or(items) => Pat::Or(all(items)),
        Pat::List(items, rest) => Pat::List(
            all(items),
            rest.as_deref().map(|rest| Box::new(nameless(rest))),
        ),
        Pat::Record(fields) => Pat::Record(
            (fields.iter())
                .map(|(field, item)| (field.clone(), nameless(item)))
                .collect(),
        ),
    }
}

pub(super) fn object_literal(expr: &Expr) -> Option<&Lit> {
    match &expr.kind {
        ExprKind::Lit(
            literal @ (Lit::String(_) | Lit::BigInt(_) | Lit::Int64(_) | Lit::UInt64(_)),
        ) => Some(literal),
        _ => None,
    }
}

/// Whether the match `test` succeeds.
fn holds(test: Operation, block: &mut Code, span: Span) -> Result<Local, LowerError> {
    let object = block.emit(test, span)?;
    let (field, rep) = (0, ValueRep::Cell);
    block.emit(Operation::Project { object, field, rep }, span)
}

/// Whether the parameters from the first on match `patterns`.
pub(super) fn test_in_place(
    patterns: &[&Pat],
    reps: &[ValueRep],
    block: &mut Code,
    span: Span,
) -> Result<Local, LowerError> {
    let mut condition = None;
    for ((&pattern, &rep), object) in patterns.iter().zip(reps).zip(0..) {
        if patterns.len() > 1 && matches!(pattern, Pat::Wild | Pat::Bind(_)) {
            continue;
        }
        let test = Operation::Match {
            object,
            pattern: Box::new(nameless(pattern)),
            rep,
        };
        let right = holds(test, block, span)?;
        condition = Some(match condition {
            Some(left) => {
                let op = BinOp::And;
                block.emit(Operation::Binary { op, left, right }, span)?
            }
            None => right,
        });
    }
    match condition {
        Some(condition) => Ok(condition),
        None => block.emit(Operation::Literal(Lit::Bool(true)), span),
    }
}

impl Lower<'_> {
    /// Whether the values `pattern` takes apart are no cells.
    pub(super) fn is_packed(&self, pattern: &Pat) -> bool {
        (self.cx.aggregates).pattern_is_aggregate_in(pattern, None, self.current_in_fallback)
    }

    /// `match List.get i xs with | Some p -> a | None -> b` as a check of `i`
    /// before the read, so that no `Some` is made for the way to `a`.
    pub(super) fn checked_read(
        &mut self,
        value: &Expr,
        arms: &[Arm],
        env: &Env,
        block: &mut Code,
        span: Span,
    ) -> Result<Option<Local>, LowerError> {
        let (get, args) = value.pure_spine();
        let [index, list] = args[..] else {
            return Ok(None);
        };
        if !self.direct.active() || !self.is_list_get(get) {
            return Ok(None);
        }
        let Some((some, item, found, missing)) = option_arms(arms) else {
            return Ok(None);
        };
        let at = |kind| Expr::new(kind, span);
        let local = |name: &str| Box::new(at(ExprKind::Local(name.to_owned())));
        let index = self.expr(index, env, block)?;
        let list = self.expr(list, env, block)?;
        let zero = block.emit(Operation::Literal(Lit::Int(0)), span)?;
        let length = Operation::Intrinsic {
            kind: Intrinsic::List(ListIntrinsic::Length),
            args: vec![list],
        };
        let length = block.emit(length, span)?;
        let mut both = |op, left, right| block.emit(Operation::Binary { op, left, right }, span);
        let low = both(BinOp::Ge, index, zero)?;
        let high = both(BinOp::Lt, index, length)?;
        let within = both(BinOp::And, low, high)?;
        let mut env = env.clone();
        env.extend([
            ("$index".to_owned(), index),
            ("$list".to_owned(), list),
            ("$within".to_owned(), within),
        ]);
        let given = |func: Expr, name: &str| {
            at(ExprKind::App {
                func: Box::new(func),
                arg: local(name),
                stage: Stage::Pure,
                arg_first: false,
            })
        };
        let mut read = given(given(get.clone(), "$index"), "$list");
        read.ty.clone_from(&value.ty);
        let arm = |pat, binder_types, body| Arm {
            pat,
            binder_types,
            guard: None,
            body,
        };
        let whole = Pat::Con(some.clone(), vec![Pat::Bind("$element".to_owned())]);
        let whole = arm(whole, Vec::new(), *local("$element"));
        let mut element = at(ExprKind::Match(Box::new(read), vec![whole]));
        element.ty = match value.ty.as_deref() {
            Some(IrType::Named { args, .. }) => args.first().cloned(),
            _ => None,
        };
        let found = arm(item.clone(), found.binder_types.clone(), found.body.clone());
        let yes = at(ExprKind::Match(Box::new(element), vec![found]));
        self.conditional(&local("$within"), &yes, &missing.body, &env, block, span)
            .map(Some)
    }

    fn is_list_get(&self, head: &Expr) -> bool {
        let ExprKind::Global { module, name, .. } = &head.kind else {
            return false;
        };
        let item = self.cx.sources.get(&Name::new(module, name));
        matches!(item.map(|item| &item.kind), Some(ItemKind::Foreign(value))
            if value.binding.module_export() == Some(("flick:rt", "listGet")))
    }

    /// Compares a value with a literal that an object would hold, as a pattern
    /// does: without the object.
    pub(super) fn equals_literal(
        &mut self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        env: &Env,
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        let (value, literal) = match object_literal(right) {
            Some(literal) => (left, literal),
            None => (right, object_literal(left).expect("a literal operand")),
        };
        let object = self.expr(value, env, block)?;
        let pattern = Box::new(Pat::Lit(literal.clone()));
        let rep = ValueRep::Cell;
        let equal = holds(
            Operation::Match {
                object,
                pattern,
                rep,
            },
            block,
            span,
        )?;
        match op {
            BinOp::Same => Ok(equal),
            _ => block.emit(Operation::Not(equal), span),
        }
    }

    /// Binds the names of a `pattern` that `value` matched.
    pub(super) fn bind_in_place(
        &mut self,
        pattern: &Pat,
        value: Local,
        env: &mut Env,
        block: &mut Code,
        span: Span,
    ) -> Result<(), LowerError> {
        match pattern {
            Pat::Bind(name) => {
                env.insert(name.clone(), value);
            }
            Pat::As(inner, name) => {
                env.insert(name.clone(), value);
                self.bind_in_place(inner, value, env, block, span)?;
            }
            Pat::Record(fields) => {
                for (field, item) in fields.iter().filter(|(_, item)| binds(item)) {
                    let read = Operation::Field {
                        object: value,
                        field: field.clone(),
                    };
                    let value = block.emit(read, span)?;
                    self.bind_in_place(item, value, env, block, span)?;
                }
            }
            Pat::Con(con, items)
                if matches!(con.rep, Rep::Unboxed | Rep::Typeof(_))
                    && (con.arity, con.dicts) == (1, 0) =>
            {
                self.bind_in_place(&items[0], value, env, block, span)?;
            }
            Pat::Tuple(items) | Pat::Con(_, items) => {
                let rep = if self.is_packed(pattern) {
                    ValueRep::Aggregate
                } else {
                    ValueRep::Cell
                };
                for (field, item) in items.iter().enumerate().filter(|(_, item)| binds(item)) {
                    let read = Operation::Project {
                        object: value,
                        field,
                        rep,
                    };
                    let value = block.emit(read, span)?;
                    self.bind_in_place(item, value, env, block, span)?;
                }
            }
            Pat::Wild | Pat::Lit(_) | Pat::List(..) | Pat::Or(_) => {}
        }
        Ok(())
    }
}
