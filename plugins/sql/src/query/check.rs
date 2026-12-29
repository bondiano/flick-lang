//! Post-typecheck checks on `sql` blocks using the compiler's `Fact` table:
//! arithmetic operand types and `is_in` template row shapes.

use flick_plugin::{Block, Diagnostic, Fact, Span};

use super::UNGROUPED;
use super::header::{BlockHeader, FragmentKind, parse_header};
use super::parse::{self, E, Op};
use crate::dialect::Dialect;
use crate::table::MALFORMED;

/// What only the types of the code show: arithmetic on a type SQL cannot
/// compute, a template in `is_in` whose row is not one column of the
/// value's type, and ungrouped `Sql.Expr` splices in grouped queries.
pub fn check(block: &Block, dialect: Dialect, facts: &[Fact]) -> Vec<Diagnostic> {
    let Ok(header) = parse_header(block) else {
        return Vec::new();
    };
    let toks = parse::tokens(block, block.body().rest());
    let mut operands = Vec::new();
    let mut members = Vec::new();
    let mut ungrouped_candidates = Vec::new();
    match header {
        BlockHeader::Fragment(FragmentKind::Order, _) => {
            let Ok(items) = parse::order_items(&toks, block.whole()) else {
                return Vec::new();
            };
            for e in &items {
                arithmetic(e, &mut operands);
                templates(e, &mut members);
            }
        }
        BlockHeader::Fragment(FragmentKind::Expr, _) => {
            let Ok(expr) = parse::expr_body(&toks, block.whole()) else {
                return Vec::new();
            };
            arithmetic(&expr, &mut operands);
            templates(&expr, &mut members);
        }
        _ => {
            let Ok(parsed) = parse::query(None, &toks, block.whole()) else {
                return Vec::new();
            };
            collect_ungrouped_candidates(&parsed, &mut ungrouped_candidates);
            for clause in &parsed.clauses {
                for e in &clause.items {
                    arithmetic(e, &mut operands);
                    templates(e, &mut members);
                }
            }
        }
    }
    let mut out = Vec::new();
    check_members(facts, &members, &mut out);
    check_operands(dialect, facts, &operands, &mut out);
    for span in ungrouped_candidates {
        let Some(f) = facts.iter().find(|f| f.span == span) else {
            continue;
        };
        let is_sql_expr =
            f.ty.exact
                .as_deref()
                .is_some_and(|e| e.starts_with("Sql.Expr "));
        if is_sql_expr {
            let text = block.text_of(span);
            let message = format!(
                "`{text}` is neither grouped nor aggregated: add it to `group_by` or aggregate it"
            );
            out.push(Diagnostic::error(message, span).with_code(UNGROUPED));
        }
    }
    out
}

fn check_members(facts: &[Fact], members: &[(Span, Span)], out: &mut Vec<Diagnostic>) {
    let fact = |span: Span| facts.iter().find(|f| f.span == span);
    for &(word, at) in members {
        let (Some(value), Some(row)) = (fact(word), fact(at)) else {
            continue;
        };
        let Some(fields) = &row.fields else {
            continue;
        };
        let [only] = &fields[..] else {
            let message = format!(
                "the template of `is_in` selects exactly one result, not {}",
                fields.len()
            );
            out.push(Diagnostic::error(message, at).with_code(MALFORMED));
            continue;
        };
        let (Some(a), Some(b)) = (&value.ty.exact, &only.ty.exact) else {
            continue;
        };
        let same =
            a == b || *b == format!("Prelude.Option {a}") || *b == format!("Prelude.Option ({a})");
        if !same {
            let message = format!(
                "`is_in` compares `{}` with a template of `{}`",
                value.ty.shown, only.ty.shown
            );
            out.push(Diagnostic::error(message, at).with_code(MALFORMED));
        }
    }
}

fn check_operands(
    dialect: Dialect,
    facts: &[Fact],
    operands: &[(Span, &'static str)],
    out: &mut Vec<Diagnostic>,
) {
    for &(span, op) in operands {
        let Some(fact) = facts.iter().find(|f| f.span == span) else {
            continue;
        };
        let Some(exact) = &fact.ty.exact else {
            continue;
        };
        let (numeric, names) = match dialect {
            Dialect::Postgres => (
                matches!(
                    exact.as_str(),
                    "Prelude.Int" | "Prelude.Float" | "Prelude.BigInt" | "BigDecimal.BigDecimal"
                ),
                "`Float`, `BigInt` or `BigDecimal`",
            ),
            Dialect::Sqlite => (
                matches!(
                    exact.as_str(),
                    "Prelude.Int" | "Prelude.Int64" | "Prelude.Float"
                ),
                "`Int64` or `Float`",
            ),
        };
        if !numeric {
            let message = format!("`{op}` in SQL takes {names}, not `{}`", fact.ty.shown);
            out.push(Diagnostic::error(message, span).with_code(MALFORMED));
        }
    }
}

/// Collect `$(...)` capture spans that may have been emitted as ungrouped-expr `Fact`s
/// in `select`, `distinct_on`, `having`, `order_by` (and nested subqueries).
fn collect_ungrouped_candidates(q: &parse::Query, out: &mut Vec<Span>) {
    fn walk_captures(e: &E, out: &mut Vec<Span>) {
        match e {
            E::Capture { span, .. } => out.push(*span),
            E::Binary(_, l, r, _) => {
                walk_captures(l, out);
                walk_captures(r, out);
            }
            E::Not(inner, _) | E::Neg(inner, _) | E::Paren(inner, _) => walk_captures(inner, out),
            E::Apply(_, args, _) | E::FnCall { args, .. } => {
                for a in args {
                    walk_captures(a, out);
                }
            }
            E::Record(fields, _) => fields.iter().for_each(|(_, v)| walk_captures(v, out)),
            E::Case {
                branches, else_, ..
            } => {
                for (c, v) in branches {
                    walk_captures(c, out);
                    walk_captures(v, out);
                }
                if let Some(el) = else_ {
                    walk_captures(el, out);
                }
            }
            E::Filter { agg, cond, .. } => {
                walk_captures(agg, out);
                walk_captures(cond, out);
            }
            E::Over { func, spec, .. } => {
                walk_captures(func, out);
                spec.partition_by.iter().for_each(|p| walk_captures(p, out));
                spec.order_by.iter().for_each(|o| walk_captures(o, out));
            }
            E::Cte { body, .. } => walk_captures(body, out),
            E::Sub(sub) => collect_ungrouped_candidates(sub, out),
            E::Path(..) | E::Literal(_) | E::Unit(_) => {}
        }
    }
    for clause in &q.clauses {
        if matches!(
            clause.word.text.as_str(),
            "select" | "distinct_on" | "having" | "order_by"
        ) {
            for e in &clause.items {
                walk_captures(e, out);
            }
        } else {
            for e in &clause.items {
                if let E::Cte { body, .. } = e {
                    walk_captures(body, out);
                } else if let E::Sub(sub) = e {
                    collect_ungrouped_candidates(sub, out);
                }
            }
        }
    }
}

/// Each `is_in e $(t)`: the span of its word and of the template.
fn templates(e: &E, out: &mut Vec<(Span, Span)>) {
    match e {
        E::Apply(name, args, _) => {
            if let [_, sub] = &args[..]
                && name.text == "is_in"
            {
                let sub = match sub {
                    E::Paren(inner, _) => inner,
                    other => other,
                };
                if let E::Capture { span, .. } = sub {
                    out.push((name.span, *span));
                }
            }
            for a in args {
                templates(a, out);
            }
        }
        E::FnCall { args, .. } => args.iter().for_each(|a| templates(a, out)),
        E::Binary(_, l, r, _) => {
            templates(l, out);
            templates(r, out);
        }
        E::Not(inner, _) | E::Neg(inner, _) | E::Paren(inner, _) => templates(inner, out),
        E::Record(fields, _) => fields.iter().for_each(|(_, v)| templates(v, out)),
        E::Case {
            branches, else_, ..
        } => {
            for (c, v) in branches {
                templates(c, out);
                templates(v, out);
            }
            if let Some(el) = else_ {
                templates(el, out);
            }
        }
        E::Filter { agg, cond, .. } => {
            templates(agg, out);
            templates(cond, out);
        }
        E::Over { func, spec, .. } => {
            templates(func, out);
            spec.partition_by.iter().for_each(|p| templates(p, out));
            spec.order_by.iter().for_each(|o| templates(o, out));
        }
        E::Cte { body, .. } => templates(body, out),
        E::Sub(q) => (q.clauses.iter())
            .flat_map(|c| &c.items)
            .for_each(|i| templates(i, out)),
        E::Path(..) | E::Capture { .. } | E::Literal(_) | E::Unit(_) => {}
    }
}

/// The operands whose type arithmetic checks, with the operator.
fn arithmetic(e: &E, out: &mut Vec<(Span, &'static str)>) {
    match e {
        E::Binary(op, l, r, _) => {
            if matches!(op, Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Rem) {
                out.push((l.span(), op.text()));
            }
            arithmetic(l, out);
            arithmetic(r, out);
        }
        E::Neg(inner, _) => {
            out.push((inner.span(), "-"));
            arithmetic(inner, out);
        }
        E::Not(inner, _) | E::Paren(inner, _) => arithmetic(inner, out),
        E::Apply(_, args, _) | E::FnCall { args, .. } => {
            for a in args {
                arithmetic(a, out);
            }
        }
        E::Record(fields, _) => fields.iter().for_each(|(_, v)| arithmetic(v, out)),
        E::Case {
            branches, else_, ..
        } => {
            for (c, v) in branches {
                arithmetic(c, out);
                arithmetic(v, out);
            }
            if let Some(el) = else_ {
                arithmetic(el, out);
            }
        }
        E::Filter { agg, cond, .. } => {
            arithmetic(agg, out);
            arithmetic(cond, out);
        }
        E::Over { func, spec, .. } => {
            arithmetic(func, out);
            spec.partition_by.iter().for_each(|p| arithmetic(p, out));
            spec.order_by.iter().for_each(|o| arithmetic(o, out));
        }
        E::Cte { body, .. } => arithmetic(body, out),
        E::Sub(q) => (q.clauses.iter())
            .flat_map(|c| &c.items)
            .for_each(|i| arithmetic(i, out)),
        E::Path(..) | E::Capture { .. } | E::Literal(_) | E::Unit(_) => {}
    }
}
