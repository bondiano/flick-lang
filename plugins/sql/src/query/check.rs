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
    for clause in &q.clauses {
        if matches!(
            clause.word.text.as_str(),
            "select" | "distinct_on" | "having" | "order_by"
        ) {
            for e in &clause.items {
                e.walk(&mut |node| {
                    if let E::Capture { span, .. } = node {
                        out.push(*span);
                    }
                });
            }
        } else {
            for e in &clause.items {
                e.walk(&mut |node| {
                    if let E::Sub(sub) = node {
                        collect_ungrouped_candidates(sub, out);
                    }
                });
            }
        }
    }
}

/// Each `is_in e $(t)`: the span of its word and of the template.
fn templates(e: &E, out: &mut Vec<(Span, Span)>) {
    e.walk(&mut |node| {
        if let E::Apply(name, args, _) = node
            && let [_, sub] = &args[..]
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
    });
}

/// The operands whose type arithmetic checks, with the operator.
fn arithmetic(e: &E, out: &mut Vec<(Span, &'static str)>) {
    e.walk(&mut |node| match node {
        E::Binary(op, l, _, _) if matches!(op, Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Rem) => {
            out.push((l.span(), op.text()));
        }
        E::Neg(inner, _) => out.push((inner.span(), "-")),
        _ => {}
    });
}
