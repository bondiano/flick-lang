//! Post-typecheck checks on `sql` blocks using the compiler's `Fact` table:
//! arithmetic operand types and `is_in` template row shapes.

use flick_plugin::{Block, Diagnostic, Fact, Span};

use super::header::{BlockHeader, FragmentKind, parse_header};
use super::parse::{self, E, Op};
use crate::dialect::Dialect;
use crate::table::MALFORMED;

/// What only the types of the code show: arithmetic on a type SQL cannot
/// compute, and a template in `is_in` whose row is not one column of the
/// value's type.
pub fn check(block: &Block, dialect: Dialect, facts: &[Fact]) -> Vec<Diagnostic> {
    let Ok(header) = parse_header(block) else {
        return Vec::new();
    };
    let toks = parse::tokens(block, block.body().rest());
    let mut operands = Vec::new();
    let mut members = Vec::new();
    if let BlockHeader::Fragment(FragmentKind::Order, _) = header {
        let Ok(items) = parse::order_items(&toks, block.whole()) else {
            return Vec::new();
        };
        for e in &items {
            arithmetic(e, &mut operands);
            templates(e, &mut members);
        }
    } else {
        let Ok(parsed) = parse::query(None, &toks, block.whole()) else {
            return Vec::new();
        };
        for clause in &parsed.clauses {
            for e in &clause.items {
                arithmetic(e, &mut operands);
                templates(e, &mut members);
            }
        }
    }
    let mut out = Vec::new();
    let fact = |span: Span| facts.iter().find(|f| f.span == span);
    for (word, at) in members {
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
        // a column that may be `NULL` is an `Option` in the row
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
    for (span, op) in operands {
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
    out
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
        E::Binary(_, l, r, _) => {
            templates(l, out);
            templates(r, out);
        }
        E::Not(inner, _) | E::Neg(inner, _) | E::Paren(inner, _) => templates(inner, out),
        E::Record(fields, _) => fields.iter().for_each(|(_, v)| templates(v, out)),
        E::Sub(q) => (q.clauses.iter())
            .flat_map(|c| &c.items)
            .for_each(|i| templates(i, out)),
        E::Path(..) | E::Capture { .. } | E::Literal(_) => {}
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
        E::Apply(_, args, _) => args.iter().for_each(|a| arithmetic(a, out)),
        E::Record(fields, _) => fields.iter().for_each(|(_, v)| arithmetic(v, out)),
        E::Sub(q) => (q.clauses.iter())
            .flat_map(|c| &c.items)
            .for_each(|i| arithmetic(i, out)),
        E::Path(..) | E::Capture { .. } | E::Literal(_) => {}
    }
}
