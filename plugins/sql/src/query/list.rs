//! Membership in a list of the column's Flick type. The column determines
//! the encoder of each element, including a user-defined codec.

use super::expr::value;
use super::parse::E;
use super::{CaptureRole, Cx, Known, Phase, Scope, Sql, Val, W};
use crate::dialect::Dialect;
use crate::table::MALFORMED;

pub(super) fn membership(cx: &mut Cx, scope: &Scope, args: &[E], phase: Phase) -> Val {
    let errors = cx.wrong.len();
    let column = value(cx, scope, &args[0], phase);
    let Some(form) = column
        .form
        .filter(|_| matches!(args[0], E::Path(..)) && column.at.is_none())
    else {
        if cx.wrong.len() == errors {
            cx.error(
                MALFORMED,
                args[0].span(),
                "`in_list` expects a column first",
            );
        }
        return Val::error();
    };
    let span = args[1].span();
    let (slot, term) = match &args[1] {
        E::Capture { inner, .. } => {
            let k = cx.reference(span, *inner);
            let capture = &mut cx.captures[k];
            capture.role = CaptureRole::List;
            capture.form = Some(form);
            (capture.slot, W::Capture(k))
        }
        E::Path(words, _) if words.len() == 2 && cx.binder.as_ref() == Some(&words[0].text) => {
            if cx.dialect == Dialect::Sqlite {
                cx.unsupported(span, "a named `in_list` parameter (use a capture instead)");
                return Val::error();
            }
            let i = cx.param(&words[1].text, span);
            let param = &cx.params[i];
            if param.span != span
                && !(param.list
                    && param
                        .form
                        .as_ref()
                        .is_some_and(|first| cx.same_column(first, &form)))
            {
                cx.error(MALFORMED, span, "a list parameter belongs to one column");
                return Val::error();
            }
            let param = &mut cx.params[i];
            param.list = true;
            param.form.get_or_insert(form);
            (param.slot, W::Param(i))
        }
        _ => {
            cx.error(
                MALFORMED,
                span,
                "`in_list` expects a list capture or parameter",
            );
            return Val::error();
        }
    };
    // PostgreSQL infers the array from the column, preserving types such as
    // UUID and date that have the same Flick representation as text.
    let op = match cx.dialect {
        Dialect::Postgres => " = ANY(",
        Dialect::Sqlite => " IN (",
    };
    let mut sql = Sql::wrap("(", column.sql, op);
    sql.append(Sql::slot(slot));
    sql.push("))");
    // Keep the type check even in GROUP BY and ORDER BY, whose values
    // are not part of the template's result row.
    cx.checks.push(W::Call(
        "member",
        vec![column.w, W::At(Box::new(term), span)],
    ));
    Val {
        sql,
        w: W::Boolean(true),
        null: column.null,
        agg: false,
        bare: column.bare,
        expr_splices: column.expr_splices,
        form: None,
        at: None,
        known: Known::Kind("bool".into(), "Bool".into()),
    }
}
