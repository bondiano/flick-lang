//! Aggregate `filter (where cond)`, window functions (`row_number`, `rank`,
//! `dense_rank`, `lag`, `lead`, windowed aggregates), `over (...)`, and
//! compile-time window frame bound validation.

use flick_plugin::Span;

use super::expr::value;
use super::expr_call::{aggregate_allowed, aggregate_core, is_aggregate_expr};
use super::filters::{OrderEntry, expr_only_splice, order_entry};
use super::null::Null;
use super::parse::E;
use super::parse_window::{FrameBound, WindowFrame, WindowSpec};
use super::select::condition;
use super::text::{Piece, Sql};
use super::{Cx, Known, MISPLACED, Phase, Scope, Val, W};
use crate::table::MALFORMED;

/// Whether `name` is a dedicated window function requiring `over (...)`.
pub(super) fn is_window_only_fn(name: &str) -> bool {
    matches!(name, "row_number" | "rank" | "dense_rank" | "lag" | "lead")
}

/// Enforce that window functions only appear in `select` or `order_by` (`std/Q006`).
pub(super) fn window_allowed(cx: &mut Cx, phase: Phase, span: Span) {
    if phase != Phase::Select {
        cx.error(
            MISPLACED,
            span,
            "a window function belongs in `select` or `order_by`, not `where`, `on`, `group_by`, `having`, or inside an aggregate",
        );
    }
}

/// Elaborate `<agg> filter (where <cond>)` outside `over (...)`.
pub(super) fn filter_expr(
    cx: &mut Cx,
    scope: &Scope,
    agg: &E,
    cond: &E,
    span: Span,
    phase: Phase,
) -> Val {
    aggregate_allowed(cx, phase, span);
    elaborate_filtered_agg(cx, scope, agg, cond, span, true)
}

fn elaborate_filtered_agg(
    cx: &mut Cx,
    scope: &Scope,
    agg: &E,
    cond: &E,
    span: Span,
    as_aggregate: bool,
) -> Val {
    let Some((mut base, cast)) = elaborate_agg_without_cast(cx, scope, agg, span, as_aggregate)
    else {
        cx.error(
            MALFORMED,
            agg.span(),
            "`filter (where …)` applies only to aggregate functions (`count_all`, `count`, `sum`, `avg`, `min`, `max`)",
        );
        return Val::error();
    };
    let c = condition(cx, scope, cond, Phase::Row);
    base.sql.push(" FILTER (WHERE ");
    base.sql.append(c.sql);
    base.sql.push(")");
    if let Some((method, proxy)) = cast {
        base.sql.0.push(Piece::Cast(method, proxy));
    }
    if !as_aggregate {
        base.bare.extend(c.bare);
        base.expr_splices.extend(c.expr_splices);
    }
    base
}

/// Elaborate `<func> over (partition_by ... order_by ... [frame])`.
pub(super) fn over_expr(
    cx: &mut Cx,
    scope: &Scope,
    func: &E,
    spec: &WindowSpec,
    span: Span,
    phase: Phase,
) -> Val {
    window_allowed(cx, phase, span);
    let (mut val, cast) = elaborate_window_head(cx, scope, func, span);
    let (spec_sql, spec_bare, spec_splices) = elaborate_window_spec(cx, scope, spec);
    val.sql.append(spec_sql);
    if let Some((method, proxy)) = cast {
        val.sql.0.push(Piece::Cast(method, proxy));
    }
    val.agg = false;
    val.bare.extend(spec_bare);
    val.expr_splices.extend(spec_splices);
    val
}

fn elaborate_window_head(
    cx: &mut Cx,
    scope: &Scope,
    func: &E,
    span: Span,
) -> (Val, Option<(&'static str, usize)>) {
    let inner = unwrap_parens(func);
    if let E::Filter { agg, cond, .. } = inner {
        let Some((mut base, cast)) = elaborate_agg_without_cast(cx, scope, agg, span, false) else {
            cx.error(
                MALFORMED,
                agg.span(),
                "`filter (where …)` applies only to aggregate functions (`count_all`, `count`, `sum`, `avg`, `min`, `max`)",
            );
            return (Val::error(), None);
        };
        let c = condition(cx, scope, cond, Phase::Row);
        base.sql.push(" FILTER (WHERE ");
        base.sql.append(c.sql);
        base.sql.push(")");
        base.bare.extend(c.bare);
        base.expr_splices.extend(c.expr_splices);
        return (base, cast);
    }
    if is_aggregate_expr(inner)
        && let Some(res) = elaborate_agg_without_cast(cx, scope, inner, span, false)
    {
        return res;
    }
    match inner {
        E::Path(words, pspan) if words.len() == 1 => match words[0].text.as_str() {
            "row_number" | "rank" | "dense_rank" => (rank_fn(cx, &words[0].text), None),
            _ => {
                cx.error(
                    MALFORMED,
                    *pspan,
                    "`over (…)` applies to window functions (`row_number`, `rank`, `dense_rank`, `lag`, `lead`) and aggregates",
                );
                (Val::error(), None)
            }
        },
        E::Apply(name, args, aspan) => match name.text.as_str() {
            "row_number" | "rank" | "dense_rank" => {
                if !matches!(args.as_slice(), [E::Unit(_)]) {
                    cx.error(
                        MALFORMED,
                        *aspan,
                        format!("`{}` takes `()`: `{} () over (…)`", name.text, name.text),
                    );
                    return (Val::error(), None);
                }
                (rank_fn(cx, &name.text), None)
            }
            "lag" | "lead" => (lag_lead_fn(cx, scope, &name.text, args, *aspan), None),
            _ => {
                cx.error(
                    MALFORMED,
                    *aspan,
                    "`over (…)` applies to window functions (`row_number`, `rank`, `dense_rank`, `lag`, `lead`) and aggregates",
                );
                (Val::error(), None)
            }
        },
        _ => {
            cx.error(
                MALFORMED,
                inner.span(),
                "`over (…)` applies to window functions (`row_number`, `rank`, `dense_rank`, `lag`, `lead`) and aggregates",
            );
            (Val::error(), None)
        }
    }
}

fn rank_fn(cx: &Cx, name: &str) -> Val {
    let (counted, known) = cx.counted();
    let sql_name = name.to_uppercase();
    let mut v = Val::plain(
        Sql::text(format!("{sql_name}()")),
        W::Call(counted, vec![W::Unit]),
    );
    v.known = known;
    v
}

fn lag_lead_fn(cx: &mut Cx, scope: &Scope, name: &str, args: &[E], span: Span) -> Val {
    if args.is_empty() || args.len() > 3 {
        cx.error(
            MALFORMED,
            span,
            format!("`{name}` takes 1 to 3 arguments: `{name} expr [offset [default]]`"),
        );
        return Val::error();
    }
    let val = value(cx, scope, &args[0], Phase::Having);
    let mut bare = val.bare.clone();
    let mut expr_splices = val.expr_splices.clone();
    let mut sql = Sql::wrap(&format!("{}(", name.to_uppercase()), val.sql, "");
    let mut w = val.w;
    let mut null = Null::Nullable;
    let mut known = val.known;
    if let Some(off_e) = args.get(1) {
        let off = value(cx, scope, off_e, Phase::Having);
        cx.checks
            .push(W::At(Box::new(W::Call("whole", vec![off.w])), off_e.span()));
        sql.push(", ");
        sql.append(off.sql);
        bare.extend(off.bare);
        expr_splices.extend(off.expr_splices);
    }
    if let Some(def_e) = args.get(2) {
        let def = value(cx, scope, def_e, Phase::Having);
        sql.push(", ");
        sql.append(def.sql);
        w = W::Call("either", vec![w, def.w]);
        null = val.null.join(def.null);
        if known == Known::Unknown {
            known = def.known;
        }
        bare.extend(def.bare);
        expr_splices.extend(def.expr_splices);
    }
    sql.push(")");
    Val {
        sql,
        w,
        null,
        agg: false,
        bare,
        expr_splices,
        form: val.form,
        at: None,
        known,
    }
}

/// Elaborate an aggregate expression WITHOUT appending its PG `::numeric` /
/// `::double precision` cast yet, so `FILTER (WHERE …)` and `OVER (…)` can
/// be inserted before the outer cast.
fn elaborate_agg_without_cast(
    cx: &mut Cx,
    scope: &Scope,
    expr: &E,
    span: Span,
    as_aggregate: bool,
) -> Option<(Val, Option<(&'static str, usize)>)> {
    let inner = unwrap_parens(expr);
    let inner_phase = if as_aggregate {
        Phase::Row
    } else {
        Phase::Having
    };
    match inner {
        E::Path(words, _) if words.len() == 1 && words[0].text == "count_all" => {
            let (counted, known) = cx.counted();
            let mut v = Val::plain(Sql::text("COUNT(*)"), W::Call(counted, vec![W::Unit]));
            v.agg = as_aggregate;
            v.known = known;
            Some((v, None))
        }
        E::Apply(name, args, aspan) if name.text == "count_all" => {
            if !matches!(args.as_slice(), [E::Unit(_)]) {
                cx.error(MALFORMED, *aspan, "`count_all` takes no arguments or `()`");
                return Some((Val::error(), None));
            }
            let (counted, known) = cx.counted();
            let mut v = Val::plain(Sql::text("COUNT(*)"), W::Call(counted, vec![W::Unit]));
            v.agg = as_aggregate;
            v.known = known;
            Some((v, None))
        }
        E::Apply(name, args, _)
            if matches!(name.text.as_str(), "count" | "sum" | "avg" | "min" | "max") =>
        {
            let [arg] = args.as_slice() else {
                cx.error(MALFORMED, span, format!("`{}` takes 1 argument", name.text));
                return Some((Val::error(), None));
            };
            let (mut val, cast) =
                aggregate_core(cx, scope, &name.text, arg, span, inner_phase, as_aggregate);
            if !as_aggregate {
                val.agg = false;
            }
            Some((val, cast))
        }
        _ => None,
    }
}

type WindowSpecParts = (Sql, Vec<(String, String)>, Vec<(String, usize, Span)>);

fn elaborate_window_spec(cx: &mut Cx, scope: &Scope, spec: &WindowSpec) -> WindowSpecParts {
    let mut bare = Vec::new();
    let mut splices = Vec::new();
    let mut part_items = Vec::new();
    for e in &spec.partition_by {
        let v = if let E::Capture { inner, span } = e
            && cx.block.text_of(*span).starts_with("$(")
        {
            expr_only_splice(cx, scope, *inner, *span)
        } else {
            value(cx, scope, e, Phase::Having)
        };
        bare.extend(v.bare);
        splices.extend(v.expr_splices);
        part_items.push(v.sql);
    }
    let partition_sql = if part_items.is_empty() {
        Sql::default()
    } else {
        Sql::wrap("PARTITION BY ", Sql::join(part_items, ", "), "")
    };
    let mut order_entries = Vec::new();
    let mut dynamic_order = false;
    for e in &spec.order_by {
        match order_entry(cx, scope, e, Phase::Having, false) {
            OrderEntry::Static(v, dir, _) => {
                bare.extend(v.bare);
                splices.extend(v.expr_splices);
                let mut key = v.sql;
                key.push(dir);
                order_entries.push(key);
            }
            OrderEntry::Dynamic(piece) => {
                dynamic_order = true;
                order_entries.push(Sql(vec![piece]));
            }
        }
    }
    let frame_str = spec
        .frame
        .as_ref()
        .map_or_default(|f| validate_and_render_frame(cx, f));
    if dynamic_order {
        return (
            Sql(vec![Piece::WindowSpec {
                partition: partition_sql,
                order: order_entries,
                frame: frame_str,
            }]),
            bare,
            splices,
        );
    }
    let mut sections: Vec<Sql> = Vec::new();
    if !partition_sql.0.is_empty() {
        sections.push(partition_sql);
    }
    if !order_entries.is_empty() {
        sections.push(Sql::wrap("ORDER BY ", Sql::join(order_entries, ", "), ""));
    }
    if !frame_str.is_empty() {
        sections.push(Sql::text(frame_str));
    }
    (
        Sql::wrap(" OVER (", Sql::join(sections, " "), ")"),
        bare,
        splices,
    )
}

fn validate_and_render_frame(cx: &mut Cx, frame: &WindowFrame) -> String {
    let unit = frame.unit.sql();
    let Some(end) = frame.end else {
        if matches!(
            frame.start,
            FrameBound::Following(..) | FrameBound::UnboundedFollowing(_)
        ) {
            cx.error(
                MALFORMED,
                frame.start.span(),
                "short window frame start cannot be `following` (implicit end is `current row`)",
            );
        }
        return format!("{unit} {}", frame.start.sql());
    };
    let invalid = match (frame.start, end) {
        (FrameBound::UnboundedFollowing(_), _) => {
            Some("window frame start cannot be `unbounded following`")
        }
        (_, FrameBound::UnboundedPreceding(_)) => {
            Some("window frame end cannot be `unbounded preceding`")
        }
        (FrameBound::CurrentRow(_), FrameBound::Preceding(..)) => {
            Some("window frame start `current row` cannot follow `<N> preceding`")
        }
        (FrameBound::Following(..), FrameBound::CurrentRow(_) | FrameBound::Preceding(..)) => Some(
            "window frame start `<N> following` cannot precede `current row` or `<N> preceding`",
        ),
        (FrameBound::Preceding(a, _), FrameBound::Preceding(b, _)) if a < b => {
            Some("window frame start `<M> preceding` must be >= end `<N> preceding`")
        }
        (FrameBound::Following(a, _), FrameBound::Following(b, _)) if a > b => {
            Some("window frame start `<M> following` must be <= end `<N> following`")
        }
        _ => None,
    };
    if let Some(msg) = invalid {
        cx.error(MALFORMED, frame.span, msg);
    }
    format!("{unit} BETWEEN {} AND {}", frame.start.sql(), end.sql())
}

fn unwrap_parens(mut e: &E) -> &E {
    while let E::Paren(inner, _) = e {
        e = inner;
    }
    e
}
