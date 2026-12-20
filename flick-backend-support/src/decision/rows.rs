//! Row matrix helpers for [`super::Builder`]: column splicing, or-pattern
//! flattening, and column specialization.

use super::tests_of::{exclusive, parts, same, test};
use super::{Row, Test, WILD};
use crate::ir::Pat;

/// `items` with `count` of them from `at` replaced with `with`.
pub(super) fn spliced<T: Copy>(items: &[T], at: usize, count: usize, with: &[T]) -> Vec<T> {
    let mut out = Vec::with_capacity(items.len() + with.len());
    out.extend_from_slice(&items[..at]);
    out.extend_from_slice(with);
    out.extend_from_slice(&items[at + count..]);
    out
}

/// `rows` with each or-pattern in column `col` an alternative per row, in
/// order: the first that matches binds the names. `None` past `limit` rows:
/// or-patterns in several fields multiply them.
pub(super) fn alternatives(rows: Vec<Row<'_>>, col: usize, limit: usize) -> Option<Vec<Row<'_>>> {
    let mut out = Vec::with_capacity(rows.len());
    for row in rows {
        flatten(row, col, &mut out, limit)?;
    }
    Some(out)
}

fn flatten<'p>(row: Row<'p>, col: usize, out: &mut Vec<Row<'p>>, limit: usize) -> Option<()> {
    let Pat::Or(alts) = row.pats[col] else {
        out.push(row);
        return (out.len() <= limit).then_some(());
    };
    for alt in alts {
        let mut r = row.clone();
        r.pats[col] = alt;
        flatten(r, col, out, limit)?;
    }
    Some(())
}

/// `row` where the value at `col` passed `case`, whose parts are the
/// `width` columns after it; `None` when the row cannot match there.
pub(super) fn specialize<'p>(
    row: &Row<'p>,
    col: usize,
    case: Test<'p>,
    width: usize,
) -> Option<Row<'p>> {
    let head = row.pats[col];
    let (taken, (items, rest)) = match test(head) {
        Some(t) if same(t, case) => (true, parts(head)),
        Some(t) if exclusive(case, t) => return None,
        // a pattern accepting anything, or a test that may hold too, stays
        _ => (false, (&[][..], None)),
    };
    let mut pats = Vec::with_capacity(row.pats.len() + width);
    pats.extend_from_slice(&row.pats[..col]);
    pats.push(if taken { &WILD } else { head });
    pats.extend(items);
    pats.extend(rest);
    pats.resize(col + 1 + width, &WILD);
    pats.extend_from_slice(&row.pats[col + 1..]);
    Some(Row {
        pats,
        arm: row.arm,
        binds: row.binds.clone(),
    })
}
