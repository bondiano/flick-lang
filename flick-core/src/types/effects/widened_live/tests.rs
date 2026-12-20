//! A use of an arrow widened from pure needs `Live` exactly when the arrow
//! ends up a runtime stage.

use crate::diagnostics::codes;
use crate::source::{FileId, Span};
use crate::types::effects::Site;
use crate::types::env::Builtins;
use crate::types::hot_swap::standalone_checker;
use crate::types::kinds::Kind;
use crate::types::ty::{Effects, Row, Type, capture_label};

/// Whether a use of `a -> a`, widened from pure and holding region `s`, is
/// reported for `s` at a bound `{r}` that keeps nothing live: a call at a
/// stage bounded by `{r}`, or the actual side of a subsumption into
/// `a ->{r} a`. With `runtime`, the rigid row `r` joins the widened rows
/// after the use; without, they close empty.
fn reports_live(call: bool, runtime: bool) -> bool {
    let builtins = Builtins::new(&[]);
    let mut c = standalone_checker(&[], &builtins);
    let span = Span::new(FileId::new(0), 0, 0);
    let region = c.store.skolem("s");
    let Type::Skolem(id) = region else {
        unreachable!("a skolem is rigid");
    };
    c.cx.regions.rigid_kinds.push((id, Kind::Region));
    let (rows, a) = (c.store.skolem("r"), c.store.skolem("a"));
    let pure = Type::fun(a.clone(), None, a.clone());
    let widened = c.widen_for_meta(&pure, true).expect("a pure arrow widens");
    let Type::Fun {
        effects: Some(effects),
        ..
    } = &widened
    else {
        panic!("a widened arrow has rows: {widened:?}");
    };
    let services = c.store.normalize(&effects.services);
    let ([(_, uses)], [open]) = (&services.entries[..], &services.tails[..]) else {
        panic!("a widened row is `Live` and a row variable: {services:?}");
    };
    let held = capture_label(&region).expect("a region labels a capture");
    let held = Type::Row(Row::closed(vec![(held, region.clone())]));
    c.unify(uses, &held).expect("the arrow holds `s`");
    if call {
        c.cx.stage = c.bounded_stage(rows.clone(), Type::empty_row(), Site::Inferred);
        c.call_effects(effects, span);
    } else {
        let bound = Effects::new(rows.clone(), Type::empty_row());
        let expected = Type::fun(a.clone(), Some(Box::new(bound)), a);
        c.subsume(&widened, &expected, span)
            .expect("the arrow fits");
    }
    if runtime {
        c.unify(open, &rows).expect("`r` joins the widened rows");
    }
    c.solve_rows();
    c.diagnostics.iter().any(|d| d.code == codes::G002)
}

#[test]
fn a_widened_pure_use_needs_live_only_when_it_ends_up_runtime() {
    for call in [true, false] {
        for runtime in [false, true] {
            assert_eq!(
                reports_live(call, runtime),
                runtime,
                "call: {call}, runtime: {runtime}"
            );
        }
    }
}
