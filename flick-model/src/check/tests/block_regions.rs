//! The region of a step in a block, when its handle comes from outside.

use super::storage::{block, mutable_record};
use super::*;

/// The step of an inner block on a handle from outside it, whose region is
/// not known yet, is on the arrow of the function that takes the handle.
#[test]
fn a_step_that_waits_for_its_region_stays_on_the_arrow() {
    let region = || Type::Var(Var::Named("s".into()));
    let handle = [region(), mutable_record("n", ty("Int"))]
        .into_iter()
        .fold(Type::con("Prelude", "Local"), Type::app);
    let state = Path::new("$storage", "State");
    let mut row = Row::none();
    row.elems.insert(state.clone(), Rc::from([region()]));
    let mut d = decls();
    let step = Path::new(T, "step");
    d.values.insert(
        step.clone(),
        Scheme {
            vars: vec![("s".into(), Kind::Region)],
            ..mono(Type::fun(
                handle,
                Stage::Runtime(row, Row::none()),
                ty("Unit"),
            ))
        },
    );
    let f = Term::lam("e", block("inner", Term::app(Term::Global(step), var("e"))));
    let (t, _) = Checker::new(&d)
        .infer_top(&f)
        .expect("the handle is the caller's");
    let Type::Captured(f, _) = t else {
        panic!("a function: {t}")
    };
    let Type::Fun(handle, Stage::Runtime(row, _), _) = &*f else {
        panic!("the step is lost: {f}")
    };
    let Type::App(owner, _) = &**handle else {
        panic!("a handle: {handle}")
    };
    let Type::App(_, region) = &**owner else {
        panic!("a region: {owner}")
    };
    assert_eq!(row.elems[&state][0], **region);
}
