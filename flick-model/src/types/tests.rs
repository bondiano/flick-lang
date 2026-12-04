use super::*;

fn name(n: &str) -> Path {
    Path::new("M", n)
}

/// `{-names | s}`.
fn less(names: &[&str]) -> Row {
    let mut row = Row::none();
    row.add_var(
        &Var::Named("s".into()),
        &names.iter().map(|n| name(n)).collect(),
    );
    row
}

#[test]
fn a_variable_is_within_what_names_all_it_is_taken_without() {
    let (s, log) = (less(&[]), Row::one(name("Log")));
    assert!(less(&["Log"]).within(&s));
    assert!(!s.within(&less(&["Log"])));
    assert!(s.within(&log.sum(&less(&["Log"])).expect("no name twice")));
    assert!(!s.within(&log.sum(&less(&["Clock", "Log"])).expect("no name twice")));
    assert!(less(&["Clock"]).within(&log.sum(&less(&["Clock", "Log"])).expect("no name twice")));
}

#[test]
fn a_variable_twice_is_without_what_both_are_without() {
    assert_eq!(
        less(&["Log"]).sum(&less(&[])).expect("no name twice"),
        less(&[])
    );
    let both = less(&["Clock", "Log"])
        .sum(&less(&["Log"]))
        .expect("no name twice");
    assert_eq!(both, less(&["Log"]));
}

#[test]
fn what_stands_for_a_variable_loses_the_names_taken_out() {
    let mut inner = Row::one(name("Log"))
        .sum(&Row::one(name("Clock")))
        .expect("no name twice");
    inner.add_var(&Var::Named("r".into()), &BTreeSet::new());
    let mut out = Row::none();
    out.add_less(&inner, &BTreeSet::from([name("Log")]));
    let mut want = Row::one(name("Clock"));
    want.add_var(&Var::Named("r".into()), &BTreeSet::from([name("Log")]));
    assert_eq!(out, want);
}
