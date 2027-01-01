//! Evidence from a plugin that means harm: IR that no source gives, changes
//! that hold only one at a time, and hosts that hide a state.

use std::sync::LazyLock;

use flick_ir::{BinOp, EnumLit, Expr, ExprKind, ItemKind, Lit, Rep};

use super::{Built, KNOWN};
use crate::simulations::UPLOAD;

const MORE: &str = "
is_first : State -> Bool
let is_first state = match observe state with
  | { phase = Writing; bytes } -> bytes == 0
  | _ -> false

pair_same : State -> Bool
let pair_same state = match observe state with
  | { phase = _; bytes } -> (bytes, 1) == (bytes, 1)

audit : State -> Command
let audit _ = Audit

sealed_empty : State -> Bool
let sealed_empty state = match observe state with
  | { phase = Sealed; bytes } -> bytes == 0
  | _ -> false

never : State -> Bool
let never _ = false

always : State -> Bool
let always _ = true

asks_empty : State -> Bool
let asks_empty _ = sealed_empty initial
";

static BUILT: LazyLock<Built> = LazyLock::new(|| Built::new(&format!("{UPLOAD}{KNOWN}{MORE}")));

fn changed(mut e: Expr, mut f: impl FnMut(&mut Expr)) -> Expr {
    e.walk_postorder_mut(&mut f);
    e
}

fn refused(function: &str, candidate: &Expr) -> String {
    let said = BUILT.ask(function, candidate);
    said.expect_err("another program")
}

#[test]
fn a_state_that_one_change_brings_is_seen_by_the_others() {
    let modules = || BUILT.program.modules.iter();
    let initial = (modules().flat_map(|ir| &ir.items)).find_map(|item| match &item.kind {
        ItemKind::Value { name, body, .. } if name == "initial" => Some(body.clone()),
        _ => None,
    });
    // sealed without a byte, which the machine never is
    let unreached = changed(initial.expect("the first state"), |e| {
        if let ExprKind::Con(con) = &mut e.kind
            && con.name == "Writing"
        {
            con.name = "Sealed".into();
        }
    });
    let asks = changed(BUILT.body("asks_empty").clone(), |e| {
        if matches!(&e.kind, ExprKind::Global { name, .. } if name == "initial") {
            *e = unreached.clone();
        }
    });
    let never = BUILT.body("never");
    assert_eq!(BUILT.stands("sealed_empty", "never"), "Steps(18)");
    let reach = BUILT.reach().expect("the states");
    let both = BUILT.offer_all(&[("always", &asks), ("sealed_empty", never)], &reach);
    let why = BUILT.check(&both).expect_err("another program");
    assert!(
        why.contains("`App.Upload.always` may make another state"),
        "{why}"
    );
}

#[test]
fn ir_that_no_source_gives_is_not_read_as_what_it_looks_like() {
    let at = BUILT.body("is_first").span;
    let e = |kind: ExprKind| Expr::new(kind, at);
    let initial = BUILT.body("seal_starts_again");
    let mut first = None;
    initial.walk_preorder(&mut |e| {
        if matches!(&e.kind, ExprKind::Global { name, .. } if name == "initial") {
            first = Some(e.clone());
        }
    });
    let tag = |of: Expr| Box::new(e(ExprKind::Field(Box::new(of), "_tag".into())));
    // the tags are equal in every state, whatever the states hold
    let tags = e(ExprKind::Binary(
        BinOp::Same,
        tag(e(ExprKind::Local("state".into()))),
        tag(first.expect("the first state")),
    ));
    let pair = || {
        let one = e(ExprKind::Lit(Lit::Int(1)));
        Box::new(e(ExprKind::Tuple(vec![one.clone(), one])))
    };
    // two objects, however equal
    let same = e(ExprKind::Binary(BinOp::Same, pair(), pair()));
    // a command that is another one where it runs
    let lie = changed(BUILT.body("audit").clone(), |e| {
        if let ExprKind::Con(con) = &mut e.kind {
            con.rep = Rep::Literal(EnumLit::String("Progress".into()));
        }
    });
    insta::assert_snapshot!(
        [
            refused("is_first", &tags),
            refused("pair_same", &same),
            refused("audit", &lie),
        ]
        .join("\n")
    );
}

#[test]
fn a_host_that_may_give_a_state_leaves_no_evidence() {
    let said = |ty: &str, more: &str| {
        let host = format!(
            "{UPLOAD}{KNOWN}{more}
other : {ty}
foreign pure other from inline \"() => null\"
"
        );
        match Built::new(&host).reach() {
            Ok(reach) => format!("{} states", reach.states),
            Err(why) => why,
        }
    };
    let holder = "\ntype Holder = Holder { run : Unit -> State }\n";
    for (ty, more) in [
        ("Unit -> State", ""),
        ("Unit -> List State", ""),
        ("Unit -> { run : Unit -> State }", ""),
        ("Unit -> Option (Unit -> State)", ""),
        ("{ on : State -> Unit } -> Unit", ""),
        ("a -> State", ""),
        ("Unit -> Holder", holder),
    ] {
        let why = said(ty, more);
        assert!(why.contains("may make another state"), "{ty}: {why}");
    }
    // the type says that it gives back only what it was given
    assert_eq!(said("a -> a", ""), "18 states");
}
