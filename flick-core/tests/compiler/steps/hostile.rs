//! Evidence from a plugin that means harm: IR that no source gives, changes
//! that hold only one at a time, and hosts that hide a state.

use std::sync::LazyLock;

use flick_core::ir::region::certified::Terms;
use flick_core::logic::rewrite::Rules;
use flick_core::source::{FileId, Span};
use flick_ir::{BinOp, EnumLit, Expr, ExprKind, IrType, ItemKind, Lit, Rep, TypeRef};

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
    let named = |name: &str| {
        TypeRef::new(IrType::Named {
            module: "Prelude".into(),
            name: name.into(),
            args: Vec::new(),
        })
    };
    let e = |kind: ExprKind, ty: TypeRef| {
        let mut made = Expr::new(kind, at);
        made.ty = Some(ty);
        made
    };
    let initial = BUILT.body("seal_starts_again");
    let mut first = None;
    initial.walk_preorder(&mut |e| {
        if matches!(&e.kind, ExprKind::Global { name, .. } if name == "initial") {
            first = Some(e.clone());
        }
    });
    let tag = |of: Expr| {
        let field = ExprKind::Field(Box::new(of), "_tag".into());
        Box::new(e(field, named("String")))
    };
    let compared = |one, other| e(ExprKind::Binary(BinOp::Same, one, other), named("Bool"));
    // the tags are equal in every state, whatever the states hold
    let state = first.expect("the first state");
    let local = ExprKind::Local("state".into());
    let tags = compared(
        tag(e(local, state.ty.clone().expect("its type"))),
        tag(state),
    );
    let pair = || {
        let one = e(ExprKind::Lit(Lit::Int(1)), named("Int"));
        let ty = TypeRef::new(IrType::Tuple(vec![named("Int"), named("Int")]));
        Box::new(e(ExprKind::Tuple(vec![one.clone(), one]), ty))
    };
    // two objects, however equal
    let same = compared(pair(), pair());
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

#[test]
fn the_steps_of_all_changes_share_one_limit_of_work() {
    let reach = BUILT.reach().expect("the states");
    let bodies = ["reported", "sealed"].map(|function| (function, BUILT.optimized(function)));
    let changes = bodies.each_ref().map(|(function, body)| (*function, body));
    let rules = Rules::new(Span::new(FileId::new(0), 0, 0));
    let within = |work, changes: &[(&str, &Expr)]| {
        let mut terms = Terms::of_build(&rules, "flick");
        terms.work = work;
        BUILT.check_for(&BUILT.offer_all(changes, &reach), &terms)
    };
    // the least that one change needs
    let (mut short, mut enough) = (0, Terms::of_build(&rules, "flick").work);
    while enough - short > 1 {
        let middle = u64::midpoint(short, enough);
        match within(middle, &changes[..1]) {
            Ok(_) => enough = middle,
            Err(why) => {
                assert!(why.contains("the work for all of them is done"), "{why}");
                short = middle;
            }
        }
    }
    let why = within(enough, &changes).expect_err("no work is left for the second");
    assert!(why.ends_with("is done at `App.Upload.sealed`"), "{why}");
    assert!(within(2 * enough, &changes).is_ok());
}
