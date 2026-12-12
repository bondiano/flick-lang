use std::collections::BTreeMap;
use std::io::{self, ErrorKind};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use crate::project::Host;
use crate::repl::Session;
use crate::repl::tests::shown;
use crate::types::EvalBudget;

#[test]
#[allow(clippy::too_many_lines)]
fn kind_report_and_info_cover_polymorphic_type_lets_kinds_bounded_reductions_and_project_paths() {
    struct MemHost(BTreeMap<PathBuf, String>);
    impl Host for MemHost {
        fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
            self.0
                .get(path)
                .map(|t| t.as_bytes().to_vec())
                .ok_or_else(|| ErrorKind::NotFound.into())
        }
        fn display(&self, path: &Path) -> String {
            path.strip_prefix("/proj")
                .unwrap_or(path)
                .display()
                .to_string()
        }
    }

    let policy_src =
        "module App.Policy exposing (Missing(..), Timeout(..), WithoutMissing, ElemOrSelf, Spin)

type error Missing = Missing

type error Timeout = Timeout

type WithoutMissing : ErrorRow -> ErrorRow
type let WithoutMissing e = {; -Missing | e}

type ElemOrSelf : Type -> Type
type let ElemOrSelf t =
  match t with
  | List a -> a
  | other -> other

type Spin : Nat -> Nat
type let rec Spin n =
  match n with
  | 0 -> 0
  | Succ m -> 1 + Spin m
";
    let mut files = BTreeMap::new();
    files.insert(
        PathBuf::from("/proj/src/App/Policy.fl"),
        policy_src.to_owned(),
    );
    let mut session = Session::with_host(Arc::new(MemHost(files)), "vm");
    session
        .load_file(Path::new("/proj/src/App/Policy.fl"))
        .unwrap_or_else(|d| panic!("load_file failed: {}", shown(&d)));
    session
        .enter("import List")
        .unwrap_or_else(|d| panic!("import List failed: {}", shown(&d)));

    // 1. Non-reducible `:k` stays unchanged.
    assert_eq!(
        session.kind_report("Option").expect(":k Option"),
        "Type -> Type"
    );
    assert_eq!(
        session.kind_report("List Int").expect(":k List Int"),
        "Type"
    );

    // 2. Polymorphic `type let` preserves `forall` kind scheme.
    assert_eq!(
        session.kind_report("List.Map").expect(":k List.Map"),
        "forall k l. (k -> l) -> List k -> List l"
    );

    // 3. `Decl::Kind` (`Row.Truth`) and built-in kinds (`Nat`).
    assert_eq!(
        session.kind_report("Row.Truth").expect(":k Row.Truth"),
        "kind Truth = Yes | No"
    );
    assert_eq!(session.kind_report("Nat").expect(":k Nat"), "kind Nat");

    // 4. Interactive bounded reduction in `:k`: computed row, blocked scrutinee, and exhausted budget.
    let computed = session
        .kind_report("WithoutMissing {; Missing, Timeout}")
        .expect(":k WithoutMissing");
    assert_eq!(computed, "ErrorRow\n  = {; Timeout}");

    let blocked = session
        .kind_report("ElemOrSelf a")
        .expect(":k ElemOrSelf a");
    assert!(
        blocked.starts_with("Type") && blocked.contains("blocked on `a`"),
        "{blocked}"
    );

    let exhausted = session
        .kind_report_with_budget("Spin 40", EvalBudget::with_steps_depth(8, 50))
        .expect(":k Spin 40 tight budget");
    assert!(
        exhausted.starts_with("Nat") && exhausted.contains("exceeded interactive budget (8 steps"),
        "{exhausted}"
    );

    // 5. `:i` shows `type let` body, `kind` members, and real project file path before builtin fallback.
    let wm_info = session
        .info_of("WithoutMissing")
        .expect(":i WithoutMissing");
    assert!(
        wm_info.contains("type let WithoutMissing : ErrorRow -> ErrorRow"),
        "{wm_info}"
    );
    assert!(
        wm_info.contains("type let WithoutMissing e = {; -Missing | e}"),
        "{wm_info}"
    );
    assert!(
        wm_info.contains("defined at src/App/Policy.fl:"),
        "expected real project path in `:i`, got:\n{wm_info}"
    );
    assert!(!wm_info.contains("packages/core/src"), "{wm_info}");

    let truth_info = session.info_of("Row.Truth").expect(":i Row.Truth");
    assert!(
        truth_info.contains("kind")
            && truth_info.contains("Yes : Truth")
            && truth_info.contains("No : Truth"),
        "{truth_info}"
    );
}
