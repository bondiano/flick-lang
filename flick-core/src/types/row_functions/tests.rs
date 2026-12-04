use super::*;
use crate::iface;
use crate::ir::tests::{check_text, check_text_with};
use crate::types::builtins;
use crate::types::ty::{Builtin, Fun};
use crate::types::unify::test_checker::with_checker;

#[test]
fn lookup_preserves_nested_record_capture_bounds() {
    with_checker(|checker| {
        let bounded = |ty, captures| Type::Bounded {
            ty: Box::new(ty),
            captures: Box::new(captures),
        };
        let outer = Type::Var("outer".to_owned());
        let inner = Type::Var("inner".to_owned());
        let field = Type::pure_fun(Type::lang(Lang::Unit), Type::lang(Lang::Unit));
        let row = Type::Record(Row::closed(vec![(Elem::named("callback"), field.clone())]));
        let lookup = Type::Index(Box::new(Index::Apply {
            fun: Fun::Builtin(Builtin::Row(Lang::RowLookup)),
            args: vec![
                Type::Symbol("callback".to_owned()),
                bounded(bounded(row, inner.clone()), outer.clone()),
            ],
        }));
        let result = checker.checked_index_head(&lookup);
        assert_eq!(
            result,
            Ok(Type::app(
                Type::lang(Lang::RowSome),
                bounded(field, Type::Union(Box::new(outer), Box::new(inner)))
            ))
        );
    });
}

#[test]
fn a_serialized_row_function_respects_private_opaque_aliases() {
    let (_, interface) = check_text(
        "App.Records",
        "module App.Records exposing (Public, Patch, Visible)
opaque type alias Hidden = { buried : Int }
type alias Public = Hidden
type alias Visible = { title : String }
type Patch : Type -> Type
type let Patch = Row.MapTypes Option
",
    )
    .expect("record provider checks");
    let bytes = iface::write(&interface).expect("serializable record provider");
    let mut modules = builtins().to_vec();
    modules.push(iface::read(bytes.as_bytes(), "App.Records").expect("valid provider interface"));
    check_text_with(
        "App.Open",
        r#"module App.Open exposing (example)
import App.Records as R
example : R.Patch R.Visible
let example = { title = Some "Title" }
"#,
        &modules,
    )
    .expect("transparent records retain their fields");
    let errors = check_text_with(
        "App.Closed",
        "module App.Closed exposing (Reflected)
import App.Records as R
type alias Reflected = R.Patch R.Public
",
        &modules,
    )
    .expect_err("private opaque record must stay nominal");
    assert!(
        errors
            .iter()
            .any(|d| d.message.contains("visible structural record")),
        "{errors:?}"
    );
}
