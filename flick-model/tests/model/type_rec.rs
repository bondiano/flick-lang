//! Recursive `type let`s in the model: each one `flick-core` keeps in the
//! recursion and vector fixtures is admitted by the model's independent
//! structural-descent check, and higher-order folds/maps over them reduce.

use std::path::Path as FsPath;
use std::rc::Rc;

use flick_model::run;
use flick_model::syntax::Path;
use flick_model::type_let::{Fun, admits, try_reduce};
use flick_model::types::Type;

#[test]
fn the_model_admits_the_recursion_flick_core_admits() {
    let fixture =
        FsPath::new(env!("CARGO_MANIFEST_DIR")).join("../tests/check/pass/types/type_rec.fl");
    let modules = run::compile(&fixture).expect("flick-core accepts the fixture");
    let decls = run::decls(&modules);
    for name in ["FoldLeft", "SymbolChars", "Nth", "Ray", "Map"] {
        let path = Path::new("App.TypeRec", name);
        let body = decls.type_lets.get(&path);
        assert!(body.is_some(), "the model keeps no body of `{name}`");
        assert!(admits(body.expect("kept"), &path));
    }
    // `Sums = Map (FoldLeft Add 0)` uses partial application of recursive functions.
    let sums_path = Path::new("App.TypeRec", "Sums");
    assert!(decls.type_lets.contains_key(&sums_path));
    let nil = Type::con("$index", "Nil");
    let cons = |h: Type, t: Type| Type::app(Type::app(Type::con("$index", "Cons"), h), t);
    let n = |v: i128| Type::con("$index", &v.to_string());
    let list = |xs: &[i128]| xs.iter().rev().fold(nil.clone(), |t, &x| cons(n(x), t));
    let matrix = cons(
        list(&[1, 2]),
        cons(list(&[]), cons(list(&[3, 4, 5]), nil.clone())),
    );
    let call = Type::Stuck(Fun::Named(sums_path), Rc::from([matrix]));
    assert_eq!(try_reduce(&decls, &call), Ok(list(&[3, 0, 12])));
}
