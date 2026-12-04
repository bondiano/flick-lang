//! Recursive `type let`s in the model: each one flick-core keeps in the
//! recursion fixture, the model's own check admits too, so its calls reduce
//! in the model.

use std::path::Path as FsPath;

use flick_model::run;
use flick_model::syntax::Path;
use flick_model::type_let::admits;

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
}
