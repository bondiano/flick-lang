//! A quantified constraint a GADT constructor holds reaches the portable IR
//! as one dictionary with its binders and premises, and survives validation
//! and both encodings.

use std::collections::BTreeSet;

use flick_ir::Program;

use super::lower_text;
use crate::ir::lang_items;
use crate::types;

const HELD: &str = "\
module App exposing (..)

type EqBox (f : Type -> Type) =
  | (forall a. Eq a => Eq (f a)) => EqBox (f Int) (f Int) : EqBox f

same : EqBox f -> Bool
let same b =
  match b with
  | EqBox x y -> x == y

lists : Bool
let lists = same (EqBox [] [])
";

fn program(module: flick_ir::Module) -> Program {
    Program {
        ir_version: flick_ir::VERSION.into(),
        compiler: String::new(),
        files: Vec::new(),
        modules: vec![module],
        lang: lang_items(),
    }
}

fn problems(program: &Program) -> Vec<String> {
    let builtin = |m: &str| types::builtins().iter().any(|b| b.module == m);
    let mut files = BTreeSet::new();
    program.modules[0].clone().each_span_mut(&mut |s| {
        files.insert(s.file);
    });
    flick_ir::validate(program, &builtin, &files)
}

#[test]
fn a_held_quantified_constraint_is_one_dictionary_with_its_binders() {
    let module = lower_text("App", HELD).expect("lowers");
    let ctor = &module
        .types
        .iter()
        .find(|t| t.name == "EqBox")
        .expect("EqBox")
        .constructors[0];
    let [held] = &ctor.constraints[..] else {
        panic!("{:?}", ctor.constraints)
    };
    assert_eq!(
        held.to_string(),
        "(forall a. (Prelude.Eq a) => Prelude.Eq (f a))"
    );
    let program = program(module);
    assert_eq!(problems(&program), Vec::<String>::new());
    assert_eq!(Program::from_json(&program.to_json()), Ok(program.clone()));
    assert_eq!(Program::from_cbor(&program.to_cbor()), Ok(program.clone()));
}

#[test]
fn validation_rejects_a_held_constraint_that_loses_its_binders() {
    let mut module = lower_text("App", HELD).expect("lowers");
    let ctor = &mut module
        .types
        .iter_mut()
        .find(|t| t.name == "EqBox")
        .expect("EqBox")
        .constructors[0];
    let quantified = ctor.constraints[0].quantified.as_mut().expect("quantified");
    quantified.vars.clear();
    let found = problems(&program(module));
    assert!(
        !found.is_empty()
            && found
                .iter()
                .all(|p| p.ends_with("unbound type variable `a`")),
        "{found:?}"
    );
    // a plain constraint never names variables the constructor does not bind
    let mut module = lower_text("App", HELD).expect("lowers");
    let ctor = &mut module
        .types
        .iter_mut()
        .find(|t| t.name == "EqBox")
        .expect("EqBox")
        .constructors[0];
    let quantified = ctor.constraints[0].quantified.as_mut().expect("quantified");
    quantified.vars.push("a".into());
    assert!(
        problems(&program(module))
            .iter()
            .any(|p| p.contains("repeats")),
        "a repeated binder must be reported"
    );
}
