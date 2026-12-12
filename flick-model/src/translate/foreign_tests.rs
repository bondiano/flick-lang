use crate::eval::{Machine, Outcome, Program};
use crate::syntax::{Path, Term};
use flick_core::ir::{Adapter, Binding, Foreign, ForeignMode};

#[test]
fn unsupported_foreign_waits_for_dictionaries_and_host_arguments_only() {
    for mode in [
        ForeignMode::Pure,
        ForeignMode::Sync,
        ForeignMode::Async,
        ForeignMode::Effect,
    ] {
        for (stages, arity, dicts) in [
            (vec![], 0, 0),
            (vec![true], 0, 0),
            (vec![false, true], 1, 1),
        ] {
            let foreign = Foreign {
                name: "$raw_source".to_owned(),
                source_name: Some("source".to_owned()),
                mode,
                binding: Binding::Module {
                    from: "./unknown.mjs".to_owned(),
                    name: "hostExport".to_owned(),
                },
                stages,
                type_params: Vec::new(),
                dicts,
                arity,
                ty: None,
                adapter: Adapter::default(),
                catch: None,
            };
            let mut term = super::foreign(Path::new("Probe", "$raw_source"), &foreign);
            let program = Program::default();
            let arguments = foreign.dicts + foreign.taken();
            for _ in 0..arguments {
                assert!(matches!(
                    Machine::new(&program, 100).run(term.clone()),
                    Outcome::Value(Term::Lam(..))
                ));
                term = Term::app(term, Term::unit());
            }
            assert!(
                matches!(Machine::new(&program, 100).run(term), Outcome::Stuck(message) if message == "no native for `source` (./unknown.mjs hostExport)")
            );
        }
    }
}

#[test]
fn derived_instance_without_ir_methods_falls_back_to_derive_methods() {
    use std::rc::Rc;

    use flick_core::ir::{Item, ItemKind};
    use flick_core::source::{FileId, Span};
    use flick_core::types::{Constructor, InstanceInfo, Rep};

    use crate::syntax::Lit;

    let con = Constructor {
        module: "App.Main".to_owned(),
        ty: "Flag".to_owned(),
        name: "Flag".to_owned(),
        arity: 0,
        rep: Rep::Tagged,
        dicts: 0,
        fields: Vec::new(),
        type_args: Vec::new(),
    };
    let info = InstanceInfo {
        module: "App.Main".to_owned(),
        name: "Show Flag".to_owned(),
        class: ("Classes".to_owned(), "Show".to_owned()),
        span: (0, 0),
        context: Vec::new(),
        supers: Vec::new(),
        derived: Some((Vec::new(), Some(vec![con.clone()]))),
        defaults: Vec::new(),
        generic: None,
        enumerates: None,
    };
    let mut program = Program::default();
    super::Tr::new("App.Main").item(
        &Item {
            kind: ItemKind::Instance {
                info: Box::new(info),
                methods: Vec::new(),
            },
            span: Span::new(FileId::new(0), 0, 0),
        },
        &mut program,
    );
    let dict_path = super::instance("App.Main", "Show Flag");
    assert!(program.derived.contains(&dict_path));
    let call = Term::app(
        Term::Field(Rc::new(Term::Global(dict_path)), "show".into()),
        Term::konst_con(super::expr::con(&con)),
    );
    assert!(matches!(
        Machine::new(&program, 100).run(call),
        Outcome::Value(Term::Lit(Lit::String(text))) if &*text == "Flag"
    ));
}
