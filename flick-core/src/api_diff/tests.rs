use super::*;
use crate::source::SourceMap;
use crate::types::Effects;
use crate::types::ForeignBackendSpec;
use crate::types::Ownership;
use crate::types::{Atom, Elem};
use std::slice;

use crate::{resolve, syntax, types};

fn interface(text: &str) -> Interface {
    let mut sources = SourceMap::default();
    let file = sources.add("Lib.fl", text.to_owned());
    let parse = syntax::parse(text, file);
    let syntax = resolve::module_syntax(&parse.tree, text, file);
    let module = resolve::Module {
        name: "Lib",
        file,
        text,
        tree: &parse.tree,
        syntax: &syntax,
        generated: resolve::NO_GENERATED,
    };
    let builtin = |name: &str| types::builtins().iter().find(|i| i.module == name).cloned();
    let (mut interface, _) = resolve::resolve(&module, &builtin);
    let local = |n: &str| n == "Lib";
    let options = types::Options {
        local: &local,
        limits: types::Limits::default(),
        no_let_assert: false,
        thresholds: types::Thresholds::default(),
        watched: types::Watched::none(),
        stages_by_class: false,
        foreign_backend: ForeignBackendSpec::default_js(),
        validate_foreign_metadata: true,
        native_overrides: None,
        plugin_attributes: &[],
    };
    let _ = types::check(
        &module,
        &builtin,
        types::builtins(),
        options,
        &mut interface,
    );
    interface
}

#[test]
fn higher_order_signature_changes_are_public_api() {
    use crate::types::{ModuleRequirement as R, ModuleSignature as S};
    let signature = |binder: &str, input: &str| S::Parameterized {
        group_size: 1,
        binder: binder.into(),
        parameter: Box::new(S::Structure {
            requirements: vec![R::Value {
                name: "seed".into(),
                ty: Type::con("Prelude", input),
            }],
        }),
        result: Box::new(S::Structure {
            requirements: vec![R::Value {
                name: "answer".into(),
                ty: Type::con("Prelude", "Int"),
            }],
        }),
    };
    let old = Interface {
        module: "Lib.Make".into(),
        parameterized: Some(signature("K", "Int")),
        ..Interface::default()
    };
    let renamed = Interface {
        parameterized: Some(signature("Other", "Int")),
        ..old.clone()
    };
    assert!(diff(slice::from_ref(&old), &[renamed]).is_empty());
    let changed = Interface {
        parameterized: Some(signature("K", "String")),
        ..old.clone()
    };
    assert_eq!(bump(&diff(slice::from_ref(&old), &[changed])), Bump::Major);
}

#[test]
fn nested_static_members_are_public_api_but_template_bodies_are_not() {
    use crate::iface::ModuleTemplate;
    let child = interface("module Lib exposing (answer)\nanswer : Int\nlet answer = 42\n");
    let mut old = Interface {
        module: "Api".into(),
        ..Interface::default()
    };
    old.modules.insert("Child".into(), child);
    let mut changed = old.clone();
    changed
        .modules
        .get_mut("Child")
        .expect("child")
        .exports
        .clear();
    assert_eq!(bump(&diff(slice::from_ref(&old), &[changed])), Bump::Major);
    let mut implementation = old.clone();
    implementation.template = Some(ModuleTemplate {
        source: "implementation changes".into(),
        capture: None,
        materialized_body: None,
    });
    assert!(diff(&[old], &[implementation]).is_empty());
}

#[test]
fn private_static_artifacts_do_not_become_public_api() {
    let old = interface("module Lib exposing (answer)\nanswer : Int\nlet answer = 42\n");
    let mut private = old.clone();
    private.private = true;
    let mut changed = private.clone();
    changed.exports.clear();
    assert!(diff(slice::from_ref(&private), &[changed]).is_empty());
    assert_eq!(
        bump(&diff(slice::from_ref(&old), slice::from_ref(&private))),
        Bump::Major
    );
    assert_eq!(bump(&diff(&[private], &[old])), Bump::Minor);
}

#[test]
fn generated_members_are_compared_through_their_parent_view() {
    use crate::iface::StaticMember;
    let mut member = Interface {
        module: "Api.Hidden".into(),
        ..Interface::default()
    };
    member.member_of = Some(StaticMember {
        parent: "Api".into(),
        name: "Hidden".into(),
    });
    // A standalone implementation artifact is not another public module.
    assert!(diff(&[], &[member]).is_empty());
}

#[test]
fn canonical_service_atoms_follow_alpha_renaming() {
    use crate::types::{Binder, Kind};
    let scheme = |name: &str| Type::Forall {
        vars: vec![Binder {
            name: name.into(),
            kind: Kind::Service,
            ownership: Ownership::Unrestricted,
        }],
        constraints: Vec::new(),
        body: Box::new(Type::apps(
            Type::con("Prelude", "Eff"),
            [
                Type::Row(Row::closed(vec![(
                    Elem::Service(Atom::Var(name.into())),
                    Type::Var(name.into()),
                )])),
                Type::empty_row(),
                Type::con("Prelude", "Unit"),
            ],
        )),
    };
    assert_eq!(
        canonical_type(&scheme("first")),
        canonical_type(&scheme("second"))
    );
}

#[test]
fn the_two_forms_of_a_pure_arrow_are_one_canonical_type() {
    let arrow = |effects: Option<Effects>| {
        Type::fun(
            Type::con("Prelude", "Unit"),
            effects.map(Box::new),
            Type::con("Prelude", "Int"),
        )
    };
    let empty_rows = Effects::new(Type::empty_row(), Type::empty_row());
    assert_eq!(
        canonical_type(&arrow(Some(empty_rows))),
        canonical_type(&arrow(None))
    );
    // an open row is no pure arrow
    let open = Effects::new(Type::Var("r".into()), Type::empty_row());
    assert_ne!(
        canonical_type(&arrow(Some(open))),
        canonical_type(&arrow(None))
    );
}

#[test]
fn removed_and_changed_exports_are_major_added_ones_minor() {
    let old = interface(
        "module Lib exposing (..)\n\nf : Float -> Float\nlet f x = x\n\ng : Float\nlet g = 1\n",
    );
    let new = interface(
        "module Lib exposing (..)\n\nf : String -> String\nlet f x = x\n\nh : Float\nlet h = 2\n",
    );
    let changes = diff(slice::from_ref(&old), &[new]);
    assert_eq!(
        changes[0].changes,
        [
            Change::Changed {
                name: "value f".into(),
                was: "Float -> Float".into(),
                now: "String -> String".into(),
            },
            Change::Removed("value g".into()),
            Change::Added("value h".into()),
        ]
    );
    assert_eq!(bump(&changes), Bump::Major);
    let more = interface(
        "module Lib exposing (..)\n\nf : Float -> Float\nlet f x = x\n\ng : Float\nlet g = 1\n\nk : Float\nlet k = 3\n",
    );
    assert_eq!(bump(&diff(slice::from_ref(&old), &[more])), Bump::Minor);
    assert_eq!(
        bump(&diff(slice::from_ref(&old), slice::from_ref(&old))),
        Bump::Patch
    );
    assert_eq!(next_version("1.2.3", Bump::Major).as_deref(), Some("2.0.0"));
    assert_eq!(next_version("0.2.3", Bump::Major).as_deref(), Some("0.3.0"));
    assert_eq!(next_version("1.2.3", Bump::Patch).as_deref(), Some("1.2.4"));
}

#[test]
fn a_removed_instance_or_a_stronger_context_is_major() {
    let thing = "module Lib exposing (..)\n\ntype Thing = Thing\n\ntype Box a = Box a\n\n";
    let base = interface(&format!(
        "{thing}instance Show Thing =\n  let show _ = \"thing\"\n\ninstance Show (Box a) =\n  let show _ = \"box\"\n"
    ));
    let removed = interface(&format!(
        "{thing}instance Show (Box a) =\n  let show _ = \"box\"\n"
    ));
    let changes = diff(slice::from_ref(&base), &[removed]);
    assert_eq!(
        changes[0].changes,
        [Change::Removed("instance Show Thing".into())]
    );
    assert_eq!(bump(&changes), Bump::Major);
    assert_eq!(
        next_version("1.2.3", bump(&changes)).as_deref(),
        Some("2.0.0")
    );
    let stronger = interface(&format!(
        "{thing}instance Show Thing =\n  let show _ = \"thing\"\n\ninstance Show a => Show (Box a) =\n  let show (Box x) = show x\n"
    ));
    assert_eq!(
        bump(&diff(slice::from_ref(&base), slice::from_ref(&stronger))),
        Bump::Major
    );
    // the reverse takes a constraint away: importers lose nothing
    assert_eq!(
        bump(&diff(slice::from_ref(&stronger), slice::from_ref(&base))),
        Bump::Minor
    );
    // the same instances in another order are the same API
    let moved = interface(&format!(
        "{thing}instance Show (Box a) =\n  let show _ = \"box\"\n\ninstance Show Thing =\n  let show _ = \"thing\"\n"
    ));
    assert_eq!(bump(&diff(slice::from_ref(&base), &[moved])), Bump::Patch);
}

#[test]
fn a_renamed_type_variable_is_no_change() {
    let api = |a: &str, b: &str| {
        interface(&format!(
            "module Lib exposing (..)\n\nf : {a} -> {b} -> {a}\nlet f x _ = x\n\n\
             type Box {a} = Box {a}\n\ntype alias Pair {a} = ({a}, {a})\n\n\
             class Sized {a} =\n  size : {a} -> Float\n\n\
             instance Show (Box {a}) =\n  let show _ = \"box\"\n"
        ))
    };
    let old = api("a", "b");
    assert_eq!(diff(slice::from_ref(&old), &[api("item", "other")]), []);
    assert_eq!(
        diff(slice::from_ref(&old), &[api("b", "a")]),
        [],
        "names swapped"
    );
    let changes = diff(slice::from_ref(&old), &[api("a", "a")]);
    assert_eq!(
        changes[0].changes,
        [Change::Changed {
            name: "value f".into(),
            was: "forall a b. a -> b -> a".into(),
            now: "forall a. a -> a -> a".into(),
        }]
    );
}

#[test]
fn ported_review_signature_type_parameter_names_do_not_change_the_public_api() {
    use crate::types::{Kind, ModuleRequirement as R, ModuleSignature as S};
    let signature = |name: &str| {
        S::Parameterized {
            group_size: 1,
            binder: "K".into(),
            parameter: Box::new(S::Structure {
                requirements: vec![R::Type {
                    name: "Items".into(),
                    params: vec![Binder {
                        name: name.into(),
                        kind: Kind::Type,
                        ownership: Ownership::Unrestricted,
                    }],
                    manifest: Some(Type::app(
                        Type::con("Prelude", "List"),
                        Type::Var(name.into()),
                    )),
                    ownership: Ownership::Unrestricted,
                }],
            }),
            result: Box::new(S::Structure {
                requirements: vec![],
            }),
        }
        .interface("Lib")
    };
    assert!(diff(&[signature("a")], &[signature("item")]).is_empty());
}

#[test]
fn ported_review_structure_signature_offsets_do_not_change_the_public_api() {
    let source = "module Lib exposing (Outer)\ntype module Input =\n  type Key\ntype module Outer =\n  module Child : Input\n  value : Child.Key\n";
    let old = interface(source);
    let new = interface(&source.replace("  module Child", "\n  module Child"));
    assert!(diff(&[old], &[new]).is_empty());
}
#[test]
fn contract_parameters_and_inner_foralls_have_distinct_canonical_names() {
    let api = |first: &str, second: &str, inner: &str, input: &str| {
        interface(&format!(
            "module Lib exposing (Contract)\ntype module Contract =\n  type Items {first} {second} = forall {inner}. {input} -> {inner}\n"
        ))
    };
    let old = api("a", "b", "c", "b");
    assert!(diff(slice::from_ref(&old), &[api("x", "y", "z", "y")]).is_empty());
    let changes = diff(&[old], &[api("a", "b", "c", "c")]);
    assert_eq!(bump(&changes), Bump::Major, "{changes:?}");
}
#[test]
fn contract_parameter_row_labels_are_alpha_equivalent() {
    use crate::ir::tests::check_text;
    let api = |parameter: &str, error: &str| {
        check_text("Lib", &format!(
            "module Lib exposing (Contract, Oops(..), Other(..))\ntype error Oops\ntype error Other\ntype module Contract =\n  type Action {parameter} = Unit ->{{; {error}, {parameter}}} Unit\n"
        )).expect("error-row contract checks").1
    };
    let old = api("e", "Oops");
    let renamed = api("err", "Oops");
    assert!(diff(slice::from_ref(&old), &[renamed]).is_empty());
    assert_eq!(bump(&diff(&[old], &[api("err", "Other")])), Bump::Major);
}

#[test]
fn modules_exposed_as_qualifiers_are_public_api() {
    let old = interface("module Lib exposing (module List)\n\nimport List\n");
    assert_eq!(old.qualifiers, ["List"]);
    let new = interface("module Lib exposing (module String)\n\nimport String\n");
    let changes = diff(slice::from_ref(&old), slice::from_ref(&new));
    assert_eq!(
        changes[0].changes,
        [
            Change::Removed("exposing module List".into()),
            Change::Added("exposing module String".into()),
        ]
    );
    assert_eq!(bump(&changes), Bump::Major);
    let both = interface(
        "module Lib exposing (module List, module String)\n\nimport List\nimport String\n",
    );
    assert_eq!(bump(&diff(slice::from_ref(&old), &[both])), Bump::Minor);
}

#[test]
fn adding_or_removing_stores_on_a_native_type_is_a_major_api_change() {
    let without = interface(
        "module Lib exposing (Codec(..))\ntype Codec a = Codec (a -> String)\n  @native when js || go\n",
    );
    let with = interface(
        "module Lib exposing (Codec(..))\n@stores\ntype Codec a = Codec (a -> String)\n  @native when js || go\n",
    );
    assert!(diff(slice::from_ref(&with), slice::from_ref(&with)).is_empty());
    assert_eq!(
        bump(&diff(slice::from_ref(&without), slice::from_ref(&with))),
        Bump::Major
    );
    assert_eq!(bump(&diff(&[with], &[without])), Bump::Major);
}

#[test]
fn the_next_version_does_not_wrap() {
    assert_eq!(next_version("18446744073709551615.0.0", Bump::Major), None);
    assert_eq!(next_version("0.18446744073709551615.0", Bump::Major), None);
    assert_eq!(next_version("1.2.18446744073709551615", Bump::Patch), None);
}

#[cfg(not(slim))]
mod availability_tests {
    use super::*;
    use crate::types::{HostTagModel, NativeOverrideEnv};

    fn module(when: Option<&str>) -> Interface {
        Interface {
            module: "Lib".into(),
            when: when.map(str::to_owned),
            ..Interface::default()
        }
    }

    #[test]
    fn availability_is_compared_across_environments_in_both_directions() {
        let any = module(None);
        let js = module(Some("js"));
        let changes = diff(&[any], slice::from_ref(&js));
        assert_eq!(
            changes[0].changes,
            [Change::Changed {
                name: "availability".into(),
                was: "all environments".into(),
                now: "js".into(),
            }]
        );
        for (old, new, expected) in [
            ("js || go", "js", Bump::Major),
            ("js", "js || go", Bump::Minor),
            ("js", "js && !browser", Bump::Major),
            ("js", "go", Bump::Major),
            ("js || go", "go || js", Bump::Patch),
            ("js", "js && (rt || effect)", Bump::Patch),
            ("go && cgo", "cgo", Bump::Patch),
        ] {
            let changes = diff(&[module(Some(old))], &[module(Some(new))]);
            assert_eq!(bump(&changes), expected, "{old} -> {new}: {changes:?}");
        }
        assert_eq!(bump(&diff(&[js], &[module(None)])), Bump::Minor);
        assert!(diff(&[module(None)], &[module(Some("js || !js"))]).is_empty());
    }

    #[test]
    fn a_package_gate_and_a_module_gate_restrict_the_same_importers() {
        let interfaces = [module(Some("js || go"))];
        let old = PackageApi {
            interfaces: &interfaces,
            when: None,
            environment: Some(NativeOverrideEnv::default_js()),
        };
        let narrow = PackageApi {
            when: Some("js"),
            ..old
        };
        assert_eq!(bump(&diff_packages(old, narrow)), Bump::Major);
        assert_eq!(bump(&diff_packages(narrow, old)), Bump::Minor);
        let js = [module(Some("js"))];
        assert!(
            diff_packages(
                narrow,
                PackageApi {
                    interfaces: &js,
                    ..old
                }
            )
            .is_empty()
        );
    }

    #[test]
    fn comparison_honours_custom_hosts_and_does_not_assume_unknown_tags_are_false() {
        let mut env = NativeOverrideEnv::official_js();
        env.hosts.push(HostTagModel {
            name: "worker".into(),
            backend: "js".into(),
            requires: Some("rt".into()),
            tags: vec!["edge".into()],
        });
        env.vocabulary.extend(["worker".into(), "edge".into()]);
        let interfaces = [module(None)];
        let old = PackageApi {
            interfaces: &interfaces,
            when: Some("worker"),
            environment: Some(&env),
        };
        let same = PackageApi {
            when: Some("js && edge && rt"),
            ..old
        };
        assert!(diff_packages(old, same).is_empty());
        let lost = PackageApi {
            when: Some("worker && effect"),
            ..old
        };
        assert_eq!(bump(&diff_packages(old, lost)), Bump::Major);
        let unknown = PackageApi {
            environment: None,
            ..lost
        };
        assert_eq!(bump(&diff_packages(old, unknown)), Bump::Major);
        let incomplete = NativeOverrideEnv {
            validate_tags: false,
            ..env.clone()
        };
        let unresolved = PackageApi {
            environment: Some(&incomplete),
            ..same
        };
        assert_eq!(bump(&diff_packages(old, unresolved)), Bump::Major);
    }
}
