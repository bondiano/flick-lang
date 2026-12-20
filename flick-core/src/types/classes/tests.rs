use crate::types::ForeignBackendSpec;
use std::collections::HashMap;

mod default_tests;
mod fd_coherence;
mod fd_resolution;
mod quantified_cache;
mod quantified_canonicalization;
mod quantified_compose;
mod quantified_fd;
mod quantified_fd_cases;
mod quantified_gadt;
mod quantified_structural;
mod quantified_superclasses;
mod variance;
mod variance_regressions;
mod via;

use super::Dict;
use crate::diagnostics::Diagnostic;
use crate::iface::{self, Interface};
use crate::resolve::{self, Module};
use crate::source::SourceMap;
use crate::syntax;
use crate::types::{Limits, Options, Thresholds, Watched, builtins, run as check_types};

/// Checks `modules` in order, each seeing the interfaces of those before;
/// returns the diagnostics and dictionaries of the last one.
fn check_all(modules: &[(&str, &str)]) -> (Vec<Diagnostic>, Vec<Dict>) {
    let mut done: HashMap<String, Interface> = HashMap::new();
    let mut last = (Vec::new(), Vec::new());
    for (index, (name, text)) in modules.iter().enumerate() {
        let mut sources = SourceMap::default();
        let file = sources.add(format!("{name}.fl"), *text);
        let parse = syntax::parse(text, file);
        let syntax = resolve::module_syntax(&parse.tree, text, file);
        let module = Module {
            name,
            file,
            text,
            tree: &parse.tree,
            syntax: &syntax,
            generated: resolve::NO_GENERATED,
        };
        let imported = |m: &str| {
            (done.get(m).cloned()).or_else(|| builtins().iter().find(|i| i.module == m).cloned())
        };
        let (mut interface, mut diagnostics) = resolve::resolve(&module, &imported);
        diagnostics.extend(parse.diagnostics);
        let local = |_: &str| true;
        let options = Options {
            local: &local,
            limits: Limits::default(),
            no_let_assert: false,
            thresholds: Thresholds::default(),
            watched: Watched::none(),
            stages_by_class: false,
            foreign_backend: ForeignBackendSpec::default_js(),
            validate_foreign_metadata: true,
            native_overrides: None,
            plugin_attributes: &[],
        };
        let (more, typing, evidence) =
            check_types(&module, &imported, builtins(), options, &mut interface);
        diagnostics.extend(more);
        diagnostics.retain(|d| !d.unnecessary());
        if index + 1 < modules.len() {
            assert!(diagnostics.is_empty(), "{name}: {diagnostics:?}");
            let encoded = iface::write(&interface).expect("publishable interface");
            let decoded = iface::read(encoded.as_bytes(), name).expect("interface round trip");
            assert_eq!(decoded, interface);
            done.insert((*name).to_owned(), decoded);
        }
        let unwrap = |d: Dict| -> Dict {
            let mut cur = d;
            while let Dict::Instance {
                name: ref n,
                ref args,
                ..
            } = cur
                && let Some(c) = typing.dict_coercions.iter().find(|c| c.name == *n)
            {
                cur = if c.context.len() == 1 && args.len() == 1 {
                    args[0].clone()
                } else {
                    c.source_dict.clone()
                };
            }
            cur
        };
        last = (
            diagnostics,
            evidence.into_iter().map(|(_, d)| unwrap(d)).collect(),
        );
    }
    last
}

const SHAPES: (&str, &str) = (
    "App.Shapes",
    "module App.Shapes exposing (Shape(..))\n\
     type Shape = Circle Float\n  deriving Eq, Show\n",
);

const PRETTY: (&str, &str) = (
    "App.Pretty",
    "module App.Pretty exposing (Pretty(..))\n\
     import App.Shapes exposing (Shape(..))\n\
     class Show a => Pretty a =\n  pretty : a -> String\n\
     instance Pretty Shape =\n  pretty : Shape -> String\n  let pretty s = show s\n",
);

const USES: &str = "texts : List String\n\
     let texts = [show (Circle 1), pretty (Circle 2), show [Circle 3]]\n";

#[test]
fn implicit_instances_survive_interfaces() {
    let conversions = (
        "App.Units",
        "module App.Units exposing (Meters(..), Feet(..))\n\
         import Std.Base exposing (Into(..))\n\
         type Meters = Meters Float\n\
         type Feet = Feet Float\n\
         @implicit\n\
         instance Into Meters Feet =\n  let into (Meters n) = Feet (n * 3.0)\n",
    );
    let main = (
        "App.Main",
        "module App.Main exposing (..)\n\
         import App.Units exposing (..)\n\
         feet : Feet\nlet feet = Meters 2.0\n",
    );
    let (diagnostics, _) = check_all(&[conversions, main]);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}

#[test]
fn explicit_class_dictionary_has_the_class_method_shape() {
    let src = "module App.Dict exposing (equality)\n\
               equality : Eq.Dict String\n\
               let equality = Eq.dictionary { eq = (==) }\n";
    let (diagnostics, _) = check_all(&[("App.Dict", src)]);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}

#[test]
fn explicit_superclass_dictionary_has_a_named_slot() {
    let src = "module App.Dict exposing (hashing)\n\
               hashing : Hash.Dict String\n\
               let hashing = Hash.dictionary { Eq = Eq.dictionary { eq = fun _ _ -> false }; hash = fun _ -> 0 }\n";
    let (diagnostics, _) = check_all(&[("App.Dict", src)]);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}

#[test]
fn explicit_superclass_dictionary_requires_its_superclass_slot() {
    let src = "module App.Dict exposing (hashing)\n\
               hashing : Hash.Dict String\n\
               let hashing = Hash.dictionary { hash = fun _ -> 0 }\n";
    let (diagnostics, _) = check_all(&[("App.Dict", src)]);
    assert!(
        diagnostics.iter().any(|d| d.message.contains("Eq")),
        "{diagnostics:?}"
    );
}

#[test]
fn instances_do_not_depend_on_the_order_or_form_of_imports() {
    let mains = [
        "module App.Main exposing (texts)\n\
         import App.Shapes exposing (Shape(..))\n\
         import App.Pretty exposing (Pretty(..))\n",
        "module App.Main exposing (texts)\n\
         import App.Pretty as P exposing (pretty)\n\
         import App.Shapes exposing (Circle)\n",
        // the instances of `App.Shapes` come through `App.Pretty` alone
        "module App.Main exposing (texts)\n\
         import App.Pretty exposing (..)\n\
         import App.Shapes as S exposing (Shape(..))\n",
    ];
    let results: Vec<_> = mains
        .iter()
        .map(|header| {
            let main = format!("{header}{USES}");
            check_all(&[SHAPES, PRETTY, ("App.Main", &main)])
        })
        .collect();
    let (diagnostics, dicts) = &results[0];
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(dicts.len(), 3, "{dicts:?}");
    assert!(
        matches!(&dicts[0], Dict::Instance { module, name, .. } if module == "App.Shapes" && name == "Show Shape")
    );
    for other in &results[1..] {
        assert_eq!(other, &results[0]);
    }
}

#[test]
fn an_instance_is_seen_through_the_modules_that_depend_on_it() {
    let middle = (
        "App.Middle",
        "module App.Middle exposing (Pretty(..))\nimport App.Pretty exposing (Pretty(..))\n",
    );
    let main = "module App.Main exposing (text)\n\
                import App.Middle exposing (Pretty(..))\n\
                text : String\nlet text = pretty 1\n";
    let (diagnostics, _) = check_all(&[SHAPES, PRETTY, middle, ("App.Main", main)]);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert!(
        diagnostics[0]
            .message
            .contains("no instance for `Pretty Int`"),
        "{diagnostics:?}"
    );
    assert!(
        diagnostics[0].message.contains("`Pretty Shape`"),
        "{diagnostics:?}"
    );
}
