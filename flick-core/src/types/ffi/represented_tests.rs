//! A `type` with `@native when <cond>`: the backend's own where the condition
//! holds, its constructors elsewhere, which only covering bodies may name.

use std::slice;

use flick_ir::ItemKind;

use crate::diagnostics::{Code, Diagnostic, Severity, codes};
use crate::iface::{self, Interface, Namespace};
use crate::ir;
use crate::resolve;
use crate::source::FileId;
use crate::syntax;
use crate::types::ffi::ForeignBackendSpec;
use crate::types::{self, NativeOverrideEnv, Options, StaticContext, Watched};

const BOX: &str = "\
module Probe exposing (Box, make, value)

type Box a =
  | Box a
  @native when js || go

make : a -> Box a
let make x = Box x
  @native \"./box.mjs\" \"make\" when js || go

value : Box a -> a
let value b =
  match b with
  | Box x -> x
  @native \"./box.mjs\" \"value\" when js || go
";

/// An environment of `tags`, by the official vocabulary.
fn env(tags: &[&str]) -> NativeOverrideEnv {
    let mut env = NativeOverrideEnv::default_js().clone();
    env.vocabulary.extend(tags.iter().map(|t| (*t).to_owned()));
    env.active_tags = Some(tags.iter().map(|t| (*t).to_owned()).collect());
    env.active_backend_id = None;
    env
}

fn backend() -> ForeignBackendSpec {
    ForeignBackendSpec {
        backend_id: "test/plain".into(),
        adapters: Vec::new(),
        type_form_attributes: Vec::new(),
        value_abi: None,
    }
}

/// The diagnostics of `source` and its IR, as `env` checks it.
fn check(source: &str, env: &NativeOverrideEnv) -> (Vec<Diagnostic>, Vec<ItemKind>) {
    let (diags, items, _) = checked(source, env);
    (diags, items)
}

/// The diagnostics, the IR and the typing of `source`, as `env` checks it.
fn checked(
    source: &str,
    env: &NativeOverrideEnv,
) -> (Vec<Diagnostic>, Vec<ItemKind>, types::Typing) {
    let backend = backend();
    let file = FileId::default();
    let parsed = syntax::parse(source, file);
    let mod_syntax = resolve::module_syntax(&parsed.tree, source, file);
    let module = resolve::Module {
        name: "Probe",
        file,
        text: source,
        tree: &parsed.tree,
        syntax: &mod_syntax,
        generated: resolve::NO_GENERATED,
    };
    let builtins = types::builtins();
    let lookup = |name: &str| builtins.iter().find(|i| i.module == name).cloned();
    let (mut iface, mut diags) = resolve::resolve(&module, &lookup);
    diags.extend(parsed.diagnostics);
    let local = |name: &str| name == "Probe";
    let (checked, typing) = types::check_typed_with_static_context(
        &module,
        &lookup,
        builtins,
        Options {
            local: &local,
            limits: types::Limits::default(),
            no_let_assert: false,
            thresholds: types::Thresholds::default(),
            watched: Watched::none(),
            stages_by_class: false,
            foreign_backend: &backend,
            validate_foreign_metadata: true,
            native_overrides: Some(env),
            plugin_attributes: &[],
        },
        &mut iface,
        StaticContext {
            skip_ir_types: true,
            ..StaticContext::default()
        },
    );
    diags.extend(checked);
    let errors = diags.iter().any(|d| d.severity == Severity::Error);
    let items = if errors {
        Vec::new()
    } else {
        let lowered = ir::lower(&module, &typing).expect("lowered");
        lowered.items.into_iter().map(|i| i.kind).collect()
    };
    (diags, items, typing)
}

fn constructors(items: &[ItemKind]) -> Vec<String> {
    (items.iter())
        .filter_map(|k| match k {
            ItemKind::Constructor(c) => Some(c.name.clone()),
            _ => None,
        })
        .collect()
}

fn coded(diags: &[Diagnostic], code: Code) -> usize {
    diags.iter().filter(|d| d.code == code).count()
}

#[test]
fn a_native_type_has_constructors_only_where_its_condition_fails() {
    let (diags, js) = check(BOX, &env(&["js", "rt", "node"]));
    assert!(
        diags.iter().all(|d| d.severity != Severity::Error),
        "{diags:#?}"
    );
    assert_eq!(constructors(&js), Vec::<String>::new());
    let (diags, lua) = check(BOX, &env(&["lua", "love"]));
    assert!(
        diags.iter().all(|d| d.severity != Severity::Error),
        "{diags:#?}"
    );
    assert_eq!(constructors(&lua), vec!["Box".to_owned()]);
}

#[test]
fn a_constructor_outside_a_covering_body_is_refused() {
    let source = format!(
        "{BOX}
bad : a -> Box a
let bad x = Box x

partly : a -> Box a
let partly x = Box x
  @native \"./box.mjs\" \"make\" when js
"
    );
    let (diags, _) = check(&source, &env(&["lua"]));
    assert_eq!(coded(&diags, codes::F017), 2, "{diags:#?}");
}

#[test]
fn a_pure_override_does_not_cover_the_general_body_or_vice_versa() {
    for (general, pure) in [
        (None, "js || go"),
        (Some("js"), "go"),
        (Some("js || go"), "js"),
    ] {
        let general = general.map_or_else(String::new, |cond| {
            format!(
                "  @native \"./box.mjs\" \"build\" when {cond}\n    arity 2\n    retention call\n"
            )
        });
        let source = format!(
            r#"{BOX}
build : (a ->{{r; e}} b) -> a ->{{r; e}} Box b
let build f x = Box (f x)
{general}  @native pure "./box.mjs" "buildPure" when {pure}
    arity 2
    retention call
"#
        );
        let (diags, _) = check(&source, &env(&["js", "rt", "node"]));
        assert_eq!(coded(&diags, codes::F017), 1, "{source}\n{diags:#?}");
    }
}

#[test]
fn a_native_type_derives_nothing() {
    let source = BOX.replace("  | Box a\n", "  | Box a\n  deriving Eq\n");
    let (diags, _) = check(&source, &env(&["lua"]));
    assert_eq!(coded(&diags, codes::F017), 1, "{diags:#?}");
}

#[test]
fn a_native_type_without_constructors_is_refused() {
    let source = "module Probe exposing (Handle)\n\ntype Handle\n  @native when js\n";
    let (diags, _) = check(source, &env(&["js", "rt", "node"]));
    assert_eq!(coded(&diags, codes::F016), 1, "{diags:#?}");
}

/// Where the type is the backend's own, its values cross a binding as an
/// opaque type's do: `make`'s result is not copied, its argument is.
#[test]
fn a_native_type_crosses_a_binding_uncopied() {
    let (_, _, typing) = checked(BOX, &env(&["js", "rt", "node"]));
    let make = (typing.native_overrides.iter())
        .map(|(_, info)| &info.info.adapter.copies)
        .find(|copies| copies.args.len() == 1)
        .expect("make's clause");
    assert_eq!((make.args.clone(), make.result), (vec![true], false));
}

/// A collection whose representation keeps a function: typing reads it as
/// the type without constructors it is on JS.
const COLL: &str = "\
module Probe exposing (Coll, Wit, remap, union)

import Std.Base exposing (Semigroup(..))

type Wit a = Wit (a -> Bool)
  @native when js || go

type Coll a v = Coll (Wit a) (List v)
  @native when js || go

remap : Coll a v -> Coll a b
let remap c =
  match c with
  | Coll w _ -> Coll w []
  @native \"./coll.mjs\" \"remap\" when js || go

union : Coll a v -> Coll a v -> Coll a v
let union l r =
  match (l, r) with
  | (Coll w xs, Coll _ ys) -> Coll w (xs ++ ys)
  @native \"./coll.mjs\" \"union\" when js || go

instance Semigroup (Coll a v) =
  let combine left right = union left right
";

/// The body that stands for a binding moves what the representation holds
/// between type arguments: G4 holds it, as the binding, to the regions it
/// keeps. A user of the type reads it with no hidden row, so `combine`
/// passes a `Coll` through as an opaque value.
#[test]
fn typing_reads_a_native_type_as_opaque_and_trusts_its_bodies() {
    for tags in [&["lua"][..], &["js", "rt", "node"]] {
        let (diags, _) = check(COLL, &env(tags));
        assert!(
            diags.iter().all(|d| d.severity != Severity::Error),
            "{tags:?}: {diags:#?}"
        );
    }
}

/// The same data without `@native` has hidden storage: `combine` is held to
/// the bound of its result, which the hidden row of `union`'s does not fit.
#[test]
fn a_type_that_is_not_native_keeps_its_hidden_storage() {
    let source = COLL
        .replace("  @native when js || go\n", "")
        .replace("  @native \"./coll.mjs\" \"remap\" when js || go\n", "")
        .replace("  @native \"./coll.mjs\" \"union\" when js || go\n", "");
    let (diags, _) = check(&source, &env(&["lua"]));
    let combine = u32::try_from(source.find("union left right").expect("combine")).expect("u32");
    assert!(
        (diags.iter()).any(|d| d.code == codes::G001 && d.span.is_some_and(|s| s.start == combine)),
        "{diags:#?}"
    );
}

/// The representation of a native type is its package's: a covering body
/// of another package may not forge a witness with it.
#[test]
fn a_native_type_of_another_package_keeps_its_constructors() {
    let source = "\
module Probe exposing (forged)

import EqHash

forged : EqHash.EqHash EqHash.Canonical Int
let forged = EqHash.Witness (fun _ _ -> true) (fun _ -> 0)
  @native \"./forge.mjs\" \"forged\" when js || go || vm
";
    let (diags, _) = check(source, &env(&["lua"]));
    let refused: Vec<_> = (diags.iter())
        .filter(|d| d.code == codes::F017 && d.message.contains("another package"))
        .collect();
    assert_eq!(refused.len(), 1, "{diags:#?}");
}

#[test]
fn chunk_constructors_are_private_to_std() {
    let source = "\
module Probe exposing (forged)

import Chunk.Core

forged : Chunk.Core.Chunk Int
let forged =
  match Chunk.Core.empty with
  | Chunk.Core.ChunkTree t -> Chunk.Core.ChunkTree t
  @native \"./forge.mjs\" \"forged\" when js || go || vm
";
    let (diags, _) = check(source, &env(&["lua"]));
    let refused: Vec<_> = (diags.iter())
        .filter(|d| d.code == codes::F017 && d.message.contains("another package"))
        .collect();
    assert_eq!(refused.len(), 2, "{diags:#?}");
}

/// Checks `source` as module `name` with extra imported `interfaces`, returning
/// its diagnostics, lowered items, typing, and checked interface.
fn checked_module(
    name: &str,
    source: &str,
    extra: &[Interface],
    env: &NativeOverrideEnv,
) -> (Vec<Diagnostic>, Vec<ItemKind>, types::Typing, Interface) {
    let backend = backend();
    let file = FileId::default();
    let parsed = syntax::parse(source, file);
    let mod_syntax = resolve::module_syntax(&parsed.tree, source, file);
    let module = resolve::Module {
        name,
        file,
        text: source,
        tree: &parsed.tree,
        syntax: &mod_syntax,
        generated: resolve::NO_GENERATED,
    };
    let builtins = types::builtins();
    let lookup = |m: &str| {
        extra
            .iter()
            .find(|i| i.module == m)
            .or_else(|| builtins.iter().find(|i| i.module == m))
            .cloned()
    };
    let (mut iface, mut diags) = resolve::resolve(&module, &lookup);
    diags.extend(parsed.diagnostics);
    let local = |m: &str| m == name || extra.iter().any(|i| i.module == m);
    let (checked, typing) = types::check_typed_with_static_context(
        &module,
        &lookup,
        builtins,
        Options {
            local: &local,
            limits: types::Limits::default(),
            no_let_assert: false,
            thresholds: types::Thresholds::default(),
            watched: Watched::none(),
            stages_by_class: false,
            foreign_backend: &backend,
            validate_foreign_metadata: true,
            native_overrides: Some(env),
            plugin_attributes: &[],
        },
        &mut iface,
        StaticContext {
            skip_ir_types: true,
            ..StaticContext::default()
        },
    );
    diags.extend(checked);
    let errors = diags.iter().any(|d| d.severity == Severity::Error);
    let items = if errors {
        Vec::new()
    } else {
        let lowered = ir::lower(&module, &typing).expect("lowered");
        lowered.items.into_iter().map(|i| i.kind).collect()
    };
    (diags, items, typing, iface)
}

const STORED_CODEC_HEADER: &str = "\
import File exposing (Path, FileSystem, OpenError, ReadError)

@stores
type Codec a = Codec (a ->{Async, FileSystem; ReadError} String)
  @native when js || go

make : (a ->{Async, FileSystem; ReadError} String)^c -> Codec a
let make f = Codec f
  @native \"./codec.mjs\" \"make\" when js || go
    retention call

run : Codec a -> a ->{Async, FileSystem; ReadError} String
let run c x =
  match c with
  | Codec f -> f x
  @native \"./codec.mjs\" \"run\" when js || go
";

fn has_elided_hidden_row(scheme: &types::Type) -> bool {
    let mut found = false;
    scheme.visit(&mut |ty| {
        if matches!(
            ty,
            types::Type::Captured {
                elided: types::Elided(true),
                ..
            }
        ) {
            found = true;
        }
    });
    found
}

#[test]
fn stores_on_native_type_gives_hidden_storage_on_every_target() {
    let ok_source = format!(
        "module Probe exposing (Codec, make, run, pass_codec, inside)\n\n{STORED_CODEC_HEADER}\n\
         pass_codec : Codec a -> Unit -> Codec a\n\
         let pass_codec c () = c\n\n\
         inside : Path ->{{Async, FileSystem; OpenError, ReadError}} String\n\
         let inside path = scope {{\n\
           let file = File.open_scoped path\n\
           let c = make (fun () -> File.read_all file)\n\
           run c ()\n\
         }}\n"
    );
    let leak_source = format!(
        "module Probe exposing (Codec, make, run, leaked)\n\n{STORED_CODEC_HEADER}\n\
         leaked : Path ->{{Async, FileSystem; OpenError}} Codec Unit\n\
         let leaked path = scope {{\n\
           let file = File.open_scoped path\n\
           make (fun () -> File.read_all file)\n\
         }}\n"
    );

    for tags in [&["js", "rt", "node"][..], &["lua", "love"]] {
        let env = env(tags);
        let (diags, _, _, iface) = checked_module("Probe", &ok_source, &[], &env);
        assert!(
            diags.iter().all(|d| d.severity != Severity::Error),
            "{tags:?}: {diags:#?}"
        );
        let pass_scheme = iface
            .find(Namespace::Value, "pass_codec")
            .and_then(|e| e.scheme.as_ref())
            .expect("pass_codec exported scheme");
        assert!(
            has_elided_hidden_row(pass_scheme),
            "{tags:?}: bare user signature must read the hidden row: {pass_scheme:#?}"
        );

        let (leak_diags, _, _, _) = checked_module("Probe", &leak_source, &[], &env);
        assert_eq!(
            coded(&leak_diags, codes::G001),
            1,
            "{tags:?}: escaping scope must fail with FLICK-G001: {leak_diags:#?}"
        );
    }
}

#[test]
fn stores_on_native_type_preserves_hidden_storage_across_module_imports() {
    let consumer_ok = "\
module Consumer exposing (pass_codec, inside)

import File exposing (Path, FileSystem, OpenError, ReadError)
import Provider exposing (Codec, make, run)

pass_codec : Codec a -> Unit -> Codec a
let pass_codec c () = c

inside : Path ->{Async, FileSystem; OpenError, ReadError} String
let inside path = scope {
  let file = File.open_scoped path
  let c = make (fun () -> File.read_all file)
  run c ()
}
";
    let consumer_leak = "\
module Consumer exposing (leaked)

import File exposing (Path, FileSystem, OpenError, ReadError)
import Provider exposing (Codec, make)

leaked : Path ->{Async, FileSystem; OpenError} Codec Unit
let leaked path = scope {
  let file = File.open_scoped path
  make (fun () -> File.read_all file)
}
";

    for exposing in ["Codec, make, run", "Codec(..), make, run"] {
        let provider_source =
            format!("module Provider exposing ({exposing})\n\n{STORED_CODEC_HEADER}");
        for tags in [&["js", "rt", "node"][..], &["lua", "love"]] {
            let env = env(tags);
            let (p_diags, _, _, provider_iface) =
                checked_module("Provider", &provider_source, &[], &env);
            assert!(
                p_diags.iter().all(|d| d.severity != Severity::Error),
                "{exposing} / {tags:?}: {p_diags:#?}"
            );
            // Round-trip through JSON to match real `.iface` imports.
            let json = iface::write(&provider_iface).expect("provider iface serializes");
            let imported =
                iface::read(json.as_bytes(), "Provider").expect("provider iface deserializes");

            let (ok_diags, _, _, consumer_iface) =
                checked_module("Consumer", consumer_ok, slice::from_ref(&imported), &env);
            assert!(
                ok_diags.iter().all(|d| d.severity != Severity::Error),
                "{exposing} / {tags:?}: {ok_diags:#?}"
            );
            let pass_scheme = consumer_iface
                .find(Namespace::Value, "pass_codec")
                .and_then(|e| e.scheme.as_ref())
                .expect("consumer pass_codec scheme");
            assert!(
                has_elided_hidden_row(pass_scheme),
                "{exposing} / {tags:?}: imported bare signature must read hidden row: {pass_scheme:#?}"
            );

            let (leak_diags, _, _, _) =
                checked_module("Consumer", consumer_leak, slice::from_ref(&imported), &env);
            assert_eq!(
                coded(&leak_diags, codes::G001),
                1,
                "{exposing} / {tags:?}: imported escaping scope must fail with FLICK-G001: {leak_diags:#?}"
            );
        }
    }
}

#[test]
fn stores_on_non_native_adt_is_still_rejected() {
    let source = "\
module Probe exposing (T(..))

@stores
type T = T Int
";
    let (diags, _) = check(source, &env(&["js", "rt", "node"]));
    assert_eq!(coded(&diags, codes::S014), 1, "{diags:#?}");
}
