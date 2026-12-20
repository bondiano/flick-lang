//! Unit tests for the official `flick/vm` C value-ABI table (`flick.c-ffi@0.1.0`),
//! `@c` type-form attributes (`"struct"`, `"pointer"`, `from`, `none`),
//! `FuncRef` callback validation vs rejected closures, and EN/RU Markdown rendering.

use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::resolve;
use crate::source::FileId;
use crate::syntax;
use crate::types::ffi::{DocLocale, ForeignBackendSpec, ValueAbiSpec, render_value_abi_markdown};
use crate::types::{self, Options, StaticContext, Watched};

fn check_vm(source: &str) -> Vec<Diagnostic> {
    let file = FileId::default();
    let parsed = syntax::parse(source, file);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let mod_syntax = resolve::module_syntax(&parsed.tree, source, file);
    let module = resolve::Module {
        name: "Probe",
        file,
        text: source,
        tree: &parsed.tree,
        syntax: &mod_syntax,
        generated: resolve::NO_GENERATED,
    };
    let builtins = types::builtins_of(false);
    let imported = |name: &str| builtins.iter().find(|i| i.module == name).cloned();
    let (mut interface, resolved) = resolve::resolve(&module, &imported);
    assert!(resolved.is_empty(), "{resolved:?}");
    let local = |name: &str| name == "Probe";
    let watched = Watched::default();
    let backend = ForeignBackendSpec::vm();
    let options = Options {
        local: &local,
        limits: types::Limits::default(),
        no_let_assert: false,
        thresholds: types::Thresholds::default(),
        watched: &watched,
        stages_by_class: false,
        foreign_backend: &backend,
        validate_foreign_metadata: true,
        native_overrides: None,
        plugin_attributes: &[],
    };
    let (diags, _) = types::check_typed_with_static_context(
        &module,
        &imported,
        builtins,
        options,
        &mut interface,
        StaticContext {
            skip_ir_types: true,
            ..StaticContext::default()
        },
    );
    diags
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .collect()
}

#[test]
fn vm_value_abi_admits_scalars_strings_bytes_handles_structs_pointers_and_func_refs() {
    let src = "\
module Probe exposing (add_i64, copy_str, view_bytes, make_buf, free_buf, step_pt, run_cb, raw_op)

import Bytes exposing (Bytes)

@c from \"./libtest.so\" \"buf_free\"
type Buf

@c \"pointer\"
type RawPtr

@c \"struct\"
type Point = Point Int64 Float

add_i64 : Int64 -> UInt32 -> Int8 -> Float32 -> Bool -> Int64
foreign pure add_i64 from \"./libtest.so\" \"add_i64\"

copy_str : Option String ->{IO} Option String
foreign copy_str from \"./libtest.so\" \"copy_str\"
  optional 0
  nullable

view_bytes : Bytes -> Int ->{IO} Int
foreign view_bytes from \"./libtest.so\" \"view_bytes\"

make_buf : Int ->{IO} Option Buf
foreign make_buf from \"./libtest.so\" \"make_buf\"
  nullable

free_buf : Buf ->{IO} Unit
foreign free_buf from \"./libtest.so\" \"free_buf\"
  owned 0

step_pt : Point -> Point
foreign pure step_pt from \"./libtest.so\" \"step_pt\"

run_cb : FuncRef (Int -> Float -> Int) -> Int ->{IO} Int
foreign run_cb from \"./libtest.so\" \"run_cb\"

raw_op : RawPtr ->{IO} RawPtr
foreign raw_op from \"./libtest.so\" \"raw_op\"
";
    let diags = check_vm(src);
    assert!(diags.is_empty(), "{diags:?}");
}

#[test]
fn vm_value_abi_refuses_closures_unmarked_adts_lists_and_bytes_out() {
    let closure_diags = check_vm(
        "module Probe exposing (f)\nf : (Int -> Int) ->{IO} Int\nforeign f from \"./libtest.so\" \"f\"\n",
    );
    assert!(
        closure_diags
            .iter()
            .any(|d| d.code == codes::F013 && d.message.contains("FuncRef")),
        "{closure_diags:?}"
    );

    let adt_diags = check_vm(
        "module Probe exposing (Point(..), f)\ntype Point = Point Int Float\nf : Point -> Point\nforeign pure f from \"./libtest.so\" \"f\"\n",
    );
    assert!(
        adt_diags
            .iter()
            .any(|d| d.code == codes::F013 && d.message.contains("@c \"struct\"")),
        "{adt_diags:?}"
    );

    let bytes_out = check_vm(
        "module Probe exposing (f)\nimport Bytes exposing (Bytes)\nf : Int ->{IO} Bytes\nforeign f from \"./libtest.so\" \"f\"\n",
    );
    assert!(
        bytes_out
            .iter()
            .any(|d| d.code == codes::F013 && d.message.contains("direction")),
        "{bytes_out:?}"
    );

    let func_ref_bytes_param = check_vm(
        "module Probe exposing (f)\nimport Bytes exposing (Bytes)\nf : FuncRef (Bytes -> Int) ->{IO} Int\nforeign f from \"./libtest.so\" \"f\"\n",
    );
    assert!(
        func_ref_bytes_param
            .iter()
            .any(|d| d.code == codes::F013 && d.message.contains("direction")),
        "{func_ref_bytes_param:?}"
    );
}

#[test]
fn c_attribute_validates_target_forms() {
    let bad_multi = check_vm(
        "module Probe exposing (Shape(..))\n@c \"struct\"\ntype Shape = Circle Float | Box Float Float\n",
    );
    assert!(
        bad_multi.iter().any(|d| d.code == codes::S014),
        "{bad_multi:?}"
    );

    let bad_struct_field =
        check_vm("module Probe exposing (Bad)\n@c \"struct\"\ntype Bad = Bad (List Int)\n");
    assert!(
        bad_struct_field.iter().any(|d| d.code == codes::F013),
        "{bad_struct_field:?}"
    );

    let bad_finalizer_on_adt = check_vm(
        "module Probe exposing (Foo(..))\n@c from \"./lib.so\" \"foo_free\"\ntype Foo = Foo Int\n",
    );
    assert!(
        bad_finalizer_on_adt.iter().any(|d| d.code == codes::S014),
        "{bad_finalizer_on_adt:?}"
    );

    let wit_import = check_vm(
        "module Probe exposing (parse_expr)\n\
         parse_expr : Int -> Result String Int\n\
         foreign pure parse_expr from \"wit:flick:plugin/compiler@0.6.0\" \"parse-expr\"\n",
    );
    assert!(wit_import.is_empty(), "{wit_import:?}");

    let host_imports = check_vm(
        "module Probe exposing (bonus, async_bonus, eff_bonus, pure_bonus, apply_turn)\n\
         type Tag = Tag String Int\n\
         bonus : { score : Int; points : Int } ->{IO} Int\n\
         foreign bonus from \"host\" \"bonus\"\n\
         async_bonus : List Int ->{Async} Tag\n\
         foreign async_bonus from \"host:game\" \"async_bonus\"\n\
         eff_bonus : (Int, String) ->{IO} Option Int\n\
         foreign effect eff_bonus from \"host:rules\" \"eff_bonus\"\n\
         pure_bonus : Int -> Int -> Int\n\
         foreign pure pure_bonus from \"host\" \"pure_bonus\"\n\
         apply_turn : { score : Int; points : Int } ->{IO} Int\n\
         let apply_turn turn = turn.score + turn.points + bonus turn\n",
    );
    assert!(host_imports.is_empty(), "{host_imports:?}");
}

#[test]
fn vm_value_abi_markdown_renders_en_and_ru() {
    let table = ValueAbiSpec::vm();
    let en = render_value_abi_markdown(&table, DocLocale::En);
    let ru = render_value_abi_markdown(&table, DocLocale::Ru);
    assert!(en.contains("`flick.c-ffi@0.1.0`"), "{en}");
    assert!(en.contains("`@c \"struct\"`"), "{en}");
    assert!(ru.contains("`flick.c-ffi@0.1.0`"), "{ru}");
    assert!(ru.contains("`@c \"struct\"`"), "{ru}");
}
