use std::mem::size_of;

use crate::diagnostics::{Diagnostic, codes};
use crate::resolve::{self, Module};
use crate::source::SourceMap;
use crate::syntax;
use crate::types::{
    ForeignBackendSpec, Limits, Options, Row, Thresholds, Type, Watched, builtins,
    check as check_module,
};

fn check(text: &str) -> Vec<Diagnostic> {
    let mut sources = SourceMap::default();
    let file = sources.add("Probe.fl", text);
    let parse = syntax::parse(text, file);
    assert!(
        parse.diagnostics.is_empty(),
        "parse errors: {:?}",
        parse.diagnostics
    );
    let syntax = resolve::module_syntax(&parse.tree, text, file);
    let module = Module {
        name: "Probe",
        file,
        text,
        tree: &parse.tree,
        syntax: &syntax,
        generated: resolve::NO_GENERATED,
    };
    let imported = |m: &str| builtins().iter().find(|i| i.module == m).cloned();
    let (mut interface, mut diagnostics) = resolve::resolve(&module, &imported);
    let local = |name: &str| name == "Probe";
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
    diagnostics.extend(check_module(
        &module,
        &imported,
        builtins(),
        options,
        &mut interface,
    ));
    diagnostics.retain(|d| !d.unnecessary());
    diagnostics
}

#[test]
fn row_optional_does_not_grow_type_enum() {
    assert!(
        size_of::<Row>() <= 48,
        "Row grew to {} bytes",
        size_of::<Row>()
    );
    assert!(
        size_of::<Type>() <= 56,
        "Type grew to {} bytes",
        size_of::<Type>()
    );
}

#[test]
fn optional_record_fields_synthesize_none_and_enforce_option_types() {
    let valid = r#"module Probe exposing (..)

type alias Opts = {
  a : Int
  b? : String
}

type alias AllOpt = {
  slug? : String
  tag? : String
}

omitted : Opts
let omitted = { a = 1 }

explicit_some : Opts
let explicit_some = { a = 1; b = Some "x" }

explicit_none : Opts
let explicit_none = { a = 1; b = None }

empty_all_opt : AllOpt
let empty_all_opt = {}

branch_empty : Bool -> AllOpt
let branch_empty cond = if cond then {} else { slug = Some "a" }

read_b : Opts -> Option String
let read_b r = r.b

read_accessor : Opts -> Option String
let read_accessor = .b

to_required : Opts -> { a : Int; b : Option String }
let to_required r = r

from_required : { a : Int; b : Option String } -> Opts
let from_required r = r

open_read : { a : Int; b? : String | r } -> Option String
let open_read x = x.b

call_open : Option String
let call_open = open_read { a = 1; b = Some "hi"; extra = true }

spread_fills : Opts
let spread_fills = { ...{ a = 1 } }
"#;
    let diags = check(valid);
    assert!(diags.is_empty(), "{diags:?}");

    // Missing required field `a` is rejected.
    let missing_req = r#"module Probe exposing (bad)
type alias Opts = { a : Int; b? : String }
bad : Opts
let bad = { b = Some "x" }
"#;
    let missing_diags = check(missing_req);
    assert!(
        missing_diags.iter().any(|d| d.code == codes::T003),
        "{missing_diags:?}"
    );

    // Unboxed value `b = "x"` is rejected (explicit values stay `Option String`).
    let unboxed = r#"module Probe exposing (bad)
type alias Opts = { a : Int; b? : String }
bad : Opts
let bad = { a = 1; b = "x" }
"#;
    let unboxed_diags = check(unboxed);
    assert!(
        unboxed_diags.iter().any(|d| d.code == codes::T003),
        "{unboxed_diags:?}"
    );

    // Non-optional `Option String` field cannot be omitted.
    let req_opt = r"module Probe exposing (bad)
type alias Req = { a : Int; b : Option String }
bad : Req
let bad = { a = 1 }
";
    let req_diags = check(req_opt);
    assert!(
        req_diags.iter().any(|d| d.code == codes::T003),
        "{req_diags:?}"
    );
}

#[test]
fn optional_record_fields_work_with_record_and_row_primitives() {
    let src = r#"module Probe exposing (..)

import Record
import Row
import Symbol

type alias Opts = { a : Int; b? : String }

get_b : Record.HasField "b" r (Option String) => r -> Option String
let get_b = Record.get (Record.label : Record.Label "b") _

has_field_use : Option String
let has_field_use = get_b ({ a = 1 } : Opts)

merge_overlay : Record.Overlay a b out => a -> b -> out
let merge_overlay x y = { ...x; ...y }

overlay_use : Opts
let overlay_use = merge_overlay { a = 1 } ({} : { b? : String })

type LabelsOf : List Symbol
type let LabelsOf = Row.Labels Opts

type Mapped : Type
type let Mapped = Row.MapTypes List Opts

mapped_val : Mapped
let mapped_val = { a = [1]; b = [Some "x"] }

type Prefixed : Type
type let Prefixed = Row.RenameKeys (Symbol.Append "p_") Opts

prefixed_omitted : Prefixed
let prefixed_omitted = { p_a = 1 }

type OnlyOpt : Type
type let OnlyOpt = Row.FilterKeys (fun k -> match k with | "b" -> Row.Yes | _ -> Row.No) Opts

only_opt_empty : OnlyOpt
let only_opt_empty = {}
"#;
    let diags = check(src);
    assert!(diags.is_empty(), "{diags:?}");
}
