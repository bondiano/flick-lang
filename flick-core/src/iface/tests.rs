use super::*;
use crate::resolve::{self, Module};
use crate::source::SourceMap;
use crate::types::Elided;
use crate::types::ForeignBackendSpec;
use crate::{syntax, types};

#[test]
fn persistent_templates_follow_the_artifact_capability() {
    let interface = Interface {
        module: "App.Factory".into(),
        template: Some(ModuleTemplate {
            source: "module App.Factory(K : App.Contracts.Empty) : App.Contracts.Empty\n".into(),
            capture: None,
            materialized_body: None,
        }),
        ..Interface::default()
    };
    let serialized = serde_json::to_value(&interface).expect("interface serializes");
    let persistent = cfg!(feature = "native-project");
    assert_eq!(serialized.get("template").is_some(), persistent);
    let restored: Interface = serde_json::from_value(serialized).expect("interface reads");
    if persistent {
        assert_eq!(restored.template, interface.template);
    } else {
        assert!(restored.template.is_none());
    }
}

fn interface_of(text: &str) -> Interface {
    let mut sources = SourceMap::default();
    let file = sources.add("t.fl", text);
    let parse = syntax::parse(text, file);
    let syntax = resolve::module_syntax(&parse.tree, text, file);
    let module = Module {
        name: "App.Shapes",
        file,
        text,
        tree: &parse.tree,
        syntax: &syntax,
        generated: resolve::NO_GENERATED,
    };
    let (mut interface, mut diagnostics) = resolve::resolve(&module, &|_| None);
    let local = |name: &str| name == "App.Shapes";
    let options = crate::types::Options {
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
    diagnostics.extend(types::check(
        &module,
        &|_| None,
        types::builtins(),
        options,
        &mut interface,
    ));
    diagnostics.retain(|d| !d.unnecessary());
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    interface
}

#[test]
fn private_visibility_round_trips_and_changes_fingerprint() {
    let public = interface_of("module App.Shapes exposing (answer)\nlet answer = 42\n");
    let private = interface_of("private module App.Shapes exposing (answer)\nlet answer = 42\n");
    assert!(!public.private);
    assert!(private.private);
    assert_ne!(
        fingerprint(&public).expect("publishable interface"),
        fingerprint(&private).expect("publishable interface")
    );
    assert_eq!(
        read(
            write(&private).expect("publishable interface").as_bytes(),
            "App.Shapes"
        ),
        Ok(private)
    );
}

#[test]
fn exposed_modules_round_trip_and_change_fingerprint() {
    let plain = interface_of("module App.Shapes exposing (answer)\nlet answer = 42\n");
    let exposing = interface_of(
        "module App.Shapes exposing (answer, module List)\nimport List\nlet answer = 42\n",
    );
    assert_eq!(exposing.qualifiers, ["List"]);
    let json = write(&exposing).expect("publishable interface");
    let encoded: serde_json::Value = serde_json::from_str(&json).expect("valid JSON");
    assert_eq!(encoded["qualifiers"], serde_json::json!(["List"]));
    assert_eq!(read(json.as_bytes(), "App.Shapes"), Ok(exposing.clone()));
    assert_ne!(
        fingerprint(&plain).expect("publishable interface"),
        fingerprint(&exposing).expect("publishable interface")
    );
}

#[test]
fn the_package_of_a_module_round_trips_and_changes_fingerprint() {
    let own = interface_of("module App.Shapes exposing (answer)\nlet answer = 42\n");
    let packaged = Interface {
        package: Some("std".to_owned()),
        ..own.clone()
    };
    let json = write(&packaged).expect("publishable interface");
    let encoded: serde_json::Value = serde_json::from_str(&json).expect("valid JSON");
    assert_eq!(encoded["package"], serde_json::json!("std"));
    // a module of the project or a built-in one names no package
    let plain: serde_json::Value =
        serde_json::from_str(&write(&own).expect("publishable interface")).expect("valid JSON");
    assert!(plain.get("package").is_none(), "{plain}");
    assert_eq!(read(json.as_bytes(), "App.Shapes"), Ok(packaged.clone()));
    assert_ne!(
        fingerprint(&own).expect("publishable interface"),
        fingerprint(&packaged).expect("publishable interface")
    );
}

#[test]
fn schema_is_pinned_and_round_trips() {
    let interface = interface_of(
        "module App.Shapes exposing (Shape(..), Id, Size, Mode(..), Show(..), Collection(..), area, now, Pair, Clock, NotFound(..), Box, wrap, later)\n\
         type Shape = Circle Float | Square Float\n  deriving Eq\n\
         opaque type Id = Id String\n\
         type alias Size = Float\n\
         kind Mode = Small | Big\n\
         class Show a =\n  show : a -> String\n\
         class Eq a => Collection c a | c -> a =\n  empty : c\n\
         instance Show Shape =\n  show : Shape -> String\n  let show s = \"shape\"\n\
         area : Shape -> Float\nlet area s = 0\n\
         now : Unit ->{IO} Float\nforeign now from global \"Date.now\"\n\
         type Pair\n\
         service Clock =\n  tick : Unit ->{} Float\n\
         type error NotFound = NotFound String\n\
         type alias Box (f : Type -> Type) a = { value : f a; size : Size }\n\
         wrap : f a -> Box f a\nlet wrap value = { value = value; size = 1 }\n\
         /// A thunk of `h`.\n\
         later : forall s. Handle s -> (Unit -> Handle s)^{s}\nlet later h = fun () -> h\n\
         type Handle (s : Region)\n",
    );
    let json = write(&interface).expect("publishable interface");
    insta::assert_snapshot!(json);
    let back = read(json.as_bytes(), "App.Shapes").expect("valid");
    assert_eq!(write(&back).expect("publishable interface"), json);
}

#[test]
fn capture_qualification_kind_round_trips() {
    // whether the checker read the qualifier into a signature is kept too
    for value in [false, true] {
        let mut interface = interface_of("module App.Shapes exposing (answer)\nlet answer = 42\n");
        let scheme = &mut interface.exports[0].scheme;
        *scheme = Some(Type::Captured {
            ty: Box::new(scheme.take().expect("answer has a type")),
            captures: Box::new(Type::empty_row()),
            value,
            elided: Elided(value),
        });
        let json = write(&interface).expect("publishable interface");
        let encoded: serde_json::Value = serde_json::from_str(&json).expect("valid JSON");
        assert_eq!(encoded["exports"][0]["type"]["captured"]["value"], value);
        let elided = &encoded["exports"][0]["type"]["captured"]["elided"];
        assert_eq!(elided.as_bool().unwrap_or(false), value);
        assert_eq!(
            read(json.as_bytes(), "App.Shapes").expect("valid interface"),
            interface
        );
    }
}

#[test]
fn rejects_other_versions_and_modules() {
    let json = write(&Interface {
        module: "A".into(),
        ..Interface::default()
    })
    .expect("publishable interface");
    assert!(
        read(json.as_bytes(), "B")
            .expect_err("rejected")
            .contains("describes `A`")
    );
    let current = format!("\"iface-version\": {IFACE_VERSION}");
    let previous = json.replace(
        &current,
        &format!("\"iface-version\": {}", IFACE_VERSION - 1),
    );
    assert!(
        read(previous.as_bytes(), "A")
            .expect_err("previous interface version is incompatible")
            .contains(&format!("`iface-version` {}", IFACE_VERSION - 1))
    );
    let older = json.replace(&current, "\"iface-version\": 24");
    assert!(
        read(older.as_bytes(), "A")
            .expect_err("old owner-execution contract is incompatible")
            .contains("`iface-version` 24")
    );
    let future = json.replace(&current, "\"iface-version\": 99");
    assert!(
        read(future.as_bytes(), "A")
            .expect_err("rejected")
            .contains("`iface-version` 99")
    );
    let other = json.replace(
        &format!("\"compiler\": \"{}\"", crate::VERSION),
        "\"compiler\": \"9.9.9\"",
    );
    assert!(
        read(other.as_bytes(), "A")
            .expect_err("rejected")
            .contains("flick 9.9.9")
    );
    assert!(read(b"{", "A").is_err());
}

#[test]
fn rejects_schema_incompatible_future_and_legacy_versions_by_version() {
    let future_unknown_form = format!(
        r#"{{
  "iface-version": {},
  "compiler": "{}",
  "module": "A",
  "exports": [{{
    "module": "A",
    "namespace": "type",
    "name": "FutureClass",
    "decl": "class",
    "definition": {{
      "kind": "constraint",
      "form": "future-quantified-form"
    }}
  }}]
}}"#,
        IFACE_VERSION + 1,
        crate::VERSION
    );
    let err = read(future_unknown_form.as_bytes(), "A")
        .expect_err("future schema with unknown form must fail by version");
    assert!(
        err.contains(&format!("`iface-version` {}", IFACE_VERSION + 1)),
        "expected version mismatch error, got: {err}"
    );

    let legacy_missing_fields = r#"{
  "iface-version": 51,
  "compiler": "0.2.0",
  "module": "A",
  "exports": [{
    "module": "A",
    "namespace": "type",
    "name": "Legacy",
    "decl": "class",
    "definition": { "legacy-removed-shape": true }
  }]
}"#;
    let legacy_err = read(legacy_missing_fields.as_bytes(), "A")
        .expect_err("legacy v51 with incompatible body must fail by version");
    assert!(
        legacy_err.contains("`iface-version` 51"),
        "expected version mismatch error, got: {legacy_err}"
    );
}

#[test]
fn ownership_metadata_round_trips_in_iface_v47() {
    use crate::types::{Form, ModuleRequirement, Ownership};
    let interface = interface_of(
        "module App.Shapes exposing (Ticket(..), Lease(..), Inspect(..), ResourceCap, id_linear, drop_affine)\n\
         linear type Ticket = Ticket Int\n\
         affine type Lease = Lease Int\n\
         class Inspect (linear a) =\n  tag : a -> String\n\
         type module ResourceCap =\n  linear type Handle\n  affine type Badge\n\
         id_linear : forall (linear a). a -> a\nlet id_linear x = x\n\
         drop_affine : forall (affine a). a -> Unit\nlet drop_affine _ = ()\n",
    );
    let json = write(&interface).expect("publishable interface");
    let back = read(json.as_bytes(), "App.Shapes").expect("valid v47 interface");
    assert_eq!(back, interface);
    let ticket = back
        .find(Namespace::Type, "Ticket")
        .and_then(|e| e.definition.as_ref())
        .expect("Ticket definition");
    assert_eq!(ticket.ownership, Ownership::Linear);
    let lease = back
        .find(Namespace::Type, "Lease")
        .and_then(|e| e.definition.as_ref())
        .expect("Lease definition");
    assert_eq!(lease.ownership, Ownership::Affine);
    let inspect = back
        .find(Namespace::Type, "Inspect")
        .and_then(|e| e.definition.as_ref())
        .expect("Inspect definition");
    assert!(matches!(
        &inspect.form,
        Form::Class { param_ownership, .. }
            if param_ownership == &[Ownership::Linear]
    ));
    let cap = back
        .find(Namespace::Type, "ResourceCap")
        .and_then(|e| e.definition.as_ref())
        .expect("ResourceCap definition");
    assert!(matches!(
        &cap.form,
        Form::ModuleContract { requirements }
            if requirements.iter().any(|r| matches!(
                r,
                ModuleRequirement::Type { name, ownership, .. }
                    if name == "Handle" && *ownership == Ownership::Linear
            )) && requirements.iter().any(|r| matches!(
                r,
                ModuleRequirement::Type { name, ownership, .. }
                    if name == "Badge" && *ownership == Ownership::Affine
            ))
    ));
    let id_scheme = back
        .find(Namespace::Value, "id_linear")
        .and_then(|e| e.scheme.as_ref())
        .expect("id_linear scheme");
    assert!(matches!(
        id_scheme,
        Type::Forall { vars, .. } if vars.len() == 1 && vars[0].ownership == Ownership::Linear
    ));
    let drop_scheme = back
        .find(Namespace::Value, "drop_affine")
        .and_then(|e| e.scheme.as_ref())
        .expect("drop_affine scheme");
    assert!(matches!(
        drop_scheme,
        Type::Forall { vars, .. } if vars.len() == 1 && vars[0].ownership == Ownership::Affine
    ));
}

#[test]
fn native_stores_round_trips_without_hidden_field_collision() {
    use crate::types::Form;
    for exposing in ["Codec", "Codec(..)"] {
        let src = format!(
            "module App.Shapes exposing ({exposing})\n\
             @stores\n\
             type Codec a = Codec (a -> String)\n  @native when js || go\n"
        );
        let interface = interface_of(&src);
        let json = write(&interface).expect("publishable interface");
        let encoded: serde_json::Value = serde_json::from_str(&json).expect("valid JSON");
        let def_json = &encoded["exports"][0]["definition"];
        assert_eq!(def_json["native"], "js || go", "{exposing}: {def_json}");
        assert_eq!(def_json["stores"], true, "{exposing}: {def_json}");
        let back = read(json.as_bytes(), "App.Shapes").expect("valid v51 interface");
        assert_eq!(back, interface);
        let def = back
            .find(Namespace::Type, "Codec")
            .and_then(|e| e.definition.as_ref())
            .expect("Codec definition");
        assert!(def.stores);
        assert!(matches!(def.typing(), Form::Nominal { hidden: true, .. }));
    }
}

#[test]
fn published_memory_requirements_round_trip_and_change_the_fingerprint() {
    use flick_ir::{MemoryEvidence, MemoryProperty, StorageOp, StorageOwner};
    let mut interface = interface_of("module App.Shapes exposing (answer)\nlet answer = 42\n");
    let op = StorageOp::ArrayLoad {
        owner: StorageOwner::Local("s".into()),
    };
    let mut request = MemoryEvidence::access(&op).expect("a range");
    request.required.push(MemoryProperty::Alignment(32));
    let before = fingerprint(&interface).expect("initial fingerprint");
    interface.abi = Some(Abi {
        values: vec![Summary {
            name: "answer".into(),
            memory: vec![request],
            ownership: None,
            stages: String::new(),
            dicts: 0,
            partial: false,
            inline: None,
            optimize: None,
        }],
        ..Abi::default()
    });
    let wire = write(&interface).expect("publish");
    assert_ne!(
        before,
        fingerprint(&interface).expect("fingerprint with memory")
    );
    assert_eq!(read(wire.as_bytes(), "App.Shapes"), Ok(interface.clone()));
    let value = &mut interface.abi.as_mut().expect("ABI").values[0];
    value.memory[0].version += 1;
    let stale = write(&interface).expect("serialize stale fixture");
    assert!(
        read(stale.as_bytes(), "App.Shapes")
            .expect_err("unknown evidence version")
            .contains("invalid memory requirement")
    );
}

#[test]
fn published_ownership_summary_round_trips_changes_fingerprint_and_rejects_stale_version() {
    use flick_ir::{
        OWNERSHIP_EVIDENCE_VERSION, OwnershipSummary, ParamOwnership, ParamRetention,
        ResultOwnership,
    };
    let mut interface =
        interface_of("module App.Shapes exposing (id)\nid : a -> a\nlet id x = x\n");
    let before = fingerprint(&interface).expect("initial fingerprint");
    let summary = OwnershipSummary {
        version: OWNERSHIP_EVIDENCE_VERSION,
        params: vec![ParamOwnership {
            non_duplicable: false,
            retention: ParamRetention::ConsumedNoRetain,
            exclusive_subobjects: Vec::new(),
            read_loan_fields: Vec::new(),
        }],
        result: ResultOwnership::PassthroughParam(0),
        required_capabilities: Vec::new(),
    };
    interface.abi = Some(Abi {
        values: vec![Summary {
            name: "id".into(),
            memory: Vec::new(),
            ownership: Some(summary),
            stages: ".".into(),
            dicts: 0,
            partial: false,
            inline: None,
            optimize: None,
        }],
        ..Abi::default()
    });
    let with_move = fingerprint(&interface).expect("fingerprint with ownership");
    assert_ne!(before, with_move);
    let wire = write(&interface).expect("publish");
    assert_eq!(read(wire.as_bytes(), "App.Shapes"), Ok(interface.clone()));

    interface.abi.as_mut().expect("ABI").values[0]
        .ownership
        .as_mut()
        .expect("ownership")
        .params[0]
        .retention = ParamRetention::RetainedOrShared;
    let with_retain = fingerprint(&interface).expect("fingerprint after retention edit");
    assert_ne!(with_move, with_retain);

    interface.abi.as_mut().expect("ABI").values[0]
        .ownership
        .as_mut()
        .expect("ownership")
        .version += 1;
    let stale = write(&interface).expect("serialize stale fixture");
    assert!(
        read(stale.as_bytes(), "App.Shapes")
            .expect_err("stale ownership version")
            .contains("invalid ownership summary")
    );
}

#[test]
fn optional_record_fields_round_trip_and_change_fingerprint() {
    let required = interface_of(
        "module App.Shapes exposing (Filter)\ntype alias Filter = { a : Int; b : Option String }\n",
    );
    let optional = interface_of(
        "module App.Shapes exposing (Filter)\ntype alias Filter = { a : Int; b? : String }\n",
    );
    assert_ne!(
        fingerprint(&required).expect("required"),
        fingerprint(&optional).expect("optional")
    );
    let wire = write(&optional).expect("publishable");
    assert_eq!(read(wire.as_bytes(), "App.Shapes"), Ok(optional));
}

#[test]
fn named_parameters_round_trip_without_changing_fingerprint() {
    let unnamed = interface_of(
        "module App.Shapes exposing (contains)\ncontains : String -> String -> Bool\nlet contains a b = a == b\n",
    );
    let named_a = interface_of(
        "module App.Shapes exposing (contains)\ncontains : (needle : String) -> (haystack : String) -> Bool\nlet contains a b = a == b\n",
    );
    let named_b = interface_of(
        "module App.Shapes exposing (contains)\ncontains : (sub : String) -> (text : String) -> Bool\nlet contains a b = a == b\n",
    );
    let fp_unnamed = fingerprint(&unnamed).expect("unnamed fp");
    assert_eq!(fingerprint(&named_a).expect("named_a fp"), fp_unnamed);
    assert_eq!(fingerprint(&named_b).expect("named_b fp"), fp_unnamed);

    let wire = write(&named_a).expect("publish named");
    assert!(wire.contains("\"param_name\": \"needle\""), "{wire}");
    let decoded = read(wire.as_bytes(), "App.Shapes").expect("decode named");
    let scheme = decoded
        .find(Namespace::Value, "contains")
        .and_then(|e| e.scheme.as_ref())
        .expect("contains scheme");
    assert_eq!(
        types::show_signature(scheme),
        "(needle : String) -> (haystack : String) -> Bool"
    );
}
