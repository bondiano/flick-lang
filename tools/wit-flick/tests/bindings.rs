use std::path::Path;

use flick_wit::{Direction, builtin, generate};
use wit_parser::{Resolve, WorldItem, WorldKey};

#[test]
fn emits_typed_imports_and_export_contract_in_the_correct_direction() {
    let mut resolve = Resolve::default();
    let pkg = resolve
        .push_str("bridge.wit", include_str!("fixtures/bridge.wit"))
        .expect("valid bridge fixture");
    let world = resolve
        .select_world(&[pkg], Some("bridge"))
        .expect("bridge world");
    let binding = generate(&resolve, world, "Bridge.Bindings").expect("generate bindings");
    let source = &binding.source;
    assert_eq!(source, include_str!("fixtures/bridge.fl.expected"));
    for expected in [
        "module Bridge.Bindings exposing (..)",
        "first_name : String",
        "type_ : Bytes.Bytes",
        "type Outcome = OutcomeNone | OutcomeGot Payload",
        "host_query : UInt32 ->{IO} Result String (List Outcome)",
        "foreign host_query from \"wit:fixture:bridge/host@1.2.3\" \"query\"",
        "mirror : Option Outcome -> Payload ->{r} Result Bytes.Bytes String",
    ] {
        assert!(source.contains(expected), "missing {expected}\n{source}");
    }
    assert!(
        binding
            .functions
            .iter()
            .any(|f| f.direction == Direction::Import
                && f.flick_name == "host_query"
                && f.interface.as_deref() == Some("fixture:bridge/host@1.2.3"))
    );
    assert!(
        binding
            .functions
            .iter()
            .any(|f| f.direction == Direction::Export
                && f.flick_name == "mirror"
                && f.interface.is_none())
    );
}

#[test]
fn generates_both_shipped_worlds() {
    for (name, module, fixture) in [
        (
            "plugin",
            "Plugin.Bindings",
            include_str!("../../../packages/plugin-sdk/src/Plugin/Bindings.fl"),
        ),
        (
            "backend",
            "Backend.Bindings",
            include_str!("../../../tests/backends/flick/src/Backend/Bindings.fl"),
        ),
    ] {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../../flick-{name}/wit"));
        let mut resolve = Resolve::default();
        let (package, _) = resolve.push_dir(path).expect("resolve the checked-in WIT");
        let world = resolve
            .select_world(&[package], Some(name))
            .expect("select world");
        let binding = generate(&resolve, world, module).expect("generate real world");
        assert_eq!(binding.source, fixture, "{module} must match its generator");
        assert!(binding.functions.iter().any(|f| f.interface.as_deref()
            == Some("flick:command/command@0.1.0")
            && f.direction == Direction::Export));
        if name == "plugin" {
            assert!(binding.source.contains("->{Fetch}"));
            assert!(
                binding
                    .source
                    .contains("compiler_parse_expr : UInt32 -> UInt32 -> Result")
            );
        } else {
            assert!(
                binding
                    .functions
                    .iter()
                    .any(|f| f.name == "generate" && f.direction == Direction::Export)
            );
        }
    }
}

#[test]
fn rejects_an_unsupported_resource_before_delivering_bindings() {
    let mut r = Resolve::default();
    let pkg = r.push_str("resource.wit", "package fixture:unsupported; interface store { resource handle; } world api { import store; }").expect("valid resource world");
    let world = r.select_world(&[pkg], Some("api")).expect("select world");
    let err =
        generate(&r, world, "Api").expect_err("no synchronous value representation for a resource");
    assert!(format!("{err:#}").contains("resource"));
    assert!(generate(&r, world, "bad.Module").is_err());
}

#[test]
fn aliases_and_wit_name_spelling_survive_binding_generation() {
    let mut r = Resolve::default();
    let pkg = r.push_str("alias.wit", "package fixture:alias; interface outer { type octet = u8; type buffer = list<octet>; enum stage { ready, done } record labels { id: u32, HTTP: u8, mixed-ID: string } } world api { use outer.{stage, buffer, labels}; export send: func(b: buffer, s: stage, l: labels); }").expect("valid alias world");
    let world = r.select_world(&[pkg], Some("api")).expect("select world");
    let b = generate(&r, world, "Api").expect("generate aliases");
    for expected in [
        "type alias Buffer = Bytes.Bytes",
        "id : UInt32",
        "http : UInt8",
        "mixed_id : String",
    ] {
        assert!(
            b.source.contains(expected),
            "missing {expected}: {}",
            b.source
        );
    }
    let WorldItem::Type { id, .. } = &r.worlds[world].imports[&WorldKey::Name("stage".into())]
    else {
        panic!("world imports the WIT type")
    };
    assert_eq!(b.names.constructor(*id, "ready"), Some("StageReady"));
}

#[test]
fn plugin_entry_exports_overrides_and_sdk_defaults() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../flick-plugin/wit");
    let mut resolve = Resolve::default();
    let (package, _) = resolve.push_dir(path).expect("shipped WIT");
    let world = resolve
        .select_world(&[package], Some("plugin"))
        .expect("plugin world");
    let entry = |hooks: &[String]| {
        flick_wit::plugin_entry(&resolve, world, "Sample.Main", "Sample.Hooks", hooks)
    };
    let source = entry(&["emit".to_owned()]).expect("override for emit");
    assert!(source.contains("let emit arg0 = Hooks.emit arg0"));
    assert!(source.contains(
        "@export \"flick:command/command@0.1.0#run\"\ncommand_run : CommandInvocation -> Result"
    ));
    let granted = entry(&["derive=ReadFile+Fetch".to_owned()]).expect("two service labels");
    assert!(granted.contains("Bytes.Bytes ->{ReadFile, Fetch}\n  Result (List Diagnostic) Arena"));
    assert!(granted.contains("let derive arg0 arg1 arg2 arg3 arg4 =\n"));
    assert!(granted.contains("Hooks.derive request"));
    assert!(source.contains("Defaults.derive request"));
    assert!(source.contains("Defaults.complete arg0 arg1 arg2 arg3"));
    assert!(entry(&["derive=Unknown".to_owned()]).is_err());
    assert!(entry(&["derive".to_owned(), "derive=ReadFile".to_owned()]).is_err());
    assert!(entry(&["oops".to_owned()]).is_err());
}

#[test]
fn regenerates_the_first_party_pairs_entry_with_its_actual_hooks() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../flick-plugin/wit");
    let mut resolve = Resolve::default();
    let (package, _) = resolve.push_dir(path).expect("shipped WIT");
    let world = resolve
        .select_world(&[package], Some("plugin"))
        .expect("plugin world");
    // All non-default hooks in the Rust Pairs guest, with the effects of the
    // Flick implementation. Listing them here catches an accidental fallback.
    let overrides = [
        "command_describe",
        "command_run",
        "command_resume",
        "command_templates",
        "command_scaffold",
        "transform",
        "emit",
        "load",
        "collect=ReadFile",
        "publish",
        "expand=ReadFile+Env+Fetch",
        "check",
        "check_calls",
        "derive",
    ]
    .map(str::to_owned);
    let entry = flick_wit::plugin_entry(&resolve, world, "Pairs.Entry", "Pairs.Hooks", &overrides)
        .expect("complete authoring entry point");
    assert_eq!(
        entry,
        include_str!("../../../tests/plugins/pairs/flick/src/Pairs/Entry.fl")
    );
}

#[test]
fn generates_class_hooks_and_the_complete_versioned_entry() {
    let (resolve, world) = builtin::world("plugin").expect("plugin WIT");
    let sdk = flick_wit::plugin_class(&resolve, world).expect("author class");
    assert_eq!(
        sdk,
        include_str!("../../../packages/plugin-sdk/src/Plugin/Author.fl")
    );
    let example = flick_wit::class_entry(&resolve, world, "Hello.Entry", "Hello.Guest", "")
        .expect("example entry");
    assert_eq!(
        example,
        include_str!("../../../packages/plugin-sdk/examples/hello/src/Hello/Entry.fl")
    );
    let validation =
        flick_wit::class_entry(&resolve, world, "Validation.Entry", "Validation.Guest", "")
            .expect("typed DSL entry");
    assert_eq!(
        validation,
        include_str!("../../../examples/typed-dsl/plugin/flick/src/Validation/Entry.fl")
    );
    assert!(sdk.contains("class CompilerPlugin p (r : ServiceRow) | p -> r ="));
    assert!(sdk.contains("let metadata _ arg0 = Defaults.metadata arg0"));
    assert!(sdk.contains("complete : Instance p r -> CompletionRequest ->{r} List Completion"));
    assert!(sdk.contains("hover : Instance p r -> HoverRequest ->{r} Option Hover"));
    assert!(
        sdk.contains("derive : Instance p r -> DeriveRequest ->{r} Result (List Diagnostic) Arena")
    );
    assert_eq!(sdk.matches(" = Defaults.").count(), 23);
    let entry = flick_wit::class_entry(
        &resolve,
        world,
        "Hello.Entry",
        "Hello.Guest",
        "ReadFile+Fetch",
    )
    .expect("class entry");
    assert_eq!(entry.matches("@export").count(), 23);
    assert!(entry.contains("let expand arg0 arg1 = Author.expand Guest.plugin arg0 arg1"));
    assert!(entry.contains("{ block = arg0; state = arg1; offset = arg2; member = arg3 }"));
    assert!(entry.contains("{ block = arg0; state = arg1; offset = arg2; facts = arg3 }"));
    assert!(entry.contains(
        "{ target = arg0; class_name = arg1; args = arg2; module_types = arg3; state = arg4 }"
    ));
    assert!(entry.contains("Author.derive Guest.plugin request"));
    assert!(entry.contains("@export \"flick:command/command@0.1.0#scaffold\""));
    assert!(entry.contains("->{ReadFile, Fetch}"));
    let (resolve, backend) = builtin::world("backend").expect("backend WIT");
    assert!(flick_wit::plugin_class(&resolve, backend).is_err());
    let mut resolve = Resolve::default();
    let pkg = resolve
        .push_str("old.wit", "package flick:plugin@0.5.0; world plugin {}")
        .expect("old world");
    let world = resolve
        .select_world(&[pkg], Some("plugin"))
        .expect("old world");
    assert!(flick_wit::class_entry(&resolve, world, "Hello.Entry", "Hello.Guest", "").is_err());
}
