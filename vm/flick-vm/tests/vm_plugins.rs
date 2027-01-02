//! VM plugins end to end: the pinned fixture component on every tier, link
//! checks, pass safety, hot intrinsics in native regions and the sandbox.
#![cfg(feature = "vm-plugins")]

mod vm_plugins_support;

use std::fs;
use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::Ordering;

use flick_backend::{
    BackendId, Descriptor as BackendDescriptor, Environment, Mode, Profile, VersionRange,
    validate_value_abi,
};
use flick_core::ir::memory::{CField, CStructField, CStructForm, CStructLayout};
use flick_vm::engine::DisasmScope;
use flick_vm::engine::{self, native};
use flick_vm::image::{BundledVmPlugin, build_static_image, load_image_plugins};
use flick_vm::plugins::{ComponentPin, PluginError, Plugins, WasmtimePlugin, value_abi};
use flick_vm::sandbox::{Capability, CapabilitySet, SandboxConfig};
use flick_vm::session::VmSession;
use vm_plugins_support::{
    EXPECTED_PREPARED, EXPECTED_REFERENCE, Native, Tier, component, fixture_pass, link, lower_app,
    lower_fixture, run, run_in, wasmtime_fixture,
};

#[test]
fn the_fixture_changes_results_on_each_tier() {
    let lowered = lower_fixture();
    // each run links its own instance, whose counter starts afresh
    let session = || link(wasmtime_fixture(), &lowered).expect("the fixture links");
    // Reference prepares no bytecode, so the pass does not run there
    assert_eq!(
        run(Tier::Reference, &lowered, &session()).as_deref(),
        Ok(EXPECTED_REFERENCE)
    );
    assert_eq!(
        run(Tier::Engine, &lowered, &session()).as_deref(),
        Ok(EXPECTED_PREPARED)
    );
    assert_eq!(
        run(Tier::EngineNative, &lowered, &session()).as_deref(),
        Ok(EXPECTED_PREPARED)
    );
}

#[test]
fn calls_in_one_session_reach_one_instance() {
    let lowered = lower_fixture();
    let plugins = link(wasmtime_fixture(), &lowered).expect("the fixture links");
    assert_eq!(
        run(Tier::Engine, &lowered, &plugins).as_deref(),
        Ok(EXPECTED_PREPARED)
    );
    // a second run on the same linked instance continues its count
    assert_eq!(
        run(Tier::Engine, &lowered, &plugins).as_deref(),
        Ok("prepared: hello, vm, 159, calls 3 4\n")
    );
}

#[test]
fn the_fixture_runs_with_native_c_ffi_denied() {
    let lowered = lower_fixture();
    let sandbox =
        SandboxConfig::unrestricted().with_capabilities(CapabilitySet::all().deny(Capability::Ffi));
    for (tier, expected) in [
        (Tier::Reference, EXPECTED_REFERENCE),
        (Tier::Engine, EXPECTED_PREPARED),
        (Tier::EngineNative, EXPECTED_PREPARED),
    ] {
        let plugins = link(wasmtime_fixture(), &lowered).expect("the fixture links");
        assert_eq!(
            run_in(tier, &lowered, &plugins, &sandbox).as_deref(),
            Ok(expected),
            "{tier:?}"
        );
    }
}

#[test]
fn a_hot_intrinsic_in_a_native_region_skips_the_component() {
    let lowered = lower_fixture();
    let engine = link(wasmtime_fixture(), &lowered).expect("the fixture links");
    assert_eq!(
        run(Tier::Engine, &lowered, &engine).as_deref(),
        Ok(EXPECTED_PREPARED)
    );
    // two calls of hot_mix, one of hot_area, one of host_greet and two of
    // host_count cross into the component
    assert_eq!(engine.plugins().boundary_calls(), 6);

    let native = link(wasmtime_fixture(), &lowered).expect("the fixture links");
    let prepared = native::prepare_with_plugins(
        &lowered.program,
        &lowered.entry,
        lowered.root.as_ref(),
        &native,
    )
    .expect("native code prepares the fixture");
    assert!(
        prepared.compiled_regions() > 0,
        "mix_twice compiles to a region"
    );
    prepared
        .validate_region_wasm()
        .expect("the spliced region is valid wasm");
    let listing = prepared.engine().disassemble("App.Main", DisasmScope::All);
    assert!(
        listing.contains("intrinsic vm_fixture.hot_mix("),
        "{listing}"
    );
    assert!(
        listing.contains("intrinsic vm_fixture.hot_area("),
        "{listing}"
    );
    assert!(
        listing.contains("host_fn vm_fixture.host_greet("),
        "{listing}"
    );
    assert_eq!(
        run(Tier::EngineNative, &lowered, &native).as_deref(),
        Ok(EXPECTED_PREPARED)
    );
    // the region computes hot_mix and hot_area, from the record's fields,
    // itself: only the host functions cross
    assert_eq!(native.plugins().boundary_calls(), 3);
}

#[test]
fn a_host_function_of_another_type_fails_to_link_naming_the_binding() {
    let lowered = lower_fixture();
    let mut host = Native::new(fixture_pass);
    host.host_greet_signature = "Int -> String";
    let error = link(Arc::new(host), &lowered).expect_err("the types differ");
    assert_eq!(
        error,
        PluginError::Signature {
            plugin: "vm_fixture".to_owned(),
            binding: "VmFixture.host_greet".to_owned(),
            declared: "Int -> String".to_owned(),
            program: "String ->{IO} String".to_owned(),
        }
    );
    assert!(
        error.to_string().contains("`VmFixture.host_greet`"),
        "{error}"
    );
}

#[test]
fn without_linked_plugins_engine_refuses_a_plugin_call() {
    let lowered = lower_fixture();
    let root = lowered.root.as_ref().expect("Host.live");
    let refused = engine::prepare_rooted(&lowered.program, &lowered.entry, root)
        .expect_err("no plugins are linked");
    assert!(refused.to_string().contains("ForeignCall("), "{refused}");
}

#[test]
fn a_plugin_missing_a_function_fails_to_link() {
    let lowered = lower_fixture();
    let error = Plugins::new()
        .link(&lowered.program, &lowered.interfaces)
        .expect_err("no plugin is loaded");
    assert!(
        matches!(&error, PluginError::Unbound { plugin, .. } if plugin == "vm_fixture"),
        "{error}"
    );
}

#[test]
fn a_pass_returning_invalid_bytecode_is_refused_naming_the_plugin() {
    let lowered = lower_fixture();
    let plugins = link(
        Arc::new(Native::new(|_, _| b"not bytecode".to_vec())),
        &lowered,
    )
    .expect("the plugin links");
    let error = run(Tier::Engine, &lowered, &plugins).expect_err("the pass is refused");
    assert!(
        error.contains("VM plugin `vm_fixture`: pass `mark_prepared` returned invalid bytecode"),
        "{error}"
    );
    // the bytes decode, but every register is out of range
    let out_of_range = |bytecode: &[u8], _| {
        let mut value: ciborium::Value = ciborium::from_reader(bytecode).expect("CBOR");
        shrink_slots(&mut value);
        let mut out = Vec::new();
        ciborium::into_writer(&value, &mut out).expect("CBOR");
        out
    };
    let plugins = link(Arc::new(Native::new(out_of_range)), &lowered).expect("the plugin links");
    let error = run(Tier::EngineNative, &lowered, &plugins).expect_err("the verifier refuses it");
    assert!(
        error.contains("pass `mark_prepared` returned invalid bytecode"),
        "{error}"
    );
}

#[test]
fn a_pass_changing_the_c_struct_layouts_is_refused() {
    let lowered = lower_fixture();
    let add_layout = |bytecode: &[u8], _| {
        let layout = CStructLayout {
            form: CStructForm::Tagged {
                tag: "Fixture.Forged".into(),
            },
            size: 8,
            align: 8,
            fields: vec![CStructField {
                offset: 0,
                ty: CField::Int64,
            }],
        };
        let forged = ciborium::Value::serialized(&vec![layout]).expect("CBOR");
        let mut value: ciborium::Value = ciborium::from_reader(bytecode).expect("CBOR");
        let ciborium::Value::Map(entries) = &mut value else {
            panic!("a prepared image is a map")
        };
        entries.retain(|(key, _)| key.as_text() != Some("c_structs"));
        entries.push(("c_structs".into(), forged));
        let mut out = Vec::new();
        ciborium::into_writer(&value, &mut out).expect("CBOR");
        out
    };
    let plugins = link(Arc::new(Native::new(add_layout)), &lowered).expect("the plugin links");
    let error = run(Tier::Engine, &lowered, &plugins).expect_err("the pass is refused");
    assert!(
        error.contains("pass `mark_prepared` returned invalid bytecode")
            && error.contains("C struct layouts"),
        "{error}"
    );
}

/// Gives every function no registers, which any instruction then exceeds.
fn shrink_slots(value: &mut ciborium::Value) {
    match value {
        ciborium::Value::Map(entries) => {
            for (key, value) in entries {
                if key.as_text() == Some("slots") {
                    *value = ciborium::Value::Integer(0.into());
                } else {
                    shrink_slots(value);
                }
            }
        }
        ciborium::Value::Array(items) => items.iter_mut().for_each(shrink_slots),
        _ => {}
    }
}

#[test]
fn a_pass_differing_between_runs_is_refused_naming_the_plugin() {
    let lowered = lower_fixture();
    let flaky = |bytecode: &[u8], run| {
        let mut out = fixture_pass(bytecode, run);
        if run % 2 == 1 {
            out.push(0);
        }
        out
    };
    let plugins = link(Arc::new(Native::new(flaky)), &lowered).expect("the plugin links");
    let error = run(Tier::Engine, &lowered, &plugins).expect_err("the pass is refused");
    assert!(
        error.contains(
            "VM plugin `vm_fixture`: pass `mark_prepared` returned different bytecode on two runs"
        ),
        "{error}"
    );
}

#[test]
fn the_sandbox_denies_any_plugin() {
    let without = CapabilitySet::all().deny(Capability::Plugins);
    let error = Plugins::new()
        .load(wasmtime_fixture(), without)
        .expect_err("plugins are denied");
    assert_eq!(error, PluginError::Denied);

    // a linked program run in a sandbox without the capability calls none
    let lowered = lower_fixture();
    let plugins = link(Arc::new(Native::new(fixture_pass)), &lowered).expect("links");
    let sandbox = SandboxConfig::unrestricted().with_capabilities(without);
    for tier in [Tier::Reference, Tier::Engine, Tier::EngineNative] {
        let error = run_in(tier, &lowered, &plugins, &sandbox).expect_err("denied");
        assert!(
            error.contains("capability `plugins` denied"),
            "{tier:?}: {error}"
        );
    }
    assert_eq!(plugins.plugins().boundary_calls(), 0);
}

#[test]
fn a_failing_host_function_faults_naming_the_plugin_and_leaks_nothing() {
    let lowered = lower_fixture();
    let mut host = Native::new(fixture_pass);
    host.host_fails = true;
    let plugins = link(Arc::new(host), &lowered).expect("links");
    for tier in [Tier::Reference, Tier::Engine, Tier::EngineNative] {
        let error = run(tier, &lowered, &plugins).expect_err("the host function fails");
        assert!(
            error.contains("VM plugin `vm_fixture`: `host_greet` failed: the host is down"),
            "{tier:?}: {error}"
        );
    }
}

#[test]
fn a_plugin_fault_unwinds_once_even_when_a_finalizer_calls_the_failed_plugin() {
    let lowered = lower_app("plugin-fixture", "VmFixture.fl", "cleanup/App/Main.fl");
    for tier in [Tier::Reference, Tier::Engine, Tier::EngineNative] {
        let mut host = Native::new(fixture_pass);
        host.host_fails = true;
        let host = Arc::new(host);
        let plugins = link(host.clone(), &lowered).expect("links");
        let fault = run(tier, &lowered, &plugins).expect_err("the first call fails");
        assert!(
            fault.contains("the host is down: open"),
            "{tier:?}: {fault}"
        );
        assert_eq!(host.counted.load(Ordering::Relaxed), 1, "{tier:?}");
        assert_eq!(plugins.plugins().boundary_calls(), 3, "{tier:?}");
    }
}

#[test]
fn a_component_that_differs_from_its_pin_is_refused() {
    let (pin, bytes) = component();
    let mut other = pin.clone();
    other.sha256 = "0".repeat(64);
    let refused = WasmtimePlugin::load(&other, &bytes)
        .err()
        .expect("another digest");
    assert!(
        refused.to_string().contains("does not match its pin"),
        "{refused}"
    );

    let mut newer = pin.clone();
    newer.vm_plugin_api.minimum = "0.3.0".to_owned();
    newer.vm_plugin_api.maximum_exclusive = "0.4.0".to_owned();
    assert!(
        WasmtimePlugin::load(&newer, &bytes).is_err(),
        "another interface"
    );

    let mut renamed: ComponentPin = pin;
    renamed.identity.id = "other".to_owned();
    assert!(
        WasmtimePlugin::load(&renamed, &bytes).is_err(),
        "another identity"
    );
}

#[test]
fn an_intrinsic_of_a_type_outside_the_value_abi_is_refused_on_load() {
    let mut host = Native::new(fixture_pass);
    host.host_greet_signature = "List Int -> String";
    let error = Plugins::new()
        .load(Arc::new(host), CapabilitySet::all())
        .expect_err("lists do not cross");
    assert!(
        error.to_string().contains("`List` is not in the value ABI"),
        "{error}"
    );
}

#[test]
fn the_value_abi_is_a_valid_table() {
    let range = |minimum: &str, maximum: &str| VersionRange {
        minimum: minimum.to_owned(),
        maximum_exclusive: maximum.to_owned(),
    };
    let descriptor = BackendDescriptor {
        identity: BackendId {
            id: "flick/vm".to_owned(),
            version: "0.5.0".to_owned(),
        },
        backend_api: range("0.1.0", "0.2.0"),
        ir: range("0.29.0", "0.30.0"),
        language: range("0.5.0", "0.6.0"),
        runtime_abis: Vec::new(),
        environments: vec![Environment {
            backend: "vm".to_owned(),
            platform: "native".to_owned(),
        }],
        tags: Vec::new(),
        axes: Vec::new(),
        profiles: vec![Profile::Debug],
        modes: vec![Mode::WholeProgram],
        capabilities: Vec::new(),
        options: Vec::new(),
        launch_runtimes: Vec::new(),
        host_tools: Vec::new(),
        projections: Vec::new(),
        stages_by_class_option: None,
        foreign_extension: None,
        foreign_suffixes: Vec::new(),
        handled_services: Vec::new(),
        foreign_adapters: Vec::new(),
        type_form_attributes: Vec::new(),
        value_abi: Some(value_abi()),
    };
    validate_value_abi(&descriptor).expect("the plugin value ABI validates");
}

#[test]
fn a_session_keeps_the_plugins_it_runs() {
    let lowered = lower_fixture();
    let (_, component_wasm) = component();
    let pin_json = fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../tests/plugin-fixture/plugin/package/vm-plugin.json"),
    )
    .expect("pin");
    let bundled = |package: &str| {
        vec![BundledVmPlugin {
            package: package.into(),
            pin_json: pin_json.clone(),
            component_wasm: component_wasm.clone(),
        }]
    };
    let image = |package| {
        build_static_image(
            lowered.program.clone(),
            lowered.interfaces.clone(),
            Some(lowered.entry.clone()),
            lowered.root.clone(),
        )
        .expect("an image")
        .with_vm_plugins(bundled(package))
    };
    let mut session = VmSession::new();
    let (plugins, packages) =
        load_image_plugins(&bundled("vm-fixture"), CapabilitySet::all()).expect("plugins");
    session.install_vm_plugins(plugins, packages, bundled("vm-fixture"));

    let refused = session
        .load_image_for_entry(&image("another"), &lowered.entry)
        .expect_err("another set of plugins");
    assert!(
        refused.to_string().contains("other VM plugins"),
        "{refused}"
    );
    assert!(session.loaded_modules().is_empty(), "nothing is loaded");
    session
        .load_image_for_entry(&image("vm-fixture"), &lowered.entry)
        .expect("the session runs the same plugins");
}
