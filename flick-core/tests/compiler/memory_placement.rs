//! Consumers check against the published interface alone. The producer's
//! implementation is needed only when linking the specialized program.

use std::fmt::Write;
use std::slice;

use flick_backend_support::layout::PrimitiveTable;
use flick_backend_support::specialize::{DefMode, SpecializeConfig, specialize};
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::iface::{self, Interface};
use flick_core::source::SourceMap;
use flick_core::{build, ir, resolve, syntax, types};
use flick_ir::{Program, Stage, TypeInterner};

const DRIVER: &str = r"module Driver exposing (Uart, Packet, first)
import Buffer exposing (Buffer)
import Memory.Placement exposing (Aligned, DmaCapable, ToDevice)

type Uart
type alias Packet m = DmaCapable Uart ToDevice (Aligned 32 (Buffer m 64 UInt8))

first : (Packet m -> Buffer m 64 UInt8) -> Packet m -> Option UInt8
let first view packet = Buffer.get 0 (view packet)
";

const IMPORTS: &str = r"module Client exposing (..)
import Buffer exposing (Buffer)
import Driver exposing (Uart)
import Memory.Placement exposing (Aligned, DmaCapable, ToDevice, FromDevice, InternalRam, ExternalRam)
";

fn compile(
    name: &str,
    text: &str,
    driver: Option<&Interface>,
) -> Result<(Interface, ir::Module), Vec<Diagnostic>> {
    let file = SourceMap::default().add(format!("{name}.fl"), text);
    let parsed = syntax::parse(text, file);
    let syntax = resolve::module_syntax(&parsed.tree, text, file);
    let module = resolve::Module {
        name,
        file,
        text,
        tree: &parsed.tree,
        syntax: &syntax,
        generated: resolve::NO_GENERATED,
    };
    let imported = |m: &str| {
        driver
            .filter(|i| i.module == m)
            .or_else(|| types::builtins().iter().find(|i| i.module == m))
            .cloned()
    };
    let (mut iface, mut diagnostics) = resolve::resolve(&module, &imported);
    diagnostics.extend(parsed.diagnostics);
    let options = types::Options {
        local: &|m| m == name,
        limits: types::Limits::default(),
        no_let_assert: false,
        thresholds: types::Thresholds::default(),
        watched: types::Watched::none(),
        stages_by_class: false,
        foreign_backend: types::ForeignBackendSpec::default_js(),
        validate_foreign_metadata: true,
        native_overrides: None,
        plugin_attributes: &[],
    };
    let (errors, typing) =
        types::check_typed(&module, &imported, types::builtins(), options, &mut iface);
    diagnostics.extend(errors);
    diagnostics.retain(|d| d.severity == Severity::Error);
    if !diagnostics.is_empty() {
        return Err(diagnostics);
    }
    Ok((iface, ir::lower(&module, &typing)?))
}

fn driver() -> (Interface, ir::Module) {
    let (original, module) = compile("Driver", DRIVER, None).expect("checked driver");
    let bytes = iface::write(&original).expect("publish driver");
    let restored = iface::read(bytes.as_bytes(), "Driver").expect("read driver");
    assert_eq!(restored, original);
    (restored, module)
}

#[test]
fn imported_reader_specializes_for_distinct_locations_without_losing_device_evidence() {
    let (interface, driver) = driver();
    let mut source = IMPORTS.to_string();
    for (name, location) in [("internal", "InternalRam"), ("external", "ExternalRam")] {
        let frame = format!("Buffer {location} 64 UInt8");
        let packet = format!("DmaCapable Uart ToDevice (Aligned 32 ({frame}))");
        writeln!(
            source,
            "{name} : ({packet} -> {frame}) -> {packet} -> Option UInt8\nlet {name} view packet = Driver.first view packet"
        ).expect("write fixture");
    }
    let (_, client) = compile("Client", &source, Some(&interface)).expect("import driver");
    let mut modules = build::builtin_modules().to_vec();
    modules.extend([driver, client]);
    let program = Program::new("test", modules, ir::lang_items(), &|_| "source.fl".into());
    let roots = ["internal", "external"].map(|name| ("Client".into(), name.into()));
    let spec = specialize(
        &program,
        &roots,
        &PrimitiveTable::target_32(),
        &SpecializeConfig::default(),
    )
    .expect("specialize both calls");
    let readers: Vec<_> = spec
        .definitions
        .values()
        .filter(|d| d.source.0 == "Driver" && d.source.1 == "first")
        .collect();
    assert_eq!(readers.len(), 2);
    // Nat arguments are checked at the interface. Layout specialization
    // retains the nominal device, direction, placement and element type.
    let mut types = TypeInterner::new();
    let byte = types.named("Prelude", "UInt8", vec![]);
    let result = types.named("Prelude", "Option", vec![byte.clone()]);
    let uart = types.named("Driver", "Uart", vec![]);
    let direction = types.named("Memory.Placement", "ToDevice", vec![]);
    for name in ["InternalRam", "ExternalRam"] {
        let location = types.named("Memory.Placement", name, vec![]);
        let frame = types.named("Buffer", "Buffer", vec![location.clone(), byte.clone()]);
        let aligned = types.named("Memory.Placement", "Aligned", vec![frame.clone()]);
        let packet = types.named(
            "Memory.Placement",
            "DmaCapable",
            vec![uart.clone(), direction.clone(), aligned],
        );
        let view = types.fun(packet.clone(), Stage::Pure, frame);
        let read = types.fun(packet, Stage::Pure, result.clone());
        let expected = types.fun(view, Stage::Pure, read);
        let reader = readers
            .iter()
            .find(|d| d.type_args == slice::from_ref(&location))
            .expect("concrete location");
        assert_eq!(reader.mode, DefMode::Specialized);
        assert_eq!(reader.ty.as_ref(), Some(&expected));
    }
}

#[test]
fn imported_reader_rejects_mismatched_and_fabricated_witnesses() {
    let (interface, _) = driver();
    let packet = "DmaCapable Uart ToDevice (Aligned 32 (Buffer InternalRam 64 UInt8))";
    for (original, wrong) in [
        ("Uart", "Spi"),
        ("ToDevice", "FromDevice"),
        ("32", "16"),
        ("64", "63"),
        ("InternalRam", "ExternalRam"),
        ("UInt8", "Int"),
    ] {
        let bad = packet.replace(original, wrong);
        let source = format!(
            "{IMPORTS}type Spi\nread : ({packet} -> Buffer InternalRam 64 UInt8) -> {bad} -> Option UInt8\nlet read view bad = Driver.first view bad\n"
        );
        let errors = compile("Client", &source, Some(&interface)).expect_err("wrong packet");
        assert_eq!(errors.len(), 1, "{bad}: {errors:?}");
        assert_eq!(errors[0].code, codes::T003, "{bad}: {errors:?}");
    }
    for (value, code) in [
        ("b", codes::T003),
        ("Memory.Placement.DmaCapable b", codes::T001),
    ] {
        let source = format!(
            "{IMPORTS}forge : Buffer InternalRam 64 UInt8 -> Driver.Packet InternalRam\nlet forge b = {value}\n"
        );
        let errors = compile("Client", &source, Some(&interface)).expect_err("opaque witness");
        assert_eq!(errors.len(), 1, "{value}: {errors:?}");
        assert_eq!(errors[0].code, code, "{value}: {errors:?}");
    }
}
