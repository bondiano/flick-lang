//! The package `device` on hosts written in Rust: the sample `threshold`, two
//! boards that have different services, and the memory a board lends.

mod embed_rust_support;

use std::cell::RefCell;
use std::fs;
use std::path::{Path, PathBuf};
use std::rc::Rc;

use embed_rust_support::compile_library_image;
use flick_vm::embed::device::{
    MEMORY, Manifest, Memory, PINS, Problem, Region, SENSOR, SERIAL, Service, TIMER, Transfer,
    Usage,
};
use flick_vm::embed::memory::Direction;
use flick_vm::embed::{
    CallOutcome, EmbedError, EmbedStepOutcome, EmbedValue, EmbeddedVm, ExportedFunction,
    HostCallContext, HostCallOutcome,
};
use flick_vm::image::VmImage;
use flick_vm::sandbox::SandboxConfig;

const PROBE: &str = r#"
module App.Probe exposing (request, fill)

import Bytes
import Device exposing (DeviceError)
import Device.Host
import Device.Memory exposing (Request)

/// Takes a block, writes one byte to its end and gives the size back.
request : Request ->{IO; DeviceError} Int
let request wanted = provide Device.Host.memory { scope {
  let block = Device.Memory.take wanted
  Device.Memory.write block (wanted.bytes - 1) (Bytes.encode_utf8 "!")
  Bytes.length (Device.Memory.read block 0 wanted.bytes)
} }

/// Holds a first block while it takes a second one.
fill : Request -> Request ->{IO; DeviceError} Int
let fill first second = provide Device.Host.memory { scope {
  let held = Device.Memory.take first
  let more = Device.Memory.take second
  Device.Memory.size held + Device.Memory.size more
} }
"#;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn image() -> VmImage {
    let files = [
        "packages/device/src/Device.fl",
        "packages/device/src/Device/Serial.fl",
        "packages/device/src/Device/Timer.fl",
        "packages/device/src/Device/Pin.fl",
        "packages/device/src/Device/Sensor.fl",
        "packages/device/src/Device/Memory.fl",
        "packages/device/src/Device/Host.fl",
        "examples/threshold/src/App/Threshold.fl",
        "examples/threshold/src/App/Board.fl",
    ];
    let mut sources: Vec<(String, String)> = files
        .iter()
        .map(|path| {
            let text = fs::read_to_string(root().join(path)).expect(path);
            (format!("/{path}"), text)
        })
        .collect();
    sources.push(("/App/Probe.fl".to_owned(), PROBE.to_owned()));
    let sources: Vec<(&str, &str)> = (sources.iter())
        .map(|(path, text)| (path.as_str(), text.as_str()))
        .collect();
    compile_library_image(&sources)
}

/// The bytes a sensor gives: 28, 27, 36 and 37 of each 64 are at 128 or above.
fn readings(blocks: usize) -> Vec<u8> {
    let bytes = (0..blocks * 64).map(|i| (73 * i + 19) % 256);
    bytes.map(|it| u8::try_from(it).expect("a byte")).collect()
}

/// A board that gives its readings once. Without any it answers later when
/// `waits`, and else says that the sensor went away.
struct Board {
    readings: Vec<u8>,
    waits: bool,
    events: Vec<String>,
}

fn register(vm: &mut EmbeddedVm, service: Service, board: &Rc<RefCell<Board>>) {
    for &(name, signature) in service.functions {
        let board = Rc::clone(board);
        vm.register_host_fn(service.namespace, name, signature, move |ctx, args| {
            let mut board = board.borrow_mut();
            let answer = match (name, args) {
                ("read_block", [EmbedValue::Int(size)]) => {
                    let size = usize::try_from(*size).expect("a size");
                    if board.readings.len() < size && board.waits {
                        return Ok(HostCallOutcome::Suspend(ctx.next_task_id()));
                    } else if board.readings.len() < size {
                        Err(Problem::Disconnected)
                    } else {
                        Ok(EmbedValue::Bytes(board.readings.drain(..size).collect()))
                    }
                }
                ("write", [EmbedValue::Bytes(line)]) => {
                    let line = String::from_utf8(line.clone()).expect("text");
                    board.events.push(format!("serial {}", line.trim_end()));
                    Ok(EmbedValue::Unit)
                }
                ("take_output" | "write_level", [EmbedValue::Int(pin), level]) => {
                    let EmbedValue::Variant { tag, .. } = level else {
                        panic!("a level");
                    };
                    let level = tag.rsplit('.').next().expect("a name");
                    board.events.push(format!("{name} {pin} {level}"));
                    Ok(EmbedValue::Unit)
                }
                ("give_back", [EmbedValue::Int(pin)]) => {
                    board.events.push(format!("give_back {pin}"));
                    Ok(EmbedValue::Unit)
                }
                _ => return Err(format!("unexpected `{name}`")),
            };
            Ok(answer.into())
        })
        .expect("register");
    }
}

/// A VM with the image on a board that has `services` and gives `blocks` blocks.
fn on_board(services: &[Service], blocks: usize) -> (EmbeddedVm, Rc<RefCell<Board>>) {
    let board = Rc::new(RefCell::new(Board {
        readings: readings(blocks),
        waits: false,
        events: Vec::new(),
    }));
    let mut vm = EmbeddedVm::new(SandboxConfig::untrusted());
    for &service in services {
        register(&mut vm, service, &board);
    }
    vm.set_manifest(Manifest {
        services: services.to_vec(),
        memory: None,
    })
    .expect("manifest");
    vm.load_image(&image()).expect("load");
    (vm, board)
}

fn call(vm: &EmbeddedVm, blocks: i32) -> (ExportedFunction, [EmbedValue; 2]) {
    let run = vm.lookup_export("App.Board", "run").expect("run");
    let setup = EmbedValue::record([
        ("pin", EmbedValue::Int(5)),
        ("block", EmbedValue::Int(64)),
        ("limit", EmbedValue::Int(128)),
        ("enough", EmbedValue::Int(28)),
    ]);
    (run, [setup, EmbedValue::Int(blocks)])
}

fn watch(vm: &mut EmbeddedVm, blocks: i32) -> Result<CallOutcome, EmbedError> {
    let (run, args) = call(vm, blocks);
    vm.call(&run, &args)
}

#[test]
fn the_threshold_sample_leaves_a_known_trace() {
    let (mut vm, board) = on_board(&[PINS, SENSOR, SERIAL], 3);
    let seen = [28, 27, 36].map(EmbedValue::Int).to_vec();
    assert_eq!(
        watch(&mut vm, 3),
        Ok(CallOutcome::Returned(EmbedValue::List(seen)))
    );
    assert_eq!(
        board.borrow().events,
        [
            "take_output 5 Low",
            "write_level 5 High",
            "serial 28 High",
            "write_level 5 Low",
            "serial 27 Low",
            "write_level 5 High",
            "serial 36 High",
            "give_back 5",
        ]
    );
    vm.shutdown().expect("nothing left");
}

#[test]
fn a_problem_reaches_the_program_and_gives_the_pin_back() {
    let (mut vm, board) = on_board(&[PINS, SENSOR, SERIAL], 1);
    assert_eq!(
        watch(&mut vm, 2),
        Ok(CallOutcome::TypedError(Problem::Disconnected.error()))
    );
    assert_eq!(
        board.borrow().events.last().map(String::as_str),
        Some("give_back 5")
    );
    vm.shutdown().expect("nothing left");
}

#[test]
fn a_call_the_host_gives_up_gives_the_pin_back() {
    let (mut vm, board) = on_board(&[PINS, SENSOR, SERIAL], 0);
    board.borrow_mut().waits = true;
    let (run, args) = call(&vm, 1);
    vm.start_call(&run, &args).expect("start");
    let EmbedStepOutcome::Idle {
        pending_host_tasks, ..
    } = vm.run_until_idle().expect("a step")
    else {
        panic!("the sensor has not answered");
    };
    assert_eq!(pending_host_tasks.len(), 1);
    vm.abandon_call().expect("abandon");
    assert_eq!(board.borrow().events, ["take_output 5 Low", "give_back 5"]);
    board.borrow_mut().readings = readings(1);
    assert_eq!(
        watch(&mut vm, 1),
        Ok(CallOutcome::Returned(EmbedValue::List(vec![
            EmbedValue::Int(28)
        ])))
    );
    vm.shutdown().expect("nothing left");
}

#[test]
fn a_board_without_a_service_refuses_before_it_does_anything() {
    let (mut vm, board) = on_board(&[PINS, SERIAL], 0);
    assert_eq!(
        watch(&mut vm, 1),
        Err(EmbedError::MissingService {
            service: SENSOR.namespace.into(),
            function: "read_block".into(),
        })
    );
    assert!(board.borrow().events.is_empty());
    vm.shutdown().expect("nothing left");
}

#[test]
fn a_manifest_names_only_what_is_registered() {
    let ready = |_: &mut HostCallContext<'_>, _: &[EmbedValue]| {
        Ok(HostCallOutcome::Ready(EmbedValue::Int64(0)))
    };
    let mut vm = EmbeddedVm::new(SandboxConfig::untrusted());
    let manifest = || Manifest {
        services: vec![TIMER],
        memory: None,
    };
    vm.register_host_fn(TIMER.namespace, "now", "Unit ->{IO} Int64", ready)
        .expect("register");
    assert_eq!(
        vm.set_manifest(manifest()),
        Err(EmbedError::IncompleteService {
            service: TIMER.namespace.into(),
            function: "wait_until".into(),
        })
    );
    vm.register_host_fn(TIMER.namespace, "wait_until", "Int64 ->{IO} Unit", ready)
        .expect("register");
    assert!(matches!(
        vm.set_manifest(manifest()),
        Err(EmbedError::SignatureMismatch { .. })
    ));
    let twice = vec![
        region("sram", 8, Vec::new()),
        region("sram", 16, Vec::new()),
    ];
    assert!(Memory::new(twice).is_err());
}

/// The functions a host has to give are those `Device.Host` asks for.
#[test]
fn the_services_match_the_package() {
    let source = fs::read_to_string(root().join("packages/device/src/Device/Host.fl"));
    let source = source.expect("the package");
    let mut asked: Vec<&str> = (source.lines())
        .filter_map(|line| line.strip_prefix("foreign ")?.split_once(" from "))
        .map(|(_, binding)| binding)
        .collect();
    let mut known: Vec<String> = [SERIAL, TIMER, PINS, SENSOR, MEMORY]
        .iter()
        .flat_map(|service| {
            let named = |(name, _): &(&str, &str)| format!("{:?} {name:?}", service.namespace);
            service.functions.iter().map(named)
        })
        .collect();
    asked.sort_unstable();
    known.sort_unstable();
    assert_eq!(asked, known);
}

fn region(name: &str, bytes: usize, transfers: Vec<Transfer>) -> Region {
    Region {
        name: name.into(),
        bytes,
        align: 4,
        read_only: name == "flash",
        transfers,
    }
}

fn radio(align: usize) -> Transfer {
    Transfer {
        device: "radio".into(),
        direction: Direction::Send,
        align,
        max_bytes: 64,
    }
}

fn request(region: &str, bytes: i32, align: i32, device: Option<&str>) -> EmbedValue {
    let wanted = device.map_or_else(
        || EmbedValue::variant("Program", Vec::new()),
        |device| EmbedValue::variant("Send", vec![EmbedValue::String(device.into())]),
    );
    EmbedValue::record([
        ("region", EmbedValue::String(region.into())),
        ("bytes", EmbedValue::Int(bytes)),
        ("align", EmbedValue::Int(align)),
        ("use", wanted),
    ])
}

fn with_regions(regions: Vec<Region>) -> (EmbeddedVm, Memory) {
    let memory = Memory::new(regions).expect("regions");
    let mut vm = EmbeddedVm::new(SandboxConfig::untrusted());
    vm.set_manifest(Manifest {
        services: Vec::new(),
        memory: Some(memory.clone()),
    })
    .expect("manifest");
    vm.load_image(&image()).expect("load");
    (vm, memory)
}

fn probe(vm: &mut EmbeddedVm, name: &str, args: &[EmbedValue]) -> Result<i32, EmbedValue> {
    let export = vm.lookup_export("App.Probe", name).expect(name);
    match vm.call(&export, args).expect("a call") {
        CallOutcome::Returned(EmbedValue::Int(bytes)) => Ok(bytes),
        CallOutcome::TypedError(error) => Err(error),
        other => panic!("{other:?}"),
    }
}

#[test]
fn each_board_answers_the_same_requests_by_its_own_regions() {
    let mut large = with_regions(vec![
        region("sram", 128, vec![radio(16)]),
        region("psram", 1024, Vec::new()),
        region("flash", 64, Vec::new()),
    ]);
    let mut small = with_regions(vec![region("sram", 32, vec![radio(4)])]);
    let unsupported = |what: &str| Err(Problem::Unsupported(what.into()));
    let exhausted = || Err(Problem::Exhausted("sram".into()));
    let cases = [
        (request("sram", 32, 4, None), Ok(32), Ok(32)),
        (request("sram", 33, 4, None), Ok(33), exhausted()),
        (request("sram", 129, 4, None), exhausted(), exhausted()),
        (
            request("psram", 512, 4, None),
            Ok(512),
            unsupported("region psram"),
        ),
        (
            request("sram", 8, 4, Some("radio")),
            Err(Problem::Misaligned(16)),
            Ok(8),
        ),
        (request("sram", 8, 16, Some("radio")), Ok(8), Ok(8)),
        (
            request("psram", 8, 16, Some("radio")),
            Err(Problem::Misplaced("psram".into())),
            unsupported("region psram"),
        ),
        (
            request("sram", 8, 16, Some("camera")),
            unsupported("device camera"),
            unsupported("device camera"),
        ),
        (
            request("flash", 8, 4, None),
            unsupported("flash is read-only"),
            unsupported("region flash"),
        ),
    ];
    for (wanted, on_large, on_small) in cases {
        for (vm, expected) in [(&mut large, on_large), (&mut small, on_small)] {
            let expected = expected.map_err(Problem::error);
            let args = [wanted.clone()];
            assert_eq!(probe(&mut vm.0, "request", &args), expected, "{wanted:?}");
        }
    }
    for (mut vm, memory) in [large, small] {
        assert_eq!(memory.usage("sram").expect("sram").live, 0);
        vm.shutdown().expect("nothing left");
    }
}

#[test]
fn padding_takes_room_until_the_blocks_go_back() {
    let (mut vm, memory) = with_regions(vec![region("sram", 32, Vec::new())]);
    let first = request("sram", 5, 1, None);
    // the second one starts at 16, so 16 bytes are the most it can have
    assert_eq!(
        probe(
            &mut vm,
            "fill",
            &[first.clone(), request("sram", 16, 16, None)]
        ),
        Ok(21)
    );
    assert_eq!(
        probe(&mut vm, "fill", &[first, request("sram", 17, 16, None)]),
        Err(Problem::Exhausted("sram".into()).error())
    );
    assert_eq!(
        memory.usage("sram"),
        Some(Usage {
            live: 0,
            peak: 21,
            padding: 0,
        })
    );
    vm.shutdown().expect("nothing left");
}
