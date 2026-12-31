//! The storage of an embedded VM: its own, however calls of two VMs take
//! turns, and in use after an application that this VM cannot give memory to.

mod embed_rust_support;

use std::fs;
use std::path::Path;
use std::sync::LazyLock;

use embed_rust_support::compile_library_image;
use flick_vm::embed::{CallOutcome, EmbedError, EmbedStepOutcome, EmbedValue, EmbeddedVm};
use flick_vm::image::{ImageError, VmImage};
use flick_vm::sandbox::{LimitKind, SandboxConfig};

const COUNTER: &str = r"
module App.Main exposing (visit)

import Arena
import Buffer
import BufferPool
import Static exposing (Area, Claimed(..))
import UInt8

visited : Area Buffer.Managed 1 UInt8
let visited =
  Static.area Arena.managed_memory { element = Arena.u8; align = 1; capacity = Buffer.one } 0

// adds `step` to the area while it has the lease
visit : Int ->{State} Int
let visit step = scope {
  match Static.claim visited with
  | Err Claimed -> -1
  | Ok lease ->
    let seen =
      BufferPool.borrow lease (fun slot ->
        match Buffer.fin Buffer.one 0 with
        | None -> -2
        | Some at ->
          let seen = UInt8.to_int (BufferPool.read at slot) + step
          BufferPool.write at (UInt8.wrapping_from_int seen) slot
          seen
      )
    BufferPool.release lease
    seen
}
";

/// It wants its buffer in memory that this VM has none of.
const EXTERNAL: &str = r#"
module App.Next exposing (start)

import Arena
import Result

start : Int -> Result String Int
let start bytes =
  match (Arena.allocator Arena.external_ram, Arena.budget bytes) with
  | (Ok _, Some _) -> Ok bytes
  | (Err (Arena.Unsupported why), _) -> Err why
  | _ -> Err "no budget"
"#;

/// It makes a list as long as it is told to.
const LISTS: &str = r"
module App.Lists exposing (sum)

import List

sum : Int -> Int
let sum n = List.fold_left (+) 0 (List.range 1 n)
";

fn image(path: &str, source: &str) -> VmImage {
    compile_library_image(&[(path, source)])
}

static IMAGE: LazyLock<VmImage> = LazyLock::new(|| image("/App/Main.fl", COUNTER));

fn vm() -> EmbeddedVm {
    let mut vm = EmbeddedVm::new(SandboxConfig::untrusted());
    vm.load_image(&IMAGE).expect("load");
    vm
}

fn start(vm: &mut EmbeddedVm, step: i32) {
    let export = vm.lookup_export("App.Main", "visit").expect("visit");
    vm.start_call(&export, &[EmbedValue::Int(step)])
        .expect("start");
}

/// Runs a little of the call; what it returned, once it has.
fn go_on(vm: &mut EmbeddedVm) -> Option<EmbedValue> {
    match vm.step(20).expect("step") {
        EmbedStepOutcome::Completed(CallOutcome::Returned(value)) => Some(value),
        EmbedStepOutcome::Completed(other) => panic!("{other:?}"),
        _ => None,
    }
}

#[test]
fn two_vms_have_areas_of_their_own_while_their_calls_take_turns() {
    let (mut one, mut ten) = (vm(), vm());
    for round in 1..=3 {
        start(&mut one, 1);
        start(&mut ten, 10);
        let (mut of_one, mut of_ten, mut turns) = (None, None, 0);
        while of_one.is_none() || of_ten.is_none() {
            if of_one.is_none() {
                of_one = go_on(&mut one);
            }
            if of_ten.is_none() {
                of_ten = go_on(&mut ten);
            }
            turns += 1;
        }
        assert!(turns > 3, "the calls take turns: {turns}");
        assert_eq!(of_one, Some(EmbedValue::Int(round)));
        assert_eq!(of_ten, Some(EmbedValue::Int(10 * round)));
    }
    let [backing, other] = [&one, &ten].map(|vm| vm.storage().backing);
    assert!(backing > 0);
    assert_eq!(backing, other);

    one.shutdown().expect("nothing left");
    start(&mut ten, 10);
    let last = loop {
        if let Some(value) = go_on(&mut ten) {
            break value;
        }
    };
    assert_eq!(last, EmbedValue::Int(40));
    ten.shutdown().expect("nothing left");
}

/// A host starts the next application in a VM of its own and ends the old one
/// once that has its memory.
#[test]
fn an_application_that_gets_no_memory_leaves_the_one_before_it() {
    let call = |vm: &mut EmbeddedVm, module: &str, name: &str, argument: i32| {
        let export = vm.lookup_export(module, name).expect(name);
        match vm.call(&export, &[EmbedValue::Int(argument)]) {
            Ok(CallOutcome::Returned(value)) => value,
            other => panic!("{other:?}"),
        }
    };
    let mut old = vm();
    assert_eq!(call(&mut old, "App.Main", "visit", 1), EmbedValue::Int(1));

    let image = image("/App/Next.fl", EXTERNAL);
    let beside = old.load_image(&image);
    assert!(
        matches!(
            &beside,
            Err(EmbedError::Image(ImageError::ModuleAlreadyLoaded(_)))
        ),
        "{beside:?}"
    );
    assert_eq!(call(&mut old, "App.Main", "visit", 1), EmbedValue::Int(2));

    let mut next = EmbeddedVm::new(SandboxConfig::untrusted());
    next.load_image(&image).expect("load");
    let why = "the Flick VM has no allocator for external RAM";
    assert_eq!(
        call(&mut next, "App.Next", "start", 64),
        EmbedValue::variant("Prelude.Result.Err", vec![EmbedValue::String(why.into())])
    );
    assert_eq!(next.storage().backing, 0);
    next.shutdown().expect("nothing left");

    assert_eq!(call(&mut old, "App.Main", "visit", 1), EmbedValue::Int(3));
    old.shutdown().expect("nothing left");
}

/// The budget counts the objects of the program. The log tells beside it what
/// they were kept in, and that nothing measured the rest of the process.
#[test]
fn a_call_above_the_budget_is_refused_and_the_next_one_runs() {
    const BUDGET: usize = 16 * 1024;
    let image = image("/App/Lists.fl", LISTS);
    let file = Path::new(env!("CARGO_TARGET_TMPDIR")).join("budget.fvm");
    fs::write(&file, image.encode().expect("an image")).expect("written");

    let mut vm = EmbeddedVm::new(SandboxConfig::untrusted().with_heap_bytes(BUDGET));
    vm.load_image(&image).expect("load");
    let sum = vm.lookup_export("App.Lists", "sum").expect("sum");
    let mut live = Vec::new();
    let mut call = |n| {
        let outcome = vm.call(&sum, &[EmbedValue::Int(n)]).expect("a call");
        live.push(vm.heap_live_bytes());
        outcome
    };
    let returned = |n| CallOutcome::Returned(EmbedValue::Int(n));
    assert_eq!(call(10), returned(45));
    let refused = call(100_000);
    assert!(
        matches!(refused, CallOutcome::LimitExceeded(LimitKind::HeapMemory)),
        "{refused:?}"
    );
    assert_eq!(call(20), returned(190));
    // the first call made the constants of the module, which stay
    assert_eq!(live, [live[0]; 3], "a refused call keeps nothing");

    let log = vm.memory_log(&file).expect("the file is there");
    assert!(log.peaks["heap"] > 0, "{log:?}");
    assert!(log.allocations > 0, "{log:?}");
    assert_eq!((log.allocator, log.retained), (None, None));
    let unmeasured: Vec<_> = log.unmeasured.keys().copied().collect();
    assert_eq!(
        unmeasured,
        [
            "allocator",
            "arguments",
            "bytecode",
            "frames",
            "registers",
            "scheduler",
            "scratch",
            "task-stack",
            "verifier"
        ]
    );
    vm.shutdown().expect("nothing left");
}
