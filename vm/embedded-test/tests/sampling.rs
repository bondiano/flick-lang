//! What of `Cases.Sampling` is refused before it runs, and by whom: the checker
//! knows leases and loans, and the Engine knows what takes memory.

#[path = "../../flick-vm/tests/embed_rust_support/mod.rs"]
mod embed_rust_support;
mod programs;

use embed_rust_support::{check_modules, compile_library_image};
use flick_core::diagnostics::Severity;
use flick_core::ir::memory::Name;
use flick_embedded_test::{Scenario, run};
use flick_vm::engine::{PrepareError, prepare};
use flick_vm::image::VmImage;
use programs::{Sources, borrowed, scenario, sources};

/// The programs with `edit` made to `Cases.Sampling`, and its edited text.
fn edited(edit: impl FnOnce(&str) -> String) -> (Sources, String) {
    let mut files = sources();
    let sampling = (files.iter_mut()).find(|(path, _)| path.ends_with("Sampling.fl"));
    let (_, text) = sampling.expect("the module");
    *text = edit(text);
    let text = text.clone();
    (files, text)
}

/// Demands of every target that `function` takes no memory.
fn marked(function: &str) -> (VmImage, String) {
    let signature = format!("\n{function} : ");
    let (files, text) = edited(|text| {
        let text = text.replace("@no_alloc when wasm\n", "");
        assert!(text.contains(&signature), "no {function}");
        text.replacen(&signature, &format!("\n@no_alloc{signature}"), 1)
    });
    (compile_library_image(&borrowed(&files)), text)
}

#[test]
fn the_engine_confirms_the_counting_loop_and_refuses_what_takes_memory() {
    let prepared = |function: &str| {
        let (image, text) = marked(function);
        assert_eq!(image.program().no_alloc.len(), 1);
        match prepare(image.program(), &Name::new("Cases.Sampling", function)) {
            Ok(_) => Ok(()),
            Err(PrepareError::NoAlloc { message, span }) => {
                let place = span.start as usize..span.end as usize;
                Err((message, text[place].to_owned()))
            }
            Err(error) => panic!("{function}: {error}"),
        }
    };
    assert_eq!(prepared("high"), Ok(()));
    let (message, place) = prepared("enough").expect_err("a refusal");
    assert!(message.contains("`enough` allocates memory"), "{message}");
    assert_eq!(place, "TooFew found", "{message}");
}

/// The board runs on Reference, which allocates freely and does not run a loop
/// it cannot vouch for.
#[test]
fn the_board_refuses_a_loop_that_must_take_no_memory() {
    let (image, _) = marked("high");
    let scenario = Scenario::parse(&scenario("leased-slots")).expect("a scenario");
    let error = run(&image, &scenario, 1_000_000).expect_err("a refusal");
    assert!(error.contains("`@no_alloc`"), "{error}");
}

/// Mistakes with a slot that a sensor fills: the code and the place of each error.
const MISUSED: [(&str, &[(&str, &str)]); 5] = [
    (
        "// the slot is kept after its loan
kept : Held t ->{State} Held t
let kept lease =
  ignore (BufferPool.borrow lease (_, 1))
  lease
",
        &[("FLICK-T134", "(_, 1)")],
    ),
    (
        "// the sensor gets a slot that went back
returned : Held t ->{Async, IO, State} Unit
let returned lease =
  BufferPool.release lease
  fill_slot lease
",
        &[("FLICK-T106", "lease")],
    ),
    (
        "// the sensor writes while the program reads
shared : Held t ->{Async, IO, State} Held t
let shared lease =
  ignore (BufferPool.borrow lease (fun slot ->
    fill_slot lease
    BufferPool.copy_out slot
  ))
  lease
",
        &[
            ("FLICK-G002", "fill_slot lease"),
            ("FLICK-E002", "fill_slot lease"),
            ("FLICK-T135", "lease"),
        ],
    ),
    (
        "// the slot is never returned
dropped : Held t ->{Async, IO, State} Int
let dropped lease =
  let (block, _) = readings lease
  high 128 block 0 0
",
        &[("FLICK-T107", "_")],
    ),
    (
        "// a sample that leaves the scope of its slot
escaped : Pool s ->{Async, IO, State, Scope s} Result Exhausted (Held s)
let escaped pool = scope { BufferPool.acquire pool }
",
        &[("FLICK-T003", "BufferPool.acquire pool")],
    ),
];

#[test]
fn the_checker_refuses_misuse_of_a_slot_the_sensor_fills() {
    for (declaration, expected) in MISUSED {
        let (files, text) = edited(|text| format!("{text}\n{declaration}"));
        let (diagnostics, _) = check_modules(&borrowed(&files));
        let errors: Vec<(String, &str)> = (diagnostics.iter())
            .filter(|it| it.severity == Severity::Error)
            .map(|it| {
                let span = it.span.expect("a place");
                let place = &text[span.start as usize..span.end as usize];
                (it.code.to_string(), place)
            })
            .collect();
        let expected: Vec<(String, &str)> = (expected.iter())
            .map(|(code, place)| ((*code).to_owned(), *place))
            .collect();
        assert_eq!(errors, expected, "{declaration}");
    }
}
