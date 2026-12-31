//! Programs whose code stays in the file: what they do, what they read of it
//! and when, and what happens when it changes under them.

use std::borrow::Cow;
use std::ops::Range;
use std::sync::{Arc, Mutex};

use flick_vm::image::{ImageError, ImageSource, PreparedImage, execute_prepared_image_measured};
use flick_vm::reference::{Heap, HostMode, ProgramOutcome};
use flick_vm::session::render_value;

use crate::{NullSink, PROGRAM, image_of, reread, run_prepared, sandbox};

/// A file that notes what is read of it, and that a test can change.
#[derive(Debug)]
pub struct TestFile {
    len: usize,
    bytes: Mutex<Vec<u8>>,
    reads: Mutex<Vec<Range<usize>>>,
}

impl TestFile {
    pub fn of(bytes: Vec<u8>) -> Arc<Self> {
        Arc::new(Self {
            len: bytes.len(),
            bytes: Mutex::new(bytes),
            reads: Mutex::default(),
        })
    }

    fn take_reads(&self) -> Vec<Range<usize>> {
        self.reads.lock().expect("reads").split_off(0)
    }
}

impl ImageSource for TestFile {
    fn len(&self) -> usize {
        self.len
    }

    fn read(&self, at: Range<usize>) -> Result<Cow<'_, [u8]>, ImageError> {
        self.reads.lock().expect("reads").push(at.clone());
        match self.bytes.lock().expect("bytes").get(at) {
            Some(bytes) => Ok(Cow::Owned(bytes.to_vec())),
            None => Err(ImageError::Truncated("it is shorter now".into())),
        }
    }
}

fn file_of(source: &str) -> Arc<TestFile> {
    TestFile::of(reread(&image_of(source)).encode().expect("encode"))
}

fn open(file: &Arc<TestFile>) -> PreparedImage {
    let file: Arc<TestFile> = Arc::clone(file);
    PreparedImage::open(file).expect("a whole image")
}

#[test]
fn a_program_in_its_file_does_what_it_does_in_memory() {
    let (image, file) = (image_of(PROGRAM), file_of(PROGRAM));
    let limits = (0..400).step_by(7).map(Some).chain([None]).map(sandbox);
    for limits in limits {
        assert_eq!(
            run_prepared(open(&file), false, &limits),
            run_prepared(reread(&image), false, &limits),
            "{:?}",
            limits.limits.fuel
        );
    }
    // native code reads all of it first
    let all = sandbox(None);
    assert_eq!(
        run_prepared(open(&file), true, &all),
        run_prepared(reread(&image), true, &all)
    );
}

/// `rare` runs only for a list that is not there.
const TWO_WAYS: &str = r#"module Main exposing (main)

rare : List Int -> String
let rare xs = xs |> List.map (* 3) |> List.map show |> String.join "-"

common : List Int -> Int
let common xs = List.sum xs + List.length xs

let main =
  let xs = List.range 1 10
  if common xs > 1000 then rare xs else "small"
"#;

#[test]
fn a_run_reads_only_the_functions_that_it_calls() {
    let file = file_of(TWO_WAYS);
    let image = open(&file);
    let names = |code: usize| {
        let bytecode = image.bytecode();
        (bytecode.functions.params(code)).map(<[usize]>::len)
    };
    let count = (0..).take_while(|&code| names(code).is_some()).count();
    let is_unread = || {
        image
            .bytecode()
            .functions
            .in_memory()
            .all(|it| it.is_none())
    };
    assert!(is_unread(), "a start keeps no code");
    file.take_reads();
    let (value, _) = run_prepared(image.clone(), false, &sandbox(None));
    assert_eq!(value, "\"small\"");
    let reads = file.take_reads();
    // the code and the places in the source of each function, once
    let mut once = reads.clone();
    once.sort_by_key(|at| at.start);
    once.dedup();
    assert_eq!(once.len(), reads.len(), "nothing is read twice");
    assert!(reads.len() < 2 * count, "{} of {count}", reads.len() / 2);
}

#[test]
fn a_promise_not_to_allocate_keeps_its_code_in_memory() {
    let image = open(&file_of(PROGRAM));
    let functions = &image.bytecode().functions;
    let held: Vec<_> = functions.in_memory().flatten().collect();
    assert!(!held.is_empty(), "`gcd` cannot wait for its code");
    assert!(held.iter().all(|function| function.reserve.is_some()));
}

/// How a run of `image` ends, as text.
fn outcome(image: PreparedImage) -> String {
    let (mut heap, limits) = (Heap::new(), sandbox(None));
    let (sink, host) = (&mut NullSink, HostMode::Deterministic);
    let outcome =
        execute_prepared_image_measured(&mut heap, image, false, host, vec![], sink, &limits)
            .expect("a report")
            .0
            .outcome;
    match outcome {
        ProgramOutcome::Returned(value) => render_value(&heap, &value).expect("a value"),
        other => format!("{other:?}"),
    }
}

/// A program that survives a defect of its child, as `work 0` is.
const SUPERVISOR: &str = r#"module Main exposing (main)

work : Int -> Int
let work n =
  match List.range 1 n with
  | [] -> todo "no work"
  | [first, ..._] -> first + n

child : Int ->{Async} String
let child n = scope s {
  let fiber = Fiber.spawn s (fun _ -> ()) (task { work n })
  if Exit.is_success (Fiber.await_ fiber) then "done" else "defect"
}

main : Unit ->{Async} String
let main () = child 0 ++ ", " ++ child 3
"#;

const LOST: &str = "the file of the program changed";

#[test]
fn a_file_that_changes_under_a_program_stops_it() {
    let changes: [fn(&mut Vec<u8>); 3] = [
        |bytes| bytes.iter_mut().skip(144).for_each(|byte| *byte ^= 1),
        |bytes| bytes.truncate(200),
        Vec::clear,
    ];
    let file = file_of(PROGRAM);
    let whole = file.bytes.lock().expect("bytes").clone();
    for change in changes {
        let image = open(&file);
        change(&mut file.bytes.lock().expect("bytes"));
        let outcome = outcome(image);
        assert!(outcome.contains(LOST), "{outcome}");
        file.bytes.lock().expect("bytes").clone_from(&whole);
    }
}

/// A defect is a value for the parent of a fiber. The loss of code is none.
#[test]
fn a_program_cannot_survive_the_loss_of_its_file() {
    let file = file_of(SUPERVISOR);
    let normal = outcome(open(&file));
    assert_eq!(normal, "\"defect, done\"");
    let len = file.len();
    let mut stopped = 0;
    for at in (144..len).step_by(len / 300) {
        let image = open(&file);
        file.bytes.lock().expect("bytes")[at] ^= 1;
        let outcome = outcome(image);
        file.bytes.lock().expect("bytes")[at] ^= 1;
        if outcome != normal {
            assert!(outcome.contains(LOST), "{outcome}");
            stopped += 1;
        }
    }
    assert!(stopped > 10, "{stopped}");
}
