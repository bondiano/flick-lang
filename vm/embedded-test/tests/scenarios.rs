//! Every scenario on the simulated board, and what the board does not let pass.

#[path = "../../flick-vm/tests/embed_rust_support/mod.rs"]
mod embed_rust_support;

use std::env;
use std::fs;
use std::path::{Path, PathBuf};

use embed_rust_support::compile_library_image;
use flick_embedded_test::{Report, Scenario, run};
use flick_vm::image::VmImage;

/// Enough for each program to run until it waits.
const WHOLE: u64 = 1_000_000;

fn root() -> PathBuf {
    (Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(2))
        .expect("the repository")
        .to_owned()
}

fn sources(directory: &Path, out: &mut Vec<(String, String)>) {
    let entries = fs::read_dir(directory).expect("a directory of sources");
    for path in entries.map(|entry| entry.expect("an entry").path()) {
        if path.is_dir() {
            sources(&path, out);
        } else if path.extension().is_some_and(|it| it == "fl") {
            let text = fs::read_to_string(&path).expect("a source");
            out.push((path.display().to_string(), text));
        }
    }
}

fn image() -> VmImage {
    let mut files = Vec::new();
    for package in [
        "packages/device",
        "examples/threshold",
        "vm/embedded-test/programs",
    ] {
        sources(&root().join(package).join("src"), &mut files);
    }
    files.sort();
    let files: Vec<(&str, &str)> = (files.iter())
        .map(|(path, text)| (path.as_str(), text.as_str()))
        .collect();
    compile_library_image(&files)
}

fn scenario(name: &str) -> String {
    let path = root().join(format!("vm/embedded-test/scenarios/{name}.json"));
    fs::read_to_string(path).expect(name)
}

fn play(image: &VmImage, text: &str) -> Result<Report, String> {
    run(image, &Scenario::parse(text)?, WHOLE)
}

#[test]
fn every_scenario_leaves_its_trace() {
    let image = image();
    let directory = root().join("vm/embedded-test/scenarios");
    let mut paths: Vec<PathBuf> = (fs::read_dir(directory).expect("scenarios"))
        .map(|entry| entry.expect("an entry").path())
        .collect();
    paths.sort();
    let mut failures = Vec::new();
    let mut reports = Vec::new();
    for path in &paths {
        let name = path.file_stem().expect("a name").to_string_lossy();
        // slices as short as these must not change what happens
        for fuel in [WHOLE, 40] {
            let text = fs::read_to_string(path).expect("a scenario");
            match Scenario::parse(&text).and_then(|it| run(&image, &it, fuel)) {
                Ok(report) if fuel == WHOLE => reports.push(report),
                Ok(_) => {}
                Err(error) => failures.push(format!("{name}, slices of {fuel}: {error}")),
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
    if let Some(path) = env::var_os("FLICK_EMBEDDED_REPORT") {
        let json = serde_json::to_string_pretty(&reports).expect("plain data");
        fs::write(path, json).expect("the report");
    }
}

/// `edit` of a scenario that holds must make it fail with `expected`.
fn refused(image: &VmImage, name: &str, (from, to): (&str, &str), expected: &str) {
    let text = scenario(name);
    assert!(text.contains(from), "{name} has no {from}");
    let error = play(image, &text.replacen(from, to, 1)).expect_err(expected);
    assert!(error.contains(expected), "{error}");
}

#[test]
fn a_run_that_differs_from_its_scenario_fails() {
    let image = image();
    let refused = |name, edit, expected| refused(&image, name, edit, expected);
    // the program does something the trace does not have
    refused(
        "pins",
        ("    \"0 pin 7 busy\",\n", ""),
        "line 2 of the trace is `0 pin 7 busy`, expected `0 pin 9 missing`",
    );
    // an event that nobody takes
    refused(
        "threshold",
        ("{ \"block\": 0 }", "{ \"block\": 0 }, { \"send\": 9 }"),
        "only 8 bytes are in the queue",
    );
    refused(
        "deadlines",
        ("{ \"advance\": 2500 }", "{ \"block\": 0 }"),
        "nobody asked the sensor for a block",
    );
    // a call that goes on, or ends otherwise
    refused(
        "threshold",
        ("    { \"block\": 128 },\n", ""),
        "the call has not ended",
    );
    refused(
        "sensor-problems",
        ("disconnected, 28", "disconnected, 27"),
        "the call `returned timeout, disconnected, 28`",
    );
    // a transfer that is never finished
    refused("given-up", ("    { \"block\": 192 },\n", ""), "step 4");
}
