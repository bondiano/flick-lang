//! The sources a scenario runs: the package `device`, the example and the
//! programs of this crate. Each test uses a part of this module.
#![allow(dead_code)]

use std::fs;
use std::path::{Path, PathBuf};

use flick_vm::image::VmImage;

use crate::embed_rust_support::compile_library_image;

pub(crate) type Sources = Vec<(String, String)>;

pub(crate) fn root() -> PathBuf {
    (Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(2))
        .expect("the repository")
        .to_owned()
}

fn collect(directory: &Path, out: &mut Sources) {
    let entries = fs::read_dir(directory).expect("a directory of sources");
    for path in entries.map(|entry| entry.expect("an entry").path()) {
        if path.is_dir() {
            collect(&path, out);
        } else if path.extension().is_some_and(|it| it == "fl") {
            let text = fs::read_to_string(&path).expect("a source");
            out.push((path.display().to_string(), text));
        }
    }
}

pub(crate) fn sources() -> Sources {
    let mut files = Sources::new();
    for package in [
        "packages/device",
        "examples/threshold",
        "vm/embedded-test/programs",
    ] {
        collect(&root().join(package).join("src"), &mut files);
    }
    files.sort();
    files
}

pub(crate) fn borrowed(files: &Sources) -> Vec<(&str, &str)> {
    (files.iter())
        .map(|(path, text)| (path.as_str(), text.as_str()))
        .collect()
}

/// The JSON of a scenario.
pub(crate) fn scenario(name: &str) -> String {
    let path = root().join(format!("vm/embedded-test/scenarios/{name}.json"));
    fs::read_to_string(path).expect(name)
}

pub(crate) fn image() -> VmImage {
    compile_library_image(&borrowed(&sources()))
}
