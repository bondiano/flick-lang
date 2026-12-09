//! Two sets of implicit packages in one process, as an editor serving two
//! projects that declare different `std` releases: each world checks the
//! built-in modules of its own packages, the threads a check starts work in
//! the world of their parent, and an untrusted `std` is built in nowhere.
//! Worlds are kept for the process, so this file is its own test program.

#![cfg(feature = "native-project")]

use std::io;
use std::path::{Path, PathBuf};
use std::{env, thread};

use flick_core::diagnostics::{Diagnostic, Severity};
use flick_core::implicit_packages::IMPLICIT_PACKAGES;
use flick_core::project::{self, Host};
use flick_core::source::SourceMap;
use flick_core::types::{self, ImplicitPackage};
use flick_core::world::{World, current_world, enter_world};

const EXTRA: &str = "module Std.Extra exposing (answer)\n\nanswer : Int\nlet answer = 42\n";

const MAIN: &str =
    "module Main exposing (main)\n\nimport Std.Extra\n\nmain : Int\nlet main = Std.Extra.answer\n";

struct Program;

impl Host for Program {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        if path == Path::new("/Main.fl") {
            Ok(MAIN.as_bytes().to_vec())
        } else {
            Err(io::ErrorKind::NotFound.into())
        }
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }
}

/// The implicit packages of this checkout, as `FLICK_STD_PATH` names them.
fn checkout() -> Vec<ImplicitPackage> {
    let std = PathBuf::from(env::var_os("FLICK_STD_PATH").expect("cargo names the std here"));
    let siblings = std.parent().expect("the packages").to_path_buf();
    (IMPLICIT_PACKAGES.iter())
        .map(|name| {
            let dir = if *name == IMPLICIT_PACKAGES[0] {
                std.clone()
            } else {
                siblings.join(name)
            };
            types::read_package(name, &dir).expect("an implicit package")
        })
        .collect()
}

fn errors_of_main() -> Vec<Diagnostic> {
    let mut sources = SourceMap::default();
    let (diagnostics, _) =
        project::compile(&Program, &mut sources, None, &[PathBuf::from("/Main.fl")]);
    diagnostics
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .collect()
}

#[test]
fn each_world_builds_in_its_own_packages() {
    // the first world: this checkout's packages, read from `FLICK_STD_PATH`
    assert_eq!(current_world(), World::FIRST);
    let first = types::builtins().len();
    assert_eq!(types::implicit_package_of("Std.Extra"), None);
    assert!(!errors_of_main().is_empty(), "no `Std.Extra` in the first");

    // the same packages enter the same world
    assert_eq!(types::enter_packages(checkout()), Ok(World::FIRST));

    // another release of `std`, with one module more
    let mut packages = checkout();
    packages[0]
        .modules
        .push(("Std.Extra".to_owned(), EXTRA.to_owned()));
    let other = types::enter_packages(packages).expect("a second world");
    assert_ne!(other, World::FIRST);
    // checked on every core, each thread in this world
    assert_eq!(types::builtins().len(), first + 1);
    assert_eq!(types::implicit_package_of("Std.Extra"), Some("std"));
    let errors = errors_of_main();
    assert!(errors.is_empty(), "{errors:?}");

    // the first world is as it was, also for a thread that enters it
    enter_world(World::FIRST);
    assert_eq!(types::builtins().len(), first);
    assert!(!errors_of_main().is_empty());
    let seen = thread::spawn(move || {
        enter_world(other);
        types::implicit_package_of("Std.Extra")
    });
    assert_eq!(seen.join().expect("the thread"), Some("std"));
    assert_eq!(types::implicit_package_of("Std.Extra"), None);

    // an untrusted `std` is built in nowhere and loads as a source package
    let mut packages = checkout();
    packages[0] = ImplicitPackage {
        name: "std".to_owned(),
        untrusted: true,
        ..ImplicitPackage::default()
    };
    types::enter_packages(packages).expect("a third world");
    assert!(types::is_untrusted_package("std"));
    assert_eq!(types::implicit_package_of("Bytes"), None);
    assert_eq!(types::implicit_package_of("Stream.Core"), Some("stream"));
    enter_world(World::FIRST);
    assert!(!types::is_untrusted_package("std"));
    assert_eq!(types::implicit_package_of("Bytes"), Some("std"));
}
