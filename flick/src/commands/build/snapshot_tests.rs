use std::{env, fs, process};

use clap::Parser;
use flick_core::diagnostics::codes;
use flick_core::project::Host;

use super::BuildCommand;
use crate::args::{CommandArguments, Commands};
use crate::command::Command;
use crate::progress::Mode;
use crate::sources::FsHost;

#[test]
fn build_diagnostics_from_a_replaced_source_snapshot_are_discarded() {
    let dir = env::temp_dir().join(format!("flick-diagnostic-revision-{}", process::id()));
    fs::create_dir_all(dir.join("src")).expect("project");
    let dir = fs::canonicalize(dir).expect("canonical project");
    fs::write(
        dir.join("flick.toml"),
        "schema-version = 1\n[project]\nkind = \"lib\"\n",
    )
    .expect("manifest");
    let path = dir.join("src/Value.fl");
    let invalid = "module Value exposing (answer)\nanswer : Int\nlet answer = \"old revision\"\n";
    fs::write(&path, invalid).expect("invalid revision");
    let args =
        CommandArguments::parse_from(["flick", "--project", dir.to_str().expect("path"), "build"]);
    let Commands::Build(options) = args.cmd else {
        unreachable!()
    };
    let command = BuildCommand::new(options, args.global.project, Some(Mode::Hidden));
    let before = command.run();
    assert!(
        before.diagnostics.iter().any(|d| d.code == codes::T003),
        "{:?}",
        before.diagnostics
    );

    let old = FsHost::snapshot();
    assert_eq!(old.read(&path).expect("pinned file"), invalid.as_bytes());
    fs::write(
        &path,
        "module Value exposing (answer)\nanswer : Int\nlet answer = 7\n",
    )
    .expect("new revision");
    assert_eq!(old.read(&path).expect("same revision"), invalid.as_bytes());
    let outdated = command.build_from(&old);
    assert_eq!(outdated.diagnostics.len(), 1, "{:?}", outdated.diagnostics);
    assert_eq!(outdated.diagnostics[0].code, codes::P013);
    assert!(outdated.diagnostics[0].message.contains("inputs changed"));
    assert_eq!(
        outdated.sources.files().count(),
        0,
        "old spans cannot be published"
    );
    let fresh = command.run();
    assert!(fresh.diagnostics.is_empty(), "{:?}", fresh.diagnostics);
    fs::remove_dir_all(dir).expect("cleanup");
}
