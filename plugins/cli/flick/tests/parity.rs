//! Exercise the Flick CLI implementation through the production component
//! host. Rendered syntax compares source origins and holes as well as text.
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Arc;
use std::{env, fs};

use flick_core::plugin::render::{Rendered, render};
use flick_core::plugin::source::BlockSource;
use flick_core::plugin::{Expander, Failure, blocks_under, derive, first_party};
use flick_core::source::FileId;
use flick_core::syntax::{self, kind::SyntaxKind};
use flick_plugin::{Arena, Block, Diagnostic};

fn build_and_load(root: &Path) -> Arc<dyn Expander> {
    let dir = root.join("plugins/cli/flick");
    let mut build = if let Some(bin) = env::var_os("FLICK_BIN") {
        Command::new(bin)
    } else {
        let mut cargo = Command::new(env!("CARGO"));
        cargo.args(["run", "--locked", "--quiet", "-p", "flick", "--"]);
        cargo
    };
    let result = build
        .current_dir(root)
        .env("FLICK_STD_PATH", root.join("packages/std"))
        .arg("--project")
        .arg(&dir)
        .args(["--offline", "build"])
        .output()
        .expect("build the Flick CLI component");
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    super::plugin("cli", Some(&dir.join("dist/component.wasm"))).expect("load the Flick CLI plugin")
}

fn observe(block: &Block, result: Result<Arena, Failure>) -> Result<Rendered, Vec<Diagnostic>> {
    match result {
        Ok(arena) => Ok(render(&arena, block.whole().end, block.place, &[]).expect("render arena")),
        Err(Failure::Refused(diagnostics)) => Err(diagnostics),
        Err(Failure::Broken(reason)) => panic!("plugin execution failed: {reason}"),
    }
}

fn sources(source: &str) -> Vec<BlockSource> {
    let file = FileId::default();
    let catalog = Arc::new(first_party::head_catalog().clone());
    let tree = syntax::parse_with_catalog(source, file, &catalog).tree;
    let mut nodes = Vec::new();
    blocks_under(&tree, &mut nodes);
    nodes
        .into_iter()
        .filter_map(|node| {
            let block =
                BlockSource::new(Arc::from(source), file, node, Arc::from(["cli".to_owned()]))?
                    .in_module("App", &tree)
                    .with_catalog(Arc::clone(&catalog));
            (block.block().head == "cli").then_some(block)
        })
        .collect()
}

fn compare_blocks(text: &str, native: &dyn Expander, guest: &dyn Expander, editor: bool) -> usize {
    let mut count = 0;
    for (mut a, mut b) in sources(text).into_iter().zip(sources(text)) {
        let block = a.block();
        let expected = observe(&block, native.expand(&block, &[], &mut a));
        let actual = observe(&block, guest.expand(&block, &[], &mut b));
        assert_eq!(
            actual, expected,
            "expansion or diagnostic for {}",
            block.text
        );
        assert_eq!(b.diagnostics, a.diagnostics, "diagnostics from the parser");
        assert_eq!(
            guest.format(&block, &[], &mut b).expect("format hook"),
            native.format(&block, &[], &mut a).expect("format hook"),
            "formatted pieces"
        );
        if editor {
            assert_eq!(
                guest.highlight(&block, &[]).expect("highlight hook"),
                native.highlight(&block, &[]).expect("highlight hook")
            );
            let mut offsets = vec![0, block.body, block.whole().end, block.whole().end + 1];
            for t in &block.tokens {
                offsets.extend([t.span.start, t.span.end]);
            }
            offsets.sort_unstable();
            offsets.dedup();
            for offset in offsets {
                assert_eq!(
                    guest.hover(&block, &[], offset, &[]).expect("hover hook"),
                    native.hover(&block, &[], offset, &[]).expect("hover hook"),
                    "hover at {offset} of {}",
                    block.text
                );
                assert_eq!(
                    guest
                        .complete(&block, &[], offset, false, &mut b)
                        .expect("complete hook"),
                    native
                        .complete(&block, &[], offset, false, &mut a)
                        .expect("complete hook"),
                    "completion at {offset} of {}",
                    block.text
                );
            }
        }
        count += 1;
    }
    count
}

fn compare_derives(native: &dyn Expander, guest: &dyn Expander) {
    for (declaration, wraps) in [
        ("type Color = Red | GreenLight | HTTP2Server", false),
        ("type Number = No | Yes Int", false),
        ("type Port = Port Int", true),
        (
            "untagged type Color = Light = \"licht\" | Dark = \"dunkel\"",
            false,
        ),
    ] {
        let file = FileId::default();
        let text = format!("module App exposing (..)\n\n{declaration}\n");
        let tree = syntax::parse(&text, file).tree;
        let decl = tree
            .nodes()
            .find(|n| n.kind == SyntaxKind::TypeDecl)
            .expect("type declaration");
        let mut a =
            BlockSource::declaration(Arc::from(text.as_str()), file, decl, Arc::from([]), true);
        let mut b =
            BlockSource::declaration(Arc::from(text.as_str()), file, decl, Arc::from([]), true);
        let block = a.block();
        let mut target = derive::target(decl, &text, block.clone(), None).expect("derive target");
        if wraps {
            target.wraps = Some(target.cases[0].fields[0].clone());
        }
        for class in ["Cli.Value", "App.Unknown"] {
            let expected = observe(
                &block,
                native.derive(&target, class, None, &[], &[], &mut a),
            );
            let actual = observe(&block, guest.derive(&target, class, None, &[], &[], &mut b));
            assert_eq!(actual, expected, "{class} for {declaration}");
        }
    }
}

#[test]
#[ignore = "needs prebuilt Flick CLI plugin component: run `just wasm-plugins`"]
fn cli_flick_matches_native() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let guest = build_and_load(&root);
    let native = first_party::plugin("std").expect("linked CLI reference");
    let metadata = guest.metadata().expect("component metadata");
    assert_eq!(metadata.heads.len(), 1);
    assert_eq!(metadata.heads[0].head, "cli");
    assert_eq!(metadata.heads[0].module, "Cli");
    assert_eq!(metadata.derives, ["Cli.Value"]);
    let sample = "module App exposing (..)\n\nimport Cli\n\nlet c = cli \"greet\" {\n  description \"🚀\"\n  /// In capitals\n  flag loud \"l\" : Bool\n  flag times : Float = 1\n  arg name : Option String\n  handle fun { loud; times; name } -> ()\n}\n";
    assert_eq!(compare_blocks(sample, &*native, &*guest, true), 1);
    for command in [
        "cli \"tool\" { subcommand greet; subcommand version }",
        "cli \"x\" { flag help : Bool; arg a : List String; arg b : String }",
        "cli { handle f }",
        "cli \"x\" { flag : Bool }",
        "cli \"x\" { arg input \"i\" : String; handle f }",
        "cli \"x\" { flag foo : String; flag foo : Bool; handle f }",
        "cli \"x\" { unknown }",
    ] {
        let source = format!("module App exposing (..)\n\nimport Cli\n\nlet c = {command}\n");
        assert_eq!(compare_blocks(&source, &*native, &*guest, false), 1);
    }
    let mut from_files = 0;
    for dir in [
        "tests/check/pass/cli",
        "tests/check/fail/cli",
        "tests/run/stdlib/cli",
    ] {
        for entry in root.join(dir).read_dir().expect("fixture directory") {
            let path = entry.expect("fixture").path();
            if path.extension().is_some_and(|ext| ext == "fl") {
                let text = fs::read_to_string(path).expect("fixture source");
                from_files += compare_blocks(&text, &*native, &*guest, false);
            }
        }
    }
    assert!(from_files >= 10, "{from_files} existing cli blocks");
    println!("compared {from_files} CLI blocks from the existing checker and runtime suites");
    compare_derives(&*native, &*guest);
}
