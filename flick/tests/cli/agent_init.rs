//! `flick agent init`: where it writes its section, what it leaves alone,
//! which file it picks and what it refuses.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::common::{self, flick_in};

pub const BEGIN: &str = "<!-- flick:begin -->";
const END: &str = "<!-- flick:end -->";
pub const LIB: &str = "schema-version = 1\n\n[project]\nkind = \"lib\"\n";
pub const SCRIPTED: &str = "schema-version = 1

[project]
kind = \"lib\"

[scripts]
ci = [\"@lint\", \"flick test\"]
lint = [\"flick fmt --check\", \"flick check --warnings-as-errors\"]

[lint]
max-nesting = 3
short-functions = \"warn\"
";

pub fn project(name: &str, files: &[(&str, &str)]) -> PathBuf {
    common::project(&format!("agent_init/{name}"), files)
}

/// The exit code, stdout and stderr of `flick agent init`.
pub fn init(dir: &Path, args: &[&str]) -> (Option<i32>, String, String) {
    let out = flick_in(dir, &[&["agent", "init"], args].concat());
    let text = |bytes| String::from_utf8(bytes).expect("utf-8");
    (out.status.code(), text(out.stdout), text(out.stderr))
}

pub fn read(dir: &Path) -> String {
    fs::read_to_string(dir.join("AGENTS.md")).expect("AGENTS.md")
}

/// The text `flick agent init` writes for a project with `manifest`.
pub fn section(name: &str, manifest: &str) -> String {
    let dir = project(name, &[("flick.toml", manifest)]);
    let (code, _, stderr) = init(&dir, &[]);
    assert_eq!(code, Some(0), "{stderr}");
    read(&dir)
}

#[test]
fn an_absent_file_is_created_and_a_second_run_changes_nothing() {
    let dir = project("absent", &[("flick.toml", LIB)]);
    let (code, stdout, stderr) = init(&dir, &[]);
    assert_eq!((code, stderr.as_str()), (Some(0), ""));
    assert_eq!(stdout, "Created AGENTS.md\n");
    let text = read(&dir);
    assert!(text.starts_with(&format!("{BEGIN}\n")), "{text}");
    assert!(text.ends_with(&format!("\n{END}\n")), "{text}");
    for said in [
        "flick fmt",
        "flick check",
        "flick test",
        "flick agent context",
        "flick check --fix",
        "List.map .email users",
        "List.find (_.owner.id == wanted) users",
    ] {
        assert!(text.contains(said), "no `{said}` in {text}");
    }
    assert!(!text.contains("[lint]"), "no policy is set: {text}");
    assert!(!text.contains("flick run"), "no script is there: {text}");

    let written = fs::metadata(dir.join("AGENTS.md")).and_then(|m| m.modified());
    let (code, stdout, _) = init(&dir, &[]);
    assert_eq!(
        (code, stdout.as_str()),
        (Some(0), "AGENTS.md is up to date\n")
    );
    assert_eq!(read(&dir), text);
    let again = fs::metadata(dir.join("AGENTS.md")).and_then(|m| m.modified());
    assert_eq!(
        again.expect("time"),
        written.expect("time"),
        "written again"
    );
}

#[test]
fn a_section_joins_a_teams_file_without_touching_it() {
    let lf = section("reference", LIB);
    let crlf = lf.replace('\n', "\r\n");
    let trimmed = |text: &str| text.trim_end().to_owned();
    for (name, before, after) in [
        ("line", "# Ours\n", format!("# Ours\n\n{lf}")),
        ("blank", "# Ours\n\n", format!("# Ours\n\n{lf}")),
        (
            "no_newline",
            "# Ours",
            format!("# Ours\n\n{}", trimmed(&lf)),
        ),
        ("empty", "", lf.clone()),
        (
            "crlf",
            "# Ours\r\nnotes\r\n",
            format!("# Ours\r\nnotes\r\n\r\n{crlf}"),
        ),
        (
            "crlf_no_newline",
            "# Ours\r\nnotes",
            format!("# Ours\r\nnotes\r\n\r\n{}", trimmed(&crlf)),
        ),
        ("bom", "\u{feff}# Ours\n", format!("\u{feff}# Ours\n\n{lf}")),
        ("only_bom", "\u{feff}", format!("\u{feff}{lf}")),
        (
            "mention",
            "The `<!-- flick:begin -->` line starts it.\n",
            format!("The `<!-- flick:begin -->` line starts it.\n\n{lf}"),
        ),
    ] {
        let dir = project(name, &[("flick.toml", LIB), ("AGENTS.md", before)]);
        let (code, stdout, stderr) = init(&dir, &[]);
        assert_eq!((code, stderr.as_str()), (Some(0), ""), "{name}");
        assert_eq!(stdout, "Added the Flick section to AGENTS.md\n", "{name}");
        assert_eq!(read(&dir), after, "{name}");
        let (_, stdout, _) = init(&dir, &[]);
        assert_eq!(stdout, "AGENTS.md is up to date\n", "{name}");
        assert_eq!(read(&dir), after, "{name}");
    }
}

#[test]
fn a_refresh_replaces_only_what_is_between_the_markers() {
    let lf = section("fresh", LIB);
    for (name, eol) in [("edited_lf", "\n"), ("edited_crlf", "\r\n")] {
        let around = |inside: &str| {
            let text = format!("\u{feff}# Ours\n\n{inside}\n  \nafter,\twith no newline");
            text.replace('\n', eol)
        };
        let edited = around(&format!("{BEGIN}\nby hand\n{END}"));
        let dir = project(name, &[("flick.toml", LIB), ("AGENTS.md", &edited)]);
        let (code, stdout, stderr) = init(&dir, &[]);
        assert_eq!((code, stderr.as_str()), (Some(0), ""));
        assert_eq!(stdout, "Updated the Flick section of AGENTS.md\n");
        assert_eq!(read(&dir), around(lf.trim_end()));
        assert_eq!(init(&dir, &[]).1, "AGENTS.md is up to date\n");
    }
}

#[test]
fn a_dry_run_prints_a_patch_and_writes_nothing() {
    for (name, before) in [
        ("dry_absent", None),
        ("dry_ours", Some("# Ours\n\nnotes")),
        (
            "dry_old",
            Some("a\nb\nc\nd\n<!-- flick:begin -->\nold\n<!-- flick:end -->\ne\nf\ng\nh"),
        ),
    ] {
        let mut files = vec![("flick.toml", LIB)];
        files.extend(before.map(|text| ("AGENTS.md", text)));
        let dir = project(name, &files);
        let (code, stdout, stderr) = init(&dir, &["--dry-run"]);
        assert_eq!((code, stderr.as_str()), (Some(0), ""), "{name}");
        let head = match before {
            None => "Would create AGENTS.md\n--- /dev/null\n+++ AGENTS.md\n@@ -0,0 +1,",
            Some(text) if text.contains(BEGIN) => {
                "Would update the Flick section of AGENTS.md\n--- AGENTS.md\n+++ AGENTS.md\n@@ -3,7 +3,"
            }
            Some(_) => {
                "Would add the Flick section to AGENTS.md\n--- AGENTS.md\n+++ AGENTS.md\n@@ -1,3 +1,"
            }
        };
        assert!(stdout.starts_with(head), "{name}: {stdout}");
        let left = fs::read_to_string(dir.join("AGENTS.md")).ok();
        assert_eq!(left.as_deref(), before, "{name}: written");

        // the patch makes what the command itself writes
        let patched = project(&format!("{name}_patched"), &files);
        fs::write(patched.join("init.patch"), &stdout).expect("patch");
        let applied = Command::new("git")
            // Windows checkouts turn every line ending into CRLF
            .args(["-c", "core.autocrlf=false", "apply", "-p0"])
            .args(["--whitespace=nowarn", "init.patch"])
            // no repository around it: paths are from the directory
            .env("GIT_CEILING_DIRECTORIES", patched.parent().expect("parent"))
            .current_dir(&patched)
            .output()
            .expect("git runs");
        assert!(applied.status.success(), "{name}: {applied:?}\n{stdout}");
        assert_eq!(init(&dir, &[]).0, Some(0));
        assert_eq!(read(&patched), read(&dir), "{name}");
        assert_eq!(
            init(&dir, &["--dry-run"]).1,
            "AGENTS.md is up to date\n",
            "{name}"
        );
    }
}

#[test]
fn broken_markers_stop_the_command_and_say_where() {
    for (name, text, message, place) in [
        (
            "no_end",
            "# Ours\n<!-- flick:begin -->\ntext\n",
            "`<!-- flick:begin -->` has no `<!-- flick:end -->` after it",
            "AGENTS.md:2:1",
        ),
        (
            "no_begin",
            "# Ours\n\n<!-- flick:end -->\n",
            "`<!-- flick:end -->` has no `<!-- flick:begin -->` before it",
            "AGENTS.md:3:1",
        ),
        (
            "swapped",
            "<!-- flick:end -->\n<!-- flick:begin -->\n",
            "`<!-- flick:end -->` has no `<!-- flick:begin -->` before it",
            "AGENTS.md:1:1",
        ),
        (
            "two",
            "<!-- flick:begin -->\n<!-- flick:end -->\n\n<!-- flick:begin -->\n<!-- flick:end -->\n",
            "a second `<!-- flick:begin -->`",
            "AGENTS.md:4:1",
        ),
        (
            "two_ends",
            "<!-- flick:begin -->\n<!-- flick:end -->\n<!-- flick:end -->\n",
            "a second `<!-- flick:end -->`",
            "AGENTS.md:3:1",
        ),
    ] {
        let dir = project(name, &[("flick.toml", LIB), ("AGENTS.md", text)]);
        for args in [&[][..], &["--dry-run"]] {
            let (code, stdout, stderr) = init(&dir, args);
            assert_eq!((code, stdout.as_str()), (Some(2), ""), "{name}: {stderr}");
            assert!(stderr.contains(message), "{name}: {stderr}");
            assert!(stderr.contains(place), "{name}: {stderr}");
            assert_eq!(read(&dir), text, "{name}");
        }
    }
}

#[test]
fn a_file_it_cannot_edit_safely_is_left_alone() {
    let dir = project(
        "directory",
        &[("flick.toml", LIB), ("AGENTS.md/a.txt", "a")],
    );
    let (code, _, stderr) = init(&dir, &[]);
    assert_eq!(code, Some(2), "{stderr}");
    assert!(stderr.contains("`AGENTS.md` is a directory"), "{stderr}");
    assert!(dir.join("AGENTS.md/a.txt").is_file());

    let dir = project("bytes", &[("flick.toml", LIB)]);
    let bytes = b"# Ours\ncaf\xe9\n";
    fs::write(dir.join("AGENTS.md"), bytes).expect("write");
    let (code, _, stderr) = init(&dir, &[]);
    assert_eq!(code, Some(2), "{stderr}");
    assert!(stderr.contains("AGENTS.md:2:4"), "{stderr}");
    assert!(stderr.contains("not valid UTF-8"), "{stderr}");
    assert_eq!(fs::read(dir.join("AGENTS.md")).expect("kept"), bytes);
}

#[cfg(unix)]
#[test]
fn links_are_not_followed_and_permissions_stay() {
    use std::os::unix::fs::{PermissionsExt, symlink};

    for (name, target) in [("link", "CLAUDE.md"), ("dangling", "GONE.md")] {
        let dir = project(name, &[("flick.toml", LIB), ("CLAUDE.md", "theirs\n")]);
        symlink(target, dir.join("AGENTS.md")).expect("symlink");
        let (code, _, stderr) = init(&dir, &[]);
        assert_eq!(code, Some(2), "{stderr}");
        assert!(
            stderr.contains("`AGENTS.md` is a symbolic link"),
            "{stderr}"
        );
        assert_eq!(
            fs::read_link(dir.join("AGENTS.md")).expect("link"),
            Path::new(target)
        );
        let theirs = fs::read_to_string(dir.join("CLAUDE.md")).expect("target");
        assert_eq!(theirs, "theirs\n");
        assert!(!dir.join("GONE.md").exists());
    }

    let dir = project(
        "linked_twice",
        &[("flick.toml", LIB), ("AGENTS.md", "ours\n")],
    );
    fs::hard_link(dir.join("AGENTS.md"), dir.join("copy.md")).expect("hard link");
    let (code, _, stderr) = init(&dir, &[]);
    assert_eq!(code, Some(2), "{stderr}");
    assert!(stderr.contains("multiple hard links"), "{stderr}");
    assert_eq!(read(&dir), "ours\n");

    let dir = project("mode", &[("flick.toml", LIB), ("AGENTS.md", "ours\n")]);
    let file = dir.join("AGENTS.md");
    fs::set_permissions(&file, fs::Permissions::from_mode(0o640)).expect("mode");
    assert_eq!(init(&dir, &[]).0, Some(0));
    let mode = fs::metadata(&file).expect("file").permissions().mode();
    assert_eq!(mode & 0o777, 0o640);
}

#[test]
fn a_workspace_has_one_file_at_its_root_unless_a_package_is_named() {
    let files = [
        (
            "flick.toml",
            "schema-version = 1\n\n[workspace]\nmembers = [\"app\", \"lib\"]\n\n[scripts]\nci = \"flick check\"\n",
        ),
        ("app/flick.toml", SCRIPTED),
        ("app/src/Main.fl", "module Main exposing ()\n"),
        ("lib/flick.toml", LIB),
        ("lib/AGENTS.md", "theirs\n"),
        ("notes/a.md", ""),
        ("other/flick.toml", LIB),
    ];
    let written = |dir: &Path| {
        ["", "app", "lib", "notes", "other", "app/src"]
            .into_iter()
            .filter(|at| {
                fs::read_to_string(dir.join(at).join("AGENTS.md")).is_ok_and(|t| t.contains(BEGIN))
            })
            .collect::<Vec<_>>()
    };
    for (name, from, args, at) in [
        ("root", "", &[][..], ""),
        ("member", "app", &[], ""),
        ("nested", "app/src", &[], ""),
        ("beside", "notes", &[], ""),
        ("no_member", "other", &[], "other"),
        ("package", "", &["--package", "app"], "app"),
        ("package_inside", "lib", &["--package", "app"], "app"),
        ("project", "", &["--project", "app"], "app"),
        (
            "manifest",
            "app",
            &["--project", "../app/flick.toml"],
            "app",
        ),
        ("root_by_path", "app", &["--project", ".."], ""),
    ] {
        let dir = project(&format!("workspace_{name}"), &files);
        let (code, stdout, stderr) = init(&dir.join(from), args);
        assert_eq!((code, stderr.as_str()), (Some(0), ""), "{name}: {stdout}");
        assert_eq!(written(&dir), [at], "{name}: {stdout}");
        let theirs = fs::read_to_string(dir.join("lib/AGENTS.md")).expect("theirs");
        assert_eq!(theirs, "theirs\n", "{name}");
        let text = read(&dir.join(at));
        assert_eq!(
            text.contains("flick run ci"),
            at != "other",
            "{name}: {text}"
        );
        assert_eq!(text.contains("max-nesting"), at == "app", "{name}: {text}");
    }
}

#[test]
fn outside_a_project_there_is_nothing_to_write() {
    // the directory of the tests is inside this repository, which has no manifest
    let dir = project("outside", &[("a.md", "")]);
    for args in [&[][..], &["--project", "gone"]] {
        let (code, _, stderr) = init(&dir, args);
        assert_eq!(code, Some(2), "{stderr}");
        assert!(stderr.contains("FLICK-P008"), "{stderr}");
        assert!(!dir.join("AGENTS.md").exists());
    }
}
