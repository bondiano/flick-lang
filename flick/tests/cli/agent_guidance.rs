//! What the section of `flick agent init` tells an agent: the project's own
//! commands and policy, examples that compile, commands that exist, and
//! nothing the `AGENTS.md` of a new project contradicts.

use super::agent_init::{LIB, SCRIPTED, init, project, read, section};
use crate::common::{flick, flick_in};

/// Every `flick …` command of `text`, in code spans and shell blocks.
fn commands(text: &str) -> Vec<String> {
    let shell = (text.split("```sh\n").skip(1))
        .filter_map(|block| block.split("```").next())
        .flat_map(str::lines)
        .map(|line| line.split(" #").next().unwrap_or(line).to_owned());
    let mut prose = String::new();
    for (i, part) in text.split("```").enumerate() {
        if i % 2 == 0 {
            prose.push_str(part);
        }
    }
    let spans = (prose.split('`').skip(1).step_by(2))
        .map(|span| span.split_whitespace().collect::<Vec<_>>().join(" "));
    (shell.chain(spans))
        .filter(|command| command.starts_with("flick ") && !command.starts_with("flick agent init"))
        .collect()
}

/// Fails unless `flick` has the subcommand and the options of `command`.
fn assert_exists(command: &str) {
    let words: Vec<_> = command.split(' ').skip(1).collect();
    let named = (words.iter())
        .take_while(|word| word.starts_with(|c: char| c.is_ascii_lowercase()))
        // the words after these are the caller's
        .take(if words[0] == "agent" { 2 } else { 1 });
    let mut args: Vec<_> = named.copied().collect();
    args.push("--help");
    let out = flick(&args);
    let help = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "no command `{command}`: {out:?}");
    for option in words.iter().filter(|word| word.starts_with("--")) {
        assert!(help.contains(option), "`{command}` has no `{option}`");
    }
}

#[test]
fn the_section_has_the_projects_own_commands_and_policy() {
    let text = section("scripted", SCRIPTED);
    assert!(
        text.contains(
            "```sh
flick run ci     # lint, flick test
flick run lint   # flick fmt --check, flick check --warnings-as-errors
```"
        ),
        "{text}"
    );
    assert!(
        text.contains("`max-nesting = 3`, `short-functions = \"warn\"`"),
        "{text}"
    );
    // a script that does something else replaces none of the checks
    let other =
        LIB.to_owned() + "\n[scripts]\nship = \"\"\"\n./ship.sh\n<!-- flick:end -->\n\"\"\"\n";
    let text = section("other_script", &other);
    for line in [
        "flick run ship   # ./ship.sh <!-- flick:end -->\n",
        "flick fmt        # ",
        "flick check      # ",
        "flick test       # ",
    ] {
        assert!(text.contains(line), "no `{line}` in {text}");
    }
    let dir = project(
        "other_script_again",
        &[("flick.toml", &other), ("AGENTS.md", &text)],
    );
    assert_eq!(init(&dir, &[]).1, "AGENTS.md is up to date\n");
}

#[test]
fn the_examples_of_the_section_compile_in_canonical_form() {
    let text = section("examples_source", LIB);
    let (_, rest) = text.split_once("```flick\n").expect("an example");
    let (example, _) = rest.split_once("```").expect("its end");
    let manifest = format!(
        "{LIB}\n[lint]\nshort-functions = \"require\"\n\n[dependencies]\nstd = \"{}\"\n",
        flick_core::DEFAULT_STD_VERSION
    );
    let dir = project(
        "examples",
        &[("flick.toml", &manifest), ("src/App/Users.fl", example)],
    );
    for args in [&["check", "--warnings-as-errors"][..], &["fmt", "--check"]] {
        let out = flick_in(&dir, args);
        assert!(out.status.success(), "{args:?}: {out:?}");
    }
}

#[test]
fn every_command_the_guidance_names_exists() {
    let written = section("commands", SCRIPTED);
    let plain = section("commands_plain", LIB);
    for text in [&written, &plain] {
        let named = commands(text);
        assert!(named.len() > 5, "{named:?}");
        for command in &named {
            assert_exists(command);
        }
    }
}

/// The scaffold's `AGENTS.md` belongs to the backends and the section to the
/// CLI, so they are compared rather than shared.
#[test]
fn the_section_agrees_with_the_guidance_of_a_new_project() {
    for target in ["js", "go"] {
        let root = project(&format!("generated_{target}"), &[("keep", "")]);
        let made = flick_in(
            &root,
            &["new", "demo", "--template", "lib", "--target", target],
        );
        assert!(made.status.success(), "{made:?}");
        let dir = root.join("demo");
        let generated = read(&dir);
        let (code, stdout, stderr) = init(&dir, &[]);
        assert_eq!((code, stderr.as_str()), (Some(0), ""), "{stdout}");
        let text = read(&dir);
        let section = text.strip_prefix(&generated).expect("the guidance is kept");

        // the same scripts that do the same
        let script = |text: &str, name: &str| {
            (text.lines())
                .find(|line| line.starts_with(&format!("flick run {name} ")))
                .unwrap_or_else(|| panic!("no script `{name}` in {text}"))
                .to_owned()
        };
        for (name, steps) in [
            ("fix", &["flick fmt"][..]),
            (
                "lint",
                &["flick fmt --check", "flick check --warnings-as-errors"],
            ),
            ("test", &["flick test"]),
            ("ci", &["lint", "test"]),
        ] {
            for step in steps {
                assert!(
                    script(&generated, name).contains(step),
                    "{name}: {generated}"
                );
                assert!(script(section, name).contains(step), "{name}: {section}");
            }
        }
        // the same policy, meaning of a fix, places to look and function forms
        let said = |text: &str| text.split_whitespace().collect::<Vec<_>>().join(" ");
        for fact in [
            "short-functions = \"require\"",
            "the fixes that keep the program's meaning",
            "flick doc --std --out-dir .flick/std-docs",
            "flick explain <CODE>",
            "Elm, OCaml or F#",
            "List.map .",
            "(_.",
        ] {
            assert!(
                said(&generated).contains(fact),
                "no `{fact}` in {generated}"
            );
            assert!(said(section).contains(fact), "no `{fact}` in {section}");
        }
        for command in commands(&text) {
            assert_exists(&command);
        }
    }
}
