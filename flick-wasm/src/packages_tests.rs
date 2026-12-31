//! The offered packages follow from the official packages' manifests and
//! modules: their `when` conditions and the host services they ask for.

use std::fs;
use std::path::PathBuf;

use flick_core::implicit_packages::{STD, official_packages};
use flick_core::syntax::when;

use super::{PLAYGROUND, REPL, names, selection};

/// The tags of a program of the playground: JavaScript on Flick's own
/// runtime, in a browser.
const BROWSER: &[&str] = &["js", "browser", "rt"];

/// The tags of a phrase of the browser REPL.
const VM: &[&str] = &["vm"];

struct Module {
    name: String,
    when: Option<String>,
    text: String,
}

fn dir(package: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../packages")
        .join(package)
}

fn modules(package: &str) -> Vec<Module> {
    let src = dir(package).join("src");
    let list = fs::read_to_string(src.join("modules.txt")).expect("a module list");
    (list.lines().map(str::trim))
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .map(|name| {
            let path = src.join(format!("{}.fl", name.replace('.', "/")));
            let text = fs::read_to_string(&path).expect("a module listed is there");
            let when = (text.lines())
                .take_while(|line| !line.starts_with("module "))
                .find_map(|line| line.strip_prefix("@when "))
                .map(|condition| condition.trim().trim_matches('"').to_owned());
            Module {
                name: name.to_owned(),
                when,
                text,
            }
        })
        .collect()
}

/// The `when` of the package's manifest.
fn manifest_when(package: &str) -> Option<String> {
    let text = fs::read_to_string(dir(package).join("flick.toml")).expect("a manifest");
    text.lines().find_map(|line| {
        let value = line
            .trim()
            .strip_prefix("when")?
            .trim_start()
            .strip_prefix('=')?;
        Some(value.trim().trim_matches('"').to_owned())
    })
}

fn holds(condition: Option<&str>, tags: &[&str]) -> bool {
    condition.is_none_or(|c| {
        when::parse(c)
            .expect("a valid condition")
            .eval(&|tag| tags.contains(&tag))
    })
}

/// The services of `Host` that `text` names: `Console` of `Host.Console`.
fn host_services(text: &str) -> Vec<&str> {
    (text.match_indices("Host."))
        .filter(|(at, _)| !text[..*at].ends_with(|c: char| c.is_alphanumeric() || c == '_'))
        .filter_map(|(at, _)| {
            let rest = &text[at + "Host.".len()..];
            let end = rest
                .find(|c: char| !c.is_alphanumeric() && c != '_')
                .unwrap_or(rest.len());
            Some(&rest[..end]).filter(|name| name.starts_with(char::is_uppercase))
        })
        .collect()
}

/// The service of `Host.Live` a page cannot give, which the runners of the
/// playground give the others of: a browser starts no child process.
const NOT_IN_A_BROWSER: &str = "Process";

/// A package whose phrases would run, which the browser REPL does not load:
/// its plugin is a component of its own beside the compiler.
const NOT_IN_THE_REPL: &str = "machine";

/// Whether a program of the playground can use `package`: it holds for the
/// browser and asks for no service a page lacks. `std` declares the services
/// of `Host`, so its modules name every one.
fn in_browser(package: &str) -> bool {
    let modules = modules(package);
    holds(manifest_when(package).as_deref(), BROWSER)
        && modules.iter().any(|m| holds(m.when.as_deref(), BROWSER))
        && (package == STD
            || (modules.iter().flat_map(|m| host_services(&m.text)))
                .all(|service| service != NOT_IN_A_BROWSER))
}

/// Whether a phrase of the browser REPL can use `package`: a browser one
/// whose modules hold for the VM, the runners of other platforms aside.
fn on_vm(package: &str) -> bool {
    in_browser(package)
        && holds(manifest_when(package).as_deref(), VM)
        && (modules(package).iter())
            .filter(|m| !m.name.starts_with("Runner."))
            .all(|m| holds(m.when.as_deref(), VM))
}

#[test]
fn the_playground_offers_the_packages_that_hold_in_a_browser() {
    let mut derived: Vec<&str> = official_packages().filter(|p| in_browser(p)).collect();
    derived.sort_unstable();
    let mut offered = PLAYGROUND.to_vec();
    offered.sort_unstable();
    assert_eq!(derived, offered);
}

#[test]
fn the_repl_offers_the_browser_packages_that_hold_on_the_vm() {
    let derived: Vec<&str> = (official_packages())
        .filter(|p| on_vm(p) && *p != NOT_IN_THE_REPL)
        .collect();
    assert_eq!(derived, REPL);
}

#[test]
fn an_offered_package_uses_only_offered_ones() {
    for offered in [PLAYGROUND, REPL] {
        assert_eq!(selection(offered, &names(offered)), offered);
    }
}

#[test]
fn a_selection_keeps_what_is_offered_with_what_it_uses() {
    let asked = names(&["http", "process", "nope"]);
    assert_eq!(selection(PLAYGROUND, &asked), ["std", "stream", "http"]);
    assert_eq!(
        selection(PLAYGROUND, &names(&["ui"])),
        ["std", "stream", "ui"]
    );
    assert_eq!(
        selection(PLAYGROUND, &names(&["machine"])),
        ["std", "machine"]
    );
    assert_eq!(selection(REPL, &names(&["ui", "js"])), Vec::<&str>::new());
}
