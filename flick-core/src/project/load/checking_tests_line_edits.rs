//! Random edits of lines in the examples of the repository: whatever they
//! make of a project, kept answers say what a clean run says.

use std::panic::catch_unwind;
use std::{env, fmt, fs};

use super::*;
use crate::parallel::parallel;

/// The modules of an example, by the paths they have in the project.
fn example(name: &str) -> BTreeMap<PathBuf, String> {
    modules(&format!("examples/{name}/src"), "/p/src")
}

/// The modules under `dir` of the repository, as files under `at`.
pub(super) fn modules(dir: &str, at: &str) -> BTreeMap<PathBuf, String> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join(dir);
    let mut files = BTreeMap::new();
    let mut dirs = vec![root.clone()];
    while let Some(dir) = dirs.pop() {
        for entry in fs::read_dir(&dir).expect("a directory of modules") {
            let path = entry.expect("an entry").path();
            if path.is_dir() {
                dirs.push(path);
            } else if path.extension().is_some_and(|extension| extension == "fl") {
                let text = fs::read_to_string(&path).expect("a module");
                let path = path.strip_prefix(&root).expect("a path in it");
                files.insert(Path::new(at).join(path), text);
            }
        }
    }
    files
}

struct Dice(u64);

impl Dice {
    fn below(&mut self, limit: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) as usize) % limit.max(1)
    }
}

/// Changes one file of `now`, or takes one back from `first`; says how.
fn edit(
    dice: &mut Dice,
    now: &mut BTreeMap<PathBuf, String>,
    first: &BTreeMap<PathBuf, String>,
) -> String {
    if now.is_empty() {
        now.clone_from(first);
        return "all as it was".into();
    }
    let changed: Vec<PathBuf> = (now.keys().chain(first.keys()))
        .filter(|path| now.get(*path) != first.get(*path))
        .cloned()
        .collect();
    // most programs are nearly right, and an error hides what is after it
    if !changed.is_empty() && dice.below(5) < 2 {
        let path = changed[dice.below(changed.len())].clone();
        match first.get(&path) {
            Some(text) => now.insert(path.clone(), text.clone()),
            None => now.remove(&path),
        };
        return format!("{}: as it was", path.display());
    }
    let paths: Vec<PathBuf> = now.keys().cloned().collect();
    let path = paths[dice.below(paths.len())].clone();
    let what = dice.below(10);
    if what == 8 {
        now.remove(&path);
        return format!("{}: removed", path.display());
    }
    if what == 9 {
        let text = "module List exposing (length)\n\nlength : Int -> Int\nlet length n = n\n";
        now.insert("/p/src/List.fl".into(), text.into());
        return "an own module `List`".into();
    }
    let text = now.get_mut(&path).expect("a file");
    let mut lines: Vec<String> = text.lines().map(str::to_owned).collect();
    if lines.is_empty() {
        lines.push(String::new());
    }
    let at = dice.below(lines.len());
    let words: Vec<&str> = (text.split(|c: char| !c.is_alphanumeric()))
        .filter(|word| !word.is_empty())
        .collect();
    let line = lines[at].clone();
    let of_line: Vec<&str> = (line.split(|c: char| !c.is_alphanumeric()))
        .filter(|word| !word.is_empty())
        .collect();
    let says = match what {
        0 => {
            lines.remove(at);
            "line removed"
        }
        1 => {
            lines.insert(at, line.clone());
            "line twice"
        }
        2 if at + 1 < lines.len() => {
            lines.swap(at, at + 1);
            "line below the next one"
        }
        3 => {
            lines.insert(at, "// a comment".into());
            "comment above"
        }
        4 => {
            lines.insert(at, "/// Docs.".into());
            "docs above"
        }
        5 => {
            lines[at] = line.replace(['1', '2', '3'], "4");
            "other numbers"
        }
        _ if !of_line.is_empty() => {
            let (from, to) = (
                of_line[dice.below(of_line.len())],
                words[dice.below(words.len())],
            );
            lines[at] = line.replacen(from, to, 1);
            "another word"
        }
        _ => {
            lines[at].push_str(" // a comment");
            "comment behind"
        }
    };
    let says = format!(
        "{}:{}: {says}: {line:?} is {:?}",
        path.display(),
        at + 1,
        lines.get(at)
    );
    *text = lines.join("\n") + "\n";
    says
}

/// Where two values are printed otherwise, with what is around it.
pub(super) fn other(kept: &impl fmt::Debug, clean: &impl fmt::Debug) -> String {
    let [kept, clean] = [format!("{kept:?}"), format!("{clean:?}")];
    let at = (kept.bytes().zip(clean.bytes()))
        .take_while(|(a, b)| a == b)
        .count();
    let around = |text: &str| {
        String::from_utf8_lossy(&text.as_bytes()[at.saturating_sub(200)..text.len().min(at + 60)])
            .into_owned()
    };
    format!("{} is {}", around(&kept), around(&clean))
}

fn each_edit_is_a_clean_run(name: &str, seed: u64, steps: usize) {
    let first = example(name);
    let mut now = first.clone();
    let mut dice = Dice(seed);
    let mut log = Vec::new();
    let [mut editor, mut session] = [ModuleCache::default(), ModuleCache::default()];
    let saved = Saved::default();
    for n in 0..=steps {
        if n > 0 {
            log.push(edit(&mut dice, &mut now, &first));
        }
        let host = Memory(now.clone());
        let roots: Vec<PathBuf> = now.keys().cloned().collect();
        let found = |mode, cache: Option<&mut ModuleCache>, shift| {
            said_for(&host, &roots, mode, cache, shift, |_| {})
        };
        let same = |what: &str, kept: Said, clean: Said| {
            let at = format!("{name}, seed {seed}, {what} after {log:#?}");
            assert_eq!(kept.0, clean.0, "{at}");
            for (module, clean) in &clean.1 {
                let kept = kept.1.get(module);
                assert!(
                    kept == Some(clean),
                    "{module}: {} of {at}",
                    other(&kept, &Some(clean))
                );
            }
            assert_eq!(kept.1.len(), clean.1.len(), "{at}");
        };
        // an analysis that a next edit made useless, at any module
        if !roots.is_empty() && dice.below(3) == 0 {
            editor.stop_by(Some(Arc::default()));
            editor.stops_at = Some(roots[dice.below(roots.len())].clone());
            found(Mode::Analyze, Some(&mut editor), 0);
            editor.stop_by(None);
            editor.stops_at = None;
        }
        same(
            "an editor",
            found(Mode::Analyze, Some(&mut editor), 0),
            found(Mode::Analyze, None, 0),
        );
        // a session that checks and builds in turn
        let mode = [Mode::Compile, Mode::Check][dice.below(2)];
        same(
            "a session",
            found(mode, Some(&mut session), 0),
            found(mode, None, 0),
        );
        let mode = [Mode::Compile, Mode::Check][dice.below(2)];
        let mut process = ModuleCache::of_process("one", &saved);
        same(
            "a process",
            found(mode, Some(&mut process), n % 3),
            found(mode, None, n % 3),
        );
    }
}

#[test]
fn any_edit_of_a_line_is_said_as_a_clean_run_says_it() {
    for (name, seed) in [("typed-interpreter", 1407), ("hom-repository", 1502)] {
        each_edit_is_a_clean_run(name, seed, 4);
    }
}

/// One history of each example; `FLICK_HISTORIES` asks for more, as the nightly
/// run does, since 48 of them take longer than a pull request can wait.
#[test]
#[ignore = "takes minutes; run it after a change to what a check reads"]
fn long_histories_of_line_edits_are_said_as_clean_runs_say_them() {
    const EXAMPLES: [&str; 12] = [
        "mtl",
        "exchange",
        "monad-choice",
        "typed-interpreter",
        "hom-repository",
        "type-level-records",
        "traced-upload",
        "lishp",
        "verified-upload",
        "verified-refactoring",
        "advent-of-typescript-2023",
        "first-slice",
    ];
    let histories = env::var("FLICK_HISTORIES").map_or(EXAMPLES.len(), |n| {
        n.parse().expect("`FLICK_HISTORIES` is a number")
    });
    let runs: Vec<usize> = (0..histories).collect();
    let same = |n: &usize| {
        let name = EXAMPLES[n % EXAMPLES.len()];
        catch_unwind(|| each_edit_is_a_clean_run(name, *n as u64 + 1, 60)).is_ok()
    };
    let same = parallel(&runs, |n| same(&n));
    let other: Vec<usize> = (runs.into_iter()).filter(|n| !same[*n]).collect();
    assert!(other.is_empty(), "histories {other:?} differ");
}

/// A header written twice applies a module that is made only after the import
/// of it found none, so the module that imports it is checked before it.
#[test]
fn an_import_of_a_module_that_is_made_later_finds_none() {
    let first = example("hom-repository");
    let path = Path::new("/p/src/App/WithLogging.fl");
    let mut twice = first.clone();
    let text = &first[path];
    let header = text.lines().next().expect("a header");
    twice.insert(path.into(), format!("{header}\n{text}"));
    let mut cache = ModuleCache::default();
    for files in [&twice, &first, &twice] {
        let host = Memory(files.clone());
        let roots: Vec<PathBuf> = files.keys().cloned().collect();
        let said = |cache| said_for(&host, &roots, Mode::Analyze, cache, 0, |_| {}).0;
        assert_eq!(said(Some(&mut cache)), said(None));
    }
}
