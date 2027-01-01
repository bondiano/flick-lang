//! Whatever happens to the cache between two commands or under one of them,
//! the next command gives what it gives without a cache.

use std::process::{Child, Stdio};
use std::thread;
use std::time::Instant;

use super::*;

/// The files of a build, the two texts of the entry and what each gives.
struct Case {
    root: PathBuf,
    clean: [Vec<(PathBuf, Vec<u8>)>; 2],
}

const BUILD: [&str; 2] = ["build", "--offline"];

impl Case {
    fn new(name: &str) -> Self {
        let (root, _) = fetched(name);
        let case = Self {
            root,
            clean: [Vec::new(), Vec::new()],
        };
        let clean = [0, 1].map(|text| {
            case.edit(text);
            let _ = fs::remove_dir_all(case.root.join("app/.flick"));
            let (status, log) = flick_output(&case.root, &format!("clean-{text}"), &BUILD);
            assert_eq!(status, Some(0), "{log}");
            case.built()
        });
        assert_ne!(clean[0], clean[1]);
        let _ = fs::remove_dir_all(case.root.join("app/.flick"));
        Self { clean, ..case }
    }

    fn edit(&self, text: usize) {
        let main = MAIN.replace(
            "(shifted origin).x",
            &format!("(shifted origin).x + {text}.5"),
        );
        fs::write(self.root.join("app/src/App/Main.fl"), main).expect("an edit");
    }

    fn built(&self) -> Vec<(PathBuf, Vec<u8>)> {
        files(&self.root.join("app/dist"))
    }

    /// Builds both texts, whose results are in the cache: the whole builds
    /// too, if they stay.
    fn check(&self, builds_stay: bool, when: &str) {
        for text in [1, 0] {
            self.edit(text);
            if !builds_stay {
                let _ = fs::remove_dir_all(self.root.join("app/.flick"));
            }
            let _ = fs::remove_dir_all(self.root.join("app/dist"));
            let (status, log) = flick_output(&self.root, "cache", &BUILD);
            assert_eq!(status, Some(0), "{when}: {log}");
            assert!(self.built() == self.clean[text], "{when}: text {text}");
        }
    }

    /// The files of one cache: of its directory, or of the project.
    fn of(&self, cache: &str) -> Vec<PathBuf> {
        let dir = match cache {
            "builds" => self.root.join("app/.flick/cache"),
            _ => self.root.join("cache/flick").join(cache),
        };
        (files(&dir).into_iter().map(|(path, _)| dir.join(path)))
            .filter(|path| !path.ends_with("trimmed"))
            .collect()
    }
}

/// Empties the cache directory `cache` but for what the compiler keeps of its
/// built-in modules and backends, which takes long to make.
fn empty(cache: &Path) {
    for entry in fs::read_dir(cache.join("flick")).into_iter().flatten() {
        let entry = entry.expect("an entry");
        let name = entry.file_name();
        if entry.path().is_dir() && name != "wasmtime" {
            fs::remove_dir_all(entry.path()).expect("an empty cache");
        }
    }
}

#[test]
fn a_build_over_a_damaged_cache_is_a_clean_one() {
    let case = Case::new("package-faults-damage");
    case.check(true, "a whole cache");
    for (cache, builds_stay) in [
        ("cas/v1/objects", true),
        ("cas/v1/objects", false),
        ("packages", false),
        ("graphs", false),
        ("builds", true),
    ] {
        for what in ["gone", "cut short", "misfiled"] {
            let of = case.of(cache);
            assert!(!of.is_empty(), "{cache}");
            let texts: Vec<_> = of
                .iter()
                .map(|path| fs::read(path).expect("a file"))
                .collect();
            for (at, path) in of.iter().enumerate() {
                match what {
                    "gone" => fs::remove_file(path),
                    "cut short" => fs::write(path, &texts[at][..texts[at].len() / 2]),
                    _ => fs::write(path, &texts[(at + 1) % of.len()]),
                }
                .expect("damage");
            }
            case.check(builds_stay, &format!("{cache} {what}"));
        }
    }
    // what was damaged was made anew
    let (_, log) = flick_output(&case.root, "cache", &["check", "--offline", "--timings"]);
    assert!(!log.contains("Rejected"), "{log}");
}

/// Stops a build as soon as a directory has its first file, and again some
/// time later: before and after each of its results gets its name.
#[test]
fn a_killed_build_leaves_whole_results_or_none() {
    let case = Case::new("package-faults-kill");
    let start = || -> Child {
        Command::new(env!("CARGO_BIN_EXE_flick"))
            .args(BUILD)
            .current_dir(case.root.join("app"))
            .env("FLICK_STORE", case.root.join("store"))
            .env("XDG_CACHE_HOME", case.root.join("cache"))
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .expect("flick starts")
    };
    case.check(true, "a whole cache");
    for until in ["cas", "packages", "graphs", "builds"] {
        for later in [0, 3, 20] {
            empty(&case.root.join("cache"));
            let _ = fs::remove_dir_all(case.root.join("app/.flick"));
            case.edit(0);
            let mut build = start();
            let dir = match until {
                "builds" => case.root.join("app/.flick/cache"),
                _ => case.root.join("cache/flick").join(until),
            };
            let began = Instant::now();
            while !dir.exists() && build.try_wait().expect("a status").is_none() {
                assert!(began.elapsed() < Duration::from_mins(5), "{until}");
                thread::sleep(Duration::from_millis(1));
            }
            thread::sleep(Duration::from_millis(later));
            let _ = build.kill();
            build.wait().expect("an end");
            case.check(true, &format!("killed {later} ms after {until}"));
        }
    }
}

/// Four checkouts of one project work at once, and each cleans the cache up.
#[test]
fn checkouts_that_share_a_cache_at_once_build_what_they_build_alone() {
    let case = Case::new("package-faults-race");
    let cache = case.root.join("cache");
    let cache = cache.to_str().expect("a path");
    let checkouts: Vec<PathBuf> = (0..4)
        .map(|n| {
            let (root, _) = fetched(&format!("package-faults-race-{n}"));
            fs::copy(
                case.root.join("app/src/App/Main.fl"),
                root.join("app/src/App/Main.fl"),
            )
            .expect("the text");
            root
        })
        .collect();
    for round in 0..6 {
        let text = round % 2;
        case.edit(text);
        // the clean-up is due, and every other round nothing is there
        if round % 2 == 0 {
            empty(Path::new(cache));
        }
        let _ = fs::remove_file(Path::new(cache).join("flick/cas/trimmed"));
        let edited = fs::read(case.root.join("app/src/App/Main.fl")).expect("the text");
        thread::scope(|scope| {
            for root in &checkouts {
                let (edited, clean) = (&edited, &case.clean[text]);
                scope.spawn(move || {
                    fs::write(root.join("app/src/App/Main.fl"), edited).expect("an edit");
                    let (status, log) = flick_output(root, cache, &BUILD);
                    assert_eq!(status, Some(0), "round {round}: {log}");
                    let built = files(&root.join("app/dist"));
                    assert!(built == *clean, "round {round}: {}", root.display());
                });
            }
        });
    }
}
