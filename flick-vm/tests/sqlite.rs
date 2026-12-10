//! `Vm.Sqlite` on the native host: the program of `fixtures/sqlite_app.fl`
//! in process, in fresh processes of the `flick-vm` runner and of a
//! Quickbin, under interruption, and on a runtime without the `sqlite`
//! feature; and the checked queries of `fixtures/sqlite_typed_app.fl`, a
//! project whose `[sql] dialect` is SQLite, against a real database.

use std::io;
use std::path::{Path, PathBuf};
use std::sync::mpsc::Sender;

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{Name, Program};
use flick_core::project::Project;
use flick_core::source::SourceMap;
use flick_core::{project, repl};
use flick_vm::engine;
use flick_vm::reference::{Heap, HostMode, ProgramOutcome};
use flick_vm::stdlib::ConsoleSink;

const APP: &str = include_str!("fixtures/sqlite_app.fl");
const SQLITE: &str = include_str!("../../packages/vm-host/src/Vm/Sqlite.fl");
const TYPED: &str = include_str!("fixtures/sqlite_typed_app.fl");
#[cfg(feature = "sqlite")]
const MANIFEST: &str = "[sql]\ndialect = \"sqlite\"\n";

struct MemHost;

impl project::Host for MemHost {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        [
            ("App/Main.fl", APP),
            ("Vm/Sqlite.fl", SQLITE),
            ("src/App/Main.fl", TYPED),
            ("src/Vm/Sqlite.fl", SQLITE),
        ]
        .iter()
        .find(|(path, _)| p == Path::new(path))
        .map(|(_, source)| source.as_bytes().to_vec())
        .ok_or_else(|| io::ErrorKind::NotFound.into())
    }

    fn display(&self, p: &Path) -> String {
        p.display().to_string()
    }
}

fn main_name() -> Name {
    Name::new("App.Main", "main")
}

/// The fixture lowered for its `main`, with the root layer it runs under.
fn lower() -> (Program, Name) {
    let mut sources = SourceMap::default();
    let roots = [PathBuf::from("App/Main.fl"), PathBuf::from("Vm/Sqlite.fl")];
    lowered(&mut sources, None, &roots)
}

/// The typed fixture lowered in its SQLite project.
#[cfg(feature = "sqlite")]
fn lower_typed() -> (Program, Name) {
    use flick_core::project::Config;

    let mut sources = SourceMap::default();
    let project = Project {
        root: PathBuf::new(),
        config: Config {
            sql_dialect: "sqlite",
            ..Config::default()
        },
        config_file: sources.add("flick.toml", MANIFEST),
        workspace: None,
    };
    let roots = [
        PathBuf::from("src/App/Main.fl"),
        PathBuf::from("src/Vm/Sqlite.fl"),
    ];
    lowered(&mut sources, Some(&project), &roots)
}

fn lowered(
    sources: &mut SourceMap,
    project: Option<&Project>,
    roots: &[PathBuf],
) -> (Program, Name) {
    let (diags, comp) = project::compile(&MemHost, sources, project, roots);
    assert!(
        diags.iter().all(|d| d.severity != Severity::Error),
        "compile failed: {diags:?}"
    );
    let lowered = repl::lower_compilation(&comp, &[main_name()], false).expect("lower");
    let root = lowered.root.expect("the program runs under Host.live");
    (lowered.program, root)
}

/// What the program printed; `started` hears of each line it prints.
#[derive(Debug, Default)]
struct Output {
    text: String,
    started: Option<Sender<()>>,
}

impl ConsoleSink for Output {
    fn write_stdout(&mut self, text: &str) {
        self.text.push_str(text);
        if let Some(started) = &self.started {
            let _ = started.send(());
        }
    }

    fn write_stderr(&mut self, text: &str) {
        eprint!("{text}");
    }
}

/// What the program printed when run in process with `args`, and whether
/// it ended without failing.
fn run(args: &[&str]) -> (String, bool) {
    let (program, root) = lower();
    execute(&program, &root, args, Output::default())
}

fn execute(program: &Program, root: &Name, args: &[&str], mut out: Output) -> (String, bool) {
    let mut heap = Heap::new();
    let report = engine::execute_rooted_main_program_outcome_with_sink(
        &mut heap,
        program,
        &main_name(),
        root,
        u64::MAX,
        HostMode::LiveOs,
        args.iter().map(|a| (*a).to_owned()).collect(),
        &mut out,
    )
    .expect("prepare");
    let ended = match report.outcome {
        ProgramOutcome::Returned(v) => {
            heap.drop_value(v).expect("drop");
            true
        }
        ProgramOutcome::Raised(v) => {
            heap.drop_value(v).expect("drop");
            false
        }
        ProgramOutcome::Failed(cause) => {
            heap.drop_cause(cause).expect("drop");
            false
        }
        ProgramOutcome::Fault(err) => panic!("fault: {err}\n{}", out.text),
    };
    heap.finish().expect("no leak");
    (out.text, ended)
}

#[cfg(not(feature = "sqlite"))]
#[test]
fn a_runtime_without_sqlite_says_why_it_is_unavailable() {
    let (out, ended) = run(&["memory"]);
    assert!(ended, "{out}");
    assert_eq!(
        out,
        "error Unavailable: this flick-vm runtime was built without the `sqlite` feature; \
         rebuild it with `--features sqlite` to open SQLite databases\n"
    );
}

#[cfg(feature = "sqlite")]
mod with_sqlite {
    use std::env::{self, consts};
    use std::fs;
    use std::process::{self, Command};
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::{Arc, mpsc};
    use std::thread;
    use std::time::Duration;

    use flick_vm::image::{
        VmImage, build_static_image, execute_sandboxed_image_main_engine_with_sink,
    };
    use flick_vm::quickbin::{VmExecTier, pack_quickbin};
    use flick_vm::sandbox::{Capability, CapabilitySet, ResourceLimits, SandboxConfig};
    use flick_vm::stdlib::with_host_interrupt;

    use super::{
        Heap, HostMode, Output, Path, PathBuf, execute, lower, lower_typed, main_name, run,
    };

    fn temp_dir(name: &str) -> PathBuf {
        let dir = env::temp_dir().join(format!("flick-vm-sqlite-{name}-{}", process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("temp dir");
        dir
    }

    fn text(path: &Path) -> &str {
        path.to_str().expect("a UTF-8 path")
    }

    /// A typed write and read bound and run against SQLite, each row
    /// decoded as the types the compiler inferred, a nullable result among
    /// them.
    #[test]
    fn checked_queries_run_against_sqlite_and_decode_their_rows() {
        let (program, root) = lower_typed();
        let (out, ended) = execute(&program, &root, &["typed"], Output::default());
        assert!(ended, "{out}");
        assert_eq!(
            out,
            "added [1]\n\
             inserted 1\n\
             first Some 1.5 3 true\n\
             second None 9000000000 false\n\
             first Some 1.5 3 true\n\
             changed 1\n\
             count 2\n\
             SELECT \"n\".\"body\" AS \"body\", \"n\".\"score\" AS \"score\", \
             \"n\".\"level\" AS \"level\", \"n\".\"pinned\" AS \"pinned\" FROM \"notes\" AS \"n\" \
             WHERE ((\"n\".\"id\" >= ?1) AND (((?2 IS NULL) OR (\"n\".\"score\" >= ?3)))) \
             ORDER BY \"n\".\"id\"\n"
        );
    }

    /// A stored value that does not fit its result is a typed decode error
    /// naming the column: a TEXT SQLite keeps in an INTEGER column, a value
    /// the column's codec refuses, `NULL` in a result that is no `Option`,
    /// and an integer other than 0 and 1 read as a `Bool`.
    #[test]
    fn a_stored_value_that_does_not_fit_is_a_decode_error() {
        let (program, root) = lower_typed();
        for (case, expected) in [
            (
                "mistyped",
                "decode error level: expected INTEGER, got TEXT\n",
            ),
            (
                "refused",
                "decode error level: its codec refused the value\n",
            ),
            ("null", "decode error body: unexpected NULL\n"),
            (
                "boolean",
                "decode error pinned: expected the INTEGER 0 or 1 of a boolean\n",
            ),
        ] {
            let (out, ended) = execute(&program, &root, &[case], Output::default());
            assert!(ended, "{case}: {out}");
            assert_eq!(out, expected, "{case}");
        }
    }

    #[test]
    fn a_memory_database_binds_parameters_and_runs_transactions() {
        let (out, ended) = run(&["memory"]);
        assert!(ended, "{out}");
        assert_eq!(
            out,
            "inserted 2\n\
             transaction failed\n\
             [\"id\", \"body\", \"score\", \"raw\"]\n\
             [Integer 1, Text \"first\", Real 1.5, Blob <2 bytes>]\n\
             [Integer 2, Text \"second\", Null, Null]\n\
             [Integer 3, Text \"committed\", Null, Null]\n\
             [Integer 4, Text \"outer\", Null, Null]\n\
             changed 3\n"
        );
    }

    /// The `.fvm` image of the fixture.
    fn image() -> Vec<u8> {
        let (program, root) = lower();
        build_static_image(program, Vec::new(), Some(main_name()), Some(root))
            .expect("image")
            .encode()
            .expect("encode")
    }

    fn stdout(command: &mut Command) -> String {
        let out = command.output().expect("runs");
        assert!(
            out.status.success(),
            "failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8(out.stdout).expect("UTF-8")
    }

    #[test]
    fn a_file_database_outlives_the_process_on_the_runner_and_a_quickbin() {
        let dir = temp_dir("file");
        let db = dir.join("notes.db");
        assert_eq!(run(&["write", text(&db)]).0, "wrote [[Integer 2]]\n");

        let runtime = Path::new(env!("CARGO_BIN_EXE_flick-vm"));
        let fvm = dir.join("app.fvm");
        fs::write(&fvm, image()).expect("write image");
        let read =
            stdout(
                Command::new(runtime)
                    .arg("run")
                    .arg(&fvm)
                    .args(["--", "read", text(&db)]),
            );
        assert_eq!(read, "read [[Text \"a\"], [Text \"b\"]]\n");

        let packed = pack_quickbin(
            &fs::read(runtime).expect("runtime"),
            &image(),
            VmExecTier::Engine,
            &SandboxConfig::unrestricted(),
        )
        .expect("pack");
        let exe = dir.join(format!("flick-app{}", consts::EXE_SUFFIX));
        fs::write(&exe, packed).expect("write quickbin");
        #[cfg(unix)]
        {
            use std::fs::Permissions;
            use std::os::unix::fs::PermissionsExt as _;
            fs::set_permissions(&exe, Permissions::from_mode(0o755)).expect("chmod");
        }
        let copy = dir.join("quickbin.db");
        assert_eq!(
            stdout(Command::new(&exe).args(["write", text(&copy)])),
            "wrote [[Integer 2]]\n"
        );
        assert_eq!(
            stdout(Command::new(&exe).args(["read", text(&copy)])),
            "read [[Text \"a\"], [Text \"b\"]]\n"
        );
        let _ = fs::remove_dir_all(dir);
    }

    #[test]
    fn host_interruption_stops_a_long_query_and_rolls_back() {
        let dir = temp_dir("interrupt");
        let db = dir.join("notes.db");
        let (program, root) = lower();
        let flag = Arc::new(AtomicBool::new(false));
        let raise = Arc::clone(&flag);
        let (started, printed) = mpsc::channel();
        // raised once the query runs, after the program printed `running`
        let raiser = thread::spawn(move || {
            printed.recv().expect("a line");
            thread::sleep(Duration::from_millis(200));
            raise.store(true, Ordering::Release);
        });
        let out = Output {
            started: Some(started),
            ..Output::default()
        };
        let (out, ended) = with_host_interrupt(flag, || {
            execute(&program, &root, &["forever", text(&db)], out)
        });
        raiser.join().expect("raiser");
        assert!(!ended, "the program ends interrupted: {out}");
        assert_eq!(out, "running\n");
        // nothing the interrupted transaction wrote is in the file
        assert_eq!(run(&["read", text(&db)]).0, "read []\n");
        let _ = fs::remove_dir_all(dir);
    }

    #[test]
    fn a_statement_past_its_timeout_is_interrupted() {
        assert_eq!(run(&["timeout"]).0, "timeout: Interrupted interrupted\n");
    }

    #[test]
    fn statements_cannot_open_other_files() {
        let dir = temp_dir("hostile");
        let (out, _) = run(&["hostile", text(&dir)]);
        let other = dir.join("other.db");
        let copy = dir.join("copy.db");
        assert_eq!(
            out,
            format!(
                "attach: AccessDenied the host does not let SQLite open `{}`: not authorized\n\
                 vacuum into: AccessDenied the host does not let SQLite open `{}`: authorization denied\n\
                 attach memory: ok\n\
                 vacuum: ok\n\
                 constraint: Constraint UNIQUE constraint failed: u.k\n",
                other.display(),
                copy.display()
            )
        );
        assert!(!other.exists() && !copy.exists());
        let _ = fs::remove_dir_all(dir);
    }

    #[test]
    fn a_sandbox_without_fs_refuses_the_file_before_it_exists() {
        let dir = temp_dir("sandbox");
        let db = dir.join("denied.db");
        let image = VmImage::decode(&image()).expect("decode");
        let sandbox = SandboxConfig::unrestricted()
            .with_capabilities(CapabilitySet::all().deny(Capability::Fs));
        let mut heap = Heap::new();
        let mut out = Output::default();
        let report = execute_sandboxed_image_main_engine_with_sink(
            &mut heap,
            &image,
            &main_name(),
            HostMode::LiveOs,
            vec!["write".to_owned(), text(&db).to_owned()],
            &mut out,
            &sandbox,
        )
        .expect("run");
        drop(report);
        assert_eq!(
            out.text,
            format!(
                "error AccessDenied: opening the database file `{}` needs the `fs` capability\n",
                db.display()
            )
        );
        assert!(!db.exists());
        let _ = fs::remove_dir_all(dir);
    }

    #[test]
    fn the_wall_time_budget_stops_a_long_query() {
        let dir = temp_dir("budget");
        let db = dir.join("notes.db");
        let image = VmImage::decode(&image()).expect("decode");
        let mut limits = ResourceLimits::unlimited();
        limits.wall_time_ms = Some(1000);
        let sandbox = SandboxConfig {
            capabilities: CapabilitySet::all(),
            limits,
        };
        let mut heap = Heap::new();
        let mut out = Output::default();
        // the run ends over its budget rather than with the query
        let ended = execute_sandboxed_image_main_engine_with_sink(
            &mut heap,
            &image,
            &main_name(),
            HostMode::LiveOs,
            vec!["forever".to_owned(), text(&db).to_owned()],
            &mut out,
            &sandbox,
        );
        drop(ended);
        assert_eq!(out.text, "running\n");
        assert_eq!(run(&["read", text(&db)]).0, "read []\n");
        let _ = fs::remove_dir_all(dir);
    }

    #[test]
    fn a_connection_closes_when_its_scope_ends() {
        let dir = temp_dir("reopen");
        // the first connection holds an exclusive lock until it closes
        assert_eq!(run(&["reopen", text(&dir.join("ex.db"))]).0, "reopened\n");
        let _ = fs::remove_dir_all(dir);
    }
}
