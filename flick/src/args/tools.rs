//! Arguments of the project, run, dependency and tooling commands.

use std::collections::BTreeMap;
use std::num::NonZeroU64;
use std::path::PathBuf;
use std::time::Duration;

use clap::{Args, Subcommand, ValueEnum};

use super::{DiagnosticsFormat, ProfileArgument};
use crate::repl::config::parse_timeout;
use flick_core::project::config::Source;

#[derive(Args, Clone)]
pub struct ScaffoldArguments {
    /// Target backend whose templates to use.
    #[arg(long, value_name = "NAME", conflicts_with = "from")]
    pub target: Option<String>,

    /// Template name provided by the selected backend or `--from` package.
    #[arg(long, value_name = "NAME")]
    pub template: Option<String>,

    /// Third-party template package: local directory, tarball URL (with `--sha256`),
    /// or git repository URL (with `--tag`).
    #[arg(long, value_name = "SOURCE", conflicts_with = "target")]
    pub from: Option<String>,

    /// Git tag for a `--from` git repository.
    #[arg(long, requires = "from", conflicts_with = "sha256")]
    pub tag: Option<String>,

    /// Subdirectory inside a `--from` git repository.
    #[arg(long, requires = "tag")]
    pub subdir: Option<String>,

    /// SHA-256 hex digest of a `--from` tarball URL.
    #[arg(long, requires = "from", conflicts_with = "tag")]
    pub sha256: Option<String>,
}

#[derive(Args)]
pub struct NewArguments {
    /// The directory to create.
    pub directory: String,

    #[command(flatten)]
    pub scaffold: ScaffoldArguments,
}

#[derive(Args)]
pub struct InitArguments {
    #[command(flatten)]
    pub scaffold: ScaffoldArguments,
}

#[derive(Args)]
pub struct RunArguments {
    /// The entry of the project to run, a name of `entries`, needed when
    /// it has several; else a script of `[scripts]` (only for `run`).
    #[arg(value_name = "NAME")]
    pub name: Option<String>,

    /// The module whose `main` runs, instead of the project's entries.
    #[arg(long, value_name = "MODULE")]
    pub entry: Option<String>,

    /// Target backend; by default `build.target` of the project.
    #[arg(long, value_name = "NAME")]
    pub target: Option<String>,

    /// VM execution tier for `--target vm`: `reference` or `engine` (the default; `--native on|off` switches its native code).
    #[arg(long = "vm-tier", value_name = "TIER")]
    pub vm_tier: Option<String>,

    /// `debug` or `release`; by default `build.profile` of the project.
    #[arg(long, value_enum)]
    pub profile: Option<ProfileArgument>,

    /// Wasmtime fuel per backend generation call. Overrides `build.backend-fuel`.
    #[arg(long, value_name = "N")]
    pub backend_fuel: Option<NonZeroU64>,

    /// Ignore `@native` overrides and lower Flick fallback bodies (for conformance testing).
    #[arg(long)]
    pub no_native_overrides: bool,

    /// Open an authenticated REPL attach socket for `--target vm` (owner-only Unix socket by default, or `<socket-path>` / `tcp://host:port`).
    #[arg(
        long = "attach",
        value_name = "ADDR",
        num_args = 0..=1,
        default_missing_value = "auto"
    )]
    pub attach: Option<String>,

    /// Path where `--attach` writes its owner-only TCP authentication token.
    #[arg(long = "attach-token-file", value_name = "PATH")]
    pub attach_token_file: Option<PathBuf>,

    /// After the app ends, print on stderr the regions it opened, the
    /// resources acquired into each with the source line of the
    /// acquisition, and the order each region closed them (only for `run`,
    /// on a target whose runtime writes the trace).
    #[arg(long)]
    pub resources: bool,

    /// Backend-declared options parsed from the command line.
    #[arg(skip)]
    pub backend_options: BTreeMap<String, Vec<String>>,

    /// Arguments of the application, or the script's `"$@"`, after `--`.
    #[arg(last = true)]
    pub args: Vec<String>,
}

#[derive(Args)]
#[expect(clippy::struct_excessive_bools, reason = "one per command-line flag")]
#[command(group(clap::ArgGroup::new("one_shot")
    .args(["type_expr", "doc", "complete", "search", "deps", "impact", "test_affected"])
    .conflicts_with_all(["file", "eval_file", "eval", "status", "restart", "interrupt", "replay", "attach", "listen"])))]
pub struct ReplArguments {
    /// Execution backend for the REPL (`vm`; defaults to `vm`).
    #[arg(long, value_name = "NAME")]
    pub target: Option<String>,

    /// Restrict local VM services to `server`, `client`, `mobile` or `dev`.
    #[arg(long, value_name = "RUNTIME", conflicts_with_all = ["attach", "connect"])]
    pub runtime: Option<String>,

    /// Store `:pin` pins into and loads from (`--target vm`); overrides a replayed transcript's `-- store:`.
    #[arg(long, value_name = "DIR", conflicts_with_all = ["attach", "connect"])]
    pub store: Option<PathBuf>,

    /// Host capabilities of phrases and pinned code: `all` (default), `pure` or `untrusted` (`--target vm`); overrides a replayed transcript's `-- capabilities:`.
    #[arg(
        long,
        value_name = "PRESET",
        value_parser = ["all", "pure", "untrusted"],
        conflicts_with_all = ["attach", "connect"]
    )]
    pub capabilities: Option<String>,

    /// VM execution tier for `--target vm`: only `reference`, the default.
    #[arg(long = "vm-tier", value_name = "TIER")]
    pub vm_tier: Option<String>,

    /// Check an expression's type without executing it.
    #[arg(long = "type", value_name = "EXPR")]
    pub type_expr: Option<String>,

    /// Look up a symbol's documentation in the session.
    #[arg(long, value_name = "NAME")]
    pub doc: Option<String>,

    /// List matching completions at the end of the given input.
    #[arg(long, value_name = "INPUT")]
    pub complete: Option<String>,

    /// Search by type or fuzzy name.
    #[arg(long, value_name = "QUERY")]
    pub search: Option<String>,

    /// List the definitions used by a value.
    #[arg(long, value_name = "NAME")]
    pub deps: Option<String>,

    /// Trace the definitions and phrases affected by a change.
    #[arg(long, value_name = "NAME")]
    pub impact: Option<String>,

    /// Run tests affected by the last accepted project change.
    #[arg(long)]
    pub test_affected: bool,

    /// Output format for one-shot operations.
    #[arg(long, value_enum, conflicts_with_all = ["attach", "listen", "replay"])]
    pub format: Option<DiagnosticsFormat>,

    /// Bound each phrase's execution time (e.g. 500ms, 5s or 2m).
    #[arg(long, value_name = "DURATION", value_parser = repl_timeout, conflicts_with_all = ["attach", "listen", "replay", "status", "restart", "interrupt", "type_expr", "doc", "complete", "search", "deps", "impact"])]
    pub timeout: Option<Duration>,

    /// Evaluate a phrase (repeatable; "-" reads a buffer from stdin). Local evaluation defaults to 60s per phrase.
    #[arg(long = "eval", value_name = "PHRASE")]
    pub eval: Vec<String>,

    /// Continue evaluating remaining phrases after an error in non-interactive mode (still exits 1).
    #[arg(long = "keep-going")]
    pub keep_going: bool,

    /// Watch project and loaded `.fl` files and hot-swap compatible edits automatically.
    #[arg(long)]
    pub watch: bool,

    /// Replay a REPL transcript in a fresh temporary project and check its expectations (exits 1 naming the first failing step).
    #[arg(
        long = "replay",
        value_name = "FILE",
        conflicts_with_all = ["eval", "keep_going", "watch", "listen", "connect", "attach"]
    )]
    pub replay: Option<PathBuf>,

    /// Serve this REPL session over JSON-RPC (`stdio`, `<socket-path>`, `tcp`, or default project socket).
    #[arg(
        long = "listen",
        value_name = "TARGET",
        num_args = 0..=1,
        default_missing_value = "auto",
        conflicts_with_all = ["connect", "attach"]
    )]
    pub listen: Option<String>,

    /// Attach to a running `flick repl --listen` server (`<socket-path>`, `tcp`, or default project socket).
    #[arg(
        long = "connect",
        value_name = "TARGET",
        num_args = 0..=1,
        default_missing_value = "auto",
        conflicts_with_all = ["listen", "attach"]
    )]
    pub connect: Option<String>,

    /// Start a background project `flick repl --listen` server automatically when `--connect` finds none running.
    #[arg(long = "start", requires = "connect")]
    pub start: bool,

    /// Source file for one-shot `--connect --file <path> --line <n>` phrase evaluation.
    #[arg(
        long = "file",
        value_name = "PATH",
        requires = "connect",
        requires = "line",
        conflicts_with_all = ["eval", "eval_file", "interrupt", "restart", "status"]
    )]
    pub file: Option<PathBuf>,

    /// 1-based line number within `--file` whose enclosing top-level phrase should be evaluated.
    #[arg(
        long = "line",
        value_name = "LINE",
        requires = "connect",
        requires = "file"
    )]
    pub line: Option<usize>,

    /// Evaluate a file, stopping at the first failure unless --keep-going is set.
    #[arg(
        long = "eval-file",
        value_name = "PATH",
        conflicts_with_all = ["eval", "file", "interrupt", "restart", "status", "listen", "attach", "replay"]
    )]
    pub eval_file: Option<PathBuf>,

    /// Send a non-blocking `interrupt` RPC to the connected REPL server and exit.
    #[arg(
        long = "interrupt",
        requires = "connect",
        conflicts_with_all = ["eval", "file", "eval_file", "restart", "status"]
    )]
    pub interrupt: bool,

    /// Send a `restart` RPC to the connected REPL server and exit.
    #[arg(
        long = "restart",
        requires = "connect",
        conflicts_with_all = ["eval", "file", "eval_file", "interrupt", "status"]
    )]
    pub restart: bool,

    /// Query the connected REPL server status (`describe`) and exit.
    #[arg(
        long = "status",
        requires = "connect",
        conflicts_with_all = ["eval", "file", "eval_file", "interrupt", "restart"]
    )]
    pub status: bool,

    /// Attach to a running VM process started with `flick run --target vm --attach` (`<socket-path>`, `tcp://host:port`, or `auto`).
    #[arg(
        long = "attach",
        value_name = "ADDR",
        num_args = 0..=1,
        default_missing_value = "auto",
        conflicts_with_all = ["listen", "connect", "watch"]
    )]
    pub attach: Option<String>,

    /// Path to the authentication token file for a TCP `--attach` endpoint.
    #[arg(long = "attach-token-file", value_name = "PATH")]
    pub attach_token_file: Option<PathBuf>,
}

fn repl_timeout(value: &str) -> Result<Duration, String> {
    parse_timeout(value)?
        .ok_or_else(|| "expected a positive duration such as 500ms or 5s".to_owned())
}

#[derive(Args)]
pub struct CleanArguments {
    /// Also remove the project's Flick cache.
    #[arg(long)]
    pub cache: bool,
}

#[derive(Subcommand)]
pub enum StoreCommand {
    /// Remove what no pinned program of the store needs, and list the
    /// programs that stay.
    Gc(GcArguments),
}

#[derive(Args)]
pub struct GcArguments {
    /// The store `flick build --target vm --store` pinned programs in.
    #[arg(long, value_name = "DIR")]
    pub store: PathBuf,
    /// Give up the program with this root.
    #[arg(long, value_name = "ROOT")]
    pub unpin: Vec<String>,
    /// Fail when the programs that stay take more bytes than this.
    #[arg(long, value_name = "BYTES")]
    pub max_size: Option<u64>,
}

#[derive(Args)]
pub struct InstallArguments {
    /// Install exactly the lockfile: a missing or out-of-date lockfile is an error.
    #[arg(long)]
    pub locked: bool,
}

#[derive(Args)]
pub struct AddArguments {
    /// Package specs for the selected backend, or with a source option, the
    /// name of one Flick library.
    #[arg(required = true)]
    pub packages: Vec<String>,

    /// Add as a development dependency when the backend supports it.
    #[arg(long, conflicts_with_all = ["git", "url", "path"])]
    pub dev: bool,

    /// A Flick library from a tag of this git repository.
    #[arg(long, value_name = "URL", requires = "tag", conflicts_with_all = ["url", "path"])]
    pub git: Option<String>,

    /// The tag of `--git`.
    #[arg(long, requires = "git")]
    pub tag: Option<String>,

    /// The directory of the library in the repository of `--git`.
    #[arg(long, requires = "git")]
    pub subdir: Option<String>,

    /// A Flick library from a gzipped tarball at this URL.
    #[arg(long, value_name = "URL", requires = "sha256", conflicts_with = "path")]
    pub url: Option<String>,

    /// The sha256 of the tarball of `--url`.
    #[arg(long, requires = "url")]
    pub sha256: Option<String>,

    /// A Flick library in this directory.
    #[arg(long, value_name = "DIR")]
    pub path: Option<String>,
}

impl AddArguments {
    /// The source of the Flick library to add, when an option names one.
    pub fn source(&self) -> Option<Source> {
        if let Some(path) = &self.path {
            return Some(Source::Path(path.clone()));
        }
        if let (Some(url), Some(tag)) = (&self.git, &self.tag) {
            return Some(Source::Git {
                url: url.clone(),
                tag: tag.clone(),
                subdir: self.subdir.clone(),
            });
        }
        let (url, sha256) = (self.url.clone()?, self.sha256.clone()?);
        Some(Source::Url { url, sha256 })
    }
}

#[derive(Args)]
pub struct RemoveArguments {
    /// Package names.
    #[arg(required = true)]
    pub packages: Vec<String>,
}

#[derive(Args)]
pub struct PackagesArguments {
    /// Package names.
    pub packages: Vec<String>,
}

#[derive(Args)]
pub struct DepsArguments {
    /// Why this package is installed.
    #[arg(long, value_name = "PACKAGE")]
    pub why: Option<String>,
}

#[derive(Args)]
pub struct OutDirArguments {
    /// Directory to write into.
    #[arg(long, value_name = "DIR")]
    pub out_dir: String,
}

#[derive(Args)]
pub struct PackArguments {
    #[command(flatten)]
    pub output: OutDirArguments,
    /// Target backend; by default `build.target` of the project.
    #[arg(long, value_name = "NAME")]
    pub target: Option<String>,
}

/// Output format of `flick doc`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, ValueEnum)]
pub enum DocFormat {
    #[default]
    Markdown,
    Json,
}

/// Documentation rendered from checked public interfaces.
#[derive(Args)]
pub struct DocArguments {
    #[command(flatten)]
    pub output: OutDirArguments,
    /// Output format: `markdown` (default) or `json`.
    #[arg(long, value_enum, default_value_t = DocFormat::Markdown)]
    pub format: DocFormat,
    /// URL of this project's root at a source revision (for example a GitHub blob URL).
    #[arg(long, value_name = "URL")]
    pub source_base_url: Option<String>,
    /// Check fenced Flick examples in public documentation in this package context.
    #[arg(long)]
    pub check_examples: bool,
    /// Fail when any non-hidden public module or declaration lacks a `///` doc comment.
    #[arg(long)]
    pub check_coverage: bool,
    /// Restrict `--check-coverage` to the named packages (repeatable; defaults to all documented packages).
    #[arg(
        long = "coverage-package",
        value_name = "NAME",
        requires = "check_coverage"
    )]
    pub coverage_packages: Vec<String>,
    /// Cache file storing hashes of previously verified `--check-examples` blocks.
    #[arg(
        long = "examples-cache",
        value_name = "PATH",
        requires = "check_examples"
    )]
    pub examples_cache: Option<PathBuf>,
    /// Target backend for `--check-examples`; by default `build.target` of the
    /// project.
    #[arg(long, value_name = "NAME")]
    pub target: Option<String>,
    /// Document the loaded standard library rather than a user project.
    #[arg(long)]
    pub std: bool,
}

#[derive(Args)]
pub struct DiffArguments {
    /// The git revision to compare with; the previous package release by default.
    #[arg(value_name = "REF")]
    pub git_ref: Option<String>,
    /// Fail when the declared version is insufficient or cannot be checked.
    #[arg(long)]
    pub check_version: bool,
    /// Also compare public contracts and behavior on the inputs the baseline allowed.
    #[arg(long)]
    pub prove: bool,
    /// Write one JSON comparison report to stdout.
    #[arg(long)]
    pub json: bool,
}

#[derive(Args)]
pub struct ExplainArguments {
    /// A diagnostic code, such as `FLICK-T003`, or one of a plugin, such as
    /// `std/L001`.
    pub code: String,
}

#[derive(Args)]
pub struct ExpandArguments {
    /// Files or directories whose plugin blocks to show; by default the
    /// project's source and test roots.
    pub paths: Vec<String>,
}

#[derive(Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum Representation {
    Ast,
    TypedIr,
    /// Trace references to known sources of runtime defects.
    Defects,
    Output,
    Iface,
    /// The state machine of the module as JSON: its graph, its digest and its
    /// rules, with the code no checker reads.
    Machine,
    /// What the last check of the module read, and what reads it, as JSON.
    /// Checks nothing.
    Deps,
    /// What each `spec` of the module is checked on, as JSON: the first state,
    /// the inputs that a search gives, the calls of services and what is asked.
    System,
    Variance,
    Mapping,
    /// Inspect a recorded CBOR `flick.vm-profile` v1 file as deterministic JSON.
    VmProfile,
}

#[derive(Args)]
pub struct InspectArguments {
    /// The module, such as `App.Main`.
    pub module: String,

    /// What to print.
    #[arg(long, value_enum)]
    pub emit: Representation,

    /// Target backend for `--emit output`; by default `build.target` of the
    /// project.
    #[arg(long, value_name = "NAME")]
    pub target: Option<String>,

    /// `debug`, the reference lowering, or `release`, optimized; by default
    /// `build.profile` of the project.
    #[arg(long, value_enum)]
    pub profile: Option<ProfileArgument>,

    /// Wasmtime fuel per backend generation call for `--emit output`. Overrides `build.backend-fuel`.
    #[arg(long, value_name = "N")]
    pub backend_fuel: Option<NonZeroU64>,

    /// Ignore `@native` overrides and lower Flick fallback bodies (for conformance testing).
    #[arg(long)]
    pub no_native_overrides: bool,

    /// Files or directories to compile when inspecting outside or over a project.
    pub paths: Vec<String>,

    /// Backend-declared options parsed from the command line.
    #[arg(skip)]
    pub backend_options: BTreeMap<String, Vec<String>>,
}

#[derive(Args)]
pub struct InspectBatchArguments {
    /// Target backends to emit output for.
    #[arg(long = "target", required = true, value_name = "NAME")]
    pub targets: Vec<String>,
}

#[derive(Args)]
pub struct DoctorArguments {
    /// Target backend to inspect; by default the project's configured target.
    #[arg(long, value_name = "NAME")]
    pub target: Option<String>,
}

#[derive(Args)]
pub struct LspArguments {
    /// Talk the protocol over stdin and stdout, the only transport.
    #[arg(long, required = true)]
    pub stdio: bool,
}

#[derive(Args)]
pub struct McpArguments {
    /// Talk the protocol over stdin and stdout, the only transport.
    #[arg(long, required = true)]
    pub stdio: bool,

    /// Offer the tool `flick_fix`, the only one that changes a file.
    #[arg(long)]
    pub allow_fix: bool,
}
