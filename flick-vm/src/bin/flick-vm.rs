//! Standalone Flick VM runtime executable (`flick-vm`).
//!
//! Runs `.fvm` binary images without the compiler (`flick-vm run app.fvm`) and
//! executes directly when an application image has been appended via
//! `flick build --target vm --exe` (Quickbin trailer `FLKQ`).

#![forbid(unsafe_code)]

#[cfg(target_arch = "wasm32")]
fn main() {}

#[cfg(not(target_arch = "wasm32"))]
mod cli {
    use std::env;
    use std::fs::{self, File};
    use std::hint::black_box;
    use std::path::Path;
    use std::process::ExitCode;

    use flick_vm::image::VmImage;
    use flick_vm::quickbin::{
        RUNTIME_STAMP_BYTES, VmExecTier, build_runtime_stamp, read_quickbin_from_file,
    };
    use flick_vm::runner::{StatsTarget, run_standalone_image, run_standalone_image_with_stats};
    use flick_vm::sandbox::{Capability, SandboxConfig};

    #[used]
    static FLICK_VM_RUNTIME_STAMP: [u8; RUNTIME_STAMP_BYTES] = build_runtime_stamp();

    const HELP: &str = "\
The standalone Flick virtual machine runtime

Usage:
  flick-vm run [OPTIONS] <IMAGE> [-- <ARGS>...]
  flick-vm --version
  flick-vm --help

Commands:
  run   Run a compiled Flick VM image (`.fvm`)

Options for `run`:
  --vm-tier <TIER>       Select VM execution tier (`0`, `tier0`, `1`, `tier1`, `2`, `tier2`)
  --entry <MODULE>       Override the module whose `main` runs
  --deny <CAP>           Revoke a host capability (`fs`, `net`, `process`, `env`, `clock`, `random`, `ffi`, `plugins`)
  --stats-json <PATH|->  Write deterministic execution counter JSON to `<PATH>` or stderr (`-`)
  -h, --help             Print help
  -V, --version          Print version";

    pub(super) fn entry() -> ExitCode {
        // Keep the compile-time compatibility stamp live across LTO and section GC.
        let _ = black_box(&FLICK_VM_RUNTIME_STAMP);

        if let Ok(exe_path) = env::current_exe()
            && let Ok(mut exe_file) = File::open(&exe_path)
        {
            match read_quickbin_from_file(&mut exe_file) {
                Ok(Some(loaded)) => {
                    let program_args: Vec<String> = env::args().skip(1).collect();
                    return run_standalone_image(
                        &loaded.image,
                        None,
                        loaded.tier,
                        &loaded.sandbox,
                        program_args,
                    );
                }
                Ok(None) => {}
                Err(err) => {
                    eprintln!("error: {err}");
                    return ExitCode::from(1);
                }
            }
        }

        let raw_args: Vec<String> = env::args().skip(1).collect();
        match raw_args.first().map(String::as_str) {
            None | Some("-h" | "--help" | "help") => {
                println!("{HELP}");
                ExitCode::SUCCESS
            }
            Some("-V" | "--version") => {
                println!("flick-vm {}", env!("CARGO_PKG_VERSION"));
                ExitCode::SUCCESS
            }
            Some("run") => run_command(&raw_args[1..]),
            Some(other) => {
                eprintln!("error: unrecognized subcommand `{other}`\n\n{HELP}");
                ExitCode::from(2)
            }
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "standalone flick-vm CLI argument parser and execution dispatcher"
    )]
    fn run_command(args: &[String]) -> ExitCode {
        let mut image_path: Option<&str> = None;
        let mut entry_override: Option<&str> = None;
        let mut stats_json: Option<&str> = None;
        let mut tier = VmExecTier::default_tier();
        let mut sandbox = SandboxConfig::unrestricted();
        let mut program_args: Vec<String> = Vec::new();

        let mut i = 0usize;
        while i < args.len() {
            let arg = args[i].as_str();
            if arg == "--" {
                program_args.extend(args[i + 1..].iter().cloned());
                break;
            }
            if arg == "-h" || arg == "--help" {
                println!("{HELP}");
                return ExitCode::SUCCESS;
            }
            if arg == "--vm-tier" || arg == "--tier" {
                let Some(val) = args.get(i + 1) else {
                    eprintln!(
                        "error: `{arg}` requires a value (`0`, `tier0`, `1`, `tier1`, `2`, or `tier2`)"
                    );
                    return ExitCode::from(2);
                };
                let Some(parsed) = VmExecTier::parse(val) else {
                    eprintln!(
                        "error: invalid VM tier `{val}` for `{arg}`; expected one of: `0`, `tier0`, `1`, `tier1`, `2`, `tier2`"
                    );
                    return ExitCode::from(2);
                };
                tier = parsed;
                i += 2;
                continue;
            }
            if let Some(val) = arg
                .strip_prefix("--vm-tier=")
                .or_else(|| arg.strip_prefix("--tier="))
            {
                let Some(parsed) = VmExecTier::parse(val) else {
                    eprintln!(
                        "error: invalid VM tier `{val}`; expected one of: `0`, `tier0`, `1`, `tier1`, `2`, `tier2`"
                    );
                    return ExitCode::from(2);
                };
                tier = parsed;
                i += 1;
                continue;
            }
            if arg == "--entry" {
                let Some(val) = args.get(i + 1) else {
                    eprintln!("error: `--entry` requires a module name");
                    return ExitCode::from(2);
                };
                entry_override = Some(val.as_str());
                i += 2;
                continue;
            }
            if let Some(val) = arg.strip_prefix("--entry=") {
                entry_override = Some(val);
                i += 1;
                continue;
            }
            if arg == "--deny" || arg == "--deny-capability" {
                let Some(val) = args.get(i + 1) else {
                    eprintln!("error: `{arg}` requires a capability name");
                    return ExitCode::from(2);
                };
                match val.parse::<Capability>() {
                    Ok(cap) => sandbox = sandbox.deny(cap),
                    Err(err) => {
                        eprintln!("error: {err}");
                        return ExitCode::from(2);
                    }
                }
                i += 2;
                continue;
            }
            if let Some(val) = arg
                .strip_prefix("--deny=")
                .or_else(|| arg.strip_prefix("--deny-capability="))
            {
                match val.parse::<Capability>() {
                    Ok(cap) => sandbox = sandbox.deny(cap),
                    Err(err) => {
                        eprintln!("error: {err}");
                        return ExitCode::from(2);
                    }
                }
                i += 1;
                continue;
            }
            if arg == "--stats-json" {
                let Some(val) = args.get(i + 1) else {
                    eprintln!("error: `--stats-json` requires a file path or `-` for stderr");
                    return ExitCode::from(2);
                };
                stats_json = Some(val.as_str());
                i += 2;
                continue;
            }
            if let Some(val) = arg.strip_prefix("--stats-json=") {
                if val.is_empty() {
                    eprintln!("error: `--stats-json` requires a file path or `-` for stderr");
                    return ExitCode::from(2);
                }
                stats_json = Some(val);
                i += 1;
                continue;
            }
            if arg.starts_with('-') {
                eprintln!("error: unexpected option `{arg}` (pass application flags after `--`)");
                return ExitCode::from(2);
            }
            if image_path.is_none() {
                image_path = Some(arg);
                i += 1;
                continue;
            }
            eprintln!("error: unexpected argument `{arg}` (pass application arguments after `--`)");
            return ExitCode::from(2);
        }

        let Some(path) = image_path else {
            eprintln!("error: missing `<IMAGE>` path for `flick-vm run`\n\n{HELP}");
            return ExitCode::from(2);
        };

        let bytes = match fs::read(path) {
            Ok(bytes) => bytes,
            Err(err) => {
                eprintln!("error: cannot read VM image `{path}`: {err}");
                return ExitCode::from(1);
            }
        };
        let image = match VmImage::decode(&bytes) {
            Ok(image) => image,
            Err(err) => {
                eprintln!("error: invalid VM image `{path}`: {err}");
                return ExitCode::from(1);
            }
        };

        let stats_target = stats_json.map(|raw| {
            if raw == "-" {
                StatsTarget::Stderr
            } else {
                StatsTarget::File(Path::new(raw))
            }
        });
        run_standalone_image_with_stats(
            &image,
            entry_override,
            tier,
            &sandbox,
            program_args,
            stats_target,
        )
    }
}

#[cfg(not(target_arch = "wasm32"))]
use std::process::ExitCode;

#[cfg(not(target_arch = "wasm32"))]
fn main() -> ExitCode {
    cli::entry()
}
