//! Standalone Flick VM runtime executable (`flick-vm`).
//!
//! Runs `.fvm` and `.fvb` images without the compiler (`flick-vm run app.fvm`) and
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

    use flick_vm::image::{ImageError, PreparedImage, VmImage};
    use flick_vm::memory_log::MEMORY_LOG;
    use flick_vm::quickbin::{
        RUNTIME_STAMP_BYTES, VmExecTier, build_runtime_stamp, read_quickbin_from_file,
    };
    use flick_vm::runner::{StatsTarget, run_prepared_image, run_standalone_image_with_stats};
    use flick_vm::runtime::{Distribution, Runtime};
    use flick_vm::sandbox::{Capability, SandboxConfig};
    use flick_vm_alloc::{Counting, start_counting};

    #[global_allocator]
    static ALLOCATOR: Counting = Counting;

    #[used]
    static FLICK_VM_RUNTIME_STAMP: [u8; RUNTIME_STAMP_BYTES] = build_runtime_stamp();

    const HELP: &str = "\
The standalone Flick virtual machine runtime

Usage:
  flick-vm run [OPTIONS] <IMAGE> [-- <ARGS>...]
  flick-vm --runtime-info   Print the compiled runtime inventory as JSON
  flick-vm --version
  flick-vm --help

Commands:
  run   Run a compiled Flick VM image (`.fvm`, or `.fvb` prepared for the Engine)

Options for `run`:
  --vm-tier <TIER>       Select the VM tier: `reference` or `engine` (the default)
  --native <on|off>      Run the Engine with or without native code (on by default where built)
  --mapped               Leave the code of a read-only `.fvb` image in its file until a call needs it
  --entry <MODULE>       Override the module whose `main` runs
  --deny <CAP>           Revoke a host capability (`fs`, `net`, `process`, `env`, `clock`, `random`, `ffi`, `plugins`, `graphics`, `window`, `input`)
  --stats-json <PATH|->  Write deterministic execution counter JSON to `<PATH>` or stderr (`-`)
  -h, --help             Print help
  -V, --version          Print version";

    pub(super) fn entry() -> ExitCode {
        // Keep the compile-time compatibility stamp live across LTO and section GC.
        let _ = black_box(&FLICK_VM_RUNTIME_STAMP);
        if env::var_os(MEMORY_LOG).is_some() {
            start_counting();
        }

        if let Ok(exe_path) = env::current_exe()
            && let Ok(mut exe_file) = File::open(&exe_path)
        {
            match read_quickbin_from_file(&mut exe_file) {
                Ok(Some(loaded)) => {
                    let program_args: Vec<String> = env::args().skip(1).collect();
                    return run_standalone_image_with_stats(
                        &loaded.image,
                        None,
                        loaded.tier,
                        &loaded.sandbox,
                        program_args,
                        None,
                        Some(&exe_path),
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
            Some("--runtime-info") => {
                println!("{}", Runtime::compiled().inventory());
                ExitCode::SUCCESS
            }
            Some("run") => run_command(&raw_args[1..]),
            Some(other) => {
                eprintln!("error: unrecognized subcommand `{other}`\n\n{HELP}");
                ExitCode::from(2)
            }
        }
    }

    /// The option among `names` that `arg` spells, as `--name value` (the
    /// value at `args[i + 1]`) or `--name=value`, with its value if present.
    fn option_value<'a>(
        args: &'a [String],
        i: usize,
        arg: &'a str,
        names: &[&'static str],
    ) -> Option<(&'static str, Option<&'a str>)> {
        names.iter().find_map(|&name| {
            if arg == name {
                Some((name, args.get(i + 1).map(String::as_str)))
            } else {
                arg.strip_prefix(name)
                    .and_then(|rest| rest.strip_prefix('='))
                    .map(|value| (name, Some(value)))
            }
        })
    }

    /// The prepared image in `file`, whose code stays there.
    #[cfg(feature = "native-host")]
    fn map_image(file: &Path) -> Result<PreparedImage, ImageError> {
        PreparedImage::map(file)
    }

    #[cfg(not(feature = "native-host"))]
    fn map_image(_: &Path) -> Result<PreparedImage, ImageError> {
        let why = "this build of the VM cannot map a file";
        Err(ImageError::Vm(why.to_owned()))
    }

    #[expect(
        clippy::too_many_lines,
        reason = "standalone flick-vm CLI argument parser and execution dispatcher"
    )]
    fn run_command(args: &[String]) -> ExitCode {
        let mut image_path: Option<&str> = None;
        let mut entry_override: Option<&str> = None;
        let mut stats_json: Option<&str> = None;
        let mut tier_name: Option<&str> = None;
        let mut native: Option<bool> = None;
        let mut is_mapped = false;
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
            if let Some((flag, val)) = option_value(args, i, arg, &["--vm-tier", "--tier"]) {
                let Some(val) = val else {
                    eprintln!("error: `{flag}` requires a value (`reference` or `engine`)");
                    return ExitCode::from(2);
                };
                if let Some(replacement) = VmExecTier::renamed(val, flag) {
                    eprintln!("error: VM tier `{val}` was renamed: use `{replacement}`");
                    return ExitCode::from(2);
                }
                if !matches!(val, "reference" | "engine") {
                    eprintln!(
                        "error: invalid VM tier `{val}` for `{flag}`; expected `reference` or `engine`"
                    );
                    return ExitCode::from(2);
                }
                tier_name = Some(val);
                i += if arg.contains('=') { 1 } else { 2 };
                continue;
            }
            if let Some((_, val)) = option_value(args, i, arg, &["--native"]) {
                native = match val {
                    Some("on") => Some(true),
                    Some("off") => Some(false),
                    _ => {
                        eprintln!("error: `--native` takes `on` or `off`");
                        return ExitCode::from(2);
                    }
                };
                i += if arg.contains('=') { 1 } else { 2 };
                continue;
            }
            if arg == "--mapped" {
                is_mapped = true;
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

        if is_mapped && native == Some(true) {
            eprintln!("error: native code needs all code in memory; use `--mapped` without it");
            return ExitCode::from(2);
        }
        let native = if is_mapped { Some(false) } else { native };
        let tier = match tier_name {
            Some("reference") => VmExecTier::Reference,
            _ => native.map_or_else(VmExecTier::default_tier, VmExecTier::engine),
        };
        if tier.native() && Runtime::compiled().distribution == Distribution::Mobile {
            eprintln!(
                "error: VM runtime `mobile` does not support `--native on`; use `--native off`"
            );
            return ExitCode::from(1);
        }
        let Some(path) = image_path else {
            eprintln!("error: missing `<IMAGE>` path for `flick-vm run`\n\n{HELP}");
            return ExitCode::from(2);
        };

        let file = Path::new(path);
        let bytes = if is_mapped {
            Vec::new()
        } else {
            match fs::read(file) {
                Ok(bytes) => bytes,
                Err(err) => {
                    eprintln!("error: cannot read VM image `{path}`: {err}");
                    return ExitCode::from(1);
                }
            }
        };
        let stats_target = stats_json.map(|raw| {
            if raw == "-" {
                StatsTarget::Stderr
            } else {
                StatsTarget::File(Path::new(raw))
            }
        });
        if is_mapped || PreparedImage::is_one(&bytes) {
            let read = if is_mapped {
                map_image(file)
            } else {
                PreparedImage::decode(&bytes)
            };
            let image = match read {
                Ok(image) => image,
                Err(err) => {
                    eprintln!("error: invalid prepared VM image `{path}`: {err}");
                    return ExitCode::from(1);
                }
            };
            drop(bytes);
            if entry_override.is_some_and(|module| module != image.entry().module) {
                eprintln!(
                    "error: `{path}` was prepared for the `main` of `{}`",
                    image.entry().module
                );
                return ExitCode::from(1);
            }
            return run_prepared_image(image, tier, &sandbox, program_args, stats_target, file);
        }
        let image = match VmImage::decode(&bytes) {
            Ok(image) => image,
            Err(err) => {
                eprintln!("error: invalid VM image `{path}`: {err}");
                return ExitCode::from(1);
            }
        };
        drop(bytes);

        run_standalone_image_with_stats(
            &image,
            entry_override,
            tier,
            &sandbox,
            program_args,
            stats_target,
            Some(Path::new(path)),
        )
    }
}

#[cfg(not(target_arch = "wasm32"))]
use std::process::ExitCode;

#[cfg(not(target_arch = "wasm32"))]
fn main() -> ExitCode {
    #[cfg(feature = "window")]
    {
        flick_vm::run_with_windows(cli::entry)
    }
    #[cfg(not(feature = "window"))]
    cli::entry()
}
