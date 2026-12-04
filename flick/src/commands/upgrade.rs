//! Self-update for standalone toolchains installed by the release installer.

use std::ffi::OsStr;
use std::path::Path;
use std::process::{Command, ExitCode, ExitStatus, Stdio};
use std::{env, fs};

use crate::args::GlobalArguments;
use crate::{child, report, toolchain};

mod release;

pub fn upgrade(global: &GlobalArguments) -> ExitCode {
    match run(global) {
        Ok(status) => ExitCode::from(child::code(status)),
        Err(message) => {
            report::event(global, "log", "flick", &format!("flick upgrade: {message}"));
            ExitCode::from(2)
        }
    }
}

fn run(global: &GlobalArguments) -> Result<ExitStatus, String> {
    if global.offline {
        return Err(
            "checking for a release requires network access. Run again without `--offline`.".into(),
        );
    }
    if !cfg!(any(target_os = "linux", target_os = "macos")) {
        return Err("self-update supports install.sh installations on macOS and Linux. \
            Download the release for your platform from https://github.com/bondiano/flick-lang/releases.".into());
    }
    let exe = env::current_exe()
        .and_then(fs::canonicalize)
        .map_err(|err| format!("cannot locate the running compiler: {err}"))?;
    let dir = exe.parent().ok_or("the compiler has no parent directory")?;
    if exe.file_name() != Some(OsStr::new("flick")) || !installed_by_script(dir) {
        return Err(format!(
            "cannot identify {} as an install.sh installation. For Homebrew, run \
             `brew upgrade bondiano/tap/flick`. If you installed with an older install.sh, \
             rerun the current installer once in the same install directory.",
            exe.display()
        ));
    }

    let tag =
        release::latest()?.map_or_else(|| "latest".to_owned(), |version| format!("v{version}"));
    let mut command = Command::new("/bin/sh");
    command
        .args([
            "-c",
            include_str!("../../../docs/public/install.sh"),
            "flick-install",
            "--upgrade",
            toolchain::COMPILER,
            &tag,
        ])
        .env("FLICK_BIN_DIR", dir)
        .env_remove("FLICK_VERSION")
        .stdout(if global.quiet {
            Stdio::null()
        } else {
            Stdio::piped()
        });
    let signals = child::signals();
    child::spawn(&mut command, global, "log")
        .and_then(|running| running.wait(&signals))
        .map_err(|err| format!("cannot run the release installer: {err}"))
}

fn installed_by_script(dir: &Path) -> bool {
    const CONTENTS: &[u8] = b"flick-lang/install.sh\n";
    let receipt = dir.join(".flick-install");
    fs::symlink_metadata(&receipt)
        .is_ok_and(|meta| meta.is_file() && meta.len() == CONTENTS.len() as u64)
        && fs::read(receipt).is_ok_and(|contents| contents == CONTENTS)
}
