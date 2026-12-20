//! Zed uses `flick` from PATH, otherwise the release matching this extension.

use std::{fs, path::Path};
use zed_extension_api::{
    self as zed, LanguageServerId, Result, SlashCommand, SlashCommandArgumentCompletion,
    SlashCommandOutput, SlashCommandOutputSection, settings::LspSettings,
};

const SERVER_REPO: &str = "bondiano/flick-lang";
const SERVER_DIR_PREFIX: &str = "flick-v";
const REPL_SLASH_COMMAND: &str = "flick-repl";

struct Flick {
    cached_server: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ReplSlashAction {
    Eval(String),
    Interrupt,
    Restart,
    Status,
    Backend(String),
}

impl ReplSlashAction {
    fn label(&self) -> String {
        match self {
            Self::Eval(_) => "Flick REPL: eval".to_owned(),
            Self::Interrupt => "Flick REPL: interrupt".to_owned(),
            Self::Restart => "Flick REPL: restart".to_owned(),
            Self::Status => "Flick REPL: status".to_owned(),
            Self::Backend(name) => format!("Flick REPL: backend {name}"),
        }
    }

    fn default_empty_output(&self) -> &'static str {
        match self {
            Self::Eval(_) => "ok",
            Self::Interrupt => "Interrupted Flick REPL.",
            Self::Restart => "Restarted Flick REPL.",
            Self::Status => "Flick REPL is running.",
            Self::Backend(_) => "Switched Flick REPL backend.",
        }
    }

    fn to_cli_args(&self, project_root: Option<&str>) -> Vec<String> {
        let mut args = Vec::new();
        if let Some(root) = project_root
            && !root.is_empty()
        {
            args.push("--project".to_owned());
            args.push(root.to_owned());
        }
        args.push("repl".to_owned());
        args.push("--connect".to_owned());
        match self {
            Self::Eval(expr) => {
                args.push("--start".to_owned());
                args.push("--eval".to_owned());
                args.push(expr.clone());
            }
            Self::Interrupt => {
                args.push("--interrupt".to_owned());
            }
            Self::Restart => {
                args.push("--restart".to_owned());
            }
            Self::Status => {
                args.push("--status".to_owned());
            }
            Self::Backend(name) => {
                args.push("--start".to_owned());
                args.push("--eval".to_owned());
                args.push(format!(":backend {name}"));
            }
        }
        args
    }
}

fn parse_repl_slash_args(args: &[String]) -> Result<ReplSlashAction> {
    let joined = args.join(" ");
    let trimmed = joined.trim();
    if trimmed.is_empty() {
        return Err(
            "usage: /flick-repl <eval <expr> | interrupt | restart | status | backend <name>>"
                .to_owned(),
        );
    }
    let (subcommand, rest) = match trimmed.find(char::is_whitespace) {
        Some(idx) => (&trimmed[..idx], trimmed[idx..].trim()),
        None => (trimmed, ""),
    };
    match subcommand {
        "eval" => {
            if rest.is_empty() {
                Err("usage: /flick-repl eval <expr>".to_owned())
            } else {
                Ok(ReplSlashAction::Eval(rest.to_owned()))
            }
        }
        "interrupt" => {
            if rest.is_empty() {
                Ok(ReplSlashAction::Interrupt)
            } else {
                Err("`interrupt` takes no arguments".to_owned())
            }
        }
        "restart" => {
            if rest.is_empty() {
                Ok(ReplSlashAction::Restart)
            } else {
                Err("`restart` takes no arguments".to_owned())
            }
        }
        "status" => {
            if rest.is_empty() {
                Ok(ReplSlashAction::Status)
            } else {
                Err("`status` takes no arguments".to_owned())
            }
        }
        "backend" => {
            if rest.is_empty() {
                Err("usage: /flick-repl backend <name>".to_owned())
            } else {
                Ok(ReplSlashAction::Backend(rest.to_owned()))
            }
        }
        other => Err(format!(
            "unknown flick-repl action `{other}`; expected `eval <expr>`, `interrupt`, `restart`, `status`, or `backend <name>`"
        )),
    }
}

fn complete_repl_slash_args(args: &[String]) -> Vec<SlashCommandArgumentCompletion> {
    let joined = args.join(" ");
    let trimmed = joined.trim_start();

    if let Some(after_backend) = trimmed.strip_prefix("backend")
        && (after_backend.is_empty() || after_backend.starts_with(char::is_whitespace))
    {
        let query = after_backend.trim();
        return ["vm", "js", "go"]
            .into_iter()
            .filter(|name| name.starts_with(query))
            .map(|name| SlashCommandArgumentCompletion {
                label: format!("backend {name}"),
                new_text: format!("backend {name}"),
                run_command: true,
            })
            .collect();
    }

    let candidates = [
        ("eval <expr>", "eval ", false),
        ("status", "status", true),
        ("interrupt", "interrupt", true),
        ("restart", "restart", true),
        ("backend <name>", "backend ", false),
    ];
    candidates
        .into_iter()
        .filter(|(label, new_text, _)| {
            trimmed.is_empty() || label.starts_with(trimmed) || new_text.trim().starts_with(trimmed)
        })
        .map(
            |(label, new_text, run_command)| SlashCommandArgumentCompletion {
                label: label.to_owned(),
                new_text: new_text.to_owned(),
                run_command,
            },
        )
        .collect()
}

fn is_file(path: impl AsRef<Path>) -> bool {
    fs::metadata(path).is_ok_and(|meta| meta.is_file())
}

fn server_asset() -> Result<(String, zed::DownloadedFileType, &'static str)> {
    let (os, arch) = zed::current_platform();
    let arch = match arch {
        zed::Architecture::Aarch64 => "aarch64",
        zed::Architecture::X8664 => "x86_64",
        zed::Architecture::X86 => return Err("32-bit x86 is not supported".to_owned()),
    };
    Ok(match os {
        zed::Os::Mac => (
            format!("flick-{arch}-apple-darwin.tar.gz"),
            zed::DownloadedFileType::GzipTar,
            "flick",
        ),
        zed::Os::Linux => (
            format!("flick-{arch}-unknown-linux-gnu.tar.gz"),
            zed::DownloadedFileType::GzipTar,
            "flick",
        ),
        zed::Os::Windows => (
            format!("flick-{arch}-pc-windows-msvc.zip"),
            zed::DownloadedFileType::Zip,
            "flick.exe",
        ),
    })
}

impl Flick {
    fn configured_server_path(&self, worktree: Option<&zed::Worktree>) -> Option<String> {
        if let Some(wt) = worktree {
            if let Some(path) = LspSettings::for_worktree("flick", wt)
                .ok()
                .and_then(|settings| settings.binary)
                .and_then(|binary| binary.path)
            {
                return Some(path);
            }
            if let Some(path) = wt.which("flick") {
                return Some(path);
            }
        }
        if let Some(path) = self.cached_server.as_ref().filter(|path| is_file(path)) {
            return Some(path.clone());
        }
        let binary = server_asset().map_or("flick", |(_, _, bin)| bin);
        installed_server(Path::new("."), binary)
    }

    fn server_path(&mut self, id: &LanguageServerId, worktree: &zed::Worktree) -> Result<String> {
        if let Some(path) = worktree.which("flick") {
            return Ok(path);
        }
        if let Some(path) = self.cached_server.as_ref().filter(|path| is_file(path)) {
            return Ok(path.clone());
        }
        let (asset_name, file_type, binary) = server_asset()?;
        let path = release_server(id, &asset_name, file_type, binary)
            .or_else(|err| installed_server(Path::new("."), binary).ok_or(err));
        let status = match &path {
            Ok(_) => zed::LanguageServerInstallationStatus::None,
            Err(err) => zed::LanguageServerInstallationStatus::Failed(err.clone()),
        };
        zed::set_language_server_installation_status(id, &status);
        let path = path?;
        self.cached_server = Some(path.clone());
        Ok(path)
    }
}

fn release_server(
    id: &LanguageServerId,
    asset_name: &str,
    file_type: zed::DownloadedFileType,
    binary: &str,
) -> Result<String> {
    let tag = concat!("v", env!("CARGO_PKG_VERSION"));
    let dir = format!("flick-{tag}");
    let path = format!("{dir}/{binary}");
    if is_file(&path) {
        return Ok(path);
    }
    zed::set_language_server_installation_status(
        id,
        &zed::LanguageServerInstallationStatus::CheckingForUpdate,
    );
    let release = zed::github_release_by_tag_name(SERVER_REPO, tag)?;
    let asset = release
        .assets
        .iter()
        .find(|asset| asset.name == asset_name)
        .ok_or_else(|| format!("{SERVER_REPO} {tag} has no {asset_name}"))?;
    zed::set_language_server_installation_status(
        id,
        &zed::LanguageServerInstallationStatus::Downloading,
    );
    zed::download_file(&asset.download_url, &dir, file_type)?;
    zed::make_file_executable(&path)?;
    if let Ok(entries) = fs::read_dir(".") {
        for entry in entries.flatten() {
            let name = entry.file_name();
            let name = name.to_string_lossy();
            if name.starts_with(SERVER_DIR_PREFIX) && name != dir {
                fs::remove_dir_all(entry.path()).ok();
            }
        }
    }
    Ok(path)
}

fn installed_server(work_dir: &Path, binary: &str) -> Option<String> {
    fs::read_dir(work_dir)
        .ok()?
        .flatten()
        .filter_map(|entry| {
            let name = entry.file_name();
            let mut version = name.to_str()?.strip_prefix(SERVER_DIR_PREFIX)?.split('.');
            let version_key = (
                version.next()?.parse::<u64>().ok()?,
                version.next()?.parse::<u64>().ok()?,
                version.next()?.parse::<u64>().ok()?,
            );
            if version.next().is_some() {
                return None;
            }
            let path = entry.path().join(binary);
            is_file(&path).then(|| (version_key, path.to_string_lossy().into_owned()))
        })
        .max()
        .map(|(_, path)| path)
}

impl zed::Extension for Flick {
    fn new() -> Self {
        Self {
            cached_server: None,
        }
    }

    fn language_server_command(
        &mut self,
        id: &LanguageServerId,
        worktree: &zed::Worktree,
    ) -> Result<zed::Command> {
        let (path, args, env) = LspSettings::for_worktree("flick", worktree)
            .ok()
            .and_then(|settings| settings.binary)
            .map(|binary| {
                (
                    binary.path,
                    binary.arguments,
                    binary.env.unwrap_or_default(),
                )
            })
            .unwrap_or_default();
        let command = match path {
            Some(path) => path,
            None => self.server_path(id, worktree)?,
        };
        Ok(zed::Command {
            command,
            args: args.unwrap_or_else(|| vec!["lsp".to_owned(), "--stdio".to_owned()]),
            env: worktree.shell_env().into_iter().chain(env).collect(),
        })
    }

    fn complete_slash_command_argument(
        &self,
        command: SlashCommand,
        args: Vec<String>,
    ) -> Result<Vec<SlashCommandArgumentCompletion>> {
        if command.name != REPL_SLASH_COMMAND {
            return Err(format!("unknown slash command: `{}`", command.name));
        }
        Ok(complete_repl_slash_args(&args))
    }

    fn run_slash_command(
        &self,
        command: SlashCommand,
        args: Vec<String>,
        worktree: Option<&zed::Worktree>,
    ) -> Result<SlashCommandOutput> {
        if command.name != REPL_SLASH_COMMAND {
            return Err(format!("unknown slash command: `{}`", command.name));
        }
        let action = parse_repl_slash_args(&args)?;
        let binary = self
            .configured_server_path(worktree)
            .unwrap_or_else(|| "flick".to_owned());
        let project_root = worktree.map(zed::Worktree::root_path);
        let cli_args = action.to_cli_args(project_root.as_deref());

        let mut env = worktree.map_or_else(Vec::new, zed::Worktree::shell_env);
        if let Some(wt) = worktree
            && let Ok(settings) = LspSettings::for_worktree("flick", wt)
            && let Some(extra_env) = settings.binary.and_then(|b| b.env)
        {
            env.extend(extra_env);
        }

        let output = zed::process::Command::new(binary)
            .args(cli_args)
            .envs(env)
            .output()?;

        let stdout = String::from_utf8_lossy(&output.stdout).trim().to_owned();
        let stderr = String::from_utf8_lossy(&output.stderr).trim().to_owned();

        if output.status != Some(0) {
            let detail = match (stdout.is_empty(), stderr.is_empty()) {
                (false, false) => format!("{stdout}\n{stderr}"),
                (true, false) => stderr,
                (false, true) => stdout,
                (true, true) => {
                    format!("flick repl command failed with status {:?}", output.status)
                }
            };
            return Err(detail);
        }

        let text = if !stdout.is_empty() {
            stdout
        } else if !stderr.is_empty() {
            stderr
        } else {
            action.default_empty_output().to_owned()
        };

        let range = (0..text.len()).into();
        Ok(SlashCommandOutput {
            text,
            sections: vec![SlashCommandOutputSection {
                range,
                label: action.label(),
            }],
        })
    }
}

zed::register_extension!(Flick);

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn offline_cache_uses_newest_complete_server() {
        let dir = std::env::temp_dir().join(format!("zed-flick-cache-{}", std::process::id()));
        for version in ["flick-v0.9.0", "flick-v0.10.0", "unrelated-v9.0.0"] {
            let path = dir.join(version).join("flick");
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, "").unwrap();
        }
        fs::create_dir_all(dir.join("flick-v1.0.0")).unwrap();
        assert_eq!(
            installed_server(&dir, "flick"),
            Some(
                dir.join("flick-v0.10.0/flick")
                    .to_string_lossy()
                    .into_owned()
            )
        );
        fs::remove_file(dir.join("flick-v0.10.0/flick")).unwrap();
        assert_eq!(
            installed_server(&dir, "flick"),
            Some(
                dir.join("flick-v0.9.0/flick")
                    .to_string_lossy()
                    .into_owned()
            )
        );
        fs::remove_file(dir.join("flick-v0.9.0/flick")).unwrap();
        assert_eq!(installed_server(&dir, "flick"), None);
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn slash_command_parses_all_actions_and_rejects_invalid_args() {
        assert_eq!(
            parse_repl_slash_args(&["eval".into(), "1".into(), "+".into(), "2".into()]),
            Ok(ReplSlashAction::Eval("1 + 2".to_owned()))
        );
        assert_eq!(
            parse_repl_slash_args(&["eval double 21".into()]),
            Ok(ReplSlashAction::Eval("double 21".to_owned()))
        );
        assert_eq!(
            parse_repl_slash_args(&["interrupt".into()]),
            Ok(ReplSlashAction::Interrupt)
        );
        assert_eq!(
            parse_repl_slash_args(&["restart".into()]),
            Ok(ReplSlashAction::Restart)
        );
        assert_eq!(
            parse_repl_slash_args(&["status".into()]),
            Ok(ReplSlashAction::Status)
        );
        assert_eq!(
            parse_repl_slash_args(&["backend".into(), "js".into()]),
            Ok(ReplSlashAction::Backend("js".to_owned()))
        );

        assert!(parse_repl_slash_args(&[]).is_err());
        assert!(parse_repl_slash_args(&["eval".into()]).is_err());
        assert!(parse_repl_slash_args(&["backend".into()]).is_err());
        assert!(parse_repl_slash_args(&["interrupt".into(), "extra".into()]).is_err());
        assert!(parse_repl_slash_args(&["bogus".into()]).is_err());
    }

    #[test]
    fn slash_command_builds_expected_cli_args() {
        assert_eq!(
            ReplSlashAction::Eval("1 + 2".to_owned()).to_cli_args(Some("/proj")),
            vec![
                "--project",
                "/proj",
                "repl",
                "--connect",
                "--start",
                "--eval",
                "1 + 2"
            ]
        );
        assert_eq!(
            ReplSlashAction::Interrupt.to_cli_args(Some("/proj")),
            vec!["--project", "/proj", "repl", "--connect", "--interrupt"]
        );
        assert_eq!(
            ReplSlashAction::Restart.to_cli_args(None),
            vec!["repl", "--connect", "--restart"]
        );
        assert_eq!(
            ReplSlashAction::Status.to_cli_args(Some("/proj")),
            vec!["--project", "/proj", "repl", "--connect", "--status"]
        );
        assert_eq!(
            ReplSlashAction::Backend("js".to_owned()).to_cli_args(Some("/proj")),
            vec![
                "--project",
                "/proj",
                "repl",
                "--connect",
                "--start",
                "--eval",
                ":backend js"
            ]
        );
    }

    #[test]
    fn slash_command_completions_filter_actions_and_backends() {
        let all = complete_repl_slash_args(&[]);
        assert_eq!(all.len(), 5);
        assert_eq!(all[0].new_text, "eval ");
        assert!(!all[0].run_command);
        assert!(all.iter().any(|c| c.new_text == "status" && c.run_command));

        let filtered = complete_repl_slash_args(&["re".into()]);
        assert_eq!(filtered.len(), 1);
        assert_eq!(filtered[0].new_text, "restart");

        let backends = complete_repl_slash_args(&["backend".into(), "".into()]);
        let labels: Vec<&str> = backends.iter().map(|c| c.new_text.as_str()).collect();
        assert_eq!(labels, vec!["backend vm", "backend js", "backend go"]);

        let vm_only = complete_repl_slash_args(&["backend".into(), "v".into()]);
        assert_eq!(vm_only.len(), 1);
        assert_eq!(vm_only[0].new_text, "backend vm");
    }
}

#[cfg(test)]
mod icon_theme_tests;
