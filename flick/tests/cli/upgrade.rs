//! Update an isolated copy of the running CLI from local release fixtures.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::{env, fs};

use sha2::{Digest, Sha256};

use crate::common::{project, write_script};

const CURRENT: &str = env!("CARGO_PKG_VERSION");
const NEXT: &str = "999.1.2";

const CURL: &str = r#"#!/bin/sh
set -eu
while [ "$#" -gt 0 ]; do
  case "$1" in
    https://*) url=$1 ;;
    -o|--output) shift; output=$1 ;;
  esac
  shift
done
echo "$url" >> "$HOME/requests"
case "$url" in
  'https://api.github.com/repos/bondiano/flick-lang/releases?per_page=30')
    cat "$HOME/releases.json"; exit ;;
  'https://api.github.com/repos/bondiano/flick-lang/releases?per_page=30&page=2')
    cat "$HOME/releases-2.json"; exit ;;
  */releases/latest/download/*) tag=$(cat "$HOME/latest-tag"); file=${url##*/} ;;
  */releases/download/v*/*)
    asset=${url#*/releases/download/}
    tag=${asset%%/*}
    file=${asset#*/} ;;
  *) exit 1 ;;
esac
case "$file" in
  *.tar.gz) cp "$HOME/$tag.tar.gz" "$output" ;;
  *.tar.gz.sha256)
    printf '%s  %s\n' "$(cat "$HOME/$tag.digest")" "${file%.sha256}" > "$output" ;;
  *) exit 1 ;;
esac
"#;

struct Install {
    home: PathBuf,
    bin: PathBuf,
}

impl Install {
    fn new(name: &str, relative_bin: &str) -> Self {
        let home = project(
            name,
            &[("flick.toml", "[invalid project"), ("requests", "")],
        );
        let bin = home.join(relative_bin);
        fs::create_dir_all(&bin).expect("install directory");
        write_script(&home.join("curl"), CURL);
        Self { home, bin }
    }

    fn copy_current_tools(&self) {
        let copied = Command::new("cp")
            .arg(env!("CARGO_BIN_EXE_flick"))
            .arg(self.bin.join("flick"))
            .status()
            .expect("copy the CLI");
        assert!(copied.success());
        write_script(
            &self.bin.join("flick-vm"),
            &format!("#!/bin/sh\necho 'flick-vm {CURRENT}'\n"),
        );
    }

    fn bootstrap(&self) {
        self.archive(CURRENT);
        let out = self
            .command(Path::new("sh"))
            .arg(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../docs/public/install.sh"
            ))
            .env("FLICK_BIN_DIR", &self.bin)
            .env("FLICK_VERSION", CURRENT)
            .output()
            .expect("run shell installer");
        assert!(out.status.success(), "{out:?}");
        // Run the real CLI in place of the fixture program of the same version.
        self.copy_current_tools();
        fs::write(self.home.join("requests"), "").expect("reset bootstrap request log");
    }

    fn list_release(&self, version: &str) {
        let release =
            |tag: &str| serde_json::json!({ "tag_name": tag, "prerelease": false, "draft": false });
        let mut first = vec![release("std-v9999.0.0"); 30];
        first[0] = release("v0.0.0");
        first[1] = release("v9999.0.1");
        first[1]["draft"] = true.into();
        first[2] = release("v9999.0.2");
        first[2]["prerelease"] = true.into();
        first[3] = release("v9999.0.3-rc.1");
        first[4] = release("v9999.0.4+local");
        let second = vec![
            release("v0.0.0"),
            release(&format!("v{version}")),
            release("v0.0.0"),
        ];
        for (name, list) in [("releases.json", first), ("releases-2.json", second)] {
            fs::write(
                self.home.join(name),
                serde_json::to_vec(&list).expect("JSON"),
            )
            .expect("release list");
        }
    }

    fn archive(&self, version: &str) -> String {
        for tool in ["flick", "flick-vm"] {
            // every run but a version query is logged, as the installer's warm-up is
            write_script(
                &self.home.join(tool),
                &format!(
                    "#!/bin/sh\n[ \"$1\" = --version ] || echo \"{tool} $*\" >> \"$HOME/runs\"\necho '{tool} {version}'\n"
                ),
            );
        }
        let archive = self.home.join(format!("v{version}.tar.gz"));
        let packed = Command::new("tar")
            .current_dir(&self.home)
            .arg("-czf")
            .arg(&archive)
            .args(["flick", "flick-vm"])
            .status()
            .expect("create release archive");
        assert!(packed.success());
        let digest = format!("{:x}", Sha256::digest(fs::read(archive).expect("archive")));
        fs::write(self.home.join(format!("v{version}.digest")), &digest).expect("release checksum");
        fs::write(self.home.join("latest-tag"), format!("v{version}")).expect("latest archive");
        digest
    }

    fn command(&self, program: &Path) -> Command {
        let paths = [
            self.home.as_path(),
            Path::new("/usr/bin"),
            Path::new("/bin"),
        ];
        let mut cmd = Command::new(program);
        cmd.current_dir(&self.home)
            .env_clear()
            .env("HOME", &self.home)
            .env("PATH", env::join_paths(paths).expect("PATH"))
            .env("FLICK_BIN_DIR", self.home.join("other bin"))
            .env("FLICK_VERSION", "0.0.1");
        cmd
    }

    fn run(&self, args: &[&str]) -> Output {
        self.command(&self.bin.join("flick"))
            .args(args)
            .output()
            .expect("run installed CLI")
    }

    fn requests(&self) -> String {
        fs::read_to_string(self.home.join("requests")).expect("curl log")
    }

    /// What the installed fixture programs ran for, apart from their version.
    fn runs(&self) -> String {
        fs::read_to_string(self.home.join("runs")).unwrap_or_default()
    }

    fn assert_versions(&self, version: &str) {
        for tool in ["flick", "flick-vm"] {
            let out = Command::new(self.bin.join(tool))
                .arg("--version")
                .current_dir(&self.home)
                .env("HOME", &self.home)
                .output()
                .expect("version");
            assert!(out.status.success(), "{out:?}");
            assert_eq!(
                String::from_utf8_lossy(&out.stdout).trim(),
                format!("{tool} {version}")
            );
        }
    }
}

impl Drop for Install {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.home);
    }
}

#[test]
fn failed_upgrades_preserve_both_tools_and_retry_updates_the_running_installation() {
    let install = Install::new("upgrade_retry", "custom bin");
    install.bootstrap();
    install.list_release(NEXT);
    let digest = install.archive(NEXT);
    let checksum = install.home.join(format!("v{NEXT}.digest"));
    fs::write(&checksum, "0".repeat(64)).expect("bad checksum");
    let failed = install.run(&["upgrade"]);
    assert!(!failed.status.success(), "{failed:?}");
    assert!(
        String::from_utf8_lossy(&failed.stderr).contains("checksum"),
        "{failed:?}"
    );
    install.assert_versions(CURRENT);
    fs::write(checksum, digest).expect("correct checksum");

    // Fail the last rename after the VM has been replaced.
    let mv = install.home.join("mv");
    write_script(
        &mv,
        r#"#!/bin/sh
for dest do :; done
[ "$dest" != "$HOME/custom bin/flick" ] || exit 1
exec /bin/mv "$@"
"#,
    );
    let failed = install.run(&["upgrade"]);
    assert!(!failed.status.success(), "{failed:?}");
    install.assert_versions(CURRENT);
    fs::remove_file(mv).expect("allow the rename on retry");
    let upgraded = install.run(&["upgrade"]);
    assert!(upgraded.status.success(), "{upgraded:?}");
    install.assert_versions(NEXT);
    assert!(!install.home.join("other bin").exists());
}

/// After it places `flick`, the installer runs one phrase with it, so the
/// first phrase or build of the user finds the standard library in the cache
/// of that binary; `flick upgrade` does it for the new binary.
#[test]
fn an_install_and_an_upgrade_prepare_the_standard_library_with_the_new_flick() {
    let install = Install::new("install_warm", "bin");
    install.bootstrap();
    let warm = "flick repl --quiet --eval 0\n";
    assert_eq!(install.runs(), warm);
    install.list_release(NEXT);
    install.archive(NEXT);
    let upgraded = install.run(&["upgrade"]);
    assert!(upgraded.status.success(), "{upgraded:?}");
    install.assert_versions(NEXT);
    assert_eq!(install.runs(), warm.repeat(2));
}

#[test]
fn a_default_install_skips_equal_and_older_releases_without_downloading_them() {
    let install = Install::new("upgrade_current", ".local/bin");
    install.bootstrap();
    for version in [CURRENT, "0.0.1"] {
        install.list_release(version);
        let out = install.run(&["upgrade"]);
        assert!(out.status.success(), "{out:?}");
    }
    let requests = install.requests();
    assert!(requests.contains("&page=2"), "{requests}");
    assert!(!requests.contains("/download/"), "{requests}");
    install.assert_versions(CURRENT);
}

#[test]
fn malformed_release_data_fails_but_an_unavailable_api_falls_back_without_downgrading() {
    let install = Install::new("upgrade_fallback", ".local/bin");
    install.bootstrap();
    install.archive("0.0.1");
    let list = install.home.join("releases.json");
    fs::write(&list, "broken JSON").expect("malformed response");
    let malformed = install.run(&["upgrade"]);
    assert!(!malformed.status.success(), "{malformed:?}");
    assert!(
        String::from_utf8_lossy(&malformed.stderr).contains("invalid compiler release list"),
        "{malformed:?}"
    );
    assert!(!install.requests().contains("/download/"));
    fs::remove_file(list).expect("make curl fail");
    let fallback = install.run(&["upgrade"]);
    assert!(fallback.status.success(), "{fallback:?}");
    assert!(install.requests().contains("/latest/download/"));
    install.assert_versions(CURRENT);
}

#[test]
fn offline_and_unmanaged_installations_stop_before_network_access() {
    let install = Install::new("upgrade_unmanaged", ".local/bin");
    install.copy_current_tools();
    let offline = install.run(&["--offline", "upgrade"]);
    assert!(!offline.status.success(), "{offline:?}");
    assert!(
        String::from_utf8_lossy(&offline.stderr).contains("offline"),
        "{offline:?}"
    );
    let unmanaged = install.run(&["upgrade"]);
    assert!(!unmanaged.status.success(), "{unmanaged:?}");
    assert!(
        String::from_utf8_lossy(&unmanaged.stderr).contains("brew upgrade"),
        "{unmanaged:?}"
    );
    assert!(install.requests().is_empty());
    install.assert_versions(CURRENT);
}
