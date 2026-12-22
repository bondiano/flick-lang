//! CLI integration tests for `examples/vm-triangle`: static checking,
//! formatting, `.fvm` and relocated `--exe` Quickbin execution, capability
//! denials, and pre-`main` service rejection on `server` / constrained `dev`.

#![cfg(all(feature = "vm", feature = "http", feature = "window"))]

use std::env;
use std::path::{Path, PathBuf};
use std::process::Output;

use crate::common::project;
use crate::vm_exe::{
    copy_executable, empty_dir, ensure_flick_vm_bin, exe_name, flick_no_path, run_clean_env,
    stderr, stdout,
};

fn triangle_project(name: &str, inject_marker: bool) -> PathBuf {
    let vm_host = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/vm-host");
    let manifest = include_str!("../../../examples/vm-triangle/flick.toml").replace(
        "../../packages/vm-host",
        &vm_host.to_string_lossy().replace('\\', "/"),
    );
    let scene = include_str!("../../../examples/vm-triangle/src/App/Scene.fl");
    let raw_main = include_str!("../../../examples/vm-triangle/src/App/Main.fl");
    let main = if inject_marker {
        raw_main.replace(
            "let main () =\n",
            "let main () =\n  Platform.stdout_line \"MARKER:entered-main\"\n",
        )
    } else {
        raw_main.to_owned()
    };
    project(
        name,
        &[
            ("flick.toml", &manifest),
            ("src/App/Scene.fl", scene),
            ("src/App/Main.fl", &main),
        ],
    )
}

fn gpu_passthrough_env() -> Vec<(&'static str, String)> {
    let mut vars = Vec::new();
    for key in [
        "LD_LIBRARY_PATH",
        "VK_DRIVER_FILES",
        "VK_ICD_FILENAMES",
        "XDG_RUNTIME_DIR",
        "HOME",
    ] {
        if let Ok(val) = env::var(key) {
            vars.push((key, val));
        }
    }
    vars
}

fn run_with_gpu_env(bin: &Path, cwd: &Path, args: &[&str], extra: &[(&str, &str)]) -> Output {
    let owned = gpu_passthrough_env();
    let mut env_refs: Vec<(&str, &str)> = owned.iter().map(|(k, v)| (*k, v.as_str())).collect();
    env_refs.extend_from_slice(extra);
    run_clean_env(bin, cwd, args, &env_refs)
}

#[test]
fn triangle_example_checks_formats_and_rejects_server_and_denied_caps_before_main_marker() {
    let clean_dir = triangle_project("vm_triangle_check", false);
    let check = flick_no_path(&clean_dir, &["check", "--warnings-as-errors"]);
    assert!(check.status.success(), "{}", stderr(&check));
    let fmt = flick_no_path(&clean_dir, &["fmt", "--check"]);
    assert!(fmt.status.success(), "{}", stderr(&fmt));

    let marker_dir = triangle_project("vm_triangle_marker", true);
    let built = flick_no_path(
        &marker_dir,
        &["build", "--runtime", "client", "--out-dir", "out"],
    );
    assert!(built.status.success(), "{}", stderr(&built));

    // Same `.fvm` and source must fail on `dev` constrained to `server` BEFORE main's marker.
    for path in [&[][..], &["out/main.fvm"][..]] {
        let out = flick_no_path(
            &marker_dir,
            &[&["run", "--runtime", "server"][..], path].concat(),
        );
        assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
        assert_eq!(stdout(&out), "", "marker must not run before service check");
        let err = stderr(&out);
        assert!(
            err.contains("FLICK-P012")
                && err.contains("does not provide service")
                && err.contains("server")
                && err.contains("Vm."),
            "{err}"
        );
    }

    // Building a server Quickbin from the triangle project fails up front.
    let bad_exe = flick_no_path(
        &marker_dir,
        &["build", "--runtime", "server", "--exe", "--out-dir", "bad"],
    );
    assert!(!bad_exe.status.success());
    assert!(!marker_dir.join("bad").join(exe_name("main")).exists());

    // Capability denials for graphics, window, and input reject before main's marker
    // on source runs (`flick run --deny-capability`) and standalone `.fvm` runs (`flick-vm --deny`).
    let vm_bin = ensure_flick_vm_bin();
    let fvm_str = marker_dir
        .join("out/main.fvm")
        .to_string_lossy()
        .into_owned();
    for cap in ["graphics", "window", "input"] {
        let src_out = flick_no_path(
            &marker_dir,
            &["run", "--runtime", "client", "--deny-capability", cap],
        );
        assert_eq!(
            src_out.status.code(),
            Some(1),
            "{cap}: {}",
            stderr(&src_out)
        );
        assert_eq!(
            stdout(&src_out),
            "",
            "{cap}: marker must not run when denied on source"
        );
        let src_err = stderr(&src_out);
        assert!(
            src_err.contains("denied") && src_err.contains(cap),
            "{src_err}"
        );

        let fvm_out = run_clean_env(vm_bin, &marker_dir, &["run", "--deny", cap, &fvm_str], &[]);
        assert_eq!(
            fvm_out.status.code(),
            Some(1),
            "{cap}: {}",
            stderr(&fvm_out)
        );
        assert_eq!(
            stdout(&fvm_out),
            "",
            "{cap}: marker must not run when denied on .fvm"
        );
        let fvm_err = stderr(&fvm_out);
        assert!(
            fvm_err.contains("denied") && fvm_err.contains(cap),
            "{fvm_err}"
        );
    }
}

fn verify_offscreen_output(
    label: &str,
    out: &Output,
    require_gpu: bool,
    expected: &mut Option<String>,
) {
    if out.status.success() {
        let text = stdout(out);
        assert!(
            text.starts_with("offscreen ok: interior="),
            "{label}: unexpected stdout: {text}"
        );
        assert_eq!(stderr(out), "", "{label}: unexpected stderr");
        if let Some(prev) = expected {
            assert_eq!(&text, prev, "{label}: stdout diverged");
        } else {
            *expected = Some(text);
        }
        return;
    }
    let err = stderr(out);
    if !require_gpu && err.contains("Unavailable:") {
        assert_eq!(out.status.code(), Some(1), "{label}: {err}");
        return;
    }
    panic!("{label} failed (code {:?}):\n{err}", out.status.code());
}

fn maybe_test_client_quickbin(
    flick_bin: &Path,
    dir: &Path,
    isolated: &Path,
    require_gpu: bool,
    expected: &mut Option<String>,
) {
    let client_rt = env::var_os("FLICK_VM_CLIENT_BIN")
        .map(PathBuf::from)
        .or_else(|| {
            let candidate = flick_bin
                .parent()?
                .join("runtimes/client")
                .join(format!("flick-vm{}", env::consts::EXE_SUFFIX));
            candidate.is_file().then_some(candidate)
        });
    let Some(client_rt) = client_rt else {
        return;
    };
    let client_rt_str = client_rt.to_string_lossy().into_owned();
    let built_client = run_clean_env(
        flick_bin,
        dir,
        &[
            "build",
            "--target",
            "vm",
            "--runtime",
            "client",
            "--exe",
            "--out-dir",
            "bin-client",
        ],
        &[
            ("FLICK_VM_BIN", &client_rt_str),
            ("FLICK_STD_PATH", env!("FLICK_STD_PATH")),
        ],
    );
    assert!(built_client.status.success(), "{}", stderr(&built_client));
    let client_exe = isolated.join(exe_name("triangle-client"));
    copy_executable(&dir.join("bin-client").join(exe_name("main")), &client_exe);
    let out = run_with_gpu_env(&client_exe, isolated, &["--offscreen"], &[]);
    verify_offscreen_output("relocated client quickbin", &out, require_gpu, expected);
}

#[test]
fn triangle_example_runs_offscreen_from_source_fvm_and_relocated_quickbin() {
    let require_gpu = env::var_os("FLICK_TEST_GPU").is_some();
    let dir = triangle_project("vm_triangle_run", false);

    let built_fvm = flick_no_path(&dir, &["build", "--runtime", "client", "--out-dir", "img"]);
    assert!(built_fvm.status.success(), "{}", stderr(&built_fvm));

    let built_dev_exe = flick_no_path(
        &dir,
        &[
            "build",
            "--target",
            "vm",
            "--runtime",
            "dev",
            "--exe",
            "--out-dir",
            "bin-dev",
        ],
    );
    assert!(built_dev_exe.status.success(), "{}", stderr(&built_dev_exe));

    let isolated = empty_dir("vm_triangle_isolated");
    let dev_exe = isolated.join(exe_name("triangle-dev"));
    copy_executable(&dir.join("bin-dev").join(exe_name("main")), &dev_exe);

    let flick_bin = Path::new(env!("CARGO_BIN_EXE_flick"));
    let vm_bin = ensure_flick_vm_bin();
    let fvm_str = dir.join("img/main.fvm").to_string_lossy().into_owned();
    let std_env = [("FLICK_STD_PATH", env!("FLICK_STD_PATH"))];

    let mut expected: Option<String> = None;
    for runtime in ["client", "dev"] {
        let src_out = run_with_gpu_env(
            flick_bin,
            &dir,
            &[
                "run",
                "--target",
                "vm",
                "--runtime",
                runtime,
                "--",
                "--offscreen",
            ],
            &std_env,
        );
        verify_offscreen_output(
            &format!("flick run {runtime} source"),
            &src_out,
            require_gpu,
            &mut expected,
        );
        let fvm_out = run_with_gpu_env(
            flick_bin,
            &dir,
            &[
                "run",
                "--target",
                "vm",
                "--runtime",
                runtime,
                &fvm_str,
                "--",
                "--offscreen",
            ],
            &std_env,
        );
        verify_offscreen_output(
            &format!("flick run {runtime} .fvm"),
            &fvm_out,
            require_gpu,
            &mut expected,
        );
    }
    let vm_out = run_with_gpu_env(
        vm_bin,
        &isolated,
        &["run", &fvm_str, "--", "--offscreen"],
        &[],
    );
    verify_offscreen_output(
        "standalone flick-vm .fvm",
        &vm_out,
        require_gpu,
        &mut expected,
    );
    let dev_out = run_with_gpu_env(&dev_exe, &isolated, &["--offscreen"], &[]);
    verify_offscreen_output(
        "relocated dev quickbin",
        &dev_out,
        require_gpu,
        &mut expected,
    );

    maybe_test_client_quickbin(flick_bin, &dir, &isolated, require_gpu, &mut expected);
}
