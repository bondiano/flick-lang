use super::*;

#[test]
#[ignore = "runs native binaries where there is LLVM; run `just e2e-tests`"]
fn independent_projects_reuse_a_native_specialization_template() {
    let (a, geo_a) = fetched("specialization-producer");
    let (b, geo_b) = fetched("specialization-consumer");
    let slots = ["x"; 80].join(", ");
    let library =
        format!("module Geo exposing (repeat)\n\nrepeat : a -> List a\nlet repeat x = [{slots}]\n");
    fs::write(geo_a, &library).expect("producer library");
    fs::write(geo_b, &library).expect("consumer library");
    let shared = a.join("shared-cache");
    // the templates are chosen before LLVM runs: without it the build stops at the IR
    let llvm = common::has_llvm_native_tools();
    let mut request = None;
    for (root, value, profile, cache, out, event) in [
        (
            &a,
            11,
            "release",
            &shared,
            "cold",
            Some("0 reused, 1 built"),
        ),
        (
            &b,
            37,
            "release",
            &shared,
            "warm",
            Some("1 reused, 0 built"),
        ),
        (&a, 11, "debug", &a.join("generic-cache"), "generic", None),
        (&b, 37, "debug", &b.join("generic-cache"), "generic", None),
    ] {
        let main = format!(
            "module App.Main exposing (main)\nimport Geo exposing (repeat)\nimport Host\nimport Platform\nimport Option\nimport List\n\nmain : Unit ->{{Host.Console; AppError}} Unit\nlet main () = Platform.stdout_line (show (Option.with_default 0 (List.head (repeat {value}))))\n"
        );
        fs::write(root.join("app/src/App/Main.fl"), main).expect("project-specific entry");
        let tools = "\"flick/native\" = [\"opt\", \"llc\", \"clang\"]";
        let manifest =
            (APP.replace("DEPENDENCY", FETCHED)).replace("\"flick/go\" = [\"go\"]", tools);
        fs::write(root.join("app/flick.toml"), manifest).expect("the tools of the target");
        let mut args = vec![
            "build",
            "--target",
            "native",
            "--profile",
            profile,
            "--timings",
            "--out-dir",
            out,
        ];
        args.extend((!llvm).then_some("--ir-only"));
        let cache = cache.to_str().expect("UTF-8 test cache directory");
        let (status, stderr) = flick_output(root, cache, &args);
        assert_eq!(status, Some(0), "{stderr}");
        if let Some(event) = event {
            let prefix = format!("Specialization Geo.repeat: {event} [");
            let key = stderr
                .lines()
                .find_map(|line| line.trim().strip_prefix(&prefix)?.strip_suffix(']'))
                .unwrap_or_else(|| panic!("{stderr}"));
            assert_eq!(key.len(), 64);
            if let Some(first) = request.replace(key.to_owned()) {
                assert_eq!(
                    first, key,
                    "both projects requested the same specialization"
                );
            }
        }
        let dist = root.join("app").join(out);
        assert!(!dist.join(".flick-templates").exists());
        if !llvm {
            continue;
        }
        let output = Command::new(dist.join(executable(MAIN_ENTRY)))
            .output()
            .expect("native executable");
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, format!("{value}\n").as_bytes());
    }
}
