use super::{PACKAGES, RUNTIME, reachable_runtime};

fn names_of(files: &[(&'static str, &'static str)]) -> Vec<&'static str> {
    files.iter().map(|&(name, _)| name).collect()
}

#[test]
fn minimal_console_program_carries_only_core_runtime_files() {
    let code = vec![
        (
            "main.go".to_owned(),
            "package main\n\nimport \"flick.app/flickrt\"\n\nfunc main() {\n\tflickrt.Main(f_App_Main_main)\n}\n"
                .to_owned(),
        ),
        (
            "m_App_Main.go".to_owned(),
            concat!(
                "package main\n\nimport \"flick.app/flickrt\"\n\n",
                "var op_stdout = flickrt.NewOp(\"Host.Console\", \"stdout_line\")\n\n",
                "func f_App_Main_main(fb *flickrt.Fiber) flickrt.Value {\n",
                "\t_ = flickrt.Perform1(fb, op_stdout, \"ok\")\n",
                "\treturn flickrt.Unit\n",
                "}\n",
            )
            .to_owned(),
        ),
    ];
    let reached = names_of(&reachable_runtime(&code, &[]));
    assert!(
        reached.len() <= 25,
        "minimal console program reached {} of {} runtime files: {reached:?}",
        reached.len(),
        RUNTIME.len()
    );
    for required in [
        "value.go",
        "platform.go",
        "fiber.go",
        "service.go",
        "trace.go",
    ] {
        assert!(reached.contains(&required), "missing core file {required}");
    }
    for excluded in [
        "http.go",
        "http_client.go",
        "crypto.go",
        "regexp.go",
        "sql.go",
        "datetime.go",
        "datetime_intl.go",
        "json.go",
        "bigint_ops.go",
        "clock.go",
        "random.go",
        "process_run.go",
        "testing.go",
        "testclock.go",
        "metric.go",
        "tracer.go",
    ] {
        assert!(
            !reached.contains(&excluded),
            "minimal console program unexpectedly included {excluded}: {reached:?}"
        );
    }
}

#[test]
fn host_services_and_bigint_imports_seed_their_runtime_providers() {
    let clock_code = vec![(
        "m_App.go".to_owned(),
        "package main\n\nimport \"flick.app/flickrt\"\n\nvar op = flickrt.NewOp(\"Host.Clock\", \"current_time_millis\")\n"
            .to_owned(),
    )];
    assert!(names_of(&reachable_runtime(&clock_code, &[])).contains(&"clock.go"));

    let random_code = vec![(
        "m_App.go".to_owned(),
        "package main\n\nimport \"flick.app/flickrt\"\n\nvar op = flickrt.NewOp(\"Host.Random\", \"next\")\n"
            .to_owned(),
    )];
    assert!(names_of(&reachable_runtime(&random_code, &[])).contains(&"random.go"));

    let process_code = vec![(
        "m_App.go".to_owned(),
        "package main\n\nimport \"flick.app/flickrt\"\n\nvar op = flickrt.NewOp(\"Host.Process\", \"spawn\")\n"
            .to_owned(),
    )];
    let proc_reached = names_of(&reachable_runtime(&process_code, &[]));
    assert!(proc_reached.contains(&"process_run.go"));
    assert!(proc_reached.contains(&"process_posix.go"));
    assert!(proc_reached.contains(&"process_windows.go"));

    let big_code = vec![(
        "ffi_big.go".to_owned(),
        "package main\n\nimport (\n\t\"flick.app/flickrt\"\n\t\"math/big\"\n)\n\nfunc makeBig() flickrt.Value { return big.NewInt(1) }\n"
            .to_owned(),
    )];
    assert!(names_of(&reachable_runtime(&big_code, &[])).contains(&"bigint_ops.go"));
}

#[test]
fn optional_packages_and_dot_imports_include_their_runtime_dependencies() {
    let pg = PACKAGES
        .iter()
        .find(|p| p.name == "flickpg")
        .expect("flickpg package");
    let reached = names_of(&reachable_runtime(&[], &[pg]));
    assert!(reached.contains(&"sql_db.go"));

    let dot_code = vec![(
        "ffi_dot.go".to_owned(),
        "package main\n\nimport . \"flick.app/flickrt\"\n\nvar _ Value = Unit\n".to_owned(),
    )];
    assert_eq!(reachable_runtime(&dot_code, &[]).len(), RUNTIME.len());
}
