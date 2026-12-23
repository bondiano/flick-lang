//! The workflows are bounded, they report what failed, and a package tag does
//! not take the compiler's `latest` release.
//!
//! A job without `timeout-minutes` runs for GitHub's six hours; a nightly
//! that fails quietly catches nothing; and a `std-v*` release that takes
//! `latest` moves the release the installer resolves, so the compiler archive
//! it expects is not there. These are read as text: a workflow has no schema
//! here, and the assertions are about the shape of the file.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

/// The workflows this test holds. `release.yml` belongs to the distribution
/// agent and is only read, below, to pin what the compiler release must do.
const OWNED: &[&str] = &[
    "backends.yml",
    "ci.yml",
    "ci-docs.yml",
    "ci-e2e.yml",
    "ci-full.yml",
    "ci-go-macos.yml",
    "ci-lint.yml",
    "ci-unit.yml",
    "docs.yml",
    "nightly.yml",
    "packages.yml",
    "perf.yml",
    "semantic-identity.yml",
    "vm.yml",
];

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("the crate is in the repository")
        .to_path_buf()
}

fn workflow(name: &str) -> String {
    fs::read_to_string(root().join(".github/workflows").join(name))
        .unwrap_or_else(|error| panic!("a readable `.github/workflows/{name}`: {error}"))
}

/// The jobs of a workflow, each with the lines of its body.
fn jobs(text: &str) -> BTreeMap<String, Vec<String>> {
    let mut found: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut current: Option<String> = None;
    // `on:` holds `  push:` and `  pull_request:` at the depth of a job, and
    // only what comes after `jobs:` is one
    let mut in_jobs = false;
    for line in text.lines() {
        if line == "jobs:" {
            in_jobs = true;
            continue;
        }
        if !in_jobs {
            continue;
        }
        let header = line.starts_with("  ")
            && !line.starts_with("   ")
            && line.trim_end().ends_with(':')
            && line
                .trim()
                .trim_end_matches(':')
                .chars()
                .next()
                .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_');
        if header {
            let name = line.trim().trim_end_matches(':').to_owned();
            found.entry(name.clone()).or_default();
            current = Some(name);
        } else if let Some(name) = current.as_ref()
            && let Some(body) = found.get_mut(name)
        {
            body.push(line.to_owned());
        }
    }
    found
}

/// The jobs a job's `needs:` names, written `needs: a` or `needs: [a, b]`.
fn needs(body: &[String]) -> Vec<String> {
    body.iter()
        .find_map(|line| line.strip_prefix("    needs:"))
        .map_or_default(|list| {
            list.trim()
                .trim_start_matches('[')
                .trim_end_matches(']')
                .split(',')
                .map(|job| job.trim().to_owned())
                .filter(|job| !job.is_empty())
                .collect()
        })
}

/// The `gh release create` of a workflow, its continued lines joined.
fn release_create(text: &str) -> String {
    let lines: Vec<&str> = text.lines().collect();
    let at = lines
        .iter()
        .position(|line| line.contains("gh release create"))
        .expect("a `gh release create`");
    let mut command = String::new();
    for line in &lines[at..] {
        command.push_str(line);
        command.push(' ');
        if !line.trim_end().ends_with('\\') {
            break;
        }
    }
    command
}

#[test]
fn every_job_of_every_workflow_we_run_has_a_timeout() {
    for file in OWNED {
        for (job, body) in jobs(&workflow(file)) {
            // a job that calls a reusable workflow cannot hold one: the jobs
            // of the called workflow hold their own
            let reusable = body.iter().any(|line| {
                line.strip_prefix("    ")
                    .is_some_and(|rest| rest.starts_with("uses:"))
            });
            if reusable {
                continue;
            }
            assert!(
                body.iter().any(|line| {
                    line.strip_prefix("    ")
                        .is_some_and(|rest| rest.starts_with("timeout-minutes:"))
                }),
                "{file}: job `{job}` has no `timeout-minutes`, so a hang holds a runner for the \
                 six hours GitHub allows"
            );
        }
    }
}

#[test]
fn a_package_tag_does_not_take_the_latest_release() {
    let packages = release_create(&workflow("packages.yml"));
    assert!(
        packages.contains("--latest=false"),
        "a `*-v*` tag releases a package, not the compiler: without `--latest=false` it takes \
         the `latest` release the installer resolves, and the compiler archive is not there: \
         {packages}"
    );
    let backends = workflow("backends.yml");
    let creates = backends.matches("gh release create").count();
    assert_eq!(
        creates,
        backends.matches("--latest=false").count(),
        "a backend tag and the backends index are no compiler release: each needs `--latest=false`"
    );
    assert_eq!(creates, 2, "the component's release and the index's");
    let release = release_create(&workflow("release.yml"));
    assert!(
        !release.contains("--latest=false"),
        "a `v<version>` tag is the compiler release, the only release `latest` may name: {release}"
    );
}

#[test]
fn the_release_keeps_package_bytes_identical_across_platforms() {
    let build = jobs(&workflow("release.yml"))["build"].join("\n");
    let (before_checkout, after_checkout) = build
        .split_once("uses: actions/checkout@")
        .expect("the release checks out its sources");
    assert!(
        before_checkout.contains("git config --global core.autocrlf false"),
        "Windows CRLF conversion changes the official package checksums pinned in flick.lock"
    );
    assert!(after_checkout.contains("node tools/release/seed.mjs"));
}

#[test]
fn the_installer_is_tested_where_every_pull_request_sees_it() {
    let text = workflow("ci.yml");
    let job = jobs(&text)
        .into_iter()
        .find(|(_, body)| {
            body.iter()
                .any(|line| line.contains("node --test .github/actions/setup-flick"))
        })
        .map(|(job, _)| job)
        .expect(
            "the setup Action resolves the compiler release the installer downloads, so a job \
             must run `node --test .github/actions/setup-flick/install.test.mjs`",
        );
    assert!(
        text.contains("  pull_request:"),
        "`ci.yml` must run on a pull request, or job `{job}` tests the installer on main only"
    );
}

#[test]
fn the_nightly_cancels_an_older_run_and_reports_what_failed() {
    let text = workflow("nightly.yml");
    assert!(
        text.contains("cancel-in-progress: true"),
        "a newer nightly must replace the older one, as a pull request replaces its run"
    );
    let jobs = jobs(&text);
    let report = jobs
        .get("report")
        .expect("a `report` job: the nightly must say which of its jobs failed")
        .join("\n");
    let needs = report
        .lines()
        .find(|line| line.trim_start().starts_with("needs:"))
        .expect("the report depends on what it reports");
    for needed in [
        "ci",
        "vm",
        "semantic-identity",
        "fuzz",
        "certs",
        "go-oracles",
    ] {
        assert!(
            needs.contains(needed),
            "the report must depend on `{needed}`: {needs}"
        );
    }
    assert!(
        report.contains("always()") && report.contains("!cancelled()"),
        "the report runs after a failure, and not for a cancelled run"
    );
    assert!(
        report.contains("GITHUB_STEP_SUMMARY"),
        "the report writes the run's step summary"
    );
    for write in ["gh issue", "webhook", "slack", "curl "] {
        assert!(
            !report.contains(write),
            "the report writes to the run only, not through `{write}`"
        );
    }
    let fuzz = jobs.get("fuzz").expect("a `fuzz` job").join("\n");
    assert!(
        fuzz.contains("upload-artifact") && fuzz.contains("fuzz.log"),
        "a failing fuzz run must leave its log as an artifact"
    );
}

#[test]
fn docs_deploys_independently_on_push_and_dispatch() {
    let text = workflow("docs.yml");
    assert!(
        text.contains("  push:") && text.contains("  workflow_dispatch:"),
        "`docs.yml` must deploy on `main` pushes and manual `workflow_dispatch`"
    );
    assert!(
        !text.contains("workflow_run:"),
        "`docs.yml` must not wait on the full CI workflow via `workflow_run`"
    );
    let jobs = jobs(&text);
    let deploy = jobs.get("deploy").expect("a `deploy` job");
    assert!(
        deploy.join("\n").contains("actions/deploy-pages"),
        "`docs.yml` `deploy` must deploy the Pages artifact"
    );
    // the jobs publication waits on, directly or through the jobs they need
    let mut gated = BTreeSet::new();
    let mut pending = needs(deploy);
    while let Some(job) = pending.pop() {
        let body = jobs
            .get(&job)
            .unwrap_or_else(|| panic!("`deploy` waits on `{job}`, which `docs.yml` lacks"));
        if gated.insert(job) {
            pending.extend(needs(body));
        }
    }
    let checked = gated
        .iter()
        .map(|job| jobs[job].join("\n"))
        .collect::<Vec<_>>()
        .join("\n");
    for gate in [
        "docs/scripts/parity.mjs",
        "just docs-wasm",
        "docs_examples_check",
        "pnpm -C docs typecheck",
        "pnpm -C docs build",
        "docs/scripts/links.mjs",
        "docs/scripts/chunks.mjs",
    ] {
        assert!(
            checked.contains(gate),
            "`docs.yml` must run `{gate}` in a job `deploy` waits on: {gated:?}"
        );
    }
    let build = jobs.get("build").expect("a `build` job").join("\n");
    assert!(
        gated.contains("build") && build.contains("actions/upload-pages-artifact"),
        "`docs.yml` `deploy` must deploy the artifact `build` uploads"
    );
}

#[test]
fn the_site_build_starts_with_both_wasm_jobs_finished() {
    let jobs = jobs(&workflow("docs.yml"));
    let build = &jobs["build"];
    let inputs = needs(build);
    for producer in ["wasm", "wasm-release"] {
        assert!(
            inputs.iter().any(|name| name == producer),
            "the site build must not spend its timeout waiting for {producer} to get a runner"
        );
    }
    assert!(
        !build
            .iter()
            .any(|line| line.contains("until gh run download"))
    );
}

#[test]
fn the_full_windows_go_suite_does_not_upload_the_rust_cache() {
    let jobs = jobs(&workflow("ci.yml"));
    let go = jobs["go"].join("\n");
    assert!(
        go.contains("save-if: ${{ runner.os != 'Windows' || (github.event_name == 'push' && github.ref == 'refs/heads/main') }}"),
        "the full Windows suite can finish within its timeout and still time out uploading target/"
    );
}

#[test]
fn pr_ci_uses_changed_scope_and_gates_heavy_cross_platform_suites() {
    for file in ["ci.yml", "vm.yml", "semantic-identity.yml"] {
        let text = workflow(file);
        let jobs = jobs(&text);
        let changes = jobs
            .get("changes")
            .unwrap_or_else(|| panic!("{file} must define a `changes` scope job"))
            .join("\n");
        assert!(
            changes.contains("node .github/scripts/ci-scope.mjs"),
            "{file}: `changes` must invoke `.github/scripts/ci-scope.mjs`"
        );
    }

    let ci = jobs(&workflow("ci.yml"));
    for job in [
        "go",
        "go-macos",
        "lean",
        "model-vm",
        "conduit-compat",
        "e2e",
        "lint",
        "unit",
    ] {
        let body = ci[job].join("\n");
        assert!(
            body.contains("needs: changes") && body.contains("if: needs.changes.outputs."),
            "ci.yml: `{job}` must be gated by `changes` outputs"
        );
    }
    // Performance/scaling/fuzz suites stay off PR unit/e2e jobs.
    assert!(ci["unit-core"].join("\n").contains("just unit-core-fast"));
    assert!(
        ci["unit"]
            .join("\n")
            .contains("uses: ./.github/workflows/ci-unit.yml")
    );
    let ci_unit = jobs(&workflow("ci-unit.yml"));
    assert!(ci_unit["unit-vm"].join("\n").contains("just unit-vm-fast"));
    assert!(
        ci_unit["unit-flick"]
            .join("\n")
            .contains("just --no-deps unit-flick")
    );
    let ci_e2e = jobs(&workflow("ci-e2e.yml"));
    assert!(
        !ci_e2e["e2e-cases"].join("\n").contains("just bundle-size"),
        "bundle-size belongs in scheduled perf.yml rather than PR e2e-cases"
    );

    let full = workflow("ci-full.yml");
    assert!(
        full.contains("types: [labeled]") && full.contains("ci:full"),
        "ci-full.yml must trigger full runs on the `ci:full` PR label"
    );
    assert!(
        full.contains("workflow_dispatch:"),
        "ci-full.yml must support manual `workflow_dispatch`"
    );
}

#[test]
fn perf_runs_on_fast_nightly_and_full_weekly_crons_with_scoped_issue_permissions() {
    let text = workflow("perf.yml");
    assert!(
        text.contains("cron: \"17 4 * * 0,2-6\"") && text.contains("cron: \"17 4 * * 1\""),
        "perf.yml must define fast nightly (Tue-Sun) and full weekly (Monday) crons"
    );
    assert!(
        text.contains("cancel-in-progress: true"),
        "a newer perf run must supersede an older one"
    );
    let jobs = jobs(&text);
    // Only `report` may request `issues: write`; benchmark jobs stay read-only.
    for (name, body) in &jobs {
        let joined = body.join("\n");
        if name == "report" {
            assert!(
                joined.contains("issues: write"),
                "perf.yml `report` needs `issues: write` for weekly digests and severe regressions"
            );
            assert!(
                joined.contains("always()") && joined.contains("!cancelled()"),
                "perf.yml `report` must run after suite failures and skip cancelled runs"
            );
            assert!(joined.contains("tools/perf/triage.mjs"));
            assert!(joined.contains(".github/scripts/perf-issues.mjs"));
            assert!(joined.contains("GITHUB_STEP_SUMMARY"));
            let report_needs = needs(body);
            for suite in [
                "plan",
                "compiler",
                "vm",
                "scaling-and-size",
                "load",
                "flick-bench",
                "bench",
            ] {
                assert!(
                    report_needs.iter().any(|n| n == suite),
                    "perf.yml `report` must depend on `{suite}`: {report_needs:?}"
                );
            }
        } else {
            assert!(
                !joined.contains("issues: write"),
                "perf.yml `{name}` must not hold `issues: write`"
            );
        }
    }
    // Heavy weekly suites must stay gated on `run_heavy`.
    for heavy in ["load", "flick-bench", "bench"] {
        assert!(
            jobs[heavy]
                .join("\n")
                .contains("needs.plan.outputs.run_heavy == 'true'"),
            "perf.yml `{heavy}` must run only when `run_heavy == 'true'`"
        );
    }
}
