use std::collections::HashSet;
use std::{env, fs, process};

use flick_backend::{Backend, BackendId, BackendPin, DeclaredInputs, Limits, validate_request};
use flick_backend_js::Javascript;
use flick_core::build::Extras;
use flick_core::diagnostics::Severity;
use flick_core::project;
use flick_core::source::SourceMap;
use flick_ir::{LangItem, Namespace};

use super::*;
use crate::backends::Selected;
use crate::backends::options::ResolvedOptions;
use crate::backends::request::Prepared;
use crate::commands::build::Purpose;
use crate::sources::FsHost;

fn minimal_compilation(tag: &str) -> (Compilation, SourceMap) {
    let root = env::temp_dir().join(format!("flick-reach-{tag}-{}", process::id()));
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(&root).expect("temp dir");
    let main = root.join("Main.fl");
    fs::write(
        &main,
        "module Main exposing (main)\nmain : Unit -> Unit\nlet main () = ()\n",
    )
    .expect("write Main.fl");
    let host = FsHost::new();
    let mut sources = SourceMap::default();
    let (diagnostics, compilation) = project::compile(&host, &mut sources, None, &[main]);
    assert!(
        !diagnostics.iter().any(|d| d.severity == Severity::Error),
        "{diagnostics:?}"
    );
    let _ = fs::remove_dir_all(&root);
    (compilation, sources)
}

fn selected_names(
    builtins: &'static BuiltinModules,
    interfaces: &[Interface],
    compilation: &Compilation,
    reachability: &Reachability<'_>,
) -> HashSet<&'static str> {
    let edges = builtin_edges_of(false);
    select_builtins((builtins, edges), interfaces, compilation, reachability)
        .into_iter()
        .enumerate()
        .filter_map(|(i, chosen)| chosen.map(|_| builtins.modules[i].name.as_str()))
        .collect()
}

#[test]
#[allow(clippy::too_many_lines)]
fn closure_reaches_builtins_via_entry_runner_test_root_root_handler_and_lang_item() {
    let (compilation, mut sources) = minimal_compilation("closure");
    let builtins = build::builtin_bundle_of(false);
    let interfaces = types::builtins_of(false);
    let base_lang = ir::lang_items_of(["Main"]);

    // Baseline: minimal Main with no extra roots or root handlers.
    let base = selected_names(
        builtins,
        interfaces,
        &compilation,
        &Reachability {
            all_builtins: false,
            include_type_deps: false,
            extra_roots: vec!["Main"],
            root_handlers: vec![],
            lang: base_lang.clone(),
        },
    );
    // Pick four distinct real built-in modules NOT reached by the minimal baseline.
    let runner_mod = "Runner.Browser";
    let test_root_mod = "Trie";
    let handler_mod = "PriorityQueue";
    let unreached_service = "Database";
    let unreached_handler = "RegExp";
    let lang_owner_mod = "Cache";
    for candidate in [
        runner_mod,
        test_root_mod,
        handler_mod,
        unreached_service,
        unreached_handler,
        lang_owner_mod,
    ] {
        assert!(
            builtins.modules.iter().any(|m| m.name == candidate),
            "expected built-in `{candidate}` to exist"
        );
        assert!(
            !base.contains(candidate),
            "`{candidate}` must be unreached in minimal baseline"
        );
    }

    // 1. Entry runner reaches `runner_mod` (and not the other unreached modules),
    // verified both directly and through `Reachability::for_request`.
    let runner_entries = vec![Entry {
        name: "main".into(),
        symbol: Symbol {
            module: "Main".into(),
            name: "main".into(),
        },
        runner: Some(runner_mod.into()),
    }];
    let runner_plan = BuildPlan {
        purpose: Purpose::Build,
        backend: Selected::Native,
        target: "js".into(),
        target_overridden: false,
        options: ResolvedOptions::js(false, false, false, false, false),
        inspect_module: None,
        out_dir: "unused-runner-out".into(),
        entries: vec![("main".into(), "Main".into())],
        typescript: false,
        stages_by_class: false,
        suites: vec![],
        extras: Extras::default(),
        release: false,
        cacheable: false,
    };
    let env_wire = Environment {
        backend: "js".into(),
        platform: "node".into(),
    };
    let via_runner = selected_names(
        builtins,
        interfaces,
        &compilation,
        &Reachability::for_request(
            &compilation,
            &runner_plan,
            &runner_entries,
            &[],
            &env_wire,
            None,
        ),
    );
    assert!(via_runner.contains(runner_mod));
    assert!(!via_runner.contains(test_root_mod));
    assert!(!via_runner.contains(handler_mod));
    assert!(!via_runner.contains(lang_owner_mod));

    // 2. Test root reaches `test_root_mod`.
    let via_test_root = selected_names(
        builtins,
        interfaces,
        &compilation,
        &Reachability {
            all_builtins: false,
            include_type_deps: false,
            extra_roots: vec!["Main", test_root_mod],
            root_handlers: vec![],
            lang: base_lang.clone(),
        },
    );
    assert!(via_test_root.contains(test_root_mod));
    assert!(!via_test_root.contains(runner_mod));
    assert!(!via_test_root.contains(handler_mod));
    assert!(!via_test_root.contains(lang_owner_mod));

    // 3. Root handler reaches `handler_mod` ONLY when its service module is in the set;
    // a handler for an unreached service (`unreached_service`) stays excluded.
    let via_root_handler = selected_names(
        builtins,
        interfaces,
        &compilation,
        &Reachability {
            all_builtins: false,
            include_type_deps: false,
            extra_roots: vec!["Main"],
            root_handlers: vec![
                ("Prelude", handler_mod),
                (unreached_service, unreached_handler),
            ],
            lang: base_lang.clone(),
        },
    );
    assert!(via_root_handler.contains(handler_mod));
    assert!(
        !via_root_handler.contains(unreached_handler),
        "handler for an unreached service must not be included"
    );
    assert!(!via_root_handler.contains(runner_mod));
    assert!(!via_root_handler.contains(test_root_mod));
    assert!(!via_root_handler.contains(lang_owner_mod));

    // 4. Lang item reaches `lang_owner_mod`.
    let mut with_lang = base_lang;
    with_lang.push(LangItem {
        lang: "test_only_role".into(),
        module: lang_owner_mod.into(),
        namespace: Namespace::Type,
        name: "Cache".into(),
        package: None,
    });
    let via_lang = selected_names(
        builtins,
        interfaces,
        &compilation,
        &Reachability {
            all_builtins: false,
            include_type_deps: false,
            extra_roots: vec!["Main"],
            root_handlers: vec![],
            lang: with_lang,
        },
    );
    assert!(via_lang.contains(lang_owner_mod));
    assert!(!via_lang.contains(runner_mod));
    assert!(!via_lang.contains(test_root_mod));
    assert!(!via_lang.contains(handler_mod));

    // 5. End-to-end Prepared::prepare leaves request.program empty pre-encode,
    // omits unreached Database + Database.pg root handler, includes test_roots
    // and entry runners, and validates cleanly.
    let host = FsHost::new();
    let js_desc = Javascript.describe();
    let pin = BackendPin {
        identity: BackendId {
            id: "test/reachability".into(),
            version: "1.0.0".into(),
        },
        sha256: flick_backend::sha256(b"test component"),
    };
    let plan = BuildPlan {
        purpose: Purpose::Build,
        backend: Selected::Native,
        target: "js".into(),
        target_overridden: false,
        options: ResolvedOptions::js(false, false, false, false, false),
        inspect_module: None,
        out_dir: "unused-reachability-out".into(),
        entries: vec![("main".into(), "Main".into())],
        typescript: false,
        stages_by_class: false,
        suites: vec![test_root_mod.into()],
        extras: Extras::default(),
        release: false,
        cacheable: false,
    };
    let mut prepared = Prepared::prepare(
        &host,
        &mut sources,
        None,
        &compilation,
        &plan,
        pin,
        &js_desc,
    );
    assert!(
        prepared.request.program.is_empty(),
        "Prepared::prepare leaves request.program empty until pre-encode validation runs"
    );
    let names = prepared.program.module_names();
    assert!(names.contains(&"Main"));
    assert!(names.contains(&test_root_mod));
    assert!(!names.contains(&unreached_service));
    assert!(
        !prepared
            .request
            .root_handlers
            .iter()
            .any(|h| h.service.module == unreached_service),
        "unreached service root handler must be omitted"
    );
    assert!(
        !prepared
            .request
            .modules
            .iter()
            .any(|m| m.name == unreached_service),
        "unreached module metadata must be omitted"
    );
    assert!(
        !prepared
            .request
            .sources
            .iter()
            .any(|s| s.name.contains(unreached_service)),
        "unreached module source input must be omitted"
    );
    let mut inputs = DeclaredInputs::new(&prepared.request.inputs, |id| {
        prepared.bytes.get(id).cloned()
    })
    .expect("verified inputs");
    flick_backend::validate_request_program(
        &prepared.request,
        &prepared.program.as_view(),
        &mut inputs,
        Limits::default(),
    )
    .expect("pre-encode validation succeeds");
    prepared.request.program = prepared.program.as_view().to_cbor();
    validate_request(&prepared.request, &mut inputs, Limits::default())
        .expect("post-encode byte validation agrees");
}
