use crate::types::Ownership;
use std::time::Duration;
#[cfg(not(unix))]
use std::time::Instant;

#[cfg(unix)]
use rustix::time::{ClockId, clock_gettime};

use super::*;
use crate::iface::{Decl, Entity, Export, Interface, Namespace};
use crate::repl::Session;
use crate::source::FileId;
use crate::types::{
    ArrowStage, Binder, Effects, Elem, Form, Instance, Kind, ParamName, Row, Type, TypeDef,
    builtins,
};

#[path = "tests_subsumption.rs"]
mod subsumption;

pub(super) fn export_val(module: &str, name: &str, scheme: Type) -> Export {
    Export {
        entity: Entity {
            module: module.to_owned(),
            namespace: Namespace::Value,
            name: name.to_owned(),
        },
        decl: Decl::Let,
        parent: None,
        scheme: Some(scheme),
        definition: None,
        blocked: None,
        at: None,
        #[cfg(not(target_arch = "wasm32"))]
        via: Vec::new(),
    }
}

pub(super) fn export_class(
    module: &str,
    name: &str,
    params: Vec<&str>,
    supers: Vec<Type>,
) -> Export {
    Export {
        entity: Entity {
            module: module.to_owned(),
            namespace: Namespace::Type,
            name: name.to_owned(),
        },
        decl: Decl::Class,
        parent: None,
        scheme: None,
        definition: Some(Box::new(TypeDef::of(
            Kind::Arrow(Box::new(Kind::Type), Box::new(Kind::Constraint)),
            Form::Class {
                params: params.into_iter().map(str::to_owned).collect(),
                supers,
                fundeps: Vec::new(),
                methods: Vec::new(),
                defaults: Vec::new(),
                default_sigs: Vec::new(),
                derive: false,
                param_ownership: Vec::new(),
            },
        ))),
        blocked: None,
        at: None,
        #[cfg(not(target_arch = "wasm32"))]
        via: Vec::new(),
    }
}

pub(super) fn iface_with(
    module: &str,
    exports: Vec<Export>,
    instances: Vec<Instance>,
) -> Interface {
    Interface {
        module: module.to_owned(),
        exports,
        instances,
        ..Interface::default()
    }
}

pub(super) fn forall(vars: &[&str], constraints: Vec<Type>, body: Type) -> Type {
    Type::Forall {
        vars: vars
            .iter()
            .map(|&v| Binder {
                name: v.to_owned(),
                kind: Kind::Type,
                ownership: Ownership::Unrestricted,
            })
            .collect(),
        constraints,
        body: Box::new(body),
    }
}

pub(super) fn int_ty() -> Type {
    Type::con("Prelude", "Int")
}

pub(super) fn string_ty() -> Type {
    Type::con("Prelude", "String")
}

pub(super) fn bool_ty() -> Type {
    Type::con("Prelude", "Bool")
}

pub(super) fn unit_ty() -> Type {
    Type::con("Prelude", "Unit")
}

pub(super) fn eff_fun(param: Type, services: &[&str], errors: &[&str], result: Type) -> Type {
    let srv_entries: Vec<(Elem, Type)> = services
        .iter()
        .map(|s| {
            let (m, n) = s.rsplit_once('.').unwrap_or(("", s));
            (Elem::Named((*s).to_owned()), Type::con(m, n))
        })
        .collect();
    let err_entries: Vec<(Elem, Type)> = errors
        .iter()
        .map(|e| {
            let (m, n) = e.rsplit_once('.').unwrap_or(("", e));
            (Elem::Named((*e).to_owned()), Type::con(m, n))
        })
        .collect();
    Type::Fun {
        param_name: ParamName::none(),
        param: Box::new(param),
        effects: Some(Box::new(Effects::new(
            Type::Row(Row::closed(srv_entries)),
            Type::Row(Row::closed(err_entries)),
        ))),
        stage: ArrowStage::Pure,
        result: Box::new(result),
    }
}

#[test]
fn list_map_ranks_first_for_exact_and_permuted_queries() {
    let index = SearchIndex::from_interfaces(builtins());
    let file = FileId::new(0);

    let exact = index
        .search("(a -> b) -> List a -> List b", file, SearchLimit::Default)
        .expect("valid type query");
    assert!(!exact.is_name_search);
    let first = exact.hits.first().expect("expected at least one match");
    assert_eq!(first.display_name, "List.map", "hits: {:?}", exact.hits);
    assert_eq!(
        first.match_kind,
        SearchHitKind::Type(MatchDistance {
            kind: MatchKind::Exact,
            extra_constraints: 0,
            permutation_swaps: 0,
            instantiations: 0,
            subsumption_steps: 0,
        })
    );

    let permuted = index
        .search("List a -> (a -> b) -> List b", file, SearchLimit::Default)
        .expect("valid permuted query");
    assert!(!permuted.is_name_search);
    let perm_first = permuted.hits.first().expect("expected permuted match");
    assert_eq!(
        perm_first.display_name, "List.map",
        "permuted hits: {:?}",
        permuted.hits
    );
    assert!(matches!(
        perm_first.match_kind,
        SearchHitKind::Type(MatchDistance {
            kind: MatchKind::Permutation,
            permutation_swaps: 1,
            ..
        })
    ));
}

#[test]
fn int_to_string_finds_show_and_repl_phrase_function() {
    let mut session = Session::with_target("vm");
    session
        .enter("format_num : Int -> String\nlet format_num n = show n")
        .expect("accept phrase");

    let outcome = session
        .search("Int -> String", SearchLimit::Default)
        .expect("search succeeds");
    assert!(!outcome.is_name_search);
    let names: Vec<&str> = outcome
        .hits
        .iter()
        .map(|h| h.display_name.as_str())
        .collect();
    assert!(
        names.contains(&"format_num"),
        "expected REPL phrase function `format_num` in {names:?}"
    );
    assert!(
        names.contains(&"Int.to_string"),
        "expected `Int.to_string` in {names:?}"
    );
    assert!(names.contains(&"show"), "expected `show` in {names:?}");
    let rendered = format_search_outcome(&outcome, "Int -> String");
    assert!(rendered.contains("format_num : Int -> String  -- <repl:1>"));
}

#[test]
fn ranking_orders_exact_instantiation_permutation_extra_constraints() {
    let mod_iface = iface_with(
        "Demo",
        vec![
            export_val(
                "Demo",
                "exact_fn",
                forall(
                    &["a"],
                    vec![],
                    Type::pure_fun(
                        Type::Var("a".into()),
                        Type::pure_fun(string_ty(), bool_ty()),
                    ),
                ),
            ),
            export_val(
                "Demo",
                "inst_fn",
                forall(
                    &["a", "b"],
                    vec![],
                    Type::pure_fun(
                        Type::Var("a".into()),
                        Type::pure_fun(Type::Var("b".into()), bool_ty()),
                    ),
                ),
            ),
            export_val(
                "Demo",
                "perm_fn",
                forall(
                    &["a"],
                    vec![],
                    Type::pure_fun(
                        string_ty(),
                        Type::pure_fun(Type::Var("a".into()), bool_ty()),
                    ),
                ),
            ),
            export_val(
                "Demo",
                "constrained_fn",
                forall(
                    &["a"],
                    vec![Type::app(
                        Type::con("Prelude", "Show"),
                        Type::Var("a".into()),
                    )],
                    Type::pure_fun(
                        Type::Var("a".into()),
                        Type::pure_fun(string_ty(), bool_ty()),
                    ),
                ),
            ),
        ],
        vec![],
    );

    let index = SearchIndex::from_interfaces([&mod_iface]);
    let outcome = index
        .search("a -> String -> Bool", FileId::new(0), SearchLimit::Default)
        .expect("valid query");
    let ranked: Vec<(&str, MatchKind)> = outcome
        .hits
        .iter()
        .map(|h| {
            let SearchHitKind::Type(d) = h.match_kind else {
                panic!("expected type match");
            };
            (h.name.as_str(), d.kind)
        })
        .collect();

    assert_eq!(
        ranked,
        vec![
            ("exact_fn", MatchKind::Exact),
            ("inst_fn", MatchKind::Instantiation),
            ("perm_fn", MatchKind::Permutation),
            ("constrained_fn", MatchKind::ExtraConstraints),
        ]
    );
}

#[test]
fn fuzzy_name_fallback_and_limit_all() {
    let index = SearchIndex::from_interfaces(builtins());
    let f = FileId::new(0);

    let by_name = index
        .search("List.map", f, SearchLimit::Default)
        .expect("name query");
    assert!(by_name.is_name_search);
    assert_eq!(by_name.hits[0].display_name, "List.map");

    let typo = index
        .search("shwo", f, SearchLimit::Default)
        .expect("typo query");
    assert!(typo.is_name_search);
    assert!(
        typo.hits.iter().any(|h| h.display_name == "show"),
        "expected `show` in typo matches: {:?}",
        typo.hits
            .iter()
            .map(|h| &h.display_name)
            .collect::<Vec<_>>()
    );

    let limited = index
        .search("map", f, SearchLimit::Default)
        .expect("limited map");
    let unlimited = index.search("map", f, SearchLimit::All).expect("all map");
    assert_eq!(limited.hits.len(), DEFAULT_SEARCH_LIMIT);
    assert!(unlimited.hits.len() > DEFAULT_SEARCH_LIMIT);
    assert_eq!(limited.total_matches, unlimited.total_matches);
}

#[test]
fn cache_invalidates_when_interface_changes() {
    let mut cache = SearchCache::default();
    let v1 = iface_with(
        "MyMod",
        vec![export_val(
            "MyMod",
            "f",
            Type::pure_fun(int_ty(), string_ty()),
        )],
        vec![],
    );
    let idx1 = cache.get_or_build([InterfaceSource::new(&v1, ModuleOrigin::Project)]);
    assert_eq!(
        idx1.search("Int -> String", FileId::new(0), SearchLimit::Default)
            .expect("v1")
            .hits
            .len(),
        1
    );

    let v2 = iface_with(
        "MyMod",
        vec![export_val(
            "MyMod",
            "f",
            Type::pure_fun(bool_ty(), string_ty()),
        )],
        vec![],
    );
    let idx2 = cache.get_or_build([InterfaceSource::new(&v2, ModuleOrigin::Project)]);
    assert!(
        idx2.search("Int -> String", FileId::new(0), SearchLimit::Default)
            .expect("v2 old")
            .hits
            .is_empty()
    );
    assert_eq!(
        idx2.search("Bool -> String", FileId::new(0), SearchLimit::Default)
            .expect("v2 new")
            .hits
            .len(),
        1
    );
}

#[test]
fn warm_std_index_builds_under_200ms() {
    let std_ifaces = builtins();
    assert!(!std_ifaces.is_empty());

    let start = thread_time();
    let index = SearchIndex::from_interfaces(std_ifaces);
    let elapsed = thread_time().saturating_sub(start);
    let elapsed_ms = elapsed.as_secs_f64() * 1000.0;
    eprintln!(
        "warm std search index build: {:.2} ms ({} entries from {} interfaces)",
        elapsed_ms,
        index.len(),
        std_ifaces.len()
    );
    assert!(
        elapsed.as_millis() < 200,
        "warm std index build took {elapsed_ms:.2} ms (limit: 200 ms)"
    );
}

/// The CPU time of this thread: the other tests running beside it, which
/// stretch the wall clock, do not count. Elsewhere the wall clock stands in.
#[cfg(unix)]
fn thread_time() -> Duration {
    let now = clock_gettime(ClockId::ThreadCPUTime);
    Duration::new(
        u64::try_from(now.tv_sec).expect("a time since the start"),
        u32::try_from(now.tv_nsec).expect("nanoseconds"),
    )
}

#[cfg(not(unix))]
fn thread_time() -> Duration {
    use std::sync::OnceLock;
    static START: OnceLock<Instant> = OnceLock::new();
    START.get_or_init(Instant::now).elapsed()
}
