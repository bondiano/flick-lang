//! Deterministic cost, budget-boundary, non-poisoning, and closed-form
//! memoization tests for type-level reduction (#1377).

use std::sync::atomic::AtomicBool;

use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::iface::Interface;
use crate::resolve::{self, Module};
use crate::source::{FileId, SourceMap};
use crate::syntax;
use crate::types::kind_query::{
    TypeQueryOptions, TypeQueryReport, TypeQueryStatus, evaluate_type_query,
};
use crate::types::ty::{Fun, Index, Type};
use crate::types::type_let::eval::{BudgetKind, EvalBudget, EvalStats, Fuel, Stop};
use crate::types::{
    ForeignBackendSpec, Kind, Limits, Options, StaticContext, Thresholds, Watched, builtin_env,
    builtins, check, checker_in,
};

const FIXTURE: &str = r#"module App.CostFixtures exposing (..)

import Row exposing (Truth(..))

type RepeatSym : Nat -> Symbol -> List Symbol
type let rec RepeatSym n s =
  match n with
  | 0 -> []
  | Succ m -> Cons s (RepeatSym m s)

type JoinMany : Nat -> Symbol -> Symbol
type let rec JoinMany n s =
  match n with
  | 0 -> ""
  | Succ m -> Symbol.Append s (JoinMany m s)

type Add1 : Nat -> Nat
type let Add1 n = n + 1

type SubNat : Nat -> Nat -> Nat
type let SubNat a b = a - b

type DeepEq : Nat -> Truth
type let DeepEq n = RepeatSym n "ab" == RepeatSym n "ab"

type ReusePair : Nat -> (Symbol, Symbol)
type let ReusePair n = (JoinMany n "xy", JoinMany n "xy")
"#;

pub(super) fn check_module(src: &str) -> (Interface, FileId, resolve::ModuleSyntax) {
    let (iface, file, syntax, errors) = check_reporting(src);
    assert!(errors.is_empty(), "{errors:?}");
    (iface, file, syntax)
}

/// The errors of a module that does not check.
pub(super) fn check_module_reporting(src: &str) -> Vec<Diagnostic> {
    check_reporting(src).3
}

fn check_reporting(src: &str) -> (Interface, FileId, resolve::ModuleSyntax, Vec<Diagnostic>) {
    let mut sources = SourceMap::default();
    let file = sources.add("cost.fl", src);
    let parsed = syntax::parse(src, file);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let syntax = resolve::module_syntax(&parsed.tree, src, file);
    let module = Module {
        name: "App.CostFixtures",
        file,
        text: src,
        tree: &parsed.tree,
        syntax: &syntax,
        generated: resolve::NO_GENERATED,
    };
    let lookup = |name: &str| builtins().iter().find(|i| i.module == name).cloned();
    let (mut iface, mut diags) = resolve::resolve(&module, &lookup);
    diags.extend(check(
        &module,
        &lookup,
        builtins(),
        Options {
            local: &|_| true,
            limits: Limits::default(),
            no_let_assert: false,
            thresholds: Thresholds::default(),
            watched: Watched::none(),
            stages_by_class: false,
            foreign_backend: ForeignBackendSpec::default_js(),
            validate_foreign_metadata: true,
            native_overrides: None,
            plugin_attributes: &[],
        },
        &mut iface,
    ));
    let errors = diags
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    (iface, file, syntax, errors)
}

fn run_query(
    expr: &str,
    budget: EvalBudget,
    cancelled: Option<&AtomicBool>,
    local_vars: &[(String, Kind)],
) -> TypeQueryReport {
    let (iface, file, syntax) = check_module(FIXTURE);
    let lookup = |name: &str| builtins().iter().find(|i| i.module == name).cloned();
    evaluate_type_query(
        expr,
        file,
        "App.CostFixtures",
        &syntax,
        &lookup,
        builtins(),
        &TypeQueryOptions {
            own_declarations: Some(&iface),
            local_vars,
            budget,
            cancelled,
            calls: 0,
        },
    )
    .expect("well-kinded query")
}

fn assert_exhausted(expr: &str, budget: EvalBudget, expected: BudgetKind) -> TypeQueryReport {
    let report = run_query(expr, budget, None, &[]);
    assert!(
        matches!(
            report.status,
            TypeQueryStatus::Exhausted { kind, .. } if kind == expected
        ),
        "expected Exhausted({expected:?}), got {report:?}"
    );
    report
}

#[test]
fn repeat_exact_step_depth_and_node_boundaries() {
    let full = run_query("RepeatSym 4 \"x\"", EvalBudget::COMPILE, None, &[]);
    assert_eq!(
        full.status,
        TypeQueryStatus::Computed {
            value: r#"["x", "x", "x", "x"]"#.to_owned(),
            truncated: false,
        }
    );
    let s = full.stats;
    // Exact deterministic counter totals — pinned to match `wasm-parity.mjs`.
    assert_eq!(
        s,
        EvalStats {
            steps: 14,
            max_depth_seen: 7,
            nodes_materialized: 34,
            symbol_bytes_allocated: 0,
            memo_hits: 0,
            memo_misses: 4,
            ..EvalStats::default()
        }
    );
    // Re-running on a fresh query gives bit-identical deterministic counters.
    assert_eq!(
        run_query("RepeatSym 4 \"x\"", EvalBudget::COMPILE, None, &[]).stats,
        s
    );

    // Steps boundary: steps - 1 fails with BudgetKind::Steps; exact steps succeeds.
    assert_exhausted(
        "RepeatSym 4 \"x\"",
        EvalBudget {
            steps: s.steps - 1,
            ..EvalBudget::COMPILE
        },
        BudgetKind::Steps,
    );
    let at_steps = run_query(
        "RepeatSym 4 \"x\"",
        EvalBudget {
            steps: s.steps,
            ..EvalBudget::COMPILE
        },
        None,
        &[],
    );
    assert_eq!(at_steps.status, full.status);
    assert_eq!(at_steps.stats, s);

    // Depth boundary: max_depth_seen - 1 fails with BudgetKind::Depth; exact succeeds.
    assert_exhausted(
        "RepeatSym 4 \"x\"",
        EvalBudget {
            depth: s.max_depth_seen - 1,
            ..EvalBudget::COMPILE
        },
        BudgetKind::Depth,
    );
    assert_eq!(
        run_query(
            "RepeatSym 4 \"x\"",
            EvalBudget {
                depth: s.max_depth_seen,
                ..EvalBudget::COMPILE
            },
            None,
            &[],
        )
        .status,
        full.status
    );

    // Node materialization boundary: max_nodes - 1 fails with BudgetKind::Nodes; exact succeeds.
    assert_exhausted(
        "RepeatSym 4 \"x\"",
        EvalBudget {
            max_nodes: s.nodes_materialized - 1,
            ..EvalBudget::COMPILE
        },
        BudgetKind::Nodes,
    );
    assert_eq!(
        run_query(
            "RepeatSym 4 \"x\"",
            EvalBudget {
                max_nodes: s.nodes_materialized,
                ..EvalBudget::COMPILE
            },
            None,
            &[],
        )
        .status,
        full.status
    );
}

#[test]
fn symbol_bytes_and_int_bits_boundaries_fire_before_allocation() {
    let full = run_query("JoinMany 4 \"abcd\"", EvalBudget::COMPILE, None, &[]);
    assert_eq!(
        full.status,
        TypeQueryStatus::Computed {
            value: "\"abcdabcdabcdabcd\"".to_owned(),
            truncated: false,
        }
    );
    // 4 + 8 + 12 + 16 = 40 UTF-8 bytes materialized across the 4 concatenations.
    // Exact deterministic totals — pinned to match `wasm-parity.mjs`.
    assert_eq!(
        full.stats,
        EvalStats {
            steps: 14,
            max_depth_seen: 11,
            nodes_materialized: 34,
            symbol_bytes_allocated: 40,
            memo_hits: 0,
            memo_misses: 4,
            ..EvalStats::default()
        }
    );

    let under_bytes = run_query(
        "JoinMany 4 \"abcd\"",
        EvalBudget {
            max_symbol_bytes: 39,
            ..EvalBudget::COMPILE
        },
        None,
        &[],
    );
    assert!(
        matches!(
            under_bytes.status,
            TypeQueryStatus::Exhausted {
                kind: BudgetKind::SymbolBytes,
                ..
            }
        ),
        "{under_bytes:?}"
    );
    // Stopped before the 16-byte allocation: only 4 + 8 + 12 = 24 bytes were allocated.
    assert_eq!(under_bytes.stats.symbol_bytes_allocated, 24);

    let at_bytes = run_query(
        "JoinMany 4 \"abcd\"",
        EvalBudget {
            max_symbol_bytes: 40,
            ..EvalBudget::COMPILE
        },
        None,
        &[],
    );
    assert_eq!(at_bytes.status, full.status);

    // Integer bit-width boundary: signed 8-bit allows up to 127, rejects 128.
    let ok_i8 = run_query(
        "Add1 126",
        EvalBudget {
            max_int_bits: 8,
            ..EvalBudget::COMPILE
        },
        None,
        &[],
    );
    assert_eq!(
        ok_i8.status,
        TypeQueryStatus::Computed {
            value: "127".to_owned(),
            truncated: false,
        }
    );
    let over_i8 = run_query(
        "Add1 127",
        EvalBudget {
            max_int_bits: 8,
            ..EvalBudget::COMPILE
        },
        None,
        &[],
    );
    assert!(
        matches!(
            over_i8.status,
            TypeQueryStatus::Exhausted {
                kind: BudgetKind::IntBits,
                ..
            }
        ),
        "{over_i8:?}"
    );
}

#[test]
fn distinguishes_mismatch_blocked_domain_budget_and_cancellation() {
    // 1. Blocked on rigid variable `n`.
    let blocked = run_query(
        "RepeatSym n \"x\"",
        EvalBudget::INTERACTIVE,
        None,
        &[("n".to_owned(), Kind::Nat)],
    );
    assert!(
        matches!(blocked.status, TypeQueryStatus::Blocked { ref scrutinee, .. } if scrutinee == "n"),
        "{blocked:?}"
    );

    // 2. Invalid domain (`Nat` subtraction below 0).
    let domain = run_query("SubNat 0 1", EvalBudget::INTERACTIVE, None, &[]);
    assert!(
        matches!(domain.status, TypeQueryStatus::Domain { ref reason } if reason.contains("below 0")),
        "{domain:?}"
    );

    // 3. Budget exhaustion.
    let exhausted = run_query(
        "RepeatSym 20 \"x\"",
        EvalBudget::with_steps_depth(3, 50),
        None,
        &[],
    );
    assert!(
        matches!(
            exhausted.status,
            TypeQueryStatus::Exhausted {
                kind: BudgetKind::Steps,
                ..
            }
        ),
        "{exhausted:?}"
    );

    // 4. Cancellation.
    let flag = AtomicBool::new(true);
    let cancelled = run_query(
        "RepeatSym 20 \"x\"",
        EvalBudget::INTERACTIVE,
        Some(&flag),
        &[],
    );
    assert_eq!(cancelled.status, TypeQueryStatus::Cancelled);

    // 5. Type mismatch vs stopped computation (stopped never certifies equality).
    let bad_eq = format!(
        "{FIXTURE}\n\
         type Box (s : Symbol) = Box\n\
         mismatch : Box (JoinMany 2 \"a\") -> Box \"bbb\"\n\
         let mismatch x = x\n"
    );
    let mut sources = SourceMap::default();
    let file = sources.add("mismatch.fl", &bad_eq);
    let parsed = syntax::parse(&bad_eq, file);
    let syntax = resolve::module_syntax(&parsed.tree, &bad_eq, file);
    let module = Module {
        name: "App.CostFixtures",
        file,
        text: &bad_eq,
        tree: &parsed.tree,
        syntax: &syntax,
        generated: resolve::NO_GENERATED,
    };
    let lookup = |name: &str| builtins().iter().find(|i| i.module == name).cloned();
    let (mut iface, mut diags) = resolve::resolve(&module, &lookup);
    diags.extend(check(
        &module,
        &lookup,
        builtins(),
        Options {
            local: &|_| true,
            limits: Limits::default(),
            no_let_assert: false,
            thresholds: Thresholds::default(),
            watched: Watched::none(),
            stages_by_class: false,
            foreign_backend: ForeignBackendSpec::default_js(),
            validate_foreign_metadata: true,
            native_overrides: None,
            plugin_attributes: &[],
        },
        &mut iface,
    ));
    assert!(diags.iter().any(|d| d.code == codes::T003), "{diags:?}");
}

#[test]
fn deep_equality_charges_steps_and_reuse_hits_memo() {
    // Deep equality on larger lists charges strictly more steps than small lists.
    let eq_small = run_query("DeepEq 2", EvalBudget::COMPILE, None, &[]);
    let eq_large = run_query("DeepEq 12", EvalBudget::COMPILE, None, &[]);
    assert_eq!(
        eq_small.status,
        TypeQueryStatus::Computed {
            value: "Yes".to_owned(),
            truncated: false,
        }
    );
    assert_eq!(eq_large.status, eq_small.status);
    assert_eq!(
        eq_small.stats,
        EvalStats {
            steps: 17,
            max_depth_seen: 6,
            nodes_materialized: 38,
            symbol_bytes_allocated: 2,
            memo_hits: 1,
            memo_misses: 2,
            memo_nodes: 2,
            memo_symbol_bytes: 2,
        }
    );
    assert_eq!(
        eq_large.stats,
        EvalStats {
            steps: 57,
            max_depth_seen: 16,
            nodes_materialized: 128,
            symbol_bytes_allocated: 22,
            memo_hits: 1,
            memo_misses: 12,
            memo_nodes: 12,
            memo_symbol_bytes: 22,
        }
    );

    // Closed-form memoization hits on duplicate subcalls within one reduction.
    let reused = run_query("ReusePair 4", EvalBudget::COMPILE, None, &[]);
    assert_eq!(
        reused.status,
        TypeQueryStatus::Computed {
            value: "(\"xyxyxyxy\", \"xyxyxyxy\")".to_owned(),
            truncated: false,
        }
    );
    assert_eq!(
        reused.stats,
        EvalStats {
            steps: 22,
            max_depth_seen: 12,
            nodes_materialized: 57,
            symbol_bytes_allocated: 34,
            memo_hits: 1,
            memo_misses: 4,
            memo_nodes: 1,
            memo_symbol_bytes: 6,
        }
    );
}

fn join_many_call(first_arg: Type) -> Type {
    Type::Index(Box::new(Index::Apply {
        fun: Fun::Let {
            module: "App.CostFixtures".to_owned(),
            name: "JoinMany".to_owned(),
        },
        args: vec![first_arg, Type::Symbol("ab".to_owned())],
    }))
}

#[test]
fn stopped_queries_do_not_poison_memo_and_open_terms_never_cache() {
    let (iface, _, _) = check_module(FIXTURE);
    let consumer_src = "module App.Consumer exposing (..)\nimport App.CostFixtures exposing (..)\n";
    let mut sources = SourceMap::default();
    let file = sources.add("consumer.fl", consumer_src);
    let parsed = syntax::parse(consumer_src, file);
    let syntax = resolve::module_syntax(&parsed.tree, consumer_src, file);
    let module = Module {
        name: "App.Consumer",
        file,
        text: consumer_src,
        tree: &parsed.tree,
        syntax: &syntax,
        generated: resolve::NO_GENERATED,
    };
    let lookup = |name: &str| {
        if name == "App.CostFixtures" {
            Some(iface.clone())
        } else {
            builtins().iter().find(|i| i.module == name).cloned()
        }
    };
    let checker = checker_in(
        &module,
        &lookup,
        builtin_env(false),
        Options {
            local: &|name| name == "App.Consumer",
            limits: Limits::default(),
            no_let_assert: false,
            thresholds: Thresholds::default(),
            watched: Watched::none(),
            stages_by_class: false,
            foreign_backend: ForeignBackendSpec::default_js(),
            validate_foreign_metadata: true,
            native_overrides: None,
            plugin_attributes: &[],
        },
        StaticContext::default(),
    );
    let call = join_many_call(Type::Index(Box::new(Index::Int(4))));

    // 1. Stopped by tiny step budget.
    let mut tight = Fuel::with_budget(EvalBudget::with_steps_depth(2, 50));
    assert_eq!(
        checker.normalize_index(&call, &mut tight),
        Err(Stop::Budget(BudgetKind::Steps))
    );

    // 2. Stopped by cancellation.
    let cancel = AtomicBool::new(true);
    let mut cancelled = Fuel::interactive(EvalBudget::COMPILE, Some(&cancel));
    assert_eq!(
        checker.normalize_index(&call, &mut cancelled),
        Err(Stop::Cancelled)
    );

    // 3. Subsequent larger-budget query succeeds with exact result.
    let mut generous = Fuel::with_budget(EvalBudget::COMPILE);
    let value = checker
        .normalize_index(&call, &mut generous)
        .expect("stopped queries must not poison later larger-budget query");
    assert_eq!(value, Type::Symbol("abababab".to_owned()));
    assert_eq!(generous.stats.memo_hits, 0);
    assert!(generous.stats.memo_misses >= 1);

    // 4. The same query costs the same again: a result kept from an earlier
    // goal would let the order of the goals decide which of them fit.
    let mut again = Fuel::with_budget(EvalBudget::COMPILE);
    assert_eq!(checker.normalize_index(&call, &mut again), Ok(value));
    assert_eq!(again.stats, generous.stats);

    // 5. A tighter symbol-byte budget rejects a query that fitted before.
    let mut tiny_bytes = Fuel::with_budget(EvalBudget {
        max_symbol_bytes: 4,
        ..EvalBudget::COMPILE
    });
    assert_eq!(
        checker.normalize_index(&call, &mut tiny_bytes),
        Err(Stop::Budget(BudgetKind::SymbolBytes))
    );

    // 6. Open term (with a type variable) never hits or poisons the memo table.
    let open_call = join_many_call(Type::Var("n".to_owned()));
    let mut open_fuel = Fuel::with_budget(EvalBudget::COMPILE);
    assert_eq!(
        checker.normalize_index(&open_call, &mut open_fuel),
        Ok(open_call)
    );
    assert_eq!(
        open_fuel.stats,
        EvalStats {
            steps: 1,
            max_depth_seen: 3,
            nodes_materialized: 0,
            symbol_bytes_allocated: 0,
            memo_hits: 0,
            memo_misses: 0,
            ..EvalStats::default()
        }
    );
}

#[test]
fn stuck_thunk_envs_do_not_blow_up_memory_during_zonk_and_reporting() {
    // Regression test for exponential `Fun::Thunk`/`Fun::Closure` environment
    // blowup when a large lazy list computation (9x9 Sudoku `Board` +
    // `Transpose`) blocks on an unknown variable and survives into `zonk`,
    // `visit`, and traced diagnostic reporting.
    let src = "module App.StuckBoard exposing (..)

type Counted (n : Nat) = Counted

type Board : List (List Nat)
type let Board =
  List.MapIndexed
    (fun r -> fun _ -> List.MapIndexed (fun c -> fun _ -> 9 * r + c) (List.Repeat 9 0))
    (List.Repeat 9 0)

type Boxes : List (List Nat) -> List (List Nat)
type let Boxes rows =
  List.FlatMap
    (fun band -> List.Map List.Concat (List.Chunks 3 (List.Transpose band)))
    (List.Chunks 3 rows)

type Groups : List (List Nat) -> List (List Nat) -> List (List Nat)
type let Groups rows unknown = List.Concat [rows, List.Transpose rows, Boxes unknown]

groups : forall (u : List (List Nat)). Counted (List.Length (Groups Board u)) -> Counted 27
let groups c = c
";
    let mut sources = SourceMap::default();
    let file = sources.add("stuck.fl", src);
    let diags = crate::check(&sources, file);
    assert!(
        diags.iter().any(|d| d.code == codes::T101),
        "expected stuck equality FLICK-T101, got: {diags:?}"
    );
}
