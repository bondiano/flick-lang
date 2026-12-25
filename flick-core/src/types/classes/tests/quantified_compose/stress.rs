//! Generated bounded-depth stress tests and solver/parser budget boundary
//! tests for deep quantified transformer stacks.

use std::fmt::Write as _;

use super::{CLASSES_MOD, COMPOSE_MOD, Limits, check_all_with_limits, errors_only};
use crate::types::codes;

/// Generates a module with a nested abstract transformer stack of depth `d`:
/// `t1 (t2 (... (td m) ...))` using `lift` `d` times and `do`/`pure`.
fn generate_direct_stack_module(depth: usize) -> String {
    let mut constraints: Vec<String> = (1..=depth).map(|i| format!("MonadTrans t{i}")).collect();
    constraints.push("Monad m".to_owned());

    let mut stack_ty = "m".to_owned();
    for i in (1..=depth).rev() {
        stack_ty = if i == depth {
            format!("t{i} {stack_ty}")
        } else {
            format!("t{i} ({stack_ty})")
        };
    }
    let ret_ty = format!("{stack_ty} Int");

    let mut lifted = "base".to_owned();
    for _ in 0..depth {
        lifted = format!("lift ({lifted})");
    }

    format!(
        r"module Trans.DirectDepth{depth} exposing (run_depth)

import Trans.Classes exposing (MonadTrans(..))

run_depth : ({}) => Int -> m Int -> {ret_ty}
let run_depth fee base = do {{
  x <- {lifted}
  pure (x + fee)
}}
",
        constraints.join(", ")
    )
}

/// Generates a module with a linear right- or left-associated `ComposeT` chain
/// of `depth` abstract transformers (`depth >= 2`).
fn generate_compose_chain_module(depth: usize, right_assoc: bool) -> String {
    assert!(depth >= 2);
    let mut constraints: Vec<String> = (1..=depth).map(|i| format!("MonadTrans t{i}")).collect();
    constraints.push("Monad m".to_owned());

    let tr_ty = if right_assoc {
        let mut acc = format!("t{depth}");
        for i in (1..depth).rev() {
            acc = format!("ComposeT t{i} ({acc})");
        }
        acc
    } else {
        let mut acc = "t1".to_owned();
        for i in 2..=depth {
            acc = format!("ComposeT ({acc}) t{i}");
        }
        acc
    };

    let side = if right_assoc { "Right" } else { "Left" };
    format!(
        r"module Trans.Compose{side}Depth{depth} exposing (via_trans, run_composed)

import Trans.Classes exposing (MonadTrans(..))
import Trans.ComposeT exposing (ComposeT(..))

via_trans : (MonadTrans tr, Monad m) => Int -> m Int -> tr m Int
let via_trans fee base = do {{
  x <- lift base
  pure (x + fee)
}}

run_composed : ({}) => Int -> m Int -> ({tr_ty}) m Int
let run_composed fee base = via_trans fee base
",
        constraints.join(", ")
    )
}

/// Generates a balanced binary tree of `ComposeT` over `depth` transformers
/// (`depth >= 2`), achieving `O(log d)` nesting depth with `d - 1` `ComposeT`
/// constructors.
fn generate_compose_balanced_module(depth: usize) -> String {
    fn build_tree(lo: usize, hi: usize) -> String {
        if lo == hi {
            format!("t{lo}")
        } else {
            let mid = usize::midpoint(lo, hi);
            format!(
                "ComposeT ({}) ({})",
                build_tree(lo, mid),
                build_tree(mid + 1, hi)
            )
        }
    }
    assert!(depth >= 2);
    let mut constraints: Vec<String> = (1..=depth).map(|i| format!("MonadTrans t{i}")).collect();
    constraints.push("Monad m".to_owned());
    let tr_ty = build_tree(1, depth);

    format!(
        r"module Trans.ComposeBalancedDepth{depth} exposing (via_trans, run_composed)

import Trans.Classes exposing (MonadTrans(..))
import Trans.ComposeT exposing (ComposeT(..))

via_trans : (MonadTrans tr, Monad m) => Int -> m Int -> tr m Int
let via_trans fee base = do {{
  x <- lift base
  pure (x + fee)
}}

run_composed : ({}) => Int -> m Int -> ({tr_ty}) m Int
let run_composed fee base = via_trans fee base
",
        constraints.join(", ")
    )
}

/// Chains `depth` linear `ComposeT` applications via step-by-step transparent
/// aliases (`S1..S{depth}`), keeping syntactic nesting O(1) to probe the
/// solver's `solver-depth` limit directly.
fn generate_aliased_linear_compose_module(depth: usize) -> String {
    assert!(depth >= 2);
    let mut aliases = String::from("type alias S1 (t : (Type -> Type) -> Type -> Type) = t\n");
    for i in 2..=depth {
        let prev = i - 1;
        let _ = writeln!(
            aliases,
            "type alias S{i} (t : (Type -> Type) -> Type -> Type) = ComposeT t (S{prev} t)"
        );
    }
    format!(
        r"module Trans.AliasedLinear{depth} exposing (via_trans, run_chain)

import Trans.Classes exposing (MonadTrans(..))
import Trans.ComposeT exposing (ComposeT(..))

{aliases}
via_trans : (MonadTrans tr, Monad m) => Int -> m Int -> tr m Int
let via_trans fee base = do {{
  x <- lift base
  pure (x + fee)
}}

run_chain : (MonadTrans t, Monad m) => Int -> m Int -> S{depth} t m Int
let run_chain fee base = via_trans fee base
"
    )
}

/// Builds a balanced binary `ComposeT` tree of `2^levels` leaves using `levels`
/// doubling aliases (`B0..B{levels}`), keeping solver depth `levels + 1` while
/// growing solver steps as `2 * 2^levels + 6`.
fn generate_aliased_balanced_compose_module(levels: usize) -> String {
    let mut aliases = String::from("type alias B0 (t : (Type -> Type) -> Type -> Type) = t\n");
    for i in 1..=levels {
        let prev = i - 1;
        let _ = writeln!(
            aliases,
            "type alias B{i} (t : (Type -> Type) -> Type -> Type) = ComposeT (B{prev} t) (B{prev} t)"
        );
    }
    format!(
        r"module Trans.AliasedBalanced{levels} exposing (via_trans, run_tree)

import Trans.Classes exposing (MonadTrans(..))
import Trans.ComposeT exposing (ComposeT(..))

{aliases}
via_trans : (MonadTrans tr, Monad m) => Int -> m Int -> tr m Int
let via_trans fee base = do {{
  x <- lift base
  pure (x + fee)
}}

run_tree : (MonadTrans t, Monad m) => Int -> m Int -> B{levels} t m Int
let run_tree fee base = via_trans fee base
"
    )
}

#[test]
fn bounded_depth_stress_direct_and_compose_t_stacks_report_metrics() {
    // 1. Direct nested abstract stacks (depths 1, 2, 4, 8, 16, 32):
    //    exact scaling `steps = d*(d+1)/2 + 3*d + 2`, `max_depth = d + 1`.
    // 1. Direct nested abstract stacks (depths 1, 2, 4, 8, 16, 32):
    //    with the bounded canonical solver cache, solving scales linearly
    //    (`steps = 3*d + 3`, `quant_applications = d + 1`, `max_depth = d + 1`),
    //    while unfolded `lift` dictionary trees stay `O(d^2)` (`dict_count = 2*d + 2`).
    for depth in [1usize, 2, 4, 8, 16, 32] {
        let src = generate_direct_stack_module(depth);
        let mod_name = format!("Trans.DirectDepth{depth}");
        let res = check_all_with_limits(
            &[("Trans.Classes", CLASSES_MOD), (&mod_name, &src)],
            Limits::default(),
        );
        let errs = errors_only(res.diagnostics);
        assert!(
            errs.is_empty(),
            "direct stack depth={depth} must check cleanly: {errs:?}"
        );
        #[cfg(not(target_arch = "wasm32"))]
        {
            let expected_steps = (3 * depth + 3) as u64;
            assert_eq!(
                res.report.steps, expected_steps,
                "direct stack depth={depth} solver step scaling"
            );
            assert_eq!(
                res.report.max_depth,
                (depth + 1) as u64,
                "direct stack depth={depth} solver max depth"
            );
            assert_eq!(
                res.report.quant_applications,
                (depth + 1) as u64,
                "direct stack depth={depth} quantified applications"
            );
            assert!(res.report.entail_calls >= res.report.steps);
        }
        assert_eq!(res.report.dicts.dict_count, 2 * depth + 2);
        assert_eq!(res.report.dicts.max_depth, depth + 3);
    }

    // 2. Composed `ComposeT` stacks with distinct leaves `t1..td` (depths 2, 4, 8, 16, 32):
    //    linear right/left and balanced trees all solve in `O(d)` steps (`2*d + 6`)
    //    and `O(d)` dict nodes (`2*d + 11`), while balanced trees reduce max_depth to `log2(d) + 1`.
    for depth in [2usize, 4, 8, 16, 32] {
        for right_assoc in [true, false] {
            let src = generate_compose_chain_module(depth, right_assoc);
            let side = if right_assoc { "Right" } else { "Left" };
            let mod_name = format!("Trans.Compose{side}Depth{depth}");
            let res = check_all_with_limits(
                &[
                    ("Trans.Classes", CLASSES_MOD),
                    ("Trans.ComposeT", COMPOSE_MOD),
                    (&mod_name, &src),
                ],
                Limits::default(),
            );
            let errs = errors_only(res.diagnostics);
            assert!(
                errs.is_empty(),
                "ComposeT {side} depth={depth} must check cleanly: {errs:?}"
            );
            #[cfg(not(target_arch = "wasm32"))]
            {
                assert_eq!(res.report.steps, (2 * depth + 6) as u64);
                assert_eq!(res.report.max_depth, depth as u64);
                assert_eq!(res.report.quant_applications, 2);
                assert_eq!(res.report.instance_resolutions, (depth - 1) as u64);
            }
            assert_eq!(res.report.dicts.total_nodes, 2 * depth + 11);
        }

        let bal_src = generate_compose_balanced_module(depth);
        let bal_name = format!("Trans.ComposeBalancedDepth{depth}");
        let res = check_all_with_limits(
            &[
                ("Trans.Classes", CLASSES_MOD),
                ("Trans.ComposeT", COMPOSE_MOD),
                (&bal_name, &bal_src),
            ],
            Limits::default(),
        );
        let errs = errors_only(res.diagnostics);
        assert!(
            errs.is_empty(),
            "ComposeT Balanced depth={depth} must check cleanly: {errs:?}"
        );
        let log2_d = depth.trailing_zeros() as usize;
        #[cfg(not(target_arch = "wasm32"))]
        {
            assert_eq!(res.report.steps, (2 * depth + 6) as u64);
            assert_eq!(res.report.max_depth, (log2_d + 1) as u64);
            assert_eq!(res.report.instance_resolutions, (depth - 1) as u64);
        }
        assert_eq!(res.report.dicts.total_nodes, 2 * depth + 11);
        assert_eq!(res.report.dicts.max_depth, (log2_d + 1).max(4));
    }
}

#[test]
fn solver_tight_budgets_and_parser_nesting_emit_clean_diagnostics() {
    // 1. Tight depth budget on a depth-16 direct stack triggers FLICK-C009 (nested constraints).
    let direct16 = generate_direct_stack_module(16);
    let res = check_all_with_limits(
        &[
            ("Trans.Classes", CLASSES_MOD),
            ("Trans.DirectDepth16", &direct16),
        ],
        Limits {
            steps: 100_000,
            depth: 8,
        },
    );
    let errs = errors_only(res.diagnostics);
    assert!(
        errs.iter()
            .any(|d| d.code == codes::C009 && d.message.contains("8 nested constraints")),
        "depth-16 direct stack under depth=8 must report C009 nested-constraints budget: {errs:?}"
    );

    // 2. Tight step budget on a depth-16 direct stack triggers FLICK-C009 (steps).
    let res = check_all_with_limits(
        &[
            ("Trans.Classes", CLASSES_MOD),
            ("Trans.DirectDepth16", &direct16),
        ],
        Limits {
            steps: 40,
            depth: 256,
        },
    );
    let errs = errors_only(res.diagnostics);
    assert!(
        errs.iter()
            .any(|d| d.code == codes::C009 && d.message.contains("40 steps")),
        "depth-16 direct stack under steps=40 must report C009 step budget: {errs:?}"
    );

    // 3. Raw syntactic nesting past parser MAX_DEPTH=200 reports clean FLICK-S007 without stack overflow.
    let compose260 = generate_compose_chain_module(260, true);
    let res260 = check_all_with_limits(
        &[
            ("Trans.Classes", CLASSES_MOD),
            ("Trans.ComposeT", COMPOSE_MOD),
            ("Trans.ComposeRightDepth260", &compose260),
        ],
        Limits::default(),
    );
    let errs260 = errors_only(res260.diagnostics);
    assert!(
        errs260.iter().any(|d| d.code == codes::S007),
        "raw 260-nested ComposeT syntax must report clean parser FLICK-S007: {errs260:?}"
    );
}

#[test]
fn solver_default_depth_and_balanced_step_budgets_emit_clean_c009() {
    // 1. Exact default `solver-depth = 256` boundary via aliased linear ComposeT chains:
    //    depth 256 passes cleanly; depth 257 triggers clean FLICK-C009 without stack overflow.
    let linear256 = generate_aliased_linear_compose_module(256);
    let res256 = check_all_with_limits(
        &[
            ("Trans.Classes", CLASSES_MOD),
            ("Trans.ComposeT", COMPOSE_MOD),
            ("Trans.AliasedLinear256", &linear256),
        ],
        Limits::default(),
    );
    assert!(
        errors_only(res256.diagnostics).is_empty(),
        "aliased linear ComposeT depth=256 must pass under default solver-depth=256"
    );
    #[cfg(not(target_arch = "wasm32"))]
    assert_eq!(res256.report.max_depth, 256);

    let linear257 = generate_aliased_linear_compose_module(257);
    let res257 = check_all_with_limits(
        &[
            ("Trans.Classes", CLASSES_MOD),
            ("Trans.ComposeT", COMPOSE_MOD),
            ("Trans.AliasedLinear257", &linear257),
        ],
        Limits::default(),
    );
    let errs257 = errors_only(res257.diagnostics);
    assert!(
        errs257
            .iter()
            .any(|d| d.code == codes::C009 && d.message.contains("256 nested constraints")),
        "aliased linear ComposeT depth=257 must report default 256-depth C009 cleanly: {errs257:?}"
    );

    // 2. Balanced ComposeT doubling with repeated leaf `t` demonstrates bounded canonical
    //    cache reuse at shallow depth while still respecting step budgets cleanly:
    //    levels=10 (1,024 leaves, depth=11) succeeds in 36 steps with full 2,059-node evidence;
    //    levels=11 (2,048 leaves, depth=12, 52 steps needed) hits a 40-step budget with C009.
    let bal10 = generate_aliased_balanced_compose_module(10);
    let res_bal10 = check_all_with_limits(
        &[
            ("Trans.Classes", CLASSES_MOD),
            ("Trans.ComposeT", COMPOSE_MOD),
            ("Trans.AliasedBalanced10", &bal10),
        ],
        Limits {
            steps: 40,
            depth: 256,
        },
    );
    assert!(
        errors_only(res_bal10.diagnostics).is_empty(),
        "balanced ComposeT levels=10 (1024 leaves) must pass within 40 steps via canonical cache"
    );
    #[cfg(not(target_arch = "wasm32"))]
    {
        assert_eq!(res_bal10.report.steps, 36);
        assert_eq!(res_bal10.report.max_depth, 11);
    }
    assert_eq!(res_bal10.report.dicts.total_nodes, 2059);
    assert_eq!(res_bal10.report.dicts.instances, 1023);

    let bal11 = generate_aliased_balanced_compose_module(11);
    let res_bal11 = check_all_with_limits(
        &[
            ("Trans.Classes", CLASSES_MOD),
            ("Trans.ComposeT", COMPOSE_MOD),
            ("Trans.AliasedBalanced11", &bal11),
        ],
        Limits {
            steps: 40,
            depth: 256,
        },
    );
    let errs_bal11 = errors_only(res_bal11.diagnostics);
    assert!(
        errs_bal11
            .iter()
            .any(|d| d.code == codes::C009 && d.message.contains("40 steps")),
        "balanced ComposeT levels=11 (2048 leaves) under 40-step budget must report C009 cleanly: {errs_bal11:?}"
    );
}

/// Evidence over an opaque alias that names itself is infinite without an
/// instance of its own. The solver once took each unfolding of the alias for
/// progress and never reached the budget.
#[test]
fn recursive_alias_constraints_end_at_the_budget() {
    let result = check_all_with_limits(
        &[(
            "App.Stream",
            "module App.Stream exposing (empty, text, put)

opaque type alias Stream a = Option (a, Stream a)

empty : Unit -> Stream a
let empty () = None

text : Unit -> String
let text () = show (empty (), 1)

put : Show a => Stream a -> String
let put s = show s
",
        )],
        Limits {
            steps: 100_000,
            depth: 8,
        },
    );
    let codes: Vec<_> = errors_only(result.diagnostics)
        .iter()
        .map(|d| d.code)
        .collect();
    assert_eq!(codes, [codes::C009, codes::C009]);
}
