//! What the record of a search says about two runs of the optimizer.

use std::iter;

use flick_backend_support::EffectBridge;
use flick_backend_support::opt::eval::{EvalConfig, ReviewedPrimitives};
use flick_backend_support::opt::{CostScope, InlineBudget, InlineCost, InlineWorkBudget};
use flick_ir::{Expr, ExprKind, ItemKind, Lit, Module};

use super::replay::{Replay, ReplayPolicy, ReplayProgram, ReplayVerdict};
use crate::build::builtin_modules;
use crate::codegen::Known;
use crate::ir::lang_items;
use crate::ir::tests::check_text;

const APP: &str = "\
module Sample exposing (adult, empty, nested, total, weigh)

import Int
import List

age : String -> Result String Int
let age text =
  match Int.parse text with
  | Some n when n >= 0 -> Ok n
  | Some _ -> Err \"an age is not negative\"
  | None -> Err \"not a number: \\{text}\"

adult : String
let adult = show (age \"36\")

empty : String
let empty = show (List.head ([] : List Int))

nested : String
let nested = show (Some (Some 1))

mix : Int -> Int -> Int
let mix a b = (a + b) * (a - b) + (a * b) - (b * b) + (a * a * b) - (a + b + 7) * (a + 3)

weigh : Int -> Int
let weigh n = mix n 3 + mix 5 n + mix (n + 1) (n + 2)

total : List Int -> Int
let total ns = ns |> List.map (mix _ 2) |> List.filter (> 3) |> List.sum
";

fn program() -> Vec<Module> {
    let (app, _) = check_text("Sample", APP).expect("the program checks");
    (iter::once(app).chain(builtin_modules().iter().cloned())).collect()
}

fn primitives(program: &[Module]) -> ReviewedPrimitives {
    let builtin = |owner: &str| owner != "Sample";
    let table = lang_items();
    let lang = Known::of_program(&table, &["Sample"]);
    ReviewedPrimitives::for_js(
        program,
        &builtin,
        &lang,
        true,
        EffectBridge::Absent,
        &|_, _| None,
    )
}

/// Every call that is tried is worth it, so the limits decide.
#[derive(Clone, Copy, Default)]
struct Eager {
    growth: InlineBudget,
    work: InlineWorkBudget,
}

impl InlineCost for Eager {
    fn is_enabled(&self) -> bool {
        true
    }

    fn budget(&self) -> InlineBudget {
        self.growth
    }

    fn work_budget(&self) -> InlineWorkBudget {
        self.work
    }

    fn boundary_savings(&self, _: &Expr, _: &Expr, _: &CostScope<'_>) -> u32 {
        1
    }
}

fn policy<'a>(
    primitives: &'a ReviewedPrimitives,
    eval: EvalConfig,
    cost: &'a Eager,
) -> ReplayPolicy<'a> {
    ReplayPolicy {
        name: "eager-v1",
        eval,
        primitives,
        cost,
    }
}

#[test]
fn neither_the_order_of_modules_nor_an_earlier_module_changes_a_record() {
    let names = ["Sample", "Instances", "List.Core", "Option"];
    let cost = Eager::default();
    let modules = program();
    let known = primitives(&modules);
    let warm = ReplayProgram::new(&modules);
    let eval = EvalConfig::default();
    for name in names {
        let _ = warm.optimize(name, &policy(&known, eval, &cost));
    }
    let reversed: Vec<Module> = modules.iter().rev().cloned().collect();
    for name in names {
        let (output, record) = warm.optimize(name, &policy(&known, eval, &cost));
        let fresh = primitives(&reversed);
        let (again, cold) =
            ReplayProgram::new(&reversed).optimize(name, &policy(&fresh, eval, &cost));
        assert_eq!(cold, record, "{name}");
        assert_eq!(cold.against(&record), ReplayVerdict::Equal);
        assert!(
            again == output,
            "{name}: another module with the same digest"
        );
    }
}

/// Changes the first text in `expr`, and says whether there was one.
fn reword(expr: &mut Expr) -> bool {
    if let ExprKind::Lit(Lit::String(text)) = &mut expr.kind {
        text.push('!');
        return true;
    }
    let mut done = false;
    expr.each_child_mut(&mut |child| done = done || reword(child));
    done
}

#[test]
fn a_changed_dictionary_is_another_request() {
    let (cost, modules) = (Eager::default(), program());
    let mut edited = modules.clone();
    let instance = (edited.iter_mut().skip(1))
        .flat_map(|module| &mut module.items)
        .find_map(|item| match &mut item.kind {
            ItemKind::Instance { info, methods }
                if info.name.contains("Show") && info.name.contains("Option") =>
            {
                methods
                    .iter_mut()
                    .find(|(_, method)| reword(&mut method.clone()))
            }
            _ => None,
        });
    assert!(reword(&mut instance.expect("the text of an `Option`").1));
    assert!(edited[0] == modules[0], "the optimized module is the same");
    let run = |modules: &[Module]| {
        let known = primitives(modules);
        let policy = policy(&known, EvalConfig::default(), &cost);
        ReplayProgram::new(modules).optimize("Sample", &policy).1
    };
    let (before, after) = (run(&modules), run(&edited));
    assert_ne!(before.request, after.request);
    assert_eq!(after.against(&before), ReplayVerdict::OtherRequest);
}

#[test]
fn a_limit_that_is_reached_stops_every_run_at_the_same_place() {
    let modules = program();
    let (known, program) = (primitives(&modules), ReplayProgram::new(&modules));
    let run =
        |eval: EvalConfig, cost: Eager| program.optimize("Sample", &policy(&known, eval, &cost)).1;
    let (eval, cost) = (EvalConfig::default(), Eager::default());
    let reference = run(eval, cost);
    let last = (reference.decisions["inline"].iter())
        .rfind(|decision| decision["policy"] == "cost_trial")
        .and_then(|decision| u32::try_from(decision["after_nodes"].as_u64()?).ok())
        .expect("a trial");
    for (unit, &used) in &reference.work {
        let used = u32::try_from(used).expect("a small program");
        // the result of a trial is charged when it is there, so the last one
        // may go past the limit
        let used = used
            - if unit == "inline: nodes of trials" {
                last
            } else {
                0
            };
        assert!(used > 1, "{unit} is charged");
        let at_most = |limit: u32| {
            let (mut eval, mut cost) = (eval, cost);
            *match unit.as_str() {
                "evaluation: steps of a module" => &mut eval.max_module_steps,
                "inline: trials" => &mut cost.work.max_trials,
                "inline: nodes of trials" => &mut cost.work.max_trial_work,
                "inline: nodes of growth" => &mut cost.growth.max_module_growth,
                _ => panic!("a limit for {unit}"),
            } = limit;
            run(eval, cost)
        };
        let enough = at_most(used);
        assert_eq!(enough.output, reference.output, "{unit}");
        let ReplayVerdict::Policy(changes) = enough.against(&reference) else {
            panic!("another limit is another policy, also where the result is the same")
        };
        assert!(
            changes.iter().all(|change| change.starts_with("limit")),
            "{changes:?}"
        );

        let less = at_most(used - 1);
        let ReplayVerdict::Policy(changes) = less.against(&enough) else {
            panic!("{unit}: one unit less is another search")
        };
        assert!(
            changes.iter().any(|change| change.starts_with("decision")),
            "{changes:?}"
        );
        assert!(less.stopped != enough.stopped, "{unit}: {:?}", less.stopped);
        assert_eq!(at_most(used - 1).against(&less), ReplayVerdict::Equal);
    }
}

#[test]
fn a_record_is_read_back_and_a_silent_pass_shows_in_the_module_alone() {
    let (cost, modules) = (Eager::default(), program());
    let known = primitives(&modules);
    let policy = policy(&known, EvalConfig::default(), &cost);
    let (_, record) = ReplayProgram::new(&modules).optimize("Sample", &policy);
    let text = serde_json::to_string(&record).expect("JSON");
    let read: Replay = serde_json::from_str(&text).expect("a record");
    assert_eq!(read.against(&record), ReplayVerdict::Equal);
    let other = Replay {
        output: String::new(),
        ..read
    };
    assert_eq!(other.against(&record), ReplayVerdict::Unrecorded);
}
