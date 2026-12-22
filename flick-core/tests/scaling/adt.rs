use std::fmt::Write;
use std::time::Duration;

use super::{
    Cpu, Stage, alone, assert_linear, compiled, deep, emitting_js, fastest, optimizing, time,
};
#[cfg(feature = "native-project")]
use super::{assert_ratio, emitting_go};
#[cfg(feature = "native-project")]
use flick_core::{project::Compilation, source::SourceMap};

#[derive(Clone, Copy)]
enum AdtUse {
    Declaration,
    Match,
    Show,
}

impl AdtUse {
    fn name(self) -> &'static str {
        match self {
            Self::Declaration => "declaration",
            Self::Match => "match",
            Self::Show => "show",
        }
    }
}

/// The same payload-bearing ADT with no dispatch, a source match, or derived `Show`.
fn adt_module(variants: usize, usage: AdtUse) -> String {
    let mut out = String::from("module Main exposing (Big(..), inspect)\n\ntype Big =\n");
    for i in 0..variants {
        let _ = writeln!(out, "  | V{i} Int");
    }
    if matches!(usage, AdtUse::Show) {
        out.push_str("  deriving Show\n");
    }
    out.push_str("\ninspect : Big -> String\n");
    match usage {
        AdtUse::Declaration => out.push_str("let inspect _ = \"\"\n"),
        AdtUse::Match => {
            out.push_str("let inspect value =\n  match value with\n");
            for i in 0..variants {
                let _ = writeln!(out, "  | V{i} n -> \"V{i} \" ++ show n");
            }
        }
        AdtUse::Show => out.push_str("let inspect value = show value\n"),
    }
    out
}

/// The match and `Show` print `V{last} 42`; the declaration prints a blank line.
fn adt_program(variants: usize, usage: AdtUse) -> String {
    let mut out = adt_module(variants, usage).replacen(
        "inspect)\n",
        "inspect, main)\n\nimport Host\nimport Platform\n",
        1,
    );
    let _ = writeln!(
        out,
        "\nmain : Unit ->{{Host.Console}} Unit\nlet main () = Platform.stdout_line (inspect (V{} 42))",
        variants - 1
    );
    out
}

#[test]
fn match_of_2048_constructors_checks_in_linear_time() {
    assert_linear("ADT match", |size| adt_module(size, AdtUse::Match), 2048);
}

/// Functions over an indexed type; with `grows`, a field of it has a larger
/// index on each level.
fn indexed_module(functions: usize, grows: bool) -> String {
    let argument = if grows { "b -> a" } else { "a" };
    let mut out = format!(
        "module App.Indexed exposing (Expr(..))\n\ntype Expr a =\n  | Number Int : Expr Int\n  | Flag Bool : Expr Bool\n  | If (Expr Bool) (Expr a) (Expr a) : Expr a\n  | Apply (Expr ({argument})) (Expr b) : Expr a\n"
    );
    for i in 0..functions {
        let _ = write!(
            out,
            "\nturn{i} : Expr Bool -> Expr Bool\nlet rec turn{i} e =\n  match e with\n  | Flag b -> Flag (not b)\n  | If c t f -> If c (turn{i} t) (turn{i} f)\n  | Apply _ _ -> If e (Flag false) (Flag true)\n"
        );
    }
    out
}

#[test]
fn a_type_that_grows_on_each_level_checks_near_the_time_of_one_that_does_not() {
    let _alone = alone();
    let [plain, growing] = [false, true].map(|grows| indexed_module(40, grows));
    let [plain, growing] = fastest([&mut || time(&plain), &mut || time(&growing)]);
    let ratio = growing.as_secs_f64() / plain.as_secs_f64();
    println!("indexed type: plain {plain:?}, growing {growing:?}, ratio {ratio:.1}");
    assert!(
        ratio < 4.0,
        "the growing type takes {ratio:.1} times as long"
    );
}

#[cfg(feature = "native-project")]
#[test]
fn derived_show_of_4096_constructors_emits_go_in_linear_time() {
    let _alone = alone();
    deep(|| {
        // These sizes dominate fixed builtin emission, so no subtraction of a
        // separately timed baseline amplifies scheduling and allocation noise.
        let [small, full] = [1024, 4096].map(|size| compiled(&adt_program(size, AdtUse::Show)));
        let run =
            |(sources, compilation): &(SourceMap, Compilation)| emitting_go(compilation, sources);
        let [small, full] = fastest([&mut || run(&small), &mut || run(&full)]);
        assert_ratio("derived Show Go", small, full);
    });
}

fn adt_times<T>(inputs: &[T; 4], run: impl Fn(&T) -> Duration) -> [Duration; 4] {
    let [base, small, medium, large] = inputs;
    fastest([
        &mut || run(base),
        &mut || run(small),
        &mut || run(medium),
        &mut || run(large),
    ])
}

/// Separate source checking from lowering and native emission. One constructor
/// measures fixed stage work; report both total time and the excess over it.
#[test]
#[ignore = "manual large-ADT CPU measurement; run without other benchmarks"]
fn measure_large_adts() {
    let _alone = alone();
    deep(|| {
        let sizes = [1, 64, 256, 1024];
        println!("large ADTs: minimum CPU time of five interleaved rounds, milliseconds");
        println!("usage,variants,stage,total_ms,above_one_variant_ms");
        for usage in [AdtUse::Declaration, AdtUse::Match, AdtUse::Show] {
            let texts = sizes.map(|size| adt_program(size, usage));
            let checks = sizes.map(|size| adt_module(size, usage));
            let checking = adt_times(&checks, |text| time(text));
            let lowering = adt_times(&texts, |text| {
                let start = Cpu::now();
                let _compiled = compiled(text);
                start.elapsed()
            });
            let programs = texts.each_ref().map(|text| compiled(text));
            let measure = |stage: Stage| {
                adt_times(&programs, |(sources, compilation)| {
                    stage(compilation, sources)
                })
            };
            let stages = [
                ("check", checking),
                ("check_and_lower", lowering),
                ("optimize", measure(optimizing)),
                ("js", measure(emitting_js)),
            ];
            #[cfg(feature = "native-project")]
            let stages = stages.into_iter().chain([("go", measure(emitting_go))]);
            for (stage, times) in stages {
                for (size, elapsed) in sizes.into_iter().zip(times) {
                    let excess = elapsed.saturating_sub(times[0]);
                    println!(
                        "{},{size},{stage},{:.3},{:.3}",
                        usage.name(),
                        elapsed.as_secs_f64() * 1000.0,
                        excess.as_secs_f64() * 1000.0,
                    );
                }
            }
        }
    });
}
