//! Generated sections: random bodies over numbered placeholders, each
//! compared with the explicit `fun` it stands for, malformed sections that
//! must recover, and layouts that must keep their owners. A failure names
//! its seed and case; `FLICK_SECTION_CASES` sets how many are generated.

use std::env;
use std::fmt::Write as _;

use super::projection_tests::{app, definition};
use super::section_tests::alpha;
use crate::diagnostics::{Diagnostic, Severity};
use crate::fmt;
use crate::source::{FileId, SourceMap};
use crate::syntax::parse;

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        // xorshift64*
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        usize::try_from(self.0.wrapping_mul(0x2545_f491_4f6c_dd1d) % (n.max(1) as u64))
            .expect("fits")
    }
}

fn cases() -> usize {
    (env::var("FLICK_SECTION_CASES").ok()).map_or(200, |n| n.parse().expect("a number"))
}

/// A body over `arity` parameters, each used at least once, written with
/// `name` for parameter `i`: a chain of terms and operators without
/// parentheses, as parentheses around a placeholder would own it.
fn body(rng: &mut Rng, arity: usize, name: &dyn Fn(usize) -> String) -> String {
    let mut uses: Vec<usize> = (0..arity).collect();
    uses.extend((0..rng.below(3)).map(|_| rng.below(arity)));
    // a shuffle: the order the parameters are used in is not theirs
    for i in (1..uses.len()).rev() {
        uses.swap(i, rng.below(i + 1));
    }
    // a lone placeholder is no function (FLICK-S024): one term computes
    let alone = uses.len() == 1;
    let mut out = String::new();
    for (i, p) in uses.into_iter().enumerate() {
        if i > 0 {
            out.push_str([" + ", " - ", " * "][rng.below(3)]);
        }
        let term = match if alone { rng.below(2) } else { rng.below(4) } {
            0 => format!("inc {}", name(p)),
            1 => format!("{} + {}", name(p), rng.below(10)),
            _ => name(p),
        };
        out.push_str(&term);
    }
    out
}

const LETTERS: [&str; 3] = ["a", "b", "c"];

#[test]
fn a_generated_section_builds_to_the_function_it_stands_for() {
    let seed = 0x5ec7_10f5_0000_0001_u64;
    let mut rng = Rng(seed);
    let mut definitions = String::from("inc : Int -> Int\nlet inc x = x + 1\n\n");
    let mut names = Vec::new();
    for case in 0..cases() {
        let arity = 1 + rng.below(3);
        let state = rng.0;
        let numbered = body(&mut rng, arity, &|p| format!("_{}", p + 1));
        rng.0 = state;
        let explicit = body(&mut rng, arity, &|p| LETTERS[p].to_owned());
        let ty = vec!["Int"; arity + 1].join(" -> ");
        let params = LETTERS[..arity].join(" ");
        let _ = write!(
            definitions,
            "s{case} : {ty}\nlet s{case} = ({numbered})\n\ne{case} : {ty}\nlet e{case} = fun {params} -> {explicit}\n\n"
        );
        names.push(format!("s{case}, e{case}"));
    }
    let js = app(&names.join(", "), &definitions);
    for case in 0..cases() {
        let (s, e) = (
            definition(&js, &format!("s{case}")),
            definition(&js, &format!("e{case}")),
        );
        assert_eq!(
            alpha(s.replace(&format!("s{case}"), "f").trim()),
            alpha(e.replace(&format!("e{case}"), "f").trim()),
            "seed {seed:#x}, case {case}:\n{s}\n{e}"
        );
    }
}

/// Pieces of malformed sections: invalid and huge indices, mixed and
/// repeated anonymous holes, gaps, holes outside parentheses, broken
/// operators and unclosed parentheses.
const BROKEN: [&str; 17] = [
    "(_1)",
    "(_0 + 1)",
    "(_01 + _1)",
    "(_99999999999999999999 + 1)",
    "(_ + _1)",
    "(_ + _)",
    "(_2 + 1)",
    "_ + 1",
    "(+ * 2)",
    "(* )",
    "(_1 +",
    "(_.price *",
    "((_1 + 1)",
    "(_1.)",
    "(_ |> )",
    "(task { _1 })",
    "(_1 _2)",
];

#[test]
fn a_malformed_section_recovers_with_the_same_diagnostics() {
    let seed = 0x5ec7_10f5_0000_0002_u64;
    let mut rng = Rng(seed);
    for case in 0..cases() {
        let first = BROKEN[rng.below(BROKEN.len())];
        let second = BROKEN[rng.below(BROKEN.len())];
        let text = format!(
            "module App exposing (..)\n\nf : Int -> Int\nlet f = {first}\n\ng : Int\nlet g = {second}\n\nlater : Int\nlet later = 1\n"
        );
        let mut sources = SourceMap::default();
        let file = sources.add("broken.fl", text.as_str());
        let reports = crate::check(&sources, file);
        assert!(
            reports.iter().any(|d| d.severity == Severity::Error),
            "seed {seed:#x}, case {case}: no error for\n{text}"
        );
        for d in &reports {
            assert!(
                d.span.is_none_or(|s| s.end as usize <= text.len()),
                "seed {seed:#x}, case {case}: span out of bounds\n{text}"
            );
        }
        // the same input reports the same codes at the same places
        let again = crate::check(&sources, file);
        let key = |ds: &[Diagnostic]| ds.iter().map(|d| (d.code, d.span)).collect::<Vec<_>>();
        assert_eq!(key(&reports), key(&again), "seed {seed:#x}, case {case}");
    }
}

/// The kinds of `text`'s tree, trivia aside, in order.
fn shape(text: &str) -> Vec<String> {
    let parsed = parse(text, FileId::default());
    let mut out = Vec::new();
    let mut stack = vec![&parsed.tree];
    while let Some(node) = stack.pop() {
        out.push(format!("{:?}", node.kind));
        stack.extend(node.nodes().collect::<Vec<_>>().into_iter().rev());
    }
    out
}

#[test]
fn a_generated_section_keeps_its_owners_through_the_layout() {
    let seed = 0x5ec7_10f5_0000_0003_u64;
    let mut rng = Rng(seed);
    for case in 0..cases() {
        let arity = 1 + rng.below(3);
        let numbered = body(&mut rng, arity, &|p| format!("_{}", p + 1));
        let program = |body: &str| {
            format!(
                "module App exposing (f)\n\nf : List Int -> List Int\nlet f xs = List.map ({body}) xs\n"
            )
        };
        let spaced = numbered.replace(' ', ["  ", " ", "\n      "][rng.below(3)]);
        let text = program(&spaced);
        let formatted = fmt::format(&text, FileId::default())
            .unwrap_or_else(|e| panic!("seed {seed:#x}, case {case}: {e:?}\n{text}"));
        assert_eq!(
            shape(&formatted),
            shape(&program(&numbered)),
            "seed {seed:#x}, case {case}:\n{text}\n{formatted}"
        );
        let again = fmt::format(&formatted, FileId::default()).expect("formats again");
        assert_eq!(
            again, formatted,
            "seed {seed:#x}, case {case}: not idempotent"
        );
    }
}
