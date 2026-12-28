//! Generative bounded-interval and transition-sequence tests plus budget
//! exhaustion tests for automatic loop-invariant proofs (`#2764`).

use crate::diagnostics::{Severity, codes};
use crate::source::SourceMap;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: usize) -> usize {
        usize::try_from(self.next() % n as u64).expect("small")
    }
}

/// Independent signed 32-bit exact-behavior oracle matching Flick `Int`
/// wrapping `+`/`-` and total truncated `/` (`safeDiv 32 true`).
fn flick_add(a: i32, b: i32) -> i32 {
    a.wrapping_add(b)
}

fn flick_sub(a: i32, b: i32) -> i32 {
    a.wrapping_sub(b)
}

fn flick_div(a: i32, b: i32) -> i32 {
    if b == 0 { 0 } else { a.wrapping_div(b) }
}

#[derive(Clone, Copy, Debug)]
enum Guard {
    StrictGe,
    WeakGt,
}

#[derive(Clone, Copy, Debug)]
enum Midpoint {
    Safe,
    SafeNamedDistance,
    WrappingSum,
}

#[derive(Clone, Copy, Debug)]
enum RightUpdate {
    MidPlusOne,
    NegOneContinue,
}

#[derive(Clone, Copy, Debug)]
enum LeftUpdate {
    Mid,
    MidPlusTwo,
}

#[derive(Clone, Copy, Debug)]
enum StepChoice {
    GoRight,
    GoLeft,
    TriggerContinue,
}

#[derive(Clone, Copy, Debug)]
struct LoopProgramSpec {
    guard: Guard,
    midpoint: Midpoint,
    right: RightUpdate,
    left: LeftUpdate,
    has_extra_continue: bool,
}

impl LoopProgramSpec {
    fn render(self) -> String {
        let guard_cond = match self.guard {
            Guard::StrictGe => "low >= high",
            Guard::WeakGt => "low > high",
        };
        let mid_lines = match self.midpoint {
            Midpoint::Safe => "    let middle = low + (high - low) / 2",
            Midpoint::SafeNamedDistance => {
                "    let distance = high - low\n    let middle = low + distance / 2"
            }
            Midpoint::WrappingSum => "    let middle = (low + high) / 2",
        };
        let extra_cont = if self.has_extra_continue {
            match self.right {
                RightUpdate::MidPlusOne => {
                    "\n    if value == 0 then {\n      low = middle + 1\n      continue\n    }"
                }
                RightUpdate::NegOneContinue => {
                    "\n    if value == 0 then {\n      low = -1\n      continue\n    }"
                }
            }
        } else {
            ""
        };
        let right_stmt = match self.right {
            RightUpdate::MidPlusOne => "low = middle + 1",
            RightUpdate::NegOneContinue => "low = -1",
        };
        let left_stmt = match self.left {
            LeftUpdate::Mid => "high = middle",
            LeftUpdate::MidPlusTwo => "high = middle + 2",
        };
        format!(
            concat!(
                "module App.GenLoop exposing (..)\n",
                "import List\n\n",
                "search : Int -> List Int -> Option Int\n",
                "let search target values =\n",
                "  let mut low = 0\n",
                "  let mut high = List.length values\n",
                "  loop {{\n",
                "    if {guard_cond} then break None\n",
                "{mid_lines}\n",
                "    let value = List.get_proven middle values\n",
                "    if value == target then break (Some middle){extra_cont}\n",
                "    if value < target then {right_stmt} else {left_stmt}\n",
                "  }}\n"
            ),
            guard_cond = guard_cond,
            mid_lines = mid_lines,
            extra_cont = extra_cont,
            right_stmt = right_stmt,
            left_stmt = left_stmt
        )
    }

    /// Independent concrete execution oracle on a symbolic list length `len`
    /// (`0 <= len <= i32::MAX`) and a sequence of branch choices without
    /// materializing `len` elements. Returns `Err(step, low, high, middle)` if
    /// any reached read is outside `[0, len)`.
    fn simulate_trace(
        self,
        len: i32,
        init_low: i32,
        init_high: i32,
        trace: &[StepChoice],
    ) -> Result<usize, (usize, i32, i32, i32)> {
        let mut low = init_low;
        let mut high = init_high;
        let mut checked = 0usize;
        for (step, &choice) in trace.iter().enumerate() {
            let exits = match self.guard {
                Guard::StrictGe => low >= high,
                Guard::WeakGt => low > high,
            };
            if exits {
                return Ok(checked);
            }
            let middle = match self.midpoint {
                Midpoint::Safe | Midpoint::SafeNamedDistance => {
                    flick_add(low, flick_div(flick_sub(high, low), 2))
                }
                Midpoint::WrappingSum => flick_div(flick_add(low, high), 2),
            };
            checked += 1;
            if middle < 0 || middle >= len {
                return Err((step, low, high, middle));
            }
            match choice {
                StepChoice::TriggerContinue if self.has_extra_continue => {
                    low = match self.right {
                        RightUpdate::MidPlusOne => flick_add(middle, 1),
                        RightUpdate::NegOneContinue => -1,
                    };
                }
                StepChoice::GoRight | StepChoice::TriggerContinue => {
                    low = match self.right {
                        RightUpdate::MidPlusOne => flick_add(middle, 1),
                        RightUpdate::NegOneContinue => -1,
                    };
                }
                StepChoice::GoLeft => {
                    high = match self.left {
                        LeftUpdate::Mid => middle,
                        LeftUpdate::MidPlusTwo => flick_add(middle, 2),
                    };
                }
            }
        }
        Ok(checked)
    }
}

/// Shrinks a failing `(len, init_low, init_high, trace)` witness to its
/// shortest failing prefix so counterexample diagnostics stay minimal.
fn shrink_failing_trace(
    spec: LoopProgramSpec,
    len: i32,
    init_low: i32,
    init_high: i32,
    trace: &[StepChoice],
) -> Vec<StepChoice> {
    let mut minimal = trace.to_vec();
    while minimal.len() > 1 {
        let shorter = &minimal[..minimal.len() - 1];
        if spec
            .simulate_trace(len, init_low, init_high, shorter)
            .is_err()
        {
            minimal.pop();
        } else {
            break;
        }
    }
    minimal
}

fn check_errors(source: &str) -> Vec<(String, String)> {
    let mut sources = SourceMap::default();
    let file = sources.add("gen_loop.fl", source);
    crate::check(&sources, file)
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| (d.code.to_string(), d.message))
        .collect()
}

fn verify_spec_against_oracle(spec: LoopProgramSpec, rng: &mut Rng) -> (bool, usize) {
    const LENGTHS: [i32; 10] = [0, 1, 2, 3, 5, 6, 17, 1023, i32::MAX - 1, i32::MAX];
    let source = spec.render();
    let errs = check_errors(&source);
    let is_accepted = errs.is_empty();
    if !is_accepted {
        assert!(
            errs.iter().any(|(c, _)| c == &codes::T142.to_string()),
            "expected FLICK-T142 on rejected spec {spec:?}, got {errs:?}"
        );
    }

    let mut transitions_checked = 0usize;
    let fixed_traces: [&[StepChoice]; 4] = [
        &[StepChoice::GoRight; 8],
        &[StepChoice::GoLeft; 8],
        &[
            StepChoice::GoRight,
            StepChoice::GoLeft,
            StepChoice::GoRight,
            StepChoice::TriggerContinue,
            StepChoice::GoLeft,
        ],
        &[
            StepChoice::TriggerContinue,
            StepChoice::GoRight,
            StepChoice::GoRight,
        ],
    ];
    for &len in &LENGTHS {
        for trace in fixed_traces {
            match spec.simulate_trace(len, 0, len, trace) {
                Ok(n) => transitions_checked += n,
                Err(witness) => {
                    let shrunk = shrink_failing_trace(spec, len, 0, len, trace);
                    assert!(
                        !is_accepted,
                        "unsound acceptance of {spec:?}: len={len}, witness={witness:?}, minimal_trace={shrunk:?}"
                    );
                }
            }
        }
        for _ in 0..8 {
            let trace: Vec<StepChoice> = (0..12)
                .map(|_| match rng.below(3) {
                    0 => StepChoice::GoRight,
                    1 => StepChoice::GoLeft,
                    _ => StepChoice::TriggerContinue,
                })
                .collect();
            match spec.simulate_trace(len, 0, len, &trace) {
                Ok(n) => transitions_checked += n,
                Err(witness) => {
                    let shrunk = shrink_failing_trace(spec, len, 0, len, &trace);
                    assert!(
                        !is_accepted,
                        "unsound acceptance of {spec:?}: len={len}, witness={witness:?}, minimal_trace={shrunk:?}"
                    );
                }
            }
        }
    }

    // Direct high-interval probe near i32::MAX (e.g. [2147483646, 2147483647))
    // reachable from (0, i32::MAX) after 31 GoRight steps.
    let high_probe = [StepChoice::GoRight; 32];
    match spec.simulate_trace(i32::MAX, 0, i32::MAX, &high_probe) {
        Ok(n) => transitions_checked += n,
        Err(witness) => {
            let shrunk = shrink_failing_trace(spec, i32::MAX, 0, i32::MAX, &high_probe);
            assert!(
                !is_accepted,
                "unsound acceptance near i32::MAX for {spec:?}: witness={witness:?}, minimal_trace={shrunk:?}"
            );
        }
    }
    (is_accepted, transitions_checked)
}

/// Exhaustively enumerates all 48 generated Binary-Search-family templates
/// across guard strictness, midpoint formula, updates, and `continue` paths,
/// checking every accepted template against an independent signed 32-bit
/// state-transition oracle (covering empty, singleton, odd distances, and
/// intervals near `i32::MAX` without allocating huge lists).
#[test]
fn generated_loop_programs_match_independent_int32_state_oracle() {
    let mut rng = Rng(0x6c6f_6f70_2764_b701);
    let mut accepted = 0usize;
    let mut rejected = 0usize;
    let mut transitions_checked = 0usize;

    for guard in [Guard::StrictGe, Guard::WeakGt] {
        for midpoint in [
            Midpoint::Safe,
            Midpoint::SafeNamedDistance,
            Midpoint::WrappingSum,
        ] {
            for right in [RightUpdate::MidPlusOne, RightUpdate::NegOneContinue] {
                for left in [LeftUpdate::Mid, LeftUpdate::MidPlusTwo] {
                    for has_extra_continue in [false, true] {
                        let spec = LoopProgramSpec {
                            guard,
                            midpoint,
                            right,
                            left,
                            has_extra_continue,
                        };
                        let (is_accepted, n) = verify_spec_against_oracle(spec, &mut rng);
                        if is_accepted {
                            accepted += 1;
                        } else {
                            rejected += 1;
                        }
                        transitions_checked += n;
                    }
                }
            }
        }
    }

    assert_eq!(
        accepted, 4,
        "exact safe templates (2 safe midpoints x 2 extra_continue)"
    );
    assert_eq!(rejected, 44, "all unsafe templates rejected");
    assert!(
        transitions_checked > 5_000,
        "expected deep transition coverage, got {transitions_checked}"
    );
}

#[test]
fn path_budget_exhaustion_fails_closed_without_hanging() {
    // 5 consecutive branches create 2^5 = 32 > MAX_LOOP_PATHS (16) paths inside
    // one loop iteration, forcing conservative collapse without hanging.
    let source = "\
module App.BudgetPaths exposing (..)
import List

many_paths : Int -> List Int -> Option Int
let many_paths target values =
  let mut low = 0
  let mut high = List.length values
  loop {
    if low >= high then break None
    let middle = low + (high - low) / 2
    let value = List.get_proven middle values
    if value == target then break (Some middle)
    if value < 1 then low = middle + 1 else high = middle
    if value < 2 then low = middle + 1 else high = middle
    if value < 3 then low = middle + 1 else high = middle
    if value < 4 then low = middle + 1 else high = middle
    if value < 5 then low = middle + 1 else high = middle
  }
";
    let errs = check_errors(source);
    assert_eq!(errs.len(), 1, "{errs:?}");
    assert_eq!(errs[0].0, codes::T142.to_string(), "{errs:?}");
}

#[test]
fn back_edge_budget_exhaustion_fails_closed_without_hanging() {
    // 66 `continue` back-edges exceed MAX_BACK_EDGES (64), marking the loop
    // unsupported and rejecting the read cleanly.
    let mut body = String::from(concat!(
        "module App.BudgetBackEdges exposing (..)\n",
        "import List\n\n",
        "many_continues : Int -> List Int -> Option Int\n",
        "let many_continues target values =\n",
        "  let mut low = 0\n",
        "  let mut high = List.length values\n",
        "  loop {\n",
        "    if low >= high then break None\n",
        "    let middle = low + (high - low) / 2\n",
        "    let value = List.get_proven middle values\n",
        "    if value == target then break (Some middle)\n",
    ));
    for k in 0..66 {
        use std::fmt::Write;
        let _ = writeln!(
            body,
            "    if value == {k} then {{\n      low = middle + 1\n      continue\n    }}"
        );
    }
    body.push_str("    high = middle\n  }\n");
    let errs = check_errors(&body);
    assert_eq!(errs.len(), 1, "{errs:?}");
    assert_eq!(errs[0].0, codes::T142.to_string(), "{errs:?}");
}

#[test]
fn rel_var_budget_exhaustion_fails_closed_without_hanging() {
    // > 64 chained arithmetic locals exhaust RelDomain MAX_VARS (64) and leave
    // the read rejected rather than accepting an incomplete proof.
    let mut src = String::from(concat!(
        "module App.BudgetVars exposing (..)\n",
        "import List\n\n",
        "deep_chain : Int -> Int -> List Int -> Int\n",
        "let deep_chain low high values =\n",
        "  if low >= 0 && low < high && high <= List.length values then {\n",
        "    let v0 = low + (high - low) / 2\n",
    ));
    for i in 1..70 {
        use std::fmt::Write;
        let prev = i - 1;
        let _ = writeln!(src, "    let v{i} = v{prev} + 0");
    }
    src.push_str("    List.get_proven v69 values\n  } else\n    0\n");
    let errs = check_errors(&src);
    assert_eq!(errs.len(), 1, "{errs:?}");
    assert_eq!(errs[0].0, codes::T142.to_string(), "{errs:?}");
}
