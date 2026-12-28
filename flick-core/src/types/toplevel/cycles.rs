//! Even in a recursive group, a value cannot be evaluated while being defined.

use std::collections::VecDeque;

use crate::diagnostics::{Diagnostic, codes};
use crate::types::Checker;

impl Checker<'_> {
    /// Report cycles containing a strict value, using the actual resolved edges.
    pub(super) fn recursion(&mut self) {
        let n = self.top.items.len();
        let mut next: Vec<Vec<usize>> = vec![Vec::new(); n];
        for &(from, to, _) in &self.top.edges {
            if !next[from].contains(&to) {
                next[from].push(to);
            }
        }
        let mut reported = vec![false; n];
        for start in 0..n {
            let value_edge =
                |u: usize, v: usize| !self.top.items[u].function || !self.top.items[v].function;
            if reported[start] || !next[start].iter().any(|&to| value_edge(start, to)) {
                continue;
            }
            let Some(cycle) = shortest_invalid_cycle(start, &next, value_edge) else {
                continue;
            };
            for &i in &cycle {
                reported[i] = true;
            }
            self.report_cycle(&cycle);
        }
        for start in 0..n {
            if reported[start] || !next[start].contains(&start) || self.top.items[start].function {
                continue;
            }
            if self.top.items[start].rec_value_reported {
                continue;
            }
            reported[start] = true;
            self.report_cycle(&[start]);
        }
    }

    fn report_cycle(&mut self, cycle: &[usize]) {
        let items = &self.top.items;
        let start = cycle[0];
        let after = cycle.get(1).copied().unwrap_or(start);
        let span = self
            .top
            .edges
            .iter()
            .find(|(f, t, _)| *f == start && *t == after)
            .map(|e| e.2)
            .expect("an edge of the cycle");
        let names: Vec<String> = cycle
            .iter()
            .map(|&i| format!("`{}`", items[i].names.join("`, `")))
            .collect();
        self.diagnostics.push(Diagnostic::error(
            codes::T012,
            format!(
                "{} would be evaluated while being defined; only functions can be recursive",
                names.join(" and ")
            ),
            span,
        ));
    }
}

/// Shortest simple cycle `start -> v -> … -> start` whose first step
/// `start -> v` is an invalid edge to another item (`v != start`).
fn shortest_invalid_cycle(
    start: usize,
    next: &[Vec<usize>],
    invalid: impl Fn(usize, usize) -> bool,
) -> Option<Vec<usize>> {
    let mut previous: Vec<Option<usize>> = vec![None; next.len()];
    let mut queue = VecDeque::new();
    for &v in &next[start] {
        if v != start && invalid(start, v) {
            previous[v] = Some(start);
            queue.push_back(v);
        }
    }
    while let Some(node) = queue.pop_front() {
        for &to in &next[node] {
            if to == start {
                let mut path = vec![node];
                while let Some(p) = previous[*path.last().expect("non-empty")] {
                    path.push(p);
                }
                path.reverse();
                return Some(path);
            }
            if previous[to].is_none() && to != start {
                previous[to] = Some(node);
                queue.push_back(to);
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use crate::diagnostics::{Diagnostic, Severity, codes};
    use crate::source::SourceMap;

    fn errors(body: &str) -> Vec<Diagnostic> {
        let text = format!("module App.CycleProbe exposing (..)\n\n{body}");
        let mut sources = SourceMap::default();
        let file = sources.add("CycleProbe.fl", text);
        crate::check(&sources, file)
            .into_iter()
            .filter(|d| d.severity == Severity::Error)
            .collect()
    }

    #[test]
    fn self_recursive_lets_can_also_call_each_other() {
        let diagnostics = errors(
            "\
f : List Int -> Result String Int
let rec f xs =
  match xs with
  | [] -> Err \"e\"
  | [x, ...rest] ->
    match f rest with
    | Err e -> Err e
    | Ok n -> g (n + x)

g : Int -> Result String Int
let rec g n =
  match g 0 with
  | Err e -> Err e
  | Ok m -> f [n + m]
",
        );
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
    }

    #[test]
    fn plain_let_infers_a_single_recursive_function() {
        let diagnostics = errors("loop : Int -> Int\nlet loop n = loop n\n");
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
    }

    #[test]
    fn local_function_without_an_outer_binding_sees_itself() {
        let diagnostics = errors(
            "count : Int -> Int\nlet count n =\n  let go k = if k == 0 then 0 else go (k - 1) + 1\n  go n\n",
        );
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
    }

    #[test]
    fn polymorphic_recursion_still_requires_forall() {
        let body = "type T a = Leaf a | Next (T (List a))\ndepth : T a -> Int\nlet depth x = match x with\n  | Leaf _ -> 0\n  | Next t -> 1 + depth t\n";
        let diagnostics = errors(body);
        assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
        assert_eq!(diagnostics[0].code, codes::T015);
        let explicit = errors(&body.replace("depth : ", "depth : forall a. "));
        assert!(explicit.is_empty(), "{explicit:?}");
    }

    #[test]
    fn explicit_group_merges_with_external_cycle() {
        let diagnostics = errors(
            "\
rec {
  a : Int -> Int
  let a n = b n

  b : Int -> Int
  let b n = a n + c n
}

c : Int -> Int
let rec c n = c n + b n
",
        );
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
    }

    #[test]
    fn only_the_value_cycle_remains_invalid() {
        let diagnostics = errors(
            "\
f : Int -> Int
let rec f n = if n <= 0 then 0 else f (n - 1) + g n

g : Int -> Int
let rec g n = if n <= 0 then v else g (n - 1) + f n

let v = f 1
",
        );
        assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
        assert_eq!(diagnostics[0].code, codes::T012);
        assert!(diagnostics[0].message.contains("`v`"));
    }

    #[test]
    fn rec_group_three_item_value_cycle_closes_through_valid_intra_group_edge() {
        let diagnostics = errors(
            "\
rec {
  f : Int -> Int
  let f n = if n <= 0 then g 0 else v

  g : Int -> Int
  let g n = if n <= 0 then 0 else f (n - 1)

  v : Int
  let v = g 1
}
",
        );
        assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
        assert_eq!(diagnostics[0].code, codes::T012);
        assert!(
            diagnostics[0]
                .message
                .contains("`f` and `v` and `g` would be evaluated while being defined"),
            "{}",
            diagnostics[0].message
        );
    }

    #[test]
    fn self_recursive_value_inside_rec_group_reports_t012() {
        let diagnostics = errors(
            "\
rec {
  a : Int
  let a = a + 1
}
",
        );
        assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
        assert_eq!(diagnostics[0].code, codes::T012);
        assert!(
            diagnostics[0].message.contains("`a` would be evaluated"),
            "{}",
            diagnostics[0].message
        );
    }

    #[test]
    fn let_rec_pattern_cycle_reports_t012() {
        let diagnostics = errors("let rec (a, b) = (b, a)\n");
        assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
        assert_eq!(diagnostics[0].code, codes::T012);
    }

    #[test]
    fn let_rec_unsigned_value_reports_t012_only_once() {
        let diagnostics = errors("let rec xs = [1] ++ xs\n");
        assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
        assert_eq!(diagnostics[0].code, codes::T012);
    }

    #[test]
    fn plain_lets_can_be_both_self_and_mutually_recursive() {
        let diagnostics = errors(
            "\
f : Int -> Int
let f n = if n <= 0 then 0 else f (n - 1) + g n

g : Int -> Int
let g n = if n <= 0 then 0 else g (n - 1) + f n
",
        );
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
    }
}
