//! The lines a command changes in a file, and the unified diff of them,
//! which `patch`, `patch -R` and `git apply` read.

use std::fmt::Write as _;
use std::ops::Range;

/// How many unchanged lines a diff shows around a change.
const CONTEXT: usize = 3;

/// Lines of the old text and the lines that stand for them in the new one.
type Change = (Range<usize>, Range<usize>);

/// The changed lines, in order. At a difference the nearest pair of equal
/// lines ahead ends the change: not always the shortest answer, but a right
/// one, and the shortest for edits as small as fixes are.
pub(crate) fn changes(old: &[&str], new: &[&str]) -> Vec<Change> {
    let (mut at, mut to) = (0, 0);
    let mut found = Vec::new();
    while at < old.len() || to < new.len() {
        if at < old.len() && old.get(at) == new.get(to) {
            (at, to) = (at + 1, to + 1);
            continue;
        }
        let (left, right) = (old.len() - at, new.len() - to);
        // shortcut: quadratic in the lines of one change, use the algorithm of
        // Myers when a command replaces thousands of them
        let (gone, come) = (1..left + right)
            .flat_map(|far| (far.saturating_sub(right)..=far.min(left)).map(move |i| (i, far - i)))
            .find(|&(i, j)| i < left && j < right && old[at + i] == new[to + j])
            .unwrap_or((left, right));
        found.push((at..at + gone, to..to + come));
        (at, to) = (at + gone, to + come);
    }
    found
}

/// The lines of `text`, each with its end.
pub(crate) fn lines(text: &str) -> Vec<&str> {
    text.split_inclusive('\n').collect()
}

/// The unified diff from `old` to `new`; empty when they are equal.
pub(crate) fn unified(from: &str, to: &str, old: &str, new: &str) -> String {
    let (old, new) = (lines(old), lines(new));
    let changes = changes(&old, &new);
    if changes.is_empty() {
        return String::new();
    }
    let mut out = format!("--- {from}\n+++ {to}\n");
    for hunk in changes.chunk_by(|a, b| b.0.start - a.0.end <= 2 * CONTEXT) {
        let (first, last) = (&hunk[0], &hunk[hunk.len() - 1]);
        let before = first.0.start.min(CONTEXT);
        let after = (old.len() - last.0.end).min(CONTEXT);
        let range = |first: &Range<usize>, last: &Range<usize>| {
            let start = first.start - before;
            match last.end + after - start {
                0 => format!("{start},0"),
                count => format!("{},{count}", start + 1),
            }
        };
        let (of_old, of_new) = (range(&first.0, &last.0), range(&first.1, &last.1));
        let _ = writeln!(out, "@@ -{of_old} +{of_new} @@");
        let mut at = first.0.start - before;
        for (gone, come) in hunk {
            add(&mut out, ' ', &old[at..gone.start]);
            add(&mut out, '-', &old[gone.clone()]);
            add(&mut out, '+', &new[come.clone()]);
            at = gone.end;
        }
        add(&mut out, ' ', &old[at..at + after]);
    }
    out
}

fn add(out: &mut String, sign: char, lines: &[&str]) {
    for line in lines {
        out.push(sign);
        out.push_str(line);
        if !line.ends_with('\n') {
            out.push_str("\n\\ No newline at end of file\n");
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{changes, lines, unified};

    #[test]
    fn a_change_ends_at_the_next_equal_lines() {
        let of = |old: &str, new: &str| changes(&lines(old), &lines(new));
        assert_eq!(of("a\nb\n", "a\nb\n"), []);
        assert_eq!(of("a\nb\nc\n", "a\nB\nc\n"), [(1..2, 1..2)]);
        assert_eq!(of("a\nc\n", "a\nb\nc\n"), [(1..1, 1..2)]);
        assert_eq!(of("a\nb\nc\n", "a\nc\n"), [(1..2, 1..1)]);
        assert_eq!(of("", "a\n"), [(0..0, 0..1)]);
        assert_eq!(of("a\nb", "c\nd\ne"), [(0..2, 0..3)]);
        assert_eq!(
            of("a\nb\nc\nd\n", "A\nb\nc\nD\n"),
            [(0..1, 0..1), (3..4, 3..4)]
        );
    }

    #[test]
    fn far_changes_have_hunks_of_their_own() {
        let old: Vec<String> = (1..=20).map(|n| format!("{n}\n")).collect();
        let edited = |at: &[usize]| {
            let mut new = old.clone();
            for &i in at {
                new[i - 1] = "x\n".to_owned();
            }
            unified("a", "a", &old.concat(), &new.concat())
        };
        let hunks = |diff: &str| -> Vec<String> {
            let heads = diff.lines().filter(|line| line.starts_with("@@"));
            heads.map(str::to_owned).collect()
        };
        assert_eq!(
            hunks(&edited(&[2, 18])),
            ["@@ -1,5 +1,5 @@", "@@ -15,6 +15,6 @@"]
        );
        assert_eq!(hunks(&edited(&[5, 12])), ["@@ -2,14 +2,14 @@"]);
        let ends = unified("a", "a", "one\ntwo", "one\n2");
        assert_eq!(
            ends,
            "--- a\n+++ a\n@@ -1,2 +1,2 @@\n one\n-two\n\\ No newline at end of file\n+2\n\\ No newline at end of file\n"
        );
    }
}
