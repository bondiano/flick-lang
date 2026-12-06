//! The case mapping of `Symbol.Upper` and `Symbol.Lower`. It reads the
//! tables of `String.CaseData`, which `String.to_upper` and
//! `String.to_lower` run on every target, from the core source the
//! compiler embeds. So the type level and the runtime map each code point
//! alike, by one table, and a capital sigma at the end of a word becomes a
//! final one by the same rule as `String.Case.lower`.

use std::sync::OnceLock;

use super::builtin_sources::CORE;

/// The tables of `String.CaseData`.
struct Tables {
    upper_runs: Vec<[i64; 4]>,
    upper_special: Vec<(u32, String)>,
    lower_runs: Vec<[i64; 4]>,
    lower_special: Vec<(u32, String)>,
    cased: Vec<[u32; 2]>,
    ignorable: Vec<[u32; 2]>,
}

fn tables() -> &'static Tables {
    static TABLES: OnceLock<Tables> = OnceLock::new();
    TABLES.get_or_init(|| read(source()))
}

/// The source of `String.CaseData`, as the compiler embeds it.
fn source() -> &'static str {
    (CORE.iter())
        .find(|(name, _)| *name == "String.CaseData")
        .map(|(_, text)| *text)
        .expect("the core embeds String.CaseData")
}

/// The text of the list `name` of `source`, between its brackets.
fn list<'s>(source: &'s str, name: &str) -> &'s str {
    let head = format!("let {name} = [");
    let start = source.find(&head).expect("a table of String.CaseData") + head.len();
    let end = start + source[start..].find("\n]").expect("the end of a table");
    &source[start..end]
}

fn numbers(text: &str) -> Vec<i64> {
    (text.split(','))
        .map(str::trim)
        .filter(|n| !n.is_empty())
        .map(|n| n.parse().expect("a number of String.CaseData"))
        .collect()
}

fn runs(text: &str) -> Vec<[i64; 4]> {
    let ns = numbers(text);
    assert_eq!(ns.len() % 4, 0, "runs of four numbers");
    ns.chunks(4).map(|r| [r[0], r[1], r[2], r[3]]).collect()
}

fn ranges(text: &str) -> Vec<[u32; 2]> {
    let ns = numbers(text);
    assert_eq!(ns.len() % 2, 0, "ranges of two numbers");
    let point = |n: i64| u32::try_from(n).expect("a code point");
    ns.chunks(2).map(|r| [point(r[0]), point(r[1])]).collect()
}

/// `(cp, "text")` pairs, whose texts hold no escape.
fn specials(text: &str) -> Vec<(u32, String)> {
    let mut out = Vec::new();
    let mut rest = text;
    while let Some(open) = rest.find('(') {
        let after = &rest[open + 1..];
        let comma = after.find(',').expect("a code point and its text");
        let cp = after[..comma].trim().parse().expect("a code point");
        let quote = after.find('"').expect("a text") + 1;
        let close = quote + after[quote..].find('"').expect("the end of a text");
        let mapped = &after[quote..close];
        assert!(
            !mapped.contains('\\'),
            "a text of String.CaseData holds no escape"
        );
        out.push((cp, mapped.to_owned()));
        rest = &after[close..];
    }
    out
}

fn read(source: &str) -> Tables {
    Tables {
        upper_runs: runs(list(source, "upper_runs")),
        upper_special: specials(list(source, "upper_special")),
        lower_runs: runs(list(source, "lower_runs")),
        lower_special: specials(list(source, "lower_special")),
        cased: ranges(list(source, "cased")),
        ignorable: ranges(list(source, "ignorable")),
    }
}

/// The code point the runs map `cp` to: the last run that starts at most at
/// `cp`, if `cp` is one of its steps.
fn mapped(runs: &[[i64; 4]], cp: u32) -> Option<char> {
    let cp = i64::from(cp);
    let i = runs.partition_point(|r| r[0] <= cp).checked_sub(1)?;
    let [lo, hi, delta, step] = runs[i];
    (cp <= hi && (cp - lo) % step == 0)
        .then(|| u32::try_from(cp + delta).ok().and_then(char::from_u32))
        .flatten()
}

fn special(table: &[(u32, String)], cp: u32) -> Option<&str> {
    let i = table.binary_search_by_key(&cp, |(key, _)| *key).ok()?;
    Some(&table[i].1)
}

fn within(ranges: &[[u32; 2]], cp: u32) -> bool {
    let i = ranges.partition_point(|r| r[0] <= cp);
    i > 0 && cp <= ranges[i - 1][1]
}

/// Each scalar of `s` by `special`, then by `runs`, a scalar whose text
/// `context` gives taken from it first.
fn cased_by(
    s: &str,
    runs: &[[i64; 4]],
    special_of: &[(u32, String)],
    context: impl Fn(&[char], usize) -> Option<char>,
) -> String {
    let chars: Vec<char> = s.chars().collect();
    let mut out = String::with_capacity(s.len());
    for (i, &c) in chars.iter().enumerate() {
        let cp = u32::from(c);
        if let Some(c) = context(&chars, i) {
            out.push(c);
        } else if let Some(text) = special(special_of, cp) {
            out.push_str(text);
        } else {
            out.push(mapped(runs, cp).unwrap_or(c));
        }
    }
    out
}

/// `s` in upper case, as `String.to_upper` gives it.
#[must_use]
pub fn upper(s: &str) -> String {
    let t = tables();
    cased_by(s, &t.upper_runs, &t.upper_special, |_, _| None)
}

/// `s` in lower case, as `String.to_lower` gives it: a capital sigma after
/// a cased letter and before none, past the case-ignorable ones, is `ς`.
#[must_use]
pub fn lower(s: &str) -> String {
    let t = tables();
    let sigma = |chars: &[char], i: usize| {
        (chars[i] == '\u{3A3}'
            && first_cased(t, chars[..i].iter().rev())
            && !first_cased(t, chars[i + 1..].iter()))
        .then_some('ς')
    };
    cased_by(s, &t.lower_runs, &t.lower_special, sigma)
}

/// Whether the first scalar of `chars` that is not case-ignorable is cased.
fn first_cased<'c>(t: &Tables, mut chars: impl Iterator<Item = &'c char>) -> bool {
    (chars.find(|c| !within(&t.ignorable, u32::from(**c))))
        .is_some_and(|c| within(&t.cased, u32::from(*c)))
}

#[cfg(test)]
#[path = "symbol_case_tests.rs"]
mod tests;
