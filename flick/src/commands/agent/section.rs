//! The Flick section of an `AGENTS.md`: its text, its place between two
//! markers and the diff that puts it there.

use std::fmt::Write as _;
use std::ops::Range;

use flick_core::diagnostics::{Diagnostic, codes};
use flick_core::project::config::Script;
use flick_core::source::{FileId, Span};

/// Each marker is a line of its own. The reference documents them, and files
/// already written have them: they stay as they are.
const BEGIN: &str = "<!-- flick:begin -->";
const END: &str = "<!-- flick:end -->";

const BOM: char = '\u{feff}';

/// How many unchanged lines a diff shows around the change.
const CONTEXT: usize = 3;

const INTRO: &str = "
<!-- `flick agent init` writes the text between these markers; keep notes of your own outside them. -->

## Flick

This project is written in Flick, a statically typed functional language with
effects. It changes between releases, so look its syntax and library up
instead of borrowing them from Elm, OCaml or F#.

";

const GUIDE: &str = "
- Before you edit a module, run `flick agent context <module>`: the types,
  signatures, services and errors of its declarations without their bodies.
  `--symbol <name>` shows one declaration and what it uses. It answers while
  the code has errors too.
- `flick doc --std --out-dir .flick/std-docs` writes the standard library as
  Markdown to search, and `flick explain <CODE>` explains a diagnostic.
- `flick check --fix <file>` applies the fixes that keep the program's meaning.
  Run it on a file you edited when `flick check` offers such a fix. Then read
  the diff, and run `flick check` and the tests again.

";

/// Compiled and formatted by the tests of the command.
const EXAMPLE: &str = "```flick
module App.Users exposing (Mail, NotFound, User, Users, archive, emails, notify, owned_by, spent)

import List

type alias User = { active : Bool; email : String; orders : List Int; owner : { id : Int } }

emails : List User -> List String
let emails users = List.map .email users

owned_by : Int -> List User -> Option User
let owned_by wanted users = List.find (_.owner.id == wanted) users

// a record update; booleans are lowercase
archive : User -> User
let archive user = { ...user; active = false }

spent : User -> Int
let spent user = total user.orders

// private, so its type may be inferred; recursion needs no `rec`
let total prices =
  match prices with
  | [] -> 0
  | [price, ...rest] -> price + total rest

type error NotFound = NotFound

service Users =
  find : Int ->{; NotFound} User

service Mail =
  send : String -> Unit

// needs the services before `;` and can fail with the errors after it
notify : Int ->{Users, Mail; NotFound} Unit
let notify id = Mail.send (Users.find id).email
```
";

const LINKS: &str = "
More: [Flick in Y minutes](https://flick-lang.dev/start/flick-in-y-minutes/),
[syntax](https://flick-lang.dev/reference/syntax/),
[standard library](https://flick-lang.dev/reference/stdlib/),
[tools for agents](https://flick-lang.dev/reference/agents/).

";

/// What stands between the markers for a project with these `scripts` and
/// settings of `[lint]`.
pub fn body(scripts: &[Script], lint: &[String]) -> String {
    let mut out = String::from(INTRO);
    out.push_str("```sh\n");
    let commands = commands(scripts);
    let width = (commands.iter().map(|(command, _)| command.len()).max()).unwrap_or_default();
    for (command, does) in &commands {
        let _ = writeln!(out, "{command:width$}   # {does}");
    }
    out.push_str("```\n");
    if !lint.is_empty() {
        let _ = writeln!(
            out,
            "\nLint policy, `[lint]` in `flick.toml`: `{}`.",
            lint.join("`, `")
        );
    }
    out + GUIDE + EXAMPLE + LINKS
}

/// The project's scripts, then what none of them runs, each with what it does.
fn commands(scripts: &[Script]) -> Vec<(String, String)> {
    // a script may span lines, and a command here is one
    let line = |text: &str| text.split_whitespace().collect::<Vec<_>>().join(" ");
    let own = scripts.iter().map(|script| {
        let steps: Vec<_> = (script.steps.iter())
            .map(|step| line(step.strip_prefix('@').unwrap_or(step)))
            .collect();
        (
            format!("flick run {}", line(&script.name)),
            steps.join(", "),
        )
    });
    let plain = [
        ("flick fmt", "after editing .fl files"),
        ("flick check", "types, effects and lints"),
        ("flick test", "before accepting a change"),
    ];
    let rest = (plain.into_iter())
        .filter(|(command, _)| {
            !(scripts.iter().flat_map(|script| &script.steps)).any(|step| step.contains(command))
        })
        .map(|(command, does)| (command.to_owned(), does.to_owned()));
    own.chain(rest).collect()
}

/// What is between the markers of `text`, the file `file`; `None` when it has
/// neither.
pub fn find(text: &str, file: FileId) -> Result<Option<Range<usize>>, Diagnostic> {
    let marked = |marker: &str| {
        let mut at = 0;
        let mut found = Vec::new();
        for line in text.split_inclusive('\n') {
            if line.trim_start_matches(BOM).trim() == marker {
                let start = at + line.find(marker).unwrap_or_default();
                found.push(start..start + marker.len());
            }
            at += line.len();
        }
        found
    };
    let (begins, ends) = (marked(BEGIN), marked(END));
    let (at, message, first) = match (&begins[..], &ends[..]) {
        ([], []) => return Ok(None),
        ([begin], [end]) if begin.end <= end.start => return Ok(Some(begin.end..end.start)),
        ([first, second, ..], _) => (second, format!("a second `{BEGIN}`"), Some(first)),
        (_, [first, second, ..]) => (second, format!("a second `{END}`"), Some(first)),
        ([begin], []) => (begin, format!("`{BEGIN}` has no `{END}` after it"), None),
        (_, [end]) => (end, format!("`{END}` has no `{BEGIN}` before it"), None),
    };
    let offset = |at: usize| u32::try_from(at).expect("source offsets fit in u32");
    let span = |range: &Range<usize>| Span::new(file, offset(range.start), offset(range.end));
    let message = format!("cannot tell where the Flick section is: {message}");
    let broken = Diagnostic::error(codes::P004, message, span(at)).with_fix(|| {
        let hint = "keep one marker of each kind around the section, or remove them all to add a new section";
        (hint, Vec::new())
    });
    Err(match first {
        Some(first) => broken.with_related(span(first), "the first one is here"),
        None => broken,
    })
}

/// `text` with `body` at `place`, or in a section of its own at the end.
pub fn placed(text: &str, place: Option<Range<usize>>, body: &str) -> String {
    let crlf = (text.split_once('\n')).is_some_and(|(line, _)| line.ends_with('\r'));
    let eol = if crlf { "\r\n" } else { "\n" };
    let body = format!("\n{body}").replace('\n', eol);
    if let Some(place) = place {
        return [&text[..place.start], &body, &text[place.end..]].concat();
    }
    let own = text.trim_start_matches(BOM);
    let ended = own.is_empty() || own.ends_with('\n');
    let blank = own.is_empty() || own.ends_with("\n\n") || own.ends_with("\n\r\n");
    [
        text,
        if ended { "" } else { eol },
        if blank { "" } else { eol },
        BEGIN,
        &body,
        END,
        // a file without a last newline still has none
        if ended { eol } else { "" },
    ]
    .concat()
}

/// The unified diff from `old` to `new`, one hunk because one place changes;
/// empty when they are equal.
pub fn diff(from: &str, to: &str, old: &str, new: &str) -> String {
    if old == new {
        return String::new();
    }
    let old: Vec<_> = old.split_inclusive('\n').collect();
    let new: Vec<_> = new.split_inclusive('\n').collect();
    let head = (old.iter().zip(&new)).take_while(|(a, b)| a == b).count();
    let tail = (old[head..].iter().rev().zip(new[head..].iter().rev()))
        .take_while(|(a, b)| a == b)
        .count();
    let start = head.saturating_sub(CONTEXT);
    let (old_end, new_end) = (old.len() - tail, new.len() - tail);
    let shown = tail.min(CONTEXT);
    let range = |end: usize| match end + shown - start {
        0 => format!("{start},0"),
        count => format!("{},{count}", start + 1),
    };
    let mut out = format!(
        "--- {from}\n+++ {to}\n@@ -{} +{} @@\n",
        range(old_end),
        range(new_end)
    );
    for (sign, lines) in [
        (' ', &old[start..head]),
        ('-', &old[head..old_end]),
        ('+', &new[head..new_end]),
        (' ', &old[old_end..old_end + shown]),
    ] {
        for line in lines {
            out.push(sign);
            out.push_str(line);
            if !line.ends_with('\n') {
                out.push_str("\n\\ No newline at end of file\n");
            }
        }
    }
    out
}
