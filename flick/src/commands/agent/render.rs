//! The answers of `flick agent` as text: of `context` one declaration per
//! paragraph, its signature first.

use std::fmt::Write as _;
use std::iter;

use flick_core::ide::context::{Declaration, EffectRow, ModuleContext, Standing};
use flick_core::types::STD_PRELUDE;
use serde_json::Value;

use super::init::{Action, Edited, Initialized};
use crate::mcp::{Repair, Verdict};

/// Signatures are Flick code and everything about them is a comment, so
/// neither reads as the other.
pub fn context(context: &ModuleContext) -> String {
    let mut out = format!("// module {}, {}\n", context.module, context.path);
    if context.partial {
        out.push_str("// partial: errors leave some of this unconfirmed or unknown\n");
    }
    for d in &context.declarations {
        declaration(d, &mut out);
    }
    if !context.dependencies.is_empty() {
        out.push_str("\n// dependencies\n");
        for d in &context.dependencies {
            declaration(d, &mut out);
        }
    }
    if context.omitted_dependencies > 0 {
        let _ = writeln!(
            out,
            "\n// {} more dependencies left out by `--limit`",
            context.omitted_dependencies
        );
    }
    out
}

/// What was done to the file and the diff of it, which `patch -R` takes to
/// undo it: that skips the line above.
pub fn fix(done: &Repair) -> String {
    let path = &done.path;
    let said = match (done.result, &done.refusal) {
        (_, Some(refused)) => format!("Left {path} as it is: {}", refused.message),
        (Verdict::Fixed, _) if done.written => format!("Fixed {path}"),
        (Verdict::Fixed, _) => format!("Would fix {path}"),
        _ => format!("{path} has no safe fix to make"),
    };
    format!("{said}\n{}", done.diff)
}

/// The JSON a hook answers; nothing when it has nothing to say.
pub fn hook(answer: &Value) -> String {
    match answer.as_object() {
        Some(fields) if fields.is_empty() => String::new(),
        _ => format!("{answer}\n"),
    }
}

/// Each file, what was or would be done to it and, when nothing is written,
/// the diff: `patch` and `git apply` skip the line above it.
pub fn init(done: &Initialized) -> String {
    (iter::once(&done.file).chain(&done.claude))
        .map(edited)
        .collect()
}

fn edited(done: &Edited) -> String {
    let path = &done.path;
    let (did, would) = match done.action {
        Action::Created => ("Created", "create"),
        Action::Added => ("Added Flick to", "add Flick to"),
        Action::Appended => ("Added the Flick section to", "add the Flick section to"),
        Action::Updated => (
            "Updated the Flick section of",
            "update the Flick section of",
        ),
        Action::Unchanged => return format!("{path} is up to date\n"),
    };
    if done.written {
        format!("{did} {path}\n")
    } else {
        format!("Would {would} {path}\n{}", done.diff)
    }
}

fn declaration(d: &Declaration, out: &mut String) {
    let unknown = || format!("{} : _", d.reference.name);
    let signature = d.signature.clone().unwrap_or_else(unknown);
    let _ = writeln!(out, "\n{signature}");
    let mut facts = vec![match &d.place {
        Some(place) => format!("{}:{}:{}", place.path, place.line, place.column),
        None => format!("built-in module {}", d.reference.module),
    }];
    if !d.exposed {
        facts.push("private".to_owned());
    }
    if !d.annotated {
        facts.push("inferred".to_owned());
    }
    if d.effects == Some(EffectRow::Pure) {
        facts.push("pure".to_owned());
    }
    let _ = writeln!(out, "// {}", facts.join(", "));
    match d.standing {
        Standing::Checked => {}
        Standing::Unconfirmed => {
            out.push_str("// unconfirmed: an error is in it or in what it uses\n");
        }
        Standing::Unknown => {
            out.push_str("// unknown: an error reaches its type, so its effects may be missing\n");
        }
    }
    let (services, errors, open): (&[String], &[String], &[String]) = match &d.effects {
        Some(EffectRow::Known {
            services,
            errors,
            open,
        }) => (services, errors, open),
        _ => (&[], &[], &[]),
    };
    for (what, names) in [
        ("requires", services),
        ("fails with", errors),
        ("open in", open),
    ] {
        if !names.is_empty() {
            let names: Vec<_> = names.iter().map(|name| in_scope(name)).collect();
            let _ = writeln!(out, "// {what} {}", names.join(", "));
        }
    }
    // the row has named its services and errors already
    let mut uses: Vec<_> = (d.uses.iter())
        .map(|r| format!("{}.{}", r.module, r.name))
        .filter(|name| !services.contains(name) && !errors.contains(name))
        .map(|name| in_scope(&name).to_owned())
        .collect();
    if d.omitted_uses > 0 {
        uses.push(format!("{} more", d.omitted_uses));
    }
    if !uses.is_empty() {
        let _ = writeln!(out, "// uses {}", uses.join(", "));
    }
}

/// `name` without the module of a prelude, which no program writes.
fn in_scope(name: &str) -> &str {
    [STD_PRELUDE, "Prelude"]
        .into_iter()
        .find_map(|prelude| name.strip_prefix(prelude)?.strip_prefix('.'))
        .unwrap_or(name)
}
