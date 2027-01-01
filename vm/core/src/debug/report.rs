//! How a REPL prints a debugger's stops, stacks and frames, so the terminal
//! and the browser REPL print them alike. Each REPL resolves spans to
//! places from its own sources.

use std::mem;
use std::path::Path;

use flick_core::ir::memory::MemorySpan;

use super::{DebugFrame, DebugSnapshot, DebugValue, StopReason, show_type};

/// Where a frame runs: a source path and a 1-based line.
pub type Place = (String, u32);

/// The place a REPL shows for 0-based `line` of `path`. Precompiled
/// built-in modules number their files apart from the session's, so their
/// spans may name a file that is not their own: they show none.
#[must_use]
pub fn shown_place(path: String, line: u32) -> Option<Place> {
    let source = Path::new(&path).extension().is_some_and(|ext| ext == "fl");
    (path.starts_with("<repl") || source).then_some((path, line + 1))
}

/// `Module.fn:42`, where a prompt says a phrase stopped: the function alone
/// when it has no place to show, so a prompt still shows a phrase paused.
#[must_use]
pub fn location(frame: &DebugFrame, place: Option<&Place>) -> String {
    match place {
        Some((_, line)) => format!("{}:{line}", frame.function),
        None => frame.function.clone(),
    }
}

fn frame_place(frame: &DebugFrame, place: Option<&Place>) -> String {
    match place {
        Some((path, line)) => format!("{} ({path}:{line})", frame.function),
        None => frame.function.clone(),
    }
}

/// The operations of the handlers around the stopped frame, innermost first.
#[must_use]
pub fn handler_chain(snapshot: &DebugSnapshot) -> Vec<String> {
    (snapshot.frames.iter())
        .flat_map(|frame| frame.handlers.iter())
        .flat_map(|handler| handler.operations.iter().cloned())
        .collect()
}

/// What a stop prints: why and where it stopped, the value `:finish`
/// returned with `result_ty`, the handlers around it and the frame's values;
/// at a step of a machine, that step instead. `breakpoint` is the REPL's
/// number of the breakpoint it stopped at.
#[must_use]
pub fn stop_report(
    stop: &StopReason,
    breakpoint: u32,
    snapshot: &DebugSnapshot,
    place: impl Fn(MemorySpan) -> Option<Place>,
    result_ty: Option<&str>,
) -> String {
    let top = snapshot.frames.first();
    let at = top.map_or_else(String::new, |frame| {
        frame_place(frame, frame.span.and_then(&place).as_ref())
    });
    let mut lines = vec![match stop {
        StopReason::Breakpoint(_) => format!("stopped at breakpoint {breakpoint} in {at}"),
        StopReason::Step => format!("stopped in {at}"),
        StopReason::Failure { defect: false } => format!("stopped on a raised error in {at}"),
        StopReason::Failure { defect: true } => format!("stopped on a defect in {at}"),
        StopReason::Machine { step, .. } => {
            let shown = |span: Option<MemorySpan>| {
                let (path, line) = span.and_then(&place)?;
                Some(format!("{path}:{line}"))
            };
            let [block, rule] = [step.block, step.rule].map(shown);
            let told = step.describe(block.as_deref(), rule.as_deref());
            return format!("stopped at breakpoint {breakpoint} {}", told.join("\n"));
        }
    }];
    // A value is returned only by the step out the stop ends; a breakpoint
    // or failure that stops it first shows none.
    if let (StopReason::Step, Some(value)) = (stop, &snapshot.returned) {
        lines.push(match result_ty {
            Some(ty) => format!("returned {value} : {}", show_type(ty)),
            None => format!("returned {value}"),
        });
    }
    let handlers = handler_chain(snapshot);
    if !handlers.is_empty() {
        lines.push(format!("under handlers of {}", handlers.join(", ")));
    }
    if let Some(frame) = top {
        lines.extend(frame.locals.iter().map(|v| format!("  {}", v.describe())));
    }
    lines.join("\n")
}

/// The frames of `:stack`, `>` marking the selected one; with
/// `with_handlers`, the operations each frame's handler handles. A
/// generated helper is no frame of its own, unless a tail call has replaced
/// the frame of its function: its handler and its mark are its function's.
pub fn stack(
    snapshot: &DebugSnapshot,
    selected: usize,
    with_handlers: bool,
    place: impl Fn(&DebugFrame) -> Option<Place>,
) -> String {
    let mut lines = Vec::new();
    let mut pending: Vec<String> = Vec::new();
    let mut marked = false;
    for (index, frame) in snapshot.frames.iter().enumerate() {
        pending.extend(
            frame
                .handlers
                .iter()
                .flat_map(|h| h.operations.iter().cloned()),
        );
        marked |= index == selected;
        let caller = snapshot.frames.get(index + 1);
        if frame.helper && caller.is_some_and(|caller| caller.function == frame.function) {
            continue;
        }
        let mark = if mem::take(&mut marked) { '>' } else { ' ' };
        let at = frame_place(frame, place(frame).as_ref());
        lines.push(format!("{mark}#{index} {at}"));
        if with_handlers && !pending.is_empty() {
            lines.push(format!("      handles {}", pending.join(", ")));
        }
        pending.clear();
    }
    lines.join("\n")
}

/// What `:frame N` prints: the frame and its values.
#[must_use]
pub fn frame_report(index: usize, frame: &DebugFrame, place: Option<&Place>) -> String {
    let mut lines = vec![format!("#{index} {}", frame_place(frame, place))];
    lines.extend(frame.locals.iter().map(|v| format!("  {}", v.describe())));
    lines.join("\n")
}

/// What `:locals` prints.
#[must_use]
pub fn locals(frame: &DebugFrame) -> String {
    if frame.locals.is_empty() {
        return "no named values".to_owned();
    }
    let lines: Vec<String> = frame.locals.iter().map(DebugValue::describe).collect();
    lines.join("\n")
}

fn is_identifier(name: &str) -> bool {
    name.starts_with(|c: char| c.is_lowercase() || c == '_')
        && name.chars().all(|c| c.is_alphanumeric() || c == '_')
}

/// A phrase at a stop as the function a REPL checks: its parameter is the
/// frame's values, read-only, which the VM applies it to copies of. Returns
/// the source and the names of the values, in order. With `annotate`, the
/// parameter is annotated when every value's type is known; otherwise its
/// types are inferred.
/// Returns `(prefix, suffix, local_names)` wrapping an expression in a function
/// whose parameters are the frame's read-only values, in order. With
/// `annotate`, the parameter is annotated when every value's type is known;
/// otherwise its types are inferred.
#[must_use]
pub fn frame_wrapper(frame: &DebugFrame, annotate: bool) -> (String, String, Vec<String>) {
    let values: Vec<_> = (frame.locals.iter())
        .filter(|v| is_identifier(&v.name))
        .collect();
    let names: Vec<String> = values.iter().map(|v| v.name.clone()).collect();
    let types: Option<Vec<String>> = (values.iter())
        .map(|v| v.ty.as_deref().filter(|_| annotate).map(show_type))
        .collect();
    let parameter = match (names.as_slice(), types) {
        ([], _) => "()".to_owned(),
        ([name], Some(types)) => format!("({name} : {})", types.join("")),
        ([name], None) => format!("({name})"),
        (many, Some(types)) => format!("(({}) : ({}))", many.join(", "), types.join(", ")),
        (many, None) => format!("(({}))", many.join(", ")),
    };
    (format!("fun {parameter} -> ("), ")".to_owned(), names)
}

#[must_use]
pub fn frame_function(frame: &DebugFrame, input: &str, annotate: bool) -> (String, Vec<String>) {
    let (prefix, suffix, names) = frame_wrapper(frame, annotate);
    (format!("{prefix}{input}{suffix}"), names)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::debug::DebugHandler;

    fn value(name: &str, ty: Option<&str>, value: &str) -> DebugValue {
        DebugValue {
            name: name.to_owned(),
            ty: ty.map(str::to_owned),
            value: value.to_owned(),
        }
    }

    fn frame(function: &str, helper: bool, locals: Vec<DebugValue>) -> DebugFrame {
        DebugFrame {
            function: function.to_owned(),
            next_pc: 0,
            span: None,
            helper,
            locals,
            handlers: Vec::new(),
            result: None,
        }
    }

    #[test]
    fn a_frame_phrase_is_annotated_only_when_every_type_is_known() {
        let typed = frame(
            "Main.f",
            false,
            vec![
                value("n", Some("Prelude.Int"), "3"),
                value("acc", Some("Prelude.Int"), "0"),
            ],
        );
        assert_eq!(
            frame_function(&typed, "n + acc", true),
            (
                "fun ((n, acc) : (Int, Int)) -> (n + acc)".to_owned(),
                vec!["n".to_owned(), "acc".to_owned()]
            )
        );
        let untyped = frame(
            "Main.f",
            false,
            vec![value("n", None, "3"), value("$t", None, "1")],
        );
        assert_eq!(frame_function(&untyped, "n", true).0, "fun (n) -> (n)");
        assert_eq!(
            frame_function(&typed, "n", false).0,
            "fun ((n, acc)) -> (n)"
        );
        assert_eq!(
            frame_function(&frame("Main.f", false, vec![]), "1", true).0,
            "fun () -> (1)"
        );
    }

    #[test]
    fn a_helper_frame_lends_its_handler_to_its_function() {
        let mut inner = frame("Main.run", true, vec![]);
        inner.handlers.push(DebugHandler {
            operations: vec!["Main.Ask.ask".to_owned()],
        });
        let snapshot = DebugSnapshot {
            frames: vec![
                frame("Main.check", false, vec![]),
                inner,
                frame("Main.run", false, vec![]),
            ],
            ..DebugSnapshot::default()
        };
        let place =
            |f: &DebugFrame| (f.function == "Main.check").then(|| ("<repl:1>".to_owned(), 2));
        assert_eq!(
            stack(&snapshot, 0, true, place),
            ">#0 Main.check (<repl:1>:2)\n #2 Main.run\n      handles Main.Ask.ask"
        );
        assert_eq!(handler_chain(&snapshot), vec!["Main.Ask.ask".to_owned()]);
        assert_eq!(
            stack(&snapshot, 1, false, |_| None),
            " #0 Main.check\n>#2 Main.run"
        );
        let left = DebugSnapshot {
            frames: vec![
                frame("Effect.sleep", true, vec![]),
                frame("Main.run", false, vec![]),
            ],
            ..DebugSnapshot::default()
        };
        assert_eq!(
            stack(&left, 0, false, |_| None),
            ">#0 Effect.sleep\n #1 Main.run"
        );
    }
}
