//! A REPL's debugger commands, parsed apart from any engine so the
//! terminal and the browser REPL, and a later editor protocol, read the
//! same ones.

use serde::{Deserialize, Serialize};

/// Where `:break` stops.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum BreakTarget {
    /// `:break Module.fn`, or a function in scope by its name.
    Function(String),
    /// `:break file.fl:42`.
    Line { file: String, line: u32 },
    /// `:break op Effect.op`.
    Operation { effect: String, op: String },
    /// `:break error`: any raised typed error or defect.
    Error,
    /// `:break machine Shop.Upload`, each step of the `machine` block of a
    /// module, or with `refused` at the end only those it refuses.
    Machine { module: String, refused: bool },
}

/// How a paused phrase goes on.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Resume {
    Continue,
    /// `:step`, into calls.
    Step,
    /// `:next`, over calls.
    Next,
    /// `:finish`, out of the function.
    Finish,
}

/// One debugger command; an engine without a debugger refuses it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum DebugCommand {
    Break(BreakTarget),
    Breaks,
    Delete(u32),
    Resume(Resume),
    /// Stops the program an attached REPL controls where it is.
    Pause,
    Stack {
        handlers: bool,
    },
    Frame(usize),
    Locals,
    Abort,
}

/// The message an engine without a debugger answers with.
pub const NEEDS_VM: &str = "debugging needs :backend vm";

/// Parses `cmd rest` as a debugger command; `None` when `cmd` is another one.
pub fn parse(cmd: &str, rest: &str) -> Option<Result<DebugCommand, String>> {
    let rest = rest.trim();
    let none = |command: DebugCommand| {
        if rest.is_empty() {
            Ok(command)
        } else {
            Err(format!("usage: {cmd}"))
        }
    };
    Some(match cmd {
        ":break" => parse_target(rest).map(DebugCommand::Break),
        ":breaks" => none(DebugCommand::Breaks),
        ":delete" => (rest.parse().map(DebugCommand::Delete))
            .map_err(|_| "usage: :delete <breakpoint>".to_owned()),
        ":continue" => none(DebugCommand::Resume(Resume::Continue)),
        ":step" => none(DebugCommand::Resume(Resume::Step)),
        ":next" => none(DebugCommand::Resume(Resume::Next)),
        ":finish" => none(DebugCommand::Resume(Resume::Finish)),
        ":pause" => none(DebugCommand::Pause),
        ":stack" => match rest {
            "" => Ok(DebugCommand::Stack { handlers: false }),
            "--handlers" => Ok(DebugCommand::Stack { handlers: true }),
            _ => Err("usage: :stack [--handlers]".to_owned()),
        },
        ":frame" => {
            (rest.parse().map(DebugCommand::Frame)).map_err(|_| "usage: :frame <n>".to_owned())
        }
        ":locals" => none(DebugCommand::Locals),
        ":abort" => none(DebugCommand::Abort),
        _ => return None,
    })
}

fn parse_target(rest: &str) -> Result<BreakTarget, String> {
    const USAGE: &str = "usage: :break <Module.fn> | :break <file.fl>:<line> | :break op <Effect.op> | :break machine <Module> [refused] | :break error";
    if rest == "error" {
        return Ok(BreakTarget::Error);
    }
    if let Some(operation) = rest
        .strip_prefix("op")
        .and_then(|tail| tail.strip_prefix(char::is_whitespace))
    {
        let operation = operation.trim();
        let (effect, op) = operation.rsplit_once('.').ok_or(USAGE)?;
        if effect.is_empty()
            || op.is_empty()
            || effect.contains(char::is_whitespace)
            || op.contains(char::is_whitespace)
            || effect.split('.').any(str::is_empty)
        {
            return Err(USAGE.to_owned());
        }
        return Ok(BreakTarget::Operation {
            effect: effect.to_owned(),
            op: op.to_owned(),
        });
    }
    if let Some(machine) = rest
        .strip_prefix("machine")
        .filter(|tail| tail.starts_with(char::is_whitespace))
    {
        let words: Vec<&str> = machine.split_whitespace().collect();
        let (module, refused) = match words.as_slice() {
            [module] => (*module, false),
            [module, "refused"] => (*module, true),
            _ => return Err(USAGE.to_owned()),
        };
        return Ok(BreakTarget::Machine {
            module: module.to_owned(),
            refused,
        });
    }
    if let Some((file, line)) = rest.rsplit_once(':') {
        let line: u32 = line.parse().map_err(|_| USAGE)?;
        if file.is_empty() || line == 0 {
            return Err(USAGE.to_owned());
        }
        return Ok(BreakTarget::Line {
            file: file.to_owned(),
            line,
        });
    }
    if rest.is_empty() || rest.contains(char::is_whitespace) {
        return Err(USAGE.to_owned());
    }
    Ok(BreakTarget::Function(rest.to_owned()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_every_debugger_command() {
        let parsed = |input: &str| {
            let (cmd, rest) = input.split_once(' ').unwrap_or((input, ""));
            parse(cmd, rest).expect("a debugger command")
        };
        assert_eq!(
            parsed(":break fact"),
            Ok(DebugCommand::Break(BreakTarget::Function(
                "fact".to_owned()
            )))
        );
        assert_eq!(
            parsed(":break src/Main.fl:42"),
            Ok(DebugCommand::Break(BreakTarget::Line {
                file: "src/Main.fl".to_owned(),
                line: 42
            }))
        );
        assert_eq!(
            parsed(":break op Host.Console.stdout_line"),
            Ok(DebugCommand::Break(BreakTarget::Operation {
                effect: "Host.Console".to_owned(),
                op: "stdout_line".to_owned()
            }))
        );
        assert_eq!(
            parsed(":break error"),
            Ok(DebugCommand::Break(BreakTarget::Error))
        );
        for (input, refused) in [
            (":break machine Shop.Upload", false),
            (":break machine  Shop.Upload  refused", true),
        ] {
            let module = "Shop.Upload".to_owned();
            assert_eq!(
                parsed(input),
                Ok(DebugCommand::Break(BreakTarget::Machine {
                    module,
                    refused
                }))
            );
        }
        assert_eq!(
            parsed(":break machine"),
            Ok(DebugCommand::Break(BreakTarget::Function(
                "machine".to_owned()
            ))),
            "a function may have the name"
        );
        assert_eq!(parsed(":delete 2"), Ok(DebugCommand::Delete(2)));
        assert_eq!(
            parsed(":stack --handlers"),
            Ok(DebugCommand::Stack { handlers: true })
        );
        assert_eq!(parsed(":finish"), Ok(DebugCommand::Resume(Resume::Finish)));
        assert_eq!(parsed(":pause"), Ok(DebugCommand::Pause));
        assert!(parsed(":frame x").is_err());
        assert!(parsed(":break").is_err());
        assert!(parse(":type", "x").is_none());
    }

    #[test]
    fn rejects_malformed_operation_and_line_break_targets() {
        let parsed = |input: &str| {
            let (cmd, rest) = input.split_once(' ').unwrap_or((input, ""));
            parse(cmd, rest).expect("a debugger command")
        };
        for bad in [
            ":break op .foo",
            ":break op Foo.",
            ":break op .",
            ":break op A..b",
            ":break op .A.b",
            ":break op Foo bar.baz",
            ":break op Foo.bar baz",
            ":break :10",
            ":break foo.fl:0",
            ":break foo.fl:abc",
            ":break machine Shop.Upload accepted",
            ":break machine Shop.Upload refused now",
        ] {
            assert!(parsed(bad).is_err(), "expected `{bad}` to be rejected");
        }
    }
}
