//! The tools a client sees, what each takes, and a call of one.

use std::panic::{self, AssertUnwindSafe};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, Ordering};

use serde::Deserialize;
use serde_json::{Map, Value, json};
use tracing::debug;

use super::answer::{Found, Question, Refusal};
use super::target::{Paths, invalid};
use crate::lsp::session::{Session, Stop};

pub struct Tool {
    name: &'static str,
    description: &'static str,
    /// The arguments it takes, the first `required` of them always.
    takes: &'static [&'static str],
    required: usize,
}

const TOOLS: [Tool; 13] = [
    Tool {
        name: "flick_hover",
        description: "The type, effects and documentation of a name or expression.",
        takes: &["path", "line", "column", "symbol"],
        required: 0,
    },
    Tool {
        name: "flick_signature",
        description: "The signature of a declaration, or of the function called at a position with the argument being written there.",
        takes: &["path", "line", "column", "symbol"],
        required: 0,
    },
    Tool {
        name: "flick_definition",
        description: "Where a name is declared, in any module.",
        takes: &["path", "line", "column", "symbol"],
        required: 0,
    },
    Tool {
        name: "flick_references",
        description: "Every use of a name in the project and the rest of its workspace, the declaration included.",
        takes: &["path", "line", "column", "symbol", "limit"],
        required: 0,
    },
    Tool {
        name: "flick_symbols",
        description: "The declarations of the file `path`, or those of the whole project whose names have the letters of `query` in order.",
        takes: &["path", "query", "limit"],
        required: 0,
    },
    Tool {
        name: "flick_diagnostics",
        description: "The errors and warnings of the file `path`, or of the whole project without it, as `flick check` reports them. Errors come first.",
        takes: &["path", "limit"],
        required: 0,
    },
    Tool {
        name: "flick_code_actions",
        description: "The fixes and rewrites available at a position or in a range, each with its edits. Applies none of them.",
        takes: &[
            "path",
            "line",
            "column",
            "end-line",
            "end-column",
            "symbol",
            "limit",
        ],
        required: 0,
    },
    Tool {
        name: "flick_context",
        description: "The signatures of the module `path`, or of `symbol` alone, with what each requires and uses, without bodies: what `flick agent --json context` prints.",
        takes: &["path", "symbol", "depth", "limit"],
        required: 0,
    },
    Tool {
        name: "flick_effects",
        description: "The services and typed errors a declaration requires: its declared and inferred rows, for each effect a shortest path of uses that brings it and the signature it conflicts with, what is handled or provided and where, and what is not known. A requirement says what may be used, not how many times or in which order: only a test of the behaviour does.",
        takes: &["path", "line", "column", "symbol", "limit"],
        required: 0,
    },
    Tool {
        name: "flick_dependencies",
        description: "What a declaration uses, directly or in `depth` steps, with the signature of each and the place of its use.",
        takes: &["path", "line", "column", "symbol", "depth", "limit"],
        required: 0,
    },
    Tool {
        name: "flick_impact",
        description: "Who is affected by a change of a declaration, in two lists: `requiring`, the callers whose own requirements contain an effect because of it, and `reaching`, the callers that only reach it. For a service or an error, whoever requires it. Searches the project it is declared in and names the workspace's others. Requirements do not tell how many times or in which order calls happen.",
        takes: &["path", "line", "column", "symbol", "depth", "limit"],
        required: 0,
    },
    Tool {
        name: BUFFER,
        description: "Makes the other tools read `text` instead of the file `path`, to check an edit before writing it. Without `text`, goes back to the file. Lasts for this session and writes nothing to disk.",
        takes: &["path", "text"],
        required: 1,
    },
    Tool {
        name: FIX,
        description: "Applies the safe fixes of `flick check --fix` to the file `path` and checks it again: all of them, or none when they bring a new error. Never edits a signature. Returns the diff and what is left to repair. Fixes the unsaved text of a file that `flick_buffer` holds, and returns it.",
        takes: &["path", "preview", "revision", "hook"],
        required: 1,
    },
];

/// The one tool that changes what the others answer.
pub const BUFFER: &str = "flick_buffer";

/// The one tool that writes a file, listed only when the command allows it.
const FIX: &str = "flick_fix";

fn schema(argument: &str) -> Value {
    let (kind, description) = match argument {
        "path" => ("string", "A file, absolute or from the server's directory."),
        "line" => ("integer", "From 1."),
        "column" => ("integer", "In characters, from 1."),
        "end-line" => ("integer", "The line a range ends on, from 1."),
        "end-column" => ("integer", "The column after a range, from 1."),
        "symbol" => (
            "string",
            "A declaration instead of a position: `App.Orders.total`, or its last parts when no other name ends so. With `path`, one of that file.",
        ),
        "query" => ("string", "Letters of a name; every name without it."),
        "text" => ("string", "The whole unsaved text of the file."),
        "preview" => ("boolean", "Return the same answer and change nothing."),
        "revision" => (
            "string",
            "Fail unless the files are still at this `revision` of an answer about the file.",
        ),
        "hook" => (
            "boolean",
            "Answer as a hook that runs after an edit, not as a tool.",
        ),
        "depth" => (
            "integer",
            "How many steps to follow. Without it, one from a declaration, none from a module, and all of them to its callers.",
        ),
        _ => (
            "integer",
            "The longest list to return, 40 by default; the answer counts the rest.",
        ),
    };
    let mut schema = json!({ "type": kind, "description": description });
    if kind == "integer" {
        schema["minimum"] = usize::from(!["limit", "depth"].contains(&argument)).into();
    }
    schema
}

/// The arguments of every tool.
#[derive(Default, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub struct Arguments {
    pub path: Option<String>,
    pub line: Option<usize>,
    pub column: Option<usize>,
    pub end_line: Option<usize>,
    pub end_column: Option<usize>,
    pub symbol: Option<String>,
    pub query: Option<String>,
    pub text: Option<String>,
    pub limit: Option<usize>,
    pub preview: Option<bool>,
    pub revision: Option<String>,
    pub hook: Option<bool>,
    pub depth: Option<usize>,
}

impl Arguments {
    fn read(tool: &Tool, given: &Value) -> Result<Self, Refusal> {
        let refuse = |message| Err(invalid(format!("`{}` {message}", tool.name)).into());
        let fields = match given {
            Value::Null => return Ok(Self::default()),
            Value::Object(fields) => fields,
            _ => return refuse("takes its arguments as an object".to_owned()),
        };
        if let Some(name) = fields.keys().find(|k| !tool.takes.contains(&k.as_str())) {
            return refuse(format!("takes no `{name}`"));
        }
        // the text of a buffer is not for the message
        Self::deserialize(given).or_else(|why| refuse(format!("cannot read its arguments: {why}")))
    }
}

/// The session of the one client.
pub struct Tools {
    session: Session,
    paths: Paths,
    allow_fix: bool,
}

impl Tools {
    pub fn new(root: PathBuf, cwd: PathBuf, allow_fix: bool) -> Self {
        Self {
            session: Session::new(root.clone()),
            paths: Paths { root, cwd },
            allow_fix,
        }
    }

    /// `tools/list`.
    pub fn list(&self) -> Vec<Value> {
        let tool = |tool: &Tool| {
            let properties: Map<String, Value> = (tool.takes.iter())
                .map(|argument| ((*argument).to_owned(), schema(argument)))
                .collect();
            json!({
                "name": tool.name,
                "description": tool.description,
                "inputSchema": {
                    "type": "object",
                    "properties": properties,
                    "required": tool.takes[..tool.required],
                    "additionalProperties": false,
                },
                "annotations": {
                    "readOnlyHint": ![BUFFER, FIX].contains(&tool.name),
                    "destructiveHint": tool.name == FIX,
                    "idempotentHint": true,
                    "openWorldHint": false,
                },
            })
        };
        let listed = |tool: &&Tool| self.allow_fix || tool.name != FIX;
        TOOLS.iter().filter(listed).map(tool).collect()
    }

    /// The tool `name`, or why there is none.
    pub fn find(&self, name: &str) -> Result<&'static Tool, String> {
        if name == FIX && !self.allow_fix {
            return Err(format!(
                "`{FIX}` changes files: start the server as `flick mcp --stdio --allow-fix`"
            ));
        }
        (TOOLS.iter().find(|tool| tool.name == name)).ok_or_else(|| format!("no tool `{name}`"))
    }

    /// What a client tells its model about the server.
    pub fn instructions(&self) -> String {
        let writes = if self.allow_fix {
            format!("only `{FIX}` writes, and only the file it is given")
        } else {
            "nothing is written".to_owned()
        };
        format!(
            "Answers about the Flick code in `{}` from the compiler's own analysis: types, definitions, references, diagnostics, and which services and errors code requires and why. Files are read again before every answer, and {writes}. Name a declaration with `symbol`, or a position with `path`, `line` and `column`. To check an edit before writing it, give its text to `{BUFFER}`.",
            self.paths.root.display()
        )
    }

    /// The result of `tools/call`; `None` when it was cancelled.
    pub fn call(&mut self, tool: &Tool, given: &Value, cancelled: &AtomicBool) -> Option<Value> {
        let mut question = Question {
            session: &mut self.session,
            paths: &self.paths,
            cancelled,
            read: Vec::new(),
        };
        let answered = question.guarded(|question| {
            let found = question.answer(tool, given);
            question.result(tool.name, found)
        });
        let result = answered.unwrap_or_else(|stop| question.result(tool.name, Err(stop.into())));
        debug!(tool = tool.name, "answered");
        result.filter(|_| !cancelled.load(Ordering::Relaxed))
    }
}

impl Question<'_> {
    /// Runs `answer`, whose panic costs this answer and what the server knew,
    /// not the server.
    fn guarded<T>(&mut self, answer: impl FnOnce(&mut Self) -> T) -> Result<T, Stop> {
        panic::catch_unwind(AssertUnwindSafe(|| answer(self))).map_err(|_| {
            self.session.reset();
            Stop::Panicked
        })
    }

    fn answer(&mut self, tool: &Tool, given: &Value) -> Result<Found, Refusal> {
        let asked = Arguments::read(tool, given)?;
        self.session.sync();
        match tool.name {
            "flick_hover" => self.hover(&asked),
            "flick_signature" => self.signature(&asked),
            "flick_definition" => self.definition(&asked),
            "flick_references" => self.references(&asked),
            "flick_symbols" => self.symbols(&asked),
            "flick_diagnostics" => self.diagnostics(&asked),
            "flick_code_actions" => self.code_actions(&asked),
            "flick_context" => self.context(&asked),
            "flick_effects" => self.effects(&asked),
            "flick_dependencies" => self.dependencies(&asked),
            "flick_impact" => self.impact(&asked),
            FIX => self.fix(&asked),
            _ => self.buffer(&asked),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::env;

    use super::*;

    #[test]
    fn a_panic_is_an_answer() {
        let root = env::temp_dir();
        let mut tools = Tools::new(root.clone(), root, false);
        let mut question = Question {
            session: &mut tools.session,
            paths: &tools.paths,
            cancelled: &AtomicBool::new(false),
            read: Vec::new(),
        };
        let stop = question.guarded(|_| panic!("a defect")).err();
        let refusal = stop.expect("a panic").into();
        let result = question.result("flick_hover", Err(refusal));
        let result = result.expect("a result");
        assert_eq!(result["isError"], true);
        let answer = &result["structuredContent"];
        assert_eq!(answer["outcome"], "internal");
        assert_eq!(answer["diagnostics"][0]["code"], "FLICK-P003");
    }
}
