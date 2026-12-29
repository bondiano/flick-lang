//! Arguments of `flick agent`.

use clap::{Args, Subcommand};

#[derive(Args)]
pub struct AgentArguments {
    /// Print one JSON value on stdout, errors included, instead of text.
    #[arg(long, global = true)]
    pub json: bool,

    #[command(subcommand)]
    pub query: AgentQuery,
}

#[derive(Subcommand)]
pub enum AgentQuery {
    /// Show the types, signatures, effects and direct dependencies of a
    /// module or of one of its declarations, without their bodies.
    Context(ContextArguments),
    /// Create or refresh the Flick section in the project's `AGENTS.md`; at
    /// or below the root of a workspace, in the one at that root.
    Init(AgentInitArguments),
    /// Apply the safe fixes of `flick check --fix` to one file and check it
    /// again: all of them, or none when they bring a new error.
    Fix(FixArguments),
}

#[derive(Args)]
pub struct ContextArguments {
    /// A `.fl` file, or a module of the project: `App.Checkout`, or
    /// `Checkout` when no other module ends so.
    pub target: String,

    /// Show only this declaration and what it uses.
    #[arg(long, value_name = "NAME")]
    pub symbol: Option<String>,

    /// How many steps of dependencies to describe [default: 1 with
    /// `--symbol`, else 0].
    #[arg(long, value_name = "N")]
    pub depth: Option<usize>,

    /// The longest list of dependencies to show.
    #[arg(long, value_name = "N", default_value_t = 40)]
    pub limit: usize,
}

#[derive(Args)]
pub struct AgentInitArguments {
    /// Print the files and the changes as unified diffs; write nothing.
    #[arg(long)]
    pub dry_run: bool,

    /// Also set Claude Code up beside that file: the server of `flick mcp` in
    /// `.mcp.json` and a hook in `.claude/settings.json` that applies the safe
    /// fixes after an edit.
    #[arg(long)]
    pub claude: bool,
}

#[derive(Args)]
pub struct FixArguments {
    /// A `.fl` file of the project.
    #[arg(value_name = "FILE", required_unless_present = "hook")]
    pub path: Option<String>,

    /// Print the changes as a unified diff; write nothing.
    #[arg(long)]
    pub preview: bool,

    /// Read the file from the JSON a Claude Code hook gets on stdin, and
    /// answer in its form.
    #[arg(long, conflicts_with_all = ["path", "preview"])]
    pub hook: bool,
}

impl AgentQuery {
    /// The name of the subcommand.
    pub fn name(&self) -> &'static str {
        match self {
            Self::Context(_) => "context",
            Self::Init(_) => "init",
            Self::Fix(_) => "fix",
        }
    }
}
