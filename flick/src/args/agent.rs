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

impl AgentQuery {
    /// The name of the subcommand.
    pub fn name(&self) -> &'static str {
        match self {
            Self::Context(_) => "context",
        }
    }
}
