//! Arguments of `flick spec`.

use std::path::PathBuf;

use clap::{Args, Subcommand, ValueEnum};

#[derive(Subcommand)]
pub enum SpecCommand {
    /// Say what of the specs and their machines cannot be checked, with its
    /// place. Runs no scenario.
    Check(SpecArguments),
    /// Run the scenarios of the specs.
    Test(SpecArguments),
    /// Search the machines for a state that breaks an `invariant` or a run that
    /// breaks a `temporal` condition.
    Verify(VerifyArguments),
    /// Check what a program recorded of its own run against its machine.
    Trace(TraceArguments),
    /// Check that what `--json` wrote is still so.
    Replay {
        /// The file.
        file: PathBuf,
    },
}

#[derive(Args)]
pub struct SpecArguments {
    /// Specs by name, as `UploadRules`; by default all of the project.
    pub names: Vec<String>,
}

#[derive(Args)]
pub struct VerifyArguments {
    #[command(flatten)]
    pub specs: SpecArguments,
    /// What each condition needs to pass.
    #[arg(long, value_enum, default_value_t = Required::Bounded)]
    pub require: Required,
    /// Print what was found as JSON, for `flick spec replay` and other tools.
    #[arg(long)]
    pub json: bool,
}

#[derive(Args)]
pub struct TraceArguments {
    /// The recorded run, one JSON object a line.
    pub file: PathBuf,
    /// Print what was found as JSON, for `flick spec replay` and other tools.
    #[arg(long)]
    pub json: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum Required {
    /// A search that found nothing within `max_depth` and `event_domain`.
    Bounded,
    /// A search that tried every input in every state.
    Finite,
}
