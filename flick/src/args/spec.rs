//! Arguments of `flick spec`.

use std::path::PathBuf;

use clap::{Args, Subcommand, ValueEnum};
use serde::Deserialize;

#[derive(Subcommand)]
pub enum SpecCommand {
    /// List the code of the machines that cannot be checked, with its place.
    /// Runs no scenario and asks no `invariant`.
    Check(SpecArguments),
    /// Run the scenarios of the specs.
    Test(SpecArguments),
    /// Search the machines for a state that breaks an `invariant` or a run that
    /// breaks a `temporal` condition.
    Verify(VerifyArguments),
    /// Write the specs as modules of TLA+, each with what TLC needs to check it
    /// and a map of the names and numbers in it.
    Export(ExportArguments),
    /// Check what a program recorded of its own run against its machine.
    Trace(TraceArguments),
    /// Check that what `--json` wrote is still so, and that it is enough for
    /// each condition to pass.
    Replay {
        /// The file.
        file: PathBuf,
        #[command(flatten)]
        needs: NeedArguments,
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
    #[command(flatten)]
    pub needs: NeedArguments,
    /// Print what was found as JSON, for `flick spec replay` and other tools.
    #[arg(long)]
    pub json: bool,
    #[command(flatten)]
    pub checker: CheckerArguments,
}

#[derive(Args)]
pub struct CheckerArguments {
    /// What answers whether a condition holds: a search of Flick, a proof by
    /// its prover for runs of any length and all values, or TLC, a program for
    /// Java that Flick neither has nor installs.
    #[arg(long, value_enum, default_value_t = Backend::Flick)]
    pub backend: Backend,
    /// The `tla2tools.jar` of TLC 1.8.0. By default the file that `FLICK_TLC`
    /// names.
    #[arg(long, value_name = "FILE")]
    pub tlc: Option<PathBuf>,
    /// How many seconds TLC has for each condition, 300 when not said.
    #[arg(long, value_name = "SECONDS")]
    pub timeout: Option<u64>,
    /// Keep the modules, what TLC said and the runs it found in this directory.
    #[arg(long, value_name = "DIR")]
    pub out: Option<PathBuf>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub enum Backend {
    Flick,
    Proof,
    Tlc,
}

#[derive(Args)]
pub struct NeedArguments {
    /// What each condition needs to pass, `bounded` when not said.
    #[arg(long, value_enum)]
    pub require: Option<Required>,
    /// A TOML file with a table for each spec, which says what the conditions
    /// it names need: `resolution = "finite"`. All of them have to be checked.
    #[arg(long, value_name = "FILE")]
    pub policy: Option<PathBuf>,
}

#[derive(Args)]
pub struct ExportArguments {
    #[command(flatten)]
    pub specs: SpecArguments,
    /// The directory for the files.
    #[arg(long, value_name = "DIR")]
    pub out: PathBuf,
    /// Write the rules of the program in place of the states that it reaches:
    /// TLC finds these itself.
    #[arg(long)]
    pub symbolic: bool,
}

#[derive(Args)]
pub struct TraceArguments {
    /// The recorded run, one JSON object a line.
    pub file: PathBuf,
    /// Print what was found as JSON, for `flick spec replay` and other tools.
    #[arg(long)]
    pub json: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Deserialize, ValueEnum)]
#[serde(rename_all = "kebab-case")]
pub enum Required {
    /// A search that found nothing within `max_depth` and `event_domain`.
    Bounded,
    /// A search that tried every input in every state.
    Finite,
}
