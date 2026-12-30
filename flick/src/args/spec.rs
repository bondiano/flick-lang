//! Arguments of `flick spec`.

use clap::{Args, Subcommand, ValueEnum};

#[derive(Subcommand)]
pub enum SpecCommand {
    /// List the code of the machines that cannot be checked, with its place.
    /// Runs no scenario and asks no `invariant`.
    Check(SpecArguments),
    /// Run the scenarios of the specs.
    Test(SpecArguments),
    /// Search the states of the machines for one that breaks an `invariant`.
    Verify(VerifyArguments),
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
    /// What each `invariant` needs to pass.
    #[arg(long, value_enum, default_value_t = Required::Bounded)]
    pub require: Required,
}

#[derive(Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum Required {
    /// A search that found nothing within `max_depth` and `event_domain`.
    Bounded,
    /// A search that tried every input in every state.
    Finite,
}
