//! Arguments of `flick spec`.

use clap::{Args, Subcommand};

#[derive(Subcommand)]
pub enum SpecCommand {
    /// Say what of the specs and their machines cannot be checked, with its
    /// place. Runs no scenario.
    Check(SpecArguments),
    /// Run the scenarios of the specs.
    Test(SpecArguments),
}

#[derive(Args)]
pub struct SpecArguments {
    /// Specs by name, as `UploadRules`; by default all of the project.
    pub names: Vec<String>,
}
