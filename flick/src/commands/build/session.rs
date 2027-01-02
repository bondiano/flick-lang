//! Session-mode entry points for [`BuildCommand`] (#2553).

use std::cell::RefCell;
use std::rc::Rc;

use flick_core::project::ModuleCache;

use super::BuildCommand;
use super::settings::stale_inputs;
#[cfg(feature = "wasm-backends")]
use crate::backends;
use crate::command::Outcome;
use crate::sources::FsHost;

impl BuildCommand {
    /// Attaches a session-owned [`ModuleCache`] reused across builds of the
    /// same project on disk.
    #[must_use]
    pub(crate) fn with_modules(mut self, modules: Rc<RefCell<ModuleCache>>) -> Self {
        self.modules = Some(modules);
        self
    }

    /// Runs this build against an explicit [`FsHost`] (used by the bounded
    /// local compiler session so concurrent clients keep separate working dirs).
    pub(crate) fn run_in(&self, host: &FsHost) -> Outcome {
        let run = || {
            let outcome = self.build_from(host);
            if !outcome.diagnostics.is_empty() && !host.inputs_current() {
                return self.stale(&stale_inputs());
            }
            outcome
        };
        #[cfg(feature = "wasm-backends")]
        let outcome = backends::packages::remembering_contents(run);
        #[cfg(not(feature = "wasm-backends"))]
        let outcome = run();
        self.print_memory();
        outcome
    }
}
