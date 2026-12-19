//! The project's test files as each accepted revision pins them, so `:test`
//! runs what the revision accepted even after the files change on disk.

use std::path::{Path, PathBuf};

use super::Session;
use crate::diagnostics::Diagnostic;
use crate::project::{Compilation, Host, ModuleCache, TargetOverride, normalize};

impl Session {
    /// Sets where the host found the project's test files. The next accepted
    /// revision pins their text.
    pub fn set_test_roots(&mut self, roots: &[PathBuf]) {
        self.test_roots = roots.iter().map(|p| normalize(p)).collect();
    }

    /// The test files of the accepted revision.
    #[must_use]
    pub fn accepted_tests(&self) -> &[PathBuf] {
        &self.accepted_tests
    }

    /// Pins the text of the test files as the revision being accepted has it.
    pub(super) fn pin_tests(&mut self) {
        let mut accepted = Vec::with_capacity(self.test_roots.len());
        for path in &self.test_roots {
            if let Some(text) = self.read_on_disk(path) {
                self.pinned_modules.insert(path.clone(), text);
                accepted.push(path.clone());
            }
        }
        self.accepted_tests = accepted;
    }

    /// The test files that differ on disk from the accepted revision: changed,
    /// added or removed, as the host shows them.
    #[must_use]
    pub fn changed_tests(&self) -> Vec<String> {
        let host = self.session_host();
        let paths = self.changed_test_paths();
        paths.iter().map(|path| host.display(path)).collect()
    }

    pub(super) fn changed_test_paths(&self) -> Vec<PathBuf> {
        let changed = self.test_roots.iter().filter(|path| {
            !self.accepted_tests.contains(path)
                || self.read_on_disk(path).as_ref() != self.pinned_modules.get(*path)
        });
        let removed = (self.accepted_tests.iter()).filter(|path| !self.test_roots.contains(path));
        changed.chain(removed).cloned().collect()
    }

    /// Whether a project source or test file reads otherwise on disk than the
    /// accepted revision has it.
    #[must_use]
    pub fn accepted_sources_changed(&self) -> bool {
        let sources = self
            .project_roots
            .iter()
            .filter(|path| self.read_on_disk(path).as_ref() != self.pinned_modules.get(*path));
        sources.count() > 0 || !self.changed_tests().is_empty()
    }

    /// Compiles the project and its test files, each as the accepted revision
    /// has it, for `target`. Nothing is committed and the session's module
    /// cache is left alone.
    pub fn compile_accepted_tests(
        &mut self,
        target: &TargetOverride,
    ) -> (Vec<Diagnostic>, Compilation) {
        let mut roots = self.project_roots.clone();
        for test in &self.accepted_tests {
            if !roots.contains(test) {
                roots.push(test.clone());
            }
        }
        let mut cache = ModuleCache::default();
        self.compile_roots_with(&roots, Some(target), &mut cache, true, None)
    }

    fn read_on_disk(&self, path: &Path) -> Option<String> {
        let bytes = self.session_host().read(path).ok()?;
        String::from_utf8(bytes).ok()
    }
}
