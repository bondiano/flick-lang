//! Project-level plugin configuration: `[sql] dialect`, plugin component paths,
//! and `[plugins.<package>] disable` checks on `Loader`.

use std::path::Path;

use super::super::Loader;
use crate::diagnostics::Diagnostic;
#[cfg(feature = "native-project")]
use crate::diagnostics::codes;
use crate::source::Span;

impl Loader<'_> {
    /// `[sql] dialect` of the project, which the plugin linked into the
    /// compiler checks `sql` blocks for; PostgreSQL without a project.
    pub(in crate::project::load) fn sql_dialect(&self) -> &'static str {
        self.project.map_or("", |p| p.config.sql_dialect)
    }

    /// The component of the plugin of the dependency `package`.
    #[cfg_attr(not(feature = "native-project"), allow(clippy::unused_self))]
    pub(in crate::project::load) fn component(&self, package: &str) -> Option<&Path> {
        #[cfg(feature = "native-project")]
        return self.packages.plugin(package);
        #[cfg(not(feature = "native-project"))]
        {
            let _ = package;
            None
        }
    }

    /// `P042` at `at` when the manifest disables `what`, a head or a class, of
    /// the plugin of `package`.
    #[cfg_attr(not(feature = "native-project"), allow(clippy::unused_self))]
    pub(in crate::project::load) fn disabled(
        &self,
        package: &str,
        what: &str,
        at: Span,
    ) -> Option<Diagnostic> {
        #[cfg(not(feature = "native-project"))]
        {
            let _ = (package, what, at);
            None
        }
        #[cfg(feature = "native-project")]
        {
            let grants = self.project?.config.plugins.get(package)?;
            if !grants.disable.iter().any(|d| d == what) {
                return None;
            }
            let message = format!("the manifest disables `{what}` of the plugin of `{package}`");
            let d = Diagnostic::error(codes::P042, message, at);
            Some(match grants.span {
                Some(span) => d.with_related(span, "disabled here"),
                None => d,
            })
        }
    }
}
