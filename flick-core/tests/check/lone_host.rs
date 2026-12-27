//! Standalone fixture host that supplies the external package `ui` or
//! `machine` to a file that needs it.

use std::io;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use flick_core::diagnostics::Diagnostic;
use flick_core::implicit_packages::IMPLICIT_PACKAGES;
use flick_core::plugin::Expander;
use flick_core::project::{self, Host};
use flick_core::source::{FileId, SourceMap};
use flick_core::syntax::{self, cst::Node, kind::SyntaxKind};

use super::projects::FixtureHost;

/// The diagnostics of checking the file at `path` on its own. Checkout
/// fixtures under `tests/check/{pass,fail}/` explicitly select all official
/// packages; genuine manifest-less runs see only Prelude + `std`.
pub(super) fn lone(sources: &mut SourceMap, path: &Path, file: FileId) -> Vec<Diagnostic> {
    struct LoneHost {
        inner: FixtureHost,
        /// The external package the file uses.
        package: Option<&'static str>,
    }
    impl Host for LoneHost {
        fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
            self.inner.read(path)
        }
        fn display(&self, path: &Path) -> String {
            self.inner.display(path)
        }
        fn packages(&self) -> Option<&'static [&'static str]> {
            Some(IMPLICIT_PACKAGES)
        }
        fn plugin(
            &self,
            package: &str,
            component: Option<&Path>,
        ) -> Result<Arc<dyn Expander>, String> {
            self.inner.plugin(package, component)
        }
        fn plugin_candidates(&self) -> Vec<(String, Option<PathBuf>)> {
            (self.package.iter())
                .map(|name| ((*name).to_owned(), None))
                .collect()
        }
        fn virtual_package_sources(&self) -> Vec<(String, PathBuf)> {
            let packages = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages");
            (self.package.iter())
                .map(|name| ((*name).to_owned(), packages.join(name).join("src")))
                .collect()
        }
        fn virtual_package_trusted(&self, package: &str) -> bool {
            self.package == Some(package)
        }
        fn std_override(&self) -> Option<PathBuf> {
            self.inner.std_override()
        }
    }
    let text = &sources.get(file).text;
    let needs_ui = text.contains("import Ui")
        || text.contains("import Atom")
        || text.contains("import Action")
        || text.contains("component ")
        || text.contains("ui {")
        || path.to_string_lossy().contains("/ui/");
    let package = if needs_ui {
        Some("ui")
    } else {
        text.contains("import Machine").then_some("machine")
    };
    let tree = syntax::parse(text, file).tree;
    if package.is_none() && !has_blocks(&tree) {
        return flick_core::check_with_packages(sources, file, IMPLICIT_PACKAGES);
    }
    let host = LoneHost {
        inner: FixtureHost {
            root: path.parent().unwrap_or(path).to_path_buf(),
        },
        package,
    };
    project::check(&host, sources, None, &[path.to_path_buf()])
}

fn has_blocks(node: &Node) -> bool {
    matches!(node.kind, SyntaxKind::PluginExpr | SyntaxKind::PluginDecl)
        || node.nodes().any(has_blocks)
}
