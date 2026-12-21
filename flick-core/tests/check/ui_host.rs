//! Standalone fixture host that supplies the external `ui` package when needed.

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
        with_ui: bool,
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
            if self.with_ui {
                vec![("ui".to_owned(), None)]
            } else {
                Vec::new()
            }
        }
        fn virtual_package_sources(&self) -> Vec<(String, PathBuf)> {
            if self.with_ui {
                vec![(
                    "ui".to_owned(),
                    Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/ui/src"),
                )]
            } else {
                Vec::new()
            }
        }
        fn virtual_package_trusted(&self, package: &str) -> bool {
            self.with_ui && package == "ui"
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
    let tree = syntax::parse(text, file).tree;
    if !needs_ui && !has_blocks(&tree) {
        return flick_core::check_with_packages(sources, file, IMPLICIT_PACKAGES);
    }
    let host = LoneHost {
        inner: FixtureHost {
            root: path.parent().unwrap_or(path).to_path_buf(),
        },
        with_ui: needs_ui,
    };
    project::check(&host, sources, None, &[path.to_path_buf()])
}

fn has_blocks(node: &Node) -> bool {
    matches!(node.kind, SyntaxKind::PluginExpr | SyntaxKind::PluginDecl)
        || node.nodes().any(has_blocks)
}
