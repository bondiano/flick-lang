//! Explicit imports that contribute completions to the current scope.

use super::{Completion, CompletionKind, IMPORTED, Ide, MISFIT, completion, exposed, item, tree};
use crate::iface::Namespace;
use crate::project::Analyzed;
use crate::resolve::import_entries;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Type;

impl Ide<'_> {
    /// Add each imported name to the scope, keeping a qualifier that
    /// shares its name with a type as a separate, lower-ranked option.
    pub(super) fn explicit_completions(
        &self,
        m: &Analyzed,
        offset: u32,
        mut add: impl FnMut(Completion, Option<&Type>),
    ) -> Vec<Completion> {
        let text = self.text(m.file);
        let in_type = tree::path_to(&m.tree, offset)
            .last()
            .is_some_and(|node| node.kind == K::NameType);
        let mut qualifiers = Vec::new();
        for import in m.tree.nodes().filter(|n| n.kind == K::ImportDecl) {
            for entry in import_entries(import, text) {
                let Some(interface) = self.completion_interface(&entry.module, m) else {
                    continue;
                };
                // `import Conduit.Server.Session as Auth` is `Auth` here;
                // `import Conduit.Server.{Accounts}` binds `Accounts`.
                let name = entry
                    .alias
                    .as_deref()
                    .unwrap_or_else(|| entry.module.rsplit('.').next().unwrap_or(&entry.module));
                // Keep the qualifier available for `NonEmpty.` without
                // hiding the type or the edit that exposes it.
                let module = item(name, CompletionKind::Module, None);
                if in_type && interface.find(Namespace::Type, name).is_some() {
                    qualifiers.push(Completion {
                        sort: IMPORTED + MISFIT,
                        ..module
                    });
                } else {
                    add(module, None);
                }
                // the modules it exposes as `module M`, reached as `M` here too
                for path in &interface.qualifiers {
                    add(item(path, CompletionKind::Module, None), None);
                }
                for e in exposed(entry.owner(), interface, text) {
                    add(completion(e), e.scheme.as_ref());
                }
            }
        }
        qualifiers
    }
}
