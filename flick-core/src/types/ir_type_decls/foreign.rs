//! Foreign schemes needed even when preflight skips full IR type lowering.

use std::iter;

use crate::iface::Namespace;
use crate::syntax::cst::{Node, foreign_group_entries, foreign_specializations};
use crate::syntax::kind::SyntaxKind as K;
use crate::types::ir_types::IrTypeLower;
use crate::types::options::ModuleLookup;
use crate::types::{Checker, Typing, bindings, toplevel};

impl Checker<'_> {
    /// Lowers only the top-level schemes of `foreign` declarations when full
    /// IR type lowering is skipped (for example during `CachedIr::Untyped`
    /// target preflight), so backends always have `Foreign.ty`.
    pub(in crate::types) fn finish_foreign_ir_types(
        &self,
        typing: &mut Typing,
        ir_lookup: Option<ModuleLookup<'_>>,
    ) {
        let Some(root) = self.root else { return };
        let mut lower = IrTypeLower::with_lookup(self, ir_lookup);
        for decl in root.nodes() {
            if decl.kind == K::ForeignDecl {
                if let Some(name) = toplevel::foreign_name(decl, self.text) {
                    self.lower_foreign_top_scheme(&mut lower, typing, decl, name);
                }
            } else if decl.kind == K::ForeignGroup {
                for entry in foreign_group_entries(decl) {
                    if let Some(name) = toplevel::foreign_name(entry, self.text) {
                        self.lower_foreign_top_scheme(&mut lower, typing, entry, name);
                    }
                }
            } else if decl.kind == K::LetDecl
                && typing
                    .native_overrides
                    .iter()
                    .any(|(r, _)| *r == decl.range())
            {
                if let Some(name) = bindings::let_parts(decl, self.text).name {
                    self.lower_foreign_top_scheme(&mut lower, typing, decl, &name);
                }
            } else if decl.kind == K::RecGroup {
                for member in decl
                    .nodes()
                    .filter(|n| n.kind == K::Members)
                    .flat_map(Node::nodes)
                {
                    if member.kind == K::LetDecl
                        && typing
                            .native_overrides
                            .iter()
                            .any(|(r, _)| *r == member.range())
                        && let Some(name) = bindings::let_parts(member, self.text).name
                    {
                        self.lower_foreign_top_scheme(&mut lower, typing, member, &name);
                    }
                }
            }
        }
    }

    fn lower_foreign_top_scheme(
        &self,
        lower: &mut IrTypeLower<'_, '_>,
        typing: &mut Typing,
        decl: &Node,
        name: &str,
    ) {
        let bindings = iter::once(decl)
            .chain(foreign_specializations(decl, self.text).map(|(attr, _, _)| attr));
        for binding in bindings {
            let name = typing.implementation_name(binding, name);
            let entity = self.env.entity(Namespace::Value, name);
            if let Some(scheme) = self.env.value(&entity)
                && let Some(lowered) = lower.lower_scheme(scheme)
            {
                typing.ir_top_schemes.insert(name.to_owned(), lowered);
            }
        }
    }
}
