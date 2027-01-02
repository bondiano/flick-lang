//! What is known of who owns the records that a definition updates.

use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};

use flick_backend_support::ownership::{ModuleOwnership, ModuleOwnershipPlan, source_of};
use flick_ir::{Exports, ExprKind, Item, ItemKind, OwnershipSummary};

use super::{Part, Place, Project, Read};
use crate::ir::Module;
use crate::ir::memory::Name;

/// What a module tells of its values, with what was read of others for that.
pub(super) struct Summarized<'a> {
    ownership: ModuleOwnership<'a>,
    reads: BTreeSet<Read>,
}

/// The exports of the modules of a program.
pub(super) struct Exported<'a> {
    project: &'a dyn Project,
    library: HashMap<&'a str, &'a Exports>,
}

impl<'a> Exported<'a> {
    pub(super) fn new(project: &'a dyn Project, library: &[&'a Module]) -> Self {
        let library = library.iter().map(|m| (m.name.as_str(), &m.exports));
        Self {
            project,
            library: library.collect(),
        }
    }

    /// Whether `module` is one of the project.
    pub(super) fn has(&self, module: &str) -> bool {
        self.project.has(module)
    }

    fn summary(
        &self,
        module: &str,
        name: &str,
        reads: &RefCell<BTreeSet<Read>>,
    ) -> Option<OwnershipSummary> {
        let name = source_of(name);
        let exports = match self.project.code(module) {
            Some(code) => {
                reads.borrow_mut().insert(Read {
                    module: module.to_owned(),
                    name: name.to_owned(),
                    of: Part::Ownership,
                });
                code.exports()
            }
            None => self.library.get(module)?,
        };
        let value = exports.values.iter().find(|value| value.name == name)?;
        value.ownership.clone()
    }
}

impl Place<'_> {
    /// The plan for `item`, which is the definition `source` of the module or
    /// made from it.
    pub(super) fn plan(
        &self,
        source: &Name,
        item: &Item,
        exported: &Exported<'_>,
        reads: &mut BTreeSet<Read>,
    ) -> ModuleOwnershipPlan {
        let updates =
            |kind: &ExprKind| matches!(kind, ExprKind::Update(..) | ExprKind::RecordOverlay(..));
        let ItemKind::Value { body, .. } = &item.kind else {
            return ModuleOwnershipPlan::empty();
        };
        if !body.any_node(&mut |expr| updates(&expr.kind)) {
            return ModuleOwnershipPlan::empty();
        }
        let summarized = self.summarized.get_or_init(|| {
            let reads = RefCell::default();
            let imported = |module: &str, name: &str| exported.summary(module, name, &reads);
            let ownership = ModuleOwnership::of(self.module, &imported);
            let reads = reads.into_inner();
            Summarized { ownership, reads }
        });
        let own = RefCell::new(summarized.reads.clone());
        let imported = |module: &str, name: &str| exported.summary(module, name, &own);
        let plan = (summarized.ownership).plan(&source.name, body, &imported);
        reads.append(&mut own.into_inner());
        plan
    }
}
