//! The plan of one definition at a time, which is the same whatever copies of
//! functions its module has beside it.

use std::collections::BTreeMap;

use flick_ir::{Expr, Module, OwnershipSummary, Retention};

use super::{Analyzer, Env};
use crate::ownership::summary::compute_module_summaries;
use crate::ownership::{ModuleOwnershipPlan, foreign_retentions, non_duplicable_params};

/// What the analysis of a definition takes from its module.
pub struct ModuleOwnership<'m> {
    module: &'m str,
    foreigns: BTreeMap<(&'m str, &'m str), Option<Retention>>,
    non_duplicable: BTreeMap<String, Vec<bool>>,
    summaries: BTreeMap<String, OwnershipSummary>,
}

impl<'m> ModuleOwnership<'m> {
    /// `imported` gives the summaries of the values of other modules.
    pub fn of(
        module: &'m Module,
        imported: &dyn Fn(&str, &str) -> Option<OwnershipSummary>,
    ) -> Self {
        let non_duplicable = non_duplicable_params(module);
        Self {
            module: &module.name,
            foreigns: foreign_retentions(module),
            summaries: compute_module_summaries(module, imported, &non_duplicable),
            non_duplicable,
        }
    }

    /// The plan for `body`, the code of the definition `item` or of a copy of it.
    pub fn plan(
        &self,
        item: &str,
        body: &Expr,
        imported: &dyn Fn(&str, &str) -> Option<OwnershipSummary>,
    ) -> ModuleOwnershipPlan {
        let mut plan = ModuleOwnershipPlan::empty();
        let mut analyzer = Analyzer {
            module: self.module,
            item_name: item,
            imported,
            foreigns: &self.foreigns,
            summaries: &self.summaries,
            next_alloc: 1,
            plan: &mut plan,
        };
        let non_duplicable = self.non_duplicable.get(item);
        analyzer.analyze_item(body, non_duplicable, &mut Env::default());
        plan
    }
}
