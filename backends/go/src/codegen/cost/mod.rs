//! Go erased-boundary cost model and per-module code-size reporting.
//!
//! Polymorphic Flick functions compile to Go functions over `flickrt.Value`.
//! Passing a concrete typed Go value (scalar, allocation-free `Option`, closed
//! record struct, or by-value closed ADT) into `flickrt.Value` — or unboxing a
//! `flickrt.Value` result back to a typed Go layout — crosses an erased boundary.
//! [`GoInlineCost`] scores each candidate call against its simplified residual
//! body from the typed IR and approves inlining when boundary cost strictly drops.

mod eval;
mod eval_ops;
mod scope;

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};
use std::fmt;
use std::path::Path;
use std::rc::Rc;

use flick_backend_support::Known;
use flick_backend_support::opt::{
    CostScope, InlineBudget, InlineCost, InlineWorkBudget, ModuleInlineStats, TransientCaps,
};
use flick_backend_support::reach::Key;
use flick_ir::{Expr, Item, ItemKind, Module, Pat};

use super::around::{Around, Whole, lambda};
use super::go_type::{GoType, TypeDecls};
use super::own::Held;
use super::shape::Types;
use super::{Bindings, Output, foreign_pkg, names};

/// Explicit upper bound (in bytes) on emitted Go source growth per Flick module
/// caused by release boundary-cost inlining across the e2e corpus.
pub const GO_MODULE_GROWTH_BUDGET_BYTES: usize = 4_096;

/// Emitted Go byte size and optional optimizer inlining counters for one module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModuleSizeEntry {
    /// Emitted Go file name (`m_<Module>.go`) or Flick module name.
    pub module: String,
    /// Emitted Go source size in bytes.
    pub go_bytes: usize,
    /// Optimizer IR node and boundary-inlining statistics, when recorded.
    pub inline_stats: Option<ModuleInlineStats>,
}

/// Per-module code-size report for a Go build.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModuleSizeReport {
    /// Deterministic per-module size entries sorted by module name.
    pub modules: Vec<ModuleSizeEntry>,
    /// Maximum allowed Go byte growth per module (`GO_MODULE_GROWTH_BUDGET_BYTES`).
    pub max_module_growth_bytes: usize,
}

impl ModuleSizeReport {
    /// Builds a deterministic per-module size report from emitted Go `output`
    /// and per-module release optimizer `stats` (keyed by Flick module name).
    pub fn from_output(
        output: &Output,
        own_modules: &[&Module],
        stats: &BTreeMap<String, ModuleInlineStats>,
    ) -> Self {
        let file_to_module: HashMap<String, &str> = own_modules
            .iter()
            .map(|m| (names::file(&m.name), m.name.as_str()))
            .collect();
        let mut entries: Vec<ModuleSizeEntry> = output
            .files
            .iter()
            .filter(|(path, _)| {
                path.starts_with("m_")
                    && Path::new(path)
                        .extension()
                        .is_some_and(|ext| ext.eq_ignore_ascii_case("go"))
            })
            .map(|(path, src)| {
                let mod_name = file_to_module
                    .get(path)
                    .copied()
                    .map_or_else(|| path.clone(), str::to_owned);
                let inline_stats = stats.get(&mod_name).copied();
                ModuleSizeEntry {
                    module: mod_name,
                    go_bytes: src.len(),
                    inline_stats,
                }
            })
            .collect();
        entries.sort_by(|a, b| a.module.cmp(&b.module));
        Self {
            modules: entries,
            max_module_growth_bytes: GO_MODULE_GROWTH_BUDGET_BYTES,
        }
    }
}

impl fmt::Display for ModuleSizeEntry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {} bytes", self.module, self.go_bytes)?;
        if let Some(stats) = self.inline_stats {
            write!(
                f,
                " (IR {} -> {} nodes, + {}/{} inline growth, {} inlined, {} budget-declined, {} boundary units saved)",
                stats.ir_nodes_before,
                stats.ir_nodes_after,
                stats.inline_node_growth,
                stats.max_module_growth,
                stats.calls_inlined,
                stats.calls_declined_budget,
                stats.boundary_cost_saved,
            )?;
        }
        Ok(())
    }
}

impl fmt::Display for ModuleSizeReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, entry) in self.modules.iter().enumerate() {
            if i > 0 {
                writeln!(f)?;
            }
            write!(f, "{entry}")?;
        }
        Ok(())
    }
}

#[derive(Clone)]
pub(super) struct FuncSig {
    pub dicts: usize,
    pub params: usize,
    pub types: Types,
}

/// Go release inlining cost model derived from typed IR representations.
pub struct GoInlineCost<'a> {
    pub(super) lang: &'a Known<'a>,
    bindings: &'a Bindings,
    pub(super) around: Rc<dyn Around + 'a>,
    pub(super) decls: TypeDecls<'a>,
    signatures: RefCell<HashMap<Key, Option<Rc<FuncSig>>>>,
    /// How the constructors hold their fields, by module, type and name.
    pub(super) held: RefCell<HashMap<(String, String, String), Held>>,
    pub(super) callee_costs: RefCell<HashMap<Key, u32>>,
    budget: InlineBudget,
    work_budget: InlineWorkBudget,
}

impl<'a> GoInlineCost<'a> {
    /// Constructs the Go boundary cost model over `own` and `builtins` modules.
    pub fn new(
        lang: &'a Known<'a>,
        own: &[&'a Module],
        builtins: &[&'a Module],
        bindings: &'a Bindings,
    ) -> Self {
        Self::among(lang, Rc::new(Whole::new(own, builtins)), bindings)
    }

    /// The model of the code of a module in the program `around` it.
    pub(crate) fn among(
        lang: &'a Known<'a>,
        around: Rc<dyn Around + 'a>,
        bindings: &'a Bindings,
    ) -> Self {
        Self {
            lang,
            bindings,
            decls: TypeDecls::among(Rc::clone(&around)),
            around,
            signatures: RefCell::default(),
            held: RefCell::default(),
            callee_costs: RefCell::default(),
            budget: InlineBudget::default(),
            work_budget: InlineWorkBudget::default(),
        }
    }

    /// Overrides the default [`InlineBudget`] (code-size growth limits).
    #[must_use]
    pub fn with_budget(mut self, budget: InlineBudget) -> Self {
        self.budget = budget;
        self
    }

    /// Overrides the default [`InlineWorkBudget`] (speculative trial limits).
    #[must_use]
    pub fn with_work_budget(mut self, work_budget: InlineWorkBudget) -> Self {
        self.work_budget = work_budget;
        self
    }
}

impl GoInlineCost<'_> {
    pub(super) fn signature(&self, module: &str, name: &str) -> Option<Rc<FuncSig>> {
        let key = (module.to_owned(), name.to_owned());
        if let Some(known) = self.signatures.borrow().get(&key) {
            return known.clone();
        }
        let item = self.around.item(module, name);
        let signature = item.and_then(|item| self.signature_of(module, item));
        let signature = signature.map(Rc::new);
        self.signatures.borrow_mut().insert(key, signature.clone());
        signature
    }

    fn signature_of(&self, module: &str, item: &Item) -> Option<FuncSig> {
        let (lang, decls) = (self.lang, &self.decls);
        match &item.kind {
            ItemKind::Value { dicts, .. } => {
                let (params, body) = lambda(item)?;
                let param_types: Vec<Option<GoType>> = params
                    .iter()
                    .map(|p| match p.pat {
                        Pat::Bind(_) | Pat::Record(_) | Pat::Con(_, _) | Pat::Tuple(_) => {
                            GoType::of(lang, decls, p.ty.as_deref())
                        }
                        _ => None,
                    })
                    .collect();
                let result = GoType::of(lang, decls, body.ty.as_deref());
                Some(FuncSig {
                    dicts: dicts.len(),
                    params: params.len(),
                    types: Types::of(result, &param_types),
                })
            }
            ItemKind::Foreign(f) => {
                let params = self.bindings.parameters(module, f);
                if f.dicts == 0 && params == 0 {
                    return None;
                }
                let from_table = self.bindings.types(module, f);
                Some(FuncSig {
                    dicts: f.dicts,
                    params,
                    types: if from_table.any() {
                        from_table
                    } else {
                        foreign_pkg::direct_go_types(lang, decls, f, params)
                    },
                })
            }
            _ => None,
        }
    }
}

impl InlineCost for GoInlineCost<'_> {
    fn specialize_prim_classes(&self) -> bool {
        false
    }
    fn is_enabled(&self) -> bool {
        true
    }

    fn budget(&self) -> InlineBudget {
        self.budget
    }

    fn work_budget(&self) -> InlineWorkBudget {
        self.work_budget
    }

    fn may_save_boundary(&self, call: &Expr, scope: &CostScope<'_>) -> bool {
        self.crosses_erased_at_site(call, scope)
    }

    fn boundary_savings(&self, call: &Expr, inlined: &Expr, scope: &CostScope<'_>) -> u32 {
        self.compute_savings(call, inlined, scope)
    }

    fn transient_caps(&self) -> TransientCaps {
        TransientCaps::ALL_GO
    }
}
