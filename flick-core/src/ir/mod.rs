//! Typed IR: a checked module with everything code generation must not
//! guess made explicit: each application stage and whether it runs through
//! the runtime, the dictionaries of class constraints, lifts of pure
//! functions into runtime positions, what every name refers to, and the
//! source range of every node. Evaluation order is the order of the nodes:
//! children left to right, each application stage after its argument.
//!
//! Built from the syntax tree and the checker's [`Typing`](crate::types::Typing)
//! by [`lower`]; printed for tests by [`print`].

pub(crate) mod builtins;
mod exports;
pub mod identity;
mod lower;
#[cfg(feature = "machines")]
pub mod machine_sim;
mod print;
#[cfg(all(feature = "contracts", feature = "native-project", not(slim)))]
pub mod region;
#[cfg(any(not(slim), feature = "native-project"))]
pub(crate) use flick_backend_support::reach;

#[cfg(not(slim))]
pub use exports::keep_lowered_evidence;
pub use exports::{exports, fill_exports};
pub use flick_ir::{
    Adapter, AdapterArg, Arm, BackendAdapter, BinOp, Binding, Constraint, ConstructorDecl, Copies,
    EnumLit, Exports, Expr, ExprKind, Foreign, ForeignMode, Handled, Handler, IrType, Item,
    ItemKind, JsClass, Label, LangItem, Lit, Module, OWNERSHIP_EVIDENCE_VERSION, OpArm,
    OwnershipCapability, OwnershipEvidence, OwnershipFact, OwnershipSite, OwnershipSummary, Param,
    ParamOwnership, ParamRetention, Pat, Rep, ResultAdapter, ResultOwnership, Shape, Stage, Stmt,
    SubobjectPath, SubobjectStep, TypeDecl, TypeInterner, TypeName, TypeRef, cbor, memory,
    operation_arity, vm_profile,
};
pub use lower::contracts::{CheckedContract, check_contracts};
#[cfg(feature = "contracts")]
pub use lower::contracts::{LoweredContract, Reading, lang_types, lower_contracts};
#[cfg(all(test, feature = "contracts", feature = "native-project"))]
pub(crate) use lower::contracts::{Replayed, replay_tests::lean as replay};
pub use lower::lower;
#[cfg(not(slim))]
pub use lower::lower_with_local_schemes;
pub use lower::native::{
    NativeAlternative, native_alternatives, needs_native_selection, select_native,
};
#[cfg(not(slim))]
pub use lower::proofs::observe_proofs;
pub use lower::proofs::{
    LoweredProof, Proven, Run, check_proofs, laws_of, lower_proofs, replay_certificates,
};
pub(crate) use lower::proofs::{ProofLookup, check_proofs_with_reads};
pub use print::{pat as print_pat, print};

use flick_ir::Namespace as IrNamespace;

use crate::iface::Namespace;
use crate::types::lang::{self, Lang};

/// The built-in roles a backend can observe after type erasure and lowering.
pub fn lang_items() -> Vec<LangItem> {
    let table = lang::table();
    (Lang::BACKEND.iter())
        .filter_map(|&item| {
            let found = table.find(item)?;
            Some(LangItem {
                lang: item.name().to_owned(),
                module: found.module.clone(),
                namespace: match found.namespace {
                    Namespace::Value => IrNamespace::Value,
                    Namespace::Type => IrNamespace::Type,
                    Namespace::Constructor => IrNamespace::Constructor,
                },
                name: found.name.clone(),
                package: found.package.clone(),
            })
        })
        .collect()
}

/// [`lang_items`] of a program whose own modules, those it compiles from
/// source, are `own`: an own module of a built-in name stands in that
/// module's place and declares no role, so a backend never takes it for the
/// built-in one.
pub fn lang_items_of<S: AsRef<str>>(own: impl IntoIterator<Item = S>) -> Vec<LangItem> {
    let own: Vec<S> = own.into_iter().collect();
    let mut items = lang_items();
    items.retain(|item| !own.iter().any(|m| m.as_ref() == item.module));
    items
}

/// What the compiler names through lang items in the IR.
pub trait ExprLang {
    /// The built-in value the lang item `item` names.
    fn lang(item: Lang) -> Self;
    /// Whether this is the built-in value the lang item `item` names.
    fn is_lang(&self, item: Lang) -> bool;
}

impl ExprLang for ExprKind {
    fn lang(item: Lang) -> ExprKind {
        let item = lang::item(item);
        ExprKind::Global {
            module: item.module.clone(),
            name: item.name.clone(),
            type_args: Vec::new(),
        }
    }

    fn is_lang(&self, item: Lang) -> bool {
        matches!(self, ExprKind::Global { module, name, .. } if lang::is(item, module, name))
    }
}

#[cfg(test)]
pub(crate) mod inline_tests;
#[cfg(test)]
mod lang_tests;
#[cfg(test)]
pub(crate) mod tests;
