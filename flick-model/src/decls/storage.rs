//! What declarations say of the storage of a type's values besides its
//! constructors: what `docs/formal/capabilities.md` derives from.

use flick_core::iface::{Decl, Interface, Namespace};
use flick_core::types::{Form, TypeDef};

use super::Decls;
use crate::ownership::capabilities::Class;
use crate::syntax::Path;

/// How the values of a named type are stored.
#[derive(Clone, Debug, Default)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "independent facts of a declaration"
)]
pub struct Storage {
    /// The capabilities a type without a visible body claims, each with the
    /// class it needs of its arguments by their position.
    pub(crate) claims: Vec<(Class, Vec<(usize, Class)>)>,
    /// Declared `affine` or `linear`: its values cannot be duplicated.
    pub(crate) restricted: bool,
    /// The backend's own where its `@native` condition holds, so typing
    /// never reads its constructors.
    pub(crate) native: bool,
    /// Importers see no representation.
    pub(crate) opaque: bool,
    /// Its values keep functions that its type does not show.
    pub(crate) hidden: bool,
}

/// The class a lang item name stands for.
fn class(name: &str) -> Option<Class> {
    match name {
        "send" => Some(Class::Send),
        "share" => Some(Class::Share),
        "deep_immutable" => Some(Class::Frozen),
        _ => None,
    }
}

impl Decls {
    /// A type whose module publishes that its values are `Send`.
    #[cfg(test)]
    pub(crate) fn claim_send(&mut self, path: Path) {
        self.storage.entry(path).or_default().claims = vec![(Class::Send, Vec::new())];
    }

    pub(super) fn add_storage(&mut self, path: &Path, def: &TypeDef) {
        let storage = self.storage.entry(path.clone()).or_default();
        storage.claims = (def.capabilities.iter())
            .filter_map(|claim| {
                let needs = claim.when.iter().map(|(i, need)| Some((*i, class(need)?)));
                Some((class(&claim.class)?, needs.collect::<Option<_>>()?))
            })
            .collect();
        storage.restricted = !def.ownership.is_unrestricted();
        storage.native = def.native.is_some();
        storage.hidden |= def.stores || matches!(def.form, Form::Nominal { hidden: true, .. });
    }

    /// Marks the types that `interface`, what its importers see, keeps
    /// opaque. Their representation comes from the module's own view.
    pub fn seal(&mut self, interface: &Interface) {
        let constructor = |path: &Path| {
            interface.exports.iter().any(|e| {
                e.entity.namespace == Namespace::Constructor && *e.entity.name == *path.name
            })
        };
        for export in &interface.exports {
            let Some(def) = &export.definition else {
                continue;
            };
            let path = Path::new(&export.entity.module, &export.entity.name);
            let opaque = match &def.form {
                Form::Nominal { .. } => export.decl != Decl::Foreign,
                Form::Error => !constructor(&path),
                _ => false,
            };
            if opaque && *export.entity.module == *interface.module {
                let storage = self.storage.entry(path).or_default();
                storage.opaque = true;
                storage.hidden |= matches!(def.form, Form::Nominal { hidden: true, .. });
            }
        }
    }
}
