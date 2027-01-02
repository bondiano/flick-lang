//! The modules of a program as the optimization of one of them asks for them:
//! a whole program, or what each module offers the emission of the others.

use serde::{Deserialize, Serialize};

use super::specialize::names_only_linkable;
use super::{Bodies, Generic, names_only};
use crate::dict_norm::InstanceLookup;
use crate::ir::Module;

/// What the optimizer asks of the modules of the program.
pub trait Modules: InstanceLookup {
    /// The body of `name` of `owner` for the evaluator, which runs it, or
    /// only one that may be `copied` elsewhere.
    fn body(&self, owner: &str, name: &str, copied: bool) -> Option<Generic>;
    /// The same without the code.
    fn head(&self, owner: &str, name: &str, copied: bool) -> Option<Generic> {
        self.body(owner, name, copied)
    }
    fn arity(&self, owner: &str, name: &str) -> Option<usize>;
    fn builtin(&self, owner: &str) -> bool;
}

/// The bodies `modules` has, all or those that may be `copied`.
pub struct Given<'a> {
    pub modules: &'a dyn Modules,
    pub copied: bool,
}

impl Bodies for Given<'_> {
    fn body(&self, module: &str, name: &str) -> Option<Generic> {
        self.modules.body(module, name, self.copied)
    }

    fn head(&self, module: &str, name: &str) -> Option<Generic> {
        self.modules.head(module, name, self.copied)
    }
}

/// The body of a function or method as its module offers it to the others.
#[derive(Serialize, Deserialize)]
pub struct Body {
    pub generic: Generic,
    /// Whether it names only what another module may.
    pub copied: bool,
}

impl Body {
    /// The body that [`names_only`] finds for `name` in `module`, which shows
    /// the others the names `exported` tells.
    pub fn of(module: &Module, name: &str, exported: &dyn Fn(&str) -> bool) -> Option<Self> {
        let generic = names_only(module, name, &|_| true)?;
        // the dictionary of a superclass may always be copied
        let copied = name.contains('^') || names_only_linkable(module, &generic.body, exported);
        Some(Self { generic, copied })
    }

    /// The generic code, if it may be `copied` or that is not asked.
    pub fn given(&self, copied: bool) -> Option<Generic> {
        (self.copied || !copied).then(|| self.generic.clone())
    }
}
