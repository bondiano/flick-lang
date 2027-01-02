//! What the checker knows about named entities: type constructors with their
//! kinds and definitions, the types of values and constructors, and which
//! entity a plain or qualified name refers to in the current module.

pub use flick_ir::{EnumLit, JsClass, Rep};
use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, LazyLock};

use serde::{Deserialize, Serialize};

use super::kinds::Kind;
use super::services::Operation;
use super::ty::{Binder, Body, Ownership, Type};
use super::variance::Variance;
use crate::iface::{Entity, Export, Interface, Invariant, Namespace, support as iface_support};
use crate::resolve::{ItemKind, ModuleSyntax};

mod flat_de;
mod shared;
mod support;
mod witness;

use crate::types::{absent_package_of, implicit_package_of, lang, official_modules_named, written};
pub use shared::Builtins;
use shared::learn_exports;

/// Kind and definition of a named type constructor, as `.iface` stores it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct TypeDef {
    /// For a `kind` declaration, the kind it names.
    pub kind: Kind,
    #[serde(flatten)]
    pub form: Form,
    /// Inferred parameter signs in declaration order (`#447`; extended to
    /// classes by `#448`). Empty when unknown or inapplicable; importers treat
    /// absent signs conservatively as invariant.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub variance: Vec<Variance>,
    /// The condition of a `type`'s `@native when …`: where it holds, the
    /// type is the backend's own, and its values are not Flick data.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub native: Option<String>,
    /// `@stores` on a native type: its backend values keep functions, so
    /// typing gives it hidden storage on every target.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub stores: bool,
    /// The type-level calls over its parameters `$0`, `$1`, … that its
    /// fields or its opaque body wait on: in the IR each is one more type
    /// parameter of the type, which a use passes the answer of.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub waits: Vec<Type>,
    /// Declared ownership modifier (`linear` or `affine`) removing `Dup`/`Discard`.
    #[serde(default, skip_serializing_if = "Ownership::is_unrestricted")]
    pub ownership: Ownership,
    /// The storage capabilities an opaque type publishes to its importers.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub capabilities: Vec<CapabilityContract>,
}

/// How typing reads a type with `@native when …`: as the type without
/// constructors it is where the condition holds, so that a module types the
/// same on every target.
static NATIVE: Form = Form::Nominal {
    literals: Vec::new(),
    hidden: false,
};

/// How typing reads a `@stores` type with `@native when …`: as an opaque type
/// with hidden storage on every target.
static NATIVE_HIDDEN: Form = Form::Nominal {
    literals: Vec::new(),
    hidden: true,
};

impl TypeDef {
    /// A definition of `kind` and `form`, without variance or `@native`.
    pub fn of(kind: Kind, form: Form) -> Self {
        Self {
            kind,
            form,
            variance: Vec::new(),
            native: None,
            stores: false,
            waits: Vec::new(),
            ownership: Ownership::Unrestricted,
            capabilities: Vec::new(),
        }
    }

    /// The form that typing reads: its variance, hidden storage and identity.
    /// A native type has its constructors only for the bodies that cover it.
    pub fn typing(&self) -> &Form {
        if self.native.is_some() {
            if self.stores { &NATIVE_HIDDEN } else { &NATIVE }
        } else {
            &self.form
        }
    }
}

/// A storage capability a type publishes: its class holds for an application
/// of the type when each listed argument has the class listed with it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CapabilityContract {
    /// The class's lang item: `send`, `share` or `deep_immutable`.
    pub class: String,
    /// The class each argument needs, by the index of its parameter.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub when: Vec<(usize, String)>,
}

fn all_unrestricted(items: &[Ownership]) -> bool {
    items.iter().all(Ownership::is_unrestricted)
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "form", rename_all = "kebab-case")]
pub enum Form {
    /// Equal only to itself: built-in, abstract, opaque or refined. An
    /// opaque enum keeps its literals, what its values are.
    Nominal {
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        literals: Vec<EnumLit>,
        /// An opaque Flick type with hidden storage (`stores_hidden`).
        #[serde(default, skip_serializing_if = "std::ops::Not::not")]
        hidden: bool,
    },
    /// A variant type with every constructor, exported or not, and how its
    /// values are represented in JS.
    Adt {
        constructors: Vec<String>,
        #[serde(default, skip_serializing_if = "Abi::is_tagged")]
        abi: Abi,
    },
    /// `type error E = E T …`: a nominal type with the one constructor `E`.
    Error,
    /// A transparent alias. An opaque alias is one only inside its module.
    Alias {
        params: Vec<String>,
        body: Type,
        #[serde(default, skip_serializing_if = "std::ops::Not::not")]
        opaque: bool,
    },
    /// A structural contract on a module's public members.
    ModuleContract {
        requirements: Vec<ModuleRequirement>,
    },
    ModuleSignature {
        signature: Box<ModuleSignature>,
    },
    Service {
        params: Vec<String>,
        operations: Vec<Operation>,
        #[serde(default, skip_serializing_if = "std::ops::Not::not")]
        effect: bool,
    },
    Class {
        params: Vec<String>,
        /// Declared ownership relaxation of each class parameter (`(linear a)`, `(affine a)`).
        #[serde(default, skip_serializing_if = "all_unrestricted")]
        param_ownership: Vec<Ownership>,
        /// Superclass constraints over the parameters.
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        supers: Vec<Type>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        fundeps: Vec<Fundep>,
        methods: Vec<String>,
        /// Methods with a default definition in the class body.
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        defaults: Vec<String>,
        /// The scheme a default definition has where the class body repeats
        /// its method's signature with constraints of the default's own.
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        default_sigs: Vec<(String, Type)>,
        /// Marked `@derive`: the plugin of a package derives its instances.
        #[serde(default, skip_serializing_if = "std::ops::Not::not")]
        derive: bool,
    },
    /// `kind K params = …`: each parameter with whether it occurs only
    /// strictly positively in the fields of the members, and the members.
    Kind {
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        params: Vec<(String, bool)>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        members: Vec<String>,
        /// The kind of the member named like the kind, `Glyph` of
        /// `kind Glyph = Glyph Symbol`: one entity is both.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        member: Option<Kind>,
    },
    /// A member of a `kind` declaration.
    KindMember,
    /// `type let [rec] F params = body`: a type-level function, or a
    /// constant without parameters.
    TypeLet {
        params: Vec<String>,
        /// The checked body, which reduces a call in any module that
        /// imports the function; none while it is not checked, or has errors.
        #[serde(
            skip_serializing_if = "Option::is_none",
            serialize_with = "super::ty::body_option::serialize"
        )]
        body: Option<Arc<Body>>,
        #[serde(default, skip_serializing_if = "std::ops::Not::not")]
        recursive: bool,
    },
}

/// A member required by `type module`; the contract's type members bind
/// names in the types of later requirements.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "member", rename_all = "kebab-case")]
pub enum ModuleRequirement {
    /// A finite kind or a member retained by an inferred module signature.
    Kind {
        name: String,
        identity: Option<Entity>,
        definition: Box<TypeDef>,
    },
    Module {
        name: String,
        /// Lexical identity of this member in dependent sibling requirements.
        #[serde(default, skip_serializing_if = "String::is_empty")]
        binder: String,
        signature: Box<ModuleSignature>,
    },
    Type {
        name: String,
        params: Vec<Binder>,
        manifest: Option<Type>,
        #[serde(default, skip_serializing_if = "Ownership::is_unrestricted")]
        ownership: Ownership,
    },
    Value {
        name: String,
        ty: Type,
    },
    Nominal {
        name: String,
        category: ModuleNominalKind,
        /// A class or service whose identity the contract fixes.
        identity: Option<Entity>,
        /// The shape of an abstract class or service requirement.
        definition: Option<Box<TypeDef>>,
        /// Method schemes of an abstract class; a service's operations are in its definition.
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        methods: Vec<(String, Type)>,
    },
    Dictionary {
        head: Type,
        from: String,
    },
    /// `proof name where lawful C T from value`: the module declares the
    /// proof `name` that the dictionary of its value `from` is lawful at
    /// `head`, `C T`.
    Proof {
        name: String,
        head: Type,
        from: String,
    },
}

/// A checked static module signature. Module arrows are distinct from value
/// arrows: their binders name static identities, not runtime arguments.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "signature", rename_all = "kebab-case")]
pub enum ModuleSignature {
    Structure {
        requirements: Vec<ModuleRequirement>,
    },
    Parameterized {
        /// Number of arguments still required in this atomic parameter group.
        group_size: usize,
        binder: String,
        parameter: Box<ModuleSignature>,
        result: Box<ModuleSignature>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum ModuleNominalKind {
    Class,
    Service,
}

/// The JS representation of a variant type's values.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Abi {
    /// `{ _tag, _0, … }`.
    #[default]
    Tagged,
    /// `unboxed type`: the one field of the one constructor.
    Unboxed,
    /// `untagged type`: the one field of each constructor, told apart by
    /// its JS type, given per constructor.
    Untagged(Vec<JsClass>),
    /// `untagged type T = A = "a" | B = "b"`: each constructor is its
    /// literal, given per constructor.
    Literal(Vec<EnumLit>),
}

impl Abi {
    pub fn is_tagged(&self) -> bool {
        *self == Abi::Tagged
    }

    /// The representation of constructor `i`.
    pub fn rep(&self, i: usize) -> Rep {
        match self {
            Abi::Tagged => Rep::Tagged,
            Abi::Unboxed => Rep::Unboxed,
            Abi::Untagged(classes) => classes.get(i).map_or(Rep::Tagged, |c| Rep::Typeof(*c)),
            Abi::Literal(literals) => literals
                .get(i)
                .map_or(Rep::Tagged, |l| Rep::Literal(l.clone())),
        }
    }
}

/// `a b -> c` of a class: the parameters at `from` determine those at `to`,
/// by position.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Fundep {
    pub from: Vec<usize>,
    pub to: Vec<usize>,
}

/// An instance of a class. Its head and context are over the variables
/// `vars`; transparent aliases in them are expanded.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Instance {
    /// Whether a ground mismatch may insert this conversion.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub implicit: bool,
    /// The module that declares it.
    pub module: String,
    /// The head as written, for diagnostics and dictionary names: `Show (List a)`.
    pub name: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub vars: Vec<Binder>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub context: Vec<Type>,
    /// The class applied to the instance's types.
    pub head: Type,
}

/// A name found in scope.
#[derive(Debug, Clone)]
pub enum Found {
    Entity(Entity),
    /// From a module that could not be loaded or checked: anything goes.
    Unknown,
    Missing,
}

/// The definitions of types by module, then by name: a lookup borrows both,
/// and the checker asks for one at every head of a type it reduces.
#[derive(Debug, Default)]
pub(super) struct TypeDefs(HashMap<String, HashMap<String, Cow<'static, TypeDef>>>);

impl TypeDefs {
    fn get(&self, module: &str, name: &str) -> Option<&TypeDef> {
        self.0.get(module)?.get(name).map(AsRef::as_ref)
    }

    fn remove(&mut self, module: &str, name: &str) {
        if let Some(types) = self.0.get_mut(module) {
            types.remove(name);
        }
    }

    fn define(&mut self, module: &str, name: String, def: Cow<'static, TypeDef>) {
        match self.0.get_mut(module) {
            Some(types) => types.insert(name, def),
            None => self
                .0
                .entry(module.to_owned())
                .or_default()
                .insert(name, def),
        };
    }

    /// The types `module` defines, in no order.
    fn of(&self, module: &str) -> impl Iterator<Item = (&String, &TypeDef)> {
        let types = self.0.get(module).into_iter().flatten();
        types.map(|(name, def)| (name, def.as_ref()))
    }
}

/// A module's environment: its own and imported knowledge over the shared
/// [`Builtins`], which every lookup falls back to.
#[derive(Debug)]
pub struct Env<'b> {
    pub module: String,
    builtins: &'b Builtins,
    types: TypeDefs,
    values: HashMap<Entity, Type>,
    /// Type of a constructor's parent, by constructor entity.
    parents: HashMap<Entity, String>,
    /// Local definitions and names imported by name.
    scope: HashMap<(Namespace, String), Entity>,
    /// Names from `exposing (..)` imports.
    open: HashMap<(Namespace, String), Entity>,
    /// Names from the imports the module does not write, `Std.Prelude`'s:
    /// below its own imports and above the language prelude.
    implicit: HashMap<(Namespace, String), Entity>,
    /// Whether the prelude's names are in scope: everywhere but the prelude.
    prelude: bool,
    /// Names the checker cannot attribute: two imports bring them as
    /// different entities (name resolution reports that), or they come from
    /// a module that could not be loaded.
    ambiguous: HashSet<(Namespace, String)>,
    /// Import qualifiers, by qualifier; built-in modules are their own.
    qualifiers: HashMap<String, String>,
    /// The qualifiers of the module's imports.
    imported: HashSet<String>,
    /// The modules of official packages that the code plugins generated
    /// into the module names: they reach it without an import.
    generated: HashSet<String>,
    interfaces: HashMap<String, Option<Interface>>,
    /// Some open import could not be loaded, so a missing name may exist.
    open_unknown: bool,
    /// Some open import did not parse in full, so a name found nowhere,
    /// not even in the prelude, may be one its module lost.
    lost_unknown: bool,
    /// The instances this module sees beyond the built-in ones: of the
    /// modules it depends on, however they are imported, and its own.
    instances: Vec<Instance>,
    /// The invariants of the modules it depends on, from complete
    /// interfaces.
    pub(super) invariants: Vec<Invariant>,
    pub(super) support_errors: Vec<String>,
    support_authorities: HashSet<Entity>,
    support_roles: HashMap<Entity, support::CompanionRole>,
    witness_manifest_aliases: HashSet<Entity>,
    /// Monotonically incremented whenever a type definition is added or mutated
    /// so closed-form reduction caches never serve stale environment entries.
    pub(super) generation: u64,
}

pub(super) struct StaticLexical {
    names: Vec<((Namespace, String), Option<Entity>, bool)>,
    instances: usize,
}

include!("env_impl.rs");

impl<'b> Env<'b> {
    pub(super) fn builtins(&self) -> &'b Builtins {
        self.builtins
    }

    /// Finds the newest imported `Repl.P<n>` phrase module exporting a `proof`
    /// named `name`, so cross-phrase REPL proofs can cite earlier lemmas
    /// unqualified without changing non-REPL module scoping.
    pub(super) fn repl_lemma(&self, name: &str) -> Option<(&str, Option<&Type>)> {
        if !self.module.starts_with("Repl.") {
            return None;
        }
        let mut best: Option<(usize, &str, Option<&Type>)> = None;
        for (module, iface) in &self.interfaces {
            let Some(n) = module
                .strip_prefix("Repl.P")
                .and_then(|rest| rest.parse::<usize>().ok())
            else {
                continue;
            };
            let Some(iface) = iface else {
                continue;
            };
            if iface.proofs.iter().any(|p| p == name) && best.is_none_or(|(prev, ..)| n > prev) {
                best = Some((n, module.as_str(), iface.lemmas.get(name)));
            }
        }
        best.map(|(_, module, lemma)| (module, lemma))
    }

    /// Builds a standalone type environment from loaded module interfaces and
    /// `builtins`, without requiring parsed source syntax. Used for hot-swap
    /// scheme subsumption and migration type checking.
    pub(super) fn from_interfaces(interfaces: &[Interface], builtins: &'b Builtins) -> Env<'b> {
        let mut env = Env {
            module: String::new(),
            builtins,
            types: TypeDefs::default(),
            values: HashMap::new(),
            parents: HashMap::new(),
            scope: HashMap::new(),
            open: HashMap::new(),
            implicit: HashMap::new(),
            prelude: true,
            ambiguous: HashSet::new(),
            qualifiers: HashMap::new(),
            imported: HashSet::new(),
            generated: HashSet::new(),
            interfaces: HashMap::new(),
            open_unknown: false,
            lost_unknown: false,
            instances: Vec::new(),
            invariants: Vec::new(),
            support_errors: Vec::new(),
            support_authorities: HashSet::new(),
            support_roles: HashMap::new(),
            witness_manifest_aliases: HashSet::new(),
            generation: 0,
        };
        for interface in builtins.interfaces.values() {
            env.record_support_authorities(interface.as_ref());
        }
        for interface in interfaces {
            if let Err(error) = env.learn(interface) {
                env.support_errors.push(error);
            }
            env.interfaces
                .insert(interface.module.clone(), Some(interface.clone()));
        }
        env
    }
}

fn bring(
    scope: &mut HashMap<(Namespace, String), Entity>,
    ambiguous: &mut HashSet<(Namespace, String)>,
    export: &Export,
) {
    let key = (export.entity.namespace, export.entity.name.clone());
    if let Some(previous) = scope.insert(key.clone(), export.entity.clone())
        && previous != export.entity
    {
        ambiguous.insert(key);
    }
}
