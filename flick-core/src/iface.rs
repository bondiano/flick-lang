//! `.iface`, the native interface of a module: versioned JSON that an
//! importer reads instead of the module's source. Schema:
//! `docs/src/content/docs/reference/iface.md`: names and their identity, the types and kinds
//! of exports with their captures, classes and instances, and from a build
//! the data and dictionary ABI, summaries of values and fingerprints.

use std::collections::BTreeMap;
#[cfg(not(target_arch = "wasm32"))]
use std::sync::Arc;

use serde::{Deserialize, Serialize};

#[cfg(not(target_arch = "wasm32"))]
use crate::types::Form;
pub use crate::types::Variance;
use crate::types::{Instance, Lends, ModuleSignature, Type, TypeDef};

mod abi;
mod certificate;
mod flat_de;
mod invariant;
mod strip;
mod template;
pub use abi::{Abi, ConstructorAbi, Data, Dictionary, Summary, Target};
pub use certificate::{Certificate, certificates};
pub use invariant::{CheckOf, Invariant};
pub use template::{
    BindingOrigin, CalleeOrigin, ExpansionFrame, LexicalScope, ModuleTemplate, StaticArgument,
    StaticBinding, StaticCapture, StaticMember,
};

/// Bumped for schema changes or incompatible embedded-IR execution contracts.
pub const IFACE_VERSION: u32 = 59;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Namespace {
    Value,
    Type,
    Constructor,
}

/// Identity of a top-level entity: the module that defines it, not the one a
/// name is imported from, so a re-export stays the same entity.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Entity {
    pub module: String,
    pub namespace: Namespace,
    pub name: String,
}

/// The declaration form of an entity.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Decl {
    /// `let`, or a signature whose definition is checked later
    Let,
    Foreign,
    /// `foreign blocked name "reason"`: an import that cannot be used
    Blocked,
    /// a method signature of a class
    Method,
    /// `type T = A | B`
    Adt,
    /// transparent `type T = …`
    Alias,
    Opaque,
    /// `type T` without a definition
    Abstract,
    /// `type module Sig = ...`; its body is a structural module contract.
    ModuleType,
    Error,
    Kind,
    /// `A` of `kind K = A | B`
    KindMember,
    /// `type let F params = body`: a type-level function
    TypeLet,
    Service,
    Class,
    Constructor,
}

impl Decl {
    /// Whether `T(..)` exposes anything: constructors, methods or kind members.
    pub fn has_members(self) -> bool {
        matches!(self, Decl::Adt | Decl::Error | Decl::Kind | Decl::Class)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Export {
    #[serde(flatten)]
    pub entity: Entity,
    pub decl: Decl,
    /// Type of a constructor, class of a method, `kind` of a kind member:
    /// `T(..)` exposes the members of `T`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub parent: Option<String>,
    /// Type of a value or constructor; absent while the module has not been
    /// type-checked (e.g. it has syntax errors).
    #[serde(rename = "type", default, skip_serializing_if = "Option::is_none")]
    pub scheme: Option<Type>,
    /// Kind and definition of a type, service, class or kind; few exports are.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub definition: Option<Box<TypeDef>>,
    /// Why a `foreign blocked` value cannot be used.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub blocked: Option<String>,
    /// The UTF-8 byte range of the declared name in the source of the
    /// module that declares it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub at: Option<[u32; 2]>,
    /// Intermediate re-exporting modules through which this entity reached the
    /// exporting module (excluding `entity.module` and the exporting module
    /// itself), so environment preflight checks gated facades in re-export chains.
    #[cfg(not(target_arch = "wasm32"))]
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub via: Vec<String>,
}

/// A constructor of an exported type that is itself not exported; kept only
/// to explain why importing it fails.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Hidden {
    pub name: String,
    pub parent: String,
}

/// A non-public definition required to interpret a public type. This does not
/// add a source name, constructor, value, instance or namespace member.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SupportType {
    pub entity: Entity,
    pub definition: TypeDef,
    /// Actual checked static-member edges from the containing interface.
    pub owner_path: Vec<String>,
}

/// A local `let` or `let rec` signature (or explicit annotation) kept on
/// `Compiled.declarations` for the reference model (`flick-model`). Never
/// written to published `.iface` files.
#[cfg(not(target_arch = "wasm32"))]
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LocalScheme {
    /// Enclosing top-level item key (`name`, `instance <name>::<method>`,
    /// or `destructure <start>..<end>`).
    pub item: String,
    /// Unique lowered local name inside that item.
    pub local: String,
    /// Exported scheme with enclosing rigid variables as free `Type::Var`.
    pub scheme: Type,
}

pub(crate) mod closed;
pub(crate) mod equations;
pub(crate) mod support;
pub use support::dependencies as referenced_entities;

/// What a module exposes to its importers.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Interface {
    pub module: String,
    /// The source package the module belongs to; none for a module of the
    /// project and for a built-in one.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub package: Option<String>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub modules: BTreeMap<String, Interface>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub parameterized: Option<ModuleSignature>,
    /// The parameterized's result was advertised by a declaration or ascription,
    /// rather than inferred from a private implementation body.
    #[serde(default, skip_serializing_if = "is_false")]
    pub signature_explicit: bool,
    /// A static namespace member is imported through its parent's public view.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub member_of: Option<StaticMember>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[cfg_attr(not(feature = "native-project"), serde(skip))]
    pub template: Option<ModuleTemplate>,
    #[serde(default, skip_serializing_if = "is_false")]
    pub private: bool,
    /// Environment condition declared by `@when "..."` before the module header.
    #[cfg(not(target_arch = "wasm32"))]
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub when: Option<String>,
    /// The module's source did not parse in full, so a declaration may have
    /// lost names: importers take on trust what they do not find here.
    #[serde(default, skip_serializing_if = "is_false")]
    pub incomplete: bool,
    pub exports: Vec<Export>,
    /// The imported modules its `exposing` names as `module M`: an importer
    /// reaches each by its path, as if it imported it too.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub qualifiers: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub hidden: Vec<Hidden>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub support_types: Vec<SupportType>,
    /// The `///` comment of each export the module declares, by name, so
    /// declarations made from the interface alone (`.d.ts`) carry it too.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub docs: BTreeMap<String, String>,
    /// The parameters each value's signature marks `~`, by position: an
    /// argument there that is a runtime call is passed unstarted. A list,
    /// not a map: it is short, and a map of its own type costs the wasm
    /// compiler a sort and a map's code.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub suspended: Vec<(String, Vec<usize>)>,
    /// The service rows each value passes through: it takes no runtime step
    /// of its own beyond calls at those rows and raises.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub passes: Vec<(String, Vec<String>)>,
    /// The arguments each foreign function borrows for the call.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub lends: Vec<Lends>,
    /// Implementations of each exported function in dispatch order.
    /// Their symbols are linkable without being in the source namespace.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub pure_impls: Vec<(String, Vec<(String, Type)>)>,
    /// The parameters each exported value's definition names, where it
    /// names some: `let f a b = …` names two. Applying `f` to fewer
    /// arguments only builds a function, so an importer's canonical form
    /// may write `f a` for `fun x -> f a x`. A list, as `suspended` is.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub params: Vec<(String, usize)>,
    /// The instances of the module and of every module it depends on: an
    /// importer sees them all, whatever it imports by name.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub instances: Vec<Instance>,
    /// The invariant of each type with one the compiler proves, of the
    /// module and of every module it depends on, as instances travel: an
    /// importer's `T.prove` reads it (`docs/formal/refinements.md` §6).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub invariants: Vec<Invariant>,
    /// The proofs the module declares, which a proof of an importer may use
    /// as `M.name` (`docs/formal/proofs.md` §7). A proof is no value.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub proofs: Vec<String>,
    /// Which of `proofs` certify a named dictionary, for module contracts.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub certificates: Vec<Certificate>,
    /// How compiled code represents what the module defines; written by a build.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub abi: Option<Abi>,
    /// The fingerprint of each interface this one was built against.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub dependencies: BTreeMap<String, String>,
    /// The module's source, relative to the root of its package; written by
    /// a build, so editors find a declaration in a published package.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source: Option<String>,
    /// The exported declarations a tag marks, by tag, each with its path or
    /// metadata: names of this module, or an imported module's name with its
    /// defining module.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub tags: BTreeMap<String, Vec<(String, Vec<String>)>>,
    /// The targets a build compiled the module for; empty in an interface
    /// no build wrote.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub targets: Vec<Target>,
    /// Local `let` / `let rec` schemes recorded only on `Compiled.declarations`
    /// for the reference model; always empty in published `.iface` files.
    #[cfg(not(target_arch = "wasm32"))]
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub local_schemes: Vec<LocalScheme>,
}

// serde's predicate receives a reference to the serialized field.
#[allow(clippy::trivially_copy_pass_by_ref)]
fn is_false(value: &bool) -> bool {
    !*value
}

/// A fingerprint of the interface: equal fingerprints mean importers
/// compiled against one are valid against the other.
/// Returns an error when the projected interface contains a checker-local type.
pub fn fingerprint(interface: &Interface) -> Result<String, String> {
    let mut bare = interface.clone();
    bare.dependencies.clear();
    // where declarations are written, and their comments, change nothing for importers
    bare.source = None;
    bare.docs.clear();
    #[cfg(not(target_arch = "wasm32"))]
    bare.local_schemes.clear();
    for export in &mut bare.exports {
        export.at = None;
    }
    #[cfg(not(target_arch = "wasm32"))]
    for def in bare
        .exports
        .iter_mut()
        .filter_map(|e| e.definition.as_deref_mut())
        .chain(bare.support_types.iter_mut().map(|s| &mut s.definition))
    {
        if let Form::TypeLet {
            body: Some(body), ..
        } = &mut def.form
        {
            Arc::make_mut(body).strip_spans();
        }
    }
    strip::strip_param_names(&mut bare);
    let json = serde_json::to_string(&bare).map_err(|error| publication_error(&bare, &error))?;
    let hash = json.bytes().fold(0xcbf2_9ce4_8422_2325_u64, |h, b| {
        (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3)
    });
    Ok(format!("{hash:016x}"))
}

/// The tag of the makers of an interface.
pub const MAKER: &str = "maker";
/// The tag of the types whose values hold one value each.
pub const CELL: &str = "cell";
/// The tag of the types whose top-level values are labelled, each with
/// its kind.
pub const LABEL: &str = "label";
/// The tag of the services whose handler owns what is made under them.
pub const OWNER: &str = "owner";
/// The tag of services marked `@sync`: their operations run synchronously.
pub const SYNC: &str = "sync";
/// The tag of services marked `@sync reader`: read-only synchronous services
/// lent to comprehensions.
pub const SYNC_READER: &str = "sync-reader";
/// The tag of nominal types marked `@derive` whose companions a plugin derives.
pub const DERIVE: &str = "derive";
/// The tag of what reaches `Server`.
pub const SERVER: &str = "server";
/// The tag of types carrying a `@c` form on `flick/vm`.
pub const C_FORM: &str = "c";

impl Interface {
    /// The path of the exported value `name` to what `tag` is of, if the
    /// tag marks it.
    pub fn tagged(&self, tag: &str, name: &str) -> Option<&[String]> {
        let marked = self.tags.get(tag)?;
        (marked.iter().find(|(n, _)| n == name)).map(|(_, path)| &path[..])
    }

    pub fn find(&self, namespace: Namespace, name: &str) -> Option<&Export> {
        self.exports
            .iter()
            .find(|e| e.entity.namespace == namespace && e.entity.name == name)
    }

    /// Whether the module exports its own value `name`: a re-exported one
    /// is another module's, so it is not, say, this module's `main`.
    pub fn exports_value(&self, name: &str) -> bool {
        self.find(Namespace::Value, name)
            .is_some_and(|e| e.entity.module == self.module)
    }

    fn implementation_names(&self) -> impl Iterator<Item = &str> {
        self.pure_impls
            .iter()
            .flat_map(|(_, variants)| variants)
            .map(|(name, _)| name.as_str())
    }

    /// Whether generated code in another module may refer to this symbol.
    pub fn exports_runtime_value(&self, name: &str) -> bool {
        self.exports_value(name) || self.implementation_names().any(|n| n == name)
    }

    /// Symbols for backend projections, including private specializations.
    pub fn runtime_values(&self) -> Vec<String> {
        let mut names: Vec<_> = self
            .exports
            .iter()
            .filter(|e| e.entity.namespace == Namespace::Value && e.entity.module == self.module)
            .map(|e| e.entity.name.clone())
            .collect();
        for name in self.implementation_names() {
            if !names.iter().any(|n| n == name) {
                names.push(name.to_owned());
            }
        }
        names
    }

    /// Exported members of type `parent`.
    pub fn members<'a>(&'a self, parent: &'a str) -> impl Iterator<Item = &'a Export> {
        self.exports
            .iter()
            .filter(move |e| e.parent.as_deref() == Some(parent))
    }
}

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
struct File<I> {
    iface_version: u32,
    /// Version of the compiler that wrote the file.
    compiler: String,
    #[serde(flatten)]
    interface: I,
}

/// The file contents: pretty JSON with a trailing newline.
pub fn write(interface: &Interface) -> Result<String, String> {
    let file = File {
        iface_version: IFACE_VERSION,
        compiler: crate::VERSION.to_owned(),
        interface,
    };
    let mut json = serde_json::to_string_pretty(&file)
        .map_err(|error| publication_error(interface, &error))?;
    json.push('\n');
    Ok(json)
}

/// The serializers enforce the wire projection as they write it. Walk the
/// types with the recovery predicates only on failure, to name the bad entry.
fn publication_error(interface: &Interface, error: &serde_json::Error) -> String {
    let field =
        closed::open_field(interface).map_or_else(String::new, |field| format!(" ({field})"));
    format!(
        "cannot publish interface for `{}`{field}: {error}",
        interface.module
    )
}

#[derive(Deserialize)]
#[serde(rename_all = "kebab-case")]
struct FileHeader {
    iface_version: u32,
    #[serde(default)]
    compiler: Option<String>,
}

fn check_header(iface_version: u32, compiler: Option<&str>) -> Result<(), String> {
    if iface_version != IFACE_VERSION {
        return Err(format!(
            "`iface-version` {iface_version} is not supported; this compiler reads {IFACE_VERSION}"
        ));
    }
    if let Some(compiler) = compiler
        && compiler != crate::VERSION
    {
        return Err(format!(
            "it was written by flick {compiler}, this is flick {}",
            crate::VERSION
        ));
    }
    Ok(())
}

/// Reads the interface of `module`; `Err` explains why the file is unusable.
pub fn read(bytes: &[u8], module: &str) -> Result<Interface, String> {
    let file: File<Interface> = match serde_json::from_slice(bytes) {
        Ok(file) => file,
        Err(error) => {
            if let Ok(header) = serde_json::from_slice::<FileHeader>(bytes) {
                check_header(header.iface_version, header.compiler.as_deref())?;
            }
            return Err(error.to_string());
        }
    };
    check_header(file.iface_version, Some(file.compiler.as_str()))?;
    if file.interface.module != module {
        return Err(format!(
            "it describes `{}`, not `{module}`",
            file.interface.module
        ));
    }
    if let Some(abi) = &file.interface.abi {
        for value in &abi.values {
            for evidence in &value.memory {
                evidence.validate(&evidence.operation).map_err(|why| {
                    format!("invalid memory requirement on '{}': {why}", value.name)
                })?;
            }
            #[cfg(not(target_arch = "wasm32"))]
            if let Some(ownership) = &value.ownership {
                ownership.validate_shape().map_err(|why| {
                    format!("invalid ownership summary on '{}': {why}", value.name)
                })?;
            }
        }
    }
    support::validate(&file.interface)?;
    Ok(file.interface)
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod support_tests;

#[cfg(test)]
mod class_variance_tests;

#[cfg(test)]
mod variance_tests;

#[cfg(test)]
mod variance_visibility_tests;

#[cfg(test)]
mod quantified_compat_tests;

#[cfg(test)]
mod quantified_gadt_compat_tests;

#[cfg(test)]
mod storage_tests;
