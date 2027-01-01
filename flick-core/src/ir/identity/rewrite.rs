//! What a replacement in a program was checked against (`"flick:rewrite-task:v1"`
//! and `"flick:rewrite-claim:v1"`, schema `1`).
//!
//! A [`RewriteTask`] is written before the search: the region, what has to hold
//! of a replacement, the rules, the space that is searched, the limits and the
//! target. A [`RewriteClaim`] is one replacement for the region of one task.
//! Both name code by its closed group, so an edit of a definition or of an
//! instance that the region reaches through any number of calls changes them.
//!
//! [`RewriteClaim::key`] says what was asked and nothing about the answer. A
//! certificate has an address of another type:
//!
//! ```compile_fail,E0308
//! use flick_core::ir::identity::{ProofHash, RewriteClaim};
//! fn accept(_: ProofHash) {}
//! fn same_question(claim: &RewriteClaim) { accept(claim.key().unwrap()) }
//! ```
mod codec;

use std::collections::BTreeMap;

use flick_ir::{Expr, ExprKind, Param, Pat, Stage, TypeRef};

use super::address::{ActionKey, ArtifactHash, BodyHash, FactHash, ManifestHash};
use super::body::canonical_scoped_body;
use super::cbor::DecodeLimits;
use super::closed::{ClosedCode, CodeRef, code_named_by};
use super::evidence::origins_from_provenance;
use super::logical::ModuleIdentity;
use super::manifest::ManifestError;
use super::package::SemanticProfile;
use super::sidecar::ModuleContracts;

pub const REWRITE_TASK_DOMAIN: &str = "flick:rewrite-task:v1";
pub const REWRITE_CLAIM_DOMAIN: &str = "flick:rewrite-claim:v1";
pub const REWRITE_INTERFACES_DOMAIN: &str = "flick:rewrite-interfaces:v1";
/// Schema of these frames.
pub const REWRITE_SCHEMA: u8 = 1;

/// What a reader of a task or of a claim accepts at most.
pub const REWRITE_LIMITS: DecodeLimits = DecodeLimits {
    max_bytes: 1024 * 1024,
    max_depth: 8,
    max_items: 65_536,
};

/// Everything that is fixed before the search for a replacement starts.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RewriteTask {
    pub semantics: SemanticProfile,
    pub mode: RewriteMode,
    /// The profile the region is admitted to, and its version.
    pub profile: (String, u32),
    pub obligation: Obligation,
    pub place: RewritePlace,
    pub region: RewriteTerm,
    /// What [`interfaces_hash`] gives for the program: a proof by cases reads
    /// the constructors of a type, which no body names all of.
    pub interfaces: FactHash,
    /// The version of the registry that admits the rules
    /// (`crate::logic::rewrite::registry`).
    pub registry: u32,
    /// The rules a proof may use, each in one version.
    pub rules: BTreeMap<String, u32>,
    /// Which replacements the search may form.
    pub grammar: RewritePolicy,
    /// When a proved replacement is good enough to be taken.
    pub feasibility: RewritePolicy,
    /// How much logical work the search may do.
    pub budget: BTreeMap<String, u64>,
    pub target: RewriteTarget,
}

/// What a search that finds nothing leaves.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RewriteMode {
    /// The region as it is.
    Optimize,
    /// No body: there is none to go back to.
    Synthesize,
}

/// What has to hold of a replacement.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Obligation {
    /// It equals the region.
    Equal,
    /// It meets the checked contract with this digest.
    Meets(FactHash),
}

/// The definition a region is in, and the way to it from the body's root in
/// the steps of a [`NodePath`](super::NodePath).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RewritePlace {
    pub owner: CodeRef,
    pub path: Vec<u32>,
}

/// An expression with the locals it reads as its parameters, and the closed
/// code of all it names.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RewriteTerm {
    pub body: BodyHash,
    /// The code of the definitions, then of the instances, in the order of the
    /// names that `body` holds. Each pins what it reaches in turn.
    pub uses: Vec<CodeRef>,
}

/// What an expression may name besides definitions, in the order of binding.
#[derive(Clone, Copy, Debug, Default)]
pub struct RewriteScope<'a> {
    pub type_params: &'a [String],
    /// The dictionaries its definition is given.
    pub dicts: &'a [String],
    pub locals: &'a [(String, Option<TypeRef>)],
}

/// A named rule for a choice, in one version, with its numbers.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RewritePolicy {
    pub name: String,
    pub version: u32,
    pub bounds: BTreeMap<String, u64>,
}

/// What the program is built for.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RewriteTarget {
    /// The backend with the digest of its component.
    pub backend: String,
    pub component: ArtifactHash,
    /// Such as `js/node`.
    pub environment: String,
    /// Such as `release`.
    pub profile: String,
    pub options: BTreeMap<String, String>,
}

/// One replacement for the region of a task.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RewriteClaim {
    pub task: ManifestHash,
    pub candidate: RewriteTerm,
}

impl RewriteTerm {
    /// `body` as it reads in `scope`, with the code it names taken from `closed`.
    ///
    /// `None` when a part of it has no canonical form, or names code that
    /// `closed` withholds: a function of the host, or one that reaches it.
    #[must_use]
    pub fn new(
        scope: RewriteScope<'_>,
        body: &Expr,
        provenance: &BTreeMap<String, ModuleIdentity>,
        closed: &ClosedCode,
    ) -> Option<Self> {
        let params = scope.locals.iter().map(|(name, ty)| Param {
            pat: Pat::Bind(name.clone()),
            stage: Stage::Pure,
            ty: ty.clone(),
            binder_types: Vec::new(),
        });
        let function = ExprKind::Lambda {
            params: params.collect(),
            body: Box::new(body.clone()),
        };
        let function = Expr::new(function, body.span);
        let origins = origins_from_provenance(provenance).ok()?;
        let canonical =
            canonical_scoped_body(scope.type_params, scope.dicts, None, &function, &origins)?;
        Some(Self {
            body: canonical.hash(),
            uses: code_named_by(&canonical, provenance, closed)?,
        })
    }
}

/// The digest of what the modules of a program declare, whatever their order.
///
/// shortcut: an edit of any declaration of the program changes it, narrow it to
/// the types a region reaches when such edits cost replays
///
/// # Errors
///
/// A frame that cannot be written.
pub fn interfaces_hash<'a>(
    modules: impl IntoIterator<Item = &'a ModuleContracts>,
) -> Result<FactHash, ManifestError> {
    codec::encode_interfaces(modules).map(|bytes| FactHash::from_payload(&bytes))
}

impl RewriteTask {
    /// The canonical frame `["flick:rewrite-task:v1", 1, payload]`.
    ///
    /// # Errors
    ///
    /// A name that is empty, or a frame past [`REWRITE_LIMITS`].
    pub fn encode(&self) -> Result<Vec<u8>, ManifestError> {
        codec::encode_task(self)
    }

    /// # Errors
    ///
    /// Bytes past [`REWRITE_LIMITS`], of another frame or schema, or that
    /// [`encode`](Self::encode) would not write.
    pub fn decode(bytes: &[u8]) -> Result<Self, ManifestError> {
        codec::decode_task(bytes)
    }

    /// # Errors
    ///
    /// As [`encode`](Self::encode).
    pub fn hash(&self) -> Result<ManifestHash, ManifestError> {
        Ok(ManifestHash::from_payload(&self.encode()?))
    }
}

impl RewriteClaim {
    /// The canonical frame `["flick:rewrite-claim:v1", 1, payload]`.
    ///
    /// # Errors
    ///
    /// A frame past [`REWRITE_LIMITS`].
    pub fn encode(&self) -> Result<Vec<u8>, ManifestError> {
        codec::encode_claim(self)
    }

    /// # Errors
    ///
    /// As [`RewriteTask::decode`].
    pub fn decode(bytes: &[u8]) -> Result<Self, ManifestError> {
        codec::decode_claim(bytes)
    }

    /// The address of the question "may this stand there". An answer is found
    /// under it, and has to be checked again or come from a checker.
    ///
    /// # Errors
    ///
    /// As [`encode`](Self::encode).
    pub fn key(&self) -> Result<ActionKey, ManifestError> {
        Ok(ActionKey::from_payload(&self.encode()?))
    }
}
