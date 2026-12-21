//! Declaration AST nodes of a plugin's generated code arena.

use serde::{Deserialize, Serialize};

use crate::{NodeId, Span};

/// A constructor of a type and the types of its fields.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Case {
    pub name: String,
    pub fields: Vec<NodeId>,
}

/// The class of an operation in a `service` or `effect` declaration.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum OpModifier {
    Tail,
    Abort,
    Control,
}

/// An operation of a `service` or `effect` declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Operation {
    pub modifier: Option<OpModifier>,
    pub name: String,
    pub ty: NodeId,
}

/// A functional dependency `from -> to` of a `class` declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Fundep {
    pub from: Vec<String>,
    pub to: Vec<String>,
}

/// A declaration of the module.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Decl {
    /// `let [rec] name params : ty = body`; the parameters are patterns, and
    /// a `rec` one may name itself.
    Let {
        name: String,
        params: Vec<NodeId>,
        ty: Option<NodeId>,
        body: NodeId,
        #[serde(default)]
        rec: bool,
    },
    /// `name : ty`.
    Signature { name: String, ty: NodeId },
    /// `type alias Name params = ty`.
    Alias {
        name: String,
        params: Vec<String>,
        ty: NodeId,
    },
    /// `type Name params = A fields | … deriving C, …`. An `unboxed` one has
    /// one constructor with one field, and a value of it is the field's value
    /// when the program runs: a type of its own over another, for nothing.
    Adt {
        name: String,
        params: Vec<String>,
        cases: Vec<Case>,
        deriving: Vec<String>,
        #[serde(default)]
        unboxed: bool,
    },
    /// `instance context => head = members`, the members `let`s and
    /// signatures.
    Instance {
        context: Vec<NodeId>,
        head: NodeId,
        members: Vec<NodeId>,
    },
    /// Declarations in order: the code of a block that gives several.
    Group(Vec<NodeId>),
    /// The user's declaration at this span of the block.
    Hole(Span),
    /// A declaration with its documentation, lines joined by `\n`.
    Doc { text: String, decl: NodeId },
    /// `decl`, a function, with the value of the module that reads a
    /// constant given to it, as `Port.check` reads the argument of
    /// `Port.parse`: a plugin that watches the function is told how that
    /// value is written wherever the function is applied to a constant.
    Checked { by: String, decl: NodeId },
    /// `decl`, an `unboxed` type of the block, whose values its check
    /// holds for: the companions `check : Base -> Bool` and `value : T ->
    /// Base` the block declares, and `prove`, the member under which the
    /// compiler makes a value of the type where it can prove the check
    /// holds. The compiler validates the relation; it then checks every
    /// application of the type's constructor, the block's own included.
    Invariant {
        check: String,
        value: String,
        prove: String,
        decl: NodeId,
    },
    /// `service Name params = …` (or `effect Name params = …` when `effect` is true).
    Service {
        name: String,
        params: Vec<String>,
        operations: Vec<Operation>,
        #[serde(default)]
        effect: bool,
    },
    /// `type error Name params [= Name fields…] [deriving C, …]`.
    Error {
        name: String,
        params: Vec<String>,
        fields: Vec<NodeId>,
        deriving: Vec<String>,
    },
    /// `class [context =>] Name params [| fundeps] [= members]`.
    Class {
        context: Vec<NodeId>,
        name: String,
        params: Vec<String>,
        fundeps: Vec<Fundep>,
        members: Vec<NodeId>,
    },
}
