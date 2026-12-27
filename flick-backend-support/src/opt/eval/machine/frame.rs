//! Explicit continuation frames and machine control states for the CEK step loop.

use std::rc::Rc;

use flick_ir::{Arm, BinOp, Expr, Num, Pat, Stmt};

use super::list::ListStep;
use super::structural::Shown;
use crate::opt::eval::value::{Copying, DictValue, Env, Value};

/// How a [`FrameKind::Block`] binds or discards the finished statement value.
pub(super) enum BlockKind<'a> {
    Let(&'a Pat),
    Fun(&'a str),
    Discard,
}

/// Target built when a [`FrameKind::Record`] finishes evaluating its field expressions.
pub(super) enum RecordTarget<'a> {
    Record,
    Dict,
    Update(Rc<Vec<(Rc<str>, Value<'a>)>>),
}

/// Unary continuation operation on an evaluated scalar/option operand.
pub(super) enum UnaryOp {
    Neg(Num),
    Not,
    Ignore,
    Unwrap,
}

/// Explicit continuation frame carrying a single shared `env` slot (empty for
/// env-less frames) to keep `Frame` drop glue compact.
pub(super) struct Frame<'a> {
    pub(super) kind: FrameKind<'a>,
    pub(super) env: Env<'a>,
}

/// Continuation frame payloads for the CEK machine.
pub(super) enum FrameKind<'a> {
    /// Function/call return boundary for `ExprKind::Unwrap` (`o?`) and `copying`.
    CallBoundary { prev_copying: Copying },
    /// Unwinds an active top-level value evaluation on return (cycle guard).
    LeaveGlobal { prev_copying: Copying },
    /// Waiting for first operand of `App`; next evaluates `second` in `frame.env`.
    AppSecond { second: &'a Expr, arg_first: bool },
    /// Waiting for second operand of `App` with first operand already evaluated.
    AppReady { first: Value<'a>, arg_first: bool },
    /// Applying resolved dictionaries to an evaluated dictionary abstraction.
    ApplyDicts { dicts: Rc<Vec<DictValue<'a>>> },
    /// Projecting a superclass from an evaluated named dictionary value.
    DictSuper { class: Rc<str> },
    /// Resolving a class method after evaluating a named dictionary value.
    DictMethod {
        method: &'a str,
        #[cfg(feature = "typed-ir")]
        expected: Option<flick_ir::TypeRef>,
    },
    /// Conditional branch selection after evaluating condition.
    If {
        then_expr: &'a Expr,
        else_expr: &'a Expr,
    },
    /// Evaluating left operand of a strict or short-circuiting (`&&` / `||`) binary operator.
    BinaryLhs { op: BinOp, rhs: &'a Expr },
    /// Evaluating right operand of a strict binary operator.
    BinaryRhs { op: BinOp, lhs_val: Value<'a> },
    /// Unary operation (`Neg`, `Not`, `Ignore`, `Unwrap`).
    Unary(UnaryOp),
    /// Record field projection after evaluating record.
    Field { label: &'a str },
    /// Evaluating elements of a `Tuple` (`is_list: false`) or `List` (`is_list: true`).
    Seq {
        is_list: bool,
        done: Vec<Value<'a>>,
        rest: &'a [Expr],
    },
    /// Evaluating fields of a `Record`, `Dictionary`, or `Update`.
    Record {
        label: &'a str,
        done: Vec<(Rc<str>, Value<'a>)>,
        rest: &'a [(String, Expr)],
        target: RecordTarget<'a>,
    },
    /// Evaluate the right operand only after the left record is complete.
    OverlayLeft { right: &'a Expr },
    /// Both records are now evaluated; the right one replaces shared fields.
    OverlayRight { left: Rc<Vec<(Rc<str>, Value<'a>)>> },
    /// Evaluating base of `ExprKind::Update`.
    UpdateBase { fields: &'a [(String, Expr)] },
    /// Resuming a `Block` after evaluating a `Let`, non-recursive `Fun`, or `Expr` statement.
    Block {
        kind: BlockKind<'a>,
        stmts: &'a [Stmt],
        result: &'a Expr,
    },
    /// Collecting what the body of a strict `Generate` yields, in order.
    Generate { items: Vec<Value<'a>> },
    /// Evaluating the source of an `Each`; `frame.env` is the scope of its body.
    EachSource { pat: &'a Pat, body: &'a Expr },
    /// The body ran for the element before `next`; `frame.env` is its scope.
    EachNext {
        pat: &'a Pat,
        body: &'a Expr,
        items: Rc<Vec<Value<'a>>>,
        next: usize,
    },
    /// Evaluating the element of a `Yield`.
    Yield,
    /// Resolving the `show` of the elements of a shown list.
    ShowListMethod { items: Rc<Vec<Value<'a>>> },
    /// Showing the element before `next` of a shown list.
    ShowList {
        show: Value<'a>,
        items: Rc<Vec<Value<'a>>>,
        next: usize,
        text: String,
    },
    /// Resolving the `show` of the part `next` of a shown tuple or record.
    ShowPartMethod { shown: Shown<'a>, next: usize },
    /// Showing the part `next` of a shown tuple or record.
    ShowPart { shown: Shown<'a>, next: usize },
    /// Higher-order pure `List` combinator continuation.
    List(Box<ListStep<'a>>),
    /// Evaluating scrutinee of `ExprKind::Match`.
    MatchScrutinee { arms: &'a [Arm] },
    /// Evaluating an arm guard of `ExprKind::Match` (`frame.env` holds `outer_env`).
    MatchGuard {
        scrutinee: Value<'a>,
        body: &'a Expr,
        rest: &'a [Arm],
        arm_env: Env<'a>,
    },
}

pub(super) enum Control<'a> {
    Eval { expr: &'a Expr, env: Env<'a> },
    Return(Value<'a>),
}
