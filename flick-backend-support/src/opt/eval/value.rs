//! Runtime value domain and immutable lexical/dictionary environments for
//! the bounded portable-IR evaluator.

use std::cmp::Ordering;
use std::rc::Rc;
use std::str::Chars;

use flick_ir::{Constructor, Expr, ExprKind, InlineHint, Param, Pat, Stmt};

use super::{EvalBudget, StopReason};

/// Accounting cost in bytes per slot in a composite value (tuple, list, constructor).
pub(super) const SLOT_BYTES: u32 = 8;
/// Accounting cost in bytes per field in a record or dictionary value.
pub(super) const FIELD_BYTES: u32 = 16;
/// Accounting cost in bytes for constructing a closure or method value.
pub(super) const CLOSURE_BYTES: u32 = 32;

/// Concrete value produced by bounded evaluation of portable Flick IR.
///
/// Internal values such as [`Value::Callable`], [`Value::Dict`],
/// [`Value::OpaqueGlobal`], and lone-surrogate [`Value::Utf16`] may be consumed
/// by enclosing computations without being materialized into IR.
#[derive(Debug, Clone)]
pub enum Value<'a> {
    Unit,
    Bool(bool),
    Int(i32),
    Int8(i8),
    Int16(i16),
    Int64(i64),
    UInt8(u8),
    UInt16(u16),
    UInt32(u32),
    UInt64(u64),
    Float(f64),
    Float32(f32),
    BigInt(i128),
    /// Valid UTF-8 string value.
    String(Rc<str>),
    /// Exact UTF-16 code units (supports target primitives like `String.slice`
    /// that may produce lone surrogates internally without materializing).
    Utf16(Rc<Vec<u16>>),
    /// Constructor value (partially or fully applied).
    Con {
        ctor: Rc<Constructor>,
        args: Rc<Vec<Value<'a>>>,
        dicts: Rc<Vec<DictValue<'a>>>,
    },
    Tuple(Rc<Vec<Value<'a>>>),
    List(Rc<Vec<Value<'a>>>),
    /// Record fields preserved in exact source order.
    Record(Rc<Vec<(Rc<str>, Value<'a>)>>),
    /// Lexical closure, built-in class method, or reviewed target primitive.
    Callable(Rc<Callable<'a>>),
    /// Resolved class dictionary evidence (boxed in `Rc` to keep `Value` compact).
    Dict(Rc<DictValue<'a>>),
    /// Inert reference to a global without an available pure Flick IR body.
    OpaqueGlobal,
}

/// Where the code of a definition may be written.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Copying {
    /// Into any module: it is the module's own, or names only what its own exports.
    Anywhere,
    /// Into a module that sees all it names.
    WhereVisible,
    /// Nowhere: `@inline never` keeps a call of it a call.
    Never,
}

impl Copying {
    /// For a definition with this hint, which `exported` offers to every module.
    pub fn of(inline: Option<InlineHint>, exported: bool) -> Self {
        match inline {
            Some(InlineHint::Never) => Copying::Never,
            _ if exported => Copying::Anywhere,
            _ => Copying::WhereVisible,
        }
    }
}

/// Payload for [`Value::Callable`], unifying closures, built-in methods, and
/// reviewed target primitives under a single `Rc` monomorphization.
#[derive(Debug, Clone)]
pub enum Callable<'a> {
    /// Lexical closure capturing its defining environment (outside `rec_group`,
    /// avoiding reference cycles).
    Closure {
        env: Env<'a>,
        dict_params: &'a [String],
        params: &'a [Param],
        body: &'a Expr,
        /// Non-empty when bound as part of a mutually recursive `Stmt::Fun` group.
        rec_group: &'a [Stmt],
        /// Where its code may be written, as its definition says.
        copying: Copying,
        /// What names it, when it is a definition without type parameters.
        named: Option<&'a Expr>,
    },
    /// Partially or freshly bound built-in class method awaiting arguments.
    Method {
        dict: DictValue<'a>,
        name: Rc<str>,
        args: Rc<Vec<Value<'a>>>,
    },
    /// Partially applied reviewed target primitive awaiting remaining arguments.
    Primitive {
        module: Rc<str>,
        name: Rc<str>,
        arity: usize,
        dicts: Rc<Vec<DictValue<'a>>>,
        args: Rc<Vec<Value<'a>>>,
    },
}

/// Resolved class dictionary evidence inside the evaluator.
#[derive(Debug, Clone)]
pub enum DictValue<'a> {
    /// Known class instance applied to resolved context dictionaries.
    Instance {
        module: Rc<str>,
        name: Rc<str>,
        args: Rc<Vec<DictValue<'a>>>,
    },
    /// Superclass projection of a resolved dictionary.
    Super {
        dict: Rc<DictValue<'a>>,
        class: Rc<str>,
    },
    /// Named top-level dictionary value (`Dict::Value`).
    Value { module: Rc<str>, name: Rc<str> },
    /// Explicitly constructed dictionary record (`ExprKind::Dictionary`).
    Record(Rc<Vec<(Rc<str>, Value<'a>)>>),
    /// The compiler-owned instance of `class` for a tuple or a record, over
    /// the dictionaries of its parts: by position, or by label in UTF-16 order.
    Structural {
        class: Rc<str>,
        fields: Rc<Vec<DictValue<'a>>>,
    },
}

/// Immutable persistent environment mapping lexical names and `Dict::Given`
/// names in disjoint namespaces (distinguished by `is_dict`).
#[derive(Debug, Clone, Default)]
pub struct Env<'a> {
    head: Option<Rc<EnvNode<'a>>>,
    /// `true` when this environment belongs to a called definition (`Global`,
    /// `Instance` method, or local polymorphic `Stmt::Fun`) rather than the
    /// enclosing item currently being visited.
    from_def: bool,
    #[cfg(feature = "typed-ir")]
    type_subst: Option<Rc<Vec<(String, flick_ir::TypeRef)>>>,
}

#[derive(Debug)]
struct EnvNode<'a> {
    name: Rc<str>,
    is_dict: bool,
    /// `None` explicitly shadows an outer local binding with a dynamic/unknown local.
    value: Option<Value<'a>>,
    next: Option<Rc<EnvNode<'a>>>,
}

impl<'a> Env<'a> {
    #[inline(never)]
    fn push(&self, name: Rc<str>, is_dict: bool, value: Option<Value<'a>>) -> Self {
        Env {
            head: Some(Rc::new(EnvNode {
                name,
                is_dict,
                value,
                next: self.head.clone(),
            })),
            from_def: self.from_def,
            #[cfg(feature = "typed-ir")]
            type_subst: self.type_subst.clone(),
        }
    }

    /// Creates a fresh environment for entering an external or top-level
    /// definition with composed type-variable instantiations.
    #[cfg(feature = "typed-ir")]
    pub(super) fn for_def(pairs: Vec<(String, flick_ir::TypeRef)>) -> Self {
        Env {
            head: None,
            from_def: true,
            type_subst: (!pairs.is_empty()).then(|| Rc::new(pairs)),
        }
    }

    #[cfg(not(feature = "typed-ir"))]
    pub(super) fn for_def() -> Self {
        Env {
            head: None,
            from_def: true,
        }
    }

    /// Marks `self` as originating from a separate polymorphic definition scope.
    #[must_use]
    pub(super) fn mark_from_def(&self) -> Self {
        Env {
            head: self.head.clone(),
            from_def: true,
            #[cfg(feature = "typed-ir")]
            type_subst: self.type_subst.clone(),
        }
    }

    pub(super) fn is_from_def(&self) -> bool {
        self.from_def
    }

    #[cfg(feature = "typed-ir")]
    pub(super) fn compose_types(
        &self,
        params: &[String],
        args: &[flick_ir::TypeRef],
    ) -> Vec<(String, flick_ir::TypeRef)> {
        if params.is_empty() || params.len() != args.len() {
            return Vec::new();
        }
        let Some(outer) = &self.type_subst else {
            return params.iter().cloned().zip(args.iter().cloned()).collect();
        };
        let mut interner = flick_ir::TypeInterner::new();
        let outer_pairs: Vec<(&str, &flick_ir::TypeRef)> =
            outer.iter().map(|(k, v)| (k.as_str(), v)).collect();
        params
            .iter()
            .zip(args)
            .map(|(p, a)| (p.clone(), a.substitute(&outer_pairs, &mut interner)))
            .collect()
    }

    #[cfg(feature = "typed-ir")]
    pub(super) fn instantiate_type(&self, ty: &flick_ir::TypeRef) -> flick_ir::TypeRef {
        let Some(outer) = &self.type_subst else {
            return ty.clone();
        };
        let mut interner = flick_ir::TypeInterner::new();
        let outer_pairs: Vec<(&str, &flick_ir::TypeRef)> =
            outer.iter().map(|(k, v)| (k.as_str(), v)).collect();
        ty.substitute(&outer_pairs, &mut interner)
    }

    #[cfg(feature = "typed-ir")]
    pub(super) fn type_subst(&self) -> Option<&[(String, flick_ir::TypeRef)]> {
        self.type_subst.as_deref().map(Vec::as_slice)
    }

    #[must_use]
    pub fn with(&self, name: Rc<str>, value: Value<'a>) -> Self {
        self.push(name, false, Some(value))
    }

    #[must_use]
    pub(super) fn with_dict(&self, name: Rc<str>, dict: DictValue<'a>) -> Self {
        self.push(name, true, Some(Value::Dict(Rc::new(dict))))
    }

    /// Explicitly marks `name` as dynamically bound (shadowing any outer static value).
    #[must_use]
    pub fn shadow(&self, name: Rc<str>) -> Self {
        self.push(name, false, None)
    }

    /// Merges dictionary entries from `dicts` onto `self` (used only at `evaluate` entry).
    pub(super) fn merge_dicts(&self, dicts: &DictEnv<'a>) -> Self {
        let mut items = Vec::new();
        let mut cursor = dicts.0.head.as_deref();
        while let Some(node) = cursor {
            if node.is_dict
                && let Some(val) = &node.value
            {
                items.push((Rc::clone(&node.name), val.clone()));
            }
            cursor = node.next.as_deref();
        }
        let mut out = self.clone();
        while let Some((name, val)) = items.pop() {
            out = out.push(name, true, Some(val));
        }
        out
    }

    fn lookup(
        &self,
        name: &str,
        is_dict: bool,
        budget: &mut EvalBudget,
    ) -> Result<Option<&Value<'a>>, StopReason> {
        let mut cursor = &self.head;
        let mut hops: u32 = 0;
        while let Some(node) = cursor {
            hops += 1;
            if hops.is_multiple_of(8) {
                budget.charge_steps(1)?;
            }
            if node.is_dict == is_dict && &*node.name == name {
                return Ok(node.value.as_ref());
            }
            cursor = &node.next;
        }
        Ok(None)
    }

    /// Looks up lexical local `name`, charging steps before traversing deep lexical chains.
    pub(super) fn get(
        &self,
        name: &str,
        budget: &mut EvalBudget,
    ) -> Result<Option<&Value<'a>>, StopReason> {
        self.lookup(name, false, budget)
    }

    /// Looks up `Dict::Given(name)`, charging steps before traversing deep chains.
    pub(super) fn get_dict(
        &self,
        name: &str,
        budget: &mut EvalBudget,
    ) -> Result<Option<&DictValue<'a>>, StopReason> {
        match self.lookup(name, true, budget)? {
            Some(Value::Dict(d)) => Ok(Some(d)),
            _ => Ok(None),
        }
    }

    /// Non-budgeted lookup used during static walker analysis (bounded by lexical scope).
    pub(super) fn peek(&self, name: &str) -> Option<&Value<'a>> {
        let mut cursor = &self.head;
        while let Some(node) = cursor {
            if !node.is_dict && &*node.name == name {
                return node.value.as_ref();
            }
            cursor = &node.next;
        }
        None
    }

    /// Returns `true` when `name` is explicitly shadowed as an in-scope dynamic
    /// local of the enclosing item.
    pub(super) fn is_shadowed_local(&self, name: &str) -> bool {
        let mut cursor = &self.head;
        while let Some(node) = cursor {
            if !node.is_dict && &*node.name == name {
                return node.value.is_none();
            }
            cursor = &node.next;
        }
        false
    }

    /// Non-budgeted dictionary lookup used during closure materialization.
    pub(super) fn peek_dict(&self, name: &str) -> Option<&DictValue<'a>> {
        let mut cursor = &self.head;
        while let Some(node) = cursor {
            if node.is_dict && &*node.name == name {
                return match node.value.as_ref() {
                    Some(Value::Dict(d)) => Some(d),
                    _ => None,
                };
            }
            cursor = &node.next;
        }
        None
    }

    /// Extends `self` (the lexical environment *outside* the group) with all
    /// validated mutually recursive siblings in `group`.
    pub(super) fn with_rec_group(&self, group: &'a [Stmt]) -> Self {
        let mut env = self.clone();
        for stmt in group {
            if let Stmt::Fun {
                name,
                rec: true,
                dicts,
                value,
                ..
            } = stmt
                && let ExprKind::Lambda { params, body } = &value.kind
            {
                let closure = Value::Callable(Rc::new(Callable::Closure {
                    env: self.clone(),
                    dict_params: dicts.as_slice(),
                    params: params.as_slice(),
                    body: body.as_ref(),
                    rec_group: group,
                    copying: Copying::WhereVisible,
                    named: None,
                }));
                env = env.with(rc_str(name), closure);
            }
        }
        env
    }
}

/// Immutable persistent dictionary environment mapping `Dict::Given` names to resolved dictionaries.
#[derive(Debug, Clone, Default)]
pub struct DictEnv<'a>(Env<'a>);

impl<'a> DictEnv<'a> {
    #[must_use]
    pub fn with(&self, name: Rc<str>, dict: DictValue<'a>) -> Self {
        DictEnv(self.0.with_dict(name, dict))
    }

    pub(super) fn is_empty(&self) -> bool {
        self.0.head.is_none()
    }
}

/// Parses canonical IR `BigInt` digits (including an optional leading `-`) into `i128`.
pub(super) use fln_literals::bigint_signed_digits_value as bigint_value;

/// Outlined linear field lookup shared across record projection, equality,
/// pattern matching, and dictionary method dispatch.
#[inline(never)]
pub(super) fn find_field<'f, 'a>(
    fields: &'f [(Rc<str>, Value<'a>)],
    label: &str,
) -> Option<&'f Value<'a>> {
    for (k, v) in fields {
        if &**k == label {
            return Some(v);
        }
    }
    None
}

/// Outlined `Rc<str>` constructor avoiding repeated `allocate_for_slice` inlining
/// and avoiding `<Rc<str> as From<String>>` monomorphization in browser WASM.
#[inline(never)]
pub(super) fn rc_str(s: &str) -> Rc<str> {
    Rc::from(s)
}

#[inline(never)]
pub(super) fn empty_values<'a>() -> Rc<Vec<Value<'a>>> {
    Rc::new(Vec::new())
}

#[inline(never)]
pub(super) fn empty_dicts<'a>() -> Rc<Vec<DictValue<'a>>> {
    Rc::new(Vec::new())
}

#[inline(never)]
pub(super) fn empty_fields<'a>() -> Rc<Vec<(Rc<str>, Value<'a>)>> {
    Rc::new(Vec::new())
}

/// Unified UTF-16 code-unit stream over either a UTF-8 `&str` or a `&[u16]`.
pub(super) enum Utf16Source<'a> {
    Utf8 {
        chars: Chars<'a>,
        pending_low: Option<u16>,
    },
    Units(&'a [u16]),
}

impl<'a> Utf16Source<'a> {
    pub(super) fn from_str(s: &'a str) -> Self {
        Utf16Source::Utf8 {
            chars: s.chars(),
            pending_low: None,
        }
    }

    pub(super) fn from_units(units: &'a [u16]) -> Self {
        Utf16Source::Units(units)
    }

    pub(super) fn next_unit(&mut self) -> Option<u16> {
        match self {
            Utf16Source::Utf8 { chars, pending_low } => {
                if let Some(low) = pending_low.take() {
                    return Some(low);
                }
                let ch = chars.next()?;
                let mut buf = [0_u16; 2];
                let enc = ch.encode_utf16(&mut buf);
                if enc.len() == 2 {
                    *pending_low = Some(enc[1]);
                }
                Some(enc[0])
            }
            Utf16Source::Units(units) => {
                let (&first, rest) = units.split_first()?;
                *units = rest;
                Some(first)
            }
        }
    }
}

pub(super) fn cmp_utf16(mut a: Utf16Source<'_>, mut b: Utf16Source<'_>) -> Ordering {
    loop {
        match (a.next_unit(), b.next_unit()) {
            (Some(x), Some(y)) => {
                let ord = x.cmp(&y);
                if ord != Ordering::Equal {
                    return ord;
                }
            }
            (None, None) => return Ordering::Equal,
            (None, Some(_)) => return Ordering::Less,
            (Some(_), None) => return Ordering::Greater,
        }
    }
}

pub(super) fn eq_utf16(a: Utf16Source<'_>, b: Utf16Source<'_>) -> bool {
    cmp_utf16(a, b) == Ordering::Equal
}

/// Iteratively visits `root` and every nested sub-pattern without host recursion.
pub(super) fn walk_pat<'a>(root: &'a Pat, f: &mut dyn FnMut(&'a Pat)) {
    let mut stack = vec![root];
    while let Some(pat) = stack.pop() {
        f(pat);
        match pat {
            Pat::Wild | Pat::Bind(_) | Pat::Lit(_) => {}
            Pat::Tuple(items) | Pat::Con(_, items) | Pat::Or(items) => {
                for item in items {
                    stack.push(item);
                }
            }
            Pat::List(items, rest) => {
                for item in items {
                    stack.push(item);
                }
                if let Some(rest) = rest {
                    stack.push(rest);
                }
            }
            Pat::Record(fields) => {
                for (_, p) in fields {
                    stack.push(p);
                }
            }
            Pat::As(inner, _) => stack.push(inner),
        }
    }
}

/// Visits every pattern directly attached to `e` (optionally including `Lambda` params).
pub(super) fn each_expr_pat<'a>(e: &'a Expr, include_lambda: bool, f: &mut dyn FnMut(&'a Pat)) {
    match &e.kind {
        ExprKind::Match(_, arms) => {
            for arm in arms {
                f(&arm.pat);
            }
        }
        ExprKind::Handle(h) => {
            for arm in &h.errors {
                f(&arm.pat);
            }
        }
        ExprKind::Each { pat, .. } => f(pat),
        ExprKind::Block(stmts, _) => {
            for stmt in stmts {
                if let Stmt::Let { pat, .. } = stmt {
                    f(pat);
                }
            }
        }
        ExprKind::Lambda { params, .. } if include_lambda => {
            for p in params {
                f(&p.pat);
            }
        }
        _ => {}
    }
}

/// Computes exact decimal string byte length of an `i128` without allocating.
pub(super) fn bigint_byte_len(n: i128) -> u32 {
    if n == 0 {
        return 1;
    }
    let sign = u32::from(n < 0);
    let mut mag = n.unsigned_abs();
    let mut digits = 0_u32;
    while mag > 0 {
        mag /= 10;
        digits += 1;
    }
    sign + digits
}
