//! Engine-independent printable value tree and type metadata for REPL output.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use crate::iface::{Decl, Interface, Namespace};
use crate::project::Compilation;
use crate::types::lang::{self, Lang};
use crate::types::{Form, Row, Type, builtins};

/// Extraction limits that keep REPL printing responsive on large or deeply
/// nested values.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct PrintLimits {
    /// Maximum nesting depth before substituting `…`.
    pub max_depth: usize,
    /// Maximum elements extracted from a list before truncating with `… (N more)`.
    pub max_list_items: usize,
    /// Maximum fields extracted from a record before truncating with `… (N more)`.
    pub max_record_fields: usize,
}

impl Default for PrintLimits {
    fn default() -> Self {
        Self {
            max_depth: 16,
            max_list_items: 100,
            max_record_fields: 64,
        }
    }
}

/// Formatting configuration for [`super::format_value`] and [`super::format_printable`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PrintOptions {
    /// Target line width in columns for `flick-pretty`.
    pub width: usize,
    /// Whether to emit semantic ANSI color escapes (TTY only).
    pub color: bool,
    /// Structural extraction limits.
    pub limits: PrintLimits,
}

impl Default for PrintOptions {
    fn default() -> Self {
        Self {
            width: 80,
            color: false,
            limits: PrintLimits::default(),
        }
    }
}

impl PrintOptions {
    /// Plain, uncolored formatting at the default width (80 columns).
    #[must_use]
    pub fn plain() -> Self {
        Self::default()
    }

    /// Sets the target layout width in columns.
    #[must_use]
    pub const fn with_width(mut self, width: usize) -> Self {
        self.width = width;
        self
    }

    /// Enables or disables semantic ANSI coloring.
    #[must_use]
    pub const fn with_color(mut self, color: bool) -> Self {
        self.color = color;
        self
    }

    /// Sets extraction limits.
    #[must_use]
    pub const fn with_limits(mut self, limits: PrintLimits) -> Self {
        self.limits = limits;
        self
    }
}

/// Engine-independent printable view of a runtime Flick value.
///
/// Any execution backend (`flick-vm`, JS, Go, or an external component) produces this tree so the
/// REPL pretty-printer, width wrapping, truncation, cycle markers, and ANSI
/// color palette stay identical across backends.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum PrintableValue {
    Unit,
    Bool(bool),
    /// Numeric literal text (e.g. `"42"`, `"3.14"`, `"100n"`, `"7u8"`).
    Number(String),
    /// Raw string contents; escaped as a Flick string literal during printing.
    String(String),
    /// List elements plus count of omitted trailing elements (`0` when complete).
    List {
        items: Vec<PrintableValue>,
        truncated: usize,
    },
    /// Tuple elements (`(a, b)`).
    Tuple(Vec<PrintableValue>),
    /// Record fields in display order plus count of omitted trailing fields.
    Record {
        fields: Vec<(String, PrintableValue)>,
        truncated: usize,
    },
    /// Algebraic data type constructor (`Some (Ok 1)`, `None`).
    Constructor {
        name: String,
        fields: Vec<PrintableValue>,
    },
    /// Function or closure value (prints as `<function>`).
    Function,
    /// Unevaluated `Eff` task value (prints as `<task>`).
    Task,
    /// Mutable `Ref` cell (`ref <inner>`).
    Ref(Box<PrintableValue>),
    /// Opaque type or foreign runtime value (prints as `<TypeName>`).
    Opaque(String),
    /// Verbatim output from an explicit (non-derived) `Show` instance.
    Shown(String),
    /// Cycle back-edge through a `Ref` (prints as `<cycle>`).
    Cycle,
    /// Nesting depth limit reached (prints as `…`).
    Ellipsis,
}

/// Type metadata used during value extraction to hide opaque types from other
/// modules, expand transparent aliases, and push child types into containers
/// and constructors.
#[derive(Debug, Clone, Default)]
pub struct TypePrintContext {
    opaque_types: BTreeSet<(String, String)>,
    aliases: BTreeMap<(String, String), (Vec<String>, Type)>,
    constructors: BTreeMap<(String, String), Type>,
    current_module: String,
}

impl TypePrintContext {
    /// Collects opaque types, transparent aliases, and constructor schemes from
    /// built-in interfaces and `compilation`.
    #[must_use]
    pub fn from_compilation(compilation: &Compilation, current_module: &str) -> Self {
        let mut ctx = Self {
            current_module: current_module.to_owned(),
            ..Self::default()
        };
        for builtin in builtins() {
            ctx.learn_interface(builtin);
        }
        for compiled in &compilation.modules {
            ctx.learn_interface(&compiled.interface);
            ctx.learn_interface(&compiled.declarations);
        }
        ctx
    }

    /// Collects opaque types, transparent aliases, and constructor schemes from
    /// built-in interfaces and an explicit set of module [`Interface`]s.
    #[must_use]
    pub fn from_interfaces<'a>(
        interfaces: impl IntoIterator<Item = &'a Interface>,
        current_module: &str,
    ) -> Self {
        let mut ctx = Self {
            current_module: current_module.to_owned(),
            ..Self::default()
        };
        for builtin in builtins() {
            ctx.learn_interface(builtin);
        }
        for iface in interfaces {
            ctx.learn_interface(iface);
        }
        ctx
    }

    fn learn_interface(&mut self, iface: &Interface) {
        for export in &iface.exports {
            match export.entity.namespace {
                Namespace::Type => {
                    let key = (export.entity.module.clone(), export.entity.name.clone());
                    if is_builtin_structural_type(&key.0, &key.1) {
                        continue;
                    }
                    if let Some(def) = &export.definition {
                        match &def.form {
                            Form::Alias {
                                params,
                                body,
                                opaque: false,
                            } => {
                                self.aliases.insert(key, (params.clone(), body.clone()));
                                continue;
                            }
                            Form::Alias { opaque: true, .. } | Form::Nominal { .. } => {
                                self.opaque_types.insert(key);
                                continue;
                            }
                            Form::Adt { .. }
                            | Form::Error
                            | Form::Kind { .. }
                            | Form::KindMember
                            | Form::Service { .. }
                            | Form::Class { .. }
                            | Form::ModuleContract { .. }
                            | Form::ModuleSignature { .. }
                            | Form::TypeLet { .. } => {}
                        }
                    }
                    if matches!(export.decl, Decl::Opaque | Decl::Abstract) {
                        self.opaque_types.insert(key);
                    }
                }
                Namespace::Constructor => {
                    if let Some(scheme) = &export.scheme {
                        self.constructors.insert(
                            (export.entity.module.clone(), export.entity.name.clone()),
                            scheme.clone(),
                        );
                    }
                }
                Namespace::Value => {}
            }
        }
        for nested in iface.modules.values() {
            self.learn_interface(nested);
        }
    }

    /// Strips outer `Forall`/`Captured`/`Bounded` wrappers and expands
    /// transparent type aliases.
    #[must_use]
    pub fn normalize(&self, ty: &Type) -> Type {
        self.normalize_depth(ty, 0)
    }

    fn normalize_depth(&self, ty: &Type, depth: usize) -> Type {
        let stripped = strip_type_wrappers(ty);
        if depth >= 16 {
            return stripped.clone();
        }
        let (head, args) = stripped.spine();
        if let Type::Con { module, name } = head
            && let Some((params, body)) = self.aliases.get(&(module.to_string(), name.to_string()))
            && params.len() <= args.len()
        {
            let mut subst = BTreeMap::new();
            for (param, arg) in params.iter().zip(args.iter()) {
                subst.insert(param.clone(), (*arg).clone());
            }
            let expanded = subst_type(body, &subst);
            let mut applied = expanded;
            for extra in &args[params.len()..] {
                applied = Type::app(applied, (*extra).clone());
            }
            return self.normalize_depth(&applied, depth + 1);
        }
        stripped.clone()
    }

    /// Returns `Some(TypeName)` if `ty` is an opaque type from another module
    /// whose internal representation must not be leaked.
    #[must_use]
    pub fn opaque_type_name(&self, ty: &Type) -> Option<String> {
        let norm = self.normalize(ty);
        let (head, _) = norm.spine();
        let Type::Con { module, name } = head else {
            return None;
        };
        if module == &self.current_module || is_builtin_structural_type(module, name) {
            return None;
        }
        if self
            .opaque_types
            .contains(&(module.to_string(), name.to_string()))
        {
            Some(name.to_string())
        } else {
            None
        }
    }

    /// Extracts the element type `a` from `List a`.
    #[must_use]
    pub fn list_elem_type(&self, ty: &Type) -> Option<Type> {
        let norm = self.normalize(ty);
        let (head, args) = norm.spine();
        if head.is_lang(Lang::List) && args.len() == 1 {
            Some(args[0].clone())
        } else {
            None
        }
    }

    /// Extracts the inner type `a` from `Ref a`.
    #[must_use]
    pub fn ref_inner_type(&self, ty: &Type) -> Option<Type> {
        let norm = self.normalize(ty);
        let (head, args) = norm.spine();
        if head.is_lang(Lang::Ref) && args.len() == 1 {
            Some(args[0].clone())
        } else {
            None
        }
    }

    /// Extracts element types from a tuple type `(a, b, ...)`.
    #[must_use]
    pub fn tuple_elem_types(&self, ty: &Type) -> Option<Vec<Type>> {
        match self.normalize(ty) {
            Type::Tuple(items) => Some(items),
            _ => None,
        }
    }

    /// Looks up the type of field `label` in a record type `{ label : T; ... }`.
    #[must_use]
    pub fn record_field_type(&self, ty: &Type, label: &str) -> Option<Type> {
        let Type::Record(row) = self.normalize(ty) else {
            return None;
        };
        find_row_field(&row, label)
    }

    /// Computes instantiated parameter types for constructor `ctor_tag` (e.g.
    /// `"Prelude.Some"` or `"Repl.P1.Node"`) against the expected value type `ty`.
    #[must_use]
    pub fn constructor_field_types(&self, ty: &Type, ctor_tag: &str) -> Vec<Option<Type>> {
        let Some((module, name)) = ctor_tag.rsplit_once('.') else {
            return Vec::new();
        };
        let Some(scheme) = self.constructors.get(&(module.to_owned(), name.to_owned())) else {
            return Vec::new();
        };
        let (params, result_ty) = split_fun_params(strip_type_wrappers(scheme));
        if params.is_empty() {
            return Vec::new();
        }
        let norm_actual = self.normalize(ty);
        let mut subst = BTreeMap::new();
        match_type(result_ty, &norm_actual, &mut subst);
        params
            .into_iter()
            .map(|p| Some(subst_type(p, &subst)))
            .collect()
    }
}

/// Returns `true` for built-in types whose runtime representation is rendered
/// structurally (scalars, strings, lists, options, results, refs, tasks).
pub(crate) fn is_builtin_structural_type(module: &str, name: &str) -> bool {
    if lang::is(Lang::List, module, name)
        || lang::is(Lang::Ref, module, name)
        || lang::is(Lang::Eff, module, name)
        || lang::is(Lang::Unit, module, name)
        || lang::is(Lang::Bool, module, name)
        || lang::is(Lang::Int, module, name)
        || lang::is(Lang::Float, module, name)
        || lang::is(Lang::BigInt, module, name)
        || lang::is(Lang::String, module, name)
        || lang::is(Lang::Option, module, name)
        || lang::is(Lang::Result, module, name)
    {
        return true;
    }
    matches!(
        (module, name),
        (
            "Prelude",
            "Int8"
                | "Int16"
                | "Int64"
                | "UInt8"
                | "UInt16"
                | "UInt32"
                | "UInt64"
                | "Float32"
                | "Ordering"
        ) | ("Record", "ReadonlyRecord")
    )
}

fn strip_type_wrappers(mut ty: &Type) -> &Type {
    loop {
        match ty {
            Type::Forall { body, .. }
            | Type::Captured { ty: body, .. }
            | Type::Bounded { ty: body, .. } => ty = body,
            _ => return ty,
        }
    }
}

fn find_row_field(row: &Row, label: &str) -> Option<Type> {
    for (elem, ty) in &row.entries {
        if elem.name() == Some(label) {
            return Some(ty.clone());
        }
    }
    if let Some(tail) = &row.tail
        && let Type::Row(inner) = strip_type_wrappers(tail)
    {
        return find_row_field(inner, label);
    }
    None
}

fn split_fun_params(mut ty: &Type) -> (Vec<&Type>, &Type) {
    let mut params = Vec::new();
    while let Type::Fun { param, result, .. } = strip_type_wrappers(ty) {
        params.push(param.as_ref());
        ty = result.as_ref();
    }
    (params, strip_type_wrappers(ty))
}

fn match_type(pattern: &Type, actual: &Type, subst: &mut BTreeMap<String, Type>) {
    let pattern = strip_type_wrappers(pattern);
    let actual = strip_type_wrappers(actual);
    match (pattern, actual) {
        (Type::Var(name), other) => {
            subst.entry(name.clone()).or_insert_with(|| other.clone());
        }
        (Type::App { head: ph, arg: pa }, Type::App { head: ah, arg: aa }) => {
            match_type(ph, ah, subst);
            match_type(pa, aa, subst);
        }
        (Type::Tuple(ps), Type::Tuple(as_)) if ps.len() == as_.len() => {
            for (p, a) in ps.iter().zip(as_.iter()) {
                match_type(p, a, subst);
            }
        }
        (
            Type::Fun {
                param: pp,
                result: pr,
                ..
            },
            Type::Fun {
                param: ap,
                result: ar,
                ..
            },
        ) => {
            match_type(pp, ap, subst);
            match_type(pr, ar, subst);
        }
        _ => {}
    }
}

fn subst_type(ty: &Type, subst: &BTreeMap<String, Type>) -> Type {
    match ty {
        Type::Var(name) => subst.get(name).cloned().unwrap_or_else(|| ty.clone()),
        Type::App { head, arg } => Type::app(subst_type(head, subst), subst_type(arg, subst)),
        Type::Tuple(items) => Type::Tuple(items.iter().map(|t| subst_type(t, subst)).collect()),
        Type::Record(row) => Type::Record(subst_row(row, subst)),
        Type::Row(row) => Type::Row(subst_row(row, subst)),
        Type::Fun {
            param_name,
            param,
            effects,
            stage,
            result,
        } => Type::Fun {
            param_name: param_name.clone(),
            param: Box::new(subst_type(param, subst)),
            effects: effects.clone(),
            stage: *stage,
            result: Box::new(subst_type(result, subst)),
        },
        Type::Captured {
            ty: inner,
            captures,
            value,
            elided,
        } => Type::Captured {
            ty: Box::new(subst_type(inner, subst)),
            captures: Box::new(subst_type(captures, subst)),
            value: *value,
            elided: *elided,
        },
        Type::Bounded {
            ty: inner,
            captures,
        } => Type::Bounded {
            ty: Box::new(subst_type(inner, subst)),
            captures: Box::new(subst_type(captures, subst)),
        },
        Type::Forall {
            vars,
            constraints,
            body,
        } => {
            let mut inner_subst = subst.clone();
            for v in vars {
                inner_subst.remove(&v.name);
            }
            Type::Forall {
                vars: vars.clone(),
                constraints: constraints
                    .iter()
                    .map(|c| subst_type(c, &inner_subst))
                    .collect(),
                body: Box::new(subst_type(body, &inner_subst)),
            }
        }
        _ => ty.clone(),
    }
}

fn subst_row(row: &Row, subst: &BTreeMap<String, Type>) -> Row {
    Row {
        entries: row
            .entries
            .iter()
            .map(|(e, t)| (e.clone(), subst_type(t, subst)))
            .collect(),
        tail: row.tail.as_ref().map(|t| Box::new(subst_type(t, subst))),
        optional: row.optional.clone(),
        written: row.written.clone(),
    }
}
