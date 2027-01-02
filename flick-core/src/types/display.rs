//! Types as diagnostics show them, in source syntax.

mod captured;
mod checker;
mod index;
mod rows;
mod tokens;

use tokens::TypeSink;
pub use tokens::{TypeToken, show_kind_tokens, show_signature_tokens, show_type_tokens};

use crate::numeric::NumLang;
use crate::syntax::fields::FieldMode;
use crate::types::Elem;

use super::Checker;
use super::regions::{has_live, strip_elided, strip_live};
use super::shown::short_form;
#[cfg(test)]
use super::ty::Row;
use super::ty::{Binder, Effects, Ownership, Type};
use super::unify::Store;
use crate::numeric::default_num;

/// A closed type, as an interface stores it, in source syntax.
pub fn show_type(t: &Type) -> String {
    let t = &strip_elided(t);
    let stripped;
    let t = if has_live(t) {
        stripped = strip_live(t);
        &stripped
    } else {
        t
    };
    let store = Store::default();
    let mut out = String::new();
    Printer {
        store: &store,
        naming: Naming::Short,
        zero: false,
    }
    .print(t, Prec::Top, &mut out);
    out
}

/// A declared or inferred type as a reader sees it, without what a signature
/// written that way gets back (`shown`). A parameter or a field on its own
/// keeps its `forall`: use [`show_type`] for those.
pub fn show_signature(t: &Type) -> String {
    let t = &strip_elided(t);
    let stripped;
    let t = if has_live(t) {
        stripped = strip_live(t);
        &stripped
    } else {
        t
    };
    let store = Store::default();
    let mut out = String::new();
    Printer {
        store: &store,
        naming: Naming::Short,
        zero: true,
    }
    .print(&short_form(t, &store), Prec::Top, &mut out);
    out
}

/// Formats `t` as a source-ready signature, qualifying non-`Prelude`, non-`Repl.*`
/// constructors and row elements with their defining module (e.g. `Host.Console`,
/// `File.ReadError`) so generated `.fl` modules typecheck without `exposing (..)`.
pub(crate) fn show_signature_external_qualified(t: &Type) -> String {
    let t = &strip_elided(t);
    let stripped;
    let t = if has_live(t) {
        stripped = strip_live(t);
        &stripped
    } else {
        t
    };
    let store = Store::default();
    let mut out = String::new();
    Printer {
        store: &store,
        naming: Naming::ExternalQualified,
        zero: true,
    }
    .print(&short_form(t, &store), Prec::Top, &mut out);
    out
}

/// `t` with each constructor written with its module.
#[cfg(test)]
pub(super) fn show_type_qualified(t: &Type) -> String {
    let t = &strip_elided(t);
    let store = Store::default();
    let mut out = String::new();
    Printer {
        store: &store,
        naming: Naming::Qualified,
        zero: true,
    }
    .print(t, Prec::Top, &mut out);
    out
}

#[derive(Clone, Copy)]
enum Naming<'s, 'c> {
    /// Unqualified constructor names.
    Short,
    /// Every constructor qualified with its defining module.
    Qualified,
    /// Qualify constructors from external non-`Prelude` modules for generated source.
    ExternalQualified,
    /// Every constructor and omitted row element named as the current module
    /// can write it in source.
    InScope(&'s Checker<'c>),
    /// Short outside service and error rows; in-scope inside them.
    RowInScope(&'s Checker<'c>),
}

#[derive(Clone, Copy)]
struct Printer<'s, 'c> {
    store: &'s Store,
    naming: Naming<'s, 'c>,
    /// Writes `^{}` on a later stage. The short form has only those that say
    /// something: without it, the stage would hold what its parameters hold.
    zero: bool,
}

impl Printer<'_, '_> {
    fn row_printer(&self) -> Self {
        let naming = match self.naming {
            Naming::RowInScope(checker) => Naming::InScope(checker),
            other => other,
        };
        Printer { naming, ..*self }
    }

    fn print_con<S: TypeSink>(&self, module: &str, name: &str, out: &mut S) {
        match self.naming {
            Naming::Qualified if !module.is_empty() => {
                out.push_ref(&format!("{module}.{name}"), module, name);
            }
            Naming::ExternalQualified
                if !module.is_empty() && module != "Prelude" && !module.starts_with("Repl.") =>
            {
                out.push_ref(&format!("{module}.{name}"), module, name);
            }
            Naming::InScope(checker) => {
                let written = checker.written_type_name(module, name);
                out.push_ref(&written, module, name);
            }
            Naming::Short
            | Naming::Qualified
            | Naming::ExternalQualified
            | Naming::RowInScope(_) => out.push_ref(name, module, name),
        }
    }

    fn print<S: TypeSink>(&self, t: &Type, prec: Prec, out: &mut S) {
        let parens = |needed: bool, out: &mut S, f: &mut dyn FnMut(&mut S)| {
            if needed {
                out.push_char('(');
            }
            f(out);
            if needed {
                out.push_char(')');
            }
        };
        match t {
            Type::Con { module, name } if let Some(binder) = module.strip_prefix("$exists:") => {
                out.push_var(binder);
                out.push_punct(".");
                out.push_str(name);
            }
            Type::Con { module, name } if name.ends_with("$Dict") => {
                self.print_dictionary_name(module, name, out);
            }
            Type::Con { module, name } => self.print_con(module, name, out),
            Type::Var(name) if name.ends_with("$Dict") => self.print_dictionary_name("", name, out),
            Type::Var(name) => out.push_var(name),
            Type::Symbol(label) => out.push_literal(&format!("{label:?}")),
            Type::Index(index) => self.print_index(index, prec, out),
            Type::Skolem(s) => out.push_var(self.store.skolem_name(*s)),
            // a number literal's type is `Int`, or `Float` with a fraction,
            // unless something says otherwise
            Type::Meta(meta)
                if meta
                    .inference_type_root()
                    .is_some_and(|m| self.store.is_numeric(m)) =>
            {
                let name = default_num(self.store.is_fractional(meta.root())).name();
                out.push_ref(name, "Prelude", name);
            }
            Type::Meta(_) => out.push_punct("_"),
            Type::Error => out.push_punct("?"),
            Type::App { .. } => self.print_slot_or_app(t, prec, out),
            Type::Fun {
                param_name,
                param,
                effects,
                stage: _,
                result,
            } => self.print_fun(
                param_name.as_deref(),
                param,
                effects.as_deref(),
                result,
                prec,
                out,
            ),
            Type::Erased(inner) => self.print_erased(inner, prec, out),
            Type::Tuple(items) => self.print_tuple(items, out),
            Type::Row(row)
                if row.entries.iter().all(|(l, _)| {
                    l.name().is_none_or(|name| name.contains('.'))
                        && !matches!(l, Elem::Live | Elem::Provided(_) | Elem::ProvidedAny)
                }) =>
            {
                self.print_effect_row(t, row, out);
            }
            Type::Record(row) | Type::Row(row) => self.print_fields(row, out),
            Type::Union(a, b) => parens(prec >= Prec::Arg, out, &mut |out| {
                self.print(a, Prec::App, out);
                out.push_punct(" + ");
                self.print(b, Prec::App, out);
            }),
            Type::Without { row, gone } => {
                if gone.iter().all(Elem::is_provided_exclusion) {
                    self.print(row, prec, out);
                } else {
                    out.push_char('{');
                    self.print_row_items(t, out);
                    out.push_char('}');
                }
            }
            Type::Captured { ty, captures, .. } | Type::Bounded { ty, captures } => {
                self.print_captured(ty, captures, prec, out);
            }
            Type::Forall {
                vars,
                constraints,
                body,
            } => parens(prec > Prec::Top, out, &mut |out| {
                self.print_forall(vars, constraints, body, out);
            }),
            Type::Exists {
                binder,
                contract,
                body,
                ..
            } => self.print_exists(binder, contract, body, prec, out),
        }
    }

    fn print_slot_or_app<S: TypeSink>(&self, t: &Type, prec: Prec, out: &mut S) {
        let (mode, inner) = super::local_storage::slot_parts(t);
        match mode {
            FieldMode::Plain if let Some(region) = super::local_storage::state_region(t) => {
                out.push_keyword("mut");
                out.push_str(" ");
                self.print(region, Prec::Arg, out);
            }
            FieldMode::Plain => self.print_app(t, prec, out),
            FieldMode::Mutable => {
                out.push_keyword("mut");
                out.push_str(" ");
                self.print(inner, Prec::Arg, out);
            }
            FieldMode::Atomic => {
                out.push_keyword("atomic");
                out.push_str(" ");
                self.print(inner, Prec::Arg, out);
            }
        }
    }

    fn print_tuple<S: TypeSink>(&self, items: &[Type], out: &mut S) {
        out.push_char('(');
        for (i, item) in items.iter().enumerate() {
            if i > 0 {
                out.push_punct(", ");
            }
            self.print(item, Prec::Top, out);
        }
        out.push_char(')');
    }

    fn print_fun<S: TypeSink>(
        &self,
        param_name: Option<&str>,
        param: &Type,
        effects: Option<&Effects>,
        result: &Type,
        prec: Prec,
        out: &mut S,
    ) {
        let needs_parens = prec >= Prec::App;
        if needs_parens {
            out.push_char('(');
        }
        if let Some(name) = param_name {
            if let Type::Erased(inner) = param {
                out.push_keyword("erased");
                out.push_str(" ");
                out.push_punct("(");
                out.push_var(name);
                out.push_punct(" : ");
                self.print(inner, Prec::Top, out);
                out.push_char(')');
            } else {
                out.push_char('(');
                out.push_var(name);
                out.push_punct(" : ");
                self.print(param, Prec::Top, out);
                out.push_char(')');
            }
        } else {
            self.print(param, Prec::App, out);
        }
        match effects {
            None => out.push_punct(" -> "),
            Some(e) if is_empty(&e.services) && is_empty(&e.errors) => out.push_punct(" -> "),
            Some(e) => {
                out.push_punct(" ->{");
                if !is_empty(&e.services) {
                    self.print_row_items(&e.services, out);
                }
                if !is_empty(&e.errors) {
                    out.push_punct("; ");
                    self.print_row_items(&e.errors, out);
                }
                out.push_punct("} ");
            }
        }
        self.print_result(result, out);
        if needs_parens {
            out.push_char(')');
        }
    }

    fn print_app<S: TypeSink>(&self, t: &Type, prec: Prec, out: &mut S) {
        let (head, args) = t.spine();
        let needs_parens = prec >= Prec::Arg;
        if needs_parens {
            out.push_char('(');
        }
        self.print(head, Prec::App, out);
        for arg in &args {
            out.push_char(' ');
            self.print(arg, Prec::Arg, out);
        }
        if needs_parens {
            out.push_char(')');
        }
    }

    fn print_dictionary_name<S: TypeSink>(&self, module: &str, name: &str, out: &mut S) {
        let Some(class) = name.strip_suffix("$Dict") else {
            return;
        };
        match self.naming {
            Naming::InScope(checker) if !module.is_empty() => {
                let written = checker.written_type_name(module, name);
                out.push_ref(&written, module, class);
            }
            Naming::Qualified if !module.is_empty() => {
                out.push_ref(&format!("{module}.{class}.Dict"), module, class);
            }
            _ => {
                out.push_ref(&format!("{class}.Dict"), module, class);
            }
        }
    }

    /// What an arrow gives, which may be a later stage that holds nothing.
    fn print_result<S: TypeSink>(&self, result: &Type, out: &mut S) {
        match result {
            Type::Captured { ty, captures, .. }
                if self.zero && is_empty(captures) && matches!(**ty, Type::Fun { .. }) =>
            {
                self.print(ty, Prec::Arg, out);
                out.push_punct("^{}");
            }
            _ => self.print(result, Prec::Top, out),
        }
    }

    fn print_forall<S: TypeSink>(
        &self,
        vars: &[Binder],
        constraints: &[Type],
        body: &Type,
        out: &mut S,
    ) {
        if !vars.is_empty() {
            out.push_keyword("forall");
            for v in vars {
                match v.ownership {
                    Ownership::Unrestricted => {
                        out.push_char(' ');
                        out.push_var(&v.name);
                    }
                    Ownership::Affine => {
                        out.push_str(" ");
                        out.push_char('(');
                        out.push_keyword("affine");
                        out.push_char(' ');
                        out.push_var(&v.name);
                        out.push_char(')');
                    }
                    Ownership::Linear => {
                        out.push_str(" ");
                        out.push_char('(');
                        out.push_keyword("linear");
                        out.push_char(' ');
                        out.push_var(&v.name);
                        out.push_char(')');
                    }
                }
            }
            out.push_punct(". ");
        }
        match constraints {
            [] => {}
            [one] => {
                self.print(one, Prec::App, out);
                out.push_punct(" => ");
            }
            many => {
                out.push_char('(');
                for (i, c) in many.iter().enumerate() {
                    if i > 0 {
                        out.push_punct(", ");
                    }
                    self.print(c, Prec::Top, out);
                }
                out.push_punct(") => ");
            }
        }
        self.print(body, Prec::Top, out);
    }
}

fn is_empty(t: &Type) -> bool {
    matches!(t, Type::Row(r) if r.entries.is_empty() && r.tail.is_none())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Prec {
    Top,
    /// Head of an application or left of an arrow.
    App,
    /// Argument of an application.
    Arg,
}

#[cfg(test)]
#[path = "display_tests.rs"]
mod tests;
