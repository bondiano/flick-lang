//! The checker's schemes of the exports of the language package's modules
//! the sugar takes as terms of `Elab.Scheme` in Lean
//! (`formal/Formal/Elab/PreludeSchemes.lean`), and of modules of `std`
//! (`formal/Formal/Elab/StdSchemes.lean`), by the translation of the Prelude schemes with `CRow` qualifiers
//! (`docs/formal/elaboration.md`):
//!
//! 1. `(T ā)^q` is `T q ā` (`appQ`) for a type with hidden storage and for
//!    a variable over containers; data without storage drops `q`; a value
//!    bound `a^q` on a variable of the scheme is `a` with the bound
//!    `(a, q)` of the scheme (`Scheme.bd`), and a hidden qualifier on a type
//!    variable is dropped; `(A → B)^q` is `.arr φ A B q`, without `q` `.cnil`; an arrow
//!    with rows `{r; e}` is at the stage `R r e`; a row is a variable,
//!    `.cnil`, a named element `.rnm c t` or a union `.run`, also as an
//!    argument of a type.
//! 2. `∀v. a^v → …` of a parameter is instantiated `v := a`; any other
//!    variable of a `∀` stays a binder, `.all k t`.
//! 3. A qualifier in a negative position is a variable: a single variable
//!    of the checker stays itself at its first such position, the rest are
//!    new; a missing qualifier of a stored type is new.
//! 4. In a positive position a variable that qualified negative positions
//!    is what those arguments reach, left to right through `cun`: `q` and
//!    the variables of kind `CaptureRow` and `Region` its arguments reach of
//!    data, as rule 6 counts them; `q` and the new variables inside of a
//!    function.
//! 5. Binders: the class parameter, the checker's `∀` that remain in their
//!    order, then the new variables in the order they appear.
//! 6. Elision, as the checker reads a signature (`regions/live.rs` `elide`
//!    of flick-core): the row of each runtime arrow gets `Live` of what its
//!    parameter and those of the stages before it reach, the variables of
//!    kind `CaptureRow` and `Region` only; `Live C` is the capture row
//!    `.cun C .cnil` in the row. `Eff` drops its rows (rule 1), so its `Live`.
//!
//! A scheme the model cannot write is a line of the skipped list, with its
//! reason (`docs/formal/elaboration.md#the-scheme-generator-translated-only-the-sugar-names`).

pub(crate) mod elide;
mod tr;

use std::fmt::{self, Write};

use flick_core::iface::{Decl, Export};
use flick_core::implicit_packages::STD as STD_PACKAGE;
use flick_core::types::lang;
use flick_core::types::{self as fc, Kind, show_type};

pub use self::elide::{elide_schemes, elide_std_schemes};
use self::tr::{Tr, Ty, occurs};

/// Modules of one package whose exports the generator writes, in order.
pub(crate) struct Group {
    /// The package that owns them: `None` is the language's.
    package: Option<&'static str>,
    modules: &'static [&'static str],
    /// The package as the header of a file names it.
    title: &'static str,
}

/// What the elaboration names: the classes and hooks of the language's
/// Prelude, and `Flick.Seq`, the constants of ranges and `for`.
pub(crate) const LANGUAGE: Group = Group {
    package: None,
    modules: &["Prelude", "Flick.Seq"],
    title: "the language package",
};

/// Modules of `std`: no rule of the elaboration names them; their schemes
/// test the translation, and the model's elision, on a library's signatures.
pub(crate) const STD: Group = Group {
    package: Some(STD_PACKAGE),
    modules: &[
        "Seq",
        "Option",
        "Result",
        "List",
        "ScopedRef",
        "Resource",
        "ScopedCache",
    ],
    title: "`std`",
};

/// The hook `for … do` elaborates to, which the scheme of [`LOOP`] reads.
const EACH: (&str, &str) = ("Flick.Seq", "each_effect");

/// The scheme of the loop of `for … do`, [`EACH`] as `for_loop` reads it.
const LOOP: &str = "each_loop";

/// Identifiers of the checker that are Lean keywords.
const KEYWORDS: [&str; 5] = ["show", "from", "at", "fun", "local"];

/// Why an export has no `def`.
#[derive(Debug)]
enum Skip {
    /// `∀` of a parameter with a constraint (`docs/formal/elaboration.md#a-polymorphic-parameter-has-no-constraint-in-the-model`)
    Rank,
    Other(String),
}

impl fmt::Display for Skip {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Skip::Rank => f.write_str("rank"),
            Skip::Other(why) => write!(f, "other: {why}"),
        }
    }
}

fn ident(s: &str) -> String {
    if KEYWORDS.contains(&s) {
        format!("«{s}»")
    } else {
        s.to_string()
    }
}

/// The Lean name of an export: a name of the language's Prelude stays bare.
fn lean_name(module: &str, name: &str) -> String {
    if module == lang::prelude() {
        ident(name)
    } else {
        format!("{module}.{}", ident(name))
    }
}

fn lean(t: &Ty, vars: &[String], out: &mut String) {
    let arg = |t: &Ty, out: &mut String| {
        if matches!(t, Ty::Nil) {
            lean(t, vars, out);
        } else {
            out.push('(');
            lean(t, vars, out);
            out.push(')');
        }
    };
    let bin = |op: &str, a: &Ty, b: &Ty, out: &mut String| {
        out.push_str(op);
        arg(a, out);
        out.push(' ');
        arg(b, out);
    };
    match t {
        Ty::Var(v) => {
            let i = vars.iter().position(|w| w == v).expect("bound");
            let _ = write!(out, ".var {i}");
        }
        Ty::Con(c) => {
            let _ = write!(out, ".con {}", ident(c));
        }
        Ty::App(a, b) => bin(".app ", a, b, out),
        Ty::Arr(rows, a, b, q) => {
            match rows {
                Some((r, e)) => {
                    out.push_str(".arr (.R ");
                    arg(r, out);
                    out.push(' ');
                    arg(e, out);
                    out.push_str(") ");
                }
                None => out.push_str(".arr .P "),
            }
            for (i, t) in [a, b, q].into_iter().enumerate() {
                if i > 0 {
                    out.push(' ');
                }
                arg(t, out);
            }
        }
        Ty::Nil => out.push_str(".cnil"),
        Ty::Un(a, b) => bin(".cun ", a, b, out),
        Ty::RUn(a, b) => bin(".run ", a, b, out),
        Ty::Nm(c, a) => {
            let _ = write!(out, ".rnm {} ", ident(c));
            arg(a, out);
        }
        Ty::All(names, t) => {
            let inner: Vec<String> = names.iter().chain(vars).cloned().collect();
            let _ = write!(out, ".all {} (", names.len());
            lean(t, &inner, out);
            out.push(')');
        }
        Ty::Pos(_) => unreachable!("resolved"),
    }
}

/// The value bounds of a scheme, `Scheme.bd`: `[(a, c), …]`.
fn bounds(bounds: &[(Ty, Ty)], vars: &[String], out: &mut String) {
    out.push('[');
    for (i, (a, c)) in bounds.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push('(');
        lean(a, vars, out);
        out.push_str(", ");
        lean(c, vars, out);
        out.push(')');
    }
    out.push(']');
}

/// The doc comment of a `def`, and its name.
fn header<'a>(
    module: &str,
    name: &'a str,
    scheme: &fc::Type,
    callback_only: bool,
) -> (String, &'a str) {
    if callback_only {
        let doc = format!(
            "/-- `{module}.{name}` as the checker's `for_loop` reads `for … do`: only the body, its\n\
             first parameter, is kept live, nothing of the source (`types/comprehension.rs`) -/\n"
        );
        (doc, LOOP)
    } else {
        (
            format!("/-- `{module}.{name} : {}` -/\n", show_type(scheme)),
            name,
        )
    }
}

/// The `def` of one scheme: its parameters are the classes of its context,
/// the class of a method first, then the type constructors in the order
/// they appear.
fn def(
    module: &str,
    name: &str,
    scheme: &fc::Type,
    class: Option<&str>,
    callback_only: bool,
) -> Result<String, Skip> {
    let (vars, constraints, body) = match scheme {
        fc::Type::Forall {
            vars,
            constraints,
            body,
        } => (&vars[..], &constraints[..], &**body),
        t => (&[][..], &[][..], t),
    };
    let mut tr = Tr::default();
    tr.callback_only = callback_only;
    for b in vars {
        match &b.kind {
            // a region is a type variable to the elaboration, which keeps it live as
            // it keeps a capture row
            Kind::CaptureRow | Kind::Region => {
                tr.live_kinds.insert(b.name.clone());
            }
            Kind::Type | Kind::ServiceRow | Kind::ErrorRow => {}
            Kind::Arrow(..) => {
                tr.containers.insert(b.name.clone());
            }
            k => return Err(Skip::Other(format!("a variable of kind {k:?}"))),
        }
    }
    // the class of a method comes first, its parameter is the first binder; a
    // constraint without a dictionary, as `Outlives`, vanishes under ⟦·⟧
    let mut ctx: Vec<(String, Vec<&fc::Type>)> = Vec::new();
    let mut first = None;
    for c in constraints.iter().filter(|c| fc::passes_dictionary(c)) {
        let (head, args) = c.spine();
        let fc::Type::Con { name: cls, .. } = head else {
            return Err(Skip::Other(format!("a constraint {}", show_type(c))));
        };
        let entry = (cls.to_lowercase(), args);
        if Some(cls.as_str()) == class {
            if let [fc::Type::Var(f)] = &entry.1[..] {
                first = Some(f.clone());
            }
            ctx.insert(0, entry);
        } else {
            ctx.push(entry);
        }
    }
    let t = tr.ty(body, false)?;
    let t = tr.resolve(t);
    let ctx: Vec<(String, Vec<Ty>)> = ctx
        .into_iter()
        .map(|(c, args)| {
            let args = args.into_iter().map(|a| tr.ty(a, false));
            Ok((c, args.collect::<Result<_, Skip>>()?))
        })
        .collect::<Result<_, Skip>>()?;
    let binders: Vec<String> = first
        .iter()
        .chain(
            vars.iter()
                .map(|b| &b.name)
                .filter(|v| first.as_ref() != Some(*v)),
        )
        .filter(|v| {
            occurs(&t, v)
                || ctx.iter().flat_map(|c| &c.1).any(|a| occurs(a, v))
                || tr.bounds.iter().any(|(a, c)| occurs(a, v) || occurs(c, v))
        })
        .chain(&tr.fresh)
        .cloned()
        .collect();
    let mut params: Vec<String> = Vec::new();
    for p in ctx.iter().map(|c| &c.0).chain(&tr.cons) {
        if !params.contains(p) {
            params.push(p.clone());
        }
    }
    let (mut out, name) = header(module, name, scheme, callback_only);
    let _ = write!(out, "def {}", lean_name(module, name));
    if !params.is_empty() {
        let params: Vec<String> = params.iter().map(|p| ident(p)).collect();
        let _ = write!(out, " ({} : Nat)", params.join(" "));
    }
    let _ = write!(out, " : Scheme :=\n  ⟨{}, [", binders.len());
    for (i, (c, args)) in ctx.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "⟨{}, [", ident(c));
        for (j, a) in args.iter().enumerate() {
            if j > 0 {
                out.push_str(", ");
            }
            lean(a, &binders, &mut out);
        }
        out.push_str("]⟩");
    }
    out.push_str("],\n    ");
    lean(&t, &binders, &mut out);
    out.push_str(", .cnil, ");
    bounds(&tr.bounds, &binders, &mut out);
    out.push_str("⟩\n");
    Ok(out)
}

/// The exports with a scheme of the modules of `group`, in order; each
/// module must be its package's.
fn exports(group: &Group) -> impl Iterator<Item = (&'static str, &'static Export)> {
    group.modules.iter().flat_map(move |&module| {
        let interface = (fc::builtins().iter())
            .find(|i| i.module == module && fc::implicit_package_of(module) == group.package)
            .unwrap_or_else(|| panic!("`{module}` is not a module of {}", group.title));
        (interface.exports.iter())
            .filter(|e| e.scheme.is_some())
            .map(move |e| (module, e))
    })
}

/// `` `A`, `B` and `C` ``.
fn listed(modules: &[&str]) -> String {
    let quoted: Vec<String> = modules.iter().map(|m| format!("`{m}`")).collect();
    match quoted.split_last() {
        Some((last, rest)) if !rest.is_empty() => format!("{} and {last}", rest.join(", ")),
        _ => quoted.concat(),
    }
}

/// The text of `formal/Formal/Elab/PreludeSchemes.lean`: the language
/// package's.
pub fn prelude_schemes() -> String {
    schemes(&LANGUAGE, "PreludeSchemes")
}

/// The text of `formal/Formal/Elab/StdSchemes.lean`: `std`'s.
pub fn std_schemes() -> String {
    schemes(&STD, "StdSchemes")
}

fn schemes(group: &Group, file: &str) -> String {
    let mut out = format!(
        "-- Code generated by `just formal-schemes`. DO NOT EDIT.\n\n\
         import Formal.Elab.Syntax\n\n\
         /-!\n\
         # Elaboration: the schemes of {}\n\n\
         The checker's types of the exports of {}\n\
         translated with `CRow` qualifiers (`docs/formal/elaboration.md`) in `flick-model/src/translate/lean.rs`.\n\
         A `def` takes the numbers of the classes of its context and of the type constructors it\n\
         names. A tuple is `tup` nested to the left, a closed record `rec_ℓ̄` of its fields.\n\
         The exports the model cannot write close the file, each with its reason (`docs/formal/elaboration.md#the-scheme-generator-translated-only-the-sugar-names`).\n\
         -/\n\n\
         namespace Flick.Elab.{file}\n",
        group.title,
        listed(group.modules),
    );
    let mut skipped = String::new();
    for (module, export) in exports(group) {
        let scheme = export.scheme.as_ref().expect("filtered");
        let name = &export.entity.name;
        let class = export
            .parent
            .as_deref()
            .filter(|_| export.decl == Decl::Method);
        let looped = (module, name.as_str()) == EACH;
        match def(module, name, scheme, class, false) {
            Ok(d) => {
                out.push('\n');
                out.push_str(&d);
                if looped {
                    out.push('\n');
                    out.push_str(
                        &def(module, name, scheme, class, true).expect("as `each_effect`"),
                    );
                }
            }
            Err(why) => {
                let _ = writeln!(
                    skipped,
                    "-- skip {module}.{name} ({why}): {}",
                    show_type(scheme)
                );
            }
        }
    }
    let _ = writeln!(out, "\nend Flick.Elab.{file}");
    if !skipped.is_empty() {
        out.push_str(
            "\n/-! ## Skipped\n\n\
             `rank`: `∀` of a parameter with a constraint (`docs/formal/elaboration.md#a-polymorphic-parameter-has-no-constraint-in-the-model`).\n\
             -/\n\n",
        );
        out.push_str(&skipped);
    }
    out
}

#[cfg(test)]
mod tests;
