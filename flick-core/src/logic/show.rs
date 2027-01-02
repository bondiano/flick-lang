//! Normal forms as Flick source, for messages.

use std::fmt::Write as _;

use flick_ir::Lit;

use super::eval::{Nf, NfPat};
use super::term::{CONS, Ctor, LISTS, Literal};

pub fn show(nf: &Nf) -> String {
    let mut out = String::new();
    write(nf, &mut out, false, 0);
    out
}

/// The name of a variable as the source spells it: the lowering numbers
/// names it repeats, `x$1`.
pub(super) fn source_name(x: &str) -> &str {
    x.split('$').next().filter(|n| !n.is_empty()).unwrap_or(x)
}

fn literal(l: &Literal) -> String {
    match &l.0 {
        Lit::Int(n) => n.to_string(),
        Lit::Int8(n) => format!("{n}i8"),
        Lit::Int16(n) => format!("{n}i16"),
        Lit::Int64(n) => format!("{n}i64"),
        Lit::UInt8(n) => format!("{n}u8"),
        Lit::UInt16(n) => format!("{n}u16"),
        Lit::UInt32(n) => format!("{n}u32"),
        Lit::UInt64(n) => format!("{n}u64"),
        Lit::Float(x) => format!("{x:?}"),
        Lit::Float32(x) => format!("{x:?}f32"),
        Lit::BigInt(n) => format!("{n}n"),
        Lit::String(s) => format!("{s:?}"),
        Lit::Bool(b) => b.to_string(),
        Lit::Unit => "()".into(),
    }
}

/// Writes `nf`, under `depth` bound variables, parenthesized as an argument.
fn write(nf: &Nf, out: &mut String, argument: bool, depth: u32) {
    let compound = match nf {
        Nf::Con(c, args) if is_cons(c) => args.len() == 2 && !ends(&args[1]),
        Nf::Con(c, args) => !args.is_empty() && c.name != "(,)",
        Nf::App(..) | Nf::Lam(_) | Nf::Match(..) => true,
        _ => false,
    };
    if argument && compound {
        out.push('(');
    }
    match nf {
        Nf::Sym(x) => out.push_str(source_name(x)),
        Nf::Def(d) => out.push_str(&d.shown()),
        Nf::Bound(n) => {
            let _ = write!(out, "x{n}");
        }
        Nf::Lit(l) => out.push_str(&literal(l)),
        Nf::Con(c, args) if c.name == "(,)" => {
            out.push('(');
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                write(a, out, false, depth);
            }
            out.push(')');
        }
        Nf::Con(c, args) if is_cons(c) && args.len() == 2 => list(args, out, depth),
        Nf::Con(c, args) => {
            out.push_str(&c.name);
            for a in args {
                out.push(' ');
                write(a, out, true, depth);
            }
        }
        Nf::App(f, a) => {
            write(f, out, matches!(**f, Nf::Lam(_) | Nf::Match(..)), depth);
            out.push(' ');
            write(a, out, true, depth);
        }
        Nf::Lam(body) => {
            let _ = write!(out, "fun x{depth} -> ");
            write(body, out, false, depth + 1);
        }
        Nf::Match(s, arms) => {
            out.push_str("match ");
            write(s, out, false, depth);
            out.push_str(" with");
            for (p, body) in arms {
                out.push_str(" | ");
                let mut at = depth;
                pattern(p, out, &mut at);
                out.push_str(" -> ");
                write(body, out, false, at);
            }
        }
    }
    if argument && compound {
        out.push(')');
    }
}

fn is_cons(c: &Ctor) -> bool {
    c.module == LISTS && c.name == CONS
}

/// Whether the list `nf` is written to its end.
fn ends(nf: &Nf) -> bool {
    match nf {
        Nf::Con(c, args) if is_cons(c) => args.get(1).is_some_and(ends),
        Nf::Con(c, _) => c.module == LISTS,
        _ => false,
    }
}

/// A list of a first element and a rest: `[x, y]`, or `[x, y] ++ rest` when
/// the rest is not written.
fn list(cell: &[Nf], out: &mut String, depth: u32) {
    out.push('[');
    let mut at = cell;
    loop {
        write(&at[0], out, false, depth);
        match &at[1] {
            Nf::Con(c, next) if is_cons(c) && next.len() == 2 => {
                out.push_str(", ");
                at = next;
            }
            Nf::Con(c, _) if c.module == LISTS => return out.push(']'),
            rest => {
                out.push_str("] ++ ");
                return write(rest, out, true, depth);
            }
        }
    }
}

fn pattern(p: &NfPat, out: &mut String, at: &mut u32) {
    match p {
        NfPat::Wild => out.push('_'),
        NfPat::Bind => {
            let _ = write!(out, "x{at}");
            *at += 1;
        }
        NfPat::Lit(l) => out.push_str(&literal(l)),
        NfPat::Con(c, fields) if is_cons(c) && fields.len() == 2 => {
            out.push('[');
            pattern(&fields[0], out, at);
            out.push_str(", ...");
            pattern(&fields[1], out, at);
            out.push(']');
        }
        NfPat::Con(c, fields) => {
            out.push_str(&c.name);
            for f in fields {
                out.push(' ');
                let parens = matches!(f, NfPat::Con(_, xs) if !xs.is_empty());
                if parens {
                    out.push('(');
                }
                pattern(f, out, at);
                if parens {
                    out.push(')');
                }
            }
        }
    }
}
