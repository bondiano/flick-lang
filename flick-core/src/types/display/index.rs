//! Indices and type-level functions as source writes them: `3`, `'a'`,
//! `[Yes, No]`, `Succ n`, `Map Not`, `(fun …)`.

use std::fmt::Write;

use super::{Prec, Printer};
use crate::types::lang;
use crate::types::ty::{Builtin, Fun, Index, Type};

impl Printer<'_, '_> {
    pub(super) fn print_erased(&self, inner: &Type, prec: Prec, out: &mut String) {
        if prec >= Prec::Arg {
            out.push('(');
        }
        out.push_str("erased ");
        self.print(inner, Prec::Arg, out);
        if prec >= Prec::Arg {
            out.push(')');
        }
    }

    pub(super) fn print_exists(
        &self,
        binder: &str,
        contract: &Type,
        body: &Type,
        prec: Prec,
        out: &mut String,
    ) {
        if prec > Prec::Top {
            out.push('(');
        }
        let _ = write!(out, "exists {binder} : ");
        self.print(contract, Prec::Top, out);
        out.push_str(". ");
        self.print(body, Prec::Top, out);
        if prec > Prec::Top {
            out.push(')');
        }
    }

    pub(super) fn print_index(&self, index: &Index, prec: Prec, out: &mut String) {
        let applied = |head: &str, args: &[&Type], out: &mut String| {
            if args.is_empty() {
                out.push_str(head);
                return;
            }
            if prec >= Prec::Arg {
                out.push('(');
            }
            out.push_str(head);
            for arg in args {
                out.push(' ');
                self.print(arg, Prec::Arg, out);
            }
            if prec >= Prec::Arg {
                out.push(')');
            }
        };
        match index {
            Index::Int(n) if *n < 0 && prec >= Prec::Arg => {
                let _ = write!(out, "({n})");
            }
            Index::Int(n) => {
                let _ = write!(out, "{n}");
            }
            Index::Char(c) => {
                let _ = write!(out, "{c:?}");
            }
            Index::List(items) => {
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    self.print(item, Prec::Top, out);
                }
                out.push(']');
            }
            Index::Cons(head, tail) => applied("Cons", &[head, tail], out),
            Index::Succ(inner) => applied("Succ", &[inner], out),
            Index::Apply { fun, args } => {
                let args: Vec<&Type> = args.iter().collect();
                let head = match fun {
                    Fun::Let { module, name } => {
                        let mut head = String::new();
                        self.print_con(module, name, &mut head);
                        head
                    }
                    Fun::Builtin(Builtin::Row(op)) => lang::item(*op).label.clone(),
                    Fun::Builtin(builtin) => format!("{builtin:?}"),
                    Fun::Closure { .. } | Fun::Thunk { .. } => "(fun …)".to_owned(),
                };
                applied(&head, &args, out);
            }
        }
    }
}
