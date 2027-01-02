//! Indices and type-level functions as source writes them: `3`, `'a'`,
//! `[Yes, No]`, `Succ n`, `Map Not`, `(fun …)`.

use super::tokens::TypeSink;
use super::{Prec, Printer};
use crate::types::lang;
use crate::types::ty::{Builtin, Fun, Index, Type};

impl Printer<'_, '_> {
    pub(super) fn print_erased<S: TypeSink>(&self, inner: &Type, prec: Prec, out: &mut S) {
        if prec >= Prec::Arg {
            out.push_char('(');
        }
        out.push_keyword("erased");
        out.push_char(' ');
        self.print(inner, Prec::Arg, out);
        if prec >= Prec::Arg {
            out.push_char(')');
        }
    }

    pub(super) fn print_exists<S: TypeSink>(
        &self,
        binder: &str,
        contract: &Type,
        body: &Type,
        prec: Prec,
        out: &mut S,
    ) {
        if prec > Prec::Top {
            out.push_char('(');
        }
        out.push_keyword("exists");
        out.push_char(' ');
        out.push_var(binder);
        out.push_punct(" : ");
        self.print(contract, Prec::Top, out);
        out.push_punct(". ");
        self.print(body, Prec::Top, out);
        if prec > Prec::Top {
            out.push_char(')');
        }
    }

    pub(super) fn print_index<S: TypeSink>(&self, index: &Index, prec: Prec, out: &mut S) {
        let applied = |write_head: &mut dyn FnMut(&mut S), args: &[&Type], out: &mut S| {
            if args.is_empty() {
                write_head(out);
                return;
            }
            if prec >= Prec::Arg {
                out.push_char('(');
            }
            write_head(out);
            for arg in args {
                out.push_char(' ');
                self.print(arg, Prec::Arg, out);
            }
            if prec >= Prec::Arg {
                out.push_char(')');
            }
        };
        match index {
            Index::Int(n) if *n < 0 && prec >= Prec::Arg => {
                out.push_char('(');
                out.push_literal(&n.to_string());
                out.push_char(')');
            }
            Index::Int(n) => out.push_literal(&n.to_string()),
            Index::Char(c) => out.push_literal(&format!("{c:?}")),
            Index::List(items) => {
                out.push_char('[');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push_punct(", ");
                    }
                    self.print(item, Prec::Top, out);
                }
                out.push_char(']');
            }
            Index::Cons(head, tail) => {
                applied(&mut |out| out.push_keyword("Cons"), &[head, tail], out);
            }
            Index::Succ(inner) => applied(&mut |out| out.push_keyword("Succ"), &[inner], out),
            Index::Apply { fun, args } => {
                let args: Vec<&Type> = args.iter().collect();
                applied(
                    &mut |out| match fun {
                        Fun::Let { module, name } => self.print_con(module, name, out),
                        Fun::Builtin(Builtin::Row(op)) => {
                            let item = lang::item(*op);
                            out.push_ref(&item.label, &item.module, &item.name);
                        }
                        Fun::Builtin(builtin) => out.push_str(&format!("{builtin:?}")),
                        Fun::Closure { .. } | Fun::Thunk { .. } => out.push_str("(fun …)"),
                    },
                    &args,
                    out,
                );
            }
        }
    }
}
