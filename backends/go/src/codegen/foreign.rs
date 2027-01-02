//! `foreign` bindings: each JS export the target supports has a Go function
//! in the runtime that takes the binding's dictionaries and arguments at
//! once and works on Flick values (callbacks stay curried, `Option` stays
//! an `Option`). A binding the program reaches without one is reported.

use flick_pretty::{Document, Documentable, docvec};

use super::go_type::GoType;
use super::layout::{call, closure, list, signature, single, typed_signature};
use super::{Gen, names};
use flick_ir::Span;
use flick_ir::{Binding as IrBinding, Foreign, ForeignMode};

/// How many parameters the Go function of a binding takes after its
/// dictionaries: every stage, though the JS function takes `arity` and
/// returns a function of the rest, the data-last form.
pub(super) fn parameters(f: &Foreign) -> usize {
    if f.arity == 0 {
        f.taken()
    } else {
        f.stages.len().max(f.arity)
    }
}

impl<'a> Gen<'a> {
    /// The Go function or variable of a binding, `None` for one without a
    /// Go form, which is reported.
    pub(super) fn foreign(&mut self, f: &Foreign, span: Span) -> Option<Document<'a>> {
        let a = self.a;
        if let IrBinding::Inline(inline) = &f.binding {
            return Some(self.inline_foreign(f, inline));
        }
        let Some(bound) = self.input.bindings.binding_of(
            self.module,
            f.source_name.as_deref().unwrap_or(&f.name),
            &f.binding,
        ) else {
            if let Some((spec, export)) = f.binding.module_export() {
                if is_relative(spec) {
                    return self.local(f, spec, export, span);
                }
                if !spec.starts_with("flick:") {
                    return self.package_foreign(f, spec, export, span);
                }
            }
            if let IrBinding::Global { name } = &f.binding
                && let Some(doc) = self.global_foreign(f, name, span)
            {
                return Some(doc);
            }
            let (export, from) = match &f.binding {
                IrBinding::Module { from, name } => (name.as_str(), format!("from `{from}`")),
                IrBinding::Global { name } => (name.as_str(), "global".to_owned()),
                IrBinding::Inline(_) => unreachable!(),
            };
            self.errors.push((
                format!(
                    "`{}.{}` (foreign `{export}` {from}) is not available on the go target",
                    self.module, f.name
                ),
                Some(span),
            ));
            return None;
        };
        let (target, types) = (bound.target.as_str(), bound.types.clone());
        // `*` marks a runtime function that takes the fiber first
        let (target, wants_fiber) = match target.strip_prefix('*') {
            Some(t) => (t, true),
            None => (target, false),
        };
        let taken = self.input.bindings.parameters(self.module, f);
        if f.dicts == 0 && taken == 0 {
            let var = names::var(self.module, &f.name);
            return Some(docvec![a, "var ", var, " flickrt.Value = ", target]);
        }
        let heads: Vec<String> = (0..f.dicts)
            .map(|i| format!("d{i}"))
            .chain((0..taken).map(|i| format!("a{i}")))
            .collect();
        let mut args = arguments(f, &heads);
        if wants_fiber {
            args.insert(0, "fb".to_owned());
        }
        let go = call(a, target, args.into_iter().map(|arg| arg.to_doc(a)));
        // a function of Go's own types is given and gives them as they are
        let heads: Vec<&str> = heads.iter().map(String::as_str).collect();
        let result = types
            .result()
            .map_or_else(|| "flickrt.Value".to_owned(), GoType::go_type);
        Some(self.wrapper(f, typed_signature(&heads, f.dicts, &types), &result, go))
    }

    /// The Go function of the binding `f` taking `params` and returning
    /// `go`, a `result`.
    pub(super) fn wrapper(
        &self,
        f: &Foreign,
        params: String,
        result: &str,
        go: Document<'a>,
    ) -> Document<'a> {
        let a = self.a;
        let name = names::func(self.module, &f.name);
        let body = single(a, docvec![a, "return ", go]);
        docvec![
            a,
            "func ",
            name,
            "(",
            params,
            ") ",
            a.alloc_str(result),
            " ",
            body
        ]
    }
}

/// The arguments a binding passes of its parameters `heads`: none behind a
/// `Unit` parameter of a JS function of no arguments.
fn arguments(f: &Foreign, heads: &[String]) -> Vec<String> {
    if f.arity == 0 {
        heads[..f.dicts].to_vec()
    } else {
        heads.to_vec()
    }
}

/// Whether a foreign module is named relative to the module binding it.
pub fn is_relative(spec: &str) -> bool {
    spec.starts_with("./") || spec.starts_with("../")
}

/// The Go file beside the foreign JS module `spec`.
fn sibling(spec: &str) -> String {
    let file = spec.rsplit('/').next().unwrap_or(spec);
    let stem = file.rsplit_once('.').map_or(file, |(stem, _)| stem);
    format!("{stem}.go")
}

impl<'a> Gen<'a> {
    fn local_receiver_call(
        &self,
        f: &Foreign,
        export: &str,
        first: &'a str,
        heads: &[&'a str],
        count: usize,
    ) -> Document<'a> {
        let a = self.a;
        let info = &f.adapter;
        let variadic = info.has_word("variadic");
        let receiver_name = heads[f.dicts];
        let mut method_args: Vec<Document<'a>> = Vec::new();
        for i in 1..count {
            let param_name = heads[f.dicts + i];
            if info.optional.contains(&i) {
                method_args.push(call(a, "flickrt.ToOptVal", [a.text(param_name)]));
            } else if let Some(Some(n)) = info.callbacks.get(i) {
                method_args.push(call(
                    a,
                    "flickrt.WrapCallback",
                    [
                        a.text("fb"),
                        a.text(param_name),
                        a.text(a.alloc_str(&n.to_string())),
                    ],
                ));
            } else if variadic && i + 1 == f.arity {
                method_args.push(call(a, "flickrt.List", [a.text(param_name)]));
            } else {
                method_args.push(a.text(param_name));
            }
        }
        let args_slice = if variadic && count > 1 {
            if let Some(last) = method_args.pop() {
                if method_args.is_empty() {
                    last
                } else {
                    let fixed = list(a, "[]flickrt.Value{", method_args, "}");
                    call(a, "append", [fixed, docvec![a, last, "..."]])
                }
            } else {
                list(a, "[]flickrt.Value{", method_args, "}")
            }
        } else {
            list(a, "[]flickrt.Value{", method_args, "}")
        };
        let method_lit = a.alloc_str(&format!("\"{export}\""));
        call(
            a,
            "flickrt.CallMethod",
            [
                a.text(first),
                a.text(receiver_name),
                a.text(method_lit),
                args_slice,
            ],
        )
    }

    pub(super) fn local_call_args(
        &self,
        f: &Foreign,
        first: &'a str,
        heads: &[&'a str],
        count: usize,
    ) -> Vec<Document<'a>> {
        let a = self.a;
        let info = &f.adapter;
        let variadic = info.has_word("variadic");
        let mut call_args: Vec<Document<'a>> = Vec::new();
        call_args.push(a.text(first));
        for &head in heads.iter().take(f.dicts) {
            call_args.push(a.text(head));
        }
        for i in 0..count {
            let param_name = heads[f.dicts + i];
            if info.optional.contains(&i) {
                call_args.push(call(a, "flickrt.ToOptVal", [a.text(param_name)]));
            } else if let Some(Some(n)) = info.callbacks.get(i) {
                call_args.push(call(
                    a,
                    "flickrt.WrapCallback",
                    [
                        a.text("fb"),
                        a.text(param_name),
                        a.text(a.alloc_str(&n.to_string())),
                    ],
                ));
            } else if variadic && i + 1 == f.arity {
                call_args.push(docvec![a, "flickrt.List(", param_name, ")..."]);
            } else {
                call_args.push(a.text(param_name));
            }
        }
        call_args
    }

    pub(super) fn wrap_foreign_result(
        &mut self,
        f: &Foreign,
        mut go: Document<'a>,
        receiver: bool,
    ) -> Document<'a> {
        let a = self.a;
        let info = &f.adapter;
        if let Some(catch_expr) = &f.catch {
            let catch_code = self.expr(catch_expr);
            let catch_doc = catch_code.to_doc(a);
            let body = if receiver {
                docvec![a, "return ", go, ", nil"]
            } else {
                docvec![a, "return ", go]
            };
            let run = closure(a, "func() (flickrt.Value, error)", [body]);
            go = call(a, "flickrt.CatchForeign", [a.text("fb"), run, catch_doc]);
        }

        if info.result.nullable {
            go = call(a, "flickrt.FromNullable", [go]);
        }

        if info.result.unit {
            go = call(a, "flickrt.ToUnit", [go]);
        }

        if f.mode == ForeignMode::Async {
            let head = "func(ctx flickrt.Context) flickrt.Value";
            let run = closure(a, head, [docvec![a, "return ", go]]);
            go = call(a, "flickrt.ForeignAsync", [a.text("fb"), run]);
        }
        go
    }

    /// A binding to the JS module `spec` beside the program's code: on Go,
    /// the function of the same name in the Go file beside that module.
    fn local(&mut self, f: &Foreign, spec: &str, export: &str, span: Span) -> Option<Document<'a>> {
        let a = self.a;
        let found = (self.input.foreign).get(&(self.module.to_owned(), spec.to_owned()));
        let Some((file, text)) = found else {
            self.errors.push((
                format!(
                    "`{}.{}` (foreign `{export}` from `{spec}`) needs `{}` beside `{spec}` on the go target",
                    self.module,
                    f.name,
                    sibling(spec)
                ),
                Some(span),
            ));
            return None;
        };
        self.sources.insert(file.clone(), text.clone());
        let taken = parameters(f);
        if f.dicts == 0 && taken == 0 {
            let var = names::var(self.module, &f.name);
            return Some(docvec![
                a,
                "var ",
                var,
                " flickrt.Value = ",
                export.to_owned()
            ]);
        }
        let heads: Vec<&'a str> = (0..f.dicts)
            .map(|i| a.alloc_str(&format!("d{i}")))
            .chain((0..taken).map(|i| a.alloc_str(&format!("a{i}"))))
            .collect();

        let receiver = f.adapter.has_word("this");
        let first = match f.mode {
            ForeignMode::Pure | ForeignMode::Sync | ForeignMode::Effect => "fb",
            ForeignMode::Async => "ctx",
        };
        let count = if f.arity == 0 { 0 } else { taken };

        let go = if receiver {
            self.local_receiver_call(f, export, first, &heads, count)
        } else {
            let call_args = self.local_call_args(f, first, &heads, count);
            call(a, a.alloc_str(export), call_args)
        };
        let go = self.wrap_foreign_result(f, go, receiver);
        Some(self.wrapper(f, signature(&heads), "flickrt.Value", go))
    }
}
