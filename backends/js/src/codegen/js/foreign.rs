//! A `foreign` binding: a wrapper per stage around the JS import, and in
//! release the worker `name$n` that importers call with all arguments. A
//! plain pure binding's worker is the import itself.

use flick_ir::Shape;
use flick_pretty::docvec;

use super::bridge::Toward;
use super::doc::{After, Before, Head, Js, Stmt, call};
#[cfg(feature = "release-opt")]
pub use super::foreign_classify::{
    SyncCandidate, collect_sync_calls, sync_candidate, sync_candidates,
};
#[cfg(feature = "release-opt")]
pub(super) use super::foreign_classify::{
    plain_callback_foreigns, plain_foreigns, plain_with_callbacks, unbridged_callback_foreign,
};
use super::host_bytes::is_loan;
use super::{Gen, names};
use crate::effects::{
    belongs_to, bindings, effect_specifier, owned, requires_adapter, rt_export_file,
    selected_on_kernel, stream_export_file,
};
use crate::ir::{Binding, Copies, Foreign, ForeignMode};

/// What crosses `f` as a copy: an import outside the runtime may change
/// Flick data in place (`docs/formal/ts-holes.md#31-flick-data-is-copied-at-the-foreign-boundary`).
pub(super) fn copies(f: &Foreign) -> Option<&Copies> {
    let trusted = f.binding.from().is_some_and(trusted_runtime_package);
    (!trusted && f.adapter.copies.any()).then_some(&f.adapter.copies)
}

fn trusted_runtime_package(spec: &str) -> bool {
    owned(spec)
}

fn contains_eff(shape: &Shape) -> bool {
    match shape {
        Shape::Eff(_) => true,
        Shape::Fun { args, result, .. } => args.iter().any(contains_eff) || contains_eff(result),
        Shape::List(item) | Shape::Option(item) => contains_eff(item),
        Shape::Result(error, value) => contains_eff(error) || contains_eff(value),
        Shape::Tuple(items) => items.iter().any(contains_eff),
        Shape::Record(fields) => fields.iter().any(|(_, field)| contains_eff(field)),
        _ => false,
    }
}

impl<'d> Gen<'_, 'd> {
    /// The import used by this binding and whether its value crosses to Effect.
    fn foreign_target(&mut self, f: &Foreign) -> (String, bool) {
        let (module, export) = match &f.binding {
            Binding::Global { name } => return (format!("globalThis.{name}"), false),
            Binding::Inline(inline) => {
                let alias = format!("$f_{}", f.name);
                self.inline_foreign
                    .push((alias.clone(), inline.code.clone()));
                let bridged = self.kernel
                    && (f.mode == ForeignMode::Effect
                        || (self.options.effect_bridge.available()
                            && (f.adapter.shapes.iter().any(contains_eff)
                                || contains_eff(&f.adapter.result_shape))));
                return (alias, bridged);
            }
            Binding::Module { from, name } => (from, name),
        };
        let alias = format!("$f_{}", f.name);
        let spec = self.options.foreign(self.module, module);
        let (spec, bridged) = {
            let mut spec = spec;
            let mut bridged = false;
            if self.kernel
                && !self.options.effect_bridge.available()
                && requires_adapter(&spec, export, f.mode == ForeignMode::Effect)
            {
                let message = format!(
                    "`{spec}` `{export}` requires the optional `{}` adapter",
                    bindings::ADAPTER_PREFIX
                );
                return (self.missing_adapter_fn(&message), false);
            }
            if self.kernel && !selected_on_kernel(&spec, export, self.options.effect_bridge) {
                spec = effect_specifier(module);
                bridged = true;
            }
            bridged |= self.kernel
                && ((f.mode == ForeignMode::Effect && !belongs_to(&spec, bindings::OWNED_PREFIX))
                    || belongs_to(&spec, bindings::ADAPTER_PREFIX));
            bridged |= self.kernel
                && self.options.effect_bridge.available()
                && !belongs_to(&spec, bindings::OWNED_PREFIX)
                && (f.adapter.shapes.iter().any(contains_eff)
                    || contains_eff(&f.adapter.result_shape));
            (spec, bridged)
        };
        let spec = if self.kernel && !bridged {
            if spec == bindings::NATIVE_ENTRY {
                rt_export_file(export).map_or(spec, str::to_owned)
            } else if spec == "@flick-lang/runtime/rt/effect/Stream" {
                stream_export_file(export).map_or(spec, str::to_owned)
            } else {
                spec
            }
        } else {
            spec
        };
        self.foreign.push((spec, export.clone(), alias.clone()));
        (alias, bridged)
    }

    pub(super) fn foreign(&mut self, f: &Foreign) -> Vec<Stmt<'d>> {
        let a = self.a;
        let (target, bridged) = self.foreign_target(f);
        let info = &f.adapter;
        let copy_result = copies(f).is_some_and(|c| c.result);
        let dicts: Vec<String> = (0..f.dicts).map(|i| format!("$d{i}")).collect();
        let params: Vec<String> = (0..f.taken()).map(|i| format!("$a{i}")).collect();
        let runtime = params
            .len()
            .checked_sub(1)
            .and_then(|i| f.stages.get(i))
            .copied()
            .unwrap_or(false)
            && !is_loan(f);
        if f.arity == 0 && params.is_empty() && f.dicts == 0 && f.mode == ForeignMode::Pure {
            if self.kernel
                && !self.options.effect_bridge.available()
                && let Some(msg) =
                    super::adapter::foreign_missing_message(self.module, f, self.options.resolved)
            {
                return vec![self.export(&names::ident(&f.name), self.missing_adapter_value(&msg))];
            }
            let value = self.copied(copy_result, self.leaf(&target));
            let value = if bridged {
                self.crossed(Toward::Flick, &info.result_shape, value)
            } else {
                self.host_bytes(Toward::Flick, &info.result_shape, value)
            };
            return vec![self.export(&names::ident(&f.name), value)];
        }
        let id = names::ident(&f.name);
        #[cfg(feature = "release-opt")]
        let plain = self.direct_foreigns.contains_key(&f.name) && !bridged;
        // a constant, not `export { … as … }`: the module names it too
        #[cfg(feature = "release-opt")]
        if plain && params.len() == 1 {
            return vec![self.export(&id, self.leaf(&target))];
        }
        let applied = self.foreign_call(f, &target, &dicts, &params, bridged);
        let result = |g: &mut Self, v: Js<'d>| g.flick_result(f, copy_result, v);
        let catch = f.catch.as_ref().map(|c| self.expr(c));
        let resolved = |g: &mut Self| {
            let value = result(g, g.leaf("$v"));
            g.arrow_to(a.text("($v) =>"), value)
        };
        let bridged_body = if bridged {
            self.bridged_body(f, runtime, applied, copy_result, catch)
        } else {
            None
        };
        let mut body = match (bridged_body, f.mode, runtime) {
            (Some(body), _, _) => body,
            (None, ForeignMode::Pure, _) | (None, _, false) => result(self, applied),
            (None, ForeignMode::Sync | ForeignMode::Effect, true) if self.kernel => {
                self.kernel_foreign(f, copy_result, applied, catch)
            }
            (None, ForeignMode::Sync, true) => {
                let value = result(self, applied);
                let thunk = self.thunk(value);
                self.guarded(("foreignSync", "sync"), thunk, catch)
            }
            (None, ForeignMode::Async, true) => {
                let then = resolved(self);
                let promise = call(a, self.leaf("Promise.resolve"), &[applied]);
                let started = call(a, self.member(promise, "then"), &[then]);
                let start = self.lambda_of("$signal", started);
                let foreign_async = self.rt("foreignAsync");
                let args: Vec<Js<'d>> = [start].into_iter().chain(catch).collect();
                call(a, foreign_async, &args)
            }
            (None, ForeignMode::Effect, true) => {
                self.effect_foreign(f, copy_result, applied, catch)
            }
        };
        #[cfg(feature = "release-opt")]
        if let Some(stmts) =
            self.foreign_worker(f, &id, &target, &dicts, &params, plain, bridged, body)
        {
            return stmts;
        }
        for param in params.iter().rev() {
            body = self.lambda_of(param, body);
        }
        if !dicts.is_empty() {
            body = self.lambda_of(&dicts.join(", "), body);
        }
        vec![self.export(&id, body)]
    }

    #[cfg(feature = "release-opt")]
    #[allow(clippy::too_many_arguments)]
    fn foreign_worker(
        &self,
        f: &Foreign,
        id: &str,
        target: &str,
        dicts: &[String],
        params: &[String],
        plain: bool,
        bridged: bool,
        body: Js<'d>,
    ) -> Option<Vec<Stmt<'d>>> {
        let all_params = || {
            dicts
                .iter()
                .chain(params.iter())
                .cloned()
                .collect::<Vec<_>>()
                .join(", ")
        };
        if let Some(w) = self
            .options
            .worker(self.module, &f.name)
            .filter(|w| w.dicts == dicts.len() && w.arity == params.len())
        {
            let worker_id = format!("{id}${}", w.total());
            let curried = self.curried(&worker_id, w.dicts, w.arity, |_| false);
            let worker = if plain {
                self.export(&worker_id, self.leaf(target))
            } else {
                let worker = self.lambda_of(&all_params(), body);
                self.export(&worker_id, worker)
            };
            let mut out = vec![worker, self.export(id, curried)];
            if !bridged && w.raw_callbacks.is_some() && self.callback_foreigns.contains_key(&f.name)
            {
                out.push(self.export(&format!("{id}$u{}", w.arity), self.leaf(target)));
            }
            return Some(out);
        }
        if let Some(&(d, n, curried_needed)) = self.workers.get(&f.name)
            && d == dicts.len()
            && n == params.len()
        {
            let worker_id = format!("{id}${}", d + n);
            let worker = if plain {
                self.constant(&worker_id, self.leaf(target))
            } else {
                let worker = self.lambda_of(&all_params(), body);
                self.constant(&worker_id, worker)
            };
            if curried_needed {
                let curried = self.curried(&worker_id, d, n, |_| false);
                return Some(vec![worker, self.export(id, curried)]);
            }
            return Some(vec![worker]);
        }
        None
    }

    /// A call that returns an effect, with what its result becomes.
    fn effect_foreign(
        &mut self,
        f: &Foreign,
        copy: bool,
        applied: Js<'d>,
        catch: Option<Js<'d>>,
    ) -> Js<'d> {
        let info = &f.adapter;
        let thunk = self.thunk(applied);
        let bytes = info.result_shape.has_bytes();
        if !(info.result.nullable || info.result.unit || copy || bytes) {
            return self.guarded(("foreignEffect", "suspend"), thunk, catch);
        }
        let value = self.flick_result(f, copy, self.leaf("$v"));
        let then = self.arrow_to(self.a.text("($v) =>"), value);
        match catch {
            // bytes that are gone are a failure of the call
            Some(catch) if bytes => {
                let foreign = self.rt("foreignEffect");
                call(self.a, foreign, &[thunk, catch, then])
            }
            catch => {
                let effect = self.guarded(("foreignEffect", "suspend"), thunk, catch);
                let map = self.effect("map");
                call(self.a, map, &[effect, then])
            }
        }
    }

    /// `$rt.<caught>(thunk, catch)` with a `catch`, `Effect.<plain>(thunk)`
    /// without.
    fn guarded(
        &mut self,
        (caught, plain): (&str, &str),
        thunk: Js<'d>,
        catch: Option<Js<'d>>,
    ) -> Js<'d> {
        if let Some(catch) = catch {
            let f = self.rt(caught);
            call(self.a, f, &[thunk, catch])
        } else {
            let f = self.effect(plain);
            call(self.a, f, &[thunk])
        }
    }

    fn foreign_call(
        &mut self,
        f: &Foreign,
        target: &str,
        dicts: &[String],
        params: &[String],
        bridged: bool,
    ) -> Js<'d> {
        let a = self.a;
        let info = &f.adapter;
        let copies = copies(f);
        let receiver = info.has_word("this");
        let cancel = info.has_word_arg("cancel", "signal");
        let variadic = info.has_word("variadic");
        let mut args: Vec<Js<'d>> = dicts.iter().map(|d| self.leaf(d)).collect();
        for (i, param) in params.iter().take(f.arity).enumerate() {
            if let Some(bytes) = self.lent_bytes(f, params, i) {
                args.push(bytes);
                continue;
            }
            let shape = info.shapes.get(i).unwrap_or(&Shape::Data);
            let copy = copies.is_some_and(|c| c.args.get(i) == Some(&true));
            let callback = copies.and_then(|c| c.callbacks.get(i).cloned().flatten());
            let value = self.leaf(param);
            let arg = match info.callbacks.get(i).copied().flatten() {
                _ if info.optional.contains(&i) => {
                    if bridged {
                        let value = self.copied(copy, value);
                        let host = self.crossed(Toward::Host, shape, value);
                        let optional = self.rt("optionalArg");
                        call(a, optional, &[host])
                    } else {
                        let value = self.host_bytes(Toward::Host, shape, value);
                        let optional = self.rt("optionalArg");
                        let arg = call(a, optional, &[value]);
                        self.copied(copy, arg)
                    }
                }
                n if bridged => {
                    let value = self.copied(copy, value);
                    let host = self.crossed(Toward::Host, shape, value);
                    match n {
                        Some(n) => {
                            let host = Js::code(
                                docvec![
                                    a,
                                    "(",
                                    host.at(a, Before::Delimiter, After::Delimiter),
                                    ")"
                                ],
                                Head::Paren,
                                &[host],
                            );
                            self.callback(host, n, callback.as_ref())
                        }
                        None if variadic && i + 1 == f.arity => self.spread(host),
                        None => host,
                    }
                }
                Some(n) if !(receiver && i == 0) => {
                    let value = self.host_bytes(Toward::Host, shape, value);
                    self.callback(value, n, callback.as_ref())
                }
                _ => {
                    let value = self.copied(copy, value);
                    let value = self.host_bytes(Toward::Host, shape, value);
                    if variadic && i + 1 == f.arity && !(receiver && i == 0) {
                        self.spread(value)
                    } else {
                        value
                    }
                }
            };
            args.push(arg);
        }
        if cancel {
            args.push(self.leaf("$signal"));
        }
        if receiver && !args.is_empty() {
            let receiver = args.remove(dicts.len());
            let rest: Vec<Js<'d>> = [receiver].into_iter().chain(args).collect();
            call(a, self.leaf(&format!("{target}.call")), &rest)
        } else {
            call(a, self.leaf(target), &args)
        }
    }

    /// [`Self::foreign_result`] with its bytes as Flick has them.
    pub(super) fn flick_result(&mut self, f: &Foreign, copy: bool, v: Js<'d>) -> Js<'d> {
        let value = self.foreign_result(f, copy, v);
        self.host_bytes(Toward::Flick, &f.adapter.result_shape, value)
    }

    fn spread(&self, value: Js<'d>) -> Js<'d> {
        Js::code(
            docvec![
                self.a,
                "...",
                value.at(self.a, Before::Other, After::Delimiter)
            ],
            Head::Other,
            &[value],
        )
    }

    pub(super) fn foreign_result(&mut self, f: &Foreign, copy: bool, v: Js<'d>) -> Js<'d> {
        let a = self.a;
        let info = &f.adapter;
        let v = self.copied(copy, v);
        let v = if info.result.nullable {
            let from = self.rt("fromNullable");
            call(a, from, &[v])
        } else {
            v
        };
        if info.result.unit {
            Js::code(
                docvec![a, "void ", v.at(a, Before::Other, After::Delimiter)],
                Head::Ident,
                &[v],
            )
            .in_parens()
        } else {
            v
        }
    }

    fn copied(&mut self, copy: bool, value: Js<'d>) -> Js<'d> {
        if copy {
            let copier = self.rt("copyData");
            call(self.a, copier, &[value])
        } else {
            value
        }
    }

    fn callback(&mut self, param: Js<'d>, n: usize, copies: Option<&(Vec<bool>, bool)>) -> Js<'d> {
        let (args, result) = copies.map_or((&[][..], false), |(a, r)| (a.as_slice(), *r));
        if n == 1 && !result && !args.contains(&true) {
            return param;
        }
        let xs: Vec<String> = (0..n).map(|k| format!("$x{k}")).collect();
        let mut applied = param;
        for (k, x) in xs.iter().enumerate() {
            let x = self.copied(args.get(k) == Some(&true), self.leaf(x));
            applied = call(self.a, applied, &[x]);
        }
        let applied = self.copied(result, applied);
        self.lambda_of(&xs.join(", "), applied)
    }
}

#[cfg(test)]
mod tests {
    use super::trusted_runtime_package;

    #[test]
    fn only_runtime_and_adapter_package_paths_are_trusted() {
        assert!(trusted_runtime_package("@flick-lang/runtime/rt"));
        assert!(trusted_runtime_package(
            "@flick-lang/effect-ts/effect/Effect"
        ));
        assert!(trusted_runtime_package("flick:Effect"));
        assert!(!trusted_runtime_package("@flick-lang/runtime-extra"));
        assert!(!trusted_runtime_package("@flick-lang/effect-ts-extra"));
    }
}
