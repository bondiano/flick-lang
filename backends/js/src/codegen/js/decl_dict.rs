//! Dictionary emission and module-level hoisting for closed dictionaries,
//! direct instance methods, and service operations (#1071, #1076).

use std::mem;

use flick_backend_support::dict_norm::{self, SitePolicy};
use flick_ir::Dict;
use flick_pretty::docvec;

use super::doc::{After, Before, Head, Js, Stmt, array, call};
use super::{Gen, names};

impl<'d> Gen<'_, 'd> {
    pub(super) fn dict(&mut self, dict: &Dict) -> Js<'d> {
        #[cfg(feature = "release-opt")]
        if self.optimize_body() && is_closed_dict(dict) && dict_needs_hoist(dict) {
            return self.hoisted_dict(dict);
        }
        self.dict_inline(dict)
    }

    fn dict_inline(&mut self, dict: &Dict) -> Js<'d> {
        match dict {
            Dict::Instance { module, name, args } => {
                let head = self.global(module, &names::instance(name));
                if args.is_empty() {
                    head
                } else {
                    let args: Vec<Js<'d>> = args.iter().map(|a| self.dict(a)).collect();
                    call(self.a, head, &args)
                }
            }
            Dict::Given(shown) => {
                let param = self
                    .givens
                    .iter()
                    .rev()
                    .find(|(g, _)| g == shown)
                    .map_or_else(
                        || panic!("dictionary `{shown}` is in scope"),
                        |(_, p)| p.clone(),
                    );
                self.leaf(&param)
            }
            Dict::Value { module, name } => self.global(module, &names::ident(name)),
            Dict::Opened { binder, field } => {
                self.leaf(&format!("{}.{field}", names::ident(binder)))
            }
            Dict::Field(local) => self.leaf(&names::ident(local)),
            Dict::Site { place, definition } => {
                let a = self.a;
                let place = self.string(place);
                let definition = self.string(definition);
                super::doc::object(
                    a,
                    &[
                        docvec![a, "place: ", place.doc],
                        docvec![a, "definition: ", definition.doc],
                    ],
                    &[place, definition],
                )
            }
            Dict::Super { dict, class } => {
                let dict = self.dict(dict);
                self.member(dict, &format!("${class}"))
            }
            Dict::Lambda { params, body } => {
                let mark = self.givens.len();
                let bound = self.bind_givens(params);
                let body = self.dict(body);
                self.givens.truncate(mark);
                self.lambda_of(&bound, body)
            }
            Dict::Apply { func, args } => {
                let func = self.dict(func);
                let args: Vec<Js<'d>> = args.iter().map(|a| self.dict(a)).collect();
                call(self.a, func, &args)
            }
            Dict::Structural { class, fields } => {
                let fields: Vec<Js<'d>> = fields.iter().map(|f| self.dict(f)).collect();
                let structural = self.rt("structural");
                let fields = array(self.a, &fields);
                call(self.a, structural, &[self.string(class), fields])
            }
            Dict::Primitive { labels, .. } => {
                let labels: Vec<Js<'d>> = labels.iter().map(|l| self.string(l)).collect();
                array(self.a, &labels)
            }
            Dict::Error => self.leaf("undefined"),
        }
    }

    #[cfg(feature = "release-opt")]
    fn hoisted_dict(&mut self, dict: &Dict) -> Js<'d> {
        let key = dict_key(dict);
        if let Some((name, lazy)) = self.dict_helpers.get(&key) {
            return if *lazy {
                call(self.a, self.leaf(&format!("{name}$")), &[])
            } else {
                self.leaf(name)
            };
        }
        let eager = self.dict_eager_safe(dict);
        let saved_givens = mem::take(&mut self.givens);
        let init = self.dict_inline(dict);
        self.givens = saved_givens;
        let id = self.dict_helpers.len();
        let name = format!("$dc_{id}");
        self.emit_hoisted_binding(&name, init, eager);
        self.dict_helpers.insert(key, (name.clone(), !eager));
        if eager {
            self.leaf(&name)
        } else {
            call(self.a, self.leaf(&format!("{name}$")), &[])
        }
    }

    #[cfg(feature = "release-opt")]
    pub(super) fn hoisted_direct_method(
        &mut self,
        module: &str,
        instance: &str,
        method: &str,
        dict: &Dict,
        args: &[Dict],
        constant: Js<'d>,
    ) -> Js<'d> {
        let key = format!("{module}.{instance}.{method}:{}", dict_key(dict));
        if let Some((name, lazy)) = self.method_helpers.get(&key) {
            return if *lazy {
                call(self.a, self.leaf(&format!("{name}$")), &[])
            } else {
                self.leaf(name)
            };
        }
        let eager = !self.options.builtins.contains(&self.module)
            && module != self.module
            && self.options.has_direct_instance(module, instance)
            && args.iter().all(|a| self.dict_eager_safe(a));
        let arg_js: Vec<Js<'d>> = args.iter().map(|d| self.dict(d)).collect();
        let init = call(self.a, constant, &arg_js);
        let id = self.method_helpers.len();
        let name = format!("$dm_{id}");
        self.emit_hoisted_binding(&name, init, eager);
        self.method_helpers.insert(key, (name.clone(), !eager));
        if eager {
            self.leaf(&name)
        } else {
            call(self.a, self.leaf(&format!("{name}$")), &[])
        }
    }

    #[cfg(feature = "release-opt")]
    fn emit_hoisted_binding(&mut self, name: &str, init: Js<'d>, eager: bool) {
        let stmts = self.hoisted_binding_stmts(name, init, eager);
        self.dict_defs.extend(stmts);
    }

    pub(super) fn emit_hoisted_op(&mut self, name: &str, init: Js<'d>, eager: bool) {
        let stmts = self.hoisted_binding_stmts(name, init, eager);
        self.pending_op_defs.extend(stmts);
    }

    fn hoisted_binding_stmts(&self, name: &str, init: Js<'d>, eager: bool) -> Vec<Stmt<'d>> {
        if eager {
            return vec![self.constant(name, self.pure(init))];
        }
        let a = self.a;
        let assign = Js::code(
            docvec![
                a,
                a.alloc_str(name),
                " ??= ",
                init.at(a, Before::Assign, After::Delimiter)
            ],
            Head::Ident,
            &[init],
        )
        .in_parens();
        let getter = self.lambda_of("", assign);
        vec![
            self.declare(name),
            self.constant(&format!("{name}$"), getter),
        ]
    }

    pub(super) fn dict_eager_safe(&self, dict: &Dict) -> bool {
        if self.options.builtins.contains(&self.module) {
            return false;
        }
        match dict {
            Dict::Instance { module, name, args } => {
                module != self.module
                    && (args.is_empty() || self.options.has_direct_instance(module, name))
                    && args.iter().all(|a| self.dict_eager_safe(a))
            }
            Dict::Super { dict, .. } => self.dict_eager_safe(dict),
            Dict::Structural { fields, .. } => fields.iter().all(|f| self.dict_eager_safe(f)),
            Dict::Lambda { .. } | Dict::Primitive { .. } => true,
            _ => false,
        }
    }
}

/// Whether `dict` depends on no free `Given`, `Opened`, `Field`, `Site`, or
/// module `Value` (#1071, #1977), respecting lexical `Dict::Lambda` binders.
pub(super) fn is_closed_dict(dict: &Dict) -> bool {
    dict_norm::is_closed_dict(dict, SitePolicy::DisallowSite)
}

/// Whether emitting `dict` allocates an object/array/closure or invokes a
/// constructor/dictionary function (and therefore benefits from hoisting once
/// per module, #1071, #1977).
#[cfg(feature = "release-opt")]
fn dict_needs_hoist(dict: &Dict) -> bool {
    match dict {
        Dict::Instance { args, .. } => !args.is_empty(),
        Dict::Super { dict, .. } => dict_needs_hoist(dict),
        Dict::Structural { .. } | Dict::Lambda { .. } | Dict::Apply { .. } => true,
        _ => false,
    }
}

/// Alpha-canonical deduplication key for a closed [`Dict`], encoding
/// `Dict::Lambda` parameters with innermost-rightmost De Bruijn indices so
/// distinct bound parameters never collide and alpha-equivalent lambdas share
/// one hoisted helper.
pub(super) fn dict_key(dict: &Dict) -> String {
    let mut out = String::new();
    let mut bound = Vec::new();
    write_dict_key(dict, &mut bound, &mut out);
    out
}

fn write_dict_key<'a>(dict: &'a Dict, bound: &mut Vec<&'a str>, out: &mut String) {
    match dict {
        Dict::Instance { module, name, args } => {
            out.push_str("I(");
            out.push_str(module);
            out.push(':');
            out.push_str(name);
            for arg in args {
                out.push(',');
                write_dict_key(arg, bound, out);
            }
            out.push(')');
        }
        Dict::Super { dict, class } => {
            out.push_str("S(");
            write_dict_key(dict, bound, out);
            out.push(':');
            out.push_str(class);
            out.push(')');
        }
        Dict::Lambda { params, body } => {
            out.push_str("L(");
            out.push_str(&params.len().to_string());
            out.push(';');
            let mark = bound.len();
            bound.extend(params.iter().map(String::as_str));
            write_dict_key(body, bound, out);
            bound.truncate(mark);
            out.push(')');
        }
        Dict::Apply { func, args } => {
            out.push_str("A(");
            write_dict_key(func, bound, out);
            for arg in args {
                out.push(',');
                write_dict_key(arg, bound, out);
            }
            out.push(')');
        }
        Dict::Given(name) => {
            if let Some(idx) = bound.iter().rev().position(|b| *b == name.as_str()) {
                out.push_str("B(");
                out.push_str(&idx.to_string());
                out.push(')');
            } else {
                out.push_str("G(");
                out.push_str(name);
                out.push(')');
            }
        }
        Dict::Structural { class, fields } => {
            out.push_str("R(");
            out.push_str(class);
            for f in fields {
                out.push(',');
                write_dict_key(f, bound, out);
            }
            out.push(')');
        }
        Dict::Primitive { labels, .. } => {
            out.push_str("P(");
            for (i, l) in labels.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push_str(l);
            }
            out.push(')');
        }
        _ => out.push('?'),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dict_key_distinguishes_bound_params_and_dedups_alpha_equivalent_lambdas() {
        let lam_first = Dict::Lambda {
            params: vec!["$q0".into(), "$q1".into()],
            body: Box::new(Dict::Instance {
                module: "M".into(),
                name: "F".into(),
                args: vec![Dict::Given("$q0".into())],
            }),
        };
        let lam_second = Dict::Lambda {
            params: vec!["$q0".into(), "$q1".into()],
            body: Box::new(Dict::Instance {
                module: "M".into(),
                name: "F".into(),
                args: vec![Dict::Given("$q1".into())],
            }),
        };
        let lam_first_alpha = Dict::Lambda {
            params: vec!["a".into(), "b".into()],
            body: Box::new(Dict::Instance {
                module: "M".into(),
                name: "F".into(),
                args: vec![Dict::Given("a".into())],
            }),
        };
        assert_ne!(
            dict_key(&lam_first),
            dict_key(&lam_second),
            "distinct bound params must not collide"
        );
        assert_eq!(
            dict_key(&lam_first),
            dict_key(&lam_first_alpha),
            "alpha-equivalent lambdas should share one hoisted key"
        );
        assert!(is_closed_dict(&lam_first));
        assert!(!is_closed_dict(&Dict::Lambda {
            params: vec!["$q0".into()],
            body: Box::new(Dict::Given("outer".into())),
        }));
        assert!(!is_closed_dict(&Dict::Value {
            module: "M".into(),
            name: "dyn_d".into(),
        }));
    }
}
