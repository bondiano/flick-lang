//! Services: the tag a service is named by, and its operations.

use super::decl::{dict_key, is_closed_dict};
use super::doc::{Js, array, call};
use super::{Gen, names};
use crate::ir::{Stage, operation_arity};
use flick_ir::Dict;

impl<'d> Gen<'_, 'd> {
    /// `S.op`, whose implementation is given `dicts` when it is looked up.
    /// On rt (`self.kernel`), operations with arity > 0 and only closed
    /// dictionaries are created once per module (#1076).
    pub(super) fn operation(
        &mut self,
        service: &str,
        name: &str,
        stages: &[Stage],
        raw_dicts: &[Dict],
    ) -> Js<'d> {
        let arity = operation_arity(stages);
        if self.kernel && arity > 0 && raw_dicts.iter().all(is_closed_dict) {
            return self.hoisted_operation(service, name, arity, raw_dicts);
        }
        let dicts: Vec<Js<'d>> = raw_dicts.iter().map(|d| self.dict(d)).collect();
        self.operation_inline(service, name, stages, &dicts)
    }

    fn operation_inline(
        &mut self,
        service: &str,
        name: &str,
        stages: &[Stage],
        dicts: &[Js<'d>],
    ) -> Js<'d> {
        let tag = self.service_ref(service);
        let op = match stages.iter().find(|&&s| s != Stage::Pure) {
            Some(Stage::Sync) if !self.kernel => self.rt("syncOperation"),
            _ => self.rt("operation"),
        };
        let arity = operation_arity(stages);
        let name = self.string(name);
        let arity = self.leaf(&arity.to_string());
        if dicts.is_empty() {
            call(self.a, op, &[tag, name, arity])
        } else {
            call(self.a, op, &[tag, name, arity, array(self.a, dicts)])
        }
    }

    fn hoisted_operation(
        &mut self,
        service: &str,
        name: &str,
        arity: usize,
        raw_dicts: &[Dict],
    ) -> Js<'d> {
        let mut key = format!("{service}:{name}:{arity}");
        for d in raw_dicts {
            key.push(':');
            key.push_str(&dict_key(d));
        }
        if let Some((op_name, lazy)) = self.op_helpers.get(&key) {
            return if *lazy {
                call(self.a, self.leaf(&format!("{op_name}$")), &[])
            } else {
                self.leaf(op_name)
            };
        }
        let eager = self.op_eager_safe(service, raw_dicts);
        let tag = self.service_ref(service);
        let op = self.rt("operation");
        let op_str = self.string(name);
        let arity_js = self.leaf(&arity.to_string());
        let init = if raw_dicts.is_empty() {
            call(self.a, op, &[tag, op_str, arity_js])
        } else {
            let dicts: Vec<Js<'d>> = raw_dicts.iter().map(|d| self.dict(d)).collect();
            call(self.a, op, &[tag, op_str, arity_js, array(self.a, &dicts)])
        };
        let id = self.op_helpers.len();
        let op_name = format!("$op_{id}");
        self.emit_hoisted_op(&op_name, init, eager);
        self.op_helpers.insert(key, (op_name.clone(), !eager));
        if eager {
            self.leaf(&op_name)
        } else {
            call(self.a, self.leaf(&format!("{op_name}$")), &[])
        }
    }

    fn op_eager_safe(&self, service: &str, raw_dicts: &[Dict]) -> bool {
        let (service_mod, service_name) = service.rsplit_once('.').unwrap_or(("", service));
        let svc_ident = names::service(service_name);
        let relocated = (self.location)(service_mod, &svc_ident);
        let target = relocated.as_deref().unwrap_or(service_mod);
        let tag_safe = if target == self.physical {
            self.emitted_items.contains(&svc_ident)
        } else {
            true
        };
        tag_safe && raw_dicts.iter().all(|d| self.op_dict_eager_safe(d))
    }

    fn op_dict_eager_safe(&self, dict: &Dict) -> bool {
        match dict {
            Dict::Instance { module, name, args } => {
                let head_ok = if module == self.module {
                    self.emitted_items.contains(&names::instance(name))
                } else {
                    self.dict_eager_safe(dict)
                };
                head_ok && args.iter().all(|a| self.op_dict_eager_safe(a))
            }
            Dict::Super { dict, .. } => self.op_dict_eager_safe(dict),
            Dict::Structural { fields, .. } => fields.iter().all(|f| self.op_dict_eager_safe(f)),
            Dict::Primitive { .. } => true,
            _ => false,
        }
    }

    /// The tag of the service `key`, `M.S`.
    pub(super) fn service_ref(&mut self, key: &str) -> Js<'d> {
        let (module, name) = key.rsplit_once('.').unwrap_or(("", key));
        self.global(module, &names::service(name))
    }
}
