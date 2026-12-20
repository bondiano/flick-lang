//! Clears documentation-only [`ParamName`] metadata across an [`Interface`]
//! before fingerprinting so renaming or adding parameter names never
//! invalidates downstream compilation caches.

use super::Interface;
use crate::types::{Form, ModuleRequirement, ModuleSignature, TypeDef};

pub(super) fn strip_param_names(interface: &mut Interface) {
    for export in &mut interface.exports {
        if let Some(scheme) = &mut export.scheme {
            *scheme = scheme.strip_param_names();
        }
        if let Some(def) = &mut export.definition {
            strip_def(def);
        }
    }
    for support in &mut interface.support_types {
        strip_def(&mut support.definition);
    }
    for instance in &mut interface.instances {
        for constraint in &mut instance.context {
            *constraint = constraint.strip_param_names();
        }
        instance.head = instance.head.strip_param_names();
    }
    if let Some(sig) = &mut interface.parameterized {
        strip_sig(sig);
    }
    for nested in interface.modules.values_mut() {
        strip_param_names(nested);
    }
}

fn strip_def(def: &mut TypeDef) {
    match &mut def.form {
        Form::Alias { body, .. } => *body = body.strip_param_names(),
        Form::ModuleContract { requirements } => {
            for req in requirements {
                strip_req(req);
            }
        }
        Form::ModuleSignature { signature } => strip_sig(signature),
        Form::Service { operations, .. } => {
            for op in operations {
                op.ty = op.ty.strip_param_names();
            }
        }
        Form::Class {
            supers,
            default_sigs,
            ..
        } => {
            for s in supers {
                *s = s.strip_param_names();
            }
            for (_, ty) in default_sigs {
                *ty = ty.strip_param_names();
            }
        }
        Form::Nominal { .. }
        | Form::Adt { .. }
        | Form::Error
        | Form::Kind { .. }
        | Form::KindMember
        | Form::TypeLet { .. } => {}
    }
}

fn strip_sig(sig: &mut ModuleSignature) {
    match sig {
        ModuleSignature::Structure { requirements } => {
            for req in requirements {
                strip_req(req);
            }
        }
        ModuleSignature::Parameterized {
            parameter, result, ..
        } => {
            strip_sig(parameter);
            strip_sig(result);
        }
    }
}

fn strip_req(req: &mut ModuleRequirement) {
    match req {
        ModuleRequirement::Kind { definition, .. } => strip_def(definition),
        ModuleRequirement::Module { signature, .. } => strip_sig(signature),
        ModuleRequirement::Type { manifest, .. } => {
            if let Some(ty) = manifest {
                *ty = ty.strip_param_names();
            }
        }
        ModuleRequirement::Value { ty, .. } => *ty = ty.strip_param_names(),
        ModuleRequirement::Nominal {
            definition,
            methods,
            ..
        } => {
            if let Some(def) = definition {
                strip_def(def);
            }
            for (_, ty) in methods {
                *ty = ty.strip_param_names();
            }
        }
        ModuleRequirement::Dictionary { head, .. } | ModuleRequirement::Proof { head, .. } => {
            *head = head.strip_param_names();
        }
    }
}
