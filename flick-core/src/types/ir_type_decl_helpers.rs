//! Helpers for lowering module type declarations, foreign type forms, and
//! variant record field orders into `flick_ir`.

use std::collections::BTreeSet;

use flick_ir::{ForeignTypeForm, IrType};

use super::Checker;
use super::ir_types::IrTypeLower;
use super::ty::Type;
use super::typing::DataLift;
use crate::syntax::attr::attr_parts;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::literal::string_value;

impl Checker<'_> {
    pub(super) fn collect_foreign_type_forms(&self, attrs: &[&Node]) -> Vec<ForeignTypeForm> {
        let mut forms = Vec::new();
        for attr in attrs {
            let Some(parts) = attr_parts(attr, self.text) else {
                continue;
            };
            if parts.namespaced
                || parts.name == "ts"
                || self
                    .options
                    .foreign_backend
                    .type_form_attribute(parts.name)
                    .is_none()
            {
                continue;
            }
            let rest: Vec<(K, &str)> = attr
                .child_tokens()
                .filter(|t| t.start >= parts.name_end)
                .map(|t| (t.kind, t.text(self.text)))
                .collect();
            match rest.as_slice() {
                [(K::Ident, "none")] => forms.push(ForeignTypeForm {
                    attr: parts.name.to_owned(),
                    form: "none".to_owned(),
                    from: None,
                }),
                [(K::String, form)] => forms.push(ForeignTypeForm {
                    attr: parts.name.to_owned(),
                    form: string_value(form),
                    from: None,
                }),
                [
                    (K::Ident, "from" | "import"),
                    (K::String, pkg),
                    (K::String, form),
                ] => forms.push(ForeignTypeForm {
                    attr: parts.name.to_owned(),
                    form: string_value(form),
                    from: Some(string_value(pkg)),
                }),
                _ => {}
            }
        }
        forms
    }
}

pub(super) fn fun_params(mut ty: &Type) -> Vec<&Type> {
    let mut out = Vec::new();
    while let Type::Fun { param, result, .. } = ty {
        out.push(param.as_ref());
        ty = result;
    }
    out
}

pub(super) fn collect_free_vars(ty: &IrType, out: &mut BTreeSet<String>) {
    match ty {
        IrType::Var(v) => {
            out.insert(v.clone());
        }
        IrType::Record { fields, tail } => {
            for (_, t) in fields {
                collect_free_vars(t, out);
            }
            if let Some(t) = tail {
                out.insert(t.clone());
            }
        }
        IrType::Forall {
            vars,
            constraints,
            body,
        } => {
            let mut inner = BTreeSet::new();
            for c in constraints {
                for a in &c.args {
                    collect_free_vars(a, &mut inner);
                }
            }
            collect_free_vars(body, &mut inner);
            for v in vars {
                inner.remove(v);
            }
            out.extend(inner);
        }
        other => other.each_child(&mut |c| collect_free_vars(c, out)),
    }
}

pub(super) fn variant_record_labels_written(variant: &Node, text: &str) -> Option<Vec<String>> {
    let mut fields = variant.nodes().filter(|n| super::convert::is_type(n.kind));
    let (record, None) = (fields.next()?, fields.next()) else {
        return None;
    };
    if record.kind != K::RecordType {
        return None;
    }
    record
        .nodes()
        .map(|f| {
            (f.kind == K::RecordTypeField).then(|| {
                f.child_tokens()
                    .find(|t| t.kind == K::Ident)
                    .map(|t| t.text(text).to_owned())
            })?
        })
        .collect::<Option<_>>()
}

pub(super) fn lower_adt_lift_fields(lower: &mut IrTypeLower<'_, '_>, dl: &mut DataLift) {
    match dl {
        DataLift::Direct(_) => {}
        DataLift::Fun { param, result, .. } => {
            if let Some(p) = param {
                lower_adt_lift_fields(lower, p);
            }
            if let Some(r) = result {
                lower_adt_lift_fields(lower, r);
            }
        }
        DataLift::Eff(inner) | DataLift::List(inner) | DataLift::Seq(inner) => {
            lower_adt_lift_fields(lower, inner);
        }
        DataLift::Record(fields) => {
            for (_, field) in fields {
                if let Some(f) = field {
                    lower_adt_lift_fields(lower, f);
                }
            }
        }
        DataLift::Tuple(elems) => {
            for elem in elems.iter_mut().flatten() {
                lower_adt_lift_fields(lower, elem);
            }
        }
        DataLift::Adt { ctors } => {
            for ctor in ctors {
                ctor.pat_ir_fields = ctor
                    .pat_fields
                    .iter()
                    .filter_map(|t| lower.lower(t))
                    .collect();
                if ctor.pat_ir_fields.len() != ctor.pat_fields.len() {
                    ctor.pat_ir_fields.clear();
                }
                ctor.out_ir_fields = ctor
                    .out_fields
                    .iter()
                    .filter_map(|t| lower.lower(t))
                    .collect();
                if ctor.out_ir_fields.len() != ctor.out_fields.len() {
                    ctor.out_ir_fields.clear();
                }
                for field in ctor.fields.iter_mut().flatten() {
                    lower_adt_lift_fields(lower, field);
                }
            }
        }
    }
}
