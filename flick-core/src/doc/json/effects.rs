//! Effect summarization and signature/field formatting helpers for the JSON
//! documentation catalog.

use std::collections::{BTreeSet, HashMap};
use std::fmt::Write as _;

use super::{DocEffects, DocField, DocFieldMode, DocSignature, DocTypeForm, DocTypeRef};
use crate::doc::comments::parse_directives;
use crate::iface::{Decl, Export};
use crate::syntax::fields::FieldMode;
use crate::types::lang::Lang;
use crate::types::{
    Form, Fundep, Row, Type, TypeToken, show_signature, show_signature_tokens, show_type,
    show_type_tokens, slot_parts,
};

pub(super) fn split_doc(raw: Option<String>) -> (bool, Option<String>) {
    match raw {
        Some(text) => {
            let parsed = parse_directives(&text);
            let body = (!parsed.body.is_empty()).then_some(parsed.body);
            (parsed.hidden, body)
        }
        None => (false, None),
    }
}

pub(super) fn classify_form(export: &Export, form: &Form) -> DocTypeForm {
    match form {
        Form::Adt { .. } => DocTypeForm::Adt,
        Form::Error => DocTypeForm::Error,
        Form::Alias { .. } => DocTypeForm::Alias,
        Form::Kind { .. } => DocTypeForm::Kind,
        Form::TypeLet { .. } => DocTypeForm::TypeLet,
        Form::ModuleContract { .. } => DocTypeForm::ModuleContract,
        Form::ModuleSignature { .. } => DocTypeForm::ModuleSignature,
        Form::Nominal { .. } | Form::KindMember => {
            if export.decl == Decl::Opaque {
                DocTypeForm::Opaque
            } else {
                DocTypeForm::Nominal
            }
        }
        Form::Class { .. } | Form::Service { .. } => unreachable!(),
    }
}

pub(super) fn doc_type_signature(ty: &Type) -> DocSignature {
    DocSignature {
        text: show_type(ty),
        tokens: show_type_tokens(ty),
    }
}

pub(super) fn doc_value_signature(ty: &Type) -> DocSignature {
    DocSignature {
        text: show_signature(ty),
        tokens: show_signature_tokens(ty),
    }
}

pub(super) fn empty_sig() -> DocSignature {
    DocSignature {
        text: "?".to_owned(),
        tokens: vec![TypeToken::Punct {
            text: "?".to_owned(),
        }],
    }
}

pub(super) fn format_fundeps(params: &[String], fundeps: &[Fundep]) -> Vec<String> {
    fundeps
        .iter()
        .map(|fd| {
            let mut out = String::new();
            for (i, &idx) in fd.from.iter().enumerate() {
                if i > 0 {
                    out.push(' ');
                }
                if let Some(p) = params.get(idx) {
                    out.push_str(p);
                }
            }
            out.push_str(" -> ");
            for (i, &idx) in fd.to.iter().enumerate() {
                if i > 0 {
                    out.push(' ');
                }
                if let Some(p) = params.get(idx) {
                    let _ = write!(out, "{p}");
                }
            }
            out
        })
        .collect()
}

pub(super) fn extract_record_fields(
    parent_name: &str,
    row: &Row,
    member_map: &HashMap<(String, String), String>,
) -> Vec<DocField> {
    row.entries
        .iter()
        .map(|(label, ty)| {
            let (mode, ty) = slot_parts(ty);
            let field_mode = match mode {
                FieldMode::Plain => DocFieldMode::Plain,
                FieldMode::Mutable => DocFieldMode::Mutable,
                FieldMode::Atomic => DocFieldMode::Atomic,
            };
            let (optional, inner) = row
                .optional_payload(label, ty)
                .filter(|_| mode == FieldMode::Plain)
                .map_or((false, ty), |inner| (true, inner));
            let field_name = label.to_string();
            let doc = member_map
                .get(&(parent_name.to_owned(), field_name.clone()))
                .cloned()
                .map(|d| parse_directives(&d).body)
                .filter(|d| !d.is_empty());
            DocField {
                name: field_name,
                optional,
                mode: field_mode,
                signature: doc_type_signature(inner),
                doc,
            }
        })
        .collect()
}

pub(super) fn pure_effects() -> DocEffects {
    DocEffects {
        pure: true,
        polymorphic_services: false,
        polymorphic_errors: false,
        services: Vec::new(),
        errors: Vec::new(),
    }
}

#[derive(Default)]
struct EffectAccumulator {
    services: BTreeSet<DocTypeRef>,
    errors: BTreeSet<DocTypeRef>,
    poly_services: bool,
    poly_errors: bool,
}

fn collect_effect_row(t: &Type, acc: &mut EffectAccumulator, is_error_row: bool) {
    match t {
        Type::Row(row) => {
            for (_, item) in &row.entries {
                let (head, args) = item.spine();
                if head.is_lang(Lang::Fail) {
                    if let [err_row] = args[..] {
                        collect_effect_row(err_row, acc, true);
                    }
                } else if let Type::Con { module, name } = head
                    && !module.is_empty()
                {
                    let r = DocTypeRef {
                        module: module.to_string(),
                        name: name.to_string(),
                    };
                    if is_error_row {
                        acc.errors.insert(r);
                    } else {
                        acc.services.insert(r);
                    }
                }
            }
            if let Some(tail) = &row.tail {
                collect_effect_row(tail, acc, is_error_row);
            }
        }
        Type::Without { row, .. } => collect_effect_row(row, acc, is_error_row),
        Type::Union(a, b) => {
            collect_effect_row(a, acc, is_error_row);
            collect_effect_row(b, acc, is_error_row);
        }
        Type::Var(_) | Type::Skolem(_) => {
            if is_error_row {
                acc.poly_errors = true;
            } else {
                acc.poly_services = true;
            }
        }
        _ => {}
    }
}

fn walk_effect_type(t: &Type, acc: &mut EffectAccumulator) {
    match t {
        Type::Forall { body, .. }
        | Type::Captured { ty: body, .. }
        | Type::Bounded { ty: body, .. } => walk_effect_type(body, acc),
        Type::Fun {
            effects, result, ..
        } => {
            if let Some(e) = effects {
                collect_effect_row(&e.services, acc, false);
                collect_effect_row(&e.errors, acc, true);
            }
            walk_effect_type(result, acc);
        }
        _ => {}
    }
}

pub(super) fn summarize_effects(ty: &Type) -> DocEffects {
    let mut acc = EffectAccumulator::default();
    walk_effect_type(ty, &mut acc);
    let pure =
        acc.services.is_empty() && acc.errors.is_empty() && !acc.poly_services && !acc.poly_errors;
    DocEffects {
        pure,
        polymorphic_services: acc.poly_services,
        polymorphic_errors: acc.poly_errors,
        services: acc.services.into_iter().collect(),
        errors: acc.errors.into_iter().collect(),
    }
}

#[cfg(test)]
mod tests {
    use super::super::{DOC_SCHEMA_VERSION, DocModuleInput, catalog, check_coverage};
    use crate::ir::tests::check_text;

    #[test]
    fn catalog_captures_members_instances_effects_and_hidden_modules() {
        let source = r#"/// Demo module.
module Demo exposing (..)

/// A point.
type alias Point = {
  /// Horizontal axis.
  x : Int;
  /// Vertical axis.
  y : Int
}

/// Shape variants.
type Shape =
  /// Unit circle.
  | Circle Float
  /// Empty point.
  | Dot

/// Printable values.
class Describe a =
  /// Human description.
  describe : a -> String

instance Describe Shape =
  let describe s = match s with
    | Circle _ -> "circle"
    | Dot -> "dot"

/// Logger service.
service Log =
  /// Writes one message.
  write : String -> Unit

/// Failure type.
type error Boom = Boom String

/// Logs a shape.
log_shape : Shape ->{Log; Boom} Unit
let log_shape s =
  Log.write (describe s)
"#;
        let (_, interface) = check_text("Demo", source).expect("checked");
        let inputs = [DocModuleInput {
            interface: &interface,
            package: "demo",
            source,
            module_source_url: Some("https://example.test/Demo.fl".to_owned()),
        }];
        let all = [&interface];
        let cat = catalog(&inputs, &all, &|m| (m == "Demo").then_some(source), &|_| {
            None
        });
        assert_eq!(cat.schema_version, DOC_SCHEMA_VERSION);
        assert_eq!(cat.modules.len(), 1);
        let module = &cat.modules[0];

        // Record alias with field docs
        let point = module
            .types
            .iter()
            .find(|t| t.name == "Point")
            .expect("Point");
        assert_eq!(point.fields.len(), 2);
        assert_eq!(point.fields[0].doc.as_deref(), Some("Horizontal axis."));

        // ADT with constructor docs + typeclass instance
        let shape = module
            .types
            .iter()
            .find(|t| t.name == "Shape")
            .expect("Shape");
        assert_eq!(shape.constructors.len(), 2);
        assert_eq!(shape.constructors[0].doc.as_deref(), Some("Unit circle."));
        assert_eq!(shape.instances.len(), 1);
        assert_eq!(shape.instances[0].class_ref.name, "Describe");

        // Class with method doc + implementor
        let describe = module
            .classes
            .iter()
            .find(|c| c.name == "Describe")
            .expect("Describe");
        assert_eq!(describe.methods.len(), 1);
        assert_eq!(
            describe.methods[0].doc.as_deref(),
            Some("Human description.")
        );
        assert_eq!(describe.implementors.len(), 1);

        // Service with op doc
        let log = module
            .services
            .iter()
            .find(|s| s.name == "Log")
            .expect("Log");
        assert_eq!(log.operations.len(), 1);
        assert_eq!(
            log.operations[0].doc.as_deref(),
            Some("Writes one message.")
        );

        // Value with effect & error summary + tokenized signature
        let log_shape = module
            .values
            .iter()
            .find(|v| v.name == "log_shape")
            .expect("log_shape");
        assert!(!log_shape.effects.pure);
        assert_eq!(log_shape.effects.services.len(), 1);
        assert_eq!(log_shape.effects.services[0].name, "Log");
        assert_eq!(log_shape.effects.errors.len(), 1);
        assert_eq!(log_shape.effects.errors[0].name, "Boom");

        // Coverage passes cleanly
        assert!(check_coverage(&cat, &["demo"]).is_empty());
    }
}
