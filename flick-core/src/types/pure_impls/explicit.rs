//! A signed `@specialize` declaration is a private implementation of the
//! ordinary signature. It never participates in resolving a source name.

use std::collections::{HashMap, HashSet};

use crate::diagnostics::codes;
use crate::iface::Namespace;
use crate::resolve::declarations;
use crate::resolve::specializations::{Variant, fresh_name};
use crate::syntax::attr::SpecializeMode;
use crate::syntax::cst::Node;
use crate::types::ty::{ArrowStage, Binder, Type};
use crate::types::{Checker, classes, lang::Lang};

impl Checker<'_> {
    /// Assign symbols before collecting values so the general definition may
    /// be written either before or after its specializations.
    pub(in crate::types) fn name_specializations(&mut self, tree: &Node, variants: &[Variant<'_>]) {
        if variants.is_empty() {
            return;
        }
        let mut taken: HashSet<_> = declarations(tree, self.text, self.file)
            .into_iter()
            .filter(|d| d.namespace == Namespace::Value)
            .map(|d| d.name)
            .collect();
        taken.extend(variants.iter().map(|v| v.binder.text(self.text).to_owned()));
        for variant in variants {
            let owner = variant.binder.text(self.text);
            let name = fresh_name(owner, variant.mode, |s| taken.contains(s));
            taken.insert(name.clone());
            if self
                .typing
                .specializations
                .insert(variant.decl.range(), name)
                .is_some()
            {
                self.error(
                    codes::S014,
                    self.span(variant.attribute),
                    "a declaration takes only one `@specialize` attribute",
                );
            }
        }
    }

    pub(in crate::types) fn collect_explicit_impls(&mut self, variants: &[Variant<'_>]) {
        // A pure callback also fits many synchronous signatures. Give the
        // narrower variant precedence independent of declaration order.
        for mode in [SpecializeMode::Pure, SpecializeMode::Sync] {
            let mut seen = HashSet::new();
            for variant in variants.iter().filter(|v| v.mode == mode) {
                let owner = variant.binder.text(self.text);
                let span = self.span(variant.attribute);
                if !seen.insert(owner) {
                    self.error(
                        codes::S014,
                        span,
                        format!("duplicate specialization of `{owner}` for this mode"),
                    );
                    continue;
                }
                let Some(general) = self.signed_type(owner) else {
                    self.error(codes::S014, span, format!("`@specialize` needs a general declaration of `{owner}` with a signature in this module"));
                    continue;
                };
                let symbol = self.typing.specializations[&variant.decl.range()].clone();
                let general = self.exported(&general);
                let scheme = if let Some(written) = self.signed_type(&symbol) {
                    let scheme = self.exported(&written);
                    if !self.compatible_specialization(&general, &scheme, mode) {
                        self.error(codes::S014, span, format!("the specialization of `{owner}` must match the parameters and result of its general signature"));
                        continue;
                    }
                    scheme
                } else {
                    let Some(projected) = self.projected_specialization(&general, mode) else {
                        self.error(codes::S014, span, format!("cannot infer this specialization of `{owner}` from its callback effects; give the variant a signature"));
                        continue;
                    };
                    self.install_specialization(&symbol, &projected);
                    projected
                };
                let candidate = (symbol, scheme);
                if let Some((_, helpers)) = self
                    .typing
                    .pure_impls
                    .iter_mut()
                    .find(|(name, _)| name == owner)
                {
                    helpers.push(candidate);
                } else {
                    self.typing
                        .pure_impls
                        .push((owner.to_owned(), vec![candidate]));
                }
            }
        }
    }

    /// Checking a variant must not refine its callers' inferred type. Close
    /// only rows that belong to a narrowed callback, then require the same
    /// arguments, result and dictionary parameters in both directions. The
    /// ordinary call-site matcher checks ownership bounds at each use.
    fn compatible_specialization(
        &self,
        general: &Type,
        candidate: &Type,
        mode: SpecializeMode,
    ) -> bool {
        let (vars, constraints, body) = scheme_parts(general);
        let (other_vars, other_constraints, other_body) = scheme_parts(candidate);
        let mut projected = body.clone();
        let mut rows = Vec::new();
        if !narrow_callbacks(&mut projected, other_body, mode, false, &mut rows) {
            return false;
        }
        let expected = self.specialized_shape(projected, constraints, &rows);
        let actual = self.specialized_shape(other_body.clone(), other_constraints, &[]);
        self.match_type(&actual, &expected, &vars, None, &mut HashMap::new())
            && self.match_type(&expected, &actual, &other_vars, None, &mut HashMap::new())
    }

    fn specialized_shape(
        &self,
        mut body: Type,
        mut constraints: Vec<Type>,
        rows: &[(String, Type)],
    ) -> Type {
        self.specialize_signature(&mut body, &mut constraints, rows);
        constraints.push(body);
        Type::Tuple(constraints).with_canonical_pure_arrows()
    }

    /// Written and inferred variants use the same row substitution and
    /// keep the same dictionaries for effects that remain on the operation.
    pub(super) fn specialize_signature(
        &self,
        body: &mut Type,
        constraints: &mut Vec<Type>,
        rows: &[(String, Type)],
    ) {
        // A callback with no services needs neither a provider nor
        // evidence of detachment. Keep the stream's own obligations.
        constraints.retain(|c| {
            !classes::args_of(c, Lang::Provided)
                .or_else(|| classes::args_of(c, Lang::Detached))
                .is_some_and(|args| {
                    args.first()
                        .is_some_and(|r| self.is_closed_empty_effect_row(&r.substitute(rows)))
                })
        });
        for ty in constraints.iter_mut().chain([body]) {
            *ty = self.normalize_specialized_rows(&ty.substitute(rows));
        }
    }

    fn normalize_specialized_rows(&self, ty: &Type) -> Type {
        let mut ty = ty.map_children(&mut |child| self.normalize_specialized_rows(child));
        if ty.is_pure_arrow()
            && let Type::Fun { effects, stage, .. } = &mut ty
            && effects
                .as_ref()
                .is_some_and(|e| !e.direct && e.provides.is_none())
        {
            *effects = None;
            *stage = ArrowStage::Pure;
        }
        super::collapse_repeated_capture(&mut ty);
        match ty {
            Type::Union(..) | Type::Without { .. } => self.store.normalize(&ty).into_type(),
            Type::Row(ref row) if matches!(row.tail.as_deref(), Some(Type::Row(_))) => {
                self.store.normalize(&ty).into_type()
            }
            _ => ty,
        }
    }
}

fn scheme_parts(mut ty: &Type) -> (HashMap<&str, &Binder>, Vec<Type>, &Type) {
    let mut params = HashMap::new();
    let mut constraints = Vec::new();
    while let Type::Forall {
        vars,
        constraints: required,
        body,
    } = ty
    {
        params.extend(vars.iter().map(|v| (v.name.as_str(), v)));
        constraints.extend_from_slice(required);
        ty = body;
    }
    (params, constraints, ty)
}

/// Walk the parameter arrows together. A record of callbacks and a curried
/// callback can each narrow several arrows. Other rows, including effects
/// required by the traversal itself, stay in the projected signature.
fn narrow_callbacks(
    general: &mut Type,
    mut candidate: &Type,
    mode: SpecializeMode,
    callback: bool,
    rows: &mut Vec<(String, Type)>,
) -> bool {
    while let Type::Captured { ty, .. } | Type::Bounded { ty, .. } | Type::Forall { body: ty, .. } =
        candidate
    {
        candidate = ty;
    }
    match (general, candidate) {
        (
            Type::Captured { ty, .. } | Type::Bounded { ty, .. } | Type::Forall { body: ty, .. },
            _,
        ) => narrow_callbacks(ty, candidate, mode, callback, rows),
        (Type::Record(fields), Type::Record(other)) if callback => {
            let mut changed = false;
            for (label, field) in &mut fields.entries {
                if let Some(other_field) = other.get(label) {
                    changed |= narrow_callbacks(field, other_field, mode, true, rows);
                }
            }
            changed
        }
        (
            Type::Fun {
                param,
                effects,
                result,
                ..
            },
            Type::Fun {
                param: other_param,
                effects: other_effects,
                result: other_result,
                ..
            },
        ) => {
            let mut changed = !callback && narrow_callbacks(param, other_param, mode, true, rows);
            changed |= narrow_callbacks(result, other_result, mode, callback, rows);
            if callback && let Some(e) = effects {
                let mut close = |row: &Type| {
                    // A row can also index the value passed to the callback.
                    // A pure answer to an Entry p e a still accepts every e.
                    if let Type::Var(name) = row
                        && !param.contains(&mut |ty| ty == row)
                        && !result.contains(&mut |ty| ty == row)
                    {
                        rows.push((name.clone(), Type::empty_row()));
                    }
                };
                match (mode, other_effects) {
                    (SpecializeMode::Pure, None) => {
                        close(&e.services);
                        close(&e.errors);
                        *effects = None;
                        changed = true;
                    }
                    (SpecializeMode::Sync, Some(other))
                        if matches!(e.services, Type::Var(_))
                            && other.services == Type::empty_row()
                            && other.errors != Type::empty_row() =>
                    {
                        close(&e.services);
                        changed = true;
                    }
                    _ => {}
                }
            }
            changed
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use crate::diagnostics::codes;
    use crate::ir::tests::{check_text, lower_text};

    #[test]
    fn curried_callbacks_retain_their_outer_capture() {
        let source = r"module App exposing (..)

apply : (a -> b ->{r; e} a)^c -> a -> (b ->{r; e} a)^c
let apply f a b = f a b

automatic : (a -> b ->{r; e} a)^c -> a -> (b ->{r; e} a)^c
let automatic f a b = f a b

@specialize pure
apply : (a -> b -> a)^c -> a -> (b -> a)^c
let apply f a b = f a b
";
        let (_, interface) = check_text("App", source).expect("curried callback");
        let implementation = |owner: &str| {
            let (_, variants) = interface
                .pure_impls
                .iter()
                .find(|(name, _)| name == owner)
                .expect("pure implementation");
            &variants[0].1
        };
        assert_eq!(implementation("automatic"), implementation("apply"));
    }

    #[test]
    fn a_pure_callback_can_still_take_data_indexed_by_its_error_row() {
        let source = r"module App exposing (..)

type alias Decision (e : ErrorRow) = Failure e ->{IO; e} Int

choose : Decision e -> Int
let choose _ = 1

@specialize pure
choose : (Failure e -> Int) -> Int
let choose _ = 1
";
        let (_, interface) = check_text("App", source).expect("retain the input error row");
        assert!(
            interface
                .pure_impls
                .iter()
                .any(|(name, _)| name == "choose")
        );
    }

    #[test]
    fn rejects_missing_duplicate_or_unrelated_variants() {
        let general = "apply : (a ->{r; e} b) -> a ->{r; e} b\nlet apply f x = f x\n";
        let pure = "@specialize pure\napply : (a -> b) -> a -> b\nlet apply f x = f x\n";
        let unrelated = "@specialize pure\napply : String -> String\nlet apply x = x\n";
        for declarations in [
            pure.to_owned(),
            format!("{pure}\n{general}\n{pure}"),
            format!("{general}\n{unrelated}"),
        ] {
            let source = format!("module App exposing (..)\n\n{declarations}");
            let diagnostics = lower_text("App", &source).expect_err("invalid specialization");
            assert!(
                diagnostics.iter().any(|d| d.code == codes::S014),
                "{diagnostics:?}"
            );
        }
    }

    #[test]
    fn specialization_must_narrow_the_callback_and_preserve_unrelated_effects_and_constraints() {
        for (mode, signature) in [
            ("pure", "(a ->{IO} a) -> a ->{IO} a"),
            ("sync", "(a -> a) -> a ->{IO} a"),
            ("pure", "(a -> a) -> a -> a"),
            ("pure", "Show a => (a -> a) -> a ->{IO} a"),
        ] {
            let source = format!(
                "module App exposing (..)\n\napply : (a ->{{r; e}} a) -> a ->{{IO | r; e}} a\nlet apply f a = f a\n\n@specialize {mode}\napply : {signature}\nlet apply f a = f a\n"
            );
            let diagnostics = lower_text("App", &source).expect_err("invalid specialization");
            assert!(
                diagnostics.iter().any(|d| d.code == codes::S014),
                "{diagnostics:?}"
            );
        }
    }

    #[test]
    fn grouped_foreign_uses_private_symbol_and_original_host_binding() {
        use flick_ir::{Binding, ItemKind};

        let source = r#"module App exposing (..)

apply : (Int ->{r; e} Int) -> Int ->{r; e} Int
let apply f x = f x

foreign from "./host.ts"
  retention call
{
  @specialize pure
  pure apply : (Int -> Int) -> Int -> Int "applyFast"
    arity 2
}

bump : Int -> Int
let bump x = apply (+ 1) x
"#;
        let (module, interface) = check_text("App", source).expect("grouped specialization");
        assert!(module.items.iter().any(|item| matches!(&item.kind,
            ItemKind::Foreign(f) if f.name == "apply_pure"
                && matches!(&f.binding, Binding::Module { name, .. } if name == "applyFast")
        )));
        assert!(
            interface
                .exports
                .iter()
                .all(|e| e.entity.name != "apply_pure")
        );
    }

    #[test]
    fn internal_name_does_not_shadow_an_ordinary_value() {
        let source = r"module App exposing (..)

@specialize pure
apply : (a -> b) -> a -> b
let apply f x = f x

apply : (a ->{r; e} b) -> a ->{r; e} b
let apply f x = f x

apply_pure : Int
let apply_pure = 42

answer : Int
let answer = apply (+ 1) apply_pure
";
        let (_, interface) = check_text("App", source).expect("independent declarations");
        let (_, helpers) = interface
            .pure_impls
            .iter()
            .find(|(n, _)| n == "apply")
            .expect("private candidate");
        assert_eq!(helpers.len(), 1);
        assert_ne!(helpers[0].0, "apply_pure");
        assert!(
            interface
                .exports
                .iter()
                .all(|e| e.entity.name != helpers[0].0)
        );
    }
}
