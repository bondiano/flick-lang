//! Lowering checker [`Type`]s into interned [`flick_ir::IrType`]s.

use std::collections::{BTreeSet, HashMap};

use flick_ir::{Constraint, IrType, Quantified, TypeInterner, TypeRef};

use super::Checker;
use super::env::Form;
use super::kinds::Kind;
use super::lang::{self, Lang};
use super::options::ModuleLookup;
use super::ty::{Binder, Type};
use super::typing::passes_dictionary;
use crate::iface::Namespace;
use crate::resolve::Interface;

mod calls;
mod records;
mod storage;

/// Whether a type parameter or argument of kind `kind` affects value layout.
///
/// Effect, service, error, capture, region, symbol, and constraint parameters
/// carry no layout information. A `Local` owner has separate region evidence.
pub(crate) fn is_layout_kind(kind: &Kind) -> bool {
    match kind {
        Kind::Type | Kind::Module | Kind::Var(_) | Kind::Meta(_) => true,
        Kind::App(head, _) => is_layout_kind(head),
        Kind::Named { module, name } => ![Lang::RowKeys, Lang::RowFieldType, Lang::RowTruth]
            .iter()
            .any(|role| lang::is(*role, module, name)),
        Kind::Row(inner) => is_layout_kind(inner),
        Kind::Arrow(_, result) | Kind::Fun(_, result) => is_layout_kind(result),
        Kind::ServiceRow
        | Kind::ErrorRow
        | Kind::CaptureRow
        | Kind::Symbol
        | Kind::Region
        | Kind::Constraint
        | Kind::Service
        | Kind::Nat
        | Kind::Int
        | Kind::Char
        | Kind::List(_)
        | Kind::Tuple(_) => false,
    }
}

/// Whether `ty` is a non-layout row/symbol argument (effect, service, error,
/// capture, or region) that should be omitted when lowering higher-kinded
/// applications, as opposed to an unresolved `Meta` or `Error` which must erase
/// the enclosing IR type.
fn is_non_layout_type(ty: &Type) -> bool {
    match ty {
        Type::Symbol(_) | Type::Union(..) | Type::Without { .. } => true,
        Type::Captured { ty, .. } | Type::Bounded { ty, .. } => is_non_layout_type(ty),
        _ => false,
    }
}

/// Parameter kinds of a type constructor's kind `k1 -> k2 -> ... -> res`.
pub(super) fn kind_params(mut kind: &Kind) -> Vec<&Kind> {
    let mut out = Vec::new();
    while let Kind::Arrow(param, result) = kind {
        out.push(param.as_ref());
        kind = result;
    }
    out
}

/// Collects all outer `Forall` binders (skipping `Captured` / `Bounded`) and
/// dictionary-passing constraints, returning `(binders, constraints, inner)`.
pub(super) fn peel_scheme(ty: &Type) -> (Vec<Binder>, Vec<Type>, &Type) {
    let mut vars = Vec::new();
    let mut constraints = Vec::new();
    let mut cur = ty;
    loop {
        match cur {
            Type::Captured { ty, .. } | Type::Bounded { ty, .. } => cur = ty,
            Type::Forall {
                vars: vs,
                constraints: cs,
                body,
            } => {
                vars.extend(vs.iter().cloned());
                constraints.extend(cs.iter().cloned());
                cur = body;
            }
            _ => break,
        }
    }
    (vars, constraints, cur)
}

/// Lowers checker types into interned [`TypeRef`]s using the module's solved
/// environment and unification store.
pub(super) struct IrTypeLower<'a, 'c> {
    checker: &'a Checker<'c>,
    ir_lookup: Option<ModuleLookup<'a>>,
    pub(super) storage_regions: HashMap<u32, String>,
    pub(super) erased_skolems: HashMap<u32, Type>,
    unsealed_cache: HashMap<String, Option<Interface>>,
    pub(super) interner: TypeInterner,
    /// The hidden type parameters the types lowered since this was cleared
    /// name: the type-level calls in them that wait.
    pub(super) waiting: BTreeSet<String>,
    /// Whether one of those types is a declared type with hidden
    /// parameters applied to fewer arguments than it takes.
    pub(super) unanswered: bool,
}

impl<'a, 'c> IrTypeLower<'a, 'c> {
    #[cfg(test)]
    pub(super) fn new(checker: &'a Checker<'c>) -> Self {
        Self::with_lookup(checker, None)
    }

    pub(super) fn with_lookup(
        checker: &'a Checker<'c>,
        ir_lookup: Option<ModuleLookup<'a>>,
    ) -> Self {
        IrTypeLower {
            checker,
            ir_lookup,
            storage_regions: HashMap::new(),
            erased_skolems: HashMap::new(),
            unsealed_cache: HashMap::new(),
            interner: TypeInterner::new(),
            waiting: BTreeSet::new(),
            unanswered: false,
        }
    }

    /// Lowers `ty` after zonking and resolving aliases; returns `None` when
    /// `ty` contains an unresolved `Meta` or `Error` (erased path).
    pub(super) fn lower(&mut self, ty: &Type) -> Option<TypeRef> {
        let zonked = self.checker.zonk(ty);
        self.convert(&zonked, 0)
    }

    /// Lowers a scheme `(type_params, dict_constraints, body_ty)` by peeling
    /// outer `Forall`s into layout-relevant `type_params` and dictionary
    /// `constraints`.
    pub(super) fn lower_scheme(
        &mut self,
        scheme: &Type,
    ) -> Option<(Vec<String>, Vec<Constraint>, TypeRef)> {
        let zonked = self.checker.zonk(scheme);
        let (vars, constraints, body) = peel_scheme(&zonked);
        let dict_constraints = self.lower_constraints(&constraints);
        let body_ty = self.convert(body, 0)?;
        let mut type_params = Self::ir_params(&vars, body, Some(&body_ty));
        for call in self.checker.hidden_calls(&zonked) {
            let name = self.call_name(&call, 0);
            if !type_params.contains(&name) {
                type_params.push(name);
            }
        }
        Some((type_params, dict_constraints, body_ty))
    }

    pub(super) fn lower_constraints(&mut self, constraints: &[Type]) -> Vec<Constraint> {
        constraints
            .iter()
            .filter(|c| passes_dictionary(c))
            .filter_map(|c| self.lower_constraint(c))
            .collect()
    }

    fn lower_constraint(&mut self, constraint: &Type) -> Option<Constraint> {
        if let Type::Forall {
            vars,
            constraints,
            body,
        } = constraint
        {
            let premises = self.lower_constraints(constraints);
            let mut head = self.lower_constraint(body)?;
            head.quantified = Some(Box::new(Quantified {
                vars: vars.iter().map(|v| v.name.clone()).collect(),
                premises,
            }));
            return Some(head);
        }
        let (head, args) = constraint.spine();
        let Type::Con { module, name } = head else {
            return None;
        };
        let ir_args = self.filter_con_args(module, name, &args, 0)?;
        Some(Constraint {
            module: module.to_string(),
            class: name.to_string(),
            args: ir_args,
            quantified: None,
        })
    }

    fn filter_con_args(
        &mut self,
        module: &str,
        name: &str,
        args: &[&Type],
        depth: u8,
    ) -> Option<Vec<TypeRef>> {
        let kinds = self
            .checker
            .env
            .type_def(module, name)
            .map(|d| kind_params(&d.kind));
        let mut out = Vec::with_capacity(args.len());
        for (i, arg) in args.iter().enumerate() {
            match kinds.as_ref().and_then(|ks| ks.get(i)) {
                Some(kind) if is_layout_kind(kind) => {
                    out.push(self.convert_layout_arg(kind, arg, depth + 1)?);
                }
                Some(_) => {}
                None => out.push(self.convert(arg, depth + 1)?),
            }
        }
        Some(out)
    }

    pub(super) fn convert(&mut self, ty: &Type, depth: u8) -> Option<TypeRef> {
        if depth > 64 {
            return None;
        }
        match ty {
            Type::Captured { ty, .. } | Type::Bounded { ty, .. } => self.convert(ty, depth),
            Type::Index(_) => self.convert_call(ty, depth),
            Type::Error
            | Type::Meta(_)
            | Type::Symbol(_)
            | Type::Erased(_)
            | Type::Union(..)
            | Type::Without { .. } => None,
            Type::Var(name) => Some(self.interner.var(name)),
            Type::Skolem(id) => {
                if let Some(refined) = self.erased_skolems.get(id).cloned() {
                    return self.convert(&refined, depth + 1);
                }
                let name = self.checker.store.skolem_name(*id).to_owned();
                Some(self.interner.var(name))
            }
            Type::Con { module, name } => self.convert_named(ty, module, name, &[], depth),
            Type::App { .. } => {
                let (head, args) = ty.spine();
                match head {
                    Type::Con { module, name } => {
                        self.convert_named(ty, module, name, &args, depth)
                    }
                    other => {
                        let ir_head = self.convert(other, depth + 1)?;
                        let mut ir_args = Vec::with_capacity(args.len());
                        for a in args {
                            if is_non_layout_type(a) {
                                continue;
                            }
                            ir_args.push(self.convert(a, depth + 1)?);
                        }
                        if ir_args.is_empty() {
                            Some(ir_head)
                        } else {
                            Some(self.interner.intern(IrType::App {
                                head: ir_head,
                                args: ir_args,
                            }))
                        }
                    }
                }
            }
            Type::Fun {
                param,
                effects,
                stage,
                result,
                ..
            } => self.convert_fun(param, effects.as_deref(), *stage, result, depth),
            Type::Tuple(items) => {
                let ir_items: Option<Vec<TypeRef>> =
                    items.iter().map(|t| self.convert(t, depth + 1)).collect();
                Some(self.interner.tuple(ir_items?))
            }
            Type::Record(row) => self.convert_value_record(ty, row, depth),
            Type::Row(row) => self.convert_record(row, depth),
            Type::Forall {
                vars,
                constraints,
                body,
            } => {
                let ir_constraints = self.lower_constraints(constraints);
                let ir_body = self.convert(body, depth + 1)?;
                let ir_vars = Self::ir_params(vars, body, Some(&ir_body));
                if ir_vars.is_empty() && ir_constraints.is_empty() {
                    Some(ir_body)
                } else {
                    Some(self.interner.intern(IrType::Forall {
                        vars: ir_vars,
                        constraints: ir_constraints,
                        body: ir_body,
                    }))
                }
            }
            Type::Exists {
                binder,
                contract,
                body,
                ..
            } => {
                let ir_contract = self.convert(contract, depth + 1)?;
                let ir_body = self.convert(body, depth + 1)?;
                Some(self.interner.intern(IrType::Exists {
                    binder: binder.clone(),
                    contract: ir_contract,
                    body: ir_body,
                }))
            }
        }
    }

    fn convert_fun(
        &mut self,
        param: &Type,
        effects: Option<&super::ty::Effects>,
        arrow_stage: super::ty::ArrowStage,
        result: &Type,
        depth: u8,
    ) -> Option<TypeRef> {
        if effects.is_none()
            && arrow_stage.is_pure()
            && let Type::Erased(inner) = param
        {
            let subst = self.checker.erased_var_subst(inner);
            return if subst.is_empty() {
                self.convert(result, depth + 1)
            } else {
                let refined = result.substitute(&subst);
                self.convert(&refined, depth + 1)
            };
        }
        let ir_param = self.convert(param, depth + 1)?;
        let ir_result = self.convert(result, depth + 1)?;
        let stage = self.checker.resolved_fun_stage(effects, arrow_stage);
        Some(self.interner.fun(ir_param, stage, ir_result))
    }

    fn convert_named(
        &mut self,
        ty: &Type,
        module: &str,
        name: &str,
        args: &[&Type],
        depth: u8,
    ) -> Option<TypeRef> {
        if let storage::StorageNamed::Converted(converted) =
            self.convert_storage_named(ty, module, name, args, depth)
        {
            return converted;
        }
        if lang::is(Lang::ServiceImplIn, module, name) {
            let si = lang::item(Lang::ServiceImpl);
            return Some(self.interner.named(&si.module, &si.name, Vec::new()));
        }
        if lang::is(Lang::Once, module, name)
            && let [inner] = args
        {
            return self.convert(inner, depth + 1);
        }
        if lang::is(Lang::Errors, module, name)
            && let [row] = args
        {
            let norm = self.checker.store.normalize(row);
            if norm.tails.is_empty() {
                if norm.entries.is_empty() {
                    let never = lang::item(Lang::Never);
                    return Some(self.interner.named(&never.module, &never.name, Vec::new()));
                }
                if norm.entries.len() == 1 {
                    return self.convert(&norm.entries[0].1, depth + 1);
                }
            }
        }
        let definition = self.checker.env.type_def(module, name);
        // a type-level function by its name has no layout; its calls are
        // `Type::Index`
        if lang::table().row_operation(module, name).is_some()
            || definition.is_some_and(|d| matches!(d.form, Form::TypeLet { .. }))
        {
            return None;
        }
        if definition
            .is_some_and(|d| matches!(d.form, Form::KindMember) && !is_layout_kind(&d.kind))
        {
            return None;
        }
        let alias = definition
            .and_then(|def| match &def.form {
                Form::Alias {
                    params,
                    body,
                    opaque: false,
                } if args.len() >= params.len() => Some((params.clone(), body.clone())),
                _ => None,
            })
            .or_else(|| self.unsealed_transparent_alias(module, name, args.len()));
        if let Some((params, body)) = alias {
            let subst: Vec<(String, Type)> = params
                .iter()
                .cloned()
                .zip(args.iter().map(|a| (*a).clone()))
                .collect();
            let expanded = body.substitute(&subst);
            let expanded = Type::apps(expanded, args[params.len()..].iter().map(|a| (*a).clone()));
            return self.convert(&expanded, depth + 1);
        }
        let mut ir_args = self.filter_con_args(module, name, args, depth)?;
        // the answers of the calls its fields wait on: its hidden parameters
        match self.checker.waits_of(ty) {
            Some(calls) => {
                for call in calls {
                    ir_args.push(self.convert(&call, depth + 1)?);
                }
            }
            None => self.unanswered = true,
        }
        Some(self.interner.named(module, name, ir_args))
    }

    fn unsealed_transparent_alias(
        &mut self,
        module: &str,
        name: &str,
        arity: usize,
    ) -> Option<(Vec<String>, Type)> {
        let lookup = self.ir_lookup?;
        let iface = self
            .unsealed_cache
            .entry(module.to_owned())
            .or_insert_with(|| lookup(module))
            .as_ref()?;
        let def = iface
            .exports
            .iter()
            .find(|e| {
                e.entity.namespace == Namespace::Type
                    && e.entity.module == module
                    && e.entity.name == name
            })
            .and_then(|e| e.definition.as_deref())
            .or_else(|| {
                iface
                    .support_types
                    .iter()
                    .find(|s| {
                        s.entity.namespace == Namespace::Type
                            && s.entity.module == module
                            && s.entity.name == name
                    })
                    .map(|s| &s.definition)
            })?;
        match &def.form {
            Form::Alias {
                params,
                body,
                opaque: false,
            } if arity >= params.len() => Some((params.clone(), body.clone())),
            _ => None,
        }
    }
}

#[cfg(test)]
mod erasure_tests;

#[cfg(test)]
mod tests {
    use flick_ir::IrType;

    use super::{IrTypeLower, Type};
    use crate::resolve::{self, Module};
    use crate::source::SourceMap;
    use crate::syntax;
    use crate::types::{
        ForeignBackendSpec, Limits, Options, StaticContext, Thresholds, Watched, builtin_env,
        checker_in,
    };

    #[test]
    fn higher_kinded_app_erases_unresolved_meta_and_error_but_omits_non_layout_args() {
        let text = "module Test exposing (..)\n";
        let mut sources = SourceMap::default();
        let file = sources.add("Test.fl", text);
        let parse = syntax::parse(text, file);
        let syntax = resolve::module_syntax(&parse.tree, text, file);
        let module = Module {
            name: "Test",
            file,
            text,
            tree: &parse.tree,
            syntax: &syntax,
            generated: resolve::NO_GENERATED,
        };
        let local = |n: &str| n == "Test";
        let options = Options {
            local: &local,
            limits: Limits::default(),
            no_let_assert: false,
            thresholds: Thresholds::default(),
            watched: Watched::none(),
            stages_by_class: false,
            foreign_backend: ForeignBackendSpec::default_js(),
            validate_foreign_metadata: true,
            native_overrides: None,
            plugin_attributes: &[],
        };
        let mut checker = checker_in(
            &module,
            &|_| None,
            builtin_env(false),
            options,
            StaticContext::default(),
        );
        let meta = checker.store.fresh();
        let int_ty = Type::Con {
            module: "Prelude".into(),
            name: "Int".into(),
        };
        let f_var = Type::Var("f".into());

        let mut lower = IrTypeLower::new(&checker);
        // Unresolved meta or error argument must erase the entire application (`None`).
        assert_eq!(lower.lower(&Type::app(f_var.clone(), meta.clone())), None);
        assert_eq!(
            lower.lower(&Type::apps(f_var.clone(), [meta, int_ty.clone()])),
            None
        );
        assert_eq!(lower.lower(&Type::app(f_var.clone(), Type::Error)), None);

        // Non-layout arguments (e.g. `Symbol`) are omitted without erasing the head.
        let sym = Type::Symbol("lbl".into());
        assert_eq!(
            lower
                .lower(&Type::app(f_var.clone(), sym.clone()))
                .as_deref(),
            Some(&IrType::Var("f".into()))
        );
        assert_eq!(
            lower
                .lower(&Type::apps(f_var, [sym, int_ty]))
                .map(|t| t.to_string())
                .as_deref(),
            Some("f Prelude.Int")
        );
    }
}
