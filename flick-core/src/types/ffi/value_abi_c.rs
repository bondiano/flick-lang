//! C-ABI-specific foreign declaration checks (`@c "struct"`, `@c "pointer"`,
//! `FuncRef`, nullable pointers/handles) and `Checker` entry points for value-ABI
//! checking.

use std::collections::{BTreeSet, HashSet};

use flick_ir::ForeignMode;

use super::Checker;
use super::spec::ForeignBackendSpec;
use super::value_abi::{
    AbiCheck, is_go_value_escape_hatch, is_runtime_internal_foreign, lang_of_con,
};
use super::value_abi_spec::AbiDirection;
use crate::diagnostics::codes;
use crate::iface::C_FORM;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::literal;
use crate::types::c_forms::{c_forms_in, layout_param_count};
use crate::types::env::{Abi, Form};
use crate::types::lang::Lang;
use crate::types::ty::{Stage, Type};
use crate::types::typing::{ForeignInfo, Range};

/// Returns true for non-C VM foreign bindings (`from "plugin:..." "..."`
/// validated against `flick.vm-plugin`, `from "wit:..." "..."` Wasm
/// Component Model WIT imports, and `from "host"` / `from "host:..."`
/// embedder host callbacks).
fn is_non_c_vm_foreign(decl: &Node, text: &str) -> bool {
    let Some(source) = decl.nodes().find(|n| n.kind == K::ForeignSource) else {
        return false;
    };
    if source.child_tokens().any(|t| t.kind == K::Ident) {
        return false;
    }
    let mut strings = source.child_tokens().filter(|t| t.kind == K::String);
    let Some(first) = strings.next() else {
        return false;
    };
    if decl.kind != K::ForeignGroup && strings.next().is_none() {
        return false;
    }
    let module = literal::string_value(first.text(text));
    module == "host"
        || module.starts_with("host:")
        || module.starts_with("plugin:")
        || module.starts_with("wit:")
}

/// Returns true when `owner` declares a two-string `from "<library>" "<symbol>"`
/// (or `@native "<library>" "<symbol>"`) binding with non-empty strings.
fn is_two_string_module_foreign(owner: &Node, text: &str) -> bool {
    let Some(source) = owner.nodes().find(|n| n.kind == K::ForeignSource) else {
        return false;
    };
    if source.child_tokens().any(|t| t.kind == K::Ident) {
        return false;
    }
    let mut strings = source.child_tokens().filter(|t| t.kind == K::String);
    if owner.kind == K::ForeignGroup {
        return strings
            .next()
            .is_some_and(|lib| !literal::string_value(lib.text(text)).is_empty())
            && strings.next().is_none();
    }
    let (Some(lib), Some(sym)) = (strings.next(), strings.next()) else {
        return false;
    };
    strings.next().is_none()
        && !literal::string_value(lib.text(text)).is_empty()
        && !literal::string_value(sym.text(text)).is_empty()
}

impl AbiCheck<'_, '_> {
    pub(super) fn c_form_of(&self, module: &str, name: &str) -> Option<&[String]> {
        if module == self.checker.env.module {
            return self
                .local_c_forms
                .iter()
                .find(|(n, _)| n == name)
                .map(|(_, f)| f.as_slice());
        }
        self.checker
            .env
            .interface(module)
            .and_then(|iface| iface.tagged(C_FORM, name))
    }

    pub(super) fn check_func_ref_inner(
        &mut self,
        outer_ty: &Type,
        fn_ty: &Type,
        direction: AbiDirection,
        depth: usize,
    ) {
        let stages = self.checker.arrow_stages(fn_ty);
        let arity = stages
            .iter()
            .position(|stage| *stage != Stage::Pure)
            .map_or(stages.len(), |i| i + 1);
        let params = self.checker.params_of(fn_ty);
        if self.table.abi.name == "flick.c-ffi" {
            if params.len() > arity {
                self.refuse(
                    outer_ty,
                    direction,
                    "C `FuncRef` callbacks cannot return a curried closure; flatten all parameters before the runtime arrow",
                );
                return;
            }
            if arity > 1
                && params
                    .iter()
                    .take(arity)
                    .any(|p| self.checker.whnf_captured(p).0.is_lang(Lang::Unit))
            {
                self.refuse(
                    outer_ty,
                    direction,
                    "C `FuncRef` callbacks cannot mix `Unit` (`void`) with other parameters",
                );
                return;
            }
        }
        let flipped = direction.flip();
        for param in params.iter().take(arity) {
            self.check(param, flipped, depth + 1);
        }
        if let Some(result) = self.checker.call_result(fn_ty, arity) {
            self.check(&result, direction, depth + 1);
        }
    }

    pub(super) fn check_c_nullable_inner(
        &mut self,
        outer_ty: &Type,
        inner: &Type,
        direction: AbiDirection,
    ) -> bool {
        let reduced = self.checker.whnf_captured(inner).0;
        let (head, _) = reduced.spine();
        if let Type::Con { module, name } = head {
            if let Some(lang) = lang_of_con(module, name) {
                if matches!(lang, Lang::String | Lang::Bytes) {
                    return true;
                }
            } else if let Some(def) = self.checker.env.type_def(module, name) {
                let layout_arity = layout_param_count(&def.kind);
                let c_form = self.c_form_of(module, name);
                let is_ptr_or_handle = layout_arity == 0
                    && match &def.form {
                        Form::Nominal { literals, .. } => {
                            literals.is_empty()
                                && c_form
                                    .is_none_or(|f| f.first().map(String::as_str) != Some("none"))
                        }
                        Form::Adt {
                            abi: Abi::Unboxed, ..
                        } => {
                            c_form.is_some_and(|f| f.first().map(String::as_str) == Some("pointer"))
                        }
                        _ => false,
                    };
                if is_ptr_or_handle {
                    return true;
                }
            }
        }
        self.refuse(
            outer_ty,
            direction,
            "`optional` and `nullable` on `flick/vm` require a pointer-backed C type (`String`, `Bytes`, `@c \"pointer\"`, or an opaque handle)",
        );
        false
    }

    pub(super) fn check_c_struct_fields(
        &mut self,
        outer_ty: &Type,
        module: &str,
        ctor: &str,
        args: &[&Type],
        direction: AbiDirection,
        depth: usize,
    ) {
        let fields = self.instantiated_fields(module, ctor, args);
        if fields.is_empty() {
            self.refuse(
                outer_ty,
                direction,
                "`@c \"struct\"` requires at least one non-void field",
            );
            return;
        }
        if let [only] = fields.as_slice()
            && let Type::Record(row) = self.checker.whnf_captured(only).0
            && row.tail.is_none()
        {
            if row.entries.is_empty() {
                self.refuse(
                    outer_ty,
                    direction,
                    "`@c \"struct\"` record variant must declare at least one field",
                );
                return;
            }
            for (_, field_ty) in &row.entries {
                if self.checker.whnf_captured(field_ty).0.is_lang(Lang::Unit) {
                    self.refuse(
                        field_ty,
                        direction,
                        "C `struct` fields cannot have type `Unit` (`void`)",
                    );
                } else {
                    self.check(field_ty, direction, depth + 1);
                }
            }
            return;
        }
        for field in &fields {
            if self.checker.whnf_captured(field).0.is_lang(Lang::Unit) {
                self.refuse(
                    field,
                    direction,
                    "C `struct` fields cannot have type `Unit` (`void`)",
                );
            } else {
                self.check(field, direction, depth + 1);
            }
        }
    }
}

impl Checker<'_> {
    /// Resolves the active backend spec and source owner (`ForeignDecl` or
    /// selected `NativeOverride`) and runs [`Self::check_foreign_value_abi`].
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_pending_foreign_value_abi(
        &mut self,
        decl: &Node,
        group: Option<&Node>,
        override_range: Option<Range>,
        info: &ForeignInfo,
        params: &[Type],
        body: &Type,
        span: Span,
    ) {
        let (spec, source_owner) = if let Some(ov_range) = override_range {
            let ov = decl
                .nodes()
                .find(|n| n.kind == K::NativeOverride && n.range() == ov_range);
            (
                self.options
                    .native_env()
                    .active_backend_spec(self.options.foreign_backend)
                    .clone(),
                ov,
            )
        } else {
            (
                self.options.foreign_backend.clone(),
                Some(group.unwrap_or(decl)),
            )
        };
        self.check_foreign_value_abi(source_owner, info, params, body, &spec, span);
    }

    /// Checks every parameter and result of a direct foreign binding (or
    /// selected `@native` override) against `spec.value_abi`, emitting
    /// `FLICK-F013` with the backend's refusal reason at `span`.
    #[expect(
        clippy::too_many_lines,
        reason = "validates backend mode/catch rules, optional/nullable adapters, parameters, and return type"
    )]
    pub(super) fn check_foreign_value_abi(
        &mut self,
        foreign_decl: Option<&Node>,
        info: &ForeignInfo,
        params: &[Type],
        body: &Type,
        spec: &ForeignBackendSpec,
        span: Span,
    ) {
        if !self.options.validate_foreign_metadata {
            return;
        }
        if foreign_decl.is_some_and(|decl| is_runtime_internal_foreign(decl, self.text)) {
            return;
        }
        if spec.backend_id == "flick/vm" {
            if foreign_decl.is_some_and(|decl| is_non_c_vm_foreign(decl, self.text)) {
                return;
            }
            if foreign_decl.is_some_and(|decl| !is_two_string_module_foreign(decl, self.text)) {
                self.error(
                    codes::F001,
                    span,
                    "native C bindings on `flick/vm` require `from \"<library>\" \"<symbol>\"`"
                        .to_owned(),
                );
            }
            if info.mode == ForeignMode::Effect {
                self.error(
                    codes::F001,
                    span,
                    "native C bindings on `flick/vm` cannot use `foreign effect`; write `foreign` or `foreign pure`"
                        .to_owned(),
                );
            }
            if info.catch.is_some() {
                self.error(
                    codes::F001,
                    span,
                    "C functions do not throw host exceptions; remove `catch` on `flick/vm` native C bindings"
                        .to_owned(),
                );
            }
        }
        if spec.backend_id == "flick/go"
            && foreign_decl.is_some_and(|decl| is_go_value_escape_hatch(decl, self.text))
        {
            return;
        }
        let Some(table) = spec.value_abi.as_ref() else {
            return;
        };
        let local_c_forms = if table.abi.name == "flick.c-ffi" {
            let decls: Vec<&Node> = self.root.into_iter().flat_map(Node::nodes).collect();
            c_forms_in(&decls, self.text)
        } else {
            Vec::new()
        };
        let arity = info.js_arity();
        let mut check = AbiCheck {
            checker: self,
            table,
            backend_id: &spec.backend_id,
            local_c_forms,
            reported: BTreeSet::new(),
            errors: Vec::new(),
            visited_types: HashSet::new(),
        };
        for (i, param) in params.iter().take(arity).enumerate() {
            if info.adapter.optional.contains(&i) {
                let unwrapped = self.whnf_captured(param).0;
                let (head, args) = unwrapped.spine();
                if head.is_lang(Lang::Option)
                    && let [inner] = args.as_slice()
                {
                    if table.abi.name != "flick.c-ffi"
                        || check.check_c_nullable_inner(param, inner, AbiDirection::In)
                    {
                        check.check(inner, AbiDirection::In, 0);
                    }
                    continue;
                }
            }
            check.check(param, AbiDirection::In, 0);
        }
        let result = self.call_result(body, arity).or_else(|| {
            (arity == 0 && info.mode == ForeignMode::Pure && params.is_empty())
                .then(|| self.whnf_captured(body).0)
        });
        if let Some(result) = result {
            if info.adapter.result.nullable {
                let unwrapped = self.whnf_captured(&result).0;
                let (head, args) = unwrapped.spine();
                if head.is_lang(Lang::Option)
                    && let [inner] = args.as_slice()
                {
                    if table.abi.name != "flick.c-ffi"
                        || check.check_c_nullable_inner(&result, inner, AbiDirection::Out)
                    {
                        check.check(inner, AbiDirection::Out, 0);
                    }
                } else {
                    check.check(&result, AbiDirection::Out, 0);
                }
            } else {
                check.check(&result, AbiDirection::Out, 0);
            }
        }
        let errors = check.errors;
        for message in errors {
            self.error(codes::F013, span, message);
        }
    }

    /// Validates that every field of a `@c "struct"` declaration belongs to
    /// `flick.c-ffi` (`Both` direction), even before or without a `foreign`
    /// call in the declaring module (e.g. when exported opaque).
    pub(in crate::types) fn check_c_struct_decl_abi(
        &mut self,
        type_name: &str,
        ctor: &str,
        span: Span,
    ) {
        if !self.options.validate_foreign_metadata {
            return;
        }
        let Some(table) = self.options.foreign_backend.value_abi.as_ref() else {
            return;
        };
        if table.abi.name != "flick.c-ffi" {
            return;
        }
        let decls: Vec<&Node> = self.root.into_iter().flat_map(Node::nodes).collect();
        let local_c_forms = c_forms_in(&decls, self.text);
        let module = self.env.module.clone();
        let outer_ty = Type::con(&module, type_name);
        let backend_id = self.options.foreign_backend.backend_id.clone();
        let mut check = AbiCheck {
            checker: self,
            table,
            backend_id: &backend_id,
            local_c_forms,
            reported: BTreeSet::new(),
            errors: Vec::new(),
            visited_types: HashSet::from([(module.clone(), type_name.to_owned())]),
        };
        check.check_c_struct_fields(&outer_ty, &module, ctor, &[], AbiDirection::Both, 0);
        let errors = check.errors;
        for message in errors {
            self.error(codes::F013, span, message);
        }
    }
}
