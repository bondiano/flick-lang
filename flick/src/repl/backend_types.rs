//! Type-shape projection, `:handle`/`:provide` labels, and response mapping
//! helpers for [`super::backend_engine`].

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process;
use std::sync::atomic::{AtomicU64, Ordering};

use flick_backend::session::protocol::{TypeDescriptor, ValueShape};
use flick_backend::session::{PhraseKind, SessionCapability};
use flick_backend::{Artifact, OptionValue};
use flick_core::iface::Namespace;
use flick_core::project::Compilation;
use flick_core::repl::{Accepted, AcceptedHandle, AcceptedProvide, HandlerStyle, TypePrintContext};
use flick_core::types::{Elem, Row, Type, show_type};

use super::compare::history::{LetBangBinder, let_bang_binders_from_accepted};
use super::engine::EngineResponse;

/// Temporary working directory that owns materialized session chunks and bootstrap files.
pub struct TempSessionDir {
    path: PathBuf,
}

impl TempSessionDir {
    pub fn create(label: &str) -> Result<Self, String> {
        static NEXT_ID: AtomicU64 = AtomicU64::new(1);
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let safe_label: String = label
            .chars()
            .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
            .collect();
        let path = env::temp_dir().join(format!("flick-repl-{safe_label}-{}-{id}", process::id()));
        fs::create_dir_all(&path)
            .map_err(|e| format!("cannot create session directory `{}`: {e}", path.display()))?;
        Ok(Self { path })
    }

    pub fn path(&self) -> &Path {
        &self.path
    }

    /// Materializes `artifacts` under the session directory using relative paths.
    pub fn write_artifacts(&self, artifacts: &[Artifact]) -> Result<(), String> {
        for artifact in artifacts {
            let target = self.path.join(&artifact.path);
            if let Some(parent) = target.parent() {
                fs::create_dir_all(parent).map_err(|e| {
                    format!(
                        "cannot create directory `{}` for session artifact: {e}",
                        parent.display()
                    )
                })?;
            }
            if fs::read(&target).ok().as_deref() == Some(artifact.bytes.as_slice()) {
                continue;
            }
            fs::write(&target, &artifact.bytes).map_err(|e| {
                format!("cannot write session artifact `{}`: {e}", target.display())
            })?;
        }
        Ok(())
    }
}

impl Drop for TempSessionDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

/// Execution parameters extracted from a checked REPL phrase (`eval`, `:handle`, or `:provide`).
pub(super) struct PhraseExec<'a> {
    pub compilation: Compilation,
    pub module: String,
    pub exports: Vec<String>,
    pub user_input: &'a str,
    pub kind: PhraseKind,
    pub entry: Option<String>,
    pub is_task: bool,
    pub show_entry: Option<String>,
    pub display_ty: Option<Type>,
    pub err_type: Option<Type>,
    pub expected_type: Option<TypeDescriptor>,
    pub action: Option<String>,
    pub extra_options: Vec<OptionValue>,
    pub declaration_label: Option<String>,
    pub all_effects: Vec<String>,
    pub let_bang_binders: Vec<LetBangBinder>,
    pub type_ctx: TypePrintContext,
}

pub(super) fn exec_for_eval<'a>(accepted: Accepted<'_>, user_input: &'a str) -> PhraseExec<'a> {
    let module = accepted.phrase.module.clone();
    let exports: Vec<String> = accepted
        .phrase
        .names
        .iter()
        .filter(|e| e.entity.module == module && e.entity.namespace == Namespace::Value)
        .map(|e| e.entity.name.clone())
        .collect();
    let mut extra_options = Vec::new();
    let let_bang_binders = accepted.let_bang.as_ref().map_or_else(Vec::new, |plan| {
        let_bang_binders_from_accepted(&accepted, &plan.binders)
    });
    let (kind, entry, action) = if let Some(plan) = &accepted.let_bang {
        extra_options.push(OptionValue {
            key: "session.let_bang_binders".to_owned(),
            value: plan.binders.join(","),
        });
        (
            PhraseKind::LetBang,
            Some(plan.rhs_binding.clone()),
            Some("let_bang".to_owned()),
        )
    } else if accepted.expression {
        (PhraseKind::Expression, Some("it".to_owned()), None)
    } else {
        (PhraseKind::Declaration, None, None)
    };
    let is_task = accepted.is_task;
    let show_entry = accepted.show_fn.clone();
    let display_ty = if is_task {
        accepted
            .ok_type
            .clone()
            .or_else(|| accepted.value_type.clone())
    } else {
        accepted.value_type.clone()
    };
    let err_type = accepted.err_type.clone();
    let type_ctx = accepted.type_print_context();
    let expected_type = display_ty
        .as_ref()
        .map(|ty| build_type_descriptor(ty, err_type.as_ref(), &type_ctx));
    PhraseExec {
        compilation: accepted.compilation,
        module,
        exports,
        user_input,
        kind,
        entry,
        is_task,
        show_entry,
        display_ty,
        err_type,
        expected_type,
        action,
        extra_options,
        declaration_label: None,
        all_effects: accepted.all_effects,
        let_bang_binders,
        type_ctx,
    }
}

pub(super) fn exec_for_handle<'a>(
    accepted: AcceptedHandle<'_>,
    user_input: &'a str,
) -> PhraseExec<'a> {
    let module = accepted.phrase.module.clone();
    let entry = accepted.global_name.clone();
    let (action, label) = handler_action_and_label(accepted.style, &accepted.handled_effects);
    PhraseExec {
        compilation: accepted.compilation,
        module,
        exports: vec![entry.clone()],
        user_input,
        kind: PhraseKind::Declaration,
        entry: Some(entry),
        is_task: false,
        show_entry: None,
        display_ty: None,
        err_type: None,
        expected_type: None,
        action: Some(action.to_owned()),
        extra_options: Vec::new(),
        declaration_label: Some(label),
        all_effects: Vec::new(),
        let_bang_binders: Vec::new(),
        type_ctx: TypePrintContext::default(),
    }
}

pub(super) fn exec_for_provide<'a>(
    accepted: AcceptedProvide<'_>,
    user_input: &'a str,
) -> PhraseExec<'a> {
    let module = accepted.phrase.module.clone();
    let entry = accepted.global_name.clone();
    let label = provide_label(&accepted.provided_services);
    PhraseExec {
        compilation: accepted.compilation,
        module,
        exports: vec![entry.clone()],
        user_input,
        kind: PhraseKind::Declaration,
        entry: Some(entry),
        is_task: false,
        show_entry: None,
        display_ty: None,
        err_type: None,
        expected_type: None,
        action: Some("install_layer".to_owned()),
        extra_options: Vec::new(),
        declaration_label: Some(label),
        all_effects: Vec::new(),
        let_bang_binders: Vec::new(),
        type_ctx: TypePrintContext::default(),
    }
}

/// Builds a [`TypeDescriptor`] including recursive [`ValueShape`] metadata for
/// faithful runtime value encoding (numeric policy, tuples vs lists, opaques).
pub(super) fn build_type_descriptor(
    ty: &Type,
    err_type: Option<&Type>,
    ctx: &TypePrintContext,
) -> TypeDescriptor {
    TypeDescriptor {
        display: show_type(ty),
        opaque_name: ctx.opaque_type_name(ty),
        is_function: matches!(ctx.normalize(ty), Type::Fun { .. }),
        error_display: err_type.map(show_type),
        shape: Some(type_to_shape(ty, ctx, 0)),
    }
}

fn type_to_shape(ty: &Type, ctx: &TypePrintContext, depth: usize) -> ValueShape {
    if depth >= 16 {
        return ValueShape::Dynamic;
    }
    if let Some(opaque) = ctx.opaque_type_name(ty) {
        return ValueShape::Opaque { name: opaque };
    }
    let norm = ctx.normalize(ty);
    if matches!(norm, Type::Fun { .. }) {
        return ValueShape::Function;
    }
    if let Some(elem) = ctx.list_elem_type(&norm) {
        return ValueShape::List {
            elem: Box::new(type_to_shape(&elem, ctx, depth + 1)),
        };
    }
    if let Some(inner) = ctx.ref_inner_type(&norm) {
        return ValueShape::Ref {
            inner: Box::new(type_to_shape(&inner, ctx, depth + 1)),
        };
    }
    if let Some(items) = ctx.tuple_elem_types(&norm) {
        return ValueShape::Tuple {
            items: items
                .iter()
                .map(|t| type_to_shape(t, ctx, depth + 1))
                .collect(),
        };
    }
    if let Type::Record(row) = &norm {
        let mut fields = Vec::new();
        collect_row_fields(row, ctx, depth + 1, &mut fields);
        return ValueShape::Record { fields };
    }
    let (head, args) = norm.spine();
    if let Type::Con { name, .. } = head {
        if args.len() == 3 && (name == "Eff" || name == "Task") {
            return ValueShape::Task;
        }
        match name.as_str() {
            "Unit" => return ValueShape::Unit,
            "Int64" => return ValueShape::Int64,
            "UInt64" => return ValueShape::UInt64,
            "BigInt" => return ValueShape::BigInt,
            "Float" | "Float32" => return ValueShape::Float,
            _ => {}
        }
    }
    ValueShape::Dynamic
}

fn collect_row_fields(
    row: &Row,
    ctx: &TypePrintContext,
    depth: usize,
    out: &mut Vec<(String, ValueShape)>,
) {
    for (elem, ty) in &row.entries {
        if let Elem::Named(name) = elem {
            out.push((name.clone(), type_to_shape(ty, ctx, depth)));
        }
    }
    if let Some(tail) = &row.tail
        && let Type::Row(inner) = ctx.normalize(tail)
    {
        collect_row_fields(&inner, ctx, depth, out);
    }
}

pub(super) fn encode_interface_summary(module: &str, exports: &[String]) -> Vec<u8> {
    let mut out = Vec::new();
    let _ = ciborium::into_writer(&(module, exports), &mut out);
    out
}

pub(super) fn handler_action_and_label(
    style: HandlerStyle,
    handled_effects: &[String],
) -> (&'static str, String) {
    let action = match style {
        HandlerStyle::Thunk {
            returns_task: false,
        } => "install_handler_thunk",
        HandlerStyle::Thunk { returns_task: true } => "install_handler_thunk_task",
        HandlerStyle::Task {
            returns_task: false,
        } => "install_handler_task",
        HandlerStyle::Task { returns_task: true } => "install_handler_task_task",
    };
    let names: Vec<&str> = handled_effects
        .iter()
        .map(|e| e.rsplit('.').next().unwrap_or(e.as_str()))
        .collect();
    let label = if names.is_empty() {
        "installed handler".to_owned()
    } else {
        format!("handling {}", names.join(", "))
    };
    (action, label)
}

pub(super) fn provide_label(provided_services: &[String]) -> String {
    let names: Vec<&str> = provided_services
        .iter()
        .map(|s| s.rsplit('.').next().unwrap_or(s.as_str()))
        .collect();
    if names.is_empty() {
        "provided layer".to_owned()
    } else {
        format!("provided {}", names.join(", "))
    }
}

pub(super) fn typed_error_response(
    stdout: String,
    rendered: String,
    error_type: Option<String>,
    err_type: Option<&Type>,
) -> EngineResponse {
    let message = match err_type {
        Some(ty) => format!("{rendered} : {}", show_type(ty)),
        None => match error_type {
            Some(ty_text) => format!("{rendered} : {ty_text}"),
            None => rendered,
        },
    };
    EngineResponse::TypedError { stdout, message }
}

pub(super) fn unhandled_effect_response(stdout: String, effect: &str, op: &str) -> EngineResponse {
    let short = effect.rsplit('.').next().unwrap_or(effect).to_owned();
    let hint = format!(
        "unhandled effect `{short}` (operation `{op}`); install a handler with `:handle <expr>`"
    );
    EngineResponse::UnhandledEffect {
        stdout,
        effect: short,
        hint,
    }
}

pub fn capability_label(cap: SessionCapability) -> &'static str {
    match cap {
        SessionCapability::Live => "live",
        SessionCapability::Replay => "replay",
        SessionCapability::None => "none",
    }
}
