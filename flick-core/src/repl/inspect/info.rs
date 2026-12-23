use std::collections::HashSet;
use std::fmt::Write as _;

use super::doc_and_format::{
    format_constraints, format_instance_head, format_params, phrase_number_of,
};
use super::{ExportMatch, Session};
use crate::iface::{Decl, Export, Interface, Namespace};
use crate::repl::let_bang::is_internal_binding;
use crate::repl::render::Space;
use crate::types::{
    Form, Instance, OpClass, Operation, Type, TypeDef, builtins, format_kind_scheme, show_signature,
};

impl Session {
    pub(super) fn format_operation_info(
        &self,
        display_name: &str,
        service: &ExportMatch,
        op: &Operation,
        effect: bool,
    ) -> String {
        let kind_word = if effect { "effect" } else { "service" };
        let class_note = match op.class {
            OpClass::Tail => "",
            OpClass::Abort => " [abort]",
            OpClass::Control => " [control]",
        };
        let mut out = format!(
            "{display_name} : {}{class_note}  -- operation of {kind_word} `{}`",
            show_signature(&op.ty),
            service.export.entity.name
        );
        let loc = self.format_location(service);
        let _ = write!(out, "\n  -- defined at {loc}");
        out
    }

    #[allow(clippy::too_many_lines)]
    pub(super) fn format_export_info(&self, display_name: &str, matched: &ExportMatch) -> String {
        let export = &matched.export;
        let mut out = self.format_export_header(display_name, export);

        // Class methods, service operations, or ADT constructors.
        if let Some(def) = &export.definition {
            match &def.form {
                Form::Class { methods, .. } => {
                    for method in methods {
                        if let Some(sig) = self.find_member_scheme(
                            &matched.defining_module,
                            Namespace::Value,
                            method,
                        ) {
                            let _ = write!(out, "\n  {method} : {}", show_signature(&sig));
                        } else {
                            let _ = write!(out, "\n  {method}");
                        }
                    }
                }
                Form::Service { operations, .. } => {
                    for op in operations {
                        let class_tag = match op.class {
                            OpClass::Tail => "",
                            OpClass::Abort => "abort ",
                            OpClass::Control => "control ",
                        };
                        let _ = write!(
                            out,
                            "\n  {class_tag}{} : {}",
                            op.name,
                            show_signature(&op.ty)
                        );
                    }
                }
                Form::Adt { constructors, .. } if export.decl != Decl::Opaque => {
                    let iface = self.find_module_interface(&matched.defining_module);
                    for ctor in constructors {
                        if let Some(ctor_exp) = iface.and_then(|i| {
                            i.exports.iter().find(|e| {
                                e.entity.namespace == Namespace::Constructor
                                    && e.entity.name == *ctor
                            })
                        }) {
                            if let Some(scheme) = &ctor_exp.scheme {
                                let _ = write!(out, "\n  | {ctor} : {}", show_signature(scheme));
                            } else {
                                let _ = write!(out, "\n  | {ctor}");
                            }
                        }
                    }
                }
                Form::Kind {
                    members, member, ..
                } => {
                    let iface = self.find_module_interface(&matched.defining_module);
                    for m_name in members {
                        let m_kind = if *m_name == export.entity.name {
                            member.as_ref()
                        } else {
                            iface
                                .and_then(|i| i.find(Namespace::Type, m_name))
                                .and_then(|e| e.definition.as_ref().map(|d| &d.kind))
                        };
                        match m_kind {
                            Some(k) => {
                                let _ = write!(out, "\n  | {m_name} : {}", format_kind_scheme(k));
                            }
                            None => {
                                let _ = write!(out, "\n  | {m_name}");
                            }
                        }
                    }
                }
                Form::TypeLet { body, .. } => {
                    if let Some([s, _]) = body.as_ref().and_then(|b| b.at)
                        && let Some(src) = self.module_source_text(&matched.defining_module)
                        && (s as usize) <= src.len()
                    {
                        let decl_start = src[..s as usize].rfind('\n').map_or(0, |i| i + 1);
                        let mut lines = src[decl_start..].lines();
                        if let Some(first) = lines.next() {
                            let _ = write!(out, "\n  {first}");
                            for cont in lines {
                                if cont.is_empty() || !cont.starts_with([' ', '\t']) {
                                    break;
                                }
                                let _ = write!(out, "\n  {cont}");
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        let loc = self.format_location(matched);
        let _ = write!(out, "\n  -- defined at {loc}");
        if export.entity.namespace == Namespace::Value
            && let Some(lost) = self.lost_bindings.get(&export.entity.name)
        {
            let _ = write!(
                out,
                "\n  -- lost on restart/switch ({}); run `:rerun {}` to recreate",
                lost.reason, lost.phrase_id
            );
        }
        if !matched.shadowed_phrases.is_empty() {
            let refs: Vec<String> = matched
                .shadowed_phrases
                .iter()
                .map(|n| format!("<repl:{n}>"))
                .collect();
            let _ = write!(out, "\n  -- shadows earlier binding at {}", refs.join(", "));
        }

        // Instances in scope for classes and types.
        if export.entity.namespace == Namespace::Type {
            let instances = self.instances_for(export);
            for inst in instances {
                let loc = phrase_number_of(&inst.module)
                    .map_or_else(|| inst.module.clone(), |n| format!("<repl:{n}>"));
                let _ = write!(
                    out,
                    "\ninstance {}  -- defined in {loc}",
                    format_instance_head(&inst)
                );
            }
        }

        out
    }

    pub(super) fn format_export_header(&self, display_name: &str, export: &Export) -> String {
        match export.decl {
            Decl::Let | Decl::Foreign | Decl::Blocked | Decl::Method | Decl::Constructor => {
                let sig = export
                    .scheme
                    .as_ref()
                    .map_or_else(|| "_".to_owned(), show_signature);
                let note = match export.decl {
                    Decl::Foreign => "  -- foreign".to_owned(),
                    Decl::Blocked => "  -- blocked".to_owned(),
                    Decl::Method => export.parent.as_deref().map_or_else(
                        || "  -- class method".to_owned(),
                        |class| format!("  -- method of class `{class}`"),
                    ),
                    Decl::Constructor => export.parent.as_deref().map_or_else(
                        || "  -- constructor".to_owned(),
                        |ty| format!("  -- constructor of `{ty}`"),
                    ),
                    _ => String::new(),
                };
                format!("{display_name} : {sig}{note}")
            }
            _ => self.format_type_decl_header(display_name, export),
        }
    }

    fn format_type_decl_header(&self, display_name: &str, export: &Export) -> String {
        let kind_str = || {
            export
                .definition
                .as_ref()
                .map_or_else(|| "Type".to_owned(), |d| format_kind_scheme(&d.kind))
        };
        match export.decl {
            Decl::Class => match export.definition.as_deref() {
                Some(TypeDef {
                    kind,
                    form: Form::Class { params, supers, .. },
                    ..
                }) => format!(
                    "class {}{display_name}{} : {kind}",
                    format_constraints(supers),
                    format_params(params)
                ),
                _ => format!("class {display_name}"),
            },
            Decl::Service => match export.definition.as_deref() {
                Some(TypeDef {
                    kind,
                    form: Form::Service { params, effect, .. },
                    ..
                }) => {
                    let kw = if *effect { "effect" } else { "service" };
                    format!("{kw} {display_name}{} : {kind}", format_params(params))
                }
                _ => format!("service {display_name}"),
            },
            Decl::Alias => match export.definition.as_deref() {
                Some(TypeDef {
                    kind,
                    form: Form::Alias { params, body, .. },
                    ..
                }) => format!(
                    "type alias {display_name}{} = {}  -- kind: {kind}",
                    format_params(params),
                    show_signature(body)
                ),
                _ => format!("type alias {display_name}"),
            },
            Decl::Error => {
                let ctor = self
                    .find_member_scheme(
                        &export.entity.module,
                        Namespace::Constructor,
                        &export.entity.name,
                    )
                    .map_or_default(|s| format!("  -- constructor: {}", show_signature(&s)));
                format!("type error {display_name}{ctor}")
            }
            Decl::Opaque => format!("type {display_name} : {}  -- opaque", kind_str()),
            Decl::Abstract => format!("type {display_name} : {}  -- abstract", kind_str()),
            Decl::Adt => format!("type {display_name} : {}", kind_str()),
            Decl::Kind => match export.definition.as_deref() {
                Some(TypeDef {
                    form: Form::Kind { params, .. },
                    ..
                }) => {
                    let names: Vec<String> = params.iter().map(|(p, _)| p.clone()).collect();
                    format!("kind {display_name}{}", format_params(&names))
                }
                _ => format!("kind {display_name}"),
            },
            Decl::TypeLet => format!("type let {display_name} : {}", kind_str()),
            Decl::KindMember => {
                let k = export
                    .definition
                    .as_ref()
                    .map_or_else(|| "_".to_owned(), |d| format_kind_scheme(&d.kind));
                match &export.parent {
                    Some(parent) => format!("{display_name} : {k}  -- member of kind `{parent}`"),
                    None => format!("{display_name} : {k}"),
                }
            }
            Decl::ModuleType => format!("type module {display_name}"),
            Decl::Let | Decl::Foreign | Decl::Blocked | Decl::Method | Decl::Constructor => {
                unreachable!("handled by format_export_header")
            }
        }
    }

    fn find_member_scheme(&self, module: &str, ns: Namespace, name: &str) -> Option<Type> {
        let iface = self.find_module_interface(module)?;
        iface
            .exports
            .iter()
            .find(|e| e.entity.namespace == ns && e.entity.name == name)
            .and_then(|e| e.scheme.clone())
    }

    fn instances_for(&self, export: &Export) -> Vec<Instance> {
        let is_class = export.decl == Decl::Class;
        let target_mod = export.entity.module.as_str();
        let target_name = export.entity.name.as_str();

        let mut seen = HashSet::new();
        let mut out = Vec::new();
        let all_interfaces = builtins()
            .iter()
            .chain(self.phrases.iter().map(|p| &p.interface));
        for iface in all_interfaces {
            for inst in &iface.instances {
                let key = (inst.module.clone(), inst.name.clone());
                if !seen.insert(key) {
                    continue;
                }
                let matches = if is_class {
                    matches!(
                        inst.head.spine().0,
                        Type::Con { module, name } if module == target_mod && name == target_name
                    )
                } else {
                    let (_, args) = inst.head.spine();
                    args.iter().any(|arg| {
                        arg.contains(&mut |t| {
                            matches!(
                                t,
                                Type::Con { module, name } if module == target_mod && name == target_name
                            )
                        })
                    })
                };
                if matches {
                    out.push(inst.clone());
                }
            }
        }
        out
    }

    pub(super) fn format_interface_browse(&self, iface: &Interface) -> String {
        let exports: Vec<&Export> = iface
            .exports
            .iter()
            .filter(|e| !is_internal_binding(&e.entity.name))
            .collect();
        self.format_grouped_exports(&iface.module, &exports)
    }

    pub(super) fn format_session_browse(&self) -> String {
        let mut exports = Vec::new();
        for ((space, name), (_, source_mod)) in &self.scope.names {
            if is_internal_binding(name) {
                continue;
            }
            if let Some(iface) = self.find_module_interface(source_mod) {
                for export in iface
                    .exports
                    .iter()
                    .filter(|e| e.entity.name == *name && Space::of(e.entity.namespace) == *space)
                {
                    exports.push(export);
                }
            }
        }
        if exports.is_empty() {
            return "(no session bindings)".to_owned();
        }
        self.format_grouped_exports("Repl", &exports)
    }

    pub(super) fn format_grouped_exports(&self, title: &str, exports: &[&Export]) -> String {
        let mut types = Vec::new();
        let mut constructors = Vec::new();
        let mut classes = Vec::new();
        let mut services = Vec::new();
        let mut values = Vec::new();

        for &exp in exports {
            match exp.decl {
                Decl::Adt
                | Decl::Alias
                | Decl::Opaque
                | Decl::Abstract
                | Decl::Error
                | Decl::Kind
                | Decl::KindMember
                | Decl::TypeLet
                | Decl::ModuleType => types.push(exp),
                Decl::Constructor => constructors.push(exp),
                Decl::Class => classes.push(exp),
                Decl::Service => services.push(exp),
                Decl::Let | Decl::Foreign | Decl::Blocked | Decl::Method => values.push(exp),
            }
        }

        let mut out = format!("module {title}");
        let groups: [(&str, Vec<&Export>); 5] = [
            ("Types", types),
            ("Constructors", constructors),
            ("Classes", classes),
            ("Services & Effects", services),
            ("Values", values),
        ];
        for (heading, items) in groups {
            if items.is_empty() {
                continue;
            }
            let _ = write!(out, "\n\n{heading}:");
            for exp in items {
                let header = self.format_export_header(&exp.entity.name, exp);
                let session_tag = phrase_number_of(&exp.entity.module)
                    .map_or_default(|n| format!("  [session <repl:{n}>]"));
                let _ = write!(out, "\n  {header}{session_tag}");
            }
        }
        out
    }
}
