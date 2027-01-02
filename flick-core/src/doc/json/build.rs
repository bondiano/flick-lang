//! Builders for the structured JSON documentation catalog: cross-module
//! typeclass instance index, per-source doc comment cache, and module/item
//! entry construction.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::effects::{
    classify_form, doc_type_signature, doc_value_signature, empty_sig, extract_record_fields,
    format_fundeps, pure_effects, split_doc, summarize_effects,
};
use super::{
    DocClass, DocConstructor, DocInstance, DocKindMember, DocMethod, DocModule, DocModuleInput,
    DocOperation, DocService, DocSignature, DocType, DocTypeForm, DocTypeRef, DocValue,
    DocValueKind,
};
use crate::doc::comments::{comments, member_docs, module_comment, parse_directives};
use crate::doc::{kind_declaration, source_module_declarations, type_variance};
use crate::iface::{Decl, Export, Interface, Namespace};
use crate::source::FileId;
use crate::syntax;
use crate::types::{
    Form, Instance, ModuleSignature, Type, TypeDef, show_kind_tokens, split_class_head,
};

#[derive(Default)]
pub(super) struct DocSourceCache {
    top_level: HashMap<String, HashMap<String, String>>,
    members: HashMap<String, HashMap<(String, String), String>>,
}

impl DocSourceCache {
    fn top_level<'a>(
        &mut self,
        module: &str,
        source_of: &impl Fn(&str) -> Option<&'a str>,
    ) -> &HashMap<String, String> {
        self.top_level
            .entry(module.to_owned())
            .or_insert_with(|| source_of(module).map_or_default(comments))
    }

    fn members<'a>(
        &mut self,
        module: &str,
        source_of: &impl Fn(&str) -> Option<&'a str>,
    ) -> &HashMap<(String, String), String> {
        self.members
            .entry(module.to_owned())
            .or_insert_with(|| source_of(module).map_or_default(member_docs))
    }
}

pub(super) struct InstanceIndex {
    implementors: BTreeMap<(String, String), Vec<DocInstance>>,
    by_type: BTreeMap<(String, String), Vec<DocInstance>>,
}

impl InstanceIndex {
    pub(super) fn build(all_interfaces: &[&Interface]) -> Self {
        let mut seen: BTreeSet<(String, String)> = BTreeSet::new();
        let mut implementors: BTreeMap<(String, String), Vec<DocInstance>> = BTreeMap::new();
        let mut by_type: BTreeMap<(String, String), Vec<DocInstance>> = BTreeMap::new();

        for iface in all_interfaces {
            for inst in &iface.instances {
                let key = (inst.module.clone(), inst.name.clone());
                if !seen.insert(key) {
                    continue;
                }
                let Some(doc_inst) = build_doc_instance(inst) else {
                    continue;
                };
                implementors
                    .entry((
                        doc_inst.class_ref.module.clone(),
                        doc_inst.class_ref.name.clone(),
                    ))
                    .or_default()
                    .push(doc_inst.clone());
                for target in &doc_inst.target_types {
                    by_type
                        .entry((target.module.clone(), target.name.clone()))
                        .or_default()
                        .push(doc_inst.clone());
                }
            }
        }

        for list in implementors.values_mut() {
            list.sort_by(|a, b| a.text.cmp(&b.text).then(a.module.cmp(&b.module)));
        }
        for list in by_type.values_mut() {
            list.sort_by(|a, b| {
                a.class_ref
                    .name
                    .cmp(&b.class_ref.name)
                    .then(a.text.cmp(&b.text))
                    .then(a.module.cmp(&b.module))
            });
        }

        Self {
            implementors,
            by_type,
        }
    }
}

fn build_doc_instance(inst: &Instance) -> Option<DocInstance> {
    let ((class_mod, class_name), args) = split_class_head(&inst.head)?;
    let context: Vec<DocSignature> = inst.context.iter().map(doc_type_signature).collect();
    let head = doc_type_signature(&inst.head);
    let text = match context.as_slice() {
        [] => head.text.clone(),
        [one] => format!("{} => {}", one.text, head.text),
        many => {
            let joined: Vec<&str> = many.iter().map(|c| c.text.as_str()).collect();
            format!("({}) => {}", joined.join(", "), head.text)
        }
    };
    let mut targets = Vec::new();
    let mut seen_targets = BTreeSet::new();
    for arg in args {
        if let Type::Con { module, name } = arg.spine().0
            && !module.is_empty()
            && !module.starts_with("$exists:")
            && !name.ends_with("$Dict")
        {
            let target = DocTypeRef {
                module: module.to_string(),
                name: name.to_string(),
            };
            if seen_targets.insert(target.clone()) {
                targets.push(target);
            }
        }
    }
    Some(DocInstance {
        module: inst.module.clone(),
        implicit: inst.implicit,
        text,
        context,
        head,
        class_ref: DocTypeRef {
            module: class_mod.to_owned(),
            name: class_name.to_owned(),
        },
        target_types: targets,
    })
}

struct ModuleBuildCtx<'a, 'b> {
    interface: &'a Interface,
    text: &'a str,
    contracts: &'b HashMap<String, String>,
    parsed: Option<&'b syntax::Parse>,
    instances: &'b InstanceIndex,
}

fn build_class_entry(
    ctx: &ModuleBuildCtx<'_, '_>,
    export: &Export,
    def: &TypeDef,
    member_map: &HashMap<(String, String), String>,
    doc: Option<String>,
    hidden: bool,
    export_source_url: &impl Fn(&Export) -> Option<String>,
) -> DocClass {
    let origin = &export.entity.module;
    let name = &export.entity.name;
    let Form::Class {
        params,
        supers,
        fundeps,
        methods,
        defaults,
        derive,
        ..
    } = &def.form
    else {
        unreachable!();
    };
    let doc_methods = methods
        .iter()
        .map(|method_name| {
            let method_export = ctx
                .interface
                .exports
                .iter()
                .find(|x| x.entity.name == *method_name && x.parent.as_deref() == Some(name));
            let signature = method_export
                .and_then(|x| x.scheme.as_ref())
                .map_or_else(empty_sig, doc_value_signature);
            let m_doc = member_map
                .get(&(name.clone(), method_name.clone()))
                .cloned()
                .map(|d| parse_directives(&d).body)
                .filter(|d| !d.is_empty());
            DocMethod {
                name: method_name.clone(),
                signature,
                has_default: defaults.contains(method_name),
                doc: m_doc,
                source_url: method_export.and_then(export_source_url),
            }
        })
        .collect();
    let implementors = ctx
        .instances
        .implementors
        .get(&(origin.clone(), name.clone()))
        .cloned()
        .unwrap_or_default();
    DocClass {
        name: name.clone(),
        params: params.clone(),
        supers: supers.iter().map(doc_type_signature).collect(),
        fundeps: format_fundeps(params, fundeps),
        derive: *derive,
        variance: type_variance(ctx.interface, export, def, ctx.parsed, ctx.text),
        doc,
        source_url: export_source_url(export),
        origin_module: origin.clone(),
        via: export.via.clone(),
        reexport: origin != &ctx.interface.module,
        hidden,
        methods: doc_methods,
        implementors,
    }
}

fn build_service_entry(
    interface: &Interface,
    export: &Export,
    def: &TypeDef,
    member_map: &HashMap<(String, String), String>,
    doc: Option<String>,
    hidden: bool,
    export_source_url: &impl Fn(&Export) -> Option<String>,
) -> DocService {
    let origin = &export.entity.module;
    let name = &export.entity.name;
    let Form::Service {
        params,
        operations,
        effect,
    } = &def.form
    else {
        unreachable!();
    };
    let doc_ops = operations
        .iter()
        .map(|op| {
            let op_doc = member_map
                .get(&(name.clone(), op.name.clone()))
                .cloned()
                .map(|d| parse_directives(&d).body)
                .filter(|d| !d.is_empty());
            DocOperation {
                name: op.name.clone(),
                signature: doc_value_signature(&op.ty),
                op_class: op.class.into(),
                doc: op_doc,
            }
        })
        .collect();
    DocService {
        name: name.clone(),
        params: params.clone(),
        effect: *effect,
        doc,
        source_url: export_source_url(export),
        origin_module: origin.clone(),
        via: export.via.clone(),
        reexport: origin != &interface.module,
        hidden,
        operations: doc_ops,
    }
}

#[allow(clippy::too_many_lines)]
fn build_type_entry(
    ctx: &ModuleBuildCtx<'_, '_>,
    export: &Export,
    def: &TypeDef,
    top_map: &HashMap<String, String>,
    member_map: &HashMap<(String, String), String>,
    (hidden, doc): (bool, Option<String>),
    export_source_url: &impl Fn(&Export) -> Option<String>,
) -> DocType {
    let origin = &export.entity.module;
    let name = &export.entity.name;
    let mut doc_type = DocType {
        name: name.clone(),
        form: classify_form(export, &def.form),
        kind: DocSignature {
            text: def.kind.to_string(),
            tokens: show_kind_tokens(&def.kind),
        },
        variance: type_variance(ctx.interface, export, def, ctx.parsed, ctx.text),
        ownership: def.ownership.into(),
        doc,
        source_url: export_source_url(export),
        origin_module: origin.clone(),
        via: export.via.clone(),
        reexport: origin != &ctx.interface.module,
        hidden,
        params: Vec::new(),
        alias_body: None,
        fields: Vec::new(),
        constructors: Vec::new(),
        kind_members: Vec::new(),
        kind_declaration: None,
        contract_code: None,
        expanded_signature: None,
        instances: ctx
            .instances
            .by_type
            .get(&(origin.clone(), name.clone()))
            .cloned()
            .unwrap_or_default(),
    };

    match &def.form {
        Form::Alias { params, body, .. } => {
            doc_type.params.clone_from(params);
            doc_type.alias_body = Some(doc_type_signature(body));
            if let Type::Record(row) = body {
                doc_type.fields = extract_record_fields(name, row, member_map);
            }
        }
        Form::Adt { .. } | Form::Error => {
            doc_type.constructors = ctx
                .interface
                .members(name)
                .filter(|m| m.entity.namespace == Namespace::Constructor)
                .map(|m| {
                    let ctor_name = &m.entity.name;
                    let c_doc = member_map
                        .get(&(name.clone(), ctor_name.clone()))
                        .or_else(|| top_map.get(ctor_name))
                        .cloned()
                        .map(|d| parse_directives(&d).body)
                        .filter(|d| !d.is_empty());
                    DocConstructor {
                        name: ctor_name.clone(),
                        signature: m
                            .scheme
                            .as_ref()
                            .map_or_else(empty_sig, doc_value_signature),
                        doc: c_doc,
                        source_url: export_source_url(m),
                    }
                })
                .collect();
            if matches!(def.form, Form::Adt { .. }) && doc_type.constructors.is_empty() {
                doc_type.form = DocTypeForm::Opaque;
            }
        }
        Form::Kind {
            params,
            members,
            member,
        } => {
            doc_type.params = params.iter().map(|(p, _)| p.clone()).collect();
            doc_type.kind_declaration = Some(kind_declaration(
                ctx.interface,
                name,
                params,
                members,
                member.as_ref(),
            ));
            doc_type.kind_members = ctx
                .interface
                .members(name)
                .filter_map(|m| {
                    let m_def = m.definition.as_ref()?;
                    Some(DocKindMember {
                        name: m.entity.name.clone(),
                        kind: DocSignature {
                            text: m_def.kind.to_string(),
                            tokens: show_kind_tokens(&m_def.kind),
                        },
                        doc: member_map
                            .get(&(name.clone(), m.entity.name.clone()))
                            .or_else(|| top_map.get(&m.entity.name))
                            .cloned()
                            .map(|d| parse_directives(&d).body)
                            .filter(|d| !d.is_empty()),
                    })
                })
                .collect();
        }
        Form::TypeLet { params, .. } => {
            doc_type.params.clone_from(params);
        }
        Form::ModuleContract { requirements } => {
            if origin == &ctx.interface.module
                && let Some(declaration) = ctx.contracts.get(name.as_str())
            {
                doc_type.contract_code = Some(declaration.clone());
            }
            let sig = ModuleSignature::Structure {
                requirements: requirements.clone(),
            };
            doc_type.expanded_signature = Some(format!("{name} : {}", sig.display()));
        }
        Form::ModuleSignature { signature } => {
            if origin == &ctx.interface.module
                && let Some(declaration) = ctx.contracts.get(name.as_str())
            {
                doc_type.contract_code = Some(declaration.clone());
            }
            doc_type.expanded_signature = Some(format!("{name} : {}", signature.display()));
        }
        Form::Nominal { .. } | Form::KindMember => {}
        Form::Class { .. } | Form::Service { .. } => unreachable!(),
    }

    doc_type
}

fn build_value_entry(
    interface: &Interface,
    export: &Export,
    doc: Option<String>,
    hidden: bool,
    export_source_url: &impl Fn(&Export) -> Option<String>,
) -> DocValue {
    let origin = &export.entity.module;
    let name = &export.entity.name;
    let signature = export
        .scheme
        .as_ref()
        .map_or_else(empty_sig, doc_value_signature);
    let effects = export
        .scheme
        .as_ref()
        .map_or_else(pure_effects, summarize_effects);
    let server_fn = interface
        .exports
        .iter()
        .any(|x| x.entity.name == format!("{name}$server"));
    let decl_kind = match export.decl {
        Decl::Foreign => DocValueKind::Foreign,
        Decl::Blocked => DocValueKind::Blocked,
        _ => DocValueKind::Let,
    };
    DocValue {
        name: name.clone(),
        decl_kind,
        signature,
        effects,
        blocked: export.blocked.clone(),
        server_fn,
        doc,
        source_url: export_source_url(export),
        origin_module: origin.clone(),
        via: export.via.clone(),
        reexport: origin != &interface.module,
        hidden,
    }
}

pub(super) fn build_module<'a>(
    input: &DocModuleInput<'a>,
    instances: &InstanceIndex,
    cache: &mut DocSourceCache,
    source_of: &impl Fn(&str) -> Option<&'a str>,
    export_source_url: &impl Fn(&Export) -> Option<String>,
) -> DocModule {
    let interface = input.interface;
    let text = input.source;
    let contracts = source_module_declarations(text, &interface.module);
    let parsed = (!text.is_empty()).then(|| syntax::parse(text, FileId::new(0)));
    let ctx = ModuleBuildCtx {
        interface,
        text,
        contracts: &contracts,
        parsed: parsed.as_ref(),
        instances,
    };

    let (mod_hidden, mod_doc) = match module_comment(text) {
        Some(raw) => {
            let parsed_dir = parse_directives(&raw);
            let body = (!parsed_dir.body.is_empty()).then_some(parsed_dir.body);
            (parsed_dir.hidden, body)
        }
        None => (false, None),
    };

    let mut types = Vec::new();
    let mut classes = Vec::new();
    let mut services = Vec::new();
    let mut values = Vec::new();

    for export in interface
        .exports
        .iter()
        .filter(|e| e.entity.namespace == Namespace::Type && e.parent.is_none())
    {
        let Some(def) = &export.definition else {
            continue;
        };
        let origin = &export.entity.module;
        let name = &export.entity.name;
        let top_map = cache.top_level(origin, source_of).clone();
        let member_map = cache.members(origin, source_of).clone();
        let (hidden, doc) = split_doc(top_map.get(name).cloned());
        match &def.form {
            Form::Class { .. } => classes.push(build_class_entry(
                &ctx,
                export,
                def,
                &member_map,
                doc,
                hidden,
                export_source_url,
            )),
            Form::Service { .. } => services.push(build_service_entry(
                interface,
                export,
                def,
                &member_map,
                doc,
                hidden,
                export_source_url,
            )),
            _ => types.push(build_type_entry(
                &ctx,
                export,
                def,
                &top_map,
                &member_map,
                (hidden, doc),
                export_source_url,
            )),
        }
    }

    for export in interface.exports.iter().filter(|e| {
        e.entity.namespace == Namespace::Value && e.parent.is_none() && !e.entity.name.contains('$')
    }) {
        let origin = &export.entity.module;
        let name = &export.entity.name;
        let raw_doc = cache.top_level(origin, source_of).get(name).cloned();
        let (hidden, doc) = split_doc(raw_doc);
        values.push(build_value_entry(
            interface,
            export,
            doc,
            hidden,
            export_source_url,
        ));
    }

    DocModule {
        name: interface.module.clone(),
        package: input.package.to_owned(),
        doc: mod_doc,
        source_url: input.module_source_url.clone(),
        hidden: mod_hidden,
        prelude: interface.module == "Prelude",
        std_prelude: interface.module == "Std.Prelude" || interface.module == "Std.Base",
        when: interface.when.clone(),
        types,
        classes,
        services,
        values,
    }
}
