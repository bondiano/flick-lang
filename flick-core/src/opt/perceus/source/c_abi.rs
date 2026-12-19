//! Lowering checked native `foreign` declarations on `flick/vm` to [`CCallAbi`].

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::memory::{CFinalizer, CPointerRepr, CStructRepr, CType, Name};
use flick_ir::{EnumLit, IrType, Module, Rep, Stage, TypeDecl, TypeInterner, TypeRef};

use super::scalar_context::ScalarContext;

pub(super) use super::c_abi_call::build_c_call_abi;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum CDir {
    In,
    Out,
}

#[derive(Clone, PartialEq, Eq)]
enum CAttrForm {
    Struct,
    Pointer,
    None,
    Finalizer { library: String, symbol: String },
}

pub(super) struct CTypeCatalog<'a> {
    types: BTreeMap<Name, &'a TypeDecl>,
    records: BTreeMap<Name, &'a [String]>,
}

impl<'a> CTypeCatalog<'a> {
    pub(super) fn from_modules(modules: &[&'a Module]) -> Self {
        let mut types = BTreeMap::new();
        let mut records = BTreeMap::new();
        for module in modules {
            for decl in &module.types {
                types.insert(Name::new(&module.name, &decl.name), decl);
            }
            for (ctor, labels) in &module.records {
                records.insert(Name::new(&module.name, ctor), labels.as_slice());
            }
        }
        Self { types, records }
    }

    /// The declared types, in name order.
    pub(super) fn type_names(&self) -> impl Iterator<Item = &Name> {
        self.types.keys()
    }
}

const MAX_C_TYPE_DEPTH: usize = 32;

pub(super) struct CAbiResolver<'a, 'b> {
    pub(super) catalog: &'a CTypeCatalog<'a>,
    pub(super) declarations: Option<&'b ScalarContext<'a>>,
    pub(super) module_dirs: &'b BTreeMap<String, String>,
    pub(super) visited: BTreeSet<(String, String)>,
}

impl CAbiResolver<'_, '_> {
    /// Whether `module.name` is declared `@c "struct"`.
    pub(super) fn is_c_struct(&self, module: &str, name: &str) -> bool {
        self.c_form_of(module, name) == Some(CAttrForm::Struct)
    }

    fn c_form_of(&self, module: &str, name: &str) -> Option<CAttrForm> {
        if let Some(decl) = self.catalog.types.get(&Name::new(module, name)) {
            for form in &decl.foreign_forms {
                if form.attr == "c" {
                    if let Some(lib) = &form.from {
                        return Some(CAttrForm::Finalizer {
                            library: lib.clone(),
                            symbol: form.form.clone(),
                        });
                    }
                    return match form.form.as_str() {
                        "struct" => Some(CAttrForm::Struct),
                        "pointer" => Some(CAttrForm::Pointer),
                        "none" => Some(CAttrForm::None),
                        _ => None,
                    };
                }
            }
        }
        let tag = self.declarations.and_then(|d| d.c_tag(module, name))?;
        match tag {
            [only] if only == "struct" => Some(CAttrForm::Struct),
            [only] if only == "pointer" => Some(CAttrForm::Pointer),
            [only] if only == "none" => Some(CAttrForm::None),
            [kind, lib, sym] if kind == "from" => Some(CAttrForm::Finalizer {
                library: lib.clone(),
                symbol: sym.clone(),
            }),
            _ => None,
        }
    }

    pub(super) fn resolve_nullable(
        &mut self,
        ir_ty: &IrType,
        dir: CDir,
        depth: usize,
    ) -> Result<CType, String> {
        let IrType::Named { module, name, args } = ir_ty else {
            return Err(format!(
                "`optional` / `nullable` expects `Option a`, found `{ir_ty}`"
            ));
        };
        if !(module == "Prelude" && name == "Option" && args.len() == 1) {
            return Err(format!(
                "`optional` / `nullable` expects `Option a`, found `{ir_ty}`"
            ));
        }
        let inner = self.resolve_type(&args[0], dir, depth + 1)?;
        match inner {
            CType::CString | CType::Bytes | CType::Pointer { .. } | CType::OpaqueHandle { .. } => {
                Ok(CType::Nullable(Box::new(inner)))
            }
            other => Err(format!(
                "`optional` / `nullable` on `flick/vm` requires a pointer-backed C type, not `{other:?}`"
            )),
        }
    }

    pub(super) fn resolve_type(
        &mut self,
        ir_ty: &IrType,
        dir: CDir,
        depth: usize,
    ) -> Result<CType, String> {
        if depth >= MAX_C_TYPE_DEPTH {
            return Err("exceeded maximum C ABI type nesting depth".into());
        }
        match ir_ty {
            IrType::Forall {
                vars,
                constraints,
                body,
            } if vars.is_empty() && constraints.is_empty() => {
                self.resolve_type(body, dir, depth + 1)
            }
            IrType::Named { module, name, args } => {
                self.resolve_named(module, name, args, dir, depth)
            }
            other => Err(format!("unsupported C ABI type `{other}`")),
        }
    }

    fn resolve_named(
        &mut self,
        module: &str,
        name: &str,
        args: &[TypeRef],
        dir: CDir,
        depth: usize,
    ) -> Result<CType, String> {
        if let Some(prim) = self.resolve_builtin(module, name, args, dir, depth)? {
            return Ok(prim);
        }
        let c_form = self.c_form_of(module, name);
        if c_form == Some(CAttrForm::None) {
            return Err(format!("type `{module}.{name}` is marked `@c none`"));
        }
        if let Some(decl) = self.catalog.types.get(&Name::new(module, name)).copied() {
            return self.resolve_type_decl(module, name, decl, args, c_form, dir, depth);
        }
        if args.is_empty()
            && let Some(decls) = self.declarations
            && decls.is_opaque_nominal(module, name)
        {
            return Ok(self.opaque_or_pointer(module, name, c_form));
        }
        Err(format!("unsupported C ABI type `{module}.{name}`"))
    }

    fn resolve_builtin(
        &mut self,
        module: &str,
        name: &str,
        args: &[TypeRef],
        dir: CDir,
        depth: usize,
    ) -> Result<Option<CType>, String> {
        if module == "Prelude" && args.is_empty() {
            let scalar = match name {
                "Unit" => Some(CType::Void),
                "Bool" => Some(CType::Bool),
                "Int8" => Some(CType::Int8),
                "Int16" => Some(CType::Int16),
                "Int" => Some(CType::Int32),
                "Int64" => Some(CType::Int64),
                "UInt8" => Some(CType::UInt8),
                "UInt16" => Some(CType::UInt16),
                "UInt32" => Some(CType::UInt32),
                "UInt64" => Some(CType::UInt64),
                "Float32" => Some(CType::Float32),
                "Float" => Some(CType::Float64),
                "String" => Some(CType::CString),
                _ => None,
            };
            if let Some(ty) = scalar {
                return Ok(Some(ty));
            }
        }
        if (module == "Bytes" || module == "Prelude") && name == "Bytes" && args.is_empty() {
            return if dir == CDir::In {
                Ok(Some(CType::Bytes))
            } else {
                Err("`Bytes` is only supported in C parameter (`in`) position".into())
            };
        }
        if module == "Prelude" && name == "FuncRef" {
            if dir != CDir::In {
                return Err("`FuncRef` is only supported in C parameter (`in`) position".into());
            }
            let [fn_ty] = args else {
                return Err("`FuncRef` requires one function type argument".into());
            };
            return self.resolve_func_ref(fn_ty, depth + 1).map(Some);
        }
        if matches!(
            (module, name),
            (
                "Prelude",
                "List" | "Option" | "Result" | "BigInt" | "Unknown" | "Never"
            ) | ("Js", "JsValue")
                | ("Effect", "Eff")
        ) {
            return Err(format!(
                "built-in type `{module}.{name}` is outside the C value ABI"
            ));
        }
        Ok(None)
    }

    fn resolve_func_ref(&mut self, mut fn_ty: &IrType, depth: usize) -> Result<CType, String> {
        if let IrType::Forall {
            vars,
            constraints,
            body,
        } = fn_ty
        {
            if !vars.is_empty() || !constraints.is_empty() {
                return Err("polymorphic or constrained `FuncRef` cannot cross C ABI".into());
            }
            fn_ty = body;
        }
        let mut raw_params: Vec<&IrType> = Vec::new();
        let mut cur = fn_ty;
        while let IrType::Fun {
            param,
            stage,
            result,
        } = cur
        {
            raw_params.push(param);
            cur = result;
            if *stage != Stage::Pure {
                break;
            }
        }
        if raw_params.is_empty() {
            return Err("`FuncRef` target must be a function type".into());
        }
        if matches!(cur, IrType::Fun { .. }) {
            return Err(
                "C `FuncRef` callbacks cannot return a curried closure after a runtime arrow"
                    .into(),
            );
        }
        let (c_params, takes_unit) = if let [only] = raw_params.as_slice()
            && matches!(only, IrType::Named { module, name, args } if module == "Prelude" && name == "Unit" && args.is_empty())
        {
            (Vec::new(), true)
        } else {
            let mut resolved = Vec::with_capacity(raw_params.len());
            for param in raw_params {
                let c_ty = self.resolve_type(param, CDir::Out, depth + 1)?;
                if c_ty == CType::Void {
                    return Err(
                        "C `FuncRef` callbacks cannot mix `Unit` (`void`) with other parameters"
                            .into(),
                    );
                }
                resolved.push(c_ty);
            }
            (resolved, false)
        };
        let ret = self.resolve_type(cur, CDir::In, depth + 1)?;
        Ok(CType::FuncRef {
            params: c_params,
            takes_unit,
            ret: Box::new(ret),
        })
    }

    fn opaque_or_pointer(&self, module: &str, name: &str, c_form: Option<CAttrForm>) -> CType {
        match c_form {
            Some(CAttrForm::Pointer) => CType::Pointer {
                type_module: module.to_owned(),
                type_name: name.to_owned(),
                repr: CPointerRepr::Opaque,
            },
            Some(CAttrForm::Finalizer { library, symbol }) => CType::OpaqueHandle {
                type_module: module.to_owned(),
                type_name: name.to_owned(),
                finalizer: Some(CFinalizer {
                    library,
                    symbol,
                    source_dir: self.module_dirs.get(module).cloned(),
                }),
            },
            _ => CType::OpaqueHandle {
                type_module: module.to_owned(),
                type_name: name.to_owned(),
                finalizer: None,
            },
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "C type declaration resolution context"
    )]
    fn resolve_type_decl(
        &mut self,
        module: &str,
        name: &str,
        decl: &TypeDecl,
        args: &[TypeRef],
        c_form: Option<CAttrForm>,
        dir: CDir,
        depth: usize,
    ) -> Result<CType, String> {
        if decl.error {
            return Err(format!("`type error {module}.{name}` has no C ABI layout"));
        }
        if decl.constructors.is_empty() && decl.alias.is_none() {
            if !args.is_empty() {
                return Err(format!(
                    "parameterized type `{module}.{name}` is not a plain opaque C handle"
                ));
            }
            return Ok(self.opaque_or_pointer(module, name, c_form));
        }
        if let Some(alias_body) = &decl.alias {
            let key = (module.to_owned(), name.to_owned());
            if !self.visited.insert(key.clone()) {
                return Err(format!("recursive C type `{module}.{name}`"));
            }
            let instantiated = if decl.params.is_empty() {
                alias_body.clone()
            } else {
                let mut interner = TypeInterner::default();
                let subst: Vec<(&str, &TypeRef)> = decl
                    .params
                    .iter()
                    .map(String::as_str)
                    .zip(args.iter())
                    .collect();
                alias_body.substitute(&subst, &mut interner)
            };
            let res = self.resolve_type(&instantiated, dir, depth + 1);
            self.visited.remove(&key);
            return res;
        }
        if let Some(first) = decl.constructors.first()
            && let Rep::Literal(lit) = &first.rep
        {
            return Ok(match lit {
                EnumLit::Int(_) => CType::Int32,
                EnumLit::String(_) => CType::CString,
            });
        }
        let [ctor] = decl.constructors.as_slice() else {
            return Err(format!(
                "multi-constructor ADT `{module}.{name}` has no C ABI layout"
            ));
        };
        let key = (module.to_owned(), name.to_owned());
        if !self.visited.insert(key.clone()) {
            return Err(format!("recursive C struct `{module}.{name}`"));
        }
        let result =
            self.resolve_single_ctor(module, name, decl, ctor, args, c_form.as_ref(), dir, depth);
        self.visited.remove(&key);
        result
    }

    #[expect(
        clippy::too_many_arguments,
        clippy::too_many_lines,
        reason = "single-constructor C layout resolution across record, unboxed, pointer, and positional forms"
    )]
    fn resolve_single_ctor(
        &mut self,
        module: &str,
        name: &str,
        decl: &TypeDecl,
        ctor: &flick_ir::ConstructorDecl,
        args: &[TypeRef],
        c_form: Option<&CAttrForm>,
        dir: CDir,
        depth: usize,
    ) -> Result<CType, String> {
        if !ctor.constraints.is_empty() || !ctor.existentials.is_empty() {
            return Err(format!(
                "GADT/constrained constructor `{module}.{name}.{}` has no C ABI layout",
                ctor.name
            ));
        }
        let tag = format!("{module}.{name}.{}", ctor.name);
        let written_record_labels = ctor.record_written_order.as_deref().or_else(|| {
            self.catalog
                .records
                .get(&Name::new(module, &ctor.name))
                .copied()
        });
        if let Some(written_labels) = written_record_labels {
            if c_form != Some(&CAttrForm::Struct) || !args.is_empty() {
                return Err(format!(
                    "record constructor `{module}.{name}` has no C layout without `@c \"struct\"`"
                ));
            }
            let [rec_ref] = ctor.fields.as_slice() else {
                return Err(format!("malformed record constructor `{tag}`"));
            };
            let IrType::Record {
                fields: rec_fields,
                tail: None,
            } = &**rec_ref
            else {
                return Err(format!("expected closed record in `{tag}`"));
            };
            if written_labels.is_empty() {
                return Err(format!("C `struct` `{module}.{name}` cannot be empty"));
            }
            let mut fields = Vec::with_capacity(written_labels.len());
            for label in written_labels {
                let (_, field_ref) = rec_fields
                    .iter()
                    .find(|(l, _)| l == label)
                    .ok_or_else(|| format!("missing record field `{label}` in `{tag}`"))?;
                let c_ty = self.resolve_type(field_ref, dir, depth + 1)?;
                if c_ty == CType::Void {
                    return Err(format!(
                        "C `struct` field `{label}` in `{module}.{name}` cannot be `Unit`"
                    ));
                }
                fields.push(c_ty);
            }
            let repr = match ctor.rep {
                Rep::Tagged => CStructRepr::TaggedRecord {
                    tag,
                    record_labels: written_labels.to_vec(),
                },
                Rep::Unboxed => CStructRepr::UnboxedRecord {
                    record_labels: written_labels.to_vec(),
                },
                Rep::Literal(_) | Rep::Typeof(_) => {
                    return Err(format!(
                        "non-struct constructor `{tag}` cannot be a C `struct`"
                    ));
                }
            };
            return Ok(CType::Struct {
                type_module: module.to_owned(),
                type_name: name.to_owned(),
                repr,
                fields,
            });
        }
        if ctor.rep == Rep::Unboxed && ctor.fields.len() == 1 {
            let field_ty = instantiate_field(&ctor.fields[0], &decl.params, args);
            if c_form == Some(&CAttrForm::Pointer) {
                let inner = self.resolve_type(&field_ty, dir, depth + 1)?;
                let repr = match inner {
                    CType::UInt64 => CPointerRepr::UInt64,
                    CType::Int64 => CPointerRepr::Int64,
                    _ => {
                        return Err(format!(
                            "`@c \"pointer\"` unboxed type `{module}.{name}` must wrap `UInt64` or `Int64`"
                        ));
                    }
                };
                return Ok(CType::Pointer {
                    type_module: module.to_owned(),
                    type_name: name.to_owned(),
                    repr,
                });
            }
            let inner = self.resolve_type(&field_ty, dir, depth + 1)?;
            if c_form == Some(&CAttrForm::Struct) {
                if inner == CType::Void {
                    return Err("C `struct` fields cannot be `Unit` (`void`)".into());
                }
                return Ok(CType::Struct {
                    type_module: module.to_owned(),
                    type_name: name.to_owned(),
                    repr: CStructRepr::Unboxed,
                    fields: vec![inner],
                });
            }
            return Ok(inner);
        }
        if ctor.rep != Rep::Tagged || c_form != Some(&CAttrForm::Struct) || !args.is_empty() {
            return Err(format!(
                "ADT `{module}.{name}` has no C layout without `@c \"struct\"`"
            ));
        }
        if ctor.fields.is_empty() {
            return Err(format!("C `struct` `{module}.{name}` cannot be empty"));
        }
        let mut fields = Vec::with_capacity(ctor.fields.len());
        for field_ref in &ctor.fields {
            let c_ty = self.resolve_type(field_ref, dir, depth + 1)?;
            if c_ty == CType::Void {
                return Err(format!(
                    "C `struct` `{module}.{name}` cannot contain `Unit` (`void`) field"
                ));
            }
            fields.push(c_ty);
        }
        Ok(CType::Struct {
            type_module: module.to_owned(),
            type_name: name.to_owned(),
            repr: CStructRepr::Tagged { tag },
            fields,
        })
    }
}

fn instantiate_field(field: &TypeRef, params: &[String], args: &[TypeRef]) -> TypeRef {
    if params.is_empty() || args.is_empty() {
        return field.clone();
    }
    let mut interner = TypeInterner::default();
    let subst: Vec<(&str, &TypeRef)> = params.iter().map(String::as_str).zip(args.iter()).collect();
    field.substitute(&subst, &mut interner)
}
