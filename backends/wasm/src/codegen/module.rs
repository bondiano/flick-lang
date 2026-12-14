use std::borrow::Cow;
use std::collections::BTreeMap;

use flick_backend_support::layout::{
    LayoutEngine, Primitive, PrimitiveTable, TypeLayout, TypeRepr,
};
use flick_backend_support::specialize::{
    SpecExpr, SpecExprKind as E, SpecializedProgram, SymbolId, ValueRep,
};
use flick_ir::{IrType, ItemKind, Program, Span, TypeRef};
use wasm_encoder::{
    CodeSection, ConstExpr, DataSection, ElementSection, Elements, EntityType, ExportKind,
    ExportSection, Function, FunctionSection, GlobalSection, ImportSection, Instruction as I,
    MemorySection, MemoryType, Module, RefType, TableSection, TableType, TypeSection, ValType,
};

use super::body::Body;
use super::intrinsic::Intrinsic;
use super::{CodegenError, Result};

struct Slot {
    params: Vec<ValType>,
    result: Option<ValType>,
    body: Option<Function>,
}

#[derive(Clone)]
pub(super) struct Import {
    pub index: u32,
    pub params: Vec<ValType>,
    pub result: ValType,
    pub signed: bool,
}

pub(super) struct Generator<'p> {
    layout_engine: LayoutEngine<'p>,
    spec: &'p SpecializedProgram,
    pub kernels: BTreeMap<(Intrinsic, TypeRef), u32>,
    pub intrinsics: BTreeMap<SymbolId, Intrinsic>,
    pub program: &'p Program,
    pub equality: BTreeMap<TypeRef, u32>,
    definitions: BTreeMap<SymbolId, u32>,
    pub direct: BTreeMap<SymbolId, (u32, usize)>,
    pub imports: BTreeMap<SymbolId, Import>,
    import_names: Vec<(String, String)>,
    exports: BTreeMap<String, u32>,
    slots: Vec<Slot>,
    pub layout_tags: BTreeMap<TypeRef, i32>,
    pub alloc: u32,
    pub retain: u32,
    pub release: u32,
    pub link: u32,
    pub replace_edge: u32,
    pub close_region: u32,
    pub try_reuse: u32,
    pub drop_edges: u32,
    pub set_layout: u32,
    data: Vec<u8>,
    strings: BTreeMap<String, u32>,
}

impl<'p> Generator<'p> {
    pub fn build(program: &'p Program, spec: &'p SpecializedProgram) -> Result<Self> {
        let engine = LayoutEngine::new(program, PrimitiveTable::target_32())
            .map_err(|error| CodegenError::program(error.to_string()))?;
        let mut genr = Self {
            layout_engine: engine,
            intrinsics: BTreeMap::new(),
            kernels: BTreeMap::new(),
            program,
            spec,
            equality: BTreeMap::new(),
            definitions: BTreeMap::new(),
            direct: BTreeMap::new(),
            imports: BTreeMap::new(),
            import_names: vec![],
            slots: vec![],
            layout_tags: BTreeMap::new(),
            alloc: 0,
            retain: 0,
            release: 0,
            link: 0,
            replace_edge: 0,
            close_region: 0,
            try_reuse: 0,
            drop_edges: 0,
            set_layout: 0,
            exports: BTreeMap::new(),
            data: vec![0; 8],
            strings: BTreeMap::new(),
        };
        genr.import_foreigns()?;
        genr.runtime();
        for (key, def) in &spec.definitions {
            let index = genr.reserve(vec![], Some(ValType::I64));
            genr.definitions.insert(key.clone(), index);
            if let E::Lambda { params, .. } = &def.body.kind {
                let direct = genr.reserve(vec![ValType::I64; params.len()], Some(ValType::I64));
                genr.direct.insert(key.clone(), (direct, params.len()));
            }
        }
        for (symbol, def) in &spec.definitions {
            if !def.runtime_dicts.is_empty() {
                return Err(CodegenError::at(
                    def.span,
                    "Wasm seed cannot lower runtime class dictionaries",
                ));
            }
            let index = genr.defined(symbol, def.span)?;
            let mut body = Body::default();
            if let E::Lambda {
                params,
                body: result,
            } = &def.body.kind
            {
                let (direct, arity) = genr.direct[symbol];
                let mut function = Body::new(u32::try_from(arity).expect("wasm32 function arity"));
                let ty = def
                    .ty
                    .as_ref()
                    .ok_or_else(|| CodegenError::at(def.span, "missing Wasm function type"))?;
                let (kinds, result_kind) = genr.signature_kinds(ty, arity, def.span)?;
                for (i, p) in params.iter().enumerate() {
                    let ty = match &p.rep {
                        ValueRep::Unboxed(ty) => Some(ty),
                        ValueRep::Boxed => None,
                    };
                    let local = u32::try_from(i).expect("wasm32 function arity");
                    function.own(local, kinds[i]);
                    function.bind(&mut genr, &p.pat, local, ty, result.span)?;
                }
                function.prepare_plan(&genr, result)?;
                function.expr(&mut genr, result, true)?;
                function.clean(&genr, 0);
                genr.set(direct, function);
                body.curry(&mut genr, &kinds, result_kind, &mut |b, g, args| {
                    b.forward(g, direct, args, &kinds);
                    Ok(true)
                })?;
            } else {
                body.prepare_plan(&genr, &def.body)?;
                body.expr(&mut genr, &def.body, true)?;
            }
            genr.set(index, body);
        }
        for ((module, name), symbol) in &spec.roots {
            let def = spec.definitions.get(symbol).ok_or_else(|| {
                CodegenError::program(format!("no value for export `{module}.{name}`"))
            })?;
            let ty = def
                .ty
                .as_ref()
                .ok_or_else(|| CodegenError::at(def.span, "missing type of Wasm export"))?;
            genr.export_root(format!("{module}.{name}"), symbol, ty, def.span)?;
        }
        Ok(genr)
    }

    fn import_foreigns(&mut self) -> Result<()> {
        for foreign in self.spec.foreigns.values() {
            let item = self
                .program
                .modules
                .iter()
                .find(|module| module.name == foreign.module)
                .and_then(|module| {
                    module.items.iter().find(
                        |item| matches!(&item.kind, ItemKind::Foreign(f) if f.name == foreign.name),
                    )
                });
            let span = item.map(|item| item.span);
            let f = &foreign.foreign;
            let fail = || CodegenError {
                span,
                message: format!(
                    "unsupported Wasm seed foreign binding `{}.{}`",
                    foreign.module, foreign.name
                ),
            };
            if f.mode == flick_ir::ForeignMode::Effect
                && f.arity == 1
                && f.adapter.words.is_empty()
                && f.catch.is_none()
                && f.dicts == 0
                && f.binding.module_export() == Some(("flick:rt", "fromResult"))
                && self.program.lang.iter().any(|role| {
                    role.lang == flick_ir::Lang::FromResult.name()
                        && role.module == foreign.module
                        && role.name == foreign.name
                })
            {
                self.intrinsics
                    .insert(foreign.symbol.clone(), Intrinsic::FromResult);
                continue;
            }
            let intrinsic = match f.binding.global_name() {
                Some("Number") => Some(Intrinsic::Convert(Primitive::Float)),
                _ => f
                    .binding
                    .module_export()
                    .and_then(|(m, n)| Intrinsic::lookup(m, n)),
            };
            if let Some(intrinsic) = intrinsic
                && f.mode == flick_ir::ForeignMode::Pure
                && f.catch.is_none()
                && f.dicts == 0
            {
                self.intrinsics.insert(foreign.symbol.clone(), intrinsic);
                continue;
            }
            let (module, member) = f.binding.module_export().ok_or_else(fail)?;
            if !module.starts_with("wit:")
                || !matches!(
                    f.mode,
                    flick_ir::ForeignMode::Pure | flick_ir::ForeignMode::Sync
                )
                || !f.adapter.words.is_empty()
                || !f.adapter.optional.is_empty()
                || f.adapter.result.nullable
                || foreign.polymorphic
                || f.dicts != 0
                || f.catch.is_some()
            {
                return Err(fail());
            }
            let mut ty = f.ty.as_ref().ok_or_else(fail)?;
            let mut params = vec![];
            for _ in 0..f.taken() {
                let IrType::Fun { param, result, .. } = &**ty else {
                    return Err(fail());
                };
                params.push(self.native(param)?);
                ty = result;
            }
            let result = self.native(ty)?;
            let signed = self.signed(ty)?;
            let index = self.reserve(params.clone(), Some(result));
            self.imports.insert(
                foreign.symbol.clone(),
                Import {
                    index,
                    params,
                    result,
                    signed,
                },
            );
            self.import_names.push((module.into(), member.into()));
        }
        Ok(())
    }

    fn export_root(
        &mut self,
        name: String,
        symbol: &SymbolId,
        ty: &TypeRef,
        span: Span,
    ) -> Result<()> {
        let mut args = vec![];
        let mut result = ty;
        while let IrType::Fun {
            param,
            result: next,
            ..
        } = &**result
        {
            args.push((self.native(param)?, self.signed(param)?, self.kind(param)?));
            result = next;
        }
        let native_result = self.native(result)?;
        let mut body = Body::new(u32::try_from(args.len()).expect("wasm32 function arity"));
        let direct = self
            .direct
            .get(symbol)
            .copied()
            .filter(|(_, arity)| *arity == args.len());
        if direct.is_none() {
            body.op(I::Call(self.defined(symbol, span)?));
        }
        for (index, &(ty, signed, kind)) in args.iter().enumerate() {
            let closure = direct.is_none().then(|| body.save(ValType::I64));
            body.op(I::LocalGet(
                u32::try_from(index).expect("wasm32 function arity"),
            ));
            body.carrier(ty, signed);
            body.retain_top(self, kind);
            if let Some(closure) = closure {
                let arg = body.save(ValType::I64);
                body.apply(closure, arg, false);
            }
        }
        if let Some((function, _)) = direct {
            body.op(I::Call(function));
        }
        // The core ABI has no error channel. Checked local calls handle
        // their failures in Flick. Never expose a dummy result or leave a
        // pending error in the instance if an unchecked root violates that.
        if self
            .intrinsics
            .values()
            .any(|op| *op == Intrinsic::FromResult)
        {
            let failure = super::runtime::FAILURE;
            body.ops([
                I::GlobalGet(failure),
                I::If(wasm_encoder::BlockType::Empty),
                I::GlobalGet(failure),
                I::Call(self.release),
                I::I32Const(0),
                I::GlobalSet(failure),
                I::Unreachable,
                I::End,
            ]);
        }
        body.native(native_result);
        let index = self.reserve(
            args.into_iter().map(|(ty, _, _)| ty).collect(),
            Some(native_result),
        );
        self.set(index, body);
        self.exports.insert(name, index);
        Ok(())
    }

    pub fn reserve(&mut self, params: Vec<ValType>, result: Option<ValType>) -> u32 {
        let index = u32::try_from(self.slots.len()).expect("wasm32 function index");
        self.slots.push(Slot {
            params,
            result,
            body: None,
        });
        index
    }

    pub fn set(&mut self, index: u32, body: Body) {
        self.slots[index as usize].body = Some(body.finish());
    }

    pub fn helper(
        &mut self,
        name: &str,
        params: Vec<ValType>,
        result: Option<ValType>,
        body: Body,
    ) -> u32 {
        let index = self.reserve(params, result);
        self.set(index, body);
        self.exports.insert(name.into(), index);
        index
    }

    pub fn defined(&self, symbol: &SymbolId, span: Span) -> Result<u32> {
        self.definitions
            .get(symbol)
            .copied()
            .ok_or_else(|| CodegenError::at(span, format!("unresolved Wasm target `{symbol}`")))
    }

    pub fn layout(&mut self, ty: &TypeRef) -> Result<TypeLayout> {
        if let Some(layout) = self.spec.layouts.get(ty) {
            return Ok(layout.clone());
        }
        self.layout_engine
            .layout(ty)
            .map_err(|error| CodegenError::program(error.to_string()))
    }

    pub fn list_type(&self, ty: &TypeRef) -> bool {
        let IrType::Named { module, name, .. } = &**ty else {
            return false;
        };
        self.program
            .lang
            .iter()
            .find(|it| it.lang == flick_ir::Lang::List.name())
            .map_or_else(
                || module == "Prelude" && name == "List",
                |it| &it.module == module && &it.name == name,
            )
    }

    pub fn role(&self, role: flick_ir::Lang, span: Span) -> Result<String> {
        self.program
            .lang
            .iter()
            .find(|i| i.lang == role.name())
            .map(|i| i.name.clone())
            .ok_or_else(|| CodegenError::at(span, format!("missing language item {}", role.name())))
    }

    pub fn native(&mut self, ty: &TypeRef) -> Result<ValType> {
        Ok(match self.layout(ty)?.repr {
            TypeRepr::Primitive(Primitive::Int64 | Primitive::UInt64 | Primitive::Closure) => {
                ValType::I64
            }
            TypeRepr::Primitive(Primitive::Float) => ValType::F64,
            TypeRepr::Primitive(Primitive::Float32) => ValType::F32,
            _ => ValType::I32,
        })
    }

    fn signed(&mut self, ty: &TypeRef) -> Result<bool> {
        Ok(matches!(
            self.layout(ty)?.repr,
            TypeRepr::Primitive(Primitive::Int | Primitive::Int8 | Primitive::Int16)
        ))
    }

    pub fn string(&mut self, text: &str) -> Result<u32> {
        if let Some(&offset) = self.strings.get(text) {
            return Ok(offset);
        }
        self.data.resize(self.data.len().next_multiple_of(4), 0);
        let offset = u32::try_from(self.data.len())
            .map_err(|_| CodegenError::program("literal data exceeds wasm32"))?;
        let data = offset
            .checked_add(8)
            .ok_or_else(|| CodegenError::program("string pointer exceeds wasm32"))?;
        self.data.extend(data.to_le_bytes());
        let count = u32::try_from(text.encode_utf16().count())
            .map_err(|_| CodegenError::program("string exceeds wasm32"))?;
        self.data.extend(count.to_le_bytes());
        for unit in text.encode_utf16() {
            self.data.extend(unit.to_le_bytes());
        }
        self.strings.insert(text.into(), offset);
        Ok(offset)
    }

    pub fn synchronous_call(&self, e: &SpecExpr) -> bool {
        match &e.kind {
            E::CallForeign { target, .. } => {
                self.imports.contains_key(target)
                    || self.intrinsics.get(target) == Some(&Intrinsic::FromResult)
            }
            E::CallDirect { target, .. } | E::CallFallback { target, .. } => {
                self.definitions.contains_key(target)
            }
            E::Lambda { .. } | E::Local(_) | E::Var(_) => true,
            E::Box { expr, .. } | E::Unbox { expr, .. } => self.synchronous_call(expr),
            E::App { func, .. } => self.synchronous_call(func),
            _ => false,
        }
    }

    pub fn encode(self) -> Result<Vec<u8>> {
        let mut module = Module::new();
        let mut types = TypeSection::new();
        types
            .ty()
            .function([ValType::I64, ValType::I64], [ValType::I64]);
        let mut imports = ImportSection::new();
        let mut funcs = FunctionSection::new();
        let mut code = CodeSection::new();
        let count = u32::try_from(self.slots.len())
            .map_err(|_| CodegenError::program("too many Wasm functions"))?;
        for (i, slot) in self.slots.into_iter().enumerate() {
            types.ty().function(slot.params, slot.result);
            let ty = u32::try_from(i).expect("function count checked") + 1;
            if let Some((module, name)) = self.import_names.get(i) {
                imports.import(module, name, EntityType::Function(ty));
            } else {
                funcs.function(ty);
                code.function(&slot.body.ok_or_else(|| {
                    CodegenError::program("missing Wasm function implementation")
                })?);
            }
        }
        module.section(&types);
        if !imports.is_empty() {
            module.section(&imports);
        }
        module.section(&funcs);
        let mut table = TableSection::new();
        let n = u64::from(count) + 1;
        table.table(TableType {
            element_type: RefType::FUNCREF,
            table64: false,
            minimum: n,
            maximum: Some(n),
            shared: false,
        });
        module.section(&table);
        let end = u32::try_from(self.data.len().next_multiple_of(8))
            .map_err(|_| CodegenError::program("literal data exceeds wasm32"))?;
        let initial_bytes = end
            .checked_add(super::runtime::TABLE_BYTES)
            .ok_or_else(|| CodegenError::program("literal data and heap tables exceed wasm32"))?;
        let mut memory = MemorySection::new();
        memory.memory(MemoryType {
            minimum: u64::from(initial_bytes).div_ceil(65536),
            maximum: None,
            memory64: false,
            shared: false,
            page_size_log2: None,
        });
        module.section(&memory);
        let mut globals = GlobalSection::new();
        super::runtime::globals(&mut globals, end);
        module.section(&globals);
        let mut exports = ExportSection::new();
        exports.export("memory", ExportKind::Memory, 0);
        for (name, idx) in self.exports {
            exports.export(&name, ExportKind::Func, idx);
        }
        module.section(&exports);
        let mut elements = ElementSection::new();
        elements.active(
            None,
            &ConstExpr::i32_const(1),
            Elements::Functions(Cow::Owned((0..count).collect())),
        );
        module.section(&elements).section(&code);
        let mut data = DataSection::new();
        data.active(0, &ConstExpr::i32_const(0), self.data);
        module.section(&data);
        Ok(module.finish())
    }
}

impl Body {
    pub fn native(&mut self, ty: ValType) {
        match ty {
            ValType::I32 => self.op(I::I32WrapI64),
            ValType::I64 => {}
            ValType::F32 => self.ops([I::I32WrapI64, I::F32ReinterpretI32]),
            ValType::F64 => self.op(I::F64ReinterpretI64),
            _ => unreachable!("scalar core ABI"),
        }
    }
    pub fn carrier(&mut self, ty: ValType, signed: bool) {
        match ty {
            ValType::I32 => self.op(if signed {
                I::I64ExtendI32S
            } else {
                I::I64ExtendI32U
            }),
            ValType::I64 => {}
            ValType::F32 => self.ops([I::I32ReinterpretF32, I::I64ExtendI32U]),
            ValType::F64 => self.op(I::I64ReinterpretF64),
            _ => unreachable!("scalar core ABI"),
        }
    }
}
