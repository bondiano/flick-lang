//! Core WebAssembly inspection and `wasm-encoder::Reencode` adapter injection
//! used by `wasm_pack` to attach Canonical ABI bridges onto LLVM `module.wasm`.

use std::collections::BTreeMap;
use std::convert::Infallible;

use wasm_encoder::reencode::{Error, Reencode, utils};
use wasm_encoder::{
    CodeSection, ConstExpr, EntityType, ExportKind, ExportSection, Function, FunctionSection,
    GlobalSection, GlobalType, ImportSection, Module, TypeSection, ValType,
};
use wasmparser::{ExternalKind, Parser, Payload};

pub(super) struct CoreInfo {
    pub(super) functions: u32,
    pub(super) globals: u32,
    pub(super) types: u32,
    pub(super) has_global_section: bool,
    pub(super) imports: Vec<(String, String)>,
    pub(super) exports: BTreeMap<String, u32>,
}

impl CoreInfo {
    pub(super) fn read(bytes: &[u8]) -> Result<Self, String> {
        let mut info = Self {
            functions: 0,
            globals: 0,
            types: 0,
            has_global_section: false,
            imports: Vec::new(),
            exports: BTreeMap::new(),
        };
        for part in Parser::new(0).parse_all(bytes) {
            match part.map_err(|e| e.to_string())? {
                Payload::TypeSection(t) => info.types = t.count(),
                Payload::ImportSection(imps) => {
                    for imp in imps.into_imports() {
                        let imp = imp.map_err(|e| e.to_string())?;
                        if !matches!(imp.ty, wasmparser::TypeRef::Func(_)) {
                            return Err(format!(
                                "unsupported non-function core Wasm import `{}#{}`",
                                imp.module, imp.name
                            ));
                        }
                        info.imports.push((imp.module.into(), imp.name.into()));
                    }
                }
                Payload::FunctionSection(f) => info.functions = f.count(),
                Payload::GlobalSection(g) => {
                    info.has_global_section = true;
                    info.globals = g.count();
                }
                Payload::ExportSection(exps) => {
                    for item in exps {
                        let item = item.map_err(|e| e.to_string())?;
                        if item.kind == ExternalKind::Func {
                            info.exports.insert(item.name.into(), item.index);
                        }
                    }
                }
                _ => {}
            }
        }
        info.functions += u32::try_from(info.imports.len()).map_err(|e| e.to_string())?;
        Ok(info)
    }

    pub(super) fn func(&self, name: &str) -> Result<u32, String> {
        self.exports
            .get(name)
            .copied()
            .ok_or_else(|| format!("LLVM core Wasm module is missing required export `{name}`"))
    }
}

struct Definition {
    ty: u32,
    body: Function,
}

pub(super) struct Adapters<'a> {
    pub(super) core: &'a CoreInfo,
    types: Vec<(Vec<ValType>, Vec<ValType>)>,
    functions: Vec<Definition>,
    imports: Vec<(String, String, u32)>,
    redirects: BTreeMap<u32, u32>,
    exports: BTreeMap<String, u32>,
    memory: String,
}

impl<'a> Adapters<'a> {
    pub(super) fn new(core: &'a CoreInfo, memory: String) -> Self {
        Self {
            core,
            types: Vec::new(),
            functions: Vec::new(),
            imports: Vec::new(),
            redirects: BTreeMap::new(),
            exports: BTreeMap::new(),
            memory,
        }
    }

    fn signature(&mut self, params: Vec<ValType>, results: Vec<ValType>) -> u32 {
        let sig = (params, results);
        let idx = self
            .types
            .iter()
            .position(|old| *old == sig)
            .unwrap_or_else(|| {
                self.types.push(sig);
                self.types.len() - 1
            });
        self.core.types + u32::try_from(idx).expect("type index")
    }

    pub(super) fn define(
        &mut self,
        params: Vec<ValType>,
        results: Vec<ValType>,
        body: Function,
    ) -> u32 {
        let ty = self.signature(params, results);
        let idx = self.core.functions + u32::try_from(self.functions.len()).expect("func index");
        self.functions.push(Definition { ty, body });
        idx
    }

    pub(super) fn export(&mut self, name: String, index: u32) {
        self.exports.insert(name, index);
    }

    pub(super) fn import(
        &mut self,
        module: String,
        field: String,
        params: Vec<ValType>,
        results: Vec<ValType>,
        bridge: u32,
    ) {
        let ty = self.signature(params, results);
        let idx = u32::try_from(self.imports.len()).expect("import index");
        self.imports.push((module, field, ty));
        self.redirects.insert(idx, bridge);
    }

    pub(super) fn encode(mut self, bytes: &[u8]) -> Result<Vec<u8>, String> {
        let mut module = Module::new();
        self.parse_core_module(&mut module, Parser::new(0), bytes)
            .map_err(|e| e.to_string())?;
        Ok(module.finish())
    }
}

type Reencoded = Result<(), Error<Infallible>>;

impl Reencode for Adapters<'_> {
    type Error = Infallible;

    fn function_index(&mut self, index: u32) -> Result<u32, Error<Self::Error>> {
        Ok(self.redirects.get(&index).copied().unwrap_or(index))
    }

    fn parse_type_section(
        &mut self,
        types: &mut TypeSection,
        section: wasmparser::TypeSectionReader<'_>,
    ) -> Reencoded {
        utils::parse_type_section(self, types, section)?;
        for (params, results) in &self.types {
            types
                .ty()
                .function(params.iter().copied(), results.iter().copied());
        }
        Ok(())
    }

    fn parse_import_section(
        &mut self,
        imports: &mut ImportSection,
        _: wasmparser::ImportSectionReader<'_>,
    ) -> Reencoded {
        for (module, field, signature) in &self.imports {
            imports.import(module, field, EntityType::Function(*signature));
        }
        Ok(())
    }

    fn parse_function_section(
        &mut self,
        funcs: &mut FunctionSection,
        section: wasmparser::FunctionSectionReader<'_>,
    ) -> Reencoded {
        utils::parse_function_section(self, funcs, section)?;
        for def in &self.functions {
            funcs.function(def.ty);
        }
        Ok(())
    }

    fn parse_code_section(
        &mut self,
        code: &mut CodeSection,
        section: wasmparser::CodeSectionReader<'_>,
    ) -> Reencoded {
        utils::parse_code_section(self, code, section)?;
        for def in &self.functions {
            code.function(&def.body);
        }
        Ok(())
    }

    fn parse_global_section(
        &mut self,
        globals: &mut GlobalSection,
        section: wasmparser::GlobalSectionReader<'_>,
    ) -> Reencoded {
        utils::parse_global_section(self, globals, section)?;
        for _ in 0..2 {
            globals.global(
                GlobalType {
                    val_type: ValType::I32,
                    mutable: true,
                    shared: false,
                },
                &ConstExpr::i32_const(0),
            );
        }
        Ok(())
    }

    fn parse_export_section(
        &mut self,
        exports: &mut ExportSection,
        _: wasmparser::ExportSectionReader<'_>,
    ) -> Reencoded {
        exports.export(&self.memory, ExportKind::Memory, 0);
        for (name, index) in &self.exports {
            exports.export(name, ExportKind::Func, *index);
        }
        Ok(())
    }
}
