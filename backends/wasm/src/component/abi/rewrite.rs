//! Attach canonical ABI functions to the same memory and function table as the Flick program.

use std::{collections::BTreeMap, convert::Infallible};

use wasm_encoder::{
    CodeSection, ConstExpr, EntityType, ExportKind, ExportSection, Function, FunctionSection,
    GlobalSection, GlobalType, ImportSection, Module, TypeSection, ValType,
    reencode::{Error, Reencode, utils},
};
use wasmparser::{ExternalKind, Parser, Payload};

pub(super) struct Core {
    pub functions: u32,
    pub globals: u32,
    pub types: u32,
    pub imports: Vec<(String, String)>,
    pub exports: BTreeMap<String, u32>,
}

impl Core {
    pub fn read(bytes: &[u8]) -> Result<Self, String> {
        let mut core = Self {
            functions: 0,
            globals: 0,
            types: 0,
            imports: Vec::new(),
            exports: BTreeMap::new(),
        };
        for part in Parser::new(0).parse_all(bytes) {
            match part.map_err(|e| e.to_string())? {
                Payload::TypeSection(types) => core.types = types.count(),
                Payload::ImportSection(imports) => {
                    for entry in imports.into_imports() {
                        let entry = entry.map_err(|e| e.to_string())?;
                        if !matches!(entry.ty, wasmparser::TypeRef::Func(_)) {
                            return Err(
                                "unsupported non-function import in generated Flick module".into(),
                            );
                        }
                        core.imports.push((entry.module.into(), entry.name.into()));
                    }
                }
                Payload::FunctionSection(functions) => core.functions = functions.count(),
                Payload::GlobalSection(globals) => core.globals = globals.count(),
                Payload::ExportSection(exports) => {
                    for item in exports {
                        let item = item.map_err(|e| e.to_string())?;
                        if item.kind == ExternalKind::Func {
                            core.exports.insert(item.name.into(), item.index);
                        }
                    }
                }
                _ => {}
            }
        }
        core.functions += u32::try_from(core.imports.len()).map_err(|e| e.to_string())?;
        Ok(core)
    }

    pub fn function(&self, name: &str) -> Result<u32, String> {
        self.exports
            .get(name)
            .copied()
            .ok_or_else(|| format!("missing generated function {name}"))
    }
}

struct Definition {
    ty: u32,
    body: Function,
}

pub(super) struct Adapters<'a> {
    pub core: &'a Core,
    types: Vec<(Vec<ValType>, Vec<ValType>)>,
    functions: Vec<Definition>,
    imports: Vec<(String, String, u32)>,
    redirects: BTreeMap<u32, u32>,
    exports: BTreeMap<String, u32>,
    memory: String,
}

impl<'a> Adapters<'a> {
    pub fn new(core: &'a Core, memory: String) -> Self {
        Self {
            core,
            types: vec![],
            functions: vec![],
            imports: vec![],
            redirects: BTreeMap::new(),
            exports: BTreeMap::new(),
            memory,
        }
    }

    fn signature(&mut self, params: Vec<ValType>, results: Vec<ValType>) -> u32 {
        let sig = (params, results);
        let index = self
            .types
            .iter()
            .position(|old| *old == sig)
            .unwrap_or_else(|| {
                self.types.push(sig);
                self.types.len() - 1
            });
        self.core.types + u32::try_from(index).expect("adapter type count")
    }

    pub fn next_function(&self) -> u32 {
        self.core.functions + u32::try_from(self.functions.len()).expect("adapter function count")
    }

    pub fn define(&mut self, params: Vec<ValType>, results: Vec<ValType>, body: Function) -> u32 {
        let ty = self.signature(params, results);
        let index = self.next_function();
        self.functions.push(Definition { ty, body });
        index
    }

    pub fn export(&mut self, name: String, index: u32) {
        self.exports.insert(name, index);
    }

    pub fn import(
        &mut self,
        module: String,
        field: String,
        params: Vec<ValType>,
        results: Vec<ValType>,
        bridge: u32,
    ) {
        let ty = self.signature(params, results);
        let index = u32::try_from(self.imports.len()).expect("core import count");
        self.imports.push((module, field, ty));
        self.redirects.insert(index, bridge);
    }

    pub fn encode(mut self, bytes: &[u8]) -> Result<Vec<u8>, String> {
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
        for definition in &self.functions {
            funcs.function(definition.ty);
        }
        Ok(())
    }

    fn parse_code_section(
        &mut self,
        code: &mut CodeSection,
        section: wasmparser::CodeSectionReader<'_>,
    ) -> Reencoded {
        utils::parse_code_section(self, code, section)?;
        for definition in &self.functions {
            code.function(&definition.body);
        }
        Ok(())
    }

    fn parse_global_section(
        &mut self,
        globals: &mut GlobalSection,
        section: wasmparser::GlobalSectionReader<'_>,
    ) -> Reencoded {
        utils::parse_global_section(self, globals, section)?;
        // The oldest allocation of the active synchronous export or its argument lowering.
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
