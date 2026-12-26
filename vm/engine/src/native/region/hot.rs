//! Hot intrinsics: an intrinsic of a VM plugin over `Int`s and records of
//! them as a core wasm module, whose functions a native region takes in as
//! its own and calls instead of crossing into the component. A record
//! argument is as many `i32` parameters as it has fields, in the order of
//! their labels. Such a module may define types,
//! functions and exports only: with no memory, table, global or import, its
//! code can compute and nothing else. Each call gets a budget, charged at
//! every function entry and loop header, so it cannot hang the region: an
//! exhausted budget traps, and the Engine replays the call on the component.

#![cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]

use std::convert::Infallible;
use std::sync::Arc;

use wasm_encoder::reencode::{Error as ReencodeError, Reencode};
use wasm_encoder::{BlockType, CodeSection, Function, FunctionSection, Instruction, TypeSection};
use wasmparser::{ExternalKind, FunctionBody, Operator, Parser, Payload, ValType, Validator};

#[cfg(feature = "vm-plugins")]
use super::emit_calls::FnEmitter;
#[cfg(feature = "vm-plugins")]
use super::emit_ops_arith::emit_box_i32;
#[cfg(feature = "vm-plugins")]
use super::heap::emit::emit_field_of;
#[cfg(feature = "vm-plugins")]
use super::layout::{BAILOUT_GUARD, TAG_INT};

/// The hot intrinsics of a run: `(plugin, intrinsic, function)`.
pub type HotSet = [(String, String, Arc<HotFunction>)];

/// A hot intrinsic in a region module.
pub(crate) struct HotCall {
    #[cfg_attr(
        not(feature = "vm-plugins"),
        allow(dead_code, reason = "a build without VM plugins links none")
    )]
    pub(crate) plugin: String,
    #[cfg_attr(
        not(feature = "vm-plugins"),
        allow(dead_code, reason = "a build without VM plugins links none")
    )]
    pub(crate) name: String,
    pub(crate) function: Arc<HotFunction>,
    /// Its first type and its first function in the module.
    pub(crate) bases: (u32, u32),
    /// The global with the budget of the call.
    pub(crate) budget: u32,
}

/// What one call of a hot intrinsic may spend, as many function entries
/// and loop iterations as a component call has fuel.
#[cfg(feature = "vm-plugins")]
const BUDGET: i64 = 1_000_000_000;

/// An argument of a hot intrinsic: an `Int`, or a record of `Int`s whose
/// fields, in the order of these labels, are as many `i32` parameters.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HotParam {
    Int,
    Record(Vec<String>),
}

impl HotParam {
    /// How many `i32` parameters the argument is.
    #[must_use]
    pub const fn width(&self) -> usize {
        match self {
            Self::Int => 1,
            Self::Record(labels) => labels.len(),
        }
    }
}

/// A validated module and the function computing the intrinsic.
#[derive(Debug, Clone)]
pub struct HotFunction {
    module: Vec<u8>,
    /// How many types the module defines and the type of each function.
    types: u32,
    functions: Vec<u32>,
    #[cfg_attr(
        not(feature = "vm-plugins"),
        allow(dead_code, reason = "a build without VM plugins links none")
    )]
    export: u32,
    #[cfg_attr(
        not(feature = "vm-plugins"),
        allow(dead_code, reason = "a build without VM plugins links none")
    )]
    pub arity: usize,
    pub params: Vec<HotParam>,
}

impl HotFunction {
    /// Validates `module`, whose export `name` takes the `i32` values of
    /// `params` and returns one.
    #[cfg_attr(
        not(feature = "vm-plugins"),
        allow(dead_code, reason = "only VM plugins ship hot intrinsics")
    )]
    pub fn validate(module: Vec<u8>, name: &str, params: Vec<HotParam>) -> Result<Self, String> {
        let width: usize = params.iter().map(HotParam::width).sum();
        Validator::new()
            .validate_all(&module)
            .map_err(|e| e.to_string())?;
        let mut signatures = Vec::new();
        let mut functions = Vec::new();
        let mut export = None;
        for payload in Parser::new(0).parse_all(&module) {
            match payload.map_err(|e| e.to_string())? {
                Payload::TypeSection(reader) => {
                    for ty in reader.into_iter_err_on_gc_types() {
                        let ty = ty.map_err(|e| e.to_string())?;
                        signatures.push((ty.params().to_vec(), ty.results().to_vec()));
                    }
                }
                Payload::FunctionSection(reader) => {
                    for ty in reader {
                        functions.push(ty.map_err(|e| e.to_string())?);
                    }
                }
                Payload::ExportSection(reader) => {
                    for item in reader {
                        let item = item.map_err(|e| e.to_string())?;
                        if item.name == name && item.kind == ExternalKind::Func {
                            export = Some(item.index);
                        }
                    }
                }
                Payload::Version { .. }
                | Payload::CodeSectionStart { .. }
                | Payload::CodeSectionEntry(_)
                | Payload::CustomSection(_)
                | Payload::End(_) => {}
                _ => {
                    return Err(
                        "the module may define types, functions and exports only".to_owned()
                    );
                }
            }
        }
        let export = export.ok_or_else(|| format!("the module exports no function `{name}`"))?;
        let ty = functions
            .get(export as usize)
            .and_then(|&ty| signatures.get(ty as usize))
            .ok_or("an export of an unknown function")?;
        if ty.0 != vec![ValType::I32; width] || ty.1 != [ValType::I32] {
            return Err(format!(
                "`{name}` must take {width} i32 values and return one i32"
            ));
        }
        Ok(Self {
            module,
            types: u32::try_from(signatures.len()).map_err(|e| e.to_string())?,
            functions,
            export,
            arity: params.len(),
            params,
        })
    }

    /// The types and functions [`Self::splice`] adds.
    pub(crate) fn counts(&self) -> (u32, u32) {
        let functions = u32::try_from(self.functions.len()).expect("a validated module");
        (self.types, functions)
    }

    /// Where the intrinsic's function lands when the module's functions
    /// start at `function_base`.
    #[cfg_attr(
        not(feature = "vm-plugins"),
        allow(dead_code, reason = "a build without VM plugins links none")
    )]
    pub(crate) const fn entry(&self, function_base: u32) -> u32 {
        function_base + self.export
    }

    /// Adds the module's types and functions to a region's sections, after
    /// `type_base` types and `function_base` functions, charging each call
    /// to the region's global `budget`.
    pub(crate) fn splice(
        &self,
        types: &mut TypeSection,
        functions: &mut FunctionSection,
        code: &mut CodeSection,
        bases: (u32, u32),
        budget: u32,
    ) {
        let mut shift = Shift {
            types: bases.0,
            functions: bases.1,
            budget,
        };
        for &ty in &self.functions {
            functions.function(bases.0 + ty);
        }
        for payload in Parser::new(0).parse_all(&self.module) {
            let result = match payload.expect("a validated module") {
                Payload::TypeSection(reader) => shift.parse_type_section(types, reader),
                Payload::CodeSectionEntry(body) => shift.parse_function_body(code, body),
                _ => Ok(()),
            };
            result.expect("a validated module re-encodes");
        }
    }
}

/// Renumbers a module's types and functions into a region's, and charges
/// the budget at each function entry and loop header.
struct Shift {
    types: u32,
    functions: u32,
    budget: u32,
}

impl Shift {
    fn charge(&self, f: &mut Function) {
        f.instruction(&Instruction::GlobalGet(self.budget));
        f.instruction(&Instruction::I64Const(1));
        f.instruction(&Instruction::I64Sub);
        f.instruction(&Instruction::GlobalSet(self.budget));
        f.instruction(&Instruction::GlobalGet(self.budget));
        f.instruction(&Instruction::I64Const(0));
        f.instruction(&Instruction::I64LtS);
        f.instruction(&Instruction::If(BlockType::Empty));
        f.instruction(&Instruction::Unreachable);
        f.instruction(&Instruction::End);
    }
}

impl Reencode for Shift {
    type Error = Infallible;

    fn type_index(&mut self, ty: u32) -> Result<u32, ReencodeError<Infallible>> {
        Ok(self.types + ty)
    }

    fn function_index(&mut self, func: u32) -> Result<u32, ReencodeError<Infallible>> {
        Ok(self.functions + func)
    }

    fn parse_function_body(
        &mut self,
        code: &mut CodeSection,
        body: FunctionBody<'_>,
    ) -> Result<(), ReencodeError<Infallible>> {
        let mut f = self.new_function_with_parsed_locals(&body)?;
        self.charge(&mut f);
        let mut reader = body.get_operators_reader()?;
        while !reader.eof() {
            let op = reader.read()?;
            let header = matches!(op, Operator::Loop { .. });
            f.instruction(&self.instruction(op)?);
            if header {
                self.charge(&mut f);
            }
        }
        code.function(&f);
        Ok(())
    }
}

/// A call of a hot intrinsic on `Int` arguments and records of them, each
/// record as its fields in the order of their labels; another value bails
/// out to the Engine, which calls the component.
#[cfg(feature = "vm-plugins")]
pub(crate) fn emit_call(
    em: &mut FnEmitter<'_, '_>,
    dst: usize,
    plugin: &str,
    name: &str,
    args: &[usize],
) {
    let mut hot = em.ctx.hot.iter();
    let Some(call) = hot.find(|hot| hot.plugin == plugin && hot.name == name) else {
        em.emit_bail(BAILOUT_GUARD);
        return;
    };
    let (function, budget) = (Arc::clone(&call.function), call.budget);
    let index = function.entry(call.bases.1);
    em.f.instruction(&Instruction::I64Const(BUDGET));
    em.f.instruction(&Instruction::GlobalSet(budget));
    for (param, &arg) in function.params.iter().zip(args) {
        let slot = em.slot(arg);
        match param {
            HotParam::Int => {
                em.f.instruction(&Instruction::LocalGet(slot));
                emit_int_arg(em);
            }
            HotParam::Record(labels) => {
                for label in labels {
                    emit_field_of(em, slot, label);
                    emit_int_arg(em);
                }
                em.drop_value(slot);
            }
        }
    }
    em.f.instruction(&Instruction::Call(index));
    emit_box_i32(em);
    let dst = em.slot(dst);
    em.f.instruction(&Instruction::LocalSet(dst));
}

/// Leaves the `i32` of the `Int` on the stack, bailing out on another value.
#[cfg(feature = "vm-plugins")]
fn emit_int_arg(em: &mut FnEmitter<'_, '_>) {
    em.f.instruction(&Instruction::LocalTee(em.s_i64_2));
    em.f.instruction(&Instruction::I64Const(46));
    em.f.instruction(&Instruction::I64ShrU);
    em.f.instruction(&Instruction::I64Const(((0x3FFF << 4) | TAG_INT) as i64));
    em.f.instruction(&Instruction::I64Ne);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
    em.f.instruction(&Instruction::LocalGet(em.s_i64_2));
    em.f.instruction(&Instruction::I32WrapI64);
}

#[cfg(test)]
mod tests {
    use wasm_encoder::{
        ConstExpr, ExportKind, ExportSection, GlobalSection, GlobalType, MemorySection, MemoryType,
        Module, ValType as EncodedType,
    };
    use wasmtime::{Engine, Instance, Store};

    use super::*;

    /// A module of one exported `(i32) -> i32` function, with a memory if
    /// asked for.
    fn module(body: &[Instruction<'_>], memory: bool) -> Vec<u8> {
        let mut types = TypeSection::new();
        types.ty().function([EncodedType::I32], [EncodedType::I32]);
        let mut functions = FunctionSection::new();
        functions.function(0);
        let mut exports = ExportSection::new();
        exports.export("f", ExportKind::Func, 0);
        let mut code = CodeSection::new();
        let mut f = Function::new([]);
        for instruction in body {
            f.instruction(instruction);
        }
        code.function(&f);
        let mut module = Module::new();
        module.section(&types).section(&functions);
        if memory {
            let mut memories = MemorySection::new();
            memories.memory(MemoryType {
                minimum: 1,
                maximum: None,
                memory64: false,
                shared: false,
                page_size_log2: None,
            });
            module.section(&memories);
        }
        module.section(&exports).section(&code);
        module.finish()
    }

    /// Calls `f` of a hot module spliced into a module of its own, whose
    /// budget global starts at `budget`.
    fn call_spliced(hot: &HotFunction, budget: i64, arg: i32) -> wasmtime::Result<i32> {
        let (mut types, mut functions, mut code) = (
            TypeSection::new(),
            FunctionSection::new(),
            CodeSection::new(),
        );
        hot.splice(&mut types, &mut functions, &mut code, (0, 0), 0);
        let mut globals = GlobalSection::new();
        let ty = GlobalType {
            val_type: EncodedType::I64,
            mutable: true,
            shared: false,
        };
        globals.global(ty, &ConstExpr::i64_const(budget));
        let mut exports = ExportSection::new();
        exports.export("f", ExportKind::Func, hot.entry(0));
        let mut module = Module::new();
        module
            .section(&types)
            .section(&functions)
            .section(&globals)
            .section(&exports)
            .section(&code);
        let engine = Engine::default();
        let module = wasmtime::Module::new(&engine, module.finish())?;
        let mut store = Store::new(&engine, ());
        let instance = Instance::new(&mut store, &module, &[])?;
        let f = instance.get_typed_func::<i32, i32>(&mut store, "f")?;
        f.call(&mut store, arg)
    }

    #[test]
    fn a_module_with_a_memory_is_refused() {
        let bytes = module(&[Instruction::LocalGet(0), Instruction::End], true);
        let refused = HotFunction::validate(bytes, "f", vec![HotParam::Int]).expect_err("a memory");
        assert!(
            refused.contains("types, functions and exports only"),
            "{refused}"
        );
    }

    #[test]
    fn a_spliced_function_computes_within_its_budget() {
        let double = [
            Instruction::LocalGet(0),
            Instruction::I32Const(2),
            Instruction::I32Mul,
            Instruction::End,
        ];
        let hot =
            HotFunction::validate(module(&double, false), "f", vec![HotParam::Int]).expect("valid");
        assert_eq!(call_spliced(&hot, 10, 21).expect("computes"), 42);
    }

    #[test]
    fn a_record_argument_is_as_many_i32_values_as_it_has_fields() {
        let first = [Instruction::LocalGet(0), Instruction::End];
        let one = module(&first, false);
        let record = HotParam::Record(vec!["a".to_owned(), "b".to_owned()]);
        let refused = HotFunction::validate(one, "f", vec![record]).expect_err("one i32");
        assert!(refused.contains("must take 2 i32 values"), "{refused}");
        let single = HotParam::Record(vec!["a".to_owned()]);
        let hot = HotFunction::validate(module(&first, false), "f", vec![single]).expect("valid");
        assert_eq!(hot.arity, 1);
    }

    #[test]
    fn a_looping_function_traps_when_its_budget_runs_out() {
        let spin = [
            Instruction::Loop(BlockType::Empty),
            Instruction::Br(0),
            Instruction::End,
            Instruction::LocalGet(0),
            Instruction::End,
        ];
        let hot =
            HotFunction::validate(module(&spin, false), "f", vec![HotParam::Int]).expect("valid");
        assert!(
            call_spliced(&hot, 1_000, 1).is_err(),
            "the budget stops the loop"
        );
    }
}
