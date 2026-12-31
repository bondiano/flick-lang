//! What a WebAssembly file says about the memory its code uses around a call:
//! the stack of a linked module, and the canonical adapters of a component.

use wasmparser::{
    BinaryReaderError, CanonicalFunction, CanonicalOption, ComponentAlias, ComponentExternalKind,
    ComponentTypeRef, ExternalKind, GlobalSectionReader, Operator, Parser, Payload, ValType,
};

use super::super::{Basis, Figure, Quantity};
use super::exact;

/// The functions of a component by index, as its aliases and imports name
/// them. A function made in between has no name.
#[derive(Default)]
struct Names<'a> {
    core: Vec<&'a str>,
    typed: Vec<&'a str>,
}

/// The figures of `bytes`, and none when they cannot be read. A `linked`
/// module comes from a linker, whose first global is the stack pointer.
pub(super) fn figures(bytes: &[u8], linked: bool) -> Vec<Figure> {
    read(bytes, linked).unwrap_or_default()
}

fn read(bytes: &[u8], linked: bool) -> Result<Vec<Figure>, BinaryReaderError> {
    let mut stack = None;
    let mut adapters = Vec::new();
    // the component that is read, inside the ones around it
    let mut open: Vec<Names<'_>> = Vec::new();
    for payload in Parser::new(0).parse_all(bytes) {
        let payload = payload?;
        match &payload {
            Payload::Version { .. } => open.push(Names::default()),
            Payload::End(_) => {
                open.pop();
            }
            Payload::GlobalSection(globals) if linked && stack.is_none() => {
                stack = first_address(globals)?;
            }
            _ => {}
        }
        let Some(names) = open.last_mut() else {
            continue;
        };
        match payload {
            Payload::ComponentImportSection(imports) => {
                for import in imports {
                    let import = import?;
                    if matches!(import.ty, ComponentTypeRef::Func(_)) {
                        names.typed.push(import.name.name);
                    }
                }
            }
            Payload::ComponentAliasSection(aliases) => {
                for alias in aliases {
                    match alias? {
                        ComponentAlias::InstanceExport {
                            kind: ComponentExternalKind::Func,
                            name,
                            ..
                        } => names.typed.push(name),
                        ComponentAlias::CoreInstanceExport {
                            kind: ExternalKind::Func,
                            name,
                            ..
                        } => names.core.push(name),
                        _ => {}
                    }
                }
            }
            Payload::ComponentExportSection(exports) => {
                for export in exports {
                    let export = export?;
                    if export.kind == ComponentExternalKind::Func {
                        names.typed.push(export.name.name);
                    }
                }
            }
            Payload::ComponentCanonicalSection(functions) => {
                for function in functions {
                    adapters.extend(names.adapter(function?));
                }
            }
            _ => {}
        }
    }
    let stack = stack.map(|bytes| {
        let source = "below the first stack pointer; a deeper call traps";
        exact("stack", Quantity::GuestMemory, bytes, source)
    });
    Ok(stack.into_iter().chain(adapters).collect())
}

/// The first global, when it is an address that changes.
fn first_address(globals: &GlobalSectionReader<'_>) -> Result<Option<u64>, BinaryReaderError> {
    let Some(first) = globals.clone().into_iter().next().transpose()? else {
        return Ok(None);
    };
    let start = first.init_expr.get_operators_reader().read()?;
    Ok(match start {
        Operator::I32Const { value }
            if first.ty.mutable && first.ty.content_type == ValType::I32 =>
        {
            u64::try_from(value).ok()
        }
        _ => None,
    })
}

impl Names<'_> {
    /// The adapter `function` is, when it is one around an export or an import.
    fn adapter(&mut self, function: CanonicalFunction) -> Option<Figure> {
        match function {
            CanonicalFunction::Lift {
                core_func_index,
                options,
                ..
            } => {
                let name = named(&self.core, core_func_index);
                self.typed.push("");
                Some(cost(format!("adapter of `{name}`"), &options))
            }
            CanonicalFunction::Lower {
                func_index,
                options,
            } => {
                let name = named(&self.typed, func_index);
                self.core.push("");
                Some(cost(format!("adapter to `{name}`"), &options))
            }
            _ => {
                self.core.push("");
                None
            }
        }
    }
}

/// The name of the function `index`, as the WIT says it when the linker had to
/// spell it `cm32p2|interface|function`.
fn named(names: &[&str], index: u32) -> String {
    let name = usize::try_from(index).ok().and_then(|at| names.get(at));
    let name = name.filter(|name| !name.is_empty()).map_or("?", |it| it);
    let parts = name
        .strip_prefix("cm32p2|")
        .and_then(|it| it.split_once('|'));
    match parts {
        Some(("", function)) => function.into(),
        Some((interface, function)) => format!("{interface}#{function}"),
        None => name.into(),
    }
}

/// What one call through an adapter with `options` takes of the memory.
fn cost(name: String, options: &[CanonicalOption]) -> Figure {
    let uses: Vec<_> = (options.iter())
        .filter_map(|option| match option {
            CanonicalOption::Memory(_) => Some("`memory`"),
            CanonicalOption::Realloc(_) => Some("`realloc`"),
            CanonicalOption::PostReturn(_) => Some("`post-return`"),
            _ => None,
        })
        .collect();
    let through = |it: &CanonicalOption| {
        matches!(it, CanonicalOption::Memory(_) | CanonicalOption::Realloc(_))
    };
    let (bytes, basis, source) = if !options.iter().any(through) {
        let source = "the component copies nothing into the memory".to_owned();
        (Some(0), Basis::Exact, source)
    } else {
        let source = format!(
            "as much as the values of the call need: {}",
            uses.join(", ")
        );
        (None, Basis::Unknown, source)
    };
    Figure {
        name,
        of: Quantity::GuestMemory,
        bytes,
        basis,
        source,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn told(wat: &str, linked: bool) -> Vec<String> {
        let bytes = wat::parse_str(wat).expect("a module or a component");
        let figures = figures(&bytes, linked).into_iter();
        figures
            .map(|it| format!("{} {:?} {}", it.name, it.bytes, it.source))
            .collect()
    }

    #[test]
    fn the_stack_of_a_linked_module_ends_at_its_first_stack_pointer() {
        let module = "(module (global (mut i32) (i32.const 65536)) (global i32 (i32.const 7)))";
        assert_eq!(
            told(module, true),
            ["stack Some(65536) below the first stack pointer; a deeper call traps"]
        );
        // another compiler has other globals
        assert!(told(module, false).is_empty());
        assert!(told("(module (global i32 (i32.const 7)))", true).is_empty());
        assert!(told("(module)", true).is_empty());
        assert!(figures(b"\0asm\x01\0\0\0\x06\xff", true).is_empty());
    }

    #[test]
    fn an_adapter_says_whether_a_call_goes_through_the_memory() {
        let component = r#"(component
          (import "host:log/api" (instance $api
            (export "write" (func (param "text" string)))))
          (import "tick" (func $tick (result u32)))
          (alias export $api "write" (func $write))
          (core module $libc
            (memory (export "memory") 1)
            (func (export "realloc") (param i32 i32 i32 i32) (result i32) unreachable))
          (core instance $libc (instantiate $libc))
          (core func $write (canon lower (func $write) (memory $libc "memory")))
          (core func $tick (canon lower (func $tick)))
          (core module $app
            (func (export "cm32p2||plus") (param i32) (result i32) local.get 0)
            (func (export "cm32p2|app:api/text|same") (param i32 i32) (result i32) unreachable)
            (func (export "after") (param i32)))
          (core instance $app (instantiate $app))
          (func $plus (param "n" s32) (result s32) (canon lift (core func $app "cm32p2||plus")
            (post-return (func $app "after"))))
          (func $same (param "text" string) (result string)
            (canon lift (core func $app "cm32p2|app:api/text|same") (memory $libc "memory")
              (realloc (func $libc "realloc")) (post-return (func $app "after"))))
          (export "plus" (func $plus))
          (export "same" (func $same)))"#;
        let mut told = told(component, true);
        told.sort();
        assert_eq!(
            told,
            [
                "adapter of `app:api/text#same` None as much as the values of the call need: `memory`, `realloc`, `post-return`",
                "adapter of `plus` Some(0) the component copies nothing into the memory",
                "adapter to `tick` Some(0) the component copies nothing into the memory",
                "adapter to `write` None as much as the values of the call need: `memory`",
            ]
        );
    }
}
