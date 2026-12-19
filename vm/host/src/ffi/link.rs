//! Load-time library and symbol resolution (`dlopen`/`dlsym` on Unix,
//! `LoadLibraryExW`/`GetProcAddress` on Windows) and capability gating for native C FFI.

#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
use std::collections::BTreeMap;
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
use std::env;
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
use std::path::{Path, PathBuf};
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
use std::sync::Arc;

#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
use flick_core::ir::AdapterArg;
use flick_core::ir::memory::{Block, Exit, ForeignCallSpec, Instruction, Operation, Program};
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
use flick_core::ir::memory::{CCallAbi, CFinalizer, CPointerRepr, CType};

#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
use super::cif::build_cif_for_abi;
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
use super::raw::{LoadedLibrary, RawFinalizer};
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
use super::{FfiCallKey, LinkedCall, LinkedFfiInner};
use super::{FfiLinkError, FfiLinkErrorKind, LinkedFfi};
use flick_vm_core::sandbox::{Capability, CapabilitySet};

fn collect_native_specs<'a>(block: &'a Block, out: &mut Vec<&'a ForeignCallSpec>) {
    for inst in &block.instructions {
        if let Instruction::Let {
            value: Operation::ForeignCall { spec, .. },
            ..
        } = inst
            && spec.native_abi.is_some()
        {
            out.push(spec.as_ref());
        }
    }
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        collect_native_specs(then_, out);
        collect_native_specs(else_, out);
    }
}

#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
fn collect_finalizers<'a>(ty: &'a CType, out: &mut Vec<&'a CFinalizer>) {
    match ty {
        CType::OpaqueHandle {
            finalizer: Some(fin),
            ..
        } => out.push(fin),
        CType::Nullable(inner) => collect_finalizers(inner, out),
        CType::Struct { fields, .. } => {
            for field in fields {
                collect_finalizers(field, out);
            }
        }
        CType::FuncRef { params, ret, .. } => {
            for param in params {
                collect_finalizers(param, out);
            }
            collect_finalizers(ret, out);
        }
        _ => {}
    }
}

#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
/// The file a relative library specifier names: the path itself, then with the
/// platform's extension, then also with its prefix, so `./geom` finds
/// `libgeom.so`, `libgeom.dylib` or `geom.dll`. Rebuilding the path from its
/// components gives it native separators, which `LoadLibraryExW` requires.
fn resolve_library_path(specifier: &str, source_dir: Option<&str>) -> PathBuf {
    let raw: PathBuf = if specifier.starts_with("./") || specifier.starts_with("../") {
        match source_dir {
            Some(dir) => Path::new(dir).join(specifier),
            None => PathBuf::from(specifier),
        }
        .components()
        .collect()
    } else {
        return PathBuf::new();
    };
    if raw.exists() || raw.extension().is_some() {
        return raw;
    }
    let with_ext = raw.with_extension(env::consts::DLL_EXTENSION);
    if with_ext.exists() {
        return with_ext;
    }
    if let Some(name) = raw.file_name().and_then(|name| name.to_str()) {
        let prefixed = raw.with_file_name(format!(
            "{}{name}.{}",
            env::consts::DLL_PREFIX,
            env::consts::DLL_EXTENSION
        ));
        if prefixed.exists() {
            return prefixed;
        }
    }
    raw
}

/// The parameters named by the adapter words `word` of a binding: each must
/// name a parameter of the C type `kind` describes, once.
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
fn word_params(
    spec: &ForeignCallSpec,
    abi: &CCallAbi,
    word: &str,
    (fits, kind): (fn(&CType) -> bool, &str),
) -> Result<Vec<usize>, String> {
    let mut out = Vec::new();
    for found in spec.adapter.words_named(word) {
        let [AdapterArg::Int(raw)] = found.args.as_slice() else {
            return Err(format!("`{word}` takes `<param>`"));
        };
        let idx = usize::try_from(*raw).unwrap_or(usize::MAX);
        if !abi.params.get(idx).is_some_and(fits) {
            return Err(format!("`{word} {raw}` names no {kind} parameter"));
        }
        if out.contains(&idx) {
            return Err(format!("`{word} {raw}` names parameter {raw} twice"));
        }
        out.push(idx);
    }
    Ok(out)
}

/// The parameters a binding passes by pointer, `(index, mutable)`: each
/// `pointer i` and `pointer mut i` must name a `@c "struct"` parameter once,
/// and a `pointer mut` struct, at most one, is also the binding's result.
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
fn pointer_params(spec: &ForeignCallSpec, abi: &CCallAbi) -> Result<Vec<(usize, bool)>, String> {
    let mut out: Vec<(usize, bool)> = Vec::new();
    for word in spec.adapter.words_named("pointer") {
        let (mutable, raw, name) = match word.args.as_slice() {
            [AdapterArg::Int(raw)] => (false, raw, "pointer"),
            [AdapterArg::Word(kw), AdapterArg::Int(raw)] if kw == "mut" => {
                (true, raw, "pointer mut")
            }
            _ => return Err("`pointer` takes `<param>` or `mut <param>`".to_owned()),
        };
        let idx = usize::try_from(*raw).unwrap_or(usize::MAX);
        let Some(ty @ CType::Struct { .. }) = abi.params.get(idx) else {
            return Err(format!("`{name} {raw}` names no `@c \"struct\"` parameter"));
        };
        if mutable && abi.ret != *ty {
            return Err(format!(
                "`pointer mut {raw}` returns the changed struct, so the result must be parameter {raw}'s type"
            ));
        }
        if mutable && out.iter().any(|&(_, other)| other) {
            return Err("only one parameter can be `pointer mut`".to_owned());
        }
        if out.iter().any(|&(other, _)| other == idx) {
            return Err(format!("parameter {raw} is passed by pointer twice"));
        }
        out.push((idx, mutable));
    }
    Ok(out)
}

#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
type WordParams = (Vec<(usize, bool)>, Vec<usize>, Vec<usize>);

/// The parameters a binding passes by pointer (`pointer [mut] i`), and the
/// `FuncRef` parameters C keeps after the call (`keep i`) or no longer calls
/// (`release i`); no parameter is both kept and released.
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
fn adapter_params(spec: &ForeignCallSpec, abi: &CCallAbi) -> Result<WordParams, String> {
    let callbacks = (
        (|ty: &CType| matches!(ty, CType::FuncRef { .. })) as fn(&CType) -> bool,
        "`FuncRef`",
    );
    let pointers = pointer_params(spec, abi)?;
    let keeps = word_params(spec, abi, "keep", callbacks)?;
    let releases = word_params(spec, abi, "release", callbacks)?;
    if let Some(both) = keeps.iter().find(|idx| releases.contains(idx)) {
        return Err(format!("parameter {both} is both kept and released"));
    }
    Ok((pointers, keeps, releases))
}

/// The C signature libffi calls: a parameter passed by pointer is a `void *`,
/// and the C function of a `pointer mut` binding returns `void`.
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
fn call_abi(abi: &CCallAbi, pointers: &[(usize, bool)]) -> CCallAbi {
    let mut out = abi.clone();
    for &(idx, mutable) in pointers {
        if mutable {
            out.ret = CType::Void;
        }
        if let CType::Struct {
            type_module,
            type_name,
            ..
        } = &abi.params[idx]
        {
            out.params[idx] = CType::Pointer {
                type_module: type_module.clone(),
                type_name: type_name.clone(),
                repr: CPointerRepr::Opaque,
            };
        }
    }
    out
}

fn binding_label(spec: &ForeignCallSpec) -> String {
    let item_name = spec
        .native_abi
        .as_ref()
        .map_or(spec.name.as_str(), |abi| abi.flick_name.as_str());
    if spec.module.is_empty() {
        item_name.to_owned()
    } else {
        format!("{}.{item_name}", spec.module)
    }
}

#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
pub(super) fn call_key(spec: &ForeignCallSpec, abi: &CCallAbi) -> FfiCallKey {
    let flick_name = if abi.flick_name.is_empty() {
        spec.name.clone()
    } else {
        abi.flick_name.clone()
    };
    FfiCallKey {
        module: spec.module.clone(),
        name: flick_name,
        library: abi.library.clone(),
        symbol: abi.symbol.clone(),
    }
}

/// Links every native C `Operation::ForeignCall` in `program` at load time.
pub fn link_program(
    program: &Program,
    capabilities: CapabilitySet,
) -> Result<LinkedFfi, FfiLinkError> {
    crate::install();
    let mut specs = Vec::new();
    for func in program.functions.values() {
        collect_native_specs(&func.body, &mut specs);
    }
    link_specs(specs, capabilities)
}

/// Links a slice/iterator of [`ForeignCallSpec`]s at load time:
///
/// 1. Enforces [`Capability::Ffi`] before touching `dlopen`.
/// 2. Rejects native C bindings on non-`ffi` / `wasm32` builds.
/// 3. Opens every referenced C shared library and resolves every C function and
///    `@c from` finalizer symbol, pre-validating each `libffi` call descriptor.
#[expect(
    clippy::too_many_lines,
    reason = "validates Ffi capability, target support, finalizer resolution, and symbol/CIF resolution"
)]
pub fn link_specs<'a>(
    specs: impl IntoIterator<Item = &'a ForeignCallSpec>,
    capabilities: CapabilitySet,
) -> Result<LinkedFfi, FfiLinkError> {
    crate::install();
    let specs: Vec<&'a ForeignCallSpec> = specs
        .into_iter()
        .filter(|s| s.native_abi.is_some())
        .collect();
    if specs.is_empty() {
        return Ok(LinkedFfi::empty());
    }

    let first = specs[0];
    if !capabilities.contains(Capability::Ffi) {
        return Err(FfiLinkError {
            binding: binding_label(first),
            decl_span: first.decl_span,
            kind: FfiLinkErrorKind::CapabilityDenied,
        });
    }

    #[cfg(not(all(feature = "ffi", not(target_arch = "wasm32"))))]
    {
        Err(FfiLinkError {
            binding: binding_label(first),
            decl_span: first.decl_span,
            kind: FfiLinkErrorKind::UnsupportedTarget,
        })
    }

    #[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
    {
        let mut loaded_libs: BTreeMap<(Option<String>, String), LoadedLibrary> = BTreeMap::new();
        let mut calls: BTreeMap<FfiCallKey, LinkedCall> = BTreeMap::new();

        for spec in specs {
            let Some(abi) = spec.native_abi.as_ref() else {
                continue;
            };
            let key = call_key(spec, abi);
            if calls.contains_key(&key) {
                continue;
            }
            let binding = binding_label(spec);
            let span = spec.decl_span;

            let open_lib = |loaded: &mut BTreeMap<(Option<String>, String), LoadedLibrary>,
                            lib_spec: &str,
                            dir: Option<&str>|
             -> Result<LoadedLibrary, FfiLinkError> {
                let cache_key = (dir.map(str::to_owned), lib_spec.to_owned());
                if let Some(existing) = loaded.get(&cache_key) {
                    return Ok(existing.clone());
                }
                let resolved_path = resolve_library_path(lib_spec, dir);
                let lib = LoadedLibrary::open(&resolved_path, lib_spec).map_err(|cause| {
                    FfiLinkError {
                        binding: binding.clone(),
                        decl_span: span,
                        kind: FfiLinkErrorKind::MissingLibrary {
                            library: lib_spec.to_owned(),
                            symbol: abi.symbol.clone(),
                            cause,
                        },
                    }
                })?;
                loaded.insert(cache_key, lib.clone());
                Ok(lib)
            };

            let lib = open_lib(&mut loaded_libs, &abi.library, spec.source_dir.as_deref())?;
            let func_addr = lib
                .resolve_symbol(&abi.symbol)
                .map_err(|cause| FfiLinkError {
                    binding: binding.clone(),
                    decl_span: span,
                    kind: FfiLinkErrorKind::MissingSymbol {
                        library: abi.library.clone(),
                        symbol: abi.symbol.clone(),
                        cause,
                    },
                })?;

            let invalid = |cause| FfiLinkError {
                binding: binding.clone(),
                decl_span: span,
                kind: FfiLinkErrorKind::InvalidAbi {
                    symbol: abi.symbol.clone(),
                    cause,
                },
            };
            let (pointers, keeps, releases) = adapter_params(spec, abi).map_err(invalid)?;
            let call_abi = call_abi(abi, &pointers);
            build_cif_for_abi(&call_abi).map_err(invalid)?;

            let mut fin_specs = Vec::new();
            for p in &abi.params {
                collect_finalizers(p, &mut fin_specs);
            }
            collect_finalizers(&abi.ret, &mut fin_specs);

            let mut finalizers: BTreeMap<(String, String), RawFinalizer> = BTreeMap::new();
            for fin in fin_specs {
                let fin_key = (fin.library.clone(), fin.symbol.clone());
                if finalizers.contains_key(&fin_key) {
                    continue;
                }
                let fin_lib = open_lib(&mut loaded_libs, &fin.library, fin.source_dir.as_deref())?;
                let raw_fin =
                    fin_lib
                        .resolve_finalizer(&fin.symbol)
                        .map_err(|cause| FfiLinkError {
                            binding: binding.clone(),
                            decl_span: span,
                            kind: FfiLinkErrorKind::MissingSymbol {
                                library: fin.library.clone(),
                                symbol: fin.symbol.clone(),
                                cause,
                            },
                        })?;
                finalizers.insert(fin_key, raw_fin);
            }

            calls.insert(
                key,
                LinkedCall {
                    _lib: lib,
                    func_addr,
                    abi: abi.clone(),
                    call_abi,
                    pointers,
                    binding,
                    keeps,
                    releases,
                    finalizers,
                },
            );
        }

        Ok(LinkedFfi::from_backend(Arc::new(LinkedFfiInner {
            calls,
            callbacks: Arc::default(),
        })))
    }
}
