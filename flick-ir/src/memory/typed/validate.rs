//! Independent structural and integrity validation for [`TypedMemoryProgram`].

use std::collections::{BTreeSet, HashMap, HashSet};
use std::{error, fmt, ptr};

use super::super::evidence::validate_memory_ownership;
use super::super::{
    Block, CodeId, Error as MemoryError, Exit, Instruction, Local, Name,
    validate_program_with_externals,
};
use super::{
    SuspensionClass, TYPED_MEMORY_IR_VERSION, TYPED_MEMORY_LAYOUT_VERSION, TypedMemoryProgram,
};
use crate::{IrType, TypeRef};

/// Validation or codec failure for [`TypedMemoryProgram`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypedMemoryError {
    UnsupportedSchemaVersion {
        expected: &'static str,
        found: String,
    },
    UnsupportedLayoutVersion {
        expected: u32,
        found: u32,
    },
    InvalidTargetProfile(String),
    Memory(MemoryError),
    UnknownGlobal(Name),
    DuplicateGlobalType(Name),
    UnknownCode(CodeId),
    SignatureArityMismatch {
        code: CodeId,
        expected: usize,
        found: usize,
    },
    SignatureParamMismatch {
        code: CodeId,
        index: usize,
        expected: Local,
        found: Local,
    },
    UnknownLocal {
        code: CodeId,
        local: Local,
    },
    InvalidType {
        context: String,
        reason: &'static str,
    },
    InvalidOwnershipSite {
        code: CodeId,
        index: usize,
        reason: &'static str,
    },
    InvalidSuspensionSite {
        code: CodeId,
        index: usize,
        reason: &'static str,
    },
    MissingRequiredEvidence(&'static str),
    Codec(String),
}

impl fmt::Display for TypedMemoryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsupportedSchemaVersion { expected, found } => {
                write!(
                    f,
                    "unsupported typed memory IR schema version `{found}` (expected `{expected}`)"
                )
            }
            Self::UnsupportedLayoutVersion { expected, found } => {
                write!(
                    f,
                    "unsupported typed memory IR layout version {found} (expected {expected})"
                )
            }
            Self::InvalidTargetProfile(reason) => write!(f, "invalid target profile: {reason}"),
            Self::Memory(err) => err.fmt(f),
            Self::UnknownGlobal(name) => {
                write!(
                    f,
                    "typed metadata names unknown global `{}.{}`",
                    name.module, name.name
                )
            }
            Self::DuplicateGlobalType(name) => {
                write!(
                    f,
                    "duplicate global type entry for `{}.{}`",
                    name.module, name.name
                )
            }
            Self::UnknownCode(code) => write!(f, "typed metadata names unknown code {code}"),
            Self::SignatureArityMismatch {
                code,
                expected,
                found,
            } => write!(
                f,
                "signature for code {code} has {found} params, expected {expected}"
            ),
            Self::SignatureParamMismatch {
                code,
                index,
                expected,
                found,
            } => write!(
                f,
                "signature for code {code} param {index} names local {found}, expected {expected}"
            ),
            Self::UnknownLocal { code, local } => {
                write!(
                    f,
                    "typed metadata names undefined local {local} in code {code}"
                )
            }
            Self::InvalidType { context, reason } => {
                write!(f, "invalid type in {context}: {reason}")
            }
            Self::InvalidOwnershipSite {
                code,
                index,
                reason,
            } => write!(
                f,
                "invalid ownership evidence at ({code}, {index}): {reason}"
            ),
            Self::InvalidSuspensionSite {
                code,
                index,
                reason,
            } => write!(
                f,
                "invalid suspension metadata at ({code}, {index}): {reason}"
            ),
            Self::MissingRequiredEvidence(what) => {
                write!(f, "target profile requires {what}, but none was provided")
            }
            Self::Codec(reason) => write!(f, "typed memory IR codec error: {reason}"),
        }
    }
}

impl error::Error for TypedMemoryError {}

/// Validates a [`TypedMemoryProgram`] independently before any backend or VM
/// consumes its signatures, ownership claims, or suspension metadata.
pub fn validate_typed_memory_program(typed: &TypedMemoryProgram) -> Result<(), TypedMemoryError> {
    let empty = BTreeSet::new();
    validate_typed_memory_program_with_externals(typed, &empty)
}

/// Validates a [`TypedMemoryProgram`] permitting `Operation::Global` references
/// to `external_globals`.
pub fn validate_typed_memory_program_with_externals(
    typed: &TypedMemoryProgram,
    external_globals: &BTreeSet<Name>,
) -> Result<(), TypedMemoryError> {
    validate_header(typed)?;
    validate_program_with_externals(&typed.program, external_globals)
        .map_err(TypedMemoryError::Memory)?;
    let mut valid_types: HashSet<usize> = HashSet::new();
    validate_global_types(typed, external_globals, &mut valid_types)?;

    let mut need_instrs: HashSet<CodeId> = HashSet::new();
    let mut need_locals: HashSet<CodeId> = HashSet::new();
    for &(code, _) in typed.local_facts.keys() {
        need_locals.insert(code);
    }
    for &(code, _) in typed.ownership_evidence.keys() {
        need_instrs.insert(code);
    }
    for (&(code, _), fact) in &typed.suspension_sites {
        need_instrs.insert(code);
        if !fact.live_locals.is_empty() {
            need_locals.insert(code);
        }
    }

    let mut code_instructions: HashMap<CodeId, Vec<&Instruction>> =
        HashMap::with_capacity(need_instrs.len());
    let mut code_locals: HashMap<CodeId, HashSet<Local>> =
        HashMap::with_capacity(need_locals.len());
    for &code in need_instrs.iter().chain(&need_locals) {
        if code_instructions.contains_key(&code)
            && (!need_locals.contains(&code) || code_locals.contains_key(&code))
        {
            continue;
        }
        let Some(func) = typed.program.functions.get(&code) else {
            continue;
        };
        let want_i = need_instrs.contains(&code);
        let want_l = need_locals.contains(&code);
        let mut instrs = Vec::new();
        let mut locals: HashSet<Local> = if want_l {
            func.params.iter().copied().collect()
        } else {
            HashSet::new()
        };
        collect_preorder(
            &func.body,
            want_i.then_some(&mut instrs),
            want_l.then_some(&mut locals),
        );
        if want_i {
            code_instructions.insert(code, instrs);
        }
        if want_l {
            code_locals.insert(code, locals);
        }
    }

    validate_signatures(typed, &mut valid_types)?;
    validate_identities_and_locals(typed, &code_locals, &mut valid_types)?;
    validate_ownership_sites(typed, &code_instructions)?;
    validate_suspension_sites(typed, &code_instructions, &code_locals)?;
    Ok(())
}

fn validate_header(typed: &TypedMemoryProgram) -> Result<(), TypedMemoryError> {
    if typed.schema_version != TYPED_MEMORY_IR_VERSION {
        return Err(TypedMemoryError::UnsupportedSchemaVersion {
            expected: TYPED_MEMORY_IR_VERSION,
            found: typed.schema_version.clone(),
        });
    }
    if typed.layout_version != TYPED_MEMORY_LAYOUT_VERSION {
        return Err(TypedMemoryError::UnsupportedLayoutVersion {
            expected: TYPED_MEMORY_LAYOUT_VERSION,
            found: typed.layout_version,
        });
    }
    if !matches!(typed.target_profile.pointer_bits, 32 | 64) {
        return Err(TypedMemoryError::InvalidTargetProfile(format!(
            "pointer_bits must be 32 or 64, found {}",
            typed.target_profile.pointer_bits
        )));
    }
    Ok(())
}

fn validate_global_types(
    typed: &TypedMemoryProgram,
    external_globals: &BTreeSet<Name>,
    valid_types: &mut HashSet<usize>,
) -> Result<(), TypedMemoryError> {
    let known_globals: HashSet<&Name> = typed
        .program
        .globals
        .iter()
        .map(|g| &g.name)
        .chain(external_globals.iter())
        .collect();
    let mut seen_global_types = HashSet::with_capacity(typed.global_types.len());
    for entry in &typed.global_types {
        if !known_globals.contains(&entry.name) {
            return Err(TypedMemoryError::UnknownGlobal(entry.name.clone()));
        }
        if !seen_global_types.insert(&entry.name) {
            return Err(TypedMemoryError::DuplicateGlobalType(entry.name.clone()));
        }
        validate_type_ref(&entry.ty, valid_types).map_err(|reason| {
            TypedMemoryError::InvalidType {
                context: format!("global `{}.{}`", entry.name.module, entry.name.name),
                reason,
            }
        })?;
    }
    Ok(())
}

fn validate_signatures(
    typed: &TypedMemoryProgram,
    valid_types: &mut HashSet<usize>,
) -> Result<(), TypedMemoryError> {
    for (&code, sig) in &typed.signatures {
        let Some(func) = typed.program.functions.get(&code) else {
            return Err(TypedMemoryError::UnknownCode(code));
        };
        if sig.params.len() != func.params.len() {
            return Err(TypedMemoryError::SignatureArityMismatch {
                code,
                expected: func.params.len(),
                found: sig.params.len(),
            });
        }
        for (index, (param, &expected_local)) in sig.params.iter().zip(&func.params).enumerate() {
            if param.local != expected_local {
                return Err(TypedMemoryError::SignatureParamMismatch {
                    code,
                    index,
                    expected: expected_local,
                    found: param.local,
                });
            }
            if let Some(ty) = &param.ty {
                validate_type_ref(ty, valid_types).map_err(|reason| {
                    TypedMemoryError::InvalidType {
                        context: format!("code {code} param {index}"),
                        reason,
                    }
                })?;
            }
        }
        if let Some(ty) = &sig.result {
            validate_type_ref(ty, valid_types).map_err(|reason| TypedMemoryError::InvalidType {
                context: format!("code {code} result"),
                reason,
            })?;
        }
    }
    Ok(())
}

fn validate_identities_and_locals(
    typed: &TypedMemoryProgram,
    code_locals: &HashMap<CodeId, HashSet<Local>>,
    valid_types: &mut HashSet<usize>,
) -> Result<(), TypedMemoryError> {
    for &code in typed.code_identities.keys() {
        if !typed.program.functions.contains_key(&code) {
            return Err(TypedMemoryError::UnknownCode(code));
        }
    }
    for (&(code, local), fact) in &typed.local_facts {
        let Some(locals) = code_locals.get(&code) else {
            return Err(TypedMemoryError::UnknownCode(code));
        };
        if !locals.contains(&local) {
            return Err(TypedMemoryError::UnknownLocal { code, local });
        }
        if let Some(ty) = &fact.ty {
            validate_type_ref(ty, valid_types).map_err(|reason| TypedMemoryError::InvalidType {
                context: format!("code {code} local {local}"),
                reason,
            })?;
        }
    }
    Ok(())
}

fn validate_ownership_sites(
    typed: &TypedMemoryProgram,
    code_instructions: &HashMap<CodeId, Vec<&Instruction>>,
) -> Result<(), TypedMemoryError> {
    if typed.target_profile.require_ownership_evidence
        && !typed.program.functions.is_empty()
        && typed.ownership_evidence.is_empty()
    {
        return Err(TypedMemoryError::MissingRequiredEvidence(
            "ownership evidence",
        ));
    }
    for (&(code, index), claim) in &typed.ownership_evidence {
        let Some(instrs) = code_instructions.get(&code) else {
            return Err(TypedMemoryError::UnknownCode(code));
        };
        let Some(&instruction) = instrs.get(index) else {
            return Err(TypedMemoryError::InvalidOwnershipSite {
                code,
                index,
                reason: "ownership site index out of range",
            });
        };
        validate_memory_ownership(instruction, claim).map_err(|reason| {
            TypedMemoryError::InvalidOwnershipSite {
                code,
                index,
                reason,
            }
        })?;
    }
    Ok(())
}

fn validate_suspension_sites(
    typed: &TypedMemoryProgram,
    code_instructions: &HashMap<CodeId, Vec<&Instruction>>,
    code_locals: &HashMap<CodeId, HashSet<Local>>,
) -> Result<(), TypedMemoryError> {
    if typed.target_profile.require_suspension_facts
        && !typed.program.functions.is_empty()
        && typed.suspension_sites.is_empty()
    {
        return Err(TypedMemoryError::MissingRequiredEvidence(
            "suspension facts",
        ));
    }
    for (&(code, index), fact) in &typed.suspension_sites {
        let Some(instrs) = code_instructions.get(&code) else {
            return Err(TypedMemoryError::UnknownCode(code));
        };
        if index >= instrs.len() {
            return Err(TypedMemoryError::InvalidSuspensionSite {
                code,
                index,
                reason: "suspension site index out of range",
            });
        }
        if !fact.live_locals.is_empty() {
            let Some(locals) = code_locals.get(&code) else {
                return Err(TypedMemoryError::UnknownCode(code));
            };
            for &local in &fact.live_locals {
                if !locals.contains(&local) {
                    return Err(TypedMemoryError::InvalidSuspensionSite {
                        code,
                        index,
                        reason: "live local is not defined in this function",
                    });
                }
            }
        }
        for &target in &fact.unwind_targets {
            if target >= instrs.len() {
                return Err(TypedMemoryError::InvalidSuspensionSite {
                    code,
                    index,
                    reason: "unwind target index out of range",
                });
            }
        }
        if let SuspensionClass::ClosedTailResume {
            handler_site,
            arm_code,
        } = fact.class
        {
            if handler_site >= instrs.len() {
                return Err(TypedMemoryError::InvalidSuspensionSite {
                    code,
                    index,
                    reason: "closed tail-resume handler site index out of range",
                });
            }
            if !typed.program.functions.contains_key(&arm_code) {
                return Err(TypedMemoryError::InvalidSuspensionSite {
                    code,
                    index,
                    reason: "closed tail-resume arm references unknown code",
                });
            }
        }
    }
    Ok(())
}

fn collect_preorder<'a>(
    block: &'a Block,
    mut instrs: Option<&mut Vec<&'a Instruction>>,
    mut locals: Option<&mut HashSet<Local>>,
) {
    let mut stack = vec![block];
    while let Some(current) = stack.pop() {
        for instr in &current.instructions {
            if let Some(out) = instrs.as_deref_mut() {
                out.push(instr);
            }
            if let Some(loc) = locals.as_deref_mut()
                && let Instruction::Let { binding, .. } = instr
            {
                loc.insert(*binding);
            }
        }
        if let Exit::Branch { then_, else_, .. } = &current.exit {
            stack.push(else_);
            stack.push(then_);
        }
    }
}

fn validate_type_ref(ty: &TypeRef, valid: &mut HashSet<usize>) -> Result<(), &'static str> {
    let key = ptr::from_ref::<IrType>(&**ty) as usize;
    if valid.contains(&key) {
        return Ok(());
    }
    match &**ty {
        IrType::Named { module, name, args } => {
            if module.is_empty() || name.is_empty() {
                return Err("named type requires non-empty module and name");
            }
            for arg in args {
                validate_type_ref(arg, valid)?;
            }
        }
        IrType::Var(name) => {
            if name.is_empty() {
                return Err("type variable name must not be empty");
            }
        }
        IrType::App { head, args } => {
            if args.is_empty() {
                return Err("type application requires at least one argument");
            }
            validate_type_ref(head, valid)?;
            for arg in args {
                validate_type_ref(arg, valid)?;
            }
        }
        IrType::Fun { param, result, .. } => {
            validate_type_ref(param, valid)?;
            validate_type_ref(result, valid)?;
        }
        IrType::Tuple(elems) => {
            for elem in elems {
                validate_type_ref(elem, valid)?;
            }
        }
        IrType::Record { fields, tail } => {
            if fields.len() <= 8 {
                for (i, (label, field_ty)) in fields.iter().enumerate() {
                    if label.is_empty() {
                        return Err("record field label must not be empty");
                    }
                    if fields[..i].iter().any(|(prev, _)| prev == label) {
                        return Err("duplicate record field label");
                    }
                    validate_type_ref(field_ty, valid)?;
                }
            } else {
                let mut seen = HashSet::with_capacity(fields.len());
                for (label, field_ty) in fields {
                    if label.is_empty() {
                        return Err("record field label must not be empty");
                    }
                    if !seen.insert(label.as_str()) {
                        return Err("duplicate record field label");
                    }
                    validate_type_ref(field_ty, valid)?;
                }
            }
            if let Some(tail_var) = tail
                && tail_var.is_empty()
            {
                return Err("record row tail variable must not be empty");
            }
        }
        IrType::Forall {
            vars,
            constraints,
            body,
        } => {
            for var in vars {
                if var.is_empty() {
                    return Err("forall binder must not be empty");
                }
            }
            for constraint in constraints {
                if constraint.module.is_empty() || constraint.class.is_empty() {
                    return Err("constraint requires non-empty class identity");
                }
                for arg in &constraint.args {
                    validate_type_ref(arg, valid)?;
                }
            }
            validate_type_ref(body, valid)?;
        }
        IrType::Exists {
            binder,
            contract,
            body,
        } => {
            if binder.is_empty() {
                return Err("existential binder must not be empty");
            }
            validate_type_ref(contract, valid)?;
            validate_type_ref(body, valid)?;
        }
    }
    valid.insert(key);
    Ok(())
}
