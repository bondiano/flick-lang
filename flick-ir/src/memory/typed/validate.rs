//! Independent structural and integrity validation for [`TypedMemoryProgram`].

use std::collections::{BTreeMap, BTreeSet};
use std::{error, fmt};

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
    validate_global_types(typed, external_globals)?;

    let mut code_instructions: BTreeMap<CodeId, Vec<&Instruction>> = BTreeMap::new();
    let mut code_locals: BTreeMap<CodeId, BTreeSet<Local>> = BTreeMap::new();
    for (&code, func) in &typed.program.functions {
        let mut instrs = Vec::new();
        let mut locals: BTreeSet<Local> = func.params.iter().copied().collect();
        collect_preorder(&func.body, &mut instrs, &mut locals);
        code_instructions.insert(code, instrs);
        code_locals.insert(code, locals);
    }

    validate_signatures(typed)?;
    validate_identities_and_locals(typed, &code_locals)?;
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
) -> Result<(), TypedMemoryError> {
    let known_globals: BTreeSet<&Name> = typed
        .program
        .globals
        .iter()
        .map(|g| &g.name)
        .chain(external_globals.iter())
        .collect();
    let mut seen_global_types = BTreeSet::new();
    for entry in &typed.global_types {
        if !known_globals.contains(&entry.name) {
            return Err(TypedMemoryError::UnknownGlobal(entry.name.clone()));
        }
        if !seen_global_types.insert(&entry.name) {
            return Err(TypedMemoryError::DuplicateGlobalType(entry.name.clone()));
        }
        validate_type_ref(&entry.ty).map_err(|reason| TypedMemoryError::InvalidType {
            context: format!("global `{}.{}`", entry.name.module, entry.name.name),
            reason,
        })?;
    }
    Ok(())
}

fn validate_signatures(typed: &TypedMemoryProgram) -> Result<(), TypedMemoryError> {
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
                validate_type_ref(ty).map_err(|reason| TypedMemoryError::InvalidType {
                    context: format!("code {code} param {index}"),
                    reason,
                })?;
            }
        }
        if let Some(ty) = &sig.result {
            validate_type_ref(ty).map_err(|reason| TypedMemoryError::InvalidType {
                context: format!("code {code} result"),
                reason,
            })?;
        }
    }
    Ok(())
}

fn validate_identities_and_locals(
    typed: &TypedMemoryProgram,
    code_locals: &BTreeMap<CodeId, BTreeSet<Local>>,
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
            validate_type_ref(ty).map_err(|reason| TypedMemoryError::InvalidType {
                context: format!("code {code} local {local}"),
                reason,
            })?;
        }
    }
    Ok(())
}

fn validate_ownership_sites(
    typed: &TypedMemoryProgram,
    code_instructions: &BTreeMap<CodeId, Vec<&Instruction>>,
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
    code_instructions: &BTreeMap<CodeId, Vec<&Instruction>>,
    code_locals: &BTreeMap<CodeId, BTreeSet<Local>>,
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
        let Some(locals) = code_locals.get(&code) else {
            return Err(TypedMemoryError::UnknownCode(code));
        };
        if index >= instrs.len() {
            return Err(TypedMemoryError::InvalidSuspensionSite {
                code,
                index,
                reason: "suspension site index out of range",
            });
        }
        for &local in &fact.live_locals {
            if !locals.contains(&local) {
                return Err(TypedMemoryError::InvalidSuspensionSite {
                    code,
                    index,
                    reason: "live local is not defined in this function",
                });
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
    instrs: &mut Vec<&'a Instruction>,
    locals: &mut BTreeSet<Local>,
) {
    let mut stack = vec![block];
    while let Some(current) = stack.pop() {
        for instr in &current.instructions {
            instrs.push(instr);
            if let Instruction::Let { binding, .. } = instr {
                locals.insert(*binding);
            }
        }
        if let Exit::Branch { then_, else_, .. } = &current.exit {
            stack.push(else_);
            stack.push(then_);
        }
    }
}

fn validate_type_ref(ty: &TypeRef) -> Result<(), &'static str> {
    match &**ty {
        IrType::Named { module, name, args } => {
            if module.is_empty() || name.is_empty() {
                return Err("named type requires non-empty module and name");
            }
            for arg in args {
                validate_type_ref(arg)?;
            }
            Ok(())
        }
        IrType::Var(name) => {
            if name.is_empty() {
                return Err("type variable name must not be empty");
            }
            Ok(())
        }
        IrType::App { head, args } => {
            if args.is_empty() {
                return Err("type application requires at least one argument");
            }
            validate_type_ref(head)?;
            for arg in args {
                validate_type_ref(arg)?;
            }
            Ok(())
        }
        IrType::Fun { param, result, .. } => {
            validate_type_ref(param)?;
            validate_type_ref(result)
        }
        IrType::Tuple(elems) => {
            for elem in elems {
                validate_type_ref(elem)?;
            }
            Ok(())
        }
        IrType::Record { fields, tail } => {
            let mut seen = BTreeSet::new();
            for (label, field_ty) in fields {
                if label.is_empty() {
                    return Err("record field label must not be empty");
                }
                if !seen.insert(label.as_str()) {
                    return Err("duplicate record field label");
                }
                validate_type_ref(field_ty)?;
            }
            if let Some(tail_var) = tail
                && tail_var.is_empty()
            {
                return Err("record row tail variable must not be empty");
            }
            Ok(())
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
                    validate_type_ref(arg)?;
                }
            }
            validate_type_ref(body)
        }
        IrType::Exists {
            binder,
            contract,
            body,
        } => {
            if binder.is_empty() {
                return Err("existential binder must not be empty");
            }
            validate_type_ref(contract)?;
            validate_type_ref(body)
        }
    }
}
