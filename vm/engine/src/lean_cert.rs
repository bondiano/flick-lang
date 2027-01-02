//! Lean recomputation certificates for the Engine's base translation.
//!
//! A certificate states one prepared program twice: the memory IR functions
//! `prepare` translated, as a Lean `Flick.MemoryMachine.Program`, and the
//! bytecode it emitted for them without fusion, as a `Flick.Bytecode.BProgram`.
//! Lean recomputes the translation with `Flick.Bytecode.translate` and checks
//! by `decide` that it equals the emitted bytecode, so any difference between
//! `prepare` and the translation `Flick.Bytecode.translate_correct` proves
//! correct fails the Lean check. Dense code, tag, field, loop and operation indices are mapped
//! back to the identities they intern, which ties those tables to the program.

use std::fmt::Write as _;

use flick_core::ir::memory::{CodeId, Name, Program};

use super::lean_cert_instr::instr;
use super::lean_cert_ir::{LeanIds, list};
use super::opcode::{Instr, PrepareError, Prepared};
use super::prepare::prepare_base;

/// The base translation of one program, ready to render as a Lean check.
pub struct TranslationCertificate {
    program: Program,
    image: Prepared,
}

/// Prepares `program` for `entry` (and `root`) without fusion and keeps the
/// result for a Lean recomputation certificate.
///
/// # Errors
/// Returns the [`PrepareError`] that [`super::prepare`] would return.
pub fn translation_certificate(
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
) -> Result<TranslationCertificate, PrepareError> {
    Ok(TranslationCertificate {
        program: program.clone(),
        image: prepare_base(program, entry, root)?,
    })
}

impl TranslationCertificate {
    /// The bytecode that the certificate is of, to run.
    #[must_use]
    pub const fn image(&self) -> &Prepared {
        &self.image
    }

    /// Number of emitted instructions across all prepared functions.
    #[must_use]
    pub fn instructions(&self) -> usize {
        self.image
            .functions
            .iter()
            .map(|f| f.instructions.len())
            .sum()
    }

    /// Test hook: changes one emitted instruction (the first `Return` reads
    /// the next slot), so the rendered certificate must fail in Lean.
    ///
    /// Returns `false` when there is no instruction to change.
    pub fn corrupt_one_instruction(&mut self) -> bool {
        for function in &mut self.image.functions {
            for instr in &mut function.instructions {
                if let Instr::Return { value } = instr {
                    *value += 1;
                    return true;
                }
            }
        }
        false
    }

    /// Lean declarations in namespace `name`: the program, its bytecode, and
    /// the theorem that `translate` recomputes the bytecode.
    #[must_use]
    pub fn render_lean(&self, name: &str) -> String {
        let mut ids = LeanIds::default();
        let image = &self.image;
        let functions = list(
            image
                .ir_codes
                .iter()
                .map(|code| format!("({code}, {})", ids.function(&self.program.functions[code]))),
        );
        let globals = list(image.global_names.iter().map(|global| {
            let code = self
                .program
                .globals
                .iter()
                .find(|g| &g.name == global)
                .map_or(CodeId::MAX, |g| g.initializer);
            format!("({}, {code})", ids.name(global))
        }));
        let bytecode = list(
            image
                .functions
                .iter()
                .zip(&image.ir_codes)
                .map(|(f, code)| {
                    let instrs = list(f.instructions.iter().map(|i| instr(&mut ids, image, i)));
                    format!("({code}, ⟨{}, {}, {instrs}⟩)", f.params.len(), f.slots)
                }),
        );
        let bytecode_globals = list(
            image
                .global_names
                .iter()
                .zip(&image.globals)
                .map(|(global, &code)| format!("({}, {})", ids.name(global), image.ir_codes[code])),
        );
        let mut out = String::new();
        let _ = writeln!(out, "namespace {name}");
        let _ = writeln!(
            out,
            "def program : Program := {{ functions := {functions}, globals := {globals} }}"
        );
        let _ = writeln!(
            out,
            "def image : BProgram := {{ functions := {bytecode}, globals := {bytecode_globals} }}"
        );
        let _ = writeln!(
            out,
            "theorem recomputed : translate program = .ok image := by decide +kernel"
        );
        let _ = writeln!(out, "end {name}");
        out
    }
}

/// A Lean file checking `certificates`, each under its own namespace.
#[must_use]
pub fn render_lean_certificates(certificates: &[(&str, &TranslationCertificate)]) -> String {
    let mut out =
        String::from("import Formal.Bytecode\n\nopen Flick.MemoryMachine Flick.Bytecode\n\n");
    for (name, certificate) in certificates {
        out.push_str(&certificate.render_lean(name));
        out.push('\n');
    }
    out
}
