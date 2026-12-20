//! Memory IR corpus cases and generated-program wrappers shared by the Lean
//! certificate tests.

use flick_model::generate;
use flick_model::run::{self, CountedMain};
use flick_model::types::Type;

/// Corpus cases under `tests/run` whose counted programs Lean certifies.
pub const MEMORY_SOURCE_CASES: &[&str] = &[
    "bootstrap/hello",
    "bootstrap/inline_declarations",
    "bootstrap/inline_module",
    "bootstrap/inline_nested",
    "bootstrap/inline_pack",
    "bootstrap/inline_pack_nominals",
    "bootstrap/packed_module",
    "codegen/call_site",
    "codegen/classes",
    "codegen/closures",
    "codegen/composition",
    "codegen/defaults",
    "codegen/default_signatures",
    "codegen/derive_default",
    "codegen/counted_failures",
    "codegen/stage_order",
    "codegen/eval_order",
    "codegen/errors",
    "codegen/exports",
    "codegen/effect_sets",
    "codegen/enums",
    "codegen/fail",
    "codegen/handlers",
    "codegen/partial_handlers",
    "codegen/prototype_operation",
    "codegen/service_dictionary",
    "codegen/service_place",
    "codegen/services",
    "codegen/task_twice",
    "codegen/given_shadow",
    "codegen/generic",
    "codegen/gadt",
    "codegen/gadt_derive",
    "codegen/gadt_dicts",
    "codegen/higher_rank",
    "codegen/instance_names",
    "codegen/interpolation",
    "codegen/lift",
    "codegen/local_array",
    "codegen/patterns",
    "codegen/repeated_superclass",
    "codegen/record_constructor",
    "codegen/counted_patterns",
    "runtime/arena_scope",
    "runtime/arena_layer_scope",
    "runtime/arena_owner_list",
    "runtime/arena_budget",
    "runtime/arena_budget_release",
    "runtime/counted_layer_merge",
    "effect/row_without",
    "stdlib/effect/mutable_ref",
    "stdlib/effect/optic_parts",
];

/// A Lean identifier made from a corpus case name.
pub fn sanitize_ident(name: &str) -> String {
    name.chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect()
}

/// A runnable program wrapping a generated program's definitions.
fn wrap_generated_program(p: &generate::Program) -> String {
    let base = generate::source(p);
    let call = match &p.scheme.body {
        Type::Fun(u, _, _) if **u == Type::con("Prelude", "Unit") => "program ()",
        Type::Eff(..) => "await program",
        _ => "program",
    };
    format!(
        "{base}\nmain : Unit ->{{IO}} Unit\nlet main () =\n  let _ = provide (Layer.succeed Log {{ log = fun _ -> () }}), (Layer.succeed Counter {{ next = fun () -> 0 }}) {{\n    try\n      let _ = {call}\n      ()\n    with\n    | _ -> ()\n  }}\n  ()\n"
    )
}

/// Up to `limit` generated programs that run and lower to counted memory IR,
/// with their generator index, drawn from one fixed seed.
pub fn generated_programs(limit: usize) -> Vec<(usize, CountedMain)> {
    let mut programs = Vec::new();
    let mut rng_state: u64 = 0x51a7_e501_cafe_babe;
    let mut next_u32 = || {
        rng_state = rng_state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        u32::try_from(rng_state >> 32).expect("shifted u64 fits u32")
    };
    for i in 0..80 {
        let len = (next_u32() as usize % 48) + 8;
        let choices: Vec<u32> = (0..len).map(|_| next_u32()).collect();
        let p = generate::program(&choices);
        if !generate::runs(&p) {
            continue;
        }
        let Ok(modules) = run::compile_source(&wrap_generated_program(&p)) else {
            continue;
        };
        let Ok(main) = run::main_of(&modules) else {
            continue;
        };
        let Ok(counted) = run::counted_main(&modules, &main, false) else {
            continue;
        };
        programs.push((i, counted));
        if programs.len() >= limit {
            break;
        }
    }
    programs
}
