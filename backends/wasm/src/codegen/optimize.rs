//! Direct Wasm specializes from the original typed IR. Only annotated
//! functions opt into portable simplification and call-site optimization.

use flick_backend_support::dict_norm::ModuleSliceLookup;
use flick_backend_support::{Known, opt};
use flick_ir::{OptimizeMode, Program};

use super::{Result, ownership};

pub(crate) fn optimize(program: &mut Program) -> Result<()> {
    // Keep the original definitions available to every importer, regardless
    // of module order. Clone only the modules that have work to do.
    let mut replacements: Vec<_> = program
        .modules
        .iter()
        .enumerate()
        .filter(|(_, module)| {
            module.items.iter().any(|item| {
                matches!(
                    item.optimize_mode(),
                    Some(OptimizeMode::Speed | OptimizeMode::Size)
                )
            })
        })
        .map(|(index, module)| (index, module.clone()))
        .collect();
    if replacements.is_empty() {
        return Ok(());
    }
    // Validate before rewriting so reconciliation cannot hide a bad claim.
    ownership::validate_program_ownership(program)?;
    let own: Vec<_> = program
        .modules
        .iter()
        .filter(|m| !m.builtin)
        .map(|m| m.name.as_str())
        .collect();
    let lang = Known::of_program(&program.lang, &own);
    let module_of = |owner: &str| program.modules.iter().find(|m| m.name == owner);
    let exported = |owner: &str, name: &str| {
        module_of(owner).is_some_and(|m| m.exports.values.iter().any(|v| v.name == name))
    };
    let generics =
        |owner: &str, name: &str| opt::names_only(module_of(owner)?, name, &|n| exported(owner, n));
    let arity = |owner: &str, name: &str| {
        module_of(owner)?
            .items
            .iter()
            .filter_map(opt::arity)
            .find_map(|(n, arity)| (n == name).then_some(arity))
    };
    let builtin = |owner: &str| lang.builtin(owner);
    let eval = opt::eval::EvalConfig::default();
    for (index, module) in &mut replacements {
        // The layout specializer owns root selection. Treat every definition
        // as a potential root instead of assuming it can be deleted.
        let instances =
            ModuleSliceLookup::new(&program.modules, &program.modules[*index].name, exported);
        let mut ctx =
            opt::OptimizeContext::minimal(&|_| true, &generics, &arity, &lang, &builtin, &eval);
        ctx.instances = &instances;
        opt::optimize_annotated(module, &ctx);
    }
    for (index, module) in replacements {
        program.modules[index] = module;
    }
    Ok(())
}
