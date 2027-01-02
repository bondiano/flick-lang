//! The emissions of a release build. A module of the program is optimized, then
//! every module gets the instances its own code needs, and is compiled once the
//! plan knows what of it the program reaches.

use std::collections::HashSet;
use std::rc::Rc;

use flick_backend::units::{EmittedUnit, Offer};
use flick_backend::{BuildRequest, Diagnostic, Inputs};
use flick_backend_support::Known;
use flick_backend_support::opt::eval::ReviewedPrimitives;
use flick_backend_support::reach::{self, Key};
use flick_backend_support::specialize::SpecializeConfig;
use flick_ir::Module;

use super::super::data::Data;
use super::super::emit::diagnostic;
use super::super::optimize::{self, Settings};
use super::offers::{self, Kept, OPTIMIZED, Offered, SPECIALIZED};
use super::summary::Summary;
use super::{Reported, encode};
use crate::codegen::around::Around;
use crate::codegen::{DerivedInstances, GoInlineCost, TypeDecls, inline_value_hoisted_constants};
use crate::specialize::{Types, error_to_unsupported, instances};

fn unit(offers: Vec<Offer>, reported: &Reported) -> EmittedUnit {
    EmittedUnit {
        artifacts: vec![],
        needs: vec![],
        report: encode(reported),
        offers,
    }
}

/// Optimizes `module`, one of the program's.
pub(super) fn optimize(
    request: &BuildRequest,
    data: &Data,
    module: &Module,
    primitives: &ReviewedPrimitives,
    inputs: &mut dyn Inputs,
) -> EmittedUnit {
    let kept = Kept::default();
    let shown = (data.facts.get(&module.name)).map_or(&[][..], |facts| &facts.exports);
    let program = Offered::new(&module.name, false, inputs, &kept).of(module, shown);
    let program = Rc::new(program);
    let lang = Known::of(&data.program.lang);
    let around: Rc<dyn Around + '_> = Rc::clone(&program) as _;
    let (optimized, _) = optimize::module_among(
        request,
        module,
        &|name| shown.iter().any(|export| export == name),
        &*program,
        &Settings {
            lang: &lang,
            primitives,
            inline_cost: &GoInlineCost::among(&lang, around, &data.bindings),
        },
    );
    unit(offers::of_optimized(data, &optimized), &Reported::Optimized)
}

/// Gives `module` the instances its code needs, and leaves out the code of the
/// names `idle`.
pub(super) fn specialize(
    data: &Data,
    module: &Module,
    is_own: bool,
    idle: &[String],
    inputs: &mut dyn Inputs,
) -> Result<EmittedUnit, Vec<Diagnostic>> {
    let optimized: Module;
    let module = if is_own {
        optimized = offers::earlier(inputs, &module.name, OPTIMIZED)?;
        &optimized
    } else {
        module
    };
    let kept = Kept::default();
    let around: Rc<dyn Around + '_> = Rc::new(Offered::new(&module.name, true, inputs, &kept));
    let lang = Known::of(&data.program.lang);
    let decls = TypeDecls::among(Rc::clone(&around));
    let types = Types {
        lang: &lang,
        decls: &decls,
        derived: &DerivedInstances::among(Rc::clone(&around), &lang),
    };
    let idle: HashSet<&str> = idle.iter().map(String::as_str).collect();
    let names = module.items.iter().flat_map(reach::defined);
    let names = names.filter(|name| !idle.contains(name.as_str()));
    let roots: Vec<Key> = names.map(|name| (module.name.clone(), name)).collect();
    let config = SpecializeConfig::default();
    let mut made = instances(module, &roots, &*around, types, &config)
        .map_err(|error| vec![diagnostic(error_to_unsupported(&error, &[module]))])?;
    for item in &mut made.items {
        if (reach::defined(item).iter()).any(|name| idle.contains(name.as_str())) {
            offers::outline(item);
        }
    }
    let made = inline_value_hoisted_constants(&made, &lang, &decls).into_owned();
    let offers = vec![offers::offer(SPECIALIZED.into(), &made)];
    let summary = Box::new(Summary::of(made, true));
    Ok(unit(offers, &Reported::Specialized(summary)))
}
