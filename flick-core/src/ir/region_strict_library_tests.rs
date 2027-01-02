//! The functions of the library as new parts. A plugin that moves what the compiler
//! wrote has to be able to say so.

use flick_ir::{ItemKind, Module, is_name};

use super::BUILT;
use crate::ir::builtins::builtin_modules;
use crate::ir::region::strict::Forms;
use crate::ir::region::{Source, part, part_mut};
use crate::opt::optimize;

/// How many of the functions of `new`, each put into the library alone, have the
/// form of a new part, and what is wrong with the others.
fn formed(forms: &Forms, old: &Module, new: &Module) -> (usize, Vec<(String, String)>) {
    let (mut right, mut wrong) = (0, Vec::new());
    for item in &new.items {
        let ItemKind::Value { name, body, .. } = &item.kind else {
            continue;
        };
        let mut given = old.clone();
        let (Some(before), Some(at)) = (part(old, name, &[]), part_mut(&mut given, name, &[]))
        else {
            continue;
        };
        *at = body.clone();
        let whole = part(&given, name, &[]).expect("the function");
        match forms.form((&old.name, name), &given, (before, whole, whole)) {
            Ok(()) => right += 1,
            Err(why) => wrong.push((format!("{}.{name}", old.name), why)),
        }
    }
    (right, wrong)
}

#[test]
fn a_function_of_the_library_may_be_a_new_part() {
    let source = Source {
        modules: builtin_modules(),
        ..BUILT.source()
    };
    let view = source.view();
    let forms = Forms::new(source, &view);
    let (mut right, mut all) = (0, 0);
    for ir in source.modules {
        let (formed, wrong) = formed(&forms, ir, ir);
        right += formed;
        all += formed + wrong.len();
        for (function, why) in wrong {
            let known = [
                // the compiler leaves a type out of code that it makes up itself
                "has no type",
                "no dictionary, service or label",
                "no task and no owner",
                "no memory that it writes to",
                // two functions inside it have the same class for their variables
                "is bound twice in the function",
            ];
            let hidden = ["TypeEq.cast", "Buffer.Range.to_list"].contains(&&*function);
            assert!(
                hidden || known.iter().any(|known| why.ends_with(known)),
                "{function}: {why}"
            );
        }
        for item in &ir.items {
            item.each_body(&mut |body| {
                body.each_binder(&mut |name| assert!(is_name(name), "{}: {name}", ir.name));
            });
        }
    }
    assert!(right * 100 > all * 80, "{right} of {all}");
}

/// What the optimizer makes of them keeps its types.
#[test]
fn a_function_of_the_library_may_be_a_new_part_after_the_optimizer() {
    let source = Source {
        modules: builtin_modules(),
        ..BUILT.source()
    };
    let view = source.view();
    let forms = Forms::new(source, &view);
    let mut right = 0;
    for name in ["Option", "String.Case", "Int8", "Path", "Duration", "Json"] {
        let ir = source.modules.iter().find(|ir| ir.name == name);
        let Some(ir) = ir else { continue };
        let mut new = ir.clone();
        optimize(&mut new, &|_| true, &|_: &str, _: &str| None, &|_, _| None);
        let (formed, wrong) = formed(&forms, ir, &new);
        right += formed;
        for (function, why) in wrong {
            let known = [
                "has no type",
                "no dictionary, service or label",
                "is no name for a new local",
                // a constant that it puts beside the function
                ".$c_",
            ];
            assert!(
                known.iter().any(|known| why.contains(known)),
                "{function}: {why}"
            );
        }
    }
    assert!(right > 0);
}
