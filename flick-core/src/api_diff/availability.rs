//! An importer needs both the package and the module to be available.

use super::{Change, Interface, ModuleChanges, compare};
use crate::syntax::when::{self, Expr};
use crate::types::NativeOverrideEnv;

/// A package's own interfaces, its manifest condition and its checked tag model.
#[derive(Clone, Copy)]
pub struct PackageApi<'a> {
    pub interfaces: &'a [Interface],
    pub when: Option<&'a str>,
    pub environment: Option<&'a NativeOverrideEnv>,
}

impl<'a> PackageApi<'a> {
    pub(super) fn standalone(interfaces: &'a [Interface]) -> Self {
        Self {
            interfaces,
            when: None,
            environment: Some(NativeOverrideEnv::default_js()),
        }
    }
}

/// Compare public interfaces in all environments known to either revision.
pub fn diff_packages(old: PackageApi<'_>, new: PackageApi<'_>) -> Vec<ModuleChanges> {
    compare(old.interfaces, new.interfaces, |before, after| {
        let before = (old.when, before.when.as_deref());
        let after = (new.when, after.when.as_deref());
        if before == after {
            return None;
        }
        let (was, a) = condition(before);
        let (now, b) = condition(after);
        let (Some(a), Some(b)) = (a, b) else {
            // An unknown tag cannot safely be treated as false in every world.
            return Some(unresolved(was, now));
        };
        let (Some(left), Some(right)) = (old.environment, new.environment) else {
            return Some(unresolved(was, now));
        };
        if !known(left, &a) || !known(right, &b) {
            return Some(unresolved(was, now));
        }
        let implies = |x, y| left.implies(x, y) && right.implies(x, y);
        if !implies(&a, &b) {
            Some(Change::Changed {
                name: "availability".into(),
                was,
                now,
            })
        } else if !implies(&b, &a) {
            Some(Change::Added(format!(
                "support for additional environments ({was} -> {now})"
            )))
        } else {
            None
        }
    })
}

fn known(env: &NativeOverrideEnv, expr: &Expr) -> bool {
    env.validate_tags
        && !env.backends.is_empty()
        && expr
            .tags()
            .iter()
            .all(|(tag, _)| env.vocabulary.contains(*tag))
}

fn unresolved(was: String, now: String) -> Change {
    Change::Changed {
        name: "availability (could not verify environment conditions)".into(),
        was,
        now,
    }
}

fn condition((package, module): (Option<&str>, Option<&str>)) -> (String, Option<Expr>) {
    match (package, module) {
        (Some(p), Some(m)) => {
            // Parse separately so combining two valid expressions cannot exceed the parser depth.
            let both = when::parse(p)
                .ok()
                .zip(when::parse(m).ok())
                .map(|(a, b)| Expr::And(Box::new(a), Box::new(b)));
            (format!("({p}) && ({m})"), both)
        }
        (Some(text), None) | (None, Some(text)) => (text.to_owned(), when::parse(text).ok()),
        // The condition grammar has tags but no literal true.
        (None, None) => ("all environments".into(), when::parse("js || !js").ok()),
    }
}
