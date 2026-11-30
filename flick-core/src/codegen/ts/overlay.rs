//! A right-biased record result is derived from its inputs, never caller-chosen.

use super::{Lang, Projection, Type, Vars};

impl Projection<'_> {
    #[inline(never)]
    pub(super) fn overlay_variables(
        &self,
        constraints: &[Type],
        vars: &mut Vars,
        generics: &mut Vec<(String, String)>,
    ) -> Result<(), String> {
        let mut pending = Vec::new();
        for constraint in constraints {
            let (head, args) = constraint.spine();
            if !head.is_lang(Lang::Overlay) {
                continue;
            }
            let [left, right, Type::Var(out)] = args.as_slice() else {
                return Err(
                    "a record overlay with a fixed result has no TypeScript form".to_owned(),
                );
            };
            pending.push((*left, *right, out.clone()));
        }
        let outputs: Vec<String> = pending.iter().map(|(_, _, out)| out.clone()).collect();
        generics.retain(|(name, _)| !outputs.contains(name));
        for (left, right, _) in &pending {
            for input in [*left, *right] {
                if let Type::Var(name) = input
                    && let Some((_, shown)) = generics.iter_mut().find(|(n, _)| n == name)
                    && !shown.contains(" extends ")
                {
                    shown.push_str(" extends object");
                }
            }
        }
        let mut resolved = Vec::new();
        while !pending.is_empty() {
            let mut progress = false;
            let mut remaining = Vec::new();
            for (left, right, out) in pending {
                let mut depends = false;
                for input in [left, right] {
                    input.visit(&mut |ty| {
                        if let Type::Var(name) = ty {
                            depends |= outputs.contains(name) && !resolved.contains(name);
                        }
                    });
                }
                if depends {
                    remaining.push((left, right, out));
                    continue;
                }
                let left = self.ty(left, vars)?;
                let right = self.ty(right, vars)?;
                let derived = Some(format!("Readonly<Omit<{left}, keyof {right}> & {right}>"));
                if resolved.contains(&out) && vars.get(&out) != Some(&derived) {
                    return Err(
                        "distinct record overlay constraints restrict the same result".to_owned(),
                    );
                }
                resolved.push(out.clone());
                vars.insert(out, derived);
                progress = true;
            }
            if !progress {
                return Err("cyclic record overlay constraints have no TypeScript form".to_owned());
            }
            pending = remaining;
        }
        Ok(())
    }
}
