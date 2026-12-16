//! Head-only overlap and functional-dependency consistency.

use super::declare::fundep_text;
use super::matching::{Subst, rename, resolve, unify_heads};
use super::{ClassInfo, split, which};
use crate::diagnostics::codes;
use crate::source::Span;
use crate::types::Checker;
use crate::types::env::Instance;
use crate::types::lang::Lang;
use crate::types::ty::Type;

impl Checker<'_> {
    /// Reports two imported instances that overlap or disagree on a
    /// functional dependency: their modules do not see each other, so only a
    /// module that sees both can tell.
    pub(crate) fn imported_conflicts(&mut self, span: Span) {
        let imported: Vec<Instance> = self.env.own_instances().cloned().collect();
        for (i, instance) in imported.iter().enumerate() {
            let Some(((cm, cn), args)) = split(&instance.head) else {
                continue;
            };
            let args: Vec<Type> = args.into_iter().cloned().collect();
            let conversion = which(&[Lang::Into, Lang::From], cm, cn);
            if !self.reserved_identity(conversion, instance, &args, span)
                && let Some(info) = self.class_info(cm, cn)
            {
                self.conflicts_with(instance, &info, &args, &imported[..i], span);
            }
        }
    }

    /// Reports another instance of the class that this one overlaps or
    /// disagrees with on a functional dependency.
    pub(super) fn conflicts(
        &mut self,
        instance: &Instance,
        info: &ClassInfo,
        args: &[Type],
        span: Span,
    ) -> bool {
        let others: Vec<Instance> = self.env.instances().cloned().collect();
        self.conflicts_with(instance, info, args, &others, span)
    }

    fn conflicts_with(
        &mut self,
        instance: &Instance,
        info: &ClassInfo,
        args: &[Type],
        others: &[Instance],
        span: Span,
    ) -> bool {
        let name = &instance.name;
        let Some((cm, cn)) = split(&instance.head).map(|((m, n), _)| (m.to_owned(), n.to_owned()))
        else {
            return false;
        };
        let others: Vec<&Instance> = others
            .iter()
            .filter(|i| split(&i.head).is_some_and(|((m, n), _)| m == cm && n == cn))
            .collect();
        for other in others {
            let names: Vec<String> = other.vars.iter().map(|v| v.name.clone()).collect();
            let theirs = rename(&other.head, &names);
            let Some((_, theirs)) = split(&theirs) else {
                continue;
            };
            let Some((_, raw_theirs)) = split(&other.head) else {
                continue;
            };
            let raw_theirs: Vec<Type> = raw_theirs.into_iter().cloned().collect();
            let this_module = self.env.module.clone();
            let from = |other: &Instance| {
                if other.module == this_module {
                    String::new()
                } else {
                    format!(" of module `{}`", other.module)
                }
            };
            let mut disagreement = None;
            let mut incompatible = false;
            for fd in &info.fundeps {
                let mut subst = Subst::new();
                let same = fd
                    .from
                    .iter()
                    .all(|&i| unify_heads(&args[i], theirs[i], &mut subst));
                if !same {
                    continue;
                }
                if disagreement.is_none()
                    && fd
                        .to
                        .iter()
                        .any(|&j| resolve(&args[j], &subst) != resolve(theirs[j], &subst))
                {
                    disagreement = Some(fd);
                }
                if !fd
                    .to
                    .iter()
                    .all(|&j| unify_heads(&args[j], theirs[j], &mut subst))
                {
                    incompatible = true;
                    break;
                }
            }
            if !incompatible
                && let Some(common_ty) = self.heads_overlap_k1_prime(
                    (&cm, &cn),
                    &instance.vars,
                    args,
                    &other.vars,
                    &raw_theirs,
                )
            {
                let common = self.show(&common_ty);
                self.error(
                    codes::C003,
                    span,
                    format!(
                        "`{name}`{} overlaps `{}`{}: both apply to `{common}`, and instances may not overlap",
                        from(instance),
                        other.name,
                        from(other)
                    ),
                );
                return true;
            }
            if let Some(fd) = disagreement {
                let dep = fundep_text(&info.params, fd);
                self.error(
                    codes::C004,
                    span,
                    format!(
                        "`{name}`{} and `{}`{} break the functional dependency `{dep}`: the same types determine different ones",
                        from(instance),
                        other.name,
                        from(other)
                    ),
                );
                return true;
            }
        }
        false
    }
}
