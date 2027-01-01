#[cfg(not(target_arch = "wasm32"))]
use std::sync::OnceLock;

#[cfg(not(target_arch = "wasm32"))]
use flick_ir::IrType;

/// The ownership plans of the modules whose definitions update records, each
/// made when the first of those is lowered.
#[cfg(not(target_arch = "wasm32"))]
struct OwnershipPlans<'a> {
    modules: HashMap<&'a str, (&'a Module, OnceLock<ModuleOwnershipPlan>)>,
    /// Where the looks at other modules of the project are noted, when they are.
    others: Option<&'a apart::Others<'a>>,
}

#[cfg(not(target_arch = "wasm32"))]
impl<'a> OwnershipPlans<'a> {
    fn new(modules: &[&'a Module], others: Option<&'a apart::Others<'a>>) -> Self {
        let none_made = |&module: &&'a Module| (module.name.as_str(), (module, OnceLock::new()));
        Self {
            modules: modules.iter().map(none_made).collect(),
            others,
        }
    }

    fn of(&self, module: &str) -> Option<&ModuleOwnershipPlan> {
        let (module, plan) = self.modules.get(module)?;
        let imported = |other: &str, item: &str| {
            let of_project = self.others.and_then(|o| o.read(&module.name, other, item));
            let exports = match of_project {
                Some(exports) => exports,
                None => &self.modules.get(other)?.0.exports,
            };
            (exports.values.iter().find(|value| value.name == item))?.ownership.clone()
        };
        Some(plan.get_or_init(|| ModuleOwnershipPlan::for_module(module, &imported)))
    }
}

impl Lower<'_> {
    fn record_overlay(
        &mut self,
        expr: &Expr,
        left: &Expr,
        right: &Expr,
        env: &Env,
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        #[cfg(not(target_arch = "wasm32"))]
        if let Some(fields) = overlay_update_fields(left, right) {
            return self.lower_record_update(expr, left, fields, env, block, span);
        }
        let _ = expr;
        let left = self.expr(left, env, block)?;
        let right = self.expr(right, env, block)?;
        block.emit(
            Operation::Intrinsic {
                kind: Intrinsic::RecordOverlay,
                args: vec![left, right],
            },
            span,
        )
    }

    fn lower_record_update(
        &mut self,
        expr: &Expr,
        object: &Expr,
        fields: &[(String, Expr)],
        env: &Env,
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        #[cfg(not(target_arch = "wasm32"))]
        if self.cx.enable_reuse && self.optimize_body()
            && let Some(owner_name) = self.debug_owner.clone()
            && let Some(plan) = self.cx
                .ownership_plans
                .of(&owner_name.module)
                .and_then(|p| p.exclusive_update(expr))
                .cloned()
            && let Some(IrType::Record {
                fields: shape,
                tail: None,
            }) = object.ty.as_deref().or(expr.ty.as_deref())
            && fields
                .iter()
                .all(|(label, _)| shape.iter().any(|(s, _)| s == label))
        {
            let base = self.expr(object, env, block)?;
            let mut replacements: HashMap<&str, Local> = HashMap::with_capacity(fields.len());
            for (label, value) in fields {
                replacements.insert(label.as_str(), self.expr(value, env, block)?);
            }
            let mut rebuilt = Vec::with_capacity(shape.len());
            for (label, _) in shape {
                let val = if let Some(&v) = replacements.get(label.as_str()) {
                    v
                } else {
                    block.emit(
                        Operation::Field {
                            object: base,
                            field: label.clone(),
                        },
                        span,
                    )?
                };
                rebuilt.push((label.clone(), val));
            }
            flick_ir::sort_by_utf16(&mut rebuilt, |(name, _)| name);
            let res = block.emit(Operation::Record { fields: rebuilt, rep: ValueRep::Cell }, span)?;
            block.record_ownership(
                res,
                &flick_ir::OwnershipEvidence {
                    version: flick_ir::OWNERSHIP_EVIDENCE_VERSION,
                    item: owner_name.name,
                    fact: plan.fact,
                    site: flick_ir::OwnershipSite::RecordUpdate {
                        binding: plan.binding,
                        fields: plan.fields,
                    },
                    required_capability: None,
                },
            );
            return Ok(res);
        }
        #[cfg(target_arch = "wasm32")]
        let _ = expr;
        let object = self.expr(object, env, block)?;
        let fields = fields
            .iter()
            .map(|(label, value)| Ok((label.clone(), self.expr(value, env, block)?)))
            .collect::<Result<_, LowerError>>()?;
        block.emit(Operation::Update { object, fields }, span)
    }
}

/// Same-type replacements preserve the record's layout and can reuse its cell.
/// Missing metadata, open rows and extensions keep the general overlay operation.
#[cfg(not(target_arch = "wasm32"))]
fn overlay_update_fields<'a>(left: &Expr, right: &'a Expr) -> Option<&'a [(String, Expr)]> {
    let ExprKind::Record(replacements) = &right.kind else {
        return None;
    };
    let IrType::Record { fields, tail: None } = left.ty.as_deref()? else {
        return None;
    };
    replacements
        .iter()
        .all(|(label, value)| {
            value.ty.as_ref().is_some_and(|ty| {
                fields
                    .iter()
                    .any(|(existing, field_ty)| existing == label && field_ty == ty)
            })
        })
        .then_some(replacements)
}
