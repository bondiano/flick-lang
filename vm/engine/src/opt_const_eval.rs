//! Bounded pure compile-time evaluator and pool DAG interner shared by
//! closed-dictionary pooling and closure capture specialization (`#981`).

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::memory::{CellLayout, ValueRep};

use super::opcode::{Immediate, Instr, PoolEntry, PoolNodeKind, PoolVal, Prepared};

const MAX_EVAL_STEPS: usize = 4_096;
const MAX_CALL_DEPTH: usize = 16;

#[derive(Debug, Clone, PartialEq)]
pub(super) enum ConstVal {
    Immediate(Immediate),
    String(String),
    Closure {
        code: usize,
        captures: Vec<ConstVal>,
    },
    Dictionary {
        entries: Vec<(usize, bool, ConstVal)>,
    },
    Tagged {
        tag: usize,
        fields: Vec<ConstVal>,
        dicts: Vec<ConstVal>,
        rep: ValueRep,
        layout: Option<CellLayout>,
    },
    Record {
        fields: Vec<(String, ConstVal)>,
    },
}

impl ConstVal {
    pub(super) fn has_dict(&self) -> bool {
        match self {
            Self::Dictionary { .. } => true,
            Self::Closure { captures, .. } => captures.iter().any(Self::has_dict),
            Self::Tagged { fields, dicts, .. } => {
                fields.iter().chain(dicts.iter()).any(Self::has_dict)
            }
            Self::Record { fields } => fields.iter().any(|(_, v)| v.has_dict()),
            Self::Immediate(_) | Self::String(_) => false,
        }
    }

    pub(super) fn contains_aggregate(&self) -> bool {
        match self {
            Self::Tagged {
                rep, fields, dicts, ..
            } => {
                rep.is_aggregate()
                    || fields
                        .iter()
                        .chain(dicts.iter())
                        .any(Self::contains_aggregate)
            }
            Self::Closure { captures, .. } => captures.iter().any(Self::contains_aggregate),
            Self::Dictionary { entries } => entries.iter().any(|(_, _, v)| v.contains_aggregate()),
            Self::Record { fields } => fields.iter().any(|(_, v)| v.contains_aggregate()),
            Self::Immediate(_) | Self::String(_) => false,
        }
    }
}

pub(super) struct PoolInterner {
    pub(super) entries: Vec<PoolEntry>,
}

impl PoolInterner {
    pub(super) fn new(existing: Vec<PoolEntry>) -> Self {
        Self { entries: existing }
    }

    pub(super) fn intern_root(
        &mut self,
        val: &ConstVal,
        guards: &BTreeSet<(usize, usize)>,
    ) -> Option<usize> {
        let guard_vec: Vec<(usize, usize)> = guards.iter().copied().collect();
        match self.intern_val(val, &guard_vec) {
            PoolVal::Node(id) => Some(id),
            _ => None,
        }
    }

    pub(super) fn intern_val(&mut self, val: &ConstVal, guards: &[(usize, usize)]) -> PoolVal {
        let kind = match val {
            ConstVal::Immediate(imm) => return PoolVal::Immediate(*imm),
            ConstVal::String(s) => return PoolVal::String(s.clone()),
            ConstVal::Closure { code, captures } if captures.is_empty() => {
                return PoolVal::StaticClosure(*code);
            }
            ConstVal::Closure { code, captures } => PoolNodeKind::Closure {
                code: *code,
                captures: captures
                    .iter()
                    .map(|c| self.intern_val(c, guards))
                    .collect(),
            },
            ConstVal::Dictionary { entries } => PoolNodeKind::Dictionary {
                entries: entries
                    .iter()
                    .map(|(f, g, v)| (*f, *g, self.intern_val(v, guards)))
                    .collect(),
            },
            ConstVal::Tagged {
                tag,
                fields,
                dicts,
                rep,
                layout,
            } => PoolNodeKind::Tagged {
                tag: *tag,
                fields: fields.iter().map(|v| self.intern_val(v, guards)).collect(),
                dicts: dicts.iter().map(|v| self.intern_val(v, guards)).collect(),
                rep: *rep,
                layout: layout.clone(),
            },
            ConstVal::Record { fields } => PoolNodeKind::Record {
                fields: fields
                    .iter()
                    .map(|(k, v)| (k.clone(), self.intern_val(v, guards)))
                    .collect(),
            },
        };
        let candidate = PoolEntry {
            kind,
            guard_globals: guards.to_vec(),
        };
        if let Some(idx) = self.entries.iter().position(|e| e == &candidate) {
            return PoolVal::Node(idx);
        }
        let id = self.entries.len();
        self.entries.push(candidate);
        PoolVal::Node(id)
    }

    pub(super) fn intern_closure_or_dict_root(
        &mut self,
        val: &ConstVal,
        guards: &BTreeSet<(usize, usize)>,
    ) -> Option<usize> {
        if let ConstVal::Closure { code, captures } = val
            && captures.is_empty()
        {
            let guard_vec: Vec<(usize, usize)> = guards.iter().copied().collect();
            let candidate = PoolEntry {
                kind: PoolNodeKind::Closure {
                    code: *code,
                    captures: Vec::new(),
                },
                guard_globals: guard_vec,
            };
            if let Some(idx) = self.entries.iter().position(|e| e == &candidate) {
                return Some(idx);
            }
            let id = self.entries.len();
            self.entries.push(candidate);
            return Some(id);
        }
        self.intern_root(val, guards)
    }
}

pub(super) type GuardSet = BTreeSet<(usize, usize)>;
pub(super) type EvalOutcome = (ConstVal, GuardSet, bool);
pub(super) type GlobalEvalCache = BTreeMap<usize, Option<EvalOutcome>>;

pub(super) struct EvalCtx<'a> {
    pub(super) prepared: &'a Prepared,
    pub(super) global_cache: &'a mut GlobalEvalCache,
    pub(super) active_globals: BTreeSet<usize>,
    pub(super) steps: usize,
}

impl EvalCtx<'_> {
    fn tick(&mut self) -> Option<()> {
        if self.steps >= MAX_EVAL_STEPS {
            return None;
        }
        self.steps += 1;
        Some(())
    }

    fn eval_global(&mut self, g_idx: usize, depth: usize) -> Option<EvalOutcome> {
        if let Some(cached) = self.global_cache.get(&g_idx) {
            return cached.clone();
        }
        if !self.active_globals.insert(g_idx) {
            return None;
        }
        let init_code = *self.prepared.globals.get(g_idx)?;
        let res = self.eval_call(init_code, Vec::new(), depth + 1);
        self.active_globals.remove(&g_idx);
        let mapped = res.map(|(val, mut guards, dict_op)| {
            guards.insert((g_idx, init_code));
            let is_dict = dict_op || val.has_dict();
            (val, guards, is_dict)
        });
        self.global_cache.insert(g_idx, mapped.clone());
        mapped
    }

    fn eval_call(&mut self, code: usize, args: Vec<ConstVal>, depth: usize) -> Option<EvalOutcome> {
        if depth > MAX_CALL_DEPTH {
            return None;
        }
        let func = self.prepared.functions.get(code)?;
        if func.params.len() != args.len() {
            return None;
        }
        let mut regs: Vec<Option<ConstVal>> = vec![None; func.slots];
        for (&slot, val) in func.params.iter().zip(args) {
            regs[slot] = Some(val);
        }
        let mut guards = BTreeSet::new();
        let mut dict_ops = false;
        let mut pc = 0usize;
        while pc < func.instructions.len() {
            self.tick()?;
            let instr = &func.instructions[pc];
            match instr {
                Instr::Return { value } => {
                    let ret = regs.get_mut(*value)?.take()?;
                    if regs.iter().any(Option::is_some) {
                        return None;
                    }
                    return Some((ret, guards, dict_ops));
                }
                Instr::ReturnUnit => {
                    if regs.iter().any(Option::is_some) {
                        return None;
                    }
                    return Some((ConstVal::Immediate(Immediate::Unit), guards, dict_ops));
                }
                Instr::Branch {
                    condition,
                    then_pc,
                    else_pc,
                } => {
                    let ConstVal::Immediate(Immediate::Bool(b)) =
                        regs.get_mut(*condition)?.take()?
                    else {
                        return None;
                    };
                    pc = if b { *then_pc } else { *else_pc };
                }
                _ => {
                    self.step_pure_instr(instr, &mut regs, &mut guards, &mut dict_ops, depth)?;
                    pc += 1;
                }
            }
        }
        None
    }

    fn eval_apply(&mut self, callee: ConstVal, arg: ConstVal, depth: usize) -> Option<EvalOutcome> {
        let ConstVal::Closure { code, captures } = callee else {
            return None;
        };
        let call_args = vec![ConstVal::Closure { code, captures }, arg];
        self.eval_call(code, call_args, depth + 1)
    }

    #[allow(clippy::too_many_lines)]
    pub(super) fn step_pure_instr(
        &mut self,
        instr: &Instr,
        regs: &mut [Option<ConstVal>],
        guards: &mut BTreeSet<(usize, usize)>,
        dict_ops: &mut bool,
        depth: usize,
    ) -> Option<()> {
        match instr {
            Instr::Literal { dst, value } => {
                if regs[*dst].is_some() {
                    return None;
                }
                regs[*dst] = Some(ConstVal::Immediate(*value));
            }
            Instr::String { dst, value } => {
                if regs[*dst].is_some() {
                    return None;
                }
                regs[*dst] = Some(ConstVal::String(value.clone()));
            }
            Instr::Dup { src, dst } => {
                if regs[*dst].is_some() {
                    return None;
                }
                let cloned = regs[*src].clone()?;
                regs[*dst] = Some(cloned);
            }
            Instr::Drop { src } => {
                let _ = regs[*src].take()?;
            }
            Instr::Closure {
                dst,
                code,
                captures,
            } => {
                let mut caps = Vec::with_capacity(captures.len());
                for &slot in captures {
                    caps.push(regs[slot].take()?);
                }
                if regs[*dst].is_some() {
                    return None;
                }
                regs[*dst] = Some(ConstVal::Closure {
                    code: *code,
                    captures: caps,
                });
            }
            Instr::Dictionary { dst, entries } => {
                let mut seen = BTreeSet::new();
                for &(field_id, _, _) in entries {
                    let label = self.prepared.dictionary_label_ids.get(field_id)?;
                    if !seen.insert(label.raw()) {
                        return None;
                    }
                }
                let mut built = Vec::with_capacity(entries.len());
                for &(field_id, slot, is_getter) in entries {
                    built.push((field_id, is_getter, regs[slot].take()?));
                }
                if regs[*dst].is_some() {
                    return None;
                }
                *dict_ops = true;
                regs[*dst] = Some(ConstVal::Dictionary { entries: built });
            }
            Instr::Method {
                dst,
                dictionary,
                field,
            } => {
                let recv = regs[*dictionary].clone()?;
                let ConstVal::Dictionary { entries } = &recv else {
                    return None;
                };
                let target = self.prepared.dictionary_label_ids.get(*field)?;
                let (_, is_getter, entry_val) = entries
                    .iter()
                    .find(|(fid, _, _)| self.prepared.dictionary_label_ids[*fid] == *target)?
                    .clone();
                *dict_ops = true;
                let out = if is_getter {
                    let (applied, sub_guards, _) = self.eval_apply(entry_val, recv, depth)?;
                    guards.extend(sub_guards);
                    applied
                } else {
                    entry_val
                };
                regs[*dst] = Some(out);
            }
            Instr::Construct {
                dst,
                tag,
                fields,
                dicts,
                rep,
                layout,
            } => {
                let mut f_vals = Vec::with_capacity(fields.len());
                for &s in fields {
                    f_vals.push(regs[s].take()?);
                }
                let mut d_vals = Vec::with_capacity(dicts.len());
                for &s in dicts {
                    d_vals.push(regs[s].take()?);
                }
                if !d_vals.is_empty() {
                    *dict_ops = true;
                }
                regs[*dst] = Some(ConstVal::Tagged {
                    tag: *tag,
                    fields: f_vals,
                    dicts: d_vals,
                    rep: *rep,
                    layout: layout.as_deref().cloned(),
                });
            }
            Instr::Record { dst, fields, rep } => {
                // a pooled record has no rep, and a C struct must keep its C layout
                if !rep.is_cell() {
                    return None;
                }
                let mut seen = BTreeSet::new();
                let mut built = Vec::with_capacity(fields.len());
                for (name, slot) in fields {
                    if !seen.insert(name.as_str()) {
                        return None;
                    }
                    built.push((name.clone(), regs[*slot].take()?));
                }
                regs[*dst] = Some(ConstVal::Record { fields: built });
            }
            Instr::Project { dst, object, field } => {
                let val = project_const(regs[*object].as_ref()?, *field)?;
                regs[*dst] = Some(val);
            }
            Instr::ProjectOwned { dst, object, field } => {
                let recv = regs[*object].take()?;
                let val = project_const(&recv, *field)?;
                regs[*dst] = Some(val);
            }
            Instr::Field {
                dst, object, field, ..
            }
            | Instr::FieldSlot {
                dst, object, field, ..
            } => {
                let ConstVal::Record { fields } = regs[*object].as_ref()? else {
                    return None;
                };
                let (_, v) = fields.iter().find(|(k, _)| k == field)?;
                regs[*dst] = Some(v.clone());
            }
            Instr::Global { dst, global } => {
                let (val, g_guards, g_dict) = self.eval_global(*global, depth)?;
                guards.extend(g_guards);
                *dict_ops |= g_dict;
                regs[*dst] = Some(val);
            }
            Instr::Call { dst, code, args } | Instr::TailCall { dst, code, args } => {
                let mut call_args = Vec::with_capacity(args.len());
                for &s in args {
                    call_args.push(regs[s].take()?);
                }
                let (val, c_guards, c_dict) = self.eval_call(*code, call_args, depth + 1)?;
                guards.extend(c_guards);
                *dict_ops |= c_dict;
                regs[*dst] = Some(val);
            }
            Instr::Apply {
                dst,
                function,
                argument,
            }
            | Instr::TailApply {
                dst,
                function,
                argument,
            } => {
                let callee = regs[*function].take()?;
                let arg = regs[*argument].take()?;
                let (val, a_guards, a_dict) = self.eval_apply(callee, arg, depth)?;
                guards.extend(a_guards);
                *dict_ops |= a_dict;
                regs[*dst] = Some(val);
            }
            _ => return None,
        }
        Some(())
    }
}

fn project_const(recv: &ConstVal, index: usize) -> Option<ConstVal> {
    match recv {
        ConstVal::Tagged { fields, dicts, .. } => fields
            .get(index)
            .or_else(|| dicts.get(index - fields.len()))
            .cloned(),
        ConstVal::Closure { captures, .. } => captures.get(index).cloned(),
        _ => None,
    }
}
