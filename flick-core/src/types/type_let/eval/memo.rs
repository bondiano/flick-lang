//! Bounded closed-form memoization for `type let` reductions.
//!
//! The table belongs to the [`Fuel`] of one normalization: a hit is cheaper
//! than the calculation it stands for, so a table that outlived its goal would
//! let what was checked earlier decide whether a later goal fits its budget.
//!
//! Only strictly closed arguments (no metavariables, type variables, skolems,
//! errors, thunks, closures, or neutral calls) within a bounded key size and
//! closed normal results are cached. Stopped calculations (`Budget`,
//! `Cancelled`, `Stuck`, `Domain`, `Limit`) are never cached, so a stopped
//! reduction never certifies equality.

use std::sync::Arc;

use super::{Fuel, Stop};
use crate::types::ty::{Fun, Index, Type};
use crate::types::{Checker, Elem};

const MAX_MEMO_ENTRIES: usize = 4096;
/// Allocated by each goal that keeps a result.
const MEMO_BUCKETS: usize = 64;
/// Maximum total AST nodes across call arguments eligible for closed-form
/// memoization, preventing super-linear hashing/cloning on huge structures.
const MAX_MEMO_ARG_NODES: u32 = 256;

#[derive(Debug, Clone)]
struct MemoEntry {
    value: Type,
    nodes: u32,
    symbol_bytes: usize,
}

#[derive(Debug)]
struct MemoSlot {
    body_id: usize,
    args_hash: u64,
    args: Vec<Type>,
    entry: MemoEntry,
}

#[derive(Debug, Default)]
pub(super) struct EvalMemo {
    buckets: Vec<Vec<MemoSlot>>,
    len: usize,
}

fn bucket_index(body_id: usize, args_hash: u64) -> usize {
    let mask = (MEMO_BUCKETS - 1) as u64;
    let lo = usize::try_from(args_hash & mask).unwrap_or(0);
    let hi = usize::try_from((args_hash >> 16) & mask).unwrap_or(0);
    (lo ^ hi ^ (body_id >> 3)) & (MEMO_BUCKETS - 1)
}

impl EvalMemo {
    fn get(&self, body_id: usize, args_hash: u64, args: &[Type]) -> Option<&MemoEntry> {
        let bucket = self.buckets.get(bucket_index(body_id, args_hash))?;
        bucket
            .iter()
            .find(|slot| {
                slot.body_id == body_id
                    && slot.args_hash == args_hash
                    && slot.args.as_slice() == args
            })
            .map(|slot| &slot.entry)
    }

    fn insert(&mut self, key: MemoKey, entry: MemoEntry) {
        let MemoKey {
            body_id,
            args_hash,
            args,
        } = key;
        if self.buckets.is_empty() || self.len >= MAX_MEMO_ENTRIES {
            self.buckets = (0..MEMO_BUCKETS).map(|_| Vec::new()).collect();
            self.len = 0;
        }
        let bucket = &mut self.buckets[bucket_index(body_id, args_hash)];
        if bucket
            .iter()
            .any(|slot| slot.body_id == body_id && slot.args_hash == args_hash && slot.args == args)
        {
            return;
        }
        bucket.push(MemoSlot {
            body_id,
            args_hash,
            args,
            entry,
        });
        self.len += 1;
    }
}

pub(super) struct MemoKey {
    /// The address of the body, which the environment holds through the goal.
    body_id: usize,
    args_hash: u64,
    args: Vec<Type>,
}

pub(super) enum MemoProbe {
    Skip,
    Hit(Type),
    Miss(Option<MemoKey>),
}

impl Checker<'_> {
    pub(super) fn probe_memo(
        &self,
        fun: &Fun,
        args: &[Type],
        capture_miss: bool,
        fuel: &mut Fuel<'_>,
    ) -> Result<MemoProbe, Stop> {
        // the kernel replays the evidence without a table, so it holds each step
        if fuel.trace.is_some() {
            return Ok(MemoProbe::Skip);
        }
        let Fun::Let { module, name } = fun else {
            return Ok(MemoProbe::Skip);
        };
        if !capture_miss && fuel.memo.len == 0 {
            return Ok(MemoProbe::Skip);
        }
        let Some(body) = self.let_body(module, name) else {
            return Ok(MemoProbe::Skip);
        };
        let Some(args_hash) = bounded_closed_hash(args, MAX_MEMO_ARG_NODES) else {
            return Ok(MemoProbe::Skip);
        };
        let body_id = Arc::as_ptr(&body) as usize;
        if let Some(entry) = fuel.memo.get(body_id, args_hash, args).cloned() {
            fuel.step()?;
            fuel.record_memo_hit();
            fuel.charge_nodes(entry.nodes)?;
            fuel.stats.memo_nodes += entry.nodes;
            fuel.charge_symbol_bytes(0, entry.symbol_bytes)?;
            fuel.stats.memo_symbol_bytes += entry.symbol_bytes;
            return Ok(MemoProbe::Hit(entry.value));
        }
        fuel.record_memo_miss();
        let key = capture_miss.then(|| MemoKey {
            body_id,
            args_hash,
            args: args.to_vec(),
        });
        Ok(MemoProbe::Miss(key))
    }
}

/// Keeps `value` for `key`, or gives the key back when `value` is not closed.
pub(super) fn store_memo(key: MemoKey, value: &Type, fuel: &mut Fuel<'_>) -> Option<MemoKey> {
    let Some((nodes, symbol_bytes)) = closed_value_cost(value) else {
        return Some(key);
    };
    fuel.memo.insert(
        key,
        MemoEntry {
            value: value.clone(),
            nodes,
            symbol_bytes,
        },
    );
    None
}

/// Checks closedness and counts materialized nodes + symbol bytes in one walk.
fn closed_value_cost(ty: &Type) -> Option<(u32, usize)> {
    let mut closed = true;
    let mut nodes: u32 = 0;
    let mut symbol_bytes: usize = 0;
    ty.visit(&mut |t| {
        nodes = nodes.saturating_add(1);
        match t {
            Type::Meta(_) | Type::Var(_) | Type::Skolem(_) | Type::Error => closed = false,
            Type::Index(i) if matches!(**i, Index::Apply { .. }) => closed = false,
            Type::Symbol(s) => symbol_bytes = symbol_bytes.saturating_add(s.len()),
            _ => {}
        }
    });
    closed.then_some((nodes, symbol_bytes))
}

const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0100_0000_01b3;

fn mix_bytes(state: &mut u64, bytes: &[u8]) {
    for &b in bytes {
        *state ^= u64::from(b);
        *state = state.wrapping_mul(FNV_PRIME);
    }
}

fn mix_u64(state: &mut u64, v: u64) {
    mix_bytes(state, &v.to_le_bytes());
}

fn mix_str(state: &mut u64, s: &str) {
    mix_u64(state, s.len() as u64);
    mix_bytes(state, s.as_bytes());
}

fn mix_closed_elem(state: &mut u64, elem: &Elem) -> bool {
    match elem {
        Elem::Named(s) => {
            mix_str(state, s);
            true
        }
        Elem::Live => {
            mix_u64(state, 2);
            true
        }
        Elem::Provided(inner) => {
            mix_u64(state, 3);
            mix_closed_elem(state, inner)
        }
        Elem::ProvidedAny => {
            mix_u64(state, 4);
            true
        }
        Elem::Owner => {
            mix_u64(state, 5);
            true
        }
        // Capture/Service/Error entries hold open `Atom`s (`Var`/`Skolem`/`Meta`).
        Elem::Capture(_) | Elem::Service(_) | Elem::Error(_) => false,
    }
}

/// Single-pass closedness check + structural hash bounded to `budget` AST nodes.
/// Returns `None` if any node is open/unreduced or if the argument exceeds `budget`.
fn bounded_closed_hash(args: &[Type], mut budget: u32) -> Option<u64> {
    let mut h = FNV_OFFSET;
    mix_u64(&mut h, args.len() as u64);
    for arg in args {
        if !hash_closed_type(&mut h, arg, &mut budget) {
            return None;
        }
    }
    Some(h)
}

fn hash_closed_type(h: &mut u64, ty: &Type, budget: &mut u32) -> bool {
    let Some(rem) = budget.checked_sub(1) else {
        return false;
    };
    *budget = rem;
    match ty {
        Type::Meta(_) | Type::Var(_) | Type::Skolem(_) | Type::Error => return false,
        Type::Con { module, name } => {
            mix_str(h, module);
            mix_str(h, name);
            return true;
        }
        Type::Symbol(s) => {
            mix_str(h, s);
            return true;
        }
        Type::Record(row) | Type::Row(row) => {
            for (elem, _) in &row.entries {
                if !mix_closed_elem(h, elem) {
                    return false;
                }
            }
        }
        Type::Index(index) => match &**index {
            Index::Apply { .. } => return false,
            Index::Int(n) => {
                mix_bytes(h, &n.to_le_bytes());
                return true;
            }
            Index::Char(c) => {
                mix_u64(h, u64::from(u32::from(*c)));
                return true;
            }
            _ => {}
        },
        _ => {}
    }
    let mut ok = true;
    ty.for_each_child(&mut |child| {
        if ok && !hash_closed_type(h, child, budget) {
            ok = false;
        }
    });
    ok
}
