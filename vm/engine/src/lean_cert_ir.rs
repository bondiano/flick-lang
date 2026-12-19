//! Memory IR as Lean `Flick.MemoryMachine` terms for the translation certificate.
//!
//! The Lean machine is abstract: strings, tags, labels, names, patterns and
//! operators are numbered identities, every integer width is an `Int`, floats
//! and big integers are opaque identities, and an intrinsic is its
//! `IntrinsicKind`. Both sides of a certificate number identities through one
//! [`LeanIds`], so the program and its bytecode name every identity alike.

use std::collections::BTreeMap;
use std::fmt::{Debug, Display, Write as _};

use flick_core::ir::memory::{
    ArenaIntrinsic, Block, CellLayout, DictionaryEntry, Exit, Function, Instruction, Intrinsic,
    Local, LocalArrayIntrinsic as Array, Name, Operation, ValueRep,
};
use flick_core::ir::{Lit, Pat};
use flick_core::types::OpClass;

/// Numbers the identities a certificate mentions, in order of first use.
#[derive(Default)]
pub(super) struct LeanIds(BTreeMap<String, usize>);

impl LeanIds {
    pub(super) fn id(&mut self, key: impl Into<String>) -> usize {
        let next = self.0.len();
        *self.0.entry(key.into()).or_insert(next)
    }

    pub(super) fn name(&mut self, name: &Name) -> usize {
        self.id(format!("{}\u{0}{}", name.module, name.name))
    }

    pub(super) fn pattern(&mut self, pattern: &Pat) -> usize {
        self.id(format!("pattern {pattern:?}"))
    }

    pub(super) fn debug(&mut self, value: &impl Debug) -> usize {
        self.id(format!("{value:?}"))
    }

    pub(super) fn string(&mut self, value: &str) -> String {
        format!("(.str {})", self.id(format!("string {value}")))
    }

    pub(super) fn big_int(&mut self, value: &str) -> String {
        format!("(.str {})", self.id(format!("bigint {value}")))
    }

    pub(super) fn float(&mut self, bits: u64) -> String {
        format!("(.str {})", self.id(format!("f64 {bits}")))
    }

    pub(super) fn float32(&mut self, bits: u32) -> String {
        format!("(.str {})", self.id(format!("f32 {bits}")))
    }

    /// `IntrinsicKind` of `kind`, grouped exactly as `lean_rule_for_intrinsic`
    /// groups Lean rules.
    pub(super) fn intrinsic(&mut self, kind: Intrinsic) -> String {
        let tag = |ids: &mut Self, ctor: &str| format!("(.{ctor} {})", ids.debug(&kind));
        match kind {
            Intrinsic::LocalArray(op) => format!("(.localArray .{})", array_op(op)),
            Intrinsic::Arena(op) => format!("(.arena .{})", arena_op(op)),
            Intrinsic::RefMake => ".refMake".into(),
            Intrinsic::RefGet => ".refGet".into(),
            Intrinsic::RefSet => ".refSet".into(),
            Intrinsic::RefModify => ".refModify".into(),
            Intrinsic::RefSame => ".refSame".into(),
            Intrinsic::ScopeRun => ".scopeRun".into(),
            Intrinsic::ScopeCurrent => ".scopeCurrent".into(),
            Intrinsic::ScopeAddFinalizer => ".scopeAddFinalizer".into(),
            Intrinsic::ScopeAddFinalizerExit => ".scopeAddFinalizerExit".into(),
            Intrinsic::ScopeAddClose => ".scopeAddClose".into(),
            Intrinsic::AcquireRelease => ".acquireRelease".into(),
            Intrinsic::Bracket => ".bracket".into(),
            Intrinsic::Uninterruptible => ".uninterruptible".into(),
            Intrinsic::ArenaMake => ".arenaMake".into(),
            Intrinsic::ArenaAlloc => ".arenaAlloc".into(),
            Intrinsic::ArenaGet => ".arenaGet".into(),
            Intrinsic::Raise => ".raise".into(),
            Intrinsic::Try => ".try_".into(),
            Intrinsic::FromResult => ".fromResult".into(),
            Intrinsic::MatchFail => ".matchFail".into(),
            Intrinsic::EffectExit => ".effectExit".into(),
            Intrinsic::EffectDie => ".effectDie".into(),
            Intrinsic::EffectCatchDefect => ".effectCatchDefect".into(),
            Intrinsic::FailureRethrow => ".failureRethrow".into(),
            Intrinsic::LazyMake => ".lazyMake".into(),
            Intrinsic::LazyMakeLocal => ".lazyMakeLocal".into(),
            Intrinsic::LazyForce => ".lazyForce".into(),
            Intrinsic::LayerSucceed => ".layerSucceed".into(),
            Intrinsic::LayerRun => ".layerRun".into(),
            Intrinsic::LayerMerge => ".layerMerge".into(),
            Intrinsic::Async(_) | Intrinsic::Layer(_) | Intrinsic::Queue(_) => {
                tag(self, "asyncOther")
            }
            Intrinsic::PrintLine => ".hostPrint".into(),
            Intrinsic::Host(_) => tag(self, "hostPrimitive"),
            Intrinsic::HostService(_) => tag(self, "hostService"),
            Intrinsic::Cli(_) => tag(self, "cli"),
            Intrinsic::Show
            | Intrinsic::StringStartsWith
            | Intrinsic::StringIncludes
            | Intrinsic::PrimitiveCompare
            | Intrinsic::PrimitiveHash
            | Intrinsic::IntUnsafeDiv
            | Intrinsic::IntUnsafeRem
            | Intrinsic::StringLength
            | Intrinsic::NumberToFloat
            | Intrinsic::FloatMin
            | Intrinsic::FloatMax
            | Intrinsic::ArrayToList
            | Intrinsic::ToBigInt
            | Intrinsic::ListRange
            | Intrinsic::ListSortBy
            | Intrinsic::ListCallback(_)
            | Intrinsic::RecordGet
            | Intrinsic::RecordExtend
            | Intrinsic::RecordRemove
            | Intrinsic::RecordProject
            | Intrinsic::RecordMergeDisjoint
            | Intrinsic::RecordOverlay
            | Intrinsic::RecordLabels
            | Intrinsic::SeqOfList
            | Intrinsic::SeqToList
            | Intrinsic::ExitIsSuccess
            | Intrinsic::ExitIsFailure
            | Intrinsic::ExitHasInterrupts
            | Intrinsic::Int(_)
            | Intrinsic::FixedWidth(_)
            | Intrinsic::Float(_)
            | Intrinsic::BigInt(_)
            | Intrinsic::String(_)
            | Intrinsic::List(_)
            | Intrinsic::Record(_)
            | Intrinsic::Debug(_)
            | Intrinsic::Bytes(_)
            | Intrinsic::Hash(_)
            | Intrinsic::Hamt(_)
            | Intrinsic::Json(_)
            | Intrinsic::BigDecimal(_)
            | Intrinsic::RegExp(_)
            | Intrinsic::Duration(_)
            | Intrinsic::Outcome(_)
            | Intrinsic::Gen(_)
            | Intrinsic::Schema(_)
            | Intrinsic::JsonSchema(_)
            | Intrinsic::Path(_)
            | Intrinsic::DateTime(_)
            | Intrinsic::Cron(_)
            | Intrinsic::Graph(_)
            | Intrinsic::Crypto(_)
            | Intrinsic::Config(_)
            | Intrinsic::Arbitrary(_) => tag(self, "pure"),
        }
    }

    pub(super) fn lit(&mut self, lit: &Lit) -> String {
        match lit {
            Lit::Unit => ".unit".into(),
            Lit::Bool(v) => format!("(.bool {v})"),
            Lit::Int(v) => int(v),
            Lit::Int8(v) => int(v),
            Lit::Int16(v) => int(v),
            Lit::Int64(v) => int(v),
            Lit::UInt8(v) => int(v),
            Lit::UInt16(v) => int(v),
            Lit::UInt32(v) => int(v),
            Lit::UInt64(v) => int(v),
            Lit::Float(v) => self.float(v.to_bits()),
            Lit::Float32(v) => self.float32(v.to_bits()),
            Lit::BigInt(v) => self.big_int(v),
            Lit::String(v) => self.string(v),
        }
    }

    pub(super) fn layout(&mut self, layout: Option<&CellLayout>) -> String {
        layout.map_or_else(
            || "none".into(),
            |l| {
                let ownership = self.id(format!("ownership {}", l.ownership));
                format!("(some ⟨{}, {}, {ownership}⟩)", l.capacity, l.align)
            },
        )
    }

    fn labelled(&mut self, fields: &[(String, Local)]) -> String {
        list(
            fields
                .iter()
                .map(|(label, local)| format!("({}, {local})", self.id(label.as_str()))),
        )
    }

    /// The Lean `Function` for `function`.
    pub(super) fn function(&mut self, function: &Function) -> String {
        let mut out = format!("⟨{}, ", list(&function.params));
        self.block(&mut out, &function.body);
        out.push('⟩');
        out
    }

    fn block(&mut self, out: &mut String, block: &Block) {
        let instrs = list(
            block
                .instructions
                .iter()
                .map(|instruction| match instruction {
                    Instruction::Let { binding, value } => {
                        format!(".let_ {binding} ({})", self.operation(value))
                    }
                    Instruction::Dup(local) => format!(".dup {local}"),
                    Instruction::Drop(local) => format!(".drop {local}"),
                }),
        );
        let _ = write!(out, "(.mk {instrs} ");
        match &block.exit {
            Exit::Return(local) => {
                let _ = write!(out, "(.ret {local})");
            }
            Exit::Branch {
                condition,
                then_,
                else_,
            } => {
                let _ = write!(out, "(.branch {condition} ");
                self.block(out, then_);
                out.push(' ');
                self.block(out, else_);
                out.push(')');
            }
        }
        out.push(')');
    }

    #[allow(clippy::too_many_lines)]
    fn operation(&mut self, op: &Operation) -> String {
        match op {
            Operation::Literal(lit) => format!(".literal {}", self.lit(lit)),
            Operation::Construct {
                tag,
                fields,
                rep,
                layout,
            } => format!(
                ".construct {} {} {} {}",
                self.id(tag.as_str()),
                list(fields),
                value_rep(*rep),
                self.layout(layout.as_ref())
            ),
            Operation::ConstructWithDicts {
                tag,
                fields,
                dicts,
                rep,
                layout,
            } => format!(
                ".constructWithDicts {} {} {} {} {}",
                self.id(tag.as_str()),
                list(fields),
                list(dicts),
                value_rep(*rep),
                self.layout(layout.as_ref())
            ),
            Operation::Project { object, field, rep } => {
                format!(".project {object} {field} {}", value_rep(*rep))
            }
            Operation::Record { fields } => format!(".record {}", self.labelled(fields)),
            Operation::Field { object, field } => {
                format!(".field {object} {}", self.id(field.as_str()))
            }
            Operation::FieldSlot {
                object,
                field,
                slot,
            } => format!(".fieldSlot {object} {} {slot}", self.id(field.as_str())),
            Operation::Match {
                object,
                pattern,
                rep,
            } => format!(
                ".match_ {object} {} {}",
                self.pattern(pattern),
                value_rep(*rep)
            ),
            Operation::Update { object, fields } => {
                format!(".update {object} {}", self.labelled(fields))
            }
            Operation::Closure { code, captures } => format!(".closure {code} {}", list(captures)),
            Operation::Task { code, captures } => format!(".task {code} {}", list(captures)),
            Operation::Await(task) => format!(".await_ {task}"),
            Operation::Apply { function, argument } => format!(".apply {function} {argument}"),
            Operation::Call { code, args } => format!(".call {code} {}", list(args)),
            Operation::Within { owner, code, args } => {
                format!(".within {owner} {code} {}", list(args))
            }
            Operation::ReadOwnerEvidence => ".readOwnerEvidence".into(),
            Operation::WithOwnerEvidence { owner, code, args } => {
                format!(".withOwnerEvidence {owner} {code} {}", list(args))
            }
            Operation::Global(name) => format!(".global {}", self.name(name)),
            Operation::Binary { op, left, right } => {
                format!(".binary {} {left} {right}", self.debug(op))
            }
            Operation::Not(value) => format!(".not_ {value}"),
            Operation::Neg { num, value } => format!(".neg {} {value}", self.debug(num)),
            Operation::Intrinsic { kind, args } => {
                format!(".intrinsic {} {}", self.intrinsic(*kind), list(args))
            }
            Operation::DropReuse(object) => format!(".dropReuse {object}"),
            Operation::Reuse {
                object,
                tag,
                fields,
                rep,
                layout,
            } => format!(
                ".reuse {object} {} {} {} {}",
                self.id(tag.as_str()),
                list(fields),
                value_rep(*rep),
                self.layout(layout.as_ref())
            ),
            Operation::ReuseWithDicts {
                object,
                tag,
                fields,
                dicts,
                rep,
                layout,
            } => format!(
                ".reuseWithDicts {object} {} {} {} {} {}",
                self.id(tag.as_str()),
                list(fields),
                list(dicts),
                value_rep(*rep),
                self.layout(layout.as_ref())
            ),
            Operation::ReuseRecord { object, fields } => {
                format!(".reuseRecord {object} {}", self.labelled(fields))
            }
            Operation::BoxAggregate { value, layout } => {
                format!(".boxAggregate {value} {}", self.layout(layout.as_ref()))
            }
            Operation::UnboxBorrow { object } => format!(".unboxBorrow {object}"),
            Operation::UnboxConsume { object } => format!(".unboxConsume {object}"),
            Operation::Handle {
                body,
                effects,
                ret,
                errors,
            } => {
                let effects = list(effects.iter().map(|effect| {
                    let id = self.id(effect.effect.as_str());
                    let ops = list(effect.operations.iter().map(|op| {
                        self.handler_op(&effect.effect, &op.name, op.class, op.dicts, op.arity)
                            + &format!(", {}⟩", op.function)
                    }));
                    format!("⟨{id}, {ops}⟩")
                }));
                format!(".handle {body} {effects} {} {}", opt(*ret), opt(*errors))
            }
            Operation::Perform {
                effect,
                op,
                dicts,
                args,
            } => format!(
                ".perform {} {} {} {}",
                self.id(effect.as_str()),
                self.id(op.as_str()),
                list(dicts),
                list(args)
            ),
            Operation::ServiceTag(key) => format!(".serviceTag {}", self.id(key.as_str())),
            Operation::Dictionary { entries } => {
                let entries = list(entries.iter().map(|(field, entry)| {
                    let field = self.id(field.as_str());
                    match entry {
                        DictionaryEntry::Value(local) => format!("({field}, .val {local})"),
                        DictionaryEntry::Getter(local) => format!("({field}, .getter {local})"),
                    }
                }));
                format!(".dictionary {entries}")
            }
            Operation::Method { dictionary, field } => {
                format!(".method {dictionary} {}", self.id(field.as_str()))
            }
            Operation::Structure { object, expected } => {
                format!(".structure_ {object} {expected}")
            }
            Operation::RecoveryResult { selected } => format!(".recoveryResult {}", opt(*selected)),
            Operation::VarMake(value) => format!(".varMake {value}"),
            Operation::VarGet(var) => format!(".varGet {var}"),
            Operation::VarSet { var, value } => format!(".varSet {var} {value}"),
            Operation::Loop { id, code, args } => {
                format!(".loop_ {} {code} {}", self.id(id.as_str()), list(args))
            }
            Operation::LoopExit { id, value } => {
                format!(".loopExit {} {}", self.id(id.as_str()), opt(*value))
            }
            Operation::FunctionBoundary { code, args } => {
                format!(".functionBoundary {code} {}", list(args))
            }
            Operation::UnwrapOption(option) => format!(".unwrapOption {option}"),
            Operation::GenerateStrict { code, args } => {
                format!(".generateStrict {code} {}", list(args))
            }
            Operation::GenerateLazy {
                code,
                captures,
                limit,
                sync,
            } => format!(
                ".generateLazy {code} {} {} {sync}",
                list(captures),
                opt(*limit)
            ),
            Operation::Yield(value) => format!(".yield_ {value}"),
            Operation::SeqOpen(source) => format!(".seqOpen {source}"),
            Operation::SeqNext(iterator) => format!(".seqNext {iterator}"),
            Operation::Label(name) => format!(".label {}", self.id(name.as_str())),
            Operation::ForeignCall { spec, args } => format!(
                ".foreignCall {} {}",
                self.id(format!("foreign {}.{}", spec.module, spec.name)),
                list(args)
            ),
        }
    }

    /// A `HandlerOp` up to its function local or slot, which the caller appends.
    pub(super) fn handler_op(
        &mut self,
        effect: &str,
        name: &str,
        class: OpClass,
        dicts: usize,
        arity: usize,
    ) -> String {
        let class = match class {
            OpClass::Tail => ".tail",
            OpClass::Abort => ".abort",
            OpClass::Control => ".control",
        };
        format!(
            "⟨{}, {}, {class}, {dicts}, {arity}",
            self.id(effect),
            self.id(name)
        )
    }
}

/// A Lean `LitVal.int`; a negative literal needs its own parentheses.
pub(super) fn int(value: impl Display) -> String {
    let value = value.to_string();
    if value.starts_with('-') {
        format!("(.int ({value}))")
    } else {
        format!("(.int {value})")
    }
}

pub(super) const fn value_rep(rep: ValueRep) -> &'static str {
    match rep {
        ValueRep::Cell => ".cell",
        ValueRep::Aggregate => ".aggregate",
    }
}

/// A Lean list literal of `items`.
pub(super) fn list<T: Display>(items: impl IntoIterator<Item = T>) -> String {
    let mut out = String::from("[");
    for (index, item) in items.into_iter().enumerate() {
        if index > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "{item}");
    }
    out.push(']');
    out
}

/// A Lean `Option` literal.
pub(super) fn opt<T: Display>(value: Option<T>) -> String {
    value.map_or_else(|| "none".into(), |value| format!("(some {value})"))
}

fn arena_op(op: ArenaIntrinsic) -> &'static str {
    match op {
        ArenaIntrinsic::Support => "support",
        ArenaIntrinsic::MakeIn => "makeIn",
        ArenaIntrinsic::Remaining => "remaining",
        ArenaIntrinsic::Offset => "offset",
        ArenaIntrinsic::Place => "place",
        ArenaIntrinsic::BufferIn => "bufferIn",
        ArenaIntrinsic::Capacity => "capacity",
        ArenaIntrinsic::Read => "read",
        ArenaIntrinsic::Write => "write",
        ArenaIntrinsic::Elements => "elements",
        ArenaIntrinsic::Alignment => "alignment",
    }
}

fn array_op(op: Array) -> &'static str {
    match op {
        Array::Make => "make",
        Array::FromList => "fromList",
        Array::Length => "length",
        Array::Load => "load",
        Array::Store => "store",
        Array::ToList => "toList",
    }
}
