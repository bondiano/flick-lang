#[derive(Default)]
struct DenseState {
    tokens: Vec<usize>,
    defined: Vec<bool>,
    reps: Vec<ValueRep>,
    live_count: usize,
    tok_trail: Vec<(u32, usize)>,
    def_trail: Vec<u32>,
    rep_trail: Vec<(u32, ValueRep)>,
}

impl DenseState {
    fn reset(&mut self, cap: usize) {
        self.tokens.clear();
        self.tokens.resize(cap, 0);
        self.defined.clear();
        self.defined.resize(cap, false);
        self.reps.clear();
        self.reps.resize(cap, ValueRep::Cell);
        self.live_count = 0;
        self.tok_trail.clear();
        self.def_trail.clear();
        self.rep_trail.clear();
    }

    fn set_tok(&mut self, local: Local, new_val: usize, record: bool) {
        let old = self.tokens[local as usize];
        if record {
            self.tok_trail.push((local, old));
        }
        if old == 0 && new_val > 0 {
            self.live_count += 1;
        } else if old > 0 && new_val == 0 {
            self.live_count -= 1;
        }
        self.tokens[local as usize] = new_val;
    }

    fn take(&mut self, local: Local, record: bool) -> Result<(), Error> {
        let old = self.tokens[local as usize];
        if old == 0 {
            return Err(Error::NoToken(local));
        }
        self.set_tok(local, old - 1, record);
        Ok(())
    }

    fn rewind(&mut self, mark: (usize, usize, usize, usize)) {
        for (l, old) in self.tok_trail.drain(mark.0..).rev() {
            self.tokens[l as usize] = old;
        }
        for l in self.def_trail.drain(mark.1..).rev() {
            self.defined[l as usize] = false;
        }
        for (l, old) in self.rep_trail.drain(mark.2..).rev() {
            self.reps[l as usize] = old;
        }
        self.live_count = mark.3;
    }
}

/// Checks token balance on every path, independently of the insertion
/// pass. It does not establish dynamic types, heap acyclicity, or that
/// source lowering preserves the source program's behavior.
pub fn validate(function: &Function) -> Result<(), Error> {
    validate_with_state(function, &mut DenseState::default())
}

fn validate_with_state(function: &Function, dense: &mut DenseState) -> Result<(), Error> {
    let mut max_local = 0u32;
    for &param in &function.params {
        max_local = max_local.max(param);
    }
    max_local_in_block(&function.body, &mut max_local);
    if max_local < 4096 {
        dense.reset((max_local as usize) + 1);
        for &param in &function.params {
            let i = param as usize;
            if dense.defined[i] {
                return Err(Error::DuplicateBinding(param));
            }
            dense.defined[i] = true;
            dense.tokens[i] = 1;
            dense.live_count += 1;
        }
        return check_dense(&function.body, dense, false);
    }
    let mut tokens = BTreeMap::new();
    let mut defined = BTreeSet::new();
    for &param in &function.params {
        bind(param, &mut tokens, &mut defined)?;
    }
    check(&function.body, tokens, defined, BTreeMap::new())
}

fn max_local_in_block(block: &Block, max_local: &mut u32) {
    for instr in &block.instructions {
        match instr {
            Instruction::Let { binding, value } => {
                *max_local = (*max_local).max(*binding);
                if let Some(b) = value.borrowed() {
                    *max_local = (*max_local).max(b);
                }
                for c in value.consumed() {
                    *max_local = (*max_local).max(c);
                }
            }
            Instruction::Dup(l) | Instruction::Drop(l) => {
                *max_local = (*max_local).max(*l);
            }
        }
    }
    match &block.exit {
        Exit::Return(l) => *max_local = (*max_local).max(*l),
        Exit::Branch {
            condition,
            then_,
            else_,
        } => {
            *max_local = (*max_local).max(*condition);
            max_local_in_block(then_, max_local);
            max_local_in_block(else_, max_local);
        }
    }
}

fn validate_operation_shape(value: &Operation) -> Result<(), Error> {
    if let Operation::Handle { effects, .. } = value {
        handlers::validate(effects)?;
    }
    if let Operation::Match { pattern, .. } = value {
        pattern_bindings(pattern)?;
    }
    if let Operation::ConstructWithDicts {
        tag, fields, dicts, ..
    }
    | Operation::ReuseWithDicts {
        tag, fields, dicts, ..
    } = value
    {
        fields
            .len()
            .checked_add(dicts.len())
            .ok_or(Error::ConstructorFieldOverflow)?;
        if !dicts.is_empty() && matches!(tag.as_str(), "$tuple" | "$list" | "$match") {
            return Err(Error::ReservedConstructorEvidence(tag.clone()));
        }
    }
    Ok(())
}

fn check_dense(block: &Block, st: &mut DenseState, record: bool) -> Result<(), Error> {
    for instruction in &block.instructions {
        match instruction {
            Instruction::Let { binding, value } => {
                validate_operation_shape(value)?;
                match value {
                    Operation::DropReuse(object) | Operation::ReuseRecord { object, .. }
                        if !st.reps[*object as usize].is_cell() =>
                    {
                        return Err(Error::AggregateReuseCandidate(*object));
                    }
                    Operation::Reuse { object, rep, .. }
                    | Operation::ReuseWithDicts { object, rep, .. }
                        if !rep.is_cell() || !st.reps[*object as usize].is_cell() =>
                    {
                        return Err(Error::AggregateReuseCandidate(*object));
                    }
                    Operation::Project { object, rep, .. } | Operation::Match { object, rep, .. }
                        if !rep.is_cell() =>
                    {
                        let slot = st.reps[*object as usize];
                        if slot.is_cell() {
                            if record {
                                st.rep_trail.push((*object, slot));
                            }
                            st.reps[*object as usize] = *rep;
                        }
                    }
                    _ => {}
                }
                if let Some(local) = value.borrowed()
                    && st.tokens[local as usize] == 0
                {
                    return Err(Error::NoToken(local));
                }
                for local in value.consumed() {
                    st.take(local, record)?;
                }
                let bi = *binding as usize;
                if st.defined[bi] {
                    return Err(Error::DuplicateBinding(*binding));
                }
                st.defined[bi] = true;
                if record {
                    st.def_trail.push(*binding);
                }
                st.set_tok(*binding, 1, record);
                if let Some(rep) = value.result_rep() {
                    if record {
                        st.rep_trail.push((*binding, st.reps[bi]));
                    }
                    st.reps[bi] = rep;
                }
            }
            Instruction::Dup(local) => {
                let c = st.tokens[*local as usize];
                if c == 0 {
                    return Err(Error::NoToken(*local));
                }
                st.set_tok(*local, c + 1, record);
            }
            Instruction::Drop(local) => st.take(*local, record)?,
        }
    }
    match &block.exit {
        Exit::Return(local) => {
            st.take(*local, record)?;
            if st.live_count == 0 {
                Ok(())
            } else {
                let leftover = st
                    .tokens
                    .iter()
                    .enumerate()
                    .filter_map(|(i, &c)| {
                        (c > 0).then_some((Local::try_from(i).unwrap_or(u32::MAX), c))
                    })
                    .collect();
                Err(Error::Leftover(leftover))
            }
        }
        Exit::Branch {
            condition,
            then_,
            else_,
        } => {
            st.take(*condition, record)?;
            let mark = (
                st.tok_trail.len(),
                st.def_trail.len(),
                st.rep_trail.len(),
                st.live_count,
            );
            check_dense(then_, st, true)?;
            st.rewind(mark);
            check_dense(else_, st, record)
        }
    }
}

/// Checks every code body and symbol/arity edge, including unselected
/// branches, before the counted interpreter mutates its heap.
pub fn validate_program(program: &Program) -> Result<(), Error> {
    let empty = BTreeSet::new();
    validate_program_with_externals(program, &empty)
}

/// Checks every code body and symbol/arity edge of `program`, permitting
/// `Operation::Global` references to `external_globals` already resident in a
/// live VM session.
pub fn validate_program_with_externals(
    program: &Program,
    external_globals: &BTreeSet<Name>,
) -> Result<(), Error> {
    program.validate_evidence()?;
    c_struct_layouts(&program.c_structs)?;
    let mut own_globals = HashSet::with_capacity(program.globals.len());
    let mut globals: HashSet<&Name> =
        HashSet::with_capacity(program.globals.len() + external_globals.len());
    globals.extend(external_globals.iter());
    for global in &program.globals {
        if !own_globals.insert(&global.name) {
            return Err(Error::DuplicateGlobal(global.name.clone()));
        }
        globals.insert(&global.name);
        code_arity(program, global.initializer, 0)?;
    }
    for demand in &program.no_alloc {
        if !program.functions.contains_key(&demand.code) {
            return Err(Error::UnknownCode(demand.code));
        }
    }
    let mut dense = DenseState::default();
    for (&code, function) in &program.functions {
        validate_with_state(function, &mut dense)
            .and_then(|()| symbols(&function.body, program, &globals))
            .map_err(|error| Error::InCode {
                code,
                error: Box::new(error),
            })?;
    }
    Ok(())
}

fn code_arity(program: &Program, code: CodeId, actual: usize) -> Result<(), Error> {
    let function = program
        .functions
        .get(&code)
        .ok_or(Error::UnknownCode(code))?;
    if function.params.len() == actual {
        Ok(())
    } else {
        Err(Error::Arity {
            code,
            expected: function.params.len(),
            actual,
        })
    }
}

fn symbols(block: &Block, program: &Program, globals: &HashSet<&Name>) -> Result<(), Error> {
    for instruction in &block.instructions {
        if let Instruction::Let { value, .. } = instruction {
            match value {
                Operation::Closure { code, .. }
                | Operation::Task { code, .. }
                | Operation::GenerateLazy { code, .. } => {
                    code_arity(program, *code, 2)?;
                }
                Operation::Call { code, args }
                | Operation::Within { code, args, .. }
                | Operation::WithOwnerEvidence { code, args, .. }
                | Operation::Loop { code, args, .. }
                | Operation::FunctionBoundary { code, args }
                | Operation::GenerateStrict { code, args } => {
                    code_arity(program, *code, args.len())?;
                }
                Operation::Global(name) if !globals.contains(name) => {
                    return Err(Error::UnknownGlobal(name.clone()));
                }
                Operation::Intrinsic { kind, args } if args.len() != kind.arity() => {
                    return Err(Error::IntrinsicArity {
                        kind: *kind,
                        actual: args.len(),
                    });
                }
                Operation::Construct {
                    tag, fields, rep, ..
                }
                | Operation::ConstructWithDicts {
                    tag, fields, rep, ..
                } if !rep.is_cell() && !rep.is_aggregate() => {
                    let layout = c_struct_of(program, *rep)?;
                    let fits = matches!(&layout.form, CStructForm::Tagged { tag: own } if own == tag)
                        && layout.fields.len() == fields.len()
                        && !matches!(value, Operation::ConstructWithDicts { dicts, .. } if !dicts.is_empty());
                    if !fits {
                        return Err(Error::CStructMismatch(tag.clone()));
                    }
                }
                Operation::Record { fields, rep } if !rep.is_cell() && !rep.is_aggregate() => {
                    let labels = match &c_struct_of(program, *rep)?.form {
                        CStructForm::TaggedRecord { labels, .. }
                        | CStructForm::Record { labels, .. } => labels,
                        CStructForm::Tagged { tag } => return Err(Error::CStructMismatch(tag.clone())),
                    };
                    if !fields.iter().map(|(label, _)| label).eq(labels.iter()) {
                        return Err(Error::CStructMismatch(labels.join(",")));
                    }
                }
                Operation::Project { rep, .. }
                | Operation::Match { rep, .. }
                | Operation::Reuse { rep, .. }
                | Operation::ReuseWithDicts { rep, .. } => {
                    if rep.c_struct().is_some() {
                        c_struct_of(program, *rep)?;
                    }
                }
                Operation::ForeignCall { spec, args } if args.len() != spec.expected_args() => {
                    return Err(Error::ForeignArity {
                        name: spec.name.clone(),
                        expected: spec.expected_args(),
                        actual: args.len(),
                    });
                }
                _ => {}
            }
        }
    }
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        symbols(then_, program, globals)?;
        symbols(else_, program, globals)?;
    }
    Ok(())
}

fn bind(
    local: Local,
    tokens: &mut BTreeMap<Local, usize>,
    defined: &mut BTreeSet<Local>,
) -> Result<(), Error> {
    if !defined.insert(local) {
        return Err(Error::DuplicateBinding(local));
    }
    tokens.insert(local, 1);
    Ok(())
}

fn take(local: Local, tokens: &mut BTreeMap<Local, usize>) -> Result<(), Error> {
    let count = tokens.get_mut(&local).ok_or(Error::NoToken(local))?;
    *count -= 1;
    if *count == 0 {
        tokens.remove(&local);
    }
    Ok(())
}

fn check(
    block: &Block,
    mut tokens: BTreeMap<Local, usize>,
    mut defined: BTreeSet<Local>,
    mut reps: BTreeMap<Local, ValueRep>,
) -> Result<(), Error> {
    for instruction in &block.instructions {
        match instruction {
            Instruction::Let { binding, value } => {
                validate_operation_shape(value)?;
                match value {
                    Operation::DropReuse(object) | Operation::ReuseRecord { object, .. }
                        if reps.get(object).is_some_and(|rep| !rep.is_cell()) =>
                    {
                        return Err(Error::AggregateReuseCandidate(*object));
                    }
                    Operation::Reuse { object, rep, .. }
                    | Operation::ReuseWithDicts { object, rep, .. }
                        if !rep.is_cell() || reps.get(object).is_some_and(|rep| !rep.is_cell()) =>
                    {
                        return Err(Error::AggregateReuseCandidate(*object));
                    }
                    Operation::Project { object, rep, .. } | Operation::Match { object, rep, .. }
                        if !rep.is_cell() =>
                    {
                        reps.entry(*object).or_insert(*rep);
                    }
                    _ => {}
                }
                if let Some(local) = value.borrowed()
                    && !tokens.contains_key(&local)
                {
                    return Err(Error::NoToken(local));
                }
                for local in value.consumed() {
                    take(local, &mut tokens)?;
                }
                bind(*binding, &mut tokens, &mut defined)?;
                if let Some(rep) = value.result_rep() {
                    reps.insert(*binding, rep);
                }
            }
            Instruction::Dup(local) => {
                *tokens.get_mut(local).ok_or(Error::NoToken(*local))? += 1;
            }
            Instruction::Drop(local) => take(*local, &mut tokens)?,
        }
    }
    match &block.exit {
        Exit::Return(local) => {
            take(*local, &mut tokens)?;
            if tokens.is_empty() {
                Ok(())
            } else {
                Err(Error::Leftover(tokens.into_iter().collect()))
            }
        }
        Exit::Branch {
            condition,
            then_,
            else_,
        } => {
            take(*condition, &mut tokens)?;
            check(then_, tokens.clone(), defined.clone(), reps.clone())?;
            check(else_, tokens, defined, reps)
        }
    }
}

fn c_struct_of(program: &Program, rep: ValueRep) -> Result<&CStructLayout, Error> {
    let index = rep.c_struct().unwrap_or(u32::MAX);
    usize::try_from(index)
        .ok()
        .and_then(|index| program.c_structs.get(index))
        .ok_or(Error::UnknownCStruct(index))
}

/// Checks that each layout nests only earlier ones, so nesting is acyclic,
/// that its fields are aligned, inside it and apart, and that a record form
/// names one label per field and a tag has one layout.
fn c_struct_layouts(layouts: &[CStructLayout]) -> Result<(), Error> {
    let mut tags = BTreeSet::new();
    for (index, layout) in layouts.iter().enumerate() {
        let invalid = |reason| Error::InvalidCStruct { index, reason };
        if !layout.align.is_power_of_two() || layout.size % layout.align != 0 {
            return Err(invalid("its size is not a multiple of a power-of-two alignment"));
        }
        let mut spans = Vec::with_capacity(layout.fields.len());
        for field in &layout.fields {
            let (size, align) = match field.ty {
                CField::Struct(nested) => usize::try_from(nested)
                    .ok()
                    .filter(|&nested| nested < index)
                    .map(|nested| (layouts[nested].size, layouts[nested].align))
                    .ok_or(invalid("a nested struct does not come earlier in the table"))?,
                scalar => {
                    let size = scalar.scalar_size().unwrap_or(1);
                    (size, size)
                }
            };
            let end = field.offset.checked_add(size);
            if field.offset % align != 0 || align > layout.align || end.is_none_or(|end| end > layout.size) {
                return Err(invalid("a field is misaligned or outside the struct"));
            }
            spans.push((field.offset, field.offset + size));
        }
        spans.sort_unstable();
        if spans.windows(2).any(|pair| pair[0].1 > pair[1].0) {
            return Err(invalid("two fields overlap"));
        }
        let fresh = match &layout.form {
            CStructForm::Tagged { tag } => tags.insert(tag.as_str()),
            CStructForm::TaggedRecord { tag, labels } => {
                labels.len() == layout.fields.len() && tags.insert(tag.as_str())
            }
            CStructForm::Record { name, labels } => {
                labels.len() == layout.fields.len() && tags.insert(name.as_str())
            }
        };
        if !fresh {
            return Err(invalid("its tag or type has another layout, or its labels do not match its fields"));
        }
    }
    Ok(())
}
