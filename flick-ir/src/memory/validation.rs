/// Checks token balance on every path, independently of the insertion
/// pass. It does not establish dynamic types, heap acyclicity, or that
/// source lowering preserves the source program's behavior.
pub fn validate(function: &Function) -> Result<(), Error> {
    let mut tokens = BTreeMap::new();
    let mut defined = BTreeSet::new();
    for &param in &function.params {
        bind(param, &mut tokens, &mut defined)?;
    }
    check(&function.body, tokens, defined, BTreeMap::new())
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
    let mut own_globals = BTreeSet::new();
    let mut globals: BTreeSet<&Name> = external_globals.iter().collect();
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
    for (&code, function) in &program.functions {
        validate(function)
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

fn symbols(block: &Block, program: &Program, globals: &BTreeSet<&Name>) -> Result<(), Error> {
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
