use flick_vm_core::record_shapes::{canonical_record_key_cmp, sort_strings_utf16};

#[cfg_attr(target_arch = "wasm32", inline(never))]
fn sort_record_entries(out: &mut [(String, Value)]) {
    let n = out.len();
    let mut gap = 1usize;
    while gap < n / 3 {
        gap = gap * 3 + 1;
    }
    while gap > 0 {
        for i in gap..n {
            let mut j = i;
            while j >= gap && canonical_record_key_cmp(&out[j - gap].0, &out[j].0).is_gt() {
                out.swap(j - gap, j);
                j -= gap;
            }
        }
        gap /= 3;
    }
}

fn list_range(
    heap: &mut Heap,
    from: &Value,
    until: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let (Value::Int(from), Value::Int(until)) = (from, until) else {
        return Err(Error::ExpectedInt);
    };
    if *from >= *until {
        charge(fuel, 1)?;
        return heap.construct("$list", Vec::new());
    }
    let count =
        usize::try_from(i64::from(*until) - i64::from(*from)).map_err(|_| Error::OutOfFuel)?;
    charge(fuel, count.saturating_add(1))?;
    let fields: Vec<Value> = (*from..*until).map(Value::Int).collect();
    heap.construct("$list", fields)
}

fn record_get(
    heap: &mut Heap,
    label: &Value,
    record: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let name = heap.label_str(label)?.to_owned();
    charge(fuel, name.len().saturating_add(1))?;
    heap.project_named(record, &name)
}

fn record_extend(
    heap: &mut Heap,
    label: &Value,
    value: &Value,
    record: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let name = heap.label_str(label)?.to_owned();
    let Value::Object(token) = record else {
        return Err(Error::ExpectedRecord);
    };
    let existing: Vec<(String, Value)> = {
        let Data::Record(fields) = &heap.object(token.id())?.data else {
            return Err(Error::ExpectedRecord);
        };
        if let Some(shape) = fields.shape().cloned() {
            return heap.edit_record_shape(token.id(), &shape, &name, Some(value), fuel);
        }
        if fields.iter().any(|(k, _)| k == &name) {
            return Err(Error::DuplicateField(name));
        }
        charge(fuel, fields.len().saturating_add(2))?;
        fields
            .iter()
            .map(|(k, v)| (k.clone(), v.representation()))
            .collect()
    };
    let mut out = Vec::with_capacity(existing.len() + 1);
    for (k, v) in existing {
        match heap.dup(&v) {
            Ok(owned) => out.push((k, owned)),
            Err(err) => {
                heap.drop_values(out.into_iter().map(|(_, v)| v).collect())?;
                return Err(err);
            }
        }
    }
    match heap.dup(value) {
        Ok(owned) => out.push((name, owned)),
        Err(err) => {
            heap.drop_values(out.into_iter().map(|(_, v)| v).collect())?;
            return Err(err);
        }
    }
    sort_record_entries(&mut out);
    heap.record(out)
}

fn record_remove(
    heap: &mut Heap,
    label: &Value,
    record: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let name = heap.label_str(label)?.to_owned();
    let Value::Object(token) = record else {
        return Err(Error::ExpectedRecord);
    };
    let kept: Vec<(String, Value)> = {
        let Data::Record(fields) = &heap.object(token.id())?.data else {
            return Err(Error::ExpectedRecord);
        };
        if let Some(shape) = fields.shape().cloned() {
            return heap.edit_record_shape(token.id(), &shape, &name, None, fuel);
        }
        charge(fuel, fields.len().saturating_add(1))?;
        fields
            .iter()
            .filter(|(k, _)| *k != &name)
            .map(|(k, v)| (k.clone(), v.representation()))
            .collect()
    };
    let mut out = Vec::with_capacity(kept.len());
    for (k, v) in kept {
        match heap.dup(&v) {
            Ok(owned) => out.push((k, owned)),
            Err(err) => {
                heap.drop_values(out.into_iter().map(|(_, v)| v).collect())?;
                return Err(err);
            }
        }
    }
    sort_record_entries(&mut out);
    heap.record(out)
}

fn record_project(
    heap: &mut Heap,
    labels_list: &Value,
    record: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let (backing, offset, len) = heap.list_view(labels_list)?;
    charge(fuel, len.saturating_add(1))?;
    let mut names = Vec::with_capacity(len);
    for idx in offset..offset + len {
        let Data::Tagged { fields, .. } = &heap.object(backing)?.data else {
            return Err(Error::PatternKind("list"));
        };
        names.push(heap.string(&fields[idx])?.to_owned());
    }
    let mut out = Vec::with_capacity(names.len());
    for name in names {
        match heap.project_named(record, &name) {
            Ok(val) => out.push((name, val)),
            Err(err) => {
                heap.drop_values(out.into_iter().map(|(_, v)| v).collect())?;
                return Err(err);
            }
        }
    }
    sort_record_entries(&mut out);
    heap.record(out)
}

fn record_merge_disjoint(
    heap: &mut Heap,
    left: &Value,
    right: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let (Value::Object(l_tok), Value::Object(r_tok)) = (left, right) else {
        return Err(Error::ExpectedRecord);
    };
    let pairs: Vec<(String, Value)> = {
        let (Data::Record(lf), Data::Record(rf)) =
            (&heap.object(l_tok.id())?.data, &heap.object(r_tok.id())?.data)
        else {
            return Err(Error::ExpectedRecord);
        };
        charge(fuel, lf.len().saturating_add(rf.len()).saturating_add(1))?;
        let mut seen = BTreeSet::new();
        let mut collected = Vec::with_capacity(lf.len() + rf.len());
        for (k, v) in lf.iter().chain(rf.iter()) {
            if !seen.insert(k.as_str()) {
                return Err(Error::DuplicateField(k.clone()));
            }
            collected.push((k.clone(), v.representation()));
        }
        collected
    };
    let mut out = Vec::with_capacity(pairs.len());
    for (k, v) in pairs {
        match heap.dup(&v) {
            Ok(owned) => out.push((k, owned)),
            Err(err) => {
                heap.drop_values(out.into_iter().map(|(_, v)| v).collect())?;
                return Err(err);
            }
        }
    }
    sort_record_entries(&mut out);
    heap.record(out)
}

fn record_overlay(
    heap: &mut Heap,
    left: &Value,
    right: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let (Value::Object(left), Value::Object(right)) = (left, right) else {
        return Err(Error::ExpectedRecord);
    };
    let pairs = {
        let (Data::Record(left), Data::Record(right)) =
            (&heap.object(left.id())?.data, &heap.object(right.id())?.data)
        else {
            return Err(Error::ExpectedRecord);
        };
        charge(
            fuel,
            left.len().saturating_add(right.len()).saturating_add(1),
        )?;
        let replaced: BTreeSet<&str> = right.iter().map(|(label, _)| label.as_str()).collect();
        left.iter()
            .filter(|(label, _)| !replaced.contains(label.as_str()))
            .chain(right)
            .map(|(label, value)| (label.clone(), value.representation()))
            .collect::<Vec<_>>()
    };
    let mut fields = Vec::with_capacity(pairs.len());
    for (label, value) in pairs {
        match heap.dup(&value) {
            Ok(value) => fields.push((label, value)),
            Err(error) => {
                heap.drop_values(fields.into_iter().map(|(_, value)| value).collect())?;
                return Err(error);
            }
        }
    }
    sort_record_entries(&mut fields);
    heap.record(fields)
}

fn record_labels(heap: &mut Heap, record: &Value, fuel: Fuel<'_>) -> Result<Value, Error> {
    let Value::Object(token) = record else {
        return Err(Error::ExpectedRecord);
    };
    let mut labels: Vec<String> = {
        let Data::Record(fields) = &heap.object(token.id())?.data else {
            return Err(Error::ExpectedRecord);
        };
        charge(fuel, fields.len().saturating_add(1))?;
        fields.iter().map(|(k, _)| k.clone()).collect()
    };
    sort_strings_utf16(&mut labels);
    let mut values = Vec::with_capacity(labels.len());
    for label in labels {
        match heap.literal(&Lit::String(label)) {
            Ok(v) => values.push(v),
            Err(err) => {
                heap.drop_values(values)?;
                return Err(err);
            }
        }
    }
    heap.construct("$list", values)
}

fn exit_predicate(
    heap: &Heap,
    kind: Intrinsic,
    exit: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    charge(fuel, 1)?;
    let Value::Object(token) = exit else {
        return Err(Error::ExpectedExit);
    };
    let Data::Exit(data) = &heap.object(token.id())?.data else {
        return Err(Error::ExpectedExit);
    };
    let result = match (kind, data) {
        (Intrinsic::ExitIsSuccess, ExitData::Success(_))
        | (Intrinsic::ExitIsFailure, ExitData::Failure(_)) => true,
        (Intrinsic::ExitIsSuccess, ExitData::Failure(_))
        | (Intrinsic::ExitIsFailure | Intrinsic::ExitHasInterrupts, ExitData::Success(_)) => false,
        (Intrinsic::ExitHasInterrupts, ExitData::Failure(cause)) => {
            let Value::Object(cause_tok) = cause else {
                return Err(Error::ExpectedCause);
            };
            let Data::Cause(data) = &heap.object(cause_tok.id())?.data else {
                return Err(Error::ExpectedCause);
            };
            data.reasons
                .iter()
                .any(|r| matches!(r, StoredReason::Interrupt { .. }))
        }
        _ => unreachable!("exit predicate dispatch"),
    };
    Ok(Value::Bool(result))
}
