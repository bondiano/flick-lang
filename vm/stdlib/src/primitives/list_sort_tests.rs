use std::cmp::Ordering;

use crate::{FuelCounter, Unmetered};
use flick_vm_core::{Data, Error, Heap, Value};

use super::{ListSortStep, resume_sort_by, start_sort_by};

fn make_tagged_zero(heap: &mut Heap, tag: &str) -> Value {
    heap.construct(tag, Vec::new()).expect("construct tag")
}

fn make_ordering(heap: &mut Heap, ord: Ordering) -> Value {
    let tag = match ord {
        Ordering::Less => "Prelude.Ordering.LT",
        Ordering::Equal => "Prelude.Ordering.EQ",
        Ordering::Greater => "Prelude.Ordering.GT",
    };
    make_tagged_zero(heap, tag)
}

fn make_pair_list(heap: &mut Heap, items: &[(i32, i32)]) -> Value {
    let pairs = items
        .iter()
        .map(|&(key, seq)| {
            heap.construct("$tuple", vec![Value::Int(key), Value::Int(seq)])
                .expect("tuple")
        })
        .collect();
    heap.construct("$list", pairs).expect("list")
}

fn read_pair_list(heap: &Heap, list: &Value) -> Vec<(i32, i32)> {
    let (backing, offset, len) = heap.list_view(list).expect("list view");
    let Data::Tagged { fields, .. } = &heap.object(backing).expect("backing").data else {
        panic!("expected $list backing");
    };
    fields[offset..offset + len]
        .iter()
        .map(|item| {
            let Value::Int(k) = heap.field(item, 0).expect("key") else {
                panic!("expected int key");
            };
            let Value::Int(s) = heap.field(item, 1).expect("seq") else {
                panic!("expected int seq");
            };
            (*k, *s)
        })
        .collect()
}

fn drive_pair_sort(heap: &mut Heap, input: &[(i32, i32)]) -> (Vec<(i32, i32)>, usize) {
    let cmp = make_tagged_zero(heap, "Test.Cmp");
    let list = make_pair_list(heap, input);
    let mut step = start_sort_by(heap, cmp, list, &mut Unmetered).expect("start sort");
    let mut cmps = 0usize;
    loop {
        match step {
            ListSortStep::Return(sorted) => {
                let got = read_pair_list(heap, &sorted);
                heap.drop_value(sorted).expect("drop result");
                return (got, cmps);
            }
            ListSortStep::Call { callee, arg, state } => {
                heap.drop_value(callee).expect("drop outer cmp");
                step = resume_sort_by(*state, heap, arg, &mut Unmetered).expect("step 1");
                match step {
                    ListSortStep::Call {
                        callee: first,
                        arg: second,
                        state: state2,
                    } => {
                        cmps += 1;
                        let Value::Int(lhs) = *heap.field(&first, 0).expect("lhs key") else {
                            panic!("expected int lhs");
                        };
                        let Value::Int(rhs) = *heap.field(&second, 0).expect("rhs key") else {
                            panic!("expected int rhs");
                        };
                        heap.drop_value(first).expect("drop lhs");
                        heap.drop_value(second).expect("drop rhs");
                        let ord = make_ordering(heap, lhs.cmp(&rhs));
                        step = resume_sort_by(*state2, heap, ord, &mut Unmetered).expect("step 2");
                    }
                    other @ ListSortStep::Return(_) => {
                        panic!("expected second stage Call, got {other:?}")
                    }
                }
            }
        }
    }
}

#[test]
fn empty_and_singleton_sorts_drop_inputs_without_calling_comparator() {
    let mut heap = Heap::new();
    let (empty_out, empty_cmps) = drive_pair_sort(&mut heap, &[]);
    assert_eq!(empty_out, Vec::<(i32, i32)>::new());
    assert_eq!(empty_cmps, 0);

    let (one_out, one_cmps) = drive_pair_sort(&mut heap, &[(42, 7)]);
    assert_eq!(one_out, vec![(42, 7)]);
    assert_eq!(one_cmps, 0);
    assert_eq!(heap.finish().expect("zero leaks").live_objects, 0);
}

#[test]
fn preserves_stability_across_boundaries_duplicates_and_large_n() {
    for n in [2, 3, 7, 15, 16, 17, 31, 32, 33, 64, 129, 513] {
        let mut items = Vec::with_capacity(n);
        for seq in 0..n {
            let key = i32::try_from((seq * 37 + 13) % 19).expect("small key");
            let seq_i32 = i32::try_from(seq).expect("small seq");
            items.push((key, seq_i32));
        }
        let mut expected = items.clone();
        expected.sort_by_key(|&(k, _)| k);

        let mut heap = Heap::new();
        let (got, _) = drive_pair_sort(&mut heap, &items);
        assert_eq!(got, expected, "stability mismatch for n={n}");
        assert_eq!(heap.finish().expect("zero leaks").live_objects, 0);
    }

    // Already-sorted input of 256 elements triggers linear skip (n - 1 checks in insertion,
    // plus merge boundary skips).
    let sorted_input: Vec<(i32, i32)> = (0..256).map(|i| (i / 4, i)).collect();
    let mut heap = Heap::new();
    let (got, cmps) = drive_pair_sort(&mut heap, &sorted_input);
    assert_eq!(got, sorted_input);
    assert!(
        cmps < 512,
        "expected nearly linear comparisons on pre-sorted input, got {cmps}"
    );
    assert_eq!(heap.finish().expect("zero leaks").live_objects, 0);
}

#[test]
fn invalid_list_and_ordering_or_out_of_fuel_drop_all_roots_cleanly() {
    // Non-list second argument fails with PatternKind("list") and zero leaks.
    let mut heap = Heap::new();
    let cmp = make_tagged_zero(&mut heap, "Test.Cmp");
    let res = start_sort_by(&mut heap, cmp, Value::Int(5), &mut Unmetered);
    assert!(matches!(res, Err(Error::PatternKind("list"))));
    assert_eq!(heap.finish().expect("zero leaks").live_objects, 0);

    // Invalid Ordering return releases both returned value and state roots.
    let mut heap = Heap::new();
    let cmp = make_tagged_zero(&mut heap, "Test.Cmp");
    let list = make_pair_list(&mut heap, &[(2, 0), (1, 1)]);
    let ListSortStep::Call { callee, arg, state } =
        start_sort_by(&mut heap, cmp, list, &mut Unmetered).expect("start")
    else {
        panic!("expected Call");
    };
    heap.drop_value(callee).expect("drop");
    let ListSortStep::Call { callee, arg, state } =
        resume_sort_by(*state, &mut heap, arg, &mut Unmetered).expect("call 2")
    else {
        panic!("expected second Call");
    };
    heap.drop_value(callee).expect("drop");
    heap.drop_value(arg).expect("drop");
    let bad = make_tagged_zero(&mut heap, "Not.An.Ordering");
    let err = resume_sort_by(*state, &mut heap, bad, &mut Unmetered);
    assert!(matches!(err, Err(Error::PatternKind("Prelude.Ordering"))));
    assert_eq!(heap.finish().expect("zero leaks").live_objects, 0);

    // OutOfFuel during start and resume cleans up every root without leaking.
    for budget in [0u64, 1, 5, 10, 20, 40] {
        let mut heap = Heap::new();
        let mut fuel = budget;
        let cmp = make_tagged_zero(&mut heap, "Test.Cmp");
        let list = make_pair_list(&mut heap, &(0..25).map(|i| (25 - i, i)).collect::<Vec<_>>());
        match start_sort_by(&mut heap, cmp, list, &mut FuelCounter(&mut fuel)) {
            Err(Error::OutOfFuel) => {}
            Ok(ListSortStep::Call { callee, arg, state }) => {
                heap.drop_value(callee).expect("drop");
                let mut zero = 0u64;
                let res = resume_sort_by(*state, &mut heap, arg, &mut FuelCounter(&mut zero));
                assert!(matches!(res, Err(Error::OutOfFuel)));
            }
            other => panic!("unexpected result for budget {budget}: {other:?}"),
        }
        assert_eq!(heap.finish().expect("zero leaks").live_objects, 0);
    }
}
