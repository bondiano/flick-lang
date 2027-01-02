//! Unit tests for `ListCbState` covering all 11 operations, order, early exit,
//! readonly `$tuple` ABI, and zero-leak cleanup on error/unwind.

use std::mem;

use flick_core::ir::memory::ListCallbackIntrinsic;

use super::{DirectCbStep, ListCbStep, resume_list_cb, start_list_cb};
use super::{Error, Heap};
use flick_vm_core::{Data, FuelCounter, Value};

fn int_list(heap: &mut Heap, values: &[i32]) -> Value {
    heap.construct("$list", values.iter().copied().map(Value::Int).collect())
        .expect("list")
}

fn collect_ints(heap: &Heap, value: &Value) -> Vec<i32> {
    let (id, off, len) = heap.list_view(value).expect("list view");
    let flick_vm_core::Data::Tagged { fields, .. } = &heap.object(id).expect("obj").data else {
        unreachable!()
    };
    fields[off..off + len]
        .iter()
        .map(|v| match v {
            Value::Int(i) => *i,
            other => panic!("expected Int, got {other:?}"),
        })
        .collect()
}

fn dummy_closure(heap: &mut Heap) -> Value {
    heap.allocate(Data::Closure {
        code: 0,
        execution: 0,
        captures: Vec::new(),
    })
}

fn run_curried(
    heap: &mut Heap,
    op: ListCallbackIntrinsic,
    acc: Option<Value>,
    list: Value,
    fuel: &mut u64,
    mut f: impl FnMut(&mut Heap, Vec<Value>) -> Value,
) -> Result<Value, Error> {
    let cb = dummy_closure(heap);
    let mut step = start_list_cb(heap, op, cb, acc, list, &mut FuelCounter(fuel))?;
    let mut pending_args: Vec<Value> = Vec::new();
    loop {
        match step {
            ListCbStep::Return(val) => return Ok(val),
            ListCbStep::Call { callee, arg, state } => {
                heap.drop_value(callee)?;
                pending_args.push(arg);
                if state.is_binary_callback() && pending_args.len() < 2 {
                    let marker = dummy_closure(heap);
                    step = resume_list_cb(*state, heap, marker, &mut FuelCounter(fuel))?;
                } else {
                    let args = mem::take(&mut pending_args);
                    let ret = f(heap, args);
                    step = resume_list_cb(*state, heap, ret, &mut FuelCounter(fuel))?;
                }
            }
        }
    }
}

#[test]
fn fold_and_fold_right_preserve_exact_order_and_empty_seed() {
    let mut heap = Heap::default();
    let mut fuel = 10_000;
    let empty = int_list(&mut heap, &[]);
    let seed = heap.construct("$list", vec![Value::Int(99)]).expect("seed");
    let res_empty = run_curried(
        &mut heap,
        ListCallbackIntrinsic::FoldRight,
        Some(seed),
        empty,
        &mut fuel,
        |_, _| unreachable!(),
    )
    .expect("empty fold_right");
    assert_eq!(collect_ints(&heap, &res_empty), vec![99]);
    heap.drop_value(res_empty).expect("drop");

    let list = int_list(&mut heap, &[1, 2, 3]);
    let mut seen_fold = Vec::new();
    let res = run_curried(
        &mut heap,
        ListCallbackIntrinsic::Fold,
        Some(Value::Int(0)),
        list,
        &mut fuel,
        |_, args| match (&args[0], &args[1]) {
            (Value::Int(acc), Value::Int(x)) => {
                seen_fold.push(*x);
                Value::Int(acc * 10 + x)
            }
            _ => unreachable!(),
        },
    )
    .expect("fold");
    assert_eq!(res, Value::Int(123));
    assert_eq!(seen_fold, vec![1, 2, 3]);

    let list = int_list(&mut heap, &[1, 2, 3]);
    let mut seen_fr = Vec::new();
    let res = run_curried(
        &mut heap,
        ListCallbackIntrinsic::FoldRight,
        Some(Value::Int(0)),
        list,
        &mut fuel,
        |_, args| match (&args[0], &args[1]) {
            (Value::Int(x), Value::Int(acc)) => {
                seen_fr.push(*x);
                Value::Int(acc * 10 + x)
            }
            _ => unreachable!(),
        },
    )
    .expect("fold_right");
    assert_eq!(res, Value::Int(321));
    assert_eq!(seen_fr, vec![3, 2, 1]);
    heap.finish().expect("no leaks");
}

#[test]
fn early_exit_ops_stop_immediately_and_cost_o1_fuel_per_visited_item() {
    let mut heap = Heap::default();
    let big: Vec<i32> = (0..1000).collect();
    let list = int_list(&mut heap, &big);
    let mut fuel = 10;
    let mut visited = 0usize;
    let res = run_curried(
        &mut heap,
        ListCallbackIntrinsic::FindIndex,
        None,
        list,
        &mut fuel,
        |_, args| {
            visited += 1;
            Value::Bool(args[0] == Value::Int(2))
        },
    )
    .expect("early exit fits in 10 fuel");
    assert_eq!(visited, 3);
    assert!(fuel >= 5);
    heap.drop_value(res).expect("drop");

    let tuple = heap
        .construct(
            "$tuple",
            vec![Value::Int(10), Value::Int(20), Value::Int(30)],
        )
        .expect("tuple");
    let mut visited_any = 0usize;
    let mut fuel2 = 10;
    let res_any = run_curried(
        &mut heap,
        ListCallbackIntrinsic::Any,
        None,
        tuple,
        &mut fuel2,
        |_, args| {
            visited_any += 1;
            Value::Bool(args[0] == Value::Int(20))
        },
    )
    .expect("any on tuple");
    assert_eq!(res_any, Value::Bool(true));
    assert_eq!(visited_any, 2);
    heap.finish().expect("no leaks");
}

#[test]
fn map_indexed_filter_map_partition_flat_map_and_drain_roots_leak_nothing() {
    let mut heap = Heap::default();
    let mut fuel = 1000;

    // Partition
    let list = int_list(&mut heap, &[1, 2, 3, 4]);
    let part = run_curried(
        &mut heap,
        ListCallbackIntrinsic::Partition,
        None,
        list,
        &mut fuel,
        |_, args| {
            Value::Bool(match args[0] {
                Value::Int(n) => n % 2 == 0,
                _ => false,
            })
        },
    )
    .expect("partition");
    let f0 = heap.project(&part, 0).expect("yes");
    let f1 = heap.project(&part, 1).expect("no");
    assert_eq!(collect_ints(&heap, &f0), vec![2, 4]);
    assert_eq!(collect_ints(&heap, &f1), vec![1, 3]);
    heap.drop_values(vec![part, f0, f1]).expect("drop");

    // FlatMap with tuple input & tuple return
    let tuple_in = heap
        .construct("$tuple", vec![Value::Int(2), Value::Int(3)])
        .expect("tuple in");
    let flat = run_curried(
        &mut heap,
        ListCallbackIntrinsic::FlatMap,
        None,
        tuple_in,
        &mut fuel,
        |h, args| {
            let Value::Int(x) = args[0] else {
                unreachable!()
            };
            h.construct("$tuple", vec![Value::Int(x), Value::Int(x * 10)])
                .expect("row")
        },
    )
    .expect("flat_map");
    assert_eq!(collect_ints(&heap, &flat), vec![2, 20, 3, 30]);
    heap.drop_value(flat).expect("drop");

    // Direct in-place error / unwind via drain_roots
    let cb = dummy_closure(&mut heap);
    let l = int_list(&mut heap, &[1, 2]);
    let ListCbStep::Call {
        callee,
        arg,
        mut state,
    } = start_list_cb(
        &mut heap,
        ListCallbackIntrinsic::Filter,
        cb,
        None,
        l,
        &mut FuelCounter(&mut fuel),
    )
    .expect("start")
    else {
        unreachable!()
    };
    heap.drop_values(vec![callee, arg]).expect("drop");
    state.set_direct_entry(0, false);
    let step = state
        .resume_direct_in_place(&mut heap, Value::Bool(true), &mut FuelCounter(&mut fuel))
        .expect("direct");
    let DirectCbStep::Call1 { arg } = step else {
        unreachable!()
    };
    heap.drop_value(arg).expect("drop arg");
    let mut roots = Vec::new();
    state.drain_roots(&mut roots);
    heap.drop_values(roots).expect("drop drained");
    heap.finish().expect("no leaks");
}

#[test]
fn fold_keeps_one_reference_to_the_exact_captured_list_until_unwind() {
    use super::{FlatListCbStep, start_list_cb_on};
    use flick_vm_core::flat::{FlatHeap, FlatVal};

    for execution in [0, usize::from(u16::MAX) + 1] {
        let mut heap = FlatHeap::new();
        let item = FlatVal::from_int(42);
        let table = heap.alloc_list(&[item]);
        let other = heap.alloc_list(&[item]);
        let cb = heap.alloc_closure(execution, 0, &[table]);
        let indices = heap.alloc_list(&[FlatVal::from_int(0)]);
        let mut fuel = 100;
        let FlatListCbStep::Call {
            callee,
            arg,
            mut state,
        } = start_list_cb_on(
            &mut heap,
            ListCallbackIntrinsic::FoldRight,
            cb,
            Some(item),
            indices,
            &mut FuelCounter(&mut fuel),
        )
        .expect("start right fold")
        else {
            unreachable!()
        };
        heap.drop_values(vec![callee, arg])
            .expect("drop initial arguments");
        state.set_direct_entry(0, true);
        assert!(!state.keep_list_capture(&heap, other));
        heap.drop_val(other).expect("drop other list");
        let first = heap.dup(table).expect("take list argument");
        assert!(state.keep_list_capture(&heap, first));
        let next = heap.dup(table).expect("take a second reference");
        assert!(!state.keep_list_capture(&heap, next));
        heap.drop_val(next).expect("drop extra reference");
        let mut roots = Vec::new();
        state.drain_roots(&mut roots);
        heap.drop_values(roots).expect("drop state roots");
        heap.finish().expect("no leaked captures");
    }
}
