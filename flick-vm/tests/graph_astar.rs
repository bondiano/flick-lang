//! Regression tests for `Graph.astar` with admissible non-consistent
//! heuristics in `flick-vm` (#1210).

use std::slice;

use flick_core::ir::memory::{GraphIntrinsic, Intrinsic, ListIntrinsic};
use flick_vm::reference::{Heap, Value};
use flick_vm::stdlib::{FuelCounter, eval_primitive};

fn drop_all(heap: &mut Heap, values: impl IntoIterator<Item = Value>) {
    for value in values {
        heap.drop_value(value).expect("drop value");
    }
}

fn build_graph(
    heap: &mut Heap,
    directed: bool,
    nodes: usize,
    edges: &[(i32, i32, f64)],
    fuel: &mut u64,
) -> Value {
    let kind = if directed {
        GraphIntrinsic::Directed
    } else {
        GraphIntrinsic::Undirected
    };
    let mut g = eval_primitive(heap, Intrinsic::Graph(kind), &[], &mut FuelCounter(fuel))
        .expect("new graph");
    for i in 0..nodes {
        let idx = i32::try_from(i).expect("node index");
        let args = [Value::Int(idx), g];
        let pair = eval_primitive(
            heap,
            Intrinsic::Graph(GraphIntrinsic::AddNode),
            &args,
            &mut FuelCounter(fuel),
        )
        .expect("add node");
        drop_all(heap, args);
        let next = heap.project(&pair, 1).expect("graph");
        heap.drop_value(pair).expect("drop pair");
        g = next;
    }
    for &(s, t, w) in edges {
        let args = [Value::Int(s), Value::Int(t), Value::Float(w), g];
        let res = eval_primitive(
            heap,
            Intrinsic::Graph(GraphIntrinsic::AddEdge),
            &args,
            &mut FuelCounter(fuel),
        )
        .expect("add edge");
        drop_all(heap, args);
        let pair = heap.project(&res, 0).expect("Ok payload");
        heap.drop_value(res).expect("drop res");
        let next = heap.project(&pair, 1).expect("graph");
        heap.drop_value(pair).expect("drop pair");
        g = next;
    }
    g
}

fn float_list(heap: &mut Heap, xs: &[f64]) -> Value {
    let items: Vec<Value> = xs.iter().copied().map(Value::Float).collect();
    heap.construct("$list", items).expect("$list")
}

fn extract_ints(heap: &mut Heap, list: &Value, fuel: &mut u64) -> Vec<i32> {
    let len_val = eval_primitive(
        heap,
        Intrinsic::List(ListIntrinsic::Length),
        slice::from_ref(list),
        &mut FuelCounter(fuel),
    )
    .expect("list length");
    let Value::Int(len) = len_val else {
        panic!("expected Int length");
    };
    let mut out = Vec::with_capacity(usize::try_from(len).expect("non-negative len"));
    for i in 0..len {
        let list_ref = heap.dup(list).expect("dup list");
        let args = [Value::Int(i), list_ref];
        let opt = eval_primitive(
            heap,
            Intrinsic::List(ListIntrinsic::Get),
            &args,
            &mut FuelCounter(fuel),
        )
        .expect("list get");
        drop_all(heap, args);
        let Value::Int(v) = *heap.field(&opt, 0).expect("Some payload") else {
            panic!("expected Int item");
        };
        heap.drop_value(opt).expect("drop opt");
        out.push(v);
    }
    out
}

fn run_astar(
    heap: &mut Heap,
    g: &Value,
    src: i32,
    dst: i32,
    weights: &[f64],
    heuristics: &[f64],
    fuel: &mut u64,
) -> (Vec<i32>, Vec<i32>, f64) {
    let ws = float_list(heap, weights);
    let hs = float_list(heap, heuristics);
    let g_ref = heap.dup(g).expect("dup graph");
    let args = [Value::Int(src), Value::Int(dst), ws, hs, g_ref];
    let res = eval_primitive(
        heap,
        Intrinsic::Graph(GraphIntrinsic::Astar),
        &args,
        &mut FuelCounter(fuel),
    )
    .expect("astar");
    drop_all(heap, args);
    assert_eq!(heap.tag(&res).expect("Ok"), "Prelude.Result.Ok");
    let opt = heap.project(&res, 0).expect("Option");
    assert_eq!(heap.tag(&opt).expect("Some"), "Prelude.Option.Some");
    let rec = heap.project(&opt, 0).expect("PathResult");
    let path_val = heap.project_named(&rec, "path").expect("path");
    let edges_val = heap.project_named(&rec, "edges").expect("edges");
    let Value::Float(distance) = *heap.named_field(&rec, "distance").expect("distance") else {
        panic!("expected Float distance");
    };
    let path = extract_ints(heap, &path_val, fuel);
    let edges = extract_ints(heap, &edges_val, fuel);
    heap.drop_value(path_val).expect("drop path");
    heap.drop_value(edges_val).expect("drop edges");
    heap.drop_value(rec).expect("drop rec");
    heap.drop_value(opt).expect("drop opt");
    heap.drop_value(res).expect("drop res");
    (path, edges, distance)
}

#[test]
fn astar_reopens_closed_nodes_with_admissible_non_consistent_heuristic() {
    let mut heap = Heap::new();
    let mut fuel = 100_000;
    let g = build_graph(
        &mut heap,
        true,
        4,
        &[(0, 1, 3.0), (0, 2, 1.0), (2, 1, 1.0), (1, 3, 3.0)],
        &mut fuel,
    );
    let (path, edges, dist) = run_astar(
        &mut heap,
        &g,
        0,
        3,
        &[3.0, 1.0, 1.0, 3.0],
        &[0.0, 0.0, 4.0, 0.0],
        &mut fuel,
    );
    assert_eq!(path, vec![0, 2, 1, 3]);
    assert_eq!(edges, vec![1, 2, 3]);
    assert!(
        (dist - 5.0).abs() < 1e-12,
        "expected distance 5, got {dist}"
    );
    heap.drop_value(g).expect("drop graph");

    // Cascading reopen: both A(1) and C(3) reopen after B(2) improves A.
    let cascade = build_graph(
        &mut heap,
        true,
        5,
        &[
            (0, 1, 5.0),
            (0, 2, 1.0),
            (2, 1, 1.0),
            (1, 3, 1.0),
            (3, 4, 10.0),
        ],
        &mut fuel,
    );
    let (c_path, _, c_dist) = run_astar(
        &mut heap,
        &cascade,
        0,
        4,
        &[5.0, 1.0, 1.0, 1.0, 10.0],
        &[0.0, 0.0, 10.0, 0.0, 0.0],
        &mut fuel,
    );
    assert_eq!(c_path, vec![0, 2, 1, 3, 4]);
    assert!(
        (c_dist - 13.0).abs() < 1e-12,
        "expected distance 13, got {c_dist}"
    );
    heap.drop_value(cascade).expect("drop cascade");
    heap.finish().expect("zero leaked heap slots");
}

#[test]
fn astar_reopens_undirected_and_zero_weight_cycle() {
    let mut heap = Heap::new();
    let mut fuel = 100_000;

    // Undirected reopen with admissible non-consistent heuristic.
    let undir = build_graph(
        &mut heap,
        false,
        4,
        &[(0, 1, 3.0), (0, 2, 1.0), (2, 1, 1.0), (1, 3, 3.0)],
        &mut fuel,
    );
    let (u_path, _, u_dist) = run_astar(
        &mut heap,
        &undir,
        0,
        3,
        &[3.0, 1.0, 1.0, 3.0],
        &[0.0, 0.0, 4.0, 0.0],
        &mut fuel,
    );
    assert_eq!(u_path, vec![0, 2, 1, 3]);
    assert!(
        (u_dist - 5.0).abs() < 1e-12,
        "expected distance 5, got {u_dist}"
    );
    heap.drop_value(undir).expect("drop undir");

    // Zero-weight cycle with reopen must terminate and return optimal cost.
    let zero_cycle = build_graph(
        &mut heap,
        true,
        5,
        &[
            (0, 1, 3.0),
            (0, 2, 1.0),
            (2, 1, 1.0),
            (1, 3, 0.0),
            (3, 1, 0.0),
            (1, 4, 3.0),
        ],
        &mut fuel,
    );
    let (z_path, _, z_dist) = run_astar(
        &mut heap,
        &zero_cycle,
        0,
        4,
        &[3.0, 1.0, 1.0, 0.0, 0.0, 3.0],
        &[0.0, 0.0, 4.0, 0.0, 0.0],
        &mut fuel,
    );
    assert_eq!(z_path, vec![0, 2, 1, 4]);
    assert!(
        (z_dist - 5.0).abs() < 1e-12,
        "expected distance 5, got {z_dist}"
    );
    heap.drop_value(zero_cycle).expect("drop zero_cycle");

    heap.finish().expect("zero leaked heap slots");
}
