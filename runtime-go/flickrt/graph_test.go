package flickrt

import (
	"math"
	"reflect"
	"testing"
)

// graphOfEdges is a graph of `n` nodes and the weighted edges, in order.
func graphOfEdges(kind string, n int, edges [][3]float64) *Graph {
	g := newGraph(kind)
	for i := 0; i < n; i++ {
		g.addNode(int32(i))
	}
	for _, e := range edges {
		g.addEdge(int(e[0]), int(e[1]), e[2])
	}
	return g
}

var edgeWeight = Fn(func(_ *Fiber, w Value) Value { return w })

func okOf(t *testing.T, r Value) Value {
	t.Helper()
	if !isOk(r) {
		t.Fatalf("not Ok: %v", Get(value(r), 0))
	}
	return value(r)
}

// The classic flow network: its maximum flow is 23, cut at the edges into
// the last layer.
func TestGraphMaximumFlow(t *testing.T) {
	g := graphOfEdges("directed", 6, [][3]float64{
		{0, 1, 16}, {0, 2, 13}, {1, 2, 10}, {2, 1, 4}, {1, 3, 12},
		{3, 2, 9}, {2, 4, 14}, {4, 3, 7}, {3, 5, 20}, {4, 5, 4},
	})
	config := Rec("source", int32(0), "target", int32(5), "capacity", edgeWeight)
	r := record(okOf(t, GraphMaximumFlow(nil, config, g)))
	if r.Get("value") != 23.0 {
		t.Errorf("value %v", r.Get("value"))
	}
	cut := record(okOf(t, GraphMinimumCut(nil, config, g)))
	if !reflect.DeepEqual(cut.Get("source"), []Value{int32(0), int32(1), int32(2), int32(4)}) {
		t.Errorf("source side %v", cut.Get("source"))
	}
}

func TestGraphStronglyConnectedComponents(t *testing.T) {
	g := graphOfEdges("directed", 5, [][3]float64{{0, 1, 1}, {1, 2, 1}, {2, 0, 1}, {2, 3, 1}, {3, 4, 1}, {4, 3, 1}})
	got := GraphStronglyConnectedComponents(g)
	want := []Value{[]Value{int32(0), int32(2), int32(1)}, []Value{int32(3), int32(4)}}
	if !reflect.DeepEqual(got, want) {
		t.Errorf("components %v", got)
	}
}

// Dijkstra and Bellman-Ford agree on non-negative weights; Bellman-Ford
// finds a cheaper path through a negative edge.
func TestGraphShortestPaths(t *testing.T) {
	g := graphOfEdges("directed", 4, [][3]float64{{0, 1, 4}, {0, 2, 1}, {2, 1, 2}, {1, 3, 1}, {2, 3, 5}})
	config := Rec("source", int32(0), "target", int32(3), "cost", edgeWeight)
	d := record(value(okOf(t, GraphDijkstra(nil, config, g))))
	b := record(value(okOf(t, GraphBellmanFord(nil, config, g))))
	if d.Get("distance") != 4.0 || !reflect.DeepEqual(d.Get("path"), b.Get("path")) {
		t.Errorf("dijkstra %v, bellman-ford %v", d.Get("path"), b.Get("path"))
	}
	negative := graphOfEdges("directed", 3, [][3]float64{{0, 2, 1}, {0, 1, 3}, {1, 2, -5}})
	config = Rec("source", int32(0), "target", int32(2), "cost", edgeWeight)
	if r := record(value(okOf(t, GraphBellmanFord(nil, config, negative)))); r.Get("distance") != -2.0 {
		t.Errorf("negative edge: %v", r.Get("distance"))
	}
	if r := GraphDijkstra(nil, config, negative); isOk(r) {
		t.Errorf("dijkstra took a negative weight")
	}
}

// A path a-b-c with a triangle c-d-e: two bridges and two cut nodes.
func TestGraphLowLinks(t *testing.T) {
	g := graphOfEdges("undirected", 5, [][3]float64{{0, 1, 1}, {1, 2, 1}, {2, 3, 1}, {3, 4, 1}, {4, 2, 1}})
	bridges, points, components := g.lowLinks()
	if !reflect.DeepEqual(bridges, []int{0, 1}) || !reflect.DeepEqual(points, []int{1, 2}) {
		t.Errorf("bridges %v, points %v", bridges, points)
	}
	if !reflect.DeepEqual(components, [][]int{{0, 1}, {1, 2}, {2, 3, 4}}) {
		t.Errorf("components %v", components)
	}
}

func heuristicByNode(values []float64) Value {
	return Fn(func(_ *Fiber, node Value) Value {
		return Fn(func(_ *Fiber, _ Value) Value {
			return values[int(node.(int32))]
		})
	})
}

// Admissible non-consistent heuristics must reopen closed nodes when a
// strictly cheaper g-score is found, matching Dijkstra (#1210).
func TestGraphAstarAdmissibleNonConsistent(t *testing.T) {
	// S(0) -> A(1): 3, S -> B(2): 1, B -> A: 1, A -> T(3): 3; h = [0, 0, 4, 0].
	g := graphOfEdges("directed", 4, [][3]float64{{0, 1, 3}, {0, 2, 1}, {2, 1, 1}, {1, 3, 3}})
	dCfg := Rec("source", int32(0), "target", int32(3), "cost", edgeWeight)
	aCfg := Rec("source", int32(0), "target", int32(3), "cost", edgeWeight, "heuristic", heuristicByNode([]float64{0, 0, 4, 0}))
	d := record(value(okOf(t, GraphDijkstra(nil, dCfg, g))))
	a := record(value(okOf(t, GraphAstar(nil, aCfg, g))))
	if a.Get("distance") != 5.0 ||
		!reflect.DeepEqual(a.Get("path"), []Value{int32(0), int32(2), int32(1), int32(3)}) ||
		!reflect.DeepEqual(a.Get("edges"), []Value{int32(1), int32(2), int32(3)}) ||
		!reflect.DeepEqual(a.Get("costs"), []Value{1.0, 1.0, 3.0}) ||
		!reflect.DeepEqual(a.Get("path"), d.Get("path")) {
		t.Errorf("astar got path=%v edges=%v distance=%v costs=%v; dijkstra path=%v distance=%v",
			a.Get("path"), a.Get("edges"), a.Get("distance"), a.Get("costs"), d.Get("path"), d.Get("distance"))
	}

	// Cascading reopen: both A(1) and C(3) must reopen after B(2) improves A.
	cascade := graphOfEdges("directed", 5, [][3]float64{{0, 1, 5}, {0, 2, 1}, {2, 1, 1}, {1, 3, 1}, {3, 4, 10}})
	cd := record(value(okOf(t, GraphDijkstra(nil, Rec("source", int32(0), "target", int32(4), "cost", edgeWeight), cascade))))
	ca := record(value(okOf(t, GraphAstar(nil, Rec("source", int32(0), "target", int32(4), "cost", edgeWeight, "heuristic", heuristicByNode([]float64{0, 0, 10, 0, 0})), cascade))))
	if ca.Get("distance") != 13.0 || !reflect.DeepEqual(ca.Get("path"), []Value{int32(0), int32(2), int32(1), int32(3), int32(4)}) || !reflect.DeepEqual(ca.Get("path"), cd.Get("path")) {
		t.Errorf("cascade astar got path=%v distance=%v; dijkstra path=%v distance=%v",
			ca.Get("path"), ca.Get("distance"), cd.Get("path"), cd.Get("distance"))
	}

	// Undirected reopen with admissible non-consistent heuristic.
	undir := graphOfEdges("undirected", 4, [][3]float64{{0, 1, 3}, {0, 2, 1}, {2, 1, 1}, {1, 3, 3}})
	ua := record(value(okOf(t, GraphAstar(nil, aCfg, undir))))
	if ua.Get("distance") != 5.0 || !reflect.DeepEqual(ua.Get("path"), []Value{int32(0), int32(2), int32(1), int32(3)}) {
		t.Errorf("undirected astar got path=%v distance=%v", ua.Get("path"), ua.Get("distance"))
	}

	// Zero-weight cycle with reopen must terminate and return optimal cost.
	zeroCycle := graphOfEdges("directed", 5, [][3]float64{{0, 1, 3}, {0, 2, 1}, {2, 1, 1}, {1, 3, 0}, {3, 1, 0}, {1, 4, 3}})
	za := record(value(okOf(t, GraphAstar(nil, Rec("source", int32(0), "target", int32(4), "cost", edgeWeight, "heuristic", heuristicByNode([]float64{0, 0, 4, 0, 0})), zeroCycle))))
	if za.Get("distance") != 5.0 || !reflect.DeepEqual(za.Get("path"), []Value{int32(0), int32(2), int32(1), int32(4)}) {
		t.Errorf("zero-cycle astar got path=%v distance=%v", za.Get("path"), za.Get("distance"))
	}

	// Boundary cases: source == target, unreachable, negative weight, non-finite heuristic, missing node.
	same := record(value(okOf(t, GraphAstar(nil, Rec("source", int32(0), "target", int32(0), "cost", edgeWeight, "heuristic", heuristicByNode([]float64{0, 0, 4, 0})), g))))
	if same.Get("distance") != 0.0 || !reflect.DeepEqual(same.Get("path"), []Value{int32(0)}) {
		t.Errorf("source==target got path=%v distance=%v", same.Get("path"), same.Get("distance"))
	}
	if unreach := okOf(t, GraphAstar(nil, Rec("source", int32(3), "target", int32(0), "cost", edgeWeight, "heuristic", heuristicByNode([]float64{0, 0, 4, 0})), g)); unreach != None {
		t.Errorf("unreachable got %v", unreach)
	}
	neg := graphOfEdges("directed", 2, [][3]float64{{0, 1, -1}})
	if r := GraphAstar(nil, Rec("source", int32(0), "target", int32(1), "cost", edgeWeight, "heuristic", heuristicByNode([]float64{0, 0})), neg); isOk(r) {
		t.Errorf("astar accepted negative edge weight")
	}
	if r := GraphAstar(nil, Rec("source", int32(0), "target", int32(3), "cost", edgeWeight, "heuristic", heuristicByNode([]float64{0, math.Inf(1), 4, 0})), g); isOk(r) {
		t.Errorf("astar accepted infinite heuristic")
	}
	if r := GraphAstar(nil, Rec("source", int32(0), "target", int32(99), "cost", edgeWeight, "heuristic", heuristicByNode([]float64{0, 0, 4, 0})), g); isOk(r) {
		t.Errorf("astar accepted missing target node")
	}
}
