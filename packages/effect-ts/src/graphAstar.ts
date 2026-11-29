// A* shortest path with node reopening for admissible (non-consistent)
// heuristics. Effect's bundled `Graph.astar` skips closed neighbors, which
// returns suboptimal paths when `h` is admissible but not consistent (#1210).
import { Graph, Option } from "effect";

interface HeapEntry {
  readonly node: number;
  readonly priority: number;
  readonly sequence: number;
}

const before = (a: HeapEntry, b: HeapEntry): boolean =>
  a.priority < b.priority || (a.priority === b.priority && a.sequence < b.sequence);

const heapPush = (h: Array<HeapEntry>, entry: HeapEntry): void => {
  let i = h.length;
  h.push(entry);
  while (i > 0) {
    const parent = (i - 1) >> 1;
    const pe = h[parent];
    if (pe === undefined || !before(entry, pe)) break;
    h[i] = pe;
    i = parent;
  }
  h[i] = entry;
};

const heapPop = (h: Array<HeapEntry>): HeapEntry | undefined => {
  const first = h[0];
  const last = h.pop();
  if (first === undefined || last === undefined) return first;
  const len = h.length;
  if (len === 0) return first;
  let i = 0;
  for (;;) {
    let child = i * 2 + 1;
    if (child >= len) break;
    let ce = h[child];
    if (ce === undefined) break;
    const right = child + 1;
    const re = right < len ? h[right] : undefined;
    if (re !== undefined && before(re, ce)) {
      child = right;
      ce = re;
    }
    if (!before(ce, last)) break;
    h[i] = ce;
    i = child;
  }
  h[i] = last;
  return first;
};

interface AdjEdge {
  readonly next: number;
  readonly edgePos: number;
}

export interface AstarOptions<E, N> {
  readonly source: number;
  readonly target: number;
  readonly cost: (e: E) => number;
  readonly heuristic: (source: N, target: N) => number;
}

export const graphAstar = <N, E, T extends Graph.Kind>(
  g: Graph.Graph<N, E, T>,
  o: AstarOptions<E, N>,
): Option.Option<Graph.PathResult<E>> => {
  const snap = Graph.toSnapshot(g);
  const n = snap.nodes.length;
  const nodePos = new Map<number, number>();
  for (let i = 0; i < n; i++) {
    const node = snap.nodes[i];
    if (node !== undefined) nodePos.set(node.index, i);
  }
  const source = nodePos.get(o.source);
  if (source === undefined) {
    throw new Graph.GraphError({ message: `Node ${o.source} does not exist` });
  }
  const target = nodePos.get(o.target);
  if (target === undefined) {
    throw new Graph.GraphError({ message: `Node ${o.target} does not exist` });
  }
  const sourceNode = snap.nodes[source];
  const targetNode = snap.nodes[target];
  if (sourceNode === undefined || targetNode === undefined) {
    throw new Graph.GraphError({ message: `Node ${o.source} does not exist` });
  }
  const edgeCount = snap.edges.length;
  const weights = new Float64Array(edgeCount);
  const outgoing: Array<Array<AdjEdge>> = Array.from({ length: n }, () => []);
  const undirected = snap.type === "undirected";
  for (let q = 0; q < edgeCount; q++) {
    const e = snap.edges[q];
    if (e === undefined) continue;
    const w = o.cost(e.data);
    if (Number.isNaN(w) || w < 0) {
      throw new Graph.GraphError({ message: "A* algorithm requires non-negative edge weights" });
    }
    weights[q] = w;
    const s = nodePos.get(e.source);
    const t = nodePos.get(e.target);
    if (s === undefined || t === undefined) continue;
    outgoing[s]?.push({ next: t, edgePos: q });
    if (undirected && s !== t) {
      outgoing[t]?.push({ next: s, edgePos: q });
    }
  }
  const targetData = targetNode.data;
  const getHeuristic = (data: N): number => {
    const h = o.heuristic(data, targetData);
    if (!Number.isFinite(h)) {
      throw new Graph.GraphError({ message: "A* algorithm requires finite heuristic values" });
    }
    return h;
  };
  if (source === target) {
    getHeuristic(sourceNode.data);
    return Option.some({ path: [o.source], edges: [], distance: 0, costs: [] });
  }
  const scores = new Float64Array(n).fill(Infinity);
  const previousNode = new Int32Array(n).fill(-1);
  const previousEdge = new Int32Array(n).fill(-1);
  const closed = new Uint8Array(n);
  scores[source] = 0;
  const open: Array<HeapEntry> = [];
  let sequence = 0;
  heapPush(open, { node: source, priority: getHeuristic(sourceNode.data), sequence: sequence++ });
  for (;;) {
    const popped = heapPop(open);
    if (popped === undefined) break;
    const current = popped.node;
    if (closed[current] !== 0) continue;
    closed[current] = 1;
    if (current === target) break;
    const currentScore = scores[current] ?? Infinity;
    const adj = outgoing[current] ?? [];
    for (const { next, edgePos } of adj) {
      const w = weights[edgePos] ?? Infinity;
      const score = currentScore + w;
      if (w !== Infinity && !Number.isFinite(score)) {
        throw new Graph.GraphError({ message: "A* distance calculation exceeded the finite number range" });
      }
      if (score < (scores[next] ?? Infinity)) {
        scores[next] = score;
        previousNode[next] = current;
        previousEdge[next] = edgePos;
        closed[next] = 0;
        const nextNode = snap.nodes[next];
        if (nextNode === undefined) continue;
        const priority = score + getHeuristic(nextNode.data);
        if (!Number.isFinite(priority)) {
          throw new Graph.GraphError({ message: "A* priority calculation exceeded the finite number range" });
        }
        heapPush(open, { node: next, priority, sequence: sequence++ });
      }
    }
  }
  const targetScore = scores[target] ?? Infinity;
  if (targetScore === Infinity) {
    return Option.none();
  }
  const path: Array<number> = [];
  const edges: Array<number> = [];
  const costs: Array<E> = [];
  for (let cur = target; cur !== -1; cur = previousNode[cur] ?? -1) {
    const node = snap.nodes[cur];
    if (node !== undefined) path.push(node.index);
    const eIdx = previousEdge[cur] ?? -1;
    if (eIdx !== -1) {
      const edge = snap.edges[eIdx];
      if (edge !== undefined) {
        edges.push(edge.index);
        costs.push(edge.data);
      }
    }
  }
  path.reverse();
  edges.reverse();
  costs.reverse();
  return Option.some({ path, edges, distance: targetScore, costs });
};
