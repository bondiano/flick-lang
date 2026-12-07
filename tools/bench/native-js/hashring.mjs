// Hand-written JavaScript counterpart of tools/bench/hashring.fl.
// Algorithm differences: JavaScript has no standard `HashRing` package, so the same
// persistent consistent-hashing ring is written over plain JavaScript arrays (keeping
// `add` and `remove` persistent) and uses local `Map`/`Set` for transient shard counts
// inside `getShards` and `for` loops for the folds.
const optimizeHash = (n) => (n & -0x40000001) | ((n >>> 1) & 0x40000000);

const hashString = (s) => {
  let h = 5381;
  for (let i = s.length - 1; i >= 0; i--) {
    h = Math.imul(h, 33) ^ s.charCodeAt(i);
  }
  return optimizeHash(h);
};

const placed = (name, node, weight, nodes) => {
  for (let i = 0; i < nodes.length; i++) {
    if (nodes[i].name === name) {
      const out = nodes.slice();
      out[i] = { name, node, weight };
      return out;
    }
  }
  const out = nodes.slice();
  out.push({ name, node, weight });
  return out;
};

const pointsOf = (base, rn, out) => {
  const count = Math.round(rn.weight * base) | 0;
  for (let at = 0; at < count; at++) {
    out.push({
      hash: hashString(`${rn.name}:${(at + 1) | 0}`),
      name: rn.name,
      node: rn.node,
      weight: rn.weight,
    });
  }
};

const cmpStr = (a, b) => (a < b ? -1 : a > b ? 1 : 0);
const beforePoint = (a, b) => (a.hash !== b.hash ? a.hash - b.hash : cmpStr(a.name, b.name));

const totalOf = (nodes) => {
  const sorted = nodes.slice().sort((a, b) => cmpStr(a.name, b.name));
  let sum = 0;
  for (let i = 0; i < sorted.length; i++) sum += sorted[i].weight;
  return sum;
};

const distance = (points, h, at) => {
  const pHash = at >= 0 && at < points.length ? points[at].hash : 0;
  return Math.abs(pHash - h);
};

const lowerBound = (points, h) => {
  let low = 0;
  let high = (points.length - 1) | 0;
  while (low <= high) {
    const mid = (low + high) >> 1;
    if (points[mid].hash >= h) high = (mid - 1) | 0;
    else low = (mid + 1) | 0;
  }
  return low;
};

const around = (points, excluded, low) => {
  const length = points.length;
  const limit = Math.max(low, length - low);
  for (let step = 1; step <= limit; step++) {
    const left = low - step;
    const right = low + step;
    if (left >= 0 && left < length && !excluded.has(points[left].name)) return left;
    if (right >= 0 && right < length && !excluded.has(points[right].name)) return right;
  }
  return low === length ? low - 1 : low;
};

const nearest = (points, h, excluded) => {
  const length = points.length;
  const low = lowerBound(points, h);
  const first = low === length ? low - 1 : low;
  if (excluded === null) {
    return low - 1 < 0 || distance(points, h, first) <= distance(points, h, low - 1)
      ? first
      : low - 1;
  }
  return excluded.has(points[first].name) ? around(points, excluded, low) : first;
};

const makeRing = (opt, key) => ({
  key,
  base: Math.max(opt.baseWeight ?? 128, 1),
  nodes: [],
  points: [],
});

const addMany = (opt, addNodes, self) => {
  const weight = Math.max(opt.weight ?? 1.0, 0.1);
  let added = [];
  for (let i = 0; i < addNodes.length; i++) {
    const n = addNodes[i];
    added = placed(self.key(n), n, weight, added);
  }
  const names = new Set();
  for (let i = 0; i < added.length; i++) names.add(added[i].name);
  const points = [];
  for (let i = 0; i < self.points.length; i++) {
    const p = self.points[i];
    if (!names.has(p.name)) points.push(p);
  }
  for (let i = 0; i < added.length; i++) {
    pointsOf(self.base, added[i], points);
  }
  points.sort(beforePoint);
  let mergedNodes = self.nodes;
  for (let i = 0; i < added.length; i++) {
    const a = added[i];
    mergedNodes = placed(a.name, a.node, a.weight, mergedNodes);
  }
  return { key: self.key, base: self.base, nodes: mergedNodes, points };
};

const addNode = (opt, n, self) => addMany(opt, [n], self);

const removeNode = (n, self) => {
  const gone = self.key(n);
  return {
    key: self.key,
    base: self.base,
    nodes: self.nodes.filter((item) => item.name !== gone),
    points: self.points.filter((p) => p.name !== gone),
  };
};

const hasNode = (n, self) => {
  const wanted = self.key(n);
  for (let i = 0; i < self.nodes.length; i++) {
    if (self.nodes[i].name === wanted) return true;
  }
  return false;
};

const getRing = (input, self) => {
  if (self.points.length === 0) return null;
  const at = nearest(self.points, hashString(input), null);
  return at >= 0 && at < self.points.length ? self.points[at].node : null;
};

const getShards = (requested, self) => {
  if (self.points.length === 0) return null;
  const count = Math.max(requested, 0);
  const points = self.points;
  const total = totalOf(self.nodes);
  const nodeCount = self.nodes.length;

  const closest = new Array(count);
  for (let s = 0; s < count; s++) {
    const spot = hashString(`shard-${s}`);
    const at = nearest(points, spot, null);
    closest[s] = { shard: s, at, dist: distance(points, spot, at) };
  }
  closest.sort((a, b) => a.dist - b.dist);

  const counts = new Map();
  const full = new Set();
  const result = new Array(count);
  const left = [];

  const give = (shard, at) => {
    if (at < 0 || at >= points.length) return false;
    const pt = points[at];
    const has = ((counts.get(pt.name) ?? 0) + 1) | 0;
    const share = Math.max(1, Math.floor(count * (pt.weight / total)));
    counts.set(pt.name, has);
    if (has >= share) full.add(pt.name);
    result[shard] = pt.node;
    return true;
  };

  for (let i = 0; i < count; i++) {
    const c = closest[i];
    if (full.has(points[c.at].name)) {
      left.push(c.shard);
    } else {
      give(c.shard, c.at);
    }
  }
  left.sort((a, b) => a - b);
  for (let i = 0; i < left.length; i++) {
    const s = left[i];
    const excl = full.size !== nodeCount ? full : null;
    const at = nearest(points, hashString(`shard-${s}`), excl);
    give(s, at);
  }
  return result;
};

const names = new Array(40);
for (let i = 0; i < 40; i++) {
  names[i] = {
    name: `node-${Math.imul(i, 7919) % 1009 | 0}`,
    rack: i % 4 | 0,
  };
}

let ring = makeRing({ baseWeight: null }, (n) => n.name);
for (let i = 0; i < names.length; i++) {
  const node = names[i];
  ring = addNode({ weight: (node.rack + 1) / 2 }, node, ring);
}

let landed = 0;
for (let i = 0; i < 100000; i++) {
  const got = getRing(`${Math.imul(i, 104729) % 99991 | 0}/${i}`, ring);
  if (got !== null) landed = (landed + got.rack) | 0;
}

const shardNodes = getShards(2000, ring);
let spread = 0;
if (shardNodes !== null) {
  for (let i = 0; i < shardNodes.length; i++) {
    spread = (spread + shardNodes[i].rack) | 0;
  }
}

let smaller = ring;
for (let i = 0; i < 20; i++) {
  smaller = removeNode(names[i], smaller);
}
process.stdout.write(`(${landed}, ${spread}, ${hasNode({ name: "node-0", rack: 0 }, smaller)})\n`);
