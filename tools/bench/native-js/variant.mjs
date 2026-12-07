// Hand-written JavaScript counterpart of tools/bench/variant.fl.
// Algorithm differences: the persistent tree stays persistent (`insert` copies nodes along
// the search path, with `null` for `Leaf`); tail-recursive `find`, `build` and `total` are `while` loops.
const insert = (key, value, tree) => {
  if (tree === null) {
    return { left: null, key, value, right: null };
  }
  if (key < tree.key) {
    return { left: insert(key, value, tree.left), key: tree.key, value: tree.value, right: tree.right };
  }
  if (key > tree.key) {
    return { left: tree.left, key: tree.key, value: tree.value, right: insert(key, value, tree.right) };
  }
  return { left: tree.left, key: tree.key, value, right: tree.right };
};

const find = (key, tree0) => {
  let tree = tree0;
  while (tree !== null) {
    if (key < tree.key) {
      tree = tree.left;
    } else if (key > tree.key) {
      tree = tree.right;
    } else {
      return tree.value;
    }
  }
  return null;
};

const next = (seed) => {
  const n = ((Math.imul(seed, 1103515245) + 12345) | 0) % 1000003 | 0;
  return n < 0 ? (0 - n) | 0 : n;
};

const build = (left0, seed0, tree0) => {
  let left = left0 | 0;
  let seed = seed0 | 0;
  let tree = tree0;
  while (left !== 0) {
    tree = insert(seed, left, tree);
    seed = next(seed);
    left = (left - 1) | 0;
  }
  return tree;
};

const total = (left0, seed0, tree, sum0) => {
  let left = left0 | 0;
  let seed = seed0 | 0;
  let sum = sum0 | 0;
  while (left !== 0) {
    const found = find(seed, tree);
    sum = (sum + (found === null ? 0 : found)) | 0;
    seed = next(seed);
    left = (left - 1) | 0;
  }
  return sum;
};

const tree = build(300000, 7, null);
process.stdout.write(`${total(300000, 7, tree, 0)}\n`);
