// Hand-written JavaScript counterpart of tools/bench/trie.fl.
// Algorithm differences: mutates a ternary search tree in place on `insert`, `removeMany`,
// `mapInPlace` and `filterInPlace` (saving `initialSize` before `removeMany` mutates the
// tree into `half`) instead of building persistent trie versions as Flick's `Trie` does,
// and uses a `while` loop in `spell`.
const makeNode = (code) => ({
  code,
  hasEntry: false,
  key: "",
  val: 0,
  left: null,
  mid: null,
  right: null,
});

const prune = (n) =>
  n !== null && !n.hasEntry && n.left === null && n.mid === null && n.right === null ? null : n;

const putMut = (n, key, at, val) => {
  const c = key.charCodeAt(at);
  const last = at + 1 === key.length;
  if (n === null) {
    const fresh = makeNode(c);
    if (last) {
      fresh.hasEntry = true;
      fresh.key = key;
      fresh.val = val;
      return [fresh, true];
    }
    const [mid, added] = putMut(null, key, at + 1, val);
    fresh.mid = mid;
    return [fresh, added];
  }
  if (c < n.code) {
    const [left, added] = putMut(n.left, key, at, val);
    n.left = left;
    return [n, added];
  }
  if (c > n.code) {
    const [right, added] = putMut(n.right, key, at, val);
    n.right = right;
    return [n, added];
  }
  if (last) {
    const added = !n.hasEntry;
    n.hasEntry = true;
    n.key = key;
    n.val = val;
    return [n, added];
  }
  const [mid, added] = putMut(n.mid, key, at + 1, val);
  n.mid = mid;
  return [n, added];
};

const dropMut = (n, key, at) => {
  if (n === null) return [null, false];
  const c = key.charCodeAt(at);
  let removed = false;
  if (c < n.code) {
    [n.left, removed] = dropMut(n.left, key, at);
  } else if (c > n.code) {
    [n.right, removed] = dropMut(n.right, key, at);
  } else if (at + 1 === key.length) {
    if (n.hasEntry) {
      n.hasEntry = false;
      n.key = "";
      n.val = 0;
      removed = true;
    }
  } else {
    [n.mid, removed] = dropMut(n.mid, key, at + 1);
  }
  return [prune(n), removed];
};

const collectKeys = (n, out) => {
  if (n === null) return;
  collectKeys(n.left, out);
  if (n.hasEntry) out.push(n.key);
  collectKeys(n.mid, out);
  collectKeys(n.right, out);
};

const reduceNode = (n, acc0, f) => {
  if (n === null) return acc0;
  let acc = reduceNode(n.left, acc0, f);
  if (n.hasEntry) acc = f(acc, n.val, n.key);
  acc = reduceNode(n.mid, acc, f);
  return reduceNode(n.right, acc, f);
};

const mapNodeInPlace = (n, f) => {
  if (n === null) return;
  mapNodeInPlace(n.left, f);
  if (n.hasEntry) n.val = f(n.val, n.key);
  mapNodeInPlace(n.mid, f);
  mapNodeInPlace(n.right, f);
};

const filterNodeInPlace = (n, f, box) => {
  if (n === null) return null;
  n.left = filterNodeInPlace(n.left, f, box);
  if (n.hasEntry && !f(n.val, n.key)) {
    n.hasEntry = false;
    n.key = "";
    n.val = 0;
    box.count = (box.count - 1) | 0;
  }
  n.mid = filterNodeInPlace(n.mid, f, box);
  n.right = filterNodeInPlace(n.right, f, box);
  return prune(n);
};

class Trie {
  hasBlank = false;
  blank = 0;
  root = null;
  count = 0;

  insert(key, val) {
    if (key.length === 0) {
      if (!this.hasBlank) this.count = (this.count + 1) | 0;
      this.hasBlank = true;
      this.blank = val;
      return;
    }
    const [root, added] = putMut(this.root, key, 0, val);
    this.root = root;
    if (added) this.count = (this.count + 1) | 0;
  }

  get(key) {
    if (key.length === 0) return this.hasBlank ? this.blank : null;
    let n = this.root;
    let at = 0;
    while (n !== null) {
      const c = key.charCodeAt(at);
      if (c < n.code) n = n.left;
      else if (c > n.code) n = n.right;
      else if (at + 1 === key.length) return n.hasEntry ? n.val : null;
      else {
        at++;
        n = n.mid;
      }
    }
    return null;
  }

  remove(key) {
    if (key.length === 0) {
      if (this.hasBlank) {
        this.hasBlank = false;
        this.blank = 0;
        this.count = (this.count - 1) | 0;
      }
      return;
    }
    const [root, removed] = dropMut(this.root, key, 0);
    this.root = root;
    if (removed) this.count = (this.count - 1) | 0;
  }

  removeMany(keys) {
    for (let i = 0; i < keys.length; i++) this.remove(keys[i]);
  }

  keysWithPrefix(prefix) {
    const out = [];
    if (prefix.length === 0) {
      if (this.hasBlank) out.push("");
      collectKeys(this.root, out);
      return out;
    }
    let n = this.root;
    let at = 0;
    while (n !== null) {
      const c = prefix.charCodeAt(at);
      if (c < n.code) n = n.left;
      else if (c > n.code) n = n.right;
      else if (at + 1 === prefix.length) {
        if (n.hasEntry) out.push(n.key);
        collectKeys(n.mid, out);
        return out;
      } else {
        at++;
        n = n.mid;
      }
    }
    return out;
  }

  longestPrefixOf(key) {
    let bestVal = this.hasBlank ? this.blank : null;
    let n = this.root;
    let at = 0;
    while (n !== null && at < key.length) {
      const c = key.charCodeAt(at);
      if (c < n.code) n = n.left;
      else if (c > n.code) n = n.right;
      else {
        if (n.hasEntry) bestVal = n.val;
        at++;
        n = n.mid;
      }
    }
    return bestVal;
  }

  reduce(init, f) {
    let acc = init;
    if (this.hasBlank) acc = f(acc, this.blank, "");
    return reduceNode(this.root, acc, f);
  }

  mapInPlace(f) {
    if (this.hasBlank) this.blank = f(this.blank, "");
    mapNodeInPlace(this.root, f);
  }

  filterInPlace(f) {
    if (this.hasBlank && !f(this.blank, "")) {
      this.hasBlank = false;
      this.blank = 0;
      this.count = (this.count - 1) | 0;
    }
    this.root = filterNodeInPlace(this.root, f, this);
  }
}

const size = 20000;
const letters = Array.from("abcdefghijklmnopqrstuvwxyz");

const next = (seed) => {
  const n = ((Math.imul(seed, 1103515245) + 12345) | 0) % 1000003 | 0;
  return n < 0 ? (0 - n) | 0 : n;
};

const spell = (left0, seed0, text0) => {
  let left = left0 | 0;
  let seed = seed0 | 0;
  let text = text0;
  while (left !== 0) {
    const idx = seed % 26 | 0;
    text += idx >= 0 && idx < letters.length ? letters[idx] : "a";
    seed = next(seed);
    left = (left - 1) | 0;
  }
  return text;
};

const word = (i) => spell((i % 6 | 0) + 3, next((Math.imul(i, 7919) + 13) | 0), "");
const words = Array.from({ length: size }, (_, i) => word(i | 0));

const tr = new Trie();
for (const key of words) {
  tr.insert(key, key.length | 0);
}
const initialSize = tr.count;

let found = 0;
for (const key of words) {
  const v = tr.get(key);
  if (v !== null) found = (found + v) | 0;
}

let prefixed = 0;
for (const key of words.slice(0, 2000)) {
  prefixed = (prefixed + (tr.keysWithPrefix(key.slice(0, 2)).length | 0)) | 0;
}

let longest = 0;
for (const key of words) {
  const n = tr.longestPrefixOf(`${key}zz`);
  if (n !== null) longest = (longest + n) | 0;
}

tr.removeMany(words.slice(0, (size / 2) | 0));
const halfSize = tr.count;
const ordered = tr.reduce(0, (acc, n, key) => (acc + n + (key.length | 0)) | 0);
tr.mapInPlace((n, _key) => Math.imul(n, 2));
tr.filterInPlace((n, _key) => (n % 2 | 0) === 0);
const doubled = tr.count;

process.stdout.write(
  `(${initialSize}, ${found}, ${prefixed}, ${longest}, ${halfSize}, ${ordered}, ${doubled})\n`,
);
