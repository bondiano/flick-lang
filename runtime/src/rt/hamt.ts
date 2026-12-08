// Persistent 5-bit HAMT node engine with transient EditToken ownership.
// Walks hashes from low fragments to high, with insertion order for collisions.
import { item } from "../internal.ts";

export interface Witness<A> {
  readonly eq: (a: A, b: A) => boolean;
  readonly hash: (a: A) => number;
}

export interface EditToken {
  active: boolean;
  readonly onCopy?: ((node: object) => void) | undefined;
}

export interface Entry<K, V> {
  readonly key: K;
  readonly value: V;
  readonly hash: number;
}

export interface LeafNode<K, V> {
  readonly tag: "leaf";
  readonly hash: number;
  readonly entries: Array<Entry<K, V>>;
  readonly edit: EditToken | undefined;
}

export interface BranchNode<K, V> {
  readonly tag: "branch";
  bitmap: number;
  readonly children: Array<HNode<K, V>>;
  readonly edit: EditToken | undefined;
}

export type HNode<K, V> = LeafNode<K, V> | BranchNode<K, V>;

export interface ChangeFlag {
  changed: boolean;
}

const frag = (hash: number, shift: number): number => (hash >>> shift) & 31;

const popcount = (n: number): number => {
  n -= (n >>> 1) & 0x55555555;
  n = (n & 0x33333333) + ((n >>> 2) & 0x33333333);
  return (((n + (n >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24;
};

const slot = (bitmap: number, fragment: number): number =>
  popcount(bitmap & (((1 << fragment) >>> 0) - 1));

const insertAt = <T>(xs: ReadonlyArray<T>, index: number, value: T): Array<T> => {
  const out = xs.slice();
  out.splice(index, 0, value);
  return out;
};

const removeAt = <T>(xs: ReadonlyArray<T>, index: number): Array<T> => {
  const out = xs.slice();
  out.splice(index, 1);
  return out;
};

export const findNode = <K, V>(
  root: HNode<K, V> | undefined,
  witness: Witness<K>,
  key: K,
  hash: number,
): Entry<K, V> | undefined => {
  let node = root;
  let shift = 0;
  while (node !== undefined) {
    if (node.tag === "leaf") {
      if (node.hash !== hash) return undefined;
      for (let i = 0; i < node.entries.length; i++) {
        const entry = item(node.entries, i);
        if (witness.eq(entry.key, key)) return entry;
      }
      return undefined;
    }
    const f = frag(hash, shift);
    if ((node.bitmap & (1 << f)) === 0) return undefined;
    node = item(node.children, slot(node.bitmap, f));
    shift += 5;
  }
  return undefined;
};

export const insertNode = <K, V>(
  node: HNode<K, V> | undefined,
  witness: Witness<K>,
  entry: Entry<K, V>,
  shift: number,
  keep: boolean,
  edit: EditToken | undefined,
  added: ChangeFlag,
): HNode<K, V> => {
  if (node === undefined) {
    added.changed = true;
    return { tag: "leaf", hash: entry.hash, entries: [entry], edit };
  }
  const owned = edit !== undefined && node.edit === edit;
  if (node.tag === "leaf") {
    if (node.hash === entry.hash) {
      for (let i = 0; i < node.entries.length; i++) {
        if (!witness.eq(item(node.entries, i).key, entry.key)) continue;
        if (keep) return node;
        if (owned) {
          node.entries[i] = entry;
          return node;
        }
        edit?.onCopy?.(node);
        const entries = node.entries.slice();
        entries[i] = entry;
        return { tag: "leaf", hash: node.hash, entries, edit };
      }
      added.changed = true;
      if (owned) {
        node.entries.push(entry);
        return node;
      }
      edit?.onCopy?.(node);
      return { tag: "leaf", hash: node.hash, entries: [...node.entries, entry], edit };
    }
    const f1 = frag(node.hash, shift);
    const f2 = frag(entry.hash, shift);
    if (f1 === f2) {
      return { tag: "branch", bitmap: 1 << f1, children: [insertNode(node, witness, entry, shift + 5, keep, edit, added)], edit };
    }
    const leaf: LeafNode<K, V> = { tag: "leaf", hash: entry.hash, entries: [entry], edit };
    added.changed = true;
    return { tag: "branch", bitmap: (1 << f1) | (1 << f2), children: f1 < f2 ? [node, leaf] : [leaf, node], edit };
  }
  const f = frag(entry.hash, shift);
  const bit = 1 << f;
  const i = slot(node.bitmap, f);
  if ((node.bitmap & bit) === 0) {
    const leaf: LeafNode<K, V> = { tag: "leaf", hash: entry.hash, entries: [entry], edit };
    added.changed = true;
    if (owned) {
      node.children.splice(i, 0, leaf);
      node.bitmap |= bit;
      return node;
    }
    edit?.onCopy?.(node);
    return { tag: "branch", bitmap: node.bitmap | bit, children: insertAt(node.children, i, leaf), edit };
  }
  const existingChild = item(node.children, i);
  const kid = insertNode(existingChild, witness, entry, shift + 5, keep, edit, added);
  if (kid === existingChild) return node;
  if (owned) {
    node.children[i] = kid;
    return node;
  }
  edit?.onCopy?.(node);
  const children = node.children.slice();
  children[i] = kid;
  return { tag: "branch", bitmap: node.bitmap, children, edit };
};

export const removeNode = <K, V>(
  node: HNode<K, V> | undefined,
  witness: Witness<K>,
  key: K,
  hash: number,
  shift: number,
  edit: EditToken | undefined,
  removed: ChangeFlag,
): HNode<K, V> | undefined => {
  if (node === undefined) return undefined;
  const owned = edit !== undefined && node.edit === edit;
  if (node.tag === "leaf") {
    if (node.hash !== hash) return node;
    for (let i = 0; i < node.entries.length; i++) {
      if (!witness.eq(item(node.entries, i).key, key)) continue;
      removed.changed = true;
      if (node.entries.length === 1) return undefined;
      if (owned) {
        node.entries.splice(i, 1);
        return node;
      }
      edit?.onCopy?.(node);
      return { tag: "leaf", hash: node.hash, entries: removeAt(node.entries, i), edit };
    }
    return node;
  }
  const f = frag(hash, shift);
  const bit = 1 << f;
  if ((node.bitmap & bit) === 0) return node;
  const i = slot(node.bitmap, f);
  const kid = removeNode(item(node.children, i), witness, key, hash, shift + 5, edit, removed);
  if (!removed.changed) return node;
  if (kid !== undefined) {
    if (owned) {
      node.children[i] = kid;
      return node;
    }
    edit?.onCopy?.(node);
    const children = node.children.slice();
    children[i] = kid;
    return { tag: "branch", bitmap: node.bitmap, children, edit };
  }
  if (node.children.length === 1) return undefined;
  let children: Array<HNode<K, V>>;
  if (owned) {
    node.children.splice(i, 1);
    node.bitmap &= ~bit;
    children = node.children;
  } else {
    edit?.onCopy?.(node);
    children = removeAt(node.children, i);
  }
  if (children.length === 1) {
    const only = item(children, 0);
    if (only.tag === "leaf") return only;
  }
  return owned ? node : { tag: "branch", bitmap: node.bitmap & ~bit, children, edit };
};

export const forEachEntry = <K, V>(
  node: HNode<K, V> | undefined,
  visit: (entry: Entry<K, V>) => void,
): void => {
  if (node === undefined) return;
  if (node.tag === "leaf") {
    for (let i = 0; i < node.entries.length; i++) visit(item(node.entries, i));
    return;
  }
  for (let i = 0; i < node.children.length; i++) forEachEntry(item(node.children, i), visit);
};

export const collectEntries = <K, V>(node: HNode<K, V> | undefined, out: Array<[K, V]>): void => {
  if (node === undefined) return;
  if (node.tag === "leaf") {
    for (let i = 0; i < node.entries.length; i++) {
      const entry = item(node.entries, i);
      out.push([entry.key, entry.value]);
    }
    return;
  }
  for (let i = 0; i < node.children.length; i++) collectEntries(item(node.children, i), out);
};

export const collectKeys = <K, V>(node: HNode<K, V> | undefined, out: Array<K>): void => {
  if (node === undefined) return;
  if (node.tag === "leaf") {
    for (let i = 0; i < node.entries.length; i++) out.push(item(node.entries, i).key);
    return;
  }
  for (let i = 0; i < node.children.length; i++) collectKeys(item(node.children, i), out);
};

export function* walkMap<K, V>(root: HNode<K, V> | undefined): Generator<[K, V], void, undefined> {
  if (root === undefined) return;
  const stack: Array<HNode<K, V>> = [root];
  while (stack.length > 0) {
    const node = stack.pop();
    if (node === undefined) continue;
    if (node.tag === "leaf") {
      const { entries } = node;
      for (let i = 0; i < entries.length; i++) {
        const entry = item(entries, i);
        yield [entry.key, entry.value];
      }
    } else {
      const { children } = node;
      for (let i = children.length - 1; i >= 0; i--) stack.push(item(children, i));
    }
  }
}

export function* walkKeys<K, V>(root: HNode<K, V> | undefined): Generator<K, void, undefined> {
  if (root === undefined) return;
  const stack: Array<HNode<K, V>> = [root];
  while (stack.length > 0) {
    const node = stack.pop();
    if (node === undefined) continue;
    if (node.tag === "leaf") {
      const { entries } = node;
      for (let i = 0; i < entries.length; i++) yield item(entries, i).key;
    } else {
      const { children } = node;
      for (let i = children.length - 1; i >= 0; i--) stack.push(item(children, i));
    }
  }
}
