// Persistent hash collections without Effect. Entries retain the witness that
// defines equality and hashing; a persistent 5-bit HAMT walks hashes from low
// fragments to high, with insertion order for collisions. Bulk operations and
// compiler-inserted transient sessions mutate nodes owned by an active EditToken
// in place and copy shared nodes at most once.
import { type HashDict, type Option, none, some } from "../core/data.ts";
import { type Seq, seq } from "../core/seq.ts";
import { item } from "../internal.ts";
import {
  type ChangeFlag,
  type EditToken,
  type HNode,
  type Witness,
  collectEntries,
  collectKeys,
  findNode,
  forEachEntry,
  insertNode,
  removeNode,
  walkKeys,
  walkMap,
} from "./hamt.ts";

export { type BranchNode, type EditToken, type Entry, type HNode, type LeafNode, type Witness, forEachEntry } from "./hamt.ts";

export const eqHashWith = <A, B>(eq: (a: A, b: A) => boolean, hash: (a: A) => number, body: (w: Witness<A>) => B): B =>
  body(Object.freeze({ eq, hash }));

export const eqHashCanonical = <A>(dict: HashDict<A>): Witness<A> => {
  let eqMethod: ((a: A) => (b: A) => boolean) | undefined;
  return Object.freeze({
    eq: (a: A, b: A) => {
      eqMethod ??= dict.$Eq.eq;
      return eqMethod(a)(b);
    },
    hash: dict.hash,
  });
};

export class FlickHashMap<K, V> {
  readonly witness: Witness<K>;
  readonly root: HNode<K, V> | undefined;
  readonly size: number;

  constructor(witness: Witness<K>, root: HNode<K, V> | undefined, size: number) {
    this.witness = witness;
    this.root = root;
    this.size = size;
  }
}

export const isFlickHashMap = (value: unknown): value is FlickHashMap<unknown, unknown> =>
  value instanceof FlickHashMap;

/** Transient edit session over a persistent HashMap backed by an EditToken. */
export class HashMapSession<K, V> {
  readonly witness: Witness<K>;
  root: HNode<K, V> | undefined;
  size: number;
  readonly edit: EditToken;
  private readonly flag: ChangeFlag = { changed: false };

  constructor(map: FlickHashMap<K, V>, onCopy?: (node: object) => void) {
    this.witness = map.witness;
    this.root = map.root;
    this.size = map.size;
    this.edit = onCopy === undefined ? { active: true } : { active: true, onCopy };
  }

  private ensureActive(): void {
    if (!this.edit.active) throw new Error("HashMap transient session has already ended");
  }

  setHash(key: K, hash: number, value: V, keep = false): this {
    this.ensureActive();
    this.flag.changed = false;
    this.root = insertNode(
      this.root,
      this.witness,
      { key, value, hash: hash | 0 },
      0,
      keep,
      this.edit,
      this.flag,
    );
    if (this.flag.changed) this.size++;
    return this;
  }

  set(key: K, value: V): this {
    return this.setHash(key, this.witness.hash(key), value, false);
  }

  removeHash(key: K, hash: number): this {
    this.ensureActive();
    this.flag.changed = false;
    this.root = removeNode(this.root, this.witness, key, hash | 0, 0, this.edit, this.flag);
    if (this.flag.changed) this.size--;
    return this;
  }

  remove(key: K): this {
    return this.removeHash(key, this.witness.hash(key));
  }

  modifyHash(key: K, hash: number, f: (current: Option<V>) => Option<V>): this {
    this.ensureActive();
    const h = hash | 0;
    const found = findNode(this.root, this.witness, key, h);
    const next = f(found === undefined ? none : some(found.value));
    return next._tag === "Some" ? this.setHash(key, h, next.value, false) : this.removeHash(key, h);
  }

  modify(key: K, f: (current: Option<V>) => Option<V>): this {
    return this.modifyHash(key, this.witness.hash(key), f);
  }

  end(): FlickHashMap<K, V> {
    this.edit.active = false;
    return new FlickHashMap(this.witness, this.root, this.size);
  }
}

export const hashMapSessionStart = <K, V>(
  m: FlickHashMap<K, V>,
  onCopy?: (node: object) => void,
): HashMapSession<K, V> => new HashMapSession(m, onCopy);
export const hashMapSessionSet = <K, V>(key: K, value: V, s: HashMapSession<K, V>): HashMapSession<K, V> =>
  s.set(key, value);
export const hashMapSessionSetHash = <K, V>(
  key: K,
  hash: number,
  value: V,
  s: HashMapSession<K, V>,
): HashMapSession<K, V> => s.setHash(key, hash, value, false);
export const hashMapSessionRemove = <K, V>(key: K, s: HashMapSession<K, V>): HashMapSession<K, V> => s.remove(key);
export const hashMapSessionRemoveHash = <K, V>(
  key: K,
  hash: number,
  s: HashMapSession<K, V>,
): HashMapSession<K, V> => s.removeHash(key, hash);
export const hashMapSessionModify = <K, V>(
  key: K,
  f: (current: Option<V>) => Option<V>,
  s: HashMapSession<K, V>,
): HashMapSession<K, V> => s.modify(key, f);
export const hashMapSessionEnd = <K, V>(s: HashMapSession<K, V>): FlickHashMap<K, V> => s.end();

const insertMap = <K, V>(key: K, hash: number, value: V, m: FlickHashMap<K, V>, keep: boolean): FlickHashMap<K, V> => {
  const added: ChangeFlag = { changed: false };
  const root = insertNode(m.root, m.witness, { key, value, hash: hash | 0 }, 0, keep, undefined, added);
  return root === m.root ? m : new FlickHashMap(m.witness, root, m.size + (added.changed ? 1 : 0));
};

const buildMap = <K, V>(witness: Witness<K>, entries: Iterable<readonly [K, V]>): FlickHashMap<K, V> => {
  const session = new HashMapSession<K, V>(new FlickHashMap(witness, undefined, 0));
  for (const [key, value] of entries) session.set(key, value);
  return session.end();
};

const buildSetMap = <A>(witness: Witness<A>, values: Iterable<A>): FlickHashMap<A, true> => {
  const session = new HashMapSession<A, true>(new FlickHashMap(witness, undefined, 0));
  for (const key of values) session.setHash(key, witness.hash(key), true, true);
  return session.end();
};

export const hashMapWith = <K, V>(witness: Witness<K>): FlickHashMap<K, V> => new FlickHashMap(witness, undefined, 0);
export const hashMapEmpty = <K, V>(dict: HashDict<K>): FlickHashMap<K, V> => hashMapWith(eqHashCanonical(dict));
export const hashMapInsert = <K, V>(key: K, value: V, m: FlickHashMap<K, V>): FlickHashMap<K, V> =>
  insertMap(key, m.witness.hash(key), value, m, false);
export const hashMapInsertHash = <K, V>(key: K, hash: number, value: V, m: FlickHashMap<K, V>): FlickHashMap<K, V> =>
  insertMap(key, hash, value, m, false);
export const hashMapRemove = <K, V>(key: K, m: FlickHashMap<K, V>): FlickHashMap<K, V> =>
  hashMapRemoveHash(key, m.witness.hash(key), m);
export const hashMapRemoveHash = <K, V>(key: K, hash: number, m: FlickHashMap<K, V>): FlickHashMap<K, V> => {
  const removed: ChangeFlag = { changed: false };
  const root = removeNode(m.root, m.witness, key, hash | 0, 0, undefined, removed);
  return removed.changed ? new FlickHashMap(m.witness, root, m.size - 1) : m;
};
export const hashMapGetHash = <K, V>(key: K, hash: number, m: FlickHashMap<K, V>): Option<V> => {
  const found = findNode(m.root, m.witness, key, hash | 0);
  return found === undefined ? none : some(found.value);
};
export const hashMapGet = <K, V>(key: K, m: FlickHashMap<K, V>): Option<V> =>
  hashMapGetHash(key, m.witness.hash(key), m);
export const hashMapHasHash = <K, V>(key: K, hash: number, m: FlickHashMap<K, V>): boolean =>
  findNode(m.root, m.witness, key, hash | 0) !== undefined;
export const hashMapHas = <K, V>(key: K, m: FlickHashMap<K, V>): boolean => hashMapHasHash(key, m.witness.hash(key), m);
export const hashMapSize = <K, V>(m: FlickHashMap<K, V>): number => m.size;
export const hashMapToList = <K, V>(m: FlickHashMap<K, V>): Array<[K, V]> => {
  const out: Array<[K, V]> = [];
  collectEntries(m.root, out);
  return out;
};
export const hashMapToSeq = <K, V>(m: FlickHashMap<K, V>): Seq<[K, V]> => seq(() => walkMap(m.root));
export const hashMapFromSeq = <K, V>(witness: Witness<K>, entries: Seq<readonly [K, V]>): FlickHashMap<K, V> =>
  buildMap(witness, entries);
export const hashMapUnion = <K, V>(a: FlickHashMap<K, V>, b: FlickHashMap<K, V>): FlickHashMap<K, V> => {
  if (b.size === 0) return a;
  const session = new HashMapSession(a);
  forEachEntry(b.root, (entry) => {
    session.setHash(entry.key, a.witness === b.witness ? entry.hash : a.witness.hash(entry.key), entry.value, false);
  });
  return session.end();
};
export const hashMapRehash = <K, V>(witness: Witness<K>, m: FlickHashMap<K, V>): FlickHashMap<K, V> => {
  const session = new HashMapSession<K, V>(new FlickHashMap(witness, undefined, 0));
  forEachEntry(m.root, (entry) => {
    session.set(entry.key, entry.value);
  });
  return session.end();
};
export const hashMapFromList = <K, V>(witness: Witness<K>, entries: ReadonlyArray<readonly [K, V]>): FlickHashMap<K, V> =>
  buildMap(witness, entries);

export class FlickHashSet<A> {
  readonly witness: Witness<A>;
  readonly map: FlickHashMap<A, true>;

  constructor(map: FlickHashMap<A, true>) {
    this.witness = map.witness;
    this.map = map;
  }
}

export const isFlickHashSet = (value: unknown): value is FlickHashSet<unknown> =>
  value instanceof FlickHashSet;

/** Transient edit session over a persistent HashSet. */
export class HashSetSession<A> {
  readonly session: HashMapSession<A, true>;

  constructor(set: FlickHashSet<A>, onCopy?: (node: object) => void) {
    this.session = new HashMapSession(set.map, onCopy);
  }

  insert(value: A): this {
    this.session.setHash(value, this.session.witness.hash(value), true, true);
    return this;
  }

  insertHash(value: A, hash: number): this {
    this.session.setHash(value, hash, true, true);
    return this;
  }

  remove(value: A): this {
    this.session.remove(value);
    return this;
  }

  end(): FlickHashSet<A> {
    return new FlickHashSet(this.session.end());
  }
}

export const hashSetSessionStart = <A>(set: FlickHashSet<A>, onCopy?: (node: object) => void): HashSetSession<A> =>
  new HashSetSession(set, onCopy);
export const hashSetSessionInsert = <A>(value: A, s: HashSetSession<A>): HashSetSession<A> => s.insert(value);
export const hashSetSessionRemove = <A>(value: A, s: HashSetSession<A>): HashSetSession<A> => s.remove(value);
export const hashSetSessionEnd = <A>(s: HashSetSession<A>): FlickHashSet<A> => s.end();

const setOf = <A>(map: FlickHashMap<A, true>): FlickHashSet<A> => new FlickHashSet(map);
export const hashSetWith = <A>(witness: Witness<A>): FlickHashSet<A> => setOf(hashMapWith(witness));
export const hashSetEmpty = <A>(dict: HashDict<A>): FlickHashSet<A> => hashSetWith(eqHashCanonical(dict));
export const hashSetFromList = <A>(witness: Witness<A>, values: ReadonlyArray<A>): FlickHashSet<A> =>
  setOf(buildSetMap(witness, values));
export const hashSetFromSeq = <A>(witness: Witness<A>, values: Seq<A>): FlickHashSet<A> =>
  setOf(buildSetMap(witness, values));
export const hashSetInsert = <A>(value: A, set: FlickHashSet<A>): FlickHashSet<A> => {
  const next = insertMap(value, set.witness.hash(value), true, set.map, true);
  return next === set.map ? set : setOf(next);
};
export const hashSetRemove = <A>(value: A, set: FlickHashSet<A>): FlickHashSet<A> => {
  const next = hashMapRemove(value, set.map);
  return next === set.map ? set : setOf(next);
};
export const hashSetMember = <A>(value: A, set: FlickHashSet<A>): boolean => hashMapHas(value, set.map);
export const hashSetSize = <A>(set: FlickHashSet<A>): number => hashMapSize(set.map);
export const hashSetToList = <A>(set: FlickHashSet<A>): Array<A> => {
  const out: Array<A> = [];
  collectKeys(set.map.root, out);
  return out;
};
export const hashSetToSeq = <A>(set: FlickHashSet<A>): Seq<A> => seq(() => walkKeys(set.map.root));
export const hashSetUnion = <A>(a: FlickHashSet<A>, b: FlickHashSet<A>): FlickHashSet<A> => {
  if (b.map.size === 0) return a;
  const session = new HashSetSession(a);
  forEachEntry(b.map.root, (entry) => {
    session.insertHash(entry.key, a.witness === b.witness ? entry.hash : a.witness.hash(entry.key));
  });
  const next = session.end();
  return next.map.root === a.map.root ? a : next;
};
export const hashSetRehash = <A>(witness: Witness<A>, set: FlickHashSet<A>): FlickHashSet<A> => {
  const session = new HashMapSession<A, true>(new FlickHashMap(witness, undefined, 0));
  forEachEntry(set.map.root, (entry) => {
    session.setHash(entry.key, witness.hash(entry.key), true, true);
  });
  return setOf(session.end());
};

/** Transient append session for persistent Flick lists (plain JS arrays). */
export class ListSession<A> {
  private readonly base: ReadonlyArray<A>;
  private owned: Array<A> | undefined = undefined;
  private active = true;

  constructor(list: ReadonlyArray<A>) {
    this.base = list;
  }

  private ensureOwned(): Array<A> {
    if (!this.active) throw new Error("List transient session has already ended");
    if (this.owned === undefined) {
      this.owned = this.base.slice();
    }
    return this.owned;
  }

  push(value: A): this {
    this.ensureOwned().push(value);
    return this;
  }

  append(other: ReadonlyArray<A>): this {
    if (!this.active) throw new Error("List transient session has already ended");
    const len = other.length;
    if (len === 0) return this;
    const dst = this.owned ?? (this.owned = this.base.slice());
    if (len === 1) {
      dst.push(item(other, 0));
      return this;
    }
    for (let i = 0; i < len; i++) dst.push(item(other, i));
    return this;
  }

  end(): ReadonlyArray<A> {
    this.active = false;
    return this.owned ?? this.base;
  }
}

export const listSessionStart = <A>(list: ReadonlyArray<A>): ListSession<A> => new ListSession(list);
export const listSessionPush = <A>(value: A, s: ListSession<A>): ListSession<A> => s.push(value);
export const listSessionAppend = <A>(other: ReadonlyArray<A>, s: ListSession<A>): ListSession<A> => s.append(other);
export const listSessionEnd = <A>(s: ListSession<A>): ReadonlyArray<A> => s.end();
