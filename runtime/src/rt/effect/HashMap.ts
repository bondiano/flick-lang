// The standard HashMap bindings over Flick's own persistent hash map.
import { type Option, none, some } from "../../core/data.ts";
import {
  type FlickHashMap,
  forEachEntry,
  hashMapFromList,
  hashMapGet,
  hashMapGetHash,
  hashMapHas,
  hashMapHasHash,
  hashMapInsert,
  hashMapInsertHash,
  hashMapRemove,
  hashMapRemoveHash,
  hashMapSessionStart,
  hashMapSize,
  hashMapToSeq,
  hashMapWith,
} from "../collections.ts";

type Map<K, V> = FlickHashMap<K, V>;

export const flickFromList = hashMapFromList;
export const flickIsEmpty = <K, V>(m: Map<K, V>): boolean => hashMapSize(m) === 0;
export const flickHas = hashMapHas;
export const flickGetHash = hashMapGetHash;
export const flickHasHash = hashMapHasHash;
export const flickHasBy = <K, V>(f: (value: V, key: K) => boolean, m: Map<K, V>): boolean => {
  for (const [key, value] of hashMapToSeq(m)) if (f(value, key)) return true;
  return false;
};
export const flickKeys = <K, V>(m: Map<K, V>): Array<K> => {
  const out: Array<K> = [];
  forEachEntry(m.root, (entry) => {
    out.push(entry.key);
  });
  return out;
};
export const flickValues = <K, V>(m: Map<K, V>): Array<V> => {
  const out: Array<V> = [];
  forEachEntry(m.root, (entry) => {
    out.push(entry.value);
  });
  return out;
};
export const flickModifyAt = <K, V>(key: K, f: (value: Option<V>) => Option<V>, m: Map<K, V>): Map<K, V> => {
  const next = f(hashMapGet(key, m));
  return next._tag === "Some" ? hashMapInsert(key, next.value, m) : hashMapRemove(key, m);
};
export const flickModifyHash = <K, V>(key: K, hash: number, f: (value: Option<V>) => Option<V>, m: Map<K, V>): Map<K, V> => {
  const next = f(hashMapGetHash(key, hash, m));
  return next._tag === "Some" ? hashMapInsertHash(key, hash, next.value, m) : hashMapRemoveHash(key, hash, m);
};
export const flickModify = <K, V>(key: K, f: (value: V) => V, m: Map<K, V>): Map<K, V> => {
  const found = hashMapGet(key, m);
  return found._tag === "Some" ? hashMapInsert(key, f(found.value), m) : m;
};
export const flickRemoveMany = <K, V>(keys: ReadonlyArray<K>, m: Map<K, V>): Map<K, V> => {
  if (keys.length === 0 || m.size === 0) return m;
  const session = hashMapSessionStart(m);
  for (const key of keys) session.remove(key);
  return session.end();
};
export const flickSetMany = <K, V>(entries: ReadonlyArray<readonly [K, V]>, m: Map<K, V>): Map<K, V> => {
  if (entries.length === 0) return m;
  const session = hashMapSessionStart(m);
  for (const pair of entries) session.set(pair[0], pair[1]);
  return session.end();
};
export const flickMap = <K, V, B>(f: (value: V, key: K) => B, m: Map<K, V>): Map<K, B> => {
  const session = hashMapSessionStart(hashMapWith<K, B>(m.witness));
  forEachEntry(m.root, (entry) => {
    session.setHash(entry.key, entry.hash, f(entry.value, entry.key));
  });
  return session.end();
};
export const flickFlatMap = <K, V, B>(f: (value: V, key: K) => Map<K, B>, m: Map<K, V>): Map<K, B> => {
  const session = hashMapSessionStart(hashMapWith<K, B>(m.witness));
  forEachEntry(m.root, (entry) => {
    const inner = f(entry.value, entry.key);
    forEachEntry(inner.root, (innerEntry) => {
      session.setHash(
        innerEntry.key,
        m.witness === inner.witness ? innerEntry.hash : m.witness.hash(innerEntry.key),
        innerEntry.value,
      );
    });
  });
  return session.end();
};
export const flickReduce = <K, V, Z>(zero: Z, f: (acc: Z, value: V, key: K) => Z, m: Map<K, V>): Z => {
  let acc = zero;
  forEachEntry(m.root, (entry) => {
    acc = f(acc, entry.value, entry.key);
  });
  return acc;
};
export const flickFilter = <K, V>(f: (value: V, key: K) => boolean, m: Map<K, V>): Map<K, V> => {
  const session = hashMapSessionStart(hashMapWith<K, V>(m.witness));
  forEachEntry(m.root, (entry) => {
    if (f(entry.value, entry.key)) session.setHash(entry.key, entry.hash, entry.value);
  });
  return session.end();
};
export const flickCompact = <K, V>(m: Map<K, Option<V>>): Map<K, V> => {
  const session = hashMapSessionStart(hashMapWith<K, V>(m.witness));
  forEachEntry(m.root, (entry) => {
    if (entry.value._tag === "Some") session.setHash(entry.key, entry.hash, entry.value.value);
  });
  return session.end();
};
export const flickFilterMap = <K, V, B>(
  f: (value: V, key: K) => { _tag: "Success"; success: B } | { _tag: "Failure"; failure: unknown },
  m: Map<K, V>,
): Map<K, B> => {
  const session = hashMapSessionStart(hashMapWith<K, B>(m.witness));
  forEachEntry(m.root, (entry) => {
    const result = f(entry.value, entry.key);
    if (result._tag === "Success") session.setHash(entry.key, entry.hash, result.success);
  });
  return session.end();
};
export const flickFindFirst = <K, V>(f: (value: V, key: K) => boolean, m: Map<K, V>): Option<[K, V]> => {
  for (const [key, value] of hashMapToSeq(m)) if (f(value, key)) return some([key, value]);
  return none;
};
export const flickSome = flickHasBy;
export const flickEvery = <K, V>(f: (value: V, key: K) => boolean, m: Map<K, V>): boolean => {
  for (const [key, value] of hashMapToSeq(m)) if (!f(value, key)) return false;
  return true;
};
