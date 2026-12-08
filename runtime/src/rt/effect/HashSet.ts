// The standard HashSet bindings over Flick's own persistent hash set.
import {
  type FlickHashSet,
  type Witness,
  forEachEntry,
  hashMapHasHash,
  hashSetMember,
  hashSetSessionStart,
  hashSetSize,
  hashSetToSeq,
  hashSetWith,
} from "../collections.ts";

type Set<A> = FlickHashSet<A>;
export const flickIsEmpty = <A>(set: Set<A>): boolean => hashSetSize(set) === 0;
export const flickIntersection = <A>(that: Set<A>, set: Set<A>): Set<A> => {
  const session = hashSetSessionStart(hashSetWith(set.witness));
  const sameWitness = set.witness === that.witness;
  forEachEntry(set.map.root, (entry) => {
    const member = sameWitness
      ? hashMapHasHash(entry.key, entry.hash, that.map)
      : hashSetMember(entry.key, that);
    if (member) session.insertHash(entry.key, entry.hash);
  });
  return session.end();
};
export const flickDifference = <A>(that: Set<A>, set: Set<A>): Set<A> => {
  const session = hashSetSessionStart(hashSetWith(set.witness));
  const sameWitness = set.witness === that.witness;
  forEachEntry(set.map.root, (entry) => {
    const member = sameWitness
      ? hashMapHasHash(entry.key, entry.hash, that.map)
      : hashSetMember(entry.key, that);
    if (!member) session.insertHash(entry.key, entry.hash);
  });
  return session.end();
};
export const flickIsSubset = <A>(that: Set<A>, set: Set<A>): boolean => {
  for (const value of hashSetToSeq(set)) if (!hashSetMember(value, that)) return false;
  return true;
};
export const flickMap = <A, B>(witness: Witness<B>, f: (value: A) => B, set: Set<A>): Set<B> => {
  const session = hashSetSessionStart(hashSetWith(witness));
  forEachEntry(set.map.root, (entry) => {
    session.insert(f(entry.key));
  });
  return session.end();
};
export const flickFilter = <A>(f: (value: A) => boolean, set: Set<A>): Set<A> => {
  const session = hashSetSessionStart(hashSetWith(set.witness));
  forEachEntry(set.map.root, (entry) => {
    if (f(entry.key)) session.insertHash(entry.key, entry.hash);
  });
  return session.end();
};
export const flickSome = <A>(f: (value: A) => boolean, set: Set<A>): boolean => {
  for (const value of hashSetToSeq(set)) if (f(value)) return true;
  return false;
};
export const flickEvery = <A>(f: (value: A) => boolean, set: Set<A>): boolean => {
  for (const value of hashSetToSeq(set)) if (!f(value)) return false;
  return true;
};
export const flickReduce = <A, Z>(zero: Z, f: (acc: Z, value: A) => Z, set: Set<A>): Z => {
  let acc = zero;
  forEachEntry(set.map.root, (entry) => {
    acc = f(acc, entry.key);
  });
  return acc;
};
