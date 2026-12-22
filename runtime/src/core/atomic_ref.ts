// Versioned AtomicRef snapshot publication for JS / Effect-TS (`#1288`).
// Every publication allocates a fresh frozen snapshot node whose object
// identity distinguishes publications across A -> B -> A, version wrap, and
// distinct AtomicRef instances without payload equality.

import { toInt64 } from "./fixed_width.ts";

export interface AtomicRefSnapshot {
  readonly version: bigint;
  readonly value: unknown;
}

export interface AtomicRefCell {
  current: AtomicRefSnapshot;
  nextVersion: bigint;
}

const makeSnapshot = (version: bigint, value: unknown): AtomicRefSnapshot =>
  Object.freeze({ version, value });

export const atomicRefMake = (initial: unknown): AtomicRefCell => ({
  current: makeSnapshot(0n, initial),
  nextVersion: 1n,
});

export const atomicRefLoad = (cell: AtomicRefCell): AtomicRefSnapshot => cell.current;

export const atomicRefValue = (snap: AtomicRefSnapshot): unknown => snap.value;

export const atomicRefVersion = (snap: AtomicRefSnapshot): bigint => toInt64(snap.version);

export const atomicRefSamePublication = (
  a: AtomicRefSnapshot,
  b: AtomicRefSnapshot,
): boolean => a === b;

export const atomicRefStore = (nextValue: unknown, cell: AtomicRefCell): AtomicRefSnapshot => {
  const snap = makeSnapshot(cell.nextVersion, nextValue);
  cell.nextVersion += 1n;
  cell.current = snap;
  return snap;
};

export const atomicRefSwap = (nextValue: unknown, cell: AtomicRefCell): AtomicRefSnapshot => {
  const prev = cell.current;
  const snap = makeSnapshot(cell.nextVersion, nextValue);
  cell.nextVersion += 1n;
  cell.current = snap;
  return prev;
};

export const atomicRefCompareExchange = (
  expected: AtomicRefSnapshot,
  desired: unknown,
  cell: AtomicRefCell,
): [boolean, AtomicRefSnapshot] => {
  if (cell.current === expected) {
    const snap = makeSnapshot(cell.nextVersion, desired);
    cell.nextVersion += 1n;
    cell.current = snap;
    return [true, snap];
  }
  return [false, cell.current];
};
