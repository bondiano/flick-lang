// Disjoint exclusive OwnedArray ranges and slices for JS / Effect-TS (`#1305`).
// Splitting and joining reuse the exact same backing array without copying
// elements, checking backing identity and exact half-open adjacency on join.

export interface OwnedArrayBacking {
  readonly slots: unknown[];
}

export interface OwnedArrayHandle {
  readonly backing: OwnedArrayBacking;
  readonly start: number;
  readonly end: number;
}

const makeHandle = (
  backing: OwnedArrayBacking,
  start: number,
  end: number,
): OwnedArrayHandle => Object.freeze({ backing, start, end });

export const ownedArrayMake = (n: number, item: unknown): OwnedArrayHandle => {
  const len = n > 0 ? Math.trunc(n) : 0;
  const slots: unknown[] = Array.from({ length: len }, () => item);
  return makeHandle({ slots }, 0, len);
};

export const ownedArrayFromList = (xs: readonly unknown[]): OwnedArrayHandle => {
  const slots = xs.slice();
  return makeHandle({ slots }, 0, slots.length);
};

export const ownedArrayLength = (arr: OwnedArrayHandle): [number, OwnedArrayHandle] => [
  arr.end - arr.start,
  arr,
];

export const ownedArrayRange = (
  arr: OwnedArrayHandle,
): [[number, number], OwnedArrayHandle] => [[arr.start, arr.end], arr];

export const ownedArrayBackingId = (
  arr: OwnedArrayHandle,
): [OwnedArrayBacking, OwnedArrayHandle] => [arr.backing, arr];

export const ownedArraySameBacking = (
  a: OwnedArrayBacking,
  b: OwnedArrayBacking,
): boolean => a === b;

export const ownedArrayGet = (
  arr: OwnedArrayHandle,
  index: number,
): [unknown, OwnedArrayHandle] => [arr.backing.slots[arr.start + index], arr];

export const ownedArraySet = (
  arr: OwnedArrayHandle,
  index: number,
  value: unknown,
): OwnedArrayHandle => {
  arr.backing.slots[arr.start + index] = value;
  return arr;
};

export const ownedArraySwap = (
  arr: OwnedArrayHandle,
  index: number,
  value: unknown,
): [unknown, OwnedArrayHandle] => {
  const slot = arr.start + index;
  const prev = arr.backing.slots[slot];
  arr.backing.slots[slot] = value;
  return [prev, arr];
};

export const ownedArraySplitAt = (
  arr: OwnedArrayHandle,
  mid: number,
): [OwnedArrayHandle, OwnedArrayHandle] => {
  const cut = arr.start + mid;
  return [
    makeHandle(arr.backing, arr.start, cut),
    makeHandle(arr.backing, cut, arr.end),
  ];
};

export const ownedArrayJoin = (
  left: OwnedArrayHandle,
  right: OwnedArrayHandle,
): [number, OwnedArrayHandle, OwnedArrayHandle] => {
  if (left.backing !== right.backing) {
    return [1, left, right];
  }
  if (left.end === right.start) {
    return [0, makeHandle(left.backing, left.start, right.end), right];
  }
  if (right.end === left.start) {
    return [2, left, right];
  }
  if (left.start < right.end && right.start < left.end) {
    return [3, left, right];
  }
  return [4, left, right];
};

export const ownedArrayIntoList = (arr: OwnedArrayHandle): unknown[] =>
  arr.backing.slots.slice(arr.start, arr.end);

export const ownedArrayStorageLength = (
  arr: OwnedArrayHandle,
): [number, OwnedArrayHandle] => [arr.backing.slots.length, arr];

/** The storage itself: the caller has checked that `arr` covers all of it. */
export const ownedArrayShare = (arr: OwnedArrayHandle): unknown[] => arr.backing.slots;

export const ownedArrayAsSlice = (
  arr: OwnedArrayHandle,
): [OwnedArrayHandle, OwnedArrayHandle] => [arr, arr];

export const ownedArraySliceLength = (s: OwnedArrayHandle): number => s.end - s.start;

export const ownedArraySliceOffset = (s: OwnedArrayHandle): number => s.start;

export const ownedArraySliceBackingId = (s: OwnedArrayHandle): OwnedArrayBacking =>
  s.backing;

export const ownedArraySliceGet = (s: OwnedArrayHandle, index: number): unknown =>
  s.backing.slots[s.start + index];

export const ownedArraySliceSet = (
  s: OwnedArrayHandle,
  index: number,
  value: unknown,
): void => {
  s.backing.slots[s.start + index] = value;
};

export const ownedArraySliceSwap = (
  s: OwnedArrayHandle,
  index: number,
  value: unknown,
): unknown => {
  const slot = s.start + index;
  const prev = s.backing.slots[slot];
  s.backing.slots[slot] = value;
  return prev;
};

export const ownedArraySliceToList = (s: OwnedArrayHandle): unknown[] =>
  s.backing.slots.slice(s.start, s.end);
