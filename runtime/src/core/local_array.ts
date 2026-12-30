// The storage of `Local.Array`. Its elements are in an ordinary array, or in a
// typed one where the compiler knew a number type for them that takes fewer
// bytes so. Code that reads or writes an element does not tell the two apart.

import { alloc } from "../internal.ts";

type Slots = Array<unknown> | Numbers;
type Numbers = Int8Array | Int16Array | Int32Array | Uint8Array | Uint16Array | Uint32Array | Float32Array;
type Layout = new (from: number | ReadonlyArray<number>) => Numbers;

// The object of a typed array takes 200 bytes in V8 and that of an ordinary
// one 48 with 8 for each element: from here on no typed array is the larger.
const TYPED_FROM = 40;

/** `n` slots, each with `item`. */
export const localArrayMake = (n: number, item: unknown, layout?: Layout): Slots =>
  layout === undefined || n < TYPED_FROM || typeof item !== "number"
    ? alloc<unknown>(n).fill(item)
    : new layout(n).fill(item);

/** The elements of `list` in storage of their own. */
export const localArrayFromList = (list: ReadonlyArray<unknown>, layout?: Layout): Slots =>
  layout === undefined || list.length < TYPED_FROM
    ? list.slice()
    : // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- a layout comes with a number type
      new layout(list as ReadonlyArray<number>);

/** The current elements as a list, which is always an ordinary array. */
export const localArrayToList = (slots: Slots): Array<unknown> => {
  if (Array.isArray(slots)) return slots.slice();
  const list: Array<unknown> = [];
  for (let i = 0; i < slots.length; i++) list.push(slots[i]);
  return list;
};
