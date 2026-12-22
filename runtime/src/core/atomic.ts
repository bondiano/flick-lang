// Typed scalar atomic field operations on JS storage records (`#1285`).
// JS fibers run cooperatively on one thread, so each synchronous operation
// executes as one indivisible step without yielding, while separate load +
// store calls remain distinct events that can interleave across fibers.

import { toInt8, toInt16, toInt32, toInt64, toUInt8, toUInt16, toUInt32, toUInt64 } from "./fixed_width.ts";

type Fields = Record<string, unknown>;

const wrapInt = (tag: number, value: number | bigint): number | bigint => {
  switch (tag) {
    case 1:
      return toInt32(value);
    case 2:
      return toInt8(value);
    case 3:
      return toInt16(value);
    case 4:
      return toInt64(value);
    case 5:
      return toUInt8(value);
    case 6:
      return toUInt16(value);
    case 7:
      return toUInt32(value);
    case 8:
      return toUInt64(value);
    default:
      return value;
  }
};

const addWrapped = (tag: number, a: unknown, b: unknown): number | bigint => {
  if (typeof a === "bigint" && typeof b === "bigint") {
    return wrapInt(tag, a + b);
  }
  if (typeof a === "number" && typeof b === "number") {
    return wrapInt(tag, a + b);
  }
  throw new TypeError("atomic integer operand must be a number or bigint");
};

const subWrapped = (tag: number, a: unknown, b: unknown): number | bigint => {
  if (typeof a === "bigint" && typeof b === "bigint") {
    return wrapInt(tag, a - b);
  }
  if (typeof a === "number" && typeof b === "number") {
    return wrapInt(tag, a - b);
  }
  throw new TypeError("atomic integer operand must be a number or bigint");
};

export const atomicFieldLoad = (_tag: number, label: string, record: Fields): unknown =>
  record[label];

export const atomicFieldStore = (
  _tag: number,
  label: string,
  value: unknown,
  record: Fields,
): void => {
  record[label] = value;
};

export const atomicFieldSwap = (
  _tag: number,
  label: string,
  value: unknown,
  record: Fields,
): unknown => {
  const prev = record[label];
  record[label] = value;
  return prev;
};

export const atomicFieldFetchAdd = (
  tag: number,
  label: string,
  [, delta]: readonly [unknown, unknown],
  record: Fields,
): unknown => {
  const prev = record[label];
  record[label] = addWrapped(tag, prev, delta);
  return prev;
};

export const atomicFieldFetchSub = (
  tag: number,
  label: string,
  [, delta]: readonly [unknown, unknown],
  record: Fields,
): unknown => {
  const prev = record[label];
  record[label] = subWrapped(tag, prev, delta);
  return prev;
};

export const atomicFieldCompareExchange = (
  _tag: number,
  label: string,
  [, expected, desired]: readonly [unknown, unknown, unknown],
  record: Fields,
): [boolean, unknown] => {
  const prev = record[label];
  if (prev === expected) {
    record[label] = desired;
    return [true, prev];
  }
  return [false, prev];
};
