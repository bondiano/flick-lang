// The bytes of a loan a host function reads or writes in place.
import { ArenaBuffer } from "./Arena.ts";

/** A `Range`, which names its cells, or a `Writer`, which has only a block. */
export interface Loan {
  readonly _0: {
    readonly offset: number;
    readonly length: number;
    readonly block?: unknown;
    readonly cells?: { readonly _0: unknown };
  };
}

export const MOVED = "the host moved the memory of a `Js.Buffer` that was only lent to it";

const refuse = (reason: string): never => {
  throw new Error(`${reason}: copy them with \`Js.Buffer.copy_from\` or \`Js.Buffer.copy_range\` and give it the copy`);
};

const storageOf = ({ _0: { block, cells } }: Loan): unknown => block ?? cells?._0;

const bytesOf = (loan: Loan): Uint8Array => {
  const { offset, length } = loan._0;
  if (length === 0) return new Uint8Array(0);
  const storage = storageOf(loan);
  if (!(storage instanceof ArenaBuffer)) return refuse("the bytes of a `Buffer.Local` are in an ordinary array");
  const items = storage.at(offset);
  if (!(items instanceof Uint8Array)) return refuse("the elements are no bytes");
  // a view of nothing had bytes until its buffer was detached
  if (items.length === 0) throw new Error(MOVED);
  // any view gives the host its whole buffer
  const whole = items.buffer.byteLength;
  if (storage.first + offset !== 0 || length !== whole) {
    return refuse(`the range is ${length} of the ${whole} bytes of its buffer, and a host reaches all of them through a view`);
  }
  return items;
};

/**
 * The bytes of `loan` in place, when they are a whole buffer. A writer comes
 * with the other loans of the call, which may not be of the same buffer.
 */
export const lentBytes = (loan: Loan, ...others: ReadonlyArray<Loan>): Uint8Array => {
  const bytes = bytesOf(loan);
  if (others.some((other) => bytesOf(other).buffer === bytes.buffer)) {
    throw new Error("a writer shares elements with another range of the same foreign call");
  }
  return bytes;
};

/** The bytes of `loan`, wherever they are, to copy at once. */
export const loanView = (loan: Loan): Uint8Array => {
  const { offset, length } = loan._0;
  if (length === 0) return new Uint8Array(0);
  const storage = storageOf(loan);
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- the other storage is a `Local.Array`
  const slots = storage instanceof ArenaBuffer ? storage.at(offset) : (storage as Array<number>);
  const first = storage instanceof ArenaBuffer ? storage.first + offset : offset;
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- the elements of the loan are bytes
  return slots instanceof Uint8Array ? slots.subarray(first, first + length) : Uint8Array.from(slots.slice(first, first + length) as Array<number>);
};
