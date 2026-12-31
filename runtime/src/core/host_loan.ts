// The bytes of a loan a host function reads or writes in place.
import { ArenaBuffer } from "./Arena.ts";

/** A `Range`, which names its cells, or a `Writer`, which has only a block. */
interface Loan {
  readonly _0: {
    readonly offset: number;
    readonly length: number;
    readonly block?: unknown;
    readonly cells?: { readonly _0: unknown };
  };
}

const refuse = (reason: string): never => {
  throw new Error(`${reason}: copy them with \`Js.Buffer.of_range\` and lend the copy`);
};

const bytesOf = ({ _0: { offset, length, block, cells } }: Loan): Uint8Array => {
  if (length === 0) return new Uint8Array(0);
  const storage = block ?? cells?._0;
  if (!(storage instanceof ArenaBuffer)) return refuse("the bytes of a `Buffer.Local` are in an ordinary array");
  const items = storage.at(offset);
  if (!(items instanceof Uint8Array)) return refuse("the elements are no bytes");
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
