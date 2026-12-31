// What a JavaScript library does with the bytes it gets and gives.
const show = (bytes) =>
  `${bytes.constructor.name} [${[...bytes]}] at ${bytes.byteOffset} of ${bytes.buffer.byteLength}`;

export const describe = (bytes) => show(bytes);
export const describeAll = (all) => all.map(show).join("; ");
export const describeField = (part) => `${part.name} ${show(part.data)}`;
export const describeOptional = (bytes) => (bytes === undefined ? "nothing" : show(bytes));

let kept;
export const keep = (bytes) => { kept = bytes; bytes.fill(9); };
export const keptNow = () => show(kept);

// a view of three bytes in a larger buffer, which the host changes later
const large = Uint8Array.from([90, 91, 1, 2, 3, 92, 93]);
export const part = () => large.subarray(2, 5);
export const change = () => { large.fill(0); };
export const pooled = () => Buffer.from("abc");
export const dataView = () => new DataView(Uint8Array.from([7, 8, 9, 10]).buffer, 1, 2);
export const parts = () => [large.subarray(0, 1), large.subarray(1, 2)];
export const maybe = (some) => (some ? large.subarray(5) : null);

export const give = (kind) => {
  const buffer = new ArrayBuffer(8, { maxByteLength: 16 });
  switch (kind) {
    case "tracking": {
      const view = new Uint8Array(buffer, 2);
      buffer.resize(5);
      return view.fill(4);
    }
    case "empty": return new Uint8Array(0);
    case "shared": return new Uint8Array(new SharedArrayBuffer(4), 1, 2).fill(6);
    case "detached": {
      const view = new Uint8Array(buffer);
      structuredClone(buffer, { transfer: [buffer] });
      return view;
    }
    case "cut off": {
      const view = new Uint8Array(buffer, 4, 4);
      buffer.resize(6);
      return view;
    }
    case "cut off view": {
      const view = new DataView(buffer, 4, 4);
      buffer.resize(6);
      return view;
    }
    case "words": return new Uint16Array(2);
    case "list": return [1, 2];
    default: throw new Error(kind);
  }
};
export const giveLater = async (kind) => { await null; return give(kind); };

export const eachPart = (f) => f(large.subarray(2, 3)) + f(large.subarray(3, 5));
let handler;
export const listen = (f) => { handler = f; };
export const emit = () => handler(large.subarray(2, 5)).then ? "promise" : "done";
export const reason = (error) => (error instanceof TypeError ? "TypeError: " : "") + error.message;
