// What a JavaScript library does with bytes it gets in place.
import { MessageChannel, Worker, receiveMessageOnPort } from "node:worker_threads";

let calls = 0;
export const calledTimes = () => calls;

export const describe = (bytes) => {
  calls++;
  return `[${[...bytes]}] of ${bytes.buffer.byteLength}`;
};
export const fill = (bytes, value) => { calls++; bytes.fill(value); };
export const move = (to, from) => { calls++; to.set(from); return from.length; };

// whether a second loan is of the memory of the first
let first;
export const same = (bytes) => {
  const again = first === bytes.buffer;
  first = bytes.buffer;
  return again;
};

// the buffer itself: the call may fail, and may take its time
export const load = (buffer, value, fails) => {
  const half = buffer.byteLength / 2;
  new Uint8Array(buffer, 0, half).fill(value);
  if (fails) throw new Error("the disk is gone");
  return half;
};
let lingered = "never";
export const linger = async (buffer, signal) => {
  await new Promise((done) => { signal.addEventListener("abort", done); });
  await new Promise((done) => { setTimeout(done, 20); });
  new Uint8Array(buffer).fill(77);
  lingered = `[${[...new Uint8Array(buffer)]}]`;
  return 0;
};
export const lingeredWith = () => lingered;

// a callback runs during the loan, and is kept past it
let kept;
export const each = (bytes, f) => {
  kept = f;
  return bytes.reduce((total, byte) => total + f(byte), 0);
};
export const callKept = (i) => kept(i);

export const steal = (bytes) => { structuredClone(bytes.buffer, { transfer: [bytes.buffer] }); };

export const hostMemory = (kind) => {
  const bytes = Uint8Array.from([1, 2, 3, 4]);
  switch (kind) {
    case "buffer": return bytes.buffer;
    case "view": return bytes;
    case "data view": return new DataView(bytes.buffer);
    case "resizable": {
      const buffer = new ArrayBuffer(4, { maxByteLength: 8 });
      new Uint8Array(buffer).fill(5);
      return buffer;
    }
    case "part": return bytes.subarray(1);
    case "pooled": return Buffer.from("abc");
    case "shared": return new SharedArrayBuffer(4);
    case "wasm": return new WebAssembly.Memory({ initial: 1 }).buffer;
    case "detached": {
      const { buffer } = bytes;
      structuredClone(buffer, { transfer: [buffer] });
      return buffer;
    }
    case "text": return "abc";
    default: throw new Error(kind);
  }
};
// whether an alias the host kept still reaches the memory
let alias;
export const aliased = () => { alias = Uint8Array.from([7, 7]); return alias; };
export const aliasLength = () => alias.length;

const channel = new MessageChannel();
export const port = (kind) => {
  switch (kind) {
    case "open": return channel.port1;
    case "none": return {};
    case "refuses": return { postMessage() { throw new Error("no room"); } };
    case "closed": {
      const { port1 } = new MessageChannel();
      port1.close();
      return port1;
    }
    default: throw new Error(kind);
  }
};
export const arrived = () => {
  const got = receiveMessageOnPort(channel.port2);
  return got === undefined ? "nothing" : `[${[...new Uint8Array(got.message)]}]`;
};
export const closeChannel = () => channel.port1.close();

// a worker adds one to each byte and sends the memory back
const source = `
  const { parentPort } = require("node:worker_threads");
  parentPort.on("message", (buffer) => {
    const bytes = new Uint8Array(buffer);
    for (let i = 0; i < bytes.length; i++) bytes[i] += 1;
    parentPort.postMessage(buffer, [buffer]);
  });
`;
export const startWorker = () => new Worker(source, { eval: true });
export const answer = (worker, signal) => new Promise((done, fail) => {
  worker.once("message", done);
  worker.once("error", fail);
  signal?.addEventListener("abort", () => { fail(new Error("no longer awaited")); });
});
export const stopWorker = async (worker) => { await worker.terminate(); };
