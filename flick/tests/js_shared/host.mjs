import { Worker, isMainThread, parentPort, workerData } from "node:worker_threads";
import { availableParallelism } from "node:os";

// a worker runs this same program, and only its number and the memory come from here
export const me = () => (isMainThread ? null : workerData);
export const start = (id) => new Worker(process.argv[1], { workerData: id });
export const message = (signal) => new Promise((done, fail) => {
  parentPort.once("message", (value) => { parentPort.unref(); done(value); });
  signal.addEventListener("abort", () => { fail(new Error("no longer awaited")); });
});

// one that fails leaves the others at the barrier, so all of them stop
export const ended = (workers, signal) => {
  const stop = () => Promise.all(workers.map((worker) => worker.terminate()));
  signal.addEventListener("abort", stop);
  return Promise.all(workers.map((worker) => new Promise((done, fail) => {
    worker.once("error", fail);
    worker.once("exit", (code) => { code === 0 ? done(code) : fail(new Error(`a worker ended with ${code}`)); });
  }))).then(() => {}, async (error) => { await stop(); throw error; });
};

export const quit = (why) => { console.error(why); process.exit(1); };
// what differs from run to run goes to the log of the test
export const note = (text) => {
  console.error(`Node ${process.versions.node}, V8 ${process.versions.v8}, ${process.platform}-${process.arch}, ${availableParallelism()} threads, lock-free ${Atomics.isLockFree(4)}: ${text}`);
};

export const hostMemory = (kind) => {
  switch (kind) {
    case "SharedArrayBuffer": return new SharedArrayBuffer(12);
    case "part": return new Int32Array(new SharedArrayBuffer(12), 4, 1);
    case "growable": {
      const memory = new SharedArrayBuffer(4, { maxByteLength: 64 });
      queueMicrotask(() => memory.grow(64));
      return memory;
    }
    case "WebAssembly.Memory": return new WebAssembly.Memory({ initial: 1, maximum: 1, shared: true }).buffer;
    case "ArrayBuffer": return new ArrayBuffer(8);
    case "Int32Array": return new Int32Array(2);
    case "Uint8Array": return new Uint8Array(new SharedArrayBuffer(8));
    case "odd": return new SharedArrayBuffer(6);
    case "text": return "cells";
    default: throw new Error(kind);
  }
};
export const nobody = () => ({});
