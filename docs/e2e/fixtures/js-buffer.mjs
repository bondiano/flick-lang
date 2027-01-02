// `Js.Buffer` in a browser: its worker, its buffers and its refusals.
import { bytesFromHost, bytesToList } from "@flick-lang/runtime/core/bytes";
import { lentBytes } from "@flick-lang/runtime/core/host_loan";
import {
  jsBufferAdopt,
  jsBufferLend,
  jsBufferMake,
  jsBufferToBytes,
  jsBufferTransfer,
} from "@flick-lang/runtime/core/js_buffer";

const shown = (buffer) => bytesToList(jsBufferToBytes(buffer));
const failed = (run) => {
  try {
    run();
    return "ran";
  } catch (error) {
    return error.message;
  }
};
const next = (target) => new Promise((resolve) => { target.onmessage = (event) => resolve(event.data); });

const source = `onmessage = ({ data }) => {
  const bytes = new Uint8Array(data);
  for (let i = 0; i < bytes.length; i++) bytes[i] += 1;
  postMessage(data, [data]);
};`;
const worker = new Worker(URL.createObjectURL(new Blob([source], { type: "text/javascript" })));

const seen = {};
const buffer = jsBufferMake(3);
jsBufferLend(buffer, (slot) => {
  const lent = lentBytes({ _0: { block: slot, offset: 0, length: 3 } });
  seen.inPlace = lent.buffer === buffer;
  crypto.getRandomValues(lent);
  lent.set([1, 2, 3]);
});
seen.written = shown(buffer);

let answer = next(worker);
seen.sent = jsBufferTransfer(worker, buffer);
seen.left = buffer.detached;
const back = jsBufferAdopt(await answer);
seen.back = shown(back);
answer = next(worker);
jsBufferTransfer(worker, back);
seen.again = shown(jsBufferAdopt(await answer));

seen.refused = jsBufferTransfer({}, jsBufferMake(1))?.[1].byteLength;
worker.terminate();
const late = jsBufferMake(1);
seen.stopped = [jsBufferTransfer(worker, late), late.detached];

const file = new Uint8Array(await new Blob(["xyz"]).arrayBuffer());
seen.file = bytesToList(bytesFromHost(file.subarray(1)));
seen.part = failed(() => jsBufferAdopt(file.subarray(1)));
seen.whole = shown(jsBufferAdopt(file));
seen.gone = failed(() => bytesFromHost(file));
const resizable = new ArrayBuffer(4, { maxByteLength: 8 });
const tail = new Uint8Array(resizable, 2, 2);
resizable.resize(3);
seen.cutOff = failed(() => bytesFromHost(tail));
seen.wasm = failed(() => jsBufferAdopt(new WebAssembly.Memory({ initial: 1 }).buffer));

document.querySelector("output").textContent = JSON.stringify(seen);
