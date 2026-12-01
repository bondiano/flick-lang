import { readPipe, writePipe, type PipeKeys } from "./pipe-wire.ts";

const frameLimit = 1024 * 1024;
const batchCount = 32;
const heartbeatMs = 45_000;
const deliveryMs = 60_000;
const encoder = new TextEncoder();
const invalid = () => new Error("pipe-invalid");

// Lengths are UTF-16 offsets. Keeping frame bodies verbatim avoids doubling an
// already JSON-encoded room snapshot and permits newlines in individual frames.
function unpack(packet: string): { sequence: number; frames: string[] } {
  const end = packet.indexOf("\n");
  if (end < 0 || end > 512) throw invalid();
  const header: unknown = JSON.parse(packet.slice(0, end));
  if (!Array.isArray(header) || header.length < 1 || header.length > 1 + batchCount) throw invalid();
  const [sequence, ...lengths] = header;
  if (!Number.isSafeInteger(sequence) || sequence < 1) throw invalid();
  const frames: string[] = [];
  let pos = end + 1;
  for (const length of lengths) {
    if (!Number.isSafeInteger(length) || length < 0 || pos + length > packet.length) throw invalid();
    frames.push(packet.slice(pos, pos + length));
    pos += length;
  }
  if (pos !== packet.length) throw invalid();
  return { sequence, frames };
}

async function operation<T>(signal: AbortSignal, ms: number, run: (step: AbortSignal) => Promise<T>) {
  const controller = new AbortController();
  const abort = () => controller.abort();
  if (signal.aborted) abort();
  signal.addEventListener("abort", abort, { once: true });
  const timer = setTimeout(abort, ms);
  try {
    return await run(controller.signal);
  } finally {
    clearTimeout(timer);
    signal.removeEventListener("abort", abort);
    abort();
  }
}

function pause(signal: AbortSignal, ms: number) {
  return new Promise<void>(resolve => {
    const finish = () => {
      clearTimeout(timer);
      signal.removeEventListener("abort", finish);
      resolve();
    };
    const timer = setTimeout(finish, ms);
    if (signal.aborted) finish();
    else signal.addEventListener("abort", finish, { once: true });
  });
}

export function openPipeLink(keys: PipeKeys, hosting: boolean, signal: AbortSignal, callbacks: {
  data(text: string): void; close(reason: string): void;
}) {
  const out = hosting ? "link/host" : "link/guest";
  const incoming = hosting ? "link/guest" : "link/host";
  const life = new AbortController();
  const pending: { text: string; bytes: number }[] = [];
  let queuedBytes = 0;
  let sending = false;
  let heartbeat = false;
  let sequence = 1;
  let expected = 1;
  let lastContact = Date.now();

  const maintenance = setInterval(() => {
    const idle = Date.now() - lastContact;
    if (idle > heartbeatMs * 4) fail("room-unreachable");
    else if (!hosting && idle >= heartbeatMs && !sending) {
      heartbeat = true;
      startSender();
    }
  }, heartbeatMs);

  function cancel() {
    signal.removeEventListener("abort", cancel);
    clearInterval(maintenance);
    life.abort();
    pending.length = 0;
    queuedBytes = 0;
  }

  function fail(reason: string) {
    if (life.signal.aborted) return;
    cancel();
    callbacks.close(reason);
  }

  async function deliver(packet: string, id: number) {
    const deadline = Date.now() + deliveryMs;
    let delay = 100;
    while (!life.signal.aborted) {
      try {
        await operation(life.signal, 8000, async step => {
          const [receipt] = await Promise.all([
            readPipe(keys, out + "/ack/" + id, step, 64),
            writePipe(keys, out, packet, step),
          ]);
          if (receipt !== "ok") throw invalid();
        });
        lastContact = Date.now();
        return;
      } catch (error) {
        if ((error instanceof Error && error.message === "pipe-invalid") || Date.now() >= deadline) throw error;
        await pause(life.signal, delay);
        delay = Math.min(delay * 2, 1500);
      }
    }
  }

  async function sendPending() {
    while (!life.signal.aborted && (pending.length || heartbeat)) {
      heartbeat = false;
      const batch: string[] = [];
      let bytes = 0;
      for (const frame of pending) {
        if (batch.length === batchCount || bytes + frame.bytes > frameLimit) break;
        bytes += frame.bytes;
        batch.push(frame.text);
      }
      const header = JSON.stringify([sequence, ...batch.map(frame => frame.length)]);
      await deliver(header + "\n" + batch.join(""), sequence++);
      if (life.signal.aborted) return;
      pending.splice(0, batch.length);
      queuedBytes -= bytes;
    }
  }

  function startSender() {
    if (sending) return;
    sending = true;
    queueMicrotask(() => {
      void sendPending().catch(() => fail("room-unreachable")).finally(() => {
        sending = false;
        if (!life.signal.aborted && (pending.length || heartbeat)) startSender();
      });
    });
  }

  async function receive() {
    let delay = 100;
    while (!life.signal.aborted) {
      let packet: string;
      try {
        packet = await readPipe(keys, incoming, life.signal, frameLimit + 512 + 28);
      } catch (error) {
        if (error instanceof Error && error.message === "pipe-invalid") throw error;
        await pause(life.signal, delay);
        delay = Math.min(delay * 2, 1500);
        continue;
      }
      if (life.signal.aborted) return;
      delay = 100;
      if (packet === "bye") return fail("room-gone");
      const { sequence: id, frames } = unpack(packet);
      if (id > expected) throw invalid();
      if (id < expected - 1) continue;
      lastContact = Date.now();
      if (id === expected) {
        expected++;
        for (const frame of frames) {
          if (life.signal.aborted) return;
          callbacks.data(frame);
        }
      }
      // A repeated batch needs a fresh receipt, even when it was already applied.
      try {
        await operation(life.signal, 4000, step => writePipe(keys, incoming + "/ack/" + id, "ok", step));
      } catch {
        // A missing receipt triggers retransmission on the sender.
      }
    }
  }

  if (signal.aborted) cancel();
  else {
    signal.addEventListener("abort", cancel, { once: true });
    void receive().catch(() => fail("room-unreachable"));
  }

  return {
    send(text: string) {
      if (life.signal.aborted) throw new Error("room-unreachable");
      const bytes = text.length <= frameLimit ? encoder.encode(text).length : frameLimit + 1;
      if (bytes > frameLimit || pending.length >= 256 || queuedBytes + bytes > 4 * frameLimit) {
        fail("room-unreachable");
        throw new Error("room-unreachable");
      }
      pending.push({ text, bytes });
      queuedBytes += bytes;
      startSender();
    },
    close(notify = true) {
      if (life.signal.aborted) return;
      cancel();
      if (notify) {
        // Allow an outstanding receipt at the receiver to finish before its next read.
        void writePipe(keys, out, "bye", AbortSignal.timeout(6000)).catch(() => {});
      }
    },
  };
}
