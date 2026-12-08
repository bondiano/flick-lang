// Requests the client of HttpApi would never send.
export const post = async (url, body) => {
  const r = await fetch(url, { method: "POST", headers: { "content-type": "application/json" }, body });
  return `${r.status} ${await r.text()}`;
};
export const get = async (url) => {
  const r = await fetch(url);
  return `${r.status} ${r.headers.get("content-type")} ${(await r.text()).length > 0}`;
};
export const text = async (url) => (await fetch(url)).text();
/** Starts a request without waiting for it; `wait` gives its outcome. */
export const start = (url) => fetch(url).then(async (r) => `${r.status} ${await r.text()}`).catch((e) => `failed: ${e.message}`);
export const wait = (pending) => typeof pending === "function" ? pending() : pending;
export const head = async (url) => String((await fetch(url, { method: "HEAD" })).status);

/** A WebSocket client of the raw connection, whose handshake carries a token. */
import { randomBytes } from "node:crypto";
import { connect as dial } from "node:net";

const encoder = new TextEncoder();
const decoder = new TextDecoder();

/** Wakes the reads waiting for more bytes. */
const wake = (client) => {
  const waiters = client.waiters;
  client.waiters = [];
  for (const resolve of waiters) resolve();
};

const more = (client) => new Promise((resolve) => client.waiters.push(resolve));

/** The next frame: its op and its payload, or op 8 once the connection closed. */
const readFrame = async (client) => {
  for (;;) {
    const buffer = client.buffer;
    if (buffer.length >= 2) {
      const op = buffer[0] & 0x0f;
      let length = buffer[1] & 0x7f;
      let at = 2;
      if (length === 126 && buffer.length >= 4) {
        length = buffer.readUInt16BE(2);
        at = 4;
      } else if (length === 127 && buffer.length >= 10) {
        length = Number(buffer.readBigUInt64BE(2));
        at = 10;
      }
      if (length < 126 || (length >= 126 && buffer.length >= at)) {
        if (buffer.length >= at + length) {
          const payload = buffer.subarray(at, at + length);
          client.buffer = buffer.subarray(at + length);
          return { op, payload };
        }
      }
    }
    if (client.closed) return { op: 8, payload: Buffer.alloc(0), closed: true };
    await more(client);
  }
};

const writeFrame = (client, op, payload) => {
  const mask = randomBytes(4);
  let head;
  if (payload.length < 126) {
    head = Buffer.from([0x80 | op, 0x80 | payload.length]);
  } else if (payload.length <= 0xffff) {
    head = Buffer.from([0x80 | op, 0x80 | 126, payload.length >> 8, payload.length & 0xff]);
  } else {
    head = Buffer.alloc(10);
    head[0] = 0x80 | op;
    head[1] = 0x80 | 127;
    head.writeBigUInt64BE(BigInt(payload.length), 2);
  }
  const masked = Buffer.alloc(payload.length);
  for (let i = 0; i < payload.length; i++) masked[i] = payload[i] ^ mask[i % 4];
  client.socket.write(Buffer.concat([head, mask, masked]));
};

export const connect = (url, token) =>
  new Promise((resolve, reject) => {
    const target = new URL(url);
    const socket = dial({ host: target.hostname, port: Number(target.port) });
    const key = randomBytes(16).toString("base64");
    const head = [
      `GET ${target.pathname}${target.search} HTTP/1.1`,
      `Host: ${target.host}`,
      "Upgrade: websocket",
      "Connection: Upgrade",
      `Sec-WebSocket-Key: ${key}`,
      "Sec-WebSocket-Version: 13",
    ];
    if (token !== "") head.push(`Authorization: ${token}`);
    const client = { socket, buffer: Buffer.alloc(0), waiters: [], closed: false, status: 0, body: "" };
    socket.on("error", reject);
    socket.on("close", () => {
      client.closed = true;
      wake(client);
    });
    socket.on("data", (chunk) => {
      client.buffer = Buffer.concat([client.buffer, chunk]);
      wake(client);
    });
    socket.write(`${head.join("\r\n")}\r\n\r\n`);
    const settle = async () => {
      // the status line and the headers, then the body of a refusal
      for (;;) {
        const end = client.buffer.indexOf("\r\n\r\n");
        if (end >= 0) {
          const head = decoder.decode(client.buffer.subarray(0, end));
          client.status = Number(head.split(" ")[1]);
          client.buffer = client.buffer.subarray(end + 4);
          if (client.status !== 101) {
            for (;;) {
              if (client.closed) break;
              await more(client);
            }
            client.body = decoder.decode(client.buffer);
          }
          resolve(client);
          return;
        }
        if (client.closed) {
          throw new Error(`the connection closed before the response headers: ${JSON.stringify(decoder.decode(client.buffer))}`);
        }
        await more(client);
      }
    };
    settle().catch(reject);
  });

export const status = (client) => String(client.status);
export const body = (client) => client.body;
export const sendText = (client, text) => {
  writeFrame(client, 1, encoder.encode(text));
  return Promise.resolve();
};
export const sendBytes = (client, bytes) => {
  writeFrame(client, 2, Uint8Array.from(bytes));
  return Promise.resolve();
};
/** The next message: its kind and content, or `closed`. */
export const receive = async (client) => {
  for (;;) {
    const frame = await readFrame(client);
    if (frame.op === 8) {
      if (frame.closed || frame.payload.length < 2) return "closed";
      return `closed ${frame.payload.readUInt16BE(0)}`;
    }
    if (frame.op === 9) {
      writeFrame(client, 10, frame.payload);
      continue;
    }
    if (frame.op === 10) continue;
    if (frame.op === 1) return `text ${decoder.decode(frame.payload)}`;
    return `bytes ${Array.from(frame.payload).join(",")}`;
  }
};
/** Starts a read of the next message, whose result `wait` gives. */
export const watchReceive = (client) => () => receive(client);
/** Closes the connection from the client side. */
export const closeClient = (client) => {
  writeFrame(client, 8, Buffer.from([0x03, 0xe8]));
  return Promise.resolve();
};
/** A defect of the handler's connection. */
export const crash = () => {
  throw new Error("a defect of one socket");
};
