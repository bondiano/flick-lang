import assert from "node:assert/strict";
import { test } from "node:test";

import {
  createPipeIdentity, makeAdmissionKeys, makePeerKeys, newPipeSecret, PIPE_ORIGIN, readPipe, writePipe,
} from "../src/repl/pipe-wire.ts";

async function pair() {
  const [host, guest, other] = await Promise.all([createPipeIdentity(), createPipeIdentity(), createPipeIdentity()]);
  const room = { id: host.publicKey, invite: newPipeSecret() };
  const hostKeys = await makePeerKeys(host, guest.publicKey, room, guest.publicKey);
  const guestKeys = await makePeerKeys(guest, host.publicKey, room, guest.publicKey);
  return { host, guest, other, room, hostKeys, guestKeys };
}

test("both endpoints derive an opaque mailbox and authenticate its direction and contents", async () => {
  const { host, guest, room, hostKeys, guestKeys } = await pair();
  assert.equal(host.privateKey.extractable, false);
  assert.match(host.publicKey, /^B[A-Za-z0-9_-]{86}$/);
  assert.match(room.invite, /^[A-Za-z0-9_-]{32}$/);
  const label = "host-to-guest/data";
  const url = await hostKeys.url(label);
  assert.equal(url, await guestKeys.url(label));
  assert.equal(new URL(url).origin, PIPE_ORIGIN);
  for (const secret of [room.id, room.invite, guest.publicKey, label]) assert.ok(!url.includes(secret));
  assert.notEqual(url, await guestKeys.url("guest-to-host/data"));
  const text = "\ufeffFlick says 你好 🌍";
  const first = await hostKeys.seal(label, text);
  const second = await hostKeys.seal(label, text);
  assert.notDeepEqual(first, second);
  assert.equal(await guestKeys.open(label, first), text);
  await assert.rejects(guestKeys.open("guest-to-host/data", first), /pipe-invalid/);
  first[first.length - 1] ^= 1;
  await assert.rejects(guestKeys.open(label, first), /pipe-invalid/);
});

test("room credentials, admissions and different guests have separate keys", async () => {
  const { host, guest, other, room, hostKeys } = await pair();
  const packet = await hostKeys.seal("join", "sensitive sample");
  const admission = await makeAdmissionKeys(room);
  const foreign = await makePeerKeys(other, host.publicKey, room, other.publicKey);
  const impostor = await makePeerKeys({ publicKey: host.publicKey, privateKey: other.privateKey },
    guest.publicKey, room, guest.publicKey);
  const secondRoom = { ...room, invite: newPipeSecret() };
  const otherRoom = await makePeerKeys(host, guest.publicKey, secondRoom, guest.publicKey);
  for (const keys of [admission, foreign, impostor, otherRoom]) {
    assert.notEqual(await keys.url("join"), await hostKeys.url("join"));
    await assert.rejects(keys.open("join", packet), /pipe-invalid/);
  }
  assert.notEqual(await admission.url("join"), await (await makeAdmissionKeys(secondRoom)).url("join"));
  assert.notEqual(await admission.url("join"), await (await makeAdmissionKeys({ ...room, id: other.publicKey })).url("join"));
  await assert.rejects(makeAdmissionKeys({ ...room, invite: "x" }), /pipe-invalid/);
  await assert.rejects(makePeerKeys(host, "A".repeat(87), room, guest.publicKey), /pipe-invalid/);
  await assert.rejects(foreign.open("join", new Uint8Array(10)), /pipe-invalid/);
});

const received = "[INFO] All receiver(s) was/were received successfully.\n";

test("GET and POST carry only sealed binary data, without credentials or referrers", async t => {
  const { hostKeys, guestKeys } = await pair();
  let packet: ArrayBuffer | undefined;
  const signal = new AbortController().signal;
  t.mock.method(globalThis, "fetch", async (url: string, init: RequestInit) => {
    assert.equal(url, await hostKeys.url("frame"));
    assert.equal(init.credentials, "omit");
    assert.equal(init.redirect, "error");
    assert.equal(init.referrerPolicy, "no-referrer");
    assert.equal(init.cache, "no-store");
    assert.equal(init.signal, signal);
    const headers = new Headers(init.headers);
    assert.ok(!headers.has("authorization") && !headers.has("content-type"));
    if (init.method === "POST") {
      packet = await new Response(init.body).arrayBuffer();
      return new Response("[INFO] Sent successfully!\n" + received);
    }
    assert.ok(packet);
    return new Response(packet);
  });
  await writePipe(hostKeys, "frame", "shared expression", signal);
  assert.ok(packet && !new TextDecoder().decode(packet).includes("shared expression"));
  assert.equal(await readPipe(guestKeys, "frame", signal), "shared expression");
});

test("a completed HTTP request alone is insufficient and contested paths can be retried", async t => {
  const { hostKeys } = await pair();
  const signal = new AbortController().signal;
  let reply = new Response("[INFO] Sent successfully!\n[INFO] All receiver(s) was/were aborted halfway.\n");
  t.mock.method(globalThis, "fetch", async () => reply);
  await assert.rejects(writePipe(hostKeys, "frame", "sample", signal), /pipe-unreachable/);
  reply = new Response("[ERROR] Another sender has been connected on '/test'.\n", { status: 400 });
  await assert.rejects(writePipe(hostKeys, "frame", "sample", signal), /pipe-busy/);
  reply = new Response("[ERROR] Unsupported method.", { status: 400 });
  await assert.rejects(readPipe(hostKeys, "frame", signal), /pipe-unreachable/);
  reply = new Response("", { status: 429 });
  await assert.rejects(readPipe(hostKeys, "frame", signal), /pipe-busy/);
});

test("oversized streaming and advertised responses are cancelled and aborted requests preserve their reason", async t => {
  const { hostKeys } = await pair();
  const signal = new AbortController().signal;
  let cancelled = 0;
  let declared = false;
  let status = 200;
  const fetcher = t.mock.method(globalThis, "fetch", async () => new Response(new ReadableStream({
    pull(controller) { controller.enqueue(new Uint8Array(500)); },
    cancel() { cancelled++; },
  }), { status, headers: declared ? { "content-length": "50000" } : undefined }));
  for (declared of [false, true]) {
    await assert.rejects(readPipe(hostKeys, "frame", signal, 32), /pipe-invalid/);
  }
  status = 400;
  declared = false;
  await assert.rejects(readPipe(hostKeys, "frame", signal), /pipe-unreachable/);
  status = 429;
  await assert.rejects(readPipe(hostKeys, "frame", signal), /pipe-busy/);
  assert.equal(cancelled, 4);
  const reason = new Error("left classroom");
  await assert.rejects(readPipe(hostKeys, "frame", AbortSignal.abort(reason)), err => err === reason);
  await assert.rejects(writePipe(hostKeys, "frame", "x", AbortSignal.abort(reason)), err => err === reason);
  assert.equal(fetcher.mock.callCount(), 4);
});
