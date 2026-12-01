import assert from "node:assert/strict";
import { test } from "node:test";
import { parseRoomInvite, roomInviteUrl, roomServerOrigin } from "../src/repl/room-invite.ts";

const page = "https://bondiano.github.io/flick-lang/ru/repl/";
const server = "https://rooms.example.org";
const keys = { id: "Abc123-_".repeat(4), invite: "New456-_".repeat(4) };

test("the reusable link round trips through the fragment with only the guest capability", () => {
  const room = { ...keys, token: "private-host-token" };
  const link = roomInviteUrl(page + "?test=1#old", server, room);
  assert.equal(new URL(link).search, "");
  assert.equal(new URL(link).pathname, "/flick-lang/ru/repl/");
  assert.ok(!link.includes("private-host-token"));
  assert.deepEqual(parseRoomInvite(link), { ...keys, origin: server });
  assert.equal(parseRoomInvite(page + "#section"), undefined);
});

test("a trusted same-origin LAN page can host locally, and a public HTTPS page requires HTTPS", () => {
  const lan = "http://192.168.10.8:8787";
  assert.equal(roomServerOrigin(lan, lan + "/flick-lang/repl/"), lan);
  assert.equal(roomServerOrigin(lan, page), undefined);
  assert.equal(roomServerOrigin("http://127.0.0.1:8787", page), undefined);
  for (const candidate of ["https://guest:pass@rooms.example.com", "https://rooms.example.com/api",
    "https://rooms.example.com/?invite=x", "https://rooms.example.com/#room", "javascript:alert(1)"]) {
    assert.equal(roomServerOrigin(candidate, page), undefined);
  }
});

test("malformed, incomplete and ambiguous room fragments can be distinguished from regular anchors", () => {
  const valid = roomInviteUrl(page, server, keys);
  for (const candidate of [page + "#flick-room=", valid + "&invite=" + keys.invite,
    valid.replace(keys.id, "bad%2Fpath"), valid.replace("https%3A", "http%3A")]) {
    assert.equal(parseRoomInvite(candidate), null);
  }
});

test("a relay invitation pins the host public key and keeps legacy room identifiers separate", () => {
  const relay = "https://ppng.io";
  const id = Buffer.concat([Buffer.of(4), Buffer.alloc(64, 7)]).toString("base64url");
  const room = { ...keys, id };
  assert.deepEqual(parseRoomInvite(roomInviteUrl(page, relay, room)), { ...room, origin: relay });
  assert.equal(parseRoomInvite(roomInviteUrl(page, relay, keys)), null);
  assert.equal(parseRoomInvite(roomInviteUrl(page, relay, { ...room, id: "A" + id.slice(1) })), null);
  assert.equal(parseRoomInvite(roomInviteUrl(page, server, room)), null);
  assert.deepEqual(parseRoomInvite(roomInviteUrl(page, "https://0.peerjs.com", keys)),
    { ...keys, origin: "https://0.peerjs.com" });
});
