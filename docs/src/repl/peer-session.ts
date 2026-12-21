import { PeerTransport } from "./peer-transport.ts";
import { encodeCell, isSharedSource, isWireCell, recentCells, type LocalCell, type WireCell } from "./peer-cells.ts";
import { decodeWatches, encodeWatches, isWatchSnapshot, NO_WATCHES, type LocalWatch, type WatchSnapshot } from "./peer-watches.ts";
import { parseRoomInvite, PIPE_ORIGIN, roomInviteUrl, roomServerOrigin } from "./room-invite.ts";
import type { RoomClient } from "./room-transport.ts";

// The hosting tab executes queued inputs. A guest receives display records and
// acknowledgements, so its private compiler and VM stay available after leaving.
type Role = "local" | "host" | "guest";
type Phase = "idle" | "creating" | "offer" | "answering" | "answer" | "connecting" | "room-creating" | "room-joining";

interface Link<T extends Pick<PeerTransport, "send" | "close"> = Pick<PeerTransport, "send" | "close">> {
  readonly transport: T;
  readonly hosting: boolean;
  seeded: boolean;
  lastCell: number;
  sequence: number;
  outstanding: boolean;
}

interface Classroom {
  life: AbortController;
  origin: string;
  hosting: boolean;
  links: Map<string, Link>;
  client?: RoomClient;
  url?: string;
}

interface Input {
  source: string;
  origin?: Link;
}

const QUEUE_LIMIT = 64;
const guests = new Set<Link>();
let host: Link | undefined;
let pairing: Link<PeerTransport> | undefined;
let classroom: Classroom | undefined;
const publicSignaling = "https://0.peerjs.com";
let invitation = typeof window === "undefined" ? undefined : parseRoomInvite(window.location.href);
let phase: Phase = "idle";
let code = "";
let message = "";

let inputs: Input[] = [];
let active: Input | undefined;
let runTimer: ReturnType<typeof setTimeout> | undefined;
let statusScheduled = false;

let pendingSource = "";
let replace = false;
let updates: WireCell[] = [];
let updateChars = 0;

// The watches this tab shares as a host, and those a guest last received from its host.
let shared: WatchSnapshot = NO_WATCHES;
let sharedKey = "";
let received: WatchSnapshot = NO_WATCHES;

function role(): Role {
  if (host) return "guest";
  return classroom?.hosting || guests.size > 0 || pairing?.hosting || active || inputs.length > 0 ? "host" : "local";
}

function defaultRoomServer(): string {
  if (typeof window === "undefined") return "";
  const config = document.getElementById("flick-repl")?.dataset.roomServer;
  if (config) return roomServerOrigin(config, location.href) ?? "";
  const { hostname, origin } = location;
  return hostname === "flick-lang.dev" || hostname.endsWith(".github.io") ? PIPE_ORIGIN : origin;
}

async function roomConnector(origin: string) {
  switch (origin) {
    case PIPE_ORIGIN: return (await import("./pipe-room.ts")).openPipeRoom;
    case publicSignaling: return (await import("./p2p-room.ts")).openP2pRoom;
    default: return (await import("./room-transport.ts")).openClassroom;
  }
}

export function peerStatus() {
  return {
    role: role(), phase: host && !host.seeded ? "connecting" : phase, code, message: message || (invitation === null ? "room-invalid" : ""), peers: host ? 1 : guests.size,
    room_link: classroom?.url ?? "", room_server: classroom?.origin ?? invitation?.origin ?? defaultRoomServer(),
    room_invited: !!invitation, room_active: !!classroom?.client,
  };
}

function refresh(): void {
  if (statusScheduled) return;
  statusScheduled = true;
  queueMicrotask(() => {
    statusScheduled = false;
    document.getElementById("fr-peer")?.click();
  });
}

function wakeInput(delay = 0): void {
  if (active || !inputs.length || runTimer !== undefined) return;
  runTimer = setTimeout(() => {
    runTimer = undefined;
    if (!active && inputs.length) document.getElementById("fr-peer-run")?.click();
  }, delay);
}

function clearUpdates(): void {
  replace = true;
  updates = [];
  updateChars = 0;
}

function end(link: Link, reason: string): void {
  if (classroom && host === link) {
    closeClassroom(classroom, reason);
    return;
  }
  if (pairing === link) {
    pairing = undefined;
    phase = "idle";
    code = "";
  } else if (host === link) {
    host = undefined;
    if (pendingSource && reason) reason += " The host did not acknowledge the pending command.";
    pendingSource = "";
    clearUpdates();
    received = NO_WATCHES;
  } else if (guests.delete(link)) {
    inputs = inputs.filter(input => input.origin !== link);
    if (classroom) {
      for (const [peer, member] of classroom.links) if (member === link) classroom.links.delete(peer);
    }
  } else {
    return;
  }
  link.transport.close();
  message = reason;
  refresh();
}

export function peerLeave(): void {
  if (classroom) closeClassroom(classroom, "");
  forgetInvitation();
  if (pairing) end(pairing, "");
  if (host) end(host, "");
  for (const guest of guests) end(guest, "");
  message = "";
  refresh();
}

function forgetInvitation(): void {
  if (invitation === undefined) return;
  invitation = undefined;
  if (typeof window !== "undefined" && parseRoomInvite(location.href) !== undefined) {
    history.replaceState(history.state, "", location.pathname + location.search);
  }
}

if (typeof window !== "undefined") window.addEventListener("hashchange", () => {
  if (classroom || host || guests.size || pairing) return;
  const next = parseRoomInvite(location.href);
  if (next === undefined && invitation === undefined) return;
  invitation = next;
  message = "";
  refresh();
});

if (typeof window !== "undefined") window.addEventListener("pagehide", () => {
  peerLeave();
  inputs = [];
  clearTimeout(runTimer);
  runTimer = undefined;
});

function errorText(error: unknown): string {
  return error instanceof Error ? error.message : String(error);
}

function send(link: Link, packet: object): boolean {
  try {
    link.transport.send(JSON.stringify(packet));
    return true;
  } catch (error) {
    end(link, errorText(error));
    return false;
  }
}

function receiveSubmit(link: Link, packet: Record<string, unknown>): boolean {
  if (!link.seeded || link.outstanding || packet.type !== "submit"
    || !Number.isSafeInteger(packet.seq) || packet.seq !== link.sequence + 1
    || !isSharedSource(packet.source)) return false;
  link.sequence++;
  if (inputs.length >= QUEUE_LIMIT) {
    send(link, { type: "done", seq: link.sequence, error: "The host's command queue is full." });
  } else {
    link.outstanding = true;
    inputs.push({ source: packet.source, origin: link });
    wakeInput();
  }
  return true;
}

function receiveHost(link: Link, packet: Record<string, unknown>, length: number): boolean {
  if (packet.type === "seed" && !link.seeded) {
    const cells = packet.cells;
    if (!Array.isArray(cells) || cells.length > 100 || !isWatchSnapshot(packet.watches)) return false;
    let last = 0;
    for (const cell of cells) {
      if (!isWireCell(cell) || cell.id <= last) return false;
      last = cell.id;
    }
    clearUpdates();
    link.seeded = true;
    link.lastCell = last;
    updates = cells;
    updateChars = length;
    received = packet.watches;
  } else if (!link.seeded) {
    return false;
  } else if (packet.type === "cell") {
    if (!isWireCell(packet.cell) || packet.cell.id <= link.lastCell
      || updates.length >= 512 || updateChars + length > 2 * 1024 * 1024) return false;
    link.lastCell = packet.cell.id;
    updates.push(packet.cell);
    updateChars += length;
  } else if (packet.type === "reset") {
    clearUpdates();
    link.lastCell = 0;
  } else if (packet.type === "watch/changed") {
    const snapshot = { seq: packet.seq, revision: packet.revision, watches: packet.watches };
    if (!isWatchSnapshot(snapshot)) return false;
    // a snapshot no newer than the one shown changes nothing
    if (snapshot.seq <= received.seq) return true;
    received = snapshot;
  } else if (packet.type === "done") {
    if (!link.outstanding || packet.seq !== link.sequence) return false;
    if (packet.error !== undefined && (typeof packet.error !== "string" || packet.error.length > 256)) return false;
    pendingSource = "";
    link.outstanding = false;
    if (typeof packet.error === "string") message = packet.error;
  } else {
    return false;
  }
  refresh();
  return true;
}

function receive(link: Link, text: string): void {
  if (host !== link && !guests.has(link)) return;
  let packet: unknown;
  try {
    packet = JSON.parse(text);
  } catch {
    end(link, "Invalid REPL message from the peer.");
    return;
  }
  if (packet && typeof packet === "object" && !Array.isArray(packet)) {
    const fields = packet as Record<string, unknown>;
    if (link.hosting ? receiveSubmit(link, fields) : receiveHost(link, fields, text.length)) return;
  }
  end(link, "Unexpected REPL message from the peer.");
}

function connected(link: Link): void {
  phase = "idle";
  code = "";
  message = "";
  if (link.hosting) {
    guests.add(link);
  } else {
    host = link;
    clearUpdates();
    received = NO_WATCHES;
  }
  refresh();
}

function closeClassroom(room: Classroom, reason: string): void {
  if (classroom !== room) return;
  classroom = undefined;
  room.life.abort();
  room.client?.close();
  if (room.hosting) {
    for (const link of room.links.values()) guests.delete(link);
    inputs = inputs.filter(input => !input.origin);
  } else if (host) {
    host = undefined;
    pendingSource = "";
    clearUpdates();
    received = NO_WATCHES;
  }
  room.links.clear();
  phase = "idle";
  message = reason;
  refresh();
}

async function enterClassroom(hosting: boolean, server = ""): Promise<void> {
  if (classroom || pairing || host || guests.size || active || inputs.length) return;
  const target = invitation;
  if ((!hosting && !target) || (hosting && target)) return;
  if (hosting && target === null) forgetInvitation();
  const origin = roomServerOrigin(hosting ? server || defaultRoomServer() : target!.origin, location.href);
  if (!origin) {
    message = server ? "room-invalid" : "room-no-server";
    refresh();
    return;
  }
  const room: Classroom = { life: new AbortController(), hosting, origin, links: new Map() };
  classroom = room;
  phase = hosting ? "room-creating" : "room-joining";
  message = "";
  refresh();
  try {
    const connect = await roomConnector(origin);
    const client = await connect(origin, hosting ? undefined : target!, room.life.signal);
    if (classroom !== room) { client.close(); return; }
    room.client = client;
    if (hosting) room.url = roomInviteUrl(location.href, origin, client);
    client.start({
      join(peer, transport) {
        if (classroom !== room) return;
        const link: Link = { hosting, transport, seeded: false, lastCell: 0, sequence: 0, outstanding: false };
        room.links.set(peer, link);
        connected(link);
        if (!hosting) forgetInvitation();
      },
      data(peer, data) {
        const link = room.links.get(peer);
        if (classroom === room && link) receive(link, data);
      },
      leave(peer, reason) {
        const link = room.links.get(peer);
        if (classroom === room && link) end(link, hosting ? "" : reason);
      },
      close(reason) { closeClassroom(room, reason); },
    });
    if (hosting) phase = "idle";
    refresh();
  } catch (error) {
    closeClassroom(room, errorText(error));
  }
}

export const peerCreateRoom = (server: string): Promise<void> => enterClassroom(true, server.trim());
export const peerJoinRoom = (): Promise<void> => enterClassroom(false);

async function pair(hosting: boolean, invitation = ""): Promise<void> {
  if (classroom || pairing || host || (!hosting && (guests.size || active || inputs.length))) return;
  const link: Link<PeerTransport> = {
    hosting, seeded: false, lastCell: 0, sequence: 0, outstanding: false,
    transport: new PeerTransport({
      open: () => {
        if (pairing !== link) return;
        pairing = undefined;
        connected(link);
      },
      close: reason => end(link, reason),
      message: text => receive(link, text),
    }),
  };
  pairing = link;
  phase = hosting ? "creating" : "answering";
  code = "";
  message = "";
  refresh();
  try {
    const localCode = hosting ? await link.transport.offer() : await link.transport.answer(invitation);
    if (pairing !== link) return;
    code = localCode;
    phase = hosting ? "offer" : "answer";
    refresh();
  } catch (error) {
    if (pairing === link) end(link, errorText(error));
  }
}

export const peerOffer = (): Promise<void> => pair(true);
export const peerAnswer = (invitation: string): Promise<void> => pair(false, invitation);

export async function peerAccept(answer: string): Promise<void> {
  const link = pairing;
  if (!link?.hosting || phase !== "offer") return;
  const invitation = code;
  phase = "connecting";
  code = "";
  message = "";
  refresh();
  try {
    await link.transport.accept(answer);
  } catch (error) {
    if (pairing !== link) return;
    phase = "offer";
    code = invitation;
    message = errorText(error);
    refresh();
  }
}

export function peerSubmit(expectedRole: string, source: string): string {
  if (role() !== expectedRole) return "The connection changed before the command could be submitted.";
  if (!isSharedSource(source)) return "Enter a Flick phrase of at most 64 KiB.";
  if (host) {
    if (!host.seeded) return "The host session is still connecting.";
    if (host.outstanding) return "Wait for the host to finish the previous command.";
    host.sequence++;
    host.outstanding = true;
    pendingSource = source;
    if (!send(host, { type: "submit", seq: host.sequence, source })) return "Could not send the command to the host.";
    refresh();
  } else {
    if (expectedRole !== "host") return "The shared session has ended.";
    if (inputs.length >= QUEUE_LIMIT) return "The command queue is full.";
    inputs.push({ source });
    wakeInput();
  }
  return "";
}

export function peerPending(): string {
  return pendingSource;
}

export function peerTakeInput(): { source: string; remote: boolean } {
  if (!active) {
    active = inputs.shift();
    if (active) return { source: active.source, remote: active.origin !== undefined };
  }
  return { source: "", remote: false };
}

export function peerFinishInput(): void {
  const previousRole = role();
  const origin = active?.origin;
  active = undefined;
  if (origin && guests.has(origin)) {
    origin.outstanding = false;
    send(origin, { type: "done", seq: origin.sequence });
  }
  if (role() !== previousRole) refresh();
  wakeInput();
}

export function peerDeferInput(): void {
  wakeInput(40);
}

export function peerNeedsSeed(): boolean {
  for (const link of guests) if (!link.seeded) return true;
  return false;
}

export function peerSeed(cells: readonly LocalCell[]): void {
  const snapshot = recentCells(cells);
  for (const link of guests) {
    if (link.seeded || !send(link, { type: "seed", cells: snapshot, watches: shared })) continue;
    link.seeded = true;
    link.lastCell = snapshot.at(-1)?.id ?? 0;
  }
}

export function peerPublish(cell: LocalCell): void {
  if (!guests.size) return;
  const entry = encodeCell(cell);
  if (!entry) return;
  for (const link of guests) {
    if (link.seeded && entry.id > link.lastCell && send(link, { type: "cell", cell: entry })) {
      link.lastCell = entry.id;
    }
  }
}

export function peerReset(): void {
  for (const link of guests) {
    if (link.seeded && send(link, { type: "reset" })) link.lastCell = 0;
  }
}

export function peerTakeUpdates(): { replace: boolean; cells: WireCell[] } {
  const result = { replace, cells: updates };
  updates = [];
  replace = false;
  updateChars = 0;
  return result;
}

/**
 * Records the watches of this tab's session at its accepted revision and,
 * when they changed, sends the guests the whole list under the next `seq`,
 * as the terminal REPL's `watch/changed` does.
 */
export function peerShareWatches(revision: number, watches: readonly LocalWatch[]): void {
  const list = encodeWatches(watches);
  const key = JSON.stringify([revision, list]);
  if (key === sharedKey) return;
  sharedKey = key;
  shared = { seq: shared.seq + 1, revision, watches: list };
  for (const link of guests) if (link.seeded) send(link, { type: "watch/changed", ...shared });
}

/** The host's watches as a guest last received them. */
export function peerHostWatches(): { revision: number; watches: LocalWatch[] } {
  return { revision: received.revision, watches: decodeWatches(received.watches) };
}
