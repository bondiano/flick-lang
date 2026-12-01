import { PeerTransport } from "./peer-transport.ts";
import { encodeCell, isSharedSource, isWireCell, recentCells, type LocalCell, type WireCell } from "./peer-cells.ts";

// The hosting tab executes queued inputs. A guest receives display records and
// acknowledgements, so its private compiler and VM stay available after leaving.
type Role = "local" | "host" | "guest";
type Phase = "idle" | "creating" | "offer" | "answering" | "answer" | "connecting";

interface Link {
  readonly transport: PeerTransport;
  readonly hosting: boolean;
  seeded: boolean;
  lastCell: number;
  sequence: number;
  outstanding: boolean;
}

interface Input {
  source: string;
  origin?: Link;
}

const QUEUE_LIMIT = 64;
const guests = new Set<Link>();
let host: Link | undefined;
let pairing: Link | undefined;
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

function role(): Role {
  if (host) return "guest";
  return guests.size > 0 || pairing?.hosting || active || inputs.length > 0 ? "host" : "local";
}

export function peerStatus() {
  return { role: role(), phase, code, message, peers: host ? 1 : guests.size };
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
  if (pairing === link) {
    pairing = undefined;
    phase = "idle";
    code = "";
  } else if (host === link) {
    host = undefined;
    if (pendingSource && reason) reason += " The host did not acknowledge the pending command.";
    pendingSource = "";
    clearUpdates();
  } else if (guests.delete(link)) {
    inputs = inputs.filter(input => input.origin !== link);
  } else {
    return;
  }
  link.transport.close();
  message = reason;
  refresh();
}

export function peerLeave(): void {
  if (pairing) end(pairing, "");
  if (host) end(host, "");
  for (const guest of guests) end(guest, "");
  message = "";
  refresh();
}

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
    if (!Array.isArray(cells) || cells.length > 100) return false;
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

function open(link: Link): void {
  if (pairing !== link) return;
  pairing = undefined;
  phase = "idle";
  code = "";
  message = "";
  if (link.hosting) {
    guests.add(link);
  } else {
    host = link;
    clearUpdates();
  }
  refresh();
}

async function pair(hosting: boolean, invitation = ""): Promise<void> {
  if (pairing || host || (!hosting && (guests.size || active || inputs.length))) return;
  const link: Link = {
    hosting, seeded: false, lastCell: 0, sequence: 0, outstanding: false,
    transport: new PeerTransport({
      open: () => open(link),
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
    if (link.seeded || !send(link, { type: "seed", cells: snapshot })) continue;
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
