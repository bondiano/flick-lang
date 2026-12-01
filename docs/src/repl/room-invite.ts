export interface RoomInvite {
  id: string;
  invite: string;
  origin: string;
}

export const PIPE_ORIGIN = "https://ppng.io";
const capability = /^[A-Za-z0-9_-]{32}$/;
// Uncompressed P-256 point (0x04 and two 32-byte coordinates), base64url.
const hostPublicKey = /^B[A-P][A-Za-z0-9_-]{84}[AEIMQUYcgkosw048]$/;
const loopback = (hostname: string) => ["localhost", "127.0.0.1", "[::1]"].includes(hostname);

export function roomServerOrigin(value: string, page: string): string | undefined {
  try {
    const url = new URL(value);
    if (url.username || url.password || url.pathname !== "/" || url.search || url.hash) return;
    if (url.protocol === "https:") return url.origin;
    const source = new URL(page);
    if (url.protocol === "http:" && source.protocol === "http:"
      && (url.origin === source.origin || (loopback(url.hostname) && loopback(source.hostname)))) return url.origin;
  } catch {
    return;
  }
}

// An unrelated anchor leaves the local REPL alone. A malformed classroom link
// opens the panel with an error and never contacts the advertised server.
export function parseRoomInvite(page: string): RoomInvite | null | undefined {
  const hash = new URL(page).hash.slice(1);
  const fields = new URLSearchParams(hash);
  if (!fields.has("flick-room")) return;
  if (hash.length > 2048 || fields.size !== 3) return null;
  const id = fields.get("flick-room") ?? "";
  const invite = fields.get("invite") ?? "";
  const origin = roomServerOrigin(fields.get("server") ?? "", page);
  const identifier = origin === PIPE_ORIGIN ? hostPublicKey : capability;
  return origin && identifier.test(id) && capability.test(invite) ? { id, invite, origin } : null;
}

export function roomInviteUrl(page: string, origin: string, room: { id: string; invite: string }): string {
  const url = new URL(page);
  url.search = "";
  url.hash = new URLSearchParams({ "flick-room": room.id, invite: room.invite, server: origin }).toString();
  return url.href;
}
