import { expect, test, type BrowserContext, type Page, type WebSocketRoute } from "@playwright/test";

const signaling = "https://0.peerjs.com";
const size = 12;

// Implement only registration and signaling. No socket connects to the public broker.
class LocalPeerServer {
  clients = new Map<string, WebSocketRoute>();
  registrations: string[] = [];
  frames: string[] = [];
  unexpected: string[] = [];

  async install(context: BrowserContext) {
    await context.routeWebSocket(/.*/, socket => {
      const url = new URL(socket.url());
      const id = url.searchParams.get("id");
      if (url.origin !== "wss://0.peerjs.com" || url.pathname !== "/peerjs" ||
          url.searchParams.get("key") !== "peerjs" || !id || this.clients.has(id)) {
        this.unexpected.push(url.pathname);
        socket.close();
        return;
      }
      this.clients.set(id, socket);
      this.registrations.push(url.href);
      const contacts = new Set<string>();
      socket.onClose(() => {
        this.clients.delete(id);
        for (const dst of contacts) {
          this.clients.get(dst)?.send(JSON.stringify({ type: "LEAVE", src: id, dst }));
        }
      });
      socket.onMessage(data => {
        const raw = data.toString();
        const msg = JSON.parse(raw);
        if (msg.type === "HEARTBEAT" && Object.keys(msg).length === 1) return;
        this.frames.push(raw);
        if (!["OFFER", "ANSWER", "LEAVE"].includes(msg.type) || !this.clients.has(msg.dst)) {
          this.unexpected.push(String(msg.type));
          return;
        }
        contacts.add(msg.dst);
        this.clients.get(msg.dst)!.send(JSON.stringify({ ...msg, src: id }));
      });
      socket.send(JSON.stringify({ type: "OPEN" }));
    });
  }
}

async function prepare(context: BrowserContext, broker: LocalPeerServer) {
  await broker.install(context);
  await context.route("**/repl/", async route => {
    const response = await route.fetch();
    const html = await response.text();
    const body = html.replace(/<div\b[^>]*\bid="flick-repl"[^>]*>/, tag =>
      tag.replace(/\sdata-room-server="[^"]*"/, "").replace('id="flick-repl"', `id="flick-repl" data-room-server="${signaling}"`));
    await route.fulfill({ response, body });
  });
  await context.addInitScript(() => {
    const channels = new Set<RTCDataChannel>();
    const firstFrames: string[] = [];
    function track(channel: RTCDataChannel) {
      channels.add(channel);
      channel.addEventListener("message", event => firstFrames.push(typeof event.data === "string" ? event.data : "binary"), { once: true });
    }
    const NativePeer = window.RTCPeerConnection;
    window.RTCPeerConnection = class extends NativePeer {
      constructor(config?: RTCConfiguration) {
        // All browsers are on this machine. Native ICE uses LAN candidates without an external STUN service.
        super({ ...config, iceServers: [] });
        this.addEventListener("datachannel", event => track(event.channel));
      }
      override createDataChannel(label: string, options?: RTCDataChannelInit) {
        const channel = super.createDataChannel(label, options);
        track(channel);
        return channel;
      }
    };
    Object.defineProperty(window, "classroomFirstFrames", { value: firstFrames });
    Object.defineProperty(window, "classroomOpenChannels", {
      get: () => [...channels].filter(channel => channel.readyState === "open").length,
    });
  });
}

function openChannels(page: Page) {
  return page.evaluate(() => Reflect.get(window, "classroomOpenChannels") as number);
}

async function broadcast(sender: Page, source: string, result: string, participants: Page[]) {
  await sender.locator("#fr-cm .cm-content").click();
  await sender.keyboard.insertText(source);
  await sender.locator("#fr-run-btn").click();
  await Promise.all(participants.map(page =>
    expect(page.locator(".fr-cell").filter({ has: page.getByText(source, { exact: true }) }))
      .toContainText(result, { timeout: 30_000 })));
}

test("a Pages classroom shares one VM with twelve guests over native WebRTC", async ({ page: host, browser }) => {
  test.setTimeout(240_000);
  const broker = new LocalPeerServer();
  const contexts: BrowserContext[] = [];
  const guests: Page[] = [];
  try {
    await prepare(host.context(), broker);
    // Chromium exposes a routable host candidate on VPN-equipped machines with this permission.
    await host.context().grantPermissions(["microphone"]);
    await host.goto("/repl/");
    await host.locator("#fr-peer-toggle").click();
    await expect(host.locator("#fr-room-create")).toBeEnabled({ timeout: 60_000 });
    expect(broker.registrations).toHaveLength(0);
    await host.locator("#fr-room-create").click();
    const link = host.locator("#fr-room-link");
    await expect(link).toBeVisible({ timeout: 20_000 });
    const invite = await link.inputValue();
    const fragment = new URLSearchParams(new URL(invite).hash.slice(1));
    expect(fragment.get("server")).toBe(signaling);
    const secret = fragment.get("invite");
    expect(secret).toBeTruthy();

    for (let joined = 0; joined < size; joined += 3) {
      const batch = await Promise.all(Array.from({ length: 3 }, async () => {
        const context = await browser.newContext();
        contexts.push(context);
        await prepare(context, broker);
        const page = await context.newPage();
        await page.goto(invite);
        await expect(page.locator("#fr-room-join")).toBeEnabled({ timeout: 60_000 });
        await expect(page.locator("#fr-room-origin")).toContainText(signaling);
        return page;
      }));
      expect(broker.registrations).toHaveLength(joined + 1);
      await Promise.all(batch.map(page => page.locator("#fr-room-join").click()));
      await Promise.all(batch.map(page =>
        expect(page.locator('#fr-peer-status[data-role="guest"]')).toHaveAttribute("data-phase", "idle", { timeout: 45_000 })));
      guests.push(...batch);
    }

    const status = host.locator("#fr-peer-status");
    await expect(status).toHaveAttribute("data-peers", String(size));
    await expect.poll(() => openChannels(host)).toBe(size);
    await expect.poll(() => Promise.all(guests.map(openChannels))).toEqual(Array(size).fill(1));
    for (const page of [host, ...guests]) {
      const firstFrames = await page.evaluate(() => Reflect.get(window, "classroomFirstFrames") as string[]);
      expect(firstFrames).toEqual(Array(page === host ? size : 1).fill("flick-repl/1/ready"));
    }
    expect(broker.registrations).toHaveLength(size + 1);
    const kinds = broker.frames.map(raw => JSON.parse(raw).type);
    for (const kind of ["OFFER", "ANSWER"]) expect(kinds.filter(type => type === kind)).toHaveLength(size);
    expect([...broker.registrations, ...broker.frames].some(raw => raw.includes(secret!))).toBe(false);
    const before = broker.frames.length;
    await broadcast(guests[0], "6 * 7", "42 : Int", [host, ...guests]);
    expect(broker.frames).toHaveLength(before);

    await guests[0].locator("#fr-peer-leave").click();
    await expect(guests[0].locator("#fr-peer-status")).toHaveAttribute("data-role", "local");
    await expect(status).toHaveAttribute("data-peers", String(size - 1));
    await expect.poll(() => openChannels(host)).toBe(size - 1);
    const afterLeave = broker.frames.length;
    await broadcast(guests[1], "7 * 7", "49 : Int", [host, ...guests.slice(1)]);
    await expect(guests[0].getByText("7 * 7", { exact: true })).toHaveCount(0);
    expect(broker.frames).toHaveLength(afterLeave);
    expect(broker.unexpected).toEqual([]);
  } finally {
    await Promise.all(contexts.map(context => context.close()));
  }
});
