import { expect, test, type BrowserContext, type Page } from "@playwright/test";
import { FakePiping } from "../test/helpers/pipe-fixture.ts";

const site = "https://flick-lang.dev";
const relay = "https://ppng.io";
const size = 12;

function cell(page: Page, source: string) {
  return page.locator(".fr-cell").filter({ has: page.getByText(source, { exact: true }) });
}

async function submit(page: Page, source: string) {
  await page.locator("#fr-cm .cm-content").click();
  await page.keyboard.insertText(source);
  await page.locator("#fr-run-btn").click();
}

test("a Pages invitation shares one browser VM with twelve guests over encrypted HTTPS", async ({
  page: host, browser, baseURL,
}) => {
  test.setTimeout(240_000);
  const fixture = new FakePiping();
  const contexts: BrowserContext[] = [];
  const guests: Page[] = [];
  const payloads: Buffer[] = [];
  const stop = new AbortController();
  let guestRequests = 0;

  async function prepare(context: BrowserContext, guest = false) {
    await context.addInitScript(() => Object.defineProperty(window, "RTCPeerConnection", { value: undefined }));
    await context.route(site + "/**", async route => {
      const request = route.request();
      const url = new URL(request.url());
      const response = await route.fetch({
        url: new URL(url.pathname + url.search, baseURL).href,
        // The local preview can reset an idle connection between guest loads.
        maxRetries: request.method() === "GET" ? 1 : 0,
      });
      await route.fulfill({ response });
    });
    await context.route(relay + "/**", async route => {
      if (guest) guestRequests++;
      const req = route.request();
      const headers = { "access-control-allow-origin": "*", "access-control-allow-headers": "*",
        "access-control-allow-methods": "GET, POST, OPTIONS" };
      if (req.method() === "OPTIONS") return route.fulfill({ headers, status: 204 });
      const bytes = req.postDataBuffer();
      if (bytes) payloads.push(bytes);
      try {
        const response = await fixture.fetch(req.url(), { method: req.method(),
          body: bytes ? new Uint8Array(bytes) : undefined, signal: stop.signal });
        await route.fulfill({ headers, status: response.status, body: Buffer.from(await response.arrayBuffer()) });
      } catch (error) {
        if (!stop.signal.aborted) throw error;
      }
    });
  }

  try {
    await prepare(host.context());
    await host.goto(site + "/repl/");
    await host.locator("#fr-peer-toggle").click();
    const create = host.locator("#fr-room-create");
    await expect(create).toBeEnabled({ timeout: 60_000 });
    expect(fixture.requests).toHaveLength(0);
    await create.click();
    const link = host.locator("#fr-room-link");
    await expect(link).toBeVisible();
    const invite = await link.inputValue();
    const { origin, hash } = new URL(invite);
    expect(origin).toBe(site);
    const fragment = new URLSearchParams(hash.slice(1));
    expect(fragment.get("server")).toBe(relay);
    const secret = fragment.get("invite");
    expect(secret).toBeTruthy();

    // `Ref` is a module of std outside `Std.Prelude`
    const imported = "import Ref";
    await submit(host, imported);
    await expect(cell(host, imported)).toBeVisible({ timeout: 45_000 });
    await expect(cell(host, imported)).not.toHaveClass(/fr-cell-err/);
    const init = "let! sharedClassCounter = Ref.make 0";
    await submit(host, init);
    await expect(cell(host, init)).toContainText("bound sharedClassCounter", { timeout: 45_000 });
    for (let group = 0; group < size / 3; group++) {
      const pages = await Promise.all(Array.from({ length: 3 }, async () => {
        const context = await browser.newContext();
        contexts.push(context);
        await prepare(context, true);
        const page = await context.newPage();
        await page.goto(invite);
        await expect(page.locator("#fr-room-join")).toBeEnabled({ timeout: 60_000 });
        await expect(page.locator("#fr-room-origin")).toContainText(relay);
        return page;
      }));
      guests.push(...pages);
    }

    expect(guestRequests).toBe(0);
    await Promise.all(guests.map(page => page.locator("#fr-room-join").click()));
    const hostStatus = host.locator("#fr-peer-status");
    await expect(hostStatus).toHaveAttribute("data-peers", String(size), { timeout: 45_000 });
    await Promise.all(guests.map(page => expect(cell(page, init)).toContainText("bound sharedClassCounter")));

    // guest i adds i + 1, so the twelve add 78
    const updates = guests.map((_, i) => `Ref.update sharedClassCounter (+ ${i + 1})`);
    await Promise.all(guests.map((page, i) => submit(page, updates[i])));
    await Promise.all(updates.map(source => expect(cell(host, source)).toContainText("Unit", { timeout: 30_000 })));
    const read = "Ref.get sharedClassCounter";
    await submit(host, read);
    await Promise.all([host, ...guests].map(async page => {
      await expect(cell(page, read)).toContainText("78 : Int", { timeout: 30_000 });
      await expect(page.locator(".fr-cell")).toHaveCount(size + 3);
    }));
    expect(payloads.length).toBeGreaterThan(size);
    for (const marker of [secret!, "sharedClassCounter", "78 : Int"]) {
      expect(payloads.some(body => body.includes(marker))).toBe(false);
      expect(fixture.requests.some(request => request.url.includes(marker))).toBe(false);
    }
    await guests[0].locator("#fr-peer-leave").click();
    await expect(hostStatus).toHaveAttribute("data-peers", "11");
    await expect(guests[0].locator("#fr-peer-status")).toHaveAttribute("data-role", "local");
    await host.locator("#fr-peer-leave").click();
    await Promise.all(guests.slice(1).map(page => expect(page.locator("#fr-peer-status"))
      .toHaveAttribute("data-role", "local", { timeout: 30_000 })));
  } finally {
    stop.abort();
    await Promise.all(contexts.map(context => context.close()));
  }
});
