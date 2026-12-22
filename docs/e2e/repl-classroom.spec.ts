import { once } from "node:events";
import { fileURLToPath } from "node:url";
import { expect, test as base, type BrowserContext, type Page } from "@playwright/test";
import { createRoomServer } from "../../tools/repl-rooms/server.mjs";

const test = base.extend<{ classroomURL: string }>({
  classroomURL: async ({}, use) => {
    const siteDir = fileURLToPath(new URL("../dist/", import.meta.url));
    const server = createRoomServer({ siteDir });
    server.listen(0, "127.0.0.1");
    await once(server, "listening");
    try {
      const address = server.address();
      if (!address || typeof address === "string") throw new Error("Missing classroom listener address");
      await use(`http://127.0.0.1:${address.port}/repl/`);
    } finally {
      server.closeAllConnections();
      await new Promise<void>(resolve => server.close(() => resolve()));
    }
  },
});

function withoutWebRTC(context: BrowserContext) {
  return context.addInitScript(() => Object.defineProperty(window, "RTCPeerConnection", { value: undefined }));
}

// Counts the watch calculations a tab asks its VM worker for.
function countWatchRuns(context: BrowserContext) {
  return context.addInitScript(() => {
    const scope = window as unknown as { watchRuns: number };
    scope.watchRuns = 0;
    const post = Worker.prototype.postMessage;
    Worker.prototype.postMessage = function (this: Worker, message: unknown, ...rest: unknown[]) {
      if ((message as { action?: unknown } | null)?.action === "run_watches") scope.watchRuns++;
      return Reflect.apply(post, this, [message, ...rest]);
    } as typeof post;
  });
}

const watchRuns = (page: Page) => page.evaluate(() => (window as unknown as { watchRuns: number }).watchRuns);

async function saveSource(page: Page, body: string) {
  await page.locator("#fr-source-cm .cm-content").click();
  await page.keyboard.press("ControlOrMeta+a");
  await page.keyboard.insertText(`module Scratch exposing (..)\n\n${body}\n`);
  await page.locator("#fr-source-save-btn").click();
}

function cell(page: Page, source: string) {
  return page.locator(".fr-cell").filter({ has: page.getByText(source, { exact: true }) });
}

async function typePhrase(page: Page, source: string) {
  // the button waits for the compiler and the VM, slow to load on a busy runner
  await expect(page.locator("#fr-run-btn")).toBeEnabled({ timeout: 30_000 });
  await page.locator("#fr-cm .cm-content").click();
  await page.keyboard.insertText(source);
}

async function submit(page: Page, source: string) {
  await typePhrase(page, source);
  await page.locator("#fr-run-btn").click();
}

test("a guest can submit its draft only after receiving the host transcript", async ({ page: host, browser, classroomURL }) => {
  const guestContext = await browser.newContext();
  const intercepted = Promise.withResolvers<void>();
  const release = Promise.withResolvers<void>();
  try {
    await Promise.all([withoutWebRTC(host.context()), withoutWebRTC(guestContext)]);
    await host.goto(classroomURL);
    await host.locator("#fr-peer-toggle").click();
    await host.locator("#fr-room-create").click();
    const link = host.locator("#fr-room-link");
    await expect(link).toBeVisible();
    await host.route("**/send", async route => {
      if (route.request().postDataJSON().data?.includes('"type":"seed"')) {
        intercepted.resolve();
        await release.promise;
      }
      await route.continue();
    });

    const guest = await guestContext.newPage();
    await guest.goto(await link.inputValue());
    await guest.locator("#fr-room-join").click();
    await intercepted.promise;
    const status = guest.locator("#fr-peer-status");
    await expect(status).toHaveAttribute("data-role", "guest");
    const run = guest.locator("#fr-run-btn");
    const editor = guest.locator("#fr-cm .cm-content");
    const phrase = "6 * 7";
    await editor.click();
    await guest.keyboard.insertText(phrase);
    await expect(run).toBeDisabled();
    await expect(status).toHaveAttribute("data-phase", "connecting");
    await editor.press("Enter");
    await expect(editor).toHaveText(phrase);
    await expect(cell(host, phrase)).toHaveCount(0);

    release.resolve();
    await expect(status).toHaveAttribute("data-phase", "idle");
    await expect(run).toBeEnabled();
    await run.click();
    for (const page of [host, guest]) {
      await expect(cell(page, phrase)).toContainText("42 : Int", { timeout: 30_000 });
      await expect(cell(page, phrase)).toHaveCount(1);
    }
    await expect(editor).toHaveText("");
  } finally {
    release.resolve();
    await guestContext.close();
  }
});

test("the host can finish clicking Run while a guest phrase is evaluating", async ({ page: host, browser, classroomURL }) => {
  const guestContext = await browser.newContext();
  const definition = "let base = 40";
  const hostPhrase = "base + 2";
  const guestPhrase = "base + 3";
  try {
    await Promise.all([withoutWebRTC(host.context()), withoutWebRTC(guestContext)]);
    await host.goto(classroomURL);
    await submit(host, definition);
    await expect(cell(host, definition)).toContainText("Added to the session", { timeout: 30_000 });
    await host.locator("#fr-peer-toggle").click();
    await host.locator("#fr-room-create").click();
    const link = host.locator("#fr-room-link");
    await expect(link).toBeVisible();
    const guest = await guestContext.newPage();
    await guest.goto(await link.inputValue());
    await guest.locator("#fr-room-join").click();
    await expect(guest.locator("#fr-peer-status")).toHaveAttribute("data-role", "guest");
    await expect(guest.locator("#fr-peer-status")).toHaveAttribute("data-phase", "idle");

    // Hold this one real VM request until the host has released the mouse.
    const resumeGuest = await host.evaluateHandle(phrase => {
      const { promise, resolve } = Promise.withResolvers<void>();
      const post = Worker.prototype.postMessage;
      Worker.prototype.postMessage = function (message, ...args) {
        const send = () => Reflect.apply(post, this, [message, ...args]);
        if (message.action === "submit" && message.input === phrase) {
          Worker.prototype.postMessage = post;
          void promise.then(send);
        } else send();
      };
      return resolve;
    }, guestPhrase);
    await typePhrase(guest, guestPhrase);
    await typePhrase(host, hostPhrase);
    const editor = host.locator("#fr-cm .cm-content");
    await expect(editor).toHaveText(hostPhrase);
    await host.locator("#fr-run-btn").hover();
    await host.mouse.down();
    await guest.locator("#fr-run-btn").click();
    await expect(host.locator(".fr-cell-pending-input")).toHaveText(guestPhrase);
    await host.mouse.up();
    await expect(editor).toHaveText("");
    await resumeGuest.evaluate(resume => resume());
    for (const page of [host, guest]) {
      await expect(cell(page, guestPhrase)).toContainText("43 : Int");
      await expect(cell(page, hostPhrase)).toContainText("42 : Int");
      await expect(page.locator(".fr-cell-code")).toHaveText([definition, guestPhrase, hostPhrase]);
    }
  } finally {
    await guestContext.close();
  }
});

test("a class of twelve shares one host VM by invitation even when WebRTC is unavailable", async ({
  page: host, browser, classroomURL,
}) => {
  test.setTimeout(180_000);
  const contexts: BrowserContext[] = [];
  const guests: Page[] = [];
  const size = 12;
  const initialize = "let! shared = Ref.make 0";
  const draft = "let privateDraft = 17";

  try {
    await withoutWebRTC(host.context());
    await host.goto(classroomURL);
    await expect(host.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });
    await host.locator("#fr-peer-toggle").click();
    await host.locator("#fr-room-create").click({ timeout: 10_000 });
    const link = host.locator("#fr-room-link");
    await expect(link).toHaveJSProperty("readOnly", true);
    const invite = await link.inputValue();
    expect(new URL(invite).origin).toBe(new URL(classroomURL).origin);
    // `Ref` is a module of `std` that its prelude does not bring
    await submit(host, "import Ref");
    await submit(host, initialize);
    await expect(cell(host, initialize)).toContainText("bound shared", { timeout: 30_000 });

    let joins = 0;
    for (let group = 0; group < size / 3; group++) {
      const batch = await Promise.all(Array.from({ length: 3 }, async () => {
        const context = await browser.newContext();
        contexts.push(context);
        await withoutWebRTC(context);
        context.on("request", req => {
          if (req.method() === "POST" && new URL(req.url()).pathname.endsWith("/join")) joins++;
        });
        const page = await context.newPage();
        await page.goto(invite);
        await expect(page.locator("#fr-room-join")).toBeEnabled({ timeout: 60_000 });
        await expect(page.locator("#fr-peer-status")).toHaveAttribute("data-role", "local");
        return page;
      }));
      guests.push(...batch);
    }
    await typePhrase(guests[0], draft);
    expect(joins).toBe(0);
    await expect(host.locator("#fr-peer-status")).toHaveAttribute("data-peers", "0");
    await Promise.all(guests.map(page => page.locator("#fr-room-join").click()));
    await expect(host.locator("#fr-peer-status")).toHaveAttribute("data-peers", String(size), { timeout: 30_000 });
    await Promise.all(guests.map(async page => {
      await expect(page.locator("#fr-peer-status")).toHaveAttribute("data-role", "guest", { timeout: 30_000 });
      await expect(cell(page, initialize)).toContainText("bound shared");
    }));
    expect(joins).toBe(size);
    await expect(guests[0].locator("#fr-cm .cm-content")).toHaveText("");

    // Distinct phrases make dropped and duplicated deliveries observable independently:
    // guest i adds i + 1, so the twelve add 78.
    const updates = guests.map((_, i) => `Ref.update shared (+ ${i + 1})`);
    await Promise.all(guests.map((page, i) => typePhrase(page, updates[i])));
    await Promise.all(guests.map(page => page.locator("#fr-run-btn").click()));
    await Promise.all(updates.map(async source => {
      await expect(cell(host, source)).toHaveCount(1, { timeout: 30_000 });
      await expect(cell(host, source)).toContainText("Unit", { timeout: 30_000 });
    }));
    await submit(host, "Ref.get shared");
    await Promise.all([host, ...guests].map(async page => {
      await expect(cell(page, "Ref.get shared")).toContainText("78 : Int", { timeout: 30_000 });
      await expect(page.locator(".fr-cell")).toHaveCount(size + 3);
    }));

    await guests[0].locator("#fr-peer-leave").click();
    await expect(guests[0].locator("#fr-cm .cm-content")).toHaveText(draft);
    await expect(cell(guests[0], initialize)).toHaveCount(0);
    await expect(host.locator("#fr-peer-status")).toHaveAttribute("data-peers", "11");
    const afterLeave = "Ref.get shared + 1";
    await submit(guests[1], afterLeave);
    await expect(cell(host, afterLeave)).toContainText("79 : Int");
    await expect(cell(guests[0], afterLeave)).toHaveCount(0);

    await host.locator("#fr-peer-leave").click();
    await Promise.all(guests.slice(1).map(page =>
      expect(page.locator("#fr-peer-status")).toHaveAttribute("data-role", "local", { timeout: 30_000 })));
    await guests[0].goto("about:blank");
    await guests[0].goto(invite);
    await guests[0].locator("#fr-room-join").click();
    await expect(guests[0].locator("#fr-peer-panel").getByRole("alert")).toContainText(/closed/i);
  } finally {
    await Promise.all(contexts.map(context => context.close()));
  }
});

test("guests see the host's watches, calculated once on the host, through late join, removal, reconnect and leaving", async ({
  page: host,
  browser,
  classroomURL,
}) => {
  const guestContext = await browser.newContext();
  try {
    await Promise.all([host.context(), guestContext].flatMap(c => [withoutWebRTC(c), countWatchRuns(c)]));
    const guest = await guestContext.newPage();
    await Promise.all([host.goto(classroomURL), guest.goto(classroomURL)]);
    const watches = (page: Page) => page.locator("#fr-watch-list .fr-watch");

    // the guest's own pane and watch, which must come back after it leaves
    await guest.locator("#fr-source-toggle").click();
    await saveSource(guest, "own : Int\nlet own = 7");
    await expect(guest.locator("#fr-source-revision")).toContainText("rev 1", { timeout: 30_000 });
    await submit(guest, ":watch Scratch.own");
    await expect(watches(guest)).toHaveText(["#1 Scratch.own = 7 : Int (rev 1)"], { timeout: 30_000 });
    const guestRuns = await watchRuns(guest);

    await host.locator("#fr-source-toggle").click();
    await saveSource(host, "price : Int -> Int\nlet price n = n * 2");
    await expect(host.locator("#fr-source-revision")).toContainText("rev 1", { timeout: 30_000 });
    await submit(host, ":watch Scratch.price 2");
    await expect(watches(host)).toHaveText(["#1 Scratch.price 2 = 4 : Int (rev 1)"], { timeout: 30_000 });

    await host.locator("#fr-peer-toggle").click();
    await host.locator("#fr-room-create").click();
    const invite = await host.locator("#fr-room-link").inputValue();
    const join = async () => {
      await guest.evaluate(href => { location.href = href; }, invite);
      await guest.locator("#fr-room-join").click();
      await expect(guest.locator("#fr-peer-status")).toHaveAttribute("data-phase", "idle", { timeout: 30_000 });
      await expect(guest.locator("#fr-peer-status")).toHaveAttribute("data-role", "guest");
    };
    const shared = async (lines: string[]) => {
      await expect(watches(host)).toHaveText(lines, { timeout: 30_000 });
      await expect(watches(guest)).toHaveText(lines, { timeout: 30_000 });
    };

    // a late join gets the watches in the seed
    await join();
    await expect(guest.locator("#fr-source-cm")).toHaveCount(0);
    await expect(guest.locator("#fr-source-revision")).toHaveText("host's rev 1");
    await shared(["#1 Scratch.price 2 = 4 : Int (rev 1)"]);

    // a guest's :watch runs on the host; a host save recalculates there once
    await submit(guest, ":watch Scratch.price 5");
    await shared(["#1 Scratch.price 2 = 4 : Int (rev 1)", "#2 Scratch.price 5 = 10 : Int (rev 1)"]);
    await saveSource(host, "price : Int -> Int\nlet price n = n * 3");
    await shared(["#1 Scratch.price 2 = 6 : Int (rev 2)", "#2 Scratch.price 5 = 15 : Int (rev 2)"]);
    await expect(guest.locator("#fr-source-revision")).toHaveText("host's rev 2");
    await saveSource(host, 'price : Int -> Int\nlet price n = n ++ ""');
    await shared([
      "#1 Scratch.price 2 = 6 : Int (rev 2; kept: save rejected)",
      "#2 Scratch.price 5 = 15 : Int (rev 2; kept: save rejected)",
    ]);

    // any peer removes a watch of the session
    await submit(guest, ":unwatch 1");
    await shared(["#2 Scratch.price 5 = 15 : Int (rev 2; kept: save rejected)"]);

    // a guest's :watches runs on the host and lists the session's watches, not the guest's own
    await submit(guest, ":watches");
    for (const page of [host, guest]) {
      const listing = cell(page, ":watches");
      await expect(listing).toContainText("#2 Scratch.price 5 = 15 : Int (rev 2; kept: save rejected)", { timeout: 30_000 });
      await expect(listing).not.toContainText("Scratch.own");
    }

    // leaving brings back the guest's own pane; joining again reseeds it
    await guest.locator("#fr-peer-leave").click();
    await expect(guest.locator("#fr-peer-status")).toHaveAttribute("data-role", "local");
    await expect(watches(guest)).toHaveText(["#1 Scratch.own = 7 : Int (rev 1)"]);
    await expect(guest.locator("#fr-source-cm .cm-content")).toContainText("let own = 7");
    await expect(watches(host)).toHaveText(["#2 Scratch.price 5 = 15 : Int (rev 2; kept: save rejected)"]);
    await join();
    await shared(["#2 Scratch.price 5 = 15 : Int (rev 2; kept: save rejected)"]);

    expect(await watchRuns(host)).toBe(3);
    expect(await watchRuns(guest)).toBe(guestRuns);
  } finally {
    await guestContext.close();
  }
});
