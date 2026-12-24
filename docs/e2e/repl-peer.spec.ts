import { expect, test, type Page } from "@playwright/test";
import { countWatchRuns, saveSource, watchRuns } from "./helpers.ts";

async function openRepl(page: Page, locale: "en" | "ru") {
  await page.goto(locale === "en" ? "/repl/" : "/ru/repl/");
  await expect(page.locator(".fr-status")).toContainText(locale === "en" ? "Ready" : "Готов", { timeout: 60_000 });
}

async function typePhrase(page: Page, source: string) {
  await expect(page.locator("#fr-run-btn")).toBeEnabled();
  await page.locator("#fr-cm .cm-content").click();
  await page.keyboard.insertText(source);
}

async function submit(page: Page, source: string) {
  const cells = page.locator(".fr-cell");
  const before = await cells.count();
  await typePhrase(page, source);
  await page.keyboard.press("Enter");
  await expect(cells).toHaveCount(before + 1, { timeout: 20_000 });
  await expect(page.locator("#fr-run-btn")).toBeEnabled();
}

function cell(page: Page, source: string) {
  return page.locator(".fr-cell").filter({ has: page.getByText(source, { exact: true }) });
}

async function copyCode(from: Page, to: Page) {
  const outgoing = from.locator("#fr-peer-code");
  await expect(outgoing).toHaveText(/\S/, { timeout: 30_000 });
  await to.locator("#fr-peer-input").fill(await outgoing.innerText());
}

/** Connects the two pages over WebRTC with codes copied by hand. */
async function connect(host: Page, guest: Page) {
  await Promise.all([host.locator("#fr-peer-toggle").click(), guest.locator("#fr-peer-toggle").click()]);
  await Promise.all([host.locator("#fr-peer-direct-toggle").click(), guest.locator("#fr-peer-direct-toggle").click()]);
  await host.locator("#fr-peer-offer").click();
  await copyCode(host, guest);
  await guest.locator("#fr-peer-answer").click();
  await copyCode(guest, host);
  await host.locator("#fr-peer-accept").click();
  await expect(guest.locator("#fr-peer-status")).toHaveAttribute("data-role", "guest", { timeout: 30_000 });
}

test("two browsers evaluate in the host's live VM and the guest can return to its own session", async ({
  page: host, browser, baseURL,
}) => {
  // Give the host a routable LAN candidate even when the test machine uses a VPN.
  // The guest uses its default browser permissions. Neither side opens a media device.
  await host.context().grantPermissions(["microphone"]);
  const guestContext = await browser.newContext({ baseURL });
  try {
    const guest = await guestContext.newPage();
    await Promise.all([openRepl(host, "en"), openRepl(guest, "ru")]);
    const hostDefinition = "let double n = n * 2";
    const guestDefinition = "let double n = n * 3";
    await Promise.all([submit(host, hostDefinition), submit(guest, guestDefinition)]);
    await expect(cell(host, hostDefinition)).toContainText("Added to the session");
    await expect(cell(guest, guestDefinition)).toContainText("Добавлено в сессию");
    const privateDraft = "let unsent = 17";
    await typePhrase(guest, privateDraft);

    await connect(host, guest);
    await expect(host.locator("#fr-peer-status")).toHaveAttribute("data-peers", "1");
    await expect(cell(guest, hostDefinition)).toBeVisible();
    await expect(cell(host, guestDefinition)).toHaveCount(0);
    await expect(cell(guest, guestDefinition)).toHaveCount(0);
    const guestEditor = guest.locator("#fr-cm .cm-content");
    await expect(guestEditor).toHaveText("");
    await guestEditor.press("ControlOrMeta+z");
    await expect(guestEditor).toHaveText("");
    await expect(guest.getByRole("button", { name: "Сброс", exact: true })).toBeDisabled();
    await submit(guest, ":reset");
    await expect(cell(guest, ":reset")).toContainText("Only the host can reset");

    await submit(guest, "double 21");
    for (const page of [guest, host]) {
      await expect(cell(page, "double 21")).toContainText("42 : Int");
    }

    const make = "let! shared = Ref.make 10";
    const increment = "Ref.update shared (+ 32)";
    // `Ref` is a module of `std` that its prelude does not bring
    await submit(guest, "import Ref");
    await submit(guest, make);
    await expect(cell(host, make).locator(".fr-cell-output")).toContainText("bound shared");
    await submit(guest, increment);
    await expect(cell(host, increment).locator(".fr-cell-output")).toContainText("Unit");
    await submit(host, "Ref.get shared");
    for (const page of [host, guest]) {
      await expect(cell(page, "Ref.get shared")).toContainText("42 : Int");
    }

    const hostUpdate = "Ref.update shared (+ 1)";
    const guestUpdate = "Ref.update shared (+ 10)";
    await Promise.all([typePhrase(host, hostUpdate), typePhrase(guest, guestUpdate)]);
    await Promise.all([host.locator("#fr-run-btn").click(), guest.locator("#fr-run-btn").click()]);
    for (const page of [host, guest]) {
      await expect(cell(page, hostUpdate).locator(".fr-cell-output")).toContainText("Unit");
      await expect(cell(page, guestUpdate).locator(".fr-cell-output")).toContainText("Unit");
    }
    await submit(guest, "Ref.get shared");
    for (const page of [host, guest]) {
      await expect(cell(page, "Ref.get shared").last()).toContainText("53 : Int");
    }

    await guest.locator("#fr-peer-leave").click();
    await expect(guest.locator("#fr-peer-status")).toHaveAttribute("data-role", "local");
    await expect(host.locator("#fr-peer-status")).toHaveAttribute("data-peers", "0");
    await expect(cell(guest, guestDefinition)).toBeVisible();
    await expect(cell(guest, hostDefinition)).toHaveCount(0);
    await expect(guestEditor).toHaveText(privateDraft);
    await guestEditor.press("ControlOrMeta+a");
    await guestEditor.press("Backspace");
    await submit(guest, "double 21");
    await expect(cell(guest, "double 21")).toContainText("63 : Int");
    await submit(host, "Ref.get shared + 1");
    await expect(cell(host, "Ref.get shared + 1")).toContainText("54 : Int");
  } finally {
    await guestContext.close();
  }
});

test("a guest over WebRTC sees the watches the host calculates, and none of an older list sent again", async ({
  page: host, browser, baseURL,
}) => {
  await host.context().grantPermissions(["microphone"]);
  const guestContext = await browser.newContext({ baseURL });
  try {
    await Promise.all([countWatchRuns(host.context()), countWatchRuns(guestContext)]);
    // keeps each watch list the host sends, so that the test can send one again
    await host.addInitScript(() => {
      const scope = window as unknown as { resend: Array<() => void> };
      scope.resend = [];
      const send = RTCDataChannel.prototype.send;
      RTCDataChannel.prototype.send = function (this: RTCDataChannel, data: string | Uint8Array<ArrayBuffer>) {
        if (typeof data !== "string" && new TextDecoder().decode(data).includes('"type":"watch/changed"')) {
          const copy = data.slice();
          scope.resend.push(() => send.call(this, copy));
        }
        Reflect.apply(send, this, [data]);
      } as typeof send;
    });
    const guest = await guestContext.newPage();
    await Promise.all([openRepl(host, "en"), openRepl(guest, "en")]);
    const watches = (page: Page) => page.locator("#fr-watch-list .fr-watch");
    const shared = async (lines: string[]) => {
      await expect(watches(host)).toHaveText(lines, { timeout: 30_000 });
      await expect(watches(guest)).toHaveText(lines, { timeout: 30_000 });
    };
    const price = (factor: number) => saveSource(host, `price : Int -> Int\nlet price n = n * ${factor}`);

    await host.locator("#fr-source-toggle").click();
    await price(2);
    await expect(host.locator("#fr-source-revision")).toContainText("rev 1", { timeout: 30_000 });
    await submit(host, ":watch Scratch.price 2");
    await connect(host, guest);
    await guest.locator("#fr-source-toggle").click();
    await shared(["#1 Scratch.price 2 = 4 : Int (rev 1)"]);

    await submit(guest, ":watch Scratch.price 5");
    await shared(["#1 Scratch.price 2 = 4 : Int (rev 1)", "#2 Scratch.price 5 = 10 : Int (rev 1)"]);
    await price(3);
    await shared(["#1 Scratch.price 2 = 6 : Int (rev 2)", "#2 Scratch.price 5 = 15 : Int (rev 2)"]);
    await submit(guest, ":unwatch 1");
    await shared(["#2 Scratch.price 5 = 15 : Int (rev 2)"]);

    // the first list again: a phrase after it shows that the guest has read it
    await host.evaluate(() => (window as unknown as { resend: Array<() => void> }).resend[0]!());
    await submit(host, "6 * 7");
    await expect(cell(guest, "6 * 7")).toContainText("42 : Int");
    await shared(["#2 Scratch.price 5 = 15 : Int (rev 2)"]);

    expect(await watchRuns(guest)).toBe(0);
    await guest.locator("#fr-peer-leave").click();
    await expect(watches(guest)).toHaveCount(0);
    await expect(host.locator("#fr-peer-status")).toHaveAttribute("data-peers", "0");
    await price(4);
    await expect(watches(host)).toHaveText(["#2 Scratch.price 5 = 20 : Int (rev 3)"], { timeout: 30_000 });
    expect(await watchRuns(host)).toBe(4);
  } finally {
    await guestContext.close();
  }
});

test("an invalid invitation and a cancelled invitation leave the local REPL usable", async ({ page }) => {
  await page.setViewportSize({ width: 320, height: 568 });
  await openRepl(page, "en");
  await page.locator("#fr-peer-toggle").click();
  await page.locator("#fr-peer-direct-toggle").click();
  await page.locator("#fr-peer-input").fill("invalid invitation");
  await page.locator("#fr-peer-answer").click();
  await expect(page.locator("#fr-peer-panel").getByRole("alert")).toBeVisible();
  await page.locator("#fr-peer-offer").click();
  await expect(page.locator("#fr-peer-code")).toHaveText(/\S/, { timeout: 30_000 });
  const panel = page.locator("#fr-peer-panel");
  expect(await panel.evaluate(el => el.scrollWidth <= el.clientWidth + 1)).toBe(true);
  await page.locator("#fr-peer-leave").click();
  await expect(page.locator("#fr-peer-status")).toHaveAttribute("data-role", "local");
  await expect(page.locator("#fr-peer-status")).toHaveAttribute("data-phase", "idle");
  await expect(page.locator("#fr-peer-code")).toHaveCount(0);
  await submit(page, "6 * 7");
  await expect(cell(page, "6 * 7")).toContainText("42 : Int");
});
