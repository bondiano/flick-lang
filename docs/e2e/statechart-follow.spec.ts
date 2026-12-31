// A running program followed in the simulator. The test plays the program: it
// has the lines of a recorded run, tells more of them step by step, loses some
// and takes the key away.
import { readFileSync } from "node:fs";
import path from "node:path";

import { expect, test, type Page } from "@playwright/test";

import { scanAccessibility } from "./a11y.ts";
import { active, button, lead, next, panel, result, steps } from "./statechart-lead.ts";
import { openPanel, program, sent } from "./statechart-panel.ts";

const address = "http://127.0.0.1:4600/machines";
const [start = "", ...lines] = readFileSync(path.join(import.meta.dirname, "fixtures/machine-review/upload.trace"), "utf8").trim().split("\n");
const undone =
  '{"_tag":"Undone","_0":{"after":3,"input":{"_tag":"Event","_0":{"_tag":"Shown","_0":"Publish"}},"decided":{"_tag":"Took","_0":{"view":{"_tag":"Shown","_0":"{ bytes = 2, phase = Publishing }"},"commands":[{"_tag":"Shown","_0":"Audit"},{"_tag":"Shown","_0":"Commit 2"}]}},"why":"revision 3 was stored first"}}';

interface Told { readonly at: number; readonly id: number; readonly line: number; readonly text: string }

/** A program with two machines, `cat` and `dog`, that keeps its last `keeps` lines. */
const running = async (page: Page) => {
  const all: Array<Told> = [];
  const state = { key: "opens", run: "first", keeps: 100, asked: [] as Array<string>, all };
  const tell = (id: number, ...texts: ReadonlyArray<string>): void => {
    for (const text of texts) all.push({ at: all.length + 1, id, line: all.filter((one) => one.id === id).length + 1, text });
  };
  const watched = (id: number, name: string) => {
    const own = all.filter((one) => one.id === id);
    const views = own.flatMap(({ text }) => /"_tag":"Took","_0":\{"view":(\{[^}]*\}"\})/.exec(text)?.[1] ?? []);
    return {
      id, name, start, lines: own.length, turns: own.filter(({ text }) => text.includes('"Turn"')).length,
      view: views.length === 0 ? null : JSON.parse(views.at(-1)!) as unknown, ended: own.some(({ text }) => text.includes('"End"')),
    };
  };
  await page.route(address, async (route) => {
    const question = route.request().postData() ?? "";
    state.asked.push(question);
    const { key, run, after } = JSON.parse(question) as { key: string; run: string | null; after: number };
    const from = Math.max(run === state.run ? after : 0, all.length - state.keeps);
    const answer = key === state.key
      ? { _tag: "Here", _0: { run: state.run, last: all.length, machines: [watched(1, "cat"), watched(2, "dog")], left_out: 0, lines: all.slice(from) } }
      : { _tag: "Closed" };
    await route.fulfill({ status: 200, headers: { "access-control-allow-origin": "*" }, contentType: "application/json", body: JSON.stringify(answer) });
  });
  return { state, tell };
};

const live = (page: Page) => panel(page).getByRole("region", { name: "Running program" });

const follow = async (page: Page, key: string): Promise<void> => {
  await live(page).getByLabel("Key", { exact: true }).fill(key);
  await live(page).getByRole("button", { name: "Follow", exact: true }).click();
};

test("a running upload is followed from the request to the late answer", async ({ page, context }) => {
  await context.grantPermissions(["clipboard-read", "clipboard-write"]);
  await lead(page, program("upload"), "Writing");
  const { state, tell } = await running(page);
  tell(1, ...lines.slice(0, 3));
  tell(2, lines[0]!);
  const outside: Array<string> = [];
  page.on("request", (request) => outside.push(request.url()));

  await button(page, "Follow a running program…").click();
  await expect(live(page).getByLabel("Address", { exact: true })).toHaveValue(address);
  await expect(live(page).getByLabel("Key", { exact: true })).toHaveAttribute("type", "password");
  await follow(page, "wrong");
  await expect(live(page).getByRole("status")).toContainText("The program lets nobody read with this key.");
  await button(page, "Stop following").click();
  await follow(page, "opens");
  await expect(live(page).getByRole("status")).toContainText("The program answers.");
  await expect(live(page).getByRole("listitem")).toHaveText([
    "catturns 3, { bytes = 2, phase = Sealed }",
    "dogturns 1, { bytes = 2, phase = Writing }",
  ]);

  await button(page, "cat").click();
  await expect(result(page)).toContainText("3. Seal");
  await expect(panel(page)).toContainText("New steps are shown as they come.");
  await expect(button(page, "cat")).toHaveAttribute("aria-pressed", "true");
  expect(await active(page)).toBe("Sealed");
  expect(await scanAccessibility(page)).toEqual([]);

  // a program that the page does not show is not asked
  const simulate = page.getByRole("button", { name: "Simulate", exact: true });
  await simulate.click();
  await expect(panel(page)).toBeHidden();
  await page.waitForTimeout(1000);
  const before = state.asked.length;
  await page.waitForTimeout(1500);
  expect(state.asked.length).toBe(before);
  await simulate.click();
  await expect.poll(() => state.asked.length).toBeGreaterThan(before);

  // nobody clicks, and the chart goes on with the program
  tell(1, lines[3]!, undone);
  await expect(result(page)).toContainText("4. Publish");
  expect(await active(page)).toBe("Publishing");
  await expect(panel(page).locator(".fc-recorded")).toContainText("Commit 2 (no word that it was sent)");
  tell(1, lines[4]!);
  await expect(panel(page).locator(".fc-recorded")).toContainText("Commit 2 (sent as commit-1)");
  await expect(panel(page)).toContainText("Decisions that were not kept: 1. No recorded outcome settles commit-1.");

  // the reader looks back, and stays there
  await steps(page).nth(3).getByRole("button").click();
  await expect(panel(page)).toContainText("Decided from here but not kept: Publish — accepted, Publishing. Why: revision 3 was stored first.");
  await expect(button(page, "To the newest step, 1 on")).toBeVisible();
  tell(1, ...lines.slice(5, 7));
  await expect(button(page, "To the newest step, 3 on")).toBeVisible();
  await expect(result(page)).toContainText("3. Seal");

  // an input by hand is a run of its own, and the program hears nothing of it
  const [first] = await next(page).getByRole("combobox").first().locator("option").allTextContents();
  expect(first).toBe("Append");
  await next(page).getByRole("combobox").first().selectOption("Cancel");
  await next(page).getByRole("button", { name: "Send in a new run" }).click();
  await expect(result(page)).toContainText("4. Cancel");
  tell(1, lines[7]!);
  await expect(live(page).getByRole("listitem").first()).toContainText("turns 6");
  await expect(result(page)).toContainText("4. Cancel");
  await button(page, "cat").click();
  await expect(result(page)).toContainText("6. Publish");

  // the program takes an answer that is late
  tell(1, ...lines.slice(8, -1), '{"_tag":"End","_0":{"turns":8,"lines":12}}');
  await expect(panel(page)).toContainText("The program did something else than the machine.");
  await expect(live(page).getByRole("listitem").first()).toContainText("turns 8, has ended");
  await button(page, "Copy the record").click();
  const copied = await page.evaluate(() => navigator.clipboard.readText());
  expect(copied.split("\n")).toEqual([start, ...state.all.filter((one) => one.id === 1).map((one) => one.text)]);

  expect(new Set(outside), "the key is in no address").toEqual(new Set([address]));
  expect(state.asked.every((question) => Object.keys(JSON.parse(question) as object).sort().join() === "after,key,run")).toBe(true);
});

test("lines that are lost, a key that is taken away and another start are told", async ({ page }) => {
  await lead(page, program("upload"), "Writing");
  const { state, tell } = await running(page);
  state.keeps = 2;
  tell(1, ...lines.slice(0, 3));
  await button(page, "Follow a running program…").click();
  await follow(page, "opens");
  await button(page, "cat").click();
  await expect(steps(page).nth(3)).toContainText("3. Seal");
  await expect(panel(page).locator(".fc-recorded")).toContainText("The machine was not led to this step.");
  await expect(panel(page)).toContainText("New steps are shown as they come.");
  await expect(panel(page)).toContainText("Until line 2, where the check ends, the record agrees with the machine, but that is not all of the run: 1 line was gone before the reader asked");
  await expect(live(page).getByRole("listitem").first()).toContainText("phase = Sealed", { timeout: 5_000 });

  state.key = "another";
  await expect(live(page).getByRole("status")).toContainText("The program lets nobody read with this key.");
  await expect(live(page).getByRole("listitem").first()).toContainText("phase = Sealed");

  // it is started again, with the key that the reader has
  state.key = "opens";
  state.run = "second";
  state.all.length = 0;
  tell(1, lines[0]!);
  await expect(live(page)).toContainText("The program was started again.", { timeout: 10_000 });
  await expect(live(page).getByRole("listitem").first()).toContainText("turns 1");
  await expect(button(page, "cat"), "the run that is open is of the start before").toHaveAttribute("aria-pressed", "false");
  await button(page, "cat").click();
  await expect(result(page)).toContainText("1. Append { count = 2 }");

  await page.unroute(address);
  await page.route(address, (route) => route.fulfill({ status: 503 }));
  await expect(live(page).getByRole("status")).toContainText("The program does not answer: HTTP 503");
  await expect(panel(page), "nothing comes for now").not.toContainText("New steps are shown as they come.");
  await page.unroute(address);
  await page.route(address, (route) => route.fulfill({ status: 200, headers: { "access-control-allow-origin": "*" }, body: " ".repeat(20_000_001) }));
  await expect(live(page).getByRole("status")).toContainText("The program does not answer: the answer is larger than 20 MB", { timeout: 15_000 });
  await button(page, "Stop following").click();
  // a key does not go over a network in the open
  const asked = page.waitForRequest((request) => request.url().includes("example.com"), { timeout: 1_000 }).then(() => true, () => false);
  await live(page).getByLabel("Address", { exact: true }).fill("http://example.com/machines");
  await live(page).getByRole("button", { name: "Follow", exact: true }).click();
  await expect(live(page).getByRole("status")).toContainText("neither of this computer nor one with https");
  expect(await asked).toBe(false);
});

test("the page of the VS Code panel has the extension ask the program", async ({ page }) => {
  await openPanel(page);
  const graph = { version: 1, name: "Lamp", states: [{ name: "Dark", initial: true }], events: [], rules: [] };
  const tell = (message: unknown): Promise<void> => page.evaluate((message) => postMessage(message), message);
  await tell({ about: "text", file: "Lamp.fl", text: "lamp" });
  await tell({ about: "answer", text: "lamp", reply: JSON.stringify({ errors: false, elsewhere: false, machines: [{ module: "Lamp", name: "State$machine", graph }] }) });
  await page.getByRole("button", { name: "Simulate", exact: true }).click();
  await button(page, "Follow a running program…").click();
  await follow(page, "opens");
  const asked = async () => (await sent(page)).filter((one) => one.about === "ask");
  await expect.poll(async () => (await asked()).length).toBe(1);
  expect((await asked())[0]).toEqual({ about: "ask", number: 1, address, question: '{"after":0,"key":"opens","run":null}' });
  await tell({ about: "unfed", number: 1, why: "ECONNREFUSED" });
  await expect(live(page).getByRole("status")).toContainText("The program does not answer: ECONNREFUSED");
  await expect.poll(async () => (await asked()).length).toBe(2);
  await tell({ about: "fed", number: 2, reply: JSON.stringify({ _tag: "Here", _0: { run: "a", last: 0, machines: [], left_out: 0, lines: [] } }) });
  await expect(live(page).getByRole("status")).toContainText("The program follows no machine yet.");
});
