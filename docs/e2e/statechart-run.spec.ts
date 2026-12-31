// The simulator of the Machine tab: a person leads a machine by hand, and
// nothing that the program does is done.
import { readFileSync } from "node:fs";
import path from "node:path";

import { expect, test, type Page } from "@playwright/test";

import { scanAccessibility } from "./a11y.ts";
import { ready, replaceSource } from "./helpers.ts";
import { openPanel, sent } from "./statechart-panel.ts";

/** The machine of a runtime test, without the code that runs it there. */
const program = (name: string): string => {
  const source = readFileSync(path.join(import.meta.dirname, `../../tests/run/machine/${name}.fl`), "utf8");
  const parts = [/^fits : [^]*?\n\n/m, /^machine [^]*?\n\}\n/m].map((part) => part.exec(source)?.[0] ?? "");
  return `module Main exposing (..)\n\nimport Machine exposing (plugin machine)\n\n${parts.join("")}`;
};

const panel = (page: Page) => page.getByRole("region", { name: "Simulator" });
const result = (page: Page) => panel(page).locator(".fc-result");
const steps = (page: Page) => panel(page).locator(".fc-history li");
const next = (page: Page) => panel(page).getByRole("region", { name: "Next event" });
const button = (page: Page, name: string) => panel(page).getByRole("button", { name, exact: true });
const active = (page: Page): Promise<string> =>
  page.locator('#fp-machines svg .fc-card [aria-current="true"][id^="fc-s-"], #fp-machines svg [aria-current="true"][id^="fc-s-"]')
    .evaluateAll((all) => [...new Set(all.map((one) => one.id.slice("fc-s-".length)))].join(" "));

/** Opens the simulator on a program of the runtime tests. */
const lead = async (page: Page, source: string, state: string): Promise<void> => {
  await page.goto("/play/");
  await ready(page);
  // the example brings the package of the machines with it
  await page.getByRole("button", { name: "Examples" }).click();
  await page.getByRole("button", { name: "An order state machine", exact: true }).click();
  await page.getByRole("button", { name: "Machine", exact: true }).click();
  await replaceSource(page, source);
  await expect(page.locator(`#fp-machines [id="fc-s-${state}"]`)).toBeVisible({ timeout: 60_000 });
  await page.getByRole("button", { name: "Simulate", exact: true }).click();
  await expect(result(page)).toContainText("Start", { timeout: 30_000 });
};

/** Gives the machine an event, with the fields named by their labels. */
const send = async (page: Page, event: string, fields: Readonly<Record<string, string>> = {}): Promise<void> => {
  const before = await steps(page).count();
  await next(page).getByRole("combobox").first().selectOption(event);
  for (const [name, value] of Object.entries(fields)) await next(page).getByLabel(name, { exact: true }).fill(value);
  await next(page).getByRole("button", { name: /^Send/ }).click();
  await expect(steps(page)).toHaveCount(before + 1);
};

const publish = async (page: Page): Promise<void> => {
  await lead(page, program("upload"), "Writing");
  await send(page, "Append", { count: "2" });
  await send(page, "Report");
  await expect(result(page)).toContainText("Accepted: Writing.");
  await expect(result(page)).toContainText("Commands: Progress 2");
  await send(page, "Append", { count: "3" });
  await expect(result(page)).toContainText("Refused by the machine: GuardFailed. The state stays Writing.");
  await expect(result(page)).toContainText("does not hold");
  await expect(result(page)).not.toContainText("Commands:");
  await send(page, "Seal");
  await send(page, "Publish");
  await expect(result(page)).toContainText("Commands: Audit, Commit 2");
};

test("an upload is led to a refusal, and another run starts before the cancel", async ({ page }) => {
  const outside: Array<string> = [];
  await publish(page);
  page.on("request", (request) => outside.push(request.url()));
  await send(page, "Cancel");
  expect(await active(page)).toBe("Uncertain");
  await send(page, "Cancel");
  await expect(result(page)).toContainText("Refused by the machine: Denied Pending. The state stays Uncertain.");

  // an outcome belongs to its command, and is no event that a client may send
  const events = await next(page).getByRole("combobox").first().locator("option").allTextContents();
  expect(events).toEqual(["Append", "Report", "Seal", "Publish", "Cancel"]);
  await button(page, "ResolvedPublished").click();
  await expect(result(page)).toContainText("Accepted: Published.");
  await expect(panel(page)).toContainText("Commit 2 (an outcome is late now)");
  await button(page, "ResolvedAbsent").click();
  await expect(result(page)).toContainText("It never reached the machine");
  await expect(steps(page)).toHaveCount(10);

  await steps(page).nth(5).getByRole("button").click();
  expect(await active(page)).toBe("Publishing");
  await button(page, "CommitConfirmed").click();
  await expect(result(page)).toContainText("Accepted: Published.");
  await expect(steps(page)).toHaveCount(7);
  const first = button(page, "Run 1: Published");
  await expect(button(page, "Run 2: Published")).toHaveAttribute("aria-pressed", "true");
  await first.click();
  await expect(steps(page)).toHaveCount(10);
  await expect(result(page)).toContainText("It never reached the machine");

  await panel(page).getByText("Scenario for a spec").click();
  await expect(panel(page).locator("pre")).toContainText("complete commit_1 ResolvedAbsent expect rejected");
  await button(page, "Copy").click();
  expect(outside, "a run asks nobody outside the page").toEqual([]);
});

test("a chart is gone through part by part, and a fault keeps the state", async ({ page }) => {
  await lead(page, program("editor"), "Open.Dirty");
  await expect(result(page)).toContainText("Commands: Start");
  await next(page).getByRole("combobox").first().selectOption("Close");
  await next(page).getByRole("button", { name: "Send" }).click();
  await expect(result(page)).toContainText("Commands: Saved, Notified");
  await expect(result(page)).toContainText("Open.Dirty: force does not hold");
  await expect(result(page)).toContainText("still waiting: Save, Notify");
  await send(page, "Refresh");
  await button(page, "Back").click();
  await button(page, "Into the step").click();
  await expect(result(page).locator(".is-now")).toContainText("leaves Open.Dirty: Stop");
  await button(page, "Into the step").click();
  await expect(result(page).locator(".is-now")).toContainText("the rule itself: Flush");
  await button(page, "Into the step").click();
  await expect(result(page).locator(".is-now")).toContainText("enters Open.Dirty: Start");

  // the same inputs to the machine as an edit left it
  const faults: ReadonlyArray<readonly [string, string, string]> = [
    ["raise Save raise Notify", "raise Save raise Notify raise Notify", "more than 2 internal events wait"],
    ["microsteps = 3", "microsteps = 2", "an event still waits after 2 rules"],
    ["-> stay emit Notified", "-> stay raise Notify", "run again and again"],
  ];
  for (const [from, to, why] of faults) {
    await replaceSource(page, program("editor").replace(from, to));
    await expect(panel(page).locator(".fc-history .fc-wrong")).toContainText("fault", { timeout: 30_000 });
    await steps(page).nth(1).getByRole("button").click();
    await expect(result(page)).toContainText(why);
    await expect(result(page)).toContainText("The state stays Open.Dirty.");
    await expect(result(page)).not.toContainText("Commands:");
    await replaceSource(page, program("editor"));
    await expect(panel(page).locator(".fc-history .fc-wrong")).toHaveCount(0, { timeout: 30_000 });
  }
});

test("a run is led with the keyboard, and a wrong value is named at its field", async ({ page }) => {
  await lead(page, program("upload"), "Writing");
  const which = next(page).getByRole("combobox").first();
  await which.focus();
  await page.keyboard.press("Tab");
  const count = next(page).getByLabel("count", { exact: true });
  await expect(count).toBeFocused();
  for (const [typed, why] of [["", "Fill this in."], ["two", "This is no number"], ["9223372036854775808", "outside the range"]] as const) {
    await count.fill(typed);
    await page.keyboard.press("Tab");
    await page.keyboard.press("Enter");
    await expect(count).toHaveAttribute("aria-invalid", "true");
    await expect(count).toHaveAccessibleDescription(new RegExp(why));
    await expect(steps(page)).toHaveCount(1);
    await count.focus();
  }
  await page.keyboard.press("ControlOrMeta+a");
  await page.keyboard.type("4");
  await page.keyboard.press("Tab");
  await page.keyboard.press("Enter");
  await expect(steps(page)).toHaveCount(2);
  await expect(result(page)).toContainText("0 → 4");
  expect(await scanAccessibility(page)).toEqual([]);

  await page.setViewportSize({ width: 390, height: 800 });
  const wide = await page.evaluate(() => document.documentElement.scrollWidth - document.documentElement.clientWidth);
  expect(wide).toBeLessThanOrEqual(0);
});

test("an edit of the machine keeps the inputs and says what no longer fits", async ({ page }) => {
  await publish(page);
  await replaceSource(page, program("upload").replace("count <= 4 - bytes", "count <= 9 - bytes"));
  await expect(steps(page).nth(3)).toContainText("Writing", { timeout: 30_000 });
  await expect(result(page)).toContainText("Commands: Audit, Commit 5");
  // the machine has no event `Seal` any more, so the run ends before it
  await replaceSource(page, program("upload").replaceAll("Seal ", "Lock ").replace("| Seal |", "| Lock |"));
  await expect(panel(page)).toContainText("does not take the next input any more", { timeout: 30_000 });
  await expect(steps(page)).toHaveCount(4);
});

test("the list of events follows the picked rule", async ({ page }) => {
  await lead(page, program("upload"), "Writing");
  const which = next(page).getByRole("combobox").first();
  const pick = (id: string) => page.locator(`#fp-machines [id="fc-r-${id}"]`).click();
  // what a person has picked in the list once is no longer moved by an attribute
  await which.selectOption("Report");
  await pick("Writing+Seal");
  await expect(which).toHaveValue("Seal");
  await pick("Writing+Report");
  await expect(which).toHaveValue("Report");
  await next(page).getByRole("button", { name: "Send" }).click();
  await expect(result(page)).toContainText("1. Report");
});

test("a long run stays quick in the browser", async ({ page }, info) => {
  await lead(page, program("upload"), "Writing");
  await next(page).getByRole("combobox").first().selectOption("Report");
  const took: Array<number> = [];
  for (let turn = 1; turn <= 30; turn++) {
    const start = Date.now();
    await next(page).getByRole("button", { name: "Send" }).click();
    await expect(steps(page)).toHaveCount(turn + 1);
    took.push(Date.now() - start);
  }
  const middle = took.toSorted((a, b) => a - b)[15];
  info.annotations.push({ type: "run", description: `an input is answered in ${middle} ms at the middle of 30` });
  console.log(info.annotations.at(-1)?.description);
  expect(middle).toBeLessThan(2_000);
});

test("the panel of VS Code asks the extension for a run", async ({ page }) => {
  await openPanel(page);
  const graph = {
    version: 1, name: "Lamp", states: [{ name: "Dark", initial: true }, { name: "Light" }], events: [{ name: "Press" }],
    rules: [{ id: "Dark+Press", state: "Dark", channel: "event", input: "Press", target: { enter: "Light" } }],
  };
  const tell = (message: unknown): Promise<void> => page.evaluate((message) => postMessage(message), message);
  await tell({ about: "text", file: "Lamp.fl", text: "lamp" });
  await tell({ about: "answer", text: "lamp", reply: JSON.stringify({ errors: false, elsewhere: false, machines: [{ module: "Lamp", name: "State$machine", graph }] }) });
  await page.getByRole("button", { name: "Simulate", exact: true }).click();
  const asked = async (count: number) => {
    await expect.poll(async () => (await sent(page)).filter((one) => one.about === "simulate").length).toBe(count);
    return (await sent(page)).filter((one) => one.about === "simulate").at(-1)!;
  };
  const first = await asked(1);
  expect(first).toEqual({ about: "simulate", number: 1, source: "lamp", run: '{"module":"Lamp","name":"State$machine","choices":[]}' });
  await tell({ about: "stuck", number: 1, why: "the Flick language server is older than this view" });
  await expect(panel(page).getByRole("status")).toContainText("older than this view");

  const at = (phase: string) => ({ phase, fields: [] });
  const run = { forms: { events: [{ name: "Press" }], completions: [], types: {} }, start: at("Dark"), asked: [], steps: [], awaited: [], scenario: "" };
  const step = { channel: "event", input: "Press", answer: { is: "accepted" }, after: at("Light"), commands: [], inside: [] };
  // a new text is asked about anew, and the answer to the older question is nothing to the view
  await tell({ about: "text", file: "Lamp.fl", text: "lamp 2" });
  await tell({ about: "answer", text: "lamp 2", reply: JSON.stringify({ errors: false, elsewhere: false, machines: [{ module: "Lamp", name: "State$machine", graph }] }) });
  await asked(2);
  await tell({ about: "ran", number: 1, reply: JSON.stringify({ version: 1, run: { ...run, start: at("Light") } }) });
  await tell({ about: "ran", number: 2, reply: JSON.stringify({ version: 2, run }) });
  await expect(result(page)).toContainText("Accepted: Dark.");
  await next(page).getByRole("button", { name: "Send" }).click();
  expect((await asked(3)).run).toContain('"choices":[{"input":{"con":"Press","fields":[]}}]');
  await tell({ about: "ran", number: 3, reply: JSON.stringify({ version: 2, run: { ...run, steps: [step] } }) });
  await expect(result(page)).toContainText("Accepted: Light.");
});
