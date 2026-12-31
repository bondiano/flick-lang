// The parts of the simulator of the Machine tab, and how a test opens it.
import { expect, type Page } from "@playwright/test";

import { ready, replaceSource } from "./helpers.ts";

export const panel = (page: Page) => page.getByRole("region", { name: "Simulator" });
export const result = (page: Page) => panel(page).locator(".fc-result");
export const steps = (page: Page) => panel(page).locator(".fc-history li");
export const next = (page: Page) => panel(page).getByRole("region", { name: "Next event" });
export const button = (page: Page, name: string) => panel(page).getByRole("button", { name, exact: true });
export const active = (page: Page): Promise<string> =>
  page.locator('#fp-machines svg .fc-card [aria-current="true"][id^="fc-s-"], #fp-machines svg [aria-current="true"][id^="fc-s-"]')
    .evaluateAll((all) => [...new Set(all.map((one) => one.id.slice("fc-s-".length)))].join(" "));

/** Opens the simulator on a program of the runtime tests. */
export const lead = async (page: Page, source: string, state: string): Promise<void> => {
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
