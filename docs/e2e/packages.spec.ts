// The package picker of the playground and the browser REPL: one selection of
// official packages for the check, the run, a share link and the REPL.
import { expect, test, type Page } from "@playwright/test";

import { ready, replaceSource } from "./helpers.ts";

const METHOD = `module Main exposing (main)

import Http.Method exposing (Method(..))
import Host
import Platform

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line (Http.Method.to_string PATCH)
`;

const submitRepl = async (page: Page, source: string): Promise<void> => {
  await page.locator("#fr-cm .cm-content").click();
  await page.keyboard.insertText(source);
  await page.keyboard.press("Enter");
};

/** Picks `name` in the playground's package picker and closes it. */
const pick = async (page: Page, name: string): Promise<void> => {
  await page.locator(".fp-packages-button").click();
  await page.locator("#fp-packages-menu").getByRole("button", { name, exact: true }).click();
  await page.keyboard.press("Escape");
};

test("picking http lets a program that imports it check and run", async ({ page }) => {
  await page.goto("/play/");
  await ready(page);
  await expect(page.getByRole("button", { name: "Packages: std", exact: true })).toBeVisible();
  await replaceSource(page, METHOD);
  await expect(page.locator(".fp-status")).toContainText("Errors", { timeout: 30_000 });
  await expect(page.locator(".fp-diagnostics")).toContainText("FLICK-R021");
  // its help names the picker, not a manifest the playground does not have
  await page.locator(".cm-lintRange-error").first().hover();
  const diagnostic = page.locator(".cm-diagnostic").first();
  await expect(diagnostic).toContainText("add http in the package picker");
  await diagnostic.getByRole("button", { name: /Open package picker/ }).click();
  await page.locator("#fp-packages-menu").getByRole("button", { name: "http", exact: true }).click();
  await page.keyboard.press("Escape");
  await expect(page.getByRole("button", { name: "Packages: std, http", exact: true })).toBeVisible();
  await expect(page.locator(".fp-status")).toContainText("Type-checked", { timeout: 30_000 });
  await page.getByRole("button", { name: "Run", exact: true }).click();
  await expect(page.locator(".fp-output")).toContainText("PATCH", { timeout: 60_000 });

  // taking it out again brings the error back
  await pick(page, "http");
  await expect(page.locator(".fp-status")).toContainText("Errors", { timeout: 30_000 });
});

test("a share link and a draft restore the selection, and Open in REPL carries it", async ({ page, context }) => {
  await page.goto("/play/");
  await ready(page);
  await replaceSource(page, METHOD);
  await pick(page, "http");
  await expect(page.locator(".fp-status")).toContainText("Type-checked", { timeout: 30_000 });
  await page.getByRole("button", { name: "Share" }).click();
  await expect(page).toHaveURL(/packages=std%2Chttp/);

  const linked = await context.newPage();
  await linked.goto(page.url());
  await ready(linked);
  await expect(linked.getByRole("button", { name: "Packages: std, http", exact: true })).toBeVisible();
  await expect(linked.locator(".fp-status")).toContainText("Type-checked");
  await linked.close();

  await page.goto("/play/");
  await ready(page);
  await expect(page.getByRole("button", { name: "Packages: std, http", exact: true })).toBeVisible();

  const [repl] = await Promise.all([
    context.waitForEvent("page"),
    page.getByRole("button", { name: "Open in REPL", exact: true }).click(),
  ]);
  await expect(repl.locator(".fr-status")).toContainText("Shared session loaded", { timeout: 60_000 });
  await expect(repl.locator(".fr-packages-trigger")).toHaveText("Packages: std, stream, http");
  await expect(repl.locator(".fr-cell-err")).toHaveCount(0);
  // the sandbox of the VM denies Http's functions the network, so the phrase asks for a type
  await submitRepl(repl, ":t Http.Method.to_string");
  await expect(repl.locator(".fr-cell").last()).toContainText("Method -> String", { timeout: 20_000 });
});

test("the REPL sees std until http is picked, which starts the session again", async ({ page }) => {
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });
  await expect(page.locator(".fr-packages-trigger")).toHaveText("Packages: std");
  await submitRepl(page, "import Http.Method");
  await expect(page.locator(".fr-cell").last()).toContainText("FLICK-R021", { timeout: 20_000 });

  await page.locator(".fr-packages-trigger").click();
  await page.locator("#fr-packages-menu").getByRole("button", { name: "http", exact: true }).click();
  await page.keyboard.press("Escape");
  await expect(page.locator(".fr-packages-trigger")).toHaveText("Packages: std, stream, http");
  await expect(page.locator(".fr-status")).toContainText("Session reset");
  await submitRepl(page, "import Http.Method");
  await expect(page.locator(".fr-cell").last()).not.toHaveClass(/fr-cell-err/, { timeout: 20_000 });
  await submitRepl(page, ":t Http.Method.PUT");
  await expect(page.locator(".fr-cell").last()).toContainText("Method", { timeout: 20_000 });
  await expect(page.locator(".fr-cell").last()).not.toHaveClass(/fr-cell-err/);
});
