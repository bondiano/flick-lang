import { readFileSync } from "node:fs";
import path from "node:path";

import type { Page } from "@playwright/test";

/** The machine of a runtime test, without the code that runs it there. */
export const program = (name: string): string => {
  const source = readFileSync(path.join(import.meta.dirname, `../../tests/run/machine/${name}.fl`), "utf8");
  const parts = [/^fits : [^]*?\n\n/m, /^machine [^]*?\n\}\n/m].map((part) => part.exec(source)?.[0] ?? "");
  return `module Main exposing (..)\n\nimport Machine exposing (plugin machine)\n\n${parts.join("")}`;
};

interface At { readonly line: number; readonly character: number }

/** What the page tells the extension. */
interface Sent {
  readonly about: string;
  readonly source?: string;
  readonly start?: At;
  readonly end?: At;
  readonly number?: number;
  readonly run?: string;
}

/** The page of the VS Code panel, with the extension's side played by the test. */
export const openPanel = async (page: Page): Promise<void> => {
  const built = (name: string): string => readFileSync(path.join(import.meta.dirname, "../../editors/vscode/dist", name), "utf8");
  await page.goto("about:blank");
  await page.setContent('<!doctype html><html lang="en"><div id="flick-statechart"></div></html>');
  await page.addStyleTag({ content: built("statechart.css") });
  await page.evaluate(() => {
    const scope = window as unknown as { sent: Array<unknown>; acquireVsCodeApi: unknown };
    scope.sent = [];
    scope.acquireVsCodeApi = () => ({ postMessage: (message: unknown) => scope.sent.push(message) });
  });
  await page.addScriptTag({ content: built("statechart.js") });
};

export const sent = (page: Page): Promise<ReadonlyArray<Sent>> =>
  page.evaluate(() => (window as unknown as { sent: Array<never> }).sent);
