import { fileURLToPath } from "node:url";
import { expect, test } from "@playwright/test";
import { rolldown } from "rolldown";

const isolation = {
  "Cross-Origin-Opener-Policy": "same-origin",
  "Cross-Origin-Embedder-Policy": "require-corp",
};

test("workers of a page have the same cells only where the browser isolates it", async ({ page }) => {
  const bundle = await rolldown({
    input: fileURLToPath(new URL("./fixtures/js-shared.mjs", import.meta.url)),
    platform: "browser",
  });
  const { output } = await bundle.generate({ format: "esm", codeSplitting: false });
  await bundle.close();
  await page.route(/^https:\/\/(isolated|open)\.test\//, async (route) => {
    const url = new URL(route.request().url());
    const script = url.pathname === "/cells.js";
    await route.fulfill({
      headers: url.hostname === "isolated.test" ? isolation : {},
      contentType: script ? "text/javascript" : "text/html",
      body: script ? output[0].code : '<output></output><script type="module" src="/cells.js"></script>',
    });
  });
  const seen = async (url: string): Promise<unknown> => {
    await page.goto(url);
    const log = page.locator("output");
    await expect(log).not.toBeEmpty();
    return JSON.parse(await log.innerText());
  };
  expect(await seen("https://isolated.test/")).toEqual({
    isolated: true,
    met: 3,
    added: 60000,
    exchanged: 60000,
  });
  const refused = (await seen("https://open.test/")) as Record<string, unknown>;
  expect(refused["isolated"]).toBe(false);
  expect(refused["made"]).toContain("Cross-Origin-Opener-Policy: same-origin");
  expect(refused["adopted"]).toBe(16384);
  expect(refused["posted"]).toContain("requires self.crossOriginIsolated");
});
