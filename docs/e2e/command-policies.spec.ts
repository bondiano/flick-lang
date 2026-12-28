import { fileURLToPath } from "node:url";
import { expect, test } from "@playwright/test";
import { rolldown } from "rolldown";

test("native clicks exhaust and typing replaces only the previous input command", async ({ page }) => {
  const bundle = await rolldown({
    input: fileURLToPath(new URL("./fixtures/command-policies.mjs", import.meta.url)),
    platform: "browser",
  });
  const { output } = await bundle.generate({ format: "iife", codeSplitting: false });
  await bundle.close();
  await page.setContent('<main></main><button id="stop">Stop</button><output></output>');
  await page.addScriptTag({ content: output[0].code });
  const save = page.locator("main button");
  const input = page.getByRole("textbox");
  const log = page.locator("output");
  await save.click();
  await expect(log).toHaveText("start save");
  await input.fill("one");
  await expect(log).toHaveText("start save start one");
  await save.click();
  await expect(save).toHaveText("Save 3");
  await input.fill("two");
  await expect(log).toHaveText("start save start one cancel one start two");
  await page.getByRole("button", { name: "Stop" }).click();
  await expect(log).toHaveText("start save start one cancel one start two cancel save cancel two closed");
  await expect(save).toHaveCount(0);
});
