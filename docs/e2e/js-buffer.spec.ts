import { fileURLToPath } from "node:url";
import { expect, test } from "@playwright/test";
import { rolldown } from "rolldown";

test("a browser works on a whole buffer in place and hands it to a worker", async ({ page }) => {
  const bundle = await rolldown({
    input: fileURLToPath(new URL("./fixtures/js-buffer.mjs", import.meta.url)),
    platform: "browser",
  });
  const { output } = await bundle.generate({ format: "esm", codeSplitting: false });
  await bundle.close();
  await page.setContent("<output></output>");
  await page.addScriptTag({ content: output[0].code, type: "module" });
  const log = page.locator("output");
  await expect(log).not.toBeEmpty();
  const gone = "the bytes of the host are gone: their buffer was detached or cut off";
  expect(JSON.parse(await log.innerText())).toEqual({
    inPlace: true,
    written: [1, 2, 3],
    sent: null,
    left: true,
    back: [2, 3, 4],
    again: [3, 4, 5],
    refused: 1,
    stopped: [null, true],
    file: [121, 122],
    part: "the view has 2 of the 3 bytes of its buffer",
    whole: [120, 121, 122],
    gone,
    cutOff: gone,
    wasm: "the host does not move this memory",
  });
});
