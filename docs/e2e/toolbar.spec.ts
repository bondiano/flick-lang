// The toolbar of the playground wraps when its buttons do not fit, so none covers another or leaves the page.
import { expect, test } from "@playwright/test";

for (const path of ["/tour/each/", "/ru/tour/each/", "/play/", "/ru/play/"]) {
  test(`the buttons of the toolbar on ${path} have a place of their own at each width`, async ({ page }) => {
    await page.goto(path);
    await expect(page.locator(".fp-status")).not.toHaveClass(/fp-status-loading/, { timeout: 60_000 });
    for (const width of [375, 600, 1100, 1280, 1440]) {
      await page.setViewportSize({ width, height: 800 });
      await expect.poll(() => page.locator(".fp-toolbar").evaluate((toolbar) => {
        const right = toolbar.getBoundingClientRect().right;
        const boxes = [...toolbar.querySelectorAll("button, input")]
          .filter((item) => item.checkVisibility())
          .map((item) => ({ name: item.getAttribute("aria-label") ?? item.textContent, box: item.getBoundingClientRect() }));
        const covers = (a: DOMRect, b: DOMRect) =>
          a.left < b.right - 1 && b.left < a.right - 1 && a.top < b.bottom - 1 && b.top < a.bottom - 1;
        return boxes.flatMap(({ name, box }, at) => [
          ...(box.right > right + 1 ? [`${name} is outside`] : []),
          ...boxes.slice(at + 1).filter((other) => covers(box, other.box)).map((other) => `${name} covers ${other.name}`),
        ]);
      }), { message: `${width} px` }).toEqual([]);
    }
  });
}
