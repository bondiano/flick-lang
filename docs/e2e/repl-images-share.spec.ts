import { expect, test, type Page } from "@playwright/test";

/** Waits until the autosaved session has `cells` cells: a cell shows before its session is saved. */
const sessionSaved = async (page: Page, cells: number): Promise<void> => {
  await expect
    .poll(
      () =>
        page.evaluate(
          () =>
            new Promise<number>((resolve, reject) => {
              const open = indexedDB.open("flick.repl.v1");
              open.onerror = () => reject(open.error);
              open.onsuccess = () => {
                const db = open.result;
                const saved = db.transaction("session").objectStore("session").get("last");
                saved.onerror = () => reject(saved.error);
                saved.onsuccess = () => {
                  db.close();
                  resolve(saved.result?.cells.length ?? 0);
                };
              };
            }),
        ),
      { timeout: 20_000 },
    )
    .toBe(cells);
};

const submitPhrase = async (page: Page, source: string): Promise<void> => {
  const content = page.locator("#fr-cm .cm-content");
  await content.click();
  await page.keyboard.insertText(source);
  await page.keyboard.press("Enter");
};

test(":image save demo, page reload, and :image load demo restore a live Ref counter with its exact value", async ({
  page,
}) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  // 1. Create a counter held in a Ref and increment it twice (value = 2);
  // `Ref` is a module of `std` that its prelude does not bring.
  await submitPhrase(page, "import Ref");
  await expect(page.locator(".fr-cell").nth(0)).not.toHaveClass(/fr-cell-err/, { timeout: 20_000 });

  await submitPhrase(page, "let! counter = Ref.make 0");
  await expect(page.locator(".fr-cell").nth(1)).toContainText("bound counter", { timeout: 20_000 });

  await submitPhrase(page, "Ref.update counter (+ 1)");
  await expect(page.locator(".fr-cell").nth(2)).toContainText("() : Unit", { timeout: 20_000 });

  await submitPhrase(page, "Ref.update counter (+ 1)");
  await expect(page.locator(".fr-cell").nth(3)).toContainText("() : Unit", { timeout: 20_000 });

  await submitPhrase(page, "Ref.get counter");
  await expect(page.locator(".fr-cell").nth(4)).toContainText("2 : Int", { timeout: 20_000 });

  // 2. Save named VM image `demo` into IndexedDB and verify `:image list`.
  await submitPhrase(page, ":image save demo");
  await expect(page.locator(".fr-cell").nth(5)).toContainText('Saved image "demo"', { timeout: 20_000 });

  await submitPhrase(page, ":image list");
  await expect(page.locator(".fr-cell").nth(6)).toContainText("demo", { timeout: 20_000 });
  await expect(page.locator(".fr-cell").nth(6)).toContainText("compatible", { timeout: 20_000 });

  // 3. Mutate the live counter to 12 so we prove both autosave-on-reload AND `:image load demo`!
  await submitPhrase(page, "Ref.update counter (+ 10)");
  await expect(page.locator(".fr-cell").nth(7)).toContainText("() : Unit", { timeout: 20_000 });

  // 4. Reload the page: autosave restores the last session (counter = 12).
  await sessionSaved(page, 8);
  await page.reload();
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  const beforeLoadCount = await page.locator(".fr-cell").count();
  await submitPhrase(page, "Ref.get counter");
  await expect(page.locator(".fr-cell").nth(beforeLoadCount)).toContainText("12 : Int", {
    timeout: 20_000,
  });

  // 5. `:image load demo` restores the saved `demo` heap where `counter` held 2!
  await submitPhrase(page, ":image load demo");
  await expect(page.locator(".fr-cell").nth(beforeLoadCount + 1)).toContainText(
    'Loaded image "demo"',
    { timeout: 20_000 },
  );

  await submitPhrase(page, "Ref.get counter");
  await expect(page.locator(".fr-cell").nth(beforeLoadCount + 2)).toContainText("2 : Int", {
    timeout: 20_000,
  });
});

test("a share link opened in a fresh isolated context replays declarations and shows pending let! phrases with Run without running them", async ({
  browser,
  page,
}) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  await submitPhrase(page, "import Host");
  await expect(page.locator(".fr-cell").nth(0)).not.toHaveClass(/fr-cell-err/, { timeout: 20_000 });

  await submitPhrase(page, "import Ref");
  await expect(page.locator(".fr-cell").nth(1)).not.toHaveClass(/fr-cell-err/, { timeout: 20_000 });

  await submitPhrase(page, "let triple x = x * 3");
  await expect(page.locator(".fr-cell").nth(2)).toContainText("Added to the session", {
    timeout: 20_000,
  });

  await submitPhrase(
    page,
    'let make_secret x =\n  Host.Console.stdout_line "SIDE_EFFECT_EXECUTED"\n  Ref.make (triple x)',
  );
  await expect(page.locator(".fr-cell").nth(3)).toContainText("Added to the session", {
    timeout: 20_000,
  });

  await submitPhrase(page, "triple 14");
  await expect(page.locator(".fr-cell").nth(4)).toContainText("42 : Int", { timeout: 20_000 });

  await submitPhrase(page, "let! secret = make_secret 5");
  await expect(page.locator(".fr-cell").nth(5)).toContainText("SIDE_EFFECT_EXECUTED", {
    timeout: 20_000,
  });
  await expect(page.locator(".fr-cell").nth(5)).toContainText("bound secret", { timeout: 20_000 });

  // Click Share in the toolbar to populate `#session=...` in the URL.
  await page.locator("#fr-share-btn").click();
  await expect
    .poll(() => new URL(page.url()).hash.startsWith("#session="), { timeout: 10_000 })
    .toBe(true);
  const sharedUrl = page.url();

  // Open the share link in a brand-new isolated context (simulating a recipient's private window).
  const freshContext = await browser.newContext();
  try {
    const recipient = await freshContext.newPage();
    await recipient.setViewportSize({ width: 1440, height: 900 });
    await recipient.goto(sharedUrl);
    await expect(recipient.locator(".fr-status")).toContainText("Shared session loaded", {
      timeout: 60_000,
    });

    // The imports, declarations and pure expressions replayed automatically.
    await expect(recipient.locator(".fr-cell").nth(2)).toContainText("Added to the session");
    await expect(recipient.locator(".fr-cell").nth(3)).toContainText("Added to the session");
    await expect(recipient.locator(".fr-cell").nth(4)).toContainText("42 : Int");

    // The `let!` phrase was NOT run automatically: no stdout side effect, and "Run" button is shown.
    const pendingCell = recipient.locator(".fr-cell").nth(5);
    await expect(pendingCell).not.toContainText("SIDE_EFFECT_EXECUTED");
    await expect(pendingCell).not.toContainText("bound secret");
    const runBtn = pendingCell.getByRole("button", { name: "Run", exact: true });
    await expect(runBtn).toBeVisible();

    // Replayed declaration `triple` is already live in the recipient's session.
    await submitPhrase(recipient, "triple 10");
    await expect(recipient.locator(".fr-cell").nth(6)).toContainText("30 : Int", {
      timeout: 20_000,
    });

    // Clicking "Run" on the pending `let!` cell executes the effect and binds `secret`.
    await runBtn.click();
    await expect(pendingCell).toContainText("SIDE_EFFECT_EXECUTED", { timeout: 20_000 });
    await expect(pendingCell).toContainText("bound secret", { timeout: 20_000 });

    await submitPhrase(recipient, "Ref.get secret");
    await expect(recipient.locator(".fr-cell").nth(7)).toContainText("15 : Int", {
      timeout: 20_000,
    });

    // Also verify Russian locale renders «Запустить» without running `let!` automatically.
    const ruUrl = sharedUrl.replace("/repl/", "/ru/repl/");
    const ruPage = await freshContext.newPage();
    await ruPage.goto(ruUrl);
    const ruPending = ruPage.locator(".fr-cell").nth(5);
    await expect(ruPending.getByRole("button", { name: "Запустить", exact: true })).toBeVisible({
      timeout: 60_000,
    });
    await expect(ruPending).not.toContainText("SIDE_EFFECT_EXECUTED");
  } finally {
    await freshContext.close();
  }
});

test("an image saved by another compiler build is refused naming both versions and kept in IndexedDB", async ({
  page,
}) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  await submitPhrase(page, "import Ref");
  await expect(page.locator(".fr-cell").nth(0)).not.toHaveClass(/fr-cell-err/, { timeout: 20_000 });

  await submitPhrase(page, "let! x = Ref.make 7");
  await expect(page.locator(".fr-cell").nth(1)).toContainText("bound x", { timeout: 20_000 });

  await submitPhrase(page, ":image save other_build");
  const savedCell = page.locator(".fr-cell").nth(2);
  await expect(savedCell).toContainText('Saved image "other_build"', { timeout: 20_000 });

  // Rewrite `other_build`'s stored compilerVersion & compilerHash in IndexedDB to simulate an older build.
  const currentVersion = await page.evaluate(async () => {
    const openReq = indexedDB.open("flick.repl.v1", 1);
    const db = await new Promise<IDBDatabase>((resolve, reject) => {
      openReq.onsuccess = () => resolve(openReq.result);
      openReq.onerror = () => reject(openReq.error);
    });
    const record = await new Promise<Record<string, unknown>>((resolve, reject) => {
      const tx = db.transaction("images", "readonly");
      const getReq = tx.objectStore("images").get("other_build");
      getReq.onsuccess = () => resolve(getReq.result as Record<string, unknown>);
      getReq.onerror = () => reject(getReq.error);
    });
    const origVersion = String(record.compilerVersion ?? "");
    const updated = {
      ...record,
      compilerVersion: "0.0.9-prev",
      compilerHash: "11".repeat(32),
    };
    await new Promise<void>((resolve, reject) => {
      const tx = db.transaction("images", "readwrite");
      tx.objectStore("images").put(updated);
      tx.oncomplete = () => resolve();
      tx.onerror = () => reject(tx.error);
    });
    db.close();
    return origVersion;
  });

  expect(currentVersion.length).toBeGreaterThan(0);

  // Attempt to load `other_build`: must fail naming BOTH "0.0.9-prev" and `currentVersion`.
  await submitPhrase(page, ":image load other_build");
  const refusedCell = page.locator(".fr-cell").nth(3);
  await expect(refusedCell).toContainText("0.0.9-prev", { timeout: 20_000 });
  await expect(refusedCell).toContainText(currentVersion);

  // Verify the image was KEPT (not deleted) via `:image list`.
  await submitPhrase(page, ":image list");
  const listCell = page.locator(".fr-cell").nth(4);
  await expect(listCell).toContainText("other_build", { timeout: 20_000 });
  await expect(listCell).toContainText("0.0.9-prev");
});

test("with IndexedDB unavailable, the REPL still evaluates phrases and shows the not-saved notice", async ({
  browser,
}) => {
  const blockedContext = await browser.newContext();
  try {
    const page = await blockedContext.newPage();
    await page.addInitScript(() => {
      Object.defineProperty(window, "indexedDB", {
        configurable: true,
        get() {
          throw new DOMException("Site data blocked", "SecurityError");
        },
      });
    });

    await page.setViewportSize({ width: 1440, height: 900 });
    await page.goto("/repl/");
    await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

    // The not-saved notice is visible.
    const notice = page.locator("#fr-storage-notice");
    await expect(notice).toBeVisible();
    await expect(notice).toContainText("not saved");

    // Phrases still evaluate cleanly across declarations and expressions.
    await submitPhrase(page, "let sq n = n * n");
    await expect(page.locator(".fr-cell").nth(0)).toContainText("Added to the session", {
      timeout: 20_000,
    });

    await submitPhrase(page, "sq 12");
    await expect(page.locator(".fr-cell").nth(1)).toContainText("144 : Int", { timeout: 20_000 });
  } finally {
    await blockedContext.close();
  }
});

test("a shared source pane and its watches open unsaved and run nothing until Save and Run", async ({ page, browser }) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  await page.locator("#fr-source-toggle").click();
  const source = page.locator("#fr-source-cm .cm-content");
  await expect(source).toBeVisible({ timeout: 15_000 });
  await source.click();
  await page.keyboard.press("ControlOrMeta+a");
  await page.keyboard.insertText("module Scratch exposing (..)\n\nprice : Int -> Int\nlet price n = n * 2\n");
  await page.locator("#fr-source-save-btn").click();
  await expect(page.locator("#fr-source-revision")).toContainText("rev 1", { timeout: 20_000 });

  await submitPhrase(page, "1 + 1");
  await expect(page.locator(".fr-cell").nth(0)).toContainText("2 : Int", { timeout: 20_000 });
  await submitPhrase(page, "import Scratch");
  await expect(page.locator(".fr-cell").nth(1)).not.toHaveClass(/fr-cell-err/, { timeout: 20_000 });
  await submitPhrase(page, "Scratch.price 21");
  await expect(page.locator(".fr-cell").nth(2)).toContainText("42 : Int", { timeout: 20_000 });
  await submitPhrase(page, ":watch Scratch.price 2");
  await expect(page.locator("#fr-watch-list .fr-watch")).toHaveText("#1 Scratch.price 2 = 4 : Int (rev 1)", {
    timeout: 20_000,
  });

  await page.locator("#fr-share-btn").click();
  await expect.poll(() => new URL(page.url()).hash.startsWith("#session="), { timeout: 10_000 }).toBe(true);
  const sharedUrl = page.url();

  const fresh = await browser.newContext();
  try {
    const recipient = await fresh.newPage();
    await recipient.setViewportSize({ width: 1440, height: 900 });
    await recipient.goto(sharedUrl);
    await expect(recipient.locator(".fr-status")).toContainText("Shared session loaded", { timeout: 60_000 });

    // the pane and its watch are back, but nothing in them was checked or computed
    await expect(recipient.locator("#fr-source-cm .cm-content")).toContainText("let price n = n * 2", {
      timeout: 15_000,
    });
    await expect(recipient.locator("#fr-source-revision")).toContainText("not saved yet");
    const watch = recipient.locator("#fr-watch-list .fr-watch");
    await expect(watch).toHaveText("#1 Scratch.price 2 (not calculated until Save)");

    // a phrase before the first use of Scratch replays; from that one on they wait
    await expect(recipient.locator(".fr-cell").nth(0)).toContainText("2 : Int");
    for (const index of [1, 2]) {
      const cell = recipient.locator(".fr-cell").nth(index);
      await expect(cell).toContainText("save it in the Source pane");
      await expect(cell.getByRole("button", { name: "Run", exact: true })).toBeVisible();
    }
    await expect(recipient.locator(".fr-cell").nth(2)).not.toContainText("42 : Int");

    await recipient.locator("#fr-source-save-btn").click();
    await expect(recipient.locator("#fr-source-revision")).toContainText("rev 1", { timeout: 20_000 });
    await expect(watch).toHaveText("#1 Scratch.price 2 = 4 : Int (rev 1)", { timeout: 20_000 });
    for (const index of [1, 2]) {
      await recipient.locator(".fr-cell").nth(index).getByRole("button", { name: "Run", exact: true }).click();
      await expect(recipient.locator(".fr-cell").nth(index)).not.toHaveClass(/fr-cell-err/, { timeout: 20_000 });
    }
    await expect(recipient.locator(".fr-cell").nth(2)).toContainText("42 : Int", { timeout: 20_000 });

    // a reload brings the pane and its watch back unsaved, as a link does
    await recipient.goto(sharedUrl.split("#")[0] ?? sharedUrl);
    await expect(recipient.locator(".fr-status")).not.toContainText("Loading", { timeout: 60_000 });
    await expect(recipient.locator("#fr-source-cm .cm-content")).toContainText("let price n = n * 2", {
      timeout: 15_000,
    });
    await expect(recipient.locator("#fr-source-revision")).toContainText("not saved yet");
    await expect(watch).toHaveText("#1 Scratch.price 2 (not calculated until Save)");
  } finally {
    await fresh.close();
  }
});
