import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { rmSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath, pathToFileURL } from "node:url";

const here = path.dirname(fileURLToPath(import.meta.url));
const repo = path.join(here, "../..");
const flick = process.env.FLICK_BIN ?? path.join(process.env.CARGO_TARGET_DIR ?? path.join(repo, "target"), "debug/flick");

interface Heading {
  readonly id: string;
  readonly top: number;
}

interface Snapshot {
  readonly headings: ReadonlyArray<Heading>;
  readonly line: number;
  readonly viewport_height: number;
  readonly at_bottom: boolean;
  readonly pinned: string;
}

interface TocModule {
  readonly margin: number;
  readonly active_heading: (snapshot: Snapshot) => string;
  readonly settle_pin: (snapshot: Snapshot) => string;
  readonly release_pin: (check: {
    readonly jumping: boolean;
    readonly pinned_y: number;
    readonly scroll_y: number;
  }) => boolean;
}

test("table of contents policy tracks reading position, bottom of page, and pinned clicks", async () => {
  const out = path.join(repo, "target/tmp/toc-widget");
  rmSync(out, { recursive: true, force: true });
  execFileSync(
    flick,
    ["build", path.join(here, "../src/widgets/Toc.fl"), "--runtime", "rt", "--out-dir", out, "--color", "never"],
    { env: { ...process.env, FLICK_STD_PATH: path.join(repo, "packages/std") } },
  );
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- compiled from Toc.fl
  const toc = (await import(pathToFileURL(path.join(out, "Toc.js")).href)) as TocModule;

  assert.equal(toc.margin, 24);
  assert.equal(
    toc.active_heading({ headings: [], line: 108, viewport_height: 900, at_bottom: false, pinned: "" }),
    "",
  );

  // At the top of the page, before any heading crosses the reading line, Overview (`_top`) is active.
  assert.equal(
    toc.active_heading({
      headings: [
        { id: "_top", top: 148 },
        { id: "объявление", top: 420 },
        { id: "ограничения", top: 1400 },
      ],
      line: 108,
      viewport_height: 900,
      at_bottom: false,
      pinned: "",
    }),
    "_top",
  );

  // Scrolling down selects the last heading at or above the reading line, including nested subsections.
  assert.equal(
    toc.active_heading({
      headings: [
        { id: "_top", top: -520 },
        { id: "объявление", top: -140 },
        { id: "уточнение-типа-в-ветви", top: 84 },
        { id: "равенство-типов", top: 360 },
      ],
      line: 108,
      viewport_height: 900,
      at_bottom: false,
      pinned: "",
    }),
    "уточнение-типа-в-ветви",
  );

  // At the bottom of a scrolled page, a short final section that cannot reach the reading line still activates.
  assert.equal(
    toc.active_heading({
      headings: [
        { id: "_top", top: -2400 },
        { id: "индексы-строк", top: 180 },
        { id: "ограничения", top: 520 },
      ],
      line: 108,
      viewport_height: 900,
      at_bottom: true,
      pinned: "",
    }),
    "ограничения",
  );

  // Clicking a penultimate heading near the bottom keeps that clicked heading active until the reader scrolls away.
  assert.equal(
    toc.active_heading({
      headings: [
        { id: "_top", top: -2400 },
        { id: "индексы-строк", top: 180 },
        { id: "ограничения", top: 520 },
      ],
      line: 108,
      viewport_height: 900,
      at_bottom: true,
      pinned: "индексы-строк",
    }),
    "индексы-строк",
  );

  // An unknown hash does not override scroll tracking.
  assert.equal(
    toc.active_heading({
      headings: [
        { id: "_top", top: -200 },
        { id: "объявление", top: 60 },
      ],
      line: 108,
      viewport_height: 900,
      at_bottom: false,
      pinned: "missing",
    }),
    "объявление",
  );

  const settled: Snapshot = {
    headings: [{ id: "_top", top: -2400 }, { id: "penultimate", top: 180 }, { id: "last", top: 520 }],
    line: 108,
    viewport_height: 900,
    at_bottom: true,
    pinned: "penultimate",
  };
  assert.equal(toc.settle_pin(settled), "penultimate");
  assert.equal(toc.settle_pin({ ...settled, pinned: "last" }), "last");
  assert.equal(toc.settle_pin({ ...settled, pinned: "_top" }), "");
  assert.equal(toc.settle_pin({
    ...settled,
    headings: [{ id: "_top", top: 148 }, { id: "last", top: 3000 }],
    at_bottom: false,
    pinned: "last",
  }), "");
  assert.equal(toc.settle_pin({
    ...settled,
    headings: [{ id: "_top", top: -2400 }, { id: "last", top: 84 }],
    at_bottom: false,
    pinned: "last",
  }), "last");

  assert.equal(toc.release_pin({ jumping: true, pinned_y: 0, scroll_y: 1200 }), false);
  assert.equal(toc.release_pin({ jumping: false, pinned_y: 1200, scroll_y: 1201 }), false);
  assert.equal(toc.release_pin({ jumping: false, pinned_y: 1200, scroll_y: 1160 }), true);
});
