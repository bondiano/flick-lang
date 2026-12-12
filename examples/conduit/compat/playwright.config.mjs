// Playwright configuration for Conduit compatibility matrix (#1631) and
// live independent-release migration/rollback tests (#1632).
import { join, resolve } from "node:path";
import process from "node:process";

import { defineConfig } from "../client/node_modules/@playwright/test/index.mjs";
import { COMPAT_DIR, DEFAULT_ARTIFACTS_DIR } from "./common.mjs";

const outputDir = process.env.COMPAT_PW_OUTPUT_DIR
  ? resolve(process.env.COMPAT_PW_OUTPUT_DIR)
  : join(DEFAULT_ARTIFACTS_DIR, "pw-results");

const testMatch = process.env.COMPAT_PW_TEST_MATCH
  ? process.env.COMPAT_PW_TEST_MATCH.split(",")
      .map((s) => s.trim())
      .filter(Boolean)
  : ["matrix.spec.mjs"];

const timeout = Number(process.env.COMPAT_PW_TIMEOUT_MS ?? 30_000);

export default defineConfig({
  testDir: COMPAT_DIR,
  testMatch,
  fullyParallel: false,
  workers: 1,
  retries: 0,
  timeout,
  outputDir,
  reporter: "list",
  use: {
    baseURL: process.env.COMPAT_BASE_URL ?? "http://127.0.0.1:8038",
    headless: true,
    launchOptions: process.env.CHROMIUM ? { executablePath: process.env.CHROMIUM } : {},
  },
});
