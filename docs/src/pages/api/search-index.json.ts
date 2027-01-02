import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import type { APIRoute } from "astro";

export const GET: APIRoute = () => {
  const cwd = process.cwd();
  const root = existsSync(path.join(cwd, "astro.config.mjs")) ? cwd : path.join(cwd, "docs");
  const indexPath = path.join(root, ".generated/api-search.json");
  const body = existsSync(indexPath)
    ? readFileSync(indexPath, "utf8")
    : JSON.stringify({ v: 1, m: [], i: [] });
  return new Response(body, {
    headers: { "Content-Type": "application/json; charset=utf-8" },
  });
};
