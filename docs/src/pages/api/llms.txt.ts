// `/api/llms.txt`: structured index of every official Flick package and public module.
import type { APIRoute } from "astro";
import { loadCatalog, packageMeta, summarizeDoc } from "../../api/catalog.ts";

export const GET: APIRoute = ({ site }) => {
  const catalog = loadCatalog();
  const base = import.meta.env.BASE_URL.replace(/\/$/, "");
  const url = (rel: string): string => new URL(`${base}/${rel}`, site).href;

  const lines: string[] = [
    "# Flick Package API",
    "",
    "> Generated from `flick doc --std --format json` across Flick core, std, and official packages.",
    "",
    `- [API Reference](${url("api/")})`,
  ];

  for (const pkg of catalog.packagesOrdered) {
    const meta = packageMeta(pkg.name);
    lines.push("", `## ${pkg.name} — ${meta.en}`, "", meta.descEn, "");
    for (const mod of pkg.modules) {
      const summary = summarizeDoc(mod.doc);
      const suffix = summary ? `: ${summary}` : "";
      lines.push(`- [${mod.name}](${url(`api/${mod.name.toLowerCase()}/`)})${suffix}`);
    }
  }

  return new Response(`${lines.join("\n")}\n`, {
    headers: { "Content-Type": "text/plain; charset=utf-8" },
  });
};
