// Safe Markdown + Shiki code rendering for API documentation pages.
// Module-overview examples receive full `Flick | JS | Go | Playground` tabs via
// `sharedExamplesCompiler()`. Per-item examples render lightweight pre-highlighted
// Flick panels with delegated `Copy` and `Open in Playground` controls.
import { fromMarkdown } from "mdast-util-from-markdown";
import type { Definition, Nodes } from "mdast";
import { createHighlighterCore } from "shiki/core";
import type { LanguageRegistration } from "shiki/core";
import { createJavaScriptRegexEngine } from "shiki/engine/javascript";
import go from "shiki/langs/go.mjs";
import javascript from "shiki/langs/javascript.mjs";
import toml from "shiki/langs/toml.mjs";
import typescript from "shiki/langs/typescript.mjs";

import grammar from "../../../editors/vscode/syntaxes/flick.tmLanguage.json";
import flnGrammar from "../../../editors/vscode/syntaxes/fln.tmLanguage.json";
import {
  isSkippedFenceMeta,
  sharedExamplesCompiler,
  toPlaygroundCandidate,
  unhideSource,
  visibleSource,
} from "../../examples-compiler.mjs";
import { flickDark, flickLight } from "../styles/code-themes.mjs";
import { type IndexedCatalog, moduleHref } from "./catalog.ts";

const highlighterPromise = createHighlighterCore({
  engine: createJavaScriptRegexEngine(),
  themes: [flickLight, flickDark],
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- editor grammars are TextMate grammars
  langs: [
    { ...grammar, name: "flick" } as LanguageRegistration,
    { ...flnGrammar, name: "fln" } as LanguageRegistration,
    javascript,
    typescript,
    go,
    toml,
  ],
});

const SUPPORTED_LANGS = new Set(["flick", "fln", "javascript", "js", "typescript", "ts", "go", "toml"]);

const normalizeLang = (lang: string | null | undefined): string => {
  const lower = (lang ?? "").toLowerCase();
  if (lower === "js") return "javascript";
  if (lower === "ts") return "typescript";
  return lower;
};

export const escapeHtml = (value: string): string =>
  value
    .replaceAll("&", "&amp;")
    .replaceAll("<", "&lt;")
    .replaceAll(">", "&gt;")
    .replaceAll('"', "&quot;")
    .replaceAll("'", "&#39;");

const escapeAttr = (value: string): string =>
  escapeHtml(value).replaceAll("\n", "&#10;").replaceAll("\r", "");

const isSafeHref = (url: string): boolean =>
  !/[\\\u0000-\u0020\u007f]/u.test(url) &&
  !url.startsWith("//") &&
  (!url.includes(":") || /^(?:https?|mailto):/iu.test(url));

const rewriteApiHref = (
  rawUrl: string,
  catalog: IndexedCatalog,
  base: string,
  ru: boolean,
): string | null => {
  if (!isSafeHref(rawUrl)) return null;
  if (/^(?:https?|mailto):/iu.test(rawUrl) || rawUrl.startsWith("/") || rawUrl.startsWith("#")) {
    return rawUrl;
  }
  const mdMatch = /^([^#?]+)\.md(#.*)?$/i.exec(rawUrl);
  if (mdMatch) {
    const targetName = mdMatch[1];
    const fragment = mdMatch[2] ?? "";
    const targetMod = catalog.byName.get(targetName) ?? catalog.bySlug.get(targetName.toLowerCase());
    if (targetMod) {
      return `${moduleHref(base, ru, targetMod.name)}${fragment}`;
    }
  }
  return rawUrl;
};

const highlightCode = async (code: string, rawLang: string | null | undefined): Promise<string> => {
  const lang = normalizeLang(rawLang);
  if (!SUPPORTED_LANGS.has(lang)) {
    return `<pre class="api-code-pre"><code>${escapeHtml(code.trimEnd())}</code></pre>`;
  }
  const highlighter = await highlighterPromise;
  return highlighter.codeToHtml(code.trimEnd(), {
    lang,
    themes: { light: flickLight.name, dark: flickDark.name },
    defaultColor: false,
  });
};

/**
 * Wraps a Gleam-style `// => expected` snippet into a runnable `module Main`
 * Playground program that prints each expression result with `Platform.stdout_line`.
 */
export const buildPlaygroundSnippet = (unhidden: string): string => {
  const trimmed = unhidden.trim();
  if (trimmed === "") return "";
  if (
    /^\s*(?:private\s+)?module\s+/m.test(trimmed) ||
    /^\s*(?:let\s+main\b|main\s*:)/m.test(trimmed)
  ) {
    return toPlaygroundCandidate(trimmed);
  }
  const hasArrow = trimmed.split("\n").some((line) => /\/\/\s*=>/.test(line));
  if (!hasArrow) {
    return toPlaygroundCandidate(trimmed);
  }
  const imports: string[] = [];
  const decls: string[] = [];
  const body: string[] = [];
  let inDecl = false;
  let inBinding = false;
  let exprBuf: string[] = [];
  let hasPlatform = false;
  let hasHost = false;

  const flushExpr = (arrowComment?: string) => {
    if (exprBuf.length === 0) return;
    if (exprBuf.length === 1) {
      const comment = arrowComment ? ` ${arrowComment}` : "";
      body.push(`  let _ = ${exprBuf[0]}${comment}`);
    } else {
      body.push("  let _ = (");
      for (const l of exprBuf) body.push(`    ${l}`);
      const comment = arrowComment ? ` ${arrowComment}` : "";
      body.push(`  )${comment}`);
    }
    exprBuf = [];
  };

  for (const line of trimmed.split("\n")) {
    const t = line.trim();
    if (t === "") {
      inDecl = false;
      inBinding = false;
      flushExpr();
      continue;
    }
    if (line.startsWith("import ")) {
      inDecl = false;
      inBinding = false;
      flushExpr();
      if (t === "import Platform" || line.startsWith("import Platform ")) hasPlatform = true;
      if (t === "import Host" || line.startsWith("import Host ")) hasHost = true;
      imports.push(line);
      continue;
    }
    if (inDecl && line.startsWith(" ")) {
      decls.push(line);
      continue;
    }
    inDecl = false;
    if (/^(?:type|opaque|affine|linear|class|service|effect|instance|kind)\s/.test(line)) {
      inBinding = false;
      flushExpr();
      inDecl = true;
      decls.push(line);
      continue;
    }
    const arrowMatch = /^(.*?)\s*(\/\/\s*=>.*)$/.exec(line);
    if (arrowMatch) {
      inBinding = false;
      const before = arrowMatch[1].trimEnd();
      const arrow = arrowMatch[2].trim();
      if (before !== "") exprBuf.push(before);
      flushExpr(arrow);
      continue;
    }
    if (t.startsWith("//")) {
      continue;
    }
    if (inBinding && line.startsWith(" ")) {
      body.push(`  ${line}`);
      continue;
    }
    inBinding = false;
    if (!line.startsWith(" ") && /^(?:let\s|let!\s|rec\s)/.test(line)) {
      flushExpr();
      inBinding = true;
      body.push(`  ${line}`);
      continue;
    }
    exprBuf.push(line);
  }
  flushExpr();

  const headerImports = [
    ...(hasHost ? [] : ["import Host"]),
    ...(hasPlatform ? [] : ["import Platform"]),
    ...imports,
  ];
  const parts = [
    "module Main exposing (main)",
    "",
    ...headerImports,
    ...(decls.length > 0 ? ["", ...decls] : []),
    "",
    "main : Unit ->{Host.Console} Unit",
    "let main () =",
    ...body,
    "  Platform.stdout_line \"ok\"",
  ];
  return `${parts.join("\n")}\n`;
};

const renderOverviewCodeBlock = async (
  rawCode: string,
  rawMeta: string | null | undefined,
  ru: boolean,
): Promise<string> => {
  const skipped = isSkippedFenceMeta(rawMeta);
  const visible = visibleSource(rawCode);
  const unhidden = unhideSource(rawCode);
  const flickHtml = await highlightCode(visible, "flick");

  if (!skipped) {
    const compiler = sharedExamplesCompiler();
    const key = compiler.registerMarkdownBlock(rawCode, rawMeta ?? "");
    const { js, go: goOut, playground } = await compiler.resolveBlock(key, visible);
    if (js !== null || goOut !== null || playground !== null) {
      const tabs = [
        `<span class="flick-code-tab is-active">Flick</span>`,
        js !== null ? `<span class="flick-code-tab">JS</span>` : "",
        goOut !== null ? `<span class="flick-code-tab">Go</span>` : "",
      ].join("");
      const jsPanel =
        js !== null
          ? `<div class="flick-code-panel" data-panel="js" data-pagefind-ignore hidden>${await highlightCode(js, "javascript")}</div>`
          : "";
      const goPanel =
        goOut !== null
          ? `<div class="flick-code-panel" data-panel="go" data-pagefind-ignore hidden>${await highlightCode(goOut, "go")}</div>`
          : "";
      const pgAttr =
        playground !== null
          ? ` data-playground-source="${escapeAttr(playground)}"`
          : "";
      return `<div class="flick-code-example api-overview-example"${pgAttr}><div class="flick-code-bar-slot not-content" data-pagefind-ignore><div class="flick-code-bar"><div class="flick-code-tabs">${tabs}</div></div></div><div class="flick-code-panel" data-panel="flick"><div class="api-shiki-wrap">${flickHtml}</div></div>${jsPanel}${goPanel}</div>`;
    }
  }

  return renderLightweightFlickBlock(visible, unhidden, skipped, flickHtml, ru);
};

const renderLightweightFlickBlock = (
  visible: string,
  unhidden: string,
  skipped: boolean,
  flickHtml: string,
  ru: boolean,
): string => {
  const copyLabel = ru ? "Копировать пример" : "Copy example";
  const playLabel = ru ? "Открыть в песочнице" : "Open in Playground";
  const pgSource = !skipped ? buildPlaygroundSnippet(unhidden) : "";
  const playBtn = pgSource
    ? `<button type="button" class="api-code-btn" data-api-playground="${escapeAttr(pgSource)}" aria-label="${escapeAttr(playLabel)}" title="${escapeAttr(playLabel)}"><svg viewBox="0 0 24 24" width="14" height="14" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M14 5h5v5"/><path d="M10 14 19 5"/><path d="M19 13v5a1 1 0 0 1-1 1H6a1 1 0 0 1-1-1V6a1 1 0 0 1 1-1h5"/></svg><span>${ru ? "Песочница" : "Playground"}</span></button>`
    : "";
  return `<div class="api-example"><div class="api-example-bar" data-pagefind-ignore><span class="api-example-lang">Flick</span><div class="api-example-actions">${playBtn}<button type="button" class="api-code-btn" data-api-copy="${escapeAttr(visible)}" aria-label="${escapeAttr(copyLabel)}" title="${escapeAttr(copyLabel)}"><svg viewBox="0 0 24 24" width="14" height="14" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><rect x="9" y="9" width="10" height="10" rx="1.5"/><path d="M5 15V6a1 1 0 0 1 1-1h9"/></svg><span>${ru ? "Копировать" : "Copy"}</span></button></div></div><div class="api-shiki-wrap">${flickHtml}</div></div>`;
};

const collectDefinitions = (root: Nodes): Map<string, Definition> => {
  const definitions = new Map<string, Definition>();
  const walk = (node: Nodes) => {
    if (node.type === "definition" && !definitions.has(node.identifier)) {
      definitions.set(node.identifier, node);
    }
    if ("children" in node) {
      for (const child of node.children) walk(child);
    }
  };
  walk(root);
  return definitions;
};

/** Splits a GFM pipe-table paragraph into rows if every line is a pipe row and line 2 is a divider. */
const parsePipeTable = (text: string): { headers: string[]; rows: string[][] } | null => {
  const lines = text
    .split("\n")
    .map((l) => l.trim())
    .filter((l) => l.length > 0);
  if (lines.length < 2) return null;
  if (!lines.every((l) => l.includes("|"))) return null;
  const splitRow = (line: string): string[] => {
    const trimmed = line.replace(/^\|/, "").replace(/\|$/, "");
    return trimmed.split("|").map((cell) => cell.trim());
  };
  const divider = splitRow(lines[1]);
  if (divider.length === 0 || !divider.every((c) => /^:?-+:?$/.test(c))) return null;
  const headers = splitRow(lines[0]);
  const rows = lines.slice(2).map(splitRow);
  return { headers, rows };
};

export interface RenderDocOptions {
  readonly catalog: IndexedCatalog;
  readonly base: string;
  readonly ru: boolean;
  readonly mode: "overview" | "item";
}

export const renderApiMarkdown = async (
  markdown: string | undefined,
  options: RenderDocOptions,
): Promise<string> => {
  if (!markdown || markdown.trim() === "") return "";
  const tree = fromMarkdown(markdown);
  const definitions = collectDefinitions(tree);

  const renderInline = async (nodes: ReadonlyArray<Nodes>): Promise<string> => {
    const parts: string[] = [];
    for (const node of nodes) {
      parts.push(await renderNode(node));
    }
    return parts.join("");
  };

  const renderInlineString = async (raw: string): Promise<string> => {
    const sub = fromMarkdown(raw);
    const first = sub.children[0];
    if (first && first.type === "paragraph") {
      return renderInline(first.children);
    }
    return escapeHtml(raw);
  };

  const renderNode = async (node: Nodes): Promise<string> => {
    switch (node.type) {
      case "root":
        return renderInline(node.children);
      case "text":
        return escapeHtml(node.value);
      case "html":
        return escapeHtml(node.value);
      case "break":
        return "<br />";
      case "thematicBreak":
        return "<hr />";
      case "inlineCode":
        return `<code>${escapeHtml(node.value)}</code>`;
      case "strong":
        return `<strong>${await renderInline(node.children)}</strong>`;
      case "emphasis":
        return `<em>${await renderInline(node.children)}</em>`;
      case "blockquote":
        return `<blockquote>${await renderInline(node.children)}</blockquote>`;
      case "list": {
        const tag = node.ordered ? "ol" : "ul";
        const startAttr = node.ordered && node.start != null && node.start !== 1 ? ` start="${node.start}"` : "";
        return `<${tag}${startAttr}>${await renderInline(node.children)}</${tag}>`;
      }
      case "listItem":
        return `<li>${await renderInline(node.children)}</li>`;
      case "heading": {
        // Shift doc headings so they stay nested under the API section hierarchy.
        const depth = Math.min(6, Math.max(options.mode === "overview" ? 3 : 4, node.depth + 1));
        return `<h${depth} class="api-prose-heading">${await renderInline(node.children)}</h${depth}>`;
      }
      case "paragraph": {
        // Detect simple pipe tables (e.g. BigDecimal rounding, complexity tables).
        const rawText = node.children
          .map((child) => {
            if (child.type === "text") return child.value;
            if (child.type === "inlineCode") return `\`${child.value}\``;
            return null;
          })
          .every((v) => v !== null)
          ? node.children
              .map((c) => (c.type === "inlineCode" ? `\`${c.value}\`` : c.type === "text" ? c.value : ""))
              .join("")
          : null;
        if (rawText !== null) {
          const table = parsePipeTable(rawText);
          if (table !== null) {
            const ths = (await Promise.all(table.headers.map(async (h) => `<th>${await renderInlineString(h)}</th>`))).join("");
            const trs = (
              await Promise.all(
                table.rows.map(
                  async (row) =>
                    `<tr>${(await Promise.all(row.map(async (c) => `<td>${await renderInlineString(c)}</td>`))).join("")}</tr>`,
                ),
              )
            ).join("");
            return `<div class="api-table-wrap"><table class="api-table"><thead><tr>${ths}</tr></thead><tbody>${trs}</tbody></table></div>`;
          }
        }
        return `<p>${await renderInline(node.children)}</p>`;
      }
      case "link":
      case "linkReference": {
        const target = node.type === "link" ? node : definitions.get(node.identifier);
        const inner = await renderInline(node.children);
        const href = target ? rewriteApiHref(target.url, options.catalog, options.base, options.ru) : null;
        if (!href) return inner;
        const titleAttr = target?.title ? ` title="${escapeAttr(target.title)}"` : "";
        return `<a href="${escapeAttr(href)}"${titleAttr}>${inner}</a>`;
      }
      case "code": {
        const lang = normalizeLang(node.lang);
        if (lang === "flick") {
          if (options.mode === "overview") {
            return renderOverviewCodeBlock(node.value, node.meta, options.ru);
          }
          const skipped = isSkippedFenceMeta(node.meta);
          const visible = visibleSource(node.value);
          const unhidden = unhideSource(node.value);
          const flickHtml = await highlightCode(visible, "flick");
          return renderLightweightFlickBlock(visible, unhidden, skipped, flickHtml, options.ru);
        }
        const html = await highlightCode(node.value, node.lang);
        return `<div class="api-code-static">${html}</div>`;
      }
      case "definition":
        return "";
      default:
        return "";
    }
  };

  return renderNode(tree);
};
