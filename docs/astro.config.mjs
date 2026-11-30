import flick from "@flick-lang/astro";
import starlight from "@astrojs/starlight";
import { defineConfig } from "astro/config";

import { sidebar } from "./astro.sidebar.mjs";
import { resolveFlickBinary, sharedExamplesCompiler } from "./examples-compiler.mjs";
import { flickBlocks } from "./flick-blocks.mjs";
import { tableCode } from "./table-code.mjs";

const binary = resolveFlickBinary();
const examples = sharedExamplesCompiler();

const tagFlickExample = {
  name: "flick-example-tags",
  code: (node) => {
    if (node.lang !== "flick") return undefined;
    const key = examples.registerMarkdownBlock(node.value, node.meta);
    const suffix = `flickExample="${key}"`;
    const meta = node.meta ? `${node.meta} ${suffix}` : suffix;
    return { ...node, meta };
  },
};

// GitHub Pages serves the site under the repository name.
const site = "https://bondiano.github.io";
const base = "/flick-lang";

const output = {
  // Effect's cyclic modules must keep their execution order across chunks.
  strictExecutionOrder: true,
  codeSplitting: {
    groups: [
      // the playground's editor loads after the page, in chunks of its own; the first group wins
      { name: "codemirror", test: /node_modules[\\/](@codemirror|@lezer|style-mod|w3c-keyname|crelt)[\\/]/ },
      { name: "vendor", test: /node_modules/, maxSize: 400_000 },
    ],
  },
};

export default defineConfig({
  site,
  base,
  output: "static",
  redirects: {
    // Astro adds the base to where a redirect is served, not to where it leads
    "/start/upgrading/": `${base}/handbook/upgrading/`,
    "/ru/start/upgrading/": `${base}/ru/handbook/upgrading/`,
    // Transpile became the playground's JavaScript tab
    "/transpile/": `${base}/play/?tab=js`,
    "/ru/transpile/": `${base}/ru/play/?tab=js`,
    // pages that gave way to the start pages and the reference, and reference pages merged into
    // others: to the section that holds them now, whose anchor the Russian page spells in Russian
    ...Object.fromEntries(
      [
        ["learn/", "start/"],
        ["learn/syntax/", "reference/syntax/"],
        ["learn/flick-and-effect/", "reference/runtime/#effect-coverage", "reference/runtime/#покрытие-effect"],
        ["guides/", "start/"],
        ["ecosystem/", "start/getting-started/"],
        ["reference/grammar/", "reference/syntax/"],
        ["reference/keywords/", "reference/syntax/#keywords", "reference/syntax/#ключевые-слова"],
        ["reference/operators/", "reference/numbers/#operators", "reference/numbers/#операторы"],
        ["reference/type-equality/", "reference/gadts/#type-equality", "reference/gadts/#равенство-типов"],
        ["reference/row-indices/", "reference/gadts/#row-indices", "reference/gadts/#индексы-строк"],
        ["reference/effect-surface/", "reference/runtime/#effect-coverage", "reference/runtime/#покрытие-effect"],
      ].flatMap(([from, to, ru = to]) => [
        [`/${from}`, `${base}/${to}`],
        [`/ru/${from}`, `${base}/ru/${ru}`],
      ]),
    ),
  },
  vite: {
    environments: {
      client: { build: { rolldownOptions: { output } } },
    },
    worker: {
      format: "es",
      rolldownOptions: { output },
    },
    // the playground's preview frame has an opaque origin and loads the runtime as GitHub Pages
    // serves it, to any origin; `astro dev` keeps Vite's narrower default, so try a preview after a build.
    // Vite's own CORS answers a local page with its origin, a copy the cache then refuses the frame.
    preview: { cors: false, headers: { "Access-Control-Allow-Origin": "*" } },
  },
  integrations: [
    flick({ binary }),
    {
      name: "flick-blocks",
      hooks: {
// Sätteri, Astro's Markdown processor, takes mdast and hast plugins as Starlight adds its own
        "astro:config:setup": ({ config }) => {
          const options = config.markdown.processor.options;
          options.mdastPlugins.push(tagFlickExample, flickBlocks);
          (options.hastPlugins ??= []).push(tableCode);
        },
      },
    },
    starlight({
      title: "Flick",
      description: "A language for whole apps, where every function does what it says",
      favicon: "/favicon.ico",
      head: [
        { tag: "link", attrs: { rel: "icon", type: "image/svg+xml", href: `${base}/favicon.svg` } },
        { tag: "link", attrs: { rel: "apple-touch-icon", href: `${base}/apple-touch-icon.png`, sizes: "180x180" } },
        // the query makes link previews that cached the old card by URL fetch the new one
        { tag: "meta", attrs: { property: "og:image", content: `${site}${base}/social.png?v=2` } },
        { tag: "meta", attrs: { property: "og:image:type", content: "image/png" } },
        { tag: "meta", attrs: { property: "og:image:width", content: "1200" } },
        { tag: "meta", attrs: { property: "og:image:height", content: "630" } },
        { tag: "meta", attrs: { property: "og:image:alt", content: "Flick: functions that do what they say." } },
        { tag: "meta", attrs: { name: "twitter:image", content: `${site}${base}/social.png?v=2` } },
        { tag: "meta", attrs: { name: "twitter:image:alt", content: "Flick: functions that do what they say." } },
      ],
      disable404Route: true,
      defaultLocale: "root",
      locales: {
        root: { label: "English", lang: "en" },
        ru: { label: "Русский" },
      },
      sidebar,
      customCss: ["./src/styles/custom.css"],
      routeMiddleware: "./src/routeData.ts",
      components: {
        Header: "./src/components/Header.astro",
        PageTitle: "./src/components/PageTitle.astro",
        PageFrame: "./src/components/DocFrame.astro",
        Sidebar: "./src/components/Sidebar.astro",
        ThemeProvider: "./src/components/ThemeInit.astro",
        TableOfContents: "./src/components/TableOfContents.astro",
        MobileTableOfContents: "./src/components/MobileTableOfContents.astro",
      },
      social: [{ icon: "github", label: "GitHub", href: "https://github.com/bondiano/flick-lang" }],
      editLink: { baseUrl: "https://github.com/bondiano/flick-lang/edit/main/docs/" },
      expressiveCode: {},
    }),
  ],
});
