// Expressive Code plugin that wraps compilable/runnable `flick` blocks in
// `.flick-code-example` with pre-highlighted `JS` and `Go` panels and
// Playground metadata, leaving plain/broken/signature blocks untouched.
import { createHighlighterCore } from "shiki/core";
import { createJavaScriptRegexEngine } from "shiki/engine/javascript";
import go from "shiki/langs/go.mjs";
import javascript from "shiki/langs/javascript.mjs";

import { toPlaygroundCandidate } from "./examples-compiler.mjs";
import { flickDark, flickLight } from "./src/styles/code-themes.mjs";

let highlighterPromise = null;

const getHighlighter = () => {
  if (highlighterPromise === null) {
    highlighterPromise = createHighlighterCore({
      engine: createJavaScriptRegexEngine(),
      themes: [flickLight, flickDark],
      langs: [javascript, go],
    });
  }
  return highlighterPromise;
};

const highlightPanel = async (code, lang, panel) => {
  const highlighter = await getHighlighter();
  const root = highlighter.codeToHast(code, {
    lang,
    themes: { light: flickLight.name, dark: flickDark.name },
    defaultColor: false,
  });
  const pre = root.children[0];
  pre.properties = {
    className: ["flick-compiled-pre"],
    "data-language": lang,
    tabindex: "0",
  };
  return {
    type: "element",
    tagName: "div",
    properties: {
      className: ["flick-code-panel"],
      "data-panel": panel,
      "data-pagefind-ignore": "",
      hidden: "",
    },
    children: [pre],
  };
};

const staticTabSpan = (label, active) => ({
  type: "element",
  tagName: "span",
  properties: {
    className: active ? ["flick-code-tab", "is-active"] : ["flick-code-tab"],
  },
  children: [{ type: "text", value: label }],
});

const staticBarPlaceholder = (hasJs, hasGo) => {
  const tabs = [staticTabSpan("Flick", true)];
  if (hasJs) tabs.push(staticTabSpan("JS", false));
  if (hasGo) tabs.push(staticTabSpan("Go", false));
  return {
    type: "element",
    tagName: "div",
    properties: {
      className: ["flick-code-bar-slot", "not-content"],
      "data-pagefind-ignore": "",
    },
    children: [
      {
        type: "element",
        tagName: "div",
        properties: { className: ["flick-code-bar"] },
        children: [
          {
            type: "element",
            tagName: "div",
            properties: { className: ["flick-code-tabs"] },
            children: tabs,
          },
        ],
      },
    ],
  };
};

export const flickExamplesPlugin = (examples) => ({
  name: "flick-compiled-examples",
  hooks: {
    postprocessRenderedBlockGroup: async (context) => {
      if (context.renderedGroupContents.length !== 1) return;
      const { codeBlock } = context.renderedGroupContents[0];
      if (codeBlock.language !== "flick") return;
      if (codeBlock.metaOptions.getString("title")) return;

      const key = codeBlock.metaOptions.getString("flickExample");
      const { js, go, playground } = await examples.resolveBlock(key, codeBlock.code);
      if (js === null && go === null && playground === null) return;

      const panels = [
        {
          type: "element",
          tagName: "div",
          properties: {
            className: ["flick-code-panel"],
            "data-panel": "flick",
          },
          children: [context.renderData.groupAst],
        },
      ];
      if (js !== null) {
        panels.push(await highlightPanel(js, "javascript", "js"));
      }
      if (go !== null) {
        panels.push(await highlightPanel(go, "go", "go"));
      }

      const properties = {
        className: ["flick-code-example"],
      };
      if (playground !== null) {
        if (playground === toPlaygroundCandidate(codeBlock.code)) {
          properties["data-playground"] = "auto";
        } else {
          properties["data-playground-source"] = playground;
        }
      }

      context.renderData.groupAst = {
        type: "element",
        tagName: "div",
        properties,
        children: [staticBarPlaceholder(js !== null, go !== null), ...panels],
      };
    },
  },
});
