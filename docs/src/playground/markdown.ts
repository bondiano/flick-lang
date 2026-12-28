// Compiler Markdown adapters for CodeMirror DOM tooltips and Flick `Ui` trees.
// Never interpret documentation as raw HTML.
import { fromMarkdown } from "mdast-util-from-markdown";
import type { Definition, Nodes } from "mdast";
import { highlight } from "./highlight.ts";
import type { Markup } from "./markdown-lazy.ts";

const isSafeUrl = (value: string): boolean =>
  !/[\\\u0000-\u0020\u007f]/u.test(value) && !value.startsWith("//") &&
  (!value.includes(":") || /^https?:\/\//iu.test(value));

const collectDefinitions = (root: Nodes): Map<string, Definition> => {
  const definitions = new Map<string, Definition>();
  const collect = (node: Nodes): void => {
    if (node.type === "definition" && !definitions.has(node.identifier)) definitions.set(node.identifier, node);
    if ("children" in node) for (const child of node.children) collect(child);
  };
  collect(root);
  return definitions;
};

/** Render compiler documentation as a DOM element for CodeMirror tooltips. */
export const renderMarkdown = (markdown: string, document: Document): HTMLElement => {
  const tree = fromMarkdown(markdown);
  const definitions = collectDefinitions(tree);
  const render = (node: Nodes): Node => {
    if (node.type === "text" || node.type === "html") return document.createTextNode(node.value);
    if (node.type === "image" || node.type === "imageReference") return document.createTextNode(node.alt ?? "");
    if (node.type === "definition") return document.createTextNode("");
    if (node.type === "code" || node.type === "inlineCode") {
      const code = document.createElement("code");
      const language = node.type === "inlineCode" ? "" : node.lang;
      if (language === "flick" || language === "javascript" || language === "js" || language === "typescript" || language === "ts") {
        const lang = language === "flick" ? "flick" : language === "typescript" || language === "ts" ? "typescript" : "javascript";
        try {
          for (const token of highlight(node.value, lang)) {
            const span = document.createElement("span");
            if (token.class_name) span.className = token.class_name;
            span.textContent = token.text;
            code.append(span);
          }
        } catch {
          code.textContent = node.value;
        }
      } else code.textContent = node.value;
      if (node.type === "inlineCode") return code;
      const pre = document.createElement("pre");
      pre.append(code);
      return pre;
    }
    const tag = node.type === "paragraph" ? "p"
      : node.type === "strong" ? "strong"
      : node.type === "emphasis" ? "em"
      : node.type === "heading" ? `h${node.depth}`
      : node.type === "list" ? (node.ordered ? "ol" : "ul")
      : node.type === "listItem" ? "li"
      : node.type === "blockquote" ? "blockquote"
      : node.type === "break" ? "br"
      : node.type === "thematicBreak" ? "hr"
      : node.type === "link" || node.type === "linkReference" ? "a" : "div";
    const dom = document.createElement(tag);
    if (node.type === "list" && node.ordered && node.start !== null && node.start !== undefined) dom.setAttribute("start", String(node.start));
    if (node.type === "link" || node.type === "linkReference") {
      const link = node.type === "link" ? node : definitions.get(node.identifier);
      if (link !== undefined && isSafeUrl(link.url)) dom.setAttribute("href", link.url);
      if (link?.title) dom.setAttribute("title", link.title);
    }
    if ("children" in node) for (const child of node.children) dom.append(render(child));
    return dom;
  };
  const result = document.createElement("div");
  result.className = "fp-hover";
  for (const node of tree.children) result.append(render(node));
  return result;
};

/** Render compiler documentation as an inert Flick `Ui` tree with syntax-highlighted code blocks. */
export const markdownToUi = <Ui>({ tag: nodeOf, text: uiText }: Markup<Ui>, markdown: string): Ui => {
  const tree = fromMarkdown(markdown);
  const definitions = collectDefinitions(tree);
  const render = (node: Nodes): Ui => {
    if (node.type === "text" || node.type === "html") return uiText(node.value);
    if (node.type === "image" || node.type === "imageReference") return uiText(node.alt ?? "");
    if (node.type === "definition") return uiText("");
    if (node.type === "code" || node.type === "inlineCode") {
      const language = node.type === "inlineCode" ? "" : node.lang;
      let children: ReadonlyArray<Ui>;
      if (language === "flick" || language === "javascript" || language === "js" || language === "typescript" || language === "ts") {
        const lang = language === "flick" ? "flick" : language === "typescript" || language === "ts" ? "typescript" : "javascript";
        try {
          children = highlight(node.value, lang).map((token) =>
            token.class_name
              ? nodeOf("span")([["class", token.class_name]])([uiText(token.text)])
              : uiText(token.text),
          );
        } catch {
          children = [uiText(node.value)];
        }
      } else {
        children = [uiText(node.value)];
      }
      const codeEl = nodeOf("code")([])(children);
      return node.type === "inlineCode" ? codeEl : nodeOf("pre")([])([codeEl]);
    }
    const tag = node.type === "paragraph" ? "p"
      : node.type === "strong" ? "strong"
      : node.type === "emphasis" ? "em"
      : node.type === "heading" ? `h${node.depth}`
      : node.type === "list" ? (node.ordered ? "ol" : "ul")
      : node.type === "listItem" ? "li"
      : node.type === "blockquote" ? "blockquote"
      : node.type === "break" ? "br"
      : node.type === "thematicBreak" ? "hr"
      : node.type === "link" || node.type === "linkReference" ? "a" : "div";
    const attrs: Record<string, string> = {};
    if (node.type === "list" && node.ordered && node.start !== null && node.start !== undefined) {
      attrs.start = String(node.start);
    }
    if (node.type === "link" || node.type === "linkReference") {
      const link = node.type === "link" ? node : definitions.get(node.identifier);
      if (link !== undefined && isSafeUrl(link.url)) attrs.href = link.url;
      if (link?.title) attrs.title = link.title;
    }
    const children = "children" in node ? node.children.map(render) : [];
    return nodeOf(tag)(Object.entries(attrs))(children);
  };
  return nodeOf("div")([["class", "fp-hover"]])(tree.children.map(render));
};
