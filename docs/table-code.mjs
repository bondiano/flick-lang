// A short piece of inline code in a table cell, such as `[A-Za-z0-9_]*`, should not break at its
// hyphens when the table narrows; a long command line still has to wrap. CSS cannot tell the two
// apart, so this HAST plugin for Sätteri marks the short ones with the class `nowrap`.

const LIMIT = 40;

const text = (node) => (node.type === "text" ? node.value : (node.children ?? []).map(text).join(""));

/** A copy of `node` with its short `code` elements marked. */
const marked = (node) => {
  if (node.type !== "element") return node;
  if (node.tagName === "code" && text(node).length <= LIMIT) {
    const names = node.properties?.className ?? [];
    return { ...node, properties: { ...node.properties, className: [...[names].flat(), "nowrap"] } };
  }
  return { ...node, children: node.children.map(marked) };
};

/** The plugin: each table cell comes back with its short code marked. */
export const tableCode = {
  name: "table-code",
  element: { filter: ["td", "th"], visit: (node) => marked(node) },
};
