import assert from "node:assert/strict";
import { test } from "node:test";
import { contentId } from "../scripts/api.mjs";
import {
  assignStdCategory,
  buildSearchIndex,
  computeModuleAnchors,
  summarizeDoc,
} from "../scripts/api-meta.mjs";

test("routes retain existing handwritten slugs and separate generated locales", () => {
  for (const [entry, expected] of [
    ["src/content/docs/handbook/typed-dsl.md", "handbook/typed-dsl"],
    ["src/content/docs/ru/spec/index.md", "ru/spec"],
    [".generated/api/index.md", "api"],
    [".generated/ru/api/http.server.md", "ru/api/http.server"],
  ]) {
    assert.equal(contentId({ entry, data: {} }), expected);
  }
  assert.equal(contentId({ entry: "src/content/docs/a.md", data: { slug: "custom" } }), "custom");
});

test("std categorization places key modules into their expected domains", () => {
  assert.equal(assignStdCategory("List"), "collections");
  assert.equal(assignStdCategory("HashMap"), "collections");
  assert.equal(assignStdCategory("TxRef"), "stm");
  assert.equal(assignStdCategory("Duration"), "time");
  assert.equal(assignStdCategory("Crypto"), "crypto");
  assert.equal(assignStdCategory("FileSystem"), "platform");
  assert.equal(assignStdCategory("Test"), "testing");
  assert.equal(assignStdCategory("UnknownModule"), "other");
});

test("anchors preserve clean value slugs and disambiguate colliding types and sections", () => {
  const anchors = computeModuleAnchors({
    name: "Duration",
    values: [{ name: "duration" }, { name: "types" }],
    types: [{ name: "Duration" }],
    classes: [],
    services: [],
  });
  assert.equal(anchors.values.get("duration"), "duration");
  assert.equal(anchors.values.get("types"), "val-types");
  assert.equal(anchors.types.get("Duration"), "type-duration");
});

test("search index skips hidden modules and summarizes first doc paragraph", () => {
  assert.equal(
    summarizeDoc("First **bold** [link](Option.md) line.\nContinues here.\n\nSecond paragraph."),
    "First bold link line. Continues here.",
  );
  const index = buildSearchIndex({
    schema_version: 1,
    packages: [{ name: "std", modules: ["List", "Sql.Derive"] }],
    modules: [
      {
        name: "List",
        package: "std",
        doc: "Immutable linked lists.\n\n```flick\n[1, 2]\n```",
        hidden: false,
        types: [],
        classes: [],
        services: [],
        values: [
          {
            name: "map",
            signature: { text: "(a -> b) -> List a -> List b", tokens: [] },
            doc: "Applies `f` to every element.",
            hidden: false,
          },
        ],
      },
      {
        name: "Sql.Derive",
        package: "std",
        doc: "Internal plumbing.",
        hidden: true,
        types: [],
        classes: [],
        services: [],
        values: [],
      },
    ],
  });
  assert.equal(index.v, 1);
  assert.equal(index.m.length, 1);
  assert.equal(index.m[0].n, "List");
  assert.equal(index.m[0].c, "collections");
  assert.equal(index.i.length, 1);
  assert.equal(index.i[0].n, "map");
  assert.equal(index.i[0].a, "map");
});
