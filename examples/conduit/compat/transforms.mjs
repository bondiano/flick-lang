// Semantic source transforms for building isolated Conduit compatibility
// releases from unmodified `examples/conduit` sources without line-number patches.
import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";

/** Replace an exact single match, failing loudly on 0 or >1 matches. */
function replaceOnce(text, pattern, replacement, description) {
  const flags = pattern.flags.includes("g") ? pattern.flags : `${pattern.flags}g`;
  const matcher = new RegExp(pattern.source, flags);
  const matches = [...text.matchAll(matcher)];
  if (matches.length !== 1) {
    throw new Error(`Semantic transform failed (${description}): expected 1 match, found ${matches.length}`);
  }
  return text.replace(pattern, replacement);
}

/** Apply a file transformation in-place inside a staged release directory. */
function transformFile(stageDir, relPath, fn) {
  const fullPath = join(stageDir, relPath);
  const before = readFileSync(fullPath, "utf8");
  const after = fn(before);
  if (after === before) {
    throw new Error(`Semantic transform produced no change for ${relPath}`);
  }
  writeFileSync(fullPath, after);
}

/**
 * If a module imports `Conduit.Model` via an explicit exposing list (rather than
 * `exposing (..)`), insert `extraSymbol` beside `TagsBody`.
 */
function ensureModelImport(source, extraSymbol, fileLabel) {
  if (/import\s+Conduit\.Model\s+exposing\s*\(\s*\.\.\s*\)/.test(source)) {
    return source;
  }
  return replaceOnce(
    source,
    /(import\s+Conduit\.Model\s+exposing\s*\([\s\S]*?\bTagsBody\b)(\s*,?)/,
    `$1, ${extraSymbol}$2`,
    `${fileLabel}: import ${extraSymbol} from Conduit.Model`,
  );
}

/** Set `info.version` inside `Conduit.Server.Routes.fl`. */
function setServerApiVersion(stageDir, version) {
  transformFile(stageDir, "server/src/Conduit/Server/Routes.fl", (src) =>
    replaceOnce(
      src,
      /(HttpApi\.info\s*\{[\s\S]*?\bversion\s*=\s*)"[^"]+"/,
      `$1"${version}"`,
      `Routes.fl: set api version to ${version}`,
    ),
  );
}

/**
 * Intentionally incompatible rename: `TagsBody = { items : List String }` on
 * `GET /api/tags` across contract, server, and client.
 */
function applyV2Breaking(stageDir) {
  transformFile(stageDir, "contract/src/Conduit/Model.fl", (src) =>
    replaceOnce(
      src,
      /(type\s+alias\s+TagsBody\s*=\s*\{\s*)tags(\s*:\s*List\s+String\s*\})/,
      "$1items$2",
      "Model.fl: rename TagsBody.tags -> items",
    ),
  );
  transformFile(stageDir, "server/src/Conduit/Server/Publishing.fl", (src) =>
    replaceOnce(
      src,
      /(let\s+tags\s+_\s*=\s*\{\s*)tags(\s*=\s*Articles\.all_tags\s*\(\)\s*\})/,
      "$1items$2",
      "Publishing.fl: rename tags handler record field tags -> items",
    ),
  );
  setServerApiVersion(stageDir, "2.0.0-breaking");
  if (existsSync(join(stageDir, "server/test/Conduit/Server/ApiTest.fl"))) {
    transformFile(stageDir, "server/test/Conduit/Server/ApiTest.fl", (src) =>
      replaceOnce(
        src,
        /(\(send\s*\(asking\s+None\)\s+Api\.Public\.endpoints\.tags\))\.tags\b/,
        "$1.items",
        "ApiTest.fl: read .items from Api.Public.endpoints.tags",
      ),
    );
  }
  transformFile(stageDir, "client/src/Conduit/Client/Home.fl", (src) =>
    replaceOnce(
      src,
      /(\(Session\.call\s*\(Session\.asking\s+None\)\s+Api\.Public\.endpoints\.tags\))\.tags\b/,
      "$1.items",
      "Home.fl: read .items from Api.Public.endpoints.tags",
    ),
  );
}

/**
 * Compatible bridge contract + server: preserves `GET /api/tags` (`{ tags }`)
 * untouched and adds `GET /api/v2/tags` (`{ items : List String }`).
 */
function applyBridgeContractAndServer(stageDir, apiVersion) {
  transformFile(stageDir, "contract/src/Conduit/Model.fl", (src) =>
    replaceOnce(
      src,
      /(type\s+alias\s+TagsBody\s*=\s*\{\s*tags\s*:\s*List\s+String\s*\}\s*\r?\n\s*deriving\s+Schema)/,
      "$1\n\n/// The tags in use under the v2 wire contract.\ntype alias TagsV2Body = { items : List String }\n  deriving Schema",
      "Model.fl: add TagsV2Body",
    ),
  );
  transformFile(stageDir, "contract/src/Conduit/Api.fl", (src) => {
    const withImport = ensureModelImport(src, "TagsV2Body", "Api.fl");
    return replaceOnce(
      withImport,
      /([ \t]*tags\s*:\s*Get\s+Tags\s*\{\s*headers\s*:\s*Credentials\s*\}\s*TagsBody\s*\{\})/,
      '$1\n  tags_v2 : Get "/v2/tags" { headers : Credentials } TagsV2Body {}',
      "Api.fl: add GET /v2/tags endpoint",
    );
  });
  transformFile(stageDir, "server/src/Conduit/Server/Publishing.fl", (src) => {
    const withImport = ensureModelImport(src, "TagsV2Body", "Publishing.fl");
    const sigMatch = /^\s*tags\s*:\s*(.+?)\bTagsBody\s*$/m.exec(withImport);
    if (!sigMatch) {
      throw new Error("Semantic transform failed (Publishing.fl): could not locate `tags : ... TagsBody` signature");
    }
    const tagsV2Sig = `tags_v2 : ${sigMatch[1]}TagsV2Body`;
    return replaceOnce(
      withImport,
      /(let\s+tags\s+_\s*=\s*\{\s*tags\s*=\s*Articles\.all_tags\s*\(\)\s*\})/,
      `$1\n\n/// The tags in use under the v2 wire contract.\n${tagsV2Sig}\nlet tags_v2 _ = { items = Articles.all_tags () }`,
      "Publishing.fl: add tags_v2 handler",
    );
  });
  transformFile(stageDir, "server/src/Conduit/Server/Routes.fl", (src) => {
    const withHandler = replaceOnce(
      src,
      /(\btags\s*=\s*Publishing\.tags)\b/,
      "$1; tags_v2 = Publishing.tags_v2",
      "Routes.fl: wire tags_v2 handler",
    );
    return replaceOnce(
      withHandler,
      /(HttpApi\.info\s*\{[\s\S]*?\bversion\s*=\s*)"[^"]+"/,
      `$1"${apiVersion}"`,
      `Routes.fl: set api version to ${apiVersion}`,
    );
  });
}

/** Point the Conduit browser client at `GET /api/v2/tags` (`{ items }`). */
function applyV2ClientHome(stageDir) {
  transformFile(stageDir, "client/src/Conduit/Client/Home.fl", (src) =>
    replaceOnce(
      src,
      /(\(Session\.call\s*\(Session\.asking\s+None\)\s+Api\.Public\.endpoints\.)tags(\))\.tags\b/,
      "$1tags_v2$2.items",
      "Home.fl: call Api.Public.endpoints.tags_v2 and read .items",
    ),
  );
}

/**
 * Release specifications built from unmodified `examples/conduit` via semantic
 * transforms. Includes the 3 releases exercised by #1631 (`v1`, `v2-breaking`,
 * `v2-bridge`) plus `v2-client` and `v2.1-bridge` ready for #1632 expand/rollback.
 */
export const RELEASE_SPECS = Object.freeze({
  v1: Object.freeze({
    id: "v1",
    description: "Unmodified Conduit v1 (GET /api/tags -> { tags : List String })",
    apiVersion: "1.0.0",
    contractKind: "v1",
    tagsRoute: "/api/tags",
    tagsField: "tags",
    transform: () => {},
  }),
  "v2-breaking": Object.freeze({
    id: "v2-breaking",
    description: "Breaking Conduit v2 (GET /api/tags -> { items : List String })",
    apiVersion: "2.0.0-breaking",
    contractKind: "v2-breaking",
    tagsRoute: "/api/tags",
    tagsField: "items",
    transform: applyV2Breaking,
  }),
  "v2-bridge": Object.freeze({
    id: "v2-bridge",
    description: "Compatible bridge server control (keeps GET /api/tags -> { tags }, adds GET /api/v2/tags -> { items })",
    apiVersion: "2.0.0-bridge",
    contractKind: "v2-bridge",
    tagsRoute: "/api/tags",
    tagsField: "tags",
    transform: (stageDir) => applyBridgeContractAndServer(stageDir, "2.0.0-bridge"),
  }),
  "v2-client": Object.freeze({
    id: "v2-client",
    description: "Bridge-era client cutover (client calls GET /api/v2/tags -> { items })",
    apiVersion: "2.0.0-client",
    contractKind: "v2-bridge",
    tagsRoute: "/api/v2/tags",
    tagsField: "items",
    transform: (stageDir) => {
      applyBridgeContractAndServer(stageDir, "2.0.0-client");
      applyV2ClientHome(stageDir);
    },
  }),
  "v2.1-bridge": Object.freeze({
    id: "v2.1-bridge",
    description: "Next release on the bridge contract (info.version = 2.1.0, rollback floor = v2-bridge)",
    apiVersion: "2.1.0",
    contractKind: "v2-bridge",
    tagsRoute: "/api/v2/tags",
    tagsField: "items",
    transform: (stageDir) => {
      applyBridgeContractAndServer(stageDir, "2.1.0");
      applyV2ClientHome(stageDir);
    },
  }),
});

export const DEFAULT_RELEASE_IDS = Object.freeze(Object.keys(RELEASE_SPECS));
