// OpenAPI 3.1 schema traversal, consumer openness inspection, and minimal
// synthetic JSON exchange synthesis for tools/http-compat.
import { resolveJsonRef } from "./export.mjs";

/** Dereference internal `#/...` `$ref` chains with cycle protection. */
export function derefSchema(spec, schema, seen = new Set()) {
  let cur = schema;
  while (cur && typeof cur === "object" && typeof cur.$ref === "string") {
    if (seen.has(cur.$ref)) break;
    seen.add(cur.$ref);
    const next = resolveJsonRef(spec, cur.$ref);
    if (next === undefined) break;
    cur = next;
  }
  return cur;
}

/** Look up an operation object in `spec` by `(route, method)`. */
export function getOperation(spec, route, method) {
  if (!spec?.paths || !route || !method) return null;
  const pathItem = spec.paths[route];
  if (!pathItem || typeof pathItem !== "object") return null;
  return pathItem[method.toLowerCase()] ?? null;
}

/** Extract the primary JSON (or first) schema from a `content` map. */
export function getContentSchema(contentObj) {
  if (!contentObj || typeof contentObj !== "object") return null;
  const preferred = contentObj["application/json"] ?? Object.values(contentObj)[0];
  return preferred?.schema ?? null;
}

export function getRequestSchema(spec, route, method) {
  const op = getOperation(spec, route, method);
  return getContentSchema(op?.requestBody?.content);
}

export function getResponseSchema(spec, route, method, status) {
  const op = getOperation(spec, route, method);
  if (!op?.responses) return null;
  const resp = op.responses[String(status)];
  return getContentSchema(resp?.content);
}

/** Return the primary 2xx success status declared for an operation, if any. */
export function getPrimarySuccessStatus(op) {
  for (const key of Object.keys(op?.responses ?? {})) {
    if (/^2\d\d$/.test(key)) return Number(key);
  }
  return null;
}

/**
 * Flatten a schema's immediate `anyOf` / `oneOf` / `allOf` branches (resolving
 * `$ref`s) into concrete candidate schemas.
 */
export function expandSchemaBranches(spec, schema, seen = new Set()) {
  const resolved = derefSchema(spec, schema);
  if (!resolved || typeof resolved !== "object") return [];
  if (seen.has(resolved)) return [];
  seen.add(resolved);

  const branches = [];
  let hadCombinator = false;
  for (const kw of ["anyOf", "oneOf", "allOf"]) {
    if (Array.isArray(resolved[kw])) {
      hadCombinator = true;
      for (const member of resolved[kw]) {
        branches.push(...expandSchemaBranches(spec, member, seen));
      }
    }
  }
  if (!hadCombinator || resolved.type === "object" || resolved.properties) {
    branches.unshift(resolved);
  }
  return branches;
}

/**
 * Convert an oasdiff slash-separated path (e.g. `articles/items/extra` or
 * `item/anyOf[subschema #1]/x`) into a concise JSON field path
 * (`articles[].extra`, `item.x`), using `rootSchema` (when available) to tell
 * an array element step (`items`) apart from an object property literally named
 * `"items"`.
 */
export function formatFieldPath(rawPath, spec = null, rootSchema = null) {
  if (!rawPath) return null;
  const segments = rawPath.split("/").filter(Boolean);
  let curSchemas = spec && rootSchema ? [derefSchema(spec, rootSchema)].filter(Boolean) : [];
  let out = "";

  for (let i = 0; i < segments.length; i++) {
    const seg = segments[i];
    const subMatch = /^(anyOf|oneOf|allOf)\[subschema #(\d+)\]$/.exec(seg);
    if (subMatch) {
      if (spec && curSchemas.length > 0) {
        const keyword = subMatch[1];
        const idx = Number(subMatch[2]) - 1;
        const next = [];
        for (const node of curSchemas) {
          const list = derefSchema(spec, node)?.[keyword];
          if (Array.isArray(list)) {
            if (list[idx] !== undefined) next.push(derefSchema(spec, list[idx]));
            else for (const m of list) next.push(derefSchema(spec, m));
          }
        }
        curSchemas = next.filter(Boolean);
      }
      continue;
    }

    if (seg === "items") {
      let treatedAsProperty = false;
      let treatedAsArray = false;
      const nextProp = [];
      const nextArr = [];
      if (spec && curSchemas.length > 0) {
        for (const node of curSchemas) {
          for (const branch of expandSchemaBranches(spec, node)) {
            if (branch.properties && "items" in branch.properties) {
              treatedAsProperty = true;
              nextProp.push(derefSchema(spec, branch.properties.items));
            } else if (branch.type === "array" || branch.items || branch.prefixItems) {
              treatedAsArray = true;
              if (branch.items && typeof branch.items === "object") nextArr.push(derefSchema(spec, branch.items));
            }
          }
        }
      }
      const isArrayStep = treatedAsArray && !treatedAsProperty
        ? true
        : treatedAsProperty
          ? false
          : i > 0 && i < segments.length - 1;
      if (isArrayStep) {
        out += "[]";
        curSchemas = nextArr.filter(Boolean);
      } else {
        out = out ? `${out}.items` : "items";
        curSchemas = nextProp.filter(Boolean);
      }
      continue;
    }

    out = out ? `${out}.${seg}` : seg;
    if (spec && curSchemas.length > 0) {
      const next = [];
      for (const node of curSchemas) {
        for (const branch of expandSchemaBranches(spec, node)) {
          if (branch.properties && seg in branch.properties) {
            next.push(derefSchema(spec, branch.properties[seg]));
          }
        }
      }
      curSchemas = next.filter(Boolean);
    }
  }
  return out || rawPath;
}

/**
 * Follow `rawPropertyPath`'s parent segments inside `consumerRootSchema` (of
 * `consumerSpec`) and determine whether the receiving consumer object rejects
 * unknown keys (`additionalProperties === false`).
 */
export function inspectConsumerParentOpenness(consumerSpec, consumerRootSchema, rawPropertyPath) {
  if (!consumerRootSchema) {
    return { resolved: false, closed: true, parentSchemas: [] };
  }
  const segments = rawPropertyPath ? rawPropertyPath.split("/").filter(Boolean) : [];
  const parentSegments = segments.slice(0, -1);

  let current = [derefSchema(consumerSpec, consumerRootSchema)].filter(Boolean);

  for (const seg of parentSegments) {
    const next = [];
    const subMatch = /^(anyOf|oneOf|allOf)\[subschema #(\d+)\]$/.exec(seg);

    for (const node of current) {
      const resolved = derefSchema(consumerSpec, node);
      if (!resolved || typeof resolved !== "object") continue;

      if (seg === "items") {
        for (const branch of expandSchemaBranches(consumerSpec, resolved)) {
          if (branch.properties && "items" in branch.properties) {
            next.push(derefSchema(consumerSpec, branch.properties.items));
          } else if (branch.items && typeof branch.items === "object") {
            next.push(derefSchema(consumerSpec, branch.items));
          } else if (Array.isArray(branch.prefixItems)) {
            for (const item of branch.prefixItems) next.push(derefSchema(consumerSpec, item));
          }
        }
        continue;
      }

      if (subMatch) {
        const keyword = subMatch[1];
        const idx = Number(subMatch[2]) - 1;
        const list = resolved[keyword];
        if (Array.isArray(list)) {
          if (list[idx] !== undefined) next.push(derefSchema(consumerSpec, list[idx]));
          for (let i = 0; i < list.length; i++) {
            if (i === idx) continue;
            const member = derefSchema(consumerSpec, list[i]);
            if (member && typeof member === "object" && (member.type === "object" || member.properties)) {
              next.push(member);
            }
          }
        }
        continue;
      }

      for (const branch of expandSchemaBranches(consumerSpec, resolved)) {
        if (branch.properties && seg in branch.properties) {
          next.push(derefSchema(consumerSpec, branch.properties[seg]));
        }
      }
    }

    current = next.filter(Boolean);
    if (current.length === 0) {
      return { resolved: false, closed: true, parentSchemas: [] };
    }
  }

  const objectParents = [];
  for (const node of current) {
    for (const branch of expandSchemaBranches(consumerSpec, node)) {
      if (branch && typeof branch === "object" && (branch.type === "object" || branch.properties)) {
        objectParents.push(branch);
      }
    }
  }

  if (objectParents.length === 0) {
    return { resolved: false, closed: true, parentSchemas: [] };
  }
  const closed = objectParents.some((s) => s.additionalProperties === false);
  return { resolved: true, closed, parentSchemas: objectParents };
}

/**
 * Synthesize a minimal valid JSON value conforming to `schema` (in `spec`).
 *
 * When `targetSegments` is provided, forces traversal and inclusion of that
 * path (e.g. a 1-element array or an optional property) so the generated wire
 * payload actually exercises the consumer rejection at `targetSegments`.
 */
export function synthesizeValue(spec, schema, { targetSegments = [], omitTarget = false, depth = 0 } = {}) {
  if (depth > 20 || schema === undefined || schema === null) return null;
  const resolved = derefSchema(spec, schema);
  if (!resolved || typeof resolved !== "object") return null;

  if ("const" in resolved) return resolved.const;
  if (Array.isArray(resolved.enum) && resolved.enum.length > 0) return resolved.enum[0];

  const [head, ...rest] = targetSegments;
  const subMatch = head ? /^(anyOf|oneOf|allOf)\[subschema #(\d+)\]$/.exec(head) : null;

  if (Array.isArray(resolved.oneOf) || Array.isArray(resolved.anyOf)) {
    const keyword = Array.isArray(resolved.oneOf) ? "oneOf" : "anyOf";
    const list = resolved[keyword];
    if (subMatch && subMatch[1] === keyword) {
      const idx = Number(subMatch[2]) - 1;
      const chosen = list[idx] ?? list[0];
      return synthesizeValue(spec, chosen, { targetSegments: rest, omitTarget, depth: depth + 1 });
    }
    if (head) {
      for (const member of list) {
        const m = derefSchema(spec, member);
        if (m && typeof m === "object" && (m.type === "object" || m.properties)) {
          if (head === "items" || (m.properties && head in m.properties)) {
            return synthesizeValue(spec, m, { targetSegments, omitTarget, depth: depth + 1 });
          }
        }
      }
    }
    const nonNull = list.find((m) => derefSchema(spec, m)?.type !== "null") ?? list[0];
    return synthesizeValue(spec, nonNull, { targetSegments, omitTarget, depth: depth + 1 });
  }

  if (Array.isArray(resolved.allOf) && resolved.allOf.length > 0) {
    const merged = {};
    for (const part of resolved.allOf) {
      const val = synthesizeValue(spec, part, { targetSegments, omitTarget, depth: depth + 1 });
      if (val && typeof val === "object" && !Array.isArray(val)) Object.assign(merged, val);
    }
    return merged;
  }

  const schemaType = Array.isArray(resolved.type)
    ? (resolved.type.find((t) => t !== "null") ?? resolved.type[0])
    : resolved.type;

  if (schemaType === "object" || resolved.properties) {
    const props = resolved.properties ?? {};
    const required = new Set(Array.isArray(resolved.required) ? resolved.required : []);
    const out = {};
    for (const [key, propSchema] of Object.entries(props)) {
      const isTarget = head === key;
      const isLeafTarget = isTarget && rest.length === 0;
      if (isLeafTarget && omitTarget) {
        continue;
      }
      if (required.has(key) || isTarget) {
        out[key] = synthesizeValue(spec, propSchema, {
          targetSegments: isTarget ? rest : [],
          omitTarget: isTarget ? omitTarget : false,
          depth: depth + 1,
        });
      }
    }
    return out;
  }

  if (schemaType === "array" || resolved.items || resolved.prefixItems) {
    if (Array.isArray(resolved.prefixItems)) {
      return resolved.prefixItems.map((item) => synthesizeValue(spec, item, { depth: depth + 1 }));
    }
    const needItem = (typeof resolved.minItems === "number" && resolved.minItems > 0) || head === "items";
    if (!needItem) return [];
    const count = Math.max(1, typeof resolved.minItems === "number" ? resolved.minItems : 1);
    const items = [];
    for (let i = 0; i < count; i++) {
      items.push(
        synthesizeValue(spec, resolved.items, {
          targetSegments: head === "items" ? rest : [],
          omitTarget: head === "items" ? omitTarget : false,
          depth: depth + 1,
        }),
      );
    }
    return items;
  }

  if (schemaType === "string") {
    if (resolved.format === "email") return "user@example.com";
    if (resolved.pattern === "^-?[0-9]+$") return "0";
    const minLen = typeof resolved.minLength === "number" ? resolved.minLength : 0;
    return minLen > 1 ? "a".repeat(minLen) : minLen === 1 ? "a" : "example";
  }

  if (schemaType === "integer" || schemaType === "number") {
    let val = 0;
    if (typeof resolved.exclusiveMinimum === "number" && val <= resolved.exclusiveMinimum) {
      val = Math.floor(resolved.exclusiveMinimum) + 1;
    }
    if (typeof resolved.minimum === "number" && val < resolved.minimum) {
      val = Math.ceil(resolved.minimum);
    }
    if (typeof resolved.maximum === "number" && val > resolved.maximum) {
      val = Math.floor(resolved.maximum);
    }
    return val;
  }

  if (schemaType === "boolean") return false;
  if (schemaType === "null") return null;
  return null;
}

/** Replace `/users/{id}` templates with concrete sample parameter values. */
function concretizeRoutePath(spec, route, op) {
  if (!route) return "/";
  const pathParams = new Map();
  for (const p of op?.parameters ?? []) {
    if (p.in === "path") {
      const sample = synthesizeValue(spec, p.schema ?? { type: "string" });
      pathParams.set(p.name, String(sample ?? "example"));
    }
  }
  return route.replace(/\{([^}]+)\}/g, (_, name) => encodeURIComponent(pathParams.get(name) ?? "example"));
}

/** Synthesize minimal client request object for `(clientSpec, route, method)`. */
function synthesizeClientRequest(
  clientSpec,
  route,
  method,
  parsed,
  { includeRemovedParam = false, omitBodyTarget = false } = {},
) {
  const clientOp = getOperation(clientSpec, route, method);
  const path = concretizeRoutePath(clientSpec, route, clientOp);
  const query = {};
  const headers = {};
  for (const p of clientOp?.parameters ?? []) {
    const isTargetParam = parsed.paramName === p.name && parsed.paramLocation === p.in;
    if (p.in === "query" && (p.required || (includeRemovedParam && isTargetParam))) {
      query[p.name] = String(synthesizeValue(clientSpec, p.schema ?? { type: "string" }) ?? "example");
    } else if (p.in === "header" && (p.required || (includeRemovedParam && isTargetParam))) {
      headers[p.name] = String(synthesizeValue(clientSpec, p.schema ?? { type: "string" }) ?? "example");
    }
  }

  const reqSchema = getContentSchema(clientOp?.requestBody?.content);
  let body = null;
  if (reqSchema) {
    headers["content-type"] = "application/json";
    const targetSegments =
      parsed.kind === "request" && parsed.rawPropertyPath ? parsed.rawPropertyPath.split("/").filter(Boolean) : [];
    body = synthesizeValue(clientSpec, reqSchema, { targetSegments, omitTarget: omitBodyTarget });
  }
  return { method, path, query, headers, body };
}

/**
 * Synthesize a minimal HTTP exchange `{ request, response }` reproducing a
 * consumer rejection.
 */
export function synthesizeMinimalExchange(clientSpec, serverSpec, parsed, { isRemovedRequest, isMissingRequiredRequest }) {
  const { id, route, method, kind, rawPropertyPath } = parsed;

  if (id.startsWith("api-path-removed") || id.startsWith("api-removed")) {
    const request = synthesizeClientRequest(clientSpec, route, method, parsed);
    return {
      request,
      response: { status: 404, headers: {}, body: null },
    };
  }

  if (kind === "request") {
    const request = synthesizeClientRequest(clientSpec, route, method, parsed, {
      includeRemovedParam: isRemovedRequest,
      omitBodyTarget: isMissingRequiredRequest,
    });
    const issueMessage = isRemovedRequest
      ? "an unknown key"
      : isMissingRequiredRequest
        ? "a missing key"
        : "request does not satisfy server schema";
    return {
      request,
      response: {
        status: 400,
        headers: { "content-type": "application/json" },
        body: {
          error: "BadRequest",
          issues: [{ path: parsed.field ?? "(root)", message: issueMessage }],
        },
      },
    };
  }

  // Response (`success` or `typed_error`): provider = serverSpec, consumer = clientSpec.
  const request = synthesizeClientRequest(clientSpec, route, method, parsed);
  const serverOp = getOperation(serverSpec, route, method);
  const status = parsed.status ?? getPrimarySuccessStatus(serverOp) ?? 200;
  const serverRespSchema = getResponseSchema(serverSpec, route, method, status);
  const targetSegments = rawPropertyPath ? rawPropertyPath.split("/").filter(Boolean) : [];
  const omitTarget = id === "response-property-became-optional";
  const body = serverRespSchema
    ? synthesizeValue(serverSpec, serverRespSchema, { targetSegments, omitTarget })
    : null;

  return {
    request,
    response: {
      status,
      headers: body !== null ? { "content-type": "application/json" } : {},
      body,
    },
  };
}
