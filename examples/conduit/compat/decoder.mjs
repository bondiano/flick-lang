// Closed OpenAPI 3.1 response decoder mirroring Flick's strict JSON codecs
// (`additionalProperties: false`, required fields, and declared typed errors).

function resolveRef(doc, ref) {
  if (typeof ref !== "string" || !ref.startsWith("#/")) return undefined;
  let cur = doc;
  for (const raw of ref.slice(2).split("/")) {
    const seg = raw.replaceAll("~1", "/").replaceAll("~0", "~");
    if (cur === null || typeof cur !== "object" || !(seg in cur)) return undefined;
    cur = cur[seg];
  }
  return cur;
}

function derefSchema(doc, schema, seen = new Set()) {
  if (!schema || typeof schema !== "object") return schema;
  if (typeof schema.$ref === "string") {
    if (seen.has(schema.$ref)) return schema;
    const target = resolveRef(doc, schema.$ref);
    if (!target) return schema;
    const next = new Set(seen);
    next.add(schema.$ref);
    return derefSchema(doc, target, next);
  }
  return schema;
}

function matchesPrimitiveType(value, typeName) {
  switch (typeName) {
    case "null":
      return value === null;
    case "boolean":
      return typeof value === "boolean";
    case "integer":
      return typeof value === "number" && Number.isInteger(value);
    case "number":
      return typeof value === "number" && Number.isFinite(value);
    case "string":
      return typeof value === "string";
    case "array":
      return Array.isArray(value);
    case "object":
      return value !== null && typeof value === "object" && !Array.isArray(value);
    default:
      return true;
  }
}

/**
 * Validate a wire JSON payload against a closed OpenAPI 3.1 schema, reporting
 * Flick closed-decoder issues (`<key>: an unknown key`, `<key>: a missing key`).
 */
export function validateAgainstSchema(doc, rawSchema, value, path = "", issues = []) {
  const schema = derefSchema(doc, rawSchema);
  if (!schema || typeof schema !== "object") return issues;

  if (Array.isArray(schema.anyOf) && schema.anyOf.length > 0) {
    const branchIssues = schema.anyOf.map((branch) => validateAgainstSchema(doc, branch, value, path, []));
    if (branchIssues.some((b) => b.length === 0)) return issues;
    issues.push(...branchIssues[0]);
    return issues;
  }
  if (Array.isArray(schema.oneOf) && schema.oneOf.length > 0) {
    const branchIssues = schema.oneOf.map((branch) => validateAgainstSchema(doc, branch, value, path, []));
    if (branchIssues.some((b) => b.length === 0)) return issues;
    issues.push(...branchIssues[0]);
    return issues;
  }

  if (schema.type !== undefined) {
    const allowed = Array.isArray(schema.type) ? schema.type : [schema.type];
    if (!allowed.some((t) => matchesPrimitiveType(value, t))) {
      issues.push(`${path || "$"}: expected ${allowed.join(" | ")}`);
      return issues;
    }
    if (value === null) return issues;
  }

  if (Array.isArray(value) && schema.items && typeof schema.items === "object") {
    for (let i = 0; i < value.length; i++) {
      validateAgainstSchema(doc, schema.items, value[i], path ? `${path}[${i}]` : `[${i}]`, issues);
    }
    return issues;
  }

  if (value !== null && typeof value === "object" && !Array.isArray(value)) {
    const props = schema.properties && typeof schema.properties === "object" ? schema.properties : {};
    const required = Array.isArray(schema.required) ? schema.required : [];

    for (const key of Object.keys(value)) {
      const childPath = path ? `${path}.${key}` : key;
      if (Object.prototype.hasOwnProperty.call(props, key)) {
        validateAgainstSchema(doc, props[key], value[key], childPath, issues);
      } else if (schema.additionalProperties === false) {
        issues.push(`${childPath}: an unknown key`);
      } else if (schema.additionalProperties && typeof schema.additionalProperties === "object") {
        validateAgainstSchema(doc, schema.additionalProperties, value[key], childPath, issues);
      }
    }

    for (const reqKey of required) {
      if (!Object.prototype.hasOwnProperty.call(value, reqKey)) {
        const childPath = path ? `${path}.${reqKey}` : reqKey;
        issues.push(`${childPath}: a missing key`);
      }
    }
  }

  return issues;
}

export function findClientOperation(doc, method, pathname) {
  const m = method.toLowerCase();
  if (doc.paths?.[pathname]?.[m]) {
    return { routeTemplate: pathname, operation: doc.paths[pathname][m] };
  }
  const actualSegs = pathname.split("/").filter(Boolean);
  for (const [template, pathItem] of Object.entries(doc.paths ?? {})) {
    if (!pathItem?.[m]) continue;
    const tplSegs = template.split("/").filter(Boolean);
    if (tplSegs.length !== actualSegs.length) continue;
    const matches = tplSegs.every((seg, i) => (seg.startsWith("{") && seg.endsWith("}")) || seg === actualSegs[i]);
    if (matches) return { routeTemplate: template, operation: pathItem[m] };
  }
  return null;
}

export function evaluateClientDecoder(clientSpec, clientId, method, pathname, status, parsedBody) {
  const found = findClientOperation(clientSpec, method, pathname);
  if (!found) {
    return {
      ok: false,
      kind: "unknown_operation",
      status,
      issues: [`${method} ${pathname}: not declared in client contract ${clientId}`],
    };
  }
  const responseDef = found.operation.responses?.[String(status)];
  if (!responseDef) {
    return {
      ok: false,
      kind: "undeclared_status",
      status,
      routeTemplate: found.routeTemplate,
      issues: [`status ${status} is not declared for ${method} ${found.routeTemplate}`],
    };
  }
  const schema = responseDef.content?.["application/json"]?.schema;
  if (!schema) {
    return {
      ok: true,
      kind: status >= 400 ? "decoded_typed_error" : "decoded_empty_success",
      status,
      routeTemplate: found.routeTemplate,
      issues: [],
    };
  }
  const issues = validateAgainstSchema(clientSpec, schema, parsedBody, "", []);
  if (issues.length === 0) {
    return {
      ok: true,
      kind: status >= 400 ? "decoded_typed_error" : "decoded_success",
      status,
      routeTemplate: found.routeTemplate,
      issues: [],
    };
  }
  return {
    ok: false,
    kind: "decode_mismatch",
    status,
    routeTemplate: found.routeTemplate,
    issues,
  };
}

export function parseJsonOrText(raw) {
  if (!raw) return null;
  try {
    return JSON.parse(raw);
  } catch {
    return raw;
  }
}
