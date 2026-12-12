// Flick schema-aware bidirectional compatibility evaluator layered over oasdiff.
//
// In every direction, `clientSpec` is oasdiff's base and `serverSpec` is
// oasdiff's revision:
// - Requests:  provider = clientSpec, consumer = serverSpec
// - Successes: provider = serverSpec, consumer = clientSpec (2xx)
// - Errors:    provider = serverSpec, consumer = clientSpec (4xx/5xx)
import {
  derefSchema,
  formatFieldPath,
  getOperation,
  getRequestSchema,
  getResponseSchema,
  inspectConsumerParentOpenness,
  synthesizeMinimalExchange,
  synthesizeValue,
} from "./schema_walk.mjs";

export { derefSchema, formatFieldPath, inspectConsumerParentOpenness, synthesizeValue };

const RESPONSE_PROPERTY_ADDED_RULES = new Set([
  "response-required-property-added",
  "response-optional-property-added",
  "response-required-write-only-property-added",
  "response-optional-write-only-property-added",
]);

const REQUEST_PROPERTY_REMOVED_RULES = new Set([
  "request-property-removed",
  "request-property-removed-before-sunset",
  "request-property-removed-with-deprecation",
]);

const REQUEST_PARAMETER_REMOVED_RULES = new Set([
  "request-parameter-removed",
  "request-parameter-removed-before-sunset",
  "request-parameter-removed-with-deprecation",
]);

const ALWAYS_BREAKING_EVEN_WHEN_DEPRECATED_RULES = new Set([
  "api-path-removed-with-deprecation",
  "api-removed-with-deprecation",
  "response-required-property-removed-with-deprecation",
]);

/** Parse oasdiff change text for status, raw property path, and parameter details. */
export function parseOasdiffChange(change) {
  const id = change.id ?? "";
  const text = change.text ?? "";
  const method = (change.operation ?? "").toUpperCase() || null;
  const route = change.path ?? null;

  let status = null;
  const statusMatch =
    /response with the `(\d{3})` status/.exec(text) ??
    /response with the status `(\d{3})`/.exec(text) ??
    /for the response with the `(\d{3})` status/.exec(text) ??
    /with the `(\d{3})` status/.exec(text) ??
    /status `(\d{3})`/.exec(text);
  if (statusMatch?.[1]) status = Number(statusMatch[1]);

  let rawPropertyPath = null;
  let paramLocation = null;
  let paramName = null;

  const paramMatch =
    /`(path|query|header|cookie)`\s+request\s+parameter\s+`([^`]+)`/.exec(text) ??
    /the\s+`(path|query|header|cookie)`\s+request\s+parameter\s+`([^`]+)`/.exec(text) ??
    /request\s+(path|query|header|cookie)\s+parameter\s+`([^`]+)`/.exec(text);
  if (paramMatch) {
    paramLocation = paramMatch[1];
    paramName = paramMatch[2];
  } else {
    const propMatch =
      /(?:required|optional|write-only|read-only)?\s*(?:request|response)?\s*property\s+`([^`]+)`/.exec(text) ??
      /property\s+`([^`]+)`/.exec(text);
    if (propMatch?.[1]) {
      rawPropertyPath = propMatch[1];
    }
  }

  let kind;
  if (id.startsWith("response-") || id.includes("response-header")) {
    kind = status !== null && status >= 400 ? "typed_error" : "success";
  } else {
    kind = "request";
  }

  const field = formatFieldPath(rawPropertyPath ?? paramName);
  return { id, text, method, route, status, kind, rawPropertyPath, paramLocation, paramName, field };
}

/**
 * Evaluate all `oasdiff` changelog entries for a single deployment direction
 * (`old_client -> new_server` or `new_client -> old_server`).
 *
 * `clientSpec` is always oasdiff's base; `serverSpec` is always oasdiff's revision.
 */
export function evaluateDirection(direction, clientSpec, serverSpec, changes) {
  const breaking = [];
  const compatible = [];
  const unknown = [];

  for (const change of changes) {
    const parsed = parseOasdiffChange(change);
    const { id, method, route, status, kind, rawPropertyPath, paramLocation, paramName } = parsed;
    const oasdiffLevel = change.level ?? 1;

    // Resolve schema-guided field path so a literal property named `"items"` is
    // kept as `items`, while an array-element step becomes `[]`.
    let field = parsed.field;
    if (rawPropertyPath) {
      const schemaOwnerSpec =
        kind === "request"
          ? REQUEST_PROPERTY_REMOVED_RULES.has(id)
            ? clientSpec
            : serverSpec
          : RESPONSE_PROPERTY_ADDED_RULES.has(id)
            ? serverSpec
            : clientSpec;
      const schemaOwnerRoot =
        kind === "request"
          ? getRequestSchema(schemaOwnerSpec, route, method)
          : getResponseSchema(schemaOwnerSpec, route, method, status);
      field = formatFieldPath(rawPropertyPath, schemaOwnerSpec, schemaOwnerRoot);
      parsed.field = field;
    }

    let verdict = "compatible";
    let reason = change.text ?? id;
    let consumerClosed = null;

    if (RESPONSE_PROPERTY_ADDED_RULES.has(id)) {
      const clientRespSchema = getResponseSchema(clientSpec, route, method, status);
      const openness = inspectConsumerParentOpenness(clientSpec, clientRespSchema, rawPropertyPath);
      consumerClosed = openness.closed;
      if (openness.closed) {
        verdict = "breaking";
        reason = `closed consumer rejects unknown response property \`${field}\` (\`${field}: an unknown key\`)`;
      } else {
        verdict = "compatible";
        reason = `open consumer (ignore_extra_fields) ignores extra response property \`${field}\``;
      }
    } else if (REQUEST_PROPERTY_REMOVED_RULES.has(id)) {
      const serverReqSchema = getRequestSchema(serverSpec, route, method);
      const openness = inspectConsumerParentOpenness(serverSpec, serverReqSchema, rawPropertyPath);
      consumerClosed = openness.closed;
      if (openness.closed) {
        verdict = "breaking";
        reason = `closed server decoder rejects unknown request property \`${field}\` sent by client (\`${field}: an unknown key\`)`;
      } else {
        verdict = "compatible";
        reason = `open server decoder (ignore_extra_fields) ignores removed request property \`${field}\``;
      }
    } else if (id === "response-non-success-status-added") {
      if (status === 400) {
        verdict = "compatible";
        reason = "standard 400 BadRequest decode error response";
      } else {
        verdict = "breaking";
        reason = `server added undeclared typed error status \`${status}\` that the client does not handle`;
      }
    } else if (REQUEST_PARAMETER_REMOVED_RULES.has(id)) {
      if (paramLocation === "header") {
        verdict = "compatible";
        reason = `Flick servers ignore extra request header \`${paramName}\``;
      } else if (paramLocation === "query") {
        const serverOp = getOperation(serverSpec, route, method);
        const serverHasQueryParams = (serverOp?.parameters ?? []).some((p) => p.in === "query");
        if (serverHasQueryParams) {
          verdict = "breaking";
          reason = `server query decoder rejects unknown query parameter \`${paramName}\` (\`${paramName}: an unknown key\`)`;
        } else {
          verdict = "compatible";
          reason = `server declares no query codec (Unit) and ignores query parameter \`${paramName}\``;
        }
      } else {
        verdict = "breaking";
        reason = `removed ${paramLocation ?? "request"} parameter \`${paramName}\``;
      }
    } else if (ALWAYS_BREAKING_EVEN_WHEN_DEPRECATED_RULES.has(id) || oasdiffLevel >= 3) {
      verdict = "breaking";
      if (id.startsWith("response-required-property-removed")) {
        reason = `consumer requires missing response property \`${field}\` (\`${field}: a missing key\`)`;
      } else if (id.startsWith("new-required-request-property") || id === "request-property-became-required") {
        reason = `server requires missing request property \`${field}\` (\`${field}: a missing key\`)`;
      } else {
        reason = change.text ?? id;
      }
    } else {
      verdict = "compatible";
      reason = change.text ?? id;
    }

    const isRemovedRequest = REQUEST_PROPERTY_REMOVED_RULES.has(id) || REQUEST_PARAMETER_REMOVED_RULES.has(id);
    const isMissingRequiredRequest =
      id.startsWith("new-required-") ||
      id.includes("became-required") ||
      id === "request-body-added-required";

    const finding = {
      direction,
      kind,
      method,
      route,
      status,
      field,
      rule: id,
      oasdiffLevel,
      ...(consumerClosed === null ? {} : { consumerClosed }),
      verdict,
      reason,
      ...(verdict === "breaking"
        ? {
            minimalExchange: synthesizeMinimalExchange(clientSpec, serverSpec, parsed, {
              isRemovedRequest,
              isMissingRequiredRequest,
            }),
          }
        : {}),
    };

    if (verdict === "breaking") breaking.push(finding);
    else if (verdict === "unknown") unknown.push(finding);
    else compatible.push(finding);
  }

  const byKind = (targetKind) => {
    const hasBreaking = breaking.some((f) => f.kind === targetKind);
    const hasUnknown = unknown.some((f) => f.kind === targetKind);
    return hasBreaking ? "breaking" : hasUnknown ? "unknown" : "compatible";
  };

  const directionVerdict = breaking.length > 0 ? "breaking" : unknown.length > 0 ? "unknown" : "compatible";
  return {
    direction,
    verdict: directionVerdict,
    summary: {
      request: byKind("request"),
      success: byKind("success"),
      typed_error: byKind("typed_error"),
    },
    breaking,
    compatible,
    unknown,
  };
}

/** Evaluate waiver entries against collected unknowns. */
export function applyWaivers(unknowns, waiverDoc, { now = new Date() } = {}) {
  const todayIso = now.toISOString().slice(0, 10);
  const waivers = Array.isArray(waiverDoc?.waivers) ? waiverDoc.waivers : [];
  const applied = [];
  const expired = [];
  const unmatchedUnknowns = [];

  const isDateIso = (s) => typeof s === "string" && /^\d{4}-\d{2}-\d{2}$/.test(s);

  for (const w of waivers) {
    if (isDateIso(w?.expires) && w.expires < todayIso) {
      expired.push({
        id: w.id ?? null,
        expires: w.expires,
        owner: w.owner ?? null,
        reason: w.reason ?? null,
      });
    }
  }

  const matchesWaiver = (waiver, item) => {
    if (!waiver || typeof waiver !== "object") return false;
    if (!isDateIso(waiver.expires) || waiver.expires < todayIso) return false;
    if (typeof waiver.reason !== "string" || waiver.reason.trim().length === 0) return false;
    if (typeof waiver.owner !== "string" || waiver.owner.trim().length === 0) return false;
    const match = waiver.match;
    if (!match || typeof match !== "object") return false;
    const keys = Object.keys(match).filter((k) => match[k] !== undefined && match[k] !== null);
    if (keys.length === 0) return false;

    for (const key of keys) {
      const expected = match[key];
      const actual = item[key];
      if (key === "path" && typeof expected === "string" && typeof actual === "string") {
        if (actual !== expected && !actual.startsWith(`${expected}.`)) return false;
      } else if (actual !== expected) {
        return false;
      }
    }
    return true;
  };

  for (const item of unknowns) {
    const matched = waivers.find((w) => matchesWaiver(w, item));
    if (matched) {
      applied.push({
        waiverId: matched.id ?? null,
        owner: matched.owner,
        reason: matched.reason,
        expires: matched.expires,
        unknown: item,
      });
    } else {
      unmatchedUnknowns.push(item);
    }
  }

  const allWaived = unknowns.length > 0 && unmatchedUnknowns.length === 0;
  return { allWaived, applied, expired, unmatchedUnknowns };
}

/** Combine both directions, unknowns, and waivers into the final report verdict. */
export function buildCompatibilityReport({
  tool,
  artifacts,
  baseSpec,
  candidateSpec,
  changelogs,
  unknowns = [],
  waiverDoc = null,
  now = new Date(),
}) {
  const directions = {};
  if (baseSpec && candidateSpec && changelogs) {
    directions["old_client -> new_server"] = evaluateDirection(
      "old_client -> new_server",
      baseSpec,
      candidateSpec,
      changelogs["old_client -> new_server"] ?? [],
    );
    directions["new_client -> old_server"] = evaluateDirection(
      "new_client -> old_server",
      candidateSpec,
      baseSpec,
      changelogs["new_client -> old_server"] ?? [],
    );
  } else {
    for (const dir of ["old_client -> new_server", "new_client -> old_server"]) {
      directions[dir] = {
        direction: dir,
        verdict: "unknown",
        summary: { request: "unknown", success: "unknown", typed_error: "unknown" },
        breaking: [],
        compatible: [],
        unknown: unknowns,
      };
    }
  }

  const allBreaking = [
    ...directions["old_client -> new_server"].breaking,
    ...directions["new_client -> old_server"].breaking,
  ];
  const allUnknowns = [
    ...unknowns,
    ...(baseSpec && candidateSpec
      ? [...directions["old_client -> new_server"].unknown, ...directions["new_client -> old_server"].unknown]
      : []),
  ];

  const waiverSummary = applyWaivers(allUnknowns, waiverDoc, { now });

  let verdict;
  let waived = false;
  let exitCode;
  if (allBreaking.length > 0) {
    verdict = "breaking";
    waived = false;
    exitCode = 1;
  } else if (allUnknowns.length > 0) {
    // Unknown NEVER silently becomes "compatible"; a valid waiver records
    // `verdict: "unknown", waived: true` while permitting CI to proceed until expiry.
    verdict = "unknown";
    waived = waiverSummary.allWaived;
    exitCode = waived ? 0 : 2;
  } else {
    verdict = "compatible";
    waived = false;
    exitCode = 0;
  }

  return {
    schemaVersion: 1,
    verdict,
    waived,
    exitCode,
    tool,
    artifacts,
    directions,
    unknowns: allUnknowns,
    waivers: {
      applied: waiverSummary.applied,
      expired: waiverSummary.expired,
      unmatchedUnknowns: waiverSummary.unmatchedUnknowns,
    },
  };
}
