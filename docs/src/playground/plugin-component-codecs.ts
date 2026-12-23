// Canonical ABI codecs for `flick:plugin@0.7.0` (`flick-plugin/wit/{plugin,written}.wit`).
// Values match `flick_plugin` Rust `serde_json` shapes directly so `flick-wasm`
// passes JSON across the JS boundary with zero duplicated Rust schema code.

import {
  boolCodec,
  enumCodec,
  f64Codec,
  listCodec,
  optionCodec,
  recordCodec,
  resultCodec,
  strCodec,
  tupleCodec,
  u16Codec,
  u32Codec,
  variantCodec,
} from "./component-abi.ts";
import {
  blockCodec,
  blockFactsCodec,
  callSiteCodec,
  deriveTargetCodec,
  factCodec,
  pluginMetadataCodec,
  projectionFactCodec,
  structureCodec,
} from "./plugin-component-facts.ts";
import { byteArrayCodec, spanCodec } from "./plugin-component-written.ts";

export { byteArrayCodec, pluginMetadataCodec };

const holeKindCodec = enumCodec(["Expr", "Ty", "Pat", "Decl", "Lines"]);
export const holeCodec = recordCodec([
  ["kind", holeKindCodec],
  ["span", spanCodec],
]);

const fieldCodec = recordCodec([
  ["label", strCodec],
  ["value", u32Codec],
]);
const applyCodec = recordCodec([
  ["function", u32Codec],
  ["arguments", listCodec(u32Codec)],
]);
const lambdaCodec = recordCodec([
  ["params", listCodec(u32Codec)],
  ["body", u32Codec],
]);
const getCodec = recordCodec([
  ["record", u32Codec],
  ["label", strCodec],
]);
const annotCodec = recordCodec([
  ["expr", u32Codec],
  ["ty", u32Codec],
]);
const arrowCodec = recordCodec([
  ["input", u32Codec],
  ["output", u32Codec],
  ["services", optionCodec(u32Codec)],
  ["errors", optionCodec(u32Codec)],
]);
const rowTyCodec = recordCodec([
  ["items", listCodec(u32Codec)],
  ["tail", optionCodec(u32Codec)],
]);
const capturedCodec = recordCodec([
  ["ty", u32Codec],
  ["capture", u32Codec],
]);
const provideExprCodec = recordCodec([
  ["layers", listCodec(u32Codec)],
  ["body", u32Codec],
]);
const recordSpreadCodec = recordCodec([
  ["base", u32Codec],
  ["fields", listCodec(fieldCodec)],
]);
const conPatCodec = recordCodec([
  ["name", strCodec],
  ["arguments", listCodec(u32Codec)],
]);
const armCodec = recordCodec([
  ["pattern", u32Codec],
  ["guard", optionCodec(u32Codec)],
  ["body", u32Codec],
]);
const matchOnCodec = recordCodec([
  ["scrutinee", u32Codec],
  ["arms", listCodec(armCodec)],
]);
const branchesCodec = recordCodec([
  ["condition", u32Codec],
  ["then", u32Codec],
  ["otherwise", u32Codec],
]);
const statementsCodec = recordCodec([
  ["statements", listCodec(u32Codec)],
  ["result", u32Codec],
]);
const openedCodec = recordCodec([
  ["module", strCodec],
  ["child", optionCodec(strCodec)],
  ["through", optionCodec(strCodec)],
  ["siblings", optionCodec(strCodec)],
  ["body", u32Codec],
]);

const exprCodec = variantCodec([
  ["Name", strCodec],
  ["Number", f64Codec],
  ["Text", strCodec],
  ["Boolean", boolCodec],
  ["Unit"],
  ["Apply", applyCodec],
  ["Lambda", lambdaCodec],
  ["Record", listCodec(fieldCodec)],
  ["Get", getCodec],
  ["Items", listCodec(u32Codec)],
  ["Tuple", listCodec(u32Codec)],
  ["Annot", annotCodec],
  ["Hole", spanCodec],
  ["Lines", spanCodec],
  ["Concat", listCodec(u32Codec)],
  ["Task", u32Codec],
  ["Match", matchOnCodec],
  ["If", branchesCodec],
  ["Block", statementsCodec],
  ["Open", openedCodec],
  ["Provide", provideExprCodec],
  ["RecordSpread", recordSpreadCodec],
]);

const forallTyCodec = recordCodec([
  ["vars", listCodec(strCodec)],
  ["body", u32Codec],
]);
const tyCodec = variantCodec([
  ["Name", strCodec],
  ["Apply", applyCodec],
  ["Record", listCodec(fieldCodec)],
  ["Function", arrowCodec],
  ["Text", strCodec],
  ["Wildcard"],
  ["Hole", spanCodec],
  ["Forall", forallTyCodec],
  ["Row", rowTyCodec],
  ["Signed", spanCodec],
  ["Tuple", listCodec(u32Codec)],
  ["Captured", capturedCodec],
]);

const patCodec = variantCodec([
  ["Var", strCodec],
  ["Wildcard"],
  ["Con", conPatCodec],
  ["Record", listCodec(fieldCodec)],
  ["Hole", spanCodec],
  ["Tuple", listCodec(u32Codec)],
]);

const letDeclCodec = recordCodec([
  ["name", strCodec],
  ["params", listCodec(u32Codec)],
  ["ty", optionCodec(u32Codec)],
  ["body", u32Codec],
  ["rec", boolCodec],
]);
const signatureCodec = recordCodec([
  ["name", strCodec],
  ["ty", u32Codec],
]);
const aliasCodec = recordCodec([
  ["name", strCodec],
  ["params", listCodec(strCodec)],
  ["ty", u32Codec],
]);
const caseCodec = recordCodec([
  ["name", strCodec],
  ["fields", listCodec(u32Codec)],
]);
const adtCodec = recordCodec([
  ["name", strCodec],
  ["params", listCodec(strCodec)],
  ["cases", listCodec(caseCodec)],
  ["deriving", listCodec(strCodec)],
  ["unboxed", boolCodec],
]);
const instanceCodec = recordCodec([
  ["context", listCodec(u32Codec)],
  ["head", u32Codec],
  ["members", listCodec(u32Codec)],
]);
const opModifierCodec = enumCodec(["Tail", "Abort", "Control"]);
const operationCodec = recordCodec([
  ["modifier", optionCodec(opModifierCodec)],
  ["name", strCodec],
  ["ty", u32Codec],
]);
const serviceDeclCodec = recordCodec([
  ["name", strCodec],
  ["params", listCodec(strCodec)],
  ["operations", listCodec(operationCodec)],
  ["effect", boolCodec],
]);
const errorDeclCodec = recordCodec([
  ["name", strCodec],
  ["params", listCodec(strCodec)],
  ["fields", listCodec(u32Codec)],
  ["deriving", listCodec(strCodec)],
]);
const fundepCodec = recordCodec([
  ["from", listCodec(strCodec)],
  ["to", listCodec(strCodec)],
]);
const classDeclCodec = recordCodec([
  ["context", listCodec(u32Codec)],
  ["name", strCodec],
  ["params", listCodec(strCodec)],
  ["fundeps", listCodec(fundepCodec)],
  ["members", listCodec(u32Codec)],
]);
const docCodec = recordCodec([
  ["text", strCodec],
  ["decl", u32Codec],
]);
const checkedCodec = recordCodec([
  ["by", strCodec],
  ["decl", u32Codec],
]);
const invariantCodec = recordCodec([
  ["check", strCodec],
  ["value", strCodec],
  ["prove", strCodec],
  ["decl", u32Codec],
]);

const declCodec = variantCodec([
  ["Let", letDeclCodec],
  ["Signature", signatureCodec],
  ["Alias", aliasCodec],
  ["Adt", adtCodec],
  ["Instance", instanceCodec],
  ["Group", listCodec(u32Codec)],
  ["Hole", spanCodec],
  ["Doc", docCodec],
  ["Checked", checkedCodec],
  ["Invariant", invariantCodec],
  ["Service", serviceDeclCodec],
  ["Error", errorDeclCodec],
  ["Class", classDeclCodec],
]);

const kindCodec = variantCodec([
  ["Expr", exprCodec],
  ["Ty", tyCodec],
  ["Pat", patCodec],
  ["Decl", declCodec],
]);

const nodeCodec = recordCodec([
  ["kind", kindCodec],
  ["origin", spanCodec],
]);

export const arenaCodec = recordCodec([
  ["nodes", listCodec(nodeCodec)],
  ["root", u32Codec],
]);

export const artifactCodec = recordCodec([
  ["path", strCodec],
  ["contents", strCodec],
]);

const severityCodec = enumCodec(["Error", "Warning", "Note"]);
const editCodec = recordCodec([
  ["span", spanCodec],
  ["replacement", strCodec],
]);
const fixCodec = recordCodec([
  ["message", strCodec],
  ["edits", listCodec(editCodec)],
  ["safe", boolCodec],
]);
export const diagnosticCodec = recordCodec([
  ["message", strCodec],
  ["span", spanCodec],
  ["code", optionCodec(strCodec)],
  ["severity", severityCodec],
  ["fixes", listCodec(fixCodec)],
]);

export const completionCodec = recordCodec([
  ["label", strCodec],
  ["detail", optionCodec(strCodec)],
  ["documentation", optionCodec(strCodec)],
  ["snippet", optionCodec(strCodec)],
]);

export const hoverCodec = recordCodec([
  ["markdown", strCodec],
  ["span", spanCodec],
]);

const highlightKindCodec = enumCodec(["Keyword", "Parameter"]);
export const highlightCodec = recordCodec([
  ["span", spanCodec],
  ["kind", highlightKindCodec],
]);

export const pieceCodec = variantCodec([
  ["Text", strCodec],
  ["Line"],
  ["Indent"],
  ["Dedent"],
  ["Hole", holeCodec],
]);

export const reachErrorCodec = variantCodec([
  ["Denied", strCodec],
  ["Offline", strCodec],
  ["Failed", strCodec],
]);

export const publishedCodec = recordCodec([
  ["module", strCodec],
  ["name", strCodec],
  ["data", byteArrayCodec],
]);

export const headerPairCodec = tupleCodec([strCodec, strCodec]);
export const responseCodec = recordCodec([
  ["status", u16Codec],
  ["body", byteArrayCodec],
]);

// Composite return & spilled-argument codecs
export const parseResultCodec = resultCodec(holeCodec, diagnosticCodec);
export const readFileResultCodec = resultCodec(byteArrayCodec, reachErrorCodec);
export const envResultCodec = resultCodec(optionCodec(strCodec), reachErrorCodec);
export const fetchResultCodec = resultCodec(responseCodec, reachErrorCodec);
export const optionStrCodec = optionCodec(strCodec);
export const optionBytesCodec = optionCodec(byteArrayCodec);
export const strListCodec = listCodec(strCodec);
export const completionListCodec = listCodec(completionCodec);
export const diagnosticListCodec = listCodec(diagnosticCodec);
export const arenaResultCodec = resultCodec(arenaCodec, diagnosticListCodec);
export const bytesResultCodec = resultCodec(byteArrayCodec, diagnosticListCodec);
export const artifactListCodec = listCodec(artifactCodec);
export const artifactResultCodec = resultCodec(artifactListCodec, diagnosticListCodec);
export const publishedListCodec = listCodec(publishedCodec);
export const highlightListCodec = listCodec(highlightCodec);
export const hoverOptionCodec = optionCodec(hoverCodec);
export const formatOptionCodec = optionCodec(listCodec(pieceCodec));
export const projectionListCodec = listCodec(projectionFactCodec);
export const blockListCodec = listCodec(blockCodec);
export const callSiteListCodec = listCodec(callSiteCodec);
export const blockFactsListCodec = listCodec(blockFactsCodec);

export const expandArgsCodec = recordCodec([
  ["block", blockCodec],
  ["state", byteArrayCodec],
]);
export const completeArgsCodec = recordCodec([
  ["block", blockCodec],
  ["state", byteArrayCodec],
  ["offset", u32Codec],
  ["member", boolCodec],
]);
export const hoverArgsCodec = recordCodec([
  ["block", blockCodec],
  ["state", byteArrayCodec],
  ["offset", u32Codec],
  ["facts", listCodec(factCodec)],
]);
export const highlightArgsCodec = recordCodec([
  ["block", blockCodec],
  ["state", byteArrayCodec],
]);
export const formatArgsCodec = recordCodec([
  ["block", blockCodec],
  ["state", byteArrayCodec],
]);
export const deriveArgsCodec = recordCodec([
  ["target", deriveTargetCodec],
  ["className", strCodec],
  ["args", optionCodec(blockCodec)],
  ["module", listCodec(deriveTargetCodec)],
  ["state", byteArrayCodec],
]);
export const checkArgsCodec = recordCodec([
  ["block", blockCodec],
  ["state", byteArrayCodec],
  ["facts", listCodec(factCodec)],
]);
export const checkStructureArgsCodec = recordCodec([
  ["block", blockCodec],
  ["facts", structureCodec],
]);
