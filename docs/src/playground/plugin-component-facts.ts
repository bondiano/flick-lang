// Canonical ABI codecs for `flick:plugin/types@0.7.0` facts, calls, metadata, and derive targets.

import {
  boolCodec,
  enumCodec,
  f64Codec,
  listCodec,
  optionCodec,
  recordCodec,
  strCodec,
  u32Codec,
  variantCodec,
} from "./component-abi.ts";
import { byteArrayCodec, spanCodec, writtenCodec } from "./plugin-component-written.ts";

const tokenKindCodec = enumCodec(["Ident", "Con", "Number", "String", "Keyword", "Punct"]);
const tokenCodec = recordCodec([
  ["kind", tokenKindCodec],
  ["span", spanCodec],
]);
const placeCodec = enumCodec(["Expression", "Declaration"]);
const signatureAboveCodec = recordCodec([
  ["text", strCodec],
  ["tokens", listCodec(tokenCodec)],
  ["ty", optionCodec(writtenCodec)],
]);

export const blockCodec = recordCodec([
  ["head", strCodec],
  ["text", strCodec],
  ["body", u32Codec],
  ["place", placeCodec],
  ["tokens", listCodec(tokenCodec)],
  ["docs", strCodec],
  ["signature", optionCodec(signatureAboveCodec)],
  ["module", strCodec],
]);

const factTypeCodec = recordCodec([
  ["shown", strCodec],
  ["exact", optionCodec(strCodec)],
  ["literal_of", optionCodec(strCodec)],
]);
const factFieldCodec = recordCodec([
  ["label", strCodec],
  ["ty", factTypeCodec],
]);
const nestingCodec = recordCodec([
  ["span", spanCodec],
  ["depth", u32Codec],
]);
export const structureCodec = recordCodec([
  ["lines", u32Codec],
  ["complexity", u32Codec],
  ["nesting", listCodec(nestingCodec)],
  ["max_lines", u32Codec],
  ["max_complexity", u32Codec],
  ["max_nesting", u32Codec],
]);
export const factCodec = recordCodec([
  ["span", spanCodec],
  ["ty", factTypeCodec],
  ["fields", optionCodec(listCodec(factFieldCodec))],
]);

const constantCodec = variantCodec([
  ["Number", f64Codec],
  ["Text", strCodec],
  ["Boolean", boolCodec],
]);
const argumentCodec = recordCodec([
  ["span", spanCodec],
  ["ty", factTypeCodec],
  ["fields", optionCodec(listCodec(factFieldCodec))],
  ["constant", optionCodec(constantCodec)],
  ["lambda", boolCodec],
]);
const referenceFactCodec = recordCodec([
  ["module", strCodec],
  ["name", strCodec],
]);
const unaryFactCodec = recordCodec([
  ["op", strCodec],
  ["value", u32Codec],
]);
const binaryFactCodec = recordCodec([
  ["op", strCodec],
  ["left", u32Codec],
  ["right", u32Codec],
]);
const ifFactCodec = recordCodec([
  ["condition", u32Codec],
  ["then", u32Codec],
  ["otherwise", u32Codec],
]);
const lambdaFactCodec = recordCodec([
  ["parameter", strCodec],
  ["body", u32Codec],
]);
const expressionKindCodec = variantCodec([
  ["Constant", constantCodec],
  ["BigInt", strCodec],
  ["Reference", referenceFactCodec],
  ["Variable", strCodec],
  ["Unary", unaryFactCodec],
  ["Binary", binaryFactCodec],
  ["If", ifFactCodec],
  ["Lambda", lambdaFactCodec],
  ["Unknown"],
]);
const expressionFactCodec = recordCodec([
  ["nodes", listCodec(expressionKindCodec)],
  ["root", u32Codec],
]);
const refinementCodec = variantCodec([
  ["Literals", listCodec(constantCodec)],
  ["Predicate", expressionFactCodec],
]);
const bindingCodec = recordCodec([
  ["module", strCodec],
  ["name", optionCodec(strCodec)],
  ["span", spanCodec],
  ["constrained", boolCodec],
  ["in_function", boolCodec],
  ["applied", u32Codec],
  ["gives", optionCodec(factTypeCodec)],
]);
const enclosingCodec = recordCodec([
  ["services", listCodec(strCodec)],
  ["open", boolCodec],
]);
const taggedCodec = recordCodec([
  ["tag", strCodec],
  ["named", strCodec],
  ["reaches", strCodec],
  ["inside", listCodec(enclosingCodec)],
]);
const lackingCodec = recordCodec([
  ["allowed", enclosingCodec],
  ["what", strCodec],
  ["services", listCodec(strCodec)],
  ["labels", listCodec(strCodec)],
  ["errors", listCodec(strCodec)],
]);
export const callSiteCodec = recordCodec([
  ["module", strCodec],
  ["name", strCodec],
  ["span", spanCodec],
  ["arguments", listCodec(argumentCodec)],
  ["refinement", optionCodec(refinementCodec)],
  ["binding", optionCodec(bindingCodec)],
  ["generated", boolCodec],
  ["tagged", optionCodec(taggedCodec)],
  ["lacking", optionCodec(lackingCodec)],
]);

const visibilityCodec = enumCodec(["PublicConstructors", "Opaque", "Private"]);
const attributeMetaCodec = recordCodec([
  ["name", strCodec],
  ["args", strCodec],
  ["span", spanCodec],
]);
const constraintMetaCodec = recordCodec([
  ["class", strCodec],
  ["args", listCodec(writtenCodec)],
  ["span", spanCodec],
]);
const literalValueCodec = variantCodec([
  ["String", strCodec],
  ["Int", strCodec],
]);
const headSpecCodec = recordCodec([
  ["head", strCodec],
  ["module", strCodec],
  ["bare", boolCodec],
  ["declarations", listCodec(strCodec)],
  ["named", boolCodec],
  ["top", boolCodec],
  ["bracket_args", boolCodec],
]);
const attributeTargetCodec = enumCodec(["Declaration", "Variant", "RecordField"]);
const attributeSpecCodec = recordCodec([
  ["name", strCodec],
  ["targets", listCodec(attributeTargetCodec)],
  ["doc", strCodec],
]);
export const blockFactsCodec = recordCodec([
  ["block", blockCodec],
  ["facts", listCodec(factCodec)],
]);
export const projectionFactCodec = recordCodec([
  ["schema", strCodec],
  ["version", strCodec],
  ["payload", byteArrayCodec],
]);
export const pluginMetadataCodec = recordCodec([
  ["heads", listCodec(headSpecCodec)],
  ["watch", listCodec(strCodec)],
  ["derives", listCodec(strCodec)],
  ["own_codes", listCodec(strCodec)],
  ["attributes", listCodec(attributeSpecCodec)],
  ["projections", listCodec(strCodec)],
]);

const caseTargetCodec = recordCodec([
  ["name", strCodec],
  ["span", spanCodec],
  ["name_span", spanCodec],
  ["docs", strCodec],
  ["attributes", listCodec(attributeMetaCodec)],
  ["constraints", listCodec(constraintMetaCodec)],
  ["fields", listCodec(writtenCodec)],
  ["result", optionCodec(writtenCodec)],
  ["literal", optionCodec(spanCodec)],
  ["literal_value", optionCodec(literalValueCodec)],
  ["refined", boolCodec],
  ["constrained", boolCodec],
]);

export const deriveTargetCodec = recordCodec([
  ["decl", blockCodec],
  ["name", strCodec],
  ["name_span", spanCodec],
  ["params", listCodec(strCodec)],
  ["param_spans", listCodec(spanCodec)],
  ["kinds", listCodec(strCodec)],
  ["cases", listCodec(caseTargetCodec)],
  ["alias", optionCodec(writtenCodec)],
  ["wraps", optionCodec(writtenCodec)],
  ["modifiers", listCodec(strCodec)],
  ["deriving", listCodec(strCodec)],
  ["deriving_spans", listCodec(spanCodec)],
  ["visibility", visibilityCodec],
  ["attributes", listCodec(attributeMetaCodec)],
  ["local", boolCodec],
]);
