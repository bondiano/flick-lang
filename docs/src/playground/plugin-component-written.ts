// Canonical ABI codecs for `flick:plugin/written@0.7.0` and shared primitives.

import {
  boolCodec,
  bytesCodec,
  listCodec,
  optionCodec,
  recordCodec,
  strCodec,
  u32Codec,
  variantCodec,
  type CabiMemory,
  type Codec,
} from "./component-abi.ts";

/** Encodes/decodes Rust `Vec<u8>` (JSON `number[]`) as Canonical ABI `list<u8>`. */
export const byteArrayCodec: Codec<ReadonlyArray<number>> = {
  size: bytesCodec.size,
  align: bytesCodec.align,
  lower(mem, ptr, value) {
    bytesCodec.lower(mem, ptr, value instanceof Uint8Array ? value : Uint8Array.from(value));
  },
  lift(mem, ptr) {
    return Array.from(bytesCodec.lift(mem, ptr));
  },
};

export interface Span {
  readonly start: number;
  readonly end: number;
}

export const spanCodec: Codec<Span> = recordCodec([
  ["start", u32Codec],
  ["end", u32Codec],
]);

interface WrittenNodeWire {
  readonly kind: unknown;
  readonly start: number;
  readonly end: number;
}

const writtenNameCodec = recordCodec([
  ["name", strCodec],
  ["args", listCodec(u32Codec)],
]);

const writtenAttributeCodec = recordCodec([
  ["name", strCodec],
  ["args", strCodec],
  ["span", spanCodec],
]);

const writtenRecordFieldCodec = recordCodec([
  ["name", strCodec],
  ["name_span", spanCodec],
  ["span", spanCodec],
  ["ty", u32Codec],
  ["docs", strCodec],
  ["source_index", u32Codec],
  ["attributes", listCodec(writtenAttributeCodec)],
]);

const writtenRecordCodec = recordCodec([
  ["fields", listCodec(writtenRecordFieldCodec)],
  ["open", boolCodec],
]);

const writtenRowCodec = recordCodec([
  ["services", listCodec(u32Codec)],
  ["services_open", boolCodec],
  ["errors", listCodec(u32Codec)],
  ["errors_open", boolCodec],
]);

const writtenArrowCodec = recordCodec([
  ["takes", u32Codec],
  ["gives", u32Codec],
  ["row", optionCodec(writtenRowCodec)],
]);

const writtenConstraintCodec = recordCodec([
  ["class", strCodec],
  ["args", listCodec(u32Codec)],
  ["span", spanCodec],
]);

const writtenForallCodec = recordCodec([
  ["vars", listCodec(strCodec)],
  ["constraints", listCodec(writtenConstraintCodec)],
  ["body", u32Codec],
]);

const writtenKindCodec = variantCodec([
  ["Con", writtenNameCodec],
  ["Var", writtenNameCodec],
  ["Record", writtenRecordCodec],
  ["Tuple", listCodec(u32Codec)],
  ["Unit"],
  ["Arrow", writtenArrowCodec],
  ["Captured", u32Codec],
  ["Forall", writtenForallCodec],
  ["StringLit", strCodec],
  ["None"],
  ["Other"],
]);

const writtenNodeCodec: Codec<WrittenNodeWire> = recordCodec([
  ["kind", writtenKindCodec],
  ["start", u32Codec],
  ["end", u32Codec],
]);

const flatWrittenListCodec = listCodec(writtenNodeCodec);

interface WrittenValue {
  readonly kind: unknown;
  readonly span: Span;
}

const flattenWritten = (root: WrittenValue): Array<WrittenNodeWire> => {
  const out: Array<WrittenNodeWire> = [];
  const push = (node: WrittenValue): number => {
    const k = node.kind;
    let wireKind: unknown;
    if (typeof k === "string") {
      wireKind = k;
    } else if (k !== null && typeof k === "object") {
      const obj = k as Record<string, unknown>;
      if ("Con" in obj) {
        const v = obj.Con as { readonly name: string; readonly args: ReadonlyArray<WrittenValue> };
        wireKind = { Con: { name: v.name, args: v.args.map(push) } };
      } else if ("Var" in obj) {
        const v = obj.Var as { readonly name: string; readonly args: ReadonlyArray<WrittenValue> };
        wireKind = { Var: { name: v.name, args: v.args.map(push) } };
      } else if ("Record" in obj) {
        const v = obj.Record as {
          readonly fields: ReadonlyArray<{
            readonly name: string;
            readonly name_span: Span;
            readonly span: Span;
            readonly ty: WrittenValue;
            readonly docs: string;
            readonly source_index: number;
            readonly attributes: ReadonlyArray<unknown>;
          }>;
          readonly open: boolean;
        };
        wireKind = {
          Record: {
            fields: v.fields.map((f) => ({
              name: f.name,
              name_span: f.name_span,
              span: f.span,
              ty: push(f.ty),
              docs: f.docs,
              source_index: f.source_index,
              attributes: f.attributes,
            })),
            open: v.open,
          },
        };
      } else if ("Tuple" in obj) {
        wireKind = { Tuple: (obj.Tuple as ReadonlyArray<WrittenValue>).map(push) };
      } else if ("Arrow" in obj) {
        const v = obj.Arrow as {
          readonly from: WrittenValue;
          readonly to: WrittenValue;
          readonly row: {
            readonly services: ReadonlyArray<WrittenValue>;
            readonly services_open: boolean;
            readonly errors: ReadonlyArray<WrittenValue>;
            readonly errors_open: boolean;
          } | null;
        };
        wireKind = {
          Arrow: {
            takes: push(v.from),
            gives: push(v.to),
            row:
              v.row === null
                ? null
                : {
                    services: v.row.services.map(push),
                    services_open: v.row.services_open,
                    errors: v.row.errors.map(push),
                    errors_open: v.row.errors_open,
                  },
          },
        };
      } else if ("Captured" in obj) {
        wireKind = { Captured: push(obj.Captured as WrittenValue) };
      } else if ("Forall" in obj) {
        const v = obj.Forall as {
          readonly vars: ReadonlyArray<string>;
          readonly constraints: ReadonlyArray<{
            readonly class: string;
            readonly args: ReadonlyArray<WrittenValue>;
            readonly span: Span;
          }>;
          readonly body: WrittenValue;
        };
        wireKind = {
          Forall: {
            vars: v.vars,
            constraints: v.constraints.map((c) => ({
              class: c.class,
              args: c.args.map(push),
              span: c.span,
            })),
            body: push(v.body),
          },
        };
      } else if ("StringLit" in obj) {
        wireKind = { StringLit: obj.StringLit };
      } else {
        wireKind = "Other";
      }
    } else {
      wireKind = "Other";
    }
    const id = out.length;
    out.push({ kind: wireKind, start: node.span.start, end: node.span.end });
    return id;
  };
  push(root);
  return out;
};

export const writtenCodec: Codec<WrittenValue> = {
  size: flatWrittenListCodec.size,
  align: flatWrittenListCodec.align,
  lower(mem: CabiMemory, ptr: number, value: WrittenValue) {
    flatWrittenListCodec.lower(mem, ptr, flattenWritten(value));
  },
  lift() {
    throw new Error("writtenCodec.lift is not needed on the host side");
  },
};
