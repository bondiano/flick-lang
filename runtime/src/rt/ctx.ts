// The evidence a fiber runs with: the services it was given, its default
// owner, its lexical owner evidence and the Effect adapter's context. A `Ctx`
// is immutable; each change makes a new one on top of the old.
import type { Owner } from "./owner.ts";

/** Lexical identity; transport never acquires or validates it. */
export type OwnerEvidence = object | undefined;

/** Services, default owner and independent lexical evidence. */
export class Ctx {
  declare readonly tag: object | null;
  declare readonly impl: unknown;
  declare readonly next: Ctx | null;
  declare readonly owner: Owner | undefined;
  /** Inert lexical candidate, independent of work/cancellation ownership. */
  declare readonly stageOwner: OwnerEvidence;
  /** Context supplied by the Effect adapter, when a crossing provides one. */
  declare readonly host: unknown;
  /** Effect Context derived from this evidence, cached for later crossings. */
  declare bridged: unknown;
  constructor(tag: object | null, impl: unknown, next: Ctx | null, owner: Owner | undefined, host: unknown = next?.host, evidence?: OwnerEvidence) {
    this.tag = tag;
    this.impl = impl;
    this.next = next;
    this.owner = owner;
    this.host = host;
    // Omission inherits; explicit undefined clears evidence.
    this.stageOwner = arguments.length > 5 ? evidence : next?.stageOwner;
  }
}

/** The evidence `ctx` with `impl` for `tag` on top. */
export const extend = (ctx: Ctx, tag: object, impl: unknown): Ctx => new Ctx(tag, impl, ctx, ctx.owner);

/** Change the default owner of `ctx`. */
export const owned = (ctx: Ctx, owner: Owner | undefined): Ctx =>
  ctx.owner === owner ? ctx : new Ctx(null, undefined, ctx, owner);

/** The evidence `ctx` with a host Context from the Effect adapter. */
export const hosted = (ctx: Ctx, host: unknown): Ctx => new Ctx(null, undefined, ctx, ctx.owner, host);

/** Replace only lexical evidence, including explicit absence. */
export const evidenced = (ctx: Ctx, owner: OwnerEvidence): Ctx =>
  ctx.stageOwner === owner ? ctx : new Ctx(null, undefined, ctx, ctx.owner, ctx.host, owner);
