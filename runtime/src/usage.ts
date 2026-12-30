// What the runtime takes for arenas, pools, static areas and `Bytes`, counted
// as it happens. Everything else a program makes, down to the objects that
// hold a view, is the engine's own business and not in here.
export const usage = {
  /** Bytes of the blocks of static areas, which stay. */
  static: 0,
  /** Bytes of the blocks of open arenas, now and at most. */
  open: 0,
  buffers: 0,
  /** Bytes their requests have taken of these blocks, now and at most. */
  taken: 0,
  used: 0,
  /** Array buffers. */
  blocks: 0,
  /** Typed arrays over a part of a block, or over all of it for one type of element. */
  views: 0,
  leases: 0,
  /** Lists and texts copied to a block or from one. */
  copies: 0,
};

/** The block of an arena opens, or closes when `bytes` is negative. */
export const opened = (bytes: number): void => {
  usage.open += bytes;
  if (usage.open > usage.buffers) usage.buffers = usage.open;
};

/** A request takes `bytes` of a block, or its arena gives them all back. */
export const took = (bytes: number): void => {
  usage.taken += bytes;
  if (usage.taken > usage.used) usage.used = usage.taken;
};
