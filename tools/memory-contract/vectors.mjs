// The answer is independent of every backend, including the reference VM.
// Ranges are half-open. The byte at index 5 is exactly 128.
export const vectors = [
  [0, 0, 0], [0, 16, 7], [0, 64, 28], [0, 65, -1],
  [1, 17, 8], [5, 6, 1], [63, 64, 0], [64, 64, 0],
  [-1, 0, -1], [2, 1, -1], [65, 65, -1], [0, 2147483647, -1],
];

// (capacity, relative index, original * 1000 + offset window). A missing
// element contributes zero. The data are all nonzero.
export const reads = [
  [3, 0, 19092], [4, 1, 92165], [4, 2, 165000], [4, 3, 0],
  [4, 4, -3], [-1, 0, -1], [2, 0, -2], [4, -1, -3],
  [2147483647, 0, 19092], [2147483647, 2147483646, 0],
];

// (index, replacement, signed snapshot). Only the first two slots are
// initialized. A rejected write leaves the snapshot at [7, 7].
export const writes = [
  [0, 3, 370], [2, 4, 774], [3, 5, -770], [-1, 6, -770],
  [4, 8, -770], [1, 2, 720], [2147483647, 1, -770],
];
