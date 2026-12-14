// The answer is independent of every backend, including the reference VM.
// Ranges are half-open. The byte at index 5 is exactly 128.
export const vectors = [
  [0, 0, 0], [0, 16, 7], [0, 64, 28], [0, 65, -1],
  [1, 17, 8], [5, 6, 1], [63, 64, 0], [64, 64, 0],
  [-1, 0, -1], [2, 1, -1], [65, 65, -1], [0, 2147483647, -1],
];
