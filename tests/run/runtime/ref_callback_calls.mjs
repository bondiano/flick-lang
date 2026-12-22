let count = 0;

/** `n`, counting the call. */
export const counted = (n) => {
  count += 1;
  return n;
};

/** The calls of `counted` since the last `calls`. */
export const calls = () => {
  const seen = count;
  count = 0;
  return seen;
};
