/** A POSIX `ustar` archive of text files under the directory `root`: a header block for each, then its text in blocks. */
export const tar = (root: string, files: ReadonlyArray<{ readonly path: string; readonly text: string }>): Uint8Array<ArrayBuffer> => {
  const encoder = new TextEncoder();
  const blocks = files.map(({ path, text }) => {
    const name = encoder.encode(`${root}/${path}`);
    if (name.length > 100) throw new RangeError(`${path}: a name in the archive has at most 100 bytes`);
    const body = encoder.encode(text);
    const block = new Uint8Array(512 + Math.ceil(body.length / 512) * 512);
    const field = (at: number, value: string): void => block.set(encoder.encode(value), at);
    const octal = (at: number, digits: number, value: number): void => field(at, value.toString(8).padStart(digits, "0"));
    block.set(name);
    octal(100, 7, 0o644);
    octal(108, 7, 0);
    octal(116, 7, 0);
    octal(124, 11, body.length);
    octal(136, 11, 0);
    field(156, "0");
    field(257, "ustar\0" + "00");
    // the checksum counts its own eight bytes as spaces
    field(148, " ".repeat(8));
    const sum = block.reduce((total, byte) => total + byte, 0);
    field(148, `${sum.toString(8).padStart(6, "0")}\0 `);
    block.set(body, 512);
    return block;
  });
  // two empty blocks end the archive
  const archive = new Uint8Array(blocks.reduce((total, block) => total + block.length, 1024));
  let at = 0;
  for (const block of blocks) { archive.set(block, at); at += block.length; }
  return archive;
};
