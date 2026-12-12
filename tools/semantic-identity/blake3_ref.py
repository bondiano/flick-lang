"""Pure-Python BLAKE3-256 reference implementation (BLAKE3 spec §§2.1-2.6).

Zero external dependencies; used by `verify_vectors.py` to compute canonical
semantic identity digests independently of Rust and `flick-core`.
"""

from __future__ import annotations

import struct

_BLAKE3_IV = (
    0x6A09E667,
    0xBB67AE85,
    0x3C6EF372,
    0xA54FF53A,
    0x510E527F,
    0x9B05688C,
    0x1F83D9AB,
    0x5BE0CD19,
)

_MSG_PERMUTATION = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)

_CHUNK_LEN = 1024
_BLOCK_LEN = 64

_FLAG_CHUNK_START = 1 << 0
_FLAG_CHUNK_END = 1 << 1
_FLAG_PARENT = 1 << 2
_FLAG_ROOT = 1 << 3

_MASK32 = 0xFFFFFFFF


def _rotr32(x: int, n: int) -> int:
    return ((x >> n) | (x << (32 - n))) & _MASK32


def _g(state: list[int], a: int, b: int, c: int, d: int, mx: int, my: int) -> None:
    state[a] = (state[a] + state[b] + mx) & _MASK32
    state[d] = _rotr32(state[d] ^ state[a], 16)
    state[c] = (state[c] + state[d]) & _MASK32
    state[b] = _rotr32(state[b] ^ state[c], 12)
    state[a] = (state[a] + state[b] + my) & _MASK32
    state[d] = _rotr32(state[d] ^ state[a], 8)
    state[c] = (state[c] + state[d]) & _MASK32
    state[b] = _rotr32(state[b] ^ state[c], 7)


def _round(state: list[int], m: list[int]) -> None:
    _g(state, 0, 4, 8, 12, m[0], m[1])
    _g(state, 1, 5, 9, 13, m[2], m[3])
    _g(state, 2, 6, 10, 14, m[4], m[5])
    _g(state, 3, 7, 11, 15, m[6], m[7])
    _g(state, 0, 5, 10, 15, m[8], m[9])
    _g(state, 1, 6, 11, 12, m[10], m[11])
    _g(state, 2, 7, 8, 13, m[12], m[13])
    _g(state, 3, 4, 9, 14, m[14], m[15])


def _compress(
    cv: list[int],
    block_words: list[int],
    counter: int,
    block_len: int,
    flags: int,
) -> list[int]:
    state = [
        cv[0],
        cv[1],
        cv[2],
        cv[3],
        cv[4],
        cv[5],
        cv[6],
        cv[7],
        _BLAKE3_IV[0],
        _BLAKE3_IV[1],
        _BLAKE3_IV[2],
        _BLAKE3_IV[3],
        counter & _MASK32,
        (counter >> 32) & _MASK32,
        block_len & _MASK32,
        flags & _MASK32,
    ]
    m = list(block_words)
    for round_idx in range(7):
        _round(state, m)
        if round_idx != 6:
            m = [m[i] for i in _MSG_PERMUTATION]
    for i in range(8):
        state[i] ^= state[i + 8]
        state[i + 8] ^= cv[i]
    return state


def _words_from_le_bytes(data: bytes) -> list[int]:
    return list(struct.unpack(f"<{len(data) // 4}I", data))


class _Blake3Output:
    __slots__ = ("cv", "block_words", "counter", "block_len", "flags")

    def __init__(
        self,
        cv: list[int],
        block_words: list[int],
        counter: int,
        block_len: int,
        flags: int,
    ) -> None:
        self.cv = cv
        self.block_words = block_words
        self.counter = counter
        self.block_len = block_len
        self.flags = flags

    def chaining_value(self) -> list[int]:
        return _compress(
            self.cv, self.block_words, self.counter, self.block_len, self.flags
        )[:8]

    def root_digest_32(self) -> bytes:
        words = _compress(
            self.cv,
            self.block_words,
            0,
            self.block_len,
            self.flags | _FLAG_ROOT,
        )
        return struct.pack("<8I", *words[:8])


def _chunk_output(chunk: bytes, chunk_counter: int) -> _Blake3Output:
    cv = list(_BLAKE3_IV)
    if not chunk:
        return _Blake3Output(
            cv, [0] * 16, chunk_counter, 0, _FLAG_CHUNK_START | _FLAG_CHUNK_END
        )
    blocks_compressed = 0
    offset = 0
    total = len(chunk)
    while total - offset > _BLOCK_LEN:
        block = chunk[offset : offset + _BLOCK_LEN]
        flags = _FLAG_CHUNK_START if blocks_compressed == 0 else 0
        cv = _compress(
            cv, _words_from_le_bytes(block), chunk_counter, _BLOCK_LEN, flags
        )[:8]
        blocks_compressed += 1
        offset += _BLOCK_LEN
    tail = chunk[offset:]
    padded = tail + b"\x00" * (_BLOCK_LEN - len(tail))
    flags = _FLAG_CHUNK_END | (_FLAG_CHUNK_START if blocks_compressed == 0 else 0)
    return _Blake3Output(
        cv, _words_from_le_bytes(padded), chunk_counter, len(tail), flags
    )


def _parent_output(left_cv: list[int], right_cv: list[int]) -> _Blake3Output:
    return _Blake3Output(
        list(_BLAKE3_IV),
        left_cv + right_cv,
        0,
        _BLOCK_LEN,
        _FLAG_PARENT,
    )


def blake3_256(data: bytes) -> bytes:
    """Computes unkeyed 32-byte BLAKE3-256 digest directly from the BLAKE3 spec."""
    if len(data) <= _CHUNK_LEN:
        return _chunk_output(data, 0).root_digest_32()
    cv_stack: list[list[int]] = []
    chunk_counter = 0
    offset = 0
    total = len(data)
    while total - offset > _CHUNK_LEN:
        chunk = data[offset : offset + _CHUNK_LEN]
        new_cv = _chunk_output(chunk, chunk_counter).chaining_value()
        chunk_counter += 1
        total_chunks = chunk_counter
        while (total_chunks & 1) == 0:
            new_cv = _parent_output(cv_stack.pop(), new_cv).chaining_value()
            total_chunks >>= 1
        cv_stack.append(new_cv)
        offset += _CHUNK_LEN
    output = _chunk_output(data[offset:], chunk_counter)
    while cv_stack:
        output = _parent_output(cv_stack.pop(), output.chaining_value())
    return output.root_digest_32()


def self_test_blake3() -> None:
    """Verifies the pure-Python BLAKE3-256 implementation against official BLAKE3 test vectors."""
    official_vectors = [
        (b"", "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"),
        (
            bytes(i % 251 for i in range(1)),
            "2d3adedff11b61f14c886e35afa036736dcd87a74d27b5c1510225d0f592e213",
        ),
        (
            b"abc",
            "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85",
        ),
        (
            bytes(i % 251 for i in range(64)),
            "4eed7141ea4a5cd4b788606bd23f46e212af9cacebacdc7d1f4c6dc7f2511b98",
        ),
        (
            bytes(i % 251 for i in range(1024)),
            "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7",
        ),
        (
            bytes(i % 251 for i in range(1025)),
            "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444",
        ),
        (
            bytes(i % 251 for i in range(2048)),
            "e776b6028c7cd22a4d0ba182a8bf62205d2ef576467e838ed6f2529b85fba24a",
        ),
        (
            bytes(i % 251 for i in range(2049)),
            "5f4d72f40d7a5f82b15ca2b2e44b1de3c2ef86c426c95c1af0b6879522563030",
        ),
        (
            bytes(i % 251 for i in range(4096)),
            "015094013f57a5277b59d8475c0501042c0b642e531b0a1c8f58d2163229e969",
        ),
    ]
    for data, expected in official_vectors:
        got = blake3_256(data).hex()
        if got != expected:
            raise AssertionError(
                f"BLAKE3 self-test failed for len={len(data)}: got {got}, expected {expected}"
            )
