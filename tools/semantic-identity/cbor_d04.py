"""Strict RFC 8949 §4.2.1 Deterministic CBOR Codec (Flick D04 Profile).

Implements canonical encoding, bounded strict decoding, 36-byte typed wire
address validation, CBOR frame validation, and JSON AST evaluation directly
from Flick's semantic identity wire specification.
"""

from __future__ import annotations

import math
import struct
from typing import Any

CANONICAL_F64_NAN_BITS = 0x7FF8000000000000
CANONICAL_F32_NAN_BITS = 0x7FC00000

TAG_FLOAT64 = 8
TAG_FLOAT32 = 9
TAG_BIGINT = 13

PROTOCOL_V1 = 1
ALGO_BLAKE3_256 = 1

DOMAIN_TABLE: dict[int, tuple[str, int, str]] = {
    1: ("flick:source:v1", 1, "bytes"),
    2: ("flick:type:v1", 1, "bytes"),
    3: ("flick:interface:v1", 1, "bytes"),
    4: ("flick:body:v1", 1, "structured"),
    5: ("flick:code-group:v1", 1, "structured"),
    6: ("flick:instance:v1", 1, "bytes"),
    7: ("flick:evidence:v1", 1, "bytes"),
    8: ("flick:fact:v1", 1, "bytes"),
    9: ("flick:proof:v1", 1, "bytes"),
    10: ("flick:layout:v1", 1, "bytes"),
    11: ("flick:specialization:v1", 1, "bytes"),
    12: ("flick:query:v1", 1, "bytes"),
    13: ("flick:action:v1", 1, "bytes"),
    14: ("flick:artifact:v1", 1, "bytes"),
    15: ("flick:manifest:v1", 1, "bytes"),
}


class CborDecodeError(Exception):
    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code


class CborNegRaw:
    """Represents CBOR major type 1 with raw unsigned argument n (value = -1 - n)."""

    __slots__ = ("raw",)

    def __init__(self, raw: int) -> None:
        if not (0 <= raw <= 0xFFFFFFFFFFFFFFFF):
            raise ValueError(f"CBOR negative raw arg out of range: {raw}")
        self.raw = raw


class CborMap:
    """Represents a CBOR map from arbitrary canonical CBOR keys to values."""

    __slots__ = ("entries",)

    def __init__(self, entries: list[tuple[Any, Any]]) -> None:
        self.entries = entries


def cbor_head(major: int, value: int) -> bytes:
    if not (0 <= major <= 7):
        raise ValueError(f"invalid major type {major}")
    if not (0 <= value <= 0xFFFFFFFFFFFFFFFF):
        raise ValueError(f"CBOR head value out of u64 range: {value}")
    prefix = major << 5
    if value <= 23:
        return bytes([prefix | value])
    if value <= 0xFF:
        return bytes([prefix | 24, value])
    if value <= 0xFFFF:
        return struct.pack(">BH", prefix | 25, value)
    if value <= 0xFFFFFFFF:
        return struct.pack(">BI", prefix | 26, value)
    return struct.pack(">BQ", prefix | 27, value)


def cbor_encode(value: Any) -> bytes:
    if value is None:
        return b"\xf6"
    if isinstance(value, bool):
        return b"\xf5" if value else b"\xf4"
    if isinstance(value, CborNegRaw):
        return cbor_head(1, value.raw)
    if isinstance(value, int):
        if value >= 0:
            return cbor_head(0, value)
        return cbor_head(1, -1 - value)
    if isinstance(value, bytes):
        return cbor_head(2, len(value)) + value
    if isinstance(value, str):
        raw = value.encode("utf-8")
        return cbor_head(3, len(raw)) + raw
    if isinstance(value, (list, tuple)):
        return cbor_head(4, len(value)) + b"".join(cbor_encode(item) for item in value)
    if isinstance(value, CborMap):
        encoded_pairs = [(cbor_encode(k), cbor_encode(v)) for k, v in value.entries]
        encoded_pairs.sort(key=lambda pair: pair[0])
        for i in range(1, len(encoded_pairs)):
            if encoded_pairs[i - 1][0] == encoded_pairs[i][0]:
                raise ValueError("duplicate CBOR map key")
        return cbor_head(5, len(encoded_pairs)) + b"".join(
            k_bytes + v_bytes for k_bytes, v_bytes in encoded_pairs
        )
    raise TypeError(f"unsupported CBOR value type: {type(value)!r}")


def cbor_frame(domain: str, schema: int, payload: Any) -> bytes:
    if not domain or schema < 1:
        raise ValueError(f"invalid frame header ({domain!r}, {schema})")
    return cbor_encode([domain, schema, payload])


def cbor_bytes_frame(domain: str, schema: int, payload_bytes: bytes) -> bytes:
    return cbor_frame(domain, schema, payload_bytes)


def cbor_bigint(decimal_text: str) -> list[Any]:
    val = int(decimal_text, 10)
    if val == 0:
        return [TAG_BIGINT, False, b""]
    neg = val < 0
    mag = -val if neg else val
    byte_len = (mag.bit_length() + 7) // 8
    return [TAG_BIGINT, neg, mag.to_bytes(byte_len, "big")]


def cbor_f64_from_bits(bits: int) -> list[Any]:
    val = struct.unpack(">d", struct.pack(">Q", bits))[0]
    if math.isnan(val):
        bits = CANONICAL_F64_NAN_BITS
    return [TAG_FLOAT64, struct.pack(">Q", bits)]


def cbor_f32_from_bits(bits: int) -> list[Any]:
    val = struct.unpack(">f", struct.pack(">I", bits))[0]
    if math.isnan(val):
        bits = CANONICAL_F32_NAN_BITS
    return [TAG_FLOAT32, struct.pack(">I", bits)]


def wire_envelope(domain_tag: int, schema: int, digest: bytes) -> bytes:
    if len(digest) != 32:
        raise ValueError(f"expected 32-byte digest, got {len(digest)}")
    return bytes([PROTOCOL_V1, ALGO_BLAKE3_256, domain_tag, schema]) + digest


def cbor_decode_strict(
    data: bytes,
    *,
    max_bytes: int = 16 * 1024 * 1024,
    max_depth: int = 64,
    max_items: int = 1_000_000,
) -> Any:
    """Strict RFC 8949 §4.2.1 D04 decoder enforcing bounds before allocation."""
    if len(data) > max_bytes:
        raise CborDecodeError("limit_exceeded_bytes", f"{len(data)} > {max_bytes}")
    pos = 0
    items_used = 0
    n = len(data)

    def read_arg(ai: int) -> int:
        nonlocal pos
        if ai <= 23:
            return ai
        if ai == 24:
            if pos + 1 > n:
                raise CborDecodeError("unexpected_eof", "truncated 1-byte arg")
            val = data[pos]
            pos += 1
            if val < 24:
                raise CborDecodeError("non_canonical_head", f"non-minimal u8 {val}")
            return val
        if ai == 25:
            if pos + 2 > n:
                raise CborDecodeError("unexpected_eof", "truncated 2-byte arg")
            val = struct.unpack(">H", data[pos : pos + 2])[0]
            pos += 2
            if val <= 0xFF:
                raise CborDecodeError("non_canonical_head", f"non-minimal u16 {val}")
            return val
        if ai == 26:
            if pos + 4 > n:
                raise CborDecodeError("unexpected_eof", "truncated 4-byte arg")
            val = struct.unpack(">I", data[pos : pos + 4])[0]
            pos += 4
            if val <= 0xFFFF:
                raise CborDecodeError("non_canonical_head", f"non-minimal u32 {val}")
            return val
        if ai == 27:
            if pos + 8 > n:
                raise CborDecodeError("unexpected_eof", "truncated 8-byte arg")
            val = struct.unpack(">Q", data[pos : pos + 8])[0]
            pos += 8
            if val <= 0xFFFFFFFF:
                raise CborDecodeError("non_canonical_head", f"non-minimal u64 {val}")
            return val
        if ai == 31:
            raise CborDecodeError("indefinite_length", "indefinite length forbidden")
        raise CborDecodeError("invalid_additional_info", f"reserved ai {ai}")

    def decode_item(depth: int) -> Any:
        nonlocal pos, items_used
        items_used += 1
        if items_used > max_items:
            raise CborDecodeError("limit_exceeded_items", f"exceeded {max_items} items")
        if pos >= n:
            raise CborDecodeError("unexpected_eof", "unexpected EOF")
        ib = data[pos]
        pos += 1
        major = ib >> 5
        ai = ib & 0x1F

        if major == 0:
            if ai == 31:
                raise CborDecodeError("invalid_additional_info", "ai=31 on uint")
            return read_arg(ai)
        if major == 1:
            if ai == 31:
                raise CborDecodeError("invalid_additional_info", "ai=31 on negint")
            return CborNegRaw(read_arg(ai))
        if major == 2:
            length = read_arg(ai)
            if length > max_bytes:
                raise CborDecodeError("limit_exceeded_bytes", f"bstr len {length}")
            if pos + length > n:
                raise CborDecodeError("unexpected_eof", "truncated bstr")
            out = data[pos : pos + length]
            pos += length
            return out
        if major == 3:
            length = read_arg(ai)
            if length > max_bytes:
                raise CborDecodeError("limit_exceeded_bytes", f"tstr len {length}")
            if pos + length > n:
                raise CborDecodeError("unexpected_eof", "truncated tstr")
            raw = data[pos : pos + length]
            pos += length
            try:
                return raw.decode("utf-8")
            except UnicodeDecodeError as exc:
                raise CborDecodeError("invalid_utf8", str(exc)) from exc
        if major == 4:
            length = read_arg(ai)
            if depth >= max_depth:
                raise CborDecodeError("limit_exceeded_depth", f"depth > {max_depth}")
            if length > max_items - items_used:
                raise CborDecodeError("limit_exceeded_items", f"array len {length}")
            return [decode_item(depth + 1) for _ in range(length)]
        if major == 5:
            length = read_arg(ai)
            if depth >= max_depth:
                raise CborDecodeError("limit_exceeded_depth", f"depth > {max_depth}")
            if length * 2 > max_items - items_used:
                raise CborDecodeError("limit_exceeded_items", f"map len {length}")
            entries: list[tuple[Any, Any]] = []
            prev_key_bytes: bytes | None = None
            for _ in range(length):
                k_start = pos
                k = decode_item(depth + 1)
                k_bytes = data[k_start:pos]
                if prev_key_bytes is not None:
                    if k_bytes == prev_key_bytes:
                        raise CborDecodeError("duplicate_key", "duplicate map key")
                    if k_bytes < prev_key_bytes:
                        raise CborDecodeError("unsorted_map_key", "unsorted map keys")
                prev_key_bytes = k_bytes
                v = decode_item(depth + 1)
                entries.append((k, v))
            return CborMap(entries)
        if major == 6:
            if ai in (28, 29, 30, 31):
                raise CborDecodeError("invalid_additional_info", f"reserved ai {ai} on tag")
            raise CborDecodeError("unsupported_item", "CBOR semantic tags forbidden")
        if ai == 20:
            return False
        if ai == 21:
            return True
        if ai == 22:
            return None
        if ai == 31:
            raise CborDecodeError("indefinite_length", "stray break stop code")
        if ai in (28, 29, 30):
            raise CborDecodeError("invalid_additional_info", f"reserved simple ai {ai}")
        raise CborDecodeError("unsupported_item", f"unsupported simple/float ai {ai}")

    val = decode_item(0)
    if pos != n:
        raise CborDecodeError("trailing_bytes", f"{n - pos} trailing bytes")
    return val


def decode_wire_address(wire: bytes, expected_domain: int | None = None) -> tuple[str, Any]:
    """Independent validator mirroring `AddressError` / `SemanticRef::from_wire`."""
    if len(wire) != 36:
        return ("length", len(wire))
    protocol, algo, domain, schema = wire[0], wire[1], wire[2], wire[3]
    if protocol != PROTOCOL_V1:
        return ("protocol", protocol)
    if algo != ALGO_BLAKE3_256:
        return ("algorithm", algo)
    if expected_domain is not None:
        if expected_domain not in DOMAIN_TABLE:
            return ("unknown_domain", expected_domain)
        if domain != expected_domain:
            return ("domain_mismatch", (expected_domain, domain))
        expected_schema = DOMAIN_TABLE[expected_domain][1]
    else:
        if domain not in DOMAIN_TABLE:
            return ("unknown_domain", domain)
        expected_schema = DOMAIN_TABLE[domain][1]
    if schema != expected_schema:
        return ("schema", schema)
    return ("ok", (protocol, algo, domain, schema, wire[4:].hex()))


def decode_cbor_frame(
    data: bytes, expected_domain: str, max_supported_schema: int
) -> tuple[str, Any]:
    """Independent validator mirroring `decode_frame` / `FrameError`."""
    try:
        decoded = cbor_decode_strict(data)
    except CborDecodeError as err:
        return (err.code, str(err))
    if not isinstance(decoded, list) or len(decoded) != 3:
        return ("invalid_structure", "expected 3-element frame array")
    domain, schema, payload = decoded
    if not isinstance(domain, str) or not domain:
        return ("invalid_structure", "domain must be non-empty text")
    if isinstance(schema, bool) or not isinstance(schema, int) or schema < 0:
        return ("invalid_structure", "schema must be unsigned integer")
    if domain != expected_domain:
        return ("unknown_domain", (expected_domain, domain))
    if schema == 0 or schema > max_supported_schema:
        return ("unknown_schema", (domain, schema, max_supported_schema))
    return ("ok", (domain, schema, payload))


def eval_cbor_ast(spec: Any, resolved: dict[str, dict[str, str]]) -> Any:
    """Evaluates a JSON CBOR AST specification into canonical Python CBOR values."""
    if spec is None or isinstance(spec, (bool, int, str)):
        return spec
    if isinstance(spec, list):
        return [eval_cbor_ast(item, resolved) for item in spec]
    if isinstance(spec, dict):
        if "$bytes" in spec:
            return bytes.fromhex(spec["$bytes"])
        if "$neg_raw" in spec:
            return CborNegRaw(int(spec["$neg_raw"]))
        if "$bigint" in spec:
            return cbor_bigint(spec["$bigint"])
        if "$f64_bits" in spec:
            return cbor_f64_from_bits(int(spec["$f64_bits"], 16))
        if "$f32_bits" in spec:
            return cbor_f32_from_bits(int(spec["$f32_bits"], 16))
        if "$wire_ref" in spec:
            r = spec["$wire_ref"]
            return wire_envelope(r["domain"], r["schema"], bytes.fromhex(r["digest"]))
        if "$tuple_ref" in spec:
            r = spec["$tuple_ref"]
            return [r["domain"], r["schema"], bytes.fromhex(r["digest"])]
        if "$map" in spec:
            return CborMap([
                (eval_cbor_ast(k, resolved), eval_cbor_ast(v, resolved))
                for k, v in spec["$map"]
            ])
        if "$frame" in spec:
            f = spec["$frame"]
            return [f["domain"], f["schema"], eval_cbor_ast(f["payload"], resolved)]
        if "$ref_digest" in spec:
            target = resolved[spec["$ref_digest"]]
            return bytes.fromhex(target["digest_hex"])
        if "$ref_wire" in spec:
            target = resolved[spec["$ref_wire"]]
            return bytes.fromhex(target["wire_hex"])
        if "$ref_cbor_digest" in spec:
            target = resolved[spec["$ref_cbor_digest"]]
            return bytes.fromhex(target["cbor_digest_hex"])
        raise ValueError(f"unknown CBOR AST dict spec: {spec!r}")
    raise TypeError(f"unexpected AST value: {spec!r}")
