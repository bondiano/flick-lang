#!/usr/bin/env python3
"""Independent reference verifier for Flick's published semantic identity vectors.

Uses pure-Python RFC 8949 §4.2.1 deterministic CBOR (`cbor_d04.py`) and
pure-Python BLAKE3-256 (`blake3_ref.py`) with zero calls into Rust or
`flick-core`.

Reconstructs every published CBOR preimage from its structured specification,
checks byte-for-byte agreement with the published hex bytes, re-decodes under
strict D04 validation rules to verify round-trip invariance, computes BLAKE3-256
digests and 36-byte wire addresses independently, and verifies all negative and
compatibility-boundary vectors across `tests/semantic-identity/`.
"""

from __future__ import annotations

import json
import platform
import sys
from pathlib import Path
from typing import Any

# Keep the repository clean of `__pycache__` when invoked directly.
sys.dont_write_bytecode = True

from blake3_ref import blake3_256, self_test_blake3
from cbor_d04 import (
    ALGO_BLAKE3_256,
    DOMAIN_TABLE,
    PROTOCOL_V1,
    CborDecodeError,
    CborMap,
    CborNegRaw,
    cbor_bigint,
    cbor_bytes_frame,
    cbor_decode_strict,
    cbor_encode,
    cbor_f32_from_bits,
    cbor_f64_from_bits,
    cbor_frame,
    decode_cbor_frame,
    decode_wire_address,
    eval_cbor_ast,
    wire_envelope,
)

CORPUS_SLICE_FILES = (
    "corpus-v1-primitives.json",
    "corpus-v1-bodies.json",
    "corpus-v1-types-records.json",
    "corpus-v1-types-rows.json",
    "corpus-v1-nominal.json",
    "corpus-v1-evidence.json",
    "corpus-v1-groups.json",
    "corpus-v1-manifests.json",
    "corpus-v1-packages.json",
)

CORPUS_COMPAT_FILE = "corpus-v1-compat.json"


def verify_v1_json(path: Path) -> int:
    """Independently constructs and verifies `tests/semantic-identity/v1.json`."""
    entries = json.loads(path.read_text(encoding="utf-8"))
    if not entries:
        raise AssertionError(f"{path} is empty")
    int_ty = [0, ["std", "Prelude", "Int"], []]
    for entry in entries:
        n = entry["value"]
        body_bytes = cbor_frame(
            "flick:body:v1", 1, [0, int_ty, [int_ty, [0, [0, n]]]]
        )
        body_hash = blake3_256(body_bytes)
        assert body_bytes.hex() == entry["body"], f"v1 body hex mismatch for {n}"
        assert body_hash.hex() == entry["body_hash"], f"v1 body_hash mismatch for {n}"
        assert cbor_encode(cbor_decode_strict(body_bytes)) == body_bytes

        member = [["workspace:vectors", "Vectors", "answer"], body_hash, []]
        group_bytes = cbor_frame("flick:code-group:v1", 1, [member])
        group_hash = blake3_256(group_bytes)
        assert group_bytes.hex() == entry["group"], f"v1 group hex mismatch for {n}"
        assert group_hash.hex() == entry["group_hash"], f"v1 group_hash mismatch for {n}"
        assert cbor_encode(cbor_decode_strict(group_bytes)) == group_bytes
    return len(entries) * 2


def verify_cbor_d04_json(path: Path) -> tuple[int, int]:
    """Independently constructs and verifies `tests/semantic-identity/cbor-d04-v1.json`."""
    data = json.loads(path.read_text(encoding="utf-8"))
    assert data["profile"] == "flick:cbor-d04:v1"

    type_digest = blake3_256(
        cbor_bytes_frame("flick:type:v1", 1, bytes([0x00, 0xFF, 0x42]))
    )
    builders: dict[str, Any] = {
        "u64_max": (1 << 64) - 1,
        "i64_min": -(1 << 63),
        "cbor_neg_min": CborNegRaw((1 << 64) - 1),
        "bigint_zero": cbor_bigint("0"),
        "bigint_pos_2_128": cbor_bigint(str(1 << 128)),
        "bigint_neg_2_128": cbor_bigint(str(-(1 << 128))),
        "bigint_256": cbor_bigint("256"),
        "f64_pos_zero": cbor_f64_from_bits(0x0000000000000000),
        "f64_neg_zero": cbor_f64_from_bits(0x8000000000000000),
        "f64_canonical_nan": cbor_f64_from_bits(0xFFF8CAFEBABE0001),
        "f32_pos_zero": cbor_f32_from_bits(0x00000000),
        "f32_neg_zero": cbor_f32_from_bits(0x80000000),
        "f32_canonical_nan": cbor_f32_from_bits(0xFFC0BEEF),
        "ref_type_wire_36b": wire_envelope(2, 1, type_digest),
        "ref_type_tuple": [2, 1, type_digest],
        "rfc8949_map_order": CborMap([
            (False, 8),
            ([-1], 7),
            ("aa", 5),
            (100, 2),
            (10, 1),
            (-1, 3),
            ("z", 4),
            ([100], 6),
        ]),
    }

    assert len(data["positive"]) == len(builders), (
        "builder count mismatch for cbor-d04-v1.json"
    )
    for vec in data["positive"]:
        name = vec["name"]
        raw = cbor_encode(builders[name])
        digest = blake3_256(raw).hex()
        assert raw.hex() == vec["hex"], f"d04 positive hex mismatch for {name}"
        assert digest == vec["blake3"], f"d04 positive digest mismatch for {name}"
        assert cbor_encode(cbor_decode_strict(raw)) == raw, (
            f"d04 round-trip mismatch for {name}"
        )

    for neg in data["negative"]:
        name = neg["name"]
        raw = bytes.fromhex(neg["hex"])
        try:
            cbor_decode_strict(raw)
        except CborDecodeError as err:
            assert err.code == neg["error"], (
                f"d04 negative `{name}`: got {err.code}, expected {neg['error']}"
            )
        else:
            raise AssertionError(f"d04 negative `{name}` unexpectedly decoded!")

    return (len(data["positive"]), len(data["negative"]))


def _check_corpus_header(name: str, data: dict[str, Any]) -> None:
    assert data["corpus_version"] == "flick:semantic-identity-corpus:v1", (
        f"{name}: bad corpus_version"
    )
    assert data["protocol"] == PROTOCOL_V1, f"{name}: bad protocol"
    assert data["algorithm"] == {"tag": ALGO_BLAKE3_256, "name": "blake3-256"}, (
        f"{name}: bad algorithm"
    )


def _verify_one_vector(
    vec: dict[str, Any], resolved: dict[str, dict[str, str]]
) -> None:
    vid = vec["id"]
    mode = vec["hash_mode"]

    if mode == "raw":
        cbor_bytes = cbor_encode(eval_cbor_ast(vec["cbor"], resolved))
        assert cbor_bytes.hex() == vec["cbor_hex"], f"{vid}: cbor_hex mismatch"
        assert cbor_encode(cbor_decode_strict(cbor_bytes)) == cbor_bytes, (
            f"{vid}: round-trip"
        )
        digest = blake3_256(cbor_bytes)
        assert digest.hex() == vec["digest_hex"], f"{vid}: digest_hex mismatch"
        assert vec.get("wire_hex") is None, f"{vid}: raw vector must not carry wire_hex"
        resolved[vid] = {"digest_hex": digest.hex(), "cbor_digest_hex": digest.hex()}
        return

    if mode == "frame":
        domain = vec["domain"]
        domain_tag = vec["domain_tag"]
        schema = vec["schema"]
        expected_domain, expected_schema, shape = DOMAIN_TABLE[domain_tag]
        assert (
            domain == expected_domain
            and schema == expected_schema
            and shape == "structured"
        )
        cbor_bytes = cbor_encode(eval_cbor_ast(vec["cbor"], resolved))
        assert cbor_bytes.hex() == vec["cbor_hex"], f"{vid}: cbor_hex mismatch"
        status, _ = decode_cbor_frame(cbor_bytes, domain, schema)
        assert status == "ok", f"{vid}: frame validation failed: {status}"
        assert cbor_encode(cbor_decode_strict(cbor_bytes)) == cbor_bytes, (
            f"{vid}: round-trip"
        )
        digest = blake3_256(cbor_bytes)
        wire = wire_envelope(domain_tag, schema, digest)
        assert digest.hex() == vec["digest_hex"], f"{vid}: digest_hex mismatch"
        assert wire.hex() == vec["wire_hex"], f"{vid}: wire_hex mismatch"
        assert decode_wire_address(wire, domain_tag)[0] == "ok"
        resolved[vid] = {
            "digest_hex": digest.hex(),
            "wire_hex": wire.hex(),
            "cbor_digest_hex": digest.hex(),
        }
        return

    if mode == "payload_frame":
        domain = vec["domain"]
        domain_tag = vec["domain_tag"]
        schema = vec["schema"]
        expected_domain, expected_schema, shape = DOMAIN_TABLE[domain_tag]
        assert (
            domain == expected_domain
            and schema == expected_schema
            and shape == "bytes"
        )
        cbor_bytes = cbor_encode(eval_cbor_ast(vec["cbor"], resolved))
        assert cbor_bytes.hex() == vec["cbor_hex"], f"{vid}: cbor_hex mismatch"
        status, _ = decode_cbor_frame(cbor_bytes, domain, schema)
        assert status == "ok", f"{vid}: inner frame failed: {status}"
        assert cbor_encode(cbor_decode_strict(cbor_bytes)) == cbor_bytes, (
            f"{vid}: round-trip"
        )
        outer = cbor_bytes_frame(domain, schema, cbor_bytes)
        digest = blake3_256(outer)
        wire = wire_envelope(domain_tag, schema, digest)
        cbor_digest = blake3_256(cbor_bytes)
        assert digest.hex() == vec["digest_hex"], f"{vid}: digest_hex mismatch"
        assert wire.hex() == vec["wire_hex"], f"{vid}: wire_hex mismatch"
        if "cbor_digest_hex" in vec:
            assert cbor_digest.hex() == vec["cbor_digest_hex"], (
                f"{vid}: cbor_digest_hex mismatch"
            )
        assert decode_wire_address(wire, domain_tag)[0] == "ok"
        resolved[vid] = {
            "digest_hex": digest.hex(),
            "wire_hex": wire.hex(),
            "cbor_digest_hex": cbor_digest.hex(),
        }
        return

    if mode == "payload_bytes":
        domain = vec["domain"]
        domain_tag = vec["domain_tag"]
        schema = vec["schema"]
        expected_domain, expected_schema, shape = DOMAIN_TABLE[domain_tag]
        assert (
            domain == expected_domain
            and schema == expected_schema
            and shape == "bytes"
        )
        if "payload_cbor" in vec:
            payload_bytes = cbor_encode(eval_cbor_ast(vec["payload_cbor"], resolved))
        else:
            payload_bytes = bytes.fromhex(vec["payload_hex"])
        assert payload_bytes.hex() == vec["payload_hex"], f"{vid}: payload_hex mismatch"
        preimage = cbor_bytes_frame(domain, schema, payload_bytes)
        assert preimage.hex() == vec["cbor_hex"], f"{vid}: preimage cbor_hex mismatch"
        assert cbor_encode(cbor_decode_strict(preimage)) == preimage, (
            f"{vid}: round-trip"
        )
        digest = blake3_256(preimage)
        wire = wire_envelope(domain_tag, schema, digest)
        assert digest.hex() == vec["digest_hex"], f"{vid}: digest_hex mismatch"
        assert wire.hex() == vec["wire_hex"], f"{vid}: wire_hex mismatch"
        assert decode_wire_address(wire, domain_tag)[0] == "ok"
        if "projections" in vec:
            _verify_manifest_projections(vid, payload_bytes, vec["projections"])
        resolved[vid] = {
            "digest_hex": digest.hex(),
            "wire_hex": wire.hex(),
            "cbor_digest_hex": digest.hex(),
        }
        return

    if mode in ("def_id", "type_id"):
        domain = vec["domain"]
        schema = vec["schema"]
        assert domain == ("flick:def-id:v1" if mode == "def_id" else "flick:type-id:v1")
        assert schema == 1
        cbor_bytes = cbor_encode(eval_cbor_ast(vec["cbor"], resolved))
        assert cbor_bytes.hex() == vec["cbor_hex"], f"{vid}: cbor_hex mismatch"
        status, frame_parts = decode_cbor_frame(cbor_bytes, domain, schema)
        assert status == "ok", f"{vid}: frame failed: {status}"
        assert cbor_encode(cbor_decode_strict(cbor_bytes)) == cbor_bytes, (
            f"{vid}: round-trip"
        )
        digest = blake3_256(cbor_bytes)
        assert digest.hex() == vec["digest_hex"], f"{vid}: digest_hex mismatch"
        entry_resolved = {
            "digest_hex": digest.hex(),
            "cbor_digest_hex": digest.hex(),
        }
        if mode == "type_id":
            th_digest = blake3_256(cbor_bytes_frame("flick:type:v1", 1, cbor_bytes))
            th_wire = wire_envelope(2, 1, th_digest)
            assert th_digest.hex() == vec["type_hash_digest_hex"], (
                f"{vid}: type_hash digest mismatch"
            )
            assert th_wire.hex() == vec["type_hash_wire_hex"], (
                f"{vid}: type_hash wire mismatch"
            )
            entry_resolved["wire_hex"] = th_wire.hex()
        if "query_name" in vec:
            def_payload = frame_parts[2]
            qk_payload = cbor_encode([vec["query_name"], def_payload])
            qk_digest = blake3_256(cbor_bytes_frame("flick:query:v1", 1, qk_payload))
            qk_wire = wire_envelope(12, 1, qk_digest)
            assert qk_digest.hex() == vec["query_key_digest_hex"], (
                f"{vid}: query_key digest mismatch"
            )
            assert qk_wire.hex() == vec["query_key_wire_hex"], (
                f"{vid}: query_key wire mismatch"
            )
        resolved[vid] = entry_resolved
        return

    raise ValueError(f"{vid}: unknown hash_mode {mode!r}")


def _verify_manifest_projections(
    vid: str, manifest: bytes, projections: dict[str, str]
) -> None:
    """Derives a module or package manifest's `FactHash` projections from its frame."""
    domain, schema, payload = cbor_decode_strict(manifest)
    assert schema == 1 and isinstance(payload, list), f"{vid}: manifest frame"
    if domain == "flick:package-manifest:v1":
        assert len(payload) == 6, f"{vid}: package manifest payload"
        # everything but the package's own identity, the first element
        derived = {"root_wire_hex": [domain, schema, [None] + payload[1:]]}
    else:
        assert domain == "flick:module-manifest:v1", f"{vid}: manifest frame"
        assert len(payload) == 8, f"{vid}: manifest payload"
        derived = {
            # everything but the metadata reference, the last element
            "semantic_wire_hex": [domain, schema, payload[:7] + [None]],
            # the module, its exposed contract and its exports
            "signature_wire_hex": ["flick:module-signature:v1", 1, payload[:3]],
        }
    assert set(projections) == set(derived), f"{vid}: projection names"
    for name, frame in derived.items():
        digest = blake3_256(cbor_bytes_frame("flick:fact:v1", 1, cbor_encode(frame)))
        assert wire_envelope(8, 1, digest).hex() == projections[name], f"{vid}: {name}"


def verify_corpus_v1(vec_dir: Path) -> dict[str, int]:
    """Independently constructs and verifies all `corpus-v1-*.json` companion files."""
    resolved: dict[str, dict[str, str]] = {}
    counts: dict[str, int] = {}

    for filename in CORPUS_SLICE_FILES:
        path = vec_dir / filename
        if not path.exists():
            raise FileNotFoundError(f"missing required corpus slice: {path}")
        slice_data = json.loads(path.read_text(encoding="utf-8"))
        _check_corpus_header(filename, slice_data)
        expected_axis = slice_data["axis"]
        for vec in slice_data["vectors"]:
            vid = vec["id"]
            assert vid not in resolved, f"duplicate corpus vector id `{vid}`"
            assert vec["axis"] == expected_axis, (
                f"{filename}: vector `{vid}` has axis {vec['axis']!r}, expected {expected_axis!r}"
            )
            _verify_one_vector(vec, resolved)
            counts[expected_axis] = counts.get(expected_axis, 0) + 1

    compat_path = vec_dir / CORPUS_COMPAT_FILE
    if not compat_path.exists():
        raise FileNotFoundError(f"missing required corpus compatibility file: {compat_path}")
    compat_data = json.loads(compat_path.read_text(encoding="utf-8"))
    _check_corpus_header(CORPUS_COMPAT_FILE, compat_data)

    ineq_count = 0
    for pair in compat_data.get("distinct_pairs", []):
        left, right = pair["left"], pair["right"]
        assert resolved[left]["digest_hex"] != resolved[right]["digest_hex"], (
            f"distinct pair `{left}` vs `{right}` unexpectedly collided!"
        )
        ineq_count += 1
    counts["distinct_pairs"] = ineq_count

    compat = compat_data["compatibility_boundaries"]
    wire_count = 0
    for case in compat["wire_address_cases"]:
        wire = bytes.fromhex(case["wire_hex"])
        expected_domain = case.get("expected_domain")
        status, detail = decode_wire_address(wire, expected_domain)
        assert status == case["expected_status"], (
            f"wire boundary `{case['name']}`: got {status} ({detail}), expected {case['expected_status']}"
        )
        wire_count += 1
    counts["compat_wire_cases"] = wire_count

    frame_count = 0
    for case in compat["frame_cases"]:
        if "cbor" in case:
            frame_bytes = cbor_encode(eval_cbor_ast(case["cbor"], resolved))
            if "append_hex" in case:
                frame_bytes += bytes.fromhex(case["append_hex"])
            assert frame_bytes.hex() == case["hex"], (
                f"frame boundary `{case['name']}` hex mismatch"
            )
        else:
            frame_bytes = bytes.fromhex(case["hex"])
        status, detail = decode_cbor_frame(
            frame_bytes, case["expected_domain"], case["max_supported_schema"]
        )
        assert status == case["expected_status"], (
            f"frame boundary `{case['name']}`: got {status} ({detail}), expected {case['expected_status']}"
        )
        frame_count += 1
    counts["compat_frame_cases"] = frame_count

    return counts


def main() -> int:
    self_test_blake3()

    repo_root = Path(__file__).resolve().parents[2]
    vec_dir = repo_root / "tests" / "semantic-identity"

    v1_count = verify_v1_json(vec_dir / "v1.json")
    d04_pos, d04_neg = verify_cbor_d04_json(vec_dir / "cbor-d04-v1.json")
    corpus_counts = verify_corpus_v1(vec_dir)

    print("Flick semantic identity independent vector verification: PASS")
    print(f"  host:     {platform.system()} {platform.release()} ({platform.machine()})")
    print(f"  python:   {platform.python_version()} ({platform.python_implementation()})")
    print("  blake3:   pure-Python reference (9 official spec self-tests passed)")
    print(f"  v1.json:  {v1_count} framed digests verified from scratch")
    print(f"  d04-v1:   {d04_pos} positive + {d04_neg} negative vectors verified")
    summary = ", ".join(f"{k}={v}" for k, v in sorted(corpus_counts.items()))
    print(f"  corpus:   {summary}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
