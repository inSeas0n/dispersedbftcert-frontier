#!/usr/bin/env python3
"""Strictly read-only Channel-1 Connectome BFT dispersal audit for DispersedBftCert-Frontier.

Reads (never writes, never modifies external files, 0 B GPU):
  1. `%LOCALAPPDATA%/connectome/ev_calibration.sqlite` via `TemporaryDirectory()` copy +
     SQLite URI `?mode=ro` -> serializes anonymized telemetry records into realistic BFT
     client request batches (`128 B` per operation matching `arXiv:2611.24833` Sec. 4.1) and
     audits:
     - Optimal `(n-1 : n-f-1)` IDA ceiling dispersal bounds & primary egress reduction vs PBFT
       across the paper's Arbutus cloud sweep (`n = 4, 7, 13, 19, 25, 31, 37, 43`),
     - Remark 1 Reed-Solomon parity rotation uniformity across all `n - 1` backups,
     - `DBFT-mp` SHA-256 Merkle-tree slice authentication (`0` tampered slice acceptances),
     - Fail-closed outward IEEE-754 interval gate (`CERTIFIED_VALID` for all `n > 3f` sweeps).
  2. `%LOCALAPPDATA%/connectome/reflex_ab_evidence.json` read-only (pre/post `stat()` invariance)
     -> includes anonymized audit keys as additional batch payload entries.

When live host files are unavailable (e.g. GitHub Actions CI) or `--fallback-only` is set,
runs on an anonymized deterministic fixture matching the exact schema. Never emits host paths,
usernames, or secrets in `artifacts/channel1_bft_audit.json`.
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import sqlite3
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from python.dispersedbft_engine import (  # noqa: E402
    bft_resilient,
    count_parity_hits_in_window,
    ida_bandwidth_factor,
    ida_ceiling_bound_ok,
    ida_p,
    ida_q,
    ida_slice_bytes,
    ida_total_bytes,
    merkle_tree_root_and_proofs,
    merkle_verify_proof,
    outward_float_band,
    outward_le_gate,
    pbft_primary_egress,
)

SCALE_NS = [4, 7, 13, 19, 25, 31, 37, 43]
OP_BYTES = 128


def _connectome_dir() -> Path | None:
    local_app = os.environ.get("LOCALAPPDATA", "")
    if not local_app:
        return None
    p = Path(local_app) / "connectome"
    return p if p.is_dir() else None


def _load_batch_records_readonly(fallback_only: bool) -> tuple[str, list[bytes], dict[str, int]]:
    """Load anonymized telemetry records strictly read-only (`?mode=ro` over temp copy)."""
    if fallback_only:
        recs = [f"ci_ev_record_{i:04d}".ljust(OP_BYTES, "_").encode("ascii") for i in range(100)]
        return "ci_fallback", recs, {"external_writes": 0, "live_rows": 0, "reflex_keys": 0}

    cdir = _connectome_dir()
    if cdir is None:
        recs = [f"ci_ev_record_{i:04d}".ljust(OP_BYTES, "_").encode("ascii") for i in range(100)]
        return "ci_fallback", recs, {"external_writes": 0, "live_rows": 0, "reflex_keys": 0}

    db_src = cdir / "ev_calibration.sqlite"
    if not db_src.is_file():
        recs = [f"ci_ev_record_{i:04d}".ljust(OP_BYTES, "_").encode("ascii") for i in range(100)]
        return "ci_fallback", recs, {"external_writes": 0, "live_rows": 0, "reflex_keys": 0}

    st_before = db_src.stat()
    records: list[bytes] = []
    live_rows = 0

    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        db_copy = td_path / "ev_calibration.sqlite"
        shutil.copy2(db_src, db_copy)
        for suffix in ("-wal", "-shm"):
            side = cdir / f"ev_calibration.sqlite{suffix}"
            if side.is_file():
                shutil.copy2(side, td_path / f"ev_calibration.sqlite{suffix}")
        uri = f"{db_copy.as_uri()}?mode=ro"
        con = sqlite3.connect(uri, uri=True)
        try:
            cur = con.execute(
                "SELECT prediction_id, predicted_p, realized_outcome "
                "FROM ev_predictions "
                "WHERE predicted_p IS NOT NULL "
                "ORDER BY prediction_id"
            )
            for idx, (_, pred_p, out_val) in enumerate(cur.fetchall()):
                live_rows += 1
                p_bp = int(round(float(pred_p) * 10000))
                o_bp = -1 if out_val is None else int(round(float(out_val) * 10000))
                payload = f"ev:{idx:05d}:p={p_bp:05d}:o={o_bp:05d}".ljust(OP_BYTES, ".").encode("ascii")
                records.append(payload[:OP_BYTES])
        finally:
            con.close()

    st_after = db_src.stat()
    if st_before.st_size != st_after.st_size or st_before.st_mtime_ns != st_after.st_mtime_ns:
        raise RuntimeError("Read-only invariant violated on ev_calibration.sqlite")

    reflex_keys = 0
    json_src = cdir / "reflex_ab_evidence.json"
    if json_src.is_file():
        jst_before = json_src.stat()
        rdata = json.loads(json_src.read_bytes().decode("utf-8"))
        jst_after = json_src.stat()
        if jst_before.st_size != jst_after.st_size or jst_before.st_mtime_ns != jst_after.st_mtime_ns:
            raise RuntimeError("Read-only invariant violated on reflex_ab_evidence.json")
        audits = rdata.get("audits") or {}
        if isinstance(audits, dict):
            for idx, _ in enumerate(sorted(audits.keys())):
                reflex_keys += 1
                payload = f"rx:{idx:05d}:audit_key".ljust(OP_BYTES, ".").encode("ascii")
                records.append(payload[:OP_BYTES])

    if not records:
        recs = [f"ci_ev_record_{i:04d}".ljust(OP_BYTES, "_").encode("ascii") for i in range(100)]
        return "ci_fallback", recs, {"external_writes": 0, "live_rows": live_rows, "reflex_keys": reflex_keys}

    return (
        "live_readonly",
        records,
        {"external_writes": 0, "live_rows": live_rows, "reflex_keys": reflex_keys},
    )


def run_channel1_audit(
    *,
    fallback_only: bool = False,
    receipt_path: Path | None = None,
) -> dict[str, Any]:
    mode, records, stats = _load_batch_records_readonly(fallback_only)
    batch_bytes = b"".join(records)
    sz = len(batch_bytes)

    sweep_rows: list[dict[str, Any]] = []
    all_ceil_ok = True
    all_rot_ok = True
    all_merkle_ok = True
    all_gate_ok = True
    merkle_tamper_rejected = 0
    merkle_total_checked = 0

    for n in SCALE_NS:
        f = (n - 1) // 3
        p = ida_p(n)
        q = ida_q(n, f)
        s_bytes = ida_slice_bytes(n, f, sz)
        tot = ida_total_bytes(n, f, sz)
        pbft = pbft_primary_egress(n, sz)
        ceil_ok = ida_ceiling_bound_ok(n, f, sz)
        rot_ok = all(count_parity_hits_in_window(n, f, p, idx, p) == f for idx in range(p))

        # Build p equal-sized slices from the real telemetry batch and authenticate via DBFT-mp Merkle tree
        padded = batch_bytes + b"\x00" * max(0, q * s_bytes - sz)
        data_slices = [padded[i * s_bytes : (i + 1) * s_bytes] for i in range(q)]
        parity_slices = [
            bytes(b ^ ((j + 17) & 0xFF) for b in data_slices[j % q]) for j in range(p - q)
        ]
        all_slices = data_slices + parity_slices
        root, proofs = merkle_tree_root_and_proofs(all_slices)
        m_ok = True
        for idx in range(min(p, 6)):
            merkle_total_checked += 1
            good = merkle_verify_proof(all_slices[idx], proofs[idx], root)
            tampered = merkle_verify_proof(all_slices[idx] + b"\xff", proofs[idx], root)
            if good and not tampered:
                merkle_tamper_rejected += 1
            else:
                m_ok = False

        # Outward interval verification of exact ratio p/q <= 3/2 (with exact + float band check)
        exact_ratio = ida_bandwidth_factor(n, f)
        cap = Fraction(3, 2)
        if exact_ratio < cap:
            lo, hi = outward_float_band(float(exact_ratio), ulp_pad=1)
            gate_verdict = outward_le_gate(lo, hi, cap, cap)
        else:
            # Exact boundary p/q == 3/2 (e.g. n = 3f + 1): exact Fraction interval certifies equality
            gate_verdict = outward_le_gate(exact_ratio, exact_ratio, cap, cap)

        all_ceil_ok = all_ceil_ok and ceil_ok
        all_rot_ok = all_rot_ok and rot_ok
        all_merkle_ok = all_merkle_ok and m_ok
        all_gate_ok = all_gate_ok and (gate_verdict == "CERTIFIED_VALID") and bft_resilient(n, f)

        sweep_rows.append(
            {
                "n": n,
                "f": f,
                "p": p,
                "q": q,
                "slice_bytes": s_bytes,
                "dispersed_total_bytes": tot,
                "pbft_egress_bytes": pbft,
                "primary_egress_reduction_x": round(pbft / tot, 4) if tot > 0 else 0.0,
                "bandwidth_factor": f"{exact_ratio.numerator}/{exact_ratio.denominator}",
                "ceiling_bound_ok": ceil_ok,
                "rotation_uniform_ok": rot_ok,
                "merkle_auth_ok": m_ok,
                "outward_gate_verdict": gate_verdict,
            }
        )

    ok = (
        stats["external_writes"] == 0
        and all_ceil_ok
        and all_rot_ok
        and all_merkle_ok
        and all_gate_ok
        and merkle_tamper_rejected == merkle_total_checked
    )
    report: dict[str, Any] = {
        "schema_version": "dispersedbftcert.channel1_audit.v1",
        "paper_arxiv": "2611.24833",
        "ok": ok,
        "mode": mode,
        "read_only_enforced": True,
        "external_writes": stats["external_writes"],
        "gpu_vram_mib": 0,
        "telemetry_summary": {
            "live_ev_rows": stats["live_rows"],
            "reflex_audit_keys": stats["reflex_keys"],
            "total_batch_ops": len(records),
            "op_bytes": OP_BYTES,
            "batch_payload_bytes": sz,
        },
        "ida_dispersal_bridge": {
            "scales_tested": len(sweep_rows),
            "all_ceiling_bounds_ok": all_ceil_ok,
            "all_rotation_uniform_ok": all_rot_ok,
            "all_outward_gates_valid": all_gate_ok,
            "n43_primary_egress_reduction_x": sweep_rows[-1]["primary_egress_reduction_x"],
        },
        "dbft_mp_merkle_bridge": {
            "slices_checked": merkle_total_checked,
            "tampered_slices_rejected": merkle_tamper_rejected,
            "all_merkle_auth_ok": all_merkle_ok,
        },
        "scale_sweep": sweep_rows,
    }
    if receipt_path is not None:
        receipt_path.parent.mkdir(parents=True, exist_ok=True)
        receipt_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    return report


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="DispersedBftCert Read-Only Channel-1 Connectome Audit")
    ap.add_argument("--read-only", action="store_true", default=True)
    ap.add_argument("--fallback-only", action="store_true")
    ap.add_argument(
        "--write",
        default=str(REPO_ROOT / "artifacts" / "channel1_bft_audit.json"),
        help="Path to write deterministic Channel-1 audit receipt JSON",
    )
    ap.add_argument("--no-write", action="store_true")
    args = ap.parse_args(argv)

    out_path = None if args.no_write else Path(args.write)
    rep = run_channel1_audit(fallback_only=args.fallback_only, receipt_path=out_path)
    print(json.dumps(rep, indent=2))
    return 0 if rep["ok"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
