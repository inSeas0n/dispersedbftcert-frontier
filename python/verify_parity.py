#!/usr/bin/env python3
"""Exact 1:1 Lean-to-Python golden-vector parity verifier for DispersedBftCert (arXiv:2611.24833).

Verifies all 128 balanced exact-rational & protocol vectors emitted by `lean/EmitGoldenVectors.lean`
across 8 families (16 each) against `python/dispersedbft_engine.py`, enforcing:
  - agreement_rate = 1.0
  - pearson_r = 1.0
  - max_abs_drift = 0.0
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from python.dispersedbft_engine import (  # noqa: E402
    and2_count,
    and3_count,
    and_not_count,
    bft_resilient,
    check_f_plus_one_quorum,
    client_confirm_threshold,
    count_parity_hits_in_window,
    eval_bug_slot,
    eval_dual_tcb,
    frac_to_pair,
    honest_other_commits_good,
    honest_total_slices_good,
    ida_bandwidth_factor,
    ida_ceiling_bound_ok,
    ida_p,
    ida_q,
    ida_slice_bytes,
    ida_total_bytes,
    is_parity_pos,
    is_systematic_pos,
    mask_count,
    outward_le_gate,
    pair_to_frac,
    parse_vc_msgs,
    pbft_primary_egress,
    rs_rotate_inv,
    rs_rotate_iter,
    rs_rotate_step,
    select_new_view_req,
    select_new_view_req_buggy_lowest,
    vc_all_reqs_ok,
    vc_req1_payload,
    vc_req2_corr,
    vc_req3_noover,
    vc_req4_recon,
)

VERDICT_CODE = {
    "CERTIFIED_VALID": 1,
    "CERTIFIED_INVALID": -1,
    "UNRESOLVED_NUMERICAL": 0,
}


def _pearson_r(xs: list[float], ys: list[float]) -> float:
    if len(xs) < 2 or len(xs) != len(ys):
        return 1.0 if xs == ys else 0.0
    if xs == ys and any(x != xs[0] for x in xs):
        return 1.0
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys, strict=True))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    if dx == 0.0 and dy == 0.0:
        return 1.0
    if dx == 0.0 or dy == 0.0:
        return 0.0
    return num / (dx * dy)


def _verify_vector(vec: dict[str, Any]) -> tuple[bool, list[tuple[Fraction, Fraction]], list[str]]:
    kind = str(vec["kind"])
    scalars: list[tuple[Fraction, Fraction]] = []
    diffs: list[str] = []

    def cmp_rat(label: str, lean_pair: list[int], py_val: Fraction) -> None:
        lv = pair_to_frac(lean_pair)
        scalars.append((lv, py_val))
        if lv != py_val or frac_to_pair(py_val) != lean_pair:
            diffs.append(f"{label}: lean={lean_pair} py={frac_to_pair(py_val)}")

    def cmp_int(label: str, lean_val: int, py_val: int) -> None:
        scalars.append((Fraction(lean_val), Fraction(py_val)))
        if lean_val != py_val:
            diffs.append(f"{label}: lean={lean_val} py={py_val}")

    def cmp_opt_int(label: str, lean_val: int | None, py_val: int | None) -> None:
        lv = -1 if lean_val is None else int(lean_val)
        pv = -1 if py_val is None else int(py_val)
        scalars.append((Fraction(lv), Fraction(pv)))
        if lean_val != py_val:
            diffs.append(f"{label}: lean={lean_val} py={py_val}")

    def cmp_bool(label: str, lean_val: bool, py_val: bool) -> None:
        scalars.append((Fraction(int(lean_val)), Fraction(int(py_val))))
        if lean_val != py_val:
            diffs.append(f"{label}: lean={lean_val} py={py_val}")

    def cmp_verdict(label: str, lean_val: str, py_val: str) -> None:
        scalars.append((Fraction(VERDICT_CODE[lean_val]), Fraction(VERDICT_CODE[py_val])))
        if lean_val != py_val:
            diffs.append(f"{label}: lean={lean_val} py={py_val}")

    if kind == "ida_bandwidth":
        n, f, sz = int(vec["n"]), int(vec["f"]), int(vec["sz"])
        cmp_bool("bft_resilient", bool(vec["bft_resilient"]), bft_resilient(n, f))
        cmp_int("p", int(vec["p"]), ida_p(n))
        cmp_int("q", int(vec["q"]), ida_q(n, f))
        cmp_int("slice_bytes", int(vec["slice_bytes"]), ida_slice_bytes(n, f, sz))
        cmp_int("total_bytes", int(vec["total_bytes"]), ida_total_bytes(n, f, sz))
        cmp_int("pbft_egress", int(vec["pbft_egress"]), pbft_primary_egress(n, sz))
        cmp_bool("ceiling_bound_ok", bool(vec["ceiling_bound_ok"]), ida_ceiling_bound_ok(n, f, sz))
        cmp_bool(
            "egress_le_pbft",
            bool(vec["egress_le_pbft"]),
            ida_total_bytes(n, f, sz) <= pbft_primary_egress(n, sz),
        )
        cmp_rat("bandwidth_factor", list(vec["bandwidth_factor"]), ida_bandwidth_factor(n, f))

    elif kind == "rs_rotation":
        n, f, m = int(vec["n"]), int(vec["f"]), int(vec["m"])
        b_idx, r = int(vec["backup_idx"]), int(vec["round_r"])
        step_p = rs_rotate_step(m, b_idx)
        inv_p = rs_rotate_inv(m, step_p)
        rot_p = rs_rotate_iter(m, r, b_idx)
        per_p = rs_rotate_iter(m, m, b_idx)
        hits = count_parity_hits_in_window(n, f, m, b_idx, m)
        cmp_int("step_pos", int(vec["step_pos"]), step_p)
        cmp_int("inv_of_step_pos", int(vec["inv_of_step_pos"]), inv_p)
        cmp_int("rotated_pos", int(vec["rotated_pos"]), rot_p)
        cmp_int("full_period_pos", int(vec["full_period_pos"]), per_p)
        cmp_bool("is_systematic_init", bool(vec["is_systematic_init"]), is_systematic_pos(n, f, b_idx))
        cmp_bool("is_parity_init", bool(vec["is_parity_init"]), is_parity_pos(n, f, b_idx))
        cmp_bool("is_parity_rot", bool(vec["is_parity_rot"]), is_parity_pos(n, f, rot_p))
        cmp_int("parity_hits_in_window", int(vec["parity_hits_in_window"]), hits)

    elif kind == "bft_quorum":
        n, f = int(vec["n"]), int(vec["f"])
        h_bits = [int(x) for x in vec["honest_bits"]]
        s1_bits = [int(x) for x in vec["s1_bits"]]
        s2_bits = [int(x) for x in vec["s2_bits"]]
        h_inter = and3_count(h_bits, s1_bits, s2_bits)
        cmp_int("honest_count", int(vec["honest_count"]), mask_count(h_bits))
        cmp_int("s1_count", int(vec["s1_count"]), mask_count(s1_bits))
        cmp_int("s2_count", int(vec["s2_count"]), mask_count(s2_bits))
        cmp_int("honest_inter_count", int(vec["honest_inter_count"]), h_inter)
        cmp_bool("bft_resilient", bool(vec["bft_resilient"]), bft_resilient(n, f))
        cmp_int("min_guaranteed_overlap", int(vec["min_guaranteed_overlap"]), n - 3 * f if n > 3 * f else 0)
        cmp_bool("has_honest_witness", bool(vec["has_honest_witness"]), h_inter > 0)

    elif kind == "commit_inv":
        n, f = int(vec["n"]), int(vec["f"])
        h_bits = [int(x) for x in vec["honest_bits"]]
        t_bits = [int(x) for x in vec["commit_bits"]]
        s_bits = [int(x) for x in vec["probe_bits"]]
        h_know = and2_count(h_bits, t_bits)
        probe_ov = and3_count(h_bits, t_bits, s_bits)
        cmp_int("total_slices_good", int(vec["total_slices_good"]), honest_total_slices_good(n, f))
        cmp_int("other_commits_good", int(vec["other_commits_good"]), honest_other_commits_good(n, f))
        cmp_int("honest_know_count", int(vec["honest_know_count"]), h_know)
        cmp_int("probe_honest_overlap", int(vec["probe_honest_overlap"]), probe_ov)
        cmp_bool("commit_quorum_ok", bool(vec["commit_quorum_ok"]), mask_count(t_bits) >= n - f)
        cmp_bool("probe_quorum_ok", bool(vec["probe_quorum_ok"]), mask_count(s_bits) >= n - f)
        cmp_bool(
            "thm4_witness_ok",
            bool(vec["thm4_witness_ok"]),
            probe_ov > 0 and h_know >= n - 2 * f and h_know >= f + 1,
        )

    elif kind == "checkpoint_dark":
        f = int(vec["f"])
        h_bits = [int(x) for x in vec["honest_bits"]]
        d_bits = [int(x) for x in vec["dark_bits"]]
        cp_bits = [int(x) for x in vec["cp_bits"]]
        dark_cnt = mask_count(d_bits)
        non_dark_h = and_not_count(h_bits, d_bits)
        cp_cnt = mask_count(cp_bits)
        cp_h = and2_count(h_bits, cp_bits)
        cmp_int("dark_count", int(vec["dark_count"]), dark_cnt)
        cmp_int("non_dark_honest_count", int(vec["non_dark_honest_count"]), non_dark_h)
        cmp_int("cp_count", int(vec["cp_count"]), cp_cnt)
        cmp_int("cp_honest_count", int(vec["cp_honest_count"]), cp_h)
        cmp_bool(
            "client_can_confirm",
            bool(vec["client_can_confirm"]),
            non_dark_h >= client_confirm_threshold(f),
        )
        cmp_bool("cp_quorum_ok", bool(vec["cp_quorum_ok"]), check_f_plus_one_quorum(f, cp_cnt))
        cmp_bool("has_honest_cp", bool(vec["has_honest_cp"]), cp_h > 0)

    elif kind == "view_change":
        f = int(vec["f"])
        rho = int(vec["round"])
        msgs = parse_vc_msgs(list(vec["msgs"]))
        cmp_bool("req1_payload", bool(vec["req1_payload"]), vc_req1_payload(msgs))
        cmp_bool("req2_corr", bool(vec["req2_corr"]), vc_req2_corr(f, msgs))
        cmp_bool("req3_noover", bool(vec["req3_noover"]), vc_req3_noover(msgs))
        cmp_bool("req4_recon", bool(vec["req4_recon"]), vc_req4_recon(msgs))
        cmp_bool("all_reqs_ok", bool(vec["all_reqs_ok"]), vc_all_reqs_ok(f, msgs))
        cmp_opt_int("clean_selected", vec["clean_selected"], select_new_view_req(msgs, rho))
        cmp_opt_int(
            "buggy_lowest_selected",
            vec["buggy_lowest_selected"],
            select_new_view_req_buggy_lowest(msgs, rho),
        )

    elif kind == "tcb_and_bug":
        t1, ow, vn = int(vec["tier1_loc"]), int(vec["owned_loc"]), int(vec["vendor_loc"])
        slot = int(vec["bug_slot"])
        ex_ok, inc_ok, gaming = eval_dual_tcb(t1, ow, vn)
        c_ok, b_ok = eval_bug_slot(slot)
        cmp_bool("ex_vendor_ok", bool(vec["ex_vendor_ok"]), ex_ok)
        cmp_bool("inclusive_ok", bool(vec["inclusive_ok"]), inc_ok)
        cmp_bool("gaming_detected", bool(vec["gaming_detected"]), gaming)
        cmp_bool("bug_clean_ok", bool(vec["bug_clean_ok"]), c_ok)
        cmp_bool("bug_buggy_ok", bool(vec["bug_buggy_ok"]), b_ok)

    elif kind == "outward_gate":
        l_lo = pair_to_frac(list(vec["lhs_lo"]))
        l_hi = pair_to_frac(list(vec["lhs_hi"]))
        r_lo = pair_to_frac(list(vec["rhs_lo"]))
        r_hi = pair_to_frac(list(vec["rhs_hi"]))
        cmp_verdict("verdict", str(vec["verdict"]), outward_le_gate(l_lo, l_hi, r_lo, r_hi))

    else:
        diffs.append(f"unknown vector kind: {kind}")

    return len(diffs) == 0, scalars, diffs


def run_parity(
    golden_path: Path,
    *,
    receipt_path: Path | None = None,
) -> dict[str, Any]:
    raw = golden_path.read_bytes().replace(b"\r\n", b"\n")
    golden_sha = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw.decode("utf-8"))
    vectors: list[dict[str, Any]] = list(data["vectors"])

    family_counts: dict[str, dict[str, int]] = {}
    all_scalars: list[tuple[Fraction, Fraction]] = []
    failures: list[dict[str, Any]] = []
    passed = 0

    for vec in vectors:
        fam = str(vec["family"])
        fc = family_counts.setdefault(fam, {"total": 0, "passed": 0})
        fc["total"] += 1
        ok, scalars, diffs = _verify_vector(vec)
        all_scalars.extend(scalars)
        if ok:
            passed += 1
            fc["passed"] += 1
        else:
            failures.append({"id": vec["id"], "family": fam, "diffs": diffs})

    total = len(vectors)
    agreement_rate = (passed / total) if total > 0 else 0.0
    xs = [float(a) for a, _ in all_scalars]
    ys = [float(b) for _, b in all_scalars]
    max_abs_drift = max((float(abs(a - b)) for a, b in all_scalars), default=0.0)
    r_val = _pearson_r(xs, ys)

    status = (
        "PASS"
        if total >= 128
        and passed == total
        and agreement_rate == 1.0
        and r_val == 1.0
        and max_abs_drift == 0.0
        else "FAIL"
    )
    report: dict[str, Any] = {
        "schema_version": "dispersedbftcert.parity_receipt.v1",
        "paper_arxiv": "2611.24833",
        "status": status,
        "golden_vectors_sha256": golden_sha,
        "total_vectors": total,
        "passed_vectors": passed,
        "scalar_comparisons": len(all_scalars),
        "agreement_rate": agreement_rate,
        "pearson_r": r_val,
        "max_abs_drift": max_abs_drift,
        "families": family_counts,
        "failures": failures,
    }
    if receipt_path is not None:
        receipt_path.parent.mkdir(parents=True, exist_ok=True)
        receipt_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    return report


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="DispersedBftCert Golden-Vector Parity Verifier")
    ap.add_argument(
        "--golden",
        default=str(REPO_ROOT / "artifacts" / "golden_vectors.json"),
        help="Path to Lean-emitted golden_vectors.json",
    )
    ap.add_argument(
        "--receipt",
        default=str(REPO_ROOT / "artifacts" / "parity_receipt.json"),
        help="Path to write deterministic parity receipt JSON",
    )
    ap.add_argument("--no-write", action="store_true")
    ap.add_argument("--strict", action="store_true")
    args = ap.parse_args(argv)

    rec_path = None if args.no_write else Path(args.receipt)
    rep = run_parity(Path(args.golden), receipt_path=rec_path)
    print(json.dumps(rep, indent=2))
    return 0 if rep["status"] == "PASS" else 2


if __name__ == "__main__":
    raise SystemExit(main())
