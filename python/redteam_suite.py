#!/usr/bin/env python3
"""4-class adversarial red-team verification suite (`RT1`-`RT4`) for DispersedBftCert (arXiv:2611.24833).

Classes:
  - RT1: Split-brain & `n = 3f` sweeps (`f = 1..14`, `1,400` quorum trials), `DBFT-mp` Merkle-proof
         tamper rejection (`100%`), and `Remark 1` parity-rotation uniformity (`n = 4..43`).
  - RT2: Dark-replica (`Example 2`) & `CheckPoint`/`Inform` forgery (`Theorem 5`, `B03`, `B04`).
  - RT3: View-Change Requirements 1-4 (`req:payload`, `req:corr`, `req:noover`, `req:recon`) and
         500 multi-view rollback fuzzing trajectories vs `B06`/`B07` attacks.
  - RT4: All 8 `BugCert` disproof witnesses (`B01`-`B08`) + live IEEE-754 float64 rounding mirage
         caught fail-closed as `UNRESOLVED_NUMERICAL` via `math.nextafter` outward intervals.
"""

from __future__ import annotations

import argparse
import json
import random
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from python.dispersedbft_engine import (  # noqa: E402
    RoundClaim,
    ViewChangeMsg,
    and2_count,
    and3_count,
    and_not_count,
    check_f_plus_one_quorum,
    client_confirm_threshold,
    count_parity_hits_in_window,
    eval_bug_slot,
    ida_bandwidth_factor,
    ida_ceiling_bound_ok,
    ida_total_bytes,
    merkle_tree_root_and_proofs,
    merkle_verify_proof,
    outward_float_band,
    outward_le_gate,
    pbft_primary_egress,
    select_new_view_req,
    select_new_view_req_buggy_lowest,
    vc_all_reqs_ok,
    vc_req2_corr,
)


def _run_rt1_split_brain_and_dispersal() -> dict[str, Any]:
    rng = random.Random(261124833)
    resilient_trials = 0
    resilient_overlap_ok = 0
    n3f_split_brain_found = 0

    for f in range(1, 15):
        # 1a. Verify concrete split-brain at n = 3f (0 honest overlap)
        n_bad = 3 * f
        q_bad = n_bad - f  # 2f
        honest_bad = [0] * f + [1] * (2 * f)
        s1_bad = [1] * f + [1] * f + [0] * f
        s2_bad = [1] * f + [0] * f + [1] * f
        assert sum(s1_bad) == q_bad and sum(s2_bad) == q_bad
        if and3_count(honest_bad, s1_bad, s2_bad) == 0:
            n3f_split_brain_found += 1

        # 1b. Randomized quorum trials at n = 3f + 1 (n > 3f)
        n_ok = 3 * f + 1
        q_ok = n_ok - f
        honest_ok = [0] * f + [1] * (n_ok - f)
        indices = list(range(n_ok))
        for _ in range(100):
            resilient_trials += 1
            pick1 = set(rng.sample(indices, q_ok))
            pick2 = set(rng.sample(indices, q_ok))
            b1 = [1 if i in pick1 else 0 for i in indices]
            b2 = [1 if i in pick2 else 0 for i in indices]
            if and3_count(honest_ok, b1, b2) >= n_ok - 3 * f:
                resilient_overlap_ok += 1

    # 1c. DBFT-mp Merkle proof tamper rejection + IDA ceiling & PBFT egress checks (n = 4..43)
    merkle_checks = 0
    merkle_tamper_rejected = 0
    rot_uniform_ok = 0
    ida_bound_ok = 0
    scale_ns = [4, 7, 13, 19, 25, 31, 37, 43]
    for n in scale_ns:
        f = (n - 1) // 3
        p = n - 1
        sz = 128000  # Paper Sec. 4.1 default: 128 B * C=100 * B=10
        if (
            ida_ceiling_bound_ok(n, f, sz)
            and ida_total_bytes(n, f, sz) <= pbft_primary_egress(n, sz)
            and ida_bandwidth_factor(n, f) <= Fraction(3, 2)
        ):
            ida_bound_ok += 1
        # Check every backup hits exactly f parity positions over an (n - 1)-round window
        if all(count_parity_hits_in_window(n, f, p, idx, p) == f for idx in range(p)):
            rot_uniform_ok += 1
        # Merkle tree authentication for DBFT-mp
        slices = [f"n={n}|slice={i}|payload=v0".encode() for i in range(p)]
        root, proofs = merkle_tree_root_and_proofs(slices)
        for idx in range(min(p, 8)):
            merkle_checks += 1
            good = merkle_verify_proof(slices[idx], proofs[idx], root)
            tampered = merkle_verify_proof(slices[idx] + b"X", proofs[idx], root)
            if good and (not tampered):
                merkle_tamper_rejected += 1

    passed = (
        n3f_split_brain_found == 14
        and resilient_overlap_ok == resilient_trials
        and ida_bound_ok == len(scale_ns)
        and rot_uniform_ok == len(scale_ns)
        and merkle_tamper_rejected == merkle_checks
    )
    return {
        "class": "RT1_split_brain_and_dispersal",
        "status": "PASS" if passed else "FAIL",
        "n3f_split_brain_witnesses": n3f_split_brain_found,
        "resilient_quorum_trials": resilient_trials,
        "resilient_overlap_ok": resilient_overlap_ok,
        "ida_scale_bound_ok": ida_bound_ok,
        "rotation_uniform_ok": rot_uniform_ok,
        "merkle_tamper_rejected": merkle_tamper_rejected,
        "merkle_checks": merkle_checks,
    }


def _run_rt2_dark_replica_and_checkpoint() -> dict[str, Any]:
    rng = random.Random(261124834)
    dark_trials = 0
    dark_confirm_ok = 0
    cp_honest_ok = 0
    forged_f_exploits = 0

    for f in range(1, 15):
        n = 3 * f + 1
        honest = [0] * f + [1] * (n - f)
        honest_ids = list(range(f, n))
        all_ids = list(range(n))

        # Forged f-threshold CheckPoint / Inform from the f Byzantine replicas alone (0 honest!)
        byz_only = [1 if i < f else 0 for i in all_ids]
        if (
            sum(byz_only) == f
            and and2_count(honest, byz_only) == 0
            and not check_f_plus_one_quorum(f, sum(byz_only))
        ):
            forged_f_exploits += 1

        for _ in range(30):
            dark_trials += 1
            g_size = rng.randint(0, f)
            dark_set = set(rng.sample(honest_ids, g_size))
            dark_bits = [1 if i in dark_set else 0 for i in all_ids]
            non_dark_h = and_not_count(honest, dark_bits)
            if non_dark_h >= n - 2 * f and non_dark_h >= client_confirm_threshold(f):
                dark_confirm_ok += 1

            cp_pick = set(rng.sample(all_ids, f + 1))
            cp_bits = [1 if i in cp_pick else 0 for i in all_ids]
            if check_f_plus_one_quorum(f, sum(cp_bits)) and and2_count(honest, cp_bits) >= 1:
                cp_honest_ok += 1

    passed = (
        forged_f_exploits == 14
        and dark_confirm_ok == dark_trials
        and cp_honest_ok == dark_trials
    )
    return {
        "class": "RT2_dark_replica_and_checkpoint",
        "status": "PASS" if passed else "FAIL",
        "dark_trials": dark_trials,
        "dark_confirm_ok": dark_confirm_ok,
        "cp_honest_witness_ok": cp_honest_ok,
        "byz_f_forgery_blocked": forged_f_exploits,
    }


def _run_rt3_view_change_fuzzing() -> dict[str, Any]:
    rng = random.Random(261124835)
    trajectories = 500
    clean_inv6_preserved = 0
    b06_caught = 0
    b07_caught = 0

    for t in range(trajectories):
        f = rng.choice([1, 2, 3, 4])
        n = 3 * f + 1
        committed_view = rng.randint(2, 10)
        committed_req = 1000 + t
        stale_req = 5000 + t
        rho = rng.randint(0, 5)

        # Build a valid (n - f) ViewChange quorum where >= 1 honest witness reports committed_view
        # and other replicas may report older reconstructed views < committed_view.
        msgs: list[ViewChangeMsg] = []
        witness_count = rng.randint(1, n - 2 * f)
        for sid in range(n - f):
            if sid < witness_count:
                msgs.append(
                    ViewChangeMsg(
                        sender=sid,
                        target_view=committed_view + 1,
                        payload_known=True,
                        claims=(RoundClaim("reconstructed", rho, committed_view, committed_req, committed_req),),
                    )
                )
            else:
                older_v = rng.randint(1, committed_view - 1)
                msgs.append(
                    ViewChangeMsg(
                        sender=sid,
                        target_view=committed_view + 1,
                        payload_known=True,
                        claims=(RoundClaim("reconstructed", rho, older_v, stale_req, stale_req),),
                    )
                )
        rng.shuffle(msgs)
        if vc_all_reqs_ok(f, msgs) and select_new_view_req(msgs, rho) == committed_req:
            clean_inv6_preserved += 1
        if select_new_view_req_buggy_lowest(msgs, rho) == stale_req:
            b07_caught += 1

        # Inject B06 uncorroborated fabricated `executed` claim from 1 Byzantine sender
        forged_msgs = [
            ViewChangeMsg(
                sender=999,
                target_view=committed_view + 1,
                payload_known=True,
                claims=(RoundClaim("executed", rho, committed_view, 999999, 999999),),
            )
        ] + msgs[:-1]
        if (not vc_req2_corr(f, forged_msgs)) and (not vc_all_reqs_ok(f, forged_msgs)):
            b06_caught += 1

    passed = (
        clean_inv6_preserved == trajectories
        and b06_caught == trajectories
        and b07_caught == trajectories
    )
    return {
        "class": "RT3_view_change_and_rollback",
        "status": "PASS" if passed else "FAIL",
        "trajectories": trajectories,
        "clean_inv6_preserved": clean_inv6_preserved,
        "b06_uncorroborated_rejected": b06_caught,
        "b07_stale_view_overwrite_caught": b07_caught,
    }


def _run_rt4_bugcerts_and_ieee754_mirage() -> dict[str, Any]:
    slot_results: list[dict[str, Any]] = []
    for slot in range(1, 9):
        c_ok, b_ok = eval_bug_slot(slot)
        slot_results.append({"slot": slot, "clean_ok": c_ok, "buggy_ok": b_ok})
    all_slots_sep = all(r["clean_ok"] and (not r["buggy_ok"]) for r in slot_results)

    # Live IEEE-754 float64 precision collapse:
    # Exact ratio 30000000000000001 / 20000000000000000 > 3/2, yet float64 rounds it to 1.5!
    exact_ratio = Fraction(30000000000000001, 20000000000000000)
    cap = Fraction(3, 2)
    f64_val = float(exact_ratio)
    float_mirage_triggered = (exact_ratio > cap) and (f64_val <= float(cap))
    lo, hi = outward_float_band(f64_val, ulp_pad=2)
    gate_verdict = outward_le_gate(lo, hi, cap, cap)
    mirage_caught = float_mirage_triggered and (gate_verdict == "UNRESOLVED_NUMERICAL")

    passed = all_slots_sep and mirage_caught
    return {
        "class": "RT4_bugcerts_and_ieee754_mirage",
        "status": "PASS" if passed else "FAIL",
        "bug_slots_separated": sum(1 for r in slot_results if r["clean_ok"] and not r["buggy_ok"]),
        "bug_slots_total": len(slot_results),
        "float64_mirage_triggered": float_mirage_triggered,
        "outward_gate_verdict": gate_verdict,
        "mirage_caught": mirage_caught,
    }


def run_redteam_suite(*, receipt_path: Path | None = None) -> dict[str, Any]:
    classes = [
        _run_rt1_split_brain_and_dispersal(),
        _run_rt2_dark_replica_and_checkpoint(),
        _run_rt3_view_change_fuzzing(),
        _run_rt4_bugcerts_and_ieee754_mirage(),
    ]
    passed_classes = sum(1 for c in classes if c["status"] == "PASS")
    status = "PASS" if passed_classes == len(classes) else "FAIL"
    report = {
        "schema_version": "dispersedbftcert.redteam_receipt.v1",
        "paper_arxiv": "2611.24833",
        "status": status,
        "total_classes": len(classes),
        "passed_classes": passed_classes,
        "classes": classes,
    }
    if receipt_path is not None:
        receipt_path.parent.mkdir(parents=True, exist_ok=True)
        receipt_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    return report


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="DispersedBftCert 4-Class Red-Team Suite")
    ap.add_argument(
        "--receipt",
        default=str(REPO_ROOT / "artifacts" / "redteam_receipt.json"),
        help="Path to write deterministic red-team receipt JSON",
    )
    ap.add_argument("--no-write", action="store_true")
    ap.add_argument("--strict", action="store_true")
    args = ap.parse_args(argv)

    rec_path = None if args.no_write else Path(args.receipt)
    rep = run_redteam_suite(receipt_path=rec_path)
    print(json.dumps(rep, indent=2))
    return 0 if rep["status"] == "PASS" else 2


if __name__ == "__main__":
    raise SystemExit(main())
