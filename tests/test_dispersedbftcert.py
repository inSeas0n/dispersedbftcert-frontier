"""Core unit, golden-vector parity, Channel-1 read-only, and Dual-TCB tests for DispersedBftCert."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path

from python.dispersedbft_engine import (
    RoundClaim,
    ViewChangeMsg,
    bft_resilient,
    count_parity_hits_in_window,
    eval_dual_tcb,
    ida_bandwidth_factor,
    ida_ceiling_bound_ok,
    ida_total_bytes,
    merkle_tree_root_and_proofs,
    merkle_verify_proof,
    outward_float_band,
    outward_le_gate,
    pbft_primary_egress,
    rs_rotate_inv,
    rs_rotate_iter,
    rs_rotate_step,
    select_new_view_req,
    vc_all_reqs_ok,
)
from python.verify_parity import run_parity
from scripts.channel1_connectome_bft_audit import run_channel1_audit
from scripts.trust_audit import run_hard_negative_self_tests, scan_trust_boundary

REPO_ROOT = Path(__file__).resolve().parent.parent


def test_ida_three_halves_and_pbft_egress_reduction() -> None:
    for f in range(1, 15):
        n = 3 * f + 1
        assert bft_resilient(n, f)
        assert ida_bandwidth_factor(n, f) == Fraction(3, 2)
        for sz in (0, 1, 127, 128000, 128005):
            assert ida_ceiling_bound_ok(n, f, sz)
            assert ida_total_bytes(n, f, sz) <= pbft_primary_egress(n, sz)
        # Divisible exact q-fold reduction vs PBFT at n = 43, f = 14 (q = 28)
        if n == 43:
            sz_div = 28 * 4096
            assert 28 * ida_total_bytes(n, f, sz_div) == pbft_primary_egress(n, sz_div)


def test_remark1_rs_rotation_bijection_and_fairness() -> None:
    for n, f in [(4, 1), (7, 2), (13, 4), (43, 14)]:
        m = n - 1
        for i in range(m):
            assert rs_rotate_inv(m, rs_rotate_step(m, i)) == i
            assert rs_rotate_step(m, rs_rotate_inv(m, i)) == i
            assert rs_rotate_iter(m, m, i) == i
            assert count_parity_hits_in_window(n, f, m, i, m) == f


def test_dbft_mp_merkle_authentication() -> None:
    slices = [f"slice-{i}".encode() for i in range(42)]
    root, proofs = merkle_tree_root_and_proofs(slices)
    for i, sl in enumerate(slices):
        assert merkle_verify_proof(sl, proofs[i], root)
        assert not merkle_verify_proof(sl + b"tamper", proofs[i], root)


def test_view_change_requirements_and_highest_view_selection() -> None:
    good = [
        ViewChangeMsg(1, 3, True, (RoundClaim("reconstructed", 0, 1, 10, 10),)),
        ViewChangeMsg(2, 3, True, (RoundClaim("reconstructed", 0, 2, 42, 42),)),
        ViewChangeMsg(3, 3, True, (RoundClaim("reconstructed", 0, 2, 42, 42),)),
    ]
    assert vc_all_reqs_ok(1, good)
    assert select_new_view_req(good, 0) == 42


def test_golden_vectors_exact_parity() -> None:
    golden = REPO_ROOT / "artifacts" / "golden_vectors.json"
    rep = run_parity(golden, receipt_path=None)
    assert rep["status"] == "PASS"
    assert rep["total_vectors"] == 128
    assert rep["passed_vectors"] == 128
    assert rep["agreement_rate"] == 1.0
    assert rep["pearson_r"] == 1.0
    assert rep["max_abs_drift"] == 0.0


def test_outward_float_interval_fail_closed() -> None:
    exact = Fraction(30000000000000001, 20000000000000000)
    cap = Fraction(3, 2)
    assert exact > cap
    assert float(exact) <= float(cap)
    lo, hi = outward_float_band(float(exact), ulp_pad=2)
    assert outward_le_gate(lo, hi, cap, cap) == "UNRESOLVED_NUMERICAL"


def test_dual_tcb_anti_goodhart_and_self_tests() -> None:
    ex_ok, inc_ok, gaming = eval_dual_tcb(200, 1000, 6392)
    assert not ex_ok and inc_ok and gaming
    st = run_hard_negative_self_tests()
    assert st["ok"] is True and st["passed_cases"] == 8
    rep = scan_trust_boundary(REPO_ROOT, max_tier1_ratio=0.05)
    assert rep["passed"] is True
    assert rep["anti_goodhart_vendor_excluded"] is True
    assert rep["lean_holes_count"] == 0
    assert rep["python_violations_count"] == 0


def test_channel1_fallback_audit_readonly() -> None:
    rep = run_channel1_audit(fallback_only=True, receipt_path=None)
    assert rep["ok"] is True
    assert rep["read_only_enforced"] is True
    assert rep["external_writes"] == 0
    assert rep["gpu_vram_mib"] == 0
    assert rep["ida_dispersal_bridge"]["all_ceiling_bounds_ok"] is True
    assert rep["dbft_mp_merkle_bridge"]["all_merkle_auth_ok"] is True
