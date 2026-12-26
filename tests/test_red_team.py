"""Red-team RT1-RT4 & BugCert B01-B08 separation test suite for DispersedBftCert."""

from __future__ import annotations

from python.dispersedbft_engine import eval_bug_slot
from python.redteam_suite import run_redteam_suite


def test_redteam_all_four_classes_pass() -> None:
    rep = run_redteam_suite(receipt_path=None)
    assert rep["status"] == "PASS"
    assert rep["total_classes"] == 4
    assert rep["passed_classes"] == 4
    for cls in rep["classes"]:
        assert cls["status"] == "PASS"


def test_all_eight_bug_slots_strictly_separated() -> None:
    for slot in range(1, 9):
        clean_ok, buggy_ok = eval_bug_slot(slot)
        assert clean_ok is True
        assert buggy_ok is False


def test_rt1_split_brain_and_merkle_invariants() -> None:
    rep = run_redteam_suite(receipt_path=None)
    rt1 = rep["classes"][0]
    assert rt1["n3f_split_brain_witnesses"] == 14
    assert rt1["resilient_overlap_ok"] == rt1["resilient_quorum_trials"]
    assert rt1["merkle_tamper_rejected"] == rt1["merkle_checks"]


def test_rt4_ieee754_mirage_caught() -> None:
    rep = run_redteam_suite(receipt_path=None)
    rt4 = rep["classes"][3]
    assert rt4["float64_mirage_triggered"] is True
    assert rt4["outward_gate_verdict"] == "UNRESOLVED_NUMERICAL"
    assert rt4["mirage_caught"] is True
