"""Stdlib-only exact-rational & outward-interval reference engine for DispersedBFT (arXiv:2611.24833).

Mirrors all five formal pillars of `lean/DispersedBftCert/` with zero third-party dependencies:
  - Pillar 1: Optimal `(n-1 : n-f-1)` IDA slice ceiling, `(3/2) * ||mu||` bound, PBFT primary
    egress reduction (`Example 1`), Remark 1 round-robin Reed-Solomon parity rotation, and
    fail-closed outward IEEE-754 interval gate (`math.nextafter` + `fractions.Fraction`).
  - Pillar 2: Byzantine quorum intersection (`n > 3f`), `Theorem 2` (`DBFT-ds`/`DBFT-mp` Merkle
    proof authentication), `Theorem 3` (`thm:nc_good`), and `Theorem 4` (`thm:commit_inv`).
  - Pillar 3: `Example 2` dark-replica partition and `Theorem 5` (`thm:outofdark`) `f + 1`
    `CheckPoint` & `Inform` quorum verification.
  - Pillar 4: Failure amplification (`f + 1`) / synchronization (`n - f`), `Definition 2` state
    summaries, View-Change Requirements 1-4, `Corollaries 1-2`, and `Theorem 7` (`Invariant 6`).
  - Pillar 5: Anti-Goodhart Dual-TCB accounting and executable `B01`-`B08` bug-vs-clean mirrors.
"""

from __future__ import annotations

import hashlib
import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Any


def pair_to_frac(pair: list[int]) -> Fraction:
    if len(pair) != 2 or pair[1] <= 0:
        raise ValueError(f"Invalid rational pair: {pair!r}")
    return Fraction(int(pair[0]), int(pair[1]))


def frac_to_pair(val: Fraction) -> list[int]:
    return [int(val.numerator), int(val.denominator)]


# ---------------------------------------------------------------------------
# Pillar 1: Optimal (n-1 : n-f-1) IDA Dispersal, Bandwidth & Remark 1 Rotation
# ---------------------------------------------------------------------------


def ceil_div(sz: int, q: int) -> int:
    if q <= 0:
        return 0
    return (sz + q - 1) // q


def bft_resilient(n: int, f: int) -> bool:
    return f > 0 and n > 3 * f


def ida_p(n: int) -> int:
    return max(0, n - 1)


def ida_q(n: int, f: int) -> int:
    return max(0, n - f - 1)


def ida_slice_bytes(n: int, f: int, sz: int) -> int:
    return ceil_div(sz, ida_q(n, f))


def ida_total_bytes(n: int, f: int, sz: int) -> int:
    return ida_p(n) * ida_slice_bytes(n, f, sz)


def pbft_primary_egress(n: int, sz: int) -> int:
    return ida_p(n) * sz


def ida_bandwidth_factor(n: int, f: int) -> Fraction:
    q = ida_q(n, f)
    if q <= 0:
        return Fraction(0, 1)
    return Fraction(ida_p(n), q)


def ida_ceiling_bound_ok(n: int, f: int, sz: int) -> bool:
    p = ida_p(n)
    q = ida_q(n, f)
    tot = ida_total_bytes(n, f, sz)
    q_m1 = max(0, q - 1)
    return 2 * q * tot <= 3 * q * sz + 2 * p * q_m1


def rs_rotate_step(m: int, idx: int) -> int:
    return (idx + (m - 1)) % m


def rs_rotate_inv(m: int, idx: int) -> int:
    return (idx + 1) % m


def rs_rotate_iter(m: int, rounds: int, idx: int) -> int:
    pos = idx
    for _ in range(rounds):
        pos = rs_rotate_step(m, pos)
    return pos


def is_systematic_pos(n: int, f: int, pos: int) -> bool:
    return pos < ida_q(n, f)


def is_parity_pos(n: int, f: int, pos: int) -> bool:
    return ida_q(n, f) <= pos < ida_p(n)


def count_parity_hits_in_window(n: int, f: int, m: int, idx: int, window: int) -> int:
    hits = 0
    for r in range(window):
        if is_parity_pos(n, f, rs_rotate_iter(m, r, idx)):
            hits += 1
    return hits


# ---------------------------------------------------------------------------
# Pillar 1/5: Outward IEEE-754 Interval Gate (Fail-Closed)
# ---------------------------------------------------------------------------


def outward_float_band(val: float, ulp_pad: int = 1) -> tuple[Fraction, Fraction]:
    """Return a sound outward exact-Fraction enclosure [lo, hi] around IEEE-754 float `val`."""
    if not math.isfinite(val):
        raise ValueError("Non-finite float cannot form a bounded outward interval")
    lo_f = val
    hi_f = val
    for _ in range(max(1, ulp_pad)):
        lo_f = math.nextafter(lo_f, -math.inf)
        hi_f = math.nextafter(hi_f, math.inf)
    return Fraction(lo_f), Fraction(hi_f)


def outward_le_gate(
    lhs_lo: Fraction,
    lhs_hi: Fraction,
    rhs_lo: Fraction,
    rhs_hi: Fraction,
) -> str:
    """Fail-closed 3-way interval comparison matching Lean `dbftOutwardLeGate`."""
    if lhs_hi <= rhs_lo:
        return "CERTIFIED_VALID"
    if rhs_hi < lhs_lo:
        return "CERTIFIED_INVALID"
    return "UNRESOLVED_NUMERICAL"


# ---------------------------------------------------------------------------
# Pillar 2: BFT Quorum Intersection, DBFT-mp Merkle Proofs & Commit Invariant
# ---------------------------------------------------------------------------


def mask_count(bits: list[int]) -> int:
    return sum(1 for b in bits if b != 0)


def and2_count(a: list[int], b: list[int]) -> int:
    return sum(1 for x, y in zip(a, b, strict=True) if x != 0 and y != 0)


def and_not_count(a: list[int], b: list[int]) -> int:
    return sum(1 for x, y in zip(a, b, strict=True) if x != 0 and y == 0)


def and3_count(a: list[int], b: list[int], c: list[int]) -> int:
    return sum(1 for x, y, z in zip(a, b, c, strict=True) if x != 0 and y != 0 and z != 0)


def honest_total_slices_good(n: int, f: int) -> int:
    return 1 + max(0, n - f - 2)


def honest_other_commits_good(n: int, f: int) -> int:
    return max(0, n - f - 1)


def _sha256_bytes(data: bytes) -> bytes:
    return hashlib.sha256(data).digest()


def merkle_tree_root_and_proofs(leaves: list[bytes]) -> tuple[bytes, list[list[tuple[str, bytes]]]]:
    """Deterministic SHA-256 Merkle tree for DBFT-mp slice authentication (`Sec. 3.2`)."""
    if not leaves:
        return _sha256_bytes(b""), []
    n = len(leaves)
    level = [_sha256_bytes(b"\x00" + leaf) for leaf in leaves]
    levels: list[list[bytes]] = [level]
    while len(level) > 1:
        if len(level) % 2 == 1:
            level = level + [level[-1]]
            levels[-1] = level
        nxt = [_sha256_bytes(b"\x01" + level[i] + level[i + 1]) for i in range(0, len(level), 2)]
        levels.append(nxt)
        level = nxt
    root = levels[-1][0]
    proofs: list[list[tuple[str, bytes]]] = []
    for orig_idx in range(n):
        idx = orig_idx
        proof: list[tuple[str, bytes]] = []
        for lv in levels[:-1]:
            if idx % 2 == 0:
                proof.append(("R", lv[idx + 1]))
            else:
                proof.append(("L", lv[idx - 1]))
            idx //= 2
        proofs.append(proof)
    return root, proofs


def merkle_verify_proof(leaf: bytes, proof: list[tuple[str, bytes]], expected_root: bytes) -> bool:
    h = _sha256_bytes(b"\x00" + leaf)
    for side, sib in proof:
        if side == "R":
            h = _sha256_bytes(b"\x01" + h + sib)
        else:
            h = _sha256_bytes(b"\x01" + sib + h)
    return h == expected_root


# ---------------------------------------------------------------------------
# Pillar 3: Example 2 Dark Replicas & Theorem 5 Checkpoint Recovery
# ---------------------------------------------------------------------------


def client_confirm_threshold(f: int) -> int:
    return f + 1


def checkpoint_quorum_threshold(f: int) -> int:
    return f + 1


def check_f_plus_one_quorum(f: int, received_count: int) -> bool:
    return received_count >= f + 1


# ---------------------------------------------------------------------------
# Pillar 4: View-Change State Summaries, Requirements 1-4 & Selection Rules
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class RoundClaim:
    kind: str  # "executed" or "reconstructed"
    round: int
    claim_view: int
    req_hash: int
    prop_hash: int


@dataclass(frozen=True)
class ViewChangeMsg:
    sender: int
    target_view: int
    payload_known: bool
    claims: tuple[RoundClaim, ...]


def msg_supports_req(msg: ViewChangeMsg, rho: int, req_hash: int) -> bool:
    return any(c.round == rho and c.req_hash == req_hash for c in msg.claims)


def count_corroborators(msgs: list[ViewChangeMsg], sender_id: int, rho: int, req_hash: int) -> int:
    return sum(
        1 for m in msgs if m.sender != sender_id and msg_supports_req(m, rho, req_hash)
    )


def vc_req1_payload(msgs: list[ViewChangeMsg]) -> bool:
    return all(m.payload_known for m in msgs)


def vc_req2_corr(f: int, msgs: list[ViewChangeMsg]) -> bool:
    for m in msgs:
        for c in m.claims:
            if c.kind == "executed":
                if count_corroborators(msgs, m.sender, c.round, c.req_hash) < f:
                    return False
    return True


def vc_req3_noover(msgs: list[ViewChangeMsg]) -> bool:
    for m1 in msgs:
        for m2 in msgs:
            for c1 in m1.claims:
                if c1.kind != "executed":
                    continue
                for c2 in m2.claims:
                    if c2.kind == "executed" and c1.round == c2.round and c1.req_hash != c2.req_hash:
                        return False
    return True


def vc_req4_recon(msgs: list[ViewChangeMsg]) -> bool:
    for m1 in msgs:
        for m2 in msgs:
            for c1 in m1.claims:
                if c1.kind != "reconstructed":
                    continue
                for c2 in m2.claims:
                    if (
                        c2.kind == "reconstructed"
                        and c1.round == c2.round
                        and c1.claim_view == c2.claim_view
                        and (c1.req_hash != c2.req_hash or c1.prop_hash != c2.prop_hash)
                    ):
                        return False
    return True


def vc_distinct_senders(msgs: list[ViewChangeMsg]) -> bool:
    senders = [m.sender for m in msgs]
    return len(senders) == len(set(senders))


def vc_all_reqs_ok(f: int, msgs: list[ViewChangeMsg]) -> bool:
    return (
        vc_distinct_senders(msgs)
        and vc_req1_payload(msgs)
        and vc_req2_corr(f, msgs)
        and vc_req3_noover(msgs)
        and vc_req4_recon(msgs)
    )


def claims_for_round(msgs: list[ViewChangeMsg], rho: int) -> list[RoundClaim]:
    out: list[RoundClaim] = []
    for m in msgs:
        for c in m.claims:
            if c.round == rho:
                out.append(c)
    return out


def pick_highest_view_claim(claims: list[RoundClaim]) -> RoundClaim | None:
    """Matches Lean structural right-fold `pickHighestViewClaim` (strict `<` updates)."""
    best: RoundClaim | None = None
    for c in reversed(claims):
        if best is None or best.claim_view < c.claim_view:
            best = c
    return best


def pick_lowest_view_claim(claims: list[RoundClaim]) -> RoundClaim | None:
    """Matches Lean buggy `pickLowestViewClaim` (strict `<` updates)."""
    worst: RoundClaim | None = None
    for c in reversed(claims):
        if worst is None or c.claim_view < worst.claim_view:
            worst = c
    return worst


def select_new_view_req(msgs: list[ViewChangeMsg], rho: int) -> int | None:
    rc = claims_for_round(msgs, rho)
    execs = [c for c in rc if c.kind == "executed"]
    if execs:
        return execs[0].req_hash
    best = pick_highest_view_claim(rc)
    return best.req_hash if best is not None else None


def select_new_view_req_buggy_lowest(msgs: list[ViewChangeMsg], rho: int) -> int | None:
    rc = claims_for_round(msgs, rho)
    worst = pick_lowest_view_claim(rc)
    return worst.req_hash if worst is not None else None


def parse_vc_msgs(raw_msgs: list[dict[str, Any]]) -> list[ViewChangeMsg]:
    out: list[ViewChangeMsg] = []
    for rm in raw_msgs:
        claims = tuple(
            RoundClaim(
                kind=str(rc["kind"]),
                round=int(rc["round"]),
                claim_view=int(rc["claim_view"]),
                req_hash=int(rc["req_hash"]),
                prop_hash=int(rc["prop_hash"]),
            )
            for rc in rm["claims"]
        )
        out.append(
            ViewChangeMsg(
                sender=int(rm["sender"]),
                target_view=int(rm["target_view"]),
                payload_known=bool(rm["payload_known"]),
                claims=claims,
            )
        )
    return out


# ---------------------------------------------------------------------------
# Pillar 5: Dual-TCB & Executable B01-B08 BugCert Mirrors
# ---------------------------------------------------------------------------


def eval_dual_tcb(tier1_loc: int, owned_loc: int, vendor_loc: int) -> tuple[bool, bool, bool]:
    ex_ok = tier1_loc * 100 <= 5 * owned_loc
    inc_ok = tier1_loc * 100 <= 5 * (owned_loc + vendor_loc)
    gaming = inc_ok and (not ex_ok)
    return ex_ok, inc_ok, gaming


def eval_bug_slot(slot: int) -> tuple[bool, bool]:
    """Exact mirror of Lean `EmitGoldenVectors.evalBugSlot` across B01-B08."""
    if slot == 1:
        f, faulty = 2, 2
        n_clean, n_bug = 3 * f + 1, 3 * f
        clean = (n_clean - faulty) < 2 * ((n_clean - f) - faulty)
        buggy = (n_bug - faulty) < 2 * ((n_bug - f) - faulty)
        return clean, buggy
    if slot == 2:
        n, f = 4, 1
        honest = n - f
        clean = honest < ((n - f) - f) + (n - 2 * f)
        buggy = honest < ((n - f - 1) - f) + (n - 2 * f)
        return clean, buggy
    if slot == 3:
        f, byz = 1, 1
        return byz < client_confirm_threshold(f), byz < f
    if slot == 4:
        f, byz = 1, 1
        return byz < checkpoint_quorum_threshold(f), byz < f
    if slot == 5:
        n, f, idx = 4, 1, 0
        clean = count_parity_hits_in_window(n, f, n - 1, idx, n - 1) > 0
        buggy = is_parity_pos(n, f, idx)
        return clean, buggy
    if slot == 6:
        w6 = [
            ViewChangeMsg(0, 2, True, (RoundClaim("executed", 0, 1, 999, 999),)),
            ViewChangeMsg(1, 2, True, (RoundClaim("reconstructed", 0, 1, 42, 42),)),
            ViewChangeMsg(2, 2, True, (RoundClaim("reconstructed", 0, 1, 42, 42),)),
        ]
        clean = (not vc_all_reqs_ok(1, w6)) or vc_req2_corr(1, w6)
        buggy_accept = vc_req1_payload(w6) and vc_req3_noover(w6) and vc_req4_recon(w6)
        buggy = (not buggy_accept) or vc_req2_corr(1, w6)
        return clean, buggy
    if slot == 7:
        w7 = [
            ViewChangeMsg(1, 3, True, (RoundClaim("reconstructed", 0, 1, 10, 10),)),
            ViewChangeMsg(2, 3, True, (RoundClaim("reconstructed", 0, 2, 42, 42),)),
            ViewChangeMsg(3, 3, True, (RoundClaim("reconstructed", 0, 2, 42, 42),)),
        ]
        return select_new_view_req(w7, 0) == 42, select_new_view_req_buggy_lowest(w7, 0) == 42
    # Slot 8: B08 float64 bandwidth rounding mirage
    exact = Fraction(30000000000000001, 20000000000000000)
    cap = Fraction(3, 2)
    lo = Fraction(1499999999999999, 1000000000000000)
    hi = Fraction(1500000000000001, 1000000000000000)
    verdict = outward_le_gate(lo, hi, cap, cap)
    clean = (verdict != "CERTIFIED_VALID") or (exact <= cap)
    naive_float_le = float(exact) <= float(cap)
    buggy = (not naive_float_le) or (exact <= cap)
    return clean, buggy
