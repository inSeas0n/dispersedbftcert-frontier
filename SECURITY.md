# Security Policy

## Scope & Defensive-Only Verification Posture

`DispersedBftCert` (`dispersedbftcert-frontier`) is a defensive-only formal verification and cross-language parity repository certifying DispersedBFT optimal $`(n-1 : n-f-1)`$ information dispersal, Remark 1 Reed-Solomon parity rotation, Byzantine quorum intersection (`n > 3f`), `DBFT-ds`/`DBFT-mp` proposal consistency (`Theorem 2`), normal-case commit invariants (`Theorems 3–4`), dark-replica checkpoint recovery (`Example 2`, `Theorem 5`), inductive view-change `Invariant 6` (`Corollaries 1–2`, `Theorem 7`), and compositional consensus safety (`Theorems 8–9`, `arXiv:2611.24833`) in Pure-`Init` Lean `4.37.0` paired with a stdlib-only exact-rational Python reference engine.

- **Fail-closed numerical gate:** The Pillar 1/5 outward IEEE-754 interval gate (`dbftOutwardLeGate` / `outward_le_gate`) rejects floating-point bandwidth/quorum rounding mirages (`fl(ratio) <= 1.5` when exact `ratio > 3/2`) by returning `UNRESOLVED_NUMERICAL`.
- **Read-only local telemetry audit:** `scripts/channel1_connectome_bft_audit.py` operates strictly read-only (`?mode=ro` over a temporary copy of local Connectome SQLite/JSON telemetry or deterministic CI fallback, `0` mutations to external state, `0 B` GPU) and emits path-redacted receipts.
- **Zero external network calls:** All Lean proofs, negative controls, `BugCert` disproofs, golden-vector parity checks, red-team tests, and verification scripts run deterministically offline (`0` network mutations, `0` exploit or DoS payloads).

## Reporting a Security or Soundness Issue

For soundness bugs, TCB scanner gaps, or reproducibility defects in `DispersedBftCert` verification artifacts, please contact **Jordan D. Endres** (`jdendres93@gmail.com`).
