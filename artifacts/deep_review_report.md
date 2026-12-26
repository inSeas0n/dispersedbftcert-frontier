# Blind Deep Review Report: DispersedBftCert-Frontier (v1.0.0)

**Verdict: PASS**

**Summary:** Independent, read-only re-verification and live command replay across all 6 audit areas confirm that `DispersedBftCert-Frontier` (`v1.0.0`, formalizing Nancy Kansal, Celine Sana, and Jelle Hellings, `arXiv:2611.24833`, 2026-11-18) passes every mathematical, kernel-axiom, Palomar-comparator, canon-reuse, Anti-Goodhart Dual-TCB, cross-language parity, red-team, read-only Channel-1, and public-identity/hygiene requirement with **0 blockers**. All 3 Round-1 mathematical blockers (`thm9_dispersedbft_consensus`, `thm8_consistency_all_views`, and `DbftSysStep.viewChange`) plus Minor Observations 1, 2, and 4 were cleanly remediated and independently machine-verified.

---

## Executive Scorecard Across All 6 Audit Areas

| Audit Area | Status | Verified Metrics & Evidence |
| :--- | :---: | :--- |
| **1. Paper Grounding & Mathematical Non-Vacuity** | **PASS** | Tier-1 `SecuritySpec.lean` imports strictly `Vendor.ConstellationCoreSingle` (`0` Tier-2 imports, `10` declarative `Prop`s, `0` `ite` in `Prop`, `0` orphans); all 5 pillars (`P1`–`P5`) non-vacuously formalize `arXiv:2611.24833` with `DbftSysStep.viewChange` proving `Invariant 4.9` non-circularly from `cor2_vc_newview_preserves_executed`, `dbDistinctSenders` enforced in `vcAllReqsOk`, concrete `thm8_consistency_all_views` & `thm9_dispersedbft_consensus`; `8/8` `BugCert`s (`B01`–`B08`) & `8/8` genuine `lean/neg/` kernel refutations (`rc = 1`) |
| **2. Pure-`Init` Lean `4.37.0` Axiom & Palomar Discipline** | **PASS** | `lean/lean-toolchain` `v4.37.0` (no repo-root `lean-toolchain`), `packages: []` (`0` Mathlib), `autoImplicit = true` strictly on excluded `Vendor`, `autoImplicit = false` on owned libs, top-level `-DwarningAsError=true -Dwarn.sorry=true`; `125/125` audited public theorems (`76 []`, `49 [propext]`, `0` `Classical.choice`/`Quot.sound`/`sorryAx`/`native_decide`); `48:48` `Challenge.lean` (`18 []`, `30 [propext]`) <-> `comparator.json` <-> `comparator/dispersedbft.json` exact bijection (`29/29` LF `file_sha256` match, `comparator_hash = 01aeca3434bccecd93d7e1d2b9665d9abd2bdde2d3538dd6213891fc6bc99ac5`) |
| **3. `ConstellationCore v1.8.0` Canon Reuse & Pin** | **PASS** | Exact SHA-256 `6c03d106dc17f9a59e4173aea73acaeedc53fd0a3c4b6d0042de9156b7b7d0b9`, `285,720 B`, `6,392` lines, LF-only, DOI `10.5281/zenodo.25642332`, `anti_goodhart_vendor_excluded = true`; live `rc trust-audit reuse-audit --require-core-pin`: `PIN_VERIFIED`, `53` canon refs across `8/13` pillars (`Protocol`, `CertComb`, `RatQ`, `Consensus`, `WireJson`, `LinAlg`, `BugCert`, `PairwiseWitness`), `0` duplicate candidates |
| **4. Anti-Goodhart Dual-TCB Boundary** | **PASS** | Tier-1 `55 / 5,273 = 1.0430% <= 5.0%` ex-vendor (`Tier-1: 55`, `Tier-2: 700`, `Proofs: 2,501`, `Host: 2,017`, `35` project files), Stratum 5 vendor `5,169` LOC excluded (`10,442` full-repo, `0.5267%`), `0`-LOC delta vs live `rc trust-audit boundary` (`36` files, `8,425` verified, `2,017` host, `0` boundary, `beta_audit = 0.0`, `0 sorry`), `8/8` hard-negative self-tests; `artifacts/rc_trust_boundary_receipt.json` has `"repo_root": "dispersedbftcert-frontier"` and no `generated_utc` |
| **5. Stdlib Python Engine, Parity, Red-Team & Channel-1** | **PASS** | `python/dispersedbft_engine.py` stdlib-only (`Fraction` + `math.nextafter` + `vc_distinct_senders` + SHA-256 Merkle proofs); live Lean re-emit SHA-256 `edec5f72929ae77f8855f37dcb79c3d5005915796759481c3a569a24ea4d3036` matches disk `128/128` (`816` exact checks, `agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`); `4/4` `RT1`–`RT4`; `12/12` pytest; `0` `ruff`/`ty`; strictly RO Channel-1 (`?mode=ro`, `0` external writes, `0 B` GPU, `76` ops = `9,728 B`, `27.954x` egress cut at `n = 43`, `45/45` Merkle tamper rejects) |
| **6. Public Identity, Docs, Metadata & Hygiene** | **PASS** | Full Jordan D. Endres attribution (`Independent Researcher`, Madison, WI, `jdendres93@gmail.com`, `@inSeas0n`, ORCID `0009-0007-1081-324X`, `https://jordanendres.com`), AI credit (`Gemini 4 Neon (XHigh)`), complete non-affiliation disclaimer, `0` volatile `#N` ordinals, `0` unminted repo DOIs, `0` host paths/usernames, `0` forbidden identity/affiliation labels, `0` BOM/CRLF, `0` stale pre-remediation metrics across all docs/metadata/SVGs, CI hardened (`--no-write` on Channel-1 fallback + full `ty check`) |

---

## Verification of Round-1 Remediation

1. **Non-Circular View-Change Transition (`lean/DispersedBftCert/Spec/ViewChangeRecovery.lean`, `lean/DispersedBftCert/Proofs/ViewChangeRecovery.lean`, `python/dispersedbft_engine.py`):**
   - Verified `dbDistinctSenders` (`vc_distinct_senders` in Python) is structurally enforced inside `vcAllReqsOk` (`vc_all_reqs_ok`), aligning with `arXiv:2611.24833`'s requirement of `n - f` distinct senders.
   - Verified `DbftSysStep.viewChange` constructs the post-state directly from a valid `NewView(v + 1, D)` (`view := s.view + 1`, `executed := s.executed`, `locked := fun rho => match selectNewViewReq D rho with | some r => some r | none => s.locked rho`, `ledger := s.ledger`) with zero circular `hNewExecLocked` / `hLockPres` preconditions.
   - Verified both `dbftTransSys_inv6_preserved` (`Theorem 4.13`) and `thm7_executed_persists_across_views` constructively prove `s'.locked rho = some r0` by invoking `cor2_vc_newview_preserves_executed` (`Corollary 4.12`).
2. **Concrete Cross-View Consistency (`lean/DispersedBftCert/Proofs/CompositionalSafety.lean`, `lean/Challenge.lean`):**
   - Verified `thm8_consistency_all_views` takes concrete `nc : NormalCaseRound n`, `hbft : 3 * nc.f < n`, valid reconstruction quorums `S1, S2`, and reachable `dbftTransSys` states `s0 ~> s`, composing `thm2_proposal_consistency` (`Theorem 4.3`) and `thm7_executed_persists_across_views` (`Theorem 4.13`) to prove `m1 = m2`, `req1 = req2`, `R1 = R2`, `req1 = tau'`, `s.locked rho = some req1`, and `s0.view <= s.view`.
3. **Concrete Consensus Capstone (`lean/DispersedBftCert/Proofs/CompositionalSafety.lean`, `lean/Challenge.lean`):**
   - Verified `thm9_dispersedbft_consensus (n f : Nat) (hbft : 3 * f < n) (hf : 0 < f)` constructively discharges Tier-1 `ConsensusDefinitionSpec` (`Definition 3.1`) directly from `thm8_sys_consistency_across_views`, `thm2_proposal_consistency`, `thm3_normal_case_good_primary`, `thm5_checkpoint_recovery_honest_witness`, `thm7_inv_commit_preserved`, and `client_inform_quorum_honest_witness`.
4. **Metric, Per-Pillar Axiom Split & CI Alignment:**
   - Verified per-file theorem and axiom splits in `lean/VerifyAxioms.lean` match `README.md` verbatim: `Core` `26 (9/17)`, `P1` `13 (2/11)`, `P2` `8 (2/6)`, `P3` `7 (3/4)`, `P4` `14 (7/7)`, `P5` `55 (51/4)` (`CompositionalSafety` `12 (8/4)` + `All` `3 (3/0)` + `B01`–`B08` `40 (40/0)`), `Root` `2 (2/0)`; total `125 (76 [] / 49 [propext])`.
   - Verified `.github/workflows/ci.yml` runs `uv run --no-project --with ty ty check` (full repo) and `python3 -B scripts/channel1_connectome_bft_audit.py --read-only --fallback-only --no-write`.
   - Verified `0` stale pre-remediation metrics (`1.0626%`, `5,176`, `10,345`, `82 []`, `43 [propext]`, `23 []`, `25 [propext]`, `8,332`, `2,013`, `2,425`, `683`) remain across any `.md`, `.txt`, `.yaml`, `.cff`, `.json`, or `.svg` file.

---

## Detailed Evidence Across All 6 Audit Areas

### 1. Paper Grounding & Mathematical Non-Vacuity (`PASS`)
- **Tier-1 `lean/DispersedBftCert/Spec/SecuritySpec.lean`:** Strictly `import Vendor.ConstellationCoreSingle` (`0` Tier-2 imports), `10` declarative `Prop` definitions (`IdaDispersalBandwidthSpec`, `ParityRotationBijectionSpec`, `BftQuorumIntersectionSpec`, `ProposalConsistencySpec`, `NormalCaseCommitInvSpec`, `CheckpointRecoverySpec`, `ViewChangeInvariantSpec`, `ConsensusDefinitionSpec`, `OutwardBandwidthGateSpec`, `DualTcbDominanceSpec`), `0` `if`/`ite`/`dite` in `Prop`, `0` orphaned specs.
- **Pillar 1 (`DispersalAndBandwidth.lean`):** Optimal `(n - 1 : n - f - 1)` IDA `<= (3/2) * ||mu||` iff `n > 3f` (`ida_three_halves_iff_bft`), unrounded `sumFinRatQ` bound (`ida_unrounded_sum_le_three_halves`), exact integer ceiling bound `2 * q * (p * ceil(sz / q)) <= 3 * q * sz + 2 * p * (q - 1)` (`ida_ceiling_dispersal_bound`), exact `q`-fold PBFT egress cut when `q | sz` (`Example 1`), `Remark 4.2` (`Remark 1`) RS rotation bijection, period `n - 1`, and guaranteed parity-slot coverage (`rem1_rs_every_backup_hits_parity`), plus `dbftOutwardLeGate_sound` (`Core.lean`) and witnesses `W5`, `W8`.
- **Pillar 2 (`NormalCaseConsensus.lean`):** Finite-bitset Byzantine quorum intersection `|H ∩ S1 ∩ S2| >= n - 3f >= 1` for arbitrary `|H| >= n - f`, `ConstellationCore.Consensus.election_safety` bridge, `Theorem 4.3` (`thm2_proposal_consistency` for `DBFT-ds` and `DBFT-mp`), `Theorem 4.5` (`thm3_normal_case_good_primary`), 3-part `Theorem 4.6` (`thm4_commit_invariant`), and witnesses `W1`, `W2`.
- **Pillar 3 (`CheckpointRecovery.lean`):** `Example 4.7` (`ex2_undetectable_dark_replicas`: `n - 2f >= f + 1` non-dark honest replicas while `|dark| < f + 1`), `Theorem 4.8` (`thm5_checkpoint_recovery_honest_witness`), `Invariant 4.1` `f + 1` client `Inform` witness soundness, and witnesses `W3`, `W4`.
- **Pillar 4 (`ViewChangeRecovery.lean`):** Indirect failure amplification (`f + 1`) and synchronization (`n - f` -> `n - 2f >= f + 1` honest), executable soundness of `dbDistinctSenders` + Requirements `R.i`–`R.iv`, `Corollary 4.11` (`cor1_vc_inv_quorum_witness`), constructive `Corollary 4.12` (`cor2_vc_newview_preserves_executed`), non-circular `Theorem 4.13` (`thm7_inv_commit_preserved` & `thm7_executed_persists_across_views`) over `Protocol.TransSys` + `EpochMono`, and witnesses `W6`, `W7`.
- **Pillar 5 (`CompositionalSafety.lean`, `BugInjection/{B01..B08,All}.lean`, `lean/neg/neg_01..08_*.lean`):** Concrete `Theorem 4.14` (`thm8_consistency_all_views`, `thm8_sys_consistency_across_views`, `thm8_ledger_prefix_consistency`), concrete `Theorem 4.15` (`thm9_dispersedbft_consensus`), `db10_dual_tcb_dominance` & gaming witness, `PairwiseWitness` `W1`–`W8` separation, `WireJson` LF hygiene, `8/8` constructive `BugCert` disproofs (`B01`–`B08`), and `8/8` genuine `lean/neg/` kernel refutations (`rc = 1`, `Tactic 'decide' proved that the proposition ... is false`).

### 2. Pure-`Init` Lean `4.37.0` Axiom & Palomar Challenge Discipline (`PASS`)
- `lean/lean-toolchain` = `leanprover/lean4:v4.37.0` (absent at repo root); `lean/lake-manifest.json` has `"packages": []`; `lean/lakefile.toml` scopes `autoImplicit = true` strictly to excluded `Vendor`, sets `autoImplicit = false` on all owned libraries/executables, and enforces top-level `moreLeanArgs = ["-DwarningAsError=true", "-Dwarn.sorry=true"]`.
- `lean/VerifyAxioms.lean` audits all `125` project-owned public theorems (`76 []`, `49 [propext]`, `0` forbidden axioms) and passes with `rc = 0`.
- `lean/Challenge.lean` contains `48` anonymous `example`s and `48` `#guard_msgs` axiom pins (`18 []`, `30 [propext]`) in exact 1:1 order-preserving bijection with identical `comparator.json` and `comparator/dispersedbft.json` (`29/29` LF `file_sha256` match, `lake_dir = "lean"`, `enable_nanoda = true`, `permitted_axioms = ["propext"]`) and passes with `rc = 0`.

### 3. `ConstellationCore v1.8.0` Canon Reuse & Pin (`PASS`)
- `lean/Vendor/ConstellationCoreSingle.lean` matches `artifacts/constellation_core_pin.json` bit-for-bit: SHA-256 `6c03d106dc17f9a59e4173aea73acaeedc53fd0a3c4b6d0042de9156b7b7d0b9`, `285,720 B`, `6,392` lines, LF-only, Zenodo DOI `10.5281/zenodo.25642332`, `anti_goodhart_vendor_excluded = true`.
- Live read-only `rc trust-audit reuse-audit --repo . --require-core-pin` passed (`rc = 0`, `pin_status = "PIN_VERIFIED"`, `53` canon refs across `8/13` pillars, `0` duplicate candidates, `0` findings).

### 4. Anti-Goodhart Dual-TCB Boundary (`PASS`)
- Live `scripts/trust_audit.py --self-test` (`rc = 0`, `8/8` self-tests) matches `artifacts/trust_boundary_report.json` and `docs/TRUSTED_BASE.md` verbatim: `55` Tier-1 + `700` Tier-2 + `2,501` Disjoint Proofs + `2,017` Safe Host = `5,273` project-owned LOC (`35` files, Tier-1 ratio `1.0430% <= 5.0%`), plus `5,169` vendored canon LOC (excluded from Tier-1 denominator) = `10,442` full-repo LOC (`36` files, inclusive ratio `0.5267%`), `0` Lean holes, `0` Python violations.
- Live read-only `rc trust-audit boundary . --exclude-dir neg` passed (`rc = 0`, `files_scanned = 36`, `total_loc = 10,442`, `machine_verified_loc = 8,425`, `safe_host_loc = 2,017`, `boundary_loc = 0`, `beta_audit = 0.0`, `sorry_count = 0`, `0`-LOC delta).
- `artifacts/rc_trust_boundary_receipt.json` records `"repo_root": "dispersedbftcert-frontier"` with no `generated_utc` key.

### 5. Stdlib-Only Python Engine, Parity, Red-Team & Read-Only Channel-1 (`PASS`)
- `python/dispersedbft_engine.py`: AST-verified stdlib-only (`__future__`, `dataclasses`, `fractions`, `hashlib`, `math`, `typing`), exact `Fraction` + `math.nextafter` outward gate, `vc_distinct_senders`, and domain-separated SHA-256 Merkle authentication.
- Live read-only gate replay (`0 B` GPU, `--no-write`):
  - `scripts/verify_all.py --strict --skip-lean-build --no-write`: `rc = 0`, `ok = true` (re-verified live `emit_golden_vectors` SHA-256 `edec5f72929ae77f8855f37dcb79c3d5005915796759481c3a569a24ea4d3036`, `8/8` `lean/neg/`, `125` VerifyAxioms pins, `48` Challenge pins, `29/29` comparator SHA-256, Dual-TCB, hygiene).
  - `python/verify_parity.py --strict --no-write`: `rc = 0`, `128/128` vectors (`816` checks, `agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`).
  - `python/redteam_suite.py --strict --no-write`: `rc = 0`, `4/4` `RT1`–`RT4` (`1,400` quorum + `420` dark + `500` VC trials, `57/57` Merkle rejects, `8/8` BugCerts + live float64 mirage caught as `UNRESOLVED_NUMERICAL`).
  - `scripts/channel1_connectome_bft_audit.py --read-only --fallback-only --no-write`: `rc = 0`; committed `artifacts/channel1_bft_audit.json` (`mode = "live_readonly"`, `?mode=ro`, `external_writes = 0`, `gpu_vram_mib = 0`, `76` ops = `9,728 B`, `8/8` Arbutus scales, `27.954x` egress cut at `n = 43`, `45/45` Merkle rejects).
  - `pytest tests/ -q -p no:cacheprovider`: `12/12` passed (`tests/test_dispersedbftcert.py` + `tests/test_red_team.py`); `ruff check --no-cache python/ scripts/ tests/`: `0` issues; `ty check`: `0` issues.

### 6. Public Identity, Docs, Metadata & Hygiene (`PASS`)
- Verified Jordan D. Endres (`Independent Researcher`, Madison, WI, `jdendres93@gmail.com`, `@inSeas0n`, ORCID `0009-0007-1081-324X`, `https://jordanendres.com`), `Gemini 4 Neon (XHigh)` AI assistance credit, and complete non-affiliation disclaimer across `README.md`, `docs/REPORT.md`, `llms.txt`, `formalization.yaml`, `CITATION.cff`, `codemeta.json`, `.zenodo.json`, `SECURITY.md`, and `LICENSE`.
- Full-repo static scan: `0` BOM files, `0` CRLF files, `0` host paths or usernames, `0` forbidden identity/affiliation labels, `0` volatile `#N` ordinals, `0` unminted repo DOIs, `0` stale metrics, GFM-clean formatting, and aligned `assets/hero-light.svg` / `assets/hero-dark.svg`.

---

## Blockers & Minor Observations

- **Blockers:** `0` (all 3 Round-1 blockers resolved and machine-verified).
- **Minor Observations (Non-Blocking):**
  1. `docs/REPORT.md` uses the compiled arXiv PDF section-scoped counters (`Definition 3.1`, `Theorem 4.3`–`4.15`, `Invariant 4.9`, `Requirements R.i`–`R.iv`) while `README.md` and Lean comments primarily use the sequential LaTeXML counters (`Definition 1`, `Theorem 2`–`9`, `Invariant 6`, `Requirements 1`–`4`); a brief one-line numbering correspondence note would further assist readers.
  2. `artifacts/trust_boundary_report.json` is currently written in compact single-line JSON (valid JSON, exact metrics); re-generating with `--pretty` is purely cosmetic.
