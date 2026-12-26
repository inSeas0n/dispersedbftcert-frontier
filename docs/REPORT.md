# DispersedBftCert Technical Report: Pure-`Init` Lean `4.37.0` Formal Verification of DispersedBFT Primary-Backup Consensus (`arXiv:2611.24833`)

**Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [`jordanendres.com`](https://jordanendres.com))  
**AI Verification Assistance:** Gemini 4 Neon (XHigh) — all Lean `4.37.0` proofs, negative controls, `BugCert` disproofs, golden-vector parity checks, and multi-kernel replays are machine-verified.  
**Affiliation Disclaimer:** Independent personal research by Jordan D. Endres; not affiliated with, endorsed by, or sponsored by Nancy Kansal, Celine Sana, Jelle Hellings, McMaster University, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.

---

## 1. Executive Summary & Formal Scope

`DispersedBftCert` (`dispersedbftcert-frontier`, `v1.0.0`) provides a Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`, axioms strictly $`\subseteq \{\mathrm{propext}\}`$) formalization and a stdlib-only Python exact-rational / outward-interval reference engine for **Nancy Kansal, Celine Sana, and Jelle Hellings ([`arXiv:2611.24833`](https://arxiv.org/abs/2611.24833))**, *"DispersedBFT: Bottleneck-Free Primary-Backup Consensus using Dispersed Replication"* (McMaster University, 2026-11-18).

Building verbatim on **`ConstellationCore v1.8.0`** (DOI [`10.5281/zenodo.25642332`](https://doi.org/10.5281/zenodo.25642332), LF SHA-256 `6c03d106dc17f9a59e4173aea73acaeedc53fd0a3c4b6d0042de9156b7b7d0b9`, `285,720` B, `6,392` raw lines / `5,169` stripped code LOC) across **`8 / 13` canon pillars** (`Consensus`, `Protocol`, `RatQ`, `LinAlg`, `CertComb`, `WireJson`, `PairwiseWitness`, `BugCert`; `53` canon references, `0` duplicate candidates, `PIN_VERIFIED`), the proof tower spans **26 positive Lean modules** (`25` project-owned + `1` vendored, `86 / 86` Lake jobs) and certifies:

- **125 audited project-owned public theorems** (`76` zero-axiom `[]`, `49` `[propext]`, `0` `Classical.choice`, `0` `Quot.sound`) in [`lean/VerifyAxioms.lean`](../lean/VerifyAxioms.lean).
- **48 anonymous Palomar headline restatements** and **48 `#guard_msgs` axiom pins** (`18 []`, `30 [propext]`) in [`lean/Challenge.lean`](../lean/Challenge.lean), locked 1:1 in [`comparator.json`](../comparator.json) and [`comparator/dispersedbft.json`](../comparator/dispersedbft.json).
- **8 / 8 `BugCert` disproofs** (`B01`–`B08`) and **8 / 8 lowercase failing negative controls** (`lean/neg/neg_01..08_*.lean`, each failing via genuine kernel refutation `rc = 1`).
- **128 / 128 balanced Lean-emitted golden vectors** (`8` families × `16`, `816` exact scalar comparisons) matching stdlib-only [`python/dispersedbft_engine.py`](../python/dispersedbft_engine.py) with `agreement_rate = 1.0`, `pearson_r = 1.0`, and `max_abs_drift = 0.0`.
- **Anti-Goodhart Dual-TCB boundary** of **`1.0430%`** (`55` Tier-1 LOC / `5,273` project-owned LOC, strictly excluding `5,169` LOC vendored canon; `10,442` full-repo LOC, `0`-LOC delta vs. `rc trust-audit boundary`).

---

## 2. Five-Pillar Mathematical Formalization

### 2.1 Pillar 1 — Optimal `(n-1 : n-f-1)` Information Dispersal, Primary Bandwidth & Parity Rotation

Primary-backup Byzantine fault-tolerant consensus protocols such as PBFT (Castro and Liskov, 2002) require the primary to broadcast the full client request $`\tau`$ to all $`n - 1`$ backups, creating a primary network bandwidth bottleneck. Kansal et al. (2026) integrate an optimal $`(n-1 : n-f-1)`$ Information Dispersal Algorithm (Rabin, 1989) directly into the primary-backup normal-case path, using practical erasure codes such as Reed-Solomon codes (Reed and Solomon, 1960). In `Proofs/DispersalAndBandwidth.lean`:

- **`ida_bft_params_bounds` & `ida_three_halves_iff_bft`:** Prove that for $`p = n - 1`$ and $`q = n - f - 1`$ with $`f + 1 < n`$, the exact bandwidth bound $`p / q \le 3 / 2`$ (`2 * (n - 1) <= 3 * (n - f - 1)`) holds **if and only if** the Byzantine fault-tolerance condition $`n > 3f`$ holds.
- **`ida_unrounded_sum_le_three_halves`, `ida_ceiling_dispersal_bound` & `ida_divisible_exact_three_halves_and_pbft_ratio`:** Using `ConstellationCore.LinAlg.sumFinRatQ`, prove the unrounded total dispersed bytes satisfy $`\sum_{i=1}^{n-1} \|\mu\| / (n-f-1) \le \frac{3}{2}\|\mu\|`$, prove the exact integer ceiling remainder bound for arbitrary payload length $`sz \in \mathbb{N}`$:

```math
2(n-f-1)(n-1)\left\lceil \frac{sz}{n-f-1} \right\rceil \le 3(n-f-1)\,sz + 2(n-1)(n-f-2)
```
  and prove that whenever $`(n - f - 1) \mid sz`$, primary egress is reduced by an exact factor of $`n - f - 1`$ relative to PBFT's $`(n - 1) \cdot sz`$ broadcast (`ida_primary_egress_le_pbft`, discharging Tier-1 `IdaDispersalBandwidthSpec`).
- **`rem1_rs_rotate_bijection`, `rem1_rs_rotate_period` & `rem1_rs_every_backup_hits_parity`:** Certify Kansal et al. (2026, Remark 4.2) round-robin backup rotation $`i \mapsto (i - 1) \bmod (n - 1)`$ is a bijection with explicit inverse $`i \mapsto (i + 1) \bmod (n - 1)`$ (discharging `ParityRotationBijectionSpec`), exact period $`n - 1`$, and full parity-slot coverage for every backup across every $`(n - 1)`$-round window (refuting static systematic-slice starvation `W5`).
- **`dbftOutwardLeGate_sound` (`Core.lean`) & `w8_float64_bandwidth_mirage_caught`:** Discharge `OutwardBandwidthGateSpec` and catch floating-point boundary rounding mirages (`W8` / `B08`: exact $`30000000000000001 / 20000000000000000 > 3/2`$ rounded by IEEE-754 float64 to $`1.5 \le 1.5`$) fail-closed as `UNRESOLVED_NUMERICAL`.

### 2.2 Pillar 2 — Byzantine Quorum Intersection & Normal-Case Consensus (Theorems 4.3, 4.5, and 4.6)

In `Proofs/NormalCaseConsensus.lean`:

- **`bft_quorum_honest_intersection_count` & `p2_bft_quorum_intersection_spec`:** Prove via finite bitset counting over `ConstellationCore.Protocol.countFin` that for any $`n > 3f`$, any honest set of size $`\ge n - f`$, and any two quorums $`S_1, S_2`$ of size $`\ge n - f`$, the honest intersection satisfies $`|H \cap S_1 \cap S_2| \ge n - 3f \ge 1`$, discharging Tier-1 `BftQuorumIntersectionSpec`. Also bridge directly to `ConstellationCore.Consensus.election_safety` (`p2_consensus_election_safety_bridge`).
- **`thm2_proposal_consistency` (`Theorem 4.3`):** Certifies Theorem 4.3 of Kansal et al. (2026): for both digital-signature slice authentication (`DBFT-ds`) and Merkle-proof slice authentication (`DBFT-mp`), any two replicas reconstructing proposals from valid $`(n - f)`$-replica quorums in the same $`(v, \rho)`$ must agree on the proposal summary $`m_1 = m_2`$, reconstructed client request $`\mu_1 = \mu_2`$, and (for `DBFT-mp`) Merkle root $`R_1 = R_2`$, discharging `ProposalConsistencySpec`.
- **`thm3_normal_case_good_primary` (`Theorem 4.5`):** Certifies the message-count thresholds of Theorem 4.5 of Kansal et al. (2026): under $`n > 3f`$ with a non-faulty primary during a reliable communication period (once prior rounds and requests have been proposed and a fresh client request is received), every non-faulty backup receives one slice from the primary plus $`n - f - 2`$ forwarded slices (total $`n - f - 1`$, meeting the IDA reconstruction threshold), every non-faulty replica receives $`n - f - 1`$ distinct `Commit` messages, and the client receives $`n - f`$ identical `Inform` confirmations from distinct replicas (satisfying the $`f + 1`$ confirmation threshold of Section 4.1).
- **`thm4_commit_invariant` (`Theorem 4.6`):** Certifies Theorem 4.6 of Kansal et al. (2026) and discharges Tier-1 `NormalCaseCommitInvSpec`: (i) all rounds preceding $`\rho`$ are executed, (ii) every set of $`n - f`$ replicas contains a non-faulty replica knowing $`\mu`$, and (iii) there exists a set of $`n - 2f`$ non-faulty replicas knowing $`\mu`$ (with $`n - 2f \ge f + 1`$ under $`n > 3f`$).
- **Sharpness Witnesses (`W1`, `W2`):** `w1_n3f_split_brain_zero_honest_overlap` exhibits concrete zero-honest-overlap equivocation at $`n = 6, f = 2`$; `w2_subquorum_commit_breaks_thm4` exhibits sub-quorum commit size $`n - f - 1 = 2`$ breaking Theorem 4.6(ii) at $`n = 4, f = 1`$.

### 2.3 Pillar 3 — Undetectable Dark Replicas & Checkpoint Recovery (`Example 4.7`, `Theorem 4.8`)

In `Proofs/CheckpointRecovery.lean`:

- **`ex2_undetectable_dark_replicas` (`Example 4.7`):** Formalizes Example 4.7 (Undetectable failure) of Kansal et al. (2026): if a malicious primary keeps a set $`G`$ of at most $`f`$ non-faulty replicas in the dark, at least $`n - 2f \ge f + 1`$ non-dark honest replicas still execute and send `Inform` confirmations to the client, while $`|G| \le f`$ prevents the dark replicas from convincing other non-faulty replicas of primary failure.
- **`thm5_checkpoint_recovery_honest_witness` & `p3_checkpoint_recovery_spec` (`Theorem 4.8`):** Certify Section 4.3.1 and Theorem 4.8 of Kansal et al. (2026): receiving identical `CheckPoint` messages (or client `Inform` messages, `client_inform_quorum_honest_witness`) from $`f + 1`$ distinct replicas guarantees at least one non-faulty witness so all non-faulty replicas can recover $`\mu`$ under reliable communication, discharging Tier-1 `CheckpointRecoverySpec`.
- **Sharpness Witnesses (`W3`, `W4`):** Prove that dropping the `Inform` or `CheckPoint` threshold from $`f + 1`$ to $`f`$ allows $`0`$ honest witnesses (`w3_client_f_informs_zero_honest`, `w4_checkpoint_f_poisoned_zero_honest`).

### 2.4 Pillar 4 — View-Change Recovery & Inductive `Invariant 4.9` (`Corollaries 4.11–4.12`, `Theorem 4.13`)

In `Proofs/ViewChangeRecovery.lean`:

- **`vc_failure_amplification_honest` & `vc_failure_sync_amplifies_all`:** Prove that $`\ge f + 1`$ `Failure` messages guarantee an honest trigger and $`\ge n - f`$ `Failure` messages guarantee $`\ge n - 2f \ge f + 1`$ honest senders, amplifying view-change synchronization to all honest replicas in one reliable communication round.
- **`vcReq1Payload_sound` through `vcReq4Recon_sound`:** Prove executable soundness of all four view-change consistency requirements (Requirements R.i–R.iv of Kansal et al., 2026) over `ConstellationCore.CertComb`.
- **`cor1_vc_inv_quorum_witness` & `cor2_vc_newview_preserves_executed` (`Corollaries 4.11–4.12`):** Certify Corollaries 4.11 and 4.12 of Kansal et al. (2026): any $`(n - f)`$ state-summary quorum includes a claim for an executed request $`\mu`$, and any valid `NewView(v+1, D)` meeting Requirements R.ii–R.iv establishes or maintains $`\mu`$ as the $`\rho`$-th request via `executed` or most-recent-view `reconstructed` claims.
- **`thm7_inv_commit_preserved` & `thm7_executed_persists_across_views` (`Theorem 4.13`):** Certify Theorem 4.13 of Kansal et al. (2026) (DispersedBFT maintains `Invariant 4.9` across arbitrary future views $`v < v'`$); our formalization models view transitions as `ConstellationCore.Protocol.TransSys DbftSysState` with monotone views (`Protocol.EpochMono`) and proves `Invariant 4.9` holds across all reachable states via `Protocol.inv_holds_all_reachable` and `Consensus.commit_mono_no_rollback`, discharging Tier-1 `ViewChangeInvariantSpec`.
- **Sharpness Witnesses (`W6`, `W7`):** Refute dropping corroboration Requirement R.ii (`w6_dropped_corroboration_rejected`) and choosing a stale/lowest-view summary violating `Invariant 4.9` (`w7_stale_view_choice_violates_inv6`).

### 2.5 Pillar 5 — Compositional Consensus Safety (`Theorems 4.14–4.15`), Dual-TCB & `8 / 8` `BugCert` Disproofs

Asynchronous deterministic consensus faces the classic FLP impossibility barrier (Fischer, Lynch, and Paterson, 1985); in its Communication preliminaries, DispersedBFT assumes general asynchronous communication and requires reliable bounded-delay communication only for termination (Kansal et al., 2026), avoiding chained-consensus sequentiality bottlenecks found in HotStuff (Yin et al., 2019). In `Proofs/CompositionalSafety.lean` and `BugInjection/{B01..B08,All}.lean`:

- **`thm8_consistency_all_views`, `thm8_sys_consistency_across_views` & `thm8_ledger_prefix_consistency`:** Combine `Theorem 4.3`, `Corollary 4.12`, and `Theorem 4.13` with `ConstellationCore.Consensus.log_matching_prefix` to certify Theorem 4.14 of Kansal et al. (2026) (cross-view consistency for all $`v' \ge v`$).
- **`thm9_dispersedbft_consensus`:** Certifies Theorem 4.15 of Kansal et al. (2026) and discharges Tier-1 `ConsensusDefinitionSpec` over `Definition 3.1` (`Consistency`, `Eventual termination`, `Client service`).
- **`db10_dual_tcb_dominance`, `pairwise_w1_to_w8_strictly_distinct`, `dbft_wire_json_lf_hygiene` & `db_all_eight_bugs_disproved`:** Discharge `DualTcbDominanceSpec`, prove pairwise witness separation via `ConstellationCore.PairwiseWitness.witness_pairwise_lift`, certify LF-clean JSON emission via `ConstellationCore.WireJson`, and constructively refute all 8 injected protocol/numerical bugs (`B01`–`B08`) via `ConstellationCore.BugCert`.

---

## 3. Empirical Parity, Red-Team & Read-Only Channel-1 Verification

1. **Exact Golden-Vector Parity (`artifacts/parity_receipt.json`):** `128 / 128` balanced vectors across `8` families (`816` exact scalar comparisons) achieve `agreement_rate = 1.0`, `pearson_r = 1.0`, and `max_abs_drift = 0.0`.
2. **4-Class Red-Team Suite (`artifacts/redteam_receipt.json`):**
   - `RT1`: `14 / 14` concrete `n = 3f` split-brain witnesses (`f = 1..14`), `1,400 / 1,400` resilient quorum overlap checks (`n = 3f + 1`), `8 / 8` Arbutus-scale IDA ceiling & Remark 4.2 rotation uniformity checks (`n = 4..43`), and `57 / 57` `DBFT-mp` Merkle tamper rejections.
   - `RT2`: `420 / 420` dark-replica confirmation & `f + 1` `CheckPoint` honest-witness checks plus `14 / 14` Byzantine `f`-threshold forgery blocks.
   - `RT3`: `500 / 500` multi-view trajectories preserving `Invariant 4.9` under clean highest-view selection while catching `500 / 500` `B06` uncorroborated injections and `500 / 500` `B07` stale-view overwrites.
   - `RT4`: `8 / 8` `BugCert` witnesses strictly separated plus live IEEE-754 float64 precision collapse (`30000000000000001 / 20000000000000000 > 3/2` rounding to `1.5`) caught fail-closed as `UNRESOLVED_NUMERICAL`.
3. **Strictly Read-Only Channel-1 Connectome Audit (`artifacts/channel1_bft_audit.json`):** Executed read-only (`?mode=ro` over a temporary copy of local Connectome telemetry, `0` external writes, `0 B` GPU) across `75` live telemetry rows plus `1` reflex audit key (`76` operations × `128` B = `9,728` B batch payload): `8 / 8` scales (`n = 4..43`) satisfy the IDA ceiling bound, Remark 4.2 parity-rotation uniformity, and `CERTIFIED_VALID` outward interval gates, reaching **`27.954×`** primary egress reduction vs. PBFT at `n = 43` with `45 / 45` `DBFT-mp` tampered slices rejected.

---

## References

1. Kansal, N., Sana, C., & Hellings, J. (2026). DispersedBFT: Bottleneck-Free Primary-Backup Consensus using Dispersed Replication. *arXiv preprint* arXiv:2611.24833. https://arxiv.org/abs/2611.24833
2. Castro, M., & Liskov, B. (2002). Practical Byzantine Fault Tolerance and Proactive Recovery. *ACM Transactions on Computer Systems*, 20(4), 398–461. https://doi.org/10.1145/571637.571640
3. Rabin, M. O. (1989). Efficient Dispersal of Information for Security, Load Balancing, and Fault Tolerance. *Journal of the ACM*, 36(2), 335–348. https://doi.org/10.1145/62044.62050
4. Reed, I. S., & Solomon, G. (1960). Polynomial Codes Over Certain Finite Fields. *Journal of the Society for Industrial and Applied Mathematics*, 8(2), 300–304. https://doi.org/10.1137/0108018
5. Fischer, M. J., Lynch, N. A., & Paterson, M. S. (1985). Impossibility of Distributed Consensus with One Faulty Process. *Journal of the ACM*, 32(2), 374–382. https://doi.org/10.1145/3149.214121
6. Yin, M., Malkhi, D., Reiter, M. K., Gueta, G. G., & Abraham, I. (2019). HotStuff: BFT Consensus with Linearity and Responsiveness. In *Proceedings of the 2019 ACM Symposium on Principles of Distributed Computing (PODC '19)*, pp. 347–356. https://doi.org/10.1145/3293611.3331591
7. Endres, J. D. (2026). ConstellationCore v1.8.0: Shared Pure-Init Lean 4 Verification Canon (13 Pillars). *Zenodo*. https://doi.org/10.5281/zenodo.25642332
