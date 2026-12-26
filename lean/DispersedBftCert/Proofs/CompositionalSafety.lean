/-
  DispersedBftCert.Proofs.CompositionalSafety — Pillar 5 Proofs
  (Theorem 8 `thm:consistency`, Theorem 9 Consensus Capstone, Consensus.log_matching_prefix Bridge,
   CertComb Multi-Checkers, DB09 5-Pillar Safety, DB10 Anti-Goodhart Dual-TCB,
   PairwiseWitness W1-W8 Separation & WireJson LF Hygiene)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
  Consumes ConstellationCore.{RatQ, Consensus, CertComb, WireJson, PairwiseWitness}.
-/
import Vendor.ConstellationCoreSingle
import DispersedBftCert.Core
import DispersedBftCert.Spec.CompositionalSafety
import DispersedBftCert.Proofs.DispersalAndBandwidth
import DispersedBftCert.Proofs.NormalCaseConsensus
import DispersedBftCert.Proofs.CheckpointRecovery
import DispersedBftCert.Proofs.ViewChangeRecovery

namespace DispersedBftCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.Protocol
open ConstellationCore.Consensus
open ConstellationCore.CertComb
open ConstellationCore.WireJson
open ConstellationCore.PairwiseWitness
open DispersedBftCert.Spec
open DispersedBftCert.Core

/-! ### 1. `Theorem 8` (`thm:consistency`) & `ConstellationCore.Consensus` Prefix Bridge -/

/-- `Theorem 4.14` (`thm:consistency`): Under `n > 3f`, combining same-view reconstruction
    uniqueness (`Theorem 4.3` / `thm2_proposal_consistency`) and cross-view inductive persistence
    (`Theorem 4.13` / `thm7_executed_persists_across_views`), any two valid reconstruction quorums
    in the same view agree on `(m1 = m2, req1 = req2, R1 = R2)` and every reachable future state
    `s0 ⇝ s` (`s0.view <= s.view`) preserves that exact request in both `executed` and `locked`. -/
theorem thm8_consistency_all_views {n : Nat}
    (nc : NormalCaseRound n) (S1 S2 : Fin n → Bool) (m1 m2 : ProposalSummary)
    {s0 s : DbftSysState}
    (hbft : 3 * nc.f < n)
    (hh : n - nc.f ≤ Protocol.countFin nc.honest)
    (hQ1 : ValidReconQuorum nc S1 m1)
    (hQ2 : ValidReconQuorum nc S2 m2)
    (hreach0 : Protocol.Reachable dbftTransSys s0)
    (hr : Protocol.ReachableFrom dbftTransSys s0 s)
    (rho tau' : Nat)
    (h0 : s0.executed rho = some (nc.reqOfHash m1.reqHash))
    (h1 : s.executed rho = some tau') :
    m1 = m2 ∧
    nc.reqOfHash m1.reqHash = nc.reqOfHash m2.reqHash ∧
    m1.merkleRoot = m2.merkleRoot ∧
    nc.reqOfHash m1.reqHash = tau' ∧
    s.locked rho = some (nc.reqOfHash m1.reqHash) ∧
    s0.view ≤ s.view := by
  have hpc := thm2_proposal_consistency nc S1 S2 m1 m2 hbft hh hQ1 hQ2
  have hvc := thm7_executed_persists_across_views hreach0 hr rho (nc.reqOfHash m1.reqHash) h0
  exact ⟨hpc.1, hpc.2.1, hpc.2.2, Option.some.inj (Eq.trans hvc.1.symm h1), hvc.2.1, hvc.2.2⟩

/-- `Theorem 8` system-level corollary: any two reachable DispersedBFT states `s0 ⇝ s`
    agree identically on every executed round `rho` (`s0.executed rho = some tau` and
    `s.executed rho = some tau'` imply `tau = tau'` and `s0.view <= s.view`). -/
theorem thm8_sys_consistency_across_views {s0 s : DbftSysState}
    (hreach0 : Protocol.Reachable dbftTransSys s0)
    (hr : Protocol.ReachableFrom dbftTransSys s0 s)
    (rho tau tau' : Nat)
    (h0 : s0.executed rho = some tau)
    (h1 : s.executed rho = some tau') :
    tau = tau' ∧ s0.view ≤ s.view := by
  have ⟨hex, _, hv⟩ := thm7_executed_persists_across_views hreach0 hr rho tau h0
  exact ⟨Option.some.inj (Eq.trans hex.symm h1), hv⟩

/-- Ledger prefix consistency bridged directly to `ConstellationCore.Consensus.log_matching_prefix`:
    any two valid DispersedBFT ledgers agreeing on view/term at round `idx` agree entry-for-entry
    at every prefix round `j <= idx`. -/
theorem thm8_ledger_prefix_consistency
    (hist : Consensus.LogHistory) (log1 log2 : List Consensus.LogEntry)
    (hv1 : Consensus.LogValid hist log1) (hv2 : Consensus.LogValid hist log2)
    {idx : Nat} (h1 : idx < log1.length) (h2 : idx < log2.length)
    (hterm : log1[idx].term = log2[idx].term) :
    ∀ (j : Nat) (hj : j ≤ idx),
      log1[j]'(Nat.lt_of_le_of_lt hj h1) = log2[j]'(Nat.lt_of_le_of_lt hj h2) :=
  Consensus.log_matching_prefix hist log1 log2 hv1 hv2 h1 h2 hterm

/-! ### 2. `Theorem 9`: Full DispersedBFT Consensus Capstone (`Definition 1`) -/

/-- `Theorem 4.15`: Under `n > 3f` (`f > 0`), DispersedBFT constructively discharges Tier-1
    `ConsensusDefinitionSpec` over all three properties of `Definition 3.1`:
    1. **Consistency** (`Theorem 4.3` same-view uniqueness + `Theorem 4.14` cross-view persistence);
    2. **Eventual Termination** (`Theorem 4.5` good-primary thresholds + `Theorem 4.8` checkpoint
       honest witness + `Theorem 4.13` inductive `ViewChangeInvariantSpec`); and
    3. **Client Service** (`Theorem 4.5` `f + 1 <= n - f` confirmation count + honest `Inform` quorum). -/
theorem thm9_dispersedbft_consensus (n f : Nat) (hbft : 3 * f < n) (hf : 0 < f) :
    ConsensusDefinitionSpec
      ((∀ (s0 s : DbftSysState) (rho tau tau' : Nat),
          Protocol.Reachable dbftTransSys s0 →
          Protocol.ReachableFrom dbftTransSys s0 s →
          s0.executed rho = some tau →
          s.executed rho = some tau' →
          tau = tau' ∧ s0.view ≤ s.view) ∧
       (∀ (nc : NormalCaseRound n) (S1 S2 : Fin n → Bool) (m1 m2 : ProposalSummary),
          nc.f = f →
          n - nc.f ≤ Protocol.countFin nc.honest →
          ValidReconQuorum nc S1 m1 →
          ValidReconQuorum nc S2 m2 →
          m1 = m2 ∧
          nc.reqOfHash m1.reqHash = nc.reqOfHash m2.reqHash ∧
          m1.merkleRoot = m2.merkleRoot))
      ((honestTotalSlices n f = n - f - 1 ∧ 1 + honestOtherCommits n f = n - f) ∧
       (∀ (honest cpSenders : Fin n → Bool),
          n - f ≤ Protocol.countFin honest →
          checkpointQuorumThreshold f ≤ Protocol.countFin cpSenders →
          ∃ q : Fin n, honest q = true ∧ cpSenders q = true) ∧
       ViewChangeInvariantSpec dbftTransSys dbftInv6State (fun s => s.view))
      (f + 1 ≤ n - f ∧
       (∀ (honest informSenders : Fin n → Bool),
          n - f ≤ Protocol.countFin honest →
          clientConfirmThreshold f ≤ Protocol.countFin informSenders →
          ∃ q : Fin n, honest q = true ∧ informSenders q = true)) := by
  have hnc := thm3_normal_case_good_primary n f hbft hf
  refine ⟨⟨?_, ?_⟩, ⟨⟨hnc.1, hnc.2.1⟩, ?_, thm7_inv_commit_preserved⟩, ⟨hnc.2.2, ?_⟩⟩
  · intro s0 s rho tau tau' hr0 hr h0 h1
    exact thm8_sys_consistency_across_views hr0 hr rho tau tau' h0 h1
  · intro nc S1 S2 m1 m2 hfeq hh hQ1 hQ2
    have hnbft : 3 * nc.f < n := by rw [hfeq]; exact hbft
    have hpc := thm2_proposal_consistency nc S1 S2 m1 m2 hnbft hh hQ1 hQ2
    exact ⟨hpc.1, hpc.2.1, hpc.2.2⟩
  · intro honest cpSenders hh hcp
    exact thm5_checkpoint_recovery_honest_witness f honest cpSenders hbft hh hcp
  · intro honest informSenders hh hinf
    exact client_inform_quorum_honest_witness f honest informSenders hbft hh hinf

/-! ### 3. Multi-Constraint Checkers (`ConstellationCore.CertComb`) -/

theorem dbCheckAllUpperBounds_sound (vals caps : List RatQ)
    (h : dbCheckAllUpperBounds vals caps = true) :
    vals.length = caps.length ∧
    ∀ (i : Nat) (hv : i < vals.length) (hc : i < caps.length),
      RatQ.le vals[i] caps[i] := by
  have hz := checkAllZip_sound RatQ.bleRat vals caps h
  refine ⟨hz.1, fun i hv hc => (RatQ.bleRat_iff vals[i] caps[i]).mp (hz.2 i hv hc)⟩

theorem dbCheckAllMarginSeparations_sound (gap : RatQ) (pairs : List (RatQ × RatQ))
    (h : dbCheckAllMarginSeparations gap pairs = true) :
    ∀ p : RatQ × RatQ, p ∈ pairs → RatQ.le (RatQ.add p.1 gap) p.2 :=
  checkAllMargins_sound gap pairs h

/-! ### 4. DB09 — Compositional 5-Pillar Safety (Simultaneous Elimination of B01-B08) -/

theorem db09_compositional_five_pillar_safety
    (g1 g2 g3 g4 g5 g6 g7 g8 f1 f2 f3 f4 f5 f6 f7 f8 : Prop)
    (h1 : g1 → ¬ f1) (h2 : g2 → ¬ f2) (h3 : g3 → ¬ f3) (h4 : g4 → ¬ f4)
    (h5 : g5 → ¬ f5) (h6 : g6 → ¬ f6) (h7 : g7 → ¬ f7) (h8 : g8 → ¬ f8)
    (hall : g1 ∧ g2 ∧ g3 ∧ g4 ∧ g5 ∧ g6 ∧ g7 ∧ g8) :
    ¬ (f1 ∨ f2 ∨ f3 ∨ f4 ∨ f5 ∨ f6 ∨ f7 ∨ f8) := by
  intro hf
  rcases hall with ⟨hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8⟩
  rcases hf with hf1 | hf2 | hf3 | hf4 | hf5 | hf6 | hf7 | hf8
  · exact h1 hg1 hf1
  · exact h2 hg2 hf2
  · exact h3 hg3 hf3
  · exact h4 hg4 hf4
  · exact h5 hg5 hf5
  · exact h6 hg6 hf6
  · exact h7 hg7 hf7
  · exact h8 hg8 hf8

/-! ### 5. DB10 — Anti-Goodhart Dual-TCB Dominance & Gaming Counterexample -/

/-- DB10 (Discharging Tier-1 `DualTcbDominanceSpec`): Ex-vendor `<= 5%` strictly implies
    inclusive `<= 5%` for any vendored canon size (including `6,392`-line `ConstellationCore v1.8.0`). -/
theorem db10_dual_tcb_dominance (tier1 owned vendor : Nat) :
    DualTcbDominanceSpec tier1 owned vendor := by
  intro hEx
  have hAdd : 5 * owned ≤ 5 * (owned + vendor) :=
    Nat.mul_le_mul_left 5 (Nat.le_add_right owned vendor)
  exact Nat.le_trans hEx hAdd

/-- Anti-Goodhart sharpness witness: `dbTcbGamingWitness` (`tier1 = 200`, `owned = 1000`, `vendor = 6392`)
    passes inclusive `<= 5%` (`20000 <= 36960`) yet fails ex-vendor `<= 5%` (`20000 > 5000`). -/
theorem db10_anti_goodhart_gaming_detected :
    dbTcbGamingWitness.tier1Loc * 100 ≤ 5 * dbTcbGamingWitness.fullRepoLoc ∧
    ¬ (dbTcbGamingWitness.tier1Loc * 100 ≤ 5 * dbTcbGamingWitness.projectOwnedLoc) :=
  ⟨by decide, by decide⟩

/-! ### 6. Pairwise W1-W8 Witness Separation via `ConstellationCore.PairwiseWitness` -/

theorem pairwise_w1_to_w8_cert_ok :
    checkWitnessCert dbTagMatchesId dbStrictIdLt dbW1ToW8Tags dbW1ToW8Ids = true := by
  decide

/-- Every pair `(i < j)` among witnesses `W1..W8` has strictly distinct `defectId`
    proved via `ConstellationCore.PairwiseWitness.witness_pairwise_lift`. -/
theorem pairwise_w1_to_w8_strictly_distinct :
    ∀ (i j : Nat) (hi : i < dbW1ToW8Tags.length) (hj : j < dbW1ToW8Tags.length),
      i < j → dbW1ToW8Tags[i].defectId < dbW1ToW8Tags[j].defectId := by
  refine witness_pairwise_lift dbTagMatchesId dbStrictIdLt
    (fun a b => a.defectId < b.defectId) dbW1ToW8Tags dbW1ToW8Ids pairwise_w1_to_w8_cert_ok ?_
  intro f1 f2 s1 s2 hv1 hv2 hp
  have h1 : f1.defectId = s1 := (of_decide_eq_true hv1).1
  have h2 : f2.defectId = s2 := (of_decide_eq_true hv2).1
  have hlt : s1 < s2 := Nat.le_of_ble_eq_true hp
  rw [h1, h2]
  exact hlt

/-! ### 7. `ConstellationCore.WireJson` LF Hygiene Certificate -/

theorem dbft_wire_json_lf_hygiene (cs : List Char) :
    noRawCrLfChars (escapeJsonChars cs) = true :=
  escapeJsonChars_noRawCrLf cs

end DispersedBftCert.Proofs
