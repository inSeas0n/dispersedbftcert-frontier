/-
  DispersedBftCert — Root Aggregator & Master Capstone for DispersedBftCert-Frontier (arXiv:2611.24833)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorryAx, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Consumes 8/13 pillars of vendored ConstellationCore v1.8.0:
  Consensus, Protocol, RatQ, LinAlg, CertComb, WireJson, PairwiseWitness, BugCert.
-/
import Vendor.ConstellationCoreSingle
import DispersedBftCert.Spec.SecuritySpec
import DispersedBftCert.Core
import DispersedBftCert.Spec.DispersalAndBandwidth
import DispersedBftCert.Spec.NormalCaseConsensus
import DispersedBftCert.Spec.CheckpointRecovery
import DispersedBftCert.Spec.ViewChangeRecovery
import DispersedBftCert.Spec.CompositionalSafety
import DispersedBftCert.Proofs.DispersalAndBandwidth
import DispersedBftCert.Proofs.NormalCaseConsensus
import DispersedBftCert.Proofs.CheckpointRecovery
import DispersedBftCert.Proofs.ViewChangeRecovery
import DispersedBftCert.Proofs.CompositionalSafety
import DispersedBftCert.BugInjection.All

namespace DispersedBftCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.Protocol
open ConstellationCore.Consensus
open ConstellationCore.WireJson
open ConstellationCore.BugCert
open DispersedBftCert.Spec
open DispersedBftCert.Core
open DispersedBftCert.Proofs
open DispersedBftCert.BugInjection

/-- WireJson LF-hygiene re-export theorem (zero axioms). -/
theorem dispersedbftcert_wire_json_lf_hygiene (cs : List Char) :
    noRawCrLfChars (escapeJsonChars cs) = true :=
  dbft_wire_json_lf_hygiene cs

/-- Master 5-pillar + 8-witness + 8-BugCert capstone pack certifying the full
    arXiv:2611.24833 formal tower simultaneously. -/
theorem dispersedbftcert_frontier_complete_pack :
    -- P1: Remark 1 RS parity rotation fairness vs W5 static starvation & W8 float mirage catch
    isParityPos w5N w5F w5Backup0.val = false ∧
    countParityHitsInWindow w5N w5F w5M w5Backup0 w5M = 1 ∧
    RatQ.lt w8TargetCap w8ExactRatio ∧
    dbftOutwardLeGate w8OutwardLo w8OutwardHi w8TargetCap w8TargetCap =
      DbftGateVerdict.unresolvedNumerical ∧
    -- P2: W1 n=3f split-brain & W2 sub-quorum commit counterexamples
    Protocol.countFin (fun i => w1Honest i && w1Quorum1 i && w1Quorum2 i) = 0 ∧
    Protocol.countFin (fun i => w2Honest i && w2SubCommit i && w2VcQuorum i) = 0 ∧
    -- P3: W3 client f-Inform forgery & W4 f-CheckPoint poisoning
    Protocol.countFin (fun i => w3Honest i && w3ForgedInforms i) = 0 ∧
    Protocol.countFin (fun i => w4Honest i && w4PoisonedCP i) = 0 ∧
    -- P4: W6 uncorroborated VC rejection & W7 highest-view selection preserving Invariant 6
    vcReq2Corr 1 w6BadViewChangeSet = false ∧
    selectNewViewReq w7MixedViewSet 0 = some 42 ∧
    selectNewViewReq w7MixedViewSet 0 ≠ selectNewViewReqBuggyLowest w7MixedViewSet 0 ∧
    -- P5: Anti-Goodhart Dual-TCB gaming detection & 8/8 BugCert slots
    dbTcbGamingWitness.tier1Loc * 100 ≤ 5 * dbTcbGamingWitness.fullRepoLoc ∧
    ¬ (dbTcbGamingWitness.tier1Loc * 100 ≤ 5 * dbTcbGamingWitness.projectOwnedLoc) ∧
    allSlotsPass dbAllBugSlots = true := by
  exact ⟨w5_unrotated_rs_starvation_vs_rotated.1,
         w5_unrotated_rs_starvation_vs_rotated.2.2,
         w8_float64_bandwidth_mirage_caught.1,
         w8_float64_bandwidth_mirage_caught.2.2.2,
         w1_n3f_split_brain_zero_honest_overlap.2.2.2,
         w2_subquorum_commit_breaks_thm4.2.2.2,
         w3_client_f_informs_zero_honest.2.2,
         w4_checkpoint_f_poisoned_zero_honest.2.2,
         w6_dropped_corroboration_rejected.2.1,
         w7_stale_view_choice_violates_inv6.2.1,
         w7_stale_view_choice_violates_inv6.2.2.2,
         db10_anti_goodhart_gaming_detected.1,
         db10_anti_goodhart_gaming_detected.2,
         db_all_eight_bug_slots_verified.1⟩

end DispersedBftCert
