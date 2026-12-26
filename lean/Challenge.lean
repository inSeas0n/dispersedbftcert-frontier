/-
  Challenge — Palomar Mirror of Headline P1-P5 Theorems, Sharpness Witnesses, BugCerts & Capstone
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorryAx, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Every headline theorem is restated as an anonymous `example` in exact 1:1 order-preserving
  bijection with `#guard_msgs (whitespace := lax) in #print axioms` pins (`<= {propext}`) and
  `comparator.json` `theorem_names`.
-/
import DispersedBftCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.Protocol
open ConstellationCore.Consensus
open ConstellationCore.CertComb
open ConstellationCore.WireJson
open ConstellationCore.PairwiseWitness
open ConstellationCore.BugCert
open DispersedBftCert
open DispersedBftCert.Spec
open DispersedBftCert.Core
open DispersedBftCert.Proofs
open DispersedBftCert.BugInjection

/-! ### P1: Optimal `(n-1 : n-f-1)` IDA Dispersal, Primary Egress Ratio (`Ex. 1`), Parity Rotation (`Rem. 1`) & Outward Gate -/

example (n f : Nat) (hbft : 3 * f < n) (hf : 0 < f) :
    0 < n - 1 ∧ 0 < n - f - 1 ∧ 3 * f ≤ n - 1 ∧ 2 * f ≤ n - f - 1 ∧
    2 * (n - 1) ≤ 3 * (n - f - 1) :=
  ida_bft_params_bounds n f hbft hf

example (n f : Nat) (hfn : f + 1 < n) :
    2 * (n - 1) ≤ 3 * (n - f - 1) ↔ 3 * f < n :=
  ida_three_halves_iff_bft n f hfn

example (n f sz : Nat) (hbft : 3 * f < n) (hf : 0 < f) (hq : 0 < n - f - 1) :
    RatQ.le (idaUnroundedSum (n - 1) sz (n - f - 1) hq)
            (RatQ.mul (RatQ.mkQ 3 2) (RatQ.ofNat sz)) :=
  ida_unrounded_sum_le_three_halves n f sz hbft hf hq

example (n f sz : Nat) (hbft : 3 * f < n) (hf : 0 < f) :
    let p := n - 1
    let q := n - f - 1
    2 * q * idaTotalBytes ⟨n, f, sz⟩ ≤ 3 * q * sz + 2 * p * (q - 1) :=
  ida_ceiling_dispersal_bound n f sz hbft hf

example (n f sz : Nat) (hbft : 3 * f < n) (hf : 0 < f) (hdiv : sz % (n - f - 1) = 0) :
    2 * idaTotalBytes ⟨n, f, sz⟩ ≤ 3 * sz ∧
    (n - f - 1) * idaTotalBytes ⟨n, f, sz⟩ = pbftPrimaryEgress ⟨n, f, sz⟩ :=
  ida_divisible_exact_three_halves_and_pbft_ratio n f sz hbft hf hdiv

example (n f sz : Nat) (hbft : 3 * f < n) (hf : 0 < f) :
    idaTotalBytes ⟨n, f, sz⟩ ≤ pbftPrimaryEgress ⟨n, f, sz⟩ :=
  ida_primary_egress_le_pbft n f sz hbft hf

example (n f sz : Nat) (hq : 0 < n - f - 1) :
    IdaDispersalBandwidthSpec n f sz (idaSliceBytes ⟨n, f, sz⟩)
      (idaUnroundedSum (n - 1) sz (n - f - 1) hq) :=
  p1_ida_dispersal_bandwidth_spec n f sz hq

example (m : Nat) :
    ParityRotationBijectionSpec m (rsRotateStep m) (rsRotateInv m) :=
  rem1_rs_rotate_bijection m

example (m : Nat) (i : Fin m) :
    rsRotateIter m m i = i :=
  rem1_rs_rotate_period m i

example (n f : Nat) (hbft : 3 * f < n) (hf : 0 < f) (i : Fin (n - 1)) :
    isParityPos n f (rsRotateIter (n - 1) (i.val + 1) i).val = true :=
  rem1_rs_every_backup_hits_parity n f hbft hf i

example (lhsLo lhsHi rhsLo rhsHi lhs rhs : RatQ) :
    OutwardBandwidthGateSpec lhsLo lhsHi rhsLo rhsHi lhs rhs
      (dbftOutwardLeGate lhsLo lhsHi rhsLo rhsHi = DbftGateVerdict.certifiedValid)
      (dbftOutwardLeGate lhsLo lhsHi rhsLo rhsHi = DbftGateVerdict.certifiedInvalid) :=
  dbftOutwardLeGate_sound lhsLo lhsHi rhsLo rhsHi lhs rhs

/-! ### P2: Byzantine Quorum Intersection, `Theorem 2` (`thm:pc`), `Theorem 3` (`thm:nc_good`), `Theorem 4` (`thm:commit_inv`) & W1-W2 -/

example {n : Nat} (f : Nat) (honest S1 S2 : Fin n → Bool)
    (hbft : 3 * f < n)
    (hh : n - f ≤ Protocol.countFin honest)
    (h1 : n - f ≤ Protocol.countFin S1)
    (h2 : n - f ≤ Protocol.countFin S2) :
    n - 3 * f ≤ Protocol.countFin (fun i => honest i && S1 i && S2 i) :=
  bft_quorum_honest_intersection_count f honest S1 S2 hbft hh h1 h2

example {n : Nat} (f : Nat) (honest S1 S2 : Fin n → Bool) :
    BftQuorumIntersectionSpec f honest S1 S2 :=
  p2_bft_quorum_intersection_spec f honest S1 S2

example {n : Nat} (nc : NormalCaseRound n) (h1 h2 : Nat)
    (hbft : 3 * nc.f < n)
    (hq1 : n - nc.f ≤ Consensus.quorumVotes (ncToVoteRecord nc) h1)
    (hq2 : n - nc.f ≤ Consensus.quorumVotes (ncToVoteRecord nc) h2) :
    h1 = h2 :=
  p2_consensus_election_safety_bridge nc h1 h2 hbft hq1 hq2

example {n : Nat} (nc : NormalCaseRound n) (S1 S2 : Fin n → Bool) (m1 m2 : ProposalSummary)
    (hbft : 3 * nc.f < n)
    (hh : n - nc.f ≤ Protocol.countFin nc.honest)
    (hQ1 : ValidReconQuorum nc S1 m1)
    (hQ2 : ValidReconQuorum nc S2 m2) :
    m1 = m2 ∧
    ProposalConsistencySpec (nc.reqOfHash m1.reqHash) (nc.reqOfHash m2.reqHash)
      m1.merkleRoot m2.merkleRoot :=
  thm2_proposal_consistency nc S1 S2 m1 m2 hbft hh hQ1 hQ2

example (n f : Nat) (hbft : 3 * f < n) (hf : 0 < f) :
    honestTotalSlices n f = n - f - 1 ∧
    1 + honestOtherCommits n f = n - f ∧
    f + 1 ≤ n - f :=
  thm3_normal_case_good_primary n f hbft hf

example {n : Nat} (f rho : Nat)
    (execPrefix : Nat → Prop) (honest knowsMu T : Fin n → Bool)
    (hbft : 3 * f < n)
    (hh : n - f ≤ Protocol.countFin honest)
    (hPrefix : ∀ rho' : Nat, rho' < rho → execPrefix rho')
    (hCommitQ : ValidCommitQuorum f honest knowsMu T) :
    NormalCaseCommitInvSpec f rho execPrefix honest knowsMu :=
  thm4_commit_invariant f rho execPrefix honest knowsMu T hbft hh hPrefix hCommitQ

example :
    Protocol.countFin w1Honest = 4 ∧
    Protocol.countFin w1Quorum1 = 4 ∧
    Protocol.countFin w1Quorum2 = 4 ∧
    Protocol.countFin (fun i => w1Honest i && w1Quorum1 i && w1Quorum2 i) = 0 :=
  w1_n3f_split_brain_zero_honest_overlap

example :
    Protocol.countFin w2Honest = 3 ∧
    Protocol.countFin w2SubCommit = 2 ∧
    Protocol.countFin w2VcQuorum = 3 ∧
    Protocol.countFin (fun i => w2Honest i && w2SubCommit i && w2VcQuorum i) = 0 :=
  w2_subquorum_commit_breaks_thm4

/-! ### P3: `Example 2` Dark Replicas, `Theorem 5` (`thm:outofdark`), Client `f+1` `Inform` & W3-W4 -/

example {n : Nat} (sc : CheckpointScenario n)
    (hbft : 3 * sc.f < n)
    (hh : n - sc.f ≤ Protocol.countFin sc.honest)
    (hdark : Protocol.countFin sc.dark ≤ sc.f) :
    n - 2 * sc.f ≤ nonDarkHonestCount sc ∧
    clientConfirmThreshold sc.f ≤ nonDarkHonestCount sc ∧
    Protocol.countFin sc.dark < sc.f + 1 :=
  ex2_undetectable_dark_replicas sc hbft hh hdark

example {n : Nat} (f : Nat) (honest cpSenders : Fin n → Bool)
    (hbft : 3 * f < n)
    (hh : n - f ≤ Protocol.countFin honest)
    (hcp : checkpointQuorumThreshold f ≤ Protocol.countFin cpSenders) :
    ∃ q : Fin n, honest q = true ∧ cpSenders q = true :=
  thm5_checkpoint_recovery_honest_witness f honest cpSenders hbft hh hcp

example {n : Nat} (sc : CheckpointScenario n)
    (hbft : 3 * sc.f < n)
    (hh : n - sc.f ≤ Protocol.countFin sc.honest)
    (hdark : Protocol.countFin sc.dark ≤ sc.f)
    (hcp : checkpointQuorumThreshold sc.f ≤ Protocol.countFin sc.cpSenders) :
    CheckpointRecoverySpec sc.f sc.honest sc.dark sc.cpSenders :=
  p3_checkpoint_recovery_spec sc hbft hh hdark hcp

example {n : Nat} (f : Nat) (honest informSenders : Fin n → Bool)
    (hbft : 3 * f < n)
    (hh : n - f ≤ Protocol.countFin honest)
    (hinf : clientConfirmThreshold f ≤ Protocol.countFin informSenders) :
    ∃ q : Fin n, honest q = true ∧ informSenders q = true :=
  client_inform_quorum_honest_witness f honest informSenders hbft hh hinf

example :
    Protocol.countFin w3Honest = 3 ∧
    Protocol.countFin w3ForgedInforms = w3F ∧
    Protocol.countFin (fun i => w3Honest i && w3ForgedInforms i) = 0 :=
  w3_client_f_informs_zero_honest

example :
    Protocol.countFin w4Honest = 3 ∧
    Protocol.countFin w4PoisonedCP = w4F ∧
    Protocol.countFin (fun i => w4Honest i && w4PoisonedCP i) = 0 :=
  w4_checkpoint_f_poisoned_zero_honest

/-! ### P4: Failure Amplification & Sync, Reqs. 1-4, Corollaries 1-2, `Theorem 7` (`thm:inv_commit`) & W6-W7 -/

example {n : Nat} (f : Nat) (honest failSenders : Fin n → Bool)
    (hbft : 3 * f < n)
    (hh : n - f ≤ Protocol.countFin honest)
    (hamp : failureAmplifyThreshold f ≤ Protocol.countFin failSenders) :
    ∃ q : Fin n, honest q = true ∧ failSenders q = true :=
  vc_failure_amplification_honest f honest failSenders hbft hh hamp

example {n : Nat} (f : Nat) (honest failSenders : Fin n → Bool)
    (hbft : 3 * f < n)
    (hh : n - f ≤ Protocol.countFin honest)
    (hsync : failureSyncThreshold n f ≤ Protocol.countFin failSenders) :
    n - 2 * f ≤ Protocol.countFin (fun i => honest i && failSenders i) ∧
    failureAmplifyThreshold f ≤ Protocol.countFin (fun i => honest i && failSenders i) :=
  vc_failure_sync_amplifies_all f honest failSenders hbft hh hsync

example (D : List ViewChangeMsg) (h : vcReq1Payload D = true) :
    ∀ m : ViewChangeMsg, m ∈ D → m.payloadKnown = true :=
  vcReq1Payload_sound D h

example (f : Nat) (D : List ViewChangeMsg) (h : vcReq2Corr f D = true) :
    ∀ m : ViewChangeMsg, m ∈ D → ∀ c : RoundClaim, c ∈ m.claims →
      c.kind = ClaimKind.executed → f ≤ countCorroborators D m.sender c.round c.reqHash :=
  vcReq2Corr_sound f D h

example (D : List ViewChangeMsg) (h : vcReq3NoOver D = true) :
    ∀ m1 : ViewChangeMsg, m1 ∈ D → ∀ m2 : ViewChangeMsg, m2 ∈ D →
    ∀ c1 : RoundClaim, c1 ∈ m1.claims → ∀ c2 : RoundClaim, c2 ∈ m2.claims →
      c1.kind = ClaimKind.executed → c2.kind = ClaimKind.executed →
      c1.round = c2.round → c1.reqHash = c2.reqHash :=
  vcReq3NoOver_sound D h

example (D : List ViewChangeMsg) (h : vcReq4Recon D = true) :
    ∀ m1 : ViewChangeMsg, m1 ∈ D → ∀ m2 : ViewChangeMsg, m2 ∈ D →
    ∀ c1 : RoundClaim, c1 ∈ m1.claims → ∀ c2 : RoundClaim, c2 ∈ m2.claims →
      c1.kind = ClaimKind.reconstructed → c2.kind = ClaimKind.reconstructed →
      c1.round = c2.round → c1.claimView = c2.claimView →
      c1.reqHash = c2.reqHash ∧ c1.propHash = c2.propHash :=
  vcReq4Recon_sound D h

example {n : Nat} (f rho : Nat)
    (execPrefix : Nat → Prop) (honest knowsMu T S : Fin n → Bool)
    (hbft : 3 * f < n)
    (hh : n - f ≤ Protocol.countFin honest)
    (hPrefix : ∀ rho' : Nat, rho' < rho → execPrefix rho')
    (hCommitQ : ValidCommitQuorum f honest knowsMu T)
    (hVcQuorum : n - f ≤ Protocol.countFin S) :
    ∃ q : Fin n, honest q = true ∧ S q = true ∧ knowsMu q = true :=
  cor1_vc_inv_quorum_witness f rho execPrefix honest knowsMu T S hbft hh hPrefix hCommitQ hVcQuorum

example (f v rho mu : Nat) (D : List ViewChangeMsg)
    (hReqs : vcAllReqsOk f D = true)
    (hMaxView : ∀ m : ViewChangeMsg, m ∈ D → ∀ c : RoundClaim, c ∈ m.claims →
      c.round = rho → c.claimView ≤ v)
    (hExecInv6 : ∀ m : ViewChangeMsg, m ∈ D → ∀ c : RoundClaim, c ∈ m.claims →
      c.round = rho → c.kind = ClaimKind.executed → c.reqHash = mu)
    (hWitness : ∃ m : ViewChangeMsg, m ∈ D ∧ ∃ c : RoundClaim, c ∈ m.claims ∧
      c.round = rho ∧ c.claimView = v ∧ c.reqHash = mu) :
    selectNewViewReq D rho = some mu :=
  cor2_vc_newview_preserves_executed f v rho mu D hReqs hMaxView hExecInv6 hWitness

example :
    ViewChangeInvariantSpec dbftTransSys dbftInv6State (fun s => s.view) :=
  thm7_inv_commit_preserved

example {s0 s : DbftSysState}
    (hreach0 : Protocol.Reachable dbftTransSys s0)
    (hr : Protocol.ReachableFrom dbftTransSys s0 s)
    (rho req : Nat) (h0 : s0.executed rho = some req) :
    s.executed rho = some req ∧ s.locked rho = some req ∧ s0.view ≤ s.view :=
  thm7_executed_persists_across_views hreach0 hr rho req h0

example :
    vcReq1Payload w6BadViewChangeSet = true ∧
    vcReq2Corr 1 w6BadViewChangeSet = false ∧
    vcAllReqsOk 1 w6BadViewChangeSet = false :=
  w6_dropped_corroboration_rejected

example :
    vcAllReqsOk 1 w7MixedViewSet = true ∧
    selectNewViewReq w7MixedViewSet 0 = some 42 ∧
    selectNewViewReqBuggyLowest w7MixedViewSet 0 = some 10 ∧
    selectNewViewReq w7MixedViewSet 0 ≠ selectNewViewReqBuggyLowest w7MixedViewSet 0 :=
  w7_stale_view_choice_violates_inv6

/-! ### P5: Sharpness W5/W8, `Theorems 8 & 9`, Dual-TCB, `PairwiseWitness`, 8/8 `BugCert` & Capstone -/

example :
    isParityPos w5N w5F w5Backup0.val = false ∧
    isSystematicPos w5N w5F w5Backup0.val = true ∧
    countParityHitsInWindow w5N w5F w5M w5Backup0 w5M = 1 :=
  w5_unrotated_rs_starvation_vs_rotated

example :
    RatQ.lt w8TargetCap w8ExactRatio ∧
    RatQ.le w8OutwardLo w8ExactRatio ∧
    RatQ.le w8ExactRatio w8OutwardHi ∧
    dbftOutwardLeGate w8OutwardLo w8OutwardHi w8TargetCap w8TargetCap =
      DbftGateVerdict.unresolvedNumerical :=
  w8_float64_bandwidth_mirage_caught

example {n : Nat}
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
    s0.view ≤ s.view :=
  thm8_consistency_all_views nc S1 S2 m1 m2 hbft hh hQ1 hQ2 hreach0 hr rho tau' h0 h1

example {s0 s : DbftSysState}
    (hreach0 : Protocol.Reachable dbftTransSys s0)
    (hr : Protocol.ReachableFrom dbftTransSys s0 s)
    (rho tau tau' : Nat)
    (h0 : s0.executed rho = some tau)
    (h1 : s.executed rho = some tau') :
    tau = tau' ∧ s0.view ≤ s.view :=
  thm8_sys_consistency_across_views hreach0 hr rho tau tau' h0 h1

example (hist : Consensus.LogHistory) (log1 log2 : List Consensus.LogEntry)
    (hv1 : Consensus.LogValid hist log1) (hv2 : Consensus.LogValid hist log2)
    {idx : Nat} (h1 : idx < log1.length) (h2 : idx < log2.length)
    (hterm : log1[idx].term = log2[idx].term) :
    ∀ (j : Nat) (hj : j ≤ idx),
      log1[j]'(Nat.lt_of_le_of_lt hj h1) = log2[j]'(Nat.lt_of_le_of_lt hj h2) :=
  thm8_ledger_prefix_consistency hist log1 log2 hv1 hv2 h1 h2 hterm

example (n f : Nat) (hbft : 3 * f < n) (hf : 0 < f) :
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
          ∃ q : Fin n, honest q = true ∧ informSenders q = true)) :=
  thm9_dispersedbft_consensus n f hbft hf

example (tier1 owned vendor : Nat) :
    DualTcbDominanceSpec tier1 owned vendor :=
  db10_dual_tcb_dominance tier1 owned vendor

example :
    ∀ (i j : Nat) (hi : i < dbW1ToW8Tags.length) (hj : j < dbW1ToW8Tags.length),
      i < j → dbW1ToW8Tags[i].defectId < dbW1ToW8Tags[j].defectId :=
  pairwise_w1_to_w8_strictly_distinct

example :
    allSlotsPass dbAllBugSlots = true ∧ dbAllBugSlots.length = 8 :=
  db_all_eight_bug_slots_verified

example :
    (¬ ∀ x, B01.b01BuggySafe x = true) ∧
    (¬ ∀ x, B02.b02BuggySafe x = true) ∧
    (¬ ∀ x, B03.b03BuggySafe x = true) ∧
    (¬ ∀ x, B04.b04BuggySafe x = true) ∧
    (¬ ∀ x, B05.b05BuggySafe x = true) ∧
    (¬ ∀ x, B06.b06BuggySafe x = true) ∧
    (¬ ∀ x, B07.b07BuggySafe x = true) ∧
    (¬ ∀ x, B08.b08BuggySafe x = true) :=
  db_all_eight_bugs_disproved

example :
    isParityPos w5N w5F w5Backup0.val = false ∧
    countParityHitsInWindow w5N w5F w5M w5Backup0 w5M = 1 ∧
    RatQ.lt w8TargetCap w8ExactRatio ∧
    dbftOutwardLeGate w8OutwardLo w8OutwardHi w8TargetCap w8TargetCap =
      DbftGateVerdict.unresolvedNumerical ∧
    Protocol.countFin (fun i => w1Honest i && w1Quorum1 i && w1Quorum2 i) = 0 ∧
    Protocol.countFin (fun i => w2Honest i && w2SubCommit i && w2VcQuorum i) = 0 ∧
    Protocol.countFin (fun i => w3Honest i && w3ForgedInforms i) = 0 ∧
    Protocol.countFin (fun i => w4Honest i && w4PoisonedCP i) = 0 ∧
    vcReq2Corr 1 w6BadViewChangeSet = false ∧
    selectNewViewReq w7MixedViewSet 0 = some 42 ∧
    selectNewViewReq w7MixedViewSet 0 ≠ selectNewViewReqBuggyLowest w7MixedViewSet 0 ∧
    dbTcbGamingWitness.tier1Loc * 100 ≤ 5 * dbTcbGamingWitness.fullRepoLoc ∧
    ¬ (dbTcbGamingWitness.tier1Loc * 100 ≤ 5 * dbTcbGamingWitness.projectOwnedLoc) ∧
    allSlotsPass dbAllBugSlots = true :=
  dispersedbftcert_frontier_complete_pack

/-! ### Exact `#guard_msgs` Axiom Bijection (`<= {propext}`, 0 `Classical.choice`, 0 `Quot.sound`) -/

/-- info: 'DispersedBftCert.Proofs.ida_bft_params_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.ida_bft_params_bounds

/-- info: 'DispersedBftCert.Proofs.ida_three_halves_iff_bft' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.ida_three_halves_iff_bft

/-- info: 'DispersedBftCert.Proofs.ida_unrounded_sum_le_three_halves' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.ida_unrounded_sum_le_three_halves

/-- info: 'DispersedBftCert.Proofs.ida_ceiling_dispersal_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.ida_ceiling_dispersal_bound

/-- info: 'DispersedBftCert.Proofs.ida_divisible_exact_three_halves_and_pbft_ratio' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.ida_divisible_exact_three_halves_and_pbft_ratio

/-- info: 'DispersedBftCert.Proofs.ida_primary_egress_le_pbft' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.ida_primary_egress_le_pbft

/-- info: 'DispersedBftCert.Proofs.p1_ida_dispersal_bandwidth_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.p1_ida_dispersal_bandwidth_spec

/-- info: 'DispersedBftCert.Proofs.rem1_rs_rotate_bijection' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.rem1_rs_rotate_bijection

/-- info: 'DispersedBftCert.Proofs.rem1_rs_rotate_period' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.rem1_rs_rotate_period

/-- info: 'DispersedBftCert.Proofs.rem1_rs_every_backup_hits_parity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.rem1_rs_every_backup_hits_parity

/-- info: 'DispersedBftCert.Core.dbftOutwardLeGate_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Core.dbftOutwardLeGate_sound

/-- info: 'DispersedBftCert.Proofs.bft_quorum_honest_intersection_count' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.bft_quorum_honest_intersection_count

/-- info: 'DispersedBftCert.Proofs.p2_bft_quorum_intersection_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.p2_bft_quorum_intersection_spec

/-- info: 'DispersedBftCert.Proofs.p2_consensus_election_safety_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.p2_consensus_election_safety_bridge

/-- info: 'DispersedBftCert.Proofs.thm2_proposal_consistency' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.thm2_proposal_consistency

/-- info: 'DispersedBftCert.Proofs.thm3_normal_case_good_primary' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.thm3_normal_case_good_primary

/-- info: 'DispersedBftCert.Proofs.thm4_commit_invariant' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.thm4_commit_invariant

/-- info: 'DispersedBftCert.Proofs.w1_n3f_split_brain_zero_honest_overlap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.w1_n3f_split_brain_zero_honest_overlap

/-- info: 'DispersedBftCert.Proofs.w2_subquorum_commit_breaks_thm4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.w2_subquorum_commit_breaks_thm4

/-- info: 'DispersedBftCert.Proofs.ex2_undetectable_dark_replicas' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.ex2_undetectable_dark_replicas

/-- info: 'DispersedBftCert.Proofs.thm5_checkpoint_recovery_honest_witness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.thm5_checkpoint_recovery_honest_witness

/-- info: 'DispersedBftCert.Proofs.p3_checkpoint_recovery_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.p3_checkpoint_recovery_spec

/-- info: 'DispersedBftCert.Proofs.client_inform_quorum_honest_witness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.client_inform_quorum_honest_witness

/-- info: 'DispersedBftCert.Proofs.w3_client_f_informs_zero_honest' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.w3_client_f_informs_zero_honest

/-- info: 'DispersedBftCert.Proofs.w4_checkpoint_f_poisoned_zero_honest' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.w4_checkpoint_f_poisoned_zero_honest

/-- info: 'DispersedBftCert.Proofs.vc_failure_amplification_honest' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.vc_failure_amplification_honest

/-- info: 'DispersedBftCert.Proofs.vc_failure_sync_amplifies_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.vc_failure_sync_amplifies_all

/-- info: 'DispersedBftCert.Proofs.vcReq1Payload_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.vcReq1Payload_sound

/-- info: 'DispersedBftCert.Proofs.vcReq2Corr_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.vcReq2Corr_sound

/-- info: 'DispersedBftCert.Proofs.vcReq3NoOver_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.vcReq3NoOver_sound

/-- info: 'DispersedBftCert.Proofs.vcReq4Recon_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.vcReq4Recon_sound

/-- info: 'DispersedBftCert.Proofs.cor1_vc_inv_quorum_witness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.cor1_vc_inv_quorum_witness

/-- info: 'DispersedBftCert.Proofs.cor2_vc_newview_preserves_executed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.cor2_vc_newview_preserves_executed

/-- info: 'DispersedBftCert.Proofs.thm7_inv_commit_preserved' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.thm7_inv_commit_preserved

/-- info: 'DispersedBftCert.Proofs.thm7_executed_persists_across_views' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.thm7_executed_persists_across_views

/-- info: 'DispersedBftCert.Proofs.w6_dropped_corroboration_rejected' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.w6_dropped_corroboration_rejected

/-- info: 'DispersedBftCert.Proofs.w7_stale_view_choice_violates_inv6' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.w7_stale_view_choice_violates_inv6

/-- info: 'DispersedBftCert.Proofs.w5_unrotated_rs_starvation_vs_rotated' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.w5_unrotated_rs_starvation_vs_rotated

/-- info: 'DispersedBftCert.Proofs.w8_float64_bandwidth_mirage_caught' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.w8_float64_bandwidth_mirage_caught

/-- info: 'DispersedBftCert.Proofs.thm8_consistency_all_views' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.thm8_consistency_all_views

/-- info: 'DispersedBftCert.Proofs.thm8_sys_consistency_across_views' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.thm8_sys_consistency_across_views

/-- info: 'DispersedBftCert.Proofs.thm8_ledger_prefix_consistency' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.thm8_ledger_prefix_consistency

/-- info: 'DispersedBftCert.Proofs.thm9_dispersedbft_consensus' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.thm9_dispersedbft_consensus

/-- info: 'DispersedBftCert.Proofs.db10_dual_tcb_dominance' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.db10_dual_tcb_dominance

/-- info: 'DispersedBftCert.Proofs.pairwise_w1_to_w8_strictly_distinct' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.pairwise_w1_to_w8_strictly_distinct

/-- info: 'DispersedBftCert.BugInjection.db_all_eight_bug_slots_verified' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.db_all_eight_bug_slots_verified

/-- info: 'DispersedBftCert.BugInjection.db_all_eight_bugs_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.db_all_eight_bugs_disproved

/-- info: 'DispersedBftCert.dispersedbftcert_frontier_complete_pack' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.dispersedbftcert_frontier_complete_pack
