/-
  DispersedBftCert.Proofs.NormalCaseConsensus — Pillar 2 Proofs
  (Byzantine Quorum Intersection, Consensus.election_safety Bridge, Theorem 2 `thm:pc`,
   Theorem 3 `thm:nc_good`, Theorem 4 `thm:commit_inv`, W1 & W2 Sharpness Witnesses)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
  Consumes ConstellationCore.{Protocol, Consensus, CertComb}.
-/
import Vendor.ConstellationCoreSingle
import DispersedBftCert.Core
import DispersedBftCert.Spec.NormalCaseConsensus

namespace DispersedBftCert.Proofs

open ConstellationCore
open ConstellationCore.Protocol
open ConstellationCore.Consensus
open ConstellationCore.CertComb
open DispersedBftCert.Spec
open DispersedBftCert.Core

/-! ### 1. Exact Byzantine Quorum Intersection (`|honest ∩ S1 ∩ S2| >= n - 3f >= 1`) -/

/-- Exact lower bound on the number of honest replicas in the intersection of two `(n - f)` quorums:
    holds for ALL `|honest| >= n - f` (`0` choice). -/
theorem bft_quorum_honest_intersection_count {n : Nat} (f : Nat)
    (honest S1 S2 : Fin n → Bool)
    (hbft : 3 * f < n)
    (hh : n - f ≤ Protocol.countFin honest)
    (h1 : n - f ≤ Protocol.countFin S1)
    (h2 : n - f ≤ Protocol.countFin S2) :
    n - 3 * f ≤ Protocol.countFin (fun i => honest i && S1 i && S2 i) := by
  have hfn : f ≤ n :=
    Nat.le_trans (Nat.le_mul_of_pos_left f (by decide : 0 < 3)) (Nat.le_of_lt hbft)
  have hnf_add : (n - f) + f = n := Nat.sub_add_cancel hfn
  -- Step 1: |honest ∩ S1| + f >= |honest| and |honest ∩ S2| + f >= |honest|
  have hg1_add : Protocol.countFin honest ≤
      Protocol.countFin (fun i => honest i && S1 i) + f := by
    have hi := dbCountFin_inter_ge honest S1
    have hsum : Protocol.countFin honest + (n - f) ≤
        n + Protocol.countFin (fun i => honest i && S1 i) :=
      Nat.le_trans (Nat.add_le_add_left h1 _) hi
    have hplus : Protocol.countFin honest + n ≤
        n + (Protocol.countFin (fun i => honest i && S1 i) + f) := by
      have h1' := Nat.add_le_add_right hsum f
      rw [Nat.add_assoc (Protocol.countFin honest) (n - f) f, hnf_add,
          Nat.add_assoc n (Protocol.countFin (fun i => honest i && S1 i)) f] at h1'
      exact h1'
    rw [Nat.add_comm (Protocol.countFin honest) n] at hplus
    exact Nat.le_of_add_le_add_left hplus
  have hg2_add : Protocol.countFin honest ≤
      Protocol.countFin (fun i => honest i && S2 i) + f := by
    have hi := dbCountFin_inter_ge honest S2
    have hsum : Protocol.countFin honest + (n - f) ≤
        n + Protocol.countFin (fun i => honest i && S2 i) :=
      Nat.le_trans (Nat.add_le_add_left h2 _) hi
    have hplus : Protocol.countFin honest + n ≤
        n + (Protocol.countFin (fun i => honest i && S2 i) + f) := by
      have h1' := Nat.add_le_add_right hsum f
      rw [Nat.add_assoc (Protocol.countFin honest) (n - f) f, hnf_add,
          Nat.add_assoc n (Protocol.countFin (fun i => honest i && S2 i)) f] at h1'
      exact h1'
    rw [Nat.add_comm (Protocol.countFin honest) n] at hplus
    exact Nat.le_of_add_le_add_left hplus
  -- Step 2: |G1| + |G2| <= |honest| + |G1 ∩ G2| inside carrier `honest`
  have hcar := dbCountFin_inter_ge_in_carrier honest
    (fun i => honest i && S1 i)
    (fun i => honest i && S2 i)
    (fun _ h => bool_and_left h)
    (fun _ h => bool_and_left h)
  have hcongr :
      Protocol.countFin (fun i => (honest i && S1 i) && (honest i && S2 i)) =
      Protocol.countFin (fun i => honest i && S1 i && S2 i) := by
    refine dbCountFin_congr (fun i => ?_)
    cases honest i <;> cases S1 i <;> cases S2 i <;> rfl
  rw [hcongr] at hcar
  -- Step 3: 2 * |honest| <= |G1| + |G2| + 2f <= |honest| + |G1 ∩ G2| + 2f
  have h2h : Protocol.countFin honest + Protocol.countFin honest ≤
      Protocol.countFin honest +
        (Protocol.countFin (fun i => honest i && S1 i && S2 i) + (f + f)) := by
    have hsum := Nat.add_le_add hg1_add hg2_add
    have hrearr :
        (Protocol.countFin (fun i => honest i && S1 i) + f) +
        (Protocol.countFin (fun i => honest i && S2 i) + f) =
        (Protocol.countFin (fun i => honest i && S1 i) +
         Protocol.countFin (fun i => honest i && S2 i)) + (f + f) := by
      rw [Nat.add_assoc, Nat.add_left_comm f, ← Nat.add_assoc]
    rw [hrearr] at hsum
    have hcar' := Nat.add_le_add_right hcar (f + f)
    have hcar'' :
        ((Protocol.countFin (fun i => honest i && S1 i) +
          Protocol.countFin (fun i => honest i && S2 i)) + (f + f)) ≤
        Protocol.countFin honest +
          (Protocol.countFin (fun i => honest i && S1 i && S2 i) + (f + f)) := by
      rw [← Nat.add_assoc (Protocol.countFin honest)]
      exact hcar'
    exact Nat.le_trans hsum hcar''
  have hh_le : Protocol.countFin honest ≤
      Protocol.countFin (fun i => honest i && S1 i && S2 i) + (f + f) :=
    Nat.le_of_add_le_add_left h2h
  have hnf_le : n - f ≤
      Protocol.countFin (fun i => honest i && S1 i && S2 i) + (f + f) :=
    Nat.le_trans hh hh_le
  have h3f_eq : 3 * f = f + (f + f) := by
    rw [Nat.succ_mul 2 f, Nat.succ_mul 1 f, Nat.one_mul, Nat.add_assoc]
  have hn_le : n ≤ Protocol.countFin (fun i => honest i && S1 i && S2 i) + 3 * f := by
    have h := Nat.add_le_add_right hnf_le f
    rw [hnf_add, Nat.add_assoc, Nat.add_comm (f + f) f, ← h3f_eq] at h
    exact h
  exact Nat.sub_le_of_le_add hn_le

/-- Discharging Tier-1 `BftQuorumIntersectionSpec` universally for all `n > 3f` (`0` choice). -/
theorem p2_bft_quorum_intersection_spec {n : Nat} (f : Nat)
    (honest S1 S2 : Fin n → Bool) :
    BftQuorumIntersectionSpec f honest S1 S2 := by
  intro hbft hh h1 h2
  have hcnt := bft_quorum_honest_intersection_count f honest S1 S2 hbft hh h1 h2
  have hpos : 0 < Protocol.countFin (fun i => honest i && S1 i && S2 i) :=
    Nat.lt_of_lt_of_le (Nat.sub_pos_of_lt hbft) hcnt
  match Protocol.exists_of_countFin_pos (fun i => honest i && S1 i && S2 i) hpos with
  | ⟨q, hq⟩ =>
    have hhs1 : honest q && S1 q = true := bool_and_left hq
    exact ⟨hcnt, ⟨q, bool_and_left hhs1, bool_and_right hhs1, bool_and_right hq⟩⟩

/-- Direct bridge to `ConstellationCore.Consensus.election_safety`:
    when two proposal hashes each collect `>= n - f` votes in `ncToVoteRecord nc` under `n > 3f`,
    their request hashes are equal (`n < 2 * (n - f)`). -/
theorem p2_consensus_election_safety_bridge {n : Nat} (nc : NormalCaseRound n)
    (h1 h2 : Nat)
    (hbft : 3 * nc.f < n)
    (hq1 : n - nc.f ≤ Consensus.quorumVotes (ncToVoteRecord nc) h1)
    (hq2 : n - nc.f ≤ Consensus.quorumVotes (ncToVoteRecord nc) h2) :
    h1 = h2 := by
  have hmaj : n < 2 * (n - nc.f) := by
    have h2f : 2 * nc.f < n := by
      have hle : 2 * nc.f ≤ 3 * nc.f := Nat.mul_le_mul_right nc.f (by decide : 2 ≤ 3)
      exact Nat.lt_of_le_of_lt hle hbft
    have hfn : nc.f ≤ n := Nat.le_trans (Nat.le_mul_of_pos_left nc.f (by decide : 0 < 2)) (Nat.le_of_lt h2f)
    have hadd : (n - nc.f) + nc.f = n := Nat.sub_add_cancel hfn
    have h2add : 2 * (n - nc.f) + 2 * nc.f = 2 * n := by
      rw [← Nat.mul_add, hadd]
    have hlt : n + 2 * nc.f < 2 * n := by
      have h2n : 2 * n = n + n := by rw [Nat.succ_mul 1 n, Nat.one_mul]
      rw [h2n]
      exact Nat.add_lt_add_left h2f n
    rw [← h2add] at hlt
    exact Nat.lt_of_add_lt_add_right hlt
  exact Consensus.election_safety (ncToVoteRecord nc) h1 h2 hq1 hq2 hmaj

/-! ### 2. `Theorem 2` (`thm:pc`): Proposal Consistency for `DBFT-ds` and `DBFT-mp` -/

/-- `Theorem 2` (`thm:pc`): Under `n > 3f`, if two replicas reconstruct values from valid
    `(n - f)` reconstruction quorums `S1, S2` for proposal summaries `m1, m2` (for either
    `DBFT-ds` or `DBFT-mp`), then `m1 = m2`, reconstructed requests `mu1 = mu2`, and Merkle
    roots `m1.merkleRoot = m2.merkleRoot`, discharging Tier-1 `ProposalConsistencySpec`. -/
theorem thm2_proposal_consistency {n : Nat} (nc : NormalCaseRound n)
    (S1 S2 : Fin n → Bool) (m1 m2 : ProposalSummary)
    (hbft : 3 * nc.f < n)
    (hh : n - nc.f ≤ Protocol.countFin nc.honest)
    (hQ1 : ValidReconQuorum nc S1 m1)
    (hQ2 : ValidReconQuorum nc S2 m2) :
    m1 = m2 ∧
    ProposalConsistencySpec (nc.reqOfHash m1.reqHash) (nc.reqOfHash m2.reqHash)
      m1.merkleRoot m2.merkleRoot := by
  have ⟨_, ⟨q, hhq, hq1, hq2⟩⟩ :=
    p2_bft_quorum_intersection_spec nc.f nc.honest S1 S2 hbft hh hQ1.1 hQ2.1
  have he1 : nc.endorsed q = some m1 := hQ1.2 q hhq hq1
  have he2 : nc.endorsed q = some m2 := hQ2.2 q hhq hq2
  have hmeq : m1 = m2 := Option.some.inj (Eq.trans he1.symm he2)
  rw [hmeq]
  exact ⟨rfl, rfl, rfl⟩

/-! ### 3. `Theorem 3` (`thm:nc_good`): Good-Primary Normal-Case Reconstruction & Confirmation -/

/-- `Theorem 3` (`thm:nc_good`): Under `n > 3f` (`f >= 1`), with a non-faulty primary:
    (a) every non-faulty backup receives `1 + (n - f - 2) = n - f - 1` slices (exact IDA threshold),
    (b) all `n - f` non-faulty replicas receive `n - f - 1` distinct other `Commit`s, and
    (c) client `c` receives `n - f >= f + 1` identical honest `Inform` confirmations (`Invariant 1`). -/
theorem thm3_normal_case_good_primary (n f : Nat) (hbft : 3 * f < n) (hf : 0 < f) :
    honestTotalSlices n f = n - f - 1 ∧
    1 + honestOtherCommits n f = n - f ∧
    f + 1 ≤ n - f := by
  have h2f1 : 2 * f + 1 ≤ n - f := by
    have h3 : (2 * f + 1) + f ≤ n := by
      have h3f : 2 * f + f = 3 * f := by rw [Nat.succ_mul 2 f]
      rw [Nat.add_right_comm, h3f]
      exact hbft
    have hsub := Nat.sub_le_sub_right h3 f
    rw [Nat.add_sub_cancel] at hsub
    exact hsub
  have hge2 : 2 ≤ n - f := by
    have h2 : 2 ≤ 2 * f := Nat.mul_le_mul_left 2 hf
    exact Nat.le_trans h2 (Nat.le_trans (Nat.le_add_right _ 1) h2f1)
  have hge1 : 1 ≤ n - f - 1 := by
    have := Nat.sub_le_sub_right hge2 1
    exact this
  have hslices : honestTotalSlices n f = n - f - 1 := by
    unfold honestTotalSlices honestForwardedSlices
    have h1 : (n - f - 1 - 1) + 1 = n - f - 1 := Nat.sub_add_cancel hge1
    rw [Nat.add_comm 1 (n - f - 2)]
    exact h1
  have hcommits : 1 + honestOtherCommits n f = n - f := by
    unfold honestOtherCommits
    rw [Nat.add_comm 1 (n - f - 1)]
    exact Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hge2)
  have hconfirm : f + 1 ≤ n - f := by
    have hf2f : f ≤ 2 * f := Nat.le_mul_of_pos_left f (by decide : 0 < 2)
    exact Nat.le_trans (Nat.add_le_add_right hf2f 1) h2f1
  exact ⟨hslices, hcommits, hconfirm⟩

/-! ### 4. `Theorem 4` (`thm:commit_inv`): 3-Part Commit Invariant -/

/-- `Theorem 4` (`thm:commit_inv`): Under `n > 3f`, if any non-faulty replica reaches execution
    in round `rho` with prefix execution and a valid `(n - f)` commit quorum `T`, then:
    (i) all prefix rounds `< rho` were executed;
    (ii) every `(n - f)` replica set `S` contains an honest replica `q ∈ S` that knows `mu`;
    (iii) at least `n - 2f >= f + 1` honest replicas know `mu`.
    Discharges Tier-1 `NormalCaseCommitInvSpec`. -/
theorem thm4_commit_invariant {n : Nat} (f rho : Nat)
    (execPrefix : Nat → Prop) (honest knowsMu T : Fin n → Bool)
    (hbft : 3 * f < n)
    (hh : n - f ≤ Protocol.countFin honest)
    (hPrefix : ∀ rho' : Nat, rho' < rho → execPrefix rho')
    (hCommitQ : ValidCommitQuorum f honest knowsMu T) :
    NormalCaseCommitInvSpec f rho execPrefix honest knowsMu := by
  have hfn : f ≤ n :=
    Nat.le_trans (Nat.le_mul_of_pos_left f (by decide : 0 < 3)) (Nat.le_of_lt hbft)
  refine ⟨hPrefix, ?_, ?_, ?_⟩
  · -- Part (ii): every (n - f) quorum S contains an honest q knowing mu
    intro S hS
    have ⟨_, ⟨q, hhq, hTq, hSq⟩⟩ :=
      p2_bft_quorum_intersection_spec f honest T S hbft hh hCommitQ.1 hS
    exact ⟨q, hhq, hSq, hCommitQ.2 q hhq hTq⟩
  · -- Part (iii-a): at least n - 2f honest replicas know mu
    have hTsub : (n - f) - f ≤ Protocol.countFin (fun i => honest i && T i) :=
      dbCountFin_honest_sub honest T hh hCommitQ.1 hfn
    have hmono : Protocol.countFin (fun i => honest i && T i) ≤
        Protocol.countFin (fun i => honest i && knowsMu i) := by
      refine dbCountFin_mono (fun i hi => ?_)
      have hhi : honest i = true := bool_and_left hi
      have hTi : T i = true := bool_and_right hi
      rw [hhi, hCommitQ.2 i hhi hTi]
      rfl
    have h2f : n - 2 * f = (n - f) - f := by
      rw [Nat.succ_mul 1 f, Nat.one_mul, Nat.sub_sub]
    rw [h2f]
    exact Nat.le_trans hTsub hmono
  · -- Part (iii-b): n - 2f >= f + 1 so at least f + 1 honest replicas know mu
    have hTsub : (n - f) - f ≤ Protocol.countFin (fun i => honest i && T i) :=
      dbCountFin_honest_sub honest T hh hCommitQ.1 hfn
    have hmono : Protocol.countFin (fun i => honest i && T i) ≤
        Protocol.countFin (fun i => honest i && knowsMu i) := by
      refine dbCountFin_mono (fun i hi => ?_)
      have hhi : honest i = true := bool_and_left hi
      have hTi : T i = true := bool_and_right hi
      rw [hhi, hCommitQ.2 i hhi hTi]
      rfl
    have hf1 : f + 1 ≤ (n - f) - f := by
      rw [Nat.sub_sub]
      have h3 : (f + 1) + (f + f) ≤ n := by
        have h3f : f + (f + f) = 3 * f := by
          rw [Nat.succ_mul 2 f, Nat.succ_mul 1 f, Nat.one_mul, Nat.add_assoc]
        rw [Nat.add_right_comm, h3f]
        exact hbft
      have hsub := Nat.sub_le_sub_right h3 (f + f)
      rw [Nat.add_sub_cancel] at hsub
      exact hsub
    exact Nat.le_trans hf1 (Nat.le_trans hTsub hmono)

/-! ### 5. Concrete Sharpness Witnesses (`W1` `n = 3f` Split-Brain & `W2` Sub-Quorum Commit) -/

/-- W1 (`B01`, `n = 6, f = 2`): Two quorums of size `4 = n - f` with `4` honest replicas
    intersect in `0` honest replicas, enabling split-brain equivocation. -/
theorem w1_n3f_split_brain_zero_honest_overlap :
    Protocol.countFin w1Honest = 4 ∧
    Protocol.countFin w1Quorum1 = 4 ∧
    Protocol.countFin w1Quorum2 = 4 ∧
    Protocol.countFin (fun i => w1Honest i && w1Quorum1 i && w1Quorum2 i) = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- W2 (`B02`, `n = 4, f = 1`): Sub-quorum commit `w2SubCommit` (size `2 = n - f - 1`) has
    only `1` honest member and `0` honest overlap with `w2VcQuorum` (size `3 = n - f`),
    violating `Theorem 4(ii)` (`thm:commit_inv`). -/
theorem w2_subquorum_commit_breaks_thm4 :
    Protocol.countFin w2Honest = 3 ∧
    Protocol.countFin w2SubCommit = 2 ∧
    Protocol.countFin w2VcQuorum = 3 ∧
    Protocol.countFin (fun i => w2Honest i && w2SubCommit i && w2VcQuorum i) = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

end DispersedBftCert.Proofs
