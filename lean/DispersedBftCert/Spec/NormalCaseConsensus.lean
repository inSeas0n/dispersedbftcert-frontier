/-
  DispersedBftCert.Spec.NormalCaseConsensus — Pillar 2 Model (Theorems 2, 3, 4 & Invariant 1)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
  Consumes ConstellationCore.{Protocol, Consensus, CertComb}.
-/
import Vendor.ConstellationCoreSingle
import DispersedBftCert.Spec.SecuritySpec
import DispersedBftCert.Core

namespace DispersedBftCert.Spec

open ConstellationCore
open ConstellationCore.Protocol
open ConstellationCore.Consensus
open ConstellationCore.CertComb
open DispersedBftCert.Core

/-! ### 1. Proposal Summaries & Protocol Variants (`DBFT-ds` vs `DBFT-mp`) -/

/-- Slice authentication variant of DispersedBFT (`Sec. 3.2`). -/
inductive DbftVariant where
  | dbftDs
  | dbftMp
deriving DecidableEq, Repr

/-- Authenticated proposal summary `ProposeS(#(mu), [R], v, rho)`.
    In `DBFT-ds`, `merkleRoot = 0`; in `DBFT-mp`, `merkleRoot` is the Merkle root `R`. -/
structure ProposalSummary where
  reqHash : Nat
  merkleRoot : Nat
  view : Nat
  round : Nat
deriving DecidableEq, Repr

/-- Normal-case round trace capturing single-summary honest endorsement (`Fig. 3` Line `if`),
    cryptographic hash injectivity (`#(mu1) = #(mu2) -> mu1 = mu2`), and `Consensus.VoteRecord`
    endorsement encoding (`ConstellationCore.Consensus`). -/
structure NormalCaseRound (n : Nat) where
  f : Nat
  view : Nat
  round : Nat
  honest : Fin n → Bool
  endorsed : Fin n → Option ProposalSummary
  reqOfHash : Nat → Nat

/-- Projection of a normal-case round onto `ConstellationCore.Consensus.VoteRecord n`
    mapping each replica to the endorsed request hash (`Option Nat`). -/
def ncToVoteRecord {n : Nat} (nc : NormalCaseRound n) : Consensus.VoteRecord n :=
  { term := nc.view
    votedFor := fun r =>
      match nc.endorsed r with
      | some m => some m.reqHash
      | none => none }

/-- A replica set `S` is a valid reconstruction quorum for proposal `m` if `|S| >= n - f` and
    every honest member of `S` endorsed `m`. -/
def ValidReconQuorum {n : Nat} (nc : NormalCaseRound n) (S : Fin n → Bool)
    (m : ProposalSummary) : Prop :=
  n - nc.f ≤ Protocol.countFin S ∧
  ∀ q : Fin n, nc.honest q = true → S q = true → nc.endorsed q = some m

/-- A replica set `T` is a valid commit quorum for `mu` (Theorem 4: replica `r` + `n - f - 1`
    distinct `Commit` senders) if `|T| >= n - f` and every honest member of `T` knows `mu`. -/
def ValidCommitQuorum {n : Nat} (f : Nat) (honest knowsMu T : Fin n → Bool) : Prop :=
  n - f ≤ Protocol.countFin T ∧
  ∀ q : Fin n, honest q = true → T q = true → knowsMu q = true

/-! ### 2. Normal-Case Good-Primary Arithmetic (`Theorem 3`, `thm:nc_good`) -/

/-- Number of honest backups when the primary is honest (`n - f - 1`). -/
def honestBackupCount (n f : Nat) : Nat := n - f - 1

/-- Number of forwarded slices an honest backup receives from other honest backups (`n - f - 2`). -/
def honestForwardedSlices (n f : Nat) : Nat := n - f - 2

/-- Total slices available to every honest backup (1 from honest primary + `n - f - 2` forwarded). -/
def honestTotalSlices (n f : Nat) : Nat := 1 + honestForwardedSlices n f

/-- Number of `Commit` messages each honest replica receives from OTHER honest replicas (`n - f - 1`). -/
def honestOtherCommits (n f : Nat) : Nat := n - f - 1

/-! ### 3. Concrete Sharpness Witnesses (`W1` `n = 3f` Split-Brain & `W2` Sub-Quorum Commit) -/

/-- W1 (`n = 6, f = 2`, so `n = 3f`): honest replicas `{2, 3, 4, 5}`, faulty `{0, 1}`.
    Quorums `S1 = {0, 1, 2, 3}` and `S2 = {0, 1, 4, 5}` each have size `4 = n - f` yet
    have `0` honest replicas in their intersection! -/
def w1N : Nat := 6
def w1F : Nat := 2
def w1Honest : Fin w1N → Bool := fun i => decide (2 ≤ i.val)
def w1Quorum1 : Fin w1N → Bool := fun i => decide (i.val < 4)
def w1Quorum2 : Fin w1N → Bool := fun i => decide (i.val < 2) || decide (4 ≤ i.val)

/-- W2 (`n = 4, f = 1`, sub-quorum commit size `n - f - 1 = 2` instead of `3`):
    honest `{1, 2, 3}`, faulty `{0}`. Sub-quorum commit `T = {0, 1}` (size 2) has only 1 honest
    witness (`1`) and has `0` honest overlap with view-change quorum `S = {0, 2, 3}` (size 3). -/
def w2N : Nat := 4
def w2F : Nat := 1
def w2Honest : Fin w2N → Bool := fun i => decide (1 ≤ i.val)
def w2SubCommit : Fin w2N → Bool := fun i => decide (i.val < 2)
def w2VcQuorum : Fin w2N → Bool := fun i => decide (i.val = 0) || decide (2 ≤ i.val)

end DispersedBftCert.Spec
