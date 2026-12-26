/-
  DispersedBftCert.Spec.SecuritySpec — Tier-1 Normative Declarative Specification
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
  Strictly <= 5.0% of project-owned LOC (ConstellationCoreSingle.lean v1.8.0 excluded).
  All predicates are pure declarative propositions over ConstellationCore.{RatQ, Protocol}
  (zero `ite` inside Props, zero calls to Tier-2 solver functions in hypotheses).
-/
import Vendor.ConstellationCoreSingle

namespace DispersedBftCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.Protocol

/-- P1 (Preliminaries, Example 1): Optimal `(n-1 : n-f-1)` IDA ceiling dispersal bound,
    exact unrounded `(3/2) * sz` total dispersed bytes bound, and primary egress bound vs PBFT. -/
def IdaDispersalBandwidthSpec (n f sz sliceBytes : Nat) (unroundedSum : RatQ) : Prop :=
  3 * f < n →
  0 < f →
  let p := n - 1
  let q := n - f - 1
  2 * q * (p * sliceBytes) ≤ 3 * q * sz + 2 * p * (q - 1) ∧
  RatQ.le unroundedSum (RatQ.mul (RatQ.mkQ 3 2) (RatQ.ofNat sz)) ∧
  p * sliceBytes ≤ p * sz

/-- P1 (Remark 1): Round-robin Reed-Solomon parity rotation `rot` is a bijection on `Fin m`. -/
def ParityRotationBijectionSpec (m : Nat) (rot inv : Fin m → Fin m) : Prop :=
  (∀ i : Fin m, inv (rot i) = i) ∧
  (∀ i : Fin m, rot (inv i) = i)

/-- P2 (Theorems 2 & 4): Under `n > 3f` and `<= f` Byzantine faults, any two `(n - f)` quorums
    intersect in at least `n - 3f >= 1` honest replicas. -/
def BftQuorumIntersectionSpec {n : Nat} (f : Nat) (honest S1 S2 : Fin n → Bool) : Prop :=
  3 * f < n →
  n - f ≤ Protocol.countFin honest →
  n - f ≤ Protocol.countFin S1 →
  n - f ≤ Protocol.countFin S2 →
  n - 3 * f ≤ Protocol.countFin (fun i => honest i && S1 i && S2 i) ∧
  ∃ q : Fin n, honest q = true ∧ S1 q = true ∧ S2 q = true

/-- P2 (Theorem 2, `thm:pc`): Unique reconstructed request `mu1 = mu2` and Merkle root
    `root1 = root2` (`DBFT-mp`) within a view and round. -/
def ProposalConsistencySpec (mu1 mu2 root1 root2 : Nat) : Prop :=
  mu1 = mu2 ∧ root1 = root2

/-- P2 (Theorem 4, `thm:commit_inv`): 3-part commit invariant for executed round `rho`. -/
def NormalCaseCommitInvSpec {n : Nat} (f rho : Nat)
    (execPrefix : Nat → Prop) (honest knowsMu : Fin n → Bool) : Prop :=
  (∀ rho' : Nat, rho' < rho → execPrefix rho') ∧
  (∀ S : Fin n → Bool, n - f ≤ Protocol.countFin S →
    ∃ q : Fin n, honest q = true ∧ S q = true ∧ knowsMu q = true) ∧
  (n - 2 * f ≤ Protocol.countFin (fun i => honest i && knowsMu i) ∧
   f + 1 ≤ Protocol.countFin (fun i => honest i && knowsMu i))

/-- P3 (Example 2 & Theorem 5, `thm:outofdark`): Non-dark honest confirmation `>= f + 1`
    and honest witness existence inside any `>= f + 1` `CheckPoint` quorum. -/
def CheckpointRecoverySpec {n : Nat} (f : Nat)
    (honest dark cpSenders : Fin n → Bool) : Prop :=
  f + 1 ≤ Protocol.countFin (fun i => honest i && (!dark i)) ∧
  ∃ q : Fin n, honest q = true ∧ cpSenders q = true

/-- P4 (Corollaries 1-2, Invariant 6, Theorem 7): View-change transition safety preserving
    committed round values across all reachable views `v <= v'` with monotone non-rollback views. -/
def ViewChangeInvariantSpec {S : Type} (sys : Protocol.TransSys S)
    (Inv : S → Prop) (viewOf : S → Nat) : Prop :=
  (∀ s : S, Protocol.Reachable sys s → Inv s) ∧
  (∀ s0 s : S, Protocol.ReachableFrom sys s0 s →
    viewOf s0 ≤ viewOf s ∧ ¬ (viewOf s < viewOf s0))

/-- P5 (Definition 1, Theorems 8 & 9): Full DispersedBFT consensus specification. -/
def ConsensusDefinitionSpec (consistency eventualTerm clientService : Prop) : Prop :=
  consistency ∧ eventualTerm ∧ clientService

/-- P1/P5 (Outward Bandwidth/Quorum Gate): Sound fail-closed separation between certified valid
    (`lhs <= rhs`) and certified invalid (`rhs < lhs`) exact rational enclosures. -/
def OutwardBandwidthGateSpec (lhsLo lhsHi rhsLo rhsHi lhs rhs : RatQ)
    (certValid certInvalid : Prop) : Prop :=
  RatQ.le lhsLo lhs →
  RatQ.le lhs lhsHi →
  RatQ.le rhsLo rhs →
  RatQ.le rhs rhsHi →
  (certValid → RatQ.le lhs rhs) ∧
  (certInvalid → RatQ.lt rhs lhs) ∧
  ¬ (certValid ∧ certInvalid)

/-- P5 (Anti-Goodhart Dual TCB): Ex-vendor Tier-1 `<= 5%` strictly dominates inclusive TCB. -/
def DualTcbDominanceSpec (tier1 owned vendor : Nat) : Prop :=
  tier1 * 100 ≤ 5 * owned → tier1 * 100 ≤ 5 * (owned + vendor)

end DispersedBftCert.Spec
