/-
  DispersedBftCert.Spec.CompositionalSafety — Pillar 5 Model (Theorems 8 & 9, Dual-TCB,
  CertComb Multi-Checkers & PairwiseWitness W1-W8 Separation)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
  Consumes ConstellationCore.{RatQ, CertComb, PairwiseWitness, WireJson}.
-/
import Vendor.ConstellationCoreSingle
import DispersedBftCert.Spec.SecuritySpec
import DispersedBftCert.Core

namespace DispersedBftCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb
open ConstellationCore.PairwiseWitness
open ConstellationCore.WireJson

/-! ### 1. Multi-Constraint Checkers (`ConstellationCore.CertComb`) -/

/-- Executable list-wide upper bound checker `vals[i] <= caps[i]` via `CertComb.checkAllZip`. -/
def dbCheckAllUpperBounds (vals caps : List RatQ) : Bool :=
  checkAllZip RatQ.bleRat vals caps

/-- Executable list-wide margin separation checker `lo + gap <= hi` via `CertComb.checkAllMargins`. -/
def dbCheckAllMarginSeparations (gap : RatQ) (pairs : List (RatQ × RatQ)) : Bool :=
  checkAllMargins gap pairs

/-! ### 2. Anti-Goodhart Dual-TCB Snapshot & Concrete Gaming Witness -/

/-- Exact LOC accounting snapshot separating project-owned LOC from vendored canon LOC. -/
structure DbftTcbSnapshot where
  tier1Loc : Nat
  projectOwnedLoc : Nat
  vendorLoc : Nat
deriving DecidableEq, Repr

def DbftTcbSnapshot.fullRepoLoc (s : DbftTcbSnapshot) : Nat :=
  s.projectOwnedLoc + s.vendorLoc

/-- Gaming witness using `ConstellationCore v1.8.0`'s exact `6,392` raw lines:
    `tier1 = 200`, `owned = 1,000` (20% > 5% ex-vendor breach), `vendor = 6,392`
    (`200 / 7,392 = 2.71% <= 5%` naive inclusive pass). -/
def dbTcbGamingWitness : DbftTcbSnapshot :=
  { tier1Loc := 200, projectOwnedLoc := 1000, vendorLoc := 6392 }

/-! ### 3. Pairwise Witness Separation Table (`W1..W8` via `ConstellationCore.PairwiseWitness`) -/

structure DbftDefectTag where
  defectId : Nat
  pillar : Nat
  code : String
deriving DecidableEq, Repr

def dbW1ToW8Tags : List DbftDefectTag :=
  [ { defectId := 1, pillar := 2, code := "B01_N3F_SPLIT_BRAIN" }
  , { defectId := 2, pillar := 2, code := "B02_SUBQUORUM_COMMIT" }
  , { defectId := 3, pillar := 3, code := "B03_CLIENT_F_INFORMS" }
  , { defectId := 4, pillar := 3, code := "B04_CHECKPOINT_F_POISON" }
  , { defectId := 5, pillar := 1, code := "B05_UNROTATED_RS_STARVATION" }
  , { defectId := 6, pillar := 4, code := "B06_DROPPED_VC_CORROBORATION" }
  , { defectId := 7, pillar := 4, code := "B07_STALE_VIEW_SELECTION" }
  , { defectId := 8, pillar := 1, code := "B08_FLOAT64_QUORUM_MIRAGE" } ]

def dbW1ToW8Ids : List Nat := [1, 2, 3, 4, 5, 6, 7, 8]

def dbTagMatchesId (t : DbftDefectTag) (id : Nat) : Bool :=
  decide (t.defectId = id ∧ 1 ≤ t.pillar ∧ t.pillar ≤ 5)

def dbStrictIdLt (a b : Nat) : Bool := Nat.blt a b

end DispersedBftCert.Spec
