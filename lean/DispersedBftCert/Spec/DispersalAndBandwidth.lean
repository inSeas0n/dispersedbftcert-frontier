/-
  DispersedBftCert.Spec.DispersalAndBandwidth — Pillar 1 Model (Preliminaries, Example 1, Remark 1)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
  Consumes ConstellationCore.{RatQ, LinAlg}.
-/
import Vendor.ConstellationCoreSingle
import DispersedBftCert.Spec.SecuritySpec
import DispersedBftCert.Core

namespace DispersedBftCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open DispersedBftCert.Core

/-! ### 1. Optimal `(n-1 : n-f-1)` Information Dispersal & Primary Bandwidth (`Example 1`) -/

/-- Configuration for DispersedBFT `(n-1 : n-f-1)` IDA dispersal of a payload of `sz` bytes. -/
structure IdaConfig where
  n : Nat
  f : Nat
  sz : Nat
deriving DecidableEq, Repr

/-- Number of dispersed slices `p = n - 1` (one sent to each backup). -/
def idaP (cfg : IdaConfig) : Nat := cfg.n - 1

/-- Reconstruction threshold `q = n - f - 1` slices needed to recover the client request `mu`. -/
def idaQ (cfg : IdaConfig) : Nat := cfg.n - cfg.f - 1

/-- Ceiling byte size of each dispersed slice: `||Slice(mu, i)|| = ceil(||mu|| / (n - f - 1))`. -/
def idaSliceBytes (cfg : IdaConfig) : Nat := dbCeilDiv cfg.sz (idaQ cfg)

/-- Total dispersed bytes transmitted by the primary across all `n - 1` backups. -/
def idaTotalBytes (cfg : IdaConfig) : Nat := idaP cfg * idaSliceBytes cfg

/-- Primary egress bytes in PBFT (broadcasting full payload to all `n - 1` backups). -/
def pbftPrimaryEgress (cfg : IdaConfig) : Nat := idaP cfg * cfg.sz

/-- Exact unrounded rational slice size `||mu|| / q` (`q > 0`). -/
def idaExactSliceRat (sz q : Nat) (hq : 0 < q) : RatQ := ⟨(sz : Int), q, hq⟩

/-- Exact unrounded rational sum `∑_{i=1}^{p} (||mu|| / q)` via `ConstellationCore.LinAlg.sumFinRatQ`. -/
def idaUnroundedSum (p sz q : Nat) (hq : 0 < q) : RatQ :=
  sumFinRatQ (fun _ : Fin p => idaExactSliceRat sz q hq)

/-- Exact rational primary bandwidth expansion ratio `(n - 1) / (n - f - 1)`. -/
def idaBandwidthFactor (n f : Nat) (hq : 0 < n - f - 1) : RatQ :=
  ⟨((n - 1 : Nat) : Int), n - f - 1, hq⟩

/-- Executable check whether the BFT resilience condition `n > 3f` and `f > 0` holds. -/
def bftResilientBool (n f : Nat) : Bool :=
  decide (0 < f) && decide (3 * f < n)

/-! ### 2. Remark 1 Round-Robin Reed-Solomon Parity Rotation -/

/-- One-round backward shift `i ↦ (i - 1) mod m` (implemented as `(i + (m - 1)) mod m`). -/
def rsRotateStep (m : Nat) (i : Fin m) : Fin m :=
  ⟨(i.val + (m - 1)) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩

/-- Exact inverse forward shift `i ↦ (i + 1) mod m`. -/
def rsRotateInv (m : Nat) (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩

/-- `r`-round iterated Reed-Solomon backup position rotation. -/
def rsRotateIter (m : Nat) : Nat → Fin m → Fin m
  | 0, i => i
  | r + 1, i => rsRotateStep m (rsRotateIter m r i)

/-- Position classification in Reed-Solomon IDA (`Remark 1`): first `n - f - 1` slices are
    systematic ("easy" copies of payload blocks), remaining `f` slices are parity ("hard"). -/
def isSystematicPos (n f pos : Nat) : Bool :=
  decide (pos < n - f - 1)

def isParityPos (n f pos : Nat) : Bool :=
  decide (n - f - 1 ≤ pos) && decide (pos < n - 1)

/-- Count how many rounds in `[0, m)` backup `i` lands in a parity slot under `rsRotateIter`. -/
def countParityHitsInWindow (n f m : Nat) (i : Fin m) : Nat → Nat
  | 0 => 0
  | r + 1 =>
    (if isParityPos n f (rsRotateIter m r i).val then 1 else 0) +
      countParityHitsInWindow n f m i r

/-! ### 3. Concrete Sharpness Witnesses (`W5` Unrotated RS Starvation & `W8` Float64 Mirage) -/

/-- W5 (`Remark 1`, `n = 4, f = 1, m = 3`): Without rotation, backup 0 stays at systematic slot 0
    for all 3 rounds (`0` parity hits), whereas rotated backup 0 hits parity slot 2 once per window. -/
def w5N : Nat := 4
def w5F : Nat := 1
def w5M : Nat := 3
def w5Backup0 : Fin w5M := ⟨0, by decide⟩

/-- W8 (`B08` Float64 Bandwidth Ratio Mirage): Exact ratio `30000000000000001 / 20000000000000000`
    strictly exceeds `3/2` by `5e-17 < 2^-53` (so IEEE-754 float64 rounds it down to `1.5 <= 1.5`),
    while outward rational enclosure `[3/2 - 10^-15, 3/2 + 10^-15]` fails closed (`unresolvedNumerical`). -/
def w8ExactRatio : RatQ := ⟨30000000000000001, 20000000000000000, by decide⟩
def w8TargetCap : RatQ := RatQ.mkQ 3 2
def w8OutwardLo : RatQ := ⟨1499999999999999, 1000000000000000, by decide⟩
def w8OutwardHi : RatQ := ⟨1500000000000001, 1000000000000000, by decide⟩

end DispersedBftCert.Spec
