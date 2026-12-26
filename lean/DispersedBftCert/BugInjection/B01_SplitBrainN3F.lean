/-
  DispersedBftCert.BugInjection.B01_SplitBrainN3F — BugCert Disproof B01 (`n = 3f` Split-Brain)
  Refutes `n = 3f` deployment quorum intersection vs clean `n = 3f + 1` (`W1`, `Theorem 2`).
-/
import Vendor.ConstellationCoreSingle
import DispersedBftCert.Core
import DispersedBftCert.Spec.NormalCaseConsensus

namespace DispersedBftCert.BugInjection.B01

open ConstellationCore
open ConstellationCore.BugCert
open DispersedBftCert.Spec

structure BftDeployInput where
  f : Nat
  faultyCount : Nat
deriving DecidableEq, Repr

/-- Witness `W1`: `f = 2`, `faultyCount = 2` (clean `n = 7` gives `2*(5-2)=6 > 5`, buggy `n = 6` gives `2*(4-2)=4 <= 4`). -/
def wB01 : BftDeployInput := ⟨2, 2⟩

/-- Clean DispersedBFT deployment (`n = 3f + 1`, quorum `n - f`): two quorums guarantee `>= 1` honest overlap. -/
def b01CleanSafe (x : BftDeployInput) : Bool :=
  let n := 3 * x.f + 1
  let q := n - x.f
  let honest := n - x.faultyCount
  decide (honest < 2 * (q - x.faultyCount))

/-- Buggy `n = 3f` deployment (`n = 3f`, quorum `n - f`): fails honest quorum intersection on `wB01`. -/
def b01BuggySafe (x : BftDeployInput) : Bool :=
  let n := 3 * x.f
  let q := n - x.f
  let honest := n - x.faultyCount
  decide (honest < 2 * (q - x.faultyCount))

theorem b01_clean_safe_on_wB01 : b01CleanSafe wB01 = true := by decide
theorem b01_buggy_unsafe_on_wB01 : b01BuggySafe wB01 = false := by decide

theorem b01_nonvacuous_clean_ne_buggy : b01CleanSafe ≠ b01BuggySafe :=
  clean_ne_buggy_of_bool_witness b01CleanSafe b01BuggySafe wB01
    b01_clean_safe_on_wB01 b01_buggy_unsafe_on_wB01

theorem b01_buggy_not_safe : ¬ (b01BuggySafe wB01 = true) :=
  buggy_not_safe_of_bool b01BuggySafe wB01 b01_buggy_unsafe_on_wB01

theorem b01_buggy_refutes_bft_quorum_safety : ¬ (∀ x : BftDeployInput, b01BuggySafe x = true) :=
  disproof_forall_bool b01BuggySafe wB01 b01_buggy_unsafe_on_wB01

end DispersedBftCert.BugInjection.B01
