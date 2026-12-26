/-
  DispersedBftCert.BugInjection.B07_IgnoredHighestViewSummary — BugCert Disproof B07 (`Invariant 6`)
  Refutes selecting a stale/lowest-view `reconstructed` summary instead of the highest-view
  summary `v'' <= v`, violating `Invariant 6` (`W7`).
-/
import Vendor.ConstellationCoreSingle
import DispersedBftCert.Core
import DispersedBftCert.Spec.ViewChangeRecovery

namespace DispersedBftCert.BugInjection.B07

open ConstellationCore
open ConstellationCore.BugCert
open DispersedBftCert.Spec

structure VcSelectInput where
  msgs : List ViewChangeMsg
  round : Nat
  committedReq : Nat
deriving DecidableEq, Repr

/-- Witness `W7`: view-1 stale claim `10` vs view-2 committed claim `42` at round `0`. -/
def wB07 : VcSelectInput := ⟨w7MixedViewSet, 0, 42⟩

/-- Clean `Corollary 2` selector: installs highest-view claim (`some 42 = some committedReq`). -/
def b07CleanSafe (x : VcSelectInput) : Bool :=
  decide (selectNewViewReq x.msgs x.round = some x.committedReq)

/-- Buggy lowest-view selector: installs stale view-1 claim (`some 10 != some 42`). -/
def b07BuggySafe (x : VcSelectInput) : Bool :=
  decide (selectNewViewReqBuggyLowest x.msgs x.round = some x.committedReq)

theorem b07_clean_safe_on_wB07 : b07CleanSafe wB07 = true := by decide
theorem b07_buggy_unsafe_on_wB07 : b07BuggySafe wB07 = false := by decide

theorem b07_nonvacuous_clean_ne_buggy : b07CleanSafe ≠ b07BuggySafe :=
  clean_ne_buggy_of_bool_witness b07CleanSafe b07BuggySafe wB07
    b07_clean_safe_on_wB07 b07_buggy_unsafe_on_wB07

theorem b07_buggy_not_safe : ¬ (b07BuggySafe wB07 = true) :=
  buggy_not_safe_of_bool b07BuggySafe wB07 b07_buggy_unsafe_on_wB07

theorem b07_buggy_refutes_inv6_selection : ¬ (∀ x : VcSelectInput, b07BuggySafe x = true) :=
  disproof_forall_bool b07BuggySafe wB07 b07_buggy_unsafe_on_wB07

end DispersedBftCert.BugInjection.B07
