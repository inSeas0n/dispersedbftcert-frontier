/-
  DispersedBftCert.BugInjection.B03_ClientFInforms — BugCert Disproof B03 (Client Accepts `f` Informs)
  Refutes client confirming on `f` `Inform` messages instead of `f + 1` (`W3`, `Sec. 3.1`).
-/
import Vendor.ConstellationCoreSingle
import DispersedBftCert.Core
import DispersedBftCert.Spec.CheckpointRecovery

namespace DispersedBftCert.BugInjection.B03

open ConstellationCore
open ConstellationCore.BugCert
open DispersedBftCert.Spec

structure ClientFaultBudget where
  f : Nat
  byzActive : Nat
deriving DecidableEq, Repr

/-- Witness `W3`: `f = 1`, `byzActive = 1` Byzantine replica forging `Inform` to client `c`. -/
def wB03 : ClientFaultBudget := ⟨1, 1⟩

/-- Clean client protocol (`threshold = f + 1`): strictly exceeds active Byzantine replicas. -/
def b03CleanSafe (x : ClientFaultBudget) : Bool :=
  decide (x.byzActive < clientConfirmThreshold x.f)

/-- Buggy client protocol (`threshold = f`): fails against `f` Byzantine forgers on `wB03`. -/
def b03BuggySafe (x : ClientFaultBudget) : Bool :=
  decide (x.byzActive < x.f)

theorem b03_clean_safe_on_wB03 : b03CleanSafe wB03 = true := by decide
theorem b03_buggy_unsafe_on_wB03 : b03BuggySafe wB03 = false := by decide

theorem b03_nonvacuous_clean_ne_buggy : b03CleanSafe ≠ b03BuggySafe :=
  clean_ne_buggy_of_bool_witness b03CleanSafe b03BuggySafe wB03
    b03_clean_safe_on_wB03 b03_buggy_unsafe_on_wB03

theorem b03_buggy_not_safe : ¬ (b03BuggySafe wB03 = true) :=
  buggy_not_safe_of_bool b03BuggySafe wB03 b03_buggy_unsafe_on_wB03

theorem b03_buggy_refutes_client_confirm : ¬ (∀ x : ClientFaultBudget, b03BuggySafe x = true) :=
  disproof_forall_bool b03BuggySafe wB03 b03_buggy_unsafe_on_wB03

end DispersedBftCert.BugInjection.B03
