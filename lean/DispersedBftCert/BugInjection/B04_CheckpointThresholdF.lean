/-
  DispersedBftCert.BugInjection.B04_CheckpointThresholdF — BugCert Disproof B04 (`CheckPoint` Threshold `f`)
  Refutes dark replica accepting `f` `CheckPoint` messages instead of `f + 1` (`W4`, `Theorem 5`).
-/
import Vendor.ConstellationCoreSingle
import DispersedBftCert.Core
import DispersedBftCert.Spec.CheckpointRecovery

namespace DispersedBftCert.BugInjection.B04

open ConstellationCore
open ConstellationCore.BugCert
open DispersedBftCert.Spec

structure CheckpointFaultBudget where
  f : Nat
  byzSenders : Nat
deriving DecidableEq, Repr

/-- Witness `W4`: `f = 1`, `byzSenders = 1` Byzantine replica sending poisoned `CheckPoint`. -/
def wB04 : CheckpointFaultBudget := ⟨1, 1⟩

/-- Clean `Theorem 5` checkpoint quorum (`threshold = f + 1`): strictly exceeds `byzSenders`. -/
def b04CleanSafe (x : CheckpointFaultBudget) : Bool :=
  decide (x.byzSenders < checkpointQuorumThreshold x.f)

/-- Buggy checkpoint quorum (`threshold = f`): allows `f` Byzantine senders to poison dark replica. -/
def b04BuggySafe (x : CheckpointFaultBudget) : Bool :=
  decide (x.byzSenders < x.f)

theorem b04_clean_safe_on_wB04 : b04CleanSafe wB04 = true := by decide
theorem b04_buggy_unsafe_on_wB04 : b04BuggySafe wB04 = false := by decide

theorem b04_nonvacuous_clean_ne_buggy : b04CleanSafe ≠ b04BuggySafe :=
  clean_ne_buggy_of_bool_witness b04CleanSafe b04BuggySafe wB04
    b04_clean_safe_on_wB04 b04_buggy_unsafe_on_wB04

theorem b04_buggy_not_safe : ¬ (b04BuggySafe wB04 = true) :=
  buggy_not_safe_of_bool b04BuggySafe wB04 b04_buggy_unsafe_on_wB04

theorem b04_buggy_refutes_checkpoint_safety :
    ¬ (∀ x : CheckpointFaultBudget, b04BuggySafe x = true) :=
  disproof_forall_bool b04BuggySafe wB04 b04_buggy_unsafe_on_wB04

end DispersedBftCert.BugInjection.B04
