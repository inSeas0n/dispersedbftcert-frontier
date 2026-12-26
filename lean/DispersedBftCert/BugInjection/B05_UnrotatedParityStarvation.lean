/-
  DispersedBftCert.BugInjection.B05_UnrotatedParityStarvation — BugCert Disproof B05 (Remark 1)
  Refutes unrotated Reed-Solomon slice assignment where faulty backups permanently discard
  systematic ("easy") slices (`W5`, `Remark 1`).
-/
import Vendor.ConstellationCoreSingle
import DispersedBftCert.Core
import DispersedBftCert.Spec.DispersalAndBandwidth

namespace DispersedBftCert.BugInjection.B05

open ConstellationCore
open ConstellationCore.BugCert
open DispersedBftCert.Spec

structure RsRotationInput where
  n : Nat
  f : Nat
  backupIdx : Nat
deriving DecidableEq, Repr

/-- Witness `W5`: `n = 4, f = 1`, backup `0` permanently pinned at systematic slot `0` without rotation. -/
def wB05 : RsRotationInput := ⟨4, 1, 0⟩

/-- Clean `Remark 1` rotated assignment: backup `i` hits a parity slot at least once per `(n - 1)` window. -/
def b05CleanSafe (x : RsRotationInput) : Bool :=
  if h : x.backupIdx < x.n - 1 then
    decide (0 < countParityHitsInWindow x.n x.f (x.n - 1) ⟨x.backupIdx, h⟩ (x.n - 1))
  else
    false

/-- Buggy static (unrotated) assignment: checks whether static `backupIdx` ever holds a parity slot. -/
def b05BuggySafe (x : RsRotationInput) : Bool :=
  isParityPos x.n x.f x.backupIdx

theorem b05_clean_safe_on_wB05 : b05CleanSafe wB05 = true := by decide
theorem b05_buggy_unsafe_on_wB05 : b05BuggySafe wB05 = false := by decide

theorem b05_nonvacuous_clean_ne_buggy : b05CleanSafe ≠ b05BuggySafe :=
  clean_ne_buggy_of_bool_witness b05CleanSafe b05BuggySafe wB05
    b05_clean_safe_on_wB05 b05_buggy_unsafe_on_wB05

theorem b05_buggy_not_safe : ¬ (b05BuggySafe wB05 = true) :=
  buggy_not_safe_of_bool b05BuggySafe wB05 b05_buggy_unsafe_on_wB05

theorem b05_buggy_refutes_rs_fairness : ¬ (∀ x : RsRotationInput, b05BuggySafe x = true) :=
  disproof_forall_bool b05BuggySafe wB05 b05_buggy_unsafe_on_wB05

end DispersedBftCert.BugInjection.B05
