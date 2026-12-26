/-
  DispersedBftCert.BugInjection.B02_SubQuorumCommit — BugCert Disproof B02 (Sub-Quorum `n-f-1` Commit)
  Refutes committing on `n - f - 1` replicas (instead of `n - f`), breaking `Theorem 4(ii)` (`W2`).
-/
import Vendor.ConstellationCoreSingle
import DispersedBftCert.Core
import DispersedBftCert.Spec.NormalCaseConsensus

namespace DispersedBftCert.BugInjection.B02

open ConstellationCore
open ConstellationCore.BugCert
open DispersedBftCert.Spec

structure CommitClusterInput where
  n : Nat
  f : Nat
deriving DecidableEq, Repr

/-- Witness `W2`: `n = 4, f = 1` (clean commit quorum `3` overlaps any `3`-quorum in `>= 1` honest;
    buggy sub-quorum `2` has only `1` honest replica -> `1 + 2 = 3 <= 3`, `0` honest overlap). -/
def wB02 : CommitClusterInput := ⟨4, 1⟩

/-- Clean `Theorem 4` commit quorum (`t = n - f`): honest overlap with any `(n - f)` set `> 0`. -/
def b02CleanSafe (x : CommitClusterInput) : Bool :=
  let t := x.n - x.f
  let honest := x.n - x.f
  decide (honest < (t - x.f) + (x.n - 2 * x.f))

/-- Buggy sub-quorum commit (`t = n - f - 1`): breaks `Theorem 4(ii)` on `wB02`. -/
def b02BuggySafe (x : CommitClusterInput) : Bool :=
  let t := x.n - x.f - 1
  let honest := x.n - x.f
  decide (honest < (t - x.f) + (x.n - 2 * x.f))

theorem b02_clean_safe_on_wB02 : b02CleanSafe wB02 = true := by decide
theorem b02_buggy_unsafe_on_wB02 : b02BuggySafe wB02 = false := by decide

theorem b02_nonvacuous_clean_ne_buggy : b02CleanSafe ≠ b02BuggySafe :=
  clean_ne_buggy_of_bool_witness b02CleanSafe b02BuggySafe wB02
    b02_clean_safe_on_wB02 b02_buggy_unsafe_on_wB02

theorem b02_buggy_not_safe : ¬ (b02BuggySafe wB02 = true) :=
  buggy_not_safe_of_bool b02BuggySafe wB02 b02_buggy_unsafe_on_wB02

theorem b02_buggy_refutes_commit_inv : ¬ (∀ x : CommitClusterInput, b02BuggySafe x = true) :=
  disproof_forall_bool b02BuggySafe wB02 b02_buggy_unsafe_on_wB02

end DispersedBftCert.BugInjection.B02
