/-
  DispersedBftCert.BugInjection.B06_DroppedVCCorroboration — BugCert Disproof B06 (`req:corr`)
  Refutes dropping View-Change Requirement 2 (`req:corr`), letting a single Byzantine replica
  inject a fabricated `executed` claim (`W6`).
-/
import Vendor.ConstellationCoreSingle
import DispersedBftCert.Core
import DispersedBftCert.Spec.ViewChangeRecovery

namespace DispersedBftCert.BugInjection.B06

open ConstellationCore
open ConstellationCore.BugCert
open DispersedBftCert.Spec

structure VcCorrInput where
  f : Nat
  msgs : List ViewChangeMsg
deriving DecidableEq, Repr

/-- Witness `W6`: `f = 1`, single Byzantine replica `0` fabricates `executed(0, 999)` with `0` corroborators. -/
def wB06 : VcCorrInput := ⟨1, w6BadViewChangeSet⟩

/-- Clean View-Change validator: rejects `wB06` (`vcAllReqsOk = false`), preventing forged execution install. -/
def b06CleanSafe (x : VcCorrInput) : Bool :=
  !(vcAllReqsOk x.f x.msgs) || vcReq2Corr x.f x.msgs

/-- Buggy View-Change validator omitting `req:corr`: accepts `wB06` when Req 1/3/4 hold despite `req:corr = false`. -/
def b06BuggySafe (x : VcCorrInput) : Bool :=
  let buggyAccept := vcReq1Payload x.msgs && vcReq3NoOver x.msgs && vcReq4Recon x.msgs
  (!buggyAccept) || vcReq2Corr x.f x.msgs

theorem b06_clean_safe_on_wB06 : b06CleanSafe wB06 = true := by decide
theorem b06_buggy_unsafe_on_wB06 : b06BuggySafe wB06 = false := by decide

theorem b06_nonvacuous_clean_ne_buggy : b06CleanSafe ≠ b06BuggySafe :=
  clean_ne_buggy_of_bool_witness b06CleanSafe b06BuggySafe wB06
    b06_clean_safe_on_wB06 b06_buggy_unsafe_on_wB06

theorem b06_buggy_not_safe : ¬ (b06BuggySafe wB06 = true) :=
  buggy_not_safe_of_bool b06BuggySafe wB06 b06_buggy_unsafe_on_wB06

theorem b06_buggy_refutes_vc_corroboration : ¬ (∀ x : VcCorrInput, b06BuggySafe x = true) :=
  disproof_forall_bool b06BuggySafe wB06 b06_buggy_unsafe_on_wB06

end DispersedBftCert.BugInjection.B06
