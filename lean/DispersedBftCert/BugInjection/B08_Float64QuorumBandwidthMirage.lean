/-
  DispersedBftCert.BugInjection.B08_Float64QuorumBandwidthMirage — BugCert Disproof B08
  Refutes naive IEEE-754 float64 comparison (`fl(ratio) <= 1.5`) when exact ratio strictly
  exceeds `3/2`, vs fail-closed outward rational interval gate `dbftOutwardLeGate` (`W8`).
-/
import Vendor.ConstellationCoreSingle
import DispersedBftCert.Core
import DispersedBftCert.Spec.DispersalAndBandwidth

namespace DispersedBftCert.BugInjection.B08

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.BugCert
open DispersedBftCert.Core
open DispersedBftCert.Spec

structure FloatMirageInput where
  exactRatio : RatQ
  outwardLo : RatQ
  outwardHi : RatQ
  cap : RatQ
  naiveFloatSaysLe : Bool

/-- Witness `W8`: exact ratio `30000000000000001 / 20000000000000000 > 3/2` while IEEE-754
    float64 rounds it down to `1.5 <= 1.5` (`naiveFloatSaysLe = true`). -/
def wB08 : FloatMirageInput :=
  { exactRatio := w8ExactRatio
    outwardLo := w8OutwardLo
    outwardHi := w8OutwardHi
    cap := w8TargetCap
    naiveFloatSaysLe := true }

/-- Clean fail-closed outward gate: never certifies `exactRatio <= cap` when `exactRatio > cap`. -/
def b08CleanSafe (x : FloatMirageInput) : Bool :=
  let verdict := dbftOutwardLeGate x.outwardLo x.outwardHi x.cap x.cap
  (verdict != DbftGateVerdict.certifiedValid) || RatQ.bleRat x.exactRatio x.cap

/-- Buggy naive float64 gate: trusts `naiveFloatSaysLe = true` despite exact `exactRatio > cap`. -/
def b08BuggySafe (x : FloatMirageInput) : Bool :=
  (!x.naiveFloatSaysLe) || RatQ.bleRat x.exactRatio x.cap

theorem b08_clean_safe_on_wB08 : b08CleanSafe wB08 = true := by decide
theorem b08_buggy_unsafe_on_wB08 : b08BuggySafe wB08 = false := by decide

theorem b08_nonvacuous_clean_ne_buggy : b08CleanSafe ≠ b08BuggySafe :=
  clean_ne_buggy_of_bool_witness b08CleanSafe b08BuggySafe wB08
    b08_clean_safe_on_wB08 b08_buggy_unsafe_on_wB08

theorem b08_buggy_not_safe : ¬ (b08BuggySafe wB08 = true) :=
  buggy_not_safe_of_bool b08BuggySafe wB08 b08_buggy_unsafe_on_wB08

theorem b08_buggy_refutes_float_gate : ¬ (∀ x : FloatMirageInput, b08BuggySafe x = true) :=
  disproof_forall_bool b08BuggySafe wB08 b08_buggy_unsafe_on_wB08

end DispersedBftCert.BugInjection.B08
