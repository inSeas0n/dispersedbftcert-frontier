/-
  neg_08_b08_float_mirage_claimed_certified_valid — Negative Control (MUST FAIL with rc=1).
  Falsely claims outward rational interval gate certifies `W8` float64 mirage as `certifiedValid`.
-/
import DispersedBftCert

open DispersedBftCert.Core
open DispersedBftCert.Spec

theorem neg_08_false_float_mirage_certified_valid :
    dbftOutwardLeGate w8OutwardLo w8OutwardHi w8TargetCap w8TargetCap =
      DbftGateVerdict.certifiedValid := by
  decide
