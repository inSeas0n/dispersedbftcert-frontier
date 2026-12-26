/-
  neg_06_b06_uncorroborated_vc_claimed_valid — Negative Control (MUST FAIL with rc=1).
  Falsely claims uncorroborated Byzantine `executed` claim (`W6`) passes `vcAllReqsOk`.
-/
import DispersedBftCert

open DispersedBftCert.Spec

theorem neg_06_false_uncorroborated_vc_valid :
    vcAllReqsOk 1 w6BadViewChangeSet = true := by
  decide
