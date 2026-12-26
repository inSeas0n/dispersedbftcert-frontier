/-
  neg_07_b07_stale_view_choice_claimed_inv6 — Negative Control (MUST FAIL with rc=1).
  Falsely claims buggy lowest-view selector (`W7`) preserves committed request `42` from view 2.
-/
import DispersedBftCert

open DispersedBftCert.Spec

theorem neg_07_false_stale_view_preserves_inv6 :
    selectNewViewReqBuggyLowest w7MixedViewSet 0 = some 42 := by
  decide
