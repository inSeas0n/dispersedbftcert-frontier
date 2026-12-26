/-
  neg_05_b05_unrotated_rs_claimed_fair — Negative Control (MUST FAIL with rc=1).
  Falsely claims unrotated Reed-Solomon slot 0 (`W5`, `n = 4, f = 1`) is a parity slot.
-/
import DispersedBftCert

open DispersedBftCert.Spec

theorem neg_05_false_unrotated_rs_parity :
    isParityPos w5N w5F w5Backup0.val = true := by
  decide
