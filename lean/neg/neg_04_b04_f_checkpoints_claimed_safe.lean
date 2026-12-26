/-
  neg_04_b04_f_checkpoints_claimed_safe — Negative Control (MUST FAIL with rc=1).
  Falsely claims `f = 1` `CheckPoint` messages (`W4`) contain at least one honest witness.
-/
import DispersedBftCert

open ConstellationCore
open ConstellationCore.Protocol
open DispersedBftCert.Spec

theorem neg_04_false_f_checkpoints_honest :
    1 ≤ Protocol.countFin (fun i => w4Honest i && w4PoisonedCP i) := by
  decide
