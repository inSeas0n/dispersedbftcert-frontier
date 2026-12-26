/-
  neg_03_b03_f_informs_claimed_honest_witness — Negative Control (MUST FAIL with rc=1).
  Falsely claims `f = 1` `Inform` messages (`W3`) contain at least one honest sender.
-/
import DispersedBftCert

open ConstellationCore
open ConstellationCore.Protocol
open DispersedBftCert.Spec

theorem neg_03_false_f_informs_honest :
    1 ≤ Protocol.countFin (fun i => w3Honest i && w3ForgedInforms i) := by
  decide
