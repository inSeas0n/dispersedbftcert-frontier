/-
  neg_01_b01_n3f_claimed_honest_intersection — Negative Control (MUST FAIL with rc=1).
  Falsely claims `n = 3f` (`n = 6, f = 2`, `W1`) guarantees `>= 1` honest quorum intersection.
-/
import DispersedBftCert

open ConstellationCore
open ConstellationCore.Protocol
open DispersedBftCert.Spec

theorem neg_01_false_n3f_honest_overlap :
    1 ≤ Protocol.countFin (fun i => w1Honest i && w1Quorum1 i && w1Quorum2 i) := by
  decide
