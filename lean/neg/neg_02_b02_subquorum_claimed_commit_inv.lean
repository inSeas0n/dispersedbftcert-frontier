/-
  neg_02_b02_subquorum_claimed_commit_inv — Negative Control (MUST FAIL with rc=1).
  Falsely claims sub-quorum commit (`n - f - 1 = 2`, `W2`) intersects every `(n - f)` quorum honestly.
-/
import DispersedBftCert

open ConstellationCore
open ConstellationCore.Protocol
open DispersedBftCert.Spec

theorem neg_02_false_subquorum_commit_inv :
    1 ≤ Protocol.countFin (fun i => w2Honest i && w2SubCommit i && w2VcQuorum i) := by
  decide
