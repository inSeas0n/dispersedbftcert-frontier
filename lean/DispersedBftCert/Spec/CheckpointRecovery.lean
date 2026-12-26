/-
  DispersedBftCert.Spec.CheckpointRecovery — Pillar 3 Model (Example 2 & Theorem 5 `thm:outofdark`)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
  Consumes ConstellationCore.{Protocol, CertComb}.
-/
import Vendor.ConstellationCoreSingle
import DispersedBftCert.Spec.SecuritySpec
import DispersedBftCert.Core

namespace DispersedBftCert.Spec

open ConstellationCore
open ConstellationCore.Protocol
open ConstellationCore.CertComb
open DispersedBftCert.Core

/-! ### 1. Undetectable Dark-Replica Partition (`Example 2`) & Checkpoint Quorum (`Theorem 5`) -/

/-- Configuration modeling `Example 2` (dark honest set `G` of size `<= f`) and
    `Theorem 5` (`cpSenders` set of `>= f + 1` distinct replicas sending identical `CheckPoint`). -/
structure CheckpointScenario (n : Nat) where
  f : Nat
  honest : Fin n → Bool
  dark : Fin n → Bool
  cpSenders : Fin n → Bool

/-- Required number of identical `Inform` messages for client confirmation (`f + 1`). -/
def clientConfirmThreshold (f : Nat) : Nat := f + 1

/-- Required number of identical `CheckPoint` messages to recover a dark replica (`f + 1`). -/
def checkpointQuorumThreshold (f : Nat) : Nat := f + 1

/-- Executable validator verifying that a `CheckPoint` or `Inform` quorum meets `>= f + 1`. -/
def checkFPlusOneQuorum (f receivedCount : Nat) : Bool :=
  decide (f + 1 ≤ receivedCount)

/-- Number of non-dark honest replicas that execute `tau` and confirm to client `c`. -/
def nonDarkHonestCount {n : Nat} (sc : CheckpointScenario n) : Nat :=
  Protocol.countFin (fun i => sc.honest i && (!sc.dark i))

/-! ### 2. Concrete Sharpness Witnesses (`W3` Client `f` Informs & `W4` `f` CheckPoints) -/

/-- W3 (`B03`, `n = 4, f = 1`): Faulty replica `0` sends `f = 1` forged `Inform` message
    to client `c` with `0` honest senders. -/
def w3N : Nat := 4
def w3F : Nat := 1
def w3Honest : Fin w3N → Bool := fun i => decide (1 ≤ i.val)
def w3ForgedInforms : Fin w3N → Bool := fun i => decide (i.val = 0)

/-- W4 (`B04`, `n = 4, f = 1`): Faulty replica `0` sends `f = 1` poisoned `CheckPoint`
    to dark honest replica `3` with `0` honest witnesses. -/
def w4N : Nat := 4
def w4F : Nat := 1
def w4Honest : Fin w4N → Bool := fun i => decide (1 ≤ i.val)
def w4PoisonedCP : Fin w4N → Bool := fun i => decide (i.val = 0)

end DispersedBftCert.Spec
