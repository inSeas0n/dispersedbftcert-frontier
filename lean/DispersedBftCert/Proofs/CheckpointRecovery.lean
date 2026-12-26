/-
  DispersedBftCert.Proofs.CheckpointRecovery — Pillar 3 Proofs
  (Example 2 Undetectable Dark Replicas, Theorem 5 `thm:outofdark`,
   Client `f + 1` Inform Soundness, W3 & W4 Sharpness Witnesses)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
  Consumes ConstellationCore.{Protocol, CertComb}.
-/
import Vendor.ConstellationCoreSingle
import DispersedBftCert.Core
import DispersedBftCert.Spec.CheckpointRecovery

namespace DispersedBftCert.Proofs

open ConstellationCore
open ConstellationCore.Protocol
open ConstellationCore.CertComb
open DispersedBftCert.Spec
open DispersedBftCert.Core

/-! ### 1. `Example 2` (Undetectable Failure: `|G| <= f` Dark Honest Replicas) -/

/-- `Example 2`: Under `n > 3f`, if at most `f` honest replicas are kept in the dark (`|dark| <= f`),
    then (a) at least `n - 2f` and (b) at least `f + 1` non-dark honest replicas still execute and
    confirm to client `c`, while (c) `|dark| < f + 1` cannot trigger view-change amplification. -/
theorem ex2_undetectable_dark_replicas {n : Nat} (sc : CheckpointScenario n)
    (hbft : 3 * sc.f < n)
    (hh : n - sc.f ≤ Protocol.countFin sc.honest)
    (hdark : Protocol.countFin sc.dark ≤ sc.f) :
    n - 2 * sc.f ≤ nonDarkHonestCount sc ∧
    clientConfirmThreshold sc.f ≤ nonDarkHonestCount sc ∧
    Protocol.countFin sc.dark < sc.f + 1 := by
  have hdiff : n - 2 * sc.f ≤ nonDarkHonestCount sc :=
    dbCountFin_honest_diff_dark sc.honest sc.dark hh hdark
  have hf1 : sc.f + 1 ≤ n - 2 * sc.f := by
    have h3 : (sc.f + 1) + 2 * sc.f ≤ n := by
      have h3f : sc.f + 2 * sc.f = 3 * sc.f := by
        rw [Nat.succ_mul 2 sc.f, Nat.add_comm]
      rw [Nat.add_right_comm, h3f]
      exact hbft
    have hsub := Nat.sub_le_sub_right h3 (2 * sc.f)
    rw [Nat.add_sub_cancel] at hsub
    exact hsub
  exact ⟨hdiff, Nat.le_trans hf1 hdiff, Nat.lt_succ_of_le hdark⟩

/-! ### 2. `Theorem 5` (`thm:outofdark`): `f + 1` `CheckPoint` Quorum Guarantees Honest Recovery -/

/-- `Theorem 5` (`thm:outofdark`): Any set of `>= f + 1` distinct replicas sending identical
    `CheckPoint(⟨m⟩_p)` messages contains at least one honest replica `q` that can supply
    the authentic client request `mu` and all preceding prefix requests. -/
theorem thm5_checkpoint_recovery_honest_witness {n : Nat} (f : Nat)
    (honest cpSenders : Fin n → Bool)
    (hbft : 3 * f < n)
    (hh : n - f ≤ Protocol.countFin honest)
    (hcp : checkpointQuorumThreshold f ≤ Protocol.countFin cpSenders) :
    ∃ q : Fin n, honest q = true ∧ cpSenders q = true := by
  have hfn : f ≤ n :=
    Nat.le_trans (Nat.le_mul_of_pos_left f (by decide : 0 < 3)) (Nat.le_of_lt hbft)
  exact dbExists_honest_in_f_plus_one honest cpSenders hfn hh hcp

/-- Discharging Tier-1 `CheckpointRecoverySpec` combining `Example 2` and `Theorem 5`. -/
theorem p3_checkpoint_recovery_spec {n : Nat} (sc : CheckpointScenario n)
    (hbft : 3 * sc.f < n)
    (hh : n - sc.f ≤ Protocol.countFin sc.honest)
    (hdark : Protocol.countFin sc.dark ≤ sc.f)
    (hcp : checkpointQuorumThreshold sc.f ≤ Protocol.countFin sc.cpSenders) :
    CheckpointRecoverySpec sc.f sc.honest sc.dark sc.cpSenders := by
  have hex2 := ex2_undetectable_dark_replicas sc hbft hh hdark
  have hthm5 := thm5_checkpoint_recovery_honest_witness sc.f sc.honest sc.cpSenders hbft hh hcp
  exact ⟨hex2.2.1, hthm5⟩

/-- Client `f + 1` `Inform` soundness (`Sec. 3.1`, `Invariant 1`): receiving `>= f + 1` identical
    `Inform` messages guarantees at least one honest replica executed `tau` at round `rho`. -/
theorem client_inform_quorum_honest_witness {n : Nat} (f : Nat)
    (honest informSenders : Fin n → Bool)
    (hbft : 3 * f < n)
    (hh : n - f ≤ Protocol.countFin honest)
    (hinf : clientConfirmThreshold f ≤ Protocol.countFin informSenders) :
    ∃ q : Fin n, honest q = true ∧ informSenders q = true :=
  thm5_checkpoint_recovery_honest_witness f honest informSenders hbft hh hinf

/-- Soundness of executable `checkFPlusOneQuorum` gate. -/
theorem checkFPlusOneQuorum_sound (f receivedCount : Nat)
    (h : checkFPlusOneQuorum f receivedCount = true) :
    f + 1 ≤ receivedCount :=
  of_decide_eq_true h

/-! ### 3. Concrete Sharpness Witnesses (`W3` Client `f` Informs & `W4` `f` CheckPoints) -/

/-- W3 (`B03`, `n = 4, f = 1`): Receiving `f = 1` `Inform` messages allows `0` honest senders. -/
theorem w3_client_f_informs_zero_honest :
    Protocol.countFin w3Honest = 3 ∧
    Protocol.countFin w3ForgedInforms = w3F ∧
    Protocol.countFin (fun i => w3Honest i && w3ForgedInforms i) = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- W4 (`B04`, `n = 4, f = 1`): Receiving `f = 1` `CheckPoint` messages allows `0` honest witnesses. -/
theorem w4_checkpoint_f_poisoned_zero_honest :
    Protocol.countFin w4Honest = 3 ∧
    Protocol.countFin w4PoisonedCP = w4F ∧
    Protocol.countFin (fun i => w4Honest i && w4PoisonedCP i) = 0 :=
  ⟨rfl, rfl, rfl⟩

end DispersedBftCert.Proofs
