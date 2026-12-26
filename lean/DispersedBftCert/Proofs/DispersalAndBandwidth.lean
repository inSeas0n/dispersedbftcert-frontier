/-
  DispersedBftCert.Proofs.DispersalAndBandwidth — Pillar 1 Proofs
  (Preliminaries Optimal `(n-1 : n-f-1)` IDA Bound, Example 1 Primary Egress Ratio vs PBFT,
   Remark 1 Reed-Solomon Parity Rotation Bijection, W5 & W8 Sharpness Witnesses)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
  Consumes ConstellationCore.{RatQ, LinAlg}.
-/
import Vendor.ConstellationCoreSingle
import DispersedBftCert.Core
import DispersedBftCert.Spec.DispersalAndBandwidth

namespace DispersedBftCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open DispersedBftCert.Spec
open DispersedBftCert.Core

/-! ### 1. Optimal `(n-1 : n-f-1)` IDA Ceiling & `(3/2) * ||mu||` Bound (`Preliminaries`, `Example 1`) -/

private theorem nat_3f_eq (f : Nat) : 3 * f = f + f + f := by
  rw [Nat.succ_mul 2 f, Nat.succ_mul 1 f, Nat.one_mul]

private theorem nat_2f_eq (f : Nat) : 2 * f = f + f := by
  rw [Nat.succ_mul 1 f, Nat.one_mul]

/-- Basic BFT parameter inequalities under `n > 3f` and `f > 0`:
    `p = n - 1 >= 3f >= 3`, `q = n - f - 1 >= 2f >= 2`, and `2 * p <= 3 * q`. -/
theorem ida_bft_params_bounds (n f : Nat) (hbft : 3 * f < n) (hf : 0 < f) :
    0 < n - 1 ∧ 0 < n - f - 1 ∧ 3 * f ≤ n - 1 ∧ 2 * f ≤ n - f - 1 ∧
    2 * (n - 1) ≤ 3 * (n - f - 1) := by
  have h3f1 : 3 * f + 1 ≤ n := hbft
  have h1n : 1 ≤ n := Nat.le_trans (Nat.le_add_left 1 (3 * f)) h3f1
  have hp_ge : 3 * f ≤ n - 1 := by
    have h := Nat.sub_le_sub_right h3f1 1
    rw [Nat.add_sub_cancel] at h
    exact h
  have hp_pos : 0 < n - 1 := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide : 0 < 3) hf) hp_ge
  have hq_ge : 2 * f ≤ n - f - 1 := by
    have h3 : 2 * f + f = 3 * f := by rw [nat_3f_eq, nat_2f_eq]
    have hnf : 2 * f + 1 ≤ n - f := by
      have h1 : (2 * f + 1) + f ≤ n := by
        rw [Nat.add_right_comm, h3]
        exact h3f1
      have h2 := Nat.sub_le_sub_right h1 f
      rw [Nat.add_sub_cancel] at h2
      exact h2
    have h3s := Nat.sub_le_sub_right hnf 1
    rw [Nat.add_sub_cancel] at h3s
    exact h3s
  have hq_pos : 0 < n - f - 1 := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide : 0 < 2) hf) hq_ge
  have hfn : f + 1 ≤ n :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left f (by decide : 0 < 3)) 1) h3f1
  have hq_add : (n - f - 1) + (f + 1) = n := by
    rw [Nat.sub_sub]
    exact Nat.sub_add_cancel hfn
  have hp_add : (n - 1) + 1 = n := Nat.sub_add_cancel h1n
  have h2p3q : 2 * (n - 1) ≤ 3 * (n - f - 1) := by
    -- 2*(n-1) + 3*(f+1) = 2n + 3f + 1 <= 3n = 3*(n-f-1) + 3*(f+1)
    have hL : 2 * (n - 1) + 3 * (f + 1) = 2 * n + (3 * f + 1) := by
      have h21 : 2 * (n - 1) + 2 = 2 * n := by
        have := congrArg (fun x => 2 * x) hp_add
        rw [Nat.mul_add, Nat.mul_one] at this
        exact this
      have h3f3 : 3 * (f + 1) = 2 + (3 * f + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        rw [Nat.add_comm 2 (3 * f + 1), Nat.add_assoc]
      rw [h3f3, ← Nat.add_assoc, h21]
    have hR : 3 * (n - f - 1) + 3 * (f + 1) = 3 * n := by
      rw [← Nat.mul_add, hq_add]
    have hcmp : 2 * n + (3 * f + 1) ≤ 3 * n := by
      have h3n : 3 * n = 2 * n + n := by rw [Nat.succ_mul 2 n]
      rw [h3n]
      exact Nat.add_le_add_left h3f1 (2 * n)
    rw [← hL, ← hR] at hcmp
    exact Nat.le_of_add_le_add_right hcmp
  exact ⟨hp_pos, hq_pos, hp_ge, hq_ge, h2p3q⟩

/-- Sharpness characterization: for `f + 1 < n`, `(n - 1) / (n - f - 1) <= 3/2` holds
    if and only if the BFT resilience bound `n > 3f` holds. -/
theorem ida_three_halves_iff_bft (n f : Nat) (hfn : f + 1 < n) :
    2 * (n - 1) ≤ 3 * (n - f - 1) ↔ 3 * f < n := by
  have h1n : 1 ≤ n := Nat.le_trans (Nat.le_add_left 1 f) (Nat.le_of_lt hfn)
  have hp_add : (n - 1) + 1 = n := Nat.sub_add_cancel h1n
  have hq_add : (n - f - 1) + (f + 1) = n := by
    rw [Nat.sub_sub]
    exact Nat.sub_add_cancel (Nat.le_of_lt hfn)
  have hL : 2 * (n - 1) + 3 * (f + 1) = 2 * n + (3 * f + 1) := by
    have h21 : 2 * (n - 1) + 2 = 2 * n := by
      have := congrArg (fun x => 2 * x) hp_add
      rw [Nat.mul_add, Nat.mul_one] at this
      exact this
    have h3f3 : 3 * (f + 1) = 2 + (3 * f + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm 2 (3 * f + 1), Nat.add_assoc]
    rw [h3f3, ← Nat.add_assoc, h21]
  have hR : 3 * (n - f - 1) + 3 * (f + 1) = 3 * n := by
    rw [← Nat.mul_add, hq_add]
  have h3n : 3 * n = 2 * n + n := Nat.succ_mul 2 n
  constructor
  · intro hle
    have h1 := Nat.add_le_add_right hle (3 * (f + 1))
    rw [hL, hR, h3n] at h1
    exact Nat.le_of_add_le_add_left h1
  · intro hbft
    have h1 : 2 * n + (3 * f + 1) ≤ 2 * n + n := Nat.add_le_add_left hbft (2 * n)
    rw [← h3n, ← hL, ← hR] at h1
    exact Nat.le_of_add_le_add_right h1

/-- Exact rational sum of all `n - 1` unrounded IDA slices (`sumFinRatQ`) is at most `(3/2) * sz`. -/
theorem ida_unrounded_sum_le_three_halves (n f sz : Nat)
    (hbft : 3 * f < n) (hf : 0 < f) (hq : 0 < n - f - 1) :
    RatQ.le (idaUnroundedSum (n - 1) sz (n - f - 1) hq)
            (RatQ.mul (RatQ.mkQ 3 2) (RatQ.ofNat sz)) := by
  have h2p3q : 2 * (n - 1) ≤ 3 * (n - f - 1) := (ida_bft_params_bounds n f hbft hf).2.2.2.2
  have hsum : RatQ.eqv (idaUnroundedSum (n - 1) sz (n - f - 1) hq)
      (RatQ.mul (RatQ.ofNat (n - 1)) (idaExactSliceRat sz (n - f - 1) hq)) :=
    dbSumFinRatQ_const (n - 1) (idaExactSliceRat sz (n - f - 1) hq)
  refine dbLe_congr (RatQ.eqv_symm hsum) (RatQ.eqv_refl _) ?_
  show (((n - 1 : Nat) : Int) * (sz : Int)) * ((2 * 1 : Nat) : Int) ≤
       ((3 : Int) * (sz : Int)) * ((1 * (n - f - 1) : Nat) : Int)
  rw [Nat.mul_one, Nat.one_mul]
  have hnat : (n - 1) * sz * 2 ≤ 3 * sz * (n - f - 1) := by
    have h1 : (n - 1) * sz * 2 = (2 * (n - 1)) * sz := by
      rw [Nat.mul_comm ((n - 1) * sz) 2, ← Nat.mul_assoc]
    have h2 : 3 * sz * (n - f - 1) = (3 * (n - f - 1)) * sz := by
      rw [Nat.mul_assoc 3 sz (n - f - 1), Nat.mul_comm sz (n - f - 1), ← Nat.mul_assoc]
    rw [h1, h2]
    exact Nat.mul_le_mul_right sz h2p3q
  have hint := Int.ofNat_le.mpr hnat
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul] at hint
  exact hint

/-- Exact integer ceiling dispersal bound for arbitrary payload byte length `sz`:
    `2 * q * (p * ceil(sz / q)) <= 3 * q * sz + 2 * p * (q - 1)`. -/
theorem ida_ceiling_dispersal_bound (n f sz : Nat) (hbft : 3 * f < n) (hf : 0 < f) :
    let p := n - 1
    let q := n - f - 1
    2 * q * idaTotalBytes ⟨n, f, sz⟩ ≤ 3 * q * sz + 2 * p * (q - 1) := by
  have ⟨_, hq_pos, _, _, h2p3q⟩ := ida_bft_params_bounds n f hbft hf
  dsimp only [idaTotalBytes, idaP, idaQ, idaSliceBytes]
  have hceil : (n - f - 1) * dbCeilDiv sz (n - f - 1) ≤ sz + (n - f - 1 - 1) :=
    dbCeilDiv_mul_le sz (n - f - 1) hq_pos
  have hrearr :
      2 * (n - f - 1) * ((n - 1) * dbCeilDiv sz (n - f - 1)) =
      2 * (n - 1) * ((n - f - 1) * dbCeilDiv sz (n - f - 1)) := by
    rw [Nat.mul_assoc 2 (n - f - 1), ← Nat.mul_assoc (n - f - 1) (n - 1),
        Nat.mul_comm (n - f - 1) (n - 1), Nat.mul_assoc (n - 1) (n - f - 1),
        ← Nat.mul_assoc 2 (n - 1)]
  rw [hrearr]
  have hstep1 :
      2 * (n - 1) * ((n - f - 1) * dbCeilDiv sz (n - f - 1)) ≤
      2 * (n - 1) * (sz + (n - f - 1 - 1)) :=
    Nat.mul_le_mul_left (2 * (n - 1)) hceil
  rw [Nat.mul_add] at hstep1
  have hstep2 : 2 * (n - 1) * sz ≤ 3 * (n - f - 1) * sz :=
    Nat.mul_le_mul_right sz h2p3q
  exact Nat.le_trans hstep1 (Nat.add_le_add_right hstep2 _)

/-- Exact ceiling bound when `q | sz`: total dispersed bytes `<= (3/2) * sz` (`2 * total <= 3 * sz`),
    and exact `q`-fold primary egress reduction vs PBFT (`Example 1`). -/
theorem ida_divisible_exact_three_halves_and_pbft_ratio (n f sz : Nat)
    (hbft : 3 * f < n) (hf : 0 < f) (hdiv : sz % (n - f - 1) = 0) :
    2 * idaTotalBytes ⟨n, f, sz⟩ ≤ 3 * sz ∧
    (n - f - 1) * idaTotalBytes ⟨n, f, sz⟩ = pbftPrimaryEgress ⟨n, f, sz⟩ := by
  have ⟨_, hq_pos, _, _, h2p3q⟩ := ida_bft_params_bounds n f hbft hf
  have hexact : (n - f - 1) * dbCeilDiv sz (n - f - 1) = sz :=
    dbCeilDiv_mul_exact sz (n - f - 1) hq_pos hdiv
  have hpbft : (n - f - 1) * idaTotalBytes ⟨n, f, sz⟩ = pbftPrimaryEgress ⟨n, f, sz⟩ := by
    dsimp only [idaTotalBytes, pbftPrimaryEgress, idaP, idaQ, idaSliceBytes]
    rw [← Nat.mul_assoc (n - f - 1) (n - 1), Nat.mul_comm (n - f - 1) (n - 1),
        Nat.mul_assoc (n - 1) (n - f - 1), hexact]
  have h32 : 2 * idaTotalBytes ⟨n, f, sz⟩ ≤ 3 * sz := by
    have hmul : (n - f - 1) * (2 * idaTotalBytes ⟨n, f, sz⟩) ≤ (n - f - 1) * (3 * sz) := by
      have hL : (n - f - 1) * (2 * idaTotalBytes ⟨n, f, sz⟩) = 2 * ((n - 1) * sz) := by
        rw [Nat.mul_left_comm, hpbft]
        rfl
      have hR : (n - f - 1) * (3 * sz) = (3 * (n - f - 1)) * sz := by
        rw [Nat.mul_left_comm, ← Nat.mul_assoc]
      rw [hL, hR, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right sz h2p3q
    exact Nat.le_of_mul_le_mul_left hmul hq_pos
  exact ⟨h32, hpbft⟩

/-- Primary egress in DispersedBFT never exceeds PBFT primary egress `(n - 1) * sz` (`Example 1`). -/
theorem ida_primary_egress_le_pbft (n f sz : Nat) (hbft : 3 * f < n) (hf : 0 < f) :
    idaTotalBytes ⟨n, f, sz⟩ ≤ pbftPrimaryEgress ⟨n, f, sz⟩ := by
  have ⟨_, hq_pos, _, _, _⟩ := ida_bft_params_bounds n f hbft hf
  dsimp only [idaTotalBytes, pbftPrimaryEgress, idaP, idaQ, idaSliceBytes]
  exact Nat.mul_le_mul_left (n - 1) (dbCeilDiv_le_self sz (n - f - 1) hq_pos)

/-- Discharging Tier-1 `IdaDispersalBandwidthSpec` universally for all `n > 3f`, `f > 0`, `sz`. -/
theorem p1_ida_dispersal_bandwidth_spec (n f sz : Nat) (hq : 0 < n - f - 1) :
    IdaDispersalBandwidthSpec n f sz (idaSliceBytes ⟨n, f, sz⟩)
      (idaUnroundedSum (n - 1) sz (n - f - 1) hq) := by
  intro hbft hf
  exact ⟨ida_ceiling_dispersal_bound n f sz hbft hf,
         ida_unrounded_sum_le_three_halves n f sz hbft hf hq,
         ida_primary_egress_le_pbft n f sz hbft hf⟩

/-! ### 2. `Remark 1`: Round-Robin Reed-Solomon Parity Rotation Bijection & Periodicity -/

/-- `Remark 1`: Single-round backward rotation `i ↦ (i - 1) mod m` is a bijection on `Fin m`
    with explicit inverse `i ↦ (i + 1) mod m`, discharging Tier-1 `ParityRotationBijectionSpec`. -/
theorem rem1_rs_rotate_bijection (m : Nat) :
    ParityRotationBijectionSpec m (rsRotateStep m) (rsRotateInv m) := by
  constructor
  · intro i
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
    apply Fin.ext
    show ((i.val + (m - 1)) % m + 1) % m = i.val
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel (Nat.succ_le_of_lt hm),
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · intro i
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
    apply Fin.ext
    show ((i.val + 1) % m + (m - 1)) % m = i.val
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 (m - 1),
        Nat.sub_add_cancel (Nat.succ_le_of_lt hm),
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Closed-form `r`-round iterated rotation: `rsRotateIter m r i = (i + r * (m - 1)) mod m`. -/
theorem rem1_rs_rotate_iter_val (m : Nat) :
    ∀ (r : Nat) (i : Fin m), (rsRotateIter m r i).val = (i.val + r * (m - 1)) % m
  | 0, i => by
    show i.val = (i.val + 0 * (m - 1)) % m
    rw [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
  | r + 1, i => by
    show ((rsRotateIter m r i).val + (m - 1)) % m = (i.val + (r + 1) * (m - 1)) % m
    rw [rem1_rs_rotate_iter_val m r i, Nat.mod_add_mod, Nat.add_assoc, Nat.succ_mul]

/-- Exact `m`-round periodicity: after `m = n - 1` rounds, every backup returns to its initial slot. -/
theorem rem1_rs_rotate_period (m : Nat) (i : Fin m) :
    rsRotateIter m m i = i := by
  apply Fin.ext
  rw [rem1_rs_rotate_iter_val m m i, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]

/-- Fairness of `Remark 1` rotation: for any `n > 3f`, `f > 0`, and `m = n - 1`, every backup `i`
    lands in parity slot `m - 1` at round `r = i.val + 1` (preventing permanent systematic-slice pinning). -/
theorem rem1_rs_every_backup_hits_parity (n f : Nat) (hbft : 3 * f < n) (hf : 0 < f)
    (i : Fin (n - 1)) :
    isParityPos n f (rsRotateIter (n - 1) (i.val + 1) i).val = true := by
  have ⟨hm_pos, _, _, _, _⟩ := ida_bft_params_bounds n f hbft hf
  let m := n - 1
  have hval : (rsRotateIter m (i.val + 1) i).val = m - 1 := by
    rw [rem1_rs_rotate_iter_val m (i.val + 1) i]
    have hcalc : i.val + (i.val + 1) * (m - 1) = (m - 1) + i.val * m := by
      have hm1 : i.val + i.val * (m - 1) = i.val * m := by
        have h := congrArg (fun x => i.val * x) (Nat.sub_add_cancel (Nat.succ_le_of_lt hm_pos))
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm] at h
        exact h
      calc i.val + (i.val + 1) * (m - 1)
          = i.val + (i.val * (m - 1) + (m - 1)) := by rw [Nat.succ_mul]
        _ = (i.val + i.val * (m - 1)) + (m - 1) := (Nat.add_assoc _ _ _).symm
        _ = i.val * m + (m - 1) := congrArg (· + (m - 1)) hm1
        _ = (m - 1) + i.val * m := Nat.add_comm _ _
    rw [hcalc, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.sub_lt hm_pos Nat.zero_lt_one)]
  rw [hval]
  unfold isParityPos
  have hge : n - f - 1 ≤ m - 1 := by
    have h1 : n - f ≤ n - 1 := by
      have := Nat.sub_le_sub_left (Nat.succ_le_of_lt hf) n
      exact this
    exact Nat.sub_le_sub_right h1 1
  have hlt : m - 1 < m := Nat.sub_lt hm_pos Nat.zero_lt_one
  rw [decide_eq_true hge, decide_eq_true hlt]
  rfl

/-! ### 3. Concrete Sharpness Witnesses (`W5` Unrotated RS Starvation & `W8` Float64 Mirage) -/

/-- W5 (`Remark 1` sharpness): At `n = 4, f = 1, m = 3`, unrotated backup 0 never holds a parity
    slice (`isParityPos 4 1 0 = false`), whereas Remark 1 rotation assigns backup 0 to a parity
    slice exactly `1` time per `3`-round window. -/
theorem w5_unrotated_rs_starvation_vs_rotated :
    isParityPos w5N w5F w5Backup0.val = false ∧
    isSystematicPos w5N w5F w5Backup0.val = true ∧
    countParityHitsInWindow w5N w5F w5M w5Backup0 w5M = 1 :=
  ⟨rfl, rfl, rfl⟩

/-- W8 (`B08` IEEE-754 float64 rounding mirage sharpness):
    Exact ratio `30000000000000001 / 20000000000000000 > 3/2`, yet lies inside the outward
    enclosure `[1.499999999999999, 1.500000000000001]`, which fails closed as `unresolvedNumerical`. -/
theorem w8_float64_bandwidth_mirage_caught :
    RatQ.lt w8TargetCap w8ExactRatio ∧
    RatQ.le w8OutwardLo w8ExactRatio ∧
    RatQ.le w8ExactRatio w8OutwardHi ∧
    dbftOutwardLeGate w8OutwardLo w8OutwardHi w8TargetCap w8TargetCap =
      DbftGateVerdict.unresolvedNumerical := by
  exact ⟨by decide, by decide, by decide, rfl⟩

end DispersedBftCert.Proofs
