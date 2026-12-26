/-
  DispersedBftCert.Core — Project-Owned Exact Nat Ceiling, Bitset Counting & RatQ Helper Lemmas
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Built directly over vendored `ConstellationCore.{RatQ, LinAlg, Protocol, CertComb}` with `db*`
  prefixes to maintain 0 duplicate candidates under `rc trust-audit reuse-audit --require-core-pin`.
-/
import Vendor.ConstellationCoreSingle
import DispersedBftCert.Spec.SecuritySpec

namespace DispersedBftCert.Core

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.Protocol
open ConstellationCore.CertComb
open DispersedBftCert.Spec

/-! ### 1. Exact `Nat` Ceiling Division & Remainder Bounds -/

/-- Exact natural ceiling division `ceil(sz / q)` (returns `0` when `q = 0`). -/
def dbCeilDiv (sz q : Nat) : Nat :=
  if q == 0 then 0 else (sz + q - 1) / q

theorem dbCeilDiv_eq_of_pos (sz q : Nat) (hq : 0 < q) :
    dbCeilDiv sz q = (sz + q - 1) / q := by
  unfold dbCeilDiv
  cases q with
  | zero => exact False.elim (Nat.lt_irrefl 0 hq)
  | succ k => rfl

/-- Exact lower bound: `sz <= q * ceil(sz / q)` for all `q > 0`. -/
theorem dbCeilDiv_mul_ge (sz q : Nat) (hq : 0 < q) :
    sz ≤ q * dbCeilDiv sz q := by
  rw [dbCeilDiv_eq_of_pos sz q hq]
  have hsub : sz + (q - 1) = sz + q - 1 :=
    (Nat.add_sub_assoc (Nat.succ_le_of_lt hq) sz).symm
  have hdiv : q * ((sz + q - 1) / q) + (sz + q - 1) % q = sz + q - 1 :=
    Nat.div_add_mod (sz + q - 1) q
  have hmod : (sz + q - 1) % q ≤ q - 1 :=
    Nat.le_pred_of_lt (Nat.mod_lt (sz + q - 1) hq)
  have hsum : sz + (q - 1) ≤ q * ((sz + q - 1) / q) + (q - 1) :=
    calc sz + (q - 1) = sz + q - 1 := hsub
      _ = q * ((sz + q - 1) / q) + (sz + q - 1) % q := hdiv.symm
      _ ≤ q * ((sz + q - 1) / q) + (q - 1) := Nat.add_le_add_left hmod _
  exact Nat.le_of_add_le_add_right hsum

/-- Exact upper bound: `q * ceil(sz / q) <= sz + (q - 1)` for all `q > 0`. -/
theorem dbCeilDiv_mul_le (sz q : Nat) (hq : 0 < q) :
    q * dbCeilDiv sz q ≤ sz + (q - 1) := by
  rw [dbCeilDiv_eq_of_pos sz q hq]
  have hsub : sz + (q - 1) = sz + q - 1 :=
    (Nat.add_sub_assoc (Nat.succ_le_of_lt hq) sz).symm
  rw [hsub]
  exact Nat.mul_div_le (sz + q - 1) q

/-- Exact divisibility equality: when `sz % q = 0` and `q > 0`, `q * ceil(sz / q) = sz`. -/
theorem dbCeilDiv_mul_exact (sz q : Nat) (hq : 0 < q) (hmod : sz % q = 0) :
    q * dbCeilDiv sz q = sz := by
  have hdiv : q * (sz / q) = sz := by
    have h := Nat.div_add_mod sz q
    rw [hmod, Nat.add_zero] at h
    exact h
  have hge : q * (sz / q) ≤ q * dbCeilDiv sz q := by
    rw [hdiv]
    exact dbCeilDiv_mul_ge sz q hq
  have hlt : q * dbCeilDiv sz q < q * (sz / q + 1) := by
    have hle : q * dbCeilDiv sz q ≤ q * (sz / q) + (q - 1) := by
      rw [hdiv]
      exact dbCeilDiv_mul_le sz q hq
    have hq1 : q * (sz / q) + (q - 1) < q * (sz / q) + q :=
      Nat.add_lt_add_left (Nat.sub_lt hq Nat.zero_lt_one) (q * (sz / q))
    rw [Nat.mul_succ]
    exact Nat.lt_of_le_of_lt hle hq1
  have hk_le : sz / q ≤ dbCeilDiv sz q := Nat.le_of_mul_le_mul_left hge hq
  have hc_lt : dbCeilDiv sz q < sz / q + 1 := by
    cases Nat.lt_or_ge (dbCeilDiv sz q) (sz / q + 1) with
    | inl h => exact h
    | inr hge' => exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_left q hge') hlt)
  have hceq : dbCeilDiv sz q = sz / q := Nat.le_antisymm (Nat.le_of_lt_succ hc_lt) hk_le
  rw [hceq]
  exact hdiv

/-- Ceiling division never exceeds the dividend: `ceil(sz / q) <= sz` for all `q >= 1`. -/
theorem dbCeilDiv_le_self (sz q : Nat) (hq : 0 < q) :
    dbCeilDiv sz q ≤ sz := by
  cases sz with
  | zero =>
    rw [dbCeilDiv_eq_of_pos 0 q hq, Nat.zero_add]
    exact Nat.le_of_eq (Nat.div_eq_of_lt (Nat.sub_lt hq Nat.zero_lt_one))
  | succ k =>
    rw [dbCeilDiv_eq_of_pos (k + 1) q hq]
    have h1 : k + 1 ≤ (k + 1) * q := Nat.le_mul_of_pos_right (k + 1) hq
    have hsub : (k + 1) + (q - 1) = (k + 1) + q - 1 :=
      (Nat.add_sub_assoc (Nat.succ_le_of_lt hq) (k + 1)).symm
    have hlt : (k + 1) + q - 1 < ((k + 1) + 1) * q := by
      rw [← hsub, Nat.succ_mul]
      exact Nat.add_lt_add_of_le_of_lt h1 (Nat.sub_lt hq Nat.zero_lt_one)
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq).mpr hlt)

/-! ### 2. Exact `Fin n` Bitset Counting & BFT Pigeonhole Bridge (`ConstellationCore.Protocol`) -/

theorem dbBoolBit_le_of_imp {a b : Bool} (h : a = true → b = true) :
    Protocol.boolBit a ≤ Protocol.boolBit b := by
  cases a with
  | false => exact Nat.zero_le _
  | true =>
    rw [h rfl]
    exact Nat.le_refl 1

theorem dbCountFin_mono {n : Nat} {p q : Fin n → Bool}
    (h : ∀ i : Fin n, p i = true → q i = true) :
    Protocol.countFin p ≤ Protocol.countFin q := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    exact Nat.add_le_add
      (ih (fun j hj => h ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hj))
      (dbBoolBit_le_of_imp (h ⟨k, Nat.lt_succ_self k⟩))

theorem dbCountFin_congr {n : Nat} {p q : Fin n → Bool}
    (h : ∀ i : Fin n, p i = q i) :
    Protocol.countFin p = Protocol.countFin q := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show Protocol.countFin (fun i : Fin k => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
         Protocol.boolBit (p ⟨k, Nat.lt_succ_self k⟩) =
         Protocol.countFin (fun i : Fin k => q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
         Protocol.boolBit (q ⟨k, Nat.lt_succ_self k⟩)
    rw [ih (fun j => h ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩), h ⟨k, Nat.lt_succ_self k⟩]

/-- Exact complement partition: `countFin p + countFin (!p) = n`. -/
theorem dbCountFin_add_not {n : Nat} (p : Fin n → Bool) :
    Protocol.countFin p + Protocol.countFin (fun i => !p i) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hbit : ∀ b : Bool, Protocol.boolBit b + Protocol.boolBit (!b) = 1 := by
      intro b; cases b <;> rfl
    show (Protocol.countFin (fun i : Fin k => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
          Protocol.boolBit (p ⟨k, Nat.lt_succ_self k⟩)) +
         (Protocol.countFin (fun i : Fin k => !p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
          Protocol.boolBit (!p ⟨k, Nat.lt_succ_self k⟩)) = k + 1
    have hswap : ∀ a b c d : Nat, (a + b) + (c + d) = (a + c) + (b + d) := by
      intro a b c d
      rw [Nat.add_assoc a b (c + d), Nat.add_left_comm b c d, ← Nat.add_assoc a c (b + d)]
    rw [hswap, ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), hbit]

/-- Exact subset partition: `countFin (p && q) + countFin (p && !q) = countFin p`. -/
theorem dbCountFin_split {n : Nat} (p q : Fin n → Bool) :
    Protocol.countFin (fun i => p i && q i) +
    Protocol.countFin (fun i => p i && (!q i)) = Protocol.countFin p := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hbit : ∀ a b : Bool,
        Protocol.boolBit (a && b) + Protocol.boolBit (a && !b) = Protocol.boolBit a := by
      intro a b; cases a <;> cases b <;> rfl
    show (Protocol.countFin (fun i : Fin k => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ &&
                                              q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
          Protocol.boolBit (p ⟨k, Nat.lt_succ_self k⟩ && q ⟨k, Nat.lt_succ_self k⟩)) +
         (Protocol.countFin (fun i : Fin k => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ &&
                                              (!q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) +
          Protocol.boolBit (p ⟨k, Nat.lt_succ_self k⟩ && (!q ⟨k, Nat.lt_succ_self k⟩))) =
         Protocol.countFin (fun i : Fin k => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
         Protocol.boolBit (p ⟨k, Nat.lt_succ_self k⟩)
    have hswap : ∀ a b c d : Nat, (a + b) + (c + d) = (a + c) + (b + d) := by
      intro a b c d
      rw [Nat.add_assoc a b (c + d), Nat.add_left_comm b c d, ← Nat.add_assoc a c (b + d)]
    rw [hswap, ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                  (fun i => q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), hbit]

/-- General finite pigeonhole lower bound: `countFin p + countFin q <= n + countFin (p && q)`. -/
theorem dbCountFin_inter_ge {n : Nat} (p q : Fin n → Bool) :
    Protocol.countFin p + Protocol.countFin q ≤
      n + Protocol.countFin (fun i => p i && q i) := by
  have hu := Protocol.countFin_union_inter p q
  have hle := Protocol.countFin_le (fun i => p i || q i)
  rw [← hu]
  exact Nat.add_le_add_right hle _

/-- Honest subset bound: if `|honest| >= n - f` and `|S| >= k`, then `|honest ∩ S| >= k - f`. -/
theorem dbCountFin_honest_sub {n f k : Nat} (honest S : Fin n → Bool)
    (hh : n - f ≤ Protocol.countFin honest)
    (hS : k ≤ Protocol.countFin S)
    (hfn : f ≤ n) :
    k - f ≤ Protocol.countFin (fun i => honest i && S i) := by
  have hinter := dbCountFin_inter_ge honest S
  have hsum : (n - f) + k ≤ n + Protocol.countFin (fun i => honest i && S i) :=
    Nat.le_trans (Nat.add_le_add hh hS) hinter
  have hadd : (n - f) + f = n := Nat.sub_add_cancel hfn
  cases Nat.le_total f k with
  | inl hfk =>
    have hfk_eq : f + (k - f) = k := by
      rw [Nat.add_comm]
      exact Nat.sub_add_cancel hfk
    have hlhs : (n - f) + k = n + (k - f) := by
      calc (n - f) + k = (n - f) + (f + (k - f)) := congrArg ((n - f) + ·) hfk_eq.symm
        _ = ((n - f) + f) + (k - f) := (Nat.add_assoc (n - f) f (k - f)).symm
        _ = n + (k - f) := congrArg (· + (k - f)) hadd
    rw [hlhs] at hsum
    exact Nat.le_of_add_le_add_left hsum
  | inr hkf =>
    rw [Nat.sub_eq_zero_of_le hkf]
    exact Nat.zero_le _

/-- Subset-bounded intersection lower bound inside a carrier `H`:
    `|G1| + |G2| <= |H| + |G1 ∩ G2|` whenever `G1, G2 ⊆ H`. -/
theorem dbCountFin_inter_ge_in_carrier {n : Nat} (H G1 G2 : Fin n → Bool)
    (h1 : ∀ i : Fin n, G1 i = true → H i = true)
    (h2 : ∀ i : Fin n, G2 i = true → H i = true) :
    Protocol.countFin G1 + Protocol.countFin G2 ≤
      Protocol.countFin H + Protocol.countFin (fun i => G1 i && G2 i) := by
  have hu := Protocol.countFin_union_inter G1 G2
  have hsub : Protocol.countFin (fun i => G1 i || G2 i) ≤ Protocol.countFin H := by
    refine dbCountFin_mono (fun i hi => ?_)
    cases bool_or_cases hi with
    | inl ha => exact h1 i ha
    | inr hb => exact h2 i hb
  rw [← hu]
  exact Nat.add_le_add_right hsub _

/-- Exact `>= f + 1` witness existence: if `countFin honest >= n - f` and `countFin C >= f + 1`,
    then `C` contains at least one honest replica (`0` choice). -/
theorem dbExists_honest_in_f_plus_one {n f : Nat} (honest C : Fin n → Bool)
    (hfn : f ≤ n)
    (hh : n - f ≤ Protocol.countFin honest)
    (hC : f + 1 ≤ Protocol.countFin C) :
    ∃ q : Fin n, honest q = true ∧ C q = true := by
  have hge := dbCountFin_honest_sub honest C hh hC hfn
  have hpos : 0 < Protocol.countFin (fun i => honest i && C i) := by
    have h1 : 1 = (f + 1) - f := by rw [Nat.add_comm f 1, Nat.add_sub_cancel]
    rw [← h1] at hge
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one hge
  match Protocol.exists_of_countFin_pos (fun i => honest i && C i) hpos with
  | ⟨q, hq⟩ => exact ⟨q, bool_and_left hq, bool_and_right hq⟩

/-- Exact non-dark honest count bound: if `|honest| >= n - f` and `|dark| <= f`, then
    `|honest \ dark| >= n - 2f`. -/
theorem dbCountFin_honest_diff_dark {n f : Nat} (honest dark : Fin n → Bool)
    (hh : n - f ≤ Protocol.countFin honest)
    (hd : Protocol.countFin dark ≤ f) :
    n - 2 * f ≤ Protocol.countFin (fun i => honest i && (!dark i)) := by
  have hsplit := dbCountFin_split honest dark
  have hhd_le : Protocol.countFin (fun i => honest i && dark i) ≤ f := by
    have hmono : Protocol.countFin (fun i => honest i && dark i) ≤ Protocol.countFin dark :=
      dbCountFin_mono (fun i hi => bool_and_right hi)
    exact Nat.le_trans hmono hd
  have hsum : n - f ≤ f + Protocol.countFin (fun i => honest i && (!dark i)) := by
    have h1 : Protocol.countFin honest ≤ f + Protocol.countFin (fun i => honest i && (!dark i)) := by
      rw [← hsplit]
      exact Nat.add_le_add_right hhd_le _
    exact Nat.le_trans hh h1
  have h2f : 2 * f = f + f := by rw [Nat.succ_mul 1 f, Nat.one_mul]
  rw [h2f, ← Nat.sub_sub]
  exact Nat.sub_le_of_le_add (by rw [Nat.add_comm]; exact hsum)

/-! ### 3. Exact `RatQ` & `LinAlg.sumFinRatQ` Helper Lemmas (`db*` prefixed) -/

theorem dbOfNat_pos (n : Nat) (h : 0 < n) : RatQ.lt RatQ.zero (RatQ.ofNat n) := by
  show (0 : Int) * ((1 : Nat) : Int) < (n : Int) * ((1 : Nat) : Int)
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact Int.ofNat_lt.mpr h

theorem dbOfNat_nonneg (n : Nat) : RatQ.le RatQ.zero (RatQ.ofNat n) := by
  rw [RatQ.zero_le_iff]
  exact Int.natCast_nonneg n

theorem dbOfNat_add_eqv (m n : Nat) :
    RatQ.eqv (RatQ.ofNat (m + n)) (RatQ.add (RatQ.ofNat m) (RatQ.ofNat n)) := by
  show ((m + n : Nat) : Int) * ((1 * 1 : Nat) : Int) =
       (((m : Int) * ((1 : Nat) : Int) + (n : Int) * ((1 : Nat) : Int)) * ((1 : Nat) : Int))
  rw [Nat.mul_one, Int.natCast_one, Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_one, Int.natCast_add]

theorem dbLe_congr {a a' b b' : RatQ}
    (ha : RatQ.eqv a a') (hb : RatQ.eqv b b') (h : RatQ.le a b) : RatQ.le a' b' :=
  RatQ.le_trans (RatQ.le_of_eqv (RatQ.eqv_symm ha)) (RatQ.le_trans h (RatQ.le_of_eqv hb))

theorem dbAdd_eqv_congr {a a' b b' : RatQ}
    (ha : RatQ.eqv a a') (hb : RatQ.eqv b b') :
    RatQ.eqv (RatQ.add a b) (RatQ.add a' b') :=
  RatQ.le_antisymm_eqv
    (RatQ.add_le_add (RatQ.le_of_eqv ha) (RatQ.le_of_eqv hb))
    (RatQ.add_le_add (RatQ.le_of_eqv (RatQ.eqv_symm ha)) (RatQ.le_of_eqv (RatQ.eqv_symm hb)))

theorem dbMul_eqv_congr {a a' b b' : RatQ}
    (ha : RatQ.eqv a a') (hb : RatQ.eqv b b') :
    RatQ.eqv (RatQ.mul a b) (RatQ.mul a' b') := by
  show (a.num * b.num) * ((a'.den * b'.den : Nat) : Int) =
       (a'.num * b'.num) * ((a.den * b.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  rw [RatQ.int_mul4 a.num b.num (a'.den : Int) (b'.den : Int)]
  rw [RatQ.int_mul4 a'.num b'.num (a.den : Int) (b.den : Int)]
  rw [ha, hb]

theorem dbZero_mul_eqv (a : RatQ) : RatQ.eqv (RatQ.mul RatQ.zero a) RatQ.zero := by
  show (0 * a.num) * ((1 : Nat) : Int) = 0 * ((1 * a.den : Nat) : Int)
  rw [Int.zero_mul, Int.zero_mul, Int.zero_mul]

theorem dbOne_mul_eqv (a : RatQ) : RatQ.eqv (RatQ.mul RatQ.one a) a := by
  show (1 * a.num) * (a.den : Int) = a.num * ((1 * a.den : Nat) : Int)
  rw [Int.one_mul, Nat.one_mul]

theorem dbAdd_mul_eqv (a b c : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.add a b) c) (RatQ.add (RatQ.mul a c) (RatQ.mul b c)) := by
  show ((a.num * (b.den : Int) + b.num * (a.den : Int)) * c.num) *
        (((a.den * c.den) * (b.den * c.den) : Nat) : Int) =
       ((a.num * c.num) * ((b.den * c.den : Nat) : Int) +
        (b.num * c.num) * ((a.den * c.den : Nat) : Int)) *
        (((a.den * b.den) * c.den : Nat) : Int)
  rw [Int.add_mul, Int.add_mul, Int.add_mul]
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
  have h1 :
      ((a.num * (b.den : Int)) * c.num) * (((a.den : Int) * (c.den : Int)) * ((b.den : Int) * (c.den : Int))) =
      ((a.num * c.num) * ((b.den : Int) * (c.den : Int))) * (((a.den : Int) * (b.den : Int)) * (c.den : Int)) := by
    rw [Int.mul_assoc a.num (b.den : Int) c.num, Int.mul_comm (b.den : Int) c.num,
        ← Int.mul_assoc a.num c.num (b.den : Int)]
    rw [Int.mul_assoc (a.num * c.num) (b.den : Int)]
    rw [Int.mul_assoc (a.num * c.num) ((b.den : Int) * (c.den : Int))]
    apply congrArg (fun x => (a.num * c.num) * x)
    rw [Int.mul_comm ((a.den : Int) * (c.den : Int)) ((b.den : Int) * (c.den : Int))]
    rw [← Int.mul_assoc (b.den : Int) ((b.den : Int) * (c.den : Int))]
    rw [Int.mul_comm (b.den : Int) ((b.den : Int) * (c.den : Int))]
    rw [Int.mul_assoc ((b.den : Int) * (c.den : Int)) (b.den : Int) ((a.den : Int) * (c.den : Int))]
    apply congrArg (fun x => ((b.den : Int) * (c.den : Int)) * x)
    rw [← Int.mul_assoc (b.den : Int) (a.den : Int) (c.den : Int), Int.mul_comm (b.den : Int) (a.den : Int)]
  have h2 :
      ((b.num * (a.den : Int)) * c.num) * (((a.den : Int) * (c.den : Int)) * ((b.den : Int) * (c.den : Int))) =
      ((b.num * c.num) * ((a.den : Int) * (c.den : Int))) * (((a.den : Int) * (b.den : Int)) * (c.den : Int)) := by
    rw [Int.mul_assoc b.num (a.den : Int) c.num, Int.mul_comm (a.den : Int) c.num,
        ← Int.mul_assoc b.num c.num (a.den : Int)]
    rw [Int.mul_assoc (b.num * c.num) (a.den : Int)]
    rw [Int.mul_assoc (b.num * c.num) ((a.den : Int) * (c.den : Int))]
    apply congrArg (fun x => (b.num * c.num) * x)
    rw [← Int.mul_assoc (a.den : Int) ((a.den : Int) * (c.den : Int))]
    rw [Int.mul_comm (a.den : Int) ((a.den : Int) * (c.den : Int))]
    rw [Int.mul_assoc ((a.den : Int) * (c.den : Int)) (a.den : Int) ((b.den : Int) * (c.den : Int))]
    apply congrArg (fun x => ((a.den : Int) * (c.den : Int)) * x)
    rw [← Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]
  rw [h1, h2]

theorem dbSumFinRatQ_const (n : Nat) (c : RatQ) :
    RatQ.eqv (sumFinRatQ (fun _ : Fin n => c)) (RatQ.mul (RatQ.ofNat n) c) := by
  induction n with
  | zero => exact RatQ.eqv_symm (dbZero_mul_eqv c)
  | succ k ih =>
    have hsucc : RatQ.eqv (RatQ.ofNat (k + 1)) (RatQ.add (RatQ.ofNat k) RatQ.one) :=
      dbOfNat_add_eqv k 1
    refine RatQ.eqv_trans (dbAdd_eqv_congr ih (RatQ.eqv_refl c)) ?_
    refine RatQ.eqv_trans (dbAdd_eqv_congr (RatQ.eqv_refl _) (RatQ.eqv_symm (dbOne_mul_eqv c))) ?_
    refine RatQ.eqv_trans (RatQ.eqv_symm (dbAdd_mul_eqv (RatQ.ofNat k) RatQ.one c)) ?_
    exact dbMul_eqv_congr (RatQ.eqv_symm hsucc) (RatQ.eqv_refl c)

/-! ### 4. Outward Rational Enclosure Gate (`DbftGateVerdict`) -/

/-- Three-way fail-closed verdict for exact rational outward-interval comparison (`lhs <= rhs`). -/
inductive DbftGateVerdict where
  | certifiedValid
  | certifiedInvalid
  | unresolvedNumerical
deriving DecidableEq, Repr

/-- Decidable fail-closed outward interval band comparison (`[lhsLo, lhsHi]` vs `[rhsLo, rhsHi]`).
    Returns `certifiedValid` iff `lhsHi <= rhsLo`, `certifiedInvalid` iff `rhsHi < lhsLo`,
    and `unresolvedNumerical` whenever the outward bands overlap (catching float64 mirages). -/
def dbftOutwardLeGate (lhsLo lhsHi rhsLo rhsHi : RatQ) : DbftGateVerdict :=
  if RatQ.bleRat lhsHi rhsLo then
    DbftGateVerdict.certifiedValid
  else if RatQ.bltRat rhsHi lhsLo then
    DbftGateVerdict.certifiedInvalid
  else
    DbftGateVerdict.unresolvedNumerical

/-- Soundness of `dbftOutwardLeGate`, discharging Tier-1 `OutwardBandwidthGateSpec` (`0` choice). -/
theorem dbftOutwardLeGate_sound (lhsLo lhsHi rhsLo rhsHi lhs rhs : RatQ) :
    OutwardBandwidthGateSpec lhsLo lhsHi rhsLo rhsHi lhs rhs
      (dbftOutwardLeGate lhsLo lhsHi rhsLo rhsHi = DbftGateVerdict.certifiedValid)
      (dbftOutwardLeGate lhsLo lhsHi rhsLo rhsHi = DbftGateVerdict.certifiedInvalid) := by
  intro hLlo hLhi hRlo hRhi
  refine ⟨?_, ?_, ?_⟩
  · intro hv
    unfold dbftOutwardLeGate at hv
    cases h1 : RatQ.bleRat lhsHi rhsLo with
    | true =>
      have hle : RatQ.le lhsHi rhsLo := (RatQ.bleRat_iff lhsHi rhsLo).mp h1
      exact RatQ.le_trans hLhi (RatQ.le_trans hle hRlo)
    | false =>
      rw [h1] at hv
      cases h2 : RatQ.bltRat rhsHi lhsLo with
      | true =>
        rw [h2] at hv
        exact False.elim (DbftGateVerdict.noConfusion hv)
      | false =>
        rw [h2] at hv
        exact False.elim (DbftGateVerdict.noConfusion hv)
  · intro hi
    unfold dbftOutwardLeGate at hi
    cases h1 : RatQ.bleRat lhsHi rhsLo with
    | true =>
      rw [h1] at hi
      exact False.elim (DbftGateVerdict.noConfusion hi)
    | false =>
      rw [h1] at hi
      cases h2 : RatQ.bltRat rhsHi lhsLo with
      | true =>
        have hlt : RatQ.lt rhsHi lhsLo := (RatQ.bltRat_iff rhsHi lhsLo).mp h2
        exact RatQ.lt_of_le_of_lt hRhi (RatQ.lt_of_lt_of_le hlt hLlo)
      | false =>
        rw [h2] at hi
        exact False.elim (DbftGateVerdict.noConfusion hi)
  · intro ⟨hv, hi⟩
    rw [hv] at hi
    exact DbftGateVerdict.noConfusion hi

end DispersedBftCert.Core
