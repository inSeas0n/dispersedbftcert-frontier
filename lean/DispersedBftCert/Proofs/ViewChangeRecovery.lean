/-
  DispersedBftCert.Proofs.ViewChangeRecovery — Pillar 4 Proofs
  (Failure Amplification & Sync, Requirements 1-4 Soundness, Corollaries 1 & 2,
   Inductive Theorem 7 `thm:inv_commit` over `ConstellationCore.Protocol.TransSys` +
   `ConstellationCore.Consensus.commit_mono_no_rollback`, W6 & W7 Sharpness Witnesses)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
  Consumes ConstellationCore.{Protocol, Consensus, CertComb}.
-/
import Vendor.ConstellationCoreSingle
import DispersedBftCert.Core
import DispersedBftCert.Spec.ViewChangeRecovery
import DispersedBftCert.Proofs.NormalCaseConsensus

namespace DispersedBftCert.Proofs

open ConstellationCore
open ConstellationCore.Protocol
open ConstellationCore.Consensus
open ConstellationCore.CertComb
open DispersedBftCert.Spec
open DispersedBftCert.Core

/-! ### 1. Failure Amplification (`f + 1`) & Synchronization (`n - f`) -/

/-- Indirect failure amplification (`Sec. 3.3.2`): `>= f + 1` `Failure` messages guarantee
    at least one honest sender detected primary failure. -/
theorem vc_failure_amplification_honest {n : Nat} (f : Nat)
    (honest failSenders : Fin n → Bool)
    (hbft : 3 * f < n)
    (hh : n - f ≤ Protocol.countFin honest)
    (hamp : failureAmplifyThreshold f ≤ Protocol.countFin failSenders) :
    ∃ q : Fin n, honest q = true ∧ failSenders q = true := by
  have hfn : f ≤ n :=
    Nat.le_trans (Nat.le_mul_of_pos_left f (by decide : 0 < 3)) (Nat.le_of_lt hbft)
  exact dbExists_honest_in_f_plus_one honest failSenders hfn hh hamp

/-- Failure synchronization (`Sec. 3.3.2`): once any honest replica receives `>= n - f`
    `Failure` messages, at least `n - 2f >= f + 1` of them are from honest replicas, so in a
    reliable period every other honest replica receives `>= f + 1` `Failure` messages in 1 round. -/
theorem vc_failure_sync_amplifies_all {n : Nat} (f : Nat)
    (honest failSenders : Fin n → Bool)
    (hbft : 3 * f < n)
    (hh : n - f ≤ Protocol.countFin honest)
    (hsync : failureSyncThreshold n f ≤ Protocol.countFin failSenders) :
    n - 2 * f ≤ Protocol.countFin (fun i => honest i && failSenders i) ∧
    failureAmplifyThreshold f ≤ Protocol.countFin (fun i => honest i && failSenders i) := by
  have hfn : f ≤ n :=
    Nat.le_trans (Nat.le_mul_of_pos_left f (by decide : 0 < 3)) (Nat.le_of_lt hbft)
  have hsub : (n - f) - f ≤ Protocol.countFin (fun i => honest i && failSenders i) :=
    dbCountFin_honest_sub honest failSenders hh hsync hfn
  have h2f : n - 2 * f = (n - f) - f := by
    rw [Nat.succ_mul 1 f, Nat.one_mul, Nat.sub_sub]
  have hf1 : f + 1 ≤ n - 2 * f := by
    have h3 : (f + 1) + 2 * f ≤ n := by
      have h3f : f + 2 * f = 3 * f := by rw [Nat.succ_mul 2 f, Nat.add_comm]
      rw [Nat.add_right_comm, h3f]
      exact hbft
    have h := Nat.sub_le_sub_right h3 (2 * f)
    rw [Nat.add_sub_cancel] at h
    exact h
  rw [← h2f] at hsub
  exact ⟨hsub, Nat.le_trans hf1 hsub⟩

/-! ### 2. Soundness of Executable View-Change Requirements 1–4 (`ConstellationCore.CertComb`) -/

theorem vcReq1Payload_sound (D : List ViewChangeMsg) (h : vcReq1Payload D = true) :
    ∀ m : ViewChangeMsg, m ∈ D → m.payloadKnown = true := by
  unfold vcReq1Payload at h
  exact checkAll_sound (fun m => m.payloadKnown) D h

theorem vcReq2Corr_sound (f : Nat) (D : List ViewChangeMsg) (h : vcReq2Corr f D = true) :
    ∀ m : ViewChangeMsg, m ∈ D → ∀ c : RoundClaim, c ∈ m.claims →
      c.kind = ClaimKind.executed → f ≤ countCorroborators D m.sender c.round c.reqHash := by
  intro m hm c hc hkind
  unfold vcReq2Corr at h
  have hm_ok := checkAll_sound _ D h m hm
  have hc_ok := checkAll_sound _ m.claims hm_ok c hc
  rw [hkind] at hc_ok
  exact of_decide_eq_true hc_ok

theorem vcReq3NoOver_sound (D : List ViewChangeMsg) (h : vcReq3NoOver D = true) :
    ∀ m1 : ViewChangeMsg, m1 ∈ D → ∀ m2 : ViewChangeMsg, m2 ∈ D →
    ∀ c1 : RoundClaim, c1 ∈ m1.claims → ∀ c2 : RoundClaim, c2 ∈ m2.claims →
      c1.kind = ClaimKind.executed → c2.kind = ClaimKind.executed →
      c1.round = c2.round → c1.reqHash = c2.reqHash := by
  intro m1 hm1 m2 hm2 c1 hc1 c2 hc2 hk1 hk2 hr
  unfold vcReq3NoOver at h
  have hp := checkAllPairs_sound _ D h m1 hm1 m2 hm2
  have h1 := checkAll_sound _ m1.claims hp c1 hc1
  have h2 := checkAll_sound _ m2.claims h1 c2 hc2
  rw [hk1, hk2] at h2
  have hdec : decide (c1.round = c2.round) = true := decide_eq_true hr
  rw [hdec] at h2
  exact of_decide_eq_true h2

theorem vcReq4Recon_sound (D : List ViewChangeMsg) (h : vcReq4Recon D = true) :
    ∀ m1 : ViewChangeMsg, m1 ∈ D → ∀ m2 : ViewChangeMsg, m2 ∈ D →
    ∀ c1 : RoundClaim, c1 ∈ m1.claims → ∀ c2 : RoundClaim, c2 ∈ m2.claims →
      c1.kind = ClaimKind.reconstructed → c2.kind = ClaimKind.reconstructed →
      c1.round = c2.round → c1.claimView = c2.claimView →
      c1.reqHash = c2.reqHash ∧ c1.propHash = c2.propHash := by
  intro m1 hm1 m2 hm2 c1 hc1 c2 hc2 hk1 hk2 hr hv
  unfold vcReq4Recon at h
  have hp := checkAllPairs_sound _ D h m1 hm1 m2 hm2
  have h1 := checkAll_sound _ m1.claims hp c1 hc1
  have h2 := checkAll_sound _ m2.claims h1 c2 hc2
  rw [hk1, hk2] at h2
  have hdec : (decide (c1.round = c2.round) && decide (c1.claimView = c2.claimView)) = true := by
    rw [decide_eq_true hr, decide_eq_true hv]
    rfl
  rw [hdec] at h2
  exact ⟨of_decide_eq_true (bool_and_left h2), of_decide_eq_true (bool_and_right h2)⟩

/-! ### 3. `Corollary 1` (`cor:vc_inv`) & `Corollary 2` (`cor:vc_nv`) -/

/-- `Corollary 1` (`cor:vc_inv`): Assuming `n > 3f` and commit quorum `T` for `(rho, mu)` in view `v`,
    any set `S` of `>= n - f` state summaries for view `v` includes an honest replica `q ∈ S`
    knowing `mu` (hence reporting `executed(rho, m)` or `reconstructed(rho, m)` for `mu`). -/
theorem cor1_vc_inv_quorum_witness {n : Nat} (f rho : Nat)
    (execPrefix : Nat → Prop) (honest knowsMu T S : Fin n → Bool)
    (hbft : 3 * f < n)
    (hh : n - f ≤ Protocol.countFin honest)
    (hPrefix : ∀ rho' : Nat, rho' < rho → execPrefix rho')
    (hCommitQ : ValidCommitQuorum f honest knowsMu T)
    (hVcQuorum : n - f ≤ Protocol.countFin S) :
    ∃ q : Fin n, honest q = true ∧ S q = true ∧ knowsMu q = true :=
  (thm4_commit_invariant f rho execPrefix honest knowsMu T hbft hh hPrefix hCommitQ).2.1 S hVcQuorum

private theorem pickHighestViewClaim_eq_none_imp_nil :
    ∀ (cs : List RoundClaim), pickHighestViewClaim cs = none → cs = []
  | [], _ => rfl
  | c :: cs, h => by
    unfold pickHighestViewClaim at h
    cases hrec : pickHighestViewClaim cs with
    | none =>
      rw [hrec] at h
      cases h
    | some prev =>
      rw [hrec] at h
      dsimp only at h
      split at h <;> cases h

private theorem pickHighestViewClaim_mem_and_max :
    ∀ (cs : List RoundClaim) (best : RoundClaim),
      pickHighestViewClaim cs = some best →
      best ∈ cs ∧ ∀ c : RoundClaim, c ∈ cs → c.claimView ≤ best.claimView
  | [], _, h => by cases h
  | c :: cs, best, h => by
    unfold pickHighestViewClaim at h
    cases hrec : pickHighestViewClaim cs with
    | none =>
      rw [hrec] at h
      have hcb : c = best := Option.some.inj h
      subst hcb
      have hnil : cs = [] := pickHighestViewClaim_eq_none_imp_nil cs hrec
      subst hnil
      refine ⟨List.Mem.head [], ?_⟩
      intro x hx
      cases hx with
      | head => exact Nat.le_refl _
      | tail _ hn => cases hn
    | some prev =>
      rw [hrec] at h
      dsimp only at h
      have ih := pickHighestViewClaim_mem_and_max cs prev hrec
      split at h
      · next hltp =>
        have hcb : c = best := Option.some.inj h
        subst hcb
        refine ⟨List.Mem.head cs, ?_⟩
        intro x hx
        cases hx with
        | head => exact Nat.le_refl _
        | tail _ hmem => exact Nat.le_trans (ih.2 x hmem) (Nat.le_of_lt hltp)
      · next hgep =>
        have hpb : prev = best := Option.some.inj h
        subst hpb
        refine ⟨List.Mem.tail c ih.1, ?_⟩
        intro x hx
        cases hx with
        | head => exact Nat.ge_of_not_lt hgep
        | tail _ hmem => exact ih.2 x hmem

private theorem dbListFilter_mem_iff {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (x : α), x ∈ dbListFilter p xs ↔ x ∈ xs ∧ p x = true
  | [], _ =>
    ⟨(fun h => by cases h), (fun h => by cases h.1)⟩
  | hd :: tl, x => by
    unfold dbListFilter
    cases hhd : p hd with
    | true =>
      show x ∈ hd :: dbListFilter p tl ↔ x ∈ hd :: tl ∧ p x = true
      constructor
      · intro h
        cases h with
        | head => exact ⟨List.Mem.head tl, hhd⟩
        | tail _ htl =>
          have ⟨hm, hp⟩ := (dbListFilter_mem_iff p tl x).mp htl
          exact ⟨List.Mem.tail hd hm, hp⟩
      · intro ⟨hm, hp⟩
        cases hm with
        | head => exact List.Mem.head _
        | tail _ htl => exact List.Mem.tail hd ((dbListFilter_mem_iff p tl x).mpr ⟨htl, hp⟩)
    | false =>
      show x ∈ dbListFilter p tl ↔ x ∈ hd :: tl ∧ p x = true
      constructor
      · intro h
        have ⟨hm, hp⟩ := (dbListFilter_mem_iff p tl x).mp h
        exact ⟨List.Mem.tail hd hm, hp⟩
      · intro ⟨hm, hp⟩
        cases hm with
        | head =>
          rw [hhd] at hp
          exact False.elim (Bool.noConfusion hp)
        | tail _ htl =>
          exact (dbListFilter_mem_iff p tl x).mpr ⟨htl, hp⟩

private theorem dbListAppend_mem_iff {α : Type} :
    ∀ (xs ys : List α) (x : α), x ∈ xs ++ ys ↔ x ∈ xs ∨ x ∈ ys
  | [], _, _ =>
    ⟨(fun h => Or.inr h), (fun h => by cases h with | inl h1 => cases h1 | inr h2 => exact h2)⟩
  | hd :: tl, ys, x => by
    constructor
    · intro h
      cases h with
      | head => exact Or.inl (List.Mem.head tl)
      | tail _ htl =>
        cases (dbListAppend_mem_iff tl ys x).mp htl with
        | inl h1 => exact Or.inl (List.Mem.tail hd h1)
        | inr h2 => exact Or.inr h2
    · intro h
      cases h with
      | inl h1 =>
        cases h1 with
        | head => exact List.Mem.head _
        | tail _ htl => exact List.Mem.tail hd ((dbListAppend_mem_iff tl ys x).mpr (Or.inl htl))
      | inr h2 =>
        exact List.Mem.tail hd ((dbListAppend_mem_iff tl ys x).mpr (Or.inr h2))

private theorem claimsForRound_mem_iff (D : List ViewChangeMsg) (rho : Nat) (c : RoundClaim) :
    c ∈ claimsForRound D rho ↔ (∃ m : ViewChangeMsg, m ∈ D ∧ c ∈ m.claims) ∧ c.round = rho := by
  unfold claimsForRound
  have hflat : ∀ (xs : List ViewChangeMsg) (x : RoundClaim),
      x ∈ dbFlattenClaims xs ↔ ∃ m : ViewChangeMsg, m ∈ xs ∧ x ∈ m.claims := by
    intro xs x
    induction xs with
    | nil =>
      constructor
      · intro hx; cases hx
      · intro ⟨_, hm, _⟩; cases hm
    | cons hd tl ih =>
      show x ∈ hd.claims ++ dbFlattenClaims tl ↔ _
      rw [dbListAppend_mem_iff, ih]
      constructor
      · intro h
        cases h with
        | inl hhd => exact ⟨hd, List.Mem.head tl, hhd⟩
        | inr htl =>
          match htl with
          | ⟨m, hm, hcm⟩ => exact ⟨m, List.Mem.tail hd hm, hcm⟩
      · intro ⟨m, hm, hcm⟩
        cases hm with
        | head => exact Or.inl hcm
        | tail _ hmt => exact Or.inr ⟨m, hmt, hcm⟩
  rw [dbListFilter_mem_iff, hflat]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨h1, of_decide_eq_true h2⟩
  · intro ⟨h1, h2⟩
    exact ⟨h1, decide_eq_true h2⟩

/-- `Corollary 2` (`cor:vc_nv`): If `NewView(v+1, D)` satisfies Requirements 1–4 (`vcAllReqsOk`),
    all claims in `D` have `claimView <= v`, every executed claim in `D` at round `rho` matches `mu`
    (by Invariant 6 up to view `v`), and `D` contains an honest witness claim at `(rho, v, mu)`
    (guaranteed by `Corollary 1`), then `selectNewViewReq D rho = some mu`. -/
theorem cor2_vc_newview_preserves_executed (f v rho mu : Nat) (D : List ViewChangeMsg)
    (hReqs : vcAllReqsOk f D = true)
    (hMaxView : ∀ m : ViewChangeMsg, m ∈ D → ∀ c : RoundClaim, c ∈ m.claims →
      c.round = rho → c.claimView ≤ v)
    (hExecInv6 : ∀ m : ViewChangeMsg, m ∈ D → ∀ c : RoundClaim, c ∈ m.claims →
      c.round = rho → c.kind = ClaimKind.executed → c.reqHash = mu)
    (hWitness : ∃ m : ViewChangeMsg, m ∈ D ∧ ∃ c : RoundClaim, c ∈ m.claims ∧
      c.round = rho ∧ c.claimView = v ∧ c.reqHash = mu) :
    selectNewViewReq D rho = some mu := by
  have hReq4 : vcReq4Recon D = true := bool_and_right hReqs
  unfold selectNewViewReq
  let rc := claimsForRound D rho
  let execs := dbListFilter (fun c => isExecutedClaim c.kind) rc
  change (match execs with
    | c :: _ => some c.reqHash
    | [] =>
      match pickHighestViewClaim rc with
      | some best => some best.reqHash
      | none => none) = some mu
  cases hex : execs with
  | cons ce rest =>
    have hmem_f : ce ∈ dbListFilter (fun c => isExecutedClaim c.kind) rc := by
      show ce ∈ execs
      rw [hex]
      exact List.Mem.head rest
    have hpair := (dbListFilter_mem_iff (fun c => isExecutedClaim c.kind) rc ce).mp hmem_f
    have hrc := (claimsForRound_mem_iff D rho ce).mp hpair.1
    have hkind : ce.kind = ClaimKind.executed := by
      cases hk : ce.kind with
      | executed => rfl
      | reconstructed =>
        have hfalse := hpair.2
        rw [hk] at hfalse
        exact False.elim (Bool.noConfusion hfalse)
    match hrc.1 with
    | ⟨me, hme, hce⟩ =>
      exact congrArg some (hExecInv6 me hme ce hce hrc.2 hkind)
  | nil =>
    match hWitness with
    | ⟨mw, hmw, cw, hcw, hcw_r, hcw_v, hcw_req⟩ =>
      have hcw_rc : cw ∈ rc := (claimsForRound_mem_iff D rho cw).mpr ⟨⟨mw, hmw, hcw⟩, hcw_r⟩
      have hnoexec : ∀ c : RoundClaim, c ∈ rc → c.kind = ClaimKind.reconstructed := by
        intro c hc
        cases hk : c.kind with
        | reconstructed => rfl
        | executed =>
          have hmem : c ∈ execs := by
            refine (dbListFilter_mem_iff (fun c => isExecutedClaim c.kind) rc c).mpr ⟨hc, ?_⟩
            rw [hk]; rfl
          rw [hex] at hmem
          cases hmem
      cases hpick : pickHighestViewClaim rc with
      | none =>
        have hrc_nil : rc = [] := pickHighestViewClaim_eq_none_imp_nil rc hpick
        rw [hrc_nil] at hcw_rc
        cases hcw_rc
      | some best =>
        have ⟨hbest_rc, hbest_max⟩ := pickHighestViewClaim_mem_and_max rc best hpick
        have hbest_in := (claimsForRound_mem_iff D rho best).mp hbest_rc
        match hbest_in.1 with
        | ⟨mb, hmb, hcb⟩ =>
          have hle_v : best.claimView ≤ v := hMaxView mb hmb best hcb hbest_in.2
          have hge_v : v ≤ best.claimView := by
            rw [← hcw_v]
            exact hbest_max cw hcw_rc
          have hveq : best.claimView = cw.claimView := by
            rw [hcw_v]
            exact Nat.le_antisymm hle_v hge_v
          have hreq_eq :=
            (vcReq4Recon_sound D hReq4 mb hmb mw hmw best hcb cw hcw
              (hnoexec best hbest_rc) (hnoexec cw hcw_rc)
              (Eq.trans hbest_in.2 hcw_r.symm) hveq).1
          exact congrArg some (Eq.trans hreq_eq hcw_req)

/-! ### 4. Inductive `Theorem 7` (`thm:inv_commit`) Over `ConstellationCore.Protocol.TransSys` -/

/-- `EpochMono` on `dbftTransSys`: views never roll back (`v <= v'`). -/
theorem dbftTransSys_view_mono : Protocol.EpochMono dbftTransSys (fun s => s.view) := by
  intro s s' hstep
  cases hstep with
  | normalExecute _ _ _ _ => exact Nat.le_refl _
  | viewChange _ _ _ _ _ _ => exact Nat.le_succ _

/-- `InvPreserved` for `Invariant 4.9` (`dbftInv6State`) on `dbftTransSys`, proving the
    `viewChange` transition non-circularly from `Corollary 4.12` (`cor2_vc_newview_preserves_executed`). -/
theorem dbftTransSys_inv6_preserved : Protocol.InvPreserved dbftTransSys dbftInv6State := by
  constructor
  · intro s hinit rho r0 hex
    rw [hinit.2.1 rho] at hex
    cases hex
  · intro s s' hinv hstep rho r0 hex
    cases hstep with
    | normalExecute r1 req _ _ =>
      dsimp only at hex ⊢
      split at hex
      · next heq =>
        split
        · exact hex
        · next hne => exact False.elim (hne heq)
      · next hne =>
        split
        · next heq => exact False.elim (hne heq)
        · exact hinv rho r0 hex
    | viewChange f D hReqs hMaxView hExecInv6 hWitness =>
      dsimp only at hex ⊢
      have hsel : selectNewViewReq D rho = some r0 :=
        cor2_vc_newview_preserves_executed f s.view rho r0 D
          hReqs (hMaxView rho) (hExecInv6 rho r0 hex) (hWitness rho r0 hex)
      rw [hsel]

/-- `Theorem 4.13` (`thm:inv_commit`): DispersedBFT maintains `Invariant 4.9` across all reachable states
    and enforces monotone non-rollback views via `ConstellationCore.Protocol.inv_holds_all_reachable`
    and `ConstellationCore.Consensus.commit_mono_no_rollback`, discharging `ViewChangeInvariantSpec`. -/
theorem thm7_inv_commit_preserved :
    ViewChangeInvariantSpec dbftTransSys dbftInv6State (fun s => s.view) :=
  ⟨Protocol.inv_holds_all_reachable dbftTransSys dbftInv6State dbftTransSys_inv6_preserved,
   fun _ _ hr => Consensus.commit_mono_no_rollback dbftTransSys (fun s => s.view)
     dbftTransSys_view_mono hr⟩

/-- Inductive persistence across arbitrary view chains `v <= v'`: once round `rho` is executed
    with request `req` at reachable state `s0`, every reachable future state `s` (at any
    `s.view >= s0.view`) preserves `s.executed rho = some req`, `s.locked rho = some req`
    (proved directly via `cor2_vc_newview_preserves_executed`), and `s0.view ≤ s.view`. -/
theorem thm7_executed_persists_across_views {s0 s : DbftSysState}
    (hreach0 : Protocol.Reachable dbftTransSys s0)
    (hr : Protocol.ReachableFrom dbftTransSys s0 s)
    (rho req : Nat) (h0 : s0.executed rho = some req) :
    s.executed rho = some req ∧ s.locked rho = some req ∧ s0.view ≤ s.view := by
  have hinv0 : dbftInv6State s0 := thm7_inv_commit_preserved.1 s0 hreach0
  induction hr with
  | refl =>
    exact ⟨h0, hinv0 rho req h0, Nat.le_refl s0.view⟩
  | step _ hstep ih =>
    have ⟨hex, hlk, hv⟩ := ih
    cases hstep with
    | normalExecute r1 req1 hMatchExec _ =>
      refine ⟨?_, ?_, hv⟩
      · dsimp only
        split
        · next heq =>
          rw [heq] at hex
          exact congrArg some (hMatchExec req hex).symm
        · exact hex
      · dsimp only
        split
        · next heq =>
          rw [heq] at hex
          exact congrArg some (hMatchExec req hex).symm
        · exact hlk
    | viewChange f D hReqs hMaxView hExecInv6 hWitness =>
      have hsel : selectNewViewReq D rho = some req :=
        cor2_vc_newview_preserves_executed f _ rho req D
          hReqs (hMaxView rho) (hExecInv6 rho req hex) (hWitness rho req hex)
      refine ⟨hex, ?_, Nat.le_trans hv (Nat.le_succ _)⟩
      dsimp only
      rw [hsel]

/-! ### 5. Concrete Sharpness Witnesses (`W6` Dropped Corroboration & `W7` Stale View Choice) -/

/-- W6 (`B06`, `f = 1`): Single malicious replica's uncorroborated `executed(0, 999)` claim is
    rejected by `vcReq2Corr 1` (`false`), hence `vcAllReqsOk 1 w6BadViewChangeSet = false`. -/
theorem w6_dropped_corroboration_rejected :
    vcReq1Payload w6BadViewChangeSet = true ∧
    vcReq2Corr 1 w6BadViewChangeSet = false ∧
    vcAllReqsOk 1 w6BadViewChangeSet = false :=
  ⟨rfl, rfl, rfl⟩

/-- W7 (`B07`, `f = 1`): On valid view-change set `w7MixedViewSet`, clean highest-view selection
    preserves committed request `42` (view 2), whereas buggy lowest-view selection picks stale
    request `10` (view 1), violating `Invariant 6`. -/
theorem w7_stale_view_choice_violates_inv6 :
    vcAllReqsOk 1 w7MixedViewSet = true ∧
    selectNewViewReq w7MixedViewSet 0 = some 42 ∧
    selectNewViewReqBuggyLowest w7MixedViewSet 0 = some 10 ∧
    selectNewViewReq w7MixedViewSet 0 ≠ selectNewViewReqBuggyLowest w7MixedViewSet 0 :=
  ⟨rfl, rfl, rfl, by decide⟩

end DispersedBftCert.Proofs
