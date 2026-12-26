/-
  EmitGoldenVectors — Deterministic Pure-Init Lean 4.37.0 Golden-Vector Generator
  Emits 128 balanced exact-rational & protocol golden vectors across 8 families (16 each) using
  `ConstellationCore.WireJson` (0 CRLF, `db*` helpers, 0 duplicate candidates):
    1. ida_dispersal_bandwidth  (16 vectors: Preliminaries & Ex. 1 IDA ceiling + 3/2 + PBFT ratio)
    2. rs_parity_rotation       (16 vectors: Remark 1 round-robin RS rotation bijection & parity hits)
    3. bft_quorum_intersection  (16 vectors: Theorem 2 / B01 n > 3f vs n = 3f honest overlap)
    4. normal_case_commit_inv   (16 vectors: Theorems 3 & 4 commit invariant + B02 sub-quorum)
    5. checkpoint_dark_recovery (16 vectors: Example 2 & Theorem 5 dark recovery + B03/B04)
    6. view_change_requirements (16 vectors: Def. 2, Reqs. 1-4, Cor. 1-2 selection + B06/B07)
    7. compositional_tcb_bugs   (16 vectors: Anti-Goodhart Dual-TCB & B01-B08 BugCert evaluations)
    8. outward_interval_gate    (16 vectors: Fail-closed outward rational interval gate + B08 mirage)

  CLI: `lake exe emit_golden_vectors --stdout`
-/
import DispersedBftCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.Protocol
open ConstellationCore.WireJson
open ConstellationCore.BugCert
open DispersedBftCert.Core
open DispersedBftCert.Spec
open DispersedBftCert.BugInjection

/-! ### 1. Deterministic JSON Helpers Over `ConstellationCore.WireJson` -/

private def dbReduceRat (q : RatQ) : RatQ :=
  if q.num == 0 then RatQ.zero
  else
    let g := Nat.gcd q.num.natAbs q.den
    if g == 0 then q
    else
      let d' := Nat.div q.den g
      if h : 0 < d' then ⟨q.num / (g : Int), d', h⟩ else q

private def dbJRat (q : RatQ) : String :=
  let r := dbReduceRat q
  jArr [jInt r.num, jNat r.den]

private def dbJOptNat : Option Nat → String
  | none => "null"
  | some v => jNat v

private def dbGateStr : DbftGateVerdict → String
  | DbftGateVerdict.certifiedValid => "CERTIFIED_VALID"
  | DbftGateVerdict.certifiedInvalid => "CERTIFIED_INVALID"
  | DbftGateVerdict.unresolvedNumerical => "UNRESOLVED_NUMERICAL"

private def dbMaskCount (bits : List Nat) : Nat :=
  bits.foldl (fun acc b => acc + (if b == 0 then 0 else 1)) 0

private def dbAnd2Count : List Nat → List Nat → Nat
  | a :: as, b :: bs => (if a != 0 && b != 0 then 1 else 0) + dbAnd2Count as bs
  | _, _ => 0

private def dbAndNotCount : List Nat → List Nat → Nat
  | a :: as, b :: bs => (if a != 0 && b == 0 then 1 else 0) + dbAndNotCount as bs
  | _, _ => 0

private def dbAnd3Count : List Nat → List Nat → List Nat → Nat
  | a :: as, b :: bs, c :: cs =>
    (if a != 0 && b != 0 && c != 0 then 1 else 0) + dbAnd3Count as bs cs
  | _, _, _ => 0

/-! ### 2. Family 1: `ida_dispersal_bandwidth` (16 vectors) -/

private def emitIda (vid : String) (n f sz : Nat) : String :=
  let cfg : IdaConfig := ⟨n, f, sz⟩
  let p := idaP cfg
  let q := idaQ cfg
  let sBytes := idaSliceBytes cfg
  let tot := idaTotalBytes cfg
  let pbft := pbftPrimaryEgress cfg
  let res := bftResilientBool n f
  let ceilOk := decide (2 * q * tot ≤ 3 * q * sz + 2 * p * (q - 1))
  let lePbft := decide (tot ≤ pbft)
  let ratioPair :=
    if h : 0 < q then dbJRat ⟨(p : Int), q, h⟩ else dbJRat RatQ.zero
  jObj [
    jField "id" (jStr vid),
    jField "family" (jStr "ida_dispersal_bandwidth"),
    jField "kind" (jStr "ida_bandwidth"),
    jField "n" (jNat n),
    jField "f" (jNat f),
    jField "sz" (jNat sz),
    jField "bft_resilient" (boolJson res),
    jField "p" (jNat p),
    jField "q" (jNat q),
    jField "slice_bytes" (jNat sBytes),
    jField "total_bytes" (jNat tot),
    jField "pbft_egress" (jNat pbft),
    jField "ceiling_bound_ok" (boolJson ceilOk),
    jField "egress_le_pbft" (boolJson lePbft),
    jField "bandwidth_factor" ratioPair
  ]

private def fam1Ida : List String :=
  [ emitIda "v001" 4 1 128000
  , emitIda "v002" 4 1 128001
  , emitIda "v003" 7 2 128000
  , emitIda "v004" 7 2 1003
  , emitIda "v005" 10 3 60000
  , emitIda "v006" 13 4 128000
  , emitIda "v007" 19 6 128000
  , emitIda "v008" 25 8 128000
  , emitIda "v009" 31 10 128000
  , emitIda "v010" 37 12 128000
  , emitIda "v011" 43 14 128000
  , emitIda "v012" 43 14 128005
  , emitIda "v013" 43 14 0
  , emitIda "v014" 6 2 128000
  , emitIda "v015" 9 3 10000
  , emitIda "v016" 16 5 256000 ]

/-! ### 3. Family 2: `rs_parity_rotation` (16 vectors) -/

private def emitRsRot (vid : String) (n f bIdx r : Nat) : String :=
  let m := n - 1
  if h : bIdx < m then
    let i : Fin m := ⟨bIdx, h⟩
    let stepPos := (rsRotateStep m i).val
    let invStepPos := (rsRotateInv m (rsRotateStep m i)).val
    let rotPos := (rsRotateIter m r i).val
    let periodPos := (rsRotateIter m m i).val
    let hits := countParityHitsInWindow n f m i m
    jObj [
      jField "id" (jStr vid),
      jField "family" (jStr "rs_parity_rotation"),
      jField "kind" (jStr "rs_rotation"),
      jField "n" (jNat n),
      jField "f" (jNat f),
      jField "m" (jNat m),
      jField "backup_idx" (jNat bIdx),
      jField "round_r" (jNat r),
      jField "step_pos" (jNat stepPos),
      jField "inv_of_step_pos" (jNat invStepPos),
      jField "rotated_pos" (jNat rotPos),
      jField "full_period_pos" (jNat periodPos),
      jField "is_systematic_init" (boolJson (isSystematicPos n f bIdx)),
      jField "is_parity_init" (boolJson (isParityPos n f bIdx)),
      jField "is_parity_rot" (boolJson (isParityPos n f rotPos)),
      jField "parity_hits_in_window" (jNat hits)
    ]
  else
    jObj [jField "id" (jStr vid), jField "family" (jStr "rs_parity_rotation"), jField "kind" (jStr "rs_rotation")]

private def fam2RsRot : List String :=
  [ emitRsRot "v017" 4 1 0 0
  , emitRsRot "v018" 4 1 0 1
  , emitRsRot "v019" 4 1 0 2
  , emitRsRot "v020" 4 1 1 2
  , emitRsRot "v021" 4 1 2 1
  , emitRsRot "v022" 7 2 0 1
  , emitRsRot "v023" 7 2 0 2
  , emitRsRot "v024" 7 2 3 4
  , emitRsRot "v025" 7 2 5 3
  , emitRsRot "v026" 10 3 0 1
  , emitRsRot "v027" 10 3 4 5
  , emitRsRot "v028" 13 4 0 1
  , emitRsRot "v029" 13 4 7 4
  , emitRsRot "v030" 19 6 10 11
  , emitRsRot "v031" 43 14 0 1
  , emitRsRot "v032" 43 14 27 28 ]

/-! ### 4. Family 3: `bft_quorum_intersection` (16 vectors) -/

private def emitQuorum (vid : String) (n f : Nat) (hBits s1Bits s2Bits : List Nat) : String :=
  let hCnt := dbMaskCount hBits
  let s1Cnt := dbMaskCount s1Bits
  let s2Cnt := dbMaskCount s2Bits
  let hInter := dbAnd3Count hBits s1Bits s2Bits
  let res := bftResilientBool n f
  let minGuar := if 3 * f < n then n - 3 * f else 0
  let hasWit := decide (0 < hInter)
  jObj [
    jField "id" (jStr vid),
    jField "family" (jStr "bft_quorum_intersection"),
    jField "kind" (jStr "bft_quorum"),
    jField "n" (jNat n),
    jField "f" (jNat f),
    jField "honest_bits" (natListJson hBits),
    jField "s1_bits" (natListJson s1Bits),
    jField "s2_bits" (natListJson s2Bits),
    jField "honest_count" (jNat hCnt),
    jField "s1_count" (jNat s1Cnt),
    jField "s2_count" (jNat s2Cnt),
    jField "honest_inter_count" (jNat hInter),
    jField "bft_resilient" (boolJson res),
    jField "min_guaranteed_overlap" (jNat minGuar),
    jField "has_honest_witness" (boolJson hasWit)
  ]

private def fam3Quorum : List String :=
  [ emitQuorum "v033" 4 1 [0,1,1,1] [1,1,1,0] [1,0,1,1]
  , emitQuorum "v034" 4 1 [1,1,1,0] [1,1,0,1] [0,1,1,1]
  , emitQuorum "v035" 4 1 [1,1,1,1] [1,1,1,0] [0,1,1,1]
  , emitQuorum "v036" 6 2 [0,0,1,1,1,1] [1,1,1,1,0,0] [1,1,0,0,1,1]
  , emitQuorum "v037" 6 2 [0,0,1,1,1,1] [1,1,1,0,1,0] [1,1,0,1,0,1]
  , emitQuorum "v038" 7 2 [0,0,1,1,1,1,1] [1,1,1,1,1,0,0] [1,1,0,0,1,1,1]
  , emitQuorum "v039" 7 2 [1,0,1,0,1,1,1] [1,1,1,1,1,0,0] [0,1,0,1,1,1,1]
  , emitQuorum "v040" 7 2 [1,1,1,1,1,1,1] [1,1,1,1,1,0,0] [0,0,1,1,1,1,1]
  , emitQuorum "v041" 8 2 [0,0,1,1,1,1,1,1] [1,1,1,1,1,1,0,0] [1,1,0,0,1,1,1,1]
  , emitQuorum "v042" 9 3 [0,0,0,1,1,1,1,1,1] [1,1,1,1,1,1,0,0,0] [1,1,1,0,0,0,1,1,1]
  , emitQuorum "v043" 10 3 [0,0,0,1,1,1,1,1,1,1] [1,1,1,1,1,1,1,0,0,0] [1,1,1,0,0,0,1,1,1,1]
  , emitQuorum "v044" 10 3 [1,1,1,1,1,1,1,0,0,0] [1,1,1,1,0,0,0,1,1,1] [0,0,0,1,1,1,1,1,1,1]
  , emitQuorum "v045" 5 1 [0,1,1,1,1] [1,1,1,1,0] [1,0,1,1,1]
  , emitQuorum "v046" 3 1 [0,1,1] [1,1,0] [1,0,1]
  , emitQuorum "v047" 11 3 [0,0,0,1,1,1,1,1,1,1,1] [1,1,1,1,1,1,1,1,0,0,0] [1,1,1,0,0,0,1,1,1,1,1]
  , emitQuorum "v048" 13 4 [0,0,0,0,1,1,1,1,1,1,1,1,1] [1,1,1,1,1,1,1,1,1,0,0,0,0] [1,1,1,1,0,0,0,0,1,1,1,1,1] ]

/-! ### 5. Family 4: `normal_case_commit_inv` (16 vectors) -/

private def emitCommitInv (vid : String) (n f : Nat) (hBits tBits sBits : List Nat) : String :=
  let hKnow := dbAnd2Count hBits tBits
  let probeOverlap := dbAnd3Count hBits tBits sBits
  let tCnt := dbMaskCount tBits
  let sCnt := dbMaskCount sBits
  let commitQOk := decide (n - f ≤ tCnt)
  let sQOk := decide (n - f ≤ sCnt)
  let thm4WitOk := decide (0 < probeOverlap) && decide (n - 2 * f ≤ hKnow) && decide (f + 1 ≤ hKnow)
  jObj [
    jField "id" (jStr vid),
    jField "family" (jStr "normal_case_commit_inv"),
    jField "kind" (jStr "commit_inv"),
    jField "n" (jNat n),
    jField "f" (jNat f),
    jField "honest_bits" (natListJson hBits),
    jField "commit_bits" (natListJson tBits),
    jField "probe_bits" (natListJson sBits),
    jField "total_slices_good" (jNat (honestTotalSlices n f)),
    jField "other_commits_good" (jNat (honestOtherCommits n f)),
    jField "honest_know_count" (jNat hKnow),
    jField "probe_honest_overlap" (jNat probeOverlap),
    jField "commit_quorum_ok" (boolJson commitQOk),
    jField "probe_quorum_ok" (boolJson sQOk),
    jField "thm4_witness_ok" (boolJson thm4WitOk)
  ]

private def fam4CommitInv : List String :=
  [ emitCommitInv "v049" 4 1 [0,1,1,1] [1,1,1,0] [1,0,1,1]
  , emitCommitInv "v050" 4 1 [0,1,1,1] [1,1,0,0] [1,0,1,1]
  , emitCommitInv "v051" 4 1 [0,1,1,1] [0,1,1,1] [1,1,0,1]
  , emitCommitInv "v052" 5 1 [0,1,1,1,1] [1,1,1,1,0] [1,0,1,1,1]
  , emitCommitInv "v053" 7 2 [0,0,1,1,1,1,1] [1,1,1,1,1,0,0] [1,1,0,0,1,1,1]
  , emitCommitInv "v054" 7 2 [0,0,1,1,1,1,1] [1,1,1,1,0,0,0] [1,1,0,0,1,1,1]
  , emitCommitInv "v055" 7 2 [0,0,1,1,1,1,1] [0,0,1,1,1,1,1] [1,1,1,1,1,0,0]
  , emitCommitInv "v056" 8 2 [0,0,1,1,1,1,1,1] [1,1,1,1,1,1,0,0] [1,1,0,0,1,1,1,1]
  , emitCommitInv "v057" 10 3 [0,0,0,1,1,1,1,1,1,1] [1,1,1,1,1,1,1,0,0,0] [1,1,1,0,0,0,1,1,1,1]
  , emitCommitInv "v058" 10 3 [0,0,0,1,1,1,1,1,1,1] [1,1,1,1,1,1,0,0,0,0] [1,1,1,0,0,0,1,1,1,1]
  , emitCommitInv "v059" 10 3 [0,0,0,1,1,1,1,1,1,1] [0,0,0,1,1,1,1,1,1,1] [1,1,1,1,1,1,1,0,0,0]
  , emitCommitInv "v060" 13 4 [0,0,0,0,1,1,1,1,1,1,1,1,1] [1,1,1,1,1,1,1,1,1,0,0,0,0] [1,1,1,1,0,0,0,0,1,1,1,1,1]
  , emitCommitInv "v061" 13 4 [0,0,0,0,1,1,1,1,1,1,1,1,1] [1,1,1,1,1,1,1,1,0,0,0,0,0] [1,1,1,1,0,0,0,0,1,1,1,1,1]
  , emitCommitInv "v062" 6 2 [0,0,1,1,1,1] [1,1,1,1,0,0] [1,1,0,0,1,1]
  , emitCommitInv "v063" 11 3 [0,0,0,1,1,1,1,1,1,1,1] [1,1,1,1,1,1,1,1,0,0,0] [1,1,1,0,0,0,1,1,1,1,1]
  , emitCommitInv "v064" 4 1 [1,1,1,1] [1,1,1,0] [0,1,1,1] ]

/-! ### 6. Family 5: `checkpoint_dark_recovery` (16 vectors) -/

private def emitCheckpoint (vid : String) (n f : Nat) (hBits dBits cpBits : List Nat) : String :=
  let darkCnt := dbMaskCount dBits
  let nonDarkH := dbAndNotCount hBits dBits
  let cpCnt := dbMaskCount cpBits
  let cpH := dbAnd2Count hBits cpBits
  let cliConfirm := decide (clientConfirmThreshold f ≤ nonDarkH)
  let cpQOk := checkFPlusOneQuorum f cpCnt
  let hasHonestCp := decide (0 < cpH)
  jObj [
    jField "id" (jStr vid),
    jField "family" (jStr "checkpoint_dark_recovery"),
    jField "kind" (jStr "checkpoint_dark"),
    jField "n" (jNat n),
    jField "f" (jNat f),
    jField "honest_bits" (natListJson hBits),
    jField "dark_bits" (natListJson dBits),
    jField "cp_bits" (natListJson cpBits),
    jField "dark_count" (jNat darkCnt),
    jField "non_dark_honest_count" (jNat nonDarkH),
    jField "cp_count" (jNat cpCnt),
    jField "cp_honest_count" (jNat cpH),
    jField "client_can_confirm" (boolJson cliConfirm),
    jField "cp_quorum_ok" (boolJson cpQOk),
    jField "has_honest_cp" (boolJson hasHonestCp)
  ]

private def fam5Checkpoint : List String :=
  [ emitCheckpoint "v065" 4 1 [0,1,1,1] [0,0,0,1] [0,1,1,0]
  , emitCheckpoint "v066" 4 1 [0,1,1,1] [0,0,0,1] [1,1,0,0]
  , emitCheckpoint "v067" 4 1 [0,1,1,1] [0,0,0,1] [1,0,0,0]
  , emitCheckpoint "v068" 4 1 [0,1,1,1] [0,0,1,1] [1,0,0,0]
  , emitCheckpoint "v069" 7 2 [0,0,1,1,1,1,1] [0,0,0,0,0,1,1] [0,0,1,1,1,0,0]
  , emitCheckpoint "v070" 7 2 [0,0,1,1,1,1,1] [0,0,0,0,0,1,1] [1,1,1,0,0,0,0]
  , emitCheckpoint "v071" 7 2 [0,0,1,1,1,1,1] [0,0,0,0,0,1,1] [1,1,0,0,0,0,0]
  , emitCheckpoint "v072" 7 2 [0,0,1,1,1,1,1] [0,0,0,0,1,1,1] [1,1,0,0,0,0,0]
  , emitCheckpoint "v073" 10 3 [0,0,0,1,1,1,1,1,1,1] [0,0,0,0,0,0,0,1,1,1] [0,0,0,1,1,1,1,0,0,0]
  , emitCheckpoint "v074" 10 3 [0,0,0,1,1,1,1,1,1,1] [0,0,0,0,0,0,0,1,1,1] [1,1,1,1,0,0,0,0,0,0]
  , emitCheckpoint "v075" 10 3 [0,0,0,1,1,1,1,1,1,1] [0,0,0,0,0,0,0,1,1,1] [1,1,1,0,0,0,0,0,0,0]
  , emitCheckpoint "v076" 13 4 [0,0,0,0,1,1,1,1,1,1,1,1,1] [0,0,0,0,0,0,0,0,0,1,1,1,1] [0,0,0,0,1,1,1,1,1,0,0,0,0]
  , emitCheckpoint "v077" 13 4 [0,0,0,0,1,1,1,1,1,1,1,1,1] [0,0,0,0,0,0,0,0,0,1,1,1,1] [1,1,1,1,1,0,0,0,0,0,0,0,0]
  , emitCheckpoint "v078" 13 4 [0,0,0,0,1,1,1,1,1,1,1,1,1] [0,0,0,0,0,0,0,0,0,1,1,1,1] [1,1,1,1,0,0,0,0,0,0,0,0,0]
  , emitCheckpoint "v079" 5 1 [0,1,1,1,1] [0,0,0,0,1] [1,1,0,0,0]
  , emitCheckpoint "v080" 4 1 [1,1,1,1] [0,0,0,0] [0,1,1,0] ]

/-! ### 7. Family 6: `view_change_requirements` (16 vectors) -/

private def jClaim (c : RoundClaim) : String :=
  jObj [
    jField "kind" (jStr (match c.kind with | .executed => "executed" | .reconstructed => "reconstructed")),
    jField "round" (jNat c.round),
    jField "claim_view" (jNat c.claimView),
    jField "req_hash" (jNat c.reqHash),
    jField "prop_hash" (jNat c.propHash)
  ]

private def jVcMsg (m : ViewChangeMsg) : String :=
  jObj [
    jField "sender" (jNat m.sender),
    jField "target_view" (jNat m.targetView),
    jField "payload_known" (boolJson m.payloadKnown),
    jField "claims" (jArr (m.claims.map jClaim))
  ]

private def emitVc (vid : String) (f rho : Nat) (D : List ViewChangeMsg) : String :=
  jObj [
    jField "id" (jStr vid),
    jField "family" (jStr "view_change_requirements"),
    jField "kind" (jStr "view_change"),
    jField "f" (jNat f),
    jField "round" (jNat rho),
    jField "msgs" (jArr (D.map jVcMsg)),
    jField "req1_payload" (boolJson (vcReq1Payload D)),
    jField "req2_corr" (boolJson (vcReq2Corr f D)),
    jField "req3_noover" (boolJson (vcReq3NoOver D)),
    jField "req4_recon" (boolJson (vcReq4Recon D)),
    jField "all_reqs_ok" (boolJson (vcAllReqsOk f D)),
    jField "clean_selected" (dbJOptNat (selectNewViewReq D rho)),
    jField "buggy_lowest_selected" (dbJOptNat (selectNewViewReqBuggyLowest D rho))
  ]

private def vcMsgExec (s tv r cv req p : Nat) (pk : Bool := true) : ViewChangeMsg :=
  { sender := s, targetView := tv, payloadKnown := pk,
    claims := [{ kind := .executed, round := r, claimView := cv, reqHash := req, propHash := p }] }

private def vcMsgRecon (s tv r cv req p : Nat) (pk : Bool := true) : ViewChangeMsg :=
  { sender := s, targetView := tv, payloadKnown := pk,
    claims := [{ kind := .reconstructed, round := r, claimView := cv, reqHash := req, propHash := p }] }

private def fam6Vc : List String :=
  [ emitVc "v081" 1 0 w6BadViewChangeSet
  , emitVc "v082" 1 0 w7MixedViewSet
  , emitVc "v083" 1 0 [vcMsgExec 1 2 0 1 42 42, vcMsgRecon 2 2 0 1 42 42, vcMsgRecon 3 2 0 1 42 42]
  , emitVc "v084" 1 0 [vcMsgExec 1 2 0 1 42 42 false, vcMsgRecon 2 2 0 1 42 42, vcMsgRecon 3 2 0 1 42 42]
  , emitVc "v085" 1 0 [vcMsgExec 1 2 0 1 42 42, vcMsgExec 2 2 0 1 99 99, vcMsgRecon 3 2 0 1 42 42]
  , emitVc "v086" 1 0 [vcMsgRecon 1 2 0 1 42 100, vcMsgRecon 2 2 0 1 42 200, vcMsgRecon 3 2 0 1 42 100]
  , emitVc "v087" 1 0 [vcMsgRecon 1 2 0 1 42 100, vcMsgRecon 2 2 0 1 99 100, vcMsgRecon 3 2 0 1 42 100]
  , emitVc "v088" 2 0 [vcMsgExec 1 3 0 2 77 77, vcMsgRecon 2 3 0 2 77 77, vcMsgRecon 3 3 0 2 77 77, vcMsgRecon 4 3 0 1 11 11]
  , emitVc "v089" 2 0 [vcMsgExec 1 3 0 2 77 77, vcMsgRecon 2 3 0 2 77 77, vcMsgRecon 3 3 0 1 11 11, vcMsgRecon 4 3 0 1 11 11]
  , emitVc "v090" 1 1 [vcMsgRecon 1 4 1 1 5 5, vcMsgRecon 2 4 1 3 88 88, vcMsgRecon 3 4 1 2 22 22]
  , emitVc "v091" 1 1 [vcMsgRecon 1 4 1 3 88 88, vcMsgRecon 2 4 1 1 5 5, vcMsgRecon 3 4 1 2 22 22]
  , emitVc "v092" 1 0 [vcMsgExec 1 5 0 4 123 123, vcMsgExec 2 5 0 4 123 123, vcMsgRecon 3 5 0 2 55 55]
  , emitVc "v093" 1 2 [vcMsgRecon 1 2 0 1 42 42, vcMsgRecon 2 2 0 1 42 42]
  , emitVc "v094" 2 0 [vcMsgRecon 1 5 0 4 500 500, vcMsgRecon 2 5 0 4 500 500, vcMsgRecon 3 5 0 3 400 400, vcMsgRecon 4 5 0 2 300 300, vcMsgRecon 5 5 0 1 200 200]
  , emitVc "v095" 1 0 [{ sender := 1, targetView := 2, payloadKnown := true, claims := [] }, vcMsgRecon 2 2 0 1 64 64, vcMsgRecon 3 2 0 1 64 64]
  , emitVc "v096" 1 0 [vcMsgExec 1 3 0 2 10 10, vcMsgExec 2 3 0 2 10 10, vcMsgExec 3 3 0 2 10 10] ]

/-! ### 8. Family 7: `compositional_tcb_and_bugs` (16 vectors) -/

private def evalBugSlot (slot : Nat) : Bool × Bool :=
  match slot with
  | 1 => (B01.b01CleanSafe B01.wB01, B01.b01BuggySafe B01.wB01)
  | 2 => (B02.b02CleanSafe B02.wB02, B02.b02BuggySafe B02.wB02)
  | 3 => (B03.b03CleanSafe B03.wB03, B03.b03BuggySafe B03.wB03)
  | 4 => (B04.b04CleanSafe B04.wB04, B04.b04BuggySafe B04.wB04)
  | 5 => (B05.b05CleanSafe B05.wB05, B05.b05BuggySafe B05.wB05)
  | 6 => (B06.b06CleanSafe B06.wB06, B06.b06BuggySafe B06.wB06)
  | 7 => (B07.b07CleanSafe B07.wB07, B07.b07BuggySafe B07.wB07)
  | _ => (B08.b08CleanSafe B08.wB08, B08.b08BuggySafe B08.wB08)

private def emitTcbBug (vid : String) (tier1 owned vendor bugSlot : Nat) : String :=
  let exOk := decide (tier1 * 100 ≤ 5 * owned)
  let incOk := decide (tier1 * 100 ≤ 5 * (owned + vendor))
  let gaming := incOk && (!exOk)
  let (cOk, bOk) := evalBugSlot bugSlot
  jObj [
    jField "id" (jStr vid),
    jField "family" (jStr "compositional_tcb_and_bugs"),
    jField "kind" (jStr "tcb_and_bug"),
    jField "tier1_loc" (jNat tier1),
    jField "owned_loc" (jNat owned),
    jField "vendor_loc" (jNat vendor),
    jField "ex_vendor_ok" (boolJson exOk),
    jField "inclusive_ok" (boolJson incOk),
    jField "gaming_detected" (boolJson gaming),
    jField "bug_slot" (jNat bugSlot),
    jField "bug_clean_ok" (boolJson cOk),
    jField "bug_buggy_ok" (boolJson bOk)
  ]

private def fam7TcbBugs : List String :=
  [ emitTcbBug "v097" 55 5000 5100 1
  , emitTcbBug "v098" 200 1000 6392 2
  , emitTcbBug "v099" 50 1000 6392 3
  , emitTcbBug "v100" 51 1000 6392 4
  , emitTcbBug "v101" 250 5000 5100 5
  , emitTcbBug "v102" 251 5000 5100 6
  , emitTcbBug "v103" 60 6000 5100 7
  , emitTcbBug "v104" 500 2000 6392 8
  , emitTcbBug "v105" 40 4000 5100 1
  , emitTcbBug "v106" 300 4000 5100 2
  , emitTcbBug "v107" 100 2000 0 3
  , emitTcbBug "v108" 101 2000 0 4
  , emitTcbBug "v109" 1 20 6392 5
  , emitTcbBug "v110" 2 20 6392 6
  , emitTcbBug "v111" 48 5500 5100 7
  , emitTcbBug "v112" 450 5000 5100 8 ]

/-! ### 9. Family 8: `outward_interval_gate` (16 vectors) -/

private def dbMkQ (num : Int) (den : Nat) : RatQ :=
  if h : 0 < den then ⟨num, den, h⟩ else RatQ.ofInt num

private def emitGate (vid : String) (lLo lHi rLo rHi : RatQ) : String :=
  let v := dbftOutwardLeGate lLo lHi rLo rHi
  jObj [
    jField "id" (jStr vid),
    jField "family" (jStr "outward_interval_gate"),
    jField "kind" (jStr "outward_gate"),
    jField "lhs_lo" (dbJRat lLo),
    jField "lhs_hi" (dbJRat lHi),
    jField "rhs_lo" (dbJRat rLo),
    jField "rhs_hi" (dbJRat rHi),
    jField "verdict" (jStr (dbGateStr v))
  ]

private def fam8Gate : List String :=
  [ emitGate "v113" w8OutwardLo w8OutwardHi w8TargetCap w8TargetCap
  , emitGate "v114" (dbMkQ 4199 2800) (dbMkQ 4200 2800) (dbMkQ 3 2) (dbMkQ 3 2)
  , emitGate "v115" (dbMkQ 59 40) (dbMkQ 60 40) (dbMkQ 3 2) (dbMkQ 3 2)
  , emitGate "v116" (dbMkQ 5 3) (dbMkQ 5 3) (dbMkQ 3 2) (dbMkQ 3 2)
  , emitGate "v117" (dbMkQ 301 200) (dbMkQ 302 200) (dbMkQ 3 2) (dbMkQ 3 2)
  , emitGate "v118" (dbMkQ 299 200) (dbMkQ 301 200) (dbMkQ 3 2) (dbMkQ 3 2)
  , emitGate "v119" (dbMkQ 149 100) (dbMkQ 150 100) (dbMkQ 3 2) (dbMkQ 3 2)
  , emitGate "v120" (dbMkQ 1500001 1000000) (dbMkQ 1500002 1000000) (dbMkQ 3 2) (dbMkQ 3 2)
  , emitGate "v121" (dbMkQ 1499999 1000000) (dbMkQ 1500001 1000000) (dbMkQ 3 2) (dbMkQ 3 2)
  , emitGate "v122" (dbMkQ 6 4) (dbMkQ 6 4) (dbMkQ 3 2) (dbMkQ 3 2)
  , emitGate "v123" (dbMkQ 12 9) (dbMkQ 13 9) (dbMkQ 3 2) (dbMkQ 3 2)
  , emitGate "v124" (dbMkQ 14 9) (dbMkQ 15 9) (dbMkQ 3 2) (dbMkQ 3 2)
  , emitGate "v125" (dbMkQ 13 9) (dbMkQ 14 9) (dbMkQ 3 2) (dbMkQ 3 2)
  , emitGate "v126" (dbMkQ 2 1) (dbMkQ 2 1) (dbMkQ 3 2) (dbMkQ 3 2)
  , emitGate "v127" (dbMkQ 100 100) (dbMkQ 125 100) (dbMkQ 140 100) (dbMkQ 150 100)
  , emitGate "v128" (dbMkQ 145 100) (dbMkQ 155 100) (dbMkQ 148 100) (dbMkQ 152 100) ]

private def allVectors : List String :=
  fam1Ida ++ fam2RsRot ++ fam3Quorum ++ fam4CommitInv ++
  fam5Checkpoint ++ fam6Vc ++ fam7TcbBugs ++ fam8Gate

private def renderGoldenJson : String :=
  "{\n" ++
  "  \"schema_version\": \"dispersedbftcert.golden_vectors.v1\",\n" ++
  "  \"paper_arxiv\": \"2611.24833\",\n" ++
  "  \"total_vectors\": " ++ jNat allVectors.length ++ ",\n" ++
  "  \"vectors\": [\n" ++
  String.intercalate ",\n" (allVectors.map (fun s => "    " ++ s)) ++
  "\n  ]\n}\n"

def main (args : List String) : IO Unit := do
  let _ := args
  IO.print renderGoldenJson
