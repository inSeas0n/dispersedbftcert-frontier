/-
  DispersedBftCert.Spec.ViewChangeRecovery — Pillar 4 Model (Failure Sync, Def. 2, Reqs. 1-4,
  Corollaries 1-2, Invariant 6, Theorem 7 `thm:inv_commit`)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
  Consumes ConstellationCore.{Protocol, Consensus, CertComb}.
-/
import Vendor.ConstellationCoreSingle
import DispersedBftCert.Spec.SecuritySpec
import DispersedBftCert.Core

namespace DispersedBftCert.Spec

open ConstellationCore
open ConstellationCore.Protocol
open ConstellationCore.Consensus
open ConstellationCore.CertComb
open DispersedBftCert.Core

/-! ### 1. Failure Amplification & Synchronization Thresholds (`Sec. 3.3.2`) -/

/-- Indirect failure-detection amplification threshold (`f + 1` distinct `Failure` messages). -/
def failureAmplifyThreshold (f : Nat) : Nat := f + 1

/-- Failure synchronization threshold (`n - f` distinct `Failure` messages). -/
def failureSyncThreshold (n f : Nat) : Nat := n - f

/-! ### 2. `Definition 2`: Replica State Summary `(S(r, v), T(r, v))` & Requirements 1–4 -/

/-- Claim tag in a DispersedBFT state summary `S(r, v)` (`Definition 2`). -/
inductive ClaimKind where
  | executed
  | reconstructed
deriving DecidableEq, Repr

/-- Single round claim inside a replica's state summary `S(r, v)`. -/
structure RoundClaim where
  kind : ClaimKind
  round : Nat
  claimView : Nat
  reqHash : Nat
  propHash : Nat
deriving DecidableEq, Repr

/-- A `ViewChange(v+1, S(r, v))` message from replica `sender` carrying its state summary. -/
structure ViewChangeMsg where
  sender : Nat
  targetView : Nat
  claims : List RoundClaim
  payloadKnown : Bool
deriving DecidableEq, Repr

/-- Pure structural list existence predicate (0 `Classical.choice` / `Quot.sound`). -/
def dbListAny {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => p x || dbListAny p xs

/-- Pure structural list filter (0 `Classical.choice` / `Quot.sound`). -/
def dbListFilter {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if p x then x :: dbListFilter p xs else dbListFilter p xs

/-- Pure structural list concat-map of claims across `ViewChangeMsg`s. -/
def dbFlattenClaims : List ViewChangeMsg → List RoundClaim
  | [] => []
  | m :: ms => m.claims ++ dbFlattenClaims ms

/-- Pure structural `ClaimKind` equality (`0` choice). -/
def isExecutedClaim : ClaimKind → Bool
  | .executed => true
  | .reconstructed => false

/-- Whether message `msg` claims to have executed or reconstructed `reqHash` at round `rho`. -/
def msgSupportsReq (msg : ViewChangeMsg) (rho reqHash : Nat) : Bool :=
  dbListAny (fun c => decide (c.round = rho) && decide (c.reqHash = reqHash)) msg.claims

/-- Count how many messages in `D` from senders distinct from `senderId` corroborate `(rho, reqHash)`. -/
def countCorroborators (D : List ViewChangeMsg) (senderId rho reqHash : Nat) : Nat :=
  (dbListFilter (fun m => decide (m.sender ≠ senderId) && msgSupportsReq m rho reqHash) D).length

/-- Requirement 1 (`req:payload`): primary can derive `T(r', v)` for every summary in `D`. -/
def vcReq1Payload (D : List ViewChangeMsg) : Bool :=
  checkAll (fun m => m.payloadKnown) D

/-- Requirement 2 (`req:corr`): every `executed(rho, m)` claim is corroborated by at least `f`
    other `ViewChange` messages in `D` claiming `executed` or `reconstructed` for the same request. -/
def vcReq2Corr (f : Nat) (D : List ViewChangeMsg) : Bool :=
  checkAll (fun m =>
    checkAll (fun c =>
      match c.kind with
      | .executed => decide (f ≤ countCorroborators D m.sender c.round c.reqHash)
      | .reconstructed => true
    ) m.claims
  ) D

/-- Requirement 3 (`req:noover`): all `executed(rho, m)` claims for round `rho` agree on `reqHash`. -/
def vcReq3NoOver (D : List ViewChangeMsg) : Bool :=
  checkAllPairs (fun m1 m2 =>
    checkAll (fun c1 =>
      checkAll (fun c2 =>
        match c1.kind with
        | .executed =>
          match c2.kind with
          | .executed =>
            if decide (c1.round = c2.round) then decide (c1.reqHash = c2.reqHash) else true
          | .reconstructed => true
        | .reconstructed => true
      ) m2.claims
    ) m1.claims
  ) D

/-- Requirement 4 (`req:recon`): all `reconstructed(rho, m1)` and `reconstructed(rho, m2)` claims
    for the same `(rho, claimView)` agree on `(reqHash, propHash)`. -/
def vcReq4Recon (D : List ViewChangeMsg) : Bool :=
  checkAllPairs (fun m1 m2 =>
    checkAll (fun c1 =>
      checkAll (fun c2 =>
        match c1.kind with
        | .reconstructed =>
          match c2.kind with
          | .reconstructed =>
            if decide (c1.round = c2.round) && decide (c1.claimView = c2.claimView) then
              decide (c1.reqHash = c2.reqHash) && decide (c1.propHash = c2.propHash)
            else true
          | .executed => true
        | .executed => true
      ) m2.claims
    ) m1.claims
  ) D

/-- Pure structural sender-membership check (0 `Classical.choice` / `Quot.sound`). -/
def dbSenderIn (sid : Nat) : List ViewChangeMsg → Bool
  | [] => false
  | m :: ms => decide (m.sender = sid) || dbSenderIn sid ms

/-- Distinct-sender invariant matching `arXiv:2611.24833` (`n - f` distinct replicas in `D`). -/
def dbDistinctSenders : List ViewChangeMsg → Bool
  | [] => true
  | m :: ms => !(dbSenderIn m.sender ms) && dbDistinctSenders ms

/-- Executable conjunction of distinct senders and DispersedBFT View-Change Requirements `R.i`–`R.iv`. -/
def vcAllReqsOk (f : Nat) (D : List ViewChangeMsg) : Bool :=
  dbDistinctSenders D && vcReq1Payload D && vcReq2Corr f D && vcReq3NoOver D && vcReq4Recon D

/-- Flatten all claims for round `rho` across a `NewView` summary set `D`. -/
def claimsForRound (D : List ViewChangeMsg) (rho : Nat) : List RoundClaim :=
  dbListFilter (fun c => decide (c.round = rho)) (dbFlattenClaims D)

/-- Find the highest-view claim among a list of round claims (tie-breaking on first seen). -/
def pickHighestViewClaim : List RoundClaim → Option RoundClaim
  | [] => none
  | c :: cs =>
    match pickHighestViewClaim cs with
    | none => some c
    | some best => if best.claimView < c.claimView then some c else some best

/-- Clean `NewView(v+1, D)` round-selection rule (`Sec. 3.3.2` Steps 3-4):
    if any `executed` claim exists for `rho`, install it; else install the highest-view `reconstructed` claim. -/
def selectNewViewReq (D : List ViewChangeMsg) (rho : Nat) : Option Nat :=
  let rc := claimsForRound D rho
  let execs := dbListFilter (fun c => isExecutedClaim c.kind) rc
  match execs with
  | c :: _ => some c.reqHash
  | [] =>
    match pickHighestViewClaim rc with
    | some best => some best.reqHash
    | none => none

/-- Buggy `NewView` rule (`B07`): picks the LOWEST-view reconstructed claim instead of highest-view. -/
def pickLowestViewClaim : List RoundClaim → Option RoundClaim
  | [] => none
  | c :: cs =>
    match pickLowestViewClaim cs with
    | none => some c
    | some worst => if c.claimView < worst.claimView then some c else some worst

def selectNewViewReqBuggyLowest (D : List ViewChangeMsg) (rho : Nat) : Option Nat :=
  let rc := claimsForRound D rho
  match pickLowestViewClaim rc with
  | some worst => some worst.reqHash
  | none => none

/-! ### 3. `ConstellationCore.Protocol.TransSys` State Machine for `Theorem 7` (`Invariant 6`) -/

/-- Abstract view-evolving state of a DispersedBFT cluster tracking:
    - `view`: current active view number (`v`),
    - `executed`: map `round → Option (view × reqHash)` recording first honest execution,
    - `locked`: map `round → Option reqHash` recording the value locked by `NewView(v, D)`,
    - `ledger`: committed prefix as `List Consensus.LogEntry` bridging `ConstellationCore.Consensus`. -/
structure DbftSysState where
  view : Nat
  executed : Nat → Option Nat
  locked : Nat → Option Nat
  ledger : List Consensus.LogEntry

/-- Initial cluster state at view `0` with empty ledger and no executed/locked rounds. -/
def dbftSysInit (s : DbftSysState) : Prop :=
  s.view = 0 ∧
  (∀ rho : Nat, s.executed rho = none) ∧
  (∀ rho : Nat, s.locked rho = none) ∧
  s.ledger = []

/-- Valid DispersedBFT state transition:
    1. **Normal-case execute** in current view `s.view`: appends/records `(rho, req)` consistent
       with any existing lock or execution (`Theorem 2` & `Corollary 2`).
    2. **View change** `s.view → s.view + 1` via valid `NewView(v+1, D)`: strictly increments view
       and preserves every already-executed round `rho` in both `executed` and `locked` (`Corollary 2`). -/
inductive DbftSysStep : DbftSysState → DbftSysState → Prop where
  | normalExecute (s : DbftSysState) (rho req : Nat)
      (hMatchExec : ∀ r0 : Nat, s.executed rho = some r0 → r0 = req)
      (hMatchLock : ∀ r0 : Nat, s.locked rho = some r0 → r0 = req) :
      DbftSysStep s
        { view := s.view
          executed := fun r => if r = rho then some req else s.executed r
          locked := fun r => if r = rho then some req else s.locked r
          ledger := s.ledger ++ [{ term := s.view, cmd := req }] }
  | viewChange (s : DbftSysState) (f : Nat) (D : List ViewChangeMsg)
      (hReqs : vcAllReqsOk f D = true)
      (hMaxView : ∀ rho : Nat, ∀ m : ViewChangeMsg, m ∈ D → ∀ c : RoundClaim, c ∈ m.claims →
        c.round = rho → c.claimView ≤ s.view)
      (hExecInv6 : ∀ rho r0 : Nat, s.executed rho = some r0 →
        ∀ m : ViewChangeMsg, m ∈ D → ∀ c : RoundClaim, c ∈ m.claims →
          c.round = rho → c.kind = ClaimKind.executed → c.reqHash = r0)
      (hWitness : ∀ rho r0 : Nat, s.executed rho = some r0 →
        ∃ m : ViewChangeMsg, m ∈ D ∧ ∃ c : RoundClaim, c ∈ m.claims ∧
          c.round = rho ∧ c.claimView = s.view ∧ c.reqHash = r0) :
      DbftSysStep s
        { view := s.view + 1
          executed := s.executed
          locked := fun rho =>
            match selectNewViewReq D rho with
            | some r => some r
            | none => s.locked rho
          ledger := s.ledger }

/-- Canonical `ConstellationCore.Protocol.TransSys` for DispersedBFT view-change recovery. -/
def dbftTransSys : Protocol.TransSys DbftSysState :=
  { init := dbftSysInit
    step := DbftSysStep }

/-- Invariant 6 (`inv:commit`) parameterized by a reference round `rho` and request `req`:
    whenever `executed rho = some r0`, `locked rho = some r0` as well (no future view can unlock
    or overwrite an executed request). -/
def dbftInv6State (s : DbftSysState) : Prop :=
  ∀ rho r0 : Nat, s.executed rho = some r0 → s.locked rho = some r0

/-! ### 4. Concrete Sharpness Witnesses (`W6` Dropped Corroboration & `W7` Stale View Choice) -/

/-- W6 (`B06`, `f = 1`): Single malicious replica `0` fabricates `executed(rho=0, req=999)`
    with `0` corroborators (`< f = 1`), while honest replicas `1, 2` report `reconstructed(rho=0, req=42)`. -/
def w6BadViewChangeSet : List ViewChangeMsg :=
  [ { sender := 0, targetView := 2, payloadKnown := true,
      claims := [{ kind := .executed, round := 0, claimView := 1, reqHash := 999, propHash := 999 }] }
  , { sender := 1, targetView := 2, payloadKnown := true,
      claims := [{ kind := .reconstructed, round := 0, claimView := 1, reqHash := 42, propHash := 42 }] }
  , { sender := 2, targetView := 2, payloadKnown := true,
      claims := [{ kind := .reconstructed, round := 0, claimView := 1, reqHash := 42, propHash := 42 }] } ]

/-- W7 (`B07`, `f = 1`): Valid view-change quorum with a stale `view = 1` reconstruction (`req = 10`)
    and a fresh `view = 2` reconstruction (`req = 42`, committed in view 2). Clean rule selects `42`;
    buggy lowest-view selector overwrites with stale `10`, violating `Invariant 6`. -/
def w7MixedViewSet : List ViewChangeMsg :=
  [ { sender := 1, targetView := 3, payloadKnown := true,
      claims := [{ kind := .reconstructed, round := 0, claimView := 1, reqHash := 10, propHash := 10 }] }
  , { sender := 2, targetView := 3, payloadKnown := true,
      claims := [{ kind := .reconstructed, round := 0, claimView := 2, reqHash := 42, propHash := 42 }] }
  , { sender := 3, targetView := 3, payloadKnown := true,
      claims := [{ kind := .reconstructed, round := 0, claimView := 2, reqHash := 42, propHash := 42 }] } ]

end DispersedBftCert.Spec
