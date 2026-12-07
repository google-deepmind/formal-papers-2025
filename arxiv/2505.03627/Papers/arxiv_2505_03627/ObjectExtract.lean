module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Ryabinin, Alexey Gotsman, Pierre
   Sutra, "Revisiting Lower Bounds for Two-Step Consensus", arXiv:2505.03627,
   https://arxiv.org/abs/2505.03627. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03627.ObjectDLS

/-!
# Two-Round Local Extraction for Consensus Object Lower Bounds

Extracts deterministic Round-1 and Round-2 per-process traces, proposer `tProp` event ordering,
and `(src, localIdx)` packet delivery keys from solo-proposer `E`-faulty synchronous consensus
object runs, together with replay lemmas used in Appendix B.2 (`main.tex:657-720`).

## Main definitions

* `ObjLocal`, `objApplyOutLocal`, `objRecvListLocal`, `objTickRangeLocal`, `objRound1Idle`,
  `objRound1Solo`: single-process deterministic simulation primitives for consensus objects.

## Main results

* `obj_eFaultySync_deliver_dest_not_mem`: every delivered packet in an `E`-faulty synchronous
  object run has destination outside `E`.
* `obj_replayKeys_at_proc`, `obj_replayKeys_over_list`: replaying packet delivery keys preserves
  disjoint processes and matches `objRecvListLocal`.
* `obj_eFaultySync_solo_twoRound_summary`: complete two-round local summary of a solo-proposer
  `E`-faulty synchronous object run.
-/

public section

namespace Papers.arxiv_2505_03627

/-! ### Local Indexing & Simulation Primitives -/

private def objFindIdIdx {P M : Type*} (id : ℕ) : List (ℕ × TimedPacket P M) → Option ℕ
  | [] => none
  | (id', _) :: rest => if id' = id then some 0 else (objFindIdIdx id rest).map (· + 1)

private theorem objFindIdIdx_of_getElem? {P M : Type*} {id : ℕ} {pkt : TimedPacket P M} :
    ∀ (l : List (ℕ × TimedPacket P M)), (∃ j : ℕ, l[j]? = some (id, pkt)) →
      ∃ j pkt', objFindIdIdx id l = some j ∧ l[j]? = some (id, pkt')
  | [], ⟨_, h⟩ => by simp at h
  | (id', pkt') :: rest, ⟨j, hj⟩ => by
    by_cases heq : id' = id
    · subst heq; exact ⟨0, pkt', by simp [objFindIdIdx], rfl⟩
    · have hex : ∃ j' : ℕ, rest[j']? = some (id, pkt) := by
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
          exact False.elim (heq hj.1)
        | succ k => exact ⟨k, hj⟩
      obtain ⟨k, pkt'', hk, hget⟩ := objFindIdIdx_of_getElem? rest hex
      exact ⟨k + 1, pkt'', by simp [objFindIdIdx, heq, hk], hget⟩

private theorem objFindIdIdx_sentBy_eq {P M : Type*} [DecidableEq P]
    {sent : List (TimedPacket P M)} {id : ℕ} {pkt : TimedPacket P M}
    (hget : sent[id]? = some pkt) :
    ∃ j, objFindIdIdx id (sentBy sent pkt.pkt.src) = some j ∧
      (sentBy sent pkt.pkt.src)[j]? = some (id, pkt) := by
  obtain ⟨j, pkt', hidx, hj⟩ :=
    objFindIdIdx_of_getElem? (sentBy sent pkt.pkt.src) (sentBy_find_of_getElem? hget)
  have hspec := (sentBy_getElem?_spec hj).1
  rw [hget] at hspec
  injection hspec with hpkt
  exact ⟨j, hidx, hpkt ▸ hj⟩

/-- Per-process local projection `(proc p, sentBy p, proposed p, returned p)` in an object run. -/
abbrev ObjLocal (P S M V : Type*) := S × List (TimedPacket P M) × Option V × Option V

/-- Deterministic effect of `StepOut` on a process's local projection `ObjLocal`. -/
@[expose] def objApplyOutLocal {P S M V : Type*} (p : P) (t : ℕ) (out : StepOut P S M V)
    (loc : ObjLocal P S M V) : ObjLocal P S M V :=
  let (_, pkts, prop, ret) := loc
  let ret' := match prop, ret, out.decideVal with
    | some _, none, some w => some w
    | _, cur, _ => cur
  (out.nextState, pkts ++ mkTimedPackets p t out.outgoing, prop, ret')

/-- Deterministic effect of a `propose(v)` invocation at time `t` on `ObjLocal`. -/
@[expose] def objProposeLocal {P V S M : Type*} (π : ObjectProtocol P V S M) (p : P) (t : ℕ)
    (v : V) (loc : ObjLocal P S M V) : ObjLocal P S M V :=
  objApplyOutLocal p t (π.onPropose p t v loc.1) (loc.1, loc.2.1, some v, loc.2.2.2)

/-- Deterministic effect of a single `tick` at time `t` on `ObjLocal`. -/
@[expose] def objTickLocal {P V S M : Type*} (π : ObjectProtocol P V S M) (p : P) (t : ℕ)
    (loc : ObjLocal P S M V) : ObjLocal P S M V :=
  objApplyOutLocal p t (π.onTick p t loc.1) loc

/-- Deterministic effect of delivering a list of packets to `p` at time `t`. -/
@[expose] def objRecvListLocal {P V S M : Type*} (π : ObjectProtocol P V S M) (p : P) (t : ℕ) :
    ObjLocal P S M V → List (TimedPacket P M) → ObjLocal P S M V
  | acc, [] => acc
  | loc, pkt :: rest =>
    objRecvListLocal π p t
      (objApplyOutLocal p t (π.onRecv p t pkt.pkt.src pkt.pkt.body loc.1) loc) rest

/-- Deterministic effect of ticking `p` at timestamps `start, ..., start + k - 1`. -/
@[expose] def objTickRangeLocal {P V S M : Type*} (π : ObjectProtocol P V S M) (p : P)
    (start : ℕ) : ℕ → ObjLocal P S M V → ObjLocal P S M V
  | 0, acc => acc
  | k + 1, acc => objTickLocal π p (start + k) (objTickRangeLocal π p start k acc)

/-- Deterministic Round-1 trace of a non-proposing process `p` over timestamps `0 .. t - 1`. -/
@[expose] def objRound1Idle {P V S M : Type*} (π : ObjectProtocol P V S M) (p : P) (t : ℕ) :
    ObjLocal P S M V :=
  objTickRangeLocal π p 0 t (π.init p, [], none, none)

/-- Local action list of a solo proposer `p` at `t = 0` (`propFirst` order). -/
@[expose] def objProposerAt0 {P V : Type*} (p : P) (v : V) (propFirst : Bool) :
    List (ObjectAction P V) :=
  if propFirst then [.propose p v, .tick p] else [.tick p, .propose p v]

/-- Deterministic local state of a solo proposer `p` after `t = 0` (`propFirst` order). -/
@[expose] def objInitSolo0 {P V S M : Type*} (π : ObjectProtocol P V S M) (p : P) (v : V)
    (propFirst : Bool) : ObjLocal P S M V :=
  let init0 : ObjLocal P S M V := (π.init p, [], none, none)
  if propFirst then objTickLocal π p 0 (objProposeLocal π p 0 v init0)
  else objProposeLocal π p 0 v (objTickLocal π p 0 init0)

/-- Local action list of a solo proposer `p` at timestamp `t`, given proposal timestamp `tProp`
and order `propFirst` (`true` means `propose` before `tick`; `false` means `tick` before
`propose`). -/
@[expose] def objProposerAt {P V : Type*} (p : P) (v : V) (tProp : ℕ) (propFirst : Bool)
    (t : ℕ) : List (ObjectAction P V) :=
  if t = tProp then
    if propFirst then [.propose p v, .tick p] else [.tick p, .propose p v]
  else [.tick p]

/-- Single-timestamp local transition of a solo proposer `p` at timestamp `t`, given proposal
timestamp `tProp` and order `propFirst`. -/
@[expose] def objStepSoloAt {P V S M : Type*} (π : ObjectProtocol P V S M) (p : P) (v : V)
    (tProp : ℕ) (propFirst : Bool) (t : ℕ) (loc : ObjLocal P S M V) : ObjLocal P S M V :=
  if t = tProp then
    if propFirst then objTickLocal π p t (objProposeLocal π p t v loc)
    else objProposeLocal π p t v (objTickLocal π p t loc)
  else objTickLocal π p t loc

/-- Local trace of a solo proposer `p` over timestamps `start, ..., start + k - 1`. -/
@[expose] def objSoloTickRange {P V S M : Type*} (π : ObjectProtocol P V S M) (p : P) (v : V)
    (tProp : ℕ) (propFirst : Bool) (start : ℕ) :
    ℕ → ObjLocal P S M V → ObjLocal P S M V
  | 0, acc => acc
  | k + 1, acc =>
    objStepSoloAt π p v tProp propFirst (start + k)
      (objSoloTickRange π p v tProp propFirst start k acc)

/-- Deterministic Round-1 trace of a solo proposer `p` over timestamps `0 .. t - 1`. -/
@[expose] def objRound1Solo {P V S M : Type*} (π : ObjectProtocol P V S M) (p : P) (v : V)
    (tProp : ℕ) (propFirst : Bool) (t : ℕ) : ObjLocal P S M V :=
  objSoloTickRange π p v tProp propFirst 0 t (π.init p, [], none, none)

/-- Characterization of `objApplyOutLocal`. -/
theorem objApplyOutLocal_eq {P S M V : Type*} (p : P) (t : ℕ) (out : StepOut P S M V)
    (loc : ObjLocal P S M V) :
    objApplyOutLocal p t out loc =
      let (_, pkts, prop, ret) := loc
      let ret' := match prop, ret, out.decideVal with
        | some _, none, some w => some w
        | _, cur, _ => cur
      (out.nextState, pkts ++ mkTimedPackets p t out.outgoing, prop, ret') := rfl

/-- Characterization of `objProposeLocal`. -/
theorem objProposeLocal_eq {P V S M : Type*} (π : ObjectProtocol P V S M) (p : P) (t : ℕ)
    (v : V) (loc : ObjLocal P S M V) :
    objProposeLocal π p t v loc =
      objApplyOutLocal p t (π.onPropose p t v loc.1) (loc.1, loc.2.1, some v, loc.2.2.2) := rfl

/-- Characterization of `objTickLocal`. -/
theorem objTickLocal_eq {P V S M : Type*} (π : ObjectProtocol P V S M) (p : P) (t : ℕ)
    (loc : ObjLocal P S M V) :
    objTickLocal π p t loc = objApplyOutLocal p t (π.onTick p t loc.1) loc := rfl

/-- Base equation for `objTickRangeLocal`. -/
theorem objTickRangeLocal_zero {P V S M : Type*} (π : ObjectProtocol P V S M) (p : P)
    (start : ℕ) (acc : ObjLocal P S M V) :
    objTickRangeLocal π p start 0 acc = acc := rfl

/-- Step equation for `objTickRangeLocal`. -/
theorem objTickRangeLocal_succ {P V S M : Type*} (π : ObjectProtocol P V S M) (p : P)
    (start k : ℕ) (acc : ObjLocal P S M V) :
    objTickRangeLocal π p start (k + 1) acc =
      objTickLocal π p (start + k) (objTickRangeLocal π p start k acc) := rfl

/-- Characterization of `objRound1Idle`. -/
theorem objRound1Idle_eq {P V S M : Type*} (π : ObjectProtocol P V S M) (p : P) (t : ℕ) :
    objRound1Idle π p t = objTickRangeLocal π p 0 t (π.init p, [], none, none) := rfl

/-- Characterization of `objProposerAt0`. -/
theorem objProposerAt0_eq {P V : Type*} (p : P) (v : V) (propFirst : Bool) :
    objProposerAt0 p v propFirst =
      if propFirst then [.propose p v, .tick p] else [.tick p, .propose p v] := rfl

/-- Characterization of `objInitSolo0`. -/
theorem objInitSolo0_eq {P V S M : Type*} (π : ObjectProtocol P V S M) (p : P) (v : V)
    (propFirst : Bool) :
    objInitSolo0 π p v propFirst =
      let init0 : ObjLocal P S M V := (π.init p, [], none, none)
      if propFirst then objTickLocal π p 0 (objProposeLocal π p 0 v init0)
      else objProposeLocal π p 0 v (objTickLocal π p 0 init0) := rfl

/-- Characterization of `objProposerAt`. -/
theorem objProposerAt_eq {P V : Type*} (p : P) (v : V) (tProp : ℕ) (propFirst : Bool) (t : ℕ) :
    objProposerAt p v tProp propFirst t =
      if t = tProp then
        if propFirst then [.propose p v, .tick p] else [.tick p, .propose p v]
      else [.tick p] := rfl

/-- Characterization of `objStepSoloAt`. -/
theorem objStepSoloAt_eq {P V S M : Type*} (π : ObjectProtocol P V S M) (p : P) (v : V)
    (tProp : ℕ) (propFirst : Bool) (t : ℕ) (loc : ObjLocal P S M V) :
    objStepSoloAt π p v tProp propFirst t loc =
      if t = tProp then
        if propFirst then objTickLocal π p t (objProposeLocal π p t v loc)
        else objProposeLocal π p t v (objTickLocal π p t loc)
      else objTickLocal π p t loc := rfl

/-- Base equation for `objSoloTickRange`. -/
theorem objSoloTickRange_zero {P V S M : Type*} (π : ObjectProtocol P V S M) (p : P) (v : V)
    (tProp : ℕ) (propFirst : Bool) (start : ℕ) (acc : ObjLocal P S M V) :
    objSoloTickRange π p v tProp propFirst start 0 acc = acc := rfl

/-- Step equation for `objSoloTickRange`. -/
theorem objSoloTickRange_succ {P V S M : Type*} (π : ObjectProtocol P V S M) (p : P) (v : V)
    (tProp : ℕ) (propFirst : Bool) (start k : ℕ) (acc : ObjLocal P S M V) :
    objSoloTickRange π p v tProp propFirst start (k + 1) acc =
      objStepSoloAt π p v tProp propFirst (start + k)
        (objSoloTickRange π p v tProp propFirst start k acc) := rfl

/-- Characterization of `objRound1Solo`. -/
theorem objRound1Solo_eq {P V S M : Type*} (π : ObjectProtocol P V S M) (p : P) (v : V)
    (tProp : ℕ) (propFirst : Bool) (t : ℕ) :
    objRound1Solo π p v tProp propFirst t =
      objSoloTickRange π p v tProp propFirst 0 t (π.init p, [], none, none) := rfl

/-- Before `tProp`, `objSoloTickRange` preserves `proposed = none`. -/
theorem objSoloTickRange_proposed_none {P V S M : Type*} (π : ObjectProtocol P V S M) (p : P)
    (v : V) (tProp : ℕ) (propFirst : Bool) (start k : ℕ) (acc : ObjLocal P S M V)
    (hnone : acc.2.2.1 = none) (hlt : ∀ i < k, start + i ≠ tProp) :
    (objSoloTickRange π p v tProp propFirst start k acc).2.2.1 = none := by
  induction k with
  | zero => exact hnone
  | succ m ih =>
    rw [objSoloTickRange_succ, objStepSoloAt_eq]
    have hne : start + m ≠ tProp := hlt m (Nat.lt_succ_self m)
    simp only [hne, ↓reduceIte]
    exact ih (fun i hi => hlt i (Nat.lt_succ_of_lt hi))

/-- For `t ≤ tProp`, `objRound1Solo` has `proposed = none`. -/
theorem objRound1Solo_proposed_none {P V S M : Type*} (π : ObjectProtocol P V S M) (p : P) (v : V)
    (tProp : ℕ) (propFirst : Bool) (t : ℕ) (hle : t ≤ tProp) :
    (objRound1Solo π p v tProp propFirst t).2.2.1 = none :=
  objSoloTickRange_proposed_none π p v tProp propFirst 0 t _ rfl (fun i hi => by omega)

/-! ### Basic Properties of `E`-Faulty Synchronous Object Runs -/

/-- Every `deliver id` in an `E`-faulty synchronous object run delivers a packet already present in
`stateBefore π t` whose destination lies outside `E`. -/
theorem obj_eFaultySync_deliver_dest_not_mem {P V S M : Type*} [DecidableEq P]
    {π : ObjectProtocol P V S M} {Δ : ℕ} (hΔ : 0 < Δ) {E : Finset P} {r : ObjectRun P V}
    (hsync : r.IsEFaultySync π Δ E) :
    ∀ t id, .deliver id ∈ r.events t →
      ∃ pkt, (r.stateBefore π t).sent[id]? = some pkt ∧ pkt.pkt.dest ∉ E := by
  intro t id hmem
  obtain ⟨pkt, hget, ht_eq⟩ := hsync.deliver_exact_round t id hmem
  refine ⟨pkt, hget, ?_⟩
  have ht_pos : 0 < t := by rw [ht_eq]; exact Nat.mul_pos (Nat.succ_pos _) hΔ
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht_pos)
  have hc_before : (r.stateBefore π (k + 1)).crashed = E := hsync.crashed_eq k
  have hgo : ∀ (s : ObjectState P S M V) (acts : List (ObjectAction P V)),
      π.ListEnabled (k + 1) s acts → .deliver id ∈ acts → E ⊆ s.crashed →
      s.sent[id]? = some pkt → pkt.pkt.dest ∉ E := by
    intro s acts hle hma hEc hsget
    induction acts generalizing s with
    | nil => cases hma
    | cons a rest ih =>
      rcases List.mem_cons.mp hma with rfl | hrest
      · obtain ⟨pkt'', hs'', _, hnotc⟩ := hle.1
        rw [hsget] at hs''; injection hs'' with heq; subst heq
        exact fun hE => hnotc (hEc hE)
      · exact ih (π.stepAction (k + 1) s a) hle.2 hrest
          (hEc.trans (π.stepAction_crashed_subset (k + 1) s a))
          (list_prefix_getElem?_eq_some (π.stepAction_sent_prefix (k + 1) s a) hsget)
  exact hgo (r.stateBefore π (k + 1)) (r.events (k + 1)) (hsync.valid.enabled (k + 1)) hmem
    (hc_before ▸ Finset.Subset.refl _) hget

private theorem obj_eFaultySync_no_deliver_of_not_mul {P V S M : Type*} [DecidableEq P]
    {π : ObjectProtocol P V S M} {Δ : ℕ} {E : Finset P} {r : ObjectRun P V}
    (hsync : r.IsEFaultySync π Δ E) {t : ℕ} (hnot : ¬ ∃ k, t = (k + 1) * Δ) :
    ∀ id, .deliver id ∉ r.events t := by
  intro id hm
  obtain ⟨_, _, ht⟩ := hsync.deliver_exact_round t id hm
  exact hnot ⟨_, ht⟩

private theorem obj_proposed_mono_stepAction {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (t : ℕ) {s : ObjectState P S M V} {a : ObjectAction P V}
    (hen : s.ActionEnabled a) {q : P} {v : V} (h : s.proposed q = some v) :
    (π.stepAction t s a).proposed q = some v := by
  cases a with
  | tick _ | crash _ => exact h
  | deliver id =>
    cases h0 : s.sent[id]? with
    | none => rwa [ObjectProtocol.stepAction_deliver_none π h0]
    | some pkt =>
      rw [ObjectProtocol.stepAction_deliver_some π h0, ObjectState.applyOut_proposed]; exact h
  | propose p w =>
    have hne : q ≠ p := fun hqp => by rw [hqp, hen.2] at h; cases h
    simp [ObjectProtocol.stepAction_propose, hne, h]

private theorem obj_stepList_keep_proc {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (t : ℕ) (p : P) (s : ObjectState P S M V)
    (acts : List (ObjectAction P V))
    (hnod : ∀ id, .deliver id ∉ acts) (hnot : .tick p ∉ acts) (hnop : ∀ w, .propose p w ∉ acts) :
    (π.stepList t s acts).proc p = s.proc p ∧
    (sentBy (π.stepList t s acts).sent p).map Prod.snd = (sentBy s.sent p).map Prod.snd ∧
    (π.stepList t s acts).proposed p = s.proposed p ∧
    (π.stepList t s acts).returned p = s.returned p := by
  induction acts generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons a rest ih =>
    have h1 := ih (π.stepAction t s a) (fun id hm => hnod id (List.mem_cons_of_mem _ hm))
      (fun hm => hnot (List.mem_cons_of_mem _ hm))
      (fun w hm => hnop w (List.mem_cons_of_mem _ hm))
    cases a with
    | deliver id => exact False.elim (hnod id List.mem_cons_self)
    | crash _ => exact h1
    | tick q =>
      have hne : p ≠ q := fun h => hnot (h ▸ List.mem_cons_self)
      refine ⟨h1.1.trans (by simp [ObjectProtocol.stepAction_tick, hne]),
        h1.2.1.trans (by rw [ObjectProtocol.stepAction_tick, obj_sentBy_applyOut_ne _ hne]),
        h1.2.2.1,
        h1.2.2.2.trans (by simp [ObjectProtocol.stepAction_tick, hne])⟩
    | propose q w =>
      have hne : p ≠ q := fun h => hnop w (h ▸ List.mem_cons_self)
      refine ⟨h1.1.trans (by simp [ObjectProtocol.stepAction_propose, hne]),
        h1.2.1.trans (by rw [ObjectProtocol.stepAction_propose, obj_sentBy_applyOut_ne _ hne]),
        h1.2.2.1.trans (by simp [ObjectProtocol.stepAction_propose, hne]),
        h1.2.2.2.trans (by simp [ObjectProtocol.stepAction_propose, hne])⟩

private theorem obj_stepAction_tick_ne {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (t : ℕ) (s : ObjectState P S M V) {p q : P} (hne : p ≠ q) :
    (π.stepAction t s (.tick q)).proc p = s.proc p ∧
    sentBy (π.stepAction t s (.tick q)).sent p = sentBy s.sent p ∧
    (π.stepAction t s (.tick q)).proposed p = s.proposed p ∧
    (π.stepAction t s (.tick q)).returned p = s.returned p :=
  ⟨by simp [ObjectProtocol.stepAction_tick, hne],
    obj_sentBy_applyOut_ne s hne t _, rfl,
    by simp [ObjectProtocol.stepAction_tick, hne]⟩

/-- Stepping a delivery-free action list with no `propose p _` and exactly one `tick p` applies
`objTickLocal π p t` once to `p`'s local 4-tuple. -/
theorem obj_stepList_tick_only_proc {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (t : ℕ) (p : P)
    {s : ObjectState P S M V} {acts : List (ObjectAction P V)}
    (hnod : ∀ id, .deliver id ∉ acts) (hnop : ∀ w, .propose p w ∉ acts)
    (hcnt : acts.countP (ObjectAction.isTick p) = 1) :
    let s' := π.stepList t s acts
    let loc := objTickLocal π p t
      (s.proc p, (sentBy s.sent p).map Prod.snd, s.proposed p, s.returned p)
    s'.proc p = loc.1 ∧ (sentBy s'.sent p).map Prod.snd = loc.2.1 ∧
    s'.proposed p = loc.2.2.1 ∧ s'.returned p = loc.2.2.2 := by
  induction acts generalizing s with
  | nil => simp at hcnt
  | cons a rest ih =>
    cases a with
    | deliver id => exact False.elim (hnod id List.mem_cons_self)
    | crash _ =>
      have hcnt' : rest.countP (ObjectAction.isTick p) = 1 := by
        simpa [List.countP_cons, ObjectAction.isTick_crash] using hcnt
      exact ih (fun id hm => hnod id (List.mem_cons_of_mem _ hm))
        (fun w hm => hnop w (List.mem_cons_of_mem _ hm)) hcnt'
    | propose q w =>
      have hne : p ≠ q := fun h => hnop w (h ▸ List.mem_cons_self)
      have hcnt' : rest.countP (ObjectAction.isTick p) = 1 := by
        simpa [List.countP_cons, ObjectAction.isTick_propose] using hcnt
      have hih := ih (s := π.stepAction t s (.propose q w))
        (fun id hm => hnod id (List.mem_cons_of_mem _ hm))
        (fun w' hm => hnop w' (List.mem_cons_of_mem _ hm)) hcnt'
      have hp_eq : (π.stepAction t s (.propose q w)).proc p = s.proc p := by
        simp [ObjectProtocol.stepAction_propose, hne]
      have hs_eq : sentBy (π.stepAction t s (.propose q w)).sent p = sentBy s.sent p :=
        obj_sentBy_applyOut_ne _ hne t _
      have hpr_eq : (π.stepAction t s (.propose q w)).proposed p = s.proposed p := by
        simp [ObjectProtocol.stepAction_propose, hne]
      have hrt_eq : (π.stepAction t s (.propose q w)).returned p = s.returned p := by
        simp [ObjectProtocol.stepAction_propose, hne]
      dsimp only [] at hih ⊢
      rw [ObjectProtocol.stepList_cons]
      rw [hp_eq, hs_eq, hpr_eq, hrt_eq] at hih
      exact hih
    | tick q =>
      by_cases hqp : q = p
      · subst hqp
        have hzero : rest.countP (ObjectAction.isTick q) = 0 := by
          simp only [List.countP_cons, ObjectAction.isTick_tick, decide_true, ↓reduceIte] at hcnt
          omega
        have hnot : .tick q ∉ rest := by
          intro hm
          have h0 := (List.countP_eq_zero.mp hzero) (.tick q) hm
          simp [ObjectAction.isTick_tick] at h0
        have hk := obj_stepList_keep_proc π t q (π.stepAction t s (.tick q)) rest
          (fun id hm => hnod id (List.mem_cons_of_mem _ hm)) hnot
          (fun w hm => hnop w (List.mem_cons_of_mem _ hm))
        dsimp only []
        rw [ObjectProtocol.stepList_cons, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]
        exact ⟨by simp [ObjectProtocol.stepAction_tick, objTickLocal, objApplyOutLocal],
          obj_sentBy_applyOut_self s q t _, rfl,
          by
            rw [ObjectProtocol.stepAction_tick, ObjectState.applyOut_returned]
            simp only [objTickLocal, objApplyOutLocal, ite_true]
            cases s.proposed q <;> cases s.returned q <;>
              cases (π.onTick q t (s.proc q)).decideVal <;> rfl⟩
      · have hcnt' : rest.countP (ObjectAction.isTick p) = 1 := by
          simp only [List.countP_cons, ObjectAction.isTick_tick, hqp, decide_false,
            Bool.false_eq_true, ↓reduceIte] at hcnt
          exact hcnt
        have hne : p ≠ q := Ne.symm hqp
        have hih := ih (s := π.stepAction t s (.tick q))
          (fun id hm => hnod id (List.mem_cons_of_mem _ hm))
          (fun w hm => hnop w (List.mem_cons_of_mem _ hm)) hcnt'
        obtain ⟨hp_eq, hs_eq, hpr_eq, hrt_eq⟩ := obj_stepAction_tick_ne π t s hne
        dsimp only [] at hih ⊢
        rw [ObjectProtocol.stepList_cons]
        rw [hp_eq, hs_eq, hpr_eq, hrt_eq] at hih
        exact hih

private theorem obj_stepList_no_propose_of_some {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (t : ℕ) (p : P) {s : ObjectState P S M V}
    {acts : List (ObjectAction P V)} (hen : π.ListEnabled t s acts)
    (hsome : ∃ v, s.proposed p = some v) : ∀ w, .propose p w ∉ acts := by
  induction acts generalizing s with
  | nil => intro _ h; cases h
  | cons a rest ih =>
    intro w hm
    obtain ⟨v, hv⟩ := hsome
    rcases List.mem_cons.mp hm with rfl | hrest
    · rw [hen.1.2] at hv; cases hv
    · exact ih hen.2 ⟨v, obj_proposed_mono_stepAction π t hen.1 hv⟩ w hrest

private theorem obj_stepList_propose_only_proc {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (t : ℕ) (p : P) (v : V)
    {s : ObjectState P S M V} {acts : List (ObjectAction P V)}
    (hen : π.ListEnabled t s acts)
    (hnod : ∀ id, .deliver id ∉ acts) (hnot : .tick p ∉ acts)
    (hmem : .propose p v ∈ acts)
    (honly : ∀ q w, .propose q w ∈ acts → q = p ∧ w = v) :
    let s' := π.stepList t s acts
    let loc := objProposeLocal π p t v
      (s.proc p, (sentBy s.sent p).map Prod.snd, s.proposed p, s.returned p)
    s'.proc p = loc.1 ∧ (sentBy s'.sent p).map Prod.snd = loc.2.1 ∧
    s'.proposed p = loc.2.2.1 ∧ s'.returned p = loc.2.2.2 := by
  induction acts generalizing s with
  | nil => cases hmem
  | cons a rest ih =>
    cases a with
    | deliver id => exact False.elim (hnod id List.mem_cons_self)
    | crash _ =>
      have hm' : .propose p v ∈ rest := List.mem_of_ne_of_mem (by intro h; cases h) hmem
      exact ih hen.2 (fun id hm => hnod id (List.mem_cons_of_mem _ hm))
        (fun hm => hnot (List.mem_cons_of_mem _ hm)) hm'
        (fun q w hm => honly q w (List.mem_cons_of_mem _ hm))
    | tick q =>
      have hne : p ≠ q := fun h => hnot (h ▸ List.mem_cons_self)
      have hm' : .propose p v ∈ rest := List.mem_of_ne_of_mem (by intro h; cases h) hmem
      have hih := ih hen.2 (fun id hm => hnod id (List.mem_cons_of_mem _ hm))
        (fun hm => hnot (List.mem_cons_of_mem _ hm)) hm'
        (fun q' w' hm => honly q' w' (List.mem_cons_of_mem _ hm))
      obtain ⟨hp_eq, hs_eq, hpr_eq, hrt_eq⟩ := obj_stepAction_tick_ne π t s hne
      dsimp only [] at hih ⊢
      rw [ObjectProtocol.stepList_cons]
      rw [hp_eq, hs_eq, hpr_eq, hrt_eq] at hih
      exact hih
    | propose q w =>
      obtain ⟨rfl, rfl⟩ := honly q w List.mem_cons_self
      have hsome : (π.stepAction t s (.propose q w)).proposed q = some w := by
        simp [ObjectProtocol.stepAction_propose]
      have hnop_rest := obj_stepList_no_propose_of_some π t q hen.2 ⟨w, hsome⟩
      have hk := obj_stepList_keep_proc π t q (π.stepAction t s (.propose q w)) rest
        (fun id hm => hnod id (List.mem_cons_of_mem _ hm))
        (fun hm => hnot (List.mem_cons_of_mem _ hm)) hnop_rest
      dsimp only []
      rw [ObjectProtocol.stepList_cons, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]
      exact ⟨by simp [ObjectProtocol.stepAction_propose, objProposeLocal, objApplyOutLocal],
        obj_sentBy_applyOut_self _ q t _,
        by simp [ObjectProtocol.stepAction_propose, objProposeLocal, objApplyOutLocal],
        by
          rw [ObjectProtocol.stepAction_propose, ObjectState.applyOut_returned]
          simp only [objProposeLocal, objApplyOutLocal, ite_true]
          cases s.returned q <;> cases (π.onPropose q t w (s.proc q)).decideVal <;> rfl⟩

private theorem obj_stepList_proposed_mono {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (t : ℕ) {s : ObjectState P S M V} {acts : List (ObjectAction P V)}
    (hen : π.ListEnabled t s acts) {q : P} {v : V} (h : s.proposed q = some v) :
    (π.stepList t s acts).proposed q = some v := by
  induction acts generalizing s with
  | nil => exact h
  | cons a rest ih => exact ih hen.2 (obj_proposed_mono_stepAction π t hen.1 h)

private theorem obj_stepList_proposed_of_mem {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (t : ℕ) (p : P) (v : V)
    {s : ObjectState P S M V} {acts : List (ObjectAction P V)}
    (hen : π.ListEnabled t s acts) (hmem : .propose p v ∈ acts) :
    (π.stepList t s acts).proposed p = some v := by
  induction acts generalizing s with
  | nil => cases hmem
  | cons a rest ih =>
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact obj_stepList_proposed_mono π t hen.2 (by simp [ObjectProtocol.stepAction_propose])
    · exact ih hen.2 hrest

private theorem obj_run_proposed_mono {P V S M : Type*} [DecidableEq P]
    {π : ObjectProtocol P V S M} {r : ObjectRun P V}
    (hen : ∀ t, π.ListEnabled t (r.stateBefore π t) (r.events t))
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) {q : P} {v : V}
    (h : (r.stateBefore π t₁).proposed q = some v) :
    (r.stateBefore π t₂).proposed q = some v := by
  induction hle with
  | refl => exact h
  | step _ ih => exact obj_stepList_proposed_mono π _ (hen _) ih

private theorem obj_stepList_no_propose_preserves {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (t : ℕ) (p : P) (acts : List (ObjectAction P V))
    (u : ObjectState P S M V) (hna : ∀ q w, .propose q w ∉ acts) :
    (π.stepList t u acts).proposed p = u.proposed p := by
  induction acts generalizing u with
  | nil => rfl
  | cons a rest ih =>
    rw [ObjectProtocol.stepList_cons, ih _ (fun q w hm => hna q w (List.mem_cons_of_mem _ hm))]
    cases a with
    | tick _ | crash _ => rfl
    | deliver id =>
      cases hg : u.sent[id]? with
      | none => rw [ObjectProtocol.stepAction_deliver_none π hg]
      | some _ => rw [ObjectProtocol.stepAction_deliver_some π hg, ObjectState.applyOut_proposed]
    | propose q w => exact False.elim (hna q w List.mem_cons_self)

private theorem obj_run_no_propose_before {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (r : ObjectRun P V) (p : P) (t : ℕ)
    (hnp : ∀ k < t, ∀ q w, .propose q w ∉ r.events k) :
    (r.stateBefore π t).proposed p = none := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [ObjectRun.stateBefore_succ,
      obj_stepList_no_propose_preserves π k p _ _ (hnp k (Nat.lt_succ_self k))]
    exact ih (fun j hj => hnp j (Nat.lt_succ_of_lt hj))

/-- Stepping a delivery-free action list at timestamp `t` where `p` has `proposed p = none` and
executes exactly one `tick p` and `propose p v` (and no other `propose`) matches
`objStepSoloAt π p v t propFirst t` for some `propFirst : Bool`. -/
private theorem obj_stepList_solo_at {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (t : ℕ) (p : P) (v : V)
    {s : ObjectState P S M V} {acts : List (ObjectAction P V)}
    (hprop_none : s.proposed p = none)
    (hen : π.ListEnabled t s acts)
    (hnod : ∀ id, .deliver id ∉ acts)
    (hcnt : acts.countP (ObjectAction.isTick p) = 1)
    (hmem : .propose p v ∈ acts)
    (honly : ∀ q w, .propose q w ∈ acts → q = p ∧ w = v) :
    ∃ propFirst : Bool,
      let s' := π.stepList t s acts
      let loc0 := (s.proc p, (sentBy s.sent p).map Prod.snd, s.proposed p, s.returned p)
      let loc := objStepSoloAt π p v t propFirst t loc0
      s'.proc p = loc.1 ∧ (sentBy s'.sent p).map Prod.snd = loc.2.1 ∧
      s'.proposed p = loc.2.2.1 ∧ s'.returned p = loc.2.2.2 := by
  induction acts generalizing s with
  | nil => cases hmem
  | cons a rest ih =>
    cases a with
    | deliver id => exact False.elim (hnod id List.mem_cons_self)
    | crash _ =>
      have hm' : .propose p v ∈ rest := List.mem_of_ne_of_mem (by intro h; cases h) hmem
      have hcnt' : rest.countP (ObjectAction.isTick p) = 1 := by
        simpa [List.countP_cons, ObjectAction.isTick_crash] using hcnt
      exact ih hprop_none hen.2 (fun id hm => hnod id (List.mem_cons_of_mem _ hm)) hcnt' hm'
        (fun q w hm => honly q w (List.mem_cons_of_mem _ hm))
    | propose q w =>
      obtain ⟨rfl, rfl⟩ := honly q w List.mem_cons_self
      have hsome : (π.stepAction t s (.propose q w)).proposed q = some w := by
        simp [ObjectProtocol.stepAction_propose]
      have hnop_rest := obj_stepList_no_propose_of_some π t q hen.2 ⟨w, hsome⟩
      have hcnt' : rest.countP (ObjectAction.isTick q) = 1 := by
        simpa [List.countP_cons, ObjectAction.isTick_propose] using hcnt
      have htk := obj_stepList_tick_only_proc π t q (s := π.stepAction t s (.propose q w))
        (fun id hm => hnod id (List.mem_cons_of_mem _ hm)) hnop_rest hcnt'
      refine ⟨true, ?_⟩
      dsimp only [] at htk ⊢
      rw [ObjectProtocol.stepList_cons, objStepSoloAt_eq]
      simp only [↓reduceIte]
      have hp1 : (π.stepAction t s (.propose q w)).proc q =
          (objProposeLocal π q t w
            (s.proc q, (sentBy s.sent q).map Prod.snd, s.proposed q, s.returned q)).1 := by
        simp [ObjectProtocol.stepAction_propose, objProposeLocal, objApplyOutLocal]
      have hs1 : (sentBy (π.stepAction t s (.propose q w)).sent q).map Prod.snd =
          (objProposeLocal π q t w
            (s.proc q, (sentBy s.sent q).map Prod.snd, s.proposed q, s.returned q)).2.1 := by
        rw [ObjectProtocol.stepAction_propose, obj_sentBy_applyOut_self]; rfl
      have hpr1 : (π.stepAction t s (.propose q w)).proposed q =
          (objProposeLocal π q t w
            (s.proc q, (sentBy s.sent q).map Prod.snd, s.proposed q, s.returned q)).2.2.1 := hsome
      have hrt1 : (π.stepAction t s (.propose q w)).returned q =
          (objProposeLocal π q t w
            (s.proc q, (sentBy s.sent q).map Prod.snd, s.proposed q, s.returned q)).2.2.2 := by
        rw [ObjectProtocol.stepAction_propose, ObjectState.applyOut_returned]
        simp only [objProposeLocal, objApplyOutLocal, ite_true]
        cases s.returned q <;> cases (π.onPropose q t w (s.proc q)).decideVal <;> rfl
      rw [hp1, hs1, hpr1, hrt1] at htk
      exact htk
    | tick q =>
      by_cases hqp : q = p
      · subst hqp
        have hzero : rest.countP (ObjectAction.isTick q) = 0 := by
          simp only [List.countP_cons, ObjectAction.isTick_tick, decide_true, ↓reduceIte] at hcnt
          omega
        have hnot : .tick q ∉ rest := by
          intro hm
          have h0 := (List.countP_eq_zero.mp hzero) (.tick q) hm
          simp [ObjectAction.isTick_tick] at h0
        have hm' : .propose q v ∈ rest := List.mem_of_ne_of_mem (by intro h; cases h) hmem
        have hpr := obj_stepList_propose_only_proc π t q v (s := π.stepAction t s (.tick q))
          hen.2 (fun id hm => hnod id (List.mem_cons_of_mem _ hm)) hnot hm'
          (fun q' w' hm => honly q' w' (List.mem_cons_of_mem _ hm))
        refine ⟨false, ?_⟩
        dsimp only [] at hpr ⊢
        rw [ObjectProtocol.stepList_cons, objStepSoloAt_eq]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hp1 : (π.stepAction t s (.tick q)).proc q =
            (objTickLocal π q t
              (s.proc q, (sentBy s.sent q).map Prod.snd, s.proposed q, s.returned q)).1 := by
          simp [ObjectProtocol.stepAction_tick, objTickLocal, objApplyOutLocal]
        have hs1 : (sentBy (π.stepAction t s (.tick q)).sent q).map Prod.snd =
            (objTickLocal π q t
              (s.proc q, (sentBy s.sent q).map Prod.snd, s.proposed q, s.returned q)).2.1 := by
          rw [ObjectProtocol.stepAction_tick, obj_sentBy_applyOut_self]; rfl
        have hpr1 : (π.stepAction t s (.tick q)).proposed q =
            (objTickLocal π q t
              (s.proc q, (sentBy s.sent q).map Prod.snd, s.proposed q, s.returned q)).2.2.1 := rfl
        have hrt1 : (π.stepAction t s (.tick q)).returned q =
            (objTickLocal π q t
              (s.proc q, (sentBy s.sent q).map Prod.snd, s.proposed q, s.returned q)).2.2.2 := by
          rw [ObjectProtocol.stepAction_tick, ObjectState.applyOut_returned]
          simp only [objTickLocal, objApplyOutLocal, ite_true]
          cases s.proposed q <;> cases s.returned q <;>
            cases (π.onTick q t (s.proc q)).decideVal <;> rfl
        rw [hp1, hs1, hpr1, hrt1] at hpr
        exact hpr
      · have hne : p ≠ q := Ne.symm hqp
        have hm' : .propose p v ∈ rest := List.mem_of_ne_of_mem (by intro h; cases h) hmem
        have hcnt' : rest.countP (ObjectAction.isTick p) = 1 := by
          simp only [List.countP_cons, ObjectAction.isTick_tick, hqp, decide_false,
            Bool.false_eq_true, ↓reduceIte] at hcnt
          exact hcnt
        have hprop' : (π.stepAction t s (.tick q)).proposed p = none := hprop_none
        have hih := ih hprop' hen.2 (fun id hm => hnod id (List.mem_cons_of_mem _ hm)) hcnt' hm'
          (fun q' w' hm => honly q' w' (List.mem_cons_of_mem _ hm))
        obtain ⟨hp_eq, hs_eq, hpr_eq, hrt_eq⟩ := obj_stepAction_tick_ne π t s hne
        dsimp only [] at hih ⊢
        rw [ObjectProtocol.stepList_cons]
        rw [hp_eq, hs_eq, hpr_eq, hrt_eq] at hih
        exact hih

/-! ### Packet Key Extraction & Replay for Consensus Objects -/

private def objExtractDelivKeys {P S M V : Type*} [DecidableEq P]
    (s : ObjectState P S M V) (p : P) (ds : List (ObjectAction P V)) : List (P × ℕ) :=
  ds.filterMap fun a =>
    match a with
    | .deliver id =>
      match s.sent[id]? with
      | some pkt =>
        if pkt.pkt.dest = p then
          (objFindIdIdx id (sentBy s.sent pkt.pkt.src)).map (fun j => (pkt.pkt.src, j))
        else none
      | none => none
    | _ => none

private theorem obj_stepList_delivCrash_local {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (t : ℕ) (p : P)
    {s : ObjectState P S M V} {ds : List (ObjectAction P V)}
    (hen : π.ListEnabled t s ds)
    (hds : ∀ a ∈ ds, (∃ id, a = .deliver id) ∨ (∃ q, a = .crash q))
    (hpre_sent : ∀ id, .deliver id ∈ ds → ∃ pkt, s.sent[id]? = some pkt) :
    let s' := π.stepList t s ds
    let keys := objExtractDelivKeys s p ds
    let loc := objRecvListLocal π p t
      (s.proc p, (sentBy s.sent p).map Prod.snd, s.proposed p, s.returned p)
      (resolveKeyPkts s.sent keys)
    s'.proc p = loc.1 ∧ (sentBy s'.sent p).map Prod.snd = loc.2.1 ∧
    s'.proposed p = loc.2.2.1 ∧ s'.returned p = loc.2.2.2 ∧
    keys.Nodup ∧
    (∀ sj ∈ keys, ∃ id pkt, (sentBy s.sent sj.1)[sj.2]? = some (id, pkt) ∧
      pkt.pkt.dest = p ∧ id ∉ s.delivered) := by
  have hgo : ∀ (l : List (ObjectAction P V)) (u : ObjectState P S M V),
      s.sent <+: u.sent → s.delivered ⊆ u.delivered → π.ListEnabled t u l →
      (∀ a ∈ l, (∃ id, a = .deliver id) ∨ (∃ q, a = .crash q)) →
      (∀ id, .deliver id ∈ l → ∃ pkt, s.sent[id]? = some pkt) →
      let u' := π.stepList t u l
      let keys := objExtractDelivKeys s p l
      let loc := objRecvListLocal π p t
        (u.proc p, (sentBy u.sent p).map Prod.snd, u.proposed p, u.returned p)
        (resolveKeyPkts s.sent keys)
      u'.proc p = loc.1 ∧ (sentBy u'.sent p).map Prod.snd = loc.2.1 ∧
      u'.proposed p = loc.2.2.1 ∧ u'.returned p = loc.2.2.2 ∧
      keys.Nodup ∧
      (∀ sj ∈ keys, ∃ id pkt, (sentBy s.sent sj.1)[sj.2]? = some (id, pkt) ∧
        pkt.pkt.dest = p ∧ id ∉ u.delivered) := by
    intro l
    induction l with
    | nil =>
      intro u _ _ _ _ _
      exact ⟨rfl, rfl, rfl, rfl, List.nodup_nil, fun _ h => by cases h⟩
    | cons a rest ih =>
      intro u hpre hsub hle hl hps
      rcases hl a List.mem_cons_self with ⟨id, rfl⟩ | ⟨q, rfl⟩
      · obtain ⟨pkt, hget_s⟩ := hps id List.mem_cons_self
        have hget_u : u.sent[id]? = some pkt := list_prefix_getElem?_eq_some hpre hget_s
        obtain ⟨pkt', hget_u', hnotd_u, _⟩ := hle.1
        rw [hget_u] at hget_u'; injection hget_u' with heq; subst heq
        set u1 := π.stepAction t u (.deliver id)
        have hih := ih u1 (hpre.trans (π.stepAction_sent_prefix t u (.deliver id)))
          (hsub.trans (π.stepAction_delivered_subset t u (.deliver id))) hle.2
          (fun b hb => hl b (List.mem_cons_of_mem _ hb))
          (fun id' hm => hps id' (List.mem_cons_of_mem _ hm))
        have hstep_eq : u1 =
            ({ u with delivered := insert id u.delivered } : ObjectState _ _ _ _).applyOut
              pkt.pkt.dest t
              (π.onRecv pkt.pkt.dest t pkt.pkt.src pkt.pkt.body (u.proc pkt.pkt.dest)) :=
          ObjectProtocol.stepAction_deliver_some π hget_u
        by_cases hdest : pkt.pkt.dest = p
        · subst hdest
          obtain ⟨j, hj_idx, hj_get⟩ := objFindIdIdx_sentBy_eq hget_s
          have hkeys_cons : objExtractDelivKeys s pkt.pkt.dest (.deliver id :: rest) =
              (pkt.pkt.src, j) :: objExtractDelivKeys s pkt.pkt.dest rest := by
            simp [objExtractDelivKeys, hget_s, hj_idx]
          have hres_cons :
              resolveKeyPkts s.sent ((pkt.pkt.src, j) :: objExtractDelivKeys s pkt.pkt.dest rest) =
              pkt :: resolveKeyPkts s.sent (objExtractDelivKeys s pkt.pkt.dest rest) := by
            simp [resolveKeyPkts_eq, hj_get]
          have hu1_proc : u1.proc pkt.pkt.dest =
              (π.onRecv pkt.pkt.dest t pkt.pkt.src pkt.pkt.body
                (u.proc pkt.pkt.dest)).nextState := by rw [hstep_eq]; simp
          have hu1_sent : (sentBy u1.sent pkt.pkt.dest).map Prod.snd =
              (sentBy u.sent pkt.pkt.dest).map Prod.snd ++
                mkTimedPackets pkt.pkt.dest t
                  (π.onRecv pkt.pkt.dest t pkt.pkt.src pkt.pkt.body
                    (u.proc pkt.pkt.dest)).outgoing := by
            rw [hstep_eq]; exact obj_sentBy_applyOut_self _ _ _ _
          have hu1_prop : u1.proposed pkt.pkt.dest = u.proposed pkt.pkt.dest := by
            rw [hstep_eq]; rfl
          have hu1_ret : u1.returned pkt.pkt.dest =
              (objApplyOutLocal pkt.pkt.dest t
                (π.onRecv pkt.pkt.dest t pkt.pkt.src pkt.pkt.body (u.proc pkt.pkt.dest))
                (u.proc pkt.pkt.dest, (sentBy u.sent pkt.pkt.dest).map Prod.snd,
                  u.proposed pkt.pkt.dest, u.returned pkt.pkt.dest)).2.2.2 := by
            rw [hstep_eq, ObjectState.applyOut_returned]; simp only [objApplyOutLocal, ite_true]
            cases u.proposed pkt.pkt.dest <;> cases u.returned pkt.pkt.dest <;>
              cases (π.onRecv pkt.pkt.dest t pkt.pkt.src pkt.pkt.body
                (u.proc pkt.pkt.dest)).decideVal <;> rfl
          dsimp only []
          rw [ObjectProtocol.stepList_cons, hkeys_cons, hres_cons]
          refine ⟨by rw [hih.1, hu1_proc, hu1_sent, hu1_prop, hu1_ret]; rfl,
            by rw [hih.2.1, hu1_proc, hu1_sent, hu1_prop, hu1_ret]; rfl,
            by rw [hih.2.2.1, hu1_proc, hu1_sent, hu1_prop, hu1_ret]; rfl,
            by rw [hih.2.2.2.1, hu1_proc, hu1_sent, hu1_prop, hu1_ret]; rfl, ?_, ?_⟩
          · rw [List.nodup_cons]
            refine ⟨fun hmem => ?_, hih.2.2.2.2.1⟩
            obtain ⟨id', _, hget', _, hnotd_u1⟩ := hih.2.2.2.2.2 _ hmem
            rw [hj_get] at hget'; injection hget' with heq'; injection heq' with hid_eq _
            subst hid_eq; apply hnotd_u1; rw [hstep_eq]; exact Finset.mem_insert_self _ _
          · intro sj hsj
            rcases List.mem_cons.mp hsj with rfl | hrest
            · exact ⟨id, pkt, hj_get, rfl, hnotd_u⟩
            · obtain ⟨id', pkt', hg', hd', hnd'⟩ := hih.2.2.2.2.2 sj hrest
              exact ⟨id', pkt', hg', hd', fun hm =>
                hnd' (by rw [hstep_eq]; exact Finset.mem_insert_of_mem hm)⟩
        · have hkeys_cons :
              objExtractDelivKeys s p (.deliver id :: rest) = objExtractDelivKeys s p rest := by
            simp [objExtractDelivKeys, hget_s, hdest]
          have hne : p ≠ pkt.pkt.dest := Ne.symm hdest
          have hu1_proc : u1.proc p = u.proc p := by rw [hstep_eq]; simp [hne]
          have hu1_sent : sentBy u1.sent p = sentBy u.sent p := by
            rw [hstep_eq]; exact obj_sentBy_applyOut_ne _ hne _ _
          have hu1_prop : u1.proposed p = u.proposed p := by rw [hstep_eq]; rfl
          have hu1_ret : u1.returned p = u.returned p := by rw [hstep_eq]; simp [hne]
          dsimp only []
          rw [ObjectProtocol.stepList_cons, hkeys_cons]
          refine ⟨by rw [hih.1, hu1_proc, hu1_sent, hu1_prop, hu1_ret],
            by rw [hih.2.1, hu1_proc, hu1_sent, hu1_prop, hu1_ret],
            by rw [hih.2.2.1, hu1_proc, hu1_sent, hu1_prop, hu1_ret],
            by rw [hih.2.2.2.1, hu1_proc, hu1_sent, hu1_prop, hu1_ret],
            hih.2.2.2.2.1, fun sj hsj => ?_⟩
          obtain ⟨id', pkt', hg', hd', hnd'⟩ := hih.2.2.2.2.2 sj hsj
          exact ⟨id', pkt', hg', hd', fun hm =>
            hnd' (by rw [hstep_eq]; exact Finset.mem_insert_of_mem hm)⟩
      · have hkeys_cons :
            objExtractDelivKeys s p (.crash q :: rest) = objExtractDelivKeys s p rest := by
          simp [objExtractDelivKeys]
        have hih := ih (π.stepAction t u (.crash q)) hpre hsub hle.2
          (fun b hb => hl b (List.mem_cons_of_mem _ hb))
          (fun id' hm => hps id' (List.mem_cons_of_mem _ hm))
        dsimp only []
        rw [ObjectProtocol.stepList_cons, hkeys_cons]
        exact hih
  exact hgo ds s (List.prefix_refl _) (Finset.Subset.refl _) hen hds hpre_sent

/-- Replaying `resolveKeyIds s.sent keys` at process `p` matches `objRecvListLocal` and leaves all
other processes untouched. -/
theorem obj_replayKeys_at_proc {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (t : ℕ) (p : P) (s : ObjectState P S M V)
    (keys : List (P × ℕ)) (hnd : keys.Nodup) (hnotc : p ∉ s.crashed)
    (hok : ∀ sj ∈ keys, ∃ id pkt, (sentBy s.sent sj.1)[sj.2]? = some (id, pkt) ∧
      pkt.pkt.dest = p ∧ id ∉ s.delivered) :
    let ids := resolveKeyIds s.sent keys
    let s' := π.stepList t s (ids.map ObjectAction.deliver)
    let loc := objRecvListLocal π p t
      (s.proc p, (sentBy s.sent p).map Prod.snd, s.proposed p, s.returned p)
      (resolveKeyPkts s.sent keys)
    π.ListEnabled t s (ids.map ObjectAction.deliver) ∧
    s'.proc p = loc.1 ∧ (sentBy s'.sent p).map Prod.snd = loc.2.1 ∧
    s'.proposed p = loc.2.2.1 ∧ s'.returned p = loc.2.2.2 ∧
    (∀ q, q ≠ p → s'.proc q = s.proc q ∧ sentBy s'.sent q = sentBy s.sent q ∧
      s'.proposed q = s.proposed q ∧ s'.returned q = s.returned q) ∧
    s'.crashed = s.crashed ∧
    (∀ id, id ∈ s'.delivered ↔ id ∈ s.delivered ∨ id ∈ ids) := by
  have hgo : ∀ (ks : List (P × ℕ)) (u : ObjectState P S M V),
      ks.Nodup → s.sent <+: u.sent → p ∉ u.crashed →
      (∀ sj ∈ ks, ∃ id pkt, (sentBy s.sent sj.1)[sj.2]? = some (id, pkt) ∧
        pkt.pkt.dest = p ∧ id ∉ u.delivered) →
      let ids := resolveKeyIds s.sent ks
      let u' := π.stepList t u (ids.map ObjectAction.deliver)
      let loc := objRecvListLocal π p t
        (u.proc p, (sentBy u.sent p).map Prod.snd, u.proposed p, u.returned p)
        (resolveKeyPkts s.sent ks)
      π.ListEnabled t u (ids.map ObjectAction.deliver) ∧
      u'.proc p = loc.1 ∧ (sentBy u'.sent p).map Prod.snd = loc.2.1 ∧
      u'.proposed p = loc.2.2.1 ∧ u'.returned p = loc.2.2.2 ∧
      (∀ q, q ≠ p → u'.proc q = u.proc q ∧ sentBy u'.sent q = sentBy u.sent q ∧
        u'.proposed q = u.proposed q ∧ u'.returned q = u.returned q) ∧
      u'.crashed = u.crashed ∧
      (∀ id, id ∈ u'.delivered ↔ id ∈ u.delivered ∨ id ∈ ids) := by
    intro ks
    induction ks with
    | nil =>
      intro u _ _ _ _
      exact ⟨trivial, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, rfl,
        by simp [resolveKeyIds_eq, ObjectProtocol.stepList_nil]⟩
    | cons sj rest ih =>
      intro u hnd_k hpre hnc hok_k
      rw [List.nodup_cons] at hnd_k
      obtain ⟨id, pkt, hby, hdest, hnotd⟩ := hok_k sj List.mem_cons_self
      obtain ⟨hget_s, hsrc_eq⟩ := sentBy_getElem?_spec hby
      have hget_u : u.sent[id]? = some pkt := list_prefix_getElem?_eq_some hpre hget_s
      have hids_cons : resolveKeyIds s.sent (sj :: rest) = id :: resolveKeyIds s.sent rest := by
        simp [resolveKeyIds_eq, hby]
      have hpkts_cons : resolveKeyPkts s.sent (sj :: rest) = pkt :: resolveKeyPkts s.sent rest := by
        simp [resolveKeyPkts_eq, hby]
      have ha_en : u.ActionEnabled (.deliver id) := ⟨pkt, hget_u, hnotd, hdest.symm ▸ hnc⟩
      set u1 := π.stepAction t u (.deliver id)
      have hstep_eq : u1 =
          ({ u with delivered := insert id u.delivered } : ObjectState _ _ _ _).applyOut
            p t (π.onRecv p t pkt.pkt.src pkt.pkt.body (u.proc p)) := by
        simp only [u1, ObjectProtocol.stepAction_deliver_some π hget_u, hdest]
      have hok_rest : ∀ sj' ∈ rest, ∃ id' pkt', (sentBy s.sent sj'.1)[sj'.2]? = some (id', pkt') ∧
          pkt'.pkt.dest = p ∧ id' ∉ u1.delivered := by
        intro sj' hsj'
        obtain ⟨id', pkt', hby', hdest', hnotd'⟩ := hok_k sj' (List.mem_cons_of_mem sj hsj')
        refine ⟨id', pkt', hby', hdest', ?_⟩
        rw [hstep_eq, ObjectState.applyOut_delivered, Finset.mem_insert]
        rintro (rfl | hm)
        · have hsp' := sentBy_getElem?_spec hby'
          rw [hget_s] at hsp'
          have hpkt_eq : pkt' = pkt := Option.some.inj hsp'.1.symm
          have hsrc' : sj'.1 = sj.1 := by rw [← hsp'.2, hpkt_eq, hsrc_eq]
          cases sj; cases sj'; dsimp only at hsrc'
          subst hsrc'; have hj_eq := sentBy_id_inj hby' hby; subst hj_eq
          exact hnd_k.1 hsj'
        · exact hnotd' hm
      have hih := ih u1 hnd_k.2 (hpre.trans (π.stepAction_sent_prefix t u (.deliver id)))
        (by rw [hstep_eq]; exact hnc) hok_rest
      have hu1_proc : u1.proc p = (π.onRecv p t pkt.pkt.src pkt.pkt.body (u.proc p)).nextState := by
        rw [hstep_eq]; simp
      have hu1_sent : (sentBy u1.sent p).map Prod.snd =
          (sentBy u.sent p).map Prod.snd ++
            mkTimedPackets p t (π.onRecv p t pkt.pkt.src pkt.pkt.body (u.proc p)).outgoing := by
        rw [hstep_eq]; exact obj_sentBy_applyOut_self _ _ _ _
      have hu1_prop : u1.proposed p = u.proposed p := by rw [hstep_eq]; rfl
      have hu1_ret : u1.returned p =
          (objApplyOutLocal p t (π.onRecv p t pkt.pkt.src pkt.pkt.body (u.proc p))
            (u.proc p, (sentBy u.sent p).map Prod.snd, u.proposed p, u.returned p)).2.2.2 := by
        rw [hstep_eq, ObjectState.applyOut_returned]; simp only [objApplyOutLocal, ite_true]
        cases u.proposed p <;> cases u.returned p <;>
          cases (π.onRecv p t pkt.pkt.src pkt.pkt.body (u.proc p)).decideVal <;> rfl
      dsimp only []
      rw [hids_cons, hpkts_cons, List.map_cons, ObjectProtocol.stepList_cons]
      refine ⟨⟨ha_en, hih.1⟩,
        by rw [hih.2.1, hu1_proc, hu1_sent, hu1_prop, hu1_ret]; rfl,
        by rw [hih.2.2.1, hu1_proc, hu1_sent, hu1_prop, hu1_ret]; rfl,
        by rw [hih.2.2.2.1, hu1_proc, hu1_sent, hu1_prop, hu1_ret]; rfl,
        by rw [hih.2.2.2.2.1, hu1_proc, hu1_sent, hu1_prop, hu1_ret]; rfl,
        fun q hne => ?_,
        hih.2.2.2.2.2.2.1.trans (by rw [hstep_eq]; rfl),
        fun x => ?_⟩
      · have hq := hih.2.2.2.2.2.1 q hne
        refine ⟨hq.1.trans (by rw [hstep_eq]; simp [hne]),
          hq.2.1.trans (by rw [hstep_eq]; exact obj_sentBy_applyOut_ne _ hne _ _),
          hq.2.2.1.trans (by rw [hstep_eq]; rfl),
          hq.2.2.2.trans (by rw [hstep_eq]; simp [hne])⟩
      · rw [hih.2.2.2.2.2.2.2 x, hstep_eq, ObjectState.applyOut_delivered,
          Finset.mem_insert, List.mem_cons]
        constructor
        · rintro ((rfl | hm) | hm)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hm
          · exact Or.inr (Or.inr hm)
        · rintro (hm | (rfl | hm))
          · exact Or.inl (Or.inr hm)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr hm
  exact hgo keys s hnd (List.prefix_refl _) hnotc hok

/-- Replaying disjoint-destination key lists across a `Nodup` list `qs` matches `objRecvListLocal`
on every `q ∈ qs` and leaves every process outside `qs` untouched. -/
theorem obj_replayKeys_over_list {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (t : ℕ) (s : ObjectState P S M V)
    (qs : List P) (keys : P → List (P × ℕ))
    (hnd_qs : qs.Nodup) (hnotc : ∀ q ∈ qs, q ∉ s.crashed)
    (hnd_k : ∀ q ∈ qs, (keys q).Nodup)
    (hok : ∀ q ∈ qs, ∀ sj ∈ keys q, ∃ id pkt, (sentBy s.sent sj.1)[sj.2]? = some (id, pkt) ∧
      pkt.pkt.dest = q ∧ id ∉ s.delivered) :
    let acts := qs.flatMap fun q => (resolveKeyIds s.sent (keys q)).map ObjectAction.deliver
    let s' := π.stepList t s acts
    π.ListEnabled t s acts ∧
    (∀ q ∈ qs,
      let loc := objRecvListLocal π q t
        (s.proc q, (sentBy s.sent q).map Prod.snd, s.proposed q, s.returned q)
        (resolveKeyPkts s.sent (keys q))
      s'.proc q = loc.1 ∧ (sentBy s'.sent q).map Prod.snd = loc.2.1 ∧
      s'.proposed q = loc.2.2.1 ∧ s'.returned q = loc.2.2.2) ∧
    (∀ r, r ∉ qs → s'.proc r = s.proc r ∧ sentBy s'.sent r = sentBy s.sent r ∧
      s'.proposed r = s.proposed r ∧ s'.returned r = s.returned r) ∧
    s'.crashed = s.crashed ∧
    (∀ id, id ∈ s'.delivered ↔
      id ∈ s.delivered ∨ ∃ q ∈ qs, id ∈ resolveKeyIds s.sent (keys q)) := by
  have hgo : ∀ (l : List P) (u : ObjectState P S M V),
      l.Nodup → s.sent <+: u.sent → (∀ q ∈ l, q ∉ u.crashed) →
      (∀ q ∈ l, (keys q).Nodup) →
      (∀ q ∈ l, ∀ sj ∈ keys q, ∃ id pkt, (sentBy s.sent sj.1)[sj.2]? = some (id, pkt) ∧
        pkt.pkt.dest = q ∧ id ∉ u.delivered) →
      let acts := l.flatMap fun q => (resolveKeyIds s.sent (keys q)).map ObjectAction.deliver
      let u' := π.stepList t u acts
      π.ListEnabled t u acts ∧
      (∀ q ∈ l,
        let loc := objRecvListLocal π q t
          (u.proc q, (sentBy u.sent q).map Prod.snd, u.proposed q, u.returned q)
          (resolveKeyPkts s.sent (keys q))
        u'.proc q = loc.1 ∧ (sentBy u'.sent q).map Prod.snd = loc.2.1 ∧
        u'.proposed q = loc.2.2.1 ∧ u'.returned q = loc.2.2.2) ∧
      (∀ r, r ∉ l → u'.proc r = u.proc r ∧ sentBy u'.sent r = sentBy u.sent r ∧
        u'.proposed r = u.proposed r ∧ u'.returned r = u.returned r) ∧
      u'.crashed = u.crashed ∧
      (∀ id, id ∈ u'.delivered ↔
        id ∈ u.delivered ∨ ∃ q ∈ l, id ∈ resolveKeyIds s.sent (keys q)) := by
    intro l
    induction l with
    | nil =>
      intro u _ _ _ _ _
      exact ⟨trivial, fun _ h => (by cases h), fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, rfl,
        by simp [ObjectProtocol.stepList_nil]⟩
    | cons q rest ih =>
      intro u hnd_l hpre hnc hndk hokl
      rw [List.nodup_cons] at hnd_l
      have hids_eq : resolveKeyIds s.sent (keys q) = resolveKeyIds u.sent (keys q) := by
        apply list_filterMap_congr; intro sj hsj
        obtain ⟨_, _, hby, _, _⟩ := hokl q List.mem_cons_self sj hsj
        rw [hby, sentBy_prefix_getElem? hpre sj.1 hby]
      have hpkts_eq : resolveKeyPkts s.sent (keys q) = resolveKeyPkts u.sent (keys q) := by
        apply list_filterMap_congr; intro sj hsj
        obtain ⟨_, _, hby, _, _⟩ := hokl q List.mem_cons_self sj hsj
        rw [hby, sentBy_prefix_getElem? hpre sj.1 hby]
      have hq_rep := obj_replayKeys_at_proc π t q u (keys q) (hndk q List.mem_cons_self)
        (hnc q List.mem_cons_self) (fun sj hsj => by
          obtain ⟨id, pkt, hby, hdest, hnotd⟩ := hokl q List.mem_cons_self sj hsj
          exact ⟨id, pkt, sentBy_prefix_getElem? hpre sj.1 hby, hdest, hnotd⟩)
      rw [← hids_eq, ← hpkts_eq] at hq_rep
      set u1 := π.stepList t u ((resolveKeyIds s.sent (keys q)).map ObjectAction.deliver)
      have hok_rest : ∀ q' ∈ rest, ∀ sj ∈ keys q', ∃ id pkt,
          (sentBy s.sent sj.1)[sj.2]? = some (id, pkt) ∧ pkt.pkt.dest = q' ∧ id ∉ u1.delivered := by
        intro q' hq' sj hsj
        obtain ⟨id, pkt, hby, hdest, hnotd⟩ := hokl q' (List.mem_cons_of_mem q hq') sj hsj
        refine ⟨id, pkt, hby, hdest, ?_⟩
        rw [hq_rep.2.2.2.2.2.2.2 id]
        rintro (hm | hm)
        · exact hnotd hm
        · rw [resolveKeyIds_eq, List.mem_filterMap] at hm
          obtain ⟨sj0, hsj0, hmap0⟩ := hm
          obtain ⟨id0, pkt0, hby0, hdest0, _⟩ := hokl q List.mem_cons_self sj0 hsj0
          rw [hby0] at hmap0; simp only [Option.map_some, Option.some.injEq] at hmap0
          subst hmap0
          have hs1 := (sentBy_getElem?_spec hby).1
          have hs0 := (sentBy_getElem?_spec hby0).1
          rw [hs0] at hs1
          have hpkt_eq : pkt0 = pkt := Option.some.inj hs1
          have hq_eq : q = q' := by rw [← hdest0, hpkt_eq, hdest]
          exact hnd_l.1 (hq_eq ▸ hq')
      have hih := ih u1 hnd_l.2 (hpre.trans (π.stepList_sent_prefix t u _))
        (fun q' hq' => hq_rep.2.2.2.2.2.2.1 ▸ hnc q' (List.mem_cons_of_mem q hq'))
        (fun q' hq' => hndk q' (List.mem_cons_of_mem q hq')) hok_rest
      dsimp only []
      rw [List.flatMap_cons, ObjectProtocol.listEnabled_append, ObjectProtocol.stepList_append]
      refine ⟨⟨hq_rep.1, hih.1⟩, ?_, ?_, hih.2.2.2.1.trans hq_rep.2.2.2.2.2.2.1, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · obtain ⟨hp', hs', hpr', hrt'⟩ := hih.2.2.1 r hnd_l.1
          exact ⟨hp'.trans hq_rep.2.1, by rw [hs']; exact hq_rep.2.2.1,
            hpr'.trans hq_rep.2.2.2.1, hrt'.trans hq_rep.2.2.2.2.1⟩
        · have hne : r ≠ q := fun h => hnd_l.1 (h ▸ hr')
          obtain ⟨hpq, hsq, hprq, hrtq⟩ := hq_rep.2.2.2.2.2.1 r hne
          have hr_ih := hih.2.1 r hr'
          rw [hpq, hsq, hprq, hrtq] at hr_ih
          exact hr_ih
      · intro r hr
        have hne : r ≠ q := fun h => hr (h ▸ List.mem_cons_self)
        have hr_not : r ∉ rest := fun h => hr (List.mem_cons_of_mem q h)
        obtain ⟨h1, h2, h3, h4⟩ := hih.2.2.1 r hr_not
        obtain ⟨h1', h2', h3', h4'⟩ := hq_rep.2.2.2.2.2.1 r hne
        exact ⟨h1.trans h1', h2.trans h2', h3.trans h3', h4.trans h4'⟩
      · intro id
        rw [hih.2.2.2.2 id, hq_rep.2.2.2.2.2.2.2 id]
        constructor
        · rintro ((hm | hm) | ⟨q', hq', hm⟩)
          · exact Or.inl hm
          · exact Or.inr ⟨q, List.mem_cons_self, hm⟩
          · exact Or.inr ⟨q', List.mem_cons_of_mem q hq', hm⟩
        · rintro (hm | ⟨q', hq', hm⟩)
          · exact Or.inl (Or.inl hm)
          · rcases List.mem_cons.mp hq' with rfl | hq''
            · exact Or.inl (Or.inr hm)
            · exact Or.inr ⟨q', hq'', hm⟩
  exact hgo qs s hnd_qs (List.prefix_refl _) hnotc hnd_k hok

/-! ### Complete Two-Round Extraction for Solo-Proposer Object Runs -/

/-- Complete two-round local summary of an `E`-faulty synchronous consensus object run in which
only `pStar ∉ E` invokes `propose(vStar)` at some timestamp `tProp`. -/
theorem obj_eFaultySync_solo_twoRound_summary {P V S M : Type*} [DecidableEq P]
    {π : ObjectProtocol P V S M} {Δ : ℕ} (hΔ : 0 < Δ) {E : Finset P} {r : ObjectRun P V}
    {pStar : P} {vStar : V} (hpStar : pStar ∉ E)
    (hsync : r.IsEFaultySync π Δ E) (hsolo : r.OnlyProposes pStar vStar) :
    ∃ (tProp : ℕ) (propFirst : Bool) (keys1 keys2 : P → List (P × ℕ)),
      let loc1Of : P → ObjLocal P S M V := fun q =>
        if q = pStar then objRound1Solo π pStar vStar tProp propFirst Δ
        else objRound1Idle π q Δ
      (∀ q, q ∉ E →
        (keys1 q).Nodup ∧
        (∀ sj ∈ keys1 q, sj.1 ∉ E ∧
          ∃ pkt, (loc1Of sj.1).2.1[sj.2]? = some pkt ∧ pkt.pkt.dest = q ∧ pkt.sendTime < Δ)) ∧
      (∀ q, q ∉ E →
        let locR := objRecvListLocal π q Δ (loc1Of q)
          ((keys1 q).filterMap fun sj => (loc1Of sj.1).2.1[sj.2]?)
        let loc2 :=
          if q = pStar then objSoloTickRange π pStar vStar tProp propFirst Δ Δ locR
          else objTickRangeLocal π q Δ Δ locR
        (r.stateBefore π (2 * Δ)).proc q = loc2.1 ∧
        (sentBy (r.stateBefore π (2 * Δ)).sent q).map Prod.snd = loc2.2.1 ∧
        (r.stateBefore π (2 * Δ)).proposed q = loc2.2.2.1 ∧
        (r.stateBefore π (2 * Δ)).returned q = loc2.2.2.2) ∧
      (keys2 pStar).Nodup ∧
      (∀ sj ∈ keys2 pStar, sj.1 ∉ E ∧
        ∃ id pkt, (sentBy (r.stateBefore π (2 * Δ)).sent sj.1)[sj.2]? = some (id, pkt) ∧
          pkt.pkt.dest = pStar ∧ Δ ≤ pkt.sendTime ∧ pkt.sendTime < 2 * Δ) ∧
      (let loc2 := ((r.stateBefore π (2 * Δ)).proc pStar,
          (sentBy (r.stateBefore π (2 * Δ)).sent pStar).map Prod.snd,
          (r.stateBefore π (2 * Δ)).proposed pStar,
          (r.stateBefore π (2 * Δ)).returned pStar)
       let loc2R := objRecvListLocal π pStar (2 * Δ) loc2
          (resolveKeyPkts (r.stateBefore π (2 * Δ)).sent (keys2 pStar))
       (r.stateAfter π (2 * Δ)).returned pStar =
         (objStepSoloAt π pStar vStar tProp propFirst (2 * Δ) loc2R).2.2.2) := by
  have hcorr : ∀ p, p ∈ r.Correct π ↔ p ∉ E := by
    intro p; rw [ObjectRun.mem_correct_iff]; simp only [hsync.crashed_eq]
    exact ⟨fun h => h 0, fun hp _ => hp⟩
  obtain ⟨tProp, htProp_mem⟩ := hsolo.1
  have hunique_prop : ∀ t q w, .propose q w ∈ r.events t →
      t = tProp ∧ q = pStar ∧ w = vStar := by
    intro t q w hm
    obtain ⟨hq, hw⟩ := hsolo.2 t q w hm
    refine ⟨?_, hq, hw⟩
    subst hq hw
    rcases lt_trichotomy t tProp with hlt | rfl | hgt
    · have hs := obj_stepList_proposed_of_mem π t q w (hsync.valid.enabled t) hm
      have hm' := obj_run_proposed_mono hsync.valid.enabled (by omega : t + 1 ≤ tProp) hs
      exact False.elim (obj_stepList_no_propose_of_some π tProp q
        (hsync.valid.enabled tProp) ⟨w, hm'⟩ w htProp_mem)
    · rfl
    · have hs := obj_stepList_proposed_of_mem π tProp q w
        (hsync.valid.enabled tProp) htProp_mem
      have hm' := obj_run_proposed_mono hsync.valid.enabled (by omega : tProp + 1 ≤ t) hs
      exact False.elim (obj_stepList_no_propose_of_some π t q
        (hsync.valid.enabled t) ⟨w, hm'⟩ w hm)
  have hprop_none_tProp : (r.stateBefore π tProp).proposed pStar = none :=
    obj_run_no_propose_before π r pStar tProp fun k hk q w hm => by
      have := (hunique_prop k q w hm).1; omega
  have hcnt_at : ∀ t q, q ∉ E → (r.events t).countP (ObjectAction.isTick q) = 1 := by
    intro t q hq
    have hle := hsync.valid.tick_nodup t q
    have hpos : 0 < (r.events t).countP (ObjectAction.isTick q) :=
      List.countP_pos_iff.mpr ⟨.tick q, hsync.valid.tick_live t q ((hcorr q).mpr hq),
        by simp [ObjectAction.isTick_tick]⟩
    omega
  have hnod_ltΔ : ∀ t, t < Δ → ∀ id, .deliver id ∉ r.events t := fun t ht =>
    obj_eFaultySync_no_deliver_of_not_mul hsync (by
      rintro ⟨m, hm⟩; have := Nat.le_mul_of_pos_left Δ (by omega : 0 < m + 1); omega)
  have hnod_mid : ∀ t, Δ < t → t < 2 * Δ → ∀ id, .deliver id ∉ r.events t := fun t ht1 ht2 =>
    obj_eFaultySync_no_deliver_of_not_mul hsync (by
      rintro ⟨_ | m', hm⟩
      · omega
      · have := Nat.mul_le_mul_right Δ (by omega : 2 ≤ m' + 1 + 1); omega)
  obtain ⟨ds1, ts1, hds1, hts1, hev1⟩ := hsync.deliver_before_local Δ
  obtain ⟨ds2, ts2, hds2, hts2, hev2⟩ := hsync.deliver_before_local (2 * Δ)
  have hts_nod : ∀ ts : List (ObjectAction P V),
      (∀ a ∈ ts, (∃ q, a = .tick q) ∨ (∃ q w, a = .propose q w)) →
      ∀ id, .deliver id ∉ ts := fun ts hts id hm => by
    rcases hts _ hm with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  have hds_prop : ∀ (t : ℕ) (ds : List (ObjectAction P V)) (u : ObjectState P S M V),
      (∀ a ∈ ds, (∃ id, a = .deliver id) ∨ (∃ q, a = .crash q)) →
      (∀ q w, .propose q w ∉ ds) ∧ (π.stepList t u ds).proposed pStar = u.proposed pStar :=
    fun t ds u hds =>
      have hnp : ∀ q w, .propose q w ∉ ds := fun q w hm => by
        rcases hds _ hm with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      ⟨hnp, obj_stepList_no_propose_preserves π t pStar ds u hnp⟩
  have hds_tick0 : ∀ (ds : List (ObjectAction P V)) (q : P),
      (∀ a ∈ ds, (∃ id, a = .deliver id) ∨ (∃ p, a = .crash p)) →
      ds.countP (ObjectAction.isTick q) = 0 := fun ds q hds => by
    rw [List.countP_eq_zero]; intro a ha
    rcases hds a ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [ObjectAction.isTick_deliver, ObjectAction.isTick_crash]
  have hts1_cnt : ∀ q, q ∉ E → ts1.countP (ObjectAction.isTick q) = 1 := fun q hq => by
    have h1 := hcnt_at Δ q hq
    rwa [hev1, List.countP_append, hds_tick0 ds1 q hds1, Nat.zero_add] at h1
  have hts2_cnt : ∀ q, q ∉ E → ts2.countP (ObjectAction.isTick q) = 1 := fun q hq => by
    have h2 := hcnt_at (2 * Δ) q hq
    rwa [hev2, List.countP_append, hds_tick0 ds2 q hds2, Nat.zero_add] at h2
  have hen1 := (ObjectProtocol.listEnabled_append (π := π)).mp (hev1 ▸ hsync.valid.enabled Δ)
  have hen2 := (ObjectProtocol.listEnabled_append (π := π)).mp (hev2 ▸ hsync.valid.enabled (2 * Δ))
  let SoloStep (t : ℕ) (s s' : ObjectState P S M V) (pf : Bool) : Prop :=
    let loc := objStepSoloAt π pStar vStar tProp pf t
      (s.proc pStar, (sentBy s.sent pStar).map Prod.snd, s.proposed pStar, s.returned pStar)
    s'.proc pStar = loc.1 ∧ (sentBy s'.sent pStar).map Prod.snd = loc.2.1 ∧
    s'.proposed pStar = loc.2.2.1 ∧ s'.returned pStar = loc.2.2.2
  have hpf : ∃ pf : Bool,
      (∀ t < Δ, t = tProp → SoloStep t (r.stateBefore π t) (r.stateBefore π (t + 1)) pf) ∧
      (tProp = Δ → SoloStep Δ (π.stepList Δ (r.stateBefore π Δ) ds1)
        (π.stepList Δ (π.stepList Δ (r.stateBefore π Δ) ds1) ts1) pf) ∧
      (∀ t, Δ < t → t < 2 * Δ → t = tProp →
        SoloStep t (r.stateBefore π t) (r.stateBefore π (t + 1)) pf) ∧
      (tProp = 2 * Δ → SoloStep (2 * Δ) (π.stepList (2 * Δ) (r.stateBefore π (2 * Δ)) ds2)
        (π.stepList (2 * Δ) (π.stepList (2 * Δ) (r.stateBefore π (2 * Δ)) ds2) ts2) pf) := by
    by_cases h1 : tProp < Δ
    · obtain ⟨pf, hpf1⟩ := obj_stepList_solo_at π tProp pStar vStar hprop_none_tProp
        (hsync.valid.enabled tProp) (hnod_ltΔ tProp h1) (hcnt_at tProp pStar hpStar)
        htProp_mem (fun q w hm => ⟨(hunique_prop tProp q w hm).2.1,
          (hunique_prop tProp q w hm).2.2⟩)
      exact ⟨pf, fun t _ ht => by cases ht; exact hpf1, fun _ => by omega,
        fun _ _ _ _ => by omega, fun _ => by omega⟩
    · by_cases h2 : tProp = Δ
      · have hmem_ts1 : .propose pStar vStar ∈ ts1 :=
          (List.mem_append.mp (hev1 ▸ h2 ▸ htProp_mem)).resolve_left
            ((hds_prop Δ ds1 (r.stateBefore π Δ) hds1).1 pStar vStar)
        have hnone_s : (π.stepList Δ (r.stateBefore π Δ) ds1).proposed pStar = none := by
          rw [(hds_prop Δ ds1 (r.stateBefore π Δ) hds1).2, ← h2]; exact hprop_none_tProp
        obtain ⟨pf, hpf2⟩ := obj_stepList_solo_at π Δ pStar vStar hnone_s
          hen1.2 (hts_nod ts1 hts1) (hts1_cnt pStar hpStar) hmem_ts1
          (fun q w hm => ⟨(hunique_prop Δ q w (hev1 ▸ List.mem_append_right ds1 hm)).2.1,
            (hunique_prop Δ q w (hev1 ▸ List.mem_append_right ds1 hm)).2.2⟩)
        exact ⟨pf, fun _ _ _ => by omega, fun _ => by simpa only [SoloStep, h2] using hpf2,
          fun _ _ _ _ => by omega, fun _ => by omega⟩
      · by_cases h3 : tProp < 2 * Δ
        · obtain ⟨pf, hpf3⟩ := obj_stepList_solo_at π tProp pStar vStar hprop_none_tProp
            (hsync.valid.enabled tProp) (hnod_mid tProp (by omega) h3) (hcnt_at tProp pStar hpStar)
            htProp_mem (fun q w hm => ⟨(hunique_prop tProp q w hm).2.1,
              (hunique_prop tProp q w hm).2.2⟩)
          exact ⟨pf, fun _ _ _ => by omega, fun _ => by omega,
            fun t _ _ ht => by cases ht; exact hpf3, fun _ => by omega⟩
        · by_cases h4 : tProp = 2 * Δ
          · have hmem_ts2 : .propose pStar vStar ∈ ts2 :=
              (List.mem_append.mp (hev2 ▸ h4 ▸ htProp_mem)).resolve_left
                ((hds_prop (2 * Δ) ds2 (r.stateBefore π (2 * Δ)) hds2).1 pStar vStar)
            have hnone_s :
                (π.stepList (2 * Δ) (r.stateBefore π (2 * Δ)) ds2).proposed pStar = none := by
              rw [(hds_prop (2 * Δ) ds2 (r.stateBefore π (2 * Δ)) hds2).2, ← h4]
              exact hprop_none_tProp
            obtain ⟨pf, hpf4⟩ := obj_stepList_solo_at π (2 * Δ) pStar vStar hnone_s
              hen2.2 (hts_nod ts2 hts2) (hts2_cnt pStar hpStar) hmem_ts2
              (fun q w hm => ⟨(hunique_prop (2 * Δ) q w (hev2 ▸ List.mem_append_right ds2 hm)).2.1,
                (hunique_prop (2 * Δ) q w (hev2 ▸ List.mem_append_right ds2 hm)).2.2⟩)
            exact ⟨pf, fun _ _ _ => by omega, fun _ => by omega, fun _ _ _ _ => by omega,
              fun _ => by simpa only [SoloStep, h4] using hpf4⟩
          · exact ⟨true, fun _ _ _ => by omega, fun _ => by omega,
              fun _ _ _ _ => by omega, fun _ => by omega⟩
  obtain ⟨propFirst, hpf_ltΔ, hpf_eqΔ, hpf_mid, hpf_eq2Δ⟩ := hpf
  have hstep_nodeliv : ∀ (t : ℕ) (hnod : ∀ id, .deliver id ∉ r.events t)
      (hpf_t : t = tProp → SoloStep t (r.stateBefore π t) (r.stateBefore π (t + 1)) propFirst)
      (q : P) (hq : q ∉ E),
      let s := r.stateBefore π t; let s' := r.stateBefore π (t + 1)
      let loc0 := (s.proc q, (sentBy s.sent q).map Prod.snd, s.proposed q, s.returned q)
      let loc := if q = pStar then objStepSoloAt π pStar vStar tProp propFirst t loc0
                 else objTickLocal π q t loc0
      s'.proc q = loc.1 ∧ (sentBy s'.sent q).map Prod.snd = loc.2.1 ∧
      s'.proposed q = loc.2.2.1 ∧ s'.returned q = loc.2.2.2 := by
    intro t hnod hpf_t q hq
    by_cases hqp : q = pStar
    · by_cases ht : t = tProp
      · simpa only [hqp, ↓reduceIte] using hpf_t ht
      · have hnop : ∀ w, .propose q w ∉ r.events t := fun w hm =>
          ht (hunique_prop t q w hm).1
        have hstep := obj_stepList_tick_only_proc π t q (s := r.stateBefore π t)
          hnod hnop (hcnt_at t q hq)
        rw [← ObjectRun.stateBefore_succ] at hstep
        simpa only [hqp, ↓reduceIte, objStepSoloAt_eq, ht] using hstep
    · have hnop : ∀ w, .propose q w ∉ r.events t := fun w hm =>
        hqp (hunique_prop t q w hm).2.1
      have hstep := obj_stepList_tick_only_proc π t q (s := r.stateBefore π t)
        hnod hnop (hcnt_at t q hq)
      rw [← ObjectRun.stateBefore_succ] at hstep
      simpa only [hqp, ↓reduceIte] using hstep
  have hR1 : ∀ t, t ≤ Δ →
      (∀ q, q ∉ E →
        let loc := if q = pStar then objRound1Solo π pStar vStar tProp propFirst t
                   else objRound1Idle π q t
        (r.stateBefore π t).proc q = loc.1 ∧
        (sentBy (r.stateBefore π t).sent q).map Prod.snd = loc.2.1 ∧
        (r.stateBefore π t).proposed q = loc.2.2.1 ∧
        (r.stateBefore π t).returned q = loc.2.2.2) ∧
      (∀ pkt ∈ (r.stateBefore π t).sent, pkt.pkt.src ∉ E ∧ pkt.sendTime < t) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun q _ => ?_, fun pkt hm => by simp [ObjectRun.stateBefore_zero] at hm⟩
      by_cases hqp : q = pStar <;>
        simp [hqp, ObjectRun.stateBefore_zero, ObjectProtocol.initState_proc,
          ObjectProtocol.initState_sent, ObjectProtocol.initState_proposed,
          ObjectProtocol.initState_returned, sentBy_eq, objRound1Solo_eq, objSoloTickRange_zero,
          objRound1Idle_eq, objTickRangeLocal_zero]
    | succ k ih =>
      intro hkΔ
      obtain ⟨hloc, hpkts⟩ := ih (by omega)
      refine ⟨fun q hq => ?_, ?_⟩
      · have hstep := hstep_nodeliv k (hnod_ltΔ k (by omega))
          (fun ht => hpf_ltΔ k (by omega) ht) q hq
        obtain ⟨hp1, hs1, hpr1, hrt1⟩ := hloc q hq
        by_cases hqp : q = pStar <;>
          simp only [hqp, ↓reduceIte] at hstep hp1 hs1 hpr1 hrt1 ⊢ <;>
          rw [hp1, hs1, hpr1, hrt1] at hstep
        · rw [objRound1Solo_eq, objSoloTickRange_succ, Nat.zero_add, ← objRound1Solo_eq]
          exact hstep
        · rw [objRound1Idle_eq, objTickRangeLocal_succ, Nat.zero_add, ← objRound1Idle_eq]
          exact hstep
      · have hgo : ∀ (acts : List (ObjectAction P V)) (u : ObjectState P S M V),
            (∀ id, .deliver id ∉ acts) →
            (∀ p ∈ E, .tick p ∉ acts ∧ ∀ w, .propose p w ∉ acts) →
            (∀ pkt ∈ u.sent, pkt.pkt.src ∉ E ∧ pkt.sendTime < k + 1) →
            ∀ pkt ∈ (π.stepList k u acts).sent, pkt.pkt.src ∉ E ∧ pkt.sendTime < k + 1 := by
          intro acts
          induction acts with
          | nil => intro u _ _ hu; exact hu
          | cons a rest iha =>
            intro u hnd hne hu
            apply iha _ (fun id hm => hnd id (List.mem_cons_of_mem _ hm))
              (fun p hp => ⟨fun hm => (hne p hp).1 (List.mem_cons_of_mem _ hm),
                fun w hm => (hne p hp).2 w (List.mem_cons_of_mem _ hm)⟩)
            intro pkt hm
            cases a with
            | deliver id => exact False.elim (hnd id List.mem_cons_self)
            | crash _ => exact hu pkt hm
            | tick p =>
              rw [ObjectProtocol.stepAction_tick, ObjectState.applyOut_sent] at hm
              rcases List.mem_append.mp hm with h1 | h2
              · exact hu pkt h1
              · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2
                exact ⟨fun hpE => (hne p hpE).1 List.mem_cons_self, Nat.lt_succ_self k⟩
            | propose p w =>
              rw [ObjectProtocol.stepAction_propose, ObjectState.applyOut_sent] at hm
              rcases List.mem_append.mp hm with h1 | h2
              · exact hu pkt h1
              · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2
                exact ⟨fun hpE => (hne p hpE).2 w List.mem_cons_self, Nat.lt_succ_self k⟩
        exact hgo (r.events k) (r.stateBefore π k) (hnod_ltΔ k (by omega))
          (fun p hp => hsync.no_step_faulty p hp k)
          (fun pkt hm => ⟨(hpkts pkt hm).1, Nat.lt_succ_of_lt (hpkts pkt hm).2⟩)
  obtain ⟨hr1_loc, hr1_pkts⟩ := hR1 Δ (Nat.le_refl Δ)
  let keys1 : P → List (P × ℕ) := fun q => objExtractDelivKeys (r.stateBefore π Δ) q ds1
  let keys2 : P → List (P × ℕ) := fun q => objExtractDelivKeys (r.stateBefore π (2 * Δ)) q ds2
  have hpre1 : ∀ id, .deliver id ∈ ds1 → ∃ pkt, (r.stateBefore π Δ).sent[id]? = some pkt := by
    intro id hm
    obtain ⟨pkt, hg, _⟩ := hsync.deliver_exact_round Δ id (hev1 ▸ List.mem_append_left ts1 hm)
    exact ⟨pkt, hg⟩
  have hpre2 : ∀ id, .deliver id ∈ ds2 →
      ∃ pkt, (r.stateBefore π (2 * Δ)).sent[id]? = some pkt := by
    intro id hm
    obtain ⟨pkt, hg, _⟩ := hsync.deliver_exact_round (2 * Δ) id (hev2 ▸ List.mem_append_left ts2 hm)
    exact ⟨pkt, hg⟩
  let loc1Of : P → ObjLocal P S M V := fun q =>
    if q = pStar then objRound1Solo π pStar vStar tProp propFirst Δ else objRound1Idle π q Δ
  have hkeys1_ok : ∀ q, q ∉ E →
      (keys1 q).Nodup ∧
      (∀ sj ∈ keys1 q, sj.1 ∉ E ∧
        ∃ pkt, (loc1Of sj.1).2.1[sj.2]? = some pkt ∧ pkt.pkt.dest = q ∧ pkt.sendTime < Δ) ∧
      resolveKeyPkts (r.stateBefore π Δ).sent (keys1 q) =
        ((keys1 q).filterMap fun sj => (loc1Of sj.1).2.1[sj.2]?) := by
    intro q _
    have hloc1 := obj_stepList_delivCrash_local π Δ q hen1.1 hds1 hpre1
    refine ⟨hloc1.2.2.2.2.1, fun sj hsj => ?_, ?_⟩
    · obtain ⟨_, pkt, hby, hdest, _⟩ := hloc1.2.2.2.2.2 sj hsj
      obtain ⟨hget, hsrc⟩ := sentBy_getElem?_spec hby
      have hsrcE : sj.1 ∉ E := hsrc ▸ (hr1_pkts pkt (List.mem_of_getElem? hget)).1
      have hst : pkt.sendTime < Δ := (hr1_pkts pkt (List.mem_of_getElem? hget)).2
      have hmap : ((sentBy (r.stateBefore π Δ).sent sj.1).map Prod.snd)[sj.2]? = some pkt := by
        simp [List.getElem?_map, hby]
      rw [(hr1_loc sj.1 hsrcE).2.1] at hmap
      exact ⟨hsrcE, pkt, hmap, hdest, hst⟩
    · apply list_filterMap_congr; intro sj hsj
      obtain ⟨_, _, hby, _, _⟩ := hloc1.2.2.2.2.2 sj hsj
      obtain ⟨hget, hsrc⟩ := sentBy_getElem?_spec hby
      have hsrcE : sj.1 ∉ E := hsrc ▸ (hr1_pkts _ (List.mem_of_getElem? hget)).1
      rw [← (hr1_loc sj.1 hsrcE).2.1, List.getElem?_map, hby]
  have hr2_go : ∀ m, m + 1 ≤ Δ → ∀ q, q ∉ E →
      let locR := objRecvListLocal π q Δ (loc1Of q)
        ((keys1 q).filterMap fun sj => (loc1Of sj.1).2.1[sj.2]?)
      let locM :=
        if q = pStar then objSoloTickRange π pStar vStar tProp propFirst Δ (m + 1) locR
        else objTickRangeLocal π q Δ (m + 1) locR
      (r.stateBefore π (Δ + (m + 1))).proc q = locM.1 ∧
      (sentBy (r.stateBefore π (Δ + (m + 1))).sent q).map Prod.snd = locM.2.1 ∧
      (r.stateBefore π (Δ + (m + 1))).proposed q = locM.2.2.1 ∧
      (r.stateBefore π (Δ + (m + 1))).returned q = locM.2.2.2 := by
    intro m
    induction m with
    | zero =>
      intro _ q hqE
      have hloc1 := obj_stepList_delivCrash_local π Δ q hen1.1 hds1 hpre1
      obtain ⟨hp1, hs1, hpr1, hrt1⟩ := hr1_loc q hqE
      have hres1 := (hkeys1_ok q hqE).2.2
      have htk_step :
          let s := π.stepList Δ (r.stateBefore π Δ) ds1
          let s' := π.stepList Δ s ts1
          let loc0 := (s.proc q, (sentBy s.sent q).map Prod.snd, s.proposed q, s.returned q)
          let loc := if q = pStar then objStepSoloAt π pStar vStar tProp propFirst Δ loc0
                     else objTickLocal π q Δ loc0
          s'.proc q = loc.1 ∧ (sentBy s'.sent q).map Prod.snd = loc.2.1 ∧
          s'.proposed q = loc.2.2.1 ∧ s'.returned q = loc.2.2.2 := by
        by_cases hqp : q = pStar
        · by_cases ht : Δ = tProp
          · simpa only [hqp, ↓reduceIte] using hpf_eqΔ ht.symm
          · have hnop : ∀ w, .propose q w ∉ ts1 := fun w hm =>
              ht (hunique_prop Δ q w (hev1 ▸ List.mem_append_right ds1 hm)).1
            have htk := obj_stepList_tick_only_proc π Δ q
              (s := π.stepList Δ (r.stateBefore π Δ) ds1)
              (hts_nod ts1 hts1) hnop (hts1_cnt q hqE)
            simpa only [hqp, ↓reduceIte, objStepSoloAt_eq, ht] using htk
        · have hnop : ∀ w, .propose q w ∉ ts1 := fun w hm =>
            hqp (hunique_prop Δ q w (hev1 ▸ List.mem_append_right ds1 hm)).2.1
          have htk := obj_stepList_tick_only_proc π Δ q
            (s := π.stepList Δ (r.stateBefore π Δ) ds1)
            (hts_nod ts1 hts1) hnop (hts1_cnt q hqE)
          simpa only [hqp, ↓reduceIte] using htk
      rw [ObjectRun.stateBefore_succ, hev1, ObjectProtocol.stepList_append]
      dsimp only [loc1Of] at hres1 ⊢; dsimp only at hloc1 htk_step
      by_cases hqp : q = pStar <;>
        simp only [hqp, ↓reduceIte] at htk_step hloc1 hres1 hp1 hs1 hpr1 hrt1 ⊢ <;>
        rw [hp1, hs1, hpr1, hrt1, hres1] at hloc1 <;>
        rw [hloc1.1, hloc1.2.1, hloc1.2.2.1, hloc1.2.2.2.1] at htk_step
      · rw [objSoloTickRange_succ, objSoloTickRange_zero, Nat.add_zero]; exact htk_step
      · rw [objTickRangeLocal_succ, objTickRangeLocal_zero, Nat.add_zero]; exact htk_step
    | succ k ih =>
      intro hkΔ q hqE
      obtain ⟨hp_k, hs_k, hpr_k, hrt_k⟩ := ih (by omega) q hqE
      have hstep := hstep_nodeliv (Δ + (k + 1)) (hnod_mid (Δ + (k + 1)) (by omega) (by omega))
        (fun ht => hpf_mid (Δ + (k + 1)) (by omega) (by omega) ht) q hqE
      rw [show Δ + (k + 1 + 1) = (Δ + (k + 1)) + 1 by omega]
      dsimp only at hstep
      by_cases hqp : q = pStar <;>
        simp only [hqp, ↓reduceIte] at hstep hp_k hs_k hpr_k hrt_k ⊢ <;>
        rw [hp_k, hs_k, hpr_k, hrt_k] at hstep
      · rw [objSoloTickRange_succ]; exact hstep
      · rw [objTickRangeLocal_succ]; exact hstep
  have hpkts2 : ∀ t, t ≤ 2 * Δ →
      ∀ pkt ∈ (r.stateBefore π t).sent, pkt.pkt.src ∉ E ∧ pkt.sendTime < t := by
    intro t
    induction t with
    | zero => intro _ pkt hm; simp [ObjectRun.stateBefore_zero] at hm
    | succ k ih =>
      intro hk
      have hgo : ∀ (acts : List (ObjectAction P V)) (u : ObjectState P S M V),
          (∀ p ∈ E, .tick p ∉ acts ∧ ∀ w, .propose p w ∉ acts) →
          (∀ id, .deliver id ∈ acts → ∃ pkt, u.sent[id]? = some pkt ∧ pkt.pkt.dest ∉ E) →
          (∀ pkt ∈ u.sent, pkt.pkt.src ∉ E ∧ pkt.sendTime < k + 1) →
          ∀ pkt ∈ (π.stepList k u acts).sent, pkt.pkt.src ∉ E ∧ pkt.sendTime < k + 1 := by
        intro acts
        induction acts with
        | nil => intro u _ _ hu; exact hu
        | cons a rest iha =>
          intro u hnt hnd hu
          apply iha _ (fun p hp => ⟨fun hm => (hnt p hp).1 (List.mem_cons_of_mem _ hm),
            fun w hm => (hnt p hp).2 w (List.mem_cons_of_mem _ hm)⟩)
            (fun id hm => by
              obtain ⟨pkt, hg, hde⟩ := hnd id (List.mem_cons_of_mem _ hm)
              exact ⟨pkt, list_prefix_getElem?_eq_some (π.stepAction_sent_prefix k u a) hg, hde⟩)
          intro pkt hm
          cases a with
          | crash _ => exact hu pkt hm
          | tick p =>
            rw [ObjectProtocol.stepAction_tick, ObjectState.applyOut_sent] at hm
            rcases List.mem_append.mp hm with h1 | h2
            · exact hu pkt h1
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2
              exact ⟨fun hpE => (hnt p hpE).1 List.mem_cons_self, Nat.lt_succ_self k⟩
          | propose p w =>
            rw [ObjectProtocol.stepAction_propose, ObjectState.applyOut_sent] at hm
            rcases List.mem_append.mp hm with h1 | h2
            · exact hu pkt h1
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2
              exact ⟨fun hpE => (hnt p hpE).2 w List.mem_cons_self, Nat.lt_succ_self k⟩
          | deliver id =>
            obtain ⟨pkt₀, hg₀, hde₀⟩ := hnd id List.mem_cons_self
            rw [ObjectProtocol.stepAction_deliver_some π hg₀, ObjectState.applyOut_sent] at hm
            rcases List.mem_append.mp hm with h1 | h2
            · exact hu pkt h1
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2
              exact ⟨hde₀, Nat.lt_succ_self k⟩
      exact hgo (r.events k) (r.stateBefore π k) (fun p hp => hsync.no_step_faulty p hp k)
        (fun id hm => obj_eFaultySync_deliver_dest_not_mem hΔ hsync k id hm)
        (fun pkt hm => ⟨(ih (by omega) pkt hm).1, Nat.lt_succ_of_lt (ih (by omega) pkt hm).2⟩)
  have hloc2 := obj_stepList_delivCrash_local π (2 * Δ) pStar hen2.1 hds2 hpre2
  have htk2_ret :
      (π.stepList (2 * Δ) (π.stepList (2 * Δ) (r.stateBefore π (2 * Δ)) ds2) ts2).returned pStar =
        (objStepSoloAt π pStar vStar tProp propFirst (2 * Δ)
          (let s := π.stepList (2 * Δ) (r.stateBefore π (2 * Δ)) ds2
           (s.proc pStar, (sentBy s.sent pStar).map Prod.snd, s.proposed pStar,
             s.returned pStar))).2.2.2 := by
    by_cases ht : 2 * Δ = tProp
    · exact (hpf_eq2Δ ht.symm).2.2.2
    · have hnop : ∀ w, .propose pStar w ∉ ts2 := fun w hm =>
        ht (hunique_prop (2 * Δ) pStar w (hev2 ▸ List.mem_append_right ds2 hm)).1
      have htk := obj_stepList_tick_only_proc π (2 * Δ) pStar
        (s := π.stepList (2 * Δ) (r.stateBefore π (2 * Δ)) ds2)
        (hts_nod ts2 hts2) hnop (hts2_cnt pStar hpStar)
      simpa only [objStepSoloAt_eq, ht, ↓reduceIte] using htk.2.2.2
  refine ⟨tProp, propFirst, keys1, keys2, fun q hq => ⟨(hkeys1_ok q hq).1, (hkeys1_ok q hq).2.1⟩,
    ?_, hloc2.2.2.2.2.1, ?_, ?_⟩
  · intro q hq
    have hm := hr2_go (Δ - 1) (by omega) q hq
    rwa [show Δ - 1 + 1 = Δ by omega, show Δ + Δ = 2 * Δ by omega] at hm
  · intro sj hsj
    obtain ⟨id, pkt, hby, hdest, _⟩ := hloc2.2.2.2.2.2 sj hsj
    obtain ⟨hget, hsrc⟩ := sentBy_getElem?_spec hby
    have hsrcE : sj.1 ∉ E :=
      hsrc ▸ (hpkts2 (2 * Δ) (Nat.le_refl _) pkt (List.mem_of_getElem? hget)).1
    have hlt2 : pkt.sendTime < 2 * Δ :=
      (hpkts2 (2 * Δ) (Nat.le_refl _) pkt (List.mem_of_getElem? hget)).2
    have hid_mem : .deliver id ∈ r.events (2 * Δ) := by
      obtain ⟨a, ha_ds, hmap⟩ := List.mem_filterMap.mp
        (show sj ∈ objExtractDelivKeys (r.stateBefore π (2 * Δ)) pStar ds2 from hsj)
      cases a with
      | tick _ | crash _ | propose _ _ => simp at hmap
      | deliver id' =>
        cases hg' : (r.stateBefore π (2 * Δ)).sent[id']? with
        | none => simp [hg'] at hmap
        | some pkt' =>
          simp only [hg'] at hmap
          split at hmap
          · obtain ⟨j', hj'_idx, hj'_get⟩ := objFindIdIdx_sentBy_eq hg'
            rw [hj'_idx] at hmap; simp only [Option.map_some, Option.some.injEq] at hmap
            have hby' : (sentBy (r.stateBefore π (2 * Δ)).sent sj.1)[sj.2]? =
                some (id', pkt') := by rw [← hmap]; exact hj'_get
            rw [hby] at hby'; injection hby' with heq'; injection heq' with hid_eq _
            rw [hid_eq]; exact hev2 ▸ List.mem_append_left ts2 ha_ds
          · cases hmap
    obtain ⟨pkt'', hg'', hmul⟩ := hsync.deliver_exact_round (2 * Δ) id hid_mem
    rw [hget] at hg''; injection hg'' with heq''; subst heq''
    have hround1 : roundOf Δ pkt.sendTime = 1 := by
      have h1 := Nat.eq_of_mul_eq_mul_right hΔ hmul.symm; omega
    have hgeΔ : Δ ≤ pkt.sendTime := by
      have hdm := Nat.div_add_mod pkt.sendTime Δ
      rw [show pkt.sendTime / Δ = 1 from hround1, Nat.mul_one] at hdm; omega
    exact ⟨hsrcE, id, pkt, hby, hdest, hgeΔ, hlt2⟩
  · dsimp only at htk2_ret ⊢
    rw [ObjectRun.stateAfter_eq, hev2, ObjectProtocol.stepList_append,
      htk2_ret, hloc2.1, hloc2.2.1, hloc2.2.2.1, hloc2.2.2.2.1]

end Papers.arxiv_2505_03627
