module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Kucherov, Yakov Nekrich, "Online
   computation of normalized substring complexity", arXiv:2510.16454,
   https://arxiv.org/abs/2510.16454. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16454.PingPongValid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Atomic Step Preservation for `PingPongTree`

Proves `NodeInv` preservation under `popExtreme`, `pushCanon` (with slack decrement), `moveOne`,
`moveMany`, and `advanceSelf`.

## Main definitions
* `PPNode.ActiveMid`: intermediate loop invariant for `moveMany r`.

## Main results
* `PPNode.popExtreme_nodeInv`: `popExtreme` preserves `NodeInv` in all modes.
* `PPNode.pushCanon_locked`: `pushCanon` preserves locked invariants while decrementing slack.
* `PPNode.moveOne_activeMid`: each `moveOne` decrements residual slack `r + 1 ↦ r`.
* `PPNode.advanceSelf_nodeInv`: `advanceSelf` resolves a depth-0 pending insertion in `O(H)` steps.
-/

namespace Papers.arxiv_2510_16454

public section

namespace PPNode

/-! ### `popExtreme` Leaf-Tag Subset and `NodeInv` Preservation -/

lemma popExtreme_leafEntries_subset : ∀ {h : ℕ} (t : PPNode h) (baseTag : ℕ) (popMax : Bool)
    (pos : Array (ℕ × ℕ)) {e opt' pos' st},
    popExtreme t baseTag popMax pos = some (e, opt', pos', st) →
    ∀ t', opt' = some t' →
      ∀ tag es', (tag, es') ∈ t'.leafEntries → ∃ es, (tag, es) ∈ t.leafEntries
  | 0, leaf es, _, popMax, _, _, _, _, _, hpop, t', ht', tag, es', hmem => by
    subst ht'
    cases t' with
    | _ =>
      simp only [leafEntries, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      exact ⟨es, by simp [leafEntries]⟩
  | h + 1, branch cnt side job ch, baseTag, popMax, pos, e, opt', pos', st, hpop, t', ht',
    tag, es', hmem => by
    simp only [popExtreme] at hpop
    cases hf : findSlotAll ch popMax with
    | none => simp [hf] at hpop
    | some i =>
      simp only [hf] at hpop
      cases hci : ch i with
      | none => simp [hci] at hpop
      | some child =>
        simp only [hci] at hpop
        cases hpe : popExtreme child (baseTag + i.val * 32 ^ h) popMax pos with
        | none => simp [hpe] at hpop
        | some r =>
          rcases r with ⟨e0, child', pos1, st1⟩
          simp only [hpe] at hpop
          cases hzero : (cnt - 1 == 0)
          · simp only [hzero, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
              Prod.mk.injEq] at hpop
            rw [← hpop.2.1] at ht'; injection ht' with ht_eq; subst ht_eq
            simp only [leafEntries, List.mem_flatMap] at hmem
            rcases hmem with ⟨j, _, hj⟩
            by_cases hji : j = i
            · subst hji
              simp only [Function.update_self] at hj
              cases hc' : child' with
              | none => simp [hc'] at hj
              | some c' =>
                simp only [hc', List.mem_map, Prod.mk.injEq] at hj
                rcases hj with ⟨⟨t0, e0'⟩, hmt0, rfl, rfl⟩
                obtain ⟨e_old, he_old⟩ :=
                  popExtreme_leafEntries_subset child _ popMax pos hpe c' hc' t0 e0' hmt0
                exact ⟨e_old, by
                  simp only [leafEntries_branch, List.mem_flatMap]
                  exact ⟨j, List.mem_finRange j, by simpa [hci] using he_old⟩⟩
            · simp only [Function.update_of_ne hji] at hj
              cases hcj : ch j with
              | none => simp [hcj] at hj
              | some tj =>
                simp only [hcj, List.mem_map, Prod.mk.injEq] at hj
                rcases hj with ⟨⟨t0, e0'⟩, hmt0, rfl, rfl⟩
                exact ⟨e0', by
                  simp only [leafEntries_branch, List.mem_flatMap]
                  exact ⟨j, List.mem_finRange j, by simpa [hcj] using hmt0⟩⟩
          · simp only [hzero, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpop
            rw [← hpop.2.1] at ht'; cases ht'

lemma optCnt_le_of_popExtreme {h : ℕ} {t : PPNode h} {baseTag : ℕ} {popMax : Bool}
    {pos : Array (ℕ × ℕ)} {e opt' pos' st}
    (hOk : CntOk t) (hpop : popExtreme t baseTag popMax pos = some (e, opt', pos', st)) :
    optCnt opt' + 1 = t.cntOf ∧ (∀ t', opt' = some t' → CntOk t') := by
  induction h generalizing baseTag pos e pos' st with
  | zero =>
    let l : List ℕ := t
    change popExtreme (leaf l) baseTag popMax pos = _ at hpop
    cases popMax <;> simp only [popExtreme_leaf, ↓reduceIte, Bool.false_eq_true] at hpop
    · cases hl : l with
      | nil => simp [l, hl] at hpop
      | cons a rest =>
        simp only [hl, show t = a :: rest from hl] at hpop ⊢
        split_ifs at hpop with hem
        · simp only [Option.some.injEq, Prod.mk.injEq] at hpop
          rcases hpop with ⟨_, rfl, _, _⟩
          have hr : rest = [] := List.isEmpty_iff.mp hem
          exact ⟨by simp [optCnt_eq, cntOf_leaf, hr], fun _ h => by cases h⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at hpop
          rcases hpop with ⟨_, rfl, _, _⟩
          have hr : rest ≠ [] := by intro h; exact hem (List.isEmpty_iff.mpr h)
          exact ⟨by simp [optCnt_eq, cntOf_leaf], fun t' ht' => by
            injection ht' with ht'; subst ht'; exact hr⟩
    · cases hrev : l.reverse with
      | nil => simp [l, hrev] at hpop
      | cons a revRest =>
        have ht_eq : l = revRest.reverse ++ [a] := by
          have := congrArg List.reverse hrev; simpa using this
        simp only [l, hrev] at hpop
        split_ifs at hpop with hem
        · simp only [Option.some.injEq, Prod.mk.injEq] at hpop
          rcases hpop with ⟨_, rfl, _, _⟩
          have hr : revRest.reverse = [] := List.isEmpty_iff.mp hem
          exact ⟨by simp [optCnt_eq, cntOf_leaf, show (t : List ℕ) =
            revRest.reverse ++ [a] from ht_eq, hr],
            fun _ h => by cases h⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at hpop
          rcases hpop with ⟨_, rfl, _, _⟩
          have hr : revRest.reverse ≠ [] := by intro h; exact hem (List.isEmpty_iff.mpr h)
          exact ⟨by simp [optCnt_eq, cntOf_leaf, show (t : List ℕ) =
            revRest.reverse ++ [a] from ht_eq],
            fun t' ht' => by injection ht' with ht'; subst ht'; exact hr⟩
  | succ h ih =>
    rcases t with ⟨cnt, side, job, ch⟩
    rcases hOk with ⟨hcnt_eq, hcnt_pos, hch_ok⟩
    simp only [popExtreme_branch] at hpop
    cases hf : findSlotAll ch popMax with
    | none => simp [hf] at hpop
    | some i =>
      simp only [hf] at hpop
      cases hci : ch i with
      | none => simp [hci] at hpop
      | some child =>
        simp only [hci] at hpop
        cases hpe : popExtreme child (baseTag + i.val * 32 ^ h) popMax pos with
        | none => simp [hpe] at hpop
        | some r =>
          rcases r with ⟨e0, child', pos1, st1⟩
          simp only [hpe] at hpop
          obtain ⟨hcdiff, hcok'⟩ := ih (hch_ok i child hci) hpe
          have hall_upd : allCnt (Function.update ch i child') + 1 = cnt := by
            have h1 := allCnt_update ch i child'
            simp only [optCnt_eq, hci] at h1
            change allCnt (Function.update ch i child') + child.cntOf =
              allCnt ch + optCnt child' at h1
            omega
          cases hzero : (cnt - 1 == 0)
          · simp only [hzero, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
              Prod.mk.injEq] at hpop
            rcases hpop with ⟨_, rfl, _, _⟩
            have hcnz : cnt - 1 ≠ 0 := by intro h; simp [h] at hzero
            refine ⟨by simp [optCnt_eq, cntOf_branch]; omega, fun t' ht' => ?_⟩
            injection ht' with ht'; subst ht'
            refine ⟨by omega, by omega, fun j tj hjt => ?_⟩
            by_cases hji : j = i
            · subst hji; simp only [Function.update_self] at hjt; exact hcok' tj hjt
            · simp only [Function.update_of_ne hji] at hjt; exact hch_ok j tj hjt
          · simp only [hzero, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpop
            rcases hpop with ⟨_, rfl, _, _⟩
            have hcz : cnt - 1 = 0 := beq_iff_eq.mp hzero
            exact ⟨by simp [optCnt_eq, cntOf_branch]; omega, fun _ h => by cases h⟩

/-- **`popExtreme` preserves `NodeInv` unconditionally** across both `.normal` and `.locked`! -/
theorem popExtreme_nodeInv : ∀ {h : ℕ} {mode : PPMode} {pend : Option (ℕ × ℕ)}
    {t : PPNode h} {baseTag : ℕ} {popMax : Bool} {pos : Array (ℕ × ℕ)} {e opt' pos' st},
    NodeInv mode pend t →
    popExtreme t baseTag popMax pos = some (e, opt', pos', st) →
    ∀ t', opt' = some t' → NodeInv mode pend t'
  | 0, _, _, leaf es, _, popMax, _, _, _, _, _, hinv, hpop, t', ht' => by
    obtain ⟨hdiff, hok'⟩ := optCnt_le_of_popExtreme hinv.1 hpop
    rw [ht'] at hdiff
    have h1 : t'.length + 1 = es.length := hdiff
    have h2 : es.length ≤ ppCap 0 := hinv.2
    exact ⟨hok' t' ht', by omega⟩
  | h + 1, mode, pend, branch cnt side job ch, baseTag, popMax, pos, e, opt', pos', st,
    hinv, hpop, t', ht' => by
    obtain ⟨hdiff, hok'⟩ := optCnt_le_of_popExtreme hinv.cntOk hpop
    have hok_t' := hok' t' ht'
    simp only [popExtreme_branch] at hpop
    cases hf : findSlotAll ch popMax with
    | none => simp [hf] at hpop
    | some i =>
      simp only [hf] at hpop
      cases hci : ch i with
      | none => simp [hci] at hpop
      | some child =>
        simp only [hci] at hpop
        cases hpe : popExtreme child (baseTag + i.val * 32 ^ h) popMax pos with
        | none => simp [hpe] at hpop
        | some r =>
          rcases r with ⟨e0, child', pos1, st1⟩
          simp only [hpe] at hpop
          cases hzero : (cnt - 1 == 0)
          · simp only [hzero, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
              Prod.mk.injEq] at hpop
            rw [← hpop.2.1] at ht'; injection ht' with ht_eq; subst ht_eq
            set ch' := Function.update ch i child'
            have hch_ok : ∀ j c, ch j = some c → CntOk c := by
              have hOk0 := hinv.cntOk
              rcases hOk0 with ⟨_, _, hch⟩; exact hch
            obtain ⟨hcdiff, hcok'⟩ := optCnt_le_of_popExtreme (hch_ok i child hci) hpe
            have hopt_le : ∀ j : Fin 32, optCnt (ch' j) ≤ optCnt (ch j) := by
              intro j; by_cases hji : j = i
              · subst hji; simp only [ch', Function.update_self, hci]
                change optCnt child' ≤ child.cntOf; omega
              · simp [ch', hji]
            have hnone_pres : ∀ j : Fin 32, ch j = none → ch' j = none := by
              intro j hj; by_cases hji : j = i
              · subst hji; simp [hci] at hj
              · simp [ch', hji, hj]
            have hchild_inv : ∀ (m : PPMode) (p : Option (ℕ × ℕ)) (j : Fin 32) (c' : PPNode h),
                (∀ c, ch j = some c → NodeInv m p c) → ch' j = some c' → NodeInv m p c' := by
              intro m p j c' hprev hcj'
              by_cases hji : j = i
              · subst hji; simp only [ch', Function.update_self] at hcj'
                exact popExtreme_nodeInv (hprev child hci) hpe c' hcj'
              · simp only [ch', Function.update_of_ne hji] at hcj'
                exact hprev c' hcj'
            cases mode with
            | locked hA sideA movedA slack q =>
              rcases hinv with ⟨hh, hm, hsl, _, rfl, rfl, hright, hleft⟩
              refine ⟨hh, hm, hsl, hok_t', rfl, rfl, fun d => hnone_pres _ (hright d), fun d => ?_⟩
              obtain ⟨hbd, hc⟩ := hleft d
              refine ⟨by have := hopt_le (halfSlot false d); omega, fun c' hc' => ?_⟩
              have hne_none : ch (halfSlot false d) ≠ none := by
                intro h0; have := hnone_pres _ h0; simp [this] at hc'
              cases hcold : ch (halfSlot false d) with
              | none => exact absurd hcold hne_none
              | some cold =>
                obtain ⟨hna, hex, hcur⟩ := hc cold hcold
                refine ⟨hna, fun he => hchild_inv _ _ _ c' (fun c hc0 => (hc c hc0).2.1 he) hc',
                  fun he => hchild_inv _ _ _ c' (fun c hc0 => (hc c hc0).2.2 he) hc'⟩
            | normal =>
              cases job with
              | none =>
                dsimp only at hok_t' ⊢
                rcases hinv with ⟨_, hcap, hother, hside⟩
                refine ⟨hok_t', by omega, fun d => hnone_pres _ (hother d), fun d => ?_⟩
                obtain ⟨hbd, hc⟩ := hside d
                exact ⟨by have := hopt_le (halfSlot side d); omega,
                  fun c' hc' => hchild_inv _ _ _ c' hc hc'⟩
              | some j =>
                rcases hinv with ⟨_, hcap, hpos, hmov, hwork, hfr, hsrc, hdst⟩
                have hins_bd : 15 * (j.ins + if isPendingRoot pend then 1 else 0) + 1 ≤
                    ppCap (h + 1) := by
                  split_ifs at hwork ⊢ <;> omega
                have hdst_lt_half : ∀ d : Fin 16,
                    optCnt (ch' (halfSlot (!side) d)) < ppCap h / 2 := by
                  intro d
                  have h1 := (hdst d).1
                  have h2 := hopt_le (halfSlot (!side) d)
                  have hcap_succ : ppCap (h + 1) = 2 * ppCap h := by simp [ppCap_eq, pow_succ]; ring
                  have hhits := slotHits_le_of_eq h side d.val j.moved (by omega)
                  have hlt := (active_ins_bounds hins_bd).2
                  omega
                by_cases hfin : (findSlotInHalf ch' side true).isNone = true
                · -- Source half became empty: `popExtreme` flipped to `!side, none`!
                  simp only [hfin, ↓reduceIte] at hok_t' ⊢
                  have hside_empty : ∀ d : Fin 16, ch' (halfSlot side d) = none :=
                    (findSlotInHalf_eq_none_iff ch' side true).mp
                      (Option.isNone_iff_eq_none.mp hfin)
                  refine ⟨hok_t', by omega, fun d => by simpa using hside_empty d, fun d => ?_⟩
                  refine ⟨by have := hdst_lt_half d; omega, fun c' hc' => ?_⟩
                  have hne_none : ch (halfSlot (!side) d) ≠ none := by
                    intro h0; have := hnone_pres _ h0; simp [this] at hc'
                  cases hcold : ch (halfSlot (!side) d) with
                  | none => exact absurd hcold hne_none
                  | some cold =>
                    obtain ⟨hna, hex, hcur⟩ := (hdst d).2 cold hcold
                    rcases trichotomy_block side (slotOf h side j.moved / 16 ^ h) d.val with
                      ha | heq | he
                    · exact absurd ha hna
                    · exact NodeInv.locked_to_normal
                        (hchild_inv _ _ _ c' (fun c hc0 => (hdst d).2 c hc0 |>.2.2 heq) hc')
                    · exact hchild_inv _ _ _ c' (fun c hc0 => (hdst d).2 c hc0 |>.2.1 he) hc'
                · -- Source half still non-empty: stays active on `side, some j`!
                  have hfin_f : (findSlotInHalf ch' side true).isNone = false :=
                    Bool.eq_false_iff.mpr hfin
                  simp only [hfin_f, Bool.false_eq_true, ↓reduceIte] at hok_t' ⊢
                  have hsrc_pos : 0 < halfCnt ch' side := by
                    cases hf' : findSlotInHalf ch' side true with
                    | none => simp [hf'] at hfin
                    | some d0 =>
                      obtain ⟨hsome, _⟩ := findSlotInHalf_spec ch' side true hf'
                      cases hc0 : ch' (halfSlot side d0) with
                      | none => simp [hc0] at hsome
                      | some c0 =>
                        rcases hok_t' with ⟨_, _, hch'_ok⟩
                        have hcp := cntOf_pos_of_cntOk (hch'_ok _ c0 hc0)
                        have hle : optCnt (ch' (halfSlot side d0)) ≤ halfCnt ch' side := by
                          rw [halfCnt_eq_sum]
                          exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
                            (List.mem_map.mpr ⟨d0, List.mem_finRange d0, rfl⟩)
                        simp only [optCnt_eq, hc0] at hle; omega
                  have hhalf_le : halfCnt ch' side ≤ halfCnt ch side := by
                    rw [halfCnt_eq_sum, halfCnt_eq_sum]
                    have haux : ∀ (l : List (Fin 16)),
                        (l.map fun d => optCnt (ch' (halfSlot side d))).sum ≤
                          (l.map fun d => optCnt (ch (halfSlot side d))).sum := by
                      intro l
                      induction l with
                      | nil => simp
                      | cons a rest ihr =>
                        simp only [List.map_cons, List.sum_cons]
                        have := hopt_le (halfSlot side a); omega
                    exact haux (List.finRange 16)
                  have hfr' : MoveFrontier side j ch' := by
                    refine ⟨hfr.1, fun d tc htc tag0 es0 hmt0 => ?_⟩
                    by_cases hdi : halfSlot (!side) d = i
                    · rw [hdi] at htc
                      simp only [ch', Function.update_self] at htc
                      obtain ⟨e_old, he_old⟩ :=
                        popExtreme_leafEntries_subset child _ popMax pos hpe tc htc tag0 es0 hmt0
                      exact hfr.2 d child (hdi ▸ hci) tag0 e_old he_old
                    · simp only [ch', Function.update_of_ne hdi] at htc
                      exact hfr.2 d tc htc tag0 es0 hmt0
                  refine ⟨hok_t', by omega, hsrc_pos, hmov, by omega, hfr', fun d => ?_,
                    fun d => ?_⟩
                  · exact ⟨by have := hopt_le (halfSlot side d); have := (hsrc d).1; omega,
                      fun c' hc' => hchild_inv _ _ _ c' (hsrc d).2 hc'⟩
                  · refine ⟨by have := hopt_le (halfSlot (!side) d); have := (hdst d).1; omega,
                      fun c' hc' => ?_⟩
                    have hne_none : ch (halfSlot (!side) d) ≠ none := by
                      intro h0; have := hnone_pres _ h0; simp [this] at hc'
                    cases hcold : ch (halfSlot (!side) d) with
                    | none => exact absurd hcold hne_none
                    | some cold =>
                      obtain ⟨hna, hex, hcur⟩ := (hdst d).2 cold hcold
                      exact ⟨hna,
                        fun he => hchild_inv _ _ _ c' (fun c hc0 => (hdst d).2 c hc0 |>.2.1 he) hc',
                        fun he => hchild_inv _ _ _ c' (fun c hc0 => (hdst d).2 c hc0 |>.2.2 he) hc'⟩
          · simp only [hzero, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpop
            rw [← hpop.2.1] at ht'; cases ht'

/-! ### `pushCanon` Locked Preservation (Slack Decrement by 1) -/

/-- Helper: decomposing `canonTagLeft (h + 1) (idx % 16^(h+1))` into top digit `< 16` and
remainder `canonTagLeft h (idx % 16^h)`. -/
lemma canonTagLeft_div_mod (h idx : ℕ) :
    let sub := canonTagLeft (h + 1) (idx % 16 ^ (h + 1))
    sub / 32 ^ h = (idx / 16 ^ h) % 16 ∧
    sub % 32 ^ h = canonTagLeft h (idx % 16 ^ h) := by
  have hq : (idx % 16 ^ (h + 1)) / 16 ^ h = (idx / 16 ^ h) % 16 := by
    have h1 : 16 ^ (h + 1) = 16 ^ h * 16 := pow_succ 16 h
    rw [h1, Nat.mod_mul_right_div_self]
  have hr : (idx % 16 ^ (h + 1)) % 16 ^ h = idx % 16 ^ h :=
    Nat.mod_mod_of_dvd idx (Nat.pow_dvd_pow 16 (Nat.le_succ h))
  have hlt : canonTagLeft h (idx % 16 ^ h) < 32 ^ h :=
    canonTagLeft_lt h _ (Nat.mod_lt _ (by positivity))
  simp only [canonTagLeft_succ, hq, hr]
  constructor
  · rw [mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlt, Nat.add_zero]
  · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- **`pushCanon` Locked Preservation Theorem**: pushing at the canonical cursor slot of move
`movedA` into a locked (or empty) height-`h` subtree unconditionally produces a `NodeInv` locked
subtree at `movedA + 1` with slack decremented to `slack - 1`! -/
theorem pushCanon_locked : ∀ {h hA movedA slack q : ℕ} {sideA : Bool}
    {optT : Option (PPNode h)} {baseTag e : ℕ} {toFront : Bool} {pos : Array (ℕ × ℕ)}
    {pend : Option (ℕ × ℕ)},
    h ≤ hA →
    movedA < 2 * ppCap (hA + 1) →
    slack ≤ 16 →
    q = slotOf hA sideA movedA / 16 ^ h →
    optCnt optT < ppCap h →
    (∀ t, optT = some t → NodeInv (.locked hA sideA movedA slack q) pend t) →
    let subTag := canonTagLeft h (slotOf hA sideA movedA % 16 ^ h)
    let r := pushCanon optT baseTag subTag e toFront pos
    r.1.cntOf = optCnt optT + 1 ∧
    NodeInv (.locked hA sideA (movedA + 1) (slack - 1) q) pend r.1
  | 0, _, _, _, _, _, none, _, _, toFront, _, _, _, _, _, _, _, _ => by
    refine ⟨by cases toFront <;> simp [pushCanon_leaf, cntOf_leaf, optCnt_eq],
      ⟨by cases toFront <;> simp [pushCanon_leaf, cntOk_leaf_iff],
       by cases toFront <;> simp [pushCanon_leaf, ppCap_eq]⟩⟩
  | 0, _, _, _, _, _, some (leaf es), _, _, toFront, _, _, _, _, _, _, hcap, _ => by
    have hlen : es.length < ppCap 0 := hcap
    refine ⟨by cases toFront <;> simp [pushCanon_leaf, cntOf_leaf, optCnt_eq],
      ⟨by cases toFront <;> simp [pushCanon_leaf, cntOk_leaf_iff],
       by cases toFront <;> simp [pushCanon_leaf, List.length_append] <;> omega⟩⟩
  | h + 1, hA, movedA, slack, q, sideA, optT, baseTag, e, toFront, pos, pend,
    hh, hm, hsl, hq, hcap, hinv => by
    set s0 := slotOf hA sideA movedA
    set subTag := canonTagLeft (h + 1) (s0 % 16 ^ (h + 1))
    obtain ⟨hsub_div, hsub_mod⟩ := canonTagLeft_div_mod h s0
    have hd_lt : (s0 / 16 ^ h) % 16 < 16 := Nat.mod_lt _ (by omega)
    set dCur : Fin 16 := ⟨(s0 / 16 ^ h) % 16, hd_lt⟩
    set iSlot : Fin 32 := ⟨(subTag / 32 ^ h) % 32, Nat.mod_lt _ (by omega)⟩
    have hi_eq : iSlot = halfSlot false dCur := by
      ext
      rw [halfSlot_val_false]
      change (subTag / 32 ^ h) % 32 = (s0 / 16 ^ h) % 16
      rw [hsub_div]
      exact Nat.mod_eq_of_lt (by omega)
    have hqd_cur : 16 * q + dCur.val = s0 / 16 ^ h := by
      have hdiv : q = (s0 / 16 ^ h) / 16 := by
        rw [hq, pow_succ, Nat.div_div_eq_div_mul]
      rw [hdiv]; exact Nat.div_add_mod (s0 / 16 ^ h) 16
    have hhit_self : slotHits hA sideA (h + 1) q (movedA + 1) =
        slotHits hA sideA (h + 1) q movedA + 1 := by
      rw [slotHits_succ]
      simp only [show slotOf hA sideA movedA / 16 ^ (h + 1) = q from hq.symm, ↓reduceIte]
    have hcur_mono : if sideA then s0 / 16 ^ h ≤ slotOf hA sideA (movedA + 1) / 16 ^ h
        else slotOf hA sideA (movedA + 1) / 16 ^ h ≤ s0 / 16 ^ h := by
      have hm1 := slotOf_mono (h := hA) sideA (Nat.le_succ movedA)
      cases sideA <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm1 ⊢ <;>
        exact Nat.div_le_div_right hm1
    set curNew := slotOf hA sideA (movedA + 1) / 16 ^ h
    -- Prove uniform step for both `optT = none` and `optT = some (branch ...)`!
    cases optT with
    | none =>
      have ih := pushCanon_locked (h := h) (hA := hA) (movedA := movedA) (slack := 0)
        (q := 16 * q + dCur.val) (sideA := sideA) (optT := none)
        (baseTag := baseTag + iSlot.val * 32 ^ h) (e := e) (toFront := toFront) (pos := pos)
        (pend := childPend h pend iSlot) (by omega) hm (by omega) hqd_cur
        (by simp [optCnt_eq, ppCap_eq]) (fun _ h0 => by cases h0)
      dsimp only at ih
      rcases hr0 : pushCanon (h := h) none (baseTag + iSlot.val * 32 ^ h)
          (canonTagLeft h (s0 % 16 ^ h)) e toFront pos with ⟨c0, pos0, st0⟩
      rw [hr0] at ih
      dsimp only at ih
      rcases ih with ⟨ih_cnt, ih_inv⟩
      set ch' := Function.update (fun _ : Fin 32 => (none : Option (PPNode h))) iSlot (some c0)
      have hall1 : allCnt ch' = 1 := by
        have h1 := allCnt_update (fun _ : Fin 32 => (none : Option (PPNode h))) iSlot (some c0)
        have h0 : allCnt (fun _ : Fin 32 => (none : Option (PPNode h))) = 0 := by
          rw [allCnt_eq_sum]; simp [optCnt_eq]
        simp only [h0, optCnt_eq, ih_cnt] at h1
        change allCnt ch' + 0 = 0 + (0 + 1) at h1; omega
      have hok' : CntOk (branch 1 false none ch') := by
        refine ⟨hall1.symm, by omega, fun j tj hjt => ?_⟩
        by_cases hji : j = iSlot
        · subst hji; simp only [ch', Function.update_self, Option.some.injEq] at hjt
          exact hjt ▸ ih_inv.cntOk
        · simp [ch', hji] at hjt
      dsimp only; rw [pushCanon_branch]; dsimp only
      have hsub_mod' : subTag % 32 ^ h = canonTagLeft h (s0 % 16 ^ h) := hsub_mod
      rw [show (⟨subTag / 32 ^ h % 32, Nat.mod_lt _ (by omega)⟩ : Fin 32) = iSlot from rfl,
        hsub_mod', hr0]
      dsimp only
      refine ⟨by simp [cntOf_branch, optCnt_eq], hh, by omega, by omega, hok', rfl, rfl,
        ?_, fun d => ?_⟩
      · intro d
        have hne : halfSlot true d ≠ iSlot := by
          rw [hi_eq]; exact (halfSlot_ne_neg false dCur d).symm
        simp [hne]
      · by_cases hd : d = dCur
        · subst hd
          have hs_eq : halfSlot false dCur = iSlot := hi_eq.symm
          have hhit_d : slotHits hA sideA h (16 * q + dCur.val) (movedA + 1) =
              slotHits hA sideA h (16 * q + dCur.val) movedA + 1 := by
            rw [slotHits_succ]
            simp only [show slotOf hA sideA movedA / 16 ^ h = 16 * q + dCur.val from hqd_cur.symm,
              ↓reduceIte]
          refine ⟨by simp only [hs_eq, Function.update_self, optCnt_eq, ih_cnt, hhit_d,
            hhit_self]; omega,
            fun c hc => ?_⟩
          simp only [hs_eq, Function.update_self, Option.some.injEq] at hc; subst hc
          rw [hs_eq]
          refine ⟨?_, fun _ => NodeInv.locked_to_normal ih_inv,
            fun _ => NodeInv.mono_slack (Nat.zero_le _) (by omega) ih_inv⟩
          cases sideA <;> simp only [blockAhead_eq, Bool.false_eq_true,
            ↓reduceIte] at hcur_mono ⊢ <;>
            omega
        · have hne : halfSlot false d ≠ iSlot := by
            rw [hi_eq]; intro heq; exact hd (halfSlot_injective false heq)
          simp only [Function.update_of_ne hne, optCnt_eq]
          exact ⟨Nat.zero_le _, fun _ h0 => by cases h0⟩
    | some t =>
      rcases t with ⟨cnt, side, job, ch⟩
      rcases hinv _ rfl with ⟨_, _, _, hOk, rfl, rfl, hright, hleft⟩
      have hc_cap : optCnt (ch iSlot) < ppCap h := by
        rw [hi_eq]
        have hlt := locked_child_lt_half_cap (Nat.lt_of_succ_le hh)
          (by omega) hsl dCur (hleft dCur).1
        omega
      have hc_inv : ∀ t, ch iSlot = some t →
          NodeInv (.locked hA sideA movedA slack (16 * q + dCur.val))
            (childPend h pend iSlot) t := by
        rw [hi_eq]; intro t ht
        exact (hleft dCur).2 t ht |>.2.2 hqd_cur
      have ih := pushCanon_locked (h := h) (hA := hA) (movedA := movedA) (slack := slack)
        (q := 16 * q + dCur.val) (sideA := sideA) (optT := ch iSlot)
        (baseTag := baseTag + iSlot.val * 32 ^ h) (e := e) (toFront := toFront) (pos := pos)
        (pend := childPend h pend iSlot) (by omega) hm hsl hqd_cur hc_cap hc_inv
      dsimp only at ih
      rcases hr0 : pushCanon (h := h) (ch iSlot) (baseTag + iSlot.val * 32 ^ h)
          (canonTagLeft h (s0 % 16 ^ h)) e toFront pos with ⟨c0, pos0, st0⟩
      rw [hr0] at ih
      dsimp only at ih
      rcases ih with ⟨ih_cnt, ih_inv⟩
      set ch' := Function.update ch iSlot (some c0)
      have hall_upd : allCnt ch' = cnt + 1 := by
        rcases hOk with ⟨hcnt_all, _, _⟩
        have h1 := allCnt_update ch iSlot (some c0)
        simp only [optCnt_eq, ih_cnt] at h1
        change allCnt ch' + optCnt (ch iSlot) = allCnt ch + (optCnt (ch iSlot) + 1) at h1
        omega
      have hok' : CntOk (branch (cnt + 1) false none ch') := by
        rcases hOk with ⟨_, _, hch_ok⟩
        refine ⟨hall_upd.symm, by omega, fun j tj hjt => ?_⟩
        by_cases hji : j = iSlot
        · subst hji; simp only [ch', Function.update_self, Option.some.injEq] at hjt
          exact hjt ▸ ih_inv.cntOk
        · simp only [ch', Function.update_of_ne hji] at hjt; exact hch_ok j tj hjt
      dsimp only; rw [pushCanon_branch]; dsimp only
      have hsub_mod' : subTag % 32 ^ h = canonTagLeft h (s0 % 16 ^ h) := hsub_mod
      rw [show (⟨subTag / 32 ^ h % 32, Nat.mod_lt _ (by omega)⟩ : Fin 32) = iSlot from rfl,
        hsub_mod', hr0]
      dsimp only
      refine ⟨by simp [cntOf_branch, optCnt_eq], hh, by omega, by omega, hok', rfl, rfl,
        ?_, fun d => ?_⟩
      · intro d
        have hne : halfSlot true d ≠ iSlot := by
          rw [hi_eq]; exact (halfSlot_ne_neg false dCur d).symm
        simp [hne, hright d]
      · by_cases hd : d = dCur
        · subst hd
          have hs_eq : halfSlot false dCur = iSlot := hi_eq.symm
          have hhit_d : slotHits hA sideA h (16 * q + dCur.val) (movedA + 1) =
              slotHits hA sideA h (16 * q + dCur.val) movedA + 1 := by
            rw [slotHits_succ]
            simp only [show slotOf hA sideA movedA / 16 ^ h = 16 * q + dCur.val from hqd_cur.symm,
              ↓reduceIte]
          have hbd0 := (hleft dCur).1
          refine ⟨by
            rw [hs_eq] at hbd0
            simp only [hs_eq, Function.update_self, optCnt_eq, ih_cnt, hhit_d, hhit_self]
            simp only [optCnt_eq] at hbd0; omega,
            fun c hc => ?_⟩
          simp only [hs_eq, Function.update_self, Option.some.injEq] at hc; subst hc
          rw [hs_eq]
          refine ⟨?_, fun _ => NodeInv.locked_to_normal ih_inv, fun _ => ih_inv⟩
          cases sideA <;> simp only [blockAhead_eq, Bool.false_eq_true,
            ↓reduceIte] at hcur_mono ⊢ <;>
            omega
        · have hne : halfSlot false d ≠ iSlot := by
            rw [hi_eq]; intro heq; exact hd (halfSlot_injective false heq)
          have hbd0 := (hleft d).1
          have hhit_d : slotHits hA sideA h (16 * q + d.val) movedA ≤
              slotHits hA sideA h (16 * q + d.val) (movedA + 1) :=
            slotHits_mono (Nat.le_succ movedA)
          refine ⟨by simp only [Function.update_of_ne hne]; omega, fun c hc => ?_⟩
          simp only [Function.update_of_ne hne] at hc
          obtain ⟨hna_old, hex_old, _⟩ := (hleft d).2 c hc
          have hne_cur : 16 * q + d.val ≠ s0 / 16 ^ h := by
            intro heq; apply hd; ext; omega
          -- Since `ch (halfSlot false d) = some c` and `qd ≠ s0 / 16^h`, it was ALREADY exited!
          have hex_old' : BlockExited sideA (s0 / 16 ^ h) (16 * q + d.val) := by
            rcases trichotomy_block sideA (s0 / 16 ^ h) (16 * q + d.val) with ha | heq | hex
            · exact absurd ha hna_old
            · exact absurd heq hne_cur
            · exact hex
          have hex_new : BlockExited sideA curNew (16 * q + d.val) := by
            cases sideA <;>
              simp only [blockExited_eq, Bool.false_eq_true, ↓reduceIte] at hex_old' hcur_mono ⊢ <;>
              omega
          refine ⟨?_, fun _ => hex_old hex_old', fun heq => ?_⟩
          · cases sideA <;>
              simp only [blockAhead_eq, blockExited_eq, Bool.false_eq_true,
                ↓reduceIte] at hex_new ⊢ <;>
              omega
          · cases sideA <;>
              simp only [blockExited_eq, Bool.false_eq_true, ↓reduceIte] at hex_new <;> omega

/-! ### `ActiveMid`, `moveOne_activeMid`, `moveMany_activeMid`, and `advanceSelf_nodeInv` -/

/-- Loop invariant for `moveMany r` inside `advanceSelf` on a height-`h + 1` branch:
holds for `r = 16` at entry, decrements `r + 1 ↦ r` on each `moveOne`, and collapses to
`NodeInv .normal (some (1, tag))` at `r = 0`! -/
def ActiveMid {h : ℕ} (r : ℕ) (pend : Option (ℕ × ℕ)) : PPNode (h + 1) → Prop
  | branch cnt side none ch =>
    NodeInv .normal pend (branch cnt side none ch)
  | branch cnt side (some j) ch =>
    r ≤ 16 ∧
    CntOk (branch cnt side (some j) ch) ∧
    cnt ≤ ppCap (h + 1) ∧
    0 < halfCnt ch side ∧
    16 * (j.ins + 1) ≤ j.moved + r ∧
    15 * j.ins + 1 ≤ ppCap (h + 1) ∧
    halfCnt ch side + j.moved ≤ ppCap (h + 1) + j.ins ∧
    MoveFrontier side j ch ∧
    (∀ d : Fin 16,
      let s := halfSlot side d
      optCnt (ch s) ≤ ppCap h / 2 + j.ins ∧
      ∀ c, ch s = some c → NodeInv .normal (childPend h pend s) c) ∧
    (let curDigit := slotOf h side j.moved / 16 ^ h
     ∀ d : Fin 16,
       let s := halfSlot (!side) d
       let cp := childPend h pend s
       optCnt (ch s) ≤ slotHits h side h d.val j.moved + j.ins ∧
       ∀ c, ch s = some c →
         ¬ BlockAhead side curDigit d.val ∧
         (BlockExited side curDigit d.val → NodeInv .normal cp c) ∧
         (d.val = curDigit → NodeInv (.locked h side j.moved r d.val) cp c))

lemma ActiveMid.cntOk {h r : ℕ} {pend : Option (ℕ × ℕ)} {t : PPNode (h + 1)}
    (ha : ActiveMid r pend t) : CntOk t := by
  cases t with
  | mk cnt side job ch =>
    cases job with
    | none => exact NodeInv.cntOk ha
    | some _ => exact ha.2.1

lemma ActiveMid.leafCapOk {h r : ℕ} {pend : Option (ℕ × ℕ)} {t : PPNode (h + 1)}
    (ha : ActiveMid r pend t) : LeafCapOk 32 t := by
  cases t with
  | mk cnt side job ch =>
    cases job with
    | none => exact NodeInv.leafCapOk ha
    | some j =>
      rcases ha with ⟨_, _, _, _, _, _, _, _, hsrc, hdst⟩
      intro i c hci
      rcases fin32_eq_halfSlot_side side i with ⟨d, hi⟩ | ⟨d, hi⟩
      · subst hi; exact NodeInv.leafCapOk ((hsrc d).2 c hci)
      · subst hi
        have hc := (hdst d).2 c hci
        rcases trichotomy_block side (slotOf h side j.moved / 16 ^ h) d.val with h1 | h2 | h3
        · exact absurd h1 hc.1
        · exact NodeInv.leafCapOk (hc.2.2 h2)
        · exact NodeInv.leafCapOk (hc.2.1 h3)

lemma ActiveMid.moveFrontier {h r : ℕ} {pend : Option (ℕ × ℕ)} {t : PPNode (h + 1)} :
    ActiveMid r pend t →
    match t with | branch _ side (some j) ch => MoveFrontier side j ch | _ => True := by
  intro ha
  cases t with
  | mk cnt side job ch =>
    cases job with
    | none => trivial
    | some _ => exact ha.2.2.2.2.2.2.2.1

lemma ActiveMid.to_nodeInv_zero {h tag : ℕ} {t : PPNode (h + 1)}
    (ha : ActiveMid 0 (some (1, tag)) t) :
    NodeInv .normal (some (1, tag)) t := by
  cases t with
  | mk cnt side job ch =>
    cases job with
    | none => exact ha
    | some j =>
      rcases ha with ⟨_, hOk, hcap, hpos, hmov, _, hwork, hfr, hsrc, hdst⟩
      have hnr : isPendingRoot (some (1, tag)) = false := rfl
      refine ⟨hOk, hcap, hpos, by omega, by simpa [hnr] using hwork, hfr, fun d => ?_, fun d => ?_⟩
      · exact ⟨by simpa [hnr] using (hsrc d).1, (hsrc d).2⟩
      · refine ⟨by simpa [hnr] using (hdst d).1, fun c hcs => ?_⟩
        obtain ⟨h1, h2, h3⟩ := (hdst d).2 c hcs
        exact ⟨h1, h2, fun he => by simpa [hnr] using h3 he⟩

/-- One atomic `moveOne` step decrements `ActiveMid (r + 1)` to `ActiveMid r` while preserving
`toList`, `cntOf`, and `PosSync`! -/
theorem moveOne_activeMid {h r : ℕ} {pend : Option (ℕ × ℕ)} (t : PPNode (h + 1)) (baseTag : ℕ)
    (pos : Array (ℕ × ℕ))
    (hr : r + 1 ≤ 16)
    (hpend : isPendingRoot pend = false)
    (ha : ActiveMid (r + 1) pend t)
    (hnd : t.toList.Nodup)
    (hsz : ∀ tag es, (tag, es) ∈ t.leafEntries → ∀ idx (hidx : idx < es.length), es[idx] < pos.size)
    (hsync : ∀ tag es, (tag, es) ∈ t.leafEntries →
      ∀ idx (hidx : idx < es.length), pos[es[idx]]? = some (baseTag + tag, idx)) :
    let res := moveOne t baseTag pos
    res.1.toList = t.toList ∧
    res.1.cntOf = t.cntOf ∧
    ActiveMid r pend res.1 ∧
    res.2.1.size = pos.size ∧
    (∀ x, x ∉ t.toList → res.2.1[x]? = pos[x]?) ∧
    (∀ tag es, (tag, es) ∈ res.1.leafEntries →
      ∀ idx (hidx : idx < es.length), res.2.1[es[idx]]? = some (baseTag + tag, idx)) ∧
    res.2.2 ≤ 54 * h + 174 := by
  have hst := moveOne_steps_le t baseTag pos ha.leafCapOk
  have hops := moveOne_toList_posSync t baseTag pos ha.cntOk hnd hsz hsync ha.moveFrontier
  rcases hops with ⟨hlist, hok', hcnt', hpos_sz, hpos_out, hpos_in⟩
  refine ⟨hlist, hcnt', ?_, hpos_sz, hpos_out, hpos_in, hst⟩
  -- Only need to prove `ActiveMid r pend (moveOne t baseTag pos).1`!
  cases t with
  | mk cnt side job ch =>
    cases job with
    | none =>
      exact ha
    | some j =>
      rcases ha with ⟨_, hOk, hcap, hpos, hmov, hins, hwork, hfr, hsrc, hdst⟩
      have hcap_succ : ppCap (h + 1) = 2 * ppCap h := by simp [ppCap_eq, pow_succ]; ring
      have hmoved_lt : j.moved < 2 * ppCap (h + 1) := hfr.1
      rw [moveOne_eq]; dsimp only
      cases hf : findSlotInHalf ch side (!side) with
      | none =>
        -- Impossible since `0 < halfCnt ch side`!
        exfalso
        have hall := (findSlotInHalf_eq_none_iff ch side (!side)).mp hf
        have h0 : halfCnt ch side = 0 := by rw [halfCnt_eq_sum]; simp [hall, optCnt_eq]
        omega
      | some d =>
        dsimp only
        obtain ⟨hd_some, _⟩ := findSlotInHalf_spec ch side (!side) hf
        set srcSlot := halfSlot side d
        cases hcs : ch srcSlot with
        | none => simp [srcSlot, hcs] at hd_some
        | some srcChild =>
          dsimp only
          cases hpe : popExtreme srcChild (baseTag + srcSlot.val * 32 ^ h) (!side) pos with
          | none =>
            exfalso
            have hsrc_ok := ((hsrc d).2 srcChild hcs).cntOk
            have hne := toList_ne_nil_of_cntOk hsrc_ok
            -- `popExtreme` always succeeds on `CntOk`!
            have hspec := popExtreme_spec srcChild (baseTag + srcSlot.val * 32 ^ h) (!side) pos
              hsrc_ok
              (fun tag es hmt idx hidx => hsz (srcSlot.val * 32 ^ h + tag) es (by
                simp only [leafEntries_branch, List.mem_flatMap]
                exact ⟨srcSlot, List.mem_finRange srcSlot, by simpa [hcs] using hmt⟩) idx hidx)
              (by
                have hsp := flatMap_finRange_split (fun k => optToList (ch k)) srcSlot
                have hnd' : ((List.finRange 32).flatMap fun k => optToList (ch k)).Nodup := hnd
                rw [hsp, List.nodup_append, List.nodup_append] at hnd'
                simpa [optToList_eq, hcs] using hnd'.1.2.1)
              (fun tag es hmt idx hidx => by
                simpa [Nat.add_assoc] using hsync (srcSlot.val * 32 ^ h + tag) es (by
                  simp only [leafEntries_branch, List.mem_flatMap]
                  exact ⟨srcSlot, List.mem_finRange srcSlot, by simpa [hcs] using hmt⟩) idx hidx)
            rcases hspec with ⟨_, _, _, _, hsome, _⟩
            simp [hsome] at hpe
          | some rpop =>
            rcases rpop with ⟨e, srcChild', pos1, st1⟩
            dsimp only
            set ch1 := Function.update ch srcSlot srcChild'
            set cIdx := slotOf h side j.moved
            have hcIdx_lt : cIdx < 16 ^ (h + 1) := slotOf_lt h side j.moved hmoved_lt
            have hq_lt : cIdx / 16 ^ h < 16 := by
              rw [Nat.div_lt_iff_lt_mul (by positivity)]
              simpa [pow_succ, mul_comm] using hcIdx_lt
            set dstDigit : Fin 16 := ⟨(cIdx / 16 ^ h) % 16, Nat.mod_lt _ (by omega)⟩
            have hdstD_val : dstDigit.val = cIdx / 16 ^ h := Nat.mod_eq_of_lt hq_lt
            set dstSlot := halfSlot (!side) dstDigit
            have hne_slots : dstSlot ≠ srcSlot := (halfSlot_ne_neg side d dstDigit).symm
            have hch1_dst : ch1 dstSlot = ch dstSlot := Function.update_of_ne hne_slots _ _
            set dstSubTag := canonTagLeft h (cIdx % 16 ^ h)
            have hdst_cap : optCnt (ch1 dstSlot) < ppCap h := by
              rw [hch1_dst]
              have h1 := (hdst dstDigit).1
              have h2 := slotHits_le_of_eq h side dstDigit.val j.moved (by omega)
              have h3 := (active_ins_bounds hins).2
              dsimp only [dstSlot]
              omega
            have hdst_locked : ∀ c, ch1 dstSlot = some c →
                NodeInv (.locked h side j.moved (r + 1) dstDigit.val)
                  (childPend h pend dstSlot) c := by
              rw [hch1_dst]; intro c hc
              exact (hdst dstDigit).2 c hc |>.2.2 hdstD_val
            have hpl := pushCanon_locked (h := h) (hA := h) (movedA := j.moved) (slack := r + 1)
              (q := dstDigit.val) (sideA := side) (optT := ch1 dstSlot)
              (baseTag := baseTag + dstSlot.val * 32 ^ h) (e := e) (toFront := !side) (pos := pos1)
              (pend := childPend h pend dstSlot) le_rfl hmoved_lt hr hdstD_val hdst_cap hdst_locked
            dsimp only at hpl
            rcases hpush_eq : pushCanon (ch1 dstSlot) (baseTag + dstSlot.val * 32 ^ h)
                dstSubTag e (!side) pos1 with ⟨cPush, pos2, st2⟩
            rw [hpush_eq] at hpl
            dsimp only at hpl
            rcases hpl with ⟨hpush_cnt, hpush_inv⟩
            set ch2 := Function.update ch1 dstSlot (some cPush)
            -- Source child count decreased by 1!
            obtain ⟨hsrc_diff, hsrc_ok'⟩ :=
              optCnt_le_of_popExtreme ((hsrc d).2 srcChild hcs).cntOk hpe
            -- Prove `CntOk (branch cnt s' j' ch2)` cleanly from `hOk`, `hsrc_diff`, `hpush_cnt`!
            have hok_ch2 : ∀ s' j', CntOk (branch cnt s' j' ch2) := by
              intro s' j'
              have hch1_all := allCnt_update ch srcSlot srcChild'
              have hch2_all := allCnt_update ch1 dstSlot (some cPush)
              have hcnt_ch2 : allCnt ch2 = cnt := by
                rcases hOk with ⟨hcnt_all, _, _⟩
                change allCnt ch1 + optCnt (ch srcSlot) = allCnt ch + optCnt srcChild' at hch1_all
                change allCnt ch2 + optCnt (ch1 dstSlot) =
                  allCnt ch1 + optCnt (some cPush) at hch2_all
                rw [hcs] at hch1_all
                rw [hch1_dst] at hch2_all
                change allCnt ch1 + srcChild.cntOf = allCnt ch + optCnt srcChild' at hch1_all
                change allCnt ch2 + optCnt (ch dstSlot) =
                  allCnt ch1 + cPush.cntOf at hch2_all
                rw [hpush_cnt, hch1_dst] at hch2_all
                omega
              rcases hOk with ⟨_, hpos_cnt, hch_ok⟩
              refine ⟨hcnt_ch2.symm, hpos_cnt, fun k tk htk => ?_⟩
              by_cases hk2 : k = dstSlot
              · subst hk2; simp only [ch2, Function.update_self, Option.some.injEq] at htk
                exact htk ▸ hpush_inv.cntOk
              · simp only [ch2, Function.update_of_ne hk2] at htk
                by_cases hk1 : k = srcSlot
                · subst hk1; simp only [ch1, Function.update_self] at htk
                  exact hsrc_ok' tk htk
                · simp only [ch1, Function.update_of_ne hk1] at htk
                  exact hch_ok k tk htk
            have hhalf_src_dec : halfCnt ch2 side + 1 = halfCnt ch side := by
              have h1 : halfCnt ch2 side = halfCnt ch1 side :=
                halfCnt_update_other ch1 side dstDigit (some cPush)
              have h2 := halfCnt_update_same ch side d srcChild'
              change halfCnt ch1 side + optCnt (ch srcSlot) =
                halfCnt ch side + optCnt srcChild' at h2
              rw [hcs] at h2
              change halfCnt ch1 side + srcChild.cntOf =
                halfCnt ch side + optCnt srcChild' at h2
              rw [h1]; omega
            -- Destination slot bounds at `j.moved + 1`:
            have hdst_cnt_new : ∀ d' : Fin 16,
                optCnt (ch2 (halfSlot (!side) d')) ≤
                  slotHits h side h d'.val (j.moved + 1) + j.ins := by
              intro d'
              by_cases hdd : d' = dstDigit
              · subst hdd
                have hhit : slotHits h side h dstDigit.val (j.moved + 1) =
                    slotHits h side h dstDigit.val j.moved + 1 := by
                  rw [slotHits_succ]
                  simp only [show slotOf h side j.moved / 16 ^ h = dstDigit.val from
                    hdstD_val.symm, ↓reduceIte]
                have h1 := (hdst dstDigit).1
                have h2 : optCnt (ch2 (halfSlot (!side) dstDigit)) =
                    optCnt (ch (halfSlot (!side) dstDigit)) + 1 := by
                  change optCnt (ch2 dstSlot) = optCnt (ch dstSlot) + 1
                  simp only [ch2, Function.update_self, optCnt_eq, hpush_cnt, hch1_dst]
                rw [h2, hhit]; omega
              · have hne1 : halfSlot (!side) d' ≠ dstSlot :=
                  fun heq => hdd (halfSlot_injective (!side) heq)
                have hne2 : halfSlot (!side) d' ≠ srcSlot := (halfSlot_ne_neg side d d').symm
                have h1 := (hdst d').1
                have h2 := slotHits_mono (h := h) (side := side) (k := h) (q := d'.val)
                  (Nat.le_succ j.moved)
                rw [Nat.succ_eq_add_one] at h2
                have h3 : ch2 (halfSlot (!side) d') = ch (halfSlot (!side) d') := by
                  simp only [ch2, ch1, Function.update_of_ne hne1, Function.update_of_ne hne2]
                rw [h3]; omega
            -- Destination node invariant at `j.moved + 1`:
            have hcur_mono : if side then dstDigit.val ≤ slotOf h side (j.moved + 1) / 16 ^ h
                else slotOf h side (j.moved + 1) / 16 ^ h ≤ dstDigit.val := by
              rw [hdstD_val]
              have hm1 := slotOf_mono (h := h) side (Nat.le_succ j.moved)
              cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm1 ⊢ <;>
                exact Nat.div_le_div_right hm1
            have hdst_node_new : ∀ d' : Fin 16, ∀ c, ch2 (halfSlot (!side) d') = some c →
                ¬ BlockAhead side (slotOf h side (j.moved + 1) / 16 ^ h) d'.val ∧
                (BlockExited side (slotOf h side (j.moved + 1) / 16 ^ h) d'.val →
                  NodeInv .normal (childPend h pend (halfSlot (!side) d')) c) ∧
                (d'.val = slotOf h side (j.moved + 1) / 16 ^ h →
                  NodeInv (.locked h side (j.moved + 1) r d'.val)
                    (childPend h pend (halfSlot (!side) d')) c) := by
              intro d' c hc
              by_cases hdd : d' = dstDigit
              · subst hdd
                simp only [ch2, dstSlot, Function.update_self, Option.some.injEq] at hc; subst hc
                refine ⟨?_, fun _ => NodeInv.locked_to_normal hpush_inv,
                  fun _ => by simpa [Nat.add_sub_cancel] using hpush_inv⟩
                cases side <;> simp only [blockAhead_eq, Bool.false_eq_true,
                  ↓reduceIte] at hcur_mono ⊢
                  <;> omega
              · have hne1 : halfSlot (!side) d' ≠ dstSlot :=
                  fun heq => hdd (halfSlot_injective (!side) heq)
                have hne2 : halfSlot (!side) d' ≠ srcSlot := (halfSlot_ne_neg side d d').symm
                simp only [ch2, ch1, Function.update_of_ne hne1, Function.update_of_ne hne2] at hc
                obtain ⟨hna_old, hex_old, _⟩ := (hdst d').2 c hc
                have hne_val : d'.val ≠ dstDigit.val := fun heq => hdd (Fin.ext heq)
                have hex_old' : BlockExited side dstDigit.val d'.val := by
                  rcases trichotomy_block side dstDigit.val d'.val with ha | heq | hex
                  · rw [hdstD_val] at ha; exact absurd ha hna_old
                  · exact absurd heq hne_val
                  · exact hex
                have hex_new : BlockExited side (slotOf h side (j.moved + 1) / 16 ^ h) d'.val := by
                  cases side <;>
                    simp only [blockExited_eq, Bool.false_eq_true,
                      ↓reduceIte] at hex_old' hcur_mono ⊢ <;> omega
                refine ⟨?_, fun _ => hex_old (by rwa [← hdstD_val]), fun heq => ?_⟩
                · cases side <;>
                    simp only [blockAhead_eq, blockExited_eq, Bool.false_eq_true,
                      ↓reduceIte] at hex_new ⊢ <;> omega
                · cases side <;>
                    simp only [blockExited_eq, Bool.false_eq_true, ↓reduceIte] at hex_new <;> omega
            -- Now branch on whether `side` just became empty (`findSlotInHalf ch2 side (!side)`)!
            by_cases hdone : (findSlotInHalf ch2 side (!side)).isNone = true
            · simp only [hdone, ↓reduceIte]
              have hside_empty : ∀ d' : Fin 16, ch2 (halfSlot side d') = none :=
                (findSlotInHalf_eq_none_iff ch2 side (!side)).mp
                  (Option.isNone_iff_eq_none.mp hdone)
              refine ⟨hok_ch2 (!side) none, hcap, fun d' => by simpa using hside_empty d',
                fun d' => ?_⟩
              have hlt : optCnt (ch2 (halfSlot (!side) d')) < ppCap h / 2 := by
                have h1 := hdst_cnt_new d'
                have h2 := slotHits_le_of_eq h side d'.val (j.moved + 1) (by omega)
                have h3 := (active_ins_bounds hins).2
                omega
              refine ⟨by simpa [hpend] using hlt, fun c hc => ?_⟩
              obtain ⟨hna, hex, hcur⟩ := hdst_node_new d' c hc
              rcases trichotomy_block side (slotOf h side (j.moved + 1) / 16 ^ h) d'.val with
                ha | heq | he
              · exact absurd ha hna
              · exact NodeInv.locked_to_normal (hcur heq)
              · exact hex he
            · have hdone_f : (findSlotInHalf ch2 side (!side)).isNone = false :=
                Bool.eq_false_iff.mpr hdone
              simp only [hdone_f, Bool.false_eq_true, ↓reduceIte]
              have hsrc_pos' : 0 < halfCnt ch2 side := by
                cases hf' : findSlotInHalf ch2 side (!side) with
                | none => simp [hf'] at hdone
                | some d0 =>
                  obtain ⟨hsome, _⟩ := findSlotInHalf_spec ch2 side (!side) hf'
                  cases hc0 : ch2 (halfSlot side d0) with
                  | none => simp [hc0] at hsome
                  | some c0 =>
                    rcases hok_ch2 side (some { moved := j.moved + 1, ins := j.ins }) with
                      ⟨_, _, hch2_ok⟩
                    have hcp := cntOf_pos_of_cntOk (hch2_ok _ c0 hc0)
                    have hle : optCnt (ch2 (halfSlot side d0)) ≤ halfCnt ch2 side := by
                      rw [halfCnt_eq_sum]
                      exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
                        (List.mem_map.mpr ⟨d0, List.mem_finRange d0, rfl⟩)
                    simp only [optCnt_eq, hc0] at hle; omega
              -- `MoveFrontier` at `j.moved + 1`!
              have hmoved_succ_lt : j.moved + 1 < 2 * ppCap (h + 1) := by omega
              have hfr' : MoveFrontier side { moved := j.moved + 1, ins := j.ins } ch2 := by
                refine ⟨hmoved_succ_lt, fun d' tc htc tag0 es0 hmt0 => ?_⟩
                -- First show `canonTag h (!side) (slotOf h side (j.moved + 1))` moves monotonically
                -- past `canonTag h (!side) cIdx`!
                have htag_step :
                    if !side then
                      canonTag h (!side) (slotOf h side (j.moved + 1)) ≤ canonTag h (!side) cIdx
                    else
                      canonTag h (!side) cIdx ≤
                        canonTag h (!side) (slotOf h side (j.moved + 1)) := by
                  have hm1 := slotOf_mono (h := h) side (Nat.le_succ j.moved)
                  cases side
                  · simp only [Bool.not_false, ↓reduceIte] at hm1 ⊢
                    exact canonTag_mono true hm1 (slotOf_lt h false j.moved hmoved_lt)
                  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm1 ⊢
                    exact canonTag_mono false hm1 (slotOf_lt h true (j.moved + 1) hmoved_succ_lt)
                have htag_old :
                    if !side then canonTag h (!side) cIdx ≤
                      (halfSlot (!side) d').val * 32 ^ h + tag0
                    else (halfSlot (!side) d').val * 32 ^ h + tag0 ≤ canonTag h (!side) cIdx := by
                  by_cases hdd : d' = dstDigit
                  · subst hdd
                    simp only [ch2, dstSlot, Function.update_self, Option.some.injEq] at htc
                    subst htc
                    -- Use `pushCanon_spec` frontier conclusion!
                    have hps : if !side then dstSubTag ≤ tag0 else tag0 ≤ dstSubTag := by
                      -- Prove via `pushCanon_spec` using `hsz`/`hsync`? Even easier: direct lemma!
                      -- Wait: we already have `hpush_eq` and `hfr`! Use `pushCanon_spec`!
                      have hdst_nd : ∀ c, ch1 dstSlot = some c → c.toList.Nodup := by
                        rw [hch1_dst]; intro c hcd
                        have hsp := flatMap_finRange_split (fun k => optToList (ch k)) dstSlot
                        have hnd' : ((List.finRange 32).flatMap fun k => optToList (ch k)).Nodup :=
                          hnd
                        rw [hsp, List.nodup_append, List.nodup_append] at hnd'
                        simpa [optToList_eq, hcd] using hnd'.1.2.1
                      have hsrc_ok := ((hsrc d).2 srcChild hcs).cntOk
                      have hsrc_nd : srcChild.toList.Nodup := by
                        have hsp := flatMap_finRange_split (fun k => optToList (ch k)) srcSlot
                        have hnd' : ((List.finRange 32).flatMap fun k => optToList (ch k)).Nodup :=
                          hnd
                        rw [hsp, List.nodup_append, List.nodup_append] at hnd'
                        simpa [optToList_eq, hcs] using hnd'.1.2.1
                      have hsrc_sz : ∀ tg e0, (tg, e0) ∈ srcChild.leafEntries →
                          ∀ idx (hidx : idx < e0.length), e0[idx] < pos.size := by
                        intro tg e0 hmt idx hidx
                        exact hsz (srcSlot.val * 32 ^ h + tg) e0 (by
                          simp only [leafEntries_branch, List.mem_flatMap]
                          exact ⟨srcSlot, List.mem_finRange srcSlot, by simpa [hcs] using hmt⟩)
                          idx hidx
                      have hsrc_sync : ∀ tg e0, (tg, e0) ∈ srcChild.leafEntries →
                          ∀ idx (hidx : idx < e0.length),
                            pos[e0[idx]]? = some (baseTag + srcSlot.val * 32 ^ h + tg, idx) := by
                        intro tg e0 hmt idx hidx
                        simpa [Nat.add_assoc] using hsync (srcSlot.val * 32 ^ h + tg) e0 (by
                          simp only [leafEntries_branch, List.mem_flatMap]
                          exact ⟨srcSlot, List.mem_finRange srcSlot, by simpa [hcs] using hmt⟩)
                          idx hidx
                      obtain ⟨e1, sc1, p1, st1', hpe1, hsl1, _, _, _, hp1sz, hp1out, _⟩ :=
                        popExtreme_spec srcChild (baseTag + srcSlot.val * 32 ^ h) (!side) pos
                          hsrc_ok hsrc_sz hsrc_nd hsrc_sync
                      rw [hpe] at hpe1
                      simp only [Option.some.injEq, Prod.mk.injEq] at hpe1
                      rcases hpe1 with ⟨rfl, rfl, rfl, rfl⟩
                      have he_mem : e ∈ srcChild.toList := by
                        cases side <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
                          Bool.false_eq_true] at hsl1 <;> simp [hsl1]
                      have he_sz : e < pos1.size := by
                        rw [hp1sz]
                        rw [← leafEntries_flatMap_snd srcChild, List.mem_flatMap] at he_mem
                        rcases he_mem with ⟨⟨te, ese⟩, hmte, hee⟩
                        obtain ⟨ie, hie, rfl⟩ := List.getElem_of_mem hee
                        exact hsrc_sz te ese hmte ie hie
                      have hdisj_ch : ∀ a b : Fin 32, a ≠ b → ∀ z, z ∈ optToList (ch a) →
                          z ∉ optToList (ch b) := by
                        have haux : ∀ (l : List (Fin 32)), l.Nodup →
                            (l.flatMap fun k => optToList (ch k)).Nodup →
                            ∀ a b, a ∈ l → b ∈ l → a ≠ b → ∀ z, z ∈ optToList (ch a) →
                              z ∉ optToList (ch b) := by
                          intro l
                          induction l with
                          | nil => intro _ _ _ _ ha; cases ha
                          | cons u us ih =>
                            intro hndu hndf a b ha hb hab z hza hzb
                            rw [List.nodup_cons] at hndu
                            rw [List.flatMap_cons, List.nodup_append] at hndf
                            rcases List.mem_cons.mp ha with rfl | ha' <;>
                              rcases List.mem_cons.mp hb with rfl | hb'
                            · exact hab rfl
                            · exact hndf.2.2 z hza z (List.mem_flatMap.mpr ⟨b, hb', hzb⟩) rfl
                            · exact hndf.2.2 z hzb z (List.mem_flatMap.mpr ⟨a, ha', hza⟩) rfl
                            · exact ih hndu.2 hndf.2.1 a b ha' hb' hab z hza hzb
                        intro a b hab z
                        exact haux (List.finRange 32) (List.nodup_finRange 32) hnd a b
                          (List.mem_finRange a) (List.mem_finRange b) hab z
                      have hdstTag_eq : canonTag h (!side) cIdx =
                        dstSlot.val * 32 ^ h + dstSubTag := by
                        cases side <;> simp [canonTag_eq, dstSlot, halfSlot_val_true,
                          halfSlot_val_false, hdstD_val, dstSubTag]
                      have he_mem_opt : e ∈ optToList (ch srcSlot) := by
                        simpa [optToList_eq, hcs] using he_mem
                      have hpspec := pushCanon_spec (h := h) (ch1 dstSlot)
                        (baseTag + dstSlot.val * 32 ^ h) dstSubTag e (!side) pos1
                        (canonTagLeft_lt h _ (Nat.mod_lt _ (by positivity))) he_sz
                        (by
                          rw [hch1_dst]
                          exact hdisj_ch srcSlot dstSlot hne_slots.symm e he_mem_opt)
                        (by rw [hch1_dst]; intro c hc
                            rcases hOk with ⟨_, _, hchok⟩; exact hchok dstSlot c hc)
                        hdst_nd
                        (by rw [hch1_dst, hp1sz]; intro c hcd tg e0 hmt idx hidx
                            exact hsz (dstSlot.val * 32 ^ h + tg) e0 (by
                              simp only [leafEntries_branch, List.mem_flatMap]
                              exact ⟨dstSlot, List.mem_finRange dstSlot, by simpa [hcd] using hmt⟩)
                              idx hidx)
                        (by rw [hch1_dst]; intro c hcd tg e0 hmt idx hidx
                            have hmc : e0[idx] ∈ c.toList := by
                              rw [← leafEntries_flatMap_snd c, List.mem_flatMap]
                              exact ⟨(tg, e0), hmt, List.getElem_mem hidx⟩
                            have hns : e0[idx] ∉ srcChild.toList := by
                              simpa [optToList_eq, hcs] using
                                hdisj_ch dstSlot srcSlot hne_slots _
                                  (by simpa [optToList_eq, hcd] using hmc)
                            rw [hp1out _ hns]
                            simpa [Nat.add_assoc] using hsync (dstSlot.val * 32 ^ h + tg) e0 (by
                              simp only [leafEntries_branch, List.mem_flatMap]
                              exact ⟨dstSlot, List.mem_finRange dstSlot, by simpa [hcd] using hmt⟩)
                              idx hidx)
                        (by rw [hch1_dst]; intro c hcd tg e0 hmt
                            have hcmp := hfr.2 dstDigit c hcd tg e0 hmt
                            rw [hdstTag_eq] at hcmp; dsimp only [dstSlot] at hcmp
                            cases side <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
                              Bool.false_eq_true] at hcmp ⊢ <;> omega)
                      rw [hpush_eq] at hpspec
                      exact (hpspec.2.2.2.2.2 tag0 es0 hmt0).1
                    have hdstTag_eq : canonTag h (!side) cIdx =
                      dstSlot.val * 32 ^ h + dstSubTag := by
                      cases side <;> simp [canonTag_eq, dstSlot, halfSlot_val_true,
                        halfSlot_val_false, hdstD_val, dstSubTag]
                    rw [hdstTag_eq]; dsimp only [dstSlot]
                    cases side <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
                      Bool.false_eq_true] at hps ⊢ <;> omega
                  · have hne1 : halfSlot (!side) d' ≠ dstSlot :=
                      fun heq => hdd (halfSlot_injective (!side) heq)
                    have hne2 : halfSlot (!side) d' ≠ srcSlot := (halfSlot_ne_neg side d d').symm
                    simp only [ch2, ch1, Function.update_of_ne hne1,
                      Function.update_of_ne hne2] at htc
                    exact hfr.2 d' tc htc tag0 es0 hmt0
                cases side <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
                  Bool.false_eq_true] at htag_step htag_old ⊢ <;> omega
              refine ⟨by omega, hok_ch2 _ _, hcap, hsrc_pos', by dsimp; omega, hins,
                by dsimp; omega, hfr', fun d' => ?_,
                fun d' => ⟨hdst_cnt_new d', hdst_node_new d'⟩⟩
              · have hch2_s : ch2 (halfSlot side d') = ch1 (halfSlot side d') :=
                  Function.update_of_ne (halfSlot_ne_neg side d' dstDigit) _ _
                dsimp only; rw [hch2_s]
                by_cases hdd : d' = d
                · subst hdd
                  simp only [ch1, srcSlot, Function.update_self]
                  refine ⟨by
                    have h1 := (hsrc d').1
                    change optCnt (ch srcSlot) ≤ ppCap h / 2 + j.ins at h1
                    rw [hcs] at h1
                    change srcChild.cntOf ≤ ppCap h / 2 + j.ins at h1
                    omega,
                    fun c hc => popExtreme_nodeInv ((hsrc d').2 srcChild hcs) hpe c hc⟩
                · have hne : halfSlot side d' ≠ srcSlot :=
                    fun heq => hdd (halfSlot_injective side heq)
                  simp only [ch1, Function.update_of_ne hne]
                  exact hsrc d'

/-- Iterated `moveMany k`: drops `ActiveMid (r + k)` to `ActiveMid r` in `≤ k * (54 * h + 174)`
steps while preserving `toList`, `cntOf`, and `PosSync`! -/
theorem moveMany_activeMid {h : ℕ} : ∀ (k r : ℕ) {pend : Option (ℕ × ℕ)} (t : PPNode (h + 1))
    (baseTag : ℕ) (pos : Array (ℕ × ℕ)),
    r + k ≤ 16 →
    isPendingRoot pend = false →
    ActiveMid (r + k) pend t →
    t.toList.Nodup →
    (∀ tag es, (tag, es) ∈ t.leafEntries → ∀ idx (hidx : idx < es.length), es[idx] < pos.size) →
    (∀ tag es, (tag, es) ∈ t.leafEntries →
      ∀ idx (hidx : idx < es.length), pos[es[idx]]? = some (baseTag + tag, idx)) →
    let res := moveMany k t baseTag pos
    res.1.toList = t.toList ∧
    res.1.cntOf = t.cntOf ∧
    ActiveMid r pend res.1 ∧
    res.2.1.size = pos.size ∧
    (∀ x, x ∉ t.toList → res.2.1[x]? = pos[x]?) ∧
    (∀ tag es, (tag, es) ∈ res.1.leafEntries →
      ∀ idx (hidx : idx < es.length), res.2.1[es[idx]]? = some (baseTag + tag, idx)) ∧
    res.2.2 ≤ k * (54 * h + 174)
  | 0, r, _, t, _, pos, _, _, ha, _, _, hsync =>
    ⟨rfl, rfl, ha, rfl, fun _ _ => rfl, hsync, by simp [moveMany_zero]⟩
  | k + 1, r, pend, t, baseTag, pos, hrk, hpend, ha, hnd, hsz, hsync => by
    have h1 := moveOne_activeMid (r := r + k) t baseTag pos (by omega) hpend
      (by rwa [← Nat.add_assoc] at ha) hnd hsz hsync
    rcases hm1 : moveOne t baseTag pos with ⟨t1, pos1, st1⟩
    rw [hm1] at h1
    dsimp only at h1
    rcases h1 with ⟨hlist1, hcnt1, ha1, hsz1, hout1, hin1, hst1⟩
    have hsz_t1 : ∀ tag es, (tag, es) ∈ t1.leafEntries →
        ∀ idx (hidx : idx < es.length), es[idx] < pos1.size := by
      intro tag es hmt idx hidx
      have hmem1 : es[idx] ∈ t1.toList := by
        rw [← leafEntries_flatMap_snd t1, List.mem_flatMap]
        exact ⟨(tag, es), hmt, List.getElem_mem hidx⟩
      rw [hlist1, ← leafEntries_flatMap_snd t, List.mem_flatMap] at hmem1
      rcases hmem1 with ⟨⟨t0, e0⟩, hmt0, hm0⟩
      obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hm0
      rw [hsz1, ← hje]; exact hsz t0 e0 hmt0 j hj
    have h2 := moveMany_activeMid k r t1 baseTag pos1 (by omega) hpend ha1
      (hlist1 ▸ hnd) hsz_t1 hin1
    rcases hm2 : moveMany k t1 baseTag pos1 with ⟨t2, pos2, st2⟩
    rw [hm2] at h2
    dsimp only at h2
    rcases h2 with ⟨hlist2, hcnt2, ha2, hsz2, hout2, hin2, hst2⟩
    rw [moveMany_succ]; dsimp only
    rw [hm1]; dsimp only; rw [hm2]; dsimp only
    refine ⟨hlist2.trans hlist1, hcnt2.trans hcnt1, ha2, hsz2.trans hsz1, ?_, hin2, ?_⟩
    · intro x hx; rw [hout2 x (hlist1 ▸ hx), hout1 x hx]
    · have : (k + 1) * (54 * h + 174) = (54 * h + 174) + k * (54 * h + 174) := by ring
      omega

/-- **`advanceSelf` Resolution Theorem**: resolves a depth-0 pending insertion on a height-`h + 1`
node (in either `.normal` or `.locked` mode with `slack = 0`), transitioning `some (0, tag)` to
`some (1, tag)` while preserving `toList`, `cntOf`, `PosSync`, and taking `≤ 864 * h +
  2788` steps! -/
theorem advanceSelf_nodeInv {h tag : ℕ} {mode : PPMode} (t : PPNode (h + 1)) (baseTag : ℕ)
    (pos : Array (ℕ × ℕ))
    (hsl : mode.ZeroSlack)
    (hinv : NodeInv mode (some (0, tag)) t)
    (hnd : t.toList.Nodup)
    (hsz : ∀ tg es, (tg, es) ∈ t.leafEntries → ∀ idx (hidx : idx < es.length), es[idx] < pos.size)
    (hsync : ∀ tg es, (tg, es) ∈ t.leafEntries →
      ∀ idx (hidx : idx < es.length), pos[es[idx]]? = some (baseTag + tg, idx)) :
    let i : Fin 32 := ⟨((tag % 32 ^ (h + 1)) / 32 ^ h) % 32, Nat.mod_lt _ (by omega)⟩
    let res := advanceSelf t baseTag i pos
    res.1.toList = t.toList ∧
    res.1.cntOf = t.cntOf ∧
    NodeInv mode (some (1, tag)) res.1 ∧
    res.2.1.size = pos.size ∧
    (∀ x, x ∉ t.toList → res.2.1[x]? = pos[x]?) ∧
    (∀ tg es, (tg, es) ∈ res.1.leafEntries →
      ∀ idx (hidx : idx < es.length), res.2.1[es[idx]]? = some (baseTag + tg, idx)) ∧
    res.2.2 ≤ 864 * h + 2788 := by
  intro i
  have hcp_eq : ∀ s : Fin 32, childPend h (some (1, tag)) s = childPend h (some (0, tag)) s :=
    fun _ => rfl
  cases t with
  | mk cnt side job ch =>
    cases mode with
    | locked hA sideA movedA slack q =>
      rw [PPMode.zeroSlack_locked] at hsl; subst hsl
      rcases hinv with ⟨hh, hm, _, hOk, rfl, rfl, hright, hleft⟩
      have hlt_i : ¬ (optCnt (ch i) ≥ ppCap h / 2) := by
        rcases fin32_eq_halfSlot i with ⟨d, hi⟩ | ⟨d, hi⟩
        · rw [hi]
          have hlt := locked_child_lt_half_cap (Nat.lt_of_succ_le hh) hm (by omega) d (hleft d).1
          omega
        · rw [hi]
          have hcap_ge : 32 ≤ ppCap h := by
            simp only [ppCap_eq]; exact Nat.le_mul_of_pos_right 32 (by positivity)
          simp only [hright d, optCnt_eq]; omega
      rw [advanceSelf_eq]; dsimp only
      rw [ite_eq_right_iff.mpr fun h => absurd h hlt_i]
      dsimp only
      refine ⟨rfl, rfl, ?_, rfl, fun _ _ => rfl, hsync, by omega⟩
      refine ⟨hh, hm, by omega, hOk, rfl, rfl, hright, fun d => ?_⟩
      obtain ⟨hbd, hc⟩ := hleft d
      refine ⟨hbd, fun c hcs => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hc c hcs
      rw [hcp_eq]
      exact ⟨h1, h2, h3⟩
    | normal =>
      cases job with
      | none =>
        rcases hinv with ⟨hOk, hcap, hother, hside⟩
        rw [advanceSelf_eq]; dsimp only
        by_cases htrig : optCnt (ch i) ≥ ppCap h / 2
        · -- Trigger new job `{ moved := 0, ins := 0 }` and run `moveMany 16`!
          rw [ite_eq_left_iff.mpr fun h => absurd htrig h]
          have hhalf_eq : halfCnt ch side = cnt := by
            rcases hOk with ⟨hcnt_all, _, _⟩
            have h0 : halfCnt ch (!side) = 0 := by
              rw [halfCnt_eq_sum]; simp [hother, optCnt_eq]
            have hall := allCnt_eq_halfCnt_add ch
            cases side <;> simp only [Bool.not_false, Bool.not_true] at h0 <;> omega
          have hpos_cnt : 0 < cnt := by rcases hOk with ⟨_, hp, _⟩; exact hp
          have hcap_pos : 1 ≤ ppCap (h + 1) := by
            have : 0 < 2 ^ (h + 1) := by positivity
            simp only [ppCap_eq]; omega
          have ha0 : ActiveMid 16 (some (1, tag)) (branch cnt side (some ⟨0, 0⟩) ch) := by
            refine ⟨le_rfl, hOk, hcap, by omega, by dsimp; omega, by dsimp; omega, by dsimp; omega,
              ?_, fun d => ?_, fun d => ?_⟩
            · refine ⟨by simp only [ppCap_eq]; positivity,
              fun d tc htc => by simp [hother d] at htc⟩
            · obtain ⟨hbd, hc⟩ := hside d
              refine ⟨by dsimp at hbd ⊢; split_ifs at hbd <;> omega,
                fun c hcs => by rw [hcp_eq]; exact hc c hcs⟩
            · simp only [hother d, optCnt_eq]
              exact ⟨Nat.zero_le _, fun _ h0 => by cases h0⟩
          have hmm := moveMany_activeMid 16 0 (branch cnt side (some ⟨0, 0⟩) ch) baseTag pos
            le_rfl rfl ha0 hnd hsz hsync
          rcases hm : moveMany 16 (branch cnt side (some ⟨0, 0⟩) ch) baseTag pos with
            ⟨t', pos', st'⟩
          rw [hm] at hmm
          dsimp only at hmm ⊢
          rcases hmm with ⟨hlist, hcnt', ha', hsz', hout', hin', hst'⟩
          exact ⟨hlist, hcnt', ha'.to_nodeInv_zero, hsz', hout', hin', by omega⟩
        · -- Below trigger: stay idle, now with `some (1, tag)`!
          rw [ite_eq_right_iff.mpr fun h => absurd h htrig]
          dsimp only
          refine ⟨rfl, rfl, ?_, rfl, fun _ _ => rfl, hsync, by omega⟩
          refine ⟨hOk, hcap, hother, fun d => ?_⟩
          obtain ⟨hbd, hc⟩ := hside d
          have hlt_d : optCnt (ch (halfSlot side d)) < ppCap h / 2 := by
            by_cases hdi : halfSlot side d = i
            · rw [hdi]; omega
            · have hcp_none : childPend h (some (0, tag)) (halfSlot side d) = none := by
                rw [childPend_some]; dsimp only
                exact ite_eq_right_iff.mpr fun heq => absurd heq hdi
              simp only [hcp_none, Option.isSome_none, Bool.false_eq_true, and_false, ↓reduceIte,
                Nat.add_zero] at hbd
              exact hbd
          exact ⟨by simpa [isPendingRoot_eq] using hlt_d,
            fun c hcs => by rw [hcp_eq]; exact hc c hcs⟩
      | some j =>
        rcases hinv with ⟨hOk, hcap, hpos, hmov, hwork, hfr, hsrc, hdst⟩
        simp only [isPendingRoot_eq, ↓reduceIte] at hwork
        have ha0 : ActiveMid 16 (some (1, tag))
            (branch cnt side (some { moved := j.moved, ins := j.ins + 1 }) ch) := by
          refine ⟨le_rfl, hOk, hcap, hpos, by dsimp; omega, by dsimp; omega, by dsimp; omega,
            hfr, fun d => ?_, fun d => ?_⟩
          · obtain ⟨hbd, hc⟩ := hsrc d
            simp only [isPendingRoot_eq, ↓reduceIte] at hbd
            exact ⟨hbd, fun c hcs => by rw [hcp_eq]; exact hc c hcs⟩
          · obtain ⟨hbd, hc⟩ := hdst d
            simp only [isPendingRoot_eq, ↓reduceIte] at hbd
            refine ⟨hbd, fun c hcs => ?_⟩
            obtain ⟨h1, h2, h3⟩ := hc c hcs
            dsimp only
            refine ⟨h1, fun he => by rw [hcp_eq]; exact h2 he, fun he => ?_⟩
            have h3' := h3 he
            rw [hcp_eq]
            by_cases hsp : (childPend h (some (0, tag)) (halfSlot (!side) d)).isSome = true
            · simpa [isPendingRoot_eq, hsp] using h3'
            · have hsp_f : (childPend h (some (0, tag)) (halfSlot (!side) d)).isSome = false :=
                Bool.eq_false_iff.mpr hsp
              simp only [isPendingRoot_eq, hsp_f, Bool.false_eq_true, and_false, ↓reduceIte] at h3'
              exact NodeInv.mono_slack (Nat.zero_le _) le_rfl h3'
        rw [advanceSelf_eq]; dsimp only
        have hmm := moveMany_activeMid 16 0
          (branch cnt side (some { moved := j.moved, ins := j.ins + 1 }) ch) baseTag pos
          le_rfl rfl ha0 hnd hsz hsync
        rcases hm : moveMany 16 (branch cnt side (some { moved := j.moved, ins := j.ins + 1 }) ch)
            baseTag pos with ⟨t', pos', st'⟩
        rw [hm] at hmm
        dsimp only at hmm ⊢
        rcases hmm with ⟨hlist, hcnt', ha', hsz', hout', hin', hst'⟩
        exact ⟨hlist, hcnt', ha'.to_nodeInv_zero, hsz', hout', hin', by omega⟩


end PPNode

end

end Papers.arxiv_2510_16454
