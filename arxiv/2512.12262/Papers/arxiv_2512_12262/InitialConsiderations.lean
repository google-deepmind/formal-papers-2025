module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Camellini, Wissam Ghantous,
   Andrea M. Lanocita, Layna E. Mangiapanello, Steven J. Miller, Garrett Tresch, Elif Z.
   Yildirim, "On a Roll Again: Analysis of a Dice Removal Game", arXiv:2512.12262,
   https://arxiv.org/abs/2512.12262v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Initial Considerations: Turns, Games, and Signatures

This module formalizes Section 2 ("Initial Considerations") and the introductory four-dice
simulation of Camellini, Ghantous, Lanocita, Mangiapanello, Miller, Tresch, and Yildirim,
*On a Roll Again: Analysis of a Dice Removal Game* (`arXiv:2512.12262v3`), together with the
combinatorial bridge showing that under the uniform probability measure on a single turn with
`k` active `s`-faced dice (`k ≤ s`), the number of removed dice follows `Bin(k, 1 / s)`.
All proofs are carried out in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2512_12262.diceSuccessProb`: single-die elimination probability `1 / s ∈ [0, 1]`
  for an `s`-faced die (explicitly `0` when `s = 0`).
* `Papers.arxiv_2512_12262.Turn`, `Papers.arxiv_2512_12262.IsSuccessfulRoll`,
  `Papers.arxiv_2512_12262.removedCount`: formal model of a single turn with `k` active `s`-faced
  dice and the count of dice showing `k`.
* `Papers.arxiv_2512_12262.uniformTurnMeasure`,
  `Papers.arxiv_2512_12262.hasLaw_removedCount`: uniform probability measure on `Turn k s` and
  proof that `removedCount` has law `Bin(k, diceSuccessProb s)` when `0 < k` and `k ≤ s`.
* `Papers.arxiv_2512_12262.Game`, `Papers.arxiv_2512_12262.Game.IsFinite`,
  `Papers.arxiv_2512_12262.Game.duration`, `Papers.arxiv_2512_12262.Game.signatureList`,
  `Papers.arxiv_2512_12262.Game.signature`: possibly infinite games, finite termination,
  absorption turn, and elimination signatures, together with order-preserving per-die tracking
  (`Game.survivingDice`, `Game.removedDice`, `Game.dieRemovalTurn`, `Game.dieLastRoll`).
* `Papers.arxiv_2512_12262.exampleGame46`, `Papers.arxiv_2512_12262.infiniteGame46`: explicit
  four-dice, six-faced finite simulation (`[4, 3, 3, 1]` in `4` turns) and non-terminating game.
* `Papers.arxiv_2512_12262.validSignatures`,
  `Papers.arxiv_2512_12262.mem_validSignatures_iff_step`,
  `Papers.arxiv_2512_12262.ncard_validSignatures`,
  `Papers.arxiv_2512_12262.validSignatures_four_six`: characterization, recursive block
  enumeration, exact count `2 ^ (n - 1)` for `0 < n ≤ s`, sharpness when `s < n`, and explicit list
  of the eight signatures for `(n, s) = (4, 6)`.

## Source correspondence

* Example 1.1 & Example 2.5: `exampleGame46`, `exampleGame46_isFinite`,
  `exampleGame46_duration`, `exampleGame46_signature`.
* Definition 2.1: `Turn`, `IsSuccessfulRoll`, `removedCount`.
* Section 4 (`\label{ss:3.1}`, line 332): `uniformTurnMeasure`, `card_turn_removedCount_eq`,
  `hasLaw_removedCount`, `hasLaw_removedCount_of_le`.
* Definition 2.2: `Game`.
* Example 2.3: `infiniteGame46`, `not_isFinite_infiniteGame46`, `exists_not_isFinite_four_six`.
* Definition 2.4: `Game.IsFinite`, `Game.duration`,
  `Game.signatureList`, `Game.signature`, `Game.multiset_dieLastRoll`,
  `Game.sort_dieLastRoll_eq_signatureList`.
* Example 2.6: `validSignatures_four_six`.
* Proposition 2.7: `sum_validSignatures_block_count`,
  `ncard_validSignatures`, `natCard_validSignatures`, `validSignatures_eq_empty_of_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_12262

open Finset MeasureTheory ProbabilityTheory
open scoped unitInterval ENNReal

/-! ### Single-die success probability parameter -/

/-- The single-die success probability `1 / s ∈ [0, 1]` for an `s`-faced die, explicitly set to
`0` in the degenerate `s = 0` case without relying on division-by-zero totalization. -/
noncomputable def diceSuccessProb (s : ℕ) : unitInterval :=
  if hs : 0 < s then
    ⟨(s : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg s),
      inv_le_one_of_one_le₀ (by exact_mod_cast hs)⟩
  else 0

/-- Unfolding equation for `diceSuccessProb`. -/
theorem diceSuccessProb_def (s : ℕ) :
    diceSuccessProb s =
      if hs : 0 < s then
        ⟨(s : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg s),
          inv_le_one_of_one_le₀ (by exact_mod_cast hs)⟩
      else 0 := by
  rfl

/-- For `s = 0`, the guarded success probability parameter is `0`. -/
@[simp]
theorem diceSuccessProb_zero : diceSuccessProb 0 = 0 := by simp [diceSuccessProb]

/-- Coercion of `diceSuccessProb s` to `ℝ` for a positive number of faces `0 < s`. -/
@[simp]
theorem coe_diceSuccessProb {s : ℕ} (hs : 0 < s) :
    (diceSuccessProb s : ℝ) = (s : ℝ)⁻¹ := by simp [diceSuccessProb, hs]

/-- For `0 < s`, the single-die success probability is strictly positive. -/
theorem diceSuccessProb_pos {s : ℕ} (hs : 0 < s) : (0 : ℝ) < diceSuccessProb s := by
  rw [coe_diceSuccessProb hs]; positivity

/-- For `0 < s`, `diceSuccessProb s` is nonzero in `unitInterval`. -/
theorem diceSuccessProb_ne_zero {s : ℕ} (hs : 0 < s) : diceSuccessProb s ≠ 0 := by
  intro h
  have hpos := diceSuccessProb_pos hs
  rw [h] at hpos
  exact lt_irrefl 0 hpos

/-- For a one-sided die (`s = 1`), the success probability parameter is `1`. -/
@[simp]
theorem diceSuccessProb_one : diceSuccessProb 1 = 1 := by ext; simp [diceSuccessProb]

/-- When a die has at least two faces (`1 < s`), the success probability is strictly less than
`1`. -/
theorem coe_diceSuccessProb_lt_one {s : ℕ} (hs : 1 < s) : (diceSuccessProb s : ℝ) < 1 := by
  rw [coe_diceSuccessProb (by omega)]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hs)

/-- Complementary single-die survival probability `1 - 1 / s = (s - 1) / s` for `0 < s`. -/
theorem one_sub_coe_diceSuccessProb {s : ℕ} (hs : 0 < s) :
    1 - (diceSuccessProb s : ℝ) = ((s : ℝ) - 1) / s := by
  have hs_ne : (s : ℝ) ≠ 0 := by positivity
  rw [coe_diceSuccessProb hs]
  field_simp [hs_ne]

/-! ### Turns, successful rolls, and the uniform-turn binomial law -/

/-- A turn with `k` active dice, each having `s` faces numbered `1` through `s`, represented as a
function `Fin k → Set.Icc 1 s`. -/
abbrev Turn (k s : ℕ) : Type := Fin k → Set.Icc 1 s

/-- The number of distinct turns of `k` active `s`-faced dice is `s ^ k`. -/
theorem card_turn (k s : ℕ) : Fintype.card (Turn k s) = s ^ k := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_Icc, Nat.card_Icc]
  have hs : s + 1 - 1 = s := by omega
  rw [hs]

/-- On a turn with `k` active `s`-faced dice, a single roll `x ∈ Set.Icc 1 s` is successful when
its face value equals `k`. -/
def IsSuccessfulRoll (k : ℕ) {s : ℕ} (x : Set.Icc 1 s) : Prop := (x : ℕ) = k

/-- Decidability of whether a die roll `x` is successful when `k` dice are active. -/
instance instDecidableIsSuccessfulRoll (k : ℕ) {s : ℕ} (x : Set.Icc 1 s) :
    Decidable (IsSuccessfulRoll k x) :=
  inferInstanceAs (Decidable ((x : ℕ) = k))

/-- Unfolding characterization of `IsSuccessfulRoll`. -/
theorem isSuccessfulRoll_def (k : ℕ) {s : ℕ} (x : Set.Icc 1 s) :
    IsSuccessfulRoll k x ↔ (x : ℕ) = k := by
  rfl

/-- Simp characterization of `IsSuccessfulRoll`. -/
@[simp, grind =]
theorem isSuccessfulRoll_iff {k s : ℕ} {x : Set.Icc 1 s} :
    IsSuccessfulRoll k x ↔ (x : ℕ) = k := by
  rfl

/-- When the number of active dice exceeds the number of faces (`s < k`), no roll can be
successful. -/
theorem not_isSuccessfulRoll_of_gt {k s : ℕ} (hsk : s < k) (x : Set.Icc 1 s) :
    ¬ IsSuccessfulRoll k x := by
  have hx : (x : ℕ) ≤ s := x.2.2
  simp only [isSuccessfulRoll_iff]; omega

/-- The number of dice removed on a turn `t : Turn k s`, i.e., the number of indices `i : Fin k`
whose rolled face value equals `k`. -/
def removedCount {k s : ℕ} (t : Turn k s) : ℕ := #{i : Fin k | (t i : ℕ) = k}

/-- Unfolding equation for `removedCount`. -/
theorem removedCount_def {k s : ℕ} (t : Turn k s) :
    removedCount t = #{i : Fin k | (t i : ℕ) = k} := by
  rfl

/-- Reformulation of `removedCount` in terms of `IsSuccessfulRoll`. -/
theorem removedCount_eq_card_isSuccessfulRoll {k s : ℕ} (t : Turn k s) :
    removedCount t = #{i : Fin k | IsSuccessfulRoll k (t i)} := by
  rfl

/-- When `0` dice are active, `0` dice are removed. -/
@[simp]
theorem removedCount_zero {s : ℕ} (t : Turn 0 s) : removedCount t = 0 := by simp [removedCount]

/-- At most `k` dice can be removed on a turn with `k` active dice. -/
theorem removedCount_le {k s : ℕ} (t : Turn k s) : removedCount t ≤ k := by
  simpa [removedCount] using card_filter_le (univ : Finset (Fin k)) (fun i ↦ (t i : ℕ) = k)

/-- When the number of active dice `k` exceeds the face count `s`, zero dice are removed on any
turn. -/
theorem removedCount_eq_zero_of_gt {k s : ℕ} (hsk : s < k) (t : Turn k s) :
    removedCount t = 0 := by
  rw [removedCount, card_eq_zero, filter_eq_empty_iff]
  intro i _
  have hi : (t i : ℕ) ≤ s := (t i).2.2
  omega

/-- Characterization of turns removing zero dice. -/
theorem removedCount_eq_zero_iff {k s : ℕ} {t : Turn k s} :
    removedCount t = 0 ↔ ∀ i : Fin k, (t i : ℕ) ≠ k := by
  simp [removedCount, filter_eq_empty_iff]

/-- Characterization of turns removing all `k` active dice simultaneously. -/
theorem removedCount_eq_self_iff {k s : ℕ} {t : Turn k s} :
    removedCount t = k ↔ ∀ i : Fin k, (t i : ℕ) = k := by
  rw [removedCount]
  have hk : k = #(univ : Finset (Fin k)) := by simp
  conv_lhs => rhs; rw [hk]
  rw [card_filter_eq_iff]
  simp

private theorem card_fin_cons_hit {α : Type*} [DecidableEq α] {k : ℕ} (x₀ a : α) (t : Fin k → α) :
    #{i : Fin (k + 1) | Fin.cons (α := fun _ ↦ α) a t i = x₀} =
      (if a = x₀ then 1 else 0) + #{i : Fin k | t i = x₀} := by
  rw [Fin.card_filter_univ_succ']
  simp [Fin.cons_zero, Fin.cons_succ]

private theorem card_pi_hit_eq {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α) :
    ∀ (k m : ℕ),
      #{t : Fin k → α | #{i : Fin k | t i = x₀} = m} =
        k.choose m * (Fintype.card α - 1) ^ (k - m)
  | 0, 0 => by simp
  | 0, m + 1 => by simp
  | k + 1, m => by
      have h_compl : #(univ.filter fun a : α ↦ a ≠ x₀) = Fintype.card α - 1 := by
        have h1 : univ.filter (fun a : α ↦ a ≠ x₀) = univ.erase x₀ := by ext a; simp
        rw [h1, card_erase_of_mem (mem_univ x₀), card_univ]
      have h_equiv :
          #{t : Fin (k + 1) → α | #{i : Fin (k + 1) | t i = x₀} = m} =
            #(univ.filter fun p : α × (Fin k → α) ↦
                (if p.1 = x₀ then 1 else 0) + #{i : Fin k | p.2 i = x₀} = m) := by
        rw [← card_map (Fin.consEquiv (fun _ : Fin (k + 1) ↦ α)).symm.toEmbedding]
        congr 1; ext ⟨a, t⟩
        simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨f, hf, hsymm⟩
          have hf_eq : f = Fin.cons (α := fun _ ↦ α) a t :=
            ((Fin.consEquiv (fun _ : Fin (k + 1) ↦ α)).eq_symm_apply.mp hsymm.symm).symm
          subst hf_eq; rwa [card_fin_cons_hit] at hf
        · intro h
          exact ⟨Fin.cons (α := fun _ ↦ α) a t, by rwa [card_fin_cons_hit], by simp⟩
      rw [h_equiv]
      cases m with
      | zero =>
          have h_prod :
              univ.filter (fun p : α × (Fin k → α) ↦
                  (if p.1 = x₀ then 1 else 0) + #{i : Fin k | p.2 i = x₀} = 0) =
                (univ.filter fun a : α ↦ a ≠ x₀) ×ˢ
                  (univ.filter fun t : Fin k → α ↦ #{i : Fin k | t i = x₀} = 0) := by
            ext ⟨a, t⟩
            simp only [mem_filter, mem_product, mem_univ, true_and]
            split_ifs with ha <;> simp [ha]
          rw [h_prod, card_product, h_compl, card_pi_hit_eq x₀ k 0]
          simp [pow_succ, mul_comm]
      | succ m =>
          have h_union :
              univ.filter (fun p : α × (Fin k → α) ↦
                  (if p.1 = x₀ then 1 else 0) + #{i : Fin k | p.2 i = x₀} = m + 1) =
                (({x₀} : Finset α) ×ˢ
                    (univ.filter fun t : Fin k → α ↦ #{i : Fin k | t i = x₀} = m)) ∪
                  ((univ.filter fun a : α ↦ a ≠ x₀) ×ˢ
                    (univ.filter fun t : Fin k → α ↦ #{i : Fin k | t i = x₀} = m + 1)) := by
            ext ⟨a, t⟩
            simp only [mem_filter, mem_union, mem_product, mem_singleton, mem_univ, true_and]
            by_cases ha : a = x₀ <;> simp [ha]; omega
          have h_disj :
              Disjoint
                (({x₀} : Finset α) ×ˢ
                  (univ.filter fun t : Fin k → α ↦ #{i : Fin k | t i = x₀} = m))
                ((univ.filter fun a : α ↦ a ≠ x₀) ×ˢ
                  (univ.filter fun t : Fin k → α ↦ #{i : Fin k | t i = x₀} = m + 1)) := by
            rw [disjoint_left]; rintro ⟨a, t⟩ h1 h2; simp_all
          rw [h_union, card_union_of_disjoint h_disj, card_product, card_product, card_singleton,
            one_mul, h_compl, card_pi_hit_eq x₀ k m, card_pi_hit_eq x₀ k (m + 1)]
          by_cases hmk : m < k
          · have hsub : k - m = k - (m + 1) + 1 := by omega
            have hsub2 : k + 1 - (m + 1) = k - m := by omega
            rw [Nat.choose_succ_succ, hsub2, hsub, pow_succ]; ring
          · rw [Nat.choose_eq_zero_of_lt (show k < m + 1 by omega)]
            by_cases hmeq : m = k
            · subst hmeq; simp
            · simp [Nat.choose_eq_zero_of_lt (show k < m by omega),
                Nat.choose_eq_zero_of_lt (show k + 1 < m + 1 by omega)]

/-- Exact combinatorial count of turns in `Turn k s` eliminating `m` dice when `0 < k` and
`k ≤ s`. -/
theorem card_turn_removedCount_eq {k s : ℕ} (hk : 0 < k) (hks : k ≤ s) (m : ℕ) :
    #{t : Turn k s | removedCount t = m} = k.choose m * (s - 1) ^ (k - m) := by
  let x₀ : Set.Icc 1 s := ⟨k, hk, hks⟩
  have hx₀ : ∀ (t : Turn k s), removedCount t = #{i : Fin k | t i = x₀} := fun t ↦ by
    simp only [removedCount, Subtype.ext_iff, x₀]
  have hcard : Fintype.card (Set.Icc 1 s) = s := by rw [Fintype.card_Icc, Nat.card_Icc]; omega
  simp_rw [hx₀]
  rw [card_pi_hit_eq x₀ k m, hcard]

/-- The uniform probability measure on `Turn k s` for `0 < s`, assigning probability `s⁻ᵏ` to
each of the `s ^ k` possible turns (and `0` in the degenerate `s = 0` case). -/
noncomputable def uniformTurnMeasure (k s : ℕ) : Measure (Turn k s) :=
  if 0 < s then Measure.uniformOfFinset (univ : Finset (Turn k s)) else 0

/-- Unfolding equation for `uniformTurnMeasure`. -/
theorem uniformTurnMeasure_def (k s : ℕ) :
    uniformTurnMeasure k s =
      if 0 < s then Measure.uniformOfFinset (univ : Finset (Turn k s)) else 0 := by
  rfl

/-- In the degenerate `s = 0` case, `uniformTurnMeasure k 0` is the zero measure. -/
@[simp]
theorem uniformTurnMeasure_zero_right (k : ℕ) : uniformTurnMeasure k 0 = 0 := by
  simp [uniformTurnMeasure]

/-- Evaluation of `uniformTurnMeasure k s` on any subset `E` of `Turn k s` when `0 < s`. -/
theorem uniformTurnMeasure_apply {k s : ℕ} (hs : 0 < s) (E : Set (Turn k s)) :
    uniformTurnMeasure k s E = (E.ncard : ℝ≥0∞) / ((s ^ k : ℕ) : ℝ≥0∞) := by
  classical
  simp only [uniformTurnMeasure, hs, ↓reduceIte, Measure.uniformOfFinset_apply]
  congr 1
  · norm_cast
    rw [← Set.ncard_coe_finset]
    congr 1
    ext t
    simp
  · rw [card_univ, card_turn]

/-- For `0 < s`, `uniformTurnMeasure k s` is a probability measure. -/
theorem isProbabilityMeasure_uniformTurnMeasure {k s : ℕ} (hs : 0 < s) :
    IsProbabilityMeasure (uniformTurnMeasure k s) := by
  refine ⟨?_⟩
  rw [uniformTurnMeasure_apply hs Set.univ, Set.ncard_univ, Nat.card_eq_fintype_card, card_turn]
  have hpos : (0 : ℝ≥0∞) < ((s ^ k : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.pos_of_ne_zero (pow_ne_zero k (Nat.ne_of_gt hs))
  exact ENNReal.div_self (ne_of_gt hpos) (ENNReal.natCast_ne_top _)

/-- Typeclass wrapper providing `IsProbabilityMeasure (uniformTurnMeasure k s)` whenever
`[NeZero s]`. -/
instance instIsProbabilityMeasureUniformTurnMeasure (k s : ℕ) [NeZero s] :
    IsProbabilityMeasure (uniformTurnMeasure k s) :=
  isProbabilityMeasure_uniformTurnMeasure (Nat.pos_of_ne_zero (NeZero.ne s))

/-- Under `uniformTurnMeasure k s` with `0 < s` and `k ≤ s` (including `k = 0`), the number of
removed dice `removedCount` follows the binomial distribution `Bin(k, diceSuccessProb s)`. -/
theorem hasLaw_removedCount_of_le {k s : ℕ} (hs : 0 < s) (hks : k ≤ s) :
    HasLaw (removedCount (k := k) (s := s)) (binomial k (diceSuccessProb s))
      (uniformTurnMeasure k s) := by
  have hprob : IsProbabilityMeasure (uniformTurnMeasure k s) :=
    isProbabilityMeasure_uniformTurnMeasure hs
  refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
  have hmap_prob : IsProbabilityMeasure ((uniformTurnMeasure k s).map removedCount) :=
    ⟨by rw [Measure.map_apply Measurable.of_discrete .univ, Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_of_measureReal_singleton fun m ↦ ?_
  rw [map_measureReal_apply Measurable.of_discrete (.singleton m), binomial_real_singleton,
    measureReal_def, uniformTurnMeasure_apply hs]
  have hncard :
      (removedCount (k := k) (s := s) ⁻¹' ({m} : Set ℕ)).ncard =
        #{t : Turn k s | removedCount t = m} := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext t; simp
  rw [hncard]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hcard : #{t : Turn 0 s | removedCount t = 0} = 1 := by
        rw [filter_true_of_mem fun t _ ↦ removedCount_zero t, card_univ, card_turn]; rfl
      rw [hcard]; simp
    · have hemp : #{t : Turn 0 s | removedCount t = m} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro t _; rw [removedCount_zero]; exact Nat.ne_of_lt hm
      rw [hemp]; simp [Nat.choose_eq_zero_of_lt hm]
  · rw [card_turn_removedCount_eq hk hks m, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, coe_diceSuccessProb hs]
    by_cases hmk : m ≤ k
    · have hs_ne : (s : ℝ) ≠ 0 := by positivity
      have h1 : 1 - (s : ℝ)⁻¹ = ((s - 1 : ℕ) : ℝ) * (s : ℝ)⁻¹ := by
        rw [Nat.cast_sub hs, Nat.cast_one]; field_simp [hs_ne]
      have hpow : (s : ℝ)⁻¹ ^ m * (s : ℝ)⁻¹ ^ (k - m) = ((s : ℝ) ^ k)⁻¹ := by
        rw [← pow_add, Nat.add_sub_of_le hmk, inv_pow]
      rw [h1, mul_pow, div_eq_mul_inv, ← hpow]
      ring
    · simp [Nat.choose_eq_zero_of_lt (show k < m by omega)]

/-- On a uniform turn of `k` active `s`-faced dice with `0 < k` and `k ≤ s`, the count of
removed dice has law `Bin(k, diceSuccessProb s)`. -/
theorem hasLaw_removedCount {k s : ℕ} (hk : 0 < k) (hks : k ≤ s) :
    HasLaw (removedCount (k := k) (s := s)) (binomial k (diceSuccessProb s))
      (uniformTurnMeasure k s) :=
  hasLaw_removedCount_of_le (lt_of_lt_of_le hk hks) hks

/-! ### Possibly infinite games -/

/-- A (possibly infinite) game starting with `n` active `s`-faced dice: a sequence of active-dice
counts `activeDice` and turn outcomes `turns` beginning at `n` and eliminating at step `m` all
dice that rolled `activeDice m`. Once `activeDice m = 0`, `Turn 0 s` is a singleton type, so all
subsequent turns carry no extraneous choice. -/
@[ext]
structure Game (n s : ℕ) where
  /-- Number of dice remaining in play at the beginning of turn `m` (`0`-indexed). -/
  activeDice : ℕ → ℕ
  /-- Sequence of face values rolled by the `activeDice m` active dice on turn `m`. -/
  turns : ∀ m, Turn (activeDice m) s
  /-- Initially there are `n` dice in play. -/
  activeDice_zero : activeDice 0 = n
  /-- After turn `m`, all dice showing `activeDice m` are removed from play. -/
  activeDice_succ : ∀ m, activeDice (m + 1) = activeDice m - removedCount (turns m)

/-- At each step of a game, the number of removed dice is at most the number of active dice. -/
theorem Game.removedCount_turns_le {n s : ℕ} (g : Game n s) (m : ℕ) :
    removedCount (g.turns m) ≤ g.activeDice m := removedCount_le (g.turns m)

/-- Exact additive conservation step between consecutive turns of a game. -/
theorem Game.activeDice_succ_add_removedCount {n s : ℕ} (g : Game n s) (m : ℕ) :
    g.activeDice (m + 1) + removedCount (g.turns m) = g.activeDice m := by
  rw [g.activeDice_succ m]; exact Nat.sub_add_cancel (g.removedCount_turns_le m)

/-- The active-dice sequence of a game is non-increasing from one turn to the next. -/
theorem Game.activeDice_le_succ {n s : ℕ} (g : Game n s) (m : ℕ) :
    g.activeDice (m + 1) ≤ g.activeDice m := by
  rw [g.activeDice_succ m]; exact Nat.sub_le _ _

/-- The active-dice sequence `g.activeDice` is antitone in the turn index. -/
theorem Game.activeDice_antitone {n s : ℕ} (g : Game n s) : Antitone g.activeDice :=
  antitone_nat_of_succ_le g.activeDice_le_succ

/-- At every turn `m`, at most `n` dice remain in play. -/
theorem Game.activeDice_le {n s : ℕ} (g : Game n s) (m : ℕ) : g.activeDice m ≤ n := by
  simpa [g.activeDice_zero] using g.activeDice_antitone (Nat.zero_le m)

/-- Once all dice have been removed at turn `m₁`, zero dice remain at every turn `m₂ ≥ m₁`. -/
theorem Game.activeDice_eq_zero_of_le {n s : ℕ} (g : Game n s) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (h0 : g.activeDice m₁ = 0) : g.activeDice m₂ = 0 :=
  Nat.eq_zero_of_le_zero (h0 ▸ g.activeDice_antitone hm)

/-- Telescoping conservation law over the first `T` turns: active dice remaining at turn `T` plus
all dice removed before turn `T` equals `n`. -/
theorem Game.activeDice_add_sum_removedCount {n s : ℕ} (g : Game n s) (T : ℕ) :
    g.activeDice T + ∑ m ∈ range T, removedCount (g.turns m) = n := by
  induction T with
  | zero => simp [g.activeDice_zero]
  | succ T ih =>
      rw [sum_range_succ, ← add_assoc, add_right_comm (g.activeDice (T + 1)),
        g.activeDice_succ_add_removedCount T, ih]

/-- Total count of dice removed during the first `T` turns equals `n - g.activeDice T`. -/
theorem Game.sum_removedCount_range {n s : ℕ} (g : Game n s) (T : ℕ) :
    ∑ m ∈ range T, removedCount (g.turns m) = n - g.activeDice T := by
  have h := g.activeDice_add_sum_removedCount T; omega

/-- Construct a game starting with `n` active `s`-faced dice from a turn-supplying rule
`f : ∀ m k, Turn k s`. -/
def Game.ofTurnRule (n s : ℕ) (f : ∀ (_m k : ℕ), Turn k s) : Game n s where
  activeDice := Nat.rec n (fun m k ↦ k - removedCount (f m k))
  turns m := f m (Nat.rec n (fun m' k ↦ k - removedCount (f m' k)) m)
  activeDice_zero := rfl
  activeDice_succ _ := rfl

/-- The unique game starting with `0` active `s`-faced dice. -/
def emptyGame (s : ℕ) : Game 0 s where
  activeDice _ := 0
  turns _ := Fin.elim0
  activeDice_zero := rfl
  activeDice_succ _ := by simp

/-- Prepend an initial turn `t₀ : Turn n s` to a continuation game `g' : Game k' s` where
`n - removedCount t₀ = k'`. -/
def Game.cons {n k' s : ℕ} (t₀ : Turn n s) (g' : Game k' s) (hk' : n - removedCount t₀ = k') :
    Game n s where
  activeDice
    | 0 => n
    | m + 1 => g'.activeDice m
  turns
    | 0 => t₀
    | m + 1 => g'.turns m
  activeDice_zero := rfl
  activeDice_succ
    | 0 => g'.activeDice_zero.trans hk'.symm
    | m + 1 => g'.activeDice_succ m

/-- Shift a game forward by one turn, yielding the continuation game starting at
`g.activeDice 1`. -/
def Game.tail {n s : ℕ} (g : Game n s) : Game (g.activeDice 1) s where
  activeDice m := g.activeDice (m + 1)
  turns m := g.turns (m + 1)
  activeDice_zero := rfl
  activeDice_succ m := g.activeDice_succ (m + 1)

/-! ### Finite games, duration, signatures, and per-die tracking -/

/-- A game is finite if all dice are eventually removed, i.e., `g.activeDice m = 0` for some turn
index `m`. -/
def Game.IsFinite {n s : ℕ} (g : Game n s) : Prop := ∃ m, g.activeDice m = 0

/-- Unfolding equation for `Game.IsFinite`. -/
theorem Game.isFinite_def {n s : ℕ} (g : Game n s) :
    g.IsFinite ↔ ∃ m, g.activeDice m = 0 := by
  rfl

/-- Simp characterization of `Game.IsFinite`. -/
@[simp, grind =]
theorem Game.isFinite_iff {n s : ℕ} {g : Game n s} :
    g.IsFinite ↔ ∃ m, g.activeDice m = 0 := by
  rfl

/-- Every `0`-dice game is finite. -/
theorem Game.isFinite_zero {s : ℕ} (g : Game 0 s) : g.IsFinite := ⟨0, g.activeDice_zero⟩

/-- The duration (number of turns to finish) of a finite game `g`, defined as the least `m` with
`g.activeDice m = 0`. -/
noncomputable def Game.duration {n s : ℕ} (g : Game n s) (hg : g.IsFinite) : ℕ := by
  classical exact Nat.find (g.isFinite_iff.mp hg)

/-- Unfolding characterization of `Game.duration` via `Nat.find`. -/
theorem Game.duration_def {n s : ℕ} (g : Game n s) (hg : g.IsFinite) :
    g.duration hg = (by classical exact Nat.find (g.isFinite_iff.mp hg)) := by
  rfl

/-- At `g.duration hg`, zero dice remain in play. -/
@[simp]
theorem Game.activeDice_duration {n s : ℕ} (g : Game n s) (hg : g.IsFinite) :
    g.activeDice (g.duration hg) = 0 := by
  classical exact Nat.find_spec (g.isFinite_iff.mp hg)

/-- Strictly before `g.duration hg`, at least one die remains in play. -/
theorem Game.activeDice_pos_of_lt_duration {n s : ℕ} (g : Game n s) (hg : g.IsFinite) {m : ℕ}
    (hm : m < g.duration hg) : 0 < g.activeDice m := by
  classical exact Nat.pos_of_ne_zero (Nat.find_min (g.isFinite_iff.mp hg) hm)

/-- If `g.activeDice m = 0`, the game's duration is at most `m`. -/
theorem Game.duration_le_of_activeDice_eq_zero {n s : ℕ} (g : Game n s) (hg : g.IsFinite) {m : ℕ}
    (hm : g.activeDice m = 0) : g.duration hg ≤ m := by
  classical exact Nat.find_min' (g.isFinite_iff.mp hg) hm

/-- Unique characterization of `g.duration hg = T`: zero dice remain at turn `T` and a positive
number of dice remain at every turn `m < T`. -/
theorem Game.duration_eq_iff {n s : ℕ} (g : Game n s) (hg : g.IsFinite) {T : ℕ} :
    g.duration hg = T ↔ g.activeDice T = 0 ∧ ∀ m < T, 0 < g.activeDice m := by
  constructor
  · rintro rfl
    exact ⟨g.activeDice_duration hg, fun m hm ↦ g.activeDice_pos_of_lt_duration hg hm⟩
  · rintro ⟨hT, hpos⟩
    refine le_antisymm (g.duration_le_of_activeDice_eq_zero hg hT) ?_
    by_contra! hlt
    have := hpos (g.duration hg) hlt
    simp at this

/-- A `0`-dice game has duration `0`. -/
@[simp]
theorem Game.duration_zero {s : ℕ} (g : Game 0 s) (hg : g.IsFinite) : g.duration hg = 0 := by
  rw [g.duration_eq_iff hg]
  exact ⟨g.activeDice_zero, fun _ hm ↦ absurd hm (Nat.not_lt_zero _)⟩

/-- For `0 < n`, any finite game has strictly positive duration. -/
theorem Game.duration_pos {n s : ℕ} (hn : 0 < n) (g : Game n s) (hg : g.IsFinite) :
    0 < g.duration hg := by
  by_contra! h0
  have := g.activeDice_duration hg
  rw [Nat.le_zero.mp h0, g.activeDice_zero] at this
  omega

/-- For `0 < n`, `g` is finite if and only if `g.tail` is finite. -/
theorem Game.isFinite_tail_iff {n s : ℕ} {g : Game n s} (hn : 0 < n) :
    g.tail.IsFinite ↔ g.IsFinite := by
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m + 1, hm⟩, ?_⟩
  rintro ⟨_ | m, hm⟩
  · rw [g.activeDice_zero] at hm; omega
  · exact ⟨m, hm⟩

/-- Duration of `g` in terms of `g.tail` when `0 < n`. -/
theorem Game.duration_eq_succ_tail {n s : ℕ} {g : Game n s} (hn : 0 < n) (hg : g.IsFinite) :
    g.duration hg = g.tail.duration ((g.isFinite_tail_iff hn).mpr hg) + 1 := by
  set hg' := (g.isFinite_tail_iff hn).mpr hg
  rw [g.duration_eq_iff hg]
  refine ⟨g.tail.activeDice_duration hg', fun m hm ↦ ?_⟩
  cases m with
  | zero => simpa [g.activeDice_zero] using hn
  | succ m => exact g.tail.activeDice_pos_of_lt_duration hg' (by omega)

/-- Finiteness of `Game.cons t₀ g' hk'` when `0 < n`. -/
theorem Game.isFinite_cons_iff {n k' s : ℕ} (hn : 0 < n) (t₀ : Turn n s) (g' : Game k' s)
    (hk' : n - removedCount t₀ = k') :
    (Game.cons t₀ g' hk').IsFinite ↔ g'.IsFinite :=
  (Game.isFinite_tail_iff (g := Game.cons t₀ g' hk') hn).symm

/-- Duration of `Game.cons t₀ g' hk'` when `0 < n`. -/
theorem Game.duration_cons {n k' s : ℕ} (hn : 0 < n) (t₀ : Turn n s) (g' : Game k' s)
    (hk' : n - removedCount t₀ = k') (hg' : g'.IsFinite) :
    (Game.cons t₀ g' hk').duration ((Game.isFinite_cons_iff hn t₀ g' hk').mpr hg') =
      g'.duration hg' + 1 := by
  let gc := Game.cons t₀ g' hk'
  have hgc : gc.IsFinite := (Game.isFinite_cons_iff hn t₀ g' hk').mpr hg'
  rw [gc.duration_eq_iff hgc]
  refine ⟨g'.activeDice_duration hg', fun m hm ↦ ?_⟩
  cases m with
  | zero => exact hn
  | succ m => exact g'.activeDice_pos_of_lt_duration hg' (by omega)

/-- The signature list of a finite game `g`: for each turn `m < g.duration hg`, each of the
`removedCount (g.turns m)` eliminated dice rolled `g.activeDice m`. -/
noncomputable def Game.signatureList {n s : ℕ} (g : Game n s) (hg : g.IsFinite) : List ℕ :=
  (List.range (g.duration hg)).flatMap fun m ↦
    List.replicate (removedCount (g.turns m)) (g.activeDice m)

/-- Unfolding equation for `Game.signatureList`. -/
theorem Game.signatureList_def {n s : ℕ} (g : Game n s) (hg : g.IsFinite) :
    g.signatureList hg =
      (List.range (g.duration hg)).flatMap fun m ↦
        List.replicate (removedCount (g.turns m)) (g.activeDice m) := by
  rfl

/-- The signature list of any finite `0`-dice game is empty. -/
@[simp]
theorem Game.signatureList_zero {s : ℕ} (g : Game 0 s) (hg : g.IsFinite) :
    g.signatureList hg = [] := by simp [Game.signatureList]

private theorem length_flatMap_replicate_range {n s : ℕ} (g : Game n s) :
    ∀ T : ℕ,
      ((List.range T).flatMap fun m ↦
        List.replicate (removedCount (g.turns m)) (g.activeDice m)).length =
        ∑ m ∈ range T, removedCount (g.turns m)
  | 0 => by simp
  | T + 1 => by
      rw [List.range_succ, List.flatMap_append, List.length_append,
        length_flatMap_replicate_range g T, sum_range_succ]
      simp

/-- The signature list of a finite game starting with `n` dice has length `n`. -/
@[simp]
theorem Game.length_signatureList {n s : ℕ} (g : Game n s) (hg : g.IsFinite) :
    (g.signatureList hg).length = n := by
  rw [Game.signatureList, length_flatMap_replicate_range, g.sum_removedCount_range,
    g.activeDice_duration hg, Nat.sub_zero]

/-- Recursive decomposition of `signatureList` across the first turn when `0 < n`. -/
theorem Game.signatureList_eq_append_tail {n s : ℕ} {g : Game n s} (hn : 0 < n)
    (hg : g.IsFinite) :
    g.signatureList hg =
      List.replicate (removedCount (g.turns 0)) n ++
        g.tail.signatureList ((g.isFinite_tail_iff hn).mpr hg) := by
  rw [Game.signatureList, g.duration_eq_succ_tail hn hg, List.range_succ_eq_map, List.flatMap_cons,
    congrArg (List.replicate (removedCount (g.turns 0))) g.activeDice_zero, List.flatMap_map]
  rfl

/-- Signature list of `Game.cons t₀ g' hk'` when `0 < n`. -/
theorem Game.signatureList_cons {n k' s : ℕ} (hn : 0 < n) (t₀ : Turn n s) (g' : Game k' s)
    (hk' : n - removedCount t₀ = k') (hg' : g'.IsFinite) :
    (Game.cons t₀ g' hk').signatureList ((Game.isFinite_cons_iff hn t₀ g' hk').mpr hg') =
      List.replicate (removedCount t₀) n ++ g'.signatureList hg' := by
  rw [Game.signatureList, Game.duration_cons hn t₀ g' hk' hg', List.range_succ_eq_map,
    List.flatMap_cons, List.flatMap_map]
  rfl

/-- Every entry of `g.signatureList hg` is positive and at most `n`. -/
theorem Game.mem_signatureList_bounds {n s : ℕ} (g : Game n s) (hg : g.IsFinite) {x : ℕ}
    (hx : x ∈ g.signatureList hg) : 1 ≤ x ∧ x ≤ n := by
  rw [Game.signatureList, List.mem_flatMap] at hx
  rcases hx with ⟨m, hm_range, hx_rep⟩
  rw [List.mem_range] at hm_range
  obtain rfl := List.eq_of_mem_replicate hx_rep
  exact ⟨g.activeDice_pos_of_lt_duration hg hm_range, g.activeDice_le m⟩

/-- The signature list `g.signatureList hg` is sorted in non-increasing order (`SortedGE`). -/
theorem Game.sortedGE_signatureList {n s : ℕ} (g : Game n s) (hg : g.IsFinite) :
    (g.signatureList hg).SortedGE := by
  rw [Game.signatureList]
  have h_aux :
      ∀ T : ℕ,
        ((List.range T).flatMap fun m ↦
          List.replicate (removedCount (g.turns m)) (g.activeDice m)).SortedGE := by
    intro T
    induction T with
    | zero => exact List.Pairwise.nil.sortedGE
    | succ T ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.sortedGE_append]
        refine ⟨ih, List.sortedGE_iff_pairwise.mpr (List.pairwise_replicate.mpr (Or.inr le_rfl)),
          fun a ha b hb ↦ ?_⟩
        rw [List.mem_flatMap] at ha
        rcases ha with ⟨m, hm, ha_rep⟩
        obtain rfl := List.eq_of_mem_replicate ha_rep
        obtain rfl := List.eq_of_mem_replicate hb
        exact g.activeDice_antitone (Nat.le_of_lt (List.mem_range.mp hm))
  exact h_aux (g.duration hg)

/-- The signature of a finite game `g : Game n s`, viewed as a length-`n` sequence `Fin n → ℕ`
recording the elimination rolls in non-increasing turn order. -/
noncomputable def Game.signature {n s : ℕ} (g : Game n s) (hg : g.IsFinite) : Fin n → ℕ :=
  fun i ↦ (g.signatureList hg).get (i.cast (g.length_signatureList hg).symm)

/-- Unfolding equation for `Game.signature`. -/
theorem Game.signature_def {n s : ℕ} (g : Game n s) (hg : g.IsFinite) (i : Fin n) :
    g.signature hg i = (g.signatureList hg).get (i.cast (g.length_signatureList hg).symm) := by
  rfl

/-- Converting `g.signature hg` back to a list recovers `g.signatureList hg`. -/
@[simp]
theorem Game.ofFn_signature {n s : ℕ} (g : Game n s) (hg : g.IsFinite) :
    List.ofFn (g.signature hg) = g.signatureList hg := by
  refine List.ext_get (by simp) fun i _ _ ↦ ?_
  simp [Game.signature]

/-- Two signatures are equal if and only if their underlying signature lists coincide. -/
theorem Game.signature_eq_iff_ofFn {n s : ℕ} (g : Game n s) (hg : g.IsFinite)
    {sig : Fin n → ℕ} :
    g.signature hg = sig ↔ g.signatureList hg = List.ofFn sig := by
  refine ⟨fun h ↦ h ▸ (g.ofFn_signature hg).symm, fun h ↦ ?_⟩
  funext i
  have hi : i.1 < (g.signatureList hg).length := by simp
  simpa [Game.signature, List.getElem?_eq_getElem hi] using
    congrArg (fun l : List ℕ ↦ l[i.1]?) h

/-- Every finite game signature is antitone (`i ≤ j → sig j ≤ sig i`). -/
theorem Game.antitone_signature {n s : ℕ} (g : Game n s) (hg : g.IsFinite) :
    Antitone (g.signature hg) := fun i j hij ↦
  (g.sortedGE_signatureList hg).antitone_get
    (a := i.cast (g.length_signatureList hg).symm)
    (b := j.cast (g.length_signatureList hg).symm) hij

/-! ### Order-preserving tracking of individual dice across turns -/

private def survivingDiceAux {n s : ℕ} (g : Game n s) :
    ∀ m : ℕ, {S : Finset (Fin n) // #S = g.activeDice m}
  | 0 => ⟨univ, by simp [g.activeDice_zero]⟩
  | m + 1 =>
      let ⟨S, hS⟩ := survivingDiceAux g m
      let e := S.orderEmbOfFin hS
      ⟨(univ.filter fun j : Fin (g.activeDice m) ↦ (g.turns m j : ℕ) ≠ g.activeDice m).map
          e.toEmbedding, by
        have hsdiff :
            univ.filter (fun j : Fin (g.activeDice m) ↦ (g.turns m j : ℕ) ≠ g.activeDice m) =
              univ \ univ.filter
                (fun j : Fin (g.activeDice m) ↦ (g.turns m j : ℕ) = g.activeDice m) := by
          ext j; simp
        rw [card_map, hsdiff, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
          g.activeDice_succ m, removedCount]⟩

/-- The subset of initial dice `Fin n` remaining in play at the start of turn `m`, tracked by
identifying the `g.activeDice m` active slots with `g.survivingDice m` in increasing index
order. -/
def Game.survivingDice {n s : ℕ} (g : Game n s) (m : ℕ) : Finset (Fin n) :=
  (survivingDiceAux g m).1

/-- At every turn `m`, the cardinality of `g.survivingDice m` equals `g.activeDice m`. -/
@[simp]
theorem Game.card_survivingDice {n s : ℕ} (g : Game n s) (m : ℕ) :
    #(g.survivingDice m) = g.activeDice m := (survivingDiceAux g m).2

/-- Initially all `n` dice `Fin n` are in play. -/
@[simp]
theorem Game.survivingDice_zero {n s : ℕ} (g : Game n s) : g.survivingDice 0 = univ := by
  rfl

/-- Canonical order-preserving identification of the `g.activeDice m` slots on turn `m` with the
surviving initial dice `g.survivingDice m`. -/
def Game.slotOrderEmb {n s : ℕ} (g : Game n s) (m : ℕ) : Fin (g.activeDice m) ↪o Fin n :=
  (g.survivingDice m).orderEmbOfFin (g.card_survivingDice m)

/-- Surviving dice at turn `m + 1` are the images under `g.slotOrderEmb m` of slots that did not
roll `g.activeDice m`. -/
theorem Game.survivingDice_succ {n s : ℕ} (g : Game n s) (m : ℕ) :
    g.survivingDice (m + 1) =
      (univ.filter fun j : Fin (g.activeDice m) ↦ (g.turns m j : ℕ) ≠ g.activeDice m).map
        (g.slotOrderEmb m).toEmbedding := by
  rfl

/-- Surviving dice form a nested decreasing sequence of finsets. -/
theorem Game.survivingDice_subset_succ {n s : ℕ} (g : Game n s) (m : ℕ) :
    g.survivingDice (m + 1) ⊆ g.survivingDice m := by
  intro d hd
  rw [g.survivingDice_succ m, mem_map] at hd
  rcases hd with ⟨j, _, rfl⟩
  exact orderEmbOfFin_mem (g.survivingDice m) (g.card_survivingDice m) j

/-- The sequence `g.survivingDice` is antitone. -/
theorem Game.survivingDice_antitone {n s : ℕ} (g : Game n s) : Antitone g.survivingDice :=
  antitone_nat_of_succ_le g.survivingDice_subset_succ

/-- The set of initial dice `Fin n` eliminated on turn `m`. -/
def Game.removedDice {n s : ℕ} (g : Game n s) (m : ℕ) : Finset (Fin n) :=
  g.survivingDice m \ g.survivingDice (m + 1)

/-- `g.removedDice m` consists precisely of the slots on turn `m` whose roll equals
`g.activeDice m`. -/
theorem Game.removedDice_eq_map {n s : ℕ} (g : Game n s) (m : ℕ) :
    g.removedDice m =
      (univ.filter fun j : Fin (g.activeDice m) ↦ (g.turns m j : ℕ) = g.activeDice m).map
        (g.slotOrderEmb m).toEmbedding := by
  ext d
  simp only [Game.removedDice, g.survivingDice_succ m, mem_sdiff, mem_map, mem_filter, mem_univ,
    true_and, RelEmbedding.coe_toEmbedding]
  constructor
  · rintro ⟨hd_mem, hd_not⟩
    have hd_range : d ∈ Set.range (g.slotOrderEmb m) := by
      simpa [Game.slotOrderEmb, range_orderEmbOfFin] using hd_mem
    rcases hd_range with ⟨j, rfl⟩
    exact ⟨j, by by_contra hne; exact hd_not ⟨j, hne, rfl⟩, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨orderEmbOfFin_mem (g.survivingDice m) (g.card_survivingDice m) j, ?_⟩
    rintro ⟨j', hj', heq⟩
    exact hj' (((g.slotOrderEmb m).injective heq) ▸ hj)

/-- Exactly `removedCount (g.turns m)` initial dice are eliminated on turn `m`. -/
@[simp]
theorem Game.card_removedDice {n s : ℕ} (g : Game n s) (m : ℕ) :
    #(g.removedDice m) = removedCount (g.turns m) := by
  rw [g.removedDice_eq_map m, card_map, removedCount]

/-- Distinct turns eliminate disjoint subsets of initial dice. -/
theorem Game.disjoint_removedDice {n s : ℕ} (g : Game n s) {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    Disjoint (g.removedDice m₁) (g.removedDice m₂) := by
  wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · exact (this hne.symm (by omega)).symm
  rw [disjoint_left]
  intro d hd₁ hd₂
  rw [Game.removedDice, mem_sdiff] at hd₁ hd₂
  exact hd₁.2 (g.survivingDice_antitone (Nat.succ_le_of_lt hlt) hd₂.1)

/-- Partition of eliminated dice before turn `T` across turns `0, ..., T - 1`. -/
theorem Game.biUnion_removedDice_range {n s : ℕ} (g : Game n s) (T : ℕ) :
    (range T).biUnion g.removedDice = univ \ g.survivingDice T := by
  induction T with
  | zero => simp
  | succ T ih =>
      rw [range_add_one, biUnion_insert, ih]
      ext d
      simp only [mem_union, mem_sdiff, mem_univ, true_and, Game.removedDice]
      constructor
      · rintro (⟨_, hd2⟩ | hd2)
        · exact hd2
        · exact fun hd_succ ↦ hd2 (g.survivingDice_subset_succ T hd_succ)
      · intro hd_not_succ
        exact if hdT : d ∈ g.survivingDice T then Or.inl ⟨hdT, hd_not_succ⟩ else Or.inr hdT

/-- In a finite game `g`, every initial die `d : Fin n` is eliminated before `g.duration hg`. -/
theorem Game.biUnion_removedDice_duration {n s : ℕ} (g : Game n s) (hg : g.IsFinite) :
    (range (g.duration hg)).biUnion g.removedDice = univ := by
  have hempty : g.survivingDice (g.duration hg) = ∅ := by
    rw [← card_eq_zero, g.card_survivingDice, g.activeDice_duration hg]
  rw [g.biUnion_removedDice_range, hempty, sdiff_empty]

private theorem exists_mem_removedDice {n s : ℕ} (g : Game n s) (hg : g.IsFinite) (d : Fin n) :
    ∃ m, d ∈ g.removedDice m := by
  have hd : d ∈ (range (g.duration hg)).biUnion g.removedDice := by
    rw [g.biUnion_removedDice_duration hg]; exact mem_univ d
  rcases mem_biUnion.mp hd with ⟨m, _, hdm⟩
  exact ⟨m, hdm⟩

/-- The unique turn index at which initial die `d : Fin n` is eliminated in a finite game `g`. -/
noncomputable def Game.dieRemovalTurn {n s : ℕ} (g : Game n s) (hg : g.IsFinite) (d : Fin n) :
    ℕ := by classical exact Nat.find (exists_mem_removedDice g hg d)

/-- Die `d` belongs to `g.removedDice (g.dieRemovalTurn hg d)`. -/
theorem Game.mem_removedDice_dieRemovalTurn {n s : ℕ} (g : Game n s) (hg : g.IsFinite)
    (d : Fin n) : d ∈ g.removedDice (g.dieRemovalTurn hg d) := by
  classical exact Nat.find_spec (exists_mem_removedDice g hg d)

/-- Unique characterization of `g.dieRemovalTurn hg d`. -/
theorem Game.dieRemovalTurn_eq_iff {n s : ℕ} (g : Game n s) (hg : g.IsFinite) (d : Fin n)
    {m : ℕ} : g.dieRemovalTurn hg d = m ↔ d ∈ g.removedDice m := by
  refine ⟨fun h ↦ h ▸ g.mem_removedDice_dieRemovalTurn hg d, fun hm ↦ ?_⟩
  by_contra hne
  exact disjoint_left.mp (g.disjoint_removedDice hne) (g.mem_removedDice_dieRemovalTurn hg d) hm

/-- Every die's removal turn is strictly less than `g.duration hg`. -/
theorem Game.dieRemovalTurn_lt_duration {n s : ℕ} (g : Game n s) (hg : g.IsFinite) (d : Fin n) :
    g.dieRemovalTurn hg d < g.duration hg := by
  have hd : d ∈ (range (g.duration hg)).biUnion g.removedDice := by
    rw [g.biUnion_removedDice_duration hg]; exact mem_univ d
  rcases mem_biUnion.mp hd with ⟨m, hm, hdm⟩
  rw [(g.dieRemovalTurn_eq_iff hg d).mpr hdm]
  exact mem_range.mp hm

private theorem mem_range_slotOrderEmb_dieRemovalTurn {n s : ℕ} (g : Game n s) (hg : g.IsFinite)
    (d : Fin n) : d ∈ Set.range (g.slotOrderEmb (g.dieRemovalTurn hg d)) := by
  have hd := (mem_sdiff.mp (g.mem_removedDice_dieRemovalTurn hg d)).1
  simpa [Game.slotOrderEmb, range_orderEmbOfFin] using hd

/-- The last face value rolled by individual initial die `d : Fin n` when it was removed from play
in the finite game `g`. -/
noncomputable def Game.dieLastRoll {n s : ℕ} (g : Game n s) (hg : g.IsFinite) (d : Fin n) : ℕ :=
  (g.turns (g.dieRemovalTurn hg d) (mem_range_slotOrderEmb_dieRemovalTurn g hg d).choose : ℕ)

/-- For each individual die `d : Fin n`, the actual face value rolled on its elimination turn
equals the active-dice count `g.activeDice (g.dieRemovalTurn hg d)`. -/
theorem Game.dieLastRoll_eq_activeDice {n s : ℕ} (g : Game n s) (hg : g.IsFinite) (d : Fin n) :
    g.dieLastRoll hg d = g.activeDice (g.dieRemovalTurn hg d) := by
  have hmem := g.mem_removedDice_dieRemovalTurn hg d
  rw [g.removedDice_eq_map (g.dieRemovalTurn hg d), mem_map] at hmem
  rcases hmem with ⟨j, hj, hj_eq⟩
  have hchoose : (mem_range_slotOrderEmb_dieRemovalTurn g hg d).choose = j :=
    (g.slotOrderEmb (g.dieRemovalTurn hg d)).injective
      ((mem_range_slotOrderEmb_dieRemovalTurn g hg d).choose_spec.trans hj_eq.symm)
  rw [Game.dieLastRoll, hchoose]
  exact (mem_filter.mp hj).2

private theorem multiset_biUnion_removedDice_range {n s : ℕ} (g : Game n s) (hg : g.IsFinite) :
    ∀ T : ℕ,
      ((range T).biUnion g.removedDice).val.map (g.dieLastRoll hg) =
        (((List.range T).flatMap fun m ↦
          List.replicate (removedCount (g.turns m)) (g.activeDice m)) : Multiset ℕ)
  | 0 => by simp
  | T + 1 => by
      have hdisj : Disjoint (g.removedDice T) ((range T).biUnion g.removedDice) := by
        rw [disjoint_biUnion_right]
        intro m hm
        exact g.disjoint_removedDice (Nat.ne_of_gt (mem_range.mp hm))
      rw [range_add_one, biUnion_insert, ← disjUnion_eq_union _ _ hdisj, disjUnion_val,
        Multiset.map_add, add_comm, multiset_biUnion_removedDice_range g hg T,
        List.range_succ, List.flatMap_append, List.flatMap_singleton, ← Multiset.coe_add]
      congr 1
      have hconst : ∀ d ∈ (g.removedDice T).val, g.dieLastRoll hg d = g.activeDice T :=
        fun d hd ↦ by
          rw [g.dieLastRoll_eq_activeDice hg d,
            (g.dieRemovalTurn_eq_iff hg d).mpr (mem_def.mpr hd)]
      rw [Multiset.map_congr rfl hconst, Multiset.map_const', ← card_def, g.card_removedDice T,
        Multiset.coe_replicate]

/-- The multiset of last rolled numbers across the `n` individual initial dice equals the
multiset underlying `g.signatureList hg`. -/
theorem Game.multiset_dieLastRoll {n s : ℕ} (g : Game n s) (hg : g.IsFinite) :
    (List.ofFn (g.dieLastRoll hg) : Multiset ℕ) = (g.signatureList hg : Multiset ℕ) := by
  have h_ofFn :
      (List.ofFn (g.dieLastRoll hg) : Multiset ℕ) =
        (univ : Finset (Fin n)).val.map (g.dieLastRoll hg) := by
    have huniv : (univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) := rfl
    rw [huniv, List.ofFn_eq_map]; rfl
  rw [h_ofFn, ← g.biUnion_removedDice_duration hg,
    multiset_biUnion_removedDice_range g hg (g.duration hg), Game.signatureList]

/-- Sorting the `n` individual dice's last rolled numbers in non-increasing order recovers
`g.signatureList hg` exactly. -/
theorem Game.sort_dieLastRoll_eq_signatureList {n s : ℕ} (g : Game n s) (hg : g.IsFinite) :
    (List.ofFn (g.dieLastRoll hg)).mergeSort (· ≥ ·) = g.signatureList hg := by
  have hperm : List.Perm (List.ofFn (g.dieLastRoll hg)) (g.signatureList hg) :=
    Multiset.coe_eq_coe.mp (g.multiset_dieLastRoll hg)
  exact ((List.mergeSort_perm (List.ofFn (g.dieLastRoll hg)) (· ≥ ·)).trans hperm).eq_of_sortedGE
    List.sortedGE_mergeSort (g.sortedGE_signatureList hg)

/-! ### Explicit finite and infinite four-dice, six-faced simulations -/

private def exampleTurnRule46 : ∀ (_m k : ℕ), Turn k 6
  | 0, 4 => ![⟨3, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩]
  | 1, 3 => ![⟨3, by decide⟩, ⟨6, by decide⟩, ⟨3, by decide⟩]
  | 2, 1 => ![⟨4, by decide⟩]
  | 3, 1 => ![⟨1, by decide⟩]
  | _, _ => fun _ ↦ ⟨1, by decide⟩

/-- Explicit four-dice, six-faced game rolling `3224`, `363`, `4`, `1` over four turns. -/
def exampleGame46 : Game 4 6 := Game.ofTurnRule 4 6 exampleTurnRule46

private theorem exampleGame46_activeDice_vals :
    exampleGame46.activeDice 0 = 4 ∧ exampleGame46.activeDice 1 = 3 ∧
      exampleGame46.activeDice 2 = 1 ∧ exampleGame46.activeDice 3 = 1 ∧
      exampleGame46.activeDice 4 = 0 := by decide

/-- The simulated game `exampleGame46` terminates in finitely many turns. -/
theorem exampleGame46_isFinite : exampleGame46.IsFinite :=
  ⟨4, exampleGame46_activeDice_vals.2.2.2.2⟩

/-- The simulated game `exampleGame46` finishes in exactly `4` turns. -/
theorem exampleGame46_duration : exampleGame46.duration exampleGame46_isFinite = 4 := by
  rw [exampleGame46.duration_eq_iff exampleGame46_isFinite]
  rcases exampleGame46_activeDice_vals with ⟨h0, h1, h2, h3, h4⟩
  refine ⟨h4, fun m hm ↦ ?_⟩
  interval_cases m <;> omega

/-- The signature list of `exampleGame46` is `[4, 3, 3, 1]`. -/
theorem exampleGame46_signatureList :
    exampleGame46.signatureList exampleGame46_isFinite = [4, 3, 3, 1] := by
  rw [Game.signatureList, exampleGame46_duration]; decide

/-- The signature of `exampleGame46` is `![4, 3, 3, 1]`. -/
theorem exampleGame46_signature :
    exampleGame46.signature exampleGame46_isFinite = ![4, 3, 3, 1] := by
  rw [exampleGame46.signature_eq_iff_ofFn exampleGame46_isFinite, exampleGame46_signatureList]
  rfl

/-- An infinite four-dice, six-faced game in which all four dice roll `1` on every turn, so `4`
is never rolled and no die is ever removed. -/
def infiniteGame46 : Game 4 6 where
  activeDice _ := 4
  turns _ _ := ⟨1, by decide⟩
  activeDice_zero := rfl
  activeDice_succ _ := by decide

/-- `infiniteGame46` never finishes. -/
theorem not_isFinite_infiniteGame46 : ¬ infiniteGame46.IsFinite := by
  rintro ⟨_, hm⟩; change 4 = 0 at hm; omega

/-- Existence of a non-terminating game with `4` six-sided dice. -/
theorem exists_not_isFinite_four_six : ∃ g : Game 4 6, ¬ g.IsFinite :=
  ⟨infiniteGame46, not_isFinite_infiniteGame46⟩

/-! ### Valid signatures and exact `2 ^ (n - 1)` enumeration -/

/-- The set of all signatures realized by finite games starting with `n` active `s`-faced dice. -/
def validSignatures (n s : ℕ) : Set (Fin n → ℕ) :=
  {sig | ∃ (g : Game n s) (hg : g.IsFinite), g.signature hg = sig}

/-- Unfolding equation for `validSignatures`. -/
theorem validSignatures_def (n s : ℕ) :
    validSignatures n s = {sig | ∃ (g : Game n s) (hg : g.IsFinite), g.signature hg = sig} := by
  rfl

/-- Membership characterization for `validSignatures`. -/
@[simp]
theorem mem_validSignatures_iff {n s : ℕ} {sig : Fin n → ℕ} :
    sig ∈ validSignatures n s ↔
      ∃ (g : Game n s) (hg : g.IsFinite), g.signature hg = sig := by
  rfl

/-- For `n = 0`, the unique empty tuple is the sole valid signature. -/
@[simp]
theorem validSignatures_zero (s : ℕ) : validSignatures 0 s = {Fin.elim0} := by
  ext sig
  simp only [mem_validSignatures_iff, Set.mem_singleton_iff]
  exact ⟨fun _ ↦ Subsingleton.elim _ _,
    fun h ↦ h ▸ ⟨emptyGame s, Game.isFinite_zero _, Subsingleton.elim _ _⟩⟩

/-- When the number of initial dice `n > 0` exceeds the face count `s`, no game can ever remove a
die, so `validSignatures n s` is empty. -/
theorem validSignatures_eq_empty_of_lt {n s : ℕ} (hn : 0 < n) (hsn : s < n) :
    validSignatures n s = ∅ := by
  ext sig
  simp only [mem_validSignatures_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro g ⟨m, hm⟩
  have hconst : ∀ k, g.activeDice k = n := fun k ↦ by
    induction k with
    | zero => exact g.activeDice_zero
    | succ k ih =>
        have hk1 : s < g.activeDice k := by omega
        rw [g.activeDice_succ k, removedCount_eq_zero_of_gt hk1 (g.turns k), ih]
        rfl
  rw [hconst m] at hm; omega

/-- The set of valid signatures `validSignatures n s` is finite for all `n` and `s`. -/
theorem finite_validSignatures (n s : ℕ) : (validSignatures n s).Finite := by
  refine (Set.Finite.pi fun _ : Fin n ↦ Set.finite_Iic n).subset ?_
  rintro sig ⟨g, hg, rfl⟩ i -
  have hmem : g.signature hg i ∈ g.signatureList hg := by
    rw [← g.ofFn_signature hg]; exact List.mem_ofFn.mpr ⟨i, rfl⟩
  exact (g.mem_signatureList_bounds hg hmem).2

private def validSigListPred : List ℕ → Prop
  | [] => True
  | a :: l =>
      a = l.length + 1 ∧
        ∀ (j : ℕ) (hj : j < l.length),
          (a :: l)[j + 1]'(by simp; omega) = (a :: l)[j]'(by simp; omega) ∨
            (a :: l)[j + 1]'(by simp; omega) = l.length - j

private theorem validSigListPred_ofFn {n : ℕ} (hn : 0 < n) (sig : Fin n → ℕ) :
    validSigListPred (List.ofFn sig) ↔
      sig ⟨0, hn⟩ = n ∧
        ∀ j : Fin (n - 1),
          sig ⟨j.1 + 1, by omega⟩ = sig ⟨j.1, by omega⟩ ∨
            sig ⟨j.1 + 1, by omega⟩ = n - (j.1 + 1) := by
  cases n with
  | zero => omega
  | succ m =>
      rw [List.ofFn_succ]
      simp only [validSigListPred, List.length_ofFn]
      refine and_congr_right fun _ ↦ ⟨fun h j ↦ ?_, fun h j hj ↦ ?_⟩
      · have hj := h j.1 (by exact j.2)
        rcases j with ⟨_ | k, hk⟩
        · simpa using hj
        · simpa [Nat.succ_sub_succ_eq_sub] using hj
      · have hj' := h ⟨j, hj⟩
        rcases j with _ | k
        · simpa using hj'
        · simpa [Nat.succ_sub_succ_eq_sub] using hj'

private theorem validSigListPred_replicate_append {i : ℕ} {l : List ℕ} (hi : 0 < i)
    (hl : validSigListPred l) :
    validSigListPred (List.replicate i (i + l.length) ++ l) := by
  set n := i + l.length
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  rw [List.replicate_succ, List.cons_append]
  have hlen : (List.replicate k n ++ l).length = k + l.length := by simp
  refine ⟨by omega, fun j hj ↦ ?_⟩
  have hj_lt : j < k + l.length := by omega
  let L := n :: (List.replicate k n ++ l)
  have hj1_lt : j + 1 < L.length := by simp [L, hlen]; omega
  have hj0_lt : j < L.length := by simp [L, hlen]; omega
  change L[j + 1]'hj1_lt = L[j]'hj0_lt ∨ L[j + 1]'hj1_lt = (List.replicate k n ++ l).length - j
  by_cases hjk : j < k
  · left
    have hrep_len : j < (List.replicate k n).length := by simp [hjk]
    have h1 : L[j + 1]'hj1_lt = n := by
      change (List.replicate k n ++ l)[j] = n
      rw [List.getElem_append_left hrep_len, List.getElem_replicate]
    have h2 : L[j]'hj0_lt = n := by
      cases j with
      | zero => rfl
      | succ u =>
          have hu_len : u < (List.replicate k n).length := by simp; omega
          change (List.replicate k n ++ l)[u] = n
          rw [List.getElem_append_left hu_len, List.getElem_replicate]
    rw [h1, h2]
  · cases l with
    | nil => simp at hj_lt; omega
    | cons b l' =>
        rcases hl with ⟨hb, hstep⟩
        have hlen_bl : (b :: l').length = l'.length + 1 := rfl
        by_cases hjeq : j = k
        · right
          have h1 : L[j + 1]'hj1_lt = b := by
            subst hjeq
            change (List.replicate j n ++ (b :: l'))[j] = b
            rw [List.getElem_append_right (by simp)]
            simp
          rw [h1, hlen, hlen_bl, hb, hjeq]; omega
        · let u := j - (k + 1)
          have hu_lt : u < l'.length := by simp [hlen_bl] at hj_lt; omega
          have h_u1 : L[j + 1]'hj1_lt = (b :: l')[u + 1] := by
            change (List.replicate k n ++ (b :: l'))[j] = (b :: l')[u + 1]
            rw [List.getElem_append_right (by simp; omega)]
            congr 1; simp [u]; omega
          have h_u0 : L[j]'hj0_lt = (b :: l')[u] := by
            rcases Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega) with ⟨v, rfl⟩
            change (List.replicate k n ++ (b :: l'))[v] = (b :: l')[u]
            rw [List.getElem_append_right (by simp; omega)]
            congr 1; simp [u]
          rw [h_u1, h_u0]
          rcases hstep u hu_lt with hleft | hright
          · exact Or.inl hleft
          · right; rw [hright, hlen, hlen_bl]; simp [u]; omega

private theorem validSigListPred_signatureList :
    ∀ (T n s : ℕ) (g : Game n s) (hg : g.IsFinite),
      g.duration hg = T → validSigListPred (g.signatureList hg) := by
  intro T
  refine Nat.strong_induction_on T fun T ih n s g hg hT_def ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [validSigListPred]
  · have hg_tail : g.tail.IsFinite := (g.isFinite_tail_iff hn).mpr hg
    have hT_tail : g.tail.duration hg_tail < T := by
      have := g.duration_eq_succ_tail hn hg; omega
    have hrec := g.signatureList_eq_append_tail hn hg
    have hpred_tail := ih (g.tail.duration hg_tail) hT_tail (g.activeDice 1) s g.tail hg_tail rfl
    rcases Nat.eq_zero_or_pos (removedCount (g.turns 0)) with h0 | hpos
    · rw [hrec, h0, List.replicate_zero, List.nil_append]; exact hpred_tail
    · have ha0 : g.activeDice 0 = n := g.activeDice_zero
      have hle0_raw : removedCount (g.turns 0) ≤ g.activeDice 0 := g.removedCount_turns_le 0
      have hlen_tail : (g.tail.signatureList hg_tail).length = n - removedCount (g.turns 0) := by
        rw [g.tail.length_signatureList hg_tail, g.activeDice_succ 0]
        omega
      have hsum : removedCount (g.turns 0) + (g.tail.signatureList hg_tail).length = n := by omega
      have hpred := validSigListPred_replicate_append hpos hpred_tail
      rwa [hsum, ← hrec] at hpred

private def prefixTurn (n i s : ℕ) (hn : 0 < n) (hns : n ≤ s) (hi_lt : i < n) : Turn n s :=
  fun j ↦ if j.1 < i then ⟨n, hn, hns⟩ else ⟨1, le_rfl, by omega⟩

private theorem removedCount_prefixTurn {n i s : ℕ} (hn : 0 < n) (hns : n ≤ s)
    (hi_pos : 0 < i) (hi_lt : i < n) :
    removedCount (prefixTurn n i s hn hns hi_lt) = i := by
  have hfilt :
      univ.filter (fun j : Fin n ↦ ((prefixTurn n i s hn hns hi_lt j : Set.Icc 1 s) : ℕ) = n) =
        univ.filter (fun j : Fin n ↦ j.1 < i) := by
    ext j
    rw [mem_filter, mem_filter]
    simp only [mem_univ, true_and, prefixTurn]
    split_ifs with hj
    · simp [hj]
    · simp only [hj, iff_false]
      omega
  rw [removedCount, hfilt]
  have hbij : #(univ.filter fun j : Fin n ↦ j.1 < i) = #(range i) :=
    card_bij (fun j _ ↦ j.1) (fun j hj ↦ mem_range.mpr (mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, by rw [mem_range] at hm; omega⟩,
        mem_filter.mpr ⟨mem_univ _, mem_range.mp hm⟩, rfl⟩)
  rw [hbij, card_range]

private theorem exists_game_of_validSigListPred {s : ℕ} :
    ∀ (n : ℕ), 0 < n → n ≤ s → ∀ l : List ℕ,
      l.length = n → validSigListPred l →
        ∃ (g : Game n s) (hg : g.IsFinite), g.signatureList hg = l := by
  intro n
  refine Nat.strong_induction_on n fun n ih hn hns l hlen hpred ↦ ?_
  by_cases hall : ∀ k : Fin l.length, l[k.1] = n
  · have hl_rep : l = List.replicate n n :=
      List.ext_getElem (by simp [hlen]) fun k hk1 _ ↦ by simpa using hall ⟨k, hk1⟩
    let t₀ : Turn n s := fun _ ↦ ⟨n, hn, hns⟩
    have ht₀ : removedCount t₀ = n := removedCount_eq_self_iff.mpr fun _ ↦ rfl
    let g := Game.cons t₀ (emptyGame s) (by omega)
    have hg : g.IsFinite :=
      (Game.isFinite_cons_iff hn t₀ (emptyGame s) (by omega)).mpr (Game.isFinite_zero _)
    refine ⟨g, hg, ?_⟩
    rw [Game.signatureList_cons hn t₀ (emptyGame s) (by omega) (Game.isFinite_zero _),
      Game.signatureList_zero, List.append_nil, ht₀, hl_rep]
  · push Not at hall
    have hex : ∃ i, ∃ hi : i < l.length, l[i] ≠ n :=
      let ⟨k, hk⟩ := hall; ⟨k.1, k.2, hk⟩
    classical
    let i := Nat.find hex
    rcases Nat.find_spec hex with ⟨hi_lt_len, hi_ne⟩
    have hi_lt : i < n := hlen ▸ hi_lt_len
    cases l with
    | nil => simp at hlen; omega
    | cons a l' =>
        have hlen_cons : l'.length + 1 = n := by simpa using hlen
        rcases hpred with ⟨ha_eq, hstep⟩
        have ha_n : a = n := by omega
        have hi_pos : 0 < i := by
          by_contra h0
          have hi0 : i = 0 := by omega
          have h0_eq : (a :: l')[i]'hi_lt_len = (a :: l')[0] := by congr 1
          exact hi_ne (h0_eq.trans ha_n)
        have hprefix : ∀ u (_hu : u < i), (a :: l')[u]'(by omega) = n := fun u hu ↦ by
          by_contra hne
          exact Nat.find_min hex hu ⟨by omega, hne⟩
        have hi_prev : (a :: l')[i - 1]'(by omega) = n := hprefix (i - 1) (by omega)
        have hi_val : (a :: l')[i]'hi_lt_len = n - i := by
          have hst := hstep (i - 1) (by omega)
          have hidx : i - 1 + 1 = i := by omega
          have hlen' : l'.length - (i - 1) = n - i := by omega
          simp only [hidx, hi_prev, hlen'] at hst
          exact hst.resolve_left hi_ne
        let l₂ := (a :: l').drop i
        have hl₂_len : l₂.length = n - i := by simp [l₂, hlen_cons]
        have hl₂_pred : validSigListPred l₂ := by
          rcases List.exists_cons_of_length_pos (show 0 < l₂.length by omega) with ⟨b, bs, hbs⟩
          rw [hbs]
          have hb_eq : b = (a :: l')[i]'hi_lt_len := by
            have h0 : (b :: bs)[0] = l₂[0]'(by omega) := by simp [hbs]
            simpa [l₂] using h0
          have hbs_len : bs.length + 1 = n - i := by
            simpa [hl₂_len] using (congrArg List.length hbs).symm
          refine ⟨by omega, fun u hu ↦ ?_⟩
          have hu1 : (b :: bs)[u + 1]'(by simp; omega) = (a :: l')[i + u + 1]'(by omega) := by
            have h1 : (b :: bs)[u + 1]'(by simp; omega) = l₂[u + 1]'(by omega) := by simp [hbs]
            rw [h1]; simp [l₂, Nat.add_assoc]
          have hu0 : (b :: bs)[u]'(by simp; omega) = (a :: l')[i + u]'(by omega) := by
            have h0 : (b :: bs)[u]'(by simp; omega) = l₂[u]'(by omega) := by simp [hbs]
            rw [h0]; simp [l₂]
          rw [hu1, hu0]
          rcases hstep (i + u) (by omega) with h1 | h2
          · exact Or.inl h1
          · right; rw [h2]; omega
        obtain ⟨g', hg', hg'_sig⟩ :=
          ih (n - i) (by omega) (by omega) (by omega) l₂ hl₂_len hl₂_pred
        let t₀ := prefixTurn n i s hn hns hi_lt
        have ht₀ : removedCount t₀ = i := removedCount_prefixTurn hn hns hi_pos hi_lt
        have hk' : n - removedCount t₀ = n - i := by rw [ht₀]
        let gc := Game.cons t₀ g' hk'
        have hgc : gc.IsFinite := (Game.isFinite_cons_iff hn t₀ g' hk').mpr hg'
        refine ⟨gc, hgc, ?_⟩
        rw [Game.signatureList_cons hn t₀ g' hk' hg', ht₀, hg'_sig]
        have htake : (a :: l').take i = List.replicate i n :=
          List.ext_getElem (by simp [hlen_cons]; omega) fun u hu1 _ ↦ by
            rw [List.getElem_take, List.getElem_replicate]
            exact hprefix u (by simp [hlen_cons] at hu1; omega)
        rw [← htake, List.take_append_drop]

/-- Exact local-step characterization of valid signatures when `0 < n` and `n ≤ s`: a sequence
`sig : Fin n → ℕ` is the signature of a finite game if and only if `sig 0 = n` and at each step
`j`, either `sig (j + 1) = sig j` (eliminated on the same turn) or `sig (j + 1) = n - (j + 1)`
(starts a new elimination turn with `n - (j + 1)` active dice). -/
theorem mem_validSignatures_iff_step {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) {sig : Fin n → ℕ} :
    sig ∈ validSignatures n s ↔
      sig ⟨0, hn⟩ = n ∧
        ∀ j : Fin (n - 1),
          sig ⟨j.1 + 1, by omega⟩ = sig ⟨j.1, by omega⟩ ∨
            sig ⟨j.1 + 1, by omega⟩ = n - (j.1 + 1) := by
  rw [← validSigListPred_ofFn hn sig, mem_validSignatures_iff]
  refine ⟨?_, fun hpred ↦ ?_⟩
  · rintro ⟨g, hg, rfl⟩
    rw [g.ofFn_signature hg]
    exact validSigListPred_signatureList (g.duration hg) n s g hg rfl
  · obtain ⟨g, hg, hsig⟩ :=
      exists_game_of_validSigListPred n hn hns (List.ofFn sig) List.length_ofFn hpred
    exact ⟨g, hg, (g.signature_eq_iff_ofFn hg).mpr hsig⟩

/-- Every valid signature entry at index `i : Fin n` is at least `n - i.1`. -/
theorem le_apply_of_mem_validSignatures {n s : ℕ} {sig : Fin n → ℕ}
    (hsig : sig ∈ validSignatures n s) (i : Fin n) : n - i.1 ≤ sig i := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le i.1) i.2
  have hns : n ≤ s := by
    by_contra! hlt
    rw [validSignatures_eq_empty_of_lt hn hlt] at hsig
    exact hsig
  rcases (mem_validSignatures_iff_step hn hns).mp hsig with ⟨h0, hstep⟩
  obtain ⟨k, hk⟩ := i
  simp only
  induction k with
  | zero => simp [h0]
  | succ k ih =>
      have hk_prev : k < n := by omega
      have ihk : n - k ≤ sig ⟨k, hk_prev⟩ := ih hk_prev
      have hst := hstep ⟨k, by omega⟩
      simp only at hst
      rcases hst with heq | hnew <;> omega

private def sigFromChoices (n : ℕ) (b : Fin (n - 1) → Bool) : ℕ → ℕ
  | 0 => n
  | k + 1 =>
      if hk : k < n - 1 then
        if b ⟨k, hk⟩ then sigFromChoices n b k else n - (k + 1)
      else 0

private theorem sigFromChoices_ge {n : ℕ} (hn : 0 < n) (b : Fin (n - 1) → Bool) :
    ∀ k < n, n - k ≤ sigFromChoices n b k
  | 0, _ => by simp [sigFromChoices]
  | k + 1, hk => by
      have hk' : k < n - 1 := by omega
      simp only [sigFromChoices, hk', dite_true]
      split_ifs with hb
      · have ih := sigFromChoices_ge hn b k (by omega); omega
      · omega

private theorem sigFromChoices_reconstruct {n : ℕ} {sig : Fin n → ℕ} (hn : 0 < n)
    (h0 : sig ⟨0, hn⟩ = n)
    (hstep : ∀ j : Fin (n - 1),
      sig ⟨j.1 + 1, by omega⟩ = sig ⟨j.1, by omega⟩ ∨
        sig ⟨j.1 + 1, by omega⟩ = n - (j.1 + 1)) :
    ∀ (k : ℕ) (hk : k < n),
      sigFromChoices n (fun j ↦ decide (sig ⟨j.1 + 1, by omega⟩ = sig ⟨j.1, by omega⟩)) k =
        sig ⟨k, hk⟩
  | 0, _ => h0.symm
  | k + 1, hk => by
      have hk' : k < n - 1 := by omega
      simp only [sigFromChoices, hk', dite_true]
      rw [sigFromChoices_reconstruct hn h0 hstep k (by omega)]
      by_cases heq : sig ⟨k + 1, hk⟩ = sig ⟨k, by omega⟩
      · simp [heq]
      · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hst := hstep ⟨k, hk'⟩
        simp only at hst
        exact (hst.resolve_left heq).symm

/-- Explicit bijection between Boolean step-choice vectors `Fin (n - 1) → Bool` and
`validSignatures n s` when `0 < n` and `n ≤ s`. -/
def boolToValidSignaturesEquiv {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) :
    (Fin (n - 1) → Bool) ≃ validSignatures n s where
  toFun b :=
    ⟨fun i ↦ sigFromChoices n b i.1, by
      rw [mem_validSignatures_iff_step hn hns]
      refine ⟨rfl, fun j ↦ ?_⟩
      simp only [sigFromChoices, j.2, dite_true]
      cases b j <;> simp⟩
  invFun sig j := decide (sig.1 ⟨j.1 + 1, by omega⟩ = sig.1 ⟨j.1, by omega⟩)
  left_inv b := by
    funext j
    simp only [sigFromChoices, j.2, dite_true]
    cases hb : b j
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
      have hge := sigFromChoices_ge hn b j.1 (by omega); omega
    · simp
  right_inv := by
    rintro ⟨sig, hsig⟩
    rcases (mem_validSignatures_iff_step hn hns).mp hsig with ⟨h0, hstep⟩
    ext ⟨k, hk⟩
    exact sigFromChoices_reconstruct hn h0 hstep k hk

/-- Inductive block-counting identity `1 + ∑ i ∈ Icc 1 (n - 1), 2 ^ (i - 1) = 2 ^ (n - 1)` for
`0 < n`. -/
theorem one_add_sum_Icc_two_pow {n : ℕ} (hn : 0 < n) :
    1 + ∑ i ∈ Icc 1 (n - 1), 2 ^ (i - 1) = 2 ^ (n - 1) := by
  rcases n with _ | m
  · omega
  · simp only [Nat.add_sub_cancel_right]
    induction m with
    | zero => decide
    | succ m ih =>
        have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, sum_insert (by simp), Nat.add_sub_cancel_right]
        have hih := ih (Nat.succ_pos m)
        have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
        omega

/-- The number of valid signatures of a finite game with `n` active `s`-faced dice (`0 < n`,
`n ≤ s`) is `2 ^ (n - 1)`. -/
theorem ncard_validSignatures {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) :
    (validSignatures n s).ncard = 2 ^ (n - 1) := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (boolToValidSignaturesEquiv hn hns).symm,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

/-- `Nat.card` formulation of the `2 ^ (n - 1)` count of valid signatures for `0 < n` and
`n ≤ s`. -/
theorem natCard_validSignatures {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) :
    Nat.card (validSignatures n s) = 2 ^ (n - 1) := by
  rw [Nat.card_coe_set_eq, ncard_validSignatures hn hns]

/-- Recursive block-sum decomposition of `(validSignatures n s).ncard` matching the partition by
the number `i` of initial `n`s in a signature (`i = n` vs `1 ≤ i ≤ n - 1`). -/
theorem sum_validSignatures_block_count {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) :
    1 + ∑ i ∈ Icc 1 (n - 1), (validSignatures (n - i) s).ncard =
      (validSignatures n s).ncard := by
  rw [ncard_validSignatures hn hns]
  have hsum :
      ∑ i ∈ Icc 1 (n - 1), (validSignatures (n - i) s).ncard =
        ∑ j ∈ Icc 1 (n - 1), 2 ^ (j - 1) := by
    refine sum_bij (fun i _ ↦ n - i) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
      (fun j hj ↦ ⟨n - j, ?_, ?_⟩) (fun i hi ↦ ?_)
    · rw [mem_Icc] at hi ⊢; omega
    · rw [mem_Icc] at hi₁ hi₂; omega
    · rw [mem_Icc] at hj ⊢; omega
    · rw [mem_Icc] at hj; omega
    · rw [mem_Icc] at hi; exact ncard_validSignatures (by omega) (by omega)
  rw [hsum, one_add_sum_Icc_two_pow hn]

/-- Explicit enumeration of the `8` valid signatures for `(n, s) = (4, 6)`. -/
theorem validSignatures_four_six :
    validSignatures 4 6 =
      {![4, 4, 4, 4], ![4, 4, 4, 1], ![4, 4, 2, 2], ![4, 4, 2, 1],
       ![4, 3, 3, 3], ![4, 3, 3, 1], ![4, 3, 2, 2], ![4, 3, 2, 1]} := by
  ext sig
  rw [mem_validSignatures_iff_step (by decide) (by decide)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h0, hstep⟩
    have h1 := hstep ⟨0, by decide⟩
    have h2 := hstep ⟨1, by decide⟩
    have h3 := hstep ⟨2, by decide⟩
    change sig 0 = 4 at h0
    change sig 1 = sig 0 ∨ sig 1 = 3 at h1
    change sig 2 = sig 1 ∨ sig 2 = 2 at h2
    change sig 3 = sig 2 ∨ sig 3 = 1 at h3
    have hsig : sig = ![sig 0, sig 1, sig 2, sig 3] := by funext i; fin_cases i <;> rfl
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    all_goals
      rw [hsig, h3, h2, h1, h0]
      simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

end Papers.arxiv_2512_12262
