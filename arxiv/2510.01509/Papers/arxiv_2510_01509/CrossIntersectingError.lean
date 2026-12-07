module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Füredi, András Imolay, Ádám
   Schweitzer, "Clique Number of XOR-Powers of Kneser Graphs", arXiv:2510.01509v1,
   https://arxiv.org/abs/2510.01509, DOI: https://doi.org/10.37236/14969. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Cross-Intersecting Matchings and Explicit Error Bounds (`arXiv:2510.01509v1`)

Formalizes the definition of `k`-uniform cross-intersecting matchings, the per-matching size
upper bound `(𝒜 i).card ≤ k`, and the explicit error sequence `γ(k)` together with its small-`k`
values, exponential decay, and convergence to `0` from
`Furedi_Imolay_Schweitzer_kneser_xor_products.tex`.

## Main declarations

- `Papers.«arxiv-2510.01509».IsCrossIntersectingMatching`,
  `Papers.«arxiv-2510.01509».isCrossIntersectingMatching_def`,
  `Papers.«arxiv-2510.01509».isCrossIntersectingMatching_iff`,
  `Papers.«arxiv-2510.01509».card_le_of_isCrossIntersectingMatching`.
- `Papers.«arxiv-2510.01509».crossIntersectingMainTerm`,
  `Papers.«arxiv-2510.01509».crossIntersectingMainTerm_def`,
  `Papers.«arxiv-2510.01509».crossIntersectingError`,
  `Papers.«arxiv-2510.01509».crossIntersectingError_def`,
  `Papers.«arxiv-2510.01509».crossIntersectingError_of_lt`,
  `Papers.«arxiv-2510.01509».crossIntersectingError_of_le`,
  `Papers.«arxiv-2510.01509».crossIntersectingError_two`,
  `Papers.«arxiv-2510.01509».crossIntersectingError_three`,
  `Papers.«arxiv-2510.01509».crossIntersectingError_four_lt`,
  `Papers.«arxiv-2510.01509».crossIntersectingError_five_lt`,
  `Papers.«arxiv-2510.01509».three_pow_le_choose_two_mul`,
  `Papers.«arxiv-2510.01509».half_lt_crossIntersectingMainTerm`,
  `Papers.«arxiv-2510.01509».crossIntersectingMainTerm_le_one`,
  `Papers.«arxiv-2510.01509».crossIntersectingError_nonneg`,
  `Papers.«arxiv-2510.01509».crossIntersectingError_le_exponential`,
  `Papers.«arxiv-2510.01509».tendsto_crossIntersectingError`.

## Source correspondence

From `Furedi_Imolay_Schweitzer_kneser_xor_products.tex`:
- `\label{ss_cross}`: `Papers.«arxiv-2510.01509».IsCrossIntersectingMatching`,
  `Papers.«arxiv-2510.01509».card_le_of_isCrossIntersectingMatching`.
- `\label{cross-int}` & `\label{eq221}`:
  `Papers.«arxiv-2510.01509».crossIntersectingMainTerm`,
  `Papers.«arxiv-2510.01509».crossIntersectingError`, and its exponential decay bounds.
-/

public section

namespace Papers.arxiv_2510_01509

open Finset Function

/-! ### 1. Cross-intersecting matchings -/

section CrossIntersectingMatching

/-- A family `𝒜 : Fin t → Finset (Finset α)` is a `k`-uniform cross-intersecting matching if
`2 ≤ t`, `2 ≤ k`, every `𝒜 i` has cardinality at least `2` and consists of pairwise disjoint
`k`-element sets, and any two sets from distinct matchings `𝒜 i` and `𝒜 j` (`i ≠ j`)
intersect. -/
def IsCrossIntersectingMatching {α : Type*} {t : ℕ} (k : ℕ)
    (𝒜 : Fin t → Finset (Finset α)) : Prop :=
  2 ≤ t ∧ 2 ≤ k ∧ (∀ i, 2 ≤ (𝒜 i).card) ∧ (∀ i, ∀ X ∈ 𝒜 i, X.card = k) ∧
    (∀ i, (𝒜 i : Set (Finset α)).Pairwise Disjoint) ∧
    (∀ i j, i ≠ j → ∀ X ∈ 𝒜 i, ∀ Y ∈ 𝒜 j, ¬ Disjoint X Y)

/-- Definitional unfolding of `IsCrossIntersectingMatching`. -/
theorem isCrossIntersectingMatching_def {α : Type*} {t : ℕ} (k : ℕ)
    (𝒜 : Fin t → Finset (Finset α)) :
    IsCrossIntersectingMatching k 𝒜 =
      (2 ≤ t ∧ 2 ≤ k ∧ (∀ i, 2 ≤ (𝒜 i).card) ∧ (∀ i, ∀ X ∈ 𝒜 i, X.card = k) ∧
        (∀ i, (𝒜 i : Set (Finset α)).Pairwise Disjoint) ∧
        (∀ i j, i ≠ j → ∀ X ∈ 𝒜 i, ∀ Y ∈ 𝒜 j, ¬ Disjoint X Y)) := by
  rfl

/-- Characterization of `IsCrossIntersectingMatching`. -/
@[simp, grind =]
theorem isCrossIntersectingMatching_iff {α : Type*} {t k : ℕ}
    {𝒜 : Fin t → Finset (Finset α)} :
    IsCrossIntersectingMatching k 𝒜 ↔
      2 ≤ t ∧ 2 ≤ k ∧ (∀ i, 2 ≤ (𝒜 i).card) ∧ (∀ i, ∀ X ∈ 𝒜 i, X.card = k) ∧
        (∀ i, (𝒜 i : Set (Finset α)).Pairwise Disjoint) ∧
        (∀ i j, i ≠ j → ∀ X ∈ 𝒜 i, ∀ Y ∈ 𝒜 j, ¬ Disjoint X Y) := by
  rfl

/-- Every matching `𝒜 i` in a `k`-uniform cross-intersecting matching has at most `k` sets. -/
theorem card_le_of_isCrossIntersectingMatching {α : Type*} {t k : ℕ}
    {𝒜 : Fin t → Finset (Finset α)} (h𝒜 : IsCrossIntersectingMatching k 𝒜) (i : Fin t) :
    (𝒜 i).card ≤ k := by
  classical
  obtain ⟨ht, _, hcard2, hcardk, hdisj, hcross⟩ := h𝒜
  have hne_exists : ∃ j : Fin t, i ≠ j := by
    by_cases hi : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun h ↦ by have hv : i.val = 1 := congrArg Fin.val h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ hi (congrArg Fin.val h)⟩
  obtain ⟨j, hij⟩ := hne_exists
  obtain ⟨Y, hY⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide) (hcard2 j))
  have hdisj_inter : (𝒜 i : Set (Finset α)).PairwiseDisjoint (fun X ↦ X ∩ Y) :=
    fun _ hX₁ _ hX₂ hne ↦ ((hdisj i) hX₁ hX₂ hne).mono inter_subset_left inter_subset_left
  have hpos_inter : ∀ X ∈ 𝒜 i, 1 ≤ (X ∩ Y).card := fun X hX ↦ by
    have hnd : ¬ Disjoint X Y := hcross i j hij X hX Y hY
    rw [disjoint_iff_inter_eq_empty] at hnd
    exact Nat.succ_le_of_lt (card_pos.mpr (nonempty_iff_ne_empty.mpr hnd))
  calc
    (𝒜 i).card = ∑ _X ∈ 𝒜 i, 1 := by simp
    _ ≤ ∑ X ∈ 𝒜 i, (X ∩ Y).card := sum_le_sum fun X hX ↦ hpos_inter X hX
    _ = ((𝒜 i).biUnion (fun X ↦ X ∩ Y)).card := (card_biUnion hdisj_inter).symm
    _ ≤ Y.card := card_le_card (biUnion_subset.mpr fun X _ ↦ inter_subset_right)
    _ = k := hcardk j Y hY

end CrossIntersectingMatching

/-! ### 2. Explicit error function `γ(k)` and analytic bounds -/

section ErrorFunction

/-- The main Bonferroni lower-bound factor `1 - γ_main(k)` appearing in the proof of the
cross-intersecting matching bound:
`1 - (k - 2)(k - 3)/(2 * C(2k, k)) - (k - 2)/C(3k, 2k) - (k - 2) * C(2k, k) / C(3k, k)`. -/
noncomputable def crossIntersectingMainTerm (k : ℕ) : ℝ :=
  1 - ((k : ℝ) - 2) * ((k : ℝ) - 3) / (2 * ((2 * k).choose k : ℝ)) -
    ((k : ℝ) - 2) / ((3 * k).choose (2 * k) : ℝ) -
    ((k : ℝ) - 2) * ((2 * k).choose k : ℝ) / ((3 * k).choose k : ℝ)

/-- Definitional unfolding of `crossIntersectingMainTerm`. -/
theorem crossIntersectingMainTerm_def (k : ℕ) :
    crossIntersectingMainTerm k =
      1 - ((k : ℝ) - 2) * ((k : ℝ) - 3) / (2 * ((2 * k).choose k : ℝ)) -
        ((k : ℝ) - 2) / ((3 * k).choose (2 * k) : ℝ) -
        ((k : ℝ) - 2) * ((2 * k).choose k : ℝ) / ((3 * k).choose k : ℝ) := by
  rfl

/-- Explicit error sequence `γ(k)` for the cross-intersecting matching bound, equal to
`1 / crossIntersectingMainTerm k - 1` for `k ≥ 2` and `0` for `k < 2`. -/
noncomputable def crossIntersectingError (k : ℕ) : ℝ :=
  if k < 2 then 0 else 1 / crossIntersectingMainTerm k - 1

/-- Definitional unfolding of `crossIntersectingError`. -/
theorem crossIntersectingError_def (k : ℕ) :
    crossIntersectingError k = if k < 2 then 0 else 1 / crossIntersectingMainTerm k - 1 := by
  rfl

/-- Simplification of `crossIntersectingError` for `k < 2`. -/
@[simp]
theorem crossIntersectingError_of_lt {k : ℕ} (hk : k < 2) :
    crossIntersectingError k = 0 := by
  simp [crossIntersectingError_def, hk]

/-- Explicit formula for `crossIntersectingError` when `2 ≤ k`. -/
theorem crossIntersectingError_of_le {k : ℕ} (hk : 2 ≤ k) :
    crossIntersectingError k = 1 / crossIntersectingMainTerm k - 1 := by
  simp [crossIntersectingError_def, show ¬ k < 2 by omega]

private lemma choose_four_two : (4 : ℕ).choose 2 = 6 := by decide
private lemma choose_ten_five : (10 : ℕ).choose 5 = 252 := by decide

private lemma mainTerm_two : crossIntersectingMainTerm 2 = 1 := by
  rw [crossIntersectingMainTerm_def]
  norm_num [choose_four_two, show (6 : ℕ).choose 4 = 15 by decide,
    show (6 : ℕ).choose 2 = 15 by decide]

private lemma mainTerm_three : crossIntersectingMainTerm 3 = 3 / 4 := by
  rw [crossIntersectingMainTerm_def]
  norm_num [show (6 : ℕ).choose 3 = 20 by decide, show (9 : ℕ).choose 6 = 84 by decide,
    show (9 : ℕ).choose 3 = 84 by decide]

private lemma mainTerm_four : crossIntersectingMainTerm 4 = 4843 / 6930 := by
  rw [crossIntersectingMainTerm_def]
  norm_num [show (8 : ℕ).choose 4 = 70 by decide, show (12 : ℕ).choose 8 = 495 by decide,
    show (12 : ℕ).choose 4 = 495 by decide]

private lemma mainTerm_five : crossIntersectingMainTerm 5 = 803 / 1092 := by
  rw [crossIntersectingMainTerm_def]
  norm_num [choose_ten_five, show (15 : ℕ).choose 10 = 3003 by decide,
    show (15 : ℕ).choose 5 = 3003 by decide]

/-- Exact value `crossIntersectingError 2 = 0`. -/
@[simp] theorem crossIntersectingError_two : crossIntersectingError 2 = 0 := by
  rw [crossIntersectingError_of_le (by omega), mainTerm_two]; norm_num

/-- Exact value `crossIntersectingError 3 = 1 / 3`. -/
theorem crossIntersectingError_three : crossIntersectingError 3 = 1 / 3 := by
  rw [crossIntersectingError_of_le (by omega), mainTerm_three]; norm_num

/-- Strict numerical bound `crossIntersectingError 4 < 44 / 100`. -/
theorem crossIntersectingError_four_lt : crossIntersectingError 4 < 44 / 100 := by
  rw [crossIntersectingError_of_le (by omega), mainTerm_four]; norm_num

/-- Strict numerical bound `crossIntersectingError 5 < 36 / 100`. -/
theorem crossIntersectingError_five_lt : crossIntersectingError 5 < 36 / 100 := by
  rw [crossIntersectingError_of_le (by omega), mainTerm_five]; norm_num

private lemma choose_two_mul_factorial (k : ℕ) :
    (2 * k).choose k * k.factorial * k.factorial = (2 * k).factorial := by
  simpa [Nat.two_mul] using Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)

private lemma succ_mul_choose_two_mul (k : ℕ) :
    (k + 1) * (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
  have hfac : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  apply Nat.mul_right_cancel (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (k + 1)))
  calc
    (k + 1) * (2 * (k + 1)).choose (k + 1) * (k.factorial * (k + 1).factorial)
        = (2 * (k + 1)).choose (k + 1) * (k + 1).factorial * (k + 1).factorial := by
          rw [Nat.factorial_succ]; ring
    _ = (2 * (k + 1)).factorial := choose_two_mul_factorial (k + 1)
    _ = 2 * (k + 1) * (2 * k + 1) * ((2 * k).choose k * k.factorial * k.factorial) := by
          rw [hfac, choose_two_mul_factorial k]; ring
    _ = 2 * (2 * k + 1) * (2 * k).choose k * (k.factorial * (k + 1).factorial) := by
          rw [Nat.factorial_succ]; ring

private lemma choose_three_mul_succ (k : ℕ) :
    2 * (k + 1) * (2 * k + 1) * (3 * (k + 1)).choose (k + 1) =
      3 * (3 * k + 2) * (3 * k + 1) * (3 * k).choose k := by
  have h1 : (3 * (k + 1)).choose (k + 1) * (k + 1).factorial * (2 * k + 2).factorial =
      (3 * (k + 1)).factorial := by
    simpa [show 3 * (k + 1) - (k + 1) = 2 * k + 2 by omega] using
      Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ 3 * (k + 1))
  have h2 : (3 * k).choose k * k.factorial * (2 * k).factorial = (3 * k).factorial := by
    simpa [show 3 * k - k = 2 * k by omega] using
      Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 3 * k)
  have hfac3 : (3 * (k + 1)).factorial =
      (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (3 * k).factorial := by
    rw [show 3 * (k + 1) = (3 * k + 2) + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ, Nat.factorial_succ]; ring
  have hfac2 : (2 * k + 2).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
  apply Nat.mul_right_cancel
    (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos k) (Nat.factorial_pos k)) (Nat.factorial_pos (2 * k)))
  calc
    2 * (k + 1) * (2 * k + 1) * (3 * (k + 1)).choose (k + 1) *
        ((k + 1) * k.factorial * (2 * k).factorial)
        = (3 * (k + 1)).choose (k + 1) * (k + 1).factorial * (2 * k + 2).factorial := by
          rw [Nat.factorial_succ, hfac2]; ring
    _ = (3 * k + 3) * (3 * k + 2) * (3 * k + 1) *
          ((3 * k).choose k * k.factorial * (2 * k).factorial) := by rw [h1, hfac3, h2]
    _ = 3 * (3 * k + 2) * (3 * k + 1) * (3 * k).choose k *
          ((k + 1) * k.factorial * (2 * k).factorial) := by ring

/-- Exponential lower bound `3 ^ k ≤ (2 * k).choose k` for all `k ≥ 5`. -/
theorem three_pow_le_choose_two_mul {k : ℕ} (hk : 5 ≤ k) :
    3 ^ k ≤ (2 * k).choose k := by
  induction k, hk using Nat.le_induction with
  | base => rw [show 2 * 5 = 10 by rfl, choose_ten_five]; norm_num
  | succ k hk ih =>
    have hmul : (k + 1) * 3 ^ (k + 1) ≤ (k + 1) * (2 * (k + 1)).choose (k + 1) := by
      rw [succ_mul_choose_two_mul k, pow_succ]
      calc (k + 1) * (3 ^ k * 3) = 3 * (k + 1) * 3 ^ k := by ring
        _ ≤ 3 * (k + 1) * (2 * k).choose k := Nat.mul_le_mul_left _ ih
        _ ≤ 2 * (2 * k + 1) * (2 * k).choose k := Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)

private lemma three_pow_mul_choose_le (k : ℕ) :
    3 ^ k * (2 * k).choose k ≤ 2 ^ k * (3 * k).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep_aux : (k + 1) * (2 * (k + 1) * (2 * k + 1)) *
        (3 * (2 * (k + 1)).choose (k + 1) * (3 * k).choose k) ≤
        (k + 1) * (2 * (k + 1) * (2 * k + 1)) *
          (2 * (3 * (k + 1)).choose (k + 1) * (2 * k).choose k) := by
      calc (k + 1) * (2 * (k + 1) * (2 * k + 1)) *
            (3 * (2 * (k + 1)).choose (k + 1) * (3 * k).choose k)
            = 3 * (2 * (k + 1) * (2 * k + 1)) * ((k + 1) * (2 * (k + 1)).choose (k + 1)) *
                (3 * k).choose k := by ring
        _ = 6 * (k + 1) * (2 * (2 * k + 1) ^ 2) * (2 * k).choose k * (3 * k).choose k := by
              rw [succ_mul_choose_two_mul k]; ring
        _ ≤ 6 * (k + 1) * ((3 * k + 2) * (3 * k + 1)) * (2 * k).choose k * (3 * k).choose k :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by nlinarith)))
        _ = (k + 1) * (2 * (k + 1) * (2 * k + 1)) *
              (2 * (3 * (k + 1)).choose (k + 1) * (2 * k).choose k) := by
              rw [show 6 * (k + 1) * ((3 * k + 2) * (3 * k + 1)) * (2 * k).choose k *
                (3 * k).choose k = 2 * (k + 1) * (3 * (3 * k + 2) * (3 * k + 1) *
                (3 * k).choose k) * (2 * k).choose k by ring, ← choose_three_mul_succ k]; ring
    have hstep := Nat.le_of_mul_le_mul_left hstep_aux (by positivity)
    apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (by omega : k ≤ 3 * k))
    calc 3 ^ (k + 1) * (2 * (k + 1)).choose (k + 1) * (3 * k).choose k
          = 3 ^ k * (3 * (2 * (k + 1)).choose (k + 1) * (3 * k).choose k) := by rw [pow_succ]; ring
      _ ≤ 3 ^ k * (2 * (3 * (k + 1)).choose (k + 1) * (2 * k).choose k) :=
          Nat.mul_le_mul_left _ hstep
      _ = 2 * (3 * (k + 1)).choose (k + 1) * (3 ^ k * (2 * k).choose k) := by ring
      _ ≤ 2 * (3 * (k + 1)).choose (k + 1) * (2 ^ k * (3 * k).choose k) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (k + 1) * (3 * (k + 1)).choose (k + 1) * (3 * k).choose k := by rw [pow_succ]; ring

private lemma choose_two_mul_div_choose_three_mul_le (k : ℕ) :
    ((2 * k).choose k : ℝ) / ((3 * k).choose k : ℝ) ≤ (2 / 3 : ℝ) ^ k := by
  have hpos3 : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  have hposc : (0 : ℝ) < ((3 * k).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ 3 * k)
  have hnat : (3 : ℝ) ^ k * ((2 * k).choose k : ℝ) ≤ (2 : ℝ) ^ k * ((3 * k).choose k : ℝ) := by
    exact_mod_cast three_pow_mul_choose_le k
  rw [div_pow, div_le_div_iff₀ hposc hpos3]; linarith

private lemma tail_term1_antitone {k : ℕ} (hk : 6 ≤ k) :
    ((k : ℝ) - 2) * ((k : ℝ) - 3) / (2 * (3 : ℝ) ^ k) ≤ 12 / (2 * (3 : ℝ) ^ 6) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hkR : (6 : ℝ) ≤ k := by exact_mod_cast hk
    have hpos : (0 : ℝ) < 2 * (3 : ℝ) ^ k := by positivity
    have hpow : (0 : ℝ) ≤ (3 : ℝ) ^ k := by positivity
    have hpoly : ((k : ℝ) + 1 - 2) * ((k : ℝ) + 1 - 3) ≤
        3 * (((k : ℝ) - 2) * ((k : ℝ) - 3)) := by nlinarith
    refine le_trans ?_ ih
    rw [pow_succ, show (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 by push_cast; ring,
      div_le_div_iff₀ (by positivity) hpos]; nlinarith

private lemma tail_term2_antitone {k : ℕ} (hk : 6 ≤ k) :
    ((k : ℝ) - 2) / (3 : ℝ) ^ k ≤ 4 / (3 : ℝ) ^ 6 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hkR : (6 : ℝ) ≤ k := by exact_mod_cast hk
    have hpos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    refine le_trans ?_ ih
    rw [pow_succ, show (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 by push_cast; ring,
      div_le_div_iff₀ (by positivity) hpos]; nlinarith

private lemma tail_term3_antitone {k : ℕ} (hk : 6 ≤ k) :
    ((k : ℝ) - 2) * (2 / 3 : ℝ) ^ k ≤ 4 * (2 / 3 : ℝ) ^ 6 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hkR : (6 : ℝ) ≤ k := by exact_mod_cast hk
    have hpow : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ k := by positivity
    refine le_trans ?_ ih
    rw [pow_succ, show (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 by push_cast; ring]; nlinarith

/-- Lower bound `1 / 2 < crossIntersectingMainTerm k` for all `k ≥ 2`. -/
theorem half_lt_crossIntersectingMainTerm {k : ℕ} (hk : 2 ≤ k) :
    (1 / 2 : ℝ) < crossIntersectingMainTerm k := by
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k by omega) with
    rfl | rfl | rfl | rfl | hk6
  · rw [mainTerm_two]; norm_num
  · rw [mainTerm_three]; norm_num
  · rw [mainTerm_four]; norm_num
  · rw [mainTerm_five]; norm_num
  · rw [crossIntersectingMainTerm_def]
    have hpow2 : (3 : ℝ) ^ k ≤ ((2 * k).choose k : ℝ) := by
      exact_mod_cast three_pow_le_choose_two_mul (by omega)
    have hpow3 : (3 : ℝ) ^ k ≤ ((3 * k).choose k : ℝ) :=
      hpow2.trans (by exact_mod_cast Nat.choose_le_choose k (by omega : 2 * k ≤ 3 * k))
    have hsymm : (3 * k).choose (2 * k) = (3 * k).choose k := by
      rw [← Nat.choose_symm (by omega : 2 * k ≤ 3 * k), show 3 * k - 2 * k = k by omega]
    have hkR : (6 : ℝ) ≤ k := by exact_mod_cast hk6
    have ht1 : ((k : ℝ) - 2) * ((k : ℝ) - 3) / (2 * ((2 * k).choose k : ℝ)) ≤
        12 / (2 * (3 : ℝ) ^ 6) :=
      (div_le_div_of_nonneg_left (by nlinarith) (by positivity) (by linarith)).trans
        (tail_term1_antitone hk6)
    have ht2 : ((k : ℝ) - 2) / ((3 * k).choose (2 * k) : ℝ) ≤ 4 / (3 : ℝ) ^ 6 := by
      rw [hsymm]
      exact (div_le_div_of_nonneg_left (by linarith) (by positivity) hpow3).trans
        (tail_term2_antitone hk6)
    have ht3 : ((k : ℝ) - 2) * ((2 * k).choose k : ℝ) / ((3 * k).choose k : ℝ) ≤
        4 * (2 / 3 : ℝ) ^ 6 := by
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left (choose_two_mul_div_choose_three_mul_le k)
        (by linarith)).trans (tail_term3_antitone hk6)
    have hsum_lt : (12 : ℝ) / (2 * (3 : ℝ) ^ 6) + 4 / (3 : ℝ) ^ 6 + 4 * (2 / 3 : ℝ) ^ 6 < 1 / 2 :=
      by norm_num
    linarith

/-- Upper bound `crossIntersectingMainTerm k ≤ 1` for all `k ≥ 2`. -/
theorem crossIntersectingMainTerm_le_one {k : ℕ} (hk : 2 ≤ k) :
    crossIntersectingMainTerm k ≤ 1 := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · rw [mainTerm_two]
  · rw [crossIntersectingMainTerm_def]
    have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    have h2 : (0 : ℝ) ≤ (k : ℝ) - 2 := by linarith
    have h3 : (0 : ℝ) ≤ (k : ℝ) - 3 := by linarith
    have : 0 ≤ ((k : ℝ) - 2) * ((k : ℝ) - 3) / (2 * ((2 * k).choose k : ℝ)) := by positivity
    have : 0 ≤ ((k : ℝ) - 2) / ((3 * k).choose (2 * k) : ℝ) := by positivity
    have : 0 ≤ ((k : ℝ) - 2) * ((2 * k).choose k : ℝ) / ((3 * k).choose k : ℝ) := by positivity
    linarith

/-- Nonnegativity of `crossIntersectingError` for all `k`. -/
theorem crossIntersectingError_nonneg (k : ℕ) : 0 ≤ crossIntersectingError k := by
  by_cases hk : k < 2
  · simp [hk]
  · have hk2 : 2 ≤ k := by omega
    rw [crossIntersectingError_of_le hk2]
    have hpos : 0 < crossIntersectingMainTerm k := by
      linarith [half_lt_crossIntersectingMainTerm hk2]
    have hle : crossIntersectingMainTerm k ≤ 1 := crossIntersectingMainTerm_le_one hk2
    rw [sub_nonneg, le_div_iff₀ hpos]; linarith

private lemma nat_cast_le_div_mul_pow {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (k : ℝ) ≤ (1 / a) * (1 + a) ^ k := by
  have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ a) k
  have hmul : (a * k) * (1 / a) = k := by field_simp [ha.ne']
  nlinarith [show (0 : ℝ) < 1 / a by positivity]

/-- Exponential decay of `crossIntersectingError`: there exist `C > 0` and `r ∈ (0, 1)`
such that `|crossIntersectingError k| ≤ C * r ^ k` for all `k ≥ 2`. -/
theorem crossIntersectingError_le_exponential :
    ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ k ≥ 2, |crossIntersectingError k| ≤ C * r ^ k := by
  refine ⟨24, by norm_num, 3 / 4, ⟨by norm_num, by norm_num⟩, fun k hk ↦ ?_⟩
  rw [abs_of_nonneg (crossIntersectingError_nonneg k)]
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k by omega) with rfl | rfl | rfl | hk5
  · rw [crossIntersectingError_two]; norm_num
  · rw [crossIntersectingError_three]; norm_num
  · linarith [crossIntersectingError_four_lt,
      show (44 / 100 : ℝ) ≤ 24 * (3 / 4 : ℝ) ^ 4 by norm_num]
  · have hpos : 0 < crossIntersectingMainTerm k := by
      linarith [half_lt_crossIntersectingMainTerm hk]
    have henn : 0 ≤ crossIntersectingError k := crossIntersectingError_nonneg k
    rw [crossIntersectingError_of_le hk] at henn ⊢
    have hdiv : 1 / crossIntersectingMainTerm k - 1 ≤ 2 * (1 - crossIntersectingMainTerm k) := by
      have hmul : (1 / crossIntersectingMainTerm k - 1) * crossIntersectingMainTerm k =
          1 - crossIntersectingMainTerm k := by field_simp [hpos.ne']
      nlinarith [half_lt_crossIntersectingMainTerm hk]
    have hpow2 : (3 : ℝ) ^ k ≤ ((2 * k).choose k : ℝ) := by
      exact_mod_cast three_pow_le_choose_two_mul hk5
    have hpow3 : (3 : ℝ) ^ k ≤ ((3 * k).choose k : ℝ) :=
      hpow2.trans (by exact_mod_cast Nat.choose_le_choose k (by omega : 2 * k ≤ 3 * k))
    have hsymm : (3 * k).choose (2 * k) = (3 * k).choose k := by
      rw [← Nat.choose_symm (by omega : 2 * k ≤ 3 * k), show 3 * k - 2 * k = k by omega]
    have hkR : (5 : ℝ) ≤ k := by exact_mod_cast hk5
    have hk1 : (k : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ k := by
      have h := nat_cast_le_div_mul_pow (by norm_num : (0 : ℝ) < 1 / 2) k; norm_num at h; exact h
    have hk8 : (k : ℝ) ≤ 8 * (9 / 8 : ℝ) ^ k := by
      have h := nat_cast_le_div_mul_pow (by norm_num : (0 : ℝ) < 1 / 8) k; norm_num at h; exact h
    have hk_sq : (k : ℝ) ^ 2 ≤ 4 * (9 / 4 : ℝ) ^ k := calc
      (k : ℝ) ^ 2 ≤ (2 * (3 / 2 : ℝ) ^ k) ^ 2 := sq_le_sq' (by linarith) hk1
      _ = 4 * (9 / 4 : ℝ) ^ k := by rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
    have ht1 : ((k : ℝ) - 2) * ((k : ℝ) - 3) / (2 * ((2 * k).choose k : ℝ)) ≤
        2 * (3 / 4 : ℝ) ^ k := calc
      ((k : ℝ) - 2) * ((k : ℝ) - 3) / (2 * ((2 * k).choose k : ℝ))
          ≤ (k : ℝ) ^ 2 / (2 * (3 : ℝ) ^ k) :=
        div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by linarith)
      _ ≤ (4 * (9 / 4 : ℝ) ^ k) / (2 * (3 : ℝ) ^ k) :=
        div_le_div_of_nonneg_right hk_sq (by positivity)
      _ = 2 * (3 / 4 : ℝ) ^ k := by
        rw [show (9 / 4 : ℝ) ^ k = (3 / 4 : ℝ) ^ k * (3 : ℝ) ^ k by rw [← mul_pow]; norm_num]
        field_simp [show (3 : ℝ) ^ k ≠ 0 by positivity]; ring
    have ht2 : ((k : ℝ) - 2) / ((3 * k).choose (2 * k) : ℝ) ≤ 2 * (3 / 4 : ℝ) ^ k := by
      rw [hsymm]
      have hhalf_pow : (1 / 2 : ℝ) ^ k ≤ (3 / 4 : ℝ) ^ k :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) k
      calc ((k : ℝ) - 2) / ((3 * k).choose k : ℝ) ≤ (k : ℝ) / (3 : ℝ) ^ k :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) hpow3
        _ ≤ (2 * (3 / 2 : ℝ) ^ k) / (3 : ℝ) ^ k := div_le_div_of_nonneg_right hk1 (by positivity)
        _ = 2 * (1 / 2 : ℝ) ^ k := by
            rw [show (3 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ k * (3 : ℝ) ^ k by rw [← mul_pow]; norm_num]
            field_simp [show (3 : ℝ) ^ k ≠ 0 by positivity]
        _ ≤ 2 * (3 / 4 : ℝ) ^ k := by linarith
    have ht3 : ((k : ℝ) - 2) * ((2 * k).choose k : ℝ) / ((3 * k).choose k : ℝ) ≤
        8 * (3 / 4 : ℝ) ^ k := calc
      ((k : ℝ) - 2) * ((2 * k).choose k : ℝ) / ((3 * k).choose k : ℝ)
          ≤ ((k : ℝ) - 2) * (2 / 3 : ℝ) ^ k := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (choose_two_mul_div_choose_three_mul_le k) (by linarith)
      _ ≤ (8 * (9 / 8 : ℝ) ^ k) * (2 / 3 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 8 * (3 / 4 : ℝ) ^ k := by rw [mul_assoc, ← mul_pow]; norm_num
    have hdiff : 1 - crossIntersectingMainTerm k ≤ 12 * (3 / 4 : ℝ) ^ k := by
      rw [crossIntersectingMainTerm_def]; linarith
    linarith

/-- Convergence `crossIntersectingError k → 0` as `k → ∞`. -/
theorem tendsto_crossIntersectingError :
    Filter.Tendsto crossIntersectingError Filter.atTop (nhds 0) := by
  obtain ⟨C, _, r, ⟨hr0, hr1⟩, hbound⟩ := crossIntersectingError_le_exponential
  have h_tendsto : Filter.Tendsto (fun k : ℕ ↦ C * r ^ k) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_tendsto
    (Filter.Eventually.of_forall crossIntersectingError_nonneg) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  have hbk := hbound k hk; rwa [abs_of_nonneg (crossIntersectingError_nonneg k)] at hbk

end ErrorFunction

end Papers.arxiv_2510_01509
