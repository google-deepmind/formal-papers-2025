module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kada Williams, "A Correlation Inequality on
   Three Functions", arXiv:2502.14857, https://arxiv.org/abs/2502.14857v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2502_14857.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bound for Equal-Sized Upward-Closed Systems and the Five-Element Weighted Poset

This module formalizes the occupancy-density linear optimization proof of the upper bound
$\frac{|S_1|}{2^n} \le 3\rho \cdot \frac{1-\rho}{1+\rho}$ for three upward-closed set systems of
common density $\rho$ in $Q_n$, its global maximum $9 - 6\sqrt{2}$ at $\rho = \sqrt{2} - 1$ (along
with numerical enclosures and the $\rho = 3/8$ heuristic evaluation), and the five-element weighted
poset $P = \{a, A, p_1, p_2, p_3\}$ satisfying the weighted Harris–Kleitman inequality and
attaining $\frac{3p(1-p)}{1+p}$, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_14857.occupancyCount`, `Papers.arxiv_2502_14857.occupancySet`,
  `Papers.arxiv_2502_14857.occupancyDensity`: Occupancy multiplicity, occupancy classes for
  $i \in \{0, 1, 2, 3\}$, and normalized occupancy densities $s_0, s_1, s_2, s_3$.
* `Papers.arxiv_2502_14857.sum_occupancyDensity_eq_one`,
  `Papers.arxiv_2502_14857.linear_combination_occupancyDensity_eq`,
  `Papers.arxiv_2502_14857.rho_mul_occupancyDensity_two_le`,
  `Papers.arxiv_2502_14857.one_sub_rho_mul_occupancyDensity_one_le`: Partition normalization,
  total-density constraint $s_1 + 2s_2 + 3s_3 = 3\rho$, and Harris–Kleitman occupancy inequalities
  $\rho s_2 \le 3(1-\rho)s_3$ and $(1-\rho)s_1 \le 3\rho s_0$.
* `Papers.arxiv_2502_14857.lp_s1_upper_bound`, `Papers.arxiv_2502_14857.lp_s1_eq_bound_iff`,
  `Papers.arxiv_2502_14857.card_exactlyOne_div_two_pow_le`,
  `Papers.arxiv_2502_14857.card_exactlyOne_div_two_pow_le_of_card_eq`: Linear optimization bound,
  characterization of equality, and the density upper bound
  $|S_1|/2^n \le 3\rho \frac{1-\rho}{1+\rho}$ for equal-sized upward-closed set systems in $Q_n$.
* `Papers.arxiv_2502_14857.three_mul_one_sub_div_one_add_le_nine_sub_six_sqrt_two`,
  `Papers.arxiv_2502_14857.three_mul_one_sub_div_one_add_eq_max_iff`,
  `Papers.arxiv_2502_14857.card_exactlyOne_div_two_pow_le_nine_sub_six_sqrt_two`: Global maximum
  $9 - 6\sqrt{2} \approx 0.515$ at $\rho = \sqrt{2} - 1 \approx 0.414$, numerical enclosures,
  evaluation at $\rho = 3/8$, and uniform density bound across all equal-sized upward-closed
  triples.
* `Papers.arxiv_2502_14857.FivePoset`, `Papers.arxiv_2502_14857.fivePosetWeight`,
  `Papers.arxiv_2502_14857.fivePosetMeasure`, `Papers.arxiv_2502_14857.fivePosetArm`,
  `Papers.arxiv_2502_14857.sq_two_mul_div_one_add_le`,
  `Papers.arxiv_2502_14857.fivePoset_harris_kleitman`,
  `Papers.arxiv_2502_14857.fivePosetMeasure_exactlyOne_arms`: The five-element weighted poset
  $P = \{a, A, p_1, p_2, p_3\}$, its weighted Harris–Kleitman correlation inequality, and exact
  attainment of $\frac{3p(1-p)}{1+p}$ by its three upward-closed arms $\{p_i, A\}$.

## Source correspondence

* `arXiv:2502.14857v2` (`main.tex`), Section 1 (lines 61–68): Theorem 3,
  maximum $\approx 0.515$ at $\rho = \sqrt{2} - 1 \approx 0.414$, and the $\rho = 3/8$ heuristic.
* `arXiv:2502.14857v2` (`main.tex`), Section 3 (lines 81–94): Occupancy densities
  $(s_0, s_1, s_2, s_3)$, linear optimization proof of Theorem 3, and the
  five-element weighted poset $P = \{a, A, p_1, p_2, p_3\}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_14857

open scoped Finset

/-! ### Occupancy classes and normalized densities $s_0, s_1, s_2, s_3$ -/

/-- Number of set systems among `X`, `Y`, `Z` that contain the subset `A`. -/
def occupancyCount {α : Type*} [DecidableEq α]
    (X Y Z : Finset (Finset α)) (A : Finset α) : ℕ :=
  (if A ∈ X then 1 else 0) + (if A ∈ Y then 1 else 0) + (if A ∈ Z then 1 else 0)

/-- Definitional unfolding of `occupancyCount`. -/
theorem occupancyCount_def {α : Type*} [DecidableEq α]
    (X Y Z : Finset (Finset α)) (A : Finset α) :
    occupancyCount X Y Z A =
      (if A ∈ X then 1 else 0) + (if A ∈ Y then 1 else 0) + (if A ∈ Z then 1 else 0) := by
  rfl

/-- Every subset belongs to at most `3` of the three set systems `X`, `Y`, `Z`. -/
theorem occupancyCount_le_three {α : Type*} [DecidableEq α]
    (X Y Z : Finset (Finset α)) (A : Finset α) :
    occupancyCount X Y Z A ≤ 3 := by
  rw [occupancyCount_def]
  split_ifs <;> omega

/-- Family of subsets of `α` occurring in `i.val` many of the three set systems `X`, `Y`, `Z`. -/
def occupancySet {α : Type*} [DecidableEq α] [Fintype α]
    (i : Fin 4) (X Y Z : Finset (Finset α)) : Finset (Finset α) :=
  Finset.univ.filter fun A => occupancyCount X Y Z A = i.val

/-- Definitional unfolding of `occupancySet`. -/
theorem occupancySet_def {α : Type*} [DecidableEq α] [Fintype α]
    (i : Fin 4) (X Y Z : Finset (Finset α)) :
    occupancySet i X Y Z = Finset.univ.filter fun A => occupancyCount X Y Z A = i.val := by
  rfl

/-- Membership characterization for `occupancySet`. -/
@[grind =]
theorem mem_occupancySet {α : Type*} [DecidableEq α] [Fintype α]
    {i : Fin 4} {X Y Z : Finset (Finset α)} {A : Finset α} :
    A ∈ occupancySet i X Y Z ↔ occupancyCount X Y Z A = i.val := by
  simp [occupancySet_def]

/-- The `0`-occupancy class consists of subsets outside all three systems `X`, `Y`, `Z`. -/
@[simp, grind =]
theorem occupancySet_zero {α : Type*} [DecidableEq α] [Fintype α]
    (X Y Z : Finset (Finset α)) :
    occupancySet 0 X Y Z = Xᶜ ∩ Yᶜ ∩ Zᶜ := by
  ext A
  simp only [mem_occupancySet, occupancyCount_def, Fin.val_zero, Finset.mem_inter,
    Finset.mem_compl]
  by_cases hX : A ∈ X <;> by_cases hY : A ∈ Y <;> by_cases hZ : A ∈ Z <;> simp [hX, hY, hZ]

/-- The `1`-occupancy class coincides with `exactlyOne X Y Z`. -/
@[simp, grind =]
theorem occupancySet_one {α : Type*} [DecidableEq α] [Fintype α]
    (X Y Z : Finset (Finset α)) :
    occupancySet 1 X Y Z = exactlyOne X Y Z := by
  ext A
  simp only [mem_occupancySet, occupancyCount_def, Fin.val_one, mem_exactlyOne]
  by_cases hX : A ∈ X <;> by_cases hY : A ∈ Y <;> by_cases hZ : A ∈ Z <;> simp [hX, hY, hZ]

/-- The `2`-occupancy class coincides with `exactlyOne Xᶜ Yᶜ Zᶜ`. -/
@[simp, grind =]
theorem occupancySet_two {α : Type*} [DecidableEq α] [Fintype α]
    (X Y Z : Finset (Finset α)) :
    occupancySet 2 X Y Z = exactlyOne Xᶜ Yᶜ Zᶜ := by
  ext A
  simp only [mem_occupancySet, occupancyCount_def, mem_exactlyOne, Finset.mem_compl]
  change (if A ∈ X then 1 else 0) + (if A ∈ Y then 1 else 0) + (if A ∈ Z then 1 else 0) = 2 ↔ _
  by_cases hX : A ∈ X <;> by_cases hY : A ∈ Y <;> by_cases hZ : A ∈ Z <;> simp [hX, hY, hZ]

/-- The `3`-occupancy class is the triple intersection `X ∩ Y ∩ Z`. -/
@[simp, grind =]
theorem occupancySet_three {α : Type*} [DecidableEq α] [Fintype α]
    (X Y Z : Finset (Finset α)) :
    occupancySet 3 X Y Z = X ∩ Y ∩ Z := by
  ext A
  simp only [mem_occupancySet, occupancyCount_def, Finset.mem_inter]
  change (if A ∈ X then 1 else 0) + (if A ∈ Y then 1 else 0) + (if A ∈ Z then 1 else 0) = 3 ↔ _
  by_cases hX : A ∈ X <;> by_cases hY : A ∈ Y <;> by_cases hZ : A ∈ Z <;> simp [hX, hY, hZ]

/-- Normalized occupancy density $s_i = |S_i| / 2^n$ of subsets in $Q_n$ belonging to `i.val` many
of the set systems `X`, `Y`, `Z`. -/
noncomputable def occupancyDensity {n : ℕ} (i : Fin 4)
    (X Y Z : Finset (Finset (Fin n))) : ℝ :=
  (#(occupancySet i X Y Z) : ℝ) / 2 ^ n

/-- Definitional unfolding of `occupancyDensity`. -/
theorem occupancyDensity_def {n : ℕ} (i : Fin 4)
    (X Y Z : Finset (Finset (Fin n))) :
    occupancyDensity i X Y Z = (#(occupancySet i X Y Z) : ℝ) / 2 ^ n := by
  rfl

/-- Cardinality of `occupancySet i X Y Z` expressed as `occupancyDensity i X Y Z * 2 ^ n`. -/
theorem card_occupancySet_eq_occupancyDensity_mul_two_pow {n : ℕ} (i : Fin 4)
    (X Y Z : Finset (Finset (Fin n))) :
    (#(occupancySet i X Y Z) : ℝ) = occupancyDensity i X Y Z * 2 ^ n := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [occupancyDensity_def, div_mul_cancel₀ _ h2]

/-- Every occupancy density is nonnegative. -/
theorem occupancyDensity_nonneg {n : ℕ} (i : Fin 4)
    (X Y Z : Finset (Finset (Fin n))) :
    0 ≤ occupancyDensity i X Y Z := by
  rw [occupancyDensity_def]
  positivity

/-- Every occupancy density is at most `1`. -/
theorem occupancyDensity_le_one {n : ℕ} (i : Fin 4)
    (X Y Z : Finset (Finset (Fin n))) :
    occupancyDensity i X Y Z ≤ 1 := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hle_nat : #(occupancySet i X Y Z) ≤ 2 ^ n := by
    simpa only [Fintype.card_finset, Fintype.card_fin] using
      Finset.card_le_univ (occupancySet i X Y Z)
  have hle : (#(occupancySet i X Y Z) : ℝ) ≤ 2 ^ n := by exact_mod_cast hle_nat
  rw [occupancyDensity_def, div_le_one h2]
  exact hle

/-- Identification of $s_0$ with `#(Xᶜ ∩ Yᶜ ∩ Zᶜ) / 2 ^ n`. -/
theorem occupancyDensity_zero_eq {n : ℕ} (X Y Z : Finset (Finset (Fin n))) :
    occupancyDensity 0 X Y Z = (#(Xᶜ ∩ Yᶜ ∩ Zᶜ) : ℝ) / 2 ^ n := by
  simp [occupancyDensity_def]

/-- Identification of $s_1$ with `#(exactlyOne X Y Z) / 2 ^ n`. -/
theorem occupancyDensity_one_eq {n : ℕ} (X Y Z : Finset (Finset (Fin n))) :
    occupancyDensity 1 X Y Z = (#(exactlyOne X Y Z) : ℝ) / 2 ^ n := by
  simp [occupancyDensity_def]

/-- Identification of $s_2$ with `#(exactlyOne Xᶜ Yᶜ Zᶜ) / 2 ^ n`. -/
theorem occupancyDensity_two_eq {n : ℕ} (X Y Z : Finset (Finset (Fin n))) :
    occupancyDensity 2 X Y Z = (#(exactlyOne Xᶜ Yᶜ Zᶜ) : ℝ) / 2 ^ n := by
  simp [occupancyDensity_def]

/-- Identification of $s_3$ with `#(X ∩ Y ∩ Z) / 2 ^ n`. -/
theorem occupancyDensity_three_eq {n : ℕ} (X Y Z : Finset (Finset (Fin n))) :
    occupancyDensity 3 X Y Z = (#(X ∩ Y ∩ Z) : ℝ) / 2 ^ n := by
  simp [occupancyDensity_def]

/-- Partition normalization $s_0 + s_1 + s_2 + s_3 = 1$ of the four occupancy densities. -/
theorem sum_occupancyDensity_eq_one {n : ℕ} (X Y Z : Finset (Finset (Fin n))) :
    occupancyDensity 0 X Y Z + occupancyDensity 1 X Y Z +
      occupancyDensity 2 X Y Z + occupancyDensity 3 X Y Z = 1 := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hpart := card_partition_three X Y Z
  rw [Fintype.card_fin] at hpart
  have hpart_real :
      (#(Xᶜ ∩ Yᶜ ∩ Zᶜ) : ℝ) + (#(exactlyOne X Y Z) : ℝ) +
        (#(exactlyOne Xᶜ Yᶜ Zᶜ) : ℝ) + (#(X ∩ Y ∩ Z) : ℝ) = 2 ^ n := by
    exact_mod_cast hpart
  rw [occupancyDensity_zero_eq, occupancyDensity_one_eq, occupancyDensity_two_eq,
    occupancyDensity_three_eq, ← add_div, ← add_div, ← add_div, hpart_real, div_self h2]

/-- Finset-sum formulation of the normalization $\sum_{i=0}^3 s_i = 1$. -/
theorem sum_fin_occupancyDensity_eq_one {n : ℕ} (X Y Z : Finset (Finset (Fin n))) :
    (∑ i : Fin 4, occupancyDensity i X Y Z) = 1 := by
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simpa [add_assoc] using sum_occupancyDensity_eq_one X Y Z

/-- General double-counting identity $s_1 + 2s_2 + 3s_3 = (|X| + |Y| + |Z|) / 2^n$. -/
theorem occupancyDensity_linear_combination_general {n : ℕ}
    (X Y Z : Finset (Finset (Fin n))) :
    occupancyDensity 1 X Y Z + 2 * occupancyDensity 2 X Y Z +
      3 * occupancyDensity 3 X Y Z = ((#X : ℝ) + (#Y : ℝ) + (#Z : ℝ)) / 2 ^ n := by
  have hcount :
      (#X : ℝ) + (#Y : ℝ) + (#Z : ℝ) =
        (#(exactlyOne X Y Z) : ℝ) + 2 * (#(exactlyOne Xᶜ Yᶜ Zᶜ) : ℝ) +
          3 * (#(X ∩ Y ∩ Z) : ℝ) := by
    exact_mod_cast card_add_three_eq X Y Z
  rw [occupancyDensity_one_eq, occupancyDensity_two_eq, occupancyDensity_three_eq, hcount]
  ring

/-- Total-density identity $s_1 + 2s_2 + 3s_3 = 3\rho$ for three set systems of common density
`ρ`. -/
theorem linear_combination_occupancyDensity_eq {n : ℕ}
    {X Y Z : Finset (Finset (Fin n))} {ρ : ℝ}
    (hX_card : (#X : ℝ) = ρ * 2 ^ n)
    (hY_card : (#Y : ℝ) = ρ * 2 ^ n)
    (hZ_card : (#Z : ℝ) = ρ * 2 ^ n) :
    occupancyDensity 1 X Y Z + 2 * occupancyDensity 2 X Y Z +
      3 * occupancyDensity 3 X Y Z = 3 * ρ := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [occupancyDensity_linear_combination_general, hX_card, hY_card, hZ_card, div_eq_iff h2]
  ring

private theorem card_inter_add_card_inter_compl_aux {α : Type*} [DecidableEq α] [Fintype α]
    (U V : Finset α) : #(U ∩ V) + #(U ∩ Vᶜ) = #U := by
  have hd : Disjoint (U ∩ V) (U ∩ Vᶜ) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_inter, Finset.mem_compl] at h1 h2
    exact h2.2 h1.2
  have hu : (U ∩ V) ∪ (U ∩ Vᶜ) = U := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
    by_cases hx : x ∈ V <;> simp [hx]
  rw [← Finset.card_union_of_disjoint hd, hu]

private theorem card_inter_pairs_eq_nat {α : Type*} [DecidableEq α] [Fintype α]
    (A B C : Finset (Finset α)) :
    #(A ∩ B) + #(B ∩ C) + #(C ∩ A) = #(exactlyOne Aᶜ Bᶜ Cᶜ) + 3 * #(A ∩ B ∩ C) := by
  have h1 := card_inter_add_card_inter_compl_aux (A ∩ B) C
  have h2 := card_inter_add_card_inter_compl_aux (B ∩ C) A
  have h3 := card_inter_add_card_inter_compl_aux (C ∩ A) B
  have hBCA : B ∩ C ∩ A = A ∩ B ∩ C := by ext S; simp only [Finset.mem_inter]; tauto
  have hBCAc : B ∩ C ∩ Aᶜ = Aᶜ ∩ B ∩ C := by
    ext S; simp only [Finset.mem_inter, Finset.mem_compl]; tauto
  have hCAB : C ∩ A ∩ B = A ∩ B ∩ C := by ext S; simp only [Finset.mem_inter]; tauto
  have hCABc : C ∩ A ∩ Bᶜ = A ∩ Bᶜ ∩ C := by
    ext S; simp only [Finset.mem_inter, Finset.mem_compl]; tauto
  have hc2 := card_exactlyOne Aᶜ Bᶜ Cᶜ
  simp only [compl_compl] at hc2
  rw [hBCA, hBCAc] at h2
  rw [hCAB, hCABc] at h3
  omega

/-- Double-counting identity for the sum of pairwise intersection cardinalities in terms of $s_2$
and $s_3$. -/
theorem card_inter_pairs_add_eq {n : ℕ} (X Y Z : Finset (Finset (Fin n))) :
    (#(X ∩ Y) : ℝ) + (#(Y ∩ Z) : ℝ) + (#(Z ∩ X) : ℝ) =
      (occupancyDensity 2 X Y Z + 3 * occupancyDensity 3 X Y Z) * 2 ^ n := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hnat :
      (#(X ∩ Y) : ℝ) + (#(Y ∩ Z) : ℝ) + (#(Z ∩ X) : ℝ) =
        (#(exactlyOne Xᶜ Yᶜ Zᶜ) : ℝ) + 3 * (#(X ∩ Y ∩ Z) : ℝ) := by
    exact_mod_cast card_inter_pairs_eq_nat X Y Z
  rw [hnat, occupancyDensity_two_eq, occupancyDensity_three_eq]
  field_simp [h2]

/-- Double-counting identity for the sum of pairwise complement-intersection cardinalities in terms
of $s_0$ and $s_1$. -/
theorem card_compl_inter_pairs_add_eq {n : ℕ} (X Y Z : Finset (Finset (Fin n))) :
    (#(Xᶜ ∩ Yᶜ) : ℝ) + (#(Yᶜ ∩ Zᶜ) : ℝ) + (#(Zᶜ ∩ Xᶜ) : ℝ) =
      (3 * occupancyDensity 0 X Y Z + occupancyDensity 1 X Y Z) * 2 ^ n := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hnat0 := card_inter_pairs_eq_nat Xᶜ Yᶜ Zᶜ
  simp only [compl_compl] at hnat0
  have hnat :
      (#(Xᶜ ∩ Yᶜ) : ℝ) + (#(Yᶜ ∩ Zᶜ) : ℝ) + (#(Zᶜ ∩ Xᶜ) : ℝ) =
        (#(exactlyOne X Y Z) : ℝ) + 3 * (#(Xᶜ ∩ Yᶜ ∩ Zᶜ) : ℝ) := by
    exact_mod_cast hnat0
  rw [hnat, occupancyDensity_zero_eq, occupancyDensity_one_eq]
  field_simp [h2]
  ring

/-- Correlation inequality $\rho s_2 \le 3(1 - \rho) s_3$ obtained by summing the three cyclic
Harris–Kleitman bounds on `X ∩ Y ∩ Z`. -/
theorem rho_mul_occupancyDensity_two_le {n : ℕ}
    {X Y Z : Finset (Finset (Fin n))} {ρ : ℝ}
    (hX : IsUpperSet (X : Set (Finset (Fin n))))
    (hY : IsUpperSet (Y : Set (Finset (Fin n))))
    (hZ : IsUpperSet (Z : Set (Finset (Fin n))))
    (hX_card : (#X : ℝ) = ρ * 2 ^ n)
    (hY_card : (#Y : ℝ) = ρ * 2 ^ n)
    (hZ_card : (#Z : ℝ) = ρ * 2 ^ n) :
    ρ * occupancyDensity 2 X Y Z ≤ 3 * (1 - ρ) * occupancyDensity 3 X Y Z := by
  have h2_pos : (0 : ℝ) < 2 ^ n := by positivity
  have h2_ne : (2 : ℝ) ^ n ≠ 0 := ne_of_gt h2_pos
  have h1 := mul_card_inter_le_card_three_inter hX hY hZ
  have h2 := mul_card_inter_le_card_three_inter hY hZ hX
  have h3 := mul_card_inter_le_card_three_inter hZ hX hY
  have hYZX : Y ∩ Z ∩ X = X ∩ Y ∩ Z := by ext S; simp only [Finset.mem_inter]; tauto
  have hZXY : Z ∩ X ∩ Y = X ∩ Y ∩ Z := by ext S; simp only [Finset.mem_inter]; tauto
  rw [hZ_card, mul_div_cancel_right₀ _ h2_ne] at h1
  rw [hX_card, mul_div_cancel_right₀ _ h2_ne, hYZX] at h2
  rw [hY_card, mul_div_cancel_right₀ _ h2_ne, hZXY] at h3
  have hsum :
      ρ * ((#(X ∩ Y) : ℝ) + (#(Y ∩ Z) : ℝ) + (#(Z ∩ X) : ℝ)) ≤
        3 * (#(X ∩ Y ∩ Z) : ℝ) := by
    linarith
  rw [card_inter_pairs_add_eq,
    ← occupancySet_three X Y Z, card_occupancySet_eq_occupancyDensity_mul_two_pow] at hsum
  have hdiv :
      ρ * (occupancyDensity 2 X Y Z + 3 * occupancyDensity 3 X Y Z) ≤
        3 * occupancyDensity 3 X Y Z := by
    nlinarith
  linarith

/-- Complement correlation inequality $(1 - \rho) s_1 \le 3\rho s_0$ obtained by summing the three
cyclic Harris–Kleitman bounds on `Xᶜ ∩ Yᶜ ∩ Zᶜ`. -/
theorem one_sub_rho_mul_occupancyDensity_one_le {n : ℕ}
    {X Y Z : Finset (Finset (Fin n))} {ρ : ℝ}
    (hX : IsUpperSet (X : Set (Finset (Fin n))))
    (hY : IsUpperSet (Y : Set (Finset (Fin n))))
    (hZ : IsUpperSet (Z : Set (Finset (Fin n))))
    (hX_card : (#X : ℝ) = ρ * 2 ^ n)
    (hY_card : (#Y : ℝ) = ρ * 2 ^ n)
    (hZ_card : (#Z : ℝ) = ρ * 2 ^ n) :
    (1 - ρ) * occupancyDensity 1 X Y Z ≤ 3 * ρ * occupancyDensity 0 X Y Z := by
  have h2_pos : (0 : ℝ) < 2 ^ n := by positivity
  have h2_ne : (2 : ℝ) ^ n ≠ 0 := ne_of_gt h2_pos
  have h1 := mul_card_compl_inter_le_card_three_compl_inter hX hY hZ
  have h2 := mul_card_compl_inter_le_card_three_compl_inter hY hZ hX
  have h3 := mul_card_compl_inter_le_card_three_compl_inter hZ hX hY
  have hYZX : Yᶜ ∩ Zᶜ ∩ Xᶜ = Xᶜ ∩ Yᶜ ∩ Zᶜ := by ext S; simp only [Finset.mem_inter]; tauto
  have hZXY : Zᶜ ∩ Xᶜ ∩ Yᶜ = Xᶜ ∩ Yᶜ ∩ Zᶜ := by ext S; simp only [Finset.mem_inter]; tauto
  have hXc : (#Xᶜ : ℝ) / 2 ^ n = 1 - ρ := by
    rw [card_compl_finset_real, hX_card, div_eq_iff h2_ne]; ring
  have hYc : (#Yᶜ : ℝ) / 2 ^ n = 1 - ρ := by
    rw [card_compl_finset_real, hY_card, div_eq_iff h2_ne]; ring
  have hZc : (#Zᶜ : ℝ) / 2 ^ n = 1 - ρ := by
    rw [card_compl_finset_real, hZ_card, div_eq_iff h2_ne]; ring
  rw [hZc] at h1
  rw [hXc, hYZX] at h2
  rw [hYc, hZXY] at h3
  have hsum :
      (1 - ρ) * ((#(Xᶜ ∩ Yᶜ) : ℝ) + (#(Yᶜ ∩ Zᶜ) : ℝ) + (#(Zᶜ ∩ Xᶜ) : ℝ)) ≤
        3 * (#(Xᶜ ∩ Yᶜ ∩ Zᶜ) : ℝ) := by
    linarith
  rw [card_compl_inter_pairs_add_eq,
    ← occupancySet_zero X Y Z, card_occupancySet_eq_occupancyDensity_mul_two_pow] at hsum
  have hdiv :
      (1 - ρ) * (3 * occupancyDensity 0 X Y Z + occupancyDensity 1 X Y Z) ≤
        3 * occupancyDensity 0 X Y Z := by
    nlinarith
  linarith

/-! ### Linear optimization problem, equal-density upper bound, and global maximum -/

/-- Exact linear elimination identity expressing `(1 + ρ) * s₁` in terms of `3 * ρ * (1 - ρ)` and
the slack terms `3 * ρ * s₀ - (1 - ρ) * s₁` and `ρ * s₂`. -/
theorem lp_s1_identity {s₀ s₁ s₂ s₃ ρ : ℝ}
    (hsum : s₀ + s₁ + s₂ + s₃ = 1)
    (hlin : s₁ + 2 * s₂ + 3 * s₃ = 3 * ρ) :
    (1 + ρ) * s₁ = 3 * ρ * (1 - ρ) - (3 * ρ * s₀ - (1 - ρ) * s₁) - ρ * s₂ := by
  have hs₀ : 3 * s₀ = 3 * (1 - ρ) - 2 * s₁ - s₂ := by linarith
  calc
    (1 + ρ) * s₁
      = 3 * ρ * (1 - ρ) - ρ * (3 * (1 - ρ) - 2 * s₁ - s₂) + (1 - ρ) * s₁ - ρ * s₂ := by ring
    _ = 3 * ρ * (1 - ρ) - ρ * (3 * s₀) + (1 - ρ) * s₁ - ρ * s₂ := by rw [hs₀]
    _ = 3 * ρ * (1 - ρ) - (3 * ρ * s₀ - (1 - ρ) * s₁) - ρ * s₂ := by ring

/-- Upper bound for the occupancy linear program: any real quadruple `(s₀, s₁, s₂, s₃)` satisfying
`0 ≤ ρ`, `0 ≤ s₂`, `s₀ + s₁ + s₂ + s₃ = 1`, `s₁ + 2 * s₂ + 3 * s₃ = 3 * ρ`, and
`(1 - ρ) * s₁ ≤ 3 * ρ * s₀` obeys `s₁ ≤ 3 * ρ * ((1 - ρ) / (1 + ρ))`. -/
theorem lp_s1_upper_bound {s₀ s₁ s₂ s₃ ρ : ℝ}
    (hρ0 : 0 ≤ ρ)
    (hs₂ : 0 ≤ s₂)
    (hsum : s₀ + s₁ + s₂ + s₃ = 1)
    (hlin : s₁ + 2 * s₂ + 3 * s₃ = 3 * ρ)
    (hcorr : (1 - ρ) * s₁ ≤ 3 * ρ * s₀) :
    s₁ ≤ 3 * ρ * ((1 - ρ) / (1 + ρ)) := by
  have h1ρ : 0 < 1 + ρ := by linarith
  have hid := lp_s1_identity hsum hlin
  have hslack1 : 0 ≤ 3 * ρ * s₀ - (1 - ρ) * s₁ := by linarith
  have hslack2 : 0 ≤ ρ * s₂ := mul_nonneg hρ0 hs₂
  have hmul : (1 + ρ) * s₁ ≤ 3 * ρ * (1 - ρ) := by linarith
  rw [← mul_div_assoc, le_div_iff₀ h1ρ, mul_comm]
  exact hmul

/-- Equality characterization in the occupancy linear program for `0 < ρ`: the upper bound
`s₁ = 3 * ρ * ((1 - ρ) / (1 + ρ))` is attained if and only if both `3 * ρ * s₀ = (1 - ρ) * s₁` and
`s₂ = 0`. -/
theorem lp_s1_eq_bound_iff {s₀ s₁ s₂ s₃ ρ : ℝ}
    (hρ0 : 0 < ρ)
    (hs₂ : 0 ≤ s₂)
    (hsum : s₀ + s₁ + s₂ + s₃ = 1)
    (hlin : s₁ + 2 * s₂ + 3 * s₃ = 3 * ρ)
    (hcorr : (1 - ρ) * s₁ ≤ 3 * ρ * s₀) :
    s₁ = 3 * ρ * ((1 - ρ) / (1 + ρ)) ↔ 3 * ρ * s₀ = (1 - ρ) * s₁ ∧ s₂ = 0 := by
  have h1ρ : 0 < 1 + ρ := by linarith
  have h1ρ_ne : 1 + ρ ≠ 0 := ne_of_gt h1ρ
  have hid := lp_s1_identity hsum hlin
  have hslack1 : 0 ≤ 3 * ρ * s₀ - (1 - ρ) * s₁ := by linarith
  have hslack2 : 0 ≤ ρ * s₂ := mul_nonneg (le_of_lt hρ0) hs₂
  constructor
  · intro heq
    have hmul : (1 + ρ) * s₁ = 3 * ρ * (1 - ρ) := by
      rw [heq, ← mul_div_assoc, mul_comm, div_mul_cancel₀ _ h1ρ_ne]
    have hzero_slack : 3 * ρ * s₀ - (1 - ρ) * s₁ = 0 ∧ ρ * s₂ = 0 := by
      constructor <;> linarith
    refine ⟨by linarith [hzero_slack.1], ?_⟩
    rcases mul_eq_zero.1 hzero_slack.2 with hρz | hs₂z
    · linarith
    · exact hs₂z
  · rintro ⟨h1, rfl⟩
    have hmul : (1 + ρ) * s₁ = 3 * ρ * (1 - ρ) := by linarith
    rw [← mul_div_assoc, eq_div_iff h1ρ_ne]
    linarith

/-- Closed-form coordinates of the unique extremal solution of the occupancy linear system when
`3 * ρ * s₀ = (1 - ρ) * s₁` and `s₂ = 0` for `0 < ρ`. -/
theorem lp_extremal_coordinates {s₀ s₁ s₂ s₃ ρ : ℝ}
    (hρ0 : 0 < ρ)
    (hsum : s₀ + s₁ + s₂ + s₃ = 1)
    (hlin : s₁ + 2 * s₂ + 3 * s₃ = 3 * ρ)
    (hcorr_eq : 3 * ρ * s₀ = (1 - ρ) * s₁)
    (hs₂_zero : s₂ = 0) :
    s₀ = (1 - ρ) ^ 2 / (1 + ρ) ∧
      s₁ = 3 * ρ * ((1 - ρ) / (1 + ρ)) ∧
      s₃ = 2 * ρ ^ 2 / (1 + ρ) := by
  have h1ρ_ne : 1 + ρ ≠ 0 := by linarith
  have hs₁ : s₁ = 3 * ρ * ((1 - ρ) / (1 + ρ)) :=
    (lp_s1_eq_bound_iff hρ0 (by linarith) hsum hlin (by linarith)).2 ⟨hcorr_eq, hs₂_zero⟩
  have hs₀ : s₀ = (1 - ρ) ^ 2 / (1 + ρ) := by
    have hmul : 3 * ρ * s₀ = 3 * ρ * ((1 - ρ) ^ 2 / (1 + ρ)) := by
      rw [hcorr_eq, hs₁]
      ring
    have h3ρ_ne : 3 * ρ ≠ 0 := by linarith
    exact mul_left_cancel₀ h3ρ_ne hmul
  have hs₃ : s₃ = 2 * ρ ^ 2 / (1 + ρ) := by
    have h3s₃ : 3 * s₃ = 3 * ρ - s₁ := by linarith
    rw [eq_div_iff h1ρ_ne]
    have hcalc : 3 * (s₃ * (1 + ρ)) = 3 * (2 * ρ ^ 2) := by
      calc
        3 * (s₃ * (1 + ρ)) = (3 * s₃) * (1 + ρ) := by ring
        _ = (3 * ρ - s₁) * (1 + ρ) := by rw [h3s₃]
        _ = (3 * ρ - 3 * ρ * ((1 - ρ) / (1 + ρ))) * (1 + ρ) := by rw [hs₁]
        _ = 3 * ρ * (1 + ρ) - 3 * ρ * ((1 - ρ) / (1 + ρ) * (1 + ρ)) := by ring
        _ = 3 * ρ * (1 + ρ) - 3 * ρ * (1 - ρ) := by rw [div_mul_cancel₀ _ h1ρ_ne]
        _ = 3 * (2 * ρ ^ 2) := by ring
    linarith
  exact ⟨hs₀, hs₁, hs₃⟩

/-- Upper bound $\frac{|S_1|}{2^n} \le 3\rho \cdot \frac{1-\rho}{1+\rho}$ on the density of subsets
belonging to exactly one of three upward-closed set systems `X`, `Y`, `Z` in $Q_n$ of common
density `ρ`. -/
theorem card_exactlyOne_div_two_pow_le {n : ℕ}
    {X Y Z : Finset (Finset (Fin n))} {ρ : ℝ}
    (hX : IsUpperSet (X : Set (Finset (Fin n))))
    (hY : IsUpperSet (Y : Set (Finset (Fin n))))
    (hZ : IsUpperSet (Z : Set (Finset (Fin n))))
    (hX_card : (#X : ℝ) = ρ * 2 ^ n)
    (hY_card : (#Y : ℝ) = ρ * 2 ^ n)
    (hZ_card : (#Z : ℝ) = ρ * 2 ^ n) :
    (#(exactlyOne X Y Z) : ℝ) / 2 ^ n ≤ 3 * ρ * ((1 - ρ) / (1 + ρ)) := by
  have h2_pos : (0 : ℝ) < 2 ^ n := by positivity
  have hX_nonneg : (0 : ℝ) ≤ (#X : ℝ) := by positivity
  have hρ0 : 0 ≤ ρ := by nlinarith
  rw [← occupancyDensity_one_eq]
  exact lp_s1_upper_bound hρ0
    (occupancyDensity_nonneg 2 X Y Z)
    (sum_occupancyDensity_eq_one X Y Z)
    (linear_combination_occupancyDensity_eq hX_card hY_card hZ_card)
    (one_sub_rho_mul_occupancyDensity_one_le hX hY hZ hX_card hY_card hZ_card)

/-- Equal-cardinality formulation of the upper bound on `#(exactlyOne X Y Z) / 2 ^ n` in terms of
the common density `(#X : ℝ) / 2 ^ n`. -/
theorem card_exactlyOne_div_two_pow_le_of_card_eq {n : ℕ}
    {X Y Z : Finset (Finset (Fin n))}
    (hX : IsUpperSet (X : Set (Finset (Fin n))))
    (hY : IsUpperSet (Y : Set (Finset (Fin n))))
    (hZ : IsUpperSet (Z : Set (Finset (Fin n))))
    (hXY : #X = #Y) (hYZ : #Y = #Z) :
    (#(exactlyOne X Y Z) : ℝ) / 2 ^ n ≤
      3 * ((#X : ℝ) / 2 ^ n) * ((1 - (#X : ℝ) / 2 ^ n) / (1 + (#X : ℝ) / 2 ^ n)) := by
  have h2_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  let ρ : ℝ := (#X : ℝ) / 2 ^ n
  have hX_card : (#X : ℝ) = ρ * 2 ^ n := by simp [ρ, div_mul_cancel₀ _ h2_ne]
  have hY_card : (#Y : ℝ) = ρ * 2 ^ n := by rw [← hXY, hX_card]
  have hZ_card : (#Z : ℝ) = ρ * 2 ^ n := by rw [← hYZ, ← hXY, hX_card]
  exact card_exactlyOne_div_two_pow_le hX hY hZ hX_card hY_card hZ_card

/-- Exact completing-the-square identity expressing the gap between `9 - 6 * Real.sqrt 2` and
`3 * ρ * ((1 - ρ) / (1 + ρ))` for `-1 < ρ`. -/
theorem nine_sub_six_sqrt_two_sub_eq_sq_div {ρ : ℝ} (hρ : -1 < ρ) :
    9 - 6 * Real.sqrt 2 - 3 * ρ * ((1 - ρ) / (1 + ρ)) =
      3 * (ρ - (Real.sqrt 2 - 1)) ^ 2 / (1 + ρ) := by
  have h1ρ : 1 + ρ ≠ 0 := by linarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [← mul_div_assoc, sub_div' h1ρ, div_eq_div_iff h1ρ h1ρ]
  calc
    ((9 - 6 * Real.sqrt 2) * (1 + ρ) - 3 * ρ * (1 - ρ)) * (1 + ρ)
      = (3 * ρ ^ 2 + (6 - 6 * Real.sqrt 2) * ρ + (9 - 6 * Real.sqrt 2)) * (1 + ρ) := by ring
    _ = (3 * ρ ^ 2 + (6 - 6 * Real.sqrt 2) * ρ +
          3 * (Real.sqrt 2 ^ 2 - 2 * Real.sqrt 2 + 1)) * (1 + ρ) := by
        rw [hsq2]; ring
    _ = 3 * (ρ - (Real.sqrt 2 - 1)) ^ 2 * (1 + ρ) := by ring

/-- Global upper bound `3 * ρ * ((1 - ρ) / (1 + ρ)) ≤ 9 - 6 * Real.sqrt 2` for all `-1 < ρ`. -/
theorem three_mul_one_sub_div_one_add_le_nine_sub_six_sqrt_two {ρ : ℝ} (hρ : -1 < ρ) :
    3 * ρ * ((1 - ρ) / (1 + ρ)) ≤ 9 - 6 * Real.sqrt 2 := by
  have h1ρ : 0 < 1 + ρ := by linarith
  have hdiff := nine_sub_six_sqrt_two_sub_eq_sq_div hρ
  have hnonneg : 0 ≤ 3 * (ρ - (Real.sqrt 2 - 1)) ^ 2 / (1 + ρ) := by positivity
  linarith

/-- Nonnegative-domain specialization of `3 * ρ * ((1 - ρ) / (1 + ρ)) ≤ 9 - 6 * Real.sqrt 2`. -/
theorem three_mul_one_sub_div_one_add_le_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) :
    3 * ρ * ((1 - ρ) / (1 + ρ)) ≤ 9 - 6 * Real.sqrt 2 :=
  three_mul_one_sub_div_one_add_le_nine_sub_six_sqrt_two (by linarith)

/-- For `-1 < ρ`, the bound `3 * ρ * ((1 - ρ) / (1 + ρ)) = 9 - 6 * Real.sqrt 2` holds with equality
if and only if `ρ = Real.sqrt 2 - 1`. -/
theorem three_mul_one_sub_div_one_add_eq_max_iff {ρ : ℝ} (hρ : -1 < ρ) :
    3 * ρ * ((1 - ρ) / (1 + ρ)) = 9 - 6 * Real.sqrt 2 ↔ ρ = Real.sqrt 2 - 1 := by
  have h1ρ_ne : 1 + ρ ≠ 0 := by linarith
  have hdiff := nine_sub_six_sqrt_two_sub_eq_sq_div hρ
  constructor
  · intro heq
    have hdiv_zero : 3 * (ρ - (Real.sqrt 2 - 1)) ^ 2 / (1 + ρ) = 0 := by linarith
    rw [div_eq_zero_iff] at hdiv_zero
    rcases hdiv_zero with hnum | hden
    · nlinarith
    · exact False.elim (h1ρ_ne hden)
  · rintro rfl
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div] at hdiff
    linarith

/-- Direct evaluation confirming that `ρ = Real.sqrt 2 - 1` achieves `9 - 6 * Real.sqrt 2`. -/
theorem three_mul_one_sub_div_one_add_at_sqrt_two_sub_one :
    3 * (Real.sqrt 2 - 1) * ((1 - (Real.sqrt 2 - 1)) / (1 + (Real.sqrt 2 - 1))) =
      9 - 6 * Real.sqrt 2 := by
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  exact (three_mul_one_sub_div_one_add_eq_max_iff (by linarith)).2 rfl

/-- Three-decimal enclosure `0.414 < Real.sqrt 2 - 1 < 0.415` for the maximizing density. -/
theorem sqrt_two_sub_one_bounds :
    0.414 < Real.sqrt 2 - 1 ∧ Real.sqrt 2 - 1 < 0.415 := by
  have hlo : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt 2 < 1.415 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

/-- Three-decimal enclosure `0.514 < 9 - 6 * Real.sqrt 2 < 0.515` for the maximum upper bound. -/
theorem nine_sub_six_sqrt_two_bounds :
    0.514 < 9 - 6 * Real.sqrt 2 ∧ 9 - 6 * Real.sqrt 2 < 0.515 := by
  have hlo : 6 * Real.sqrt 2 < 8.486 := by
    have hdiv : Real.sqrt 2 < 8.486 / 6 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hhi : (8.485 : ℝ) < 6 * Real.sqrt 2 := by
    have hdiv : 8.485 / 6 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  constructor <;> linarith

/-- Exact evaluation of `3 * ρ * ((1 - ρ) / (1 + ρ))` at the dyadic density `ρ = 3 / 8`. -/
theorem three_mul_one_sub_div_one_add_at_three_eighths :
    3 * (3 / 8 : ℝ) * ((1 - 3 / 8) / (1 + 3 / 8)) = 45 / 88 := by
  norm_num

/-- At the dyadic density `ρ = 3 / 8`, the upper bound `45 / 88` strictly exceeds `1 / 2`. -/
theorem one_half_lt_three_mul_one_sub_div_one_add_at_three_eighths :
    (1 / 2 : ℝ) < 3 * (3 / 8 : ℝ) * ((1 - 3 / 8) / (1 + 3 / 8)) := by
  norm_num

/-- Uniform density upper bound `#(exactlyOne X Y Z) / 2 ^ n ≤ 9 - 6 * Real.sqrt 2` for any three
equal-sized upward-closed set systems in $Q_n$. -/
theorem card_exactlyOne_div_two_pow_le_nine_sub_six_sqrt_two {n : ℕ}
    {X Y Z : Finset (Finset (Fin n))}
    (hX : IsUpperSet (X : Set (Finset (Fin n))))
    (hY : IsUpperSet (Y : Set (Finset (Fin n))))
    (hZ : IsUpperSet (Z : Set (Finset (Fin n))))
    (hXY : #X = #Y) (hYZ : #Y = #Z) :
    (#(exactlyOne X Y Z) : ℝ) / 2 ^ n ≤ 9 - 6 * Real.sqrt 2 := by
  have hρ_nonneg : 0 ≤ (#X : ℝ) / 2 ^ n := by positivity
  exact (card_exactlyOne_div_two_pow_le_of_card_eq hX hY hZ hXY hYZ).trans
    (three_mul_one_sub_div_one_add_le_of_nonneg hρ_nonneg)

/-! ### The five-element weighted poset $P = \{a, A, p_1, p_2, p_3\}$ -/

/-- The five-element poset $P = \{a, p_1, p_2, p_3, A\}$ consisting of a bottom element `bot`,
three pairwise incomparable middle elements `mid 0`, `mid 1`, `mid 2`, and a top element `top`. -/
inductive FivePoset
  | bot : FivePoset
  | mid : Fin 3 → FivePoset
  | top : FivePoset
  deriving DecidableEq

/-- Explicit finite enumeration `{bot, mid 0, mid 1, mid 2, top}` of `FivePoset`. -/
instance instFintypeFivePoset : Fintype FivePoset where
  elems := {.bot, .mid 0, .mid 1, .mid 2, .top}
  complete x := by
    cases x with
    | bot => simp
    | mid i => fin_cases i <;> simp
    | top => simp

/-- `FivePoset` has cardinality `5`. -/
@[simp]
theorem card_fivePoset : Fintype.card FivePoset = 5 := by
  decide

/-- Explicit weak-order predicate on `FivePoset`: `bot` is minimum, `top` is maximum, and the three
middle elements `mid 0`, `mid 1`, `mid 2` form an antichain. -/
@[expose]
def FivePoset.le (x y : FivePoset) : Prop :=
  match x, y with
  | .bot, _ => True
  | .mid _, .bot => False
  | .mid i, .mid j => i = j
  | .mid _, .top => True
  | .top, .top => True
  | .top, .bot => False
  | .top, .mid _ => False

/-- Partial order on `FivePoset` with `bot < mid i < top` and pairwise incomparable `mid i`. -/
instance instPartialOrderFivePoset : PartialOrder FivePoset where
  le := FivePoset.le
  le_refl x := by
    cases x with
    | bot => trivial
    | mid _ => rfl
    | top => trivial
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp_all [FivePoset.le]
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> simp_all [FivePoset.le]

/-- Decidability of the partial order relation on `FivePoset`. -/
instance instDecidableRelFivePosetLe : DecidableRel (· ≤ · : FivePoset → FivePoset → Prop) := by
  intro x y
  cases x <;> cases y
  all_goals
    change Decidable (FivePoset.le _ _)
    simp only [FivePoset.le]
    infer_instance

/-- `bot` is less than or equal to every element of `FivePoset`. -/
@[simp]
theorem FivePoset.bot_le (x : FivePoset) : FivePoset.bot ≤ x :=
  trivial

/-- Every element of `FivePoset` is less than or equal to `top`. -/
@[simp]
theorem FivePoset.le_top (x : FivePoset) : x ≤ FivePoset.top := by
  cases x <;> trivial

/-- No middle element `mid i` is less than or equal to `bot`. -/
@[simp]
theorem FivePoset.not_mid_le_bot (i : Fin 3) : ¬ (FivePoset.mid i ≤ FivePoset.bot) :=
  id

/-- `top` is not less than or equal to `bot`. -/
@[simp]
theorem FivePoset.not_top_le_bot : ¬ (FivePoset.top ≤ FivePoset.bot) :=
  id

/-- `top` is not less than or equal to any middle element `mid i`. -/
@[simp]
theorem FivePoset.not_top_le_mid (i : Fin 3) : ¬ (FivePoset.top ≤ FivePoset.mid i) :=
  id

/-- Two middle elements `mid i` and `mid j` satisfy `mid i ≤ mid j` if and only if `i = j`. -/
@[simp, grind =]
theorem FivePoset.mid_le_mid_iff {i j : Fin 3} :
    FivePoset.mid i ≤ FivePoset.mid j ↔ i = j :=
  Iff.rfl

/-- An element of `FivePoset` is `≤ bot` if and only if it equals `bot`. -/
theorem FivePoset.le_bot_iff {x : FivePoset} :
    x ≤ FivePoset.bot ↔ x = FivePoset.bot := by
  cases x <;> simp

/-- `top ≤ x` holds in `FivePoset` if and only if `x = top`. -/
theorem FivePoset.top_le_iff {x : FivePoset} :
    FivePoset.top ≤ x ↔ x = FivePoset.top := by
  cases x <;> simp

/-- `bot` is strictly below every middle element `mid i`. -/
@[simp]
theorem FivePoset.bot_lt_mid (i : Fin 3) : FivePoset.bot < FivePoset.mid i := by
  rw [lt_iff_le_not_ge]
  simp

/-- `bot` is strictly below `top`. -/
@[simp]
theorem FivePoset.bot_lt_top : FivePoset.bot < FivePoset.top := by
  rw [lt_iff_le_not_ge]
  simp

/-- Every middle element `mid i` is strictly below `top`. -/
@[simp]
theorem FivePoset.mid_lt_top (i : Fin 3) : FivePoset.mid i < FivePoset.top := by
  rw [lt_iff_le_not_ge]
  simp

/-- No element of `FivePoset` is strictly below `bot`. -/
@[simp]
theorem FivePoset.not_lt_bot (x : FivePoset) : ¬ (x < FivePoset.bot) := by
  rw [lt_iff_le_not_ge]
  simp

/-- `top` is not strictly below any element of `FivePoset`. -/
@[simp]
theorem FivePoset.not_top_lt (x : FivePoset) : ¬ (FivePoset.top < x) := by
  rw [lt_iff_le_not_ge]
  cases x <;> simp

/-- No two middle elements `mid i` and `mid j` satisfy `mid i < mid j`. -/
@[simp]
theorem FivePoset.not_mid_lt_mid (i j : Fin 3) : ¬ (FivePoset.mid i < FivePoset.mid j) := by
  rw [lt_iff_le_not_ge]
  simp [eq_comm]

/-- Distinct middle elements `mid i` and `mid j` are incomparable in `FivePoset`. -/
theorem FivePoset.mid_incomparable {i j : Fin 3} (hij : i ≠ j) :
    ¬ (FivePoset.mid i ≤ FivePoset.mid j) ∧ ¬ (FivePoset.mid j ≤ FivePoset.mid i) := by
  simp [hij, hij.symm]

/-- Element weights on `FivePoset` parameterized by `p : ℝ`: `(1 - p) ^ 2 / (1 + p)` on `bot`,
`(1 - p) * p / (1 + p)` on each `mid i`, and `2 * p ^ 2 / (1 + p)` on `top`. -/
noncomputable def fivePosetWeight (p : ℝ) : FivePoset → ℝ
  | .bot => (1 - p) ^ 2 / (1 + p)
  | .mid _ => (1 - p) * p / (1 + p)
  | .top => 2 * p ^ 2 / (1 + p)

/-- Definitional unfolding of `fivePosetWeight`. -/
theorem fivePosetWeight_def (p : ℝ) (x : FivePoset) :
    fivePosetWeight p x =
      match x with
      | .bot => (1 - p) ^ 2 / (1 + p)
      | .mid _ => (1 - p) * p / (1 + p)
      | .top => 2 * p ^ 2 / (1 + p) := by
  rfl

/-- Weight of `bot` in `FivePoset`. -/
@[simp, grind =]
theorem fivePosetWeight_bot (p : ℝ) :
    fivePosetWeight p .bot = (1 - p) ^ 2 / (1 + p) := by
  rfl

/-- Weight of `mid i` in `FivePoset`. -/
@[simp, grind =]
theorem fivePosetWeight_mid (p : ℝ) (i : Fin 3) :
    fivePosetWeight p (.mid i) = (1 - p) * p / (1 + p) := by
  rfl

/-- Weight of `top` in `FivePoset`. -/
@[simp, grind =]
theorem fivePosetWeight_top (p : ℝ) :
    fivePosetWeight p .top = 2 * p ^ 2 / (1 + p) := by
  rfl

/-- Additive weight measure of a subset `U : Finset FivePoset` under `fivePosetWeight p`. -/
noncomputable def fivePosetMeasure (p : ℝ) (U : Finset FivePoset) : ℝ :=
  ∑ x ∈ U, fivePosetWeight p x

/-- Definitional unfolding of `fivePosetMeasure`. -/
theorem fivePosetMeasure_def (p : ℝ) (U : Finset FivePoset) :
    fivePosetMeasure p U = ∑ x ∈ U, fivePosetWeight p x := by
  rfl

/-- The empty subset of `FivePoset` has weight measure `0`. -/
@[simp, grind =]
theorem fivePosetMeasure_empty (p : ℝ) : fivePosetMeasure p ∅ = 0 := by
  simp [fivePosetMeasure_def]

/-- A singleton `{x}` in `FivePoset` has measure `fivePosetWeight p x`. -/
@[simp]
theorem fivePosetMeasure_singleton (p : ℝ) (x : FivePoset) :
    fivePosetMeasure p {x} = fivePosetWeight p x := by
  simp [fivePosetMeasure_def]

/-- Expansion of a sum over `FivePoset` into its five elements. -/
theorem sum_fivePoset_univ (f : FivePoset → ℝ) :
    (∑ x : FivePoset, f x) = f .bot + f (.mid 0) + f (.mid 1) + f (.mid 2) + f .top := by
  change ∑ x ∈ ({.bot, .mid 0, .mid 1, .mid 2, .top} : Finset FivePoset), f x = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private theorem fivePosetMeasure_eq_sum_ite (p : ℝ) (U : Finset FivePoset) :
    fivePosetMeasure p U =
      (if .bot ∈ U then fivePosetWeight p .bot else 0) +
      (if .mid 0 ∈ U then fivePosetWeight p (.mid 0) else 0) +
      (if .mid 1 ∈ U then fivePosetWeight p (.mid 1) else 0) +
      (if .mid 2 ∈ U then fivePosetWeight p (.mid 2) else 0) +
      (if .top ∈ U then fivePosetWeight p .top else 0) := by
  have hU : U = Finset.univ.filter (· ∈ U) := by
    ext x
    simp
  calc
    fivePosetMeasure p U = ∑ x ∈ Finset.univ.filter (· ∈ U), fivePosetWeight p x := by
      rw [fivePosetMeasure_def, ← hU]
    _ = ∑ x : FivePoset, if x ∈ U then fivePosetWeight p x else 0 := Finset.sum_filter _ _
    _ = _ := sum_fivePoset_univ _

/-- For `0 ≤ p ≤ 1`, every element weight in `FivePoset` is nonnegative. -/
theorem fivePosetWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : FivePoset) :
    0 ≤ fivePosetWeight p x := by
  have h1p : 0 < 1 + p := by linarith
  have hsub : 0 ≤ 1 - p := by linarith
  cases x <;> simp only [fivePosetWeight_bot, fivePosetWeight_mid, fivePosetWeight_top] <;>
    positivity

/-- For `0 ≤ p ≤ 1`, `fivePosetMeasure p U` is nonnegative on every subset `U`. -/
theorem fivePosetMeasure_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (U : Finset FivePoset) :
    0 ≤ fivePosetMeasure p U := by
  rw [fivePosetMeasure_eq_sum_ite]
  have hb := fivePosetWeight_nonneg hp0 hp1 .bot
  have hm0 := fivePosetWeight_nonneg hp0 hp1 (.mid 0)
  have hm1 := fivePosetWeight_nonneg hp0 hp1 (.mid 1)
  have hm2 := fivePosetWeight_nonneg hp0 hp1 (.mid 2)
  have ht := fivePosetWeight_nonneg hp0 hp1 .top
  split_ifs <;> linarith

/-- The five element weights of `FivePoset` sum to `1` whenever `p ≠ -1`. -/
theorem sum_fivePosetWeight_eq_one {p : ℝ} (hp : p ≠ -1) :
    (∑ x : FivePoset, fivePosetWeight p x) = 1 := by
  have h1p : 1 + p ≠ 0 := by
    intro h
    apply hp
    linarith
  rw [sum_fivePoset_univ]
  simp only [fivePosetWeight_bot, fivePosetWeight_mid, fivePosetWeight_top]
  rw [← add_div, ← add_div, ← add_div, ← add_div, div_eq_iff h1p]
  ring

/-- Specialization of `sum_fivePosetWeight_eq_one` to `0 ≤ p`. -/
theorem sum_fivePosetWeight_eq_one_of_nonneg {p : ℝ} (hp0 : 0 ≤ p) :
    (∑ x : FivePoset, fivePosetWeight p x) = 1 :=
  sum_fivePosetWeight_eq_one (by linarith)

/-- Total measure of `Finset.univ : Finset FivePoset` equals `1` whenever `p ≠ -1`. -/
@[simp]
theorem fivePosetMeasure_univ {p : ℝ} (hp : p ≠ -1) :
    fivePosetMeasure p Finset.univ = 1 :=
  sum_fivePosetWeight_eq_one hp

/-- For `0 ≤ p ≤ 1`, every subset of `FivePoset` has weight measure at most `1`. -/
theorem fivePosetMeasure_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (U : Finset FivePoset) :
    fivePosetMeasure p U ≤ 1 := by
  have hsum := sum_fivePosetWeight_eq_one_of_nonneg hp0
  rw [sum_fivePoset_univ] at hsum
  rw [fivePosetMeasure_eq_sum_ite]
  have hb := fivePosetWeight_nonneg hp0 hp1 .bot
  have hm0 := fivePosetWeight_nonneg hp0 hp1 (.mid 0)
  have hm1 := fivePosetWeight_nonneg hp0 hp1 (.mid 1)
  have hm2 := fivePosetWeight_nonneg hp0 hp1 (.mid 2)
  have ht := fivePosetWeight_nonneg hp0 hp1 .top
  split_ifs <;> linarith

/-- Exact algebraic identity `p - (2 * p / (1 + p)) ^ 2 = p * (1 - p) ^ 2 / (1 + p) ^ 2` for
`p ≠ -1`. -/
theorem sub_sq_two_mul_div_one_add_eq {p : ℝ} (hp : p ≠ -1) :
    p - (2 * p / (1 + p)) ^ 2 = p * (1 - p) ^ 2 / (1 + p) ^ 2 := by
  have h1p : 1 + p ≠ 0 := by
    intro h
    apply hp
    linarith
  field_simp [h1p]
  ring

/-- Key correlation inequality `(2 * p / (1 + p)) ^ 2 ≤ p` for `0 ≤ p`, governing pairs of
three-element upward-closed subsets in `FivePoset`. -/
theorem sq_two_mul_div_one_add_le {p : ℝ} (hp0 : 0 ≤ p) :
    (2 * p / (1 + p)) ^ 2 ≤ p := by
  have hdiff := sub_sq_two_mul_div_one_add_eq (by linarith : p ≠ -1)
  have hnonneg : 0 ≤ p * (1 - p) ^ 2 / (1 + p) ^ 2 := by positivity
  linarith

private def fivePosetMidFinset (U : Finset FivePoset) : Finset (Fin 3) :=
  Finset.univ.filter fun i => FivePoset.mid i ∈ U

private theorem card_fivePosetMidFinset_real (U : Finset FivePoset) :
    (#(fivePosetMidFinset U) : ℝ) =
      (if FivePoset.mid 0 ∈ U then 1 else 0) +
      (if FivePoset.mid 1 ∈ U then 1 else 0) +
      (if FivePoset.mid 2 ∈ U then 1 else 0) := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have hcard :
      #(fivePosetMidFinset U) =
        ∑ i ∈ (Finset.univ : Finset (Fin 3)), if FivePoset.mid i ∈ U then 1 else 0 := by
    rw [fivePosetMidFinset, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hcard, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  push_cast
  ring

private theorem fivePosetMeasure_of_not_bot_of_top (p : ℝ) {U : Finset FivePoset}
    (hbot : FivePoset.bot ∉ U) (htop : FivePoset.top ∈ U) :
    fivePosetMeasure p U =
      (#(fivePosetMidFinset U) : ℝ) * ((1 - p) * p / (1 + p)) + 2 * p ^ 2 / (1 + p) := by
  rw [fivePosetMeasure_eq_sum_ite, card_fivePosetMidFinset_real]
  simp only [hbot, ↓reduceIte, htop, fivePosetWeight_mid, fivePosetWeight_top]
  by_cases h0 : FivePoset.mid 0 ∈ U <;>
    by_cases h1 : FivePoset.mid 1 ∈ U <;>
    by_cases h2 : FivePoset.mid 2 ∈ U <;>
    simp [h0, h1, h2] <;> ring

private theorem fivePosetMidFinset_inter (U V : Finset FivePoset) :
    fivePosetMidFinset (U ∩ V) = fivePosetMidFinset U ∩ fivePosetMidFinset V := by
  ext i
  simp [fivePosetMidFinset]

private theorem eq_univ_of_isUpperSet_of_bot_mem {U : Finset FivePoset}
    (hU : IsUpperSet (U : Set FivePoset)) (hbot : FivePoset.bot ∈ U) :
    U = Finset.univ := by
  ext x
  simp only [Finset.mem_univ, iff_true]
  exact hU (FivePoset.bot_le x) hbot

private theorem eq_empty_of_isUpperSet_of_top_notMem {U : Finset FivePoset}
    (hU : IsUpperSet (U : Set FivePoset)) (htop : FivePoset.top ∉ U) :
    U = ∅ := by
  ext x
  simp only [Finset.notMem_empty, iff_false]
  intro hx
  exact htop (hU (FivePoset.le_top x) hx)

/-- Weighted Harris–Kleitman correlation inequality on `FivePoset`: for any `0 ≤ p ≤ 1` and any two
upward-closed subsets `U`, `V` of `FivePoset`,
`fivePosetMeasure p U * fivePosetMeasure p V ≤ fivePosetMeasure p (U ∩ V)`. -/
theorem fivePoset_harris_kleitman {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {U V : Finset FivePoset}
    (hU : IsUpperSet (U : Set FivePoset))
    (hV : IsUpperSet (V : Set FivePoset)) :
    fivePosetMeasure p U * fivePosetMeasure p V ≤ fivePosetMeasure p (U ∩ V) := by
  by_cases hbotU : FivePoset.bot ∈ U
  · rw [eq_univ_of_isUpperSet_of_bot_mem hU hbotU, Finset.univ_inter,
      fivePosetMeasure_univ (by linarith), one_mul]
  by_cases hbotV : FivePoset.bot ∈ V
  · rw [eq_univ_of_isUpperSet_of_bot_mem hV hbotV, Finset.inter_univ,
      fivePosetMeasure_univ (by linarith), mul_one]
  by_cases htopU : FivePoset.top ∈ U
  · by_cases htopV : FivePoset.top ∈ V
    · let A := fivePosetMidFinset U
      let B := fivePosetMidFinset V
      have hbotUV : FivePoset.bot ∉ U ∩ V := fun h => hbotU (Finset.mem_inter.1 h).1
      have htopUV : FivePoset.top ∈ U ∩ V := Finset.mem_inter.2 ⟨htopU, htopV⟩
      have hmU := fivePosetMeasure_of_not_bot_of_top p hbotU htopU
      have hmV := fivePosetMeasure_of_not_bot_of_top p hbotV htopV
      have hmUV := fivePosetMeasure_of_not_bot_of_top p hbotUV htopUV
      rw [fivePosetMidFinset_inter] at hmUV
      by_cases hkA : #(A ∩ B) = #A
      · have heqUV : fivePosetMeasure p (U ∩ V) = fivePosetMeasure p U := by
          rw [hmUV, hmU, hkA]
        rw [heqUV]
        exact mul_le_of_le_one_right (fivePosetMeasure_nonneg hp0 hp1 U)
          (fivePosetMeasure_le_one hp0 hp1 V)
      by_cases hkB : #(A ∩ B) = #B
      · have heqUV : fivePosetMeasure p (U ∩ V) = fivePosetMeasure p V := by
          rw [hmUV, hmV, hkB]
        rw [heqUV]
        exact mul_le_of_le_one_left (fivePosetMeasure_nonneg hp0 hp1 V)
          (fivePosetMeasure_le_one hp0 hp1 U)
      have hk_le_A : #(A ∩ B) ≤ #A := Finset.card_le_card Finset.inter_subset_left
      have hk_le_B : #(A ∩ B) ≤ #B := Finset.card_le_card Finset.inter_subset_right
      have hunion_le : #(A ∪ B) ≤ 3 := by
        simpa only [Fintype.card_fin] using Finset.card_le_univ (A ∪ B)
      have hadd := Finset.card_union_add_card_inter A B
      have hcases :
          (#A = 1 ∧ #B = 1 ∧ #(A ∩ B) = 0) ∨
          (#A = 1 ∧ #B = 2 ∧ #(A ∩ B) = 0) ∨
          (#A = 2 ∧ #B = 1 ∧ #(A ∩ B) = 0) ∨
          (#A = 2 ∧ #B = 2 ∧ #(A ∩ B) = 1) := by
        omega
      have h1p : 0 < 1 + p := by linarith
      have h1p_ne : 1 + p ≠ 0 := ne_of_gt h1p
      have hsub : 0 ≤ 1 - p := by linarith
      rw [hmU, hmV, hmUV]
      change ((#A : ℝ) * ((1 - p) * p / (1 + p)) + 2 * p ^ 2 / (1 + p)) *
          ((#B : ℝ) * ((1 - p) * p / (1 + p)) + 2 * p ^ 2 / (1 + p)) ≤
          (#(A ∩ B) : ℝ) * ((1 - p) * p / (1 + p)) + 2 * p ^ 2 / (1 + p)
      rcases hcases with ⟨hA1, hB1, hk0⟩ | ⟨hA1, hB2, hk0⟩ | ⟨hA2, hB1, hk0⟩ | ⟨hA2, hB2, hk1⟩
      · rw [hA1, hB1, hk0]
        push_cast
        have hgap :
            (0 * ((1 - p) * p / (1 + p)) + 2 * p ^ 2 / (1 + p)) -
              (1 * ((1 - p) * p / (1 + p)) + 2 * p ^ 2 / (1 + p)) *
                (1 * ((1 - p) * p / (1 + p)) + 2 * p ^ 2 / (1 + p)) =
              p ^ 2 * (1 - p) / (1 + p) := by
          field_simp [h1p_ne]
          ring
        have hnonneg : 0 ≤ p ^ 2 * (1 - p) / (1 + p) := by positivity
        linarith
      · rw [hA1, hB2, hk0]
        push_cast
        apply le_of_eq
        field_simp [h1p_ne]
        ring
      · rw [hA2, hB1, hk0]
        push_cast
        apply le_of_eq
        field_simp [h1p_ne]
        ring
      · rw [hA2, hB2, hk1]
        push_cast
        have hlhs :
            2 * ((1 - p) * p / (1 + p)) + 2 * p ^ 2 / (1 + p) = 2 * p / (1 + p) := by
          field_simp [h1p_ne]
          ring
        have hrhs :
            1 * ((1 - p) * p / (1 + p)) + 2 * p ^ 2 / (1 + p) = p := by
          field_simp [h1p_ne]
          ring
        rw [hlhs, hrhs, ← sq]
        exact sq_two_mul_div_one_add_le hp0
    · rw [eq_empty_of_isUpperSet_of_top_notMem hV htopV, Finset.inter_empty,
        fivePosetMeasure_empty, mul_zero]
  · rw [eq_empty_of_isUpperSet_of_top_notMem hU htopU, Finset.empty_inter,
      fivePosetMeasure_empty, zero_mul]

/-- The `i`-th two-element upward-closed arm `{mid i, top}` in `FivePoset`. -/
def fivePosetArm (i : Fin 3) : Finset FivePoset :=
  {FivePoset.mid i, FivePoset.top}

/-- Definitional unfolding of `fivePosetArm`. -/
theorem fivePosetArm_def (i : Fin 3) :
    fivePosetArm i = {FivePoset.mid i, FivePoset.top} := by
  rfl

/-- Membership characterization for `fivePosetArm`. -/
@[simp, grind =]
theorem mem_fivePosetArm {i : Fin 3} {x : FivePoset} :
    x ∈ fivePosetArm i ↔ x = FivePoset.mid i ∨ x = FivePoset.top := by
  simp [fivePosetArm_def]

/-- Each arm `fivePosetArm i = {mid i, top}` is upward closed in `FivePoset`. -/
theorem isUpperSet_fivePosetArm (i : Fin 3) :
    IsUpperSet (fivePosetArm i : Set FivePoset) := by
  intro x y hxy hx
  simp only [Finset.mem_coe, mem_fivePosetArm] at hx ⊢
  rcases hx with rfl | rfl
  · cases y with
    | bot => exact False.elim (FivePoset.not_mid_le_bot i hxy)
    | mid j => exact Or.inl (congrArg FivePoset.mid (FivePoset.mid_le_mid_iff.1 hxy).symm)
    | top => exact Or.inr rfl
  · exact Or.inr (FivePoset.top_le_iff.1 hxy)

/-- For `p ≠ -1`, each arm `fivePosetArm i` has weight measure `p`. -/
@[simp]
theorem fivePosetMeasure_fivePosetArm {p : ℝ} (hp : p ≠ -1) (i : Fin 3) :
    fivePosetMeasure p (fivePosetArm i) = p := by
  have h1p : 1 + p ≠ 0 := by
    intro h
    apply hp
    linarith
  rw [fivePosetArm_def, fivePosetMeasure_def, Finset.sum_pair (by simp),
    fivePosetWeight_mid, fivePosetWeight_top, ← add_div, div_eq_iff h1p]
  ring

/-- Subset of elements of `FivePoset` belonging to exactly one of `U`, `V`, `W`. -/
def fivePosetExactlyOne (U V W : Finset FivePoset) : Finset FivePoset :=
  (U ∩ Vᶜ ∩ Wᶜ) ∪ (Uᶜ ∩ V ∩ Wᶜ) ∪ (Uᶜ ∩ Vᶜ ∩ W)

/-- Definitional unfolding of `fivePosetExactlyOne`. -/
theorem fivePosetExactlyOne_def (U V W : Finset FivePoset) :
    fivePosetExactlyOne U V W = (U ∩ Vᶜ ∩ Wᶜ) ∪ (Uᶜ ∩ V ∩ Wᶜ) ∪ (Uᶜ ∩ Vᶜ ∩ W) := by
  rfl

/-- Membership characterization for `fivePosetExactlyOne`. -/
@[simp, grind =]
theorem mem_fivePosetExactlyOne {U V W : Finset FivePoset} {x : FivePoset} :
    x ∈ fivePosetExactlyOne U V W ↔
      (x ∈ U ∧ x ∉ V ∧ x ∉ W) ∨ (x ∉ U ∧ x ∈ V ∧ x ∉ W) ∨ (x ∉ U ∧ x ∉ V ∧ x ∈ W) := by
  simp [fivePosetExactlyOne_def]

/-- The elements of `FivePoset` belonging to exactly one of `fivePosetArm 0`, `fivePosetArm 1`,
`fivePosetArm 2` are precisely `{mid 0, mid 1, mid 2}`. -/
@[simp]
theorem fivePosetExactlyOne_arms :
    fivePosetExactlyOne (fivePosetArm 0) (fivePosetArm 1) (fivePosetArm 2) =
      {FivePoset.mid 0, FivePoset.mid 1, FivePoset.mid 2} := by
  decide

/-- The middle antichain `{mid 0, mid 1, mid 2}` has weight measure
`3 * p * ((1 - p) / (1 + p))`. -/
@[simp]
theorem fivePosetMeasure_mid_antichain (p : ℝ) :
    fivePosetMeasure p {FivePoset.mid 0, FivePoset.mid 1, FivePoset.mid 2} =
      3 * p * ((1 - p) / (1 + p)) := by
  rw [fivePosetMeasure_def, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, fivePosetWeight_mid, fivePosetWeight_mid, fivePosetWeight_mid]
  ring

/-- Exact attainment of the bound `3 * p * ((1 - p) / (1 + p))` on `FivePoset` by the three
upward-closed arms `fivePosetArm 0`, `fivePosetArm 1`, `fivePosetArm 2`. -/
theorem fivePosetMeasure_exactlyOne_arms (p : ℝ) :
    fivePosetMeasure p (fivePosetExactlyOne (fivePosetArm 0) (fivePosetArm 1) (fivePosetArm 2)) =
      3 * p * ((1 - p) / (1 + p)) := by
  rw [fivePosetExactlyOne_arms, fivePosetMeasure_mid_antichain]

/-- Elements outside all three arms `fivePosetArm 0`, `fivePosetArm 1`, `fivePosetArm 2` consist
solely of `{bot}`, with measure `(1 - p) ^ 2 / (1 + p)`. -/
theorem fivePosetMeasure_compl_arms (p : ℝ) :
    fivePosetMeasure p ((fivePosetArm 0)ᶜ ∩ (fivePosetArm 1)ᶜ ∩ (fivePosetArm 2)ᶜ) =
      (1 - p) ^ 2 / (1 + p) := by
  have hset :
      (fivePosetArm 0)ᶜ ∩ (fivePosetArm 1)ᶜ ∩ (fivePosetArm 2)ᶜ = {FivePoset.bot} := by
    decide
  rw [hset, fivePosetMeasure_singleton, fivePosetWeight_bot]

/-- No element of `FivePoset` belongs to exactly two of `fivePosetArm 0`, `fivePosetArm 1`,
`fivePosetArm 2`. -/
theorem fivePosetExactlyOne_compl_arms :
    fivePosetExactlyOne (fivePosetArm 0)ᶜ (fivePosetArm 1)ᶜ (fivePosetArm 2)ᶜ = ∅ := by
  decide

/-- The triple intersection of `fivePosetArm 0`, `fivePosetArm 1`, `fivePosetArm 2` is `{top}`,
with measure `2 * p ^ 2 / (1 + p)`. -/
theorem fivePosetMeasure_inter_arms (p : ℝ) :
    fivePosetMeasure p (fivePosetArm 0 ∩ fivePosetArm 1 ∩ fivePosetArm 2) =
      2 * p ^ 2 / (1 + p) := by
  have hset : fivePosetArm 0 ∩ fivePosetArm 1 ∩ fivePosetArm 2 = {FivePoset.top} := by
    decide
  rw [hset, fivePosetMeasure_singleton, fivePosetWeight_top]

/-- At `p = Real.sqrt 2 - 1`, `FivePoset` satisfies nonnegativity, probability normalization, the
weighted Harris–Kleitman inequality, and achieves the global maximum `9 - 6 * Real.sqrt 2` on the
elements in exactly one of its three upward-closed arms of measure `Real.sqrt 2 - 1`. -/
theorem fivePoset_attains_global_maximum :
    let p := Real.sqrt 2 - 1
    0 < p ∧ p < 1 ∧
      (∀ x : FivePoset, 0 ≤ fivePosetWeight p x) ∧
      (∑ x : FivePoset, fivePosetWeight p x) = 1 ∧
      (∀ U V : Finset FivePoset,
        IsUpperSet (U : Set FivePoset) → IsUpperSet (V : Set FivePoset) →
        fivePosetMeasure p U * fivePosetMeasure p V ≤ fivePosetMeasure p (U ∩ V)) ∧
      (∀ i : Fin 3, IsUpperSet (fivePosetArm i : Set FivePoset) ∧
        fivePosetMeasure p (fivePosetArm i) = p) ∧
      fivePosetMeasure p (fivePosetExactlyOne (fivePosetArm 0) (fivePosetArm 1) (fivePosetArm 2)) =
        9 - 6 * Real.sqrt 2 := by
  dsimp only
  have hb := sqrt_two_sub_one_bounds
  have hp0 : 0 < Real.sqrt 2 - 1 := by linarith
  have hp1 : Real.sqrt 2 - 1 < 1 := by linarith
  refine ⟨hp0, hp1,
    fun x => fivePosetWeight_nonneg (le_of_lt hp0) (le_of_lt hp1) x,
    sum_fivePosetWeight_eq_one_of_nonneg (le_of_lt hp0),
    fun U V hU hV => fivePoset_harris_kleitman (le_of_lt hp0) (le_of_lt hp1) hU hV,
    fun i => ⟨isUpperSet_fivePosetArm i, fivePosetMeasure_fivePosetArm (by linarith) i⟩, ?_⟩
  rw [fivePosetMeasure_exactlyOne_arms, three_mul_one_sub_div_one_add_at_sqrt_two_sub_one]

end Papers.arxiv_2502_14857
