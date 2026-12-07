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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SetFamily.HarrisKleitman
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.UpperLower.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correlation Inequalities on Three Upward-Closed Set Systems: Foundations and $Q_5$ Refutation

This module formalizes the foundational definitions, pairwise and triple Harris–Kleitman
correlation bounds, the independent product hypercube construction, the equal-density and Kahn
conjectures, the component-wise open questions, and the explicit $Q_5$ counterexample in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2502_14857.isUpperSet_iff_forall_lt`,
  `Papers.arxiv_2502_14857.isUpperSet_inter_finset`,
  `Papers.arxiv_2502_14857.card_univ_finset_fin`: Upward-closed systems in posets and the Boolean
  lattice $Q_n = \mathcal{P}([n])$.
* `Papers.arxiv_2502_14857.harris_kleitman`,
  `Papers.arxiv_2502_14857.card_mul_card_le_two_pow_mul_card_inter`,
  `Papers.arxiv_2502_14857.le_card_compl_inter_compl`,
  `Papers.arxiv_2502_14857.card_inter_compl_add_card_compl_inter_le`,
  `Papers.arxiv_2502_14857.card_inter_compl_add_card_compl_inter_eq_bound_iff`: Pairwise
  Harris–Kleitman correlation inequality, complement duality, symmetric-difference upper bound, and
  characterization of equality by independence $|X \cap Y| = \alpha \beta 2^n$.
* `Papers.arxiv_2502_14857.exactlyOne`, `Papers.arxiv_2502_14857.cubeProdOrderIso`,
  `Papers.arxiv_2502_14857.prodLiftX`, `Papers.arxiv_2502_14857.prodLiftY`,
  `Papers.arxiv_2502_14857.prodLiftZ`,
  `Papers.arxiv_2502_14857.three_mul_one_sub_sq_le_four_ninths`: The family $S_1$ of points in
  exactly one of three set systems, the product isomorphism $Q_{a+b+c} \cong Q_a \times Q_b \times
  Q_c$, independent coordinate pullbacks achieving $|S_1|/2^n = 3\rho(1-\rho)^2$, and the sharp
  bound $3\rho(1-\rho)^2 \le 4/9$ with equality at $\rho = 1/3$.
* `Papers.arxiv_2502_14857.EqualDensityConjecture`,
  `Papers.arxiv_2502_14857.KahnConjecture`,
  `Papers.arxiv_2502_14857.NarayananKahnSpirklQuestion`,
  `Papers.arxiv_2502_14857.StrongComponentDensityQuestion`: Conjecture statements, open
  component-wise questions, and logical implications between them.
* `Papers.arxiv_2502_14857.section2X`, `Papers.arxiv_2502_14857.section2Y`,
  `Papers.arxiv_2502_14857.section2W`, `Papers.arxiv_2502_14857.section2Z`,
  `Papers.arxiv_2502_14857.not_equalDensityConjectureAt_five`,
  `Papers.arxiv_2502_14857.not_equalDensityConjecture`: Explicit $Q_5$ construction of density
  $1/2$ achieving $|S_1| = 13 > 12$ and refuting the equal-density conjecture.

## Source correspondence

* `arXiv:2502.14857v2` (`main.tex`), Abstract (line 30) and Section 1 (lines 35–74): Poset upward
  closedness, Theorem 1, complement and symmetric-difference bounds, $S_1$ and the
  product decomposition $Q_n \cong Q_a \times Q_b \times Q_c$, Conjecture 2, and
  Conjecture 4.
* `arXiv:2502.14857v2` (`main.tex`), Section 2 (lines 75–80): Refutation of Conjecture 2 in $Q_5$.
* `arXiv:2502.14857v2` (`main.tex`), Section 5 (lines 111–114): Open component-wise density
  questions of Narayanan, Kahn, and Spirkl (`4/27` and `0.153`).

## Formalization Notes

* In `arXiv:2502.14857v2`, Section 2 (line 79), the concluding sentence writes
  `"larger than \frac49\cdot 2^5=12"` when comparing $|S_1| = 13$ against the Conjecture 2 bound
  at $\rho = 1/2$. In fact $\frac{4}{9} \cdot 2^5 = \frac{128}{9} > 14 > 13$
  (`four_ninths_mul_two_pow_five_ne_twelve` and `section2_card_exactlyOne_lt_four_ninths_two_pow`),
  whereas the equal-density bound at $\rho = 1/2$ is
  $3\rho(1-\rho)^2 \cdot 2^5 = \frac{3}{8} \cdot 2^5 = 12 < 13$
  (`three_eighths_mul_two_pow_five_eq_twelve` and `section2_card_exactlyOne_gt_equal_bound`).
-/

public section

namespace Papers.arxiv_2502_14857

open scoped Finset

/-! ### Upward-closed systems in posets and the Boolean lattice $Q_n$ -/

/-- In any partially ordered set, upward closedness under weak inequality `≤` is equivalent to
upward closedness under strict inequality `<`. -/
theorem isUpperSet_iff_forall_lt {P : Type*} [PartialOrder P] {X : Set P} :
    IsUpperSet X ↔ ∀ ⦃a b : P⦄, a < b → a ∈ X → b ∈ X :=
  _root_.isUpperSet_iff_forall_lt

/-- The intersection of two upward-closed finite set systems in a poset is upward closed. -/
theorem isUpperSet_inter_finset {P : Type*} [PartialOrder P] [DecidableEq P] {X Y : Finset P}
    (hX : IsUpperSet (X : Set P)) (hY : IsUpperSet (Y : Set P)) :
    IsUpperSet ((X ∩ Y : Finset P) : Set P) := by
  rw [Finset.coe_inter]
  exact hX.inter hY

/-- The intersection of two downward-closed finite set systems in a poset is downward closed. -/
theorem isLowerSet_inter_finset {P : Type*} [PartialOrder P] [DecidableEq P] {X Y : Finset P}
    (hX : IsLowerSet (X : Set P)) (hY : IsLowerSet (Y : Set P)) :
    IsLowerSet ((X ∩ Y : Finset P) : Set P) := by
  rw [Finset.coe_inter]
  exact hX.inter hY

/-- The Boolean lattice $Q_n$ of subsets of `Fin n` has cardinality $2^n$. -/
theorem card_univ_finset_fin (n : ℕ) : #(Finset.univ : Finset (Finset (Fin n))) = 2 ^ n := by
  simp

/-! ### Harris–Kleitman correlation inequality and complement duality -/

/-- Multiplicative Harris–Kleitman inequality for upward-closed set systems in $Q_n$. -/
theorem card_mul_card_le_two_pow_mul_card_inter {n : ℕ} {X Y : Finset (Finset (Fin n))}
    (hX : IsUpperSet (X : Set (Finset (Fin n))))
    (hY : IsUpperSet (Y : Set (Finset (Fin n)))) :
    #X * #Y ≤ 2 ^ n * #(X ∩ Y) := by
  simpa [Fintype.card_fin] using hX.le_card_inter_finset hY

private theorem card_mul_card_le_two_pow_mul_card_inter_of_isLowerSet {n : ℕ}
    {X Y : Finset (Finset (Fin n))}
    (hX : IsLowerSet (X : Set (Finset (Fin n)))) (hY : IsLowerSet (Y : Set (Finset (Fin n)))) :
    #X * #Y ≤ 2 ^ n * #(X ∩ Y) := by
  simpa [Fintype.card_fin] using hX.le_card_inter_finset hY

/-- Real-cast multiplicative Harris–Kleitman inequality for upward-closed set systems in $Q_n$. -/
theorem card_mul_card_le_two_pow_mul_card_inter_real {n : ℕ} {X Y : Finset (Finset (Fin n))}
    (hX : IsUpperSet (X : Set (Finset (Fin n)))) (hY : IsUpperSet (Y : Set (Finset (Fin n)))) :
    (#X : ℝ) * (#Y : ℝ) ≤ 2 ^ n * (#(X ∩ Y) : ℝ) := by
  exact_mod_cast card_mul_card_le_two_pow_mul_card_inter hX hY

/-- Normalized Harris–Kleitman correlation inequality on $Q_n$: upward-closed set systems positively
correlate under the uniform measure on `Finset (Fin n)`. -/
theorem harris_kleitman {n : ℕ} {X Y : Finset (Finset (Fin n))}
    (hX : IsUpperSet (X : Set (Finset (Fin n)))) (hY : IsUpperSet (Y : Set (Finset (Fin n)))) :
    ((#X : ℝ) / 2 ^ n) * ((#Y : ℝ) / 2 ^ n) ≤ (#(X ∩ Y) : ℝ) / 2 ^ n := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h2 h2) h2]
  have hmul := card_mul_card_le_two_pow_mul_card_inter_real hX hY
  nlinarith

/-- Lower bound on `#(X ∩ Y)` for upward-closed set systems of densities `α` and `β`. -/
theorem le_card_inter {n : ℕ} {X Y : Finset (Finset (Fin n))} {α β : ℝ}
    (hX : IsUpperSet (X : Set (Finset (Fin n)))) (hY : IsUpperSet (Y : Set (Finset (Fin n))))
    (hX_card : (#X : ℝ) = α * 2 ^ n) (hY_card : (#Y : ℝ) = β * 2 ^ n) :
    α * β * 2 ^ n ≤ (#(X ∩ Y) : ℝ) := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hmul := card_mul_card_le_two_pow_mul_card_inter_real hX hY
  rw [hX_card, hY_card] at hmul
  nlinarith

/-- The complement in $Q_n$ of an upward-closed set system is downward closed. -/
theorem isLowerSet_compl_finset {n : ℕ} {X : Finset (Finset (Fin n))}
    (hX : IsUpperSet (X : Set (Finset (Fin n)))) :
    IsLowerSet ((Xᶜ : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
  rw [Finset.coe_compl]
  exact hX.compl

private theorem card_add_card_compl_finset {n : ℕ} (X : Finset (Finset (Fin n))) :
    #X + #Xᶜ = 2 ^ n := by
  simp [Fintype.card_fin]

/-- Real cardinality of the complement of a set system in $Q_n$. -/
theorem card_compl_finset_real {n : ℕ} (X : Finset (Finset (Fin n))) :
    (#Xᶜ : ℝ) = 2 ^ n - (#X : ℝ) := by
  have h : (#X : ℝ) + (#Xᶜ : ℝ) = 2 ^ n := by exact_mod_cast card_add_card_compl_finset X
  linarith

/-- Lower bound on `#(Xᶜ ∩ Yᶜ)` for upward-closed set systems of densities `α` and `β`. -/
theorem le_card_compl_inter_compl {n : ℕ} {X Y : Finset (Finset (Fin n))} {α β : ℝ}
    (hX : IsUpperSet (X : Set (Finset (Fin n))))
    (hY : IsUpperSet (Y : Set (Finset (Fin n))))
    (hX_card : (#X : ℝ) = α * 2 ^ n) (hY_card : (#Y : ℝ) = β * 2 ^ n) :
    (1 - α) * (1 - β) * 2 ^ n ≤ (#(Xᶜ ∩ Yᶜ) : ℝ) := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hnat := card_mul_card_le_two_pow_mul_card_inter_of_isLowerSet
    (isLowerSet_compl_finset hX) (isLowerSet_compl_finset hY)
  have hreal : (#Xᶜ : ℝ) * (#Yᶜ : ℝ) ≤ 2 ^ n * (#(Xᶜ ∩ Yᶜ) : ℝ) := by exact_mod_cast hnat
  rw [card_compl_finset_real X, card_compl_finset_real Y, hX_card, hY_card] at hreal
  have hprod : (2 ^ n - α * 2 ^ n) * (2 ^ n - β * 2 ^ n) =
      2 ^ n * ((1 - α) * (1 - β) * 2 ^ n) := by ring
  rw [hprod] at hreal
  exact le_of_mul_le_mul_left hreal h2

/-- Decomposition of `#X` into `#(X ∩ Y)` and `#(X ∩ Yᶜ)`. -/
private theorem card_inter_add_card_inter_compl_finset {α : Type*} [DecidableEq α] [Fintype α]
    (X Y : Finset α) : #(X ∩ Y) + #(X ∩ Yᶜ) = #X := by
  have hd : Disjoint (X ∩ Y) (X ∩ Yᶜ) := by
    rw [Finset.disjoint_left]
    intro A h1 h2
    simp only [Finset.mem_inter, Finset.mem_compl] at h1 h2
    exact h2.2 h1.2
  have hu : (X ∩ Y) ∪ (X ∩ Yᶜ) = X := by
    ext A
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
    by_cases hY : A ∈ Y <;> simp [hY]
  rw [← Finset.card_union_of_disjoint hd, hu]

/-- Real decomposition of `#X` into `#(X ∩ Y)` and `#(X ∩ Yᶜ)`. -/
private theorem card_inter_add_card_inter_compl_real {n : ℕ} (X Y : Finset (Finset (Fin n))) :
    (#(X ∩ Y) : ℝ) + (#(X ∩ Yᶜ) : ℝ) = (#X : ℝ) := by
  exact_mod_cast card_inter_add_card_inter_compl_finset X Y

/-- Partition identity expressing the cardinality of points in `X` or `Y` alone via `2 ^ n`,
`#(X ∩ Y)`, and `#(Xᶜ ∩ Yᶜ)`. -/
theorem card_inter_compl_add_card_compl_inter_eq {n : ℕ} (X Y : Finset (Finset (Fin n))) :
    (#(X ∩ Yᶜ) : ℝ) + (#(Xᶜ ∩ Y) : ℝ) = 2 ^ n - (#(X ∩ Y) : ℝ) - (#(Xᶜ ∩ Yᶜ) : ℝ) := by
  have h1 := card_inter_add_card_inter_compl_real X Y
  have h2 := card_inter_add_card_inter_compl_real Xᶜ Y
  have h3 := card_compl_finset_real X
  linarith

/-- Symmetric-difference cardinality upper bound for upward-closed set systems of densities `α` and
`β`. -/
theorem card_inter_compl_add_card_compl_inter_le {n : ℕ} {X Y : Finset (Finset (Fin n))}
    {α β : ℝ}
    (hX : IsUpperSet (X : Set (Finset (Fin n))))
    (hY : IsUpperSet (Y : Set (Finset (Fin n))))
    (hX_card : (#X : ℝ) = α * 2 ^ n) (hY_card : (#Y : ℝ) = β * 2 ^ n) :
    (#(X ∩ Yᶜ) : ℝ) + (#(Xᶜ ∩ Y) : ℝ) ≤ (α + β - 2 * α * β) * 2 ^ n := by
  have heq := card_inter_compl_add_card_compl_inter_eq X Y
  have h_inter := le_card_inter hX hY hX_card hY_card
  have h_compl := le_card_compl_inter_compl hX hY hX_card hY_card
  linarith

/-- For set systems of densities `α` and `β`, the number of points in exactly one of `X` and `Y`
attains `(α + β - 2 * α * β) * 2 ^ n` if and only if `X` and `Y` are independent, meaning
`(#(X ∩ Y) : ℝ) = α * β * 2 ^ n`. -/
theorem card_inter_compl_add_card_compl_inter_eq_bound_iff {n : ℕ}
    {X Y : Finset (Finset (Fin n))} {α β : ℝ}
    (hX_card : (#X : ℝ) = α * 2 ^ n) (hY_card : (#Y : ℝ) = β * 2 ^ n) :
    (#(X ∩ Yᶜ) : ℝ) + (#(Xᶜ ∩ Y) : ℝ) = (α + β - 2 * α * β) * 2 ^ n ↔
      (#(X ∩ Y) : ℝ) = α * β * 2 ^ n := by
  have h1 := card_inter_add_card_inter_compl_real X Y
  have h2 := card_inter_add_card_inter_compl_real Y X
  rw [Finset.inter_comm Y X, Finset.inter_comm Y Xᶜ] at h2
  constructor <;> intro h <;> linarith

/-- Stepwise Harris–Kleitman lower bound for the triple intersection `X ∩ Y ∩ Z` in terms of
`#(X ∩ Y)` and `#Z`. -/
theorem mul_card_inter_le_card_three_inter {n : ℕ} {X Y Z : Finset (Finset (Fin n))}
    (hX : IsUpperSet (X : Set (Finset (Fin n))))
    (hY : IsUpperSet (Y : Set (Finset (Fin n))))
    (hZ : IsUpperSet (Z : Set (Finset (Fin n)))) :
    ((#Z : ℝ) / 2 ^ n) * (#(X ∩ Y) : ℝ) ≤ (#(X ∩ Y ∩ Z) : ℝ) := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hmul := card_mul_card_le_two_pow_mul_card_inter_real (isUpperSet_inter_finset hX hY) hZ
  rw [div_mul_eq_mul_div, div_le_iff₀ h2]
  linarith

/-- Stepwise Harris–Kleitman lower bound for the triple complement intersection `Xᶜ ∩ Yᶜ ∩ Zᶜ` in
terms of `#(Xᶜ ∩ Yᶜ)` and `#Zᶜ`. -/
theorem mul_card_compl_inter_le_card_three_compl_inter {n : ℕ}
    {X Y Z : Finset (Finset (Fin n))}
    (hX : IsUpperSet (X : Set (Finset (Fin n))))
    (hY : IsUpperSet (Y : Set (Finset (Fin n))))
    (hZ : IsUpperSet (Z : Set (Finset (Fin n)))) :
    ((#Zᶜ : ℝ) / 2 ^ n) * (#(Xᶜ ∩ Yᶜ) : ℝ) ≤ (#(Xᶜ ∩ Yᶜ ∩ Zᶜ) : ℝ) := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hnat := card_mul_card_le_two_pow_mul_card_inter_of_isLowerSet
    (isLowerSet_inter_finset (isLowerSet_compl_finset hX) (isLowerSet_compl_finset hY))
    (isLowerSet_compl_finset hZ)
  have hmul : (#(Xᶜ ∩ Yᶜ) : ℝ) * (#Zᶜ : ℝ) ≤ 2 ^ n * (#(Xᶜ ∩ Yᶜ ∩ Zᶜ) : ℝ) := by
    exact_mod_cast hnat
  rw [div_mul_eq_mul_div, div_le_iff₀ h2]
  linarith

/-- Three-family Harris–Kleitman lower bound for `X ∩ Y ∩ Z` in $Q_n$. -/
theorem harris_kleitman_three {n : ℕ} {X Y Z : Finset (Finset (Fin n))}
    (hX : IsUpperSet (X : Set (Finset (Fin n))))
    (hY : IsUpperSet (Y : Set (Finset (Fin n))))
    (hZ : IsUpperSet (Z : Set (Finset (Fin n)))) :
    ((#X : ℝ) / 2 ^ n) * ((#Y : ℝ) / 2 ^ n) * ((#Z : ℝ) / 2 ^ n) ≤
      (#(X ∩ Y ∩ Z) : ℝ) / 2 ^ n := by
  have hXY := harris_kleitman hX hY
  have hXYZ := harris_kleitman (isUpperSet_inter_finset hX hY) hZ
  have hZ_nonneg : 0 ≤ (#Z : ℝ) / 2 ^ n := by positivity
  exact (mul_le_mul_of_nonneg_right hXY hZ_nonneg).trans hXYZ

/-- Three-family Harris–Kleitman lower bound for the complements `Xᶜ ∩ Yᶜ ∩ Zᶜ` in $Q_n$. -/
theorem harris_kleitman_three_compl {n : ℕ} {X Y Z : Finset (Finset (Fin n))}
    (hX : IsUpperSet (X : Set (Finset (Fin n))))
    (hY : IsUpperSet (Y : Set (Finset (Fin n))))
    (hZ : IsUpperSet (Z : Set (Finset (Fin n)))) :
    ((#Xᶜ : ℝ) / 2 ^ n) * ((#Yᶜ : ℝ) / 2 ^ n) * ((#Zᶜ : ℝ) / 2 ^ n) ≤
      (#(Xᶜ ∩ Yᶜ ∩ Zᶜ) : ℝ) / 2 ^ n := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hXY_nat := card_mul_card_le_two_pow_mul_card_inter_of_isLowerSet
    (isLowerSet_compl_finset hX) (isLowerSet_compl_finset hY)
  have hXY : ((#Xᶜ : ℝ) / 2 ^ n) * ((#Yᶜ : ℝ) / 2 ^ n) ≤ (#(Xᶜ ∩ Yᶜ) : ℝ) / 2 ^ n := by
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h2 h2) h2]
    have hreal : (#Xᶜ : ℝ) * (#Yᶜ : ℝ) ≤ 2 ^ n * (#(Xᶜ ∩ Yᶜ) : ℝ) := by exact_mod_cast hXY_nat
    nlinarith
  have hXYZ_step := mul_card_compl_inter_le_card_three_compl_inter hX hY hZ
  have hXYZ : ((#(Xᶜ ∩ Yᶜ) : ℝ) / 2 ^ n) * ((#Zᶜ : ℝ) / 2 ^ n) ≤
      (#(Xᶜ ∩ Yᶜ ∩ Zᶜ) : ℝ) / 2 ^ n := by
    rw [mul_comm, ← mul_div_assoc, div_le_div_iff_of_pos_right h2]
    exact hXYZ_step
  have hZ_nonneg : 0 ≤ (#Zᶜ : ℝ) / 2 ^ n := by positivity
  exact (mul_le_mul_of_nonneg_right hXY hZ_nonneg).trans hXYZ

/-! ### Points in exactly one system ($S_1$) -/

/-- The family $S_1$ of subsets belonging to exactly one of the three set systems `X`, `Y`, `Z`. -/
def exactlyOne {α : Type*} [DecidableEq α] [Fintype α]
    (X Y Z : Finset (Finset α)) : Finset (Finset α) :=
  (X ∩ Yᶜ ∩ Zᶜ) ∪ (Xᶜ ∩ Y ∩ Zᶜ) ∪ (Xᶜ ∩ Yᶜ ∩ Z)

/-- Explicit union-of-intersections formula for `exactlyOne`. -/
theorem exactlyOne_def {α : Type*} [DecidableEq α] [Fintype α]
    (X Y Z : Finset (Finset α)) :
    exactlyOne X Y Z = (X ∩ Yᶜ ∩ Zᶜ) ∪ (Xᶜ ∩ Y ∩ Zᶜ) ∪ (Xᶜ ∩ Yᶜ ∩ Z) := by
  rfl

/-- Membership characterization for `exactlyOne`. -/
@[simp, grind =]
theorem mem_exactlyOne {α : Type*} [DecidableEq α] [Fintype α]
    {X Y Z : Finset (Finset α)} {A : Finset α} :
    A ∈ exactlyOne X Y Z ↔
      (A ∈ X ∧ A ∉ Y ∧ A ∉ Z) ∨ (A ∉ X ∧ A ∈ Y ∧ A ∉ Z) ∨ (A ∉ X ∧ A ∉ Y ∧ A ∈ Z) := by
  simp [exactlyOne]

/-- The first and second components of `exactlyOne` are disjoint. -/
theorem disjoint_exactlyOne_fst_snd {α : Type*} [DecidableEq α] [Fintype α]
    (X Y Z : Finset (Finset α)) :
    Disjoint (X ∩ Yᶜ ∩ Zᶜ) (Xᶜ ∩ Y ∩ Zᶜ) := by
  rw [Finset.disjoint_left]
  intro A h1 h2
  simp only [Finset.mem_inter, Finset.mem_compl] at h1 h2
  exact h2.1.1 h1.1.1

/-- The first and third components of `exactlyOne` are disjoint. -/
theorem disjoint_exactlyOne_fst_thd {α : Type*} [DecidableEq α] [Fintype α]
    (X Y Z : Finset (Finset α)) :
    Disjoint (X ∩ Yᶜ ∩ Zᶜ) (Xᶜ ∩ Yᶜ ∩ Z) := by
  rw [Finset.disjoint_left]
  intro A h1 h2
  simp only [Finset.mem_inter, Finset.mem_compl] at h1 h2
  exact h2.1.1 h1.1.1

/-- The second and third components of `exactlyOne` are disjoint. -/
theorem disjoint_exactlyOne_snd_thd {α : Type*} [DecidableEq α] [Fintype α]
    (X Y Z : Finset (Finset α)) :
    Disjoint (Xᶜ ∩ Y ∩ Zᶜ) (Xᶜ ∩ Yᶜ ∩ Z) := by
  rw [Finset.disjoint_left]
  intro A h1 h2
  simp only [Finset.mem_inter, Finset.mem_compl] at h1 h2
  exact h1.2 h2.2

private theorem disjoint_exactlyOne_left_thd {α : Type*} [DecidableEq α] [Fintype α]
    (X Y Z : Finset (Finset α)) :
    Disjoint ((X ∩ Yᶜ ∩ Zᶜ) ∪ (Xᶜ ∩ Y ∩ Zᶜ)) (Xᶜ ∩ Yᶜ ∩ Z) :=
  Finset.disjoint_union_left.2
    ⟨disjoint_exactlyOne_fst_thd X Y Z, disjoint_exactlyOne_snd_thd X Y Z⟩

/-- Cardinality of `exactlyOne` as the sum of the cardinalities of its three disjoint components. -/
@[simp]
theorem card_exactlyOne {α : Type*} [DecidableEq α] [Fintype α]
    (X Y Z : Finset (Finset α)) :
    #(exactlyOne X Y Z) = #(X ∩ Yᶜ ∩ Zᶜ) + #(Xᶜ ∩ Y ∩ Zᶜ) + #(Xᶜ ∩ Yᶜ ∩ Z) := by
  rw [exactlyOne_def, Finset.card_union_of_disjoint (disjoint_exactlyOne_left_thd X Y Z),
    Finset.card_union_of_disjoint (disjoint_exactlyOne_fst_snd X Y Z)]

/-- Symmetry of `exactlyOne` under swapping the first two set systems. -/
theorem exactlyOne_comm_left {α : Type*} [DecidableEq α] [Fintype α]
    (X Y Z : Finset (Finset α)) :
    exactlyOne Y X Z = exactlyOne X Y Z := by
  ext A
  simp only [mem_exactlyOne]
  tauto

/-- Symmetry of `exactlyOne` under swapping the last two set systems. -/
theorem exactlyOne_comm_right {α : Type*} [DecidableEq α] [Fintype α]
    (X Y Z : Finset (Finset α)) :
    exactlyOne X Z Y = exactlyOne X Y Z := by
  ext A
  simp only [mem_exactlyOne]
  tauto

/-- Cyclic permutation invariance of `exactlyOne`. -/
theorem exactlyOne_rotate {α : Type*} [DecidableEq α] [Fintype α]
    (X Y Z : Finset (Finset α)) :
    exactlyOne Y Z X = exactlyOne X Y Z := by
  ext A
  simp only [mem_exactlyOne]
  tauto

/-- Evaluating `exactlyOne` on complements yields the points belonging to exactly two of `X`, `Y`,
`Z`. -/
theorem exactlyOne_compl {α : Type*} [DecidableEq α] [Fintype α]
    (X Y Z : Finset (Finset α)) :
    exactlyOne Xᶜ Yᶜ Zᶜ = (Xᶜ ∩ Y ∩ Z) ∪ (X ∩ Yᶜ ∩ Z) ∪ (X ∩ Y ∩ Zᶜ) := by
  simp [exactlyOne]

/-- Complement-pair duality: points in `exactlyOne Xᶜ Yᶜ Zᶜ` coincide with points belonging to
exactly one of the pairwise intersections `Y ∩ Z`, `Z ∩ X`, and `X ∩ Y`. -/
theorem exactlyOne_compl_eq_exactlyOne_inter {α : Type*} [DecidableEq α] [Fintype α]
    (X Y Z : Finset (Finset α)) :
    exactlyOne Xᶜ Yᶜ Zᶜ = exactlyOne (Y ∩ Z) (Z ∩ X) (X ∩ Y) := by
  ext A
  simp only [mem_exactlyOne, Finset.mem_compl, Finset.mem_inter]
  tauto

/-- Four-way occupancy partition of the power set into points belonging to `0`, `1`, `2`, and `3` of
the set systems `X`, `Y`, `Z`. -/
theorem card_partition_three {α : Type*} [DecidableEq α] [Fintype α]
    (X Y Z : Finset (Finset α)) :
    #(Xᶜ ∩ Yᶜ ∩ Zᶜ) + #(exactlyOne X Y Z) + #(exactlyOne Xᶜ Yᶜ Zᶜ) + #(X ∩ Y ∩ Z) =
      2 ^ Fintype.card α := by
  have huniv :
      (Xᶜ ∩ Yᶜ ∩ Zᶜ) ∪ (exactlyOne X Y Z) ∪ (exactlyOne Xᶜ Yᶜ Zᶜ) ∪ (X ∩ Y ∩ Z) =
        (Finset.univ : Finset (Finset α)) := by
    ext A
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl, mem_exactlyOne,
      Finset.mem_univ, iff_true]
    by_cases hX : A ∈ X <;> by_cases hY : A ∈ Y <;> by_cases hZ : A ∈ Z <;> simp [hX, hY, hZ]
  have hdisj1 : Disjoint (Xᶜ ∩ Yᶜ ∩ Zᶜ) (exactlyOne X Y Z) := by
    rw [Finset.disjoint_left]
    intro A h0 h1
    simp only [Finset.mem_inter, Finset.mem_compl, mem_exactlyOne] at h0 h1
    tauto
  have hdisj2 :
      Disjoint ((Xᶜ ∩ Yᶜ ∩ Zᶜ) ∪ exactlyOne X Y Z) (exactlyOne Xᶜ Yᶜ Zᶜ) := by
    rw [Finset.disjoint_left]
    intro A h01 h2
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl, mem_exactlyOne] at h01 h2
    tauto
  have hdisj3 :
      Disjoint (((Xᶜ ∩ Yᶜ ∩ Zᶜ) ∪ exactlyOne X Y Z) ∪ exactlyOne Xᶜ Yᶜ Zᶜ) (X ∩ Y ∩ Z) := by
    rw [Finset.disjoint_left]
    intro A h012 h3
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl, mem_exactlyOne] at h012 h3
    tauto
  have hcard := congrArg Finset.card huniv
  rwa [Finset.card_union_of_disjoint hdisj3, Finset.card_union_of_disjoint hdisj2,
    Finset.card_union_of_disjoint hdisj1, Finset.card_univ, Fintype.card_finset] at hcard

/-- Double-counting identity expressing `#X + #Y + #Z` in terms of the occupancy counts for `1`,
`2`, and `3` systems. -/
theorem card_add_three_eq {α : Type*} [DecidableEq α] [Fintype α]
    (X Y Z : Finset (Finset α)) :
    #X + #Y + #Z =
      #(exactlyOne X Y Z) + 2 * #(exactlyOne Xᶜ Yᶜ Zᶜ) + 3 * #(X ∩ Y ∩ Z) := by
  have decompose (A B C : Finset (Finset α)) :
      #A = #(A ∩ Bᶜ ∩ Cᶜ) + #(A ∩ B ∩ Cᶜ) + #(A ∩ Bᶜ ∩ C) + #(A ∩ B ∩ C) := by
    have hAB := card_inter_add_card_inter_compl_finset A B
    have h1 := card_inter_add_card_inter_compl_finset (A ∩ B) C
    have h2 := card_inter_add_card_inter_compl_finset (A ∩ Bᶜ) C
    omega
  have hX := decompose X Y Z
  have hY := decompose Y X Z
  have hZ := decompose Z X Y
  have hYXZ : Y ∩ Xᶜ ∩ Zᶜ = Xᶜ ∩ Y ∩ Zᶜ := by
    ext S; simp only [Finset.mem_inter, Finset.mem_compl]; tauto
  have hZXcYc : Z ∩ Xᶜ ∩ Yᶜ = Xᶜ ∩ Yᶜ ∩ Z := by
    ext S; simp only [Finset.mem_inter, Finset.mem_compl]; tauto
  have hYXcZ : Y ∩ Xᶜ ∩ Z = Xᶜ ∩ Y ∩ Z := by
    ext S; simp only [Finset.mem_inter, Finset.mem_compl]; tauto
  have hZXYc : Z ∩ X ∩ Yᶜ = X ∩ Yᶜ ∩ Z := by
    ext S; simp only [Finset.mem_inter, Finset.mem_compl]; tauto
  have hZXcY : Z ∩ Xᶜ ∩ Y = Xᶜ ∩ Y ∩ Z := by
    ext S; simp only [Finset.mem_inter, Finset.mem_compl]; tauto
  have hYXZc : Y ∩ X ∩ Zᶜ = X ∩ Y ∩ Zᶜ := by
    ext S; simp only [Finset.mem_inter, Finset.mem_compl]; tauto
  have hYXZ3 : Y ∩ X ∩ Z = X ∩ Y ∩ Z := by
    ext S; simp only [Finset.mem_inter]; tauto
  have hZXY3 : Z ∩ X ∩ Y = X ∩ Y ∩ Z := by
    ext S; simp only [Finset.mem_inter]; tauto
  have hc1 := card_exactlyOne X Y Z
  have hc2 := card_exactlyOne Xᶜ Yᶜ Zᶜ
  simp only [compl_compl] at hc2
  rw [hYXZ, hYXcZ, hYXZc, hYXZ3] at hY
  rw [hZXcYc, hZXYc, hZXcY, hZXY3] at hZ
  omega

/-! ### Independent product construction $Q_{a+b+c} \cong Q_a \times Q_b \times Q_c$ -/

/-- First coordinate block embedding `Fin a ↪ Fin (a + b + c)`. -/
private def cubeEmbA (a b c : ℕ) : Fin a ↪ Fin (a + b + c) where
  toFun i := Fin.castAdd c (Fin.castAdd b i)
  inj' i j hij := by
    apply Fin.ext
    have hval := congrArg Fin.val hij
    simpa using hval

/-- Second coordinate block embedding `Fin b ↪ Fin (a + b + c)`. -/
private def cubeEmbB (a b c : ℕ) : Fin b ↪ Fin (a + b + c) where
  toFun j := Fin.castAdd c (Fin.natAdd a j)
  inj' i j hij := by
    apply Fin.ext
    have hval := congrArg Fin.val hij
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    omega

/-- Third coordinate block embedding `Fin c ↪ Fin (a + b + c)`. -/
private def cubeEmbC (a b c : ℕ) : Fin c ↪ Fin (a + b + c) where
  toFun k := Fin.natAdd (a + b) k
  inj' i j hij := by
    apply Fin.ext
    have hval := congrArg Fin.val hij
    simp only [Fin.val_natAdd] at hval
    omega

@[simp]
private theorem cubeEmbA_apply (a b c : ℕ) (i : Fin a) :
    cubeEmbA a b c i = Fin.castAdd c (Fin.castAdd b i) := rfl

@[simp]
private theorem cubeEmbB_apply (a b c : ℕ) (j : Fin b) :
    cubeEmbB a b c j = Fin.castAdd c (Fin.natAdd a j) := rfl

@[simp]
private theorem cubeEmbC_apply (a b c : ℕ) (k : Fin c) :
    cubeEmbC a b c k = Fin.natAdd (a + b) k := rfl

/-- Projection of a subset of `Fin (a + b + c)` onto the first block `Fin a`. -/
def cubeProjA (a b c : ℕ) (S : Finset (Fin (a + b + c))) : Finset (Fin a) :=
  Finset.univ.filter fun i => Fin.castAdd c (Fin.castAdd b i) ∈ S

/-- Projection of a subset of `Fin (a + b + c)` onto the second block `Fin b`. -/
def cubeProjB (a b c : ℕ) (S : Finset (Fin (a + b + c))) : Finset (Fin b) :=
  Finset.univ.filter fun j => Fin.castAdd c (Fin.natAdd a j) ∈ S

/-- Projection of a subset of `Fin (a + b + c)` onto the third block `Fin c`. -/
def cubeProjC (a b c : ℕ) (S : Finset (Fin (a + b + c))) : Finset (Fin c) :=
  Finset.univ.filter fun k => Fin.natAdd (a + b) k ∈ S

/-- Reassembly of subsets of `Fin a`, `Fin b`, and `Fin c` into a subset of `Fin (a + b + c)`. -/
def cubeJoin (a b c : ℕ) (A : Finset (Fin a)) (B : Finset (Fin b)) (C : Finset (Fin c)) :
    Finset (Fin (a + b + c)) :=
  A.map (cubeEmbA a b c) ∪ B.map (cubeEmbB a b c) ∪ C.map (cubeEmbC a b c)

/-- Definitional unfolding of `cubeProjA`. -/
theorem cubeProjA_def (a b c : ℕ) (S : Finset (Fin (a + b + c))) :
    cubeProjA a b c S = Finset.univ.filter fun i => Fin.castAdd c (Fin.castAdd b i) ∈ S := by
  rfl

/-- Definitional unfolding of `cubeProjB`. -/
theorem cubeProjB_def (a b c : ℕ) (S : Finset (Fin (a + b + c))) :
    cubeProjB a b c S = Finset.univ.filter fun j => Fin.castAdd c (Fin.natAdd a j) ∈ S := by
  rfl

/-- Definitional unfolding of `cubeProjC`. -/
theorem cubeProjC_def (a b c : ℕ) (S : Finset (Fin (a + b + c))) :
    cubeProjC a b c S = Finset.univ.filter fun k => Fin.natAdd (a + b) k ∈ S := by
  rfl

/-- Membership characterization for `cubeProjA`. -/
@[simp, grind =]
theorem mem_cubeProjA {a b c : ℕ} {S : Finset (Fin (a + b + c))} {i : Fin a} :
    i ∈ cubeProjA a b c S ↔ Fin.castAdd c (Fin.castAdd b i) ∈ S := by
  simp [cubeProjA]

/-- Membership characterization for `cubeProjB`. -/
@[simp, grind =]
theorem mem_cubeProjB {a b c : ℕ} {S : Finset (Fin (a + b + c))} {j : Fin b} :
    j ∈ cubeProjB a b c S ↔ Fin.castAdd c (Fin.natAdd a j) ∈ S := by
  simp [cubeProjB]

/-- Membership characterization for `cubeProjC`. -/
@[simp, grind =]
theorem mem_cubeProjC {a b c : ℕ} {S : Finset (Fin (a + b + c))} {k : Fin c} :
    k ∈ cubeProjC a b c S ↔ Fin.natAdd (a + b) k ∈ S := by
  simp [cubeProjC]

/-- Monotonicity of `cubeProjA` with respect to subset inclusion. -/
theorem cubeProjA_mono {a b c : ℕ} {S T : Finset (Fin (a + b + c))} (hST : S ⊆ T) :
    cubeProjA a b c S ⊆ cubeProjA a b c T := fun _ hi =>
  mem_cubeProjA.2 (hST (mem_cubeProjA.1 hi))

/-- Monotonicity of `cubeProjB` with respect to subset inclusion. -/
theorem cubeProjB_mono {a b c : ℕ} {S T : Finset (Fin (a + b + c))} (hST : S ⊆ T) :
    cubeProjB a b c S ⊆ cubeProjB a b c T := fun _ hj =>
  mem_cubeProjB.2 (hST (mem_cubeProjB.1 hj))

/-- Monotonicity of `cubeProjC` with respect to subset inclusion. -/
theorem cubeProjC_mono {a b c : ℕ} {S T : Finset (Fin (a + b + c))} (hST : S ⊆ T) :
    cubeProjC a b c S ⊆ cubeProjC a b c T := fun _ hk =>
  mem_cubeProjC.2 (hST (mem_cubeProjC.1 hk))

/-- Monotonicity of `cubeJoin` in all three coordinate blocks. -/
theorem cubeJoin_mono {a b c : ℕ} {A₁ A₂ : Finset (Fin a)} {B₁ B₂ : Finset (Fin b)}
    {C₁ C₂ : Finset (Fin c)} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (hC : C₁ ⊆ C₂) :
    cubeJoin a b c A₁ B₁ C₁ ⊆ cubeJoin a b c A₂ B₂ C₂ := by
  unfold cubeJoin
  gcongr

/-- Projecting `cubeJoin A B C` onto the first block recovers `A`. -/
@[simp]
theorem cubeProjA_cubeJoin (a b c : ℕ) (A : Finset (Fin a)) (B : Finset (Fin b))
    (C : Finset (Fin c)) :
    cubeProjA a b c (cubeJoin a b c A B C) = A := by
  ext i
  simp only [mem_cubeProjA, cubeJoin, Finset.mem_union, Finset.mem_map, cubeEmbA_apply,
    cubeEmbB_apply, cubeEmbC_apply]
  constructor
  · rintro ((⟨i', hi', h⟩ | ⟨j, _, h⟩) | ⟨k, _, h⟩)
    · have hval := congrArg Fin.val h
      simp only [Fin.val_castAdd] at hval
      have : i' = i := Fin.ext hval
      rwa [← this]
    · have hval := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    · have hval := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
  · intro hi
    exact Or.inl (Or.inl ⟨i, hi, rfl⟩)

/-- Projecting `cubeJoin A B C` onto the second block recovers `B`. -/
@[simp]
theorem cubeProjB_cubeJoin (a b c : ℕ) (A : Finset (Fin a)) (B : Finset (Fin b))
    (C : Finset (Fin c)) :
    cubeProjB a b c (cubeJoin a b c A B C) = B := by
  ext j
  simp only [mem_cubeProjB, cubeJoin, Finset.mem_union, Finset.mem_map, cubeEmbA_apply,
    cubeEmbB_apply, cubeEmbC_apply]
  constructor
  · rintro ((⟨i, _, h⟩ | ⟨j', hj', h⟩) | ⟨k, _, h⟩)
    · have hval := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    · have hval := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      have : j' = j := Fin.ext (by omega)
      rwa [← this]
    · have hval := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
  · intro hj
    exact Or.inl (Or.inr ⟨j, hj, rfl⟩)

/-- Projecting `cubeJoin A B C` onto the third block recovers `C`. -/
@[simp]
theorem cubeProjC_cubeJoin (a b c : ℕ) (A : Finset (Fin a)) (B : Finset (Fin b))
    (C : Finset (Fin c)) :
    cubeProjC a b c (cubeJoin a b c A B C) = C := by
  ext k
  simp only [mem_cubeProjC, cubeJoin, Finset.mem_union, Finset.mem_map, cubeEmbA_apply,
    cubeEmbB_apply, cubeEmbC_apply]
  constructor
  · rintro ((⟨i, _, h⟩ | ⟨j, _, h⟩) | ⟨k', hk', h⟩)
    · have hval := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    · have hval := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    · have hval := congrArg Fin.val h
      simp only [Fin.val_natAdd] at hval
      have : k' = k := Fin.ext (by omega)
      rwa [← this]
  · intro hk
    exact Or.inr ⟨k, hk, rfl⟩

/-- Rejoining the three coordinate projections of `S` recovers `S`. -/
@[simp]
theorem cubeJoin_cubeProj (a b c : ℕ) (S : Finset (Fin (a + b + c))) :
    cubeJoin a b c (cubeProjA a b c S) (cubeProjB a b c S) (cubeProjC a b c S) = S := by
  ext x
  simp only [cubeJoin, Finset.mem_union, Finset.mem_map, mem_cubeProjA, mem_cubeProjB,
    mem_cubeProjC, cubeEmbA_apply, cubeEmbB_apply, cubeEmbC_apply]
  constructor
  · rintro ((⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨k, hk, rfl⟩) <;> assumption
  · intro hx
    by_cases h1 : x.val < a
    · have hx_eq : Fin.castAdd c (Fin.castAdd b ⟨x.val, h1⟩) = x := by
        apply Fin.ext
        simp
      exact Or.inl (Or.inl ⟨⟨x.val, h1⟩, hx_eq.symm ▸ hx, hx_eq⟩)
    · by_cases h2 : x.val < a + b
      · have hx_eq : Fin.castAdd c (Fin.natAdd a ⟨x.val - a, by omega⟩) = x := by
          apply Fin.ext
          simp only [Fin.val_castAdd, Fin.val_natAdd]
          omega
        exact Or.inl (Or.inr ⟨⟨x.val - a, by omega⟩, hx_eq.symm ▸ hx, hx_eq⟩)
      · have hx_eq : Fin.natAdd (a + b) ⟨x.val - (a + b), by omega⟩ = x := by
          apply Fin.ext
          simp only [Fin.val_natAdd]
          omega
        exact Or.inr ⟨⟨x.val - (a + b), by omega⟩, hx_eq.symm ▸ hx, hx_eq⟩

/-- Canonical order isomorphism $Q_{a+b+c} \cong Q_a \times Q_b \times Q_c$ decomposing subsets of
`Fin (a + b + c)` into their three coordinate blocks. -/
def cubeProdOrderIso (a b c : ℕ) :
    Finset (Fin (a + b + c)) ≃o Finset (Fin a) × Finset (Fin b) × Finset (Fin c) where
  toFun S := (cubeProjA a b c S, cubeProjB a b c S, cubeProjC a b c S)
  invFun p := cubeJoin a b c p.1 p.2.1 p.2.2
  left_inv S := cubeJoin_cubeProj a b c S
  right_inv p := by
    rcases p with ⟨A, B, C⟩
    simp
  map_rel_iff' {S T} := by
    simp only [Equiv.coe_fn_mk]
    constructor
    · intro h
      have hjoin := cubeJoin_mono h.1 h.2.1 h.2.2
      simpa only [cubeJoin_cubeProj] using hjoin
    · intro hST
      exact ⟨cubeProjA_mono hST, cubeProjB_mono hST, cubeProjC_mono hST⟩

/-- Forward evaluation of `cubeProdOrderIso`. -/
@[simp]
theorem cubeProdOrderIso_apply (a b c : ℕ) (S : Finset (Fin (a + b + c))) :
    cubeProdOrderIso a b c S = (cubeProjA a b c S, cubeProjB a b c S, cubeProjC a b c S) := by
  rfl

/-- Inverse evaluation of `cubeProdOrderIso`. -/
@[simp]
theorem cubeProdOrderIso_symm_apply (a b c : ℕ)
    (p : Finset (Fin a) × Finset (Fin b) × Finset (Fin c)) :
    (cubeProdOrderIso a b c).symm p = cubeJoin a b c p.1 p.2.1 p.2.2 := by
  rfl

/-- Pullback of a set system `X₀` in $Q_a$ to $Q_{a+b+c}$ along the first coordinate block. -/
def prodLiftX (a b c : ℕ) (X₀ : Finset (Finset (Fin a))) : Finset (Finset (Fin (a + b + c))) :=
  Finset.univ.filter fun S => cubeProjA a b c S ∈ X₀

/-- Pullback of a set system `Y₀` in $Q_b$ to $Q_{a+b+c}$ along the second coordinate block. -/
def prodLiftY (a b c : ℕ) (Y₀ : Finset (Finset (Fin b))) : Finset (Finset (Fin (a + b + c))) :=
  Finset.univ.filter fun S => cubeProjB a b c S ∈ Y₀

/-- Pullback of a set system `Z₀` in $Q_c$ to $Q_{a+b+c}$ along the third coordinate block. -/
def prodLiftZ (a b c : ℕ) (Z₀ : Finset (Finset (Fin c))) : Finset (Finset (Fin (a + b + c))) :=
  Finset.univ.filter fun S => cubeProjC a b c S ∈ Z₀

/-- Definitional unfolding of `prodLiftX`. -/
theorem prodLiftX_def (a b c : ℕ) (X₀ : Finset (Finset (Fin a))) :
    prodLiftX a b c X₀ = Finset.univ.filter fun S => cubeProjA a b c S ∈ X₀ := by
  rfl

/-- Definitional unfolding of `prodLiftY`. -/
theorem prodLiftY_def (a b c : ℕ) (Y₀ : Finset (Finset (Fin b))) :
    prodLiftY a b c Y₀ = Finset.univ.filter fun S => cubeProjB a b c S ∈ Y₀ := by
  rfl

/-- Definitional unfolding of `prodLiftZ`. -/
theorem prodLiftZ_def (a b c : ℕ) (Z₀ : Finset (Finset (Fin c))) :
    prodLiftZ a b c Z₀ = Finset.univ.filter fun S => cubeProjC a b c S ∈ Z₀ := by
  rfl

/-- Membership characterization for `prodLiftX`. -/
@[simp, grind =]
theorem mem_prodLiftX {a b c : ℕ} {X₀ : Finset (Finset (Fin a))}
    {S : Finset (Fin (a + b + c))} :
    S ∈ prodLiftX a b c X₀ ↔ cubeProjA a b c S ∈ X₀ := by
  simp [prodLiftX]

/-- Membership characterization for `prodLiftY`. -/
@[simp, grind =]
theorem mem_prodLiftY {a b c : ℕ} {Y₀ : Finset (Finset (Fin b))}
    {S : Finset (Fin (a + b + c))} :
    S ∈ prodLiftY a b c Y₀ ↔ cubeProjB a b c S ∈ Y₀ := by
  simp [prodLiftY]

/-- Membership characterization for `prodLiftZ`. -/
@[simp, grind =]
theorem mem_prodLiftZ {a b c : ℕ} {Z₀ : Finset (Finset (Fin c))}
    {S : Finset (Fin (a + b + c))} :
    S ∈ prodLiftZ a b c Z₀ ↔ cubeProjC a b c S ∈ Z₀ := by
  simp [prodLiftZ]

/-- Complement of `prodLiftX` commutes with coordinate pullback. -/
@[simp]
theorem compl_prodLiftX (a b c : ℕ) (X₀ : Finset (Finset (Fin a))) :
    (prodLiftX a b c X₀)ᶜ = prodLiftX a b c X₀ᶜ := by
  ext S
  simp

/-- Complement of `prodLiftY` commutes with coordinate pullback. -/
@[simp]
theorem compl_prodLiftY (a b c : ℕ) (Y₀ : Finset (Finset (Fin b))) :
    (prodLiftY a b c Y₀)ᶜ = prodLiftY a b c Y₀ᶜ := by
  ext S
  simp

/-- Complement of `prodLiftZ` commutes with coordinate pullback. -/
@[simp]
theorem compl_prodLiftZ (a b c : ℕ) (Z₀ : Finset (Finset (Fin c))) :
    (prodLiftZ a b c Z₀)ᶜ = prodLiftZ a b c Z₀ᶜ := by
  ext S
  simp

/-- Pulling back `Finset.univ` along `prodLiftX` yields `Finset.univ`. -/
@[simp]
theorem prodLiftX_univ (a b c : ℕ) :
    prodLiftX a b c Finset.univ = Finset.univ := by
  ext S; simp

/-- Pulling back `Finset.univ` along `prodLiftY` yields `Finset.univ`. -/
@[simp]
theorem prodLiftY_univ (a b c : ℕ) :
    prodLiftY a b c Finset.univ = Finset.univ := by
  ext S; simp

/-- Pulling back `Finset.univ` along `prodLiftZ` yields `Finset.univ`. -/
@[simp]
theorem prodLiftZ_univ (a b c : ℕ) :
    prodLiftZ a b c Finset.univ = Finset.univ := by
  ext S; simp

/-- Coordinate pullback `prodLiftX` preserves upward closedness. -/
theorem isUpperSet_prodLiftX {a b c : ℕ} {X₀ : Finset (Finset (Fin a))}
    (hX₀ : IsUpperSet (X₀ : Set (Finset (Fin a)))) :
    IsUpperSet ((prodLiftX a b c X₀ : Finset (Finset (Fin (a + b + c)))) :
      Set (Finset (Fin (a + b + c)))) := by
  intro S T hST hS
  simp only [Finset.mem_coe, mem_prodLiftX] at hS ⊢
  exact hX₀ (cubeProjA_mono hST) hS

/-- Coordinate pullback `prodLiftY` preserves upward closedness. -/
theorem isUpperSet_prodLiftY {a b c : ℕ} {Y₀ : Finset (Finset (Fin b))}
    (hY₀ : IsUpperSet (Y₀ : Set (Finset (Fin b)))) :
    IsUpperSet ((prodLiftY a b c Y₀ : Finset (Finset (Fin (a + b + c)))) :
      Set (Finset (Fin (a + b + c)))) := by
  intro S T hST hS
  simp only [Finset.mem_coe, mem_prodLiftY] at hS ⊢
  exact hY₀ (cubeProjB_mono hST) hS

/-- Coordinate pullback `prodLiftZ` preserves upward closedness. -/
theorem isUpperSet_prodLiftZ {a b c : ℕ} {Z₀ : Finset (Finset (Fin c))}
    (hZ₀ : IsUpperSet (Z₀ : Set (Finset (Fin c)))) :
    IsUpperSet ((prodLiftZ a b c Z₀ : Finset (Finset (Fin (a + b + c)))) :
      Set (Finset (Fin (a + b + c)))) := by
  intro S T hST hS
  simp only [Finset.mem_coe, mem_prodLiftZ] at hS ⊢
  exact hZ₀ (cubeProjC_mono hST) hS

/-- Exact product cardinality formula for the intersection of three independent coordinate
pullbacks in $Q_{a+b+c}$. -/
theorem card_prodLift_inter_three (a b c : ℕ)
    (A₀ : Finset (Finset (Fin a)))
    (B₀ : Finset (Finset (Fin b)))
    (C₀ : Finset (Finset (Fin c))) :
    #(prodLiftX a b c A₀ ∩ prodLiftY a b c B₀ ∩ prodLiftZ a b c C₀) =
      #A₀ * #B₀ * #C₀ := by
  have hbij :
      #(prodLiftX a b c A₀ ∩ prodLiftY a b c B₀ ∩ prodLiftZ a b c C₀) =
        #(A₀ ×ˢ (B₀ ×ˢ C₀)) := by
    refine Finset.card_bij (fun S _ => cubeProdOrderIso a b c S) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_inter, mem_prodLiftX, mem_prodLiftY, mem_prodLiftZ] at hS
      simp [hS.1.1, hS.1.2, hS.2]
    · intro S₁ _ S₂ _ hEq
      exact (cubeProdOrderIso a b c).injective hEq
    · rintro ⟨A, B, C⟩ hp
      simp only [Finset.mem_product] at hp
      refine ⟨(cubeProdOrderIso a b c).symm (A, B, C), ?_, ?_⟩
      · simp [hp.1, hp.2.1, hp.2.2]
      · simp
  rw [hbij, Finset.card_product, Finset.card_product, mul_assoc]

/-- Exact real cardinality of `prodLiftX` for a family `X₀` of density `α` in $Q_a$. -/
theorem card_prodLiftX_real {a b c : ℕ} {X₀ : Finset (Finset (Fin a))} {α : ℝ}
    (hX₀ : (#X₀ : ℝ) = α * 2 ^ a) :
    (#(prodLiftX a b c X₀) : ℝ) = α * 2 ^ (a + b + c) := by
  have hnat : #(prodLiftX a b c X₀) = #X₀ * 2 ^ b * 2 ^ c := by
    have h := card_prodLift_inter_three a b c X₀ Finset.univ Finset.univ
    simpa [mul_assoc] using h
  have hreal : (#(prodLiftX a b c X₀) : ℝ) = (#X₀ : ℝ) * 2 ^ b * 2 ^ c := by exact_mod_cast hnat
  rw [hreal, hX₀, pow_add, pow_add]
  ring

/-- Exact real cardinality of `prodLiftY` for a family `Y₀` of density `β` in $Q_b$. -/
theorem card_prodLiftY_real {a b c : ℕ} {Y₀ : Finset (Finset (Fin b))} {β : ℝ}
    (hY₀ : (#Y₀ : ℝ) = β * 2 ^ b) :
    (#(prodLiftY a b c Y₀) : ℝ) = β * 2 ^ (a + b + c) := by
  have hnat : #(prodLiftY a b c Y₀) = 2 ^ a * #Y₀ * 2 ^ c := by
    have h := card_prodLift_inter_three a b c Finset.univ Y₀ Finset.univ
    simpa using h
  have hreal : (#(prodLiftY a b c Y₀) : ℝ) = 2 ^ a * (#Y₀ : ℝ) * 2 ^ c := by exact_mod_cast hnat
  rw [hreal, hY₀, pow_add, pow_add]
  ring

/-- Exact real cardinality of `prodLiftZ` for a family `Z₀` of density `γ` in $Q_c$. -/
theorem card_prodLiftZ_real {a b c : ℕ} {Z₀ : Finset (Finset (Fin c))} {γ : ℝ}
    (hZ₀ : (#Z₀ : ℝ) = γ * 2 ^ c) :
    (#(prodLiftZ a b c Z₀) : ℝ) = γ * 2 ^ (a + b + c) := by
  have hnat : #(prodLiftZ a b c Z₀) = 2 ^ a * 2 ^ b * #Z₀ := by
    have h := card_prodLift_inter_three a b c Finset.univ Finset.univ Z₀
    simpa using h
  have hreal : (#(prodLiftZ a b c Z₀) : ℝ) = 2 ^ a * 2 ^ b * (#Z₀ : ℝ) := by exact_mod_cast hnat
  rw [hreal, hZ₀, pow_add, pow_add]
  ring

/-- Cardinality of `X ∩ Yᶜ ∩ Zᶜ` for independent coordinate pullbacks of densities `α`, `β`, `γ`. -/
theorem card_prodLift_fst_only_real {a b c : ℕ}
    {X₀ : Finset (Finset (Fin a))} {Y₀ : Finset (Finset (Fin b))}
    {Z₀ : Finset (Finset (Fin c))} {α β γ : ℝ}
    (hX₀ : (#X₀ : ℝ) = α * 2 ^ a)
    (hY₀ : (#Y₀ : ℝ) = β * 2 ^ b)
    (hZ₀ : (#Z₀ : ℝ) = γ * 2 ^ c) :
    (#(prodLiftX a b c X₀ ∩ (prodLiftY a b c Y₀)ᶜ ∩ (prodLiftZ a b c Z₀)ᶜ) : ℝ) =
      α * (1 - β) * (1 - γ) * 2 ^ (a + b + c) := by
  rw [compl_prodLiftY, compl_prodLiftZ]
  have hnat := card_prodLift_inter_three a b c X₀ Y₀ᶜ Z₀ᶜ
  have hreal :
      (#(prodLiftX a b c X₀ ∩ prodLiftY a b c Y₀ᶜ ∩ prodLiftZ a b c Z₀ᶜ) : ℝ) =
        (#X₀ : ℝ) * (#Y₀ᶜ : ℝ) * (#Z₀ᶜ : ℝ) := by
    exact_mod_cast hnat
  rw [hreal, card_compl_finset_real Y₀, card_compl_finset_real Z₀, hX₀, hY₀, hZ₀, pow_add, pow_add]
  ring

/-- Cardinality of `Xᶜ ∩ Y ∩ Zᶜ` for independent coordinate pullbacks of densities `α`, `β`, `γ`. -/
theorem card_prodLift_snd_only_real {a b c : ℕ}
    {X₀ : Finset (Finset (Fin a))} {Y₀ : Finset (Finset (Fin b))}
    {Z₀ : Finset (Finset (Fin c))} {α β γ : ℝ}
    (hX₀ : (#X₀ : ℝ) = α * 2 ^ a)
    (hY₀ : (#Y₀ : ℝ) = β * 2 ^ b)
    (hZ₀ : (#Z₀ : ℝ) = γ * 2 ^ c) :
    (#((prodLiftX a b c X₀)ᶜ ∩ prodLiftY a b c Y₀ ∩ (prodLiftZ a b c Z₀)ᶜ) : ℝ) =
      (1 - α) * β * (1 - γ) * 2 ^ (a + b + c) := by
  rw [compl_prodLiftX, compl_prodLiftZ]
  have hnat := card_prodLift_inter_three a b c X₀ᶜ Y₀ Z₀ᶜ
  have hreal :
      (#(prodLiftX a b c X₀ᶜ ∩ prodLiftY a b c Y₀ ∩ prodLiftZ a b c Z₀ᶜ) : ℝ) =
        (#X₀ᶜ : ℝ) * (#Y₀ : ℝ) * (#Z₀ᶜ : ℝ) := by
    exact_mod_cast hnat
  rw [hreal, card_compl_finset_real X₀, card_compl_finset_real Z₀, hX₀, hY₀, hZ₀, pow_add, pow_add]
  ring

/-- Cardinality of `Xᶜ ∩ Yᶜ ∩ Z` for independent coordinate pullbacks of densities `α`, `β`, `γ`. -/
theorem card_prodLift_thd_only_real {a b c : ℕ}
    {X₀ : Finset (Finset (Fin a))} {Y₀ : Finset (Finset (Fin b))}
    {Z₀ : Finset (Finset (Fin c))} {α β γ : ℝ}
    (hX₀ : (#X₀ : ℝ) = α * 2 ^ a)
    (hY₀ : (#Y₀ : ℝ) = β * 2 ^ b)
    (hZ₀ : (#Z₀ : ℝ) = γ * 2 ^ c) :
    (#((prodLiftX a b c X₀)ᶜ ∩ (prodLiftY a b c Y₀)ᶜ ∩ prodLiftZ a b c Z₀) : ℝ) =
      (1 - α) * (1 - β) * γ * 2 ^ (a + b + c) := by
  rw [compl_prodLiftX, compl_prodLiftY]
  have hnat := card_prodLift_inter_three a b c X₀ᶜ Y₀ᶜ Z₀
  have hreal :
      (#(prodLiftX a b c X₀ᶜ ∩ prodLiftY a b c Y₀ᶜ ∩ prodLiftZ a b c Z₀) : ℝ) =
        (#X₀ᶜ : ℝ) * (#Y₀ᶜ : ℝ) * (#Z₀ : ℝ) := by
    exact_mod_cast hnat
  rw [hreal, card_compl_finset_real X₀, card_compl_finset_real Y₀, hX₀, hY₀, hZ₀, pow_add, pow_add]
  ring

/-- Equal-density formula for `exactlyOne` on three independent coordinate pullbacks: if each
coordinate factor has density `ρ`, then `exactlyOne` has density `3 * ρ * (1 - ρ) ^ 2`. -/
theorem density_exactlyOne_prodLift_eq {a b c : ℕ}
    {X₀ : Finset (Finset (Fin a))} {Y₀ : Finset (Finset (Fin b))}
    {Z₀ : Finset (Finset (Fin c))} {ρ : ℝ}
    (hX₀ : (#X₀ : ℝ) = ρ * 2 ^ a)
    (hY₀ : (#Y₀ : ℝ) = ρ * 2 ^ b)
    (hZ₀ : (#Z₀ : ℝ) = ρ * 2 ^ c) :
    (#(exactlyOne (prodLiftX a b c X₀) (prodLiftY a b c Y₀) (prodLiftZ a b c Z₀)) : ℝ) /
        2 ^ (a + b + c) =
      3 * ρ * (1 - ρ) ^ 2 := by
  have h2 : (2 : ℝ) ^ (a + b + c) ≠ 0 := by positivity
  rw [card_exactlyOne, Nat.cast_add, Nat.cast_add,
    card_prodLift_fst_only_real hX₀ hY₀ hZ₀,
    card_prodLift_snd_only_real hX₀ hY₀ hZ₀,
    card_prodLift_thd_only_real hX₀ hY₀ hZ₀,
    div_eq_iff h2]
  ring

/-- Cubic upper bound `3 * ρ * (1 - ρ) ^ 2 ≤ 4 / 9` for any `ρ ≤ 1`. -/
theorem three_mul_one_sub_sq_le_four_ninths {ρ : ℝ} (hρ1 : ρ ≤ 1) :
    3 * ρ * (1 - ρ) ^ 2 ≤ 4 / 9 := by
  have hdiff : 4 / 9 - 3 * ρ * (1 - ρ) ^ 2 = (3 * ρ - 1) ^ 2 * (4 - 3 * ρ) / 9 := by ring
  have hsq : 0 ≤ (3 * ρ - 1) ^ 2 := sq_nonneg (3 * ρ - 1)
  have hlin : 0 ≤ 4 - 3 * ρ := by linarith
  have hnonneg : 0 ≤ (3 * ρ - 1) ^ 2 * (4 - 3 * ρ) / 9 := by positivity
  linarith

/-- Two-sided range `0 ≤ 3 * ρ * (1 - ρ) ^ 2 ≤ 4 / 9` for densities `ρ ∈ [0, 1]`. -/
theorem three_mul_one_sub_sq_bounds {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    0 ≤ 3 * ρ * (1 - ρ) ^ 2 ∧ 3 * ρ * (1 - ρ) ^ 2 ≤ 4 / 9 :=
  ⟨by positivity, three_mul_one_sub_sq_le_four_ninths hρ1⟩

/-- For `ρ ≤ 1`, equality `3 * ρ * (1 - ρ) ^ 2 = 4 / 9` holds if and only if `ρ = 1 / 3`. -/
theorem three_mul_one_sub_sq_eq_four_ninths_iff {ρ : ℝ} (hρ1 : ρ ≤ 1) :
    3 * ρ * (1 - ρ) ^ 2 = 4 / 9 ↔ ρ = 1 / 3 := by
  constructor
  · intro h
    have hfac : (3 * ρ - 1) ^ 2 * (4 - 3 * ρ) = 0 := by
      have : (3 * ρ - 1) ^ 2 * (4 - 3 * ρ) = 9 * (4 / 9 - 3 * ρ * (1 - ρ) ^ 2) := by ring
      rw [this, h]
      ring
    rcases mul_eq_zero.1 hfac with h1 | h2
    · nlinarith
    · linarith
  · rintro rfl
    norm_num

/-- For independent equal-density coordinate pullbacks, the density of `exactlyOne` is at most
`4 / 9`. -/
theorem density_exactlyOne_prodLift_le_four_ninths {a b c : ℕ}
    {X₀ : Finset (Finset (Fin a))} {Y₀ : Finset (Finset (Fin b))}
    {Z₀ : Finset (Finset (Fin c))} {ρ : ℝ}
    (hX₀ : (#X₀ : ℝ) = ρ * 2 ^ a)
    (hY₀ : (#Y₀ : ℝ) = ρ * 2 ^ b)
    (hZ₀ : (#Z₀ : ℝ) = ρ * 2 ^ c) :
    (#(exactlyOne (prodLiftX a b c X₀) (prodLiftY a b c Y₀) (prodLiftZ a b c Z₀)) : ℝ) /
        2 ^ (a + b + c) ≤
      4 / 9 := by
  rw [density_exactlyOne_prodLift_eq hX₀ hY₀ hZ₀]
  have hle_nat : #X₀ ≤ 2 ^ a := by
    simpa only [Fintype.card_finset, Fintype.card_fin] using Finset.card_le_univ X₀
  have hle_real : (#X₀ : ℝ) ≤ 2 ^ a := by exact_mod_cast hle_nat
  have h2 : (0 : ℝ) < 2 ^ a := by positivity
  rw [hX₀] at hle_real
  have hρ1 : ρ ≤ 1 := by nlinarith
  exact three_mul_one_sub_sq_le_four_ninths hρ1

/-! ### Conjectures and open component-wise questions -/

/-- Equal-density conjecture in dimension `n`: for any three upward-closed set systems `X`, `Y`,
`Z` in $Q_n$ of common density `ρ`, the density of `exactlyOne X Y Z` is at most
`3 * ρ * (1 - ρ) ^ 2`. -/
def EqualDensityConjectureAt (n : ℕ) : Prop :=
  ∀ (X Y Z : Finset (Finset (Fin n))) (ρ : ℝ),
    IsUpperSet (X : Set (Finset (Fin n))) → IsUpperSet (Y : Set (Finset (Fin n))) →
    IsUpperSet (Z : Set (Finset (Fin n))) →
    (#X : ℝ) = ρ * 2 ^ n → (#Y : ℝ) = ρ * 2 ^ n → (#Z : ℝ) = ρ * 2 ^ n →
    (#(exactlyOne X Y Z) : ℝ) / 2 ^ n ≤ 3 * ρ * (1 - ρ) ^ 2

/-- Definitional unfolding of `EqualDensityConjectureAt`. -/
theorem equalDensityConjectureAt_def (n : ℕ) :
    EqualDensityConjectureAt n =
      ∀ (X Y Z : Finset (Finset (Fin n))) (ρ : ℝ),
        IsUpperSet (X : Set (Finset (Fin n))) → IsUpperSet (Y : Set (Finset (Fin n))) →
        IsUpperSet (Z : Set (Finset (Fin n))) →
        (#X : ℝ) = ρ * 2 ^ n → (#Y : ℝ) = ρ * 2 ^ n → (#Z : ℝ) = ρ * 2 ^ n →
        (#(exactlyOne X Y Z) : ℝ) / 2 ^ n ≤ 3 * ρ * (1 - ρ) ^ 2 := by
  rfl

/-- Logical equivalence unfolding `EqualDensityConjectureAt`. -/
theorem equalDensityConjectureAt_iff (n : ℕ) :
    EqualDensityConjectureAt n ↔
      ∀ (X Y Z : Finset (Finset (Fin n))) (ρ : ℝ),
        IsUpperSet (X : Set (Finset (Fin n))) → IsUpperSet (Y : Set (Finset (Fin n))) →
        IsUpperSet (Z : Set (Finset (Fin n))) →
        (#X : ℝ) = ρ * 2 ^ n → (#Y : ℝ) = ρ * 2 ^ n → (#Z : ℝ) = ρ * 2 ^ n →
        (#(exactlyOne X Y Z) : ℝ) / 2 ^ n ≤ 3 * ρ * (1 - ρ) ^ 2 := by
  rfl

/-- Equal-density conjecture across all dimensions `n : ℕ`. -/
def EqualDensityConjecture : Prop := ∀ n : ℕ, EqualDensityConjectureAt n

/-- Definitional unfolding of `EqualDensityConjecture`. -/
theorem equalDensityConjecture_def :
    EqualDensityConjecture = ∀ n : ℕ, EqualDensityConjectureAt n := by rfl

/-- Logical equivalence unfolding `EqualDensityConjecture`. -/
theorem equalDensityConjecture_iff :
    EqualDensityConjecture ↔ ∀ n : ℕ, EqualDensityConjectureAt n := by rfl

/-- Kahn's conjecture in dimension `n`: for any three upward-closed set systems `X`, `Y`, `Z` in
$Q_n$ of equal cardinality, the density of `exactlyOne X Y Z` is at most `4 / 9`. -/
def KahnConjectureAt (n : ℕ) : Prop :=
  ∀ X Y Z : Finset (Finset (Fin n)),
    IsUpperSet (X : Set (Finset (Fin n))) → IsUpperSet (Y : Set (Finset (Fin n))) →
    IsUpperSet (Z : Set (Finset (Fin n))) → #X = #Y → #Y = #Z →
    (#(exactlyOne X Y Z) : ℝ) / 2 ^ n ≤ 4 / 9

/-- Definitional unfolding of `KahnConjectureAt`. -/
theorem kahnConjectureAt_def (n : ℕ) :
    KahnConjectureAt n =
      ∀ X Y Z : Finset (Finset (Fin n)),
        IsUpperSet (X : Set (Finset (Fin n))) → IsUpperSet (Y : Set (Finset (Fin n))) →
        IsUpperSet (Z : Set (Finset (Fin n))) → #X = #Y → #Y = #Z →
        (#(exactlyOne X Y Z) : ℝ) / 2 ^ n ≤ 4 / 9 := by
  rfl

/-- Logical equivalence unfolding `KahnConjectureAt`. -/
theorem kahnConjectureAt_iff (n : ℕ) :
    KahnConjectureAt n ↔
      ∀ X Y Z : Finset (Finset (Fin n)),
        IsUpperSet (X : Set (Finset (Fin n))) → IsUpperSet (Y : Set (Finset (Fin n))) →
        IsUpperSet (Z : Set (Finset (Fin n))) → #X = #Y → #Y = #Z →
        (#(exactlyOne X Y Z) : ℝ) / 2 ^ n ≤ 4 / 9 := by
  rfl

/-- Kahn's conjecture across all dimensions `n : ℕ`. -/
def KahnConjecture : Prop := ∀ n : ℕ, KahnConjectureAt n

/-- Definitional unfolding of `KahnConjecture`. -/
theorem kahnConjecture_def : KahnConjecture = ∀ n : ℕ, KahnConjectureAt n := by rfl

/-- Logical equivalence unfolding `KahnConjecture`. -/
theorem kahnConjecture_iff : KahnConjecture ↔ ∀ n : ℕ, KahnConjectureAt n := by rfl

/-- In any fixed dimension `n`, `EqualDensityConjectureAt n` implies `KahnConjectureAt n`. -/
theorem kahnConjectureAt_of_equalDensityConjectureAt {n : ℕ}
    (h : EqualDensityConjectureAt n) :
    KahnConjectureAt n := by
  intro X Y Z hX hY hZ hXY hYZ
  have h2_pos : (0 : ℝ) < 2 ^ n := by positivity
  have h2_ne : (2 : ℝ) ^ n ≠ 0 := ne_of_gt h2_pos
  let ρ : ℝ := (#X : ℝ) / 2 ^ n
  have hX_card : (#X : ℝ) = ρ * 2 ^ n := by simp [ρ, div_mul_cancel₀ _ h2_ne]
  have hY_card : (#Y : ℝ) = ρ * 2 ^ n := by rw [← hXY, hX_card]
  have hZ_card : (#Z : ℝ) = ρ * 2 ^ n := by rw [← hYZ, ← hXY, hX_card]
  have hX_le_nat : #X ≤ 2 ^ n := by
    simpa only [Fintype.card_finset, Fintype.card_fin] using Finset.card_le_univ X
  have hX_le : (#X : ℝ) ≤ 2 ^ n := by exact_mod_cast hX_le_nat
  have hρ1 : ρ ≤ 1 := (div_le_one h2_pos).2 hX_le
  exact (h X Y Z ρ hX hY hZ hX_card hY_card hZ_card).trans
    (three_mul_one_sub_sq_le_four_ninths hρ1)

/-- `EqualDensityConjecture` implies `KahnConjecture`. -/
theorem kahnConjecture_of_equalDensityConjecture (h : EqualDensityConjecture) :
    KahnConjecture :=
  fun n => kahnConjectureAt_of_equalDensityConjectureAt (h n)

/-- Open question of Narayanan, Kahn, and Spirkl asking whether three equal-sized upward-closed set
systems in $Q_n$ can simultaneously satisfy $|X \cap Y^c \cap Z^c| / 2^n > 4 / 27$,
$|X^c \cap Y \cap Z^c| / 2^n > 4 / 27$, and $|X^c \cap Y^c \cap Z| / 2^n > 4 / 27$. -/
def NarayananKahnSpirklQuestion : Prop :=
  ∃ (n : ℕ) (X Y Z : Finset (Finset (Fin n))),
    IsUpperSet (X : Set (Finset (Fin n))) ∧ IsUpperSet (Y : Set (Finset (Fin n))) ∧
    IsUpperSet (Z : Set (Finset (Fin n))) ∧ #X = #Y ∧ #Y = #Z ∧
    4 / 27 < (#(X ∩ Yᶜ ∩ Zᶜ) : ℝ) / 2 ^ n ∧ 4 / 27 < (#(Xᶜ ∩ Y ∩ Zᶜ) : ℝ) / 2 ^ n ∧
    4 / 27 < (#(Xᶜ ∩ Yᶜ ∩ Z) : ℝ) / 2 ^ n

/-- Definitional unfolding of `NarayananKahnSpirklQuestion`. -/
theorem narayananKahnSpirklQuestion_def :
    NarayananKahnSpirklQuestion =
      ∃ (n : ℕ) (X Y Z : Finset (Finset (Fin n))),
        IsUpperSet (X : Set (Finset (Fin n))) ∧ IsUpperSet (Y : Set (Finset (Fin n))) ∧
        IsUpperSet (Z : Set (Finset (Fin n))) ∧ #X = #Y ∧ #Y = #Z ∧
        4 / 27 < (#(X ∩ Yᶜ ∩ Zᶜ) : ℝ) / 2 ^ n ∧ 4 / 27 < (#(Xᶜ ∩ Y ∩ Zᶜ) : ℝ) / 2 ^ n ∧
        4 / 27 < (#(Xᶜ ∩ Yᶜ ∩ Z) : ℝ) / 2 ^ n := by
  rfl

/-- Logical equivalence unfolding `NarayananKahnSpirklQuestion`. -/
theorem narayananKahnSpirklQuestion_iff :
    NarayananKahnSpirklQuestion ↔
      ∃ (n : ℕ) (X Y Z : Finset (Finset (Fin n))),
        IsUpperSet (X : Set (Finset (Fin n))) ∧ IsUpperSet (Y : Set (Finset (Fin n))) ∧
        IsUpperSet (Z : Set (Finset (Fin n))) ∧ #X = #Y ∧ #Y = #Z ∧
        4 / 27 < (#(X ∩ Yᶜ ∩ Zᶜ) : ℝ) / 2 ^ n ∧ 4 / 27 < (#(Xᶜ ∩ Y ∩ Zᶜ) : ℝ) / 2 ^ n ∧
        4 / 27 < (#(Xᶜ ∩ Yᶜ ∩ Z) : ℝ) / 2 ^ n := by
  rfl

/-- Strengthened open question asking whether each of the three solitary-membership components can
simultaneously have density strictly greater than `0.153 = 153 / 1000`. -/
def StrongComponentDensityQuestion : Prop :=
  ∃ (n : ℕ) (X Y Z : Finset (Finset (Fin n))),
    IsUpperSet (X : Set (Finset (Fin n))) ∧ IsUpperSet (Y : Set (Finset (Fin n))) ∧
    IsUpperSet (Z : Set (Finset (Fin n))) ∧ #X = #Y ∧ #Y = #Z ∧
    153 / 1000 < (#(X ∩ Yᶜ ∩ Zᶜ) : ℝ) / 2 ^ n ∧ 153 / 1000 < (#(Xᶜ ∩ Y ∩ Zᶜ) : ℝ) / 2 ^ n ∧
    153 / 1000 < (#(Xᶜ ∩ Yᶜ ∩ Z) : ℝ) / 2 ^ n

/-- Definitional unfolding of `StrongComponentDensityQuestion`. -/
theorem strongComponentDensityQuestion_def :
    StrongComponentDensityQuestion =
      ∃ (n : ℕ) (X Y Z : Finset (Finset (Fin n))),
        IsUpperSet (X : Set (Finset (Fin n))) ∧ IsUpperSet (Y : Set (Finset (Fin n))) ∧
        IsUpperSet (Z : Set (Finset (Fin n))) ∧ #X = #Y ∧ #Y = #Z ∧
        153 / 1000 < (#(X ∩ Yᶜ ∩ Zᶜ) : ℝ) / 2 ^ n ∧
        153 / 1000 < (#(Xᶜ ∩ Y ∩ Zᶜ) : ℝ) / 2 ^ n ∧
        153 / 1000 < (#(Xᶜ ∩ Yᶜ ∩ Z) : ℝ) / 2 ^ n := by
  rfl

/-- Logical equivalence unfolding `StrongComponentDensityQuestion`. -/
theorem strongComponentDensityQuestion_iff :
    StrongComponentDensityQuestion ↔
      ∃ (n : ℕ) (X Y Z : Finset (Finset (Fin n))),
        IsUpperSet (X : Set (Finset (Fin n))) ∧ IsUpperSet (Y : Set (Finset (Fin n))) ∧
        IsUpperSet (Z : Set (Finset (Fin n))) ∧ #X = #Y ∧ #Y = #Z ∧
        153 / 1000 < (#(X ∩ Yᶜ ∩ Zᶜ) : ℝ) / 2 ^ n ∧
        153 / 1000 < (#(Xᶜ ∩ Y ∩ Zᶜ) : ℝ) / 2 ^ n ∧
        153 / 1000 < (#(Xᶜ ∩ Yᶜ ∩ Z) : ℝ) / 2 ^ n := by
  rfl

/-- An affirmative answer to `StrongComponentDensityQuestion` implies an affirmative answer to
`NarayananKahnSpirklQuestion` since `4 / 27 < 153 / 1000`. -/
theorem narayananKahnSpirklQuestion_of_strongComponentDensityQuestion
    (h : StrongComponentDensityQuestion) :
    NarayananKahnSpirklQuestion := by
  rcases h with ⟨n, X, Y, Z, hX, hY, hZ, hXY, hYZ, h1, h2, h3⟩
  refine ⟨n, X, Y, Z, hX, hY, hZ, hXY, hYZ, ?_, ?_, ?_⟩ <;> linarith

/-- An affirmative answer to `NarayananKahnSpirklQuestion` refutes `KahnConjecture`. -/
theorem not_kahnConjecture_of_narayananKahnSpirklQuestion
    (h : NarayananKahnSpirklQuestion) :
    ¬ KahnConjecture := by
  rcases h with ⟨n, X, Y, Z, hX, hY, hZ, hXY, hYZ, h1, h2, h3⟩
  intro hKahn
  have hle := hKahn n X Y Z hX hY hZ hXY hYZ
  rw [card_exactlyOne, Nat.cast_add, Nat.cast_add, add_div, add_div] at hle
  linarith

/-! ### Explicit $Q_5$ refutation of the equal-density conjecture -/

/-- Principal filter of subsets of `Fin 5` containing element `0` (representing `1 ∈ [5]`). -/
def section2X : Finset (Finset (Fin 5)) :=
  Finset.univ.filter fun A => (0 : Fin 5) ∈ A

/-- Principal filter of subsets of `Fin 5` containing element `1` (representing `2 ∈ [5]`). -/
def section2Y : Finset (Finset (Fin 5)) :=
  Finset.univ.filter fun A => (1 : Fin 5) ∈ A

/-- Uniform Hamming layer of subsets of `Fin 5` with at least `3` elements. -/
def section2W : Finset (Finset (Fin 5)) :=
  Finset.univ.filter fun A => 3 ≤ #A

/-- Modified set system in $Q_5$ obtained from `section2W` by inserting `{2, 3}` and `{2, 4}` and
removing `{0, 3, 4}` and `{1, 3, 4}` (corresponding to `{3, 4}`, `{3, 5}` and `{1, 4, 5}`,
`{2, 4, 5}` on `{1, 2, 3, 4, 5}`). -/
def section2Z : Finset (Finset (Fin 5)) :=
  (section2W ∪ {{2, 3}, {2, 4}}) \ {{0, 3, 4}, {1, 3, 4}}

/-- Definitional unfolding of `section2X`. -/
theorem section2X_def : section2X = Finset.univ.filter fun A => (0 : Fin 5) ∈ A := by rfl

/-- Definitional unfolding of `section2Y`. -/
theorem section2Y_def : section2Y = Finset.univ.filter fun A => (1 : Fin 5) ∈ A := by rfl

/-- Definitional unfolding of `section2W`. -/
theorem section2W_def : section2W = Finset.univ.filter fun A => 3 ≤ #A := by rfl

/-- Definitional unfolding of `section2Z`. -/
theorem section2Z_def :
    section2Z = (section2W ∪ {{2, 3}, {2, 4}}) \ {{0, 3, 4}, {1, 3, 4}} := by
  rfl

/-- Membership characterization for `section2X`. -/
@[simp, grind =]
theorem mem_section2X {A : Finset (Fin 5)} : A ∈ section2X ↔ (0 : Fin 5) ∈ A := by
  simp [section2X]

/-- Membership characterization for `section2Y`. -/
@[simp, grind =]
theorem mem_section2Y {A : Finset (Fin 5)} : A ∈ section2Y ↔ (1 : Fin 5) ∈ A := by
  simp [section2Y]

/-- Membership characterization for `section2W`. -/
@[simp, grind =]
theorem mem_section2W {A : Finset (Fin 5)} : A ∈ section2W ↔ 3 ≤ #A := by
  simp [section2W]

/-- Membership characterization for `section2Z`. -/
@[simp, grind =]
theorem mem_section2Z {A : Finset (Fin 5)} :
    A ∈ section2Z ↔
      (3 ≤ #A ∨ A = {2, 3} ∨ A = {2, 4}) ∧ A ≠ {0, 3, 4} ∧ A ≠ {1, 3, 4} := by
  simp only [section2Z, Finset.mem_sdiff, Finset.mem_union, mem_section2W, Finset.mem_insert,
    Finset.mem_singleton]
  tauto

/-- `section2X` is upward closed in $Q_5$. -/
theorem isUpperSet_section2X : IsUpperSet (section2X : Set (Finset (Fin 5))) := by
  intro A B hAB hA
  simp only [Finset.mem_coe, mem_section2X] at hA ⊢
  exact hAB hA

/-- `section2Y` is upward closed in $Q_5$. -/
theorem isUpperSet_section2Y : IsUpperSet (section2Y : Set (Finset (Fin 5))) := by
  intro A B hAB hA
  simp only [Finset.mem_coe, mem_section2Y] at hA ⊢
  exact hAB hA

/-- `section2W` is upward closed in $Q_5$. -/
theorem isUpperSet_section2W : IsUpperSet (section2W : Set (Finset (Fin 5))) := by
  intro A B hAB hA
  simp only [Finset.mem_coe, mem_section2W] at hA ⊢
  exact hA.trans (Finset.card_le_card hAB)

/-- `section2Z` is upward closed in $Q_5$. -/
theorem isUpperSet_section2Z : IsUpperSet (section2Z : Set (Finset (Fin 5))) := by
  intro A B hAB hA
  simp only [Finset.mem_coe, mem_section2Z] at hA ⊢
  rcases hA with ⟨hA_in, hA_ne0, hA_ne1⟩
  refine ⟨?_, ?_, ?_⟩
  · rcases hA_in with hcard | rfl | rfl
    · exact Or.inl (hcard.trans (Finset.card_le_card hAB))
    · by_cases hEq : ({2, 3} : Finset (Fin 5)) = B
      · exact Or.inr (Or.inl hEq.symm)
      · have hss : ({2, 3} : Finset (Fin 5)) ⊂ B := ssubset_of_subset_of_ne hAB hEq
        have hlt := Finset.card_lt_card hss
        have hc2 : #({2, 3} : Finset (Fin 5)) = 2 := by decide
        exact Or.inl (by omega)
    · by_cases hEq : ({2, 4} : Finset (Fin 5)) = B
      · exact Or.inr (Or.inr hEq.symm)
      · have hss : ({2, 4} : Finset (Fin 5)) ⊂ B := ssubset_of_subset_of_ne hAB hEq
        have hlt := Finset.card_lt_card hss
        have hc2 : #({2, 4} : Finset (Fin 5)) = 2 := by decide
        exact Or.inl (by omega)
  · rintro rfl
    rcases hA_in with hcard | rfl | rfl
    · have hc3 : #({0, 3, 4} : Finset (Fin 5)) = 3 := by decide
      exact hA_ne0 (Finset.eq_of_subset_of_card_le hAB (by omega))
    · have hmem : (2 : Fin 5) ∈ ({0, 3, 4} : Finset (Fin 5)) := hAB (by simp)
      revert hmem; decide
    · have hmem : (2 : Fin 5) ∈ ({0, 3, 4} : Finset (Fin 5)) := hAB (by simp)
      revert hmem; decide
  · rintro rfl
    rcases hA_in with hcard | rfl | rfl
    · have hc3 : #({1, 3, 4} : Finset (Fin 5)) = 3 := by decide
      exact hA_ne1 (Finset.eq_of_subset_of_card_le hAB (by omega))
    · have hmem : (2 : Fin 5) ∈ ({1, 3, 4} : Finset (Fin 5)) := hAB (by simp)
      revert hmem; decide
    · have hmem : (2 : Fin 5) ∈ ({1, 3, 4} : Finset (Fin 5)) := hAB (by simp)
      revert hmem; decide

/-- `section2X` has cardinality `16` (density `1 / 2` in $Q_5$). -/
@[simp]
theorem card_section2X : #section2X = 16 := by decide

/-- `section2Y` has cardinality `16` (density `1 / 2` in $Q_5$). -/
@[simp]
theorem card_section2Y : #section2Y = 16 := by decide

/-- `section2W` has cardinality `16` (density `1 / 2` in $Q_5$). -/
@[simp]
theorem card_section2W : #section2W = 16 := by decide

/-- `section2Z` has cardinality `16` (density `1 / 2` in $Q_5$). -/
@[simp]
theorem card_section2Z : #section2Z = 16 := by decide

/-- In $Q_5$, `#(section2X ∩ section2Yᶜ ∩ section2Wᶜ) = 4`. -/
theorem card_section2X_inter_compl_Y_inter_compl_W :
    #(section2X ∩ section2Yᶜ ∩ section2Wᶜ) = 4 := by
  decide

/-- In $Q_5$, `#(section2Xᶜ ∩ section2Y ∩ section2Wᶜ) = 4`. -/
theorem card_compl_section2X_inter_Y_inter_compl_W :
    #(section2Xᶜ ∩ section2Y ∩ section2Wᶜ) = 4 := by
  decide

/-- The unique subset in `(section2W \ section2X) \ section2Y` is `{2, 3, 4}` (corresponding to
`{3, 4, 5}` on `[5]`). -/
theorem section2W_sdiff_X_sdiff_Y :
    (section2W \ section2X) \ section2Y = {{2, 3, 4}} := by
  ext A
  simp only [Finset.mem_sdiff, mem_section2W, mem_section2X, mem_section2Y, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hcard, h0⟩, h1⟩
    have hsub : A ⊆ ({2, 3, 4} : Finset (Fin 5)) := by
      intro x hx
      fin_cases x
      · exact False.elim (h0 hx)
      · exact False.elim (h1 hx)
      · simp
      · simp
      · simp
    have hc3 : #({2, 3, 4} : Finset (Fin 5)) = 3 := by decide
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  · rintro rfl
    decide

/-- Cardinality of the first solitary component `section2X ∩ section2Yᶜ ∩ section2Zᶜ` is `5`. -/
theorem card_section2X_only :
    #(section2X ∩ section2Yᶜ ∩ section2Zᶜ) = 5 := by
  decide

/-- Cardinality of the second solitary component `section2Xᶜ ∩ section2Y ∩ section2Zᶜ` is `5`. -/
theorem card_section2Y_only :
    #(section2Xᶜ ∩ section2Y ∩ section2Zᶜ) = 5 := by
  decide

/-- Cardinality of the third solitary component `section2Xᶜ ∩ section2Yᶜ ∩ section2Z` is `3`. -/
theorem card_section2Z_only :
    #(section2Xᶜ ∩ section2Yᶜ ∩ section2Z) = 3 := by
  decide

/-- Total cardinality of `exactlyOne section2X section2Y section2Z` in $Q_5$ is `13`. -/
theorem card_exactlyOne_section2 :
    #(exactlyOne section2X section2Y section2Z) = 13 := by
  rw [card_exactlyOne, card_section2X_only, card_section2Y_only, card_section2Z_only]

/-- Refutation of `EqualDensityConjectureAt 5`: the equal-density upward-closed triple
`(section2X, section2Y, section2Z)` in $Q_5$ achieves density `13 / 32 > 3 / 8`. -/
theorem not_equalDensityConjectureAt_five : ¬ EqualDensityConjectureAt 5 := by
  intro h
  have hle := h section2X section2Y section2Z (1 / 2)
    isUpperSet_section2X isUpperSet_section2Y isUpperSet_section2Z
    (by rw [card_section2X]; norm_num)
    (by rw [card_section2Y]; norm_num)
    (by rw [card_section2Z]; norm_num)
  rw [card_exactlyOne_section2] at hle
  norm_num at hle

/-- Refutation of `EqualDensityConjecture`. -/
theorem not_equalDensityConjecture : ¬ EqualDensityConjecture :=
  fun h => not_equalDensityConjectureAt_five (h 5)

/-- Numerical disproof of the clerical identity `(4 / 9) * 2 ^ 5 = 12`: in fact
`(4 / 9) * 2 ^ 5 = 128 / 9 ≠ 12`. -/
theorem four_ninths_mul_two_pow_five_ne_twelve :
    (4 : ℝ) / 9 * 2 ^ 5 ≠ 12 := by
  norm_num

/-- Counterexample showing that `(section2X, section2Y, section2Z)` satisfies all standing
hypotheses of the $Q_5$ construction yet has `#(exactlyOne section2X section2Y section2Z) = 13 <
(4 / 9) * 2 ^ 5 = 128 / 9`. -/
theorem section2_card_exactlyOne_lt_four_ninths_two_pow :
    (#(exactlyOne section2X section2Y section2Z) : ℝ) < 4 / 9 * 2 ^ 5 := by
  rw [card_exactlyOne_section2]
  norm_num

/-- Exact evaluation of the equal-density threshold `3 * ρ * (1 - ρ) ^ 2 * 2 ^ 5` at `ρ = 1 / 2`,
giving `(3 / 8) * 32 = 12`. -/
theorem three_eighths_mul_two_pow_five_eq_twelve :
    (3 : ℝ) * (1 / 2) * (1 - 1 / 2) ^ 2 * 2 ^ 5 = 12 := by
  norm_num

/-- Sharp repaired comparison for the $Q_5$ construction:
`#(exactlyOne section2X section2Y section2Z) = 13` strictly exceeds the `ρ = 1 / 2` equal-density
threshold `3 * (1 / 2) * (1 - 1 / 2) ^ 2 * 2 ^ 5 = 12`. -/
theorem section2_card_exactlyOne_gt_equal_bound :
    (3 : ℝ) * (1 / 2) * (1 - 1 / 2) ^ 2 * 2 ^ 5 <
      (#(exactlyOne section2X section2Y section2Z) : ℝ) := by
  rw [card_exactlyOne_section2]
  norm_num

end Papers.arxiv_2502_14857
