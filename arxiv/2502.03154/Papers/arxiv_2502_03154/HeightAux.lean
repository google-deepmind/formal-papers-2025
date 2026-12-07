module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Kristensen, Mathias Løkkegaard
   Laursen, "Infinite products with algebraic numbers", arXiv:2502.03154,
   https://arxiv.org/abs/2502.03154v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.NumberTheory.Height.House

import PaperLib.NumberTheory.Height.PolyEval
import PaperLib.NumberTheory.Height.Resultant
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.FiniteOrder

/-!
# Auxiliary Results on Heights, Houses, Mahler Measures, and Liouville Bounds

Auxiliary arithmetic estimates for *Infinite products with algebraic numbers* by Simon Kristensen
and Mathias Løkkegaard Laursen (`arXiv:2502.03154v1`), verified under standard Lean axioms. This
module relates the absolute multiplicative Weil height, the house, and the Mahler measure of
algebraic numbers and algebraic integers in `ℂ`, establishes finite sum and product height bounds,
and proves the Liouville–Mignotte separation inequality.

## Main declarations

- `Papers.arxiv_2502_03154.absMulHeight₁_eq_mahlerMeasure_rpow`: `H(α) = M(α) ^ (1 / d)` for an
  algebraic complex number `α` of degree `d`.
- `Papers.arxiv_2502_03154.absMulHeight₁_le_house_of_isIntegral`,
  `Papers.arxiv_2502_03154.house_le_mahlerMeasure_of_isIntegral`,
  `Papers.arxiv_2502_03154.absMulHeight₁_le_house_and_house_le_mahlerMeasure`,
  `Papers.arxiv_2502_03154.absMulHeight₁_natCast_eq`,
  `Papers.arxiv_2502_03154.absMulHeight₁_eq_house_and_mahlerMeasure_natCast`: comparison
  `H(α) ≤ ⌈α⌉ ≤ M(α)` for nonzero algebraic integers and sharpness on positive integers.
- `Papers.arxiv_2502_03154.absMulHeight₁_one_div`,
  `Papers.arxiv_2502_03154.absMulHeight₁_div_le`: reciprocal invariance `H(1 / α) = H(α)` and
  quotient submultiplicativity `H(α / β) ≤ H(α) H(β)`.
- `Papers.arxiv_2502_03154.absMulHeight₁_sum_Icc_le`,
  `Papers.arxiv_2502_03154.absMulHeight₁_prod_Icc_le`: finite sum and product bounds for
  `NumberField.absMulHeight₁` over `Finset.Icc 1 n`.
- `Papers.arxiv_2502_03154.norm_sub_ge_two_mul_absMulHeight₁_rpow`,
  `Papers.arxiv_2502_03154.norm_ge_two_mul_absMulHeight₁_rpow`: Liouville–Mignotte separation
  bound `‖α - β‖ ≥ (2 H(α) H(β)) ^ (-deg(α) deg(β))` for non-conjugate algebraic numbers and its
  specialization at `β = 0`.

## Source correspondence

- `main.tex` (`arXiv:2502.03154v1`, Section 2):
  - Theorem 3 (`thm:height_measure`): `absMulHeight₁_eq_mahlerMeasure_rpow`.
  - Lemma 4 (`lem:height_house_measure`): `absMulHeight₁_le_house_and_house_le_mahlerMeasure`,
    `absMulHeight₁_le_house_of_isIntegral`, `house_le_mahlerMeasure_of_isIntegral`,
    `absMulHeight₁_natCast_eq`, `absMulHeight₁_eq_house_and_mahlerMeasure_natCast`.
  - Lemma 5 (`lem:reciprocal`): `absMulHeight₁_one_div`, `absMulHeight₁_div_le`.
  - Lemma 6 (`lem:elementary`): `absMulHeight₁_sum_Icc_le`, `absMulHeight₁_prod_Icc_le`.
  - Lemma 7 (`lem:liouville`): `norm_sub_ge_two_mul_absMulHeight₁_rpow`,
    `norm_ge_two_mul_absMulHeight₁_rpow`.

## Formalization notes

- In Lemma 4 (`lem:height_house_measure`, `main.tex:218–222`), `H(α) ≤ ⌈α⌉` requires `α ≠ 0`; see
  `Papers.arxiv_2502_03154.not_absMulHeight₁_le_house_zero` in `Counterexamples.lean` and
  `Papers/arxiv_2502_03154/README.md`.
-/

public section

namespace Papers.arxiv_2502_03154

open NumberField Polynomial

/-! ### Heights, houses, and Mahler measures -/

/-- **Theorem 3**: For an algebraic complex number `α` of degree `d`
over `ℚ`, the absolute multiplicative Weil height satisfies `H(α) = M(α) ^ (1 / d)`. -/
theorem absMulHeight₁_eq_mahlerMeasure_rpow {α : ℂ} (hα : IsAlgebraic ℚ α) :
    absMulHeight₁ α = TauCeti.mahlerMeasure α ^ (1 / ((minpoly ℚ α).natDegree : ℝ)) := by
  have hd : (minpoly ℚ α).natDegree ≠ 0 := (minpoly.natDegree_pos hα.isIntegral).ne'
  have hH : 0 ≤ absMulHeight₁ α := zero_le_one.trans (one_le_absMulHeight₁ α)
  rw [TauCeti.mahlerMeasure_eq_absMulHeight₁_pow, one_div, Real.pow_rpow_inv_natCast hH hd]

/-- A nonzero complex algebraic integer has absolute multiplicative Weil height at most its
house. -/
theorem absMulHeight₁_le_house_of_isIntegral {α : ℂ} (hα : IsIntegral ℤ α) (hne : α ≠ 0) :
    absMulHeight₁ α ≤ TauCeti.house α := by
  have hαQ : IsIntegral ℚ α := hα.tower_top (A := ℚ)
  have hd : (minpoly ℚ α).natDegree ≠ 0 := (minpoly.natDegree_pos hαQ).ne'
  have hlc : (TauCeti.primitiveMinpoly α).leadingCoeff = 1 := by
    rw [TauCeti.primitiveMinpoly_eq_minpoly_int hα]
    exact (minpoly.monic hα).leadingCoeff
  have hhouse1 : 1 ≤ TauCeti.house α := TauCeti.one_le_house hα hne
  have hpow : absMulHeight₁ α ^ (minpoly ℚ α).natDegree ≤
      TauCeti.house α ^ (minpoly ℚ α).natDegree := by
    rw [← TauCeti.mahlerMeasure_eq_absMulHeight₁_pow]
    calc TauCeti.mahlerMeasure α
        ≤ (TauCeti.primitiveMinpoly α).leadingCoeff *
            max 1 (TauCeti.house α) ^ (minpoly ℚ α).natDegree :=
          TauCeti.mahlerMeasure_le_leadingCoeff_mul_max_one_house_pow α
      _ = TauCeti.house α ^ (minpoly ℚ α).natDegree := by
          rw [hlc, Int.cast_one, one_mul, max_eq_right hhouse1]
  exact le_of_pow_le_pow_left₀ hd (zero_le_one.trans hhouse1) hpow

/-- The house of a complex algebraic integer is at most its Mahler measure, since its primitive
minimal polynomial over `ℤ` is monic. -/
theorem house_le_mahlerMeasure_of_isIntegral {α : ℂ} (hα : IsIntegral ℤ α) :
    TauCeti.house α ≤ TauCeti.mahlerMeasure α := by
  have hlc : (TauCeti.primitiveMinpoly α).leadingCoeff = 1 := by
    rw [TauCeti.primitiveMinpoly_eq_minpoly_int hα]
    exact (minpoly.monic hα).leadingCoeff
  refine (TauCeti.house_le_iff (zero_le_one.trans (TauCeti.one_le_mahlerMeasure α))).2 fun z hz ↦ ?_
  have hz' : z ∈ (minpoly ℚ α).aroots ℂ := mem_aroots'.2 (mem_rootSet'.1 hz)
  rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod, hlc, Int.cast_one, one_mul]
  exact (le_max_right 1 ‖z‖).trans
    (Multiset.mem_le_prod_of_one_le (fun w : ℂ ↦ le_max_left 1 ‖w‖) hz')

/-- For a nonzero complex algebraic integer `α`, the absolute multiplicative Weil height, house,
and Mahler measure satisfy `H(α) ≤ ⌈α⌉ ≤ M(α)`. -/
theorem absMulHeight₁_le_house_and_house_le_mahlerMeasure {α : ℂ} (hα : IsIntegral ℤ α)
    (hne : α ≠ 0) :
    absMulHeight₁ α ≤ TauCeti.house α ∧ TauCeti.house α ≤ TauCeti.mahlerMeasure α :=
  ⟨absMulHeight₁_le_house_of_isIntegral hα hne, house_le_mahlerMeasure_of_isIntegral hα⟩

/-- A positive natural number cast to `ℂ` has absolute multiplicative Weil height equal to
itself. -/
theorem absMulHeight₁_natCast_eq (b : ℕ) (hb : 0 < b) :
    absMulHeight₁ (b : ℂ) = b := by
  have : NeZero b := ⟨hb.ne'⟩
  exact absMulHeight₁_natCast b

/-- Sharpness of `H(α) ≤ ⌈α⌉ ≤ M(α)` on nonzero algebraic integers: every natural number `m ≥ 1`
is a nonzero algebraic integer in `ℂ` attaining equality in both bounds simultaneously. -/
theorem absMulHeight₁_eq_house_and_mahlerMeasure_natCast (m : ℕ) (hm : 1 ≤ m) :
    IsIntegral ℤ (m : ℂ) ∧ (m : ℂ) ≠ 0 ∧
      absMulHeight₁ (m : ℂ) = TauCeti.house (m : ℂ) ∧
      TauCeti.house (m : ℂ) = TauCeti.mahlerMeasure (m : ℂ) := by
  refine ⟨⟨X - C (m : ℤ), monic_X_sub_C _, by simp⟩,
    Nat.cast_ne_zero.mpr (by omega), ?_, ?_⟩
  · rw [absMulHeight₁_natCast_eq m hm, TauCeti.house_natCast]
  · rw [TauCeti.house_natCast, show (m : ℂ) = ((m : ℚ) : ℂ) by simp, TauCeti.mahlerMeasure_ratCast]
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    simp [max_eq_left hmR]

/-- Reciprocal invariance of the absolute multiplicative Weil height on `ℂ`: `H(1 / α) = H(α)`. -/
theorem absMulHeight₁_one_div (α : ℂ) :
    absMulHeight₁ (1 / α) = absMulHeight₁ α := by
  rw [one_div, absMulHeight₁_inv]

/-- Quotient bound `H(α / β) ≤ H(α) * H(β)` for algebraic complex numbers `α` and `β`. -/
theorem absMulHeight₁_div_le {α β : ℂ} (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β) :
    absMulHeight₁ (α / β) ≤ absMulHeight₁ α * absMulHeight₁ β := by
  rw [div_eq_mul_inv, ← absMulHeight₁_inv β]
  exact absMulHeight₁_mul_le hα hβ.inv

private lemma isAlgebraic_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℂ}
    (hf : ∀ i ∈ s, IsAlgebraic ℚ (f i)) : IsAlgebraic ℚ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isAlgebraic_zero (R := ℚ) (A := ℂ)
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma absMulHeight₁_finsetSum_le_two_pow {ι : Type*} (s : Finset ι) {β : ι → ℂ}
    (hβ : ∀ i ∈ s, IsAlgebraic ℚ (β i)) :
    absMulHeight₁ (∑ i ∈ s, β i) ≤ (2 : ℝ) ^ s.card * ∏ i ∈ s, absMulHeight₁ (β i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha : IsAlgebraic ℚ (β a) := hβ a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, IsAlgebraic ℚ (β i) := fun i hi ↦ hβ i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hat, Finset.card_insert_of_notMem hat, Finset.prod_insert hat, pow_succ']
    calc absMulHeight₁ (β a + ∑ i ∈ t, β i)
        ≤ 2 * absMulHeight₁ (β a) * absMulHeight₁ (∑ i ∈ t, β i) :=
          absMulHeight₁_add_le ha (isAlgebraic_finsetSum t ht)
      _ ≤ 2 * absMulHeight₁ (β a) * ((2 : ℝ) ^ t.card * ∏ i ∈ t, absMulHeight₁ (β i)) :=
          mul_le_mul_of_nonneg_left (ih ht)
            (mul_nonneg zero_le_two (zero_le_one.trans (one_le_absMulHeight₁ (β a))))
      _ = 2 * (2 : ℝ) ^ t.card * (absMulHeight₁ (β a) * ∏ i ∈ t, absMulHeight₁ (β i)) := by ring

private lemma isAlgebraic_finsetProd {ι : Type*} (s : Finset ι) {f : ι → ℂ}
    (hf : ∀ i ∈ s, IsAlgebraic ℚ (f i)) : IsAlgebraic ℚ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isAlgebraic_one (R := ℚ) (A := ℂ)
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma absMulHeight₁_finsetProd_le {ι : Type*} (s : Finset ι) {β : ι → ℂ}
    (hβ : ∀ i ∈ s, IsAlgebraic ℚ (β i)) :
    absMulHeight₁ (∏ i ∈ s, β i) ≤ ∏ i ∈ s, absMulHeight₁ (β i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha : IsAlgebraic ℚ (β a) := hβ a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, IsAlgebraic ℚ (β i) := fun i hi ↦ hβ i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact (absMulHeight₁_mul_le ha (isAlgebraic_finsetProd t ht)).trans
      (mul_le_mul_of_nonneg_left (ih ht) (zero_le_one.trans (one_le_absMulHeight₁ (β a))))

/-- Upper bound `H(∑_{i=1}^n β_i) ≤ 2^n ∏_{i=1}^n H(β_i)` on the absolute multiplicative Weil
height of a finite sum of algebraic complex numbers. -/
theorem absMulHeight₁_sum_Icc_le (n : ℕ) {β : ℕ → ℂ}
    (hβ : ∀ i ∈ Finset.Icc 1 n, IsAlgebraic ℚ (β i)) :
    absMulHeight₁ (∑ i ∈ Finset.Icc 1 n, β i) ≤
      (2 : ℝ) ^ n * ∏ i ∈ Finset.Icc 1 n, absMulHeight₁ (β i) := by
  simpa [Nat.card_Icc] using absMulHeight₁_finsetSum_le_two_pow (Finset.Icc 1 n) hβ

/-- Upper bound `H(∏_{i=1}^n β_i) ≤ ∏_{i=1}^n H(β_i)` on the absolute multiplicative Weil height
of a finite product of algebraic complex numbers. -/
theorem absMulHeight₁_prod_Icc_le (n : ℕ) {β : ℕ → ℂ}
    (hβ : ∀ i ∈ Finset.Icc 1 n, IsAlgebraic ℚ (β i)) :
    absMulHeight₁ (∏ i ∈ Finset.Icc 1 n, β i) ≤
      ∏ i ∈ Finset.Icc 1 n, absMulHeight₁ (β i) :=
  absMulHeight₁_finsetProd_le (Finset.Icc 1 n) hβ

/-! ### Liouville–Mignotte separation bounds -/

/-- **Liouville–Mignotte inequality**: for non-conjugate algebraic complex numbers `α` and `β`,
`‖α - β‖ ≥ (2 H(α) H(β)) ^ (-deg(α) deg(β))`. -/
theorem norm_sub_ge_two_mul_absMulHeight₁_rpow {α β : ℂ} (hα : IsAlgebraic ℚ α)
    (hβ : IsAlgebraic ℚ β) (hmin : minpoly ℚ α ≠ minpoly ℚ β) :
    (2 * absMulHeight₁ α * absMulHeight₁ β) ^
      (-(((minpoly ℚ α).natDegree * (minpoly ℚ β).natDegree : ℕ) : ℝ)) ≤ ‖α - β‖ := by
  set d := (minpoly ℚ α).natDegree * (minpoly ℚ β).natDegree
  have hHα : 0 < absMulHeight₁ α := zero_lt_one.trans_le (one_le_absMulHeight₁ α)
  have hHβ : 0 < absMulHeight₁ β := zero_lt_one.trans_le (one_le_absMulHeight₁ β)
  have hbase : 0 ≤ 2 * absMulHeight₁ α * absMulHeight₁ β := by positivity
  have htwo : ((2 : ℝ) ^ d)⁻¹ ≤ ((2 : ℝ) ^ (d - 1))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (Nat.sub_le d 1))
  have hmax : 1 ≤ max 1 ‖α‖ * max 1 ‖β‖ := by
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ max 1 ‖α‖ * max 1 ‖β‖ :=
        mul_le_mul (le_max_left 1 ‖α‖) (le_max_left 1 ‖β‖) zero_le_one
          (zero_le_one.trans (le_max_left 1 ‖α‖))
  rw [Real.rpow_neg hbase, Real.rpow_natCast, mul_assoc, mul_pow, mul_inv]
  calc ((2 : ℝ) ^ d)⁻¹ * ((absMulHeight₁ α * absMulHeight₁ β) ^ d)⁻¹
      ≤ ((2 : ℝ) ^ (d - 1))⁻¹ * ((absMulHeight₁ α * absMulHeight₁ β) ^ d)⁻¹ *
          (max 1 ‖α‖ * max 1 ‖β‖) := by
        calc ((2 : ℝ) ^ d)⁻¹ * ((absMulHeight₁ α * absMulHeight₁ β) ^ d)⁻¹
            ≤ ((2 : ℝ) ^ (d - 1))⁻¹ * ((absMulHeight₁ α * absMulHeight₁ β) ^ d)⁻¹ :=
              mul_le_mul_of_nonneg_right htwo (by positivity)
          _ ≤ _ := le_mul_of_one_le_right (by positivity) hmax
    _ = ((2 : ℝ) ^ (d - 1))⁻¹ * ((absMulHeight₁ α * absMulHeight₁ β) ^ d)⁻¹ *
          max 1 ‖α‖ * max 1 ‖β‖ := by ring
    _ ≤ ‖α - β‖ := TauCeti.norm_sub_ge_absMulHeight₁_of_minpoly_ne hα hβ hmin

/-- Lower bound `‖α‖ ≥ (2 H(α)) ^ (-deg(α))` for a nonzero algebraic complex number `α`, obtained
by specializing the Liouville–Mignotte inequality to `β = 0`. -/
theorem norm_ge_two_mul_absMulHeight₁_rpow {α : ℂ} (hα : IsAlgebraic ℚ α) (hne : α ≠ 0) :
    (2 * absMulHeight₁ α) ^ (-((minpoly ℚ α).natDegree : ℝ)) ≤ ‖α‖ := by
  have hmin : minpoly ℚ α ≠ minpoly ℚ (0 : ℂ) := by
    rw [minpoly.zero]
    intro h
    have haev := minpoly.aeval ℚ α
    rw [h, aeval_X] at haev
    exact hne haev
  have h := norm_sub_ge_two_mul_absMulHeight₁_rpow hα (isAlgebraic_zero (R := ℚ) (A := ℂ)) hmin
  simpa [minpoly.zero] using h

end Papers.arxiv_2502_03154
