/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongwook Kim, "Random Processes with
   Stationary Increments and Intrinsic Random Functions on the Real Line", arXiv:2501.15680,
   https://arxiv.org/abs/2501.15680, DOI: https://doi.org/10.1002/sta4.70128. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.VectorMeasure.Integral

import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Topology.Algebra.Polynomial

/-!
# Backward Differences and Allowable Signed Measures on the Real Line

This module develops the deterministic finite-difference and signed-measure foundations on `ℝ` for
Jongwook Kim, *Random Processes with Stationary Increments and Intrinsic Random Functions on the
Real Line* (`arXiv:2501.15680v2`, `arXiv:2501.15680`):

1. **Backward finite-difference operator (`backDiff`)**: the `d`-th order backward difference
   `Δ_ι^d f(t) = ∑_{k=0}^d (-1)^k (d.choose k) f(t - k ι)` on Banach- and `ℝ`-module-valued
   functions `f : ℝ → E`, its linearity, linear/continuous-linear map commutation, translation
   commutation, step recurrence, and polynomial degree reduction (`reducedMonomialPoly`,
   `polyBackDiff`, `backDiff_poly_eq_zero_of_degree_lt`, `backDiff_pow_self`).
2. **Compactly supported signed measures and vector-valued pairing**: compact support of real
   signed measures (`HasCompactSupportSignedMeasure`), equivalence with vanishing on measurable
   sets disjoint from a compact set, algebraic closure, vector-measure pairing (`signedIntegral`)
   against Banach-valued functions `f : ℝ → E`, commutation with continuous linear maps, and
   integrability of continuous and bounded measurable functions against compactly supported signed
   measures.
3. **Allowable signed measures (`IsAllowableMeasure`, `allowableMeasures`)**: compactly supported
   signed measures annihilating polynomials of degree strictly less than `d`, monomial
   characterization, `ℝ`-submodule structure (`allowableSubmodule`), strict filtration
   `Λ_{d+1} ⊂ Λ_d`, discrete signed measures (`discreteSignedMeasure`), translation invariance
   under `shiftSignedMeasure`, and the finite-difference allowable measure
   (`diffAllowableMeasure`).

## Main declarations

* `Papers.arxiv_2501_15680.backDiff`: `d`-th backward finite difference with step `ι`.
* `Papers.arxiv_2501_15680.reducedMonomialPoly`: degree-reduced polynomial matching
  `t ^ i - (t - ι) ^ i`.
* `Papers.arxiv_2501_15680.polyBackDiff`: first-order backward difference on `ℝ[X]`.
* `Papers.arxiv_2501_15680.backDiff_poly_eq_zero_of_degree_lt`: `Δ_ι^d` annihilates
  polynomials of degree strictly less than `d`.
* `Papers.arxiv_2501_15680.backDiff_pow_self`: `Δ_ι^d (t ↦ t ^ d) = d! * ι ^ d`.
* `Papers.arxiv_2501_15680.HasCompactSupportSignedMeasure`: real signed measures on `ℝ`
  whose variation vanishes outside a compact set.
* `Papers.arxiv_2501_15680.signedIntegral`: pairing `∫ᵛ x, f x ∂<•μ` of a signed
  measure `μ` with `f : ℝ → E`.
* `Papers.arxiv_2501_15680.HasCompactSupportSignedMeasure.integrable_of_continuous`:
  continuous Banach-valued functions are integrable against compactly supported signed measures.
* `Papers.arxiv_2501_15680.IsAllowableMeasure`,
  `Papers.arxiv_2501_15680.allowableMeasures`,
  `Papers.arxiv_2501_15680.allowableSubmodule`: allowable signed measures `Λ_d` of
  order `d`.
* `Papers.arxiv_2501_15680.discreteSignedMeasure`: finitely supported weighted sums of
  Dirac signed measures.
* `Papers.arxiv_2501_15680.shiftSignedMeasure`: translation pushforward `τ_h μ` of a
  signed measure by `h : ℝ`, with shift invariance `IsAllowableMeasure.shift`.
* `Papers.arxiv_2501_15680.diffAllowableMeasure`: discrete signed measure realizing
  `backDiff d ι`, proved allowable of order `d` (`isAllowableMeasure_diffAllowableMeasure`) and
  not of order `d + 1` for `ι ≠ 0` (`not_isAllowableMeasure_succ_diffAllowableMeasure`), witnessing
  `allowableMeasures_strictSubset_succ`.

## Source correspondence

* Definition 2.1 (deterministic difference operator `Δ_ι^d` and
  order `0, 1, 2` specializations): `backDiff`, `backDiff_zero`, `backDiff_one`, `backDiff_two`,
  `backDiff_two_eq_sub_sub`.
* Remark 3 (polynomial degree reduction by `Δ_ι`): `reducedMonomialPoly`,
  `eval_reducedMonomialPoly`, `degree_reducedMonomialPoly_le`, `backDiff_one_sum_pow`,
  `polyBackDiff`, `degree_polyBackDiff_lt`, `backDiff_poly_eq_zero_of_degree_lt`.
* Definition 2.2 and discrete example: `HasCompactSupportSignedMeasure`,
  `signedIntegral`, `IsAllowableMeasure`, `allowableMeasures`, `isAllowableMeasure_iff_monomial`,
  `allowableMeasures_subset_of_le`, `allowableMeasures_strictSubset_succ`, `discreteSignedMeasure`,
  `signedIntegral_discreteSignedMeasure`, `isAllowableMeasure_discreteSignedMeasure_iff`.
* Remark 4: `shiftSignedMeasure`,
  `signedIntegral_shiftSignedMeasure`, `IsAllowableMeasure.shift`,
  `isAllowableMeasure_shiftSignedMeasure_iff`.
* Lemma 1 (deterministic measure-operator correspondence and
  annihilation): `diffAllowableMeasure`, `signedIntegral_diffAllowableMeasure`,
  `isAllowableMeasure_diffAllowableMeasure`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2501_15680

open MeasureTheory Polynomial
open scoped ENNReal NNReal

/-! ### 1. Backward finite difference operator and polynomial annihilation -/

section BackDiff

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The `d`-th order backward finite difference `Δ_ι^d f(t)` of `f : ℝ → E` with step `ι` at `t`,
defined by `∑ k ∈ Finset.range (d + 1), ((-1) ^ k * d.choose k) • f (t - k * ι)`. -/
def backDiff (d : ℕ) (ι : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  ∑ k ∈ Finset.range (d + 1), ((-1 : ℝ) ^ k * (d.choose k : ℝ)) • f (t - (k : ℝ) * ι)

theorem backDiff_def (d : ℕ) (ι : ℝ) (f : ℝ → E) :
    backDiff d ι f = fun t ↦
      ∑ k ∈ Finset.range (d + 1), ((-1 : ℝ) ^ k * (d.choose k : ℝ)) • f (t - (k : ℝ) * ι) := rfl

@[grind =] theorem backDiff_apply (d : ℕ) (ι : ℝ) (f : ℝ → E) (t : ℝ) :
    backDiff d ι f t =
      ∑ k ∈ Finset.range (d + 1), ((-1 : ℝ) ^ k * (d.choose k : ℝ)) • f (t - (k : ℝ) * ι) := rfl

/-- At order `0`, the backward difference operator acts as the identity. -/
@[simp] theorem backDiff_zero (ι : ℝ) (f : ℝ → E) (t : ℝ) : backDiff 0 ι f t = f t := by
  simp [backDiff]

/-- At order `1`, `backDiff 1 ι f t = f t - f (t - ι)`. -/
theorem backDiff_one (ι : ℝ) (f : ℝ → E) (t : ℝ) : backDiff 1 ι f t = f t - f (t - ι) := by
  simp [backDiff, Finset.sum_range_succ, sub_eq_add_neg]

/-- At order `2`, `backDiff 2 ι f t = f t - 2 • f (t - ι) + f (t - 2 * ι)`. -/
theorem backDiff_two (ι : ℝ) (f : ℝ → E) (t : ℝ) :
    backDiff 2 ι f t = f t - (2 : ℝ) • f (t - ι) + f (t - 2 * ι) := by
  rw [backDiff_apply]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  norm_num; abel

/-- Iterated first-difference form `(f t - f (t - ι)) - (f (t - ι) - f (t - 2 * ι))` of the
second-order backward difference. -/
theorem backDiff_two_eq_sub_sub (ι : ℝ) (f : ℝ → E) (t : ℝ) :
    backDiff 2 ι f t = (f t - f (t - ι)) - (f (t - ι) - f (t - 2 * ι)) := by
  rw [backDiff_two, two_smul]; abel

private lemma sum_alternating_choose_eq_zero {d : ℕ} (hd : 1 ≤ d) :
    ∑ k ∈ Finset.range (d + 1), (-1 : ℝ) ^ k * (d.choose k : ℝ) = 0 := by
  have h := add_pow (-1 : ℝ) 1 d
  simp only [neg_add_cancel, zero_pow (by omega : d ≠ 0), one_pow, mul_one] at h
  exact h.symm

@[simp] theorem backDiff_zero_fun (d : ℕ) (ι : ℝ) (t : ℝ) :
    backDiff d ι (fun _ : ℝ ↦ (0 : E)) t = 0 := by simp [backDiff_apply]

/-- For `1 ≤ d`, the backward difference with zero step vanishes identically. -/
@[simp] theorem backDiff_zero_step {d : ℕ} (hd : 1 ≤ d) (f : ℝ → E) (t : ℝ) :
    backDiff d 0 f t = 0 := by
  simp only [backDiff_apply, mul_zero, sub_zero]
  rw [← Finset.sum_smul, sum_alternating_choose_eq_zero hd, zero_smul]

/-- For `1 ≤ d`, the `d`-th backward difference annihilates constant functions. -/
@[simp] theorem backDiff_const {d : ℕ} (hd : 1 ≤ d) (ι : ℝ) (c : E) (t : ℝ) :
    backDiff d ι (fun _ ↦ c) t = 0 := by
  rw [backDiff_apply, ← Finset.sum_smul, sum_alternating_choose_eq_zero hd, zero_smul]

/-- Pointwise additivity of `backDiff` in the function argument. -/
theorem backDiff_add (d : ℕ) (ι : ℝ) (f g : ℝ → E) (t : ℝ) :
    backDiff d ι (fun s ↦ f s + g s) t = backDiff d ι f t + backDiff d ι g t := by
  simp [backDiff_apply, smul_add, Finset.sum_add_distrib]

/-- Pointwise negation compatibility of `backDiff` in the function argument. -/
theorem backDiff_neg (d : ℕ) (ι : ℝ) (f : ℝ → E) (t : ℝ) :
    backDiff d ι (fun s ↦ -f s) t = -backDiff d ι f t := by
  simp [backDiff_apply, smul_neg, Finset.sum_neg_distrib]

/-- Pointwise subtraction compatibility of `backDiff` in the function argument. -/
theorem backDiff_sub (d : ℕ) (ι : ℝ) (f g : ℝ → E) (t : ℝ) :
    backDiff d ι (fun s ↦ f s - g s) t = backDiff d ι f t - backDiff d ι g t := by
  simp [backDiff_apply, smul_sub, Finset.sum_sub_distrib]

/-- Pointwise real scalar homogeneity of `backDiff` in the function argument. -/
theorem backDiff_smul (d : ℕ) (ι c : ℝ) (f : ℝ → E) (t : ℝ) :
    backDiff d ι (fun s ↦ c • f s) t = c • backDiff d ι f t := by
  rw [backDiff_apply, backDiff_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- Finite-sum linearity of `backDiff` in the function argument. -/
theorem backDiff_finsetSum {α : Type*} (d : ℕ) (ι : ℝ) (s : Finset α) (f : α → ℝ → E) (t : ℝ) :
    backDiff d ι (fun u ↦ ∑ i ∈ s, f i u) t = ∑ i ∈ s, backDiff d ι (f i) t := by
  simp_rw [backDiff_apply, Finset.smul_sum]; exact Finset.sum_comm

/-- Every `ℝ`-linear map commutes with `backDiff`. -/
theorem map_backDiff (L : E →ₗ[ℝ] F) (d : ℕ) (ι : ℝ) (f : ℝ → E) (t : ℝ) :
    L (backDiff d ι f t) = backDiff d ι (fun s ↦ L (f s)) t := by
  simp [backDiff_apply, map_sum, map_smul]

/-- Translation of the input argument commutes with `backDiff`. -/
theorem backDiff_comp_add_right (d : ℕ) (ι : ℝ) (f : ℝ → E) (h t : ℝ) :
    backDiff d ι (fun s ↦ f (s + h)) t = backDiff d ι f (t + h) := by
  simp only [backDiff_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sub_add_eq_add_sub]

/-- Step recurrence `Δ_ι^{d+1} f(t) = Δ_ι^d f(t) - Δ_ι^d f(t - ι)`. -/
theorem backDiff_succ (d : ℕ) (ι : ℝ) (f : ℝ → E) (t : ℝ) :
    backDiff (d + 1) ι f t = backDiff d ι f t - backDiff d ι f (t - ι) := by
  rw [backDiff_apply, Finset.sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_smul, Nat.cast_zero,
    zero_mul, sub_zero]
  have hsplit :
      ∑ k ∈ Finset.range (d + 1),
          ((-1 : ℝ) ^ (k + 1) * ((d + 1).choose (k + 1) : ℝ)) • f (t - ((k + 1 : ℕ) : ℝ) * ι) =
        (∑ k ∈ Finset.range (d + 1),
          ((-1 : ℝ) ^ (k + 1) * (d.choose (k + 1) : ℝ)) • f (t - ((k + 1 : ℕ) : ℝ) * ι)) -
        backDiff d ι f (t - ι) := by
    rw [backDiff_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, mul_add, add_smul]
    have harg : t - ((k + 1 : ℕ) : ℝ) * ι = t - ι - (k : ℝ) * ι := by push_cast; ring
    have hsign : (-1 : ℝ) ^ (k + 1) * (d.choose k : ℝ) = -((-1 : ℝ) ^ k * (d.choose k : ℝ)) := by
      rw [pow_succ]; ring
    rw [harg, hsign, neg_smul]; abel
  have hfirst :
      (∑ k ∈ Finset.range (d + 1),
          ((-1 : ℝ) ^ (k + 1) * (d.choose (k + 1) : ℝ)) • f (t - ((k + 1 : ℕ) : ℝ) * ι)) + f t =
        backDiff d ι f t := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_smul, add_zero,
      backDiff_apply, Finset.sum_range_succ']
    simp
  rw [hsplit, ← hfirst]; abel

/-- Outer composition form `Δ_ι^{d+1} f(t) = Δ_ι^1 (Δ_ι^d f)(t)` of the step recurrence. -/
theorem backDiff_succ_eq_backDiff_one_comp (d : ℕ) (ι : ℝ) (f : ℝ → E) (t : ℝ) :
    backDiff (d + 1) ι f t = backDiff 1 ι (backDiff d ι f) t := by
  rw [backDiff_succ, backDiff_one]

/-- Inner composition form `Δ_ι^{d+1} f(t) = Δ_ι^d (Δ_ι^1 f)(t)` of the step recurrence. -/
theorem backDiff_succ_eq_comp_backDiff_one (d : ℕ) (ι : ℝ) (f : ℝ → E) (t : ℝ) :
    backDiff (d + 1) ι f t = backDiff d ι (backDiff 1 ι f) t := by
  have hfun : backDiff 1 ι f = fun s ↦ f s - f (s + -ι) := by
    ext s; rw [backDiff_one, ← sub_eq_add_neg]
  rw [hfun, backDiff_sub, backDiff_comp_add_right, ← sub_eq_add_neg, backDiff_succ]

/-- Iterated composition `Δ_ι^{d₁ + d₂} f(t) = Δ_ι^{d₁} (Δ_ι^{d₂} f)(t)` of backward differences. -/
theorem backDiff_add_order (d₁ d₂ : ℕ) (ι : ℝ) (f : ℝ → E) (t : ℝ) :
    backDiff (d₁ + d₂) ι f t = backDiff d₁ ι (backDiff d₂ ι f) t := by
  induction d₁ generalizing t with
  | zero => simp
  | succ d₁ ih => rw [Nat.succ_add, backDiff_succ, backDiff_succ, ih, ih]

end BackDiff

section ContinuousLinearMapBackDiff

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every continuous `ℝ`-linear map commutes with `backDiff`. -/
theorem clm_apply_backDiff (L : E →L[ℝ] F) (d : ℕ) (ι : ℝ) (f : ℝ → E)
    (t : ℝ) : L (backDiff d ι f t) = backDiff d ι (fun s ↦ L (f s)) t :=
  map_backDiff L.toLinearMap d ι f t

end ContinuousLinearMapBackDiff

section PolynomialBackDiff

/-- The degree-reduced polynomial `-∑ j ∈ Finset.range i, (i.choose j * (-ι) ^ (i - j)) X ^ j`
representing the first backward difference `t ^ i - (t - ι) ^ i` of the monomial `t ^ i`. -/
def reducedMonomialPoly (ι : ℝ) (i : ℕ) : ℝ[X] :=
  -∑ j ∈ Finset.range i, Polynomial.C ((i.choose j : ℝ) * (-ι) ^ (i - j)) * Polynomial.X ^ j

theorem reducedMonomialPoly_def (ι : ℝ) (i : ℕ) :
    reducedMonomialPoly ι i =
      -∑ j ∈ Finset.range i,
        Polynomial.C ((i.choose j : ℝ) * (-ι) ^ (i - j)) * Polynomial.X ^ j := rfl

@[simp] theorem reducedMonomialPoly_zero (ι : ℝ) : reducedMonomialPoly ι 0 = 0 := by
  simp [reducedMonomialPoly]

/-- Algebraic identity `X ^ i - (X - C ι) ^ i = reducedMonomialPoly ι i` in `ℝ[X]`. -/
theorem X_pow_sub_X_sub_C_pow_eq_reducedMonomialPoly (ι : ℝ) (i : ℕ) :
    Polynomial.X ^ i - (Polynomial.X - Polynomial.C ι) ^ i = reducedMonomialPoly ι i := by
  rcases i with _ | i
  · simp
  · have hbinom := add_pow (Polynomial.X : ℝ[X]) (-Polynomial.C ι) (i + 1)
    rw [← sub_eq_add_neg, Finset.sum_range_succ] at hbinom
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one] at hbinom
    have hsum :
        (∑ j ∈ Finset.range (i + 1),
            (Polynomial.X : ℝ[X]) ^ j * (-Polynomial.C ι) ^ (i + 1 - j) *
              ((i + 1).choose j : ℝ[X])) =
          ∑ j ∈ Finset.range (i + 1),
            Polynomial.C (((i + 1).choose j : ℝ) * (-ι) ^ (i + 1 - j)) * Polynomial.X ^ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Polynomial.C_neg, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc,
        ← Polynomial.C_mul, mul_comm (Polynomial.X ^ j), mul_comm ((-ι) ^ (i + 1 - j))]
    rw [hsum] at hbinom
    rw [reducedMonomialPoly_def, hbinom]; abel

/-- Evaluating `reducedMonomialPoly ι i` at `t` yields `t ^ i - (t - ι) ^ i`. -/
theorem eval_reducedMonomialPoly (ι : ℝ) (i : ℕ) (t : ℝ) :
    (reducedMonomialPoly ι i).eval t = t ^ i - (t - ι) ^ i := by
  rw [← X_pow_sub_X_sub_C_pow_eq_reducedMonomialPoly]; simp

/-- The polynomial `reducedMonomialPoly ι (i + 1)` has degree at most `i`. -/
theorem degree_reducedMonomialPoly_le (ι : ℝ) (i : ℕ) :
    (reducedMonomialPoly ι (i + 1)).degree ≤ (i : WithBot ℕ) := by
  rw [reducedMonomialPoly_def, Polynomial.degree_neg]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
  exact (Polynomial.degree_C_mul_X_pow_le j _).trans
    (WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

/-- When `ι ≠ 0`, `reducedMonomialPoly ι (i + 1)` has exact degree `i`. -/
theorem degree_reducedMonomialPoly_of_ne_zero {ι : ℝ} (hι : ι ≠ 0) (i : ℕ) :
    (reducedMonomialPoly ι (i + 1)).degree = (i : WithBot ℕ) := by
  refine le_antisymm (degree_reducedMonomialPoly_le ι i) (Polynomial.le_degree_of_ne_zero ?_)
  rw [reducedMonomialPoly_def, Polynomial.coeff_neg, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self i)),
    Nat.choose_succ_self_right, Nat.add_sub_cancel_left, pow_one]
  have hi : ((i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
  exact fun h ↦ mul_ne_zero hi hι (by linarith)

/-- Expansion of the first backward difference of a polynomial `∑_{i=0}^n a_i t^i` in terms of the
degree-reduced polynomials `reducedMonomialPoly ι i` for `1 ≤ i ≤ n`. -/
theorem backDiff_one_sum_pow (ι : ℝ) (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    backDiff 1 ι (fun s : ℝ ↦ ∑ i ∈ Finset.range (n + 1), a i * s ^ i) t =
      ∑ i ∈ Finset.Icc 1 n, a i * (reducedMonomialPoly ι i).eval t := by
  rw [backDiff_one, ← Finset.sum_sub_distrib]
  have hterm :
      (∑ i ∈ Finset.range (n + 1), (a i * t ^ i - a i * (t - ι) ^ i)) =
        ∑ i ∈ Finset.range (n + 1), a i * (reducedMonomialPoly ι i).eval t := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eval_reducedMonomialPoly, mul_sub]
  have hset : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hterm, hset, Finset.sum_insert (by simp)]; simp

/-- The first-order backward difference operator `p(X) - p(X - ι)` on real polynomials. -/
def polyBackDiff (ι : ℝ) (p : ℝ[X]) : ℝ[X] :=
  p - p.comp (Polynomial.X - Polynomial.C ι)

theorem polyBackDiff_def (ι : ℝ) (p : ℝ[X]) :
    polyBackDiff ι p = p - p.comp (Polynomial.X - Polynomial.C ι) := rfl

/-- Evaluating `polyBackDiff ι p` agrees pointwise with `backDiff 1 ι p.eval`. -/
@[simp, grind =] theorem eval_polyBackDiff (ι : ℝ) (p : ℝ[X]) (t : ℝ) :
    (polyBackDiff ι p).eval t = backDiff 1 ι p.eval t := by
  simp [polyBackDiff, Polynomial.eval_comp, backDiff_one]

/-- `polyBackDiff` vanishes on polynomials of degree at most `0`. -/
theorem polyBackDiff_eq_zero_of_degree_le_zero (ι : ℝ) {p : ℝ[X]} (hp : p.degree ≤ 0) :
    polyBackDiff ι p = 0 := by
  rw [Polynomial.eq_C_of_degree_le_zero hp, polyBackDiff_def, Polynomial.C_comp, sub_self]

private lemma polyBackDiff_eq_sum_reducedMonomialPoly (ι : ℝ) (p : ℝ[X]) :
    polyBackDiff ι p =
      ∑ i ∈ Finset.range (p.natDegree + 1),
        Polynomial.C (p.coeff i) * reducedMonomialPoly ι i := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [polyBackDiff_def, Polynomial.sum_comp, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← mul_sub,
    X_pow_sub_X_sub_C_pow_eq_reducedMonomialPoly]

/-- Applying `polyBackDiff ι` strictly decreases the degree of any polynomial of positive degree. -/
theorem degree_polyBackDiff_lt (ι : ℝ) {p : ℝ[X]} (hp : 0 < p.degree) :
    (polyBackDiff ι p).degree < p.degree := by
  have hp0 : p ≠ 0 := by rintro rfl; exact absurd hp (by simp)
  rw [polyBackDiff_eq_sum_reducedMonomialPoly]
  refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (bot_lt_of_lt hp)).mpr ?_)
  intro i hi
  rcases i with _ | i
  · simp [bot_lt_of_lt hp]
  · have hi' : i < p.natDegree := Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hi)
    have hdeg_le :
        (Polynomial.C (p.coeff (i + 1)) * reducedMonomialPoly ι (i + 1)).degree ≤
          (i : WithBot ℕ) :=
      (Polynomial.degree_mul_le _ _).trans
        ((add_le_add Polynomial.degree_C_le (degree_reducedMonomialPoly_le ι i)).trans_eq
          (zero_add _))
    rw [Polynomial.degree_eq_natDegree hp0]
    exact hdeg_le.trans_lt (WithBot.coe_lt_coe.mpr hi')

/-- The `d`-th order backward difference annihilates any polynomial of degree strictly less than
`d`. -/
theorem backDiff_poly_eq_zero_of_degree_lt {d : ℕ} {p : ℝ[X]} (hp : p.degree < (d : WithBot ℕ))
    (ι t : ℝ) : backDiff d ι p.eval t = 0 := by
  induction d generalizing p t with
  | zero =>
    have hp0 : p = 0 := Polynomial.degree_eq_bot.mp (WithBot.lt_coe_bot.mp hp)
    subst hp0; simp
  | succ d ih =>
    rw [backDiff_succ_eq_comp_backDiff_one]
    have hfun : backDiff 1 ι p.eval = (polyBackDiff ι p).eval :=
      funext fun s ↦ (eval_polyBackDiff ι p s).symm
    rw [hfun]
    apply ih
    rcases le_or_gt p.degree 0 with hle | hgt
    · rw [polyBackDiff_eq_zero_of_degree_le_zero ι hle, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe d
    · have hp0 : p ≠ 0 := by rintro rfl; exact absurd hgt (by simp)
      by_cases hq0 : polyBackDiff ι p = 0
      · rw [hq0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
      · have hlt := degree_polyBackDiff_lt ι hgt
        rw [Polynomial.degree_eq_natDegree hq0] at hlt ⊢
        rw [Polynomial.degree_eq_natDegree hp0] at hlt hp
        have hmk : (polyBackDiff ι p).natDegree < p.natDegree := Nat.cast_lt.mp hlt
        have hkd : p.natDegree < d + 1 := Nat.cast_lt.mp hp
        exact Nat.cast_lt.mpr (by omega)

/-- For `k < d`, the `d`-th backward difference annihilates the monomial `t ↦ t ^ k`. -/
theorem backDiff_pow_eq_zero_of_lt {k d : ℕ} (hk : k < d) (ι t : ℝ) :
    backDiff d ι (fun s : ℝ ↦ s ^ k) t = 0 := by
  have hfun : (fun s : ℝ ↦ s ^ k) = (Polynomial.X ^ k : ℝ[X]).eval := funext fun s ↦ by simp
  rw [hfun]
  apply backDiff_poly_eq_zero_of_degree_lt
  rw [Polynomial.degree_X_pow]
  exact WithBot.coe_lt_coe.mpr hk

/-- The `d`-th backward difference of `t ↦ t ^ d` with step `ι` equals `d! * ι ^ d`. -/
theorem backDiff_pow_self (d : ℕ) (ι t : ℝ) :
    backDiff d ι (fun s : ℝ ↦ s ^ d) t = (d.factorial : ℝ) * ι ^ d := by
  induction d generalizing t with
  | zero => simp
  | succ d ih =>
    rw [backDiff_succ_eq_comp_backDiff_one]
    have hstep :
        backDiff 1 ι (fun s : ℝ ↦ s ^ (d + 1)) =
          fun s : ℝ ↦
            ((d + 1 : ℝ) * ι) • s ^ d +
              ∑ j ∈ Finset.range d,
                (-(((d + 1).choose j : ℝ) * (-ι) ^ (d + 1 - j))) • s ^ j := by
      ext s
      rw [backDiff_one, ← eval_reducedMonomialPoly, reducedMonomialPoly_def, Polynomial.eval_neg,
        Polynomial.eval_finsetSum, Finset.sum_range_succ, neg_add, ← Finset.sum_neg_distrib]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Nat.choose_succ_self_right, Nat.add_sub_cancel_left, pow_one, smul_eq_mul, Nat.cast_add,
        Nat.cast_one]
      have hlead : -(((d : ℝ) + 1) * -ι * s ^ d) = ((d : ℝ) + 1) * ι * s ^ d := by ring
      rw [hlead, add_comm]
      exact congrArg (((d : ℝ) + 1) * ι * s ^ d + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [hstep, backDiff_add, backDiff_smul, ih t, backDiff_finsetSum]
    have hlow :
        (∑ j ∈ Finset.range d,
            backDiff d ι
              (fun s : ℝ ↦ (-(((d + 1).choose j : ℝ) * (-ι) ^ (d + 1 - j))) • s ^ j) t) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [backDiff_smul, backDiff_pow_eq_zero_of_lt (Finset.mem_range.mp hj), smul_zero]
    rw [hlow, add_zero, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      pow_succ]
    ring

end PolynomialBackDiff

/-! ### 2. Compactly supported signed measures and Banach-valued pairing -/

section CompactSupportAndPairing

/-- A real signed measure on `ℝ` has compact support if its total variation vanishes outside some
compact subset of `ℝ`. -/
def HasCompactSupportSignedMeasure (μ : SignedMeasure ℝ) : Prop :=
  ∃ K : Set ℝ, IsCompact K ∧ μ.variation Kᶜ = 0

theorem hasCompactSupportSignedMeasure_def (μ : SignedMeasure ℝ) :
    HasCompactSupportSignedMeasure μ ↔ ∃ K : Set ℝ, IsCompact K ∧ μ.variation Kᶜ = 0 := Iff.rfl

/-- A signed measure on `ℝ` has compact support if and only if there exists a compact set `K` such
that `μ` vanishes on every measurable set disjoint from `K`. -/
theorem hasCompactSupportSignedMeasure_iff_disjoint (μ : SignedMeasure ℝ) :
    HasCompactSupportSignedMeasure μ ↔
      ∃ K : Set ℝ, IsCompact K ∧ ∀ s : Set ℝ, MeasurableSet s → Disjoint s K → μ s = 0 := by
  rw [hasCompactSupportSignedMeasure_def]
  refine exists_congr fun K ↦ and_congr_right fun hK ↦ ?_
  rw [μ.variation_apply_eq_zero hK.isClosed.measurableSet.compl]
  exact ⟨fun h s hs hdisj ↦ h s (Set.subset_compl_iff_disjoint_right.mpr hdisj) hs,
    fun h s hsub hs ↦ h s hs (Set.subset_compl_iff_disjoint_right.mp hsub)⟩

@[simp] theorem hasCompactSupportSignedMeasure_zero : HasCompactSupportSignedMeasure 0 :=
  ⟨∅, isCompact_empty, by simp⟩

/-- Compactly supported signed measures are closed under addition. -/
theorem HasCompactSupportSignedMeasure.add {μ ν : SignedMeasure ℝ}
    (hμ : HasCompactSupportSignedMeasure μ) (hν : HasCompactSupportSignedMeasure ν) :
    HasCompactSupportSignedMeasure (μ + ν) := by
  rcases hμ with ⟨K₁, hK₁, hv₁⟩
  rcases hν with ⟨K₂, hK₂, hv₂⟩
  refine ⟨K₁ ∪ K₂, hK₁.union hK₂, nonpos_iff_eq_zero.mp ?_⟩
  calc
    (μ + ν).variation (K₁ ∪ K₂)ᶜ
      ≤ μ.variation (K₁ ∪ K₂)ᶜ + ν.variation (K₁ ∪ K₂)ᶜ := VectorMeasure.variation_add_le _
    _ ≤ μ.variation K₁ᶜ + ν.variation K₂ᶜ :=
      add_le_add (measure_mono (Set.compl_subset_compl.mpr Set.subset_union_left))
        (measure_mono (Set.compl_subset_compl.mpr Set.subset_union_right))
    _ = 0 := by simp [hv₁, hv₂]

/-- Compactly supported signed measures are closed under negation. -/
theorem HasCompactSupportSignedMeasure.neg {μ : SignedMeasure ℝ}
    (hμ : HasCompactSupportSignedMeasure μ) : HasCompactSupportSignedMeasure (-μ) := by
  rcases hμ with ⟨K, hK, hv⟩; exact ⟨K, hK, by simpa using hv⟩

@[simp] theorem hasCompactSupportSignedMeasure_neg_iff {μ : SignedMeasure ℝ} :
    HasCompactSupportSignedMeasure (-μ) ↔ HasCompactSupportSignedMeasure μ :=
  ⟨fun h ↦ neg_neg μ ▸ h.neg, HasCompactSupportSignedMeasure.neg⟩

/-- Compactly supported signed measures are closed under subtraction. -/
theorem HasCompactSupportSignedMeasure.sub {μ ν : SignedMeasure ℝ}
    (hμ : HasCompactSupportSignedMeasure μ) (hν : HasCompactSupportSignedMeasure ν) :
    HasCompactSupportSignedMeasure (μ - ν) :=
  sub_eq_add_neg μ ν ▸ hμ.add hν.neg

/-- Compactly supported signed measures are closed under real scalar multiplication. -/
theorem HasCompactSupportSignedMeasure.smul (c : ℝ) {μ : SignedMeasure ℝ}
    (hμ : HasCompactSupportSignedMeasure μ) : HasCompactSupportSignedMeasure (c • μ) := by
  rcases hμ with ⟨K, hK, hv⟩
  exact ⟨K, hK, by rw [VectorMeasure.variation_smul]; simp [hv]⟩

/-- Compactly supported signed measures are closed under finite sums. -/
theorem hasCompactSupportSignedMeasure_finsetSum {ι : Type*} (s : Finset ι)
    {μ : ι → SignedMeasure ℝ} (hμ : ∀ i ∈ s, HasCompactSupportSignedMeasure (μ i)) :
    HasCompactSupportSignedMeasure (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.sum_insert his]
    exact (hμ i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hμ j (Finset.mem_insert_of_mem hj))

/-- Every Dirac signed measure `VectorMeasure.dirac x v` on `ℝ` has compact support `{x}`. -/
@[simp] theorem hasCompactSupportSignedMeasure_dirac (x v : ℝ) :
    HasCompactSupportSignedMeasure (VectorMeasure.dirac x v) := by
  refine ⟨{x}, isCompact_singleton, ?_⟩
  rw [VectorMeasure.variation_dirac]; simp [MeasurableSet.compl (measurableSet_singleton x)]

/-- Restricting a measure `ν` to a compact set `K` of finite `ν`-measure produces a compactly
supported signed measure. -/
theorem hasCompactSupportSignedMeasure_toSignedMeasure_restrict (ν : Measure ℝ) {K : Set ℝ}
    (hK : IsCompact K) [IsFiniteMeasure (ν.restrict K)] :
    HasCompactSupportSignedMeasure (Measure.toSignedMeasure (ν.restrict K)) := by
  refine ⟨K, hK, ?_⟩
  rw [Measure.variation_toSignedMeasure, Measure.restrict_apply hK.isClosed.measurableSet.compl,
    Set.compl_inter_self, measure_empty]

private lemma variation_restrict_eq_self_of_compl {μ : SignedMeasure ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hv : μ.variation Kᶜ = 0) :
    μ.variation.restrict K = μ.variation := by
  have hcompl : μ.variation.restrict Kᶜ = 0 := Measure.restrict_eq_zero.mpr hv
  simpa [hcompl] using
    Measure.restrict_add_restrict_compl (μ := μ.variation) hK.isClosed.measurableSet

/-- Any `μ.variation`-a.e. strongly measurable function `f : ℝ → E` that is norm-bounded on a
compact set `K` outside which `μ.variation` vanishes is integrable against `μ`. -/
theorem HasCompactSupportSignedMeasure.integrable_of_bounded_on_support
    {E : Type*} [NormedAddCommGroup E] {μ : SignedMeasure ℝ} {f : ℝ → E}
    {K : Set ℝ} (hK : IsCompact K) (hv : μ.variation Kᶜ = 0)
    (hf : AEStronglyMeasurable f μ.variation) (hM : ∃ M : ℝ, ∀ x ∈ K, ‖f x‖ ≤ M) :
    μ.Integrable f := by
  have hfin : IsFiniteMeasure μ.variation :=
    SignedMeasure.totalVariation_eq_variation μ ▸ inferInstance
  rcases hM with ⟨M, hM⟩
  have hae : ∀ᵐ x ∂μ.variation, ‖f x‖ ≤ M := by
    rw [← variation_restrict_eq_self_of_compl hK hv]
    exact (ae_restrict_mem hK.isClosed.measurableSet).mono hM
  exact ⟨hf, HasFiniteIntegral.of_bounded hae⟩

/-- If `μ.variation` vanishes outside a compact set `K` and `f : ℝ → E` is continuous on `K`, then
`f` is integrable against `μ`. -/
theorem HasCompactSupportSignedMeasure.integrable_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] {μ : SignedMeasure ℝ} {f : ℝ → E}
    {K : Set ℝ} (hK : IsCompact K) (hv : μ.variation Kᶜ = 0) (hf : ContinuousOn f K) :
    μ.Integrable f := by
  have hmeas : AEStronglyMeasurable f μ.variation :=
    variation_restrict_eq_self_of_compl hK hv ▸
      hf.aestronglyMeasurable_of_isCompact hK hK.isClosed.measurableSet
  exact HasCompactSupportSignedMeasure.integrable_of_bounded_on_support hK hv hmeas
    (hK.exists_bound_of_continuousOn hf)

/-- Every continuous function `f : ℝ → E` into a normed additive group is integrable against any
compactly supported signed measure on `ℝ`. -/
theorem HasCompactSupportSignedMeasure.integrable_of_continuous
    {E : Type*} [NormedAddCommGroup E] {μ : SignedMeasure ℝ} {f : ℝ → E}
    (hμ : HasCompactSupportSignedMeasure μ) (hf : Continuous f) :
    μ.Integrable f := by
  rcases hμ with ⟨K, hK, hv⟩
  exact HasCompactSupportSignedMeasure.integrable_of_continuousOn hK hv hf.continuousOn

end CompactSupportAndPairing

section SignedIntegral

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The vector-valued pairing `f(μ) = ∫ᵛ x, f x ∂<•μ` of a real signed measure `μ` on `ℝ` with a
function `f : ℝ → E`. -/
def signedIntegral (μ : SignedMeasure ℝ) (f : ℝ → E) : E :=
  ∫ᵛ x, f x ∂<•μ

theorem signedIntegral_def (μ : SignedMeasure ℝ) (f : ℝ → E) :
    signedIntegral μ f = ∫ᵛ x, f x ∂<•μ := rfl

@[simp] theorem signedIntegral_zero_right (μ : SignedMeasure ℝ) :
    signedIntegral μ (fun _ : ℝ ↦ (0 : E)) = 0 := by simp [signedIntegral]

@[simp] theorem signedIntegral_zero_left (f : ℝ → E) :
    signedIntegral (0 : SignedMeasure ℝ) f = 0 := by simp [signedIntegral]

/-- Almost-everywhere congruence for `signedIntegral` with respect to `μ.variation`. -/
theorem signedIntegral_congr_ae {μ : SignedMeasure ℝ} {f g : ℝ → E} (h : f =ᵐ[μ.variation] g) :
    signedIntegral μ f = signedIntegral μ g :=
  VectorMeasure.integral_congr_ae h

/-- Integrating a constant Banach-space vector `c` against a signed measure `μ` yields
`μ Set.univ • c`. -/
@[simp] theorem signedIntegral_const [CompleteSpace E] (μ : SignedMeasure ℝ) (c : E) :
    signedIntegral μ (fun _ : ℝ ↦ c) = μ Set.univ • c := by
  have hfin : IsFiniteMeasure μ.variation :=
    SignedMeasure.totalVariation_eq_variation μ ▸ inferInstance
  simp [signedIntegral]

/-- Additivity of `signedIntegral` in the integrand. -/
theorem signedIntegral_add {μ : SignedMeasure ℝ} {f g : ℝ → E}
    (hf : μ.Integrable f) (hg : μ.Integrable g) :
    signedIntegral μ (fun x ↦ f x + g x) = signedIntegral μ f + signedIntegral μ g :=
  VectorMeasure.integral_fun_add hf hg

@[simp] theorem signedIntegral_neg (μ : SignedMeasure ℝ) (f : ℝ → E) :
    signedIntegral μ (fun x ↦ -f x) = -signedIntegral μ f :=
  VectorMeasure.integral_fun_neg μ _ f

/-- Subtraction compatibility of `signedIntegral` in the integrand. -/
theorem signedIntegral_sub {μ : SignedMeasure ℝ} {f g : ℝ → E}
    (hf : μ.Integrable f) (hg : μ.Integrable g) :
    signedIntegral μ (fun x ↦ f x - g x) = signedIntegral μ f - signedIntegral μ g :=
  VectorMeasure.integral_fun_sub hf hg

@[simp] theorem signedIntegral_smul (μ : SignedMeasure ℝ) (c : ℝ) (f : ℝ → E) :
    signedIntegral μ (fun x ↦ c • f x) = c • signedIntegral μ f :=
  VectorMeasure.integral_fun_smul μ _ c f

/-- Finite-sum linearity of `signedIntegral` in the integrand. -/
theorem signedIntegral_finsetSum {ι : Type*} (μ : SignedMeasure ℝ) (s : Finset ι)
    {f : ι → ℝ → E} (hf : ∀ i ∈ s, μ.Integrable (f i)) :
    signedIntegral μ (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, signedIntegral μ (f i) :=
  VectorMeasure.integral_finsetSum s hf

/-- Additivity of `signedIntegral` in the signed measure argument. -/
theorem signedIntegral_add_measure {μ ν : SignedMeasure ℝ} {f : ℝ → E}
    (hμ : μ.Integrable f) (hν : ν.Integrable f) :
    signedIntegral (μ + ν) f = signedIntegral μ f + signedIntegral ν f :=
  VectorMeasure.integral_add_vectorMeasure hμ hν

@[simp] theorem signedIntegral_neg_measure (μ : SignedMeasure ℝ) (f : ℝ → E) :
    signedIntegral (-μ) f = -signedIntegral μ f :=
  VectorMeasure.integral_neg_vectorMeasure

/-- Subtraction compatibility of `signedIntegral` in the signed measure argument. -/
theorem signedIntegral_sub_measure {μ ν : SignedMeasure ℝ} {f : ℝ → E}
    (hμ : μ.Integrable f) (hν : ν.Integrable f) :
    signedIntegral (μ - ν) f = signedIntegral μ f - signedIntegral ν f :=
  VectorMeasure.integral_sub_vectorMeasure hμ hν

@[simp] theorem signedIntegral_smul_measure (c : ℝ) (μ : SignedMeasure ℝ) (f : ℝ → E) :
    signedIntegral (c • μ) f = c • signedIntegral μ f :=
  VectorMeasure.integral_smul_vectorMeasure f c

/-- Finite-sum linearity of `signedIntegral` in the signed measure argument. -/
theorem signedIntegral_finsetSum_measure {ι : Type*} (s : Finset ι) {μ : ι → SignedMeasure ℝ}
    {f : ℝ → E} (hμ : ∀ i ∈ s, (μ i).Integrable f) :
    signedIntegral (∑ i ∈ s, μ i) f = ∑ i ∈ s, signedIntegral (μ i) f :=
  VectorMeasure.integral_finsetSum_vectorMeasure hμ

/-- Pairing a Banach-valued function with `VectorMeasure.dirac x v` evaluates `v • f x`. -/
@[simp] theorem signedIntegral_dirac [CompleteSpace E] (x v : ℝ) (f : ℝ → E) :
    signedIntegral (VectorMeasure.dirac x v) f = v • f x := by simp [signedIntegral]

/-- Pairing with `ν.toSignedMeasure` for a finite measure `ν` agrees with the Bochner integral. -/
@[simp] theorem signedIntegral_toSignedMeasure (ν : Measure ℝ) [IsFiniteMeasure ν] (f : ℝ → E) :
    signedIntegral ν.toSignedMeasure f = ∫ x, f x ∂ν :=
  VectorMeasure.integral_toSignedMeasure

/-- Continuous linear maps between Banach spaces commute with `signedIntegral` on integrable
functions. -/
theorem clm_apply_signedIntegral [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℝ] F) {μ : SignedMeasure ℝ} {f : ℝ → E} (hf : μ.Integrable f) :
    L (signedIntegral μ f) = signedIntegral μ (fun x ↦ L (f x)) := by
  rw [signedIntegral_def, signedIntegral_def, VectorMeasure.continuousLinearMap_apply_integral hf,
    VectorMeasure.integral_continuousLinearMap_comp hf]
  congr 1; ext e; simp

end SignedIntegral

/-! ### 3. Allowable measures, discrete measures, shift invariance, and difference measures -/

section AllowableMeasures

/-- A real signed measure on `ℝ` is allowable of order `d` if it has compact support and
annihilates every real polynomial of degree strictly less than `d`. -/
def IsAllowableMeasure (d : ℕ) (μ : SignedMeasure ℝ) : Prop :=
  HasCompactSupportSignedMeasure μ ∧
    ∀ p : ℝ[X], p.degree < (d : WithBot ℕ) → signedIntegral μ p.eval = 0

theorem isAllowableMeasure_def (d : ℕ) (μ : SignedMeasure ℝ) :
    IsAllowableMeasure d μ ↔
      HasCompactSupportSignedMeasure μ ∧
        ∀ p : ℝ[X], p.degree < (d : WithBot ℕ) → signedIntegral μ p.eval = 0 := Iff.rfl

/-- The class `Λ_d` of allowable real signed measures of order `d` on `ℝ`. -/
def allowableMeasures (d : ℕ) : Set (SignedMeasure ℝ) :=
  {μ | IsAllowableMeasure d μ}

theorem allowableMeasures_def (d : ℕ) : allowableMeasures d = {μ | IsAllowableMeasure d μ} := rfl

@[simp, grind =] theorem mem_allowableMeasures_iff {d : ℕ} {μ : SignedMeasure ℝ} :
    μ ∈ allowableMeasures d ↔ IsAllowableMeasure d μ := Iff.rfl

/-- Monomial characterization of allowable signed measures: `μ ∈ Λ_d` if and only if `μ` has
compact support and annihilates `x ↦ x ^ ℓ` for all `0 ≤ ℓ < d`. -/
theorem isAllowableMeasure_iff_monomial (d : ℕ) (μ : SignedMeasure ℝ) :
    IsAllowableMeasure d μ ↔
      HasCompactSupportSignedMeasure μ ∧
        ∀ ℓ < d, signedIntegral μ (fun x : ℝ ↦ x ^ ℓ) = 0 := by
  rw [isAllowableMeasure_def]
  refine and_congr_right fun hμ ↦ ⟨fun hp ℓ hℓ ↦ ?_, fun hmono p hp ↦ ?_⟩
  · have hfun : (fun x : ℝ ↦ x ^ ℓ) = (Polynomial.X ^ ℓ : ℝ[X]).eval := funext fun x ↦ by simp
    rw [hfun]
    apply hp
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr hℓ
  · by_cases hp0 : p = 0
    · subst hp0
      have hzero : (0 : ℝ[X]).eval = fun _ : ℝ ↦ (0 : ℝ) := funext fun x ↦ by simp
      rw [hzero, signedIntegral_zero_right]
    · have hnd : p.natDegree < d := by
        rw [Polynomial.degree_eq_natDegree hp0] at hp
        exact WithBot.coe_lt_coe.mp hp
      have heval :
          p.eval = fun x : ℝ ↦ ∑ ℓ ∈ Finset.range (p.natDegree + 1), p.coeff ℓ • x ^ ℓ := by
        ext x; simpa [smul_eq_mul] using p.eval_eq_sum_range x
      rw [heval, signedIntegral_finsetSum μ (Finset.range (p.natDegree + 1))]
      · refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
        rw [signedIntegral_smul,
          hmono ℓ ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)).trans_lt hnd), smul_zero]
      · exact fun ℓ _ ↦ hμ.integrable_of_continuous (by fun_prop)

/-- Every allowable signed measure of order `d ≥ 1` has zero total mass `μ Set.univ = 0`. -/
theorem IsAllowableMeasure.apply_univ_eq_zero {d : ℕ} (hd : 1 ≤ d) {μ : SignedMeasure ℝ}
    (hμ : IsAllowableMeasure d μ) : μ Set.univ = 0 := by
  have h0 := ((isAllowableMeasure_iff_monomial d μ).mp hμ).2 0 hd
  simpa using h0

/-- At order `0`, allowability coincides with compact support. -/
@[simp] theorem isAllowableMeasure_zero_iff (μ : SignedMeasure ℝ) :
    IsAllowableMeasure 0 μ ↔ HasCompactSupportSignedMeasure μ := by
  simp [isAllowableMeasure_iff_monomial]

@[simp] theorem isAllowableMeasure_zero (d : ℕ) : IsAllowableMeasure d 0 :=
  ⟨hasCompactSupportSignedMeasure_zero, fun _ _ ↦ signedIntegral_zero_left _⟩

/-- Allowable signed measures of order `d` are closed under addition. -/
theorem IsAllowableMeasure.add {d : ℕ} {μ ν : SignedMeasure ℝ}
    (hμ : IsAllowableMeasure d μ) (hν : IsAllowableMeasure d ν) :
    IsAllowableMeasure d (μ + ν) := by
  refine ⟨hμ.1.add hν.1, fun p hp ↦ ?_⟩
  rw [signedIntegral_add_measure (hμ.1.integrable_of_continuous p.continuous)
    (hν.1.integrable_of_continuous p.continuous), hμ.2 p hp, hν.2 p hp, add_zero]

/-- Allowable signed measures of order `d` are closed under negation. -/
theorem IsAllowableMeasure.neg {d : ℕ} {μ : SignedMeasure ℝ} (hμ : IsAllowableMeasure d μ) :
    IsAllowableMeasure d (-μ) :=
  ⟨hμ.1.neg, fun p hp ↦ by rw [signedIntegral_neg_measure, hμ.2 p hp, neg_zero]⟩

@[simp] theorem isAllowableMeasure_neg_iff {d : ℕ} {μ : SignedMeasure ℝ} :
    IsAllowableMeasure d (-μ) ↔ IsAllowableMeasure d μ :=
  ⟨fun h ↦ neg_neg μ ▸ h.neg, IsAllowableMeasure.neg⟩

/-- Allowable signed measures of order `d` are closed under subtraction. -/
theorem IsAllowableMeasure.sub {d : ℕ} {μ ν : SignedMeasure ℝ}
    (hμ : IsAllowableMeasure d μ) (hν : IsAllowableMeasure d ν) :
    IsAllowableMeasure d (μ - ν) :=
  sub_eq_add_neg μ ν ▸ hμ.add hν.neg

/-- Allowable signed measures of order `d` are closed under real scalar multiplication. -/
theorem IsAllowableMeasure.smul {d : ℕ} (c : ℝ) {μ : SignedMeasure ℝ}
    (hμ : IsAllowableMeasure d μ) : IsAllowableMeasure d (c • μ) :=
  ⟨hμ.1.smul c, fun p hp ↦ by rw [signedIntegral_smul_measure, hμ.2 p hp, smul_zero]⟩

/-- Allowable signed measures of order `d` are closed under finite sums. -/
theorem isAllowableMeasure_finsetSum {ι : Type*} (d : ℕ) (s : Finset ι) {μ : ι → SignedMeasure ℝ}
    (hμ : ∀ i ∈ s, IsAllowableMeasure d (μ i)) :
    IsAllowableMeasure d (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.sum_insert his]
    exact (hμ i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hμ j (Finset.mem_insert_of_mem hj))

/-- The `ℝ`-submodule of allowable signed measures of order `d` on `ℝ`. -/
def allowableSubmodule (d : ℕ) : Submodule ℝ (SignedMeasure ℝ) where
  carrier := allowableMeasures d
  zero_mem' := isAllowableMeasure_zero d
  add_mem' := IsAllowableMeasure.add
  smul_mem' c _ hμ := hμ.smul c

@[simp] theorem coe_allowableSubmodule (d : ℕ) :
    (allowableSubmodule d : Set (SignedMeasure ℝ)) = allowableMeasures d := rfl

@[simp, grind =] theorem mem_allowableSubmodule_iff {d : ℕ} {μ : SignedMeasure ℝ} :
    μ ∈ allowableSubmodule d ↔ IsAllowableMeasure d μ := Iff.rfl

/-- An allowable measure of order `d₂` is allowable of every smaller order `d₁ ≤ d₂`. -/
theorem IsAllowableMeasure.mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) {μ : SignedMeasure ℝ}
    (hμ : IsAllowableMeasure d₂ μ) : IsAllowableMeasure d₁ μ :=
  ⟨hμ.1, fun p hp ↦ hμ.2 p (hp.trans_le (WithBot.coe_le_coe.mpr h))⟩

/-- Antitone inclusion `Λ_{d₂} ⊆ Λ_{d₁}` for `d₁ ≤ d₂`. -/
theorem allowableMeasures_subset_of_le {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    allowableMeasures d₂ ⊆ allowableMeasures d₁ :=
  fun _ hμ ↦ hμ.mono h

end AllowableMeasures

section DiscreteSignedMeasure

/-- The discrete real signed measure `∑ i ∈ s, w i • δ_{x i}` on `ℝ` with weights `w` at nodes `x`
indexed by a finite set `s`. -/
def discreteSignedMeasure {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → ℝ) :
    SignedMeasure ℝ :=
  ∑ i ∈ s, w i • VectorMeasure.dirac (x i) (1 : ℝ)

theorem discreteSignedMeasure_def {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → ℝ) :
    discreteSignedMeasure s w x = ∑ i ∈ s, w i • VectorMeasure.dirac (x i) (1 : ℝ) := rfl

/-- Every discrete signed measure has compact support. -/
@[simp] theorem hasCompactSupportSignedMeasure_discreteSignedMeasure {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (x : ι → ℝ) :
    HasCompactSupportSignedMeasure (discreteSignedMeasure s w x) :=
  hasCompactSupportSignedMeasure_finsetSum s fun i _ ↦
    (hasCompactSupportSignedMeasure_dirac (x i) 1).smul (w i)

/-- Every function `f : ℝ → E` into a normed additive group is integrable against a Dirac signed
measure on `ℝ`, without any continuity or measurability assumption. -/
theorem integrable_dirac {E : Type*} [NormedAddCommGroup E] (y v : ℝ) (f : ℝ → E) :
    (VectorMeasure.dirac y v).Integrable f := by
  have hdirac : Integrable f (Measure.dirac y) :=
    (integrable_const (f y)).congr (ae_eq_dirac f).symm
  rw [VectorMeasure.Integrable, VectorMeasure.variation_dirac, eNorm_eq_nnNorm]
  exact hdirac.smul_measure_nnreal

/-- Every function `f : ℝ → E` into a normed additive group is integrable against any discrete
signed measure on `ℝ`, without any continuity or measurability assumption. -/
@[simp] theorem integrable_discreteSignedMeasure {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι)
    (w : ι → ℝ) (x : ι → ℝ) (f : ℝ → E) :
    (discreteSignedMeasure s w x).Integrable f :=
  VectorMeasure.Integrable.finsetSum_vectorMeasure fun i _ ↦
    (integrable_dirac (x i) 1 f).smul_vectorMeasure (w i)

/-- Integrating any Banach-valued function `f : ℝ → E` against `discreteSignedMeasure s w x`
evaluates the weighted finite sum `∑ i ∈ s, w i • f (x i)`. -/
@[simp] theorem signedIntegral_discreteSignedMeasure {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (s : Finset ι) (w : ι → ℝ) (x : ι → ℝ) (f : ℝ → E) :
    signedIntegral (discreteSignedMeasure s w x) f = ∑ i ∈ s, w i • f (x i) := by
  rw [discreteSignedMeasure_def, signedIntegral_finsetSum_measure s
    (fun i _ ↦ (integrable_dirac (x i) 1 f).smul_vectorMeasure (w i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [signedIntegral_smul_measure, signedIntegral_dirac, one_smul]

/-- Polynomial annihilation criterion for a discrete signed measure to belong to `Λ_d`. -/
theorem isAllowableMeasure_discreteSignedMeasure_iff {ι : Type*} (d : ℕ) (s : Finset ι)
    (w : ι → ℝ) (x : ι → ℝ) :
    IsAllowableMeasure d (discreteSignedMeasure s w x) ↔
      ∀ p : ℝ[X], p.degree < (d : WithBot ℕ) → ∑ i ∈ s, w i * p.eval (x i) = 0 := by
  simp [isAllowableMeasure_def, hasCompactSupportSignedMeasure_discreteSignedMeasure]

/-- Monomial annihilation criterion for a discrete signed measure to belong to `Λ_d`. -/
theorem isAllowableMeasure_discreteSignedMeasure_iff_monomial {ι : Type*} (d : ℕ) (s : Finset ι)
    (w : ι → ℝ) (x : ι → ℝ) :
    IsAllowableMeasure d (discreteSignedMeasure s w x) ↔
      ∀ ℓ < d, ∑ i ∈ s, w i * x i ^ ℓ = 0 := by
  simp [isAllowableMeasure_iff_monomial, hasCompactSupportSignedMeasure_discreteSignedMeasure]

end DiscreteSignedMeasure

section ShiftSignedMeasure

/-- The shift pushforward `τ_h μ = μ.map (· + h)` of a real signed measure on `ℝ` by `h : ℝ`. -/
def shiftSignedMeasure (h : ℝ) (μ : SignedMeasure ℝ) : SignedMeasure ℝ :=
  μ.map (· + h)

theorem shiftSignedMeasure_def (h : ℝ) (μ : SignedMeasure ℝ) :
    shiftSignedMeasure h μ = μ.map (· + h) := rfl

@[simp] theorem shiftSignedMeasure_zero_measure (h : ℝ) : shiftSignedMeasure h 0 = 0 := by
  simp [shiftSignedMeasure]

/-- Additivity of `shiftSignedMeasure h` in the signed measure argument. -/
theorem shiftSignedMeasure_add_measure (h : ℝ) (μ ν : SignedMeasure ℝ) :
    shiftSignedMeasure h (μ + ν) = shiftSignedMeasure h μ + shiftSignedMeasure h ν :=
  VectorMeasure.map_add μ ν (· + h)

@[simp] theorem shiftSignedMeasure_smul_measure (h c : ℝ) (μ : SignedMeasure ℝ) :
    shiftSignedMeasure h (c • μ) = c • shiftSignedMeasure h μ :=
  VectorMeasure.map_smul c

@[simp] theorem shiftSignedMeasure_neg_measure (h : ℝ) (μ : SignedMeasure ℝ) :
    shiftSignedMeasure h (-μ) = -shiftSignedMeasure h μ := by
  simpa using shiftSignedMeasure_smul_measure h (-1) μ

/-- Subtraction compatibility of `shiftSignedMeasure h` in the signed measure argument. -/
theorem shiftSignedMeasure_sub_measure (h : ℝ) (μ ν : SignedMeasure ℝ) :
    shiftSignedMeasure h (μ - ν) = shiftSignedMeasure h μ - shiftSignedMeasure h ν := by
  rw [sub_eq_add_neg, shiftSignedMeasure_add_measure, shiftSignedMeasure_neg_measure,
    ← sub_eq_add_neg]

/-- Shifting a signed measure by `0` acts as the identity. -/
@[simp] theorem shiftSignedMeasure_zero (μ : SignedMeasure ℝ) : shiftSignedMeasure 0 μ = μ := by
  rw [shiftSignedMeasure_def, (funext add_zero : (· + (0 : ℝ)) = id), VectorMeasure.map_id]

/-- Group action law `τ_{h₂} (τ_{h₁} μ) = τ_{h₁ + h₂} μ` for `shiftSignedMeasure`. -/
theorem shiftSignedMeasure_add (h₁ h₂ : ℝ) (μ : SignedMeasure ℝ) :
    shiftSignedMeasure h₂ (shiftSignedMeasure h₁ μ) = shiftSignedMeasure (h₁ + h₂) μ := by
  ext s hs
  have hm₁ : Measurable (· + h₁) := measurable_id.add_const h₁
  have hm₂ : Measurable (· + h₂) := measurable_id.add_const h₂
  have hm₁₂ : Measurable (· + (h₁ + h₂)) := measurable_id.add_const (h₁ + h₂)
  rw [shiftSignedMeasure_def, shiftSignedMeasure_def, shiftSignedMeasure_def,
    VectorMeasure.map_apply _ hm₂ hs, VectorMeasure.map_apply _ hm₁ (hm₂ hs),
    VectorMeasure.map_apply _ hm₁₂ hs]
  congr 1; ext x; simp [add_assoc]

/-- Shifting `VectorMeasure.dirac x v` by `h` yields `VectorMeasure.dirac (x + h) v`. -/
@[simp] theorem shiftSignedMeasure_dirac (h x v : ℝ) :
    shiftSignedMeasure h (VectorMeasure.dirac x v) = VectorMeasure.dirac (x + h) v := by
  ext s hs
  have hm : Measurable (· + h) := measurable_id.add_const h
  rw [shiftSignedMeasure_def, VectorMeasure.map_apply _ hm hs]
  by_cases hx : x + h ∈ s <;> simp [hs, hm hs, hx]

/-- Shifting a discrete signed measure translates all support nodes by `h`. -/
theorem shiftSignedMeasure_discreteSignedMeasure {ι : Type*} (h : ℝ) (s : Finset ι) (w : ι → ℝ)
    (x : ι → ℝ) :
    shiftSignedMeasure h (discreteSignedMeasure s w x) =
      discreteSignedMeasure s w (fun i ↦ x i + h) := by
  have hlin : shiftSignedMeasure h = ⇑(VectorMeasure.mapₗ (R := ℝ) (M := ℝ) (· + h)) := rfl
  rw [hlin, discreteSignedMeasure_def, discreteSignedMeasure_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, VectorMeasure.mapₗ_apply, ← shiftSignedMeasure_def, shiftSignedMeasure_dirac]

/-- Integrating `f` against `shiftSignedMeasure h μ` equals integrating `x ↦ f (x + h)` against
`μ`. -/
theorem signedIntegral_shiftSignedMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ) (μ : SignedMeasure ℝ) (f : ℝ → E) :
    signedIntegral (shiftSignedMeasure h μ) f = signedIntegral μ (fun x ↦ f (x + h)) := by
  simpa [signedIntegral_def, shiftSignedMeasure_def] using
    (Homeomorph.addRight h).isClosedEmbedding.integral_map_vectorMeasure
      (μ := μ) (B := (ContinuousLinearMap.lsmul ℝ ℝ).flip) (f := f)

@[simp] theorem integrable_shiftSignedMeasure_iff {E : Type*} [NormedAddCommGroup E] (h : ℝ)
    (μ : SignedMeasure ℝ) (f : ℝ → E) :
    (shiftSignedMeasure h μ).Integrable f ↔ μ.Integrable (fun x ↦ f (x + h)) :=
  (Homeomorph.addRight h).isClosedEmbedding.measurableEmbedding.integrable_map_vectorMeasure
    (μ := μ) (f := f)

/-- Compact support of signed measures is preserved under translation. -/
theorem HasCompactSupportSignedMeasure.shift (h : ℝ) {μ : SignedMeasure ℝ}
    (hμ : HasCompactSupportSignedMeasure μ) :
    HasCompactSupportSignedMeasure (shiftSignedMeasure h μ) := by
  rcases hμ with ⟨K, hK, hv⟩
  have hK' : IsCompact ((· + h) '' K) := hK.image (continuous_add_const h)
  refine ⟨(· + h) '' K, hK', ?_⟩
  have hemb : MeasurableEmbedding (· + h) :=
    (Homeomorph.addRight h).isClosedEmbedding.measurableEmbedding
  rw [shiftSignedMeasure_def, hemb.variation_map,
    Measure.map_apply hemb.measurable hK'.isClosed.measurableSet.compl,
    Set.preimage_compl, Set.preimage_image_eq K (add_left_injective h), hv]

@[simp] theorem hasCompactSupportSignedMeasure_shiftSignedMeasure_iff (h : ℝ)
    (μ : SignedMeasure ℝ) :
    HasCompactSupportSignedMeasure (shiftSignedMeasure h μ) ↔ HasCompactSupportSignedMeasure μ := by
  refine ⟨fun hshift ↦ ?_, fun hμ ↦ hμ.shift h⟩
  have hback := hshift.shift (-h)
  rwa [shiftSignedMeasure_add, add_neg_cancel, shiftSignedMeasure_zero] at hback

/-- Allowable signed measures of order `d` are closed under shifts `τ_h`. -/
theorem IsAllowableMeasure.shift {d : ℕ} (h : ℝ) {μ : SignedMeasure ℝ}
    (hμ : IsAllowableMeasure d μ) : IsAllowableMeasure d (shiftSignedMeasure h μ) := by
  refine ⟨hμ.1.shift h, fun p hp ↦ ?_⟩
  rw [signedIntegral_shiftSignedMeasure]
  let q : ℝ[X] := p.comp (Polynomial.X + Polynomial.C h)
  have hq_eval : (fun x : ℝ ↦ p.eval (x + h)) = q.eval :=
    funext fun x ↦ by simp [q, Polynomial.eval_comp]
  rw [hq_eval]
  apply hμ.2 q
  by_cases hp0 : p = 0
  · subst hp0; simp [q]
  · refine Polynomial.degree_le_natDegree.trans_lt ?_
    have hnd : q.natDegree ≤ p.natDegree := by
      have hcomp := Polynomial.natDegree_comp_le (p := p) (q := Polynomial.X + Polynomial.C h)
      rwa [Polynomial.natDegree_X_add_C, mul_one] at hcomp
    refine (WithBot.coe_le_coe.mpr hnd).trans_lt ?_
    rwa [Polynomial.degree_eq_natDegree hp0] at hp

/-- A translated signed measure belongs to `Λ_d` if and only if the original signed measure belongs
to `Λ_d`. -/
@[simp] theorem isAllowableMeasure_shiftSignedMeasure_iff {d : ℕ} (h : ℝ) (μ : SignedMeasure ℝ) :
    IsAllowableMeasure d (shiftSignedMeasure h μ) ↔ IsAllowableMeasure d μ := by
  refine ⟨fun hshift ↦ ?_, fun hμ ↦ hμ.shift h⟩
  have hback := hshift.shift (-h)
  rwa [shiftSignedMeasure_add, add_neg_cancel, shiftSignedMeasure_zero] at hback

end ShiftSignedMeasure

section DiffAllowableMeasure

/-- The discrete signed measure `∑_{k=0}^d (-1)^k (d.choose k) δ_{t - k ι}` representing the
`d`-th backward difference operator `Δ_ι^d` at `t`. -/
def diffAllowableMeasure (d : ℕ) (ι t : ℝ) : SignedMeasure ℝ :=
  discreteSignedMeasure (Finset.range (d + 1))
    (fun k ↦ (-1 : ℝ) ^ k * (d.choose k : ℝ))
    (fun k ↦ t - (k : ℝ) * ι)

theorem diffAllowableMeasure_def (d : ℕ) (ι t : ℝ) :
    diffAllowableMeasure d ι t =
      discreteSignedMeasure (Finset.range (d + 1))
        (fun k ↦ (-1 : ℝ) ^ k * (d.choose k : ℝ))
        (fun k ↦ t - (k : ℝ) * ι) := rfl

/-- At order `0`, `diffAllowableMeasure 0 ι t` is the unit Dirac mass at `t`. -/
@[simp] theorem diffAllowableMeasure_zero (ι t : ℝ) :
    diffAllowableMeasure 0 ι t = VectorMeasure.dirac t 1 := by
  simp [diffAllowableMeasure, discreteSignedMeasure]

/-- At order `1`, `diffAllowableMeasure 1 ι t = δ_t - δ_{t - ι}`. -/
theorem diffAllowableMeasure_one (ι t : ℝ) :
    diffAllowableMeasure 1 ι t = VectorMeasure.dirac t 1 - VectorMeasure.dirac (t - ι) 1 := by
  simp [diffAllowableMeasure, discreteSignedMeasure, Finset.sum_range_succ, sub_eq_add_neg]

@[simp] theorem hasCompactSupportSignedMeasure_diffAllowableMeasure (d : ℕ) (ι t : ℝ) :
    HasCompactSupportSignedMeasure (diffAllowableMeasure d ι t) :=
  hasCompactSupportSignedMeasure_discreteSignedMeasure _ _ _

/-- Every function `f : ℝ → E` into a normed additive group is integrable against
`diffAllowableMeasure d ι t`, without any regularity hypothesis. -/
@[simp] theorem integrable_diffAllowableMeasure {E : Type*} [NormedAddCommGroup E] (d : ℕ) (ι t : ℝ)
    (f : ℝ → E) : (diffAllowableMeasure d ι t).Integrable f :=
  integrable_discreteSignedMeasure _ _ _ f

/-- Integrating any Banach-valued function `f : ℝ → E` against `diffAllowableMeasure d ι t`
recovers the backward finite difference `backDiff d ι f t`. -/
@[simp] theorem signedIntegral_diffAllowableMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (d : ℕ) (ι t : ℝ) (f : ℝ → E) :
    signedIntegral (diffAllowableMeasure d ι t) f = backDiff d ι f t := by
  rw [diffAllowableMeasure_def, signedIntegral_discreteSignedMeasure, backDiff_apply]

/-- Shifting `diffAllowableMeasure d ι t` by `h` yields `diffAllowableMeasure d ι (t + h)`. -/
theorem shiftSignedMeasure_diffAllowableMeasure (h : ℝ) (d : ℕ) (ι t : ℝ) :
    shiftSignedMeasure h (diffAllowableMeasure d ι t) = diffAllowableMeasure d ι (t + h) := by
  rw [diffAllowableMeasure_def, shiftSignedMeasure_discreteSignedMeasure, diffAllowableMeasure_def]
  congr 1; ext k; ring

/-- Step recurrence `λ_{Δ_{ι,t}^{d+1}} = λ_{Δ_{ι,t}^d} - λ_{Δ_{ι,t-ι}^d}` for finite-difference
signed measures. -/
theorem diffAllowableMeasure_succ (d : ℕ) (ι t : ℝ) :
    diffAllowableMeasure (d + 1) ι t =
      diffAllowableMeasure d ι t - diffAllowableMeasure d ι (t - ι) := by
  ext s hs
  have h1 := signedIntegral_diffAllowableMeasure (d + 1) ι t (s.indicator fun _ ↦ (1 : ℝ))
  have h2 := signedIntegral_diffAllowableMeasure d ι t (s.indicator fun _ ↦ (1 : ℝ))
  have h3 := signedIntegral_diffAllowableMeasure d ι (t - ι) (s.indicator fun _ ↦ (1 : ℝ))
  have hind (μ : SignedMeasure ℝ) :
      signedIntegral μ (s.indicator fun _ ↦ (1 : ℝ)) = μ s := by
    have hfin : IsFiniteMeasure (μ.variation.restrict s) := by
      have : IsFiniteMeasure μ.variation :=
        SignedMeasure.totalVariation_eq_variation μ ▸ inferInstance
      infer_instance
    simpa [signedIntegral] using
      VectorMeasure.integral_indicator_const (μ := μ) (B := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
        (1 : ℝ) hs
  rw [hind] at h1 h2 h3
  rw [_root_.sub_apply, h1, h2, h3, backDiff_succ]

/-- The finite-difference signed measure `diffAllowableMeasure d ι t` is an allowable measure of
order `d`. -/
theorem isAllowableMeasure_diffAllowableMeasure (d : ℕ) (ι t : ℝ) :
    IsAllowableMeasure d (diffAllowableMeasure d ι t) := by
  refine ⟨hasCompactSupportSignedMeasure_diffAllowableMeasure d ι t, fun p hp ↦ ?_⟩
  rw [signedIntegral_diffAllowableMeasure]
  exact backDiff_poly_eq_zero_of_degree_lt hp ι t

/-- For any nonzero step `ι ≠ 0`, `diffAllowableMeasure d ι t` is not allowable of order `d + 1`. -/
theorem not_isAllowableMeasure_succ_diffAllowableMeasure {d : ℕ} {ι : ℝ} (hι : ι ≠ 0) (t : ℝ) :
    ¬IsAllowableMeasure (d + 1) (diffAllowableMeasure d ι t) := by
  intro h
  have hd := ((isAllowableMeasure_iff_monomial (d + 1) _).mp h).2 d (Nat.lt_succ_self d)
  rw [signedIntegral_diffAllowableMeasure, backDiff_pow_self] at hd
  have hfact : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  exact mul_ne_zero hfact (pow_ne_zero d hι) hd

/-- Strict filtration `Λ_{d+1} ⊂ Λ_d` of allowable signed measures across consecutive orders. -/
theorem allowableMeasures_strictSubset_succ (d : ℕ) :
    allowableMeasures (d + 1) ⊂ allowableMeasures d := by
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨allowableMeasures_subset_of_le (Nat.le_succ d), fun h ↦ ?_⟩
  have hmem : diffAllowableMeasure d 1 0 ∈ allowableMeasures d :=
    isAllowableMeasure_diffAllowableMeasure d 1 0
  rw [← h] at hmem
  exact not_isAllowableMeasure_succ_diffAllowableMeasure one_ne_zero 0 hmem

end DiffAllowableMeasure

end Papers.arxiv_2501_15680

end
