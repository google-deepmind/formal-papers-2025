module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonia Pérez-Díaz, Li-Yong Shen, Xin-Yu Wang,
   R. Magdalena-Benedicto, "Infinity Branches and Asymptotic Analysis of Algebraic Space Curves:
   New Techniques and Applications", arXiv:2503.03390v1, https://arxiv.org/abs/2503.03390v1.
   Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2503_03390.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Examples of Infinity Branches and Generalized Asymptotes

This module formalizes all five worked examples from Sonia Pérez-Díaz, Li-Yong Shen, Xin-Yu Wang,
and R. Magdalena-Benedicto (*Infinity Branches and Asymptotic Analysis of Algebraic Space Curves:
New Techniques and Applications*, `arXiv:2503.03390`) under standard Lean axioms:

* **Examples 1, 2, 3**: the curve `f₁ = -x₃² + 2 x₁ x₂ + x₁ x₃ - x₂ + 2`,
  `f₂ = x₃ - x₁ x₂ + x₂²`, its `x₃`-resultant projection `f^p`, its validity as an algebraic space
  curve and `x₃`-projection, both exact and truncated Puiseux expansions through `z⁻⁴` for all four
  infinity branches `B₁, B₂, B₃, B₄`, their asymptotes, and the triangular linear systems
  `Λ₀, Λ₁`.
* **Example 4**: the space curve with ramified branch of index `4`, verifying the exact triangular
  systems for both branches (including the corrected solution `(b₀, b₁) = (-1, -1)` on branch 1 and
  the corrected `Λ₃, Λ₄` expressions on branch 2) together with proper reparametrization of `Q₂`.
* **Example 5**: the conjugate family over the cubic minimal polynomial `m(μ) = μ³ - 4 μ² + μ - 2`,
  proving `IsValidX3Projection`, the triangular system over `ℚ(μ)`, and verifying that the
  parametrized asymptote vanishes identically on both implicit defining polynomials `g₁` and `g₂`.

## Main declarations

* `ex1F1`, `ex1F2`, `ex1Fp`, `ex1H1`, `ex1H2`, `ex1ElimX3`, `ex1_resultant_eq_fp`,
  `ex1_isValidX3Projection`, `ex1_isAlgebraicSpaceCurve`.
* `ex1HomogAtInf`, `ex1_branch1_trunc` .. `ex1_branch4_trunc`, `ex1_branch1_exact` ..
  `ex1_branch4_exact`.
* `ex3TriangPoly`, `ex3_branch1_triangular` .. `ex3_branch4_unique`, `ex2Asymptote1` ..
  `ex2Asymptote4`.
* `ex4Fp`, `ex4F2`, `ex4_isValidX3Projection`, `ex4_branch1_coeffs`, `ex4_branch1_unique`,
  `ex4_branch2_coeffs`, `ex4_branch2_unique`, `ex4_asymptote2_reparam`.
* `ex5F1`, `ex5F2`, `ex5Fp`, `ex5H1`, `ex5H2`, `ex5MinPoly`, `ex5G1`, `ex5G2`,
  `ex5_isValidX3Projection`, `ex5_triang_coeffs`, `ex5_triang_unique`,
  `ex5_asymptote_eval_G1`, `ex5_asymptote_eval_G2`, `ex5_asymptote_mem_locus`.

## Source correspondence

From `SpacialCurves-Method.tex` (`arXiv:2503.03390`):
* Example 1: `ex1F1` .. `ex1_branch4_exact`.
* Example 2: `ex2Asymptote1` .. `ex2Asymptote4`.
* Example 3: `ex3TriangPoly` .. `ex3_branch4_unique`.
* Example 4: `ex4Fp` .. `ex4_asymptote2_reparam`.
* Example 5: `ex5F1` .. `ex5_asymptote_mem_locus`.
-/

public section

namespace Papers.arxiv_2503_03390

/-! ### Private Algebraic Helpers -/

private lemma mem_spaceCurveLocus_pair {f g : MvPolynomial (Fin 3) ℂ} {x : Fin 3 → ℂ} :
    x ∈ spaceCurveLocus (Ideal.span {f, g}) ↔
      MvPolynomial.eval x f = 0 ∧ MvPolynomial.eval x g = 0 := by
  rw [mem_spaceCurveLocus]
  constructor
  · intro h
    exact ⟨h f (Ideal.subset_span (by simp)), h g (Ideal.subset_span (by simp))⟩
  · rintro ⟨hf, hg⟩ p hp
    rw [Ideal.mem_span_pair] at hp
    rcases hp with ⟨a, b, rfl⟩
    simp [hf, hg]

private lemma coeff_sq_eq (p : Polynomial ℂ) (m : ℕ) :
    (p ^ 2).coeff m = ∑ k ∈ Finset.range (m + 1), p.coeff k * p.coeff (m - k) := by
  rw [sq, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ p.coeff i * p.coeff j) m]

private lemma coeff_X_mul_eq (p : Polynomial ℂ) (m : ℕ) :
    (Polynomial.X * p).coeff m = match m with | 0 => 0 | k + 1 => p.coeff k := by
  cases m <;> simp [Polynomial.coeff_X_mul]

private noncomputable def poly6 (a₀ a₁ a₂ a₃ a₄ a₅ : ℂ) : Polynomial ℂ :=
  Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₂ * Polynomial.X ^ 2 +
    Polynomial.C a₃ * Polynomial.X ^ 3 + Polynomial.C a₄ * Polynomial.X ^ 4 +
    Polynomial.C a₅ * Polynomial.X ^ 5

private noncomputable def poly7 (a₀ a₁ a₂ a₃ a₄ a₅ a₆ : ℂ) : Polynomial ℂ :=
  poly6 a₀ a₁ a₂ a₃ a₄ a₅ + Polynomial.C a₆ * Polynomial.X ^ 6

private lemma coeff_poly6 (a₀ a₁ a₂ a₃ a₄ a₅ : ℂ) (k : ℕ) :
    (poly6 a₀ a₁ a₂ a₃ a₄ a₅).coeff k =
      match k with
      | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃ | 4 => a₄ | 5 => a₅ | _ => 0 := by
  rcases k with _ | _ | _ | _ | _ | _ | k <;>
    simp [poly6, Polynomial.coeff_X, Polynomial.coeff_C]

private lemma coeff_poly7 (a₀ a₁ a₂ a₃ a₄ a₅ a₆ : ℂ) (k : ℕ) :
    (poly7 a₀ a₁ a₂ a₃ a₄ a₅ a₆).coeff k =
      match k with
      | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃ | 4 => a₄ | 5 => a₅ | 6 => a₆ | _ => 0 := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;>
    simp [poly7, coeff_poly6]

private lemma eval₂_coeff_eq_zero_of_degreeOf_lt (p : MvPolynomial (Fin 2) ℂ) {d : ℕ}
    (hd : MvPolynomial.degreeOf 1 p < d) :
    (MvPolynomial.eval₂ Polynomial.C ![0, Polynomial.X] p).coeff d = 0 := by
  rw [MvPolynomial.eval₂_eq', ← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [Polynomial.lcoeff_apply]
  have hm1 : m 1 < d := (MvPolynomial.degreeOf_lt_iff (Nat.zero_lt_of_lt hd)).mp hd m hm
  rw [Fin.prod_univ_two]
  by_cases h0 : m 0 = 0
  · simp [h0, ne_of_gt hm1]
  · simp [zero_pow h0]

private lemma le_degreeOf_one_of_eval₂_coeff_ne (p : MvPolynomial (Fin 2) ℂ) {d : ℕ}
    (h : (MvPolynomial.eval₂ Polynomial.C ![0, Polynomial.X] p).coeff d ≠ 0) :
    d ≤ MvPolynomial.degreeOf 1 p := by
  by_contra hlt
  exact h (eval₂_coeff_eq_zero_of_degreeOf_lt p (Nat.lt_of_not_ge hlt))

/-! ### Part 1: First Worked Curve (Projection, Resultant, Branches, and Asymptotes) -/

/-- First defining polynomial `-x₃² + 2 x₁ x₂ + x₁ x₃ - x₂ + 2`. -/
@[nolint defsWithUnderscore]
noncomputable def ex1F1 : MvPolynomial (Fin 3) ℂ :=
  -(MvPolynomial.X 2) ^ 2 + 2 * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 + 2

/-- Second defining polynomial `x₃ - x₁ x₂ + x₂²`. -/
@[nolint defsWithUnderscore]
noncomputable def ex1F2 : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1 + (MvPolynomial.X 1) ^ 2

/-- Projected plane curve polynomial `f^p(x₁, x₂)` along the `x₃`-axis. -/
@[nolint defsWithUnderscore]
noncomputable def ex1Fp : MvPolynomial (Fin 2) ℂ :=
  -(MvPolynomial.X 0) ^ 2 * (MvPolynomial.X 1) ^ 2 +
    2 * MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 3 - (MvPolynomial.X 1) ^ 4 +
    (MvPolynomial.X 0) ^ 2 * MvPolynomial.X 1 -
    MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 2 +
    2 * MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 1 + 2

/-- Numerator `h₁(x₁, x₂) = x₁ x₂ - x₂²` of the birational lift. -/
@[nolint defsWithUnderscore]
noncomputable def ex1H1 : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 - (MvPolynomial.X 1) ^ 2

/-- Denominator `h₂(x₁, x₂) = 1` of the birational lift. -/
@[nolint defsWithUnderscore]
noncomputable def ex1H2 : MvPolynomial (Fin 2) ℂ := 1

/-- `ex1F1` viewed as a univariate polynomial in `x₃` over `ℂ[x₁, x₂]`. -/
@[nolint defsWithUnderscore]
noncomputable def ex1F1Poly : Polynomial (MvPolynomial (Fin 2) ℂ) :=
  -(Polynomial.X : Polynomial (MvPolynomial (Fin 2) ℂ)) ^ 2 +
    Polynomial.C (MvPolynomial.X 0) * Polynomial.X +
    Polynomial.C (2 * MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 1 + 2)

/-- `ex1F2` viewed as a univariate polynomial in `x₃` over `ℂ[x₁, x₂]`. -/
@[nolint defsWithUnderscore]
noncomputable def ex1F2Poly : Polynomial (MvPolynomial (Fin 2) ℂ) :=
  Polynomial.X + Polynomial.C (-MvPolynomial.X 0 * MvPolynomial.X 1 + (MvPolynomial.X 1) ^ 2)

/-- Elimination polynomial in `(x₁, x₃)` obtained by eliminating `x₂` from `ex1F1` and `ex1F2`. -/
@[nolint defsWithUnderscore]
noncomputable def ex1ElimX3 : MvPolynomial (Fin 2) ℂ :=
  (2 * MvPolynomial.X 0 - 1) ^ 2 * MvPolynomial.X 1 -
    MvPolynomial.X 0 * (2 * MvPolynomial.X 0 - 1) *
      ((MvPolynomial.X 1) ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 1 - 2) +
    ((MvPolynomial.X 1) ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 1 - 2) ^ 2

theorem ex1F1_def : ex1F1 = -(MvPolynomial.X 2) ^ 2 + 2 * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 + 2 := by rw [ex1F1]

theorem ex1F2_def : ex1F2 = MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1 +
    (MvPolynomial.X 1) ^ 2 := by rw [ex1F2]

theorem ex1Fp_def : ex1Fp = -(MvPolynomial.X 0) ^ 2 * (MvPolynomial.X 1) ^ 2 +
    2 * MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 3 - (MvPolynomial.X 1) ^ 4 +
    (MvPolynomial.X 0) ^ 2 * MvPolynomial.X 1 - MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 2 +
    2 * MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 1 + 2 := by rw [ex1Fp]

theorem ex1H1_def : ex1H1 = MvPolynomial.X 0 * MvPolynomial.X 1 - (MvPolynomial.X 1) ^ 2 := by
  rw [ex1H1]

theorem ex1H2_def : ex1H2 = 1 := by rw [ex1H2]

theorem ex1F1Poly_eval₂ :
    Polynomial.eval₂ (MvPolynomial.rename (R := ℂ) (![0, 1] : Fin 2 → Fin 3)).toRingHom
      (MvPolynomial.X 2) ex1F1Poly = ex1F1 := by
  simp only [ex1F1Poly, ex1F1, Polynomial.eval₂_add, Polynomial.eval₂_neg, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_add, map_sub, map_mul,
    map_ofNat, MvPolynomial.rename_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem ex1F2Poly_eval₂ :
    Polynomial.eval₂ (MvPolynomial.rename (R := ℂ) (![0, 1] : Fin 2 → Fin 3)).toRingHom
      (MvPolynomial.X 2) ex1F2Poly = ex1F2 := by
  simp only [ex1F2Poly, ex1F2, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_add, map_neg, map_mul,
    map_pow, MvPolynomial.rename_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Exact Euclidean division remainder identity `rem_{x₃}(f₁, f₂) = f^p`. -/
theorem ex1_rem_identity :
    ex1F1 =
      (-MvPolynomial.X 2 + MvPolynomial.X 0 - MvPolynomial.X 0 * MvPolynomial.X 1 +
          (MvPolynomial.X 1) ^ 2) * ex1F2 +
        MvPolynomial.rename ![0, 1] ex1Fp := by
  simp only [ex1F1, ex1F2, ex1Fp, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat,
    MvPolynomial.rename_X]
  change -(MvPolynomial.X 2) ^ 2 + 2 * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 + 2 =
    (-MvPolynomial.X 2 + MvPolynomial.X 0 - MvPolynomial.X 0 * MvPolynomial.X 1 +
        (MvPolynomial.X 1) ^ 2) *
      (MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1 + (MvPolynomial.X 1) ^ 2) +
    (-(MvPolynomial.X 0) ^ 2 * (MvPolynomial.X 1) ^ 2 +
      2 * MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 3 - (MvPolynomial.X 1) ^ 4 +
      (MvPolynomial.X 0) ^ 2 * MvPolynomial.X 1 - MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 2 +
      2 * MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 1 + 2)
  ring

/-- The resultant of `ex1F1` and `ex1F2` with respect to `x₃` equals `ex1Fp`. -/
theorem ex1_resultant_eq_fp : Polynomial.resultant ex1F1Poly ex1F2Poly = ex1Fp := by
  have h10 : ex1F1Poly.coeff 0 =
      2 * MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 1 + 2 := by
    simp only [ex1F1Poly, Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  have h11 : ex1F1Poly.coeff 1 = MvPolynomial.X 0 := by
    simp only [ex1F1Poly, Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  have h12 : ex1F1Poly.coeff 2 = -1 := by
    simp only [ex1F1Poly, Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  have h20 : ex1F2Poly.coeff 0 =
      -MvPolynomial.X 0 * MvPolynomial.X 1 + (MvPolynomial.X 1) ^ 2 := by
    simp only [ex1F2Poly, Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have h21 : ex1F2Poly.coeff 1 = 1 := by
    simp only [ex1F2Poly, Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hdeg1 : ex1F1Poly.natDegree = 2 := by
    apply le_antisymm
    · rw [ex1F1Poly]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · rw [Polynomial.natDegree_neg, Polynomial.natDegree_X_pow]
        · exact (Polynomial.natDegree_C_mul_le _ _).trans
            (by rw [Polynomial.natDegree_X]; exact Nat.le_succ 1)
      · rw [Polynomial.natDegree_C]; exact Nat.zero_le 2
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [h12]
      exact neg_ne_zero.mpr one_ne_zero
  have hdeg2 : ex1F2Poly.natDegree = 1 := by
    apply le_antisymm
    · rw [ex1F2Poly]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [Polynomial.natDegree_X]
      · rw [Polynomial.natDegree_C]; exact Nat.zero_le 1
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [h21]
      exact one_ne_zero
  rw [Polynomial.resultant, hdeg1, hdeg2, Matrix.det_fin_three]
  simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases, Set.mem_Icc, ex1Fp]
  norm_num
  rw [h10, h11, h12, h20, h21]
  ring

/-- The projection `(ex1Fp, ex1H1, ex1H2)` is a valid `x₃`-projection of `V(ex1F1, ex1F2)`. -/
theorem ex1_isValidX3Projection :
    IsValidX3Projection (Ideal.span {ex1F1, ex1F2}) ex1Fp ex1H1 ex1H2 := by
  rw [isValidX3Projection_iff]
  have hrem : ∀ x : Fin 3 → ℂ,
      MvPolynomial.eval x ex1F1 =
        (-x 2 + x 0 - x 0 * x 1 + x 1 ^ 2) * MvPolynomial.eval x ex1F2 +
          MvPolynomial.eval ![x 0, x 1] ex1Fp := by
    intro x
    have h := congrArg (MvPolynomial.eval x) ex1_rem_identity
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, MvPolynomial.eval_X,
      MvPolynomial.eval_rename] at h
    have hx : x ∘ (![0, 1] : Fin 2 → Fin 3) = ![x 0, x 1] := by
      funext i; fin_cases i <;> rfl
    rw [hx] at h
    exact h
  have hf2 : ∀ x : Fin 3 → ℂ,
      MvPolynomial.eval x ex1F2 =
        MvPolynomial.eval ![x 0, x 1] ex1H2 * x 2 - MvPolynomial.eval ![x 0, x 1] ex1H1 := by
    intro x
    simp only [ex1F2, ex1H1, ex1H2, map_add, map_sub, map_mul, map_pow, map_one,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  constructor
  · intro x hx
    rw [mem_spaceCurveLocus_pair] at hx
    rw [mem_planeCurveLocus]
    have h2 : MvPolynomial.eval ![x 0, x 1] ex1H2 * x 2 -
        MvPolynomial.eval ![x 0, x 1] ex1H1 = 0 := by
      rw [← hf2 x, hx.2]
    refine ⟨?_, h2⟩
    have h1 := hrem x
    rw [hx.1, hx.2, mul_zero, zero_add] at h1
    exact h1.symm
  · intro x hfp _ hlft
    rw [mem_planeCurveLocus] at hfp
    rw [mem_spaceCurveLocus_pair]
    have hx2 : MvPolynomial.eval x ex1F2 = 0 := by rw [hf2 x, hlft]
    refine ⟨?_, hx2⟩
    rw [hrem x, hx2, hfp, mul_zero, add_zero]

/-- The `x₂`-elimination polynomial `ex1ElimX3` belongs to the ideal `⟨ex1F1, ex1F2⟩`. -/
theorem ex1ElimX3_mem_ideal :
    MvPolynomial.rename ![0, 2] ex1ElimX3 ∈ Ideal.span {ex1F1, ex1F2} := by
  rw [Ideal.mem_span_pair]
  refine ⟨-(ex1F1 + 2 * ((MvPolynomial.X 2) ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 2 - 2) -
      MvPolynomial.X 0 * (2 * MvPolynomial.X 0 - 1)), (2 * MvPolynomial.X 0 - 1) ^ 2, ?_⟩
  simp only [ex1ElimX3, ex1F1, ex1F2, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
    MvPolynomial.rename_X]
  change _ = (2 * MvPolynomial.X 0 - 1) ^ 2 * MvPolynomial.X 2 -
    MvPolynomial.X 0 * (2 * MvPolynomial.X 0 - 1) *
      ((MvPolynomial.X 2) ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 2 - 2) +
    ((MvPolynomial.X 2) ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 2 - 2) ^ 2
  ring

/-- `ex1Fp` has exact degree `4` in `x₂`. -/
theorem ex1Fp_degreeOf_one : MvPolynomial.degreeOf 1 ex1Fp = 4 := by
  apply le_antisymm
  · rw [ex1Fp]
    have h0 : MvPolynomial.degreeOf 1 (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) = 0 := by
      simp [MvPolynomial.degreeOf_X]
    have h1 : MvPolynomial.degreeOf 1 (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) = 1 :=
      MvPolynomial.degreeOf_X_self 1
    have hle := MvPolynomial.degreeOf_add_le (R := ℂ) (σ := Fin 2) 1
    have hsle := MvPolynomial.degreeOf_sub_le (R := ℂ) (σ := Fin 2) 1
    have hmle := MvPolynomial.degreeOf_mul_le (R := ℂ) (σ := Fin 2) 1
    have hple := MvPolynomial.degreeOf_pow_le (R := ℂ) (σ := Fin 2) 1
    have h2 : MvPolynomial.degreeOf 1 (2 : MvPolynomial (Fin 2) ℂ) = 0 := by
      rw [← map_ofNat MvPolynomial.C 2]
      exact MvPolynomial.degreeOf_C 2 1
    refine (hle _ _).trans (max_le ?_ (by omega))
    refine (hsle _ _).trans (max_le ?_ (by omega))
    refine (hle _ _).trans (max_le ?_ ?_)
    · refine (hsle _ _).trans (max_le ?_ ?_)
      · refine (hle _ _).trans (max_le ?_ ?_)
        · refine (hsle _ _).trans (max_le ?_ ?_)
          · refine (hle _ _).trans (max_le ?_ ?_)
            · rw [neg_mul, MvPolynomial.degreeOf_neg]
              have ha := hmle ((MvPolynomial.X 0) ^ 2) ((MvPolynomial.X 1) ^ 2)
              have hb := hple (MvPolynomial.X 0) 2
              have hc := hple (MvPolynomial.X 1) 2
              omega
            · have ha := hmle (2 * MvPolynomial.X 0) ((MvPolynomial.X 1) ^ 3)
              have hb := hmle 2 (MvPolynomial.X 0)
              have hc := hple (MvPolynomial.X 1) 3
              omega
          · have ha := hple (MvPolynomial.X 1) 4; omega
        · have ha := hmle ((MvPolynomial.X 0) ^ 2) (MvPolynomial.X 1)
          have hb := hple (MvPolynomial.X 0) 2; omega
      · have ha := hmle (MvPolynomial.X 0) ((MvPolynomial.X 1) ^ 2)
        have hb := hple (MvPolynomial.X 1) 2; omega
    · have ha := hmle (2 * MvPolynomial.X 0) (MvPolynomial.X 1)
      have hb := hmle 2 (MvPolynomial.X 0); omega
  · apply le_degreeOf_one_of_eval₂_coeff_ne ex1Fp
    have hev : MvPolynomial.eval₂ Polynomial.C ![0, Polynomial.X] ex1Fp =
        -Polynomial.X ^ 4 - Polynomial.X + 2 := by
      rw [← MvPolynomial.coe_eval₂Hom]
      simp only [ex1Fp, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat,
        MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hev]
    simp [Polynomial.coeff_X]

/-- `ex1ElimX3` has exact degree `4` in `x₃`. -/
theorem ex1ElimX3_degreeOf_one : MvPolynomial.degreeOf 1 ex1ElimX3 = 4 := by
  apply le_antisymm
  · rw [ex1ElimX3]
    have h0 : MvPolynomial.degreeOf 1 (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) = 0 := by
      simp [MvPolynomial.degreeOf_X]
    have h1 : MvPolynomial.degreeOf 1 (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) = 1 :=
      MvPolynomial.degreeOf_X_self 1
    have hle := MvPolynomial.degreeOf_add_le (R := ℂ) (σ := Fin 2) 1
    have hsle := MvPolynomial.degreeOf_sub_le (R := ℂ) (σ := Fin 2) 1
    have hmle := MvPolynomial.degreeOf_mul_le (R := ℂ) (σ := Fin 2) 1
    have hple := MvPolynomial.degreeOf_pow_le (R := ℂ) (σ := Fin 2) 1
    have h2 : MvPolynomial.degreeOf 1 (2 : MvPolynomial (Fin 2) ℂ) = 0 := by
      rw [← map_ofNat MvPolynomial.C 2]
      exact MvPolynomial.degreeOf_C 2 1
    have h1c : MvPolynomial.degreeOf 1 (1 : MvPolynomial (Fin 2) ℂ) = 0 :=
      MvPolynomial.degreeOf_one 1
    have h2x1 :
        MvPolynomial.degreeOf 1 (2 * MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℂ) = 0 := by
      have ha := hsle (2 * MvPolynomial.X 0) 1
      have hb := hmle 2 (MvPolynomial.X 0); omega
    have hS : MvPolynomial.degreeOf 1
        ((MvPolynomial.X 1) ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 1 - 2 :
          MvPolynomial (Fin 2) ℂ) ≤ 2 := by
      have ha := hsle ((MvPolynomial.X 1) ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 1) 2
      have hb := hsle ((MvPolynomial.X 1) ^ 2) (MvPolynomial.X 0 * MvPolynomial.X 1)
      have hc := hple (MvPolynomial.X 1) 2
      have hd := hmle (MvPolynomial.X 0) (MvPolynomial.X 1); omega
    refine (hle _ _).trans (max_le ?_ ?_)
    · refine (hsle _ _).trans (max_le ?_ ?_)
      · have ha := hmle ((2 * MvPolynomial.X 0 - 1) ^ 2) (MvPolynomial.X 1)
        have hb := hple (2 * MvPolynomial.X 0 - 1) 2; omega
      · have ha := hmle (MvPolynomial.X 0 * (2 * MvPolynomial.X 0 - 1))
          ((MvPolynomial.X 1) ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 1 - 2)
        have hb := hmle (MvPolynomial.X 0) (2 * MvPolynomial.X 0 - 1); omega
    · have ha := hple ((MvPolynomial.X 1) ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 1 - 2) 2
      omega
  · apply le_degreeOf_one_of_eval₂_coeff_ne ex1ElimX3
    have hev : MvPolynomial.eval₂ Polynomial.C ![0, Polynomial.X] ex1ElimX3 =
        Polynomial.X ^ 4 - 4 * Polynomial.X ^ 2 + Polynomial.X + 4 := by
      rw [← MvPolynomial.coe_eval₂Hom]
      simp only [ex1ElimX3, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
        MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hev]
    simp [Polynomial.coeff_X]

/-- The ideal `⟨ex1F1, ex1F2⟩` defines a valid algebraic space curve. -/
theorem ex1_isAlgebraicSpaceCurve :
    IsAlgebraicSpaceCurve (Ideal.span {ex1F1, ex1F2}) := by
  rw [isAlgebraicSpaceCurve_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Infinite locus: for each n : ℕ, solve ex1Fp(x, n + 2) = 0 (quadratic in x).
    have hex : ∀ n : ℕ, ∃ x : ℂ,
        ![x, (n : ℂ) + 2, x * ((n : ℂ) + 2) - ((n : ℂ) + 2) ^ 2] ∈
          spaceCurveLocus (Ideal.span {ex1F1, ex1F2}) := by
      intro n
      set y : ℂ := (n : ℂ) + 2
      set q : Polynomial ℂ :=
        Polynomial.C (-y ^ 2 + y) * Polynomial.X ^ 2 +
          Polynomial.C (2 * y ^ 3 - y ^ 2 + 2 * y) * Polynomial.X +
          Polynomial.C (-y ^ 4 - y + 2)
      have ha : -y ^ 2 + y ≠ 0 := by
        have hfac : -y ^ 2 + y = -(y * (y - 1)) := by ring
        rw [hfac, neg_ne_zero]
        apply mul_ne_zero
        · have hy : y = ((n + 2 : ℕ) : ℂ) := by simp [y]
          rw [hy]
          exact Nat.cast_ne_zero.mpr (by omega)
        · have hy1 : y - 1 = ((n + 1 : ℕ) : ℂ) := by simp [y]; ring
          rw [hy1]
          exact Nat.cast_ne_zero.mpr (by omega)
      have hdeg : q.degree ≠ 0 := by
        have h2 : 2 ≤ q.natDegree := by
          apply Polynomial.le_natDegree_of_ne_zero
          have hq2 : q.coeff 2 = -y ^ 2 + y := by
            simp only [q, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
              Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
            norm_num
          rw [hq2]
          exact ha
        intro h0
        have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
        omega
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_root q hdeg
      refine ⟨x, ?_⟩
      have hproj := (isValidX3Projection_iff _ _ _ _).mp ex1_isValidX3Projection
      refine hproj.2 ![x, y, x * y - y ^ 2] ?_ ?_ ?_
      · rw [mem_planeCurveLocus]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have heval : MvPolynomial.eval ![x, y] ex1Fp = q.eval x := by
          simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X]
          simp only [ex1Fp, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat,
            MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        rw [heval, hx]
      · simp [ex1H2]
      · simp only [ex1H1, ex1H2, map_sub, map_mul, map_pow, map_one, MvPolynomial.eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons]
        ring
    choose xf hxf using hex
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦
      ![xf n, (n : ℂ) + 2, xf n * ((n : ℂ) + 2) - ((n : ℂ) + 2) ^ 2]) ?_ hxf
    intro m n hmn
    have h1 := congrFun hmn 1
    simp only [Matrix.cons_val_one] at h1
    exact Nat.cast_injective (add_right_cancel h1)
  · -- Contains no vertical plane x₁ = c.
    intro c hsub
    have hmem : ![c, 0, 1] ∈ spaceCurveLocus (Ideal.span {ex1F1, ex1F2}) := hsub rfl
    rw [mem_spaceCurveLocus_pair] at hmem
    have h2 := hmem.2
    simp only [ex1F2, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h2
    norm_num at h2
  · -- Elimination polynomial in (x₁, x₂): ex1Fp.
    refine ⟨ex1Fp, ?_, by rw [ex1Fp_degreeOf_one]; omega⟩
    rw [Ideal.mem_span_pair]
    refine ⟨1, -(-MvPolynomial.X 2 + MvPolynomial.X 0 - MvPolynomial.X 0 * MvPolynomial.X 1 +
      (MvPolynomial.X 1) ^ 2), ?_⟩
    linear_combination ex1_rem_identity
  · -- Elimination polynomial in (x₁, x₃): ex1ElimX3.
    exact ⟨ex1ElimX3, ex1ElimX3_mem_ideal, by rw [ex1ElimX3_degreeOf_one]; omega⟩

/-! ### Puiseux Expansions Through `w⁵` (`z⁻⁴`) for All Four Branches of `ex1Fp` -/

/-- Homogenized equation at infinity `G(w, φ) = w⁴ · ex1Fp(w⁻¹, φ / w)` in `Polynomial ℂ`. -/
@[nolint defsWithUnderscore]
noncomputable def ex1HomogAtInf (φ : Polynomial ℂ) : Polynomial ℂ :=
  -φ ^ 2 + 2 * φ ^ 3 - φ ^ 4 + Polynomial.X * φ - Polynomial.X * φ ^ 2 +
    2 * Polynomial.X ^ 2 * φ - Polynomial.X ^ 3 * φ + 2 * Polynomial.X ^ 4

theorem ex1HomogAtInf_def (φ : Polynomial ℂ) :
    ex1HomogAtInf φ = -φ ^ 2 + 2 * φ ^ 3 - φ ^ 4 + Polynomial.X * φ - Polynomial.X * φ ^ 2 +
      2 * Polynomial.X ^ 2 * φ - Polynomial.X ^ 3 * φ + 2 * Polynomial.X ^ 4 := by
  rw [ex1HomogAtInf]

/-- Evaluation identity linking `ex1HomogAtInf φ` to `w⁴ * ex1Fp(w⁻¹, φ(w) / w)`. -/
theorem ex1HomogAtInf_eval (φ : Polynomial ℂ) {w : ℂ} (hw : w ≠ 0) :
    (ex1HomogAtInf φ).eval w = w ^ 4 * MvPolynomial.eval ![w⁻¹, φ.eval w / w] ex1Fp := by
  simp only [ex1HomogAtInf, ex1Fp, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat,
    map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hw]

private lemma ex1HomogAtInf_dvd_X_pow {n : ℕ} (hn : n ≤ 6) (φ ψ : Polynomial ℂ)
    (h₁ : ∀ m < 7, (φ - φ ^ 2).coeff m = (Polynomial.X * ψ).coeff m)
    (h₂ : ∀ m < n, (-ψ ^ 2 + ψ + (2 - Polynomial.X) * φ + 2 * Polynomial.X ^ 2).coeff m = 0) :
    ∀ k < n + 2, (ex1HomogAtInf φ).coeff k = 0 := by
  have hd₁ : Polynomial.X ^ 7 ∣ (φ - φ ^ 2) - Polynomial.X * ψ := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, h₁ d hd, sub_self]
  have hd₂ : Polynomial.X ^ n ∣
      -ψ ^ 2 + ψ + (2 - Polynomial.X) * φ + 2 * Polynomial.X ^ 2 := by
    rw [Polynomial.X_pow_dvd_iff]
    exact h₂
  rcases hd₁ with ⟨R₁, hR₁⟩
  rcases hd₂ with ⟨R₂, hR₂⟩
  have hu : φ - φ ^ 2 = Polynomial.X * ψ + Polynomial.X ^ 7 * R₁ := eq_add_of_sub_eq' hR₁
  have hfac : ex1HomogAtInf φ =
      -(φ - φ ^ 2) ^ 2 + Polynomial.X * (φ - φ ^ 2) +
        (2 * Polynomial.X ^ 2 - Polynomial.X ^ 3) * φ + 2 * Polynomial.X ^ 4 := by
    rw [ex1HomogAtInf_def]; ring
  have hdiv : Polynomial.X ^ (n + 2) ∣ ex1HomogAtInf φ := by
    rw [hfac, hu]
    have halg :
        -(Polynomial.X * ψ + Polynomial.X ^ 7 * R₁) ^ 2 +
          Polynomial.X * (Polynomial.X * ψ + Polynomial.X ^ 7 * R₁) +
          (2 * Polynomial.X ^ 2 - Polynomial.X ^ 3) * φ + 2 * Polynomial.X ^ 4 =
        Polynomial.X ^ 2 * (-ψ ^ 2 + ψ + (2 - Polynomial.X) * φ + 2 * Polynomial.X ^ 2) +
          Polynomial.X ^ 8 * (R₁ - 2 * ψ * R₁ - Polynomial.X ^ 6 * R₁ ^ 2) := by ring
    rw [halg, hR₂]
    have hpow : (Polynomial.X : Polynomial ℂ) ^ 8 =
        Polynomial.X ^ (n + 2) * Polynomial.X ^ (6 - n) := by
      rw [← pow_add]; congr 1; omega
    refine ⟨R₂ + Polynomial.X ^ (6 - n) * (R₁ - 2 * ψ * R₁ - Polynomial.X ^ 6 * R₁ ^ 2), ?_⟩
    rw [hpow, pow_add]; ring
  exact Polynomial.X_pow_dvd_iff.mp hdiv

/-- Degree-5 truncation of `φ₂` for branch `B₁`. -/
@[nolint defsWithUnderscore]
noncomputable def ex1Phi2B1 : Polynomial ℂ :=
  poly6 1 (-2) (-7 / 3) (-221 / 27) (-7832 / 243) (-309034 / 2187)

/-- Degree-6 extension of `φ₂` for branch `B₁` (including the `w⁶` coefficient). -/
@[nolint defsWithUnderscore]
noncomputable def ex1Phi2ExtB1 : Polynomial ℂ :=
  poly7 1 (-2) (-7 / 3) (-221 / 27) (-7832 / 243) (-309034 / 2187) (-13107413 / 19683)

/-- Exact degree-5 truncation of `φ₃` for branch `B₁`. -/
@[nolint defsWithUnderscore]
noncomputable def ex1Phi3ExactB1 : Polynomial ℂ :=
  poly6 2 (-5 / 3) (-31 / 27) (-1447 / 243) (-56456 / 2187) (-2297014 / 19683)

/-- Truncated-substitution degree-5 `φ₃` for branch `B₁` (omitting `w⁶` in `φ₂`). -/
@[nolint defsWithUnderscore]
noncomputable def ex1Phi3TruncB1 : Polynomial ℂ :=
  poly6 2 (-5 / 3) (-31 / 27) (-1447 / 243) (-56456 / 2187) (-1711603 / 2187)

/-- Degree-5 truncation of `φ₂` for branch `B₂`. -/
@[nolint defsWithUnderscore]
noncomputable def ex1Phi2B2 : Polynomial ℂ :=
  poly6 1 1 (-2 / 3) (32 / 27) (-430 / 243) (7228 / 2187)

/-- Degree-6 extension of `φ₂` for branch `B₂`. -/
@[nolint defsWithUnderscore]
noncomputable def ex1Phi2ExtB2 : Polynomial ℂ :=
  poly7 1 1 (-2 / 3) (32 / 27) (-430 / 243) (7228 / 2187) (-139246 / 19683)

/-- Exact degree-5 truncation of `φ₃` for branch `B₂`. -/
@[nolint defsWithUnderscore]
noncomputable def ex1Phi3ExactB2 : Polynomial ℂ :=
  poly6 (-1) (-1 / 3) (4 / 27) (-254 / 243) (3968 / 2187) (-64946 / 19683)

/-- Truncated-substitution degree-5 `φ₃` for branch `B₂`. -/
@[nolint defsWithUnderscore]
noncomputable def ex1Phi3TruncB2 : Polynomial ℂ :=
  poly6 (-1) (-1 / 3) (4 / 27) (-254 / 243) (3968 / 2187) (-22688 / 2187)

/-- Degree-5 truncation of `φ₂` for branch `B₃`. -/
@[nolint defsWithUnderscore]
noncomputable def ex1Phi2B3 : Polynomial ℂ := poly6 0 0 0 (-2) 4 (-6)

/-- Degree-6 extension of `φ₂` for branch `B₃`. -/
@[nolint defsWithUnderscore]
noncomputable def ex1Phi2ExtB3 : Polynomial ℂ := poly7 0 0 0 (-2) 4 (-6) 4

/-- Exact degree-5 truncation of `φ₃` for branch `B₃`. -/
@[nolint defsWithUnderscore]
noncomputable def ex1Phi3ExactB3 : Polynomial ℂ := poly6 0 0 (-2) 4 (-6) 0

/-- Truncated-substitution degree-5 `φ₃` for branch `B₃`. -/
@[nolint defsWithUnderscore]
noncomputable def ex1Phi3TruncB3 : Polynomial ℂ := poly6 0 0 (-2) 4 (-6) (-4)

/-- Degree-5 truncation of `φ₂` for branch `B₄`. -/
@[nolint defsWithUnderscore]
noncomputable def ex1Phi2B4 : Polynomial ℂ := poly6 0 1 3 9 30 144

/-- Degree-6 extension of `φ₂` for branch `B₄`. -/
@[nolint defsWithUnderscore]
noncomputable def ex1Phi2ExtB4 : Polynomial ℂ := poly7 0 1 3 9 30 144 669

/-- Exact degree-5 truncation of `φ₃` for branch `B₄`. -/
@[nolint defsWithUnderscore]
noncomputable def ex1Phi3ExactB4 : Polynomial ℂ := poly6 1 2 3 3 30 120

/-- Truncated-substitution degree-5 `φ₃` for branch `B₄`. -/
@[nolint defsWithUnderscore]
noncomputable def ex1Phi3TruncB4 : Polynomial ℂ := poly6 1 2 3 3 30 (-549)

/-- Branch `B₁` truncated at `w⁵`: `G(w, φ₂) = O(w⁷)` and lift gives `-1711603/2187` at `w⁵`. -/
theorem ex1_branch1_trunc :
    (∀ k < 7, (ex1HomogAtInf ex1Phi2B1).coeff k = 0) ∧
      (ex1Phi2B1 - ex1Phi2B1 ^ 2).coeff 0 = 0 ∧
      (∀ k < 6, (ex1Phi2B1 - ex1Phi2B1 ^ 2).coeff (k + 1) = ex1Phi3TruncB1.coeff k) := by
  have h₁ : ∀ m < 7, (ex1Phi2B1 - ex1Phi2B1 ^ 2).coeff m =
      (Polynomial.X * ex1Phi3TruncB1).coeff m := by
    intro m hm
    rw [Polynomial.coeff_sub, coeff_sq_eq, coeff_X_mul_eq]
    interval_cases m <;>
      simp [ex1Phi2B1, ex1Phi3TruncB1, coeff_poly6, Finset.sum_range_succ] <;> norm_num
  have h₂ : ∀ m < 5, (-ex1Phi3TruncB1 ^ 2 + ex1Phi3TruncB1 +
      (2 - Polynomial.X) * ex1Phi2B1 + 2 * Polynomial.X ^ 2).coeff m = 0 := by
    intro m hm
    have heq : (2 - Polynomial.X) * ex1Phi2B1 = 2 * ex1Phi2B1 - Polynomial.X * ex1Phi2B1 := by ring
    rw [heq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
      Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow, coeff_sq_eq, coeff_X_mul_eq]
    interval_cases m <;>
      simp [ex1Phi2B1, ex1Phi3TruncB1, coeff_poly6, Finset.sum_range_succ] <;> norm_num
  refine ⟨ex1HomogAtInf_dvd_X_pow (by omega) _ _ h₁ h₂, ?_, ?_⟩
  · simpa [coeff_X_mul_eq] using h₁ 0 (by omega)
  · intro k hk; simpa [coeff_X_mul_eq] using h₁ (k + 1) (by omega)

/-- Branch `B₁` extended to `w⁶`: `G(w, φ₂) = O(w⁸)` and exact `w⁵` lift is `-2297014/19683`. -/
theorem ex1_branch1_exact :
    (∀ k < 8, (ex1HomogAtInf ex1Phi2ExtB1).coeff k = 0) ∧
      (ex1Phi2ExtB1 - ex1Phi2ExtB1 ^ 2).coeff 0 = 0 ∧
      (∀ k < 6, (ex1Phi2ExtB1 - ex1Phi2ExtB1 ^ 2).coeff (k + 1) = ex1Phi3ExactB1.coeff k) := by
  have h₁ : ∀ m < 7, (ex1Phi2ExtB1 - ex1Phi2ExtB1 ^ 2).coeff m =
      (Polynomial.X * ex1Phi3ExactB1).coeff m := by
    intro m hm
    rw [Polynomial.coeff_sub, coeff_sq_eq, coeff_X_mul_eq]
    interval_cases m <;>
      simp [ex1Phi2ExtB1, ex1Phi3ExactB1, coeff_poly6, coeff_poly7, Finset.sum_range_succ] <;>
      norm_num
  have h₂ : ∀ m < 6, (-ex1Phi3ExactB1 ^ 2 + ex1Phi3ExactB1 +
      (2 - Polynomial.X) * ex1Phi2ExtB1 + 2 * Polynomial.X ^ 2).coeff m = 0 := by
    intro m hm
    have heq : (2 - Polynomial.X) * ex1Phi2ExtB1 =
        2 * ex1Phi2ExtB1 - Polynomial.X * ex1Phi2ExtB1 := by ring
    rw [heq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
      Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow, coeff_sq_eq, coeff_X_mul_eq]
    interval_cases m <;>
      simp [ex1Phi2ExtB1, ex1Phi3ExactB1, coeff_poly6, coeff_poly7, Finset.sum_range_succ] <;>
      norm_num
  refine ⟨ex1HomogAtInf_dvd_X_pow (by omega) _ _ h₁ h₂, ?_, ?_⟩
  · simpa [coeff_X_mul_eq] using h₁ 0 (by omega)
  · intro k hk; simpa [coeff_X_mul_eq] using h₁ (k + 1) (by omega)

/-- Branch `B₂` truncated at `w⁵`: `G(w, φ₂) = O(w⁷)` and lift gives `-22688/2187` at `w⁵`. -/
theorem ex1_branch2_trunc :
    (∀ k < 7, (ex1HomogAtInf ex1Phi2B2).coeff k = 0) ∧
      (ex1Phi2B2 - ex1Phi2B2 ^ 2).coeff 0 = 0 ∧
      (∀ k < 6, (ex1Phi2B2 - ex1Phi2B2 ^ 2).coeff (k + 1) = ex1Phi3TruncB2.coeff k) := by
  have h₁ : ∀ m < 7, (ex1Phi2B2 - ex1Phi2B2 ^ 2).coeff m =
      (Polynomial.X * ex1Phi3TruncB2).coeff m := by
    intro m hm
    rw [Polynomial.coeff_sub, coeff_sq_eq, coeff_X_mul_eq]
    interval_cases m <;>
      simp [ex1Phi2B2, ex1Phi3TruncB2, coeff_poly6, Finset.sum_range_succ] <;> norm_num
  have h₂ : ∀ m < 5, (-ex1Phi3TruncB2 ^ 2 + ex1Phi3TruncB2 +
      (2 - Polynomial.X) * ex1Phi2B2 + 2 * Polynomial.X ^ 2).coeff m = 0 := by
    intro m hm
    have heq : (2 - Polynomial.X) * ex1Phi2B2 = 2 * ex1Phi2B2 - Polynomial.X * ex1Phi2B2 := by ring
    rw [heq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
      Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow, coeff_sq_eq, coeff_X_mul_eq]
    interval_cases m <;>
      simp [ex1Phi2B2, ex1Phi3TruncB2, coeff_poly6, Finset.sum_range_succ] <;> norm_num
  refine ⟨ex1HomogAtInf_dvd_X_pow (by omega) _ _ h₁ h₂, ?_, ?_⟩
  · simpa [coeff_X_mul_eq] using h₁ 0 (by omega)
  · intro k hk; simpa [coeff_X_mul_eq] using h₁ (k + 1) (by omega)

/-- Branch `B₂` extended to `w⁶`: `G(w, φ₂) = O(w⁸)` and exact `w⁵` lift is `-64946/19683`. -/
theorem ex1_branch2_exact :
    (∀ k < 8, (ex1HomogAtInf ex1Phi2ExtB2).coeff k = 0) ∧
      (ex1Phi2ExtB2 - ex1Phi2ExtB2 ^ 2).coeff 0 = 0 ∧
      (∀ k < 6, (ex1Phi2ExtB2 - ex1Phi2ExtB2 ^ 2).coeff (k + 1) = ex1Phi3ExactB2.coeff k) := by
  have h₁ : ∀ m < 7, (ex1Phi2ExtB2 - ex1Phi2ExtB2 ^ 2).coeff m =
      (Polynomial.X * ex1Phi3ExactB2).coeff m := by
    intro m hm
    rw [Polynomial.coeff_sub, coeff_sq_eq, coeff_X_mul_eq]
    interval_cases m <;>
      simp [ex1Phi2ExtB2, ex1Phi3ExactB2, coeff_poly6, coeff_poly7, Finset.sum_range_succ] <;>
      norm_num
  have h₂ : ∀ m < 6, (-ex1Phi3ExactB2 ^ 2 + ex1Phi3ExactB2 +
      (2 - Polynomial.X) * ex1Phi2ExtB2 + 2 * Polynomial.X ^ 2).coeff m = 0 := by
    intro m hm
    have heq : (2 - Polynomial.X) * ex1Phi2ExtB2 =
        2 * ex1Phi2ExtB2 - Polynomial.X * ex1Phi2ExtB2 := by ring
    rw [heq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
      Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow, coeff_sq_eq, coeff_X_mul_eq]
    interval_cases m <;>
      simp [ex1Phi2ExtB2, ex1Phi3ExactB2, coeff_poly6, coeff_poly7, Finset.sum_range_succ] <;>
      norm_num
  refine ⟨ex1HomogAtInf_dvd_X_pow (by omega) _ _ h₁ h₂, ?_, ?_⟩
  · simpa [coeff_X_mul_eq] using h₁ 0 (by omega)
  · intro k hk; simpa [coeff_X_mul_eq] using h₁ (k + 1) (by omega)

/-- Branch `B₃` truncated at `w⁵`: `G(w, φ₂) = O(w⁷)` and lift gives `-4` at `w⁵`. -/
theorem ex1_branch3_trunc :
    (∀ k < 7, (ex1HomogAtInf ex1Phi2B3).coeff k = 0) ∧
      (ex1Phi2B3 - ex1Phi2B3 ^ 2).coeff 0 = 0 ∧
      (∀ k < 6, (ex1Phi2B3 - ex1Phi2B3 ^ 2).coeff (k + 1) = ex1Phi3TruncB3.coeff k) := by
  have h₁ : ∀ m < 7, (ex1Phi2B3 - ex1Phi2B3 ^ 2).coeff m =
      (Polynomial.X * ex1Phi3TruncB3).coeff m := by
    intro m hm
    rw [Polynomial.coeff_sub, coeff_sq_eq, coeff_X_mul_eq]
    interval_cases m <;>
      simp [ex1Phi2B3, ex1Phi3TruncB3, coeff_poly6, Finset.sum_range_succ]
    norm_num
  have h₂ : ∀ m < 5, (-ex1Phi3TruncB3 ^ 2 + ex1Phi3TruncB3 +
      (2 - Polynomial.X) * ex1Phi2B3 + 2 * Polynomial.X ^ 2).coeff m = 0 := by
    intro m hm
    have heq : (2 - Polynomial.X) * ex1Phi2B3 = 2 * ex1Phi2B3 - Polynomial.X * ex1Phi2B3 := by ring
    rw [heq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
      Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow, coeff_sq_eq, coeff_X_mul_eq]
    interval_cases m <;>
      simp [ex1Phi2B3, ex1Phi3TruncB3, coeff_poly6, Finset.sum_range_succ] <;> norm_num
  refine ⟨ex1HomogAtInf_dvd_X_pow (by omega) _ _ h₁ h₂, ?_, ?_⟩
  · simpa [coeff_X_mul_eq] using h₁ 0 (by omega)
  · intro k hk; simpa [coeff_X_mul_eq] using h₁ (k + 1) (by omega)

/-- Branch `B₃` extended to `w⁶`: `G(w, φ₂) = O(w⁸)` and exact `w⁵` lift is `0`. -/
theorem ex1_branch3_exact :
    (∀ k < 8, (ex1HomogAtInf ex1Phi2ExtB3).coeff k = 0) ∧
      (ex1Phi2ExtB3 - ex1Phi2ExtB3 ^ 2).coeff 0 = 0 ∧
      (∀ k < 6, (ex1Phi2ExtB3 - ex1Phi2ExtB3 ^ 2).coeff (k + 1) = ex1Phi3ExactB3.coeff k) := by
  have h₁ : ∀ m < 7, (ex1Phi2ExtB3 - ex1Phi2ExtB3 ^ 2).coeff m =
      (Polynomial.X * ex1Phi3ExactB3).coeff m := by
    intro m hm
    rw [Polynomial.coeff_sub, coeff_sq_eq, coeff_X_mul_eq]
    interval_cases m <;>
      simp [ex1Phi2ExtB3, ex1Phi3ExactB3, coeff_poly6, coeff_poly7, Finset.sum_range_succ]
    norm_num
  have h₂ : ∀ m < 6, (-ex1Phi3ExactB3 ^ 2 + ex1Phi3ExactB3 +
      (2 - Polynomial.X) * ex1Phi2ExtB3 + 2 * Polynomial.X ^ 2).coeff m = 0 := by
    intro m hm
    have heq : (2 - Polynomial.X) * ex1Phi2ExtB3 =
        2 * ex1Phi2ExtB3 - Polynomial.X * ex1Phi2ExtB3 := by ring
    rw [heq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
      Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow, coeff_sq_eq, coeff_X_mul_eq]
    interval_cases m <;>
      simp [ex1Phi2ExtB3, ex1Phi3ExactB3, coeff_poly6, coeff_poly7, Finset.sum_range_succ] <;>
      norm_num
  refine ⟨ex1HomogAtInf_dvd_X_pow (by omega) _ _ h₁ h₂, ?_, ?_⟩
  · simpa [coeff_X_mul_eq] using h₁ 0 (by omega)
  · intro k hk; simpa [coeff_X_mul_eq] using h₁ (k + 1) (by omega)

/-- Branch `B₄` truncated at `w⁵`: `G(w, φ₂) = O(w⁷)` and lift gives `-549` at `w⁵`. -/
theorem ex1_branch4_trunc :
    (∀ k < 7, (ex1HomogAtInf ex1Phi2B4).coeff k = 0) ∧
      (ex1Phi2B4 - ex1Phi2B4 ^ 2).coeff 0 = 0 ∧
      (∀ k < 6, (ex1Phi2B4 - ex1Phi2B4 ^ 2).coeff (k + 1) = ex1Phi3TruncB4.coeff k) := by
  have h₁ : ∀ m < 7, (ex1Phi2B4 - ex1Phi2B4 ^ 2).coeff m =
      (Polynomial.X * ex1Phi3TruncB4).coeff m := by
    intro m hm
    rw [Polynomial.coeff_sub, coeff_sq_eq, coeff_X_mul_eq]
    interval_cases m <;>
      simp [ex1Phi2B4, ex1Phi3TruncB4, coeff_poly6, Finset.sum_range_succ] <;> norm_num
  have h₂ : ∀ m < 5, (-ex1Phi3TruncB4 ^ 2 + ex1Phi3TruncB4 +
      (2 - Polynomial.X) * ex1Phi2B4 + 2 * Polynomial.X ^ 2).coeff m = 0 := by
    intro m hm
    have heq : (2 - Polynomial.X) * ex1Phi2B4 = 2 * ex1Phi2B4 - Polynomial.X * ex1Phi2B4 := by ring
    rw [heq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
      Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow, coeff_sq_eq, coeff_X_mul_eq]
    interval_cases m <;>
      simp [ex1Phi2B4, ex1Phi3TruncB4, coeff_poly6, Finset.sum_range_succ] <;> norm_num
  refine ⟨ex1HomogAtInf_dvd_X_pow (by omega) _ _ h₁ h₂, ?_, ?_⟩
  · simpa [coeff_X_mul_eq] using h₁ 0 (by omega)
  · intro k hk; simpa [coeff_X_mul_eq] using h₁ (k + 1) (by omega)

/-- Branch `B₄` extended to `w⁶`: `G(w, φ₂) = O(w⁸)` and exact `w⁵` lift is `120`. -/
theorem ex1_branch4_exact :
    (∀ k < 8, (ex1HomogAtInf ex1Phi2ExtB4).coeff k = 0) ∧
      (ex1Phi2ExtB4 - ex1Phi2ExtB4 ^ 2).coeff 0 = 0 ∧
      (∀ k < 6, (ex1Phi2ExtB4 - ex1Phi2ExtB4 ^ 2).coeff (k + 1) = ex1Phi3ExactB4.coeff k) := by
  have h₁ : ∀ m < 7, (ex1Phi2ExtB4 - ex1Phi2ExtB4 ^ 2).coeff m =
      (Polynomial.X * ex1Phi3ExactB4).coeff m := by
    intro m hm
    rw [Polynomial.coeff_sub, coeff_sq_eq, coeff_X_mul_eq]
    interval_cases m <;>
      simp [ex1Phi2ExtB4, ex1Phi3ExactB4, coeff_poly6, coeff_poly7, Finset.sum_range_succ] <;>
      norm_num
  have h₂ : ∀ m < 6, (-ex1Phi3ExactB4 ^ 2 + ex1Phi3ExactB4 +
      (2 - Polynomial.X) * ex1Phi2ExtB4 + 2 * Polynomial.X ^ 2).coeff m = 0 := by
    intro m hm
    have heq : (2 - Polynomial.X) * ex1Phi2ExtB4 =
        2 * ex1Phi2ExtB4 - Polynomial.X * ex1Phi2ExtB4 := by ring
    rw [heq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
      Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow, coeff_sq_eq, coeff_X_mul_eq]
    interval_cases m <;>
      simp [ex1Phi2ExtB4, ex1Phi3ExactB4, coeff_poly6, coeff_poly7, Finset.sum_range_succ] <;>
      norm_num
  refine ⟨ex1HomogAtInf_dvd_X_pow (by omega) _ _ h₁ h₂, ?_, ?_⟩
  · simpa [coeff_X_mul_eq] using h₁ 0 (by omega)
  · intro k hk; simpa [coeff_X_mul_eq] using h₁ (k + 1) (by omega)

/-! ### Asymptotes and Triangular Systems for the First Curve -/

/-- Homogenized lift polynomial `F₃(t², a₀ t² + a₁ t + a₂, t (b₀ t + b₁), t)` for `ex1F2`. -/
@[nolint defsWithUnderscore]
noncomputable def ex3TriangPoly (a₀ a₁ a₂ b₀ b₁ : ℂ) : Polynomial ℂ :=
  Polynomial.X ^ 2 * (Polynomial.C b₀ * Polynomial.X + Polynomial.C b₁) -
    Polynomial.X ^ 2 * (Polynomial.C a₀ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X +
      Polynomial.C a₂) +
    (Polynomial.C a₀ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₂) ^ 2

theorem ex3TriangPoly_eval (a₀ a₁ a₂ b₀ b₁ : ℂ) {t : ℂ} (ht : t ≠ 0) :
    (ex3TriangPoly a₀ a₁ a₂ b₀ b₁).eval t =
      t ^ 2 * MvPolynomial.eval ![t, a₀ * t + a₁ + a₂ / t, b₀ * t + b₁] ex1F2 := by
  simp only [ex3TriangPoly, ex1F2, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, map_add, map_sub, map_mul, map_pow,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  field_simp [ht]

private lemma ex3TriangPoly_eq (a₀ a₁ a₂ b₀ b₁ : ℂ) :
    ex3TriangPoly a₀ a₁ a₂ b₀ b₁ =
      Polynomial.C (a₀ ^ 2 - a₀) * Polynomial.X ^ 4 +
        Polynomial.C (b₀ + (2 * a₀ - 1) * a₁) * Polynomial.X ^ 3 +
        Polynomial.C (b₁ + (2 * a₀ - 1) * a₂ + a₁ ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (2 * a₁ * a₂) * Polynomial.X + Polynomial.C (a₂ ^ 2) := by
  simp only [ex3TriangPoly, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  ring

/-- Asymptote parametrization `Q̃₁(t) = (t, t - 2, 2 t - 5/3)`. -/
@[nolint defsWithUnderscore]
noncomputable def ex2Asymptote1 (t : ℂ) : Fin 3 → ℂ := ![t, t - 2, 2 * t - 5 / 3]

/-- Asymptote parametrization `Q̃₂(t) = (t, t + 1, -t - 1/3)`. -/
@[nolint defsWithUnderscore]
noncomputable def ex2Asymptote2 (t : ℂ) : Fin 3 → ℂ := ![t, t + 1, -t - 1 / 3]

/-- Asymptote parametrization `Q̃₃(t) = (t, 0, 0)`. -/
@[nolint defsWithUnderscore]
noncomputable def ex2Asymptote3 (t : ℂ) : Fin 3 → ℂ := ![t, 0, 0]

/-- Asymptote parametrization `Q̃₄(t) = (t, 1, t + 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def ex2Asymptote4 (t : ℂ) : Fin 3 → ℂ := ![t, 1, t + 2]

/-- Triangular equations `Λ₀ = b₀ - 2` and `Λ₁ = b₁ + 5/3` for branch 1. -/
theorem ex3_branch1_triangular (b₀ b₁ : ℂ) :
    (ex3TriangPoly 1 (-2) (-7 / 3) b₀ b₁).coeff 4 = 0 ∧
      (ex3TriangPoly 1 (-2) (-7 / 3) b₀ b₁).coeff 3 = b₀ - 2 ∧
      (ex3TriangPoly 1 (-2) (-7 / 3) b₀ b₁).coeff 2 = b₁ + 5 / 3 := by
  rw [ex3TriangPoly_eq]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C]
  norm_num
  exact ⟨by ring, by ring⟩

/-- Unique solution `(b₀, b₁) = (2, -5/3)` for branch 1. -/
theorem ex3_branch1_unique (b₀ b₁ : ℂ) :
    ((ex3TriangPoly 1 (-2) (-7 / 3) b₀ b₁).coeff 3 = 0 ∧
        (ex3TriangPoly 1 (-2) (-7 / 3) b₀ b₁).coeff 2 = 0) ↔
      b₀ = 2 ∧ b₁ = -5 / 3 := by
  rcases ex3_branch1_triangular b₀ b₁ with ⟨_, h3, h2⟩
  rw [h3, h2]
  constructor
  · rintro ⟨hb0, hb1⟩; exact ⟨by linear_combination hb0, by linear_combination hb1⟩
  · rintro ⟨rfl, rfl⟩; norm_num

/-- Triangular equations `Λ₀ = b₀ + 1` and `Λ₁ = b₁ + 1/3` for branch 2. -/
theorem ex3_branch2_triangular (b₀ b₁ : ℂ) :
    (ex3TriangPoly 1 1 (-2 / 3) b₀ b₁).coeff 4 = 0 ∧
      (ex3TriangPoly 1 1 (-2 / 3) b₀ b₁).coeff 3 = b₀ + 1 ∧
      (ex3TriangPoly 1 1 (-2 / 3) b₀ b₁).coeff 2 = b₁ + 1 / 3 := by
  rw [ex3TriangPoly_eq]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C]
  norm_num
  ring

/-- Unique solution `(b₀, b₁) = (-1, -1/3)` for branch 2. -/
theorem ex3_branch2_unique (b₀ b₁ : ℂ) :
    ((ex3TriangPoly 1 1 (-2 / 3) b₀ b₁).coeff 3 = 0 ∧
        (ex3TriangPoly 1 1 (-2 / 3) b₀ b₁).coeff 2 = 0) ↔
      b₀ = -1 ∧ b₁ = -1 / 3 := by
  rcases ex3_branch2_triangular b₀ b₁ with ⟨_, h3, h2⟩
  rw [h3, h2]
  constructor
  · rintro ⟨hb0, hb1⟩; exact ⟨by linear_combination hb0, by linear_combination hb1⟩
  · rintro ⟨rfl, rfl⟩; norm_num

/-- Triangular equations `Λ₀ = b₀` and `Λ₁ = b₁` for branch 3. -/
theorem ex3_branch3_triangular (b₀ b₁ : ℂ) :
    (ex3TriangPoly 0 0 0 b₀ b₁).coeff 4 = 0 ∧
      (ex3TriangPoly 0 0 0 b₀ b₁).coeff 3 = b₀ ∧
      (ex3TriangPoly 0 0 0 b₀ b₁).coeff 2 = b₁ := by
  rw [ex3TriangPoly_eq]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C]
  norm_num

/-- Unique solution `(b₀, b₁) = (0, 0)` for branch 3. -/
theorem ex3_branch3_unique (b₀ b₁ : ℂ) :
    ((ex3TriangPoly 0 0 0 b₀ b₁).coeff 3 = 0 ∧
        (ex3TriangPoly 0 0 0 b₀ b₁).coeff 2 = 0) ↔
      b₀ = 0 ∧ b₁ = 0 := by
  rcases ex3_branch3_triangular b₀ b₁ with ⟨_, h3, h2⟩
  rw [h3, h2]

/-- Triangular equations `Λ₀ = b₀ - 1` and `Λ₁ = b₁ - 2` for branch 4. -/
theorem ex3_branch4_triangular (b₀ b₁ : ℂ) :
    (ex3TriangPoly 0 1 3 b₀ b₁).coeff 4 = 0 ∧
      (ex3TriangPoly 0 1 3 b₀ b₁).coeff 3 = b₀ - 1 ∧
      (ex3TriangPoly 0 1 3 b₀ b₁).coeff 2 = b₁ - 2 := by
  rw [ex3TriangPoly_eq]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C]
  norm_num
  exact ⟨by ring, by ring⟩

/-- Unique solution `(b₀, b₁) = (1, 2)` for branch 4. -/
theorem ex3_branch4_unique (b₀ b₁ : ℂ) :
    ((ex3TriangPoly 0 1 3 b₀ b₁).coeff 3 = 0 ∧
        (ex3TriangPoly 0 1 3 b₀ b₁).coeff 2 = 0) ↔
      b₀ = 1 ∧ b₁ = 2 := by
  rcases ex3_branch4_triangular b₀ b₁ with ⟨_, h3, h2⟩
  rw [h3, h2]
  constructor
  · rintro ⟨hb0, hb1⟩; exact ⟨sub_eq_zero.mp hb0, sub_eq_zero.mp hb1⟩
  · rintro ⟨rfl, rfl⟩; norm_num

/-! ### Part 2: Ramified Space Curve and Proper Reparametrization -/

/-- Projected plane polynomial `f^p(x₁, x₂)` for the ramified-branch example. -/
@[nolint defsWithUnderscore]
noncomputable def ex4Fp : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 4 - (MvPolynomial.X 1) ^ 5 -
    2 * (MvPolynomial.X 0) ^ 2 * (MvPolynomial.X 1) ^ 2 +
    4 * MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 3 - 2 * (MvPolynomial.X 1) ^ 4 +
    (MvPolynomial.X 0) ^ 3 - 3 * (MvPolynomial.X 0) ^ 2 * MvPolynomial.X 1 +
    3 * MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 2 - (MvPolynomial.X 1) ^ 3 -
    4 * MvPolynomial.X 0 * MvPolynomial.X 1 + 4 * (MvPolynomial.X 1) ^ 2 - 1

/-- Lift surface polynomial `f₂(x₁, x₂, x₃)` for the ramified-branch example. -/
@[nolint defsWithUnderscore]
noncomputable def ex4F2 : MvPolynomial (Fin 3) ℂ :=
  (MvPolynomial.X 0) ^ 2 * MvPolynomial.X 1 +
    2 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 -
    (MvPolynomial.X 1) ^ 2 * MvPolynomial.X 2 + (MvPolynomial.X 1) ^ 2 +
    MvPolynomial.X 0 - MvPolynomial.X 1 + MvPolynomial.X 2

/-- Numerator of the birational `x₃`-lift for `ex4F2`. -/
@[nolint defsWithUnderscore]
noncomputable def ex4H1 : MvPolynomial (Fin 2) ℂ :=
  -((MvPolynomial.X 0) ^ 2 * MvPolynomial.X 1 + (MvPolynomial.X 1) ^ 2 +
    MvPolynomial.X 0 - MvPolynomial.X 1)

/-- Denominator `2 x₁ x₂ - x₂² + 1` of the birational `x₃`-lift for `ex4F2`. -/
@[nolint defsWithUnderscore]
noncomputable def ex4H2 : MvPolynomial (Fin 2) ℂ :=
  2 * MvPolynomial.X 0 * MvPolynomial.X 1 - (MvPolynomial.X 1) ^ 2 + 1

/-- `(ex4Fp, ex4H1, ex4H2)` is a valid `x₃`-projection of `V(ex4Fp, ex4F2)`. -/
theorem ex4_isValidX3Projection :
    IsValidX3Projection (Ideal.span {MvPolynomial.rename ![0, 1] ex4Fp, ex4F2})
      ex4Fp ex4H1 ex4H2 := by
  rw [isValidX3Projection_iff]
  have hf1 : ∀ x : Fin 3 → ℂ,
      MvPolynomial.eval x (MvPolynomial.rename ![0, 1] ex4Fp) =
        MvPolynomial.eval ![x 0, x 1] ex4Fp := by
    intro x
    rw [MvPolynomial.eval_rename]
    have hx : x ∘ (![0, 1] : Fin 2 → Fin 3) = ![x 0, x 1] := by
      funext i; fin_cases i <;> rfl
    rw [hx]
  have hf2 : ∀ x : Fin 3 → ℂ,
      MvPolynomial.eval x ex4F2 =
        MvPolynomial.eval ![x 0, x 1] ex4H2 * x 2 - MvPolynomial.eval ![x 0, x 1] ex4H1 := by
    intro x
    simp only [ex4F2, ex4H1, ex4H2, map_add, map_sub, map_neg, map_mul, map_pow, map_one,
      map_ofNat, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  constructor
  · intro x hx
    rw [mem_spaceCurveLocus_pair, hf1 x, hf2 x] at hx
    rw [mem_planeCurveLocus]
    exact hx
  · intro x hfp _ hlft
    rw [mem_planeCurveLocus] at hfp
    rw [mem_spaceCurveLocus_pair, hf1 x, hf2 x]
    exact ⟨hfp, hlft⟩

/-- Univariate polynomial `ex4F2(t, t, b₀ t + b₁)` for branch 1. -/
@[nolint defsWithUnderscore]
noncomputable def ex4Branch1Poly (b₀ b₁ : ℂ) : Polynomial ℂ :=
  Polynomial.C (b₀ + 1) * Polynomial.X ^ 3 + Polynomial.C (b₁ + 1) * Polynomial.X ^ 2 +
    Polynomial.C b₀ * Polynomial.X + Polynomial.C b₁

theorem ex4Branch1Poly_eval (b₀ b₁ t : ℂ) :
    (ex4Branch1Poly b₀ b₁).eval t = MvPolynomial.eval ![t, t, b₀ * t + b₁] ex4F2 := by
  simp only [ex4Branch1Poly, ex4F2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, map_add, map_sub, map_mul, map_pow, map_ofNat,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  ring

/-- Leading coefficients `Λ₀ = b₀ + 1` and `Λ₁ = b₁ + 1` of `ex4F2(t, t, b₀ t + b₁)`. -/
theorem ex4_branch1_coeffs (b₀ b₁ : ℂ) :
    (ex4Branch1Poly b₀ b₁).coeff 3 = b₀ + 1 ∧ (ex4Branch1Poly b₀ b₁).coeff 2 = b₁ + 1 := by
  simp only [ex4Branch1Poly, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  norm_num

/-- The unique solution on branch 1 is `(b₀, b₁) = (-1, -1)`, not `(0, 0)`. -/
theorem ex4_branch1_unique (b₀ b₁ : ℂ) :
    ((ex4Branch1Poly b₀ b₁).coeff 3 = 0 ∧ (ex4Branch1Poly b₀ b₁).coeff 2 = 0) ↔
      b₀ = -1 ∧ b₁ = -1 := by
  rcases ex4_branch1_coeffs b₀ b₁ with ⟨h3, h2⟩
  rw [h3, h2]
  constructor
  · rintro ⟨hb0, hb1⟩; exact ⟨eq_neg_of_add_eq_zero_left hb0, eq_neg_of_add_eq_zero_left hb1⟩
  · rintro ⟨rfl, rfl⟩; norm_num

/-- `(b₀, b₁) = (0, 0)` does not annihilate `Λ₀, Λ₁` on branch 1. -/
theorem ex4_branch1_zero_ne :
    ¬ ((ex4Branch1Poly 0 0).coeff 3 = 0 ∧ (ex4Branch1Poly 0 0).coeff 2 = 0) := by
  rw [ex4_branch1_unique]
  norm_num

/-- Scaled homogenized polynomial `4 · F₃(t⁶, t⁴ - t²/2 + t + 1/8, t² · P(t), t²)` for branch 2,
where `P(t) = b₀ t⁴ + b₁ t³ + b₂ t² + b₃ t + b₄`. -/
@[nolint defsWithUnderscore]
noncomputable def ex4Branch2Poly (b₀ b₁ b₂ b₃ b₄ : ℂ) : Polynomial ℂ :=
  let x₁ : Polynomial ℂ := Polynomial.X ^ 6
  let x₂ : Polynomial ℂ := Polynomial.X ^ 4 - Polynomial.C (1 / 2) * Polynomial.X ^ 2 +
    Polynomial.X + Polynomial.C (1 / 8)
  let x₃ : Polynomial ℂ := Polynomial.X ^ 2 *
    (Polynomial.C b₀ * Polynomial.X ^ 4 + Polynomial.C b₁ * Polynomial.X ^ 3 +
      Polynomial.C b₂ * Polynomial.X ^ 2 + Polynomial.C b₃ * Polynomial.X + Polynomial.C b₄)
  let x₄ : Polynomial ℂ := Polynomial.X ^ 2
  4 * (x₁ ^ 2 * x₂ + 2 * x₁ * x₂ * x₃ - x₂ ^ 2 * x₃ +
    x₂ ^ 2 * x₄ + x₁ * x₄ ^ 2 - x₂ * x₄ ^ 2 + x₃ * x₄ ^ 2)

theorem ex4Branch2Poly_eval (b₀ b₁ b₂ b₃ b₄ : ℂ) {t : ℂ} (ht : t ≠ 0) :
    (ex4Branch2Poly b₀ b₁ b₂ b₃ b₄).eval t =
      4 * t ^ 6 * MvPolynomial.eval
        ![t ^ 4, t ^ 2 - 1 / 2 + t⁻¹ + (8 * t ^ 2)⁻¹,
          b₀ * t ^ 4 + b₁ * t ^ 3 + b₂ * t ^ 2 + b₃ * t + b₄] ex4F2 := by
  simp only [ex4Branch2Poly, ex4F2, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
    map_add, map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  field_simp [ht]

private lemma ex4Branch2Poly_top (b₀ b₁ b₂ b₃ b₄ : ℂ) :
    ∃ R : Polynomial ℂ, R.natDegree ≤ 11 ∧
      ex4Branch2Poly b₀ b₁ b₂ b₃ b₄ =
        Polynomial.C (8 * b₀ + 4) * Polynomial.X ^ 16 +
          Polynomial.C (8 * b₁) * Polynomial.X ^ 15 +
          Polynomial.C (8 * b₂ - 8 * b₀ - 2) * Polynomial.X ^ 14 +
          Polynomial.C (8 * b₃ - 8 * b₁ + 8 * b₀ + 4) * Polynomial.X ^ 13 +
          Polynomial.C (8 * b₄ - 8 * b₂ + 8 * b₁ + 5 * b₀ + 1 / 2) * Polynomial.X ^ 12 + R := by
  let R : Polynomial ℂ :=
    Polynomial.C (-8 * b₀ + 5 * b₁ + 8 * b₂ - 8 * b₃) * Polynomial.X ^ 11 +
    Polynomial.C (2 * b₀ - 8 * b₁ + 5 * b₂ + 8 * b₃ - 8 * b₄ + 8) * Polynomial.X ^ 10 +
    Polynomial.C (4 * b₀ + 2 * b₁ - 8 * b₂ + 5 * b₃ + 8 * b₄) * Polynomial.X ^ 9 +
    Polynomial.C (-(7 / 2) * b₀ + 4 * b₁ + 2 * b₂ - 8 * b₃ + 5 * b₄ - 8) * Polynomial.X ^ 8 +
    Polynomial.C (-b₀ - (7 / 2) * b₁ + 4 * b₂ + 2 * b₃ - 8 * b₄ + 8) * Polynomial.X ^ 7 +
    Polynomial.C (-(1 / 16) * b₀ - b₁ - (7 / 2) * b₂ + 4 * b₃ + 2 * b₄ + 4) * Polynomial.X ^ 6 +
    Polynomial.C (-(1 / 16) * b₁ - b₂ - (7 / 2) * b₃ + 4 * b₄ - 8) * Polynomial.X ^ 5 +
    Polynomial.C (-(1 / 16) * b₂ - b₃ - (7 / 2) * b₄ + 3) * Polynomial.X ^ 4 +
    Polynomial.C (-(1 / 16) * b₃ - b₄ + 1) * Polynomial.X ^ 3 +
    Polynomial.C (1 / 16 - (1 / 16) * b₄) * Polynomial.X ^ 2
  refine ⟨R, ?_, ?_⟩
  · have hterm : ∀ (c : ℂ) (k : ℕ), k ≤ 11 →
        (Polynomial.C c * Polynomial.X ^ k).natDegree ≤ 11 := fun c k hk ↦
      (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; exact hk)
    dsimp only [R]
    repeat' refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (hterm _ _ (by omega)))
    exact hterm _ _ (by omega)
  · apply Polynomial.funext
    intro t
    simp only [ex4Branch2Poly, R, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
    ring

/-- Exact top five triangular coefficients `Λ₀, …, Λ₄` on branch 2 (scaled by `4`). -/
theorem ex4_branch2_coeffs (b₀ b₁ b₂ b₃ b₄ : ℂ) :
    (ex4Branch2Poly b₀ b₁ b₂ b₃ b₄).coeff 16 = 8 * b₀ + 4 ∧
      (ex4Branch2Poly b₀ b₁ b₂ b₃ b₄).coeff 15 = 8 * b₁ ∧
      (ex4Branch2Poly b₀ b₁ b₂ b₃ b₄).coeff 14 = 8 * b₂ - 8 * b₀ - 2 ∧
      (ex4Branch2Poly b₀ b₁ b₂ b₃ b₄).coeff 13 = 8 * b₃ - 8 * b₁ + 8 * b₀ + 4 ∧
      (ex4Branch2Poly b₀ b₁ b₂ b₃ b₄).coeff 12 = 8 * b₄ - 8 * b₂ + 8 * b₁ + 5 * b₀ + 1 / 2 := by
  obtain ⟨R, hRdeg, hEq⟩ := ex4Branch2Poly_top b₀ b₁ b₂ b₃ b₄
  have hR : ∀ k, 12 ≤ k → R.coeff k = 0 := fun k hk ↦
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hEq]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    hR 16 (by omega), hR 15 (by omega), hR 14 (by omega), hR 13 (by omega), hR 12 (by omega)]
  norm_num

/-- Unique solution `(b₀, b₁, b₂, b₃, b₄) = (-1/2, 0, -1/4, 0, 0)` on branch 2. -/
theorem ex4_branch2_unique (b₀ b₁ b₂ b₃ b₄ : ℂ) :
    ((ex4Branch2Poly b₀ b₁ b₂ b₃ b₄).coeff 16 = 0 ∧
        (ex4Branch2Poly b₀ b₁ b₂ b₃ b₄).coeff 15 = 0 ∧
        (ex4Branch2Poly b₀ b₁ b₂ b₃ b₄).coeff 14 = 0 ∧
        (ex4Branch2Poly b₀ b₁ b₂ b₃ b₄).coeff 13 = 0 ∧
        (ex4Branch2Poly b₀ b₁ b₂ b₃ b₄).coeff 12 = 0) ↔
      b₀ = -(1 / 2) ∧ b₁ = 0 ∧ b₂ = -(1 / 4) ∧ b₃ = 0 ∧ b₄ = 0 := by
  rcases ex4_branch2_coeffs b₀ b₁ b₂ b₃ b₄ with ⟨h16, h15, h14, h13, h12⟩
  rw [h16, h15, h14, h13, h12]
  constructor
  · rintro ⟨e0, e1, e2, e3, e4⟩
    have hb0 : b₀ = -(1 / 2) := by linear_combination e0 / 8
    have hb1 : b₁ = 0 := by linear_combination e1 / 8
    have hb2 : b₂ = -(1 / 4) := by linear_combination (e2 + e0) / 8
    have hb3 : b₃ = 0 := by linear_combination (e3 + e1 - e0) / 8
    have hb4 : b₄ = 0 := by linear_combination (e4 + e2 - e1 + (3 / 8) * e0) / 8
    exact ⟨hb0, hb1, hb2, hb3, hb4⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; norm_num

/-- Improper asymptote parametrization `Q₂(t) = (t⁴, t² - 1/2, -t⁴/2 - t²/4)` for branch 2. -/
@[nolint defsWithUnderscore]
noncomputable def ex4Asymptote2 (t : ℂ) : Fin 3 → ℂ :=
  ![t ^ 4, t ^ 2 - 1 / 2, -(1 / 2) * t ^ 4 - (1 / 4) * t ^ 2]

/-- Proper reparametrization `Q₂_proper(u) = (u², u - 1/2, -u²/2 - u/4)` for branch 2. -/
@[nolint defsWithUnderscore]
noncomputable def ex4Asymptote2Proper (u : ℂ) : Fin 3 → ℂ :=
  ![u ^ 2, u - 1 / 2, -(1 / 2) * u ^ 2 - (1 / 4) * u]

/-- `Q₂(t)` factors through the proper parametrization `Q₂_proper(t²)`. -/
theorem ex4_asymptote2_reparam (t : ℂ) :
    ex4Asymptote2 t = ex4Asymptote2Proper (t ^ 2) := by
  ext i
  fin_cases i <;> simp [ex4Asymptote2, ex4Asymptote2Proper] <;> ring

/-! ### Part 3: Conjugate Family over a Cubic Minimal Polynomial -/

/-- First defining polynomial `2 x₁³ + x₁ x₃² + x₃³ + 4 x₃` of the conjugate-family curve. -/
@[nolint defsWithUnderscore]
noncomputable def ex5F1 : MvPolynomial (Fin 3) ℂ :=
  2 * (MvPolynomial.X 0) ^ 3 + MvPolynomial.X 0 * (MvPolynomial.X 2) ^ 2 +
    (MvPolynomial.X 2) ^ 3 + 4 * MvPolynomial.X 2

/-- Second defining polynomial `-x₁² - x₃² + x₂` of the conjugate-family curve. -/
@[nolint defsWithUnderscore]
noncomputable def ex5F2 : MvPolynomial (Fin 3) ℂ :=
  -(MvPolynomial.X 0) ^ 2 - (MvPolynomial.X 2) ^ 2 + MvPolynomial.X 1

/-- Projected plane polynomial `f^p(x₁, x₂)` of the conjugate-family curve. -/
@[nolint defsWithUnderscore]
noncomputable def ex5Fp : MvPolynomial (Fin 2) ℂ :=
  -2 * (MvPolynomial.X 0) ^ 6 + (MvPolynomial.X 0) ^ 4 * MvPolynomial.X 1 +
    8 * (MvPolynomial.X 0) ^ 4 - 4 * (MvPolynomial.X 0) ^ 2 * (MvPolynomial.X 1) ^ 2 -
    16 * (MvPolynomial.X 0) ^ 2 * MvPolynomial.X 1 + (MvPolynomial.X 1) ^ 3 -
    16 * (MvPolynomial.X 0) ^ 2 + 8 * (MvPolynomial.X 1) ^ 2 + 16 * MvPolynomial.X 1

/-- Numerator `h₁(x₁, x₂) = -(x₁³ + x₁ x₂)` of the birational lift. -/
@[nolint defsWithUnderscore]
noncomputable def ex5H1 : MvPolynomial (Fin 2) ℂ :=
  -((MvPolynomial.X 0) ^ 3 + MvPolynomial.X 0 * MvPolynomial.X 1)

/-- Denominator `h₂(x₁, x₂) = -x₁² + x₂ + 4` of the birational lift. -/
@[nolint defsWithUnderscore]
noncomputable def ex5H2 : MvPolynomial (Fin 2) ℂ :=
  -(MvPolynomial.X 0) ^ 2 + MvPolynomial.X 1 + 4

/-- Minimal polynomial `m(t) = t³ - 4 t² + t - 2` of the conjugate family. -/
@[nolint defsWithUnderscore]
noncomputable def ex5MinPoly : Polynomial ℂ :=
  Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2 + Polynomial.X - 2

/-- First implicit defining polynomial `g₁(x₁, x₂, x₃)` of the conjugate asymptote. -/
@[nolint defsWithUnderscore]
noncomputable def ex5G1 : MvPolynomial (Fin 3) ℂ :=
  48778 * (MvPolynomial.X 0) ^ 6 - 24389 * (MvPolynomial.X 0) ^ 4 * MvPolynomial.X 1 -
    195112 * (MvPolynomial.X 0) ^ 4 + 97556 * (MvPolynomial.X 0) ^ 2 * (MvPolynomial.X 1) ^ 2 +
    390224 * (MvPolynomial.X 0) ^ 2 * MvPolynomial.X 1 - 24389 * (MvPolynomial.X 1) ^ 3 +
    538240 * (MvPolynomial.X 0) ^ 2 - 195112 * (MvPolynomial.X 1) ^ 2 -
    484416 * MvPolynomial.X 1 - 430592

/-- Second implicit defining polynomial `g₂(x₁, x₂, x₃)` of the conjugate asymptote. -/
@[nolint defsWithUnderscore]
noncomputable def ex5G2 : MvPolynomial (Fin 3) ℂ :=
  8 * (MvPolynomial.X 0) ^ 3 + 4 * MvPolynomial.X 0 * (MvPolynomial.X 2) ^ 2 +
    4 * (MvPolynomial.X 2) ^ 3

/-- `(ex5Fp, ex5H1, ex5H2)` is a valid `x₃`-projection of `V(ex5F1, ex5F2)`. -/
theorem ex5_isValidX3Projection :
    IsValidX3Projection (Ideal.span {ex5F1, ex5F2}) ex5Fp ex5H1 ex5H2 := by
  rw [isValidX3Projection_iff]
  have hlin : ∀ x : Fin 3 → ℂ,
      MvPolynomial.eval ![x 0, x 1] ex5H2 * x 2 - MvPolynomial.eval ![x 0, x 1] ex5H1 =
        MvPolynomial.eval x ex5F1 + (x 0 + x 2) * MvPolynomial.eval x ex5F2 := by
    intro x
    simp only [ex5F1, ex5F2, ex5H1, ex5H2, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hfp_id : ∀ x : Fin 3 → ℂ,
      MvPolynomial.eval ![x 0, x 1] ex5Fp =
        (MvPolynomial.eval ![x 0, x 1] ex5H2) ^ 2 * (x 1 - x 0 ^ 2) -
          (MvPolynomial.eval ![x 0, x 1] ex5H1) ^ 2 := by
    intro x
    simp only [ex5Fp, ex5H1, ex5H2, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hf2_eq : ∀ x : Fin 3 → ℂ,
      MvPolynomial.eval x ex5F2 = (x 1 - x 0 ^ 2) - x 2 ^ 2 := by
    intro x
    simp only [ex5F2, map_add, map_sub, map_neg, map_pow, MvPolynomial.eval_X]
    ring
  constructor
  · intro x hx
    rw [mem_spaceCurveLocus_pair] at hx
    rw [mem_planeCurveLocus]
    have hlft : MvPolynomial.eval ![x 0, x 1] ex5H2 * x 2 -
        MvPolynomial.eval ![x 0, x 1] ex5H1 = 0 := by
      rw [hlin x, hx.1, hx.2, mul_zero, add_zero]
    refine ⟨?_, hlft⟩
    have hx2 : x 1 - x 0 ^ 2 = x 2 ^ 2 := sub_eq_zero.mp (by rw [← hf2_eq x, hx.2])
    have hh : MvPolynomial.eval ![x 0, x 1] ex5H1 = MvPolynomial.eval ![x 0, x 1] ex5H2 * x 2 :=
      (sub_eq_zero.mp hlft).symm
    rw [hfp_id x, hx2, hh]
    ring
  · intro x hfp hh2 hlft
    rw [mem_planeCurveLocus] at hfp
    rw [mem_spaceCurveLocus_pair]
    have hh : MvPolynomial.eval ![x 0, x 1] ex5H1 = MvPolynomial.eval ![x 0, x 1] ex5H2 * x 2 :=
      (sub_eq_zero.mp hlft).symm
    have hmul : (MvPolynomial.eval ![x 0, x 1] ex5H2) ^ 2 * MvPolynomial.eval x ex5F2 = 0 := by
      have h1 := hfp_id x
      rw [hfp, hh] at h1
      rw [hf2_eq x]
      linear_combination -h1
    have hx2 : MvPolynomial.eval x ex5F2 = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hh2)
    refine ⟨?_, hx2⟩
    have h1 := hlin x
    rw [hlft, hx2, mul_zero, add_zero] at h1
    exact h1.symm

/-- Every root `μ` of `ex5MinPoly` satisfies `μ - 1 ≠ 0`. -/
theorem ex5MinPoly_root_sub_one_ne_zero {μ : ℂ} (hμ : ex5MinPoly.eval μ = 0) : μ - 1 ≠ 0 := by
  intro h1
  have hμ1 : μ = 1 := sub_eq_zero.mp h1
  rw [hμ1] at hμ
  simp only [ex5MinPoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat] at hμ
  norm_num at hμ

/-- Scaled lift polynomial `29 · ((-t² + r₂*(t) + 4)(b₀ t² + b₁ t + b₂) + t³ + t r₂*(t))`
with `r₂*(t) = μ t² + (4 μ² - 36 μ - 48) / 29`. -/
@[nolint defsWithUnderscore]
noncomputable def ex5TriangPoly (μ b₀ b₁ b₂ : ℂ) : Polynomial ℂ :=
  let r₂ : Polynomial ℂ :=
    Polynomial.C μ * Polynomial.X ^ 2 + Polynomial.C ((4 * μ ^ 2 - 36 * μ - 48) / 29)
  29 * ((-Polynomial.X ^ 2 + r₂ + 4) *
    (Polynomial.C b₀ * Polynomial.X ^ 2 + Polynomial.C b₁ * Polynomial.X + Polynomial.C b₂) +
    Polynomial.X ^ 3 + Polynomial.X * r₂)

theorem ex5TriangPoly_eval (μ b₀ b₁ b₂ t : ℂ) :
    (ex5TriangPoly μ b₀ b₁ b₂).eval t =
      29 * (MvPolynomial.eval ![t, μ * t ^ 2 + (4 * μ ^ 2 - 36 * μ - 48) / 29] ex5H2 *
          (b₀ * t ^ 2 + b₁ * t + b₂) -
        MvPolynomial.eval ![t, μ * t ^ 2 + (4 * μ ^ 2 - 36 * μ - 48) / 29] ex5H1) := by
  simp only [ex5TriangPoly, ex5H1, ex5H2, Polynomial.eval_add,
    Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_ofNat, map_add, map_neg, map_mul, map_pow,
    map_ofNat, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma ex5TriangPoly_eq (μ b₀ b₁ b₂ : ℂ) :
    ex5TriangPoly μ b₀ b₁ b₂ =
      Polynomial.C (29 * b₀ * μ - 29 * b₀) * Polynomial.X ^ 4 +
        Polynomial.C (29 * b₁ * μ - 29 * b₁ + 29 * μ + 29) * Polynomial.X ^ 3 +
        Polynomial.C (4 * b₀ * μ ^ 2 - 36 * b₀ * μ + 29 * b₂ * μ + 68 * b₀ - 29 * b₂) *
          Polynomial.X ^ 2 +
        Polynomial.C ((4 * μ ^ 2 - 36 * μ + 68) * b₁ + (4 * μ ^ 2 - 36 * μ - 48)) *
          Polynomial.X +
        Polynomial.C ((4 * μ ^ 2 - 36 * μ + 68) * b₂) := by
  have hc : Polynomial.C ((4 * μ ^ 2 - 36 * μ - 48) / 29) =
      Polynomial.C (29 : ℂ)⁻¹ * (4 * Polynomial.C μ ^ 2 - 36 * Polynomial.C μ - 48) := by
    rw [div_eq_inv_mul, map_mul, map_sub, map_sub, map_mul, map_mul, map_pow, map_ofNat,
      map_ofNat, map_ofNat]
  have h29 : (29 : Polynomial ℂ) * Polynomial.C (29 : ℂ)⁻¹ = 1 := by
    rw [← map_ofNat Polynomial.C 29, ← Polynomial.C_mul, mul_inv_cancel₀ (by norm_num), map_one]
  dsimp only [ex5TriangPoly]
  rw [hc]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  linear_combination
    (Polynomial.X ^ 2 * Polynomial.C b₀ * (4 * Polynomial.C μ ^ 2 - 36 * Polynomial.C μ - 48) +
      Polynomial.X * Polynomial.C b₁ * (4 * Polynomial.C μ ^ 2 - 36 * Polynomial.C μ - 48) +
      Polynomial.C b₂ * (4 * Polynomial.C μ ^ 2 - 36 * Polynomial.C μ - 48) +
      Polynomial.X * (4 * Polynomial.C μ ^ 2 - 36 * Polynomial.C μ - 48)) * h29

/-- Exact top three triangular coefficients `Λ₀, Λ₁, Λ₂` for the conjugate family. -/
theorem ex5_triang_coeffs (μ b₀ b₁ b₂ : ℂ) :
    (ex5TriangPoly μ b₀ b₁ b₂).coeff 4 = 29 * b₀ * μ - 29 * b₀ ∧
      (ex5TriangPoly μ b₀ b₁ b₂).coeff 3 = 29 * b₁ * μ - 29 * b₁ + 29 * μ + 29 ∧
      (ex5TriangPoly μ b₀ b₁ b₂).coeff 2 =
        4 * b₀ * μ ^ 2 - 36 * b₀ * μ + 29 * b₂ * μ + 68 * b₀ - 29 * b₂ := by
  rw [ex5TriangPoly_eq]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C]
  norm_num

/-- Unique solution `b₀ = 0`, `b₁ = -(μ + 1) / (μ - 1)`, `b₂ = 0` for any root `μ` of `m`. -/
theorem ex5_triang_unique {μ : ℂ} (hμ : ex5MinPoly.eval μ = 0) (b₀ b₁ b₂ : ℂ) :
    ((ex5TriangPoly μ b₀ b₁ b₂).coeff 4 = 0 ∧
        (ex5TriangPoly μ b₀ b₁ b₂).coeff 3 = 0 ∧
        (ex5TriangPoly μ b₀ b₁ b₂).coeff 2 = 0) ↔
      b₀ = 0 ∧ b₁ = -((μ + 1) / (μ - 1)) ∧ b₂ = 0 := by
  have hne : μ - 1 ≠ 0 := ex5MinPoly_root_sub_one_ne_zero hμ
  rcases ex5_triang_coeffs μ b₀ b₁ b₂ with ⟨h4, h3, h2⟩
  rw [h4, h3, h2]
  constructor
  · rintro ⟨e0, e1, e2⟩
    have h29 : (29 : ℂ) * (μ - 1) ≠ 0 := mul_ne_zero (by norm_num) hne
    have hb0 : b₀ = 0 := by
      have : 29 * (μ - 1) * b₀ = 0 := by linear_combination e0
      exact (mul_eq_zero.mp this).resolve_left h29
    have hb2 : b₂ = 0 := by
      have : 29 * (μ - 1) * b₂ = 0 := by rw [hb0] at e2; linear_combination e2
      exact (mul_eq_zero.mp this).resolve_left h29
    have hb1 : b₁ = -((μ + 1) / (μ - 1)) := by
      have hlin : (μ - 1) * b₁ = -(μ + 1) := by
        have : 29 * ((μ - 1) * b₁ + (μ + 1)) = 0 := by linear_combination e1
        have := (mul_eq_zero.mp this).resolve_left (by norm_num : (29 : ℂ) ≠ 0)
        linear_combination this
      field_simp [hne]
      linear_combination hlin
    exact ⟨hb0, hb1, hb2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨by ring, ?_, by ring⟩
    field_simp [hne]
    ring

/-- Parametrized conjugate asymptote `Q̃(t)` for a root `μ` of `ex5MinPoly`. -/
@[nolint defsWithUnderscore]
noncomputable def ex5Asymptote (μ t : ℂ) : Fin 3 → ℂ :=
  ![t, μ * t ^ 2 + (4 * μ ^ 2 - 36 * μ - 48) / 29, -((μ + 1) / (μ - 1)) * t]

/-- The conjugate asymptote vanishes identically on `ex5G1`. -/
theorem ex5_asymptote_eval_G1 {μ : ℂ} (hμ : ex5MinPoly.eval μ = 0) (t : ℂ) :
    MvPolynomial.eval (ex5Asymptote μ t) ex5G1 = 0 := by
  have hm : μ ^ 3 - 4 * μ ^ 2 + μ - 2 = 0 := by
    simpa only [ex5MinPoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat] using hμ
  simp only [ex5Asymptote, ex5G1, map_add, map_sub, map_mul, map_pow, map_ofNat,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination
    (-24389 * t ^ 6 + (-10092 * μ + 77372) * t ^ 4 +
      (-1392 * μ ^ 2 + 21344 * μ - 79808) * t ^ 2 +
      (-64 * μ ^ 3 + 1472 * μ ^ 2 - 11008 * μ + 26368)) * hm

/-- The conjugate asymptote vanishes identically on `ex5G2`. -/
theorem ex5_asymptote_eval_G2 {μ : ℂ} (hμ : ex5MinPoly.eval μ = 0) (t : ℂ) :
    MvPolynomial.eval (ex5Asymptote μ t) ex5G2 = 0 := by
  have hne : μ - 1 ≠ 0 := ex5MinPoly_root_sub_one_ne_zero hμ
  have hm : μ ^ 3 - 4 * μ ^ 2 + μ - 2 = 0 := by
    simpa only [ex5MinPoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat] using hμ
  simp only [ex5Asymptote, ex5G2, map_add, map_mul, map_pow, map_ofNat,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  field_simp [hne]
  linear_combination 8 * t ^ 3 * hm

/-- Every point of the conjugate asymptote lies on `V(ex5G1, ex5G2)`. -/
theorem ex5_asymptote_mem_locus {μ : ℂ} (hμ : ex5MinPoly.eval μ = 0) (t : ℂ) :
    ex5Asymptote μ t ∈ spaceCurveLocus (Ideal.span {ex5G1, ex5G2}) :=
  mem_spaceCurveLocus_pair.mpr ⟨ex5_asymptote_eval_G1 hμ t, ex5_asymptote_eval_G2 hμ t⟩

end Papers.arxiv_2503_03390
