module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Connes, Walter D. van Suijlekom,
   "Quadratic Forms, Real Zeros and Echoes of the Spectral Action", arXiv:2511.23257v1,
   https://arxiv.org/abs/2511.23257, DOI: https://doi.org/10.1007/s00220-025-05493-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23257.AppendixB.CaseN1
public import Papers.arxiv_2511_23257.FiniteEven
public import Papers.arxiv_2511_23257.QuadraticForm

import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Appendix B.2: Convex-Cone Proof of the `N = 1` Extremal Zero Theorem (`arXiv:2511.23257v1`)

Convex-cone geometry of the `3 × 3` symmetric matrix family `μ(a, b, c)` and a second proof of the
`N = 1` extremal real-zeros theorem from Appendix B.2 of Alain Connes and Walter D. van Suijlekom,
*Quadratic Forms, Real Zeros and Echoes of the Spectral Action* (`arXiv:2511.23257v1`,
`Araki-final-oct25.tex`, lines 1738–1843).

## Main declarations

- **Projections and linear decomposition**:
  `mu3`, `projP`, `projQ`, `projE`, `mu3_eq_linear_comb`, `projP_sub_projQ_sq`, `projE_mul_mu3`,
  `matP2`, `matQ2`, `sym2Decomp`.
- **Compression isomorphism and positive cone**:
  `basisE`, `symMat2`, `rhoMat`, `rhoEquiv`, `coneCPlus`, `coneSym2Plus`, `halfSpaceH`,
  `IsExtremeRay`, `convexity_lemma_i`, `convexity_lemma_ii`, `convexity_lemma_iii`.
- **Kernel trichotomy on the boundary of `C_+` and second proof for `N = 1`**:
  `convexity_prop_one`, `convexity_prop_one_roots_real`, `convexity_prop_two`,
  `convexity_prop_three`, `convexity_prop_a_pos_counterexample`, `mu3_ker_roots_real`,
  `prop_simplest_via_convexity`.
- **Unconditional non-vacuity witnesses**:
  `isExtremeRay_coneCPlus_one_one_one`, `convexity_prop_three_witness`,
  `convexity_prop_one_witness`.
- **Distribution-level bridge for Proposition B.1**:
  `fin3EquivSetIccOne`, `fin3EquivIccIntOne`, `quadFormMatN1`,
  `isFormN1_iff_isFreedomMatrix_one`, `isFormN1_iff_isFreedomMatrix_one_reindex`,
  `isFormN1_quadFormMatN1`, `fourierReal_trigIndicator_eq_intervalFourier`,
  `fourierReal_fSigma_trigIndicator_eq_intervalFourier`,
  `intervalFourier_eq_fourierReal_trigIndicator`, `intervalFourier_eq_fourierReal_fSigma`,
  `intervalFourier_roots_real_iff_fourierReal_trigIndicator`,
  `intervalFourier_roots_real_iff_fourierReal_fSigma`, `prop_simplest_dist`,
  `prop_simplest_dist_via_convexity`, `quadFormMatN1_const_one`, `quadFormMatN1_delta_zero`,
  `prop_simplest_dist_witness`.

## Source correspondence

Corresponds to `Araki-final-oct25.tex`, lines 1738–1843:
- Projections `P, Q, E` and `2 × 2` basis `{p, q, 1}` (`lines 1749–1819`): `mu3`, `projP`,
  `projQ`, `projE`, `mu3_eq_linear_comb`, `projP_sub_projQ_sq`, `projE_mul_mu3`, `matP2`, `matQ2`,
  `sym2Decomp`.
- Lemma B.2 `(i)–(iii)` (`lines 1820–1831`): `convexity_lemma_i`, `convexity_lemma_ii`,
  `convexity_lemma_iii`.
- Proposition B.3 (1)–(3) and second proof of Proposition B.1
  (`lines 1738–1747` and `1836–1843`): `convexity_prop_one`, `convexity_prop_two`,
  `convexity_prop_three`, `mu3_ker_roots_real`, `prop_simplest_via_convexity`,
  `prop_simplest_dist`, `prop_simplest_dist_via_convexity`.

## Formalization notes

In Proposition B.3 (`lines 1836–1842`), the case split on `T = μ(a, b, c) ∈ C_+` writes `a > 0`
in `(1)` and `a = 0` in `(2)–(3)`, whereas the third eigenvalue of `μ(a, b, c)` on
`ℝ (1, 0, -1)` is `a - c` (the half-space boundary of `H` in Lemma B.2 `(ii)` is `a - c = 0`). The
sharp hypotheses are `a - c > 0` in `(1)` and `a - c = 0` in `(2)–(3)`, witnessed by
`T = μ(1, 2, 1)` (`a = 1 > 0`, `a - c = 0`) in `convexity_prop_a_pos_counterexample`.
-/

public section

noncomputable section

open Complex Matrix TopologicalSpace
open scoped Distributions Real

namespace Papers.arxiv_2511_23257.AppendixB

/-- The `3 × 3` symmetric matrix `μ(a, b, c)` with diagonal `(a, b, a)` and off-diagonal entries
`c`. -/
@[expose] def mu3 (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := mat3 a c c c b c c c a
/-- Definitional formula for `mu3`. -/
theorem mu3_def (a b c : ℝ) : mu3 a b c = mat3 a c c c b c c c a := rfl

@[simp, grind =]
theorem mu3_apply (a b c : ℝ) (i j : Fin 3) :
    mu3 a b c i j = if i = j then (if i = 1 then b else a) else c := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Orthogonal projection `P` onto `ℝ (0, 1, 0)`. -/
@[expose] def projP : Matrix (Fin 3) (Fin 3) ℝ := mat3 0 0 0 0 1 0 0 0 0

/-- Orthogonal projection `Q` onto `ℝ (1, 1, 1)`. -/
@[expose] def projQ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ _ ↦ (1 / 3 : ℝ)

/-- Orthogonal projection `E` onto `{(1, 0, -1)}^⊥`. -/
@[expose] def projE : Matrix (Fin 3) (Fin 3) ℝ := mat3 (1 / 2) 0 (1 / 2) 0 1 0 (1 / 2) 0 (1 / 2)

/-- Decomposition `(b - a) • P + (3 * c) • Q + (a - c) • 1 = μ(a, b, c)`. -/
theorem mu3_eq_linear_comb (a b c : ℝ) :
    (b - a) • projP + (3 * c) • projQ + (a - c) • 1 = mu3 a b c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [projP, projQ, mu3_apply] <;> ring

/-- Identity `(P - Q)^2 = (2 / 3) • E`. -/
theorem projP_sub_projQ_sq : (projP - projQ) ^ 2 = (2 / 3 : ℝ) • projE := by
  rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, projP, projQ, projE] <;> norm_num

/-- `E` commutes with `μ(a, b, c)`. -/
theorem projE_mul_mu3 (a b c : ℝ) : projE * mu3 a b c = mu3 a b c * projE := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, projE, mu3_apply] <;> ring

/-- `2 × 2` projection `p` in the orthonormal basis `{v_1, v_2}` of `E`. -/
@[expose] def matP2 : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 0 0 0
/-- `2 × 2` projection `q` in the orthonormal basis `{v_1, v_2}` of `E`. -/
@[expose] def matQ2 : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 (1 / 3) (Real.sqrt 2 / 3) (Real.sqrt 2 / 3) (2 / 3)

/-- Decomposition of any real symmetric `2 × 2` matrix in `{p, q, 1}`. -/
theorem sym2Decomp (x y z : ℝ) :
    mat2 x y y z = ((2 * x + Real.sqrt 2 * y - 2 * z) / 2) • matP2 +
      (3 * y / Real.sqrt 2) • matQ2 + (z - Real.sqrt 2 * y) • 1 := by
  have hs0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matP2, matQ2] <;> field_simp <;> ring_nf <;> rw [hsq] <;> ring

/-- The `3 × 2` isometry `v_1 = (0, 1, 0), v_2 = (1/√2, 0, 1/√2)` onto `E`. -/
@[expose] def basisE : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if j = 0 then (if i = 1 then 1 else 0) else (if i = 1 then 0 else 1 / Real.sqrt 2)

@[simp] private lemma basisE_apply (i : Fin 3) (j : Fin 2) :
    basisE i j =
      if j = 0 then (if i = 1 then 1 else 0) else (if i = 1 then 0 else 1 / Real.sqrt 2) := rfl

/-- Full `3 × 3` orthogonal matrix `[v_1, v_2, (1/√2, 0, -1/√2)]` diagonalizing `E`. -/
@[expose] def basisB2 : Matrix (Fin 3) (Fin 3) ℝ :=
  mat3 0 (1 / Real.sqrt 2) (1 / Real.sqrt 2) 1 0 0 0 (1 / Real.sqrt 2) (-1 / Real.sqrt 2)

private lemma basisB2_orthog : basisB2ᵀ * basisB2 = 1 ∧ basisB2 * basisB2ᵀ = 1 := by
  have hs0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, basisB2] <;>
    field_simp <;> ring_nf <;> simp [hs]

/-- Subspace of real symmetric `2 × 2` matrices `{M : Matrix (Fin 2) (Fin 2) ℝ | Mᵀ = M}`. -/
@[expose] def symMat2 : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) where
  carrier := {M | Mᵀ = M}
  add_mem' {A B} hA hB := by change (A + B)ᵀ = A + B; rw [Matrix.transpose_add, hA, hB]
  zero_mem' := Matrix.transpose_zero
  smul_mem' r {A} hA := by change (r • A)ᵀ = r • A; rw [Matrix.transpose_smul, hA]
/-- The `2 × 2` symmetric matrix `ρ(μ(a, b, c)) = [[b, √2 c], [√2 c, a + c]]`. -/
@[expose] def rhoMat (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 b (Real.sqrt 2 * c) (Real.sqrt 2 * c) (a + c)
/-- Definitional formula for `rhoMat`. -/
theorem rhoMat_def (a b c : ℝ) :
    rhoMat a b c = mat2 b (Real.sqrt 2 * c) (Real.sqrt 2 * c) (a + c) := rfl

private lemma basisB2_conj_mu3 (a b c : ℝ) :
    basisB2ᵀ * mu3 a b c * basisB2 =
      mat3 b (Real.sqrt 2 * c) 0 (Real.sqrt 2 * c) (a + c) 0 0 0 (a - c) := by
  have hs0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, basisB2, mu3_apply] <;>
    field_simp <;> ring_nf <;> simp [hs]
private lemma basisE_conj_E_mu3_E (a b c : ℝ) :
    basisEᵀ * (projE * mu3 a b c * projE) * basisE = rhoMat a b c := by
  have hs0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, projE, rhoMat, mu3_apply] <;>
    field_simp <;> ring_nf <;> rw [hs] <;> ring

/-- Linear equivalence `ρ` identifying `(a, b, c)` (parametrizing `μ(a, b, c)`) with real symmetric
`2 × 2` matrices `symMat2`. -/
@[expose] def rhoEquiv : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] symMat2 where
  toFun p := ⟨rhoMat p.1 p.2.1 p.2.2, by change (rhoMat _ _ _)ᵀ = _; simp [rhoMat]⟩
  invFun M := (M.1 1 1 - M.1 0 1 / Real.sqrt 2, M.1 0 0, M.1 0 1 / Real.sqrt 2)
  map_add' p q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rhoMat] <;> ring
  map_smul' r p := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rhoMat] <;> ring
  left_inv p := by
    have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext <;> simp [rhoMat, mul_div_cancel_left₀ _ hs]
  right_inv M := by
    have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h10 : M.1 1 0 = M.1 0 1 :=
      congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ N 0 1) M.2
    ext i j; fin_cases i <;> fin_cases j <;> simp [rhoMat, h10, mul_div_cancel₀ _ hs]

/-- Positive cone `C_+ = {(a, b, c) | PosSemidef (μ(a, b, c))}` represented on `ℝ × ℝ × ℝ`. -/
@[expose] def coneCPlus : Set (ℝ × ℝ × ℝ) := {p | (mu3 p.1 p.2.1 p.2.2).PosSemidef}

/-- Positive cone `S(E)_+` of positive semidefinite real symmetric `2 × 2` matrices. -/
@[expose] def coneSym2Plus : Set symMat2 := {M | M.1.PosSemidef}

/-- Half-space `H = {[[x, y], [y, z]] | z ≥ √2 y}` in `S(E)`. -/
@[expose] def halfSpaceH : Set symMat2 := {M | Real.sqrt 2 * M.1 0 1 ≤ M.1 1 1}

/-- Standard convex-cone extreme ray predicate: `x ∈ K`, `x ≠ 0`, and every decomposition
`y + z = x` with `y, z ∈ K` has `y` a nonnegative scalar multiple of `x`. -/
@[expose] def IsExtremeRay {E : Type*} [AddCommMonoid E] [SMul ℝ E] (K : Set E) (x : E) : Prop :=
  x ∈ K ∧ x ≠ 0 ∧ ∀ y ∈ K, ∀ z ∈ K, y + z = x → ∃ r : ℝ, 0 ≤ r ∧ y = r • x

/-- Matrix representation of `E μ(a, b, c) E` in the basis `basisE` equals `rhoEquiv (a, b, c)`. -/
theorem convexity_lemma_i (a b c : ℝ) :
    (rhoEquiv (a, b, c)).1 = basisEᵀ * (projE * mu3 a b c * projE) * basisE :=
  (basisE_conj_E_mu3_E a b c).symm

/-- `μ(a, b, c)` is positive semidefinite if and only if `ρ(a, b, c)` is positive semidefinite and
lies in the half-space `H` (`c ≤ a`). -/
theorem convexity_lemma_ii (a b c : ℝ) :
    (a, b, c) ∈ coneCPlus ↔ rhoEquiv (a, b, c) ∈ coneSym2Plus ∩ halfSpaceH := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hH : rhoEquiv (a, b, c) ∈ halfSpaceH ↔ c ≤ a := by
    change Real.sqrt 2 * (rhoMat a b c) 0 1 ≤ (rhoMat a b c) 1 1 ↔ c ≤ a
    simp only [rhoMat, mat2_apply_zero_one, mat2_apply_one_one, ← mul_assoc, ← sq, hs]
    constructor <;> intro h <;> linarith
  have hunit : IsUnit basisB2 :=
    (Matrix.isUnit_iff_isUnit_det _).mpr <| isUnit_iff_ne_zero.mpr fun h0 ↦ by
      have := congrArg Matrix.det basisB2_orthog.1
      rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, Matrix.det_one] at this
      norm_num at this
  have hconj : (mu3 a b c).PosSemidef ↔ (basisB2ᵀ * mu3 a b c * basisB2).PosSemidef := by
    have h := (hunit.posSemidef_star_left_conjugate_iff (x := mu3 a b c)).symm
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  change (mu3 a b c).PosSemidef ↔
    (rhoEquiv (a, b, c)).1.PosSemidef ∧ rhoEquiv (a, b, c) ∈ halfSpaceH
  rw [hconj, basisB2_conj_mu3, hH]
  change (mat3 b (Real.sqrt 2 * c) 0 (Real.sqrt 2 * c) (a + c) 0 0 0 (a - c)).PosSemidef ↔
    (rhoMat a b c).PosSemidef ∧ c ≤ a
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  constructor
  · rintro ⟨_, hq⟩
    have h00 : 0 ≤ b := by
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_three] using hq ![1, 0, 0]
    have h11 : 0 ≤ a + c := by
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_three] using hq ![0, 1, 0]
    have h22 : 0 ≤ a - c := by
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_three] using hq ![0, 0, 1]
    have hdet : 0 ≤ b * (a + c) - (Real.sqrt 2 * c) ^ 2 := by
      by_cases hb : b = 0
      · have hq4 := hq ![2 * (a + c + 1), -(Real.sqrt 2 * c), 0]
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, mat3_apply_zero_zero, mat3_apply_zero_one, mat3_apply_zero_two,
          mat3_apply_one_zero, mat3_apply_one_one, mat3_apply_one_two, mat3_apply_two_zero,
          mat3_apply_two_one, mat3_apply_two_two, hb] at hq4
        subst hb; ring_nf at hq4 ⊢; nlinarith [sq_nonneg c, hs]
      · have hbpos : 0 < b := lt_of_le_of_ne h00 (Ne.symm hb)
        have h2 := hq ![-(Real.sqrt 2 * c), b, 0]
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, mat3_apply_zero_zero, mat3_apply_zero_one, mat3_apply_zero_two,
          mat3_apply_one_zero, mat3_apply_one_one, mat3_apply_one_two, mat3_apply_two_zero,
          mat3_apply_two_one, mat3_apply_two_two] at h2
        exact nonneg_of_mul_nonneg_right
          (by ring_nf at h2 ⊢; linarith : 0 ≤ b * (b * (a + c) - (Real.sqrt 2 * c) ^ 2)) hbpos
    refine ⟨posSemidef_mat2_iff.mpr ⟨by simp [rhoMat], h00, h11, ?_⟩, by linarith⟩
    rw [det_fin2]; simpa [rhoMat, sq] using hdet
  · rintro ⟨hρ, hca⟩
    refine ⟨mat3_transpose _ _ _ _ _ _ _ _ _, fun x ↦ ?_⟩
    have h2 := hρ.dotProduct_mulVec_nonneg ![x 0, x 1]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, rhoMat, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, mat2_apply_zero_zero, mat2_apply_zero_one,
      mat2_apply_one_zero, mat2_apply_one_one] at h2
    have hquad :
        star x ⬝ᵥ
          (mat3 b (Real.sqrt 2 * c) 0 (Real.sqrt 2 * c) (a + c) 0 0 0 (a - c) *ᵥ x) =
        (x 0 * (b * x 0 + Real.sqrt 2 * c * x 1) +
          x 1 * (Real.sqrt 2 * c * x 0 + (a + c) * x 1)) + (a - c) * x 2 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
        mat3_apply_zero_zero, mat3_apply_zero_one, mat3_apply_zero_two, mat3_apply_one_zero,
        mat3_apply_one_one, mat3_apply_one_two, mat3_apply_two_zero, mat3_apply_two_one,
        mat3_apply_two_two]; ring
    rw [hquad]
    linarith [mul_nonneg (sub_nonneg.mpr hca) (sq_nonneg (x 2))]

private lemma rank2_sym2_not_extreme_H {M : symMat2} (hM : M ∈ coneSym2Plus)
    (hdet_ne : M.1.det ≠ 0) :
    ∀ K : Set symMat2, K = coneSym2Plus ∨ K = coneSym2Plus ∩ halfSpaceH →
      M ∈ K → ¬ IsExtremeRay K M := by
  intro K hK hMK hext
  have h10 : M.1 1 0 = M.1 0 1 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ N 0 1) M.2
  have hpsd := posSemidef_mat2_iff.mp hM
  rw [det_fin2, h10, ← sq] at hpsd hdet_ne
  have hdet_pos : 0 < M.1 0 0 * M.1 1 1 - M.1 0 1 ^ 2 :=
    lt_of_le_of_ne hpsd.2.2.2 (Ne.symm hdet_ne)
  have h00_pos : 0 < M.1 0 0 := by
    by_contra h0
    have h0eq : M.1 0 0 = 0 := le_antisymm (not_lt.mp h0) hpsd.2.1
    rw [h0eq, zero_mul] at hdet_pos; nlinarith [sq_nonneg (M.1 0 1)]
  have h11_pos : 0 < M.1 1 1 := by
    by_contra h1
    have h1eq : M.1 1 1 = 0 := le_antisymm (not_lt.mp h1) hpsd.2.2.1
    rw [h1eq, mul_zero] at hdet_pos; nlinarith [sq_nonneg (M.1 0 1)]
  let ε : ℝ := min (M.1 0 0 / 2) ((M.1 0 0 * M.1 1 1 - M.1 0 1 ^ 2) / (2 * M.1 1 1 + 1))
  have hε_pos : 0 < ε := lt_min (half_pos h00_pos) (div_pos hdet_pos (by linarith))
  let Y : symMat2 := ⟨mat2 ε 0 0 0, by change (mat2 ε 0 0 0)ᵀ = _; simp⟩
  let Z : symMat2 := ⟨M.1 - Y.1, by change (M.1 - Y.1)ᵀ = _; rw [Matrix.transpose_sub, M.2, Y.2]⟩
  have hY_psd : Y ∈ coneSym2Plus :=
    posSemidef_mat2_iff.mpr ⟨Y.2, hε_pos.le, le_rfl, by rw [det_fin2]; simp [Y]⟩
  have hZ_psd : Z ∈ coneSym2Plus := by
    refine posSemidef_mat2_iff.mpr ⟨Z.2, ?_, by simpa [Z, Y] using hpsd.2.2.1, ?_⟩
    · simp only [Z, Y, Matrix.sub_apply, mat2_apply_zero_zero]
      linarith [min_le_left (M.1 0 0 / 2)
        ((M.1 0 0 * M.1 1 1 - M.1 0 1 ^ 2) / (2 * M.1 1 1 + 1))]
    · rw [det_fin2]
      have hε_le := min_le_right (M.1 0 0 / 2)
        ((M.1 0 0 * M.1 1 1 - M.1 0 1 ^ 2) / (2 * M.1 1 1 + 1))
      have hmul : ε * (2 * M.1 1 1 + 1) ≤ M.1 0 0 * M.1 1 1 - M.1 0 1 ^ 2 :=
        (le_div_iff₀ (by linarith)).mp hε_le
      simp only [Z, Y, Matrix.sub_apply, Fin.isValue, mat2_apply_zero_zero, mat2_apply_zero_one,
        mat2_apply_one_zero, mat2_apply_one_one, sub_zero, h10]; nlinarith
  have hY_mem : Y ∈ K := by
    rcases hK with rfl | rfl
    · exact hY_psd
    · exact ⟨hY_psd, by simp [halfSpaceH, Y]⟩
  have hZ_mem : Z ∈ K := by
    rcases hK with rfl | rfl
    · exact hZ_psd
    · refine ⟨hZ_psd, ?_⟩
      have hMH : Real.sqrt 2 * M.1 0 1 ≤ M.1 1 1 := hMK.2
      change Real.sqrt 2 * Z.1 0 1 ≤ Z.1 1 1
      simpa [Z, Y] using hMH
  obtain ⟨r, _, hr⟩ := hext.2.2 Y hY_mem Z hZ_mem (Subtype.ext (add_sub_cancel _ _))
  have h00 := congrArg (fun N : symMat2 ↦ N.1 0 0) hr
  have h11 := congrArg (fun N : symMat2 ↦ N.1 1 1) hr
  simp only [Y, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, mat2_apply_zero_zero,
    mat2_apply_one_one] at h00 h11
  nlinarith

private lemma extreme_sym2_iff_rank_one {M : symMat2} (hM : M ∈ coneSym2Plus) (hM0 : M ≠ 0) :
    IsExtremeRay coneSym2Plus M ↔ M.1.det = 0 := by
  have h10 : M.1 1 0 = M.1 0 1 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ N 0 1) M.2
  have hpsd := posSemidef_mat2_iff.mp hM
  rw [det_fin2, h10, ← sq] at hpsd
  constructor
  · intro hext
    by_contra hdet_ne
    exact rank2_sym2_not_extreme_H hM hdet_ne coneSym2Plus (Or.inl rfl) hM hext
  · intro hdet
    rw [det_fin2, h10, ← sq] at hdet
    refine ⟨hM, hM0, fun Y hY Z hZ hYZ ↦ ?_⟩
    have hYpsd := posSemidef_mat2_iff.mp hY
    have hZpsd := posSemidef_mat2_iff.mp hZ
    have hY10 : Y.1 1 0 = Y.1 0 1 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ N 0 1) Y.2
    have hZ10 : Z.1 1 0 = Z.1 0 1 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ N 0 1) Z.2
    rw [det_fin2, hY10, ← sq] at hYpsd
    rw [det_fin2, hZ10, ← sq] at hZpsd
    have h00_eq : Y.1 0 0 + Z.1 0 0 = M.1 0 0 :=
      congrArg (fun N : symMat2 ↦ N.1 0 0) hYZ
    by_cases h00 : M.1 0 0 = 0
    · have h01 : M.1 0 1 = 0 := by nlinarith [sq_nonneg (M.1 0 1)]
      have h11_pos : M.1 1 1 ≠ 0 := fun h11 ↦ hM0 (Subtype.ext (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]))
      have hY00 : Y.1 0 0 = 0 := by linarith [hYpsd.2.1, hZpsd.2.1]
      have hY01 : Y.1 0 1 = 0 := by nlinarith [hYpsd.2.2.2]
      refine ⟨Y.1 1 1 / M.1 1 1, div_nonneg hYpsd.2.2.1 hpsd.2.2.1, Subtype.ext ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hY00, hY01, hY10, h00, h01, h10, div_mul_cancel₀ _ h11_pos]
    · have h00_pos : 0 < M.1 0 0 := lt_of_le_of_ne hpsd.2.1 (Ne.symm h00)
      let v : Fin 2 → ℝ := ![-M.1 0 1, M.1 0 0]
      have hMv : star v ⬝ᵥ (M.1 *ᵥ v) = 0 := by
        simp only [v, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [hdet]
      have hYv : 0 ≤ star v ⬝ᵥ (Y.1 *ᵥ v) := hY.dotProduct_mulVec_nonneg v
      have hZv : 0 ≤ star v ⬝ᵥ (Z.1 *ᵥ v) := hZ.dotProduct_mulVec_nonneg v
      have hsum_v : star v ⬝ᵥ (Y.1 *ᵥ v) + star v ⬝ᵥ (Z.1 *ᵥ v) = 0 := by
        have hYZm : Y.1 + Z.1 = M.1 := congrArg Subtype.val hYZ
        rw [← hMv, ← hYZm, Matrix.add_mulVec, dotProduct_add]
      have hYq : Y.1 0 0 * M.1 0 1 ^ 2 - 2 * Y.1 0 1 * M.1 0 1 * M.1 0 0 +
          Y.1 1 1 * M.1 0 0 ^ 2 = 0 := by
        have h0 : star v ⬝ᵥ (Y.1 *ᵥ v) = 0 := by linarith
        simp only [v, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hY10,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
        linarith
      have hY0 : -Y.1 0 0 * M.1 0 1 + Y.1 0 1 * M.1 0 0 = 0 := by
        by_cases hY00 : Y.1 0 0 = 0
        · have : Y.1 0 1 = 0 := by nlinarith [hYpsd.2.2.2, sq_nonneg (Y.1 0 1)]
          simp [hY00, this]
        · nlinarith [sq_nonneg (-Y.1 0 0 * M.1 0 1 + Y.1 0 1 * M.1 0 0),
            mul_nonneg hYpsd.2.2.2 (sq_nonneg (M.1 0 0)), hYq]
      have hY1 : -Y.1 0 1 * M.1 0 1 + Y.1 1 1 * M.1 0 0 = 0 := by
        have : M.1 0 0 * (-Y.1 0 1 * M.1 0 1 + Y.1 1 1 * M.1 0 0) = 0 := by
          linear_combination hYq + M.1 0 1 * hY0
        exact (mul_eq_zero.mp this).resolve_left h00
      refine ⟨Y.1 0 0 / M.1 0 0, div_nonneg hYpsd.2.1 h00_pos.le, Subtype.ext ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, SetLike.val_smul, Matrix.smul_apply,
          smul_eq_mul]
      · exact (div_mul_cancel₀ _ h00).symm
      · rw [div_mul_eq_mul_div, eq_div_iff h00]; linarith
      · rw [hY10, h10, div_mul_eq_mul_div, eq_div_iff h00]; linarith
      · rw [div_mul_eq_mul_div, eq_div_iff h00]
        have h3 : M.1 0 0 * (Y.1 1 1 * M.1 0 0 - Y.1 0 0 * M.1 1 1) = 0 := by
          linear_combination M.1 0 0 * hY1 + M.1 0 1 * hY0 - Y.1 0 0 * hdet
        linarith [(mul_eq_zero.mp h3).resolve_left h00]

/-- Extreme rays of `C_+` correspond under `ρ` to extreme rays of `S(E)_+` contained in `H`. -/
theorem convexity_lemma_iii (a b c : ℝ) :
    IsExtremeRay coneCPlus (a, b, c) ↔
      IsExtremeRay coneSym2Plus (rhoEquiv (a, b, c)) ∧ rhoEquiv (a, b, c) ∈ halfSpaceH := by
  have heq : ∀ p : ℝ × ℝ × ℝ, p ∈ coneCPlus ↔ rhoEquiv p ∈ coneSym2Plus ∩ halfSpaceH :=
    fun p ↦ convexity_lemma_ii p.1 p.2.1 p.2.2
  have htrans : IsExtremeRay coneCPlus (a, b, c) ↔
      IsExtremeRay (coneSym2Plus ∩ halfSpaceH) (rhoEquiv (a, b, c)) := by
    constructor
    · rintro ⟨hp, hp0, hext⟩
      refine ⟨(heq _).mp hp, fun h0 ↦ hp0 (rhoEquiv.injective (by simpa using h0)),
        fun Y hY Z hZ hYZ ↦ ?_⟩
      obtain ⟨y, rfl⟩ := rhoEquiv.surjective Y
      obtain ⟨z, rfl⟩ := rhoEquiv.surjective Z
      have hyz : y + z = (a, b, c) := rhoEquiv.injective (by simpa [map_add] using hYZ)
      obtain ⟨r, hr, hyr⟩ := hext y ((heq y).mpr hY) z ((heq z).mpr hZ) hyz
      exact ⟨r, hr, by rw [hyr, map_smul]⟩
    · rintro ⟨hM, hM0, hext⟩
      refine ⟨(heq _).mpr hM, fun h0 ↦ hM0 (by rw [h0, map_zero]), fun y hy z hz hyz ↦ ?_⟩
      obtain ⟨r, hr, hyr⟩ := hext (rhoEquiv y) ((heq y).mp hy) (rhoEquiv z) ((heq z).mp hz)
        (by rw [← map_add, hyz])
      exact ⟨r, hr, rhoEquiv.injective (by rw [map_smul]; exact hyr)⟩
  rw [htrans]
  constructor
  · rintro ⟨⟨hM, hMH⟩, hM0, hext⟩
    refine ⟨(extreme_sym2_iff_rank_one hM hM0).mpr ?_, hMH⟩
    by_contra hdet_ne
    exact rank2_sym2_not_extreme_H hM hdet_ne (coneSym2Plus ∩ halfSpaceH) (Or.inr rfl)
      ⟨hM, hMH⟩ ⟨⟨hM, hMH⟩, hM0, hext⟩
  · rintro ⟨⟨hM, hM0, hext⟩, hMH⟩
    exact ⟨⟨hM, hMH⟩, hM0, fun Y hY Z hZ hYZ ↦ hext Y hY.1 Z hZ.1 hYZ⟩

private lemma mu3_mulVec_eq_zero_iff (a b c : ℝ) (x : Fin 3 → ℝ) :
    mu3 a b c *ᵥ x = 0 ↔
      rhoMat a b c *ᵥ ![x 1, (x 0 + x 2) / Real.sqrt 2] = 0 ∧ (a - c) * (x 0 - x 2) = 0 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  constructor
  · intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mu3_apply, Fin.isValue,
      Pi.zero_apply] at h0 h1 h2
    norm_num at h0 h1 h2
    refine ⟨?_, by nlinarith⟩
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, rhoMat, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        mat2_apply_zero_zero, mat2_apply_zero_one, mat2_apply_one_zero, mat2_apply_one_one]
    · field_simp; linarith
    · field_simp; ring_nf; rw [hs]; linarith
  · rintro ⟨hr, hd⟩
    have hr0 := congrFun hr 0; have hr1 := congrFun hr 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rhoMat, Fin.isValue, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mat2_apply_zero_zero, mat2_apply_zero_one,
      mat2_apply_one_zero, mat2_apply_one_one] at hr0 hr1
    have hmul := congrArg (Real.sqrt 2 * ·) hr1
    field_simp at hmul hr0; ring_nf at hmul hr0; rw [hs] at hmul
    have hsum : 2 * c * x 1 + (a + c) * (x 0 + x 2) = 0 := by linarith
    rcases mul_eq_zero.mp hd with hac | hx02
    · have ha : a = c := sub_eq_zero.mp hac
      subst ha
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mu3_apply] <;> linarith
    · have hx : x 0 = x 2 := sub_eq_zero.mp hx02
      rw [hx] at hr0 hsum
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mu3_apply, hx] <;> linarith

private lemma finrank_ker_rankOne_fin2 {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M ≠ 0)
    (hdet : M.det = 0) : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 1 := by
  have hle : Module.finrank ℝ (LinearMap.ker M.mulVecLin) < 2 := by
    by_contra hge
    have hge2 : Module.finrank ℝ (Fin 2 → ℝ) ≤ Module.finrank ℝ (LinearMap.ker M.mulVecLin) := by
      simpa using not_lt.mp hge
    have htop : LinearMap.ker M.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hge2)
    exact hM (ext fun i j ↦ by
      have hj : Pi.single j (1 : ℝ) ∈ LinearMap.ker M.mulVecLin := htop ▸ Submodule.mem_top
      have h0 := congrFun (LinearMap.mem_ker.mp hj) i
      fin_cases j <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0)
  have hpos : 0 < Module.finrank ℝ (LinearMap.ker M.mulVecLin) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact ⟨⟨v, LinearMap.mem_ker.mpr hv⟩, fun h0 ↦ hv_ne (congrArg Subtype.val h0)⟩
  omega

private lemma rhoMat_ne_zero_of_mu3_ne_zero {a b c : ℝ} (hT0 : mu3 a b c ≠ 0) :
    rhoMat a b c ≠ 0 := by
  intro h0
  have hb0 : b = 0 := by simpa [rhoMat] using congrArg (fun M ↦ M 0 0) h0
  have hc0 : c = 0 := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h0
    simp only [rhoMat, mat2_apply_zero_one, Matrix.zero_apply, mul_eq_zero] at this
    exact this.resolve_left (Real.sqrt_pos.mpr (by norm_num)).ne'
  have ha0 : a = 0 := by simpa [rhoMat, hc0] using congrArg (fun M ↦ M 1 1) h0
  exact hT0 (by ext i j; fin_cases i <;> fin_cases j <;> simp [hb0, hc0, ha0])

/-- If `T = μ(a, b, c)` is positive semidefinite, nonzero, has nontrivial kernel, and satisfies
`0 < a - c`, then `(a, b, c)` lies on an extreme ray of `C_+`, `ρ(T)` has rank `1`, and `ker T` is
the `1`-dimensional image of `ker ρ(T)` under `basisE`. -/
theorem convexity_prop_one {a b c : ℝ} (hT : (mu3 a b c).PosSemidef) (hT0 : mu3 a b c ≠ 0)
    (hker : LinearMap.ker (mu3 a b c).mulVecLin ≠ ⊥) (hac : 0 < a - c) :
    IsExtremeRay coneCPlus (a, b, c) ∧
      (rhoMat a b c).det = 0 ∧ rhoMat a b c ≠ 0 ∧
      LinearMap.ker (mu3 a b c).mulVecLin =
        (LinearMap.ker (rhoMat a b c).mulVecLin).map basisE.mulVecLin ∧
      Module.finrank ℝ (LinearMap.ker (mu3 a b c).mulVecLin) = 1 := by
  have hlem2 := (convexity_lemma_ii a b c).mp hT
  have hρ_ne : rhoMat a b c ≠ 0 := rhoMat_ne_zero_of_mu3_ne_zero hT0
  have hM0 : rhoEquiv (a, b, c) ≠ 0 := fun h ↦ hρ_ne (congrArg Subtype.val h)
  obtain ⟨v, hv_ker, hv_ne⟩ := (Submodule.ne_bot_iff _).mp hker
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mu3_mulVec_eq_zero_iff] at hv_ker
  have hv02 : v 0 = v 2 := by
    have := (mul_eq_zero.mp hv_ker.2).resolve_left hac.ne'; linarith
  let u : Fin 2 → ℝ := ![v 1, (v 0 + v 2) / Real.sqrt 2]
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hu0' : v 1 = 0 := by simpa [u] using congrFun hu0 0
    have hu1' : (v 0 + v 2) / Real.sqrt 2 = 0 := by simpa [u] using congrFun hu0 1
    have h02' : v 0 + v 2 = 0 := (div_eq_zero_iff.mp hu1').resolve_right
      (Real.sqrt_pos.mpr (by norm_num)).ne'
    exact hv_ne (funext fun i ↦ by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply] <;>
        linarith)
  have hdet : (rhoMat a b c).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu_ne, hv_ker.1⟩
  have hext : IsExtremeRay coneCPlus (a, b, c) :=
    (convexity_lemma_iii a b c).mpr
      ⟨(extreme_sym2_iff_rank_one hlem2.1 hM0).mpr hdet, hlem2.2⟩
  have hker_eq : LinearMap.ker (mu3 a b c).mulVecLin =
      (LinearMap.ker (rhoMat a b c).mulVecLin).map basisE.mulVecLin := by
    ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro hx
      rw [mu3_mulVec_eq_zero_iff] at hx
      have hx02 : x 0 = x 2 := by
        have := (mul_eq_zero.mp hx.2).resolve_left hac.ne'; linarith
      refine ⟨![x 1, (x 0 + x 2) / Real.sqrt 2], hx.1, ?_⟩
      have hs0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [← hx02]
      ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp; rw [hsq]; ring
      · simp [Matrix.mulVec, dotProduct]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp; rw [hsq]; linarith
    · rintro ⟨w, hw, rfl⟩
      rw [mu3_mulVec_eq_zero_iff]
      have hs0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hE0 : (basisE *ᵥ w) 0 = w 1 / Real.sqrt 2 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_inv_mul]
      have hE1 : (basisE *ᵥ w) 1 = w 0 := by simp [Matrix.mulVec, dotProduct]
      have hE2 : (basisE *ᵥ w) 2 = w 1 / Real.sqrt 2 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_inv_mul]
      rw [hE0, hE1, hE2]
      refine ⟨?_, by ring⟩
      have heq : ![w 0, (w 1 / Real.sqrt 2 + w 1 / Real.sqrt 2) / Real.sqrt 2] = w := by
        ext i; fin_cases i
        · rfl
        · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          field_simp; rw [hsq]; ring
      rwa [heq]
  have hfin : Module.finrank ℝ (LinearMap.ker (mu3 a b c).mulVecLin) = 1 := by
    have hinj : Function.Injective basisE.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      have h0 : w 0 = 0 := by simpa [Matrix.mulVec, dotProduct] using congrFun hw 1
      have h1 : w 1 = 0 := by
        have h : (Real.sqrt 2)⁻¹ * w 1 = 0 := by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hw 0
        exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne')
      ext i; fin_cases i <;> simp [h0, h1]
    rw [hker_eq, ← (Submodule.equivMapOfInjective basisE.mulVecLin hinj _).finrank_eq,
      finrank_ker_rankOne_fin2 hρ_ne hdet]
  exact ⟨hext, hdet, hρ_ne, hker_eq, hfin⟩

/-- When `T = μ(a, b, c)` is positive semidefinite and satisfies `0 < a - c`, every nonzero
`ξ ∈ ker T` has all complex roots of `lagrangePoly 1 ξ` and `intervalFourier 1 ξ` on `ℝ`. -/
theorem convexity_prop_one_roots_real {a b c : ℝ} (hT : (mu3 a b c).PosSemidef)
    (hac : 0 < a - c) {ξ : Fin 3 → ℝ} (hξ_ne : ξ ≠ 0) (hξ_ker : mu3 a b c *ᵥ ξ = 0) :
    (∀ s : ℂ, lagrangePoly 1 ξ s = 0 → s.im = 0) ∧
      (∀ s : ℂ, intervalFourier 1 ξ s = 0 → s.im = 0) := by
  suffices hlag : ∀ s : ℂ, lagrangePoly 1 ξ s = 0 → s.im = 0 from
    ⟨hlag, intervalFourier_roots_real_of_lagrange hlag⟩
  have hξ_eq := (mu3_mulVec_eq_zero_iff a b c ξ).mp hξ_ker
  have h02 : ξ 0 = ξ 2 := by
    have := (mul_eq_zero.mp hξ_eq.2).resolve_left hac.ne'; linarith
  by_cases h0 : ξ 0 = 0
  · have h1 : ξ 1 ≠ 0 := fun h1 ↦ hξ_ne (by ext i; fin_cases i <;> simp [h0, h1, ← h02])
    have hξs : ξ = ξ 1 • ![0, 1, 0] := by ext i; fin_cases i <;> simp [h0, ← h02]
    rw [hξs]; intro s hs; rw [lagrangePoly_smul, lagrangePoly_one_eq] at hs
    have hpoly : ((0 : ℝ) : ℂ) * s * (s - 2 * Real.pi) +
        ((1 : ℝ) : ℂ) * (s + 2 * Real.pi) * (s - 2 * Real.pi) +
        ((0 : ℝ) : ℂ) * (s + 2 * Real.pi) * s =
        (s + 2 * Real.pi) * (s - 2 * Real.pi) := by push_cast; ring
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hpoly, mul_eq_zero,
      or_iff_right (Complex.ofReal_ne_zero.mpr h1)] at hs
    rcases hs with hs1 | hs2
    · rw [eq_neg_of_add_eq_zero_left hs1]; simp
    · rw [sub_eq_zero.mp hs2]; simp
  · let x : ℝ := ξ 1 / ξ 0
    have hξs : ξ = ξ 0 • ![1, x, 1] := by
      ext i; fin_cases i <;> simp [x, ← h02, mul_div_cancel₀ _ h0]
    have hrow1 := congrFun hξ_eq.1 1
    simp only [rhoMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, mat2_apply_one_zero, mat2_apply_one_one,
      Pi.zero_apply] at hrow1
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hrow1' : 2 * c * ξ 1 + (a + c) * (ξ 0 + ξ 2) = 0 := by
      have hmul := congrArg (Real.sqrt 2 * ·) hrow1
      field_simp at hmul; ring_nf at hmul; rw [hs] at hmul; linarith
    have hcx : c * x = -(a + c) := by
      have hlin : c * ξ 1 = -(a + c) * ξ 0 := by rw [← h02] at hrow1'; linarith
      simp only [x]; field_simp; linarith
    have hx_nonneg : 0 ≤ x * (x + 2) := by
      have hac_nonneg : 0 ≤ a + c :=
        (posSemidef_mat2_iff.mp ((convexity_lemma_ii a b c).mp hT).1).2.2.1
      by_cases hc : c = 0
      · rw [hc, zero_mul] at hcx; linarith
      · rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
        · have hx_ge : 0 ≤ x := by
            have : x = -(a + c) / c := by rw [← hcx]; field_simp
            rw [this]; exact div_nonneg_of_nonpos (by linarith) hc_neg.le
          nlinarith
        · have hx_lt : x < -2 := by
            have : x = -(a + c) / c := by rw [← hcx]; field_simp
            rw [this, div_lt_iff₀ hc_pos]; linarith
          nlinarith
    intro s hs0
    rw [hξs, lagrangePoly_smul, lagrangePoly_one_vec, mul_eq_zero,
      or_iff_right (Complex.ofReal_ne_zero.mpr h0), neg_eq_zero] at hs0
    exact (polyM1_roots_real_iff x).mpr hx_nonneg s hs0

/-- If `T = μ(a, b, c)` is positive semidefinite, nonzero, satisfies `a - c = 0`, and does not lie
on an extreme ray of `C_+`, then `ker T = ℝ (1, 0, -1)` (`1`-dimensional). -/
theorem convexity_prop_two {a b c : ℝ} (hT : (mu3 a b c).PosSemidef) (hT0 : mu3 a b c ≠ 0)
    (hac : a - c = 0) (hnot : ¬ IsExtremeRay coneCPlus (a, b, c)) :
    LinearMap.ker (mu3 a b c).mulVecLin = Submodule.span ℝ {![1, 0, -1]} ∧
      Module.finrank ℝ (LinearMap.ker (mu3 a b c).mulVecLin) = 1 := by
  have hlem2 := (convexity_lemma_ii a b c).mp hT
  have hρ_ne : rhoMat a b c ≠ 0 := rhoMat_ne_zero_of_mu3_ne_zero hT0
  have hM0 : rhoEquiv (a, b, c) ≠ 0 := fun h ↦ hρ_ne (congrArg Subtype.val h)
  have hdet_ne : (rhoMat a b c).det ≠ 0 := fun hdet ↦
    hnot ((convexity_lemma_iii a b c).mpr ⟨(extreme_sym2_iff_rank_one hlem2.1 hM0).mpr hdet,
      hlem2.2⟩)
  have hker_eq : LinearMap.ker (mu3 a b c).mulVecLin = Submodule.span ℝ {![1, 0, -1]} := by
    ext x; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mu3_mulVec_eq_zero_iff,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨hxρ, _⟩
      have hw0 : ![x 1, (x 0 + x 2) / Real.sqrt 2] = 0 := Matrix.mulVec_injective_of_isUnit
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)) (by simpa using hxρ)
      have hx1 : x 1 = 0 := by simpa using congrFun hw0 0
      have hx02 : x 0 + x 2 = 0 := by
        have h1 : (x 0 + x 2) / Real.sqrt 2 = 0 := by simpa using congrFun hw0 1
        exact (div_eq_zero_iff.mp h1).resolve_right (Real.sqrt_pos.mpr (by norm_num)).ne'
      exact ⟨x 0, funext fun i ↦ by (fin_cases i <;> simp [hx1]); linarith⟩
    · rintro ⟨r, rfl⟩
      refine ⟨?_, by rw [hac, zero_mul]⟩
      have hs0 : ![((r • (![1, 0, -1] : Fin 3 → ℝ)) 1),
          ((r • (![1, 0, -1] : Fin 3 → ℝ)) 0 +
            (r • (![1, 0, -1] : Fin 3 → ℝ)) 2) / Real.sqrt 2] = 0 := by ext i; fin_cases i <;> simp
      rw [hs0, Matrix.mulVec_zero]
  have hne : (![1, 0, -1] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  exact ⟨hker_eq, by rw [hker_eq, finrank_span_singleton hne]⟩

/-- If `T = μ(a, b, c)` is positive semidefinite, satisfies `a - c = 0`, and lies on an extreme ray
of `C_+`, then `ker T` is `2`-dimensional. -/
theorem convexity_prop_three {a b c : ℝ} (hT : (mu3 a b c).PosSemidef)
    (hac : a - c = 0) (hext : IsExtremeRay coneCPlus (a, b, c)) :
    Module.finrank ℝ (LinearMap.ker (mu3 a b c).mulVecLin) = 2 := by
  have hlem2 := (convexity_lemma_ii a b c).mp hT
  have hlem3 := (convexity_lemma_iii a b c).mp hext
  have hρ_ne : rhoMat a b c ≠ 0 := fun h ↦ hlem3.1.2.1 (Subtype.ext h)
  have hdet : (rhoMat a b c).det = 0 :=
    (extreme_sym2_iff_rank_one hlem2.1 hlem3.1.2.1).mp hlem3.1
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x ↦ ![x 1, (x 0 + x 2) / Real.sqrt 2]
      map_add' := fun x y ↦ by ext i; (fin_cases i <;> simp); ring
      map_smul' := fun r x ↦ by ext i; (fin_cases i <;> simp); ring }
  have hker_f : LinearMap.ker f = Submodule.span ℝ {![1, 0, -1]} := by
    ext x; simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, f,
      Submodule.mem_span_singleton]
    constructor
    · intro hx
      have hx1 : x 1 = 0 := by simpa using congrFun hx 0
      have hx02 : x 0 + x 2 = 0 := by
        have h1 : (x 0 + x 2) / Real.sqrt 2 = 0 := by simpa using congrFun hx 1
        exact (div_eq_zero_iff.mp h1).resolve_right (Real.sqrt_pos.mpr (by norm_num)).ne'
      exact ⟨x 0, funext fun i ↦ by (fin_cases i <;> simp [hx1]); linarith⟩
    · rintro ⟨r, rfl⟩; ext i; fin_cases i <;> simp
  have hsurj : Function.Surjective f := fun w ↦ by
    refine ⟨![w 1 * Real.sqrt 2 / 2, w 0, w 1 * Real.sqrt 2 / 2], ?_⟩
    have hs0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext i; fin_cases i
    · rfl
    · simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      field_simp; ring
  have hpre : LinearMap.ker (mu3 a b c).mulVecLin =
      (LinearMap.ker (rhoMat a b c).mulVecLin).comap f := by
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_comap, f,
      LinearMap.coe_mk, AddHom.coe_mk, mu3_mulVec_eq_zero_iff, hac, zero_mul, and_true]
  rw [hpre]
  have hrk2 := LinearMap.finrank_range_add_finrank_ker
    (f.domRestrict ((LinearMap.ker (rhoMat a b c).mulVecLin).comap f))
  have hrange_eq : LinearMap.range
      (f.domRestrict ((LinearMap.ker (rhoMat a b c).mulVecLin).comap f)) =
      LinearMap.ker (rhoMat a b c).mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists,
      Submodule.mem_comap]
    exact ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ let ⟨x, hx⟩ := hsurj y; ⟨x, hx.symm ▸ hy, hx⟩⟩
  have hker_dom : LinearMap.ker
      (f.domRestrict ((LinearMap.ker (rhoMat a b c).mulVecLin).comap f)) ≃ₗ[ℝ]
      LinearMap.ker f :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, by simp [LinearMap.mem_ker.mp x.2]⟩, x.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hfin_kerf : Module.finrank ℝ (LinearMap.ker f) = 1 := by
    rw [hker_f, finrank_span_singleton (fun h ↦ by simpa using congrFun h 0)]
  rw [hrange_eq, finrank_ker_rankOne_fin2 hρ_ne hdet, LinearEquiv.finrank_eq hker_dom,
    hfin_kerf] at hrk2
  linarith

/-- Sharpness counterexample when `a > 0` yet `a - c = 0`: `T = μ(1, 2, 1)` is positive
semidefinite and nonzero with `1`-dimensional kernel `ℝ (1, 0, -1)`, and does not lie on an
extreme ray of `C_+`. -/
theorem convexity_prop_a_pos_counterexample :
    let T := mu3 1 2 1
    (1 : ℝ) > 0 ∧ (1 - 1 : ℝ) = 0 ∧ T.PosSemidef ∧ T ≠ 0 ∧
      ¬ IsExtremeRay coneCPlus (1, 2, 1) ∧
      LinearMap.ker T.mulVecLin = Submodule.span ℝ {![1, 0, -1]} := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hT_psd : (mu3 1 2 1).PosSemidef := (convexity_lemma_ii 1 2 1).mpr ⟨by
    refine posSemidef_mat2_iff.mpr ⟨by simp [rhoEquiv, rhoMat],
      by norm_num [rhoEquiv, rhoMat], by norm_num [rhoEquiv, rhoMat], ?_⟩
    rw [det_fin2]
    simp only [rhoEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, rhoMat,
      mat2_apply_zero_zero, mat2_apply_zero_one, mat2_apply_one_zero, mat2_apply_one_one, mul_one]
    nlinarith, by
    change Real.sqrt 2 * (rhoMat 1 2 1) 0 1 ≤ (rhoMat 1 2 1) 1 1
    simp only [rhoMat, mat2_apply_zero_one, mat2_apply_one_one, mul_one]; nlinarith⟩
  have hT_ne : mu3 1 2 1 ≠ 0 := fun h ↦ by
    have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 1) h; simp at this
  have hnot : ¬ IsExtremeRay coneCPlus (1, 2, 1) := by
    intro hext
    have hdet := (extreme_sym2_iff_rank_one ((convexity_lemma_ii 1 2 1).mp hT_psd).1
      ((convexity_lemma_iii 1 2 1).mp hext).1.2.1).mp ((convexity_lemma_iii 1 2 1).mp hext).1
    rw [det_fin2] at hdet
    simp only [rhoEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, rhoMat,
      mat2_apply_zero_zero, mat2_apply_zero_one, mat2_apply_one_zero, mat2_apply_one_one,
      mul_one] at hdet
    nlinarith
  exact ⟨by norm_num, by norm_num, hT_psd, hT_ne, hnot,
    (convexity_prop_two hT_psd hT_ne (by norm_num) hnot).1⟩

private lemma real_linear_root_im_zero {p q : ℝ} (hpq : p ≠ 0 ∨ q ≠ 0) {s : ℂ}
    (hs : (p : ℂ) * s + (q : ℂ) = 0) : s.im = 0 := by
  have him := congrArg Complex.im hs
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.zero_im] at him
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_eq_zero] at hs
    exact absurd hs (hpq.resolve_left (not_not.mpr rfl))
  · exact (mul_eq_zero.mp him).resolve_left hp

/-- Combining cases `(1)–(3)` of the convexity trichotomy: for any nonzero positive semidefinite
`T = μ(a, b, c)`, every nonzero kernel vector `ξ ∈ ker T` has all complex roots of
`lagrangePoly 1 ξ` and `intervalFourier 1 ξ` on `ℝ`. -/
theorem mu3_ker_roots_real {a b c : ℝ} (hT : (mu3 a b c).PosSemidef) (hT0 : mu3 a b c ≠ 0)
    {ξ : Fin 3 → ℝ} (hξ_ne : ξ ≠ 0) (hξ_ker : mu3 a b c *ᵥ ξ = 0) :
    (∀ s : ℂ, lagrangePoly 1 ξ s = 0 → s.im = 0) ∧
      (∀ s : ℂ, intervalFourier 1 ξ s = 0 → s.im = 0) := by
  suffices hlag : ∀ s : ℂ, lagrangePoly 1 ξ s = 0 → s.im = 0 from
    ⟨hlag, intervalFourier_roots_real_of_lagrange hlag⟩
  have hlem2 := (convexity_lemma_ii a b c).mp hT
  have hca : c ≤ a := by
    have hH : Real.sqrt 2 * (rhoMat a b c) 0 1 ≤ (rhoMat a b c) 1 1 := hlem2.2
    simp only [rhoMat, mat2_apply_zero_one, mat2_apply_one_one, ← mul_assoc, ← sq,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hH
    linarith
  rcases lt_or_eq_of_le (sub_nonneg.mpr hca) with hac_pos | hac_zero
  · exact (convexity_prop_one_roots_real hT hac_pos hξ_ne hξ_ker).1
  · have hac_eq : a - c = 0 := hac_zero.symm
    have hca_eq : c = a := by linarith
    by_cases hext : IsExtremeRay coneCPlus (a, b, c)
    · have hlem3 := (convexity_lemma_iii a b c).mp hext
      have hdet : (rhoMat a b c).det = 0 :=
        (extreme_sym2_iff_rank_one hlem2.1 hlem3.1.2.1).mp hlem3.1
      rw [det_fin2] at hdet
      simp only [rhoMat, mat2_apply_zero_zero, mat2_apply_zero_one, mat2_apply_one_zero,
        mat2_apply_one_one, hca_eq] at hdet
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hab : a = 0 ∨ b = a := mul_eq_zero.mp
        (show a * (b - a) = 0 by ring_nf at hdet; rw [hsq] at hdet; linarith) |>.imp_right
        sub_eq_zero.mp
      rcases hab with ha0 | hba
      · have hc0 : c = 0 := by linarith
        have hb0 : b ≠ 0 := fun hb0 ↦ hT0 (by
          ext i j; fin_cases i <;> fin_cases j <;> simp [ha0, hb0, hc0])
        have hrow1 := congrFun hξ_ker 1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mu3_apply, Fin.isValue,
          Pi.zero_apply, ha0, hc0] at hrow1; norm_num at hrow1
        have hξ1 : ξ 1 = 0 := hrow1.resolve_left hb0
        intro s hs; rw [lagrangePoly_one_eq, hξ1] at hs
        have hfac : (ξ 0 : ℂ) * s * (s - 2 * Real.pi) +
            ((0 : ℝ) : ℂ) * (s + 2 * Real.pi) * (s - 2 * Real.pi) +
            (ξ 2 : ℂ) * (s + 2 * Real.pi) * s =
            s * (((ξ 0 + ξ 2 : ℝ) : ℂ) * s + ((2 * Real.pi * (ξ 2 - ξ 0) : ℝ) : ℂ)) := by
          push_cast; ring
        rw [hfac, mul_eq_zero] at hs
        rcases hs with rfl | hlin
        · simp
        · refine real_linear_root_im_zero (by
            by_contra h0; push Not at h0
            have := (mul_eq_zero.mp h0.2).resolve_left Real.two_pi_pos.ne'
            exact hξ_ne (by ext i; fin_cases i <;> simp [hξ1] <;> linarith)) hlin
      · have ha0 : a ≠ 0 := fun ha0 ↦ hT0 (by
          ext i j; fin_cases i <;> fin_cases j <;> simp [ha0, hba, hca_eq])
        have hrow0 := congrFun hξ_ker 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mu3_apply, Fin.isValue,
          Pi.zero_apply, hba, hca_eq] at hrow0; norm_num at hrow0
        have hξ1 : ξ 1 = -(ξ 0 + ξ 2) := by
          have := (mul_eq_zero.mp (by linarith : a * (ξ 0 + ξ 1 + ξ 2) = 0)).resolve_left ha0
          linarith
        intro s hs; rw [lagrangePoly_one_eq, hξ1] at hs
        have hlin_eq : (ξ 0 : ℂ) * s * (s - 2 * Real.pi) +
            ((-(ξ 0 + ξ 2) : ℝ) : ℂ) * (s + 2 * Real.pi) * (s - 2 * Real.pi) +
            (ξ 2 : ℂ) * (s + 2 * Real.pi) * s = ((2 * Real.pi * (ξ 2 - ξ 0) : ℝ) : ℂ) * s +
              ((4 * Real.pi ^ 2 * (ξ 0 + ξ 2) : ℝ) : ℂ) := by push_cast; ring
        rw [hlin_eq] at hs
        refine real_linear_root_im_zero (by
          by_contra h0; push Not at h0
          have := (mul_eq_zero.mp h0.1).resolve_left Real.two_pi_pos.ne'
          have := (mul_eq_zero.mp h0.2).resolve_left (by positivity)
          exact hξ_ne (by ext i; fin_cases i <;> simp [hξ1] <;> linarith)) hs
    · have hmem : ξ ∈ Submodule.span ℝ {![1, 0, -1]} :=
        (convexity_prop_two hT hT0 hac_eq hext).1 ▸ LinearMap.mem_ker.mpr hξ_ker
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hmem
      have hr : r ≠ 0 := fun hr ↦ hξ_ne (by rw [hr, zero_smul])
      intro s hs; rw [lagrangePoly_smul, lagrangePoly_one_eq] at hs
      have hlin_eq : ((1 : ℝ) : ℂ) * s * (s - 2 * Real.pi) +
          ((0 : ℝ) : ℂ) * (s + 2 * Real.pi) * (s - 2 * Real.pi) +
          ((-1 : ℝ) : ℂ) * (s + 2 * Real.pi) * s = -(((4 * Real.pi : ℝ) : ℂ) * s) := by
        push_cast; ring
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, hlin_eq, mul_eq_zero,
        or_iff_right (Complex.ofReal_ne_zero.mpr hr), neg_eq_zero,
        or_iff_right (Complex.ofReal_ne_zero.mpr (by positivity : 4 * Real.pi ≠ 0))] at hs
      rw [hs]; simp

/-- Second proof of the `N = 1` extremal real-zeros theorem via the convex cone `C_+`: shifting an
extremal eigenvalue `μ` of a non-scalar `R` satisfying `IsFormN1 R` produces a nonzero positive
semidefinite matrix `μ(a', b', c')` containing `ξ` in its kernel. -/
theorem prop_simplest_via_convexity {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsFormN1 R)
    (hR_ns : ¬ ∃ d : ℝ, R = d • 1) {μ : ℝ}
    (hμ_ext : (∀ v : Fin 3 → ℝ, star v ⬝ᵥ (R *ᵥ v) ≤ μ * (star v ⬝ᵥ v)) ∨
      (∀ v : Fin 3 → ℝ, μ * (star v ⬝ᵥ v) ≤ star v ⬝ᵥ (R *ᵥ v)))
    {ξ : Fin 3 → ℝ} (hξ_ne : ξ ≠ 0) (hξ_eig : R *ᵥ ξ = μ • ξ) :
    (∀ s : ℂ, lagrangePoly 1 ξ s = 0 → s.im = 0) ∧
      (∀ s : ℂ, intervalFourier 1 ξ s = 0 → s.im = 0) := by
  suffices hmin : ∀ {S : Matrix (Fin 3) (Fin 3) ℝ} {ν : ℝ}, IsFormN1 S →
      (¬ ∃ d : ℝ, S = d • 1) → (∀ v : Fin 3 → ℝ, ν * (star v ⬝ᵥ v) ≤ star v ⬝ᵥ (S *ᵥ v)) →
      S *ᵥ ξ = ν • ξ → (∀ s : ℂ, lagrangePoly 1 ξ s = 0 → s.im = 0) ∧
        (∀ s : ℂ, intervalFourier 1 ξ s = 0 → s.im = 0) by
    rcases hμ_ext with hmax | hm
    · obtain ⟨c, d0, d1, rfl⟩ := hR
      refine hmin (S := -mat3 d1 c c c d0 c c c d1) (ν := -μ) ⟨-c, -d0, -d1, ?_⟩ ?_ ?_ ?_
      · ext i j; fin_cases i <;> fin_cases j <;> simp
      · rintro ⟨d, hd⟩; exact hR_ns ⟨-d, by simpa [neg_smul] using neg_eq_iff_eq_neg.mp hd⟩
      · intro v; simpa [Matrix.neg_mulVec, dotProduct_neg, neg_mul] using neg_le_neg (hmax v)
      · rw [Matrix.neg_mulVec, hξ_eig, neg_smul]
    · exact hmin hR hR_ns hm hξ_eig
  intro S ν ⟨c, d0, d1, hS⟩ hS_ns hm hS_eig
  subst hS
  have hT_eq : mat3 d1 c c c d0 c c c d1 - ν • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      mu3 (d1 - ν) (d0 - ν) c := by ext i j; fin_cases i <;> fin_cases j <;> simp [mu3_apply]
  have hT_psd : (mu3 (d1 - ν) (d0 - ν) c).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun v ↦ ?_⟩
    rw [← hT_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith [hm v]
  exact mu3_ker_roots_real hT_psd
    (fun h0 ↦ hS_ns ⟨ν, sub_eq_zero.mp (hT_eq.trans h0)⟩) hξ_ne
    (by rw [← hT_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hS_eig, sub_self])

/-! ### Unconditional Non-Vacuity Witnesses -/

/-- Positive extreme-ray witness in `C_+`: `(1, 1, 1)` (with `a - c = 0`) lies on an extreme ray
of `coneCPlus`. -/
theorem isExtremeRay_coneCPlus_one_one_one : IsExtremeRay coneCPlus (1, 1, 1) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpsd : rhoEquiv (1, 1, 1) ∈ coneSym2Plus := by
    refine posSemidef_mat2_iff.mpr ⟨by simp [rhoEquiv, rhoMat],
      by norm_num [rhoEquiv, rhoMat], by norm_num [rhoEquiv, rhoMat], ?_⟩
    rw [det_fin2]
    simp only [rhoEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, rhoMat,
      mat2_apply_zero_zero, mat2_apply_zero_one, mat2_apply_one_zero, mat2_apply_one_one, mul_one]
    nlinarith
  have hne : rhoEquiv (1, 1, 1) ≠ 0 := fun h ↦ by
    have := congrArg (fun M : symMat2 ↦ M.1 0 0) h
    simp [rhoEquiv, rhoMat] at this
  have hdet : (rhoEquiv (1, 1, 1)).1.det = 0 := by
    rw [det_fin2]
    simp only [rhoEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, rhoMat,
      mat2_apply_zero_zero, mat2_apply_zero_one, mat2_apply_one_zero, mat2_apply_one_one, mul_one]
    nlinarith
  have hH : rhoEquiv (1, 1, 1) ∈ halfSpaceH := by
    change Real.sqrt 2 * (rhoMat 1 1 1) 0 1 ≤ (rhoMat 1 1 1) 1 1
    simp only [rhoMat, mat2_apply_zero_one, mat2_apply_one_one, mul_one]
    nlinarith
  exact (convexity_lemma_iii 1 1 1).mpr ⟨(extreme_sym2_iff_rank_one hpsd hne).mpr hdet, hH⟩

/-- Unconditional non-vacuity witness for `convexity_prop_three`: `T = μ(1, 1, 1)` is nonzero
and positive semidefinite with `a - c = 0`, lies on an extreme ray of `C_+`, and has
`2`-dimensional kernel. -/
theorem convexity_prop_three_witness :
    (mu3 1 1 1).PosSemidef ∧ mu3 1 1 1 ≠ 0 ∧ (1 - 1 : ℝ) = 0 ∧
      IsExtremeRay coneCPlus (1, 1, 1) ∧
      Module.finrank ℝ (LinearMap.ker (mu3 1 1 1).mulVecLin) = 2 := by
  have hT : (mu3 1 1 1).PosSemidef := isExtremeRay_coneCPlus_one_one_one.1
  have hT0 : mu3 1 1 1 ≠ 0 := fun h ↦ by
    have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h; simp at this
  exact ⟨hT, hT0, sub_self 1, isExtremeRay_coneCPlus_one_one_one,
    convexity_prop_three hT (sub_self 1) isExtremeRay_coneCPlus_one_one_one⟩

/-- Unconditional non-vacuity witness for `convexity_prop_one` and
`convexity_prop_one_roots_real`: `T = μ(2, 2, -1)` is nonzero and positive semidefinite with
`a - c = 3 > 0`, nontrivial `1`-dimensional kernel spanned by `ξ = ![1, 1, 1]`, lies on an extreme
ray of `C_+`, and all complex roots of `lagrangePoly 1 ξ` and `intervalFourier 1 ξ` are real. -/
theorem convexity_prop_one_witness :
    let T := mu3 2 2 (-1)
    let ξ : Fin 3 → ℝ := ![1, 1, 1]
    T.PosSemidef ∧ T ≠ 0 ∧ (0 : ℝ) < 2 - (-1) ∧ ξ ≠ 0 ∧ T *ᵥ ξ = 0 ∧
      IsExtremeRay coneCPlus (2, 2, -1) ∧
      (rhoMat 2 2 (-1)).det = 0 ∧ rhoMat 2 2 (-1) ≠ 0 ∧
      LinearMap.ker T.mulVecLin =
        (LinearMap.ker (rhoMat 2 2 (-1)).mulVecLin).map basisE.mulVecLin ∧
      Module.finrank ℝ (LinearMap.ker T.mulVecLin) = 1 ∧
      (∀ s : ℂ, lagrangePoly 1 ξ s = 0 → s.im = 0) ∧
      (∀ s : ℂ, intervalFourier 1 ξ s = 0 → s.im = 0) := by
  intro T ξ
  have hT_psd : T.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun x ↦ ?_⟩
    have hquad : star x ⬝ᵥ (T *ᵥ x) =
        (x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 1 - x 2) ^ 2 := by
      simp only [T, mu3_def, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
        Fin.isValue, mat3_apply_zero_zero, mat3_apply_zero_one, mat3_apply_zero_two,
        mat3_apply_one_zero, mat3_apply_one_one, mat3_apply_one_two, mat3_apply_two_zero,
        mat3_apply_two_one, mat3_apply_two_two]
      ring
    rw [hquad]; positivity
  have hT_ne : T ≠ 0 := fun h ↦ by
    have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h; simp [T] at this
  have hac : (0 : ℝ) < 2 - (-1) := by norm_num
  have hξ_ne : ξ ≠ 0 := fun h ↦ by simpa [ξ] using congrFun h 0
  have hξ_ker : T *ᵥ ξ = 0 := by
    ext i; fin_cases i <;>
      simp [T, ξ, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mu3_apply] <;> norm_num
  have hker_ne : LinearMap.ker T.mulVecLin ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    exact ⟨ξ, LinearMap.mem_ker.mpr hξ_ker, hξ_ne⟩
  obtain ⟨hext, hdet, hρ_ne, hker_eq, hfin⟩ := convexity_prop_one hT_psd hT_ne hker_ne hac
  obtain ⟨hlag, hfour⟩ := convexity_prop_one_roots_real hT_psd hac hξ_ne hξ_ker
  exact ⟨hT_psd, hT_ne, hac, hξ_ne, hξ_ker, hext, hdet, hρ_ne, hker_eq, hfin, hlag, hfour⟩

/-! ### Distribution-Level Bridge for Proposition B.1 -/

/-- Equivalence identifying `Fin 3` with `Set.Icc (-1 : ℤ) 1` via `i ↦ i - 1`. -/
@[expose] def fin3EquivSetIccOne : Fin 3 ≃ Set.Icc (-(1 : ℤ)) 1 where
  toFun i := ⟨(i : ℤ) - 1, Set.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  invFun k := ⟨(k.1 + 1).toNat, by have := Set.mem_Icc.mp k.2; omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv k := by
    rcases k with ⟨k, hk⟩; have := Set.mem_Icc.mp hk
    ext; dsimp; omega

/-- Definitional formula for `fin3EquivSetIccOne`. -/
theorem fin3EquivSetIccOne_def (i : Fin 3) :
    (fin3EquivSetIccOne i : ℤ) = (i : ℤ) - 1 := rfl

@[simp, grind =]
theorem fin3EquivSetIccOne_apply (i : Fin 3) :
    (fin3EquivSetIccOne i : ℤ) = (i : ℤ) - 1 := rfl

/-- Equivalence identifying `Fin 3` with `IccInt 1` (`Finset.Icc (-1 : ℤ) 1`) via
`i ↦ i - 1`. -/
@[expose] def fin3EquivIccIntOne : Fin 3 ≃ IccInt 1 where
  toFun i := ⟨(i : ℤ) - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  invFun k := ⟨(k.1 + 1).toNat, by have := Finset.mem_Icc.mp k.2; omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv k := by
    rcases k with ⟨k, hk⟩; have := Finset.mem_Icc.mp hk
    ext; dsimp; omega

/-- Definitional formula for `fin3EquivIccIntOne`. -/
theorem fin3EquivIccIntOne_def (i : Fin 3) :
    (fin3EquivIccIntOne i : ℤ) = (i : ℤ) - 1 := rfl

@[simp, grind =]
theorem fin3EquivIccIntOne_apply (i : Fin 3) :
    (fin3EquivIccIntOne i : ℤ) = (i : ℤ) - 1 := rfl

/-- Reindexing of the `N = 1` quadratic-form submatrix `quadFormSubmatrix T L 1` to `Fin 3`. -/
@[expose] def quadFormMatN1 (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.reindex fin3EquivSetIccOne.symm fin3EquivSetIccOne.symm (quadFormSubmatrix T L 1)

/-- Definitional formula for `quadFormMatN1`. -/
theorem quadFormMatN1_def (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) :
    quadFormMatN1 T L =
      Matrix.reindex fin3EquivSetIccOne.symm fin3EquivSetIccOne.symm
        (quadFormSubmatrix T L 1) := rfl

/-- Matrix entry evaluation for `quadFormMatN1`. -/
@[simp, grind =]
theorem quadFormMatN1_apply (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) (i j : Fin 3) :
    quadFormMatN1 T L i j = quadFormMatrix T L ((i : ℤ) - 1) ((j : ℤ) - 1) := rfl

/-- A `3 × 3` matrix reindexed from `Set.Icc (-1 : ℤ) 1` satisfies `IsFormN1` if and only if
the original matrix satisfies `IsFreedomMatrix 1`. -/
theorem isFormN1_iff_isFreedomMatrix_one
    (Q : Matrix (Set.Icc (-(1 : ℤ)) 1) (Set.Icc (-(1 : ℤ)) 1) ℝ) :
    IsFormN1 (Matrix.reindex fin3EquivSetIccOne.symm fin3EquivSetIccOne.symm Q) ↔
      IsFreedomMatrix 1 Q := by
  constructor
  · rintro ⟨α, d0, d1, hR⟩
    refine ⟨fun i ↦ if i = 0 then d0 else d1, fun i ↦ α * i,
      fun i ↦ by simp, fun i ↦ by simp, fun i j ↦ ?_⟩
    obtain ⟨i', rfl⟩ := fin3EquivSetIccOne.surjective i
    obtain ⟨j', rfl⟩ := fin3EquivSetIccOne.surjective j
    have hij : Q (fin3EquivSetIccOne i') (fin3EquivSetIccOne j') =
        (Matrix.reindex fin3EquivSetIccOne.symm fin3EquivSetIccOne.symm Q) i' j' := rfl
    rw [hij, hR]
    fin_cases i' <;> fin_cases j' <;> simp <;> ring
  · rintro ⟨a, b, ha, hb, hQ⟩
    refine ⟨b 1, a 0, a 1, ?_⟩
    have hb0 : b 0 = 0 := by have := hb 0; norm_num at this; linarith
    have ha_neg : a (-1) = a 1 := ha 1
    have hb_neg : b (-1) = -b 1 := hb 1
    ext i j
    have hij :
        (Matrix.reindex fin3EquivSetIccOne.symm fin3EquivSetIccOne.symm Q) i j =
          Q (fin3EquivSetIccOne i) (fin3EquivSetIccOne j) := rfl
    rw [hij, hQ (fin3EquivSetIccOne i) (fin3EquivSetIccOne j)]
    fin_cases i <;> fin_cases j <;>
      simp [hb0, ha_neg, hb_neg] <;> ring

/-- Equivalence between `IsFormN1 R` on `Fin 3` and `IsFreedomMatrix 1` on the reindexed
matrix over `Set.Icc (-1 : ℤ) 1`. -/
theorem isFormN1_iff_isFreedomMatrix_one_reindex (R : Matrix (Fin 3) (Fin 3) ℝ) :
    IsFormN1 R ↔
      IsFreedomMatrix 1 (Matrix.reindex fin3EquivSetIccOne fin3EquivSetIccOne R) := by
  have h := isFormN1_iff_isFreedomMatrix_one
    (Matrix.reindex fin3EquivSetIccOne fin3EquivSetIccOne R)
  have hre : Matrix.reindex fin3EquivSetIccOne.symm fin3EquivSetIccOne.symm
      (Matrix.reindex fin3EquivSetIccOne fin3EquivSetIccOne R) = R := by
    ext i j; simp [Matrix.reindex_apply]
  rw [hre] at h
  exact h

/-- For any real distribution `T` on `ℝ` and `L : ℝ`, the `3 × 3` truncation `quadFormMatN1 T L`
satisfies `IsFormN1`. -/
theorem isFormN1_quadFormMatN1 (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) :
    IsFormN1 (quadFormMatN1 T L) :=
  (isFormN1_iff_isFreedomMatrix_one (quadFormSubmatrix T L 1)).mpr
    (isFreedomMatrix_quadFormSubmatrix T L 1)

/-- For `0 < L`, `fourierReal (trigIndicator L (ξ ∘ fin3EquivIccIntOne.symm)) s` equals
`L * intervalFourier 1 ξ (L * s)`. -/
theorem fourierReal_trigIndicator_eq_intervalFourier {L : ℝ} (hL : 0 < L) (ξ : Fin 3 → ℝ)
    (s : ℂ) :
    fourierReal (trigIndicator L (ξ ∘ fin3EquivIccIntOne.symm)) s =
      (L : ℂ) * intervalFourier 1 ξ (L * s) := by
  rw [fourierReal_of_support_Icc hL.le (fun x hx ↦ by simp [trigIndicator_apply, hx])]
  have hLℂ : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hsum_eq : ∀ x : ℝ,
      (∑ k : IccInt 1, ((ξ ∘ fin3EquivIccIntOne.symm) k : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * k * x / L)) =
      ∑ j : Fin 3, (ξ j : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - (1 : ℕ) : ℤ) : ℂ) * x / L) :=
    fun x ↦ (Fintype.sum_equiv fin3EquivIccIntOne _ _ fun j ↦ by
      fin_cases j <;> rfl).symm
  have hcongr :
      ∫ x in (0 : ℝ)..L,
        trigIndicator L (ξ ∘ fin3EquivIccIntOne.symm) x * Complex.exp (-Complex.I * s * x) =
      ∫ x in (0 : ℝ)..L,
        (∑ j : Fin 3, (ξ j : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - (1 : ℕ) : ℤ) : ℂ) *
            ((x / L : ℝ) : ℂ))) *
          Complex.exp (-Complex.I * (L * s) * ((x / L : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hL.le] at hx
    simp only [trigIndicator_apply, hx, ↓reduceIte, hsum_eq]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 2; push_cast; field_simp [hLℂ]
    · congr 1; push_cast; field_simp [hLℂ]
  have hsub := intervalIntegral.integral_comp_div
    (fun y : ℝ ↦ (∑ j : Fin 3, (ξ j : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - (1 : ℕ) : ℤ) : ℂ) * y)) *
      Complex.exp (-Complex.I * (L * s) * y))
    hL.ne' (a := (0 : ℝ)) (b := L)
  rw [zero_div, div_self hL.ne', Complex.real_smul] at hsub
  rw [hcongr, hsub, intervalFourier_def]
  push_cast; rfl

/-- For `0 < L`, `fourierReal (fSigma L (trigIndicator L (ξ ∘ fin3EquivIccIntOne.symm))) s`
equals `L * exp (I * L * s / 2) * intervalFourier 1 ξ (L * s)`. -/
theorem fourierReal_fSigma_trigIndicator_eq_intervalFourier {L : ℝ} (hL : 0 < L)
    (ξ : Fin 3 → ℝ) (s : ℂ) :
    fourierReal (fSigma L (trigIndicator L (ξ ∘ fin3EquivIccIntOne.symm))) s =
      (L : ℂ) * Complex.exp (Complex.I * L * s / 2) * intervalFourier 1 ξ (L * s) := by
  rw [fourierReal_fSigma_eq_intervalIntegral hL,
    ← fourierReal_of_support_Icc hL.le (fun x hx ↦ by simp [trigIndicator_apply, hx]),
    fourierReal_trigIndicator_eq_intervalFourier hL]
  ring

/-- Expressing `intervalFourier 1 ξ s` via `fourierReal (trigIndicator L ...)` for `0 < L`. -/
theorem intervalFourier_eq_fourierReal_trigIndicator {L : ℝ} (hL : 0 < L) (ξ : Fin 3 → ℝ)
    (s : ℂ) :
    intervalFourier 1 ξ s =
      (L : ℂ)⁻¹ * fourierReal (trigIndicator L (ξ ∘ fin3EquivIccIntOne.symm)) (s / L) := by
  have hLℂ : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  rw [fourierReal_trigIndicator_eq_intervalFourier hL, mul_div_cancel₀ _ hLℂ,
    inv_mul_cancel_left₀ hLℂ]

/-- Expressing `intervalFourier 1 ξ s` via `fourierReal (fSigma L (trigIndicator L ...))` for
`0 < L`. -/
theorem intervalFourier_eq_fourierReal_fSigma {L : ℝ} (hL : 0 < L) (ξ : Fin 3 → ℝ) (s : ℂ) :
    intervalFourier 1 ξ s =
      (L : ℂ)⁻¹ * Complex.exp (-Complex.I * s / 2) *
        fourierReal (fSigma L (trigIndicator L (ξ ∘ fin3EquivIccIntOne.symm))) (s / L) := by
  have hLℂ : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  rw [fourierReal_fSigma_trigIndicator_eq_intervalFourier hL, mul_div_cancel₀ _ hLℂ,
    show Complex.I * L * (s / L) / 2 = Complex.I * s / 2 by field_simp [hLℂ]]
  have hexp : Complex.exp (-Complex.I * s / 2) * Complex.exp (Complex.I * s / 2) = 1 := by
    rw [← Complex.exp_add, show -Complex.I * s / 2 + Complex.I * s / 2 = 0 by ring,
      Complex.exp_zero]
  symm
  calc (L : ℂ)⁻¹ * Complex.exp (-Complex.I * s / 2) *
        ((L : ℂ) * Complex.exp (Complex.I * s / 2) * intervalFourier 1 ξ s)
      = ((L : ℂ)⁻¹ * L) * (Complex.exp (-Complex.I * s / 2) * Complex.exp (Complex.I * s / 2)) *
          intervalFourier 1 ξ s := by ring
    _ = intervalFourier 1 ξ s := by rw [inv_mul_cancel₀ hLℂ, hexp, one_mul, one_mul]

/-- Reality of all complex zeros of `intervalFourier 1 ξ` is equivalent to reality of all
complex zeros of `fourierReal (trigIndicator L (ξ ∘ fin3EquivIccIntOne.symm))` for `0 < L`. -/
theorem intervalFourier_roots_real_iff_fourierReal_trigIndicator {L : ℝ} (hL : 0 < L)
    (ξ : Fin 3 → ℝ) :
    (∀ s : ℂ, intervalFourier 1 ξ s = 0 → s.im = 0) ↔
      (∀ s : ℂ,
        fourierReal (trigIndicator L (ξ ∘ fin3EquivIccIntOne.symm)) s = 0 → s.im = 0) := by
  have hLℂ : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  constructor
  · intro h s hs
    rw [fourierReal_trigIndicator_eq_intervalFourier hL, mul_eq_zero] at hs
    have him := h (L * s) (hs.resolve_left hLℂ)
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      mul_eq_zero] at him
    exact him.resolve_left hL.ne'
  · intro h s hs
    have hs' : fourierReal (trigIndicator L (ξ ∘ fin3EquivIccIntOne.symm)) (s / L) = 0 := by
      rw [intervalFourier_eq_fourierReal_trigIndicator hL, mul_eq_zero] at hs
      exact hs.resolve_left (inv_ne_zero hLℂ)
    have him := h (s / L) hs'
    rw [show s / (L : ℂ) = s * ((L⁻¹ : ℝ) : ℂ) by push_cast; ring, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, mul_eq_zero] at him
    exact him.resolve_right (inv_ne_zero hL.ne')

/-- Reality of all complex zeros of `intervalFourier 1 ξ` is equivalent to reality of all
complex zeros of `fourierReal (fSigma L (trigIndicator L (ξ ∘ fin3EquivIccIntOne.symm)))` for
`0 < L`. -/
theorem intervalFourier_roots_real_iff_fourierReal_fSigma {L : ℝ} (hL : 0 < L)
    (ξ : Fin 3 → ℝ) :
    (∀ s : ℂ, intervalFourier 1 ξ s = 0 → s.im = 0) ↔
      (∀ s : ℂ,
        fourierReal (fSigma L (trigIndicator L (ξ ∘ fin3EquivIccIntOne.symm))) s = 0 →
          s.im = 0) := by
  rw [intervalFourier_roots_real_iff_fourierReal_trigIndicator hL]
  refine forall_congr' fun s ↦ ?_
  rw [fourierReal_fSigma_eq_intervalIntegral hL,
    ← fourierReal_of_support_Icc hL.le (fun x hx ↦ by simp [trigIndicator_apply, hx]),
    mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)]

/-- Distribution-level Proposition B.1 (`Araki-final-oct25.tex`, lines 1738–1747):
for any real distribution `T` on `ℝ` and any `0 < L` such that `quadFormMatN1 T L` is not a scalar
multiple `d • 1`, every nonzero eigenvector `ξ` of `quadFormMatN1 T L` for its maximal or minimal
eigenvalue has all complex roots of `lagrangePoly 1 ξ`, `intervalFourier 1 ξ`,
`fourierReal (trigIndicator L ...)`, and `fourierReal (fSigma L (trigIndicator L ...))` on `ℝ`.
-/
theorem prop_simplest_dist {T : 𝓓'((⊤ : Opens ℝ), ℝ)} {L : ℝ} (hL : 0 < L)
    (hT_ns : ¬ ∃ d : ℝ, quadFormMatN1 T L = d • 1) {μ : ℝ}
    (hμ_ext : (∀ v : Fin 3 → ℝ, star v ⬝ᵥ (quadFormMatN1 T L *ᵥ v) ≤ μ * (star v ⬝ᵥ v)) ∨
      (∀ v : Fin 3 → ℝ, μ * (star v ⬝ᵥ v) ≤ star v ⬝ᵥ (quadFormMatN1 T L *ᵥ v)))
    {ξ : Fin 3 → ℝ} (hξ_ne : ξ ≠ 0) (hξ_eig : quadFormMatN1 T L *ᵥ ξ = μ • ξ) :
    (∀ s : ℂ, lagrangePoly 1 ξ s = 0 → s.im = 0) ∧
      (∀ s : ℂ, intervalFourier 1 ξ s = 0 → s.im = 0) ∧
      (∀ s : ℂ,
        fourierReal (trigIndicator L (ξ ∘ fin3EquivIccIntOne.symm)) s = 0 → s.im = 0) ∧
      (∀ s : ℂ,
        fourierReal (fSigma L (trigIndicator L (ξ ∘ fin3EquivIccIntOne.symm))) s = 0 →
          s.im = 0) := by
  obtain ⟨hlag, hfour⟩ := prop_simplest (isFormN1_quadFormMatN1 T L) hT_ns hμ_ext hξ_ne hξ_eig
  exact ⟨hlag, hfour,
    (intervalFourier_roots_real_iff_fourierReal_trigIndicator hL ξ).mp hfour,
    (intervalFourier_roots_real_iff_fourierReal_fSigma hL ξ).mp hfour⟩

/-- Convex-cone proof of the distribution-level Proposition B.1
(`Araki-final-oct25.tex`, lines 1738–1747 and 1836–1843), deduced via
`prop_simplest_via_convexity`. -/
theorem prop_simplest_dist_via_convexity {T : 𝓓'((⊤ : Opens ℝ), ℝ)} {L : ℝ} (hL : 0 < L)
    (hT_ns : ¬ ∃ d : ℝ, quadFormMatN1 T L = d • 1) {μ : ℝ}
    (hμ_ext : (∀ v : Fin 3 → ℝ, star v ⬝ᵥ (quadFormMatN1 T L *ᵥ v) ≤ μ * (star v ⬝ᵥ v)) ∨
      (∀ v : Fin 3 → ℝ, μ * (star v ⬝ᵥ v) ≤ star v ⬝ᵥ (quadFormMatN1 T L *ᵥ v)))
    {ξ : Fin 3 → ℝ} (hξ_ne : ξ ≠ 0) (hξ_eig : quadFormMatN1 T L *ᵥ ξ = μ • ξ) :
    (∀ s : ℂ, lagrangePoly 1 ξ s = 0 → s.im = 0) ∧
      (∀ s : ℂ, intervalFourier 1 ξ s = 0 → s.im = 0) ∧
      (∀ s : ℂ,
        fourierReal (trigIndicator L (ξ ∘ fin3EquivIccIntOne.symm)) s = 0 → s.im = 0) ∧
      (∀ s : ℂ,
        fourierReal (fSigma L (trigIndicator L (ξ ∘ fin3EquivIccIntOne.symm))) s = 0 →
          s.im = 0) := by
  obtain ⟨hlag, hfour⟩ :=
    prop_simplest_via_convexity (isFormN1_quadFormMatN1 T L) hT_ns hμ_ext hξ_ne hξ_eig
  exact ⟨hlag, hfour,
    (intervalFourier_roots_real_iff_fourierReal_trigIndicator hL ξ).mp hfour,
    (intervalFourier_roots_real_iff_fourierReal_fSigma hL ξ).mp hfour⟩

/-- For `0 < L`, the uniform distribution `intervalFunDist L (fun _ ↦ 1)` has `N = 1`
quadratic-form matrix `mat3 0 0 0 0 L 0 0 0 0`. -/
theorem quadFormMatN1_const_one {L : ℝ} (hL : 0 < L) :
    quadFormMatN1 (intervalFunDist L (fun _ ↦ (1 : ℝ))) L = mat3 0 0 0 0 L 0 0 0 0 := by
  let T : 𝓓'((⊤ : Opens ℝ), ℝ) := intervalFunDist L (fun _ ↦ (1 : ℝ))
  have hcos_int : ∀ k : ℤ, Real.cos (2 * Real.pi * k) = 1 := fun k ↦ by
    rw [show (2 : ℝ) * Real.pi * k = 0 - ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_sub_int_mul_two_pi, Real.cos_zero]
  have hpsi : ∀ k : ℤ, psiDist T L k = 0 := fun k ↦ by
    rw [psiDist_def, pairInterval_intervalFunDist hL.le continuousOn_const (by fun_prop)]
    by_cases hk : k = 0
    · subst hk; simp
    · let c : ℝ := 2 * Real.pi * k / L
      have hc : c ≠ 0 := div_ne_zero
        (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (mod_cast hk)) hL.ne'
      have harg : ∀ y : ℝ, 2 * Real.pi * k * (1 - y / L) = 2 * Real.pi * k + (-c) * y :=
        fun t ↦ by simp only [c]; field_simp [hL.ne']; ring
      have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) L,
          HasDerivAt (fun y : ℝ ↦ Real.cos (2 * Real.pi * k * (1 - y / L)) / c)
            (1 * Real.sin (2 * Real.pi * k * (1 - y / L))) y := fun y _ ↦ by
        simp_rw [harg]
        have h1 : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * k + (-c) * y) (-c) y := by
          simpa using ((hasDerivAt_id y).const_mul (-c)).const_add (2 * Real.pi * k)
        exact (((Real.hasDerivAt_cos _).comp y h1).div_const c).congr_deriv
          (by field_simp [hc])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 L)]
      have hL1 : (1 : ℝ) - L / L = 0 := by rw [div_self hL.ne', sub_self]
      have h01 : (1 : ℝ) - 0 / L = 1 := by simp
      rw [hL1, h01, mul_zero, mul_one, Real.cos_zero, hcos_int k, sub_self, mul_zero]
  have hderiv_psi : ∀ n : ℤ, deriv (psiDist T L) n = if n = 0 then L else 0 := fun n ↦ by
    rw [deriv_psiDist_int T L n,
      pairInterval_intervalFunDist hL.le continuousOn_const (by fun_prop)]
    by_cases hn : n = 0
    · subst hn
      simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, mul_one, one_mul,
        ↓reduceIte]
      have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) L,
          HasDerivAt (fun y : ℝ ↦ y - y ^ 2 / (2 * L)) (1 - y / L) y := fun y _ ↦
        ((hasDerivAt_id y).sub ((hasDerivAt_pow 2 y).div_const (2 * L))).congr_deriv
          (by field_simp [hL.ne']; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 L)]
      field_simp [hL.ne']; ring
    · rw [ite_eq_right hn]
      let c : ℝ := 2 * Real.pi * n / L
      have hc : c ≠ 0 := div_ne_zero
        (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (mod_cast hn)) hL.ne'
      let F : ℝ → ℝ := fun y ↦
        (1 - y / L) * Real.sin (c * y) / c - Real.cos (c * y) / (L * c ^ 2)
      have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) L,
          HasDerivAt F (1 * ((1 - y / L) * Real.cos (2 * Real.pi * n * y / L))) y :=
        fun y _ ↦ by
        have hlin : HasDerivAt (fun y : ℝ ↦ 1 - y / L) (-L⁻¹) y :=
          ((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id y).div_const L)).congr_deriv (by ring)
        have hcy : HasDerivAt (fun y : ℝ ↦ c * y) c y := by
          simpa using (hasDerivAt_id y).const_mul c
        have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (c * y) / c) (Real.cos (c * y)) y :=
          (((Real.hasDerivAt_sin (c * y)).comp y hcy).div_const c).congr_deriv
            (by field_simp [hc])
        have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (c * y) / (L * c ^ 2))
            (-Real.sin (c * y) / (L * c)) y :=
          (((Real.hasDerivAt_cos (c * y)).comp y hcy).div_const (L * c ^ 2)).congr_deriv
            (by field_simp [hc, hL.ne'])
        have hcy_eq : c * y = 2 * Real.pi * n * y / L := by simp only [c]; ring
        have hFeq : F =ᶠ[nhds y]
            ((fun y ↦ 1 - y / L) * fun y ↦ Real.sin (c * y) / c) -
              fun y ↦ Real.cos (c * y) / (L * c ^ 2) :=
          Filter.Eventually.of_forall fun _ ↦ by simp [F]; ring
        exact (((hlin.mul hsin).sub hcos).congr_of_eventuallyEq hFeq).congr_deriv
          (by rw [hcy_eq]; field_simp [hc, hL.ne']; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 L)]
      have hcL : c * L = 2 * Real.pi * n := by simp only [c]; field_simp [hL.ne']
      have hL1 : (1 : ℝ) - L / L = 0 := by rw [div_self hL.ne', sub_self]
      simp only [F, hL1, zero_mul, zero_div, zero_sub, hcL, hcos_int n, mul_zero, Real.sin_zero,
        Real.cos_zero, sub_self, mul_zero]
  dsimp only [T] at hpsi hderiv_psi
  have hm1 : ((-1 : ℤ) : ℝ) = -1 := by norm_num
  have h1 : ((1 : ℤ) : ℝ) = 1 := by norm_num
  have hpm1 : psiDist (intervalFunDist L (fun _ ↦ (1 : ℝ))) L (-1) = 0 := by
    simpa [hm1] using hpsi (-1)
  have hp0 : psiDist (intervalFunDist L (fun _ ↦ (1 : ℝ))) L 0 = 0 := by
    have h := hpsi 0; simp only [Int.cast_zero] at h; exact h
  have hp1 : psiDist (intervalFunDist L (fun _ ↦ (1 : ℝ))) L 1 = 0 := by
    simpa [h1] using hpsi 1
  have hdm1 : deriv (psiDist (intervalFunDist L (fun _ ↦ (1 : ℝ))) L) (-1) = 0 := by
    simpa [hm1] using hderiv_psi (-1)
  have hd0 : deriv (psiDist (intervalFunDist L (fun _ ↦ (1 : ℝ))) L) 0 = L := by
    simpa using hderiv_psi 0
  have hd1 : deriv (psiDist (intervalFunDist L (fun _ ↦ (1 : ℝ))) L) 1 = 0 := by
    simpa [h1] using hderiv_psi 1
  ext i j
  rw [quadFormMatN1_apply, quadFormMatrix_eq_psiDist]
  fin_cases i <;> fin_cases j <;> simp [hpm1, hp0, hp1, hdm1, hd0, hd1]

/-- For `0 ≤ L`, the Dirac mass `Distribution.delta 0` has `N = 1` quadratic-form matrix
`2 • 1` (illustrating why `hT_ns` excludes scalar multiples of `1`). -/
theorem quadFormMatN1_delta_zero {L : ℝ} (hL : 0 ≤ L) :
    quadFormMatN1 (Distribution.delta (0 : ℝ)) L = (2 : ℝ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quadFormMatrix_delta_zero hL]

/-- Unconditional distribution-level witness for `prop_simplest_dist` and
`prop_simplest_dist_via_convexity`: the uniform distribution
`T = intervalFunDist 1 (fun _ ↦ 1)` supported in `[0, 1]` has `3 × 3` matrix
`mat3 0 0 0 0 1 0 0 0 0` (non-scalar), maximal eigenvalue `1` with eigenvector `ξ = ![0, 1, 0]`,
and all complex zeros of `fourierReal (trigIndicator 1 ...)` and
`fourierReal (fSigma 1 (trigIndicator 1 ...))` are real. -/
theorem prop_simplest_dist_witness :
    let T : 𝓓'((⊤ : Opens ℝ), ℝ) := intervalFunDist 1 (fun _ ↦ (1 : ℝ))
    let ξ : Fin 3 → ℝ := ![0, 1, 0]
    Distribution.dsupport T ⊆ Set.Icc 0 1 ∧
      quadFormMatN1 T 1 = mat3 0 0 0 0 1 0 0 0 0 ∧
      (¬ ∃ d : ℝ, quadFormMatN1 T 1 = d • 1) ∧
      ξ ≠ 0 ∧ quadFormMatN1 T 1 *ᵥ ξ = (1 : ℝ) • ξ ∧
      (∀ v : Fin 3 → ℝ, star v ⬝ᵥ (quadFormMatN1 T 1 *ᵥ v) ≤ (1 : ℝ) * (star v ⬝ᵥ v)) ∧
      (∀ s : ℂ,
        fourierReal (trigIndicator 1 (ξ ∘ fin3EquivIccIntOne.symm)) s = 0 → s.im = 0) ∧
      (∀ s : ℂ,
        fourierReal (fSigma 1 (trigIndicator 1 (ξ ∘ fin3EquivIccIntOne.symm))) s = 0 →
          s.im = 0) := by
  intro T ξ
  have hsupp : Distribution.dsupport T ⊆ Set.Icc 0 1 := dsupport_intervalFunDist_subset 1 _
  have hmat : quadFormMatN1 T 1 = mat3 0 0 0 0 1 0 0 0 0 := quadFormMatN1_const_one one_pos
  have hns : ¬ ∃ d : ℝ, quadFormMatN1 T 1 = d • 1 := by
    rintro ⟨d, hd⟩; rw [hmat] at hd
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) hd
    have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 1) hd
    simp at h00 h11; linarith
  have hξ_ne : ξ ≠ 0 := fun h ↦ by simpa [ξ] using congrFun h 1
  have hξ_eig : quadFormMatN1 T 1 *ᵥ ξ = (1 : ℝ) • ξ := by
    rw [hmat]; ext i; fin_cases i <;>
      simp [ξ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hmax : ∀ v : Fin 3 → ℝ,
      star v ⬝ᵥ (quadFormMatN1 T 1 *ᵥ v) ≤ (1 : ℝ) * (star v ⬝ᵥ v) := fun v ↦ by
    rw [hmat]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
      mat3_apply_zero_zero, mat3_apply_zero_one, mat3_apply_zero_two, mat3_apply_one_zero,
      mat3_apply_one_one, mat3_apply_one_two, mat3_apply_two_zero, mat3_apply_two_one,
      mat3_apply_two_two]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]
  obtain ⟨_, _, hfour1, hfour2⟩ :=
    prop_simplest_dist_via_convexity one_pos hns (Or.inl hmax) hξ_ne hξ_eig
  exact ⟨hsupp, hmat, hns, hξ_ne, hξ_eig, hmax, hfour1, hfour2⟩

end Papers.arxiv_2511_23257.AppendixB
end

