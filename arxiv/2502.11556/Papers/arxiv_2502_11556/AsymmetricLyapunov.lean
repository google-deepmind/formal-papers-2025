module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Kumar, "Lyapunov-like Stability
   Inequality with an Asymmetric Matrix and Application to Suboptimal LQ Control Design",
   arXiv:2502.11556, https://arxiv.org/abs/2502.11556. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Riccati.ContinuousExistence

/-!
# Lyapunov-like Stability Inequality with an Asymmetric Matrix and LTI Stabilization

This module formalizes the Lyapunov-like stability inequality (LSI), its spectral and trace
consequences for potentially asymmetric matrices, its additive perturbation extension, and its
linear matrix inequality (LMI) stabilization criterion for linear time-invariant (LTI) systems,
following Avinash Kumar, *"Lyapunov-like Stability Inequality with an Asymmetric Matrix and
application to Suboptimal Linear Quadratic Control"* (`arXiv:2502.11556v7`, Sections 2.2, 3.1,
and 3.2), under standard Lean axioms:

1. **Lyapunov-like Stability Inequality (`Matrix` predicate `SatisfiesLSI`)**:
   - `SatisfiesLSI A P` asserts `(-(A * P + Pᵀ * A)).PosDef`, dropping the symmetry assumption on
     the Lyapunov matrix `P` while keeping `A * P + Pᵀ * A` symmetric whenever `A` is symmetric
     (`isSymm_mul_add_transpose_mul`) and reducing to the classical continuous-time Lyapunov
     inequality `-(Aᵀ * P + P * A) ≻ 0` when both `A` and `P` are symmetric
     (`satisfiesLSI_iff_lyapunov_of_isSymm`).
2. **Spectral positivity, Hurwitz anti-stability, and positive trace**:
   - Whenever `-A` is symmetric positive definite (`(-A).PosDef`) and `SatisfiesLSI A P` holds,
     every complex eigenvalue `z` of `P` has strictly positive real part `0 < z.re`
     (`re_eigenvalue_pos_of_satisfiesLSI`, `forall_charpoly_root_re_pos_of_satisfiesLSI`),
     `-P` is Hurwitz stable (`isHurwitzStable_neg_of_satisfiesLSI`), and on nonempty finite index
     types `0 < P.trace` (`trace_pos_of_satisfiesLSI`).
3. **Additive perturbation extension**:
   - If `-A` is symmetric positive definite, `W` is symmetric positive definite,
     `-((A * P_tilde + P_tildeᵀ * A) - W)` is positive definite, and
     `A * P_hat + P_hatᵀ * A + W = 0`, then `P_tilde + P_hat` satisfies the LSI
     (`satisfiesLSI_add_of_lsi_sub`), every complex eigenvalue of `P_tilde + P_hat` has strictly
     positive real part (`forall_charpoly_root_re_pos_add_of_lsi_sub`), and
     `0 < (P_tilde + P_hat).trace` (`trace_pos_add_of_lsi_sub`, together with the unassumed-`W`
     generalization `trace_pos_add_of_lsi_sub_general`).
4. **LMI stabilization of LTI systems**:
   - If `R` and `X` are symmetric positive definite and
     `-((X * Aᵀ + A * X) - Yᵀ * B * R⁻¹ * Bᵀ - B * R⁻¹ * Bᵀ * Y)` is positive definite, then
     the closed-loop matrix `A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)` is Hurwitz stable
     (`isHurwitzStable_closedLoop_of_lmi`).
5. **Asymmetric LSI separation and sharpness witnesses**:
   - Concrete `2 × 2` asymmetric witness `lsiAsymmetricWitnessP` satisfying `SatisfiesLSI (-1) P`
     while both `P` and `(-1) * P + P * (-1)` fail symmetry, and a `2 × 2` symmetric indefinite
     sharpness witness `lsi_sharpness_not_neg_posDef` showing that `(-A).PosDef` cannot be omitted.

## Main declarations

* `SatisfiesLSI`, `satisfiesLSI_def`, `satisfiesLSI_iff`, `SatisfiesLSI.add`,
  `SatisfiesLSI.smul`, `isSymm_mul_add_transpose_mul`, `satisfiesLSI_iff_lyapunov_of_isSymm`.
* `re_eigenvalue_pos_of_satisfiesLSI`, `isHurwitzStable_neg_of_satisfiesLSI`,
  `forall_charpoly_root_re_pos_of_satisfiesLSI`, `trace_pos_of_satisfiesLSI`.
* `satisfiesLSI_add_of_lsi_sub`, `satisfiesLSI_add_of_lsi_sub_general`,
  `forall_charpoly_root_re_pos_add_of_lsi_sub`, `trace_pos_add_of_lsi_sub`,
  `trace_pos_add_of_lsi_sub_general`.
* `isHurwitzStable_closedLoop_of_lmi`.
* `lsiAsymmetricWitnessP`, `lsiAsymmetricWitnessP_def`, `lsiAsymmetricWitnessP_apply`,
  `satisfiesLSI_neg_one_lsiAsymmetricWitnessP`, `not_isSymm_lsiAsymmetricWitnessP`,
  `not_isSymm_lyapunov_lsiAsymmetricWitnessP`, `lsi_sharpness_not_neg_posDef`,
  `closedLoop_stabilization_witness`.

## Source correspondence

- Source file: `v5.tex` (`arXiv:2502.11556v7`).
- Section 2.2, Eq. (LSI): `SatisfiesLSI`, `satisfiesLSI_def`, `satisfiesLSI_iff`,
  `isSymm_mul_add_transpose_mul`, `satisfiesLSI_iff_lyapunov_of_isSymm`.
- Section 3.1, Proposition 1: `re_eigenvalue_pos_of_satisfiesLSI`,
  `isHurwitzStable_neg_of_satisfiesLSI`, `forall_charpoly_root_re_pos_of_satisfiesLSI`,
  `trace_pos_of_satisfiesLSI`.
- Section 3.1, Lemma 1: `satisfiesLSI_add_of_lsi_sub`,
  `satisfiesLSI_add_of_lsi_sub_general`, `forall_charpoly_root_re_pos_add_of_lsi_sub`,
  `trace_pos_add_of_lsi_sub`, `trace_pos_add_of_lsi_sub_general`.
- Section 3.2, Proposition 2: `isHurwitzStable_closedLoop_of_lmi`.
- Separation, sharpness, and non-vacuity witnesses: `lsiAsymmetricWitnessP`,
  `satisfiesLSI_neg_one_lsiAsymmetricWitnessP`, `not_isSymm_lsiAsymmetricWitnessP`,
  `not_isSymm_lyapunov_lsiAsymmetricWitnessP`, `lsi_sharpness_not_neg_posDef`,
  `closedLoop_stabilization_witness`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2502_11556

/-! ### 1. Private Complexification Helpers -/

section PrivateHelpers

private lemma re_star_dotProduct_map_mulVec {ι : Type*} [Fintype ι]
    (S : Matrix ι ι ℝ) (v : ι → ℂ) :
    (star v ⬝ᵥ ((S.map (algebraMap ℝ ℂ)) *ᵥ v)).re =
      (fun i ↦ (v i).re) ⬝ᵥ (S *ᵥ fun i ↦ (v i).re) +
        (fun i ↦ (v i).im) ⬝ᵥ (S *ᵥ fun i ↦ (v i).im) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.coe_algebraMap,
    Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma posDef_re_map_pos {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {v : ι → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ ((S.map (algebraMap ℝ ℂ)) *ᵥ v)).re := by
  rw [re_star_dotProduct_map_mulVec]
  set x : ι → ℝ := fun i ↦ (v i).re
  set y : ι → ℝ := fun i ↦ (v i).im
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext i
    exact Complex.ext (by simpa [x] using congrFun h.1 i) (by simpa [y] using congrFun h.2 i)
  have hx_nn : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by simpa using hS.posSemidef.dotProduct_mulVec_nonneg x
  have hy_nn : 0 ≤ y ⬝ᵥ (S *ᵥ y) := by simpa using hS.posSemidef.dotProduct_mulVec_nonneg y
  rcases hxy with hx | hy
  · exact add_pos_of_pos_of_nonneg (by simpa using hS.dotProduct_mulVec_pos hx) hy_nn
  · exact add_pos_of_nonneg_of_pos hx_nn (by simpa using hS.dotProduct_mulVec_pos hy)

end PrivateHelpers

/-! ### 2. Lyapunov-like Stability Inequality (LSI) -/

section LSIDefinition

variable {ι : Type*} [Fintype ι]

/-- A real square matrix pair `(A, P)` satisfies the **Lyapunov-like stability inequality (LSI)**
if `-(A * P + Pᵀ * A)` is symmetric positive definite. Unlike the classical Lyapunov inequality,
`P` is not required to be symmetric. -/
def SatisfiesLSI (A P : Matrix ι ι ℝ) : Prop :=
  (-(A * P + Pᵀ * A)).PosDef

/-- Definitional unfolding of `SatisfiesLSI`. -/
theorem satisfiesLSI_def (A P : Matrix ι ι ℝ) :
    SatisfiesLSI A P = (-(A * P + Pᵀ * A)).PosDef := by rfl

/-- Equational characterization of `SatisfiesLSI`. -/
@[simp, grind =]
theorem satisfiesLSI_iff {A P : Matrix ι ι ℝ} :
    SatisfiesLSI A P ↔ (-(A * P + Pᵀ * A)).PosDef := by rfl

/-- For any symmetric matrix `A` and arbitrary square matrix `P`, `A * P + Pᵀ * A` is symmetric. -/
theorem isSymm_mul_add_transpose_mul {A : Matrix ι ι ℝ} (hA : A.IsSymm) (P : Matrix ι ι ℝ) :
    (A * P + Pᵀ * A).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hA.eq,
    Matrix.transpose_transpose, add_comm]

/-- When both `A` and `P` are symmetric, `SatisfiesLSI A P` reduces to the classical continuous-time
Lyapunov inequality `(-(Aᵀ * P + P * A)).PosDef`. -/
theorem satisfiesLSI_iff_lyapunov_of_isSymm {A P : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hP : P.IsSymm) :
    SatisfiesLSI A P ↔ (-(Aᵀ * P + P * A)).PosDef := by
  rw [satisfiesLSI_iff]
  nth_rw 1 [← hA.eq]
  rw [hP.eq]

/-- Additivity of `SatisfiesLSI` in the Lyapunov matrix `P` for fixed `A`. -/
theorem SatisfiesLSI.add {A P₁ P₂ : Matrix ι ι ℝ}
    (h₁ : SatisfiesLSI A P₁) (h₂ : SatisfiesLSI A P₂) :
    SatisfiesLSI A (P₁ + P₂) := by
  rw [satisfiesLSI_iff]
  have heq : -(A * (P₁ + P₂) + (P₁ + P₂)ᵀ * A) =
      -(A * P₁ + P₁ᵀ * A) + -(A * P₂ + P₂ᵀ * A) := by
    rw [Matrix.mul_add, Matrix.transpose_add, Matrix.add_mul]
    abel
  rw [heq]
  exact Matrix.PosDef.add h₁ h₂

/-- Positive scalar homogeneity of `SatisfiesLSI` in `P`. -/
theorem SatisfiesLSI.smul {A P : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c) (h : SatisfiesLSI A P) :
    SatisfiesLSI A (c • P) := by
  rw [satisfiesLSI_iff]
  have heq : -(A * (c • P) + (c • P)ᵀ * A) = c • (-(A * P + Pᵀ * A)) := by
    rw [Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul, ← smul_add, ← smul_neg]
  rw [heq]
  exact Matrix.PosDef.smul h hc

end LSIDefinition

/-! ### 3. Spectral Positivity, Hurwitz Anti-Stability, and Trace Positivity -/

section SpectralAndTrace

/-- If `-A` is symmetric positive definite and `(A, P)` satisfies `SatisfiesLSI A P`, then every
complex eigenvalue `z` of `P` has strictly positive real part `0 < z.re`. -/
theorem re_eigenvalue_pos_of_satisfiesLSI {ι : Type*} [Fintype ι] {A P : Matrix ι ι ℝ}
    (hA : (-A).PosDef) (hP : SatisfiesLSI A P) {z : ℂ} {v : ι → ℂ}
    (hv : v ≠ 0) (hPv : (P.map (algebraMap ℝ ℂ)) *ᵥ v = z • v) :
    0 < z.re := by
  let Aℂ : Matrix ι ι ℂ := A.map (algebraMap ℝ ℂ)
  let Pℂ : Matrix ι ι ℂ := P.map (algebraMap ℝ ℂ)
  have hmap_sum : (A * P + Pᵀ * A).map (algebraMap ℝ ℂ) = Aℂ * Pℂ + Pℂᴴ * Aℂ := by
    ext i j
    simp [Aℂ, Pℂ, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have h1 : star v ⬝ᵥ ((Aℂ * Pℂ) *ᵥ v) = z * (star v ⬝ᵥ (Aℂ *ᵥ v)) := by
    rw [← Matrix.mulVec_mulVec, hPv, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have h2 : star v ⬝ᵥ ((Pℂᴴ * Aℂ) *ᵥ v) = starRingEnd ℂ z * (star v ⬝ᵥ (Aℂ *ᵥ v)) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star,
      hPv, star_smul, smul_dotProduct, smul_eq_mul, RCLike.star_def]
  have hre_lsi :
      (star v ⬝ᵥ (((A * P + Pᵀ * A).map (algebraMap ℝ ℂ)) *ᵥ v)).re =
        2 * z.re * (star v ⬝ᵥ (Aℂ *ᵥ v)).re := by
    rw [hmap_sum, Matrix.add_mulVec, dotProduct_add, h1, h2, ← add_mul, Complex.add_conj]
    exact Complex.re_ofReal_mul (2 * z.re) (star v ⬝ᵥ (Aℂ *ᵥ v))
  have hA_neg :
      (star v ⬝ᵥ (((-A).map (algebraMap ℝ ℂ)) *ᵥ v)).re =
        -(star v ⬝ᵥ (Aℂ *ᵥ v)).re := by
    have hm : (-A).map (algebraMap ℝ ℂ) = -Aℂ := by ext i j; simp [Aℂ]
    rw [hm, Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re]
  have hP_neg :
      (star v ⬝ᵥ (((-(A * P + Pᵀ * A)).map (algebraMap ℝ ℂ)) *ᵥ v)).re =
        -(star v ⬝ᵥ (((A * P + Pᵀ * A).map (algebraMap ℝ ℂ)) *ᵥ v)).re := by
    have hm : (-(A * P + Pᵀ * A)).map (algebraMap ℝ ℂ) =
        -((A * P + Pᵀ * A).map (algebraMap ℝ ℂ)) := by ext i j; simp
    rw [hm, Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re]
  have ha_pos : 0 < (star v ⬝ᵥ (((-A).map (algebraMap ℝ ℂ)) *ᵥ v)).re :=
    posDef_re_map_pos hA hv
  have hp_pos :
      0 < (star v ⬝ᵥ (((-(A * P + Pᵀ * A)).map (algebraMap ℝ ℂ)) *ᵥ v)).re :=
    posDef_re_map_pos hP hv
  rw [hA_neg] at ha_pos
  rw [hP_neg, hre_lsi] at hp_pos
  nlinarith

/-- If `-A` is symmetric positive definite and `(A, P)` satisfies `SatisfiesLSI A P`, then `-P`
is Hurwitz stable. -/
theorem isHurwitzStable_neg_of_satisfiesLSI {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A P : Matrix ι ι ℝ} (hA : (-A).PosDef) (hP : SatisfiesLSI A P) :
    (-P).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hPv
  have hPv' : (P.map (algebraMap ℝ ℂ)) *ᵥ v = (-z) • v := by
    have hm : (-P).map (algebraMap ℝ ℂ) = -(P.map (algebraMap ℝ ℂ)) := by ext i j; simp
    rw [hm, Matrix.neg_mulVec, neg_eq_iff_eq_neg, ← neg_smul] at hPv
    exact hPv
  have hpos : 0 < (-z).re := re_eigenvalue_pos_of_satisfiesLSI hA hP hv hPv'
  simpa using hpos

/-- If `-A` is symmetric positive definite and `(A, P)` satisfies `SatisfiesLSI A P`, then every
complex root `z` of `P.charpoly` satisfies `0 < z.re`. -/
theorem forall_charpoly_root_re_pos_of_satisfiesLSI {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A P : Matrix ι ι ℝ} (hA : (-A).PosDef) (hP : SatisfiesLSI A P)
    (z : ℂ) (hz : Polynomial.aeval z P.charpoly = 0) :
    0 < z.re := by
  have haeval : Polynomial.aeval z P.charpoly = (P.map (algebraMap ℝ ℂ)).charpoly.eval z := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [haeval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hz
  obtain ⟨v, hv, hPv⟩ := hz
  have hPv' : (P.map (algebraMap ℝ ℂ)) *ᵥ v = z • v := by
    simpa [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm] using hPv
  exact re_eigenvalue_pos_of_satisfiesLSI hA hP hv hPv'

/-- On any nonempty finite index type `ι`, if `-A` is symmetric positive definite and `(A, P)`
satisfies `SatisfiesLSI A P`, then `0 < P.trace`. -/
theorem trace_pos_of_satisfiesLSI {ι : Type*} [Fintype ι] [Nonempty ι]
    {A P : Matrix ι ι ℝ} (hA : (-A).PosDef) (hP : SatisfiesLSI A P) :
    0 < P.trace := by
  classical
  have htr : (-P).trace < 0 := (isHurwitzStable_neg_of_satisfiesLSI hA hP).trace_neg
  rw [Matrix.trace_neg] at htr
  exact neg_lt_zero.mp htr

end SpectralAndTrace

/-! ### 4. Additive Perturbation Lemma for LSI -/

section AdditiveExtension

/-- Additive perturbation lemma for `SatisfiesLSI`: if `W` is symmetric positive definite,
`-((A * P_tilde + P_tildeᵀ * A) - W)` is positive definite, and
`A * P_hat + P_hatᵀ * A + W = 0`, then `SatisfiesLSI A (P_tilde + P_hat)`. -/
theorem satisfiesLSI_add_of_lsi_sub {ι : Type*} [Fintype ι]
    {A W P_tilde P_hat : Matrix ι ι ℝ} (hW : W.PosDef)
    (hP₁ : (-((A * P_tilde + P_tildeᵀ * A) - W)).PosDef)
    (hP₂ : A * P_hat + P_hatᵀ * A + W = 0) :
    SatisfiesLSI A (P_tilde + P_hat) := by
  rw [satisfiesLSI_iff]
  have hW_eq : -(A * P_hat + P_hatᵀ * A) = W := neg_eq_iff_add_eq_zero.mpr hP₂
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · have h1 : (-((A * P_tilde + P_tildeᵀ * A) - W)).IsHermitian := hP₁.isHermitian
    have h2 : (-W).IsHermitian := hW.isHermitian.neg
    have h3 : (-(A * P_hat + P_hatᵀ * A)).IsHermitian := by
      rw [hW_eq]
      exact hW.isHermitian
    have hsum :
        ((-((A * P_tilde + P_tildeᵀ * A) - W)) + (-W) +
          (-(A * P_hat + P_hatᵀ * A))).IsHermitian :=
      (h1.add h2).add h3
    convert hsum using 1
    rw [Matrix.mul_add, Matrix.transpose_add, Matrix.add_mul]
    abel
  · have hpos₁ : 0 < star x ⬝ᵥ ((-((A * P_tilde + P_tildeᵀ * A) - W)) *ᵥ x) :=
      hP₁.dotProduct_mulVec_pos hx
    have hquad :
        star x ⬝ᵥ ((-(A * (P_tilde + P_hat) + (P_tilde + P_hat)ᵀ * A)) *ᵥ x) =
          star x ⬝ᵥ ((-((A * P_tilde + P_tildeᵀ * A) - W)) *ᵥ x) := by
      have heq : -(A * (P_tilde + P_hat) + (P_tilde + P_hat)ᵀ * A) =
          -((A * P_tilde + P_tildeᵀ * A) - W) := by
        rw [Matrix.mul_add, Matrix.transpose_add, Matrix.add_mul, ← hW_eq]
        abel
      rw [heq]
    rw [hquad]
    exact hpos₁

/-- Generalization of `satisfiesLSI_add_of_lsi_sub` without requiring `W.PosDef`. -/
theorem satisfiesLSI_add_of_lsi_sub_general {ι : Type*} [Fintype ι]
    {A W P_tilde P_hat : Matrix ι ι ℝ}
    (hP₁ : (-((A * P_tilde + P_tildeᵀ * A) - W)).PosDef)
    (hP₂ : A * P_hat + P_hatᵀ * A + W = 0) :
    SatisfiesLSI A (P_tilde + P_hat) := by
  rw [satisfiesLSI_iff]
  have hW_eq : W = -(A * P_hat + P_hatᵀ * A) := eq_neg_of_add_eq_zero_right hP₂
  have heq : -(A * (P_tilde + P_hat) + (P_tilde + P_hat)ᵀ * A) =
      -((A * P_tilde + P_tildeᵀ * A) - W) := by
    rw [Matrix.mul_add, Matrix.transpose_add, Matrix.add_mul, hW_eq]
    abel
  rw [heq]
  exact hP₁

/-- If `-A` and `W` are symmetric positive definite, `-((A * P_tilde + P_tildeᵀ * A) - W)` is
positive definite, and `A * P_hat + P_hatᵀ * A + W = 0`, then every complex root `z` of
`(P_tilde + P_hat).charpoly` satisfies `0 < z.re`. -/
theorem forall_charpoly_root_re_pos_add_of_lsi_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A W P_tilde P_hat : Matrix ι ι ℝ} (hA : (-A).PosDef) (hW : W.PosDef)
    (hP₁ : (-((A * P_tilde + P_tildeᵀ * A) - W)).PosDef)
    (hP₂ : A * P_hat + P_hatᵀ * A + W = 0)
    (z : ℂ) (hz : Polynomial.aeval z (P_tilde + P_hat).charpoly = 0) :
    0 < z.re :=
  forall_charpoly_root_re_pos_of_satisfiesLSI hA
    (satisfiesLSI_add_of_lsi_sub hW hP₁ hP₂) z hz

/-- On any nonempty finite index type `ι`, if `-A` and `W` are symmetric positive definite,
`-(A * P_tilde + P_tildeᵀ * A - W)` is positive definite, and `A * P_hat + P_hatᵀ * A + W = 0`,
then `0 < (P_tilde + P_hat).trace`. -/
theorem trace_pos_add_of_lsi_sub {ι : Type*} [Fintype ι] [Nonempty ι]
    {A W P_tilde P_hat : Matrix ι ι ℝ} (hA : (-A).PosDef) (hW : W.PosDef)
    (hP₁ : (-((A * P_tilde + P_tildeᵀ * A) - W)).PosDef)
    (hP₂ : A * P_hat + P_hatᵀ * A + W = 0) :
    0 < (P_tilde + P_hat).trace :=
  trace_pos_of_satisfiesLSI hA (satisfiesLSI_add_of_lsi_sub hW hP₁ hP₂)

/-- Generalization of `trace_pos_add_of_lsi_sub` without requiring `W.PosDef`. -/
theorem trace_pos_add_of_lsi_sub_general {ι : Type*} [Fintype ι] [Nonempty ι]
    {A W P_tilde P_hat : Matrix ι ι ℝ} (hA : (-A).PosDef)
    (hP₁ : (-((A * P_tilde + P_tildeᵀ * A) - W)).PosDef)
    (hP₂ : A * P_hat + P_hatᵀ * A + W = 0) :
    0 < (P_tilde + P_hat).trace :=
  trace_pos_of_satisfiesLSI hA (satisfiesLSI_add_of_lsi_sub_general hP₁ hP₂)

end AdditiveExtension

/-! ### 5. LMI Stabilization of LTI Systems -/

section Stabilization

/-- If `R` and `X` are symmetric positive definite and
`-((X * Aᵀ + A * X) - Yᵀ * B * R⁻¹ * Bᵀ - B * R⁻¹ * Bᵀ * Y)` is positive definite, then the
closed-loop matrix `A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)` is Hurwitz stable. -/
theorem isHurwitzStable_closedLoop_of_lmi {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A X Y : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {R : Matrix κ κ ℝ} (hR : R.PosDef) (hX : X.PosDef)
    (hLMI : (-((X * Aᵀ + A * X) - Yᵀ * B * R⁻¹ * Bᵀ - B * R⁻¹ * Bᵀ * Y)).PosDef) :
    (A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)).IsHurwitzStable := by
  have hX_det : IsUnit X.det := IsUnit.mk0 X.det hX.det_pos.ne'
  have hXinv_mul : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X hX_det
  have hmul_Xinv : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hX_det
  have hXinv_star : star X⁻¹ = X⁻¹ := hX.inv.isHermitian.eq
  have hXinv_T : (X⁻¹)ᵀ = X⁻¹ := hX.inv.isHermitian.isSymm.eq
  have hRinv_T : (R⁻¹)ᵀ = R⁻¹ := hR.inv.isHermitian.isSymm.eq
  have heq :
      -((A - B * R⁻¹ * Bᵀ * (Y * X⁻¹))ᵀ * X⁻¹ + X⁻¹ * (A - B * R⁻¹ * Bᵀ * (Y * X⁻¹))) =
        star X⁻¹ * (-((X * Aᵀ + A * X) - Yᵀ * B * R⁻¹ * Bᵀ - B * R⁻¹ * Bᵀ * Y)) * X⁻¹ := by
    rw [hXinv_star, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hXinv_T, hRinv_T,
      Matrix.sub_mul, Matrix.mul_sub]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_assoc]
    have h1 : X⁻¹ * (X * (Aᵀ * X⁻¹)) = Aᵀ * X⁻¹ := by
      rw [← Matrix.mul_assoc, hXinv_mul, Matrix.one_mul]
    have h2 : X⁻¹ * (A * (X * X⁻¹)) = X⁻¹ * A := by
      rw [hmul_Xinv, Matrix.mul_one]
    rw [h1, h2]
    abel
  have hlyap :
      (-((A - B * R⁻¹ * Bᵀ * (Y * X⁻¹))ᵀ * X⁻¹ +
        X⁻¹ * (A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)))).PosDef := by
    rw [heq]
    exact Matrix.IsUnit.posDef_star_left_conjugate_iff hX.inv.isUnit |>.mpr hLMI
  exact Matrix.isHurwitzStable_of_posDef_lyapunov hX.inv hlyap

end Stabilization

/-! ### 6. Asymmetric LSI Separation and Sharpness Witnesses -/

section Witnesses

/-- Concrete `2 × 2` asymmetric matrix `[[1, 1], [-1, 1]]` satisfying `SatisfiesLSI (-1) P`. -/
def lsiAsymmetricWitnessP : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1], ![-1, 1]]

/-- Definitional unfolding of `lsiAsymmetricWitnessP`. -/
theorem lsiAsymmetricWitnessP_def :
    lsiAsymmetricWitnessP = Matrix.of ![![1, 1], ![-1, 1]] := by rfl

/-- Entrywise evaluation of `lsiAsymmetricWitnessP`. -/
@[simp, grind =]
theorem lsiAsymmetricWitnessP_apply (i j : Fin 2) :
    lsiAsymmetricWitnessP i j = ![![(1 : ℝ), 1], ![-1, 1]] i j := by rfl

/-- `lsiAsymmetricWitnessP` satisfies `SatisfiesLSI (-1) lsiAsymmetricWitnessP`. -/
theorem satisfiesLSI_neg_one_lsiAsymmetricWitnessP :
    SatisfiesLSI (-1) lsiAsymmetricWitnessP := by
  rw [satisfiesLSI_iff]
  have hdiag :
      -((-1 : Matrix (Fin 2) (Fin 2) ℝ) * lsiAsymmetricWitnessP +
        lsiAsymmetricWitnessPᵀ * (-1)) = Matrix.diagonal ![(2 : ℝ), 2] := by
    ext i j
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one,
      Matrix.neg_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      lsiAsymmetricWitnessP_apply]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  rw [hdiag]
  exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

/-- `lsiAsymmetricWitnessP` is not symmetric. -/
theorem not_isSymm_lsiAsymmetricWitnessP : ¬ lsiAsymmetricWitnessP.IsSymm := by
  intro h
  have h01 : lsiAsymmetricWitnessP 1 0 = lsiAsymmetricWitnessP 0 1 := h.apply 0 1
  norm_num [lsiAsymmetricWitnessP] at h01

/-- The classical symmetric Lyapunov operator `(-1) * P + P * (-1)` at
`P = lsiAsymmetricWitnessP` is not symmetric. -/
theorem not_isSymm_lyapunov_lsiAsymmetricWitnessP :
    ¬ (((-1 : Matrix (Fin 2) (Fin 2) ℝ) * lsiAsymmetricWitnessP +
      lsiAsymmetricWitnessP * (-1))).IsSymm := by
  intro h
  have h01 := h.apply 0 1
  simp [lsiAsymmetricWitnessP] at h01
  norm_num at h01

/-- Sharpness witness for `(-A).PosDef`: the symmetric indefinite `2 × 2` matrix
`A = diagonal (-1, 1)` and `P = diagonal (1, -2)` satisfy `¬ (-A).PosDef` and
`SatisfiesLSI A P`, yet `P.trace = -1 < 0`. -/
theorem lsi_sharpness_not_neg_posDef :
    ∃ A P : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsSymm ∧ ¬ (-A).PosDef ∧ SatisfiesLSI A P ∧ P.trace < 0 := by
  refine ⟨Matrix.diagonal ![(-1 : ℝ), 1], Matrix.diagonal ![(1 : ℝ), -2],
    Matrix.isSymm_diagonal _, ?_, ?_, ?_⟩
  · intro hpos
    have h1 : 0 < (-Matrix.diagonal ![(-1 : ℝ), 1]) 1 1 := hpos.diag_pos
    norm_num at h1
  · rw [satisfiesLSI_iff]
    have hdiag :
        -(Matrix.diagonal ![(-1 : ℝ), 1] * Matrix.diagonal ![(1 : ℝ), -2] +
          (Matrix.diagonal ![(1 : ℝ), -2])ᵀ * Matrix.diagonal ![(-1 : ℝ), 1]) =
          Matrix.diagonal ![(2 : ℝ), 4] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [hdiag]
    exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  · rw [Matrix.trace_fin_two]
    norm_num

/-- Non-vacuity witness for LMI stabilization on an unstable coupled `2 × 2` open-loop LTI
system `A = [[1, 2], [0, 2]]` with `B = 1`, `R = 1`, `X = 1`, and `Y = [[3, 1], [1, 4]]`. -/
theorem closedLoop_stabilization_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 2]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 1], ![1, 4]]
    0 < A.trace ∧ (A - B * R⁻¹ * Bᵀ * (Y * X⁻¹)).IsHurwitzStable := by
  intro A B R X Y
  refine ⟨by rw [Matrix.trace_fin_two]; norm_num [A],
    isHurwitzStable_closedLoop_of_lmi Matrix.PosDef.one Matrix.PosDef.one ?_⟩
  have hRinv : R⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have hdiag :
      -((X * Aᵀ + A * X) - Yᵀ * B * R⁻¹ * Bᵀ - B * R⁻¹ * Bᵀ * Y) =
        Matrix.diagonal ![(4 : ℝ), 4] := by
    ext i j
    simp only [hRinv, B, X, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp [A, Y] <;> norm_num
  rw [hdiag]
  exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

end Witnesses

end Papers.arxiv_2502_11556
