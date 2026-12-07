/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. K. Cocke, A. Akerson, S. F. Gorske, K.
   T. Faber, K. Bhattacharya, "On recovering intragranular strain fields from grain-averaged
   strains obtained by high-energy X-ray diffraction microscopy", arXiv:2505.00834 (v1),
   https://arxiv.org/abs/2505.00834. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.Orthotropic
public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Discrete Finite-Element Operators and Best-Approximate Tikhonov Reconstruction

Formalization of Section 3.1 and Appendix A of Cocke et al. (`arXiv:2505.00834v1`),
under standard Lean axioms:

1. **Crystal stiffness tensor and Voigt matrix (Appendix A, Eqs. (15)–(16))**:
   `cubicVoigtMatrix`, `crystalAxisStiffness`, Hooke symmetries, isotropic reduction at `α = 0`,
   Voigt matrix identification, stored-energy positivity (`0 < Y`, `-1 < ν < 1/2`, `0 ≤ α`,
   `d ≤ 3`), and grain rotation invariance.
2. **Discrete finite-element assembly operators (Appendix A, Eqs. (17)–(20))**:
   `boundaryExtensionMatrix` (`Tᵀ T = I` and norm preservation), `elemStrainDispMatrix2D`
   (`B_elem` for 2D bilinear quadrilateral elements), `grainAveragingMatrix` (non-negativity and
   volume-weighted row sums), `nodalEquilibriumMatrix3D`, `equilibriumRhs3D`,
   `nodalEquilibriumGlobal3D`, `uniformAxialLoad3D` (`range Cᵀ` membership and centroid
   equilibrium), and `discreteForwardOp`.
3. **Discrete zero-or-infinite non-uniqueness and QR null-space projector
   (Section 3.1; Appendix A)**:
   `discrete_zero_or_infinite_solutions` (`nG + m < nF`) and `qrNullSpaceProjector`
   (`P = I - Q Qᵀ`).
4. **Best-approximate discrete Tikhonov reconstruction (Section 3.1, Eqs. (11) and (12))**:
   `minimizer_unconstrainedProjected_mem_ker`, `constrained_iff_unconstrainedProjected_minimizer`,
   `existsUnique_unconstrainedProjectedTikhonov`, `existsUnique_constrainedTikhonov`, and
   `existsUnique_bestApproximateReconstruction`.

## Formalization Notes

* Section 3.1, Eqs. (11) and (12) (`hedm_strain_recovery.tex:166-172`): equivalence between
  constrained minimization over `{f | C f = c_F}` and unconstrained projected minimization requires
  both that `P` be the orthogonal projector onto `ker C` (`P.IsSymm`, matching Appendix A line 506
  `P = I - Q Qᵀ`) and that `f_F ∈ range Cᵀ` (`f_F ⊥ ker C`), both of which fail in general
  without those hypotheses (`erratum_tikhonov_equivalence_counterexample`), while holding
  automatically for piecewise-constant axial loads (`uniformAxialLoad3D_mem_range_transpose`).
* Appendix A, Eq. (18) (`hedm_strain_recovery.tex:480`) omits the `1/2` prefactor in entry `(3, 5)`
  of `B_elem` (`\frac{\partial \phi_3}{x_2}` instead of `\frac{1}{2}\frac{\partial \phi_3}{x_2}`),
  yielding nonzero spurious shear strain on infinitesimal rigid rotations
  (`erratum_elemStrainDispMatrix2D_missing_half_witness`).
-/

public section

namespace Papers.arxiv_2505_00834

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Crystal Stiffness Tensor and Voigt Matrix -/

section CrystalStiffness

/-- The `6 × 6` cubic elasticity stiffness matrix in reduced Voigt notation
(Appendix A, Eq. (15)). -/
def cubicVoigtMatrix (c11 c12 c44 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Elasticity.orthotropicBlockMatrix
    (Matrix.of fun i j : Fin 3 ↦ if i = j then c11 else c12) c44 c44 c44

theorem cubicVoigtMatrix_def (c11 c12 c44 : ℝ) :
    cubicVoigtMatrix c11 c12 c44 = Elasticity.orthotropicBlockMatrix
      (Matrix.of fun i j : Fin 3 ↦ if i = j then c11 else c12) c44 c44 c44 := by rfl

/-- The `6 × 6` cubic Voigt stiffness matrix is symmetric. -/
theorem isSymm_cubicVoigtMatrix (c11 c12 c44 : ℝ) :
    (cubicVoigtMatrix c11 c12 c44).IsSymm := by
  rw [cubicVoigtMatrix_def, Elasticity.orthotropicBlockMatrix_isSymm_iff]
  ext i j; simp [eq_comm]

/-- Crystal-frame fourth-order stiffness tensor in `d` dimensions with Young's modulus `Y`,
Poisson's ratio `ν`, and cubic anisotropy parameter `α` (Appendix A, Eq. (16)). -/
noncomputable def crystalAxisStiffness {d : ℕ} (Y ν α : ℝ) :
    Elasticity.FourthOrderTensor (Fin d) :=
  fun i j k l ↦
    (Y * ν) / ((1 + ν) * (1 - 2 * ν)) *
        ((1 : Matrix (Fin d) (Fin d) ℝ) i j * (1 : Matrix (Fin d) (Fin d) ℝ) k l) +
      (Y / (2 * (1 + ν))) *
        ((1 : Matrix (Fin d) (Fin d) ℝ) i k * (1 : Matrix (Fin d) (Fin d) ℝ) j l +
          (1 : Matrix (Fin d) (Fin d) ℝ) i l * (1 : Matrix (Fin d) (Fin d) ℝ) j k) +
      α * ∑ n : Fin d,
        (1 : Matrix (Fin d) (Fin d) ℝ) n i * (1 : Matrix (Fin d) (Fin d) ℝ) n j *
          (1 : Matrix (Fin d) (Fin d) ℝ) n k * (1 : Matrix (Fin d) (Fin d) ℝ) n l

theorem crystalAxisStiffness_def {d : ℕ} (Y ν α : ℝ) :
    crystalAxisStiffness Y ν α = fun i j k l ↦
      (Y * ν) / ((1 + ν) * (1 - 2 * ν)) *
          ((1 : Matrix (Fin d) (Fin d) ℝ) i j * (1 : Matrix (Fin d) (Fin d) ℝ) k l) +
        (Y / (2 * (1 + ν))) *
          ((1 : Matrix (Fin d) (Fin d) ℝ) i k * (1 : Matrix (Fin d) (Fin d) ℝ) j l +
            (1 : Matrix (Fin d) (Fin d) ℝ) i l * (1 : Matrix (Fin d) (Fin d) ℝ) j k) +
        α * ∑ n : Fin d,
          (1 : Matrix (Fin d) (Fin d) ℝ) n i * (1 : Matrix (Fin d) (Fin d) ℝ) n j *
            (1 : Matrix (Fin d) (Fin d) ℝ) n k * (1 : Matrix (Fin d) (Fin d) ℝ) n l := by rfl

@[simp]
theorem crystalAxisStiffness_apply {d : ℕ} (Y ν α : ℝ) (i j k l : Fin d) :
    crystalAxisStiffness Y ν α i j k l =
      (Y * ν) / ((1 + ν) * (1 - 2 * ν)) *
          ((1 : Matrix (Fin d) (Fin d) ℝ) i j * (1 : Matrix (Fin d) (Fin d) ℝ) k l) +
        (Y / (2 * (1 + ν))) *
          ((1 : Matrix (Fin d) (Fin d) ℝ) i k * (1 : Matrix (Fin d) (Fin d) ℝ) j l +
            (1 : Matrix (Fin d) (Fin d) ℝ) i l * (1 : Matrix (Fin d) (Fin d) ℝ) j k) +
        α * ∑ n : Fin d,
          (1 : Matrix (Fin d) (Fin d) ℝ) n i * (1 : Matrix (Fin d) (Fin d) ℝ) n j *
            (1 : Matrix (Fin d) (Fin d) ℝ) n k * (1 : Matrix (Fin d) (Fin d) ℝ) n l := by rfl

/-- `crystalAxisStiffness` satisfies both minor and major Hooke symmetries. -/
theorem isHookeTensor_crystalAxisStiffness {d : ℕ} (Y ν α : ℝ) :
    Elasticity.IsHookeTensor (crystalAxisStiffness (d := d) Y ν α) := by
  have hs : (1 : Matrix (Fin d) (Fin d) ℝ).IsSymm := isSymm_one
  refine Elasticity.isHookeTensor_iff.mpr
    ⟨Elasticity.hasMinorSymm_iff.mpr fun i j k l ↦ ⟨?_, ?_⟩,
      Elasticity.hasMajorSymm_iff.mpr fun i j k l ↦ ?_⟩
  · simp only [crystalAxisStiffness_apply, hs.apply i j]
    congr 1
    · ring
    · congr 1; refine Finset.sum_congr rfl fun n _ ↦ by ring
  · simp only [crystalAxisStiffness_apply, hs.apply k l]
    congr 1
    · ring
    · congr 1; refine Finset.sum_congr rfl fun n _ ↦ by ring
  · simp only [crystalAxisStiffness_apply, hs.apply i k, hs.apply j l, hs.apply i l, hs.apply j k]
    congr 1
    · ring
    · congr 1; refine Finset.sum_congr rfl fun n _ ↦ by ring

/-- At zero cubic anisotropy `α = 0`, the 3D crystal stiffness tensor reduces to the isotropic
Hooke tensor with bulk modulus `Y / (3 (1 - 2 ν))` and shear modulus `Y / (2 (1 + ν))`. -/
theorem crystalAxisStiffness_zero_anisotropy {Y ν : ℝ} (hν1 : 1 + ν ≠ 0) (hν2 : 1 - 2 * ν ≠ 0) :
    crystalAxisStiffness (d := 3) Y ν 0 =
      Elasticity.isotropicElasticity (Y / (3 * (1 - 2 * ν))) (Y / (2 * (1 + ν))) := by
  have h1 : Y / (3 * (1 - 2 * ν)) - 2 * (Y / (2 * (1 + ν))) / 3 =
      (Y * ν) / ((1 + ν) * (1 - 2 * ν)) := by
    have h2 : 2 * (Y / (2 * (1 + ν))) / 3 = Y / (3 * (1 + ν)) := by
      rw [mul_div_assoc', mul_div_mul_left _ _ (show (2 : ℝ) ≠ 0 by norm_num), div_div, mul_comm 3]
    rw [h2, div_sub_div _ _ (mul_ne_zero (by norm_num) hν2) (mul_ne_zero (by norm_num) hν1)]
    have hnum : Y * (3 * (1 + ν)) - 3 * (1 - 2 * ν) * Y = 9 * (Y * ν) := by ring
    have hden : 3 * (1 - 2 * ν) * (3 * (1 + ν)) = 9 * ((1 + ν) * (1 - 2 * ν)) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ (show (9 : ℝ) ≠ 0 by norm_num)]
  rw [Elasticity.isotropicElasticity_def]
  funext i j k l
  simp only [crystalAxisStiffness_apply, Elasticity.isotropicTensor_apply,
    Elasticity.sphericalProjector_apply, Elasticity.deviatoricProjector_apply,
    Elasticity.symmIdentity_apply, Fintype.card_fin, Nat.cast_ofNat, zero_mul, add_zero]
  linear_combination ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (1 : Matrix (Fin 3) (Fin 3) ℝ) k l) *
    h1.symm

/-- In 3D, the `6 × 6` Voigt matrix of `crystalAxisStiffness Y ν α` matches `cubicVoigtMatrix`
with `c₁₁ = Y (1 - ν) / ((1 + ν)(1 - 2 ν)) + α`, `c₁₂ = Y ν / ((1 + ν)(1 - 2 ν))`, and
`c₄₄ = Y / (2 (1 + ν))`. -/
theorem voigtMatrixOfTensor_crystalAxisStiffness {Y ν α : ℝ} (hν1 : 1 + ν ≠ 0)
    (hν2 : 1 - 2 * ν ≠ 0) :
    Elasticity.voigtMatrixOfTensor (crystalAxisStiffness (d := 3) Y ν α) =
      cubicVoigtMatrix (Y * (1 - ν) / ((1 + ν) * (1 - 2 * ν)) + α)
        (Y * ν / ((1 + ν) * (1 - 2 * ν))) (Y / (2 * (1 + ν))) := by
  have hden : (1 + ν) * (1 - 2 * ν) ≠ 0 := mul_ne_zero hν1 hν2
  have hc11 : Y * ν / ((1 + ν) * (1 - 2 * ν)) + Y / (2 * (1 + ν)) * 2 =
      Y * (1 - ν) / ((1 + ν) * (1 - 2 * ν)) := by
    have h2 : Y / (2 * (1 + ν)) * 2 = Y * (1 - 2 * ν) / ((1 + ν) * (1 - 2 * ν)) := by
      rw [div_mul_eq_mul_div, mul_comm 2 (1 + ν),
        mul_div_mul_right _ _ (show (2 : ℝ) ≠ 0 by norm_num),
        ← mul_div_mul_right Y (1 + ν) hν2]
    rw [h2, ← add_div, div_eq_div_iff hden hden]
    ring
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [Elasticity.voigtMatrixOfTensor_apply, cubicVoigtMatrix_def,
      Elasticity.orthotropicBlockMatrix_def, Matrix.of_apply, crystalAxisStiffness_apply,
      Fin.sum_univ_three, Matrix.one_apply] <;>
    norm_num <;>
    exact hc11

private lemma applyMatrix_crystalAxisStiffness_of_isSymm {d : ℕ} [NeZero d] (Y ν α : ℝ)
    {ε : Matrix (Fin d) (Fin d) ℝ} (hε : ε.IsSymm) :
    Elasticity.applyMatrix (crystalAxisStiffness Y ν α) ε =
      (((Y * ν) / ((1 + ν) * (1 - 2 * ν))) * ε.trace) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (Y / (1 + ν)) • ε + α • Matrix.diagonal fun i : Fin d ↦ ε i i := by
  let lam : ℝ := (Y * ν) / ((1 + ν) * (1 - 2 * ν))
  let mu : ℝ := Y / (1 + ν)
  let cubicPart : Elasticity.FourthOrderTensor (Fin d) := fun i j k l ↦
    ∑ n : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) n i * (1 : Matrix (Fin d) (Fin d) ℝ) n j *
      (1 : Matrix (Fin d) (Fin d) ℝ) n k * (1 : Matrix (Fin d) (Fin d) ℝ) n l
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hdecomp : crystalAxisStiffness (d := d) Y ν α =
      (lam * (d : ℝ)) • Elasticity.sphericalProjector +
        mu • Elasticity.symmIdentity + α • cubicPart := by
    funext i j k l
    simp only [crystalAxisStiffness_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Elasticity.sphericalProjector_apply, Elasticity.symmIdentity_apply, Fintype.card_fin]
    conv_rhs =>
      rw [mul_assoc lam (d : ℝ), ← mul_assoc (d : ℝ), mul_inv_cancel₀ hd_ne, one_mul,
        ← mul_assoc mu]
    dsimp [lam, mu]
    rw [div_mul_div_comm, mul_one, mul_comm (1 + ν) 2]
  have hcubic : Elasticity.applyMatrix cubicPart ε = Matrix.diagonal fun i : Fin d ↦ ε i i := by
    ext i j
    simp only [Elasticity.applyMatrix_apply, cubicPart, Matrix.diagonal_apply]
    have hterm : ∀ k l : Fin d,
        (∑ n : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) n i * (1 : Matrix (Fin d) (Fin d) ℝ) n j *
          (1 : Matrix (Fin d) (Fin d) ℝ) n k * (1 : Matrix (Fin d) (Fin d) ℝ) n l) * ε k l =
        if i = j ∧ k = i ∧ l = i then ε i i else 0 := fun k l ↦ by
      by_cases h : i = j ∧ k = i ∧ l = i
      · rcases h with ⟨rfl, rfl, rfl⟩
        rw [ite_eq_left_iff.mpr fun hne ↦ absurd ⟨rfl, rfl, rfl⟩ hne, Finset.sum_eq_single l]
        · simp
        · intro n _ hni; simp [hni]
        · intro hi; exact absurd (Finset.mem_univ l) hi
      · rw [ite_eq_right_iff.mpr fun hpos ↦ absurd hpos h, mul_eq_zero]; left
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        by_cases hni : n = i
        · subst hni; simp only [Matrix.one_apply_eq, one_mul, mul_eq_zero, Matrix.one_apply]
          grind
        · simp [hni]
    simp only [hterm]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, true_and]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp [hij]
  rw [hdecomp, Elasticity.applyMatrix_add_left, Elasticity.applyMatrix_add_left,
    Elasticity.applyMatrix_smul_left, Elasticity.applyMatrix_smul_left,
    Elasticity.applyMatrix_smul_left, Elasticity.applyMatrix_sphericalProjector,
    Elasticity.applyMatrix_symmIdentity_of_isSymm hε, hcubic, Fintype.card_fin,
    smul_smul, smul_smul, mul_assoc lam, mul_inv_cancel₀ hd_ne, mul_one]

/-- Stored elastic energy of `crystalAxisStiffness Y ν α` is strictly positive on every nonzero
symmetric strain matrix when `0 < Y`, `-1 < ν < 1/2`, `0 ≤ α`, and `d ≤ 3`. -/
theorem hookeStoredEnergy_crystalAxisStiffness_pos {d : ℕ} (hd : d ≤ 3) {Y ν α : ℝ}
    (hY : 0 < Y) (hν1 : -1 < ν) (hν2 : ν < 1 / 2) (hα : 0 ≤ α)
    {ε : Matrix (Fin d) (Fin d) ℝ} (hε : ε.IsSymm) (hε0 : ε ≠ 0) :
    0 < Elasticity.hookeStoredEnergy (crystalAxisStiffness Y ν α) ε := by
  have h1p : 0 < 1 + ν := by linarith
  have h2m : 0 < 1 - 2 * ν := by linarith
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
    subst hd0; exact hε0 (Subsingleton.elim _ _)
  have : NeZero d := ⟨hd_pos.ne'⟩
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd_pos
  have hnorm_pos : 0 < ‖ε‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hε0)
  let lam : ℝ := (Y * ν) / ((1 + ν) * (1 - 2 * ν))
  let mu : ℝ := Y / (1 + ν)
  have hquad : ⟪Elasticity.applyMatrix (crystalAxisStiffness Y ν α) ε, ε⟫_ℝ =
      lam * ε.trace ^ 2 + mu * ‖ε‖ ^ 2 + α * ∑ i : Fin d, ε i i ^ 2 := by
    rw [applyMatrix_crystalAxisStiffness_of_isSymm Y ν α hε, inner_add_left, inner_add_left,
      frobenius_inner_smul_left, frobenius_inner_smul_left, frobenius_inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul,
      frobenius_real_inner_eq_sum_mul]
    have ht1 : ∑ i : Fin d, ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j * ε i j = ε.trace := by
      simp only [Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have ht3 : ∑ i : Fin d, ∑ j : Fin d, (Matrix.diagonal fun k : Fin d ↦ ε k k) i j * ε i j =
        ∑ i : Fin d, ε i i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [sq]
      · intro j _ hji; simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [ht1, ht3]; dsimp [lam, mu]; ring
  have hcubic : 0 ≤ α * ∑ i : Fin d, ε i i ^ 2 :=
    mul_nonneg hα (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hiso : 0 < lam * ε.trace ^ 2 + mu * ‖ε‖ ^ 2 := by
    by_cases hν0 : 0 ≤ ν
    · have hlam : 0 ≤ lam := div_nonneg (mul_nonneg hY.le hν0) (mul_pos h1p h2m).le
      have hmu : 0 < mu := div_pos hY h1p
      nlinarith [sq_nonneg ε.trace]
    · push Not at hν0
      have hlam : lam < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hY hν0) (mul_pos h1p h2m)
      have htr_le : ε.trace ^ 2 ≤ (d : ℝ) * ‖ε‖ ^ 2 := by
        have hpyth := Elasticity.frobenius_norm_sq_eq_trace_add_deviatoric ε
        rw [Fintype.card_fin] at hpyth
        have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
        have h1 : (d : ℝ)⁻¹ * ε.trace ^ 2 ≤ ‖ε‖ ^ 2 := by
          nlinarith [sq_nonneg ‖Elasticity.deviatoric ε‖]
        calc ε.trace ^ 2 = (d : ℝ) * ((d : ℝ)⁻¹ * ε.trace ^ 2) := by
              rw [← mul_assoc, mul_inv_cancel₀ hd_real.ne', one_mul]
          _ ≤ (d : ℝ) * ‖ε‖ ^ 2 := mul_le_mul_of_nonneg_left h1 hd_real.le
      have hd_le3 : (d : ℝ) ≤ 3 := by exact_mod_cast hd
      have hmod : 0 < (d : ℝ) * lam + mu := by
        have h3 : (3 : ℝ) * lam + mu = Y / (1 - 2 * ν) := by
          dsimp [lam, mu]
          rw [mul_div_assoc', div_add_div _ _ (mul_ne_zero h1p.ne' h2m.ne') h1p.ne',
            div_eq_div_iff (mul_ne_zero (mul_ne_zero h1p.ne' h2m.ne') h1p.ne') h2m.ne']
          ring
        have h3pos : 0 < Y / (1 - 2 * ν) := div_pos hY h2m
        nlinarith
      nlinarith
  rw [Elasticity.hookeStoredEnergy_def, hquad]; linarith

/-- Rotating `crystalAxisStiffness` by any grain orientation matrix `Q` preserves Hooke
symmetry. -/
theorem isHookeTensor_grainStiffness {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (Y ν α : ℝ) :
    Elasticity.IsHookeTensor
      (Elasticity.rotateFourthOrderTensor Q (crystalAxisStiffness Y ν α)) :=
  Elasticity.isHookeTensor_rotateFourthOrderTensor Q (isHookeTensor_crystalAxisStiffness Y ν α)

end CrystalStiffness

/-! ### 2. Discrete Finite-Element Assembly Operators -/

section DiscreteAssembly

/-- Boundary force extension matrix `T ∈ ℝ^{m × p}` mapping boundary DOFs to global nodal DOFs
along an injective index map `S : Fin p ↪ Fin m` (Appendix A, Eq. (17)). -/
def boundaryExtensionMatrix {m p : ℕ} (S : Fin p ↪ Fin m) : Matrix (Fin m) (Fin p) ℝ :=
  Matrix.of fun i j ↦ if S j = i then 1 else 0

theorem boundaryExtensionMatrix_def {m p : ℕ} (S : Fin p ↪ Fin m) :
    boundaryExtensionMatrix S = Matrix.of fun i j ↦ if S j = i then 1 else 0 := by rfl

@[simp]
theorem boundaryExtensionMatrix_apply {m p : ℕ} (S : Fin p ↪ Fin m) (i : Fin m) (j : Fin p) :
    boundaryExtensionMatrix S i j = if S j = i then 1 else 0 := by rfl

/-- The columns of `boundaryExtensionMatrix S` are orthonormal: `Tᵀ T = I`. -/
theorem transpose_mul_boundaryExtensionMatrix {m p : ℕ} (S : Fin p ↪ Fin m) :
    (boundaryExtensionMatrix S)ᵀ * boundaryExtensionMatrix S = 1 := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, transpose_apply, boundaryExtensionMatrix_apply]
  rw [Finset.sum_eq_single (S j₁)]
  · by_cases hj : j₁ = j₂
    · subst hj; simp
    · have hne : S j₂ ≠ S j₁ := fun h ↦ hj (S.injective h).symm
      simp [hne, hj]
  · intro i _ hi; simp [Ne.symm hi]
  · intro hmem; exact absurd (Finset.mem_univ (S j₁)) hmem

/-- `boundaryExtensionMatrix S` preserves the Euclidean norm of prescribed boundary force
vectors. -/
theorem norm_boundaryExtensionMatrix_toEuclideanLin {m p : ℕ} (S : Fin p ↪ Fin m)
    (f : EuclideanSpace ℝ (Fin p)) :
    ‖(boundaryExtensionMatrix S).toEuclideanLin f‖ = ‖f‖ := by
  have hsq : ‖(boundaryExtensionMatrix S).toEuclideanLin f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      Matrix.conjTranspose_eq_transpose_of_trivial, transpose_mul_boundaryExtensionMatrix,
      toLpLin_one, LinearMap.id_apply]
  exact le_antisymm
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.le)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.ge)

/-- 2D bilinear quadrilateral element strain--displacement matrix `B_elem ∈ ℝ^{3 × 8}` mapping
nodal displacements `(u₀, v₀, u₁, v₁, u₂, v₂, u₃, v₃)` to tensorial symmetric strains
`(ε₁₁, ε₂₂, ε₁₂)` (Appendix A, Eq. (18), `hedm_strain_recovery.tex:480`). Note: Eq. (18) omits the
`1/2` prefactor in entry `(3, 5)` (0-indexed `(2, 4)`). -/
noncomputable def elemStrainDispMatrix2D (dphi1 dphi2 : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 8) ℝ :=
  Matrix.of fun i j ↦
    let a : Fin 4 := ⟨j.1 / 2, by omega⟩
    if i = 0 then (if j.1 % 2 = 0 then dphi1 a else 0)
    else if i = 1 then (if j.1 % 2 = 0 then 0 else dphi2 a)
    else (1 / 2 : ℝ) * (if j.1 % 2 = 0 then dphi2 a else dphi1 a)

theorem elemStrainDispMatrix2D_def (dphi1 dphi2 : Fin 4 → ℝ) :
    elemStrainDispMatrix2D dphi1 dphi2 =
      Matrix.of fun i j ↦
        let a : Fin 4 := ⟨j.1 / 2, by omega⟩
        if i = 0 then (if j.1 % 2 = 0 then dphi1 a else 0)
        else if i = 1 then (if j.1 % 2 = 0 then 0 else dphi2 a)
        else (1 / 2 : ℝ) * (if j.1 % 2 = 0 then dphi2 a else dphi1 a) := by rfl

/-- Applying `elemStrainDispMatrix2D` to stacked nodal displacements `(u_a, v_a)_{a<4}` computes
the tensorial symmetric gradient `(∑ dphi1 u, ∑ dphi2 v, (1/2)(∑ dphi2 u + ∑ dphi1 v))`. -/
theorem elemStrainDispMatrix2D_mulVec (dphi1 dphi2 : Fin 4 → ℝ) (u : Fin 4 → ℝ × ℝ) :
    let uVec : Fin 8 → ℝ := fun j ↦
      let a : Fin 4 := ⟨j.1 / 2, by omega⟩
      if j.1 % 2 = 0 then (u a).1 else (u a).2
    elemStrainDispMatrix2D dphi1 dphi2 *ᵥ uVec =
      ![∑ a : Fin 4, dphi1 a * (u a).1,
        ∑ a : Fin 4, dphi2 a * (u a).2,
        (1 / 2 : ℝ) * (∑ a : Fin 4, dphi2 a * (u a).1 + ∑ a : Fin 4, dphi1 a * (u a).2)] := by
  intro uVec
  ext i
  fin_cases i
  · simp only [elemStrainDispMatrix2D_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.sum_univ_eight, Fin.sum_univ_four, uVec]
    norm_num
  · simp only [elemStrainDispMatrix2D_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.sum_univ_eight, Fin.sum_univ_four, uVec]
    norm_num
  · simp only [elemStrainDispMatrix2D_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.sum_univ_eight, Fin.sum_univ_four, uVec]
    norm_num; ring

/-- **Erratum 3 witness (Appendix A, Eq. (18) missing `1/2` in entry `(3, 5)`)**: for standard
bilinear shape function gradients at the center `(1/2, 1/2)` of `[0, 1]²` and a pure infinitesimal
rigid-body rotation `u(x, y) = (-y, x)` at the four corners, the corrected `elemStrainDispMatrix2D`
produces exact zero strain `0`, whereas the published matrix missing `1/2` at 0-indexed entry
`(2, 4)` yields spurious tensorial shear strain `-1/4 ≠ 0`. -/
theorem erratum_elemStrainDispMatrix2D_missing_half_witness :
    let dphi1 : Fin 4 → ℝ := ![-1 / 2, 1 / 2, 1 / 2, -1 / 2]
    let dphi2 : Fin 4 → ℝ := ![-1 / 2, -1 / 2, 1 / 2, 1 / 2]
    let uRot : Fin 4 → ℝ × ℝ := ![(0, 0), (0, 1), (-1, 1), (-1, 0)]
    let uVec : Fin 8 → ℝ := fun j ↦
      let a : Fin 4 := ⟨j.1 / 2, by omega⟩
      if j.1 % 2 = 0 then (uRot a).1 else (uRot a).2
    let Btrue := elemStrainDispMatrix2D dphi1 dphi2
    let Bpaper := Matrix.of fun i : Fin 3 ↦ fun j : Fin 8 ↦
      if i = 2 ∧ j = 4 then dphi2 2 else Btrue i j
    Btrue *ᵥ uVec = 0 ∧ (Bpaper *ᵥ uVec) 2 = -1 / 4 ∧ Bpaper *ᵥ uVec ≠ 0 := by
  dsimp only
  set dphi1 : Fin 4 → ℝ := ![-1 / 2, 1 / 2, 1 / 2, -1 / 2]
  set dphi2 : Fin 4 → ℝ := ![-1 / 2, -1 / 2, 1 / 2, 1 / 2]
  set uRot : Fin 4 → ℝ × ℝ := ![(0, 0), (0, 1), (-1, 1), (-1, 0)]
  let uVec : Fin 8 → ℝ := fun j ↦
    let a : Fin 4 := ⟨j.1 / 2, by omega⟩
    if j.1 % 2 = 0 then (uRot a).1 else (uRot a).2
  have htrue : elemStrainDispMatrix2D dphi1 dphi2 *ᵥ uVec = 0 := by
    rw [elemStrainDispMatrix2D_mulVec]
    ext i
    fin_cases i <;> simp [dphi1, dphi2, uRot, Fin.sum_univ_four] <;> norm_num
  have hpaper2 :
      ((Matrix.of fun i : Fin 3 ↦ fun j : Fin 8 ↦
          if i = 2 ∧ j = 4 then dphi2 2 else elemStrainDispMatrix2D dphi1 dphi2 i j) *ᵥ uVec) 2 =
        -1 / 4 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, elemStrainDispMatrix2D_def,
      Fin.sum_univ_eight, uVec, dphi1, dphi2, uRot]
    norm_num
  have hpaper_ne :
      (Matrix.of fun i : Fin 3 ↦ fun j : Fin 8 ↦
          if i = 2 ∧ j = 4 then dphi2 2 else elemStrainDispMatrix2D dphi1 dphi2 i j) *ᵥ uVec ≠ 0 :=
    fun h ↦ by
      have h2 := congrFun h 2
      rw [hpaper2, Pi.zero_apply] at h2
      norm_num at h2
  exact ⟨htrue, hpaper2, hpaper_ne⟩

/-- Volume-weighted grain-averaging matrix `G ∈ ℝ^{nG × nE}` (Appendix A, Eq. (19)). -/
noncomputable def grainAveragingMatrix {nG nE : ℕ} (grainOf : Fin nE → Fin nG)
    (volElem : Fin nE → ℝ) (volGrain : Fin nG → ℝ) : Matrix (Fin nG) (Fin nE) ℝ :=
  Matrix.of fun g e ↦ if grainOf e = g then volElem e / volGrain g else 0

theorem grainAveragingMatrix_def {nG nE : ℕ} (grainOf : Fin nE → Fin nG)
    (volElem : Fin nE → ℝ) (volGrain : Fin nG → ℝ) :
    grainAveragingMatrix grainOf volElem volGrain =
      Matrix.of fun g e ↦ if grainOf e = g then volElem e / volGrain g else 0 := by rfl

@[simp]
theorem grainAveragingMatrix_apply {nG nE : ℕ} (grainOf : Fin nE → Fin nG)
    (volElem : Fin nE → ℝ) (volGrain : Fin nG → ℝ) (g : Fin nG) (e : Fin nE) :
    grainAveragingMatrix grainOf volElem volGrain g e =
      if grainOf e = g then volElem e / volGrain g else 0 := by rfl

/-- Entries of `grainAveragingMatrix` are nonnegative for nonnegative element and grain volumes. -/
theorem grainAveragingMatrix_nonneg {nG nE : ℕ} {grainOf : Fin nE → Fin nG}
    {volElem : Fin nE → ℝ} {volGrain : Fin nG → ℝ}
    (hE : ∀ e, 0 ≤ volElem e) (hG : ∀ g, 0 ≤ volGrain g) (g : Fin nG) (e : Fin nE) :
    0 ≤ grainAveragingMatrix grainOf volElem volGrain g e := by
  simp only [grainAveragingMatrix_apply]
  split_ifs
  · exact div_nonneg (hE e) (hG g)
  · exact le_rfl

/-- Each row sum of `grainAveragingMatrix` equals the total volume of elements assigned to that
grain divided by `volGrain g`. -/
theorem grainAveragingMatrix_row_sum {nG nE : ℕ} (grainOf : Fin nE → Fin nG)
    (volElem : Fin nE → ℝ) (volGrain : Fin nG → ℝ) (g : Fin nG) :
    ∑ e : Fin nE, grainAveragingMatrix grainOf volElem volGrain g e =
      (∑ e ∈ Finset.univ.filter (fun e ↦ grainOf e = g), volElem e) / volGrain g := by
  simp only [grainAveragingMatrix_apply, Finset.sum_filter, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> ring

/-- When `volGrain g ≠ 0` equals the sum of volumes of elements in grain `g`, row `g` sums to
`1`. -/
theorem grainAveragingMatrix_row_sum_eq_one {nG nE : ℕ} {grainOf : Fin nE → Fin nG}
    {volElem : Fin nE → ℝ} {volGrain : Fin nG → ℝ} {g : Fin nG} (hvol : volGrain g ≠ 0)
    (hpart : ∑ e ∈ Finset.univ.filter (fun e ↦ grainOf e = g), volElem e = volGrain g) :
    ∑ e : Fin nE, grainAveragingMatrix grainOf volElem volGrain g e = 1 := by
  rw [grainAveragingMatrix_row_sum, hpart, div_self hvol]

/-- 3D nodal force and moment equilibrium matrix `C_node ∈ ℝ^{7 × 3}` at boundary node `x` with
top-surface indicator `isTop` (Appendix A, Eq. (20)). -/
def nodalEquilibriumMatrix3D (isTop : Bool) (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 7) (Fin 3) ℝ :=
  let ind : ℝ := if isTop then 1 else 0
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => -ind | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 1 - ind | 2, 2 => 0
    | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 1
    | 4, 0 => 0 | 4, 1 => -x 2 | 4, 2 => x 1
    | 5, 0 => x 2 | 5, 1 => 0 | 5, 2 => -x 0
    | 6, 0 => -x 1 | 6, 1 => x 0 | 6, 2 => 0

theorem nodalEquilibriumMatrix3D_def (isTop : Bool) (x : EuclideanSpace ℝ (Fin 3)) :
    nodalEquilibriumMatrix3D isTop x =
      let ind : ℝ := if isTop then 1 else 0
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
        | 1, 0 => 0 | 1, 1 => -ind | 1, 2 => 0
        | 2, 0 => 0 | 2, 1 => 1 - ind | 2, 2 => 0
        | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 1
        | 4, 0 => 0 | 4, 1 => -x 2 | 4, 2 => x 1
        | 5, 0 => x 2 | 5, 1 => 0 | 5, 2 => -x 0
        | 6, 0 => -x 1 | 6, 1 => x 0 | 6, 2 => 0 := by rfl

/-- Right-hand side equilibrium target vector `c_F = (0, F, F, 0, 0, 0, 0)ᵀ` for axial load `F`
(Appendix A, Eq. (20)). -/
noncomputable def equilibriumRhs3D (F : ℝ) : EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 ![0, F, F, 0, 0, 0, 0]

theorem equilibriumRhs3D_def (F : ℝ) :
    equilibriumRhs3D F = WithLp.toLp 2 ![0, F, F, 0, 0, 0, 0] := by rfl

private lemma nodalEquilibrium_row {nF : ℕ} (isTop : Fin nF → Bool)
    (pos : Fin nF → EuclideanSpace ℝ (Fin 3)) (f : Fin nF → EuclideanSpace ℝ (Fin 3))
    {F : ℝ}
    (heq : ∑ k : Fin nF, (nodalEquilibriumMatrix3D (isTop k) (pos k)).toEuclideanLin (f k) =
      equilibriumRhs3D F)
    (i : Fin 7) :
    ∑ k : Fin nF,
      (nodalEquilibriumMatrix3D (isTop k) (pos k) i 0 * f k 0 +
        nodalEquilibriumMatrix3D (isTop k) (pos k) i 1 * f k 1 +
        nodalEquilibriumMatrix3D (isTop k) (pos k) i 2 * f k 2) =
      equilibriumRhs3D F i := by
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 7) ↦ v.ofLp i) heq
  rw [WithLp.ofLp_sum, Finset.sum_apply] at h
  simpa only [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_three] using h

/-- Exact 3D nodal force and moment balance implied by `∑ k, C_node(x_k) f_k = c_F`
(Appendix A, Eq. (20)): zero net transverse forces, top/bottom axial loads `∓F` summing to zero,
and vanishing 3D cross-product moment `∑_k x_k × f_k = 0`. -/
theorem nodalEquilibrium_force_and_moment_balance {nF : ℕ} (isTop : Fin nF → Bool)
    (pos : Fin nF → EuclideanSpace ℝ (Fin 3)) (f : Fin nF → EuclideanSpace ℝ (Fin 3))
    {F : ℝ}
    (heq : ∑ k : Fin nF, (nodalEquilibriumMatrix3D (isTop k) (pos k)).toEuclideanLin (f k) =
      equilibriumRhs3D F) :
    (∑ k : Fin nF, f k 0 = 0) ∧
      (∑ k ∈ Finset.univ.filter (fun k ↦ isTop k = true), f k 1 = -F) ∧
      (∑ k ∈ Finset.univ.filter (fun k ↦ isTop k = false), f k 1 = F) ∧
      (∑ k : Fin nF, f k 1 = 0) ∧
      (∑ k : Fin nF, f k 2 = 0) ∧
      (∑ k : Fin nF, (pos k 1 * f k 2 - pos k 2 * f k 1) = 0) ∧
      (∑ k : Fin nF, (pos k 2 * f k 0 - pos k 0 * f k 2) = 0) ∧
      (∑ k : Fin nF, (pos k 0 * f k 1 - pos k 1 * f k 0) = 0) := by
  have hr := nodalEquilibrium_row isTop pos f heq
  have hfx : ∑ k : Fin nF, f k 0 = 0 := by
    simpa [nodalEquilibriumMatrix3D_def, equilibriumRhs3D_def] using hr 0
  have hfz : ∑ k : Fin nF, f k 2 = 0 := by
    simpa [nodalEquilibriumMatrix3D_def, equilibriumRhs3D_def] using hr 3
  have htop : ∑ k ∈ Finset.univ.filter (fun k ↦ isTop k = true), f k 1 = -F := by
    have h1' : ∑ k : Fin nF, -(if isTop k = true then (1 : ℝ) else 0) * f k 1 = F := by
      simpa [nodalEquilibriumMatrix3D_def, equilibriumRhs3D_def] using hr 1
    have h1'' : ∑ k ∈ Finset.univ.filter (fun k ↦ isTop k = true), -(f k 1) = F := by
      rw [Finset.sum_filter]
      refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) h1'
      split_ifs <;> ring
    rw [Finset.sum_neg_distrib] at h1''; linarith
  have hbot : ∑ k ∈ Finset.univ.filter (fun k ↦ isTop k = false), f k 1 = F := by
    have h2' : ∑ k : Fin nF, (1 - if isTop k = true then (1 : ℝ) else 0) * f k 1 = F := by
      simpa [nodalEquilibriumMatrix3D_def, equilibriumRhs3D_def] using hr 2
    rw [Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) h2'
    cases isTop k <;> simp
  have hfy : ∑ k : Fin nF, f k 1 = 0 := by
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin nF))
      (fun k ↦ isTop k = true) (fun k ↦ f k 1)
    have hnot : Finset.univ.filter (fun k : Fin nF ↦ ¬isTop k = true) =
        Finset.univ.filter (fun k : Fin nF ↦ isTop k = false) := by ext k; simp
    rw [hnot, htop, hbot] at hpart; linarith
  refine ⟨hfx, htop, hbot, hfy, hfz, ?_, ?_, ?_⟩
  · simpa [nodalEquilibriumMatrix3D_def, equilibriumRhs3D_def, sub_eq_add_neg, add_comm,
      mul_comm] using hr 4
  · simpa [nodalEquilibriumMatrix3D_def, equilibriumRhs3D_def, sub_eq_add_neg, mul_comm] using hr 5
  · simpa [nodalEquilibriumMatrix3D_def, equilibriumRhs3D_def, sub_eq_add_neg, add_comm,
      mul_comm] using hr 6

/-- Globally assembled 3D nodal equilibrium matrix `C ∈ ℝ^{7 × 3 nF}` concatenating
`nodalEquilibriumMatrix3D (isTop k) (pos k)` horizontally across all `nF` loaded boundary
nodes (Appendix A, Eq. (20)). -/
def nodalEquilibriumGlobal3D {nF : ℕ} (isTop : Fin nF → Bool)
    (pos : Fin nF → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 7) (Fin (3 * nF)) ℝ :=
  Matrix.of fun i j ↦
    nodalEquilibriumMatrix3D (isTop ⟨j.1 / 3, by omega⟩) (pos ⟨j.1 / 3, by omega⟩)
      i ⟨j.1 % 3, by omega⟩

theorem nodalEquilibriumGlobal3D_def {nF : ℕ} (isTop : Fin nF → Bool)
    (pos : Fin nF → EuclideanSpace ℝ (Fin 3)) :
    nodalEquilibriumGlobal3D isTop pos = Matrix.of fun i j ↦
      nodalEquilibriumMatrix3D (isTop ⟨j.1 / 3, by omega⟩) (pos ⟨j.1 / 3, by omega⟩)
        i ⟨j.1 % 3, by omega⟩ := by rfl

/-- Piecewise-constant axial nodal load vector `f_F ∈ ℝ^{3 nF}` prescribing `(0, cTop, 0)` on
every top node (`isTop k = true`) and `(0, cBot, 0)` on every bottom node (`isTop k = false`)
(Section 3.1 / Appendix A, line 505). -/
noncomputable def uniformAxialLoad3D {nF : ℕ} (isTop : Fin nF → Bool) (cTop cBot : ℝ) :
    EuclideanSpace ℝ (Fin (3 * nF)) :=
  WithLp.toLp 2 fun j : Fin (3 * nF) ↦
    if j.1 % 3 = 1 then (if isTop ⟨j.1 / 3, by omega⟩ then cTop else cBot) else 0

theorem uniformAxialLoad3D_def {nF : ℕ} (isTop : Fin nF → Bool) (cTop cBot : ℝ) :
    uniformAxialLoad3D isTop cTop cBot = WithLp.toLp 2 fun j : Fin (3 * nF) ↦
      if j.1 % 3 = 1 then (if isTop ⟨j.1 / 3, by omega⟩ then cTop else cBot) else 0 := by rfl

/-- Every piecewise-constant axial load `uniformAxialLoad3D isTop cTop cBot` lies in
`range Cᵀ = (ker C)⊥` for `C = nodalEquilibriumGlobal3D isTop pos`, unconditionally in the
node coordinates `pos` and load levels `cTop, cBot`. -/
theorem uniformAxialLoad3D_mem_range_transpose {nF : ℕ} (isTop : Fin nF → Bool)
    (pos : Fin nF → EuclideanSpace ℝ (Fin 3)) (cTop cBot : ℝ) :
    uniformAxialLoad3D isTop cTop cBot ∈
      LinearMap.range (nodalEquilibriumGlobal3D isTop pos)ᵀ.toEuclideanLin := by
  refine ⟨WithLp.toLp 2 ![0, -cTop, cBot, 0, 0, 0, 0], ?_⟩
  ext j
  simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, transpose_apply,
    nodalEquilibriumGlobal3D_def, Matrix.of_apply, Fin.sum_univ_succ,
    Fin.isValue, WithLp.ofLp_toLp, uniformAxialLoad3D_def]
  have hmod : j.1 % 3 = 0 ∨ j.1 % 3 = 1 ∨ j.1 % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · simp [hm, nodalEquilibriumMatrix3D_def]
  · cases isTop ⟨j.1 / 3, by omega⟩ <;> simp [hm, nodalEquilibriumMatrix3D_def]
  · simp [hm, nodalEquilibriumMatrix3D_def]

private lemma sum_fin_three_mul {nF : ℕ} (g : Fin (3 * nF) → ℝ) :
    ∑ j : Fin (3 * nF), g j =
      ∑ k : Fin nF,
        (g ⟨3 * k.1, by omega⟩ + g ⟨3 * k.1 + 1, by omega⟩ + g ⟨3 * k.1 + 2, by omega⟩) := by
  let e : Fin nF × Fin 3 ≃ Fin (3 * nF) :=
    { toFun := fun p ↦ ⟨3 * p.1.1 + p.2.1, by omega⟩
      invFun := fun j ↦ (⟨j.1 / 3, by omega⟩, ⟨j.1 % 3, by omega⟩)
      left_inv := fun ⟨k, c⟩ ↦ by ext <;> dsimp <;> omega
      right_inv := fun j ↦ by ext; dsimp; omega }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.sum_univ_three]
  simp [e, add_assoc]

private lemma nodalEquilibriumGlobal3D_uniformAxialLoad3D_apply {nF : ℕ} (isTop : Fin nF → Bool)
    (pos : Fin nF → EuclideanSpace ℝ (Fin 3)) (cTop cBot : ℝ) (i : Fin 7) :
    (nodalEquilibriumGlobal3D isTop pos).toEuclideanLin (uniformAxialLoad3D isTop cTop cBot) i =
      ∑ k : Fin nF, nodalEquilibriumMatrix3D (isTop k) (pos k) i 1 *
        (if isTop k then cTop else cBot) := by
  simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, nodalEquilibriumGlobal3D_def,
    Matrix.of_apply, uniformAxialLoad3D_def, WithLp.ofLp_toLp]
  rw [sum_fin_three_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : k.1 < nF := k.isLt
  have hm0 : (3 * k.1) % 3 = 0 := by omega
  have hm1 : (3 * k.1 + 1) % 3 = 1 := by omega
  have hm2 : (3 * k.1 + 2) % 3 = 2 := by omega
  have hd1 : (⟨(3 * k.1 + 1) / 3, by omega⟩ : Fin nF) = k := by
    apply Fin.ext; dsimp; omega
  have hc1 : (⟨(3 * k.1 + 1) % 3, by omega⟩ : Fin 3) = 1 := by
    apply Fin.ext; dsimp; omega
  rw [hd1, hc1]
  simp only [hm0, hm1, hm2, ite_true, zero_ne_one, ite_false,
    show (2 : ℕ) ≠ 1 by omega, mul_zero, zero_add, add_zero]

/-- When the top and bottom boundary node sets are nonempty with equal `(x₀, x₂)` centroids, the
uniform axial nodal load `f_F` with top component `-F / nTop` and bottom component `F / nBot`
both satisfies `C f_F = c_F` and lies in `range Cᵀ = (ker C)⊥`. -/
theorem uniformAxialLoad3D_eq_and_mem_range_transpose {nF : ℕ} (isTop : Fin nF → Bool)
    (pos : Fin nF → EuclideanSpace ℝ (Fin 3)) (F : ℝ)
    (htop : (Finset.univ.filter fun k : Fin nF ↦ isTop k = true).Nonempty)
    (hbot : (Finset.univ.filter fun k : Fin nF ↦ isTop k = false).Nonempty)
    (hcent0 :
      (∑ k ∈ Finset.univ.filter fun k : Fin nF ↦ isTop k = true, pos k 0) /
          ((Finset.univ.filter fun k : Fin nF ↦ isTop k = true).card : ℝ) =
        (∑ k ∈ Finset.univ.filter fun k : Fin nF ↦ isTop k = false, pos k 0) /
          ((Finset.univ.filter fun k : Fin nF ↦ isTop k = false).card : ℝ))
    (hcent2 :
      (∑ k ∈ Finset.univ.filter fun k : Fin nF ↦ isTop k = true, pos k 2) /
          ((Finset.univ.filter fun k : Fin nF ↦ isTop k = true).card : ℝ) =
        (∑ k ∈ Finset.univ.filter fun k : Fin nF ↦ isTop k = false, pos k 2) /
          ((Finset.univ.filter fun k : Fin nF ↦ isTop k = false).card : ℝ)) :
    let nTop : ℝ := (Finset.univ.filter fun k : Fin nF ↦ isTop k = true).card
    let nBot : ℝ := (Finset.univ.filter fun k : Fin nF ↦ isTop k = false).card
    let fF := uniformAxialLoad3D isTop (-F / nTop) (F / nBot)
    (nodalEquilibriumGlobal3D isTop pos).toEuclideanLin fF = equilibriumRhs3D F ∧
      fF ∈ LinearMap.range (nodalEquilibriumGlobal3D isTop pos)ᵀ.toEuclideanLin := by
  dsimp only
  set topNodes := Finset.univ.filter fun k : Fin nF ↦ isTop k = true
  set botNodes := Finset.univ.filter fun k : Fin nF ↦ isTop k = false
  have hnTop : (topNodes.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr htop.card_pos.ne'
  have hnBot : (botNodes.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hbot.card_pos.ne'
  refine ⟨?_, uniformAxialLoad3D_mem_range_transpose isTop pos _ _⟩
  ext i
  rw [nodalEquilibriumGlobal3D_uniformAxialLoad3D_apply]
  fin_cases i
  · simp [nodalEquilibriumMatrix3D_def, equilibriumRhs3D_def]
  · have hsum : ∑ k : Fin nF, (-(if isTop k = true then (1 : ℝ) else 0)) *
        (if isTop k = true then -F / (topNodes.card : ℝ) else F / (botNodes.card : ℝ)) =
        ∑ k ∈ topNodes, F / (topNodes.card : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      cases isTop k <;> simp [div_eq_mul_inv]
    simp only [nodalEquilibriumMatrix3D_def, Matrix.of_apply, equilibriumRhs3D_def,
      WithLp.ofLp_toLp]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ F hnTop]
    rfl
  · have hsum : ∑ k : Fin nF, (1 - if isTop k = true then (1 : ℝ) else 0) *
        (if isTop k = true then -F / (topNodes.card : ℝ) else F / (botNodes.card : ℝ)) =
        ∑ k ∈ botNodes, F / (botNodes.card : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      cases isTop k <;> simp
    simp only [nodalEquilibriumMatrix3D_def, Matrix.of_apply, equilibriumRhs3D_def,
      WithLp.ofLp_toLp]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ F hnBot]
    rfl
  · simp [nodalEquilibriumMatrix3D_def, equilibriumRhs3D_def]
  · have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin nF))
      (fun k ↦ isTop k = true)
      (fun k ↦ (-pos k 2) *
        (if isTop k = true then -F / (topNodes.card : ℝ) else F / (botNodes.card : ℝ)))).symm
    have hnot : (Finset.univ.filter fun k : Fin nF ↦ ¬isTop k = true) = botNodes := by
      ext k; simp [botNodes]
    have ht : (∑ k ∈ topNodes, (-pos k 2) *
        (if isTop k = true then -F / (topNodes.card : ℝ) else F / (botNodes.card : ℝ))) =
        F * ((∑ k ∈ topNodes, pos k 2) / (topNodes.card : ℝ)) := by
      calc (∑ k ∈ topNodes, (-pos k 2) *
            (if isTop k = true then -F / (topNodes.card : ℝ) else F / (botNodes.card : ℝ)))
          = ∑ k ∈ topNodes, (F / (topNodes.card : ℝ)) * pos k 2 := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hk' : isTop k = true := (Finset.mem_filter.mp hk).2
              simp only [hk', ite_true]
              ring
        _ = F * ((∑ k ∈ topNodes, pos k 2) / (topNodes.card : ℝ)) := by
              rw [← Finset.mul_sum]; ring
    have hb : (∑ k ∈ botNodes, (-pos k 2) *
        (if isTop k = true then -F / (topNodes.card : ℝ) else F / (botNodes.card : ℝ))) =
        -F * ((∑ k ∈ botNodes, pos k 2) / (botNodes.card : ℝ)) := by
      calc (∑ k ∈ botNodes, (-pos k 2) *
            (if isTop k = true then -F / (topNodes.card : ℝ) else F / (botNodes.card : ℝ)))
          = ∑ k ∈ botNodes, (-F / (botNodes.card : ℝ)) * pos k 2 := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hk' : isTop k = false := (Finset.mem_filter.mp hk).2
              simp only [hk', Bool.false_eq_true, ite_false]
              ring
        _ = -F * ((∑ k ∈ botNodes, pos k 2) / (botNodes.card : ℝ)) := by
              rw [← Finset.mul_sum]; ring
    simp only [nodalEquilibriumMatrix3D_def, Matrix.of_apply, equilibriumRhs3D_def,
      WithLp.ofLp_toLp]
    rw [hpart, hnot, ht, hb, hcent2]
    rw [show (![0, F, F, 0, 0, 0, 0] : Fin 7 → ℝ) ⟨4, by decide⟩ = 0 from rfl]
    ring
  · simp [nodalEquilibriumMatrix3D_def, equilibriumRhs3D_def]
  · have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin nF))
      (fun k ↦ isTop k = true)
      (fun k ↦ pos k 0 *
        (if isTop k = true then -F / (topNodes.card : ℝ) else F / (botNodes.card : ℝ)))).symm
    have hnot : (Finset.univ.filter fun k : Fin nF ↦ ¬isTop k = true) = botNodes := by
      ext k; simp [botNodes]
    have ht : (∑ k ∈ topNodes, pos k 0 *
        (if isTop k = true then -F / (topNodes.card : ℝ) else F / (botNodes.card : ℝ))) =
        -F * ((∑ k ∈ topNodes, pos k 0) / (topNodes.card : ℝ)) := by
      calc (∑ k ∈ topNodes, pos k 0 *
            (if isTop k = true then -F / (topNodes.card : ℝ) else F / (botNodes.card : ℝ)))
          = ∑ k ∈ topNodes, (-F / (topNodes.card : ℝ)) * pos k 0 := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hk' : isTop k = true := (Finset.mem_filter.mp hk).2
              simp only [hk', ite_true]
              ring
        _ = -F * ((∑ k ∈ topNodes, pos k 0) / (topNodes.card : ℝ)) := by
              rw [← Finset.mul_sum]; ring
    have hb : (∑ k ∈ botNodes, pos k 0 *
        (if isTop k = true then -F / (topNodes.card : ℝ) else F / (botNodes.card : ℝ))) =
        F * ((∑ k ∈ botNodes, pos k 0) / (botNodes.card : ℝ)) := by
      calc (∑ k ∈ botNodes, pos k 0 *
            (if isTop k = true then -F / (topNodes.card : ℝ) else F / (botNodes.card : ℝ)))
          = ∑ k ∈ botNodes, (F / (botNodes.card : ℝ)) * pos k 0 := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hk' : isTop k = false := (Finset.mem_filter.mp hk).2
              simp only [hk', Bool.false_eq_true, ite_false]
              ring
        _ = F * ((∑ k ∈ botNodes, pos k 0) / (botNodes.card : ℝ)) := by
              rw [← Finset.mul_sum]; ring
    simp only [nodalEquilibriumMatrix3D_def, Matrix.of_apply, equilibriumRhs3D_def,
      WithLp.ofLp_toLp]
    rw [hpart, hnot, ht, hb, hcent0]
    rw [show (![0, F, F, 0, 0, 0, 0] : Fin 7 → ℝ) ⟨6, by decide⟩ = 0 from rfl]
    ring

/-- Discrete forward linear operator `L = G B K⁻¹ T` mapping prescribed boundary tractions `f`
to grain-averaged strains (Section 3.1, Eq. (10)). -/
noncomputable def discreteForwardOp {nG nE nN nF : ℕ} (G : Matrix (Fin nG) (Fin nE) ℝ)
    (B : Matrix (Fin nE) (Fin nN) ℝ) (K : Matrix (Fin nN) (Fin nN) ℝ)
    (T : Matrix (Fin nN) (Fin nF) ℝ) : Matrix (Fin nG) (Fin nF) ℝ :=
  G * B * K⁻¹ * T

theorem discreteForwardOp_def {nG nE nN nF : ℕ} (G : Matrix (Fin nG) (Fin nE) ℝ)
    (B : Matrix (Fin nE) (Fin nN) ℝ) (K : Matrix (Fin nN) (Fin nN) ℝ)
    (T : Matrix (Fin nN) (Fin nF) ℝ) :
    discreteForwardOp G B K T = G * B * K⁻¹ * T := by rfl

end DiscreteAssembly

/-! ### 3. Discrete Zero-or-Infinite Solutions and QR Null-Space Projector -/

section DiscreteNullSpace

/-- When the number of boundary load degrees of freedom `nF` strictly exceeds the sum `nG + m`
of strain and equilibrium constraint rows, the discrete linear inverse problem `C f = c_F` and
`L f = E` has either zero or infinitely many solutions (Section 3.1). -/
theorem discrete_zero_or_infinite_solutions {nG m nF : ℕ}
    (L : Matrix (Fin nG) (Fin nF) ℝ) (C : Matrix (Fin m) (Fin nF) ℝ)
    (cF : EuclideanSpace ℝ (Fin m)) (E : EuclideanSpace ℝ (Fin nG))
    (hdim : nG + m < nF) :
    let solSet := {f : EuclideanSpace ℝ (Fin nF) |
      C.toEuclideanLin f = cF ∧ L.toEuclideanLin f = E}
    solSet = ∅ ∨ solSet.Infinite := by
  intro solSet
  by_cases hempty : solSet = ∅
  · exact Or.inl hempty
  · right
    obtain ⟨f₀, hf₀⟩ := Set.nonempty_iff_ne_empty.mpr hempty
    let Φ : EuclideanSpace ℝ (Fin nF) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin nG) :=
      C.toEuclideanLin.prod L.toEuclideanLin
    have hrk := LinearMap.finrank_range_add_finrank_ker Φ
    have hrange_le : Module.finrank ℝ (LinearMap.range Φ) ≤ m + nG :=
      (Submodule.finrank_le _).trans_eq (by simp [Module.finrank_prod, finrank_euclideanSpace])
    rw [finrank_euclideanSpace, Fintype.card_fin] at hrk
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Φ) := by omega
    have hker_ne_bot : LinearMap.ker Φ ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
    have hv_ker : C.toEuclideanLin v = 0 ∧ L.toEuclideanLin v = 0 := by
      simpa [Φ, LinearMap.mem_ker, Prod.mk_eq_zero] using hv_mem
    let line : ℝ → EuclideanSpace ℝ (Fin nF) := fun t ↦ f₀ + t • v
    have hinj : Function.Injective line := fun t₁ t₂ h ↦
      smul_left_injective ℝ hv_ne (add_left_cancel (a := f₀) h)
    have hsub : Set.range line ⊆ solSet := by
      rintro _ ⟨t, rfl⟩
      exact ⟨by simp [line, map_add, map_smul, hf₀.1, hv_ker.1],
        by simp [line, map_add, map_smul, hf₀.2, hv_ker.2]⟩
    exact (Set.infinite_range_of_injective hinj).mono hsub

/-- Orthogonal projector `P = I - Q Qᵀ` onto `ker C` constructed from an orthonormal basis `Q`
of `(ker C)⊥ = range Cᵀ` (Appendix A, line 506). -/
def qrNullSpaceProjector {p r : ℕ} (Q : Matrix (Fin p) (Fin r) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  1 - Q * Qᵀ

theorem qrNullSpaceProjector_def {p r : ℕ} (Q : Matrix (Fin p) (Fin r) ℝ) :
    qrNullSpaceProjector Q = 1 - Q * Qᵀ := by rfl

/-- `qrNullSpaceProjector Q` is symmetric for any matrix `Q`. -/
theorem isSymm_qrNullSpaceProjector {p r : ℕ} (Q : Matrix (Fin p) (Fin r) ℝ) :
    (qrNullSpaceProjector Q).IsSymm := by
  ext i j; simp [qrNullSpaceProjector_def, Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm]

/-- `qrNullSpaceProjector Q` is idempotent whenever `Qᵀ Q = I`. -/
theorem qrNullSpaceProjector_mul_self {p r : ℕ} {Q : Matrix (Fin p) (Fin r) ℝ}
    (hQ : Qᵀ * Q = 1) :
    qrNullSpaceProjector Q * qrNullSpaceProjector Q = qrNullSpaceProjector Q := by
  have hassoc : (Q * Qᵀ) * (Q * Qᵀ) = (Q * (Qᵀ * Q)) * Qᵀ := by simp only [Matrix.mul_assoc]
  rw [qrNullSpaceProjector_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    hassoc, hQ, Matrix.mul_one Q]
  abel

/-- When `Qᵀ Q = I` and `range Q = range Cᵀ`, the range of `P = I - Q Qᵀ` equals `ker C`. -/
theorem range_qrNullSpaceProjector_eq_ker {m p r : ℕ}
    {C : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin p) (Fin r) ℝ}
    (hQ : Qᵀ * Q = 1)
    (hrange : LinearMap.range Q.toEuclideanLin = LinearMap.range Cᵀ.toEuclideanLin) :
    LinearMap.range (qrNullSpaceProjector Q).toEuclideanLin = LinearMap.ker C.toEuclideanLin := by
  let P := qrNullSpaceProjector Q
  have hP_symm : P.IsSymm := isSymm_qrNullSpaceProjector Q
  have hPt : Pᵀ = P.conjTranspose := (Matrix.conjTranspose_eq_transpose_of_trivial P).symm
  have hCt : Cᵀ = C.conjTranspose := (Matrix.conjTranspose_eq_transpose_of_trivial C).symm
  have hQt : Qᵀ = Q.conjTranspose := (Matrix.conjTranspose_eq_transpose_of_trivial Q).symm
  have hPQ : P * Q = 0 := by
    dsimp [P]
    rw [qrNullSpaceProjector_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hQ,
      Matrix.mul_one, sub_self]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
    set y := C.toEuclideanLin (P.toEuclideanLin x)
    obtain ⟨z, hz⟩ : Cᵀ.toEuclideanLin y ∈ LinearMap.range Q.toEuclideanLin := by
      rw [hrange]; exact ⟨y, rfl⟩
    have hP_CTy : P.toEuclideanLin (Cᵀ.toEuclideanLin y) = 0 := by
      rw [← hz, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hPQ, map_zero,
        LinearMap.zero_apply]
    calc ⟪y, y⟫_ℝ
        = ⟪C.toEuclideanLin (P.toEuclideanLin x), y⟫_ℝ := rfl
      _ = ⟪P.toEuclideanLin x, Cᵀ.toEuclideanLin y⟫_ℝ := by
          rw [hCt, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      _ = ⟪x, Pᵀ.toEuclideanLin (Cᵀ.toEuclideanLin y)⟫_ℝ := by
          rw [hPt, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      _ = ⟪x, P.toEuclideanLin (Cᵀ.toEuclideanLin y)⟫_ℝ := by rw [hP_symm.eq]
      _ = 0 := by rw [hP_CTy, inner_zero_right]
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    have hQTx : Qᵀ.toEuclideanLin x = 0 := by
      refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
      set z := Qᵀ.toEuclideanLin x
      obtain ⟨w, hw⟩ : Q.toEuclideanLin z ∈ LinearMap.range Cᵀ.toEuclideanLin := by
        rw [← hrange]; exact ⟨z, rfl⟩
      calc ⟪z, z⟫_ℝ
          = ⟪Qᵀ.toEuclideanLin x, z⟫_ℝ := rfl
        _ = ⟪x, Q.toEuclideanLin z⟫_ℝ := by
            rw [hQt, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
        _ = ⟪x, Cᵀ.toEuclideanLin w⟫_ℝ := by rw [hw]
        _ = ⟪C.toEuclideanLin x, w⟫_ℝ := by
            rw [hCt, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
        _ = 0 := by rw [hx, inner_zero_left]
    refine ⟨x, ?_⟩
    have hsplit : P.toEuclideanLin x = x - Q.toEuclideanLin (Qᵀ.toEuclideanLin x) := by
      simp only [P, qrNullSpaceProjector_def, map_sub, LinearMap.sub_apply, toEuclideanLin,
        toLpLin_one, LinearMap.id_apply, ← LinearMap.comp_apply, ← toLpLin_mul_same]
    rw [hsplit, hQTx, map_zero, sub_zero]

private lemma pythagorean_orth_projector {nF : ℕ} {P : Matrix (Fin nF) (Fin nF) ℝ}
    (hP_symm : P.IsSymm) (hP_idem : P * P = P) (f : EuclideanSpace ℝ (Fin nF)) :
    ‖P.toEuclideanLin f‖ ^ 2 + ‖(1 - P).toEuclideanLin f‖ ^ 2 = ‖f‖ ^ 2 := by
  have hPt : Pᵀ = P.conjTranspose := (Matrix.conjTranspose_eq_transpose_of_trivial P).symm
  have hprod : Pᵀ * (1 - P) = 0 := by
    rw [hP_symm.eq, Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self]
  have horth : ⟪P.toEuclideanLin f, (1 - P).toEuclideanLin f⟫_ℝ = 0 := by
    calc ⟪P.toEuclideanLin f, (1 - P).toEuclideanLin f⟫_ℝ
        = ⟪f, (Pᵀ * (1 - P)).toEuclideanLin f⟫_ℝ := by
          rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
            ← hPt, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]
      _ = 0 := by rw [hprod, map_zero, LinearMap.zero_apply, inner_zero_right]
  have hsum : P.toEuclideanLin f + (1 - P).toEuclideanLin f = f := by
    simp only [toEuclideanLin, ← LinearMap.add_apply, ← map_add, add_sub_cancel, toLpLin_one,
      LinearMap.id_apply]
  have hnorm : ‖P.toEuclideanLin f + (1 - P).toEuclideanLin f‖ ^ 2 =
      ‖P.toEuclideanLin f‖ ^ 2 + ‖(1 - P).toEuclideanLin f‖ ^ 2 := by
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  rw [← hnorm, hsum]

/-- Pythagorean norm decomposition `‖P f‖² + ‖(I - P) f‖² = ‖f‖²` for `P = I - Q Qᵀ` when
`Qᵀ Q = I`. -/
theorem pythagorean_qrNullSpaceProjector {p r : ℕ} {Q : Matrix (Fin p) (Fin r) ℝ}
    (hQ : Qᵀ * Q = 1) (f : EuclideanSpace ℝ (Fin p)) :
    ‖(qrNullSpaceProjector Q).toEuclideanLin f‖ ^ 2 +
        ‖(1 - qrNullSpaceProjector Q).toEuclideanLin f‖ ^ 2 =
      ‖f‖ ^ 2 :=
  pythagorean_orth_projector (isSymm_qrNullSpaceProjector Q)
    (qrNullSpaceProjector_mul_self hQ) f

end DiscreteNullSpace

/-! ### 4. Best-Approximate Discrete Tikhonov Reconstruction -/

section BestApproximateReconstruction

/-- Constrained Tikhonov objective `‖L f - E‖₂² + (λ² / F²) ‖f‖₂²` on `{f | C f = c_F}`
(Section 3.1, Eq. (11)). -/
noncomputable def constrainedTikhonovObj {nG nF : ℕ}
    (L : Matrix (Fin nG) (Fin nF) ℝ) (E : EuclideanSpace ℝ (Fin nG))
    (lam F : ℝ) (f : EuclideanSpace ℝ (Fin nF)) : ℝ :=
  ‖L.toEuclideanLin f - E‖ ^ 2 + (lam ^ 2 / F ^ 2) * ‖f‖ ^ 2

theorem constrainedTikhonovObj_def {nG nF : ℕ}
    (L : Matrix (Fin nG) (Fin nF) ℝ) (E : EuclideanSpace ℝ (Fin nG))
    (lam F : ℝ) (f : EuclideanSpace ℝ (Fin nF)) :
    constrainedTikhonovObj L E lam F f =
      ‖L.toEuclideanLin f - E‖ ^ 2 + (lam ^ 2 / F ^ 2) * ‖f‖ ^ 2 := by rfl

/-- Unconstrained projected Tikhonov objective `‖L (P f + f_F) - E‖₂² + (λ² / F²) ‖f‖₂²`
(Section 3.1, Eq. (12)). -/
noncomputable def unconstrainedProjectedTikhonovObj {nG nF : ℕ}
    (L : Matrix (Fin nG) (Fin nF) ℝ) (P : Matrix (Fin nF) (Fin nF) ℝ)
    (fF : EuclideanSpace ℝ (Fin nF)) (E : EuclideanSpace ℝ (Fin nG))
    (lam F : ℝ) (f : EuclideanSpace ℝ (Fin nF)) : ℝ :=
  ‖L.toEuclideanLin (P.toEuclideanLin f + fF) - E‖ ^ 2 + (lam ^ 2 / F ^ 2) * ‖f‖ ^ 2

theorem unconstrainedProjectedTikhonovObj_def {nG nF : ℕ}
    (L : Matrix (Fin nG) (Fin nF) ℝ) (P : Matrix (Fin nF) (Fin nF) ℝ)
    (fF : EuclideanSpace ℝ (Fin nF)) (E : EuclideanSpace ℝ (Fin nG))
    (lam F : ℝ) (f : EuclideanSpace ℝ (Fin nF)) :
    unconstrainedProjectedTikhonovObj L P fF E lam F f =
      ‖L.toEuclideanLin (P.toEuclideanLin f + fF) - E‖ ^ 2 + (lam ^ 2 / F ^ 2) * ‖f‖ ^ 2 := by rfl

private lemma unconstrainedProjectedTikhonovObj_eq_tikhonovObjective {nG nF : ℕ}
    (L : Matrix (Fin nG) (Fin nF) ℝ) (P : Matrix (Fin nF) (Fin nF) ℝ)
    (fF : EuclideanSpace ℝ (Fin nF)) (E : EuclideanSpace ℝ (Fin nG))
    (lam F : ℝ) (f : EuclideanSpace ℝ (Fin nF)) :
    unconstrainedProjectedTikhonovObj L P fF E lam F f =
      (L * P).tikhonovObjective (E - L.toEuclideanLin fF) (lam ^ 2 / F ^ 2) f := by
  rw [unconstrainedProjectedTikhonovObj_def, Matrix.tikhonovObjective_def]
  have hres : L.toEuclideanLin (P.toEuclideanLin f + fF) - E =
      (L * P).toEuclideanLin f - (E - L.toEuclideanLin fF) := by
    simp only [map_add, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]; abel
  rw [hres]

/-- Any global minimizer `f*` of the unconstrained projected Tikhonov objective (Eq. (12))
for `0 < λ` and `F ≠ 0` lies in `range P = ker C`, i.e., `P f* = f*` and `C f* = 0`. -/
theorem minimizer_unconstrainedProjected_mem_ker {nG m nF : ℕ}
    {L : Matrix (Fin nG) (Fin nF) ℝ} {C : Matrix (Fin m) (Fin nF) ℝ}
    {P : Matrix (Fin nF) (Fin nF) ℝ} {fF : EuclideanSpace ℝ (Fin nF)}
    {E : EuclideanSpace ℝ (Fin nG)} {lam F : ℝ}
    (hlam : 0 < lam) (hF : F ≠ 0)
    (hP_symm : P.IsSymm) (hP_idem : P * P = P)
    (hP_range : LinearMap.range P.toEuclideanLin = LinearMap.ker C.toEuclideanLin)
    {fStar : EuclideanSpace ℝ (Fin nF)}
    (hmin : ∀ f : EuclideanSpace ℝ (Fin nF),
      unconstrainedProjectedTikhonovObj L P fF E lam F fStar ≤
        unconstrainedProjectedTikhonovObj L P fF E lam F f) :
    P.toEuclideanLin fStar = fStar ∧ C.toEuclideanLin fStar = 0 := by
  have hmu : 0 < lam ^ 2 / F ^ 2 := div_pos (sq_pos_of_pos hlam) (sq_pos_of_ne_zero hF)
  have hle := hmin (P.toEuclideanLin fStar)
  have hPP : P.toEuclideanLin (P.toEuclideanLin fStar) = P.toEuclideanLin fStar := by
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hP_idem]
  simp only [unconstrainedProjectedTikhonovObj_def, hPP] at hle
  have hpyth := pythagorean_orth_projector hP_symm hP_idem fStar
  have hperp_sq : ‖(1 - P).toEuclideanLin fStar‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖(1 - P).toEuclideanLin fStar‖]
  have hperp : (1 - P).toEuclideanLin fStar = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hperp_sq)
  have hPf : P.toEuclideanLin fStar = fStar := by
    have hsub : fStar - P.toEuclideanLin fStar = 0 := by
      simpa only [toEuclideanLin, map_sub, LinearMap.sub_apply, toLpLin_one,
        LinearMap.id_apply] using hperp
    exact (sub_eq_zero.mp hsub).symm
  exact ⟨hPf, LinearMap.mem_ker.mp (hP_range ▸ ⟨fStar, hPf⟩)⟩

private lemma constrained_obj_add_orth {nG m nF : ℕ}
    {L : Matrix (Fin nG) (Fin nF) ℝ} {C : Matrix (Fin m) (Fin nF) ℝ}
    {P : Matrix (Fin nF) (Fin nF) ℝ} {fF : EuclideanSpace ℝ (Fin nF)}
    {E : EuclideanSpace ℝ (Fin nG)} (lam F : ℝ)
    (hP_idem : P * P = P)
    (hP_range : LinearMap.range P.toEuclideanLin = LinearMap.ker C.toEuclideanLin)
    (hfF_orth : fF ∈ LinearMap.range Cᵀ.toEuclideanLin)
    (h : EuclideanSpace ℝ (Fin nF)) :
    constrainedTikhonovObj L E lam F (P.toEuclideanLin h + fF) =
      unconstrainedProjectedTikhonovObj L P fF E lam F (P.toEuclideanLin h) +
        (lam ^ 2 / F ^ 2) * ‖fF‖ ^ 2 := by
  obtain ⟨w, hw⟩ := hfF_orth
  have hCt : Cᵀ = C.conjTranspose := (Matrix.conjTranspose_eq_transpose_of_trivial C).symm
  have hCh : C.toEuclideanLin (P.toEuclideanLin h) = 0 :=
    LinearMap.mem_ker.mp (hP_range ▸ ⟨h, rfl⟩)
  have hPP : P.toEuclideanLin (P.toEuclideanLin h) = P.toEuclideanLin h := by
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hP_idem]
  have horth : ⟪P.toEuclideanLin h, fF⟫_ℝ = 0 := by
    calc ⟪P.toEuclideanLin h, fF⟫_ℝ
        = ⟪P.toEuclideanLin h, Cᵀ.toEuclideanLin w⟫_ℝ := by rw [hw]
      _ = ⟪C.toEuclideanLin (P.toEuclideanLin h), w⟫_ℝ := by
          rw [hCt, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      _ = 0 := by rw [hCh, inner_zero_left]
  rw [constrainedTikhonovObj_def, unconstrainedProjectedTikhonovObj_def, hPP, norm_add_sq_real,
    horth, mul_zero, add_zero]
  ring

/-- Exact equivalence between unconstrained minimizers of Eq. (12) and `C g = c_F` constrained
minimizers of Eq. (11) when `P` is the orthogonal projector onto `ker C` (`P.IsSymm`,
`P * P = P`, `range P = ker C`, as in Appendix A line 506 `P = I - Q Qᵀ`) and `f_F ∈ range Cᵀ`
satisfies `C f_F = c_F` (Erratum 5: omitted in `hedm_strain_recovery.tex:166-172`, see
`erratum_tikhonov_equivalence_counterexample`). -/
theorem constrained_iff_unconstrainedProjected_minimizer {nG m nF : ℕ}
    {L : Matrix (Fin nG) (Fin nF) ℝ} {C : Matrix (Fin m) (Fin nF) ℝ}
    {P : Matrix (Fin nF) (Fin nF) ℝ} {fF : EuclideanSpace ℝ (Fin nF)}
    {cF : EuclideanSpace ℝ (Fin m)} {E : EuclideanSpace ℝ (Fin nG)} {lam F : ℝ}
    (hlam : 0 < lam) (hF : F ≠ 0)
    (hP_symm : P.IsSymm) (hP_idem : P * P = P)
    (hP_range : LinearMap.range P.toEuclideanLin = LinearMap.ker C.toEuclideanLin)
    (hfF_orth : fF ∈ LinearMap.range Cᵀ.toEuclideanLin)
    (hfF_eq : C.toEuclideanLin fF = cF)
    (fStar : EuclideanSpace ℝ (Fin nF)) :
    (∀ f : EuclideanSpace ℝ (Fin nF),
      unconstrainedProjectedTikhonovObj L P fF E lam F fStar ≤
        unconstrainedProjectedTikhonovObj L P fF E lam F f) ↔
      (P.toEuclideanLin fStar = fStar ∧
        ∀ g : EuclideanSpace ℝ (Fin nF), C.toEuclideanLin g = cF →
          constrainedTikhonovObj L E lam F (P.toEuclideanLin fStar + fF) ≤
            constrainedTikhonovObj L E lam F g) := by
  have hmu : 0 < lam ^ 2 / F ^ 2 := div_pos (sq_pos_of_pos hlam) (sq_pos_of_ne_zero hF)
  have hPP : ∀ h : EuclideanSpace ℝ (Fin nF),
      P.toEuclideanLin (P.toEuclideanLin h) = P.toEuclideanLin h := fun h ↦ by
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hP_idem]
  refine ⟨fun hmin ↦ ?_, fun ⟨hPfStar, hcon⟩ f ↦ ?_⟩
  · have hPfStar :=
      (minimizer_unconstrainedProjected_mem_ker hlam hF hP_symm hP_idem hP_range hmin).1
    refine ⟨hPfStar, fun g hg ↦ ?_⟩
    have hdiff_ker : g - fF ∈ LinearMap.ker C.toEuclideanLin := by
      rw [LinearMap.mem_ker, map_sub, hg, hfF_eq, sub_self]
    obtain ⟨h, hh⟩ : g - fF ∈ LinearMap.range P.toEuclideanLin := hP_range ▸ hdiff_ker
    have hPh : P.toEuclideanLin (g - fF) = g - fF := by rw [← hh, hPP]
    have hg_decomp : g = P.toEuclideanLin (g - fF) + fF := by rw [hPh, sub_add_cancel]
    rw [constrained_obj_add_orth lam F hP_idem hP_range hfF_orth fStar, hPfStar]
    conv_rhs => rw [hg_decomp]
    rw [constrained_obj_add_orth lam F hP_idem hP_range hfF_orth (g - fF), hPh]
    linarith [hmin (g - fF)]
  · have hfeas : C.toEuclideanLin (P.toEuclideanLin f + fF) = cF := by
      have hCf : C.toEuclideanLin (P.toEuclideanLin f) = 0 :=
        LinearMap.mem_ker.mp (hP_range ▸ ⟨f, rfl⟩)
      rw [map_add, hCf, hfF_eq, zero_add]
    have hle1 := hcon (P.toEuclideanLin f + fF) hfeas
    rw [constrained_obj_add_orth lam F hP_idem hP_range hfF_orth fStar, hPfStar,
      constrained_obj_add_orth lam F hP_idem hP_range hfF_orth f] at hle1
    have hpyth := pythagorean_orth_projector hP_symm hP_idem f
    have hnorm_le : ‖P.toEuclideanLin f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      nlinarith [sq_nonneg ‖(1 - P).toEuclideanLin f‖]
    have hle2 : unconstrainedProjectedTikhonovObj L P fF E lam F (P.toEuclideanLin f) ≤
        unconstrainedProjectedTikhonovObj L P fF E lam F f := by
      simp only [unconstrainedProjectedTikhonovObj_def, hPP f]; nlinarith
    linarith

/-- Standalone existence and uniqueness of the global minimizer of the unconstrained projected
Tikhonov objective (Eq. (12)) for any `L`, `P`, `fF`, `E`, `0 < λ`, and `F ≠ 0`. -/
theorem existsUnique_unconstrainedProjectedTikhonov {nG nF : ℕ}
    (L : Matrix (Fin nG) (Fin nF) ℝ) (P : Matrix (Fin nF) (Fin nF) ℝ)
    (fF : EuclideanSpace ℝ (Fin nF)) (E : EuclideanSpace ℝ (Fin nG)) {lam F : ℝ}
    (hlam : 0 < lam) (hF : F ≠ 0) :
    ∃! fStar : EuclideanSpace ℝ (Fin nF),
      ∀ f : EuclideanSpace ℝ (Fin nF),
        unconstrainedProjectedTikhonovObj L P fF E lam F fStar ≤
          unconstrainedProjectedTikhonovObj L P fF E lam F f := by
  have hmu : 0 < lam ^ 2 / F ^ 2 := div_pos (sq_pos_of_pos hlam) (sq_pos_of_ne_zero hF)
  let A := L * P
  let b := E - L.toEuclideanLin fF
  let fStar := (A.tikhonovMatrix (lam ^ 2 / F ^ 2)).toEuclideanLin b
  have hleast := Matrix.isLeast_tikhonovObjective A b hmu
  have huncon_min : ∀ f : EuclideanSpace ℝ (Fin nF),
      unconstrainedProjectedTikhonovObj L P fF E lam F fStar ≤
        unconstrainedProjectedTikhonovObj L P fF E lam F f := fun f ↦ by
    rw [unconstrainedProjectedTikhonovObj_eq_tikhonovObjective,
      unconstrainedProjectedTikhonovObj_eq_tikhonovObjective]
    exact hleast.2 ⟨f, rfl⟩
  refine ⟨fStar, huncon_min, fun f₁ hf₁ ↦ ?_⟩
  have heq : A.tikhonovObjective b (lam ^ 2 / F ^ 2) f₁ =
      A.tikhonovObjective b (lam ^ 2 / F ^ 2) fStar := by
    have h1 := hf₁ fStar
    have h2 := huncon_min f₁
    rw [unconstrainedProjectedTikhonovObj_eq_tikhonovObjective,
      unconstrainedProjectedTikhonovObj_eq_tikhonovObjective] at h1 h2
    exact le_antisymm h1 h2
  exact (Matrix.tikhonovObjective_eq_iff A b hmu f₁).mp heq

open scoped ComplexOrder in
/-- Standalone existence and uniqueness of the constrained Tikhonov minimizer (Eq. (11)) over
`{g | C g = c_F}` for `0 < λ` and `F ≠ 0`, assuming only feasibility `∃ f₀, C f₀ = c_F`. -/
theorem existsUnique_constrainedTikhonov {nG m nF : ℕ}
    (L : Matrix (Fin nG) (Fin nF) ℝ) (C : Matrix (Fin m) (Fin nF) ℝ)
    (cF : EuclideanSpace ℝ (Fin m)) (E : EuclideanSpace ℝ (Fin nG)) {lam F : ℝ}
    (hlam : 0 < lam) (hF : F ≠ 0)
    (hfeas : ∃ f₀ : EuclideanSpace ℝ (Fin nF), C.toEuclideanLin f₀ = cF) :
    ∃! gStar : EuclideanSpace ℝ (Fin nF),
      C.toEuclideanLin gStar = cF ∧
        ∀ g : EuclideanSpace ℝ (Fin nF), C.toEuclideanLin g = cF →
          constrainedTikhonovObj L E lam F gStar ≤ constrainedTikhonovObj L E lam F g := by
  let P : Matrix (Fin nF) (Fin nF) ℝ := 1 - C.pinv * C
  let fF : EuclideanSpace ℝ (Fin nF) := C.pinv.toEuclideanLin cF
  obtain ⟨h1, h2, _, h4⟩ := Matrix.isMoorePenroseInverse_pinv C
  have hP_symm : P.IsSymm := by
    rw [Matrix.IsSymm, transpose_sub, transpose_one,
      ← Matrix.conjTranspose_eq_transpose_of_trivial (C.pinv * C), h4.eq]
  have hP_idem : P * P = P := by
    have hmul : (C.pinv * C) * (C.pinv * C) = C.pinv * C := by
      calc (C.pinv * C) * (C.pinv * C) = (C.pinv * C * C.pinv) * C := by
            simp only [Matrix.mul_assoc]
        _ = C.pinv * C := by rw [h2]
    calc P * P = (1 - C.pinv * C) * (1 - C.pinv * C) := rfl
      _ = 1 - C.pinv * C - C.pinv * C + (C.pinv * C) * (C.pinv * C) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
      _ = P := by rw [hmul]; dsimp [P]; abel
  have hP_range : LinearMap.range P.toEuclideanLin = LinearMap.ker C.toEuclideanLin := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      have hCP : C * P = 0 := by
        calc C * P = C * (1 - C.pinv * C) := rfl
          _ = C - C * C.pinv * C := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
          _ = 0 := by rw [h1, sub_self]
      rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hCP, map_zero,
        LinearMap.zero_apply]
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      refine ⟨x, ?_⟩
      dsimp only [P]
      rw [map_sub, LinearMap.sub_apply, toEuclideanLin, toLpLin_one, LinearMap.id_apply,
        toLpLin_mul_same, LinearMap.comp_apply]
      have hCx : (toLpLin 2 2 C) x = 0 := hx
      rw [hCx, map_zero, sub_zero]
  have hfF_orth : fF ∈ LinearMap.range Cᵀ.toEuclideanLin := by
    have hpinv_fac : C.pinv = Cᵀ * (C.pinvᵀ * C.pinv) := by
      have hCt : Cᵀ = C.conjTranspose := (Matrix.conjTranspose_eq_transpose_of_trivial C).symm
      have hpt : C.pinvᵀ = C.pinv.conjTranspose :=
        (Matrix.conjTranspose_eq_transpose_of_trivial C.pinv).symm
      calc C.pinv = (C.pinv * C) * C.pinv := h2.symm
        _ = (C.pinv * C)ᴴ * C.pinv := by rw [h4.eq]
        _ = Cᴴ * C.pinvᴴ * C.pinv := by rw [Matrix.conjTranspose_mul]
        _ = Cᵀ * (C.pinvᵀ * C.pinv) := by rw [← hCt, ← hpt, Matrix.mul_assoc]
    refine ⟨(C.pinvᵀ * C.pinv).toEuclideanLin cF, ?_⟩
    rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, ← hpinv_fac]
  have hfF_eq : C.toEuclideanLin fF = cF := by
    obtain ⟨f₀, hf₀⟩ := hfeas
    calc C.toEuclideanLin fF = (C * C.pinv).toEuclideanLin (C.toEuclideanLin f₀) := by
          simp only [fF, hf₀, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]
      _ = (C * C.pinv * C).toEuclideanLin f₀ := by
          simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]
      _ = cF := by rw [h1, hf₀]
  obtain ⟨fStar, huncon_min, huncon_uniq⟩ :=
    existsUnique_unconstrainedProjectedTikhonov L P fF E hlam hF
  obtain ⟨hPfStar, hcon_min⟩ :=
    (constrained_iff_unconstrainedProjected_minimizer hlam hF hP_symm hP_idem hP_range hfF_orth
      hfF_eq fStar).mp huncon_min
  let gStar := P.toEuclideanLin fStar + fF
  have hgStar_feas : C.toEuclideanLin gStar = cF := by
    have hCf : C.toEuclideanLin (P.toEuclideanLin fStar) = 0 :=
      LinearMap.mem_ker.mp (hP_range ▸ ⟨fStar, rfl⟩)
    simp only [gStar, map_add, hCf, hfF_eq, zero_add]
  refine ⟨gStar, ⟨hgStar_feas, hcon_min⟩, ?_⟩
  rintro g₁ ⟨hg₁_feas, hg₁_min⟩
  have hdiff_ker : g₁ - fF ∈ LinearMap.ker C.toEuclideanLin := by
    rw [LinearMap.mem_ker, map_sub, hg₁_feas, hfF_eq, sub_self]
  obtain ⟨h, hh⟩ : g₁ - fF ∈ LinearMap.range P.toEuclideanLin := hP_range ▸ hdiff_ker
  have hPh : P.toEuclideanLin (g₁ - fF) = g₁ - fF := by
    rw [← hh]; simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hP_idem]
  have hg₁_eq : P.toEuclideanLin (g₁ - fF) + fF = g₁ := by rw [hPh, sub_add_cancel]
  have hh_eq : g₁ - fF = fStar := huncon_uniq (g₁ - fF)
    ((constrained_iff_unconstrainedProjected_minimizer hlam hF hP_symm hP_idem hP_range hfF_orth
      hfF_eq (g₁ - fF)).mpr ⟨hPh, by simpa only [hg₁_eq] using hg₁_min⟩)
  calc g₁ = (g₁ - fF) + fF := (sub_add_cancel g₁ fF).symm
    _ = P.toEuclideanLin fStar + fF := by rw [hh_eq, hPfStar]

/-- Existence, uniqueness, and exact correspondence `gStar = P fStar + f_F` between the
unconstrained projected Tikhonov problem (Eq. (12)) and the `C g = c_F` constrained problem
(Eq. (11)) for `0 < λ` and `F ≠ 0` when `P` is the orthogonal projector onto `ker C` and
`f_F ∈ range Cᵀ` satisfies `C f_F = c_F` (see Erratum 5 and
`existsUnique_unconstrainedProjectedTikhonov` / `existsUnique_constrainedTikhonov` for standalone
uniqueness). -/
theorem existsUnique_bestApproximateReconstruction {nG m nF : ℕ}
    (L : Matrix (Fin nG) (Fin nF) ℝ) (C : Matrix (Fin m) (Fin nF) ℝ)
    (P : Matrix (Fin nF) (Fin nF) ℝ) (fF : EuclideanSpace ℝ (Fin nF))
    (cF : EuclideanSpace ℝ (Fin m)) (E : EuclideanSpace ℝ (Fin nG)) {lam F : ℝ}
    (hlam : 0 < lam) (hF : F ≠ 0)
    (hP_symm : P.IsSymm) (hP_idem : P * P = P)
    (hP_range : LinearMap.range P.toEuclideanLin = LinearMap.ker C.toEuclideanLin)
    (hfF_orth : fF ∈ LinearMap.range Cᵀ.toEuclideanLin)
    (hfF_eq : C.toEuclideanLin fF = cF) :
    (∃! fStar : EuclideanSpace ℝ (Fin nF),
      ∀ f : EuclideanSpace ℝ (Fin nF),
        unconstrainedProjectedTikhonovObj L P fF E lam F fStar ≤
          unconstrainedProjectedTikhonovObj L P fF E lam F f) ∧
    (∃! gStar : EuclideanSpace ℝ (Fin nF),
      C.toEuclideanLin gStar = cF ∧
        ∀ g : EuclideanSpace ℝ (Fin nF), C.toEuclideanLin g = cF →
          constrainedTikhonovObj L E lam F gStar ≤ constrainedTikhonovObj L E lam F g) ∧
    (∀ fStar gStar : EuclideanSpace ℝ (Fin nF),
      (∀ f : EuclideanSpace ℝ (Fin nF),
        unconstrainedProjectedTikhonovObj L P fF E lam F fStar ≤
          unconstrainedProjectedTikhonovObj L P fF E lam F f) →
      (C.toEuclideanLin gStar = cF ∧
        ∀ g : EuclideanSpace ℝ (Fin nF), C.toEuclideanLin g = cF →
          constrainedTikhonovObj L E lam F gStar ≤ constrainedTikhonovObj L E lam F g) →
      gStar = P.toEuclideanLin fStar + fF) := by
  have huncon := existsUnique_unconstrainedProjectedTikhonov L P fF E hlam hF
  have hcon := existsUnique_constrainedTikhonov L C cF E hlam hF ⟨fF, hfF_eq⟩
  refine ⟨huncon, hcon, fun fStar gStar hfStar hgStar ↦ ?_⟩
  obtain ⟨_, hcon_min⟩ :=
    (constrained_iff_unconstrainedProjected_minimizer hlam hF hP_symm hP_idem hP_range hfF_orth
      hfF_eq fStar).mp hfStar
  have hfeas : C.toEuclideanLin (P.toEuclideanLin fStar + fF) = cF := by
    have hCf : C.toEuclideanLin (P.toEuclideanLin fStar) = 0 :=
      LinearMap.mem_ker.mp (hP_range ▸ ⟨fStar, rfl⟩)
    rw [map_add, hCf, hfF_eq, zero_add]
  obtain ⟨g₀, _, hg₀_uniq⟩ := hcon
  exact (hg₀_uniq gStar hgStar).trans
    (hg₀_uniq (P.toEuclideanLin fStar + fF) ⟨hfeas, hcon_min⟩).symm

/-- **Erratum 5 witness (Eq. (11) vs. Eq. (12) omitted orthogonality hypotheses)**:
(a) Even for the orthogonal QR projector `P = qrNullSpaceProjector Q` onto `ker C`, choosing a
feasible load `fF` with `C fF = cF` and `fF ∉ range Cᵀ` breaks the equivalence: `f* = 0` minimizes
Eq. (12), yet `P f* + fF` has strictly larger Eq. (11) objective than `(0, 1)`.
(b) Even when `fF = 0 ∈ range Cᵀ` (`C fF = cF`), an oblique projection `P` onto `ker C`
(`P * P = P`, `range P = ker C`, `¬P.IsSymm`) breaks the equivalence: the Eq. (12) minimizer
`f* = (1/11, 3/11)` fails `P f* = f*`, and `P f* + fF` is strictly suboptimal for Eq. (11). -/
theorem erratum_tikhonov_equivalence_counterexample :
    (let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
     let Q : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
     let P := qrNullSpaceProjector Q
     let L : Matrix (Fin 1) (Fin 2) ℝ := 0
     let E : EuclideanSpace ℝ (Fin 1) := 0
     let cF : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
     let fF : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
     let fStar : EuclideanSpace ℝ (Fin 2) := 0
     let gBetter : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
     Qᵀ * Q = 1 ∧
       LinearMap.range Q.toEuclideanLin = LinearMap.range Cᵀ.toEuclideanLin ∧
       C.toEuclideanLin fF = cF ∧
       fF ∉ LinearMap.range Cᵀ.toEuclideanLin ∧
       (∀ f : EuclideanSpace ℝ (Fin 2),
         unconstrainedProjectedTikhonovObj L P fF E 1 1 fStar ≤
           unconstrainedProjectedTikhonovObj L P fF E 1 1 f) ∧
       C.toEuclideanLin gBetter = cF ∧
       constrainedTikhonovObj L E 1 1 gBetter <
         constrainedTikhonovObj L E 1 1 (P.toEuclideanLin fStar + fF)) ∧
    (let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
     let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 3], ![0, 0]]
     let L : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
     let E : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
     let cF : EuclideanSpace ℝ (Fin 1) := 0
     let fF : EuclideanSpace ℝ (Fin 2) := 0
     let fStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 11, 3 / 11]
     let gBetter : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
     P * P = P ∧
       LinearMap.range P.toEuclideanLin = LinearMap.ker C.toEuclideanLin ∧
       ¬P.IsSymm ∧
       fF ∈ LinearMap.range Cᵀ.toEuclideanLin ∧
       C.toEuclideanLin fF = cF ∧
       (∀ f : EuclideanSpace ℝ (Fin 2),
         unconstrainedProjectedTikhonovObj L P fF E 1 1 fStar ≤
           unconstrainedProjectedTikhonovObj L P fF E 1 1 f) ∧
       P.toEuclideanLin fStar ≠ fStar ∧
       C.toEuclideanLin gBetter = cF ∧
       constrainedTikhonovObj L E 1 1 gBetter <
         constrainedTikhonovObj L E 1 1 (P.toEuclideanLin fStar + fF)) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    set C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
    set Q : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    set P := qrNullSpaceProjector Q
    set L : Matrix (Fin 1) (Fin 2) ℝ := 0
    set E : EuclideanSpace ℝ (Fin 1) := 0
    set cF : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    set fF : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    set fStar : EuclideanSpace ℝ (Fin 2) := 0
    set gBetter : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have hQQ : Qᵀ * Q = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
    have hQC : LinearMap.range Q.toEuclideanLin = LinearMap.range Cᵀ.toEuclideanLin := by
      have hmat : Q = Cᵀ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Q, C]
      rw [hmat]
    have hfF_eq : C.toEuclideanLin fF = cF := by
      ext i; fin_cases i
      simp [C, fF, cF, toEuclideanLin, toLpLin_apply]
    have hfF_not : fF ∉ LinearMap.range Cᵀ.toEuclideanLin := by
      rintro ⟨y, hy⟩
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hy
      simp [C, fF, toEuclideanLin, toLpLin_apply, mulVec, dotProduct] at h0
    have hmin : ∀ f : EuclideanSpace ℝ (Fin 2),
        unconstrainedProjectedTikhonovObj L P fF E 1 1 fStar ≤
          unconstrainedProjectedTikhonovObj L P fF E 1 1 f := fun f ↦ by
      simp only [unconstrainedProjectedTikhonovObj_def, L, E, fStar, map_zero, LinearMap.zero_apply,
        sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, one_pow, div_one, one_mul]
      positivity
    have hgBetter_eq : C.toEuclideanLin gBetter = cF := by
      ext i; fin_cases i
      simp [C, gBetter, cF, toEuclideanLin, toLpLin_apply]
    have hlt : constrainedTikhonovObj L E 1 1 gBetter <
        constrainedTikhonovObj L E 1 1 (P.toEuclideanLin fStar + fF) := by
      simp only [constrainedTikhonovObj_def, L, E, fStar, map_zero, LinearMap.zero_apply,
        zero_add, sub_self, norm_zero, zero_pow two_ne_zero, one_pow, div_one, one_mul]
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [gBetter, fF, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      norm_num
    exact ⟨hQQ, hQC, hfF_eq, hfF_not, hmin, hgBetter_eq, hlt⟩
  · dsimp only
    set C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
    set P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 3], ![0, 0]]
    set L : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    set E : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    set cF : EuclideanSpace ℝ (Fin 1) := 0
    set fF : EuclideanSpace ℝ (Fin 2) := 0
    set fStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 11, 3 / 11]
    set gBetter : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    have hPP : P * P = P := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    have hPrange : LinearMap.range P.toEuclideanLin = LinearMap.ker C.toEuclideanLin := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨x, rfl⟩
        rw [LinearMap.mem_ker]
        ext i; fin_cases i
        simp [C, P, toEuclideanLin, toLpLin_apply, dotProduct, Fin.sum_univ_two]
      · intro x hx
        rw [LinearMap.mem_ker] at hx
        have hx1 : x 1 = 0 := by
          simpa [C, toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two] using
            congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hx
        refine ⟨x, ?_⟩
        ext i; fin_cases i <;>
          simp [P, toEuclideanLin, toLpLin_apply, dotProduct, Fin.sum_univ_two, hx1]
    have hnot_symm : ¬P.IsSymm := by
      intro hs
      have h01 := congrFun (congrFun hs.eq 0) 1
      simp [P] at h01
    have hfF_orth : fF ∈ LinearMap.range Cᵀ.toEuclideanLin := Submodule.zero_mem _
    have hfF_eq : C.toEuclideanLin fF = cF := by simp [fF, cF]
    have hobj_eval : ∀ f : EuclideanSpace ℝ (Fin 2),
        unconstrainedProjectedTikhonovObj L P fF E 1 1 f =
          (f 0 + 3 * f 1 - 1) ^ 2 + f 0 ^ 2 + f 1 ^ 2 := fun f ↦ by
      rw [unconstrainedProjectedTikhonovObj_def, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_two]
      have hres : (L.toEuclideanLin (P.toEuclideanLin f + fF) - E) 0 = f 0 + 3 * f 1 - 1 := by
        simp [L, P, fF, E, toEuclideanLin, toLpLin_apply, dotProduct, Fin.sum_univ_two]
      rw [hres]
      simp only [Real.norm_eq_abs, sq_abs, one_pow, div_one, one_mul]
      ring
    have hmin : ∀ f : EuclideanSpace ℝ (Fin 2),
        unconstrainedProjectedTikhonovObj L P fF E 1 1 fStar ≤
          unconstrainedProjectedTikhonovObj L P fF E 1 1 f := fun f ↦ by
      rw [hobj_eval fStar, hobj_eval f]
      have hf0 : fStar 0 = 1 / 11 := by simp [fStar]
      have hf1 : fStar 1 = 3 / 11 := by simp [fStar]
      rw [hf0, hf1]
      have hid : (f 0 + 3 * f 1 - 1) ^ 2 + f 0 ^ 2 + f 1 ^ 2 -
          ((1 / 11 + 3 * (3 / 11) - 1) ^ 2 + (1 / 11) ^ 2 + (3 / 11) ^ 2) =
          (f 0 - 1 / 11 + 3 * (f 1 - 3 / 11)) ^ 2 + (f 0 - 1 / 11) ^ 2 + (f 1 - 3 / 11) ^ 2 := by
        ring
      have hnn : 0 ≤ (f 0 - 1 / 11 + 3 * (f 1 - 3 / 11)) ^ 2 +
          (f 0 - 1 / 11) ^ 2 + (f 1 - 3 / 11) ^ 2 := by positivity
      linarith
    have hPne : P.toEuclideanLin fStar ≠ fStar := by
      intro h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      simp [P, fStar, toEuclideanLin, toLpLin_apply] at h1
      norm_num at h1
    have hgBetter_eq : C.toEuclideanLin gBetter = cF := by
      ext i; fin_cases i
      simp [C, gBetter, cF, toEuclideanLin, toLpLin_apply]
    have hlt : constrainedTikhonovObj L E 1 1 gBetter <
        constrainedTikhonovObj L E 1 1 (P.toEuclideanLin fStar + fF) := by
      rw [constrainedTikhonovObj_def, constrainedTikhonovObj_def,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_two]
      have hg0 : (L.toEuclideanLin gBetter - E) 0 = 1 / 2 - 1 := by
        simp [L, gBetter, E, toEuclideanLin, toLpLin_apply]
      have hp0 : (L.toEuclideanLin (P.toEuclideanLin fStar + fF) - E) 0 = 10 / 11 - 1 := by
        simp [L, P, fStar, fF, E, toEuclideanLin, toLpLin_apply, dotProduct, Fin.sum_univ_two]
        norm_num
      have hPf0 : (P.toEuclideanLin fStar + fF) 0 = 10 / 11 := by
        simp [P, fStar, fF, toEuclideanLin, toLpLin_apply]
        norm_num
      have hPf1 : (P.toEuclideanLin fStar + fF) 1 = 0 := by
        simp [P, fStar, fF, toEuclideanLin, toLpLin_apply]
      rw [hg0, hp0, hPf0, hPf1]
      simp only [gBetter, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      norm_num
    exact ⟨hPP, hPrange, hnot_symm, hfF_orth, hfF_eq, hmin, hPne, hgBetter_eq, hlt⟩

end BestApproximateReconstruction

end Papers.arxiv_2505_00834
