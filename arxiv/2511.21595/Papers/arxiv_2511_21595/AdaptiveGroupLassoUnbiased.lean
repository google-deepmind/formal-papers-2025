module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Bernardi, Antonio Canale, Marco
   Stefanucci, "Degrees of Freedom in Penalized Regression: Model Selection with Adaptive
   Penalties", arXiv:2511.21595 (v3), https://arxiv.org/abs/2511.21595. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.DegreesOfFreedom
public import Papers.arxiv_2511_21595.AdaptiveGroupLasso
public import Papers.arxiv_2511_21595.Defs
public import Papers.arxiv_2511_21595.GroupPenalty

import PaperLib.Probability.SteinMethod.MultivariateNormal
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.MetricSpace.Lipschitz
import Papers.arxiv_2511_21595.AdaptiveLasso

/-!
# Degrees of Freedom of Adaptive Group Lasso (Gaussian Stein Unbiasedness)

Formalization of Gaussian Stein unbiasedness for Theorem 6
(`\label{th:df_adaglasso_general_weights}`, `secs/2_theory.tex:179-192`) of Mauro Bernardi,
Antonio Canale, and Marco Stefanucci, *"Degrees of Freedom in Penalized Regression: Model Selection
with Adaptive Penalties"*, `arXiv:2511.21595v3`, proved under standard Lean axioms.

## Main declarations

- `ae_groupSlice_ols_ne_zero`: almost-everywhere nonvanishing of nonempty OLS group slices under
  isotropic Gaussian errors.
- `effectiveDegreesOfFreedom_adaGroupLasso_of_ae_reg`: Stein unbiasedness bridge via any locally
  Lipschitz regular extension agreeing on an open full-measure locus.
- `thm_df_adaglasso_general_weights_unbiased`, `adaGroupLassoDofEst_of_orthonormal`,
  `thm_df_adaglasso_ortho_general_weights_unbiased`: Gaussian Stein unbiasedness for general
  locally Lipschitz Adaptive Group Lasso weights under general and orthonormal designs.

## Source correspondence

- `\label{th:df_adaglasso_general_weights}` (`secs/2_theory.tex:179-192`):
  `thm_df_adaglasso_general_weights_unbiased`, `adaGroupLassoDofEst_of_orthonormal`,
  `thm_df_adaglasso_ortho_general_weights_unbiased`.
-/

public section

namespace Papers.arxiv_2511_21595

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

section Theorem6Unbiased

variable {n G : ℕ} {nGroup : Fin G → ℕ}

private theorem mul_transpose_eq_one_of_orthonormal_ag {κ : Type*} [Fintype κ] [DecidableEq κ]
    {v : κ → EuclideanSpace ℝ κ} (hv : Orthonormal ℝ v) :
    let U : Matrix κ κ ℝ := Matrix.of fun k i ↦ (v i).ofLp k
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 := by
  intro U
  have hUtU : Uᵀ * U = 1 := Matrix.ext fun i j ↦ by
    have h := orthonormal_iff_ite.mp hv i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
    simpa only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply, dotProduct] using h
  exact ⟨hUtU, mul_eq_one_comm.mp hUtU⟩

private theorem mul_eigenvectorMatrix_ag {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} (hA : A.IsHermitian) :
    A * Matrix.of (fun k i ↦ (hA.eigenvectorBasis i).ofLp k) =
      Matrix.of (fun k i ↦ (hA.eigenvectorBasis i).ofLp k) * Matrix.diagonal hA.eigenvalues :=
  Matrix.ext fun k i ↦ by
    rw [Matrix.mul_diagonal]
    simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, Pi.smul_apply,
      smul_eq_mul, mul_comm (hA.eigenvalues i)] using congrFun (hA.mulVec_eigenvectorBasis i) k

private theorem abs_one_add_smul_inv_entry_le_one {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.PosSemidef) {γ : ℝ} (hγ : 0 ≤ γ) (i k : Fin m) :
    |(((1 : Matrix (Fin m) (Fin m) ℝ) + γ • P)⁻¹) i k| ≤ 1 := by
  let hPH := hP.isHermitian
  let U : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun a r ↦ (hPH.eigenvectorBasis r).ofLp a
  obtain ⟨_, hUUt⟩ := mul_transpose_eq_one_of_orthonormal_ag hPH.eigenvectorBasis.orthonormal
  let d : Fin m → ℝ := fun r ↦ 1 + γ * hPH.eigenvalues r
  have hd_ge (r : Fin m) : 1 ≤ d r := by have := hP.eigenvalues_nonneg r; dsimp [d]; nlinarith
  have hd_ne (r : Fin m) : d r ≠ 0 := by linarith [hd_ge r]
  have hMU : ((1 : Matrix (Fin m) (Fin m) ℝ) + γ • P) * U = U * Matrix.diagonal d := by
    rw [Matrix.add_mul, Matrix.one_mul, Algebra.smul_mul_assoc, mul_eigenvectorMatrix_ag hPH]
    ext a r; simp [U, d, Matrix.mul_diagonal]; ring
  have hright : ((1 : Matrix (Fin m) (Fin m) ℝ) + γ • P) *
      (U * Matrix.diagonal (fun r ↦ (d r)⁻¹) * Uᵀ) = 1 := calc
    ((1 : Matrix (Fin m) (Fin m) ℝ) + γ • P) * (U * Matrix.diagonal (fun r ↦ (d r)⁻¹) * Uᵀ)
        = (((1 : Matrix (Fin m) (Fin m) ℝ) + γ • P) * U) *
            (Matrix.diagonal (fun r ↦ (d r)⁻¹) * Uᵀ) := by simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * Matrix.diagonal (fun r ↦ (d r)⁻¹)) * Uᵀ := by
          rw [hMU]; simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [Matrix.diagonal_mul_diagonal, show (fun r ↦ d r * (d r)⁻¹) = fun _ ↦ 1 from
            funext fun r ↦ mul_inv_cancel₀ (hd_ne r), Matrix.diagonal_one, Matrix.mul_one, hUUt]
  rw [Matrix.inv_eq_left_inv (mul_eq_one_comm.mp hright)]
  have hentry : (U * Matrix.diagonal (fun r ↦ (d r)⁻¹) * Uᵀ) i k =
      ∑ r : Fin m, (d r)⁻¹ * (U i r * U k r) := by
    rw [Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hentry]
  have htri : |∑ r : Fin m, (d r)⁻¹ * (U i r * U k r)| ≤ ∑ r : Fin m, |U i r| * |U k r| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (by linarith [hd_ge r]))]
    exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (inv_le_one_of_one_le₀ (hd_ge r))
  have hcs_sq : (∑ r : Fin m, |U i r| * |U k r|) ^ 2 ≤ 1 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun r ↦ |U i r|) (fun r ↦ |U k r|)
    have hrow : ∀ a : Fin m, (∑ r : Fin m, |U a r| ^ 2) = 1 := fun a ↦ by
      have h1 := congr_fun (congr_fun hUUt a) a
      rw [Matrix.one_apply_eq] at h1
      change (U * Uᵀ) a a = 1 at h1
      rw [Matrix.mul_apply] at h1; simp only [Matrix.transpose_apply] at h1
      exact (Finset.sum_congr rfl fun r _ ↦ by rw [sq_abs, sq]).trans h1
    rw [hrow i, hrow k, mul_one] at hcs; exact hcs
  let s : ℝ := ∑ r : Fin m, |U i r| * |U k r|
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun r _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hs_le : s ≤ 1 := by nlinarith [hcs_sq]
  exact htri.trans hs_le

private theorem integrable_diag_fderiv_of_active_wDeriv_poly_group
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} (μ : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) {wMag wDeriv : Fin G → ℝ → ℝ}
    (hw_nonneg : ∀ g r, 0 ≤ r → 0 ≤ wMag g r)
    {gLip : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {C_act : ℝ} (hC_act : 0 ≤ C_act)
    (K : ℕ)
    (hdiag_ae : ∀ᵐ y ∂multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)),
      ∀ i : Fin n, fderiv ℝ gLip y (EuclideanSpace.single i 1) i =
        let wFun : (Fin n → ℝ) → (Fin G → ℝ) :=
          fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
        let βLS := multipleOlsEstimate X y.ofLp; let βhat := adaGroupLassoEst X wFun γ y.ofLp
        let S := groupActiveSet βhat; let X_S := groupActiveDesign X S
        let M_S := X_S * (gramMatrix X_S)⁻¹
        let P_S := groupActiveDesign (X * (gramMatrix X)⁻¹) S
        let A := groupHatMatrix X S; let B := groupShrinkMatrix X (wFun y.ofLp) βhat S
        let Phi_S := groupPhiMatrix wDeriv βhat βLS S
        (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • B)⁻¹ *
          (A - γ • (M_S * Phi_S * P_Sᵀ))) i i)
    (hLS_ae : ∀ᵐ y ∂multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)),
      ∀ g ∈ groupActiveSet (adaGroupLassoEst X
        (fun z k ↦ wMag k (vecNorm (groupSlice (multipleOlsEstimate X z) k))) γ y.ofLp),
        groupSlice (multipleOlsEstimate X y.ofLp) g ≠ 0)
    (hw_bound : ∀ᵐ y ∂multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)),
      ∀ g ∈ groupActiveSet (adaGroupLassoEst X
        (fun z k ↦ wMag k (vecNorm (groupSlice (multipleOlsEstimate X z) k))) γ y.ofLp),
        |wDeriv g (vecNorm (groupSlice (multipleOlsEstimate X y.ofLp) g))| ≤
          C_act * (1 + ‖y‖ ^ K))
    (i : Fin n) :
    Integrable (fun y ↦ fderiv ℝ gLip y (EuclideanSpace.single i 1) i)
      (multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  have hmeas : Measurable (fun y ↦ fderiv ℝ gLip y (EuclideanSpace.single i 1) i) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp (ContinuousLinearMap.apply ℝ
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace.single i 1)).continuous).measurable.comp
      (measurable_fderiv ℝ gLip)
  let P := X * (gramMatrix X)⁻¹
  let M_hat : ℝ := ∑ S : Finset (Fin G), ∑ k : Fin n, |(groupHatMatrix X S) k i|
  let M_mp : ℝ := ∑ S : Finset (Fin G), ∑ k : Fin n,
    ∑ a : ActiveGroupIdx nGroup S, ∑ b : ActiveGroupIdx nGroup S,
      |(groupActiveDesign X S * (gramMatrix (groupActiveDesign X S))⁻¹) k a| *
        |(groupActiveDesign P S) i b|
  have hM_hat_nn : 0 ≤ M_hat := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hM_mp_nn : 0 ≤ M_mp := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  let Ctot : ℝ := M_hat + γ * C_act * M_mp
  have hCtot_nn : 0 ≤ Ctot := add_nonneg hM_hat_nn (mul_nonneg (mul_nonneg hγ hC_act) hM_mp_nn)
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ Ctot * (1 + ‖y‖ ^ K)) := by fun_prop
  refine (integrable_multivariateGaussian_of_le_one_add_norm_pow μ
    ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) hcont.aestronglyMeasurable (C := Ctot) (k := K)
    fun y ↦ by rw [Real.norm_of_nonneg (mul_nonneg hCtot_nn (by positivity))]).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [hdiag_ae, hLS_ae, hw_bound] with y hy_diag hy_LS hy_w
  rw [Real.norm_eq_abs, hy_diag i]; dsimp only
  let wFun : (Fin n → ℝ) → (Fin G → ℝ) :=
    fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
  set βLS := multipleOlsEstimate X y.ofLp; set βhat := adaGroupLassoEst X wFun γ y.ofLp
  set S := groupActiveSet βhat; set X_S := groupActiveDesign X S
  set M_S := X_S * (gramMatrix X_S)⁻¹; set P_S := groupActiveDesign P S
  set B := groupShrinkMatrix X (wFun y.ofLp) βhat S
  set Phi_S := groupPhiMatrix wDeriv βhat βLS S
  have hB_psd : B.PosSemidef := by
    have h1 := (posSemidef_groupPiMatrix (w := wFun y.ofLp) (β := βhat) (S := S)
      (fun g _ ↦ hw_nonneg g _ (vecNorm_nonneg _))
      (fun g hg ↦ mem_groupActiveSet_iff.mp hg)).mul_mul_conjTranspose_same M_S
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
    dsimp only [B, X_S, M_S]; rw [groupShrinkMatrix_def]; exact h1
  have hinv_le : ∀ k : Fin n, |(((1 : Matrix (Fin n) (Fin n) ℝ) + γ • B)⁻¹) i k| ≤ 1 :=
    fun k ↦ abs_one_add_smul_inv_entry_le_one hB_psd hγ i k
  have hPhi_le : ∀ a b : ActiveGroupIdx nGroup S, |Phi_S a b| ≤ C_act * (1 + ‖y‖ ^ K) := by
    rintro ⟨g₁, k₁⟩ ⟨g₂, k₂⟩; dsimp only [Phi_S]
    by_cases hg : g₁ = g₂
    · subst hg
      rw [groupPhiMatrix_apply_same, groupPhiBlock_apply, abs_mul, abs_mul, abs_div,
        abs_of_nonneg (mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))]
      have hhat_pos : 0 < vecNorm (groupSlice βhat g₁.1) :=
        vecNorm_pos_iff.mpr (mem_groupActiveSet_iff.mp g₁.2)
      have hls_pos : 0 < vecNorm (groupSlice βLS g₁.1) := vecNorm_pos_iff.mpr (hy_LS g₁.1 g₁.2)
      have hprod_le : |groupSlice βhat g₁.1 k₁| * |groupSlice βLS g₁.1 k₂| ≤
          vecNorm (groupSlice βhat g₁.1) * vecNorm (groupSlice βLS g₁.1) :=
        mul_le_mul (vecNorm_coord_le_ag _ k₁) (vecNorm_coord_le_ag _ k₂)
          (abs_nonneg _) (vecNorm_nonneg _)
      have hfrac_le : |groupSlice βhat g₁.1 k₁ * groupSlice βLS g₁.1 k₂| /
          (vecNorm (groupSlice βhat g₁.1) * vecNorm (groupSlice βLS g₁.1)) ≤ 1 := by
        rw [abs_mul]; exact div_le_one_of_le₀ hprod_le (mul_pos hhat_pos hls_pos).le
      rw [show |wDeriv g₁.1 (vecNorm (groupSlice βLS g₁.1))| /
            (vecNorm (groupSlice βhat g₁.1) * vecNorm (groupSlice βLS g₁.1)) *
            (|groupSlice βhat g₁.1 k₁| * |groupSlice βLS g₁.1 k₂|) =
          |wDeriv g₁.1 (vecNorm (groupSlice βLS g₁.1))| *
            (|groupSlice βhat g₁.1 k₁ * groupSlice βLS g₁.1 k₂| /
              (vecNorm (groupSlice βhat g₁.1) * vecNorm (groupSlice βLS g₁.1))) by
        rw [abs_mul]; ring]
      exact (mul_le_mul (hy_w g₁.1 g₁.2) hfrac_le
        (div_nonneg (abs_nonneg _) (mul_pos hhat_pos hls_pos).le)
        (mul_nonneg hC_act (by positivity))).trans_eq (mul_one _)
    · simp only [groupPhiMatrix_def, Matrix.blockDiagonal'_apply, hg, ↓reduceDIte, abs_zero]
      exact mul_nonneg hC_act (by positivity)
  have hmul_sum : |(((1 : Matrix (Fin n) (Fin n) ℝ) + γ • B)⁻¹ *
        (groupHatMatrix X S - γ • (M_S * Phi_S * P_Sᵀ))) i i| ≤
      ∑ k : Fin n, |(groupHatMatrix X S) k i| + γ * ∑ k : Fin n, |(M_S * Phi_S * P_Sᵀ) k i| := by
    rw [Matrix.mul_apply]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_; rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hinv_le k)).trans ?_
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (abs_sub _ _).trans (by rw [abs_mul, abs_of_nonneg hγ])
  have hhat_le : (∑ k : Fin n, |(groupHatMatrix X S) k i|) ≤ M_hat * (1 + ‖y‖ ^ K) := by
    have hs := Finset.single_le_sum (f := fun T ↦ ∑ k : Fin n, |(groupHatMatrix X T) k i|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ S)
    exact hs.trans (le_mul_of_one_le_right hM_hat_nn (by linarith [pow_nonneg (norm_nonneg y) K]))
  have hmp_k (k : Fin n) : |(M_S * Phi_S * P_Sᵀ) k i| ≤ C_act * (1 + ‖y‖ ^ K) *
      ∑ a : ActiveGroupIdx nGroup S, ∑ b : ActiveGroupIdx nGroup S, |M_S k a| * |P_S i b| := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_))
    rw [abs_mul, abs_mul]
    have h1 : |M_S k a| * |Phi_S a b| * |P_S i b| = |Phi_S a b| * (|M_S k a| * |P_S i b|) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (hPhi_le a b) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hmp_le : (∑ k : Fin n, |(M_S * Phi_S * P_Sᵀ) k i|) ≤ C_act * (1 + ‖y‖ ^ K) * M_mp := by
    refine (Finset.sum_le_sum fun k _ ↦ hmp_k k).trans ?_; rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun T ↦ ∑ k : Fin n, ∑ a : ActiveGroupIdx nGroup T, ∑ b : ActiveGroupIdx nGroup T,
        |(groupActiveDesign X T * (gramMatrix (groupActiveDesign X T))⁻¹) k a| *
          |(groupActiveDesign P T) i b|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.mem_univ S)) (mul_nonneg hC_act (by positivity))
  exact hmul_sum.trans ((add_le_add hhat_le (mul_le_mul_of_nonneg_left hmp_le hγ)).trans_eq
    (by dsimp [Ctot]; ring))

private theorem ae_fderiv_coord_eq_zero_of_eq_zero_group
    (μ : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ)
    {β_map : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (GroupIdx nGroup)}
    (hβ_cont : Continuous β_map)
    (hae_diff : ∀ᵐ y ∂multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)),
      DifferentiableAt ℝ β_map y) :
    ∀ᵐ y ∂multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)),
      DifferentiableAt ℝ β_map y ∧ ∀ idx : GroupIdx nGroup, (β_map y).ofLp idx = 0 →
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ (β_map z).ofLp idx) y = 0 := by
  let ν := multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
  let eG := Fintype.equivFin (GroupIdx nGroup)
  let L_e : EuclideanSpace ℝ (GroupIdx nGroup) →L[ℝ]
      EuclideanSpace ℝ (Fin (Fintype.card (GroupIdx nGroup))) :=
    { toFun := fun v ↦ WithLp.toLp 2 (v.ofLp ∘ eG.symm)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun k ↦ PiLp.continuous_apply 2 _ (eG.symm k)) }
  have hcomp_diff : ∀ᵐ y ∂ν, DifferentiableAt ℝ (fun z ↦ L_e (β_map z)) y :=
    hae_diff.mono fun y hy ↦ L_e.differentiableAt.comp y hy
  have hfin := ae_fderiv_coord_eq_zero_of_eq_zero μ hσ (L_e.continuous.comp hβ_cont) hcomp_diff
  filter_upwards [hae_diff, hfin] with y hy_diff ⟨_, hfin_y⟩
  refine ⟨hy_diff, fun idx hidx0 ↦ ?_⟩
  have hcoord_eq : (fun z : EuclideanSpace ℝ (Fin n) ↦ (β_map z).ofLp idx) =
      fun z ↦ (L_e (β_map z)).ofLp (eG idx) := funext fun z ↦ by
    change (β_map z).ofLp idx = (β_map z).ofLp (eG.symm (eG idx)); rw [Equiv.symm_apply_apply]
  rw [hcoord_eq]; refine hfin_y (eG idx) ?_
  change (β_map y).ofLp (eG.symm (eG idx)) = 0; rwa [Equiv.symm_apply_apply]

/-- Almost surely under an isotropic Gaussian distribution, every nonempty group slice of the OLS
estimator is nonzero when `X` has full column rank. -/
theorem ae_groupSlice_ols_ne_zero {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hX : Function.Injective X.mulVec) (μ : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᵐ y ∂multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)),
      ∀ g : Fin G, 1 ≤ nGroup g → groupSlice (multipleOlsEstimate X y.ofLp) g ≠ 0 := by
  filter_upwards [ae_multipleOlsEstimate_ne_zero hX μ hσ] with y hy g hg h0
  exact hy ⟨g, ⟨0, hg⟩⟩ (by simpa [groupSlice_apply] using congrFun h0 ⟨0, hg⟩)

/-- Stein unbiasedness of `adaGroupLassoDofEst` via any locally Lipschitz regular extension
`β_reg` agreeing with `adaGroupLassoEst` on an open full-measure set `U_full`, assuming
polynomial growth of active weight derivatives. -/
theorem effectiveDegreesOfFreedom_adaGroupLasso_of_ae_reg
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} (hX : Function.Injective X.mulVec)
    (μ : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) {γ : ℝ} (hγ : 0 ≤ γ)
    {wMag wDeriv : Fin G → ℝ → ℝ} (hw_nonneg : ∀ g r, 0 ≤ r → 0 ≤ wMag g r)
    (hw_deriv : ∀ g : Fin G, ∀ r > 0, HasDerivAt (wMag g) (wDeriv g r) r)
    {β_reg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (GroupIdx nGroup)}
    (hβ_lip : LocallyLipschitz β_reg)
    (hfit_le : ∀ y : EuclideanSpace ℝ (Fin n), vecNorm (X *ᵥ (β_reg y).ofLp) ≤ ‖y‖)
    {U_full : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U_full)
    (hU_ae : ∀ᵐ y ∂multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)), y ∈ U_full)
    (hU_eq : ∀ y ∈ U_full, (β_reg y).ofLp = adaGroupLassoEst X
      (fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))) γ y.ofLp)
    {C_act : ℝ} (hC_act : 0 ≤ C_act) (K : ℕ)
    (hw_bound : ∀ᵐ y ∂multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)),
      ∀ g ∈ groupActiveSet (adaGroupLassoEst X
        (fun z k ↦ wMag k (vecNorm (groupSlice (multipleOlsEstimate X z) k))) γ y.ofLp),
        |wDeriv g (vecNorm (groupSlice (multipleOlsEstimate X y.ofLp) g))| ≤
          C_act * (1 + ‖y‖ ^ K)) :
    let wFun : (Fin n → ℝ) → (Fin G → ℝ) :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
    effectiveDegreesOfFreedom μ σ
      (fun y ↦ WithLp.toLp 2 (adaGroupLassoFitted X wFun γ y.ofLp)) =
      ∫ y, adaGroupLassoDofEst X wMag wDeriv γ y.ofLp
        ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  intro wFun
  let ν := multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
  let gLip : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ WithLp.toLp 2 (X *ᵥ (β_reg y).ofLp)
  have hg_lip : LocallyLipschitz gLip :=
    (Matrix.toEuclideanLin X).toContinuousLinearMap.lipschitzWith.locallyLipschitz.comp hβ_lip
  have hX_unit : IsUnit (gramMatrix X).det := (isUnit_det_gramMatrix_iff_injective X).mpr hX
  let T_inv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (GroupIdx nGroup) :=
    (Matrix.toEuclideanLin ((gramMatrix X)⁻¹ * Xᵀ)).toContinuousLinearMap
  have hβ_eq_T : β_reg = ⇑T_inv ∘ gLip := by
    funext z; ext idx
    change (β_reg z).ofLp idx = (((gramMatrix X)⁻¹ * Xᵀ) *ᵥ (X *ᵥ (β_reg z).ofLp)) idx
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← gramMatrix_def,
      Matrix.nonsing_inv_mul _ hX_unit, Matrix.one_mulVec]
  have hae_β_diff : ∀ᵐ y ∂ν, DifferentiableAt ℝ β_reg y :=
    (ae_differentiableAt_of_locallyLipschitz_multivariateGaussian μ hσ hg_lip).mono fun y hy ↦ by
      rw [hβ_eq_T]; exact T_inv.differentiableAt.comp y hy
  have hae_LS : ∀ᵐ y ∂ν, ∀ g ∈ groupActiveSet (adaGroupLassoEst X wFun γ y.ofLp),
      groupSlice (multipleOlsEstimate X y.ofLp) g ≠ 0 := by
    filter_upwards [ae_groupSlice_ols_ne_zero hX μ hσ] with y hy g hg
    exact hy g (Nat.pos_of_ne_zero fun h0 ↦
      mem_groupActiveSet_iff.mp hg (funext fun k ↦ Fin.elim0 (h0 ▸ k)))
  have hae_kkt : ∀ᵐ y ∂ν,
      (∀ i : Fin n, fderiv ℝ gLip y (EuclideanSpace.single i 1) i =
        let βLS := multipleOlsEstimate X y.ofLp; let βhat := adaGroupLassoEst X wFun γ y.ofLp
        let S := groupActiveSet βhat; let X_S := groupActiveDesign X S
        let M_S := X_S * (gramMatrix X_S)⁻¹
        let P_S := groupActiveDesign (X * (gramMatrix X)⁻¹) S
        let A := groupHatMatrix X S; let B := groupShrinkMatrix X (wFun y.ofLp) βhat S
        let Phi_S := groupPhiMatrix wDeriv βhat βLS S
        (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • B)⁻¹ * (A - γ • (M_S * Phi_S * P_Sᵀ))) i i) ∧
      steinDivergence gLip y = adaGroupLassoDofEst X wMag wDeriv γ y.ofLp := by
    filter_upwards [hU_ae, hae_LS,
      ae_fderiv_coord_eq_zero_of_eq_zero_group μ hσ hβ_lip.continuous hae_β_diff]
      with y hyU hy_LS ⟨hy_diff, hy_zero⟩
    let eIn := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
    let eOut := PiLp.continuousLinearEquiv 2 ℝ (fun _ : GroupIdx nGroup ↦ ℝ)
    have hloc : (fun z : Fin n → ℝ ↦ (β_reg (WithLp.toLp 2 z)).ofLp) =ᶠ[𝓝 y.ofLp]
        adaGroupLassoEst X wFun γ := by
      filter_upwards [(hU_open.preimage (PiLp.continuous_toLp 2 _)).mem_nhds hyU] with z hz
      exact hU_eq (WithLp.toLp 2 z) hz
    have hdiff_pi : DifferentiableAt ℝ (adaGroupLassoEst X wFun γ) y.ofLp := by
      have hy_in : eIn.symm y.ofLp = y := by ext; rfl
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hloc.symm
      rw [show (fun z : Fin n → ℝ ↦ (β_reg (WithLp.toLp 2 z)).ofLp) =
          eOut ∘ β_reg ∘ eIn.symm from funext fun _ ↦ rfl]
      exact (eOut.differentiableAt.comp (eIn.symm y.ofLp) (by rw [hy_in]; exact hy_diff)).comp
        y.ofLp eIn.symm.differentiableAt
    have hinact_pi : ∀ g ∉ groupActiveSet (adaGroupLassoEst X wFun γ y.ofLp), ∀ k : Fin (nGroup g),
        fderiv ℝ (fun z ↦ adaGroupLassoEst X wFun γ z ⟨g, k⟩) y.ofLp = 0 := fun g hg k ↦ by
      have hloc_gk : (fun z : Fin n → ℝ ↦ adaGroupLassoEst X wFun γ z ⟨g, k⟩) =ᶠ[𝓝 y.ofLp]
          fun z ↦ (β_reg (WithLp.toLp 2 z)).ofLp ⟨g, k⟩ :=
        hloc.mono fun z hz ↦ (congrFun hz ⟨g, k⟩).symm
      have hg0 : (β_reg y).ofLp ⟨g, k⟩ = 0 := by
        have h0 := not_not.mp (mem_groupActiveSet_iff.not.mp hg)
        have hk0 := congrFun h0 k
        rw [groupSlice_apply, Pi.zero_apply] at hk0
        rw [hU_eq y hyU]; exact hk0
      have hd_e : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin n) ↦ (β_reg w).ofLp ⟨g, k⟩)
          y := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : GroupIdx nGroup ↦ ℝ)
        ⟨g, k⟩).comp eOut.toContinuousLinearMap).differentiableAt.comp y hy_diff
      have hy_in : eIn.symm y.ofLp = y := by ext; rfl
      have hcomp_fun : (fun z : Fin n → ℝ ↦ (β_reg (WithLp.toLp 2 z)).ofLp ⟨g, k⟩) =
          (fun w : EuclideanSpace ℝ (Fin n) ↦ (β_reg w).ofLp ⟨g, k⟩) ∘ eIn.symm :=
        funext fun _ ↦ rfl
      rw [hloc_gk.fderiv_eq, hcomp_fun, fderiv_comp y.ofLp (by rw [hy_in]; exact hd_e)
        eIn.symm.differentiableAt, hy_in, hy_zero ⟨g, k⟩ hg0, ContinuousLinearMap.zero_comp]
    have hfd_fit := hasFDerivAt_adaGroupLassoFitted_of_diff hX hγ hw_nonneg hdiff_pi hinact_pi
      hy_LS (fun g hg ↦ hw_deriv g _ (vecNorm_pos_iff.mpr (hy_LS g hg)))
    have hloc_g : gLip =ᶠ[𝓝 y] fun z ↦ WithLp.toLp 2 (adaGroupLassoFitted X wFun γ z.ofLp) := by
      filter_upwards [hU_open.mem_nhds hyU] with z hz
      ext i; simp only [gLip, adaGroupLassoFitted_apply, ← adaGroupLassoEst_apply]
      exact congrArg (fun v ↦ (X *ᵥ v) i) (hU_eq z hz)
    set βLSy := multipleOlsEstimate X y.ofLp; set βhaty := adaGroupLassoEst X wFun γ y.ofLp
    set Sy := groupActiveSet βhaty; set X_Sy := groupActiveDesign X Sy
    let M : Matrix (Fin n) (Fin n) ℝ :=
      ((1 : Matrix (Fin n) (Fin n) ℝ) + γ • groupShrinkMatrix X (wFun y.ofLp) βhaty Sy)⁻¹ *
        (groupHatMatrix X Sy - γ • (X_Sy * (gramMatrix X_Sy)⁻¹ *
          groupPhiMatrix wDeriv βhaty βLSy Sy * (groupActiveDesign (X * (gramMatrix X)⁻¹) Sy)ᵀ))
    have hg_euclid : HasFDerivAt gLip (eIn.symm.toContinuousLinearMap.comp
        ((LinearMap.toContinuousLinearMap (Matrix.toLin' M)).comp eIn.toContinuousLinearMap)) y :=
      (eIn.symm.toContinuousLinearMap.hasFDerivAt.comp y
        (hfd_fit.comp y eIn.toContinuousLinearMap.hasFDerivAt)).congr_of_eventuallyEq hloc_g
    have hdiag : ∀ i : Fin n, fderiv ℝ gLip y (EuclideanSpace.single i 1) i = M i i := fun i ↦ by
      have he_single : eIn (EuclideanSpace.single i (1 : ℝ)) = Pi.single i 1 := by
        ext j; simp [eIn, EuclideanSpace.single, PiLp.single_apply, Pi.single_apply]
      rw [hg_euclid.fderiv]; simp only [ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, he_single, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLin'_apply, Matrix.mulVec_single_one]; rfl
    refine ⟨hdiag, ?_⟩
    rw [steinDivergence_apply]; simp_rw [hdiag]
    exact trace_adaglasso_jacobian_eq_dof hX wMag wDeriv hγ hw_nonneg y.ofLp
  have hg_growth : ∀ y : EuclideanSpace ℝ (Fin n), ‖gLip y‖ ≤ 1 * (1 + ‖y‖ ^ 1) := fun y ↦ by
    have hle : ‖gLip y‖ ≤ ‖y‖ := by rw [← vecNorm_apply]; exact hfit_le y
    rw [pow_one, one_mul]; linarith [norm_nonneg (gLip y)]
  have h_ae_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 (adaGroupLassoFitted X wFun γ y.ofLp)) =ᵐ[ν] gLip :=
    hU_ae.mono fun y hyU ↦ by
      ext i; simp only [gLip, adaGroupLassoFitted_apply, ← adaGroupLassoEst_apply]
      exact congrArg (fun v ↦ (X *ᵥ v) i) (hU_eq y hyU).symm
  exact effectiveDegreesOfFreedom_eq_integral_of_ae_locallyLipschitz μ hσ h_ae_eq hg_lip hg_growth
    (integrable_diag_fderiv_of_active_wDeriv_poly_group μ σ hγ hw_nonneg hC_act K
      (hae_kkt.mono fun _ hy ↦ hy.1) hae_LS hw_bound)
    (hae_kkt.mono fun _ hy ↦ hy.2)

private theorem locallyLipschitz_adaGroupLassoEst_comp {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hX : Function.Injective X.mulVec) {γ : ℝ} (hγ : 0 ≤ γ)
    {wEuclid : EuclideanSpace ℝ (Fin n) → Fin G → ℝ} (hw : ∀ y g, 0 ≤ wEuclid y g)
    (hw_lip : ∀ g : Fin G, LocallyLipschitz (fun y : EuclideanSpace ℝ (Fin n) ↦ wEuclid y g)) :
    LocallyLipschitz (fun y : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 (groupLassoEst X y.ofLp γ (wEuclid y))) := by
  obtain ⟨C, hC_pos, hlip⟩ := exists_lipschitz_groupLassoEst hX; intro x
  choose K t ht_mem ht_lip using fun g : Fin G ↦ hw_lip g x
  let Ktot : ℝ := C * (1 + γ * ∑ g : Fin G, (K g : ℝ))
  have hKtot_nn : 0 ≤ Ktot := mul_nonneg hC_pos.le (add_nonneg zero_le_one
    (mul_nonneg hγ (Finset.sum_nonneg fun g _ ↦ NNReal.coe_nonneg (K g))))
  refine ⟨NNReal.mk Ktot hKtot_nn, ⋂ g : Fin G, t g, Filter.iInter_mem.mpr ht_mem,
    lipschitzOnWith_iff_dist_le_mul.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  rw [dist_eq_norm, ← WithLp.toLp_sub, ← vecNorm_apply]
  have hb := hlip y₁.ofLp y₂.ofLp γ γ (wEuclid y₁) (wEuclid y₂) hγ hγ (hw y₁) (hw y₂)
  have hyn : vecNorm (y₁.ofLp - y₂.ofLp) = dist y₁ y₂ := by
    rw [vecNorm_apply, WithLp.toLp_sub, ← dist_eq_norm]
  have hw_sum : (∑ g : Fin G, |γ * wEuclid y₁ g - γ * wEuclid y₂ g|) ≤
      (γ * ∑ g : Fin G, (K g : ℝ)) * dist y₁ y₂ := by
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun g _ ↦ ?_
    have hg_lip := lipschitzOnWith_iff_dist_le_mul.mp (ht_lip g)
      y₁ (Set.mem_iInter.mp hy₁ g) y₂ (Set.mem_iInter.mp hy₂ g)
    rw [Real.dist_eq] at hg_lip; rw [← mul_sub, abs_mul, abs_of_nonneg hγ, mul_assoc]
    exact mul_le_mul_of_nonneg_left hg_lip hγ
  rw [hyn] at hb
  exact (hb.trans (mul_le_mul_of_nonneg_left (add_le_add_right hw_sum _) hC_pos.le)).trans_eq
    (by change _ = Ktot * dist y₁ y₂; dsimp [Ktot]; ring)

private noncomputable def groupOlsEuclidNorm (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (g : Fin G)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  vecNorm (groupSlice (multipleOlsEstimate X y.ofLp) g)

private theorem lipschitz_groupOlsEuclidNorm (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (g : Fin G) :
    ∃ K : ℝ≥0, LipschitzWith K (groupOlsEuclidNorm X g) := by
  let eIn := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  let eOut := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (nGroup g) ↦ ℝ)
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (nGroup g)) :=
    eOut.symm.toContinuousLinearMap.comp ((groupOlsSliceCLM X g).comp eIn.toContinuousLinearMap)
  refine ⟨‖L‖₊, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  rw [Real.dist_eq, groupOlsEuclidNorm, groupOlsEuclidNorm, vecNorm_apply, vecNorm_apply]
  have heq (y : EuclideanSpace ℝ (Fin n)) :
      ‖WithLp.toLp 2 (groupSlice (multipleOlsEstimate X y.ofLp) g)‖ = ‖L y‖ := by
    simp [L, eIn, eOut, groupOlsSliceCLM_apply]; rfl
  rw [heq y₁, heq y₂]
  calc |‖L y₁‖ - ‖L y₂‖| ≤ ‖L y₁ - L y₂‖ := abs_norm_sub_norm_le _ _
    _ = ‖L (y₁ - y₂)‖ := by rw [← map_sub]
    _ ≤ (‖L‖₊ : ℝ) * dist y₁ y₂ := by rw [dist_eq_norm]; exact L.le_opNorm (y₁ - y₂)

/-- **Theorem 6 (Gaussian Stein Unbiasedness, General Design)**
(`\label{th:df_adaglasso_general_weights}`): under $Y \sim \mathcal{N}(X \beta_0, \sigma^2 I_n)$
(`0 < σ`), full column rank `Function.Injective X.mulVec`, `0 ≤ γ`, and locally Lipschitz group
magnitude weights `wMag g` differentiable on `(0, ∞)` with polynomial derivative growth,
`adaGroupLassoDofEst` is an exact unbiased estimator of `effectiveDegreesOfFreedom`. -/
theorem thm_df_adaglasso_general_weights_unbiased
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} (hX : Function.Injective X.mulVec)
    (β₀ : GroupIdx nGroup → ℝ) {σ : ℝ} (hσ : 0 < σ) {γ : ℝ} (hγ : 0 ≤ γ)
    {wMag wDeriv : Fin G → ℝ → ℝ} (hw_nonneg : ∀ g r, 0 ≤ r → 0 ≤ wMag g r)
    (hw_lip : ∀ g : Fin G, LocallyLipschitz (fun t : ℝ ↦ wMag g |t|))
    (hw_deriv : ∀ g : Fin G, ∀ r > 0, HasDerivAt (wMag g) (wDeriv g r) r)
    (hw_growth : ∀ g : Fin G, ∃ Cw : ℝ, ∃ kw : ℕ, ∀ r > 0, |wDeriv g r| ≤ Cw * (1 + r ^ kw)) :
    let μ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (X *ᵥ β₀)
    let wFun : (Fin n → ℝ) → (Fin G → ℝ) :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
    effectiveDegreesOfFreedom μ σ
      (fun y ↦ WithLp.toLp 2 (adaGroupLassoFitted X wFun γ y.ofLp)) =
      ∫ y, adaGroupLassoDofEst X wMag wDeriv γ y.ofLp
        ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  intro μ wFun
  have hwFun_lip : ∀ g : Fin G,
      LocallyLipschitz (fun y : EuclideanSpace ℝ (Fin n) ↦ wFun y.ofLp g) := fun g ↦ by
    obtain ⟨Kg, hKg⟩ := lipschitz_groupOlsEuclidNorm X g
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ wFun y.ofLp g) =
        (fun t : ℝ ↦ wMag g |t|) ∘ groupOlsEuclidNorm X g := funext fun y ↦ by
      simp [wFun, groupOlsEuclidNorm]
    rw [heq]; exact (hw_lip g).comp hKg.locallyLipschitz
  have hβ_lip := locallyLipschitz_adaGroupLassoEst_comp hX hγ
    (fun y g ↦ hw_nonneg g _ (vecNorm_nonneg _)) hwFun_lip
  have hfit_le : ∀ y : EuclideanSpace ℝ (Fin n),
      vecNorm (X *ᵥ (WithLp.toLp 2 (groupLassoEst X y.ofLp γ (wFun y.ofLp))).ofLp) ≤ ‖y‖ :=
    fun y ↦ by
      rw [WithLp.ofLp_toLp, ← groupLassoFitted_def, ← vecNorm_apply y.ofLp]
      exact vecNorm_groupLassoFitted_le y.ofLp hX hγ fun g ↦ hw_nonneg g _ (vecNorm_nonneg _)
  choose Cw kw hCw using hw_growth; let K : ℕ := Finset.univ.sup kw
  obtain ⟨Kg_ls, hKg_ls⟩ :=
    Classical.axiom_of_choice (fun g : Fin G ↦ lipschitz_groupOlsEuclidNorm X g)
  let C_g : Fin G → ℝ := fun g ↦ 2 ^ (kw g + 1) * (|Cw g| + 1) * (1 + (Kg_ls g : ℝ)) ^ kw g
  have hCg_nn : ∀ g, 0 ≤ C_g g := fun _ ↦ by positivity
  refine @effectiveDegreesOfFreedom_adaGroupLasso_of_ae_reg n G nGroup X hX μ σ hσ γ hγ
    wMag wDeriv hw_nonneg hw_deriv
    (fun y ↦ WithLp.toLp 2 (groupLassoEst X y.ofLp γ (wFun y.ofLp))) hβ_lip hfit_le
    Set.univ isOpen_univ (Eventually.of_forall fun _ ↦ Set.mem_univ _)
    (fun y _ ↦ by rw [WithLp.ofLp_toLp, adaGroupLassoEst_apply]) (∑ g : Fin G, C_g g)
    (Finset.sum_nonneg fun g _ ↦ hCg_nn g) K ?_
  filter_upwards [ae_groupSlice_ols_ne_zero hX μ hσ] with y hy_LS g hg
  have hr_pos : 0 < vecNorm (groupSlice (multipleOlsEstimate X y.ofLp) g) :=
    vecNorm_pos_iff.mpr (hy_LS g (Nat.pos_of_ne_zero fun h0 ↦
      mem_groupActiveSet_iff.mp hg (funext fun k ↦ Fin.elim0 (h0 ▸ k))))
  have hr_le : vecNorm (groupSlice (multipleOlsEstimate X y.ofLp) g) ≤
      (1 + (Kg_ls g : ℝ)) * (1 + ‖y‖) := by
    have hdist := (hKg_ls g).dist_le_mul y 0
    have hm0 : multipleOlsEstimate X (0 : Fin n → ℝ) = 0 := by
      simp only [multipleOlsEstimate_def, Matrix.mulVec_zero]
    rw [Real.dist_eq, groupOlsEuclidNorm, groupOlsEuclidNorm, WithLp.ofLp_zero, hm0,
      groupSlice_zero, vecNorm_zero, sub_zero, abs_of_nonneg (vecNorm_nonneg _),
      dist_zero_right] at hdist
    nlinarith [norm_nonneg y, NNReal.coe_nonneg (Kg_ls g)]
  have h1p : (1 + ‖y‖) ^ kw g ≤ 2 ^ kw g * (1 + ‖y‖ ^ K) := by
    have hmax : (max 1 ‖y‖) ^ kw g ≤ 1 + ‖y‖ ^ K := by
      rcases le_or_gt ‖y‖ 1 with h1 | h1
      · rw [max_eq_left h1, one_pow]; linarith [pow_nonneg (norm_nonneg y) K]
      · rw [max_eq_right h1.le]
        linarith [pow_le_pow_right₀ h1.le (Finset.le_sup (f := kw) (Finset.mem_univ g))]
    calc (1 + ‖y‖) ^ kw g ≤ (2 * max 1 ‖y‖) ^ kw g :=
          pow_le_pow_left₀ (by positivity) (by linarith [le_max_left 1 ‖y‖, le_max_right 1 ‖y‖]) _
      _ = 2 ^ kw g * (max 1 ‖y‖) ^ kw g := mul_pow _ _ _
      _ ≤ 2 ^ kw g * (1 + ‖y‖ ^ K) := mul_le_mul_of_nonneg_left hmax (by positivity)
  have hpow_r : vecNorm (groupSlice (multipleOlsEstimate X y.ofLp) g) ^ kw g ≤
      2 ^ kw g * (1 + (Kg_ls g : ℝ)) ^ kw g * (1 + ‖y‖ ^ K) :=
    ((pow_le_pow_left₀ hr_pos.le hr_le (kw g)).trans_eq (mul_pow _ _ _)).trans
      ((mul_le_mul_of_nonneg_left h1p (by positivity)).trans_eq (by ring))
  have hone_le : (1 : ℝ) ≤ 2 ^ kw g * (1 + (Kg_ls g : ℝ)) ^ kw g * (1 + ‖y‖ ^ K) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (by linarith [NNReal.coe_nonneg (Kg_ls g)])))
      (by linarith [pow_nonneg (norm_nonneg y) K])
  have h1r : 1 + vecNorm (groupSlice (multipleOlsEstimate X y.ofLp) g) ^ kw g ≤
      2 ^ (kw g + 1) * (1 + (Kg_ls g : ℝ)) ^ kw g * (1 + ‖y‖ ^ K) := by rw [pow_succ']; linarith
  have hcw : Cw g * (1 + vecNorm (groupSlice (multipleOlsEstimate X y.ofLp) g) ^ kw g) ≤
      (|Cw g| + 1) * (2 ^ (kw g + 1) * (1 + (Kg_ls g : ℝ)) ^ kw g * (1 + ‖y‖ ^ K)) :=
    mul_le_mul (by linarith [le_abs_self (Cw g)]) h1r (by positivity) (by positivity)
  have hw_g : |wDeriv g (vecNorm (groupSlice (multipleOlsEstimate X y.ofLp) g))| ≤
      C_g g * (1 + ‖y‖ ^ K) :=
    ((hCw g _ hr_pos).trans hcw).trans_eq (by dsimp [C_g]; ring)
  exact hw_g.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun k _ ↦ hCg_nn k) (Finset.mem_univ g)) (by positivity))

/-- Under an orthonormal design `gramMatrix X = 1`, `adaGroupLassoDofEst` simplifies to
`trace ((I_n + γ X_S Π_S X_Sᵀ)⁻¹ (X_S X_Sᵀ - γ X_S Φ_S X_Sᵀ))`. -/
theorem adaGroupLassoDofEst_of_orthonormal {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hortho : gramMatrix X = 1) (wMag wDeriv : Fin G → ℝ → ℝ) (γ : ℝ) (y : Fin n → ℝ) :
    let wFun : (Fin n → ℝ) → (Fin G → ℝ) :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
    let βLS := multipleOlsEstimate X y; let βhat := adaGroupLassoEst X wFun γ y
    let S := groupActiveSet βhat; let X_S := groupActiveDesign X S
    adaGroupLassoDofEst X wMag wDeriv γ y =
      (((1 : Matrix (Fin n) (Fin n) ℝ) +
          γ • (X_S * groupPiMatrix (wFun y) βhat S * X_Sᵀ))⁻¹ *
        (X_S * X_Sᵀ - γ • (X_S * groupPhiMatrix wDeriv βhat βLS S * X_Sᵀ))).trace := by
  intro wFun βLS βhat S X_S
  rw [adaGroupLassoDofEst_def]; dsimp only
  rw [groupShrinkMatrix_of_orthonormal hortho, groupHatMatrix_of_orthonormal hortho,
    groupAdaptMatrix_of_orthonormal hortho]

/-- **Theorem 6 (Gaussian Stein Unbiasedness, Orthonormal Design)**
(`\label{th:df_adaglasso_general_weights}`): under `gramMatrix X = 1`, `0 < σ`, `0 ≤ γ`, and
locally Lipschitz group magnitude weights differentiable on `(0, ∞)` with polynomial derivative
growth, `effectiveDegreesOfFreedom` equals the Gaussian expectation of the simplified orthonormal
trace formula. -/
theorem thm_df_adaglasso_ortho_general_weights_unbiased
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} (hortho : gramMatrix X = 1)
    (β₀ : GroupIdx nGroup → ℝ) {σ : ℝ} (hσ : 0 < σ) {γ : ℝ} (hγ : 0 ≤ γ)
    {wMag wDeriv : Fin G → ℝ → ℝ} (hw_nonneg : ∀ g r, 0 ≤ r → 0 ≤ wMag g r)
    (hw_lip : ∀ g : Fin G, LocallyLipschitz (fun t : ℝ ↦ wMag g |t|))
    (hw_deriv : ∀ g : Fin G, ∀ r > 0, HasDerivAt (wMag g) (wDeriv g r) r)
    (hw_growth : ∀ g : Fin G, ∃ Cw : ℝ, ∃ kw : ℕ, ∀ r > 0, |wDeriv g r| ≤ Cw * (1 + r ^ kw)) :
    let μ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (X *ᵥ β₀)
    let wFun : (Fin n → ℝ) → (Fin G → ℝ) :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
    effectiveDegreesOfFreedom μ σ
      (fun y ↦ WithLp.toLp 2 (adaGroupLassoFitted X wFun γ y.ofLp)) =
      ∫ y, (let βLS := multipleOlsEstimate X y.ofLp
            let βhat := adaGroupLassoEst X wFun γ y.ofLp
            let S := groupActiveSet βhat; let X_S := groupActiveDesign X S
            (((1 : Matrix (Fin n) (Fin n) ℝ) +
                γ • (X_S * groupPiMatrix (wFun y.ofLp) βhat S * X_Sᵀ))⁻¹ *
              (X_S * X_Sᵀ - γ • (X_S * groupPhiMatrix wDeriv βhat βLS S * X_Sᵀ))).trace)
        ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  intro μ wFun
  rw [thm_df_adaglasso_general_weights_unbiased (injective_of_gramMatrix_eq_one_ag hortho)
    β₀ hσ hγ hw_nonneg hw_lip hw_deriv hw_growth]
  exact integral_congr_ae (Eventually.of_forall fun y ↦
    adaGroupLassoDofEst_of_orthonormal hortho wMag wDeriv γ y.ofLp)

end Theorem6Unbiased

end Papers.arxiv_2511_21595
