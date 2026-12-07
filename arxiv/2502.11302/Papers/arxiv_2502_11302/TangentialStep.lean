module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank E. Curtis, Shima Dezfulian, Andreas
   Waechter, "An interior-point algorithm for continuous nonlinearly constrained optimization
   with noisy function and derivative evaluations", arXiv:2502.11302 (v1),
   https://arxiv.org/abs/2502.11302, DOI: https://doi.org/10.1007/s10107-026-02433-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11302.NoiseLevel

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Tangential-Step, Full-Step, and Dual-Residual Perturbation Bounds (`arxiv-2502.11302`)

Formalizes `Lemma 4.9`, `Corollary 4.1`, the uniform
dual-residual bound (`body.tex:249`), zero-noise limits, and `exists_tangentialStep_witness_fin2`,
established **without** `AssumptionNoiseLevel` via `l2_opNorm_obliqueComplProj_sub_le`.

## Main declarations

- Explicit bounds: `epsUFormula`, `epsUFormula_def`, `epsUFormula_nonneg`, `epsUFormula_pos`,
  `epsDFormula`, `epsDFormula_def`, `epsDFormula_nonneg`, `epsDFormula_pos`.
- Uniform bounds & dual residuals: `l2_opNorm_obliqueComplProj_sub_le_of_bounds`,
  `norm_uBar_sub_u_le`, `exists_ub_epsku`, `norm_dBar_sub_d_le`, `exists_ub_epskd`,
  `dual_res_diff_le`, `exists_dual_res_diff_le`.
- Zero-noise limits & witness: `tendsto_epsUFormula_zero`, `tendsto_epsUFormula_zero_within`,
  `tendsto_epsDFormula_zero`, `tendsto_epsDFormula_zero_within`,
  `exists_tangentialStep_witness_fin2`.

## Source correspondence

* `body.tex`, `body.tex:249, 580-656` (`Lemma 4.9`,
  `Corollary 4.1`, `Eq. (39)`, `Eq. (42)`).

## Formalization notes

* Formalization Note 4 (part 2, `body.tex:627-631`): replaces false vanishing of `‖P̄_k‖` with
  uniform bounds not requiring `AssumptionNoiseLevel`.
-/

public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2502_11302

noncomputable section

section TangentialHelpers

private lemma norm_le_add_of_sub_le {E : Type*} [NormedAddCommGroup E] {a b : E} {M δ : ℝ}
    (hb : ‖b‖ ≤ M) (h : ‖b - a‖ ≤ δ) : ‖a‖ ≤ M + δ := by
  have h1 := norm_le_norm_sub_add a b; rw [norm_sub_rev] at h1; linarith only [h1, hb, h]
private lemma l2_opNorm_transpose_eq {m p : Type*} [Fintype m] [DecidableEq m] [Fintype p]
    [DecidableEq p] (A : Matrix m p ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

end TangentialHelpers

/-! ### 5. Tangential-Step, Full-Step, and Dual-Residual Bounds Without `AssumptionNoiseLevel` -/

section TangentialStepBounds
variable {n q : ℕ}
section Formula
variable (ω cISup sSup gSup JSup κW lam σΓ σBarJ σJ epsC epsG epsJ : ℝ)
/-- Explicit continuous upper bound on `‖ū_k - u_k‖` (`Lemma 4.9`) without
`AssumptionNoiseLevel`. -/
def epsUFormula : ℝ :=
  let κΓBar := κW + lam * JSup ^ 2; let κΓ := κW + lam * (JSup + epsJ) ^ 2
  let pBarB := 1 + σΓ⁻¹ * JSup * (κΓBar * σBarJ * JSup)
  let pB := 1 + σΓ⁻¹ * (JSup + epsJ) * (κΓ * σJ * (JSup + epsJ))
  let gErr := lam * σΓ ^ (-2 : ℤ) * (epsJ * (epsJ + 2 * JSup))
  let rhs := gSup + epsG + κW * ω * (JSup + epsJ) * (cISup + sSup + epsC)
  (pBarB * (κΓ * σJ * (JSup + epsJ)) * (σΓ⁻¹ * epsJ + gErr * JSup) +
    (σΓ⁻¹ * JSup * (κΓBar * σBarJ)) * pB * epsJ) * (σΓ⁻¹ * rhs) +
    pBarB * (gErr * rhs + σΓ⁻¹ * (epsG + κW * epsVFormula ω cISup sSup JSup σBarJ σJ epsC epsJ))
/-- Definitional equation for `epsUFormula`. -/
theorem epsUFormula_def :
    epsUFormula ω cISup sSup gSup JSup κW lam σΓ σBarJ σJ epsC epsG epsJ =
      let κΓBar := κW + lam * JSup ^ 2; let κΓ := κW + lam * (JSup + epsJ) ^ 2
      let pBarB := 1 + σΓ⁻¹ * JSup * (κΓBar * σBarJ * JSup)
      let pB := 1 + σΓ⁻¹ * (JSup + epsJ) * (κΓ * σJ * (JSup + epsJ))
      let gErr := lam * σΓ ^ (-2 : ℤ) * (epsJ * (epsJ + 2 * JSup))
      let rhs := gSup + epsG + κW * ω * (JSup + epsJ) * (cISup + sSup + epsC)
      (pBarB * (κΓ * σJ * (JSup + epsJ)) * (σΓ⁻¹ * epsJ + gErr * JSup) +
        (σΓ⁻¹ * JSup * (κΓBar * σBarJ)) * pB * epsJ) * (σΓ⁻¹ * rhs) +
        pBarB * (gErr * rhs +
          σΓ⁻¹ * (epsG + κW * epsVFormula ω cISup sSup JSup σBarJ σJ epsC epsJ)) := by rfl
/-- Explicit continuous upper bound on `‖d̄_k - d_k‖` (`Corollary 4.1`). -/
def epsDFormula : ℝ := epsVFormula ω cISup sSup JSup σBarJ σJ epsC epsJ +
  epsUFormula ω cISup sSup gSup JSup κW lam σΓ σBarJ σJ epsC epsG epsJ
/-- Definitional equation for `epsDFormula`. -/
theorem epsDFormula_def :
    epsDFormula ω cISup sSup gSup JSup κW lam σΓ σBarJ σJ epsC epsG epsJ =
      epsVFormula ω cISup sSup JSup σBarJ σJ epsC epsJ +
        epsUFormula ω cISup sSup gSup JSup κW lam σΓ σBarJ σJ epsC epsG epsJ := by rfl
end Formula
section FormulaBounds
variable {ω cISup sSup gSup JSup κW lam σΓ σBarJ σJ epsC epsG epsJ : ℝ}
/-- Nonnegativity of `epsUFormula` under nonnegative parameters. -/
theorem epsUFormula_nonneg (hω : 0 ≤ ω) (hc : 0 ≤ cISup) (hs : 0 ≤ sSup) (hg : 0 ≤ gSup)
    (hJ : 0 ≤ JSup) (hκW : 0 ≤ κW) (hlam : 0 ≤ lam) (hσΓ : 0 ≤ σΓ) (hσBarJ : 0 ≤ σBarJ)
    (hσJ : 0 ≤ σJ) (hC : 0 ≤ epsC) (hG : 0 ≤ epsG) (hE : 0 ≤ epsJ) :
    0 ≤ epsUFormula ω cISup sSup gSup JSup κW lam σΓ σBarJ σJ epsC epsG epsJ := by
  rw [epsUFormula_def]; have h1 : 0 ≤ σΓ⁻¹ := inv_nonneg.mpr hσΓ
  have h2 : 0 ≤ σΓ ^ (-2 : ℤ) := zpow_nonneg hσΓ (-2)
  have h3 := epsVFormula_nonneg (σBarJ := σBarJ) (σJ := σJ) hω hc hs hJ hC hE; positivity
/-- Strict positivity of `epsUFormula` when `0 < σΓ` and `0 < epsG`. -/
theorem epsUFormula_pos (hω : 0 ≤ ω) (hc : 0 ≤ cISup) (hs : 0 ≤ sSup) (hg : 0 ≤ gSup)
    (hJ : 0 ≤ JSup) (hκW : 0 ≤ κW) (hlam : 0 ≤ lam) (hσΓ : 0 < σΓ) (hσBarJ : 0 ≤ σBarJ)
    (hσJ : 0 ≤ σJ) (hC : 0 ≤ epsC) (hG : 0 < epsG) (hE : 0 ≤ epsJ) :
    0 < epsUFormula ω cISup sSup gSup JSup κW lam σΓ σBarJ σJ epsC epsG epsJ := by
  rw [epsUFormula_def]; dsimp only; have h1 : 0 < σΓ⁻¹ := inv_pos.mpr hσΓ
  have h2 : 0 ≤ σΓ ^ (-2 : ℤ) := zpow_nonneg hσΓ.le (-2)
  have h3 := epsVFormula_nonneg (σBarJ := σBarJ) (σJ := σJ) hω hc hs hJ hC hE
  have hpBar : 1 ≤ 1 + σΓ⁻¹ * JSup * ((κW + lam * JSup ^ 2) * σBarJ * JSup) :=
    le_add_of_nonneg_right (by positivity)
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (by positivity))
    (mul_pos (lt_of_lt_of_le zero_lt_one hpBar) (by positivity))
/-- Nonnegativity of `epsDFormula` under nonnegative parameters. -/
theorem epsDFormula_nonneg (hω : 0 ≤ ω) (hc : 0 ≤ cISup) (hs : 0 ≤ sSup) (hg : 0 ≤ gSup)
    (hJ : 0 ≤ JSup) (hκW : 0 ≤ κW) (hlam : 0 ≤ lam) (hσΓ : 0 ≤ σΓ) (hσBarJ : 0 ≤ σBarJ)
    (hσJ : 0 ≤ σJ) (hC : 0 ≤ epsC) (hG : 0 ≤ epsG) (hE : 0 ≤ epsJ) :
    0 ≤ epsDFormula ω cISup sSup gSup JSup κW lam σΓ σBarJ σJ epsC epsG epsJ :=
  add_nonneg (epsVFormula_nonneg hω hc hs hJ hC hE)
    (epsUFormula_nonneg hω hc hs hg hJ hκW hlam hσΓ hσBarJ hσJ hC hG hE)
/-- Strict positivity of `epsDFormula` when `0 < σΓ` and `0 < epsG`. -/
theorem epsDFormula_pos (hω : 0 ≤ ω) (hc : 0 ≤ cISup) (hs : 0 ≤ sSup) (hg : 0 ≤ gSup)
    (hJ : 0 ≤ JSup) (hκW : 0 ≤ κW) (hlam : 0 ≤ lam) (hσΓ : 0 < σΓ) (hσBarJ : 0 ≤ σBarJ)
    (hσJ : 0 ≤ σJ) (hC : 0 ≤ epsC) (hG : 0 < epsG) (hE : 0 ≤ epsJ) :
    0 < epsDFormula ω cISup sSup gSup JSup κW lam σΓ σBarJ σJ epsC epsG epsJ :=
  add_pos_of_nonneg_of_pos (epsVFormula_nonneg hω hc hs hJ hC hE)
    (epsUFormula_pos hω hc hs hg hJ hκW hlam hσΓ hσBarJ hσJ hC hG hE)
end FormulaBounds

private lemma l2_opNorm_obliqueComplProj_le_of_bounds
    {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ} {Γ : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
    {MJ MΓ σG σΓ : ℝ} (hMJ : 0 ≤ MJ) (hMΓ : 0 ≤ MΓ) (hσG : 0 ≤ σG) (hσΓinv : 0 ≤ σΓ⁻¹)
    (hΓ_pd : Γ.PosDef) (hJJ_pd : (J * Jᵀ).PosDef) (hJ_le : ‖J‖ ≤ MJ) (hΓ_le : ‖Γ‖ ≤ MΓ)
    (hΓ_inv : ‖Γ⁻¹‖ ≤ σΓ⁻¹) (hJJ_inv : ‖(J * Jᵀ)⁻¹‖ ≤ σG) :
    ‖Matrix.obliqueComplProj J (Γ⁻¹ * Jᵀ)‖ ≤ 1 + σΓ⁻¹ * MJ * (MΓ * σG * MJ) := by
  rw [Matrix.obliqueComplProj_def, Matrix.obliqueRangeProj_def]
  have hB : ‖Γ⁻¹ * Jᵀ‖ ≤ σΓ⁻¹ * MJ := (Matrix.l2_opNorm_mul _ _).trans <| by
    rw [l2_opNorm_transpose_eq]; exact mul_le_mul hΓ_inv hJ_le (norm_nonneg _) hσΓinv
  have hS : ‖(J * (Γ⁻¹ * Jᵀ))⁻¹‖ ≤ MΓ * σG := by
    rw [← Matrix.mul_assoc]; exact (hΓ_pd.l2_opNorm_inv_mul_inv_transpose_le hJJ_pd).trans
      (mul_le_mul hΓ_le hJJ_inv (norm_nonneg _) hMΓ)
  have h2 : ‖Γ⁻¹ * Jᵀ * (J * (Γ⁻¹ * Jᵀ))⁻¹ * J‖ ≤ σΓ⁻¹ * MJ * (MΓ * σG * MJ) := by
    rw [Matrix.mul_assoc (Γ⁻¹ * Jᵀ)]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hB ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul hS hJ_le (norm_nonneg _) (mul_nonneg hMΓ hσG))) (norm_nonneg _) (by positivity))
  exact (norm_sub_le _ _).trans (add_le_add Matrix.l2_opNorm_one_le h2)

/-- Unconditional oblique projector perturbation bound (`body.tex:605-611`) without
`AssumptionNoiseLevel`. -/
theorem l2_opNorm_obliqueComplProj_sub_le_of_bounds {W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
    {J JBar : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ} {JSup κW lam σΓ σBarJ σJ epsJ : ℝ}
    (hJSup : 0 ≤ JSup) (hκW : 0 ≤ κW) (hlam : 0 ≤ lam) (hσΓ : 0 < σΓ)
    (hσBarJ : 0 ≤ σBarJ) (hσJ : 0 ≤ σJ) (hepsJ : 0 ≤ epsJ)
    (hW : ‖W‖ ≤ κW) (hJBar : ‖JBar‖ ≤ JSup) (hJ_err : ‖JBar - J‖ ≤ epsJ)
    (hΓ_pd : (gammaMat W lam J).PosDef) (hΓBar_pd : (gammaMat W lam JBar).PosDef)
    (hJJ_pd : (J * Jᵀ).PosDef) (hJJBar_pd : (JBar * JBarᵀ).PosDef)
    (hΓ_inv : ‖(gammaMat W lam J)⁻¹‖ ≤ σΓ⁻¹) (hΓBar_inv : ‖(gammaMat W lam JBar)⁻¹‖ ≤ σΓ⁻¹)
    (hJJ_inv : ‖(J * Jᵀ)⁻¹‖ ≤ σJ) (hJJBar_inv : ‖(JBar * JBarᵀ)⁻¹‖ ≤ σBarJ) :
    let Γ := gammaMat W lam J; let ΓBar := gammaMat W lam JBar
    let κΓBar := κW + lam * JSup ^ 2; let κΓ := κW + lam * (JSup + epsJ) ^ 2
    let pBarBound := 1 + σΓ⁻¹ * JSup * (κΓBar * σBarJ * JSup)
    let pBound := 1 + σΓ⁻¹ * (JSup + epsJ) * (κΓ * σJ * (JSup + epsJ))
    let bDiffErr := σΓ⁻¹ * epsJ + lam * σΓ ^ (-2 : ℤ) * (epsJ * (epsJ + 2 * JSup)) * JSup
    ‖Matrix.obliqueComplProj J (Γ⁻¹ * Jᵀ) - Matrix.obliqueComplProj JBar (ΓBar⁻¹ * JBarᵀ)‖ ≤
      pBarBound * (κΓ * σJ * (JSup + epsJ)) * bDiffErr +
        (σΓ⁻¹ * JSup * (κΓBar * σBarJ)) * pBound * epsJ := by
  dsimp only; let Γ := gammaMat W lam J; let ΓBar := gammaMat W lam JBar
  let κΓBar := κW + lam * JSup ^ 2; let κΓ := κW + lam * (JSup + epsJ) ^ 2
  have hJ_le := norm_le_add_of_sub_le hJBar hJ_err
  have hκΓBar_nn : 0 ≤ κΓBar := by positivity
  have hκΓ_nn : 0 ≤ κΓ := by positivity
  have hΓ_le : ‖Γ‖ ≤ κΓ := (l2_opNorm_gammaMat_le W lam J).trans <| by
    rw [abs_of_nonneg hlam]; exact add_le_add hW
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hJ_le 2) hlam)
  have hΓBar_le : ‖ΓBar‖ ≤ κΓBar := (l2_opNorm_gammaMat_le W lam JBar).trans <| by
    rw [abs_of_nonneg hlam]; exact add_le_add hW
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hJBar 2) hlam)
  have hAB : IsUnit (J * (Γ⁻¹ * Jᵀ)) := by
    simpa only [Matrix.mul_assoc] using (hΓ_pd.posDef_mul_inv_mul_transpose hJJ_pd).isUnit
  have hABBar : IsUnit (JBar * (ΓBar⁻¹ * JBarᵀ)) := by
    simpa only [Matrix.mul_assoc] using (hΓBar_pd.posDef_mul_inv_mul_transpose hJJBar_pd).isUnit
  have hPBar := l2_opNorm_obliqueComplProj_le_of_bounds hJSup hκΓBar_nn hσBarJ
    (inv_nonneg.mpr hσΓ.le) hΓBar_pd hJJBar_pd hJBar hΓBar_le hΓBar_inv hJJBar_inv
  have hP := l2_opNorm_obliqueComplProj_le_of_bounds (add_nonneg hJSup hepsJ) hκΓ_nn hσJ
    (inv_nonneg.mpr hσΓ.le) hΓ_pd hJJ_pd hJ_le hΓ_le hΓ_inv hJJ_inv
  have hinvA : ‖(J * (Γ⁻¹ * Jᵀ))⁻¹ * J‖ ≤ κΓ * σJ * (JSup + epsJ) :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (by
      rw [← Matrix.mul_assoc]; exact (hΓ_pd.l2_opNorm_inv_mul_inv_transpose_le hJJ_pd).trans
        (mul_le_mul hΓ_le hJJ_inv (norm_nonneg _) hκΓ_nn)) hJ_le (norm_nonneg _) (by positivity))
  have hBBar_inv : ‖ΓBar⁻¹ * JBarᵀ * (JBar * (ΓBar⁻¹ * JBarᵀ))⁻¹‖ ≤
      σΓ⁻¹ * JSup * (κΓBar * σBarJ) :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans <| by
      rw [l2_opNorm_transpose_eq]
      exact mul_le_mul hΓBar_inv hJBar (norm_nonneg _) (inv_nonneg.mpr hσΓ.le)) (by
      rw [← Matrix.mul_assoc]; exact (hΓBar_pd.l2_opNorm_inv_mul_inv_transpose_le hJJBar_pd).trans
        (mul_le_mul hΓBar_le hJJBar_inv (norm_nonneg _) hκΓBar_nn)) (norm_nonneg _) (by positivity))
  have hB_diff := l2_opNorm_inv_mul_transpose_sub_le hlam hσΓ hΓ_pd hΓBar_pd hΓ_inv hΓBar_inv
    hJBar hJ_err
  have hσΓ_zpow : 0 ≤ σΓ ^ (-2 : ℤ) := zpow_nonneg hσΓ.le (-2)
  exact (Matrix.l2_opNorm_obliqueComplProj_sub_le hAB hABBar).trans (add_le_add
    (mul_le_mul (mul_le_mul hPBar hinvA (norm_nonneg _) (by positivity)) hB_diff
      (norm_nonneg _) (by positivity))
    (by rw [norm_sub_rev J JBar]; exact mul_le_mul
          (mul_le_mul hBBar_inv hP (norm_nonneg _) (by positivity)) hJ_err (norm_nonneg _)
          (by positivity)))
private lemma norm_proj_mul_sub_le {m : Type*} [Fintype m] [DecidableEq m]
    {P₁ P₂ : Matrix m m ℝ} {x₁ x₂ : EuclideanSpace ℝ m} {pD pB rN rD : ℝ} (hpD : ‖P₁ - P₂‖ ≤ pD)
    (hpB : ‖P₂‖ ≤ pB) (hrN : ‖x₁‖ ≤ rN) (hrD : ‖x₁ - x₂‖ ≤ rD) (hpD_nn : 0 ≤ pD)
    (hpB_nn : 0 ≤ pB) :
    ‖-(P₂.toEuclideanLin x₂) - -(P₁.toEuclideanLin x₁)‖ ≤ pD * rN + pB * rD := by
  rw [show -(P₂.toEuclideanLin x₂) - -(P₁.toEuclideanLin x₁) =
    (P₁ - P₂).toEuclideanLin x₁ + P₂.toEuclideanLin (x₁ - x₂) by
    rw [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply, map_sub]; abel]
  exact (norm_add_le _ _).trans (add_le_add
    ((Matrix.l2_opNorm_mulVec (P₁ - P₂) x₁).trans (mul_le_mul hpD hrN (norm_nonneg _) hpD_nn))
    ((Matrix.l2_opNorm_mulVec P₂ (x₁ - x₂)).trans (mul_le_mul hpB hrD (norm_nonneg _) hpB_nn)))
private lemma norm_dual_res_sub_le {W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
    {J JBar : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
    {g gBar v vBar d dBar : EuclideanSpace ℝ (Fin n ⊕ Fin q)} {y yBar : EuclideanSpace ℝ (Fin q)}
    (hsol : IsPerturbedNewtonSol W J g v d y)
    (hsolBar : IsPerturbedNewtonSol W JBar gBar vBar dBar yBar) :
    ‖(gBar + JBarᵀ.toEuclideanLin yBar) - (g + Jᵀ.toEuclideanLin y)‖ ≤ ‖W‖ * ‖dBar - d‖ := by
  have h1 : g + Jᵀ.toEuclideanLin y = -(W.toEuclideanLin d) := by
    have hs := hsol.1; calc _ = -(-g) + Jᵀ.toEuclideanLin y := by rw [neg_neg]
      _ = -(W.toEuclideanLin d + Jᵀ.toEuclideanLin y) + Jᵀ.toEuclideanLin y := by rw [← hs]
      _ = -(W.toEuclideanLin d) := by abel
  have h2 : gBar + JBarᵀ.toEuclideanLin yBar = -(W.toEuclideanLin dBar) := by
    have hs := hsolBar.1; calc _ = -(-gBar) + JBarᵀ.toEuclideanLin yBar := by rw [neg_neg]
      _ = -(W.toEuclideanLin dBar + JBarᵀ.toEuclideanLin yBar) + JBarᵀ.toEuclideanLin yBar := by
          rw [← hs]
      _ = -(W.toEuclideanLin dBar) := by abel
  rw [h2, h1, sub_neg_eq_add, neg_add_eq_sub, ← map_sub, ← neg_sub, map_neg, norm_neg]
  exact Matrix.l2_opNorm_mulVec W (dBar - d)
private lemma norm_uBar_sub_u_le_of_bounds {P : NlpProblem n q} {O : NoisyOracle n q}
    {ε : NoiseBounds} {X : Set (EuclideanSpace ℝ (Fin n))}
    {zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    {WSeq : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
    (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    {μ ω cISup sSup gSup JSup κW lam σΓ σBarJ σJ : ℝ} (hω : 0 < ω) (hJ_pos : 0 < JSup)
    (hκW_pos : 0 < κW) (hlam_nn : 0 ≤ lam) (hσΓ_pos : 0 < σΓ) (hσBarJ_pos : 0 < σBarJ)
    (hσJ_pos : 0 < σJ) (hcI : ∀ x ∈ X, ‖P.cBarI x‖ ≤ cISup) (hs : ∀ k, ‖primalS (zSeq k)‖ ≤ sSup)
    (hg : ∀ k, ‖P.trueBarrierGrad μ (zSeq k)‖ ≤ gSup)
    (hJ : ∀ k, ‖P.trueBarrierJac (zSeq k)‖ ≤ JSup) (hκW : ∀ k, ‖WSeq k‖ ≤ κW) {k : ℕ}
    {v u vBar uBar : EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    (hv : IsNormalTRStep (O.barrierJac (zSeq k)) (O.barrierCon (zSeq k)) ω v)
    (hvBar : IsNormalTRStep (P.trueBarrierJac (zSeq k)) (P.trueBarrierCon (zSeq k)) ω vBar)
    (hΓ_pd : (gammaMat (WSeq k) lam (O.barrierJac (zSeq k))).PosDef)
    (hΓBar_pd : (gammaMat (WSeq k) lam (P.trueBarrierJac (zSeq k))).PosDef)
    (hΓ_inv : ‖(gammaMat (WSeq k) lam (O.barrierJac (zSeq k)))⁻¹‖ ≤ σΓ⁻¹)
    (hΓBar_inv : ‖(gammaMat (WSeq k) lam (P.trueBarrierJac (zSeq k)))⁻¹‖ ≤ σΓ⁻¹)
    (hJJ_pd : (O.barrierJac (zSeq k) * (O.barrierJac (zSeq k))ᵀ).PosDef)
    (hJJBar_pd : (P.trueBarrierJac (zSeq k) * (P.trueBarrierJac (zSeq k))ᵀ).PosDef)
    (hJJ_inv : ‖(O.barrierJac (zSeq k) * (O.barrierJac (zSeq k))ᵀ)⁻¹‖ ≤ σJ)
    (hJJBar_inv : ‖(P.trueBarrierJac (zSeq k) * (P.trueBarrierJac (zSeq k))ᵀ)⁻¹‖ ≤ σBarJ)
    (hu_eq : u = -(Matrix.obliqueComplProj (O.barrierJac (zSeq k))
      ((gammaMat (WSeq k) lam (O.barrierJac (zSeq k)))⁻¹ * (O.barrierJac (zSeq k))ᵀ)).toEuclideanLin
      ((gammaMat (WSeq k) lam (O.barrierJac (zSeq k)))⁻¹.toEuclideanLin
        (O.barrierGrad μ (zSeq k) + (WSeq k).toEuclideanLin v)))
    (huBar_eq : uBar = -(Matrix.obliqueComplProj (P.trueBarrierJac (zSeq k))
      ((gammaMat (WSeq k) lam (P.trueBarrierJac (zSeq k)))⁻¹ *
        (P.trueBarrierJac (zSeq k))ᵀ)).toEuclideanLin
      ((gammaMat (WSeq k) lam (P.trueBarrierJac (zSeq k)))⁻¹.toEuclideanLin
        (P.trueBarrierGrad μ (zSeq k) + (WSeq k).toEuclideanLin vBar))) :
    ‖uBar - u‖ ≤ epsUFormula ω cISup sSup gSup JSup κW lam σΓ σBarJ σJ ε.epsC ε.epsG ε.epsJ := by
  let J := O.barrierJac (zSeq k); let JBar := P.trueBarrierJac (zSeq k)
  let c := O.barrierCon (zSeq k); let cBar := P.trueBarrierCon (zSeq k)
  let g := O.barrierGrad μ (zSeq k); let gBar := P.trueBarrierGrad μ (zSeq k)
  let Γ := gammaMat (WSeq k) lam J; let ΓBar := gammaMat (WSeq k) lam JBar
  let r := g + (WSeq k).toEuclideanLin v; let rBar := gBar + (WSeq k).toEuclideanLin vBar
  have hepsC := hErr.pos_noise.2.2.1.le; have hepsG := hErr.pos_noise.2.1.le
  have hepsJ := hErr.pos_noise.2.2.2.le
  have hcI_nn := (norm_nonneg _).trans (hcI _ (hErr.iter_mem k))
  have hs_nn := (norm_nonneg _).trans (hs k); have hg_nn := (norm_nonneg _).trans (hg k)
  have hσΓ_zpow : 0 ≤ σΓ ^ (-2 : ℤ) := zpow_nonneg hσΓ_pos.le (-2)
  have hcBar_le : ‖cBar‖ ≤ cISup + sSup := by
    rw [show cBar = P.trueBarrierCon (zSeq k) from rfl, NlpProblem.trueBarrierCon_def]
    exact (norm_add_le _ _).trans (add_le_add (hcI _ (hErr.iter_mem k)) (hs k))
  have hc_le := norm_le_add_of_sub_le hcBar_le (hErr.barrierCon_error_le (hErr.iter_mem k))
  have hg_le := norm_le_add_of_sub_le (hg k) (hErr.barrierGrad_error_le μ (hErr.iter_mem k))
  have hJ_le := norm_le_add_of_sub_le (hJ k) (hErr.barrierJac_error_le (hErr.iter_mem k))
  have hv_le : ‖v‖ ≤ ω * (JSup + ε.epsJ) * (cISup + sSup + ε.epsC) := by
    have hJc : ‖Jᵀ.toEuclideanLin c‖ ≤ (JSup + ε.epsJ) * (cISup + sSup + ε.epsC) :=
      (Matrix.l2_opNorm_mulVec Jᵀ c).trans <| by
        rw [l2_opNorm_transpose_eq]; exact mul_le_mul hJ_le hc_le (norm_nonneg _) (by positivity)
    exact hv.norm_le.trans ((mul_le_mul_of_nonneg_left hJc hω.le).trans_eq (by ring))
  have hr_le : ‖r‖ ≤ gSup + ε.epsG + κW * ω * (JSup + ε.epsJ) * (cISup + sSup + ε.epsC) :=
    (norm_add_le g _).trans (add_le_add hg_le ((Matrix.l2_opNorm_mulVec (WSeq k) v).trans <|
      (mul_le_mul (hκW k) hv_le (norm_nonneg _) hκW_pos.le).trans_eq (by ring)))
  have hΓr_norm : ‖Γ⁻¹.toEuclideanLin r‖ ≤
      σΓ⁻¹ * (gSup + ε.epsG + κW * ω * (JSup + ε.epsJ) * (cISup + sSup + ε.epsC)) :=
    (Matrix.l2_opNorm_mulVec Γ⁻¹ r).trans (mul_le_mul hΓ_inv hr_le (norm_nonneg _) (by positivity))
  have hv_err := norm_vBar_sub_v_le_of_bounds (vSeq := fun _ ↦ v) (vBarSeq := fun _ ↦ vBar)
    hErr hω hcI hs hJ (hErr.iter_mem k) hv hvBar hJJ_pd hJJBar_pd hJJ_inv hJJBar_inv
  have hΓ_diff : ‖Γ⁻¹ - ΓBar⁻¹‖ ≤ lam * σΓ ^ (-2 : ℤ) * (ε.epsJ * (ε.epsJ + 2 * JSup)) :=
    (l2_opNorm_inv_gammaMat_sub_le hlam_nn hσΓ_pos hΓ_pd hΓBar_pd hΓ_inv hΓBar_inv
      (hErr.barrierJac_error_le (hErr.iter_mem k))).trans <| by
        calc _ ≤ lam * σΓ ^ (-2 : ℤ) * ε.epsJ * (ε.epsJ + 2 * JSup) := by gcongr; exact hJ k
          _ = _ := by ring
  have hΓr_diff : ‖Γ⁻¹.toEuclideanLin r - ΓBar⁻¹.toEuclideanLin rBar‖ ≤
      lam * σΓ ^ (-2 : ℤ) * (ε.epsJ * (ε.epsJ + 2 * JSup)) *
          (gSup + ε.epsG + κW * ω * (JSup + ε.epsJ) * (cISup + sSup + ε.epsC)) +
        σΓ⁻¹ * (ε.epsG + κW * epsVFormula ω cISup sSup JSup σBarJ σJ ε.epsC ε.epsJ) := by
    have hr_diff : ‖r - rBar‖ ≤
        ε.epsG + κW * epsVFormula ω cISup sSup JSup σBarJ σJ ε.epsC ε.epsJ := by
      rw [show r - rBar = (g - gBar) + (WSeq k).toEuclideanLin (v - vBar) by
        simp only [r, rBar, map_sub]; abel]
      exact (norm_add_le _ _).trans (add_le_add
        (by rw [norm_sub_rev]; exact hErr.barrierGrad_error_le μ (hErr.iter_mem k))
        ((Matrix.l2_opNorm_mulVec (WSeq k) (v - vBar)).trans
          (mul_le_mul (hκW k) (by rw [norm_sub_rev]; exact hv_err) (norm_nonneg _) hκW_pos.le)))
    rw [show Γ⁻¹.toEuclideanLin r - ΓBar⁻¹.toEuclideanLin rBar =
      (Γ⁻¹ - ΓBar⁻¹).toEuclideanLin r + ΓBar⁻¹.toEuclideanLin (r - rBar) by
      rw [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply, map_sub]; abel]
    exact (norm_add_le _ _).trans (add_le_add
      ((Matrix.l2_opNorm_mulVec (Γ⁻¹ - ΓBar⁻¹) r).trans (mul_le_mul hΓ_diff hr_le (norm_nonneg _)
        (by positivity)))
      ((Matrix.l2_opNorm_mulVec ΓBar⁻¹ (r - rBar)).trans (mul_le_mul hΓBar_inv hr_diff
        (norm_nonneg _) (by positivity))))
  have hP_diff := l2_opNorm_obliqueComplProj_sub_le_of_bounds hJ_pos.le hκW_pos.le hlam_nn hσΓ_pos
    hσBarJ_pos.le hσJ_pos.le hepsJ (hκW k) (hJ k) (hErr.barrierJac_error_le (hErr.iter_mem k))
    hΓ_pd hΓBar_pd hJJ_pd hJJBar_pd hΓ_inv hΓBar_inv hJJ_inv hJJBar_inv
  have hκΓBar_le : ‖ΓBar‖ ≤ κW + lam * JSup ^ 2 :=
    (l2_opNorm_gammaMat_le (WSeq k) lam JBar).trans <| by
      rw [abs_of_nonneg hlam_nn]; exact add_le_add (hκW k)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hJ k) 2) hlam_nn)
  have hPBar_le := l2_opNorm_obliqueComplProj_le_of_bounds hJ_pos.le (by positivity) hσBarJ_pos.le
    (inv_nonneg.mpr hσΓ_pos.le) hΓBar_pd hJJBar_pd (hJ k) hκΓBar_le hΓBar_inv hJJBar_inv
  rw [huBar_eq, hu_eq, epsUFormula_def]
  exact norm_proj_mul_sub_le hP_diff hPBar_le hΓr_norm hΓr_diff (by positivity) (by positivity)
private lemma algoRun_step_bounds {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds}
    {p : AlgoParams} {μ : ℝ} {y0 : EuclideanSpace ℝ (Fin q)} {X : Set (EuclideanSpace ℝ (Fin n))}
    {zSeq vSeq dSeq vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    {WSeq : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
    {ySeq yBarSeq : ℕ → EuclideanSpace ℝ (Fin q)} {tauSeq alphaMaxSeq alphaSeq tauBarSeq : ℕ → ℝ}
    (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hS : AssumptionSBounded zSeq)
    (hSig : AssumptionSigmaJ O ε zSeq) (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq
      tauSeq alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) :
    ∃ (kJ : ℕ) (cISup sSup gSup JSup κW lam σΓ σBarJ σJ : ℝ), 0 < cISup ∧ 0 < sSup ∧
      0 < gSup ∧ 0 < JSup ∧ 0 < κW ∧ 0 ≤ lam ∧ 0 < σΓ ∧ 0 < σBarJ ∧ 0 < σJ ∧ ∀ k, kJ ≤ k →
        ‖uBarSeq k - tangStep (dSeq k) (vSeq k)‖ ≤ epsUFormula p.omega cISup sSup gSup JSup κW lam
          σΓ σBarJ σJ ε.epsC ε.epsG ε.epsJ ∧ ‖dBarSeq k - dSeq k‖ ≤ epsDFormula p.omega cISup
          sSup gSup JSup κW lam σΓ σBarJ σJ ε.epsC ε.epsG ε.epsJ ∧
        ‖(P.trueBarrierGrad μ (zSeq k) +
            (P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (yBarSeq (k + 1))) -
          (O.barrierGrad μ (zSeq k) +
            (O.barrierJac (zSeq k))ᵀ.toEuclideanLin (ySeq (k + 1)))‖ ≤
          κW * epsDFormula p.omega cISup sSup gSup JSup κW lam σΓ σBarJ σJ
            ε.epsC ε.epsG ε.epsJ := by
  obtain ⟨cISup, hcI_pos, hcI⟩ := hErr.bdd_cBarI
  obtain ⟨sSup, hs_pos, hs⟩ := (AssumptionSBounded.def zSeq).mp hS
  obtain ⟨gSup, JSup, hg_pos, hJ_pos, hgJ⟩ := trueGrad_trueJac_bdd_of_assumptionSBounded hErr hS μ
  obtain ⟨_, kJ, _, σBarJ, σJ, _, hσB, hσJ, hkJ⟩ := sigmaJ_bounds_of_assumptionSigmaJ hErr hSig
  obtain ⟨κW, hκW_pos, hκW⟩ := hBnd.bdd_norm
  obtain ⟨lam, σΓ, hlam_nn, hσΓ_pos, hEq⟩ := equiv_u_lambda hErr hBnd hSig hRun
  refine ⟨kJ, cISup, sSup, gSup, JSup, κW, lam, σΓ, σBarJ, σJ,
    hcI_pos, hs_pos, hg_pos, hJ_pos, hκW_pos, hlam_nn, hσΓ_pos, hσB, hσJ, fun k hk ↦ ?_⟩
  obtain ⟨hΓ_pd, hΓB_pd, _, _, _, _, _, _, hΓ_i, hΓB_i, _, _, hu_eq, huB_eq⟩ := hEq k
  obtain ⟨_, _, hJJB_pd, hJJ_pd, hJJB_i, hJJ_i⟩ := hkJ k hk
  have hv := norm_vBar_sub_v_le_of_bounds hErr hRun.params_inRange.omega_pos hcI hs
    (fun j ↦ (hgJ j).2) (hErr.iter_mem k) (hRun.normal_step k) (hRun.normal_step_true k)
    hJJ_pd hJJB_pd hJJ_i hJJB_i
  have hu := norm_uBar_sub_u_le_of_bounds hErr hRun.params_inRange.omega_pos hJ_pos hκW_pos hlam_nn
    hσΓ_pos hσB hσJ hcI hs (fun j ↦ (hgJ j).1) (fun j ↦ (hgJ j).2) hκW (hRun.normal_step k)
    (hRun.normal_step_true k) hΓ_pd hΓB_pd hΓ_i hΓB_i hJJ_pd hJJB_pd hJJ_i hJJB_i hu_eq huB_eq
  have hd : ‖dBarSeq k - dSeq k‖ ≤
      epsDFormula p.omega cISup sSup gSup JSup κW lam σΓ σBarJ σJ ε.epsC ε.epsG ε.epsJ := by
    rw [show dBarSeq k - dSeq k = (vBarSeq k - vSeq k) + (uBarSeq k - tangStep (dSeq k) (vSeq k)) by
      rw [hRun.u_bar_eq k, tangStep_def, tangStep_def]; abel, epsDFormula_def]
    exact (norm_add_le _ _).trans (add_le_add hv hu)
  exact ⟨hu, hd, (norm_dual_res_sub_le (hRun.newton_step k) (hRun.newton_step_true k)).trans
    (mul_le_mul (hκW k) hd (norm_nonneg _) hκW_pos.le)⟩

section AlgoRunTheorems
variable {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds} {p : AlgoParams} {μ : ℝ}
  {y0 : EuclideanSpace ℝ (Fin q)} {X : Set (EuclideanSpace ℝ (Fin n))}
  {zSeq vSeq dSeq vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
  {WSeq : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
  {ySeq yBarSeq : ℕ → EuclideanSpace ℝ (Fin q)} {tauSeq alphaMaxSeq alphaSeq tauBarSeq : ℕ → ℝ}
/-- **Uniform tangential-step perturbation bound (`Lemma 4.9`)**:
`‖ū_k - u_k‖ ≤ epsUFormula ...` for all `k ≥ k_J`, without `AssumptionNoiseLevel`. -/
theorem norm_uBar_sub_u_le (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hS : AssumptionSBounded zSeq)
    (hSig : AssumptionSigmaJ O ε zSeq) (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq
      tauSeq alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) :
    ∃ (kJ : ℕ) (cISup sSup gSup JSup κW lam σΓ σBarJ σJ : ℝ), 0 < cISup ∧ 0 < sSup ∧
      0 < gSup ∧ 0 < JSup ∧ 0 < κW ∧ 0 ≤ lam ∧ 0 < σΓ ∧ 0 < σBarJ ∧ 0 < σJ ∧ ∀ k, kJ ≤ k →
        ‖uBarSeq k - tangStep (dSeq k) (vSeq k)‖ ≤
          epsUFormula p.omega cISup sSup gSup JSup κW lam σΓ σBarJ σJ ε.epsC ε.epsG ε.epsJ :=
  let ⟨kJ, cI, sS, gS, JS, κW, lam, σΓ, σB, σJ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h⟩ :=
    algoRun_step_bounds hErr hBnd hS hSig hRun
  ⟨kJ, cI, sS, gS, JS, κW, lam, σΓ, σB, σJ, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    fun k hk ↦ (h k hk).1⟩
/-- Existential tail bound `∃ k_J, ∃ ε_u ≥ 0, ∀ k ≥ k_J, ‖ū_k - u_k‖ ≤ ε_u`. -/
theorem exists_ub_epsku (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hS : AssumptionSBounded zSeq)
    (hSig : AssumptionSigmaJ O ε zSeq) (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq
      tauSeq alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) :
    ∃ (kJ : ℕ) (epsU : ℝ), 0 ≤ epsU ∧
      ∀ k, kJ ≤ k → ‖uBarSeq k - tangStep (dSeq k) (vSeq k)‖ ≤ epsU :=
  let ⟨kJ, _, _, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h⟩ :=
    norm_uBar_sub_u_le hErr hBnd hS hSig hRun
  ⟨kJ, _, epsUFormula_nonneg hRun.params_inRange.omega_pos.le h1.le h2.le h3.le h4.le h5.le h6
    h7.le h8.le h9.le hErr.pos_noise.2.2.1.le hErr.pos_noise.2.1.le hErr.pos_noise.2.2.2.le, h⟩
/-- **Uniform full-step perturbation bound (`Corollary 4.1`)**:
`‖d̄_k - d_k‖ ≤ epsDFormula ...` for all `k ≥ k_J`, without `AssumptionNoiseLevel`. -/
theorem norm_dBar_sub_d_le (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hS : AssumptionSBounded zSeq)
    (hSig : AssumptionSigmaJ O ε zSeq) (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq
      tauSeq alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) :
    ∃ (kJ : ℕ) (cISup sSup gSup JSup κW lam σΓ σBarJ σJ : ℝ), 0 < cISup ∧ 0 < sSup ∧
      0 < gSup ∧ 0 < JSup ∧ 0 < κW ∧ 0 ≤ lam ∧ 0 < σΓ ∧ 0 < σBarJ ∧ 0 < σJ ∧ ∀ k, kJ ≤ k →
        ‖dBarSeq k - dSeq k‖ ≤
          epsDFormula p.omega cISup sSup gSup JSup κW lam σΓ σBarJ σJ ε.epsC ε.epsG ε.epsJ :=
  let ⟨kJ, cI, sS, gS, JS, κW, lam, σΓ, σB, σJ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h⟩ :=
    algoRun_step_bounds hErr hBnd hS hSig hRun
  ⟨kJ, cI, sS, gS, JS, κW, lam, σΓ, σB, σJ, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun k hk ↦
    (h k hk).2.1⟩
/-- Existential tail bound `∃ k_J, ∃ ε_d ≥ 0, ∀ k ≥ k_J, ‖d̄_k - d_k‖ ≤ ε_d`. -/
theorem exists_ub_epskd (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hS : AssumptionSBounded zSeq)
    (hSig : AssumptionSigmaJ O ε zSeq) (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq
      tauSeq alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) :
    ∃ (kJ : ℕ) (epsD : ℝ), 0 ≤ epsD ∧ ∀ k, kJ ≤ k → ‖dBarSeq k - dSeq k‖ ≤ epsD :=
  let ⟨kJ, _, _, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h⟩ :=
    norm_dBar_sub_d_le hErr hBnd hS hSig hRun
  ⟨kJ, _, epsDFormula_nonneg hRun.params_inRange.omega_pos.le h1.le h2.le h3.le h4.le h5.le h6
    h7.le h8.le h9.le hErr.pos_noise.2.2.1.le hErr.pos_noise.2.1.le hErr.pos_noise.2.2.2.le, h⟩
/-- Strict-positivity tail bound `∃ k_J, ∃ ε_d > 0, ∀ k ≥ k_J, ‖d̄_k - d_k‖ ≤ ε_d`. -/
theorem exists_pos_ub_epskd (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hS : AssumptionSBounded zSeq)
    (hSig : AssumptionSigmaJ O ε zSeq) (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq
      tauSeq alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) :
    ∃ (kJ : ℕ) (epsD : ℝ), 0 < epsD ∧ ∀ k, kJ ≤ k → ‖dBarSeq k - dSeq k‖ ≤ epsD :=
  let ⟨kJ, _, _, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h⟩ :=
    norm_dBar_sub_d_le hErr hBnd hS hSig hRun
  ⟨kJ, _, epsDFormula_pos hRun.params_inRange.omega_pos.le h1.le h2.le h3.le h4.le h5.le h6
    h7 h8.le h9.le hErr.pos_noise.2.2.1.le hErr.pos_noise.2.1 hErr.pos_noise.2.2.2.le, h⟩
/-- **Dual-residual error bound (`body.tex:249`)** without `AssumptionNoiseLevel`. -/
theorem dual_res_diff_le (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hS : AssumptionSBounded zSeq)
    (hSig : AssumptionSigmaJ O ε zSeq) (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq
      tauSeq alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) :
    ∃ (kJ : ℕ) (cISup sSup gSup JSup κW lam σΓ σBarJ σJ : ℝ), 0 < cISup ∧ 0 < sSup ∧
      0 < gSup ∧ 0 < JSup ∧ 0 < κW ∧ 0 ≤ lam ∧ 0 < σΓ ∧ 0 < σBarJ ∧ 0 < σJ ∧ ∀ k, kJ ≤ k →
        ‖(P.trueBarrierGrad μ (zSeq k) +
            (P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (yBarSeq (k + 1))) -
          (O.barrierGrad μ (zSeq k) +
            (O.barrierJac (zSeq k))ᵀ.toEuclideanLin (ySeq (k + 1)))‖ ≤
          κW * epsDFormula p.omega cISup sSup gSup JSup κW lam σΓ σBarJ σJ ε.epsC ε.epsG ε.epsJ :=
  let ⟨kJ, cI, sS, gS, JS, κW, lam, σΓ, σB, σJ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h⟩ :=
    algoRun_step_bounds hErr hBnd hS hSig hRun
  ⟨kJ, cI, sS, gS, JS, κW, lam, σΓ, σB, σJ, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun k hk ↦
    (h k hk).2.2⟩
/-- Existential dual-residual error bound (`body.tex:249`):
`‖(ḡ_k + J̄_kᵀ ȳ_{k+1}) - (g_k + J_kᵀ y_{k+1})‖ ≤ κ_W * epsD`. -/
theorem exists_dual_res_diff_le (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hS : AssumptionSBounded zSeq)
    (hSig : AssumptionSigmaJ O ε zSeq) (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq
      tauSeq alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) :
    ∃ (kJ : ℕ) (κW epsD : ℝ), 0 < κW ∧ 0 ≤ epsD ∧ ∀ k, kJ ≤ k →
      ‖(P.trueBarrierGrad μ (zSeq k) +
          (P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (yBarSeq (k + 1))) -
        (O.barrierGrad μ (zSeq k) +
          (O.barrierJac (zSeq k))ᵀ.toEuclideanLin (ySeq (k + 1)))‖ ≤ κW * epsD :=
  let ⟨kJ, _, _, _, _, κW, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h⟩ :=
    dual_res_diff_le hErr hBnd hS hSig hRun
  ⟨kJ, κW, _, h5, epsDFormula_nonneg hRun.params_inRange.omega_pos.le h1.le h2.le h3.le h4.le
    h5.le h6 h7.le h8.le h9.le hErr.pos_noise.2.2.1.le hErr.pos_noise.2.1.le
    hErr.pos_noise.2.2.2.le, h⟩
end AlgoRunTheorems
private lemma tendsto_epsV_triple {ω cISup sSup JSup γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun e : ℝ × ℝ × ℝ ↦
      epsVFormula ω cISup sSup JSup (((γ - e.2.2) ^ 2)⁻¹) ((γ ^ 2)⁻¹) e.1 e.2.2)
      (𝓝 (0, 0, 0)) (𝓝 0) :=
  (tendsto_epsVFormula_zero hγ).comp
    (show Tendsto (fun e : ℝ × ℝ × ℝ ↦ (e.1, e.2.2)) (𝓝 (0, 0, 0)) (𝓝 (0, 0)) from
      (continuousAt_fst.prodMk (continuousAt_snd.comp continuousAt_snd)).tendsto)
/-- Zero-noise limit `epsUFormula → 0` as `(ε_c, ε_g, ε_J) → (0, 0, 0)`. -/
theorem tendsto_epsUFormula_zero {ω cISup sSup gSup JSup κW lam σΓ γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun e : ℝ × ℝ × ℝ ↦ epsUFormula ω cISup sSup gSup JSup κW lam σΓ
      (((γ - e.2.2) ^ 2)⁻¹) ((γ ^ 2)⁻¹) e.1 e.2.1 e.2.2) (𝓝 (0, 0, 0)) (𝓝 0) := by
  let F : (ℝ × ℝ × ℝ) × ℝ → ℝ := fun p ↦
    let κΓBar := κW + lam * JSup ^ 2; let κΓ := κW + lam * (JSup + p.1.2.2) ^ 2
    let pBarB := 1 + σΓ⁻¹ * JSup * (κΓBar * ((γ - p.1.2.2) ^ 2)⁻¹ * JSup)
    let pB := 1 + σΓ⁻¹ * (JSup + p.1.2.2) * (κΓ * (γ ^ 2)⁻¹ * (JSup + p.1.2.2))
    let gErr := lam * σΓ ^ (-2 : ℤ) * (p.1.2.2 * (p.1.2.2 + 2 * JSup))
    let rhs := gSup + p.1.2.1 + κW * ω * (JSup + p.1.2.2) * (cISup + sSup + p.1.1)
    (pBarB * (κΓ * (γ ^ 2)⁻¹ * (JSup + p.1.2.2)) * (σΓ⁻¹ * p.1.2.2 + gErr * JSup) +
      (σΓ⁻¹ * JSup * (κΓBar * ((γ - p.1.2.2) ^ 2)⁻¹)) * pB * p.1.2.2) * (σΓ⁻¹ * rhs) +
      pBarB * (gErr * rhs + σΓ⁻¹ * (p.1.2.1 + κW * p.2))
  have h1 : ContinuousAt (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ p.1.1) ((0, 0, 0), 0) :=
    continuousAt_fst.comp continuousAt_fst
  have h2 : ContinuousAt (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ p.1.2.1) ((0, 0, 0), 0) :=
    (continuousAt_fst.comp continuousAt_snd).comp continuousAt_fst
  have h3 : ContinuousAt (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ p.1.2.2) ((0, 0, 0), 0) :=
    (continuousAt_snd.comp continuousAt_snd).comp continuousAt_fst
  have h4 : ContinuousAt (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ p.2) ((0, 0, 0), 0) := continuousAt_snd
  have hsB : ContinuousAt (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ ((γ - p.1.2.2) ^ 2)⁻¹) ((0, 0, 0), 0) :=
    ((continuousAt_const.sub h3).pow 2).inv₀
      (by simpa only [Pi.sub_apply, Pi.pow_apply, sub_zero] using pow_ne_zero 2 hγ.ne')
  have hCont : ContinuousAt F ((0, 0, 0), 0) := by
    dsimp only [F]; exact (((((continuousAt_const.add (continuousAt_const.mul
      ((continuousAt_const.mul hsB).mul continuousAt_const))).mul (((continuousAt_const.add
      (continuousAt_const.mul ((continuousAt_const.add h3).pow 2))).mul continuousAt_const).mul
      (continuousAt_const.add h3))).mul ((continuousAt_const.mul h3).add ((continuousAt_const.mul
      (h3.mul (h3.add continuousAt_const))).mul continuousAt_const))).add (((continuousAt_const.mul
      (continuousAt_const.mul hsB)).mul (continuousAt_const.add ((continuousAt_const.mul
      (continuousAt_const.add h3)).mul (((continuousAt_const.add (continuousAt_const.mul
      ((continuousAt_const.add h3).pow 2))).mul continuousAt_const).mul
      (continuousAt_const.add h3))))).mul h3)).mul (continuousAt_const.mul
      ((continuousAt_const.add h2).add ((continuousAt_const.mul (continuousAt_const.add h3)).mul
      (continuousAt_const.add h1))))).add ((continuousAt_const.add (continuousAt_const.mul
      ((continuousAt_const.mul hsB).mul continuousAt_const))).mul (((continuousAt_const.mul
      (h3.mul (h3.add continuousAt_const))).mul ((continuousAt_const.add h2).add
      ((continuousAt_const.mul (continuousAt_const.add h3)).mul (continuousAt_const.add h1)))).add
      (continuousAt_const.mul (h2.add (continuousAt_const.mul h4)))))
  have hp : Tendsto (fun e : ℝ × ℝ × ℝ ↦ (e, epsVFormula ω cISup sSup JSup (((γ - e.2.2) ^ 2)⁻¹)
      ((γ ^ 2)⁻¹) e.1 e.2.2)) (𝓝 (0, 0, 0)) (𝓝 ((0, 0, 0), 0)) := by
    rw [nhds_prod_eq (x := (0, 0, 0)) (y := (0 : ℝ))]; exact tendsto_id.prodMk
      (tendsto_epsV_triple hγ)
  have hlim := hCont.tendsto.comp hp
  simp only [F, epsUFormula_def, Function.comp_def, zero_add, add_zero, mul_zero,
    zero_mul] at hlim ⊢; exact hlim
/-- Restricted zero-noise limit `epsUFormula → 0` on `(0, ∞)³`. -/
theorem tendsto_epsUFormula_zero_within {ω cISup sSup gSup JSup κW lam σΓ γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun e : ℝ × ℝ × ℝ ↦ epsUFormula ω cISup sSup gSup JSup κW lam σΓ
      (((γ - e.2.2) ^ 2)⁻¹) ((γ ^ 2)⁻¹) e.1 e.2.1 e.2.2)
      (𝓝[Set.Ioi 0 ×ˢ (Set.Ioi 0 ×ˢ Set.Ioi 0)] (0, 0, 0)) (𝓝 0) :=
  (tendsto_epsUFormula_zero hγ).mono_left nhdsWithin_le_nhds
/-- Zero-noise limit `epsDFormula → 0` as `(ε_c, ε_g, ε_J) → (0, 0, 0)`. -/
theorem tendsto_epsDFormula_zero {ω cISup sSup gSup JSup κW lam σΓ γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun e : ℝ × ℝ × ℝ ↦ epsDFormula ω cISup sSup gSup JSup κW lam σΓ
      (((γ - e.2.2) ^ 2)⁻¹) ((γ ^ 2)⁻¹) e.1 e.2.1 e.2.2) (𝓝 (0, 0, 0)) (𝓝 0) := by
  simp only [epsDFormula_def]
  simpa only [add_zero] using (tendsto_epsV_triple hγ).add (tendsto_epsUFormula_zero hγ)
/-- Restricted zero-noise limit `epsDFormula → 0` on `(0, ∞)³`. -/
theorem tendsto_epsDFormula_zero_within {ω cISup sSup gSup JSup κW lam σΓ γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun e : ℝ × ℝ × ℝ ↦ epsDFormula ω cISup sSup gSup JSup κW lam σΓ
      (((γ - e.2.2) ^ 2)⁻¹) ((γ ^ 2)⁻¹) e.1 e.2.1 e.2.2)
      (𝓝[Set.Ioi 0 ×ˢ (Set.Ioi 0 ×ˢ Set.Ioi 0)] (0, 0, 0)) (𝓝 0) :=
  (tendsto_epsDFormula_zero hγ).mono_left nhdsWithin_le_nhds
end TangentialStepBounds
/-! ### 6. Active `Fin 2` Witness (`exists_tangentialStep_witness_fin2`) -/
section Witnesses
/-- **Active `Fin 2` witness** for `TangentialStep` verifying `equiv_u_lambda`, `gamma_diff`,
`norm_uBar_sub_u_le`, `norm_dBar_sub_d_le`, and `dual_res_diff_le` (`body.tex:249`) with strict
separation `0 < epsUFormula`, `0 < epsDFormula`, and `v̄_0 ≠ v_0`. -/
theorem exists_tangentialStep_witness_fin2 :
    ∃ (P : NlpProblem 2 2) (O : NoisyOracle 2 2) (ε : NoiseBounds) (p : AlgoParams) (μ : ℝ)
      (y0 : EuclideanSpace ℝ (Fin 2)) (X : Set (EuclideanSpace ℝ (Fin 2)))
      (zSeq vSeq dSeq vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))
      (WSeq : ℕ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
      (ySeq yBarSeq : ℕ → EuclideanSpace ℝ (Fin 2)) (tauSeq alphaMaxSeq alphaSeq tauBarSeq : ℕ → ℝ),
      AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)) ∧ AssumptionBounded P O μ zSeq vSeq
        vBarSeq WSeq ∧ AssumptionSBounded zSeq ∧ AssumptionSigmaJ O ε zSeq ∧ IsAlgoRun P O ε p μ
        y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq vBarSeq uBarSeq dBarSeq yBarSeq
        tauBarSeq ∧ vBarSeq 0 ≠ vSeq 0 ∧ (∃ lam σΓ : ℝ, 0 ≤ lam ∧ 0 < σΓ ∧ ∀ k,
        (gammaMat (WSeq k) lam (O.barrierJac (zSeq k))).PosDef ∧
        (gammaMat (WSeq k) lam (P.trueBarrierJac (zSeq k))).PosDef ∧
        ‖(gammaMat (WSeq k) lam (O.barrierJac (zSeq k)))⁻¹ -
            (gammaMat (WSeq k) lam (P.trueBarrierJac (zSeq k)))⁻¹‖ ≤ lam * σΓ ^ (-2 : ℤ) *
            ε.epsJ * (ε.epsJ + 2 * ‖P.trueBarrierJac (zSeq k)‖)) ∧
      (∃ (kJ : ℕ) (cISup sSup gSup JSup κW lam σΓ σBarJ σJ : ℝ), 0 < epsUFormula p.omega cISup
        sSup gSup JSup κW lam σΓ σBarJ σJ ε.epsC ε.epsG ε.epsJ ∧ 0 < epsDFormula p.omega cISup
        sSup gSup JSup κW lam σΓ σBarJ σJ ε.epsC ε.epsG ε.epsJ ∧ ∀ k, kJ ≤ k →
          ‖uBarSeq k - tangStep (dSeq k) (vSeq k)‖ ≤ epsUFormula p.omega cISup sSup gSup JSup κW
            lam σΓ σBarJ σJ ε.epsC ε.epsG ε.epsJ ∧ ‖dBarSeq k - dSeq k‖ ≤ epsDFormula p.omega
            cISup sSup gSup JSup κW lam σΓ σBarJ σJ ε.epsC ε.epsG ε.epsJ ∧
          ‖(P.trueBarrierGrad μ (zSeq k) +
              (P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (yBarSeq (k + 1))) -
            (O.barrierGrad μ (zSeq k) + (O.barrierJac (zSeq k))ᵀ.toEuclideanLin
              (ySeq (k + 1)))‖ ≤ κW * epsDFormula p.omega cISup sSup gSup JSup κW lam σΓ σBarJ σJ
              ε.epsC ε.epsG ε.epsJ) := by
  obtain ⟨P, O, ε, p, μ, y0, X, zSeq, vSeq, dSeq, vBarSeq, uBarSeq, dBarSeq, WSeq, ySeq, yBarSeq,
    tauSeq, alphaMaxSeq, alphaSeq, tauBarSeq, hErr, hBnd, hS, hSig, hRun, hv_ne, _⟩ :=
    exists_normalStep_witness_fin2
  obtain ⟨lam0, σΓ0, hlam0, hσΓ0, hgd⟩ := gamma_diff hErr hBnd hSig hRun
  obtain ⟨kJ, cI, sS, gS, JS, κW, lam, σΓ, σB, σJ, hcI, hs, hg, hJ, hκW, hlam, hσΓ, hσB, hσJ, hB⟩ :=
    algoRun_step_bounds hErr hBnd hS hSig hRun
  exact ⟨P, O, ε, p, μ, y0, X, zSeq, vSeq, dSeq, vBarSeq, uBarSeq, dBarSeq, WSeq, ySeq, yBarSeq,
    tauSeq, alphaMaxSeq, alphaSeq, tauBarSeq, hErr, hBnd, hS, hSig, hRun, hv_ne,
    ⟨lam0, σΓ0, hlam0, hσΓ0, fun k ↦ ⟨(hgd k).1, (hgd k).2.1, (hgd k).2.2.2.2⟩⟩,
    ⟨kJ, cI, sS, gS, JS, κW, lam, σΓ, σB, σJ, epsUFormula_pos hRun.params_inRange.omega_pos.le
      hcI.le hs.le hg.le hJ.le hκW.le hlam hσΓ hσB.le hσJ.le hErr.pos_noise.2.2.1.le
      hErr.pos_noise.2.1 hErr.pos_noise.2.2.2.le, epsDFormula_pos
      hRun.params_inRange.omega_pos.le hcI.le hs.le hg.le hJ.le hκW.le hlam hσΓ hσB.le hσJ.le
      hErr.pos_noise.2.2.1.le hErr.pos_noise.2.1 hErr.pos_noise.2.2.2.le, hB⟩⟩
end Witnesses

end

end Papers.arxiv_2502_11302
