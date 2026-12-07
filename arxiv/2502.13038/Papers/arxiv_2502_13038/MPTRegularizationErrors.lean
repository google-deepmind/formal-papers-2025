module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. D. Ledger, W. R. B. Lionheart, J. Elgy,
   "How far are two symmetric matrices from commuting? With an application to object
   characterisation and identification in metal detection", arXiv:2502.13038,
   https://arxiv.org/abs/2502.13038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13038.MagneticPolarizability

import Mathlib.Analysis.Matrix.Normed
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Regularization Error Estimates and A-Posteriori Residual Indicators for MPT Commutators

This module proves the continuous $\varepsilon$-regularization tensor error bounds (Section 5.2),
the resulting Frobenius-norm perturbation bounds for the commutators $\mathcal{Z}$,
$\mathcal{Z}^{(0)}$, and $\tilde{\mathcal{Z}}$, and the constant-free a-posteriori tensor and
commutator error indicators of Appendix B under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_13038.abs_mptN0Matrix_sub_le`,
  `Papers.arxiv_2502_13038.abs_mptRMatrix_sub_le`,
  `Papers.arxiv_2502_13038.abs_mptIMatrix_sub_le`,
  `Papers.arxiv_2502_13038.mptRegularizationTensorBounds`:
  entrywise sesquilinear telescoping perturbation bounds for $\mathcal{N}^0$, $\mathcal{R}$,
  $\tilde{\mathcal{R}}$, and $\mathcal{I}$ between unregularized and $\varepsilon$-regularized
  weak fields, in the $\mathbf{H}(\mathrm{curl}, \Omega)$ and $L^2(\Omega)$ norms.
* `Papers.arxiv_2502_13038.frobenius_commutator_sub_le`,
  `Papers.arxiv_2502_13038.mptCommZ_reg_error_le`,
  `Papers.arxiv_2502_13038.mptCommZ0_reg_error_le`,
  `Papers.arxiv_2502_13038.mptCommZtilde_reg_error_exact_le`,
  `Papers.arxiv_2502_13038.mptCommZtilde_reg_error_le`:
  Frobenius commutator perturbation bounds for $[\mathcal{A}, \mathcal{B}] -
  [\mathcal{A}^\varepsilon, \mathcal{B}^\varepsilon]$ applied to $\mathcal{Z}$,
  $\mathcal{Z}^{(0)}$, and $\tilde{\mathcal{Z}}$.
* `Papers.arxiv_2502_13038.regErrorIndN0`, `Papers.arxiv_2502_13038.regErrorIndR`,
  `Papers.arxiv_2502_13038.regErrorIndI`, `Papers.arxiv_2502_13038.commErrorIndZ`,
  `Papers.arxiv_2502_13038.commErrorIndZ0`, `Papers.arxiv_2502_13038.commErrorIndZtilde`,
  `Papers.arxiv_2502_13038.mptCommZ_error_le_commErrorIndZ_add_quad`,
  `Papers.arxiv_2502_13038.mptCommZ0_error_le_commErrorIndZ0_add_quad`,
  `Papers.arxiv_2502_13038.mptCommZtilde_error_le_commErrorIndZtilde_add_quad`:
  constant-free a-posteriori error indicators $\eta^{\mathcal{N}^0}$, $\eta^{\mathcal{R}}$,
  $\eta^{\mathcal{I}}$, $\eta^{\mathcal{Z}}$, $\eta^{\mathcal{Z}^{(0)}}$,
  $\eta^{\tilde{\mathcal{Z}}}$ and exact linear-plus-quadratic Frobenius error bounds.

## Source correspondence

Corresponds to `arXiv:2502.13038v1` (`mptnumanalpaperv8.tex`):
* Section 5.2 (lines 842–1026):
  `abs_mptN0Matrix_sub_le`, `abs_mptRMatrix_sub_le`, `abs_mptIMatrix_sub_le`,
  `mptRegularizationTensorBounds`,
  `frobenius_commutator_sub_le`, `mptCommZ_reg_error_le`,
  `mptCommZ0_reg_error_le`,
  `mptCommZtilde_reg_error_exact_le`, `mptCommZtilde_reg_error_le`.
* Appendix B (lines 1613–1715):
  `regErrorIndN0`, `regErrorIndR`, `regErrorIndI`, `commErrorIndZ`,
  `commErrorIndZ0`,
  `commErrorIndZtilde`,
  `mptCommZ_error_le_commErrorIndZ_add_quad`,
  `mptCommZ0_error_le_commErrorIndZ0_add_quad`,
  `mptCommZtilde_error_le_commErrorIndZtilde_add_quad`.

## Formalization Notes

None in Section 5.2 or Appendix B.
-/

public section

namespace Papers.arxiv_2502_13038

open MeasureTheory Set
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Sesquilinear Telescoping & Regularization Tensor Error Estimates (Section 5.2) -/

private lemma abs_sub_weighted_inner_le {S : Set Euclid3} {w : Euclid3 → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict S)) {M : ℝ}
    (hM : 0 ≤ M) (hw_bdd : ∀ ξ, |w ξ| ≤ M)
    {u uε v vε : Euclid3 → Vec3C}
    (hu : MemLp u 2 (volume.restrict S)) (huε : MemLp uε 2 (volume.restrict S))
    (hv : MemLp v 2 (volume.restrict S)) (hvε : MemLp vε 2 (volume.restrict S)) :
    |(∫ ξ in S, w ξ * RCLike.re ⟪u ξ, v ξ⟫_ℂ) -
        (∫ ξ in S, w ξ * RCLike.re ⟪uε ξ, vε ξ⟫_ℂ)| ≤
      M * (l2NormOn S u * l2NormOn S (v - vε) + l2NormOn S (u - uε) * l2NormOn S vε) := by
  let f : Euclid3 → ℝ := fun ξ ↦ w ξ * RCLike.re ⟪u ξ, v ξ⟫_ℂ
  let g : Euclid3 → ℝ := fun ξ ↦ w ξ * RCLike.re ⟪uε ξ, vε ξ⟫_ℂ
  let p₁ : Euclid3 → ℝ := fun ξ ↦ w ξ * RCLike.re ⟪u ξ, (v - vε) ξ⟫_ℂ
  let p₂ : Euclid3 → ℝ := fun ξ ↦ w ξ * RCLike.re ⟪(u - uε) ξ, vε ξ⟫_ℂ
  have hf : Integrable f (volume.restrict S) :=
    ((RCLike.reCLM (K := ℂ)).integrable_comp (hu.integrable_inner hv)).bdd_mul (c := M)
      hw_meas (.of_forall fun ξ ↦ by simpa [Real.norm_eq_abs] using hw_bdd ξ)
  have hg : Integrable g (volume.restrict S) :=
    ((RCLike.reCLM (K := ℂ)).integrable_comp (huε.integrable_inner hvε)).bdd_mul (c := M)
      hw_meas (.of_forall fun ξ ↦ by simpa [Real.norm_eq_abs] using hw_bdd ξ)
  have hp₁ : Integrable p₁ (volume.restrict S) :=
    ((RCLike.reCLM (K := ℂ)).integrable_comp (hu.integrable_inner (hv.sub hvε))).bdd_mul
      (c := M) hw_meas (.of_forall fun ξ ↦ by simpa [Real.norm_eq_abs] using hw_bdd ξ)
  have hp₂ : Integrable p₂ (volume.restrict S) :=
    ((RCLike.reCLM (K := ℂ)).integrable_comp ((hu.sub huε).integrable_inner hvε)).bdd_mul
      (c := M) hw_meas (.of_forall fun ξ ↦ by simpa [Real.norm_eq_abs] using hw_bdd ξ)
  have htele : ∀ ξ, f ξ - g ξ = p₁ ξ + p₂ ξ := fun ξ ↦ by
    dsimp only [f, g, p₁, p₂, Pi.sub_apply]
    have hsplit : RCLike.re ⟪u ξ, v ξ⟫_ℂ - RCLike.re ⟪uε ξ, vε ξ⟫_ℂ =
        RCLike.re ⟪u ξ, v ξ - vε ξ⟫_ℂ + RCLike.re ⟪u ξ - uε ξ, vε ξ⟫_ℂ := by
      rw [inner_sub_right, inner_sub_left, map_sub (RCLike.re (K := ℂ)),
        map_sub (RCLike.re (K := ℂ))]
      ring
    calc w ξ * RCLike.re ⟪u ξ, v ξ⟫_ℂ - w ξ * RCLike.re ⟪uε ξ, vε ξ⟫_ℂ
        = w ξ * (RCLike.re ⟪u ξ, v ξ⟫_ℂ - RCLike.re ⟪uε ξ, vε ξ⟫_ℂ) := by ring
      _ = w ξ * (RCLike.re ⟪u ξ, v ξ - vε ξ⟫_ℂ + RCLike.re ⟪u ξ - uε ξ, vε ξ⟫_ℂ) := by
          rw [hsplit]
      _ = w ξ * RCLike.re ⟪u ξ, v ξ - vε ξ⟫_ℂ + w ξ * RCLike.re ⟪u ξ - uε ξ, vε ξ⟫_ℂ := by ring
  have heq : (∫ ξ in S, f ξ) - (∫ ξ in S, g ξ) = (∫ ξ in S, p₁ ξ) + (∫ ξ in S, p₂ ξ) := by
    rw [← integral_sub hf hg, ← integral_add hp₁ hp₂]
    refine integral_congr_ae (.of_forall htele)
  have hb₁ := abs_setIntegral_weighted_re_inner_le (S := S) hM hw_bdd hu (hv.sub hvε)
  have hb₂ := abs_setIntegral_weighted_re_inner_le (S := S) hM hw_bdd (hu.sub huε) hvε
  rw [heq]
  calc |(∫ ξ in S, p₁ ξ) + (∫ ξ in S, p₂ ξ)|
      ≤ |∫ ξ in S, p₁ ξ| + |∫ ξ in S, p₂ ξ| := abs_add_le _ _
    _ ≤ M * l2NormOn S u * l2NormOn S (v - vε) +
          M * l2NormOn S (u - uε) * l2NormOn S vε := add_le_add hb₁ hb₂
    _ = M * (l2NormOn S u * l2NormOn S (v - vε) +
          l2NormOn S (u - uε) * l2NormOn S vε) := by ring

private lemma aestronglyMeasurable_inv_piecewisePermeability {B Ω : Set Euclid3}
    (hB : MeasurableSet B) (μr : ℝ) :
    AEStronglyMeasurable (fun ξ ↦ (piecewisePermeability B μr ξ)⁻¹) (volume.restrict Ω) :=
  ((measurable_piecewisePermeability hB μr).inv).aestronglyMeasurable

private lemma abs_inv_piecewisePermeability_le_max (B : Set Euclid3) {μr : ℝ} (hμr : 0 < μr)
    (ξ : Euclid3) : |(piecewisePermeability B μr ξ)⁻¹| ≤ max 1 μr⁻¹ := by
  rw [abs_of_pos (inv_piecewisePermeability_pos B hμr ξ)]
  exact inv_piecewisePermeability_le_max B μr ξ

/-- Entrywise continuous regularization error bound for $\mathcal{N}^0$:
$|(\mathcal{N}^0 - \mathcal{N}^{0,\varepsilon})_{ij}| \le
\frac{\alpha^3}{4} \max(1, \mu_r^{-1}) (\|\tilde{\boldsymbol{\theta}}_i^{(0)} -
\tilde{\boldsymbol{\theta}}_i^{(0),\varepsilon}\|_{H(\mathrm{curl},\Omega)}
\|\tilde{\boldsymbol{\theta}}_j^{(0),\varepsilon}\|_{H(\mathrm{curl},\Omega)} +
\|\tilde{\boldsymbol{\theta}}_i^{(0)}\|_{H(\mathrm{curl},\Omega)}
\|\tilde{\boldsymbol{\theta}}_j^{(0)} -
\tilde{\boldsymbol{\theta}}_j^{(0),\varepsilon}\|_{H(\mathrm{curl},\Omega)})$. -/
theorem abs_mptN0Matrix_sub_le {B Ω : Set Euclid3} (hB : MeasurableSet B)
    {α μr : ℝ} (hα : 0 < α) (hμr : 0 < μr)
    {θ0Tilde curlθ0Tilde θ0Tildeε curlθ0Tildeε : Fin 3 → Euclid3 → Vec3C}
    (hθ0 : ∀ i, MemH0CurlOn Ω (θ0Tilde i) (curlθ0Tilde i))
    (hθ0ε : ∀ i, MemH0CurlOn Ω (θ0Tildeε i) (curlθ0Tildeε i)) (i j : Fin 3) :
    |(mptN0Matrix B Ω α μr curlθ0Tilde - mptN0Matrix B Ω α μr curlθ0Tildeε) i j| ≤
      (α ^ 3 / 4) * max 1 μr⁻¹ *
        (hcurlNormOn Ω (θ0Tilde i - θ0Tildeε i) (curlθ0Tilde i - curlθ0Tildeε i) *
          hcurlNormOn Ω (θ0Tildeε j) (curlθ0Tildeε j) +
        hcurlNormOn Ω (θ0Tilde i) (curlθ0Tilde i) *
          hcurlNormOn Ω (θ0Tilde j - θ0Tildeε j) (curlθ0Tilde j - curlθ0Tildeε j)) := by
  have hm_max_pos : 0 < max 1 μr⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left 1 μr⁻¹)
  have hdiff : (mptN0Matrix B Ω α μr curlθ0Tilde - mptN0Matrix B Ω α μr curlθ0Tildeε) i j =
      (α ^ 3 / 4) * ((∫ ξ in Ω,
        (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪curlθ0Tilde i ξ, curlθ0Tilde j ξ⟫_ℂ) -
        (∫ ξ in Ω,
          (piecewisePermeability B μr ξ)⁻¹ *
            RCLike.re ⟪curlθ0Tildeε i ξ, curlθ0Tildeε j ξ⟫_ℂ)) := by
    simp only [Matrix.sub_apply, mptN0Matrix_apply]; ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < α ^ 3 / 4)]
  have htele := abs_sub_weighted_inner_le
    (aestronglyMeasurable_inv_piecewisePermeability hB μr) hm_max_pos.le
    (abs_inv_piecewisePermeability_le_max B hμr)
    (hθ0 i).2.1 (hθ0ε i).2.1 (hθ0 j).2.1 (hθ0ε j).2.1
  have h1 := l2NormOn_curl_le_hcurlNormOn Ω (θ0Tilde i) (curlθ0Tilde i)
  have h2 := l2NormOn_curl_le_hcurlNormOn Ω (θ0Tilde j - θ0Tildeε j)
    (curlθ0Tilde j - curlθ0Tildeε j)
  have h3 := l2NormOn_curl_le_hcurlNormOn Ω (θ0Tilde i - θ0Tildeε i)
    (curlθ0Tilde i - curlθ0Tildeε i)
  have h4 := l2NormOn_curl_le_hcurlNormOn Ω (θ0Tildeε j) (curlθ0Tildeε j)
  have hsum : l2NormOn Ω (curlθ0Tilde i) * l2NormOn Ω (curlθ0Tilde j - curlθ0Tildeε j) +
      l2NormOn Ω (curlθ0Tilde i - curlθ0Tildeε i) * l2NormOn Ω (curlθ0Tildeε j) ≤
      hcurlNormOn Ω (θ0Tilde i - θ0Tildeε i) (curlθ0Tilde i - curlθ0Tildeε i) *
        hcurlNormOn Ω (θ0Tildeε j) (curlθ0Tildeε j) +
      hcurlNormOn Ω (θ0Tilde i) (curlθ0Tilde i) *
        hcurlNormOn Ω (θ0Tilde j - θ0Tildeε j) (curlθ0Tilde j - curlθ0Tildeε j) := by
    rw [add_comm (hcurlNormOn Ω (θ0Tilde i - θ0Tildeε i) _ * _)]
    exact add_le_add
      (mul_le_mul h1 h2 (l2NormOn_nonneg _ _) (hcurlNormOn_nonneg _ _ _))
      (mul_le_mul h3 h4 (l2NormOn_nonneg _ _) (hcurlNormOn_nonneg _ _ _))
  calc (α ^ 3 / 4) * |(∫ ξ in Ω,
          (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪curlθ0Tilde i ξ, curlθ0Tilde j ξ⟫_ℂ) -
          (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
            RCLike.re ⟪curlθ0Tildeε i ξ, curlθ0Tildeε j ξ⟫_ℂ)|
      ≤ (α ^ 3 / 4) * (max 1 μr⁻¹ * (l2NormOn Ω (curlθ0Tilde i) *
          l2NormOn Ω (curlθ0Tilde j - curlθ0Tildeε j) +
          l2NormOn Ω (curlθ0Tilde i - curlθ0Tildeε i) * l2NormOn Ω (curlθ0Tildeε j))) :=
        mul_le_mul_of_nonneg_left htele (by positivity)
    _ ≤ (α ^ 3 / 4) * (max 1 μr⁻¹ * _) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hm_max_pos.le) (by positivity)
    _ = (α ^ 3 / 4) * max 1 μr⁻¹ * _ := by ring

/-- Entrywise continuous regularization error bound for $\mathcal{R}$:
$|(\mathcal{R} - \mathcal{R}^\varepsilon)_{ij}| \le
\frac{\alpha^3}{4} \max(1, \mu_r^{-1}) (\|\boldsymbol{\theta}_i^{(1)} -
\boldsymbol{\theta}_i^{(1),\varepsilon}\|_{H(\mathrm{curl},\Omega)}
\|\boldsymbol{\theta}_j^{(1),\varepsilon}\|_{H(\mathrm{curl},\Omega)} +
\|\boldsymbol{\theta}_i^{(1)}\|_{H(\mathrm{curl},\Omega)}
\|\boldsymbol{\theta}_j^{(1)} -
\boldsymbol{\theta}_j^{(1),\varepsilon}\|_{H(\mathrm{curl},\Omega)})$. -/
theorem abs_mptRMatrix_sub_le {B Ω : Set Euclid3} (hB : MeasurableSet B)
    {α μr : ℝ} (hα : 0 < α) (hμr : 0 < μr)
    {θ1 curlθ1 θ1ε curlθ1ε : Fin 3 → Euclid3 → Vec3C}
    (hθ1 : ∀ i, MemH0CurlOn Ω (θ1 i) (curlθ1 i))
    (hθ1ε : ∀ i, MemH0CurlOn Ω (θ1ε i) (curlθ1ε i)) (i j : Fin 3) :
    |(mptRMatrix B Ω α μr curlθ1 - mptRMatrix B Ω α μr curlθ1ε) i j| ≤
      (α ^ 3 / 4) * max 1 μr⁻¹ *
        (hcurlNormOn Ω (θ1 i - θ1ε i) (curlθ1 i - curlθ1ε i) *
          hcurlNormOn Ω (θ1ε j) (curlθ1ε j) +
        hcurlNormOn Ω (θ1 i) (curlθ1 i) *
          hcurlNormOn Ω (θ1 j - θ1ε j) (curlθ1 j - curlθ1ε j)) := by
  have hm_max_pos : 0 < max 1 μr⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left 1 μr⁻¹)
  have hdiff : (mptRMatrix B Ω α μr curlθ1 - mptRMatrix B Ω α μr curlθ1ε) i j =
      -(α ^ 3 / 4) * ((∫ ξ in Ω,
        (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪curlθ1 i ξ, curlθ1 j ξ⟫_ℂ) -
        (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
          RCLike.re ⟪curlθ1ε i ξ, curlθ1ε j ξ⟫_ℂ)) := by
    simp only [Matrix.sub_apply, mptRMatrix_apply]; ring
  rw [hdiff, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < α ^ 3 / 4)]
  have htele := abs_sub_weighted_inner_le
    (aestronglyMeasurable_inv_piecewisePermeability hB μr) hm_max_pos.le
    (abs_inv_piecewisePermeability_le_max B hμr)
    (hθ1 i).2.1 (hθ1ε i).2.1 (hθ1 j).2.1 (hθ1ε j).2.1
  have h1 := l2NormOn_curl_le_hcurlNormOn Ω (θ1 i) (curlθ1 i)
  have h2 := l2NormOn_curl_le_hcurlNormOn Ω (θ1 j - θ1ε j) (curlθ1 j - curlθ1ε j)
  have h3 := l2NormOn_curl_le_hcurlNormOn Ω (θ1 i - θ1ε i) (curlθ1 i - curlθ1ε i)
  have h4 := l2NormOn_curl_le_hcurlNormOn Ω (θ1ε j) (curlθ1ε j)
  have hsum : l2NormOn Ω (curlθ1 i) * l2NormOn Ω (curlθ1 j - curlθ1ε j) +
      l2NormOn Ω (curlθ1 i - curlθ1ε i) * l2NormOn Ω (curlθ1ε j) ≤
      hcurlNormOn Ω (θ1 i - θ1ε i) (curlθ1 i - curlθ1ε i) * hcurlNormOn Ω (θ1ε j) (curlθ1ε j) +
      hcurlNormOn Ω (θ1 i) (curlθ1 i) * hcurlNormOn Ω (θ1 j - θ1ε j) (curlθ1 j - curlθ1ε j) := by
    rw [add_comm (hcurlNormOn Ω (θ1 i - θ1ε i) _ * _)]
    exact add_le_add
      (mul_le_mul h1 h2 (l2NormOn_nonneg _ _) (hcurlNormOn_nonneg _ _ _))
      (mul_le_mul h3 h4 (l2NormOn_nonneg _ _) (hcurlNormOn_nonneg _ _ _))
  calc (α ^ 3 / 4) * |(∫ ξ in Ω,
          (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪curlθ1 i ξ, curlθ1 j ξ⟫_ℂ) -
          (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
            RCLike.re ⟪curlθ1ε i ξ, curlθ1ε j ξ⟫_ℂ)|
      ≤ (α ^ 3 / 4) * (max 1 μr⁻¹ * (l2NormOn Ω (curlθ1 i) * l2NormOn Ω (curlθ1 j - curlθ1ε j) +
          l2NormOn Ω (curlθ1 i - curlθ1ε i) * l2NormOn Ω (curlθ1ε j))) :=
        mul_le_mul_of_nonneg_left htele (by positivity)
    _ ≤ (α ^ 3 / 4) * (max 1 μr⁻¹ * _) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hm_max_pos.le) (by positivity)
    _ = (α ^ 3 / 4) * max 1 μr⁻¹ * _ := by ring

/-- Entrywise continuous regularization error bound for $\mathcal{I}$:
$|(\mathcal{I} - \mathcal{I}^\varepsilon)_{ij}| \le
\frac{\alpha^3 \nu}{4} \bigl((\|\boldsymbol{\theta}_i^{(1)} -
\boldsymbol{\theta}_i^{(1),\varepsilon}\|_{H(\mathrm{curl},\Omega)} +
\|\tilde{\boldsymbol{\theta}}_i^{(0)} -
\tilde{\boldsymbol{\theta}}_i^{(0),\varepsilon}\|_{H(\mathrm{curl},\Omega)})
\|\boldsymbol{\theta}_j^{(0),\varepsilon} + \boldsymbol{\theta}_j^{(1),\varepsilon}\|_{L^2(B)}
+ \|\boldsymbol{\theta}_i^{(0)} + \boldsymbol{\theta}_i^{(1)}\|_{L^2(B)}
(\|\boldsymbol{\theta}_j^{(1)} -
\boldsymbol{\theta}_j^{(1),\varepsilon}\|_{H(\mathrm{curl},\Omega)} +
\|\tilde{\boldsymbol{\theta}}_j^{(0)} -
\tilde{\boldsymbol{\theta}}_j^{(0),\varepsilon}\|_{H(\mathrm{curl},\Omega)})\bigr)$. -/
theorem abs_mptIMatrix_sub_le {B Ω : Set Euclid3} (hsub : B ⊆ Ω)
    (hbddB : Bornology.IsBounded B) {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν)
    {θ0Tilde curlθ0Tilde θ0Tildeε curlθ0Tildeε : Fin 3 → Euclid3 → Vec3C}
    {θ1 curlθ1 θ1ε curlθ1ε : Fin 3 → Euclid3 → Vec3C}
    (hθ0 : ∀ i, MemH0CurlOn Ω (θ0Tilde i) (curlθ0Tilde i))
    (hθ0ε : ∀ i, MemH0CurlOn Ω (θ0Tildeε i) (curlθ0Tildeε i))
    (hθ1 : ∀ i, MemH0CurlOn Ω (θ1 i) (curlθ1 i))
    (hθ1ε : ∀ i, MemH0CurlOn Ω (θ1ε i) (curlθ1ε i)) (i j : Fin 3) :
    |(mptIMatrix B α ν θ0Tilde θ1 - mptIMatrix B α ν θ0Tildeε θ1ε) i j| ≤
      (α ^ 3 / 4) * ν *
        ((hcurlNormOn Ω (θ1 i - θ1ε i) (curlθ1 i - curlθ1ε i) +
            hcurlNormOn Ω (θ0Tilde i - θ0Tildeε i) (curlθ0Tilde i - curlθ0Tildeε i)) *
          l2NormOn B (fun ξ ↦ θ1ε j ξ + theta0Total θ0Tildeε j ξ) +
        l2NormOn B (fun ξ ↦ θ1 i ξ + theta0Total θ0Tilde i ξ) *
          (hcurlNormOn Ω (θ1 j - θ1ε j) (curlθ1 j - curlθ1ε j) +
            hcurlNormOn Ω (θ0Tilde j - θ0Tildeε j) (curlθ0Tilde j - curlθ0Tildeε j))) := by
  let u : Fin 3 → Euclid3 → Vec3C := fun k ξ ↦ θ1 k ξ + theta0Total θ0Tilde k ξ
  let uε : Fin 3 → Euclid3 → Vec3C := fun k ξ ↦ θ1ε k ξ + theta0Total θ0Tildeε k ξ
  have hu_B (k : Fin 3) : MemLp (u k) 2 (volume.restrict B) := by
    have h0 : theta0Total θ0Tilde k = θ0Tilde k + coordCrossField k :=
      funext fun ξ ↦ theta0Total_apply _ _ ξ
    change MemLp (θ1 k + theta0Total θ0Tilde k) 2 (volume.restrict B)
    rw [h0]
    exact ((hθ1 k).1.mono_measure (Measure.restrict_mono hsub le_rfl)).add
      (((hθ0 k).1.mono_measure (Measure.restrict_mono hsub le_rfl)).add
        (memLp_two_of_continuous_on_bounded hbddB (contDiff_coordCrossField k).continuous))
  have huε_B (k : Fin 3) : MemLp (uε k) 2 (volume.restrict B) := by
    have h0 : theta0Total θ0Tildeε k = θ0Tildeε k + coordCrossField k :=
      funext fun ξ ↦ theta0Total_apply _ _ ξ
    change MemLp (θ1ε k + theta0Total θ0Tildeε k) 2 (volume.restrict B)
    rw [h0]
    exact ((hθ1ε k).1.mono_measure (Measure.restrict_mono hsub le_rfl)).add
      (((hθ0ε k).1.mono_measure (Measure.restrict_mono hsub le_rfl)).add
        (memLp_two_of_continuous_on_bounded hbddB (contDiff_coordCrossField k).continuous))
  have hdiff : (mptIMatrix B α ν θ0Tilde θ1 - mptIMatrix B α ν θ0Tildeε θ1ε) i j =
      (α ^ 3 / 4) * ((∫ ξ in B, ν * RCLike.re ⟪u i ξ, u j ξ⟫_ℂ) -
        (∫ ξ in B, ν * RCLike.re ⟪uε i ξ, uε j ξ⟫_ℂ)) := by
    simp only [Matrix.sub_apply, mptIMatrix_apply, u, uε]; ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < α ^ 3 / 4)]
  have htele := abs_sub_weighted_inner_le (w := fun _ ↦ ν) aestronglyMeasurable_const hν.le
    (fun _ ↦ by rw [abs_of_pos hν]) (hu_B i) (huε_B i) (hu_B j) (huε_B j)
  have hdiff_l2 (k : Fin 3) :
      l2NormOn B (u k - uε k) ≤
        hcurlNormOn Ω (θ1 k - θ1ε k) (curlθ1 k - curlθ1ε k) +
          hcurlNormOn Ω (θ0Tilde k - θ0Tildeε k) (curlθ0Tilde k - curlθ0Tildeε k) := by
    have hsplit : u k - uε k = (θ1 k - θ1ε k) + (θ0Tilde k - θ0Tildeε k) := by
      ext ξ; simp only [u, uε, Pi.sub_apply, Pi.add_apply, theta0Total_apply]
      abel_nf
    have h1_B : MemLp (θ1 k - θ1ε k) 2 (volume.restrict B) :=
      ((hθ1 k).1.sub (hθ1ε k).1).mono_measure (Measure.restrict_mono hsub le_rfl)
    have h0_B : MemLp (θ0Tilde k - θ0Tildeε k) 2 (volume.restrict B) :=
      ((hθ0 k).1.sub (hθ0ε k).1).mono_measure (Measure.restrict_mono hsub le_rfl)
    have htri : l2NormOn B ((θ1 k - θ1ε k) + (θ0Tilde k - θ0Tildeε k)) ≤
        l2NormOn B (θ1 k - θ1ε k) + l2NormOn B (θ0Tilde k - θ0Tildeε k) :=
      l2NormOn_add_le h1_B h0_B
    rw [hsplit]
    exact htri.trans (add_le_add
      (l2NormOn_subset_le_hcurlNormOn hsub ((hθ1 k).1.sub (hθ1ε k).1) (curlθ1 k - curlθ1ε k))
      (l2NormOn_subset_le_hcurlNormOn hsub ((hθ0 k).1.sub (hθ0ε k).1)
        (curlθ0Tilde k - curlθ0Tildeε k)))
  have hsum : l2NormOn B (u i) * l2NormOn B (u j - uε j) +
      l2NormOn B (u i - uε i) * l2NormOn B (uε j) ≤
      (hcurlNormOn Ω (θ1 i - θ1ε i) (curlθ1 i - curlθ1ε i) +
          hcurlNormOn Ω (θ0Tilde i - θ0Tildeε i) (curlθ0Tilde i - curlθ0Tildeε i)) *
        l2NormOn B (uε j) +
      l2NormOn B (u i) *
        (hcurlNormOn Ω (θ1 j - θ1ε j) (curlθ1 j - curlθ1ε j) +
          hcurlNormOn Ω (θ0Tilde j - θ0Tildeε j) (curlθ0Tilde j - curlθ0Tildeε j)) := by
    rw [add_comm ((_ + _) * l2NormOn B (uε j))]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hdiff_l2 j) (l2NormOn_nonneg _ _))
      (mul_le_mul_of_nonneg_right (hdiff_l2 i) (l2NormOn_nonneg _ _))
  calc (α ^ 3 / 4) * |(∫ ξ in B, ν * RCLike.re ⟪u i ξ, u j ξ⟫_ℂ) -
          (∫ ξ in B, ν * RCLike.re ⟪uε i ξ, uε j ξ⟫_ℂ)|
      ≤ (α ^ 3 / 4) * (ν * (l2NormOn B (u i) * l2NormOn B (u j - uε j) +
          l2NormOn B (u i - uε i) * l2NormOn B (uε j))) :=
        mul_le_mul_of_nonneg_left htele (by positivity)
    _ ≤ (α ^ 3 / 4) * (ν * _) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hν.le) (by positivity)
    _ = (α ^ 3 / 4) * ν * _ := by ring

/-- Combined continuous regularization tensor error bounds (`mptnumanalpaperv8.tex`) for
$\mathcal{N}^0 - \mathcal{N}^{0,\varepsilon}$,
$\mathcal{R} - \mathcal{R}^\varepsilon$, $\tilde{\mathcal{R}} - \tilde{\mathcal{R}}^\varepsilon$,
and $\mathcal{I} - \mathcal{I}^\varepsilon$, assuming uniform $H(\mathrm{curl},\Omega)$ stability
bounds $M_0, M_1$ on the magnetostatic and eddy-current fields. -/
theorem mptRegularizationTensorBounds {B Ω : Set Euclid3}
    (hB : MeasurableSet B) (hsub : B ⊆ Ω) (hbddB : Bornology.IsBounded B)
    {α μr ν : ℝ} (hα : 0 < α) (hμr : 0 < μr) (hν : 0 < ν)
    {θ0Tilde curlθ0Tilde θ0Tildeε curlθ0Tildeε : Fin 3 → Euclid3 → Vec3C}
    {θ1 curlθ1 θ1ε curlθ1ε : Fin 3 → Euclid3 → Vec3C}
    (hθ0 : ∀ i, MemH0CurlOn Ω (θ0Tilde i) (curlθ0Tilde i))
    (hθ0ε : ∀ i, MemH0CurlOn Ω (θ0Tildeε i) (curlθ0Tildeε i))
    (hθ1 : ∀ i, MemH0CurlOn Ω (θ1 i) (curlθ1 i))
    (hθ1ε : ∀ i, MemH0CurlOn Ω (θ1ε i) (curlθ1ε i))
    {M₀ M₁ e₀ e₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (he₀ : 0 ≤ e₀) (he₁ : 0 ≤ e₁)
    (hbdd₀ : ∀ i, hcurlNormOn Ω (θ0Tilde i) (curlθ0Tilde i) ≤ M₀ ∧
      hcurlNormOn Ω (θ0Tildeε i) (curlθ0Tildeε i) ≤ M₀)
    (hbdd₁ : ∀ i, hcurlNormOn Ω (θ1 i) (curlθ1 i) ≤ M₁ ∧
      hcurlNormOn Ω (θ1ε i) (curlθ1ε i) ≤ M₁)
    (herr₀ : ∀ i, hcurlNormOn Ω (θ0Tilde i - θ0Tildeε i) (curlθ0Tilde i - curlθ0Tildeε i) ≤ e₀)
    (herr₁ : ∀ i, hcurlNormOn Ω (θ1 i - θ1ε i) (curlθ1 i - curlθ1ε i) ≤ e₁)
    {M_tot : ℝ} (hMtot : ∀ i,
      l2NormOn B (fun ξ ↦ θ1 i ξ + theta0Total θ0Tilde i ξ) ≤ M_tot ∧
      l2NormOn B (fun ξ ↦ θ1ε i ξ + theta0Total θ0Tildeε i ξ) ≤ M_tot)
    (i j : Fin 3) :
    |(mptN0Matrix B Ω α μr curlθ0Tilde - mptN0Matrix B Ω α μr curlθ0Tildeε) i j| ≤
        (α ^ 3 / 2) * max 1 μr⁻¹ * M₀ * e₀ ∧
      |(mptRMatrix B Ω α μr curlθ1 - mptRMatrix B Ω α μr curlθ1ε) i j| ≤
        (α ^ 3 / 2) * max 1 μr⁻¹ * M₁ * e₁ ∧
      |(mptRtildeMatrix B Ω α μr curlθ0Tilde curlθ1 -
          mptRtildeMatrix B Ω α μr curlθ0Tildeε curlθ1ε) i j| ≤
        (α ^ 3 / 2) * max 1 μr⁻¹ * (M₀ * e₀ + M₁ * e₁) ∧
      |(mptIMatrix B α ν θ0Tilde θ1 - mptIMatrix B α ν θ0Tildeε θ1ε) i j| ≤
        (α ^ 3 / 2) * ν * M_tot * (e₁ + e₀) := by
  have hm_max_pos : 0 < max 1 μr⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left 1 μr⁻¹)
  have hN0 : |(mptN0Matrix B Ω α μr curlθ0Tilde - mptN0Matrix B Ω α μr curlθ0Tildeε) i j| ≤
      (α ^ 3 / 2) * max 1 μr⁻¹ * M₀ * e₀ := by
    refine (abs_mptN0Matrix_sub_le hB hα hμr hθ0 hθ0ε i j).trans ?_
    have hp1 : hcurlNormOn Ω (θ0Tilde i - θ0Tildeε i) (curlθ0Tilde i - curlθ0Tildeε i) *
        hcurlNormOn Ω (θ0Tildeε j) (curlθ0Tildeε j) ≤ e₀ * M₀ :=
      mul_le_mul (herr₀ i) (hbdd₀ j).2 (hcurlNormOn_nonneg _ _ _) he₀
    have hp2 : hcurlNormOn Ω (θ0Tilde i) (curlθ0Tilde i) *
        hcurlNormOn Ω (θ0Tilde j - θ0Tildeε j) (curlθ0Tilde j - curlθ0Tildeε j) ≤ M₀ * e₀ :=
      mul_le_mul (hbdd₀ i).1 (herr₀ j) (hcurlNormOn_nonneg _ _ _) hM₀
    calc (α ^ 3 / 4) * max 1 μr⁻¹ * _
        ≤ (α ^ 3 / 4) * max 1 μr⁻¹ * (e₀ * M₀ + M₀ * e₀) :=
          mul_le_mul_of_nonneg_left (add_le_add hp1 hp2) (by positivity)
      _ = (α ^ 3 / 2) * max 1 μr⁻¹ * M₀ * e₀ := by ring
  have hR : |(mptRMatrix B Ω α μr curlθ1 - mptRMatrix B Ω α μr curlθ1ε) i j| ≤
      (α ^ 3 / 2) * max 1 μr⁻¹ * M₁ * e₁ := by
    refine (abs_mptRMatrix_sub_le hB hα hμr hθ1 hθ1ε i j).trans ?_
    have hp1 : hcurlNormOn Ω (θ1 i - θ1ε i) (curlθ1 i - curlθ1ε i) *
        hcurlNormOn Ω (θ1ε j) (curlθ1ε j) ≤ e₁ * M₁ :=
      mul_le_mul (herr₁ i) (hbdd₁ j).2 (hcurlNormOn_nonneg _ _ _) he₁
    have hp2 : hcurlNormOn Ω (θ1 i) (curlθ1 i) *
        hcurlNormOn Ω (θ1 j - θ1ε j) (curlθ1 j - curlθ1ε j) ≤ M₁ * e₁ :=
      mul_le_mul (hbdd₁ i).1 (herr₁ j) (hcurlNormOn_nonneg _ _ _) hM₁
    calc (α ^ 3 / 4) * max 1 μr⁻¹ * _
        ≤ (α ^ 3 / 4) * max 1 μr⁻¹ * (e₁ * M₁ + M₁ * e₁) :=
          mul_le_mul_of_nonneg_left (add_le_add hp1 hp2) (by positivity)
      _ = (α ^ 3 / 2) * max 1 μr⁻¹ * M₁ * e₁ := by ring
  have hRt : |(mptRtildeMatrix B Ω α μr curlθ0Tilde curlθ1 -
      mptRtildeMatrix B Ω α μr curlθ0Tildeε curlθ1ε) i j| ≤
      (α ^ 3 / 2) * max 1 μr⁻¹ * (M₀ * e₀ + M₁ * e₁) := by
    have hsplit : (mptRtildeMatrix B Ω α μr curlθ0Tilde curlθ1 -
        mptRtildeMatrix B Ω α μr curlθ0Tildeε curlθ1ε) i j =
        (mptN0Matrix B Ω α μr curlθ0Tilde - mptN0Matrix B Ω α μr curlθ0Tildeε) i j +
        (mptRMatrix B Ω α μr curlθ1 - mptRMatrix B Ω α μr curlθ1ε) i j := by
      simp only [Matrix.sub_apply, mptRtildeMatrix_apply]; ring
    rw [hsplit]
    exact (abs_add_le _ _).trans ((add_le_add hN0 hR).trans_eq (by ring))
  have hI : |(mptIMatrix B α ν θ0Tilde θ1 - mptIMatrix B α ν θ0Tildeε θ1ε) i j| ≤
      (α ^ 3 / 2) * ν * M_tot * (e₁ + e₀) := by
    refine (abs_mptIMatrix_sub_le hsub hbddB hα hν hθ0 hθ0ε hθ1 hθ1ε i j).trans ?_
    have hMtot_nn : 0 ≤ M_tot := (l2NormOn_nonneg _ _).trans (hMtot j).2
    have hesum_nn : 0 ≤ e₁ + e₀ := add_nonneg he₁ he₀
    have hp1 : (hcurlNormOn Ω (θ1 i - θ1ε i) (curlθ1 i - curlθ1ε i) +
        hcurlNormOn Ω (θ0Tilde i - θ0Tildeε i) (curlθ0Tilde i - curlθ0Tildeε i)) *
        l2NormOn B (fun ξ ↦ θ1ε j ξ + theta0Total θ0Tildeε j ξ) ≤ (e₁ + e₀) * M_tot :=
      mul_le_mul (add_le_add (herr₁ i) (herr₀ i)) (hMtot j).2 (l2NormOn_nonneg _ _) hesum_nn
    have hp2 : l2NormOn B (fun ξ ↦ θ1 i ξ + theta0Total θ0Tilde i ξ) *
        (hcurlNormOn Ω (θ1 j - θ1ε j) (curlθ1 j - curlθ1ε j) +
        hcurlNormOn Ω (θ0Tilde j - θ0Tildeε j) (curlθ0Tilde j - curlθ0Tildeε j)) ≤
        M_tot * (e₁ + e₀) :=
      mul_le_mul (hMtot i).1 (add_le_add (herr₁ j) (herr₀ j))
        (add_nonneg (hcurlNormOn_nonneg _ _ _) (hcurlNormOn_nonneg _ _ _)) hMtot_nn
    calc (α ^ 3 / 4) * ν * _
        ≤ (α ^ 3 / 4) * ν * ((e₁ + e₀) * M_tot + M_tot * (e₁ + e₀)) :=
          mul_le_mul_of_nonneg_left (add_le_add hp1 hp2) (by positivity)
      _ = (α ^ 3 / 2) * ν * M_tot * (e₁ + e₀) := by ring
  exact ⟨hN0, hR, hRt, hI⟩

/-! ### Frobenius Commutator Error Estimates and Appendix B Residual Indicators -/

private lemma commutator_sub_eq (A Aε B Bε : Matrix (Fin 3) (Fin 3) ℝ) :
    (A * B - B * A) - (Aε * Bε - Bε * Aε) =
      ((A - Aε) * B - B * (A - Aε)) + (Aε * (B - Bε) - (B - Bε) * Aε) := by
  simp only [sub_mul, mul_sub]; abel_nf

/-- Frobenius-norm bound on the commutator perturbation:
$\|[A, B] - [A_\varepsilon, B_\varepsilon]\|_F \le
2 \|B\|_F \|A - A_\varepsilon\|_F + 2 \|A_\varepsilon\|_F \|B - B_\varepsilon\|_F$
(and symmetrically $\le 2 \|B_\varepsilon\|_F \|A - A_\varepsilon\|_F +
2 \|A\|_F \|B - B_\varepsilon\|_F$). -/
theorem frobenius_commutator_sub_le (A Aε B Bε : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖(A * B - B * A) - (Aε * Bε - Bε * Aε)‖ ≤
      2 * ‖B‖ * ‖A - Aε‖ + 2 * ‖Aε‖ * ‖B - Bε‖ ∧
    ‖(A * B - B * A) - (Aε * Bε - Bε * Aε)‖ ≤
      2 * ‖Bε‖ * ‖A - Aε‖ + 2 * ‖A‖ * ‖B - Bε‖ := by
  have h1 : ‖(A * B - B * A) - (Aε * Bε - Bε * Aε)‖ ≤
      2 * ‖B‖ * ‖A - Aε‖ + 2 * ‖Aε‖ * ‖B - Bε‖ := by
    rw [commutator_sub_eq]
    calc ‖((A - Aε) * B - B * (A - Aε)) + (Aε * (B - Bε) - (B - Bε) * Aε)‖
        ≤ ‖(A - Aε) * B - B * (A - Aε)‖ + ‖Aε * (B - Bε) - (B - Bε) * Aε‖ :=
          norm_add_le _ _
      _ ≤ (‖(A - Aε) * B‖ + ‖B * (A - Aε)‖) + (‖Aε * (B - Bε)‖ + ‖(B - Bε) * Aε‖) :=
          add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
      _ ≤ (‖A - Aε‖ * ‖B‖ + ‖B‖ * ‖A - Aε‖) + (‖Aε‖ * ‖B - Bε‖ + ‖B - Bε‖ * ‖Aε‖) :=
          add_le_add
            (add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _))
            (add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _))
      _ = 2 * ‖B‖ * ‖A - Aε‖ + 2 * ‖Aε‖ * ‖B - Bε‖ := by ring
  have h2 : ‖(A * B - B * A) - (Aε * Bε - Bε * Aε)‖ ≤
      2 * ‖Bε‖ * ‖A - Aε‖ + 2 * ‖A‖ * ‖B - Bε‖ := by
    have heq : (A * B - B * A) - (Aε * Bε - Bε * Aε) =
        ((A - Aε) * Bε - Bε * (A - Aε)) + (A * (B - Bε) - (B - Bε) * A) := by
      simp only [sub_mul, mul_sub]; abel
    rw [heq]
    calc ‖((A - Aε) * Bε - Bε * (A - Aε)) + (A * (B - Bε) - (B - Bε) * A)‖
        ≤ ‖(A - Aε) * Bε - Bε * (A - Aε)‖ + ‖A * (B - Bε) - (B - Bε) * A‖ :=
          norm_add_le _ _
      _ ≤ (‖(A - Aε) * Bε‖ + ‖Bε * (A - Aε)‖) + (‖A * (B - Bε)‖ + ‖(B - Bε) * A‖) :=
          add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
      _ ≤ (‖A - Aε‖ * ‖Bε‖ + ‖Bε‖ * ‖A - Aε‖) + (‖A‖ * ‖B - Bε‖ + ‖B - Bε‖ * ‖A‖) :=
          add_le_add
            (add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _))
            (add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _))
      _ = 2 * ‖Bε‖ * ‖A - Aε‖ + 2 * ‖A‖ * ‖B - Bε‖ := by ring
  exact ⟨h1, h2⟩

/-- Frobenius commutator regularization error bound for $\mathcal{Z}$
(`mptnumanalpaperv8.tex`). -/
theorem mptCommZ_reg_error_le (R Rε I Iε : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖mptCommZ R I - mptCommZ Rε Iε‖ ≤
      2 * (‖I‖ * ‖R - Rε‖ + ‖Rε‖ * ‖I - Iε‖) := by
  rw [mptCommZ_def, mptCommZ_def]
  exact (frobenius_commutator_sub_le R Rε I Iε).1.trans_eq (by ring)

/-- Frobenius commutator regularization error bound for $\mathcal{Z}^{(0)}$
(`mptnumanalpaperv8.tex`). -/
theorem mptCommZ0_reg_error_le (N0 N0ε I Iε : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖mptCommZ0 N0 I - mptCommZ0 N0ε Iε‖ ≤
      2 * (‖I‖ * ‖N0 - N0ε‖ + ‖N0ε‖ * ‖I - Iε‖) := by
  rw [mptCommZ0_def, mptCommZ0_def]
  exact (frobenius_commutator_sub_le N0 N0ε I Iε).1.trans_eq (by ring)

/-- Exact combined Frobenius commutator regularization error bound for $\tilde{\mathcal{Z}}$:
$\|\tilde{\mathcal{Z}} - \tilde{\mathcal{Z}}^\varepsilon\|_F \le
2(\|\mathcal{I}\|_F \|\tilde{\mathcal{R}} - \tilde{\mathcal{R}}^\varepsilon\|_F +
\|\tilde{\mathcal{R}}^\varepsilon\|_F \|\mathcal{I} - \mathcal{I}^\varepsilon\|_F)$. -/
theorem mptCommZtilde_reg_error_exact_le
    (N0 N0ε R Rε I Iε : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖mptCommZtilde (N0 + R) I - mptCommZtilde (N0ε + Rε) Iε‖ ≤
      2 * (‖I‖ * ‖(N0 + R) - (N0ε + Rε)‖ + ‖N0ε + Rε‖ * ‖I - Iε‖) := by
  rw [mptCommZtilde_def, mptCommZtilde_def]
  exact (frobenius_commutator_sub_le (N0 + R) (N0ε + Rε) I Iε).1.trans_eq (by ring)

/-- Split Frobenius commutator regularization error bound for $\tilde{\mathcal{Z}}$
(`mptnumanalpaperv8.tex`):
$\|\tilde{\mathcal{Z}} - \tilde{\mathcal{Z}}^\varepsilon\|_F \le
2(\|\mathcal{I}\|_F (\|\mathcal{N}^0 - \mathcal{N}^{0,\varepsilon}\|_F +
\|\mathcal{R} - \mathcal{R}^\varepsilon\|_F) +
(\|\mathcal{N}^{0,\varepsilon}\|_F + \|\mathcal{R}^\varepsilon\|_F)
\|\mathcal{I} - \mathcal{I}^\varepsilon\|_F)$. -/
theorem mptCommZtilde_reg_error_le (N0 N0ε R Rε I Iε : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖mptCommZtilde (N0 + R) I - mptCommZtilde (N0ε + Rε) Iε‖ ≤
      2 * (‖I‖ * (‖N0 - N0ε‖ + ‖R - Rε‖) + (‖N0ε‖ + ‖Rε‖) * ‖I - Iε‖) := by
  have h1 : ‖(N0 + R) - (N0ε + Rε)‖ ≤ ‖N0 - N0ε‖ + ‖R - Rε‖ := by
    have heq : (N0 + R) - (N0ε + Rε) = (N0 - N0ε) + (R - Rε) := by abel
    rw [heq]; exact norm_add_le _ _
  have h2 : ‖N0ε + Rε‖ ≤ ‖N0ε‖ + ‖Rε‖ := norm_add_le _ _
  refine (mptCommZtilde_reg_error_exact_le N0 N0ε R Rε I Iε).trans ?_
  have hI : 0 ≤ ‖I‖ := norm_nonneg _
  have hdI : 0 ≤ ‖I - Iε‖ := norm_nonneg _
  gcongr

/-- Constant-free symmetric residual error indicator matrix $\eta^{\mathcal{N}^0}$
from Appendix B (`mptnumanalpaperv8.tex`, Section B):
$(\eta^{\mathcal{N}^0})_{ij} = \frac{\alpha^3}{4}\int_\Omega \tilde{\mu}_r^{-1}
(\nabla \times (\boldsymbol{\theta}_i^{(0)} - \boldsymbol{\theta}_i^{(0),\varepsilon}) \cdot
\nabla \times \overline{\boldsymbol{\theta}_j^{(0),\varepsilon}} +
\nabla \times \boldsymbol{\theta}_i^{(0),\varepsilon} \cdot
\nabla \times (\overline{\boldsymbol{\theta}_j^{(0)} -
\boldsymbol{\theta}_j^{(0),\varepsilon}}))$. -/
noncomputable def regErrorIndN0 (B Ω : Set Euclid3) (α μr : ℝ)
    (curlθ0Tildeε curlDiff0 : Fin 3 → Euclid3 → Vec3C) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    (α ^ 3 / 4) * ∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
      (RCLike.re ⟪curlDiff0 i ξ, curlθ0Tildeε j ξ⟫_ℂ +
        RCLike.re ⟪curlθ0Tildeε i ξ, curlDiff0 j ξ⟫_ℂ)

/-- Entrywise evaluation of `regErrorIndN0`. -/
@[simp, grind =]
lemma regErrorIndN0_apply (B Ω : Set Euclid3) (α μr : ℝ)
    (curlθ0Tildeε curlDiff0 : Fin 3 → Euclid3 → Vec3C) (i j : Fin 3) :
    regErrorIndN0 B Ω α μr curlθ0Tildeε curlDiff0 i j =
      (α ^ 3 / 4) * ∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
        (RCLike.re ⟪curlDiff0 i ξ, curlθ0Tildeε j ξ⟫_ℂ +
          RCLike.re ⟪curlθ0Tildeε i ξ, curlDiff0 j ξ⟫_ℂ) := by
  rw [regErrorIndN0, Matrix.of_apply]

/-- Constant-free symmetric residual error indicator matrix $\eta^{\mathcal{R}}$
from Appendix B:
$(\eta^{\mathcal{R}})_{ij} = -\frac{\alpha^3}{4}\int_\Omega \tilde{\mu}_r^{-1}
(\nabla \times (\boldsymbol{\theta}_i^{(1)} - \boldsymbol{\theta}_i^{(1),\varepsilon}) \cdot
\nabla \times \overline{\boldsymbol{\theta}_j^{(1),\varepsilon}} +
\nabla \times \boldsymbol{\theta}_i^{(1),\varepsilon} \cdot
\nabla \times (\overline{\boldsymbol{\theta}_j^{(1)} -
\boldsymbol{\theta}_j^{(1),\varepsilon}}))$. -/
noncomputable def regErrorIndR (B Ω : Set Euclid3) (α μr : ℝ)
    (curlθ1ε curlDiff1 : Fin 3 → Euclid3 → Vec3C) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    -(α ^ 3 / 4) * ∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
      (RCLike.re ⟪curlDiff1 i ξ, curlθ1ε j ξ⟫_ℂ +
        RCLike.re ⟪curlθ1ε i ξ, curlDiff1 j ξ⟫_ℂ)

/-- Entrywise evaluation of `regErrorIndR`. -/
@[simp, grind =]
lemma regErrorIndR_apply (B Ω : Set Euclid3) (α μr : ℝ)
    (curlθ1ε curlDiff1 : Fin 3 → Euclid3 → Vec3C) (i j : Fin 3) :
    regErrorIndR B Ω α μr curlθ1ε curlDiff1 i j =
      -(α ^ 3 / 4) * ∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
        (RCLike.re ⟪curlDiff1 i ξ, curlθ1ε j ξ⟫_ℂ +
          RCLike.re ⟪curlθ1ε i ξ, curlDiff1 j ξ⟫_ℂ) := by
  rw [regErrorIndR, Matrix.of_apply]

/-- Constant-free symmetric residual error indicator matrix $\eta^{\mathcal{I}}$
from Appendix B:
$(\eta^{\mathcal{I}})_{ij} = \frac{\alpha^3 \nu}{4}\int_B
(\mathbf{d}_i \cdot \overline{\mathbf{u}_j^\varepsilon} +
\mathbf{u}_i^\varepsilon \cdot \overline{\mathbf{d}_j})$, where
$\mathbf{u}_k^\varepsilon = \boldsymbol{\theta}_k^{(1),\varepsilon} +
\boldsymbol{\theta}_k^{(0),\varepsilon}$ and
$\mathbf{d}_k = (\boldsymbol{\theta}_k^{(1)} - \boldsymbol{\theta}_k^{(1),\varepsilon}) +
(\tilde{\boldsymbol{\theta}}_k^{(0)} - \tilde{\boldsymbol{\theta}}_k^{(0),\varepsilon})$. -/
noncomputable def regErrorIndI (B : Set Euclid3) (α ν : ℝ)
    (θ0Tildeε θ1ε diff0 diff1 : Fin 3 → Euclid3 → Vec3C) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    (α ^ 3 / 4) * ∫ ξ in B, ν *
      (RCLike.re ⟪diff1 i ξ + diff0 i ξ, θ1ε j ξ + theta0Total θ0Tildeε j ξ⟫_ℂ +
        RCLike.re ⟪θ1ε i ξ + theta0Total θ0Tildeε i ξ, diff1 j ξ + diff0 j ξ⟫_ℂ)

/-- Entrywise evaluation of `regErrorIndI`. -/
@[simp, grind =]
lemma regErrorIndI_apply (B : Set Euclid3) (α ν : ℝ)
    (θ0Tildeε θ1ε diff0 diff1 : Fin 3 → Euclid3 → Vec3C) (i j : Fin 3) :
    regErrorIndI B α ν θ0Tildeε θ1ε diff0 diff1 i j =
      (α ^ 3 / 4) * ∫ ξ in B, ν *
        (RCLike.re ⟪diff1 i ξ + diff0 i ξ, θ1ε j ξ + theta0Total θ0Tildeε j ξ⟫_ℂ +
          RCLike.re ⟪θ1ε i ξ + theta0Total θ0Tildeε i ξ, diff1 j ξ + diff0 j ξ⟫_ℂ) := by
  rw [regErrorIndI, Matrix.of_apply]

/-- Exact symmetric bilinear expansion of `mptN0Matrix - mptN0Matrix_ε` into `regErrorIndN0` plus
the quadratic remainder matrix `Q0` in the field difference `curlθ0Tilde - curlθ0Tildeε`. -/
theorem mptN0Matrix_sub_eq_regErrorIndN0_add_quad {B Ω : Set Euclid3} (hB : MeasurableSet B)
    (α : ℝ) {μr : ℝ} (hμr : 0 < μr)
    {curlθ0Tilde curlθ0Tildeε : Fin 3 → Euclid3 → Vec3C}
    (hc0 : ∀ i, MemLp (curlθ0Tilde i) 2 (volume.restrict Ω))
    (hc0ε : ∀ i, MemLp (curlθ0Tildeε i) 2 (volume.restrict Ω)) :
    mptN0Matrix B Ω α μr curlθ0Tilde - mptN0Matrix B Ω α μr curlθ0Tildeε =
      regErrorIndN0 B Ω α μr curlθ0Tildeε (curlθ0Tilde - curlθ0Tildeε) +
        Matrix.of fun i j ↦
          (α ^ 3 / 4) * ∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
            RCLike.re ⟪(curlθ0Tilde - curlθ0Tildeε) i ξ,
              (curlθ0Tilde - curlθ0Tildeε) j ξ⟫_ℂ := by
  have hint {u v : Euclid3 → Vec3C} (hu : MemLp u 2 (volume.restrict Ω))
      (hv : MemLp v 2 (volume.restrict Ω)) :
      Integrable (fun ξ ↦ (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪u ξ, v ξ⟫_ℂ)
        (volume.restrict Ω) :=
    ((RCLike.reCLM (K := ℂ)).integrable_comp (hu.integrable_inner hv)).bdd_mul
      (c := max 1 μr⁻¹) (aestronglyMeasurable_inv_piecewisePermeability hB μr)
      (.of_forall fun ξ ↦ by
        simpa [Real.norm_eq_abs] using abs_inv_piecewisePermeability_le_max B hμr ξ)
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, mptN0Matrix_apply,
    regErrorIndN0_apply]
  let d : Fin 3 → Euclid3 → Vec3C := curlθ0Tilde - curlθ0Tildeε
  have hd (k : Fin 3) : MemLp (d k) 2 (volume.restrict Ω) := (hc0 k).sub (hc0ε k)
  have hid (ξ : Euclid3) :
      (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪curlθ0Tilde i ξ, curlθ0Tilde j ξ⟫_ℂ -
        (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪curlθ0Tildeε i ξ, curlθ0Tildeε j ξ⟫_ℂ =
      (piecewisePermeability B μr ξ)⁻¹ *
        (RCLike.re ⟪d i ξ, curlθ0Tildeε j ξ⟫_ℂ + RCLike.re ⟪curlθ0Tildeε i ξ, d j ξ⟫_ℂ) +
      (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪d i ξ, d j ξ⟫_ℂ := by
    have hsplit : curlθ0Tilde i ξ = d i ξ + curlθ0Tildeε i ξ := by simp [d]
    have hsplitj : curlθ0Tilde j ξ = d j ξ + curlθ0Tildeε j ξ := by simp [d]
    rw [hsplit, hsplitj, inner_add_left, inner_add_right, inner_add_right,
      map_add (RCLike.re (K := ℂ)), map_add (RCLike.re (K := ℂ)),
      map_add (RCLike.re (K := ℂ))]
    ring
  have h1 := hint (hc0 i) (hc0 j)
  have h2 := hint (hc0ε i) (hc0ε j)
  have h3 : Integrable (fun ξ ↦ (piecewisePermeability B μr ξ)⁻¹ *
      (RCLike.re ⟪d i ξ, curlθ0Tildeε j ξ⟫_ℂ + RCLike.re ⟪curlθ0Tildeε i ξ, d j ξ⟫_ℂ))
      (volume.restrict Ω) := by
    convert (hint (hd i) (hc0ε j)).add (hint (hc0ε i) (hd j)) using 1
    ext ξ; dsimp only [Pi.add_apply]; ring
  have h4 := hint (hd i) (hd j)
  have hint_eq : (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
        RCLike.re ⟪curlθ0Tilde i ξ, curlθ0Tilde j ξ⟫_ℂ) -
      (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
        RCLike.re ⟪curlθ0Tildeε i ξ, curlθ0Tildeε j ξ⟫_ℂ) =
      (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
        (RCLike.re ⟪d i ξ, curlθ0Tildeε j ξ⟫_ℂ + RCLike.re ⟪curlθ0Tildeε i ξ, d j ξ⟫_ℂ)) +
      (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪d i ξ, d j ξ⟫_ℂ) := by
    rw [← integral_sub h1 h2, ← integral_add h3 h4]
    exact integral_congr_ae (.of_forall hid)
  calc (α ^ 3 * (if i = j then ∫ _ in B, (1 - μr⁻¹) else 0) +
          (α ^ 3 / 4) * ∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
            RCLike.re ⟪curlθ0Tilde i ξ, curlθ0Tilde j ξ⟫_ℂ) -
        (α ^ 3 * (if i = j then ∫ _ in B, (1 - μr⁻¹) else 0) +
          (α ^ 3 / 4) * ∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
            RCLike.re ⟪curlθ0Tildeε i ξ, curlθ0Tildeε j ξ⟫_ℂ)
      = (α ^ 3 / 4) * ((∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
          RCLike.re ⟪curlθ0Tilde i ξ, curlθ0Tilde j ξ⟫_ℂ) -
        (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
          RCLike.re ⟪curlθ0Tildeε i ξ, curlθ0Tildeε j ξ⟫_ℂ)) := by ring
    _ = (α ^ 3 / 4) * ((∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
          (RCLike.re ⟪d i ξ, curlθ0Tildeε j ξ⟫_ℂ + RCLike.re ⟪curlθ0Tildeε i ξ, d j ξ⟫_ℂ)) +
        (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪d i ξ, d j ξ⟫_ℂ)) := by
          rw [hint_eq]
    _ = _ := by dsimp [d]; ring

/-- Exact symmetric bilinear expansion of `mptRMatrix - mptRMatrix_ε` into `regErrorIndR` plus
the quadratic remainder matrix in the field difference `curlθ1 - curlθ1ε`. -/
theorem mptRMatrix_sub_eq_regErrorIndR_add_quad {B Ω : Set Euclid3} (hB : MeasurableSet B)
    (α : ℝ) {μr : ℝ} (hμr : 0 < μr)
    {curlθ1 curlθ1ε : Fin 3 → Euclid3 → Vec3C}
    (hc1 : ∀ i, MemLp (curlθ1 i) 2 (volume.restrict Ω))
    (hc1ε : ∀ i, MemLp (curlθ1ε i) 2 (volume.restrict Ω)) :
    mptRMatrix B Ω α μr curlθ1 - mptRMatrix B Ω α μr curlθ1ε =
      regErrorIndR B Ω α μr curlθ1ε (curlθ1 - curlθ1ε) +
        Matrix.of fun i j ↦
          -(α ^ 3 / 4) * ∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
            RCLike.re ⟪(curlθ1 - curlθ1ε) i ξ, (curlθ1 - curlθ1ε) j ξ⟫_ℂ := by
  have hint {u v : Euclid3 → Vec3C} (hu : MemLp u 2 (volume.restrict Ω))
      (hv : MemLp v 2 (volume.restrict Ω)) :
      Integrable (fun ξ ↦ (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪u ξ, v ξ⟫_ℂ)
        (volume.restrict Ω) :=
    ((RCLike.reCLM (K := ℂ)).integrable_comp (hu.integrable_inner hv)).bdd_mul
      (c := max 1 μr⁻¹) (aestronglyMeasurable_inv_piecewisePermeability hB μr)
      (.of_forall fun ξ ↦ by
        simpa [Real.norm_eq_abs] using abs_inv_piecewisePermeability_le_max B hμr ξ)
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, mptRMatrix_apply,
    regErrorIndR_apply]
  let d : Fin 3 → Euclid3 → Vec3C := curlθ1 - curlθ1ε
  have hd (k : Fin 3) : MemLp (d k) 2 (volume.restrict Ω) := (hc1 k).sub (hc1ε k)
  have h1 := hint (hc1 i) (hc1 j)
  have h2 := hint (hc1ε i) (hc1ε j)
  have h3 : Integrable (fun ξ ↦ (piecewisePermeability B μr ξ)⁻¹ *
      (RCLike.re ⟪d i ξ, curlθ1ε j ξ⟫_ℂ + RCLike.re ⟪curlθ1ε i ξ, d j ξ⟫_ℂ))
      (volume.restrict Ω) := by
    convert (hint (hd i) (hc1ε j)).add (hint (hc1ε i) (hd j)) using 1
    ext ξ; dsimp only [Pi.add_apply]; ring
  have h4 := hint (hd i) (hd j)
  have hint_eq : (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
        RCLike.re ⟪curlθ1 i ξ, curlθ1 j ξ⟫_ℂ) -
      (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
        RCLike.re ⟪curlθ1ε i ξ, curlθ1ε j ξ⟫_ℂ) =
      (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
        (RCLike.re ⟪d i ξ, curlθ1ε j ξ⟫_ℂ + RCLike.re ⟪curlθ1ε i ξ, d j ξ⟫_ℂ)) +
      (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪d i ξ, d j ξ⟫_ℂ) := by
    rw [← integral_sub h1 h2, ← integral_add h3 h4]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only [Pi.sub_apply, Pi.add_apply]
    have hsplit : curlθ1 i ξ = d i ξ + curlθ1ε i ξ := by simp [d]
    have hsplitj : curlθ1 j ξ = d j ξ + curlθ1ε j ξ := by simp [d]
    rw [hsplit, hsplitj, inner_add_left, inner_add_right, inner_add_right,
      map_add (RCLike.re (K := ℂ)), map_add (RCLike.re (K := ℂ)),
      map_add (RCLike.re (K := ℂ))]
    ring
  calc -(α ^ 3 / 4) * (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
          RCLike.re ⟪curlθ1 i ξ, curlθ1 j ξ⟫_ℂ) -
        -(α ^ 3 / 4) * (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
          RCLike.re ⟪curlθ1ε i ξ, curlθ1ε j ξ⟫_ℂ)
      = -(α ^ 3 / 4) * ((∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
          RCLike.re ⟪curlθ1 i ξ, curlθ1 j ξ⟫_ℂ) -
        (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
          RCLike.re ⟪curlθ1ε i ξ, curlθ1ε j ξ⟫_ℂ)) := by ring
    _ = _ := by rw [hint_eq]; dsimp [d]; ring

/-- Exact symmetric bilinear expansion of `mptIMatrix - mptIMatrix_ε` into `regErrorIndI` plus
the quadratic remainder matrix in `diff1 + diff0`. -/
theorem mptIMatrix_sub_eq_regErrorIndI_add_quad {B : Set Euclid3} (α ν : ℝ)
    {θ0Tilde θ0Tildeε θ1 θ1ε : Fin 3 → Euclid3 → Vec3C}
    (htot : ∀ i, MemLp (fun ξ ↦ θ1 i ξ + theta0Total θ0Tilde i ξ) 2 (volume.restrict B))
    (htotε : ∀ i, MemLp (fun ξ ↦ θ1ε i ξ + theta0Total θ0Tildeε i ξ) 2 (volume.restrict B)) :
    mptIMatrix B α ν θ0Tilde θ1 - mptIMatrix B α ν θ0Tildeε θ1ε =
      regErrorIndI B α ν θ0Tildeε θ1ε (θ0Tilde - θ0Tildeε) (θ1 - θ1ε) +
        Matrix.of fun i j ↦
          (α ^ 3 / 4) * ∫ ξ in B, ν *
            RCLike.re ⟪(θ1 - θ1ε) i ξ + (θ0Tilde - θ0Tildeε) i ξ,
              (θ1 - θ1ε) j ξ + (θ0Tilde - θ0Tildeε) j ξ⟫_ℂ := by
  let u : Fin 3 → Euclid3 → Vec3C := fun k ξ ↦ θ1 k ξ + theta0Total θ0Tilde k ξ
  let uε : Fin 3 → Euclid3 → Vec3C := fun k ξ ↦ θ1ε k ξ + theta0Total θ0Tildeε k ξ
  let d : Fin 3 → Euclid3 → Vec3C := fun k ξ ↦ (θ1 - θ1ε) k ξ + (θ0Tilde - θ0Tildeε) k ξ
  have hd (k : Fin 3) : MemLp (d k) 2 (volume.restrict B) := by
    have heq : d k = fun ξ ↦ u k ξ - uε k ξ := funext fun ξ ↦ by
      simp only [d, u, uε, Pi.sub_apply, theta0Total_apply]; abel_nf
    rw [heq]; exact (htot k).sub (htotε k)
  have hint {f g : Euclid3 → Vec3C} (hf : MemLp f 2 (volume.restrict B))
      (hg : MemLp g 2 (volume.restrict B)) :
      Integrable (fun ξ ↦ ν * RCLike.re ⟪f ξ, g ξ⟫_ℂ) (volume.restrict B) :=
    ((RCLike.reCLM (K := ℂ)).integrable_comp (hf.integrable_inner hg)).const_mul ν
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, mptIMatrix_apply,
    regErrorIndI_apply]
  have h1 := hint (htot i) (htot j)
  have h2 := hint (htotε i) (htotε j)
  have h3 : Integrable (fun ξ ↦ ν * (RCLike.re ⟪d i ξ, uε j ξ⟫_ℂ + RCLike.re ⟪uε i ξ, d j ξ⟫_ℂ))
      (volume.restrict B) := by
    convert (hint (hd i) (htotε j)).add (hint (htotε i) (hd j)) using 1
    ext ξ; dsimp only [Pi.add_apply, uε]; ring
  have h4 := hint (hd i) (hd j)
  have hint_eq : (∫ ξ in B, ν * RCLike.re ⟪u i ξ, u j ξ⟫_ℂ) -
      (∫ ξ in B, ν * RCLike.re ⟪uε i ξ, uε j ξ⟫_ℂ) =
      (∫ ξ in B, ν * (RCLike.re ⟪d i ξ, uε j ξ⟫_ℂ + RCLike.re ⟪uε i ξ, d j ξ⟫_ℂ)) +
      (∫ ξ in B, ν * RCLike.re ⟪d i ξ, d j ξ⟫_ℂ) := by
    rw [← integral_sub h1 h2, ← integral_add h3 h4]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only [Pi.sub_apply, Pi.add_apply]
    change ν * RCLike.re ⟪u i ξ, u j ξ⟫_ℂ - ν * RCLike.re ⟪uε i ξ, uε j ξ⟫_ℂ =
      ν * (RCLike.re ⟪d i ξ, uε j ξ⟫_ℂ + RCLike.re ⟪uε i ξ, d j ξ⟫_ℂ) +
      ν * RCLike.re ⟪d i ξ, d j ξ⟫_ℂ
    have hsi : u i ξ = d i ξ + uε i ξ := by
      simp only [u, uε, d, Pi.sub_apply, theta0Total_apply]; abel_nf
    have hsj : u j ξ = d j ξ + uε j ξ := by
      simp only [u, uε, d, Pi.sub_apply, theta0Total_apply]; abel_nf
    rw [hsi, hsj]
    simp only [inner_add_left, inner_add_right, map_add (RCLike.re (K := ℂ))]
    ring
  calc (α ^ 3 / 4) * (∫ ξ in B, ν * RCLike.re ⟪u i ξ, u j ξ⟫_ℂ) -
        (α ^ 3 / 4) * (∫ ξ in B, ν * RCLike.re ⟪uε i ξ, uε j ξ⟫_ℂ)
      = (α ^ 3 / 4) * ((∫ ξ in B, ν * RCLike.re ⟪u i ξ, u j ξ⟫_ℂ) -
          (∫ ξ in B, ν * RCLike.re ⟪uε i ξ, uε j ξ⟫_ℂ)) := by ring
    _ = _ := by rw [hint_eq]; dsimp [u, uε, d]; ring

/-- Constant-free commutator Frobenius error indicator $\eta^{\mathcal{Z}}$
(`mptnumanalpaperv8.tex`):
$\eta^{\mathcal{Z}} := 2(\|\mathcal{I}^\varepsilon\|_F \|\eta^{\mathcal{R}}\|_F +
\|\mathcal{R}^\varepsilon\|_F \|\eta^{\mathcal{I}}\|_F)$. -/
noncomputable def commErrorIndZ (Rε Iε ηR ηI : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  2 * (‖Iε‖ * ‖ηR‖ + ‖Rε‖ * ‖ηI‖)

/-- Definitional unfolding of `commErrorIndZ`. -/
@[grind =]
lemma commErrorIndZ_def (Rε Iε ηR ηI : Matrix (Fin 3) (Fin 3) ℝ) :
    commErrorIndZ Rε Iε ηR ηI = 2 * (‖Iε‖ * ‖ηR‖ + ‖Rε‖ * ‖ηI‖) := by
  rw [commErrorIndZ]

/-- Constant-free commutator Frobenius error indicator $\eta^{\mathcal{Z}^{(0)}}$
(`mptnumanalpaperv8.tex`):
$\eta^{\mathcal{Z}^{(0)}} := 2(\|\mathcal{I}^\varepsilon\|_F \|\eta^{\mathcal{N}^0}\|_F +
\|\mathcal{N}^{0,\varepsilon}\|_F \|\eta^{\mathcal{I}}\|_F)$. -/
noncomputable def commErrorIndZ0 (N0ε Iε ηN0 ηI : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  2 * (‖Iε‖ * ‖ηN0‖ + ‖N0ε‖ * ‖ηI‖)

/-- Definitional unfolding of `commErrorIndZ0`. -/
@[grind =]
lemma commErrorIndZ0_def (N0ε Iε ηN0 ηI : Matrix (Fin 3) (Fin 3) ℝ) :
    commErrorIndZ0 N0ε Iε ηN0 ηI = 2 * (‖Iε‖ * ‖ηN0‖ + ‖N0ε‖ * ‖ηI‖) := by
  rw [commErrorIndZ0]

/-- Constant-free commutator Frobenius error indicator $\eta^{\tilde{\mathcal{Z}}}$
(`mptnumanalpaperv8.tex`):
$\eta^{\tilde{\mathcal{Z}}} := 2(\|\mathcal{I}^\varepsilon\|_F (\|\eta^{\mathcal{N}^0}\|_F +
\|\eta^{\mathcal{R}}\|_F) + (\|\mathcal{N}^{0,\varepsilon}\|_F + \|\mathcal{R}^\varepsilon\|_F)
\|\eta^{\mathcal{I}}\|_F)$. -/
noncomputable def commErrorIndZtilde (N0ε Rε Iε ηN0 ηR ηI : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  2 * (‖Iε‖ * (‖ηN0‖ + ‖ηR‖) + (‖N0ε‖ + ‖Rε‖) * ‖ηI‖)

/-- Definitional unfolding of `commErrorIndZtilde`. -/
@[grind =]
lemma commErrorIndZtilde_def (N0ε Rε Iε ηN0 ηR ηI : Matrix (Fin 3) (Fin 3) ℝ) :
    commErrorIndZtilde N0ε Rε Iε ηN0 ηR ηI =
      2 * (‖Iε‖ * (‖ηN0‖ + ‖ηR‖) + (‖N0ε‖ + ‖Rε‖) * ‖ηI‖) := by
  rw [commErrorIndZtilde]

/-- Exact linear-indicator-plus-quadratic-remainder bound for `mptCommZ` (Appendix B): whenever
$R - R_\varepsilon = \eta^{\mathcal{R}} + Q_{\mathcal{R}}$ and
$I - I_\varepsilon = \eta^{\mathcal{I}} + Q_{\mathcal{I}}$, we have
$\|\mathcal{Z} - \mathcal{Z}^\varepsilon\|_F \le \eta^{\mathcal{Z}} +
2(\|I_\varepsilon\|_F \|Q_{\mathcal{R}}\|_F + \|R_\varepsilon\|_F \|Q_{\mathcal{I}}\|_F +
\|R - R_\varepsilon\|_F \|I - I_\varepsilon\|_F)$. -/
theorem mptCommZ_error_le_commErrorIndZ_add_quad
    (R Rε I Iε ηR QR ηI QI : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R - Rε = ηR + QR) (hI : I - Iε = ηI + QI) :
    ‖mptCommZ R I - mptCommZ Rε Iε‖ ≤
      commErrorIndZ Rε Iε ηR ηI +
        2 * (‖Iε‖ * ‖QR‖ + ‖Rε‖ * ‖QI‖ + ‖R - Rε‖ * ‖I - Iε‖) := by
  have heq : mptCommZ R I - mptCommZ Rε Iε =
      ((R - Rε) * Iε - Iε * (R - Rε)) + (Rε * (I - Iε) - (I - Iε) * Rε) +
        ((R - Rε) * (I - Iε) - (I - Iε) * (R - Rε)) := by
    simp only [mptCommZ_def, sub_mul, mul_sub]; abel
  rw [heq, hR, hI]
  have h1 : ‖(ηR + QR) * Iε - Iε * (ηR + QR)‖ ≤ 2 * (‖Iε‖ * ‖ηR‖ + ‖Iε‖ * ‖QR‖) := by
    calc ‖(ηR + QR) * Iε - Iε * (ηR + QR)‖
        ≤ ‖(ηR + QR) * Iε‖ + ‖Iε * (ηR + QR)‖ := norm_sub_le _ _
      _ ≤ ‖ηR + QR‖ * ‖Iε‖ + ‖Iε‖ * ‖ηR + QR‖ :=
          add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)
      _ ≤ (‖ηR‖ + ‖QR‖) * ‖Iε‖ + ‖Iε‖ * (‖ηR‖ + ‖QR‖) := by
          gcongr <;> exact norm_add_le _ _
      _ = 2 * (‖Iε‖ * ‖ηR‖ + ‖Iε‖ * ‖QR‖) := by ring
  have h2 : ‖Rε * (ηI + QI) - (ηI + QI) * Rε‖ ≤ 2 * (‖Rε‖ * ‖ηI‖ + ‖Rε‖ * ‖QI‖) := by
    calc ‖Rε * (ηI + QI) - (ηI + QI) * Rε‖
        ≤ ‖Rε * (ηI + QI)‖ + ‖(ηI + QI) * Rε‖ := norm_sub_le _ _
      _ ≤ ‖Rε‖ * ‖ηI + QI‖ + ‖ηI + QI‖ * ‖Rε‖ :=
          add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)
      _ ≤ ‖Rε‖ * (‖ηI‖ + ‖QI‖) + (‖ηI‖ + ‖QI‖) * ‖Rε‖ := by
          gcongr <;> exact norm_add_le _ _
      _ = 2 * (‖Rε‖ * ‖ηI‖ + ‖Rε‖ * ‖QI‖) := by ring
  have h3 : ‖(ηR + QR) * (ηI + QI) - (ηI + QI) * (ηR + QR)‖ ≤
      2 * (‖ηR + QR‖ * ‖ηI + QI‖) := by
    calc ‖(ηR + QR) * (ηI + QI) - (ηI + QI) * (ηR + QR)‖
        ≤ ‖(ηR + QR) * (ηI + QI)‖ + ‖(ηI + QI) * (ηR + QR)‖ := norm_sub_le _ _
      _ ≤ ‖ηR + QR‖ * ‖ηI + QI‖ + ‖ηI + QI‖ * ‖ηR + QR‖ :=
          add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)
      _ = 2 * (‖ηR + QR‖ * ‖ηI + QI‖) := by ring
  have htri3 : ‖((ηR + QR) * Iε - Iε * (ηR + QR)) + (Rε * (ηI + QI) - (ηI + QI) * Rε) +
      ((ηR + QR) * (ηI + QI) - (ηI + QI) * (ηR + QR))‖ ≤
      (‖(ηR + QR) * Iε - Iε * (ηR + QR)‖ + ‖Rε * (ηI + QI) - (ηI + QI) * Rε‖) +
        ‖(ηR + QR) * (ηI + QI) - (ηI + QI) * (ηR + QR)‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  calc ‖((ηR + QR) * Iε - Iε * (ηR + QR)) + (Rε * (ηI + QI) - (ηI + QI) * Rε) +
          ((ηR + QR) * (ηI + QI) - (ηI + QI) * (ηR + QR))‖
      ≤ (‖(ηR + QR) * Iε - Iε * (ηR + QR)‖ + ‖Rε * (ηI + QI) - (ηI + QI) * Rε‖) +
          ‖(ηR + QR) * (ηI + QI) - (ηI + QI) * (ηR + QR)‖ := htri3
    _ ≤ (2 * (‖Iε‖ * ‖ηR‖ + ‖Iε‖ * ‖QR‖) + 2 * (‖Rε‖ * ‖ηI‖ + ‖Rε‖ * ‖QI‖)) +
          2 * (‖ηR + QR‖ * ‖ηI + QI‖) := add_le_add (add_le_add h1 h2) h3
    _ = commErrorIndZ Rε Iε ηR ηI +
          2 * (‖Iε‖ * ‖QR‖ + ‖Rε‖ * ‖QI‖ + ‖ηR + QR‖ * ‖ηI + QI‖) := by
        rw [commErrorIndZ_def]; ring

/-- Exact linear-indicator-plus-quadratic-remainder bound for `mptCommZ0` (Appendix B). -/
theorem mptCommZ0_error_le_commErrorIndZ0_add_quad
    (N0 N0ε I Iε ηN0 QN0 ηI QI : Matrix (Fin 3) (Fin 3) ℝ)
    (hN0 : N0 - N0ε = ηN0 + QN0) (hI : I - Iε = ηI + QI) :
    ‖mptCommZ0 N0 I - mptCommZ0 N0ε Iε‖ ≤
      commErrorIndZ0 N0ε Iε ηN0 ηI +
        2 * (‖Iε‖ * ‖QN0‖ + ‖N0ε‖ * ‖QI‖ + ‖N0 - N0ε‖ * ‖I - Iε‖) := by
  simpa [mptCommZ_def, mptCommZ0_def, commErrorIndZ0_def, commErrorIndZ_def] using
    mptCommZ_error_le_commErrorIndZ_add_quad N0 N0ε I Iε ηN0 QN0 ηI QI hN0 hI

/-- Exact linear-indicator-plus-quadratic-remainder bound for `mptCommZtilde` (Appendix B). -/
theorem mptCommZtilde_error_le_commErrorIndZtilde_add_quad
    (N0 N0ε R Rε I Iε ηN0 QN0 ηR QR ηI QI : Matrix (Fin 3) (Fin 3) ℝ)
    (hN0 : N0 - N0ε = ηN0 + QN0) (hR : R - Rε = ηR + QR) (hI : I - Iε = ηI + QI) :
    ‖mptCommZtilde (N0 + R) I - mptCommZtilde (N0ε + Rε) Iε‖ ≤
      commErrorIndZtilde N0ε Rε Iε ηN0 ηR ηI +
        2 * (‖Iε‖ * (‖QN0‖ + ‖QR‖) + (‖N0ε‖ + ‖Rε‖) * ‖QI‖ +
          ‖(N0 + R) - (N0ε + Rε)‖ * ‖I - Iε‖) := by
  have hsum : (N0 + R) - (N0ε + Rε) = (ηN0 + ηR) + (QN0 + QR) := by
    calc (N0 + R) - (N0ε + Rε)
        = (N0 - N0ε) + (R - Rε) := by abel
      _ = (ηN0 + QN0) + (ηR + QR) := by rw [hN0, hR]
      _ = (ηN0 + ηR) + (QN0 + QR) := by abel
  have hcore := mptCommZ_error_le_commErrorIndZ_add_quad (N0 + R) (N0ε + Rε) I Iε
    (ηN0 + ηR) (QN0 + QR) ηI QI hsum hI
  have hIε : 0 ≤ ‖Iε‖ := norm_nonneg _
  have hηI : 0 ≤ ‖ηI‖ := norm_nonneg _
  have hQI : 0 ≤ ‖QI‖ := norm_nonneg _
  have htri1 : ‖ηN0 + ηR‖ ≤ ‖ηN0‖ + ‖ηR‖ := norm_add_le _ _
  have htri2 : ‖N0ε + Rε‖ ≤ ‖N0ε‖ + ‖Rε‖ := norm_add_le _ _
  have htri3 : ‖QN0 + QR‖ ≤ ‖QN0‖ + ‖QR‖ := norm_add_le _ _
  rw [mptCommZtilde_def, mptCommZtilde_def, commErrorIndZtilde_def]
  rw [mptCommZ_def, mptCommZ_def, commErrorIndZ_def] at hcore
  refine hcore.trans ?_
  calc 2 * (‖Iε‖ * ‖ηN0 + ηR‖ + ‖N0ε + Rε‖ * ‖ηI‖) +
        2 * (‖Iε‖ * ‖QN0 + QR‖ + ‖N0ε + Rε‖ * ‖QI‖ +
          ‖(N0 + R) - (N0ε + Rε)‖ * ‖I - Iε‖)
      ≤ 2 * (‖Iε‖ * (‖ηN0‖ + ‖ηR‖) + (‖N0ε‖ + ‖Rε‖) * ‖ηI‖) +
          2 * (‖Iε‖ * (‖QN0‖ + ‖QR‖) + (‖N0ε‖ + ‖Rε‖) * ‖QI‖ +
            ‖(N0 + R) - (N0ε + Rε)‖ * ‖I - Iε‖) := by gcongr

end Papers.arxiv_2502_13038
