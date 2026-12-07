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

public import Papers.arxiv_2502_13038.MPTRegularizationErrors
public import Papers.arxiv_2502_13038.RotationMetrics

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Regularization Rate Estimates for MPT Tensors and Commutators

This module completes the Section 5.2 rate estimates of P. D. Ledger, W. R. B. Lionheart, and
J. Elgy, *"How far are two symmetric matrices from commuting? With an application to object
characterisation and identification in metal detection"* (`arXiv:2502.13038v1`), under standard
Lean axioms.

## Main declarations

* **Section 5.2 rate estimates (Lemma 5.3, eqs. 56a–c)**:
  - `Papers.arxiv_2502_13038.abs_mptN0Matrix_sub_three_term_le`,
    `Papers.arxiv_2502_13038.abs_mptRMatrix_sub_three_term_le`,
    `Papers.arxiv_2502_13038.abs_mptIMatrix_sub_five_term_le`: three-term and five-term
    Cauchy–Schwarz expansions of the MPT regularization tensor differences.
  - `Papers.arxiv_2502_13038.lemma_5_3_mptN0_rate_le`,
    `Papers.arxiv_2502_13038.lemma_5_3_mptR_rate_le`,
    `Papers.arxiv_2502_13038.lemma_5_3_mptI_rate_le`,
    `Papers.arxiv_2502_13038.lemma_5_3_mptI_reg_rate_le`: explicit $\varepsilon, \nu$ rate
    bounds matching Lemma 5.3 eqs. (56a)–(56c) for both shared and regularized magnetostatic
    background fields.
* **Section 5.2 four-term commutator bounds & eqs. (59), (61), (62)**:
  - `Papers.arxiv_2502_13038.frobenius_matrixCommutator_sub_four_term_le`,
    `Papers.arxiv_2502_13038.frobenius_mptCommZ_sub_four_term_le`,
    `Papers.arxiv_2502_13038.frobenius_mptCommZ0_sub_four_term_le`,
    `Papers.arxiv_2502_13038.frobenius_mptCommZtilde_sub_four_term_le`: four-term Frobenius
    commutator perturbation inequalities.
  - `Papers.arxiv_2502_13038.mptCommZ_rate_of_norm_sub_le`,
    `Papers.arxiv_2502_13038.mptCommZ0_rate_of_norm_sub_le`,
    `Papers.arxiv_2502_13038.mptCommZtilde_rate_of_norm_sub_le`,
    `Papers.arxiv_2502_13038.mptCommZ_eps_rate_le`,
    `Papers.arxiv_2502_13038.mptCommZ0_eps_rate_le`,
    `Papers.arxiv_2502_13038.mptCommZtilde_eps_rate_le`,
    `Papers.arxiv_2502_13038.mptCommZtilde_printed_R_without_tilde_counterexample`:
    leading-order $\varepsilon, \nu$ Frobenius commutator perturbation bounds and counterexample for
    printed eq. (62).

## Source correspondence

Corresponds to `arXiv:2502.13038v1` (`mptnumanalpaperv8.tex`):
* Section 5.2 (lines 842–1026): Lemma 5.3 (eqs. 56a–c) and commutator rate estimates
  (eqs. 59, 61, 62). (Appendix B alternative tensor splitting and weak-form penalty indicators
  continue in `AposterioriIndicators`.)

## Formalization Notes

* Printed Section 5.2 eq. (62) (`mptnumanalpaperv8.tex:1022–1023`) writes
  `ν * ‖Rε‖ + ν * ‖R‖` instead of `ν * ‖Rtildeε‖ + ν * ‖Rtilde‖` in the bound for
  `‖Ztilde - Ztildeε‖`; `mptCommZtilde_eps_rate_le` uses the repaired `Rtilde, Rtildeε` norms and
  `mptCommZtilde_printed_R_without_tilde_counterexample` refutes the printed `R, Rε` form.
* The leading-order bounds `mptCommZ_eps_rate_le`, `mptCommZ0_eps_rate_le`, and
  `mptCommZtilde_eps_rate_le` make the paper's small-parameter regime explicit via `ε ≤ 1` and
  `ε * ν ≤ 1`, absorbing quadratic `(ε * ν)^2` and `ε^2` terms into the `O(ε)` constant `C`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_13038

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### Section 5.2: Three- and Five-Term Expansions and Exact Lemma 5.3 Rate Bounds -/

/-- Symmetry of `l2NormOn` under argument subtraction. -/
lemma l2NormOn_sub_comm (S : Set Euclid3) (u v : Euclid3 → Vec3C) :
    l2NormOn S (u - v) = l2NormOn S (v - u) := by
  simp only [l2NormOn_def, Pi.sub_apply, norm_sub_rev]

/-- Symmetry of `hcurlNormOn` under simultaneous field and curl subtraction. -/
lemma hcurlNormOn_sub_comm (Ω : Set Euclid3) (u v curlu curlv : Euclid3 → Vec3C) :
    hcurlNormOn Ω (u - v) (curlu - curlv) = hcurlNormOn Ω (v - u) (curlv - curlu) := by
  simp only [hcurlNormOn_def, Pi.sub_apply, norm_sub_rev]

private lemma aestronglyMeasurable_inv_perm {B Ω : Set Euclid3}
    (hB : MeasurableSet B) (μr : ℝ) :
    AEStronglyMeasurable (fun ξ ↦ (piecewisePermeability B μr ξ)⁻¹) (volume.restrict Ω) :=
  ((measurable_piecewisePermeability hB μr).inv).aestronglyMeasurable

private lemma abs_inv_perm_le_max (B : Set Euclid3) {μr : ℝ} (hμr : 0 < μr) (ξ : Euclid3) :
    |(piecewisePermeability B μr ξ)⁻¹| ≤ max 1 μr⁻¹ := by
  rw [abs_of_pos (inv_piecewisePermeability_pos B hμr ξ)]
  exact inv_piecewisePermeability_le_max B μr ξ

private lemma add_fin3_le_two_mul_sum {f : Fin 3 → ℝ} (hf : ∀ n, 0 ≤ f n) (i j : Fin 3) :
    f i + f j ≤ 2 * ∑ n : Fin 3, f n := by
  have hi : f i ≤ ∑ n : Fin 3, f n := Finset.single_le_sum (fun n _ ↦ hf n) (Finset.mem_univ i)
  have hj : f j ≤ ∑ n : Fin 3, f n := Finset.single_le_sum (fun n _ ↦ hf n) (Finset.mem_univ j)
  linarith

/-- Three-term Cauchy–Schwarz bound for `mptN0Matrix - mptN0Matrix_ε`
(`mptnumanalpaperv8.tex`, Section 5.2, lines 883–893). -/
theorem abs_mptN0Matrix_sub_three_term_le {B Ω : Set Euclid3} (hB : MeasurableSet B)
    {α μr : ℝ} (hα : 0 < α) (hμr : 0 < μr)
    {curlθ0Tilde curlθ0Tildeε : Fin 3 → Euclid3 → Vec3C}
    (hc0 : ∀ k, MemLp (curlθ0Tilde k) 2 (volume.restrict Ω))
    (hc0ε : ∀ k, MemLp (curlθ0Tildeε k) 2 (volume.restrict Ω)) (i j : Fin 3) :
    |(mptN0Matrix B Ω α μr curlθ0Tilde - mptN0Matrix B Ω α μr curlθ0Tildeε) i j| ≤
      (α ^ 3 / 4) * max 1 μr⁻¹ *
        (l2NormOn Ω (curlθ0Tilde i - curlθ0Tildeε i) *
            l2NormOn Ω (curlθ0Tilde j - curlθ0Tildeε j) +
          l2NormOn Ω (curlθ0Tilde i - curlθ0Tildeε i) * l2NormOn Ω (curlθ0Tildeε j) +
          l2NormOn Ω (curlθ0Tilde j - curlθ0Tildeε j) * l2NormOn Ω (curlθ0Tildeε i)) := by
  have hm_pos : 0 < max 1 μr⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left 1 μr⁻¹)
  rw [mptN0Matrix_sub_eq_regErrorIndN0_add_quad hB α hμr hc0 hc0ε]
  simp only [Matrix.add_apply, regErrorIndN0_apply, Matrix.of_apply]
  let d : Fin 3 → Euclid3 → Vec3C := curlθ0Tilde - curlθ0Tildeε
  have hd (k : Fin 3) : MemLp (d k) 2 (volume.restrict Ω) := (hc0 k).sub (hc0ε k)
  have hint (u v : Euclid3 → Vec3C) (hu : MemLp u 2 (volume.restrict Ω))
      (hv : MemLp v 2 (volume.restrict Ω)) :
      Integrable (fun ξ ↦ (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪u ξ, v ξ⟫_ℂ)
        (volume.restrict Ω) :=
    ((RCLike.reCLM (K := ℂ)).integrable_comp (hu.integrable_inner hv)).bdd_mul
      (c := max 1 μr⁻¹) (aestronglyMeasurable_inv_perm hB μr)
      (.of_forall fun ξ ↦ by simpa [Real.norm_eq_abs] using abs_inv_perm_le_max B hμr ξ)
  have hsplit_ind : (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
      (RCLike.re ⟪d i ξ, curlθ0Tildeε j ξ⟫_ℂ + RCLike.re ⟪curlθ0Tildeε i ξ, d j ξ⟫_ℂ)) =
      (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪d i ξ, curlθ0Tildeε j ξ⟫_ℂ) +
      (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪curlθ0Tildeε i ξ, d j ξ⟫_ℂ) := by
    rw [← integral_add (hint _ _ (hd i) (hc0ε j)) (hint _ _ (hc0ε i) (hd j))]
    exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)
  rw [hsplit_ind]
  have hcs1 := abs_setIntegral_weighted_re_inner_le (S := Ω) hm_pos.le
    (abs_inv_perm_le_max B hμr) (hd i) (hc0ε j)
  have hcs2 := abs_setIntegral_weighted_re_inner_le (S := Ω) hm_pos.le
    (abs_inv_perm_le_max B hμr) (hc0ε i) (hd j)
  have hcs3 := abs_setIntegral_weighted_re_inner_le (S := Ω) hm_pos.le
    (abs_inv_perm_le_max B hμr) (hd i) (hd j)
  have hfactor : |(α ^ 3 / 4) * ((∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
        RCLike.re ⟪d i ξ, curlθ0Tildeε j ξ⟫_ℂ) +
      (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪curlθ0Tildeε i ξ, d j ξ⟫_ℂ)) +
      (α ^ 3 / 4) * ∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪d i ξ, d j ξ⟫_ℂ| ≤
      (α ^ 3 / 4) * (|∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
          RCLike.re ⟪d i ξ, curlθ0Tildeε j ξ⟫_ℂ| +
        |∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
          RCLike.re ⟪curlθ0Tildeε i ξ, d j ξ⟫_ℂ| +
        |∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪d i ξ, d j ξ⟫_ℂ|) := by
    have hpos : 0 < α ^ 3 / 4 := by positivity
    rw [← mul_add, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) hpos.le
  refine hfactor.trans ?_
  calc (α ^ 3 / 4) * _
      ≤ (α ^ 3 / 4) * (max 1 μr⁻¹ * l2NormOn Ω (d i) * l2NormOn Ω (curlθ0Tildeε j) +
          max 1 μr⁻¹ * l2NormOn Ω (curlθ0Tildeε i) * l2NormOn Ω (d j) +
          max 1 μr⁻¹ * l2NormOn Ω (d i) * l2NormOn Ω (d j)) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hcs1 hcs2) hcs3) (by positivity)
    _ = _ := by dsimp [d]; ring

/-- Three-term Cauchy–Schwarz bound for `mptRMatrix - mptRMatrix_ε`
(`mptnumanalpaperv8.tex`, Section 5.2, lines 905–915). -/
theorem abs_mptRMatrix_sub_three_term_le {B Ω : Set Euclid3} (hB : MeasurableSet B)
    {α μr : ℝ} (hα : 0 < α) (hμr : 0 < μr)
    {curlθ1 curlθ1ε : Fin 3 → Euclid3 → Vec3C}
    (hc1 : ∀ k, MemLp (curlθ1 k) 2 (volume.restrict Ω))
    (hc1ε : ∀ k, MemLp (curlθ1ε k) 2 (volume.restrict Ω)) (i j : Fin 3) :
    |(mptRMatrix B Ω α μr curlθ1 - mptRMatrix B Ω α μr curlθ1ε) i j| ≤
      (α ^ 3 / 4) * max 1 μr⁻¹ *
        (l2NormOn Ω (curlθ1 i - curlθ1ε i) * l2NormOn Ω (curlθ1 j - curlθ1ε j) +
          l2NormOn Ω (curlθ1 i - curlθ1ε i) * l2NormOn Ω (curlθ1ε j) +
          l2NormOn Ω (curlθ1 j - curlθ1ε j) * l2NormOn Ω (curlθ1ε i)) := by
  have heq : |(mptRMatrix B Ω α μr curlθ1 - mptRMatrix B Ω α μr curlθ1ε) i j| =
      |(mptN0Matrix B Ω α μr curlθ1 - mptN0Matrix B Ω α μr curlθ1ε) i j| := by
    simp only [Matrix.sub_apply, mptRMatrix_apply, mptN0Matrix_apply]
    rw [← abs_neg]; congr 1; ring
  rw [heq]
  exact abs_mptN0Matrix_sub_three_term_le hB hα hμr hc1 hc1ε i j

/-- Five-term Cauchy–Schwarz bound for `mptIMatrix` with shared magnetostatic background
`θ0Tilde` (`mptnumanalpaperv8.tex`, Section 5.2, lines 944–961). -/
theorem abs_mptIMatrix_sub_five_term_le {B : Set Euclid3} (hbddB : Bornology.IsBounded B)
    {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν)
    {θ0Tilde θ1 θ1ε : Fin 3 → Euclid3 → Vec3C}
    (hθ0 : ∀ k, MemLp (θ0Tilde k) 2 (volume.restrict B))
    (hθ1 : ∀ k, MemLp (θ1 k) 2 (volume.restrict B))
    (hθ1ε : ∀ k, MemLp (θ1ε k) 2 (volume.restrict B)) (i j : Fin 3) :
    |(mptIMatrix B α ν θ0Tilde θ1 - mptIMatrix B α ν θ0Tilde θ1ε) i j| ≤
      (α ^ 3 / 4) * ν *
        (l2NormOn B (θ1 i - θ1ε i) * l2NormOn B (θ1 j - θ1ε j) +
          l2NormOn B (θ1 i - θ1ε i) * l2NormOn B (theta0Total θ0Tilde j) +
          l2NormOn B (theta0Total θ0Tilde i) * l2NormOn B (θ1 j - θ1ε j) +
          l2NormOn B (θ1 i - θ1ε i) * l2NormOn B (θ1ε j) +
          l2NormOn B (θ1 j - θ1ε j) * l2NormOn B (θ1ε i)) := by
  let θ0 : Fin 3 → Euclid3 → Vec3C := theta0Total θ0Tilde
  let d : Fin 3 → Euclid3 → Vec3C := θ1 - θ1ε
  have h0 (k : Fin 3) : MemLp (θ0 k) 2 (volume.restrict B) := by
    rw [show θ0 k = θ0Tilde k + coordCrossField k from funext (theta0Total_apply θ0Tilde k)]
    exact (hθ0 k).add
      (memLp_two_of_continuous_on_bounded hbddB (contDiff_coordCrossField k).continuous)
  have hd (k : Fin 3) : MemLp (d k) 2 (volume.restrict B) := (hθ1 k).sub (hθ1ε k)
  have htot (k : Fin 3) : MemLp (fun ξ ↦ θ1 k ξ + θ0 k ξ) 2 (volume.restrict B) :=
    (hθ1 k).add (h0 k)
  have htotε (k : Fin 3) : MemLp (fun ξ ↦ θ1ε k ξ + θ0 k ξ) 2 (volume.restrict B) :=
    (hθ1ε k).add (h0 k)
  have hint (u v : Euclid3 → Vec3C) (hu : MemLp u 2 (volume.restrict B))
      (hv : MemLp v 2 (volume.restrict B)) :
      Integrable (fun ξ ↦ ν * RCLike.re ⟪u ξ, v ξ⟫_ℂ) (volume.restrict B) :=
    ((RCLike.reCLM (K := ℂ)).integrable_comp (hu.integrable_inner hv)).const_mul ν
  have h5_eq : (∫ ξ in B, ν * RCLike.re ⟪θ1 i ξ + θ0 i ξ, θ1 j ξ + θ0 j ξ⟫_ℂ) -
      (∫ ξ in B, ν * RCLike.re ⟪θ1ε i ξ + θ0 i ξ, θ1ε j ξ + θ0 j ξ⟫_ℂ) =
      (∫ ξ in B, ν * RCLike.re ⟪d i ξ, d j ξ⟫_ℂ) +
      (∫ ξ in B, ν * RCLike.re ⟪d i ξ, θ0 j ξ⟫_ℂ) +
      (∫ ξ in B, ν * RCLike.re ⟪θ0 i ξ, d j ξ⟫_ℂ) +
      (∫ ξ in B, ν * RCLike.re ⟪d i ξ, θ1ε j ξ⟫_ℂ) +
      (∫ ξ in B, ν * RCLike.re ⟪θ1ε i ξ, d j ξ⟫_ℂ) := by
    let f1 : Euclid3 → ℝ := fun x ↦ ν * RCLike.re ⟪d i x, d j x⟫_ℂ
    let f2 : Euclid3 → ℝ := fun x ↦ ν * RCLike.re ⟪d i x, θ0 j x⟫_ℂ
    let f3 : Euclid3 → ℝ := fun x ↦ ν * RCLike.re ⟪θ0 i x, d j x⟫_ℂ
    let f4 : Euclid3 → ℝ := fun x ↦ ν * RCLike.re ⟪d i x, θ1ε j x⟫_ℂ
    let f5 : Euclid3 → ℝ := fun x ↦ ν * RCLike.re ⟪θ1ε i x, d j x⟫_ℂ
    have hi1 : Integrable f1 (volume.restrict B) := hint _ _ (hd i) (hd j)
    have hi2 : Integrable f2 (volume.restrict B) := hint _ _ (hd i) (h0 j)
    have hi3 : Integrable f3 (volume.restrict B) := hint _ _ (h0 i) (hd j)
    have hi4 : Integrable f4 (volume.restrict B) := hint _ _ (hd i) (hθ1ε j)
    have hi5 : Integrable f5 (volume.restrict B) := hint _ _ (hθ1ε i) (hd j)
    have hi12 := hi1.add hi2
    have hi123 := hi12.add hi3
    have hi1234 := hi123.add hi4
    have hpt : (∫ ξ in B, (ν * RCLike.re ⟪θ1 i ξ + θ0 i ξ, θ1 j ξ + θ0 j ξ⟫_ℂ -
        ν * RCLike.re ⟪θ1ε i ξ + θ0 i ξ, θ1ε j ξ + θ0 j ξ⟫_ℂ)) =
        ∫ ξ in B, ((((f1 + f2) + f3) + f4) + f5) ξ := by
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only [f1, f2, f3, f4, f5, Pi.add_apply]
      have hsi : θ1 i ξ = d i ξ + θ1ε i ξ := by simp [d]
      have hsj : θ1 j ξ = d j ξ + θ1ε j ξ := by simp [d]
      rw [hsi, hsj]
      simp only [add_assoc, inner_add_left, inner_add_right, map_add (RCLike.re (K := ℂ))]
      ring
    exact (integral_sub (hint _ _ (htot i) (htot j)) (hint _ _ (htotε i) (htotε j))).symm.trans
      (hpt.trans ((integral_add hi1234 hi5).trans
        (congrArg (· + _) ((integral_add hi123 hi4).trans
          (congrArg (· + _) ((integral_add hi12 hi3).trans
            (congrArg (· + _) (integral_add hi1 hi2))))))))
  have hdiff : (mptIMatrix B α ν θ0Tilde θ1 - mptIMatrix B α ν θ0Tilde θ1ε) i j =
      (α ^ 3 / 4) * ((∫ ξ in B, ν * RCLike.re ⟪θ1 i ξ + θ0 i ξ, θ1 j ξ + θ0 j ξ⟫_ℂ) -
        (∫ ξ in B, ν * RCLike.re ⟪θ1ε i ξ + θ0 i ξ, θ1ε j ξ + θ0 j ξ⟫_ℂ)) := by
    simp only [Matrix.sub_apply, mptIMatrix_apply, θ0]; ring
  rw [hdiff, h5_eq, abs_mul, abs_of_pos (by positivity : 0 < α ^ 3 / 4)]
  have hw : ∀ ξ : Euclid3, |ν| ≤ ν := fun _ ↦ by rw [abs_of_pos hν]
  have hb1 := abs_setIntegral_weighted_re_inner_le (S := B) hν.le hw (hd i) (hd j)
  have hb2 := abs_setIntegral_weighted_re_inner_le (S := B) hν.le hw (hd i) (h0 j)
  have hb3 := abs_setIntegral_weighted_re_inner_le (S := B) hν.le hw (h0 i) (hd j)
  have hb4 := abs_setIntegral_weighted_re_inner_le (S := B) hν.le hw (hd i) (hθ1ε j)
  have hb5 := abs_setIntegral_weighted_re_inner_le (S := B) hν.le hw (hθ1ε i) (hd j)
  have htri : ∀ a₁ a₂ a₃ a₄ a₅ : ℝ, |a₁ + a₂ + a₃ + a₄ + a₅| ≤
      |a₁| + |a₂| + |a₃| + |a₄| + |a₅| := fun a₁ a₂ a₃ a₄ a₅ ↦ by
    linarith [abs_add_le (a₁ + a₂ + a₃ + a₄) a₅, abs_add_le (a₁ + a₂ + a₃) a₄,
      abs_add_le (a₁ + a₂) a₃, abs_add_le a₁ a₂]
  refine (mul_le_mul_of_nonneg_left ((htri _ _ _ _ _).trans
    (add_le_add (add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4) hb5))
    (by positivity)).trans_eq ?_
  dsimp [d, θ0]; ring

/-- **Lemma 5.3, Eq. (56a)** (`mptnumanalpaperv8.tex`):
entrywise $\varepsilon$-rate bound for $\mathcal{N}^{(0)} - \mathcal{N}^{(0),\varepsilon}$ with
explicit constant independent of $\alpha$, $\nu$, and $\varepsilon$. -/
theorem lemma_5_3_mptN0_rate_le {B Ω : Set Euclid3} (hB : MeasurableSet B)
    {α μr ε C₀ : ℝ} (hα : 0 < α) (hμr : 0 < μr) (hε : 0 ≤ ε) (hC₀ : 0 ≤ C₀)
    {θ0Tilde curlθ0Tilde θ0Tildeε curlθ0Tildeε : Fin 3 → Euclid3 → Vec3C}
    (hθ0 : ∀ k, MemH0CurlOn Ω (θ0Tilde k) (curlθ0Tilde k))
    (hθ0ε : ∀ k, MemH0CurlOn Ω (θ0Tildeε k) (curlθ0Tildeε k))
    (herr₀ : ∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tilde k) (curlθ0Tildeε k - curlθ0Tilde k) ≤
      C₀ * ε) (i j : Fin 3) :
    |(mptN0Matrix B Ω α μr curlθ0Tilde - mptN0Matrix B Ω α μr curlθ0Tildeε) i j| ≤
      ((1 / 4) * max 1 μr⁻¹ * max (C₀ ^ 2) (2 * C₀)) * ε * α ^ 3 *
        (ε + ∑ n : Fin 3, l2NormOn Ω (curlθ0Tildeε n)) := by
  have hm_pos : 0 < max 1 μr⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left 1 μr⁻¹)
  have hd_le (k : Fin 3) : l2NormOn Ω (curlθ0Tilde k - curlθ0Tildeε k) ≤ C₀ * ε := by
    rw [l2NormOn_sub_comm]
    exact (l2NormOn_curl_le_hcurlNormOn Ω _ _).trans (herr₀ k)
  refine (abs_mptN0Matrix_sub_three_term_le hB hα hμr
    (fun k ↦ (hθ0 k).2.1) (fun k ↦ (hθ0ε k).2.1) i j).trans ?_
  let S := ∑ n : Fin 3, l2NormOn Ω (curlθ0Tildeε n)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun n _ ↦ l2NormOn_nonneg Ω _
  have hq : l2NormOn Ω (curlθ0Tilde i - curlθ0Tildeε i) *
      l2NormOn Ω (curlθ0Tilde j - curlθ0Tildeε j) ≤ C₀ ^ 2 * ε ^ 2 := by
    calc l2NormOn Ω (curlθ0Tilde i - curlθ0Tildeε i) *
          l2NormOn Ω (curlθ0Tilde j - curlθ0Tildeε j)
        ≤ (C₀ * ε) * (C₀ * ε) :=
          mul_le_mul (hd_le i) (hd_le j) (l2NormOn_nonneg _ _) (by positivity)
      _ = C₀ ^ 2 * ε ^ 2 := by ring
  have hl1 : l2NormOn Ω (curlθ0Tilde i - curlθ0Tildeε i) * l2NormOn Ω (curlθ0Tildeε j) ≤
      C₀ * ε * l2NormOn Ω (curlθ0Tildeε j) :=
    mul_le_mul_of_nonneg_right (hd_le i) (l2NormOn_nonneg _ _)
  have hl2 : l2NormOn Ω (curlθ0Tilde j - curlθ0Tildeε j) * l2NormOn Ω (curlθ0Tildeε i) ≤
      C₀ * ε * l2NormOn Ω (curlθ0Tildeε i) :=
    mul_le_mul_of_nonneg_right (hd_le j) (l2NormOn_nonneg _ _)
  have hsum2 : l2NormOn Ω (curlθ0Tildeε j) + l2NormOn Ω (curlθ0Tildeε i) ≤ 2 * S :=
    add_fin3_le_two_mul_sum (fun n ↦ l2NormOn_nonneg Ω _) j i
  let K := max (C₀ ^ 2) (2 * C₀)
  have hK1 : C₀ ^ 2 ≤ K := le_max_left _ _
  have hK2 : 2 * C₀ ≤ K := le_max_right _ _
  have hinner : l2NormOn Ω (curlθ0Tilde i - curlθ0Tildeε i) *
        l2NormOn Ω (curlθ0Tilde j - curlθ0Tildeε j) +
      l2NormOn Ω (curlθ0Tilde i - curlθ0Tildeε i) * l2NormOn Ω (curlθ0Tildeε j) +
      l2NormOn Ω (curlθ0Tilde j - curlθ0Tildeε j) * l2NormOn Ω (curlθ0Tildeε i) ≤
      K * ε * (ε + S) := by
    have hlin : C₀ * ε * l2NormOn Ω (curlθ0Tildeε j) + C₀ * ε * l2NormOn Ω (curlθ0Tildeε i) ≤
        2 * C₀ * ε * S := by
      calc C₀ * ε * l2NormOn Ω (curlθ0Tildeε j) + C₀ * ε * l2NormOn Ω (curlθ0Tildeε i)
          = C₀ * ε * (l2NormOn Ω (curlθ0Tildeε j) + l2NormOn Ω (curlθ0Tildeε i)) := by ring
        _ ≤ C₀ * ε * (2 * S) := mul_le_mul_of_nonneg_left hsum2 (by positivity)
        _ = 2 * C₀ * ε * S := by ring
    have hk1 : C₀ ^ 2 * ε ^ 2 ≤ K * ε ^ 2 := mul_le_mul_of_nonneg_right hK1 (sq_nonneg ε)
    have hk2 : 2 * C₀ * ε * S ≤ K * ε * S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK2 hε) hS_nn
    linarith [hq, hl1, hl2, hlin, hk1, hk2]
  calc (α ^ 3 / 4) * max 1 μr⁻¹ * _
      ≤ (α ^ 3 / 4) * max 1 μr⁻¹ * (K * ε * (ε + S)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = ((1 / 4) * max 1 μr⁻¹ * K) * ε * α ^ 3 * (ε + S) := by ring

/-- **Lemma 5.3, Eq. (56b)** (`mptnumanalpaperv8.tex`):
entrywise $\varepsilon \nu$-rate bound for $\mathcal{R} - \mathcal{R}^\varepsilon$ with explicit
constant independent of $\alpha$, $\nu$, and $\varepsilon$. -/
theorem lemma_5_3_mptR_rate_le {B Ω : Set Euclid3} (hB : MeasurableSet B)
    {α μr ε ν C₁ : ℝ} (hα : 0 < α) (hμr : 0 < μr) (hε : 0 ≤ ε) (hν : 0 ≤ ν) (hC₁ : 0 ≤ C₁)
    {θ1 curlθ1 θ1ε curlθ1ε : Fin 3 → Euclid3 → Vec3C}
    (hθ1 : ∀ k, MemH0CurlOn Ω (θ1 k) (curlθ1 k))
    (hθ1ε : ∀ k, MemH0CurlOn Ω (θ1ε k) (curlθ1ε k))
    (herr₁ : ∀ k, hcurlNormOn Ω (θ1ε k - θ1 k) (curlθ1ε k - curlθ1 k) ≤ C₁ * ε * ν)
    (i j : Fin 3) :
    |(mptRMatrix B Ω α μr curlθ1 - mptRMatrix B Ω α μr curlθ1ε) i j| ≤
      ((1 / 4) * max 1 μr⁻¹ * max (C₁ ^ 2) (2 * C₁)) * ε * ν * α ^ 3 *
        (ε * ν + ∑ n : Fin 3, l2NormOn Ω (curlθ1ε n)) := by
  have heq : |(mptRMatrix B Ω α μr curlθ1 - mptRMatrix B Ω α μr curlθ1ε) i j| =
      |(mptN0Matrix B Ω α μr curlθ1 - mptN0Matrix B Ω α μr curlθ1ε) i j| := by
    simp only [Matrix.sub_apply, mptRMatrix_apply, mptN0Matrix_apply]
    rw [← abs_neg]; congr 1; ring
  rw [heq]
  have h := lemma_5_3_mptN0_rate_le hB hα hμr (mul_nonneg hε hν) hC₁ hθ1 hθ1ε
    (fun k ↦ (herr₁ k).trans_eq (by ring)) i j
  exact h.trans_eq (by ring)

/-- **Lemma 5.3, Eq. (56c)** for shared magnetostatic background `θ0Tilde`
(`mptnumanalpaperv8.tex`, lines 924–963): entrywise $\varepsilon \nu^2$-rate
bound for $\mathcal{I} - \mathcal{I}^\varepsilon$ with explicit constant independent of $\alpha$,
$\nu$, and $\varepsilon$. -/
theorem lemma_5_3_mptI_rate_le {B Ω : Set Euclid3} (hsub : B ⊆ Ω)
    (hbddB : Bornology.IsBounded B) {α ε ν C₁ : ℝ}
    (hα : 0 < α) (hε : 0 ≤ ε) (hν : 0 < ν) (hC₁ : 0 ≤ C₁)
    {θ0Tilde curlθ0Tilde θ1 curlθ1 θ1ε curlθ1ε : Fin 3 → Euclid3 → Vec3C}
    (hθ0 : ∀ k, MemH0CurlOn Ω (θ0Tilde k) (curlθ0Tilde k))
    (hθ1 : ∀ k, MemH0CurlOn Ω (θ1 k) (curlθ1 k))
    (hθ1ε : ∀ k, MemH0CurlOn Ω (θ1ε k) (curlθ1ε k))
    (herr₁ : ∀ k, hcurlNormOn Ω (θ1ε k - θ1 k) (curlθ1ε k - curlθ1 k) ≤ C₁ * ε * ν)
    (i j : Fin 3) :
    |(mptIMatrix B α ν θ0Tilde θ1 - mptIMatrix B α ν θ0Tilde θ1ε) i j| ≤
      ((1 / 4) * max (2 * C₁ * ∑ n : Fin 3, l2NormOn B (theta0Total θ0Tilde n))
        (max (C₁ ^ 2) (2 * C₁))) * ε * ν ^ 2 * α ^ 3 *
        (1 + ε * ν + ∑ n : Fin 3, l2NormOn B (θ1ε n)) := by
  have h0B (k : Fin 3) : MemLp (θ0Tilde k) 2 (volume.restrict B) :=
    (hθ0 k).1.mono_measure (Measure.restrict_mono hsub le_rfl)
  have h1B (k : Fin 3) : MemLp (θ1 k) 2 (volume.restrict B) :=
    (hθ1 k).1.mono_measure (Measure.restrict_mono hsub le_rfl)
  have h1εB (k : Fin 3) : MemLp (θ1ε k) 2 (volume.restrict B) :=
    (hθ1ε k).1.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hd_le (k : Fin 3) : l2NormOn B (θ1 k - θ1ε k) ≤ C₁ * (ε * ν) := by
    rw [l2NormOn_sub_comm]
    exact (l2NormOn_subset_le_hcurlNormOn hsub ((hθ1ε k).1.sub (hθ1 k).1)
      (curlθ1ε k - curlθ1 k)).trans ((herr₁ k).trans_eq (by ring))
  refine (abs_mptIMatrix_sub_five_term_le hbddB hα hν h0B h1B h1εB i j).trans ?_
  let M₀ := ∑ n : Fin 3, l2NormOn B (theta0Total θ0Tilde n)
  let S₁ := ∑ n : Fin 3, l2NormOn B (θ1ε n)
  have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg fun n _ ↦ l2NormOn_nonneg B _
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun n _ ↦ l2NormOn_nonneg B _
  have hεν_nn : 0 ≤ ε * ν := mul_nonneg hε hν.le
  have hq : l2NormOn B (θ1 i - θ1ε i) * l2NormOn B (θ1 j - θ1ε j) ≤
      C₁ ^ 2 * (ε * ν) * (ε * ν) := by
    calc l2NormOn B (θ1 i - θ1ε i) * l2NormOn B (θ1 j - θ1ε j)
        ≤ (C₁ * (ε * ν)) * (C₁ * (ε * ν)) :=
          mul_le_mul (hd_le i) (hd_le j) (l2NormOn_nonneg _ _) (by positivity)
      _ = C₁ ^ 2 * (ε * ν) * (ε * ν) := by ring
  have h0_sum : l2NormOn B (theta0Total θ0Tilde j) + l2NormOn B (theta0Total θ0Tilde i) ≤ 2 * M₀ :=
    add_fin3_le_two_mul_sum (fun n ↦ l2NormOn_nonneg B _) j i
  have h1_sum : l2NormOn B (θ1ε j) + l2NormOn B (θ1ε i) ≤ 2 * S₁ :=
    add_fin3_le_two_mul_sum (fun n ↦ l2NormOn_nonneg B _) j i
  have h_bg : l2NormOn B (θ1 i - θ1ε i) * l2NormOn B (theta0Total θ0Tilde j) +
      l2NormOn B (theta0Total θ0Tilde i) * l2NormOn B (θ1 j - θ1ε j) ≤
      (2 * C₁ * M₀) * (ε * ν) := by
    have ha := mul_le_mul_of_nonneg_right (hd_le i) (l2NormOn_nonneg B (theta0Total θ0Tilde j))
    have hb := mul_le_mul_of_nonneg_left (hd_le j) (l2NormOn_nonneg B (theta0Total θ0Tilde i))
    have hc : C₁ * (ε * ν) * (l2NormOn B (theta0Total θ0Tilde j) +
        l2NormOn B (theta0Total θ0Tilde i)) ≤ C₁ * (ε * ν) * (2 * M₀) :=
      mul_le_mul_of_nonneg_left h0_sum (by positivity)
    linarith
  have h_eddy : l2NormOn B (θ1 i - θ1ε i) * l2NormOn B (θ1ε j) +
      l2NormOn B (θ1 j - θ1ε j) * l2NormOn B (θ1ε i) ≤ (2 * C₁) * (ε * ν) * S₁ := by
    have ha := mul_le_mul_of_nonneg_right (hd_le i) (l2NormOn_nonneg B (θ1ε j))
    have hb := mul_le_mul_of_nonneg_right (hd_le j) (l2NormOn_nonneg B (θ1ε i))
    have hc : C₁ * (ε * ν) * (l2NormOn B (θ1ε j) + l2NormOn B (θ1ε i)) ≤
        C₁ * (ε * ν) * (2 * S₁) :=
      mul_le_mul_of_nonneg_left h1_sum (by positivity)
    linarith
  let K := max (2 * C₁ * M₀) (max (C₁ ^ 2) (2 * C₁))
  have hK0 : 2 * C₁ * M₀ ≤ K := le_max_left _ _
  have hK1 : C₁ ^ 2 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK2 : 2 * C₁ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hinner : l2NormOn B (θ1 i - θ1ε i) * l2NormOn B (θ1 j - θ1ε j) +
      l2NormOn B (θ1 i - θ1ε i) * l2NormOn B (theta0Total θ0Tilde j) +
      l2NormOn B (theta0Total θ0Tilde i) * l2NormOn B (θ1 j - θ1ε j) +
      l2NormOn B (θ1 i - θ1ε i) * l2NormOn B (θ1ε j) +
      l2NormOn B (θ1 j - θ1ε j) * l2NormOn B (θ1ε i) ≤
      K * (ε * ν) * (1 + ε * ν + S₁) := by
    have hb0 : (2 * C₁ * M₀) * (ε * ν) ≤ K * (ε * ν) := mul_le_mul_of_nonneg_right hK0 hεν_nn
    have hb1 : C₁ ^ 2 * (ε * ν) * (ε * ν) ≤ K * (ε * ν) * (ε * ν) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK1 hεν_nn) hεν_nn
    have hb2 : (2 * C₁) * (ε * ν) * S₁ ≤ K * (ε * ν) * S₁ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK2 hεν_nn) hS₁_nn
    linarith [hq, h_bg, h_eddy, hb0, hb1, hb2]
  calc (α ^ 3 / 4) * ν * _
      ≤ (α ^ 3 / 4) * ν * (K * (ε * ν) * (1 + ε * ν + S₁)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = ((1 / 4) * K) * ε * ν ^ 2 * α ^ 3 * (1 + ε * ν + S₁) := by ring

/-- **Lemma 5.3, Eq. (56c)** for regularized magnetostatic background `θ0Tildeε`:
entrywise perturbation bound for `mptIMatrix B α ν θ0Tilde θ1 - mptIMatrix B α ν θ0Tildeε θ1ε`
incorporating both $C_0 \varepsilon$ and $C_1 \varepsilon \nu$ error contributions. -/
theorem lemma_5_3_mptI_reg_rate_le {B Ω : Set Euclid3} (hsub : B ⊆ Ω)
    (hbddB : Bornology.IsBounded B) {α ε ν C₀ C₁ : ℝ}
    (hα : 0 < α) (hε : 0 ≤ ε) (hν : 0 < ν) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    {θ0Tilde curlθ0Tilde θ0Tildeε curlθ0Tildeε : Fin 3 → Euclid3 → Vec3C}
    {θ1 curlθ1 θ1ε curlθ1ε : Fin 3 → Euclid3 → Vec3C}
    (hθ0 : ∀ k, MemH0CurlOn Ω (θ0Tilde k) (curlθ0Tilde k))
    (hθ0ε : ∀ k, MemH0CurlOn Ω (θ0Tildeε k) (curlθ0Tildeε k))
    (hθ1 : ∀ k, MemH0CurlOn Ω (θ1 k) (curlθ1 k))
    (hθ1ε : ∀ k, MemH0CurlOn Ω (θ1ε k) (curlθ1ε k))
    (herr₀ : ∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tilde k) (curlθ0Tildeε k - curlθ0Tilde k) ≤
      C₀ * ε)
    (herr₁ : ∀ k, hcurlNormOn Ω (θ1ε k - θ1 k) (curlθ1ε k - curlθ1 k) ≤ C₁ * ε * ν)
    (i j : Fin 3) :
    |(mptIMatrix B α ν θ0Tilde θ1 - mptIMatrix B α ν θ0Tildeε θ1ε) i j| ≤
      ((1 / 4) * max (2 * ∑ n : Fin 3, l2NormOn B (theta0Total θ0Tilde n)) 3) *
        (C₁ * ν + C₀) * ε * ν * α ^ 3 *
        (1 + (C₁ * ν + C₀) * ε + ∑ n : Fin 3, l2NormOn B (θ1ε n)) := by
  let δ : ℝ := (C₁ * ν + C₀) * ε
  have hδ_nn : 0 ≤ δ := by positivity
  have he0 (k : Fin 3) :
      hcurlNormOn Ω (θ0Tilde k - θ0Tildeε k) (curlθ0Tilde k - curlθ0Tildeε k) ≤ C₀ * ε := by
    rw [hcurlNormOn_sub_comm]; exact herr₀ k
  have he1 (k : Fin 3) :
      hcurlNormOn Ω (θ1 k - θ1ε k) (curlθ1 k - curlθ1ε k) ≤ C₁ * ε * ν := by
    rw [hcurlNormOn_sub_comm]; exact herr₁ k
  have hsum_err (k : Fin 3) :
      hcurlNormOn Ω (θ1 k - θ1ε k) (curlθ1 k - curlθ1ε k) +
        hcurlNormOn Ω (θ0Tilde k - θ0Tildeε k) (curlθ0Tilde k - curlθ0Tildeε k) ≤ δ :=
    (add_le_add (he1 k) (he0 k)).trans_eq (by dsimp [δ]; ring)
  let M₀ := ∑ n : Fin 3, l2NormOn B (theta0Total θ0Tilde n)
  let S₁ := ∑ n : Fin 3, l2NormOn B (θ1ε n)
  have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg fun n _ ↦ l2NormOn_nonneg B _
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun n _ ↦ l2NormOn_nonneg B _
  have h0B (k : Fin 3) : MemLp (theta0Total θ0Tilde k) 2 (volume.restrict B) := by
    rw [show theta0Total θ0Tilde k = θ0Tilde k + coordCrossField k from
      funext (theta0Total_apply θ0Tilde k)]
    exact ((hθ0 k).1.mono_measure (Measure.restrict_mono hsub le_rfl)).add
      (memLp_two_of_continuous_on_bounded hbddB (contDiff_coordCrossField k).continuous)
  have h0ε_sub_B (k : Fin 3) : MemLp (θ0Tildeε k - θ0Tilde k) 2 (volume.restrict B) :=
    ((hθ0ε k).1.sub (hθ0 k).1).mono_measure (Measure.restrict_mono hsub le_rfl)
  have h1εB (k : Fin 3) : MemLp (θ1ε k) 2 (volume.restrict B) :=
    (hθ1ε k).1.mono_measure (Measure.restrict_mono hsub le_rfl)
  have huε_le (k : Fin 3) :
      l2NormOn B (fun ξ ↦ θ1ε k ξ + theta0Total θ0Tildeε k ξ) ≤
        l2NormOn B (θ1ε k) + l2NormOn B (theta0Total θ0Tilde k) + δ := by
    have heq_uε : (fun ξ ↦ θ1ε k ξ + theta0Total θ0Tildeε k ξ) =
        (θ1ε k + theta0Total θ0Tilde k) + (θ0Tildeε k - θ0Tilde k) := by
      ext ξ; simp only [Pi.add_apply, Pi.sub_apply, theta0Total_apply]; abel_nf
    rw [heq_uε]
    have ht1 := l2NormOn_add_le ((h1εB k).add (h0B k)) (h0ε_sub_B k)
    have ht2 := l2NormOn_add_le (h1εB k) (h0B k)
    have hd0 : l2NormOn B (θ0Tildeε k - θ0Tilde k) ≤ δ :=
      ((l2NormOn_subset_le_hcurlNormOn hsub ((hθ0ε k).1.sub (hθ0 k).1)
        (curlθ0Tildeε k - curlθ0Tilde k)).trans (herr₀ k)).trans
        (by dsimp [δ]; nlinarith [mul_nonneg (mul_nonneg hC₁ hν.le) hε])
    linarith
  have hu_le (k : Fin 3) :
      l2NormOn B (fun ξ ↦ θ1 k ξ + theta0Total θ0Tilde k ξ) ≤
        l2NormOn B (θ1ε k) + l2NormOn B (theta0Total θ0Tilde k) + δ := by
    have heq_u : (fun ξ ↦ θ1 k ξ + theta0Total θ0Tilde k ξ) =
        (θ1ε k + theta0Total θ0Tilde k) + (θ1 k - θ1ε k) := by
      ext ξ; simp only [Pi.add_apply, Pi.sub_apply]; abel_nf
    rw [heq_u]
    have h1_sub_B : MemLp (θ1 k - θ1ε k) 2 (volume.restrict B) :=
      ((hθ1 k).1.sub (hθ1ε k).1).mono_measure (Measure.restrict_mono hsub le_rfl)
    have ht1 := l2NormOn_add_le ((h1εB k).add (h0B k)) h1_sub_B
    have ht2 := l2NormOn_add_le (h1εB k) (h0B k)
    have hd1 : l2NormOn B (θ1 k - θ1ε k) ≤ δ :=
      ((l2NormOn_subset_le_hcurlNormOn hsub ((hθ1 k).1.sub (hθ1ε k).1)
        (curlθ1 k - curlθ1ε k)).trans (he1 k)).trans (by dsimp [δ]; nlinarith [mul_nonneg hC₀ hε])
    linarith
  refine (abs_mptIMatrix_sub_le hsub hbddB hα hν hθ0 hθ0ε hθ1 hθ1ε i j).trans ?_
  have hp1 : (hcurlNormOn Ω (θ1 i - θ1ε i) (curlθ1 i - curlθ1ε i) +
      hcurlNormOn Ω (θ0Tilde i - θ0Tildeε i) (curlθ0Tilde i - curlθ0Tildeε i)) *
      l2NormOn B (fun ξ ↦ θ1ε j ξ + theta0Total θ0Tildeε j ξ) ≤
      δ * (l2NormOn B (θ1ε j) + l2NormOn B (theta0Total θ0Tilde j) + δ) :=
    mul_le_mul (hsum_err i) (huε_le j) (l2NormOn_nonneg _ _) hδ_nn
  have hp2 : l2NormOn B (fun ξ ↦ θ1 i ξ + theta0Total θ0Tilde i ξ) *
      (hcurlNormOn Ω (θ1 j - θ1ε j) (curlθ1 j - curlθ1ε j) +
      hcurlNormOn Ω (θ0Tilde j - θ0Tildeε j) (curlθ0Tilde j - curlθ0Tildeε j)) ≤
      (l2NormOn B (θ1ε i) + l2NormOn B (theta0Total θ0Tilde i) + δ) * δ :=
    mul_le_mul (hu_le i) (hsum_err j)
      (add_nonneg (hcurlNormOn_nonneg _ _ _) (hcurlNormOn_nonneg _ _ _))
      (add_nonneg (add_nonneg (l2NormOn_nonneg _ _) (l2NormOn_nonneg _ _)) hδ_nn)
  have h0_sum := add_fin3_le_two_mul_sum (fun n ↦ l2NormOn_nonneg B (theta0Total θ0Tilde n)) j i
  have h1_sum := add_fin3_le_two_mul_sum (fun n ↦ l2NormOn_nonneg B (θ1ε n)) j i
  let K := max (2 * M₀) 3
  have hK0 : 2 * M₀ ≤ K := le_max_left _ _
  have hK3 : (3 : ℝ) ≤ K := le_max_right _ _
  have hcomb : δ * (l2NormOn B (θ1ε j) + l2NormOn B (theta0Total θ0Tilde j) + δ) +
      (l2NormOn B (θ1ε i) + l2NormOn B (theta0Total θ0Tilde i) + δ) * δ ≤
      K * δ * (1 + δ + S₁) := by
    have ha : δ * (l2NormOn B (theta0Total θ0Tilde j) + l2NormOn B (theta0Total θ0Tilde i)) ≤
        K * δ := by
      calc δ * (l2NormOn B (theta0Total θ0Tilde j) + l2NormOn B (theta0Total θ0Tilde i))
          ≤ δ * (2 * M₀) := mul_le_mul_of_nonneg_left h0_sum hδ_nn
        _ = (2 * M₀) * δ := by ring
        _ ≤ K * δ := mul_le_mul_of_nonneg_right hK0 hδ_nn
    have hb : 2 * δ ^ 2 ≤ K * δ * δ := by nlinarith [sq_nonneg δ, hK3]
    have hc : δ * (l2NormOn B (θ1ε j) + l2NormOn B (θ1ε i)) ≤ K * δ * S₁ := by
      calc δ * (l2NormOn B (θ1ε j) + l2NormOn B (θ1ε i))
          ≤ δ * (2 * S₁) := mul_le_mul_of_nonneg_left h1_sum hδ_nn
        _ ≤ K * δ * S₁ := by nlinarith [mul_nonneg hδ_nn hS₁_nn, hK3]
    nlinarith [ha, hb, hc]
  calc (α ^ 3 / 4) * ν * _
      ≤ (α ^ 3 / 4) * ν * (K * δ * (1 + δ + S₁)) :=
        mul_le_mul_of_nonneg_left ((add_le_add hp1 hp2).trans hcomb) (by positivity)
    _ = ((1 / 4) * K) * (C₁ * ν + C₀) * ε * ν * α ^ 3 * (1 + (C₁ * ν + C₀) * ε + S₁) := by
        dsimp [δ]; ring

/-! ### Section 5.2: Four-Term Commutator Perturbation & Eqs. (59), (61), (62) -/

/-- Identification of `mptCommZ` with `matrixCommutator`. -/
lemma mptCommZ_eq_matrixCommutator (R I : Matrix (Fin 3) (Fin 3) ℝ) :
    mptCommZ R I = matrixCommutator R I := by
  rw [mptCommZ_def, matrixCommutator_def]

/-- Identification of `mptCommZ0` with `matrixCommutator`. -/
lemma mptCommZ0_eq_matrixCommutator (N0 I : Matrix (Fin 3) (Fin 3) ℝ) :
    mptCommZ0 N0 I = matrixCommutator N0 I := by
  rw [mptCommZ0_def, matrixCommutator_def]

/-- Identification of `mptCommZtilde` with `matrixCommutator`. -/
lemma mptCommZtilde_eq_matrixCommutator (Rtilde I : Matrix (Fin 3) (Fin 3) ℝ) :
    mptCommZtilde Rtilde I = matrixCommutator Rtilde I := by
  rw [mptCommZtilde_def, matrixCommutator_def]

/-- Symmetric four-term Frobenius norm perturbation inequality for `matrixCommutator`
(`mptnumanalpaperv8.tex`, Section 5.2, lines 981–985):
$\|[A, B] - [A_\varepsilon, B_\varepsilon]\|_F \le
\|A - A_\varepsilon\|_F \|B\|_F + \|A_\varepsilon\|_F \|B - B_\varepsilon\|_F +
\|B - B_\varepsilon\|_F \|A\|_F + \|B_\varepsilon\|_F \|A - A_\varepsilon\|_F$. -/
theorem frobenius_matrixCommutator_sub_four_term_le {n : ℕ}
    (A Aε B Bε : Matrix (Fin n) (Fin n) ℝ) :
    ‖matrixCommutator A B - matrixCommutator Aε Bε‖ ≤
      ‖A - Aε‖ * ‖B‖ + ‖Aε‖ * ‖B - Bε‖ + ‖B - Bε‖ * ‖A‖ + ‖Bε‖ * ‖A - Aε‖ := by
  have hsplit : matrixCommutator A B - matrixCommutator Aε Bε =
      (A - Aε) * B + Aε * (B - Bε) - (B - Bε) * A - Bε * (A - Aε) := by
    simp only [matrixCommutator_def, sub_mul, mul_sub]; abel
  rw [hsplit]
  have htri : ‖(A - Aε) * B + Aε * (B - Bε) - (B - Bε) * A - Bε * (A - Aε)‖ ≤
      ‖(A - Aε) * B‖ + ‖Aε * (B - Bε)‖ + ‖(B - Bε) * A‖ + ‖Bε * (A - Aε)‖ := by
    have h1 := norm_sub_le ((A - Aε) * B + Aε * (B - Bε) - (B - Bε) * A) (Bε * (A - Aε))
    have h2 := norm_sub_le ((A - Aε) * B + Aε * (B - Bε)) ((B - Bε) * A)
    have h3 := norm_add_le ((A - Aε) * B) (Aε * (B - Bε))
    linarith
  exact htri.trans (add_le_add
    (add_le_add
      (add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _))
      (Matrix.frobenius_norm_mul _ _))
    (Matrix.frobenius_norm_mul _ _))

/-- Four-term Frobenius commutator perturbation bound for `mptCommZ`
(`mptnumanalpaperv8.tex`, lines 981–985). -/
theorem frobenius_mptCommZ_sub_four_term_le (R Rε I Iε : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖mptCommZ R I - mptCommZ Rε Iε‖ ≤
      ‖R - Rε‖ * ‖I‖ + ‖Rε‖ * ‖I - Iε‖ + ‖I - Iε‖ * ‖R‖ + ‖Iε‖ * ‖R - Rε‖ := by
  rw [mptCommZ_eq_matrixCommutator, mptCommZ_eq_matrixCommutator]
  exact frobenius_matrixCommutator_sub_four_term_le R Rε I Iε

/-- Four-term Frobenius commutator perturbation bound for `mptCommZ0`
(`mptnumanalpaperv8.tex`, lines 1002–1006). -/
theorem frobenius_mptCommZ0_sub_four_term_le (N0 N0ε I Iε : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖mptCommZ0 N0 I - mptCommZ0 N0ε Iε‖ ≤
      ‖N0 - N0ε‖ * ‖I‖ + ‖N0ε‖ * ‖I - Iε‖ + ‖I - Iε‖ * ‖N0‖ + ‖Iε‖ * ‖N0 - N0ε‖ := by
  rw [mptCommZ0_eq_matrixCommutator, mptCommZ0_eq_matrixCommutator]
  exact frobenius_matrixCommutator_sub_four_term_le N0 N0ε I Iε

/-- Four-term Frobenius commutator perturbation bound for `mptCommZtilde`
(`mptnumanalpaperv8.tex`, lines 1013–1018). -/
theorem frobenius_mptCommZtilde_sub_four_term_le
    (N0 N0ε R Rε I Iε : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖mptCommZtilde (N0 + R) I - mptCommZtilde (N0ε + Rε) Iε‖ ≤
      (‖N0 - N0ε‖ + ‖R - Rε‖) * ‖I‖ + ‖N0ε + Rε‖ * ‖I - Iε‖ +
        ‖I - Iε‖ * ‖N0 + R‖ + ‖Iε‖ * (‖N0 - N0ε‖ + ‖R - Rε‖) := by
  have hbase := frobenius_matrixCommutator_sub_four_term_le (N0 + R) (N0ε + Rε) I Iε
  have hsub : ‖(N0 + R) - (N0ε + Rε)‖ ≤ ‖N0 - N0ε‖ + ‖R - Rε‖ := by
    have heq : (N0 + R) - (N0ε + Rε) = (N0 - N0ε) + (R - Rε) := by abel
    rw [heq]; exact norm_add_le _ _
  rw [mptCommZtilde_eq_matrixCommutator, mptCommZtilde_eq_matrixCommutator]
  refine hbase.trans ?_
  have h1 := mul_le_mul_of_nonneg_right hsub (norm_nonneg I)
  have h2 := mul_le_mul_of_nonneg_left hsub (norm_nonneg Iε)
  linarith

/-- Entrywise-to-Frobenius bound $\|M\|_F \le 3 b$ for $3 \times 3$ real matrices with
$|M_{ij}| \le b$. -/
lemma frobenius_norm_le_three_mul_of_entry_le {M : Matrix (Fin 3) (Fin 3) ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hM : ∀ i j, |M i j| ≤ b) : ‖M‖ ≤ 3 * b := by
  rw [← sq_le_sq₀ (norm_nonneg M) (by positivity), frobenius_norm_sq_eq_sum_sq]
  have hij (i j : Fin 3) : (M i j) ^ 2 ≤ b ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM i j) 2
  calc (∑ i : Fin 3, ∑ j : Fin 3, (M i j) ^ 2)
      ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, b ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hij i j
    _ = (3 * b) ^ 2 := by simp; ring

/-- Modular Frobenius commutator rate bound from $\varepsilon, \nu$ norm bounds on
$R - R_\varepsilon$ and $I - I_\varepsilon$ (`mptnumanalpaperv8.tex`, Eq. (59)). -/
theorem mptCommZ_rate_of_norm_sub_le {R Rε I Iε : Matrix (Fin 3) (Fin 3) ℝ}
    {α ε ν cR cI : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε) (hν : 0 ≤ ν)
    (hR : ‖R - Rε‖ ≤ cR * α ^ 3 * ε * ν) (hI : ‖I - Iε‖ ≤ cI * α ^ 3 * ε * ν ^ 2) :
    ‖mptCommZ R I - mptCommZ Rε Iε‖ ≤
      max cR cI * α ^ 3 * ε * ν * (‖I‖ + ν * ‖Rε‖ + ν * ‖R‖ + ‖Iε‖) := by
  let C := max cR cI
  have hR' : ‖R - Rε‖ ≤ C * α ^ 3 * ε * ν :=
    hR.trans (by gcongr; exact le_max_left _ _)
  have hI' : ‖I - Iε‖ ≤ C * α ^ 3 * ε * ν ^ 2 :=
    hI.trans (by gcongr; exact le_max_right _ _)
  refine (frobenius_mptCommZ_sub_four_term_le R Rε I Iε).trans ?_
  have t1 := mul_le_mul_of_nonneg_right hR' (norm_nonneg I)
  have t2 := mul_le_mul_of_nonneg_left hI' (norm_nonneg Rε)
  have t3 := mul_le_mul_of_nonneg_right hI' (norm_nonneg R)
  have t4 := mul_le_mul_of_nonneg_left hR' (norm_nonneg Iε)
  linarith

/-- Modular Frobenius commutator rate bound for `mptCommZ0` from $\varepsilon, \nu$ norm bounds on
$N^0 - N^{0,\varepsilon}$ and $I - I_\varepsilon$ (`mptnumanalpaperv8.tex`, Eq. (61)). -/
theorem mptCommZ0_rate_of_norm_sub_le {N0 N0ε I Iε : Matrix (Fin 3) (Fin 3) ℝ}
    {α ε ν c0 cI : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε)
    (hN0 : ‖N0 - N0ε‖ ≤ c0 * α ^ 3 * ε) (hI : ‖I - Iε‖ ≤ cI * α ^ 3 * ε * ν ^ 2) :
    ‖mptCommZ0 N0 I - mptCommZ0 N0ε Iε‖ ≤
      max c0 cI * α ^ 3 * ε * (‖I‖ + ‖Iε‖ + ν ^ 2 * (‖N0ε‖ + ‖N0‖)) := by
  let C := max c0 cI
  have hN0' : ‖N0 - N0ε‖ ≤ C * α ^ 3 * ε :=
    hN0.trans (by gcongr; exact le_max_left _ _)
  have hI' : ‖I - Iε‖ ≤ C * α ^ 3 * ε * ν ^ 2 :=
    hI.trans (by gcongr; exact le_max_right _ _)
  refine (frobenius_mptCommZ0_sub_four_term_le N0 N0ε I Iε).trans ?_
  have t1 := mul_le_mul_of_nonneg_right hN0' (norm_nonneg I)
  have t2 := mul_le_mul_of_nonneg_left hI' (norm_nonneg N0ε)
  have t3 := mul_le_mul_of_nonneg_right hI' (norm_nonneg N0)
  have t4 := mul_le_mul_of_nonneg_left hN0' (norm_nonneg Iε)
  linarith

/-- Modular Frobenius commutator rate bound for `mptCommZtilde` from $\varepsilon, \nu$ norm
bounds on $N^0 - N^{0,\varepsilon}$, $R - R_\varepsilon$, and $I - I_\varepsilon$
(`mptnumanalpaperv8.tex`, lines 1013–1024, Eq. (62)). -/
theorem mptCommZtilde_rate_of_norm_sub_le {N0 N0ε R Rε I Iε : Matrix (Fin 3) (Fin 3) ℝ}
    {α ε ν c0 cR cI : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε) (hν : 0 ≤ ν)
    (hN0 : ‖N0 - N0ε‖ ≤ c0 * α ^ 3 * ε) (hR : ‖R - Rε‖ ≤ cR * α ^ 3 * ε * ν)
    (hI : ‖I - Iε‖ ≤ cI * α ^ 3 * ε * ν ^ 2) :
    ‖mptCommZtilde (N0 + R) I - mptCommZtilde (N0ε + Rε) Iε‖ ≤
      max c0 (max cR cI) * α ^ 3 * ε *
        (‖I‖ + ‖Iε‖ + ν * (‖I‖ + ν * ‖N0ε + Rε‖ + ν * ‖N0 + R‖ + ‖Iε‖)) := by
  let C := max c0 (max cR cI)
  have hN0' : ‖N0 - N0ε‖ ≤ C * α ^ 3 * ε :=
    hN0.trans (by gcongr; exact le_max_left _ _)
  have hR' : ‖R - Rε‖ ≤ C * α ^ 3 * ε * ν :=
    hR.trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _))
  have hI' : ‖I - Iε‖ ≤ C * α ^ 3 * ε * ν ^ 2 :=
    hI.trans (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _))
  refine (frobenius_mptCommZtilde_sub_four_term_le N0 N0ε R Rε I Iε).trans ?_
  have hsum : ‖N0 - N0ε‖ + ‖R - Rε‖ ≤ C * α ^ 3 * ε * (1 + ν) := by linarith
  have t1 := mul_le_mul_of_nonneg_right hsum (norm_nonneg I)
  have t2 := mul_le_mul_of_nonneg_left hI' (norm_nonneg (N0ε + Rε))
  have t3 := mul_le_mul_of_nonneg_right hI' (norm_nonneg (N0 + R))
  have t4 := mul_le_mul_of_nonneg_left hsum (norm_nonneg Iε)
  linarith

private lemma leading_order_tensor_frobenius_bounds {B Ω : Set Euclid3}
    (hB_meas : MeasurableSet B) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hB_sub : closure B ⊆ Ω) {μr C₀ C₁ : ℝ} (hμr : 0 < μr) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    {θ0Tilde curlθ0Tilde : Fin 3 → Euclid3 → Vec3C}
    (hθ0 : ∀ k, MemH0CurlOn Ω (θ0Tilde k) (curlθ0Tilde k)) :
    ∃ (c₀ cR cI : ℝ), 0 < c₀ ∧ 0 < cR ∧ 0 < cI ∧
      ∀ {α ε ν : ℝ}, 0 < α → 0 ≤ ε → 0 < ν → ε * ν ≤ 1 →
        ∀ {θ0Tildeε curlθ0Tildeε θ1 curlθ1 θ1ε curlθ1ε : Fin 3 → Euclid3 → Vec3C},
        IsMPTEddyWeakSol B Ω μr ν θ0Tilde θ1 curlθ1 →
        (∀ k, MemH0CurlOn Ω (θ0Tildeε k) (curlθ0Tildeε k)) →
        (∀ k, MemH0CurlOn Ω (θ1ε k) (curlθ1ε k)) →
        (∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tilde k) (curlθ0Tildeε k - curlθ0Tilde k) ≤ C₀ * ε) →
        (∀ k, hcurlNormOn Ω (θ1ε k - θ1 k) (curlθ1ε k - curlθ1 k) ≤ C₁ * ε * ν) →
        (ε ≤ 1 →
            ‖mptN0Matrix B Ω α μr curlθ0Tilde - mptN0Matrix B Ω α μr curlθ0Tildeε‖ ≤
              c₀ * α ^ 3 * ε) ∧
          ‖mptRMatrix B Ω α μr curlθ1 - mptRMatrix B Ω α μr curlθ1ε‖ ≤
            cR * α ^ 3 * ε * ν ∧
          ‖mptIMatrix B α ν θ0Tilde θ1 - mptIMatrix B α ν θ0Tilde θ1ε‖ ≤
            cI * α ^ 3 * ε * ν ^ 2 := by
  have hsub : B ⊆ Ω := subset_closure.trans hB_sub
  have hbddB : Bornology.IsBounded B := hΩ_bdd.subset hsub
  have hθ0_B (k : Fin 3) : MemLp (θ0Tilde k) 2 (volume.restrict B) :=
    (hθ0 k).1.mono_measure (Measure.restrict_mono hsub le_rfl)
  obtain ⟨C_curl, hC_curl_pos, hC_curl⟩ :=
    exists_uniform_curl_bound_of_isMPTEddyWeakSol hB_meas hΩ_open hΩ_bdd hB_sub hμr hθ0
  let S_curl0 := ∑ n : Fin 3, l2NormOn Ω (curlθ0Tilde n)
  let M₀ := ∑ n : Fin 3, l2NormOn B (theta0Total θ0Tilde n)
  have hSc0_nn : 0 ≤ S_curl0 := Finset.sum_nonneg fun n _ ↦ l2NormOn_nonneg Ω _
  have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg fun n _ ↦ l2NormOn_nonneg B _
  let K_N0 := (1 / 4) * max 1 μr⁻¹ * max (C₀ ^ 2) (2 * C₀)
  let K_R := (1 / 4) * max 1 μr⁻¹ * max (C₁ ^ 2) (2 * C₁)
  let K_I := (1 / 4) * max (2 * C₁ * M₀) (max (C₁ ^ 2) (2 * C₁))
  have hm_pos : 0 < max 1 μr⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left 1 μr⁻¹)
  have hKN0_nn : 0 ≤ K_N0 := mul_nonneg (by positivity) ((sq_nonneg C₀).trans (le_max_left _ _))
  have hKR_nn : 0 ≤ K_R := mul_nonneg (by positivity) ((sq_nonneg C₁).trans (le_max_left _ _))
  have hKI_nn : 0 ≤ K_I :=
    mul_nonneg (by positivity) ((sq_nonneg C₁).trans ((le_max_left _ _).trans (le_max_right _ _)))
  let c₀ := 1 + 3 * K_N0 * (1 + S_curl0 + 3 * C₀)
  let cR := 1 + 3 * K_R * (1 + 3 * C_curl + 3 * C₁)
  let cI := 1 + 3 * K_I * (2 + M₀ + 3 * C₁)
  refine ⟨c₀, cR, cI, by positivity, by positivity, by positivity, ?_⟩
  intro α ε ν hα hε hν hεν1 θ0Tildeε curlθ0Tildeε θ1 curlθ1 θ1ε curlθ1ε
    hsol hθ0ε hθ1ε herr₀ herr₁
  have hsol' := isMPTEddyWeakSol_iff.mp hsol
  have hc1_le : C₁ * ε * ν ≤ C₁ := by
    simpa only [mul_assoc, mul_one] using mul_le_mul_of_nonneg_left hεν1 hC₁
  have hc1ε_sum : ∑ n : Fin 3, l2NormOn Ω (curlθ1ε n) ≤ 3 * C_curl + 3 * C₁ := by
    have hn (n : Fin 3) : l2NormOn Ω (curlθ1ε n) ≤ C_curl + C₁ := by
      have heq : curlθ1ε n = curlθ1 n + (curlθ1ε n - curlθ1 n) := by ext ξ; simp
      rw [heq]
      have ht := l2NormOn_add_le (hsol'.1 n).2.1 ((hθ1ε n).2.1.sub (hsol'.1 n).2.1)
      have hc := hC_curl ν θ1 curlθ1 hsol n
      have hd := (l2NormOn_curl_le_hcurlNormOn Ω _ _).trans ((herr₁ n).trans hc1_le)
      linarith
    calc (∑ n : Fin 3, l2NormOn Ω (curlθ1ε n))
        ≤ ∑ _n : Fin 3, (C_curl + C₁) := Finset.sum_le_sum fun n _ ↦ hn n
      _ = 3 * C_curl + 3 * C₁ := by simp
  have h1εB_sum : ∑ n : Fin 3, l2NormOn B (θ1ε n) ≤ M₀ + 3 * C₁ := by
    have hn (n : Fin 3) : l2NormOn B (θ1ε n) ≤ l2NormOn B (theta0Total θ0Tilde n) + C₁ := by
      have heq : θ1ε n = θ1 n + (θ1ε n - θ1 n) := by ext ξ; simp
      have h1B : MemLp (θ1 n) 2 (volume.restrict B) :=
        (hsol'.1 n).1.mono_measure (Measure.restrict_mono hsub le_rfl)
      have hdB : MemLp (θ1ε n - θ1 n) 2 (volume.restrict B) :=
        ((hθ1ε n).1.sub (hsol'.1 n).1).mono_measure (Measure.restrict_mono hsub le_rfl)
      rw [heq]
      have ht := l2NormOn_add_le h1B hdB
      have hc := (l2NormOn_total_le_of_isMPTEddyWeakSol hsub hbddB hν hθ0_B hsol n).2
      have hd := (l2NormOn_subset_le_hcurlNormOn hsub ((hθ1ε n).1.sub (hsol'.1 n).1)
        (curlθ1ε n - curlθ1 n)).trans ((herr₁ n).trans hc1_le)
      linarith
    calc (∑ n : Fin 3, l2NormOn B (θ1ε n))
        ≤ ∑ n : Fin 3, (l2NormOn B (theta0Total θ0Tilde n) + C₁) :=
          Finset.sum_le_sum fun n _ ↦ hn n
      _ = M₀ + 3 * C₁ := by simp [M₀, Finset.sum_add_distrib]
  have bN0 (hε1 : ε ≤ 1) : ‖mptN0Matrix B Ω α μr curlθ0Tilde - mptN0Matrix B Ω α μr curlθ0Tildeε‖ ≤
      c₀ * α ^ 3 * ε := by
    have hc0_le : C₀ * ε ≤ C₀ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hε1 hC₀
    have hc0ε_sum : ∑ n : Fin 3, l2NormOn Ω (curlθ0Tildeε n) ≤ S_curl0 + 3 * C₀ := by
      have hn (n : Fin 3) : l2NormOn Ω (curlθ0Tildeε n) ≤ l2NormOn Ω (curlθ0Tilde n) + C₀ := by
        have heq : curlθ0Tildeε n = curlθ0Tilde n + (curlθ0Tildeε n - curlθ0Tilde n) := by
          ext ξ; simp
        rw [heq]
        have ht := l2NormOn_add_le (hθ0 n).2.1 ((hθ0ε n).2.1.sub (hθ0 n).2.1)
        have hd := (l2NormOn_curl_le_hcurlNormOn Ω _ _).trans ((herr₀ n).trans hc0_le)
        linarith
      calc (∑ n : Fin 3, l2NormOn Ω (curlθ0Tildeε n))
          ≤ ∑ n : Fin 3, (l2NormOn Ω (curlθ0Tilde n) + C₀) := Finset.sum_le_sum fun n _ ↦ hn n
        _ = S_curl0 + 3 * C₀ := by simp [S_curl0, Finset.sum_add_distrib]
    refine (frobenius_norm_le_three_mul_of_entry_le
      (b := K_N0 * (1 + S_curl0 + 3 * C₀) * α ^ 3 * ε) (by positivity) fun i j ↦ ?_).trans ?_
    · refine (lemma_5_3_mptN0_rate_le hB_meas hα hμr hε hC₀ hθ0 hθ0ε herr₀ i j).trans ?_
      have hbr : ε + ∑ n : Fin 3, l2NormOn Ω (curlθ0Tildeε n) ≤ 1 + S_curl0 + 3 * C₀ := by
        linarith
      calc K_N0 * ε * α ^ 3 * (ε + ∑ n : Fin 3, l2NormOn Ω (curlθ0Tildeε n))
          ≤ K_N0 * ε * α ^ 3 * (1 + S_curl0 + 3 * C₀) :=
            mul_le_mul_of_nonneg_left hbr (by positivity)
        _ = K_N0 * (1 + S_curl0 + 3 * C₀) * α ^ 3 * ε := by ring
    · dsimp [c₀]; nlinarith [mul_nonneg (by positivity : 0 ≤ α ^ 3) hε]
  have bR : ‖mptRMatrix B Ω α μr curlθ1 - mptRMatrix B Ω α μr curlθ1ε‖ ≤
      cR * α ^ 3 * ε * ν := by
    refine (frobenius_norm_le_three_mul_of_entry_le
      (b := K_R * (1 + 3 * C_curl + 3 * C₁) * α ^ 3 * ε * ν) (by positivity) fun i j ↦ ?_).trans ?_
    · refine (lemma_5_3_mptR_rate_le hB_meas hα hμr hε hν.le hC₁ hsol'.1 hθ1ε herr₁ i j).trans ?_
      have hbr : ε * ν + ∑ n : Fin 3, l2NormOn Ω (curlθ1ε n) ≤ 1 + 3 * C_curl + 3 * C₁ := by
        linarith
      calc K_R * ε * ν * α ^ 3 * (ε * ν + ∑ n : Fin 3, l2NormOn Ω (curlθ1ε n))
          ≤ K_R * ε * ν * α ^ 3 * (1 + 3 * C_curl + 3 * C₁) :=
            mul_le_mul_of_nonneg_left hbr (by positivity)
        _ = K_R * (1 + 3 * C_curl + 3 * C₁) * α ^ 3 * ε * ν := by ring
    · dsimp [cR]; nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ α ^ 3) hε) hν.le]
  have bI : ‖mptIMatrix B α ν θ0Tilde θ1 - mptIMatrix B α ν θ0Tilde θ1ε‖ ≤
      cI * α ^ 3 * ε * ν ^ 2 := by
    refine (frobenius_norm_le_three_mul_of_entry_le
      (b := K_I * (2 + M₀ + 3 * C₁) * α ^ 3 * ε * ν ^ 2) (by positivity) fun i j ↦ ?_).trans ?_
    · refine (lemma_5_3_mptI_rate_le hsub hbddB hα hε hν hC₁ hθ0 hsol'.1 hθ1ε herr₁ i j).trans ?_
      have hbr : 1 + ε * ν + ∑ n : Fin 3, l2NormOn B (θ1ε n) ≤ 2 + M₀ + 3 * C₁ := by linarith
      calc K_I * ε * ν ^ 2 * α ^ 3 * (1 + ε * ν + ∑ n : Fin 3, l2NormOn B (θ1ε n))
          ≤ K_I * ε * ν ^ 2 * α ^ 3 * (2 + M₀ + 3 * C₁) :=
            mul_le_mul_of_nonneg_left hbr (by positivity)
        _ = K_I * (2 + M₀ + 3 * C₁) * α ^ 3 * ε * ν ^ 2 := by ring
    · dsimp [cI]
      nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ α ^ 3) hε) (sq_nonneg ν)]
  exact ⟨bN0, bR, bI⟩

/-- **Equation (59)** (`mptnumanalpaperv8.tex:988–994`):
leading-order Frobenius perturbation bound for $\mathcal{Z} - \mathcal{Z}^\varepsilon$ under the
continuous regularization error estimates (56a–c). -/
theorem mptCommZ_eps_rate_le {B Ω : Set Euclid3}
    (hB_meas : MeasurableSet B) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hB_sub : closure B ⊆ Ω) {μr C₁ : ℝ} (hμr : 0 < μr) (hC₁ : 0 ≤ C₁)
    {θ0Tilde curlθ0Tilde : Fin 3 → Euclid3 → Vec3C}
    (hθ0 : ∀ k, MemH0CurlOn Ω (θ0Tilde k) (curlθ0Tilde k)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α ε ν : ℝ}, 0 < α → 0 ≤ ε → 0 < ν → ε * ν ≤ 1 →
        ∀ {θ1 curlθ1 θ1ε curlθ1ε : Fin 3 → Euclid3 → Vec3C},
        IsMPTEddyWeakSol B Ω μr ν θ0Tilde θ1 curlθ1 →
        (∀ k, MemH0CurlOn Ω (θ1ε k) (curlθ1ε k)) →
        (∀ k, hcurlNormOn Ω (θ1ε k - θ1 k) (curlθ1ε k - curlθ1 k) ≤ C₁ * ε * ν) →
        let R := mptRMatrix B Ω α μr curlθ1
        let Rε := mptRMatrix B Ω α μr curlθ1ε
        let I := mptIMatrix B α ν θ0Tilde θ1
        let Iε := mptIMatrix B α ν θ0Tilde θ1ε
        ‖mptCommZ R I - mptCommZ Rε Iε‖ ≤
          C * α ^ 3 * ε * ν * (‖I‖ + ν * ‖Rε‖ + ν * ‖R‖ + ‖Iε‖) := by
  obtain ⟨_, cR, cI, _, hcR, _, hbounds⟩ :=
    leading_order_tensor_frobenius_bounds hB_meas hΩ_open hΩ_bdd hB_sub hμr le_rfl hC₁ hθ0
  refine ⟨max cR cI, lt_of_lt_of_le hcR (le_max_left _ _), ?_⟩
  intro α ε ν hα hε hν hεν1 θ1 curlθ1 θ1ε curlθ1ε hsol hθ1ε herr₁
  have h0_triv : ∀ k,
      hcurlNormOn Ω (θ0Tilde k - θ0Tilde k) (curlθ0Tilde k - curlθ0Tilde k) ≤ 0 * ε := fun k ↦ by
    simp [hcurlNormOn_def]
  obtain ⟨_, bR, bI⟩ := hbounds hα hε hν hεν1 hsol hθ0 hθ1ε h0_triv herr₁
  exact mptCommZ_rate_of_norm_sub_le hα.le hε hν.le bR bI

/-- **Equation (61)** (`mptnumanalpaperv8.tex:1001–1010`):
leading-order Frobenius perturbation bound for $\mathcal{Z}^{(0)} - \mathcal{Z}^{(0),\varepsilon}$
under the continuous regularization error estimates (56a–c). -/
theorem mptCommZ0_eps_rate_le {B Ω : Set Euclid3}
    (hB_meas : MeasurableSet B) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hB_sub : closure B ⊆ Ω) {μr C₀ C₁ : ℝ} (hμr : 0 < μr) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    {θ0Tilde curlθ0Tilde : Fin 3 → Euclid3 → Vec3C}
    (hθ0 : ∀ k, MemH0CurlOn Ω (θ0Tilde k) (curlθ0Tilde k)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α ε ν : ℝ}, 0 < α → 0 ≤ ε → ε ≤ 1 → 0 < ν → ε * ν ≤ 1 →
        ∀ {θ0Tildeε curlθ0Tildeε θ1 curlθ1 θ1ε curlθ1ε : Fin 3 → Euclid3 → Vec3C},
        IsMPTEddyWeakSol B Ω μr ν θ0Tilde θ1 curlθ1 →
        (∀ k, MemH0CurlOn Ω (θ0Tildeε k) (curlθ0Tildeε k)) →
        (∀ k, MemH0CurlOn Ω (θ1ε k) (curlθ1ε k)) →
        (∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tilde k) (curlθ0Tildeε k - curlθ0Tilde k) ≤ C₀ * ε) →
        (∀ k, hcurlNormOn Ω (θ1ε k - θ1 k) (curlθ1ε k - curlθ1 k) ≤ C₁ * ε * ν) →
        let N0 := mptN0Matrix B Ω α μr curlθ0Tilde
        let N0ε := mptN0Matrix B Ω α μr curlθ0Tildeε
        let I := mptIMatrix B α ν θ0Tilde θ1
        let Iε := mptIMatrix B α ν θ0Tilde θ1ε
        ‖mptCommZ0 N0 I - mptCommZ0 N0ε Iε‖ ≤
          C * α ^ 3 * ε * (‖I‖ + ‖Iε‖ + ν ^ 2 * (‖N0ε‖ + ‖N0‖)) := by
  obtain ⟨c₀, _, cI, hc₀, _, _, hbounds⟩ :=
    leading_order_tensor_frobenius_bounds hB_meas hΩ_open hΩ_bdd hB_sub hμr hC₀ hC₁ hθ0
  refine ⟨max c₀ cI, lt_of_lt_of_le hc₀ (le_max_left _ _), ?_⟩
  intro α ε ν hα hε hε1 hν hεν1 θ0Tildeε curlθ0Tildeε θ1 curlθ1 θ1ε curlθ1ε
    hsol hθ0ε hθ1ε herr₀ herr₁
  obtain ⟨bN0, _, bI⟩ := hbounds hα hε hν hεν1 hsol hθ0ε hθ1ε herr₀ herr₁
  exact mptCommZ0_rate_of_norm_sub_le hα.le hε (bN0 hε1) bI

/-- **Repaired Equation (62)** (`mptnumanalpaperv8.tex:1012–1025`):
leading-order Frobenius perturbation bound for
$\tilde{\mathcal{Z}} - \tilde{\mathcal{Z}}^\varepsilon$ under the continuous regularization error
estimates (56a–c), replacing the printed `‖Rε‖` and `‖R‖` norms with `‖Rtildeε‖` and
`‖Rtilde‖`. -/
theorem mptCommZtilde_eps_rate_le {B Ω : Set Euclid3}
    (hB_meas : MeasurableSet B) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hB_sub : closure B ⊆ Ω) {μr C₀ C₁ : ℝ} (hμr : 0 < μr) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    {θ0Tilde curlθ0Tilde : Fin 3 → Euclid3 → Vec3C}
    (hθ0 : ∀ k, MemH0CurlOn Ω (θ0Tilde k) (curlθ0Tilde k)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α ε ν : ℝ}, 0 < α → 0 ≤ ε → ε ≤ 1 → 0 < ν → ε * ν ≤ 1 →
        ∀ {θ0Tildeε curlθ0Tildeε θ1 curlθ1 θ1ε curlθ1ε : Fin 3 → Euclid3 → Vec3C},
        IsMPTEddyWeakSol B Ω μr ν θ0Tilde θ1 curlθ1 →
        (∀ k, MemH0CurlOn Ω (θ0Tildeε k) (curlθ0Tildeε k)) →
        (∀ k, MemH0CurlOn Ω (θ1ε k) (curlθ1ε k)) →
        (∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tilde k) (curlθ0Tildeε k - curlθ0Tilde k) ≤ C₀ * ε) →
        (∀ k, hcurlNormOn Ω (θ1ε k - θ1 k) (curlθ1ε k - curlθ1 k) ≤ C₁ * ε * ν) →
        let Rtilde := mptRtildeMatrix B Ω α μr curlθ0Tilde curlθ1
        let Rtildeε := mptRtildeMatrix B Ω α μr curlθ0Tildeε curlθ1ε
        let I := mptIMatrix B α ν θ0Tilde θ1
        let Iε := mptIMatrix B α ν θ0Tilde θ1ε
        ‖mptCommZtilde Rtilde I - mptCommZtilde Rtildeε Iε‖ ≤
          C * α ^ 3 * ε *
            (‖I‖ + ‖Iε‖ + ν * (‖I‖ + ν * ‖Rtildeε‖ + ν * ‖Rtilde‖ + ‖Iε‖)) := by
  obtain ⟨c₀, cR, cI, hc₀, _, _, hbounds⟩ :=
    leading_order_tensor_frobenius_bounds hB_meas hΩ_open hΩ_bdd hB_sub hμr hC₀ hC₁ hθ0
  refine ⟨max c₀ (max cR cI), lt_of_lt_of_le hc₀ (le_max_left _ _), ?_⟩
  intro α ε ν hα hε hε1 hν hεν1 θ0Tildeε curlθ0Tildeε θ1 curlθ1 θ1ε curlθ1ε
    hsol hθ0ε hθ1ε herr₀ herr₁
  obtain ⟨bN0, bR, bI⟩ := hbounds hα hε hν hεν1 hsol hθ0ε hθ1ε herr₀ herr₁
  simpa only [mptRtildeMatrix_def] using
    mptCommZtilde_rate_of_norm_sub_le hα.le hε hν.le (bN0 hε1) bR bI

private lemma classicalCurlVec3C_eq_of_eventuallyEq_sec52 {u v : Euclid3 → Vec3C} {x : Euclid3}
    (h : u =ᶠ[𝓝 x] v) : classicalCurlVec3C u x = classicalCurlVec3C v x := by
  have hp (j k : Fin 3) : partialDerivComplex j (fun y ↦ u y k) x =
      partialDerivComplex j (fun y ↦ v y k) x := by
    rw [partialDerivComplex_apply, partialDerivComplex_apply,
      Filter.EventuallyEq.fderiv_eq (show (fun y ↦ u y k) =ᶠ[𝓝 x] (fun y ↦ v y k) from
        h.mono fun y hy ↦ congrArg (fun w : Vec3C ↦ w k) hy)]
  ext m; fin_cases m <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, classicalCurlVec3C_apply_zero,
      classicalCurlVec3C_apply_one, classicalCurlVec3C_apply_two, hp]

private lemma tsupport_classicalCurlVec3C_subset_sec52 (v : Euclid3 → Vec3C) :
    tsupport (classicalCurlVec3C v) ⊆ tsupport v :=
  closure_minimal (fun x hx ↦ by
    by_contra hnot; apply hx
    have hpz (i k : Fin 3) : partialDerivComplex i (fun y ↦ v y k) x = 0 := by
      have hzk : (fun y ↦ v y k) =ᶠ[𝓝 x] 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hnot).mono fun y hy ↦ by simp [hy]
      rw [partialDerivComplex_apply, hzk.fderiv_eq]; simp
    ext j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.zero_apply,
      classicalCurlVec3C_apply_zero, classicalCurlVec3C_apply_one,
      classicalCurlVec3C_apply_two, hpz, sub_self]) (isClosed_tsupport v)

private lemma classicalCurlVec3C_add_sec52 {u v : Euclid3 → Vec3C}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v) (x : Euclid3) :
    classicalCurlVec3C (fun y ↦ u y + v y) x =
      classicalCurlVec3C u x + classicalCurlVec3C v x := by
  have hpd (i k : Fin 3) : partialDerivComplex i (fun y ↦ u y k + v y k) x =
      partialDerivComplex i (fun y ↦ u y k) x + partialDerivComplex i (fun y ↦ v y k) x := by
    have hdu : DifferentiableAt ℝ (fun y ↦ u y k) x :=
      ((((EuclideanSpace.proj k : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp
        hu).differentiable (by simp) x
    have hdv : DifferentiableAt ℝ (fun y ↦ v y k) x :=
      ((((EuclideanSpace.proj k : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp
        hv).differentiable (by simp) x
    have hadd : fderiv ℝ (fun y ↦ u y k + v y k) x =
        fderiv ℝ (fun y ↦ u y k) x + fderiv ℝ (fun y ↦ v y k) x := fderiv_add hdu hdv
    simpa [partialDerivComplex_apply] using
      congrArg (fun L : Euclid3 →L[ℝ] ℂ ↦ L (EuclideanSpace.single i 1)) hadd
  ext j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply,
    classicalCurlVec3C_apply_zero, classicalCurlVec3C_apply_one,
    classicalCurlVec3C_apply_two, hpd] <;> ring

private lemma classicalCurlVec3C_const_smul_sec52 (c : ℂ) {v : Euclid3 → Vec3C}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (x : Euclid3) :
    classicalCurlVec3C (fun y ↦ c • v y) x = c • classicalCurlVec3C v x := by
  have hpd (i k : Fin 3) : partialDerivComplex i (fun y ↦ c * v y k) x =
      c * partialDerivComplex i (fun y ↦ v y k) x := by
    have hd : DifferentiableAt ℝ (fun y ↦ v y k) x :=
      ((((EuclideanSpace.proj k : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp
        hv).differentiable (by simp) x
    have hsm : fderiv ℝ (fun y ↦ c * v y k) x = c • fderiv ℝ (fun y ↦ v y k) x :=
      fderiv_const_smul hd c
    simpa [partialDerivComplex_apply, smul_eq_mul] using
      congrArg (fun L : Euclid3 →L[ℝ] ℂ ↦ L (EuclideanSpace.single i 1)) hsm
  ext j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.smul_apply,
    smul_eq_mul, classicalCurlVec3C_apply_zero, classicalCurlVec3C_apply_one,
    classicalCurlVec3C_apply_two, hpd, mul_sub]

private lemma partialDerivComplex_realCoord_sec52 (j k : Fin 3) (ξ : Euclid3) :
    partialDerivComplex j (fun y : Euclid3 ↦ (y k : ℂ)) ξ = if k = j then (1 : ℂ) else 0 := by
  rw [partialDerivComplex_apply]
  let L : Euclid3 →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj k : Euclid3 →L[ℝ] ℝ)
  have hL : (fun y : Euclid3 ↦ (y k : ℂ)) = L := funext fun y ↦ rfl
  rw [hL, L.hasFDerivAt.fderiv]
  change ((EuclideanSpace.single j (1 : ℝ) k : ℝ) : ℂ) = _
  rw [PiLp.single_apply]
  split_ifs <;> simp

private lemma partialDerivComplex_neg_realCoord_sec52 (j k : Fin 3) (ξ : Euclid3) :
    partialDerivComplex j (fun y : Euclid3 ↦ -(y k : ℂ)) ξ =
      -partialDerivComplex j (fun y : Euclid3 ↦ (y k : ℂ)) ξ := by
  rw [partialDerivComplex_apply, partialDerivComplex_apply]
  let L : Euclid3 →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj k : Euclid3 →L[ℝ] ℝ)
  have hL : (fun y : Euclid3 ↦ -(y k : ℂ)) = ((-L : Euclid3 →L[ℝ] ℂ) : Euclid3 → ℂ) := rfl
  have hLpos : (fun y : Euclid3 ↦ (y k : ℂ)) = (L : Euclid3 → ℂ) := rfl
  rw [hL, hLpos, (-L).hasFDerivAt.fderiv, L.hasFDerivAt.fderiv]
  simp only [neg_apply]

private lemma partialDerivComplex_zero_sec52 (j : Fin 3) (ξ : Euclid3) :
    partialDerivComplex j (fun _ : Euclid3 ↦ (0 : ℂ)) ξ = 0 := by
  simp [partialDerivComplex_apply]

private lemma coordCrossField_zero_apply_sec52 (j : Fin 3) (ξ : Euclid3) :
    coordCrossField 0 ξ j = match j with
      | 0 => 0
      | 1 => -(ξ 2 : ℂ)
      | 2 => (ξ 1 : ℂ) := by
  fin_cases j <;>
    simp [coordCrossField_def, crossVec3C_apply_zero, crossVec3C_apply_one,
      crossVec3C_apply_two, realToVec3C_apply]

private lemma classicalCurlVec3C_coordCrossField_zero_sec52 (ξ : Euclid3) :
    classicalCurlVec3C (coordCrossField 0) ξ =
      (2 : ℂ) • realToVec3C (EuclideanSpace.single 0 1) := by
  ext m
  fin_cases m <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, classicalCurlVec3C_apply_zero,
      classicalCurlVec3C_apply_one, classicalCurlVec3C_apply_two, PiLp.smul_apply,
      realToVec3C_apply, PiLp.single_apply, smul_eq_mul, coordCrossField_zero_apply_sec52,
      partialDerivComplex_neg_realCoord_sec52, partialDerivComplex_realCoord_sec52,
      partialDerivComplex_zero_sec52] <;>
    norm_num

private lemma continuous_sq_norm_integrableOn_ball_sec52 {f : Euclid3 → Vec3C}
    (hf : Continuous f) (r : ℝ) :
    IntegrableOn (fun ξ ↦ ‖f ξ‖ ^ 2) (ball (0 : Euclid3) r) volume :=
  ((hf.norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : Euclid3) r)).mono_set Metric.ball_subset_closedBall

private lemma re_ofReal_mul_inner_self_sec52 (r : ℝ) (x : Vec3C) :
    RCLike.re (((r : ℂ) * (r : ℂ)) * ⟪x, x⟫_ℂ) = r ^ 2 * ‖x‖ ^ 2 := by
  rw [← Complex.ofReal_mul, ← sq, RCLike.re_to_complex, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]

private lemma basisVec3C_zero_norm_sq :
    ‖((2 : ℂ) • (realToVec3C (EuclideanSpace.single 0 1)))‖ ^ 2 = 4 := by
  rw [norm_smul, norm_realToVec3C, PiLp.norm_single, norm_one, mul_one]
  norm_num

/-- Counterexample for printed Section 5.2 eq. (62) (`mptnumanalpaperv8.tex`, lines 1022–1023),
which writes `ν * ‖Rε‖ + ν * ‖R‖` instead of `ν * ‖Rtildeε‖ + ν * ‖Rtilde‖` in the bound for
`‖Ztilde - Ztildeε‖`: on concentric balls $B = B(0, 1) \subset \Omega = B(0, 2)$ with
$\alpha = \mu_r = \nu = 1$, there exist
$\tilde{\boldsymbol{\theta}}^{(0)} \in \mathbf{H}_0(\mathrm{curl}, \Omega)$, an exact solution
$\boldsymbol{\theta}^{(1)} = 0$ of `IsMPTEddyWeakSol` ($\mathcal{R} = 0$, $\mathcal{I} = 0$), and
constants $C_0, C_1 \ge 0$ such that for every $C > 0$, there exist $0 < \varepsilon \le 1$
(with $\varepsilon \nu \le 1$) and perturbed fields $\boldsymbol{\theta}^{(1),\varepsilon}$
within the $C_1 \varepsilon \nu$ tolerance for which
$\|\tilde{\mathcal{Z}} - \tilde{\mathcal{Z}}^\varepsilon\|_F$ strictly exceeds the printed
right-hand side. -/
theorem mptCommZtilde_printed_R_without_tilde_counterexample :
    let B : Set Euclid3 := ball (0 : Euclid3) 1
    let Ω : Set Euclid3 := ball (0 : Euclid3) 2
    ∃ (θ0Tilde curlθ0Tilde : Fin 3 → Euclid3 → Vec3C) (C₀ C₁ : ℝ),
      0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      (∀ k, MemH0CurlOn Ω (θ0Tilde k) (curlθ0Tilde k)) ∧
      IsMPTEddyWeakSol B Ω 1 1 θ0Tilde (fun _ _ ↦ 0) (fun _ _ ↦ 0) ∧
      ∀ {C : ℝ}, 0 < C → ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε * 1 ≤ 1 ∧
        ∃ θ1ε curlθ1ε : Fin 3 → Euclid3 → Vec3C,
          (∀ k, MemH0CurlOn Ω (θ1ε k) (curlθ1ε k)) ∧
          (∀ k, hcurlNormOn Ω (θ1ε k - 0) (curlθ1ε k - 0) ≤ C₁ * ε * 1) ∧
          let R := mptRMatrix B Ω 1 1 (fun _ _ ↦ 0)
          let Rε := mptRMatrix B Ω 1 1 curlθ1ε
          let Rtilde := mptRtildeMatrix B Ω 1 1 curlθ0Tilde (fun _ _ ↦ 0)
          let Rtildeε := mptRtildeMatrix B Ω 1 1 curlθ0Tilde curlθ1ε
          let I := mptIMatrix B 1 1 θ0Tilde (fun _ _ ↦ 0)
          let Iε := mptIMatrix B 1 1 θ0Tilde θ1ε
          C * 1 ^ 3 * ε *
            (‖I‖ + ‖Iε‖ + 1 * (‖I‖ + 1 * ‖Rε‖ + 1 * ‖R‖ + ‖Iε‖)) <
            ‖mptCommZtilde Rtilde I - mptCommZtilde Rtildeε Iε‖ := by
  dsimp only
  set B : Set Euclid3 := ball (0 : Euclid3) 1
  set Ω : Set Euclid3 := ball (0 : Euclid3) 2
  have hB_sub_Ω : B ⊆ Ω := Metric.ball_subset_ball (by norm_num)
  obtain ⟨χ, hχ_cd, _, hχ_one, hχ_cs, hχ_sub⟩ :=
    (isCompact_closedBall (0 : Euclid3) 1).exists_contDiff_cutoff isOpen_ball
      (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 3 / 2))
  let c₀ : Euclid3 := EuclideanSpace.single 0 (7 / 4 : ℝ)
  have hc₀_norm : ‖c₀‖ = 7 / 4 := by
    rw [PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
  obtain ⟨φ, hφ_cd, _, hφ_one, hφ_cs, hφ_sub⟩ :=
    (isCompact_closedBall c₀ (1 / 8)).exists_contDiff_cutoff isOpen_ball
      (Metric.closedBall_subset_ball (by norm_num : (1 / 8 : ℝ) < 1 / 4))
  obtain ⟨ψ, hψ_cd, _, hψ_one, hψ_cs, hψ_sub⟩ :=
    (isCompact_closedBall (0 : Euclid3) (1 / 2)).exists_contDiff_cutoff isOpen_ball
      (Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1))
  have hφ_sub_Ω : tsupport φ ⊆ Ω := fun ξ hξ ↦ by
    have hball := hφ_sub hξ
    rw [mem_ball, dist_eq_norm] at hball
    rw [mem_ball, dist_zero_right]
    calc ‖ξ‖ = ‖(ξ - c₀) + c₀‖ := by abel_nf
      _ ≤ ‖ξ - c₀‖ + ‖c₀‖ := norm_add_le _ _
      _ < 1 / 4 + 7 / 4 := by linarith
      _ = 2 := by norm_num
  have hφ_out_32 : ∀ ξ ∈ tsupport φ, 3 / 2 < ‖ξ‖ := fun ξ hξ ↦ by
    have hball := hφ_sub hξ
    rw [mem_ball, dist_eq_norm] at hball
    linarith [norm_sub_norm_le c₀ ξ, norm_sub_rev c₀ ξ]
  have hdisj : Disjoint (tsupport φ) (tsupport χ) := Set.disjoint_left.mpr fun ξ hξφ hξχ ↦ by
    have h1 := hφ_out_32 ξ hξφ
    have h2 := hχ_sub hξχ
    rw [mem_ball, dist_zero_right] at h2
    linarith
  have hφ_out_B : ∀ ξ ∈ B, φ ξ = 0 := fun ξ hξB ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have h1 := hφ_out_32 ξ hm
      rw [mem_ball, dist_zero_right] at hξB
      linarith
  have hχ_sub_Ω : tsupport χ ⊆ Ω :=
    hχ_sub.trans (Metric.ball_subset_ball (by norm_num : (3 / 2 : ℝ) ≤ 2))
  let v0 : Fin 3 → Euclid3 → Vec3C := fun k ξ ↦ -((χ ξ : ℂ) • coordCrossField k ξ)
  let wφ : Euclid3 → Vec3C := fun ξ ↦ (φ ξ : ℂ) • coordCrossField 0 ξ
  have hv0_cd (k : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (v0 k) :=
    ((Complex.ofRealCLM.contDiff.comp hχ_cd).smul (contDiff_coordCrossField k)).neg
  have hwφ_cd : ContDiff ℝ (⊤ : ℕ∞) wφ :=
    (Complex.ofRealCLM.contDiff.comp hφ_cd).smul (contDiff_coordCrossField 0)
  have hv0_ts (k : Fin 3) : tsupport (v0 k) ⊆ tsupport χ := closure_minimal
    (fun ξ hξ ↦ subset_tsupport χ fun h0 ↦ hξ (by simp [v0, h0])) (isClosed_tsupport χ)
  have hwφ_ts : tsupport wφ ⊆ tsupport φ := closure_minimal
    (fun ξ hξ ↦ subset_tsupport φ fun h0 ↦ hξ (by simp [wφ, h0])) (isClosed_tsupport φ)
  have hcv0_ts (k : Fin 3) := (tsupport_classicalCurlVec3C_subset_sec52 (v0 k)).trans (hv0_ts k)
  have hcwφ_ts := (tsupport_classicalCurlVec3C_subset_sec52 wφ).trans hwφ_ts
  have hwφ_ball : ∀ ξ ∈ ball c₀ (1 / 8),
      ‖classicalCurlVec3C wφ ξ‖ ^ 2 = 4 := fun ξ hξ ↦ by
    have hnhds : wφ =ᶠ[𝓝 ξ] coordCrossField 0 :=
      Filter.Eventually.mono
        (isOpen_interior.mem_nhds (hφ_one (Metric.ball_subset_closedBall hξ)))
        fun y hy ↦ by
          have hy1 : φ y = 1 := interior_subset hy
          simp [wφ, hy1]
    rw [classicalCurlVec3C_eq_of_eventuallyEq_sec52 hnhds,
      classicalCurlVec3C_coordCrossField_zero_sec52]
    exact basisVec3C_zero_norm_sq
  have haφ_int : IntegrableOn (fun ξ ↦ ‖classicalCurlVec3C wφ ξ‖ ^ 2) Ω volume :=
    continuous_sq_norm_integrableOn_ball_sec52 (contDiff_classicalCurlVec3C hwφ_cd).continuous 2
  have haφ_pos : 0 < ∫ ξ in Ω, ‖classicalCurlVec3C wφ ξ‖ ^ 2 := by
    have hsub_c₀ : ball c₀ (1 / 8) ⊆ Ω :=
      (Metric.ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4)).trans fun ξ hξ ↦ by
        rw [mem_ball, dist_eq_norm] at hξ
        rw [mem_ball, dist_zero_right]
        calc ‖ξ‖ = ‖(ξ - c₀) + c₀‖ := by abel_nf
          _ ≤ ‖ξ - c₀‖ + ‖c₀‖ := norm_add_le _ _
          _ < 1 / 4 + 7 / 4 := by linarith
          _ = 2 := by norm_num
    have hball_pos : 0 < ∫ ξ in ball c₀ (1 / 8), ‖classicalCurlVec3C wφ ξ‖ ^ 2 := by
      rw [setIntegral_congr_fun measurableSet_ball hwφ_ball, setIntegral_const, smul_eq_mul]
      exact mul_pos (ENNReal.toReal_pos (Metric.measure_ball_pos volume c₀ (by norm_num)).ne'
        measure_ball_lt_top.ne) (by norm_num)
    exact hball_pos.trans_le (setIntegral_mono_set haφ_int
      (.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hsub_c₀))
  let aφ : ℝ := ∫ ξ in Ω, ‖classicalCurlVec3C wφ ξ‖ ^ 2
  let a₁ : ℝ := ∫ ξ in Ω, ‖classicalCurlVec3C (v0 1) ξ‖ ^ 2
  have ha₁_nn : 0 ≤ a₁ := setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  let M : ℝ := (a₁ + 4) / aφ + 1
  have hM_ge1 : 1 ≤ M := by
    have : 0 ≤ (a₁ + 4) / aφ := div_nonneg (by linarith) haφ_pos.le
    linarith
  let θ0Tilde : Fin 3 → Euclid3 → Vec3C := fun k ξ ↦
    if k = 0 then v0 0 ξ + (M : ℂ) • wφ ξ else v0 k ξ
  let curlθ0Tilde : Fin 3 → Euclid3 → Vec3C := fun k ↦ classicalCurlVec3C (θ0Tilde k)
  have hθ0_mem (k : Fin 3) : MemH0CurlOn Ω (θ0Tilde k) (curlθ0Tilde k) := by
    by_cases hk : k = 0
    · subst hk
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (θ0Tilde 0) :=
        (hv0_cd 0).add (hwφ_cd.const_smul (M : ℂ))
      have hts : tsupport (θ0Tilde 0) ⊆ tsupport χ ∪ tsupport φ := closure_minimal
        (fun ξ hξ ↦ by
          by_contra hn; apply hξ
          simp only [θ0Tilde, ↓reduceIte]
          have h1 : χ ξ = 0 := image_eq_zero_of_notMem_tsupport fun m ↦ hn (Or.inl m)
          have h2 : φ ξ = 0 := image_eq_zero_of_notMem_tsupport fun m ↦ hn (Or.inr m)
          simp [v0, wφ, h1, h2])
        ((isClosed_tsupport χ).union (isClosed_tsupport φ))
      exact memH0CurlOn_of_contDiff_hasCompactSupport hcd
        (HasCompactSupport.of_support_subset_isCompact (hχ_cs.isCompact.union hφ_cs.isCompact)
          ((subset_tsupport _).trans hts))
        (hts.trans (union_subset hχ_sub_Ω hφ_sub_Ω))
    · have hcd : ContDiff ℝ (⊤ : ℕ∞) (θ0Tilde k) := by simpa [θ0Tilde, hk] using hv0_cd k
      have hts : tsupport (θ0Tilde k) ⊆ tsupport χ := by simpa [θ0Tilde, hk] using hv0_ts k
      exact memH0CurlOn_of_contDiff_hasCompactSupport hcd
        (HasCompactSupport.of_support_subset_isCompact hχ_cs.isCompact
          ((subset_tsupport _).trans hts))
        (hts.trans hχ_sub_Ω)
  have hθ0_tot_zero : ∀ k ξ, ξ ∈ B → theta0Total θ0Tilde k ξ = 0 := fun k ξ hξB ↦ by
    have hχ1 : χ ξ = 1 := interior_subset (hχ_one (Metric.ball_subset_closedBall hξB))
    have hφ0 : φ ξ = 0 := hφ_out_B ξ hξB
    by_cases hk : k = 0
    · subst hk; simp [theta0Total_apply, θ0Tilde, v0, wφ, hχ1, hφ0]
    · simp [theta0Total_apply, θ0Tilde, hk, v0, hχ1]
  have hsol0 : IsMPTEddyWeakSol B Ω 1 1 θ0Tilde (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
    refine isMPTEddyWeakSol_iff.mpr
      ⟨fun _ ↦ ⟨MemLp.zero, MemLp.zero, fun _ _ ↦ by simp⟩, fun _ ↦ ⟨?_, ?_, ?_⟩, ?_⟩
    · simpa using (locallyIntegrableOn_const (0 : Vec3C) :
        LocallyIntegrableOn (fun _ ↦ (0 : Vec3C)) (Ω \ closure B) volume)
    · exact (locallyIntegrableOn_const (0 : ℂ) :
        LocallyIntegrableOn (fun _ ↦ (0 : ℂ)) (Ω \ closure B) volume)
    · intro ψ _; simp
    · intro i w curlw _
      simp only [inner_zero_right, mul_zero, integral_zero, sub_zero]
      rw [setIntegral_eq_zero_of_forall_eq_zero fun ξ hξB ↦ by
        rw [hθ0_tot_zero i ξ hξB, inner_zero_right]]
      simp
  have hc0_eq : ∀ ξ, curlθ0Tilde 0 ξ =
      classicalCurlVec3C (v0 0) ξ + (M : ℂ) • classicalCurlVec3C wφ ξ := fun ξ ↦ by
    have heq_fn : θ0Tilde 0 = fun y ↦ v0 0 y + (M : ℂ) • wφ y := by
      ext y; simp [θ0Tilde]
    change classicalCurlVec3C (θ0Tilde 0) ξ = _
    rw [heq_fn]
    exact (classicalCurlVec3C_add_sec52 (hv0_cd 0) (hwφ_cd.const_smul (M : ℂ)) ξ).trans
      (by rw [classicalCurlVec3C_const_smul_sec52 (M : ℂ) hwφ_cd ξ])
  have hN0_gap : 1 ≤ mptN0Matrix B Ω 1 1 curlθ0Tilde 0 0 -
      mptN0Matrix B Ω 1 1 curlθ0Tilde 1 1 := by
    rw [mptN0Matrix_apply, mptN0Matrix_apply]
    simp only [one_pow, inv_one, sub_self, ↓reduceIte]
    have hperm_one : ∀ ξ, (piecewisePermeability B 1 ξ)⁻¹ = 1 := fun ξ ↦ by
      by_cases hξ : ξ ∈ B <;> simp [hξ]
    have hre0 : (∫ ξ in Ω, (piecewisePermeability B 1 ξ)⁻¹ *
        RCLike.re ⟪curlθ0Tilde 0 ξ, curlθ0Tilde 0 ξ⟫_ℂ) =
        (∫ ξ in Ω, ‖classicalCurlVec3C (v0 0) ξ‖ ^ 2) + M ^ 2 * aφ := by
      have hint0 : IntegrableOn (fun ξ ↦ ‖classicalCurlVec3C (v0 0) ξ‖ ^ 2) Ω volume :=
        continuous_sq_norm_integrableOn_ball_sec52
          (contDiff_classicalCurlVec3C (hv0_cd 0)).continuous 2
      have hpt : ∀ ξ, (piecewisePermeability B 1 ξ)⁻¹ *
          RCLike.re ⟪curlθ0Tilde 0 ξ, curlθ0Tilde 0 ξ⟫_ℂ =
          ‖classicalCurlVec3C (v0 0) ξ‖ ^ 2 + M ^ 2 * ‖classicalCurlVec3C wφ ξ‖ ^ 2 := fun ξ ↦ by
        rw [hperm_one ξ, one_mul, hc0_eq ξ]
        have horth : ⟪classicalCurlVec3C (v0 0) ξ, classicalCurlVec3C wφ ξ⟫_ℂ = 0 := by
          by_cases hχm : ξ ∈ tsupport χ
          · have hnotin : ξ ∉ tsupport φ := fun m ↦ Set.disjoint_left.mp hdisj m hχm
            simp [image_eq_zero_of_notMem_tsupport fun m ↦ hnotin (hcwφ_ts m)]
          · simp [image_eq_zero_of_notMem_tsupport fun m ↦ hχm (hcv0_ts 0 m)]
        have horth_re : RCLike.re ⟪classicalCurlVec3C (v0 0) ξ,
            (M : ℂ) • classicalCurlVec3C wφ ξ⟫_ℂ = 0 := by
          rw [inner_smul_right, horth, mul_zero, map_zero]
        have horth_re' : RCLike.re ⟪(M : ℂ) • classicalCurlVec3C wφ ξ,
            classicalCurlVec3C (v0 0) ξ⟫_ℂ = 0 := by
          rw [← inner_conj_symm, RCLike.conj_re, horth_re]
        rw [inner_add_left, inner_add_right, inner_add_right, map_add, map_add, map_add,
          horth_re, horth_re', add_zero, zero_add, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal, ← mul_assoc, re_ofReal_mul_inner_self_sec52,
          ← norm_sq_eq_re_inner (𝕜 := ℂ)]
      rw [setIntegral_congr_fun measurableSet_ball fun ξ _ ↦ hpt ξ,
        integral_add hint0 (haφ_int.const_mul (M ^ 2)), integral_const_mul]
    have hre1 : (∫ ξ in Ω, (piecewisePermeability B 1 ξ)⁻¹ *
        RCLike.re ⟪curlθ0Tilde 1 ξ, curlθ0Tilde 1 ξ⟫_ℂ) = a₁ := by
      refine setIntegral_congr_fun measurableSet_ball fun ξ _ ↦ ?_
      have heq1 : θ0Tilde 1 = v0 1 := by ext y k; simp [θ0Tilde]
      rw [hperm_one ξ, one_mul, show curlθ0Tilde 1 ξ = classicalCurlVec3C (v0 1) ξ from by
        change classicalCurlVec3C (θ0Tilde 1) ξ = _; rw [heq1]]
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    rw [hre0, hre1]
    have hv0_nn : 0 ≤ ∫ ξ in Ω, ‖classicalCurlVec3C (v0 0) ξ‖ ^ 2 :=
      setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
    have hMa : a₁ + 4 ≤ M ^ 2 * aφ := by
      have hM1 : M ≤ M ^ 2 := by nlinarith
      have hM2 : M * aφ ≤ M ^ 2 * aφ := mul_le_mul_of_nonneg_right hM1 haφ_pos.le
      have hM3 : a₁ + 4 ≤ M * aφ := by
        dsimp only [M]; rw [add_mul, div_mul_cancel₀ _ haφ_pos.ne']
        linarith [haφ_pos]
      linarith
    linarith
  let u : Euclid3 → Vec3C := fun ξ ↦ (ψ ξ : ℂ) • coordCrossField 0 ξ
  let curlu : Euclid3 → Vec3C := classicalCurlVec3C u
  have hu_cd : ContDiff ℝ (⊤ : ℕ∞) u :=
    (Complex.ofRealCLM.contDiff.comp hψ_cd).smul (contDiff_coordCrossField 0)
  have hu_ts0 : tsupport u ⊆ tsupport ψ := closure_minimal
    (fun ξ hξ ↦ subset_tsupport ψ fun h0 ↦ hξ (by simp [u, h0])) (isClosed_tsupport ψ)
  have hu_ts : tsupport u ⊆ B := hu_ts0.trans hψ_sub
  have hu_mem : MemH0CurlOn Ω u curlu :=
    memH0CurlOn_of_contDiff_hasCompactSupport hu_cd
      (HasCompactSupport.of_support_subset_isCompact hψ_cs.isCompact
        ((subset_tsupport _).trans hu_ts0))
      (hu_ts.trans hB_sub_Ω)
  have hu_intB : IntegrableOn (fun ξ ↦ ‖u ξ‖ ^ 2) B volume :=
    continuous_sq_norm_integrableOn_ball_sec52 hu_cd.continuous 1
  have hcurlu_intΩ : IntegrableOn (fun ξ ↦ ‖curlu ξ‖ ^ 2) Ω volume :=
    continuous_sq_norm_integrableOn_ball_sec52 (contDiff_classicalCurlVec3C hu_cd).continuous 2
  have hu_pos : 0 < ∫ ξ in B, ‖u ξ‖ ^ 2 := by
    let q : Euclid3 := (1 / 4 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)
    let S : Set Euclid3 := ball q (1 / 8)
    have hS_sub : S ⊆ closedBall (0 : Euclid3) (1 / 2) := fun ξ hξ ↦ by
      rw [mem_closedBall, dist_zero_right]
      have hdist : ‖ξ - q‖ < 1 / 8 := by simpa [S, mem_ball, dist_eq_norm] using hξ
      have hq : ‖q‖ = 1 / 4 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), PiLp.norm_single, norm_one, mul_one]
      calc ‖ξ‖ = ‖(ξ - q) + q‖ := by abel_nf
        _ ≤ ‖ξ - q‖ + ‖q‖ := norm_add_le _ _
        _ ≤ 1 / 2 := by linarith
    have hS_lb : ∀ ξ ∈ S, (1 / 8 : ℝ) ^ 2 ≤ ‖u ξ‖ ^ 2 := fun ξ hξ ↦ by
      have hψ1 : ψ ξ = 1 := interior_subset (hψ_one (hS_sub hξ))
      have hdist : ‖ξ - q‖ < 1 / 8 := by simpa [S, mem_ball, dist_eq_norm] using hξ
      have hcoord : |ξ 1 - 1 / 4| ≤ ‖ξ - q‖ := by
        simpa [q, PiLp.sub_apply] using PiLp.norm_apply_le (p := 2) (ξ - q) 1
      have hge : 1 / 8 ≤ ξ 1 := by linarith [abs_sub_le_iff.mp hcoord]
      have hnsq : (ξ 1) ^ 2 ≤ ‖u ξ‖ ^ 2 := by
        simp only [u, hψ1, Complex.ofReal_one, one_smul]
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
        have h2 : ‖coordCrossField 0 ξ 2‖ ^ 2 = (ξ 1) ^ 2 := by
          simp [coordCrossField_def, crossVec3C_apply_two, realToVec3C_apply]
        linarith [sq_nonneg ‖coordCrossField 0 ξ 0‖, sq_nonneg ‖coordCrossField 0 ξ 1‖]
      nlinarith
    have hS_sub_B : S ⊆ B := hS_sub.trans (Metric.closedBall_subset_ball (by norm_num))
    have hposS : 0 < ∫ ξ in S, ‖u ξ‖ ^ 2 :=
      (by
        rw [setIntegral_const, smul_eq_mul]
        exact mul_pos (ENNReal.toReal_pos (Metric.measure_ball_pos volume q (by norm_num)).ne'
          measure_ball_lt_top.ne) (by norm_num) : 0 < ∫ _ in S, (1 / 8 : ℝ) ^ 2).trans_le
        (setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
          (hu_intB.mono_set hS_sub_B) measurableSet_ball hS_lb)
    exact hposS.trans_le (setIntegral_mono_set hu_intB
      (.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hS_sub_B))
  let cI : ℝ := (1 / 4 : ℝ) * ∫ ξ in B, ‖u ξ‖ ^ 2
  have hcI_pos : 0 < cI := by positivity
  let cR_abs : ℝ := (1 / 4 : ℝ) * ∫ ξ in Ω, ‖curlu ξ‖ ^ 2
  have hcR_abs_nn : 0 ≤ cR_abs :=
    mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _)
  let C₁ : ℝ := hcurlNormOn Ω u curlu
  have hC₁_nn : 0 ≤ C₁ := hcurlNormOn_nonneg Ω u curlu
  refine ⟨θ0Tilde, curlθ0Tilde, 0, C₁, le_rfl, hC₁_nn, hθ0_mem, hsol0, ?_⟩
  intro C hC_pos
  let K_rhs : ℝ := 4 * cI + 2 * cR_abs
  have hK_rhs_nn : 0 ≤ K_rhs := by positivity
  let ε : ℝ := min 1 (cI / (2 * C * K_rhs + 1))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hcI_pos (by positivity))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_bound : ε ≤ cI / (2 * C * K_rhs + 1) := min_le_right _ _
  let θ1ε : Fin 3 → Euclid3 → Vec3C := fun k ξ ↦ if k = 2 then 0 else (ε : ℂ) • u ξ
  let curlθ1ε : Fin 3 → Euclid3 → Vec3C := fun k ξ ↦ if k = 2 then 0 else (ε : ℂ) • curlu ξ
  have hθ1ε_mem (k : Fin 3) : MemH0CurlOn Ω (θ1ε k) (curlθ1ε k) := by
    by_cases hk : k = 2
    · simp only [θ1ε, curlθ1ε, hk, ↓reduceIte]
      exact ⟨MemLp.zero, MemLp.zero, fun _ _ ↦ by simp⟩
    · simp only [θ1ε, curlθ1ε, hk, ↓reduceIte]
      refine ⟨hu_mem.1.const_smul (ε : ℂ), hu_mem.2.1.const_smul (ε : ℂ), fun Φ hΦ ↦ ?_⟩
      have h1 : (fun x ↦ ⟪(ε : ℂ) • u x, classicalCurlVec3C Φ x⟫_ℂ) =
          fun x ↦ starRingEnd ℂ (ε : ℂ) * ⟪u x, classicalCurlVec3C Φ x⟫_ℂ :=
        funext fun x ↦ inner_smul_left _ _ _
      have h2 : (fun x ↦ ⟪(ε : ℂ) • curlu x, Φ x⟫_ℂ) =
          fun x ↦ starRingEnd ℂ (ε : ℂ) * ⟪curlu x, Φ x⟫_ℂ :=
        funext fun x ↦ inner_smul_left _ _ _
      rw [h1, h2, integral_const_mul, integral_const_mul, hu_mem.2.2 Φ hΦ]
  have herr1 : ∀ k, hcurlNormOn Ω (θ1ε k - 0) (curlθ1ε k - 0) ≤ C₁ * ε * 1 := fun k ↦ by
    by_cases hk : k = 2
    · simp only [θ1ε, curlθ1ε, hk, ↓reduceIte, sub_zero, hcurlNormOn_def, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero, add_zero, Real.sqrt_zero]
      exact mul_nonneg (mul_nonneg hC₁_nn hε_pos.le) zero_le_one
    · have hsc : hcurlNormOn Ω ((ε : ℂ) • u) ((ε : ℂ) • curlu) = ε * C₁ := by
        dsimp only [C₁]
        rw [hcurlNormOn_def, hcurlNormOn_def]
        have hpt1 : (fun ξ ↦ ‖((ε : ℂ) • u) ξ‖ ^ 2) = fun ξ ↦ ε ^ 2 * ‖u ξ‖ ^ 2 := by
          ext ξ
          simp only [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hε_pos, mul_pow]
        have hpt2 : (fun ξ ↦ ‖((ε : ℂ) • curlu) ξ‖ ^ 2) = fun ξ ↦ ε ^ 2 * ‖curlu ξ‖ ^ 2 := by
          ext ξ
          simp only [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hε_pos, mul_pow]
        rw [hpt1, hpt2, integral_const_mul, integral_const_mul, ← mul_add,
          Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε_pos.le]
      simp only [θ1ε, curlθ1ε, hk, ↓reduceIte, sub_zero]
      change hcurlNormOn Ω (fun ξ ↦ (ε : ℂ) • u ξ) (fun ξ ↦ (ε : ℂ) • curlu ξ) ≤ C₁ * ε * 1
      rw [show (fun ξ ↦ (ε : ℂ) • u ξ) = (ε : ℂ) • u by rfl,
        show (fun ξ ↦ (ε : ℂ) • curlu ξ) = (ε : ℂ) • curlu by rfl, hsc]
      nlinarith
  refine ⟨ε, hε_pos, hε_le1, by linarith, θ1ε, curlθ1ε, hθ1ε_mem, herr1, ?_⟩
  let J : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if (i : ℕ) < 2 ∧ (j : ℕ) < 2 then 1 else 0
  have hJ_norm : ‖J‖ = 2 := by
    have hsq : ‖J‖ ^ 2 = 2 ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq]
      simp only [Fin.sum_univ_three, J, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
    exact le_antisymm (le_of_sq_le_sq hsq.le (by norm_num))
      (le_of_sq_le_sq hsq.ge (norm_nonneg _))
  have hI0 : mptIMatrix B 1 1 θ0Tilde (fun _ _ ↦ 0) = 0 := by
    ext i j
    rw [mptIMatrix_apply, Matrix.zero_apply]
    rw [setIntegral_eq_zero_of_forall_eq_zero fun ξ hξB ↦ by
      rw [hθ0_tot_zero i ξ hξB, hθ0_tot_zero j ξ hξB]; simp]
    simp
  have hR0 : mptRMatrix B Ω 1 1 (fun _ _ ↦ 0) = 0 := by
    ext i j; simp [mptRMatrix_apply]
  have hIε_eq : mptIMatrix B 1 1 θ0Tilde θ1ε = (cI * ε ^ 2) • J := by
    ext i j
    rw [mptIMatrix_apply, Matrix.smul_apply, smul_eq_mul]
    have hpt : ∀ ξ ∈ B, (1 : ℝ) * RCLike.re ⟪θ1ε i ξ + theta0Total θ0Tilde i ξ,
        θ1ε j ξ + theta0Total θ0Tilde j ξ⟫_ℂ =
        if (i : ℕ) < 2 ∧ (j : ℕ) < 2 then ε ^ 2 * ‖u ξ‖ ^ 2 else 0 := fun ξ hξB ↦ by
      rw [one_mul, hθ0_tot_zero i ξ hξB, hθ0_tot_zero j ξ hξB, add_zero, add_zero]
      rcases eq_or_ne i 2 with rfl | hi; · simp [θ1ε]
      rcases eq_or_ne j 2 with rfl | hj; · simp [θ1ε]
      have hi2 : (i : ℕ) < 2 := by have := i.isLt; have := Fin.val_ne_of_ne hi; omega
      have hj2 : (j : ℕ) < 2 := by have := j.isLt; have := Fin.val_ne_of_ne hj; omega
      simp only [θ1ε, hi, hj, ↓reduceIte, hi2, hj2, and_self, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal, ← mul_assoc]
      exact re_ofReal_mul_inner_self_sec52 ε (u ξ)
    rw [setIntegral_congr_fun measurableSet_ball hpt]
    rcases eq_or_ne i 2 with rfl | hi; · simp [J]
    rcases eq_or_ne j 2 with rfl | hj; · simp [J]
    have hi2 : (i : ℕ) < 2 := by have := i.isLt; have := Fin.val_ne_of_ne hi; omega
    have hj2 : (j : ℕ) < 2 := by have := j.isLt; have := Fin.val_ne_of_ne hj; omega
    simp only [J, Matrix.of_apply, hi2, hj2, and_self, ↓reduceIte, mul_one,
      integral_const_mul, cI]
    ring
  have hRε_eq : mptRMatrix B Ω 1 1 curlθ1ε = (-cR_abs * ε ^ 2) • J := by
    ext i j
    rw [mptRMatrix_apply, Matrix.smul_apply, smul_eq_mul]
    have hpt : ∀ ξ, (piecewisePermeability B 1 ξ)⁻¹ * RCLike.re ⟪curlθ1ε i ξ, curlθ1ε j ξ⟫_ℂ =
        if (i : ℕ) < 2 ∧ (j : ℕ) < 2 then ε ^ 2 * ‖curlu ξ‖ ^ 2 else 0 := fun ξ ↦ by
      have hp : (piecewisePermeability B 1 ξ)⁻¹ = 1 := by by_cases h : ξ ∈ B <;> simp [h]
      rw [hp, one_mul]
      rcases eq_or_ne i 2 with rfl | hi; · simp [curlθ1ε]
      rcases eq_or_ne j 2 with rfl | hj; · simp [curlθ1ε]
      have hi2 : (i : ℕ) < 2 := by have := i.isLt; have := Fin.val_ne_of_ne hi; omega
      have hj2 : (j : ℕ) < 2 := by have := j.isLt; have := Fin.val_ne_of_ne hj; omega
      simp only [curlθ1ε, hi, hj, ↓reduceIte, hi2, hj2, and_self, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal, ← mul_assoc]
      exact re_ofReal_mul_inner_self_sec52 ε (curlu ξ)
    rw [setIntegral_congr_fun measurableSet_ball fun ξ _ ↦ hpt ξ]
    rcases eq_or_ne i 2 with rfl | hi; · simp [J]
    rcases eq_or_ne j 2 with rfl | hj; · simp [J]
    have hi2 : (i : ℕ) < 2 := by have := i.isLt; have := Fin.val_ne_of_ne hi; omega
    have hj2 : (j : ℕ) < 2 := by have := j.isLt; have := Fin.val_ne_of_ne hj; omega
    simp only [J, Matrix.of_apply, hi2, hj2, and_self, ↓reduceIte, mul_one,
      integral_const_mul, cR_abs]
    ring
  have hnorm_Iε : ‖mptIMatrix B 1 1 θ0Tilde θ1ε‖ = 2 * cI * ε ^ 2 := by
    rw [hIε_eq, norm_smul, hJ_norm, Real.norm_of_nonneg (mul_nonneg hcI_pos.le (sq_nonneg ε))]
    ring
  have hnorm_Rε : ‖mptRMatrix B Ω 1 1 curlθ1ε‖ = 2 * cR_abs * ε ^ 2 := by
    rw [hRε_eq, norm_smul, hJ_norm, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg hcR_abs_nn, abs_of_nonneg (sq_nonneg ε)]
    ring
  have hRHS_eq : C * 1 ^ 3 * ε *
      (‖mptIMatrix B 1 1 θ0Tilde (fun _ _ ↦ 0)‖ + ‖mptIMatrix B 1 1 θ0Tilde θ1ε‖ +
        1 * (‖mptIMatrix B 1 1 θ0Tilde (fun _ _ ↦ 0)‖ +
          1 * ‖mptRMatrix B Ω 1 1 curlθ1ε‖ +
          1 * ‖mptRMatrix B Ω 1 1 (fun _ _ ↦ 0)‖ + ‖mptIMatrix B 1 1 θ0Tilde θ1ε‖)) =
      C * K_rhs * ε ^ 3 := by
    rw [hI0, hR0, hnorm_Iε, hnorm_Rε, norm_zero]
    dsimp only [K_rhs]; ring
  have hLHS_ge : cI * ε ^ 2 ≤
      ‖mptCommZtilde (mptRtildeMatrix B Ω 1 1 curlθ0Tilde (fun _ _ ↦ 0))
          (mptIMatrix B 1 1 θ0Tilde (fun _ _ ↦ 0)) -
        mptCommZtilde (mptRtildeMatrix B Ω 1 1 curlθ0Tilde curlθ1ε)
          (mptIMatrix B 1 1 θ0Tilde θ1ε)‖ := by
    have hz1 : mptCommZtilde (mptRtildeMatrix B Ω 1 1 curlθ0Tilde (fun _ _ ↦ 0))
        (mptIMatrix B 1 1 θ0Tilde (fun _ _ ↦ 0)) = 0 := by
      rw [hI0, mptCommZtilde_def]; simp
    have hcomm_JE : mptCommZtilde (mptRtildeMatrix B Ω 1 1 curlθ0Tilde curlθ1ε)
        (mptIMatrix B 1 1 θ0Tilde θ1ε) =
        (cI * ε ^ 2) • matrixCommutator (mptN0Matrix B Ω 1 1 curlθ0Tilde) J := by
      rw [mptCommZtilde_def, mptRtildeMatrix_def, hRε_eq, hIε_eq, matrixCommutator_def]
      ext i j
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hz1, zero_sub, norm_neg, hcomm_JE, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hcI_pos.le (sq_nonneg ε))]
    have h01_eq : matrixCommutator (mptN0Matrix B Ω 1 1 curlθ0Tilde) J 0 1 =
        mptN0Matrix B Ω 1 1 curlθ0Tilde 0 0 - mptN0Matrix B Ω 1 1 curlθ0Tilde 1 1 := by
      rw [matrixCommutator_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_three, Fin.sum_univ_three]
      simp [J]
      ring
    have hnorm_ge1 : 1 ≤ ‖matrixCommutator (mptN0Matrix B Ω 1 1 curlθ0Tilde) J‖ := by
      let Cmat := matrixCommutator (mptN0Matrix B Ω 1 1 curlθ0Tilde) J
      have hent : |Cmat 0 1| ≤ ‖Cmat‖ := by
        rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, frobenius_norm_sq_eq_sum_sq]
        have hi : ∑ j : Fin 3, Cmat 0 j ^ 2 ≤ ∑ i : Fin 3, ∑ j : Fin 3, Cmat i j ^ 2 :=
          Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (Cmat i j))
            (Finset.mem_univ 0)
        have hj : Cmat 0 1 ^ 2 ≤ ∑ j : Fin 3, Cmat 0 j ^ 2 :=
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (Cmat 0 j)) (Finset.mem_univ 1)
        exact hj.trans hi
      change |Cmat 0 1| ≤ _ at hent
      dsimp only [Cmat] at hent
      rw [h01_eq] at hent
      linarith [le_abs_self
        (mptN0Matrix B Ω 1 1 curlθ0Tilde 0 0 - mptN0Matrix B Ω 1 1 curlθ0Tilde 1 1)]
    nlinarith [mul_le_mul_of_nonneg_left hnorm_ge1 (mul_nonneg hcI_pos.le (sq_nonneg ε))]
  rw [hRHS_eq]
  have hlt_cI : C * K_rhs * ε < cI := by
    have h1 : C * K_rhs * ε ≤ C * K_rhs * (cI / (2 * C * K_rhs + 1)) :=
      mul_le_mul_of_nonneg_left hε_bound (by positivity)
    have h2 : C * K_rhs * (cI / (2 * C * K_rhs + 1)) < cI := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg hC_pos.le hK_rhs_nn) hcI_pos.le]
    exact h1.trans_lt h2
  have hlt_pow : C * K_rhs * ε ^ 3 < cI * ε ^ 2 := by
    calc C * K_rhs * ε ^ 3 = (C * K_rhs * ε) * ε ^ 2 := by ring
      _ < cI * ε ^ 2 := mul_lt_mul_of_pos_right hlt_cI (sq_pos_of_pos hε_pos)
  exact hlt_pow.trans_le hLHS_ge

end Papers.arxiv_2502_13038
