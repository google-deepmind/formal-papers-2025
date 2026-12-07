module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Saha, Dhruv Vansraj Rathore,
   Utpal Garain, "Cyclic Counterfactuals under Shift-Scale Interventions", arXiv:2510.25005
   (v2), https://arxiv.org/abs/2510.25005v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25005.Contraction
public import PaperLib.Probability.LogSobolev.Gaussian
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.MeanInequalities

/-!
# Sub-Gaussian Counterfactual Concentration for Contractive Cyclic SCMs

This module formalizes Proposition 2 (`prop:subgauss_counterfactual`) and Remark 2
(`rem:lp_version`) of Saha, Rathore, and Garain, "Cyclic Counterfactuals under Shift-Scale
Interventions" (`neurips_2025.tex`, lines 906-995). All results are proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2510_25005.lipschitzWith_twinConst_noise_piLp`,
  `Papers.arxiv_2510_25005.lipschitzWith_solutionMap_piLp`,
  `Papers.arxiv_2510_25005.lipschitzWith_solutionMap_l2`: global $\ell^p$ and $\ell^2$
  Lipschitz constants of the unique solution map of a shift-scale intervened twin SCM.
- `Papers.arxiv_2510_25005.norm_toEuclideanCLM_sqrt_le_of_posSemidef_le`: Loewner covariance
  bound $\Sigma \preceq \sigma^2 I \implies \|\Sigma^{1/2}\|_2 \le \sigma$.
- `Papers.arxiv_2510_25005.prop_subgauss_counterfactual_mgf`,
  `Papers.arxiv_2510_25005.prop_subgauss_counterfactual_tail`,
  `Papers.arxiv_2510_25005.prop_subgauss_counterfactual_abs_tail`: Proposition 2
  (`prop:subgauss_counterfactual`), sub-Gaussian MGF, one-sided tail, and two-sided tail bounds.
- `Papers.arxiv_2510_25005.id2pCLM`,
  `Papers.arxiv_2510_25005.rem_lp_version_mgf`,
  `Papers.arxiv_2510_25005.rem_lp_version_tail`,
  `Papers.arxiv_2510_25005.rem_lp_version_abs_tail`,
  `Papers.arxiv_2510_25005.opNorm_id_l2_to_lp_of_two_le`,
  `Papers.arxiv_2510_25005.opNorm_id_l2_to_lp_of_lt_two`,
  `Papers.arxiv_2510_25005.norm_toEuclideanCLM_sqrt_comp_id2p_le`,
  `Papers.arxiv_2510_25005.rem_lp_version_tail_of_le_smul_one`: Remark 2 (`rem:lp_version`),
  $\ell^p$ concentration via $\|\Sigma^{1/2}\|_{2 \to p}$ and exact evaluation of
  $\|I\|_{2 \to p}$.
-/

public section

namespace Papers.arxiv_2510_25005

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal MatrixOrder Topology

/-! ### 1. Private Concentration and `PiLp` Helpers -/

section Helpers

private lemma hasSubgaussianMGF_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c₁ c₂ : ℝ≥0} (hc : c₁ ≤ c₂) (h : HasSubgaussianMGF X c₁ μ) :
    HasSubgaussianMGF X c₂ μ where
  integrable_exp_mul := h.integrable_exp_mul
  mgf_le t := (h.mgf_le t).trans <| Real.exp_le_exp.mpr <| by
    have hle : (c₁ : ℝ) ≤ (c₂ : ℝ) := NNReal.coe_le_coe.mpr hc
    have hsq : 0 ≤ t ^ 2 / 2 := by positivity
    nlinarith

private lemma hasSubgaussianMGF_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {Y : Ω → Ω'} {X : Ω' → ℝ} {c : ℝ≥0}
    (hY : Measurable Y) (hX : Measurable X) (h : HasSubgaussianMGF (X ∘ Y) c μ) :
    HasSubgaussianMGF X c (μ.map Y) where
  integrable_exp_mul t := by
    refine (integrable_map_measure ?_ hY.aemeasurable).mpr (h.integrable_exp_mul t)
    exact (Real.measurable_exp.comp (measurable_const.mul hX)).aestronglyMeasurable
  mgf_le t := by
    have hm : AEStronglyMeasurable (fun x ↦ Real.exp (t * X x)) (μ.map Y) :=
      (Real.measurable_exp.comp (measurable_const.mul hX)).aestronglyMeasurable
    rw [mgf, integral_map hY.aemeasurable hm]
    exact h.mgf_le t

private lemma abs_sub_integral_measureReal_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} {c : ℝ≥0} (hsub : HasSubgaussianMGF X c P) {t : ℝ}
    (ht : 0 ≤ t) :
    P.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * (c : ℝ))) := by
  have hset : {ω | t ≤ |X ω|} ⊆ {ω | t ≤ X ω} ∪ {ω | t ≤ (-X) ω} := fun ω hω ↦ by
    rw [mem_ofPred_eq, le_abs'] at hω
    exact hω.elim (fun h1 ↦ Or.inr (by simp only [mem_ofPred_eq, Pi.neg_apply]; linarith)) Or.inl
  calc P.real {ω | t ≤ |X ω|}
      ≤ P.real ({ω | t ≤ X ω} ∪ {ω | t ≤ (-X) ω}) := measureReal_mono hset
    _ ≤ P.real {ω | t ≤ X ω} + P.real {ω | t ≤ (-X) ω} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / (2 * (c : ℝ))) + Real.exp (-t ^ 2 / (2 * (c : ℝ))) :=
        add_le_add (hsub.measure_ge_le ht) (hsub.neg.measure_ge_le ht)
    _ = 2 * Real.exp (-t ^ 2 / (2 * (c : ℝ))) := by ring

private lemma sum_abs_sq_eq_norm_sq {J : Type*} [Fintype J] (x : EuclideanSpace ℝ J) :
    ∑ j : J, |x j| ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ sq_abs (x j)

end Helpers

/-! ### 2. Global $\ell^p$ and $\ell^2$ Lipschitz Constants of the Twin Solution Map -/

section TwinLipschitz

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- If `M.mech x ·` is `1`-Lipschitz in `e` with respect to `PiLp p`, then for every fixed
endogenous twin vector `u : ι ⊕ ι → ℝ`, the shift-scale intervened twin mechanism
`e ↦ (shiftScaleTwin M A a b).mech u e` (with `|a j| ≤ 1` on `A`) is
`2 ^ (1 / p).toReal`-Lipschitz in `e`. For `p = 2` this constant is `√2`; for `p = ∞` it is
`1` since `(1 / (∞ : ℝ≥0∞)).toReal = 0`. -/
theorem lipschitzWith_twinConst_noise_piLp
    (M : CyclicSCM ι J (fun _ ↦ ℝ) (fun _ ↦ ℝ)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hnoise : ∀ x (e₁ e₂ : PiLp p (fun _ : J ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x e₁.ofLp) - WithLp.toLp p (M.mech x e₂.ofLp)‖ ≤ ‖e₁ - e₂‖)
    (A : Set (ι ⊕ ι)) (a b : ι ⊕ ι → ℝ) (ha : ∀ j ∈ A, |a j| ≤ 1) (u : ι ⊕ ι → ℝ) :
    LipschitzWith ((2 : ℝ≥0) ^ (1 / p).toReal)
      (fun e : PiLp p (fun _ : J ↦ ℝ) ↦
        WithLp.toLp p ((shiftScaleTwin M A a b).mech u e.ofLp)) := by
  classical
  refine LipschitzWith.of_dist_le_mul fun e₁ e₂ ↦ ?_
  let c : ι ⊕ ι → ℝ := fun k ↦ if k ∈ A then a k else 1
  have hc : ∀ k, |c k| ≤ 1 := fun k ↦ by
    by_cases hk : k ∈ A
    · simp only [c, hk, ↓reduceIte]; exact ha k hk
    · simp only [c, hk, ↓reduceIte, abs_one, le_refl]
  let w : PiLp p (fun _ : ι ⊕ ι ↦ ℝ) :=
    WithLp.toLp p (fun k ↦ M.twinConst.mech u e₁.ofLp k - M.twinConst.mech u e₂.ofLp k)
  have hdiff : WithLp.toLp p ((shiftScaleTwin M A a b).mech u e₁.ofLp) -
      WithLp.toLp p ((shiftScaleTwin M A a b).mech u e₂.ofLp) =
      WithLp.toLp p (fun k ↦ c k * w k) := by
    rw [← WithLp.toLp_sub]; congr 1; funext k
    simp only [Pi.sub_apply, shiftScaleTwin_def, shiftScaleIntervene_mech_apply, w, c]
    by_cases hk : k ∈ A
    · simp only [hk, ↓reduceIte]; ring
    · simp only [hk, ↓reduceIte, one_mul]
  have hw_le : ‖w‖ ≤ (2 : ℝ) ^ (1 / p).toReal * ‖e₁ - e₂‖ := by
    let eSum := PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) p (fun _ : ι ⊕ ι ↦ ℝ)
    let x₁ : ι → ℝ := fun i ↦ u (.inl i)
    let x₂ : ι → ℝ := fun i ↦ u (.inr i)
    have hfst : (eSum w).fst =
        WithLp.toLp p (M.mech x₁ e₁.ofLp) - WithLp.toLp p (M.mech x₁ e₂.ofLp) := by
      ext i
      change M.twinConst.mech u e₁.ofLp (.inl i) - M.twinConst.mech u e₂.ofLp (.inl i) =
        M.mech x₁ e₁.ofLp i - M.mech x₁ e₂.ofLp i
      rw [CyclicSCM.twinConst_mech_inl, CyclicSCM.twinConst_mech_inl]
    have hsnd : (eSum w).snd =
        WithLp.toLp p (M.mech x₂ e₁.ofLp) - WithLp.toLp p (M.mech x₂ e₂.ofLp) := by
      ext i
      change M.twinConst.mech u e₁.ofLp (.inr i) - M.twinConst.mech u e₂.ofLp (.inr i) =
        M.mech x₂ e₁.ofLp i - M.mech x₂ e₂.ofLp i
      rw [CyclicSCM.twinConst_mech_inr, CyclicSCM.twinConst_mech_inr]
    have h1 : ‖(eSum w).fst‖ ≤ ‖e₁ - e₂‖ := hfst ▸ hnoise x₁ e₁ e₂
    have h2 : ‖(eSum w).snd‖ ≤ ‖e₁ - e₂‖ := hsnd ▸ hnoise x₂ e₁ e₂
    have heq : ‖w‖ = dist (eSum w) 0 := by
      rw [dist_zero_right, ← eSum.isometry.norm_map_of_map_zero (map_zero _)]
    rw [heq]
    rcases p.dichotomy with rfl | hp
    · have h0 : (1 / (∞ : ℝ≥0∞)).toReal = 0 := by simp
      rw [h0, Real.rpow_zero, one_mul, WithLp.prod_dist_eq_sup]
      change max (dist (eSum w).fst 0) (dist (eSum w).snd 0) ≤ ‖e₁ - e₂‖
      rw [dist_zero_right, dist_zero_right]
      exact max_le h1 h2
    · have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp
      have h1p : (1 / p).toReal = 1 / p.toReal := by simp
      rw [h1p, WithLp.prod_dist_eq_add hp_pos]
      change (dist (eSum w).fst 0 ^ p.toReal + dist (eSum w).snd 0 ^ p.toReal) ^ (1 / p.toReal) ≤
        (2 : ℝ) ^ (1 / p.toReal) * ‖e₁ - e₂‖
      rw [dist_zero_right, dist_zero_right]
      have hsum : ‖(eSum w).fst‖ ^ p.toReal + ‖(eSum w).snd‖ ^ p.toReal ≤
          2 * ‖e₁ - e₂‖ ^ p.toReal := by
        have h1' : ‖(eSum w).fst‖ ^ p.toReal ≤ ‖e₁ - e₂‖ ^ p.toReal :=
          Real.rpow_le_rpow (norm_nonneg _) h1 hp_pos.le
        have h2' : ‖(eSum w).snd‖ ^ p.toReal ≤ ‖e₁ - e₂‖ ^ p.toReal :=
          Real.rpow_le_rpow (norm_nonneg _) h2 hp_pos.le
        linarith
      refine (Real.rpow_le_rpow (by positivity) hsum (one_div_pos.mpr hp_pos).le).trans_eq ?_
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  rw [dist_eq_norm, dist_eq_norm, hdiff]
  exact (piLp_norm_diagScale_le_self hc w).trans (by
    simpa [NNReal.coe_rpow] using hw_le)

/-- Under global $\kappa$-contraction in `x` ($\kappa < 1$) and `1`-Lipschitz dependence on `e`
in `PiLp p`, the global solution map `Φ := contractionSolutionMap (shiftScaleTwin M A a b) ...`
is `2 ^ (1 / p).toReal * (1 - κ)⁻¹`-Lipschitz from `PiLp p (fun _ : J ↦ ℝ)` to
`PiLp p (fun _ : ι ⊕ ι ↦ ℝ)`. -/
theorem lipschitzWith_solutionMap_piLp
    (M : CyclicSCM ι J (fun _ ↦ ℝ) (fun _ ↦ ℝ)) {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0}
    (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x.ofLp e) - WithLp.toLp p (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖)
    (A : Set (ι ⊕ ι)) (a b : ι ⊕ ι → ℝ) (ha : ∀ j ∈ A, |a j| ≤ 1)
    (hnoise : ∀ x (e₁ e₂ : PiLp p (fun _ : J ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x e₁.ofLp) - WithLp.toLp p (M.mech x e₂.ofLp)‖ ≤ ‖e₁ - e₂‖) :
    LipschitzWith ((2 : ℝ≥0) ^ (1 / p).toReal * (1 - κ)⁻¹)
      (fun e : PiLp p (fun _ : J ↦ ℝ) ↦
        WithLp.toLp p (contractionSolutionMap (shiftScaleTwin M A a b) hκ
          (shiftScaleTwin_contractive M hcontr A a b ha) e.ofLp)) := by
  let htwin_contr := shiftScaleTwin_contractive M hcontr A a b ha
  let Φ := contractionSolutionMap (shiftScaleTwin M A a b) hκ htwin_contr
  refine LipschitzWith.of_dist_le_mul fun e₁ e₂ ↦ ?_
  let u₁ : PiLp p (fun _ : ι ⊕ ι ↦ ℝ) := WithLp.toLp p (Φ e₁.ofLp)
  let u₂ : PiLp p (fun _ : ι ⊕ ι ↦ ℝ) := WithLp.toLp p (Φ e₂.ofLp)
  have hu₁ : u₁ = WithLp.toLp p ((shiftScaleTwin M A a b).mech u₁.ofLp e₁.ofLp) :=
    congrArg (WithLp.toLp p) (contractionSolutionMap_eq_mech _ hκ htwin_contr e₁.ofLp)
  have hu₂ : u₂ = WithLp.toLp p ((shiftScaleTwin M A a b).mech u₂.ofLp e₂.ofLp) :=
    congrArg (WithLp.toLp p) (contractionSolutionMap_eq_mech _ hκ htwin_contr e₂.ofLp)
  have h1 : ‖WithLp.toLp p ((shiftScaleTwin M A a b).mech u₁.ofLp e₁.ofLp) -
      WithLp.toLp p ((shiftScaleTwin M A a b).mech u₂.ofLp e₁.ofLp)‖ ≤
      (κ : ℝ) * ‖u₁ - u₂‖ :=
    htwin_contr e₁.ofLp u₁ u₂
  have h2 : ‖WithLp.toLp p ((shiftScaleTwin M A a b).mech u₂.ofLp e₁.ofLp) -
      WithLp.toLp p ((shiftScaleTwin M A a b).mech u₂.ofLp e₂.ofLp)‖ ≤
      (2 : ℝ) ^ (1 / p).toReal * ‖e₁ - e₂‖ := by
    simpa [dist_eq_norm, NNReal.coe_rpow] using
      (lipschitzWith_twinConst_noise_piLp M hnoise A a b ha u₂.ofLp).dist_le_mul e₁ e₂
  have htri : ‖u₁ - u₂‖ ≤ (κ : ℝ) * ‖u₁ - u₂‖ + (2 : ℝ) ^ (1 / p).toReal * ‖e₁ - e₂‖ := by
    calc ‖u₁ - u₂‖
        = ‖WithLp.toLp p ((shiftScaleTwin M A a b).mech u₁.ofLp e₁.ofLp) -
            WithLp.toLp p ((shiftScaleTwin M A a b).mech u₂.ofLp e₂.ofLp)‖ := by
          rw [← hu₁, ← hu₂]
      _ ≤ ‖WithLp.toLp p ((shiftScaleTwin M A a b).mech u₁.ofLp e₁.ofLp) -
            WithLp.toLp p ((shiftScaleTwin M A a b).mech u₂.ofLp e₁.ofLp)‖ +
            ‖WithLp.toLp p ((shiftScaleTwin M A a b).mech u₂.ofLp e₁.ofLp) -
              WithLp.toLp p ((shiftScaleTwin M A a b).mech u₂.ofLp e₂.ofLp)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (κ : ℝ) * ‖u₁ - u₂‖ + (2 : ℝ) ^ (1 / p).toReal * ‖e₁ - e₂‖ := add_le_add h1 h2
  have hpos : 0 < (1 - (κ : ℝ)) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hκ)
  have hle : ‖u₁ - u₂‖ ≤ (2 : ℝ) ^ (1 / p).toReal * (1 - (κ : ℝ))⁻¹ * ‖e₁ - e₂‖ := by
    have hmul : (1 - (κ : ℝ)) * ‖u₁ - u₂‖ ≤ (2 : ℝ) ^ (1 / p).toReal * ‖e₁ - e₂‖ := by linarith
    calc ‖u₁ - u₂‖ = (1 - (κ : ℝ))⁻¹ * ((1 - (κ : ℝ)) * ‖u₁ - u₂‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      _ ≤ (1 - (κ : ℝ))⁻¹ * ((2 : ℝ) ^ (1 / p).toReal * ‖e₁ - e₂‖) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpos.le)
      _ = (2 : ℝ) ^ (1 / p).toReal * (1 - (κ : ℝ))⁻¹ * ‖e₁ - e₂‖ := by ring
  simpa [dist_eq_norm, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_sub hκ.le, NNReal.coe_rpow]
    using hle

/-- Specialization of `lipschitzWith_solutionMap_piLp` to `p = 2`: the twin solution map has
Euclidean Lipschitz constant `√2 * (1 - κ)⁻¹`. -/
theorem lipschitzWith_solutionMap_l2
    (M : CyclicSCM ι J (fun _ ↦ ℝ) (fun _ ↦ ℝ)) {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : EuclideanSpace ℝ ι),
      ‖WithLp.toLp 2 (M.mech x.ofLp e) - WithLp.toLp 2 (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖)
    (A : Set (ι ⊕ ι)) (a b : ι ⊕ ι → ℝ) (ha : ∀ j ∈ A, |a j| ≤ 1)
    (hnoise : ∀ x (e₁ e₂ : EuclideanSpace ℝ J),
      ‖WithLp.toLp 2 (M.mech x e₁.ofLp) - WithLp.toLp 2 (M.mech x e₂.ofLp)‖ ≤ ‖e₁ - e₂‖) :
    LipschitzWith (⟨√2, Real.sqrt_nonneg 2⟩ * (1 - κ)⁻¹)
      (fun e : EuclideanSpace ℝ J ↦
        WithLp.toLp 2 (contractionSolutionMap (shiftScaleTwin M A a b) hκ
          (shiftScaleTwin_contractive M hcontr A a b ha) e.ofLp)) := by
  have hc : (⟨√2, Real.sqrt_nonneg 2⟩ : ℝ≥0) = (2 : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal :=
    NNReal.eq <| by simp [Real.sqrt_eq_rpow]; rfl
  simpa only [hc] using lipschitzWith_solutionMap_piLp (p := 2) M hκ hcontr A a b ha hnoise

end TwinLipschitz

/-! ### 3. Loewner Covariance Norm Bound (`Σ ≤ σ² I`) -/

section LoewnerBound

open Matrix
open scoped RealInnerProductSpace

/-- If `S : Matrix J J ℝ` is positive semidefinite and satisfies `S ≤ (σ ^ 2) • 1` in the Loewner
order for `0 ≤ σ`, then `‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖ ≤ σ`. -/
theorem norm_toEuclideanCLM_sqrt_le_of_posSemidef_le
    {J : Type*} [Fintype J] [DecidableEq J] {S : Matrix J J ℝ} (hS : S.PosSemidef)
    {σ : ℝ} (hσ : 0 ≤ σ) (hS_le : S ≤ (σ ^ 2) • (1 : Matrix J J ℝ)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖ ≤ σ := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  refine ContinuousLinearMap.opNorm_le_bound _ hσ fun x ↦ ?_
  have hsq : ‖T x‖ ^ 2 ≤ (σ * ‖x‖) ^ 2 := by
    have hsym : IsSelfAdjoint T := (CFC.sqrt_nonneg S).isSelfAdjoint.map _
    have hquad : ‖T x‖ ^ 2 = x.ofLp ⬝ᵥ S *ᵥ x.ofLp := by
      calc ‖T x‖ ^ 2 = ⟪T x, T x⟫ := (real_inner_self_eq_norm_sq (T x)).symm
        _ = ⟪x, T.adjoint (T x)⟫ := (ContinuousLinearMap.adjoint_inner_right T x (T x)).symm
        _ = ⟪x, (T * T) x⟫ := by rw [hsym.adjoint_eq]; rfl
        _ = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S * CFC.sqrt S) x⟫ := by
            rw [← map_mul]
        _ = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) S x⟫ := by
            rw [CFC.sqrt_mul_sqrt_self S hS.nonneg]
        _ = x.ofLp ⬝ᵥ S *ᵥ x.ofLp := Matrix.inner_toEuclideanCLM S x x
    have hdiff_psd : ((σ ^ 2) • (1 : Matrix J J ℝ) - S).PosSemidef := Matrix.le_iff.mp hS_le
    have hnonneg : 0 ≤ star x.ofLp ⬝ᵥ (((σ ^ 2) • (1 : Matrix J J ℝ) - S) *ᵥ x.ofLp) :=
      hdiff_psd.dotProduct_mulVec_nonneg x.ofLp
    have hxx : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
      have hid := Matrix.inner_toEuclideanCLM (1 : Matrix J J ℝ) x x
      simpa [real_inner_self_eq_norm_sq] using hid.symm
    have hcalc : star x.ofLp ⬝ᵥ (((σ ^ 2) • (1 : Matrix J J ℝ) - S) *ᵥ x.ofLp) =
        (σ * ‖x‖) ^ 2 - x.ofLp ⬝ᵥ S *ᵥ x.ofLp := by
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, hxx]
      ring
    linarith
  nlinarith [norm_nonneg (T x), mul_nonneg hσ (norm_nonneg x)]

end LoewnerBound

/-! ### 4. Remark 2 and Proposition 2: Sub-Gaussian Counterfactual Concentration -/

section Concentration

/-- Canonical continuous linear identity map `EuclideanSpace ℝ J →L[ℝ] PiLp p (fun _ : J ↦ ℝ)`.
-/
def id2pCLM (J : Type*) (p : ℝ≥0∞) :
    EuclideanSpace ℝ J →L[ℝ] PiLp p (fun _ : J ↦ ℝ) :=
  (PiLp.continuousLinearEquiv p ℝ _).symm.toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ _).toContinuousLinearMap

/-- Definitional equation for `id2pCLM`. -/
theorem id2pCLM_def (J : Type*) (p : ℝ≥0∞) :
    id2pCLM J p =
      (PiLp.continuousLinearEquiv p ℝ _).symm.toContinuousLinearMap.comp
        (PiLp.continuousLinearEquiv 2 ℝ _).toContinuousLinearMap := by
  rfl

/-- Evaluation of `id2pCLM` on `EuclideanSpace ℝ J`. -/
@[simp, grind =]
theorem id2pCLM_apply (J : Type*) (p : ℝ≥0∞) (x : EuclideanSpace ℝ J) :
    id2pCLM J p x = WithLp.toLp p x.ofLp := by
  rfl

/-- Evaluation of `id2pCLM` on `WithLp.toLp 2 x`. -/
theorem id2pCLM_toLp (J : Type*) (p : ℝ≥0∞) (x : J → ℝ) :
    id2pCLM J p (WithLp.toLp 2 x) = WithLp.toLp p x := by
  rfl

/-- **Remark 2 (`rem:lp_version`, sub-Gaussian MGF)**: under global $\kappa$-contraction
($\kappa < 1$) and `1`-Lipschitz noise dependence in `PiLp p` (`1 ≤ p ≤ ∞`), if `E ~ N(μ, S)`,
then for every `1`-Lipschitz functional `h : PiLp p (fun _ : ι ⊕ ι ↦ ℝ) → ℝ`,
`h(X, X') - E[h(X, X')]` has sub-Gaussian MGF with variance proxy
`2 ^ (2 * (1 / p).toReal) * (1 - κ)⁻¹ ^ 2 * ‖id2pCLM J p ∘L toEuclideanCLM (CFC.sqrt S)‖₊ ^ 2`.
-/
theorem rem_lp_version_mgf
    {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {M : CyclicSCM ι J (fun _ ↦ ℝ) (fun _ ↦ ℝ)} {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x.ofLp e) - WithLp.toLp p (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖)
    (A : Set (ι ⊕ ι)) (a b : ι ⊕ ι → ℝ) (ha : ∀ j ∈ A, |a j| ≤ 1)
    (hnoise : ∀ x (e₁ e₂ : PiLp p (fun _ : J ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x e₁.ofLp) - WithLp.toLp p (M.mech x e₂.ofLp)‖ ≤ ‖e₁ - e₂‖)
    {μ : EuclideanSpace ℝ J} {S : Matrix J J ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X_twin : Ω → ι ⊕ ι → ℝ} {E : Ω → J → ℝ}
    (hsol : (shiftScaleTwin M A a b).IsSolution P X_twin E)
    (hE_gauss : HasLaw (WithLp.toLp 2 ∘ E) (multivariateGaussian μ S) P)
    {h : PiLp p (fun _ : ι ⊕ ι ↦ ℝ) → ℝ} (hh : LipschitzWith 1 h) :
    HasSubgaussianMGF
      (fun ω ↦ h (WithLp.toLp p (X_twin ω)) - ∫ ω', h (WithLp.toLp p (X_twin ω')) ∂P)
      ((2 : ℝ≥0) ^ (2 * (1 / p).toReal) * (1 - κ)⁻¹ ^ 2 *
        ‖id2pCLM J p ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖₊ ^ 2) P := by
  let htwin_contr := shiftScaleTwin_contractive M hcontr A a b ha
  let Φ := contractionSolutionMap (shiftScaleTwin M A a b) hκ htwin_contr
  let T : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ J :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  let φ : EuclideanSpace ℝ J → EuclideanSpace ℝ J := fun z ↦ μ + T z
  let f : EuclideanSpace ℝ J → ℝ := fun e ↦ h (WithLp.toLp p (Φ e.ofLp))
  let g : EuclideanSpace ℝ J → ℝ := f ∘ φ
  let LΦ : ℝ≥0 := (2 : ℝ≥0) ^ (1 / p).toReal * (1 - κ)⁻¹
  let LS : ℝ≥0 := ‖id2pCLM J p ∘L T‖₊
  have hφ_lip : LipschitzWith LS (fun z : EuclideanSpace ℝ J ↦ id2pCLM J p (φ z)) := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    have hd : id2pCLM J p (φ z₁) - id2pCLM J p (φ z₂) = (id2pCLM J p ∘L T) (z₁ - z₂) := by
      simp [φ, map_add, map_sub]
    rw [dist_eq_norm, dist_eq_norm, hd]
    exact (id2pCLM J p ∘L T).le_opNorm (z₁ - z₂)
  have hg_lip : LipschitzWith (LΦ * LS) g := by
    have hΦ_lip : LipschitzWith LΦ
        (fun w : PiLp p (fun _ : J ↦ ℝ) ↦ WithLp.toLp p (Φ w.ofLp)) :=
      lipschitzWith_solutionMap_piLp M hκ hcontr A a b ha hnoise
    have hcomp : g = h ∘ (fun w : PiLp p (fun _ : J ↦ ℝ) ↦ WithLp.toLp p (Φ w.ofLp)) ∘
        (fun z : EuclideanSpace ℝ J ↦ id2pCLM J p (φ z)) := by
      ext z; simp [g, f, φ]
    rw [hcomp]
    have h1 : LipschitzWith (1 * LΦ * LS)
        (h ∘ (fun w : PiLp p (fun _ : J ↦ ℝ) ↦ WithLp.toLp p (Φ w.ofLp)) ∘
          (fun z : EuclideanSpace ℝ J ↦ id2pCLM J p (φ z))) :=
      (hh.comp hΦ_lip).comp hφ_lip
    rwa [one_mul] at h1
  have hg_sub := hasSubgaussianMGF_stdGaussian_sub_integral_of_lipschitzWith hg_lip
  have hφ_meas : Measurable φ := measurable_const.add T.continuous.measurable
  have hf_cont : Continuous f := by
    have hcont_to2p : Continuous (fun e : EuclideanSpace ℝ J ↦ id2pCLM J p e) :=
      (id2pCLM J p).continuous
    have hΦ_lip : LipschitzWith LΦ
        (fun w : PiLp p (fun _ : J ↦ ℝ) ↦ WithLp.toLp p (Φ w.ofLp)) :=
      lipschitzWith_solutionMap_piLp M hκ hcontr A a b ha hnoise
    have hcomp : f = (fun w : PiLp p (fun _ : J ↦ ℝ) ↦ h (WithLp.toLp p (Φ w.ofLp))) ∘
        id2pCLM J p := funext fun e ↦ rfl
    rw [hcomp]
    exact hh.continuous.comp (hΦ_lip.continuous.comp hcont_to2p)
  have hmap_gauss : (stdGaussian (EuclideanSpace ℝ J)).map φ = multivariateGaussian μ S := rfl
  have hint_eq1 : ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ J) =
      ∫ y, f y ∂multivariateGaussian μ S := by
    rw [← hmap_gauss, integral_map hφ_meas.aemeasurable hf_cont.aestronglyMeasurable]
    rfl
  have hint_eq2 : ∫ y, f y ∂multivariateGaussian μ S = ∫ ω', f ((WithLp.toLp 2 ∘ E) ω') ∂P := by
    rw [← hE_gauss.map_eq, integral_map hE_gauss.aemeasurable hf_cont.aestronglyMeasurable]
  have hsub_mv : HasSubgaussianMGF
      (fun e ↦ f e - ∫ ω', f ((WithLp.toLp 2 ∘ E) ω') ∂P)
      ((LΦ * LS) ^ 2) (multivariateGaussian μ S) := by
    rw [hint_eq1, hint_eq2] at hg_sub
    rw [← hmap_gauss]
    exact hasSubgaussianMGF_map hφ_meas (hf_cont.sub continuous_const).measurable hg_sub
  have hsub_P := HasSubgaussianMGF.of_map hE_gauss.aemeasurable (by
    rw [hE_gauss.map_eq]; exact hsub_mv)
  have hX_ae : X_twin =ᵐ[P] Φ ∘ E :=
    solution_ae_eq_contractionSolutionMap hκ htwin_contr hsol
  have hae_fx : (fun ω ↦ f ((WithLp.toLp 2 ∘ E) ω)) =ᵐ[P]
      (fun ω ↦ h (WithLp.toLp p (X_twin ω))) := by
    filter_upwards [hX_ae] with ω hω
    simp [f, hω]
  have hint_eq3 : ∫ ω', f ((WithLp.toLp 2 ∘ E) ω') ∂P =
      ∫ ω', h (WithLp.toLp p (X_twin ω')) ∂P :=
    integral_congr_ae hae_fx
  have hae_sub : ((fun e ↦ f e - ∫ ω', f ((WithLp.toLp 2 ∘ E) ω') ∂P) ∘ (WithLp.toLp 2 ∘ E)) =ᵐ[P]
      (fun ω ↦ h (WithLp.toLp p (X_twin ω)) - ∫ ω', h (WithLp.toLp p (X_twin ω')) ∂P) := by
    filter_upwards [hae_fx] with ω hω
    change f ((WithLp.toLp 2 ∘ E) ω) - ∫ ω', f ((WithLp.toLp 2 ∘ E) ω') ∂P =
      h (WithLp.toLp p (X_twin ω)) - ∫ ω', h (WithLp.toLp p (X_twin ω')) ∂P
    rw [hω, hint_eq3]
  have hconst : (LΦ * LS) ^ 2 =
      (2 : ℝ≥0) ^ (2 * (1 / p).toReal) * (1 - κ)⁻¹ ^ 2 *
        ‖id2pCLM J p ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖₊ ^ 2 := by
    apply NNReal.eq
    simp only [LΦ, LS, T, NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_ofNat]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    push_cast; rw [mul_comm _ 2]
  rw [← hconst]
  exact hsub_P.congr hae_sub

/-- **Remark 2 (`rem:lp_version`, one-sided tail)**: for every `1`-Lipschitz `h` in `PiLp p` and
`0 ≤ t`,
`P.real {ω | t ≤ h (toLp p (X_twin ω)) - E[h]} ≤`
`exp (-t² / (2^(1 + 2/p) (1 - κ)^(-2) ‖S^{1/2}‖_{2→p}²))`. -/
theorem rem_lp_version_tail
    {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {M : CyclicSCM ι J (fun _ ↦ ℝ) (fun _ ↦ ℝ)} {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x.ofLp e) - WithLp.toLp p (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖)
    (A : Set (ι ⊕ ι)) (a b : ι ⊕ ι → ℝ) (ha : ∀ j ∈ A, |a j| ≤ 1)
    (hnoise : ∀ x (e₁ e₂ : PiLp p (fun _ : J ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x e₁.ofLp) - WithLp.toLp p (M.mech x e₂.ofLp)‖ ≤ ‖e₁ - e₂‖)
    {μ : EuclideanSpace ℝ J} {S : Matrix J J ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X_twin : Ω → ι ⊕ ι → ℝ} {E : Ω → J → ℝ}
    (hsol : (shiftScaleTwin M A a b).IsSolution P X_twin E)
    (hE_gauss : HasLaw (WithLp.toLp 2 ∘ E) (multivariateGaussian μ S) P)
    {h : PiLp p (fun _ : ι ⊕ ι ↦ ℝ) → ℝ} (hh : LipschitzWith 1 h)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ h (WithLp.toLp p (X_twin ω)) - ∫ ω', h (WithLp.toLp p (X_twin ω')) ∂P} ≤
      Real.exp (-t ^ 2 / ((2 : ℝ) ^ (1 + 2 * (1 / p).toReal) * (1 - (κ : ℝ))⁻¹ ^ 2 *
        ‖id2pCLM J p ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖ ^ 2)) := by
  have hmgf := rem_lp_version_mgf hκ hcontr A a b ha hnoise hsol hE_gauss hh
  refine (hmgf.measure_ge_le ht).trans_eq ?_
  congr 2
  simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_rpow, NNReal.coe_ofNat, NNReal.coe_one,
    NNReal.coe_inv, NNReal.coe_sub hκ.le, coe_nnNorm]
  rw [Real.rpow_add (by norm_num), Real.rpow_one]
  ring

/-- **Remark 2 (`rem:lp_version`, two-sided tail)**. -/
theorem rem_lp_version_abs_tail
    {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {M : CyclicSCM ι J (fun _ ↦ ℝ) (fun _ ↦ ℝ)} {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x.ofLp e) - WithLp.toLp p (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖)
    (A : Set (ι ⊕ ι)) (a b : ι ⊕ ι → ℝ) (ha : ∀ j ∈ A, |a j| ≤ 1)
    (hnoise : ∀ x (e₁ e₂ : PiLp p (fun _ : J ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x e₁.ofLp) - WithLp.toLp p (M.mech x e₂.ofLp)‖ ≤ ‖e₁ - e₂‖)
    {μ : EuclideanSpace ℝ J} {S : Matrix J J ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X_twin : Ω → ι ⊕ ι → ℝ} {E : Ω → J → ℝ}
    (hsol : (shiftScaleTwin M A a b).IsSolution P X_twin E)
    (hE_gauss : HasLaw (WithLp.toLp 2 ∘ E) (multivariateGaussian μ S) P)
    {h : PiLp p (fun _ : ι ⊕ ι ↦ ℝ) → ℝ} (hh : LipschitzWith 1 h)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |h (WithLp.toLp p (X_twin ω)) - ∫ ω', h (WithLp.toLp p (X_twin ω')) ∂P|} ≤
      2 * Real.exp (-t ^ 2 / ((2 : ℝ) ^ (1 + 2 * (1 / p).toReal) * (1 - (κ : ℝ))⁻¹ ^ 2 *
        ‖id2pCLM J p ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖ ^ 2)) := by
  have := hE_gauss.isProbabilityMeasure
  have hmgf := rem_lp_version_mgf hκ hcontr A a b ha hnoise hsol hE_gauss hh
  refine (abs_sub_integral_measureReal_le hmgf ht).trans_eq ?_
  congr 3
  simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_rpow, NNReal.coe_ofNat, NNReal.coe_one,
    NNReal.coe_inv, NNReal.coe_sub hκ.le, coe_nnNorm]
  rw [Real.rpow_add (by norm_num), Real.rpow_one]
  ring

/-- **Proposition 2 (`prop:subgauss_counterfactual`, sub-Gaussian MGF)**: under global
$\ell^2$-contraction ($\kappa < 1$), `1`-Lipschitz noise dependence in $\ell^2$, and Gaussian
noise $\mathbf{E} \sim \mathcal{N}(\mu, S)$ with $S \preceq \sigma^2 I$ ($\sigma > 0$),
every `1`-Lipschitz functional `h` on $\ell^2$ satisfies sub-Gaussian MGF concentration with
variance proxy $2 (1 - \kappa)^{-2} \sigma^2$. -/
theorem prop_subgauss_counterfactual_mgf
    {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
    {M : CyclicSCM ι J (fun _ ↦ ℝ) (fun _ ↦ ℝ)} {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : EuclideanSpace ℝ ι),
      ‖WithLp.toLp 2 (M.mech x.ofLp e) - WithLp.toLp 2 (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖)
    (A : Set (ι ⊕ ι)) (a b : ι ⊕ ι → ℝ) (ha : ∀ j ∈ A, |a j| ≤ 1)
    (hnoise : ∀ x (e₁ e₂ : EuclideanSpace ℝ J),
      ‖WithLp.toLp 2 (M.mech x e₁.ofLp) - WithLp.toLp 2 (M.mech x e₂.ofLp)‖ ≤ ‖e₁ - e₂‖)
    {μ : EuclideanSpace ℝ J} {S : Matrix J J ℝ} (hS : S.PosSemidef)
    {σ : ℝ} (hσ : 0 < σ) (hS_le : S ≤ (σ ^ 2) • (1 : Matrix J J ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X_twin : Ω → ι ⊕ ι → ℝ} {E : Ω → J → ℝ}
    (hsol : (shiftScaleTwin M A a b).IsSolution P X_twin E)
    (hE_gauss : HasLaw (WithLp.toLp 2 ∘ E) (multivariateGaussian μ S) P)
    {h : PiLp 2 (fun _ : ι ⊕ ι ↦ ℝ) → ℝ} (hh : LipschitzWith 1 h) :
    HasSubgaussianMGF
      (fun ω ↦ h (WithLp.toLp 2 (X_twin ω)) - ∫ ω', h (WithLp.toLp 2 (X_twin ω')) ∂P)
      ((2 : ℝ≥0) * (1 - κ)⁻¹ ^ 2 * ⟨σ ^ 2, sq_nonneg σ⟩) P := by
  have hmgf := rem_lp_version_mgf (p := 2) hκ hcontr A a b ha hnoise hsol hE_gauss hh
  have hid2 : id2pCLM J 2 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ J) := by
    ext x j; rfl
  have hnorm_le : ‖id2pCLM J 2 ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖₊ ≤
      ⟨σ, hσ.le⟩ := by
    rw [hid2, ContinuousLinearMap.id_comp]
    exact NNReal.coe_le_coe.mp (norm_toEuclideanCLM_sqrt_le_of_posSemidef_le hS hσ.le hS_le)
  have hsq_le : ‖id2pCLM J 2 ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖₊ ^ 2 ≤
      ⟨σ ^ 2, sq_nonneg σ⟩ :=
    NNReal.coe_le_coe.mp
      ((pow_le_pow_left₀ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.mpr hnorm_le) 2).trans_eq rfl)
  have hc2 : (2 : ℝ≥0) ^ (2 * (1 / (2 : ℝ≥0∞)).toReal) = 2 := by
    apply NNReal.eq; simp
  rw [hc2] at hmgf
  exact hasSubgaussianMGF_mono (mul_le_mul_of_nonneg_left hsq_le (by positivity)) hmgf

/-- **Proposition 2 (`prop:subgauss_counterfactual`, one-sided tail)**:
`P.real {ω | t ≤ h (toLp 2 (X_twin ω)) - E[h]} ≤ exp (-t² / (4 (1 - κ)^(-2) σ²))` for `0 ≤ t`.
-/
theorem prop_subgauss_counterfactual_tail
    {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
    {M : CyclicSCM ι J (fun _ ↦ ℝ) (fun _ ↦ ℝ)} {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : EuclideanSpace ℝ ι),
      ‖WithLp.toLp 2 (M.mech x.ofLp e) - WithLp.toLp 2 (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖)
    (A : Set (ι ⊕ ι)) (a b : ι ⊕ ι → ℝ) (ha : ∀ j ∈ A, |a j| ≤ 1)
    (hnoise : ∀ x (e₁ e₂ : EuclideanSpace ℝ J),
      ‖WithLp.toLp 2 (M.mech x e₁.ofLp) - WithLp.toLp 2 (M.mech x e₂.ofLp)‖ ≤ ‖e₁ - e₂‖)
    {μ : EuclideanSpace ℝ J} {S : Matrix J J ℝ} (hS : S.PosSemidef)
    {σ : ℝ} (hσ : 0 < σ) (hS_le : S ≤ (σ ^ 2) • (1 : Matrix J J ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X_twin : Ω → ι ⊕ ι → ℝ} {E : Ω → J → ℝ}
    (hsol : (shiftScaleTwin M A a b).IsSolution P X_twin E)
    (hE_gauss : HasLaw (WithLp.toLp 2 ∘ E) (multivariateGaussian μ S) P)
    {h : PiLp 2 (fun _ : ι ⊕ ι ↦ ℝ) → ℝ} (hh : LipschitzWith 1 h)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ h (WithLp.toLp 2 (X_twin ω)) - ∫ ω', h (WithLp.toLp 2 (X_twin ω')) ∂P} ≤
      Real.exp (-t ^ 2 / (4 * (1 - (κ : ℝ))⁻¹ ^ 2 * σ ^ 2)) := by
  let S2 : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hmgf : HasSubgaussianMGF
      (fun ω ↦ h (WithLp.toLp 2 (X_twin ω)) - ∫ ω', h (WithLp.toLp 2 (X_twin ω')) ∂P)
      ((2 : ℝ≥0) * (1 - κ)⁻¹ ^ 2 * S2) P :=
    prop_subgauss_counterfactual_mgf hκ hcontr A a b ha hnoise hS hσ hS_le hsol hE_gauss hh
  have hc : (2 : ℝ) * (((2 : ℝ≥0) * (1 - κ)⁻¹ ^ 2 * S2 : ℝ≥0) : ℝ) =
      4 * (1 - (κ : ℝ))⁻¹ ^ 2 * σ ^ 2 := by
    rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow, NNReal.coe_inv,
      NNReal.coe_sub hκ.le, NNReal.coe_one]
    change 2 * (2 * (1 - (κ : ℝ))⁻¹ ^ 2 * σ ^ 2) = _
    ring
  exact (hmgf.measure_ge_le ht).trans_eq (by rw [hc])

/-- **Proposition 2 (`prop:subgauss_counterfactual`, two-sided tail)**:
`P.real {ω | t ≤ |h (toLp 2 (X_twin ω)) - E[h]|} ≤ 2 * exp (-t² / (4 (1 - κ)^(-2) σ²))` for
`0 ≤ t`. -/
theorem prop_subgauss_counterfactual_abs_tail
    {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
    {M : CyclicSCM ι J (fun _ ↦ ℝ) (fun _ ↦ ℝ)} {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : EuclideanSpace ℝ ι),
      ‖WithLp.toLp 2 (M.mech x.ofLp e) - WithLp.toLp 2 (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖)
    (A : Set (ι ⊕ ι)) (a b : ι ⊕ ι → ℝ) (ha : ∀ j ∈ A, |a j| ≤ 1)
    (hnoise : ∀ x (e₁ e₂ : EuclideanSpace ℝ J),
      ‖WithLp.toLp 2 (M.mech x e₁.ofLp) - WithLp.toLp 2 (M.mech x e₂.ofLp)‖ ≤ ‖e₁ - e₂‖)
    {μ : EuclideanSpace ℝ J} {S : Matrix J J ℝ} (hS : S.PosSemidef)
    {σ : ℝ} (hσ : 0 < σ) (hS_le : S ≤ (σ ^ 2) • (1 : Matrix J J ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X_twin : Ω → ι ⊕ ι → ℝ} {E : Ω → J → ℝ}
    (hsol : (shiftScaleTwin M A a b).IsSolution P X_twin E)
    (hE_gauss : HasLaw (WithLp.toLp 2 ∘ E) (multivariateGaussian μ S) P)
    {h : PiLp 2 (fun _ : ι ⊕ ι ↦ ℝ) → ℝ} (hh : LipschitzWith 1 h)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |h (WithLp.toLp 2 (X_twin ω)) - ∫ ω', h (WithLp.toLp 2 (X_twin ω')) ∂P|} ≤
      2 * Real.exp (-t ^ 2 / (4 * (1 - (κ : ℝ))⁻¹ ^ 2 * σ ^ 2)) := by
  have := hE_gauss.isProbabilityMeasure
  let S2 : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hmgf : HasSubgaussianMGF
      (fun ω ↦ h (WithLp.toLp 2 (X_twin ω)) - ∫ ω', h (WithLp.toLp 2 (X_twin ω')) ∂P)
      ((2 : ℝ≥0) * (1 - κ)⁻¹ ^ 2 * S2) P :=
    prop_subgauss_counterfactual_mgf hκ hcontr A a b ha hnoise hS hσ hS_le hsol hE_gauss hh
  have hc : (2 : ℝ) * (((2 : ℝ≥0) * (1 - κ)⁻¹ ^ 2 * S2 : ℝ≥0) : ℝ) =
      4 * (1 - (κ : ℝ))⁻¹ ^ 2 * σ ^ 2 := by
    rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow, NNReal.coe_inv,
      NNReal.coe_sub hκ.le, NNReal.coe_one]
    change 2 * (2 * (1 - (κ : ℝ))⁻¹ ^ 2 * σ ^ 2) = _
    ring
  exact (abs_sub_integral_measureReal_le hmgf ht).trans_eq (by rw [hc])

end Concentration

/-! ### 5. Exact Evaluation of $\|I\|_{2 \to p}$ and Loewner Specialization of Remark 2 -/

section IdNormAndSpecialization

private lemma opNorm_id2pCLM_le_of_two_le {J : Type*} [Fintype J] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 ≤ p) : ‖id2pCLM J p‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, id2pCLM_apply]
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [PiLp.norm_eq_ciSup]
    refine Real.iSup_le (fun j ↦ ?_) (norm_nonneg x)
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  · have hp2 : (2 : ℝ) ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hp_top (hp : (2 : ℝ≥0∞) ≤ p)
    have hp_pos : 0 < p.toReal := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hp2
    by_cases hx : x = 0
    · subst hx; simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [PiLp.norm_eq_sum hp_pos]
      have hterm : ∀ j : J, |x j| ^ p.toReal ≤ ‖x‖ ^ (p.toReal - 2) * |x j| ^ 2 := fun j ↦ by
        have hxj : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
        have hrat_le : |x j| / ‖x‖ ≤ 1 := (div_le_one hx_pos).mpr hxj
        have hrat_rpow : (|x j| / ‖x‖) ^ p.toReal ≤ (|x j| / ‖x‖) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (abs_nonneg _) hx_pos.le) hrat_le
            (by norm_num) hp2
        rw [Real.div_rpow (abs_nonneg _) hx_pos.le,
          Real.div_rpow (abs_nonneg _) hx_pos.le] at hrat_rpow
        have hmul := mul_le_mul_of_nonneg_right hrat_rpow (Real.rpow_nonneg hx_pos.le p.toReal)
        rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx_pos p.toReal).ne'] at hmul
        refine hmul.trans_eq ?_
        rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hx_pos.le,
          ← Real.rpow_add hx_pos, Real.rpow_two]
        ring_nf
      have hsum : ∑ j : J, ‖(WithLp.toLp p x.ofLp) j‖ ^ p.toReal ≤ ‖x‖ ^ p.toReal := by
        calc ∑ j : J, ‖(WithLp.toLp p x.ofLp) j‖ ^ p.toReal
            = ∑ j : J, |x j| ^ p.toReal := by simp [Real.norm_eq_abs]
          _ ≤ ∑ j : J, ‖x‖ ^ (p.toReal - 2) * |x j| ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ hterm j
          _ = ‖x‖ ^ (p.toReal - 2) * ∑ j : J, |x j| ^ 2 := by rw [Finset.mul_sum]
          _ = ‖x‖ ^ (p.toReal - 2) * ‖x‖ ^ 2 := by rw [sum_abs_sq_eq_norm_sq]
          _ = ‖x‖ ^ p.toReal := by
              rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add hx_pos]
              congr 1; ring
      refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        hsum (one_div_pos.mpr hp_pos).le).trans_eq ?_
      rw [← Real.rpow_mul hx_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

private lemma opNorm_id2pCLM_le_of_lt_two {J : Type*} [Fintype J] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p < 2) :
    ‖id2pCLM J p‖ ≤ (Fintype.card J : ℝ) ^ (1 / p.toReal - 1 / 2) := by
  have hp_top : p ≠ ∞ := (hp.trans_le le_top).ne
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top (Fact.out : (1 : ℝ≥0∞) ≤ p)
  have hp2 : p.toReal < 2 := by
    simpa using (ENNReal.toReal_lt_toReal hp_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).mpr hp
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg (Nat.cast_nonneg _) _) fun x ↦ ?_
  rw [id2pCLM_apply]
  rcases isEmpty_or_nonempty J with hJ | hJ
  · have : Subsingleton (EuclideanSpace ℝ J) := inferInstance
    simp [Subsingleton.elim x 0]
  have hd_pos : (0 : ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  have hpq : (2 / p.toReal).HolderConjugate (2 / (2 - p.toReal)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [one_lt_div hp_pos]; exact hp2
    · field_simp [hp_pos.ne', (sub_pos.mpr hp2).ne']; ring
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (f := fun j : J ↦ |x j| ^ p.toReal) (g := fun _ : J ↦ (1 : ℝ))
    (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun _ _ ↦ zero_le_one)
  have hsum_lhs : ∑ j : J, |x j| ^ p.toReal * 1 = ∑ j : J, |x j| ^ p.toReal := by simp
  have hsum_f : (∑ j : J, (|x j| ^ p.toReal) ^ (2 / p.toReal)) ^ (1 / (2 / p.toReal)) =
      ‖x‖ ^ p.toReal := by
    have h1 : ∀ j : J, (|x j| ^ p.toReal) ^ (2 / p.toReal) = |x j| ^ 2 := fun j ↦ by
      rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp_pos.ne', Real.rpow_two]
    simp_rw [h1, sum_abs_sq_eq_norm_sq]
    rw [one_div_div, ← Real.rpow_two ‖x‖, ← Real.rpow_mul (norm_nonneg x),
      mul_div_cancel₀ _ (by norm_num)]
  have hsum_g : (∑ _j : J, (1 : ℝ) ^ (2 / (2 - p.toReal))) ^ (1 / (2 / (2 - p.toReal))) =
      (Fintype.card J : ℝ) ^ ((2 - p.toReal) / 2) := by
    simp [Real.one_rpow]
  rw [hsum_lhs, hsum_f, hsum_g] at hholder
  rw [PiLp.norm_eq_sum hp_pos]
  have hnorm_sum :
      ∑ j : J, ‖(WithLp.toLp p x.ofLp) j‖ ^ p.toReal = ∑ j : J, |x j| ^ p.toReal := by
    simp [Real.norm_eq_abs]
  rw [hnorm_sum]
  refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    hholder (one_div_pos.mpr hp_pos).le).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg x) _) (Real.rpow_nonneg hd_pos.le _),
    ← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
    ← Real.rpow_mul hd_pos.le, mul_comm ‖x‖ _]
  rw [show (2 - p.toReal) / 2 * (1 / p.toReal) = 1 / p.toReal - 1 / 2 by
    field_simp [hp_pos.ne']]

/-- Exact operator norm $\|I\|_{2 \to p} = 1$ for `2 ≤ p ≤ ∞` on nonempty finite `J`. -/
theorem opNorm_id_l2_to_lp_of_two_le {J : Type*} [Fintype J] [Nonempty J]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) :
    ‖id2pCLM J p‖ = 1 := by
  refine le_antisymm (opNorm_id2pCLM_le_of_two_le hp) ?_
  classical
  let j₀ : J := Classical.arbitrary J
  let e₀ : EuclideanSpace ℝ J := PiLp.single 2 j₀ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hid_norm : ‖id2pCLM J p e₀‖ = 1 := by
    have hsingle : id2pCLM J p e₀ = PiLp.single p j₀ (1 : ℝ) := by
      ext j
      simp [e₀, PiLp.single_apply]
    rw [hsingle, PiLp.norm_single, norm_one]
  calc (1 : ℝ) = ‖id2pCLM J p e₀‖ := hid_norm.symm
    _ ≤ ‖id2pCLM J p‖ * ‖e₀‖ := (id2pCLM J p).le_opNorm e₀
    _ = ‖id2pCLM J p‖ := by rw [he₀_norm, mul_one]

/-- Exact operator norm $\|I\|_{2 \to p} = |J|^{1/p - 1/2}$ for `1 ≤ p < 2` on nonempty finite
`J`. -/
theorem opNorm_id_l2_to_lp_of_lt_two {J : Type*} [Fintype J] [Nonempty J]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < 2) :
    ‖id2pCLM J p‖ = (Fintype.card J : ℝ) ^ (1 / p.toReal - 1 / 2) := by
  refine le_antisymm (opNorm_id2pCLM_le_of_lt_two hp) ?_
  have hp_top : p ≠ ∞ := (hp.trans_le le_top).ne
  have hd_pos : (0 : ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  let v : EuclideanSpace ℝ J := WithLp.toLp 2 (1 : J → ℝ)
  have hv_norm : ‖v‖ = (Fintype.card J : ℝ) ^ (1 / 2 : ℝ) := by
    have h2 : (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 := by simp
    simpa [v, h2] using PiLp.norm_toLp_one (ι := J) (p := (2 : ℝ≥0∞)) (β := ℝ) (by norm_num)
  have hid_norm : ‖id2pCLM J p v‖ = (Fintype.card J : ℝ) ^ (1 / p.toReal) := by
    have hp1 : (1 / p).toReal = 1 / p.toReal := by simp
    have heq : id2pCLM J p v = WithLp.toLp p (1 : J → ℝ) := rfl
    simpa [heq, hp1] using PiLp.norm_toLp_one (ι := J) (p := p) (β := ℝ) hp_top
  have hle : (Fintype.card J : ℝ) ^ (1 / p.toReal) ≤
      ‖id2pCLM J p‖ * (Fintype.card J : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← hid_norm, ← hv_norm]
    exact (id2pCLM J p).le_opNorm v
  have hdiv := div_le_div_of_nonneg_right hle (Real.rpow_nonneg hd_pos.le (1 / 2))
  have hpow_pos : (0 : ℝ) < (Fintype.card J : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hd_pos _
  rw [mul_div_cancel_right₀ _ hpow_pos.ne', ← Real.rpow_sub hd_pos] at hdiv
  exact hdiv

/-- Bound on `‖id2pCLM J p ∘L toEuclideanCLM (CFC.sqrt S)‖` under `S ≤ (σ ^ 2) • 1`. -/
theorem norm_toEuclideanCLM_sqrt_comp_id2p_le
    {J : Type*} [Fintype J] [DecidableEq J] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {S : Matrix J J ℝ} (hS : S.PosSemidef) {σ : ℝ} (hσ : 0 ≤ σ)
    (hS_le : S ≤ (σ ^ 2) • (1 : Matrix J J ℝ)) :
    ‖id2pCLM J p ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖ ≤
      σ * ‖id2pCLM J p‖ := by
  calc ‖id2pCLM J p ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖
      ≤ ‖id2pCLM J p‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖id2pCLM J p‖ * σ :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanCLM_sqrt_le_of_posSemidef_le hS hσ hS_le)
          (norm_nonneg _)
    _ = σ * ‖id2pCLM J p‖ := mul_comm _ _

/-- **Remark 2 (`rem:lp_version`, Loewner specialization for `2 ≤ p ≤ ∞`)**. -/
theorem rem_lp_version_tail_of_le_smul_one_of_two_le
    {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p)
    {M : CyclicSCM ι J (fun _ ↦ ℝ) (fun _ ↦ ℝ)} {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x.ofLp e) - WithLp.toLp p (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖)
    (A : Set (ι ⊕ ι)) (a b : ι ⊕ ι → ℝ) (ha : ∀ j ∈ A, |a j| ≤ 1)
    (hnoise : ∀ x (e₁ e₂ : PiLp p (fun _ : J ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x e₁.ofLp) - WithLp.toLp p (M.mech x e₂.ofLp)‖ ≤ ‖e₁ - e₂‖)
    {μ : EuclideanSpace ℝ J} {S : Matrix J J ℝ} (hS : S.PosSemidef)
    {σ : ℝ} (hσ : 0 ≤ σ) (hS_le : S ≤ (σ ^ 2) • (1 : Matrix J J ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X_twin : Ω → ι ⊕ ι → ℝ} {E : Ω → J → ℝ}
    (hsol : (shiftScaleTwin M A a b).IsSolution P X_twin E)
    (hE_gauss : HasLaw (WithLp.toLp 2 ∘ E) (multivariateGaussian μ S) P)
    {h : PiLp p (fun _ : ι ⊕ ι ↦ ℝ) → ℝ} (hh : LipschitzWith 1 h)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ h (WithLp.toLp p (X_twin ω)) - ∫ ω', h (WithLp.toLp p (X_twin ω')) ∂P} ≤
      Real.exp (-t ^ 2 / ((2 : ℝ) ^ (1 + 2 * (1 / p).toReal) * (1 - (κ : ℝ))⁻¹ ^ 2 *
        σ ^ 2)) := by
  have hmgf := rem_lp_version_mgf hκ hcontr A a b ha hnoise hsol hE_gauss hh
  let B : ℝ≥0 := ⟨σ, hσ⟩
  have hcomp_le : ‖id2pCLM J p ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖₊ ≤ B :=
    NNReal.coe_le_coe.mp (by
      calc ‖id2pCLM J p ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖
          ≤ σ * ‖id2pCLM J p‖ := norm_toEuclideanCLM_sqrt_comp_id2p_le p hS hσ hS_le
        _ ≤ σ * 1 := mul_le_mul_of_nonneg_left (opNorm_id2pCLM_le_of_two_le hp) hσ
        _ = σ := mul_one σ)
  have hmgf' := hasSubgaussianMGF_mono
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcomp_le 2) (by positivity)) hmgf
  have hc : (2 : ℝ) *
      (((2 : ℝ≥0) ^ (2 * (1 / p).toReal) * (1 - κ)⁻¹ ^ 2 * B ^ 2 : ℝ≥0) : ℝ) =
      (2 : ℝ) ^ (1 + 2 * (1 / p).toReal) * (1 - (κ : ℝ))⁻¹ ^ 2 * σ ^ 2 := by
    rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_ofNat, NNReal.coe_pow,
      NNReal.coe_inv, NNReal.coe_sub hκ.le, NNReal.coe_one, NNReal.coe_pow]
    change 2 * ((2 : ℝ) ^ (2 * (1 / p).toReal) * (1 - (κ : ℝ))⁻¹ ^ 2 * σ ^ 2) = _
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
    ring
  exact (hmgf'.measure_ge_le ht).trans_eq (by rw [hc])

/-- **Remark 2 (`rem:lp_version`, Loewner specialization for `1 ≤ p < 2`)**. -/
theorem rem_lp_version_tail_of_le_smul_one_of_lt_two
    {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < 2)
    {M : CyclicSCM ι J (fun _ ↦ ℝ) (fun _ ↦ ℝ)} {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x.ofLp e) - WithLp.toLp p (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖)
    (A : Set (ι ⊕ ι)) (a b : ι ⊕ ι → ℝ) (ha : ∀ j ∈ A, |a j| ≤ 1)
    (hnoise : ∀ x (e₁ e₂ : PiLp p (fun _ : J ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x e₁.ofLp) - WithLp.toLp p (M.mech x e₂.ofLp)‖ ≤ ‖e₁ - e₂‖)
    {μ : EuclideanSpace ℝ J} {S : Matrix J J ℝ} (hS : S.PosSemidef)
    {σ : ℝ} (hσ : 0 ≤ σ) (hS_le : S ≤ (σ ^ 2) • (1 : Matrix J J ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X_twin : Ω → ι ⊕ ι → ℝ} {E : Ω → J → ℝ}
    (hsol : (shiftScaleTwin M A a b).IsSolution P X_twin E)
    (hE_gauss : HasLaw (WithLp.toLp 2 ∘ E) (multivariateGaussian μ S) P)
    {h : PiLp p (fun _ : ι ⊕ ι ↦ ℝ) → ℝ} (hh : LipschitzWith 1 h)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ h (WithLp.toLp p (X_twin ω)) - ∫ ω', h (WithLp.toLp p (X_twin ω')) ∂P} ≤
      Real.exp (-t ^ 2 / ((2 : ℝ) ^ (1 + 2 * (1 / p).toReal) * (1 - (κ : ℝ))⁻¹ ^ 2 *
        σ ^ 2 * (Fintype.card J : ℝ) ^ (2 * (1 / p.toReal - 1 / 2)))) := by
  have hmgf := rem_lp_version_mgf hκ hcontr A a b ha hnoise hsol hE_gauss hh
  let B : ℝ≥0 := ⟨σ * (Fintype.card J : ℝ) ^ (1 / p.toReal - 1 / 2),
    mul_nonneg hσ (Real.rpow_nonneg (Nat.cast_nonneg _) _)⟩
  have hcomp_le : ‖id2pCLM J p ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖₊ ≤ B :=
    NNReal.coe_le_coe.mp (by
      calc ‖id2pCLM J p ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖
          ≤ σ * ‖id2pCLM J p‖ := norm_toEuclideanCLM_sqrt_comp_id2p_le p hS hσ hS_le
        _ ≤ σ * (Fintype.card J : ℝ) ^ (1 / p.toReal - 1 / 2) :=
            mul_le_mul_of_nonneg_left (opNorm_id2pCLM_le_of_lt_two hp) hσ)
  have hmgf' := hasSubgaussianMGF_mono
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcomp_le 2) (by positivity)) hmgf
  have hc : (2 : ℝ) *
      (((2 : ℝ≥0) ^ (2 * (1 / p).toReal) * (1 - κ)⁻¹ ^ 2 * B ^ 2 : ℝ≥0) : ℝ) =
      (2 : ℝ) ^ (1 + 2 * (1 / p).toReal) * (1 - (κ : ℝ))⁻¹ ^ 2 * σ ^ 2 *
        (Fintype.card J : ℝ) ^ (2 * (1 / p.toReal - 1 / 2)) := by
    rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_ofNat, NNReal.coe_pow,
      NNReal.coe_inv, NNReal.coe_sub hκ.le, NNReal.coe_one, NNReal.coe_pow]
    change 2 * ((2 : ℝ) ^ (2 * (1 / p).toReal) * (1 - (κ : ℝ))⁻¹ ^ 2 *
      (σ * (Fintype.card J : ℝ) ^ (1 / p.toReal - 1 / 2)) ^ 2) = _
    rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_pow,
      ← Real.rpow_natCast ((Fintype.card J : ℝ) ^ _),
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    push_cast; rw [mul_comm _ 2]; ring
  exact (hmgf'.measure_ge_le ht).trans_eq (by rw [hc])

/-- **Remark 2 (`rem:lp_version`, unified Loewner specialization for all `1 ≤ p ≤ ∞`)**. -/
theorem rem_lp_version_tail_of_le_smul_one
    {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {M : CyclicSCM ι J (fun _ ↦ ℝ) (fun _ ↦ ℝ)} {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x.ofLp e) - WithLp.toLp p (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖)
    (A : Set (ι ⊕ ι)) (a b : ι ⊕ ι → ℝ) (ha : ∀ j ∈ A, |a j| ≤ 1)
    (hnoise : ∀ x (e₁ e₂ : PiLp p (fun _ : J ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x e₁.ofLp) - WithLp.toLp p (M.mech x e₂.ofLp)‖ ≤ ‖e₁ - e₂‖)
    {μ : EuclideanSpace ℝ J} {S : Matrix J J ℝ} (hS : S.PosSemidef)
    {σ : ℝ} (hσ : 0 ≤ σ) (hS_le : S ≤ (σ ^ 2) • (1 : Matrix J J ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X_twin : Ω → ι ⊕ ι → ℝ} {E : Ω → J → ℝ}
    (hsol : (shiftScaleTwin M A a b).IsSolution P X_twin E)
    (hE_gauss : HasLaw (WithLp.toLp 2 ∘ E) (multivariateGaussian μ S) P)
    {h : PiLp p (fun _ : ι ⊕ ι ↦ ℝ) → ℝ} (hh : LipschitzWith 1 h)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ h (WithLp.toLp p (X_twin ω)) - ∫ ω', h (WithLp.toLp p (X_twin ω')) ∂P} ≤
      Real.exp (-t ^ 2 / ((2 : ℝ) ^ (1 + 2 * (1 / p).toReal) * (1 - (κ : ℝ))⁻¹ ^ 2 *
        σ ^ 2 * (if 2 ≤ p then 1 else (Fintype.card J : ℝ) ^ (2 * (1 / p.toReal - 1 / 2))))) := by
  by_cases hp : 2 ≤ p
  · simp only [hp, ↓reduceIte, mul_one]
    exact rem_lp_version_tail_of_le_smul_one_of_two_le hp hκ hcontr A a b ha hnoise hS hσ hS_le
      hsol hE_gauss hh ht
  · simp only [hp, ↓reduceIte]
    exact rem_lp_version_tail_of_le_smul_one_of_lt_two (lt_of_not_ge hp) hκ hcontr A a b ha hnoise
      hS hσ hS_le hsol hE_gauss hh ht

end IdNormAndSpecialization

end Papers.arxiv_2510_25005
