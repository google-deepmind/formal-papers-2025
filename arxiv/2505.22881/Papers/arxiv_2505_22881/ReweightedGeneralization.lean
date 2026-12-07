module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyungki Im, Wyame Benslimane, Paul Grigas,
   "Smart Surrogate Losses for Contextual Stochastic Linear Optimization with Robust
   Constraints", arXiv:2505.22881 (v1), https://arxiv.org/abs/2505.22881v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_22881.GeneralizationBounds

import Papers.arxiv_2505_22881.LinearCoveringHelpers
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Importance-Reweighted Empirical Concentration and Generalization Bounds

This module formalizes Lemma B.3 and Proposition B.4 from Appendix B.1 (`arXiv-supp.tex:97-115`) of
Hyungki Im, Wyame Benslimane, and Paul Grigas, *Smart Surrogate Losses for Contextual Stochastic
Linear Optimization with Robust Constraints* (`arXiv:2505.22881v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_22881.empirical_reweighted_diff_le_pointwise`,
  `Papers.arxiv_2505_22881.empirical_reweighted_diff_le_uniform`,
  `Papers.arxiv_2505_22881.counterexample_lem_kmm_uniform_unrestricted`.
- `Papers.arxiv_2505_22881.reweighted_cost_generalization_bound_pointwise`,
  `Papers.arxiv_2505_22881.reweighted_cost_generalization_bound_uniform`,
  `Papers.arxiv_2505_22881.costRademacherComplexity_linear_le_nonvacuity`.

## Source correspondence

- Appendix B.1 (`arXiv-supp.tex:97-115`): Lemma B.3 $\leftrightarrow$
  `empirical_reweighted_diff_le_pointwise`, `empirical_reweighted_diff_le_uniform`,
  `counterexample_lem_kmm_uniform_unrestricted`; Proposition B.4 $\leftrightarrow$
  `reweighted_cost_generalization_bound_pointwise`,
  `reweighted_cost_generalization_bound_uniform`.

## Formalization Notes

- Appendix B.1, Lemma B.3 (`arXiv-supp.tex:99-105`, `arXiv:2505.22881v1`) and
  Proposition B.4 (`arXiv-supp.tex:108-114`, `arXiv:2505.22881v1`): Huang et al. (2006) Lemma 4
  bounds a fixed $f$ (`empirical_reweighted_diff_le_pointwise`,
  `reweighted_cost_generalization_bound_pointwise`), while uniformity over $\mathcal{F}$ requires
  complexity control (`counterexample_lem_kmm_uniform_unrestricted`; repaired in
  `empirical_reweighted_diff_le_uniform` and `reweighted_cost_generalization_bound_uniform`).
  Additionally, Proposition B.4 inherits the `[0, omegaBound S C]` nonnegativity and range bound on
  the support `X ×ˢ C` (`D (X ×ˢ C)ᶜ = 0`, `Dtilde (X ×ˢ C)ᶜ = 0`) from Bartlett and Mendelson
  (2002), left implicit in `arXiv-supp.tex:108-114`.
-/

public section

namespace Papers.arxiv_2505_22881

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

private abbrev Vec (k : ℕ) := EuclideanSpace ℝ (Fin k)
private abbrev CtxCost (p d : ℕ) := EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)
private abbrev SamplePair (n p d : ℕ) := (Fin n → CtxCost p d) × (Fin n → CtxCost p d)

/-! ### 1. Sub-Gaussian Concentration and Symmetrization Helpers -/

private lemma measureReal_compl_ge_one_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : Set Ω} (huniv : univ ⊆ A ∪ B) {δ : ℝ} (hB : μ.real B ≤ δ) :
    1 - δ ≤ μ.real A := by
  linarith [(probReal_univ (μ := μ)).symm.le.trans
    ((measureReal_mono huniv).trans (measureReal_union_le A B))]

private lemma measureReal_ge_one_sub_of_omega {Ω_sp : Type*} [MeasurableSpace Ω_sp]
    {μ : Measure Ω_sp} [IsProbabilityMeasure μ] {Ω δ : ℝ} (hδ : 0 < δ) (hΩ : 0 ≤ Ω)
    {A : Set Ω_sp} {W : Ω_sp → ℝ} {t : ℝ} (h0 : Ω = 0 → ∀ ω, ω ∈ A) (hpos : ∀ ω, W ω < t → ω ∈ A)
    (htail : 0 < Ω → μ.real {ω | t ≤ W ω} ≤ δ) : 1 - δ ≤ μ.real A := by
  rcases eq_or_lt_of_le hΩ with hΩ0 | hΩ_pos
  · rw [eq_univ_of_forall (h0 hΩ0.symm), probReal_univ]; linarith
  · refine measureReal_compl_ge_one_sub
      (fun ω _ ↦ if hbad : t ≤ W ω then Or.inr hbad else Or.inl (hpos ω (not_le.mp hbad)))
      (htail hΩ_pos)

private lemma exists_measurable_subset_full_of_compl_null₂ {α : Type*} [MeasurableSpace α]
    {μ₁ μ₂ : Measure α} {S : Set α} (h₁ : μ₁ Sᶜ = 0) (h₂ : μ₂ Sᶜ = 0) :
    ∃ M : Set α, MeasurableSet M ∧ M ⊆ S ∧ μ₁ Mᶜ = 0 ∧ μ₂ Mᶜ = 0 := by
  obtain ⟨N₁, hN₁_sub, hN₁_meas, hN₁_null⟩ := exists_measurable_superset_of_null h₁
  obtain ⟨N₂, hN₂_sub, hN₂_meas, hN₂_null⟩ := exists_measurable_superset_of_null h₂
  refine ⟨(N₁ ∩ N₂)ᶜ, (hN₁_meas.inter hN₂_meas).compl, fun z hz ↦ ?_,
    by rw [compl_compl]; exact measure_mono_null inter_subset_left hN₁_null,
    by rw [compl_compl]; exact measure_mono_null inter_subset_right hN₂_null⟩
  by_contra hnot; exact hz ⟨hN₁_sub hnot, hN₂_sub hnot⟩

private lemma measureReal_pi_prod_not_forall_mem_eq_zero {α : Type*} [MeasurableSpace α]
    {μ₁ μ₂ : Measure α} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {n : ℕ}
    {M : Set α} (hM : MeasurableSet M) (h₁ : μ₁ Mᶜ = 0) (h₂ : μ₂ Mᶜ = 0) :
    ((Measure.pi fun _ : Fin n ↦ μ₁).prod (Measure.pi fun _ : Fin n ↦ μ₂)).real
      {pair : (Fin n → α) × (Fin n → α) | ¬ ((∀ i : Fin n, pair.1 i ∈ M) ∧
        (∀ j : Fin n, pair.2 j ∈ M))} = 0 := by
  classical
  let B₁ : Set (Fin n → α) := ⋃ i : Fin n, (fun s₁ ↦ s₁ i) ⁻¹' Mᶜ
  let B₂ : Set (Fin n → α) := ⋃ j : Fin n, (fun s₂ ↦ s₂ j) ⁻¹' Mᶜ
  have hB₁_meas : MeasurableSet B₁ :=
    MeasurableSet.iUnion fun i ↦ hM.compl.preimage (measurable_pi_apply i)
  have hB₂_meas : MeasurableSet B₂ :=
    MeasurableSet.iUnion fun j ↦ hM.compl.preimage (measurable_pi_apply j)
  have hB₁_null : (Measure.pi fun _ : Fin n ↦ μ₁) B₁ = 0 := by
    refine measure_iUnion_null fun i ↦ ?_
    rw [← Measure.map_apply (measurable_pi_apply i) hM.compl,
      (measurePreserving_eval (fun _ : Fin n ↦ μ₁) i).map_eq, h₁]
  have hB₂_null : (Measure.pi fun _ : Fin n ↦ μ₂) B₂ = 0 := by
    refine measure_iUnion_null fun j ↦ ?_
    rw [← Measure.map_apply (measurable_pi_apply j) hM.compl,
      (measurePreserving_eval (fun _ : Fin n ↦ μ₂) j).map_eq, h₂]
  have hsub : {pair : (Fin n → α) × (Fin n → α) |
        ¬ ((∀ i : Fin n, pair.1 i ∈ M) ∧ (∀ j : Fin n, pair.2 j ∈ M))} ⊆
      Prod.fst ⁻¹' B₁ ∪ Prod.snd ⁻¹' B₂ := by
    rintro ⟨s₁, s₂⟩ hnot
    by_cases hs₁ : ∀ i : Fin n, s₁ i ∈ M
    · have hs₂ : ¬ ∀ j : Fin n, s₂ j ∈ M := fun h ↦ hnot ⟨hs₁, h⟩
      push Not at hs₂; rcases hs₂ with ⟨j, hj⟩
      exact Or.inr (mem_iUnion.mpr ⟨j, hj⟩)
    · push Not at hs₁; rcases hs₁ with ⟨i, hi⟩
      exact Or.inl (mem_iUnion.mpr ⟨i, hi⟩)
  have hP₁ : ((Measure.pi fun _ : Fin n ↦ μ₁).prod (Measure.pi fun _ : Fin n ↦ μ₂))
      (Prod.fst ⁻¹' B₁) = 0 := by
    rw [← Measure.map_apply measurable_fst hB₁_meas, ← Measure.fst, Measure.fst_prod, hB₁_null]
  have hP₂ : ((Measure.pi fun _ : Fin n ↦ μ₁).prod (Measure.pi fun _ : Fin n ↦ μ₂))
      (Prod.snd ⁻¹' B₂) = 0 := by
    rw [← Measure.map_apply measurable_snd hB₂_meas, ← Measure.snd, Measure.snd_prod, hB₂_null]
  rw [measureReal_def]
  have hzero : ((Measure.pi fun _ : Fin n ↦ μ₁).prod (Measure.pi fun _ : Fin n ↦ μ₂))
      {pair : (Fin n → α) × (Fin n → α) | ¬ ((∀ i : Fin n, pair.1 i ∈ M) ∧
        (∀ j : Fin n, pair.2 j ∈ M))} = 0 :=
    measure_mono_null hsub (nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans
      (by rw [hP₁, hP₂, add_zero])))
  rw [hzero, ENNReal.toReal_zero]

private lemma measureReal_pi_prod_ge_of_cond {α : Type*} [MeasurableSpace α]
    {μ₁ μ₂ : Measure α} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {n : ℕ}
    {M : Set α} (hM : MeasurableSet M) (h₁ : μ₁ Mᶜ = 0) (h₂ : μ₂ Mᶜ = 0)
    {A_orig : Set ((Fin n → α) × (Fin n → α))} {r : ℝ}
    (hcond : r ≤ ((Measure.pi fun _ : Fin n ↦ μ₁).prod (Measure.pi fun _ : Fin n ↦ μ₂)).real
      {pair | ((∀ i : Fin n, pair.1 i ∈ M) ∧ (∀ j : Fin n, pair.2 j ∈ M)) → pair ∈ A_orig}) :
    r ≤ ((Measure.pi fun _ : Fin n ↦ μ₁).prod (Measure.pi fun _ : Fin n ↦ μ₂)).real A_orig := by
  let B_bad : Set ((Fin n → α) × (Fin n → α)) :=
    {pair | ¬ ((∀ i : Fin n, pair.1 i ∈ M) ∧ (∀ j : Fin n, pair.2 j ∈ M))}
  let A_cond : Set ((Fin n → α) × (Fin n → α)) :=
    {pair | ((∀ i : Fin n, pair.1 i ∈ M) ∧ (∀ j : Fin n, pair.2 j ∈ M)) → pair ∈ A_orig}
  have hsub_union : A_cond ⊆ A_orig ∪ B_bad := by
    intro pair hp
    by_cases hmem : (∀ i : Fin n, pair.1 i ∈ M) ∧ (∀ j : Fin n, pair.2 j ∈ M)
    · exact Or.inl (hp hmem)
    · exact Or.inr hmem
  have hB_zero := measureReal_pi_prod_not_forall_mem_eq_zero (μ₁ := μ₁) (μ₂ := μ₂) (n := n)
    hM h₁ h₂
  have hreal_le :=
    (measureReal_mono (μ := (Measure.pi fun _ : Fin n ↦ μ₁).prod (Measure.pi fun _ : Fin n ↦ μ₂))
      hsub_union).trans (measureReal_union_le A_orig B_bad)
  rw [hB_zero, add_zero] at hreal_le
  exact hcond.trans hreal_le

private lemma exists_countable_neg_cost_excess {p d m n : ℕ}
    {S C : Set (Vec d)} {wStar : Vec d → Set (Vec m) → Vec d} {U : Vec p → Set (Vec m)}
    (D : Measure (CtxCost p d)) [IsProbabilityMeasure D] {F : Set (Vec p → Vec d)}
    {M : Set (CtxCost p d)} (hM_meas : MeasurableSet M) (hM_null : D Mᶜ = 0)
    (hn : 0 < n) (hΩ : 0 ≤ omegaBound S C)
    (hsep : HasCountablePointwiseDense (inducedCostClass wStar U F))
    (hmeas : ∀ f ∈ F, Measurable (inducedCostFn wStar U f))
    (hbdd : ∀ f ∈ F, ∀ z ∈ M, inducedCostFn wStar U f z ∈ Icc 0 (omegaBound S C)) :
    ∃ 𝒢₀ : Set (CtxCost p d → ℝ),
      (∀ s₁ : Fin n → CtxCost p d, (∀ i : Fin n, s₁ i ∈ M) → ∀ f ∈ F,
        populationCostRisk wStar U D f - empiricalCostRisk wStar U s₁ f ≤
          empiricalSupExcess D 𝒢₀ s₁) ∧
      (∫ y, empiricalSupExcess D 𝒢₀ y ∂Measure.pi (fun _ : Fin n ↦ D) ≤
        2 * costRademacherComplexity wStar U n D F) ∧
      0 ≤ costRademacherComplexity wStar U n D F ∧
      (∀ s₁ : Fin n → CtxCost p d, |empiricalSupExcess D 𝒢₀ s₁| ≤ omegaBound S C) ∧
      HasSubgaussianMGF (fun s₁ : Fin n → CtxCost p d ↦ empiricalSupExcess D 𝒢₀ s₁ -
          ∫ y, empiricalSupExcess D 𝒢₀ y ∂Measure.pi (fun _ : Fin n ↦ D))
        ((omegaBound S C).toNNReal ^ 2 / (4 * (n : ℝ≥0))) (Measure.pi fun _ : Fin n ↦ D) := by
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let Ω := omegaBound S C
  let clamp : (CtxCost p d → ℝ) → CtxCost p d → ℝ := fun g z ↦ if z ∈ M then g z else 0
  let ℱ₀ : Set (CtxCost p d → ℝ) := inducedCostClass wStar U F
  let ℱ : Set (CtxCost p d → ℝ) := clamp '' ℱ₀
  let 𝒢 : Set (CtxCost p d → ℝ) := (-·) '' ℱ
  have hsep_clamp : HasCountablePointwiseDense ℱ := by
    obtain ⟨𝒞₀, hsub, hcnt, hlim⟩ := hsep
    refine ⟨clamp '' 𝒞₀, image_mono hsub, hcnt.image _, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨u, hu, htu⟩ := hlim g hg
    refine ⟨fun k ↦ clamp (u k), fun k ↦ mem_image_of_mem _ (hu k), fun z ↦ ?_⟩
    by_cases hz : z ∈ M
    · simpa only [clamp, hz, ↓reduceIte] using htu z
    · simpa only [clamp, hz, ↓reduceIte] using tendsto_const_nhds
  have hg_meas : ∀ g ∈ 𝒢, Measurable g := by
    rintro _ ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, rfl⟩
    exact ((hmeas f hf).ite hM_meas measurable_const).neg
  have hg_Icc : ∀ g ∈ 𝒢, ∀ z, g z ∈ Icc (-Ω) 0 := by
    rintro _ ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, rfl⟩ z
    dsimp only [clamp]; rw [Pi.neg_apply]
    split_ifs with hz
    · exact ⟨neg_le_neg (hbdd f hf z hz).2, neg_nonpos.mpr (hbdd f hf z hz).1⟩
    · rw [neg_zero]; exact ⟨neg_nonpos.mpr hΩ, le_rfl⟩
  have hg_abs : ∀ g ∈ 𝒢, ∀ z, |g z| ≤ Ω := fun g hg z ↦
    abs_le.mpr ⟨(hg_Icc g hg z).1, (hg_Icc g hg z).2.trans hΩ⟩
  have hg_osc : ∀ g ∈ 𝒢, ∀ z₁ z₂ : CtxCost p d, |g z₁ - g z₂| ≤ Ω := fun g hg z₁ z₂ ↦
    abs_le.mpr ⟨by linarith [(hg_Icc g hg z₁).1, (hg_Icc g hg z₂).2],
      by linarith [(hg_Icc g hg z₁).2, (hg_Icc g hg z₂).1]⟩
  have hg_int : ∀ g ∈ 𝒢, Integrable g D := fun g hg ↦
    Integrable.of_bound (hg_meas g hg).aestronglyMeasurable Ω
      (ae_of_all D fun z ↦ (Real.norm_eq_abs _).trans_le (hg_abs g hg z))
  obtain ⟨𝒢₀, hsub, hcnt, hlim⟩ := hsep_clamp.neg
  have hm₀ : ∀ g ∈ 𝒢₀, Measurable g := fun g hg ↦ hg_meas g (hsub hg)
  have hint₀ : ∀ g ∈ 𝒢₀, Integrable g D := fun g hg ↦ hg_int g (hsub hg)
  have habs₀ : ∀ g ∈ 𝒢₀, ∀ z, |g z| ≤ Ω := fun g hg ↦ hg_abs g (hsub hg)
  have hosc₀ : ∀ g ∈ 𝒢₀, ∀ z₁ z₂ : CtxCost p d, |g z₁ - g z₂| ≤ Ω := fun g hg ↦ hg_osc g (hsub hg)
  have heq_exc := empiricalSupExcess_eq_of_pointwiseDense (κ := Fin n) D hsub hg_meas hg_abs hlim
  have heq_rad₀ := populationRademacherComplexity_eq_of_pointwiseDense D (Fin n) hsub hg_abs hlim
  have hD_ae : ∀ᵐ z ∂D, z ∈ M := ae_iff.mpr hM_null
  have hPn_ae : ∀ᵐ s₁ ∂(Measure.pi fun _ : Fin n ↦ D), ∀ i : Fin n, s₁ i ∈ M := by
    rw [ae_all_iff]; intro i
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((measurePreserving_eval (fun _ : Fin n ↦ D) i).map_eq.symm ▸ hD_ae)
  have hrad_eq : populationRademacherComplexity (Fin n) D 𝒢₀ =
      costRademacherComplexity wStar U n D F := by
    rw [← heq_rad₀, costRademacherComplexity_def, populationRademacherComplexity_def,
      populationRademacherComplexity_def]
    refine integral_congr_ae ?_
    filter_upwards [hPn_ae] with s₁ hs₁
    rw [empiricalRademacherComplexity_neg ℱ s₁]
    rw [empiricalRademacherComplexity_eq_expect, empiricalRademacherComplexity_eq_expect]
    congr 1; ext ε; congr 1; ext r; constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      refine ⟨g, hg, ?_⟩
      refine congrArg ((Fintype.card (Fin n) : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      simp only [clamp, hs₁ i, ↓reduceIte]
    · rintro ⟨g, hg, rfl⟩
      refine ⟨clamp g, ⟨g, hg, rfl⟩, ?_⟩
      refine congrArg ((Fintype.card (Fin n) : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      simp only [clamp, hs₁ i, ↓reduceIte]
  refine ⟨𝒢₀, fun s₁ hs₁ f hf ↦ ?_,
    hrad_eq ▸ integral_empiricalSupExcess_le_two_mul_of_bdd (κ := Fin n) D hcnt hm₀ hΩ habs₀, ?_,
    fun s₁ ↦ abs_empiricalSupExcess_le_of_osc D hint₀ hΩ hosc₀ s₁, ?_⟩
  · rw [← heq_exc s₁]
    have hmem : -clamp (inducedCostFn wStar U f) ∈ 𝒢 :=
      ⟨clamp (inducedCostFn wStar U f), ⟨inducedCostFn wStar U f, ⟨f, hf, rfl⟩, rfl⟩, rfl⟩
    have hle := le_empiricalSupExcess (bddAbove_empiricalSupExcess_of_osc D hg_int hg_osc s₁) hmem
    have hemp_eq : empiricalExpectation s₁ (-clamp (inducedCostFn wStar U f)) =
        -empiricalCostRisk wStar U s₁ f := by
      rw [empiricalCostRisk_def, empiricalExpectation_def, empiricalExpectation_def, ← mul_neg]
      refine congrArg ((Fintype.card (Fin n) : ℝ)⁻¹ * ·) ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change -(clamp (inducedCostFn wStar U f) (s₁ i)) = -(inducedCostFn wStar U f (s₁ i))
      simp only [clamp, hs₁ i, ↓reduceIte]
    have hint_eq : ∫ z, (-clamp (inducedCostFn wStar U f)) z ∂D =
        -populationCostRisk wStar U D f := by
      rw [populationCostRisk_def, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hD_ae] with z hz
      change -(clamp (inducedCostFn wStar U f) z) = -(inducedCostFn wStar U f z)
      simp only [clamp, hz, ↓reduceIte]
    rw [hemp_eq, hint_eq] at hle
    linarith
  · rw [← hrad_eq, populationRademacherComplexity_def]
    exact integral_nonneg fun s₁ ↦ empiricalRademacherComplexity_nonneg
      ⟨Ω, fun g hg i ↦ habs₀ g hg (s₁ i)⟩
  · simpa only [Fintype.card_fin] using
      hasSubgaussianMGF_empiricalSupExcess_of_osc (κ := Fin n) D hcnt hm₀ hint₀ hΩ hosc₀

private lemma hasSubgaussianMGF_add_prod {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SigmaFinite μ₁] [SigmaFinite μ₂] {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} {cX cY : ℝ≥0}
    (hX : HasSubgaussianMGF X cX μ₁) (hY : HasSubgaussianMGF Y cY μ₂) :
    HasSubgaussianMGF (fun p : Ω₁ × Ω₂ ↦ X p.1 + Y p.2) (cX + cY) (μ₁.prod μ₂) where
  integrable_exp_mul t := by
    simp_rw [mul_add, Real.exp_add]
    exact (hX.integrable_exp_mul t).mul_prod (hY.integrable_exp_mul t)
  mgf_le t := by
    change ∫ p : Ω₁ × Ω₂, Real.exp (t * (X p.1 + Y p.2)) ∂(μ₁.prod μ₂) ≤ _
    simp_rw [mul_add, Real.exp_add]
    rw [integral_prod_mul (fun x : Ω₁ ↦ Real.exp (t * X x)) (fun y : Ω₂ ↦ Real.exp (t * Y y))]
    calc (∫ x, Real.exp (t * X x) ∂μ₁) * (∫ y, Real.exp (t * Y y) ∂μ₂)
        ≤ Real.exp (cX * t ^ 2 / 2) * Real.exp (cY * t ^ 2 / 2) :=
          mul_le_mul (hX.mgf_le t) (hY.mgf_le t)
            (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (↑(cX + cY) * t ^ 2 / 2) := by
          rw [← Real.exp_add, NNReal.coe_add]; congr 1; ring

private lemma hasSubgaussianMGF_sub_prod {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SigmaFinite μ₁] [SigmaFinite μ₂] {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} {cX cY : ℝ≥0}
    (hX : HasSubgaussianMGF X cX μ₁) (hY : HasSubgaussianMGF Y cY μ₂) :
    HasSubgaussianMGF (fun p : Ω₁ × Ω₂ ↦ X p.1 - Y p.2) (cX + cY) (μ₁.prod μ₂) :=
  hasSubgaussianMGF_add_prod hX hY.neg

private lemma hasSubgaussianMGF_comp_fst {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} (μ₂ : Measure Ω₂)
    [SigmaFinite μ₁] [IsProbabilityMeasure μ₂] {X : Ω₁ → ℝ} {cX : ℝ≥0}
    (hX : HasSubgaussianMGF X cX μ₁) :
    HasSubgaussianMGF (fun p : Ω₁ × Ω₂ ↦ X p.1) cX (μ₁.prod μ₂) := by
  simpa only [add_zero] using hasSubgaussianMGF_add_prod hX (HasSubgaussianMGF.fun_zero (μ := μ₂))

private lemma hasSubgaussianMGF_empiricalExpectation_sub_of_abs_le {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {g : α → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : 0 ≤ M) (hg_bdd : ∀ z, |g z| ≤ M) :
    HasSubgaussianMGF (fun s : Fin n → α ↦ empiricalExpectation s g - ∫ z, g z ∂P)
      (M.toNNReal ^ 2 / (n : ℝ≥0)) (Measure.pi fun _ : Fin n ↦ P) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hg_int : Integrable g P := Integrable.of_bound hg_meas.aestronglyMeasurable M
    (ae_of_all P fun z ↦ (Real.norm_eq_abs _).trans_le (hg_bdd z))
  have hsub := hasSubgaussianMGF_empiricalSupExcess_of_bdd (κ := Fin n) P
    (countable_singleton g) (fun f hf ↦ (mem_singleton_iff.mp hf) ▸ hg_meas) hM
    (fun f hf z ↦ (mem_singleton_iff.mp hf) ▸ hg_bdd z)
  rw [Fintype.card_fin] at hsub
  refine hsub.congr (ae_of_all _ fun s ↦ ?_)
  dsimp only; simp_rw [empiricalSupExcess_singleton]
  have hint_zero : ∫ y : Fin n → α, (empiricalExpectation y g - ∫ z, g z ∂P)
      ∂Measure.pi (fun _ : Fin n ↦ P) = 0 := by
    have hemp_int : Integrable (fun y : Fin n → α ↦ empiricalExpectation y g)
        (Measure.pi fun _ : Fin n ↦ P) :=
      integrable_empiricalExpectation (fun i ↦ measurable_pi_apply i)
        (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq) hg_int
    rw [integral_sub hemp_int (integrable_const _), integral_empiricalExpectation_pi hg_int,
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  rw [hint_zero, sub_zero]

private lemma measureReal_abs_ge_le_two_mul_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {W : Ω → ℝ} {v : ℝ≥0} (hW : HasSubgaussianMGF W v μ) {t : ℝ}
    (ht : 0 ≤ t) : μ.real {ω | t ≤ |W ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
  have hsub : {ω | t ≤ |W ω|} ⊆ {ω | t ≤ W ω} ∪ {ω | t ≤ (-W) ω} := fun ω hω ↦ by
    rcases le_abs.mp (show t ≤ |W ω| from hω) with h | h
    · exact Or.inl h
    · exact Or.inr h
  calc μ.real {ω | t ≤ |W ω|} ≤ μ.real ({ω | t ≤ W ω} ∪ {ω | t ≤ (-W) ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | t ≤ W ω} + μ.real {ω | t ≤ (-W) ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / (2 * (v : ℝ))) + Real.exp (-t ^ 2 / (2 * (v : ℝ))) :=
        add_le_add (hW.measure_ge_le ht) (hW.neg.measure_ge_le ht)
    _ = 2 * Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by ring

private lemma var_proxy_reweighted_coe {n : ℕ} {Ω B : ℝ} (hΩ : 0 ≤ Ω) (hB : 0 ≤ B) :
    (((Ω.toNNReal ^ 2 / (n : ℝ≥0) + (B * Ω).toNNReal ^ 2 / (n : ℝ≥0)) : ℝ≥0) : ℝ) =
      (B ^ 2 + 1) * Ω ^ 2 / (n : ℝ) := by
  push_cast; rw [Real.coe_toNNReal _ hΩ, Real.coe_toNNReal _ (mul_nonneg hB hΩ)]; ring

private lemma exp_neg_reweighted_tail_eq {n : ℕ} (hn : 0 < n) {δ Ω B : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hΩ : 0 < Ω) (hB : 0 ≤ B) :
    Real.exp (-(√(2 * Real.log (2 / δ)) * Ω * √((B ^ 2 + 1) / (n : ℝ))) ^ 2 /
      (2 * (((Ω.toNNReal ^ 2 / (n : ℝ≥0) + (B * Ω).toNNReal ^ 2 / (n : ℝ≥0)) : ℝ≥0) : ℝ))) =
      δ / 2 := by
  rw [var_proxy_reweighted_coe hΩ.le hB]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hΩ_ne : Ω ≠ 0 := hΩ.ne'
  have hB1_ne : B ^ 2 + 1 ≠ 0 := by positivity
  have hlog2_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have harg : -(√(2 * Real.log (2 / δ)) * Ω * √((B ^ 2 + 1) / (n : ℝ))) ^ 2 /
      (2 * ((B ^ 2 + 1) * Ω ^ 2 / (n : ℝ))) = -Real.log (2 / δ) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (div_nonneg (by positivity) hn_pos.le)]
    field_simp
  rw [harg, Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ), inv_div]

private lemma hasSubgaussianMGF_empirical_sub_reweighted {p d m n : ℕ}
    {S C : Set (Vec d)} {wStar : Vec d → Set (Vec m) → Vec d} {U : Vec p → Set (Vec m)}
    (D Dtilde : Measure (CtxCost p d)) [IsProbabilityMeasure D] [IsProbabilityMeasure Dtilde]
    {β : Vec p → ℝ} {B : ℝ} {f : Vec p → Vec d}
    {M : Set (CtxCost p d)} (hM_meas : MeasurableSet M) (hM_D : D Mᶜ = 0)
    (hM_Dtilde : Dtilde Mᶜ = 0) (hn : 0 < n) (hΩ : 0 ≤ omegaBound S C) (hB : 0 ≤ B)
    (hβ_meas : Measurable β) (hβ_bdd : ∀ x, β x ∈ Icc 0 B)
    (hf_meas : Measurable (inducedCostFn wStar U f))
    (hf_bdd : ∀ z ∈ M, |inducedCostFn wStar U f z| ≤ omegaBound S C)
    (hunbiased : ∫ z, β z.1 * inducedCostFn wStar U f z ∂Dtilde = populationCostRisk wStar U D f) :
    HasSubgaussianMGF (fun pair : SamplePair n p d ↦
        empiricalCostRisk wStar U pair.1 f - reweightedEmpiricalCostRisk wStar U β pair.2 f)
      ((omegaBound S C).toNNReal ^ 2 / (n : ℝ≥0) + (B * omegaBound S C).toNNReal ^ 2 / (n : ℝ≥0))
      ((Measure.pi fun _ : Fin n ↦ D).prod (Measure.pi fun _ : Fin n ↦ Dtilde)) := by
  classical
  let g : CtxCost p d → ℝ := fun z ↦ if z ∈ M then inducedCostFn wStar U f z else 0
  have hg_meas : Measurable g := hf_meas.ite hM_meas measurable_const
  have hg_bdd : ∀ z, |g z| ≤ omegaBound S C := fun z ↦ by
    dsimp only [g]; split_ifs with hz
    · exact hf_bdd z hz
    · rw [abs_zero]; exact hΩ
  have hD_ae : ∀ᵐ z ∂D, z ∈ M := ae_iff.mpr hM_D
  have hDt_ae : ∀ᵐ z ∂Dtilde, z ∈ M := ae_iff.mpr hM_Dtilde
  have hint_D : ∫ z, g z ∂D = populationCostRisk wStar U D f := by
    rw [populationCostRisk_def]
    refine integral_congr_ae ?_
    filter_upwards [hD_ae] with z hz
    simp only [g, hz, ↓reduceIte]
  have hint_Dt : ∫ z, β z.1 * g z ∂Dtilde = populationCostRisk wStar U D f := by
    rw [← hunbiased]
    refine integral_congr_ae ?_
    filter_upwards [hDt_ae] with z hz
    simp only [g, hz, ↓reduceIte]
  have hsub₁ : HasSubgaussianMGF (fun s₁ : Fin n → CtxCost p d ↦
        empiricalExpectation s₁ g - populationCostRisk wStar U D f)
      ((omegaBound S C).toNNReal ^ 2 / (n : ℝ≥0)) (Measure.pi fun _ : Fin n ↦ D) := by
    rw [← hint_D]
    exact hasSubgaussianMGF_empiricalExpectation_sub_of_abs_le D hn hg_meas hΩ hg_bdd
  have hsub₂ : HasSubgaussianMGF (fun s₂ : Fin n → CtxCost p d ↦
        empiricalExpectation s₂ (fun z ↦ β z.1 * g z) - populationCostRisk wStar U D f)
      ((B * omegaBound S C).toNNReal ^ 2 / (n : ℝ≥0)) (Measure.pi fun _ : Fin n ↦ Dtilde) := by
    rw [← hint_Dt]
    refine hasSubgaussianMGF_empiricalExpectation_sub_of_abs_le Dtilde hn
      (g := fun z ↦ β z.1 * g z)
      ((hβ_meas.comp measurable_fst).mul hg_meas) (mul_nonneg hB hΩ) fun z ↦ ?_
    rw [abs_mul, abs_of_nonneg (hβ_bdd z.1).1]
    exact mul_le_mul (hβ_bdd z.1).2 (hg_bdd z) (abs_nonneg _) hB
  have hPn₁_ae : ∀ᵐ s₁ ∂(Measure.pi fun _ : Fin n ↦ D), ∀ i : Fin n, s₁ i ∈ M := by
    rw [ae_all_iff]; intro i
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((measurePreserving_eval (fun _ : Fin n ↦ D) i).map_eq.symm ▸ hD_ae)
  have hPn₂_ae : ∀ᵐ s₂ ∂(Measure.pi fun _ : Fin n ↦ Dtilde), ∀ j : Fin n, s₂ j ∈ M := by
    rw [ae_all_iff]; intro j
    exact ae_of_ae_map (measurable_pi_apply j).aemeasurable
      ((measurePreserving_eval (fun _ : Fin n ↦ Dtilde) j).map_eq.symm ▸ hDt_ae)
  have hprod_ae : ∀ᵐ pair : SamplePair n p d
      ∂((Measure.pi fun _ : Fin n ↦ D).prod (Measure.pi fun _ : Fin n ↦ Dtilde)),
      (∀ i : Fin n, pair.1 i ∈ M) ∧ (∀ j : Fin n, pair.2 j ∈ M) :=
    (ae_iff.mpr (by
      have hz := measureReal_pi_prod_not_forall_mem_eq_zero (μ₁ := D) (μ₂ := Dtilde)
        (n := n) hM_meas hM_D hM_Dtilde
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hz
      rcases hz with h0 | htop
      · exact h0
      · exact absurd htop (measure_ne_top _ _)))
  refine (hasSubgaussianMGF_sub_prod hsub₁ hsub₂).congr ?_
  filter_upwards [hprod_ae] with pair ⟨hp₁, hp₂⟩
  have he1 : empiricalExpectation pair.1 g = empiricalCostRisk wStar U pair.1 f := by
    rw [empiricalCostRisk_def, empiricalExpectation_def, empiricalExpectation_def]
    refine congrArg ((Fintype.card (Fin n) : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp only [g, hp₁ i, ↓reduceIte]
  have he2 : empiricalExpectation pair.2 (fun z ↦ β z.1 * g z) =
      reweightedEmpiricalCostRisk wStar U β pair.2 f := by
    rw [reweightedEmpiricalCostRisk_def, empiricalExpectation_def, empiricalExpectation_def]
    refine congrArg ((Fintype.card (Fin n) : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp only [g, hp₂ j, ↓reduceIte]
  rw [he1, he2]; ring

private lemma hasCountablePointwiseDense_mul_left {p d : ℕ} (β : Vec p → ℝ)
    {𝒢 : Set (CtxCost p d → ℝ)} (hsep : HasCountablePointwiseDense 𝒢) :
    HasCountablePointwiseDense ((fun g z ↦ β z.1 * g z) '' 𝒢) := by
  obtain ⟨𝒢₀, hsub, hcnt, hlim⟩ := hsep
  refine ⟨(fun g z ↦ β z.1 * g z) '' 𝒢₀, image_mono hsub, hcnt.image _, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨u, hu, htu⟩ := hlim g hg
  exact ⟨fun k z ↦ β z.1 * u k z, fun k ↦ mem_image_of_mem _ (hu k),
    fun z ↦ tendsto_const_nhds.mul (htu z)⟩

private lemma exists_countable_discrepancy {p d n : ℕ}
    (P : Measure (CtxCost p d)) [IsProbabilityMeasure P] {𝒢 : Set (CtxCost p d → ℝ)} {M : ℝ}
    (hn : 0 < n) (hM : 0 ≤ M) (hsep : HasCountablePointwiseDense 𝒢)
    (hm : ∀ g ∈ 𝒢, Measurable g) (hbd : ∀ g ∈ 𝒢, ∀ z, |g z| ≤ M) :
    ∃ 𝒢₀ : Set (CtxCost p d → ℝ), (∀ (s : Fin n → CtxCost p d), ∀ g ∈ 𝒢,
        |empiricalExpectation s g - ∫ z, g z ∂P| ≤ empiricalSupDiscrepancy P 𝒢₀ s) ∧
      (∫ y, empiricalSupDiscrepancy P 𝒢₀ y ∂Measure.pi (fun _ : Fin n ↦ P) ≤
        2 * absPopulationRademacherComplexity (Fin n) P 𝒢) ∧
      0 ≤ absPopulationRademacherComplexity (Fin n) P 𝒢 ∧
      (∀ s : Fin n → CtxCost p d, empiricalSupDiscrepancy P 𝒢₀ s ≤ 2 * M) ∧
      HasSubgaussianMGF (fun s : Fin n → CtxCost p d ↦ empiricalSupDiscrepancy P 𝒢₀ s -
          ∫ y, empiricalSupDiscrepancy P 𝒢₀ y ∂Measure.pi (fun _ : Fin n ↦ P))
        (M.toNNReal ^ 2 / (n : ℝ≥0)) (Measure.pi fun _ : Fin n ↦ P) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hosc : ∀ g ∈ 𝒢, ∀ z₁ z₂ : CtxCost p d, |g z₁ - g z₂| ≤ 2 * M := fun g hg z₁ z₂ ↦ by
    linarith [abs_sub (g z₁) (g z₂), hbd g hg z₁, hbd g hg z₂]
  have hint : ∀ g ∈ 𝒢, Integrable g P := fun g hg ↦
    Integrable.of_bound (hm g hg).aestronglyMeasurable M
      (ae_of_all P fun z ↦ (Real.norm_eq_abs _).trans_le (hbd g hg z))
  obtain ⟨𝒢₀, hsub, hcnt, hlim⟩ := hsep
  have hm₀ : ∀ g ∈ 𝒢₀, Measurable g := fun g hg ↦ hm g (hsub hg)
  have hbd₀ : ∀ g ∈ 𝒢₀, ∀ z, |g z| ≤ M := fun g hg ↦ hbd g (hsub hg)
  have hosc₀ : ∀ g ∈ 𝒢₀, ∀ z₁ z₂ : CtxCost p d, |g z₁ - g z₂| ≤ 2 * M := fun g hg ↦ hosc g (hsub hg)
  have hint₀ : ∀ g ∈ 𝒢₀, Integrable g P := fun g hg ↦ hint g (hsub hg)
  have heq_disc := empiricalSupDiscrepancy_eq_of_pointwiseDense (κ := Fin n) P hsub hm hbd hlim
  have heq_rad := absPopulationRademacherComplexity_eq_of_pointwiseDense P (Fin n) hsub hbd hlim
  refine ⟨𝒢₀, fun s g hg ↦ by
      rw [← heq_disc s]
      exact abs_sub_le_empiricalSupDiscrepancy
        (bddAbove_empiricalSupDiscrepancy_of_osc P hint hosc s) hg,
    heq_rad ▸ integral_empiricalSupDiscrepancy_le_two_mul_of_bdd (κ := Fin n) P hcnt hm₀ hM hbd₀,
    integral_nonneg fun _ ↦ absEmpiricalRademacherComplexity_nonneg _ _,
    fun s ↦ empiricalSupDiscrepancy_le_of_osc P hint₀ (by positivity) hosc₀ s,
    by simpa only [Fintype.card_fin] using
        hasSubgaussianMGF_empiricalSupDiscrepancy_of_bdd (κ := Fin n) P hcnt hm₀ hM hbd₀⟩

private lemma exists_countable_reweighted_discrepancy {p d m n : ℕ}
    {S C : Set (Vec d)} {wStar : Vec d → Set (Vec m) → Vec d} {U : Vec p → Set (Vec m)}
    (D Dtilde : Measure (CtxCost p d)) [IsProbabilityMeasure D] [IsProbabilityMeasure Dtilde]
    {β : Vec p → ℝ} {B : ℝ} {F : Set (Vec p → Vec d)}
    {M : Set (CtxCost p d)} (hM_meas : MeasurableSet M) (hM_D : D Mᶜ = 0)
    (hM_Dtilde : Dtilde Mᶜ = 0)
    (hn : 0 < n) (hΩ : 0 ≤ omegaBound S C) (hB : 0 ≤ B)
    (hβ_meas : Measurable β) (hβ_bdd : ∀ x, β x ∈ Icc 0 B)
    (hsep : HasCountablePointwiseDense (inducedCostClass wStar U F))
    (hmeas : ∀ f ∈ F, Measurable (inducedCostFn wStar U f))
    (hbdd : ∀ f ∈ F, ∀ z ∈ M, |inducedCostFn wStar U f z| ≤ omegaBound S C) (hunbiased : ∀ f ∈ F,
      ∫ z, β z.1 * inducedCostFn wStar U f z ∂Dtilde = populationCostRisk wStar U D f) :
    ∃ 𝒢₁0 𝒢₂0 : Set (CtxCost p d → ℝ),
      (∀ (pair : SamplePair n p d), (∀ i : Fin n, pair.1 i ∈ M) → (∀ j : Fin n, pair.2 j ∈ M) →
        ∀ (f : _), f ∈ F →
          |empiricalCostRisk wStar U pair.1 f - reweightedEmpiricalCostRisk wStar U β pair.2 f| ≤
            empiricalSupDiscrepancy D 𝒢₁0 pair.1 + empiricalSupDiscrepancy Dtilde 𝒢₂0 pair.2) ∧
      (∫ y, empiricalSupDiscrepancy D 𝒢₁0 y ∂Measure.pi (fun _ : Fin n ↦ D) ≤
        2 * absPopulationRademacherComplexity (Fin n) D (inducedCostClass wStar U F)) ∧
      (∫ y, empiricalSupDiscrepancy Dtilde 𝒢₂0 y ∂Measure.pi (fun _ : Fin n ↦ Dtilde) ≤
        2 * absPopulationRademacherComplexity (Fin n) Dtilde
          ((fun g z ↦ β z.1 * g z) '' inducedCostClass wStar U F)) ∧
      0 ≤ absPopulationRademacherComplexity (Fin n) D (inducedCostClass wStar U F) ∧
      0 ≤ absPopulationRademacherComplexity (Fin n) Dtilde
          ((fun g z ↦ β z.1 * g z) '' inducedCostClass wStar U F) ∧
      (∀ pair : SamplePair n p d,
        empiricalSupDiscrepancy D 𝒢₁0 pair.1 + empiricalSupDiscrepancy Dtilde 𝒢₂0 pair.2 ≤
          2 * omegaBound S C + 2 * (B * omegaBound S C)) ∧
      HasSubgaussianMGF (fun pair : SamplePair n p d ↦ (empiricalSupDiscrepancy D 𝒢₁0 pair.1 -
            ∫ y, empiricalSupDiscrepancy D 𝒢₁0 y ∂Measure.pi (fun _ : Fin n ↦ D)) +
          (empiricalSupDiscrepancy Dtilde 𝒢₂0 pair.2 -
            ∫ y, empiricalSupDiscrepancy Dtilde 𝒢₂0 y ∂Measure.pi (fun _ : Fin n ↦ Dtilde)))
        ((omegaBound S C).toNNReal ^ 2 / (n : ℝ≥0) + (B * omegaBound S C).toNNReal ^ 2 / (n : ℝ≥0))
        ((Measure.pi fun _ : Fin n ↦ D).prod (Measure.pi fun _ : Fin n ↦ Dtilde)) := by
  classical
  let Ω := omegaBound S C
  let clamp : (CtxCost p d → ℝ) → CtxCost p d → ℝ := fun g z ↦ if z ∈ M then g z else 0
  let ℱ₀ : Set (CtxCost p d → ℝ) := inducedCostClass wStar U F
  let 𝒢₁ : Set (CtxCost p d → ℝ) := clamp '' ℱ₀
  let 𝒢₂ : Set (CtxCost p d → ℝ) := (fun g z ↦ β z.1 * g z) '' 𝒢₁
  have hsep_clamp : HasCountablePointwiseDense 𝒢₁ := by
    obtain ⟨𝒞₀, hsub, hcnt, hlim⟩ := hsep
    refine ⟨clamp '' 𝒞₀, image_mono hsub, hcnt.image _, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨u, hu, htu⟩ := hlim g hg
    refine ⟨fun k ↦ clamp (u k), fun k ↦ mem_image_of_mem _ (hu k), fun z ↦ ?_⟩
    by_cases hz : z ∈ M
    · simpa only [clamp, hz, ↓reduceIte] using htu z
    · simpa only [clamp, hz, ↓reduceIte] using tendsto_const_nhds
  have hm₁ : ∀ g ∈ 𝒢₁, Measurable g := by
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact (hmeas f hf).ite hM_meas measurable_const
  have hbd₁ : ∀ g ∈ 𝒢₁, ∀ z, |g z| ≤ Ω := by
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩ z
    dsimp only [clamp]; split_ifs with hz
    · exact hbdd f hf z hz
    · rw [abs_zero]; exact hΩ
  have hm₂ : ∀ h ∈ 𝒢₂, Measurable h := by
    rintro _ ⟨g, hg, rfl⟩; exact (hβ_meas.comp measurable_fst).mul (hm₁ g hg)
  have hbd₂ : ∀ h ∈ 𝒢₂, ∀ z, |h z| ≤ B * Ω := by
    rintro _ ⟨g, hg, rfl⟩ z; dsimp only; rw [abs_mul, abs_of_nonneg (hβ_bdd z.1).1]
    exact mul_le_mul (hβ_bdd z.1).2 (hbd₁ g hg z) (abs_nonneg _) hB
  obtain ⟨𝒢₁0, hpt₁, hsym₁, hrad₁_nn, hbdd₁, hsubG₁⟩ :=
    exists_countable_discrepancy D hn hΩ hsep_clamp hm₁ hbd₁
  obtain ⟨𝒢₂0, hpt₂, hsym₂, hrad₂_nn, hbdd₂, hsubG₂⟩ :=
    exists_countable_discrepancy Dtilde hn (mul_nonneg hB hΩ)
      (hasCountablePointwiseDense_mul_left β hsep_clamp) hm₂ hbd₂
  have hD_ae : ∀ᵐ z ∂D, z ∈ M := ae_iff.mpr hM_D
  have hDt_ae : ∀ᵐ z ∂Dtilde, z ∈ M := ae_iff.mpr hM_Dtilde
  have hPn₁_ae : ∀ᵐ s₁ ∂(Measure.pi fun _ : Fin n ↦ D), ∀ i : Fin n, s₁ i ∈ M := by
    rw [ae_all_iff]; intro i
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((measurePreserving_eval (fun _ : Fin n ↦ D) i).map_eq.symm ▸ hD_ae)
  have hPn₂_ae : ∀ᵐ s₂ ∂(Measure.pi fun _ : Fin n ↦ Dtilde), ∀ j : Fin n, s₂ j ∈ M := by
    rw [ae_all_iff]; intro j
    exact ae_of_ae_map (measurable_pi_apply j).aemeasurable
      ((measurePreserving_eval (fun _ : Fin n ↦ Dtilde) j).map_eq.symm ▸ hDt_ae)
  have hrad₁_eq : absPopulationRademacherComplexity (Fin n) D 𝒢₁ =
      absPopulationRademacherComplexity (Fin n) D ℱ₀ := by
    rw [absPopulationRademacherComplexity_def, absPopulationRademacherComplexity_def]
    refine integral_congr_ae ?_
    filter_upwards [hPn₁_ae] with s₁ hs₁
    rw [absEmpiricalRademacherComplexity_def, absEmpiricalRademacherComplexity_def]
    congr 1; ext ε; congr 1; ext r; constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      refine ⟨g, hg, ?_⟩
      refine congrArg (fun S : ℝ ↦ |(Fintype.card (Fin n) : ℝ)⁻¹ * S|)
        (Finset.sum_congr rfl fun i _ ↦ ?_)
      simp only [clamp, hs₁ i, ↓reduceIte]
    · rintro ⟨g, hg, rfl⟩
      refine ⟨clamp g, ⟨g, hg, rfl⟩, ?_⟩
      refine congrArg (fun S : ℝ ↦ |(Fintype.card (Fin n) : ℝ)⁻¹ * S|)
        (Finset.sum_congr rfl fun i _ ↦ ?_)
      simp only [clamp, hs₁ i, ↓reduceIte]
  have hrad₂_eq : absPopulationRademacherComplexity (Fin n) Dtilde 𝒢₂ =
      absPopulationRademacherComplexity (Fin n) Dtilde ((fun g z ↦ β z.1 * g z) '' ℱ₀) := by
    rw [absPopulationRademacherComplexity_def, absPopulationRademacherComplexity_def]
    refine integral_congr_ae ?_
    filter_upwards [hPn₂_ae] with s₂ hs₂
    rw [absEmpiricalRademacherComplexity_def, absEmpiricalRademacherComplexity_def]
    congr 1; ext ε; congr 1; ext r; constructor
    · rintro ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
      refine ⟨fun z ↦ β z.1 * g z, ⟨g, hg, rfl⟩, ?_⟩
      refine congrArg (fun S : ℝ ↦ |(Fintype.card (Fin n) : ℝ)⁻¹ * S|)
        (Finset.sum_congr rfl fun j _ ↦ ?_)
      simp only [clamp, hs₂ j, ↓reduceIte]
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      refine ⟨fun z ↦ β z.1 * clamp g z, ⟨clamp g, ⟨g, hg, rfl⟩, rfl⟩, ?_⟩
      refine congrArg (fun S : ℝ ↦ |(Fintype.card (Fin n) : ℝ)⁻¹ * S|)
        (Finset.sum_congr rfl fun j _ ↦ ?_)
      simp only [clamp, hs₂ j, ↓reduceIte]
  refine ⟨𝒢₁0, 𝒢₂0, fun pair hp₁ hp₂ f hf ↦ ?_, hrad₁_eq ▸ hsym₁, hrad₂_eq ▸ hsym₂,
    hrad₁_eq ▸ hrad₁_nn, hrad₂_eq ▸ hrad₂_nn,
    fun pair ↦ add_le_add (hbdd₁ pair.1) (hbdd₂ pair.2), hasSubgaussianMGF_add_prod hsubG₁ hsubG₂⟩
  have h1 := hpt₁ pair.1 (clamp (inducedCostFn wStar U f))
    ⟨inducedCostFn wStar U f, ⟨f, hf, rfl⟩, rfl⟩
  have h2 := hpt₂ pair.2 (fun z ↦ β z.1 * clamp (inducedCostFn wStar U f) z)
    ⟨clamp (inducedCostFn wStar U f), ⟨inducedCostFn wStar U f, ⟨f, hf, rfl⟩, rfl⟩, rfl⟩
  have he1 : empiricalExpectation pair.1 (clamp (inducedCostFn wStar U f)) =
      empiricalCostRisk wStar U pair.1 f := by
    rw [empiricalCostRisk_def, empiricalExpectation_def, empiricalExpectation_def]
    refine congrArg ((Fintype.card (Fin n) : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp only [clamp, hp₁ i, ↓reduceIte]
  have hi1 : ∫ z, clamp (inducedCostFn wStar U f) z ∂D = populationCostRisk wStar U D f := by
    rw [populationCostRisk_def]; refine integral_congr_ae ?_
    filter_upwards [hD_ae] with z hz; simp only [clamp, hz, ↓reduceIte]
  have he2 : empiricalExpectation pair.2 (fun z ↦ β z.1 * clamp (inducedCostFn wStar U f) z) =
      reweightedEmpiricalCostRisk wStar U β pair.2 f := by
    rw [reweightedEmpiricalCostRisk_def, empiricalExpectation_def, empiricalExpectation_def]
    refine congrArg ((Fintype.card (Fin n) : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp only [clamp, hp₂ j, ↓reduceIte]
  have hi2 : ∫ z, β z.1 * clamp (inducedCostFn wStar U f) z ∂Dtilde =
      populationCostRisk wStar U D f := by
    rw [← hunbiased f hf]; refine integral_congr_ae ?_
    filter_upwards [hDt_ae] with z hz; simp only [clamp, hz, ↓reduceIte]
  rw [he1, hi1] at h1
  rw [he2, hi2] at h2
  have hsplit : empiricalCostRisk wStar U pair.1 f -
      reweightedEmpiricalCostRisk wStar U β pair.2 f =
      (empiricalCostRisk wStar U pair.1 f - populationCostRisk wStar U D f) -
        (reweightedEmpiricalCostRisk wStar U β pair.2 f - populationCostRisk wStar U D f) := by ring
  linarith [hsplit ▸ abs_sub (empiricalCostRisk wStar U pair.1 f - populationCostRisk wStar U D f)
    (reweightedEmpiricalCostRisk wStar U β pair.2 f - populationCostRisk wStar U D f)]

/-! ### 2. Empirical vs. Importance-Reweighted Risk Concentration Bounds and Counterexample -/

/-- Pointwise importance-reweighted empirical risk concentration bound (matching the right-hand
side of Huang et al. (2006) Lemma 4): if $\mathcal{D}$ and $\tilde{\mathcal{D}}$ are
supported on $X \times \mathcal{C}$ and $f$ is a fixed cost predictor whose induced cost function is
bounded by $\Omega_S(\mathcal{C})$ on $X \times \mathcal{C}$ and satisfies the covariate-shift
unbiasedness identity
$\mathbb{E}_{\tilde{\mathcal{D}}}[\beta(\mathbf{x})\,\mathrm{cost}(f(\mathbf{x}), \mathbf{c};
\mathcal{U}(\mathbf{x}))] = \mathcal{R}_{\mathcal{D}}(f)$ with $\beta(\mathbf{x}) \in [0, B]$,
then with probability at least $1 - \delta$ over independent $n$-samples from $\mathcal{D}$ and
$\tilde{\mathcal{D}}$,
$|\hat{\mathcal{R}}_{\mathcal{D}}^n(f) - \hat{\mathcal{R}}_{\beta\tilde{\mathcal{D}}}^n(f)| \le
(1 + \sqrt{2 \log(2/\delta)})\,\Omega_S(\mathcal{C})\sqrt{\frac{B^2 + 1}{n}}$. -/
theorem empirical_reweighted_diff_le_pointwise {p d m n : ℕ}
    {S C : Set (EuclideanSpace ℝ (Fin d))}
    {wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d)}
    {U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m))}
    {X : Set (EuclideanSpace ℝ (Fin p))}
    {D Dtilde : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] [IsProbabilityMeasure Dtilde]
    {β : EuclideanSpace ℝ (Fin p) → ℝ} {B : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)}
    (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hΩ : 0 ≤ omegaBound S C) (hB : 0 ≤ B)
    (hD_supp : D (X ×ˢ C)ᶜ = 0) (hDtilde_supp : Dtilde (X ×ˢ C)ᶜ = 0)
    (hβ_meas : Measurable β) (hβ_bdd : ∀ x, β x ∈ Icc 0 B)
    (hf_meas : Measurable (inducedCostFn wStar U f))
    (hf_bdd : ∀ z ∈ X ×ˢ C, |inducedCostFn wStar U f z| ≤ omegaBound S C)
    (hunbiased : ∫ z, β z.1 * inducedCostFn wStar U f z ∂Dtilde = populationCostRisk wStar U D f) :
    1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ D).prod (Measure.pi fun _ : Fin n ↦ Dtilde)).real
      {pair : (Fin n → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)) ×
          (Fin n → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)) |
        |empiricalCostRisk wStar U pair.1 f - reweightedEmpiricalCostRisk wStar U β pair.2 f| ≤
          (1 + √(2 * Real.log (2 / δ))) * omegaBound S C * √((B ^ 2 + 1) / (n : ℝ))} := by
  let Ω := omegaBound S C
  obtain ⟨M, hM_meas, hM_sub, hM_D, hM_Dt⟩ :=
    exists_measurable_subset_full_of_compl_null₂ hD_supp hDtilde_supp
  have hf_bdd_M : ∀ z ∈ M, |inducedCostFn wStar U f z| ≤ Ω := fun z hz ↦ hf_bdd z (hM_sub hz)
  let t₀ : ℝ := √(2 * Real.log (2 / δ)) * Ω * √((B ^ 2 + 1) / (n : ℝ))
  have hlog2_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  refine measureReal_pi_prod_ge_of_cond hM_meas hM_D hM_Dt ?_
  refine measureReal_ge_one_sub_of_omega hδ hΩ (t := t₀)
    (W := fun pair ↦ |empiricalCostRisk wStar U pair.1 f -
      reweightedEmpiricalCostRisk wStar U β pair.2 f|)
    (fun hΩ0 pair hp ↦ ?_) (fun _ hbad _ ↦ ?_) (fun hΩ_pos ↦ ?_)
  · change |empiricalCostRisk wStar U pair.1 f -
        reweightedEmpiricalCostRisk wStar U β pair.2 f| ≤ _
    have he0 : empiricalCostRisk wStar U pair.1 f = 0 := by
      rw [empiricalCostRisk_def, empiricalExpectation_def]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
      exact abs_nonpos_iff.mp ((hf_bdd_M _ (hp.1 i)).trans hΩ0.le)
    have hr0 : reweightedEmpiricalCostRisk wStar U β pair.2 f = 0 := by
      rw [reweightedEmpiricalCostRisk_def, empiricalExpectation_def]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
      rw [abs_nonpos_iff.mp ((hf_bdd_M _ (hp.2 j)).trans hΩ0.le), mul_zero]
    rw [he0, hr0, sub_self, abs_zero]; positivity
  · have h1 : 0 ≤ 1 * Ω * √((B ^ 2 + 1) / (n : ℝ)) := by positivity
    exact hbad.le.trans (by dsimp [t₀]; linarith)
  · have hsub_diff := hasSubgaussianMGF_empirical_sub_reweighted D Dtilde hM_meas hM_D hM_Dt
      hn hΩ hB hβ_meas hβ_bdd hf_meas hf_bdd_M hunbiased
    exact (measureReal_abs_ge_le_two_mul_exp hsub_diff (by positivity)).trans_eq
      (by rw [exp_neg_reweighted_tail_eq hn hδ hδ1 hΩ_pos hB]; ring)

/-- Uniform-over-$\mathcal{F}$ importance-reweighted empirical risk concentration bound: if
$\mathcal{D}$ and $\tilde{\mathcal{D}}$ are supported on $X \times \mathcal{C}$, $\mathcal{F}$ is
pointwise separable, its induced cost functions are bounded by $\Omega_S(\mathcal{C})$ on
$X \times \mathcal{C}$, and the covariate-shift unbiasedness identity holds for all
$f \in \mathcal{F}$ with $\beta(\mathbf{x}) \in [0, B]$, then with probability at least
$1 - \delta$ over independent $n$-samples from $\mathcal{D}$ and $\tilde{\mathcal{D}}$, every
$f \in \mathcal{F}$ satisfies
$|\hat{\mathcal{R}}_{\mathcal{D}}^n(f) - \hat{\mathcal{R}}_{\beta\tilde{\mathcal{D}}}^n(f)| \le
2 \bar{\mathfrak{R}}_n(\mathcal{G}_1; \mathcal{D}) +
2 \bar{\mathfrak{R}}_n(\mathcal{G}_2; \tilde{\mathcal{D}}) +
\sqrt{2 \log(2/\delta)}\,\Omega_S(\mathcal{C})\sqrt{\frac{B^2 + 1}{n}}$. -/
theorem empirical_reweighted_diff_le_uniform {p d m n : ℕ}
    {S C : Set (EuclideanSpace ℝ (Fin d))}
    {wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d)}
    {U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m))}
    {X : Set (EuclideanSpace ℝ (Fin p))}
    {D Dtilde : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] [IsProbabilityMeasure Dtilde]
    {β : EuclideanSpace ℝ (Fin p) → ℝ} {B : ℝ}
    {F : Set (EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))}
    (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hΩ : 0 ≤ omegaBound S C) (hB : 0 ≤ B)
    (hD_supp : D (X ×ˢ C)ᶜ = 0) (hDtilde_supp : Dtilde (X ×ˢ C)ᶜ = 0)
    (hβ_meas : Measurable β) (hβ_bdd : ∀ x, β x ∈ Icc 0 B)
    (hsep : HasCountablePointwiseDense (inducedCostClass wStar U F))
    (hmeas : ∀ f ∈ F, Measurable (inducedCostFn wStar U f))
    (hbdd : ∀ f ∈ F, ∀ z ∈ X ×ˢ C, |inducedCostFn wStar U f z| ≤ omegaBound S C)
    (hunbiased : ∀ f ∈ F,
      ∫ z, β z.1 * inducedCostFn wStar U f z ∂Dtilde = populationCostRisk wStar U D f) :
    1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ D).prod (Measure.pi fun _ : Fin n ↦ Dtilde)).real
      {pair : (Fin n → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)) ×
          (Fin n → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)) |
        ∀ f ∈ F,
          |empiricalCostRisk wStar U pair.1 f - reweightedEmpiricalCostRisk wStar U β pair.2 f| ≤
            2 * absPopulationRademacherComplexity (Fin n) D (inducedCostClass wStar U F) +
            2 * absPopulationRademacherComplexity (Fin n) Dtilde
              ((fun g z ↦ β z.1 * g z) '' inducedCostClass wStar U F) +
            √(2 * Real.log (2 / δ)) * omegaBound S C * √((B ^ 2 + 1) / (n : ℝ))} := by
  let Ω := omegaBound S C
  obtain ⟨M, hM_meas, hM_sub, hM_D, hM_Dt⟩ :=
    exists_measurable_subset_full_of_compl_null₂ hD_supp hDtilde_supp
  have hbdd_M : ∀ f ∈ F, ∀ z ∈ M, |inducedCostFn wStar U f z| ≤ Ω :=
    fun f hf z hz ↦ hbdd f hf z (hM_sub hz)
  obtain ⟨𝒢₁0, 𝒢₂0, hpt_le, hsym₁, hsym₂, hrad₁_nn, hrad₂_nn, hdisc_bdd, hsub_sum⟩ :=
    exists_countable_reweighted_discrepancy D Dtilde hM_meas hM_D hM_Dt hn hΩ hB hβ_meas hβ_bdd
      hsep hmeas hbdd_M hunbiased
  let t₀ : ℝ := √(2 * Real.log (2 / δ)) * Ω * √((B ^ 2 + 1) / (n : ℝ))
  have hlog2_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  refine measureReal_pi_prod_ge_of_cond hM_meas hM_D hM_Dt ?_
  refine measureReal_ge_one_sub_of_omega hδ hΩ (t := t₀)
    (W := fun pair ↦ (empiricalSupDiscrepancy D 𝒢₁0 pair.1 -
        ∫ y, empiricalSupDiscrepancy D 𝒢₁0 y ∂Measure.pi (fun _ : Fin n ↦ D)) +
      (empiricalSupDiscrepancy Dtilde 𝒢₂0 pair.2 -
        ∫ y, empiricalSupDiscrepancy Dtilde 𝒢₂0 y ∂Measure.pi (fun _ : Fin n ↦ Dtilde)))
    (fun hΩ0 pair hp f hf ↦ ?_) (fun pair hbad hp f hf ↦ ?_) (fun hΩ_pos ↦ ?_)
  · have h1 := (hpt_le pair hp.1 hp.2 f hf).trans
      ((hdisc_bdd pair).trans (by nlinarith : 2 * Ω + 2 * (B * Ω) ≤ 0))
    have h3 : 0 ≤ √(2 * Real.log (2 / δ)) * Ω * √((B ^ 2 + 1) / (n : ℝ)) := by positivity
    linarith
  · have hpt := hpt_le pair hp.1 hp.2 f hf; linarith
  · exact (hsub_sum.measure_ge_le (by positivity)).trans
      ((exp_neg_reweighted_tail_eq hn hδ hδ1 hΩ_pos hB).trans_le (by linarith : δ / 2 ≤ δ))

private noncomputable abbrev e0Fin1 : Vec 1 := EuclideanSpace.single 0 (1 : ℝ)
private lemma norm_e0Fin1 : ‖e0Fin1‖ = 1 := by simp [e0Fin1]
private lemma inner_e0Fin1_self : ⟪e0Fin1, e0Fin1⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_e0Fin1, one_pow]
private lemma fin1_eq_inner_smul (w : Vec 1) : w = ⟪e0Fin1, w⟫ • e0Fin1 := by
  ext i; rw [Fin.eq_zero i]; simp [e0Fin1, EuclideanSpace.inner_single_left]
private lemma inner_e0Fin1_smul (r : ℝ) : ⟪e0Fin1, r • e0Fin1⟫ = r := by
  rw [real_inner_smul_right, inner_e0Fin1_self, mul_one]
private lemma norm_smul_e0Fin1 (r : ℝ) : ‖r • e0Fin1‖ = |r| := by
  rw [norm_smul, Real.norm_eq_abs, norm_e0Fin1, mul_one]

private lemma mem_closedBall_fin1_iff {r : ℝ} {w : Vec 1} :
    w ∈ Metric.closedBall (0 : Vec 1) r ↔ |⟪e0Fin1, w⟫| ≤ r := by
  rw [mem_closedBall_zero_iff]; conv_lhs => rw [fin1_eq_inner_smul w, norm_smul_e0Fin1]

private lemma mem_closedBall_half_fin1_iff {w : Vec 1} :
    w ∈ Metric.closedBall ((1 / 2 : ℝ) • e0Fin1) (1 / 2) ↔ ⟪e0Fin1, w⟫ ∈ Icc (0 : ℝ) 1 := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  conv_lhs =>
    rw [fin1_eq_inner_smul (w - (1 / 2 : ℝ) • e0Fin1), norm_smul_e0Fin1, inner_sub_right,
      real_inner_smul_right, inner_e0Fin1_self, mul_one, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

private lemma omegaBound_closedBall_half_fin1_eq :
    omegaBound (Metric.closedBall ((1 / 2 : ℝ) • e0Fin1) (1 / 2)) {e0Fin1} = 1 := by
  rw [omegaBound_def, image_singleton, csSup_singleton]
  refine IsGreatest.csSup_eq ⟨⟨e0Fin1, ?_, inner_e0Fin1_self⟩, ?_⟩
  · rw [mem_closedBall_half_fin1_iff, inner_e0Fin1_self]; exact ⟨zero_le_one, le_rfl⟩
  · rintro _ ⟨w, hw, rfl⟩; exact (mem_closedBall_half_fin1_iff.mp hw).2

private lemma optimalOracle_half_mem (c : Vec 1) :
    optimalOracle (Metric.closedBall ((1 / 2 : ℝ) • e0Fin1) (1 / 2))
        (0 : Vec 1 → Vec 1 → (Fin 1 → ℝ)) c univ ∈
      Metric.closedBall ((1 / 2 : ℝ) • e0Fin1) (1 / 2) ∧
    ∀ w ∈ Metric.closedBall ((1 / 2 : ℝ) • e0Fin1) (1 / 2),
      ⟪c, optimalOracle (Metric.closedBall ((1 / 2 : ℝ) • e0Fin1) (1 / 2))
          (0 : Vec 1 → Vec 1 → (Fin 1 → ℝ)) c univ⟫ ≤ ⟪c, w⟫ := by
  have hS_eq : robustFeasibleSet (Metric.closedBall ((1 / 2 : ℝ) • e0Fin1) (1 / 2))
      (0 : Vec 1 → Vec 1 → (Fin 1 → ℝ)) univ =
      Metric.closedBall ((1 / 2 : ℝ) • e0Fin1) (1 / 2) := by
    ext w; change w ∈ Metric.closedBall _ _ ∧ (∀ _ ∈ univ, (0 : Fin 1 → ℝ) ≤ 0) ↔ _
    simp
  have hmem := optimalOracle_mem_optimalSolutionSet
    (S := Metric.closedBall ((1 / 2 : ℝ) • e0Fin1) (1 / 2))
    (h := (0 : Vec 1 → Vec 1 → (Fin 1 → ℝ))) (U := univ) c
    (by rw [hS_eq]; exact Metric.nonempty_closedBall.mpr (by norm_num))
    (by rw [hS_eq]; exact isCompact_closedBall _ _)
  rwa [mem_optimalSolutionSet_iff, hS_eq] at hmem

private lemma optimalOracle_half_e0Fin1 :
    optimalOracle (Metric.closedBall ((1 / 2 : ℝ) • e0Fin1) (1 / 2))
      (0 : Vec 1 → Vec 1 → (Fin 1 → ℝ)) e0Fin1 univ = 0 := by
  obtain ⟨hmem, hopt⟩ := optimalOracle_half_mem e0Fin1
  have hlow := (mem_closedBall_half_fin1_iff.mp hmem).1
  have hhigh := (hopt 0 (by rw [mem_closedBall_half_fin1_iff, inner_zero_right]; norm_num)).trans_eq
    (inner_zero_right e0Fin1)
  rw [fin1_eq_inner_smul (optimalOracle _ _ _ _), le_antisymm hhigh hlow, zero_smul]

private lemma optimalOracle_half_neg_e0Fin1 :
    optimalOracle (Metric.closedBall ((1 / 2 : ℝ) • e0Fin1) (1 / 2))
      (0 : Vec 1 → Vec 1 → (Fin 1 → ℝ)) (-e0Fin1) univ = e0Fin1 := by
  obtain ⟨hmem, hopt⟩ := optimalOracle_half_mem (-e0Fin1)
  have hhigh := (mem_closedBall_half_fin1_iff.mp hmem).2
  have h1 := hopt e0Fin1
    (by rw [mem_closedBall_half_fin1_iff, inner_e0Fin1_self]; norm_num)
  rw [inner_neg_left, inner_neg_left, inner_e0Fin1_self] at h1
  rw [fin1_eq_inner_smul (optimalOracle _ _ _ _), le_antisymm hhigh (by linarith), one_smul]

/-- Counterexample showing that a uniform-over-$\mathcal{F}$ empirical-vs-reweighted risk bound
without hypothesis class complexity control fails for the unrestricted class $\mathcal{F} =
\mathrm{Set.univ}$ even under exact covariate-shift unbiasedness ($\tilde{\mathcal{D}} =
\mathcal{D}$, $\mathcal{U}(\mathbf{x}) = \mathrm{univ}$, $\beta \equiv 1$, and costs in
$[0, \Omega_S(\mathcal{C})]$): on $p = d = m = l = 1$ with
$S = \overline{B}(\frac{1}{2}e_0, \frac{1}{2})$, $\mathcal{C} = \{e_0\}$, $\Omega_S(\mathcal{C})
= 1$, $B = 1$, and atomless context marginal $\mathcal{D}_{\mathbf{x}} = \mathrm{Uniform}(0, 1)$,
unbiasedness holds for every $f \in \mathcal{F}$, yet for every $n \ge 1$ there exists a measurable
$f \in \mathcal{F}$ with $|\hat{\mathcal{R}}_{\mathcal{D}}^n(f) -
\hat{\mathcal{R}}_{\beta\tilde{\mathcal{D}}}^n(f)| = 1$ almost surely, and at $n = 32,
\delta = 1/2$ the printed right-hand side of Lemma B.3 is strictly less than $1$ while the uniform
event has probability $0 < 1 - \delta$. -/
theorem counterexample_lem_kmm_uniform_unrestricted :
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let S : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall ((1 / 2 : ℝ) • e0) (1 / 2)
    let C : Set (EuclideanSpace ℝ (Fin 1)) := {e0}
    let h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ) := 0
    let U : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ univ
    let wStar := optimalOracle S h
    let β : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let emb : ℝ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := fun t ↦ (t • e0, e0)
    let D : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      (volume.restrict (Ioo (0 : ℝ) 1)).map emb
    let Dtilde : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := D
    let F : Set (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) := univ
    IsCompact S ∧ Convex ℝ S ∧ (interior S).Nonempty ∧ IsValidOracle S h wStar ∧
      IsProbabilityMeasure D ∧ IsProbabilityMeasure Dtilde ∧ omegaBound S C = 1 ∧
      (∀ x, β x ∈ Icc (0 : ℝ) 1) ∧
      (∀ f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
        ∫ z, β z.1 * inducedCostFn wStar U f z ∂Dtilde = populationCostRisk wStar U D f) ∧
      (∀ n : ℕ, 0 < n →
        ∀ᵐ pair ∂((Measure.pi fun _ : Fin n ↦ D).prod (Measure.pi fun _ : Fin n ↦ Dtilde)),
          ∃ f ∈ F, Measurable f ∧
            (∀ᵐ z ∂D, inducedCostFn wStar U f z ∈ Icc 0 (omegaBound S C)) ∧
            |empiricalCostRisk wStar U pair.1 f -
                reweightedEmpiricalCostRisk wStar U β pair.2 f| = 1) ∧
      ((1 + √(2 * Real.log (2 / (1 / 2 : ℝ)))) * omegaBound S C *
          √(((1 : ℝ) ^ 2 + 1) / (32 : ℝ)) < 1 ∧
        ((Measure.pi fun _ : Fin 32 ↦ D).prod (Measure.pi fun _ : Fin 32 ↦ Dtilde)).real
          {pair | ∀ f ∈ F, |empiricalCostRisk wStar U pair.1 f -
              reweightedEmpiricalCostRisk wStar U β pair.2 f| ≤
            (1 + √(2 * Real.log (2 / (1 / 2 : ℝ)))) * omegaBound S C *
              √(((1 : ℝ) ^ 2 + 1) / (32 : ℝ))} = 0) := by
  dsimp only
  let S : Set (Vec 1) := Metric.closedBall ((1 / 2 : ℝ) • e0Fin1) (1 / 2)
  let U : Vec 1 → Set (Vec 1) := fun _ ↦ univ
  let wStar := optimalOracle S (0 : Vec 1 → Vec 1 → (Fin 1 → ℝ))
  let μ₀ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]; norm_num⟩
  let emb : ℝ → CtxCost 1 1 := fun t ↦ (t • e0Fin1, e0Fin1)
  have hemb_meas : Measurable emb := (measurable_id.smul_const e0Fin1).prodMk measurable_const
  let D : Measure (CtxCost 1 1) := μ₀.map emb
  have hD_prob : IsProbabilityMeasure D := ⟨by
    rw [Measure.map_apply hemb_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hΩ : omegaBound S {e0Fin1} = 1 := omegaBound_closedBall_half_fin1_eq
  let proj : CtxCost 1 1 → ℝ := fun z ↦ ⟪e0Fin1, z.1⟫
  have hproj_meas : Measurable proj := (continuous_const.inner continuous_fst).measurable
  have hmap_proj : D.map proj = μ₀ := by
    dsimp [D]; rw [Measure.map_map hproj_meas hemb_meas]
    rw [show proj ∘ emb = id by ext t; simp [proj, emb, inner_e0Fin1_smul], Measure.map_id]
  have hD_snd : ∀ᵐ z ∂D, z.2 = e0Fin1 := by
    rw [ae_iff]; dsimp [D]
    have hpre_empty : emb ⁻¹' {z : CtxCost 1 1 | ¬z.2 = e0Fin1} = ∅ := by ext t; simp [emb]
    have hm_c : MeasurableSet {z : CtxCost 1 1 | ¬z.2 = e0Fin1} :=
      (isClosed_eq continuous_snd continuous_const).measurableSet.compl
    rw [Measure.map_apply hemb_meas hm_c, hpre_empty, measure_empty]
  have hD_sing : ∀ x₀ : Vec 1, D {z : CtxCost 1 1 | z.1 = x₀} = 0 := fun x₀ ↦ by
    have hsub : {z : CtxCost 1 1 | z.1 = x₀} ⊆ proj ⁻¹' {⟪e0Fin1, x₀⟫} := fun z hz ↦ by
      change proj z = ⟪e0Fin1, x₀⟫
      exact congrArg (⟪e0Fin1, ·⟫) hz
    refine measure_mono_null hsub ?_
    rw [← Measure.map_apply hproj_meas (measurableSet_singleton _), hmap_proj, measure_singleton]
  have hae_pair : ∀ (n : ℕ), 0 < n →
      ∀ᵐ pair ∂((Measure.pi fun _ : Fin n ↦ D).prod (Measure.pi fun _ : Fin n ↦ D)),
        ∃ f ∈ (univ : Set (Vec 1 → Vec 1)), Measurable f ∧
          (∀ᵐ z ∂D, inducedCostFn wStar U f z ∈ Icc 0 (omegaBound S {e0Fin1})) ∧
          |empiricalCostRisk wStar U pair.1 f -
              reweightedEmpiricalCostRisk wStar U (fun _ ↦ 1) pair.2 f| = 1 := fun n hn ↦ by
    let Pn := (Measure.pi fun _ : Fin n ↦ D).prod (Measure.pi fun _ : Fin n ↦ D)
    have hdisj : ∀ᵐ pair ∂Pn, ∀ i j : Fin n, (pair.1 i).1 ≠ (pair.2 j).1 := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
      have hm_set : MeasurableSet
          {pair : SamplePair n 1 1 | (pair.1 i).1 = (pair.2 j).1} :=
        isClosed_eq (continuous_fst.comp ((continuous_apply i).comp continuous_fst))
          (continuous_fst.comp ((continuous_apply j).comp continuous_snd)) |>.measurableSet
      have hnull : Pn {pair : SamplePair n 1 1 | (pair.1 i).1 = (pair.2 j).1} = 0 := by
        rw [Measure.prod_apply hm_set]
        have hslice : ∀ s₁ : Fin n → CtxCost 1 1,
            (Measure.pi fun _ : Fin n ↦ D)
              (Prod.mk s₁ ⁻¹' {pair | (pair.1 i).1 = (pair.2 j).1}) = 0 := fun s₁ ↦ by
          have hpre : Prod.mk s₁ ⁻¹' {pair : SamplePair n 1 1 | (pair.1 i).1 = (pair.2 j).1} =
              (fun s₂ : Fin n → CtxCost 1 1 ↦ s₂ j) ⁻¹' {z : CtxCost 1 1 | z.1 = (s₁ i).1} := by
            ext s₂; simp [eq_comm]
          have hm_z : MeasurableSet {z : CtxCost 1 1 | z.1 = (s₁ i).1} :=
            (isClosed_eq continuous_fst continuous_const).measurableSet
          rw [hpre, ← Measure.map_apply (measurable_pi_apply j) hm_z,
            (measurePreserving_eval (fun _ : Fin n ↦ D) j).map_eq, hD_sing]
        simp_rw [hslice]; simp
      exact ae_iff.mpr (by simpa only [Classical.not_not] using hnull)
    have hpair2_snd : ∀ᵐ pair ∂Pn, ∀ j : Fin n, (pair.2 j).2 = e0Fin1 := by
      rw [ae_all_iff]; intro j
      have hm_set : MeasurableSet {pair : SamplePair n 1 1 | (pair.2 j).2 = e0Fin1} :=
        (measurableSet_singleton e0Fin1).preimage
          (measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd))
      have hprob_eq : ∀ᵐ s₂ ∂(Measure.pi fun _ : Fin n ↦ D), (s₂ j).2 = e0Fin1 :=
        ae_of_ae_map (measurable_pi_apply j).aemeasurable
          ((measurePreserving_eval (fun _ : Fin n ↦ D) j).map_eq.symm ▸ hD_snd)
      rw [ae_iff]
      change Pn {pair : SamplePair n 1 1 | (pair.2 j).2 = e0Fin1}ᶜ = 0
      rw [Measure.prod_apply hm_set.compl]
      have hslice : ∀ s₁ : Fin n → CtxCost 1 1, (Measure.pi fun _ : Fin n ↦ D)
          (Prod.mk s₁ ⁻¹' {pair : SamplePair n 1 1 | (pair.2 j).2 = e0Fin1}ᶜ) = 0 := fun s₁ ↦ by
        have hpre : Prod.mk s₁ ⁻¹' {pair : SamplePair n 1 1 | (pair.2 j).2 = e0Fin1}ᶜ =
            {s₂ : Fin n → CtxCost 1 1 | ¬(s₂ j).2 = e0Fin1} := rfl
        rw [hpre]; exact ae_iff.mp hprob_eq
      simp_rw [hslice]; simp
    filter_upwards [hdisj, hpair2_snd] with pair hp_disj hp2_snd
    let A : Finset (Vec 1) := Finset.univ.image fun i : Fin n ↦ (pair.1 i).1
    let f : Vec 1 → Vec 1 := by classical exact fun x ↦ if x ∈ A then e0Fin1 else -e0Fin1
    have hf_meas : Measurable f := by
      classical
      exact Measurable.ite A.finite_toSet.measurableSet measurable_const measurable_const
    refine ⟨f, mem_univ f, hf_meas, ?_, ?_⟩
    · filter_upwards [hD_snd] with z hz
      rw [inducedCostFn_apply, hz, hΩ]
      dsimp only [f, wStar, U]; split_ifs
      · rw [optimalOracle_half_e0Fin1, inner_zero_right]; exact ⟨le_rfl, zero_le_one⟩
      · rw [optimalOracle_half_neg_e0Fin1, inner_e0Fin1_self]; exact ⟨zero_le_one, le_rfl⟩
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h1 : empiricalCostRisk wStar U pair.1 f = 0 := by
        rw [empiricalCostRisk_def, empiricalExpectation_def, Fintype.card_fin]
        have hterm : ∀ i : Fin n, inducedCostFn wStar U f (pair.1 i) = 0 := fun i ↦ by
          have hiA : (pair.1 i).1 ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ i)
          have hf_i : f (pair.1 i).1 = e0Fin1 := by dsimp only [f]; simp only [hiA, ↓reduceIte]
          rw [inducedCostFn_apply, hf_i]; dsimp only [wStar, U]
          rw [optimalOracle_half_e0Fin1, inner_zero_right]
        simp_rw [hterm, Finset.sum_const_zero, mul_zero]
      have h2 : reweightedEmpiricalCostRisk wStar U (fun _ ↦ 1) pair.2 f = 1 := by
        rw [reweightedEmpiricalCostRisk_def, empiricalExpectation_def, Fintype.card_fin]
        have hterm : ∀ j : Fin n, (1 : ℝ) * inducedCostFn wStar U f (pair.2 j) = 1 := fun j ↦ by
          have hj_not : (pair.2 j).1 ∉ A := by
            simp only [A, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
            intro i heq; exact hp_disj i j heq
          have hf_j : f (pair.2 j).1 = -e0Fin1 := by dsimp only [f]; simp only [hj_not, ↓reduceIte]
          rw [one_mul, inducedCostFn_apply, hf_j, hp2_snd j]; dsimp only [wStar, U]
          rw [optimalOracle_half_neg_e0Fin1, inner_e0Fin1_self]
        simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hn_pos.ne']
      rw [h1, h2]; norm_num
  have hrhs_lt : (1 + √(2 * Real.log (2 / (1 / 2 : ℝ)))) * omegaBound S {e0Fin1} *
      √(((1 : ℝ) ^ 2 + 1) / (32 : ℝ)) < 1 := by
    rw [hΩ, mul_one]
    have hlog4 : Real.log (2 / (1 / 2 : ℝ)) < 2 := by
      have h4 : (2 / (1 / 2 : ℝ)) = 2 ^ 2 := by norm_num
      rw [h4, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
    have hsqrt_log : √(2 * Real.log (2 / (1 / 2 : ℝ))) < 2 :=
      Real.sqrt_lt' (by norm_num) |>.mpr (by linarith)
    have hsqrt_32 : √(((1 : ℝ) ^ 2 + 1) / (32 : ℝ)) = 1 / 4 := by
      rw [show (((1 : ℝ) ^ 2 + 1) / (32 : ℝ)) = (1 / 4 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt_32]; linarith
  have hzero : ((Measure.pi fun _ : Fin 32 ↦ D).prod (Measure.pi fun _ : Fin 32 ↦ D)).real
      {pair | ∀ f ∈ (univ : Set (Vec 1 → Vec 1)),
        |empiricalCostRisk wStar U pair.1 f -
            reweightedEmpiricalCostRisk wStar U (fun _ ↦ 1) pair.2 f| ≤
          (1 + √(2 * Real.log (2 / (1 / 2 : ℝ)))) * omegaBound S {e0Fin1} *
            √(((1 : ℝ) ^ 2 + 1) / (32 : ℝ))} = 0 := by
    rw [measureReal_def]
    have hsub : {pair : SamplePair 32 1 1 | ∀ f ∈ (univ : Set (Vec 1 → Vec 1)),
        |empiricalCostRisk wStar U pair.1 f -
            reweightedEmpiricalCostRisk wStar U (fun _ ↦ 1) pair.2 f| ≤
          (1 + √(2 * Real.log (2 / (1 / 2 : ℝ)))) * omegaBound S {e0Fin1} *
            √(((1 : ℝ) ^ 2 + 1) / (32 : ℝ))} ⊆
        {pair : SamplePair 32 1 1 | ∃ f ∈ (univ : Set (Vec 1 → Vec 1)), Measurable f ∧
          (∀ᵐ z ∂D, inducedCostFn wStar U f z ∈ Icc 0 (omegaBound S {e0Fin1})) ∧
          |empiricalCostRisk wStar U pair.1 f -
              reweightedEmpiricalCostRisk wStar U (fun _ ↦ 1) pair.2 f| = 1}ᶜ := by
      rintro pair hpair ⟨f, hf, _, _, heq⟩
      have hle := hpair f hf
      linarith
    have hnull := measure_mono_null hsub (ae_iff.mp (hae_pair 32 (by norm_num)))
    rw [hnull, ENNReal.toReal_zero]
  refine ⟨isCompact_closedBall _ _, convex_closedBall _ _,
    ⟨(1 / 2 : ℝ) • e0Fin1, Metric.isOpen_ball.subset_interior_iff.mpr Metric.ball_subset_closedBall
      (Metric.mem_ball_self (by norm_num))⟩,
    isValidOracle_optimalOracle _ _, hD_prob, hD_prob, hΩ, fun _ ↦ ⟨zero_le_one, le_rfl⟩,
    fun f ↦ by simp only [one_mul, populationCostRisk_def], hae_pair, hrhs_lt, hzero⟩

/-! ### 3. Generalization Bounds for Importance-Reweighted Truncated Empirical Risk -/

private lemma measureReal_add_subgaussian_tail_le {Ω_sp : Type*} [MeasurableSpace Ω_sp]
    {μ : Measure Ω_sp} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {δ Ω B : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hΩ : 0 < Ω) (hB : 0 ≤ B) {W₁ W₂ : Ω_sp → ℝ}
    (hW₁ : HasSubgaussianMGF W₁ (Ω.toNNReal ^ 2 / (4 * (n : ℝ≥0))) μ) (hW₂ : HasSubgaussianMGF W₂
      (Ω.toNNReal ^ 2 / (n : ℝ≥0) + (B * Ω).toNNReal ^ 2 / (n : ℝ≥0)) μ) :
    μ.real {ω | Ω * (√(Real.log (1 / δ) / (2 * (n : ℝ))) +
        (1 + √(2 * Real.log (2 / δ))) * √((B ^ 2 + 1) / (n : ℝ))) ≤ W₁ ω + W₂ ω} ≤ δ := by
  let c₁ : ℝ≥0 := Ω.toNNReal ^ 2 / (4 * (n : ℝ≥0))
  let c₂ : ℝ≥0 := Ω.toNNReal ^ 2 / (n : ℝ≥0) + (B * Ω).toNNReal ^ 2 / (n : ℝ≥0)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc₁_coe : (c₁ : ℝ) = (Ω / (2 * √(n : ℝ))) ^ 2 := by
    change (((Ω.toNNReal ^ 2 / (4 * (n : ℝ≥0))) : ℝ≥0) : ℝ) = _
    push_cast; rw [Real.coe_toNNReal _ hΩ.le, div_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
  have hc₂_coe : (c₂ : ℝ) = (Ω * √((B ^ 2 + 1) / (n : ℝ))) ^ 2 := by
    change (((Ω.toNNReal ^ 2 / (n : ℝ≥0) + (B * Ω).toNNReal ^ 2 / (n : ℝ≥0)) : ℝ≥0) : ℝ) = _
    rw [var_proxy_reweighted_coe hΩ.le hB, mul_pow,
      Real.sq_sqrt (div_nonneg (by positivity) hn_pos.le)]; ring
  have hc₁_sqrt : (c₁.sqrt : ℝ) = Ω / (2 * √(n : ℝ)) := by
    push_cast; rw [hc₁_coe, Real.sqrt_sq (by positivity)]
  have hc₂_sqrt : (c₂.sqrt : ℝ) = Ω * √((B ^ 2 + 1) / (n : ℝ)) := by
    push_cast; rw [hc₂_coe, Real.sqrt_sq (by positivity)]
  let s : ℝ := (c₁.sqrt : ℝ) + (c₂.sqrt : ℝ)
  have hs_pos : 0 < s := by dsimp [s]; rw [hc₁_sqrt, hc₂_sqrt]; positivity
  let t₀ : ℝ := √(2 * Real.log (1 / δ)) * s
  have hlog1_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
  have ht₀_nn : 0 ≤ t₀ := mul_nonneg (Real.sqrt_nonneg _) hs_pos.le
  have ht₀_le : t₀ ≤ Ω * (√(Real.log (1 / δ) / (2 * (n : ℝ))) +
      (1 + √(2 * Real.log (2 / δ))) * √((B ^ 2 + 1) / (n : ℝ))) := by
    dsimp [t₀, s]; rw [hc₁_sqrt, hc₂_sqrt, mul_add]
    have hterm1 : √(2 * Real.log (1 / δ)) * (Ω / (2 * √(n : ℝ))) =
        Ω * √(Real.log (1 / δ) / (2 * (n : ℝ))) := by
      have hdiv : Real.log (1 / δ) / (2 * (n : ℝ)) =
          (2 * Real.log (1 / δ)) / (2 * √(n : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]; have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp
      rw [hdiv, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]; ring
    have hlog_le : Real.log (1 / δ) ≤ Real.log (2 / δ) :=
      Real.log_le_log (div_pos zero_lt_one hδ) (div_le_div_of_nonneg_right one_le_two hδ.le)
    have hsqrt_le : √(2 * Real.log (1 / δ)) ≤ 1 + √(2 * Real.log (2 / δ)) := by
      linarith [Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_le zero_le_two)]
    have hterm2 : √(2 * Real.log (1 / δ)) * (Ω * √((B ^ 2 + 1) / (n : ℝ))) ≤
        Ω * ((1 + √(2 * Real.log (2 / δ))) * √((B ^ 2 + 1) / (n : ℝ))) := by
      calc √(2 * Real.log (1 / δ)) * (Ω * √((B ^ 2 + 1) / (n : ℝ)))
          = Ω * (√(2 * Real.log (1 / δ)) * √((B ^ 2 + 1) / (n : ℝ))) := by ring
        _ ≤ Ω * ((1 + √(2 * Real.log (2 / δ))) * √((B ^ 2 + 1) / (n : ℝ))) := by gcongr
    linarith
  have hsub : {ω | Ω * (√(Real.log (1 / δ) / (2 * (n : ℝ))) +
        (1 + √(2 * Real.log (2 / δ))) * √((B ^ 2 + 1) / (n : ℝ))) ≤ W₁ ω + W₂ ω} ⊆
      {ω | t₀ ≤ W₁ ω + W₂ ω} := fun _ hω ↦ ht₀_le.trans hω
  have htail := (hW₁.add hW₂).measure_ge_le ht₀_nn
  have hexp : Real.exp (-t₀ ^ 2 / (2 * (((c₁.sqrt + c₂.sqrt) ^ 2 : ℝ≥0) : ℝ))) = δ := by
    rw [show (((c₁.sqrt + c₂.sqrt) ^ 2 : ℝ≥0) : ℝ) = s ^ 2 by rw [NNReal.coe_pow, NNReal.coe_add]]
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have harg : -t₀ ^ 2 / (2 * s ^ 2) = -Real.log (1 / δ) := by
      dsimp [t₀]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp
    rw [harg, Real.exp_neg, Real.exp_log (div_pos zero_lt_one hδ), inv_div, div_one]
  exact ((measureReal_mono hsub).trans htail).trans_eq hexp

private lemma measureReal_add_subgaussian_le_ge_one_sub {Ω_sp : Type*} [MeasurableSpace Ω_sp]
    {μ : Measure Ω_sp} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {δ Ω B : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hΩ : 0 ≤ Ω) (hB : 0 ≤ B)
    {W₁ W₂ : Ω_sp → ℝ} {A : Set Ω_sp} (h0 : Ω = 0 → ∀ ω, ω ∈ A)
    (hpos : ∀ ω, W₁ ω + W₂ ω < Ω * (√(Real.log (1 / δ) / (2 * (n : ℝ))) +
        (1 + √(2 * Real.log (2 / δ))) * √((B ^ 2 + 1) / (n : ℝ))) → ω ∈ A)
    (hW₁ : HasSubgaussianMGF W₁ (Ω.toNNReal ^ 2 / (4 * (n : ℝ≥0))) μ) (hW₂ : HasSubgaussianMGF W₂
      (Ω.toNNReal ^ 2 / (n : ℝ≥0) + (B * Ω).toNNReal ^ 2 / (n : ℝ≥0)) μ) :
    1 - δ ≤ μ.real A :=
  measureReal_ge_one_sub_of_omega hδ hΩ h0 hpos fun hΩ_pos ↦
    measureReal_add_subgaussian_tail_le hn hδ hδ1 hΩ_pos hB hW₁ hW₂

/-- Pointwise importance-reweighted truncated cost generalization bound: if $\mathcal{D}$ and
$\tilde{\mathcal{D}}$ are supported on $X \times \mathcal{C}$, $\mathcal{F}$ satisfies the
hypotheses of the Rademacher cost generalization theorem with induced costs in
$[0, \Omega_S(\mathcal{C})]$ on $X \times \mathcal{C}$, and $f \in \mathcal{F}$ satisfies the
covariate-shift unbiasedness identity under $\beta(\mathbf{x}) \in [0, B]$, then with probability
at least $1 - \delta$ over independent $n$-samples from $\mathcal{D}$ and $\tilde{\mathcal{D}}$,
$\mathcal{R}_{\mathcal{D}}(f) \le \hat{\mathcal{R}}_{\beta\tilde{\mathcal{D}}}^n(f) +
2\mathfrak{R}_{\mathrm{cost}}^n(\mathcal{F}) +
\Omega_S(\mathcal{C})\left(\sqrt{\frac{\log(1/\delta)}{2n}} +
(1 + \sqrt{2 \log(2/\delta)})\sqrt{\frac{B^2 + 1}{n}}\right)$. -/
theorem reweighted_cost_generalization_bound_pointwise {p d m n : ℕ}
    {S C : Set (EuclideanSpace ℝ (Fin d))}
    {wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d)}
    {U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m))}
    {X : Set (EuclideanSpace ℝ (Fin p))}
    {D Dtilde : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] [IsProbabilityMeasure Dtilde]
    {β : EuclideanSpace ℝ (Fin p) → ℝ} {B : ℝ}
    {F : Set (EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)}
    (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hΩ : 0 ≤ omegaBound S C) (hB : 0 ≤ B)
    (hD_supp : D (X ×ˢ C)ᶜ = 0) (hDtilde_supp : Dtilde (X ×ˢ C)ᶜ = 0)
    (hβ_meas : Measurable β) (hβ_bdd : ∀ x, β x ∈ Icc 0 B)
    (hsep : HasCountablePointwiseDense (inducedCostClass wStar U F))
    (hmeas : ∀ f' ∈ F, Measurable (inducedCostFn wStar U f'))
    (hbdd : ∀ f' ∈ F, ∀ z ∈ X ×ˢ C, inducedCostFn wStar U f' z ∈ Icc 0 (omegaBound S C))
    (hf : f ∈ F)
    (hunbiased : ∫ z, β z.1 * inducedCostFn wStar U f z ∂Dtilde = populationCostRisk wStar U D f) :
    1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ D).prod (Measure.pi fun _ : Fin n ↦ Dtilde)).real
      {pair : (Fin n → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)) ×
          (Fin n → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)) |
        populationCostRisk wStar U D f ≤ reweightedEmpiricalCostRisk wStar U β pair.2 f +
            2 * costRademacherComplexity wStar U n D F +
            omegaBound S C * (√(Real.log (1 / δ) / (2 * (n : ℝ))) +
                (1 + √(2 * Real.log (2 / δ))) * √((B ^ 2 + 1) / (n : ℝ)))} := by
  let Ω := omegaBound S C
  obtain ⟨M, hM_meas, hM_sub, hM_D, hM_Dt⟩ :=
    exists_measurable_subset_full_of_compl_null₂ hD_supp hDtilde_supp
  have hbdd_M : ∀ f' ∈ F, ∀ z ∈ M, inducedCostFn wStar U f' z ∈ Icc 0 Ω :=
    fun f' hf' z hz ↦ hbdd f' hf' z (hM_sub hz)
  obtain ⟨𝒢₀, hpt_exc, hsym, hrad_nn, habs_exc, hW₁_Pn⟩ :=
    exists_countable_neg_cost_excess D hM_meas hM_D hn hΩ hsep hmeas hbdd_M
  have hf_abs_M : ∀ z ∈ M, |inducedCostFn wStar U f z| ≤ Ω := fun z hz ↦
    abs_le.mpr ⟨by linarith [(hbdd_M f hf z hz).1, hΩ], (hbdd_M f hf z hz).2⟩
  have hD_ae : ∀ᵐ z ∂D, z ∈ M := ae_iff.mpr hM_D
  refine measureReal_pi_prod_ge_of_cond hM_meas hM_D hM_Dt ?_
  refine measureReal_add_subgaussian_le_ge_one_sub hn hδ hδ1 hΩ hB
    (fun hΩ0 pair hp ↦ ?_) (fun pair hbad hp ↦ ?_)
    (hasSubgaussianMGF_comp_fst (Measure.pi fun _ : Fin n ↦ Dtilde) hW₁_Pn)
    (hasSubgaussianMGF_empirical_sub_reweighted D Dtilde hM_meas hM_D hM_Dt hn hΩ hB
      hβ_meas hβ_bdd (hmeas f hf) hf_abs_M hunbiased)
  · change populationCostRisk wStar U D f ≤ _
    have hp0 : populationCostRisk wStar U D f = 0 := by
      rw [populationCostRisk_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hD_ae] with z hz
      exact le_antisymm ((hbdd_M f hf z hz).2.trans hΩ0.le) (hbdd_M f hf z hz).1
    have hr0 : reweightedEmpiricalCostRisk wStar U β pair.2 f = 0 := by
      rw [reweightedEmpiricalCostRisk_def, empiricalExpectation_def]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
      rw [le_antisymm ((hbdd_M f hf _ (hp.2 j)).2.trans hΩ0.le) (hbdd_M f hf _ (hp.2 j)).1,
        mul_zero]
    rw [hp0, hr0]; positivity
  · change populationCostRisk wStar U D f ≤ _
    have hpt := hpt_exc pair.1 hp.1 f hf; linarith

/-- Uniform-over-$\mathcal{F}$ importance-reweighted truncated cost generalization bound: if
$\mathcal{D}$ and $\tilde{\mathcal{D}}$ are supported on $X \times \mathcal{C}$, $\mathcal{F}$ is
pointwise separable, its induced cost functions take values in $[0, \Omega_S(\mathcal{C})]$ on
$X \times \mathcal{C}$, and the covariate-shift unbiasedness identity holds for all
$f \in \mathcal{F}$ with $\beta(\mathbf{x}) \in [0, B]$, then with probability at least
$1 - \delta$ over independent $n$-samples from $\mathcal{D}$ and $\tilde{\mathcal{D}}$, every
$f \in \mathcal{F}$ satisfies
$\mathcal{R}_{\mathcal{D}}(f) \le \hat{\mathcal{R}}_{\beta\tilde{\mathcal{D}}}^n(f) +
2\mathfrak{R}_{\mathrm{cost}}^n(\mathcal{F}) +
2\bar{\mathfrak{R}}_n(\mathcal{G}_1; \mathcal{D}) +
2\bar{\mathfrak{R}}_n(\mathcal{G}_2; \tilde{\mathcal{D}}) +
\Omega_S(\mathcal{C})\left(\sqrt{\frac{\log(1/\delta)}{2n}} +
(1 + \sqrt{2 \log(2/\delta)})\sqrt{\frac{B^2 + 1}{n}}\right)$. -/
theorem reweighted_cost_generalization_bound_uniform {p d m n : ℕ}
    {S C : Set (EuclideanSpace ℝ (Fin d))}
    {wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d)}
    {U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m))}
    {X : Set (EuclideanSpace ℝ (Fin p))}
    {D Dtilde : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] [IsProbabilityMeasure Dtilde]
    {β : EuclideanSpace ℝ (Fin p) → ℝ} {B : ℝ}
    {F : Set (EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))}
    (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hΩ : 0 ≤ omegaBound S C) (hB : 0 ≤ B)
    (hD_supp : D (X ×ˢ C)ᶜ = 0) (hDtilde_supp : Dtilde (X ×ˢ C)ᶜ = 0)
    (hβ_meas : Measurable β) (hβ_bdd : ∀ x, β x ∈ Icc 0 B)
    (hsep : HasCountablePointwiseDense (inducedCostClass wStar U F))
    (hmeas : ∀ f ∈ F, Measurable (inducedCostFn wStar U f))
    (hbdd : ∀ f ∈ F, ∀ z ∈ X ×ˢ C, inducedCostFn wStar U f z ∈ Icc 0 (omegaBound S C))
    (hunbiased : ∀ f ∈ F,
      ∫ z, β z.1 * inducedCostFn wStar U f z ∂Dtilde = populationCostRisk wStar U D f) :
    1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ D).prod (Measure.pi fun _ : Fin n ↦ Dtilde)).real
      {pair : (Fin n → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)) ×
          (Fin n → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)) |
        ∀ f ∈ F, populationCostRisk wStar U D f ≤ reweightedEmpiricalCostRisk wStar U β pair.2 f +
              2 * costRademacherComplexity wStar U n D F +
              2 * absPopulationRademacherComplexity (Fin n) D (inducedCostClass wStar U F) +
              2 * absPopulationRademacherComplexity (Fin n) Dtilde
                ((fun g z ↦ β z.1 * g z) '' inducedCostClass wStar U F) +
              omegaBound S C * (√(Real.log (1 / δ) / (2 * (n : ℝ))) +
                  (1 + √(2 * Real.log (2 / δ))) * √((B ^ 2 + 1) / (n : ℝ)))} := by
  let Ω := omegaBound S C
  obtain ⟨M, hM_meas, hM_sub, hM_D, hM_Dt⟩ :=
    exists_measurable_subset_full_of_compl_null₂ hD_supp hDtilde_supp
  have hbdd_M : ∀ f ∈ F, ∀ z ∈ M, inducedCostFn wStar U f z ∈ Icc 0 Ω :=
    fun f hf z hz ↦ hbdd f hf z (hM_sub hz)
  have hbdd_abs_M : ∀ f ∈ F, ∀ z ∈ M, |inducedCostFn wStar U f z| ≤ Ω := fun f hf z hz ↦
    abs_le.mpr ⟨by linarith [(hbdd_M f hf z hz).1, hΩ], (hbdd_M f hf z hz).2⟩
  obtain ⟨𝒢₀, hpt_exc, hsym₀, hrad₀_nn, habs_exc, hW₁_Pn⟩ :=
    exists_countable_neg_cost_excess D hM_meas hM_D hn hΩ hsep hmeas hbdd_M
  obtain ⟨𝒢₁0, 𝒢₂0, hpt_disc, hsym₁, hsym₂, hrad₁_nn, hrad₂_nn, hdisc_bdd, hW₂⟩ :=
    exists_countable_reweighted_discrepancy D Dtilde hM_meas hM_D hM_Dt hn hΩ hB hβ_meas hβ_bdd
      hsep hmeas hbdd_abs_M hunbiased
  refine measureReal_pi_prod_ge_of_cond hM_meas hM_D hM_Dt ?_
  refine measureReal_add_subgaussian_le_ge_one_sub hn hδ hδ1 hΩ hB
    (fun hΩ0 pair hp f hf ↦ ?_) (fun pair hbad hp f hf ↦ ?_)
    (hasSubgaussianMGF_comp_fst (Measure.pi fun _ : Fin n ↦ Dtilde) hW₁_Pn) hW₂
  · have h1 := (hpt_exc pair.1 hp.1 f hf).trans
      ((le_abs_self _).trans ((habs_exc pair.1).trans hΩ0.le))
    have h2 := (le_abs_self _).trans ((hpt_disc pair hp.1 hp.2 f hf).trans
      ((hdisc_bdd pair).trans (by nlinarith : 2 * Ω + 2 * (B * Ω) ≤ 0)))
    have h3 : 0 ≤ Ω * (√(Real.log (1 / δ) / (2 * (n : ℝ))) +
        (1 + √(2 * Real.log (2 / δ))) * √((B ^ 2 + 1) / (n : ℝ))) := by positivity
    linarith
  · linarith [hpt_exc pair.1 hp.1 f hf, (le_abs_self _).trans (hpt_disc pair hp.1 hp.2 f hf)]

/-- Joint-hypothesis non-vacuity and non-collapse witness for `costRademacherComplexity_linear_le`
on $p = d = m = l = 2$, $S = \overline{B}(0, 1)$, $\mathcal{C} = \{e_1\}$, constraint
$h(\mathbf{w}; \mathbf{a})_k = \langle \mathbf{a}, \mathbf{w}\rangle - 1$, nonempty balls
$\mathcal{U}(\mathbf{x}) = \overline{B}(0, 1/2)$, and atomless context-cost measure
$\mathcal{D} = \mathrm{Uniform}(0, 1)$ along $(e_0 + t e_1, e_1)$: all hypotheses of
`costRademacherComplexity_linear_le` hold simultaneously with $2 n \rho(\mathbb{S}) d = 4 \ge 1$
and $\mathfrak{R}_{\mathrm{cost}}^1(\mathcal{F}_{\mathrm{lin}}) > 0$. -/
theorem costRademacherComplexity_linear_le_nonvacuity :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let C : Set (EuclideanSpace ℝ (Fin 2)) := {e1}
    let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ) :=
      fun w a _ ↦ ⟪a, w⟫ - 1
    let U : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun _ ↦ Metric.closedBall 0 (1 / 2)
    let wStar := optimalOracle S h
    let D : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      (volume.restrict (Ioo (0 : ℝ) 1)).map (fun t : ℝ ↦ (e0 + t • e1, e1))
    IsProbabilityMeasure D ∧
      Bornology.IsBounded C ∧ IsValidOracle S h wStar ∧
      D ((univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ C)ᶜ = 0 ∧
      (∀ x, (contextFeasibleSet S h U x).Nonempty ∧ IsCompact (contextFeasibleSet S h U x) ∧
        IsStronglyConvexSet 1 (contextFeasibleSet S h U x)) ∧
      (∀ c ∈ C, ∀ w ∈ S, |⟪c, w⟫| ≤ omegaBound S C) ∧
      1 ≤ 2 * (1 : ℝ) * feasibleRadiusBound (feasibleSetFamily S h U univ) * (2 : ℝ) ∧
      0 < costRademacherComplexity wStar U 1 D (linearHypothesisClass 2 2) := by
  dsimp only
  let e0 : Vec 2 := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : Vec 2 := EuclideanSpace.single 1 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  have he0_inner : ⟪e0, e0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he0_norm, one_pow]
  have he1_inner : ⟪e1, e1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he1_norm, one_pow]
  have he01 : ⟪e0, e1⟫ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
  let S : Set (Vec 2) := Metric.closedBall 0 1
  let C : Set (Vec 2) := {e1}
  let h : Vec 2 → Vec 2 → (Fin 2 → ℝ) := fun w a _ ↦ ⟪a, w⟫ - 1
  let U : Vec 2 → Set (Vec 2) := fun _ ↦ Metric.closedBall 0 (1 / 2)
  let wStar := optimalOracle S h
  let emb : ℝ → CtxCost 2 2 := fun t ↦ (e0 + t • e1, e1)
  have hemb_meas : Measurable emb :=
    (measurable_const.add (measurable_id.smul_const e1)).prodMk measurable_const
  let D : Measure (CtxCost 2 2) := (volume.restrict (Ioo (0 : ℝ) 1)).map emb
  have hD_prob : IsProbabilityMeasure D := by
    have hμ₀ : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]; norm_num⟩
    exact ⟨by rw [Measure.map_apply hemb_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hctx : ∀ x : Vec 2, contextFeasibleSet S h U x = S := fun x ↦ by
    ext w; simp only [mem_contextFeasibleSet_iff, S, U, Metric.mem_closedBall, dist_zero_right]
    refine ⟨fun hw ↦ hw.1, fun hw ↦ ⟨hw, fun a ha k ↦ ?_⟩⟩
    have hcs : ⟪a, w⟫ ≤ 1 := (real_inner_le_norm a w).trans
      ((mul_le_mul ha hw (norm_nonneg w) (by norm_num)).trans (by norm_num))
    dsimp [h]; linarith
  have hΩ : omegaBound S C = 1 := by
    refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨e1, mem_singleton e1⟩) ?_) ?_
    · rintro _ ⟨_, rfl, rfl⟩
      refine csSup_le (Set.Nonempty.image _ ⟨0, Metric.mem_closedBall_self zero_le_one⟩) ?_
      rintro _ ⟨w, hw, rfl⟩
      exact (real_inner_le_norm _ _).trans
        (by rw [he1_norm, one_mul]; exact mem_closedBall_zero_iff.mp hw)
    · exact he1_inner ▸ inner_le_omegaBound Metric.isBounded_closedBall
        Bornology.isBounded_singleton (mem_singleton e1) (mem_closedBall_zero_iff.mpr he1_norm.le)
  have hρ : feasibleRadiusBound (feasibleSetFamily S h U univ) = 1 := by
    have hfam : feasibleSetFamily S h U univ = {S} := by
      ext A
      simp only [mem_feasibleSetFamily_iff, mem_univ, true_and, mem_singleton_iff, hctx,
        exists_const, eq_comm]
    rw [hfam, feasibleRadiusBound_def, image_singleton, csSup_singleton]
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.Nonempty.image _ ⟨0, Metric.mem_closedBall_self zero_le_one⟩) ?_
      rintro _ ⟨w, hw, rfl⟩; exact mem_closedBall_zero_iff.mp hw
    · refine he1_norm ▸ le_csSup ⟨1, ?_⟩ ⟨e1, mem_closedBall_zero_iff.mpr he1_norm.le, rfl⟩
      rintro _ ⟨w, hw, rfl⟩; exact mem_closedBall_zero_iff.mp hw
  have hD_supp : D ((univ : Set (Vec 2)) ×ˢ C)ᶜ = 0 := by
    have hm : MeasurableSet ((univ : Set (Vec 2)) ×ˢ C)ᶜ :=
      (MeasurableSet.univ.prod (measurableSet_singleton e1)).compl
    rw [Measure.map_apply hemb_meas hm]
    have hpre : emb ⁻¹' ((univ : Set (Vec 2)) ×ˢ C)ᶜ = ∅ := by
      ext t; simp [emb, C]
    rw [hpre, measure_empty]
  have hD_ae : ∀ᵐ z ∂D, ⟪e0, z.1⟫ = 1 ∧ z.2 = e1 := by
    have hm : MeasurableSet {z : CtxCost 2 2 | ⟪e0, z.1⟫ = 1 ∧ z.2 = e1} :=
      (isClosed_eq (continuous_const.inner continuous_fst) continuous_const).measurableSet.inter
        ((measurableSet_singleton e1).preimage measurable_snd)
    rw [ae_map_iff hemb_meas.aemeasurable hm]
    filter_upwards with t
    refine ⟨?_, rfl⟩
    dsimp [emb]; rw [inner_add_right, real_inner_smul_right, he0_inner, he01]; ring
  have hPn_ae : ∀ᵐ s ∂(Measure.pi fun _ : Fin 1 ↦ D), ⟪e0, (s 0).1⟫ = 1 ∧ (s 0).2 = e1 :=
    ae_of_ae_map (measurable_pi_apply 0).aemeasurable
      ((measurePreserving_eval (fun _ : Fin 1 ↦ D) 0).map_eq.symm ▸ hD_ae)
  have hrad_ae : (fun s : Fin 1 → CtxCost 2 2 ↦ empiricalRademacherComplexity
      (inducedCostClass wStar U (linearHypothesisClass 2 2)) s) =ᵐ[Measure.pi fun _ : Fin 1 ↦ D]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [hPn_ae] with s ⟨hs0_e0, hs0_e1⟩
    rw [empiricalRademacherComplexity_eq_expect]
    have hsSup : ∀ ε : Fin 1 → ℤˣ, sSup ((fun g : CtxCost 2 2 → ℝ ↦
        (Fintype.card (Fin 1) : ℝ)⁻¹ * ∑ i : Fin 1, ((ε i : ℤ) : ℝ) * g (s i)) ''
        inducedCostClass wStar U (linearHypothesisClass 2 2)) = 1 := fun ε ↦ by
      refine IsGreatest.csSup_eq ⟨?_, ?_⟩
      · let B : Vec 2 →L[ℝ] Vec 2 := ((ε 0 : ℤ) : ℝ) • (-((innerSL ℝ e0).smulRight e1))
        refine ⟨inducedCostFn wStar U (fun x ↦ B x), ⟨fun x ↦ B x, ⟨B, rfl⟩, rfl⟩, ?_⟩
        have hB : B (s 0).1 = (-((ε 0 : ℤ) : ℝ)) • e1 := by
          simp [B, hs0_e0, smul_neg, neg_smul]
        have hrf : robustFeasibleSet S h (U (s 0).1) = S := by
          rw [← contextFeasibleSet_def, hctx]
        have hw := optimalOracle_mem_optimalSolutionSet (S := S) (h := h) (U := U (s 0).1)
          (B (s 0).1) (by rw [hrf]; exact ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
          (by rw [hrf]; exact isCompact_closedBall 0 1)
        have h_abs : |⟪e1, wStar (B (s 0).1) (U (s 0).1)⟫| ≤ 1 := by
          refine (abs_real_inner_le_norm _ _).trans ?_
          rw [he1_norm, one_mul]
          exact mem_closedBall_zero_iff.mp (by simpa [hrf, S, wStar] using hw.1.1)
        have h_mem : (((ε 0 : ℤ) : ℝ) • e1) ∈ robustFeasibleSet S h (U (s 0).1) := by
          rw [hrf]
          exact mem_closedBall_zero_iff.mpr
            (by rcases Int.units_eq_one_or (ε 0) with hε | hε <;> simp [hε, he1_norm])
        have h_opt := hw.2 (((ε 0 : ℤ) : ℝ) • e1) h_mem
        simp only [Fintype.card_fin, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one, hs0_e1,
          inducedCostFn_apply, hB, real_inner_smul_left, real_inner_smul_right, he1_inner,
          mul_one] at h_opt ⊢
        dsimp [wStar] at h_abs ⊢
        rw [hB] at h_abs
        rcases Int.units_eq_one_or (ε 0) with hε | hε <;>
          simp [hε] at h_abs h_opt ⊢ <;> linarith [abs_le.mp h_abs]
      · rintro _ ⟨_, ⟨f, _, rfl⟩, rfl⟩
        simp only [Fintype.card_fin, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one]
        refine (le_abs_self _).trans ?_; rw [abs_unit_mul_real, inducedCostFn_apply]
        have hrf : robustFeasibleSet S h (U (s 0).1) = S := by
          rw [← contextFeasibleSet_def, hctx]
        have hw := (isValidOracle_optimalOracle S h (f (s 0).1) (U (s 0).1)
          (by rw [hrf]; exact ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
          (by rw [hrf]; exact isCompact_closedBall 0 1)).1.1
        exact (abs_real_inner_le_norm _ _).trans
          (by rw [hs0_e1, he1_norm, one_mul]
              exact mem_closedBall_zero_iff.mp (by simpa [hrf, S] using hw))
    rw [Finset.expect_congr rfl fun ε _ ↦ hsSup ε, Finset.expect_const Finset.univ_nonempty]
  refine ⟨hD_prob, Bornology.isBounded_singleton, isValidOracle_optimalOracle S h, hD_supp,
    fun _ ↦ by rw [hctx]; exact ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩,
      isCompact_closedBall 0 1, isStronglyConvexSet_closedBall one_pos 0⟩,
    fun c hc w hw ↦ ?_, by rw [hρ]; norm_num, ?_⟩
  · rw [mem_singleton_iff.mp hc, hΩ]
    exact (abs_real_inner_le_norm _ _).trans
      (by rw [he1_norm, one_mul]; exact mem_closedBall_zero_iff.mp hw)
  · rw [costRademacherComplexity_def, populationRademacherComplexity_def,
      integral_congr_ae hrad_ae, integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact zero_lt_one

end Papers.arxiv_2505_22881
