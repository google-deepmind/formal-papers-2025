module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Jagadeesan, Davide Viviano,
   "Publication Design with Incentives in Mind", arXiv:2504.21156 (v2),
   https://arxiv.org/abs/2504.21156. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2504_21156.SmoothedCutoffOpt

/-!
# Optimal Publication Rule Under Unverifiable Designs and Equilibrium Properties

This module formalizes Theorem 2, Propositions 6–9, the
counterexample to the literal `\argmax` print in Equation (6) (`main_arxiv.tex:982`), and a
positive fixed-cost joint non-vacuity witness for Setting 2 and Theorem 2.

## Main declarations

* `Papers.arxiv_2504_21156.exists_optimalManipEquilibrium_linearlySmoothedCutoff`,
  `Papers.arxiv_2504_21156.exists_optimalManipRule_linearlySmoothedCutoff`:
  Theorem 2(a): existence of an optimal linearly smoothed cutoff rule with cutoff
  `X⋆ ∈ (γ⋆, γ⋆ + (1 - C_0) / c_m)`.
* `Papers.arxiv_2504_21156.optimalManipEquilibrium_ae_condLoss_eq`,
  `Papers.arxiv_2504_21156.optimalManipRule_ae_eq_linearlySmoothedCutoff`,
  `Papers.arxiv_2504_21156.eq_cutoff_of_ae_eq_linearlySmoothedCutoff`,
  `Papers.arxiv_2504_21156.optimalManipRule_unique_cutoff_ae_eq`:
  Theorem 2(b): every optimal publication rule agrees a.e. on `X ≥ 0` with a unique linearly
  smoothed cutoff rule whenever it exceeds `C_0` and is at most `C_0` otherwise.
* `Papers.arxiv_2504_21156.prop_non_surprisingPublish`,
  `Papers.arxiv_2504_21156.prop_surprisingNotPublish`,
  `Papers.arxiv_2504_21156.prop_surprisingNotPublish_active`,
  `Papers.arxiv_2504_21156.prop_manipulation_equilibrium`,
  `Papers.arxiv_2504_21156.prop_manipulation_equilibrium_of_cutoff`,
  `Papers.arxiv_2504_21156.prop_bunching_equilibrium`,
  `Papers.arxiv_2504_21156.prop_bunching_equilibrium_of_cutoff`:
  Propositions 6–9 (`main_arxiv.tex:1069–1108`), including the active-design witness and
  cutoff-parameterized forms.
* `Papers.arxiv_2504_21156.errata_eq6_argmax_refutes_theorem2`,
  `Papers.arxiv_2504_21156.exists_optimalManipEquilibrium_pos_fixedCost_witness`:
  counterexample refuting the literal `\argmax` print in Equation (6) (`main_arxiv.tex:982`) and
  positive fixed-cost joint non-vacuity witness for Setting 2 and Theorem 2.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2504.21156v2`):
  Section 4.1–4.2 and
  Appendix B.1–B.2 (`main_arxiv.tex:2240–2404`).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2504_21156

public section

private lemma typeVar_pos'' {η : ℝ} (hη : 0 < η) (S : ℝ≥0) :
    (0 : ℝ) < (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2 : ℝ≥0) := by
  change 0 < η ^ 2 + (S : ℝ) ^ 2; positivity

private lemma typeVar_ne_zero'' {η : ℝ} (hη : 0 < η) (S : ℝ≥0) :
    (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2 : ℝ≥0) ≠ 0 := by
  exact_mod_cast (typeVar_pos'' hη S).ne'

private lemma gammaStar_pos_of_pos'' {η c_a : ℝ} (hη : 0 < η) (hca : 0 < c_a) (S : ℝ≥0) :
    0 < gammaStar η c_a S := by
  rw [gammaStar_def]
  have : 0 < ((S : ℝ) ^ 2 + η ^ 2) / η ^ 2 := by positivity
  exact mul_pos this (Real.sqrt_pos.mpr hca)

/-! ### Section 1: Theorem 2 -/

/-- Theorem 2(a) (`\label{thm:optimal_assymetric_info}`, equilibrium form): in Setting 2, there
exists an interior cutoff `xStar ∈ (gammaStar η c_a S, gammaStar η c_a S + (1 - C_0) / c_m)`
(parametrized via `uStar ∈ (0, 1 - C_0)`) such that `(linearlySmoothedCutoff xStar c_m,
smoothedCutoffBestResponse η c_a c_m C_0 S uStar)` is an optimal manipulation equilibrium. -/
theorem exists_optimalManipEquilibrium_linearlySmoothedCutoff {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0) :
    ∃ uStar ∈ Set.Ioo 0 (1 - C_0),
      let xStar := gammaStar η c_a S + (1 - C_0 - uStar) / c_m
      xStar ∈ Set.Ioo (gammaStar η c_a S) (gammaStar η c_a S + (1 - C_0) / c_m) ∧
        IsOptimalManipEquilibrium η c_a c_m C_0 S
          (linearlySmoothedCutoff xStar c_m)
          (smoothedCutoffBestResponse η c_a c_m C_0 S uStar) := by
  have hset' := hset; rw [inManipSetting_def] at hset'
  rcases hset' with ⟨hη, hca, hcm, hC0, hC1⟩
  obtain ⟨uStar, hu_mem, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by linarith : (0 : ℝ) ≤ 1 - C_0))
    (continuousOn_smoothedCutoffExpectedLoss hset S)
  have hu_ioo := mem_Ioo_of_isMinOn_smoothedCutoffExpectedLoss hset S hu_mem hmin
  refine ⟨uStar, hu_ioo, ?_, ?_⟩
  · exact ⟨by linarith [div_pos (by linarith [hu_ioo.2] : 0 < 1 - C_0 - uStar) hcm],
      by
        have : (1 - C_0 - uStar) / c_m < (1 - C_0) / c_m :=
          div_lt_div_of_pos_right (by linarith [hu_ioo.1]) hcm
        linarith⟩
  · rw [isOptimalManipEquilibrium_def]
    refine ⟨isPublicationRule_linearlySmoothedCutoff hcm,
      isPlannerPreferredBestResponse_smoothedCutoff hset S hu_mem, fun q τ hq hτ ↦ ?_⟩
    have hhalf := expectedManipLoss_ge_half_sum hset S hq hτ
    dsimp only at hhalf
    have huP : indirectUtility c_m C_0 q (gammaStar η c_a S) ∈ Set.Icc 0 (1 - C_0) :=
      indirectUtility_mem_Icc hcm hC1 hq _
    have huM : indirectUtility c_m C_0 q (-gammaStar η c_a S) ∈ Set.Icc 0 (1 - C_0) :=
      indirectUtility_mem_Icc hcm hC1 hq _
    have h1 : smoothedCutoffExpectedLoss η c_a c_m C_0 S uStar ≤
        smoothedCutoffExpectedLoss η c_a c_m C_0 S
          (indirectUtility c_m C_0 q (gammaStar η c_a S)) := hmin huP
    have h2 : smoothedCutoffExpectedLoss η c_a c_m C_0 S uStar ≤
        smoothedCutoffExpectedLoss η c_a c_m C_0 S
          (indirectUtility c_m C_0 q (-gammaStar η c_a S)) := hmin huM
    rw [← smoothedCutoffExpectedLoss_def]
    linarith [hhalf.2.2]

/-- Theorem 2(a) (`\label{thm:optimal_assymetric_info}`, rule form, `main_arxiv.tex:1006–1010`):
in Setting 2, there exists `xStar ∈ (gammaStar η c_a S, gammaStar η c_a S + (1 - C_0) / c_m)` such
that `linearlySmoothedCutoff xStar c_m` is an optimal publication rule. -/
theorem exists_optimalManipRule_linearlySmoothedCutoff {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0) :
    ∃ xStar ∈ Set.Ioo (gammaStar η c_a S) (gammaStar η c_a S + (1 - C_0) / c_m),
      IsOptimalManipRule η c_a c_m C_0 S (linearlySmoothedCutoff xStar c_m) := by
  obtain ⟨uStar, _, hx_mem, hopt⟩ :=
    exists_optimalManipEquilibrium_linearlySmoothedCutoff hset S
  exact ⟨_, hx_mem, (isOptimalManipRule_def _ _ _ _ _ _).mpr ⟨_, hopt⟩⟩

/-- Structural characterization of every optimal manipulation equilibrium `(p, σ)`: letting
`uStar = indirectUtility c_m C_0 p (gammaStar η c_a S)` and
`xStar = gammaStar η c_a S + (1 - C_0 - uStar) / c_m`, we have `uStar ∈ (0, 1 - C_0)`,
`xStar ∈ (gammaStar η c_a S, gammaStar η c_a S + (1 - C_0) / c_m)`, and for Lebesgue-almost every
`y > 0`, `σ y` achieves `indirectUtility c_m C_0 p y` and the exact conditional planner loss of
`linearlySmoothedCutoff xStar c_m`. -/
theorem optimalManipEquilibrium_ae_condLoss_eq {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0)
    {p : ℝ → ℝ} {σ : ℝ → Option ℝ}
    (hopt : IsOptimalManipEquilibrium η c_a c_m C_0 S p σ) :
    let uStar := indirectUtility c_m C_0 p (gammaStar η c_a S)
    let xStar := gammaStar η c_a S + (1 - C_0 - uStar) / c_m
    uStar ∈ Set.Ioo 0 (1 - C_0) ∧
      xStar ∈ Set.Ioo (gammaStar η c_a S) (gammaStar η c_a S + (1 - C_0) / c_m) ∧
      (∀ᵐ y ∂volume, 0 < y →
        manipResearcherPayoff c_m C_0 p y (σ y) = indirectUtility c_m C_0 p y ∧
        manipCondLoss η c_a S p y (σ y) =
          manipCondLoss η c_a S (linearlySmoothedCutoff xStar c_m) y
            (smoothedCutoffBestResponse η c_a c_m C_0 S uStar y)) := by
  have hset' := hset; rw [inManipSetting_def] at hset'
  rcases hset' with ⟨hη, hca, hcm, hC0, hC1⟩
  rw [isOptimalManipEquilibrium_def] at hopt
  rcases hopt with ⟨hp, hσ, hmin_all⟩
  intro uStar xStar
  let uMinus := indirectUtility c_m C_0 p (-gammaStar η c_a S)
  have huStar_mem : uStar ∈ Set.Icc 0 (1 - C_0) := indirectUtility_mem_Icc hcm hC1 hp _
  have huMinus_mem : uMinus ∈ Set.Icc 0 (1 - C_0) := indirectUtility_mem_Icc hcm hC1 hp _
  have hhalf := expectedManipLoss_ge_half_sum hset S hp hσ
  dsimp only at hhalf
  have hopt_le_all : ∀ u ∈ Set.Icc 0 (1 - C_0),
      expectedManipLoss η c_a S p σ ≤ smoothedCutoffExpectedLoss η c_a c_m C_0 S u := fun u hu ↦ by
    rw [smoothedCutoffExpectedLoss_def]
    exact hmin_all _ _ (isPublicationRule_linearlySmoothedCutoff hcm)
      (isPlannerPreferredBestResponse_smoothedCutoff hset S hu)
  have hmin_uPlus : IsMinOn (smoothedCutoffExpectedLoss η c_a c_m C_0 S)
      (Set.Icc 0 (1 - C_0)) uStar := by
    rw [isMinOn_iff]
    intro u hu
    have h1 := hopt_le_all u hu
    have h2 := hopt_le_all uMinus huMinus_mem
    have h3 : (smoothedCutoffExpectedLoss η c_a c_m C_0 S uStar +
        smoothedCutoffExpectedLoss η c_a c_m C_0 S uMinus) / 2 ≤
        expectedManipLoss η c_a S p σ := hhalf.2.2
    linarith
  have huStar_ioo := mem_Ioo_of_isMinOn_smoothedCutoffExpectedLoss hset S huStar_mem hmin_uPlus
  have hx_ioo : xStar ∈ Set.Ioo (gammaStar η c_a S) (gammaStar η c_a S + (1 - C_0) / c_m) := by
    refine ⟨by linarith [div_pos (by linarith [huStar_ioo.2] : 0 < 1 - C_0 - uStar) hcm], ?_⟩
    have : (1 - C_0 - uStar) / c_m < (1 - C_0) / c_m :=
      div_lt_div_of_pos_right (by linarith [huStar_ioo.1]) hcm
    linarith
  let μY := gaussianReal 0 (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2)
  have hint_p := integrable_manipCondLoss_of_bestResponse hset S hp hσ
  have heq_pos : ∫ y in Set.Ioi (0 : ℝ), manipCondLoss η c_a S p y (σ y) ∂μY =
      smoothedCutoffExpectedLoss η c_a c_m C_0 S uStar / 2 := by
    have h1 := hopt_le_all uStar huStar_mem
    have h2 := hopt_le_all uMinus huMinus_mem
    have htot : expectedManipLoss η c_a S p σ =
        (∫ y in Set.Iio (0 : ℝ), manipCondLoss η c_a S p y (σ y) ∂μY) +
          ∫ y in Set.Ioi (0 : ℝ), manipCondLoss η c_a S p y (σ y) ∂μY := by
      rw [expectedManipLoss_eq_integral_manipCondLoss hη hcm S hp hσ]
      have hae := gaussianReal_Iio_union_Ioi_ae_eq_univ (typeVar_ne_zero'' hη S)
      rw [← setIntegral_univ, ← setIntegral_congr_set hae,
        setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2)
          measurableSet_Ioi hint_p.integrableOn hint_p.integrableOn]
    have hp1 : smoothedCutoffExpectedLoss η c_a c_m C_0 S uStar / 2 ≤
        ∫ y in Set.Ioi (0 : ℝ), manipCondLoss η c_a S p y (σ y) ∂μY := hhalf.1
    have hp2 : smoothedCutoffExpectedLoss η c_a c_m C_0 S uMinus / 2 ≤
        ∫ y in Set.Iio (0 : ℝ), manipCondLoss η c_a S p y (σ y) ∂μY := hhalf.2.1
    linarith
  have hσ_def := hσ; rw [isPlannerPreferredBestResponse_def] at hσ_def
  have hint_s := integrable_manipCondLoss_of_bestResponse hset S
    (isPublicationRule_linearlySmoothedCutoff hcm)
    (isPlannerPreferredBestResponse_smoothedCutoff hset S huStar_mem)
  have hle_ae_μ : ∀ᵐ y ∂(μY.restrict (Set.Ioi (0 : ℝ))),
      manipCondLoss η c_a S (linearlySmoothedCutoff xStar c_m) y
          (smoothedCutoffBestResponse η c_a c_m C_0 S uStar y) ≤
        manipCondLoss η c_a S p y (σ y) := by
    have hμ_ae := (gaussianReal_absolutelyContinuous 0 (typeVar_ne_zero'' hη S)) hσ_def.2.1
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hμ_ae] with y hy hy_pos
    exact (smoothedCutoff_condLoss_le hset S hp rfl hy_pos
      ((manipResearcherPayoff_eq_indirectUtility_iff hcm hp y (σ y)).mpr hy)).1
  have heq_ae_μ : (fun y ↦ manipCondLoss η c_a S (linearlySmoothedCutoff xStar c_m) y
        (smoothedCutoffBestResponse η c_a c_m C_0 S uStar y)) =ᵐ[μY.restrict (Set.Ioi (0 : ℝ))]
      fun y ↦ manipCondLoss η c_a S p y (σ y) := by
    refine (integral_eq_iff_of_ae_le hint_s.integrableOn hint_p.integrableOn hle_ae_μ).mp ?_
    rw [smoothedCutoff_half_integral hset S huStar_mem, heq_pos]
  have hvol_ac : volume ≪ μY := by
    rw [Measure.AbsolutelyContinuous]
    intro s hs
    dsimp only [μY] at hs
    rw [gaussianReal_of_var_ne_zero 0 (typeVar_ne_zero'' hη S)] at hs
    have hpos : ∀ᵐ x ∂volume, gaussianPDF 0 (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2) x ≠ 0 :=
      Eventually.of_forall fun x ↦ (gaussianPDF_pos 0 (typeVar_ne_zero'' hη S) x).ne'
    exact withDensity_absolutelyContinuous' (measurable_gaussianPDF 0 _).aemeasurable hpos hs
  have heq_ae_vol : ∀ᵐ y ∂volume, 0 < y →
      manipCondLoss η c_a S p y (σ y) =
        manipCondLoss η c_a S (linearlySmoothedCutoff xStar c_m) y
          (smoothedCutoffBestResponse η c_a c_m C_0 S uStar y) := by
    have h1 : ∀ᵐ y ∂μY, 0 < y →
        manipCondLoss η c_a S p y (σ y) =
          manipCondLoss η c_a S (linearlySmoothedCutoff xStar c_m) y
            (smoothedCutoffBestResponse η c_a c_m C_0 S uStar y) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi] at heq_ae_μ
      filter_upwards [heq_ae_μ] with y hy hy_pos using (hy hy_pos).symm
    exact hvol_ac h1
  refine ⟨huStar_ioo, hx_ioo, ?_⟩
  filter_upwards [hσ_def.2.1, heq_ae_vol] with y hy_max hy_loss hy_pos
  exact ⟨(manipResearcherPayoff_eq_indirectUtility_iff hcm hp y (σ y)).mpr hy_max, hy_loss hy_pos⟩

private lemma linearlySmoothedCutoff_reparam {η c_a c_m C_0 uStar : ℝ} {S : ℝ≥0}
    (hcm : 0 < c_m) {x : ℝ} (hx : 0 ≤ x) :
    linearlySmoothedCutoff (gammaStar η c_a S + (1 - C_0 - uStar) / c_m) c_m x =
      max 0 (min 1 (uStar + C_0 + c_m * (x - gammaStar η c_a S))) := by
  set γ := gammaStar η c_a S
  set xStar := γ + (1 - C_0 - uStar) / c_m
  rw [linearlySmoothedCutoff_def, abs_of_nonneg hx]
  have hsub : xStar - 1 / c_m = γ - (uStar + C_0) / c_m := by
    dsimp [xStar]; field_simp [hcm.ne']; ring
  have hlin : 1 - c_m * (xStar - x) = uStar + C_0 + c_m * (x - γ) := by
    dsimp [xStar]; field_simp [hcm.ne']; ring
  split_ifs with h1 h2
  · have hle0 : uStar + C_0 + c_m * (x - γ) ≤ 0 := by
      rw [hsub] at h1
      have := mul_le_mul_of_nonneg_left (by linarith : x - γ ≤ -((uStar + C_0) / c_m)) hcm.le
      field_simp [hcm.ne'] at this; linarith
    rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
  · push Not at h1
    rw [hlin]
    have hgt0 : 0 < uStar + C_0 + c_m * (x - γ) := by
      rw [hsub] at h1
      have := mul_lt_mul_of_pos_left (by linarith : -((uStar + C_0) / c_m) < x - γ) hcm
      field_simp [hcm.ne'] at this; linarith
    have hlt1 : uStar + C_0 + c_m * (x - γ) < 1 := by
      have := mul_lt_mul_of_pos_left (by linarith : x - γ < (1 - C_0 - uStar) / c_m) hcm
      field_simp [hcm.ne'] at this; linarith
    rw [min_eq_right hlt1.le, max_eq_right hgt0.le]
  · push Not at h2
    have hge1 : 1 ≤ uStar + C_0 + c_m * (x - γ) := by
      have := mul_le_mul_of_nonneg_left (by linarith : (1 - C_0 - uStar) / c_m ≤ x - γ) hcm.le
      field_simp [hcm.ne'] at this; linarith
    rw [min_eq_left hge1, max_eq_right zero_le_one]

private lemma reportedMap_lipschitzOn {η c_a c_m C_0 uStar y₁ : ℝ} {S : ℝ≥0}
    (hη : 0 < η) (hca : 0 < c_a) (hcm : 0 < c_m) (hC0 : 0 ≤ C_0)
    (hu_ioo : uStar ∈ Set.Ioo 0 (1 - C_0))
    (hy₁_le : y₁ ≤ gammaStar η c_a S + (1 - C_0 - uStar) / c_m) :
    let γ := gammaStar η c_a S
    let vFun : ℝ → ℝ := fun y ↦ uStar + C_0 + c_m * (y - γ)
    let qFun : ℝ → ℝ := fun y ↦ (2 * vFun y + √(vFun y ^ 2 + 3 * c_m ^ 2 * (y ^ 2 - γ ^ 2))) / 3
    let gFun : ℝ → ℝ := fun y ↦ γ + (qFun y - uStar - C_0) / c_m
    ∃ K : ℝ≥0, LipschitzOnWith K gFun (Set.Icc γ y₁) := by
  intro γ vFun qFun gFun
  have hv_min : 0 < uStar + C_0 := by linarith [hu_ioo.1]
  have hγ_pos : 0 < γ := gammaStar_pos_of_pos'' hη hca S
  set xStar := γ + (1 - C_0 - uStar) / c_m
  have hxStar_pos : 0 < xStar := by
    have : 0 < (1 - C_0 - uStar) / c_m := div_pos (by linarith [hu_ioo.2]) hcm
    dsimp [xStar]; linarith
  let M_rad := (c_m * (1 + 3 * c_m * xStar)) / (uStar + C_0)
  have hM_nn : 0 ≤ M_rad := by dsimp [M_rad]; positivity
  let L_g := (2 * c_m + M_rad) / (3 * c_m)
  have hL_nn : 0 ≤ L_g := by dsimp [L_g]; positivity
  refine ⟨Real.toNNReal L_g, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro a ha b hb
  simp only [Real.dist_eq, Real.coe_toNNReal L_g hL_nn]
  have hrad_ge : ∀ z ∈ Set.Icc γ y₁,
      uStar + C_0 ≤ √(vFun z ^ 2 + 3 * c_m ^ 2 * (z ^ 2 - γ ^ 2)) := by
    intro z hz
    have hvz : uStar + C_0 ≤ vFun z := by dsimp [vFun]; nlinarith [hz.1]
    have hz_sq : γ ^ 2 ≤ z ^ 2 := by nlinarith [hz.1]
    have hrad_ge_sq : (uStar + C_0) ^ 2 ≤ vFun z ^ 2 + 3 * c_m ^ 2 * (z ^ 2 - γ ^ 2) := by
      have h1 : (uStar + C_0) ^ 2 ≤ vFun z ^ 2 := by nlinarith
      have h2 : 0 ≤ 3 * c_m ^ 2 * (z ^ 2 - γ ^ 2) := by positivity
      linarith
    calc uStar + C_0 = √((uStar + C_0) ^ 2) := (Real.sqrt_sq hv_min.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt hrad_ge_sq
  have hv_le1 : ∀ z ∈ Set.Icc γ y₁, vFun z ≤ 1 := by
    intro z hz
    have hzx : z ≤ xStar := hz.2.trans hy₁_le
    have := mul_le_mul_of_nonneg_left (by linarith : z - γ ≤ (1 - C_0 - uStar) / c_m) hcm.le
    field_simp [hcm.ne'] at this; dsimp [vFun]; linarith
  have hsqrt_lip : |√(vFun a ^ 2 + 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2)) -
      √(vFun b ^ 2 + 3 * c_m ^ 2 * (b ^ 2 - γ ^ 2))| ≤ M_rad * |a - b| := by
    set Ra := √(vFun a ^ 2 + 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2))
    set Rb := √(vFun b ^ 2 + 3 * c_m ^ 2 * (b ^ 2 - γ ^ 2))
    have hRa : uStar + C_0 ≤ Ra := hrad_ge a ha
    have hRb : uStar + C_0 ≤ Rb := hrad_ge b hb
    have hsum_pos : 0 < Ra + Rb := by linarith
    have ha_sq : γ ^ 2 ≤ a ^ 2 := by nlinarith [ha.1]
    have hb_sq : γ ^ 2 ≤ b ^ 2 := by nlinarith [hb.1]
    have hprod : (Ra - Rb) * (Ra + Rb) =
        (vFun a - vFun b) * (vFun a + vFun b) + 3 * c_m ^ 2 * ((a - b) * (a + b)) := by
      have hRa2 : Ra ^ 2 = vFun a ^ 2 + 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2) :=
        Real.sq_sqrt (by positivity)
      have hRb2 : Rb ^ 2 = vFun b ^ 2 + 3 * c_m ^ 2 * (b ^ 2 - γ ^ 2) :=
        Real.sq_sqrt (by positivity)
      nlinarith
    have habs_eq : |Ra - Rb| * (Ra + Rb) =
        |(vFun a - vFun b) * (vFun a + vFun b) + 3 * c_m ^ 2 * ((a - b) * (a + b))| := by
      rw [← abs_of_pos hsum_pos, ← abs_mul, hprod]
    have hdv : vFun a - vFun b = c_m * (a - b) := by dsimp [vFun]; ring
    have hv_sum : |vFun a + vFun b| ≤ 2 := by
      have hva0 : 0 ≤ vFun a := by dsimp [vFun]; nlinarith [ha.1, hu_ioo.1]
      have hvb0 : 0 ≤ vFun b := by dsimp [vFun]; nlinarith [hb.1, hu_ioo.1]
      rw [abs_of_nonneg (by linarith)]; linarith [hv_le1 a ha, hv_le1 b hb]
    have hab_sum : |a + b| ≤ 2 * xStar := by
      rw [abs_of_nonneg (by linarith [ha.1, hb.1])]
      linarith [ha.2.trans hy₁_le, hb.2.trans hy₁_le]
    have hrhs : |(vFun a - vFun b) * (vFun a + vFun b) + 3 * c_m ^ 2 * ((a - b) * (a + b))| ≤
        2 * c_m * (1 + 3 * c_m * xStar) * |a - b| := by
      calc |(vFun a - vFun b) * (vFun a + vFun b) + 3 * c_m ^ 2 * ((a - b) * (a + b))|
          ≤ |(vFun a - vFun b) * (vFun a + vFun b)| + |3 * c_m ^ 2 * ((a - b) * (a + b))| :=
            abs_add_le _ _
        _ = c_m * |a - b| * |vFun a + vFun b| + 3 * c_m ^ 2 * (|a - b| * |a + b|) := by
            rw [hdv, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hcm,
              abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (sq_pos_of_pos hcm), abs_mul]
        _ ≤ c_m * |a - b| * 2 + 3 * c_m ^ 2 * (|a - b| * (2 * xStar)) := by
            gcongr
        _ = 2 * c_m * (1 + 3 * c_m * xStar) * |a - b| := by ring
    have hden : 2 * (uStar + C_0) ≤ Ra + Rb := by linarith
    have hstep : |Ra - Rb| * (2 * (uStar + C_0)) ≤
        2 * c_m * (1 + 3 * c_m * xStar) * |a - b| :=
      (mul_le_mul_of_nonneg_left hden (abs_nonneg _)).trans (habs_eq.le.trans hrhs)
    dsimp [M_rad]
    rw [div_mul_eq_mul_div, le_div_iff₀ hv_min]; linarith
  have hg_diff : gFun a - gFun b = (qFun a - qFun b) / c_m := by dsimp [gFun]; ring
  rw [hg_diff, abs_div, abs_of_pos hcm]
  have hq_diff : |qFun a - qFun b| ≤ (2 * c_m + M_rad) / 3 * |a - b| := by
    have h1 : qFun a - qFun b =
        (2 * (vFun a - vFun b) +
          (√(vFun a ^ 2 + 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2)) -
            √(vFun b ^ 2 + 3 * c_m ^ 2 * (b ^ 2 - γ ^ 2)))) / 3 := by dsimp [qFun]; ring
    rw [h1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hdv : |2 * (vFun a - vFun b)| = 2 * c_m * |a - b| := by
      rw [show 2 * (vFun a - vFun b) = 2 * c_m * (a - b) by dsimp [vFun]; ring,
        abs_mul, abs_of_pos (by positivity)]
    have htri := abs_add_le (2 * (vFun a - vFun b))
      (√(vFun a ^ 2 + 3 * c_m ^ 2 * (a ^ 2 - γ ^ 2)) -
        √(vFun b ^ 2 + 3 * c_m ^ 2 * (b ^ 2 - γ ^ 2)))
    rw [hdv] at htri
    linarith
  have hdiv_le : |qFun a - qFun b| / c_m ≤ ((2 * c_m + M_rad) / 3 * |a - b|) / c_m :=
    div_le_div_of_nonneg_right hq_diff hcm.le
  calc |qFun a - qFun b| / c_m
      ≤ ((2 * c_m + M_rad) / 3 * |a - b|) / c_m := hdiv_le
    _ = L_g * |a - b| := by dsimp [L_g]; field_simp [hcm.ne']

private lemma ae_eq_linearlySmoothedCutoff_on_Ioo {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0)
    {p : ℝ → ℝ} {σ : ℝ → Option ℝ} (hp : IsPublicationRule p)
    (hu_ioo : indirectUtility c_m C_0 p (gammaStar η c_a S) ∈ Set.Ioo 0 (1 - C_0))
    (hae_cond : ∀ᵐ y ∂volume, 0 < y →
      manipResearcherPayoff c_m C_0 p y (σ y) = indirectUtility c_m C_0 p y ∧
      manipCondLoss η c_a S p y (σ y) =
        manipCondLoss η c_a S
          (linearlySmoothedCutoff
            (gammaStar η c_a S + (1 - C_0 - indirectUtility c_m C_0 p (gammaStar η c_a S)) / c_m)
            c_m) y
          (smoothedCutoffBestResponse η c_a c_m C_0 S
            (indirectUtility c_m C_0 p (gammaStar η c_a S)) y)) :
    let uStar := indirectUtility c_m C_0 p (gammaStar η c_a S)
    let xStar := gammaStar η c_a S + (1 - C_0 - uStar) / c_m
    ∀ᵐ x ∂volume, x ∈ Set.Ioo (gammaStar η c_a S) xStar →
      p x = linearlySmoothedCutoff xStar c_m x := by
  have hset' := hset; rw [inManipSetting_def] at hset'
  rcases hset' with ⟨hη, hca, hcm, hC0, _⟩
  intro uStar xStar
  set γ := gammaStar η c_a S
  have hγ_pos : 0 < γ := gammaStar_pos_of_pos'' hη hca S
  have hx_gt_γ : γ < xStar := by
    have : 0 < (1 - C_0 - uStar) / c_m := div_pos (by linarith [hu_ioo.2]) hcm
    dsimp [xStar]; linarith
  let vFun : ℝ → ℝ := fun y ↦ uStar + C_0 + c_m * (y - γ)
  let qFun : ℝ → ℝ := fun y ↦
    (2 * vFun y + √(vFun y ^ 2 + 3 * c_m ^ 2 * (y ^ 2 - γ ^ 2))) / 3
  let gFun : ℝ → ℝ := fun y ↦ γ + (qFun y - uStar - C_0) / c_m
  have hq_cont : ContinuousOn qFun (Set.Icc γ xStar) := by
    have hrad : ContinuousOn (fun y ↦ vFun y ^ 2 + 3 * c_m ^ 2 * (y ^ 2 - γ ^ 2))
        (Set.Icc γ xStar) := by fun_prop
    exact (((continuousOn_const.mul (by fun_prop : ContinuousOn vFun (Set.Icc γ xStar))).add
      hrad.sqrt).div_const 3)
  have hq_γ : qFun γ = uStar + C_0 := by
    have hpos : 0 ≤ uStar + C_0 := by linarith [hu_ioo.1]
    simp only [qFun, vFun, sub_self, mul_zero, add_zero, Real.sqrt_sq hpos]
    ring
  have hq_xStar : 1 < qFun xStar := by
    have hvx : vFun xStar = 1 := by dsimp [vFun, xStar]; field_simp [hcm.ne']; ring
    have hsq : γ ^ 2 < xStar ^ 2 := by nlinarith
    have hrad : 1 < √(1 + 3 * c_m ^ 2 * (xStar ^ 2 - γ ^ 2)) := by
      have hterm : 0 < 3 * c_m ^ 2 * (xStar ^ 2 - γ ^ 2) := by
        have : 0 < xStar ^ 2 - γ ^ 2 := sub_pos.mpr hsq
        positivity
      calc (1 : ℝ) = √1 := Real.sqrt_one.symm
        _ < _ := Real.sqrt_lt_sqrt zero_le_one (by linarith)
    have hq_eq : qFun xStar = (2 + √(1 + 3 * c_m ^ 2 * (xStar ^ 2 - γ ^ 2))) / 3 := by
      dsimp only [qFun]; rw [hvx]; norm_num
    rw [hq_eq]; linarith
  have hq_strictMono : StrictMonoOn qFun (Set.Icc γ xStar) := by
    intro y₁ hy₁ y₂ hy₂ hlt
    have hv1_pos : 0 < vFun y₁ := by
      have : 0 ≤ c_m * (y₁ - γ) := mul_nonneg hcm.le (by linarith [hy₁.1])
      dsimp [vFun]; linarith [hu_ioo.1]
    have hv_lt : vFun y₁ < vFun y₂ := by dsimp [vFun]; nlinarith
    have hsq1 : γ ^ 2 ≤ y₁ ^ 2 := by nlinarith [hy₁.1]
    have hsq12 : y₁ ^ 2 < y₂ ^ 2 := by nlinarith [hy₁.1]
    have hrad_nn : 0 ≤ vFun y₁ ^ 2 + 3 * c_m ^ 2 * (y₁ ^ 2 - γ ^ 2) := by
      have : 0 ≤ y₁ ^ 2 - γ ^ 2 := sub_nonneg.mpr hsq1; positivity
    have hrad_lt : vFun y₁ ^ 2 + 3 * c_m ^ 2 * (y₁ ^ 2 - γ ^ 2) <
        vFun y₂ ^ 2 + 3 * c_m ^ 2 * (y₂ ^ 2 - γ ^ 2) := by
      have hv_sq : vFun y₁ ^ 2 < vFun y₂ ^ 2 := by nlinarith
      have hdiff : 3 * c_m ^ 2 * (y₁ ^ 2 - γ ^ 2) < 3 * c_m ^ 2 * (y₂ ^ 2 - γ ^ 2) :=
        mul_lt_mul_of_pos_left (by linarith) (by positivity)
      linarith
    have hsqrt_lt := Real.sqrt_lt_sqrt hrad_nn hrad_lt
    dsimp only [qFun]; linarith
  have h1_mem : (1 : ℝ) ∈ Set.Icc (qFun γ) (qFun xStar) :=
    ⟨by rw [hq_γ]; linarith [hu_ioo.2], hq_xStar.le⟩
  obtain ⟨y₁, hy₁_mem, hy₁_eq⟩ := intermediate_value_Icc hx_gt_γ.le hq_cont h1_mem
  have hy₁_gt : γ < y₁ := lt_of_le_of_ne hy₁_mem.1 fun h ↦ by
    rw [← h, hq_γ] at hy₁_eq; linarith [hu_ioo.2]
  have hy₁_lt : y₁ < xStar := lt_of_le_of_ne hy₁_mem.2 fun h ↦ by
    rw [h] at hy₁_eq; linarith
  obtain ⟨K, hK_lip⟩ := reportedMap_lipschitzOn hη hca hcm hC0 hu_ioo hy₁_lt.le
  let BadY : Set ℝ := {y ∈ Set.Ioo γ y₁ |
    ¬ (manipResearcherPayoff c_m C_0 p y (σ y) = indirectUtility c_m C_0 p y ∧
      manipCondLoss η c_a S p y (σ y) =
        manipCondLoss η c_a S (linearlySmoothedCutoff xStar c_m) y
          (smoothedCutoffBestResponse η c_a c_m C_0 S uStar y))}
  have hBadY_null : volume BadY = 0 := by
    have hsub : BadY ⊆ {y : ℝ | ¬ (0 < y →
        manipResearcherPayoff c_m C_0 p y (σ y) = indirectUtility c_m C_0 p y ∧
        manipCondLoss η c_a S p y (σ y) =
          manipCondLoss η c_a S (linearlySmoothedCutoff xStar c_m) y
            (smoothedCutoffBestResponse η c_a c_m C_0 S uStar y))} := by
      intro y hy hok
      exact hy.2 (hok (hγ_pos.trans hy.1.1))
    exact measure_mono_null hsub (ae_iff.mp hae_cond)
  have hImg_null : volume (gFun '' BadY) = 0 := by
    have hsub_Icc : BadY ⊆ Set.Icc γ y₁ := fun y hy ↦ ⟨hy.1.1.le, hy.1.2.le⟩
    have hle := (hK_lip.mono hsub_Icc).hausdorffMeasure_image_le (d := 1) zero_le_one
    rw [MeasureTheory.hausdorffMeasure_real, hBadY_null, mul_zero] at hle
    exact le_antisymm hle bot_le
  have hsub_x : {x ∈ Set.Ioo γ xStar | p x ≠ linearlySmoothedCutoff xStar c_m x} ⊆
      gFun '' BadY := by
    intro x hx
    have hq_target : uStar + C_0 + c_m * (x - γ) ∈ Set.Icc (qFun γ) (qFun y₁) := by
      rw [hq_γ, hy₁_eq]
      refine ⟨by nlinarith [hx.1.1], ?_⟩
      have := mul_le_mul_of_nonneg_left (by linarith [hx.1.2] : x - γ ≤ (1 - C_0 - uStar) / c_m)
        hcm.le
      field_simp [hcm.ne'] at this; linarith
    obtain ⟨y, hy_mem, hqy_eq⟩ := intermediate_value_Icc hy₁_gt.le
      (hq_cont.mono (Set.Icc_subset_Icc_right hy₁_lt.le)) hq_target
    have hy_gt : γ < y := lt_of_le_of_ne hy_mem.1 fun h ↦ by
      rw [← h, hq_γ] at hqy_eq; nlinarith [hx.1.1]
    have hy_lt : y < y₁ := lt_of_le_of_ne hy_mem.2 fun h ↦ by
      rw [h, hy₁_eq] at hqy_eq
      have := mul_lt_mul_of_pos_left (by linarith [hx.1.2] : x - γ < (1 - C_0 - uStar) / c_m) hcm
      field_simp [hcm.ne'] at this; linarith
    have hg_eq_x : gFun y = x := by
      dsimp [gFun]; rw [hqy_eq]; field_simp [hcm.ne']; ring
    refine ⟨y, ⟨⟨hy_gt, hy_lt⟩, fun hgood ↦ hx.2 ?_⟩, hg_eq_x⟩
    have hopt_y := eq_optManip_of_condLoss_eq_smoothedCutoff_Ioo hset S hp rfl
      ⟨hy_gt, hy_lt.trans hy₁_lt⟩ hgood.1 hgood.2
    have hqy_lt1 : qFun y < 1 := by
      rw [← hy₁_eq]; exact hq_strictMono ⟨hy_gt.le, hy_lt.le.trans hy₁_lt.le⟩ hy₁_mem hy_lt
    have hopt_p_eq : optManipPubProb η c_a c_m S y (vFun y) = qFun y := by
      rw [optManipPubProb_def, ite_eq_right (not_le.mpr (by
        rw [abs_of_pos (hγ_pos.trans hy_gt)]; exact hy_gt))]
      exact min_eq_right hqy_lt1.le
    have hy_plus_b : y + optManipBias η c_a c_m S y (vFun y) = x := by
      rw [optManipBias_def, hopt_p_eq, hqy_eq]
      dsimp [vFun]; field_simp [hcm.ne']; ring
    have hpx : p x = qFun y := by
      have := hopt_y.2
      rw [hy_plus_b, hopt_p_eq] at this; exact this
    rw [hpx, hqy_eq, linearlySmoothedCutoff_reparam hcm (hγ_pos.le.trans hx.1.1.le)]
    have hlt1 : uStar + C_0 + c_m * (x - γ) < 1 := by linarith
    have hgt0 : 0 < uStar + C_0 + c_m * (x - γ) := by nlinarith [hu_ioo.1, hx.1.1]
    rw [min_eq_right hlt1.le, max_eq_right hgt0.le]
  have hnull_x : volume {x ∈ Set.Ioo γ xStar | p x ≠ linearlySmoothedCutoff xStar c_m x} = 0 :=
    measure_mono_null hsub_x hImg_null
  rw [ae_iff]
  refine measure_mono_null ?_ hnull_x
  intro x hx; simp only [Set.mem_ofPred_eq, not_imp] at hx ⊢; exact hx

/-- Theorem 2(b) (`\label{thm:optimal_assymetric_info}`, `main_arxiv.tex:1011`): for every optimal
publication rule `p`, there exists `xStar ∈ (gammaStar η c_a S, gammaStar η c_a S + (1 - C_0)/c_m)`
such that for Lebesgue-almost all `x ≥ 0`, `p x = linearlySmoothedCutoff xStar c_m x` whenever
`linearlySmoothedCutoff xStar c_m x > C_0`, and `p x ≤ C_0` whenever
`linearlySmoothedCutoff xStar c_m x ≤ C_0`. -/
theorem optimalManipRule_ae_eq_linearlySmoothedCutoff {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0)
    {p : ℝ → ℝ} (hopt : IsOptimalManipRule η c_a c_m C_0 S p) :
    ∃ xStar ∈ Set.Ioo (gammaStar η c_a S) (gammaStar η c_a S + (1 - C_0) / c_m),
      (∀ᵐ x ∂volume, 0 ≤ x → C_0 < linearlySmoothedCutoff xStar c_m x →
        p x = linearlySmoothedCutoff xStar c_m x) ∧
      (∀ᵐ x ∂volume, 0 ≤ x → linearlySmoothedCutoff xStar c_m x ≤ C_0 →
        p x ≤ C_0) := by
  have hset' := hset; rw [inManipSetting_def] at hset'
  rcases hset' with ⟨hη, hca, hcm, hC0, hC1⟩
  rw [isOptimalManipRule_def] at hopt
  obtain ⟨σ, hσ_opt⟩ := hopt
  have hchar := optimalManipEquilibrium_ae_condLoss_eq hset S hσ_opt
  set uStar := indirectUtility c_m C_0 p (gammaStar η c_a S)
  set γ := gammaStar η c_a S
  set xStar := γ + (1 - C_0 - uStar) / c_m
  rcases hchar with ⟨hu_ioo, hx_ioo, hae_cond⟩
  have hp : IsPublicationRule p := (isOptimalManipEquilibrium_def _ _ _ _ _ _ _).mp hσ_opt |>.1
  have hmid_ae : ∀ᵐ x ∂volume, x ∈ Set.Ioo γ xStar → p x = linearlySmoothedCutoff xStar c_m x :=
    ae_eq_linearlySmoothedCutoff_on_Ioo hset S hp hu_ioo hae_cond
  have hpts_null : ∀ᵐ x ∂volume, x ≠ 0 ∧ x ≠ γ ∧ x ≠ xStar := by
    have h1 : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by rw [ae_iff]; simp
    have h2 : ∀ᵐ x ∂volume, x ≠ γ := by rw [ae_iff]; simp
    have h3 : ∀ᵐ x ∂volume, x ≠ xStar := by rw [ae_iff]; simp
    filter_upwards [h1, h2, h3] with x h1 h2 h3 using ⟨h1, h2, h3⟩
  refine ⟨xStar, hx_ioo, ?_, ?_⟩
  · filter_upwards [hae_cond, hmid_ae, hpts_null] with x hx_cond hx_mid ⟨hx0, hxγ, hxxStar⟩
      hx_nn hp_gt
    have hx_pos : 0 < x := lt_of_le_of_ne hx_nn hx0.symm
    rw [linearlySmoothedCutoff_reparam hcm hx_nn] at hp_gt
    have hcut_gt : γ - uStar / c_m < x := by
      by_contra hle; push Not at hle
      have h1 : uStar + C_0 + c_m * (x - γ) ≤ C_0 := by
        have := mul_le_mul_of_nonneg_left (by linarith : x - γ ≤ -(uStar / c_m)) hcm.le
        field_simp [hcm.ne'] at this; linarith
      have h2 : max 0 (min 1 (uStar + C_0 + c_m * (x - γ))) ≤ C_0 :=
        max_le hC0 ((min_le_right _ _).trans h1)
      linarith
    rcases lt_or_gt_of_ne hxγ with hx_lt_γ | hx_gt_γ
    · have h0 := eq_zero_bias_of_condLoss_eq_smoothedCutoff_lt_gammaStar hset S hp rfl
        ⟨max_lt hx_pos hcut_gt, hx_lt_γ⟩ (hx_cond hx_pos).1 (hx_cond hx_pos).2
      rw [h0.2, linearlySmoothedCutoff_reparam hcm hx_nn]
      have hgt0 : 0 < uStar + C_0 + c_m * (x - γ) := by
        have := mul_lt_mul_of_pos_left (by linarith : -(uStar / c_m) < x - γ) hcm
        field_simp [hcm.ne'] at this; linarith
      have hlt1 : uStar + C_0 + c_m * (x - γ) ≤ 1 := by nlinarith [hu_ioo.2]
      rw [min_eq_right hlt1, max_eq_right hgt0.le]
    · rcases lt_or_gt_of_ne hxxStar with hx_lt_xS | hx_gt_xS
      · exact hx_mid ⟨hx_gt_γ, hx_lt_xS⟩
      · have hu_eq := indirectUtility_eq_of_condLoss_eq_smoothedCutoff hset S hp rfl hx_pos
          (hx_cond hx_pos).1 (hx_cond hx_pos).2
        rw [indirectUtility_smoothedCutoff hset S uStar x, abs_of_pos hx_pos] at hu_eq
        have hge : 1 - C_0 ≤ uStar + c_m * (x - γ) := by
          have := mul_le_mul_of_nonneg_left (by linarith : (1 - C_0 - uStar) / c_m ≤ x - γ) hcm.le
          field_simp [hcm.ne'] at this; linarith
        rw [min_eq_left hge, max_eq_right (by linarith)] at hu_eq
        have hpay := (hx_cond hx_pos).1
        rw [hu_eq] at hpay
        cases hσx : σ x with
        | none => rw [hσx, manipResearcherPayoff_none] at hpay; linarith
        | some b =>
          rw [hσx, manipResearcherPayoff_some] at hpay
          have hp1 : p (x + b) ≤ 1 := ((isPublicationRule_iff.mp hp).2 (x + b)).2
          have hb0 : b = 0 := by
            have : c_m * |b| ≤ 0 := by linarith
            have : |b| ≤ 0 := nonpos_of_mul_nonpos_right this hcm
            exact abs_eq_zero.mp (le_antisymm this (abs_nonneg b))
          subst hb0
          have hpx1 : p x = 1 := by
            simp only [add_zero, abs_zero, mul_zero, zero_add] at hpay; linarith
          rw [hpx1, linearlySmoothedCutoff_of_ge hcm (by rw [abs_of_pos hx_pos]; exact hx_gt_xS.le)]
  · filter_upwards [hae_cond, hpts_null] with x hx_cond ⟨hx0, _, _⟩ hx_nn hp_le
    have hx_pos : 0 < x := lt_of_le_of_ne hx_nn hx0.symm
    rw [linearlySmoothedCutoff_reparam hcm hx_nn] at hp_le
    have hu0 : uStar + c_m * (x - γ) ≤ 0 := by
      by_contra hpos; push Not at hpos
      have hmin_gt : C_0 < min 1 (uStar + C_0 + c_m * (x - γ)) :=
        lt_min hC1 (by linarith)
      have : C_0 < max 0 (min 1 (uStar + C_0 + c_m * (x - γ))) :=
        lt_of_lt_of_le hmin_gt (le_max_right _ _)
      linarith
    have hu_eq := indirectUtility_eq_of_condLoss_eq_smoothedCutoff hset S hp rfl hx_pos
      (hx_cond hx_pos).1 (hx_cond hx_pos).2
    rw [indirectUtility_smoothedCutoff hset S uStar x, abs_of_pos hx_pos,
      max_eq_left ((min_le_right _ _).trans hu0)] at hu_eq
    have hdev := manipResearcherPayoff_le_indirectUtility (C_0 := C_0) hcm hp x (some 0)
    rw [manipResearcherPayoff_some, add_zero, abs_zero, mul_zero, zero_add, hu_eq] at hdev
    linarith

private lemma exists_mem_Ioo_of_ae {a b : ℝ} (hab : a < b) {P : ℝ → Prop}
    (hP : ∀ᵐ x ∂volume, P x) : ∃ x ∈ Set.Ioo a b, P x := by
  have hpos_vol : volume (Set.Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  by_contra hno
  push Not at hno
  have hsub : Set.Ioo a b ⊆ {x : ℝ | ¬ P x} := fun x hx hpx ↦ hno x hx hpx
  exact hpos_vol (measure_mono_null hsub (ae_iff.mp hP))

private lemma linearlySmoothedCutoff_eq_on_Ioo {γ c_m C_0 xStar x : ℝ}
    (hγ : 0 < γ) (hcm : 0 < c_m) (hC0 : 0 ≤ C_0)
    (hxStar : xStar ∈ Set.Ioo γ (γ + (1 - C_0) / c_m))
    (hx : x ∈ Set.Ioo γ xStar) :
    linearlySmoothedCutoff xStar c_m x = 1 - c_m * (xStar - x) ∧
      C_0 < linearlySmoothedCutoff xStar c_m x := by
  have hx_pos : 0 < x := hγ.trans hx.1
  have habs : |x| = x := abs_of_pos hx_pos
  have hlo : xStar - 1 / c_m < |x| := by
    have hdiv : (1 - C_0) / c_m ≤ 1 / c_m := div_le_div_of_nonneg_right (by linarith) hcm.le
    rw [habs]; linarith [hxStar.2, hx.1]
  have hhi : |x| < xStar := by rw [habs]; exact hx.2
  have heq : linearlySmoothedCutoff xStar c_m x = 1 - c_m * (xStar - x) := by
    rw [linearlySmoothedCutoff_of_mem_Ioo hlo hhi, habs]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hmul : c_m * (xStar - x) < 1 - C_0 := by
    have h1 : xStar - x < (1 - C_0) / c_m := by linarith [hxStar.2, hx.1]
    have h2 := mul_lt_mul_of_pos_left h1 hcm
    field_simp [hcm.ne'] at h2
    exact h2
  linarith

/-- Cutoff uniqueness for Theorem 2(b) (`\label{thm:optimal_assymetric_info}`,
`main_arxiv.tex:1011`): any two interior cutoffs `xStar₁, xStar₂ ∈ (γ⋆, γ⋆ + (1 - C_0) / c_m)`
satisfying the Theorem 2(b) almost-everywhere characterization for the same publication rule `p`
must coincide. -/
theorem eq_cutoff_of_ae_eq_linearlySmoothedCutoff {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0) {p : ℝ → ℝ} {xStar₁ xStar₂ : ℝ}
    (hx₁ : xStar₁ ∈ Set.Ioo (gammaStar η c_a S) (gammaStar η c_a S + (1 - C_0) / c_m))
    (hx₂ : xStar₂ ∈ Set.Ioo (gammaStar η c_a S) (gammaStar η c_a S + (1 - C_0) / c_m))
    (hp₁ : (∀ᵐ x ∂volume, 0 ≤ x → C_0 < linearlySmoothedCutoff xStar₁ c_m x →
        p x = linearlySmoothedCutoff xStar₁ c_m x) ∧
      (∀ᵐ x ∂volume, 0 ≤ x → linearlySmoothedCutoff xStar₁ c_m x ≤ C_0 → p x ≤ C_0))
    (hp₂ : (∀ᵐ x ∂volume, 0 ≤ x → C_0 < linearlySmoothedCutoff xStar₂ c_m x →
        p x = linearlySmoothedCutoff xStar₂ c_m x) ∧
      (∀ᵐ x ∂volume, 0 ≤ x → linearlySmoothedCutoff xStar₂ c_m x ≤ C_0 → p x ≤ C_0)) :
    xStar₁ = xStar₂ := by
  have hset' := hset; rw [inManipSetting_def] at hset'
  rcases hset' with ⟨hη, hca, hcm, hC0, _⟩
  set γ := gammaStar η c_a S
  have hγ : 0 < γ := gammaStar_pos_of_pos'' hη hca S
  have hae : ∀ᵐ x ∂volume,
      (0 ≤ x → C_0 < linearlySmoothedCutoff xStar₁ c_m x →
        p x = linearlySmoothedCutoff xStar₁ c_m x) ∧
      (0 ≤ x → C_0 < linearlySmoothedCutoff xStar₂ c_m x →
        p x = linearlySmoothedCutoff xStar₂ c_m x) := by
    filter_upwards [hp₁.1, hp₂.1] with x h1 h2 using ⟨h1, h2⟩
  obtain ⟨x, hx_ioo, h1, h2⟩ := exists_mem_Ioo_of_ae (lt_min hx₁.1 hx₂.1) hae
  have hx_nn : 0 ≤ x := (hγ.trans hx_ioo.1).le
  obtain ⟨heq1, hgt1⟩ := linearlySmoothedCutoff_eq_on_Ioo hγ hcm hC0 hx₁
    ⟨hx_ioo.1, hx_ioo.2.trans_le (min_le_left _ _)⟩
  obtain ⟨heq2, hgt2⟩ := linearlySmoothedCutoff_eq_on_Ioo hγ hcm hC0 hx₂
    ⟨hx_ioo.1, hx_ioo.2.trans_le (min_le_right _ _)⟩
  have hpx1 : p x = 1 - c_m * (xStar₁ - x) := (h1 hx_nn hgt1).trans heq1
  have hpx2 : p x = 1 - c_m * (xStar₂ - x) := (h2 hx_nn hgt2).trans heq2
  have hsub_eq : c_m * (xStar₁ - x) = c_m * (xStar₂ - x) := by linarith
  have := mul_left_cancel₀ hcm.ne' hsub_eq
  linarith

/-- Theorem 2(b) (`\label{thm:optimal_assymetric_info}`, `main_arxiv.tex:1011`, unique-cutoff
form): for every optimal publication rule `p`, there exists a unique interior cutoff
`xStar ∈ (γ⋆, γ⋆ + (1 - C_0) / c_m)` such that for Lebesgue-almost all `x ≥ 0`,
`p x = linearlySmoothedCutoff xStar c_m x` whenever `linearlySmoothedCutoff xStar c_m x > C_0`, and
`p x ≤ C_0` whenever `linearlySmoothedCutoff xStar c_m x ≤ C_0`. -/
theorem optimalManipRule_unique_cutoff_ae_eq {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0) {p : ℝ → ℝ}
    (hopt : IsOptimalManipRule η c_a c_m C_0 S p) :
    ∃! xStar, xStar ∈ Set.Ioo (gammaStar η c_a S) (gammaStar η c_a S + (1 - C_0) / c_m) ∧
      (∀ᵐ x ∂volume, 0 ≤ x → C_0 < linearlySmoothedCutoff xStar c_m x →
        p x = linearlySmoothedCutoff xStar c_m x) ∧
      (∀ᵐ x ∂volume, 0 ≤ x → linearlySmoothedCutoff xStar c_m x ≤ C_0 →
        p x ≤ C_0) := by
  obtain ⟨xStar, hx⟩ := optimalManipRule_ae_eq_linearlySmoothedCutoff hset S hopt
  exact ⟨xStar, hx, fun y hy ↦
    eq_cutoff_of_ae_eq_linearlySmoothedCutoff hset S hy.1 hx.1 hy.2 hx.2⟩

/-! ### Section 2: Propositions 6–9 (`main_arxiv.tex:1069–1108`) -/

/-- Proposition 6 (`\label{prop:non_surprisingPublish}`, `main_arxiv.tex:1069–1075`): in Setting 2,
for every optimal equilibrium `(p, σ)`, there exist researcher types `|y| < gammaStar η c_a S`
(in fact a.e. on the nonempty interval `(max 0 (gammaStar - uStar / c_m), gammaStar)`) with
`equilibriumPubProb p y (σ y) > C_0` and zero manipulation (`chosenBias (σ y) = 0`). -/
theorem prop_non_surprisingPublish {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0)
    {p : ℝ → ℝ} {σ : ℝ → Option ℝ}
    (hopt : IsOptimalManipEquilibrium η c_a c_m C_0 S p σ) :
    ∃ y : ℝ, |y| < gammaStar η c_a S ∧
      C_0 < equilibriumPubProb p y (σ y) ∧ chosenBias (σ y) = 0 := by
  have hset' := hset; rw [inManipSetting_def] at hset'
  rcases hset' with ⟨hη, hca, hcm, hC0, _⟩
  have hp : IsPublicationRule p := (isOptimalManipEquilibrium_def _ _ _ _ _ _ _).mp hopt |>.1
  obtain ⟨hu_ioo, _, hae_cond⟩ := optimalManipEquilibrium_ae_condLoss_eq hset S hopt
  set uStar := indirectUtility c_m C_0 p (gammaStar η c_a S)
  set γ := gammaStar η c_a S
  set a := max 0 (γ - uStar / c_m)
  have ha_lt : a < γ :=
    max_lt (gammaStar_pos_of_pos'' hη hca S) (by linarith [div_pos hu_ioo.1 hcm])
  obtain ⟨y, hy_ioo, hy_cond⟩ := exists_mem_Ioo_of_ae ha_lt hae_cond
  have hy_pos : 0 < y := (le_max_left _ _).trans_lt hy_ioo.1
  have hres := eq_zero_bias_of_condLoss_eq_smoothedCutoff_lt_gammaStar hset S hp rfl hy_ioo
    (hy_cond hy_pos).1 (hy_cond hy_pos).2
  refine ⟨y, by rw [abs_of_pos hy_pos]; exact hy_ioo.2, ?_, ?_⟩
  · rw [hres.1, equilibriumPubProb_some, add_zero, hres.2]
    have hgt : γ - uStar / c_m < y := (le_max_right _ _).trans_lt hy_ioo.1
    have := mul_lt_mul_of_pos_left (by linarith : -(uStar / c_m) < y - γ) hcm
    field_simp [hcm.ne'] at this; linarith
  · rw [hres.1, chosenBias_some]

private lemma exists_surprisingNotPublish_witness {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0)
    {p : ℝ → ℝ} {σ : ℝ → Option ℝ}
    (hopt : IsOptimalManipEquilibrium η c_a c_m C_0 S p σ) :
    ∃ y β : ℝ, gammaStar η c_a S < y ∧ σ y = some β ∧ p (y + β) < 1 := by
  have hset' := hset; rw [inManipSetting_def] at hset'
  rcases hset' with ⟨hη, hca, hcm, hC0, _⟩
  have hp : IsPublicationRule p := (isOptimalManipEquilibrium_def _ _ _ _ _ _ _).mp hopt |>.1
  obtain ⟨hu_ioo, hx_ioo, hae_cond⟩ := optimalManipEquilibrium_ae_condLoss_eq hset S hopt
  set uStar := indirectUtility c_m C_0 p (gammaStar η c_a S)
  set γ := gammaStar η c_a S
  set xStar := γ + (1 - C_0 - uStar) / c_m
  let vFun : ℝ → ℝ := fun y ↦ uStar + C_0 + c_m * (y - γ)
  let qFun : ℝ → ℝ := fun y ↦
    (2 * vFun y + √(vFun y ^ 2 + 3 * c_m ^ 2 * (y ^ 2 - γ ^ 2))) / 3
  have hq_cont : Continuous qFun := by fun_prop
  have hq_γ : qFun γ < 1 := by
    have hpos : 0 ≤ uStar + C_0 := by linarith [hu_ioo.1]
    have heq : qFun γ = uStar + C_0 := by
      simp only [qFun, vFun, sub_self, mul_zero, add_zero, Real.sqrt_sq hpos]; ring
    rw [heq]; linarith [hu_ioo.2]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp (isOpen_lt hq_cont continuous_const) γ hq_γ
  set b := min xStar (γ + δ)
  have hγb : γ < b := lt_min hx_ioo.1 (by linarith)
  obtain ⟨y, hy_ioo, hy_cond⟩ := exists_mem_Ioo_of_ae hγb hae_cond
  have hy_pos : 0 < y := (gammaStar_pos_of_pos'' hη hca S).trans hy_ioo.1
  have hres := eq_optManip_of_condLoss_eq_smoothedCutoff_Ioo hset S hp rfl
    ⟨hy_ioo.1, hy_ioo.2.trans_le (min_le_left _ _)⟩ (hy_cond hy_pos).1 (hy_cond hy_pos).2
  have hqy_lt : qFun y < 1 := hδ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy_ioo.1)]
    linarith [hy_ioo.2.trans_le (min_le_right _ _)])
  refine ⟨y, optManipBias η c_a c_m S y (uStar + C_0 + c_m * (y - γ)), hy_ioo.1, hres.1, ?_⟩
  rw [hres.2, optManipPubProb_def,
    ite_eq_right (not_le.mpr (by rw [abs_of_pos hy_pos]; exact hy_ioo.1))]
  exact (min_le_right _ _).trans_lt hqy_lt

/-- Proposition 7 (`\label{prop:surprisingNotPublish}`, `main_arxiv.tex:1084–1089`): in Setting 2,
for every optimal equilibrium `(p, σ)`, there exist researcher types `y > gammaStar η c_a S` with
`equilibriumPubProb p y (σ y) < 1`. -/
theorem prop_surprisingNotPublish {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0)
    {p : ℝ → ℝ} {σ : ℝ → Option ℝ}
    (hopt : IsOptimalManipEquilibrium η c_a c_m C_0 S p σ) :
    ∃ y : ℝ, gammaStar η c_a S < y ∧ equilibriumPubProb p y (σ y) < 1 := by
  obtain ⟨y, β, hy, hσ, hp⟩ := exists_surprisingNotPublish_witness hset S hopt
  exact ⟨y, hy, by simpa [hσ] using hp⟩

/-- Active-design witness for Proposition 7 (`\label{prop:surprisingNotPublish}`,
`main_arxiv.tex:1084–1089`): in Setting 2, for every optimal equilibrium `(p, σ)`, there exist
researcher type `y > gammaStar η c_a S` and active design choice `β : ℝ` with `σ y = some β` and
`p (y + β) < 1`. -/
theorem prop_surprisingNotPublish_active {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0)
    {p : ℝ → ℝ} {σ : ℝ → Option ℝ}
    (hopt : IsOptimalManipEquilibrium η c_a c_m C_0 S p σ) :
    ∃ y β : ℝ, gammaStar η c_a S < y ∧ σ y = some β ∧ p (y + β) < 1 :=
  exists_surprisingNotPublish_witness hset S hopt

/-- Proposition 8 (`\label{prop:manipulation_equilibrium}`, `main_arxiv.tex:1093–1098`): in
Setting 2, for every optimal equilibrium `(p, σ)`, letting `xStar` be the optimal cutoff
`gammaStar η c_a S + (1 - C_0 - indirectUtility c_m C_0 p (gammaStar η c_a S)) / c_m` from
Theorem 2(b), for Lebesgue-almost all `y ∈ (gammaStar η c_a S, xStar)` we have
`chosenBias (σ y) > 0`. -/
theorem prop_manipulation_equilibrium {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0)
    {p : ℝ → ℝ} {σ : ℝ → Option ℝ}
    (hopt : IsOptimalManipEquilibrium η c_a c_m C_0 S p σ) :
    let xStar := gammaStar η c_a S +
      (1 - C_0 - indirectUtility c_m C_0 p (gammaStar η c_a S)) / c_m
    ∀ᵐ y ∂volume, y ∈ Set.Ioo (gammaStar η c_a S) xStar → 0 < chosenBias (σ y) := by
  have hset' := hset; rw [inManipSetting_def] at hset'
  rcases hset' with ⟨hη, hca, hcm, hC0, _⟩
  have hp : IsPublicationRule p := (isOptimalManipEquilibrium_def _ _ _ _ _ _ _).mp hopt |>.1
  obtain ⟨hu_ioo, _, hae_cond⟩ := optimalManipEquilibrium_ae_condLoss_eq hset S hopt
  set uStar := indirectUtility c_m C_0 p (gammaStar η c_a S)
  set γ := gammaStar η c_a S
  set xStar := γ + (1 - C_0 - uStar) / c_m
  intro xStar'
  filter_upwards [hae_cond] with y hy_cond hy_ioo
  have hγ_pos : 0 < γ := gammaStar_pos_of_pos'' hη hca S
  have hy_pos : 0 < y := hγ_pos.trans hy_ioo.1
  have hres := eq_optManip_of_condLoss_eq_smoothedCutoff_Ioo hset S hp rfl hy_ioo
    (hy_cond hy_pos).1 (hy_cond hy_pos).2
  set v := uStar + C_0 + c_m * (y - γ)
  have hv_lt1 : v < 1 := by
    have := mul_lt_mul_of_pos_left (by linarith [hy_ioo.2] : y - γ < (1 - C_0 - uStar) / c_m) hcm
    field_simp [hcm.ne'] at this; dsimp [v]; linarith
  have hv_pos : 0 < v := by dsimp [v]; nlinarith [hu_ioo.1, hy_ioo.1]
  rw [hres.1, chosenBias_some, optManipBias_def]
  refine div_pos (sub_pos.mpr ?_) hcm
  rw [optManipPubProb_def, ite_eq_right (not_le.mpr (by rw [abs_of_pos hy_pos]; exact hy_ioo.1))]
  refine lt_min hv_lt1 ?_
  have hsq : γ ^ 2 < y ^ 2 := by nlinarith [hy_ioo.1]
  have hterm : 0 < 3 * c_m ^ 2 * (y ^ 2 - γ ^ 2) := by
    have : 0 < y ^ 2 - γ ^ 2 := sub_pos.mpr hsq; positivity
  have hrad : v < √(v ^ 2 + 3 * c_m ^ 2 * (y ^ 2 - γ ^ 2)) :=
    calc v = √(v ^ 2) := (Real.sqrt_sq hv_pos.le).symm
      _ < _ := Real.sqrt_lt_sqrt (sq_nonneg v) (by linarith)
  linarith

/-- Proposition 9 (`\label{prop:bunching_equilibrium}`, `main_arxiv.tex:1103–1108`): in Setting 2,
for every optimal equilibrium `(p, σ)`, letting `xStar` be the optimal cutoff from Theorem 2(b),
there exists `ζ > 0` such that `y + chosenBias (σ y) = xStar` for Lebesgue-almost all
`y ∈ (xStar - ζ, xStar)`. -/
theorem prop_bunching_equilibrium {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0)
    {p : ℝ → ℝ} {σ : ℝ → Option ℝ}
    (hopt : IsOptimalManipEquilibrium η c_a c_m C_0 S p σ) :
    let xStar := gammaStar η c_a S +
      (1 - C_0 - indirectUtility c_m C_0 p (gammaStar η c_a S)) / c_m
    ∃ ζ > 0, ∀ᵐ y ∂volume, y ∈ Set.Ioo (xStar - ζ) xStar → y + chosenBias (σ y) = xStar := by
  have hset' := hset; rw [inManipSetting_def] at hset'
  rcases hset' with ⟨hη, hca, hcm, hC0, _⟩
  have hp : IsPublicationRule p := (isOptimalManipEquilibrium_def _ _ _ _ _ _ _).mp hopt |>.1
  obtain ⟨_, hx_ioo, hae_cond⟩ := optimalManipEquilibrium_ae_condLoss_eq hset S hopt
  set uStar := indirectUtility c_m C_0 p (gammaStar η c_a S)
  set γ := gammaStar η c_a S
  set xStar := γ + (1 - C_0 - uStar) / c_m
  let vFun : ℝ → ℝ := fun y ↦ uStar + C_0 + c_m * (y - γ)
  let qFun : ℝ → ℝ := fun y ↦
    (2 * vFun y + √(vFun y ^ 2 + 3 * c_m ^ 2 * (y ^ 2 - γ ^ 2))) / 3
  have hq_cont : Continuous qFun := by fun_prop
  have hq_xStar : 1 < qFun xStar := by
    have hvx : vFun xStar = 1 := by dsimp [vFun, xStar]; field_simp [hcm.ne']; ring
    have hγ_pos : 0 < γ := gammaStar_pos_of_pos'' hη hca S
    have hsq : γ ^ 2 < xStar ^ 2 := by nlinarith [hx_ioo.1]
    have hterm : 0 < 3 * c_m ^ 2 * (xStar ^ 2 - γ ^ 2) := by
      have : 0 < xStar ^ 2 - γ ^ 2 := sub_pos.mpr hsq; positivity
    have hrad : 1 < √(1 + 3 * c_m ^ 2 * (xStar ^ 2 - γ ^ 2)) :=
      calc (1 : ℝ) = √1 := Real.sqrt_one.symm
        _ < _ := Real.sqrt_lt_sqrt zero_le_one (by linarith)
    have hq_eq : qFun xStar = (2 + √(1 + 3 * c_m ^ 2 * (xStar ^ 2 - γ ^ 2))) / 3 := by
      dsimp only [qFun]; rw [hvx]; norm_num
    rw [hq_eq]; linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hq_cont) xStar hq_xStar
  set ζ := min δ (xStar - γ)
  have hζ_pos : 0 < ζ := lt_min hδ_pos (sub_pos.mpr hx_ioo.1)
  refine ⟨ζ, hζ_pos, ?_⟩
  filter_upwards [hae_cond] with y hy_cond hy_ioo
  have hy_gt_γ : γ < y := by linarith [hy_ioo.1, min_le_right δ (xStar - γ)]
  have hy_pos : 0 < y := (gammaStar_pos_of_pos'' hη hca S).trans hy_gt_γ
  have hres := eq_optManip_of_condLoss_eq_smoothedCutoff_Ioo hset S hp rfl ⟨hy_gt_γ, hy_ioo.2⟩
    (hy_cond hy_pos).1 (hy_cond hy_pos).2
  have hqy_gt1 : 1 < qFun y := hδ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hy_ioo.2)]
    linarith [hy_ioo.1, min_le_left δ (xStar - γ)])
  rw [hres.1, chosenBias_some, optManipBias_def, optManipPubProb_def,
    ite_eq_right (not_le.mpr (by rw [abs_of_pos hy_pos]; exact hy_gt_γ)),
    min_eq_left hqy_gt1.le]
  dsimp [xStar]; field_simp [hcm.ne']; ring

private lemma optimalManipEquilibrium_cutoff_spec {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0)
    {p : ℝ → ℝ} {σ : ℝ → Option ℝ}
    (hopt : IsOptimalManipEquilibrium η c_a c_m C_0 S p σ) :
    let xStar := gammaStar η c_a S +
      (1 - C_0 - indirectUtility c_m C_0 p (gammaStar η c_a S)) / c_m
    xStar ∈ Set.Ioo (gammaStar η c_a S) (gammaStar η c_a S + (1 - C_0) / c_m) ∧
      (∀ᵐ x ∂volume, 0 ≤ x → C_0 < linearlySmoothedCutoff xStar c_m x →
        p x = linearlySmoothedCutoff xStar c_m x) ∧
      (∀ᵐ x ∂volume, 0 ≤ x → linearlySmoothedCutoff xStar c_m x ≤ C_0 →
        p x ≤ C_0) := by
  have hset' := hset; rw [inManipSetting_def] at hset'
  rcases hset' with ⟨hη, hca, hcm, hC0, hC1⟩
  have hchar := optimalManipEquilibrium_ae_condLoss_eq hset S hopt
  set uStar := indirectUtility c_m C_0 p (gammaStar η c_a S)
  set γ := gammaStar η c_a S
  set xStar := γ + (1 - C_0 - uStar) / c_m
  rcases hchar with ⟨hu_ioo, hx_ioo, hae_cond⟩
  have hp : IsPublicationRule p := (isOptimalManipEquilibrium_def _ _ _ _ _ _ _).mp hopt |>.1
  have hmid_ae : ∀ᵐ x ∂volume, x ∈ Set.Ioo γ xStar → p x = linearlySmoothedCutoff xStar c_m x :=
    ae_eq_linearlySmoothedCutoff_on_Ioo hset S hp hu_ioo hae_cond
  have hpts_null : ∀ᵐ x ∂volume, x ≠ 0 ∧ x ≠ γ ∧ x ≠ xStar := by
    have h1 : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by rw [ae_iff]; simp
    have h2 : ∀ᵐ x ∂volume, x ≠ γ := by rw [ae_iff]; simp
    have h3 : ∀ᵐ x ∂volume, x ≠ xStar := by rw [ae_iff]; simp
    filter_upwards [h1, h2, h3] with x h1 h2 h3 using ⟨h1, h2, h3⟩
  refine ⟨hx_ioo, ?_, ?_⟩
  · filter_upwards [hae_cond, hmid_ae, hpts_null] with x hx_cond hx_mid ⟨hx0, hxγ, hxxStar⟩
      hx_nn hp_gt
    have hx_pos : 0 < x := lt_of_le_of_ne hx_nn hx0.symm
    rw [linearlySmoothedCutoff_reparam hcm hx_nn] at hp_gt
    have hcut_gt : γ - uStar / c_m < x := by
      by_contra hle; push Not at hle
      have h1 : uStar + C_0 + c_m * (x - γ) ≤ C_0 := by
        have := mul_le_mul_of_nonneg_left (by linarith : x - γ ≤ -(uStar / c_m)) hcm.le
        field_simp [hcm.ne'] at this; linarith
      have h2 : max 0 (min 1 (uStar + C_0 + c_m * (x - γ))) ≤ C_0 :=
        max_le hC0 ((min_le_right _ _).trans h1)
      linarith
    rcases lt_or_gt_of_ne hxγ with hx_lt_γ | hx_gt_γ
    · have h0 := eq_zero_bias_of_condLoss_eq_smoothedCutoff_lt_gammaStar hset S hp rfl
        ⟨max_lt hx_pos hcut_gt, hx_lt_γ⟩ (hx_cond hx_pos).1 (hx_cond hx_pos).2
      rw [h0.2, linearlySmoothedCutoff_reparam hcm hx_nn]
      have hgt0 : 0 < uStar + C_0 + c_m * (x - γ) := by
        have := mul_lt_mul_of_pos_left (by linarith : -(uStar / c_m) < x - γ) hcm
        field_simp [hcm.ne'] at this; linarith
      have hlt1 : uStar + C_0 + c_m * (x - γ) ≤ 1 := by nlinarith [hu_ioo.2]
      rw [min_eq_right hlt1, max_eq_right hgt0.le]
    · rcases lt_or_gt_of_ne hxxStar with hx_lt_xS | hx_gt_xS
      · exact hx_mid ⟨hx_gt_γ, hx_lt_xS⟩
      · have hu_eq := indirectUtility_eq_of_condLoss_eq_smoothedCutoff hset S hp rfl hx_pos
          (hx_cond hx_pos).1 (hx_cond hx_pos).2
        rw [indirectUtility_smoothedCutoff hset S uStar x, abs_of_pos hx_pos] at hu_eq
        have hge : 1 - C_0 ≤ uStar + c_m * (x - γ) := by
          have := mul_le_mul_of_nonneg_left (by linarith : (1 - C_0 - uStar) / c_m ≤ x - γ) hcm.le
          field_simp [hcm.ne'] at this; linarith
        rw [min_eq_left hge, max_eq_right (by linarith)] at hu_eq
        have hpay := (hx_cond hx_pos).1
        rw [hu_eq] at hpay
        cases hσx : σ x with
        | none => rw [hσx, manipResearcherPayoff_none] at hpay; linarith
        | some b =>
          rw [hσx, manipResearcherPayoff_some] at hpay
          have hp1 : p (x + b) ≤ 1 := ((isPublicationRule_iff.mp hp).2 (x + b)).2
          have hb0 : b = 0 := by
            have : c_m * |b| ≤ 0 := by linarith
            have : |b| ≤ 0 := nonpos_of_mul_nonpos_right this hcm
            exact abs_eq_zero.mp (le_antisymm this (abs_nonneg b))
          subst hb0
          have hpx1 : p x = 1 := by
            simp only [add_zero, abs_zero, mul_zero, zero_add] at hpay; linarith
          rw [hpx1, linearlySmoothedCutoff_of_ge hcm (by rw [abs_of_pos hx_pos]; exact hx_gt_xS.le)]
  · filter_upwards [hae_cond, hpts_null] with x hx_cond ⟨hx0, _, _⟩ hx_nn hp_le
    have hx_pos : 0 < x := lt_of_le_of_ne hx_nn hx0.symm
    rw [linearlySmoothedCutoff_reparam hcm hx_nn] at hp_le
    have hu0 : uStar + c_m * (x - γ) ≤ 0 := by
      by_contra hpos; push Not at hpos
      have hmin_gt : C_0 < min 1 (uStar + C_0 + c_m * (x - γ)) :=
        lt_min hC1 (by linarith)
      have : C_0 < max 0 (min 1 (uStar + C_0 + c_m * (x - γ))) :=
        lt_of_lt_of_le hmin_gt (le_max_right _ _)
      linarith
    have hu_eq := indirectUtility_eq_of_condLoss_eq_smoothedCutoff hset S hp rfl hx_pos
      (hx_cond hx_pos).1 (hx_cond hx_pos).2
    rw [indirectUtility_smoothedCutoff hset S uStar x, abs_of_pos hx_pos,
      max_eq_left ((min_le_right _ _).trans hu0)] at hu_eq
    have hdev := manipResearcherPayoff_le_indirectUtility (C_0 := C_0) hcm hp x (some 0)
    rw [manipResearcherPayoff_some, add_zero, abs_zero, mul_zero, zero_add, hu_eq] at hdev
    linarith

/-- Cutoff-parameterized version of Proposition 8 (`\label{prop:manipulation_equilibrium}`,
`main_arxiv.tex:1093–1098`): in Setting 2, for any optimal equilibrium `(p, σ)` and any cutoff
`xStar ∈ (γ⋆, γ⋆ + (1 - C_0) / c_m)` matching `p` a.e. on `x ≥ 0` in the sense of Theorem 2(b),
`chosenBias (σ y) > 0` for Lebesgue-almost all `y ∈ (γ⋆, xStar)`. -/
theorem prop_manipulation_equilibrium_of_cutoff {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0)
    {p : ℝ → ℝ} {σ : ℝ → Option ℝ}
    (hopt : IsOptimalManipEquilibrium η c_a c_m C_0 S p σ)
    {xStar : ℝ}
    (hx_mem : xStar ∈ Set.Ioo (gammaStar η c_a S) (gammaStar η c_a S + (1 - C_0) / c_m))
    (hx_gt : ∀ᵐ x ∂volume, 0 ≤ x → C_0 < linearlySmoothedCutoff xStar c_m x →
      p x = linearlySmoothedCutoff xStar c_m x)
    (hx_le : ∀ᵐ x ∂volume, 0 ≤ x → linearlySmoothedCutoff xStar c_m x ≤ C_0 → p x ≤ C_0) :
    ∀ᵐ y ∂volume, y ∈ Set.Ioo (gammaStar η c_a S) xStar → 0 < chosenBias (σ y) := by
  obtain ⟨hx₀_mem, hx₀_gt, hx₀_le⟩ := optimalManipEquilibrium_cutoff_spec hset S hopt
  have hx_eq := eq_cutoff_of_ae_eq_linearlySmoothedCutoff hset S hx_mem hx₀_mem
    ⟨hx_gt, hx_le⟩ ⟨hx₀_gt, hx₀_le⟩
  subst hx_eq
  exact prop_manipulation_equilibrium hset S hopt

/-- Cutoff-parameterized version of Proposition 9 (`\label{prop:bunching_equilibrium}`,
`main_arxiv.tex:1103–1108`): in Setting 2, for any optimal equilibrium `(p, σ)` and any cutoff
`xStar ∈ (γ⋆, γ⋆ + (1 - C_0) / c_m)` matching `p` a.e. on `x ≥ 0` in the sense of Theorem 2(b),
there exists `ζ > 0` such that `y + chosenBias (σ y) = xStar` for Lebesgue-almost all
`y ∈ (xStar - ζ, xStar)`. -/
theorem prop_bunching_equilibrium_of_cutoff {η c_a c_m C_0 : ℝ}
    (hset : InManipSetting η c_a c_m C_0) (S : ℝ≥0)
    {p : ℝ → ℝ} {σ : ℝ → Option ℝ}
    (hopt : IsOptimalManipEquilibrium η c_a c_m C_0 S p σ)
    {xStar : ℝ}
    (hx_mem : xStar ∈ Set.Ioo (gammaStar η c_a S) (gammaStar η c_a S + (1 - C_0) / c_m))
    (hx_gt : ∀ᵐ x ∂volume, 0 ≤ x → C_0 < linearlySmoothedCutoff xStar c_m x →
      p x = linearlySmoothedCutoff xStar c_m x)
    (hx_le : ∀ᵐ x ∂volume, 0 ≤ x → linearlySmoothedCutoff xStar c_m x ≤ C_0 → p x ≤ C_0) :
    ∃ ζ > 0, ∀ᵐ y ∂volume, y ∈ Set.Ioo (xStar - ζ) xStar → y + chosenBias (σ y) = xStar := by
  obtain ⟨hx₀_mem, hx₀_gt, hx₀_le⟩ := optimalManipEquilibrium_cutoff_spec hset S hopt
  have hx_eq := eq_cutoff_of_ae_eq_linearlySmoothedCutoff hset S hx_mem hx₀_mem
    ⟨hx_gt, hx_le⟩ ⟨hx₀_gt, hx₀_le⟩
  subst hx_eq
  exact prop_bunching_equilibrium hset S hopt

/-! ### Section 3: Counterexample to the literal `\argmax` in Equation (6) -/

/-- Counterexample to the literal `\argmax` print in Equation (6) (`main_arxiv.tex:982`): at
`η = 1`, `c_a = 1`, `c_m = 1`, `C_0 = 0`, `S = 1`, the zero publication rule `p ≡ 0` with best
response `σ ≡ none` achieves expected loss `1 = η^2`, strictly larger than the expected loss of the
optimal linearly smoothed cutoff rule of Theorem 2(a), refuting maximization of expected loss. -/
theorem errata_eq6_argmax_refutes_theorem2 :
    InManipSetting 1 1 1 0 ∧
      IsPublicationRule (fun _ : ℝ ↦ (0 : ℝ)) ∧
      IsPlannerPreferredBestResponse 1 1 1 0 1 (fun _ : ℝ ↦ (0 : ℝ)) (fun _ ↦ none) ∧
      ∃ uStar ∈ Set.Ioo (0 : ℝ) 1,
        let xStar := gammaStar 1 1 1 + (1 - 0 - uStar) / 1
        IsOptimalManipEquilibrium 1 1 1 0 1 (linearlySmoothedCutoff xStar 1)
          (smoothedCutoffBestResponse 1 1 1 0 1 uStar) ∧
        expectedManipLoss 1 1 1 (linearlySmoothedCutoff xStar 1)
            (smoothedCutoffBestResponse 1 1 1 0 1 uStar) <
          expectedManipLoss 1 1 1 (fun _ : ℝ ↦ (0 : ℝ)) (fun _ ↦ none) := by
  have hset : InManipSetting 1 1 1 0 := by
    rw [inManipSetting_def]; exact ⟨one_pos, one_pos, one_pos, le_rfl, one_pos⟩
  have hp0 : IsPublicationRule (fun _ : ℝ ↦ (0 : ℝ)) :=
    isPublicationRule_iff.mpr ⟨measurable_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  have hσ0 : IsPlannerPreferredBestResponse 1 1 1 0 1 (fun _ : ℝ ↦ (0 : ℝ)) (fun _ ↦ none) := by
    rw [isPlannerPreferredBestResponse_def]
    refine ⟨measurable_const, Eventually.of_forall fun y d ↦ ?_,
      Eventually.of_forall fun y d _ ↦ ?_⟩
    · cases d with
      | none => exact le_rfl
      | some β =>
        simp only [manipResearcherPayoff_some, manipResearcherPayoff_none]
        linarith [abs_nonneg β]
    · cases d <;> simp
  obtain ⟨uStar, hu_ioo, _, hopt⟩ :=
    exists_optimalManipEquilibrium_linearlySmoothedCutoff hset 1
  have hzero_loss : expectedManipLoss 1 1 1 (fun _ : ℝ ↦ (0 : ℝ)) (fun _ ↦ none) = 1 := by
    rw [expectedManipLoss_eq_integral_manipCondLoss one_pos one_pos 1 hp0 hσ0]
    simp only [manipCondLoss_none]
    simpa using integral_baseline_manipCondLoss one_pos 1
  have hlt_zero : smoothedCutoffExpectedLoss 1 1 1 0 1 0 < 1 := by
    rw [smoothedCutoffExpectedLoss_eq_integral hset 1 ⟨le_rfl, by norm_num⟩]
    suffices hneg : ∫ y, smoothedExcessIntegrand 1 1 1 0 1 0 y
        ∂gaussianReal 0 (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ + (1 : ℝ≥0) ^ 2) < 0 by
      norm_num at hneg ⊢; linarith
    let μY := gaussianReal 0 (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ + (1 : ℝ≥0) ^ 2)
    have hle0 : ∀ y, smoothedExcessIntegrand 1 1 1 0 1 0 y ≤ 0 := by
      intro y
      rw [smoothedExcessIntegrand_def, zero_div, sub_zero]
      split_ifs with hy
      · exact le_rfl
      · push Not at hy
        exact (condLossStar_neg_of_gt one_pos one_pos one_pos 1 hy
          ⟨lt_min zero_lt_one (by linarith), min_le_left _ _⟩).le
    have hlt_on : ∀ y ∈ Set.Ioo (gammaStar 1 1 1 + 1) (gammaStar 1 1 1 + 2),
        smoothedExcessIntegrand 1 1 1 0 1 0 y ≤ -(1 / 2 : ℝ) := by
      intro y hy
      have hγ : gammaStar 1 1 1 = 2 := by rw [gammaStar_def]; norm_num
      have hy_pos : 0 < y := by linarith [hy.1]
      have habs : |y| = y := abs_of_pos hy_pos
      rw [smoothedExcessIntegrand_def, zero_div, sub_zero, habs,
        ite_eq_right (not_le.mpr (by linarith [hy.1] : gammaStar 1 1 1 < y))]
      have hv1 : min 1 (0 + 0 + 1 * (y - gammaStar 1 1 1)) = 1 :=
        min_eq_left (by linarith [hy.1])
      rw [hv1]
      have hle_c := condLossStar_le_of_mem (η := 1) one_pos (c_m := 1) (S := 1) (y := y) (v := 1)
        (pb := (1, 0)) ⟨zero_le_one, le_rfl⟩ (by simp)
      have hω : posteriorWeight 1 1 = 1 / 2 := by rw [posteriorWeight_def]; norm_num
      rw [hω] at hle_c
      nlinarith [hy.1, hγ]
    let g : ℝ → ℝ := (Set.Ioo (gammaStar 1 1 1 + 1) (gammaStar 1 1 1 + 2)).indicator
      (fun _ ↦ -(1 / 2 : ℝ))
    have hg_int : Integrable g μY := (integrable_const _).indicator measurableSet_Ioo
    have hint_0 := integrable_smoothedExcessIntegrand hset 1 0
    have hmono := integral_mono hint_0 hg_int (fun y ↦ by
      by_cases hy : y ∈ Set.Ioo (gammaStar 1 1 1 + 1) (gammaStar 1 1 1 + 2)
      · simpa [g, hy] using hlt_on y hy
      · simpa [g, hy] using hle0 y)
    have hg_neg : ∫ y, g y ∂μY < 0 := by
      rw [integral_indicator_const _ measurableSet_Ioo, smul_eq_mul]
      have hpos := gaussianReal_zero_measure_Ioo_pos (typeVar_ne_zero'' one_pos 1)
        (by linarith : gammaStar 1 1 1 + 1 < gammaStar 1 1 1 + 2)
      simp only [Measure.real]; nlinarith
    exact hmono.trans_lt hg_neg
  have hopt_le_0 : expectedManipLoss 1 1 1
      (linearlySmoothedCutoff (gammaStar 1 1 1 + (1 - 0 - uStar) / 1) 1)
      (smoothedCutoffBestResponse 1 1 1 0 1 uStar) ≤
      smoothedCutoffExpectedLoss 1 1 1 0 1 0 := by
    rw [smoothedCutoffExpectedLoss_def]
    exact ((isOptimalManipEquilibrium_def _ _ _ _ _ _ _).mp hopt).2.2 _ _
      (isPublicationRule_linearlySmoothedCutoff one_pos)
      (isPlannerPreferredBestResponse_smoothedCutoff hset 1 ⟨le_rfl, by norm_num⟩)
  refine ⟨hset, hp0, hσ0, uStar, by simpa using hu_ioo, hopt, ?_⟩
  linarith

/-- Positive fixed-cost joint non-vacuity witness for Setting 2 (`InManipSetting`) and Theorem 2:
at `η = 1`, `c_a = 1`, `c_m = 1`, `C_0 = 1 / 2`, and `S = 1`, all standing parameters are strictly
positive and there exists an interior cutoff `xStar ∈ (γ⋆, γ⋆ + (1 - C_0) / c_m)` whose linearly
smoothed cutoff rule is optimal. -/
theorem exists_optimalManipEquilibrium_pos_fixedCost_witness :
    ∃ (η c_a c_m C_0 : ℝ) (S : ℝ≥0) (xStar : ℝ),
      0 < η ∧ 0 < c_a ∧ 0 < c_m ∧ 0 < C_0 ∧ C_0 < 1 ∧ 0 < S ∧
        InManipSetting η c_a c_m C_0 ∧
        xStar ∈ Set.Ioo (gammaStar η c_a S) (gammaStar η c_a S + (1 - C_0) / c_m) ∧
        IsOptimalManipRule η c_a c_m C_0 S (linearlySmoothedCutoff xStar c_m) := by
  have hset : InManipSetting 1 1 1 (1 / 2) := by
    rw [inManipSetting_def]; norm_num
  obtain ⟨xStar, hx_mem, hopt⟩ := exists_optimalManipRule_linearlySmoothedCutoff hset 1
  exact ⟨1, 1, 1, 1 / 2, 1, xStar, one_pos, one_pos, one_pos, by norm_num, by norm_num,
    one_pos, hset, hx_mem, hopt⟩

end

end Papers.arxiv_2504_21156
