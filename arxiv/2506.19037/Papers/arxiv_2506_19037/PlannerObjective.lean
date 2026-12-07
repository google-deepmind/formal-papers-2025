module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Luxembourg, Haim Permuter, Eliya
   Nachmani, "Plan for Speed: Dilated Scheduling for Masked Diffusion Language Models",
   arXiv:2506.19037 (v5), https://arxiv.org/abs/2506.19037v5. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.MarkovChain
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Planner Objective, Parallel Sampling Bounds, Entropy Gap, and MDLM ELBO

Formalizes Section 3.1–3.4 and Appendix A.2 / C.1 of *Plan for Speed: Dilated Scheduling for
Masked Diffusion Language Models* (`arXiv:2506.19037v5`):

- True conditional PMFs `condMarginPMF`, fiberwise entropy decomposition, denoiser
  `expectedCondCrossEntropy`, `IsOptimalEstimator`, Gibbs lower bound, and optimality equality
  (`sec:notation`, `sec:detailed_formulation`, `assump:optimal_estimator`).
- `idealJointLoss` (`assump:planner_objective`), `productMarginPMF` and additive entropy,
  `parallelMarginalsPMF`, and `parallelMarginalsLoss_eq_sum_condEntropyRVReal`
  (`eq:planner_entropy_bound`).
- `lemma:parallel_bounds` (`parallel_bounds_lower`, `parallel_bounds_upper`) and tightness in both
  the token-by-token (`|I t| ≤ 1`) and full-parallel (`T = 1`, `I 0 = B`) regimes.
- `cor:gap_minimization_principle`: `entropyGap`, nonnegativity, surrogate excess identity, and
  conditional mutual information decomposition (`entropyGap_eq_sum_condMutualInfo`).
- Forward masking kernel (`forwardMaskCoordPMF`, `forwardMaskSeqPMF`, `eq:forward_process`) and
  continuous-time MDLM cross-entropy objective (`mdlmStepLoss`, `mdlmExpectedCELoss`,
  integrability, nonnegativity, `eq:mdlm_loss`).

## Main declarations

- `condMarginPMF`, `condEntropyRVReal_eq_sum_pmfShannonEntropyReal`, `expectedCondCrossEntropy`,
  `IsOptimalEstimator`, `condEntropyRVReal_le_expectedCondCrossEntropy`,
  `expectedCondCrossEntropy_eq_of_optimal`.
- `idealJointLoss`, `idealJointLoss_eq_expected_self_crossEntropy`, `productMarginPMF`,
  `pmfShannonEntropyReal_productMarginPMF`, `pmfCrossEntropy_productMarginPMF_self`,
  `parallelMarginalsPMF`, `parallelMarginalsLoss`, `parallelMarginalsLoss_eq_sum_condEntropyRVReal`,
  `selfPlannerConfScore`, `selfPlannerEntropyScore`,
  `parallelMarginalsLoss_eq_sum_expected_selfPlannerEntropyScore`.
- `prefixUnion`, `parallel_bounds_lower`, `parallel_bounds_upper`, `parallel_bounds_left_tight`,
  `parallel_bounds_right_tight`.
- `entropyGap`, `entropyGap_nonneg`, `entropyGap_eq_parallelMarginalsLoss_sub_idealJointLoss`,
  `entropyGap_eq_sum_condMutualInfo`.
- `forwardMaskCoordPMF`, `forwardMaskSeqPMF`, `mdlmStepLoss`, `mdlmExpectedCELoss`,
  `mdlmStepLoss_nonneg`, `intervalIntegrable_mdlmStepLoss`, `mdlmExpectedCELoss_nonneg`.

## Source correspondence

- `main_rebuttal.tex`: §3.1 (`sec:notation`, lines 262–284), §3.3 (`sec:detailed_formulation`,
  Assumption 3.1, Assumption 3.2, Lemma 3.3, Corollary 3.4, `eq:planner_entropy_bound`, lines
  292–380), §3.4 (lines 400–406), Appendix A.2 (`app:mdlm_formalization`, Eq. (10) /
  `eq:forward_process`, `eq:mdlm_loss`, lines 635–657), and Appendix C.1 (`app:entropy_gap`,
  lines 815–861).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory InformationTheory

namespace Papers.arxiv_2506_19037

/-! ### 1. Conditional PMFs, Denoiser Cross-Entropy, and Optimal Estimator -/

section ConditionalPMF

/-- Normalization identity showing the conditional marginal probabilities on a positive-mass fiber
`S = s` sum to `1`. -/
lemma sum_condMargin_eq_one {Ω X Z : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (U : Ω → X) (S : Ω → Z) (P : Measure Ω) [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hS : AEMeasurable S P) {s : Z} (hs : (P.map S) {s} ≠ 0) :
    ∑ x : X, ENNReal.ofReal (P.real (U ⁻¹' {x} ∩ S ⁻¹' {s}) / P.real (S ⁻¹' {s})) = 1 := by
  classical
  have hS_meas : P (S ⁻¹' {s}) ≠ 0 := by
    rwa [← Measure.map_apply_of_aemeasurable hS (measurableSet_singleton s)]
  have hS_pos : 0 < P.real (S ⁻¹' {s}) := ENNReal.toReal_pos hS_meas (measure_ne_top P _)
  have hdisj : Set.Pairwise (Finset.univ : Finset X)
      (Function.onFun (AEDisjoint P) fun x : X ↦ U ⁻¹' {x} ∩ S ⁻¹' {s}) :=
    fun _ _ _ _ hne ↦ Disjoint.aedisjoint (Set.disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨h2, _⟩ ↦
      hne (h1.symm.trans h2))
  have hunion : (⋃ x ∈ (Finset.univ : Finset X), (U ⁻¹' {x} ∩ S ⁻¹' {s})) = S ⁻¹' {s} := by
    ext ω; simp
  have hnull : ∀ x ∈ (Finset.univ : Finset X), NullMeasurableSet (U ⁻¹' {x} ∩ S ⁻¹' {s}) P :=
    fun x _ ↦ (hU.nullMeasurable (measurableSet_singleton x)).inter
      (hS.nullMeasurable (measurableSet_singleton s))
  have hsum_real : ∑ x : X, P.real (U ⁻¹' {x} ∩ S ⁻¹' {s}) = P.real (S ⁻¹' {s}) := by
    have hm : (∑ x ∈ (Finset.univ : Finset X), P (U ⁻¹' {x} ∩ S ⁻¹' {s})) = P (S ⁻¹' {s}) := by
      rw [← measure_biUnion_finset₀ hdisj hnull, hunion]
    have hto := congrArg ENNReal.toReal hm
    rwa [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _] at hto
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ div_nonneg measureReal_nonneg hS_pos.le,
    ← Finset.sum_div, hsum_real, div_self hS_pos.ne', ENNReal.ofReal_one]

/-- True conditional probability mass function $p(U = \cdot \mid S = s)$ given a positive-mass
realization $s : Z$ of the conditioning random variable $S$. -/
def condMarginPMF {Ω X Z : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (U : Ω → X) (S : Ω → Z) (P : Measure Ω) [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hS : AEMeasurable S P) {s : Z} (hs : (P.map S) {s} ≠ 0) :
    PMF X :=
  PMF.ofFintype
    (fun x ↦ ENNReal.ofReal (P.real (U ⁻¹' {x} ∩ S ⁻¹' {s}) / P.real (S ⁻¹' {s})))
    (sum_condMargin_eq_one U S P hU hS hs)

lemma condMarginPMF_def {Ω X Z : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (U : Ω → X) (S : Ω → Z) (P : Measure Ω) [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hS : AEMeasurable S P) {s : Z} (hs : (P.map S) {s} ≠ 0) :
    (condMarginPMF U S P hU hS hs : X → ℝ≥0∞) =
      fun x ↦ ENNReal.ofReal (P.real (U ⁻¹' {x} ∩ S ⁻¹' {s}) / P.real (S ⁻¹' {s})) := by rfl

@[simp, grind =] lemma condMarginPMF_apply_toReal {Ω X Z : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (U : Ω → X) (S : Ω → Z) (P : Measure Ω) [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hS : AEMeasurable S P) {s : Z} (hs : (P.map S) {s} ≠ 0) (x : X) :
    (condMarginPMF U S P hU hS hs x).toReal =
      P.real (U ⁻¹' {x} ∩ S ⁻¹' {s}) / P.real (S ⁻¹' {s}) := by
  change (ENNReal.ofReal (P.real (U ⁻¹' {x} ∩ S ⁻¹' {s}) / P.real (S ⁻¹' {s}))).toReal = _
  exact ENNReal.toReal_ofReal (div_nonneg measureReal_nonneg measureReal_nonneg)

private lemma toPMF_map_snd_eq {Ω X Z : Type*} [MeasurableSpace Ω] [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (U : Ω → X) (S : Ω → Z) (P : Measure Ω) [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hS : AEMeasurable S P) :
    (P.map fun ω ↦ (U ω, S ω)).toPMF.map Prod.snd = (P.map S).toPMF := by
  rw [← PMF.toMeasure_inj, ← PMF.toMeasure_map _ _ measurable_snd, Measure.toPMF_toMeasure,
    Measure.toPMF_toMeasure]
  exact Measure.snd_map_prodMk₀ hU hS

private lemma condMarginPMF_eq_fiberCond {Ω X Z : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (U : Ω → X) (S : Ω → Z) (P : Measure Ω) [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hS : AEMeasurable S P) {s : Z} (hs : (P.map S) {s} ≠ 0) :
    let ρ := P.map fun ω ↦ (U ω, S ω)
    have hρ : ρ.toPMF.map Prod.snd s ≠ 0 := by
      rw [toPMF_map_snd_eq U S P hU hS, Measure.toPMF_apply]; exact hs
    condMarginPMF U S P hU hS hs = (ρ.toPMF.fiberCond Prod.snd s hρ).map Prod.fst := by
  intro ρ hρ
  have hρ_snd : (ρ.toPMF.map Prod.snd s).toReal = P.real (S ⁻¹' {s}) := by
    rw [toPMF_map_snd_eq U S P hU hS, Measure.toPMF_apply,
      Measure.map_apply_of_aemeasurable hS (measurableSet_singleton s), Measure.real]
  ext x
  have hmap_fst : ((ρ.toPMF.fiberCond Prod.snd s hρ).map Prod.fst x).toReal =
      P.real (U ⁻¹' {x} ∩ S ⁻¹' {s}) / P.real (S ⁻¹' {s}) := by
    classical
    let _ : Fintype Z := Fintype.ofFinite Z
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    have hinner : ∀ x' : X,
        (∑ y' : Z, if x = x' then ρ.toPMF.fiberCond Prod.snd s hρ (x', y') else 0) =
          if x = x' then ρ.toPMF.fiberCond Prod.snd s hρ (x', s) else 0 := fun x' ↦ by
      rw [Finset.sum_eq_single s]
      · intro y' _ hy'; by_cases hx : x = x' <;> simp [hx, PMF.fiberCond_apply, hy']
      · simp
    simp_rw [hinner, Finset.sum_ite_eq, Finset.mem_univ, ite_true, PMF.fiberCond_apply]
    rw [Set.indicator_of_mem (show (x, s) ∈ Prod.snd ⁻¹' ({s} : Set Z) from rfl),
      Measure.toPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, hρ_snd, ← div_eq_mul_inv]
    congr 1
    rw [Measure.real, Measure.map_apply_of_aemeasurable (hU.prodMk hS) (measurableSet_singleton _),
      ← Set.singleton_prod_singleton, Set.mk_preimage_prod]
  rw [← ENNReal.ofReal_toReal ((condMarginPMF U S P hU hS hs).apply_ne_top x),
    ← ENNReal.ofReal_toReal (((ρ.toPMF.fiberCond Prod.snd s hρ).map Prod.fst).apply_ne_top x),
    condMarginPMF_apply_toReal, hmap_fst]

/-- Conditional Shannon entropy `condEntropyRVReal U S P` equals the `P.map S`-weighted average
of the Shannon entropies of the conditional distributions `condMarginPMF U S P hU hS hs`. -/
theorem condEntropyRVReal_eq_sum_pmfShannonEntropyReal {Ω X Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (U : Ω → X) (S : Ω → Z) (P : Measure Ω) [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hS : AEMeasurable S P) :
    condEntropyRVReal U S P =
      ∑ s : Z, if hs : (P.map S) {s} ≠ 0 then
        (P.map S).real {s} * pmfShannonEntropyReal (condMarginPMF U S P hU hS hs)
      else 0 := by
  let ρ := P.map fun ω ↦ (U ω, S ω)
  have h1 : shannonEntropyReal ρ = pmfShannonEntropyReal ρ.toPMF := by
    conv_lhs => rw [← ρ.toPMF_toMeasure]; rw [shannonEntropyReal_toMeasure]
  have h2 : pmfShannonEntropyReal (ρ.toPMF.map Prod.snd) = shannonEntropyReal ρ.snd := by
    have hmap : ρ.toPMF.map Prod.snd = ρ.snd.toPMF := by
      rw [← PMF.toMeasure_inj, ← PMF.toMeasure_map _ _ measurable_snd, ρ.toPMF_toMeasure,
        ρ.snd.toPMF_toMeasure]; rfl
    rw [hmap, ← shannonEntropyReal_toMeasure, ρ.snd.toPMF_toMeasure]
  have hgroup : condEntropyReal ρ = ∑ s : Z, if hs' : ρ.toPMF.map Prod.snd s ≠ 0 then
      (ρ.toPMF.map Prod.snd s).toReal * pmfShannonEntropyReal (ρ.toPMF.fiberCond Prod.snd s hs')
      else 0 := by
    linarith [pmfShannonEntropyReal_grouping ρ.toPMF Prod.snd,
      shannonEntropyReal_eq_snd_add_condEntropyReal ρ]
  rw [condEntropyRVReal_def]; change condEntropyReal ρ = _; rw [hgroup]
  have hmap_snd := toPMF_map_snd_eq U S P hU hS
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs_iff : ρ.toPMF.map Prod.snd s ≠ 0 ↔ (P.map S) {s} ≠ 0 := by
    rw [hmap_snd, Measure.toPMF_apply]
  by_cases hs : (P.map S) {s} ≠ 0
  · have hs' : ρ.toPMF.map Prod.snd s ≠ 0 := hs_iff.mpr hs
    rw [dite_eq_left hs', dite_eq_left hs,
      show (ρ.toPMF.map Prod.snd s).toReal = (P.map S).real {s} by
        rw [hmap_snd, Measure.toPMF_apply, Measure.real],
      condMarginPMF_eq_fiberCond U S P hU hS hs]
    congr 1
    exact ((pmfShannonEntropyReal_map_eq_iff (ρ.toPMF.fiberCond Prod.snd s hs') Prod.fst).2
      fun ⟨_, _⟩ hx₁ ⟨_, _⟩ hx₂ hxx ↦ by
        rw [PMF.support_fiberCond] at hx₁ hx₂
        exact Prod.ext hxx (hx₁.1.trans hx₂.1.symm)).symm
  · have hs' : ¬ ρ.toPMF.map Prod.snd s ≠ 0 := fun h ↦ hs (hs_iff.mp h)
    rw [dite_eq_right hs', dite_eq_right hs]

/-- Expected conditional cross-entropy
$\sum_s P(S = s)\, H_\times(p(\cdot \mid S = s), q(\cdot \mid s))$
of a conditional denoiser family `q : Z → PMF X` relative to the true law of `U` given `S`. -/
def expectedCondCrossEntropy {Ω X Z : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (U : Ω → X) (S : Ω → Z) (P : Measure Ω) [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hS : AEMeasurable S P) (q : Z → PMF X) : ℝ :=
  ∑ s : Z, if hs : (P.map S) {s} ≠ 0 then
    (P.map S).real {s} * (pmfCrossEntropy (condMarginPMF U S P hU hS hs) (q s)).toReal
  else 0

lemma expectedCondCrossEntropy_def {Ω X Z : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (U : Ω → X) (S : Ω → Z) (P : Measure Ω) [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hS : AEMeasurable S P) (q : Z → PMF X) :
    expectedCondCrossEntropy U S P hU hS q =
      ∑ s : Z, if hs : (P.map S) {s} ≠ 0 then
        (P.map S).real {s} * (pmfCrossEntropy (condMarginPMF U S P hU hS hs) (q s)).toReal
      else 0 := by rfl

/-- Optimal estimator condition (`assump:optimal_estimator`): on every positive-mass state `s`,
the denoiser distribution `q s` equals the true conditional `condMarginPMF U S P hU hS hs`. -/
def IsOptimalEstimator {Ω X Z : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (U : Ω → X) (S : Ω → Z) (P : Measure Ω) [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hS : AEMeasurable S P) (q : Z → PMF X) : Prop :=
  ∀ s : Z, ∀ hs : (P.map S) {s} ≠ 0, q s = condMarginPMF U S P hU hS hs

@[simp, grind =] lemma isOptimalEstimator_iff {Ω X Z : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (U : Ω → X) (S : Ω → Z) (P : Measure Ω) [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hS : AEMeasurable S P) (q : Z → PMF X) :
    IsOptimalEstimator U S P hU hS q ↔
      ∀ s : Z, ∀ hs : (P.map S) {s} ≠ 0, q s = condMarginPMF U S P hU hS hs := Iff.rfl

/-- **Gibbs lower bound on denoiser expected cross-entropy**: whenever each `q s` covers the
support of `condMarginPMF U S P hU hS hs` on positive-mass states `s`,
`condEntropyRVReal U S P ≤ expectedCondCrossEntropy U S P hU hS q`. -/
theorem condEntropyRVReal_le_expectedCondCrossEntropy {Ω X Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (U : Ω → X) (S : Ω → Z) (P : Measure Ω) [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hS : AEMeasurable S P) (q : Z → PMF X)
    (hsupp : ∀ s : Z, ∀ hs : (P.map S) {s} ≠ 0,
      (condMarginPMF U S P hU hS hs).support ⊆ (q s).support) :
    condEntropyRVReal U S P ≤ expectedCondCrossEntropy U S P hU hS q := by
  rw [condEntropyRVReal_eq_sum_pmfShannonEntropyReal U S P hU hS, expectedCondCrossEntropy_def]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  by_cases hs : (P.map S) {s} ≠ 0
  · rw [dite_eq_left hs, dite_eq_left hs]
    refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    have hle := pmfShannonEntropy_le_pmfCrossEntropy (condMarginPMF U S P hU hS hs) (q s)
    have hne : pmfCrossEntropy (condMarginPMF U S P hU hS hs) (q s) ≠ ∞ := by
      rw [pmfCrossEntropy_fintype (hsupp s hs)]; exact ENNReal.ofReal_ne_top
    rw [← toReal_pmfShannonEntropy]; exact ENNReal.toReal_mono hne hle
  · rw [dite_eq_right hs, dite_eq_right hs]

/-- Under `IsOptimalEstimator`, expected conditional cross-entropy equals conditional Shannon
entropy `condEntropyRVReal U S P`. -/
theorem expectedCondCrossEntropy_eq_of_optimal {Ω X Z : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (U : Ω → X) (S : Ω → Z) (P : Measure Ω) [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hS : AEMeasurable S P) (q : Z → PMF X)
    (hopt : IsOptimalEstimator U S P hU hS q) :
    expectedCondCrossEntropy U S P hU hS q = condEntropyRVReal U S P := by
  rw [expectedCondCrossEntropy_def, condEntropyRVReal_eq_sum_pmfShannonEntropyReal U S P hU hS]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : (P.map S) {s} ≠ 0
  · rw [dite_eq_left hs, dite_eq_left hs, hopt s hs, pmfCrossEntropy_self,
      toReal_pmfShannonEntropy]
  · rw [dite_eq_right hs, dite_eq_right hs]

end ConditionalPMF

/-! ### 2. Planner Objective and Parallel Sampling Surrogate -/

section PlannerAndParallel

/-- Ideal joint negative log-likelihood objective
$\mathcal{J}(\mathcal{I}; S) = H(X_{\mathcal{I}} \mid S)$ (`assump:planner_objective`). -/
def idealJointLoss {Ω ι V Z : Type*} [MeasurableSpace Ω] [DecidableEq ι] [Fintype V]
    [MeasurableSpace V] [Fintype Z] [MeasurableSpace Z]
    (X : ι → Ω → V) (P : Measure Ω) (I : Finset ι) (S : Ω → Z) : ℝ :=
  condEntropyRVReal (coordBlock (fun i ↦ X i) I) S P

lemma idealJointLoss_def {Ω ι V Z : Type*} [MeasurableSpace Ω] [DecidableEq ι] [Fintype V]
    [MeasurableSpace V] [Fintype Z] [MeasurableSpace Z]
    (X : ι → Ω → V) (P : Measure Ω) (I : Finset ι) (S : Ω → Z) :
    idealJointLoss X P I S = condEntropyRVReal (coordBlock (fun i ↦ X i) I) S P := by rfl

/-- `idealJointLoss X P I S` equals the `P.map S`-weighted expected joint conditional self
cross-entropy $\mathbb{E}_{S}[-\log p(X_I \mid S)]$. -/
theorem idealJointLoss_eq_expected_self_crossEntropy {Ω ι V Z : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (X : ι → Ω → V) (P : Measure Ω) [IsProbabilityMeasure P] (I : Finset ι) (S : Ω → Z)
    (hX : ∀ i, AEMeasurable (X i) P) (hS : AEMeasurable S P) :
    idealJointLoss X P I S =
      ∑ s : Z, if hs : (P.map S) {s} ≠ 0 then
        (P.map S).real {s} *
          (pmfCrossEntropy
            (condMarginPMF (coordBlock (fun i ↦ X i) I) S P (aemeasurable_coordBlock hX I) hS hs)
            (condMarginPMF (coordBlock (fun i ↦ X i) I) S P
              (aemeasurable_coordBlock hX I) hS hs)).toReal
      else 0 := by
  rw [idealJointLoss_def,
    condEntropyRVReal_eq_sum_pmfShannonEntropyReal _ S P (aemeasurable_coordBlock hX I) hS]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : (P.map S) {s} ≠ 0
  · rw [dite_eq_left hs, dite_eq_left hs, pmfCrossEntropy_self, toReal_pmfShannonEntropy]
  · rw [dite_eq_right hs, dite_eq_right hs]

/-- Product-of-marginals probability mass function $\prod_{i \in I} p_i(x_i)$ on `I → V`. -/
def productMarginPMF {I V : Type*} [Fintype I] (p : I → PMF V) : PMF (I → V) := PMF.pi p

lemma productMarginPMF_def {I V : Type*} [Fintype I] (p : I → PMF V) :
    productMarginPMF p = PMF.pi p := by rfl

@[simp, grind =] lemma productMarginPMF_apply {I V : Type*} [Fintype I] (p : I → PMF V)
    (x : I → V) : productMarginPMF p x = ∏ i : I, p i (x i) := by rfl

private lemma log_two_mul_pmfEntropyBase_eq {α : Type*} [Fintype α] (q : PMF α) :
    Real.log 2 * pmfEntropyBase 2 q = pmfShannonEntropyReal q := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [pmfEntropyBase_def, pmfShannonEntropyReal_def, Nat.cast_ofNat,
    mul_div_cancel₀ _ hlog_pos.ne']

/-- Real-valued Shannon entropy of a product-of-marginals PMF decomposes additively across
coordinates: $H_{\mathbb{R}}(\prod_i p_i) = \sum_i H_{\mathbb{R}}(p_i)$. -/
theorem pmfShannonEntropyReal_productMarginPMF {I V : Type*} [DecidableEq I] [Fintype I]
    [Fintype V] (p : I → PMF V) :
    pmfShannonEntropyReal (productMarginPMF p) = ∑ i : I, pmfShannonEntropyReal (p i) := by
  rw [productMarginPMF_def, ← log_two_mul_pmfEntropyBase_eq (PMF.pi p),
    pmfEntropyBase_pi (D := 2) p, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ log_two_mul_pmfEntropyBase_eq (p i)

/-- Real-valued self cross-entropy of a product-of-marginals PMF equals the sum of the marginal
Shannon entropies. -/
theorem pmfCrossEntropy_productMarginPMF_self {I V : Type*} [Fintype I]
    [Fintype V] (p : I → PMF V) :
    (pmfCrossEntropy (productMarginPMF p) (productMarginPMF p)).toReal =
      ∑ i : I, pmfShannonEntropyReal (p i) := by
  classical
  rw [pmfCrossEntropy_self, toReal_pmfShannonEntropy, pmfShannonEntropyReal_productMarginPMF]

/-- Parallel-sampling product-of-marginals distribution
$p^{\mathrm{par}}(X_I \mid S = s) = \prod_{i \in I} p(X_i \mid S = s)$ on `I → V`. -/
def parallelMarginalsPMF {Ω ι V Z : Type*} [MeasurableSpace Ω] [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (X : ι → Ω → V) (S : Ω → Z) (P : Measure Ω) [IsFiniteMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hS : AEMeasurable S P) (I : Finset ι) {s : Z}
    (hs : (P.map S) {s} ≠ 0) : PMF (I → V) :=
  productMarginPMF fun i : I ↦ condMarginPMF (X i.1) S P (hX i.1) hS hs

lemma parallelMarginalsPMF_def {Ω ι V Z : Type*} [MeasurableSpace Ω] [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (X : ι → Ω → V) (S : Ω → Z) (P : Measure Ω)
    [IsFiniteMeasure P] (hX : ∀ i, AEMeasurable (X i) P) (hS : AEMeasurable S P)
    (I : Finset ι) {s : Z} (hs : (P.map S) {s} ≠ 0) :
    parallelMarginalsPMF X S P hX hS I hs =
      productMarginPMF fun i : I ↦ condMarginPMF (X i.1) S P (hX i.1) hS hs := by rfl

/-- Parallel-sampling surrogate objective
$\mathcal{L}(I; S) = \sum_s P(S = s)\,\mathbb{E}_{x \sim p^{\mathrm{par}}(\cdot \mid s)}
[-\log p^{\mathrm{par}}(x \mid s)]$. -/
def parallelMarginalsLoss {Ω ι V Z : Type*} [MeasurableSpace Ω] [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (X : ι → Ω → V) (P : Measure Ω) [IsFiniteMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) {S : Ω → Z} (hS : AEMeasurable S P) (I : Finset ι) : ℝ :=
  ∑ s : Z, if hs : (P.map S) {s} ≠ 0 then
    (P.map S).real {s} *
      (pmfCrossEntropy (parallelMarginalsPMF X S P hX hS I hs)
        (parallelMarginalsPMF X S P hX hS I hs)).toReal
  else 0

lemma parallelMarginalsLoss_def {Ω ι V Z : Type*} [MeasurableSpace Ω] [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (X : ι → Ω → V) (P : Measure Ω) [IsFiniteMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) {S : Ω → Z} (hS : AEMeasurable S P) (I : Finset ι) :
    parallelMarginalsLoss X P hX hS I =
      ∑ s : Z, if hs : (P.map S) {s} ≠ 0 then
        (P.map S).real {s} *
          (pmfCrossEntropy (parallelMarginalsPMF X S P hX hS I hs)
            (parallelMarginalsPMF X S P hX hS I hs)).toReal
      else 0 := by rfl

/-- **Parallel-sampling surrogate identity (`eq:planner_entropy_bound`)**:
$\mathcal{L}(I; S) = \sum_{i \in I} H(X_i \mid S)$. -/
theorem parallelMarginalsLoss_eq_sum_condEntropyRVReal {Ω ι V Z : Type*} [MeasurableSpace Ω]
    [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (X : ι → Ω → V) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (I : Finset ι) {S : Ω → Z} (hS : AEMeasurable S P) :
    parallelMarginalsLoss X P hX hS I = ∑ i ∈ I, condEntropyRVReal (X i) S P := by
  classical
  rw [parallelMarginalsLoss_def]
  have hterm : ∀ s : Z,
      (if hs : (P.map S) {s} ≠ 0 then
        (P.map S).real {s} *
          (pmfCrossEntropy (parallelMarginalsPMF X S P hX hS I hs)
            (parallelMarginalsPMF X S P hX hS I hs)).toReal
      else 0) =
      ∑ i ∈ I, if hs : (P.map S) {s} ≠ 0 then
        (P.map S).real {s} * pmfShannonEntropyReal (condMarginPMF (X i) S P (hX i) hS hs)
      else 0 := fun s ↦ by
    by_cases hs : (P.map S) {s} ≠ 0
    · rw [dite_eq_left hs, parallelMarginalsPMF_def, pmfCrossEntropy_productMarginPMF_self,
        Finset.sum_coe_sort I fun i ↦ pmfShannonEntropyReal (condMarginPMF (X i) S P (hX i) hS hs),
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [dite_eq_left hs]
    · rw [dite_eq_right hs]
      exact (Finset.sum_eq_zero fun i _ ↦ dite_eq_right hs).symm
  simp_rw [hterm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦
    (condEntropyRVReal_eq_sum_pmfShannonEntropyReal (X i) S P (hX i) hS).symm

/-- Confidence-based self-planner score $r_{\mathrm{conf}}(i \mid s) = \max_{v \in V} p(v)$
for a predicted token distribution `p : PMF V` (`sec:method`, lines 403–404). -/
def selfPlannerConfScore {V : Type*} [Fintype V] [Nonempty V] (p : PMF V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun v : V ↦ (p v).toReal

lemma selfPlannerConfScore_def {V : Type*} [Fintype V] [Nonempty V] (p : PMF V) :
    selfPlannerConfScore p =
      Finset.univ.sup' Finset.univ_nonempty fun v : V ↦ (p v).toReal := by rfl

/-- The confidence self-planner score lies in `[1 / |V|, 1]`. -/
theorem one_div_card_le_selfPlannerConfScore {V : Type*} [Fintype V] [Nonempty V] (p : PMF V) :
    (1 : ℝ) / (Fintype.card V : ℝ) ≤ selfPlannerConfScore p ∧ selfPlannerConfScore p ≤ 1 := by
  refine ⟨?_, ?_⟩
  · have hsum_enn : ∑ v : V, p v = 1 := by
      have h1 : (∑ v : V, p v) = ∑' v : V, p v := (tsum_fintype fun v : V ↦ p v).symm
      exact h1.trans p.tsum_coe
    have hsum : ∑ v : V, (p v).toReal = 1 := by
      rw [← ENNReal.toReal_sum fun v _ ↦ p.apply_ne_top v, hsum_enn, ENNReal.toReal_one]
    by_contra! hlt
    have hlt' : ∀ v : V, (p v).toReal < 1 / (Fintype.card V : ℝ) := fun v ↦
      (Finset.le_sup' (fun w : V ↦ (p w).toReal) (Finset.mem_univ v)).trans_lt hlt
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hsum_lt : ∑ v : V, (p v).toReal < ∑ _v : V, (1 : ℝ) / (Fintype.card V : ℝ) :=
      Finset.sum_lt_sum (fun v _ ↦ (hlt' v).le)
        ⟨Classical.arbitrary V, Finset.mem_univ _, hlt' _⟩
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one_div_cancel hcard_pos.ne'] at hsum_lt
    linarith
  · rw [selfPlannerConfScore_def, Finset.sup'_le_iff]
    intro v _
    exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one p v)

/-- Entropy-based self-planner score $r_{\mathrm{ent}}(i \mid s) = H(p)$ for a predicted
token distribution `p : PMF V` (`sec:method`, lines 403–404). -/
def selfPlannerEntropyScore {V : Type*} [Fintype V] (p : PMF V) : ℝ :=
  pmfShannonEntropyReal p

lemma selfPlannerEntropyScore_def {V : Type*} [Fintype V] (p : PMF V) :
    selfPlannerEntropyScore p = pmfShannonEntropyReal p := by rfl

/-- The entropy self-planner score lies in `[0, log |V|]`. -/
theorem selfPlannerEntropyScore_bounds {V : Type*} [Fintype V] (p : PMF V) :
    0 ≤ selfPlannerEntropyScore p ∧ selfPlannerEntropyScore p ≤ Real.log (Fintype.card V) :=
  ⟨pmfShannonEntropyReal_nonneg p, pmfShannonEntropyReal_le_log_card p⟩

/-- Under `IsOptimalEstimator`, `parallelMarginalsLoss` equals the sum over `i ∈ I` of the
expected entropy self-planner score of the denoiser predictions `q i s`. -/
theorem parallelMarginalsLoss_eq_sum_expected_selfPlannerEntropyScore {Ω ι V Z : Type*}
    [MeasurableSpace Ω] [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (X : ι → Ω → V) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (I : Finset ι) {S : Ω → Z} (hS : AEMeasurable S P)
    (q : ι → Z → PMF V) (hopt : ∀ i, IsOptimalEstimator (X i) S P (hX i) hS (q i)) :
    parallelMarginalsLoss X P hX hS I =
      ∑ i ∈ I, ∑ s : Z, if (P.map S) {s} ≠ 0 then
        (P.map S).real {s} * selfPlannerEntropyScore (q i s)
      else 0 := by
  rw [parallelMarginalsLoss_eq_sum_condEntropyRVReal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [condEntropyRVReal_eq_sum_pmfShannonEntropyReal (X i) S P (hX i) hS]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : (P.map S) {s} ≠ 0
  · rw [dite_eq_left hs, ite_eq_left hs, selfPlannerEntropyScore_def, hopt i s hs]
  · rw [dite_eq_right hs, ite_eq_right hs]

end PlannerAndParallel

/-! ### 3. Token-by-Token vs. Parallel Bounds and Entropy Gap -/

section ParallelBoundsAndGap

private lemma condEntropyRVReal_coordBlock_union {Ω ι V Z : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (X : ι → Ω → V) (S : Ω → Z) (P : Measure Ω) [IsFiniteMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hS : AEMeasurable S P)
    {I₁ I₂ : Finset ι} (hdisj : Disjoint I₁ I₂) :
    condEntropyRVReal (coordBlock (fun i ↦ X i) (I₁ ∪ I₂)) S P =
      condEntropyRVReal (coordBlock (fun i ↦ X i) I₂) S P +
        condEntropyRVReal (coordBlock (fun i ↦ X i) I₁)
          (fun ω ↦ (coordBlock (fun i ↦ X i) I₂ ω, S ω)) P := by
  let e : (∀ i : ↥(I₁ ∪ I₂), V) ≃ᵐ (∀ i : I₁, V) × (∀ i : I₂, V) :=
    { toEquiv :=
        { toFun := fun f ↦
            (fun i ↦ f ⟨i.1, Finset.mem_union_left _ i.2⟩,
             fun i ↦ f ⟨i.1, Finset.mem_union_right _ i.2⟩)
          invFun := fun p i ↦
            if hi : i.1 ∈ I₁ then p.1 ⟨i.1, hi⟩
            else p.2 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left hi⟩
          left_inv := fun f ↦ by funext ⟨i, hi⟩; by_cases hi1 : i ∈ I₁ <;> simp [hi1]
          right_inv := fun ⟨_, _⟩ ↦ Prod.ext
            (funext fun ⟨i, hi⟩ ↦ by simp [hi])
            (funext fun ⟨i, hi⟩ ↦ by simp [Finset.disjoint_right.mp hdisj hi]) }
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hcomp : e ∘ coordBlock (fun i ↦ X i) (I₁ ∪ I₂) =
      fun ω ↦ (coordBlock (fun i ↦ X i) I₁ ω, coordBlock (fun i ↦ X i) I₂ ω) := rfl
  rw [← condEntropyRVReal_comp_equiv_left e (aemeasurable_coordBlock hX (I₁ ∪ I₂)) hS, hcomp]
  exact condEntropyRVReal_prod_left (aemeasurable_coordBlock hX I₁)
    (aemeasurable_coordBlock hX I₂) hS

private lemma condEntropyRVReal_coordBlock_empty_left {Ω ι V Z : Type*} [MeasurableSpace Ω]
    [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (X : ι → Ω → V) (S : Ω → Z) (P : Measure Ω) [IsProbabilityMeasure P]
    (hS : AEMeasurable S P) :
    condEntropyRVReal (coordBlock (fun i ↦ X i) ∅) S P = 0 := by
  let c : ∀ i : (∅ : Finset ι), V := fun i ↦ False.elim (Finset.notMem_empty _ i.2)
  rw [show coordBlock (fun i ↦ X i) ∅ = fun _ : Ω ↦ c by funext ω; exact Subsingleton.elim _ _]
  exact condEntropyRVReal_const_left c hS

private lemma condEntropyRVReal_coordBlock_singleton_left {Ω ι V Z : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (X : ι → Ω → V) (S : Ω → Z) (P : Measure Ω) (hX : ∀ i, AEMeasurable (X i) P)
    (hS : AEMeasurable S P) (i : ι) :
    condEntropyRVReal (coordBlock (fun r ↦ X r) {i}) S P = condEntropyRVReal (X i) S P := by
  let e : (∀ r : ({i} : Finset ι), V) ≃ᵐ V :=
    { toEquiv :=
        { toFun := fun f ↦ f ⟨i, Finset.mem_singleton_self i⟩
          invFun := fun v _ ↦ v
          left_inv := fun f ↦ by funext ⟨r, hr⟩; obtain rfl := Finset.mem_singleton.mp hr; rfl
          right_inv := fun _ ↦ rfl }
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hcomp : e ∘ coordBlock (fun r ↦ X r) {i} = X i := rfl
  rw [← hcomp]
  exact (condEntropyRVReal_comp_equiv_left e (aemeasurable_coordBlock hX {i}) hS).symm

private lemma condEntropyRVReal_prod_fst_le {Ω V Z Y : Type*} [MeasurableSpace Ω]
    [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (U : Ω → V) (S : Ω → Z) (W : Ω → Y) (P : Measure Ω) [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hS : AEMeasurable S P) (hW : AEMeasurable W P) :
    condEntropyRVReal U (fun ω ↦ (S ω, W ω)) P ≤ condEntropyRVReal U S P := by
  let e : Z × Y ≃ᵐ Y × Z := MeasurableEquiv.prodComm
  have hcomp : e ∘ (fun ω ↦ (S ω, W ω)) = fun ω ↦ (W ω, S ω) := rfl
  rw [← condEntropyRVReal_comp_equiv_right e hU (hS.prodMk hW), hcomp]
  exact condEntropyRVReal_prod_right_le hU hW hS

private lemma condEntropyRVReal_coordBlock_le_sum {Ω ι V Z : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (X : ι → Ω → V) (S : Ω → Z) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hS : AEMeasurable S P) (I : Finset ι) :
    condEntropyRVReal (coordBlock (fun i ↦ X i) I) S P ≤ ∑ i ∈ I, condEntropyRVReal (X i) S P := by
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]; exact (condEntropyRVReal_coordBlock_empty_left X S P hS).le
  | insert a I ha ih =>
    rw [Finset.sum_insert ha, ← Finset.singleton_union,
      condEntropyRVReal_coordBlock_union X S P hX hS (Finset.disjoint_singleton_left.mpr ha),
      condEntropyRVReal_coordBlock_singleton_left X
        (fun ω ↦ (coordBlock (fun i ↦ X i) I ω, S ω)) P hX
        ((aemeasurable_coordBlock hX I).prodMk hS)]
    have hdrop := condEntropyRVReal_prod_right_le (hX a) (aemeasurable_coordBlock hX I) hS
    linarith

/-- Cumulative prefix index set $\mathcal{I}_{< t} = \bigcup_{s < t} \mathcal{I}_s$. -/
def prefixUnion {ι : Type*} [DecidableEq ι] {T : ℕ} (I : Fin T → Finset ι) (t : Fin T) :
    Finset ι :=
  (Finset.Iio t).biUnion I

lemma prefixUnion_def {ι : Type*} [DecidableEq ι] {T : ℕ} (I : Fin T → Finset ι) (t : Fin T) :
    prefixUnion I t = (Finset.Iio t).biUnion I := by rfl

private lemma biUnion_castSucc_eq_prefixUnion_last {ι : Type*} [DecidableEq ι] {T : ℕ}
    (I : Fin (T + 1) → Finset ι) :
    (Finset.univ.biUnion fun s : Fin T ↦ I s.castSucc) = prefixUnion I (Fin.last T) := by
  rw [prefixUnion_def]; ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Iio]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s.castSucc, Fin.castSucc_lt_last s, hs⟩,
    fun ⟨t, ht, hxt⟩ ↦ ⟨⟨t.1, Fin.lt_def.mp ht⟩, hxt⟩⟩

private lemma biUnion_fin_succ {ι : Type*} [DecidableEq ι] {T : ℕ} (I : Fin (T + 1) → Finset ι) :
    Finset.univ.biUnion I = I (Fin.last T) ∪ prefixUnion I (Fin.last T) := by
  rw [← biUnion_castSucc_eq_prefixUnion_last]; ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  refine ⟨fun ⟨t, hxt⟩ ↦ ?_, fun h ↦ ?_⟩
  · cases t using Fin.lastCases with
    | last => exact Or.inl hxt
    | cast s => exact Or.inr ⟨s, hxt⟩
  · rcases h with hxt | ⟨s, hxt⟩
    · exact ⟨Fin.last T, hxt⟩
    · exact ⟨s.castSucc, hxt⟩

private lemma prefixUnion_castSucc {ι : Type*} [DecidableEq ι] {T : ℕ}
    (I : Fin (T + 1) → Finset ι) (t : Fin T) :
    prefixUnion (fun s : Fin T ↦ I s.castSucc) t = prefixUnion I t.castSucc := by
  rw [prefixUnion_def, prefixUnion_def]; ext x
  simp only [Finset.mem_biUnion, Finset.mem_Iio]
  exact ⟨fun ⟨s, hst, hxs⟩ ↦ ⟨s.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hst, hxs⟩,
    fun ⟨s, hst, hxs⟩ ↦ ⟨⟨s.1, (Fin.lt_def.mp hst).trans t.isLt⟩, Fin.lt_def.mp hst, hxs⟩⟩

private lemma condEntropyRVReal_block_pair_congr {Ω ι V Z : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] [Fintype V] [MeasurableSpace V]
    [Fintype Z] [MeasurableSpace Z]
    (X : ι → Ω → V) (S : Ω → Z) (P : Measure Ω)
    {A₁ A₂ U₁ U₂ : Finset ι} (hA : A₁ = A₂) (hU : U₁ = U₂) :
    condEntropyRVReal (coordBlock (fun i ↦ X i) A₁)
        (fun ω ↦ (S ω, coordBlock (fun i ↦ X i) U₁ ω)) P =
      condEntropyRVReal (coordBlock (fun i ↦ X i) A₂)
        (fun ω ↦ (S ω, coordBlock (fun i ↦ X i) U₂ ω)) P := by
  subst hA hU; rfl

private lemma condEntropyRVReal_coordBlock_partition {Ω ι V Z : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (X : ι → Ω → V) (S : Ω → Z) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hS : AEMeasurable S P) (T : ℕ) :
    ∀ (I : Fin T → Finset ι), (∀ t₁ t₂ : Fin T, t₁ ≠ t₂ → Disjoint (I t₁) (I t₂)) →
      condEntropyRVReal (coordBlock (fun i ↦ X i) (Finset.univ.biUnion I)) S P =
        ∑ t : Fin T,
          condEntropyRVReal (coordBlock (fun i ↦ X i) (I t))
            (fun ω ↦ (S ω, coordBlock (fun i ↦ X i) (prefixUnion I t) ω)) P := by
  induction T with
  | zero =>
    intro I _; rw [Finset.univ_eq_empty, Finset.biUnion_empty, Finset.sum_empty]
    exact condEntropyRVReal_coordBlock_empty_left X S P hS
  | succ T ih =>
    intro I hdisj
    let I' : Fin T → Finset ι := fun t ↦ I t.castSucc
    have hdisj' : ∀ t₁ t₂ : Fin T, t₁ ≠ t₂ → Disjoint (I' t₁) (I' t₂) :=
      fun t₁ t₂ hne ↦ hdisj _ _ ((Fin.castSucc_injective T).ne hne)
    have hdisj_last : Disjoint (I (Fin.last T)) (prefixUnion I (Fin.last T)) := by
      rw [prefixUnion_def, Finset.disjoint_biUnion_right]
      exact fun s hs ↦ hdisj (Fin.last T) s (Fin.ne_of_gt (Finset.mem_Iio.mp hs))
    have hsplit := condEntropyRVReal_coordBlock_union X S P hX hS hdisj_last
    let P_last := prefixUnion I (Fin.last T)
    let e_swap : (∀ r : P_last, V) × Z ≃ᵐ Z × (∀ r : P_last, V) := MeasurableEquiv.prodComm
    have hcomp_swap :
        e_swap ∘ (fun ω ↦ (coordBlock (fun i ↦ X i) P_last ω, S ω)) =
          fun ω ↦ (S ω, coordBlock (fun i ↦ X i) P_last ω) := rfl
    have hswap :
        condEntropyRVReal (coordBlock (fun i ↦ X i) (I (Fin.last T)))
            (fun ω ↦ (coordBlock (fun i ↦ X i) P_last ω, S ω)) P =
          condEntropyRVReal (coordBlock (fun i ↦ X i) (I (Fin.last T)))
            (fun ω ↦ (S ω, coordBlock (fun i ↦ X i) P_last ω)) P := by
      rw [← hcomp_swap]
      exact (condEntropyRVReal_comp_equiv_right e_swap (aemeasurable_coordBlock hX _)
        ((aemeasurable_coordBlock hX _).prodMk hS)).symm
    rw [biUnion_fin_succ, hsplit, hswap, ← biUnion_castSucc_eq_prefixUnion_last, ih I' hdisj',
      Fin.sum_univ_castSucc]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun t _ ↦ ?_) rfl
    exact condEntropyRVReal_block_pair_congr X S P rfl (prefixUnion_castSucc I t)

/-- **Token-by-token vs. parallel lower bound (`lemma:parallel_bounds`, left inequality)**:
$H(X_{\mathcal{B}} \mid S_1) \le
\sum_{t=1}^T \mathcal{L}(\mathcal{I}_t; S_1, X_{\mathcal{I}_{<t}})$. -/
theorem parallel_bounds_lower {Ω ι V Z : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (X : ι → Ω → V) (S : Ω → Z) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hS : AEMeasurable S P)
    (B : Finset ι) (T : ℕ) (I : Fin T → Finset ι)
    (hdisj : ∀ t₁ t₂ : Fin T, t₁ ≠ t₂ → Disjoint (I t₁) (I t₂))
    (hcov : Finset.univ.biUnion I = B) :
    condEntropyRVReal (coordBlock (fun i ↦ X i) B) S P ≤
      ∑ t : Fin T, parallelMarginalsLoss X P hX
        (hS.prodMk (aemeasurable_coordBlock hX (prefixUnion I t))) (I t) := by
  rw [← hcov, condEntropyRVReal_coordBlock_partition X S P hX hS T I hdisj]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [parallelMarginalsLoss_eq_sum_condEntropyRVReal]
  exact condEntropyRVReal_coordBlock_le_sum X
    (fun ω ↦ (S ω, coordBlock (fun i ↦ X i) (prefixUnion I t) ω)) P hX
    (hS.prodMk (aemeasurable_coordBlock hX (prefixUnion I t))) (I t)

/-- **Token-by-token vs. parallel upper bound (`lemma:parallel_bounds`, right inequality)**:
$\sum_{t=1}^T \mathcal{L}(\mathcal{I}_t; S_1, X_{\mathcal{I}_{<t}}) \le
\sum_{i \in \mathcal{B}} H(X_i \mid S_1)$. -/
theorem parallel_bounds_upper {Ω ι V Z : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (X : ι → Ω → V) (S : Ω → Z) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hS : AEMeasurable S P)
    (B : Finset ι) (T : ℕ) (I : Fin T → Finset ι)
    (hdisj : ∀ t₁ t₂ : Fin T, t₁ ≠ t₂ → Disjoint (I t₁) (I t₂))
    (hcov : Finset.univ.biUnion I = B) :
    (∑ t : Fin T, parallelMarginalsLoss X P hX
        (hS.prodMk (aemeasurable_coordBlock hX (prefixUnion I t))) (I t)) ≤
      ∑ i ∈ B, condEntropyRVReal (X i) S P := by
  have hsum_step : ∀ t : Fin T,
      parallelMarginalsLoss X P hX
        (hS.prodMk (aemeasurable_coordBlock hX (prefixUnion I t))) (I t) ≤
      ∑ i ∈ I t, condEntropyRVReal (X i) S P := fun t ↦ by
    rw [parallelMarginalsLoss_eq_sum_condEntropyRVReal]
    exact Finset.sum_le_sum fun i _ ↦ condEntropyRVReal_prod_fst_le (X i) S
      (coordBlock (fun r ↦ X r) (prefixUnion I t)) P (hX i) hS
      (aemeasurable_coordBlock hX (prefixUnion I t))
  have hpart : (∑ t : Fin T, ∑ i ∈ I t, condEntropyRVReal (X i) S P) =
      ∑ i ∈ B, condEntropyRVReal (X i) S P := by
    rw [← hcov]; exact (Finset.sum_biUnion fun t₁ _ t₂ _ hne ↦ hdisj t₁ t₂ hne).symm
  exact (Finset.sum_le_sum fun t _ ↦ hsum_step t).trans_eq hpart

/-- **Left tightness in `lemma:parallel_bounds`**: when every group has size at most $1$
(`∀ t : Fin T, (I t).card ≤ 1`), token-by-token unmasking achieves equality
$H(X_{\mathcal{B}} \mid S_1) =
\sum_{t=1}^T \mathcal{L}(\mathcal{I}_t; S_1, X_{\mathcal{I}_{<t}})$. -/
theorem parallel_bounds_left_tight {Ω ι V Z : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (X : ι → Ω → V) (S : Ω → Z) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hS : AEMeasurable S P)
    (B : Finset ι) (T : ℕ) (I : Fin T → Finset ι)
    (hdisj : ∀ t₁ t₂ : Fin T, t₁ ≠ t₂ → Disjoint (I t₁) (I t₂))
    (hcov : Finset.univ.biUnion I = B) (hcard : ∀ t : Fin T, (I t).card ≤ 1) :
    condEntropyRVReal (coordBlock (fun i ↦ X i) B) S P =
      ∑ t : Fin T, parallelMarginalsLoss X P hX
        (hS.prodMk (aemeasurable_coordBlock hX (prefixUnion I t))) (I t) := by
  rw [← hcov, condEntropyRVReal_coordBlock_partition X S P hX hS T I hdisj]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [parallelMarginalsLoss_eq_sum_condEntropyRVReal]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hcard t) with hc0 | hc1
  · rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty]
    exact condEntropyRVReal_coordBlock_empty_left X _ P
      (hS.prodMk (aemeasurable_coordBlock hX (prefixUnion I t)))
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc1
    rw [hi, Finset.sum_singleton]
    convert condEntropyRVReal_coordBlock_singleton_left X
      (fun ω ↦ (S ω, coordBlock (fun i ↦ X i) (prefixUnion I t) ω)) P hX
      (hS.prodMk (aemeasurable_coordBlock hX (prefixUnion I t))) i

/-- **Right tightness in `lemma:parallel_bounds`**: full parallel sampling in a single step
(`T = 1` and `I 0 = B`) achieves equality
$\sum_{t=1}^T \mathcal{L}(\mathcal{I}_t; S_1, X_{\mathcal{I}_{<t}}) =
\sum_{i \in \mathcal{B}} H(X_i \mid S_1)$. -/
theorem parallel_bounds_right_tight {Ω ι V Z : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (X : ι → Ω → V) (S : Ω → Z) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hS : AEMeasurable S P)
    (B : Finset ι) (I : Fin 1 → Finset ι) (hI : I 0 = B) :
    (∑ t : Fin 1, parallelMarginalsLoss X P hX
        (hS.prodMk (aemeasurable_coordBlock hX (prefixUnion I t))) (I t)) =
      ∑ i ∈ B, condEntropyRVReal (X i) S P := by
  rw [Fin.sum_univ_one]
  have h0 : prefixUnion I 0 = ∅ := by
    rw [prefixUnion_def]; have : Finset.Iio (0 : Fin 1) = ∅ := by ext t; fin_cases t; simp
    rw [this, Finset.biUnion_empty]
  rw [parallelMarginalsLoss_eq_sum_condEntropyRVReal, hI]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let e : Z × (∀ r : ↥(prefixUnion I 0), V) ≃ᵐ Z :=
    { toEquiv :=
        { toFun := Prod.fst
          invFun := fun z ↦ (z, fun r ↦ False.elim (by simpa [h0] using r.2))
          left_inv := fun ⟨_, _⟩ ↦
            Prod.ext rfl (funext fun r ↦ False.elim (by simpa [h0] using r.2))
          right_inv := fun _ ↦ rfl }
      measurable_toFun := measurable_fst
      measurable_invFun := Measurable.of_discrete }
  have hcomp : e ∘ (fun ω ↦ (S ω, coordBlock (fun r ↦ X r) (prefixUnion I 0) ω)) = S := rfl
  rw [← hcomp]
  exact (condEntropyRVReal_comp_equiv_right e (hX i)
    (hS.prodMk (aemeasurable_coordBlock hX (prefixUnion I 0)))).symm

/-- Entropy gap $\Delta(I; S) = \sum_{i \in I} H(X_i \mid S) - H(X_I \mid S)$
(`cor:gap_minimization_principle`). -/
def entropyGap {Ω ι V Z : Type*} [MeasurableSpace Ω] [DecidableEq ι] [Fintype V]
    [MeasurableSpace V] [Fintype Z] [MeasurableSpace Z]
    (X : ι → Ω → V) (P : Measure Ω) (I : Finset ι) (S : Ω → Z) : ℝ :=
  (∑ i ∈ I, condEntropyRVReal (X i) S P) - condEntropyRVReal (coordBlock (fun i ↦ X i) I) S P

lemma entropyGap_def {Ω ι V Z : Type*} [MeasurableSpace Ω] [DecidableEq ι] [Fintype V]
    [MeasurableSpace V] [Fintype Z] [MeasurableSpace Z]
    (X : ι → Ω → V) (P : Measure Ω) (I : Finset ι) (S : Ω → Z) :
    entropyGap X P I S =
      (∑ i ∈ I, condEntropyRVReal (X i) S P) -
        condEntropyRVReal (coordBlock (fun i ↦ X i) I) S P := by rfl

/-- Nonnegativity of the entropy gap (`cor:gap_minimization_principle`):
`0 ≤ entropyGap X P I S`. -/
theorem entropyGap_nonneg {Ω ι V Z : Type*} [MeasurableSpace Ω] [DecidableEq ι] [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (X : ι → Ω → V) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) {S : Ω → Z} (hS : AEMeasurable S P) (I : Finset ι) :
    0 ≤ entropyGap X P I S := by
  rw [entropyGap_def, sub_nonneg]; exact condEntropyRVReal_coordBlock_le_sum X S P hX hS I

/-- Single-step surrogate excess identity:
`entropyGap X P I S = parallelMarginalsLoss X P hX hS I - idealJointLoss X P I S`. -/
theorem entropyGap_eq_parallelMarginalsLoss_sub_idealJointLoss {Ω ι V Z : Type*}
    [MeasurableSpace Ω] [DecidableEq ι] [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (X : ι → Ω → V) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) {S : Ω → Z} (hS : AEMeasurable S P) (I : Finset ι) :
    entropyGap X P I S =
      parallelMarginalsLoss X P hX hS I - idealJointLoss X P I S := by
  rw [entropyGap_def, idealJointLoss_def, parallelMarginalsLoss_eq_sum_condEntropyRVReal]

private lemma condEntropyRVReal_coordBlock_eq_sum_fin_list {Ω ι V Z : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (X : ι → Ω → V) (S : Ω → Z) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hS : AEMeasurable S P) (l : List ι) (hnodup : l.Nodup) :
    condEntropyRVReal (coordBlock (fun i ↦ X i) l.toFinset) S P =
      ∑ j : Fin l.length,
        condEntropyRVReal (X l[j.1]) (fun ω ↦ (S ω, fun r : Fin j.1 ↦ X l[r.1] ω)) P := by
  induction l using List.reverseRecOn with
  | nil =>
    simp only [List.toFinset_nil, List.length_nil, Finset.univ_eq_empty, Finset.sum_empty]
    exact condEntropyRVReal_coordBlock_empty_left X S P hS
  | append_singleton l a ih =>
    have hnodup_l : l.Nodup := (List.nodup_append.mp hnodup).1
    have ha_not : a ∉ l := fun ha ↦
      (List.nodup_append.mp hnodup).2.2 a ha a (List.mem_singleton_self a) rfl
    have hfin_eq : (l ++ [a]).toFinset = {a} ∪ l.toFinset := by ext x; simp
    have hdisj_a : Disjoint ({a} : Finset ι) l.toFinset :=
      Finset.disjoint_singleton_left.mpr (List.mem_toFinset.not.mpr ha_not)
    have hstep := condEntropyRVReal_coordBlock_union X S P hX hS hdisj_a
    rw [← hfin_eq, condEntropyRVReal_coordBlock_singleton_left X
      (fun ω ↦ (coordBlock (fun i ↦ X i) l.toFinset ω, S ω)) P hX
      ((aemeasurable_coordBlock hX l.toFinset).prodMk hS)] at hstep
    let e_idx : (∀ i : l.toFinset, V) × Z ≃ᵐ Z × (∀ r : Fin l.length, V) :=
      { toEquiv :=
          { toFun := fun p ↦ (p.2, fun r ↦ p.1 ⟨l[r.1], List.mem_toFinset.mpr (List.getElem_mem _)⟩)
            invFun := fun p ↦
              (fun i ↦ p.2 ⟨l.idxOf i.1, List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp i.2)⟩,
               p.1)
            left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun ⟨_, _⟩ ↦ by simp) rfl
            right_inv := fun ⟨_, g⟩ ↦ Prod.ext rfl (funext fun ⟨r, hr⟩ ↦ by
              have hget_eq : l[l.idxOf l[r]]'(List.idxOf_lt_length_of_mem (List.getElem_mem hr)) =
                  l[r] := by simp
              have hidx : l.idxOf l[r] = r := (List.Nodup.getElem_inj_iff hnodup_l).mp hget_eq
              exact congrArg g (Fin.ext hidx)) }
        measurable_toFun := Measurable.of_discrete
        measurable_invFun := Measurable.of_discrete }
    have hcomp_idx : e_idx ∘ (fun ω ↦ (coordBlock (fun i ↦ X i) l.toFinset ω, S ω)) =
        fun ω ↦ (S ω, fun r : Fin l.length ↦ X l[r.1] ω) := rfl
    have hcond_last :
        condEntropyRVReal (X a) (fun ω ↦ (coordBlock (fun i ↦ X i) l.toFinset ω, S ω)) P =
          condEntropyRVReal (X a) (fun ω ↦ (S ω, fun r : Fin l.length ↦ X l[r.1] ω)) P := by
      rw [← hcomp_idx]
      exact (condEntropyRVReal_comp_equiv_right e_idx (hX a)
        ((aemeasurable_coordBlock hX l.toFinset).prodMk hS)).symm
    let e_len : Fin (l ++ [a]).length ≃ Fin (l.length + 1) :=
      (Fin.castOrderIso (by simp : (l ++ [a]).length = l.length + 1)).toEquiv
    have hsum_cast :
        (∑ j : Fin (l ++ [a]).length,
          condEntropyRVReal (X (l ++ [a])[j.1])
            (fun ω ↦ (S ω, fun r : Fin j.1 ↦ X (l ++ [a])[r.1] ω)) P) =
        ∑ j : Fin (l.length + 1),
          condEntropyRVReal (X (l ++ [a])[(e_len.symm j).1])
            (fun ω ↦ (S ω, fun r : Fin (e_len.symm j).1 ↦ X (l ++ [a])[r.1] ω)) P :=
      (Fintype.sum_equiv e_len.symm _ _ fun _ ↦ rfl).symm
    rw [hstep, ih hnodup_l, hcond_last, hsum_cast, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hget : (l ++ [a])[(e_len.symm j.castSucc).1] = l[j.1] :=
        List.getElem_append_left j.isLt
      have hsub : (fun ω (r : Fin (e_len.symm j.castSucc).1) ↦ X (l ++ [a])[r.1] ω) =
          fun ω (r : Fin j.1) ↦ X l[r.1] ω := by
        funext ω r; exact congrArg (fun v ↦ X v ω) (List.getElem_append_left (r.isLt.trans j.isLt))
      have hsub2 : (fun ω ↦ (S ω, fun r : Fin (e_len.symm j.castSucc).1 ↦ X (l ++ [a])[r.1] ω)) =
          fun ω ↦ (S ω, fun r : Fin j.1 ↦ X l[r.1] ω) := by
        funext ω; exact Prod.ext rfl (congrFun hsub ω)
      congr 1; · rw [hget]
      · exact hsub2.symm
    · have hget : (l ++ [a])[(e_len.symm (Fin.last l.length)).1] = a := by simp [e_len]
      have hsub : (fun ω (r : Fin (e_len.symm (Fin.last l.length)).1) ↦ X (l ++ [a])[r.1] ω) =
          fun ω (r : Fin l.length) ↦ X l[r.1] ω := by
        funext ω r; exact congrArg (fun v ↦ X v ω) (List.getElem_append_left r.isLt)
      have hsub2 :
          (fun ω ↦ (S ω, fun r : Fin (e_len.symm (Fin.last l.length)).1 ↦ X (l ++ [a])[r.1] ω)) =
            fun ω ↦ (S ω, fun r : Fin l.length ↦ X l[r.1] ω) := by
        funext ω; exact Prod.ext rfl (congrFun hsub ω)
      congr 1; · rw [hget]
      · exact hsub2.symm

private lemma sum_toFinset_eq_fin_sum {ι : Type*} [DecidableEq ι] (l : List ι)
    (hnodup : l.Nodup) (f : ι → ℝ) :
    ∑ i ∈ l.toFinset, f i = ∑ j : Fin l.length, f l[j.1] := by
  rw [List.sum_toFinset f hnodup]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [ih (List.nodup_cons.mp hnodup).2]

/-- **Conditional mutual information chain-rule decomposition of `entropyGap`**:
for any nodup list `l : List ι` with `l.toFinset = I`,
$\Delta(I; S) = \sum_{j=0}^{|l|-2} I(X_{l_{j+1}}; (X_{l_0}, \dots, X_{l_j}) \mid S)$. -/
theorem entropyGap_eq_sum_condMutualInfo {Ω ι V Z : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (X : ι → Ω → V) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) {S : Ω → Z} (hS : AEMeasurable S P)
    (I : Finset ι) (l : List ι) (hnodup : l.Nodup) (hl : l.toFinset = I) :
    entropyGap X P I S =
      ∑ j : Fin (l.length - 1),
        condMutualInfoRVReal (X l[j.1 + 1]) (fun ω (r : Fin (j.1 + 1)) ↦ X l[r.1] ω) S P := by
  rw [entropyGap_def, ← hl, condEntropyRVReal_coordBlock_eq_sum_fin_list X S P hX hS l hnodup,
    sum_toFinset_eq_fin_sum l hnodup fun i ↦ condEntropyRVReal (X i) S P]
  rcases Nat.eq_zero_or_pos l.length with hlen0 | hlen_pos
  · simp [hlen0]
  · obtain ⟨m, hlen⟩ := Nat.exists_eq_succ_of_ne_zero hlen_pos.ne'
    let e_len : Fin (m + 1) ≃ Fin l.length := (Fin.castOrderIso hlen.symm).toEquiv
    have hs1 :
        (∑ j : Fin l.length, condEntropyRVReal (X l[j.1]) S P) =
          ∑ j : Fin (m + 1), condEntropyRVReal (X l[(e_len j).1]) S P :=
      (Fintype.sum_equiv e_len _ _ fun _ ↦ rfl).symm
    have hs2 :
        (∑ j : Fin l.length,
          condEntropyRVReal (X l[j.1]) (fun ω ↦ (S ω, fun r : Fin j.1 ↦ X l[r.1] ω)) P) =
          ∑ j : Fin (m + 1),
            condEntropyRVReal (X l[(e_len j).1])
              (fun ω ↦ (S ω, fun r : Fin (e_len j).1 ↦ X l[r.1] ω)) P :=
      (Fintype.sum_equiv e_len _ _ fun _ ↦ rfl).symm
    have hzero : condEntropyRVReal (X l[(e_len 0).1])
        (fun ω ↦ (S ω, fun r : Fin (e_len 0).1 ↦ X l[r.1] ω)) P =
        condEntropyRVReal (X l[(e_len 0).1]) S P := by
      let e0 : Z × (∀ r : Fin (e_len 0).1, V) ≃ᵐ Z :=
        { toEquiv :=
            { toFun := Prod.fst
              invFun := fun z ↦ (z, fun r ↦ False.elim (Nat.not_lt_zero r.1 r.isLt))
              left_inv := fun ⟨_, _⟩ ↦
                Prod.ext rfl (funext fun r ↦ False.elim (Nat.not_lt_zero r.1 r.isLt))
              right_inv := fun _ ↦ rfl }
          measurable_toFun := measurable_fst
          measurable_invFun := Measurable.of_discrete }
      have hcomp0 : e0 ∘ (fun ω ↦ (S ω, fun r : Fin (e_len 0).1 ↦ X l[r.1] ω)) = S := rfl
      rw [← hcomp0]
      exact (condEntropyRVReal_comp_equiv_right e0 (hX l[(e_len 0).1])
        (hS.prodMk (AEMeasurable.of_eval fun r ↦ hX l[r.1]))).symm
    rw [hs1, hs2, Fin.sum_univ_succ, Fin.sum_univ_succ, add_sub_add_comm]
    refine Eq.trans (congrArg (· + _) (sub_eq_zero.mpr (by convert hzero.symm))) ?_
    rw [zero_add, ← Finset.sum_sub_distrib]
    let e_m : Fin m ≃ Fin (l.length - 1) :=
      (Fin.castOrderIso (by rw [hlen, Nat.succ_sub_one])).toEquiv
    refine Fintype.sum_equiv e_m _ _ fun j ↦ ?_
    have hj_succ : (e_len j.succ).1 = j.1 + 1 := rfl
    have he_val : (e_m j).1 = j.1 := rfl
    have hswap :
        condEntropyRVReal (X l[(e_len j.succ).1])
            (fun ω ↦ (S ω, fun r : Fin (e_len j.succ).1 ↦ X l[r.1] ω)) P =
          condEntropyRVReal (X l[j.1 + 1])
            (fun ω ↦ ((fun r : Fin (j.1 + 1) ↦ X l[r.1] ω), S ω)) P := by
      let e_s : Z × (∀ r : Fin (e_len j.succ).1, V) ≃ᵐ (∀ r : Fin (j.1 + 1), V) × Z :=
        { toEquiv :=
            { toFun := fun p ↦ (fun r ↦ p.2 ⟨r.1, by omega⟩, p.1)
              invFun := fun p ↦ (p.2, fun r ↦ p.1 ⟨r.1, by omega⟩)
              left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
              right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ rfl) rfl }
          measurable_toFun := Measurable.of_discrete
          measurable_invFun := Measurable.of_discrete }
      have hcomp_s : e_s ∘ (fun ω ↦ (S ω, fun r : Fin (e_len j.succ).1 ↦ X l[r.1] ω)) =
          fun ω ↦ ((fun r : Fin (j.1 + 1) ↦ X l[r.1] ω), S ω) := rfl
      rw [← hcomp_s]
      simp only [hj_succ]
      exact (condEntropyRVReal_comp_equiv_right e_s (hX l[j.1 + 1])
        (hS.prodMk (AEMeasurable.of_eval fun r ↦ hX l[r.1]))).symm
    rw [hswap]; simp only [hj_succ, he_val]
    exact (condMutualInfoRVReal_eq_cond_sub (hX l[j.1 + 1])
      (AEMeasurable.of_eval fun r : Fin (j.1 + 1) ↦ hX l[r.1]) hS).symm

end ParallelBoundsAndGap

/-! ### 4. Forward Masking Process and Continuous-Time MDLM Loss -/

section MDLMForwardAndLoss

/-- Single-coordinate forward masking kernel (`eq:forward_process`): reveals `some v` with
probability `1 - t` and masks to `none` (`[MASK]`) with probability `t`. -/
def forwardMaskCoordPMF {V : Type*} [Fintype V] (v : V) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    PMF (Option V) := by
  classical
  exact PMF.ofFintype
    (fun m ↦ match m with
      | none => ENNReal.ofReal t
      | some w => if w = v then ENNReal.ofReal (1 - t) else 0)
    (by
      rw [Fintype.sum_option, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true, ← ENNReal.ofReal_add ht.1 (sub_nonneg.mpr ht.2),
        add_sub_cancel, ENNReal.ofReal_one])

lemma forwardMaskCoordPMF_def {V : Type*} [Fintype V] (v : V) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) [DecidableEq V] :
    (forwardMaskCoordPMF v t ht : Option V → ℝ≥0∞) = fun m ↦ match m with
      | none => ENNReal.ofReal t
      | some w => if w = v then ENNReal.ofReal (1 - t) else 0 := by
  ext m; cases m with
  | none => rfl
  | some w => by_cases hw : w = v <;> simp [forwardMaskCoordPMF, hw]

@[simp, grind =] lemma forwardMaskCoordPMF_none {V : Type*} [Fintype V] (v : V) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    forwardMaskCoordPMF v t ht none = ENNReal.ofReal t := by rfl

@[simp, grind =] lemma forwardMaskCoordPMF_some {V : Type*} [Fintype V] (v w : V) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) [DecidableEq V] :
    forwardMaskCoordPMF v t ht (some w) =
      if w = v then ENNReal.ofReal (1 - t) else 0 := by
  by_cases hw : w = v <;> simp [forwardMaskCoordPMF, hw]

/-- At `t = 0`, `forwardMaskCoordPMF v 0` places all mass on `some v`. -/
theorem forwardMaskCoordPMF_zero {V : Type*} [Fintype V] (v : V) :
    forwardMaskCoordPMF v 0 (Set.left_mem_Icc.mpr zero_le_one) = PMF.pure (some v) := by
  classical
  ext m; cases m with
  | none => simp [PMF.pure_apply]
  | some w =>
    by_cases hw : w = v
    · subst hw; simp [PMF.pure_apply]
    · simp [PMF.pure_apply, hw]

/-- At `t = 1`, `forwardMaskCoordPMF v 1` places all mass on `none` (`[MASK]`). -/
theorem forwardMaskCoordPMF_one {V : Type*} [Fintype V] (v : V) :
    forwardMaskCoordPMF v 1 (Set.right_mem_Icc.mpr zero_le_one) = PMF.pure none := by
  classical
  ext m; cases m with
  | none => simp [PMF.pure_apply]
  | some w => simp [PMF.pure_apply]

/-- Sequence-level independent forward masking distribution `q(M_t | x)` (`eq:forward_process`)
on `Fin G → Option V`. -/
def forwardMaskSeqPMF {V : Type*} [Fintype V] {G : ℕ} (x : Fin G → V) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : PMF (Fin G → Option V) :=
  PMF.pi fun i ↦ forwardMaskCoordPMF (x i) t ht

lemma forwardMaskSeqPMF_def {V : Type*} [Fintype V] {G : ℕ} (x : Fin G → V) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    forwardMaskSeqPMF x t ht = PMF.pi fun i ↦ forwardMaskCoordPMF (x i) t ht := by rfl

@[simp, grind =] lemma forwardMaskSeqPMF_apply {V : Type*} [Fintype V] {G : ℕ} (x : Fin G → V)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (m : Fin G → Option V) :
    forwardMaskSeqPMF x t ht m = ∏ i : Fin G, forwardMaskCoordPMF (x i) t ht (m i) := by rfl

/-- At `t = 0`, `forwardMaskSeqPMF x 0` is concentrated on the unmasked sequence `some ∘ x`. -/
theorem forwardMaskSeqPMF_zero {V : Type*} [Fintype V] {G : ℕ} (x : Fin G → V) :
    forwardMaskSeqPMF x 0 (Set.left_mem_Icc.mpr zero_le_one) =
      PMF.pure (fun i ↦ some (x i)) := by
  classical
  ext m
  by_cases hm : m = fun i ↦ some (x i)
  · subst hm; simp [PMF.pure_apply, forwardMaskCoordPMF_zero]
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin G, m i₀ ≠ some (x i₀) := by by_contra! h; exact hm (funext h)
    have hzero : forwardMaskCoordPMF (x i₀) 0 (Set.left_mem_Icc.mpr zero_le_one) (m i₀) = 0 := by
      rw [forwardMaskCoordPMF_zero, PMF.pure_apply, ite_eq_right]
      exact fun h ↦ False.elim (hi₀ h)
    rw [forwardMaskSeqPMF_apply, Finset.prod_eq_zero (Finset.mem_univ i₀) hzero,
      PMF.pure_apply, ite_eq_right]
    exact fun h ↦ False.elim (hm h)

/-- At `t = 1`, `forwardMaskSeqPMF x 1` is concentrated on `fun _ ↦ none`. -/
theorem forwardMaskSeqPMF_one {V : Type*} [Fintype V] {G : ℕ} (x : Fin G → V) :
    forwardMaskSeqPMF x 1 (Set.right_mem_Icc.mpr zero_le_one) = PMF.pure (fun _ ↦ none) := by
  classical
  ext m
  by_cases hm : m = fun _ ↦ none
  · subst hm; simp [PMF.pure_apply, forwardMaskCoordPMF_one]
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin G, m i₀ ≠ none := by by_contra! h; exact hm (funext h)
    have hzero : forwardMaskCoordPMF (x i₀) 1 (Set.right_mem_Icc.mpr zero_le_one) (m i₀) = 0 := by
      rw [forwardMaskCoordPMF_one, PMF.pure_apply, ite_eq_right]
      exact fun h ↦ False.elim (hi₀ h)
    rw [forwardMaskSeqPMF_apply, Finset.prod_eq_zero (Finset.mem_univ i₀) hzero,
      PMF.pure_apply, ite_eq_right]
    exact fun h ↦ False.elim (hm h)

/-- Fixed-time $1/t$-reweighted masked cross-entropy integrand in `eq:mdlm_loss`:
$\frac{1}{t}\, \mathbb{E}_{x \sim p_{\mathrm{data}}}\,\mathbb{E}_{m \sim q(\cdot \mid x, t)}
\sum_{i=1}^G \mathbf{1}[m_i = \texttt{none}]\, (-\log q_\theta(m)_i(x_i))$. -/
def mdlmStepLoss {V : Type*} [Fintype V] {G : ℕ} (pData : PMF (Fin G → V))
    (denoiser : (Fin G → Option V) → Fin G → PMF V) (t : ℝ) : ℝ :=
  if ht : t ∈ Set.Ioc (0 : ℝ) 1 then
    t⁻¹ * ∑ x : Fin G → V, (pData x).toReal *
      ∑ m : Fin G → Option V, (forwardMaskSeqPMF x t (Set.Ioc_subset_Icc_self ht) m).toReal *
        ∑ i : Fin G, if m i = none then -Real.log (denoiser m i (x i)).toReal else 0
  else 0

lemma mdlmStepLoss_def {V : Type*} [Fintype V] {G : ℕ} (pData : PMF (Fin G → V))
    (denoiser : (Fin G → Option V) → Fin G → PMF V) (t : ℝ) :
    mdlmStepLoss pData denoiser t =
      if ht : t ∈ Set.Ioc (0 : ℝ) 1 then
        t⁻¹ * ∑ x : Fin G → V, (pData x).toReal *
          ∑ m : Fin G → Option V, (forwardMaskSeqPMF x t (Set.Ioc_subset_Icc_self ht) m).toReal *
            ∑ i : Fin G, if m i = none then -Real.log (denoiser m i (x i)).toReal else 0
      else 0 := by rfl

/-- Continuous-time MDLM training objective (`eq:mdlm_loss`):
$\mathcal{L}_{\mathrm{MDLM}}(\theta) =
\int_0^1 \frac{1}{t}\,\mathbb{E}_{x \sim p_{\mathrm{data}},\, m \sim q_t(\cdot \mid x)}
\bigl[\sum_{i : m_i = \texttt{none}} -\log q_\theta(x_i \mid m)\bigr]\, dt$. -/
def mdlmExpectedCELoss {V : Type*} [Fintype V] {G : ℕ} (pData : PMF (Fin G → V))
    (denoiser : (Fin G → Option V) → Fin G → PMF V) : ℝ :=
  ∫ t in (0 : ℝ)..1, mdlmStepLoss pData denoiser t

lemma mdlmExpectedCELoss_def {V : Type*} [Fintype V] {G : ℕ} (pData : PMF (Fin G → V))
    (denoiser : (Fin G → Option V) → Fin G → PMF V) :
    mdlmExpectedCELoss pData denoiser =
      ∫ t in (0 : ℝ)..1, mdlmStepLoss pData denoiser t := by rfl

/-- When the denoiser assigns positive probability to every token on every masked sequence,
`mdlmStepLoss pData denoiser` is nonnegative everywhere on `ℝ`. -/
theorem mdlmStepLoss_nonneg {V : Type*} [Fintype V] {G : ℕ} (pData : PMF (Fin G → V))
    (denoiser : (Fin G → Option V) → Fin G → PMF V)
    (hpos : ∀ m i v, denoiser m i v ≠ 0) (t : ℝ) :
    0 ≤ mdlmStepLoss pData denoiser t := by
  rw [mdlmStepLoss_def]
  by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
  · rw [dite_eq_left ht]
    refine mul_nonneg (inv_nonneg.mpr ht.1.le)
      (Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun m _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun i _ ↦ ?_)))
    split_ifs
    · have hlt : 0 < (denoiser m i (x i)).toReal :=
        ENNReal.toReal_pos (hpos m i (x i)) (PMF.apply_ne_top (denoiser m i) (x i))
      have hle : (denoiser m i (x i)).toReal ≤ 1 :=
        ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (denoiser m i) (x i))
      exact neg_nonneg.mpr (Real.log_nonpos hlt.le hle)
    · exact le_rfl
  · rw [dite_eq_right ht]

private noncomputable def mdlmCoordPoly {V : Type*} {G : ℕ} [DecidableEq V] (x : Fin G → V)
    (m : Fin G → Option V) (i : Fin G) (t : ℝ) : ℝ :=
  match m i with | none => t | some w => if w = x i then 1 - t else 0

private lemma continuous_mdlmCoordPoly {V : Type*} {G : ℕ} [DecidableEq V]
    (x : Fin G → V) (m : Fin G → Option V) (i : Fin G) :
    Continuous (fun t ↦ mdlmCoordPoly x m i t) := by
  dsimp only [mdlmCoordPoly]
  cases m i with
  | none => exact continuous_id
  | some w =>
    by_cases hw : w = x i
    · simp only [hw, ite_true]; exact continuous_const.sub continuous_id
    · simp only [hw, ite_false]; exact continuous_const

private noncomputable def mdlmPolyTerm {V : Type*} {G : ℕ}
    (denoiser : (Fin G → Option V) → Fin G → PMF V) [DecidableEq V]
    (x : Fin G → V) (m : Fin G → Option V) (t : ℝ) : ℝ :=
  if h : ∃ i : Fin G, m i = none then
    (∏ i ∈ Finset.univ.erase (Classical.choose h), mdlmCoordPoly x m i t) *
      ∑ i : Fin G, if m i = none then -Real.log (denoiser m i (x i)).toReal else 0
  else 0

private lemma mdlmStepLoss_eq_poly_on_Ioc {V : Type*} [Fintype V] {G : ℕ}
    (pData : PMF (Fin G → V)) (denoiser : (Fin G → Option V) → Fin G → PMF V) [DecidableEq V] :
    ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      mdlmStepLoss pData denoiser t =
        ∑ x : Fin G → V, (pData x).toReal *
          ∑ m : Fin G → Option V, mdlmPolyTerm denoiser x m t := by
  intro t ht
  rw [mdlmStepLoss_def, dite_eq_left ht, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_left_comm, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [mdlmPolyTerm]
  by_cases hnone : ∃ i : Fin G, m i = none
  · rw [dite_eq_left hnone]
    let i₀ := Classical.choose hnone
    have hi₀ : m i₀ = none := Classical.choose_spec hnone
    have hcoord : ∀ i : Fin G,
        (forwardMaskCoordPMF (x i) t (Set.Ioc_subset_Icc_self ht) (m i)).toReal =
          mdlmCoordPoly x m i t := fun i ↦ by
      cases hmi : m i with
      | none => simp [mdlmCoordPoly, hmi, ENNReal.toReal_ofReal ht.1.le]
      | some w =>
        simp only [forwardMaskCoordPMF_some, mdlmCoordPoly, hmi]
        by_cases hw : w = x i
        · simp [hw, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]
        · simp [hw]
    have hseq : (forwardMaskSeqPMF x t (Set.Ioc_subset_Icc_self ht) m).toReal =
        t * ∏ i ∈ Finset.univ.erase i₀, mdlmCoordPoly x m i t := by
      rw [forwardMaskSeqPMF_apply, ENNReal.toReal_prod]
      simp_rw [hcoord]
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ mdlmCoordPoly x m i t) (Finset.mem_univ i₀)]
      simp [mdlmCoordPoly, hi₀]
    rw [hseq, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul]
  · rw [dite_eq_right hnone]
    have hsum0 :
        (∑ i : Fin G, if m i = none then -Real.log (denoiser m i (x i)).toReal else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        split_ifs with hi
        · exact False.elim (hnone ⟨i, hi⟩)
        · rfl
    simp [hsum0]

/-- Continuity of the polynomial extension on `Set.Icc 0 1` yields
`IntervalIntegrable (mdlmStepLoss pData denoiser) volume 0 1`. -/
theorem intervalIntegrable_mdlmStepLoss {V : Type*} [Fintype V] {G : ℕ} (pData : PMF (Fin G → V))
    (denoiser : (Fin G → Option V) → Fin G → PMF V) :
    IntervalIntegrable (mdlmStepLoss pData denoiser) volume 0 1 := by
  let _ := Classical.decEq V
  let poly : ℝ → ℝ := fun t ↦
    ∑ x : Fin G → V, (pData x).toReal * ∑ m : Fin G → Option V, mdlmPolyTerm denoiser x m t
  have hcont_term : ∀ x m, Continuous (fun t ↦ mdlmPolyTerm denoiser x m t) := fun x m ↦ by
    dsimp only [mdlmPolyTerm]
    by_cases hnone : ∃ i : Fin G, m i = none
    · simp only [dite_eq_left hnone]
      exact (continuous_finsetProd _ fun i _ ↦ continuous_mdlmCoordPoly x m i).mul continuous_const
    · simp only [dite_eq_right hnone]; exact continuous_const
  have hcont : Continuous poly :=
    continuous_finsetSum Finset.univ fun x _ ↦
      continuous_const.mul (continuous_finsetSum Finset.univ fun m _ ↦ hcont_term x m)
  refine (intervalIntegrable_congr fun t ht ↦ ?_).mp (hcont.intervalIntegrable 0 1)
  rw [Set.uIoc_of_le zero_le_one] at ht
  exact (mdlmStepLoss_eq_poly_on_Ioc pData denoiser t ht).symm

/-- Nonnegativity of the continuous-time MDLM cross-entropy objective `mdlmExpectedCELoss`
whenever the denoiser assigns positive probability to every token. -/
theorem mdlmExpectedCELoss_nonneg {V : Type*} [Fintype V] {G : ℕ} (pData : PMF (Fin G → V))
    (denoiser : (Fin G → Option V) → Fin G → PMF V)
    (hpos : ∀ m i v, denoiser m i v ≠ 0) :
    0 ≤ mdlmExpectedCELoss pData denoiser := by
  rw [mdlmExpectedCELoss_def, intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_nonneg measurableSet_Ioc fun t _ ↦ mdlmStepLoss_nonneg pData denoiser hpos t

end MDLMForwardAndLoss

end Papers.arxiv_2506_19037

end
