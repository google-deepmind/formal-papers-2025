module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinghui Chen, Edward Furman, X. Sheldon
   Lin, "Static marginal expected shortfall: Systemic risk measurement under dependence
   uncertainty", arXiv:2504.19953 (v2), https://arxiv.org/abs/2504.19953. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19953.UnconstrainedAndFactorBounds

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Real

/-!
# Continuous Marginals, Countermonotonicity Sharpness, and Source Discrepancies

Formalization of Section 2 (`\label{cont case}`, `\label{sharpness condition}`,
`\label{symmetric margin}`, `\label{jointly mixable margin}`) and Appendices B--C of
`MES_under_dependence_uncertainty_v4.tex` (`arXiv:2504.19953v2`), together with constructive
counterexamples to three source claims.

## Main declarations

* `Papers.«arxiv-2504.19953».lesRisk_one_sub_le_mesRisk_of_cdf_eq`,
  `Papers.«arxiv-2504.19953».lesRisk_one_sub_le_mesRisk_of_continuous_cdf`,
  `Papers.«arxiv-2504.19953».lesRisk_one_sub_le_unconstrainedContLowerBound_of_continuous_cdf`,
  `Papers.«arxiv-2504.19953».unconstrainedContUpperBound_eq_esRisk`,
  `Papers.«arxiv-2504.19953».continuous_cdf_comonotoneSum`,
  `Papers.«arxiv-2504.19953».unconstrainedContUpperBound_eq_esRisk_of_continuous_cdf`,
  `Papers.«arxiv-2504.19953».unconstrainedContUpperBound_eq_mesRisk_comonotone`,
  `Papers.«arxiv-2504.19953».isPConcentrated_comonotone`,
  `Papers.«arxiv-2504.19953».mesRisk_aggRisk_eq_esRisk_of_isPConcentrated`.
* `Papers.«arxiv-2504.19953».mesRisk_eq_antimonotone_of_isCountermonotone`,
  `Papers.«arxiv-2504.19953».unconstrainedContLowerBound_eq_mesRisk_of_isCountermonotone`,
  `Papers.«arxiv-2504.19953».mesRisk_eq_condAntimonotone_of_ae_isCountermonotone`.
* `Papers.«arxiv-2504.19953».antimonotoneSumVector`,
  `Papers.«arxiv-2504.19953».quantile_add_quantile_one_sub_eq_of_symmetric`,
  `Papers.«arxiv-2504.19953».aggRisk_symmetric_ae`,
  `Papers.«arxiv-2504.19953».isCountermonotone_symmetric`,
  `Papers.«arxiv-2504.19953».continuous_cdf_aggRisk_symmetric`,
  `Papers.«arxiv-2504.19953».mesRisk_symmetric_eq_lesRisk`,
  `Papers.«arxiv-2504.19953».unconstrainedContLowerBound_symmetric_eq_lesRisk`,
  `Papers.«arxiv-2504.19953».quantile_add_quantile_one_sub_eq_of_isJointlyMixable`,
  `Papers.«arxiv-2504.19953».aggRisk_jointlyMixable_ae`,
  `Papers.«arxiv-2504.19953».isCountermonotone_jointlyMixable`,
  `Papers.«arxiv-2504.19953».continuous_cdf_aggRisk_jointlyMixable`,
  `Papers.«arxiv-2504.19953».mesRisk_jointlyMixable_eq_lesRisk`,
  `Papers.«arxiv-2504.19953».unconstrainedContLowerBound_jointlyMixable_eq_lesRisk`.
* `Papers.«arxiv-2504.19953».exists_continuous_marginals_mesRisk_gt_esRisk`,
  `Papers.«arxiv-2504.19953».exists_mesRisk_eq_lesRisk_not_isCountermonotone`,
  `Papers.«arxiv-2504.19953».exists_jointlyMixable_fin2_degenerate_aggRisk`,
  `Papers.«arxiv-2504.19953».exists_symmetric_fin2_degenerate_aggRisk`,
  `Papers.«arxiv-2504.19953».exists_symmetric_fin1_comonotone_aggRisk`.

## Formalization notes

1. In `\label{upper bound}` and `\label{cont case}`, continuity of marginal CDFs $F_i$ alone does
   not rule out an atom in $S$ with $F_S(\mathrm{VaR}_p(S)) > p$
   (`exists_continuous_marginals_mesRisk_gt_esRisk`, where $\mathrm{MES}_{1/2}(X_1, S) = 5/6 >
   3/4 = \mathrm{ES}_{1/2}(X_1)$); $F_S(\mathrm{VaR}_p(S)) = p$ is required.
2. In `\label{sharpness condition}`, countermonotonicity of $(X_j, S)$ is sufficient for
   lower-bound attainment but not necessary (`exists_mesRisk_eq_lesRisk_not_isCountermonotone`).
3. In `\label{jointly mixable margin}`, when $d = 2$ and $(F_1, F_2)$ is jointly mixable with
   center $c$, $S = c$ a.s. (`exists_jointlyMixable_fin2_degenerate_aggRisk`), so
   $F_S(\mathrm{VaR}_p(S)) = 1 \neq p$ and $\mathbb{P}(S > \mathrm{VaR}_p(S)) = 0$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_19953

/-! ### 3. Continuous Marginals and Risk Concentration -/

section ContinuousAndPConcentrated

/-- **Lower bound `LES_{1-p}(X) ≤ MES_p(X, S)`** when `F_S(VaR_p(S)) = p` and
`F_X(VaR_{1-p}(X)) = 1 - p`. -/
theorem lesRisk_one_sub_le_mesRisk_of_cdf_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X S : Ω → ℝ}
    (hX : Integrable X P) (hS : Measurable S) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hScdf : cdf (P.map S) (varRisk P p S) = p)
    (hXcdf : cdf (P.map X) (varRisk P (1 - p) X) = 1 - p) :
    lesRisk P (1 - p) X ≤ mesRisk P p X S := by
  rw [lesRisk_def, leftExpectedShortfall_eq_quantile_integral hX
    ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩ hXcdf]
  exact inv_one_sub_mul_integral_quantile_le_mesRisk_of_cdf_eq hX hS hp hScdf

/-- **Lower bound `LES_{1-p}(X) ≤ MES_p(X, S)`** when `F_S(VaR_p(S)) = p` and `F_X` is
continuous. -/
theorem lesRisk_one_sub_le_mesRisk_of_continuous_cdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X S : Ω → ℝ}
    (hX : Integrable X P) (hS : Measurable S) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hScdf : cdf (P.map S) (varRisk P p S) = p)
    (hXcont : Continuous (cdf (P.map X))) :
    lesRisk P (1 - p) X ≤ mesRisk P p X S :=
  lesRisk_one_sub_le_mesRisk_of_cdf_eq hX hS hp hScdf
    (cdf_rvValueAtRisk_eq_of_continuous_cdf hXcont ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩)

/-- **Unconstrained lower bound dominates `LES_{1-p}`**: when `F j` is integrable with a
continuous CDF and `unconstrainedContMesSet F j p` is nonempty, `LES_{1-p}(F j)` is at most
`unconstrainedContLowerBound F j p`. -/
theorem lesRisk_one_sub_le_unconstrainedContLowerBound_of_continuous_cdf {d : ℕ}
    (F : Fin d → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)] (j : Fin d)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hInt : Integrable id (F j))
    (hcont : Continuous (cdf (F j))) (hne : (unconstrainedContMesSet F j p).Nonempty) :
    lesRisk (F j) (1 - p) id ≤ unconstrainedContLowerBound F j p := by
  refine le_csInf hne ?_
  rintro r ⟨Ω, _, P, hP, X, hX, hmap, hcdf, rfl⟩
  have hle := inv_one_sub_mul_integral_quantile_le_mesRisk_of_cdf_eq
    (integrable_of_map_eq_id (hX j) (hmap j) hInt) (measurable_aggRisk hX) hp hcdf
  have hp' : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
  have hcdfj : cdf ((F j).map id) (rvValueAtRisk (F j) (1 - p) id) = 1 - p :=
    cdf_rvValueAtRisk_eq_of_continuous_cdf (by rwa [Measure.map_id]) hp'
  rw [lesRisk_def, leftExpectedShortfall_eq_quantile_integral hInt hp' hcdfj, Measure.map_id]
  rwa [hmap j] at hle

/-- **unconstrained upper bound equals `ES_p`**: when the
comonotonic sum `S^c(u) = ∑ i, (F i).quantile u` satisfies `F_{S^c}(VaR_p(S^c)) = p`, the
unconstrained continuous-VaR upper bound equals `(1 - p)⁻¹ * ∫ u in Ioo p 1, (F j).quantile u`. -/
theorem unconstrainedContUpperBound_eq_esRisk {d : ℕ} (F : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (F i)] (j : Fin d) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hInt : Integrable id (F j))
    (hSc : cdf (unitUniformMeasure.map (fun u : ℝ ↦ ∑ i, (F i).quantile u))
      (varRisk unitUniformMeasure p (fun u : ℝ ↦ ∑ i, (F i).quantile u)) = p) :
    unconstrainedContUpperBound F j p =
      (1 - p)⁻¹ * ∫ u in Set.Ioo p 1, (F j).quantile u := by
  let Xc : Fin d → ℝ → ℝ := fun i u ↦ (F i).quantile u
  have hXc_m : ∀ i, Measurable (Xc i) := fun i ↦ Measure.measurable_quantile (F i)
  have hXc_law : ∀ i, unitUniformMeasure.map (Xc i) = F i := fun i ↦ map_unitUniform_quantile (F i)
  have hSc_m : Measurable (aggRisk Xc) := measurable_aggRisk hXc_m
  set s := varRisk unitUniformMeasure p (aggRisk Xc)
  have hs_eq : rvValueAtRisk unitUniformMeasure p (aggRisk Xc) = s := rfl
  have hSc' : cdf (unitUniformMeasure.map (aggRisk Xc)) s = p := hSc
  have hSc_mono : MonotoneOn (aggRisk Xc) (Set.Ioo 0 1) :=
    fun u hu v hv huv ↦ Finset.sum_le_sum fun i _ ↦ Measure.monotoneOn_quantile (F i) hu hv huv
  let A : Set ℝ := Set.Ioo 0 1 ∩ (aggRisk Xc ⁻¹' Set.Ioi s)
  have hA_ae_S : (A : Set ℝ) =ᵐ[unitUniformMeasure] aggRisk Xc ⁻¹' Set.Ioi s := by
    filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu; simp [A, hu]
  have hA_mass : unitUniformMeasure.real A = 1 - p := by
    rw [measureReal_congr hA_ae_S, ← map_measureReal_apply hSc_m measurableSet_Ioi,
      Measure.measureReal_Ioi_eq_one_sub_cdf, hSc']
  have hB_mass : unitUniformMeasure.real (Set.Ioo p 1) = 1 - p :=
    unitUniform_real_Ioo hp.1.le hp.2.le le_rfl
  have hnest : A ⊆ Set.Ioo p 1 ∨ Set.Ioo p 1 ⊆ A := by
    by_cases hex : ∃ u ∈ A, u ≤ p
    · right; rcases hex with ⟨u, ⟨huIoo, huS⟩, hup⟩; intro v hv
      have hvIoo : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1.trans hv.1, hv.2⟩
      exact ⟨hvIoo, lt_of_lt_of_le huS (hSc_mono huIoo hvIoo (hup.trans hv.1.le))⟩
    · left; push Not at hex; intro u hu; exact ⟨hex u hu, hu.1.2⟩
  have hA_ae_B : (A : Set ℝ) =ᵐ[unitUniformMeasure] Set.Ioo p 1 := by
    rcases hnest with hAB | hBA
    · exact ae_eq_of_subset_of_measureReal_eq hAB
        (measurableSet_Ioo.inter (measurableSet_Ioi.preimage hSc_m)) (hA_mass.trans hB_mass.symm)
    · exact (ae_eq_of_subset_of_measureReal_eq hBA measurableSet_Ioo
        (hB_mass.trans hA_mass.symm)).symm
  have hmes_eq : mesRisk unitUniformMeasure p (Xc j) (aggRisk Xc) =
      (1 - p)⁻¹ * ∫ u in Set.Ioo p 1, (F j).quantile u := by
    rw [mesRisk_apply, hs_eq, cond_congr_ae (hA_ae_S.symm.trans hA_ae_B),
      integral_cond_eq_inv_mul_setIntegral,
      unitUniform_inv_mul_setIntegral_Ioo hp.1.le hp.2.le le_rfl]
  have hmem : (1 - p)⁻¹ * ∫ u in Set.Ioo p 1, (F j).quantile u ∈
      unconstrainedContMesSet F j p := by
    rw [← hmes_eq]
    have h := mem_unconstrainedContMesSet_of_law hXc_m j hSc'
    rwa [show (fun i ↦ unitUniformMeasure.map (Xc i)) = F from funext hXc_law] at h
  refine le_antisymm (csSup_le ⟨_, hmem⟩ ?_)
    (le_csSup (unconstrainedContMesSet_bddAbove F j hp hInt) hmem)
  rintro r ⟨Ω, _, P, hP, X, hX, hmap, hcdf, rfl⟩
  have hle := mesRisk_le_esRisk_of_cdf_eq
    (integrable_of_map_eq_id (hX j) (hmap j) hInt) (measurable_aggRisk hX) hp hcdf
  rwa [esRisk_apply, hmap j] at hle

/-- Whenever every marginal CDF is continuous, the comonotonic sum `∑ i, (F i).quantile u` has
a continuous CDF (for `d ≥ 1`, witnessed by `j : Fin d`). -/
theorem continuous_cdf_comonotoneSum {d : ℕ} (F : Fin d → Measure ℝ) (j : Fin d)
    (hcont : ∀ i, Continuous (cdf (F i))) :
    Continuous (cdf (unitUniformMeasure.map (fun u : ℝ ↦ ∑ i, (F i).quantile u))) := by
  let Sc : ℝ → ℝ := fun u ↦ ∑ i, (F i).quantile u
  have hSc_m : Measurable Sc :=
    Finset.measurable_sum Finset.univ fun i _ ↦ Measure.measurable_quantile (F i)
  have : IsProbabilityMeasure (unitUniformMeasure.map Sc) :=
    (Measure.isProbabilityMeasure_map_iff hSc_m.aemeasurable).mpr inferInstance
  have hstrict : StrictMonoOn Sc (Set.Ioo (0 : ℝ) 1) := by
    intro u hu v hv huv
    have hne : (F j).quantile u ≠ (F j).quantile v := by
      intro heq
      have h1 := Measure.cdf_quantile (F j) (hcont j) hu.1 hu.2
      have h2 := Measure.cdf_quantile (F j) (hcont j) hv.1 hv.2
      rw [heq, h2] at h1; exact huv.ne h1.symm
    exact Finset.sum_lt_sum (fun i _ ↦ Measure.monotoneOn_quantile (F i) hu hv huv.le)
      ⟨j, Finset.mem_univ j, lt_of_le_of_ne (Measure.monotoneOn_quantile (F j) hu hv huv.le) hne⟩
  have hnull : NullSingletonClass (unitUniformMeasure.map Sc) := ⟨fun x ↦ by
    rw [Measure.map_apply hSc_m (measurableSet_singleton x), unitUniformMeasure_eq_Ioo,
      Measure.restrict_apply ((measurableSet_singleton x).preimage hSc_m)]
    have hsub : (Sc ⁻¹' {x} ∩ Set.Ioo (0 : ℝ) 1).Subsingleton :=
      fun u hu v hv ↦ hstrict.injOn hu.2 hv.2 (hu.1.trans hv.1.symm)
    exact hsub.measure_zero volume⟩
  exact continuous_cdf_of_nullSingletonClass (unitUniformMeasure.map Sc)

/-- **continuous marginal CDFs**: when every marginal CDF `F i`
is continuous, `unconstrainedContUpperBound F j p = (1 - p)⁻¹ * ∫ u in Ioo p 1, (F j).quantile u`.
-/
theorem unconstrainedContUpperBound_eq_esRisk_of_continuous_cdf {d : ℕ}
    (F : Fin d → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)] (j : Fin d)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hInt : Integrable id (F j))
    (hcont : ∀ i, Continuous (cdf (F i))) :
    unconstrainedContUpperBound F j p =
      (1 - p)⁻¹ * ∫ u in Set.Ioo p 1, (F j).quantile u :=
  unconstrainedContUpperBound_eq_esRisk F j hp hInt
    (cdf_rvValueAtRisk_eq_of_continuous_cdf (continuous_cdf_comonotoneSum F j hcont) hp)

/-- Valid upper cross-link equality: when every marginal CDF is continuous and `F_S(VaR_p(S)) = p`,
`unconstrainedContUpperBound F j p` equals `MES_p(X_j^c, S^c)`. -/
theorem unconstrainedContUpperBound_eq_mesRisk_comonotone {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {F : Fin d → Measure ℝ}
    [∀ i, IsProbabilityMeasure (F i)] {X : Fin d → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, P.map (X i) = F i)
    (j : Fin d) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hInt : Integrable id (F j))
    (hcont : ∀ i, Continuous (cdf (F i)))
    (hcdf : cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = p) :
    unconstrainedContUpperBound F j p =
      mesRisk unitUniformMeasure p (fun u ↦ (P.map (X j)).quantile u)
        (fun u ↦ (P.map (aggRisk X)).quantile u) := by
  have hS : Measurable (aggRisk X) := measurable_aggRisk hX
  set νS := P.map (aggRisk X)
  set s := νS.quantile p
  have : IsProbabilityMeasure νS :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  have hcdf' : cdf νS s = p := by simpa only [varRisk_apply] using hcdf
  have hvar : rvValueAtRisk unitUniformMeasure p νS.quantile = s := by
    rw [rvValueAtRisk_apply, valueAtRisk_apply, map_unitUniform_quantile νS]
  have hpre : (νS.quantile ⁻¹' Set.Ioi s : Set ℝ) =ᵐ[unitUniformMeasure] Set.Ioo p 1 := by
    simpa [s, hcdf'] using preimage_quantile_Ioi_ae_eq_Ioo νS p
  have heq : mesRisk unitUniformMeasure p (fun u ↦ (P.map (X j)).quantile u)
        (fun u ↦ νS.quantile u) =
      (1 - p)⁻¹ * ∫ u in Set.Ioo p 1, (F j).quantile u := by
    rw [mesRisk_apply]
    change ∫ u, (P.map (X j)).quantile u ∂(unitUniformMeasure[|
      νS.quantile ⁻¹' Set.Ioi (rvValueAtRisk unitUniformMeasure p νS.quantile)]) = _
    rw [hvar, cond_congr_ae hpre, integral_cond_eq_inv_mul_setIntegral,
      unitUniform_inv_mul_setIntegral_Ioo hp.1.le hp.2.le le_rfl, hmap j]
  rw [heq, unconstrainedContUpperBound_eq_esRisk_of_continuous_cdf F j hp hInt hcont]

/-- The comonotonic quantile vector `X^c_i(u) = (F i).quantile u` is `p`-concentrated on
`(ℝ, unitUniformMeasure)` with common `p`-tail event `Set.Ioo p 1`. -/
theorem isPConcentrated_comonotone {d : ℕ} (F : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (F i)] {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    IsPConcentrated unitUniformMeasure p (fun i u ↦ (F i).quantile u) := by
  rw [isPConcentrated_iff]; refine ⟨Set.Ioo p 1, fun i ↦ ?_⟩; rw [isPTailEventFor_iff]
  have hvar : rvValueAtRisk unitUniformMeasure p (fun u ↦ (F i).quantile u) = (F i).quantile p := by
    rw [rvValueAtRisk_apply, valueAtRisk_apply, map_unitUniform_quantile (F i)]
  refine ⟨measurableSet_Ioo, unitUniform_real_Ioo hp.1.le hp.2.le le_rfl, ?_, ?_⟩
  · filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu huA
    rw [hvar]; exact Measure.monotoneOn_quantile (F i) hp hu huA.1.le
  · filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu huA
    rw [hvar]; exact Measure.monotoneOn_quantile (F i) hu hp
      (by by_contra hlt; push Not at hlt; exact huA ⟨hlt, hu.2⟩)

private lemma mesRisk_eq_esRisk_of_ae_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X S : Ω → ℝ}
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {A : Set Ω}
    (hA : IsPTailEventFor P p X A)
    (hcont : Continuous (cdf (P.map X))) (hInt : Integrable X P)
    (hSA : (S ⁻¹' Set.Ioi (varRisk P p S) : Set Ω) =ᵐ[P] A) :
    mesRisk P p X S = esRisk P p X := by
  obtain ⟨hA_m, hA_prob, _, hA_le⟩ := (isPTailEventFor_iff P p X A).mp hA
  let X' := hInt.aemeasurable.mk X
  have hXX' : X =ᵐ[P] X' := hInt.aemeasurable.ae_eq_mk
  have hX'm : Measurable X' := hInt.aemeasurable.measurable_mk
  have hmap : P.map X' = P.map X := Measure.map_congr hXX'.symm
  set xp := rvValueAtRisk P p X'
  have hvar_eq : rvValueAtRisk P p X = xp := by
    change rvValueAtRisk P p X = rvValueAtRisk P p X'
    rw [rvValueAtRisk_apply, rvValueAtRisk_apply, hmap]
  rw [hvar_eq] at hA_le
  have hcdf_xp : cdf (P.map X') xp = p := cdf_rvValueAtRisk_eq_of_continuous_cdf (hmap ▸ hcont) hp
  let B : Set Ω := X' ⁻¹' Set.Ioi xp
  have hB_m : MeasurableSet B := measurableSet_Ioi.preimage hX'm
  have hB_prob : P.real B = 1 - p := by
    rw [← map_measureReal_apply hX'm measurableSet_Ioi,
      Measure.measureReal_Ioi_eq_one_sub_cdf (P.map X') xp, hcdf_xp]
  have hBA_null : P (B \ A) = 0 := measure_mono_null
    (t := {ω | ¬ (X ω = X' ω ∧ (ω ∉ A → X ω ≤ xp))})
    (fun ω ⟨hωB, hωA⟩ ⟨h1, h2⟩ ↦ (hωB : xp < X' ω).not_ge (h1 ▸ h2 hωA))
    (ae_iff.mp (hXX'.and hA_le))
  have hBA_ae : (B : Set Ω) =ᵐ[P] A := by
    have hsub : P.real (B \ A) = 0 := by rw [measureReal_def, hBA_null, ENNReal.toReal_zero]
    have hinter : P.real (B ∩ A) = 1 - p := by
      have h := measureReal_sdiff_add_inter hA_m (measure_ne_top P B); linarith
    have hAB_null : P (A \ B) = 0 := by
      have h := measureReal_sdiff_add_inter hB_m (measure_ne_top P A); rw [Set.inter_comm] at h
      exact (measureReal_eq_zero_iff (measure_ne_top P _)).mp (by linarith)
    exact ae_iff.mpr (measure_mono_null (fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, not_iff] at hω; tauto)
      (measure_union_null hBA_null hAB_null))
  have hmes_eq : mesRisk P p X S = marginalExpectedShortfall P p X' X' := by
    rw [mesRisk_apply, marginalExpectedShortfall_apply, ← varRisk_def,
      cond_congr_ae (hSA.trans hBA_ae.symm)]
    exact integral_congr_ae (cond_absolutelyContinuous hXX')
  rw [hmes_eq, marginalExpectedShortfall_self_eq_rvExpectedShortfall (hInt.congr hXX') hp hcdf_xp,
    esRisk_apply, rvExpectedShortfall_apply, expectedShortfall_apply, hmap]

/-- **Upper-bound attainment under $p$-concentration**: if `X` is `p`-concentrated, `F_{X_j}` is
continuous, and `X_j` is integrable, then `{aggRisk X > VaR_p(aggRisk X)}` coincides almost surely
with the common `p`-tail event and `MES_p(X_j, aggRisk X) = ES_p(X_j)`. -/
theorem mesRisk_aggRisk_eq_esRisk_of_isPConcentrated {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {X : Fin d → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (j : Fin d) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hcont : Continuous (cdf (P.map (X j)))) (hInt : Integrable (X j) P)
    (hconc : IsPConcentrated P p X) :
    mesRisk P p (X j) (aggRisk X) = esRisk P p (X j) := by
  obtain ⟨A, hA⟩ := (isPConcentrated_iff P p X).mp hconc
  obtain ⟨hA_m, hA_prob, _, _⟩ := (isPTailEventFor_iff P p (X j) A).mp (hA j)
  set q : Fin d → ℝ := fun i ↦ rvValueAtRisk P p (X i)
  set s₀ : ℝ := ∑ i : Fin d, q i
  have hS_m : Measurable (aggRisk X) := measurable_aggRisk hX
  have : IsProbabilityMeasure (P.map (aggRisk X)) :=
    (Measure.isProbabilityMeasure_map_iff hS_m.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map (X j)) :=
    (Measure.isProbabilityMeasure_map_iff (hX j).aemeasurable).mpr inferInstance
  have hnull_qj : P {ω | X j ω = q j} = 0 := by
    rw [show {ω | X j ω = q j} = X j ⁻¹' {q j} from rfl,
      ← Measure.map_apply (hX j) (measurableSet_singleton (q j))]
    exact (nullSingletonClass_of_continuous_cdf hcont).measure_singleton (q j)
  have hne_qj : ∀ᵐ ω ∂P, X j ω ≠ q j := ae_iff.mpr (by simpa using hnull_qj)
  have hge_all : ∀ᵐ ω ∂P, ∀ i : Fin d, ω ∈ A → q i ≤ X i ω :=
    eventually_countable_forall.mpr fun i ↦ ((isPTailEventFor_iff P p (X i) A).mp (hA i)).2.2.1
  have hle_all : ∀ᵐ ω ∂P, ∀ i : Fin d, ω ∉ A → X i ω ≤ q i :=
    eventually_countable_forall.mpr fun i ↦ ((isPTailEventFor_iff P p (X i) A).mp (hA i)).2.2.2
  have hS_gt : ∀ᵐ ω ∂P, ω ∈ A → s₀ < aggRisk X ω := by
    filter_upwards [hge_all, hne_qj] with ω hge hne hωA
    exact Finset.sum_lt_sum (fun i _ ↦ hge i hωA)
      ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hge j hωA) hne.symm⟩
  have hS_le : ∀ᵐ ω ∂P, ω ∉ A → aggRisk X ω ≤ s₀ := by
    filter_upwards [hle_all] with ω hle hωA
    exact Finset.sum_le_sum fun i _ ↦ hle i hωA
  have hIic_ae : (aggRisk X ⁻¹' Set.Iic s₀ : Set Ω) =ᵐ[P] Aᶜ := by
    filter_upwards [hS_gt, hS_le] with ω hgt hle
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_compl_iff]
    exact ⟨fun h hA ↦ (hgt hA).not_ge h, hle⟩
  have hcdf_s0 : cdf (P.map (aggRisk X)) s₀ = p := by
    rw [cdf_eq_real, map_measureReal_apply hS_m measurableSet_Iic,
      measureReal_congr hIic_ae, probReal_compl_eq_one_sub hA_m, hA_prob]
    ring
  have hvar_le : varRisk P p (aggRisk X) ≤ s₀ := by
    rw [varRisk_apply, Measure.quantile_def]
    exact csInf_le (Measure.bddBelow_setOf_le_cdf _ hp.1) (by rw [Set.mem_ofPred_eq, hcdf_s0])
  let B : Set Ω := aggRisk X ⁻¹' Set.Ioi (varRisk P p (aggRisk X))
  have hB_m : MeasurableSet B := measurableSet_Ioi.preimage hS_m
  have hAB_null : P (A \ B) = 0 := measure_mono_null
    (t := {ω | ¬ (ω ∈ A → s₀ < aggRisk X ω)})
    (fun ω ⟨hωA, hωB⟩ hgt ↦ hωB (lt_of_le_of_lt hvar_le (hgt hωA)))
    (ae_iff.mp hS_gt)
  have hB_le_prob : P.real B ≤ 1 - p := by
    rw [← map_measureReal_apply hS_m measurableSet_Ioi,
      Measure.measureReal_Ioi_eq_one_sub_cdf, varRisk_apply]
    linarith [Measure.le_cdf_quantile (P.map (aggRisk X)) hp.2]
  have hBA_ae : (B : Set Ω) =ᵐ[P] A := by
    have hsub : P.real (A \ B) = 0 := by rw [measureReal_def, hAB_null, ENNReal.toReal_zero]
    have hinter : P.real (A ∩ B) = 1 - p := by
      have h := measureReal_sdiff_add_inter hB_m (measure_ne_top P A); linarith
    have hBA_null : P (B \ A) = 0 := by
      have h := measureReal_sdiff_add_inter hA_m (measure_ne_top P B); rw [Set.inter_comm] at h
      have hle0 : P.real (B \ A) ≤ 0 := by linarith
      exact (measureReal_eq_zero_iff (measure_ne_top P _)).mp
        (le_antisymm hle0 ENNReal.toReal_nonneg)
    exact ae_iff.mpr (measure_mono_null (fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, not_iff] at hω; tauto)
      (measure_union_null hBA_null hAB_null))
  exact mesRisk_eq_esRisk_of_ae_tail hp (hA j) hcont hInt hBA_ae

end ContinuousAndPConcentrated

/-! ### 4. Sharpness Conditions via Countermonotonicity -/

section SharpnessConditions

/-- **unconditional lower-bound sharpness**: whenever
`X` and `S` are countermonotone under `P` and `P {S > VaR_p(S)} ≠ 0`, `MES_p(X, S)` attains the
antimonotone lower bound `MES_p(F_X⁻¹, F_S⁻¹ ∘ (1 - ·))`. -/
theorem mesRisk_eq_antimonotone_of_isCountermonotone {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X S : Ω → ℝ}
    (hcounter : IsCountermonotone P X S) (hX_int : Integrable X P)
    (hX_meas : Measurable X) (hS_meas : Measurable S) {p : ℝ}
    (hpos : P (S ⁻¹' Set.Ioi (varRisk P p S)) ≠ 0) :
    mesRisk P p X S =
      mesRisk unitUniformMeasure p (fun u ↦ (P.map X).quantile u)
        (fun u ↦ (P.map S).quantile (1 - u)) := by
  have hle₁ := marginalExpectedShortfall_antimonotone_le hX_int hS_meas hpos
  set νX := P.map X; set νS := P.map S; set s := νS.quantile p; set q := cdf νS s
  have : IsProbabilityMeasure νX :=
    (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure νS :=
    (Measure.isProbabilityMeasure_map_iff hS_meas.aemeasurable).mpr inferInstance
  have hs_eq : rvValueAtRisk P p S = s := by rw [← varRisk_def, varRisk_apply]
  have hS_real : 0 < P.real (S ⁻¹' Set.Ioi s) :=
    ENNReal.toReal_pos (hs_eq ▸ hpos) (measure_ne_top P _)
  have hmass_P : P.real (S ⁻¹' Set.Ioi s) = 1 - q := by
    rw [← map_measureReal_apply hS_meas measurableSet_Ioi]
    exact Measure.measureReal_Ioi_eq_one_sub_cdf νS s
  have hq : q < 1 := by linarith
  let Sa : ℝ → ℝ := fun u ↦ νS.quantile (1 - u)
  have hSa_m : Measurable Sa := (Measure.measurable_quantile νS).comp (by fun_prop)
  have hSa_var : rvValueAtRisk unitUniformMeasure p Sa = s := by
    rw [rvValueAtRisk_apply, valueAtRisk_apply, map_unitUniform_quantile_one_sub νS]
  have hSa_mass : unitUniformMeasure.real (Sa ⁻¹' Set.Ioi s) = 1 - q := by
    rw [measureReal_congr (preimage_quantile_one_sub_Ioi_ae_eq_Ioo νS p)]
    exact (unitUniform_real_Ioo le_rfl (sub_nonneg.mpr hq.le)
      (sub_le_self 1 (cdf_nonneg νS s))).trans (sub_zero _)
  have hSa_ne : unitUniformMeasure (Sa ⁻¹' Set.Ioi s) ≠ 0 := fun h0 ↦ by
    have h1 : unitUniformMeasure.real (Sa ⁻¹' Set.Ioi s) = 0 := by
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    linarith
  have : IsProbabilityMeasure (unitUniformMeasure[| Sa ⁻¹' Set.Ioi s]) :=
    cond_isProbabilityMeasure hSa_ne
  have : IsProbabilityMeasure (P[| S ⁻¹' Set.Ioi s]) := cond_isProbabilityMeasure (hs_eq ▸ hpos)
  have hνX_int : Integrable νX.quantile unitUniformMeasure := by
    rw [unitUniformMeasure_eq_Ioo]
    exact (Measure.integrableOn_quantile_iff νX).mpr
      ((integrable_map_measure aestronglyMeasurable_id hX_meas.aemeasurable).mpr hX_int)
  have hjoint_eq : ∀ t : ℝ, P.real {ω | X ω ≤ t ∧ S ω ≤ s} = max (cdf νX t + q - 1) 0 := fun t ↦ by
    have hcm := IsCountermonotoneLaw.jointCdf_eq (isCountermonotone_def.mp hcounter) t s
    rwa [jointCdf_def, map_measureReal_apply (hX_meas.prodMk hS_meas)
      (measurableSet_Iic.prod measurableSet_Iic), fst_map_prodMk P hX_meas hS_meas,
      snd_map_prodMk P hX_meas hS_meas] at hcm
  have hle₂ : mesRisk P p X S ≤ mesRisk unitUniformMeasure p (fun u ↦ νX.quantile u) Sa := by
    rw [mesRisk_apply, mesRisk_apply, hs_eq, hSa_var]
    refine integral_le_of_cdf_le (integrable_cond_of_integrable (hs_eq ▸ hpos) hX_int)
      (integrable_cond_of_integrable hSa_ne hνX_int) fun t ↦ ?_
    rw [cdf_cond_Ioi_quantile_antimonotone νX νS hq t,
      cdf_cond_Ioi_eq hX_meas hS_meas s hS_real t, hmass_P, hjoint_eq t]
  exact le_antisymm hle₂ hle₁

/-- When `(X j, aggRisk X)` is countermonotone and `F_{aggRisk X}(VaR_p(aggRisk X)) = p`, the
continuous-VaR unconstrained lower bound `unconstrainedContLowerBound` is attained at `X`. -/
theorem unconstrainedContLowerBound_eq_mesRisk_of_isCountermonotone {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (X : Fin d → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (j : Fin d)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hInt : Integrable (X j) P)
    (hcdf : cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = p)
    (hcounter : IsCountermonotone P (X j) (aggRisk X)) :
    unconstrainedContLowerBound (fun i ↦ P.map (X i)) j p = mesRisk P p (X j) (aggRisk X) := by
  have hS_m : Measurable (aggRisk X) := measurable_aggRisk hX
  have hpos := pos_Ioi_varRisk_of_cdf_eq hS_m hp hcdf
  have hFj_int : Integrable id (P.map (X j)) :=
    (integrable_map_measure aestronglyMeasurable_id (hX j).aemeasurable).mpr hInt
  have hanti : mesRisk P p (X j) (aggRisk X) =
      (1 - p)⁻¹ * ∫ u in Set.Ioo 0 (1 - p), (P.map (X j)).quantile u := by
    rw [mesRisk_eq_antimonotone_of_isCountermonotone hcounter hInt (hX j) hS_m hpos]
    have : IsProbabilityMeasure (P.map (aggRisk X)) :=
      (Measure.isProbabilityMeasure_map_iff hS_m.aemeasurable).mpr inferInstance
    exact mesRisk_antimonotone_quantile_eq hp (by simpa only [varRisk_apply] using hcdf)
  have hmem := mem_unconstrainedContMesSet_of_law hX j hcdf
  refine le_antisymm (csInf_le (unconstrainedContMesSet_bddBelow _ j hp hFj_int) hmem)
    (le_csInf ⟨_, hmem⟩ ?_)
  rintro r ⟨Ω', _, P', hP', X', hX', hmap', hcdf', rfl⟩
  have hle := inv_one_sub_mul_integral_quantile_le_mesRisk_of_cdf_eq
    (integrable_of_map_eq_id (hX' j) (hmap' j) hFj_int) (measurable_aggRisk hX') hp hcdf'
  rwa [hmap' j, ← hanti] at hle

/-- **conditional factor lower-bound sharpness**: when
`f j y` and `condAgg f y` are countermonotone for `PY`-a.e. `y`, `MES_p(X_j, S)` attains the
conditionally antimonotone lower bound `MES_p(X_{j|Y}^c, S_Y^a)`. -/
theorem mesRisk_eq_condAntimonotone_of_ae_isCountermonotone
    {ΩY ΩZ : Type*} [MeasurableSpace ΩY] [MeasurableSpace ΩZ]
    (PY : Measure ΩY) (PZ : Measure ΩZ) [IsProbabilityMeasure PY] [IsProbabilityMeasure PZ]
    {d : ℕ} (f : Fin d → ΩY → ΩZ → ℝ)
    (hf : ∀ i, Measurable (Function.uncurry (f i)))
    (j : Fin d) {p : ℝ}
    (hInt : Integrable (fun ω : (ΩY × ΩZ) × ℝ ↦ f j ω.1.1 ω.1.2)
      ((PY.prod PZ).prod unitUniformMeasure))
    (hpos : ((PY.prod PZ).prod unitUniformMeasure)
      (aggRisk (fun i (ω : (ΩY × ΩZ) × ℝ) ↦ f i ω.1.1 ω.1.2) ⁻¹'
        Set.Ioi (varRisk ((PY.prod PZ).prod unitUniformMeasure) p
          (aggRisk (fun i (ω : (ΩY × ΩZ) × ℝ) ↦ f i ω.1.1 ω.1.2)))) ≠ 0)
    (hcounter : ∀ᵐ y ∂PY, IsCountermonotone PZ (f j y) (condAgg f y)) :
    mesRisk ((PY.prod PZ).prod unitUniformMeasure) p
        (fun ω : (ΩY × ΩZ) × ℝ ↦ f j ω.1.1 ω.1.2)
        (aggRisk (fun i (ω : (ΩY × ΩZ) × ℝ) ↦ f i ω.1.1 ω.1.2)) =
      mesRisk ((PY.prod PZ).prod unitUniformMeasure) p
        (condComonotoneCoord PZ f j) (condAntimonotoneAgg PZ f) := by
  let Pext := (PY.prod PZ).prod unitUniformMeasure
  let Xext : Fin d → (ΩY × ΩZ) × ℝ → ℝ := fun i ω ↦ f i ω.1.1 ω.1.2
  let Sext := aggRisk Xext
  have hle₁ := (upper_bound_rearrangement_chain PY PZ f hf j hInt hpos).2.1
  have hXj_m : Measurable (Xext j) := (hf j).comp measurable_fst
  have hca_m : Measurable (Function.uncurry (condAgg f)) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hf i
  have hS_m : Measurable Sext := hca_m.comp measurable_fst
  obtain ⟨hYjc_m, _, hSYa_m, hmap_Yjc, _, hmap_SYa⟩ := condQuantile_meas_and_map PY PZ f hf j
  set s := varRisk Pext p Sext
  have hle₂ : mesRisk Pext p (Xext j) Sext ≤
      mesRisk Pext p (condComonotoneCoord PZ f j) (condAntimonotoneAgg PZ f) := by
    refine mesRisk_le_of_joint_le hXj_m hS_m hYjc_m hSYa_m hInt
      (integrable_of_map_eq hInt hYjc_m hmap_Yjc) hmap_Yjc.symm hmap_SYa.symm hpos fun t ↦ ?_
    have hjeq : Pext.real {ω | Xext j ω ≤ t ∧ Sext ω ≤ varRisk Pext p Sext} =
        ((PY.prod PZ).prod unitUniformMeasure).real
          {ω | f j ω.1.1 ω.1.2 ≤ t ∧ condAgg f ω.1.1 ω.1.2 ≤ s} := rfl
    rw [real_condQuantile_anti_eq PY PZ f hf j t s, hjeq,
      real_cond_joint_eq_integral PY PZ (hf j) hca_m t s]
    refine le_of_eq (integral_congr_ae ?_)
    filter_upwards [hcounter] with y hy
    have hfj_m : Measurable (f j y) := (hf j).comp (measurable_const.prodMk measurable_id)
    have hSy_m : Measurable (condAgg f y) := hca_m.comp (measurable_const.prodMk measurable_id)
    have hcm := IsCountermonotoneLaw.jointCdf_eq (isCountermonotone_def.mp hy) t s
    rwa [jointCdf_def, map_measureReal_apply (hfj_m.prodMk hSy_m)
      (measurableSet_Iic.prod measurableSet_Iic), fst_map_prodMk PZ hfj_m hSy_m,
      snd_map_prodMk PZ hfj_m hSy_m] at hcm
  exact le_antisymm hle₂ hle₁

end SharpnessConditions

/-! ### 5. Symmetric Marginals -/

section SymmetricMarginals

private def unitSquash (z : ℝ) : ℝ := (1 + z / (1 + |z|)) / 2

private def unitExpand (u : ℝ) : ℝ := (2 * u - 1) / (1 - |2 * u - 1|)

private lemma measurable_unitExpand : Measurable unitExpand := by unfold unitExpand; fun_prop

private lemma unitSquash_mem_Ioo (z : ℝ) : unitSquash z ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : 0 < 1 + |z| := by positivity
  obtain ⟨_, _⟩ := abs_lt.mp (show |z / (1 + |z|)| < 1 from by
    rw [abs_div, abs_of_pos h1, div_lt_one h1]; exact lt_one_add |z|)
  dsimp only [unitSquash]; exact ⟨by linarith, by linarith⟩

private lemma monotone_unitSquash : Monotone unitSquash := by
  intro a b hab; simp only [unitSquash]
  have ha : 0 < 1 + |a| := by positivity
  have hb : 0 < 1 + |b| := by positivity
  suffices h : a / (1 + |a|) ≤ b / (1 + |b|) by linarith
  rw [div_le_div_iff₀ ha hb]
  rcases le_total 0 a with ha0 | ha0 <;> rcases le_total 0 b with hb0 | hb0
  · rw [abs_of_nonneg ha0, abs_of_nonneg hb0]; nlinarith
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    subst ha' hb'; simp
  · rw [abs_of_nonpos ha0, abs_of_nonneg hb0]; nlinarith
  · rw [abs_of_nonpos ha0, abs_of_nonpos hb0]; nlinarith

private lemma unitSquash_unitExpand {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    unitSquash (unitExpand u) = u := by
  have hpos : 0 < 1 - |2 * u - 1| :=
    sub_pos.mpr (abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  simp only [unitSquash, unitExpand]; rw [abs_div, abs_of_pos hpos]
  have hden : 1 + |2 * u - 1| / (1 - |2 * u - 1|) = (1 - |2 * u - 1|)⁻¹ := by
    field_simp [hpos.ne']; ring
  rw [hden, div_inv_eq_mul, div_mul_cancel₀ _ hpos.ne']; ring

private lemma isCountermonotone_of_antitoneOn_monotoneOn_Ioo {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : AntitoneOn φ₁ (Set.Ioo 0 1)) (hφ₂ : MonotoneOn φ₂ (Set.Ioo 0 1)) :
    IsCountermonotone unitUniformMeasure φ₁ φ₂ := by
  let f : ℝ → ℝ := fun z ↦ φ₁ (unitSquash (-z)); let g : ℝ → ℝ := fun z ↦ φ₂ (unitSquash (-z))
  have hf : Monotone f := fun _ _ hab ↦
    hφ₁ (unitSquash_mem_Ioo _) (unitSquash_mem_Ioo _) (monotone_unitSquash (neg_le_neg hab))
  have hg : Antitone g := fun _ _ hab ↦
    hφ₂ (unitSquash_mem_Ioo _) (unitSquash_mem_Ioo _) (monotone_unitSquash (neg_le_neg hab))
  let ψ : ℝ → ℝ := fun u ↦ -unitExpand u
  have hψ : Measurable ψ := measurable_neg.comp measurable_unitExpand
  have : IsProbabilityMeasure (unitUniformMeasure.map ψ) :=
    (Measure.isProbabilityMeasure_map_iff hψ.aemeasurable).mpr inferInstance
  rw [isCountermonotone_iff]
  refine ⟨unitUniformMeasure.map ψ, inferInstance, f, g, hf, hg, ?_⟩
  have hae : (fun u : ℝ ↦ (φ₁ u, φ₂ u)) =ᵐ[unitUniformMeasure] (fun z ↦ (f z, g z)) ∘ ψ := by
    filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
    simp only [Function.comp_apply, f, g, ψ, neg_neg, unitSquash_unitExpand hu]
  rw [Measure.map_congr hae, ← Measure.map_map (hf.measurable.prodMk hg.measurable) hψ]

private lemma isCountermonotone_congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ Y₁ X₂ Y₂ : Ω → ℝ} (hX : X₁ =ᵐ[P] X₂) (hY : Y₁ =ᵐ[P] Y₂)
    (h : IsCountermonotone P X₁ Y₁) : IsCountermonotone P X₂ Y₂ := by
  have hpair : (fun ω ↦ (X₁ ω, Y₁ ω)) =ᵐ[P] (fun ω ↦ (X₂ ω, Y₂ ω)) := by
    filter_upwards [hX, hY] with ω h1 h2; simp [h1, h2]
  rw [isCountermonotone_def] at h ⊢; rwa [← Measure.map_congr hpair]

private lemma quantile_eq_sub_upperQuantile_map_sub (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (c : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    μ₀.quantile u = c - (μ₀.map (fun y : ℝ ↦ c - y)).upperQuantile (1 - u) := by
  set μ₁ := μ₀.map (fun y : ℝ ↦ c - y)
  have : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff
      (by fun_prop : Measurable fun y : ℝ ↦ c - y).aemeasurable).mpr inferInstance
  have hu' : 1 - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩
  refine eq_of_forall_ge_iff fun x ↦ ?_
  rw [Measure.quantile_le_iff μ₀ hu.1 hu.2,
    show c - μ₁.upperQuantile (1 - u) ≤ x ↔ c - x ≤ μ₁.upperQuantile (1 - u) from
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    Measure.le_upperQuantile_iff μ₁ hu'.1 hu'.2]
  have hpre : ((fun y : ℝ ↦ c - y) ⁻¹' Set.Iio (c - x) : Set ℝ) = Set.Ioi x := by
    ext y; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [map_measureReal_apply (by fun_prop : Measurable fun y : ℝ ↦ c - y) measurableSet_Iio,
    hpre, Measure.measureReal_Ioi_eq_one_sub_cdf μ₀ x]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma ae_upperQuantile_one_sub_eq_quantile (ν : Measure ℝ) :
    ∀ᵐ u ∂unitUniformMeasure, ν.upperQuantile (1 - u) = ν.quantile (1 - u) := by
  let D : Set ℝ := {v | v ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ ContinuousWithinAt ν.quantile (Set.Ioo 0 1) v}
  have hD_cnt : D.Countable := (Measure.monotoneOn_quantile ν).countable_not_continuousWithinAt
  have hpre_null : unitUniformMeasure ((fun u : ℝ ↦ 1 - u) ⁻¹' D) = 0 := by
    rw [← Measure.map_apply (by fun_prop : Measurable fun u : ℝ ↦ 1 - u) hD_cnt.measurableSet,
      map_unitUniform_one_sub, hD_cnt.measure_zero unitUniformMeasure]
  have hae_not : ∀ᵐ u ∂unitUniformMeasure, u ∉ (fun u : ℝ ↦ 1 - u) ⁻¹' D := by
    rw [ae_iff, show {u : ℝ | ¬ (u ∉ (fun u : ℝ ↦ 1 - u) ⁻¹' D)} = (fun u : ℝ ↦ 1 - u) ⁻¹' D
      from by ext u; simp]
    exact hpre_null
  filter_upwards [ae_mem_Ioo_unitUniformMeasure, hae_not] with u hu huD
  have hu' : 1 - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩
  have hcont_Ioo : ContinuousWithinAt ν.quantile (Set.Ioo 0 1) (1 - u) := by
    by_contra hnc; exact huD ⟨hu', hnc⟩
  exact Measure.upperQuantile_eq_quantile_of_continuousWithinAt ν
    (hcont_Ioo.mono_left (nhdsWithin_le_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hu'.2) (Set.Ioo_subset_Ioo hu'.1.le le_rfl))))

/-- **Symmetric marginal quantile identity**: if `F.map (fun x ↦ 2 * μ - x) = F`, then
`F.quantile u + F.quantile (1 - u) = 2 * μ` for `unitUniformMeasure`-almost every `u`. -/
theorem quantile_add_quantile_one_sub_eq_of_symmetric (F : Measure ℝ) [IsProbabilityMeasure F]
    (μ : ℝ) (hsym : F.map (fun x : ℝ ↦ 2 * μ - x) = F) :
    ∀ᵐ u ∂unitUniformMeasure, F.quantile u + F.quantile (1 - u) = 2 * μ := by
  filter_upwards [ae_mem_Ioo_unitUniformMeasure, ae_upperQuantile_one_sub_eq_quantile F]
    with u hu huq
  have h1 := quantile_eq_sub_upperQuantile_map_sub F (2 * μ) hu; rw [hsym, huq] at h1; linarith

/-- Explicit antimonotone-sum quantile coupling for `d` risks with marginal laws `F` and target
coordinate `j`: `X j u = (F j).quantile (1 - u)` and `X i u = (F i).quantile u` (`i ≠ j`). -/
def antimonotoneSumVector {d : ℕ} (F : Fin d → Measure ℝ) (j : Fin d)
    (i : Fin d) (u : ℝ) : ℝ :=
  if i = j then (F j).quantile (1 - u) else (F i).quantile u

/-- Evaluation of `antimonotoneSumVector` at coordinate `i` and uniform point `u`. -/
@[simp, grind =]
theorem antimonotoneSumVector_apply {d : ℕ} (F : Fin d → Measure ℝ) (j i : Fin d) (u : ℝ) :
    antimonotoneSumVector F j i u =
      if i = j then (F j).quantile (1 - u) else (F i).quantile u :=
  rfl

private lemma measurable_antimonotoneSumVector {d : ℕ} (F : Fin d → Measure ℝ) (j : Fin d) :
    ∀ i, Measurable (antimonotoneSumVector F j i) := fun i ↦ by
  by_cases hij : i = j
  · subst hij
    rw [show antimonotoneSumVector F i i = fun u ↦ (F i).quantile (1 - u) from by
      ext u; simp [antimonotoneSumVector]]
    exact (Measure.measurable_quantile (F i)).comp (measurable_const.sub measurable_id)
  · rw [show antimonotoneSumVector F j i = (F i).quantile from by
      ext u; simp [antimonotoneSumVector, hij]]
    exact Measure.measurable_quantile (F i)

private lemma map_antimonotoneSumVector {d : ℕ} (F : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (F i)] (j : Fin d) :
    ∀ i, unitUniformMeasure.map (antimonotoneSumVector F j i) = F i := fun i ↦ by
  by_cases hij : i = j
  · subst hij
    rw [show antimonotoneSumVector F i i = fun u ↦ (F i).quantile (1 - u) from by
      ext u; simp [antimonotoneSumVector]]
    exact map_unitUniform_quantile_one_sub (F i)
  · rw [show antimonotoneSumVector F j i = (F i).quantile from by
      ext u; simp [antimonotoneSumVector, hij]]
    exact map_unitUniform_quantile (F i)

private lemma antimonotoneSumVector_mesRisk_and_lowerBound {d : ℕ} (F : Fin d → Measure ℝ)
    [∀ k, IsProbabilityMeasure (F k)] (j : Fin d) (hInt : Integrable id (F j))
    (hcont : Continuous (cdf (F j))) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hcounter : IsCountermonotone unitUniformMeasure
      (antimonotoneSumVector F j j) (aggRisk (antimonotoneSumVector F j)))
    (hScdf : cdf (unitUniformMeasure.map (aggRisk (antimonotoneSumVector F j)))
      (varRisk unitUniformMeasure p (aggRisk (antimonotoneSumVector F j))) = p) :
    mesRisk unitUniformMeasure p
        (antimonotoneSumVector F j j) (aggRisk (antimonotoneSumVector F j)) =
      leftExpectedShortfall (F j) (1 - p) id ∧
    unconstrainedContLowerBound F j p = leftExpectedShortfall (F j) (1 - p) id := by
  let X := antimonotoneSumVector F j
  have hX_m := measurable_antimonotoneSumVector F j; have hS_m := measurable_aggRisk hX_m
  have hX_law := map_antimonotoneSumVector F j
  have hXj_int : Integrable (X j) unitUniformMeasure :=
    integrable_of_map_eq_id (hX_m j) (hX_law j) hInt
  have hmes : mesRisk unitUniformMeasure p (X j) (aggRisk X) =
      leftExpectedShortfall (F j) (1 - p) id := by
    rw [mesRisk_eq_antimonotone_of_isCountermonotone hcounter hXj_int (hX_m j) hS_m
      (pos_Ioi_varRisk_of_cdf_eq hS_m hp hScdf)]
    have : IsProbabilityMeasure (unitUniformMeasure.map (aggRisk X)) :=
      (Measure.isProbabilityMeasure_map_iff hS_m.aemeasurable).mpr inferInstance
    have hanti := mesRisk_antimonotone_quantile_eq (νX := unitUniformMeasure.map (X j))
      (νS := unitUniformMeasure.map (aggRisk X)) hp (by simpa only [varRisk_apply] using hScdf)
    have hp' : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
    have hF_cdf : cdf ((F j).map id) (rvValueAtRisk (F j) (1 - p) id) = 1 - p :=
      cdf_rvValueAtRisk_eq_of_continuous_cdf (by rw [Measure.map_id]; exact hcont) hp'
    rw [hanti, hX_law j, leftExpectedShortfall_eq_quantile_integral hInt hp' hF_cdf, Measure.map_id]
  refine ⟨hmes, ?_⟩
  have hunconstr := unconstrainedContLowerBound_eq_mesRisk_of_isCountermonotone X hX_m j hp
    hXj_int hScdf hcounter
  rwa [show (fun k : Fin d ↦ unitUniformMeasure.map (X k)) = F from funext hX_law, hmes] at
    hunconstr

/-- **aggregate sum identity**: for `d ≥ 3` and `F`
symmetric around `μ`, `aggRisk (antimonotoneSumVector (fun _ ↦ F) j)` equals
`fun u ↦ ((d : ℝ) - 2) * F.quantile u + 2 * μ` almost everywhere under `unitUniformMeasure`. -/
theorem aggRisk_symmetric_ae {d : ℕ} (hd : 3 ≤ d) (F : Measure ℝ) [IsProbabilityMeasure F]
    (μ : ℝ) (hsym : F.map (fun x : ℝ ↦ 2 * μ - x) = F) (j : Fin d) :
    aggRisk (antimonotoneSumVector (fun _ : Fin d ↦ F) j) =ᵐ[unitUniformMeasure]
      fun u ↦ ((d : ℝ) - 2) * F.quantile u + 2 * μ := by
  filter_upwards [quantile_add_quantile_one_sub_eq_of_symmetric F μ hsym] with u hu
  rw [aggRisk_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hj : antimonotoneSumVector (fun _ : Fin d ↦ F) j j u = F.quantile (1 - u) := by
    simp [antimonotoneSumVector]
  have hrest : ∑ i ∈ Finset.univ.erase j,
      antimonotoneSumVector (fun _ : Fin d ↦ F) j i u = ((d : ℝ) - 1) * F.quantile u := by
    rw [Finset.sum_congr rfl fun i hi ↦ show
        antimonotoneSumVector (fun _ : Fin d ↦ F) j i u = F.quantile u from by
        simp [antimonotoneSumVector, Finset.ne_of_mem_erase hi],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  rw [hj, hrest]; linarith

/-- **countermonotonicity**: for `d ≥ 3` and `F`
symmetric around `μ`, the `j`-th coordinate `X_j` and aggregate risk `S` in `antimonotoneSumVector`
are countermonotone. -/
theorem isCountermonotone_symmetric {d : ℕ} (hd : 3 ≤ d) (F : Measure ℝ) [IsProbabilityMeasure F]
    (μ : ℝ) (hsym : F.map (fun x : ℝ ↦ 2 * μ - x) = F) (j : Fin d) :
    IsCountermonotone unitUniformMeasure
      (antimonotoneSumVector (fun _ : Fin d ↦ F) j j)
      (aggRisk (antimonotoneSumVector (fun _ : Fin d ↦ F) j)) := by
  have hanti : AntitoneOn (antimonotoneSumVector (fun _ : Fin d ↦ F) j j) (Set.Ioo 0 1) :=
    fun u hu v hv huv ↦ by
      simp only [antimonotoneSumVector, ↓reduceIte]
      exact Measure.monotoneOn_quantile F ⟨sub_pos.mpr hv.2, sub_lt_self 1 hv.1⟩
        ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩ (sub_le_sub_left huv 1)
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hmono : MonotoneOn (fun u : ℝ ↦ ((d : ℝ) - 2) * F.quantile u + 2 * μ) (Set.Ioo 0 1) :=
    fun u hu v hv huv ↦ add_le_add_left
      (mul_le_mul_of_nonneg_left (Measure.monotoneOn_quantile F hu hv huv) (by linarith)) _
  exact isCountermonotone_congr_ae EventuallyEq.rfl (aggRisk_symmetric_ae hd F μ hsym j).symm
    (isCountermonotone_of_antitoneOn_monotoneOn_Ioo hanti hmono)

/-- **continuous aggregate CDF**: for `d ≥ 3`, `F`
continuous and symmetric around `μ`, the aggregate risk `S` in `antimonotoneSumVector` has a
continuous CDF. -/
theorem continuous_cdf_aggRisk_symmetric {d : ℕ} (hd : 3 ≤ d) (F : Measure ℝ)
    [IsProbabilityMeasure F] (hcont : Continuous (cdf F))
    (μ : ℝ) (hsym : F.map (fun x : ℝ ↦ 2 * μ - x) = F) (j : Fin d) :
    Continuous (cdf (unitUniformMeasure.map
      (aggRisk (antimonotoneSumVector (fun _ : Fin d ↦ F) j)))) := by
  have hmap : unitUniformMeasure.map (aggRisk (antimonotoneSumVector (fun _ : Fin d ↦ F) j)) =
      F.map (fun x : ℝ ↦ ((d : ℝ) - 2) * x + 2 * μ) := by
    rw [Measure.map_congr (aggRisk_symmetric_ae hd F μ hsym j),
      show (fun u : ℝ ↦ ((d : ℝ) - 2) * F.quantile u + 2 * μ) =
        (fun x : ℝ ↦ ((d : ℝ) - 2) * x + 2 * μ) ∘ F.quantile from rfl,
      ← Measure.map_map (by fun_prop) (Measure.measurable_quantile F), map_unitUniform_quantile F]
  have hnull_F : NullSingletonClass F := nullSingletonClass_of_continuous_cdf hcont
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have : IsProbabilityMeasure (unitUniformMeasure.map
      (aggRisk (antimonotoneSumVector (fun _ : Fin d ↦ F) j))) := by
    rw [hmap]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable fun x : ℝ ↦
      ((d : ℝ) - 2) * x + 2 * μ).aemeasurable).mpr inferInstance
  have hnull_S : NullSingletonClass (unitUniformMeasure.map
      (aggRisk (antimonotoneSumVector (fun _ : Fin d ↦ F) j))) := ⟨fun y ↦ by
    rw [hmap, Measure.map_apply (by fun_prop) (measurableSet_singleton y)]
    have hpre : (fun x : ℝ ↦ ((d : ℝ) - 2) * x + 2 * μ) ⁻¹' {y} =
        {(y - 2 * μ) / ((d : ℝ) - 2)} := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [eq_div_iff hd_pos.ne']; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hpre, measure_singleton]⟩
  exact continuous_cdf_of_nullSingletonClass _

/-- **`MES` attainment**: for `d ≥ 3`, `F` integrable,
continuous, and symmetric around `μ`, the symmetric countermonotone construction achieves
`MES_p(X_j, S) = LES_{1-p}(F)`. -/
theorem mesRisk_symmetric_eq_lesRisk {d : ℕ} (hd : 3 ≤ d) (F : Measure ℝ)
    [IsProbabilityMeasure F] (hInt : Integrable id F) (hcont : Continuous (cdf F))
    (μ : ℝ) (hsym : F.map (fun x : ℝ ↦ 2 * μ - x) = F) (j : Fin d)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    mesRisk unitUniformMeasure p
        (antimonotoneSumVector (fun _ : Fin d ↦ F) j j)
        (aggRisk (antimonotoneSumVector (fun _ : Fin d ↦ F) j)) =
      leftExpectedShortfall F (1 - p) id :=
  (antimonotoneSumVector_mesRisk_and_lowerBound (fun _ ↦ F) j hInt hcont hp
    (isCountermonotone_symmetric hd F μ hsym j) (cdf_rvValueAtRisk_eq_of_continuous_cdf
      (continuous_cdf_aggRisk_symmetric hd F hcont μ hsym j) hp)).1

/-- **unconstrained lower bound attainment**: for `d ≥ 3`,
`F` integrable, continuous, and symmetric around `μ`,
`unconstrainedContLowerBound (fun _ ↦ F) j p = leftExpectedShortfall F (1 - p) id`. -/
theorem unconstrainedContLowerBound_symmetric_eq_lesRisk {d : ℕ} (hd : 3 ≤ d) (F : Measure ℝ)
    [IsProbabilityMeasure F] (hInt : Integrable id F) (hcont : Continuous (cdf F))
    (μ : ℝ) (hsym : F.map (fun x : ℝ ↦ 2 * μ - x) = F) (j : Fin d)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    unconstrainedContLowerBound (fun _ : Fin d ↦ F) j p =
      leftExpectedShortfall F (1 - p) id :=
  (antimonotoneSumVector_mesRisk_and_lowerBound (fun _ ↦ F) j hInt hcont hp
    (isCountermonotone_symmetric hd F μ hsym j) (cdf_rvValueAtRisk_eq_of_continuous_cdf
      (continuous_cdf_aggRisk_symmetric hd F hcont μ hsym j) hp)).2

end SymmetricMarginals

/-! ### 6. Jointly Mixable Marginals -/

section JointlyMixableMarginals

/-- **Pairwise joint-mixability quantile identity**: if `(μ₀, μ₁)` is jointly mixable with
center `c`, then `μ₀.quantile u + μ₁.quantile (1 - u) = c` for `unitUniformMeasure`-a.e. `u`. -/
theorem quantile_add_quantile_one_sub_eq_of_isJointlyMixable
    {μ₀ μ₁ : Measure ℝ} [IsProbabilityMeasure μ₀] {c : ℝ}
    (hjm : IsJointlyMixableTupleWith (fun b : Fin 2 ↦ if b = 0 then μ₀ else μ₁) c) :
    ∀ᵐ u ∂unitUniformMeasure, μ₀.quantile u + μ₁.quantile (1 - u) = c := by
  rcases hjm with ⟨Ω, _, P, hP, Y, hYm, hYlaw, hYsum⟩
  have hY0 : P.map (Y 0) = μ₀ := by simpa using hYlaw 0
  have hY1 : P.map (Y 1) = μ₁ := by simpa using hYlaw 1
  have hY1_ae : Y 1 =ᵐ[P] fun ω ↦ c - Y 0 ω := by
    filter_upwards [hYsum] with ω hω; rw [Fin.sum_univ_two] at hω; linarith
  have hμ1 : μ₁ = μ₀.map (fun y : ℝ ↦ c - y) := by
    calc μ₁ = P.map (Y 1) := hY1.symm
      _ = P.map (fun ω ↦ c - Y 0 ω) := Measure.map_congr hY1_ae
      _ = (P.map (Y 0)).map (fun y : ℝ ↦ c - y) :=
        (Measure.map_map (by fun_prop : Measurable fun y : ℝ ↦ c - y) (hYm 0)).symm
      _ = μ₀.map (fun y : ℝ ↦ c - y) := by rw [hY0]
  filter_upwards [ae_mem_Ioo_unitUniformMeasure, ae_upperQuantile_one_sub_eq_quantile μ₁]
    with u hu huq
  have h1 := quantile_eq_sub_upperQuantile_map_sub μ₀ c hu; rw [← hμ1, huq] at h1; linarith

/-- **aggregate sum identity**: if `(F i₀, F j)`
with `i₀ ≠ j` is jointly mixable with center `c`, then `aggRisk (antimonotoneSumVector F j)` equals
`fun u ↦ c + ∑ k ∈ (Finset.univ.erase j).erase i₀, (F k).quantile u` almost everywhere under
`unitUniformMeasure`. -/
theorem aggRisk_jointlyMixable_ae {d : ℕ} (F : Fin d → Measure ℝ)
    [∀ k, IsProbabilityMeasure (F k)] (j i₀ : Fin d) (hij : i₀ ≠ j) (c : ℝ)
    (hjm : IsJointlyMixableTupleWith (fun b : Fin 2 ↦ if b = 0 then F i₀ else F j) c) :
    aggRisk (antimonotoneSumVector F j) =ᵐ[unitUniformMeasure]
      fun u ↦ c + ∑ k ∈ (Finset.univ.erase j).erase i₀, (F k).quantile u := by
  filter_upwards [quantile_add_quantile_one_sub_eq_of_isJointlyMixable hjm] with u hu
  rw [aggRisk_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase (Finset.univ.erase j) _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i₀⟩)]
  have hj : antimonotoneSumVector F j j u = (F j).quantile (1 - u) := by
    simp [antimonotoneSumVector]
  have hi₀ : antimonotoneSumVector F j i₀ u = (F i₀).quantile u := by
    simp [antimonotoneSumVector, hij]
  have hrest : ∑ k ∈ (Finset.univ.erase j).erase i₀, antimonotoneSumVector F j k u =
      ∑ k ∈ (Finset.univ.erase j).erase i₀, (F k).quantile u :=
    Finset.sum_congr rfl fun k hk ↦ by
      simp [antimonotoneSumVector, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)]
  rw [hj, hi₀, hrest]; linarith

/-- **countermonotonicity**: if `(F i₀, F j)`
with `i₀ ≠ j` is jointly mixable, then `X_j` and `S` in `antimonotoneSumVector F j` are
countermonotone. -/
theorem isCountermonotone_jointlyMixable {d : ℕ} (F : Fin d → Measure ℝ)
    [∀ k, IsProbabilityMeasure (F k)] (j i₀ : Fin d) (hij : i₀ ≠ j) (c : ℝ)
    (hjm : IsJointlyMixableTupleWith (fun b : Fin 2 ↦ if b = 0 then F i₀ else F j) c) :
    IsCountermonotone unitUniformMeasure
      (antimonotoneSumVector F j j) (aggRisk (antimonotoneSumVector F j)) := by
  have hanti : AntitoneOn (antimonotoneSumVector F j j) (Set.Ioo 0 1) :=
    fun u hu v hv huv ↦ by
      simp only [antimonotoneSumVector, ↓reduceIte]
      exact Measure.monotoneOn_quantile (F j) ⟨sub_pos.mpr hv.2, sub_lt_self 1 hv.1⟩
        ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩ (sub_le_sub_left huv 1)
  have hmono : MonotoneOn (fun u : ℝ ↦
      c + ∑ k ∈ (Finset.univ.erase j).erase i₀, (F k).quantile u) (Set.Ioo 0 1) :=
    fun u hu v hv huv ↦
      add_le_add_right (Finset.sum_le_sum fun k _ ↦ Measure.monotoneOn_quantile (F k) hu hv huv) c
  exact isCountermonotone_congr_ae EventuallyEq.rfl
    (aggRisk_jointlyMixable_ae F j i₀ hij c hjm).symm
    (isCountermonotone_of_antitoneOn_monotoneOn_Ioo hanti hmono)

/-- **Continuous aggregate CDF under pairwise joint mixability**: if `(F i₀, F j)` (`i₀ ≠ j`) is
jointly mixable with center `c` and there exists a remaining coordinate `k ∉ {i₀, j}` with
continuous CDF, then `aggRisk (antimonotoneSumVector F j)` has a continuous CDF. -/
theorem continuous_cdf_aggRisk_jointlyMixable {d : ℕ} (F : Fin d → Measure ℝ)
    [∀ m, IsProbabilityMeasure (F m)] (j i₀ : Fin d) (hij : i₀ ≠ j) (c : ℝ)
    (hjm : IsJointlyMixableTupleWith (fun b : Fin 2 ↦ if b = 0 then F i₀ else F j) c)
    (hk : ∃ k : Fin d, k ≠ i₀ ∧ k ≠ j ∧ Continuous (cdf (F k))) :
    Continuous (cdf (unitUniformMeasure.map (aggRisk (antimonotoneSumVector F j)))) := by
  obtain ⟨k, hki, hkj, hcont_k⟩ := hk
  let Sc : ℝ → ℝ := fun u ↦ c + ∑ m ∈ (Finset.univ.erase j).erase i₀, (F m).quantile u
  have hSc_m : Measurable Sc :=
    measurable_const.add
      (Finset.measurable_sum _ fun m _ ↦ Measure.measurable_quantile (F m))
  have hmap_eq : unitUniformMeasure.map (aggRisk (antimonotoneSumVector F j)) =
      unitUniformMeasure.map Sc :=
    Measure.map_congr (aggRisk_jointlyMixable_ae F j i₀ hij c hjm)
  rw [hmap_eq]
  have : IsProbabilityMeasure (unitUniformMeasure.map Sc) :=
    (Measure.isProbabilityMeasure_map_iff hSc_m.aemeasurable).mpr inferInstance
  have hk_mem : k ∈ (Finset.univ.erase j).erase i₀ :=
    Finset.mem_erase.mpr ⟨hki, Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩⟩
  have hstrict : StrictMonoOn Sc (Set.Ioo (0 : ℝ) 1) := by
    intro u hu v hv huv
    have hne : (F k).quantile u ≠ (F k).quantile v := by
      intro heq
      have h1 := Measure.cdf_quantile (F k) hcont_k hu.1 hu.2
      have h2 := Measure.cdf_quantile (F k) hcont_k hv.1 hv.2
      rw [heq, h2] at h1; exact huv.ne h1.symm
    exact add_lt_add_right
      (Finset.sum_lt_sum (fun m _ ↦ Measure.monotoneOn_quantile (F m) hu hv huv.le)
        ⟨k, hk_mem, lt_of_le_of_ne (Measure.monotoneOn_quantile (F k) hu hv huv.le) hne⟩) c
  have hnull : NullSingletonClass (unitUniformMeasure.map Sc) := ⟨fun x ↦ by
    rw [Measure.map_apply hSc_m (measurableSet_singleton x), unitUniformMeasure_eq_Ioo,
      Measure.restrict_apply ((measurableSet_singleton x).preimage hSc_m)]
    have hsub : (Sc ⁻¹' {x} ∩ Set.Ioo (0 : ℝ) 1).Subsingleton :=
      fun u hu v hv ↦ hstrict.injOn hu.2 hv.2 (hu.1.trans hv.1.symm)
    exact hsub.measure_zero volume⟩
  exact continuous_cdf_of_nullSingletonClass (unitUniformMeasure.map Sc)

/-- **`MES` attainment under pairwise joint mixability**: if `(F i₀, F j)` (`i₀ ≠ j`) is jointly
mixable, `F j` has continuous CDF, and some remaining coordinate `k ∉ {i₀, j}` has continuous CDF,
then `MES_p(X_j, S) = LES_{1-p}(F_j)`. -/
theorem mesRisk_jointlyMixable_eq_lesRisk {d : ℕ} (F : Fin d → Measure ℝ)
    [∀ m, IsProbabilityMeasure (F m)] (j : Fin d) (hInt : Integrable id (F j))
    (hcont : Continuous (cdf (F j))) (i₀ : Fin d) (hij : i₀ ≠ j) (c : ℝ)
    (hjm : IsJointlyMixableTupleWith (fun b : Fin 2 ↦ if b = 0 then F i₀ else F j) c)
    (hk : ∃ k : Fin d, k ≠ i₀ ∧ k ≠ j ∧ Continuous (cdf (F k)))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    mesRisk unitUniformMeasure p
        (antimonotoneSumVector F j j) (aggRisk (antimonotoneSumVector F j)) =
      leftExpectedShortfall (F j) (1 - p) id :=
  (antimonotoneSumVector_mesRisk_and_lowerBound F j hInt hcont hp
    (isCountermonotone_jointlyMixable F j i₀ hij c hjm)
    (cdf_rvValueAtRisk_eq_of_continuous_cdf
      (continuous_cdf_aggRisk_jointlyMixable F j i₀ hij c hjm hk) hp)).1

/-- **Unconstrained lower-bound attainment under pairwise joint mixability**: if `(F i₀, F j)`
(`i₀ ≠ j`) is jointly mixable, `F j` has continuous CDF, and some remaining coordinate
`k ∉ {i₀, j}` has continuous CDF, then `unconstrainedContLowerBound F j p = LES_{1-p}(F_j)`. -/
theorem unconstrainedContLowerBound_jointlyMixable_eq_lesRisk {d : ℕ} (F : Fin d → Measure ℝ)
    [∀ m, IsProbabilityMeasure (F m)] (j : Fin d) (hInt : Integrable id (F j))
    (hcont : Continuous (cdf (F j))) (i₀ : Fin d) (hij : i₀ ≠ j) (c : ℝ)
    (hjm : IsJointlyMixableTupleWith (fun b : Fin 2 ↦ if b = 0 then F i₀ else F j) c)
    (hk : ∃ k : Fin d, k ≠ i₀ ∧ k ≠ j ∧ Continuous (cdf (F k)))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    unconstrainedContLowerBound F j p = leftExpectedShortfall (F j) (1 - p) id :=
  (antimonotoneSumVector_mesRisk_and_lowerBound F j hInt hcont hp
    (isCountermonotone_jointlyMixable F j i₀ hij c hjm)
    (cdf_rvValueAtRisk_eq_of_continuous_cdf
      (continuous_cdf_aggRisk_jointlyMixable F j i₀ hij c hjm hk) hp)).2

end JointlyMixableMarginals

/-! ### 7. Source Discrepancy Counterexamples -/

section SourceErrataWitnesses

private lemma integrable_id_unitUniform : Integrable (id : ℝ → ℝ) unitUniformMeasure :=
  unitUniformMeasure_def ▸ continuous_id.continuousOn.integrableOn_Icc

private lemma unitUniform_real_inter_Ioc {A : Set ℝ} :
    unitUniformMeasure.real A = (volume (A ∩ Set.Ioc (0 : ℝ) 1)).toReal := by
  rw [measureReal_def, unitUniformMeasure_def,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, Measure.restrict_apply' measurableSet_Ioc]

private lemma cdf_map_unitUniform_eq_of_Ioc {f : ℝ → ℝ} (hf : Measurable f) {x a b : ℝ}
    (hab : a ≤ b) (hiff : ∀ u, (f u ≤ x ∧ 0 < u ∧ u ≤ 1) ↔ (a < u ∧ u ≤ b)) :
    cdf (unitUniformMeasure.map f) x = b - a := by
  rw [cdf_eq_real, map_measureReal_apply hf measurableSet_Iic, unitUniform_real_inter_Ioc,
    show f ⁻¹' Set.Iic x ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc a b from by ext u; simpa using hiff u,
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma cdf_map_unitUniform_eq_of_Icc {f : ℝ → ℝ} (hf : Measurable f) {x a b : ℝ}
    (hab : a ≤ b) (hiff : ∀ u, (f u ≤ x ∧ 0 < u ∧ u ≤ 1) ↔ (a ≤ u ∧ u ≤ b)) :
    cdf (unitUniformMeasure.map f) x = b - a := by
  rw [cdf_eq_real, map_measureReal_apply hf measurableSet_Iic, unitUniform_real_inter_Ioc,
    show f ⁻¹' Set.Iic x ∩ Set.Ioc (0 : ℝ) 1 = Set.Icc a b from by ext u; simpa using hiff u,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma unitUniform_quantile_eq {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    unitUniformMeasure.quantile u = u := by
  have h1 := Measure.cdf_quantile unitUniformMeasure
    (continuous_cdf_of_nullSingletonClass unitUniformMeasure) hu.1 hu.2
  rw [cdf_unitUniformMeasure] at h1
  set q := unitUniformMeasure.quantile u
  rcases le_total q 0 with hq0 | hq0
  · rw [min_eq_left (hq0.trans zero_le_one), max_eq_left hq0] at h1; linarith [hu.1]
  · rcases le_total q 1 with hq1 | hq1
    · rw [min_eq_left hq1, max_eq_right hq0] at h1; exact h1
    · rw [min_eq_right hq1, max_eq_right zero_le_one] at h1; linarith [hu.2]

private lemma integral_Ioo_sub (a b c : ℝ) (hab : a ≤ b) :
    ∫ u in Set.Ioo a b, (u - c) = (b ^ 2 - a ^ 2) / 2 - c * (b - a) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma unitUniform_integral_quantile_Ioo (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) :
    ∫ u in Set.Ioo a b, unitUniformMeasure.quantile u = (b ^ 2 - a ^ 2) / 2 := by
  rw [setIntegral_congr_fun measurableSet_Ioo
      (fun _ hu ↦ unitUniform_quantile_eq ⟨ha.trans_lt hu.1, hu.2.trans_le hb⟩),
    show (∫ u in Set.Ioo a b, u) = ∫ u in Set.Ioo a b, (u - 0) from by simp,
    integral_Ioo_sub a b 0 hab]; ring

private lemma varRisk_unitUniform_eq {S : ℝ → ℝ} (hS : Measurable S) {p s : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hle : p ≤ cdf (unitUniformMeasure.map S) s)
    (hlt : ∀ q < s, cdf (unitUniformMeasure.map S) q < p) :
    varRisk unitUniformMeasure p S = s := by
  rw [varRisk_apply]
  have : IsProbabilityMeasure (unitUniformMeasure.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  exact le_antisymm ((Measure.quantile_le_iff _ hp0 hp1).mpr hle)
    (le_of_not_gt fun h ↦ (hlt _ h).not_ge (Measure.le_cdf_quantile _ hp1))

private lemma nullSingletonClass_map_of_injective {f : ℝ → ℝ} (hf : Measurable f)
    (hinj : Function.Injective f) : NullSingletonClass (unitUniformMeasure.map f) := by
  refine ⟨fun y ↦ ?_⟩; rw [Measure.map_apply hf (measurableSet_singleton y)]
  have hsub : (f ⁻¹' {y}).Subsingleton := fun u hu v hv ↦ hinj (hu.trans hv.symm)
  exact hsub.measure_zero unitUniformMeasure

private lemma map_unitUniform_eq_of_Ioc {f : ℝ → ℝ} (hf : Measurable f)
    (hhi : ∀ u ∈ Set.Ioc (0 : ℝ) 1, f u ≤ 1)
    (hmid : ∀ x ∈ Set.Ioo (0 : ℝ) 1, cdf (unitUniformMeasure.map f) x = x) :
    unitUniformMeasure.map f = unitUniformMeasure := by
  have hcdf_eq : cdf (unitUniformMeasure.map f) = cdf unitUniformMeasure := by
    ext x; rw [cdf_unitUniformMeasure]
    rcases le_or_gt x 0 with hx0 | hx0
    · rw [min_eq_left (hx0.trans zero_le_one), max_eq_left hx0]
      refine le_antisymm ?_ (cdf_nonneg _ x)
      have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0)).comp (tendsto_add_atTop_nat 1)
      refine ge_of_tendsto htend (Eventually.of_forall fun n : ℕ ↦ ?_)
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hn : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
      exact (monotone_cdf _ (hx0.trans hn.1.le)).trans (hmid _ hn).le
    · rcases lt_or_ge x 1 with hx1 | hx1
      · rw [min_eq_left hx1.le, max_eq_right hx0.le]; exact hmid x ⟨hx0, hx1⟩
      · rw [min_eq_right hx1, max_eq_right zero_le_one]
        refine le_antisymm (cdf_le_one _ x) ?_
        rw [cdf_eq_real, map_measureReal_apply hf measurableSet_Iic, unitUniform_real_inter_Ioc]
        have hsub : Set.Ioc (0 : ℝ) 1 ⊆ f ⁻¹' Set.Iic x ∩ Set.Ioc (0 : ℝ) 1 :=
          fun u hu ↦ ⟨(hhi u hu).trans hx1, hu⟩
        have hne : volume (f ⁻¹' Set.Iic x ∩ Set.Ioc (0 : ℝ) 1) ≠ ⊤ :=
          ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; simp) (measure_mono Set.inter_subset_right)
        simpa [Real.volume_Ioc] using ENNReal.toReal_mono hne (measure_mono hsub)
  exact Measure.eq_of_cdf _ _ hcdf_eq

/-- **Counterexample 1**: two random variables `X₁, X₂ ~ Unif[0, 1]` (both with
continuous CDFs) whose dependent sum `S = X₁ + X₂` has an atom at `2/3` (`F_S(VaR_{1/2}(S)) = 2/3
≠ 1/2`) and satisfies `MES_{1/2}(X₁, S) = 5/6 > 3/4 = ES_{1/2}(X₁)`. -/
theorem exists_continuous_marginals_mesRisk_gt_esRisk :
    ∃ (X₁ X₂ : ℝ → ℝ),
      Measurable X₁ ∧ Measurable X₂ ∧
      unitUniformMeasure.map X₁ = unitUniformMeasure ∧
      unitUniformMeasure.map X₂ = unitUniformMeasure ∧
      Continuous (cdf (unitUniformMeasure.map X₁)) ∧
      Continuous (cdf (unitUniformMeasure.map X₂)) ∧
      cdf (unitUniformMeasure.map (fun u ↦ X₁ u + X₂ u))
        (varRisk unitUniformMeasure (1 / 2) (fun u ↦ X₁ u + X₂ u)) ≠ 1 / 2 ∧
      esRisk unitUniformMeasure (1 / 2) X₁ <
        mesRisk unitUniformMeasure (1 / 2) X₁ (fun u ↦ X₁ u + X₂ u) := by
  let X₁ : ℝ → ℝ := id; let X₂ : ℝ → ℝ := fun u ↦ if u ≤ 2 / 3 then 2 / 3 - u else u
  have hX₁_m : Measurable X₁ := measurable_id
  have hX₂_m : Measurable X₂ :=
    Measurable.ite measurableSet_Iic (measurable_const.sub measurable_id) measurable_id
  have hmap₁ : unitUniformMeasure.map X₁ = unitUniformMeasure := Measure.map_id
  have hmap₂ : unitUniformMeasure.map X₂ = unitUniformMeasure := by
    refine map_unitUniform_eq_of_Ioc hX₂_m (fun u hu ↦ ?_) (fun x hx ↦ ?_)
    · dsimp only [X₂]; split_ifs <;> linarith [hu.1, hu.2]
    · rcases lt_trichotomy x (2 / 3) with hx23 | rfl | hx23
      · rw [cdf_map_unitUniform_eq_of_Icc hX₂_m (a := 2 / 3 - x) (b := 2 / 3) (by linarith [hx.1])
          fun u ↦ by dsimp only [X₂]; split_ifs <;> grind]; ring
      · rw [cdf_map_unitUniform_eq_of_Ioc hX₂_m (a := 0) (b := 2 / 3) (by norm_num)
          fun u ↦ by dsimp only [X₂]; split_ifs <;> grind]; norm_num
      · rw [cdf_map_unitUniform_eq_of_Ioc hX₂_m (a := 0) (b := x) hx.1.le
          fun u ↦ by dsimp only [X₂]; split_ifs <;> grind]; ring
  let S : ℝ → ℝ := fun u ↦ X₁ u + X₂ u
  have hS_m : Measurable S := hX₁_m.add hX₂_m
  have hS_eq : ∀ u : ℝ, S u = if u ≤ 2 / 3 then 2 / 3 else 2 * u := fun u ↦ by
    dsimp only [S, X₁, X₂, id]; split_ifs <;> ring
  have hS_lt : ∀ q < (2 / 3 : ℝ), cdf (unitUniformMeasure.map S) q = 0 := fun q hq ↦ by
    rw [cdf_eq_real, map_measureReal_apply hS_m measurableSet_Iic, unitUniform_real_inter_Ioc,
      show S ⁻¹' Set.Iic q ∩ Set.Ioc (0 : ℝ) 1 = ∅ from by
        ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc,
          Set.mem_empty_iff_false, iff_false, not_and, hS_eq u]
        intro hle hu; split_ifs at hle <;> linarith,
      measure_empty, ENNReal.toReal_zero]
  have hS_23 : cdf (unitUniformMeasure.map S) (2 / 3) = 2 / 3 := by
    rw [cdf_map_unitUniform_eq_of_Ioc hS_m (a := 0) (b := 2 / 3) (by norm_num)
      fun u ↦ by rw [hS_eq u]; split_ifs <;> grind]; norm_num
  have hvar : varRisk unitUniformMeasure (1 / 2) S = 2 / 3 :=
    varRisk_unitUniform_eq hS_m (by norm_num) (by norm_num) (by rw [hS_23]; norm_num)
      (fun q hq ↦ by rw [hS_lt q hq]; norm_num)
  have hpre : (S ⁻¹' Set.Ioi (rvValueAtRisk unitUniformMeasure (1 / 2) S) : Set ℝ) =ᵐ[
      unitUniformMeasure] Set.Ioo (2 / 3) 1 := by
    rw [← varRisk_def, hvar]; filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Ioo, hS_eq u]; split_ifs <;> grind
  have hmes : mesRisk unitUniformMeasure (1 / 2) X₁ S = 5 / 6 := by
    rw [mesRisk_apply, cond_congr_ae hpre, integral_cond_eq_inv_mul_setIntegral,
      unitUniform_inv_mul_setIntegral_Ioo (by norm_num) (by norm_num) le_rfl,
      show (∫ u in Set.Ioo (2 / 3 : ℝ) 1, X₁ u) = ∫ u in Set.Ioo (2 / 3 : ℝ) 1, (u - 0) from
        by simp [X₁],
      integral_Ioo_sub (2 / 3) 1 0 (by norm_num)]; norm_num
  have hes : esRisk unitUniformMeasure (1 / 2) X₁ = 3 / 4 := by
    rw [esRisk_apply, hmap₁,
      unitUniform_integral_quantile_Ioo (1 / 2) 1 (by norm_num) (by norm_num) le_rfl]; norm_num
  exact ⟨X₁, X₂, hX₁_m, hX₂_m, hmap₁, hmap₂,
    by rw [hmap₁]; exact continuous_cdf_of_nullSingletonClass unitUniformMeasure,
    by rw [hmap₂]; exact continuous_cdf_of_nullSingletonClass unitUniformMeasure,
    by rw [hvar, hS_23]; norm_num, by linarith⟩

/-- **Counterexample to necessity of countermonotonicity**: atomless continuous-CDF risks
`X₁ ~ Unif[0, 1]` and `X₂` (uniform on `(-1/2, 0) ∪ (1, 3/2)`) with `S = X₁ + X₂ = 2U ~ Unif[0, 2]`
attaining `MES_{1/2}(X₁, S) = 1/4 = LES_{1/2}(X₁)` while failing countermonotonicity. -/
theorem exists_mesRisk_eq_lesRisk_not_isCountermonotone :
    ∃ (X₁ X₂ : ℝ → ℝ),
      Measurable X₁ ∧ Measurable X₂ ∧
      unitUniformMeasure.map X₁ = unitUniformMeasure ∧
      NullSingletonClass (unitUniformMeasure.map X₂) ∧
      mesRisk unitUniformMeasure (1 / 2) X₁ (fun u ↦ X₁ u + X₂ u) =
        leftExpectedShortfall unitUniformMeasure (1 - 1 / 2) X₁ ∧
      ¬ IsCountermonotone unitUniformMeasure X₁ (fun u ↦ X₁ u + X₂ u) := by
  let X₁ : ℝ → ℝ := fun u ↦ if u < 1 / 2 then u + 1 / 2 else u - 1 / 2
  let X₂ : ℝ → ℝ := fun u ↦ if u < 1 / 2 then u - 1 / 2 else u + 1 / 2
  have hX₁_m : Measurable X₁ := Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_id.add_const _) (measurable_id.sub_const _)
  have hX₂_m : Measurable X₂ := Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_id.sub_const _) (measurable_id.add_const _)
  have hmap₁ : unitUniformMeasure.map X₁ = unitUniformMeasure := by
    refine map_unitUniform_eq_of_Ioc hX₁_m (fun u hu ↦ ?_) (fun x hx ↦ ?_)
    · dsimp only [X₁]; split_ifs <;> linarith [hu.1, hu.2]
    · rcases lt_or_ge x (1 / 2) with hx12 | hx12
      · rw [cdf_map_unitUniform_eq_of_Icc hX₁_m (a := 1 / 2) (b := x + 1 / 2) (by linarith [hx.1])
          fun u ↦ by dsimp only [X₁]; split_ifs <;> grind]; ring
      · have hinter : X₁ ⁻¹' Set.Iic x ∩ Set.Ioc (0 : ℝ) 1 =
            Set.Ioc (0 : ℝ) (x - 1 / 2) ∪ Set.Icc (1 / 2) 1 := by
          ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc,
            Set.mem_union, Set.mem_Icc, X₁]; split_ifs <;> grind
        rw [cdf_eq_real, map_measureReal_apply hX₁_m measurableSet_Iic, unitUniform_real_inter_Ioc,
          hinter, measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦
            by linarith [h1.2, h2.1, hx.2]) measurableSet_Icc,
          Real.volume_Ioc, Real.volume_Icc, ENNReal.toReal_add (by simp) (by simp),
          ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by norm_num)]; ring
  have hnull₂ : NullSingletonClass (unitUniformMeasure.map X₂) :=
    nullSingletonClass_map_of_injective hX₂_m fun u v huv ↦ by
      dsimp only [X₂] at huv; split_ifs at huv with hu hv <;> linarith
  let S : ℝ → ℝ := fun u ↦ X₁ u + X₂ u
  have hS_eq : S = fun u ↦ 2 * u := by ext u; dsimp only [S, X₁, X₂]; split_ifs <;> ring
  have hS_m : Measurable S := hX₁_m.add hX₂_m
  have hnullS : NullSingletonClass (unitUniformMeasure.map S) :=
    nullSingletonClass_map_of_injective hS_m fun u v huv ↦ by rw [hS_eq] at huv; linarith
  have hS_cdf : ∀ y : ℝ, 0 ≤ y → y ≤ 2 → cdf (unitUniformMeasure.map S) y = y / 2 :=
    fun y hy0 hy2 ↦ by
      rw [cdf_map_unitUniform_eq_of_Ioc hS_m (a := 0) (b := y / 2) (by linarith)
        fun u ↦ by rw [hS_eq]; grind, sub_zero]
  have hvarS : rvValueAtRisk unitUniformMeasure (1 / 2) S = 1 := by
    rw [← varRisk_def]
    refine varRisk_unitUniform_eq hS_m (by norm_num) (by norm_num)
      (by rw [hS_cdf 1 zero_le_one (by norm_num)]) fun q hq ↦ ?_
    rcases le_or_gt 0 q with hq0 | hq0
    · rw [hS_cdf q hq0 (by linarith)]; linarith
    · rw [cdf_eq_real, map_measureReal_apply hS_m measurableSet_Iic, unitUniform_real_inter_Ioc,
        show S ⁻¹' Set.Iic q ∩ Set.Ioc (0 : ℝ) 1 = ∅ from by
          ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc,
            Set.mem_empty_iff_false, iff_false, not_and, hS_eq]
          intro _ _; linarith,
        measure_empty, ENNReal.toReal_zero]; norm_num
  have hpreS : (S ⁻¹' Set.Ioi (rvValueAtRisk unitUniformMeasure (1 / 2) S) : Set ℝ) =ᵐ[
      unitUniformMeasure] Set.Ioo (1 / 2) 1 := by
    rw [hvarS]; filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Ioo, hS_eq]
    exact ⟨fun _ ↦ ⟨by linarith, hu.2⟩, fun ⟨_, _⟩ ↦ by linarith⟩
  have hmes : mesRisk unitUniformMeasure (1 / 2) X₁ S = 1 / 4 := by
    rw [mesRisk_apply, cond_congr_ae hpreS, integral_cond_eq_inv_mul_setIntegral,
      unitUniform_inv_mul_setIntegral_Ioo (by norm_num) (by norm_num) le_rfl,
      setIntegral_congr_fun (g := fun u : ℝ ↦ u - 1 / 2) measurableSet_Ioo
        (fun _ hu ↦ ite_eq_right_iff.mpr fun hlt ↦ False.elim (hu.1.not_gt hlt)),
      integral_Ioo_sub (1 / 2) 1 (1 / 2) (by norm_num)]; norm_num
  have hles : leftExpectedShortfall unitUniformMeasure (1 - 1 / 2) X₁ = 1 / 4 := by
    have hcont₁ : Continuous (cdf (unitUniformMeasure.map X₁)) := by
      rw [hmap₁]; exact continuous_cdf_of_nullSingletonClass unitUniformMeasure
    have hcdf₁ := cdf_rvValueAtRisk_eq_of_continuous_cdf hcont₁
      (by norm_num : (1 - 1 / 2 : ℝ) ∈ Set.Ioo 0 1)
    rw [leftExpectedShortfall_eq_quantile_integral
      (integrable_of_map_eq_id hX₁_m hmap₁ integrable_id_unitUniform) (by norm_num) hcdf₁, hmap₁,
      show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
      unitUniform_integral_quantile_Ioo 0 (1 / 2) le_rfl (by norm_num) (by norm_num)]; norm_num
  refine ⟨X₁, X₂, hX₁_m, hX₂_m, hmap₁, hnull₂, hmes.trans hles.symm, fun hcm ↦ ?_⟩
  have hnull₁ : NullSingletonClass (unitUniformMeasure.map X₁) := by rw [hmap₁]; infer_instance
  have hae_Ioo : ∀ᵐ u ∂unitUniformMeasure, u ∈ Set.Ioo (1 / 2 : ℝ) 1 → (2 * u - 1 / 2 = 1) := by
    filter_upwards [(isCountermonotone_iff_ae_cdf_add_eq_one hX₁_m hS_m).mp hcm] with u hu huIoo
    have hX1_val : X₁ u = u - 1 / 2 := by dsimp only [X₁]; split_ifs <;> linarith [huIoo.1]
    have hcdf1 : cdf (unitUniformMeasure.map X₁) (X₁ u) = u - 1 / 2 := by
      rw [hmap₁, cdf_unitUniformMeasure, hX1_val,
        min_eq_left (by linarith [huIoo.2]), max_eq_right (by linarith [huIoo.1])]
    have hcdf2 : cdf (unitUniformMeasure.map S) (S u) = u := by
      rw [hS_cdf (S u) (by rw [hS_eq]; linarith [huIoo.1]) (by rw [hS_eq]; linarith [huIoo.2]),
        hS_eq]; ring
    rw [hcdf1, hcdf2] at hu; linarith
  have hsub : Set.Ioo (1 / 2 : ℝ) 1 \ {(3 / 4 : ℝ)} ⊆
      {u | ¬ (u ∈ Set.Ioo (1 / 2 : ℝ) 1 → 2 * u - 1 / 2 = 1)} :=
    fun _ ⟨hu1, hu2⟩ himp ↦ hu2 (Set.mem_singleton_iff.mpr (by linarith [himp hu1]))
  have hreal0 : unitUniformMeasure.real (Set.Ioo (1 / 2 : ℝ) 1 \ {(3 / 4 : ℝ)}) = 0 := by
    rw [measureReal_def, measure_mono_null hsub (ae_iff.mp hae_Ioo), ENNReal.toReal_zero]
  rw [measureReal_sdiff
      (Set.singleton_subset_iff.mpr (by norm_num : (3 / 4 : ℝ) ∈ Set.Ioo (1 / 2) 1))
      (measurableSet_singleton _),
    unitUniform_real_Ioo (by norm_num) (by norm_num) le_rfl] at hreal0
  have hsing : unitUniformMeasure.real {(3 / 4 : ℝ)} = 0 := by simp [measureReal_def]
  linarith

/-- **Counterexample 3**: for `d = 2` and `F₀ = F₁ = Unif[0, 1]` (which is jointly
mixable with center `1`), the antimonotone coupling `antimonotoneSumVector F 1` yields a
degenerate point-mass aggregate sum `S = 1` almost surely, so `F_S(VaR_p(S)) = 1 ≠ p` and
`MES_p(X₁, S) = 0 ≠ LES_{1-p}(F₁)` for every `p ∈ Set.Ioo 0 1`. -/
theorem exists_jointlyMixable_fin2_degenerate_aggRisk {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    let F : Fin 2 → Measure ℝ := fun _ ↦ unitUniformMeasure
    IsJointlyMixableTupleWith (fun b : Fin 2 ↦ if b = 0 then F 0 else F 1) 1 ∧
    aggRisk (antimonotoneSumVector F 1) =ᵐ[unitUniformMeasure] (fun _ ↦ (1 : ℝ)) ∧
    cdf (unitUniformMeasure.map (aggRisk (antimonotoneSumVector F 1)))
      (varRisk unitUniformMeasure p (aggRisk (antimonotoneSumVector F 1))) ≠ p ∧
    mesRisk unitUniformMeasure p (antimonotoneSumVector F 1 1)
      (aggRisk (antimonotoneSumVector F 1)) ≠ leftExpectedShortfall (F 1) (1 - p) id := by
  intro F
  have hjm : IsJointlyMixableTupleWith (fun b : Fin 2 ↦ if b = 0 then F 0 else F 1) 1 := by
    rw [isJointlyMixableTupleWith_def]
    refine ⟨ℝ, inferInstance, unitUniformMeasure, inferInstance,
      fun b u ↦ if b = 0 then u else 1 - u, fun b ↦ ?_, fun b ↦ ?_, ?_⟩
    · fin_cases b <;> fun_prop
    · fin_cases b; · simp [F]
      · simpa [F] using map_unitUniform_one_sub
    · refine ae_of_all unitUniformMeasure fun u ↦ ?_; rw [Fin.sum_univ_two]; simp
  have hae : aggRisk (antimonotoneSumVector F 1) =ᵐ[unitUniformMeasure] (fun _ ↦ (1 : ℝ)) := by
    have hemp : ((Finset.univ : Finset (Fin 2)).erase 1).erase 0 = ∅ := by decide
    simpa [hemp] using aggRisk_jointlyMixable_ae F 1 0 (by decide) 1 hjm
  have hmap : unitUniformMeasure.map (aggRisk (antimonotoneSumVector F 1)) = Measure.dirac 1 := by
    rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]
  have hvar : varRisk unitUniformMeasure p (aggRisk (antimonotoneSumVector F 1)) = 1 := by
    rw [varRisk_apply, hmap, Measure.quantile_def]
    refine le_antisymm
      (csInf_le (Measure.bddBelow_setOf_le_cdf _ hp.1) (by
        rw [Set.mem_ofPred_eq, cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic]
        simp [hp.2.le]))
      (le_csInf (Measure.nonempty_setOf_le_cdf _ hp.2) fun x hx ↦ by
        by_contra hlt; push Not at hlt
        have h0 : cdf (Measure.dirac (1 : ℝ)) x = 0 := by
          rw [cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic]; simp [hlt]
        rw [Set.mem_ofPred_eq, h0] at hx; linarith [hp.1])
  have hcdf_ne : cdf (unitUniformMeasure.map (aggRisk (antimonotoneSumVector F 1)))
      (varRisk unitUniformMeasure p (aggRisk (antimonotoneSumVector F 1))) ≠ p := by
    rw [hvar, hmap, cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic]
    simp; linarith [hp.2]
  have hmes0 : mesRisk unitUniformMeasure p (antimonotoneSumVector F 1 1)
      (aggRisk (antimonotoneSumVector F 1)) = 0 := by
    rw [mesRisk_apply]
    have hemp : ((aggRisk (antimonotoneSumVector F 1) ⁻¹'
        Set.Ioi (rvValueAtRisk unitUniformMeasure p
          (aggRisk (antimonotoneSumVector F 1)))) : Set ℝ) =ᵐ[unitUniformMeasure] ∅ := by
      have hvar' :
          rvValueAtRisk unitUniformMeasure p (aggRisk (antimonotoneSumVector F 1)) = 1 := hvar
      rw [hvar']; filter_upwards [hae] with u _; simp_all
    rw [cond_congr_ae hemp, cond_empty, integral_zero_measure]
  have hles_pos : 0 < leftExpectedShortfall (F 1) (1 - p) id := by
    have hp' : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
    have hF_cdf := cdf_rvValueAtRisk_eq_of_continuous_cdf
      (by rw [Measure.map_id]; exact continuous_cdf_of_nullSingletonClass unitUniformMeasure) hp'
    rw [leftExpectedShortfall_eq_quantile_integral integrable_id_unitUniform hp' hF_cdf,
      Measure.map_id, unitUniform_integral_quantile_Ioo 0 (1 - p) le_rfl hp'.1.le hp'.2.le]
    exact mul_pos (inv_pos.mpr hp'.1) (by nlinarith [hp'.1])
  exact ⟨hjm, hae, hcdf_ne, by linarith⟩

/-- **Sharpness witness for Proposition 2.2 (`d = 2`)**: for `d = 2` symmetric continuous
marginals `F₀ = F₁ = Unif[0, 1]` (center `μ = 1/2`), `antimonotoneSumVector F 1` yields a
degenerate constant sum `S = 1` almost surely, so `F_S(VaR_p(S)) = 1 ≠ p` and
`MES_p(X₁, S) = 0 ≠ LES_{1-p}(F₁)` for every `p ∈ Set.Ioo 0 1`. -/
theorem exists_symmetric_fin2_degenerate_aggRisk {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    let F : Fin 2 → Measure ℝ := fun _ ↦ unitUniformMeasure
    unitUniformMeasure.map (fun x : ℝ ↦ 2 * (1 / 2 : ℝ) - x) = unitUniformMeasure ∧
    Continuous (cdf unitUniformMeasure) ∧
    aggRisk (antimonotoneSumVector F 1) =ᵐ[unitUniformMeasure] (fun _ ↦ (1 : ℝ)) ∧
    cdf (unitUniformMeasure.map (aggRisk (antimonotoneSumVector F 1)))
      (varRisk unitUniformMeasure p (aggRisk (antimonotoneSumVector F 1))) = 1 ∧
    cdf (unitUniformMeasure.map (aggRisk (antimonotoneSumVector F 1)))
      (varRisk unitUniformMeasure p (aggRisk (antimonotoneSumVector F 1))) ≠ p ∧
    mesRisk unitUniformMeasure p (antimonotoneSumVector F 1 1)
      (aggRisk (antimonotoneSumVector F 1)) = 0 ∧
    mesRisk unitUniformMeasure p (antimonotoneSumVector F 1 1)
      (aggRisk (antimonotoneSumVector F 1)) ≠ leftExpectedShortfall (F 1) (1 - p) id := by
  intro F
  have hsym : unitUniformMeasure.map (fun x : ℝ ↦ 2 * (1 / 2 : ℝ) - x) = unitUniformMeasure := by
    rw [show (fun x : ℝ ↦ 2 * (1 / 2 : ℝ) - x) = fun x ↦ 1 - x from by ext x; ring]
    exact map_unitUniform_one_sub
  have hcont : Continuous (cdf unitUniformMeasure) :=
    continuous_cdf_of_nullSingletonClass unitUniformMeasure
  obtain ⟨_, hae, hcdf_ne, hmes_ne⟩ := exists_jointlyMixable_fin2_degenerate_aggRisk hp
  have hmap : unitUniformMeasure.map (aggRisk (antimonotoneSumVector F 1)) = Measure.dirac 1 := by
    rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]
  have hvar : varRisk unitUniformMeasure p (aggRisk (antimonotoneSumVector F 1)) = 1 := by
    rw [varRisk_apply, hmap, Measure.quantile_def]
    refine le_antisymm
      (csInf_le (Measure.bddBelow_setOf_le_cdf _ hp.1) (by
        rw [Set.mem_ofPred_eq, cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic]
        simp [hp.2.le]))
      (le_csInf (Measure.nonempty_setOf_le_cdf _ hp.2) fun x hx ↦ by
        by_contra hlt; push Not at hlt
        have h0 : cdf (Measure.dirac (1 : ℝ)) x = 0 := by
          rw [cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic]; simp [hlt]
        rw [Set.mem_ofPred_eq, h0] at hx; linarith [hp.1])
  have hcdf_one : cdf (unitUniformMeasure.map (aggRisk (antimonotoneSumVector F 1)))
      (varRisk unitUniformMeasure p (aggRisk (antimonotoneSumVector F 1))) = 1 := by
    rw [hvar, hmap, cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic]; simp
  have hmes0 : mesRisk unitUniformMeasure p (antimonotoneSumVector F 1 1)
      (aggRisk (antimonotoneSumVector F 1)) = 0 := by
    rw [mesRisk_apply]
    have hemp : ((aggRisk (antimonotoneSumVector F 1) ⁻¹'
        Set.Ioi (rvValueAtRisk unitUniformMeasure p
          (aggRisk (antimonotoneSumVector F 1)))) : Set ℝ) =ᵐ[unitUniformMeasure] ∅ := by
      have hvar' :
          rvValueAtRisk unitUniformMeasure p (aggRisk (antimonotoneSumVector F 1)) = 1 := hvar
      rw [hvar']
      filter_upwards [hae] with u hu
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_empty_iff_false,
        show aggRisk (antimonotoneSumVector F 1) u = 1 from hu, lt_self_iff_false]
    rw [cond_congr_ae hemp, cond_empty, integral_zero_measure]
  exact ⟨hsym, hcont, hae, hcdf_one, hcdf_ne, hmes0, hmes_ne⟩

/-- **Sharpness witness for Proposition 2.2 (`d = 1`)**: for `d = 1` symmetric continuous
marginal `F₀ = Unif[0, 1]` (center `μ = 1/2`), `S = aggRisk (antimonotoneSumVector F 0)` equals
`X₀` itself (comonotone rather than countermonotone), so `F_S(VaR_p(S)) = p` yet
`MES_p(X₀, S) = (1 + p) / 2 > (1 - p) / 2 = LES_{1-p}(F₀)` for every `p ∈ Set.Ioo 0 1`. -/
theorem exists_symmetric_fin1_comonotone_aggRisk {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    let F : Fin 1 → Measure ℝ := fun _ ↦ unitUniformMeasure
    unitUniformMeasure.map (fun x : ℝ ↦ 2 * (1 / 2 : ℝ) - x) = unitUniformMeasure ∧
    Continuous (cdf unitUniformMeasure) ∧
    aggRisk (antimonotoneSumVector F 0) = (fun u ↦ antimonotoneSumVector F 0 0 u) ∧
    cdf (unitUniformMeasure.map (aggRisk (antimonotoneSumVector F 0)))
      (varRisk unitUniformMeasure p (aggRisk (antimonotoneSumVector F 0))) = p ∧
    mesRisk unitUniformMeasure p (antimonotoneSumVector F 0 0)
      (aggRisk (antimonotoneSumVector F 0)) = (1 + p) / 2 ∧
    leftExpectedShortfall unitUniformMeasure (1 - p) id = (1 - p) / 2 ∧
    leftExpectedShortfall unitUniformMeasure (1 - p) id <
      mesRisk unitUniformMeasure p (antimonotoneSumVector F 0 0)
        (aggRisk (antimonotoneSumVector F 0)) ∧
    mesRisk unitUniformMeasure p (antimonotoneSumVector F 0 0)
      (aggRisk (antimonotoneSumVector F 0)) ≠ leftExpectedShortfall (F 0) (1 - p) id := by
  intro F
  have hsym : unitUniformMeasure.map (fun x : ℝ ↦ 2 * (1 / 2 : ℝ) - x) = unitUniformMeasure := by
    rw [show (fun x : ℝ ↦ 2 * (1 / 2 : ℝ) - x) = fun x ↦ 1 - x from by ext x; ring]
    exact map_unitUniform_one_sub
  have hcont : Continuous (cdf unitUniformMeasure) :=
    continuous_cdf_of_nullSingletonClass unitUniformMeasure
  have hS_eq : aggRisk (antimonotoneSumVector F 0) = fun u ↦ antimonotoneSumVector F 0 0 u := by
    ext u; simp [aggRisk_apply]
  have hS_meas : Measurable (aggRisk (antimonotoneSumVector F 0)) :=
    measurable_aggRisk (measurable_antimonotoneSumVector F 0)
  have hS_map : unitUniformMeasure.map (aggRisk (antimonotoneSumVector F 0)) =
      unitUniformMeasure := by
    rw [hS_eq]; exact map_antimonotoneSumVector F 0 0
  have hS_int : Integrable (aggRisk (antimonotoneSumVector F 0)) unitUniformMeasure :=
    integrable_of_map_eq_id hS_meas hS_map integrable_id_unitUniform
  have hS_cdf : cdf (unitUniformMeasure.map (aggRisk (antimonotoneSumVector F 0)))
      (varRisk unitUniformMeasure p (aggRisk (antimonotoneSumVector F 0))) = p := by
    simpa only [varRisk_def] using cdf_rvValueAtRisk_eq_of_continuous_cdf
      (by rw [hS_map]; exact hcont) hp
  have h1p : (1 : ℝ) - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  have hmes : mesRisk unitUniformMeasure p (antimonotoneSumVector F 0 0)
      (aggRisk (antimonotoneSumVector F 0)) = (1 + p) / 2 := by
    have hX_eq : antimonotoneSumVector F 0 0 = aggRisk (antimonotoneSumVector F 0) := hS_eq.symm
    rw [mesRisk_def, hX_eq, marginalExpectedShortfall_self_eq_rvExpectedShortfall
      hS_int hp (by simpa only [varRisk_def] using hS_cdf), rvExpectedShortfall_apply,
      expectedShortfall_apply, hS_map,
      unitUniform_integral_quantile_Ioo p 1 hp.1.le hp.2.le le_rfl]
    field_simp [h1p]; ring
  have hles : leftExpectedShortfall unitUniformMeasure (1 - p) id = (1 - p) / 2 := by
    have hp' : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
    have hF_cdf := cdf_rvValueAtRisk_eq_of_continuous_cdf
      (by rw [Measure.map_id]; exact hcont) hp'
    rw [leftExpectedShortfall_eq_quantile_integral integrable_id_unitUniform hp' hF_cdf,
      Measure.map_id, unitUniform_integral_quantile_Ioo 0 (1 - p) le_rfl hp'.1.le hp'.2.le]
    field_simp [h1p]; ring
  have hlt : leftExpectedShortfall unitUniformMeasure (1 - p) id <
      mesRisk unitUniformMeasure p (antimonotoneSumVector F 0 0)
        (aggRisk (antimonotoneSumVector F 0)) := by
    rw [hles, hmes]; linarith [hp.1]
  exact ⟨hsym, hcont, hS_eq, hS_cdf, hmes, hles, hlt, hlt.ne'⟩

end SourceErrataWitnesses

end Papers.arxiv_2504_19953
