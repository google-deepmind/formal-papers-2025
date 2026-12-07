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

import PaperLib.Probability.Copula.Wasserstein
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Quantile.Map

/-!
# Factor Models, Dependence-Uncertainty Spread, and Systemic Risk Criticality Indices

Formalization of the dependence-uncertainty spread $\delta_{j,p}$, conditional rearrangement
bounds for factor models, Additive ($\mathrm{ABRM}$), Multiplicative ($\mathrm{MBRM}$), and
Minimum-Based ($\mathrm{MBBRM}$) background risk models, the Fama–French five-factor model, and
Systemic Risk Criticality Indices ($\mathrm{SRCI}$s) from `arXiv:2504.19953v2`.

## Main declarations

* `depUncertaintySpread_nonneg`, `depUncertaintySpread_le_one`,
  `depUncertaintySpread_eq_zero`, `depUncertaintySpread_eq_one_of_eq`: bounds and boundary
  values for the dependence-uncertainty spread $\delta_{j,p}$.
* `mesRisk_add_const_shift`: location-shift equivariance for factor models.
* `abrmRisk`, `quantile_abrmRisk`, `abrm_mes_bounds`, `abrm_mes_upper_of_deterministic`,
  `abrm_mes_upper_of_deterministic_of_noAtoms`: Additive Background Risk Model.
* `mbrmRisk`, `quantile_mbrmRisk`, `mbrm_mes_bounds`, `mbrm_mes_upper_of_deterministic`,
  `mbrm_mes_upper_of_deterministic_of_noAtoms`: Multiplicative Background Risk Model.
* `mbbrmRisk`, `quantile_mbbrmRisk`, `mbbrm_mes_bounds`, `mbbrm_mes_upper_of_deterministic`:
  Minimum-Based Background Risk Model.
* `famaFrenchRisk`, `quantile_famaFrenchRisk`, `famaFrench_mes_bounds`,
  `famaFrench_mes_upper_of_deterministic`: Fama–French five-factor model bounds.
* `srci_le_of_mes_le`, `srciConstrained_eq_of_upper_eq`,
  `srciConstrained_lt_srciUnconstrained_of_upper_eq`,
  `one_sub_srciConstrained_div_one_sub_srciUnconstrained`: $\mathrm{SRCI}$ monotonicity and
  upper-bound-coincidence identities.

## Source correspondence

* Section 2.2 (`\label{upper bound}`), Section 3 (`\label{factor models sec}`), and Section 5
  (Fama–French five-factor model and Section 5.4) of `MES_under_dependence_uncertainty_v4.tex`
  (`arXiv:2504.19953v2`).

## Formalization notes

* In Section 3 (`\label{risk bounds for ABRM}`, `\label{risk bound for MBRM}`,
  `\label{risk bound for MBBRM}`), the paper states upper bounds using the comonotonic sum
  (e.g., $Y \sum_i b_i + \sum_i \sigma_i G_i^{-1}(U)$) in place of the conditional aggregate
  quantile $S_Y^c = F_{S_{|Y}}^{-1}(U)$ for general non-deterministic $Y$; when $Y$ is not
  deterministic, that replacement fails in general (witnessed by
  `exists_abrm_nondeterministic_comonotone_sum_counterexample`). When $Y$ is deterministic and
  $F_S(\mathrm{VaR}_p(S)) = p$, the comonotonic sum inequality holds under positive upper-tail
  probability of the comonotonic sum.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_19953

/-! ### 1. Dependence-Uncertainty Spread -/

section DependenceUncertaintySpread

/-- Nonnegativity of `depUncertaintySpread m M mF MF` when `m ≤ mF ≤ MF ≤ M`. -/
theorem depUncertaintySpread_nonneg {m M mF MF : ℝ} (hm : m ≤ mF) (hf : mF ≤ MF)
    (hM : MF ≤ M) : 0 ≤ depUncertaintySpread m M mF MF := by
  rcases eq_or_ne M m with rfl | hne
  · simp
  · have hpos : 0 < M - m := sub_pos.mpr (lt_of_le_of_ne (hm.trans (hf.trans hM)) hne.symm)
    rw [depUncertaintySpread_of_ne hne, sub_nonneg, div_le_one hpos]
    linarith

/-- Upper bound `depUncertaintySpread m M mF MF ≤ 1` when `m ≤ M` and `mF ≤ MF`. -/
theorem depUncertaintySpread_le_one {m M mF MF : ℝ} (hmM : m ≤ M) (hf : mF ≤ MF) :
    depUncertaintySpread m M mF MF ≤ 1 := by
  rcases eq_or_ne M m with rfl | hne
  · simp
  · have hpos : 0 < M - m := sub_pos.mpr (lt_of_le_of_ne hmM hne.symm)
    rw [depUncertaintySpread_of_ne hne, sub_le_self_iff]
    exact div_nonneg (sub_nonneg.mpr hf) hpos.le

/-- When `mF = m`, `MF = M`, and `M ≠ m`, the dependence-uncertainty spread vanishes. -/
theorem depUncertaintySpread_eq_zero {m M mF MF : ℝ} (hm : mF = m) (hM : MF = M)
    (hne : M ≠ m) : depUncertaintySpread m M mF MF = 0 := by
  rw [depUncertaintySpread_of_ne hne, hm, hM, div_self (sub_ne_zero.mpr hne), sub_self]

/-- When `MF = mF`, the dependence-uncertainty spread equals `1`. -/
theorem depUncertaintySpread_eq_one_of_eq {m M mF MF : ℝ} (h : MF = mF) :
    depUncertaintySpread m M mF MF = 1 := by
  rcases eq_or_ne M m with rfl | hne
  · simp
  · rw [depUncertaintySpread_of_ne hne, h, sub_self, zero_div, sub_zero]

end DependenceUncertaintySpread

/-! ### 2. Location-Shift Equivariance and General Factor-Model Rearrangement Bounds -/

section FactorModelBounds

/-- Location-shift equivariance of Marginal Expected Shortfall: shifting each `X i` by a
constant `μ i` shifts `MES_p(X_j, S)` by `μ j`. -/
theorem mesRisk_add_const_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (μ : Fin d → ℝ) (X : Fin d → Ω → ℝ) (j : Fin d)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hX : ∀ i, Measurable (X i)) (hXj : Integrable (X j) P)
    (hpos : P (aggRisk X ⁻¹' Set.Ioi (varRisk P p (aggRisk X))) ≠ 0) :
    mesRisk P p (fun ω ↦ μ j + X j ω) (fun ω ↦ ∑ i : Fin d, (μ i + X i ω)) =
      μ j + mesRisk P p (X j) (aggRisk X) := by
  set S : Ω → ℝ := aggRisk X
  set c : ℝ := ∑ i : Fin d, μ i
  have hS : Measurable S := measurable_aggRisk hX
  have hsum : (fun ω ↦ ∑ i : Fin d, (μ i + X i ω)) = fun ω ↦ c + S ω := by
    ext ω; simp [c, S, Finset.sum_add_distrib]
  have hprobS : IsProbabilityMeasure (P.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  have hvar : varRisk P p (fun ω ↦ c + S ω) = c + varRisk P p S := by
    rw [varRisk_apply, show (fun ω ↦ c + S ω) = (fun s ↦ c + 1 * s) ∘ S from by ext ω; simp,
      ← Measure.map_map (by fun_prop) hS,
      TauCeti.Probability.quantile_map_affine_pos zero_lt_one hp.1 hp.2, one_mul, ← varRisk_apply]
  have hpre : (fun ω ↦ c + S ω) ⁻¹' Set.Ioi (varRisk P p (fun ω ↦ c + S ω)) =
      S ⁻¹' Set.Ioi (varRisk P p S) := by
    ext ω; rw [hvar]; simp only [Set.mem_preimage, Set.mem_Ioi, add_lt_add_iff_left]
  rw [hsum, mesRisk_apply, ← varRisk_def, hpre, varRisk_def, ← mesRisk_apply,
    show (fun ω ↦ μ j + X j ω) = fun ω ↦ X j ω + μ j from by ext ω; ring,
    mesRisk_def, marginalExpectedShortfall_add_const hXj hpos (μ j), ← mesRisk_def, add_comm]

private lemma ae_snd_Ioo_Pext {ΩY ΩZ : Type*} [MeasurableSpace ΩY] [MeasurableSpace ΩZ]
    {PY : Measure ΩY} [IsProbabilityMeasure PY] {PZ : Measure ΩZ} [IsProbabilityMeasure PZ] :
    ∀ᵐ ω ∂((PY.prod PZ).prod unitUniformMeasure), ω.2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have h : ∀ᵐ y ∂(((PY.prod PZ).prod unitUniformMeasure).map Prod.snd),
      y ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]; exact ae_mem_Ioo_unitUniformMeasure
  exact ae_of_ae_map measurable_snd.aemeasurable h

private lemma mesRisk_congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ}
    {X₁ X₂ S₁ S₂ : Ω → ℝ} (hX : X₁ =ᵐ[P] X₂) (hS : S₁ =ᵐ[P] S₂) :
    mesRisk P p X₁ S₁ = mesRisk P p X₂ S₂ := by
  simp only [mesRisk_def]; exact marginalExpectedShortfall_congr_ae hX hS

private lemma nonempty_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] : Nonempty α := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 : P Set.univ = 1 := measure_univ
  rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
  exact zero_ne_one h1

private lemma monotoneOn_tail_average_le {h g : ℝ → ℝ}
    (hh_mono : MonotoneOn h (Set.Ioo 0 1)) (hg_mono : MonotoneOn g (Set.Ioo 0 1))
    (hg_meas : Measurable g) (hh_int : IntegrableOn h (Set.Ioo 0 1))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hpos : unitUniformMeasure (g ⁻¹' Set.Ioi (varRisk unitUniformMeasure p g)) ≠ 0) :
    (1 - p)⁻¹ * ∫ u in Set.Ioo p 1, h u ≤ marginalExpectedShortfall unitUniformMeasure p h g := by
  set νg := unitUniformMeasure.map g
  have hprob_g : IsProbabilityMeasure νg :=
    (Measure.isProbabilityMeasure_map_iff hg_meas.aemeasurable).mpr inferInstance
  set s := varRisk unitUniformMeasure p g; set q := cdf νg s
  have hs_q : νg.quantile p = s := by
    change (unitUniformMeasure.map g).quantile p = varRisk unitUniformMeasure p g
    rw [varRisk_apply]
  have hmass_g : unitUniformMeasure.real (g ⁻¹' Set.Ioi s) = 1 - q := by
    rw [← map_measureReal_apply hg_meas measurableSet_Ioi]
    exact Measure.measureReal_Ioi_eq_one_sub_cdf νg s
  have hreal_g : 0 < unitUniformMeasure.real (g ⁻¹' Set.Ioi s) :=
    ENNReal.toReal_pos hpos (measure_ne_top unitUniformMeasure _)
  have hq_lt : q < 1 := by linarith
  have hp_le_q : p ≤ q := by change p ≤ cdf νg s; rw [← hs_q]; exact Measure.le_cdf_quantile νg hp.2
  have hq_pos : 0 < q := hp.1.trans_le hp_le_q
  have hae_pre : (g ⁻¹' Set.Ioi s : Set ℝ) =ᵐ[unitUniformMeasure] Set.Ioo q 1 := by
    filter_upwards [ae_mem_Ioo_unitUniformMeasure,
      Set.Countable.ae_notMem (Set.countable_singleton q) unitUniformMeasure] with u hu huq
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Ioo]
    refine ⟨fun hsu ↦ ⟨?_, hu.2⟩, fun ⟨hqu, _⟩ ↦ ?_⟩
    · by_contra! huq_le
      have hle : unitUniformMeasure.real (Set.Ioo u 1) ≤
          unitUniformMeasure.real (g ⁻¹' Set.Ioi s) :=
        measureReal_mono fun v hv ↦ hsu.trans_le (hg_mono hu ⟨hu.1.trans hv.1, hv.2⟩ hv.1.le)
      rw [hmass_g, unitUniform_real_Ioo hu.1.le hu.2.le le_rfl] at hle
      linarith [lt_of_le_of_ne huq_le huq]
    · by_contra! hgu_le
      have hle : unitUniformMeasure.real (Set.Ioo 0 u) ≤
          unitUniformMeasure.real (g ⁻¹' Set.Iic s) :=
        measureReal_mono fun v hv ↦ (hg_mono ⟨hv.1, hv.2.trans hu.2⟩ hu hv.2.le).trans hgu_le
      rw [← map_measureReal_apply hg_meas measurableSet_Iic, ← cdf_eq_real,
        unitUniform_real_Ioo le_rfl hu.1.le hu.2.le, sub_zero] at hle
      exact hqu.not_ge hle
  rw [marginalExpectedShortfall_apply, show rvValueAtRisk unitUniformMeasure p g = s from rfl,
    integral_cond_eq_inv_mul_setIntegral, measureReal_congr hae_pre,
    unitUniform_real_Ioo hq_pos.le hq_lt.le le_rfl, Measure.restrict_congr_set hae_pre,
    unitUniformMeasure_eq_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo hq_pos.le le_rfl)]
  rcases eq_or_lt_of_le hp_le_q with hpq | hpq
  · rw [← hpq]
  have hq_mem : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq_pos, hq_lt⟩
  have h_int_pq : IntegrableOn h (Set.Ioo p q) :=
    hh_int.mono_set (Set.Ioo_subset_Ioo hp.1.le hq_lt.le)
  have h1 : ∫ u in Set.Ioo p q, h u ≤ (q - p) * h q := by
    have hle := setIntegral_mono_on h_int_pq (integrableOn_const (by simp)) measurableSet_Ioo
      fun u hu ↦ hh_mono ⟨hp.1.trans hu.1, hu.2.trans hq_lt⟩ hq_mem hu.2.le
    rwa [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hpq.le), smul_eq_mul] at hle
  have h2 : (1 - q) * h q ≤ ∫ u in Set.Ioo q 1, h u := by
    have hle := setIntegral_mono_on (integrableOn_const (by simp))
      (hh_int.mono_set (Set.Ioo_subset_Ioo hq_pos.le le_rfl)) measurableSet_Ioo
      fun u hu ↦ hh_mono hq_mem ⟨hq_pos.trans hu.1, hu.2⟩ hu.1.le
    rwa [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hq_lt.le), smul_eq_mul] at hle
  have hsplit : ∫ u in Set.Ioo p 1, h u = (∫ u in Set.Ioo p q, h u) + ∫ u in Set.Ioo q 1, h u := by
    have h_ae : (Set.Ioo p q : Set ℝ) =ᵐ[MeasureTheory.volume] Set.Ioc p q := Ioo_ae_eq_Ioc
    have h_ioc : IntegrableOn h (Set.Ioc p q) := by
      rw [IntegrableOn, ← Measure.restrict_congr_set h_ae]; exact h_int_pq
    rw [← Set.Ioc_union_Ioo_eq_Ioo hpq.le hq_lt, setIntegral_union
      (Set.disjoint_left.mpr fun _ (a : _ ∈ Set.Ioc p q) (b : _ ∈ Set.Ioo q 1) ↦ a.2.not_gt b.1)
      measurableSet_Ioo h_ioc (hh_int.mono_set (Set.Ioo_subset_Ioo hq_pos.le le_rfl)),
      integral_Ioc_eq_integral_Ioo]
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2; have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hcomb : (1 - q) * ∫ u in Set.Ioo p 1, h u ≤ (1 - p) * ∫ u in Set.Ioo q 1, h u := by
    nlinarith [mul_le_mul_of_nonneg_left h1 h1q_pos.le,
      mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hpq.le)]
  rw [inv_mul_le_iff₀ h1p_pos]
  have hdiv := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr h1q_pos.le)
  rwa [inv_mul_cancel_left₀ h1q_pos.ne', ← mul_assoc, mul_comm (1 - q)⁻¹ (1 - p), mul_assoc] at hdiv

private lemma factor_deterministic_comonotone_le {ΩY ΩZ : Type*} [MeasurableSpace ΩY]
    [MeasurableSpace ΩZ] {PY : Measure ΩY} [IsProbabilityMeasure PY]
    {PZ : Measure ΩZ} [IsProbabilityMeasure PZ] {d : ℕ}
    (f : Fin d → ΩY → ΩZ → ℝ) (hf : ∀ i, Measurable (Function.uncurry (f i)))
    (y₀ : ΩY) (hy_eq : ∀ y : ΩY, ∀ i z, f i y z = f i y₀ z)
    (j : Fin d) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hint : Integrable (fun ω : (ΩY × ΩZ) × ℝ ↦ f j ω.1.1 ω.1.2)
      ((PY.prod PZ).prod unitUniformMeasure))
    (hcdf : cdf (((PY.prod PZ).prod unitUniformMeasure).map
        (aggRisk fun i (ω : (ΩY × ΩZ) × ℝ) ↦ f i ω.1.1 ω.1.2))
      (varRisk ((PY.prod PZ).prod unitUniformMeasure) p
        (aggRisk fun i (ω : (ΩY × ΩZ) × ℝ) ↦ f i ω.1.1 ω.1.2)) = p)
    {h g : ℝ → ℝ} (hh_mono : MonotoneOn h (Set.Ioo 0 1)) (hg_mono : MonotoneOn g (Set.Ioo 0 1))
    (hh_meas : Measurable h) (hg_meas : Measurable g)
    (hh_ae : (fun ω : (ΩY × ΩZ) × ℝ ↦ (PZ.map (f j ω.1.1)).quantile ω.2) =ᵐ[
      (PY.prod PZ).prod unitUniformMeasure] fun ω ↦ h ω.2)
    (hpos_g : ((PY.prod PZ).prod unitUniformMeasure)
      ((fun ω : (ΩY × ΩZ) × ℝ ↦ g ω.2) ⁻¹' Set.Ioi
        (varRisk ((PY.prod PZ).prod unitUniformMeasure) p (fun ω ↦ g ω.2))) ≠ 0) :
    let Pext := (PY.prod PZ).prod unitUniformMeasure
    let Xext : Fin d → (ΩY × ΩZ) × ℝ → ℝ := fun i ω ↦ f i ω.1.1 ω.1.2
    let Sext := aggRisk Xext
    mesRisk Pext p (Xext j) Sext ≤ mesRisk Pext p (fun ω ↦ h ω.2) (fun ω ↦ g ω.2) := by
  intro Pext Xext Sext
  have hXext_meas : ∀ i, Measurable (Xext i) := fun i ↦ (hf i).comp measurable_fst
  have hSext_meas : Measurable Sext := measurable_aggRisk hXext_meas
  have hprobS : IsProbabilityMeasure (Pext.map Sext) :=
    (Measure.isProbabilityMeasure_map_iff hSext_meas.aemeasurable).mpr inferInstance
  have hprob_Xj : IsProbabilityMeasure (Pext.map (Xext j)) :=
    (Measure.isProbabilityMeasure_map_iff (hXext_meas j).aemeasurable).mpr inferInstance
  have hS_real : 0 < Pext.real (Sext ⁻¹' Set.Ioi (varRisk Pext p Sext)) := by
    rw [← map_measureReal_apply hSext_meas measurableSet_Ioi,
      Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf]; exact sub_pos.mpr hp.2
  have hpos : Pext (Sext ⁻¹' Set.Ioi (varRisk Pext p Sext)) ≠ 0 := fun h0 ↦ by
    have : Pext.real (Sext ⁻¹' Set.Ioi (varRisk Pext p Sext)) = 0 := by
      rw [measureReal_def, h0]; simp
    linarith
  have hchain : mesRisk Pext p (Xext j) Sext ≤
      mesRisk Pext p (condComonotoneCoord PZ f j) (condComonotoneAgg PZ f) :=
    (upper_bound_rearrangement_chain PY PZ f hf j hint hpos).2.2.1
  have hU_law : HasLaw (Prod.snd : (ΩY × ΩZ) × ℝ → ℝ) unitUniformMeasure Pext :=
    ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hZ_meas : Measurable (fun ω : (ΩY × ΩZ) × ℝ ↦ ω.1.2) := measurable_snd.comp measurable_fst
  have hZ_law : Pext.map (fun ω : (ΩY × ΩZ) × ℝ ↦ ω.1.2) = PZ := by
    rw [show (fun ω : (ΩY × ΩZ) × ℝ ↦ ω.1.2) = Prod.snd ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_snd measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  have hSext_map : Pext.map Sext = PZ.map (condAgg f y₀) := by
    have hS0 : Measurable (condAgg f y₀) := Finset.measurable_sum Finset.univ fun i _ ↦
      (hf i).comp (measurable_const.prodMk measurable_id)
    rw [show Sext = condAgg f y₀ ∘ (fun ω : (ΩY × ΩZ) × ℝ ↦ ω.1.2) from by
        ext ω; simp [Sext, Xext, aggRisk_apply, condAgg_apply, hy_eq ω.1.1],
      ← Measure.map_map hS0 hZ_meas, hZ_law]
  have hSc_eq : condComonotoneAgg PZ f = (Pext.map Sext).quantile ∘ Prod.snd := by
    ext ω; have hca : condAgg f ω.1.1 = condAgg f y₀ := by ext z; simp [condAgg_apply, hy_eq ω.1.1]
    rw [condComonotoneAgg_apply, hca, ← hSext_map]; rfl
  have hXj_c_eq : condComonotoneCoord PZ f j =ᵐ[Pext] fun ω ↦ h ω.2 := by
    filter_upwards [hh_ae] with ω hω; simpa [condComonotoneCoord_apply] using hω
  have hXj_int : Integrable (fun ω : (ΩY × ΩZ) × ℝ ↦ h ω.2) Pext := by
    have hXext_map : Pext.map (Xext j) = PZ.map (f j y₀) := by
      have hf0 : Measurable (f j y₀) := (hf j).comp (measurable_const.prodMk measurable_id)
      rw [show Xext j = f j y₀ ∘ (fun ω : (ΩY × ΩZ) × ℝ ↦ ω.1.2) from by
          ext ω; simp [Xext, hy_eq ω.1.1],
        ← Measure.map_map hf0 hZ_meas, hZ_law]
    have hq_eq' : condComonotoneCoord PZ f j = (Pext.map (Xext j)).quantile ∘ Prod.snd := by
      ext ω; have hf_eq : f j ω.1.1 = f j y₀ := by ext z; exact hy_eq ω.1.1 j z
      rw [condComonotoneCoord_apply, hf_eq, ← hXext_map]; rfl
    have hmeas : Measurable (condComonotoneCoord PZ f j) := by
      rw [hq_eq']; exact (Measure.measurable_quantile _).comp measurable_snd
    have hmap_c : Pext.map (condComonotoneCoord PZ f j) = Pext.map (Xext j) := by
      rw [hq_eq', ← Measure.map_map (Measure.measurable_quantile _) measurable_snd, hU_law.map_eq,
        map_unitUniform_quantile]
    exact (integrable_of_map_eq hint hmeas hmap_c).congr hXj_c_eq
  have hh_int : IntegrableOn h (Set.Ioo 0 1) := by
    rw [IntegrableOn, ← unitUniformMeasure_eq_Ioo, ← hU_law.map_eq]
    exact (integrable_map_measure hh_meas.aestronglyMeasurable
      measurable_snd.aemeasurable).mpr hXj_int
  have hmes_snd : ∀ {G : ℝ → ℝ}, Measurable G →
      mesRisk Pext p (fun ω : (ΩY × ΩZ) × ℝ ↦ h ω.2) (fun ω ↦ G ω.2) =
        marginalExpectedShortfall unitUniformMeasure p h G := fun {G} hG ↦ by
    have hvar_G : rvValueAtRisk Pext p (fun ω : (ΩY × ΩZ) × ℝ ↦ G ω.2) =
        rvValueAtRisk unitUniformMeasure p G := by
      rw [rvValueAtRisk_apply, valueAtRisk_apply,
        show (fun ω : (ΩY × ΩZ) × ℝ ↦ G ω.2) = G ∘ Prod.snd from rfl,
        ← Measure.map_map hG measurable_snd, hU_law.map_eq, ← valueAtRisk_apply,
        ← rvValueAtRisk_apply]
    have hl := hU_law.cond (s := G ⁻¹' Set.Ioi (rvValueAtRisk unitUniformMeasure p G))
      (hG measurableSet_Ioi)
    rw [mesRisk_apply, marginalExpectedShortfall_apply, hvar_G, ← hl.map_eq,
      integral_map hl.aemeasurable hh_meas.aestronglyMeasurable]
    rfl
  have hmes_Sc : mesRisk Pext p (fun ω ↦ h ω.2) (condComonotoneAgg PZ f) =
      (1 - p)⁻¹ * ∫ u in Set.Ioo p 1, h u := by
    rw [show condComonotoneAgg PZ f = fun ω : (ΩY × ΩZ) × ℝ ↦ (Pext.map Sext).quantile ω.2 from
      hSc_eq, hmes_snd (Measure.measurable_quantile _), marginalExpectedShortfall_apply]
    have hpre_ae : ((Pext.map Sext).quantile ⁻¹' Set.Ioi (rvValueAtRisk unitUniformMeasure p
        (Pext.map Sext).quantile) : Set ℝ) =ᵐ[unitUniformMeasure] Set.Ioo p 1 := by
      have h1 := preimage_quantile_Ioi_ae_eq_Ioo (Pext.map Sext) p
      have hcdf' : cdf (Pext.map Sext) ((Pext.map Sext).quantile p) = p := by
        simpa only [varRisk_apply] using hcdf
      rw [show (fun u : ℝ ↦ (Pext.map Sext).quantile u) = (Pext.map Sext).quantile from rfl,
        hcdf'] at h1
      rwa [show rvValueAtRisk unitUniformMeasure p (Pext.map Sext).quantile =
        (Pext.map Sext).quantile p from by
          rw [rvValueAtRisk_apply, valueAtRisk_apply, map_unitUniform_quantile]]
    rw [integral_cond_eq_inv_mul_setIntegral, measureReal_congr hpre_ae,
      unitUniform_real_Ioo hp.1.le hp.2.le le_rfl, Measure.restrict_congr_set hpre_ae,
      unitUniformMeasure_eq_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo hp.1.le le_rfl)]
  have hpos_g_u : unitUniformMeasure (g ⁻¹' Set.Ioi (varRisk unitUniformMeasure p g)) ≠ 0 := by
    have hvar_g : varRisk Pext p (fun ω : (ΩY × ΩZ) × ℝ ↦ g ω.2) =
        varRisk unitUniformMeasure p g := by
      rw [varRisk_apply, show (fun ω : (ΩY × ΩZ) × ℝ ↦ g ω.2) = g ∘ Prod.snd from rfl,
        ← Measure.map_map hg_meas measurable_snd, hU_law.map_eq, ← varRisk_apply]
    rwa [hvar_g, show (fun ω : (ΩY × ΩZ) × ℝ ↦ g ω.2) ⁻¹' Set.Ioi (varRisk unitUniformMeasure p g) =
      Prod.snd ⁻¹' (g ⁻¹' Set.Ioi (varRisk unitUniformMeasure p g)) from rfl,
      ← Measure.map_apply measurable_snd (hg_meas measurableSet_Ioi), hU_law.map_eq] at hpos_g
  rw [mesRisk_congr_ae hXj_c_eq EventuallyEq.rfl, hmes_Sc] at hchain; rw [hmes_snd hg_meas]
  exact hchain.trans (monotoneOn_tail_average_le hh_mono hg_mono hg_meas hh_int hp hpos_g_u)

private lemma strictMonoOn_sum_quantile {d : ℕ} (hd : 0 < d) (c : Fin d → ℝ)
    (hc : ∀ i, 0 < c i) (ν : Fin d → Measure ℝ) (hprob : ∀ i, IsProbabilityMeasure (ν i))
    (hno : ∀ i, NullSingletonClass (ν i)) (c₀ : ℝ) :
    StrictMonoOn (fun u : ℝ ↦ c₀ + ∑ i : Fin d, c i * (ν i).quantile u) (Set.Ioo 0 1) := by
  intro _ hu _ hv huv
  refine add_lt_add_of_le_of_lt le_rfl
    (Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨(⟨0, hd⟩ : Fin d), Finset.mem_univ _, ?_⟩)
  · exact mul_le_mul_of_nonneg_left (Measure.monotoneOn_quantile (ν i) hu hv huv.le) (hc i).le
  · exact mul_lt_mul_of_pos_left
      (Measure.strictMonoOn_quantile_of_noAtoms (ν ⟨0, hd⟩) hu hv huv) (hc ⟨0, hd⟩)

private lemma tail_pos_of_strictMonoOn {ΩY ΩZ : Type*} [MeasurableSpace ΩY] [MeasurableSpace ΩZ]
    {PY : Measure ΩY} [IsProbabilityMeasure PY] {PZ : Measure ΩZ} [IsProbabilityMeasure PZ]
    {g : ℝ → ℝ} (hg_strict : StrictMonoOn g (Set.Ioo 0 1)) (hg_meas : Measurable g)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ((PY.prod PZ).prod unitUniformMeasure)
      ((fun ω : (ΩY × ΩZ) × ℝ ↦ g ω.2) ⁻¹' Set.Ioi
        (varRisk ((PY.prod PZ).prod unitUniformMeasure) p (fun ω ↦ g ω.2))) ≠ 0 := by
  set Pext := (PY.prod PZ).prod unitUniformMeasure
  have hg_snd : Measurable (fun ω : (ΩY × ΩZ) × ℝ ↦ g ω.2) := hg_meas.comp measurable_snd
  have hmap : Pext.map (fun ω : (ΩY × ΩZ) × ℝ ↦ g ω.2) = unitUniformMeasure.map g := by
    rw [show (fun ω : (ΩY × ΩZ) × ℝ ↦ g ω.2) = g ∘ Prod.snd from rfl,
      ← Measure.map_map hg_meas measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  have hprob_g : IsProbabilityMeasure (unitUniformMeasure.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg_meas.aemeasurable).mpr inferInstance
  have hno_g : NullSingletonClass (unitUniformMeasure.map g) := ⟨fun x ↦ by
    rw [Measure.map_apply hg_meas (measurableSet_singleton x)]
    have hae : (g ⁻¹' {x} : Set ℝ) =ᵐ[unitUniformMeasure] (g ⁻¹' {x} ∩ Set.Ioo 0 1 : Set ℝ) := by
      filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu; simp [hu]
    rw [measure_congr hae]
    exact Set.Subsingleton.measure_zero (fun _ (hu : _ ∈ g ⁻¹' {x} ∩ Set.Ioo 0 1)
      _ (hv : _ ∈ g ⁻¹' {x} ∩ Set.Ioo 0 1) ↦ hg_strict.injOn hu.2 hv.2 (by simp_all)) _⟩
  set s := varRisk Pext p (fun ω : (ΩY × ΩZ) × ℝ ↦ g ω.2)
  have hcdf : cdf (unitUniformMeasure.map g) s = p := by
    rw [show s = (unitUniformMeasure.map g).quantile p from by
      change varRisk Pext p (fun ω : (ΩY × ΩZ) × ℝ ↦ g ω.2) = _; rw [varRisk_apply, hmap]]
    exact Measure.cdf_quantile_of_noAtoms (unitUniformMeasure.map g) hp.1 hp.2
  have hpos_r : 0 < Pext.real ((fun ω : (ΩY × ΩZ) × ℝ ↦ g ω.2) ⁻¹' Set.Ioi s) := by
    rw [← map_measureReal_apply hg_snd measurableSet_Ioi, hmap,
      Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf]; exact sub_pos.mpr hp.2
  intro h0
  have h0r : Pext.real ((fun ω : (ΩY × ΩZ) × ℝ ↦ g ω.2) ⁻¹' Set.Ioi s) = 0 := by
    rw [measureReal_def, h0]; simp
  linarith

private lemma integrable_comp_Z {ΩY ΩZ : Type*} [MeasurableSpace ΩY] [MeasurableSpace ΩZ]
    {PY : Measure ΩY} [IsProbabilityMeasure PY] {PZ : Measure ΩZ} [IsProbabilityMeasure PZ]
    {g : ΩZ → ℝ} (hg : Integrable g PZ) :
    Integrable (fun ω : (ΩY × ΩZ) × ℝ ↦ g ω.1.2) ((PY.prod PZ).prod unitUniformMeasure) := by
  have hZ : ((PY.prod PZ).prod unitUniformMeasure).map (Prod.snd ∘ Prod.fst) = PZ := by
    rw [← Measure.map_map measurable_snd measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  exact (integrable_map_measure (by rw [hZ]; exact hg.aestronglyMeasurable)
    (measurable_snd.comp measurable_fst).aemeasurable).mp (by rw [hZ]; exact hg)

private lemma monotoneOn_linear_quantile (ν : Measure ℝ) {c : ℝ} (hc : 0 ≤ c) (c₀ : ℝ) :
    MonotoneOn (fun u : ℝ ↦ c₀ + c * ν.quantile u) (Set.Ioo 0 1) := fun _ hu _ hv huv ↦
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (Measure.monotoneOn_quantile ν hu hv huv) hc)

private lemma monotoneOn_linear_sum_quantile {d : ℕ} (c : Fin d → ℝ) (hc : ∀ i, 0 ≤ c i)
    (ν : Fin d → Measure ℝ) (c₀ : ℝ) :
    MonotoneOn (fun u : ℝ ↦ c₀ + ∑ i : Fin d, c i * (ν i).quantile u) (Set.Ioo 0 1) :=
  fun _ hu _ hv huv ↦ add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (Measure.monotoneOn_quantile (ν i) hu hv huv) (hc i))

end FactorModelBounds

/-! ### 3. Additive Background Risk Model (ABRM) -/

section ABRM

/-- **Additive Background Risk Model ($\mathrm{ABRM}$)**: $X_i = b_i Y + \sigma_i Z_i$. -/
def abrmRisk {ΩY ΩZ : Type*} {d : ℕ} (b σ : Fin d → ℝ) (Y : ΩY → ℝ) (Z : Fin d → ΩZ → ℝ)
    (i : Fin d) (y : ΩY) (z : ΩZ) : ℝ := b i * Y y + σ i * Z i z

lemma abrmRisk_def {ΩY ΩZ : Type*} {d : ℕ} (b σ : Fin d → ℝ) (Y : ΩY → ℝ) (Z : Fin d → ΩZ → ℝ)
    (i : Fin d) (y : ΩY) (z : ΩZ) : abrmRisk b σ Y Z i y z = b i * Y y + σ i * Z i z := rfl

@[simp, grind =]
lemma abrmRisk_apply {ΩY ΩZ : Type*} {d : ℕ} (b σ : Fin d → ℝ) (Y : ΩY → ℝ)
    (Z : Fin d → ΩZ → ℝ) (i : Fin d) (y : ΩY) (z : ΩZ) :
    abrmRisk b σ Y Z i y z = b i * Y y + σ i * Z i z := rfl

/-- Quantile scaling identity for $\mathrm{ABRM}$: for $\sigma_i > 0$ and $u \in (0, 1)$,
`F_{X_i | y}⁻¹(u) = b_i Y(y) + σ_i G_i⁻¹(u)`. -/
theorem quantile_abrmRisk {ΩY ΩZ : Type*} [MeasurableSpace ΩZ]
    {PZ : Measure ΩZ} [IsProbabilityMeasure PZ] {d : ℕ} (b σ : Fin d → ℝ) (Y : ΩY → ℝ)
    (Z : Fin d → ΩZ → ℝ) (i : Fin d) (y : ΩY) (hZ : Measurable (Z i)) (hσ : 0 < σ i)
    {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    (PZ.map (abrmRisk b σ Y Z i y)).quantile u =
      b i * Y y + σ i * (PZ.map (Z i)).quantile u := by
  have _ : IsProbabilityMeasure (PZ.map (Z i)) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  rw [show abrmRisk b σ Y Z i y = (fun z : ℝ ↦ b i * Y y + σ i * z) ∘ Z i from rfl,
    ← Measure.map_map (by fun_prop) hZ]
  exact Measure.quantile_map_of_monotone
    (fun _ _ h ↦ add_le_add le_rfl (mul_le_mul_of_nonneg_left h hσ.le)) (by fun_prop) hu.1 hu.2

/-- Conditional antimonotone aggregate identity for $\mathrm{ABRM}$: for $u \in (0, 1)$,
`S_Y^a(u) = Y ∑ b_i + G⁻¹(1 - u)` where `G` is the law of `∑ σ_i Z_i`. -/
theorem condAntimonotoneAgg_abrmRisk {ΩY ΩZ : Type*} [MeasurableSpace ΩZ]
    {PZ : Measure ΩZ} [IsProbabilityMeasure PZ] {d : ℕ} (b σ : Fin d → ℝ) (Y : ΩY → ℝ)
    (Z : Fin d → ΩZ → ℝ) (hZ : ∀ i, Measurable (Z i))
    {ω : (ΩY × ΩZ) × ℝ} (hω : ω.2 ∈ Set.Ioo 0 1) :
    condAntimonotoneAgg PZ (abrmRisk b σ Y Z) ω =
      Y ω.1.1 * (∑ i : Fin d, b i) +
        (PZ.map (fun z ↦ ∑ i : Fin d, σ i * Z i z)).quantile (1 - ω.2) := by
  let S0 : ΩZ → ℝ := fun z ↦ ∑ i : Fin d, σ i * Z i z
  have hS0 : Measurable S0 :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (hZ i)
  have _ : IsProbabilityMeasure (PZ.map S0) :=
    (Measure.isProbabilityMeasure_map_iff hS0.aemeasurable).mpr inferInstance
  have hcomp : condAgg (abrmRisk b σ Y Z) ω.1.1 =
      (fun s : ℝ ↦ Y ω.1.1 * (∑ i : Fin d, b i) + s) ∘ S0 := by
    ext z
    simp [condAgg_apply, abrmRisk_apply, Finset.sum_add_distrib, Finset.mul_sum, mul_comm, S0]
  rw [condAntimonotoneAgg_apply, hcomp, ← Measure.map_map (by fun_prop) hS0]
  exact Measure.quantile_map_of_monotone (fun _ _ h ↦ add_le_add le_rfl h) (by fun_prop)
    (sub_pos.mpr hω.2) (sub_lt_self 1 hω.1)

/-- **Lower and upper rearrangement bounds for $\mathrm{ABRM}$**
(`\label{risk bounds for ABRM}`). -/
theorem abrm_mes_bounds {ΩY ΩZ : Type*} [MeasurableSpace ΩY] [MeasurableSpace ΩZ]
    {PY : Measure ΩY} [IsProbabilityMeasure PY] {PZ : Measure ΩZ} [IsProbabilityMeasure PZ]
    {d : ℕ} (b σ : Fin d → ℝ) (Y : ΩY → ℝ) (Z : Fin d → ΩZ → ℝ) (hY : Measurable Y)
    (hZ : ∀ i, Measurable (Z i)) (hσ : ∀ i, 0 < σ i) (j : Fin d) {p : ℝ}
    (hint : Integrable (fun ω : (ΩY × ΩZ) × ℝ ↦ abrmRisk b σ Y Z j ω.1.1 ω.1.2)
      ((PY.prod PZ).prod unitUniformMeasure))
    (hpos : ((PY.prod PZ).prod unitUniformMeasure)
      ((aggRisk fun i (ω : (ΩY × ΩZ) × ℝ) ↦ abrmRisk b σ Y Z i ω.1.1 ω.1.2) ⁻¹'
        Set.Ioi (varRisk ((PY.prod PZ).prod unitUniformMeasure) p
          (aggRisk fun i (ω : (ΩY × ΩZ) × ℝ) ↦ abrmRisk b σ Y Z i ω.1.1 ω.1.2))) ≠ 0) :
    let Pext := (PY.prod PZ).prod unitUniformMeasure
    let Xext : Fin d → (ΩY × ΩZ) × ℝ → ℝ := fun i ω ↦ abrmRisk b σ Y Z i ω.1.1 ω.1.2
    let Sext := aggRisk Xext; let Uext : (ΩY × ΩZ) × ℝ → ℝ := Prod.snd
    mesRisk Pext p (fun ω ↦ b j * Y ω.1.1 + σ j * (PZ.map (Z j)).quantile (Uext ω))
        (fun ω ↦ Y ω.1.1 * (∑ i : Fin d, b i) +
          (PZ.map (fun z ↦ ∑ i : Fin d, σ i * Z i z)).quantile (1 - Uext ω)) ≤
      mesRisk Pext p (Xext j) Sext ∧
    mesRisk Pext p (Xext j) Sext ≤
      mesRisk Pext p (fun ω ↦ b j * Y ω.1.1 + σ j * (PZ.map (Z j)).quantile (Uext ω))
        (condComonotoneAgg PZ (abrmRisk b σ Y Z)) := by
  intro Pext Xext Sext Uext
  have hf : ∀ i, Measurable (Function.uncurry (abrmRisk b σ Y Z i)) := fun i ↦
    (measurable_const.mul (hY.comp measurable_fst)).add
      (measurable_const.mul ((hZ i).comp measurable_snd))
  have hae : condComonotoneCoord PZ (abrmRisk b σ Y Z) j =ᵐ[Pext]
      fun ω ↦ b j * Y ω.1.1 + σ j * (PZ.map (Z j)).quantile (Uext ω) := by
    filter_upwards [ae_snd_Ioo_Pext] with ω hω
    exact quantile_abrmRisk b σ Y Z j ω.1.1 (hZ j) (hσ j) hω
  have hae_agg : condAntimonotoneAgg PZ (abrmRisk b σ Y Z) =ᵐ[Pext]
      fun ω ↦ Y ω.1.1 * (∑ i : Fin d, b i) +
        (PZ.map (fun z ↦ ∑ i : Fin d, σ i * Z i z)).quantile (1 - Uext ω) := by
    filter_upwards [ae_snd_Ioo_Pext] with ω hω
    exact condAntimonotoneAgg_abrmRisk b σ Y Z hZ hω
  have hchain := upper_bound_rearrangement_chain PY PZ (abrmRisk b σ Y Z) hf j hint hpos
  dsimp only at hchain
  have hlow_eq : mesRisk Pext p (condComonotoneCoord PZ (abrmRisk b σ Y Z) j)
      (condAntimonotoneAgg PZ (abrmRisk b σ Y Z)) =
      mesRisk Pext p (fun ω ↦ b j * Y ω.1.1 + σ j * (PZ.map (Z j)).quantile (Uext ω))
        (fun ω ↦ Y ω.1.1 * (∑ i : Fin d, b i) +
          (PZ.map (fun z ↦ ∑ i : Fin d, σ i * Z i z)).quantile (1 - Uext ω)) :=
    mesRisk_congr_ae hae hae_agg
  have hup_eq : mesRisk Pext p (condComonotoneCoord PZ (abrmRisk b σ Y Z) j)
      (condComonotoneAgg PZ (abrmRisk b σ Y Z)) =
      mesRisk Pext p (fun ω ↦ b j * Y ω.1.1 + σ j * (PZ.map (Z j)).quantile (Uext ω))
        (condComonotoneAgg PZ (abrmRisk b σ Y Z)) :=
    mesRisk_congr_ae hae EventuallyEq.rfl
  exact ⟨hlow_eq.symm.trans_le hchain.2.1, hchain.2.2.1.trans_eq hup_eq⟩

/-- **Deterministic-factor comonotonic sum upper bound for $\mathrm{ABRM}$**: when $Y = y_0$ is
deterministic, $F_S(\mathrm{VaR}_p(S)) = p$, and the comonotonic sum has positive upper-tail
probability, $\mathrm{MES}_p(X_j, S) \le \mathrm{MES}_p(b_j Y + \sigma_j G_j^{-1}(U),
Y \sum_i b_i + \sum_i \sigma_i G_i^{-1}(U))$. -/
theorem abrm_mes_upper_of_deterministic {ΩY ΩZ : Type*} [MeasurableSpace ΩY] [MeasurableSpace ΩZ]
    {PY : Measure ΩY} [IsProbabilityMeasure PY] {PZ : Measure ΩZ} [IsProbabilityMeasure PZ]
    {d : ℕ} (b σ : Fin d → ℝ) (y₀ : ℝ) (Y : ΩY → ℝ) (hY_det : Y = fun _ ↦ y₀)
    (Z : Fin d → ΩZ → ℝ) (hZ : ∀ i, Measurable (Z i)) (hZ_int : ∀ i, Integrable (Z i) PZ)
    (hσ : ∀ i, 0 < σ i) (j : Fin d) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hcdf : cdf (((PY.prod PZ).prod unitUniformMeasure).map
        (aggRisk fun i (ω : (ΩY × ΩZ) × ℝ) ↦ abrmRisk b σ Y Z i ω.1.1 ω.1.2))
      (varRisk ((PY.prod PZ).prod unitUniformMeasure) p
        (aggRisk fun i (ω : (ΩY × ΩZ) × ℝ) ↦ abrmRisk b σ Y Z i ω.1.1 ω.1.2)) = p)
    (hpos_com : ((PY.prod PZ).prod unitUniformMeasure)
      ((fun ω : (ΩY × ΩZ) × ℝ ↦
          Y ω.1.1 * (∑ i : Fin d, b i) + ∑ i : Fin d, σ i * (PZ.map (Z i)).quantile ω.2) ⁻¹'
        Set.Ioi (varRisk ((PY.prod PZ).prod unitUniformMeasure) p (fun ω : (ΩY × ΩZ) × ℝ ↦
          Y ω.1.1 * (∑ i : Fin d, b i) + ∑ i : Fin d, σ i * (PZ.map (Z i)).quantile ω.2))) ≠ 0) :
    let Pext := (PY.prod PZ).prod unitUniformMeasure
    let Xext : Fin d → (ΩY × ΩZ) × ℝ → ℝ := fun i ω ↦ abrmRisk b σ Y Z i ω.1.1 ω.1.2
    let Sext := aggRisk Xext; let Uext : (ΩY × ΩZ) × ℝ → ℝ := Prod.snd
    mesRisk Pext p (Xext j) Sext ≤
      mesRisk Pext p (fun ω ↦ b j * Y ω.1.1 + σ j * (PZ.map (Z j)).quantile (Uext ω))
        (fun ω ↦ Y ω.1.1 * (∑ i : Fin d, b i) +
          ∑ i : Fin d, σ i * (PZ.map (Z i)).quantile (Uext ω)) := by
  subst hY_det; intro Pext Xext Sext Uext
  obtain ⟨y_ref⟩ := nonempty_of_isProbabilityMeasure PY
  have hf : ∀ i, Measurable (Function.uncurry (abrmRisk (ΩY := ΩY) b σ (fun _ ↦ y₀) Z i)) :=
    fun i ↦ measurable_const.add (measurable_const.mul ((hZ i).comp measurable_snd))
  have hint : Integrable (Xext j) Pext :=
    (integrable_const (b j * y₀)).add ((integrable_comp_Z (hZ_int j)).const_mul (σ j))
  have hh_meas : Measurable (fun u : ℝ ↦ b j * y₀ + σ j * (PZ.map (Z j)).quantile u) :=
    measurable_const.add (measurable_const.mul (Measure.measurable_quantile _))
  have hg_meas : Measurable (fun u : ℝ ↦
      y₀ * (∑ i : Fin d, b i) + ∑ i : Fin d, σ i * (PZ.map (Z i)).quantile u) :=
    measurable_const.add (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul (Measure.measurable_quantile _))
  have hh_ae : (fun ω : (ΩY × ΩZ) × ℝ ↦
      (PZ.map (abrmRisk b σ (fun _ ↦ y₀) Z j ω.1.1)).quantile ω.2) =ᵐ[Pext]
      fun ω ↦ b j * y₀ + σ j * (PZ.map (Z j)).quantile ω.2 := by
    filter_upwards [ae_snd_Ioo_Pext] with ω hω
    exact quantile_abrmRisk b σ (fun _ ↦ y₀) Z j ω.1.1 (hZ j) (hσ j) hω
  exact factor_deterministic_comonotone_le (abrmRisk b σ (fun _ ↦ y₀) Z) hf y_ref
    (fun _ _ _ ↦ rfl) j hp hint hcdf (monotoneOn_linear_quantile _ (hσ j).le _)
    (monotoneOn_linear_sum_quantile σ (fun i ↦ (hσ i).le) _ _) hh_meas hg_meas hh_ae hpos_com

/-- Deterministic-factor $\mathrm{ABRM}$ upper bound for atomless idiosyncratic marginals. -/
theorem abrm_mes_upper_of_deterministic_of_noAtoms {ΩY ΩZ : Type*} [MeasurableSpace ΩY]
    [MeasurableSpace ΩZ] {PY : Measure ΩY} [IsProbabilityMeasure PY]
    {PZ : Measure ΩZ} [IsProbabilityMeasure PZ] {d : ℕ} (hd : 0 < d) (b σ : Fin d → ℝ)
    (y₀ : ℝ) (Y : ΩY → ℝ) (hY_det : Y = fun _ ↦ y₀) (Z : Fin d → ΩZ → ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hZ_int : ∀ i, Integrable (Z i) PZ)
    (hno : ∀ i, NullSingletonClass (PZ.map (Z i))) (hσ : ∀ i, 0 < σ i) (j : Fin d)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hcdf : cdf (((PY.prod PZ).prod unitUniformMeasure).map
        (aggRisk fun i (ω : (ΩY × ΩZ) × ℝ) ↦ abrmRisk b σ Y Z i ω.1.1 ω.1.2))
      (varRisk ((PY.prod PZ).prod unitUniformMeasure) p
        (aggRisk fun i (ω : (ΩY × ΩZ) × ℝ) ↦ abrmRisk b σ Y Z i ω.1.1 ω.1.2)) = p) :
    let Pext := (PY.prod PZ).prod unitUniformMeasure
    let Xext : Fin d → (ΩY × ΩZ) × ℝ → ℝ := fun i ω ↦ abrmRisk b σ Y Z i ω.1.1 ω.1.2
    let Sext := aggRisk Xext; let Uext : (ΩY × ΩZ) × ℝ → ℝ := Prod.snd
    mesRisk Pext p (Xext j) Sext ≤
      mesRisk Pext p (fun ω ↦ b j * Y ω.1.1 + σ j * (PZ.map (Z j)).quantile (Uext ω))
        (fun ω ↦ Y ω.1.1 * (∑ i : Fin d, b i) +
          ∑ i : Fin d, σ i * (PZ.map (Z i)).quantile (Uext ω)) := by
  subst hY_det
  have hprobZ : ∀ i, IsProbabilityMeasure (PZ.map (Z i)) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hZ i).aemeasurable).mpr inferInstance
  have hstrict := strictMonoOn_sum_quantile hd σ hσ (fun i ↦ PZ.map (Z i)) hprobZ hno
    (y₀ * ∑ i : Fin d, b i)
  have hg_meas : Measurable (fun u : ℝ ↦
      y₀ * (∑ i : Fin d, b i) + ∑ i : Fin d, σ i * (PZ.map (Z i)).quantile u) :=
    measurable_const.add (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul (Measure.measurable_quantile _))
  exact abrm_mes_upper_of_deterministic b σ y₀ (fun _ ↦ y₀) rfl Z hZ hZ_int hσ j hp hcdf
    (tail_pos_of_strictMonoOn hstrict hg_meas hp)

end ABRM

/-! ### 4. Multiplicative Background Risk Model (MBRM) -/

section MBRM

/-- **Multiplicative Background Risk Model ($\mathrm{MBRM}$)**: $X_i = \sigma_i Z_i / Y$. -/
def mbrmRisk {ΩY ΩZ : Type*} {d : ℕ} (σ : Fin d → ℝ) (Y : ΩY → ℝ) (Z : Fin d → ΩZ → ℝ)
    (i : Fin d) (y : ΩY) (z : ΩZ) : ℝ := σ i * Z i z / Y y

lemma mbrmRisk_def {ΩY ΩZ : Type*} {d : ℕ} (σ : Fin d → ℝ) (Y : ΩY → ℝ) (Z : Fin d → ΩZ → ℝ)
    (i : Fin d) (y : ΩY) (z : ΩZ) : mbrmRisk σ Y Z i y z = σ i * Z i z / Y y := rfl

@[simp, grind =]
lemma mbrmRisk_apply {ΩY ΩZ : Type*} {d : ℕ} (σ : Fin d → ℝ) (Y : ΩY → ℝ) (Z : Fin d → ΩZ → ℝ)
    (i : Fin d) (y : ΩY) (z : ΩZ) : mbrmRisk σ Y Z i y z = σ i * Z i z / Y y := rfl

/-- Quantile scaling identity for $\mathrm{MBRM}$: for $\sigma_i > 0$, $Y(y) > 0$, and
$u \in (0, 1)$, `F_{X_i | y}⁻¹(u) = σ_i G_i⁻¹(u) / Y(y)`. -/
theorem quantile_mbrmRisk {ΩY ΩZ : Type*} [MeasurableSpace ΩZ]
    {PZ : Measure ΩZ} [IsProbabilityMeasure PZ] {d : ℕ} (σ : Fin d → ℝ) (Y : ΩY → ℝ)
    (Z : Fin d → ΩZ → ℝ) (i : Fin d) (y : ΩY) (hZ : Measurable (Z i)) (hσ : 0 < σ i)
    (hYy : 0 < Y y) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    (PZ.map (mbrmRisk σ Y Z i y)).quantile u = σ i * (PZ.map (Z i)).quantile u / Y y := by
  have _ : IsProbabilityMeasure (PZ.map (Z i)) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  rw [show mbrmRisk σ Y Z i y = (fun z : ℝ ↦ σ i * z / Y y) ∘ Z i from rfl,
    ← Measure.map_map (by fun_prop) hZ]
  exact Measure.quantile_map_of_monotone
    (fun _ _ h ↦ div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hσ.le) hYy.le)
    (by fun_prop) hu.1 hu.2

/-- Conditional antimonotone aggregate identity for $\mathrm{MBRM}$: for $Y(y) > 0$ and
$u \in (0, 1)$, `S_Y^a(u) = G⁻¹(1 - u) / Y` where `G` is the law of `∑ σ_i Z_i`. -/
theorem condAntimonotoneAgg_mbrmRisk {ΩY ΩZ : Type*} [MeasurableSpace ΩZ]
    {PZ : Measure ΩZ} [IsProbabilityMeasure PZ] {d : ℕ} (σ : Fin d → ℝ) (Y : ΩY → ℝ)
    (Z : Fin d → ΩZ → ℝ) (hZ : ∀ i, Measurable (Z i))
    {ω : (ΩY × ΩZ) × ℝ} (hY : 0 < Y ω.1.1) (hω : ω.2 ∈ Set.Ioo 0 1) :
    condAntimonotoneAgg PZ (mbrmRisk σ Y Z) ω =
      (PZ.map (fun z ↦ ∑ i : Fin d, σ i * Z i z)).quantile (1 - ω.2) / Y ω.1.1 := by
  let S0 : ΩZ → ℝ := fun z ↦ ∑ i : Fin d, σ i * Z i z
  have hS0 : Measurable S0 :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (hZ i)
  have _ : IsProbabilityMeasure (PZ.map S0) :=
    (Measure.isProbabilityMeasure_map_iff hS0.aemeasurable).mpr inferInstance
  have hcomp : condAgg (mbrmRisk σ Y Z) ω.1.1 = (fun s : ℝ ↦ s / Y ω.1.1) ∘ S0 := by
    ext z; simp [condAgg_apply, mbrmRisk_apply, Finset.sum_div, S0]
  rw [condAntimonotoneAgg_apply, hcomp, ← Measure.map_map (by fun_prop) hS0]
  exact Measure.quantile_map_of_monotone (fun _ _ h ↦ div_le_div_of_nonneg_right h hY.le)
    (by fun_prop) (sub_pos.mpr hω.2) (sub_lt_self 1 hω.1)

/-- **Lower and upper rearrangement bounds for $\mathrm{MBRM}$** (`\label{risk bound for MBRM}`). -/
theorem mbrm_mes_bounds {ΩY ΩZ : Type*} [MeasurableSpace ΩY] [MeasurableSpace ΩZ]
    {PY : Measure ΩY} [IsProbabilityMeasure PY] {PZ : Measure ΩZ} [IsProbabilityMeasure PZ]
    {d : ℕ} (σ : Fin d → ℝ) (Y : ΩY → ℝ) (Z : Fin d → ΩZ → ℝ) (hY : Measurable Y)
    (hY_pos : ∀ y, 0 < Y y) (hZ : ∀ i, Measurable (Z i)) (hσ : ∀ i, 0 < σ i) (j : Fin d)
    {p : ℝ}
    (hint : Integrable (fun ω : (ΩY × ΩZ) × ℝ ↦ mbrmRisk σ Y Z j ω.1.1 ω.1.2)
      ((PY.prod PZ).prod unitUniformMeasure))
    (hpos : ((PY.prod PZ).prod unitUniformMeasure)
      ((aggRisk fun i (ω : (ΩY × ΩZ) × ℝ) ↦ mbrmRisk σ Y Z i ω.1.1 ω.1.2) ⁻¹'
        Set.Ioi (varRisk ((PY.prod PZ).prod unitUniformMeasure) p
          (aggRisk fun i (ω : (ΩY × ΩZ) × ℝ) ↦ mbrmRisk σ Y Z i ω.1.1 ω.1.2))) ≠ 0) :
    let Pext := (PY.prod PZ).prod unitUniformMeasure
    let Xext : Fin d → (ΩY × ΩZ) × ℝ → ℝ := fun i ω ↦ mbrmRisk σ Y Z i ω.1.1 ω.1.2
    let Sext := aggRisk Xext; let Uext : (ΩY × ΩZ) × ℝ → ℝ := Prod.snd
    mesRisk Pext p (fun ω ↦ σ j * (PZ.map (Z j)).quantile (Uext ω) / Y ω.1.1)
        (fun ω ↦ (PZ.map (fun z ↦ ∑ i : Fin d, σ i * Z i z)).quantile (1 - Uext ω) / Y ω.1.1) ≤
      mesRisk Pext p (Xext j) Sext ∧
    mesRisk Pext p (Xext j) Sext ≤
      mesRisk Pext p (fun ω ↦ σ j * (PZ.map (Z j)).quantile (Uext ω) / Y ω.1.1)
        (condComonotoneAgg PZ (mbrmRisk σ Y Z)) := by
  intro Pext Xext Sext Uext
  have hf : ∀ i, Measurable (Function.uncurry (mbrmRisk σ Y Z i)) := fun i ↦
    (measurable_const.mul ((hZ i).comp measurable_snd)).div (hY.comp measurable_fst)
  have hae : condComonotoneCoord PZ (mbrmRisk σ Y Z) j =ᵐ[Pext]
      fun ω ↦ σ j * (PZ.map (Z j)).quantile (Uext ω) / Y ω.1.1 := by
    filter_upwards [ae_snd_Ioo_Pext] with ω hω
    exact quantile_mbrmRisk σ Y Z j ω.1.1 (hZ j) (hσ j) (hY_pos ω.1.1) hω
  have hae_agg : condAntimonotoneAgg PZ (mbrmRisk σ Y Z) =ᵐ[Pext]
      fun ω ↦ (PZ.map (fun z ↦ ∑ i : Fin d, σ i * Z i z)).quantile (1 - Uext ω) / Y ω.1.1 := by
    filter_upwards [ae_snd_Ioo_Pext] with ω hω
    exact condAntimonotoneAgg_mbrmRisk σ Y Z hZ (hY_pos ω.1.1) hω
  have hchain := upper_bound_rearrangement_chain PY PZ (mbrmRisk σ Y Z) hf j hint hpos
  dsimp only at hchain
  have hlow_eq : mesRisk Pext p (condComonotoneCoord PZ (mbrmRisk σ Y Z) j)
      (condAntimonotoneAgg PZ (mbrmRisk σ Y Z)) =
      mesRisk Pext p (fun ω ↦ σ j * (PZ.map (Z j)).quantile (Uext ω) / Y ω.1.1)
        (fun ω ↦ (PZ.map (fun z ↦ ∑ i : Fin d, σ i * Z i z)).quantile (1 - Uext ω) / Y ω.1.1) :=
    mesRisk_congr_ae hae hae_agg
  have hup_eq : mesRisk Pext p (condComonotoneCoord PZ (mbrmRisk σ Y Z) j)
      (condComonotoneAgg PZ (mbrmRisk σ Y Z)) =
      mesRisk Pext p (fun ω ↦ σ j * (PZ.map (Z j)).quantile (Uext ω) / Y ω.1.1)
        (condComonotoneAgg PZ (mbrmRisk σ Y Z)) :=
    mesRisk_congr_ae hae EventuallyEq.rfl
  exact ⟨hlow_eq.symm.trans_le hchain.2.1, hchain.2.2.1.trans_eq hup_eq⟩

/-- **Deterministic-factor comonotonic sum upper bound for $\mathrm{MBRM}$**: when $Y = y_0 > 0$
is deterministic, $F_S(\mathrm{VaR}_p(S)) = p$, and the comonotonic sum has positive upper-tail
probability, $\mathrm{MES}_p(X_j, S) \le \mathrm{MES}_p(\sigma_j G_j^{-1}(U) / Y,
(\sum_i \sigma_i G_i^{-1}(U)) / Y)$. -/
theorem mbrm_mes_upper_of_deterministic {ΩY ΩZ : Type*} [MeasurableSpace ΩY] [MeasurableSpace ΩZ]
    {PY : Measure ΩY} [IsProbabilityMeasure PY] {PZ : Measure ΩZ} [IsProbabilityMeasure PZ]
    {d : ℕ} (σ : Fin d → ℝ) (y₀ : ℝ) (hy₀ : 0 < y₀) (Y : ΩY → ℝ) (hY_det : Y = fun _ ↦ y₀)
    (Z : Fin d → ΩZ → ℝ) (hZ : ∀ i, Measurable (Z i)) (hZ_int : ∀ i, Integrable (Z i) PZ)
    (hσ : ∀ i, 0 < σ i) (j : Fin d) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hcdf : cdf (((PY.prod PZ).prod unitUniformMeasure).map
        (aggRisk fun i (ω : (ΩY × ΩZ) × ℝ) ↦ mbrmRisk σ Y Z i ω.1.1 ω.1.2))
      (varRisk ((PY.prod PZ).prod unitUniformMeasure) p
        (aggRisk fun i (ω : (ΩY × ΩZ) × ℝ) ↦ mbrmRisk σ Y Z i ω.1.1 ω.1.2)) = p)
    (hpos_com : ((PY.prod PZ).prod unitUniformMeasure)
      ((fun ω : (ΩY × ΩZ) × ℝ ↦
          (∑ i : Fin d, σ i * (PZ.map (Z i)).quantile ω.2) / Y ω.1.1) ⁻¹'
        Set.Ioi (varRisk ((PY.prod PZ).prod unitUniformMeasure) p (fun ω : (ΩY × ΩZ) × ℝ ↦
          (∑ i : Fin d, σ i * (PZ.map (Z i)).quantile ω.2) / Y ω.1.1))) ≠ 0) :
    let Pext := (PY.prod PZ).prod unitUniformMeasure
    let Xext : Fin d → (ΩY × ΩZ) × ℝ → ℝ := fun i ω ↦ mbrmRisk σ Y Z i ω.1.1 ω.1.2
    let Sext := aggRisk Xext; let Uext : (ΩY × ΩZ) × ℝ → ℝ := Prod.snd
    mesRisk Pext p (Xext j) Sext ≤
      mesRisk Pext p (fun ω ↦ σ j * (PZ.map (Z j)).quantile (Uext ω) / Y ω.1.1)
        (fun ω ↦ (∑ i : Fin d, σ i * (PZ.map (Z i)).quantile (Uext ω)) / Y ω.1.1) := by
  subst hY_det; intro Pext Xext Sext Uext; dsimp only [Xext, Sext, Uext]
  have h1 : mbrmRisk (ΩY := ΩY) σ (fun _ ↦ y₀) Z =
      abrmRisk (ΩY := ΩY) (fun _ ↦ 0) (fun i ↦ σ i / y₀) (fun _ ↦ 1) Z := by
    ext i y z; simp [mbrmRisk_apply, abrmRisk_apply]; ring
  have h2 : (fun ω : (ΩY × ΩZ) × ℝ ↦ σ j * (PZ.map (Z j)).quantile ω.2 / y₀) =
      fun ω : (ΩY × ΩZ) × ℝ ↦ (0 : ℝ) * 1 + (σ j / y₀) * (PZ.map (Z j)).quantile ω.2 := by
    ext ω; ring
  have h3 : (fun ω : (ΩY × ΩZ) × ℝ ↦ (∑ i : Fin d, σ i * (PZ.map (Z i)).quantile ω.2) / y₀) =
      fun ω : (ΩY × ΩZ) × ℝ ↦ (1 : ℝ) * (∑ i : Fin d, (0 : ℝ)) +
        ∑ i : Fin d, (σ i / y₀) * (PZ.map (Z i)).quantile ω.2 := by
    ext ω; simp [Finset.sum_div, div_mul_eq_mul_div]
  have hcdf' : cdf (Pext.map (aggRisk fun i (ω : (ΩY × ΩZ) × ℝ) ↦
      abrmRisk (ΩY := ΩY) (fun _ ↦ 0) (fun i ↦ σ i / y₀) (fun _ ↦ 1) Z i ω.1.1 ω.1.2))
      (varRisk Pext p (aggRisk fun i (ω : (ΩY × ΩZ) × ℝ) ↦
        abrmRisk (ΩY := ΩY) (fun _ ↦ 0) (fun i ↦ σ i / y₀) (fun _ ↦ 1) Z i ω.1.1 ω.1.2)) = p := by
    simpa only [h1] using hcdf
  have hpos' : Pext ((fun ω : (ΩY × ΩZ) × ℝ ↦
      (1 : ℝ) * (∑ i : Fin d, (0 : ℝ)) + ∑ i : Fin d, (σ i / y₀) * (PZ.map (Z i)).quantile ω.2) ⁻¹'
      Set.Ioi (varRisk Pext p fun ω : (ΩY × ΩZ) × ℝ ↦
        (1 : ℝ) * (∑ i : Fin d, (0 : ℝ)) +
          ∑ i : Fin d, (σ i / y₀) * (PZ.map (Z i)).quantile ω.2)) ≠ 0 := by
    simpa only [h3] using hpos_com
  rw [h1, h2, h3]
  exact abrm_mes_upper_of_deterministic (fun _ ↦ 0) (fun i ↦ σ i / y₀) 1 (fun _ ↦ 1) rfl
    Z hZ hZ_int (fun i ↦ div_pos (hσ i) hy₀) j hp hcdf' hpos'

/-- Deterministic-factor $\mathrm{MBRM}$ upper bound for atomless idiosyncratic marginals. -/
theorem mbrm_mes_upper_of_deterministic_of_noAtoms {ΩY ΩZ : Type*} [MeasurableSpace ΩY]
    [MeasurableSpace ΩZ] {PY : Measure ΩY} [IsProbabilityMeasure PY]
    {PZ : Measure ΩZ} [IsProbabilityMeasure PZ] {d : ℕ} (hd : 0 < d) (σ : Fin d → ℝ)
    (y₀ : ℝ) (hy₀ : 0 < y₀) (Y : ΩY → ℝ) (hY_det : Y = fun _ ↦ y₀) (Z : Fin d → ΩZ → ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hZ_int : ∀ i, Integrable (Z i) PZ)
    (hno : ∀ i, NullSingletonClass (PZ.map (Z i))) (hσ : ∀ i, 0 < σ i) (j : Fin d)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hcdf : cdf (((PY.prod PZ).prod unitUniformMeasure).map
        (aggRisk fun i (ω : (ΩY × ΩZ) × ℝ) ↦ mbrmRisk σ Y Z i ω.1.1 ω.1.2))
      (varRisk ((PY.prod PZ).prod unitUniformMeasure) p
        (aggRisk fun i (ω : (ΩY × ΩZ) × ℝ) ↦ mbrmRisk σ Y Z i ω.1.1 ω.1.2)) = p) :
    let Pext := (PY.prod PZ).prod unitUniformMeasure
    let Xext : Fin d → (ΩY × ΩZ) × ℝ → ℝ := fun i ω ↦ mbrmRisk σ Y Z i ω.1.1 ω.1.2
    let Sext := aggRisk Xext; let Uext : (ΩY × ΩZ) × ℝ → ℝ := Prod.snd
    mesRisk Pext p (Xext j) Sext ≤
      mesRisk Pext p (fun ω ↦ σ j * (PZ.map (Z j)).quantile (Uext ω) / Y ω.1.1)
        (fun ω ↦ (∑ i : Fin d, σ i * (PZ.map (Z i)).quantile (Uext ω)) / Y ω.1.1) := by
  subst hY_det
  have hprobZ : ∀ i, IsProbabilityMeasure (PZ.map (Z i)) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hZ i).aemeasurable).mpr inferInstance
  have hstrict := strictMonoOn_sum_quantile hd (fun i ↦ σ i / y₀)
    (fun i ↦ div_pos (hσ i) hy₀) (fun i ↦ PZ.map (Z i)) hprobZ hno 0
  have hg_meas : Measurable (fun u : ℝ ↦
      (0 : ℝ) + ∑ i : Fin d, (σ i / y₀) * (PZ.map (Z i)).quantile u) :=
    measurable_const.add (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul (Measure.measurable_quantile _))
  have hp0 : ((PY.prod PZ).prod unitUniformMeasure)
      ((fun ω : (ΩY × ΩZ) × ℝ ↦
          (0 : ℝ) + ∑ i : Fin d, (σ i / y₀) * (PZ.map (Z i)).quantile ω.2) ⁻¹'
        Set.Ioi (varRisk ((PY.prod PZ).prod unitUniformMeasure) p (fun ω : (ΩY × ΩZ) × ℝ ↦
          (0 : ℝ) + ∑ i : Fin d, (σ i / y₀) * (PZ.map (Z i)).quantile ω.2))) ≠ 0 :=
    tail_pos_of_strictMonoOn hstrict hg_meas hp
  have hpos_com : ((PY.prod PZ).prod unitUniformMeasure)
      ((fun ω : (ΩY × ΩZ) × ℝ ↦ (∑ i : Fin d, σ i * (PZ.map (Z i)).quantile ω.2) / y₀) ⁻¹'
        Set.Ioi (varRisk ((PY.prod PZ).prod unitUniformMeasure) p (fun ω : (ΩY × ΩZ) × ℝ ↦
          (∑ i : Fin d, σ i * (PZ.map (Z i)).quantile ω.2) / y₀))) ≠ 0 := by
    have heq : (fun ω : (ΩY × ΩZ) × ℝ ↦
        (0 : ℝ) + ∑ i : Fin d, (σ i / y₀) * (PZ.map (Z i)).quantile ω.2) =
        fun ω : (ΩY × ΩZ) × ℝ ↦ (∑ i : Fin d, σ i * (PZ.map (Z i)).quantile ω.2) / y₀ := by
      ext ω; simp [Finset.sum_div, div_mul_eq_mul_div]
    simpa only [heq] using hp0
  exact mbrm_mes_upper_of_deterministic σ y₀ hy₀ (fun _ ↦ y₀) rfl Z hZ hZ_int hσ j hp hcdf hpos_com

end MBRM

/-! ### 5. Minimum-Based Background Risk Model (MBBRM) -/

section MBBRM

/-- **Minimum-Based Background Risk Model ($\mathrm{MBBRM}$)**: $X_i = \min(Y, Z_i)$. -/
def mbbrmRisk {ΩY ΩZ : Type*} {d : ℕ} (Y : ΩY → ℝ) (Z : Fin d → ΩZ → ℝ)
    (i : Fin d) (y : ΩY) (z : ΩZ) : ℝ := min (Y y) (Z i z)

lemma mbbrmRisk_def {ΩY ΩZ : Type*} {d : ℕ} (Y : ΩY → ℝ) (Z : Fin d → ΩZ → ℝ)
    (i : Fin d) (y : ΩY) (z : ΩZ) : mbbrmRisk Y Z i y z = min (Y y) (Z i z) := rfl

@[simp, grind =]
lemma mbbrmRisk_apply {ΩY ΩZ : Type*} {d : ℕ} (Y : ΩY → ℝ) (Z : Fin d → ΩZ → ℝ)
    (i : Fin d) (y : ΩY) (z : ΩZ) : mbbrmRisk Y Z i y z = min (Y y) (Z i z) := rfl

/-- Quantile identity for $\mathrm{MBBRM}$: for $u \in (0, 1)$,
`F_{X_i | y}⁻¹(u) = min(Y(y), G_i⁻¹(u))`. -/
theorem quantile_mbbrmRisk {ΩY ΩZ : Type*} [MeasurableSpace ΩZ]
    {PZ : Measure ΩZ} [IsProbabilityMeasure PZ] {d : ℕ} (Y : ΩY → ℝ) (Z : Fin d → ΩZ → ℝ)
    (i : Fin d) (y : ΩY) (hZ : Measurable (Z i)) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    (PZ.map (mbbrmRisk Y Z i y)).quantile u = min (Y y) ((PZ.map (Z i)).quantile u) := by
  have _ : IsProbabilityMeasure (PZ.map (Z i)) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  rw [show mbbrmRisk Y Z i y = (fun z : ℝ ↦ min (Y y) z) ∘ Z i from rfl,
    ← Measure.map_map (by fun_prop) hZ]
  exact Measure.quantile_map_of_monotone (fun _ _ h ↦ min_le_min_left (Y y) h)
    (by fun_prop) hu.1 hu.2

/-- **Lower and upper rearrangement bounds for $\mathrm{MBBRM}$**
(`\label{risk bound for MBBRM}`). -/
theorem mbbrm_mes_bounds {ΩY ΩZ : Type*} [MeasurableSpace ΩY] [MeasurableSpace ΩZ]
    {PY : Measure ΩY} [IsProbabilityMeasure PY] {PZ : Measure ΩZ} [IsProbabilityMeasure PZ]
    {d : ℕ} (Y : ΩY → ℝ) (Z : Fin d → ΩZ → ℝ) (hY : Measurable Y) (hZ : ∀ i, Measurable (Z i))
    (j : Fin d) {p : ℝ}
    (hint : Integrable (fun ω : (ΩY × ΩZ) × ℝ ↦ mbbrmRisk Y Z j ω.1.1 ω.1.2)
      ((PY.prod PZ).prod unitUniformMeasure))
    (hpos : ((PY.prod PZ).prod unitUniformMeasure)
      ((aggRisk fun i (ω : (ΩY × ΩZ) × ℝ) ↦ mbbrmRisk Y Z i ω.1.1 ω.1.2) ⁻¹'
        Set.Ioi (varRisk ((PY.prod PZ).prod unitUniformMeasure) p
          (aggRisk fun i (ω : (ΩY × ΩZ) × ℝ) ↦ mbbrmRisk Y Z i ω.1.1 ω.1.2))) ≠ 0) :
    let Pext := (PY.prod PZ).prod unitUniformMeasure
    let Xext : Fin d → (ΩY × ΩZ) × ℝ → ℝ := fun i ω ↦ mbbrmRisk Y Z i ω.1.1 ω.1.2
    let Sext := aggRisk Xext; let Uext : (ΩY × ΩZ) × ℝ → ℝ := Prod.snd
    mesRisk Pext p (fun ω ↦ min (Y ω.1.1) ((PZ.map (Z j)).quantile (Uext ω)))
        (condAntimonotoneAgg PZ (mbbrmRisk Y Z)) ≤ mesRisk Pext p (Xext j) Sext ∧
    mesRisk Pext p (Xext j) Sext ≤
      mesRisk Pext p (fun ω ↦ min (Y ω.1.1) ((PZ.map (Z j)).quantile (Uext ω)))
        (condComonotoneAgg PZ (mbbrmRisk Y Z)) := by
  intro Pext Xext Sext Uext
  have hf : ∀ i, Measurable (Function.uncurry (mbbrmRisk Y Z i)) := fun i ↦
    (hY.comp measurable_fst).min ((hZ i).comp measurable_snd)
  have hae : condComonotoneCoord PZ (mbbrmRisk Y Z) j =ᵐ[Pext]
      fun ω ↦ min (Y ω.1.1) ((PZ.map (Z j)).quantile (Uext ω)) := by
    filter_upwards [ae_snd_Ioo_Pext] with ω hω
    exact quantile_mbbrmRisk Y Z j ω.1.1 (hZ j) hω
  have hchain := upper_bound_rearrangement_chain PY PZ (mbbrmRisk Y Z) hf j hint hpos
  dsimp only at hchain
  have hcongr : ∀ S, mesRisk Pext p (condComonotoneCoord PZ (mbbrmRisk Y Z) j) S =
      mesRisk Pext p (fun ω ↦ min (Y ω.1.1) ((PZ.map (Z j)).quantile (Uext ω))) S :=
    fun _ ↦ mesRisk_congr_ae hae EventuallyEq.rfl
  exact ⟨(hcongr _).symm.trans_le hchain.2.1, hchain.2.2.1.trans_eq (hcongr _)⟩

/-- **Deterministic-factor comonotonic sum upper bound for $\mathrm{MBBRM}$**: when $Y = y_0$
is deterministic, $F_S(\mathrm{VaR}_p(S)) = p$, and the comonotonic sum has positive upper-tail
probability, $\mathrm{MES}_p(X_j, S) \le \mathrm{MES}_p(\min(Y, G_j^{-1}(U)),
\sum_i \min(Y, G_i^{-1}(U)))$. -/
theorem mbbrm_mes_upper_of_deterministic {ΩY ΩZ : Type*} [MeasurableSpace ΩY] [MeasurableSpace ΩZ]
    {PY : Measure ΩY} [IsProbabilityMeasure PY] {PZ : Measure ΩZ} [IsProbabilityMeasure PZ]
    {d : ℕ} (y₀ : ℝ) (Y : ΩY → ℝ) (hY_det : Y = fun _ ↦ y₀) (Z : Fin d → ΩZ → ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hZ_int : ∀ i, Integrable (Z i) PZ) (j : Fin d)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hcdf : cdf (((PY.prod PZ).prod unitUniformMeasure).map
        (aggRisk fun i (ω : (ΩY × ΩZ) × ℝ) ↦ mbbrmRisk Y Z i ω.1.1 ω.1.2))
      (varRisk ((PY.prod PZ).prod unitUniformMeasure) p
        (aggRisk fun i (ω : (ΩY × ΩZ) × ℝ) ↦ mbbrmRisk Y Z i ω.1.1 ω.1.2)) = p)
    (hpos_com : ((PY.prod PZ).prod unitUniformMeasure)
      ((fun ω : (ΩY × ΩZ) × ℝ ↦
          ∑ i : Fin d, min (Y ω.1.1) ((PZ.map (Z i)).quantile ω.2)) ⁻¹'
        Set.Ioi (varRisk ((PY.prod PZ).prod unitUniformMeasure) p (fun ω : (ΩY × ΩZ) × ℝ ↦
          ∑ i : Fin d, min (Y ω.1.1) ((PZ.map (Z i)).quantile ω.2)))) ≠ 0) :
    let Pext := (PY.prod PZ).prod unitUniformMeasure
    let Xext : Fin d → (ΩY × ΩZ) × ℝ → ℝ := fun i ω ↦ mbbrmRisk Y Z i ω.1.1 ω.1.2
    let Sext := aggRisk Xext; let Uext : (ΩY × ΩZ) × ℝ → ℝ := Prod.snd
    mesRisk Pext p (Xext j) Sext ≤
      mesRisk Pext p (fun ω ↦ min (Y ω.1.1) ((PZ.map (Z j)).quantile (Uext ω)))
        (fun ω ↦ ∑ i : Fin d, min (Y ω.1.1) ((PZ.map (Z i)).quantile (Uext ω))) := by
  subst hY_det; intro Pext Xext Sext Uext
  obtain ⟨y_ref⟩ := nonempty_of_isProbabilityMeasure PY
  have hf : ∀ i, Measurable (Function.uncurry (mbbrmRisk (ΩY := ΩY) (fun _ ↦ y₀) Z i)) :=
    fun i ↦ measurable_const.min ((hZ i).comp measurable_snd)
  have hint : Integrable (Xext j) Pext := by
    refine ((integrable_const |y₀|).add (integrable_comp_Z (PY := PY) (hZ_int j)).norm).mono'
      (measurable_const.min ((hZ j).comp (measurable_snd.comp measurable_fst))).aestronglyMeasurable
      (ae_of_all Pext fun ω ↦ ?_)
    simp only [Xext, mbbrmRisk_apply, Real.norm_eq_abs]
    rcases le_total y₀ (Z j ω.1.2) with hle | hle
    · rw [min_eq_left hle]; exact le_add_of_nonneg_right (abs_nonneg _)
    · rw [min_eq_right hle]; exact le_add_of_nonneg_left (abs_nonneg _)
  have hh_mono : MonotoneOn (fun u : ℝ ↦ min y₀ ((PZ.map (Z j)).quantile u)) (Set.Ioo 0 1) :=
    fun _ hu _ hv huv ↦ min_le_min_left y₀ (Measure.monotoneOn_quantile (PZ.map (Z j)) hu hv huv)
  have hg_mono : MonotoneOn
      (fun u : ℝ ↦ ∑ i : Fin d, min y₀ ((PZ.map (Z i)).quantile u)) (Set.Ioo 0 1) :=
    fun _ hu _ hv huv ↦ Finset.sum_le_sum fun i _ ↦
      min_le_min_left y₀ (Measure.monotoneOn_quantile (PZ.map (Z i)) hu hv huv)
  have hh_meas : Measurable (fun u : ℝ ↦ min y₀ ((PZ.map (Z j)).quantile u)) :=
    measurable_const.min (Measure.measurable_quantile _)
  have hg_meas : Measurable (fun u : ℝ ↦ ∑ i : Fin d, min y₀ ((PZ.map (Z i)).quantile u)) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.min (Measure.measurable_quantile _)
  have hh_ae : (fun ω : (ΩY × ΩZ) × ℝ ↦
      (PZ.map (mbbrmRisk (fun _ ↦ y₀) Z j ω.1.1)).quantile ω.2) =ᵐ[Pext]
      fun ω ↦ min y₀ ((PZ.map (Z j)).quantile ω.2) := by
    filter_upwards [ae_snd_Ioo_Pext] with ω hω
    exact quantile_mbbrmRisk (fun _ ↦ y₀) Z j ω.1.1 (hZ j) hω
  exact factor_deterministic_comonotone_le (mbbrmRisk (fun _ ↦ y₀) Z) hf y_ref
    (fun _ _ _ ↦ rfl) j hp hint hcdf hh_mono hg_mono hh_meas hg_meas hh_ae hpos_com

end MBBRM

/-! ### 6. Fama–French Five-Factor Model and SRCIs -/

section FamaFrenchAndSRCI

/-- **Fama–French five-factor return/loss model** (Section 5, `\label{ffm}`):
$X_i = X_f + \mu_i + \sum_{k=1}^5 b_{i,k} Y_k + Z_i$. -/
def famaFrenchRisk {ΩY ΩZ : Type*} {d : ℕ} (Xf : ΩY → ℝ) (μ : Fin d → ℝ)
    (b : Fin d → Fin 5 → ℝ) (Y : ΩY → Fin 5 → ℝ) (Z : Fin d → ΩZ → ℝ)
    (i : Fin d) (y : ΩY) (z : ΩZ) : ℝ :=
  Xf y + μ i + (∑ k : Fin 5, b i k * Y y k) + Z i z

lemma famaFrenchRisk_def {ΩY ΩZ : Type*} {d : ℕ} (Xf : ΩY → ℝ) (μ : Fin d → ℝ)
    (b : Fin d → Fin 5 → ℝ) (Y : ΩY → Fin 5 → ℝ) (Z : Fin d → ΩZ → ℝ)
    (i : Fin d) (y : ΩY) (z : ΩZ) :
    famaFrenchRisk Xf μ b Y Z i y z = Xf y + μ i + (∑ k : Fin 5, b i k * Y y k) + Z i z := rfl

@[simp, grind =]
lemma famaFrenchRisk_apply {ΩY ΩZ : Type*} {d : ℕ} (Xf : ΩY → ℝ) (μ : Fin d → ℝ)
    (b : Fin d → Fin 5 → ℝ) (Y : ΩY → Fin 5 → ℝ) (Z : Fin d → ΩZ → ℝ)
    (i : Fin d) (y : ΩY) (z : ΩZ) :
    famaFrenchRisk Xf μ b Y Z i y z = Xf y + μ i + (∑ k : Fin 5, b i k * Y y k) + Z i z := rfl

/-- Conditional quantile formula for the Fama–French five-factor model: for $u \in (0, 1)$,
`F_{X_i | y}⁻¹(u) = X_f(y) + μ_i + ∑_{k=1}^5 b_{i,k} Y_k(y) + G_i⁻¹(u)`. -/
theorem quantile_famaFrenchRisk {ΩY ΩZ : Type*} [MeasurableSpace ΩZ]
    {PZ : Measure ΩZ} [IsProbabilityMeasure PZ] {d : ℕ} (Xf : ΩY → ℝ) (μ : Fin d → ℝ)
    (b : Fin d → Fin 5 → ℝ) (Y : ΩY → Fin 5 → ℝ) (Z : Fin d → ΩZ → ℝ) (i : Fin d)
    (y : ΩY) (hZ : Measurable (Z i)) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    (PZ.map (famaFrenchRisk Xf μ b Y Z i y)).quantile u =
      Xf y + μ i + (∑ k : Fin 5, b i k * Y y k) + (PZ.map (Z i)).quantile u := by
  have _ : IsProbabilityMeasure (PZ.map (Z i)) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  rw [show famaFrenchRisk Xf μ b Y Z i y =
      (fun z : ℝ ↦ Xf y + μ i + (∑ k : Fin 5, b i k * Y y k) + z) ∘ Z i from rfl,
    ← Measure.map_map (by fun_prop) hZ]
  exact Measure.quantile_map_of_monotone (fun _ _ h ↦ add_le_add le_rfl h) (by fun_prop) hu.1 hu.2

/-- **Five-term rearrangement bounds for the Fama–French five-factor model**
(via `upper_bound_rearrangement_chain`). -/
theorem famaFrench_mes_bounds {ΩY ΩZ : Type*} [MeasurableSpace ΩY] [MeasurableSpace ΩZ]
    {PY : Measure ΩY} [IsProbabilityMeasure PY] {PZ : Measure ΩZ} [IsProbabilityMeasure PZ]
    {d : ℕ} (Xf : ΩY → ℝ) (μ : Fin d → ℝ) (b : Fin d → Fin 5 → ℝ) (Y : ΩY → Fin 5 → ℝ)
    (Z : Fin d → ΩZ → ℝ) (hXf : Measurable Xf) (hY : ∀ k, Measurable (fun y ↦ Y y k))
    (hZ : ∀ i, Measurable (Z i)) (j : Fin d) {p : ℝ}
    (hint : Integrable (fun ω : (ΩY × ΩZ) × ℝ ↦ famaFrenchRisk Xf μ b Y Z j ω.1.1 ω.1.2)
      ((PY.prod PZ).prod unitUniformMeasure))
    (hpos : ((PY.prod PZ).prod unitUniformMeasure)
      ((aggRisk fun i (ω : (ΩY × ΩZ) × ℝ) ↦ famaFrenchRisk Xf μ b Y Z i ω.1.1 ω.1.2) ⁻¹'
        Set.Ioi (varRisk ((PY.prod PZ).prod unitUniformMeasure) p
          (aggRisk fun i (ω : (ΩY × ΩZ) × ℝ) ↦ famaFrenchRisk Xf μ b Y Z i ω.1.1 ω.1.2))) ≠ 0) :
    let Pext := (PY.prod PZ).prod unitUniformMeasure; let f := famaFrenchRisk Xf μ b Y Z
    let Xext : Fin d → (ΩY × ΩZ) × ℝ → ℝ := fun i ω ↦ f i ω.1.1 ω.1.2
    let Sext := aggRisk Xext; let Uext : (ΩY × ΩZ) × ℝ → ℝ := Prod.snd
    let Xj_cond := fun ω ↦
      Xf ω.1.1 + μ j + (∑ k : Fin 5, b j k * Y ω.1.1 k) + (PZ.map (Z j)).quantile (Uext ω)
    mesRisk Pext p (comonotoneCoord Pext (Xext j) Uext) (antimonotoneAgg Pext Sext Uext) ≤
      mesRisk Pext p Xj_cond (condAntimonotoneAgg PZ f) ∧
    mesRisk Pext p Xj_cond (condAntimonotoneAgg PZ f) ≤ mesRisk Pext p (Xext j) Sext ∧
    mesRisk Pext p (Xext j) Sext ≤ mesRisk Pext p Xj_cond (condComonotoneAgg PZ f) ∧
    mesRisk Pext p Xj_cond (condComonotoneAgg PZ f) ≤
      mesRisk Pext p (comonotoneCoord Pext (Xext j) Uext) (comonotoneAgg Pext Sext Uext) := by
  intro Pext f Xext Sext Uext Xj_cond
  have hf : ∀ i, Measurable (Function.uncurry (f i)) := fun i ↦
    (((hXf.comp measurable_fst).add measurable_const).add
      (Finset.measurable_sum Finset.univ fun k _ ↦
        measurable_const.mul ((hY k).comp measurable_fst))).add ((hZ i).comp measurable_snd)
  have hae : condComonotoneCoord PZ f j =ᵐ[Pext] Xj_cond := by
    filter_upwards [ae_snd_Ioo_Pext] with ω hω
    exact quantile_famaFrenchRisk Xf μ b Y Z j ω.1.1 (hZ j) hω
  have hchain :
      mesRisk Pext p (comonotoneCoord Pext (Xext j) Uext) (antimonotoneAgg Pext Sext Uext) ≤
        mesRisk Pext p (condComonotoneCoord PZ f j) (condAntimonotoneAgg PZ f) ∧
      mesRisk Pext p (condComonotoneCoord PZ f j) (condAntimonotoneAgg PZ f) ≤
        mesRisk Pext p (Xext j) Sext ∧
      mesRisk Pext p (Xext j) Sext ≤
        mesRisk Pext p (condComonotoneCoord PZ f j) (condComonotoneAgg PZ f) ∧
      mesRisk Pext p (condComonotoneCoord PZ f j) (condComonotoneAgg PZ f) ≤
        mesRisk Pext p (comonotoneCoord Pext (Xext j) Uext) (comonotoneAgg Pext Sext Uext) :=
    upper_bound_rearrangement_chain PY PZ f hf j hint hpos
  have hcongr : ∀ S, mesRisk Pext p (condComonotoneCoord PZ f j) S = mesRisk Pext p Xj_cond S :=
    fun S ↦ mesRisk_congr_ae hae EventuallyEq.rfl
  simp_rw [hcongr] at hchain; exact hchain

/-- Deterministic-factor Fama–French comonotonic sum upper bound. -/
theorem famaFrench_mes_upper_of_deterministic {ΩY ΩZ : Type*} [MeasurableSpace ΩY]
    [MeasurableSpace ΩZ] {PY : Measure ΩY} [IsProbabilityMeasure PY]
    {PZ : Measure ΩZ} [IsProbabilityMeasure PZ] {d : ℕ} (xf₀ : ℝ) (Xf : ΩY → ℝ)
    (hXf_det : Xf = fun _ ↦ xf₀) (μ : Fin d → ℝ) (b : Fin d → Fin 5 → ℝ)
    (y₀ : Fin 5 → ℝ) (Y : ΩY → Fin 5 → ℝ) (hY_det : Y = fun _ ↦ y₀) (Z : Fin d → ΩZ → ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hZ_int : ∀ i, Integrable (Z i) PZ) (j : Fin d)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hcdf : cdf (((PY.prod PZ).prod unitUniformMeasure).map
        (aggRisk fun i (ω : (ΩY × ΩZ) × ℝ) ↦ famaFrenchRisk Xf μ b Y Z i ω.1.1 ω.1.2))
      (varRisk ((PY.prod PZ).prod unitUniformMeasure) p
        (aggRisk fun i (ω : (ΩY × ΩZ) × ℝ) ↦ famaFrenchRisk Xf μ b Y Z i ω.1.1 ω.1.2)) = p)
    (hpos_com : ((PY.prod PZ).prod unitUniformMeasure)
      ((fun ω : (ΩY × ΩZ) × ℝ ↦ ∑ i : Fin d,
          (Xf ω.1.1 + μ i + (∑ k : Fin 5, b i k * Y ω.1.1 k) + (PZ.map (Z i)).quantile ω.2)) ⁻¹'
        Set.Ioi (varRisk ((PY.prod PZ).prod unitUniformMeasure) p (fun ω : (ΩY × ΩZ) × ℝ ↦
          ∑ i : Fin d, (Xf ω.1.1 + μ i + (∑ k : Fin 5, b i k * Y ω.1.1 k) +
            (PZ.map (Z i)).quantile ω.2)))) ≠ 0) :
    let Pext := (PY.prod PZ).prod unitUniformMeasure
    let Xext : Fin d → (ΩY × ΩZ) × ℝ → ℝ := fun i ω ↦ famaFrenchRisk Xf μ b Y Z i ω.1.1 ω.1.2
    let Sext := aggRisk Xext; let Uext : (ΩY × ΩZ) × ℝ → ℝ := Prod.snd
    mesRisk Pext p (Xext j) Sext ≤
      mesRisk Pext p (fun ω ↦ Xf ω.1.1 + μ j + (∑ k : Fin 5, b j k * Y ω.1.1 k) +
          (PZ.map (Z j)).quantile (Uext ω))
        (fun ω ↦ ∑ i : Fin d, (Xf ω.1.1 + μ i + (∑ k : Fin 5, b i k * Y ω.1.1 k) +
          (PZ.map (Z i)).quantile (Uext ω))) := by
  subst hXf_det hY_det; intro Pext Xext Sext Uext; dsimp only [Xext, Sext, Uext]
  let b' : Fin d → ℝ := fun i ↦ xf₀ + μ i + ∑ k : Fin 5, b i k * y₀ k
  have h1 : famaFrenchRisk (ΩY := ΩY) (fun _ ↦ xf₀) μ b (fun _ ↦ y₀) Z =
      abrmRisk (ΩY := ΩY) b' (fun _ ↦ 1) (fun _ ↦ 1) Z := by
    ext i y z; simp [famaFrenchRisk_apply, abrmRisk_apply, b']
  have h2 : (fun ω : (ΩY × ΩZ) × ℝ ↦
      xf₀ + μ j + (∑ k : Fin 5, b j k * y₀ k) + (PZ.map (Z j)).quantile ω.2) =
      fun ω : (ΩY × ΩZ) × ℝ ↦ b' j * 1 + 1 * (PZ.map (Z j)).quantile ω.2 := by ext ω; simp [b']
  have h3 : (fun ω : (ΩY × ΩZ) × ℝ ↦
      ∑ i : Fin d, (xf₀ + μ i + (∑ k : Fin 5, b i k * y₀ k) + (PZ.map (Z i)).quantile ω.2)) =
      fun ω : (ΩY × ΩZ) × ℝ ↦ (1 : ℝ) * (∑ i : Fin d, b' i) +
        ∑ i : Fin d, 1 * (PZ.map (Z i)).quantile ω.2 := by
    ext ω; simp [b', Finset.sum_add_distrib]
  have hcdf' : cdf (Pext.map (aggRisk fun i (ω : (ΩY × ΩZ) × ℝ) ↦
      abrmRisk (ΩY := ΩY) b' (fun _ ↦ 1) (fun _ ↦ 1) Z i ω.1.1 ω.1.2))
      (varRisk Pext p (aggRisk fun i (ω : (ΩY × ΩZ) × ℝ) ↦
        abrmRisk (ΩY := ΩY) b' (fun _ ↦ 1) (fun _ ↦ 1) Z i ω.1.1 ω.1.2)) = p := by
    simpa only [h1] using hcdf
  have hpos' : Pext ((fun ω : (ΩY × ΩZ) × ℝ ↦
      (1 : ℝ) * (∑ i : Fin d, b' i) + ∑ i : Fin d, 1 * (PZ.map (Z i)).quantile ω.2) ⁻¹'
      Set.Ioi (varRisk Pext p fun ω : (ΩY × ΩZ) × ℝ ↦
        (1 : ℝ) * (∑ i : Fin d, b' i) + ∑ i : Fin d, 1 * (PZ.map (Z i)).quantile ω.2)) ≠ 0 := by
    simpa only [h3] using hpos_com
  rw [h1, h2, h3]
  exact abrm_mes_upper_of_deterministic b' (fun _ ↦ 1) 1 (fun _ ↦ 1) rfl Z hZ hZ_int
    (fun _ ↦ zero_lt_one) j hp hcdf' hpos'

/-- Monotonicity of $\mathrm{SRCI}$ in $\mathrm{MES}_p$ when `m ≤ M`. -/
theorem srci_le_of_mes_le {m M mes₁ mes₂ : ℝ} (hmM : m ≤ M) (hmes : mes₁ ≤ mes₂) :
    srciUnconstrained m M mes₁ ≤ srciUnconstrained m M mes₂ := by
  rcases eq_or_ne M m with rfl | hne
  · simp
  · have hpos : 0 < M - m := sub_pos.mpr (lt_of_le_of_ne hmM hne.symm)
    rw [srciUnconstrained_of_ne hne, srciUnconstrained_of_ne hne]
    exact sub_le_sub_left (div_le_div_of_nonneg_right (sub_le_sub_left hmes M) hpos.le) 1

/-- When constrained and unconstrained upper bounds coincide (`MF = M`), `srciConstrained mF MF mes`
coincides with `srciUnconstrained mF M mes`. -/
theorem srciConstrained_eq_of_upper_eq {mF MF M mes : ℝ} (hupper : MF = M) :
    srciConstrained mF MF mes = srciUnconstrained mF M mes := by subst hupper; rfl

/-- When `MF = M` and `m < mF < MF` with `mes < M`, the constrained $\mathrm{SRCI}$ is strictly
smaller than the unconstrained $\mathrm{SRCI}$. -/
theorem srciConstrained_lt_srciUnconstrained_of_upper_eq {m mF MF M mes : ℝ}
    (hupper : MF = M) (hm : m < mF) (hf : mF < MF) (hmes : mes < M) :
    srciConstrained mF MF mes < srciUnconstrained m M mes := by
  subst MF; have hneF : M ≠ mF := hf.ne'; have hne : M ≠ m := (hm.trans hf).ne'
  rw [srciConstrained_of_ne hneF, srciUnconstrained_of_ne hne, sub_lt_sub_iff_left]
  exact div_lt_div_of_pos_left (sub_pos.mpr hmes) (sub_pos.mpr hf) (sub_lt_sub_left hm M)

/-- Ratio of complementary $\mathrm{SRCI}$s when constrained and unconstrained upper bounds
coincide: `(1 - β_{j,p}^f) / (1 - β_{j,p}) = (M_j - m_j) / (M_j^f - m_j^f)`. -/
theorem one_sub_srciConstrained_div_one_sub_srciUnconstrained {m M mF MF mes : ℝ}
    (hupper : MF = M) (hMm : M ≠ m) (hMF : MF ≠ mF) (hmes : mes ≠ M) :
    (1 - srciConstrained mF MF mes) / (1 - srciUnconstrained m M mes) =
      (M - m) / (MF - mF) := by
  subst MF; rw [srciConstrained_of_ne hMF, srciUnconstrained_of_ne hMm]
  have h1 : M - mes ≠ 0 := sub_ne_zero.mpr hmes.symm
  rw [sub_sub_cancel 1 _, sub_sub_cancel 1 _, div_div_div_cancel_left₀ _ _ h1]

end FamaFrenchAndSRCI

/-! ### 7. Non-Vacuity Witnesses and Negative Counterexamples -/

section Witnesses

/-- **Positive non-vacuity witness for `abrm_mes_bounds`**: a two-asset Gaussian $\mathrm{ABRM}$
with standard normal systemic factor $Y$ and idiosyncratic risks $Z_0, Z_1$ satisfies all
measurability, integrability, and positive-tail hypotheses of `abrm_mes_bounds` simultaneously. -/
theorem exists_abrm_mes_bounds_witness :
    ∃ (PY : Measure ℝ) (_ : IsProbabilityMeasure PY) (PZ : Measure ℝ) (_ : IsProbabilityMeasure PZ)
      (b σ : Fin 2 → ℝ) (Y : ℝ → ℝ) (Z : Fin 2 → ℝ → ℝ),
      Measurable Y ∧ (∀ i, Measurable (Z i)) ∧ (∀ i, 0 < σ i) ∧
      Integrable (fun ω : (ℝ × ℝ) × ℝ ↦ abrmRisk b σ Y Z 0 ω.1.1 ω.1.2)
        ((PY.prod PZ).prod unitUniformMeasure) ∧
      ((PY.prod PZ).prod unitUniformMeasure)
        ((aggRisk fun i (ω : (ℝ × ℝ) × ℝ) ↦ abrmRisk b σ Y Z i ω.1.1 ω.1.2) ⁻¹'
          Set.Ioi (varRisk ((PY.prod PZ).prod unitUniformMeasure) (1 / 2)
            (aggRisk fun i (ω : (ℝ × ℝ) × ℝ) ↦
              abrmRisk b σ Y Z i ω.1.1 ω.1.2))) ≠ 0 := by
  let PY : Measure ℝ := gaussianReal 0 1; let PZ : Measure ℝ := gaussianReal 0 1
  let b : Fin 2 → ℝ := ![1, 1]; let σ : Fin 2 → ℝ := ![1, 1]
  set Pext := (PY.prod PZ).prod unitUniformMeasure
  have hid_g : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hY_int : Integrable (fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.1) Pext := by
    have hmapY : Pext.map (Prod.fst ∘ Prod.fst) = PY := by
      rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ,
        one_smul, Measure.map_fst_prod, measure_univ, one_smul]
    exact (integrable_map_measure aestronglyMeasurable_id
      (measurable_fst.comp measurable_fst).aemeasurable).mp (by rw [hmapY]; exact hid_g)
  have hint : Integrable (fun ω : (ℝ × ℝ) × ℝ ↦ abrmRisk b σ id (fun _ ↦ id) 0 ω.1.1 ω.1.2)
      Pext :=
    (hY_int.add (integrable_comp_Z (PY := PY) hid_g)).congr
      (ae_of_all Pext fun ω ↦ by simp [abrmRisk_apply, b, σ])
  let Sext := aggRisk fun i (ω : (ℝ × ℝ) × ℝ) ↦ abrmRisk b σ id (fun _ ↦ id) i ω.1.1 ω.1.2
  have hSext_eq : Sext = fun ω : (ℝ × ℝ) × ℝ ↦ 2 * ω.1.1 + 2 * ω.1.2 := by
    ext ω; simp [Sext, aggRisk_apply, Fin.sum_univ_two, abrmRisk_apply, b, σ]; ring
  have hSext_meas : Measurable Sext := by rw [hSext_eq]; fun_prop
  have hprobS : IsProbabilityMeasure (Pext.map Sext) :=
    (Measure.isProbabilityMeasure_map_iff hSext_meas.aemeasurable).mpr inferInstance
  have hnoS : NullSingletonClass (Pext.map Sext) := ⟨fun x ↦ by
    rw [Measure.map_apply hSext_meas (measurableSet_singleton x),
      show Sext ⁻¹' {x} = {p : ℝ × ℝ | 2 * p.1 + 2 * p.2 = x} ×ˢ (Set.univ : Set ℝ) from by
        ext ⟨⟨y, z⟩, u⟩; simp [hSext_eq],
      Measure.prod_prod, measure_univ, mul_one,
      Measure.prod_apply (measurableSet_eq_fun (by fun_prop) measurable_const)]
    have hzero : ∀ y : ℝ, PZ {z : ℝ | 2 * y + 2 * z = x} = 0 := fun y ↦ by
      rw [show {z : ℝ | 2 * y + 2 * z = x} = {(x - 2 * y) / 2} from by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h ↦ by linarith, fun h ↦ by rw [h]; ring⟩]
      exact (nullSingletonClass_gaussianReal (μ := 0) one_ne_zero).measure_singleton _
    simp [hzero]⟩
  have hpos_r : 0 < Pext.real (Sext ⁻¹' Set.Ioi (varRisk Pext (1 / 2) Sext)) := by
    rw [← map_measureReal_apply hSext_meas measurableSet_Ioi,
      Measure.measureReal_Ioi_eq_one_sub_cdf, varRisk_apply,
      Measure.cdf_quantile_of_noAtoms (Pext.map Sext) (by norm_num) (by norm_num)]
    norm_num
  have hpos : Pext (Sext ⁻¹' Set.Ioi (varRisk Pext (1 / 2) Sext)) ≠ 0 := fun h0 ↦ by
    have h0r : Pext.real (Sext ⁻¹' Set.Ioi (varRisk Pext (1 / 2) Sext)) = 0 := by
      rw [measureReal_def, h0]; simp
    linarith
  exact ⟨PY, inferInstance, PZ, inferInstance, b, σ, id, fun _ ↦ id, measurable_id,
    fun _ ↦ measurable_id, fun i ↦ by fin_cases i <;> simp [σ], hint, hpos⟩

private lemma integral_uniformOn_bool (f : Bool → ℝ) :
    ∫ b : Bool, f b ∂(uniformOn (Set.univ : Set Bool)) = (f true + f false) / 2 := by
  classical
  have h : (uniformOn (Set.univ : Set Bool)) =
      ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [uniformOn_univ, Measure.count_apply hs, Fintype.card_bool, add_apply, smul_apply,
      smul_apply, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
    simp only [smul_eq_mul, Set.indicator_apply, Pi.one_apply]
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · have hs_eq : s = {true, false} := by ext b; cases b <;> simp [ht, hf]
      simp only [hs_eq, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, ↓reduceIte,
        mul_one, Set.encard_pair (by decide : true ≠ false), ENat.toENNReal_ofNat, Nat.cast_ofNat]
      rw [ENNReal.div_self (by norm_num) (by norm_num), ENNReal.add_halves]
    · have hs_eq : s = {true} := by ext b; cases b <;> simp [ht, hf]
      simp [hs_eq]
    · have hs_eq : s = {false} := by ext b; cases b <;> simp [ht, hf]
      simp [hs_eq]
    · have hs_eq : s = ∅ := by ext b; cases b <;> simp [ht, hf]
      simp [hs_eq]
  rw [h, integral_add_measure (Integrable.smul_measure (integrable_dirac (by simp)) (by simp))
    (Integrable.smul_measure (integrable_dirac (by simp)) (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]; ring

/-- **Counterexample to replacing `F_{S|Y}⁻¹(U)` by `Y ∑ b_i + ∑ σ_i G_i⁻¹(U)` for
non-deterministic `Y`**: on `Bool × Bool × ℝ` with uniform Bernoulli factor `Y ∈ {0, 1}`,
antimonotonic unit idiosyncratic shocks `Z_0 = -Z_1 ∈ {-1, 1}`, and `b = ![-10, 19 / 2]`,
`MES_{1/2}(X_0, S) = 0 > -4 = MES_{1/2}(b_0 Y + σ_0 G_0⁻¹(U), Y ∑ b_i + ∑ σ_i G_i⁻¹(U))`. -/
theorem exists_abrm_nondeterministic_comonotone_sum_counterexample :
    ∃ (PY : Measure Bool) (_ : IsProbabilityMeasure PY) (PZ : Measure Bool)
      (_ : IsProbabilityMeasure PZ) (b σ : Fin 2 → ℝ) (Y : Bool → ℝ) (Z : Fin 2 → Bool → ℝ),
      (∀ i, 0 < σ i) ∧
      let Pext := (PY.prod PZ).prod unitUniformMeasure
      let Xext : Fin 2 → (Bool × Bool) × ℝ → ℝ := fun i ω ↦ abrmRisk b σ Y Z i ω.1.1 ω.1.2
      let Sext := aggRisk Xext; let Uext : (Bool × Bool) × ℝ → ℝ := Prod.snd
      let X0_com := fun ω : (Bool × Bool) × ℝ ↦
        b 0 * Y ω.1.1 + σ 0 * (PZ.map (Z 0)).quantile (Uext ω)
      let S_com := fun ω : (Bool × Bool) × ℝ ↦
        Y ω.1.1 * (∑ i : Fin 2, b i) + ∑ i : Fin 2, σ i * (PZ.map (Z i)).quantile (Uext ω)
      Pext (Sext ⁻¹' Set.Ioi (varRisk Pext (1 / 2) Sext)) ≠ 0 ∧
      Pext (S_com ⁻¹' Set.Ioi (varRisk Pext (1 / 2) S_com)) ≠ 0 ∧
      mesRisk Pext (1 / 2) X0_com S_com < mesRisk Pext (1 / 2) (Xext 0) Sext := by
  let PY : Measure Bool := uniformOn Set.univ; let PZ : Measure Bool := uniformOn Set.univ
  let b : Fin 2 → ℝ := ![-10, 19 / 2]; let σ : Fin 2 → ℝ := ![1, 1]
  let Y : Bool → ℝ := fun y ↦ if y then 1 else 0
  let Z : Fin 2 → Bool → ℝ := fun i z ↦
    if i = 0 then (if z then 1 else -1) else (if z then -1 else 1)
  refine ⟨PY, inferInstance, PZ, inferInstance, b, σ, Y, Z,
    fun i ↦ by fin_cases i <;> simp [σ], ?_⟩
  intro Pext Xext Sext Uext X0_com S_com
  have hint_Pext_mul : ∀ (g : Bool → Bool → ℝ) {A : Set ℝ}, MeasurableSet A →
      (∫ ω : (Bool × Bool) × ℝ, g ω.1.1 ω.1.2 * Set.indicator A (fun _ ↦ (1 : ℝ)) ω.2 ∂Pext) =
        ((g true true + g true false + g false true + g false false) / 4) *
          unitUniformMeasure.real A := fun g A hA ↦ by
    rw [integral_prod_mul (f := fun p : Bool × Bool ↦ g p.1 p.2)
      (g := fun u : ℝ ↦ Set.indicator A (fun _ ↦ (1 : ℝ)) u), integral_prod _ Integrable.of_finite]
    dsimp only [PY, PZ]; simp_rw [integral_uniformOn_bool]
    rw [show (fun _ : ℝ ↦ (1 : ℝ)) = 1 from rfl, integral_indicator_one hA]; ring
  have hrect_Pext : ∀ (pY : Bool → Bool) {A : Set ℝ}, MeasurableSet A →
      Pext.real {ω : (Bool × Bool) × ℝ | pY ω.1.1 = true ∧ ω.2 ∈ A} =
        ((if pY true then (1 : ℝ) else 0) + (if pY false then 1 else 0)) / 2 *
          unitUniformMeasure.real A := fun pY A hA ↦ by
    have hset : MeasurableSet {ω : (Bool × Bool) × ℝ | pY ω.1.1 = true ∧ ω.2 ∈ A} :=
      ((Set.Finite.measurableSet (Set.toFinite {y : Bool | pY y = true})).preimage
        (measurable_fst.comp measurable_fst)).inter (hA.preimage measurable_snd)
    have h0 : Pext.real {ω : (Bool × Bool) × ℝ | pY ω.1.1 = true ∧ ω.2 ∈ A} =
        ∫ ω, {ω : (Bool × Bool) × ℝ | pY ω.1.1 = true ∧ ω.2 ∈ A}.indicator 1 ω ∂Pext :=
      (integral_indicator_one hset).symm
    have h1 : (∫ ω, {ω : (Bool × Bool) × ℝ | pY ω.1.1 = true ∧ ω.2 ∈ A}.indicator 1 ω ∂Pext) =
        ∫ ω : (Bool × Bool) × ℝ,
          (if pY ω.1.1 then (1 : ℝ) else 0) * A.indicator (fun _ ↦ (1 : ℝ)) ω.2 ∂Pext :=
      integral_congr_ae (ae_of_all Pext fun ω ↦ by
        cases hp : pY ω.1.1 <;> by_cases ha : ω.2 ∈ A <;> simp [Set.indicator, hp, ha])
    rw [h0, h1, hint_Pext_mul (fun y _ ↦ if pY y then (1 : ℝ) else 0) hA]; ring
  have hIoi : unitUniformMeasure.real (Set.Ioi (1 / 2 : ℝ)) = 1 / 2 := by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_eq_real, measureReal_Iic_unitUniformMeasure]
    norm_num
  have hq_eq : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (x₀ : ℝ) {u : ℝ},
      u ∈ Set.Ioo (0 : ℝ) 1 → (∀ x < x₀, cdf ν x < u) → u ≤ cdf ν x₀ → ν.quantile u = x₀ :=
    fun ν _ x₀ u hu hlt hle ↦ le_antisymm ((Measure.quantile_le_iff ν hu.1 hu.2).mpr hle)
      (by
        by_contra! hlt_q
        exact (hlt _ hlt_q).not_ge ((Measure.quantile_le_iff ν hu.1 hu.2).mp le_rfl))
  let q : ℝ → ℝ := fun u ↦ if u ≤ 1 / 2 then -1 else 1
  have hq_meas : Measurable q := Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hquantile_Z : ∀ (i : Fin 2) {u : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 →
      (PZ.map (Z i)).quantile u = q u := by
    intro i u hu
    have hZi : Measurable (Z i) := measurable_of_countable _
    have _ : IsProbabilityMeasure (PZ.map (Z i)) :=
      (Measure.isProbabilityMeasure_map_iff hZi.aemeasurable).mpr inferInstance
    have hcdf_Z : ∀ x : ℝ, cdf (PZ.map (Z i)) x =
        ((if (-1 : ℝ) ≤ x then (1 : ℝ) else 0) + (if (1 : ℝ) ≤ x then 1 else 0)) / 2 := fun x ↦ by
      rw [cdf_eq_real, map_measureReal_apply hZi measurableSet_Iic,
        ← integral_indicator_one (μ := PZ) (measurableSet_Iic.preimage hZi)]
      have h1 : (∫ a, ((Z i) ⁻¹' Set.Iic x).indicator (1 : Bool → ℝ) a ∂PZ) =
          ∫ a, (fun z : Bool ↦ if Z i z ≤ x then (1 : ℝ) else 0) a ∂PZ :=
        integral_congr_ae (ae_of_all PZ fun z ↦ by simp [Set.indicator])
      rw [h1]
      dsimp only [PZ]
      rw [integral_uniformOn_bool]
      fin_cases i
      · simp [Z]; ring
      · simp [Z]
    rcases le_or_gt u (1 / 2) with hu1 | hu1
    · simp only [q, hu1, ↓reduceIte]
      exact hq_eq (PZ.map (Z i)) (-1) hu
        (fun x hx ↦ by rw [hcdf_Z x]; split_ifs <;> linarith [hu.1, hu.2])
        (by rw [hcdf_Z (-1)]; norm_num; exact hu1)
    · simp only [q, hu1.not_ge, ↓reduceIte]
      exact hq_eq (PZ.map (Z i)) 1 hu
        (fun x hx ↦ by rw [hcdf_Z x]; split_ifs <;> linarith [hu.1, hu.2])
        (by rw [hcdf_Z 1]; norm_num; exact hu.2.le)
  have hSext_eq : Sext = fun ω : (Bool × Bool) × ℝ ↦ if ω.1.1 then (-1 / 2 : ℝ) else 0 := by
    ext ⟨⟨y, z⟩, u⟩
    cases y <;> cases z <;>
      simp [Sext, aggRisk_apply, Fin.sum_univ_two, Xext, b, σ, Y, Z] <;> norm_num
  have hSext_meas : Measurable Sext := by
    rw [hSext_eq]
    exact Measurable.ite
      ((measurableSet_singleton true).preimage (measurable_fst.comp measurable_fst))
      measurable_const measurable_const
  have hprobS : IsProbabilityMeasure (Pext.map Sext) :=
    (Measure.isProbabilityMeasure_map_iff hSext_meas.aemeasurable).mpr inferInstance
  have hcdf_Sext : ∀ x : ℝ, cdf (Pext.map Sext) x =
      ((if (-1 / 2 : ℝ) ≤ x then (1 : ℝ) else 0) + (if (0 : ℝ) ≤ x then 1 else 0)) / 2 := fun x ↦ by
    have hpre : Sext ⁻¹' Set.Iic x = {ω : (Bool × Bool) × ℝ |
        decide ((if ω.1.1 then (-1 / 2 : ℝ) else 0) ≤ x) = true ∧ ω.2 ∈ Set.univ} := by
      ext ω; simp [hSext_eq]
    rw [Measure.cdf_map Pext Sext hSext_meas.aemeasurable, hpre,
      hrect_Pext (fun y ↦ decide ((if y then (-1 / 2 : ℝ) else 0) ≤ x)) MeasurableSet.univ,
      measureReal_def, measure_univ, ENNReal.toReal_one, mul_one]
    simp only [decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
  have hvar_Sext : varRisk Pext (1 / 2) Sext = -1 / 2 := by
    rw [varRisk_apply]
    exact hq_eq (Pext.map Sext) (-1 / 2) (by norm_num)
      (fun x hx ↦ by rw [hcdf_Sext x]; split_ifs <;> linarith)
      (by rw [hcdf_Sext (-1 / 2)]; norm_num)
  have hpre_Sext : Sext ⁻¹' Set.Ioi (varRisk Pext (1 / 2) Sext) =
      {ω : (Bool × Bool) × ℝ | (!ω.1.1) = true ∧ ω.2 ∈ Set.univ} := by
    rw [hvar_Sext, hSext_eq]; ext ⟨⟨y, z⟩, u⟩; cases y <;> norm_num
  have hreal_Sext : Pext.real (Sext ⁻¹' Set.Ioi (varRisk Pext (1 / 2) Sext)) = 1 / 2 := by
    rw [hpre_Sext, hrect_Pext (fun y ↦ !y) MeasurableSet.univ,
      measureReal_def, measure_univ, ENNReal.toReal_one]; norm_num
  have hpos_Sext : Pext (Sext ⁻¹' Set.Ioi (varRisk Pext (1 / 2) Sext)) ≠ 0 := fun h0 ↦ by
    have : Pext.real (Sext ⁻¹' Set.Ioi (varRisk Pext (1 / 2) Sext)) = 0 := by
      rw [measureReal_def, h0]; simp
    linarith
  have hmes_Sext : mesRisk Pext (1 / 2) (Xext 0) Sext = 0 := by
    rw [mesRisk_apply, ← varRisk_def, ProbabilityTheory.cond, integral_smul_measure,
      ENNReal.toReal_inv, ← measureReal_def, hreal_Sext, smul_eq_mul,
      ← integral_indicator (measurableSet_Ioi.preimage hSext_meas)]
    have h1 : (∫ ω : (Bool × Bool) × ℝ,
        (Sext ⁻¹' Set.Ioi (varRisk Pext (1 / 2) Sext)).indicator (Xext 0) ω ∂Pext) =
        ∫ ω : (Bool × Bool) × ℝ, (if ω.1.1 then (0 : ℝ) else Z 0 ω.1.2) *
          Set.indicator Set.univ (fun _ ↦ (1 : ℝ)) ω.2 ∂Pext :=
      integral_congr_ae (ae_of_all Pext fun ω ↦ by
        rw [hpre_Sext]; cases h : ω.1.1 <;> simp [Set.indicator, h, Xext, abrmRisk_apply, b, σ, Y])
    rw [h1, hint_Pext_mul (fun y z ↦ if y then (0 : ℝ) else Z 0 z) MeasurableSet.univ,
      measureReal_def, measure_univ, ENNReal.toReal_one, mul_one]; simp [Z]
  let X0_com' : (Bool × Bool) × ℝ → ℝ := fun ω ↦ -10 * Y ω.1.1 + q ω.2
  let S_com' : (Bool × Bool) × ℝ → ℝ := fun ω ↦ (-1 / 2) * Y ω.1.1 + 2 * q ω.2
  have hae_X0 : X0_com =ᵐ[Pext] X0_com' := by
    filter_upwards [ae_snd_Ioo_Pext] with ω hω
    simp only [X0_com, X0_com']; rw [hquantile_Z 0 hω]; norm_num [b, σ]
  have hae_S : S_com =ᵐ[Pext] S_com' := by
    filter_upwards [ae_snd_Ioo_Pext] with ω hω
    simp only [S_com, S_com', Fin.sum_univ_two]
    rw [hquantile_Z 0 hω, hquantile_Z 1 hω]; norm_num [b, σ]; ring
  have hY_meas : Measurable (fun ω : (Bool × Bool) × ℝ ↦ Y ω.1.1) :=
    (measurable_of_countable Y).comp (measurable_fst.comp measurable_fst)
  have hS_com_meas : Measurable S_com := by
    simp only [S_com, Fin.sum_univ_two]
    exact (hY_meas.mul measurable_const).add
      ((measurable_const.mul ((Measure.measurable_quantile _).comp measurable_snd)).add
        (measurable_const.mul ((Measure.measurable_quantile _).comp measurable_snd)))
  have hS_com'_meas : Measurable S_com' :=
    (hY_meas.const_mul _).add ((hq_meas.comp measurable_snd).const_mul _)
  have hmap_S : Pext.map S_com = Pext.map S_com' := Measure.map_congr hae_S
  have hprobS' : IsProbabilityMeasure (Pext.map S_com') :=
    (Measure.isProbabilityMeasure_map_iff hS_com'_meas.aemeasurable).mpr inferInstance
  have hcdf_S' : ∀ x : ℝ, cdf (Pext.map S_com') x =
      ((if (-5 / 2 : ℝ) ≤ x then (1 : ℝ) else 0) + (if (-2 : ℝ) ≤ x then 1 else 0) +
        (if (3 / 2 : ℝ) ≤ x then 1 else 0) + (if (2 : ℝ) ≤ x then 1 else 0)) / 4 := fun x ↦ by
    rw [Measure.cdf_map Pext S_com' hS_com'_meas.aemeasurable]
    let A1 : Set ((Bool × Bool) × ℝ) :=
      {ω | decide ((-1 / 2) * Y ω.1.1 - 2 ≤ x) = true ∧ ω.2 ∈ Set.Iic (1 / 2)}
    let A2 : Set ((Bool × Bool) × ℝ) :=
      {ω | decide ((-1 / 2) * Y ω.1.1 + 2 ≤ x) = true ∧ ω.2 ∈ Set.Ioi (1 / 2)}
    have hsplit : S_com' ⁻¹' Set.Iic x = A1 ∪ A2 := by
      ext ⟨⟨y, z⟩, u⟩
      simp only [A1, A2, Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_Ioi, decide_eq_true_eq, S_com', q]
      by_cases hu : u ≤ 1 / 2
      · simp only [hu, ↓reduceIte, not_lt.mpr hu, and_false, or_false, and_true]; ring_nf
      · have hu' : 1 / 2 < u := lt_of_not_ge hu; simp only [hu, ↓reduceIte, mul_one]
        exact ⟨fun h ↦ Or.inr ⟨h, hu'⟩, fun h ↦ h.elim (fun a ↦ False.elim a.2) And.left⟩
    have hdisj : Disjoint A1 A2 := Set.disjoint_left.mpr fun ω h1 h2 ↦
      (Set.mem_Ioi.mp (Set.mem_ofPred_eq.mp h2).2).not_ge
        (Set.mem_Iic.mp (Set.mem_ofPred_eq.mp h1).2)
    have hA2 : MeasurableSet A2 := by
      simp only [A2, decide_eq_true_eq]
      exact (measurableSet_le ((hY_meas.const_mul _).add_const _) measurable_const).inter
        (measurableSet_Ioi.preimage measurable_snd)
    rw [hsplit, measureReal_union hdisj hA2,
      hrect_Pext (fun y ↦ decide ((-1 / 2) * Y y - 2 ≤ x)) measurableSet_Iic,
      hrect_Pext (fun y ↦ decide ((-1 / 2) * Y y + 2 ≤ x)) measurableSet_Ioi,
      measureReal_Iic_unitUniformMeasure, hIoi]
    simp only [decide_eq_true_eq, Y, Bool.false_eq_true, ↓reduceIte]; norm_num; ring
  have hvar_S : varRisk Pext (1 / 2) S_com = -2 := by
    rw [varRisk_apply, hmap_S]
    exact hq_eq (Pext.map S_com') (-2) (by norm_num)
      (fun x hx ↦ by rw [hcdf_S' x]; split_ifs <;> linarith) (by rw [hcdf_S' (-2)]; norm_num)
  have hpre_S' : S_com' ⁻¹' Set.Ioi (-2) = {ω : (Bool × Bool) × ℝ | 1 / 2 < ω.2} := by
    ext ⟨⟨y, z⟩, u⟩; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq, S_com', q]
    by_cases hu : u ≤ 1 / 2
    · simp only [hu, ↓reduceIte, not_lt.mpr hu, iff_false, not_lt]
      cases y
      · simp [Y]
      · simp [Y]; norm_num
    · have hu' : 1 / 2 < u := lt_of_not_ge hu
      simp only [hu, ↓reduceIte, hu', iff_true]
      cases y
      · simp [Y]
      · simp [Y]; norm_num
  have hreal_S' : Pext.real (S_com' ⁻¹' Set.Ioi (-2)) = 1 / 2 := by
    rw [show S_com' ⁻¹' Set.Ioi (-2) =
        {ω : (Bool × Bool) × ℝ | (fun _ : Bool ↦ true) ω.1.1 = true ∧ ω.2 ∈ Set.Ioi (1 / 2)} from by
      ext ω; rw [hpre_S']; simp, hrect_Pext (fun _ ↦ true) measurableSet_Ioi, hIoi]; norm_num
  have hpos_S_com : Pext (S_com ⁻¹' Set.Ioi (varRisk Pext (1 / 2) S_com)) ≠ 0 := by
    rw [hvar_S, ← Measure.map_apply hS_com_meas measurableSet_Ioi, hmap_S,
      Measure.map_apply hS_com'_meas measurableSet_Ioi]
    intro h0
    have : Pext.real (S_com' ⁻¹' Set.Ioi (-2)) = 0 := by rw [measureReal_def, h0]; simp
    linarith
  have hmes_S' : mesRisk Pext (1 / 2) X0_com' S_com' = -4 := by
    have hvar_S' : rvValueAtRisk Pext (1 / 2) S_com' = -2 := by
      rw [rvValueAtRisk_apply, valueAtRisk_apply, ← hmap_S, ← varRisk_apply, hvar_S]
    rw [mesRisk_apply, hvar_S', ProbabilityTheory.cond, integral_smul_measure,
      ENNReal.toReal_inv, ← measureReal_def, hreal_S', smul_eq_mul,
      ← integral_indicator (measurableSet_Ioi.preimage hS_com'_meas)]
    have h1 : (∫ ω : (Bool × Bool) × ℝ,
        (S_com' ⁻¹' Set.Ioi (-2)).indicator X0_com' ω ∂Pext) =
        ∫ ω : (Bool × Bool) × ℝ, (-10 * Y ω.1.1 + 1) *
          Set.indicator (Set.Ioi (1 / 2)) (fun _ ↦ (1 : ℝ)) ω.2 ∂Pext :=
      integral_congr_ae (ae_of_all Pext fun ω ↦ by
        rw [hpre_S']
        by_cases hu : 1 / 2 < ω.2
        · simp only [Set.indicator, Set.mem_ofPred_eq, Set.mem_Ioi, X0_com', q, hu, hu.not_ge,
            ↓reduceIte, mul_one]
        · simp only [Set.indicator, Set.mem_ofPred_eq, Set.mem_Ioi, hu, ↓reduceIte, mul_zero])
    rw [h1, hint_Pext_mul (fun y _ ↦ -10 * Y y + 1) measurableSet_Ioi, hIoi]; norm_num [Y]
  have hmes_S_com : mesRisk Pext (1 / 2) X0_com S_com = -4 := by
    rw [mesRisk_congr_ae hae_X0 hae_S, hmes_S']
  rw [hmes_Sext, hmes_S_com]; exact ⟨hpos_Sext, hpos_S_com, by norm_num⟩

end Witnesses

end Papers.arxiv_2504_19953
