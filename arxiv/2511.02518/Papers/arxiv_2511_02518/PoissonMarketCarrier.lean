module

/-
Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulin Aubert, Etienne Chevalier, Vathana
   Ly Vath, "Option market making with hedging-induced market impact", arXiv:2511.02518 (v2),
   https://arxiv.org/abs/2511.02518, DOI: https://doi.org/10.1080/1350486X.2026.2671725.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02518.WellPosednessUpperBound
public import PaperLib.Probability.PointProcess.CountingIntensity.Uniqueness

import PaperLib.Probability.PointProcess.PoissonConfigMeasure
import PaperLib.Probability.PointProcess.PointConfiguration.MeasureBridge
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Poisson.Basic
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation

/-!
# Canonical Poisson Probability Space and Controlled-System Witness

Constructs a genuine unit-rate Poisson probability space lifting
`TauCeti.Probability.isPoissonRandomMeasure_poissonLaw` (`P = volume.poissonLaw` on `Measure ℝ`),
and instantiates `IsControlledMarketSystem` together with all standing assumptions
(Assumptions 2.1–2.6 and the repaired hypotheses of Proposition A.3 and Theorem 3.1) on that
space.

## Main declarations

- **Canonical unit-rate Poisson space**: `exists_pathwise_unit_poisson_space`.
- **Non-degenerate controlled-system & well-posedness witnesses**:
  `exists_controlledMarketSystem_witness`, `exists_wellPosed_bounds_witness`.

## Source correspondence

- `\label{DEF:admissible_strategies}` and `\label{TH:market_making_well_posedness_single}`
  (`main.tex`, `arXiv:2511.02518v2`, lines 398–415, 754–764).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_02518

section PoissonCarrier

private lemma poissonLaw_ae_infinite_jumps :
    let P : Measure (Measure ℝ) := (volume : Measure ℝ).poissonLaw
    ∀ᵐ ω ∂P, IsLocallyFiniteMeasure ω ∧ ω.IsIntegerValued ∧
      (∀ x, ω {x} ≤ 1) ∧ (∀ n : ℕ, countingJumpTime ω n ≠ ∞) := by
  let P : Measure (Measure ℝ) := (volume : Measure ℝ).poissonLaw
  have hprm : TauCeti.Probability.IsPoissonRandomMeasure P id (volume : Measure ℝ) :=
    TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (volume : Measure ℝ)
  have : IsProbabilityMeasure P := hprm.isProbabilityMeasure
  have hord := ae_isSimpleLocallyFiniteIntegerValued_poissonLaw (volume : Measure ℝ)
  have hinf : ∀ᵐ ω ∂P, ∀ n : ℕ, countingJumpTime ω n ≠ ∞ := by
    rw [ae_all_iff]
    intro n
    have hzero : P {ω : Measure ℝ | countingJumpTime ω n = ∞} = 0 := by
      rw [← nonpos_iff_eq_zero]
      refine le_of_tendsto_of_tendsto (b := atTop) tendsto_const_nhds ?_ ?_
        (f := fun _ : ℕ ↦ P {ω : Measure ℝ | countingJumpTime ω n = ∞})
        (g := fun M : ℕ ↦ ENNReal.ofReal (∑ k ∈ Finset.range (n + 1),
          Real.exp (-(M : ℝ)) * (M : ℝ) ^ k / (Nat.factorial k : ℝ)))
      · have h_term (k : ℕ) :
            Tendsto (fun M : ℕ ↦ Real.exp (-(M : ℝ)) * (M : ℝ) ^ k / (Nat.factorial k : ℝ))
              atTop (𝓝 0) := by
          have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
          have h2 : Tendsto (fun M : ℕ ↦ (M : ℝ) ^ k * Real.exp (-(M : ℝ))) atTop (𝓝 0) :=
            h1.comp tendsto_natCast_atTop_atTop
          simpa [div_eq_mul_inv, mul_comm, mul_assoc] using
            (h2.mul_const ((Nat.factorial k : ℝ)⁻¹))
        have hsum : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
            Real.exp (-(M : ℝ)) * (M : ℝ) ^ k / (Nat.factorial k : ℝ)) atTop (𝓝 0) := by
          have hind : ∀ s : Finset ℕ,
              Tendsto (fun M : ℕ ↦ ∑ k ∈ s,
                Real.exp (-(M : ℝ)) * (M : ℝ) ^ k / (Nat.factorial k : ℝ)) atTop (𝓝 0) := by
            intro s
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih =>
              simp_rw [Finset.sum_cons]
              simpa using (h_term a).add ih
          exact hind (Finset.range (n + 1))
        have hcomp := (ENNReal.continuous_ofReal.continuousAt (x := 0)).tendsto.comp hsum
        simpa [Function.comp_def] using hcomp
      · refine Filter.Eventually.of_forall fun M ↦ ?_
        have hfin_M : (volume : Measure ℝ) (Ioc (0 : ℝ) M) < ∞ := by simp
        have hsub : {ω : Measure ℝ | countingJumpTime ω n = ∞} ∩
            {ω : Measure ℝ | IsLocallyFiniteMeasure ω} ⊆
            {ω : Measure ℝ | ⌊(ω (Ioc (0 : ℝ) M)).toNNReal⌋₊ < n + 1} := by
          rintro ω ⟨htop, hlf⟩
          have : IsLocallyFiniteMeasure ω := hlf
          have hfinω : ∀ T ≥ 0, ω (Ioc 0 T) < ∞ := fun T _ ↦
            (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
          have hle_top : ¬ (countingJumpTime ω n ≤ ENNReal.ofReal (M : ℝ)) := by
            rw [htop]; exact not_le_of_gt ENNReal.ofReal_lt_top
          rw [countingJumpTime_le_ofReal_iff hfinω n (Nat.cast_nonneg M)] at hle_top
          have hlt_cast : ω (Ioc (0 : ℝ) M) < (↑(n + 1 : ℝ≥0) : ℝ≥0∞) := by
            simpa using lt_of_not_ge hle_top
          have hlt_nnreal : (ω (Ioc (0 : ℝ) M)).toNNReal < (n + 1 : ℝ≥0) :=
            ENNReal.toNNReal_lt_of_lt_coe hlt_cast
          exact (Nat.floor_lt NNReal.zero_le_coe).mpr (by exact_mod_cast hlt_nnreal)
        have hAE_lf : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure ω := hord.mono fun _ h ↦ h.1
        calc P {ω : Measure ℝ | countingJumpTime ω n = ∞}
            ≤ P {ω : Measure ℝ | ⌊(ω (Ioc (0 : ℝ) M)).toNNReal⌋₊ < n + 1} := by
              refine measure_mono_ae ?_
              filter_upwards [hAE_lf] with ω hlf htop
              exact hsub ⟨htop, hlf⟩
          _ = poissonMeasure ((volume (Ioc (0 : ℝ) M)).toNNReal)
                (Finset.range (n + 1) : Set ℕ) := by
              have hlaw := hprm.hasLaw_natFloor (A := Ioc (0 : ℝ) M) measurableSet_Ioc hfin_M
              have hmap := hlaw.map_eq
              have hmeas_f : Measurable (fun ω : Measure ℝ ↦
                  ⌊(ω (Ioc (0 : ℝ) M)).toNNReal⌋₊) := by
                exact Nat.measurable_floor.comp
                  ((Measure.measurable_coe measurableSet_Ioc).ennreal_toNNReal)
              rw [show {ω : Measure ℝ | ⌊(ω (Ioc (0 : ℝ) M)).toNNReal⌋₊ < n + 1} =
                  (fun ω : Measure ℝ ↦ ⌊(ω (Ioc (0 : ℝ) M)).toNNReal⌋₊) ⁻¹'
                    ↑(Finset.range (n + 1)) by
                  ext ω; simp]
              rw [← Measure.map_apply hmeas_f (Finset.measurableSet _)]
              exact congrArg (· ↑(Finset.range (n + 1))) hmap
          _ = ENNReal.ofReal (∑ k ∈ Finset.range (n + 1),
                Real.exp (-(M : ℝ)) * (M : ℝ) ^ k / (Nat.factorial k : ℝ)) := by
              have hvol : (volume (Ioc (0 : ℝ) M)).toNNReal = (M : ℝ≥0) := by
                simp [Real.volume_Ioc]
              rw [hvol]
              have hu : (↑(Finset.range (n + 1)) : Set ℕ) =
                  ⋃ k ∈ Finset.range (n + 1), ({k} : Set ℕ) := by
                ext x; simp
              rw [hu, measure_biUnion_finset
                (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij)
                (fun _ _ ↦ measurableSet_singleton _)]
              simp_rw [poissonMeasure_singleton]
              rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
              rfl
    exact ae_iff.mpr (by simpa [Classical.not_not] using hzero)
  change ∀ᵐ ω ∂P, _
  filter_upwards [hord, hinf] with ω ⟨h1, h2, h3⟩ h4
  exact ⟨h1, h2, h3, h4⟩

/-- Unit-rate Poisson space `(Ω, m, P, ℱ, N, τ)` with everywhere orderly jump sequence
`τ : ℕ → Ω → ℝ`, `0 < τ 0 ω`, `N s ω = seqCountingProcess τ s ω`, constant `(ℱ, P)`-stochastic
intensity `1`, `∀ t, Measurable[m] (N t)`, and `∀ n, Measurable[m] (τ n)`. -/
theorem exists_pathwise_unit_poisson_space :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (ℱ : Filtration ℝ m) (N : ℝ → Ω → ℝ) (τ : ℕ → Ω → ℝ),
      (∀ ω, IsOrderlyJumpSeq (fun n ↦ τ n ω)) ∧
      (∀ ω, 0 < τ 0 ω) ∧
      (∀ s ≥ 0, ∀ ω, N s ω = seqCountingProcess τ s ω) ∧
      IsStochasticIntensity ℱ P N (fun _ _ ↦ 1) ∧
      (∀ t : ℝ, Measurable[m] (N t)) ∧
      (∀ n : ℕ, Measurable[m] (τ n)) := by
  let Ω := Measure ℝ
  let m0 : MeasurableSpace Ω := inferInstance
  let P : Measure Ω := (volume : Measure ℝ).poissonLaw
  have hprm : TauCeti.Probability.IsPoissonRandomMeasure P id (volume : Measure ℝ) :=
    TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (volume : Measure ℝ)
  have hPprob : IsProbabilityMeasure P := hprm.isProbabilityMeasure
  have hnt : Nontrivial Ω := ⟨(0 : Measure ℝ), Measure.dirac 0, fun h ↦ by
    have h0 := congrArg (fun μ : Measure ℝ ↦ μ ({0} : Set ℝ)) h
    simp at h0⟩
  let ℱ0 : Filtration ℝ m0 := poissonRestrictionFiltration id
  have hwd : (volume : Measure ℝ).withDensity (fun _ : ℝ ↦ ENNReal.ofReal (1 : ℝ)) = volume := by
    simp
  have hint0 : IsStochasticIntensity ℱ0 P (fun t ω ↦ ω.real (Ioc 0 t)) (fun _ _ ↦ 1) := by
    have hp : TauCeti.Probability.IsPoissonRandomMeasure P id
        (volume.withDensity fun _ : ℝ ↦ ENNReal.ofReal (1 : ℝ)) := by
      rw [hwd]; exact hprm
    exact hp.isStochasticIntensity_withDensity (fun _ _ ↦ zero_le_one)
      (fun _ _ ↦ integrableOn_const measure_Ioc_lt_top.ne)
  let G : Set Ω := {ω : Ω | IsLocallyFiniteMeasure ω ∧ ω.IsIntegerValued ∧
    (∀ x, ω {x} ≤ 1) ∧ (∀ n : ℕ, countingJumpTime ω n ≠ ∞)}
  have hG_meas : MeasurableSet G := by
    have hS1 : MeasurableSet {ω : Measure ℝ | IsLocallyFiniteMeasure ω ∧ ω.IsIntegerValued ∧
        ∀ x, ω {x} ≤ 1} := measurableSet_isSimpleLocallyFiniteIntegerValued
    have hS2 : MeasurableSet {ω : Measure ℝ | ∀ n : ℕ, countingJumpTime ω n ≠ ∞} := by
      rw [show {ω : Measure ℝ | ∀ n : ℕ, countingJumpTime ω n ≠ ∞} =
          ⋂ n : ℕ, {ω : Measure ℝ | countingJumpTime ω n = ∞}ᶜ by ext ω; simp]
      exact MeasurableSet.iInter fun n ↦
        ((measurableSet_singleton (∞ : ℝ≥0∞)).preimage (measurable_countingJumpTime n)).compl
    have hG_eq : G = {ω : Measure ℝ | IsLocallyFiniteMeasure ω ∧ ω.IsIntegerValued ∧
        ∀ x, ω {x} ≤ 1} ∩ {ω : Measure ℝ | ∀ n : ℕ, countingJumpTime ω n ≠ ∞} := by
      ext ω
      exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2, h3⟩, h4⟩,
        fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
    rw [hG_eq]; exact hS1.inter hS2
  have hG_ae : ∀ᵐ ω ∂P, ω ∈ G := poissonLaw_ae_infinite_jumps
  classical
  let τ : ℕ → Ω → ℝ := fun n ω ↦
    if ω ∈ G then (countingJumpTime ω n).toReal else (n : ℝ) + 1
  let N : ℝ → Ω → ℝ := fun t ω ↦ seqCountingProcess τ t ω
  have hτ_ord (ω : Ω) : IsOrderlyJumpSeq (fun n ↦ τ n ω) := by
    rw [isOrderlyJumpSeq_iff]
    by_cases hω : ω ∈ G
    · have hτ_eq (n : ℕ) : τ n ω = (countingJumpTime ω n).toReal := by simp [τ, hω]
      rcases hω with ⟨hlf, hint, hsimp, hntop⟩
      have : IsLocallyFiniteMeasure ω := hlf
      have hfin : ∀ T ≥ 0, ω (Ioc 0 T) < ∞ := fun T _ ↦
        (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
      simp_rw [hτ_eq]
      have h0_pos : 0 < (countingJumpTime ω 0).toReal :=
        ENNReal.toReal_pos (countingJumpTime_pos hfin 0).ne' (hntop 0)
      have hstrict : StrictMono (fun n ↦ (countingJumpTime ω n).toReal) := by
        intro j k hjk
        exact ENNReal.toReal_strict_mono (hntop k)
          (countingJumpTime_strictMono_of_lt_top hint.restrict (fun x _ ↦ hsimp x)
            hfin hjk (hntop j))
      have htend : Tendsto (fun n ↦ (countingJumpTime ω n).toReal) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b
        rcases le_or_gt b 0 with hb | hb
        · exact ⟨0, fun n _ ↦ hb.trans (h0_pos.le.trans (hstrict.monotone (Nat.zero_le n)))⟩
        · obtain ⟨K, hK⟩ := exists_nat_gt (ω.real (Ioc 0 b))
          refine ⟨K, fun n hn ↦ ?_⟩
          by_contra! hle
          have hle_enn : countingJumpTime ω n ≤ ENNReal.ofReal b := by
            rw [← ENNReal.ofReal_toReal (hntop n)]
            exact ENNReal.ofReal_le_ofReal hle.le
          rw [countingJumpTime_le_ofReal_iff_measureReal hfin n hb.le] at hle_enn
          have hK_le : (K : ℝ) ≤ n := by exact_mod_cast hn
          linarith
      exact ⟨h0_pos.le, hstrict, htend⟩
    · have hτ_eq (n : ℕ) : τ n ω = (n : ℝ) + 1 := by simp [τ, hω]
      simp_rw [hτ_eq]
      exact ⟨by norm_num, fun j k hjk ↦ by linarith [show (j : ℝ) < k by exact_mod_cast hjk],
        tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop⟩
  have hτ0 (ω : Ω) : 0 < τ 0 ω := by
    by_cases hω : ω ∈ G
    · have : IsLocallyFiniteMeasure ω := hω.1
      have hfin : ∀ T ≥ 0, ω (Ioc 0 T) < ∞ := fun T _ ↦
        (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
      have hτ0_eq : τ 0 ω = (countingJumpTime ω 0).toReal := by simp [τ, hω]
      rw [hτ0_eq]
      exact ENNReal.toReal_pos (countingJumpTime_pos hfin 0).ne' (hω.2.2.2 0)
    · have hτ0_eq : τ 0 ω = (0 : ℝ) + 1 := by simp [τ, hω]
      rw [hτ0_eq]; norm_num
  have hτ_meas (n : ℕ) : Measurable[m0] (τ n) :=
    ((measurable_countingJumpTime n).ennreal_toReal).ite hG_meas measurable_const
  have hN_meas (t : ℝ) : Measurable[m0] (N t) := by
    refine measurable_of_tendsto_metrizable'
      (f := fun M ω ↦ ∑ n ∈ Finset.range M, if τ n ω ≤ t then (1 : ℝ) else 0)
      atTop (fun M ↦ Finset.measurable_sum _ fun n _ ↦ ?_) (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    · exact Measurable.ite (measurableSet_le (hτ_meas n) measurable_const)
        measurable_const measurable_const
    · obtain ⟨M, hM⟩ := (hτ_ord ω).exists_forall_gt t
      exact tendsto_atTop_of_eventually_const (i₀ := M) fun K hK ↦
        (seqCountingProcess_eq_sum_range_of_gt fun n hn ↦ hM n (hK.trans hn)).symm
  have hN_eq (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ ω ∂P, N t ω = ω.real (Ioc 0 t) := by
    filter_upwards [hG_ae] with ω hω
    have : IsLocallyFiniteMeasure ω := hω.1
    have hfin : ∀ T ≥ 0, ω (Ioc 0 T) < ∞ := fun T _ ↦
      (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
    rw [show N t ω = seqCountingProcess τ t ω from rfl,
      seqCountingProcess_eq_epochCount (hτ_ord ω) t]
    obtain ⟨m, hm⟩ := hω.2.1.exists_eq_natCast measurableSet_Ioc (hfin t ht)
    have hreal_m : ω.real (Ioc 0 t) = m := by
      rw [measureReal_def, hm, ENNReal.toReal_natCast]
    rw [hreal_m]
    congr 1
    apply le_antisymm
    · by_contra! hgt
      have hle_m : m + 1 ≤ epochCount (fun n ↦ τ n ω) t := hgt
      rw [add_one_le_epochCount_iff (hτ_ord ω) m t] at hle_m
      have hτm : τ m ω = (countingJumpTime ω m).toReal := by simp [τ, hω]
      rw [hτm] at hle_m
      have hle_enn : countingJumpTime ω m ≤ ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_toReal (hω.2.2.2 m)]
        exact ENNReal.ofReal_le_ofReal hle_m
      rw [countingJumpTime_le_ofReal_iff hfin m ht, hm] at hle_enn
      have : m + 1 ≤ m := by exact_mod_cast hle_enn
      omega
    · rcases eq_or_ne m 0 with rfl | hm0
      · exact Nat.zero_le _
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        rw [add_one_le_epochCount_iff (hτ_ord ω) k t]
        have hτk : τ k ω = (countingJumpTime ω k).toReal := by simp [τ, hω]
        rw [hτk]
        have hle_enn : countingJumpTime ω k ≤ ENNReal.ofReal t := by
          rw [countingJumpTime_le_ofReal_iff hfin k ht, hm]; exact_mod_cast le_rfl
        exact ENNReal.toReal_le_of_le_ofReal ht hle_enn
  have hN_ae (t : ℝ) : N t =ᵐ[P] fun ω ↦ ω.real (Ioc 0 t) := by
    by_cases ht : 0 ≤ t
    · exact hN_eq t ht
    · refine ae_of_all P fun ω ↦ ?_
      dsimp only
      rw [show N t ω = seqCountingProcess τ t ω from rfl,
        seqCountingProcess_eq_epochCount (hτ_ord ω) t,
        Ioc_eq_empty (not_lt.mpr (not_le.mp ht).le)]
      have hlt : t < τ 0 ω := (not_le.mp ht).trans_le (hτ0 ω).le
      rw [(epochCount_eq_zero_iff (hτ_ord ω) t).mpr hlt, Nat.cast_zero, measureReal_empty]
  let ℱ : Filtration ℝ m0 := ℱ0.ambientNullAugmentation P
  have hN_adap : Adapted ℱ N :=
    (adapted_measureReal_Ioc_poissonRestrictionFiltration measurable_id)
      |>.ambientNullAugmentation_of_ae_eq hN_meas fun t ↦ (hN_ae t).symm
  have hint_adap : Adapted ℱ (integratedIntensity fun (_ : ℝ) (_ : Ω) ↦ (1 : ℝ)) :=
    fun t ↦ (hint0.adapted_integratedIntensity t).mono (ℱ0.le_ambientNullAugmentation P t) le_rfl
  have hcomp_ae (t : ℝ) :
      compensatedCount N (fun _ _ ↦ 1) t =ᵐ[P]
        compensatedCount (fun u (ω : Ω) ↦ ω.real (Ioc 0 u)) (fun _ _ ↦ 1) t := by
    filter_upwards [hN_ae t] with ω hω
    simp only [compensatedCount_apply, hω]
  have hmart : Martingale (compensatedCount N (fun _ _ ↦ 1)) ℱ P := by
    refine ⟨?_, fun s t hst ↦ ?_⟩
    · intro t
      exact (hN_adap t).stronglyMeasurable.sub (hint_adap t).stronglyMeasurable
    · have h0_mart := hint0.martingale_compensatedCount
      calc P[compensatedCount N (fun _ _ ↦ 1) t | ℱ s]
          =ᵐ[P] P[compensatedCount (fun u (ω : Ω) ↦ ω.real (Ioc 0 u)) (fun _ _ ↦ 1) t | ℱ s] :=
            condExp_congr_ae (hcomp_ae t)
        _ =ᵐ[P] P[compensatedCount (fun u (ω : Ω) ↦ ω.real (Ioc 0 u)) (fun _ _ ↦ 1) t | ℱ0 s] :=
            TauCeti.MeasureTheory.condExp_ae_eq_of_forall_exists_ae_eq
              (ℱ0.le_ambientNullAugmentation P s) (ℱ.le s) fun u hu ↦
                ((ℱ0.measurableSet_ambientNullAugmentation_iff P s u).mp hu).2
        _ =ᵐ[P] compensatedCount (fun u (ω : Ω) ↦ ω.real (Ioc 0 u)) (fun _ _ ↦ 1) s :=
            h0_mart.condExp_ae_eq hst
        _ =ᵐ[P] compensatedCount N (fun _ _ ↦ 1) s := (hcomp_ae s).symm
  have hint : IsStochasticIntensity ℱ P N (fun _ _ ↦ 1) := by
    rw [isStochasticIntensity_iff]
    exact ⟨fun _ _ _ ↦ zero_le_one, fun _ _ _ ↦ integrableOn_const measure_Ioc_lt_top.ne,
      hint_adap, hint0.integrable_integratedIntensity, hmart⟩
  exact ⟨Ω, m0, hnt, P, hPprob, ℱ, N, τ, hτ_ord, hτ0, fun _ _ _ ↦ rfl, hint, hN_meas, hτ_meas⟩

end PoissonCarrier

section ControlledSystemWitness

/-- **Non-vacuity witness for `IsControlledMarketSystem` on genuinely coupled trajectories**:
On the unit-rate Poisson space `(Ω, m, μ, ℱ)` from `exists_pathwise_unit_poisson_space`, with
linear order book `(linearDensityBid 1 (1 / 2), linearDensityAsk 1 (1 / 2))`, call payoff
`ProbabilityTheory.callPayoff 2`, `η = 1`, nontrivial exogenous Poisson marks
`markMinus = markPlus = 1 / 2` driving `(P, D, S)` explicitly via `coupledState*`, `i = 1`, and
`e = ⟨2, 0, 1, 1, 1⟩`, the passive strategy `passiveNoImpulseStrategy Ω 0` belongs to
`boundedMomentAdmissibleSet` and satisfies the non-oracle `IsControlledMarketSystem` together with
all standing assumptions (Assumptions 2.1–2.6). -/
theorem exists_controlledMarketSystem_witness :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (ℱ : Filtration ℝ m),
      let fB := linearDensityBid 1 (1 / 2)
      let fA := linearDensityAsk 1 (1 / 2)
      let φ := ProbabilityTheory.callPayoff 2
      let b : ℝ → MarketState → ℝ := fun _ _ ↦ 1
      let lamB : ℝ → ℝ → ℝ → MarketState → ℝ := fun _ _ _ _ ↦ 1
      let lamA : ℝ → ℝ → ℝ → MarketState → ℝ := fun _ α _ _ ↦ if α ≤ 1 then 1 else 0
      let g : ℝ → ℝ → ℤ → MarketState → ℝ := fun _ q _ _ ↦ (1 / 100) * q ^ 2
      let h : ℝ → ℝ → ℤ → MarketState → ℝ := fun _ _ i _ ↦ (1 / 100) * (i : ℝ) ^ 2
      let e : MarketState := ⟨2, 0, 1, 1, 1⟩
      ∃ (P D S lamMinus lamPlus NMinus NPlus Nb Na : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
        (τMinus τPlus markMinus markPlus τb τa : OptionUnderlyingStrategy Ω → ℕ → Ω → ℝ),
        let γ0 := passiveNoImpulseStrategy Ω 0
        IsAdmissibleOrderBook fB fA (1 / 2) (1 / 2) ∧
        IsSubcriticalHawkes 1 0 1 0 ∧
        IsLinearGrowthRefPrice b 1 1 ∧
        IsAdmissibleOptionIntensities lamB lamA b 1 1 1 2 ∧
        IsLinearGrowthPayoff φ 2 ∧
        IsQuadraticGrowthPenalty g 1 (1 / 100) ∧
        IsQuadraticGrowthPenalty h 1 (1 / 100) ∧
        γ0 ∈ boundedMomentAdmissibleSet ℱ μ fB fA 1 e.p e.s 0 1 1 ∧
        IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
          1 0 1 1 0 1 (1 / 2) (1 / 2) 1 1 (1 / 2) 1 0 0 1 0 1 e
          P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa γ0 := by
  classical
  obtain ⟨Ω, m, hnt, μ, hprob, ℱ, N, τ, hτ_ord, hτ0, hN_count, hN_int, _, hτ_meas⟩ :=
    exists_pathwise_unit_poisson_space
  refine ⟨Ω, m, hnt, μ, hprob, ℱ, ?_⟩
  dsimp only
  let fB := linearDensityBid 1 (1 / 2)
  let fA := linearDensityAsk 1 (1 / 2)
  let φ := ProbabilityTheory.callPayoff 2
  let b : ℝ → MarketState → ℝ := fun _ _ ↦ 1
  let lamB : ℝ → ℝ → ℝ → MarketState → ℝ := fun _ _ _ _ ↦ 1
  let lamA : ℝ → ℝ → ℝ → MarketState → ℝ := fun _ α _ _ ↦ if α ≤ 1 then 1 else 0
  let g : ℝ → ℝ → ℤ → MarketState → ℝ := fun _ q _ _ ↦ (1 / 100) * q ^ 2
  let h : ℝ → ℝ → ℤ → MarketState → ℝ := fun _ _ i _ ↦ (1 / 100) * (i : ℝ) ^ 2
  let e : MarketState := ⟨2, 0, 1, 1, 1⟩
  let γ0 := passiveNoImpulseStrategy Ω 0
  let h_ex : ∀ ω, ∃ M, ∀ k ≥ M, (1 : ℝ) < τ k ω := fun ω ↦ (hτ_ord ω).exists_forall_gt 1
  let P_sys (γ : OptionUnderlyingStrategy Ω) (u : ℝ) (ω : Ω) : ℝ :=
    if hst : (∀ ω', ∃ M, ∀ k ≥ M, (1 : WithTop ℝ) < γ.sellTimes k ω') ∧
        (∀ ω', ∃ M, ∀ j ≥ M, (1 : WithTop ℝ) < γ.buyTimes j ω') then
      coupledStateP fB fA 1 1 (1 / 2) 1 1 e τ τ (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2)
        γ h_ex h_ex hst.1 hst.2 u ω
    else 2
  let D_sys (γ : OptionUnderlyingStrategy Ω) (u : ℝ) (ω : Ω) : ℝ :=
    if hst : (∀ ω', ∃ M, ∀ k ≥ M, (1 : WithTop ℝ) < γ.sellTimes k ω') ∧
        (∀ ω', ∃ M, ∀ j ≥ M, (1 : WithTop ℝ) < γ.buyTimes j ω') then
      coupledStateD fB fA 1 1 (1 / 2) 1 1 e τ τ (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2)
        γ h_ex h_ex hst.1 hst.2 u ω
    else 0
  let S_sys (γ : OptionUnderlyingStrategy Ω) (u : ℝ) (ω : Ω) : ℝ :=
    if hst : (∀ ω', ∃ M, ∀ k ≥ M, (1 : WithTop ℝ) < γ.sellTimes k ω') ∧
        (∀ ω', ∃ M, ∀ j ≥ M, (1 : WithTop ℝ) < γ.buyTimes j ω') then
      coupledStateS fB fA 1 1 (1 / 2) 1 1 e τ τ (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2)
        γ h_ex h_ex hst.1 hst.2 u ω
    else 1
  let lamM_sys (_ : OptionUnderlyingStrategy Ω) (_ : ℝ) (_ : Ω) : ℝ := 1
  let lamP_sys (_ : OptionUnderlyingStrategy Ω) (_ : ℝ) (_ : Ω) : ℝ := 1
  let NM_sys (_ : OptionUnderlyingStrategy Ω) : ℝ → Ω → ℝ := N
  let NP_sys (_ : OptionUnderlyingStrategy Ω) : ℝ → Ω → ℝ := N
  let Nb_sys (_ : OptionUnderlyingStrategy Ω) : ℝ → Ω → ℝ := N
  let Na_sys (_ : OptionUnderlyingStrategy Ω) : ℝ → Ω → ℝ := N
  let τM_sys (_ : OptionUnderlyingStrategy Ω) : ℕ → Ω → ℝ := τ
  let τP_sys (_ : OptionUnderlyingStrategy Ω) : ℕ → Ω → ℝ := τ
  let markM_sys (_ : OptionUnderlyingStrategy Ω) (_ : ℕ) (_ : Ω) : ℝ := 1 / 2
  let markP_sys (_ : OptionUnderlyingStrategy Ω) (_ : ℕ) (_ : Ω) : ℝ := 1 / 2
  let τb_sys (_ : OptionUnderlyingStrategy Ω) : ℕ → Ω → ℝ := τ
  let τa_sys (_ : OptionUnderlyingStrategy Ω) : ℕ → Ω → ℝ := τ
  refine ⟨P_sys, D_sys, S_sys, lamM_sys, lamP_sys, NM_sys, NP_sys, Nb_sys, Na_sys,
    τM_sys, τP_sys, markM_sys, markP_sys, τb_sys, τa_sys, ?_⟩
  have hbook : IsAdmissibleOrderBook fB fA (1 / 2) (1 / 2) :=
    isAdmissibleOrderBook_linearDensity (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hHawkes : IsSubcriticalHawkes 1 0 1 0 := by rw [isSubcriticalHawkes_iff]; norm_num
  have hb : IsLinearGrowthRefPrice b 1 1 := by
    rw [isLinearGrowthRefPrice_iff]
    refine ⟨by norm_num, fun _ _ e' _ ↦ ⟨by norm_num, ?_⟩⟩
    linarith [e'.l1Norm_nonneg]
  have hlam : IsAdmissibleOptionIntensities lamB lamA b 1 1 1 2 := by
    rw [isAdmissibleOptionIntensities_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, fun _ _ α _ _ _ e' _ ↦ ?_⟩
    dsimp only [lamB, lamA, b]
    by_cases hα1 : α ≤ 1
    · simp only [hα1, ↓reduceIte]
      refine ⟨by norm_num, le_rfl, by norm_num, le_rfl, ?_⟩
      linarith [e'.l1Norm_nonneg]
    · simp only [hα1, ↓reduceIte]
      refine ⟨by norm_num, le_rfl, le_rfl, by norm_num, ?_⟩
      linarith [e'.l1Norm_nonneg]
  have hφ : IsLinearGrowthPayoff φ 2 := by
    have hcall := isLinearGrowthPayoff_callPayoff 2
    have hmax : max (1 : ℝ) |(2 : ℝ)| = 2 := by norm_num
    rwa [hmax] at hcall
  have hg : IsQuadraticGrowthPenalty g 1 (1 / 100) := by
    rw [isQuadraticGrowthPenalty_iff]
    refine ⟨by norm_num, fun _ _ q' i' e' ↦ ⟨by positivity, ?_⟩⟩
    dsimp only [g]; linarith [sq_nonneg (i' : ℝ), e'.sqNorm_nonneg]
  have hh : IsQuadraticGrowthPenalty h 1 (1 / 100) := by
    rw [isQuadraticGrowthPenalty_iff]
    refine ⟨by norm_num, fun _ _ q' i' e' ↦ ⟨by positivity, ?_⟩⟩
    dsimp only [h]; linarith [sq_nonneg q', e'.sqNorm_nonneg]
  have htotA : totalLiquidityAsk fA = 1 / 2 := by
    rw [totalLiquidityAsk_linearDensityAsk (by norm_num)]; norm_num
  have hmem : γ0 ∈ boundedMomentAdmissibleSet ℱ μ fB fA 1 e.p e.s 0 1 1 :=
    passiveNoImpulseStrategy_mem_boundedMomentAdmissibleSet le_rfl
      (cumLiquidityBid_nonneg hbook.integrable _)
      (by rw [htotA]; norm_num) (by rw [htotA]; norm_num) (by norm_num) (by norm_num)
  have h_stM0 : ∀ ω', ∃ M, ∀ k ≥ M, (1 : WithTop ℝ) < γ0.sellTimes k ω' :=
    fun _ ↦ ⟨0, fun _ _ ↦ by
      dsimp only [γ0]; rw [passiveNoImpulseStrategy_sellTimes]; exact WithTop.coe_lt_top _⟩
  have h_stP0 : ∀ ω', ∃ M, ∀ j ≥ M, (1 : WithTop ℝ) < γ0.buyTimes j ω' :=
    fun _ ↦ ⟨0, fun _ _ ↦ by
      dsimp only [γ0]; rw [passiveNoImpulseStrategy_buyTimes]; exact WithTop.coe_lt_top _⟩
  have hP0_eq : P_sys γ0 = coupledStateP fB fA 1 1 (1 / 2) 1 1 e τ τ
      (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ0 h_ex h_ex h_stM0 h_stP0 := by
    ext u ω; dsimp only [P_sys]; split_ifs with h
    · rfl
    · exact absurd ⟨h_stM0, h_stP0⟩ h
  have hD0_eq : D_sys γ0 = coupledStateD fB fA 1 1 (1 / 2) 1 1 e τ τ
      (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ0 h_ex h_ex h_stM0 h_stP0 := by
    ext u ω; dsimp only [D_sys]; split_ifs with h
    · rfl
    · exact absurd ⟨h_stM0, h_stP0⟩ h
  have hS0_eq : S_sys γ0 = coupledStateS fB fA 1 1 (1 / 2) 1 1 e τ τ
      (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ0 h_ex h_ex h_stM0 h_stP0 := by
    ext u ω; dsimp only [S_sys]; split_ifs with h
    · rfl
    · exact absurd ⟨h_stM0, h_stP0⟩ h
  have hst_top : IsStoppingTime ℱ (fun _ : Ω ↦ (⊤ : WithTop ℝ)) := by
    intro t
    by_cases hle : (⊤ : WithTop ℝ) ≤ (t : WithTop ℝ)
    · exact absurd (WithTop.coe_lt_top t) (not_lt_of_ge hle)
    · convert @MeasurableSet.empty Ω (ℱ t) using 1; ext ω; simp [hle]
  have htraj : IsControlledStateTrajectory ℱ μ fB fA 1 0 1 1 0 1 (1 / 2) (1 / 2) 1 1 (1 / 2)
      1 1 e (P_sys γ0) (D_sys γ0) (S_sys γ0) (lamM_sys γ0) (lamP_sys γ0)
      (NM_sys γ0) (NP_sys γ0) (τM_sys γ0) (τP_sys γ0) (markM_sys γ0) (markP_sys γ0) γ0 :=
    { init_valid := by rw [MarketState.isDomainValid_iff]; norm_num
      spread_init := by norm_num
      hbook := hbook
      hη := by norm_num
      int_minus := hN_int
      int_plus := hN_int
      orderly_minus := hτ_ord
      pos_minus := hτ0
      count_minus := hN_count
      meas_minus := fun k ↦ ⟨hτ_meas k, measurable_const⟩
      orderly_plus := hτ_ord
      pos_plus := hτ0
      count_plus := hN_count
      meas_plus := fun l ↦ ⟨hτ_meas l, measurable_const⟩
      hsell_st := fun k ↦
        ⟨(show γ0.sellTimes k = fun _ ↦ ⊤ from funext fun _ ↦ by
            simp [γ0]).symm ▸ hst_top,
         (show γ0.sellSizes k = fun _ ↦ 0 from funext fun _ ↦
            passiveNoImpulseStrategy_sellSizes Ω 0 k _).symm ▸
          @measurable_const ℝ Ω _ _ 0⟩
      hbuy_st := fun j ↦
        ⟨(show γ0.buyTimes j = fun _ ↦ ⊤ from funext fun _ ↦ by
            simp [γ0]).symm ▸ hst_top,
         (show γ0.buySizes j = fun _ ↦ 0 from funext fun _ ↦
            passiveNoImpulseStrategy_buySizes Ω 0 j _).symm ▸
          @measurable_const ℝ Ω _ _ 0⟩
      strat_pos := ⟨fun k ω ↦ by simp [γ0], fun j ω ↦ by simp [γ0]⟩
      h_stM := h_stM0
      h_stP := h_stP0
      lam_rightContinuous := fun _ _ _ ↦ ⟨continuousWithinAt_const, continuousWithinAt_const⟩
      sde_minus := fun ω s hs ↦ by
        dsimp only [lamM_sys, e]
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hs.1]; ring
      sde_plus := fun ω s hs ↦ by
        dsimp only [lamP_sys, e]
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hs.1]; ring
      P_eq := hP0_eq
      D_eq := hD0_eq
      S_eq := hS0_eq }
  have hinv_anchor : IsPostJumpAnchorInvariant 1 1 (1 / 2) 1 (P_sys γ0) (D_sys γ0) (S_sys γ0) := by
    rw [hP0_eq, hD0_eq, hS0_eq]
    exact coupledState_isPostJumpAnchorInvariant_of_eta_one hbook zero_le_one zero_le_one
      (by rw [bestBid_apply]; norm_num) le_rfl (by norm_num) τ τ
      (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ0 h_ex h_ex h_stM0 h_stP0
  have hlamB_m : Measurable (fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
      lamB z.1 z.2.1 z.2.2.1
        ⟨z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2⟩) :=
    measurable_const
  have hlamA_m : Measurable (fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
      lamA z.1 z.2.1 z.2.2.1
        ⟨z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2⟩) :=
    Measurable.ite (measurableSet_le (measurable_fst.comp measurable_snd) measurable_const)
      measurable_const measurable_const
  have hg_m : Measurable (fun z : ℝ × ℝ × ℤ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
      g z.1 z.2.1 z.2.2.1
        ⟨z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2⟩) :=
    measurable_const.mul ((measurable_fst.comp measurable_snd).pow_const 2)
  have hh_m : Measurable (fun z : ℝ × ℝ × ℤ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
      h z.1 z.2.1 z.2.2.1
        ⟨z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2⟩) :=
    measurable_const.mul (((measurable_of_countable (f := fun n : ℤ ↦ (n : ℝ))).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).pow_const 2)
  have hsys : IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
      1 0 1 1 0 1 (1 / 2) (1 / 2) 1 1 (1 / 2) 1 0 0 1 0 1 e
      P_sys D_sys S_sys lamM_sys lamP_sys NM_sys NP_sys Nb_sys Na_sys
      τM_sys τP_sys markM_sys markP_sys τb_sys τa_sys γ0 :=
    { state_traj := htraj
      anchor_inv := hinv_anchor
      int_opt_bid := hN_int
      int_opt_ask := by
        have heq : (fun u (ω : Ω) ↦ lamA u (γ0.alpha u ω) (γ0.beta u ω)
            (marketStateProcess (P_sys γ0) (D_sys γ0) (S_sys γ0) (lamM_sys γ0)
              (lamP_sys γ0) u ω)) = fun _ _ ↦ 1 := by
          ext u ω; simp [γ0, lamA]
        rw [heq]; exact hN_int
      orderly_opt_bid := hτ_ord
      pos_opt_bid := hτ0
      count_opt_bid := hN_count
      orderly_opt_ask := hτ_ord
      pos_opt_ask := hτ0
      count_opt_ask := hN_count
      phi_measurable := by
        rw [show φ = ProbabilityTheory.callPayoff 2 from rfl, ProbabilityTheory.callPayoff_def]
        exact (continuous_id.sub continuous_const).measurable.max measurable_const
      lamB_measurable := hlamB_m
      lamA_measurable := hlamA_m
      g_measurable := hg_m
      h_measurable := hh_m }
  exact ⟨hbook, hHawkes, hb, hlam, hφ, hg, hh, hmem, hsys⟩

/-- **Well-posedness witness across `q = 0` and large long inventory `q = 1 > Φ_A(+∞) = 1 / 2`**:
Instantiates `valueFunction_wellPosed_bounds` (Theorem 3.1) on the canonical unit-rate Poisson
carrier with genuinely coupled `coupledState*` dynamics (`η = 1`, exogenous marks `1 / 2`), showing
that `controlledBoundedAdmissibleSet` is nonempty, `reducedValueFun` and `fullValueFun` are both
`BddAbove` and satisfy two-sided quadratic growth bounds, and `fullValueFun = x + reducedValueFun`
even when `q > totalLiquidityAsk fA`. -/
theorem exists_wellPosed_bounds_witness :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (ℱ : Filtration ℝ m),
      let fB := linearDensityBid 1 (1 / 2)
      let fA := linearDensityAsk 1 (1 / 2)
      let φ := ProbabilityTheory.callPayoff 2
      let lamB : ℝ → ℝ → ℝ → MarketState → ℝ := fun _ _ _ _ ↦ 1
      let lamA : ℝ → ℝ → ℝ → MarketState → ℝ := fun _ α _ _ ↦ if α ≤ 1 then 1 else 0
      let g : ℝ → ℝ → ℤ → MarketState → ℝ := fun _ q _ _ ↦ (1 / 100) * q ^ 2
      let h : ℝ → ℝ → ℤ → MarketState → ℝ := fun _ _ i _ ↦ (1 / 100) * (i : ℝ) ^ 2
      let e : MarketState := ⟨2, 0, 1, 1, 1⟩
      ∃ (P D S lamMinus lamPlus NMinus NPlus Nb Na : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
        (τMinus τPlus markMinus markPlus τb τa : OptionUnderlyingStrategy Ω → ℕ → Ω → ℝ)
        (C_minus C_plus : ℝ),
        0 < C_minus ∧ 0 < C_plus ∧
        totalLiquidityAsk fA < (1 : ℝ) ∧
        ∀ (x : ℝ) (q : ℝ), q = 0 ∨ q = 1 →
          let 𝒜 := controlledBoundedAdmissibleSet ℱ μ fB fA φ lamB lamA g h
            1 0 1 1 0 1 (1 / 2) (1 / 2) 1 1 (1 / 2) 1 0 0 1 q 1 e 1 1
            P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa
          let E := fun γ' ↦ marketStateProcess (P γ') (D γ') (S γ') (lamMinus γ') (lamPlus γ')
          𝒜.Nonempty ∧
          -C_minus * (1 + q ^ 2 + (1 : ℝ) ^ 2 + e.sqNorm) ≤
            reducedValueFun μ fB fA φ lamB lamA g h 0 q 1 P S E Nb Na 𝒜 0 1 ∧
          reducedValueFun μ fB fA φ lamB lamA g h 0 q 1 P S E Nb Na 𝒜 0 1 ≤
            C_plus * (1 + (1 : ℝ) ^ 2 + e.sqNorm) ∧
          fullValueFun μ fB fA φ g h x 0 q 1 τb τa P S E Nb Na 𝒜 0 1 =
            x + reducedValueFun μ fB fA φ lamB lamA g h 0 q 1 P S E Nb Na 𝒜 0 1 := by
  classical
  obtain ⟨Ω, m, hnt, μ, hprob, ℱ, P, D, S, lamM, lamP, NM, NP, Nb, Na,
    τM, τP, mM, mP, τb, τa, hbook, hHawkes, hb, hlam, hφ, hg, hh, _, hsys0⟩ :=
    exists_controlledMarketSystem_witness
  let fB := linearDensityBid 1 (1 / 2)
  let fA := linearDensityAsk 1 (1 / 2)
  let φ := ProbabilityTheory.callPayoff 2
  let lamB : ℝ → ℝ → ℝ → MarketState → ℝ := fun _ _ _ _ ↦ 1
  let lamA : ℝ → ℝ → ℝ → MarketState → ℝ := fun _ α _ _ ↦ if α ≤ 1 then 1 else 0
  let g : ℝ → ℝ → ℤ → MarketState → ℝ := fun _ q _ _ ↦ (1 / 100) * q ^ 2
  let h : ℝ → ℝ → ℤ → MarketState → ℝ := fun _ _ i _ ↦ (1 / 100) * (i : ℝ) ^ 2
  let e : MarketState := ⟨2, 0, 1, 1, 1⟩
  obtain ⟨C_minus, C_plus, hCm, hCp, hwp⟩ := valueFunction_wellPosed_bounds (ℱ := ℱ) (μ := μ)
    (μMinus := 1) (μPlus := 1) (δ := 1 / 2) (η := 1)
    (T := 1) (c := 0) (H1Bar := 1) (H2Bar := 1)
    zero_le_one le_rfl hbook hHawkes zero_le_one zero_le_one one_pos one_pos
    (by norm_num) (by norm_num) hb hlam hφ hg hh zero_le_one zero_le_one
  refine ⟨Ω, m, hnt, μ, hprob, ℱ, P, D, S, lamM, lamP, NM, NP, Nb, Na,
    τM, τP, mM, mP, τb, τa, C_minus, C_plus, hCm, hCp, ?_, ?_⟩
  · rw [totalLiquidityAsk_linearDensityAsk (by norm_num)]; norm_num
  · intro x q hq
    have htotA : totalLiquidityAsk fA = 1 / 2 := by
      dsimp only [fA]; rw [totalLiquidityAsk_linearDensityAsk (by norm_num)]; norm_num
    have hq_gt : -totalLiquidityAsk fA < q := by
      rw [htotA]; rcases hq with rfl | rfl <;> norm_num
    have hsys_q : IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
        1 0 1 1 0 1 (1 / 2) (1 / 2) 1 1 (1 / 2) 1 0 0 1 q 1 e
        P D S lamM lamP NM NP Nb Na τM τP mM mP τb τa (passiveNoImpulseStrategy Ω 0) :=
      { state_traj := hsys0.state_traj
        anchor_inv := hsys0.anchor_inv
        int_opt_bid := hsys0.int_opt_bid
        int_opt_ask := hsys0.int_opt_ask
        orderly_opt_bid := hsys0.orderly_opt_bid
        pos_opt_bid := hsys0.pos_opt_bid
        count_opt_bid := hsys0.count_opt_bid
        orderly_opt_ask := hsys0.orderly_opt_ask
        pos_opt_ask := hsys0.pos_opt_ask
        count_opt_ask := hsys0.count_opt_ask
        phi_measurable := hsys0.phi_measurable
        lamB_measurable := hsys0.lamB_measurable
        lamA_measurable := hsys0.lamA_measurable
        g_measurable := hsys0.g_measurable
        h_measurable := hsys0.h_measurable }
    have hbds := hwp (t := 0) (x := x) (q := q) (i := 1) (e := e)
      (P := P) (D := D) (S := S) (lamMinus := lamM) (lamPlus := lamP)
      (NMinus := NM) (NPlus := NP) (Nb := Nb) (Na := Na)
      (τMinus := τM) (τPlus := τP) (markMinus := mM) (markPlus := mP) (τb := τb) (τa := τa)
      ⟨le_rfl, zero_le_one⟩ hq_gt hsys_q
    refine ⟨hbds.1, ?_, ?_, ?_⟩
    · simpa [e] using hbds.2.2.2.1
    · simpa [e] using hbds.2.2.2.2.1
    · simpa [e] using hbds.2.2.2.2.2.1

end ControlledSystemWitness

end Papers.arxiv_2511_02518
