module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abi Jaber, Elie Attal, Dimitri
   Sotnikov, "Efficient Simulation of Hawkes Processes using their Affine Volterra Structure",
   arXiv:2511.13554, https://arxiv.org/abs/2511.13554. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.CountingIntensity.Basic

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Process.Stopping
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Right-Continuous Generalized Inverse, Bounded Optional Sampling, and Flat-Spot Constancy

Foundation module for Meyer's random time-change theorem (Theorem 4.1):
1. `timeChangeTau`: right-continuous generalized inverse `τ(u) = inf {t ≥ 0 : A(t) > u}` in
   `WithTop ℝ≥0`, proved to be a stopping time under right-continuity of `ℱ`, with `A(τ(u)) = u`
   and right-continuity `τ(v) ↓ τ(u)`.
2. `bounded_optional_sampling` and `ae_const_on_flat_interval`: optional sampling for
   right-continuous counting compensator martingales `H - A` via dyadic ceilings, and `P`-a.s.
   constancy of `H` on every flat interval `[s, t]` where `A(s) = A(t)`.
3. Right-continuous filtration and product-space conditional expectation lemmas.

## Source correspondence

* Appendix / Theorem 4.1: preliminary generalized-inverse, optional
  sampling, and filtration-extension infrastructure.

## Formalization notes
None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_13554

open TauCeti TauCeti.Probability

private lemma coe_untopA_eq {ι : Type*} [Nonempty ι] {x : WithTop ι} (hx : x ≠ ⊤) :
    (x.untopA : WithTop ι) = x := by
  rw [WithTop.untopA_eq_untop hx, WithTop.coe_untop]

/-! ### 1. Right-Continuous Generalized Inverse Stopping Time -/

section TimeChangeTau

/-- Right-continuous generalized inverse `τ(u) = inf {t ≥ 0 : A(t) > u}` in `WithTop ℝ≥0`. -/
@[expose, nolint defsWithUnderscore]
def timeChangeTau {Ω : Type*} (A : ℝ → Ω → ℝ) (u : ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  ⨅ (t : ℝ≥0) (_ : (u : ℝ) < A (t : ℝ) ω), (t : WithTop ℝ≥0)

theorem timeChangeTau_def {Ω : Type*} (A : ℝ → Ω → ℝ) (u : ℝ≥0) (ω : Ω) :
    timeChangeTau A u ω = ⨅ (t : ℝ≥0) (_ : (u : ℝ) < A (t : ℝ) ω), (t : WithTop ℝ≥0) := rfl

theorem timeChangeTau_lt_iff {Ω : Type*} (A : ℝ → Ω → ℝ) (u : ℝ≥0) (ω : Ω) (b : WithTop ℝ≥0) :
    timeChangeTau A u ω < b ↔ ∃ t : ℝ≥0, (t : WithTop ℝ≥0) < b ∧ (u : ℝ) < A (t : ℝ) ω := by
  simp only [timeChangeTau_def, iInf_lt_iff]
  exact ⟨fun ⟨t, ht, hb⟩ ↦ ⟨t, hb, ht⟩, fun ⟨t, hb, ht⟩ ↦ ⟨t, ht, hb⟩⟩

theorem timeChangeTau_le_of_lt {Ω : Type*} {A : ℝ → Ω → ℝ} {u t : ℝ≥0} {ω : Ω}
    (h : (u : ℝ) < A (t : ℝ) ω) : timeChangeTau A u ω ≤ t :=
  iInf_le_of_le t (iInf_le_of_le h le_rfl)

theorem monotone_timeChangeTau {Ω : Type*} (A : ℝ → Ω → ℝ) (ω : Ω) :
    Monotone (fun u : ℝ≥0 ↦ timeChangeTau A u ω) := by
  intro u₁ u₂ hu
  refine le_iInf fun t ↦ le_iInf fun ht ↦ ?_
  exact timeChangeTau_le_of_lt (lt_of_le_of_lt (by exact_mod_cast hu) ht)

theorem timeChangeTau_eq_top_iff {Ω : Type*} (A : ℝ → Ω → ℝ) (u : ℝ≥0) (ω : Ω) :
    timeChangeTau A u ω = ⊤ ↔ ∀ t : ℝ≥0, A (t : ℝ) ω ≤ u := by
  rw [← not_lt_top_iff, timeChangeTau_lt_iff]
  simp only [not_exists, not_and, not_lt]
  exact ⟨fun h t ↦ h t (WithTop.coe_lt_top t), fun h t _ ↦ h t⟩

/-- Restriction of an `ℝ`-indexed filtration `ℱ` to nonnegative times `ℝ≥0`. -/
@[expose, nolint defsWithUnderscore]
def restrictNN {Ω : Type*} {m : MeasurableSpace Ω} (ℱ : Filtration ℝ m) :
    Filtration ℝ≥0 m where
  seq t := ℱ (t : ℝ)
  mono' _ _ hst := ℱ.mono hst
  le' t := ℱ.le (t : ℝ)

lemma isRightContinuous_restrictNN {Ω : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℝ m} (hℱ_rc : ℱ.IsRightContinuous) : (restrictNN ℱ).IsRightContinuous := by
  refine ⟨fun t ↦ ?_⟩
  rw [Filtration.rightCont_eq]
  have hle : ⨅ s > (t : ℝ), ℱ s ≤ ℱ (t : ℝ) := by
    have heq := ℱ.rightCont_eq (t : ℝ)
    rw [hℱ_rc.eq] at heq
    exact heq.symm.le
  refine (le_iInf₂ fun r (hr : (t : ℝ) < r) ↦ ?_).trans hle
  obtain ⟨q, hq1, hq2⟩ := exists_between hr
  let qnn : ℝ≥0 := ⟨q, t.coe_nonneg.trans hq1.le⟩
  exact iInf₂_le_of_le qnn (by exact_mod_cast hq1) (ℱ.mono hq2.le)

theorem isStoppingTime_timeChangeTau {Ω : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℝ m} (hℱ_rc : ℱ.IsRightContinuous) {A : ℝ → Ω → ℝ}
    (hA_adap : Adapted ℱ A) (hA_cont : ∀ ω, ContinuousOn (fun t ↦ A t ω) (Ici 0))
    (u : ℝ≥0) : IsStoppingTime (restrictNN ℱ) (timeChangeTau A u) := by
  have : (restrictNN ℱ).IsRightContinuous := isRightContinuous_restrictNN hℱ_rc
  refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous (f := restrictNN ℱ) fun t ↦ ?_
  have hset : {ω : Ω | timeChangeTau A u ω < (t : WithTop ℝ≥0)} =
      ⋃ q ∈ {q : ℚ | 0 ≤ q ∧ (q : ℝ) < (t : ℝ)}, {ω : Ω | (u : ℝ) < A (q : ℝ) ω} := by
    ext ω
    simp only [mem_ofPred_eq, timeChangeTau_lt_iff, WithTop.coe_lt_coe, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨s, hst, hs⟩
      have hcont : ContinuousWithinAt (fun x ↦ A x ω) (Ici 0) (s : ℝ) := hA_cont ω s s.coe_nonneg
      have hev : ∀ᶠ x in 𝓝[Ici 0] (s : ℝ), (u : ℝ) < A x ω :=
        hcont.eventually (Ioi_mem_nhds hs)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hδ_prop⟩ := hev
      obtain ⟨q : ℚ, hq1, hq2⟩ := exists_rat_btwn
        (lt_min (lt_add_of_pos_right (s : ℝ) hδ) (by exact_mod_cast hst) :
          (s : ℝ) < min ((s : ℝ) + δ) (t : ℝ))
      have hq_nn : 0 ≤ q := by exact_mod_cast s.coe_nonneg.trans hq1.le
      refine ⟨q, ⟨hq_nn, hq2.trans_le (min_le_right _ _)⟩, ?_⟩
      apply hδ_prop
      · rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq1)]
        exact sub_lt_iff_lt_add'.mpr (hq2.trans_le (min_le_left _ _))
      · exact s.coe_nonneg.trans hq1.le
    · rintro ⟨q, ⟨hq0, hqt⟩, hq⟩
      have hq_nn : (⟨(q : ℝ), by exact_mod_cast hq0⟩ : ℝ≥0) < t := by exact_mod_cast hqt
      exact ⟨⟨(q : ℝ), by exact_mod_cast hq0⟩, hq_nn, hq⟩
  rw [hset]
  refine MeasurableSet.biUnion (m := restrictNN ℱ t) (Set.to_countable _) fun q hq ↦ ?_
  have hqm : Measurable[(restrictNN ℱ t)] (fun ω ↦ A (q : ℝ) ω) :=
    (hA_adap (q : ℝ)).mono (ℱ.mono hq.2.le) le_rfl
  exact hqm measurableSet_Ioi

theorem eval_at_timeChangeTau {Ω : Type*} {A : ℝ → Ω → ℝ} {u : ℝ≥0} {ω : Ω}
    (hA0 : A 0 ω = 0) (hA_cont : ContinuousOn (fun t ↦ A t ω) (Ici 0))
    (hfin : timeChangeTau A u ω ≠ ⊤) :
    A ((timeChangeTau A u ω).untopA : ℝ) ω = (u : ℝ) := by
  let τ := (timeChangeTau A u ω).untopA
  have hτ_eq : (τ : WithTop ℝ≥0) = timeChangeTau A u ω := coe_untopA_eq hfin
  have hge : (u : ℝ) ≤ A (τ : ℝ) ω := by
    by_contra hlt; push Not at hlt
    have hcont : ContinuousWithinAt (fun x ↦ A x ω) (Ici 0) (τ : ℝ) := hA_cont (τ : ℝ) τ.coe_nonneg
    have hev : ∀ᶠ x in 𝓝[Ici (0 : ℝ)] (τ : ℝ), A x ω < (u : ℝ) :=
      hcont.eventually (Iio_mem_nhds hlt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ_prop⟩ := hev
    let δnn : ℝ≥0 := ⟨δ / 2, (half_pos hδ).le⟩
    have hlt_tau : timeChangeTau A u ω < (↑(τ + δnn) : WithTop ℝ≥0) := by
      rw [← hτ_eq, WithTop.coe_lt_coe]
      exact lt_add_of_pos_right τ (show (0 : ℝ≥0) < δnn from half_pos hδ)
    obtain ⟨s, hs_lt, hs_gt⟩ := (timeChangeTau_lt_iff A u ω _).mp hlt_tau
    have hs_ge : τ ≤ s := by
      rw [← WithTop.coe_le_coe, hτ_eq]; exact timeChangeTau_le_of_lt hs_gt
    rw [WithTop.coe_lt_coe] at hs_lt
    have hdist : dist (s : ℝ) (τ : ℝ) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hs_ge))]
      have : (s : ℝ) < (τ : ℝ) + δ / 2 := by exact_mod_cast hs_lt
      linarith
    exact absurd (hδ_prop hdist s.coe_nonneg) (not_lt.mpr hs_gt.le)
  have hle : A (τ : ℝ) ω ≤ (u : ℝ) := by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ τ) with h0 | hpos
    · have h0' : τ = 0 := h0.symm
      rw [h0', NNReal.coe_zero, hA0]; exact u.coe_nonneg
    · by_contra hgt; push Not at hgt
      have hcont : ContinuousWithinAt (fun x ↦ A x ω) (Ici 0) (τ : ℝ) :=
        hA_cont (τ : ℝ) τ.coe_nonneg
      have hev : ∀ᶠ x in 𝓝[Ici (0 : ℝ)] (τ : ℝ), (u : ℝ) < A x ω :=
        hcont.eventually (Ioi_mem_nhds hgt)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hδ_prop⟩ := hev
      let s : ℝ := max 0 ((τ : ℝ) - δ / 2)
      have hs_nonneg : 0 ≤ s := le_max_left _ _
      have hs_lt_tau : s < (τ : ℝ) := max_lt (by exact_mod_cast hpos) (by linarith)
      have hdist : dist s (τ : ℝ) < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt_tau)]
        have : (τ : ℝ) - δ / 2 ≤ s := le_max_right _ _
        linarith
      have hAs := hδ_prop hdist hs_nonneg
      let snn : ℝ≥0 := ⟨s, hs_nonneg⟩
      have hs_le : timeChangeTau A u ω ≤ (snn : WithTop ℝ≥0) :=
        timeChangeTau_le_of_lt (t := snn) hAs
      rw [← hτ_eq, WithTop.coe_le_coe] at hs_le
      exact absurd (show (τ : ℝ) ≤ s from by exact_mod_cast hs_le) hs_lt_tau.not_ge
  exact le_antisymm hle hge

theorem eval_min_timeChangeTau_le {Ω : Type*} {A : ℝ → Ω → ℝ} {u : ℝ≥0} {ω : Ω}
    (hA0 : A 0 ω = 0) (hA_cont : ContinuousOn (fun t ↦ A t ω) (Ici 0)) (k : ℝ≥0) :
    A ((min (timeChangeTau A u ω) (k : WithTop ℝ≥0)).untopA : ℝ) ω ≤ (u : ℝ) := by
  by_cases hle : timeChangeTau A u ω ≤ (k : WithTop ℝ≥0)
  · rw [min_eq_left hle]
    exact (eval_at_timeChangeTau hA0 hA_cont
      (ne_top_of_le_ne_top WithTop.coe_ne_top hle)).le
  · rw [min_eq_right (not_le.mp hle).le]
    have h_eq : ((k : WithTop ℝ≥0).untopA : ℝ≥0) = k := by
      rw [← WithTop.coe_inj, coe_untopA_eq WithTop.coe_ne_top]
    rw [h_eq]
    by_contra hgt; push Not at hgt
    exact hle (timeChangeTau_le_of_lt hgt)

theorem timeChangeTau_right_continuous {Ω : Type*} {A : ℝ → Ω → ℝ} {u : ℝ≥0} {ω : Ω}
    (hA_mono : MonotoneOn (fun t ↦ A t ω) (Ici 0))
    (hfin : timeChangeTau A u ω ≠ ⊤) :
    ∀ ε : ℝ≥0, 0 < ε → ∃ δ : ℝ≥0, 0 < δ ∧
      ∀ v : ℝ≥0, u ≤ v → v < u + δ →
        (timeChangeTau A v ω).untopA ≤ (timeChangeTau A u ω).untopA + ε ∧
          timeChangeTau A v ω ≠ ⊤ := by
  intro ε hε
  let τ := (timeChangeTau A u ω).untopA
  have hτ_eq : (τ : WithTop ℝ≥0) = timeChangeTau A u ω := coe_untopA_eq hfin
  have hlt : timeChangeTau A u ω < (↑(τ + ε) : WithTop ℝ≥0) := by
    rw [← hτ_eq, WithTop.coe_lt_coe]; exact lt_add_of_pos_right τ hε
  obtain ⟨s, hs_lt, hs_gt⟩ := (timeChangeTau_lt_iff A u ω _).mp hlt
  have hlt_val : (u : ℝ) < A (τ + ε : ℝ≥0) ω := by
    refine lt_of_lt_of_le hs_gt (hA_mono s.coe_nonneg (τ + ε).coe_nonneg ?_)
    exact_mod_cast (WithTop.coe_lt_coe.mp hs_lt).le
  refine ⟨⟨(A (τ + ε : ℝ≥0) ω - u) / 2, by linarith⟩, by
    change 0 < (A (τ + ε : ℝ≥0) ω - u) / 2; linarith, fun v _ hvu ↦ ?_⟩
  have hv_lt : (v : ℝ) < A (τ + ε : ℝ≥0) ω := by
    have : (v : ℝ) < (u : ℝ) + (A (τ + ε : ℝ≥0) ω - u) / 2 := by exact_mod_cast hvu
    linarith
  have hv_le : timeChangeTau A v ω ≤ (↑(τ + ε) : WithTop ℝ≥0) := timeChangeTau_le_of_lt hv_lt
  have hv_ne : timeChangeTau A v ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hv_le
  refine ⟨?_, hv_ne⟩
  rw [WithTop.untopA_le_iff hv_ne]
  exact hv_le

end TimeChangeTau

/-! ### 2. Bounded Optional Sampling and Flat-Spot Constancy -/

section OptionalSamplingAndFlatSpots

lemma continuousOn_integratedIntensity {Ω : Type*} {r : ℝ → Ω → ℝ}
    (hr_int : ∀ t ≥ 0, ∀ ω, IntegrableOn (fun s ↦ r s ω) (Ioc 0 t)) (ω : Ω) :
    ContinuousOn (fun t ↦ integratedIntensity r t ω) (Ici 0) := by
  intro t ht
  have ht1 : 0 ≤ t + 1 := by linarith [show 0 ≤ t from ht]
  have h_int : IntegrableOn (fun s ↦ r s ω) (uIcc 0 (t + 1)) := by
    rw [uIcc_of_le ht1, integrableOn_Icc_iff_integrableOn_Ioc]
    exact hr_int (t + 1) ht1 ω
  have hc : ContinuousWithinAt (fun x ↦ ∫ u in (0 : ℝ)..x, r u ω) (Icc 0 (t + 1)) t := by
    simpa only [uIcc_of_le ht1] using
      (intervalIntegral.continuousOn_primitive_interval h_int) t
        (by rw [uIcc_of_le ht1]; exact ⟨ht, by linarith⟩)
  have h_mem : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici 0] t :=
    mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩
  have h_le : 𝓝[Ici 0] t ≤ 𝓝[Icc 0 (t + 1)] t :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr h_mem)
  rw [ContinuousWithinAt, integratedIntensity_apply, ← intervalIntegral.integral_of_le ht]
  refine (hc.mono_left h_le).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
  rw [integratedIntensity_apply, intervalIntegral.integral_of_le hs]

lemma monotoneOn_integratedIntensity {Ω : Type*} {r : ℝ → Ω → ℝ}
    (hr_nonneg : ∀ t ≥ 0, ∀ ω, 0 ≤ r t ω)
    (hr_int : ∀ t ≥ 0, ∀ ω, IntegrableOn (fun s ↦ r s ω) (Ioc 0 t)) (ω : Ω) :
    MonotoneOn (fun t ↦ integratedIntensity r t ω) (Ici 0) := fun s hs t _ hst ↦ by
  have hsub := integratedIntensity_sub_eq_setIntegral_Ioc hs hst (hr_int t (hs.trans hst) ω)
  have hnn : 0 ≤ ∫ u in Ioc s t, r u ω :=
    setIntegral_nonneg measurableSet_Ioc fun u hu ↦ hr_nonneg u (hs.trans hu.1.le) ω
  linarith

lemma martingale_restrictNN {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ m} {X : ℝ → Ω → ℝ} (hX : Martingale X ℱ P) :
    Martingale (fun t : ℝ≥0 ↦ X (t : ℝ)) (restrictNN ℱ) P :=
  ⟨fun t ↦ hX.stronglyAdapted (t : ℝ), fun _ _ hst ↦ hX.condExp_ae_eq hst⟩

lemma aestronglyMeasurable_stoppedValue_of_le {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ m} {Y : ℝ → Ω → ℝ}
    (hY_sad : StronglyAdapted ℱ Y)
    (hY_rc : ∀ ω, ∀ t ≥ 0, ContinuousWithinAt (fun u ↦ Y u ω) (Ici t) t)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime (restrictNN ℱ) τ)
    {T : ℝ≥0} (h_bdd : ∀ ω, τ ω ≤ (T : WithTop ℝ≥0)) :
    AEStronglyMeasurable (fun ω ↦ Y ((τ ω).untopA : ℝ) ω) P := by
  let Ynn : ℝ≥0 → Ω → ℝ := fun t ω ↦ Y (t : ℝ) ω
  have hYnn_sad : StronglyAdapted (restrictNN ℱ) Ynn := fun t ↦ hY_sad (t : ℝ)
  let τₙ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (dyadicCeilTime n (τ ω)) (T : WithTop ℝ≥0)
  have hτn_st (n : ℕ) : IsStoppingTime (restrictNN ℱ) (τₙ n) :=
    (hτ.dyadicCeilTime n).min (isStoppingTime_const _ _)
  have hcτn (n : ℕ) : (range (τₙ n)).Countable :=
    ((countable_range_dyadicCeilTime τ n).image (fun x ↦ min x (T : WithTop ℝ≥0))).mono <| by
      rintro _ ⟨ω, rfl⟩; exact ⟨_, ⟨ω, rfl⟩, rfl⟩
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦
    (hYnn_sad.stronglyMeasurable_stoppedValue_of_countable_range
      (hτn_st n) (hcτn n)).mono (hτn_st n).measurableSpace_le
      |>.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  have hlim_min : Tendsto (fun n ↦ min (dyadicCeilTime n (τ ω)) (T : WithTop ℝ≥0))
      atTop (𝓝 (τ ω)) := by
    conv_rhs => rw [← min_eq_left (h_bdd ω)]
    exact (tendsto_dyadicCeilTime (τ ω)).min (tendsto_const_nhds (x := (T : WithTop ℝ≥0)))
  exact tendsto_stoppedValue_of_tendsto_of_le Ynn
    (ne_top_of_le_ne_top WithTop.coe_ne_top (h_bdd ω)) hlim_min
    (Eventually.of_forall fun n ↦ le_min (le_dyadicCeilTime n _) (h_bdd ω))
    ((hY_rc ω _ (τ ω).untopA.coe_nonneg).comp NNReal.continuous_coe.continuousWithinAt
      (fun u hu ↦ by exact_mod_cast hu))

lemma bounded_optional_sampling {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {H : ℝ → Ω → ℕ} {A : ℝ → Ω → ℝ}
    (hH_mono : ∀ ω, MonotoneOn (fun t ↦ H t ω) (Ici 0))
    (hH_rc : ∀ ω, ∀ t ≥ 0, ContinuousWithinAt (fun u ↦ H u ω) (Ici t) t)
    (hA0 : ∀ ω, A 0 ω = 0)
    (hA_mono : ∀ ω, MonotoneOn (fun t ↦ A t ω) (Ici 0))
    (hA_cont : ∀ ω, ContinuousOn (fun t ↦ A t ω) (Ici 0))
    (hA_int : ∀ t, Integrable (A t) P)
    (hM : Martingale (fun t ω ↦ (H t ω : ℝ) - A t ω) ℱ P)
    {τ ρ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime (restrictNN ℱ) τ) (hρ : IsStoppingTime (restrictNN ℱ) ρ)
    (h_le : ∀ ω, τ ω ≤ ρ ω) {T : ℝ≥0} (h_bdd : ∀ ω, ρ ω ≤ (T : WithTop ℝ≥0))
    {B : Set Ω} (hB : MeasurableSet[hτ.measurableSpace] B) :
    ∫ ω in B, ((H ((τ ω).untopA : ℝ) ω : ℝ) - A ((τ ω).untopA : ℝ) ω) ∂P =
      ∫ ω in B, ((H ((ρ ω).untopA : ℝ) ω : ℝ) - A ((ρ ω).untopA : ℝ) ω) ∂P := by
  let Xnn : ℝ≥0 → Ω → ℝ := fun t ω ↦ (H (t : ℝ) ω : ℝ) - A (t : ℝ) ω
  have hMnn : Martingale Xnn (restrictNN ℱ) P := martingale_restrictNN hM
  let τₙ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (dyadicCeilTime n (τ ω)) (T : WithTop ℝ≥0)
  let ρₙ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (dyadicCeilTime n (ρ ω)) (T : WithTop ℝ≥0)
  have hτn_st (n : ℕ) : IsStoppingTime (restrictNN ℱ) (τₙ n) :=
    (hτ.dyadicCeilTime n).min (isStoppingTime_const _ _)
  have hρn_st (n : ℕ) : IsStoppingTime (restrictNN ℱ) (ρₙ n) :=
    (hρ.dyadicCeilTime n).min (isStoppingTime_const _ _)
  have hcτn (n : ℕ) : (range (τₙ n)).Countable :=
    ((countable_range_dyadicCeilTime τ n).image (fun x ↦ min x (T : WithTop ℝ≥0))).mono <| by
      rintro _ ⟨ω, rfl⟩; exact ⟨_, ⟨ω, rfl⟩, rfl⟩
  have hcρn (n : ℕ) : (range (ρₙ n)).Countable :=
    ((countable_range_dyadicCeilTime ρ n).image (fun x ↦ min x (T : WithTop ℝ≥0))).mono <| by
      rintro _ ⟨ω, rfl⟩; exact ⟨_, ⟨ω, rfl⟩, rfl⟩
  have heq_n (n : ℕ) :
      ∫ ω in B, stoppedValue Xnn (τₙ n) ω ∂P = ∫ ω in B, stoppedValue Xnn (ρₙ n) ω ∂P := by
    have hτ_le_τn : ∀ ω, τ ω ≤ τₙ n ω := fun ω ↦
      le_min (le_dyadicCeilTime n _) ((h_le ω).trans (h_bdd ω))
    have hτn_le_ρn : ∀ ω, τₙ n ω ≤ ρₙ n ω := fun ω ↦
      min_le_min_right _ (monotone_dyadicCeilTime n (h_le ω))
    have hB_n : MeasurableSet[(hτn_st n).measurableSpace] B :=
      hτ.measurableSpace_mono (hτn_st n) hτ_le_τn _ hB
    have hopt := hMnn.stoppedValue_min_ae_eq_condExp_of_countable_range (hρn_st n) (hτn_st n)
      (hcρn n) (hcτn n) (fun _ ↦ min_le_right _ _)
    have hmin_eq : (fun ω ↦ min (τₙ n ω) (ρₙ n ω)) = τₙ n :=
      funext fun ω ↦ min_eq_left (hτn_le_ρn ω)
    rw [hmin_eq] at hopt
    have hint_ρn := hMnn.integrable_stoppedValue_of_countable_range (hρn_st n) (hcρn n)
      (fun _ ↦ min_le_right _ _)
    rw [setIntegral_congr_ae ((hτn_st n).measurableSpace_le _ hB_n) (hopt.mono fun ω hω _ ↦ hω),
      setIntegral_condExp ((hτn_st n).measurableSpace_le) hint_ρn hB_n]
  let bound (ω : Ω) : ℝ := (H (T : ℝ) ω : ℝ) + A (T : ℝ) ω
  have hX_abs_le (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) : |Xnn t ω| ≤ bound ω := by
    have hH_le : (H (t : ℝ) ω : ℝ) ≤ (H (T : ℝ) ω : ℝ) :=
      Nat.cast_le.mpr (hH_mono ω t.coe_nonneg T.coe_nonneg (by exact_mod_cast ht))
    have hA_nn : 0 ≤ A (t : ℝ) ω := by
      rw [← hA0 ω]; exact hA_mono ω le_rfl t.coe_nonneg t.coe_nonneg
    have hA_le : A (t : ℝ) ω ≤ A (T : ℝ) ω :=
      hA_mono ω t.coe_nonneg T.coe_nonneg (by exact_mod_cast ht)
    rw [abs_le]
    exact ⟨by linarith [show (0 : ℝ) ≤ H (T : ℝ) ω from Nat.cast_nonneg _],
      by linarith [show (0 : ℝ) ≤ H (t : ℝ) ω from Nat.cast_nonneg _]⟩
  have hbound_int : Integrable bound P := by
    have heq : bound = (fun ω ↦ ((H (T : ℝ) ω : ℝ) - A (T : ℝ) ω) + 2 * A (T : ℝ) ω) := by
      ext ω; simp [bound]; ring
    rw [heq]; exact (hM.integrable (T : ℝ)).add ((hA_int (T : ℝ)).const_mul 2)
  have hX_rc (ω : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun u : ℝ≥0 ↦ Xnn u ω) (Ici t) t :=
    (((continuous_of_discreteTopology
      (f := (Nat.cast : ℕ → ℝ))).continuousAt.comp_continuousWithinAt
      ((hH_rc ω (t : ℝ) t.coe_nonneg).comp NNReal.continuous_coe.continuousWithinAt
        (fun u hu ↦ by exact_mod_cast hu))).sub
      ((hA_cont ω (t : ℝ) t.coe_nonneg).comp NNReal.continuous_coe.continuousWithinAt
        (fun u _ ↦ u.coe_nonneg)))
  have hτ_fin (ω : Ω) : τ ω ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top ((h_le ω).trans (h_bdd ω))
  have hρ_fin (ω : Ω) : ρ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (h_bdd ω)
  have hlim_τ : Tendsto (fun n ↦ ∫ ω in B, stoppedValue Xnn (τₙ n) ω ∂P) atTop
      (𝓝 (∫ ω in B, stoppedValue Xnn τ ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence bound (fun n ↦
      ((hMnn.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range
        (hτn_st n) (hcτn n)).mono
        (hτn_st n).measurableSpace_le).aestronglyMeasurable) hbound_int.integrableOn
      (fun n ↦ ae_of_all _ fun ω ↦ hX_abs_le _ ((WithTop.untopA_le_iff
        (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))).mpr (min_le_right _ _)) ω)
      (ae_of_all _ fun ω ↦ by
        have h_lim : Tendsto (fun n ↦ τₙ n ω) atTop (𝓝 (τ ω)) := by
          conv_rhs => rw [← min_eq_left ((h_le ω).trans (h_bdd ω))]
          exact (tendsto_dyadicCeilTime (τ ω)).min (tendsto_const_nhds (x := (T : WithTop ℝ≥0)))
        exact tendsto_stoppedValue_of_tendsto_of_le Xnn (hτ_fin ω) h_lim
          (Eventually.of_forall fun n ↦ le_min (le_dyadicCeilTime n _) ((h_le ω).trans (h_bdd ω)))
          (hX_rc ω _))
  have hlim_ρ : Tendsto (fun n ↦ ∫ ω in B, stoppedValue Xnn (ρₙ n) ω ∂P) atTop
      (𝓝 (∫ ω in B, stoppedValue Xnn ρ ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence bound (fun n ↦
      ((hMnn.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range
        (hρn_st n) (hcρn n)).mono
        (hρn_st n).measurableSpace_le).aestronglyMeasurable) hbound_int.integrableOn
      (fun n ↦ ae_of_all _ fun ω ↦ hX_abs_le _ ((WithTop.untopA_le_iff
        (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))).mpr (min_le_right _ _)) ω)
      (ae_of_all _ fun ω ↦ by
        have h_lim : Tendsto (fun n ↦ ρₙ n ω) atTop (𝓝 (ρ ω)) := by
          conv_rhs => rw [← min_eq_left (h_bdd ω)]
          exact (tendsto_dyadicCeilTime (ρ ω)).min (tendsto_const_nhds (x := (T : WithTop ℝ≥0)))
        exact tendsto_stoppedValue_of_tendsto_of_le Xnn (hρ_fin ω) h_lim
          (Eventually.of_forall fun n ↦ le_min (le_dyadicCeilTime n _) (h_bdd ω))
          (hX_rc ω _))
  have heq_fn : (fun n ↦ ∫ ω in B, stoppedValue Xnn (τₙ n) ω ∂P) =
      fun n ↦ ∫ ω in B, stoppedValue Xnn (ρₙ n) ω ∂P := funext heq_n
  rw [heq_fn] at hlim_τ
  exact tendsto_nhds_unique hlim_τ hlim_ρ

private def flatEndTau {Ω : Type*} (A : ℝ → Ω → ℝ) (q : ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  ⨅ (t : ℝ≥0) (_ : q ≤ t ∧ A (q : ℝ) ω < A (t : ℝ) ω), (t : WithTop ℝ≥0)

private lemma flatEndTau_lt_iff {Ω : Type*} (A : ℝ → Ω → ℝ) (q : ℝ≥0) (ω : Ω)
    (b : WithTop ℝ≥0) :
    flatEndTau A q ω < b ↔
      ∃ t : ℝ≥0, (t : WithTop ℝ≥0) < b ∧ q ≤ t ∧ A (q : ℝ) ω < A (t : ℝ) ω := by
  simp only [flatEndTau, iInf_lt_iff]
  exact ⟨fun ⟨t, ht, hb⟩ ↦ ⟨t, hb, ht⟩, fun ⟨t, hb, ht⟩ ↦ ⟨t, ht, hb⟩⟩

private lemma le_flatEndTau {Ω : Type*} (A : ℝ → Ω → ℝ) (q : ℝ≥0) (ω : Ω) :
    (q : WithTop ℝ≥0) ≤ flatEndTau A q ω := by
  refine le_iInf fun t ↦ le_iInf fun ht ↦ ?_
  exact_mod_cast ht.1

private lemma isStoppingTime_flatEndTau {Ω : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℝ m} (hℱ_rc : ℱ.IsRightContinuous) {A : ℝ → Ω → ℝ}
    (hA_adap : Adapted ℱ A) (hA_cont : ∀ ω, ContinuousOn (fun t ↦ A t ω) (Ici 0))
    (q : ℝ≥0) : IsStoppingTime (restrictNN ℱ) (flatEndTau A q) := by
  have : (restrictNN ℱ).IsRightContinuous := isRightContinuous_restrictNN hℱ_rc
  refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous (f := restrictNN ℱ) fun t ↦ ?_
  by_cases hqt : q < t
  · have hset : {ω : Ω | flatEndTau A q ω < (t : WithTop ℝ≥0)} =
        ⋃ r ∈ {r : ℚ | (q : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) < (t : ℝ)},
          {ω : Ω | A (q : ℝ) ω < A (r : ℝ) ω} := by
      ext ω
      simp only [mem_ofPred_eq, flatEndTau_lt_iff, WithTop.coe_lt_coe, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨s, hst, hqs, hs⟩
        have hcont : ContinuousWithinAt (fun x ↦ A x ω) (Ici 0) (s : ℝ) :=
          hA_cont ω s s.coe_nonneg
        have hev : ∀ᶠ x in 𝓝[Ici 0] (s : ℝ), A (q : ℝ) ω < A x ω :=
          hcont.eventually (Ioi_mem_nhds hs)
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ, hδ_prop⟩ := hev
        obtain ⟨r : ℚ, hr1, hr2⟩ := exists_rat_btwn
          (lt_min (lt_add_of_pos_right (s : ℝ) hδ) (by exact_mod_cast hst) :
            (s : ℝ) < min ((s : ℝ) + δ) (t : ℝ))
        refine ⟨r, ⟨(show (q : ℝ) ≤ s from by exact_mod_cast hqs).trans hr1.le,
          hr2.trans_le (min_le_right _ _)⟩, ?_⟩
        apply hδ_prop
        · rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr1)]
          exact sub_lt_iff_lt_add'.mpr (hr2.trans_le (min_le_left _ _))
        · exact s.coe_nonneg.trans hr1.le
      · rintro ⟨r, ⟨hqr, hrt⟩, hr⟩
        have hr_nn : 0 ≤ (r : ℝ) := q.coe_nonneg.trans hqr
        exact ⟨⟨(r : ℝ), hr_nn⟩, by exact_mod_cast hrt, by exact_mod_cast hqr, hr⟩
    rw [hset]
    refine MeasurableSet.biUnion (m := restrictNN ℱ t) (Set.to_countable _) fun r hr ↦ ?_
    have hqm : Measurable[(restrictNN ℱ t)] (fun ω ↦ A (q : ℝ) ω) :=
      (hA_adap (q : ℝ)).mono (ℱ.mono (hr.1.trans hr.2.le)) le_rfl
    have hrm : Measurable[(restrictNN ℱ t)] (fun ω ↦ A (r : ℝ) ω) :=
      (hA_adap (r : ℝ)).mono (ℱ.mono hr.2.le) le_rfl
    exact measurableSet_lt hqm hrm
  · have h_emp : {ω : Ω | flatEndTau A q ω < (t : WithTop ℝ≥0)} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (show (t : WithTop ℝ≥0) ≤ q from by exact_mod_cast not_lt.mp hqt).trans
        (le_flatEndTau A q ω)
    rw [h_emp]; exact @MeasurableSet.empty Ω (restrictNN ℱ t)

private lemma eval_min_flatEndTau {Ω : Type*} {A : ℝ → Ω → ℝ} {q T : ℝ≥0} (hqT : q ≤ T)
    {ω : Ω} (hA_mono : MonotoneOn (fun t ↦ A t ω) (Ici 0))
    (hA_cont : ContinuousOn (fun t ↦ A t ω) (Ici 0)) :
    A ((min (flatEndTau A q ω) (T : WithTop ℝ≥0)).untopA : ℝ) ω = A (q : ℝ) ω := by
  let ρ := (min (flatEndTau A q ω) (T : WithTop ℝ≥0)).untopA
  have hρ_ne : min (flatEndTau A q ω) (T : WithTop ℝ≥0) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
  have hρ_eq : (ρ : WithTop ℝ≥0) = min (flatEndTau A q ω) (T : WithTop ℝ≥0) := coe_untopA_eq hρ_ne
  have hq_le_ρ : q ≤ ρ := by
    rw [← WithTop.coe_le_coe, hρ_eq]
    exact le_min (le_flatEndTau A q ω) (by exact_mod_cast hqT)
  have hge : A (q : ℝ) ω ≤ A (ρ : ℝ) ω :=
    hA_mono q.coe_nonneg ρ.coe_nonneg (by exact_mod_cast hq_le_ρ)
  have hle : A (ρ : ℝ) ω ≤ A (q : ℝ) ω := by
    by_contra hlt; push Not at hlt
    have hq_lt_ρ : (q : ℝ) < (ρ : ℝ) := lt_of_le_of_ne hq_le_ρ
      (fun h ↦ by rw [← h] at hlt; exact hlt.false)
    have hcont : ContinuousWithinAt (fun x ↦ A x ω) (Ici 0) (ρ : ℝ) := hA_cont (ρ : ℝ) ρ.coe_nonneg
    have hev : ∀ᶠ x in 𝓝[Ici (0 : ℝ)] (ρ : ℝ), A (q : ℝ) ω < A x ω :=
      hcont.eventually (Ioi_mem_nhds hlt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ_prop⟩ := hev
    let s : ℝ := max (q : ℝ) ((ρ : ℝ) - δ / 2)
    have hs_ge_q : (q : ℝ) ≤ s := le_max_left _ _
    have hs_lt_ρ : s < (ρ : ℝ) := max_lt hq_lt_ρ (by linarith)
    have hdist : dist s (ρ : ℝ) < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt_ρ)]
      have : (ρ : ℝ) - δ / 2 ≤ s := le_max_right _ _
      linarith
    have hAs := hδ_prop hdist (q.coe_nonneg.trans hs_ge_q)
    let s_nn : ℝ≥0 := ⟨s, q.coe_nonneg.trans hs_ge_q⟩
    have hs_flat : flatEndTau A q ω ≤ (s_nn : WithTop ℝ≥0) :=
      iInf_le_of_le s_nn (iInf_le_of_le ⟨by exact_mod_cast hs_ge_q, hAs⟩ le_rfl)
    have hρ_le_s : (ρ : WithTop ℝ≥0) ≤ (s_nn : WithTop ℝ≥0) := by
      rw [hρ_eq]; exact (min_le_left _ _).trans hs_flat
    rw [WithTop.coe_le_coe] at hρ_le_s
    exact absurd (show (ρ : ℝ) ≤ s from by exact_mod_cast hρ_le_s) hs_lt_ρ.not_ge
  exact le_antisymm hle hge

lemma ae_const_on_flat_interval {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {H : ℝ → Ω → ℕ} {A : ℝ → Ω → ℝ}
    (hℱ_rc : ℱ.IsRightContinuous) (hH_mono : ∀ ω, MonotoneOn (fun t ↦ H t ω) (Ici 0))
    (hH_rc : ∀ ω, ∀ t ≥ 0, ContinuousWithinAt (fun u ↦ H u ω) (Ici t) t)
    (hA0 : ∀ ω, A 0 ω = 0)
    (hA_adap : Adapted ℱ A) (hA_mono : ∀ ω, MonotoneOn (fun t ↦ A t ω) (Ici 0))
    (hA_cont : ∀ ω, ContinuousOn (fun t ↦ A t ω) (Ici 0))
    (hA_int : ∀ t, Integrable (A t) P)
    (hM : Martingale (fun t ω ↦ (H t ω : ℝ) - A t ω) ℱ P) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t → A (s : ℝ) ω = A (t : ℝ) ω → H (s : ℝ) ω = H (t : ℝ) ω := by
  have hqT_nn (q : ℚ) (hq : 0 ≤ q) (T : ℕ) : ∀ᵐ ω ∂P, (q : ℝ) ≤ (T : ℝ) →
      let qnn : ℝ≥0 := ⟨(q : ℝ), by exact_mod_cast hq⟩
      H ((min (flatEndTau A qnn ω) (T : WithTop ℝ≥0)).untopA : ℝ) ω = H (q : ℝ) ω := by
    let qnn : ℝ≥0 := ⟨(q : ℝ), by exact_mod_cast hq⟩
    by_cases hle : qnn ≤ (T : ℝ≥0)
    · let τ : Ω → WithTop ℝ≥0 := fun _ ↦ (qnn : WithTop ℝ≥0)
      let σ : Ω → WithTop ℝ≥0 := fun ω ↦ min (flatEndTau A qnn ω) (T : WithTop ℝ≥0)
      have hτ_st : IsStoppingTime (restrictNN ℱ) τ := isStoppingTime_const _ _
      have hσ_st : IsStoppingTime (restrictNN ℱ) σ :=
        (isStoppingTime_flatEndTau hℱ_rc hA_adap hA_cont qnn).min (isStoppingTime_const _ _)
      have hopt := bounded_optional_sampling hH_mono hH_rc hA0 hA_mono hA_cont hA_int hM
        hτ_st hσ_st (fun ω ↦ le_min (le_flatEndTau A qnn ω) (WithTop.coe_le_coe.mpr hle))
        (fun _ ↦ min_le_right _ _) (@MeasurableSet.univ Ω hτ_st.measurableSpace)
      simp only [Measure.restrict_univ] at hopt
      have hσ_int : Integrable
          (fun ω ↦ (H ((σ ω).untopA : ℝ) ω : ℝ) - A ((σ ω).untopA : ℝ) ω) P := by
        have hsm := aestronglyMeasurable_stoppedValue_of_le (P := P) hM.stronglyAdapted
          (fun ω t ht ↦ ((continuous_of_discreteTopology
            (f := (Nat.cast : ℕ → ℝ))).continuousAt.comp_continuousWithinAt
            (hH_rc ω t ht)).sub ((hA_cont ω t ht).mono (Ici_subset_Ici.mpr ht)))
          hσ_st (fun _ ↦ min_le_right _ _)
        refine ((hM.integrable (T : ℝ)).add ((hA_int (T : ℝ)).const_mul 2)).mono' hsm
          (ae_of_all _ fun ω ↦ ?_)
        have hσ_le_T : (σ ω).untopA ≤ (T : ℝ≥0) :=
          (WithTop.untopA_le_iff
            (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))).mpr (min_le_right _ _)
        have hH_le : (H ((σ ω).untopA : ℝ) ω : ℝ) ≤ (H (T : ℝ) ω : ℝ) :=
          Nat.cast_le.mpr
            (hH_mono ω (σ ω).untopA.coe_nonneg (Nat.cast_nonneg T) (by exact_mod_cast hσ_le_T))
        have hA_nn : 0 ≤ A ((σ ω).untopA : ℝ) ω := by
          rw [← hA0 ω]
          exact hA_mono ω le_rfl (σ ω).untopA.coe_nonneg (σ ω).untopA.coe_nonneg
        have hA_le : A ((σ ω).untopA : ℝ) ω ≤ A (T : ℝ) ω :=
          hA_mono ω (σ ω).untopA.coe_nonneg (Nat.cast_nonneg T) (by exact_mod_cast hσ_le_T)
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [show (0 : ℝ) ≤ H (T : ℝ) ω from Nat.cast_nonneg _],
          by linarith [show (0 : ℝ) ≤ H ((σ ω).untopA : ℝ) ω from Nat.cast_nonneg _]⟩
      have hq_coe : (qnn : ℝ) = (q : ℝ) := rfl
      have h_eq_fn : (fun ω ↦ (H ((σ ω).untopA : ℝ) ω : ℝ) - H (q : ℝ) ω) =
          fun ω ↦ ((H ((σ ω).untopA : ℝ) ω : ℝ) - A ((σ ω).untopA : ℝ) ω) -
            ((H (q : ℝ) ω : ℝ) - A (q : ℝ) ω) := by
        ext ω
        have hflat : A ((min (flatEndTau A qnn ω) (T : WithTop ℝ≥0)).untopA : ℝ) ω =
            A (qnn : ℝ) ω := by
          simpa using eval_min_flatEndTau hle (hA_mono ω) (hA_cont ω)
        dsimp only [σ]
        change _ = (H ((min (flatEndTau A qnn ω) (T : WithTop ℝ≥0)).untopA : ℝ) ω : ℝ) -
          A ((min (flatEndTau A qnn ω) (T : WithTop ℝ≥0)).untopA : ℝ) ω -
          ((H (q : ℝ) ω : ℝ) - A (q : ℝ) ω)
        rw [hflat, hq_coe]; ring
      have hint_diff : Integrable (fun ω ↦ (H ((σ ω).untopA : ℝ) ω : ℝ) - H (q : ℝ) ω) P := by
        rw [h_eq_fn]; exact hσ_int.sub (hM.integrable (q : ℝ))
      have h0 : ∫ ω, ((H ((σ ω).untopA : ℝ) ω : ℝ) - H (q : ℝ) ω) ∂P = 0 := by
        have hτ_untop : ∀ ω, (τ ω).untopA = qnn := fun ω ↦ by
          dsimp only [τ]
          rw [← WithTop.coe_inj, coe_untopA_eq WithTop.coe_ne_top]
        rw [h_eq_fn, integral_sub hσ_int (hM.integrable (q : ℝ))]
        simp only [hτ_untop] at hopt
        change ∫ ω, ((H ((σ ω).untopA : ℝ) ω : ℝ) - A ((σ ω).untopA : ℝ) ω) ∂P -
          ∫ ω, ((H (qnn : ℝ) ω : ℝ) - A (qnn : ℝ) ω) ∂P = 0
        rw [hq_coe] at *
        linarith
      have hnn : 0 ≤ᵐ[P] fun ω ↦ (H ((σ ω).untopA : ℝ) ω : ℝ) - H (q : ℝ) ω :=
        ae_of_all _ fun ω ↦ by
          have hq_le_σ : qnn ≤ (σ ω).untopA :=
            (WithTop.le_untopA_iff
              (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))).mpr
              (le_min (le_flatEndTau A qnn ω) (WithTop.coe_le_coe.mpr hle))
          exact sub_nonneg.mpr (Nat.cast_le.mpr
            (hH_mono ω qnn.coe_nonneg (σ ω).untopA.coe_nonneg (by exact_mod_cast hq_le_σ)))
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hint_diff).mp h0] with ω hω _
      exact_mod_cast (sub_eq_zero.mp hω)
    · exact ae_of_all _ fun _ h ↦
        absurd (show qnn ≤ (T : ℝ≥0) from by change (q : ℝ) ≤ (T : ℝ); exact h) hle
  have h_ae_all : ∀ᵐ ω ∂P, ∀ (q : {q : ℚ // 0 ≤ q}) (T : ℕ), (q.1 : ℝ) ≤ (T : ℝ) →
      H ((min (flatEndTau A ⟨(q.1 : ℝ), by exact_mod_cast q.2⟩ ω) (T : WithTop ℝ≥0)).untopA : ℝ)
        ω = H (q.1 : ℝ) ω :=
    ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun T ↦ hqT_nn q.1 q.2 T
  filter_upwards [h_ae_all] with ω hω
  intro s t hst hA_eq
  rcases eq_or_lt_of_le hst with rfl | hlt
  · rfl
  · obtain ⟨T, hT⟩ := exists_nat_gt (t : ℝ)
    have htT : t ≤ (T : ℝ≥0) := by exact_mod_cast hT.le
    have hcont := hH_rc ω (s : ℝ) s.coe_nonneg
    have hev : ∀ᶠ x in 𝓝[Ici (s : ℝ)] (s : ℝ), H x ω = H (s : ℝ) ω := by
      simpa [nhds_discrete] using hcont.tendsto
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ_prop⟩ := hev
    obtain ⟨q_rat : ℚ, hq1, hq2⟩ := exists_rat_btwn
      (lt_min (lt_add_of_pos_right (s : ℝ) hδ) (by exact_mod_cast hlt) :
        (s : ℝ) < min ((s : ℝ) + δ) (t : ℝ))
    have hq_nn : 0 ≤ q_rat := by exact_mod_cast s.coe_nonneg.trans hq1.le
    let qnn : ℝ≥0 := ⟨(q_rat : ℝ), by exact_mod_cast hq_nn⟩
    have hsq : (s : ℝ) < (q_rat : ℝ) := hq1
    have hqt : qnn < t := by exact_mod_cast hq2.trans_le (min_le_right _ _)
    have hq_le_T : (q_rat : ℝ) ≤ (T : ℝ) := (show (qnn : ℝ) ≤ t from by exact_mod_cast hqt.le).trans
      (by exact_mod_cast htT)
    have hHs_eq_Hq : H (q_rat : ℝ) ω = H (s : ℝ) ω := by
      apply hδ_prop
      · rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hsq)]
        exact sub_lt_iff_lt_add'.mpr (hq2.trans_le (min_le_left _ _))
      · exact hsq.le
    have hA_on_qt : ∀ r ∈ Icc qnn t, A (r : ℝ) ω = A (qnn : ℝ) ω := by
      intro r hr
      have hqr : (qnn : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.1
      have hrt : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr.2
      have h1 := hA_mono ω s.coe_nonneg r.coe_nonneg (hsq.le.trans hqr)
      have h2 := hA_mono ω r.coe_nonneg t.coe_nonneg hrt
      have h3 := hA_mono ω s.coe_nonneg qnn.coe_nonneg hsq.le
      have h4 := hA_mono ω qnn.coe_nonneg r.coe_nonneg hqr
      dsimp only at h1 h2 h3 h4
      linarith
    have ht_le_flat : (t : WithTop ℝ≥0) ≤ flatEndTau A qnn ω := by
      refine le_iInf fun u ↦ le_iInf fun ⟨hqu, hu_gt⟩ ↦ ?_
      by_contra hlt'; push Not at hlt'
      exact absurd (hA_on_qt u ⟨hqu, (WithTop.coe_lt_coe.mp hlt').le⟩) hu_gt.ne'
    have ht_le_min : t ≤ (min (flatEndTau A qnn ω) (T : WithTop ℝ≥0)).untopA :=
      (WithTop.le_untopA_iff
        (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))).mpr
        (le_min ht_le_flat (by exact_mod_cast htT))
    have hH_le : H (t : ℝ) ω ≤
        H ((min (flatEndTau A qnn ω) (T : WithTop ℝ≥0)).untopA : ℝ) ω :=
      hH_mono ω t.coe_nonneg (NNReal.coe_nonneg _) (by exact_mod_cast ht_le_min)
    have hH_ge : H (q_rat : ℝ) ω ≤ H (t : ℝ) ω :=
      hH_mono ω qnn.coe_nonneg t.coe_nonneg (by exact_mod_cast hqt.le)
    rw [hω ⟨q_rat, hq_nn⟩ T hq_le_T] at hH_le
    rw [← hHs_eq_Hq]
    exact le_antisymm hH_ge hH_le

lemma martingale_rightCont_of_rightContinuous {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {H : ℝ → Ω → ℕ}
    {A : ℝ → Ω → ℝ} (hH_mono : ∀ ω, MonotoneOn (fun t ↦ H t ω) (Ici 0))
    (hH_rc : ∀ ω, ∀ t ≥ 0, ContinuousWithinAt (fun u ↦ H u ω) (Ici t) t)
    (hA0 : ∀ ω, A 0 ω = 0) (hA_mono : ∀ ω, MonotoneOn (fun t ↦ A t ω) (Ici 0))
    (hA_cont : ∀ ω, ContinuousOn (fun t ↦ A t ω) (Ici 0))
    (hA_int : ∀ t, Integrable (A t) P)
    (hH_nonpos : ∀ r ≤ 0, ∀ ω, H r ω = 0) (hA_nonpos : ∀ r ≤ 0, ∀ ω, A r ω = 0)
    (hM : Martingale (fun t ω ↦ (H t ω : ℝ) - A t ω) ℱ P) :
    Martingale (fun t ω ↦ (H t ω : ℝ) - A t ω) ℱ.rightCont P := by
  let X (t : ℝ) (ω : Ω) : ℝ := (H t ω : ℝ) - A t ω
  have hX_sad : StronglyAdapted ℱ.rightCont X :=
    fun t ↦ (hM.stronglyAdapted t).mono (ℱ.le_rightCont t)
  refine ⟨hX_sad, fun s t hst ↦ ?_⟩
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact (condExp_of_stronglyMeasurable (ℱ.rightCont.le s) (hX_sad s)
      (hM.integrable s)).eventuallyEq
  · refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.rightCont.le s) (hM.integrable t)
      (fun _ _ _ ↦ (hM.integrable s).integrableOn) (fun B hB _ ↦ ?_)
      ⟨_, hX_sad s, ae_eq_refl _⟩).symm
    let uₙ : ℕ → ℝ := fun k ↦ s + (t - s) / ((k : ℝ) + 2)
    have hu_gt (k : ℕ) : s < uₙ k := by
      have : 0 < (t - s) / ((k : ℝ) + 2) := div_pos (sub_pos.mpr hlt) (by positivity)
      linarith [show uₙ k = s + (t - s) / ((k : ℝ) + 2) from rfl]
    have hu_le (k : ℕ) : uₙ k ≤ t := by
      have h1 : (t - s) / ((k : ℝ) + 2) ≤ t - s :=
        div_le_self (sub_nonneg.mpr hlt.le) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith [show uₙ k = s + (t - s) / ((k : ℝ) + 2) from rfl]
    have hB_mem (k : ℕ) : MeasurableSet[ℱ (uₙ k)] B :=
      (ℱ.rightCont_eq s ▸ iInf₂_le (uₙ k) (hu_gt k)) B hB
    have heq_k (k : ℕ) : ∫ ω in B, X (uₙ k) ω ∂P = ∫ ω in B, X t ω ∂P := by
      dsimp only [X]
      exact hM.setIntegral_eq (hu_le k) (hB_mem k)
    let T_hi : ℝ := max t 0 + 1
    have hT_hi_nn : 0 ≤ T_hi := by dsimp only [T_hi]; linarith [le_max_right t 0]
    let bound (ω : Ω) : ℝ := (H T_hi ω : ℝ) + A T_hi ω
    have hbound_int : Integrable bound P := by
      have : bound = (fun ω ↦ ((H T_hi ω : ℝ) - A T_hi ω) + 2 * A T_hi ω) := by
        ext ω; simp [bound]; ring
      rw [this]; exact (hM.integrable T_hi).add ((hA_int T_hi).const_mul 2)
    have h_dom (k : ℕ) : ∀ ω, |X (uₙ k) ω| ≤ bound ω := by
      intro ω
      rcases le_or_gt (uₙ k) 0 with hk0 | hk0
      · simp [X, hH_nonpos _ hk0 ω, hA_nonpos _ hk0 ω]
        have hH0 : (0 : ℝ) ≤ (H T_hi ω : ℝ) := Nat.cast_nonneg _
        have hA0' : 0 ≤ A T_hi ω := by
          rw [← hA0 ω]; exact hA_mono ω le_rfl hT_hi_nn hT_hi_nn
        linarith
      · have hle_T : uₙ k ≤ T_hi :=
          (hu_le k).trans (by dsimp only [T_hi]; linarith [le_max_left t 0])
        have hH_le : (H (uₙ k) ω : ℝ) ≤ (H T_hi ω : ℝ) :=
          Nat.cast_le.mpr (hH_mono ω hk0.le hT_hi_nn hle_T)
        have hA_nn : 0 ≤ A (uₙ k) ω := by rw [← hA0 ω]; exact hA_mono ω le_rfl hk0.le hk0.le
        have hA_le : A (uₙ k) ω ≤ A T_hi ω :=
          hA_mono ω hk0.le hT_hi_nn hle_T
        rw [abs_le]
        exact ⟨by linarith [show (0 : ℝ) ≤ H T_hi ω from Nat.cast_nonneg _],
          by linarith [show (0 : ℝ) ≤ H (uₙ k) ω from Nat.cast_nonneg _]⟩
    have h_lim : ∀ ω, Tendsto (fun k ↦ X (uₙ k) ω) atTop (𝓝 (X s ω)) := by
      intro ω
      have hu_lim : Tendsto uₙ atTop (𝓝[≥] s) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k ↦ (hu_gt k).le⟩
        have hdiv : Tendsto (fun k : ℕ ↦ (t - s) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [uₙ] using tendsto_const_nhds.add hdiv
      rcases lt_or_ge s 0 with hs_neg | hs_nn
      · refine Tendsto.congr' ?_ tendsto_const_nhds
        have hev : ∀ᶠ k in atTop, uₙ k ≤ 0 :=
          (tendsto_nhdsWithin_iff.1 hu_lim).1 (Iic_mem_nhds hs_neg)
        filter_upwards [hev] with k hk
        simp [X, hH_nonpos _ hk ω, hA_nonpos _ hk ω, hH_nonpos _ hs_neg.le ω,
          hA_nonpos _ hs_neg.le ω]
      · have h1 : ContinuousWithinAt (fun u ↦ (H u ω : ℝ)) (Ici s) s :=
          (continuous_of_discreteTopology
            (f := (Nat.cast : ℕ → ℝ))).continuousAt.comp_continuousWithinAt (hH_rc ω s hs_nn)
        have h2 : ContinuousWithinAt (fun u ↦ A u ω) (Ici s) s :=
          (hA_cont ω s hs_nn).mono (Ici_subset_Ici.mpr hs_nn)
        exact (h1.sub h2).tendsto.comp hu_lim
    have h_int_tend : Tendsto (fun k ↦ ∫ ω in B, X (uₙ k) ω ∂P) atTop (𝓝 (∫ ω in B, X s ω ∂P)) :=
      tendsto_integral_of_dominated_convergence bound
        (fun k ↦ ((hM.stronglyAdapted (uₙ k)).mono (ℱ.le (uₙ k))).aestronglyMeasurable)
        hbound_int.integrableOn (fun k ↦ ae_of_all _ (h_dom k)) (ae_of_all _ h_lim)
    rw [show (fun k ↦ ∫ ω in B, X (uₙ k) ω ∂P) = fun _ ↦ ∫ ω in B, X t ω ∂P from
      funext heq_k] at h_int_tend
    change ∫ ω in B, X s ω ∂P = ∫ ω in B, X t ω ∂P
    exact tendsto_nhds_unique h_int_tend tendsto_const_nhds

lemma setIntegral_prod_snd_zero_of_condExp_zero {Ω Ω₀ : Type*}
    {mA : MeasurableSpace Ω} {mB : MeasurableSpace Ω₀}
    [m : MeasurableSpace Ω] [m₀ : MeasurableSpace Ω₀] {P : Measure Ω} {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P₀]
    (hmA : mA ≤ m) (hmB : mB ≤ m₀)
    {Y : Ω₀ → ℝ} (hY_int : Integrable Y P₀) (hY_cond : P₀[Y | mB] =ᵐ[P₀] 0) :
    (P.prod P₀)[fun ω' : Ω × Ω₀ ↦ Y ω'.2 | mA.comap Prod.fst ⊔ mB.comap Prod.snd] =ᵐ[P.prod P₀]
      0 := by
  have hY_prod_int : Integrable (fun ω' : Ω × Ω₀ ↦ Y ω'.2) (P.prod P₀) :=
    ((measurePreserving_snd (μ := P) (ν := P₀)).map_eq ▸ hY_int).comp_measurable measurable_snd
  have hm_sup : mA.comap Prod.fst ⊔ mB.comap Prod.snd ≤ MeasurableSpace.prod m m₀ :=
    sup_le (MeasurableSpace.comap_mono hmA |>.trans measurable_fst.comap_le)
      (MeasurableSpace.comap_mono hmB |>.trans measurable_snd.comap_le)
  have h_rect (A : Set Ω) (hA : MeasurableSet[mA] A) (B : Set Ω₀) (hB : MeasurableSet[mB] B) :
      ∫ ω' in A ×ˢ B, Y ω'.2 ∂(P.prod P₀) = 0 := by
    have h1 : ∫ ω' in A ×ˢ B, Y ω'.2 ∂(P.prod P₀) =
        (∫ _ in A, (1 : ℝ) ∂P) * ∫ ω₀ in B, Y ω₀ ∂P₀ := by
      simpa using setIntegral_prod_mul (1 : Ω → ℝ) Y A B
    have hB_int : ∫ ω₀ in B, Y ω₀ ∂P₀ = 0 := by
      rw [← setIntegral_condExp hmB hY_int hB,
        setIntegral_congr_ae (hmB B hB) (hY_cond.mono fun ω₀ hω₀ _ ↦ hω₀)]
      simp
    rw [h1, hB_int, mul_zero]
  let PiSys : Set (Set (Ω × Ω₀)) :=
    {S | ∃ A B, MeasurableSet[mA] A ∧ MeasurableSet[mB] B ∧ S = A ×ˢ B}
  have hPi_pi : IsPiSystem PiSys := by
    rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, Set.prod_inter_prod⟩
  have hPi_gen : mA.comap Prod.fst ⊔ mB.comap Prod.snd = MeasurableSpace.generateFrom PiSys := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · rintro _ ⟨A, hA, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨A, univ, hA, @MeasurableSet.univ Ω₀ mB,
        by ext ⟨x, y⟩; simp⟩
    · rintro _ ⟨B, hB, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨univ, B, @MeasurableSet.univ Ω mA, hB,
        by ext ⟨x, y⟩; simp⟩
    · rintro _ ⟨A, B, hA, hB, rfl⟩
      rw [show A ×ˢ B = (Prod.fst ⁻¹' A) ∩ (Prod.snd ⁻¹' B) from rfl]
      exact ((le_sup_left : mA.comap Prod.fst ≤ mA.comap Prod.fst ⊔ mB.comap Prod.snd) _
          (MeasurableSpace.measurableSet_comap.mpr ⟨A, hA, rfl⟩)).inter
        ((le_sup_right : mB.comap Prod.snd ≤ mA.comap Prod.fst ⊔ mB.comap Prod.snd) _
          (MeasurableSpace.measurableSet_comap.mpr ⟨B, hB, rfl⟩))
  have h_all (S : Set (Ω × Ω₀)) (hS : MeasurableSet[mA.comap Prod.fst ⊔ mB.comap Prod.snd] S) :
      ∫ ω' in S, Y ω'.2 ∂(P.prod P₀) = 0 := by
    refine @MeasurableSpace.induction_on_inter (Ω × Ω₀)
      (mA.comap Prod.fst ⊔ mB.comap Prod.snd)
      (fun S _ ↦ ∫ ω' in S, Y ω'.2 ∂(P.prod P₀) = 0)
      PiSys hPi_gen hPi_pi ?_ ?_ ?_ ?_ S hS
    · simp
    · rintro _ ⟨A, B, hA, hB, rfl⟩; exact h_rect A hA B hB
    · intro S hS' ih
      have h_univ : ∫ ω' in (univ : Set (Ω × Ω₀)), Y ω'.2 ∂(P.prod P₀) = 0 := by
        simpa using h_rect univ (@MeasurableSet.univ Ω mA) univ (@MeasurableSet.univ Ω₀ mB)
      have h_add := setIntegral_compl (hm_sup S hS') hY_prod_int
      rw [Measure.restrict_univ] at h_univ
      linarith
    · intro f hf_disj hf_meas ih
      rw [integral_iUnion (fun i ↦ hm_sup _ (hf_meas i)) hf_disj hY_prod_int.integrableOn]
      simp only [ih, tsum_zero]
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm_sup hY_prod_int
    (fun _ _ _ ↦ integrableOn_zero) (fun S hS _ ↦ ?_)
    ⟨0, stronglyMeasurable_zero, ae_eq_refl _⟩).symm
  simp only [integral_zero]
  exact (h_all S hS).symm

lemma condExp_prod_fst_zero_of_condExp_zero {Ω Ω₀ : Type*}
    {mA : MeasurableSpace Ω} [m : MeasurableSpace Ω] [m₀ : MeasurableSpace Ω₀]
    {P : Measure Ω} {P₀ : Measure Ω₀} [IsProbabilityMeasure P] [IsProbabilityMeasure P₀]
    (hmA : mA ≤ m)
    {X : Ω → ℝ} (hX_int : Integrable X P) (hX_cond : P[X | mA] =ᵐ[P] 0) :
    (P.prod P₀)[fun ω' : Ω × Ω₀ ↦ X ω'.1 | mA.comap Prod.fst] =ᵐ[P.prod P₀] 0 := by
  have hX_prod_int : Integrable (fun ω' : Ω × Ω₀ ↦ X ω'.1) (P.prod P₀) :=
    ((measurePreserving_fst (μ := P) (ν := P₀)).map_eq ▸ hX_int).comp_measurable measurable_fst
  have hm_le : mA.comap Prod.fst ≤ MeasurableSpace.prod m m₀ :=
    (MeasurableSpace.comap_mono hmA).trans measurable_fst.comap_le
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le hX_prod_int
    (fun _ _ _ ↦ integrableOn_zero) (fun S hS _ ↦ ?_)
    ⟨0, stronglyMeasurable_zero, ae_eq_refl _⟩).symm
  rcases hS with ⟨A, hA, rfl⟩
  have hS_eq : Prod.fst ⁻¹' A = A ×ˢ (univ : Set Ω₀) := Set.ext fun ⟨_, _⟩ ↦ by simp
  rw [hS_eq]
  have h1 : ∫ ω' in A ×ˢ (univ : Set Ω₀), X ω'.1 ∂(P.prod P₀) =
      (∫ ω in A, X ω ∂P) * ∫ _ in (univ : Set Ω₀), (1 : ℝ) ∂P₀ := by
    simpa using setIntegral_prod_mul (μ := P) (ν := P₀) X (1 : Ω₀ → ℝ) A (univ : Set Ω₀)
  have hA_int : ∫ ω in A, X ω ∂P = 0 := by
    rw [← setIntegral_condExp hmA hX_int hA,
      setIntegral_congr_ae (hmA A hA) (hX_cond.mono fun ω hω _ ↦ hω)]
    simp
  simp [h1, hA_int]

end OptionalSamplingAndFlatSpots

end Papers.arxiv_2511_13554
