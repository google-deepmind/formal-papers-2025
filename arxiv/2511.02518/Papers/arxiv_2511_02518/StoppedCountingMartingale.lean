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

public import PaperLib.Probability.Martingale.Transform.Isometry
public import PaperLib.Probability.PointProcess.CountingIntensity.Basic
public import PaperLib.Probability.PointProcess.HawkesCluster.OrderlyBridge

import TauCeti.MeasureTheory.Function.ConditionalExpectation.UniformIntegrable
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Stopped Right-Continuous Martingales, Hitting-Time Localization, and Dyadic Transforms

Formalization of stopped right-continuous `ℝ≥0`-martingales, first-exceedance stopping times for
counting plus integrated-intensity processes, pathwise localization bounds, and the dyadic
martingale-transform `L²` bound supporting Appendix A of Paulin Aubert, Etienne Chevalier, and
Vathana Ly Vath, *Option market making with hedging-induced market impact*
(`main.tex`, `arXiv:2511.02518v2`, Appendix A.1).

## Main declarations

- `martingale_stoppedProcess_of_rc`: stopping any `ℝ≥0`-indexed right-continuous real martingale
  at an arbitrary stopping time preserves the martingale property.
- `firstExceedTime`, `firstExceedTime_def`, `firstExceedTime_apply`, `firstExceedTime_le_iff`,
  `isStoppingTime_firstExceedTime`: first hitting time `σ_K = inf {t ≥ 0 | K ≤ N_t + Λ_t}`.
- `stoppedProcess_firstExceedTime_bounds`: pathwise `Λ_{t ∧ σ_K} ≤ K` and `N_{t ∧ σ_K} ≤ K + 1`.
- `stopped_martingale_dyadic_transform_sq_le`: dyadic quadratic variation identity and bounded
  martingale-transform `L²` inequality on `[0, t]`.

## Source correspondence

- `main.tex` Appendix A.1 (`LEM:market_making_inventory_moments`,
  `LEM:market_making_hawkes_bounds_with_intervention`, `PROP:market_making_state_moment_bounds`):
  localization and martingale-isometry foundations.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_02518

/-! ### 1. Stopped right-continuous martingales and hitting-time localization -/

section StoppedMartingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Stopping an `ℝ≥0`-indexed right-continuous real martingale at any stopping time preserves the
martingale property without requiring right-continuity of the filtration. -/
theorem martingale_stoppedProcess_of_rc {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (hX : Martingale X ℱ μ)
    (hrc : ∀ ω (t : ℝ≥0), ContinuousWithinAt (fun u ↦ X u ω) (Ici t) t)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) :
    Martingale (stoppedProcess X σ) ℱ μ := by
  let σn (n : ℕ) (ω : Ω) : WithTop ℝ≥0 := TauCeti.dyadicCeilTime n (σ ω)
  have hσn (n : ℕ) : IsStoppingTime ℱ (σn n) := hσ.dyadicCeilTime n
  have hcn (n : ℕ) : (range (σn n)).Countable := TauCeti.countable_range_dyadicCeilTime σ n
  have hMn (n : ℕ) : Martingale (stoppedProcess X (σn n)) ℱ μ :=
    hX.stoppedProcess_of_countable_range (hσn n) (hcn n)
  have htend (t : ℝ≥0) (ω : Ω) :
      Tendsto (fun n ↦ stoppedProcess X (σn n) t ω) atTop (𝓝 (stoppedProcess X σ t ω)) :=
    TauCeti.tendsto_stoppedProcess_dyadicCeilTime X σ t ω (hrc ω _)
  have hadap : StronglyAdapted ℱ (stoppedProcess X σ) := fun t ↦
    stronglyMeasurable_of_tendsto atTop (fun n ↦ (hMn n).stronglyAdapted t)
      (tendsto_pi_nhds.mpr (htend t))
  have hL1 (t : ℝ≥0) :
      Integrable (stoppedProcess X σ t) μ ∧
        Tendsto (fun n ↦ eLpNorm (stoppedProcess X (σn n) t - stoppedProcess X σ t) 1 μ)
          atTop (𝓝 0) := by
    let τn (n : ℕ) (ω : Ω) : WithTop ℝ≥0 := min (t : WithTop ℝ≥0) (σn n ω)
    have hτn (n : ℕ) : IsStoppingTime ℱ (τn n) := (isStoppingTime_const ℱ t).min (hσn n)
    have hcτn (n : ℕ) : (range (τn n)).Countable := by
      refine (hcn n).image (fun x ↦ min (t : WithTop ℝ≥0) x) |>.mono ?_
      rintro _ ⟨ω, rfl⟩
      exact ⟨σn n ω, ⟨ω, rfl⟩, rfl⟩
    have hae_cond (n : ℕ) :
        stoppedProcess X (σn n) t =ᵐ[μ] μ[X t | (hτn n).measurableSpace] := by
      rw [stoppedProcess_eq_stoppedValue]
      exact hX.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hτn n)
        (fun _ ↦ min_le_left _ _) (hcτn n)
    have hui_cond : UniformIntegrable (fun n ↦ μ[X t | (hτn n).measurableSpace]) 1 μ :=
      (hX.integrable t).uniformIntegrable_condExp fun n ↦ (hτn n).measurableSpace_le
    have hui : UniformIntegrable (fun n ↦ stoppedProcess X (σn n) t) 1 μ :=
      hui_cond.ae_eq fun n ↦ (hae_cond n).symm
    rcases hui with ⟨hui1, hlt⟩
    have hsm_lim : AEStronglyMeasurable (stoppedProcess X σ t) μ :=
      ((hadap t).mono (ℱ.le t)).aestronglyMeasurable
    have hmem : MemLp (stoppedProcess X σ t) 1 μ := by
      have hle : eLpNorm (stoppedProcess X σ t) 1 μ ≤
          ⨆ i, eLpNorm (stoppedProcess X (σn i) t) 1 μ :=
        Lp.eLpNorm_le_of_ae_tendsto
          (Eventually.of_forall fun n ↦
            le_iSup (fun i ↦ eLpNorm (stoppedProcess X (σn i) t) 1 μ) n)
          (fun n ↦ (((hMn n).stronglyMeasurable t).mono (ℱ.le t)).aestronglyMeasurable)
          hsm_lim (ae_of_all μ (htend t))
      exact lt_of_le_of_lt hle hlt
    refine ⟨memLp_one_iff_integrable.mp hmem, ?_⟩
    exact tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun n ↦ (((hMn n).stronglyMeasurable t).mono (ℱ.le t)).aestronglyMeasurable)
      hmem hui1 (ae_of_all μ (htend t))
  rw [hadap.martingale_iff_setIntegral_eq fun t ↦ (hL1 t).1]
  intro s t hst A hA
  have heq (n : ℕ) :
      ∫ ω in A, stoppedProcess X (σn n) s ω ∂μ =
        ∫ ω in A, stoppedProcess X (σn n) t ω ∂μ :=
    (hMn n).setIntegral_eq hst hA
  have hlim (u : ℝ≥0) :
      Tendsto (fun n ↦ ∫ ω in A, stoppedProcess X (σn n) u ω ∂μ)
        atTop (𝓝 (∫ ω in A, stoppedProcess X σ u ω ∂μ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbd (n : ℕ) :
        ‖(∫ ω in A, stoppedProcess X (σn n) u ω ∂μ) -
            (∫ ω in A, stoppedProcess X σ u ω ∂μ)‖ ≤
          (eLpNorm (stoppedProcess X (σn n) u - stoppedProcess X σ u) 1 μ).toReal := by
      have h1 := (hMn n).integrable u
      have h2 := (hL1 u).1
      rw [← integral_sub h1.integrableOn h2.integrableOn]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (setIntegral_le_integral (h1.sub h2).norm
        (ae_of_all μ fun _ ↦ norm_nonneg _)).trans_eq ?_
      rw [integral_norm_eq_lintegral_eNorm ((h1.sub h2).aestronglyMeasurable),
        eLpNorm_one_eq_lintegral_eNorm ((h1.sub h2).aestronglyMeasurable)]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_
    simpa only [ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hL1 u).2
  exact tendsto_nhds_unique (hlim s) ((hlim t).congr fun n ↦ (heq n).symm)

/-- First hitting time `σ_K(ω) = inf {t ≥ 0 | K ≤ N_t(ω) + Λ_t(ω)}` in `WithTop ℝ≥0`. -/
def firstExceedTime (N Λ : ℝ → Ω → ℝ) (K : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  sInf ((WithTop.some : ℝ≥0 → WithTop ℝ≥0) '' {t : ℝ≥0 | K ≤ N (t : ℝ) ω + Λ (t : ℝ) ω})

/-- Function-level unfolding of `firstExceedTime`. -/
theorem firstExceedTime_def (N Λ : ℝ → Ω → ℝ) (K : ℝ) :
    firstExceedTime N Λ K =
      fun ω ↦ sInf ((WithTop.some : ℝ≥0 → WithTop ℝ≥0) ''
        {t : ℝ≥0 | K ≤ N (t : ℝ) ω + Λ (t : ℝ) ω}) := by rfl

/-- Pointwise evaluation of `firstExceedTime`. -/
@[simp, grind =]
theorem firstExceedTime_apply (N Λ : ℝ → Ω → ℝ) (K : ℝ) (ω : Ω) :
    firstExceedTime N Λ K ω =
      sInf ((WithTop.some : ℝ≥0 → WithTop ℝ≥0) ''
        {t : ℝ≥0 | K ≤ N (t : ℝ) ω + Λ (t : ℝ) ω}) := by rfl

/-- Characterization `firstExceedTime N Λ K ω ≤ t ↔ K ≤ N t ω + Λ t ω` when `N + Λ` is monotone
and right-continuous on `[0, ∞)`. -/
theorem firstExceedTime_le_iff {N Λ : ℝ → Ω → ℝ} (K : ℝ)
    (hmono : ∀ ω, Monotone (fun t : ℝ≥0 ↦ N (t : ℝ) ω + Λ (t : ℝ) ω))
    (hrc : ∀ ω (t : ℝ≥0), ContinuousWithinAt (fun u : ℝ≥0 ↦ N (u : ℝ) ω + Λ (u : ℝ) ω) (Ici t) t)
    (ω : Ω) (t : ℝ≥0) :
    firstExceedTime N Λ K ω ≤ (t : WithTop ℝ≥0) ↔ K ≤ N (t : ℝ) ω + Λ (t : ℝ) ω := by
  let S : Set ℝ≥0 := {u : ℝ≥0 | K ≤ N (u : ℝ) ω + Λ (u : ℝ) ω}
  constructor
  · intro hle
    by_contra! hlt
    have hnot : ∀ u ∈ S, t < u := fun u hu ↦ by
      by_contra hle_ut
      exact hlt.not_ge (hu.trans (hmono ω (not_lt.mp hle_ut)))
    have hex_seq (n : ℕ) : ∃ u ∈ S, u < t + ((n + 1 : ℝ≥0)⁻¹) := by
      by_contra! hno
      have hlow : ∀ x ∈ ((WithTop.some : ℝ≥0 → WithTop ℝ≥0) '' S),
          ((t + (n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : WithTop ℝ≥0) ≤ x := by
        rintro _ ⟨u, hu, rfl⟩
        exact WithTop.coe_le_coe.mpr (hno u hu)
      have hbad := (le_sInf hlow).trans hle
      rw [WithTop.coe_le_coe] at hbad
      have hpos : (0 : ℝ≥0) < (n + 1 : ℝ≥0)⁻¹ := inv_pos.mpr (by positivity)
      exact (lt_add_of_pos_right t hpos).not_ge hbad
    choose u huS hult using hex_seq
    have hut : Tendsto u atTop (𝓝[≥] t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ (hnot _ (huS n)).le⟩
      have hadd : Tendsto (fun n : ℕ ↦ t + (n + 1 : ℝ≥0)⁻¹) atTop (𝓝 t) := by
        have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ : ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by simp [one_div]
        have hinv_nn : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ≥0)⁻¹ : ℝ≥0)) atTop (𝓝 0) := by
          rw [← NNReal.tendsto_coe]; simpa using hinv
        simpa using tendsto_const_nhds.add hinv_nn
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd
        (fun n ↦ (hnot _ (huS n)).le) (fun n ↦ (hult n).le)
    have hlim := (hrc ω t).tendsto.comp hut
    have hle_lim : K ≤ N (t : ℝ) ω + Λ (t : ℝ) ω :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall fun n ↦ huS n)
    exact hlt.not_ge hle_lim
  · intro hK
    exact sInf_le ⟨t, hK, rfl⟩

/-- `firstExceedTime N Λ K` is a stopping time for `filtrationNNReal ℱ` when `N` and `Λ` are
adapted on `[0, ∞)`, monotone, and right-continuous. -/
theorem isStoppingTime_firstExceedTime {ℱ : Filtration ℝ mΩ} {N Λ : ℝ → Ω → ℝ} (K : ℝ)
    (hN_ad : ∀ t ≥ 0, StronglyMeasurable[ℱ t] (N t))
    (hΛ_ad : ∀ t ≥ 0, StronglyMeasurable[ℱ t] (Λ t))
    (hmono : ∀ ω, Monotone (fun t : ℝ≥0 ↦ N (t : ℝ) ω + Λ (t : ℝ) ω))
    (hrc : ∀ ω (t : ℝ≥0), ContinuousWithinAt (fun u : ℝ≥0 ↦ N (u : ℝ) ω + Λ (u : ℝ) ω) (Ici t) t) :
    IsStoppingTime (filtrationNNReal ℱ) (firstExceedTime N Λ K) := by
  intro t
  have heq : {ω | firstExceedTime N Λ K ω ≤ (t : WithTop ℝ≥0)} =
      {ω | K ≤ N (t : ℝ) ω + Λ (t : ℝ) ω} := by
    ext ω; exact firstExceedTime_le_iff K hmono hrc ω t
  rw [heq]
  exact ((hN_ad (t : ℝ) t.coe_nonneg).measurable.add
    (hΛ_ad (t : ℝ) t.coe_nonneg).measurable) measurableSet_Ici

/-- Pathwise bounds for the stopped counting and integrated intensity processes at `σ_K`:
`Λ_{t ∧ σ_K} ≤ K` and `N_{t ∧ σ_K} ≤ K + 1` whenever `K ≥ 1`, `N_t = seqCountingProcess τ t`
with `0 < τ 0 ω`, and `Λ` is continuous, nondecreasing, with `Λ_0 = 0`. -/
theorem stoppedProcess_firstExceedTime_bounds {τ : ℕ → Ω → ℝ} {r : ℝ → Ω → ℝ}
    (hτ : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τ n ω)) (hτ0 : ∀ ω, 0 < τ 0 ω)
    (hr_nn : ∀ t ≥ 0, ∀ ω, 0 ≤ r t ω)
    (hr_int : ∀ t ≥ 0, ∀ ω, IntegrableOn (fun s ↦ r s ω) (Ioc 0 t))
    {K : ℝ} (hK : 1 ≤ K) (t : ℝ≥0) (ω : Ω) :
    let N := seqCountingProcess τ
    let Λ := integratedIntensity r
    let σ := firstExceedTime N Λ K
    let u : ℝ := ((min (t : WithTop ℝ≥0) (σ ω)).untopA : ℝ)
    0 ≤ u ∧ u ≤ (t : ℝ) ∧
      0 ≤ Λ u ω ∧ Λ u ω ≤ K ∧
      0 ≤ N u ω ∧ N u ω ≤ K + 1 := by
  intro N Λ σ u
  set u0 : ℝ≥0 := (min (t : WithTop ℝ≥0) (σ ω)).untopA
  have hu0_ne : min (t : WithTop ℝ≥0) (σ ω) ≠ ⊤ :=
    (lt_of_le_of_lt (min_le_left _ _) (WithTop.coe_lt_top t)).ne
  have hu0_coe : (u0 : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (σ ω) :=
    le_antisymm ((WithTop.le_untopA_iff hu0_ne).mp le_rfl)
      ((WithTop.untopA_le_iff hu0_ne).mp le_rfl)
  have hu_le_t : u0 ≤ t := (WithTop.untopA_le_iff hu0_ne).mpr (min_le_left _ _)
  have hN_nn (ω' : Ω) (s : ℝ) : 0 ≤ N s ω' := tsum_nonneg fun _ ↦
    Set.indicator_apply_nonneg fun _ ↦ zero_le_one
  have hΛ_nn (ω' : Ω) (s : ℝ) : 0 ≤ Λ s ω' := by
    rcases le_or_gt s 0 with hs | hs
    · dsimp only [Λ]; rw [integratedIntensity_eq_zero_of_nonpos r hs]
    · exact setIntegral_nonneg measurableSet_Ioc fun v hv ↦ hr_nn v hv.1.le ω'
  have hΛ_mono (ω' : Ω) : Monotone (fun s : ℝ≥0 ↦ Λ (s : ℝ) ω') := fun a b hab ↦
    setIntegral_mono_set (hr_int b b.coe_nonneg ω')
      (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ hr_nn v hv.1.le ω')
      (Eventually.of_forall (Ioc_subset_Ioc_right hab))
  have hN_mono (ω' : Ω) : Monotone (fun s : ℝ≥0 ↦ N (s : ℝ) ω') := fun a b hab ↦ by
    dsimp only [N]
    rw [seqCountingProcess_eq_epochCount (hτ ω') a, seqCountingProcess_eq_epochCount (hτ ω') b]
    exact_mod_cast epochCount_mono (hτ ω') hab
  have hN_rc (ω' : Ω) (s : ℝ≥0) :
      ContinuousWithinAt (fun x : ℝ≥0 ↦ N (x : ℝ) ω') (Ici s) s := by
    have hcont : ContinuousWithinAt (fun x : ℝ ↦ (epochCount (fun n ↦ τ n ω') x : ℝ))
        (Ici (s : ℝ)) (s : ℝ) :=
      continuous_bot.continuousAt.comp_continuousWithinAt
        (continuousWithinAt_Ici_epochCount (hτ ω') s)
    have heq : (fun x : ℝ≥0 ↦ N (x : ℝ) ω') =
        fun x : ℝ≥0 ↦ (epochCount (fun n ↦ τ n ω') (x : ℝ) : ℝ) :=
      funext fun x ↦ seqCountingProcess_eq_epochCount (hτ ω') x
    rw [heq]
    exact hcont.comp NNReal.continuous_coe.continuousWithinAt (fun _ hx ↦ hx)
  have hΛ_cont (ω' : Ω) (T : ℝ≥0) : ContinuousOn (fun x : ℝ ↦ Λ x ω') (Icc 0 (T : ℝ)) := by
    have hIcc : IntegrableOn (fun s ↦ r s ω') (Icc 0 (T : ℝ)) := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact hr_int T T.coe_nonneg ω'
    exact (intervalIntegral.continuousOn_primitive hIcc).congr fun x _ ↦
      integratedIntensity_apply r x ω'
  have hΛ_rc (ω' : Ω) (s : ℝ≥0) :
      ContinuousWithinAt (fun x : ℝ≥0 ↦ Λ (x : ℝ) ω') (Ici s) s := by
    have hcon := ((hΛ_cont ω' (s + 1)).continuousWithinAt (x := (s : ℝ)) ⟨s.coe_nonneg, by simp⟩)
    have hsub : ContinuousWithinAt (fun x : ℝ ↦ Λ x ω')
        (Icc (s : ℝ) ((s + 1 : ℝ≥0) : ℝ)) (s : ℝ) :=
      hcon.mono (Icc_subset_Icc_left s.coe_nonneg)
    have hlim : Tendsto (fun x : ℝ≥0 ↦ (x : ℝ)) (𝓝[Ici s] s)
        (𝓝[Icc (s : ℝ) ((s + 1 : ℝ≥0) : ℝ)] (s : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      have hlt : (s : ℝ) < ((s + 1 : ℝ≥0) : ℝ) := by simp
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin] with x hx1 hx2
      exact ⟨hx2, hx1.le⟩
    exact hsub.tendsto.comp hlim
  have hmono_sum (ω' : Ω) : Monotone (fun s : ℝ≥0 ↦ N (s : ℝ) ω' + Λ (s : ℝ) ω') :=
    (hN_mono ω').add (hΛ_mono ω')
  have hrc_sum (ω' : Ω) (s : ℝ≥0) :
      ContinuousWithinAt (fun x : ℝ≥0 ↦ N (x : ℝ) ω' + Λ (x : ℝ) ω') (Ici s) s :=
    (hN_rc ω' s).add (hΛ_rc ω' s)
  refine ⟨u0.coe_nonneg, NNReal.coe_le_coe.mpr hu_le_t, hΛ_nn ω u, ?_, hN_nn ω u, ?_⟩
  · by_cases h0 : u0 = 0
    · have hu_eq0 : u = 0 := congrArg NNReal.toReal h0
      dsimp only [Λ]; rw [hu_eq0, integratedIntensity_zero]; linarith
    · have hu0_pos : 0 < u0 := pos_iff_ne_zero.mpr h0
      have hlt_all : ∀ v : ℝ≥0, v < u0 → N (v : ℝ) ω + Λ (v : ℝ) ω < K := by
        intro v hv
        have hv_lt_σ : (v : WithTop ℝ≥0) < σ ω :=
          (WithTop.coe_lt_coe.mpr hv).trans_le (hu0_coe ▸ min_le_right _ _)
        by_contra! hge
        exact hv_lt_σ.not_ge ((firstExceedTime_le_iff K hmono_sum hrc_sum ω v).mpr hge)
      have hΛ_le_of_lt : ∀ v : ℝ≥0, v < u0 → Λ (v : ℝ) ω ≤ K := fun v hv ↦ by
        linarith [hlt_all v hv, hN_nn ω (v : ℝ)]
      have hcon : ContinuousWithinAt (fun x : ℝ ↦ Λ x ω) (Icc 0 (u0 : ℝ)) (u0 : ℝ) :=
        (hΛ_cont ω u0).continuousWithinAt ⟨u0.coe_nonneg, le_rfl⟩
      obtain ⟨vn, _, hvn_mem, hvn_lim⟩ :=
        exists_seq_strictMono_tendsto' (hu0_pos : (0 : ℝ≥0) < u0)
      have hlim_real : Tendsto (fun n ↦ (vn n : ℝ)) atTop (𝓝[Icc 0 (u0 : ℝ)] (u0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨NNReal.continuous_coe.continuousAt.tendsto.comp hvn_lim, ?_⟩
        exact Eventually.of_forall fun n ↦ ⟨(vn n).coe_nonneg, (hvn_mem n).2.le⟩
      exact le_of_tendsto (hcon.tendsto.comp hlim_real)
        (Eventually.of_forall fun n ↦ hΛ_le_of_lt (vn n) (hvn_mem n).2)
  · by_cases h0 : u0 = 0
    · have hu_eq0 : u = 0 := congrArg NNReal.toReal h0
      dsimp only [N]
      rw [hu_eq0, seqCountingProcess_eq_epochCount (hτ ω) 0,
        epochCount_zero_of_pos (hτ ω) (hτ0 ω), Nat.cast_zero]
      linarith
    · have hu0_pos : 0 < u0 := pos_iff_ne_zero.mpr h0
      obtain ⟨δ, hδ, hunit⟩ := exists_unit_jump_epochCount (hτ ω) u
      let v : ℝ≥0 := ⟨max 0 (u - δ / 2), le_max_left _ _⟩
      have hv_lt : v < u0 := by
        rw [← NNReal.coe_lt_coe]
        change max 0 (u - δ / 2) < u
        exact max_lt (NNReal.coe_pos.mpr hu0_pos) (by linarith)
      have hlt_K : N (v : ℝ) ω + Λ (v : ℝ) ω < K := by
        have hv_lt_σ : (v : WithTop ℝ≥0) < σ ω :=
          (WithTop.coe_lt_coe.mpr hv_lt).trans_le (hu0_coe ▸ min_le_right _ _)
        by_contra! hge
        exact hv_lt_σ.not_ge ((firstExceedTime_le_iff K hmono_sum hrc_sum ω v).mpr hge)
      have hNv_le : N (v : ℝ) ω ≤ K := by linarith [hΛ_nn ω (v : ℝ)]
      have hv_ge : u - δ < (v : ℝ) := by
        change u - δ < max 0 (u - δ / 2)
        exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hdiff := hunit (v : ℝ) hv_ge (NNReal.coe_lt_coe.mpr hv_lt)
      have hNu : N u ω = (epochCount (fun n ↦ τ n ω) u : ℝ) :=
        seqCountingProcess_eq_epochCount (hτ ω) u
      have hNv : N (v : ℝ) ω = (epochCount (fun n ↦ τ n ω) (v : ℝ) : ℝ) :=
        seqCountingProcess_eq_epochCount (hτ ω) (v : ℝ)
      have hsub : epochCount (fun n ↦ τ n ω) u ≤ epochCount (fun n ↦ τ n ω) (v : ℝ) + 1 := by
        omega
      have hsub_r : N u ω ≤ N (v : ℝ) ω + 1 := by
        rw [hNu, hNv]; exact_mod_cast hsub
      linarith

end StoppedMartingale

/-! ### 2. Dyadic quadratic variation and martingale-transform $L^2$ bound -/

section DyadicTransform

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Dyadic quadratic-variation identity and bounded martingale-transform `L²` inequality for a
uniformly bounded `ℝ≥0`-martingale `M` vanishing at `0`. -/
theorem stopped_martingale_dyadic_transform_sq_le {ℱ : Filtration ℝ mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M (filtrationNNReal ℱ) μ)
    (hM0 : ∀ ω, M 0 ω = 0) (hM_bdd : ∃ C : ℝ, ∀ (u : ℝ≥0) (ω : Ω), |M u ω| ≤ C)
    {g : ℝ → ℝ} {t B : ℝ} (ht : 0 ≤ t) (hg_bdd : ∀ u ∈ Icc 0 t, |g u| ≤ B) (n : ℕ) :
    let grid (k : ℕ) : ℝ≥0 := ⟨(k : ℝ) * (2 : ℝ)⁻¹ ^ n * t, by positivity⟩
    (∫ ω, (M ⟨t, ht⟩ ω) ^ 2 ∂μ =
      ∑ k ∈ Finset.range (2 ^ n), ∫ ω, (M (grid (k + 1)) ω - M (grid k) ω) ^ 2 ∂μ) ∧
    ∫ ω, (∑ k ∈ Finset.range (2 ^ n),
        g (grid k : ℝ) * (M (grid (k + 1)) ω - M (grid k) ω)) ^ 2 ∂μ ≤
      B ^ 2 * ∫ ω, (M ⟨t, ht⟩ ω) ^ 2 ∂μ := by
  intro grid
  obtain ⟨C, hC⟩ := hM_bdd
  have hgrid_mono : Monotone grid := fun a b hab ↦ by
    change ((a : ℝ) * (2 : ℝ)⁻¹ ^ n * t) ≤ (b : ℝ) * (2 : ℝ)⁻¹ ^ n * t
    have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    gcongr
  have hgrid_zero : grid 0 = 0 := Subtype.ext (by simp [grid])
  have hgrid_end : grid (2 ^ n) = ⟨t, ht⟩ := by
    apply Subtype.ext
    change ((2 ^ n : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n * t = t
    rw [inv_pow, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (pow_ne_zero n (two_ne_zero' ℝ)),
      one_mul]
  let 𝒢 : Filtration ℕ mΩ :=
    { seq := fun k ↦ (filtrationNNReal ℱ) (grid k)
      mono' := fun a b hab ↦ (filtrationNNReal ℱ).mono (hgrid_mono hab)
      le' := fun k ↦ (filtrationNNReal ℱ).le (grid k) }
  let X : ℕ → Ω → ℝ := fun k ω ↦ M (grid k) ω
  have hX_mart : Martingale X 𝒢 μ :=
    ⟨fun k ↦ hM.stronglyAdapted (grid k), fun a b hab ↦ hM.condExp_ae_eq (hgrid_mono hab)⟩
  have hX_L2 (k : ℕ) : MemLp (X k) 2 μ :=
    (memLp_const |C|).mono (((hX_mart.stronglyMeasurable k).mono (𝒢.le k)).aestronglyMeasurable)
      (ae_of_all μ fun ω ↦ by
        simpa [Real.norm_eq_abs] using (hC (grid k) ω).trans (le_abs_self C))
  have hpyth := hX_mart.integral_norm_sub_zero_sq_eq_quadraticVariation hX_L2 (2 ^ n)
  have hX0 : ∀ ω, X 0 ω = 0 := fun ω ↦ by simp [X, hgrid_zero, hM0]
  have hXt : (fun ω ↦ ‖X (2 ^ n) ω - X 0 ω‖ ^ 2) = fun ω ↦ (M ⟨t, ht⟩ ω) ^ 2 := by
    ext ω; simp [X, hgrid_end, hX0 ω, Real.norm_eq_abs, sq_abs]
  have hqv : ∫ ω, quadraticVariation X (2 ^ n) ω ∂μ =
      ∑ k ∈ Finset.range (2 ^ n), ∫ ω, (M (grid (k + 1)) ω - M (grid k) ω) ^ 2 ∂μ := by
    have hqv_eq : quadraticVariation X (2 ^ n) =
        fun ω ↦ ∑ k ∈ Finset.range (2 ^ n), (M (grid (k + 1)) ω - M (grid k) ω) ^ 2 := by
      ext ω; simp [quadraticVariation_def, X, Real.norm_eq_abs, sq_abs]
    rw [hqv_eq]
    refine integral_finsetSum (Finset.range (2 ^ n)) fun k _ ↦ ?_
    simpa [X, Real.norm_eq_abs, sq_abs] using ((hX_L2 (k + 1)).sub (hX_L2 k)).integrable_sq
  have hpart1 : ∫ ω, (M ⟨t, ht⟩ ω) ^ 2 ∂μ =
      ∑ k ∈ Finset.range (2 ^ n), ∫ ω, (M (grid (k + 1)) ω - M (grid k) ω) ^ 2 ∂μ := by
    rw [← hXt, hpyth, hqv]
  refine ⟨hpart1, ?_⟩
  let H : ℕ → Ω → ℝ := fun k _ ↦ if k = 0 then 0 else g (grid (k - 1) : ℝ)
  have hH_sm (k : ℕ) : StronglyMeasurable[𝒢 k] (H (k + 1)) := by
    change StronglyMeasurable[𝒢 k] (fun _ ↦ g (grid k : ℝ))
    exact stronglyMeasurable_const
  have hHL2 (k : ℕ) : MemLp (fun ω ↦ H (k + 1) ω • (X (k + 1) ω - X k ω)) 2 μ := by
    have hsm : (fun ω ↦ H (k + 1) ω • (X (k + 1) ω - X k ω)) =
        fun ω ↦ g (grid k : ℝ) • (X (k + 1) ω - X k ω) := by ext ω; simp [H]
    rw [hsm]
    exact ((hX_L2 (k + 1)).sub (hX_L2 k)).const_smul (g (grid k : ℝ))
  have hiso := (hX_mart.integral_norm_martingaleTransform_sq_eq hH_sm hHL2 (2 ^ n)).1
  have hmt_eq (ω : Ω) :
      ‖MeasureTheory.martingaleTransform H X (2 ^ n) ω‖ ^ 2 =
        (∑ k ∈ Finset.range (2 ^ n),
          g (grid k : ℝ) * (M (grid (k + 1)) ω - M (grid k) ω)) ^ 2 := by
    rw [martingaleTransform_def, Real.norm_eq_abs, sq_abs]
    simp [H, X, smul_eq_mul]
  simp_rw [hmt_eq] at hiso
  rw [hiso, hpart1, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk_le : k ≤ 2 ^ n := (Finset.mem_range.mp hk).le
  have hk_mem : (grid k : ℝ) ∈ Icc 0 t := by
    refine ⟨(grid k).coe_nonneg, ?_⟩
    have hle := hgrid_mono hk_le
    rw [hgrid_end] at hle
    exact NNReal.coe_le_coe.mpr hle
  have hgk_sq : g (grid k : ℝ) ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs (g (grid k : ℝ))]
    exact sq_le_sq' (by linarith [abs_nonneg (g (grid k : ℝ)), hg_bdd _ hk_mem])
      (hg_bdd _ hk_mem)
  have h_eq : ∫ ω, H (k + 1) ω ^ 2 * ‖X (k + 1) ω - X k ω‖ ^ 2 ∂μ =
      g (grid k : ℝ) ^ 2 * ∫ ω, (M (grid (k + 1)) ω - M (grid k) ω) ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all μ fun ω ↦ by
      simp [H, X, Real.norm_eq_abs, sq_abs])
  rw [h_eq]
  exact mul_le_mul_of_nonneg_right hgk_sq (integral_nonneg fun _ ↦ sq_nonneg _)

end DyadicTransform

end Papers.arxiv_2511_02518
