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

public import PaperLib.Probability.PointProcess.CountingIntensity.Survival
public import PaperLib.Probability.PointProcess.CountingIntensity.Watanabe
public import Papers.arxiv_2511_13554.RandomTimeChangeBase

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Process.Stopping
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Meyer's Random Time-Change Theorem for Counting Processes with Stochastic Intensity

This file proves the continuous-time random time-change theorem (Theorem 4.1,
Meyer 1971) on `[0, ∞)` (`random_time_change_of_isStochasticIntensity`) in Lean with standard
axioms: `timeChangeCount H Λ` is adapted to `timeChangeFiltration`, has `P`-a.e. monotone
right-continuous unit-jump paths, has independent `Poisson(u₂ - u₁)` increments, and has
stochastic intensity `1`. (The finite-horizon `[0, T]` extension lives in
`FiniteHorizonTimeChange`.)

## Main declarations

* `Papers.«arxiv-2511.13554».timeChangeFiltration`
* `Papers.«arxiv-2511.13554».timeChangeCount`
* `Papers.«arxiv-2511.13554».adapted_timeChangeCount`
* `Papers.«arxiv-2511.13554».random_time_change_of_isStochasticIntensity`

## Source correspondence

* Appendix / Theorem 4.1: time-changed unit-rate Poisson theorem on
  `[0, ∞)`.

## Formalization notes
None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_13554

open TauCeti TauCeti.Probability

private lemma coe_untopA_eq {ι : Type*} [Nonempty ι] {x : WithTop ι} (hx : x ≠ ⊤) :
    (x.untopA : WithTop ι) = x := by
  rw [WithTop.untopA_eq_untop hx, WithTop.coe_untop]

/-! ### 1. Time-Changed Unit-Rate Poisson Theorem -/

section TimeChangePoisson

/-- Time-changed filtration `𝒢_u = ℱ_{τ(u)}` on `ℝ`. -/
@[nolint defsWithUnderscore]
def timeChangeFiltration {Ω : Type*} {m : MeasurableSpace Ω} (ℱ : Filtration ℝ m)
    (hℱ_rc : ℱ.IsRightContinuous) (A : ℝ → Ω → ℝ) (hA_adap : Adapted ℱ A)
    (hA_cont : ∀ ω, ContinuousOn (fun t ↦ A t ω) (Ici 0)) : Filtration ℝ m where
  seq u := (isStoppingTime_timeChangeTau hℱ_rc hA_adap hA_cont u.toNNReal).measurableSpace
  mono' _ _ huv :=
    (isStoppingTime_timeChangeTau hℱ_rc hA_adap hA_cont _).measurableSpace_mono
      (isStoppingTime_timeChangeTau hℱ_rc hA_adap hA_cont _)
      (fun ω ↦ monotone_timeChangeTau A ω (Real.toNNReal_mono huv))
  le' u := (isStoppingTime_timeChangeTau hℱ_rc hA_adap hA_cont u.toNNReal).measurableSpace_le

/-- Time-changed counting process `Ñ_u = H(τ(u))` on `[0, ∞)`, equal to `0` for `u < 0`
or `τ(u) = ∞`. -/
@[nolint defsWithUnderscore]
def timeChangeCount {Ω : Type*} (H : ℝ → Ω → ℕ) (A : ℝ → Ω → ℝ) (u : ℝ) (ω : Ω) : ℕ :=
  if 0 ≤ u ∧ timeChangeTau A u.toNNReal ω ≠ ⊤ then
    H ((timeChangeTau A u.toNNReal ω).untopA : ℝ) ω
  else 0

lemma timeChangeCount_def {Ω : Type*} (H : ℝ → Ω → ℕ) (A : ℝ → Ω → ℝ) (u : ℝ) (ω : Ω) :
    timeChangeCount H A u ω =
      if 0 ≤ u ∧ timeChangeTau A u.toNNReal ω ≠ ⊤ then
        H ((timeChangeTau A u.toNNReal ω).untopA : ℝ) ω
      else 0 := by
  unfold timeChangeCount; rfl

lemma timeChangeCount_pos_eq {Ω : Type*} (H : ℝ → Ω → ℕ) (A : ℝ → Ω → ℝ) {u : ℝ} {ω : Ω}
    (hu : 0 ≤ u) (hfin : timeChangeTau A u.toNNReal ω ≠ ⊤) :
    timeChangeCount H A u ω = H ((timeChangeTau A u.toNNReal ω).untopA : ℝ) ω := by
  dsimp only [timeChangeCount]
  exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hu, hfin⟩)

lemma timeChangeCount_of_lt_zero {Ω : Type*} (H : ℝ → Ω → ℕ) (A : ℝ → Ω → ℝ) {u : ℝ} (ω : Ω)
    (hu : u < 0) :
    timeChangeCount H A u ω = 0 := by
  dsimp only [timeChangeCount]
  exact ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ (not_le.mpr hu) h.1)

lemma timeChangeCount_of_eq_top {Ω : Type*} (H : ℝ → Ω → ℕ) (A : ℝ → Ω → ℝ) (u : ℝ) {ω : Ω}
    (htop : timeChangeTau A u.toNNReal ω = ⊤) :
    timeChangeCount H A u ω = 0 := by
  dsimp only [timeChangeCount]
  exact ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ h.2 htop)

theorem adapted_timeChangeCount {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ m}
    (hℱ_rc : ℱ.IsRightContinuous) {H : ℝ → Ω → ℕ} {A : ℝ → Ω → ℝ}
    (hH_adap : Adapted ℱ H)
    (hH_rc : ∀ ω, ∀ t ≥ 0, ContinuousWithinAt (fun u ↦ H u ω) (Ici t) t)
    (hA_adap : Adapted ℱ A) (hA_cont : ∀ ω, ContinuousOn (fun t ↦ A t ω) (Ici 0)) :
    Adapted (timeChangeFiltration ℱ hℱ_rc A hA_adap hA_cont) (timeChangeCount H A) := by
  intro u
  by_cases hu : 0 ≤ u
  · let τ := timeChangeTau A u.toNNReal
    have hτ := isStoppingTime_timeChangeTau hℱ_rc hA_adap hA_cont u.toNNReal
    change Measurable[hτ.measurableSpace] (timeChangeCount H A u)
    refine @measurable_to_countable' ℕ Ω _ _ hτ.measurableSpace (timeChangeCount H A u) fun k ↦ ?_
    change MeasurableSet[hτ.measurableSpace] {ω | timeChangeCount H A u ω = k}
    have h_t (t : ℝ≥0) : MeasurableSet[restrictNN ℱ t]
        ({ω | timeChangeCount H A u ω = k} ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)}) := by
      let σₙ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (dyadicCeilTime n (τ ω)) (t : WithTop ℝ≥0)
      have hσ_st (n : ℕ) : IsStoppingTime (restrictNN ℱ) (σₙ n) :=
        (hτ.dyadicCeilTime n).min (isStoppingTime_const (restrictNN ℱ) t)
      have h_event : {ω | timeChangeCount H A u ω = k} ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)} =
          {ω | τ ω ≤ (t : WithTop ℝ≥0)} ∩
            ⋃ N : ℕ, ⋂ n ≥ N, {ω | H ((σₙ n ω).untopA : ℝ) ω = k} := by
        ext ω
        simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, mem_iInter]
        have h_lim_fn (hle : τ ω ≤ (t : WithTop ℝ≥0)) :
            ∀ᶠ n in atTop, H ((σₙ n ω).untopA : ℝ) ω = H ((τ ω).untopA : ℝ) ω := by
          have hfin : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
          have h_lim : Tendsto (fun n ↦ (σₙ n ω).untopA) atTop (𝓝[≥] (τ ω).untopA) := by
            have hσ_lim : Tendsto (fun n ↦ σₙ n ω) atTop (𝓝 (τ ω)) :=
              congrArg 𝓝 (min_eq_left hle) ▸
                ((tendsto_dyadicCeilTime (τ ω)).min tendsto_const_nhds)
            refine tendsto_nhdsWithin_iff.2 ⟨(WithTop.tendsto_untopA hfin).comp hσ_lim, ?_⟩
            exact Eventually.of_forall fun n ↦ by
              change (τ ω).untopA ≤ (σₙ n ω).untopA
              rw [← WithTop.coe_le_coe, coe_untopA_eq hfin,
                coe_untopA_eq (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))]
              exact le_min (le_dyadicCeilTime n _) hle
          have hrc := ((hH_rc ω _ (τ ω).untopA.coe_nonneg).comp
            NNReal.continuous_coe.continuousWithinAt (fun x hx ↦ by exact_mod_cast hx)).tendsto.comp
            h_lim
          simpa [nhds_discrete] using hrc
        constructor
        · rintro ⟨hHk, hle⟩
          have hfin : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
          have hHk' : H ((τ ω).untopA : ℝ) ω = k := by
            rwa [timeChangeCount_pos_eq H A hu hfin] at hHk
          have hev := h_lim_fn hle
          rw [eventually_atTop] at hev
          obtain ⟨N, hN⟩ := hev
          exact ⟨hle, N, fun n hn ↦ (hN n hn).trans hHk'⟩
        · rintro ⟨hle, N, hN⟩
          have hfin : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
          have hev := h_lim_fn hle
          rw [eventually_atTop] at hev
          obtain ⟨M, hM⟩ := hev
          refine ⟨?_, hle⟩
          rw [timeChangeCount_pos_eq H A hu hfin]
          exact (hM (max N M) (le_max_right _ _)).symm.trans (hN (max N M) (le_max_left _ _))
      rw [h_event]
      refine (hτ t).inter (MeasurableSet.iUnion fun N ↦ MeasurableSet.biInter (Set.to_countable _)
        fun n _ ↦ ?_)
      have hc_range : (range (σₙ n)).Countable :=
        ((countable_range_dyadicCeilTime τ n).image (fun x ↦ min x (t : WithTop ℝ≥0))).mono <| by
          rintro _ ⟨ω, rfl⟩; exact ⟨_, ⟨ω, rfl⟩, rfl⟩
      have h_decomp : {ω | H ((σₙ n ω).untopA : ℝ) ω = k} =
          ⋃ c ∈ range (σₙ n), {ω | σₙ n ω = c} ∩ {ω | H (c.untopA : ℝ) ω = k} := by
        ext ω; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_range, exists_prop]
        exact ⟨fun h ↦ ⟨σₙ n ω, ⟨ω, rfl⟩, rfl, h⟩, fun ⟨c, _, h1, h2⟩ ↦ h1 ▸ h2⟩
      rw [h_decomp]
      refine MeasurableSet.biUnion hc_range fun c hc ↦ ?_
      obtain ⟨ω₀, rfl⟩ := hc
      have hc_le : σₙ n ω₀ ≤ (t : WithTop ℝ≥0) := min_le_right _ _
      have hc_ne : σₙ n ω₀ ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hc_le
      have hc_real : ((σₙ n ω₀).untopA : ℝ) ≤ (t : ℝ) := by
        rw [NNReal.coe_le_coe]
        exact_mod_cast (WithTop.coe_le_coe.mp (coe_untopA_eq hc_ne ▸ hc_le))
      have h1 : MeasurableSet[restrictNN ℱ t] {ω | σₙ n ω = σₙ n ω₀} := by
        have hc_nn : (σₙ n ω₀).untopA ≤ t := by
          rw [← WithTop.coe_le_coe, coe_untopA_eq hc_ne]; exact hc_le
        have h_eq : {ω | σₙ n ω = σₙ n ω₀} =
            {ω | σₙ n ω = ((σₙ n ω₀).untopA : WithTop ℝ≥0)} := by
          ext ω; rw [coe_untopA_eq hc_ne]
        rw [h_eq]
        exact (restrictNN ℱ).mono hc_nn _ ((hσ_st n).measurableSet_eq (σₙ n ω₀).untopA)
      have h2 : MeasurableSet[restrictNN ℱ t] {ω | H ((σₙ n ω₀).untopA : ℝ) ω = k} :=
        ((hH_adap ((σₙ n ω₀).untopA : ℝ)).mono (ℱ.mono hc_real) le_rfl) (measurableSet_singleton k)
      exact h1.inter h2
    rw [IsStoppingTime.measurableSet]
    refine ⟨?_, h_t⟩
    have h_decomp : {ω | timeChangeCount H A u ω = k} =
        (if k = 0 then {ω | τ ω = ⊤} else ∅) ∪
          ⋃ N : ℕ, ({ω | timeChangeCount H A u ω = k} ∩
            {ω | τ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0)}) := by
      ext ω
      simp only [mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      constructor
      · intro hk
        by_cases hfin : τ ω = ⊤
        · left
          have h0 : timeChangeCount H A u ω = 0 := by
            dsimp only [timeChangeCount]
            exact ite_eq_right_of_eq_false _ _ (eq_false fun (h : 0 ≤ u ∧ τ ω ≠ ⊤) ↦ h.2 hfin)
          have hk0 : k = 0 := hk.symm.trans h0
          simp [hk0, hfin]
        · right
          obtain ⟨N, hN⟩ := exists_nat_gt ((τ ω).untopA : ℝ)
          refine ⟨N, hk, ?_⟩
          rw [← coe_untopA_eq hfin, WithTop.coe_le_coe]
          exact_mod_cast hN.le
      · rintro (hleft | ⟨N, hk, _⟩)
        · by_cases hk0 : k = 0
          · simp only [hk0, ↓reduceIte, mem_ofPred_eq] at hleft
            have h0 : timeChangeCount H A u ω = 0 := by
              dsimp only [timeChangeCount]
              exact ite_eq_right_of_eq_false _ _ (eq_false fun (h : 0 ≤ u ∧ τ ω ≠ ⊤) ↦ h.2 hleft)
            exact h0.trans hk0.symm
          · simp [hk0] at hleft
        · exact hk
    rw [h_decomp]
    refine @MeasurableSet.union Ω (⨆ t, (restrictNN ℱ) t) _ _ ?_
      (@MeasurableSet.iUnion Ω ℕ (⨆ t, (restrictNN ℱ) t) _ _ fun N ↦
        le_iSup (restrictNN ℱ) (N : ℝ≥0) _ (h_t (N : ℝ≥0)))
    split_ifs
    · exact hτ.measurableSet_eq_top'
    · exact @MeasurableSet.empty Ω (⨆ t, (restrictNN ℱ) t)
  · have h_const : timeChangeCount H A u = fun _ ↦ 0 := by
      ext ω; simp [timeChangeCount, hu]
    rw [h_const]; exact measurable_const

lemma ae_path_timeChangeCount {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {H : ℝ → Ω → ℕ} {A : ℝ → Ω → ℝ}
    (hℱ_rc : ℱ.IsRightContinuous) (hH_mono : ∀ ω, MonotoneOn (fun t ↦ H t ω) (Ici 0))
    (hH_rc : ∀ ω, ∀ t ≥ 0, ContinuousWithinAt (fun u ↦ H u ω) (Ici t) t)
    (hH_jump : ∀ᵐ ω ∂P, ∀ x > 0, ∃ δ > 0, ∀ y, x - δ < y → y < x → H x ω - H y ω ≤ 1)
    (hA0 : ∀ ω, A 0 ω = 0) (hA_adap : Adapted ℱ A)
    (hA_mono : ∀ ω, MonotoneOn (fun t ↦ A t ω) (Ici 0))
    (hA_cont : ∀ ω, ContinuousOn (fun t ↦ A t ω) (Ici 0))
    (hA_int : ∀ t, Integrable (A t) P)
    (hM : Martingale (fun t ω ↦ (H t ω : ℝ) - A t ω) ℱ P)
    (hA_top : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ A t ω) atTop atTop) :
    ∀ᵐ ω ∂P, MonotoneOn (fun u ↦ timeChangeCount H A u ω) (Ici 0) ∧
      (∀ u ≥ 0, ContinuousWithinAt (fun v ↦ timeChangeCount H A v ω) (Ici u) u) ∧
      (∀ u > 0, ∃ δ > 0, ∀ v, u - δ < v → v < u →
        timeChangeCount H A u ω - timeChangeCount H A v ω ≤ 1) := by
  have hflat := ae_const_on_flat_interval hℱ_rc hH_mono hH_rc hA0 hA_adap hA_mono hA_cont hA_int hM
  filter_upwards [hH_jump, hflat, hA_top] with ω hjump hflatω htopω
  have hτ_fin (u : ℝ≥0) : timeChangeTau A u ω ≠ ⊤ := by
    obtain ⟨t, ht⟩ := (Filter.tendsto_atTop_atTop.mp htopω) ((u : ℝ) + 1)
    let t0 : ℝ≥0 := ⟨max t 0, le_max_right _ _⟩
    have hlt : (u : ℝ) < A (t0 : ℝ) ω :=
      lt_of_lt_of_le (lt_add_one _) (ht (max t 0) (le_max_left _ _))
    exact ne_top_of_le_ne_top WithTop.coe_ne_top (timeChangeTau_le_of_lt hlt)
  have hmono : MonotoneOn (fun u ↦ timeChangeCount H A u ω) (Ici 0) := by
    intro u₁ hu₁ u₂ hu₂ hu
    have hu1' : 0 ≤ u₁ := hu₁
    have hu2' : 0 ≤ u₂ := hu₂
    dsimp only
    rw [timeChangeCount_pos_eq H A hu1' (hτ_fin _), timeChangeCount_pos_eq H A hu2' (hτ_fin _)]
    have hτ_le :
        (timeChangeTau A u₁.toNNReal ω).untopA ≤ (timeChangeTau A u₂.toNNReal ω).untopA := by
      rw [← WithTop.coe_le_coe, coe_untopA_eq (hτ_fin _), coe_untopA_eq (hτ_fin _)]
      exact monotone_timeChangeTau A ω (Real.toNNReal_mono hu)
    exact hH_mono ω (timeChangeTau A _ ω).untopA.coe_nonneg (timeChangeTau A _ ω).untopA.coe_nonneg
      (NNReal.coe_le_coe.mpr hτ_le)
  have hrc (u : ℝ) (hu : 0 ≤ u) :
      ContinuousWithinAt (fun v ↦ timeChangeCount H A v ω) (Ici u) u := by
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure, eventually_nhdsWithin_iff]
    let τu := (timeChangeTau A u.toNNReal ω).untopA
    have hHrc := hH_rc ω (τu : ℝ) τu.coe_nonneg
    have hH_ev : ∀ᶠ x in 𝓝[Ici (τu : ℝ)] (τu : ℝ), H x ω = H (τu : ℝ) ω := by
      simpa [nhds_discrete] using hHrc.tendsto
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hH_ev
    obtain ⟨ε, hε, hε_prop⟩ := hH_ev
    obtain ⟨δ, hδ, hδ_prop⟩ := timeChangeTau_right_continuous (hA_mono ω) (hτ_fin u.toNNReal)
      ⟨ε / 2, by positivity⟩ (by change 0 < ε / 2; linarith)
    filter_upwards [Iio_mem_nhds (lt_add_of_pos_right u (show (0 : ℝ) < δ from hδ))]
      with v hv hvu
    have hv0 : 0 ≤ v := hu.trans hvu
    have hv_le := (hδ_prop v.toNNReal (Real.toNNReal_mono hvu) (by
      exact_mod_cast (show (v.toNNReal : ℝ) < (u.toNNReal : ℝ) + (δ : ℝ) by
        rw [Real.coe_toNNReal _ hv0, Real.coe_toNNReal _ hu]; exact hv))).1
    have hdist : dist ((timeChangeTau A v.toNNReal ω).untopA : ℝ) (τu : ℝ) < ε := by
      have hτ_le : τu ≤ (timeChangeTau A v.toNNReal ω).untopA := by
        rw [← WithTop.coe_le_coe, coe_untopA_eq (hτ_fin _), coe_untopA_eq (hτ_fin _)]
        exact monotone_timeChangeTau A ω (Real.toNNReal_mono hvu)
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hτ_le))]
      have h1 : ((timeChangeTau A v.toNNReal ω).untopA : ℝ) ≤ (τu : ℝ) + ε / 2 := by
        exact_mod_cast hv_le
      linarith
    have h_ge : (τu : ℝ) ≤ ((timeChangeTau A v.toNNReal ω).untopA : ℝ) := by
      rw [NNReal.coe_le_coe, ← WithTop.coe_le_coe, coe_untopA_eq (hτ_fin _),
        coe_untopA_eq (hτ_fin _)]
      exact monotone_timeChangeTau A ω (Real.toNNReal_mono hvu)
    rw [timeChangeCount_pos_eq H A hv0 (hτ_fin _), timeChangeCount_pos_eq H A hu (hτ_fin _)]
    exact hε_prop hdist h_ge
  have huj (u : ℝ) (hu : 0 < u) : ∃ δ > 0, ∀ v, u - δ < v → v < u →
      timeChangeCount H A u ω - timeChangeCount H A v ω ≤ 1 := by
    let τu := (timeChangeTau A u.toNNReal ω).untopA
    have hA_τu : A (τu : ℝ) ω = u := by
      simpa [τu, Real.coe_toNNReal _ hu.le] using eval_at_timeChangeTau (hA0 ω) (hA_cont ω)
        (hτ_fin u.toNNReal)
    let S : Set ℝ≥0 := {t : ℝ≥0 | ∃ v : ℝ≥0, v < u.toNNReal ∧ t = (timeChangeTau A v ω).untopA}
    have hS_ne : S.Nonempty := ⟨(timeChangeTau A 0 ω).untopA, 0, Real.toNNReal_pos.mpr hu, rfl⟩
    have hS_bdd : BddAbove S := ⟨τu, by
      rintro _ ⟨v, hv, rfl⟩
      rw [← WithTop.coe_le_coe, coe_untopA_eq (hτ_fin _), coe_untopA_eq (hτ_fin _)]
      exact monotone_timeChangeTau A ω hv.le⟩
    let τ_minus : ℝ≥0 := sSup S
    have hτm_le : τ_minus ≤ τu := csSup_le hS_ne (by
      rintro _ ⟨v, hv, rfl⟩
      rw [← WithTop.coe_le_coe, coe_untopA_eq (hτ_fin _), coe_untopA_eq (hτ_fin _)]
      exact monotone_timeChangeTau A ω hv.le)
    have hA_τm : A (τ_minus : ℝ) ω = u := by
      refine le_antisymm ?_ ?_
      · rw [← hA_τu]; exact hA_mono ω τ_minus.coe_nonneg τu.coe_nonneg (by exact_mod_cast hτm_le)
      · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        let v : ℝ≥0 := ⟨max 0 (u - ε / 2), le_max_left _ _⟩
        have hv_lt : v < u.toNNReal := by
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hu.le]
          exact max_lt hu (by linarith)
        have hτv_le : (timeChangeTau A v ω).untopA ≤ τ_minus :=
          le_csSup hS_bdd ⟨v, hv_lt, rfl⟩
        have hAv : A ((timeChangeTau A v ω).untopA : ℝ) ω = (v : ℝ) :=
          eval_at_timeChangeTau (hA0 ω) (hA_cont ω) (hτ_fin v)
        have h1 : (v : ℝ) ≤ A (τ_minus : ℝ) ω := by
          rw [← hAv]
          exact hA_mono ω (timeChangeTau A v ω).untopA.coe_nonneg τ_minus.coe_nonneg
            (by exact_mod_cast hτv_le)
        have h2 : u - ε / 2 ≤ (v : ℝ) := le_max_right _ _
        linarith
    have hH_flat : H (τ_minus : ℝ) ω = H (τu : ℝ) ω :=
      hflatω τ_minus τu hτm_le (hA_τm.trans hA_τu.symm)
    by_cases h_attained : ∃ v₀ : ℝ≥0, v₀ < u.toNNReal ∧ (timeChangeTau A v₀ ω).untopA = τ_minus
    · obtain ⟨v₀, hv₀_lt, hv₀_eq⟩ := h_attained
      refine ⟨u - (v₀ : ℝ), sub_pos.mpr (by
          rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hu.le] at hv₀_lt),
        fun v hv1 hv2 ↦ ?_⟩
      have hv_nn : 0 ≤ v := by have : (0 : ℝ) ≤ (v₀ : ℝ) := v₀.coe_nonneg; linarith
      have hv₀_le_v : v₀ ≤ v.toNNReal :=
        (Real.le_toNNReal_iff_coe_le hv_nn).mpr (by linarith)
      have hτv_eq : (timeChangeTau A v.toNNReal ω).untopA = τ_minus := by
        refine le_antisymm
          (le_csSup hS_bdd ⟨v.toNNReal, (Real.toNNReal_lt_toNNReal_iff hu).mpr hv2, rfl⟩) ?_
        rw [← hv₀_eq, ← WithTop.coe_le_coe, coe_untopA_eq (hτ_fin _), coe_untopA_eq (hτ_fin _)]
        exact monotone_timeChangeTau A ω hv₀_le_v
      rw [timeChangeCount_pos_eq H A hu.le (hτ_fin _), timeChangeCount_pos_eq H A hv_nn (hτ_fin _)]
      change H (τu : ℝ) ω - H ((timeChangeTau A v.toNNReal ω).untopA : ℝ) ω ≤ 1
      rw [hτv_eq, hH_flat, Nat.sub_self]
      exact zero_le_one
    · have hτm_pos : 0 < (τ_minus : ℝ) := by
        by_contra h0; push Not at h0
        have h0' : (τ_minus : ℝ) = 0 := le_antisymm h0 τ_minus.coe_nonneg
        rw [h0', hA0 ω] at hA_τm; linarith
      obtain ⟨ρ, hρ, hρ_prop⟩ := hjump (τ_minus : ℝ) hτm_pos
      have h_lt_sSup : ∃ s ∈ S, (τ_minus : ℝ) - ρ < (s : ℝ) := by
        by_contra h_none; push Not at h_none
        have h_ub : (⟨max 0 ((τ_minus : ℝ) - ρ), le_max_left _ _⟩ : ℝ≥0) ∈ upperBounds S := by
          intro s hs; exact_mod_cast le_max_of_le_right (h_none s hs)
        have : (τ_minus : ℝ) ≤ max 0 ((τ_minus : ℝ) - ρ) :=
          by exact_mod_cast csSup_le hS_ne h_ub
        linarith [max_lt hτm_pos (sub_lt_self (τ_minus : ℝ) hρ)]
      obtain ⟨_, ⟨v₀, hv₀_lt, rfl⟩, hv₀_gt⟩ := h_lt_sSup
      refine ⟨u - (v₀ : ℝ), sub_pos.mpr (by
          rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hu.le] at hv₀_lt),
        fun v hv1 hv2 ↦ ?_⟩
      have hv_nn : 0 ≤ v := by have : (0 : ℝ) ≤ (v₀ : ℝ) := v₀.coe_nonneg; linarith
      have hv₀_le_v : v₀ ≤ v.toNNReal :=
        (Real.le_toNNReal_iff_coe_le hv_nn).mpr (by linarith)
      have hτv_le_τm : (timeChangeTau A v.toNNReal ω).untopA < τ_minus := by
        have hle_s :=
          le_csSup hS_bdd ⟨v.toNNReal, (Real.toNNReal_lt_toNNReal_iff hu).mpr hv2, rfl⟩
        exact lt_of_le_of_ne hle_s fun heq ↦
          h_attained ⟨v.toNNReal, (Real.toNNReal_lt_toNNReal_iff hu).mpr hv2, heq⟩
      have hτv_ge : (τ_minus : ℝ) - ρ < ((timeChangeTau A v.toNNReal ω).untopA : ℝ) := by
        have h1 : (timeChangeTau A v₀ ω).untopA ≤ (timeChangeTau A v.toNNReal ω).untopA := by
          rw [← WithTop.coe_le_coe, coe_untopA_eq (hτ_fin _), coe_untopA_eq (hτ_fin _)]
          exact monotone_timeChangeTau A ω hv₀_le_v
        exact lt_of_lt_of_le hv₀_gt (by exact_mod_cast h1)
      rw [timeChangeCount_pos_eq H A hu.le (hτ_fin _), timeChangeCount_pos_eq H A hv_nn (hτ_fin _)]
      change H (τu : ℝ) ω - H ((timeChangeTau A v.toNNReal ω).untopA : ℝ) ω ≤ 1
      rw [← hH_flat]
      exact hρ_prop _ hτv_ge (NNReal.coe_lt_coe.mpr hτv_le_τm)
  exact ⟨hmono, hrc, huj⟩

private lemma integrable_timeChangeCount {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {H : ℝ → Ω → ℕ} {A : ℝ → Ω → ℝ}
    (hℱ_rc : ℱ.IsRightContinuous) (hH_adap : Adapted ℱ H)
    (hH_nonpos : ∀ r ≤ 0, ∀ ω, H r ω = 0)
    (hH_mono : ∀ ω, MonotoneOn (fun t ↦ H t ω) (Ici 0))
    (hH_rc : ∀ ω, ∀ t ≥ 0, ContinuousWithinAt (fun u ↦ H u ω) (Ici t) t)
    (hA0 : ∀ ω, A 0 ω = 0) (hA_adap : Adapted ℱ A)
    (hA_mono : ∀ ω, MonotoneOn (fun t ↦ A t ω) (Ici 0))
    (hA_cont : ∀ ω, ContinuousOn (fun t ↦ A t ω) (Ici 0))
    (hA_int : ∀ t, Integrable (A t) P)
    (hM : Martingale (fun t ω ↦ (H t ω : ℝ) - A t ω) ℱ P)
    (hA_top : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ A t ω) atTop atTop) (u : ℝ) :
    Integrable (fun ω ↦ (timeChangeCount H A u ω : ℝ)) P := by
  by_cases hu : 0 ≤ u
  · let 𝒢 := timeChangeFiltration ℱ hℱ_rc A hA_adap hA_cont
    have h_adapt := adapted_timeChangeCount hℱ_rc hH_adap hH_rc hA_adap hA_cont
    let τ := timeChangeTau A u.toNNReal
    have hτ := isStoppingTime_timeChangeTau hℱ_rc hA_adap hA_cont u.toNNReal
    have hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := by
      filter_upwards [hA_top] with ω htop
      obtain ⟨t, ht⟩ := (Filter.tendsto_atTop_atTop.mp htop) ((u.toNNReal : ℝ) + 1)
      exact ne_top_of_le_ne_top WithTop.coe_ne_top
        (timeChangeTau_le_of_lt (t := ⟨max t 0, le_max_right _ _⟩)
          (lt_of_lt_of_le (lt_add_one _) (ht (max t 0) (le_max_left _ _))))
    let Hk (k : ℕ) (ω : Ω) : ℝ := (H ((min (τ ω) (k : WithTop ℝ≥0)).untopA : ℝ) ω : ℝ)
    have hHk_sm (k : ℕ) : AEStronglyMeasurable (Hk k) P :=
      aestronglyMeasurable_stoppedValue_of_le
        (Adapted.stronglyAdapted fun t ↦ measurable_from_top.comp (hH_adap t))
        (fun ω t ht ↦ ((continuous_of_discreteTopology
          (f := (Nat.cast : ℕ → ℝ))).continuousAt.comp_continuousWithinAt (hH_rc ω t ht)))
        (hτ.min (isStoppingTime_const (restrictNN ℱ) (k : ℝ≥0)))
        (fun _ ↦ min_le_right _ _)
    have hHk_mono : ∀ k₁ k₂, k₁ ≤ k₂ → Hk k₁ ≤ Hk k₂ := fun k₁ k₂ hk ω ↦ by
      refine Nat.cast_le.mpr (hH_mono ω (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) ?_)
      rw [NNReal.coe_le_coe, ← WithTop.coe_le_coe,
        coe_untopA_eq (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)),
        coe_untopA_eq (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))]
      exact min_le_min_left _ (by exact_mod_cast hk)
    have hHk_int_val (k : ℕ) : Integrable (Hk k) P ∧ ∫ ω, Hk k ω ∂P ≤ (u.toNNReal : ℝ) := by
      let σ₀ : Ω → WithTop ℝ≥0 := fun ω ↦ min (τ ω) (k : WithTop ℝ≥0)
      have hσ₀ : IsStoppingTime (restrictNN ℱ) σ₀ :=
        hτ.min (isStoppingTime_const (restrictNN ℱ) (k : ℝ≥0))
      have h0_st := isStoppingTime_const (restrictNN ℱ) (0 : ℝ≥0)
      have hopt := bounded_optional_sampling hH_mono hH_rc hA0 hA_mono hA_cont hA_int hM
        h0_st hσ₀ (fun _ ↦ bot_le) (fun _ ↦ min_le_right _ _)
        (@MeasurableSet.univ Ω h0_st.measurableSpace)
      have h0_untop : ((0 : ℝ≥0) : WithTop ℝ≥0).untopA = 0 :=
        WithTop.coe_inj.mp (coe_untopA_eq WithTop.coe_ne_top)
      simp only [Measure.restrict_univ] at hopt
      simp_rw [h0_untop, NNReal.coe_zero, hA0, sub_zero] at hopt
      have h0_val : (fun ω ↦ (H 0 ω : ℝ)) = fun _ ↦ 0 := by
        ext ω; simp [hH_nonpos 0 le_rfl ω]
      rw [h0_val, integral_zero] at hopt
      have hA_le : ∀ ω, A ((σ₀ ω).untopA : ℝ) ω ≤ (u.toNNReal : ℝ) :=
        fun ω ↦ eval_min_timeChangeTau_le (hA0 ω) (hA_cont ω) k
      have hA_int_σ₀ : Integrable (fun ω ↦ A ((σ₀ ω).untopA : ℝ) ω) P :=
        Integrable.of_bound (aestronglyMeasurable_stoppedValue_of_le hA_adap.stronglyAdapted
          (fun ω t ht ↦ (hA_cont ω t ht).mono (Ici_subset_Ici.mpr ht)) hσ₀
          (fun _ ↦ min_le_right _ _))
          (u.toNNReal : ℝ) (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg
              (by rw [← hA0 ω]; exact hA_mono ω le_rfl (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
            exact hA_le ω)
      have hdiff_int : Integrable (fun ω ↦ Hk k ω - A ((σ₀ ω).untopA : ℝ) ω) P := by
        refine ((hM.integrable (k : ℝ)).add ((hA_int (k : ℝ)).const_mul 2)).mono'
          (aestronglyMeasurable_stoppedValue_of_le hM.stronglyAdapted
            (fun ω t ht ↦ ((continuous_of_discreteTopology
              (f := (Nat.cast : ℕ → ℝ))).continuousAt.comp_continuousWithinAt
              (hH_rc ω t ht)).sub ((hA_cont ω t ht).mono (Ici_subset_Ici.mpr ht)))
            hσ₀ (fun _ ↦ min_le_right _ _))
          (ae_of_all _ fun ω ↦ ?_)
        have hσ₀_le : (σ₀ ω).untopA ≤ (k : ℝ≥0) := by
          rw [← WithTop.coe_le_coe,
            coe_untopA_eq (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))]
          exact min_le_right _ _
        have hH_le : (H ((σ₀ ω).untopA : ℝ) ω : ℝ) ≤ (H (k : ℝ) ω : ℝ) :=
          Nat.cast_le.mpr (hH_mono ω (NNReal.coe_nonneg _) (Nat.cast_nonneg k)
            (by exact_mod_cast hσ₀_le))
        have hA_le_k : A ((σ₀ ω).untopA : ℝ) ω ≤ A (k : ℝ) ω :=
          hA_mono ω (NNReal.coe_nonneg _) (Nat.cast_nonneg k) (by exact_mod_cast hσ₀_le)
        have hA_nn : 0 ≤ A ((σ₀ ω).untopA : ℝ) ω := by
          rw [← hA0 ω]; exact hA_mono ω le_rfl (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
        rw [Real.norm_eq_abs, abs_le, Pi.add_apply,
          show ((H (k : ℝ) ω : ℝ) - A (k : ℝ) ω) + 2 * A (k : ℝ) ω =
            (H (k : ℝ) ω : ℝ) + A (k : ℝ) ω by ring]
        exact ⟨by linarith [show (0 : ℝ) ≤ H (k : ℝ) ω from Nat.cast_nonneg _],
          by linarith [show (0 : ℝ) ≤ H ((σ₀ ω).untopA : ℝ) ω from Nat.cast_nonneg _]⟩
      have hHk_integrable : Integrable (Hk k) P := by
        rw [show Hk k = (fun ω ↦ (Hk k ω - A ((σ₀ ω).untopA : ℝ) ω) + A ((σ₀ ω).untopA : ℝ) ω) by
          ext ω; ring]
        exact hdiff_int.add hA_int_σ₀
      refine ⟨hHk_integrable, ?_⟩
      have h_eq : ∫ ω, Hk k ω ∂P = ∫ ω, A ((σ₀ ω).untopA : ℝ) ω ∂P := by
        have := integral_sub hHk_integrable hA_int_σ₀
        linarith [hopt]
      rw [h_eq]
      exact (integral_mono hA_int_σ₀ (integrable_const _) hA_le).trans_eq (by simp)
    have hHk_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Hk k ω) atTop
        (𝓝 (timeChangeCount H A u ω : ℝ)) := by
      filter_upwards [hτ_fin] with ω hfin
      obtain ⟨N, hN⟩ := exists_nat_gt ((τ ω).untopA : ℝ)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
      have h_nn : (τ ω).untopA ≤ (k : ℝ≥0) := by
        exact_mod_cast hN.le.trans (Nat.cast_le.mpr hk)
      have hτ_le : τ ω ≤ (k : WithTop ℝ≥0) := by
        rw [← coe_untopA_eq hfin, show (k : WithTop ℝ≥0) = ((k : ℝ≥0) : WithTop ℝ≥0) by simp,
          WithTop.coe_le_coe]
        exact h_nn
      dsimp only [Hk]
      rw [min_eq_left hτ_le, timeChangeCount_pos_eq H A hu hfin]
    have h_meas : AEStronglyMeasurable (fun ω ↦ (timeChangeCount H A u ω : ℝ)) P :=
      ((measurable_from_top.comp (h_adapt u)).mono (𝒢.le u) le_rfl).aestronglyMeasurable
    have h_lint : ∫⁻ ω, ‖(timeChangeCount H A u ω : ℝ)‖ₑ ∂P < ∞ := by
      have h_en_eq : (fun ω ↦ ‖(timeChangeCount H A u ω : ℝ)‖ₑ) =
          fun ω ↦ ENNReal.ofReal (timeChangeCount H A u ω : ℝ) := by
        ext ω; exact Real.eNorm_of_nonneg (Nat.cast_nonneg _)
      rw [h_en_eq]
      have h_mct := lintegral_tendsto_of_tendsto_of_monotone (μ := P)
        (fun k ↦ (hHk_sm k).aemeasurable.ennreal_ofReal)
        (Filter.Eventually.of_forall
          fun ω k₁ k₂ hk ↦ ENNReal.ofReal_le_ofReal (hHk_mono k₁ k₂ hk ω))
        (hHk_lim.mono fun ω hω ↦ ENNReal.continuous_ofReal.continuousAt.tendsto.comp hω)
      have h_ub : ∀ k, ∫⁻ ω, ENNReal.ofReal (Hk k ω) ∂P ≤ ENNReal.ofReal (u.toNNReal : ℝ) := by
        intro k
        rw [← ofReal_integral_eq_lintegral_ofReal (hHk_int_val k).1
          (ae_of_all _ fun ω ↦ Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hHk_int_val k).2
      exact (le_of_tendsto h_mct (Eventually.of_forall h_ub)).trans_lt ENNReal.ofReal_lt_top
    exact ⟨h_meas, h_lint⟩
  · have h0 : (fun ω ↦ (timeChangeCount H A u ω : ℝ)) = 0 := by
      ext ω; simp [timeChangeCount, hu]
    rw [h0]; exact integrable_zero Ω ℝ P

private lemma martingale_timeChangeCount_sub {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {H : ℝ → Ω → ℕ} {A : ℝ → Ω → ℝ}
    (hℱ_rc : ℱ.IsRightContinuous) (hH_adap : Adapted ℱ H)
    (hH_nonpos : ∀ r ≤ 0, ∀ ω, H r ω = 0)
    (hH_mono : ∀ ω, MonotoneOn (fun t ↦ H t ω) (Ici 0))
    (hH_rc : ∀ ω, ∀ t ≥ 0, ContinuousWithinAt (fun u ↦ H u ω) (Ici t) t)
    (hA0 : ∀ ω, A 0 ω = 0) (hA_adap : Adapted ℱ A)
    (hA_mono : ∀ ω, MonotoneOn (fun t ↦ A t ω) (Ici 0))
    (hA_cont : ∀ ω, ContinuousOn (fun t ↦ A t ω) (Ici 0))
    (hA_int : ∀ t, Integrable (A t) P)
    (hM : Martingale (fun t ω ↦ (H t ω : ℝ) - A t ω) ℱ P)
    (hA_top : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ A t ω) atTop atTop) :
    Martingale (fun u ω ↦ (timeChangeCount H A u ω : ℝ) - max u 0)
      (timeChangeFiltration ℱ hℱ_rc A hA_adap hA_cont) P := by
  let 𝒢 := timeChangeFiltration ℱ hℱ_rc A hA_adap hA_cont
  have h_adapt := adapted_timeChangeCount hℱ_rc hH_adap hH_rc hA_adap hA_cont
  have h_sm : StronglyAdapted 𝒢 (fun u ω ↦ (timeChangeCount H A u ω : ℝ) - max u 0) :=
    fun u ↦ ((measurable_from_top.comp (h_adapt u)).sub measurable_const).stronglyMeasurable
  have hint : ∀ u, Integrable (fun ω ↦ (timeChangeCount H A u ω : ℝ) - max u 0) P := fun u ↦
    (integrable_timeChangeCount hℱ_rc hH_adap hH_nonpos hH_mono hH_rc hA0 hA_adap hA_mono
      hA_cont hA_int hM hA_top u).sub (integrable_const _)
  have hτ_fin (u : ℝ≥0) : ∀ᵐ ω ∂P, timeChangeTau A u ω ≠ ⊤ := by
    filter_upwards [hA_top] with ω htop
    obtain ⟨t, ht⟩ := (Filter.tendsto_atTop_atTop.mp htop) ((u : ℝ) + 1)
    exact ne_top_of_le_ne_top WithTop.coe_ne_top
      (timeChangeTau_le_of_lt (t := ⟨max t 0, le_max_right _ _⟩)
        (lt_of_lt_of_le (lt_add_one _) (ht (max t 0) (le_max_left _ _))))
  have hflat := ae_const_on_flat_interval hℱ_rc hH_mono hH_rc hA0 hA_adap hA_mono hA_cont hA_int hM
  have hzero_ae : ∀ r ≤ 0, (fun ω ↦ (timeChangeCount H A r ω : ℝ) - max r 0) =ᵐ[P] 0 := by
    intro r hr
    rcases lt_or_eq_of_le hr with hlt | rfl
    · exact EventuallyEq.of_eq (by ext ω; simp [timeChangeCount, not_le.mpr hlt, max_eq_right hr])
    · filter_upwards [hτ_fin 0, hflat] with ω hfin hfl
      have hA_eq : A 0 ω = A ((timeChangeTau A 0 ω).untopA : ℝ) ω :=
        (hA0 ω).trans (eval_at_timeChangeTau (hA0 ω) (hA_cont ω) hfin).symm
      have hH_eq : H 0 ω = H ((timeChangeTau A 0 ω).untopA : ℝ) ω :=
        hfl 0 (timeChangeTau A 0 ω).untopA bot_le hA_eq
      simp [timeChangeCount, hfin, ← hH_eq, hH_nonpos 0 le_rfl ω]
  have hstep : ∀ ⦃u₁ u₂ : ℝ⦄, 0 ≤ u₁ → u₁ ≤ u₂ →
      P[fun ω ↦ (timeChangeCount H A u₂ ω : ℝ) - max u₂ 0 | 𝒢 u₁] =ᵐ[P]
        fun ω ↦ (timeChangeCount H A u₁ ω : ℝ) - max u₁ 0 := by
    intro u₁ u₂ hu1 hu
    have hu2 : 0 ≤ u₂ := hu1.trans hu
    have h_int1 := integrable_timeChangeCount hℱ_rc hH_adap hH_nonpos hH_mono hH_rc hA0 hA_adap
      hA_mono hA_cont hA_int hM hA_top u₁
    have h_int2 := integrable_timeChangeCount hℱ_rc hH_adap hH_nonpos hH_mono hH_rc hA0 hA_adap
      hA_mono hA_cont hA_int hM hA_top u₂
    refine (ae_eq_condExp_of_forall_setIntegral_eq (𝒢.le u₁) (hint u₂)
      (fun _ _ _ ↦ (hint u₁).integrableOn) (fun B hB _ ↦ ?_)
      ⟨_, h_sm u₁, ae_eq_refl _⟩).symm
    let τ₁ := timeChangeTau A u₁.toNNReal
    let τ₂ := timeChangeTau A u₂.toNNReal
    have hτ₁ := isStoppingTime_timeChangeTau hℱ_rc hA_adap hA_cont u₁.toNNReal
    have hτ₂ := isStoppingTime_timeChangeTau hℱ_rc hA_adap hA_cont u₂.toNNReal
    let Xk (j : ℕ) (k : ℕ) (ω : Ω) : ℝ :=
      (H ((min (timeChangeTau A (if j = 1 then u₁.toNNReal else u₂.toNNReal) ω)
        (k : WithTop ℝ≥0)).untopA : ℝ) ω : ℝ) -
      A ((min (timeChangeTau A (if j = 1 then u₁.toNNReal else u₂.toNNReal) ω)
        (k : WithTop ℝ≥0)).untopA : ℝ) ω
    have heq_k (k : ℕ) : ∫ ω in B, Xk 1 k ω ∂P = ∫ ω in B, Xk 2 k ω ∂P := by
      change MeasurableSet[hτ₁.measurableSpace] B at hB
      let k_nn : ℝ≥0 := k
      have hk_eq : (k : WithTop ℝ≥0) = (k_nn : WithTop ℝ≥0) := by simp [k_nn]
      let σ₁ : Ω → WithTop ℝ≥0 := fun ω ↦ min (τ₁ ω) (k_nn : WithTop ℝ≥0)
      let σ₂ : Ω → WithTop ℝ≥0 := fun ω ↦ min (τ₂ ω) (k_nn : WithTop ℝ≥0)
      have hσ₁ : IsStoppingTime (restrictNN ℱ) σ₁ :=
        hτ₁.min (isStoppingTime_const (restrictNN ℱ) k_nn)
      have hσ₂ : IsStoppingTime (restrictNN ℱ) σ₂ :=
        hτ₂.min (isStoppingTime_const (restrictNN ℱ) k_nn)
      let S : Set Ω := {ω | τ₁ ω ≤ (k_nn : WithTop ℝ≥0)}
      have hS_m : MeasurableSet[m] S := (restrictNN ℱ).le k_nn _ (hτ₁ k_nn)
      have hB_m : MeasurableSet[m] B := hτ₁.measurableSpace_le _ hB
      let B₁ : Set Ω := B ∩ S
      let B₂ : Set Ω := B \ S
      have hB₁_meas : MeasurableSet[hσ₁.measurableSpace] B₁ :=
        hτ₁.measurableSet_inter_le (isStoppingTime_const (restrictNN ℱ) k_nn) B hB
      have hB₂_m : MeasurableSet[m] B₂ := hB_m.diff hS_m
      have hint_X (j : ℕ) (hj : j = 1 ∨ j = 2) : Integrable (Xk j k) P := by
        let τ := if j = 1 then τ₁ else τ₂
        let σ : Ω → WithTop ℝ≥0 := fun ω ↦ min (τ ω) (k_nn : WithTop ℝ≥0)
        have hσ : IsStoppingTime (restrictNN ℱ) σ := by
          rcases hj with rfl | rfl
          · exact hσ₁
          · exact hσ₂
        have hsm := aestronglyMeasurable_stoppedValue_of_le (P := P) hM.stronglyAdapted
          (fun ω t ht ↦ ((continuous_of_discreteTopology
            (f := (Nat.cast : ℕ → ℝ))).continuousAt.comp_continuousWithinAt
            (hH_rc ω t ht)).sub ((hA_cont ω t ht).mono (Ici_subset_Ici.mpr ht)))
          hσ (fun _ ↦ min_le_right _ _)
        have hX_fn : Xk j k = fun ω ↦ (H ((σ ω).untopA : ℝ) ω : ℝ) - A ((σ ω).untopA : ℝ) ω := by
          ext ω
          rcases hj with rfl | rfl
          · dsimp only [Xk, σ, τ, τ₁]
            simp only [↓reduceIte, hk_eq]
          · dsimp only [Xk, σ, τ, τ₂]
            simp only [OfNat.ofNat_ne_one, ↓reduceIte, hk_eq]
        rw [hX_fn]
        refine ((hM.integrable (k : ℝ)).add ((hA_int (k : ℝ)).const_mul 2)).mono' hsm
          (ae_of_all _ fun ω ↦ ?_)
        have hσ_le : (σ ω).untopA ≤ k_nn :=
          (WithTop.untopA_le_iff (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))).mpr
            (min_le_right _ _)
        have hH_le : (H ((σ ω).untopA : ℝ) ω : ℝ) ≤ (H (k : ℝ) ω : ℝ) :=
          Nat.cast_le.mpr (hH_mono ω (σ ω).untopA.coe_nonneg (Nat.cast_nonneg k)
            (by exact_mod_cast hσ_le))
        have hA_nn : 0 ≤ A ((σ ω).untopA : ℝ) ω := by
          rw [← hA0 ω]; exact hA_mono ω le_rfl (σ ω).untopA.coe_nonneg (σ ω).untopA.coe_nonneg
        have hA_le : A ((σ ω).untopA : ℝ) ω ≤ A (k : ℝ) ω :=
          hA_mono ω (σ ω).untopA.coe_nonneg (Nat.cast_nonneg k) (by exact_mod_cast hσ_le)
        rw [Real.norm_eq_abs, abs_le]
        dsimp only [Pi.add_apply]
        exact ⟨by linarith [show (0 : ℝ) ≤ H (k : ℝ) ω from Nat.cast_nonneg _],
          by linarith [show (0 : ℝ) ≤ H ((σ ω).untopA : ℝ) ω from Nat.cast_nonneg _]⟩
      have h_eq1 : ∫ ω in B₁, Xk 1 k ω ∂P = ∫ ω in B₁, Xk 2 k ω ∂P := by
        have h1 : ∀ ω, Xk 1 k ω =
            (H ((σ₁ ω).untopA : ℝ) ω : ℝ) - A ((σ₁ ω).untopA : ℝ) ω := fun ω ↦ by
          dsimp only [Xk, σ₁, τ₁]
          simp only [↓reduceIte, hk_eq]
        have h2 : ∀ ω, Xk 2 k ω =
            (H ((σ₂ ω).untopA : ℝ) ω : ℝ) - A ((σ₂ ω).untopA : ℝ) ω := fun ω ↦ by
          dsimp only [Xk, σ₂, τ₂]
          simp only [OfNat.ofNat_ne_one, ↓reduceIte, hk_eq]
        simp_rw [h1, h2]
        exact bounded_optional_sampling hH_mono hH_rc hA0 hA_mono hA_cont hA_int hM hσ₁ hσ₂
          (fun ω ↦ min_le_min_right _ (monotone_timeChangeTau A ω (Real.toNNReal_mono hu)))
          (fun _ ↦ min_le_right _ _) hB₁_meas
      have h_eq2 : ∫ ω in B₂, Xk 1 k ω ∂P = ∫ ω in B₂, Xk 2 k ω ∂P := by
        refine setIntegral_congr_fun hB₂_m fun ω hω ↦ ?_
        have hk_lt1 : (k_nn : WithTop ℝ≥0) < τ₁ ω := not_le.mp hω.2
        have hk_lt2 : (k_nn : WithTop ℝ≥0) < τ₂ ω :=
          lt_of_lt_of_le hk_lt1 (monotone_timeChangeTau A ω (Real.toNNReal_mono hu))
        dsimp only [Xk]
        simp only [↓reduceIte, OfNat.ofNat_ne_one, hk_eq]
        rw [min_eq_right hk_lt1.le, min_eq_right hk_lt2.le]
      have hdisj : Disjoint B₁ B₂ := Set.disjoint_left.mpr fun _ ⟨_, hS⟩ ⟨_, hnS⟩ ↦ hnS hS
      rw [← Set.inter_union_sdiff B S, setIntegral_union hdisj hB₂_m
          (hint_X 1 (Or.inl rfl)).integrableOn (hint_X 1 (Or.inl rfl)).integrableOn,
        setIntegral_union hdisj hB₂_m
          (hint_X 2 (Or.inr rfl)).integrableOn (hint_X 2 (Or.inr rfl)).integrableOn,
        h_eq1, h_eq2]
    let bound (ω : Ω) : ℝ :=
      (timeChangeCount H A u₁ ω : ℝ) + u₁ + ((timeChangeCount H A u₂ ω : ℝ) + u₂)
    have hbound_int : Integrable bound P :=
      ((h_int1.add (integrable_const u₁)).add (h_int2.add (integrable_const u₂)))
    have h_conv (j : ℕ) (hj : j = 1 ∨ j = 2) :
        Tendsto (fun k ↦ ∫ ω in B, Xk j k ω ∂P) atTop
          (𝓝 (∫ ω in B, ((timeChangeCount H A (if j = 1 then u₁ else u₂) ω : ℝ) -
            max (if j = 1 then u₁ else u₂) 0) ∂P)) := by
      rcases hj with rfl | rfl
      · refine tendsto_integral_of_dominated_convergence bound (fun k ↦ ?_) hbound_int.integrableOn
          (fun k ↦ ?_) ?_
        · exact aestronglyMeasurable_stoppedValue_of_le hM.stronglyAdapted
            (fun ω t ht ↦ ((continuous_of_discreteTopology
              (f := (Nat.cast : ℕ → ℝ))).continuousAt.comp_continuousWithinAt
              (hH_rc ω t ht)).sub ((hA_cont ω t ht).mono (Ici_subset_Ici.mpr ht)))
            (hτ₁.min (isStoppingTime_const (restrictNN ℱ) (k : ℝ≥0)))
            (fun _ ↦ min_le_right _ _)
        · filter_upwards [ae_restrict_of_ae (hτ_fin u₁.toNNReal)] with ω hfin
          have h_le_tau : (min (τ₁ ω) (k : WithTop ℝ≥0)).untopA ≤ (τ₁ ω).untopA := by
            rw [← WithTop.coe_le_coe,
              coe_untopA_eq (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)),
              coe_untopA_eq hfin]
            exact min_le_left _ _
          have hH_le : (H ((min (τ₁ ω) (k : WithTop ℝ≥0)).untopA : ℝ) ω : ℝ) ≤
              (timeChangeCount H A u₁ ω : ℝ) := by
            rw [timeChangeCount_pos_eq H A hu1 hfin]
            exact Nat.cast_le.mpr
              (hH_mono ω (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) (by exact_mod_cast h_le_tau))
          have hA_nn : 0 ≤ A ((min (τ₁ ω) (k : WithTop ℝ≥0)).untopA : ℝ) ω := by
            rw [← hA0 ω]; exact hA_mono ω le_rfl (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
          have hA_le : A ((min (τ₁ ω) (k : WithTop ℝ≥0)).untopA : ℝ) ω ≤ u₁ := by
            simpa [Real.coe_toNNReal _ hu1] using
              eval_min_timeChangeTau_le (hA0 ω) (hA_cont ω) k (A := A) (u := u₁.toNNReal)
          have h12 : 0 ≤ (timeChangeCount H A u₂ ω : ℝ) + u₂ := by
            have := Nat.cast_nonneg (α := ℝ) (timeChangeCount H A u₂ ω); linarith
          rw [Real.norm_eq_abs, abs_le]
          dsimp only [Xk, bound]
          simp only [↓reduceIte]
          have hH_nn : (0 : ℝ) ≤ H ((min (τ₁ ω) (k : WithTop ℝ≥0)).untopA : ℝ) ω :=
            Nat.cast_nonneg _
          have hN_nn : (0 : ℝ) ≤ (timeChangeCount H A u₁ ω : ℝ) := Nat.cast_nonneg _
          exact ⟨by linarith, by linarith⟩
        · filter_upwards [ae_restrict_of_ae (hτ_fin u₁.toNNReal)] with ω hfin
          obtain ⟨N, hN⟩ := exists_nat_gt ((τ₁ ω).untopA : ℝ)
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
          have hfin' : τ₁ ω ≠ ⊤ := hfin
          have hle : τ₁ ω ≤ (k : WithTop ℝ≥0) := by
            rw [← coe_untopA_eq hfin',
              show (k : WithTop ℝ≥0) = ((k : ℝ≥0) : WithTop ℝ≥0) by simp, WithTop.coe_le_coe]
            exact_mod_cast hN.le.trans (Nat.cast_le.mpr hk)
          have hA_val := eval_at_timeChangeTau (hA0 ω) (hA_cont ω) hfin
          dsimp only [Xk]
          simp only [↓reduceIte]
          rw [min_eq_left hle, hA_val, Real.coe_toNNReal _ hu1,
            timeChangeCount_pos_eq H A hu1 hfin, max_eq_left hu1]
      · refine tendsto_integral_of_dominated_convergence bound (fun k ↦ ?_) hbound_int.integrableOn
          (fun k ↦ ?_) ?_
        · exact aestronglyMeasurable_stoppedValue_of_le hM.stronglyAdapted
            (fun ω t ht ↦ ((continuous_of_discreteTopology
              (f := (Nat.cast : ℕ → ℝ))).continuousAt.comp_continuousWithinAt
              (hH_rc ω t ht)).sub ((hA_cont ω t ht).mono (Ici_subset_Ici.mpr ht)))
            (hτ₂.min (isStoppingTime_const (restrictNN ℱ) (k : ℝ≥0)))
            (fun _ ↦ min_le_right _ _)
        · filter_upwards [ae_restrict_of_ae (hτ_fin u₂.toNNReal)] with ω hfin
          have h_le_tau : (min (τ₂ ω) (k : WithTop ℝ≥0)).untopA ≤ (τ₂ ω).untopA := by
            rw [← WithTop.coe_le_coe,
              coe_untopA_eq (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)),
              coe_untopA_eq hfin]
            exact min_le_left _ _
          have hH_le : (H ((min (τ₂ ω) (k : WithTop ℝ≥0)).untopA : ℝ) ω : ℝ) ≤
              (timeChangeCount H A u₂ ω : ℝ) := by
            rw [timeChangeCount_pos_eq H A hu2 hfin]
            exact Nat.cast_le.mpr
              (hH_mono ω (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) (by exact_mod_cast h_le_tau))
          have hA_nn : 0 ≤ A ((min (τ₂ ω) (k : WithTop ℝ≥0)).untopA : ℝ) ω := by
            rw [← hA0 ω]; exact hA_mono ω le_rfl (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
          have hA_le : A ((min (τ₂ ω) (k : WithTop ℝ≥0)).untopA : ℝ) ω ≤ u₂ := by
            simpa [Real.coe_toNNReal _ hu2] using
              eval_min_timeChangeTau_le (hA0 ω) (hA_cont ω) k (A := A) (u := u₂.toNNReal)
          have h11 : 0 ≤ (timeChangeCount H A u₁ ω : ℝ) + u₁ := by
            have := Nat.cast_nonneg (α := ℝ) (timeChangeCount H A u₁ ω); linarith
          rw [Real.norm_eq_abs, abs_le]
          dsimp only [Xk, bound]
          simp only [OfNat.ofNat_ne_one, ↓reduceIte]
          have hH_nn : (0 : ℝ) ≤ H ((min (τ₂ ω) (k : WithTop ℝ≥0)).untopA : ℝ) ω :=
            Nat.cast_nonneg _
          have hN_nn : (0 : ℝ) ≤ (timeChangeCount H A u₂ ω : ℝ) := Nat.cast_nonneg _
          exact ⟨by linarith, by linarith⟩
        · filter_upwards [ae_restrict_of_ae (hτ_fin u₂.toNNReal)] with ω hfin
          obtain ⟨N, hN⟩ := exists_nat_gt ((τ₂ ω).untopA : ℝ)
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
          have hfin' : τ₂ ω ≠ ⊤ := hfin
          have hle : τ₂ ω ≤ (k : WithTop ℝ≥0) := by
            rw [← coe_untopA_eq hfin',
              show (k : WithTop ℝ≥0) = ((k : ℝ≥0) : WithTop ℝ≥0) by simp, WithTop.coe_le_coe]
            exact_mod_cast hN.le.trans (Nat.cast_le.mpr hk)
          have hA_val := eval_at_timeChangeTau (hA0 ω) (hA_cont ω) hfin
          dsimp only [Xk]
          simp only [OfNat.ofNat_ne_one, ↓reduceIte]
          rw [min_eq_left hle, hA_val, Real.coe_toNNReal _ hu2,
            timeChangeCount_pos_eq H A hu2 hfin, max_eq_left hu2]
    have h1 := h_conv 1 (Or.inl rfl)
    have h2 := h_conv 2 (Or.inr rfl)
    simp only [↓reduceIte, OfNat.ofNat_ne_one, max_eq_left hu1, max_eq_left hu2] at h1 h2
    rw [show (fun k ↦ ∫ ω in B, Xk 1 k ω ∂P) = fun k ↦ ∫ ω in B, Xk 2 k ω ∂P from
      funext heq_k] at h1
    rw [max_eq_left hu1, max_eq_left hu2]
    exact tendsto_nhds_unique h1 h2
  refine ⟨h_sm, fun u₁ u₂ hu ↦ ?_⟩
  rcases le_or_gt u₂ 0 with hu2 | hu2
  · exact (condExp_congr_ae (hzero_ae u₂ hu2)).trans
      ((EventuallyEq.of_eq condExp_zero).trans (hzero_ae u₁ (hu.trans hu2)).symm)
  · rcases le_or_gt 0 u₁ with hu1 | hu1
    · exact hstep hu1 hu
    · exact (condExp_condExp_of_le (𝒢.mono hu1.le) (𝒢.le 0)).symm.trans <|
        (condExp_congr_ae (hstep le_rfl hu2.le)).trans <|
        (condExp_congr_ae (hzero_ae 0 le_rfl)).trans <|
        (EventuallyEq.of_eq condExp_zero).trans (hzero_ae u₁ hu1.le).symm

/-- **Meyer's Random Time-Change Theorem on `[0, ∞)`** (Theorem 4.1):
if `H` is an `ℱ`-adapted counting process with right-continuous nondecreasing unit-jump paths
and `(ℱ, P)`-stochastic intensity `r` whose cumulative intensity `Λ_t = ∫_0^t r_s ds` diverges to
`+∞` `P`-a.s., then the time-changed process `Ñ_u = H(τ(u))` has independent
`Poisson(u₂ - u₁)` increments with respect to `𝒢_u = ℱ_{τ(u)}` and `(𝒢, P)`-stochastic
intensity `1`. -/
theorem random_time_change_of_isStochasticIntensity {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {H : ℝ → Ω → ℕ}
    {r : ℝ → Ω → ℝ} (hℱ_rc : ℱ.IsRightContinuous) (hH_adap : Adapted ℱ H)
    (hH_nonpos : ∀ r₀ ≤ 0, ∀ ω, H r₀ ω = 0)
    (hH_mono : ∀ ω, MonotoneOn (fun t ↦ H t ω) (Ici 0))
    (hH_rc : ∀ ω, ∀ t ≥ 0, ContinuousWithinAt (fun u ↦ H u ω) (Ici t) t)
    (hH_jump : ∀ᵐ ω ∂P, ∀ x > 0, ∃ δ > 0, ∀ y, x - δ < y → y < x → H x ω - H y ω ≤ 1)
    (hr : IsStochasticIntensity ℱ P (fun t ω ↦ (H t ω : ℝ)) r)
    (hΛ_top : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ integratedIntensity r t ω) atTop atTop) :
    let Λ := integratedIntensity r
    have hΛ_cont : ∀ ω, ContinuousOn (fun t ↦ Λ t ω) (Ici 0) :=
      continuousOn_integratedIntensity hr.2.1
    let 𝒢 := timeChangeFiltration ℱ hℱ_rc Λ hr.adapted_integratedIntensity hΛ_cont
    let Ntilde := timeChangeCount H Λ
    (∀ ⦃u₁ u₂ : ℝ⦄ (_hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u₂),
      Indep (MeasurableSpace.comap (fun ω ↦ Ntilde u₂ ω - Ntilde u₁ ω) inferInstance) (𝒢 u₁) P ∧
      HasLaw (fun ω ↦ Ntilde u₂ ω - Ntilde u₁ ω)
        (poissonMeasure ⟨u₂ - u₁, sub_nonneg.mpr hu⟩) P) ∧
    IsStochasticIntensity 𝒢 P (fun u ω ↦ (Ntilde u ω : ℝ)) (fun _ _ ↦ 1) := by
  intro Λ hΛ_cont 𝒢 Ntilde
  have hΛ0 : ∀ ω, Λ 0 ω = 0 := fun ω ↦ integratedIntensity_zero r ω
  have hΛ_mono : ∀ ω, MonotoneOn (fun t ↦ Λ t ω) (Ici 0) :=
    monotoneOn_integratedIntensity hr.1 hr.2.1
  have hadap := adapted_timeChangeCount hℱ_rc hH_adap hH_rc hr.adapted_integratedIntensity hΛ_cont
  have hpath := ae_path_timeChangeCount hℱ_rc hH_mono hH_rc hH_jump hΛ0
    hr.adapted_integratedIntensity hΛ_mono hΛ_cont hr.integrable_integratedIntensity
    hr.martingale_compensatedCount hΛ_top
  have hmart := martingale_timeChangeCount_sub hℱ_rc hH_adap hH_nonpos hH_mono hH_rc hΛ0
    hr.adapted_integratedIntensity hΛ_mono hΛ_cont hr.integrable_integratedIntensity
    hr.martingale_compensatedCount hΛ_top
  have hmart_unit : Martingale (fun u ω ↦ (Ntilde u ω : ℝ) - ∫ s in Ioc 0 u, (1 : ℝ)) 𝒢 P := by
    have heq : (fun u ω ↦ (Ntilde u ω : ℝ) - ∫ s in Ioc 0 u, (1 : ℝ)) =
        fun u ω ↦ (Ntilde u ω : ℝ) - max u 0 := by
      ext u ω
      rcases le_or_gt u 0 with hu | hu
      · simp [Ioc_eq_empty (not_lt.mpr hu), max_eq_right hu]
      · simp [sub_zero, max_eq_left hu.le]
    rw [heq]; exact hmart
  have hind_law : ∀ ⦃u₁ u₂ : ℝ⦄ (hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u₂),
      Indep (MeasurableSpace.comap (fun ω ↦ Ntilde u₂ ω - Ntilde u₁ ω) inferInstance) (𝒢 u₁) P ∧
      HasLaw (fun ω ↦ Ntilde u₂ ω - Ntilde u₁ ω)
        (poissonMeasure ⟨u₂ - u₁, sub_nonneg.mpr hu⟩) P := by
    intro u₁ u₂ hu₁ hu
    have hrate : (⟨∫ u in Ioc u₁ u₂, (1 : ℝ),
        setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ zero_le_one⟩ : ℝ≥0) =
        ⟨u₂ - u₁, sub_nonneg.mpr hu⟩ := by
      ext; simp [hu]
    simpa only [hrate] using indep_and_hasLaw_poissonMeasure_of_martingale
      (r₀ := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one)
      (fun _ _ ↦ integrableOn_const measure_Ioc_lt_top.ne)
      hadap hpath hmart_unit hu₁ hu
  refine ⟨hind_law, ?_⟩
  refine isStochasticIntensity_of_indep_hasLaw_poissonMeasure (r₀ := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ integrableOn_const measure_Ioc_lt_top.ne) hadap
    (fun r₀ hr₀ ↦ by
      rcases lt_or_eq_of_le hr₀ with hlt | rfl
      · exact EventuallyEq.of_eq (by ext ω; simp [Ntilde, timeChangeCount, not_le.mpr hlt])
      · have hτ0 : ∀ᵐ ω ∂P, timeChangeTau Λ 0 ω ≠ ⊤ := by
          filter_upwards [hΛ_top] with ω htop
          obtain ⟨t, ht⟩ := (Filter.tendsto_atTop_atTop.mp htop) (1 : ℝ)
          exact ne_top_of_le_ne_top WithTop.coe_ne_top
            (timeChangeTau_le_of_lt (t := ⟨max t 0, le_max_right _ _⟩)
              (lt_of_lt_of_le zero_lt_one (ht (max t 0) (le_max_left _ _))))
        have hflat := ae_const_on_flat_interval hℱ_rc hH_mono hH_rc hΛ0
          hr.adapted_integratedIntensity hΛ_mono hΛ_cont hr.integrable_integratedIntensity
          hr.martingale_compensatedCount
        filter_upwards [hτ0, hflat] with ω hfin hfl
        have hA_eq : Λ 0 ω = Λ ((timeChangeTau Λ 0 ω).untopA : ℝ) ω :=
          (hΛ0 ω).trans (eval_at_timeChangeTau (hΛ0 ω) (hΛ_cont ω) hfin).symm
        have hH_eq : H 0 ω = H ((timeChangeTau Λ 0 ω).untopA : ℝ) ω :=
          hfl 0 (timeChangeTau Λ 0 ω).untopA bot_le hA_eq
        simp [Ntilde, timeChangeCount, hfin, ← hH_eq, hH_nonpos 0 le_rfl ω])
    (fun u₁ u₂ hu₁ hu ↦ hpath.mono fun ω hω ↦ hω.1 hu₁ (hu₁.trans hu) hu)
    (fun u₁ u₂ hu₁ hu ↦ (hind_law hu₁ hu).1)
    (fun {u₁ u₂} hu₁ hu ↦ by
      have hrate : (⟨∫ u in Ioc u₁ u₂, (1 : ℝ),
          setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ zero_le_one⟩ : ℝ≥0) =
          ⟨u₂ - u₁, sub_nonneg.mpr hu⟩ := by
        ext; simp [hu]
      simpa only [hrate] using (hind_law hu₁ hu).2)

end TimeChangePoisson
end Papers.arxiv_2511_13554
