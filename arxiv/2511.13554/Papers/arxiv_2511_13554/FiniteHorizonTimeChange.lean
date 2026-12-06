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

public import Papers.arxiv_2511_13554.RandomTimeChange

import TauCeti.Probability.Renewal.Exponential.Independence
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Finite-Horizon Random Time-Change Theorem on `[0, T]`

This file proves the finite-horizon version of Meyer's random time-change theorem
(Theorem 4.1, `random_time_change_on_Icc`) on any `[0, T]` without requiring
divergence of the integrated intensity `Λ` as `t → ∞`, by adjoining an independent unit-rate
exponential renewal Poisson process on `(T, ∞)`.

## Main declarations

* `Papers.arxiv_2511_13554.random_time_change_on_Icc`

## Source correspondence

* Appendix / Theorem 4.1: finite-horizon extension and pathwise match on
  `0 ≤ u < Λ_T`.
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

/-! ### Finite-Horizon Random Time-Change Theorem on `[0, T]` -/

section FiniteHorizonTimeChange

private def unitPoissonMeasure : Measure (ℕ → ℝ≥0) :=
  Measure.infinitePi fun _ : ℕ ↦ (expMeasure ((1 : ℝ≥0) : ℝ)).map Real.toNNReal

private instance : IsProbabilityMeasure unitPoissonMeasure := by
  have _ : IsProbabilityMeasure (expMeasure ((1 : ℝ≥0) : ℝ)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  have _ : ∀ n : ℕ, IsProbabilityMeasure ((expMeasure ((1 : ℝ≥0) : ℝ)).map Real.toNNReal) :=
    fun _ ↦ (Measure.isProbabilityMeasure_map_iff measurable_real_toNNReal.aemeasurable).mpr
      inferInstance
  unfold unitPoissonMeasure
  infer_instance

private lemma exists_unitPoissonProcess :
    ∃ (P₀ : Measure (ℕ → ℝ≥0)) (_ : IsProbabilityMeasure P₀)
      (ℱ₀ : Filtration ℝ MeasurableSpace.pi) (N₀ : ℝ → (ℕ → ℝ≥0) → ℕ),
      Adapted ℱ₀ N₀ ∧
      (∀ s ≤ 0, ∀ ω₀, N₀ s ω₀ = 0) ∧
      (∀ ω₀, MonotoneOn (fun t ↦ N₀ t ω₀) (Ici 0)) ∧
      (∀ ω₀, ∀ t ≥ 0, ContinuousWithinAt (fun u ↦ N₀ u ω₀) (Ici t) t) ∧
      (∀ ω₀, ∀ x > 0, ∃ δ > 0, ∀ y, x - δ < y → y < x → N₀ x ω₀ - N₀ y ω₀ ≤ 1) ∧
      (∀ ⦃u₁ u₂ : ℝ⦄, 0 ≤ u₁ → ∀ (hu : u₁ ≤ u₂),
        Indep (MeasurableSpace.comap (fun ω₀ ↦ N₀ u₂ ω₀ - N₀ u₁ ω₀) inferInstance) (ℱ₀ u₁) P₀ ∧
        HasLaw (fun ω₀ ↦ N₀ u₂ ω₀ - N₀ u₁ ω₀)
          (poissonMeasure ⟨u₂ - u₁, sub_nonneg.mpr hu⟩) P₀) ∧
      IsStochasticIntensity ℱ₀ P₀ (fun t ω₀ ↦ (N₀ t ω₀ : ℝ)) (fun _ _ ↦ 1) := by
  let Ω₀ := ℕ → ℝ≥0
  let P₀ : Measure Ω₀ := unitPoissonMeasure
  have _ : IsProbabilityMeasure (expMeasure ((1 : ℝ≥0) : ℝ)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  have _ : ∀ n : ℕ, IsProbabilityMeasure ((expMeasure ((1 : ℝ≥0) : ℝ)).map Real.toNNReal) :=
    fun _ ↦ (Measure.isProbabilityMeasure_map_iff measurable_real_toNNReal.aemeasurable).mpr
      inferInstance
  let T_raw : ℕ → Ω₀ → ℝ≥0 := fun n ω₀ ↦ ω₀ n
  have hT_raw_meas : ∀ n, Measurable (T_raw n) := fun n ↦ measurable_pi_apply n
  have hT_raw_indep : iIndepFun T_raw P₀ := by
    unfold P₀ unitPoissonMeasure
    exact iIndepFun_infinitePi fun _ ↦ measurable_id
  have hT_raw_law : ∀ n, HasLaw (fun ω₀ ↦ (T_raw n ω₀ : ℝ)) (expMeasure ((1 : ℝ≥0) : ℝ)) P₀ := by
    intro n
    have h1 : HasLaw (T_raw n) ((expMeasure ((1 : ℝ≥0) : ℝ)).map Real.toNNReal) P₀ := by
      refine ⟨(hT_raw_meas n).aemeasurable, ?_⟩
      unfold P₀ unitPoissonMeasure
      exact (measurePreserving_eval_infinitePi _ n).map_eq
    have hcoe_map :
        ((expMeasure ((1 : ℝ≥0) : ℝ)).map Real.toNNReal).map NNReal.toReal =
          expMeasure ((1 : ℝ≥0) : ℝ) := by
      rw [Measure.map_map NNReal.continuous_coe.measurable measurable_real_toNNReal]
      refine (Measure.map_congr ?_).trans Measure.map_id
      filter_upwards [ae_pos_expMeasure ((1 : ℝ≥0) : ℝ)] with x hx; exact Real.coe_toNNReal x hx.le
    exact hcoe_map ▸ (hasLaw_map (X := NNReal.toReal) NNReal.continuous_coe.aemeasurable).comp h1
  let G_good : Set Ω₀ :=
    {ω₀ : Ω₀ | (∀ n : ℕ, 0 < ω₀ n) ∧ ∀ N : ℕ, ∃ k : ℕ, (N : ℝ≥0) ≤ arrival T_raw k ω₀}
  have hG_eq : G_good =
      (⋂ n : ℕ, {ω₀ : Ω₀ | (0 : ℝ≥0) < T_raw n ω₀}) ∩
        (⋂ N : ℕ, ⋃ k : ℕ, {ω₀ : Ω₀ | (N : ℝ≥0) ≤ arrival T_raw k ω₀}) := by
    ext ω₀; simp [G_good, T_raw]
  have hG_meas : MeasurableSet G_good := by
    rw [hG_eq]
    refine (MeasurableSet.iInter fun n ↦
      measurableSet_lt (measurable_const (a := (0 : ℝ≥0))) (hT_raw_meas n)).inter ?_
    exact MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun k ↦
      measurableSet_le (measurable_const (a := (N : ℝ≥0))) (measurable_arrival hT_raw_meas k)
  have hG_ae : ∀ᵐ ω₀ ∂P₀, ω₀ ∈ G_good := by
    have hae_pos : ∀ᵐ ω₀ ∂P₀, ∀ n : ℕ, (0 : ℝ≥0) < T_raw n ω₀ := ae_all_iff.mpr fun n ↦ by
      filter_upwards [ae_pos_of_hasLaw_expMeasure (hT_raw_law n)] with ω₀ hω₀
      exact_mod_cast hω₀
    have hae_top : ∀ᵐ ω₀ ∂P₀, Tendsto (fun k ↦ arrival T_raw k ω₀) atTop atTop :=
      ae_tendsto_arrival_atTop_of_expMeasure (r := 1) hT_raw_indep hT_raw_law
    filter_upwards [hae_pos, hae_top] with ω₀ h1 h2
    refine ⟨h1, fun N ↦ ?_⟩
    obtain ⟨k, hk⟩ := Filter.tendsto_atTop_atTop.mp h2 (N : ℝ≥0)
    exact ⟨k, hk k le_rfl⟩
  classical
  let T_good : ℕ → Ω₀ → ℝ≥0 := fun n ω₀ ↦ if ω₀ ∈ G_good then ω₀ n else 1
  have hT_good_meas : ∀ n, Measurable (T_good n) :=
    fun n ↦ (hT_raw_meas n).ite hG_meas measurable_const
  have hT_good_pos : ∀ ω₀ n, 0 < T_good n ω₀ := fun ω₀ n ↦ by
    by_cases h : ω₀ ∈ G_good
    · dsimp only [T_good]; rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; exact h.1 n
    · dsimp only [T_good]; rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; exact zero_lt_one
  have hT_good_top : ∀ ω₀, Tendsto (fun k ↦ arrival T_good k ω₀) atTop atTop := by
    intro ω₀
    by_cases h : ω₀ ∈ G_good
    · have harr : ∀ k, arrival T_good k ω₀ = arrival T_raw k ω₀ := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [arrival_succ, arrival_succ, ih]
          dsimp only [T_good]; rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      simp_rw [harr]
      refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_
      obtain ⟨k, hk⟩ := h.2 (Nat.ceil (b : ℝ))
      refine ⟨k, fun m hm ↦ ?_⟩
      exact (show b ≤ (Nat.ceil (b : ℝ) : ℝ≥0) from by exact_mod_cast Nat.le_ceil (b : ℝ)).trans
        (hk.trans (monotone_arrival T_raw ω₀ hm))
    · have harr : ∀ k, arrival T_good k ω₀ = (k : ℝ≥0) := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [arrival_succ, ih]
          dsimp only [T_good]; rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; push_cast; rfl
      simp_rw [harr]; exact tendsto_natCast_atTop_atTop
  have h_id_ae : (fun ω₀ : Ω₀ ↦ fun n ↦ T_good n ω₀) =ᵐ[P₀] id := by
    filter_upwards [hG_ae] with ω₀ hω₀
    ext n; dsimp only [T_good, id]; rw [ite_eq_left_of_eq_true _ _ (eq_true hω₀)]
  have h_map_good : P₀.map (fun ω₀ n ↦ T_good n ω₀) = P₀ :=
    (Measure.map_congr h_id_ae).trans Measure.map_id
  have hT_good_indep : iIndepFun T_good P₀ := by
    have hmeas_φ : Measurable (fun ω₀ : Ω₀ ↦ fun k ↦ T_good k ω₀) :=
      measurable_pi_iff.mpr hT_good_meas
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hS_eq : (⋂ i ∈ S, T_good i ⁻¹' sets i) =
        (fun ω₀ k ↦ T_good k ω₀) ⁻¹' (⋂ i ∈ S, T_raw i ⁻¹' sets i) := by
      ext ω₀; simp [T_raw]
    have h_meas_i (i : ℕ) (hi : i ∈ S) : MeasurableSet (T_raw i ⁻¹' sets i) :=
      (hT_raw_meas i) (hsets i hi)
    have h_pre_map :
        P₀ ((fun ω₀ k ↦ T_good k ω₀) ⁻¹' (⋂ i ∈ S, T_raw i ⁻¹' sets i)) =
          P₀ (⋂ i ∈ S, T_raw i ⁻¹' sets i) := by
      have hmS : MeasurableSet (⋂ i ∈ S, T_raw i ⁻¹' sets i) :=
        MeasurableSet.biInter S.countable_toSet h_meas_i
      change P₀ ((fun ω₀ k ↦ T_good k ω₀) ⁻¹' (⋂ i ∈ S, T_raw i ⁻¹' sets i)) =
        P₀ (⋂ i ∈ S, T_raw i ⁻¹' sets i)
      rw [← Measure.map_apply hmeas_φ hmS, h_map_good]
    rw [hS_eq, h_pre_map]
    have h_ind := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hT_raw_indep) S (sets := sets)
      hsets
    refine h_ind.trans (Finset.prod_congr rfl fun i hi ↦ ?_)
    have h1 : T_good i ⁻¹' sets i = (fun ω₀ k ↦ T_good k ω₀) ⁻¹' (T_raw i ⁻¹' sets i) := rfl
    rw [h1, ← Measure.map_apply hmeas_φ (h_meas_i i hi), h_map_good]
  have hT_good_law :
      ∀ n, HasLaw (fun ω₀ ↦ (T_good n ω₀ : ℝ)) (expMeasure ((1 : ℝ≥0) : ℝ)) P₀ := fun n ↦
    (hT_raw_law n).congr (by
      filter_upwards [hG_ae] with ω₀ hω₀
      dsimp only [T_good, T_raw]; rw [ite_eq_left_of_eq_true _ _ (eq_true hω₀)])
  let N₀ : ℝ → Ω₀ → ℕ := fun t ω₀ ↦ if t ≤ 0 then 0 else renewalCountNat T_good t.toNNReal ω₀
  have hN₀_eq_nn (t : ℝ) (ht : 0 ≤ t) (ω₀ : Ω₀) :
      N₀ t ω₀ = renewalCountNat T_good t.toNNReal ω₀ := by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · simp only [N₀, le_rfl, ↓reduceIte, Real.toNNReal_zero]
      symm; rw [renewalCountNat_eq_iff (hT_good_top ω₀)]
      exact ⟨by simp [arrival_zero],
        by rw [arrival_succ, arrival_zero, zero_add]; exact hT_good_pos ω₀ 0⟩
    · simp [N₀, not_le.mpr hpos]
  have hN₀_meas (t : ℝ) : Measurable (N₀ t) := by
    by_cases ht : t ≤ 0
    · simp only [N₀, ht, ↓reduceIte, measurable_const]
    · simp only [N₀, ht, ↓reduceIte]; exact measurable_renewalCountNat hT_good_meas t.toNNReal
  let ℱ₀ : Filtration ℝ MeasurableSpace.pi :=
    Filtration.natural (fun t ω₀ ↦ (N₀ t ω₀ : ℝ))
      (fun t ↦ (measurable_from_top.comp (hN₀_meas t)).stronglyMeasurable)
  have hN₀_adap : Adapted ℱ₀ N₀ := by
    intro t
    have hm : @Measurable Ω₀ ℝ (ℱ₀ t) _ (fun ω₀ ↦ (N₀ t ω₀ : ℝ)) :=
      (Filtration.stronglyAdapted_natural (u := fun t ω₀ ↦ (N₀ t ω₀ : ℝ))
        (fun t ↦ (measurable_from_top.comp (hN₀_meas t)).stronglyMeasurable) t).measurable
    let _ : MeasurableSpace Ω₀ := ℱ₀ t
    refine measurable_to_countable' fun k ↦ ?_
    have hset : N₀ t ⁻¹' {k} = (fun ω₀ ↦ (N₀ t ω₀ : ℝ)) ⁻¹' {(k : ℝ)} := by
      ext ω₀; simp [Nat.cast_inj]
    rw [hset]; exact hm (measurableSet_singleton (k : ℝ))
  have hN₀_nonpos : ∀ s ≤ 0, ∀ ω₀, N₀ s ω₀ = 0 := fun s hs ω₀ ↦ by simp [N₀, hs]
  have hN₀_mono : ∀ ω₀, MonotoneOn (fun t ↦ N₀ t ω₀) (Ici 0) := by
    intro ω₀ a ha b hb hab
    dsimp only
    rw [hN₀_eq_nn a ha ω₀, hN₀_eq_nn b hb ω₀]
    exact monotone_renewalCountNat T_good ω₀ (Real.toNNReal_mono hab)
  have hN₀_rc : ∀ ω₀, ∀ t ≥ 0, ContinuousWithinAt (fun u ↦ N₀ u ω₀) (Ici t) t := by
    intro ω₀ t ht
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure, eventually_nhdsWithin_iff]
    have hev := eventually_renewalCountNat_eq_nhdsGE T_good t.toNNReal ω₀
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ_prop⟩ := hev
    filter_upwards [Iio_mem_nhds (lt_add_of_pos_right t hδ)] with s hs hts
    have hs_lt : s < t + δ := hs
    have hs0 : 0 ≤ s := ht.trans hts
    have hdist : dist s.toNNReal t.toNNReal < δ := by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by
        rw [Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ ht]; exact hts))]
      rw [Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ ht]; linarith [hs_lt]
    rw [hN₀_eq_nn s hs0 ω₀, hN₀_eq_nn t ht ω₀]
    exact hδ_prop hdist (Real.toNNReal_mono hts)
  have hN₀_jump : ∀ ω₀, ∀ x > 0, ∃ δ > 0, ∀ y, x - δ < y → y < x → N₀ x ω₀ - N₀ y ω₀ ≤ 1 := by
    intro ω₀ x hx
    let m₀ := renewalCountNat T_good x.toNNReal ω₀
    cases hm₀ : m₀ with
    | zero =>
      refine ⟨1, zero_lt_one, fun y _ _ ↦ ?_⟩
      by_cases hy : y ≤ 0 <;> simp [N₀, not_le.mpr hx, hm₀, m₀, hy]
    | succ k =>
      have hk_le : (arrival T_good (k + 1) ω₀ : ℝ) ≤ x := by
        have h1 := (le_renewalCountNat_iff (hT_good_top ω₀) (t := x.toNNReal) (n := k + 1)).mp
          (by rw [← hm₀])
        simpa [Real.coe_toNNReal _ hx.le] using show (arrival T_good (k + 1) ω₀ : ℝ) ≤ x.toNNReal
          from by exact_mod_cast h1
      rcases lt_or_eq_of_le hk_le with hlt | heq
      · refine ⟨min x (x - (arrival T_good (k + 1) ω₀ : ℝ)),
          lt_min hx (sub_pos.mpr hlt), fun y hy1 _ ↦ ?_⟩
        have hy_pos : 0 < y := by linarith [min_le_left x (x - (arrival T_good (k + 1) ω₀ : ℝ))]
        have hy_ge : arrival T_good (k + 1) ω₀ ≤ y.toNNReal := by
          rw [Real.le_toNNReal_iff_coe_le hy_pos.le]
          linarith [min_le_right x (x - (arrival T_good (k + 1) ω₀ : ℝ))]
        have hNy :=
          (le_renewalCountNat_iff (hT_good_top ω₀) (t := y.toNNReal) (n := k + 1)).mpr hy_ge
        simp only [N₀, not_le.mpr hx, not_le.mpr hy_pos]
        change m₀ - renewalCountNat T_good y.toNNReal ω₀ ≤ 1
        rw [hm₀]; omega
      · cases k with
        | zero =>
          refine ⟨1, zero_lt_one, fun y _ _ ↦ ?_⟩
          by_cases hy : y ≤ 0 <;> simp [N₀, not_le.mpr hx, hm₀, m₀, hy]
        | succ j =>
          have hj_lt : (arrival T_good (j + 1) ω₀ : ℝ) < arrival T_good (j + 2) ω₀ := by
            have : (0 : ℝ≥0) < T_good (j + 1) ω₀ := hT_good_pos ω₀ (j + 1)
            simpa [arrival_succ] using show (arrival T_good (j + 1) ω₀ : ℝ) <
              (arrival T_good (j + 1) ω₀ : ℝ) + T_good (j + 1) ω₀ by
              linarith [show (0 : ℝ) < T_good (j + 1) ω₀ from by exact_mod_cast this]
          have harr_pos : (0 : ℝ) < (arrival T_good (j + 2) ω₀ : ℝ) := by
            have h0 : (0 : ℝ≥0) < arrival T_good 1 ω₀ := by
              rw [arrival_succ, arrival_zero, zero_add]; exact hT_good_pos ω₀ 0
            exact_mod_cast lt_of_lt_of_le h0
              (monotone_arrival T_good ω₀ (Nat.succ_le_succ (Nat.zero_le (j + 1))))
          refine ⟨min x (x - arrival T_good (j + 1) ω₀),
            lt_min hx (by rw [← heq]; exact sub_pos.mpr hj_lt), fun y hy1 _ ↦ ?_⟩
          have hy_pos : 0 < y := by
            linarith [min_le_left x (x - arrival T_good (j + 1) ω₀)]
          have hy_ge : arrival T_good (j + 1) ω₀ ≤ y.toNNReal := by
            rw [Real.le_toNNReal_iff_coe_le hy_pos.le]
            linarith [min_le_right x (x - arrival T_good (j + 1) ω₀)]
          have hNy :=
            (le_renewalCountNat_iff (hT_good_top ω₀) (t := y.toNNReal) (n := j + 1)).mpr hy_ge
          dsimp only [N₀]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hx)),
            ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hy_pos))]
          change m₀ - renewalCountNat T_good y.toNNReal ω₀ ≤ 1
          rw [hm₀]; omega
  have hN₀_indep_law : ∀ ⦃u₁ u₂ : ℝ⦄, 0 ≤ u₁ → ∀ (hu : u₁ ≤ u₂),
      Indep (MeasurableSpace.comap (fun ω₀ ↦ N₀ u₂ ω₀ - N₀ u₁ ω₀) inferInstance) (ℱ₀ u₁) P₀ ∧
      HasLaw (fun ω₀ ↦ N₀ u₂ ω₀ - N₀ u₁ ω₀)
        (poissonMeasure ⟨u₂ - u₁, sub_nonneg.mpr hu⟩) P₀ := by
    intro u₁ u₂ hu₁ hu
    have hu2 : 0 ≤ u₂ := hu₁.trans hu
    have h_diff_eq : (fun ω₀ ↦ N₀ u₂ ω₀ - N₀ u₁ ω₀) =
        fun ω₀ ↦ renewalCountNat T_good (u₁.toNNReal + (u₂ - u₁).toNNReal) ω₀ -
          renewalCountNat T_good u₁.toNNReal ω₀ := by
      ext ω₀
      rw [hN₀_eq_nn u₂ hu2 ω₀, hN₀_eq_nn u₁ hu₁ ω₀, ← Real.toNNReal_add hu₁ (sub_nonneg.mpr hu),
        add_sub_cancel]
    have h_ind_base := (indepFun_renewalCountNat_future_history_of_expMeasure
      hT_good_meas hT_good_indep hT_good_law u₁.toNNReal).comp
      (measurable_pi_apply (u₂ - u₁).toNNReal) measurable_id
    have h_ind : Indep (MeasurableSpace.comap (fun ω₀ ↦ N₀ u₂ ω₀ - N₀ u₁ ω₀) inferInstance)
        (ℱ₀ u₁) P₀ := by
      have h_ind_eq : IndepFun (fun ω₀ ↦ N₀ u₂ ω₀ - N₀ u₁ ω₀)
          (fun ω₀ (s : Iic u₁.toNNReal) ↦ renewalCountNat T_good s.1 ω₀) P₀ := by
        simpa only [Function.id_comp, Function.comp_def, id_eq, ← h_diff_eq] using
          (h_ind_base : IndepFun _ _ P₀)
      refine indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ _).mp h_ind_eq) ?_
      · refine iSup₂_le fun v hv ↦ ?_
        dsimp only
        by_cases hv0 : v ≤ 0
        · have hz : (fun ω₀ ↦ (N₀ v ω₀ : ℝ)) = 0 := by ext ω₀; simp [hN₀_nonpos v hv0 ω₀]
          rw [hz, show (0 : Ω₀ → ℝ) = fun _ ↦ 0 from rfl, MeasurableSpace.comap_const]; exact bot_le
        · have hv_pos : 0 ≤ v := (not_le.mp hv0).le
          have hv_mem : v.toNNReal ∈ Iic u₁.toNNReal := Real.toNNReal_mono hv
          rw [show (fun ω₀ ↦ (N₀ v ω₀ : ℝ)) =
              (fun f : Iic u₁.toNNReal → ℕ ↦ (f ⟨v.toNNReal, hv_mem⟩ : ℝ)) ∘
                (fun ω₀ (s : Iic u₁.toNNReal) ↦ renewalCountNat T_good s.1 ω₀) from by
              ext ω₀; simp [hN₀_eq_nn v hv_pos ω₀], ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono
            ((measurable_from_top.comp
              (measurable_pi_apply (⟨v.toNNReal, hv_mem⟩ : Iic u₁.toNNReal))).comap_le)
    have h_law := hasLaw_renewalCountNat_sub_poissonMeasure hT_good_meas hT_good_indep hT_good_law
      u₁.toNNReal (u₂ - u₁).toNNReal
    have h_rate : (u₂ - u₁).toNNReal = ⟨u₂ - u₁, sub_nonneg.mpr hu⟩ := by
      ext; exact Real.coe_toNNReal _ (sub_nonneg.mpr hu)
    rw [one_mul] at h_law
    have h_law' : HasLaw (fun ω₀ ↦ N₀ u₂ ω₀ - N₀ u₁ ω₀)
        (poissonMeasure ⟨u₂ - u₁, sub_nonneg.mpr hu⟩) P₀ := by
      rw [h_diff_eq, ← h_rate]
      exact h_law
    exact ⟨h_ind, h_law'⟩
  have hN₀_intensity : IsStochasticIntensity ℱ₀ P₀ (fun t ω₀ ↦ (N₀ t ω₀ : ℝ)) (fun _ _ ↦ 1) :=
    isStochasticIntensity_of_indep_hasLaw_poissonMeasure (r₀ := fun _ ↦ (1 : ℝ))
      (fun _ _ ↦ zero_le_one) (fun _ _ ↦ integrableOn_const measure_Ioc_lt_top.ne) hN₀_adap
      (fun r₀ hr₀ ↦ EventuallyEq.of_eq (by ext ω₀; simp [hN₀_nonpos r₀ hr₀ ω₀]))
      (fun s t hs hst ↦ ae_of_all _ fun ω₀ ↦ hN₀_mono ω₀ hs (hs.trans hst) hst)
      (fun s t hs hst ↦ (hN₀_indep_law hs hst).1)
      (fun s t hs hst ↦ by
        have hrate : (⟨∫ u in Ioc s t, (1 : ℝ),
            setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ zero_le_one⟩ : ℝ≥0) =
            ⟨t - s, sub_nonneg.mpr hst⟩ := by
          ext; simp [hst]
        simpa only [hrate] using (hN₀_indep_law hs hst).2)
  exact ⟨P₀, inferInstance, ℱ₀, N₀, hN₀_adap, hN₀_nonpos, hN₀_mono, hN₀_rc, hN₀_jump,
    hN₀_indep_law, hN₀_intensity⟩

/-- **Finite-Horizon Random Time-Change Theorem on `[0, T]`** (Theorem 4.1):
for any `(ℱ, P)`-counting process `H` with stochastic intensity `r` on `[0, ∞)` and any finite
horizon `T ≥ 0` (with no divergence requirement on `Λ`), extending `(Ω, m, P)` by an independent
unit-rate Poisson process yields a coupled probability space `(Ω', m', P')`, a measure-preserving
projection `proj : Ω' → Ω`, a filtration `𝒢`, and a standard unit-rate Poisson process `Ntilde` such
that `Ntilde u ω' = H (τ u (proj ω')) (proj ω')` `P'`-a.s. for all `0 ≤ u < Λ T (proj ω')`. -/
theorem random_time_change_on_Icc.{u} {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {H : ℝ → Ω → ℕ}
    {r : ℝ → Ω → ℝ} (_hℱ_rc : ℱ.IsRightContinuous) (hH_adap : Adapted ℱ H)
    (hH_nonpos : ∀ r₀ ≤ 0, ∀ ω, H r₀ ω = 0)
    (hH_mono : ∀ ω, MonotoneOn (fun t ↦ H t ω) (Ici 0))
    (hH_rc : ∀ ω, ∀ t ≥ 0, ContinuousWithinAt (fun u ↦ H u ω) (Ici t) t)
    (hH_jump : ∀ᵐ ω ∂P, ∀ x > 0, ∃ δ > 0, ∀ y, x - δ < y → y < x → H x ω - H y ω ≤ 1)
    (hr : IsStochasticIntensity ℱ P (fun t ω ↦ (H t ω : ℝ)) r) (T : ℝ) (hT : 0 ≤ T) :
    ∃ (Ω' : Type u) (m' : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (proj : Ω' → Ω) (𝒢 : Filtration ℝ m') (Ntilde : ℝ → Ω' → ℕ),
      MeasurePreserving proj P' P ∧
      IsStochasticIntensity 𝒢 P' (fun u ω' ↦ (Ntilde u ω' : ℝ)) (fun _ _ ↦ 1) ∧
      (∀ ⦃u₁ u₂ : ℝ⦄ (_hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u₂),
        Indep (MeasurableSpace.comap (fun ω' ↦ Ntilde u₂ ω' - Ntilde u₁ ω') inferInstance)
          (𝒢 u₁) P' ∧
        HasLaw (fun ω' ↦ Ntilde u₂ ω' - Ntilde u₁ ω')
          (poissonMeasure ⟨u₂ - u₁, sub_nonneg.mpr hu⟩) P') ∧
      (∀ᵐ ω' ∂P', ∀ u : ℝ, 0 ≤ u → u < integratedIntensity r T (proj ω') →
        Ntilde u ω' =
          H ((timeChangeTau (integratedIntensity r) u.toNNReal (proj ω')).untopA : ℝ)
            (proj ω')) := by
  let Ω₀ := ℕ → ℝ≥0
  obtain ⟨P₀, hP₀_prob, ℱ₀, N₀, hN₀_adap, hN₀_nonpos, hN₀_mono, hN₀_rc, hN₀_jump,
    _, hN₀_intensity⟩ := exists_unitPoissonProcess
  have _ : IsProbabilityMeasure P₀ := hP₀_prob
  let Ω' := Ω × Ω₀
  let m' : MeasurableSpace Ω' := @MeasurableSpace.prod Ω Ω₀ m MeasurableSpace.pi
  let P' : Measure Ω' := P.prod P₀
  have _ : IsProbabilityMeasure P' := by dsimp only [P', Ω']; infer_instance
  let r_ext : ℝ → Ω' → ℝ := fun t ω' ↦ if t ≤ T then r t ω'.1 else 1
  let H_ext : ℝ → Ω' → ℕ := fun t ω' ↦ if t ≤ T then H t ω'.1 else H T ω'.1 + N₀ (t - T) ω'.2
  let 𝒢₀ : Filtration ℝ m' :=
    { seq := fun t ↦ if t ≤ T then (ℱ t).comap Prod.fst
        else (ℱ T).comap Prod.fst ⊔ (ℱ₀ (t - T)).comap Prod.snd
      mono' := fun s t hst ↦ by
        dsimp only
        split_ifs with hs ht ht
        · exact MeasurableSpace.comap_mono (ℱ.mono hst)
        · exact (MeasurableSpace.comap_mono (ℱ.mono hs)).trans le_sup_left
        · exact absurd (hst.trans ht) hs
        · exact sup_le_sup_left (MeasurableSpace.comap_mono (ℱ₀.mono (by linarith))) _
      le' := fun t ↦ by
        dsimp only [m']
        split_ifs with ht
        · exact (MeasurableSpace.comap_mono (ℱ.le t)).trans measurable_fst.comap_le
        · exact sup_le ((MeasurableSpace.comap_mono (ℱ.le T)).trans measurable_fst.comap_le)
            ((MeasurableSpace.comap_mono (ℱ₀.le _)).trans measurable_snd.comap_le) }
  let 𝒢 := 𝒢₀.rightCont
  have h𝒢_rc : 𝒢.IsRightContinuous := Filtration.instIsRightContinuousRightCont
  have hH_ext_adap_raw : Adapted 𝒢₀ H_ext := by
    intro t
    by_cases ht : t ≤ T
    · have h_eq : H_ext t = fun ω' ↦ H t ω'.1 := by ext ω'; simp [H_ext, ht]
      rw [h_eq]
      change @Measurable Ω' ℕ (if t ≤ T then (ℱ t).comap Prod.fst else _) _ _
      rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
      exact (hH_adap t).comp (@Measurable.of_comap_le Ω' Ω _ _ Prod.fst le_rfl)
    · have h_eq : H_ext t = fun ω' ↦ H T ω'.1 + N₀ (t - T) ω'.2 := by ext ω'; simp [H_ext, ht]
      rw [h_eq]
      change @Measurable Ω' ℕ
        (if t ≤ T then _ else (ℱ T).comap Prod.fst ⊔ (ℱ₀ (t - T)).comap Prod.snd) _ _
      rw [ite_eq_right_of_eq_false _ _ (eq_false ht)]
      have hm1 : @Measurable Ω' ℕ ((ℱ T).comap Prod.fst ⊔ (ℱ₀ (t - T)).comap Prod.snd) _
          (fun ω' ↦ H T ω'.1) :=
        ((hH_adap T).comp (@Measurable.of_comap_le Ω' Ω _ _ Prod.fst le_rfl)).mono
          le_sup_left le_rfl
      have hm2 : @Measurable Ω' ℕ ((ℱ T).comap Prod.fst ⊔ (ℱ₀ (t - T)).comap Prod.snd) _
          (fun ω' ↦ N₀ (t - T) ω'.2) :=
        ((hN₀_adap (t - T)).comp (@Measurable.of_comap_le Ω' Ω₀ _ _ Prod.snd le_rfl)).mono
          le_sup_right le_rfl
      exact hm1.add hm2
  have hH_ext_adap : Adapted 𝒢 H_ext := fun t ↦ (hH_ext_adap_raw t).mono (𝒢₀.le_rightCont t) le_rfl
  have hH_ext_nonpos : ∀ r₀ ≤ 0, ∀ ω', H_ext r₀ ω' = 0 := fun r₀ hr₀ ω' ↦ by
    dsimp only [H_ext]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (hr₀.trans hT))]
    exact hH_nonpos r₀ hr₀ ω'.1
  have hH_ext_mono : ∀ ω', MonotoneOn (fun t ↦ H_ext t ω') (Ici 0) := by
    intro ω' a ha b hb hab
    dsimp only [H_ext]
    by_cases haT : a ≤ T
    · by_cases hbT : b ≤ T
      · rw [ite_eq_left_of_eq_true _ _ (eq_true haT), ite_eq_left_of_eq_true _ _ (eq_true hbT)]
        exact hH_mono ω'.1 ha hb hab
      · rw [ite_eq_left_of_eq_true _ _ (eq_true haT), ite_eq_right_of_eq_false _ _ (eq_false hbT)]
        exact (hH_mono ω'.1 ha hT haT).trans (Nat.le_add_right _ _)
    · by_cases hbT : b ≤ T
      · exact absurd (hab.trans hbT) haT
      · rw [ite_eq_right_of_eq_false _ _ (eq_false haT),
          ite_eq_right_of_eq_false _ _ (eq_false hbT)]
        have ha_gt : T < a := not_le.mp haT
        have hb_gt : T < b := not_le.mp hbT
        exact Nat.add_le_add_left
          (hN₀_mono ω'.2 (sub_nonneg.mpr ha_gt.le) (sub_nonneg.mpr hb_gt.le) (by linarith)) _
  have hH_ext_rc : ∀ ω', ∀ t ≥ 0, ContinuousWithinAt (fun u ↦ H_ext u ω') (Ici t) t := by
    intro ω' t ht
    rcases lt_trichotomy t T with htT | rfl | htT
    · have hev : (fun u ↦ H_ext u ω') =ᶠ[𝓝[Ici t] t] fun u ↦ H u ω'.1 := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htT)] with u hu
        dsimp only [H_ext]; exact ite_eq_left_of_eq_true _ _ (eq_true hu.le)
      exact (hH_rc ω'.1 t ht).congr_of_eventuallyEq hev
        (by dsimp only [H_ext]; exact ite_eq_left_of_eq_true _ _ (eq_true htT.le))
    · rw [ContinuousWithinAt, nhds_discrete, tendsto_pure, eventually_nhdsWithin_iff]
      have hrc0 := hN₀_rc ω'.2 0 le_rfl
      rw [ContinuousWithinAt, nhds_discrete, tendsto_pure, eventually_nhdsWithin_iff] at hrc0
      rw [Metric.eventually_nhds_iff] at hrc0
      obtain ⟨δ, hδ, hδ_prop⟩ := hrc0
      filter_upwards [Iio_mem_nhds (lt_add_of_pos_right t hδ)] with u hu_lt hTu
      have hTu' : t ≤ u := hTu
      have hu_lt' : u < t + δ := hu_lt
      by_cases huT : u ≤ t
      · have : u = t := le_antisymm huT hTu'
        dsimp only [H_ext]; simp [this]
      · have hN_eq : N₀ (u - t) ω'.2 = 0 := by
          have := hδ_prop (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]; linarith)
            (sub_nonneg.mpr hTu')
          simpa [hN₀_nonpos 0 le_rfl] using this
        dsimp only [H_ext]
        rw [ite_eq_right_of_eq_false _ _ (eq_false huT),
          ite_eq_left_of_eq_true _ _ (eq_true le_rfl), hN_eq, add_zero]
    · have hev : (fun u ↦ H_ext u ω') =ᶠ[𝓝[Ici t] t] fun u ↦ H T ω'.1 + N₀ (u - T) ω'.2 := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds htT)] with u hu
        dsimp only [H_ext]; exact ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hu))
      have hrc' : ContinuousWithinAt (fun u ↦ H T ω'.1 + N₀ (u - T) ω'.2) (Ici t) t := by
        have hsub : ContinuousWithinAt (fun u ↦ u - T) (Ici t) t :=
          (continuous_id.sub continuous_const).continuousWithinAt
        have hcomp : ContinuousWithinAt ((fun v ↦ N₀ v ω'.2) ∘ fun u ↦ u - T) (Ici t) t :=
          ContinuousWithinAt.comp (hN₀_rc ω'.2 (t - T) (by linarith)) hsub
            (fun u (hu : t ≤ u) ↦ show t - T ≤ u - T by linarith)
        exact tendsto_const_nhds.add hcomp
      exact hrc'.congr_of_eventuallyEq hev
        (by dsimp only [H_ext]; exact ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr htT)))
  have hH_ext_jump : ∀ᵐ ω' ∂P', ∀ x > 0, ∃ δ > 0, ∀ y, x - δ < y → y < x →
      H_ext x ω' - H_ext y ω' ≤ 1 := by
    have hae1 : ∀ᵐ ω' ∂P', ∀ x > 0, ∃ δ > 0, ∀ y, x - δ < y → y < x →
        H x ω'.1 - H y ω'.1 ≤ 1 :=
      (measurePreserving_fst (μ := P) (ν := P₀)).quasiMeasurePreserving.ae hH_jump
    filter_upwards [hae1] with ω' h1 x hx
    rcases le_or_gt x T with hxT | hxT
    · obtain ⟨δ, hδ, hδ_prop⟩ := h1 x hx
      refine ⟨δ, hδ, fun y hy1 hy2 ↦ ?_⟩
      dsimp only [H_ext]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hxT),
        ite_eq_left_of_eq_true _ _ (eq_true (hy2.le.trans hxT))]
      exact hδ_prop y hy1 hy2
    · obtain ⟨δ, hδ, hδ_prop⟩ := hN₀_jump ω'.2 (x - T) (by linarith)
      refine ⟨min δ (x - T), lt_min hδ (sub_pos.mpr hxT), fun y hy1 hy2 ↦ ?_⟩
      have hyT : T < y := by linarith [min_le_right δ (x - T)]
      dsimp only [H_ext]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hxT)),
        ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hyT))]
      have hy_lo : (x - T) - δ < y - T := by linarith [min_le_left δ (x - T)]
      have h_sub := hδ_prop (y - T) hy_lo (by linarith)
      omega
  have hr_ext_nonneg : ∀ t ≥ 0, ∀ ω', 0 ≤ r_ext t ω' := fun t ht ω' ↦ by
    dsimp only [r_ext]
    by_cases h : t ≤ T
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; exact hr.nonneg ht ω'.1
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; exact zero_le_one
  have hr_ext_intOn : ∀ t ≥ 0, ∀ ω', IntegrableOn (fun s ↦ r_ext s ω') (Ioc 0 t) := by
    intro t ht ω'
    by_cases htT : t ≤ T
    · exact (hr.integrableOn_Ioc ht ω'.1).congr_fun
        (fun s hs ↦ by
          dsimp only [r_ext]
          exact (ite_eq_left_of_eq_true _ _ (eq_true (hs.2.trans htT))).symm)
        measurableSet_Ioc
    · have hT_le_t : T < t := not_le.mp htT
      rw [← Ioc_union_Ioc_eq_Ioc hT hT_le_t.le, integrableOn_union]
      refine ⟨(hr.integrableOn_Ioc hT ω'.1).congr_fun
        (fun s hs ↦ by
          dsimp only [r_ext]; exact (ite_eq_left_of_eq_true _ _ (eq_true hs.2)).symm)
        measurableSet_Ioc,
        (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).congr_fun
          (fun s hs ↦ by
            dsimp only [r_ext]
            exact (ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hs.1))).symm)
          measurableSet_Ioc⟩
  let Λ := integratedIntensity r
  let Λ_ext := integratedIntensity r_ext
  have hΛ_ext_eq (t : ℝ) (ω' : Ω') :
      Λ_ext t ω' = if t ≤ T then Λ t ω'.1 else Λ T ω'.1 + (t - T) := by
    rcases le_or_gt t 0 with ht0 | ht0
    · dsimp only [Λ_ext, Λ]
      rw [integratedIntensity_eq_zero_of_nonpos _ ht0,
        ite_eq_left_of_eq_true _ _ (eq_true (ht0.trans hT)),
        integratedIntensity_eq_zero_of_nonpos _ ht0]
    · by_cases htT : t ≤ T
      · dsimp only [Λ_ext, Λ]
        rw [ite_eq_left_of_eq_true _ _ (eq_true htT), integratedIntensity_apply,
          integratedIntensity_apply]
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
          dsimp only [r_ext]; exact ite_eq_left_of_eq_true _ _ (eq_true (hs.2.trans htT))
      · have hT_le_t : T < t := not_le.mp htT
        dsimp only [Λ_ext, Λ]
        rw [ite_eq_right_of_eq_false _ _ (eq_false htT), integratedIntensity_apply,
          integratedIntensity_apply]
        rw [← Ioc_union_Ioc_eq_Ioc hT hT_le_t.le,
          setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            ((hr.integrableOn_Ioc hT ω'.1).congr_fun
              (fun s hs ↦ by
                dsimp only [r_ext]; exact (ite_eq_left_of_eq_true _ _ (eq_true hs.2)).symm)
              measurableSet_Ioc)
            ((integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).congr_fun
              (fun s hs ↦ by
                dsimp only [r_ext]
                exact (ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hs.1))).symm)
              measurableSet_Ioc)]
        have h1 : ∫ s in Ioc 0 T, r_ext s ω' = ∫ s in Ioc 0 T, r s ω'.1 :=
          setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
            dsimp only [r_ext]; exact ite_eq_left_of_eq_true _ _ (eq_true hs.2)
        have h2 : ∫ s in Ioc T t, r_ext s ω' = t - T := by
          have hcongr : ∫ s in Ioc T t, r_ext s ω' = ∫ _ in Ioc T t, (1 : ℝ) :=
            setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
              dsimp only [r_ext]; exact ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hs.1))
          rw [hcongr]
          simp [hT_le_t.le]
        rw [h1, h2]
  have hΛ_ext_adap_raw : Adapted 𝒢₀ Λ_ext := by
    intro t
    by_cases ht : t ≤ T
    · have h_eq : Λ_ext t = fun ω' ↦ Λ t ω'.1 := by
        ext ω'; rw [hΛ_ext_eq t ω', ite_eq_left_of_eq_true _ _ (eq_true ht)]
      rw [h_eq]
      change @Measurable Ω' ℝ (if t ≤ T then (ℱ t).comap Prod.fst else _) _ _
      rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
      exact (hr.adapted_integratedIntensity t).comp
        (@Measurable.of_comap_le Ω' Ω _ _ Prod.fst le_rfl)
    · have h_eq : Λ_ext t = fun ω' ↦ Λ T ω'.1 + (t - T) := by
        ext ω'; rw [hΛ_ext_eq t ω', ite_eq_right_of_eq_false _ _ (eq_false ht)]
      rw [h_eq]
      change @Measurable Ω' ℝ
        (if t ≤ T then _ else (ℱ T).comap Prod.fst ⊔ (ℱ₀ (t - T)).comap Prod.snd) _ _
      rw [ite_eq_right_of_eq_false _ _ (eq_false ht)]
      have hm1 : @Measurable Ω' ℝ ((ℱ T).comap Prod.fst ⊔ (ℱ₀ (t - T)).comap Prod.snd) _
          (fun ω' ↦ Λ T ω'.1) :=
        ((hr.adapted_integratedIntensity T).comp
          (@Measurable.of_comap_le Ω' Ω _ _ Prod.fst le_rfl)).mono le_sup_left le_rfl
      exact hm1.add measurable_const
  have hΛ_ext_adap : Adapted 𝒢 Λ_ext := fun t ↦ (hΛ_ext_adap_raw t).mono (𝒢₀.le_rightCont t) le_rfl
  have hΛ_ext_int (t : ℝ) : Integrable (Λ_ext t) P' := by
    by_cases ht : t ≤ T
    · rw [show Λ_ext t = fun ω' ↦ Λ t ω'.1 by
        ext ω'; rw [hΛ_ext_eq t ω', ite_eq_left_of_eq_true _ _ (eq_true ht)]]
      exact ((measurePreserving_fst (μ := P) (ν := P₀)).map_eq ▸
        hr.integrable_integratedIntensity t).comp_measurable measurable_fst
    · rw [show Λ_ext t = fun ω' ↦ Λ T ω'.1 + (t - T) by
        ext ω'; rw [hΛ_ext_eq t ω', ite_eq_right_of_eq_false _ _ (eq_false ht)]]
      exact (((measurePreserving_fst (μ := P) (ν := P₀)).map_eq ▸
        hr.integrable_integratedIntensity T).comp_measurable measurable_fst).add
        (integrable_const _)
  have hH_ext_int (t : ℝ) : Integrable (fun ω' ↦ (H_ext t ω' : ℝ)) P' := by
    have hH_int (s : ℝ) : Integrable (fun ω ↦ (H s ω : ℝ)) P := by
      rw [show (fun ω ↦ (H s ω : ℝ)) = fun ω ↦ ((H s ω : ℝ) - Λ s ω) + Λ s ω by
        ext ω; ring]
      exact (hr.martingale_compensatedCount.integrable s).add (hr.integrable_integratedIntensity s)
    by_cases ht : t ≤ T
    · rw [show (fun ω' ↦ (H_ext t ω' : ℝ)) = fun ω' ↦ (H t ω'.1 : ℝ) by
        ext ω'; dsimp only [H_ext]; rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]]
      exact ((measurePreserving_fst (μ := P) (ν := P₀)).map_eq ▸
        hH_int t).comp_measurable measurable_fst
    · rw [show (fun ω' ↦ (H_ext t ω' : ℝ)) = fun ω' ↦ (H T ω'.1 : ℝ) + (N₀ (t - T) ω'.2 : ℝ) by
        ext ω'; dsimp only [H_ext]; rw [ite_eq_right_of_eq_false _ _ (eq_false ht)]; push_cast; rfl]
      have hN₀_int : Integrable (fun ω₀ ↦ (N₀ (t - T) ω₀ : ℝ)) P₀ := by
        have : (fun ω₀ ↦ (N₀ (t - T) ω₀ : ℝ)) =
            fun ω₀ ↦ ((N₀ (t - T) ω₀ : ℝ) - ∫ s in Ioc 0 (t - T), (1 : ℝ)) +
              ∫ s in Ioc 0 (t - T), (1 : ℝ) := by ext ω₀; ring
        rw [this]
        exact (hN₀_intensity.martingale_compensatedCount.integrable (t - T)).add
          (integrable_const _)
      exact (((measurePreserving_fst (μ := P) (ν := P₀)).map_eq ▸
        hH_int T).comp_measurable measurable_fst).add
        (((measurePreserving_snd (μ := P) (ν := P₀)).map_eq ▸
          hN₀_int).comp_measurable measurable_snd)
  have hM_ext_raw : Martingale (compensatedCount (fun t ω' ↦ (H_ext t ω' : ℝ)) r_ext) 𝒢₀ P' := by
    have h_sad : StronglyAdapted 𝒢₀ (compensatedCount (fun t ω' ↦ (H_ext t ω' : ℝ)) r_ext) :=
      fun t ↦ ((measurable_from_top.comp (hH_ext_adap_raw t)).sub
        (hΛ_ext_adap_raw t)).stronglyMeasurable
    have h_int (t : ℝ) : Integrable (compensatedCount (fun s ω' ↦ (H_ext s ω' : ℝ)) r_ext t) P' :=
      (hH_ext_int t).sub (hΛ_ext_int t)
    have h_cond_left : ∀ ⦃s t : ℝ⦄, s ≤ t → t ≤ T →
        P'[compensatedCount (fun u ω' ↦ (H_ext u ω' : ℝ)) r_ext t -
          compensatedCount (fun u ω' ↦ (H_ext u ω' : ℝ)) r_ext s | 𝒢₀ s] =ᵐ[P'] 0 := by
      intro s t hst htT
      have hsT : s ≤ T := hst.trans htT
      have h_eq : (compensatedCount (fun u ω' ↦ (H_ext u ω' : ℝ)) r_ext t -
          compensatedCount (fun u ω' ↦ (H_ext u ω' : ℝ)) r_ext s) =
          fun ω' ↦ ((H t ω'.1 : ℝ) - Λ t ω'.1) - ((H s ω'.1 : ℝ) - Λ s ω'.1) := by
        ext ω'
        simp only [Pi.sub_apply, compensatedCount_apply]
        change ((H_ext t ω' : ℝ) - Λ_ext t ω') - ((H_ext s ω' : ℝ) - Λ_ext s ω') =
          ((H t ω'.1 : ℝ) - Λ t ω'.1) - ((H s ω'.1 : ℝ) - Λ s ω'.1)
        dsimp only [H_ext]
        rw [ite_eq_left_of_eq_true _ _ (eq_true htT), ite_eq_left_of_eq_true _ _ (eq_true hsT),
          hΛ_ext_eq t ω', ite_eq_left_of_eq_true _ _ (eq_true htT),
          hΛ_ext_eq s ω', ite_eq_left_of_eq_true _ _ (eq_true hsT)]
      let M := compensatedCount (fun u ω ↦ (H u ω : ℝ)) r
      have h_zero_P : P[fun ω ↦ M t ω - M s ω | ℱ s] =ᵐ[P] 0 := by
        have hM := hr.martingale_compensatedCount
        have hself :=
          condExp_of_stronglyMeasurable (ℱ.le s) (hM.stronglyAdapted s) (hM.integrable s)
        filter_upwards [condExp_sub (hM.integrable t) (hM.integrable s) (ℱ s),
          hM.condExp_ae_eq hst] with ω hsub hce
        change P[M t - M s | ℱ s] ω = 0
        rw [hsub, Pi.sub_apply, hce, hself, sub_self]
      have h_int_P : Integrable (fun ω ↦ M t ω - M s ω) P :=
        (hr.martingale_compensatedCount.integrable t).sub
          (hr.martingale_compensatedCount.integrable s)
      rw [h_eq]
      change P'[fun ω' ↦ M t ω'.1 - M s ω'.1 |
        if s ≤ T then (ℱ s).comap Prod.fst else _] =ᵐ[P'] 0
      rw [ite_eq_left_of_eq_true _ _ (eq_true hsT)]
      exact condExp_prod_fst_zero_of_condExp_zero (ℱ.le s) h_int_P h_zero_P
    have h_cond_right : ∀ ⦃s t : ℝ⦄, T ≤ s → s ≤ t →
        P'[compensatedCount (fun u ω' ↦ (H_ext u ω' : ℝ)) r_ext t -
          compensatedCount (fun u ω' ↦ (H_ext u ω' : ℝ)) r_ext s | 𝒢₀ s] =ᵐ[P'] 0 := by
      intro s t hTs hst
      have hTt : T ≤ t := hTs.trans hst
      have h_eq : (compensatedCount (fun u ω' ↦ (H_ext u ω' : ℝ)) r_ext t -
          compensatedCount (fun u ω' ↦ (H_ext u ω' : ℝ)) r_ext s) =
          fun ω' ↦ ((N₀ (t - T) ω'.2 : ℝ) - (t - T)) - ((N₀ (s - T) ω'.2 : ℝ) - (s - T)) := by
        ext ω'
        by_cases hs_eq : s = T <;> by_cases ht_eq : t = T
        · subst hs_eq ht_eq; simp
        · have ht_gt : T < t := lt_of_le_of_ne hTt (Ne.symm ht_eq)
          subst s
          simp only [Pi.sub_apply, compensatedCount_apply]
          change ((H_ext t ω' : ℝ) - Λ_ext t ω') - ((H_ext T ω' : ℝ) - Λ_ext T ω') =
            ((N₀ (t - T) ω'.2 : ℝ) - (t - T)) - ((N₀ (T - T) ω'.2 : ℝ) - (T - T))
          dsimp only [H_ext]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr ht_gt)),
            ite_eq_left_of_eq_true _ _ (eq_true le_rfl),
            hΛ_ext_eq t ω', ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr ht_gt)),
            hΛ_ext_eq T ω', ite_eq_left_of_eq_true _ _ (eq_true le_rfl),
            sub_self, hN₀_nonpos 0 le_rfl, Nat.cast_add, Nat.cast_zero, sub_zero, sub_zero]
          ring
        · exfalso; exact hs_eq (le_antisymm (hst.trans (le_of_eq ht_eq)) hTs)
        · have hs_gt : T < s := lt_of_le_of_ne hTs (Ne.symm hs_eq)
          have ht_gt : T < t := lt_of_lt_of_le hs_gt hst
          simp only [Pi.sub_apply, compensatedCount_apply]
          change ((H_ext t ω' : ℝ) - Λ_ext t ω') - ((H_ext s ω' : ℝ) - Λ_ext s ω') =
            ((N₀ (t - T) ω'.2 : ℝ) - (t - T)) - ((N₀ (s - T) ω'.2 : ℝ) - (s - T))
          dsimp only [H_ext]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr ht_gt)),
            ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hs_gt)),
            hΛ_ext_eq t ω', ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr ht_gt)),
            hΛ_ext_eq s ω', ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hs_gt))]
          push_cast; ring
      let M₀ := compensatedCount (fun u ω₀ ↦ (N₀ u ω₀ : ℝ)) (fun _ _ ↦ 1)
      have hM₀_eq : (fun ω₀ ↦ ((N₀ (t - T) ω₀ : ℝ) - (t - T)) -
          ((N₀ (s - T) ω₀ : ℝ) - (s - T))) = fun ω₀ ↦ M₀ (t - T) ω₀ - M₀ (s - T) ω₀ := by
        ext ω₀
        simp [M₀, compensatedCount_apply, integratedIntensity_apply,
          sub_nonneg.mpr hTs, sub_nonneg.mpr hTt]
      have hM₀_eq' : (fun ω' : Ω' ↦ ((N₀ (t - T) ω'.2 : ℝ) - (t - T)) -
          ((N₀ (s - T) ω'.2 : ℝ) - (s - T))) = fun ω' ↦ M₀ (t - T) ω'.2 - M₀ (s - T) ω'.2 :=
        funext fun ω' ↦ congrFun hM₀_eq ω'.2
      have h_zero_P₀ : P₀[fun ω₀ ↦ M₀ (t - T) ω₀ - M₀ (s - T) ω₀ | ℱ₀ (s - T)] =ᵐ[P₀] 0 := by
        have hM₀ := hN₀_intensity.martingale_compensatedCount
        have hself := condExp_of_stronglyMeasurable (ℱ₀.le (s - T))
          (hM₀.stronglyAdapted (s - T)) (hM₀.integrable (s - T))
        filter_upwards [condExp_sub (hM₀.integrable (t - T)) (hM₀.integrable (s - T))
          (ℱ₀ (s - T)), hM₀.condExp_ae_eq (by linarith : s - T ≤ t - T)] with ω₀ hsub hce
        change P₀[M₀ (t - T) - M₀ (s - T) | ℱ₀ (s - T)] ω₀ = 0
        rw [hsub, Pi.sub_apply, hce, hself, sub_self]
      have h_int_P₀ : Integrable (fun ω₀ ↦ M₀ (t - T) ω₀ - M₀ (s - T) ω₀) P₀ :=
        (hN₀_intensity.martingale_compensatedCount.integrable (t - T)).sub
          (hN₀_intensity.martingale_compensatedCount.integrable (s - T))
      rw [h_eq, hM₀_eq']
      by_cases hs_eq : s = T
      · subst s
        change P'[fun ω' ↦ (M₀ (t - T) ω'.2 - M₀ (T - T) ω'.2) |
          if T ≤ T then (ℱ T).comap Prod.fst else _] =ᵐ[P'] 0
        rw [ite_eq_left_of_eq_true _ _ (eq_true le_rfl)]
        have hle_sup : (ℱ T).comap Prod.fst ≤ (ℱ T).comap Prod.fst ⊔ (ℱ₀ 0).comap Prod.snd :=
          le_sup_left
        have hsup_le : (ℱ T).comap Prod.fst ⊔ (ℱ₀ 0).comap Prod.snd ≤ m' :=
          sup_le ((MeasurableSpace.comap_mono (ℱ.le T)).trans measurable_fst.comap_le)
            ((MeasurableSpace.comap_mono (ℱ₀.le 0)).trans measurable_snd.comap_le)
        have h_zero_P₀' : P₀[fun ω₀ ↦ M₀ (t - T) ω₀ - M₀ (T - T) ω₀ | ℱ₀ 0] =ᵐ[P₀] 0 := by
          simpa only [sub_self] using h_zero_P₀
        have h_sup_zero := setIntegral_prod_snd_zero_of_condExp_zero
          (m := m) (m₀ := MeasurableSpace.pi) (P := P) (P₀ := P₀)
          (ℱ.le T) (ℱ₀.le 0) h_int_P₀ h_zero_P₀'
        exact (condExp_condExp_of_le hle_sup hsup_le).symm.trans
          ((condExp_congr_ae h_sup_zero).trans (EventuallyEq.of_eq condExp_zero))
      · have hs_gt : T < s := lt_of_le_of_ne hTs (Ne.symm hs_eq)
        change P'[fun ω' ↦ M₀ (t - T) ω'.2 - M₀ (s - T) ω'.2 |
          if s ≤ T then _ else (ℱ T).comap Prod.fst ⊔ (ℱ₀ (s - T)).comap Prod.snd] =ᵐ[P'] 0
        rw [ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hs_gt))]
        exact setIntegral_prod_snd_zero_of_condExp_zero
          (m := m) (m₀ := MeasurableSpace.pi) (P := P) (P₀ := P₀)
          (ℱ.le T) (ℱ₀.le (s - T)) h_int_P₀ h_zero_P₀
    refine ⟨h_sad, fun s t hst ↦ ?_⟩
    have hself := condExp_of_stronglyMeasurable (𝒢₀.le s) (h_sad s) (h_int s)
    have h_diff_zero : P'[compensatedCount (fun u ω' ↦ (H_ext u ω' : ℝ)) r_ext t -
        compensatedCount (fun u ω' ↦ (H_ext u ω' : ℝ)) r_ext s | 𝒢₀ s] =ᵐ[P'] 0 := by
      rcases le_or_gt t T with htT | htT
      · exact h_cond_left hst htT
      · rcases le_or_gt T s with hTs | hTs
        · exact h_cond_right hTs hst
        · have h_split : compensatedCount (fun u ω' ↦ (H_ext u ω' : ℝ)) r_ext t -
              compensatedCount (fun u ω' ↦ (H_ext u ω' : ℝ)) r_ext s =
              (compensatedCount (fun u ω' ↦ (H_ext u ω' : ℝ)) r_ext t -
                compensatedCount (fun u ω' ↦ (H_ext u ω' : ℝ)) r_ext T) +
              (compensatedCount (fun u ω' ↦ (H_ext u ω' : ℝ)) r_ext T -
                compensatedCount (fun u ω' ↦ (H_ext u ω' : ℝ)) r_ext s) := by ring
          rw [h_split]
          have ha := condExp_add ((h_int t).sub (h_int T)) ((h_int T).sub (h_int s)) (𝒢₀ s)
          have h1 : P'[compensatedCount (fun u ω' ↦ (H_ext u ω' : ℝ)) r_ext t -
              compensatedCount (fun u ω' ↦ (H_ext u ω' : ℝ)) r_ext T | 𝒢₀ s] =ᵐ[P'] 0 :=
            (condExp_condExp_of_le (𝒢₀.mono hTs.le) (𝒢₀.le T)).symm.trans
              ((condExp_congr_ae (h_cond_right le_rfl htT.le)).trans
                (EventuallyEq.of_eq condExp_zero))
          have h2 := h_cond_left hTs.le le_rfl
          filter_upwards [ha, h1, h2] with ω' h_a h_1 h_2
          change P'[((compensatedCount (fun s ω' ↦ (H_ext s ω' : ℝ)) r_ext t -
                compensatedCount (fun s ω' ↦ (H_ext s ω' : ℝ)) r_ext T) +
              (compensatedCount (fun s ω' ↦ (H_ext s ω' : ℝ)) r_ext T -
                compensatedCount (fun s ω' ↦ (H_ext s ω' : ℝ)) r_ext s)) | 𝒢₀ s] ω' = 0
          rw [h_a, Pi.add_apply, h_1, h_2, Pi.zero_apply, add_zero]
    filter_upwards [condExp_sub (h_int t) (h_int s) (𝒢₀ s), h_diff_zero] with ω' hsub hz
    rw [Pi.zero_apply] at hz
    have hsub' : P'[compensatedCount (fun u ω' ↦ (H_ext u ω' : ℝ)) r_ext t -
        compensatedCount (fun u ω' ↦ (H_ext u ω' : ℝ)) r_ext s | 𝒢₀ s] ω' =
        P'[compensatedCount (fun u ω' ↦ (H_ext u ω' : ℝ)) r_ext t | 𝒢₀ s] ω' -
          P'[compensatedCount (fun u ω' ↦ (H_ext u ω' : ℝ)) r_ext s | 𝒢₀ s] ω' :=
      hsub
    have : P'[compensatedCount (fun u ω' ↦ (H_ext u ω' : ℝ)) r_ext t | 𝒢₀ s] ω' =
        P'[compensatedCount (fun u ω' ↦ (H_ext u ω' : ℝ)) r_ext s | 𝒢₀ s] ω' := by
      linarith [hsub', hz]
    rw [this, hself]
  have hM_ext : Martingale (compensatedCount (fun t ω' ↦ (H_ext t ω' : ℝ)) r_ext) 𝒢 P' := by
    have hΛ_ext0 : ∀ ω', Λ_ext 0 ω' = 0 := fun ω' ↦ integratedIntensity_zero r_ext ω'
    have hΛ_ext_mono : ∀ ω', MonotoneOn (fun t ↦ Λ_ext t ω') (Ici 0) :=
      monotoneOn_integratedIntensity hr_ext_nonneg hr_ext_intOn
    have hΛ_ext_cont : ∀ ω', ContinuousOn (fun t ↦ Λ_ext t ω') (Ici 0) :=
      continuousOn_integratedIntensity hr_ext_intOn
    have hΛ_ext_nonpos : ∀ r₀ ≤ 0, ∀ ω', Λ_ext r₀ ω' = 0 := fun r₀ hr₀ ω' ↦ by
      dsimp only [Λ_ext]; exact integratedIntensity_eq_zero_of_nonpos _ hr₀ ω'
    exact martingale_rightCont_of_rightContinuous hH_ext_mono hH_ext_rc hΛ_ext0 hΛ_ext_mono
      hΛ_ext_cont hΛ_ext_int hH_ext_nonpos hΛ_ext_nonpos hM_ext_raw
  have hr_ext : IsStochasticIntensity 𝒢 P' (fun t ω' ↦ (H_ext t ω' : ℝ)) r_ext :=
    ⟨hr_ext_nonneg, hr_ext_intOn, hΛ_ext_adap, hΛ_ext_int, hM_ext⟩
  have hΛ_ext_top : ∀ᵐ ω' ∂P', Tendsto (fun t : ℝ ↦ Λ_ext t ω') atTop atTop := by
    refine ae_of_all _ fun ω' ↦ ?_
    refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨max (T + 1) (B - Λ T ω'.1 + T), fun t ht ↦ ?_⟩
    have ht_gt : T < t := by linarith [le_max_left (T + 1) (B - Λ T ω'.1 + T)]
    rw [hΛ_ext_eq t ω', ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr ht_gt))]
    linarith [le_max_right (T + 1) (B - Λ T ω'.1 + T)]
  obtain ⟨hind_law, hunit⟩ := random_time_change_of_isStochasticIntensity h𝒢_rc hH_ext_adap
    hH_ext_nonpos hH_ext_mono hH_ext_rc hH_ext_jump hr_ext hΛ_ext_top
  refine ⟨Ω', m', P', inferInstance, Prod.fst,
    timeChangeFiltration 𝒢 h𝒢_rc Λ_ext hr_ext.adapted_integratedIntensity
      (continuousOn_integratedIntensity hr_ext.2.1),
    timeChangeCount H_ext Λ_ext, measurePreserving_fst, hunit, hind_law, ?_⟩
  refine ae_of_all _ fun ω' u hu0 hu_lt ↦ ?_
  have hΛ_cont : ContinuousOn (fun t ↦ Λ t ω'.1) (Ici 0) :=
    continuousOn_integratedIntensity hr.2.1 ω'.1
  have hT_pos : 0 < T := by
    by_contra hT0; push Not at hT0
    have hT_eq : T = 0 := le_antisymm hT0 hT
    rw [hT_eq, integratedIntensity_zero] at hu_lt
    linarith
  have hs_ex : ∃ s : ℝ≥0, (s : ℝ) < T ∧ (u : ℝ) < Λ (s : ℝ) ω'.1 := by
    have hc : ContinuousWithinAt (fun t ↦ Λ t ω'.1) (Ici 0) T := hΛ_cont T hT
    have hev : ∀ᶠ x in 𝓝[Ici 0] T, u < Λ x ω'.1 := hc.eventually (Ioi_mem_nhds hu_lt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ_prop⟩ := hev
    let s : ℝ := max 0 (T - min (δ / 2) (T / 2))
    have hs_nn : 0 ≤ s := le_max_left _ _
    have hs_lt_T : s < T := max_lt hT_pos (sub_lt_self T (lt_min (half_pos hδ) (half_pos hT_pos)))
    have hdist : dist s T < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt_T)]
      linarith [le_max_right (0 : ℝ) (T - min (δ / 2) (T / 2)), min_le_left (δ / 2) (T / 2)]
    exact ⟨⟨s, hs_nn⟩, hs_lt_T, hδ_prop hdist hs_nn⟩
  obtain ⟨s, hs_lt_T, hs_gt⟩ := hs_ex
  have hτ_lt : timeChangeTau Λ u.toNNReal ω'.1 ≤ s := by
    refine timeChangeTau_le_of_lt ?_
    simpa [Real.coe_toNNReal _ hu0] using hs_gt
  have hτ_ext_lt : timeChangeTau Λ_ext u.toNNReal ω' ≤ s := by
    refine timeChangeTau_le_of_lt ?_
    rw [hΛ_ext_eq (s : ℝ) ω', ite_eq_left_of_eq_true _ _ (eq_true hs_lt_T.le)]
    simpa [Real.coe_toNNReal _ hu0] using hs_gt
  have hτ_eq : timeChangeTau Λ_ext u.toNNReal ω' = timeChangeTau Λ u.toNNReal ω'.1 := by
    refine le_antisymm ?_ ?_
    · refine le_iInf fun t ↦ le_iInf fun ht ↦ ?_
      by_cases htT : (t : ℝ) ≤ T
      · refine timeChangeTau_le_of_lt ?_
        rwa [hΛ_ext_eq (t : ℝ) ω', ite_eq_left_of_eq_true _ _ (eq_true htT)]
      · exact hτ_ext_lt.trans (by exact_mod_cast hs_lt_T.le.trans (not_le.mp htT).le)
    · refine le_iInf fun t ↦ le_iInf fun ht ↦ ?_
      by_cases htT : (t : ℝ) ≤ T
      · refine timeChangeTau_le_of_lt ?_
        rwa [hΛ_ext_eq (t : ℝ) ω', ite_eq_left_of_eq_true _ _ (eq_true htT)] at ht
      · exact hτ_lt.trans (by exact_mod_cast hs_lt_T.le.trans (not_le.mp htT).le)
  have hτ_fin : timeChangeTau Λ u.toNNReal ω'.1 ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hτ_lt
  have hτ_le_T : ((timeChangeTau Λ u.toNNReal ω'.1).untopA : ℝ) ≤ T := by
    have h1 : (timeChangeTau Λ u.toNNReal ω'.1).untopA ≤ s := by
      rw [← WithTop.coe_le_coe, coe_untopA_eq hτ_fin]; exact hτ_lt
    exact (by exact_mod_cast h1 : ((timeChangeTau Λ u.toNNReal ω'.1).untopA : ℝ) ≤ s).trans
      hs_lt_T.le
  rw [timeChangeCount_pos_eq H_ext Λ_ext hu0 (hτ_eq ▸ hτ_fin), hτ_eq]
  dsimp only [H_ext]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hτ_le_T)]

end FiniteHorizonTimeChange

end Papers.arxiv_2511_13554
