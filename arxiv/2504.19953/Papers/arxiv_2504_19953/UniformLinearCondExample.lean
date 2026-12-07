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

public import Papers.arxiv_2504_19953.Examples

import Mathlib.Probability.ConditionalExpectation

/-!
# Example 4.1: Exact Linear-Conditional Lower Bound and Spread for Uniform Risks

Formalization of the sharp lower bound `linearCondLowerBound (fun _ : Fin 3 ↦ unitUniformMeasure)
j p = 1 / 2` and wired dependence-uncertainty spread `depUncertaintySpread_uniform_three_wired =
1 / 2` for all `p ∈ (0, 1)` in Example 4.1 (`\label{unif example}`) of Chen, Furman, and Lin,
*Static marginal expected shortfall: Systemic risk measurement under dependence uncertainty*
(`arXiv:2504.19953v2`), strictly under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2504.19953».linearCondLowerBound_uniform_three`:
  proves `linearCondLowerBound (fun _ : Fin 3 ↦ unitUniformMeasure) j p = 1 / 2` for all
  `j : Fin 3` and `p ∈ Set.Ioo (0 : ℝ) 1` via an $N$-bin cyclically symmetrized smoothing of
  `uniformMixingCopula`.
* `Papers.«arxiv-2504.19953».depUncertaintySpread_uniform_three_wired`:
  wires `unconstrainedContLowerBound`, `unconstrainedContUpperBound`, `linearCondLowerBound`, and
  `linearCondUpperBound` directly into `depUncertaintySpread = 1 / 2`.

## Source correspondence

* Section 4 (`\label{linear condition}`, Example `\label{unif example}`) of
  `MES_under_dependence_uncertainty_v4.tex` (`arXiv:2504.19953v2`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_19953

/-! ### 1. Cyclically Symmetrized N-Bin Uniform Mixing Approximation -/

section UniformMixingApproximation

private def uniformFin3 : Measure (Fin 3) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Fin 3))

private lemma isProbabilityMeasure_uniformFin3 : IsProbabilityMeasure uniformFin3 := by
  refine ⟨?_⟩
  rw [uniformFin3, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
  exact ENNReal.div_self (by norm_num) (by norm_num)

private lemma uniformFin3_map_add_one :
    uniformFin3.map (fun τ : Fin 3 ↦ τ + 1) = uniformFin3 := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_of_finite _) hs, uniformFin3, Measure.uniformOfFinset_apply,
    Measure.uniformOfFinset_apply]
  congr 1
  congr 1
  refine Finset.card_bij (fun τ _ ↦ τ + 1) (fun τ hτ ↦ ?_) (fun a _ b _ hab ↦ ?_) (fun y hy ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage] at hτ ⊢
    exact hτ
  · exact add_right_cancel hab
  · refine ⟨y - 1, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage] at hy ⊢
    simpa using hy

private def binCoord (N : ℕ) (m : Fin 3) (u : ℝ) : ℕ :=
  min (N - 1) (Nat.floor ((N : ℝ) * uniformMixingCopula m u))

private lemma measurable_binCoord (N : ℕ) (m : Fin 3) : Measurable (binCoord N m) := by
  have hfl : Monotone (Nat.floor : ℝ → ℕ) := fun _ _ h ↦ Nat.floor_mono h
  have hm : Measurable (fun u : ℝ ↦ Nat.floor ((N : ℝ) * uniformMixingCopula m u)) :=
    hfl.measurable.comp (measurable_const.mul (uniformMixingCopula_measurable m))
  exact measurable_const.min hm

private lemma binCoord_lt {N : ℕ} (hN : 0 < N) (m : Fin 3) (u : ℝ) : binCoord N m u < N :=
  lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN zero_lt_one)

private lemma binCoord_le_mul {N : ℕ} (hN : 0 < N) (m : Fin 3) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (binCoord N m u : ℝ) / (N : ℝ) ≤ uniformMixingCopula m u := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hy_nonneg : 0 ≤ uniformMixingCopula m u := by
    fin_cases m
    · change 0 ≤ u; exact hu.1.le
    · change 0 ≤ if u ≤ 1 / 2 then -2 * u + 1 else -2 * u + 2
      split_ifs <;> linarith [hu.1, hu.2]
    · change 0 ≤ if u ≤ 1 / 2 then u + 1 / 2 else u - 1 / 2
      split_ifs <;> linarith [hu.1, hu.2]
  have hle1 : (binCoord N m u : ℝ) ≤ (Nat.floor ((N : ℝ) * uniformMixingCopula m u) : ℝ) :=
    Nat.cast_le.mpr (min_le_right _ _)
  have hle2 : (Nat.floor ((N : ℝ) * uniformMixingCopula m u) : ℝ) ≤
      (N : ℝ) * uniformMixingCopula m u :=
    Nat.floor_le (mul_nonneg hNpos.le hy_nonneg)
  exact (div_le_iff₀ hNpos).mpr (by linarith)

private lemma unitUniformMeasure_binCoord_eq {N : ℕ} (hN : 0 < N) (m : Fin 3)
    {k : ℕ} (hk : k < N) :
    unitUniformMeasure {u : ℝ | binCoord N m u = k} = (N : ℝ≥0∞)⁻¹ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hset : {u : ℝ | binCoord N m u = k} =
      uniformMixingCopula m ⁻¹' {y : ℝ | min (N - 1) (Nat.floor ((N : ℝ) * y)) = k} := rfl
  have hfl : Monotone (Nat.floor : ℝ → ℕ) := fun _ _ h ↦ Nat.floor_mono h
  have hm_pre : MeasurableSet {y : ℝ | min (N - 1) (Nat.floor ((N : ℝ) * y)) = k} :=
    (measurableSet_singleton k).preimage
      (measurable_const.min (hfl.measurable.comp (measurable_const.mul measurable_id)))
  rw [hset, ← Measure.map_apply (uniformMixingCopula_measurable m) hm_pre,
    uniformMixingCopula_map_eq m]
  have hae : ({y : ℝ | min (N - 1) (Nat.floor ((N : ℝ) * y)) = k} : Set ℝ) =ᵐ[unitUniformMeasure]
      Set.Ico ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ)) := by
    filter_upwards [ae_mem_Ioo_unitUniformMeasure] with y hy
    simp only [Set.mem_Ico]
    have hlt_N : Nat.floor ((N : ℝ) * y) < N :=
      Nat.floor_lt (mul_nonneg hNpos.le hy.1.le) |>.mpr (by nlinarith [hy.2])
    have hle_sub : Nat.floor ((N : ℝ) * y) ≤ N - 1 := Nat.le_pred_of_lt hlt_N
    rw [min_eq_right hle_sub, Nat.floor_eq_iff (mul_nonneg hNpos.le hy.1.le)]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(div_le_iff₀ hNpos).mpr (by linarith), (lt_div_iff₀ hNpos).mpr (by linarith)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith [(div_le_iff₀ hNpos).mp h1], by linarith [(lt_div_iff₀ hNpos).mp h2]⟩
  rw [measure_congr hae, unitUniformMeasure_def, Measure.restrict_apply measurableSet_Ico]
  have hsub : Set.Ico ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ)) ∩ Set.Icc (0 : ℝ) 1 =
      Set.Ico ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ)) := by
    refine Set.inter_eq_left.mpr fun y hy ↦ ⟨?_, ?_⟩
    · exact le_trans (div_nonneg (Nat.cast_nonneg k) hNpos.le) hy.1
    · have hk1 : ((k : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
      exact hy.2.le.trans ((div_le_one hNpos).mpr hk1)
  rw [hsub, Real.volume_Ico, show (((k : ℝ) + 1) / (N : ℝ) - (k : ℝ) / (N : ℝ)) = (N : ℝ)⁻¹ by
      field_simp [hNpos.ne']; ring,
    ENNReal.ofReal_inv_of_pos hNpos, ENNReal.ofReal_natCast]

private def approxX (N : ℕ) (i : Fin 3) (ω : (ℝ × Fin 3) × (Fin 3 → ℝ)) : ℝ :=
  ((binCoord N (i + ω.1.2) ω.1.1 : ℝ) + ω.2 i) / (N : ℝ)

private lemma measurable_approxX (N : ℕ) (i : Fin 3) : Measurable (approxX N i) := by
  have hbin : Measurable (fun ω : (ℝ × Fin 3) × (Fin 3 → ℝ) ↦ binCoord N (i + ω.1.2) ω.1.1) := by
    have hsplit : (fun ω : (ℝ × Fin 3) × (Fin 3 → ℝ) ↦ binCoord N (i + ω.1.2) ω.1.1) =
        fun ω ↦ Finset.sum Finset.univ fun τ : Fin 3 ↦
          if ω.1.2 = τ then binCoord N (i + τ) ω.1.1 else 0 := by
      ext ω
      simp
    rw [hsplit]
    refine Finset.measurable_sum Finset.univ fun τ _ ↦ Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_singleton τ).preimage (measurable_snd.comp measurable_fst)
    · exact (measurable_binCoord N (i + τ)).comp (measurable_fst.comp measurable_fst)
  have hbin_real : Measurable (fun ω : (ℝ × Fin 3) × (Fin 3 → ℝ) ↦
      (binCoord N (i + ω.1.2) ω.1.1 : ℝ)) := (measurable_from_top).comp hbin
  exact (hbin_real.add ((measurable_pi_apply i).comp measurable_snd)).div_const (N : ℝ)

private lemma volume_Ico_partition_sum (N : ℕ) (hN : 0 < N) (B : Set ℝ) (hB : MeasurableSet B) :
    ∑ k ∈ Finset.range N,
        volume (B ∩ Set.Ico ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ))) =
      unitUniformMeasure B := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint fun k ↦
      B ∩ Set.Ico ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ)) := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x ⟨_, ha⟩ ⟨_, hb⟩
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · have hk : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hle : ((a : ℝ) + 1) / (N : ℝ) ≤ (b : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right hk hNpos.le
      linarith [ha.2, hb.1]
    · have hk : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hle : ((b : ℝ) + 1) / (N : ℝ) ≤ (a : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right hk hNpos.le
      linarith [hb.2, ha.1]
  have hm : ∀ k ∈ Finset.range N,
      MeasurableSet (B ∩ Set.Ico ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ))) := fun k _ ↦
    hB.inter measurableSet_Ico
  rw [← measure_biUnion_finset hdisj hm]
  have hunion : (⋃ k ∈ Finset.range N,
      B ∩ Set.Ico ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ))) = B ∩ Set.Ico (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff, Set.mem_Ico]
    constructor
    · rintro ⟨k, hk, hxB, hk1, hk2⟩
      have hk1' : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
      exact ⟨hxB, le_trans (div_nonneg (Nat.cast_nonneg k) hNpos.le) hk1,
        lt_of_lt_of_le hk2 ((div_le_one hNpos).mpr hk1')⟩
    · rintro ⟨hxB, hx0, hx1⟩
      refine ⟨Nat.floor ((N : ℝ) * x), Nat.floor_lt (mul_nonneg hNpos.le hx0) |>.mpr
          (by nlinarith), hxB, ?_, ?_⟩
      · exact (div_le_iff₀ hNpos).mpr (by linarith [Nat.floor_le (mul_nonneg hNpos.le hx0)])
      · exact (lt_div_iff₀ hNpos).mpr (by linarith [Nat.lt_floor_add_one ((N : ℝ) * x)])
  rw [hunion, unitUniformMeasure_def, Measure.restrict_congr_set Ico_ae_eq_Icc.symm,
    Measure.restrict_apply hB]

private lemma map_approxX_eq {N : ℕ} (hN : 0 < N) (i : Fin 3) :
    let P : Measure ((ℝ × Fin 3) × (Fin 3 → ℝ)) :=
      (unitUniformMeasure.prod uniformFin3).prod (Measure.pi fun _ : Fin 3 ↦ unitUniformMeasure)
    P.map (approxX N i) = unitUniformMeasure := by
  intro P
  have _ : IsProbabilityMeasure uniformFin3 := isProbabilityMeasure_uniformFin3
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.map_apply (measurable_approxX N i) hB]
  let U : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 ↦ unitUniformMeasure
  have hpre_m : MeasurableSet (approxX N i ⁻¹' B) := hB.preimage (measurable_approxX N i)
  rw [Measure.prod_apply hpre_m]
  let T : ℕ → ℝ → ℝ := fun k t ↦ ((k : ℝ) + t) / (N : ℝ)
  have hT_m : ∀ k : ℕ, Measurable (T k) := fun k ↦ (measurable_const.add measurable_id).div_const _
  have hinner : ∀ q : ℝ × Fin 3,
      U (Prod.mk q ⁻¹' (approxX N i ⁻¹' B)) =
        unitUniformMeasure (T (binCoord N (i + q.2) q.1) ⁻¹' B) := by
    intro q
    let k := binCoord N (i + q.2) q.1
    have hset_eq : Prod.mk q ⁻¹' (approxX N i ⁻¹' B) =
        (fun w : Fin 3 → ℝ ↦ w i) ⁻¹' (T k ⁻¹' B) := by
      ext w
      rfl
    rw [hset_eq, ← Measure.map_apply (measurable_pi_apply i) (hB.preimage (hT_m k)),
      (measurePreserving_eval (fun _ : Fin 3 ↦ unitUniformMeasure) i).map_eq]
  trans (∫⁻ q : ℝ × Fin 3, unitUniformMeasure (T (binCoord N (i + q.2) q.1) ⁻¹' B)
      ∂(unitUniformMeasure.prod uniformFin3))
  · exact lintegral_congr fun q ↦ hinner q
  have hprod : ∫⁻ q : ℝ × Fin 3, unitUniformMeasure (T (binCoord N (i + q.2) q.1) ⁻¹' B)
        ∂(unitUniformMeasure.prod uniformFin3) =
      ∫⁻ τ : Fin 3, ∫⁻ u : ℝ, unitUniformMeasure (T (binCoord N (i + τ) u) ⁻¹' B)
        ∂unitUniformMeasure ∂uniformFin3 := by
    have hm_fn : Measurable
        (fun q : ℝ × Fin 3 ↦ unitUniformMeasure (T (binCoord N (i + q.2) q.1) ⁻¹' B)) := by
      have hsplit : (fun q : ℝ × Fin 3 ↦ unitUniformMeasure (T (binCoord N (i + q.2) q.1) ⁻¹' B)) =
          fun q ↦ ∑ k ∈ Finset.range N,
            if binCoord N (i + q.2) q.1 = k then unitUniformMeasure (T k ⁻¹' B) else 0 := by
        ext q
        rw [Finset.sum_ite_eq]
        simp [Finset.mem_range.mpr (binCoord_lt hN (i + q.2) q.1)]
      rw [hsplit]
      refine Finset.measurable_sum (Finset.range N) fun k _ ↦ Measurable.ite ?_ measurable_const
        measurable_const
      have hbin_q : Measurable (fun q : ℝ × Fin 3 ↦ binCoord N (i + q.2) q.1) := by
        have hs : (fun q : ℝ × Fin 3 ↦ binCoord N (i + q.2) q.1) =
            fun q ↦ ∑ τ : Fin 3, if q.2 = τ then binCoord N (i + τ) q.1 else 0 := by
          ext q; simp
        rw [hs]
        refine Finset.measurable_sum Finset.univ fun τ _ ↦ Measurable.ite ?_ ?_ measurable_const
        · exact (measurableSet_singleton τ).preimage measurable_snd
        · exact (measurable_binCoord N (i + τ)).comp measurable_fst
      exact (measurableSet_singleton k).preimage hbin_q
    rw [lintegral_prod_symm _ hm_fn.aemeasurable]
  rw [hprod]
  have hu_eq : ∀ τ : Fin 3,
      ∫⁻ u : ℝ, unitUniformMeasure (T (binCoord N (i + τ) u) ⁻¹' B) ∂unitUniformMeasure =
        unitUniformMeasure B := by
    intro τ
    have hsplit : (fun u : ℝ ↦ unitUniformMeasure (T (binCoord N (i + τ) u) ⁻¹' B)) =
        fun u ↦ ∑ k ∈ Finset.range N,
          ({u' : ℝ | binCoord N (i + τ) u' = k}.indicator
            (fun _ ↦ unitUniformMeasure (T k ⁻¹' B)) u) := by
      ext u
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      rw [Finset.sum_ite_eq]
      simp [binCoord_lt hN (i + τ) u]
    rw [hsplit, lintegral_finsetSum]
    · have hterm : ∀ k ∈ Finset.range N,
          ∫⁻ u : ℝ, {u' : ℝ | binCoord N (i + τ) u' = k}.indicator
              (fun _ ↦ unitUniformMeasure (T k ⁻¹' B)) u ∂unitUniformMeasure =
            volume (B ∩ Set.Ico ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ))) := by
        intro k hk
        have hkm : MeasurableSet {u' : ℝ | binCoord N (i + τ) u' = k} :=
          (measurableSet_singleton k).preimage (measurable_binCoord N (i + τ))
        rw [lintegral_indicator hkm, lintegral_const, Measure.restrict_apply_univ,
          unitUniformMeasure_binCoord_eq hN (i + τ) (Finset.mem_range.mp hk)]
        rw [unitUniformMeasure_def, Measure.restrict_congr_set Ico_ae_eq_Icc.symm,
          Measure.restrict_apply (hB.preimage (hT_m k))]
        have hpre_int : T k ⁻¹' B ∩ Set.Ico (0 : ℝ) 1 =
            T k ⁻¹' (B ∩ Set.Ico ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ))) := by
          ext t
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, T]
          constructor
          · rintro ⟨htB, ht0, ht1⟩
            exact ⟨htB, (div_le_div_iff_of_pos_right hNpos).mpr (by linarith),
              (div_lt_div_iff_of_pos_right hNpos).mpr (by linarith)⟩
          · rintro ⟨htB, ht1, ht2⟩
            exact ⟨htB, by have := (div_le_div_iff_of_pos_right hNpos).mp ht1; linarith,
              by have := (div_lt_div_iff_of_pos_right hNpos).mp ht2; linarith⟩
        rw [hpre_int]
        let S : Set ℝ := B ∩ Set.Ico ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ))
        have hT_comp : T k = (fun x : ℝ ↦ (N : ℝ)⁻¹ * x) ∘ (fun x : ℝ ↦ (k : ℝ) + x) := by
          ext t; simp [T, div_eq_inv_mul]
        have hvol_T : volume (T k ⁻¹' S) = (N : ℝ≥0∞) * volume S := by
          rw [hT_comp, Set.preimage_comp, measure_preimage_add volume (k : ℝ) _,
            Real.volume_preimage_mul_left (inv_ne_zero hNpos.ne'), inv_inv,
            abs_of_pos hNpos, ENNReal.ofReal_natCast]
        rw [hvol_T, mul_comm (N : ℝ≥0∞) _, mul_assoc,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N), mul_one]
      rw [Finset.sum_congr rfl hterm, volume_Ico_partition_sum N hN B hB]
    · intro k _
      exact Measurable.indicator measurable_const
        ((measurableSet_singleton k).preimage (measurable_binCoord N (i + τ)))
  simp_rw [hu_eq, lintegral_const, measure_univ, mul_one]

private def cyclicShiftEquiv :
    (ℝ × Fin 3) × (Fin 3 → ℝ) ≃ᵐ (ℝ × Fin 3) × (Fin 3 → ℝ) :=
  MeasurableEquiv.prodCongr
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      { toEquiv := Equiv.addRight (1 : Fin 3)
        measurable_toFun := measurable_of_finite _
        measurable_invFun := measurable_of_finite _ })
    (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) (Equiv.subRight (1 : Fin 3)))

private lemma cyclicShiftEquiv_apply (ω : (ℝ × Fin 3) × (Fin 3 → ℝ)) :
    cyclicShiftEquiv ω =
      ((ω.1.1, ω.1.2 + 1), fun j : Fin 3 ↦ ω.2 (j + 1)) := by
  refine Prod.ext (Prod.ext rfl rfl) (funext fun j ↦ ?_)
  change (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ)
    (Equiv.subRight (1 : Fin 3)) ω.2) j = ω.2 (j + 1)
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  simp

private lemma measurePreserving_cyclicShiftEquiv :
    let P : Measure ((ℝ × Fin 3) × (Fin 3 → ℝ)) :=
      (unitUniformMeasure.prod uniformFin3).prod (Measure.pi fun _ : Fin 3 ↦ unitUniformMeasure)
    MeasurePreserving cyclicShiftEquiv P P := by
  have _ : IsProbabilityMeasure uniformFin3 := isProbabilityMeasure_uniformFin3
  have h1 : MeasurePreserving (fun u : ℝ ↦ u) unitUniformMeasure unitUniformMeasure :=
    MeasurePreserving.id unitUniformMeasure
  have h2 : MeasurePreserving (fun τ : Fin 3 ↦ τ + 1) uniformFin3 uniformFin3 :=
    ⟨measurable_of_finite _, uniformFin3_map_add_one⟩
  have h12 : MeasurePreserving (Prod.map (fun u : ℝ ↦ u) (fun τ : Fin 3 ↦ τ + 1))
      (unitUniformMeasure.prod uniformFin3) (unitUniformMeasure.prod uniformFin3) := h1.prod h2
  have h3 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) (Equiv.subRight (1 : Fin 3)))
      (Measure.pi fun _ : Fin 3 ↦ unitUniformMeasure)
      (Measure.pi fun _ : Fin 3 ↦ unitUniformMeasure) :=
    measurePreserving_piCongrLeft (fun _ : Fin 3 ↦ unitUniformMeasure) (Equiv.subRight (1 : Fin 3))
  exact h12.prod h3

private lemma approxX_comp_cyclicShift (N : ℕ) (i : Fin 3) :
    approxX N i ∘ cyclicShiftEquiv = approxX N (i + 1) := by
  ext ω
  simp only [Function.comp_apply, cyclicShiftEquiv_apply, approxX]
  rw [add_comm ω.1.2 1, add_assoc]

private lemma aggRisk_comp_cyclicShift (N : ℕ) :
    aggRisk (approxX N) ∘ cyclicShiftEquiv = aggRisk (approxX N) := by
  ext ω
  simp only [Function.comp_apply, aggRisk_apply]
  calc
    ∑ i : Fin 3, approxX N i (cyclicShiftEquiv ω)
        = ∑ i : Fin 3, approxX N (i + 1) ω := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact congrFun (approxX_comp_cyclicShift N i) ω
    _ = ∑ i : Fin 3, approxX N i ω :=
          Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) (fun i : Fin 3 ↦ approxX N i ω)

private lemma nullSingletonClass_map_aggRisk_approxX {N : ℕ} (hN : 0 < N) :
    let P : Measure ((ℝ × Fin 3) × (Fin 3 → ℝ)) :=
      (unitUniformMeasure.prod uniformFin3).prod (Measure.pi fun _ : Fin 3 ↦ unitUniformMeasure)
    NullSingletonClass (P.map (aggRisk (approxX N))) := by
  intro P
  have _ : IsProbabilityMeasure uniformFin3 := isProbabilityMeasure_uniformFin3
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hS_m : Measurable (aggRisk (approxX N)) :=
    measurable_aggRisk (measurable_approxX N)
  refine ⟨fun s ↦ ?_⟩
  rw [Measure.map_apply hS_m (measurableSet_singleton s),
    Measure.prod_apply ((measurableSet_singleton s).preimage hS_m)]
  let U : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 ↦ unitUniformMeasure
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  have he_mp : MeasurePreserving e U
      (unitUniformMeasure.prod (Measure.pi fun _ : Fin 2 ↦ unitUniformMeasure)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ unitUniformMeasure) 0
  trans (∫⁻ _q : ℝ × Fin 3, (0 : ℝ≥0∞) ∂(unitUniformMeasure.prod uniformFin3))
  · refine lintegral_congr fun q ↦ ?_
    let A : Set (ℝ × (Fin 2 → ℝ)) :=
      e.symm ⁻¹' (Prod.mk q ⁻¹' (aggRisk (approxX N) ⁻¹' {s}))
    have hAm : MeasurableSet A :=
      ((measurableSet_singleton s).preimage
        (hS_m.comp (measurable_const.prodMk e.symm.measurable)))
    have hpre : Prod.mk q ⁻¹' (aggRisk (approxX N) ⁻¹' {s}) = e ⁻¹' A := by
      ext w; simp [A]
    change U (Prod.mk q ⁻¹' (aggRisk (approxX N) ⁻¹' {s})) = 0
    rw [hpre, he_mp.measure_preimage hAm.nullMeasurableSet, Measure.prod_apply_symm hAm]
    trans (∫⁻ _w' : Fin 2 → ℝ, (0 : ℝ≥0∞) ∂(Measure.pi fun _ : Fin 2 ↦ unitUniformMeasure))
    · refine lintegral_congr fun w' ↦ ?_
      let c₀ : ℝ :=
        ((binCoord N (0 + q.2) q.1 : ℝ) + (binCoord N (1 + q.2) q.1 : ℝ) +
          (binCoord N (2 + q.2) q.1 : ℝ)) / (N : ℝ)
      let target : ℝ := (N : ℝ) * (s - c₀ - (w' 0 + w' 1) / (N : ℝ))
      have hsub : {t : ℝ | (t, w') ∈ A} ⊆ {target} := by
        intro t ht
        change aggRisk (approxX N) (q, e.symm (t, w')) = s at ht
        rw [MeasurableEquiv.piFinSuccAbove_symm_apply] at ht
        simp only [aggRisk_apply, Fin.sum_univ_three, approxX, Fin.insertNthEquiv,
          Equiv.coe_fn_mk, Fin.insertNth_zero] at ht
        simp only [Set.mem_singleton_iff, target, c₀]
        have heq : (N : ℝ) * (((binCoord N (0 + q.2) q.1 : ℝ) + t) / (N : ℝ) +
            ((binCoord N (1 + q.2) q.1 : ℝ) + w' 0) / (N : ℝ) +
            ((binCoord N (2 + q.2) q.1 : ℝ) + w' 1) / (N : ℝ)) =
            (N : ℝ) * s := congrArg (fun x ↦ (N : ℝ) * x) ht
        field_simp [hNpos.ne'] at heq ⊢
        linarith
      exact measure_mono_null hsub (measure_singleton target)
    · exact lintegral_zero
  · exact lintegral_zero

private lemma ae_aggRisk_approxX_le {N : ℕ} (hN : 0 < N) :
    let P : Measure ((ℝ × Fin 3) × (Fin 3 → ℝ)) :=
      (unitUniformMeasure.prod uniformFin3).prod (Measure.pi fun _ : Fin 3 ↦ unitUniformMeasure)
    aggRisk (approxX N) ≤ᵐ[P] fun _ ↦ (3 / 2 : ℝ) + 3 / (N : ℝ) := by
  intro P
  have _ : IsProbabilityMeasure uniformFin3 := isProbabilityMeasure_uniformFin3
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hae_u : ∀ᵐ ω ∂P, ω.1.1 ∈ Set.Ioo (0 : ℝ) 1 := by
    have hq : ∀ᵐ q ∂(unitUniformMeasure.prod uniformFin3), q.1 ∈ Set.Ioo (0 : ℝ) 1 := by
      have hmap : (unitUniformMeasure.prod uniformFin3).map Prod.fst = unitUniformMeasure := by
        rw [Measure.map_fst_prod, measure_univ, one_smul]
      exact ae_of_ae_map measurable_fst.aemeasurable
        (by rw [hmap]; exact ae_mem_Ioo_unitUniformMeasure)
    have hfst : P.map Prod.fst = unitUniformMeasure.prod uniformFin3 := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    exact ae_of_ae_map measurable_fst.aemeasurable (by rw [hfst]; exact hq)
  have hae_w : ∀ᵐ ω ∂P, ∀ i : Fin 3, ω.2 i ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [eventually_countable_forall]
    intro i
    have hsnd : P.map Prod.snd = Measure.pi fun _ : Fin 3 ↦ unitUniformMeasure := by
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    have heval : P.map (fun ω : (ℝ × Fin 3) × (Fin 3 → ℝ) ↦ ω.2 i) = unitUniformMeasure := by
      rw [show (fun ω : (ℝ × Fin 3) × (Fin 3 → ℝ) ↦ ω.2 i) =
          (fun w : Fin 3 → ℝ ↦ w i) ∘ Prod.snd from rfl,
        ← Measure.map_map (measurable_pi_apply i) measurable_snd, hsnd,
        (measurePreserving_eval (fun _ : Fin 3 ↦ unitUniformMeasure) i).map_eq]
    have hm_wi : Measurable (fun ω : (ℝ × Fin 3) × (Fin 3 → ℝ) ↦ ω.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact ae_of_ae_map hm_wi.aemeasurable (by rw [heval]; exact ae_mem_Ioo_unitUniformMeasure)
  filter_upwards [hae_u, hae_w] with ω hu hw
  rw [aggRisk_apply]
  have hle_coord : ∀ i : Fin 3,
      approxX N i ω ≤ uniformMixingCopula (i + ω.1.2) ω.1.1 + 1 / (N : ℝ) := fun i ↦ by
    rw [approxX, add_div]
    exact add_le_add (binCoord_le_mul hN (i + ω.1.2) hu)
      (div_le_div_of_nonneg_right (hw i).2.le hNpos.le)
  have hsum_rot : ∑ i : Fin 3, uniformMixingCopula (i + ω.1.2) ω.1.1 =
      ∑ m : Fin 3, uniformMixingCopula m ω.1.1 :=
    Fintype.sum_equiv (Equiv.addRight ω.1.2) _ _ (fun _ ↦ rfl)
  calc
    ∑ i : Fin 3, approxX N i ω
        ≤ ∑ i : Fin 3, (uniformMixingCopula (i + ω.1.2) ω.1.1 + 1 / (N : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ hle_coord i
    _ = (∑ i : Fin 3, uniformMixingCopula (i + ω.1.2) ω.1.1) + ∑ _ : Fin 3, (1 / (N : ℝ)) :=
          Finset.sum_add_distrib
    _ = aggRisk uniformMixingCopula ω.1.1 + 3 / (N : ℝ) := by
          rw [hsum_rot, ← aggRisk_apply]
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
    _ = 3 / 2 + 3 / (N : ℝ) := by rw [uniformMixingCopula_sum_eq]

private lemma approxX_mem_linearCondContMesSet {N : ℕ} (hN : 0 < N) (j : Fin 3)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let P : Measure ((ℝ × Fin 3) × (Fin 3 → ℝ)) :=
      (unitUniformMeasure.prod uniformFin3).prod (Measure.pi fun _ : Fin 3 ↦ unitUniformMeasure)
    mesRisk P p (approxX N j) (aggRisk (approxX N)) ∈
      linearCondContMesSet (fun _ : Fin 3 ↦ unitUniformMeasure) j p ∧
    mesRisk P p (approxX N j) (aggRisk (approxX N)) ≤ 1 / 2 + 1 / (N : ℝ) := by
  intro P
  have _ : IsProbabilityMeasure uniformFin3 := isProbabilityMeasure_uniformFin3
  have _ : IsProbabilityMeasure P := inferInstance
  have hX_m : ∀ i : Fin 3, Measurable (approxX N i) := measurable_approxX N
  have hX_map : ∀ i : Fin 3, P.map (approxX N i) = unitUniformMeasure := map_approxX_eq hN
  have hS_m : Measurable (aggRisk (approxX N)) := measurable_aggRisk hX_m
  have _ : NullSingletonClass (P.map (aggRisk (approxX N))) :=
    nullSingletonClass_map_aggRisk_approxX hN
  have hcdf : cdf (P.map (aggRisk (approxX N))) (varRisk P p (aggRisk (approxX N))) = p := by
    rw [varRisk_def]
    exact cdf_rvValueAtRisk_eq_of_continuous_cdf (continuous_cdf_of_nullSingletonClass _) hp
  have hint_unit : Integrable id unitUniformMeasure := by
    rw [unitUniformMeasure_def]; exact continuous_id.continuousOn.integrableOn_Icc
  have hX_int : ∀ i : Fin 3, Integrable (approxX N i) P := fun i ↦
    integrable_of_map_eq_id (hX_m i) (hX_map i) hint_unit
  have hS_int : Integrable (aggRisk (approxX N)) P :=
    integrable_finsetSum' Finset.univ fun i _ ↦ hX_int i
  set S : (ℝ × Fin 3) × (Fin 3 → ℝ) → ℝ := aggRisk (approxX N)
  have hmp : MeasurePreserving cyclicShiftEquiv P P := measurePreserving_cyclicShiftEquiv
  have hce_shift : ∀ i : Fin 3,
      P[approxX N i | MeasurableSpace.comap S inferInstance] =ᵐ[P]
        P[approxX N (i + 1) | MeasurableSpace.comap S inferInstance] := by
    intro i
    refine ae_eq_condExp_of_forall_setIntegral_eq hS_m.comap_le (hX_int (i + 1))
      (fun s _ _ ↦ integrable_condExp.integrableOn) ?_
      stronglyMeasurable_condExp.aestronglyMeasurable
    intro s hs _
    rcases hs with ⟨B, hBm, rfl⟩
    have hs' : MeasurableSet[MeasurableSpace.comap S inferInstance] (S ⁻¹' B) := ⟨B, hBm, rfl⟩
    have hpre_s : cyclicShiftEquiv ⁻¹' (S ⁻¹' B) = S ⁻¹' B := by
      ext ω
      simp only [Set.mem_preimage]
      have hS_cs : S (cyclicShiftEquiv ω) = S ω := congrFun (aggRisk_comp_cyclicShift N) ω
      rw [hS_cs]
    rw [setIntegral_condExp hS_m.comap_le (hX_int i) hs']
    calc
      ∫ ω in S ⁻¹' B, approxX N i ω ∂P
          = ∫ ω in cyclicShiftEquiv ⁻¹' (S ⁻¹' B), approxX N i (cyclicShiftEquiv ω) ∂P :=
            (hmp.setIntegral_preimage_emb cyclicShiftEquiv.measurableEmbedding
              (approxX N i) (S ⁻¹' B)).symm
      _ = ∫ ω in S ⁻¹' B, approxX N (i + 1) ω ∂P := by
            rw [hpre_s]
            refine setIntegral_congr_fun (hS_m.comap_le _ hs') fun ω _ ↦ ?_
            exact congrFun (approxX_comp_cyclicShift N i) ω
  have hce_all : ∀ i : Fin 3,
      P[approxX N i | MeasurableSpace.comap S inferInstance] =ᵐ[P]
        P[approxX N 0 | MeasurableSpace.comap S inferInstance] := fun i ↦ by
    fin_cases i
    · rfl
    · exact (hce_shift 0).symm
    · exact (hce_shift 1).symm.trans (hce_shift 0).symm
  have hS_mS : StronglyMeasurable[MeasurableSpace.comap S inferInstance] S :=
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  have hce_S := condExp_of_stronglyMeasurable hS_m.comap_le hS_mS hS_int
  have hsum_fn : S = approxX N 0 + (approxX N 1 + approxX N 2) := by
    ext ω; simp [S, aggRisk_apply, Fin.sum_univ_three, add_assoc]
  have hsum12 := condExp_add (hX_int 1) (hX_int 2) (MeasurableSpace.comap S inferInstance)
  have hsum012 :=
    condExp_add (hX_int 0) ((hX_int 1).add (hX_int 2)) (MeasurableSpace.comap S inferInstance)
  have hlin : ∀ i : Fin 3,
      P[approxX N i | MeasurableSpace.comap S inferInstance] =ᵐ[P]
        fun ω ↦ 0 + (1 / 3 : ℝ) * S ω := fun i ↦ by
    filter_upwards [hce_all 0, hce_all 1, hce_all 2, hce_all i, hsum012, hsum12] with
        ω h0 h1 h2 hi hs012 hs12
    have hce_eq : S ω =
        (P[approxX N 0 | MeasurableSpace.comap S inferInstance]) ω +
        (P[approxX N 1 | MeasurableSpace.comap S inferInstance]) ω +
        (P[approxX N 2 | MeasurableSpace.comap S inferInstance]) ω := by
      calc
        S ω = (P[S | MeasurableSpace.comap S inferInstance]) ω := by rw [hce_S]
        _ = (P[approxX N 0 + (approxX N 1 + approxX N 2) |
            MeasurableSpace.comap S inferInstance]) ω := by rw [← hsum_fn]
        _ = (P[approxX N 0 | MeasurableSpace.comap S inferInstance]) ω +
            (P[approxX N 1 + approxX N 2 | MeasurableSpace.comap S inferInstance]) ω := hs012
        _ = (P[approxX N 0 | MeasurableSpace.comap S inferInstance]) ω +
            ((P[approxX N 1 | MeasurableSpace.comap S inferInstance]) ω +
             (P[approxX N 2 | MeasurableSpace.comap S inferInstance]) ω) :=
            congrArg ((P[approxX N 0 | MeasurableSpace.comap S inferInstance]) ω + ·) hs12
        _ = _ := by ring
    have hsum3 : (P[approxX N 0 | MeasurableSpace.comap S inferInstance]) ω +
        (P[approxX N 1 | MeasurableSpace.comap S inferInstance]) ω +
        (P[approxX N 2 | MeasurableSpace.comap S inferInstance]) ω =
        3 * (P[approxX N 0 | MeasurableSpace.comap S inferInstance]) ω := by
      rw [h0, h1, h2]; ring
    rw [hi]
    linarith
  have hmem : mesRisk P p (approxX N j) S ∈
      linearCondContMesSet (fun _ : Fin 3 ↦ unitUniformMeasure) j p :=
    ⟨(ℝ × Fin 3) × (Fin 3 → ℝ), inferInstance, P, inferInstance, approxX N, hX_m, hX_map,
      ⟨0, 1 / 3, hlin⟩, by simpa [varRisk_def] using hcdf, rfl⟩
  have hmean_i : ∀ i : Fin 3, ∫ ω, approxX N i ω ∂P = 1 / 2 := fun i ↦ by
    change ∫ ω, id (approxX N i ω) ∂P = 1 / 2
    rw [← (integral_map (hX_m i).aemeasurable aestronglyMeasurable_id), hX_map i]
    change ∫ x, x ∂unitUniformMeasure = 1 / 2
    rw [integral_unitUniformMeasure]
    simp
  have hmean_S : ∫ ω, S ω ∂P = 3 / 2 := by
    change ∫ ω, aggRisk (approxX N) ω ∂P = 3 / 2
    rw [aggRisk_def, integral_finsetSum Finset.univ fun i _ ↦ hX_int i]
    simp only [hmean_i, Fin.sum_univ_three]
    norm_num
  have hS_cdf_ub : cdf (P.map S) (3 / 2 + 3 / (N : ℝ)) = 1 := by
    rw [cdf_eq_real, map_measureReal_apply hS_m measurableSet_Iic]
    have hae : S ≤ᵐ[P] fun _ ↦ (3 / 2 : ℝ) + 3 / (N : ℝ) := ae_aggRisk_approxX_le hN
    have hprob : P.real (S ⁻¹' Set.Iic (3 / 2 + 3 / (N : ℝ))) = P.real Set.univ :=
      measureReal_congr (hae.mono fun ω hω ↦ by simpa using hω)
    rw [hprob, probReal_univ]
  have hq_le : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      (P.map S).quantile u ≤ 3 / 2 + 3 / (N : ℝ) := fun u hu ↦
    (Measure.quantile_le_iff _ hu.1 hu.2).mpr (by rw [hS_cdf_ub]; exact hu.2.le)
  have hes_le : esRisk P p S ≤ 3 / 2 + 3 / (N : ℝ) := by
    rw [esRisk_apply]
    have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    have hq_int : IntegrableOn (P.map S).quantile (Set.Ioo p 1) := by
      have hS_map_int : Integrable id (P.map S) :=
        (integrable_map_measure aestronglyMeasurable_id hS_m.aemeasurable).mpr hS_int
      exact ((Measure.integrableOn_quantile_iff _).mpr hS_map_int).mono_set
        (Set.Ioo_subset_Ioo hp.1.le le_rfl)
    have hint_le : ∫ u in Set.Ioo p 1, (P.map S).quantile u ≤
        ∫ _ in Set.Ioo p 1, (3 / 2 + 3 / (N : ℝ)) :=
      setIntegral_mono_on hq_int (integrableOn_const (by simp)) measurableSet_Ioo
        fun u hu ↦ hq_le u ⟨hp.1.trans hu.1, hu.2⟩
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal h1p.le,
      smul_eq_mul] at hint_le
    calc
      (1 - p)⁻¹ * ∫ u in Set.Ioo p 1, (P.map S).quantile u
          ≤ (1 - p)⁻¹ * ((1 - p) * (3 / 2 + 3 / (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr h1p.le)
      _ = 3 / 2 + 3 / (N : ℝ) := inv_mul_cancel_left₀ h1p.ne' _
  have hwipm := wipm_mesRisk_eq_esRisk j (hX_int j) hS_m hS_int hp hcdf (hlin j)
  rw [hmean_i j, hmean_S] at hwipm
  refine ⟨hmem, ?_⟩
  rw [hwipm]
  have h3N : (3 : ℝ) / (N : ℝ) = 3 * (1 / (N : ℝ)) := by ring
  rw [h3N] at hes_le
  linarith

end UniformMixingApproximation

/-! ### 2. Exact Constrained Lower Bound and Wired Spread for Example 4.1 -/

section UniformThreeMain

/-- **Example 4.1 (`m_j^l(p) = 1 / 2` for all `p ∈ (0, 1)`)**:
for three standard uniform risks (`F = fun _ : Fin 3 ↦ unitUniformMeasure`), the
linear-conditional-expectation lower bound equals `1 / 2` for every `j : Fin 3` and
`p ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem linearCondLowerBound_uniform_three (j : Fin 3) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    linearCondLowerBound (fun _ : Fin 3 ↦ unitUniformMeasure) j p = 1 / 2 := by
  let F : Fin 3 → Measure ℝ := fun _ ↦ unitUniformMeasure
  have hlow : 1 / 2 ≤ linearCondLowerBound F j p :=
    (linearCond_uniform_three_bounds j hp).1
  have hle : linearCondLowerBound F j p ≤ 1 / 2 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    let N : ℕ := n + 1
    have hN : 0 < N := Nat.succ_pos n
    obtain ⟨hmem, hbound⟩ := approxX_mem_linearCondContMesSet hN j hp
    have hint_unit : Integrable id unitUniformMeasure := by
      rw [unitUniformMeasure_def]; exact continuous_id.continuousOn.integrableOn_Icc
    have hsign : (∀ i : Fin 3, ∀ᵐ x ∂(F i), 0 ≤ x) ∨
        (∀ i : Fin 3, ∀ᵐ x ∂(F i), x ≤ 0) :=
      Or.inl fun _ ↦ ae_mem_Icc_unitUniformMeasure.mono fun _ hx ↦ hx.1
    have hbdd : BddBelow (linearCondContMesSet F j p) := by
      refine ⟨1 / 2, fun r hr ↦ ?_⟩
      rcases hr with ⟨Ω, _, P, _, X, hX_m, hX_map, hlin, hcdf, rfl⟩
      have hX_int : ∀ i, Integrable (X i) P := fun i ↦
        integrable_of_map_eq_id (hX_m i) (hX_map i) hint_unit
      have hS_m : Measurable (aggRisk X) := measurable_aggRisk hX_m
      have hpos : P (aggRisk X ⁻¹' Set.Ioi (varRisk P p (aggRisk X))) ≠ 0 := by
        have hprobS : IsProbabilityMeasure (P.map (aggRisk X)) :=
          (Measure.isProbabilityMeasure_map_iff hS_m.aemeasurable).mpr inferInstance
        intro h0
        have h1 : P.real (aggRisk X ⁻¹' Set.Ioi (varRisk P p (aggRisk X))) = 0 := by
          rw [measureReal_def, h0, ENNReal.toReal_zero]
        have h2 : P.real (aggRisk X ⁻¹' Set.Ioi (varRisk P p (aggRisk X))) = 1 - p := by
          rw [← map_measureReal_apply hS_m measurableSet_Ioi,
            Measure.measureReal_Ioi_eq_one_sub_cdf]
          simpa [varRisk_apply] using hcdf
        linarith [hp.2]
      have hnonconst : ¬ ∃ c : ℝ, aggRisk X =ᵐ[P] fun _ ↦ c := by
        rintro ⟨c, hc⟩
        have hS_map : P.map (aggRisk X) = Measure.dirac c := by
          rw [Measure.map_congr hc, Measure.map_const, measure_univ, one_smul]
        have hvar : varRisk P p (aggRisk X) = c := by
          rw [varRisk_apply, hS_map, Measure.quantile_dirac c hp.1 hp.2.le]
        have h1 : cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = 1 := by
          rw [hvar, hS_map, cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic]
          simp
        rw [varRisk_def, hcdf] at h1
        linarith [hp.2]
      have hsign_X : (∀ i, 0 ≤ᵐ[P] X i) ∨ (∀ i, X i ≤ᵐ[P] 0) :=
        Or.inl fun i ↦ by
          have h0 : ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1 :=
            ae_of_ae_map (hX_m i).aemeasurable
              (by rw [hX_map i]; exact ae_mem_Icc_unitUniformMeasure)
          exact h0.mono fun _ hx ↦ hx.1
      have hlow_X := linear_condExp_mesRisk_lower hX_m hX_int hpos hsign_X hlin hnonconst j
      have hmean_X : ∫ ω, X j ω ∂P = 1 / 2 := by
        change ∫ ω, id (X j ω) ∂P = 1 / 2
        rw [← integral_map (hX_m j).aemeasurable aestronglyMeasurable_id, hX_map j]
        change ∫ x, x ∂unitUniformMeasure = 1 / 2
        rw [integral_unitUniformMeasure]
        simp
      rw [mesRisk_def] at hlow_X
      linarith
    have hinf_le : linearCondLowerBound F j p ≤ 1 / 2 + 1 / (N : ℝ) :=
      (csInf_le hbdd hmem).trans hbound
    have hNcast : (N : ℝ) = (n : ℝ) + 1 := by exact_mod_cast rfl
    rw [hNcast] at hinf_le
    linarith [hinf_le, hn]
  exact le_antisymm hle hlow

/-- **Example 4.1 (wired dependence-uncertainty spread)**:
directly wiring `unconstrainedContLowerBound`, `unconstrainedContUpperBound`,
`linearCondLowerBound`, and `linearCondUpperBound` for three standard uniform risks yields
`depUncertaintySpread = 1 / 2` for every `j : Fin 3` and `p ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem depUncertaintySpread_uniform_three_wired (j : Fin 3) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let F : Fin 3 → Measure ℝ := fun _ ↦ unitUniformMeasure
    depUncertaintySpread (unconstrainedContLowerBound F j p) (unconstrainedContUpperBound F j p)
      (linearCondLowerBound F j p) (linearCondUpperBound F j p) = 1 / 2 := by
  intro F
  rw [unconstrainedContLowerBound_uniform (le_refl 3) j hp,
    unconstrainedContUpperBound_uniform j hp,
    linearCondLowerBound_uniform_three j hp,
    (linearCond_uniform_three_bounds j hp).2.1]
  exact depUncertaintySpread_uniform_three hp

end UniformThreeMain

end Papers.arxiv_2504_19953
