module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Jiang, Cong Ma, "The Adaptivity
   Barrier in Batched Nonparametric Bandits: Sharp Characterization of the Price of Unknown
   Margin", arXiv:2511.03708, https://arxiv.org/abs/2511.03708. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03708.OracleRates
public import Papers.arxiv_2511_03708.LowerBound.Indistinguishability

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Main Regret Inflation Lower Bound

Establishes the non-asymptotic and small-horizon/singleton lower bounds on regret inflation,
the exact mixture-law decomposition for `mixFullLaw`, the general bad-batch lower-bound bridge
`lower_of_mixFullLaw_badBatch`, and the standard-domain minimax regret inflation lower bound
`thm_main_lower` (`arXiv:2511.03708v2`).

## Main declarations

- `Papers.arxiv_2511_03708.small_T_or_singleton_lower_bound`
- `Papers.arxiv_2511_03708.pi_uniformPowersetCardMeasure_real_singleton_eq_zero`
- `Papers.arxiv_2511_03708.sum_pi_uniformPowersetCardMeasure_real_singleton`
- `Papers.arxiv_2511_03708.mixFullLaw_real_eq_sum`
- `Papers.arxiv_2511_03708.lower_of_mixFullLaw_badBatch`
- `Papers.arxiv_2511_03708.thm_main_lower`

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):
- Section 3.2 and Section 5:
  combining `lemma_exist_i`, `oracle_step3_leCam_microBall_lower_bound`,
  `hardBandit_regret_ge_microBalls`, and `proposition_oracle_rate`.

## Formalization Notes

- Incorporates the explicit large-horizon threshold `LowerHorizonCond` from
  `Papers/arxiv_2511_03708/LowerBound/Schedule.lean` together with the small-horizon/singleton
  complement `small_T_or_singleton_lower_bound` into the non-asymptotic rate in
  `thm_main_lower`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_03708

/-! ### Auxiliary variational, measure, and stripe-geometry helpers -/

section Helpers

private lemma bddAbove_regretInflation {d M T : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) (hMT : M ≤ T)
    {β L cLow cHigh δ₀ D₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hD₀ : 0 < D₀) (K : Set ℝ≥0∞) (pol : BatchedPolicy d M T) :
    BddAbove ((fun α ↦
      sSup ((fun P ↦ expectedRegret P pol) '' envClass d β L cLow cHigh δ₀ D₀ α) /
        oracleRegret d M T β L cLow cHigh δ₀ D₀ α) '' K) := by
  refine ⟨2 * (T : ℝ), fun y ⟨α, _, hEq⟩ ↦ hEq ▸ ?_⟩
  have hsup := sSup_expectedRegret_le_T β L cLow cHigh δ₀ D₀ α pol
  have hor := one_half_le_oracleRegret hd hM hMT hβ0 hβ1 hL hcLow_pos hcLow hcHigh hδ₀ hD₀ α
  linarith [div_le_div₀ (Nat.cast_nonneg T) hsup (by norm_num : (0 : ℝ) < 1 / 2) hor]

private lemma envClass_top_subset {d : ℕ} {β L cLow cHigh δ₀ D₀ : ℝ} (α : ℝ≥0∞) :
    envClass d β L cLow cHigh δ₀ D₀ ⊤ ⊆ envClass d β L cLow cHigh δ₀ D₀ α := by
  intro P hP; rw [mem_envClass_iff] at hP ⊢
  rcases hP with ⟨hbdd, hsm, hmarg⟩; rw [hasMargin_def] at hmarg
  rcases hmarg with ⟨hδ₀, hD₀, hm⟩
  refine ⟨hbdd, hsm, (hasMargin_def _ _ _ _ _).mpr ⟨hδ₀, hD₀, fun δ hδ ↦ ?_⟩⟩
  have h0 := hm δ hδ; rw [marginBound_top] at h0
  refine h0.trans ?_
  cases α with
  | top => rw [marginBound_top]
  | coe a => rw [marginBound_coe]; exact mul_nonneg hD₀.le (Real.rpow_nonneg hδ.1 _)

private lemma payoff_le_psiObj {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {K : Set ℝ≥0∞} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ marginKnowledgeSet d β) (u : EuclideanSpace ℝ (Fin (M - 1)))
    {α : ℝ≥0∞} (hα : α ∈ K) :
    payoff d M β u α ≤ psiObj d M β K u := by
  have hP_comp := paramSet_isCompact hM hβ0 hK_comp hK_sub
  have hcont := continuousOn_branchPayoff hd hM hβ0 hK_sub u
  have heq := psiObj_eq_supEnvelope hd hM hβ0 hK_ne hK_comp hK_sub u
  have hbdd : BddAbove ((fun a ↦ payoff d M β u a) '' K) := by
    refine ⟨psiObj d M β K u, ?_⟩; rintro _ ⟨a, haK, rfl⟩; dsimp only; rw [heq]
    by_cases htop : a = ⊤
    · subst htop
      have hmem : ((⟨0, hM⟩, (⊤ : ℝ≥0∞)) : Fin M × ℝ≥0∞) ∈ paramSet M hM K := by
        rw [paramSet_def]; exact Or.inr ⟨Set.mem_singleton _, haK, Set.mem_singleton _⟩
      have hle := Optimization.le_supEnvelope hP_comp hcont hmem
      rw [branchPayoff_def, etaBranch_zero_top hM β u, EReal.toReal_coe,
        oracleExponent_top, sub_zero] at hle
      rwa [payoff_top]
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
        (fun i : Fin M ↦ etaBranchOfGamma M i u (batchGamma d β a))
      have hmem : ((i, a) : Fin M × ℝ≥0∞) ∈ paramSet M hM K := by
        rw [paramSet_def]; exact Or.inl ⟨Set.mem_univ _, haK, htop⟩
      have hle := Optimization.le_supEnvelope hP_comp hcont hmem
      rw [branchPayoff_def, etaBranch_of_ne_top _ _ htop, EReal.toReal_coe, oracleExponent_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h htop] at hle
      rwa [payoff_eq_of_ne_top hM htop, hi]
  rw [psiObj_def]; exact le_csSup hbdd (Set.mem_image_of_mem _ hα)

private lemma measurableSet_badMicroBallEvent {d M T : ℕ} (S_lay : StripeLayout d M)
    (pol : BatchedPolicy d M T) (cut : ℕ → ℕ) (k : Fin M) (t : Fin T)
    (j : Fin (S_lay.numCells k)) (b : Bool) :
    MeasurableSet {p : PolicySeed T × SampleSpace d T |
      (p.2 t).1 ∈ S_lay.microBall k j ∧ ((runPolicy pol p.1 p.2).2 t).2.1 ≠ b ∧
        badBatchEvent cut k (runPolicy pol p.1 p.2).1} :=
  ((measurable_fst.comp ((measurable_pi_apply t).comp measurable_snd))
      (S_lay.measurableSet_microBall k j)).inter
    ((measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp
      ((measurable_pi_apply t).comp (measurable_snd.comp (measurable_runPolicy pol)))))
      measurable_const).compl.inter
      ((measurable_fst.comp (measurable_runPolicy pol))
        (measurableSet_badBatchEvent_grid cut k)))

private lemma tSet_card_eq {M T : ℕ} {cut : ℕ → ℕ} (hcut_mono : Monotone cut)
    (hcutM : cut M = T) (k : Fin M) :
    (Finset.univ.filter fun t : Fin T ↦ cut k.val ≤ t.val ∧ t.val < cut (k.val + 1)).card =
      cut (k.val + 1) - cut k.val := by
  have hle_T : cut (k.val + 1) ≤ T := hcutM ▸ hcut_mono k.isLt
  have hlt (r : Fin (cut (k.val + 1) - cut k.val)) : cut k.val + r.val < cut (k.val + 1) := by
    have := r.isLt; omega
  let TSet := Finset.univ.filter fun t : Fin T ↦ cut k.val ≤ t.val ∧ t.val < cut (k.val + 1)
  let e : Fin (cut (k.val + 1) - cut k.val) ≃ TSet :=
    ⟨fun r ↦ ⟨⟨cut k.val + r.val, (hlt r).trans_le hle_T⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _, hlt r⟩⟩,
     fun t ↦ ⟨t.1.val - cut k.val,
        Nat.sub_lt_sub_right (Finset.mem_filter.mp t.2).2.1 (Finset.mem_filter.mp t.2).2.2⟩,
     fun _ ↦ Fin.ext (Nat.add_sub_cancel_left _ _),
     fun t ↦ Subtype.ext (Fin.ext (Nat.add_sub_cancel' (Finset.mem_filter.mp t.2).2.1))⟩
  rw [← Fintype.card_coe, Fintype.card_congr e.symm, Fintype.card_fin]

end Helpers

/-! ### Small-horizon and singleton lower bound -/

section SmallTOrSingleton

/-- **Small-horizon and singleton regret-inflation lower bound**: whenever either `#K = 1` or
`T^{ψ_{M,K}*} < (4 M^2)^{2β + d}`, `1 ≤ RI(K, π)` already yields
`c₀ * M^{-8} * (log T)⁻¹ * T^{ψ_{M,K}*} ≤ RI(K, π)` with `c₀ > 0` independent of `M, T, K, π`. -/
theorem small_T_or_singleton_lower_bound {d : ℕ} (hd : 1 ≤ d)
    {β L cLow cHigh δ₀ D₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hD₀ : 0 < D₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (M T : ℕ) (K : Set ℝ≥0∞) (pol : BatchedPolicy d M T),
        2 ≤ M → M ≤ T → 2 ≤ T →
        K.Nonempty → IsCompact K → K ⊆ marginKnowledgeSet d β →
        ((¬ ∃ α₁ ∈ K, ∃ α₂ ∈ K, α₁ ≠ α₂) ∨
          (T : ℝ) ^ optExp d M β K < ((4 : ℝ) * (M : ℝ) ^ 2) ^ (2 * β + (d : ℝ))) →
        c₀ * (M : ℝ) ^ (-8 : ℝ) * (Real.log T)⁻¹ * (T : ℝ) ^ optExp d M β K ≤
          regretInflation d M T β L cLow cHigh δ₀ D₀ K pol := by
  let g := gMax d β; let D : ℝ := 2 * β + (d : ℝ)
  have hg_pos : 0 < g := (gMin_pos hd hβ0).trans (gMin_lt_gMax_of_pos hd hβ0)
  have hg_lt1 : g < 1 := gMax_lt_one hd hβ0
  have h1g_pos : 0 < 1 - g := sub_pos.mpr hg_lt1
  have hD_nn : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := poly_mul_gMax_pow_le hg_pos hg_lt1 hD_nn
  let c₀ : ℝ := min (Real.log 2 / Real.exp 1) ((1 - g) ^ 2 / C₀)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c₀, lt_min (div_pos hlog2_pos (Real.exp_pos 1)) (by positivity),
    fun M T K pol hM hMT hT2 hK_ne hK_comp hK_sub hcond ↦ ?_⟩
  refine le_trans ?_ (one_le_regretInflation hd (by omega) hMT hβ0 hβ1 hL hcLow_pos hcLow hcHigh
    hδ₀ hD₀ hK_ne pol)
  have hM8_le : (M : ℝ) ^ (-8 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ M)) (by norm_num)
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hlog_le : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by exact_mod_cast hT2)
  have hlogT_pos : 0 < Real.log T := hlog2_pos.trans_le hlog_le
  have hlog_inv_le : (Real.log T)⁻¹ ≤ (Real.log 2)⁻¹ := inv_anti₀ hlog2_pos hlog_le
  rcases hcond with hsing | hsmall
  · rcases hK_ne with ⟨α₀, hα₀⟩
    have hK_eq : K = {α₀} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨hα₀, fun α hα ↦ by_contra fun hne ↦ hsing ⟨α, hα, α₀, hα₀, hne⟩⟩
    have hψ_eq (u : EuclideanSpace ℝ (Fin (M - 1))) : psiObj d M β K u = payoff d M β u α₀ := by
      rw [psiObj_def, hK_eq, Set.image_singleton, csSup_singleton]
    obtain ⟨u₀, hu₀, hpay0⟩ := exists_payoff_eq_zero hd hM hβ0 (hK_sub hα₀)
    have hnn : ∀ u ∈ uGrid M, 0 ≤ psiObj d M β K u := fun u hu ↦
      (hψ_eq u).symm ▸ payoff_nonneg_of_mem_uGrid hd hM hβ0 hu (hK_sub hα₀)
    have hbdd : BddBelow (psiObj d M β K '' uGrid M) :=
      ⟨0, by rintro _ ⟨u, hu, rfl⟩; exact hnn u hu⟩
    have hopt0 : optExp d M β K = 0 := by
      rw [optExp_def]
      exact le_antisymm ((csInf_le hbdd ⟨u₀, hu₀, rfl⟩).trans_eq (by rw [hψ_eq u₀, hpay0]))
        (le_csInf ((nonempty_uGrid M).image _) (by rintro _ ⟨u, hu, rfl⟩; exact hnn u hu))
    have hc₀_log2 : c₀ ≤ Real.log 2 :=
      (min_le_left _ _).trans (div_le_self hlog2_pos.le (Real.one_le_exp zero_le_one))
    rw [hopt0, Real.rpow_zero, mul_one]
    calc c₀ * (M : ℝ) ^ (-8 : ℝ) * (Real.log T)⁻¹
        ≤ Real.log 2 * 1 * (Real.log 2)⁻¹ := by gcongr
      _ = 1 := by rw [mul_one, mul_inv_cancel₀ hlog2_pos.ne']
  · set ψ := optExp d M β K
    by_cases hTψ : (T : ℝ) ^ ψ ≤ Real.exp 1
    · have hc₀_le1 : c₀ ≤ Real.log 2 / Real.exp 1 := min_le_left _ _
      calc c₀ * (M : ℝ) ^ (-8 : ℝ) * (Real.log T)⁻¹ * (T : ℝ) ^ ψ
          ≤ (Real.log 2 / Real.exp 1) * 1 * (Real.log 2)⁻¹ * Real.exp 1 := by gcongr
        _ = 1 := by field_simp [hlog2_pos.ne', (Real.exp_pos 1).ne']
    · push Not at hTψ
      have hinv_lt_ψ : (Real.log T)⁻¹ < ψ := by
        have h1 := Real.log_lt_log (Real.exp_pos 1) hTψ
        rw [Real.log_exp, Real.log_rpow hT_pos] at h1
        rwa [inv_eq_one_div, div_lt_iff₀ hlogT_pos]
      have hψ_le_std : ψ ≤ optExpStd d M β := by
        let u := optGridStd d M β
        have h2 : psiObj d M β K u ≤ psiStd d M β u := by
          rw [psiObj_def, psiStd_def]
          exact csSup_le (hK_ne.image _) (by
            rintro _ ⟨α, hα, rfl⟩
            exact payoff_le_psiObj hd (by omega) hβ0 (nonempty_marginKnowledgeSet d β)
              (isCompact_marginKnowledgeSet d β) Subset.rfl u (hK_sub hα))
        exact (optExp_le_psiObj_of_mem_uGrid hd (by omega) hβ0 hK_ne hK_comp hK_sub
          (optGridStd_mem_uGrid hd (by omega) hβ0)).trans
            (h2.trans_eq (psiStd_optGridStd hd hM hβ0))
      have hinv_le_ub : (Real.log T)⁻¹ ≤ ((M : ℝ) + 1) * g ^ (M - 1) / (1 - g) ^ 2 :=
        hinv_lt_ψ.le.trans (hψ_le_std.trans (lem_u1_upper_bound hd hM hβ0))
      have hc₀_le2 : c₀ ≤ (1 - g) ^ 2 / C₀ := min_le_right _ _
      calc c₀ * (M : ℝ) ^ (-8 : ℝ) * (Real.log T)⁻¹ * (T : ℝ) ^ ψ
          ≤ ((1 - g) ^ 2 / C₀) * 1 * (((M : ℝ) + 1) * g ^ (M - 1) / (1 - g) ^ 2) *
              ((4 : ℝ) * (M : ℝ) ^ 2) ^ D := by gcongr
        _ = (((M : ℝ) + 1) * g ^ (M - 1) * ((4 : ℝ) * (M : ℝ) ^ 2) ^ D) / C₀ := by
            field_simp [h1g_pos.ne', hC₀_pos.ne']
        _ ≤ C₀ / C₀ := div_le_div_of_nonneg_right (hC₀ M hM) hC₀_pos.le
        _ = 1 := div_self hC₀_pos.ne'

end SmallTOrSingleton

/-! ### Exact finite decomposition of `mixFullLaw` -/

section MixFullLawDecomposition

/-- Singleton mass under the product uniform fixed-cardinality subset measure vanishes outside the
prescribed cardinalities `∀ m, (S m).card = s m`. -/
theorem pi_uniformPowersetCardMeasure_real_singleton_eq_zero {M : ℕ} (n s : Fin M → ℕ)
    {S : ∀ m : Fin M, Finset (Fin (n m))} (hnot : ¬ ∀ m : Fin M, (S m).card = s m) :
    (Measure.pi fun m : Fin M ↦
      ProbabilityTheory.uniformPowersetCardMeasure (n m) (s m)).real {S} = 0 := by
  push Not at hnot; rcases hnot with ⟨m₀, hm₀⟩
  have (m : Fin M) :
      IsFiniteMeasure (ProbabilityTheory.uniformPowersetCardMeasure (n m) (s m)) := by
    by_cases hm : s m ≤ n m
    · have := ProbabilityTheory.isProbabilityMeasure_uniformPowersetCardMeasure hm; infer_instance
    · rw [ProbabilityTheory.uniformPowersetCardMeasure_eq_zero_of_lt (lt_of_not_ge hm)]
      infer_instance
  rw [measureReal_def, Measure.pi_singleton, Finset.prod_eq_zero (Finset.mem_univ m₀) (by
    rw [ProbabilityTheory.uniformPowersetCardMeasure_singleton, ite_eq_right_iff]
    exact fun h ↦ absurd h hm₀), ENNReal.toReal_zero]

/-- Singleton masses under the product uniform fixed-cardinality subset measure sum to `1`. -/
theorem sum_pi_uniformPowersetCardMeasure_real_singleton {M : ℕ} (n s : Fin M → ℕ)
    (hs : ∀ m, s m ≤ n m) :
    ∑ S : ∀ m : Fin M, Finset (Fin (n m)),
      (Measure.pi fun m : Fin M ↦
        ProbabilityTheory.uniformPowersetCardMeasure (n m) (s m)).real {S} = 1 := by
  let P_S : Measure (∀ m : Fin M, Finset (Fin (n m))) :=
    Measure.pi fun m : Fin M ↦ ProbabilityTheory.uniformPowersetCardMeasure (n m) (s m)
  have : ∀ m, IsProbabilityMeasure (ProbabilityTheory.uniformPowersetCardMeasure (n m) (s m)) :=
    fun m ↦ ProbabilityTheory.isProbabilityMeasure_uniformPowersetCardMeasure (hs m)
  have h := lintegral_one (μ := P_S)
  rw [measure_univ, lintegral_fintype] at h; simp only [one_mul] at h
  rw [← ENNReal.toReal_one, ← h, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  rfl

/-- Exact weighted decomposition of `(mixFullLaw S_lay hβ0 hL s i T).real E` over active-cell
subsets `S` and uniform Rademacher sign assignments `σ`. -/
theorem mixFullLaw_real_eq_sum {d M T : ℕ} (S_lay : StripeLayout d M) {β L_lip : ℝ}
    (hβ0 : 0 < β) (hL : 0 < L_lip) (s : Fin M → ℕ) (hs : ∀ m, s m ≤ S_lay.numCells m)
    (i : Fin M) {E : Set (PolicySeed T × SampleSpace d T)} (hE : MeasurableSet E) :
    let P_S : Measure (∀ m : Fin M, Finset (Fin (S_lay.numCells m))) :=
      Measure.pi fun m ↦ ProbabilityTheory.uniformPowersetCardMeasure (S_lay.numCells m) (s m)
    let N_σ : ℕ := Fintype.card (∀ m : Fin M, Fin (S_lay.numCells m) → Bool)
    (mixFullLaw S_lay hβ0 hL s i T).real E =
      ∑ S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)), P_S.real {S} *
        ((N_σ : ℝ)⁻¹ * ∑ σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool,
          ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦
            roundLaw (S_lay.hardBandit hβ0 hL S σ i))).real E) := by
  intro P_S N_σ
  let pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P_σ : Measure (∀ m : Fin M, Fin (S_lay.numCells m) → Bool) := Measure.pi fun m ↦
    Measure.pi fun _ : Fin (S_lay.numCells m) ↦ bernoulliMeasure true false pHalf
  have : ∀ m, IsProbabilityMeasure
      (ProbabilityTheory.uniformPowersetCardMeasure (S_lay.numCells m) (s m)) :=
    fun m ↦ ProbabilityTheory.isProbabilityMeasure_uniformPowersetCardMeasure (hs m)
  have htf : bernoulliMeasure true false pHalf {true} =
      bernoulliMeasure true false pHalf {false} := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by decide),
      bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by decide) rfl,
      show unitInterval.symm pHalf = pHalf from Subtype.ext (by simp [pHalf]; norm_num)]
  let σ₀ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool := fun _ _ ↦ false
  have hPσ_const (σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool) : P_σ {σ} = P_σ {σ₀} := by
    change (Measure.pi fun m ↦ Measure.pi fun _ ↦ bernoulliMeasure true false pHalf) {σ} = _
    rw [Measure.pi_singleton, Measure.pi_singleton]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [Measure.pi_singleton, Measure.pi_singleton]
    exact Finset.prod_congr rfl fun j _ ↦ by cases σ m j <;> [rfl; exact htf]
  have hPσ_univ : (∑ σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool, P_σ {σ}) = 1 := by
    have h := lintegral_one (μ := P_σ)
    rw [measure_univ, lintegral_fintype] at h; simpa only [one_mul] using h
  have hmul_one : (N_σ : ℝ≥0∞) * P_σ {σ₀} = 1 := by
    dsimp only [N_σ]; rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact (Finset.sum_congr rfl fun σ _ ↦ (hPσ_const σ).symm).trans hPσ_univ
  have hN0 : (N_σ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hPσ_sing (σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool) :
      P_σ {σ} = (N_σ : ℝ≥0∞)⁻¹ := by
    rw [hPσ_const σ, ← one_mul (P_σ {σ₀}),
      ← ENNReal.inv_mul_cancel hN0 (ENNReal.natCast_ne_top N_σ), mul_assoc, hmul_one, mul_one]
  let κ : StripeParam S_lay → Measure (PolicySeed T × SampleSpace d T) := fun p ↦
    (seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw (S_lay.hardBandit hβ0 hL p.1 p.2 i))
  have henn : mixFullLaw S_lay hβ0 hL s i T E =
      ∑ S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)), P_S {S} *
        ((N_σ : ℝ≥0∞)⁻¹ * ∑ σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool, κ (S, σ) E) := by
    rw [mixFullLaw_def, Measure.bind_apply hE (measurable_of_countable _).aemeasurable,
      stripePrior_def]
    change ∫⁻ p : StripeParam S_lay, κ p E ∂(P_S.prod P_σ) = _
    rw [MeasureTheory.lintegral_prod _ (measurable_of_countable _).aemeasurable,
      lintegral_fintype]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [lintegral_fintype, mul_comm (P_S {S})]
    congr 1; simp_rw [hPσ_sing, ← Finset.sum_mul, mul_comm _ (N_σ : ℝ≥0∞)⁻¹]
  rw [measureReal_def, henn, ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _)
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hN0)
      (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [ENNReal.toReal_mul, ← measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  rfl

end MixFullLawDecomposition

/-! ### General bad-batch lower bound and `thm_main_lower` -/

section MainLowerBound

/-- **General bad-batch to regret-inflation lower bound**: transfers a bad-batch event lower
bound under `mixFullLaw` with single-bin TV control and stripe-mass bound `hStripe` directly into
a lower bound on `regretInflation ... K pol`. Shared by `thm_main_lower` and general-`K` lower
bounds. -/
theorem lower_of_mixFullLaw_badBatch {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) (hMT : M ≤ T)
    (hT2 : 2 ≤ T) {β L cLow cHigh δ₀ D₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hD₀ : (3 : ℝ) * bumpConst β L ^ (-(d : ℝ) / β) ≤ D₀)
    (K : Set ℝ≥0∞) (pol : BatchedPolicy d M T)
    (S_lay : StripeLayout d M) (s : Fin M → ℕ) (cut : ℕ → ℕ) (iStar : Fin M)
    (α : Fin M → ℝ≥0∞) {c_bad c_num p_M ψ c₂ : ℝ}
    (hα_K : α iStar ∈ K)
    (hα_anti : ∀ m₁ m₂ : Fin M, 1 ≤ m₁.val → m₁ ≤ m₂ → α m₂ ≤ α m₁)
    (hα_sub : ∀ m : Fin M, 1 ≤ m.val → α m ≠ ⊤ ∧ (α m).toReal ≤ (d : ℝ) / β)
    (hbdd : HasBoundedDensity S_lay.hardCovariateLaw cLow cHigh)
    (hgap0 : δ₀ < S_lay.stripeDelta β L ⟨0, by omega⟩)
    (hw_geom : ∀ m₁ m₂ : Fin M, 1 ≤ m₁.val → m₁.val < m₂.val →
      2 * S_lay.cellWidth m₂ ≤ S_lay.cellWidth m₁)
    (hs_le : ∀ m, s m ≤ S_lay.numCells m)
    (hcard : ∀ m : Fin M, 1 ≤ m.val →
      (s m : ℝ) ≤ (M : ℝ)⁻¹ * (S_lay.cellWidth m)⁻¹ ^ ((d : ℝ) - (α m).toReal * β) + 1)
    (hcut0 : cut 0 = 0) (hcutM : cut M = T) (hcut_mono : Monotone cut) (hc_bad_pos : 0 < c_bad)
    (hbad : c_bad ≤ (mixFullLaw S_lay hβ0 hL s iStar T).real
      {p | badBatchEvent cut iStar (runPolicy pol p.1 p.2).1})
    (hTV_le : √((cut iStar.val : ℝ) * S_lay.cellWidth iStar ^ (2 * β + (d : ℝ))) ≤ c_bad / 2)
    (hc₂_pos : 0 < c₂)
    (horacle : oracleRegret d M T β L cLow cHigh δ₀ D₀ (α iStar) ≤
      c₂ * (M : ℝ) * Real.log T * (T : ℝ) ^ oracleExponent d M β (α iStar))
    (hStripe : c_num * (M : ℝ) ^ p_M * (T : ℝ) ^ (ψ + oracleExponent d M β (α iStar)) ≤
      S_lay.stripeDelta β L iStar * ((cut (iStar.val + 1) - cut iStar.val : ℕ) : ℝ) *
        (s iStar : ℝ) * S_lay.cellWidth iStar ^ d) :
    (c_bad * c_num / (4 * c₂)) * (M : ℝ) ^ (p_M - 1) * (Real.log T)⁻¹ * (T : ℝ) ^ ψ ≤
      regretInflation d M T β L cLow cHigh δ₀ D₀ K pol := by
  have hD₀_pos : 0 < D₀ := lt_of_lt_of_le
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos (bumpConst_pos β hL) _)) hD₀
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  let P_S : Measure (∀ m : Fin M, Finset (Fin (S_lay.numCells m))) :=
    Measure.pi fun m ↦ ProbabilityTheory.uniformPowersetCardMeasure (S_lay.numCells m) (s m)
  let N_σ : ℕ := Fintype.card (∀ m : Fin M, Fin (S_lay.numCells m) → Bool)
  have hN_pos : (0 : ℝ) < N_σ := Nat.cast_pos.mpr Fintype.card_pos
  let supR := sSup ((fun P ↦ expectedRegret P pol) '' envClass d β L cLow cHigh δ₀ D₀ (α iStar))
  have hbdd_sup := sSup_expectedRegret_bddAbove β L cLow cHigh δ₀ D₀ (α iStar) pol
  let TSet : Finset (Fin T) :=
    Finset.univ.filter fun t : Fin T ↦ cut iStar.val ≤ t.val ∧ t.val < cut (iStar.val + 1)
  let A : ℝ := S_lay.stripeDelta β L iStar * ((cut (iStar.val + 1) - cut iStar.val : ℕ) : ℝ) *
    (s iStar : ℝ) * S_lay.cellWidth iStar ^ d
  have hA_nn : 0 ≤ A := mul_nonneg (mul_nonneg (mul_nonneg (S_lay.stripeDelta_pos β hL iStar).le
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (pow_nonneg (S_lay.cellWidth_pos iStar).le d)
  let tvRad : ℝ := √((cut iStar.val : ℝ) * S_lay.cellWidth iStar ^ (2 * β + (d : ℝ)))
  let Fbad : (∀ m : Fin M, Finset (Fin (S_lay.numCells m))) →
      (∀ m : Fin M, Fin (S_lay.numCells m) → Bool) → ℝ := fun S σ ↦
    ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦
      roundLaw (S_lay.hardBandit hβ0 hL S σ iStar))).real
      {p | badBatchEvent cut iStar (runPolicy pol p.1 p.2).1}
  have hmem_valid (S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)))
      (hS : ∀ m : Fin M, (S m).card = s m)
      (σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool) :
      S_lay.hardBandit hβ0 hL S σ iStar ∈ envClass d β L cLow cHigh δ₀ D₀ (α iStar) := by
    by_cases hi0 : iStar.val = 0
    · refine envClass_top_subset (α iStar) (mem_envClass_iff.mpr ?_)
      rw [S_lay.hardBandit_covariateLaw]
      refine ⟨hbdd, S_lay.isHolderSmooth_hardBandit hβ0 hβ1 hL S σ iStar,
        S_lay.hasMargin_hardBandit_top hβ0 hL hδ₀ hD₀_pos S σ iStar fun m hm _ ↦ ?_⟩
      rw [show m = ⟨0, by omega⟩ from
        Fin.ext (Nat.eq_zero_of_le_zero (by have := Fin.le_def.mp hm; omega))]; exact hgap0
    · let α' : Fin M → ℝ≥0∞ := fun m ↦ if m.val = 0 then ⊤ else α m
      have hα'_eq (m : Fin M) (hm : 1 ≤ m.val) : α' m = α m := ite_eq_right_iff.mpr (by omega)
      rw [← hα'_eq iStar (Nat.pos_of_ne_zero hi0)]
      exact S_lay.hardBandit_mem_envClass (by omega) hβ0 hβ1 hL hbdd hδ₀ hgap0 hD₀ α'
        (by simp [α']) (fun m hm1 ↦ hα'_eq m hm1 ▸ hα_sub m hm1)
        (fun m₁ m₂ hm1 hle ↦ by
          rw [hα'_eq m₁ hm1, hα'_eq m₂ (hm1.trans (Fin.le_def.mp hle))]
          exact hα_anti m₁ m₂ hm1 hle)
        hw_geom S (fun m hm1 ↦ by rw [hS m, hα'_eq m hm1]; exact hcard m hm1) σ iStar
  have hS_bound (S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m))) :
      P_S.real {S} * ((1 / 2 : ℝ) * A * ((N_σ : ℝ)⁻¹ * ∑ σ, Fbad S σ - tvRad)) ≤
        P_S.real {S} * supR := by
    by_cases hS : ∀ m : Fin M, (S m).card = s m
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      let regTerm : (∀ m : Fin M, Fin (S_lay.numCells m) → Bool) →
          Fin T → Fin (S_lay.numCells iStar) → ℝ := fun σ t j ↦
        ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦
          roundLaw (S_lay.hardBandit hβ0 hL S σ iStar))).real
          {p | (p.2 t).1 ∈ S_lay.microBall iStar j ∧
            ((runPolicy pol p.1 p.2).2 t).2.1 ≠ σ iStar j ∧
            badBatchEvent cut iStar (runPolicy pol p.1 p.2).1}
      have hpair (t : Fin T) (ht : t ∈ TSet) (j : Fin (S_lay.numCells iStar)) :
          S_lay.cellWidth iStar ^ d * ((∑ σ, Fbad S σ) - (N_σ : ℝ) * tvRad) ≤
            2 * ∑ σ, regTerm σ t j := by
        have ht_bnd := (Finset.mem_filter.mp ht).2
        have havg := sum_sign_avg_sigma S_lay.numCells iStar j (fun σ ↦ regTerm σ t j)
        have hpt (σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool) :
            S_lay.cellWidth iStar ^ d * ((1 / 2 : ℝ) *
                (Fbad S (Function.update σ iStar (Function.update (σ iStar) j true)) +
                  Fbad S (Function.update σ iStar (Function.update (σ iStar) j false))) - tvRad) ≤
              regTerm (Function.update σ iStar (Function.update (σ iStar) j false)) t j +
              regTerm (Function.update σ iStar (Function.update (σ iStar) j true)) t j := by
          have hlc := oracle_step3_leCam_microBall_lower_bound hMT S_lay hβ0 hL S σ iStar iStar
            pol hcut0 hcutM hcut_mono iStar j ht_bnd.1 ht_bnd.2
          dsimp only at hlc; dsimp only [Fbad, regTerm, tvRad]; simp only [Function.update_self]
          conv_rhs => rw [add_comm]
          exact hlc
        have hsum_lhs : (∑ _σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool,
              S_lay.cellWidth iStar ^ d * ((1 / 2 : ℝ) *
                (Fbad S (Function.update _σ iStar (Function.update (_σ iStar) j true)) +
                  Fbad S (Function.update _σ iStar (Function.update (_σ iStar) j false))) -
                tvRad)) = S_lay.cellWidth iStar ^ d * ((∑ σ, Fbad S σ) - (N_σ : ℝ) * tvRad) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_congr rfl fun _ _ ↦ add_comm _ _,
            ← sum_sign_avg_sigma S_lay.numCells iStar j (Fbad S),
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; congr 1; ring
        linarith [Finset.sum_le_sum (s := Finset.univ) fun σ _ ↦ hpt σ]
      have hreg_σ (σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool) :
          S_lay.stripeDelta β L iStar * ∑ t ∈ TSet, ∑ j ∈ S iStar, regTerm σ t j ≤ supR :=
        (hardBandit_regret_ge_microBalls S_lay hβ0 hL S σ iStar pol iStar le_rfl TSet
          (fun t j ↦ {p | (p.2 t).1 ∈ S_lay.microBall iStar j ∧
            ((runPolicy pol p.1 p.2).2 t).2.1 ≠ σ iStar j ∧
            badBatchEvent cut iStar (runPolicy pol p.1 p.2).1})
          (fun t _ j _ ↦ measurableSet_badMicroBallEvent S_lay pol cut iStar t j (σ iStar j))
          (fun _ _ _ _ _ hp ↦ ⟨hp.1, hp.2.1⟩)).trans
          (le_csSup hbdd_sup ⟨_, hmem_valid S hS σ, rfl⟩)
      have hsum_double : (1 / 2 : ℝ) * (S_lay.stripeDelta β L iStar * (TSet.card : ℝ) *
            ((S iStar).card : ℝ) * S_lay.cellWidth iStar ^ d) *
            ((∑ σ, Fbad S σ) - (N_σ : ℝ) * tvRad) ≤ (N_σ : ℝ) * supR := by
        calc (1 / 2 : ℝ) * (S_lay.stripeDelta β L iStar * (TSet.card : ℝ) * ((S iStar).card : ℝ) *
              S_lay.cellWidth iStar ^ d) * ((∑ σ, Fbad S σ) - (N_σ : ℝ) * tvRad)
            = S_lay.stripeDelta β L iStar * (1 / 2 : ℝ) * ∑ _t ∈ TSet, ∑ _j ∈ S iStar,
                (S_lay.cellWidth iStar ^ d * ((∑ σ, Fbad S σ) - (N_σ : ℝ) * tvRad)) := by
              simp only [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ S_lay.stripeDelta β L iStar * (1 / 2 : ℝ) * ∑ t ∈ TSet, ∑ j ∈ S iStar,
                (2 * ∑ σ, regTerm σ t j) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun j _ ↦ hpair t ht j)
                (by have := S_lay.stripeDelta_pos β hL iStar; positivity)
          _ = ∑ σ, (S_lay.stripeDelta β L iStar * ∑ t ∈ TSet, ∑ j ∈ S iStar, regTerm σ t j) := by
              simp_rw [← Finset.mul_sum]
              rw [(Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm]
              simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ ∑ _σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool, supR :=
              Finset.sum_le_sum fun σ _ ↦ hreg_σ σ
          _ = (N_σ : ℝ) * supR := by simp [N_σ]
      have hdiv := mul_le_mul_of_nonneg_left hsum_double (inv_nonneg.mpr hN_pos.le)
      rw [tSet_card_eq hcut_mono hcutM iStar, hS iStar] at hdiv
      have hLHS_eq : (N_σ : ℝ)⁻¹ * ((1 / 2 : ℝ) * A * ((∑ σ, Fbad S σ) - (N_σ : ℝ) * tvRad)) =
          (1 / 2 : ℝ) * A * ((N_σ : ℝ)⁻¹ * ∑ σ, Fbad S σ - tvRad) := by field_simp [hN_pos.ne']
      linarith [show (N_σ : ℝ)⁻¹ * ((N_σ : ℝ) * supR) = supR by field_simp [hN_pos.ne']]
    · rw [pi_uniformPowersetCardMeasure_real_singleton_eq_zero S_lay.numCells s hS,
        zero_mul, zero_mul]
  have hsum_PS : ∑ S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)), P_S.real {S} = 1 :=
    sum_pi_uniformPowersetCardMeasure_real_singleton S_lay.numCells s hs_le
  have hsup_ge : (c_bad / 4) * A ≤ supR := by
    have hsum_all := Finset.sum_le_sum (s := Finset.univ) fun S _ ↦ hS_bound S
    have hLHS_sum : (∑ S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)),
          P_S.real {S} * ((1 / 2 : ℝ) * A * ((N_σ : ℝ)⁻¹ * ∑ σ, Fbad S σ - tvRad))) =
        (1 / 2 : ℝ) * A * ((mixFullLaw S_lay hβ0 hL s iStar T).real
          {p | badBatchEvent cut iStar (runPolicy pol p.1 p.2).1} - tvRad) := by
      simp_rw [mul_sub, mul_left_comm (P_S.real _) ((1 / 2 : ℝ) * A), Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, hsum_PS, one_mul]
      rw [← mixFullLaw_real_eq_sum S_lay hβ0 hL s hs_le iStar
        (measurableSet_badBatchEvent pol cut iStar)]
    have hRHS_sum : (∑ S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)), P_S.real {S} * supR) =
        supR := by rw [← Finset.sum_mul, hsum_PS, one_mul]
    have hdiff : c_bad / 2 ≤ (mixFullLaw S_lay hβ0 hL s iStar T).real
        {p | badBatchEvent cut iStar (runPolicy pol p.1 p.2).1} - tvRad := by
      dsimp [tvRad] at *; linarith
    have h1 : (1 / 2 : ℝ) * A * (c_bad / 2) ≤ (1 / 2 : ℝ) * A *
        ((mixFullLaw S_lay hβ0 hL s iStar T).real
          {p | badBatchEvent cut iStar (runPolicy pol p.1 p.2).1} - tvRad) :=
      mul_le_mul_of_nonneg_left hdiff (by positivity)
    linarith
  have hor_pos : 0 < oracleRegret d M T β L cLow cHigh δ₀ D₀ (α iStar) := by
    linarith [one_half_le_oracleRegret hd (by omega) hMT hβ0 hβ1 hL hcLow_pos hcLow hcHigh hδ₀
      hD₀_pos (α iStar)]
  let den := c₂ * (M : ℝ) * Real.log T * (T : ℝ) ^ oracleExponent d M β (α iStar)
  have hden_pos : 0 < den := by positivity
  have hdiv_ge : (c_bad / 4) * A / den ≤
      supR / oracleRegret d M T β L cLow cHigh δ₀ D₀ (α iStar) :=
    (div_le_div_of_nonneg_right hsup_ge hden_pos.le).trans
      (div_le_div_of_nonneg_left ((mul_nonneg (by positivity) hA_nn).trans hsup_ge) hor_pos
        horacle)
  have hLHS_ge : (c_bad * c_num / (4 * c₂)) * (M : ℝ) ^ (p_M - 1) * (Real.log T)⁻¹ *
        (T : ℝ) ^ ψ ≤ (c_bad / 4) * A / den := by
    have hmul := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hStripe (by positivity : 0 ≤ c_bad / 4)) hden_pos.le
    refine le_trans (le_of_eq ?_) hmul; dsimp [den, A]
    rw [Real.rpow_add hT_pos, sub_eq_add_neg, Real.rpow_add hM_pos, Real.rpow_neg_one]
    field_simp [hc₂_pos.ne', hM_pos.ne', hlog_pos.ne', (Real.rpow_pos_of_pos hT_pos _).ne']
  rw [regretInflation_def]
  exact hLHS_ge.trans (hdiv_ge.trans (le_csSup (bddAbove_regretInflation hd (by omega) hMT hβ0
    hβ1 hL hcLow_pos hcLow hcHigh hδ₀ hD₀_pos K pol) ⟨α iStar, hα_K, rfl⟩))

private lemma stripe_lower_zero {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β L : ℝ} (hβ0 : 0 < β)
    (hL : 0 < L) (hHor : LowerHorizonCond d M T β) {iStar : Fin M} (hi0 : iStar.val = 0) :
    let S_lay := lowerStripeLayout d M T hd hM β
    let s := lowerSubsetCard d M T β S_lay; let cut := lowerCut d M T β
    let c_num : ℝ := (1 / 4 : ℝ) * bumpConst β L * (32 : ℝ) ^ (-(2 * β + (d : ℝ)))
    c_num * (M : ℝ) ^ (-6 : ℝ) *
        (T : ℝ) ^ (optExpStd d M β + oracleExponent d M β (optAlphaSeq d M β iStar)) ≤
      S_lay.stripeDelta β L iStar * ((cut (iStar.val + 1) - cut iStar.val : ℕ) : ℝ) *
        (s iStar : ℝ) * S_lay.cellWidth iStar ^ d := by
  intro S_lay s cut c_num
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hT_pos : (0 : ℝ) < T := by nlinarith [four_mul_sq_le_of_lowerHorizonCond hd hM hβ0 hHor]
  rw [show iStar = ⟨0, by omega⟩ from Fin.ext hi0, optAlphaSeq_zero, oracleExponent_top, add_zero]
  have hcut_lb : (1 / 2 : ℝ) * (T : ℝ) ^ optExpStd d M β ≤
      ((cut ((⟨0, by omega⟩ : Fin M).val + 1) - cut (⟨0, by omega⟩ : Fin M).val : ℕ) : ℝ) := by
    have h0 := half_rpow_le_lowerCut_sub hd hM hβ0 hHor (k := 0) (by omega)
    rw [zero_add, uExt_optGridStd_one hd hM hβ0, lowerCut_zero, Nat.sub_zero] at h0
    dsimp only [cut]; rw [zero_add, lowerCut_zero, Nat.sub_zero]; exact h0
  have hw0 : S_lay.cellWidth ⟨0, by omega⟩ = 1 / 2 := by
    rw [StripeLayout.cellWidth_def]
    simp [S_lay, lowerStripeLayout_def, splitStripeSpec_invWidth, splitStripeSpec_subdiv]
  have hs_mul : (s ⟨0, by omega⟩ : ℝ) * S_lay.cellWidth ⟨0, by omega⟩ ^ d = 1 / 2 := by
    rw [show s ⟨0, by omega⟩ = S_lay.numCells ⟨0, by omega⟩ by simp [s, lowerSubsetCard_def],
      S_lay.numCells_mul_cellWidth_pow ⟨0, by omega⟩]
    simp [S_lay, lowerStripeLayout_def, splitStripeSpec_invWidth]
  have hdel0 : S_lay.stripeDelta β L ⟨0, by omega⟩ = bumpConst β L * (2 : ℝ) ^ (-β) := by
    rw [StripeLayout.stripeDelta_def, hw0, one_div, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num)]
  have hbump_nn := (bumpConst_pos β hL).le
  have h32_le : (32 : ℝ) ^ (-(2 * β + (d : ℝ))) ≤ (2 : ℝ) ^ (-β) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num)]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans
        (Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)))
  have hc_le : c_num * (M : ℝ) ^ (-6 : ℝ) ≤ (1 / 4 : ℝ) * bumpConst β L * (2 : ℝ) ^ (-β) := by
    have hM6 : (M : ℝ) ^ (-6 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1 (by norm_num)
    dsimp [c_num]
    calc (1 / 4 : ℝ) * bumpConst β L * (32 : ℝ) ^ (-(2 * β + (d : ℝ))) * (M : ℝ) ^ (-6 : ℝ)
        ≤ (1 / 4 : ℝ) * bumpConst β L * (2 : ℝ) ^ (-β) * 1 := by gcongr
      _ = _ := mul_one _
  calc c_num * (M : ℝ) ^ (-6 : ℝ) * (T : ℝ) ^ optExpStd d M β
      ≤ ((1 / 4 : ℝ) * bumpConst β L * (2 : ℝ) ^ (-β)) * (T : ℝ) ^ optExpStd d M β :=
        mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg hT_pos.le _)
    _ = (bumpConst β L * (2 : ℝ) ^ (-β)) * ((1 / 2 : ℝ) * (T : ℝ) ^ optExpStd d M β) *
          (1 / 2 : ℝ) := by ring
    _ ≤ S_lay.stripeDelta β L ⟨0, by omega⟩ *
          ((cut ((⟨0, by omega⟩ : Fin M).val + 1) - cut (⟨0, by omega⟩ : Fin M).val : ℕ) : ℝ) *
          ((s ⟨0, by omega⟩ : ℝ) * S_lay.cellWidth ⟨0, by omega⟩ ^ d) := by
        rw [hdel0, hs_mul]; gcongr
    _ = _ := by ring

private lemma stripe_lower_pos {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β L : ℝ} (hβ0 : 0 < β)
    (hL : 0 < L) (hHor : LowerHorizonCond d M T β) {iStar : Fin M} (hi1 : 1 ≤ iStar.val) :
    let S_lay := lowerStripeLayout d M T hd hM β
    let s := lowerSubsetCard d M T β S_lay; let cut := lowerCut d M T β
    let c_num : ℝ := (1 / 4 : ℝ) * bumpConst β L * (32 : ℝ) ^ (-(2 * β + (d : ℝ)))
    c_num * (M : ℝ) ^ (-6 : ℝ) *
        (T : ℝ) ^ (optExpStd d M β + oracleExponent d M β (optAlphaSeq d M β iStar)) ≤
      S_lay.stripeDelta β L iStar * ((cut (iStar.val + 1) - cut iStar.val : ℕ) : ℝ) *
        (s iStar : ℝ) * S_lay.cellWidth iStar ^ d := by
  intro S_lay s cut c_num
  have hD_pos : 0 < 2 * β + (d : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hT_pos : (0 : ℝ) < T := by nlinarith [four_mul_sq_le_of_lowerHorizonCond hd hM hβ0 hHor]
  let γ := optGammaSeq d M β iStar
  obtain ⟨hγ_pos, hγ_lt1⟩ := gammaInterval_subset_Ioo hd hβ0
    (optGammaSeq_mem_gammaInterval hd (by omega) hβ0 iStar)
  have hprops := (optAlphaSeq_properties hd hM hβ0).2.2.1 iStar hi1
  have hexp_eq : optExpStd d M β + oracleExponent d M β (optAlphaSeq d M β iStar) =
      uExt M (optGridStd d M β) (iStar.val + 1) - γ * uExt M (optGridStd d M β) iStar.val := by
    rw [oracleExponent_def, ite_eq_right_iff.mpr fun h ↦
      absurd h (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hprops.1), hprops.2]
    linarith [uExt_optGridStd_succ_eq_eval_optGammaSeq hd hM hβ0 hi1]
  have hcut_lb : (1 / 2 : ℝ) * (T : ℝ) ^ uExt M (optGridStd d M β) (iStar.val + 1) ≤
      ((cut (iStar.val + 1) - cut iStar.val : ℕ) : ℝ) :=
    half_rpow_le_lowerCut_sub hd hM hβ0 hHor iStar.isLt
  have hw_pos := S_lay.cellWidth_pos iStar
  have hs_lb : (2 * (M : ℝ))⁻¹ *
        (S_lay.cellWidth iStar)⁻¹ ^ ((d : ℝ) - (optAlphaSeq d M β iStar).toReal * β) ≤
      (s iStar : ℝ) := by
    dsimp [s, S_lay]; rw [lowerSubsetCard_eq_ceil hd hM hβ0 hi1]; exact Nat.le_ceil _
  have hw_exp : S_lay.cellWidth iStar ^ β *
        (S_lay.cellWidth iStar)⁻¹ ^ ((d : ℝ) - (optAlphaSeq d M β iStar).toReal * β) *
        S_lay.cellWidth iStar ^ d = S_lay.cellWidth iStar ^ (γ * (2 * β + (d : ℝ))) := by
    rw [Real.inv_rpow hw_pos.le, ← Real.rpow_neg hw_pos.le, ← Real.rpow_natCast _ d,
      ← Real.rpow_add hw_pos, ← Real.rpow_add hw_pos]
    congr 1; have hbg := hprops.2; dsimp [γ] at hbg ⊢
    rw [← hbg, batchGamma_def]; field_simp [hD_pos.ne']; ring
  have hA_pos : 0 < lowerTargetInvWidth d M T β iStar := by
    rw [lowerTargetInvWidth_def]; positivity
  have hw_lb : (2 * lowerTargetInvWidth d M T β iStar)⁻¹ ≤ S_lay.cellWidth iStar := by
    rw [← inv_inv (S_lay.cellWidth iStar)]
    exact inv_anti₀ (inv_pos.mpr hw_pos)
      (invCellWidth_le_two_mul_lowerTargetInvWidth hd hM hβ0 hHor hi1)
  have hTu_pos : 0 < (T : ℝ) ^ uExt M (optGridStd d M β) iStar.val :=
    Real.rpow_pos_of_pos hT_pos _
  have hpow_lb : (32 : ℝ) ^ (-(2 * β + (d : ℝ))) * (M : ℝ) ^ (-5 : ℝ) *
        (T : ℝ) ^ (-(γ * uExt M (optGridStd d M β) iStar.val)) ≤
      S_lay.cellWidth iStar ^ (γ * (2 * β + (d : ℝ))) := by
    have hpow := Real.rpow_le_rpow (by positivity) hw_lb
      (by positivity : 0 ≤ γ * (2 * β + (d : ℝ)))
    have h2A : 2 * lowerTargetInvWidth d M T β iStar =
        32 * ((M : ℝ) ^ 5 * (T : ℝ) ^ uExt M (optGridStd d M β) iStar.val) ^
          (1 / (2 * β + (d : ℝ))) := by rw [lowerTargetInvWidth_def]; ring
    rw [h2A, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
      show (1 / (2 * β + (d : ℝ))) * -(γ * (2 * β + (d : ℝ))) = -γ by field_simp [hD_pos.ne'],
      Real.mul_rpow (by positivity) hTu_pos.le, ← Real.rpow_natCast (M : ℝ) 5,
      ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul hT_pos.le, ← mul_assoc] at hpow
    have h32_le : (32 : ℝ) ^ (-(2 * β + (d : ℝ))) ≤ (32 : ℝ) ^ (-(γ * (2 * β + (d : ℝ)))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have hM5_le : (M : ℝ) ^ (-5 : ℝ) ≤ (M : ℝ) ^ ((5 : ℕ) * -γ) :=
      Real.rpow_le_rpow_of_exponent_le hM1 (by push_cast; nlinarith)
    calc (32 : ℝ) ^ (-(2 * β + (d : ℝ))) * (M : ℝ) ^ (-5 : ℝ) *
          (T : ℝ) ^ (-(γ * uExt M (optGridStd d M β) iStar.val))
        = (32 : ℝ) ^ (-(2 * β + (d : ℝ))) * (M : ℝ) ^ (-5 : ℝ) *
            (T : ℝ) ^ (uExt M (optGridStd d M β) iStar.val * -γ) := by congr 2; ring
      _ ≤ (32 : ℝ) ^ (-(γ * (2 * β + (d : ℝ)))) * (M : ℝ) ^ ((5 : ℕ) * -γ) *
            (T : ℝ) ^ (uExt M (optGridStd d M β) iStar.val * -γ) := by gcongr
      _ ≤ _ := hpow
  have hbump_nn := (bumpConst_pos β hL).le
  calc c_num * (M : ℝ) ^ (-6 : ℝ) *
        (T : ℝ) ^ (optExpStd d M β + oracleExponent d M β (optAlphaSeq d M β iStar))
      = bumpConst β L * ((1 / 2 : ℝ) * (T : ℝ) ^ uExt M (optGridStd d M β) (iStar.val + 1)) *
          (2 * (M : ℝ))⁻¹ * ((32 : ℝ) ^ (-(2 * β + (d : ℝ))) * (M : ℝ) ^ (-5 : ℝ) *
            (T : ℝ) ^ (-(γ * uExt M (optGridStd d M β) iStar.val))) := by
        dsimp [c_num]
        rw [show (-6 : ℝ) = -1 + -5 by norm_num, Real.rpow_add hM_pos, Real.rpow_neg_one,
          hexp_eq, sub_eq_add_neg, Real.rpow_add hT_pos]; ring
    _ ≤ bumpConst β L * ((1 / 2 : ℝ) * (T : ℝ) ^ uExt M (optGridStd d M β) (iStar.val + 1)) *
          (2 * (M : ℝ))⁻¹ * S_lay.cellWidth iStar ^ (γ * (2 * β + (d : ℝ))) := by gcongr
    _ = (bumpConst β L * S_lay.cellWidth iStar ^ β) *
          ((1 / 2 : ℝ) * (T : ℝ) ^ uExt M (optGridStd d M β) (iStar.val + 1)) *
          ((2 * (M : ℝ))⁻¹ *
            (S_lay.cellWidth iStar)⁻¹ ^ ((d : ℝ) - (optAlphaSeq d M β iStar).toReal * β)) *
          S_lay.cellWidth iStar ^ d := by rw [← hw_exp]; ring
    _ ≤ S_lay.stripeDelta β L iStar * ((cut (iStar.val + 1) - cut iStar.val : ℕ) : ℝ) *
          (s iStar : ℝ) * S_lay.cellWidth iStar ^ d := by rw [S_lay.stripeDelta_def]; gcongr

/-- **Theorem 1 (lower bound)** (`main.tex:525–542`): standard-domain minimax regret-inflation lower
bound. For any `1 ≤ d`, `0 < β ≤ 1`, `0 < L`, `0 < cLow ≤ (1/4)^d`, `4^d ≤ cHigh`,
`0 < δ₀ < min(1, D_φ 2^{-β})`, and `3 D_φ^{-d/β} ≤ D₀`, there exists `c₁ > 0` such that every
`M`-batch policy with `2 ≤ M ≤ T` satisfies
`c₁ M^{-8} (log T)⁻¹ T^{ψ_M^\star} ≤ RI(K_std, π)`. -/
theorem thm_main_lower {d : ℕ} (hd : 1 ≤ d) {β L cLow cHigh δ₀ D₀ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hδ₀_gap : δ₀ < bumpConst β L * (2 : ℝ) ^ (-β))
    (hD₀ : (3 : ℝ) * bumpConst β L ^ (-(d : ℝ) / β) ≤ D₀) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ (M T : ℕ) (pol : BatchedPolicy d M T), 2 ≤ M → M ≤ T → 2 ≤ T →
        c₁ * (M : ℝ) ^ (-8 : ℝ) * (Real.log T)⁻¹ * (T : ℝ) ^ optExpStd d M β ≤
          regretInflation d M T β L cLow cHigh δ₀ D₀ (marginKnowledgeSet d β) pol := by
  have hD₀_pos : 0 < D₀ := lt_of_lt_of_le
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos (bumpConst_pos β hL) _)) hD₀
  obtain ⟨c₀, hc₀_pos, hsmall⟩ := small_T_or_singleton_lower_bound hd hβ0 hβ1 hL hcLow_pos hcLow
    hcHigh hδ₀ hD₀_pos
  obtain ⟨_, c₂, _, hc₂_pos, horacle_all⟩ := proposition_oracle_rate hd hβ0 hβ1 hL hcLow_pos
    hcLow hcHigh hδ₀ hδ₀_gap hD₀
  let c_num : ℝ := (1 / 4 : ℝ) * bumpConst β L * (32 : ℝ) ^ (-(2 * β + (d : ℝ)))
  have hc_num_pos : 0 < c_num := by have := bumpConst_pos β hL; positivity
  let c₁ : ℝ := min c₀ (c_num / (8 * c₂))
  refine ⟨c₁, lt_min hc₀_pos (by positivity), fun M T pol hM hMT hT2 ↦ ?_⟩
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM8_nn : 0 ≤ (M : ℝ) ^ (-8 : ℝ) := Real.rpow_nonneg hM_pos.le _
  have hlogT_nn : 0 ≤ (Real.log T)⁻¹ :=
    inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T)))
  have hTψ_nn : 0 ≤ (T : ℝ) ^ optExpStd d M β := Real.rpow_nonneg (Nat.cast_nonneg T) _
  by_cases hHor : LowerHorizonCond d M T β
  · let S_lay := lowerStripeLayout d M T hd hM β
    let s := lowerSubsetCard d M T β S_lay
    let cut := lowerCut d M T β; let α := optAlphaSeq d M β
    obtain ⟨iStar, hbad⟩ := lemma_exist_i hd hM hβ0 hβ1 hL hHor pol
    have hprops := optAlphaSeq_properties hd hM hβ0
    have hα_sub : ∀ m : Fin M, 1 ≤ m.val → α m ≠ ⊤ ∧ (α m).toReal ≤ (d : ℝ) / β := fun m hm ↦ by
      have hle := (hprops.2.2.1 m hm).1
      exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle, by
        simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ (d : ℝ) / β)] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hle⟩
    have hbdd : HasBoundedDensity S_lay.hardCovariateLaw cLow cHigh := by
      dsimp only [S_lay]; rw [lowerStripeLayout_def]
      exact hasBoundedDensity_splitStripeSpec hd hM (lowerSubdiv d M T β)
        (one_le_lowerSubdiv d M T β) hcLow_pos hcLow hcHigh
    have hgap0 : δ₀ < S_lay.stripeDelta β L ⟨0, by omega⟩ := by
      rw [StripeLayout.stripeDelta_def, StripeLayout.cellWidth_def]
      simpa [S_lay, lowerStripeLayout_def, splitStripeSpec_invWidth, splitStripeSpec_subdiv,
        one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] using hδ₀_gap
    have hw_geom : ∀ m₁ m₂ : Fin M, 1 ≤ m₁.val → m₁.val < m₂.val →
        2 * S_lay.cellWidth m₂ ≤ S_lay.cellWidth m₁ := fun m₁ m₂ hm₁ hlt ↦ by
      rw [StripeLayout.cellWidth_def, StripeLayout.cellWidth_def]
      simp only [S_lay, lowerStripeLayout_def, splitStripeSpec_invWidth, splitStripeSpec_subdiv,
        show m₁.val ≠ 0 by omega, show m₂.val ≠ 0 by omega, ↓reduceIte]
      have hpos (m : Fin M) : (0 : ℝ) < (2 * (M - 1) * lowerSubdiv d M T β m : ℕ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (by omega) (one_le_lowerSubdiv d M T β m))
      rw [show 2 * ((2 * (M - 1) * lowerSubdiv d M T β m₂ : ℕ) : ℝ)⁻¹ =
          (((2 * (M - 1) * lowerSubdiv d M T β m₂ : ℕ) : ℝ) / 2)⁻¹ by field_simp,
        inv_le_inv₀ (div_pos (hpos m₂) (by norm_num)) (hpos m₁)]
      linarith [show (2 : ℝ) * (2 * (M - 1) * lowerSubdiv d M T β m₁ : ℕ) ≤
        (2 * (M - 1) * lowerSubdiv d M T β m₂ : ℕ) from by exact_mod_cast
          (Nat.mul_le_mul_left (2 * (M - 1))
            (two_mul_lowerSubdiv_le hd hM hβ0 hHor m₁ m₂ hm₁ hlt)).trans_eq' (by ring)]
    have hlow := lower_of_mixFullLaw_badBatch hd hM hMT hT2 hβ0 hβ1 hL hcLow_pos hcLow hcHigh hδ₀
      hD₀ (marginKnowledgeSet d β) pol S_lay s cut iStar α (hprops.1 iStar)
      (fun _ _ _ hle ↦ hprops.2.1 hle) hα_sub hbdd hgap0 hw_geom
      (lowerSubsetCard_le_numCells d M T β S_lay)
      (fun m hm ↦ lowerSubsetCard_le_formula hM β S_lay hm)
      (lowerCut_zero d M T β) (lowerCut_M (by omega) β) (monotone_lowerCut hd hM hβ0 hHor)
      (by positivity : 0 < 1 / (2 * (M : ℝ))) hbad
      ((sqrt_lowerCut_mul_cellWidth_pow_le hd hM hβ0 hHor iStar).trans_eq (by ring)) hc₂_pos
      (horacle_all M T (α iStar) hM hMT hT2 (hprops.1 iStar)).2
      ((Nat.eq_zero_or_pos iStar.val).elim (stripe_lower_zero hd hM hβ0 hL hHor)
        (stripe_lower_pos hd hM hβ0 hL hHor))
    have hconst_eq : (1 / (2 * (M : ℝ)) * c_num / (4 * c₂)) * (M : ℝ) ^ (-6 - 1 : ℝ) =
        c_num / (8 * c₂) * (M : ℝ) ^ (-8 : ℝ) := by
      rw [show (-8 : ℝ) = -1 + (-6 - 1) by norm_num, Real.rpow_add hM_pos, Real.rpow_neg_one]
      ring
    rw [hconst_eq] at hlow
    exact le_trans (by gcongr; exact min_le_right _ _) hlow
  · rw [lowerHorizonCond_def, not_le, optExpStd_def] at hHor
    have hlow := hsmall M T (marginKnowledgeSet d β) pol hM hMT hT2
      (nonempty_marginKnowledgeSet d β) (isCompact_marginKnowledgeSet d β) Subset.rfl
      (Or.inr hHor)
    rw [← optExpStd_def] at hlow
    exact le_trans (by gcongr; exact min_le_left _ _) hlow

end MainLowerBound

end Papers.arxiv_2511_03708
