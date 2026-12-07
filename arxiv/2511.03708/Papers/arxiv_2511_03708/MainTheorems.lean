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

public import Papers.arxiv_2511_03708.LowerBound.RegretLowerBound
public import Papers.arxiv_2511_03708.Algorithm.UpperBound

/-!
# Main Regret Inflation Characterization and Phase Transition

Establishes the two main theorems over the full margin knowledge set `[0, d / β] ∪ {∞}` from
Sections 3.2 and 3.4 of `arXiv:2511.03708v2`:

1. `thm_main`: tight characterization of the optimal regret inflation
   `c₁ M^{-8} (log T)^{-1} T^{ψ_M^\star} ≤ RI(Γ, π)` (lower bound for every `M`-batch policy) and
   `RI(Γ̂, π̂) ≤ c₂ M^5 (log T) T^{ψ_M^\star}` (upper bound achieved by `RoBIN`).
2. `corollary_log_log_T` (`Section 3.4` Corollary): whenever `M ≥ c₁ log log T` (`M ≤ T`, `3 ≤ T`),
   adaptive `RoBIN` achieves polylogarithmic regret inflation
   `RI(Γ̂, π̂) ≤ C (log log T)^5 log T`.

## Main declarations

- `Papers.arxiv_2511_03708.thm_main`
- `Papers.arxiv_2511_03708.corollary_log_log_T`

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):
- Section 3.2 (`Theorem 1`, lines 525–542): sharp characterization of `RI(Γ, π)`.
- Section 3.4 (`Corollary 1`, lines 602–608): `O((log log T)^5 log T)` regret inflation once
  `M ≥ c₁ log log T`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_03708

/-! ### Main theorem -/

section MainTheorem

/-- **Theorem 1** (`main.tex:525–542`): tight two-sided non-asymptotic characterization of optimal
regret inflation over `marginKnowledgeSet d β = [0, d / β] ∪ {∞}`, combining `thm_main_lower` and
`thm_c_ratio_upper` (`RoBIN`). -/
theorem thm_main {d : ℕ} (hd : 1 ≤ d) {β L cLow cHigh δ₀ D₀ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hδ₀_gap : δ₀ < bumpConst β L * (2 : ℝ) ^ (-β))
    (hD₀ : (3 : ℝ) * bumpConst β L ^ (-(d : ℝ) / β) ≤ D₀) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (M T : ℕ), 2 ≤ M → M ≤ T → 2 ≤ T →
        (∀ pol : BatchedPolicy d M T,
          c₁ * (M : ℝ) ^ (-8 : ℝ) * (Real.log T)⁻¹ * (T : ℝ) ^ optExpStd d M β ≤
            regretInflation d M T β L cLow cHigh δ₀ D₀ (marginKnowledgeSet d β) pol) ∧
        (∃ pol : BatchedPolicy d M T, pol.IsFixedGrid ∧
          regretInflation d M T β L cLow cHigh δ₀ D₀ (marginKnowledgeSet d β) pol ≤
            c₂ * (M : ℝ) ^ (5 : ℕ) * Real.log T * (T : ℝ) ^ optExpStd d M β) := by
  obtain ⟨c₁, hc1, hlow⟩ := thm_main_lower hd hβ0 hβ1 hL hcLow_pos hcLow hcHigh hδ₀ hδ₀_gap hD₀
  obtain ⟨c₂, hc2, hupp⟩ := thm_c_ratio_upper hd hβ0 hβ1 hL hcLow_pos hcLow hcHigh hδ₀ hδ₀_gap hD₀
  exact ⟨c₁, c₂, hc1, hc2, fun M T hM hMT hT2 ↦
    ⟨fun pol ↦ hlow M T pol hM hMT hT2,
      ⟨rbalgPolicy d M T β L cLow δ₀, hupp M T hM hMT hT2⟩⟩⟩

end MainTheorem

/-! ### Phase-transition corollary (`M ≥ c₁ log log T`) -/

section PhaseTransitionCorollary

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have hb := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 3) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 3, (1 : ℝ) ^ m / (m.factorial : ℝ)) = 5 / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.factorial]
  rw [hsum] at hb
  have hle : Real.exp 1 - 5 / 2 ≤ 2 / 9 := (abs_le.mp hb).2.trans (by norm_num [Nat.factorial])
  linarith

private lemma one_lt_log_three : 1 < Real.log 3 := by
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) exp_one_lt_three

private lemma log_rpow_neg_le {x y c : ℝ} (hx : 1 ≤ x) (hc : 0 ≤ c) (hy : x ≤ y) :
    y ^ (-c) ≤ x ^ (-c) := by
  rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_le_rpow (by linarith) hy hc)

private lemma hFun_sub_one_sub_le (M : ℕ) {γ g : ℝ}
    (hγ0 : 0 ≤ γ) (hγg : γ ≤ g) (hg1 : g ^ M ≤ 1 / 2) :
    hFun M γ - (1 - γ) ≤ 2 * g ^ M := by
  have hg_nn : 0 ≤ g := hγ0.trans hγg
  have hγM_le : γ ^ M ≤ g ^ M := pow_le_pow_left₀ hγ0 hγg M
  have hden : 1 / 2 ≤ 1 - γ ^ M := by linarith
  have hnum : (1 - γ) * γ ^ M ≤ g ^ M := by
    have : 1 - γ ≤ 1 := by linarith
    calc (1 - γ) * γ ^ M ≤ 1 * γ ^ M := mul_le_mul_of_nonneg_right this (pow_nonneg hγ0 M)
      _ = γ ^ M := one_mul _
      _ ≤ g ^ M := hγM_le
  rw [hFun_def]
  have hid : (1 - γ) / (1 - γ ^ M) - (1 - γ) = (1 - γ) * γ ^ M / (1 - γ ^ M) := by
    field_simp [(by linarith : 1 - γ ^ M ≠ 0)]; ring
  rw [hid]
  calc (1 - γ) * γ ^ M / (1 - γ ^ M)
      ≤ g ^ M / (1 / 2) := div_le_div₀ (pow_nonneg hg_nn M) hnum (by norm_num) hden
    _ = 2 * g ^ M := by ring

/-- **Corollary (Section 3.4, `M ≥ c₁ log log T`)**: there exist `c₁, C > 0` independent of `M, T`
such that whenever `3 ≤ T`, `M ≤ T`, and `c₁ log log T ≤ M`, fixed-grid `RoBIN` achieves regret
inflation at most `C (log log T)^5 log T`. -/
theorem corollary_log_log_T {d : ℕ} (hd : 1 ≤ d) {β L cLow cHigh δ₀ D₀ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hδ₀_gap : δ₀ < bumpConst β L * (2 : ℝ) ^ (-β))
    (hD₀ : (3 : ℝ) * bumpConst β L ^ (-(d : ℝ) / β) ≤ D₀) :
    ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧
      ∀ (M T : ℕ), M ≤ T → 3 ≤ T → c₁ * Real.log (Real.log T) ≤ (M : ℝ) →
        ∃ pol : BatchedPolicy d M T, pol.IsFixedGrid ∧
          regretInflation d M T β L cLow cHigh δ₀ D₀ (marginKnowledgeSet d β) pol ≤
            C * (Real.log (Real.log T)) ^ (5 : ℕ) * Real.log T := by
  have hD₀_pos : 0 < D₀ := lt_of_lt_of_le
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos (bumpConst_pos β hL) _)) hD₀
  let g : ℝ := gMax d β
  have hg_pos : 0 < g := (gMin_pos hd hβ0).trans (gMin_lt_gMax_of_pos hd hβ0)
  have hg_lt1 : g < 1 := gMax_lt_one hd hβ0
  have h1g_pos : 0 < 1 - g := sub_pos.mpr hg_lt1
  have hneg_log_g_pos : 0 < -Real.log g := neg_pos.mpr (Real.log_neg hg_pos hg_lt1)
  let L₀ : ℝ := Real.log (Real.log 3)
  let R₀ : ℝ := Real.log 3
  have hR₀_gt1 : 1 < R₀ := one_lt_log_three
  have hL₀_pos : 0 < L₀ := Real.log_pos hR₀_gt1
  let c₁ : ℝ := max (4 / (-Real.log g)) (2 / L₀)
  have hc1_pos : 0 < c₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let T₀ : ℕ := max 3 (Nat.ceil (Real.exp (Real.exp 2)))
  have hT₀_ge3 : 3 ≤ T₀ := le_max_left _ _
  let c_on_fin : ℝ := (1 / 8 : ℝ) * bumpConst β L * (16 : ℝ) ^ (-(2 * β + (d : ℝ)))
  have hc_on_fin_pos : 0 < c_on_fin := by have := bumpConst_pos β hL; positivity
  let c_on : ℝ := min (1 / 2 : ℝ) c_on_fin
  have hc_on_pos : 0 < c_on := lt_min (by norm_num) hc_on_fin_pos
  obtain ⟨c₂, hc2_pos, hrobin⟩ := robin_upper_bound_with_budget hd hβ0 hβ1 hL hcLow_pos hcLow
    hcHigh hδ₀ hD₀_pos
  let E_const : ℝ := (1 / 4 : ℝ) + (c₁ + 2) / (g * (1 - g) ^ 2)
  let C : ℝ := max (2 * (T₀ : ℝ) / (L₀ ^ (5 : ℕ) * R₀))
    ((c₂ / c_on) * (c₁ + 1) * Real.exp E_const)
  refine ⟨c₁, C, hc1_pos, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun M T hMT hT3 hM_cond ↦ ?_⟩
  have hT2 : 2 ≤ T := by omega
  have hlogT_ge_R₀ : R₀ ≤ Real.log T := Real.log_le_log (by norm_num) (by exact_mod_cast hT3)
  have hlogT_gt1 : 1 < Real.log T := lt_of_lt_of_le hR₀_gt1 hlogT_ge_R₀
  have hlogT_pos : 0 < Real.log T := zero_lt_one.trans hlogT_gt1
  have hllT_ge_L₀ : L₀ ≤ Real.log (Real.log T) :=
    Real.log_le_log (zero_lt_one.trans hR₀_gt1) hlogT_ge_R₀
  have hllT_pos : 0 < Real.log (Real.log T) := hL₀_pos.trans_le hllT_ge_L₀
  have hM_real : (2 : ℝ) ≤ (M : ℝ) := by
    calc (2 : ℝ) = (2 / L₀) * L₀ := by field_simp [hL₀_pos.ne']
      _ ≤ c₁ * Real.log (Real.log T) :=
          mul_le_mul (le_max_right _ _) hllT_ge_L₀ hL₀_pos.le hc1_pos.le
      _ ≤ (M : ℝ) := hM_cond
  have hM2 : 2 ≤ M := by exact_mod_cast hM_real
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  by_cases hT_small : T < T₀
  · refine ⟨roBINSmallPolicy β L d M T, isFixedGrid_roBINSmallPolicy β L d M T, ?_⟩
    rw [regretInflation_def]
    refine csSup_le ((nonempty_marginKnowledgeSet d β).image _) ?_
    rintro _ ⟨α, _, rfl⟩; dsimp only
    have hsup := (sSup_expectedRegret_le_T β L cLow cHigh δ₀ D₀ α
      (roBINSmallPolicy β L d M T)).trans (by exact_mod_cast hT_small.le : (T : ℝ) ≤ T₀)
    have hor := one_half_le_oracleRegret hd (by omega) hMT hβ0 hβ1 hL hcLow_pos hcLow hcHigh
      hδ₀ hD₀_pos α
    have hdiv : sSup ((fun P ↦ expectedRegret P (roBINSmallPolicy β L d M T)) ''
        envClass d β L cLow cHigh δ₀ D₀ α) / oracleRegret d M T β L cLow cHigh δ₀ D₀ α ≤
        2 * (T₀ : ℝ) := by
      linarith [div_le_div₀ (Nat.cast_nonneg T₀) hsup (by norm_num : (0 : ℝ) < 1 / 2) hor]
    have hL_pow : L₀ ^ (5 : ℕ) * R₀ ≤ (Real.log (Real.log T)) ^ (5 : ℕ) * Real.log T := by
      gcongr
    have hC1 : 2 * (T₀ : ℝ) / (L₀ ^ (5 : ℕ) * R₀) ≤ C := le_max_left _ _
    calc _ ≤ 2 * (T₀ : ℝ) := hdiv
      _ = (2 * (T₀ : ℝ) / (L₀ ^ (5 : ℕ) * R₀)) * (L₀ ^ (5 : ℕ) * R₀) := by
          field_simp [hL₀_pos.ne', (zero_lt_one.trans hR₀_gt1).ne']
      _ ≤ C * ((Real.log (Real.log T)) ^ (5 : ℕ) * Real.log T) := by gcongr
      _ = C * (Real.log (Real.log T)) ^ (5 : ℕ) * Real.log T := by ring
  · push Not at hT_small
    have hexp2_le_T : Real.exp (Real.exp 2) ≤ (T : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 3 _).trans hT_small)
    have hexp2_le_logT : Real.exp 2 ≤ Real.log T := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp2_le_T
    have h2_le_llT : 2 ≤ Real.log (Real.log T) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hexp2_le_logT
    have h1_le_llT : 1 ≤ Real.log (Real.log T) := by linarith
    have h2_le_logT : 2 ≤ Real.log T := by
      have : (3 : ℝ) < Real.exp 2 := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
      linarith
    let M₁ : ℕ := max 2 (Nat.ceil (c₁ * Real.log (Real.log T)))
    have hM1_ge2 : 2 ≤ M₁ := le_max_left _ _
    have hM1_le_M : M₁ ≤ M := max_le hM2 (Nat.ceil_le.mpr hM_cond)
    have hM1_ge_c1 : c₁ * Real.log (Real.log T) ≤ (M₁ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
    have hM1_le_ub : (M₁ : ℝ) ≤ (c₁ + 1) * Real.log (Real.log T) := by
      have hceil : (Nat.ceil (c₁ * Real.log (Real.log T)) : ℝ) ≤ c₁ * Real.log (Real.log T) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h2_ub : (2 : ℝ) ≤ (c₁ + 1) * Real.log (Real.log T) := by nlinarith
      exact_mod_cast (max_le (by exact_mod_cast h2_ub) (by linarith) :
        (max (2 : ℝ) (Nat.ceil (c₁ * Real.log (Real.log T)) : ℝ)) ≤
          (c₁ + 1) * Real.log (Real.log T))
    have hM1_le_pow5 : (M₁ : ℝ) ≤ (c₁ + 1) * (Real.log (Real.log T)) ^ (5 : ℕ) :=
      hM1_le_ub.trans (mul_le_mul_of_nonneg_left
        (by simpa using pow_le_pow_right₀ h1_le_llT (by norm_num : 1 ≤ 5)) (by positivity))
    have hgM1_le : g ^ M₁ ≤ (Real.log T) ^ (-4 : ℝ) := by
      have hlog_mul : Real.log g * (M₁ : ℝ) ≤ -4 * Real.log (Real.log T) := by
        have h1 : (4 / (-Real.log g)) * Real.log (Real.log T) ≤ (M₁ : ℝ) := by
          calc (4 / (-Real.log g)) * Real.log (Real.log T)
              ≤ c₁ * Real.log (Real.log T) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) hllT_pos.le
            _ ≤ (M₁ : ℝ) := hM1_ge_c1
        have h2 := mul_le_mul_of_nonneg_left h1 hneg_log_g_pos.le
        have hid : -Real.log g * (4 / (-Real.log g) * Real.log (Real.log T)) =
            4 * Real.log (Real.log T) := by
          have hlg_ne : Real.log g ≠ 0 := (Real.log_neg hg_pos hg_lt1).ne
          field_simp [hlg_ne]
        linarith
      calc g ^ M₁ = (g : ℝ) ^ (M₁ : ℝ) := (Real.rpow_natCast g M₁).symm
        _ = Real.exp (Real.log g * (M₁ : ℝ)) := Real.rpow_def_of_pos hg_pos _
        _ ≤ Real.exp (-4 * Real.log (Real.log T)) := Real.exp_le_exp.mpr hlog_mul
        _ = (Real.log T) ^ (-4 : ℝ) := by
            rw [Real.rpow_def_of_pos hlogT_pos]; ring_nf
    have hgM1_half : g ^ M₁ ≤ 1 / 2 := by
      refine hgM1_le.trans ((log_rpow_neg_le (by norm_num) (by norm_num) h2_le_logT).trans ?_)
      norm_num
    have hopt_logT : optExpStd d M₁ β * Real.log T ≤ (c₁ + 2) / (g * (1 - g) ^ 2) := by
      have hu1 := lem_u1_upper_bound hd hM1_ge2 hβ0
      have hll_le_log : Real.log (Real.log T) ≤ Real.log T := by
        linarith [Real.log_le_sub_one_of_pos hlogT_pos]
      have hM1_add1 : (M₁ : ℝ) + 1 ≤ (c₁ + 2) * Real.log T := by
        calc (M₁ : ℝ) + 1 ≤ (c₁ + 1) * Real.log (Real.log T) + 1 := by linarith
          _ ≤ (c₁ + 1) * Real.log T + Real.log T := by
              nlinarith [hc1_pos, h2_le_logT, hll_le_log]
          _ = (c₁ + 2) * Real.log T := by ring
      have hg_sub1 : g ^ (M₁ - 1) ≤ (Real.log T) ^ (-4 : ℝ) / g := by
        rw [le_div_iff₀ hg_pos]
        have hpow : g ^ (M₁ - 1) * g = g ^ M₁ := by
          conv_rhs => rw [show M₁ = (M₁ - 1) + 1 by omega, pow_succ]
        linarith [hpow]
      have hT_pow2 : (Real.log T) ^ (-4 : ℝ) * ((Real.log T) * Real.log T) =
          (Real.log T) ^ (-2 : ℝ) := by
        rw [← sq (Real.log T), ← Real.rpow_two (Real.log T), ← Real.rpow_add hlogT_pos]; norm_num
      have hT_neg2_le : (Real.log T) ^ (-2 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hlogT_gt1.le (by norm_num)
      calc optExpStd d M₁ β * Real.log T
          ≤ (((M₁ : ℝ) + 1) * g ^ (M₁ - 1) / (1 - g) ^ 2) * Real.log T :=
            mul_le_mul_of_nonneg_right hu1 hlogT_pos.le
        _ ≤ (((c₁ + 2) * Real.log T) * ((Real.log T) ^ (-4 : ℝ) / g) / (1 - g) ^ 2) *
              Real.log T := by gcongr
        _ = (c₁ + 2) / (g * (1 - g) ^ 2) * ((Real.log T) ^ (-4 : ℝ) * (Real.log T * Real.log T)) :=
            by field_simp [hg_pos.ne', h1g_pos.ne']
        _ = (c₁ + 2) / (g * (1 - g) ^ 2) * (Real.log T) ^ (-2 : ℝ) := by rw [hT_pow2]
        _ ≤ (c₁ + 2) / (g * (1 - g) ^ 2) * 1 := by gcongr
        _ = (c₁ + 2) / (g * (1 - g) ^ 2) := mul_one _
    obtain ⟨pol, hfix, hreg⟩ := hrobin M₁ M T (marginKnowledgeSet d β) hM1_ge2 hM1_le_M hMT hT2
      (nonempty_marginKnowledgeSet d β) (isCompact_marginKnowledgeSet d β) Subset.rfl
    refine ⟨pol, hfix, ?_⟩
    rw [regretInflation_def]
    refine csSup_le ((nonempty_marginKnowledgeSet d β).image _) ?_
    rintro _ ⟨α, hα, rfl⟩; dsimp only
    have hsup_ub : sSup ((fun P ↦ expectedRegret P pol) '' envClass d β L cLow cHigh δ₀ D₀ α) ≤
        c₂ * (M₁ : ℝ) * Real.log T *
          (T : ℝ) ^ (oracleExponent d M₁ β α + optExpStd d M₁ β) := by
      by_cases hne : ((fun P ↦ expectedRegret P pol) '' envClass d β L cLow cHigh δ₀ D₀ α).Nonempty
      · exact csSup_le hne fun _ ⟨P, hP, hEq⟩ ↦
          hEq ▸ (by simpa [optExpStd_def] using hreg α hα P hP)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; positivity
    have hC2 : (c₂ / c_on) * (c₁ + 1) * Real.exp E_const ≤ C := le_max_right _ _
    by_cases htop : α = ⊤
    · subst htop
      rw [oracleExponent_top, zero_add] at hsup_ub
      have hor_ge : c_on ≤ oracleRegret d M T β L cLow cHigh δ₀ D₀ ⊤ :=
        (min_le_left _ _).trans
          (one_half_le_oracleRegret hd (by omega) hMT hβ0 hβ1 hL hcLow_pos hcLow hcHigh
            hδ₀ hD₀_pos ⊤)
      have hT_exp : (T : ℝ) ^ optExpStd d M₁ β ≤ Real.exp E_const := by
        rw [Real.rpow_def_of_pos hT_pos]
        exact Real.exp_le_exp.mpr (by rw [mul_comm]; dsimp [E_const]; linarith)
      have hdiv := div_le_div₀ (by positivity) hsup_ub hc_on_pos hor_ge
      calc _ ≤ c₂ * (M₁ : ℝ) * Real.log T * (T : ℝ) ^ optExpStd d M₁ β / c_on := hdiv
        _ = (c₂ / c_on) * (M₁ : ℝ) * Real.log T * (T : ℝ) ^ optExpStd d M₁ β := by ring
        _ ≤ (c₂ / c_on) * ((c₁ + 1) * (Real.log (Real.log T)) ^ (5 : ℕ)) * Real.log T *
              Real.exp E_const := by gcongr
        _ = ((c₂ / c_on) * (c₁ + 1) * Real.exp E_const) *
              (Real.log (Real.log T)) ^ (5 : ℕ) * Real.log T := by ring
        _ ≤ C * (Real.log (Real.log T)) ^ (5 : ℕ) * Real.log T := by gcongr
    · have hα_le_enn : α ≤ ENNReal.ofReal ((d : ℝ) / β) := by
        rw [marginKnowledgeSet_def] at hα
        exact hα.elim (fun h ↦ h.2) fun h ↦ absurd (Set.mem_singleton_iff.mp h) htop
      have hα_le : α.toReal ≤ (d : ℝ) / β := by
        lift α to ℝ≥0 using htop with a
        rw [ENNReal.coe_toReal]
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
          (by rwa [ENNReal.ofReal_coe_nnreal])
      let γ : ℝ := batchGamma d β α
      have hmem := batchGamma_mem_gammaInterval hd hβ0 hα_le_enn
      have hγ_pos : 0 < γ := by
        rw [gammaInterval_def] at hmem
        exact lt_of_lt_of_le (gMin_pos hd hβ0) hmem.1
      have hγ_le_g : γ ≤ g := by
        rw [gammaInterval_def] at hmem
        exact hmem.2
      have hdiff_logT : (oracleExponent d M₁ β α - (1 - γ)) * Real.log T ≤ 1 / 4 := by
        rw [oracleExponent_def, ite_eq_right_iff.mpr fun h ↦ absurd h htop]
        have hsub := (hFun_sub_one_sub_le M₁ hγ_pos.le hγ_le_g hgM1_half).trans
          (mul_le_mul_of_nonneg_left hgM1_le (by norm_num))
        have hT_pow3 : (Real.log T) ^ (-4 : ℝ) * Real.log T = (Real.log T) ^ (-3 : ℝ) := by
          conv_rhs => rw [show (-3 : ℝ) = -4 + 1 by norm_num]
          rw [Real.rpow_add hlogT_pos, Real.rpow_one]
        have hT_neg3 : (Real.log T) ^ (-3 : ℝ) ≤ (2 : ℝ) ^ (-3 : ℝ) :=
          log_rpow_neg_le (by norm_num) (by norm_num) h2_le_logT
        calc (hFun M₁ γ - (1 - γ)) * Real.log T
            ≤ (2 * (Real.log T) ^ (-4 : ℝ)) * Real.log T :=
              mul_le_mul_of_nonneg_right hsub hlogT_pos.le
          _ = 2 * ((Real.log T) ^ (-4 : ℝ) * Real.log T) := by ring
          _ = 2 * (Real.log T) ^ (-3 : ℝ) := by rw [hT_pow3]
          _ ≤ 2 * (2 : ℝ) ^ (-3 : ℝ) := by gcongr
          _ = 1 / 4 := by norm_num
      have hor_ge : c_on * (T : ℝ) ^ (1 - γ) ≤ oracleRegret d M T β L cLow cHigh δ₀ D₀ α :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _)
          (Real.rpow_nonneg hT_pos.le _)).trans
            (oracleRegret_online_lower_bound hd (by omega) hMT hβ0 hβ1 hL hcLow_pos hcLow
              hcHigh hδ₀ hδ₀_gap hD₀ htop hα_le)
      have hor_pos : 0 < c_on * (T : ℝ) ^ (1 - γ) := by positivity
      have hdiv := div_le_div₀ (by positivity) hsup_ub hor_pos hor_ge
      have hT_ratio : (T : ℝ) ^ (oracleExponent d M₁ β α + optExpStd d M₁ β) /
            (T : ℝ) ^ (1 - γ) ≤ Real.exp E_const := by
        rw [← Real.rpow_sub hT_pos, Real.rpow_def_of_pos hT_pos]
        refine Real.exp_le_exp.mpr ?_
        have hadd : Real.log T * (oracleExponent d M₁ β α + optExpStd d M₁ β - (1 - γ)) =
            (oracleExponent d M₁ β α - (1 - γ)) * Real.log T + optExpStd d M₁ β * Real.log T := by
          ring
        rw [hadd]; dsimp [E_const]; linarith
      calc _ ≤ c₂ * (M₁ : ℝ) * Real.log T *
                (T : ℝ) ^ (oracleExponent d M₁ β α + optExpStd d M₁ β) /
              (c_on * (T : ℝ) ^ (1 - γ)) := hdiv
        _ = (c₂ / c_on) * (M₁ : ℝ) * Real.log T *
              ((T : ℝ) ^ (oracleExponent d M₁ β α + optExpStd d M₁ β) / (T : ℝ) ^ (1 - γ)) := by
            ring
        _ ≤ (c₂ / c_on) * ((c₁ + 1) * (Real.log (Real.log T)) ^ (5 : ℕ)) * Real.log T *
              Real.exp E_const := by gcongr
        _ = ((c₂ / c_on) * (c₁ + 1) * Real.exp E_const) *
              (Real.log (Real.log T)) ^ (5 : ℕ) * Real.log T := by ring
        _ ≤ C * (Real.log (Real.log T)) ^ (5 : ℕ) * Real.log T := by gcongr

end PhaseTransitionCorollary

/-! ### Joint-hypothesis non-vacuity witness -/

example : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ (M T : ℕ), 2 ≤ M → M ≤ T → 2 ≤ T →
      (∀ pol : BatchedPolicy 1 M T,
        c₁ * (M : ℝ) ^ (-8 : ℝ) * (Real.log T)⁻¹ * (T : ℝ) ^ optExpStd 1 M 1 ≤
          regretInflation 1 M T 1 1 (1 / 4) 4 (1 / 32) 24 (marginKnowledgeSet 1 1) pol) ∧
      (∃ pol : BatchedPolicy 1 M T, pol.IsFixedGrid ∧
        regretInflation 1 M T 1 1 (1 / 4) 4 (1 / 32) 24 (marginKnowledgeSet 1 1) pol ≤
          c₂ * (M : ℝ) ^ (5 : ℕ) * Real.log T * (T : ℝ) ^ optExpStd 1 M 1) := by
  have hbm : bumpConst (1 : ℝ) 1 = 1 / 8 := by rw [bumpConst_def]; norm_num
  exact thm_main (d := 1) le_rfl (β := 1) (L := 1) (cLow := 1 / 4) (cHigh := 4)
    (δ₀ := 1 / 32) (D₀ := 24) zero_lt_one le_rfl zero_lt_one (by norm_num) (by norm_num)
    (by norm_num) ⟨by norm_num, by norm_num⟩ (by rw [hbm]; norm_num) (by rw [hbm]; norm_num)

end Papers.arxiv_2511_03708
