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

public import Papers.arxiv_2511_03708.OracleRates.TwoPointTop
public import Papers.arxiv_2511_03708.OracleRates.Upper
public import Papers.arxiv_2511_03708.OracleRates.OnlineLower
public import Papers.arxiv_2511_03708.OracleRates.Lower

/-!
# Oracle Minimax Regret Bounds (`Proposition 2` and `Proposition 8`)

Combines the infinite-margin (`α = ∞`) and finite-margin (`α ≤ d / β`) oracle minimax upper and
lower bounds into `thm_lower_bound_extend` and
`proposition_oracle_rate`.

## Main declarations

- `Papers.arxiv_2511_03708.thm_lower_bound_extend`
- `Papers.arxiv_2511_03708.proposition_oracle_rate`

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):
- Section 2.2 (`Proposition 2`, lines 424–430)
- Appendix A.1–A.4 (`Proposition 8`, lines 2073–2084)
-/

public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2511_03708

/-- **Proposition 8** (`main.tex:2073–2084`): combined two-sided minimax rate for
finite-margin contextual bandits (`α ≤ d / β`). -/
theorem thm_lower_bound_extend {d : ℕ} (hd : 1 ≤ d)
    {β L cLow cHigh δ₀ D₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hδ₀_gap : δ₀ < bumpConst β L * (2 : ℝ) ^ (-β))
    (hD₀ : (3 : ℝ) * bumpConst β L ^ (-(d : ℝ) / β) ≤ D₀) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (M T : ℕ) (α : ℝ≥0∞), 2 ≤ M → M ≤ T → 2 ≤ T → α ≠ ⊤ → α.toReal ≤ (d : ℝ) / β →
        c₁ * (M : ℝ) ^ (-4 : ℝ) * (T : ℝ) ^ oracleExponent d M β α ≤
          oracleRegret d M T β L cLow cHigh δ₀ D₀ α ∧
        oracleRegret d M T β L cLow cHigh δ₀ D₀ α ≤
          c₂ * (M : ℝ) * Real.log T * (T : ℝ) ^ oracleExponent d M β α := by
  have hD₀_pos : 0 < D₀ := lt_of_lt_of_le
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos (bumpConst_pos β hL) _)) hD₀
  obtain ⟨c₁, hc1, hlo⟩ := proposition_oracle_rate_finite_lower hd hβ0 hβ1 hL hcLow_pos hcLow hcHigh
    hδ₀ hδ₀_gap hD₀
  obtain ⟨c₂, hc2, hhi⟩ := proposition_oracle_rate_finite_upper hd hβ0 hβ1 hL hcLow_pos hcLow hcHigh
    hδ₀ hD₀_pos
  exact ⟨c₁, c₂, hc1, hc2, fun M T α hM hMT hT2 hα hα_le ↦
    ⟨hlo M T α hM hMT hT2 hα hα_le, hhi M T α hM hMT hT2 hα hα_le⟩⟩

/-- **Proposition 2**: unified two-sided oracle minimax rate for
all `α ∈ marginKnowledgeSet d β = [0, d / β] ∪ {∞}`. -/
theorem proposition_oracle_rate {d : ℕ} (hd : 1 ≤ d)
    {β L cLow cHigh δ₀ D₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hδ₀_gap : δ₀ < bumpConst β L * (2 : ℝ) ^ (-β))
    (hD₀ : (3 : ℝ) * bumpConst β L ^ (-(d : ℝ) / β) ≤ D₀) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (M T : ℕ) (α : ℝ≥0∞),
        2 ≤ M → M ≤ T → 2 ≤ T → α ∈ marginKnowledgeSet d β →
        c₁ * (M : ℝ) ^ (-4 : ℝ) * (T : ℝ) ^ oracleExponent d M β α ≤
          oracleRegret d M T β L cLow cHigh δ₀ D₀ α ∧
        oracleRegret d M T β L cLow cHigh δ₀ D₀ α ≤
          c₂ * (M : ℝ) * Real.log T * (T : ℝ) ^ oracleExponent d M β α := by
  have hD₀_pos : 0 < D₀ := lt_of_lt_of_le
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos (bumpConst_pos β hL) _)) hD₀
  obtain ⟨c₁t, c₂t, hc1t, hc2t, htop⟩ := proposition_oracle_rate_top hd hβ0 hβ1 hL hcLow_pos hcLow
    hcHigh hδ₀ hD₀_pos
  obtain ⟨c₁f, c₂f, hc1f, hc2f, hfin⟩ := thm_lower_bound_extend hd hβ0 hβ1 hL hcLow_pos hcLow
    hcHigh hδ₀ hδ₀_gap hD₀
  refine ⟨min c₁t c₁f, max c₂t c₂f, lt_min hc1t hc1f, lt_of_lt_of_le hc2t (le_max_left _ _),
    fun M T α hM hMT hT2 hα ↦ ?_⟩
  by_cases htop_eq : α = ⊤
  · subst htop_eq
    rcases htop M T hM hMT hT2 with ⟨hlo, hhi⟩
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    have hM4 : (M : ℝ) ^ (-4 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM_ge1 (by norm_num)
    have hor : oracleExponent d M β ⊤ = 0 := by simp [oracleExponent_def]
    simp only [hor, Real.rpow_zero, mul_one]
    refine ⟨?_, ?_⟩
    · calc min c₁t c₁f * (M : ℝ) ^ (-4 : ℝ)
          ≤ c₁t * 1 := mul_le_mul (min_le_left _ _) hM4 (by positivity) hc1t.le
        _ = c₁t := mul_one _
        _ ≤ oracleRegret d M T β L cLow cHigh δ₀ D₀ ⊤ := hlo
    · have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
      calc oracleRegret d M T β L cLow cHigh δ₀ D₀ ⊤
          ≤ c₂t * Real.log T := hhi
        _ = c₂t * 1 * Real.log T := by ring
        _ ≤ max c₂t c₂f * (M : ℝ) * Real.log T := by gcongr; exact le_max_left _ _
  · have hα_le : α.toReal ≤ (d : ℝ) / β := by
      rw [marginKnowledgeSet_def] at hα
      rcases hα with ⟨_, hle⟩ | htop'
      · lift α to ℝ≥0 using htop_eq with a
        rw [ENNReal.coe_toReal]
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
          (by rwa [ENNReal.ofReal_coe_nnreal])
      · exact absurd (Set.mem_singleton_iff.mp htop') htop_eq
    rcases hfin M T α hM hMT hT2 htop_eq hα_le with ⟨hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (by positivity)) (Real.rpow_nonneg (by positivity) _)).trans hlo
    · exact hhi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))))
        (Real.rpow_nonneg (by positivity) _))

/-- Unified fixed-grid oracle policy upper bound for every `α ∈ marginKnowledgeSet d β`:
exhibits an `M`-batch fixed-grid policy achieving `c₂ * M * (log T) * T^{oracleExponent d M β α}`
uniformly over `envClass d β L cLow cHigh δ₀ D₀ α`. -/
theorem proposition_oracle_rate_policy {d : ℕ} (hd : 1 ≤ d)
    {β L cLow cHigh δ₀ D₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hD₀ : 0 < D₀) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ (M T : ℕ) (α : ℝ≥0∞),
        2 ≤ M → M ≤ T → 2 ≤ T → α ∈ marginKnowledgeSet d β →
        ∃ pol : BatchedPolicy d M T, pol.IsFixedGrid ∧
          ∀ P ∈ envClass d β L cLow cHigh δ₀ D₀ α,
            expectedRegret P pol ≤
              c₂ * (M : ℝ) * Real.log T * (T : ℝ) ^ oracleExponent d M β α := by
  obtain ⟨c₂t, hc2t, htop⟩ := proposition_oracle_rate_top_policy hd hβ0 hβ1 hL hcLow_pos hcLow
    hcHigh hδ₀ hD₀
  obtain ⟨c₂f, hc2f, hfin⟩ := proposition_oracle_rate_finite_policy hd hβ0 hβ1 hL hcLow_pos hcLow
    hcHigh hδ₀ hD₀
  refine ⟨max c₂t c₂f, lt_of_lt_of_le hc2t (le_max_left _ _), fun M T α hM hMT hT2 hα ↦ ?_⟩
  by_cases htop_eq : α = ⊤
  · subst htop_eq
    obtain ⟨pol, hfix, hreg⟩ := htop M T hM hMT hT2
    refine ⟨pol, hfix, fun P hP ↦ ?_⟩
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
    have hor : oracleExponent d M β ⊤ = 0 := by simp [oracleExponent_def]
    rw [hor, Real.rpow_zero, mul_one]
    calc expectedRegret P pol ≤ c₂t * Real.log T := hreg P hP
      _ = c₂t * 1 * Real.log T := by ring
      _ ≤ max c₂t c₂f * (M : ℝ) * Real.log T := by gcongr; exact le_max_left _ _
  · have hα_le : α.toReal ≤ (d : ℝ) / β := by
      rw [marginKnowledgeSet_def] at hα
      rcases hα with ⟨_, hle⟩ | htop'
      · lift α to ℝ≥0 using htop_eq with a
        rw [ENNReal.coe_toReal]
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
          (by rwa [ENNReal.ofReal_coe_nnreal])
      · exact absurd (Set.mem_singleton_iff.mp htop') htop_eq
    obtain ⟨pol, hfix, hreg⟩ := hfin M T α hM hMT hT2 htop_eq hα_le
    refine ⟨pol, hfix, fun P hP ↦ ?_⟩
    have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
    exact (hreg P hP).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hlog_nn)
      (Real.rpow_nonneg (by positivity) _))

end Papers.arxiv_2511_03708
