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

public import Papers.arxiv_2511_03708.LowerBound.GeneralKLowerBound
public import Papers.arxiv_2511_03708.Algorithm.UpperBound

/-!
# Extensions to General Margin Knowledge Sets (`Section 6.2`)

Combines the general-`K` lower bounds (`thm_general_K_adaptive_lower`, `thm_general_K_fixed_lower`)
with the greedy fixed-grid `RoBIN` upper bound (`robin_fixedGrid_upper_bound`) to establish the
two general-`K` minimax regret-inflation characterizations from Section 6.2 of `arXiv:2511.03708v2`:

1. `thm_general_K_adaptive`: optimal regret inflation over
   every nonempty compact `K ⊆ [d / (2β), d / β] ∪ {∞}` for arbitrary adaptive `M`-batch policies.
2. `thm_general_K_fixed`: optimal regret inflation over every
   nonempty compact `K ⊆ [0, d / β] ∪ {∞}` when restricting to fixed-grid `M`-batch policies.

## Main declarations

- `Papers.arxiv_2511_03708.thm_general_K_adaptive`
- `Papers.arxiv_2511_03708.thm_general_K_fixed`

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):
- Section 6.2 (`Theorem 3`, lines 1899–1910): adaptive characterization for
  compact `K ⊆ [d / (2β), d / β] ∪ {∞}`.
- Section 6.2 (`Theorem 4`, lines 1923–1934): fixed-grid characterization for
  compact `K ⊆ [0, d / β] ∪ {∞}`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_03708

/-! ### General margin knowledge set theorems -/

section GeneralKnowledgeSetTheorems

/-- **Theorem 3** (`main.tex:1899–1910`): two-sided non-asymptotic characterization
of optimal regret inflation across all adaptive `M`-batch policies when `K` is a nonempty compact
subset of `[d / (2β), d / β] ∪ {∞}`. -/
theorem thm_general_K_adaptive {d : ℕ} (hd : 1 ≤ d) {β L cLow cHigh δ₀ D₀ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hδ₀_gap : δ₀ < bumpConst β L * (2 : ℝ) ^ (-β))
    (hD₀ : (3 : ℝ) * bumpConst β L ^ (-(d : ℝ) / β) ≤ D₀) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (M T : ℕ) (K : Set ℝ≥0∞),
        2 ≤ M → M ≤ T → 2 ≤ T → K.Nonempty → IsCompact K →
        K ⊆ Set.Icc (ENNReal.ofReal ((d : ℝ) / (2 * β))) (ENNReal.ofReal ((d : ℝ) / β)) ∪ {⊤} →
        (∀ pol : BatchedPolicy d M T,
          c₁ * (M : ℝ) ^ (-8 : ℝ) * (Real.log T)⁻¹ * (T : ℝ) ^ optExp d M β K ≤
            regretInflation d M T β L cLow cHigh δ₀ D₀ K pol) ∧
        (∃ pol : BatchedPolicy d M T, pol.IsFixedGrid ∧
          regretInflation d M T β L cLow cHigh δ₀ D₀ K pol ≤
            c₂ * (M : ℝ) ^ (5 : ℕ) * Real.log T * (T : ℝ) ^ optExp d M β K) := by
  obtain ⟨c₁, hc1, hlow⟩ := thm_general_K_adaptive_lower hd hβ0 hβ1 hL hcLow_pos hcLow hcHigh hδ₀
    hδ₀_gap hD₀
  obtain ⟨c₂, hc2, hupp⟩ := robin_fixedGrid_upper_bound hd hβ0 hβ1 hL hcLow_pos hcLow hcHigh hδ₀
    hδ₀_gap hD₀
  refine ⟨c₁, c₂, hc1, hc2, fun M T K hM hMT hT2 hK_ne hK_comp hK_hi ↦ ?_⟩
  have hK_sub : K ⊆ marginKnowledgeSet d β := fun α hα ↦ by
    rw [marginKnowledgeSet_def]
    rcases hK_hi hα with ⟨_, hhi⟩ | htop
    · exact Or.inl ⟨zero_le, hhi⟩
    · exact Or.inr htop
  exact ⟨fun pol ↦ hlow M T K pol hM hMT hT2 hK_ne hK_comp hK_hi,
    hupp M T K hM hMT hT2 hK_ne hK_comp hK_sub⟩

/-- **Theorem 4** (`main.tex:1923–1934`): two-sided non-asymptotic characterization of
optimal regret inflation over fixed-grid `M`-batch policies for any nonempty compact
`K ⊆ [0, d / β] ∪ {∞}`. -/
theorem thm_general_K_fixed {d : ℕ} (hd : 1 ≤ d) {β L cLow cHigh δ₀ D₀ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hδ₀_gap : δ₀ < bumpConst β L * (2 : ℝ) ^ (-β))
    (hD₀ : (3 : ℝ) * bumpConst β L ^ (-(d : ℝ) / β) ≤ D₀) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (M T : ℕ) (K : Set ℝ≥0∞),
        2 ≤ M → M ≤ T → 2 ≤ T → K.Nonempty → IsCompact K → K ⊆ marginKnowledgeSet d β →
        (∀ pol : BatchedPolicy d M T, pol.IsFixedGrid →
          c₁ * (M : ℝ) ^ (-8 : ℝ) * (Real.log T)⁻¹ * (T : ℝ) ^ optExp d M β K ≤
            regretInflation d M T β L cLow cHigh δ₀ D₀ K pol) ∧
        (∃ pol : BatchedPolicy d M T, pol.IsFixedGrid ∧
          regretInflation d M T β L cLow cHigh δ₀ D₀ K pol ≤
            c₂ * (M : ℝ) ^ (5 : ℕ) * Real.log T * (T : ℝ) ^ optExp d M β K) := by
  obtain ⟨c₁, hc1, hlow⟩ := thm_general_K_fixed_lower hd hβ0 hβ1 hL hcLow_pos hcLow hcHigh hδ₀
    hδ₀_gap hD₀
  obtain ⟨c₂, hc2, hupp⟩ := robin_fixedGrid_upper_bound hd hβ0 hβ1 hL hcLow_pos hcLow hcHigh hδ₀
    hδ₀_gap hD₀
  exact ⟨c₁, c₂, hc1, hc2, fun M T K hM hMT hT2 hK_ne hK_comp hK_sub ↦
    ⟨fun pol hfix ↦ hlow M T K pol hM hMT hT2 hK_ne hK_comp hK_sub hfix,
      hupp M T K hM hMT hT2 hK_ne hK_comp hK_sub⟩⟩

end GeneralKnowledgeSetTheorems

end Papers.arxiv_2511_03708
