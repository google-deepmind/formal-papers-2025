module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anum Fatima, Gesine Reinert, "A Pure
   Hypothesis Test for Inhomogeneous Random Graph Models Based on a Kernelised Stein
   Discrepancy", arXiv:2505.21580 (v3), https://arxiv.org/abs/2505.21580. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21580.ProductKernelMoments

import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Variance Positivity, Summary Parameters, Active-Pair Support, and Sharp Lower Bounds

This module formalizes the exact positivity characterization of `Var(IRG-gKSS²)`, the active and
non-symmetric vertex-pair sets and counts (`N_0`, `N_*`), almost-sure vanishing of centered site
factors and Stein kernel Gram matrix entries outside active pairs, summary kernel and probability
extremal parameters (`d_min`, `d_max`, `p_min`, `p_max`, and minimum squared asymmetry), and sharp
cubic and linear variance lower bounds together with concrete Gaussian-kernel counterexamples and
positive-variance witnesses from Anum Fatima and Gesine Reinert, *A Pure Hypothesis Test for
Inhomogeneous Random Graph Models Based on a Kernelised Stein Discrepancy* (`arXiv:2505.21580v3`).

## Main declarations

- **Degeneracy and variance positivity characterization**:
  `irgGKSSSq_eq_const_of_forall_eq_half`, `irgGKSSSq_eq_const_of_forall_mem_zero_half_one`,
  `variance_irgGKSSSq_pos_iff`.
- **Active and non-symmetric vertex pairs and almost-sure support**:
  `irgActivePairs`, `irgActivePairCount`, `irgNonSymPairs`, `irgNonSymPairCount`,
  `irgNonSymPairCount_eq_irgActivePairCount`, `ae_irgSiteCentered_eq_zero_of_notMem_irgActivePairs`,
  `ae_irgSiteFactor_eq_zero_of_notMem_irgActivePairs`,
  `ae_irgSteinKernelMatrix_eq_zero_of_notMem_irgActivePairs`,
  `integral_irgSteinKernelMatrix_eq_zero_of_notMem_irgActivePairs`.
- **Summary parameters and sharp variance bounds**:
  `kernelDiffMin`, `kernelDiffMax`, `irgVarMin`, `irgVarMax`, `irgAsymMin`,
  `kernelDiffMin_le_and_le_kernelDiffMax`, `irgVarMin_le_and_le_irgVarMax`,
  `irgAsymMin_pos_and_le_one`, `sum_irgLinearVariance_ge_cubic`, `sum_irgLinearVariance_ge_linear`,
  `sum_irgQuadVariance_le`, `variance_irgGKSSSq_ge_cubic`,
  `variance_irgGKSSSq_ge_cubic_of_asym_bound`, `variance_irgGKSSSq_ge_linear`.
- **Concrete Gaussian-kernel counterexample and positive-variance witness**:
  `variance_irgGKSSSq_gaussianGraphRKHS_half_eq_zero`,
  `variance_irgGKSSSq_gaussianGraphRKHS_quarter_pos`.

## Source correspondence

`Paper_arXiv.tex` (`arXiv:2505.21580v3`):
- Section 5 `\eqref{N_0}` (p. 5, line 422): `irgActivePairs`, `irgActivePairCount`.
- Section A `\eqref{eq:d}`–`\eqref{eq:pmax}` (p. 12, lines 611–625): `kernelDiffMin`,
  `kernelDiffMax`, `irgVarMin`, `irgVarMax`.
- Section A `\eqref{eq:sigmalower}` (p. 12, line 644 and p. 15, line 851):
  `variance_irgGKSSSq_ge_cubic`, `variance_irgGKSSSq_ge_cubic_of_asym_bound`,
  `variance_irgGKSSSq_ge_linear`.

## Formalization Notes

In `arXiv:2505.21580v3` Section A `\eqref{eq:sigmalower}` (lines 644 and 851), bounding the variance
from below omits the asymmetry factor `(1 - 2 p_s)²`: when `p_s = 1 / 2` for all `s ∈ E`, every
centered site variable vanishes identically, so `IRG-gKSS²` is deterministically constant with
`σ² = 0` whereas `N_0 = N > 0`, `d_min > 0`, and `p_min = 1 / 4 > 0`
(`variance_irgGKSSSq_gaussianGraphRKHS_half_eq_zero`). Incorporating `irgAsymMin` and
`irgNonSymPairCount` yields the sharp unconditional lower bounds `variance_irgGKSSSq_ge_cubic` and
`variance_irgGKSSSq_ge_linear`.
-/

@[expose] public section

namespace Papers.arxiv_2505_21580

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Finset InnerProductSpace

/-! ### 1. Degeneracy and Variance Positivity Characterization -/

section VariancePositivity

variable {V : Type*} [Fintype V] [DecidableEq V]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (SimpleGraph V) ℝ]
  {H_s : Sym2 V → Type*} [∀ s, NormedAddCommGroup (H_s s)]
  [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
  [∀ s, RKHS ℝ (H_s s) Bool ℝ]

/-- When `(p s : ℝ) = 1 / 2` on all `s ∈ nonDiagSym2Finset V`, `irgGKSSSq H p G` is identically
constant across all `G : SimpleGraph V`. -/
theorem irgGKSSSq_eq_const_of_forall_eq_half (hH : IsProductGraphRKHS H H_s)
    {p : Sym2 V → unitInterval} (hp : ∀ s ∈ nonDiagSym2Finset V, (p s : ℝ) = 1 / 2)
    (G : SimpleGraph V) :
    irgGKSSSq H p G = ∫ X, irgGKSSSq H p X ∂(inhomogeneousRandomMeasure V p) := by
  have hZ : ∀ s ∈ nonDiagSym2Finset V, irgSiteCentered H_s p s G = 0 := fun s hs ↦ by
    classical
    rw [irgSiteCentered_def, hp s hs]
    ring
  by_cases hN : (Fintype.card V).choose 2 = 0
  · have hE : nonDiagSym2Finset V = ∅ :=
      Finset.card_eq_zero.mp (by rw [card_nonDiagSym2Finset, hN])
    simp [irgGKSSSq_def, hN, hE]
  · have hNsq : (((Fintype.card V).choose 2 : ℝ) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN)
    have hdecomp := irgGKSSSq_hoeffding_decomp hH p G
    rw [Finset.sum_eq_zero (fun s hs ↦ by rw [hZ s hs, mul_zero]),
      Finset.sum_eq_zero (fun s hs ↦ Finset.sum_eq_zero fun s' _ ↦ by rw [hZ s hs, zero_mul]),
      add_zero, mul_eq_zero] at hdecomp
    exact sub_eq_zero.mp (hdecomp.resolve_left hNsq)

/-- When `(p s : ℝ) ∈ {0, 1/2, 1}` for every `s ∈ nonDiagSym2Finset V`, `irgGKSSSq H p` is almost
surely constant under `inhomogeneousRandomMeasure V p`. -/
theorem irgGKSSSq_eq_const_of_forall_mem_zero_half_one (hH : IsProductGraphRKHS H H_s)
    {p : Sym2 V → unitInterval}
    (hp : ∀ s ∈ nonDiagSym2Finset V, (p s : ℝ) = 0 ∨ (p s : ℝ) = 1 / 2 ∨ (p s : ℝ) = 1) :
    ∀ᵐ G ∂(inhomogeneousRandomMeasure V p),
      irgGKSSSq H p G = ∫ X, irgGKSSSq H p X ∂(inhomogeneousRandomMeasure V p) := by
  rw [ae_iff_inhomogeneousRandomMeasure]
  intro G hpos
  obtain ⟨hmem, hnot⟩ := inhomogeneousWeight_pos_iff.mp hpos
  have hZ : ∀ s ∈ nonDiagSym2Finset V, irgSiteCentered H_s p s G = 0 := fun s hs ↦ by
    classical
    rw [irgSiteCentered_def]
    rcases hp s hs with h0 | hhalf | h1
    · have hsG : s ∉ G.edgeSet := fun hc ↦ (hmem s hc).ne' h0
      simp [hsG, h0]
    · rw [hhalf]; ring
    · have hsG : s ∈ G.edgeSet := by
        by_contra hc
        exact (hnot s (mem_nonDiagSym2Finset_iff.mp hs) hc).ne h1
      simp [hsG, h1]
  by_cases hN : (Fintype.card V).choose 2 = 0
  · have hE : nonDiagSym2Finset V = ∅ :=
      Finset.card_eq_zero.mp (by rw [card_nonDiagSym2Finset, hN])
    simp [irgGKSSSq_def, hN, hE]
  · have hNsq : (((Fintype.card V).choose 2 : ℝ) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN)
    have hdecomp := irgGKSSSq_hoeffding_decomp hH p G
    rw [Finset.sum_eq_zero (fun s hs ↦ by rw [hZ s hs, mul_zero]),
      Finset.sum_eq_zero (fun s hs ↦ Finset.sum_eq_zero fun s' _ ↦ by rw [hZ s hs, zero_mul]),
      add_zero, mul_eq_zero] at hdecomp
    exact sub_eq_zero.mp (hdecomp.resolve_left hNsq)

/-- Exact characterization of strict variance positivity for `irgGKSSSq H p` under
`IsProductGraphRKHS`: `0 < variance (irgGKSSSq H p) (inhomogeneousRandomMeasure V p)` iff at least
one non-diagonal pair has `(p s : ℝ) ∉ {0, 1/2, 1}`. -/
theorem variance_irgGKSSSq_pos_iff (hH : IsProductGraphRKHS H H_s) (p : Sym2 V → unitInterval) :
    0 < variance (irgGKSSSq H p) (inhomogeneousRandomMeasure V p) ↔
      ∃ s ∈ nonDiagSym2Finset V, (p s : ℝ) ≠ 0 ∧ (p s : ℝ) ≠ 1 / 2 ∧ (p s : ℝ) ≠ 1 := by
  set E := nonDiagSym2Finset V
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    have hall : ∀ s ∈ E, (p s : ℝ) = 0 ∨ (p s : ℝ) = 1 / 2 ∨ (p s : ℝ) = 1 := fun s hs ↦ by
      by_cases h0 : (p s : ℝ) = 0
      · exact Or.inl h0
      · by_cases hhalf : (p s : ℝ) = 1 / 2
        · exact Or.inr (Or.inl hhalf)
        · exact Or.inr (Or.inr (hnone s hs h0 hhalf))
    have hconst := irgGKSSSq_eq_const_of_forall_mem_zero_half_one hH hall
    rw [variance_congr hconst, ← variance_sub_const aestronglyMeasurable_const
      (∫ X, irgGKSSSq H p X ∂(inhomogeneousRandomMeasure V p))] at hpos
    simp only [sub_self] at hpos
    change 0 < variance 0 (inhomogeneousRandomMeasure V p) at hpos
    rw [variance_zero] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨s₀, hs₀, hp0, hphalf, hp1⟩
    have hN_pos : 0 < ((Fintype.card V).choose 2 : ℝ) ^ 4 := by
      have hcard : 0 < (Fintype.card V).choose 2 := by
        rw [← card_nonDiagSym2Finset V]; exact Finset.card_pos.mpr ⟨s₀, hs₀⟩
      positivity
    have hscaled_pos : 0 < ((Fintype.card V).choose 2 : ℝ) ^ 4 *
        variance (irgGKSSSq H p) (inhomogeneousRandomMeasure V p) := by
      rw [variance_irgGKSSSq_eq hH p]
      have hp_lt_pos : 0 < (p s₀ : ℝ) * (1 - (p s₀ : ℝ)) :=
        mul_pos (lt_of_le_of_ne (p s₀).2.1 hp0.symm)
          (sub_pos.mpr (lt_of_le_of_ne (p s₀).2.2 hp1))
      have hasym_pos : 0 < (1 - 2 * (p s₀ : ℝ)) ^ 2 :=
        sq_pos_of_ne_zero (by intro h; apply hphalf; linarith)
      have hd_pos : 0 < (siteKernelDiff H_s s₀) ^ 2 :=
        sq_pos_of_ne_zero (hH.siteKernelDiff_neg hs₀).ne
      have hcoeff_ge : 1 ≤ (1 + 2 * ∑ s' ∈ E.erase s₀,
          |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ))) ^ 2 := by
        have hsum_nn : 0 ≤ ∑ s' ∈ E.erase s₀,
            |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ)) :=
          Finset.sum_nonneg fun s' _ ↦
            mul_nonneg (mul_nonneg (abs_nonneg _) (p s').2.1) (sub_nonneg.mpr (p s').2.2)
        nlinarith
      have hterm_pos : 0 < (1 + 2 * ∑ s' ∈ E.erase s₀,
          |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ))) ^ 2 *
          (siteKernelDiff H_s s₀) ^ 2 * (1 - 2 * (p s₀ : ℝ)) ^ 2 *
          ((p s₀ : ℝ) * (1 - (p s₀ : ℝ))) := by positivity
      have hlin_pos : 0 < ∑ s ∈ E,
          (1 + 2 * ∑ s' ∈ E.erase s,
              |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ))) ^ 2 *
            (siteKernelDiff H_s s) ^ 2 * (1 - 2 * (p s : ℝ)) ^ 2 *
            ((p s : ℝ) * (1 - (p s : ℝ))) :=
        lt_of_lt_of_le hterm_pos (Finset.single_le_sum
          (f := fun s ↦ (1 + 2 * ∑ s' ∈ E.erase s,
              |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ))) ^ 2 *
            (siteKernelDiff H_s s) ^ 2 * (1 - 2 * (p s : ℝ)) ^ 2 *
            ((p s : ℝ) * (1 - (p s : ℝ))))
          (fun s _ ↦ by
            have := (p s).2.1; have : 0 ≤ 1 - (p s : ℝ) := sub_nonneg.mpr (p s).2.2
            positivity) hs₀)
      have hquad_nn : 0 ≤ ∑ s ∈ E, ∑ s' ∈ E.erase s,
          (siteKernelDiff H_s s) ^ 2 * (siteKernelDiff H_s s') ^ 2 *
            (1 - 2 * (p s : ℝ)) ^ 2 * (1 - 2 * (p s' : ℝ)) ^ 2 *
            ((p s : ℝ) * (1 - (p s : ℝ))) * ((p s' : ℝ) * (1 - (p s' : ℝ))) :=
        Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun s' _ ↦ by
          have := (p s).2.1; have : 0 ≤ 1 - (p s : ℝ) := sub_nonneg.mpr (p s).2.2
          have := (p s').2.1; have : 0 ≤ 1 - (p s' : ℝ) := sub_nonneg.mpr (p s').2.2
          positivity
      linarith
    exact pos_of_mul_pos_right hscaled_pos hN_pos.le

end VariancePositivity

/-! ### 2. Active and Non-Symmetric Vertex Pairs and Almost-Sure Support -/

section ActivePairs

/-- Active non-diagonal vertex pairs `{s ∈ nonDiagSym2Finset V | 0 < p_s < 1}`. -/
noncomputable def irgActivePairs (V : Type*) [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) : Finset (Sym2 V) :=
  let _ := Classical.decPred fun s : Sym2 V ↦ 0 < (p s : ℝ) ∧ (p s : ℝ) < 1
  (nonDiagSym2Finset V).filter fun s ↦ 0 < (p s : ℝ) ∧ (p s : ℝ) < 1

/-- Membership characterization for `irgActivePairs V p`. -/
@[simp]
theorem mem_irgActivePairs_iff {V : Type*} [Fintype V] [DecidableEq V]
    {p : Sym2 V → unitInterval} {s : Sym2 V} :
    s ∈ irgActivePairs V p ↔ s ∈ nonDiagSym2Finset V ∧ 0 < (p s : ℝ) ∧ (p s : ℝ) < 1 := by
  unfold irgActivePairs
  simp

/-- Count `N_0 = |{s ∈ nonDiagSym2Finset V | 0 < p_s < 1}|` of active vertex pairs. -/
noncomputable def irgActivePairCount (V : Type*) [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) : ℕ :=
  (irgActivePairs V p).card

/-- Definitional unfolding of `irgActivePairCount`. -/
theorem irgActivePairCount_def {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) :
    irgActivePairCount V p = (irgActivePairs V p).card := rfl

/-- Non-symmetric active vertex pairs `{s ∈ nonDiagSym2Finset V | 0 < p_s < 1 ∧ p_s ≠ 1 / 2}`. -/
noncomputable def irgNonSymPairs (V : Type*) [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) : Finset (Sym2 V) :=
  let _ := Classical.decPred fun s : Sym2 V ↦ 0 < (p s : ℝ) ∧ (p s : ℝ) < 1 ∧ (p s : ℝ) ≠ 1 / 2
  (nonDiagSym2Finset V).filter fun s ↦ 0 < (p s : ℝ) ∧ (p s : ℝ) < 1 ∧ (p s : ℝ) ≠ 1 / 2

/-- Membership characterization for `irgNonSymPairs V p`. -/
@[simp]
theorem mem_irgNonSymPairs_iff {V : Type*} [Fintype V] [DecidableEq V]
    {p : Sym2 V → unitInterval} {s : Sym2 V} :
    s ∈ irgNonSymPairs V p ↔
      s ∈ nonDiagSym2Finset V ∧ 0 < (p s : ℝ) ∧ (p s : ℝ) < 1 ∧ (p s : ℝ) ≠ 1 / 2 := by
  unfold irgNonSymPairs
  simp

/-- Count `N_*` of non-symmetric active vertex pairs. -/
noncomputable def irgNonSymPairCount (V : Type*) [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) : ℕ :=
  (irgNonSymPairs V p).card

/-- Definitional unfolding of `irgNonSymPairCount`. -/
theorem irgNonSymPairCount_def {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) :
    irgNonSymPairCount V p = (irgNonSymPairs V p).card := rfl

/-- When no active pair has `(p s : ℝ) = 1 / 2`, `irgNonSymPairCount` equals `irgActivePairCount`.
-/
theorem irgNonSymPairCount_eq_irgActivePairCount {V : Type*} [Fintype V] [DecidableEq V]
    {p : Sym2 V → unitInterval} (h : ∀ s ∈ irgActivePairs V p, (p s : ℝ) ≠ 1 / 2) :
    irgNonSymPairCount V p = irgActivePairCount V p := by
  rw [irgNonSymPairCount_def, irgActivePairCount_def]
  refine congrArg Finset.card ?_
  ext s
  simp only [mem_irgNonSymPairs_iff, mem_irgActivePairs_iff]
  exact ⟨fun hs ↦ ⟨hs.1, hs.2.1, hs.2.2.1⟩,
    fun hs ↦ ⟨hs.1, hs.2.1, hs.2.2, h s (mem_irgActivePairs_iff.mpr hs)⟩⟩

end ActivePairs

section InactiveVanishing

variable {V : Type*} [Fintype V] [DecidableEq V]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (SimpleGraph V) ℝ]
  {H_s : Sym2 V → Type*} [∀ s, NormedAddCommGroup (H_s s)]
  [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
  [∀ s, RKHS ℝ (H_s s) Bool ℝ]

private lemma prob_eq_zero_or_one_of_notMem_irgActivePairs {p : Sym2 V → unitInterval}
    {s : Sym2 V} (hs : s ∈ nonDiagSym2Finset V) (hna : s ∉ irgActivePairs V p) :
    (p s : ℝ) = 0 ∨ (p s : ℝ) = 1 := by
  rw [mem_irgActivePairs_iff, not_and_or] at hna
  rcases hna with h | h
  · exact (h hs).elim
  · rw [not_and_or, not_lt, not_lt] at h
    rcases h with hle0 | hge1
    · exact Or.inl (le_antisymm hle0 (p s).2.1)
    · exact Or.inr (le_antisymm (p s).2.2 hge1)

private lemma prob_sub_indicator_eq_zero_of_weight_pos {p : Sym2 V → unitInterval}
    {s : Sym2 V} (hs : s ∈ nonDiagSym2Finset V) (hna : s ∉ irgActivePairs V p)
    {G : SimpleGraph V} (hpos : 0 < inhomogeneousWeight p G) [Decidable (s ∈ G.edgeSet)] :
    (p s : ℝ) - (if s ∈ G.edgeSet then 1 else 0) = 0 := by
  obtain ⟨hmem, hnot⟩ := inhomogeneousWeight_pos_iff.mp hpos
  rcases prob_eq_zero_or_one_of_notMem_irgActivePairs hs hna with h0 | h1
  · have hsG : s ∉ G.edgeSet := fun hc ↦ (hmem s hc).ne' h0
    simp [hsG, h0]
  · have hsG : s ∈ G.edgeSet := by
      by_contra hc
      exact (hnot s (mem_nonDiagSym2Finset_iff.mp hs) hc).ne h1
    simp [hsG, h1]

/-- For an inactive non-diagonal pair `s ∉ irgActivePairs V p`, `irgSiteCentered H_s p s` vanishes
almost surely under `inhomogeneousRandomMeasure V p`. -/
theorem ae_irgSiteCentered_eq_zero_of_notMem_irgActivePairs (H_s : Sym2 V → Type*)
    [∀ s, NormedAddCommGroup (H_s s)] [∀ s, InnerProductSpace ℝ (H_s s)]
    [∀ s, CompleteSpace (H_s s)] [∀ s, RKHS ℝ (H_s s) Bool ℝ]
    {p : Sym2 V → unitInterval} {s : Sym2 V} (hs : s ∈ nonDiagSym2Finset V)
    (hna : s ∉ irgActivePairs V p) :
    ∀ᵐ G ∂(inhomogeneousRandomMeasure V p), irgSiteCentered H_s p s G = 0 := by
  rw [ae_iff_inhomogeneousRandomMeasure]
  intro G hpos
  classical
  have hsub := prob_sub_indicator_eq_zero_of_weight_pos hs hna hpos
  have hzero : (if s ∈ G.edgeSet then (1 : ℝ) else 0) - (p s : ℝ) = 0 := by linarith
  rw [irgSiteCentered_def, hzero, mul_zero]

/-- For an inactive non-diagonal pair `s ∉ irgActivePairs V p`, `irgSiteFactor H_s p s` vanishes
almost surely under `inhomogeneousRandomMeasure V p` when `IsProductGraphRKHS H H_s` holds. -/
theorem ae_irgSiteFactor_eq_zero_of_notMem_irgActivePairs (hH : IsProductGraphRKHS H H_s)
    {p : Sym2 V → unitInterval} {s : Sym2 V} (hs : s ∈ nonDiagSym2Finset V)
    (hna : s ∉ irgActivePairs V p) :
    ∀ᵐ G ∂(inhomogeneousRandomMeasure V p), irgSiteFactor H_s p s G = 0 := by
  rw [ae_iff_inhomogeneousRandomMeasure]
  intro G hpos
  classical
  rw [irgSiteFactor_eq_sub_indicator_mul hH p hs G,
    prob_sub_indicator_eq_zero_of_weight_pos hs hna hpos, zero_mul]

/-- Whenever `s ∉ irgActivePairs V p` or `s' ∉ irgActivePairs V p`, the Stein kernel Gram matrix
entry `irgSteinKernelMatrix H p · s s'` vanishes almost surely under
`inhomogeneousRandomMeasure V p`. -/
theorem ae_irgSteinKernelMatrix_eq_zero_of_notMem_irgActivePairs (hH : IsProductGraphRKHS H H_s)
    {p : Sym2 V → unitInterval} {s s' : Sym2 V} (hs : s ∈ nonDiagSym2Finset V)
    (hs' : s' ∈ nonDiagSym2Finset V) (hna : s ∉ irgActivePairs V p ∨ s' ∉ irgActivePairs V p) :
    ∀ᵐ G ∂(inhomogeneousRandomMeasure V p), irgSteinKernelMatrix H p G s s' = 0 := by
  rw [ae_iff_inhomogeneousRandomMeasure]
  intro G hpos
  classical
  by_cases hss' : s = s'
  · subst hss'
    have hna' : s ∉ irgActivePairs V p := hna.elim id id
    rw [irgSteinKernelMatrix_diag hH p G hs, prob_sub_indicator_eq_zero_of_weight_pos hs hna' hpos]
    ring
  · rw [irgSteinKernelMatrix_eq_mul_of_ne hH p G hs hs' hss']
    rcases hna with hnas | hnas'
    · rw [irgSiteFactor_eq_sub_indicator_mul hH p hs G,
        prob_sub_indicator_eq_zero_of_weight_pos hs hnas hpos, zero_mul, zero_mul]
    · rw [irgSiteFactor_eq_sub_indicator_mul hH p hs' G,
        prob_sub_indicator_eq_zero_of_weight_pos hs' hnas' hpos, zero_mul, mul_zero]

/-- Whenever `s ∉ irgActivePairs V p` or `s' ∉ irgActivePairs V p`, the expectation of
`irgSteinKernelMatrix H p · s s'` vanishes under `inhomogeneousRandomMeasure V p`. -/
theorem integral_irgSteinKernelMatrix_eq_zero_of_notMem_irgActivePairs
    (hH : IsProductGraphRKHS H H_s) {p : Sym2 V → unitInterval} {s s' : Sym2 V}
    (hs : s ∈ nonDiagSym2Finset V) (hs' : s' ∈ nonDiagSym2Finset V)
    (hna : s ∉ irgActivePairs V p ∨ s' ∉ irgActivePairs V p) :
    ∫ G, irgSteinKernelMatrix H p G s s' ∂(inhomogeneousRandomMeasure V p) = 0 := by
  rw [integral_congr_ae (ae_irgSteinKernelMatrix_eq_zero_of_notMem_irgActivePairs hH hs hs' hna),
    integral_zero]

end InactiveVanishing

/-! ### 3. Summary Parameters and Sharp Cubic and Linear Variance Bounds -/

section SummaryAndBounds

variable {V : Type*} [Fintype V] [DecidableEq V]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (SimpleGraph V) ℝ]
  {H_s : Sym2 V → Type*} [∀ s, NormedAddCommGroup (H_s s)]
  [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
  [∀ s, RKHS ℝ (H_s s) Bool ℝ]

/-- Minimum kernel offset `d_min := min_{s ∈ nonDiagSym2Finset V} |l_s(1, 0) - 1|`. -/
noncomputable def kernelDiffMin (H_s : Sym2 V → Type*) [∀ s, NormedAddCommGroup (H_s s)]
    [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
    [∀ s, RKHS ℝ (H_s s) Bool ℝ] : ℝ :=
  if h : (nonDiagSym2Finset V).Nonempty then
    (nonDiagSym2Finset V).inf' h (fun s ↦ |siteKernelDiff H_s s|)
  else 0

/-- Maximum kernel offset `d_max := max_{s ∈ nonDiagSym2Finset V} |l_s(1, 0) - 1|`. -/
noncomputable def kernelDiffMax (H_s : Sym2 V → Type*) [∀ s, NormedAddCommGroup (H_s s)]
    [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
    [∀ s, RKHS ℝ (H_s s) Bool ℝ] : ℝ :=
  if h : (nonDiagSym2Finset V).Nonempty then
    (nonDiagSym2Finset V).sup' h (fun s ↦ |siteKernelDiff H_s s|)
  else 0

/-- Minimum active Bernoulli variance `p_min := min_{s ∈ irgActivePairs V p} p_s (1 - p_s)`. -/
noncomputable def irgVarMin (p : Sym2 V → unitInterval) : ℝ :=
  if h : (irgActivePairs V p).Nonempty then
    (irgActivePairs V p).inf' h (fun s ↦ (p s : ℝ) * (1 - (p s : ℝ)))
  else 0

/-- Maximum Bernoulli variance `p_max := max_{s ∈ nonDiagSym2Finset V} p_s (1 - p_s)`. -/
noncomputable def irgVarMax (p : Sym2 V → unitInterval) : ℝ :=
  if h : (nonDiagSym2Finset V).Nonempty then
    (nonDiagSym2Finset V).sup' h (fun s ↦ (p s : ℝ) * (1 - (p s : ℝ)))
  else 0

/-- Minimum squared asymmetry `min_{s ∈ irgNonSymPairs V p} (1 - 2 p_s)²`. -/
noncomputable def irgAsymMin (p : Sym2 V → unitInterval) : ℝ :=
  if h : (irgNonSymPairs V p).Nonempty then
    (irgNonSymPairs V p).inf' h (fun s ↦ (1 - 2 * (p s : ℝ)) ^ 2)
  else 0

/-- Definitional unfolding of `kernelDiffMin`. -/
theorem kernelDiffMin_def :
    kernelDiffMin H_s =
      if h : (nonDiagSym2Finset V).Nonempty then
        (nonDiagSym2Finset V).inf' h (fun s ↦ |siteKernelDiff H_s s|)
      else 0 := rfl

/-- Definitional unfolding of `kernelDiffMax`. -/
theorem kernelDiffMax_def :
    kernelDiffMax H_s =
      if h : (nonDiagSym2Finset V).Nonempty then
        (nonDiagSym2Finset V).sup' h (fun s ↦ |siteKernelDiff H_s s|)
      else 0 := rfl

/-- Definitional unfolding of `irgVarMin`. -/
theorem irgVarMin_def (p : Sym2 V → unitInterval) :
    irgVarMin p =
      if h : (irgActivePairs V p).Nonempty then
        (irgActivePairs V p).inf' h (fun s ↦ (p s : ℝ) * (1 - (p s : ℝ)))
      else 0 := rfl

/-- Definitional unfolding of `irgVarMax`. -/
theorem irgVarMax_def (p : Sym2 V → unitInterval) :
    irgVarMax p =
      if h : (nonDiagSym2Finset V).Nonempty then
        (nonDiagSym2Finset V).sup' h (fun s ↦ (p s : ℝ) * (1 - (p s : ℝ)))
      else 0 := rfl

/-- Definitional unfolding of `irgAsymMin`. -/
theorem irgAsymMin_def (p : Sym2 V → unitInterval) :
    irgAsymMin p =
      if h : (irgNonSymPairs V p).Nonempty then
        (irgNonSymPairs V p).inf' h (fun s ↦ (1 - 2 * (p s : ℝ)) ^ 2)
      else 0 := rfl

/-- Pointwise sandwich `0 < kernelDiffMin H_s ≤ |siteKernelDiff H_s s| ≤ kernelDiffMax H_s ≤ 2`
for `s ∈ nonDiagSym2Finset V` under `IsProductGraphRKHS`. -/
theorem kernelDiffMin_le_and_le_kernelDiffMax (hH : IsProductGraphRKHS H H_s)
    {s : Sym2 V} (hs : s ∈ nonDiagSym2Finset V) :
    0 < kernelDiffMin H_s ∧ kernelDiffMin H_s ≤ |siteKernelDiff H_s s| ∧
      |siteKernelDiff H_s s| ≤ kernelDiffMax H_s ∧ kernelDiffMax H_s ≤ 2 := by
  have hne : (nonDiagSym2Finset V).Nonempty := ⟨s, hs⟩
  simp only [kernelDiffMin, kernelDiffMax, hne, ↓reduceDIte]
  exact ⟨(Finset.lt_inf'_iff hne).mpr fun t ht ↦ (hH.abs_siteKernelDiff_bounds ht).1,
    Finset.inf'_le (fun t ↦ |siteKernelDiff H_s t|) hs,
    Finset.le_sup' (fun t ↦ |siteKernelDiff H_s t|) hs,
    (Finset.sup'_le_iff hne _).mpr fun t ht ↦ (hH.abs_siteKernelDiff_bounds ht).2⟩

/-- Pointwise sandwich `0 < irgVarMin p ≤ p_s (1 - p_s) ≤ irgVarMax p ≤ 1 / 4` for
`s ∈ irgActivePairs V p`. -/
theorem irgVarMin_le_and_le_irgVarMax {p : Sym2 V → unitInterval}
    {s : Sym2 V} (hs : s ∈ irgActivePairs V p) :
    0 < irgVarMin p ∧ irgVarMin p ≤ (p s : ℝ) * (1 - (p s : ℝ)) ∧
      (p s : ℝ) * (1 - (p s : ℝ)) ≤ irgVarMax p ∧ irgVarMax p ≤ 1 / 4 := by
  obtain ⟨hsE, _, _⟩ := mem_irgActivePairs_iff.mp hs
  have hneA : (irgActivePairs V p).Nonempty := ⟨s, hs⟩
  have hneE : (nonDiagSym2Finset V).Nonempty := ⟨s, hsE⟩
  simp only [irgVarMin, irgVarMax, hneA, hneE, ↓reduceDIte]
  refine ⟨(Finset.lt_inf'_iff hneA).mpr fun t ht ↦ ?_,
    Finset.inf'_le (fun t ↦ (p t : ℝ) * (1 - (p t : ℝ))) hs,
    Finset.le_sup' (fun t ↦ (p t : ℝ) * (1 - (p t : ℝ))) hsE,
    (Finset.sup'_le_iff hneE _).mpr fun t _ ↦ by nlinarith [sq_nonneg ((p t : ℝ) - 1 / 2)]⟩
  obtain ⟨_, ht0, ht1⟩ := mem_irgActivePairs_iff.mp ht
  exact mul_pos ht0 (sub_pos.mpr ht1)

/-- Positivity and upper bound `0 < irgAsymMin p ≤ 1` when `irgNonSymPairs V p` is nonempty. -/
theorem irgAsymMin_pos_and_le_one {p : Sym2 V → unitInterval}
    (hNS : (irgNonSymPairs V p).Nonempty) :
    0 < irgAsymMin p ∧ irgAsymMin p ≤ 1 := by
  obtain ⟨s₀, hs₀⟩ := id hNS
  simp only [irgAsymMin, hNS, ↓reduceDIte]
  refine ⟨(Finset.lt_inf'_iff hNS).mpr fun s hs ↦ ?_,
    (Finset.inf'_le (fun t ↦ (1 - 2 * (p t : ℝ)) ^ 2) hs₀).trans ?_⟩
  · obtain ⟨_, _, _, hne⟩ := mem_irgNonSymPairs_iff.mp hs
    exact sq_pos_of_ne_zero (by intro h0; apply hne; linarith)
  · nlinarith [(p s₀).2.1, (p s₀).2.2]

/-- Cubic lower bound on the linear Hoeffding variance component. -/
theorem sum_irgLinearVariance_ge_cubic (hH : IsProductGraphRKHS H H_s)
    (p : Sym2 V → unitInterval) :
    16 * kernelDiffMin H_s ^ 4 * irgAsymMin p * irgVarMin p ^ 3 *
        (irgNonSymPairCount V p : ℝ) * (irgActivePairCount V p : ℝ) ^ 2 ≤
      4 * ∑ s ∈ nonDiagSym2Finset V,
        (1 + 2 * ∑ s' ∈ (nonDiagSym2Finset V).erase s,
            |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ))) ^ 2 *
          (siteKernelDiff H_s s) ^ 2 * (1 - 2 * (p s : ℝ)) ^ 2 *
          ((p s : ℝ) * (1 - (p s : ℝ))) := by
  by_cases hNS : (irgNonSymPairs V p).Nonempty
  · obtain ⟨s₀, hs₀⟩ := id hNS
    have hs₀A : s₀ ∈ irgActivePairs V p := by
      obtain ⟨h1, h2, h3, _⟩ := mem_irgNonSymPairs_iff.mp hs₀
      exact mem_irgActivePairs_iff.mpr ⟨h1, h2, h3⟩
    have hs₀E : s₀ ∈ nonDiagSym2Finset V := (mem_irgActivePairs_iff.mp hs₀A).1
    obtain ⟨hd_pos, hd1, hd2, hd_max_le⟩ := kernelDiffMin_le_and_le_kernelDiffMax hH hs₀E
    obtain ⟨hp_pos, hp1, hp2, hp_max_le⟩ := irgVarMin_le_and_le_irgVarMax hs₀A
    have hd_le_two : kernelDiffMin H_s ≤ 2 := (hd1.trans hd2).trans hd_max_le
    have hp_le_quarter : irgVarMin p ≤ 1 / 4 := (hp1.trans hp2).trans hp_max_le
    have hdp_le_one : 2 * kernelDiffMin H_s * irgVarMin p ≤ 1 := by nlinarith
    have hasym_nn : 0 ≤ irgAsymMin p := (irgAsymMin_pos_and_le_one hNS).1.le
    have hsub_NS : irgNonSymPairs V p ⊆ nonDiagSym2Finset V := fun s hs ↦
      (mem_irgNonSymPairs_iff.mp hs).1
    have hterm_ge : ∀ s ∈ irgNonSymPairs V p,
        4 * (irgActivePairCount V p : ℝ) ^ 2 * kernelDiffMin H_s ^ 4 * irgAsymMin p *
            irgVarMin p ^ 3 ≤
          (1 + 2 * ∑ s' ∈ (nonDiagSym2Finset V).erase s,
              |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ))) ^ 2 *
            (siteKernelDiff H_s s) ^ 2 * (1 - 2 * (p s : ℝ)) ^ 2 *
            ((p s : ℝ) * (1 - (p s : ℝ))) := by
      intro s hs
      have hsA : s ∈ irgActivePairs V p := by
        obtain ⟨h1, h2, h3, _⟩ := mem_irgNonSymPairs_iff.mp hs
        exact mem_irgActivePairs_iff.mpr ⟨h1, h2, h3⟩
      have hsE : s ∈ nonDiagSym2Finset V := hsub_NS hs
      have herase_sub : (irgActivePairs V p).erase s ⊆ (nonDiagSym2Finset V).erase s :=
        Finset.erase_subset_erase s fun t ht ↦ (mem_irgActivePairs_iff.mp ht).1
      have hsum_ge : (((irgActivePairs V p).erase s).card : ℝ) *
            (kernelDiffMin H_s * irgVarMin p) ≤
          ∑ s' ∈ (nonDiagSym2Finset V).erase s,
            |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ)) := by
        calc (((irgActivePairs V p).erase s).card : ℝ) * (kernelDiffMin H_s * irgVarMin p)
            = ∑ _ ∈ (irgActivePairs V p).erase s, (kernelDiffMin H_s * irgVarMin p) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ s' ∈ (irgActivePairs V p).erase s,
                |siteKernelDiff H_s s'| * ((p s' : ℝ) * (1 - (p s' : ℝ))) :=
              Finset.sum_le_sum fun s' hs' ↦ mul_le_mul
                (kernelDiffMin_le_and_le_kernelDiffMax hH
                  (Finset.mem_erase.mp (herase_sub hs')).2).2.1
                (irgVarMin_le_and_le_irgVarMax (Finset.mem_erase.mp hs').2).2.1
                hp_pos.le (abs_nonneg _)
          _ ≤ ∑ s' ∈ (nonDiagSym2Finset V).erase s,
                |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ)) := by
              simp_rw [mul_assoc]
              exact Finset.sum_le_sum_of_subset_of_nonneg herase_sub fun t _ _ ↦
                mul_nonneg (abs_nonneg _) (mul_nonneg (p t).2.1 (sub_nonneg.mpr (p t).2.2))
      have hcard_erase : (((irgActivePairs V p).erase s).card : ℝ) =
          (irgActivePairCount V p : ℝ) - 1 := by
        have hpos_card : 1 ≤ (irgActivePairs V p).card := Finset.card_pos.mpr ⟨s, hsA⟩
        rw [Finset.card_erase_of_mem hsA, Nat.cast_sub hpos_card, Nat.cast_one,
          irgActivePairCount_def]
      rw [hcard_erase] at hsum_ge
      have hbase_ge : 2 * (irgActivePairCount V p : ℝ) * kernelDiffMin H_s * irgVarMin p ≤
          1 + 2 * ∑ s' ∈ (nonDiagSym2Finset V).erase s,
            |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ)) := by nlinarith
      have hsq_coeff : 4 * (irgActivePairCount V p : ℝ) ^ 2 * kernelDiffMin H_s ^ 2 *
            irgVarMin p ^ 2 ≤
          (1 + 2 * ∑ s' ∈ (nonDiagSym2Finset V).erase s,
            |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ))) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hbase_ge 2
        linarith [show (2 * (irgActivePairCount V p : ℝ) * kernelDiffMin H_s * irgVarMin p) ^ 2 =
          4 * (irgActivePairCount V p : ℝ) ^ 2 * kernelDiffMin H_s ^ 2 * irgVarMin p ^ 2 by ring]
      have hd_sq : kernelDiffMin H_s ^ 2 ≤ (siteKernelDiff H_s s) ^ 2 := by
        rw [← sq_abs (siteKernelDiff H_s s)]
        exact pow_le_pow_left₀ hd_pos.le (kernelDiffMin_le_and_le_kernelDiffMax hH hsE).2.1 2
      have hasym_le : irgAsymMin p ≤ (1 - 2 * (p s : ℝ)) ^ 2 := by
        simp only [irgAsymMin, hNS, ↓reduceDIte]
        exact Finset.inf'_le (fun t ↦ (1 - 2 * (p t : ℝ)) ^ 2) hs
      have hp_le : irgVarMin p ≤ (p s : ℝ) * (1 - (p s : ℝ)) :=
        (irgVarMin_le_and_le_irgVarMax hsA).2.1
      have hprod1 := mul_le_mul hsq_coeff hd_sq (by positivity) (by positivity)
      have hprod2 := mul_le_mul hasym_le hp_le hp_pos.le (sq_nonneg _)
      have hprod3 := mul_le_mul hprod1 hprod2 (by positivity) (by positivity)
      linarith [show (4 * (irgActivePairCount V p : ℝ) ^ 2 * kernelDiffMin H_s ^ 2 *
          irgVarMin p ^ 2 * kernelDiffMin H_s ^ 2) * (irgAsymMin p * irgVarMin p) =
          4 * (irgActivePairCount V p : ℝ) ^ 2 * kernelDiffMin H_s ^ 4 * irgAsymMin p *
          irgVarMin p ^ 3 by ring,
        show (1 + 2 * ∑ s' ∈ (nonDiagSym2Finset V).erase s,
            |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ))) ^ 2 *
            (siteKernelDiff H_s s) ^ 2 * ((1 - 2 * (p s : ℝ)) ^ 2 *
            ((p s : ℝ) * (1 - (p s : ℝ)))) =
          (1 + 2 * ∑ s' ∈ (nonDiagSym2Finset V).erase s,
            |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ))) ^ 2 *
            (siteKernelDiff H_s s) ^ 2 * (1 - 2 * (p s : ℝ)) ^ 2 *
            ((p s : ℝ) * (1 - (p s : ℝ))) by ring]
    have hsum_NS : (irgNonSymPairCount V p : ℝ) *
          (4 * (irgActivePairCount V p : ℝ) ^ 2 * kernelDiffMin H_s ^ 4 * irgAsymMin p *
            irgVarMin p ^ 3) ≤
        ∑ s ∈ nonDiagSym2Finset V,
          (1 + 2 * ∑ s' ∈ (nonDiagSym2Finset V).erase s,
              |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ))) ^ 2 *
            (siteKernelDiff H_s s) ^ 2 * (1 - 2 * (p s : ℝ)) ^ 2 *
            ((p s : ℝ) * (1 - (p s : ℝ))) := by
      calc (irgNonSymPairCount V p : ℝ) *
            (4 * (irgActivePairCount V p : ℝ) ^ 2 * kernelDiffMin H_s ^ 4 * irgAsymMin p *
              irgVarMin p ^ 3)
          = ∑ _ ∈ irgNonSymPairs V p,
              (4 * (irgActivePairCount V p : ℝ) ^ 2 * kernelDiffMin H_s ^ 4 * irgAsymMin p *
                irgVarMin p ^ 3) := by
            rw [Finset.sum_const, nsmul_eq_mul, irgNonSymPairCount_def]
        _ ≤ ∑ s ∈ irgNonSymPairs V p, _ := Finset.sum_le_sum hterm_ge
        _ ≤ ∑ s ∈ nonDiagSym2Finset V, _ := Finset.sum_le_sum_of_subset_of_nonneg hsub_NS
            fun t _ _ ↦ by
              have := (p t).2.1; have : 0 ≤ 1 - (p t : ℝ) := sub_nonneg.mpr (p t).2.2
              positivity
    linarith
  · have hzero : irgNonSymPairCount V p = 0 := by
      rw [irgNonSymPairCount_def, Finset.not_nonempty_iff_eq_empty.mp hNS, Finset.card_empty]
    rw [hzero]
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    exact mul_nonneg (by positivity) <| Finset.sum_nonneg fun s _ ↦ by
      have := (p s).2.1; have : 0 ≤ 1 - (p s : ℝ) := sub_nonneg.mpr (p s).2.2
      positivity

/-- Linear lower bound on the linear Hoeffding variance component. -/
theorem sum_irgLinearVariance_ge_linear (hH : IsProductGraphRKHS H H_s)
    (p : Sym2 V → unitInterval) :
    4 * kernelDiffMin H_s ^ 2 * irgAsymMin p * irgVarMin p * (irgNonSymPairCount V p : ℝ) ≤
      4 * ∑ s ∈ nonDiagSym2Finset V,
        (1 + 2 * ∑ s' ∈ (nonDiagSym2Finset V).erase s,
            |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ))) ^ 2 *
          (siteKernelDiff H_s s) ^ 2 * (1 - 2 * (p s : ℝ)) ^ 2 *
          ((p s : ℝ) * (1 - (p s : ℝ))) := by
  by_cases hNS : (irgNonSymPairs V p).Nonempty
  · obtain ⟨s₀, hs₀⟩ := id hNS
    have hs₀A : s₀ ∈ irgActivePairs V p := by
      obtain ⟨h1, h2, h3, _⟩ := mem_irgNonSymPairs_iff.mp hs₀
      exact mem_irgActivePairs_iff.mpr ⟨h1, h2, h3⟩
    have hs₀E : s₀ ∈ nonDiagSym2Finset V := (mem_irgActivePairs_iff.mp hs₀A).1
    have hd_pos := (kernelDiffMin_le_and_le_kernelDiffMax hH hs₀E).1
    have hp_pos := (irgVarMin_le_and_le_irgVarMax hs₀A).1
    have hasym_nn : 0 ≤ irgAsymMin p := (irgAsymMin_pos_and_le_one hNS).1.le
    have hsub_NS : irgNonSymPairs V p ⊆ nonDiagSym2Finset V := fun s hs ↦
      (mem_irgNonSymPairs_iff.mp hs).1
    have hterm_ge : ∀ s ∈ irgNonSymPairs V p,
        kernelDiffMin H_s ^ 2 * irgAsymMin p * irgVarMin p ≤
          (1 + 2 * ∑ s' ∈ (nonDiagSym2Finset V).erase s,
              |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ))) ^ 2 *
            (siteKernelDiff H_s s) ^ 2 * (1 - 2 * (p s : ℝ)) ^ 2 *
            ((p s : ℝ) * (1 - (p s : ℝ))) := by
      intro s hs
      have hsA : s ∈ irgActivePairs V p := by
        obtain ⟨h1, h2, h3, _⟩ := mem_irgNonSymPairs_iff.mp hs
        exact mem_irgActivePairs_iff.mpr ⟨h1, h2, h3⟩
      have h1_le : 1 ≤ (1 + 2 * ∑ s' ∈ (nonDiagSym2Finset V).erase s,
          |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ))) ^ 2 := by
        have hnn : 0 ≤ ∑ s' ∈ (nonDiagSym2Finset V).erase s,
            |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ)) :=
          Finset.sum_nonneg fun t _ ↦
            mul_nonneg (mul_nonneg (abs_nonneg _) (p t).2.1) (sub_nonneg.mpr (p t).2.2)
        nlinarith
      have hd_sq : kernelDiffMin H_s ^ 2 ≤ (siteKernelDiff H_s s) ^ 2 := by
        rw [← sq_abs (siteKernelDiff H_s s)]
        exact pow_le_pow_left₀ hd_pos.le
          (kernelDiffMin_le_and_le_kernelDiffMax hH (hsub_NS hs)).2.1 2
      have hasym_le : irgAsymMin p ≤ (1 - 2 * (p s : ℝ)) ^ 2 := by
        simp only [irgAsymMin, hNS, ↓reduceDIte]
        exact Finset.inf'_le (fun t ↦ (1 - 2 * (p t : ℝ)) ^ 2) hs
      have hp_le : irgVarMin p ≤ (p s : ℝ) * (1 - (p s : ℝ)) :=
        (irgVarMin_le_and_le_irgVarMax hsA).2.1
      have hprod1 := mul_le_mul h1_le hd_sq (by positivity) (by positivity)
      have hprod2 := mul_le_mul hasym_le hp_le hp_pos.le (sq_nonneg _)
      have hprod3 := mul_le_mul hprod1 hprod2 (by positivity) (by positivity)
      linarith
    have hsum_NS : (irgNonSymPairCount V p : ℝ) *
          (kernelDiffMin H_s ^ 2 * irgAsymMin p * irgVarMin p) ≤
        ∑ s ∈ nonDiagSym2Finset V,
          (1 + 2 * ∑ s' ∈ (nonDiagSym2Finset V).erase s,
              |siteKernelDiff H_s s'| * (p s' : ℝ) * (1 - (p s' : ℝ))) ^ 2 *
            (siteKernelDiff H_s s) ^ 2 * (1 - 2 * (p s : ℝ)) ^ 2 *
            ((p s : ℝ) * (1 - (p s : ℝ))) := by
      calc (irgNonSymPairCount V p : ℝ) * (kernelDiffMin H_s ^ 2 * irgAsymMin p * irgVarMin p)
          = ∑ _ ∈ irgNonSymPairs V p, (kernelDiffMin H_s ^ 2 * irgAsymMin p * irgVarMin p) := by
            rw [Finset.sum_const, nsmul_eq_mul, irgNonSymPairCount_def]
        _ ≤ ∑ s ∈ irgNonSymPairs V p, _ := Finset.sum_le_sum hterm_ge
        _ ≤ ∑ s ∈ nonDiagSym2Finset V, _ := Finset.sum_le_sum_of_subset_of_nonneg hsub_NS
            fun t _ _ ↦ by
              have := (p t).2.1; have : 0 ≤ 1 - (p t : ℝ) := sub_nonneg.mpr (p t).2.2
              positivity
    linarith
  · have hzero : irgNonSymPairCount V p = 0 := by
      rw [irgNonSymPairCount_def, Finset.not_nonempty_iff_eq_empty.mp hNS, Finset.card_empty]
    rw [hzero]
    simp only [Nat.cast_zero, mul_zero]
    exact mul_nonneg (by positivity) <| Finset.sum_nonneg fun s _ ↦ by
      have := (p s).2.1; have : 0 ≤ 1 - (p s : ℝ) := sub_nonneg.mpr (p s).2.2
      positivity

/-- Upper bound on the quadratic Hoeffding variance component in terms of `irgActivePairCount`,
`kernelDiffMax`, and `irgVarMax`. -/
theorem sum_irgQuadVariance_le (hH : IsProductGraphRKHS H H_s) (p : Sym2 V → unitInterval) :
    2 * ∑ s ∈ nonDiagSym2Finset V, ∑ s' ∈ (nonDiagSym2Finset V).erase s,
        (siteKernelDiff H_s s) ^ 2 * (siteKernelDiff H_s s') ^ 2 *
          (1 - 2 * (p s : ℝ)) ^ 2 * (1 - 2 * (p s' : ℝ)) ^ 2 *
          ((p s : ℝ) * (1 - (p s : ℝ))) * ((p s' : ℝ) * (1 - (p s' : ℝ))) ≤
      2 * (irgActivePairCount V p : ℝ) ^ 2 * kernelDiffMax H_s ^ 4 * irgVarMax p ^ 2 := by
  set E := nonDiagSym2Finset V
  set E₀ := irgActivePairs V p
  have hsubA : E₀ ⊆ E := fun s hs ↦ (mem_irgActivePairs_iff.mp hs).1
  have houter_eq : (∑ s ∈ E, ∑ s' ∈ E.erase s,
        (siteKernelDiff H_s s) ^ 2 * (siteKernelDiff H_s s') ^ 2 *
          (1 - 2 * (p s : ℝ)) ^ 2 * (1 - 2 * (p s' : ℝ)) ^ 2 *
          ((p s : ℝ) * (1 - (p s : ℝ))) * ((p s' : ℝ) * (1 - (p s' : ℝ)))) =
      ∑ s ∈ E₀, ∑ s' ∈ E₀.erase s,
        (siteKernelDiff H_s s) ^ 2 * (siteKernelDiff H_s s') ^ 2 *
          (1 - 2 * (p s : ℝ)) ^ 2 * (1 - 2 * (p s' : ℝ)) ^ 2 *
          ((p s : ℝ) * (1 - (p s : ℝ))) * ((p s' : ℝ) * (1 - (p s' : ℝ))) := by
    rw [← Finset.sum_subset hsubA]
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [← Finset.sum_subset (Finset.erase_subset_erase s hsubA)]
      intro s' hs' hnot
      have hna : s' ∉ E₀ := fun hc ↦ hnot (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hs').1, hc⟩)
      rcases prob_eq_zero_or_one_of_notMem_irgActivePairs (Finset.mem_erase.mp hs').2 hna with
        h0 | h1
      · simp [h0]
      · simp [h1]
    · intro s hs hna
      refine Finset.sum_eq_zero fun s' _ ↦ ?_
      rcases prob_eq_zero_or_one_of_notMem_irgActivePairs hs hna with h0 | h1
      · simp [h0]
      · simp [h1]
  rw [houter_eq]
  have hterm_le : ∀ s ∈ E₀, ∀ s' ∈ E₀.erase s,
      (siteKernelDiff H_s s) ^ 2 * (siteKernelDiff H_s s') ^ 2 *
          (1 - 2 * (p s : ℝ)) ^ 2 * (1 - 2 * (p s' : ℝ)) ^ 2 *
          ((p s : ℝ) * (1 - (p s : ℝ))) * ((p s' : ℝ) * (1 - (p s' : ℝ))) ≤
        kernelDiffMax H_s ^ 4 * irgVarMax p ^ 2 := by
    intro s hs s' hs'
    have hs'A : s' ∈ E₀ := (Finset.mem_erase.mp hs').2
    have hsE : s ∈ E := hsubA hs
    have hs'E : s' ∈ E := hsubA hs'A
    have hd_s : (siteKernelDiff H_s s) ^ 2 ≤ kernelDiffMax H_s ^ 2 := by
      rw [← sq_abs (siteKernelDiff H_s s)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (kernelDiffMin_le_and_le_kernelDiffMax hH hsE).2.2.1 2
    have hd_s' : (siteKernelDiff H_s s') ^ 2 ≤ kernelDiffMax H_s ^ 2 := by
      rw [← sq_abs (siteKernelDiff H_s s')]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (kernelDiffMin_le_and_le_kernelDiffMax hH hs'E).2.2.1 2
    have hasym_s : (1 - 2 * (p s : ℝ)) ^ 2 ≤ 1 := by nlinarith [(p s).2.1, (p s).2.2]
    have hasym_s' : (1 - 2 * (p s' : ℝ)) ^ 2 ≤ 1 := by nlinarith [(p s').2.1, (p s').2.2]
    have hp_s : (p s : ℝ) * (1 - (p s : ℝ)) ≤ irgVarMax p :=
      (irgVarMin_le_and_le_irgVarMax hs).2.2.1
    have hp_s' : (p s' : ℝ) * (1 - (p s' : ℝ)) ≤ irgVarMax p :=
      (irgVarMin_le_and_le_irgVarMax hs'A).2.2.1
    have hp_max_nn : 0 ≤ irgVarMax p :=
      le_trans (irgVarMin_le_and_le_irgVarMax hs).1.le
        ((irgVarMin_le_and_le_irgVarMax hs).2.1.trans hp_s)
    have hd_prod : (siteKernelDiff H_s s) ^ 2 * (siteKernelDiff H_s s') ^ 2 ≤
        kernelDiffMax H_s ^ 4 := by
      have h := mul_le_mul hd_s hd_s' (sq_nonneg _) (sq_nonneg _)
      linarith [show kernelDiffMax H_s ^ 2 * kernelDiffMax H_s ^ 2 = kernelDiffMax H_s ^ 4 by ring]
    have hasym_prod : (1 - 2 * (p s : ℝ)) ^ 2 * (1 - 2 * (p s' : ℝ)) ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (1 - 2 * (p s : ℝ)), sq_nonneg (1 - 2 * (p s' : ℝ)), hasym_s, hasym_s']
    have hp_prod : ((p s : ℝ) * (1 - (p s : ℝ))) * ((p s' : ℝ) * (1 - (p s' : ℝ))) ≤
        irgVarMax p ^ 2 := by
      have h := mul_le_mul hp_s hp_s' (mul_nonneg (p s').2.1 (sub_nonneg.mpr (p s').2.2)) hp_max_nn
      linarith [show irgVarMax p * irgVarMax p = irgVarMax p ^ 2 by ring]
    have h12 := mul_le_mul hd_prod hasym_prod (by positivity) (by positivity)
    have h123 := mul_le_mul h12 hp_prod (by
      have := (p s).2.1; have : 0 ≤ 1 - (p s : ℝ) := sub_nonneg.mpr (p s).2.2
      have := (p s').2.1; have : 0 ≤ 1 - (p s' : ℝ) := sub_nonneg.mpr (p s').2.2
      positivity) (by positivity)
    linarith
  have hsum_le : (∑ s ∈ E₀, ∑ s' ∈ E₀.erase s,
      (siteKernelDiff H_s s) ^ 2 * (siteKernelDiff H_s s') ^ 2 *
        (1 - 2 * (p s : ℝ)) ^ 2 * (1 - 2 * (p s' : ℝ)) ^ 2 *
        ((p s : ℝ) * (1 - (p s : ℝ))) * ((p s' : ℝ) * (1 - (p s' : ℝ)))) ≤
      (irgActivePairCount V p : ℝ) ^ 2 * (kernelDiffMax H_s ^ 4 * irgVarMax p ^ 2) := by
    calc (∑ s ∈ E₀, ∑ s' ∈ E₀.erase s, _)
        ≤ ∑ s ∈ E₀, ∑ _ ∈ E₀.erase s, (kernelDiffMax H_s ^ 4 * irgVarMax p ^ 2) :=
          Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum (hterm_le s hs)
      _ ≤ ∑ _ ∈ E₀, (irgActivePairCount V p : ℝ) * (kernelDiffMax H_s ^ 4 * irgVarMax p ^ 2) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [irgActivePairCount_def]
          exact Nat.cast_le.mpr (Finset.card_erase_le)
      _ = (irgActivePairCount V p : ℝ) ^ 2 * (kernelDiffMax H_s ^ 4 * irgVarMax p ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, irgActivePairCount_def]
          ring
  linarith

/-- Sharp cubic variance lower bound for `irgGKSSSq H p` under `IsProductGraphRKHS`, valid
unconditionally for all finite vertex types `V` and edge probabilities `p`. -/
theorem variance_irgGKSSSq_ge_cubic (hH : IsProductGraphRKHS H H_s)
    (p : Sym2 V → unitInterval) :
    16 * kernelDiffMin H_s ^ 4 * irgAsymMin p * irgVarMin p ^ 3 *
        (irgNonSymPairCount V p : ℝ) * (irgActivePairCount V p : ℝ) ^ 2 /
        ((Fintype.card V).choose 2 : ℝ) ^ 4 ≤
      variance (irgGKSSSq H p) (inhomogeneousRandomMeasure V p) := by
  by_cases hN : (Fintype.card V).choose 2 = 0
  · simp only [hN, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      div_zero]
    exact variance_nonneg _ _
  · have hN_pos : 0 < ((Fintype.card V).choose 2 : ℝ) ^ 4 :=
      pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)) 4
    rw [div_le_iff₀ hN_pos, mul_comm _ (((Fintype.card V).choose 2 : ℝ) ^ 4),
      variance_irgGKSSSq_eq hH p]
    have hlin := sum_irgLinearVariance_ge_cubic hH p
    have hquad_nn : 0 ≤ 2 * ∑ s ∈ nonDiagSym2Finset V, ∑ s' ∈ (nonDiagSym2Finset V).erase s,
        (siteKernelDiff H_s s) ^ 2 * (siteKernelDiff H_s s') ^ 2 *
          (1 - 2 * (p s : ℝ)) ^ 2 * (1 - 2 * (p s' : ℝ)) ^ 2 *
          ((p s : ℝ) * (1 - (p s : ℝ))) * ((p s' : ℝ) * (1 - (p s' : ℝ))) :=
      mul_nonneg zero_le_two <| Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun s' _ ↦ by
        have := (p s).2.1; have : 0 ≤ 1 - (p s : ℝ) := sub_nonneg.mpr (p s).2.2
        have := (p s').2.1; have : 0 ≤ 1 - (p s' : ℝ) := sub_nonneg.mpr (p s').2.2
        positivity
    linarith

/-- Cubic `N_0³` variance lower bound under a uniform asymmetry margin
`∀ s ∈ irgActivePairs V p, γ ≤ |1 - 2 p_s|` (`γ > 0`). -/
theorem variance_irgGKSSSq_ge_cubic_of_asym_bound (hH : IsProductGraphRKHS H H_s)
    {p : Sym2 V → unitInterval} {γ : ℝ} (hγ : 0 < γ)
    (hasym : ∀ s ∈ irgActivePairs V p, γ ≤ |1 - 2 * (p s : ℝ)|) :
    16 * kernelDiffMin H_s ^ 4 * γ ^ 2 * irgVarMin p ^ 3 *
        (irgActivePairCount V p : ℝ) ^ 3 /
        ((Fintype.card V).choose 2 : ℝ) ^ 4 ≤
      variance (irgGKSSSq H p) (inhomogeneousRandomMeasure V p) := by
  have hne_half : ∀ s ∈ irgActivePairs V p, (p s : ℝ) ≠ 1 / 2 := fun s hs hEq ↦ by
    have h := hasym s hs; rw [hEq] at h; norm_num at h; linarith
  have hcnt := irgNonSymPairCount_eq_irgActivePairCount hne_half
  by_cases hA : (irgActivePairs V p).Nonempty
  · have hNS : (irgNonSymPairs V p).Nonempty := by
      obtain ⟨s, hs⟩ := hA
      obtain ⟨h1, h2, h3⟩ := mem_irgActivePairs_iff.mp hs
      exact ⟨s, mem_irgNonSymPairs_iff.mpr ⟨h1, h2, h3, hne_half s hs⟩⟩
    have hγ_le : γ ^ 2 ≤ irgAsymMin p := by
      simp only [irgAsymMin, hNS, ↓reduceDIte]
      refine (Finset.le_inf'_iff hNS _).mpr fun s hs ↦ ?_
      obtain ⟨h1, h2, h3, _⟩ := mem_irgNonSymPairs_iff.mp hs
      rw [← sq_abs (1 - 2 * (p s : ℝ))]
      exact pow_le_pow_left₀ hγ.le (hasym s (mem_irgActivePairs_iff.mpr ⟨h1, h2, h3⟩)) 2
    obtain ⟨s₀, hs₀⟩ := hA
    have hp_nn : 0 ≤ irgVarMin p := (irgVarMin_le_and_le_irgVarMax hs₀).1.le
    refine le_trans ?_ (variance_irgGKSSSq_ge_cubic hH p)
    rw [hcnt]
    have hrew : 16 * kernelDiffMin H_s ^ 4 * irgAsymMin p * irgVarMin p ^ 3 *
          (irgActivePairCount V p : ℝ) * (irgActivePairCount V p : ℝ) ^ 2 =
        irgAsymMin p * (16 * kernelDiffMin H_s ^ 4 * irgVarMin p ^ 3 *
          (irgActivePairCount V p : ℝ) ^ 3) := by ring
    have hrew' : 16 * kernelDiffMin H_s ^ 4 * γ ^ 2 * irgVarMin p ^ 3 *
          (irgActivePairCount V p : ℝ) ^ 3 =
        γ ^ 2 * (16 * kernelDiffMin H_s ^ 4 * irgVarMin p ^ 3 *
          (irgActivePairCount V p : ℝ) ^ 3) := by ring
    rw [hrew, hrew']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hγ_le (by positivity))
      (by positivity)
  · have hzero : irgActivePairCount V p = 0 := by
      rw [irgActivePairCount_def, Finset.not_nonempty_iff_eq_empty.mp hA, Finset.card_empty]
    rw [hzero]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div]
    exact variance_nonneg _ _

/-- Sharp linear variance lower bound for `irgGKSSSq H p` under `IsProductGraphRKHS`, capturing
sparse regimes where `N * p → 0` as well as dense regimes. -/
theorem variance_irgGKSSSq_ge_linear (hH : IsProductGraphRKHS H H_s)
    (p : Sym2 V → unitInterval) :
    4 * kernelDiffMin H_s ^ 2 * irgAsymMin p * irgVarMin p *
        (irgNonSymPairCount V p : ℝ) /
        ((Fintype.card V).choose 2 : ℝ) ^ 4 ≤
      variance (irgGKSSSq H p) (inhomogeneousRandomMeasure V p) := by
  by_cases hN : (Fintype.card V).choose 2 = 0
  · simp only [hN, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      div_zero]
    exact variance_nonneg _ _
  · have hN_pos : 0 < ((Fintype.card V).choose 2 : ℝ) ^ 4 :=
      pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)) 4
    rw [div_le_iff₀ hN_pos, mul_comm _ (((Fintype.card V).choose 2 : ℝ) ^ 4),
      variance_irgGKSSSq_eq hH p]
    have hlin := sum_irgLinearVariance_ge_linear hH p
    have hquad_nn : 0 ≤ 2 * ∑ s ∈ nonDiagSym2Finset V, ∑ s' ∈ (nonDiagSym2Finset V).erase s,
        (siteKernelDiff H_s s) ^ 2 * (siteKernelDiff H_s s') ^ 2 *
          (1 - 2 * (p s : ℝ)) ^ 2 * (1 - 2 * (p s' : ℝ)) ^ 2 *
          ((p s : ℝ) * (1 - (p s : ℝ))) * ((p s' : ℝ) * (1 - (p s' : ℝ))) :=
      mul_nonneg zero_le_two <| Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun s' _ ↦ by
        have := (p s).2.1; have : 0 ≤ 1 - (p s : ℝ) := sub_nonneg.mpr (p s).2.2
        have := (p s').2.1; have : 0 ≤ 1 - (p s' : ℝ) := sub_nonneg.mpr (p s').2.2
        positivity
    linarith

end SummaryAndBounds

/-! ### 4. Concrete Gaussian-Kernel Counterexample and Positive-Variance Witness -/

section Witnesses

/-- Concrete counterexample on `GaussianGraphRKHS (Fin 3) 1` showing that at `p ≡ 1 / 2`, the
variance of `irgGKSSSq` vanishes (`0`) whereas the asymmetry-free expression
`32 * N_0³ / N⁴ * d_min⁴ * p_min³` is strictly positive. -/
theorem variance_irgGKSSSq_gaussianGraphRKHS_half_eq_zero :
    let p : Sym2 (Fin 3) → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
    variance (irgGKSSSq (GaussianGraphRKHS (Fin 3) 1) p)
        (inhomogeneousRandomMeasure (Fin 3) p) = 0 ∧
      0 < 32 * (irgActivePairCount (Fin 3) p : ℝ) ^ 3 /
        ((Fintype.card (Fin 3)).choose 2 : ℝ) ^ 4 *
        kernelDiffMin (fun _ : Sym2 (Fin 3) ↦ GaussianSiteRKHS 1) ^ 4 * irgVarMin p ^ 3 := by
  intro p
  have hH := isProductGraphRKHS_gaussianGraphRKHS (Fin 3) (σ := 1) one_ne_zero
  have hs01 : s((0 : Fin 3), 1) ∈ nonDiagSym2Finset (Fin 3) := by decide
  have hs01A : s((0 : Fin 3), 1) ∈ irgActivePairs (Fin 3) p := by
    rw [mem_irgActivePairs_iff]; exact ⟨hs01, by norm_num [p], by norm_num [p]⟩
  refine ⟨?_, ?_⟩
  · have hnot : ¬ 0 < variance (irgGKSSSq (GaussianGraphRKHS (Fin 3) 1) p)
        (inhomogeneousRandomMeasure (Fin 3) p) := by
      rw [variance_irgGKSSSq_pos_iff hH p]
      rintro ⟨s, _, _, hhalf, _⟩
      exact hhalf rfl
    exact le_antisymm (not_lt.mp hnot) (variance_nonneg _ _)
  · have hd := (kernelDiffMin_le_and_le_kernelDiffMax hH hs01).1
    have hp := (irgVarMin_le_and_le_irgVarMax hs01A).1
    have hcnt : 0 < (irgActivePairCount (Fin 3) p : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hs01A⟩)
    have hN : 0 < ((Fintype.card (Fin 3)).choose 2 : ℝ) := by norm_num
    positivity

/-- Concrete positive-variance witness on `GaussianGraphRKHS (Fin 3) 1` at `p ≡ 1 / 4`. -/
theorem variance_irgGKSSSq_gaussianGraphRKHS_quarter_pos :
    let p : Sym2 (Fin 3) → unitInterval := fun _ ↦ ⟨1 / 4, by norm_num, by norm_num⟩
    0 < variance (irgGKSSSq (GaussianGraphRKHS (Fin 3) 1) p)
      (inhomogeneousRandomMeasure (Fin 3) p) := by
  intro p
  have hH := isProductGraphRKHS_gaussianGraphRKHS (Fin 3) (σ := 1) one_ne_zero
  rw [variance_irgGKSSSq_pos_iff hH p]
  refine ⟨s((0 : Fin 3), 1), by decide, ?_, ?_, ?_⟩ <;> norm_num [p]

end Witnesses

end Papers.arxiv_2505_21580
