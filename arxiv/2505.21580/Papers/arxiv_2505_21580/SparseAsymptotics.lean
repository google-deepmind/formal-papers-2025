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

public import Papers.arxiv_2505_21580.NormalApprox

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Sparse-Regime Asymptotic Normality and Kolmogorov–Smirnov Normal Approximation

This module formalizes the uniform-parameter sparse `1`-Wasserstein normal approximation bound,
asymptotic normality of the standardized `IRG-gKSS²` statistic across sparse (`p(n) ≫ n⁻²`) and
dense regimes as the expected number of edges diverges, and the Kolmogorov–Smirnov normal
approximation bounds and convergence from Anum Fatima and Gesine Reinert, *A Pure Hypothesis Test
for Inhomogeneous Random Graph Models Based on a Kernelised Stein Discrepancy*
(`arXiv:2505.21580v3`).

## Main declarations

- **Sparse-regime uniform `1`-Wasserstein bound and asymptotic normality (`p(n) ≫ n⁻²`)**:
  `wassersteinEDist_irgStandardizedGKSSSq_sparse_le_of_bounds`,
  `tendsto_wassersteinEDist_irgStandardizedGKSSSq_zero_of_asym`,
  `tendsto_wassersteinEDist_irgStandardizedGKSSSq_sparse_zero`.
- **Kolmogorov–Smirnov normal approximation bounds and convergence**:
  `kolmogorovSmirnovDist_irgStandardizedGKSSSq_sparse_le`,
  `kolmogorovSmirnovDist_irgStandardizedGKSSSq_active_le`,
  `kolmogorovSmirnovDist_irgStandardizedGKSSSq_le`,
  `tendsto_kolmogorovSmirnovDist_irgStandardizedGKSSSq_sparse_zero`.

## Source correspondence

`Paper_arXiv.tex` (`arXiv:2505.21580v3`):
- Section 5 Remark 5.3(1) (`\label{rem:sssparse}`, line 437) and Section A Remark A.1
  (`\label{rem:sparsetoo}`, lines 651–664):
  `wassersteinEDist_irgStandardizedGKSSSq_sparse_le_of_bounds`,
  `tendsto_wassersteinEDist_irgStandardizedGKSSSq_zero_of_asym`,
  `tendsto_wassersteinEDist_irgStandardizedGKSSSq_sparse_zero`.
- Section A Remark A.2 (`\label{rem:power}`, `\eqref{eq:dtv}`, lines 937–941):
  `kolmogorovSmirnovDist_irgStandardizedGKSSSq_sparse_le`,
  `kolmogorovSmirnovDist_irgStandardizedGKSSSq_active_le`,
  `kolmogorovSmirnovDist_irgStandardizedGKSSSq_le`,
  `tendsto_kolmogorovSmirnovDist_irgStandardizedGKSSSq_sparse_zero`.

## Formalization Notes

None beyond the symmetric-probability (`p_s = 1 / 2`) non-degeneracy condition documented in
`VarianceBounds` and `NormalApprox` (which is satisfied automatically in the sparse regime
`p_scale n → 0`).
-/

@[expose] public section

namespace Papers.arxiv_2505_21580

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Finset InnerProductSpace Topology

/-! ### 1. Sparse-Regime Uniform Bound and Asymptotic Normality (`p(n) ≫ n⁻²`) -/

section SparseRegime

/-- Uniform-parameter sparse `1`-Wasserstein normal approximation bound with scalar constant
`irgUniformSparseConst d_min d_max p_min p_max γ` divided by `√(N_0 * p_min)`. -/
theorem wassersteinEDist_irgStandardizedGKSSSq_sparse_le_of_bounds
    {V : Type*} [Fintype V] [DecidableEq V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (SimpleGraph V) ℝ]
    {H_s : Sym2 V → Type*} [∀ s, NormedAddCommGroup (H_s s)]
    [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
    [∀ s, RKHS ℝ (H_s s) Bool ℝ] (hH : IsProductGraphRKHS H H_s)
    {p : Sym2 V → unitInterval} (hA : (irgActivePairs V p).Nonempty)
    {d_min d_max p_min p_max γ : ℝ} (hd_min : 0 < d_min) (hp_min : 0 < p_min) (hγ : 0 < γ)
    (hd_bounds : ∀ s ∈ nonDiagSym2Finset V,
      d_min ≤ |siteKernelDiff H_s s| ∧ |siteKernelDiff H_s s| ≤ d_max)
    (hp_bounds : ∀ s ∈ irgActivePairs V p,
      p_min ≤ (p s : ℝ) * (1 - (p s : ℝ)) ∧ (p s : ℝ) * (1 - (p s : ℝ)) ≤ p_max ∧
        γ ≤ |1 - 2 * (p s : ℝ)|) :
    TauCeti.wassersteinEDist 1
        ((inhomogeneousRandomMeasure V p).map (irgStandardizedGKSSSq H p))
        (gaussianReal 0 1) ≤
      ENNReal.ofReal
        (irgUniformSparseConst d_min d_max p_min p_max γ /
          Real.sqrt ((irgActivePairCount V p : ℝ) * p_min)) := by
  have hasym : ∀ s ∈ irgActivePairs V p, (p s : ℝ) ≠ 1 / 2 := fun s hs hEq ↦ by
    have h := (hp_bounds s hs).2.2; rw [hEq] at h; norm_num at h; linarith
  refine (wassersteinEDist_irgStandardizedGKSSSq_sparse_le hH hA hasym).trans
    (ENNReal.ofReal_le_ofReal ?_)
  obtain ⟨s₀, hs₀A⟩ := id hA
  obtain ⟨hs₀E, hp₀0, hp₀1⟩ := mem_irgActivePairs_iff.mp hs₀A
  have hneE : (nonDiagSym2Finset V).Nonempty := ⟨s₀, hs₀E⟩
  have hNS : (irgNonSymPairs V p).Nonempty :=
    ⟨s₀, mem_irgNonSymPairs_iff.mpr ⟨hs₀E, hp₀0, hp₀1, hasym s₀ hs₀A⟩⟩
  have hN₀_pos : 0 < (irgActivePairCount V p : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s₀, hs₀A⟩)
  have hd_min_le : d_min ≤ kernelDiffMin H_s := by
    rw [kernelDiffMin_def]; simp only [hneE, ↓reduceDIte]
    exact (Finset.le_inf'_iff hneE _).mpr fun s hs ↦ (hd_bounds s hs).1
  have hd_max_le : kernelDiffMax H_s ≤ d_max := by
    rw [kernelDiffMax_def]; simp only [hneE, ↓reduceDIte]
    exact (Finset.sup'_le_iff hneE _).mpr fun s hs ↦ (hd_bounds s hs).2
  have hp_min_le : p_min ≤ irgVarMin p := by
    rw [irgVarMin_def]; simp only [hA, ↓reduceDIte]
    exact (Finset.le_inf'_iff hA _).mpr fun s hs ↦ (hp_bounds s hs).1
  have hp_max_le : irgVarMax p ≤ p_max := by
    rw [irgVarMax_def]; simp only [hneE, ↓reduceDIte]
    refine (Finset.sup'_le_iff hneE _).mpr fun s hs ↦ ?_
    by_cases hsA : s ∈ irgActivePairs V p
    · exact (hp_bounds s hsA).2.1
    · rw [mem_irgActivePairs_iff, not_and_or] at hsA
      rcases hsA with h | h
      · exact (h hs).elim
      · rw [not_and_or, not_lt, not_lt] at h
        have hpmax_nn : 0 ≤ p_max :=
          hp_min.le.trans ((hp_bounds s₀ hs₀A).1.trans (hp_bounds s₀ hs₀A).2.1)
        rcases h with hle0 | hge1
        · simp [le_antisymm hle0 (p s).2.1, hpmax_nn]
        · simp [le_antisymm (p s).2.2 hge1, hpmax_nn]
  have hγ_le : γ ≤ Real.sqrt (irgAsymMin p) := by
    have hsq : γ ^ 2 ≤ irgAsymMin p := by
      rw [irgAsymMin_def]; simp only [hNS, ↓reduceDIte]
      refine (Finset.le_inf'_iff hNS _).mpr fun s hs ↦ ?_
      obtain ⟨h1, h2, h3, _⟩ := mem_irgNonSymPairs_iff.mp hs
      rw [← sq_abs (1 - 2 * (p s : ℝ))]
      exact pow_le_pow_left₀ hγ.le (hp_bounds s (mem_irgActivePairs_iff.mpr ⟨h1, h2, h3⟩)).2.2 2
    exact (Real.sqrt_sq hγ.le).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hd_rat : kernelDiffMax H_s / kernelDiffMin H_s ≤ d_max / d_min :=
    div_le_div₀ (hd_min.le.trans ((hd_bounds s₀ hs₀E).1.trans (hd_bounds s₀ hs₀E).2))
      hd_max_le hd_min hd_min_le
  have hp_rat : irgVarMin p ≤ irgVarMax p ∧ irgVarMax p / irgVarMin p ≤ p_max / p_min :=
    ⟨(irgVarMin_le_and_le_irgVarMax hs₀A).2.1.trans (irgVarMin_le_and_le_irgVarMax hs₀A).2.2.1,
      div_le_div₀ (hp_min.le.trans ((hp_bounds s₀ hs₀A).1.trans (hp_bounds s₀ hs₀A).2.1))
        hp_max_le hp_min hp_min_le⟩
  have hd_rat_nn : 0 ≤ kernelDiffMax H_s / kernelDiffMin H_s :=
    div_nonneg (le_trans (abs_nonneg _) (kernelDiffMin_le_and_le_kernelDiffMax hH hs₀E).2.2.1)
      (hd_min.trans_le hd_min_le).le
  have hp_rat_nn : 0 ≤ irgVarMax p / irgVarMin p :=
    div_nonneg (le_trans hp_min.le (hp_min_le.trans hp_rat.1)) (hp_min.trans_le hp_min_le).le
  have hprod_rat : (kernelDiffMax H_s / kernelDiffMin H_s) ^ 2 * (irgVarMax p / irgVarMin p) ≤
      (d_max / d_min) ^ 2 * (p_max / p_min) :=
    mul_le_mul (pow_le_pow_left₀ hd_rat_nn hd_rat 2) hp_rat.2 hp_rat_nn (sq_nonneg _)
  have hsparse_le : irgSparseApproxConst H_s p ≤
      irgUniformSparseConst d_min d_max p_min p_max γ := by
    rw [irgSparseApproxConst_def, irgUniformSparseConst_def]
    refine div_le_div₀ ?_ ?_ hγ hγ_le
    · have : 0 ≤ p_max / p_min := hp_rat_nn.trans hp_rat.2
      have : 0 ≤ d_max / d_min := hd_rat_nn.trans hd_rat
      positivity
    · exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hd_rat hprod_rat) (by positivity))
        (div_le_div_of_nonneg_right hprod_rat (by positivity))
  have hsparse_u_nn : 0 ≤ irgUniformSparseConst d_min d_max p_min p_max γ := by
    have : 0 ≤ p_max / p_min := hp_rat_nn.trans hp_rat.2
    have : 0 ≤ d_max / d_min := hd_rat_nn.trans hd_rat
    rw [irgUniformSparseConst_def]; positivity
  exact div_le_div₀ hsparse_u_nn hsparse_le (Real.sqrt_pos.mpr (mul_pos hN₀_pos hp_min))
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hp_min_le hN₀_pos.le))

private lemma sq_div_four_le_choose_two {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) ^ 2 / 4 ≤ (m.choose 2 : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hsub : 2 + k - 1 = 1 + k := by omega
  have heven : 2 ∣ (2 + k) * (1 + k) := by
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨(1 + j) * (1 + 2 * j), by ring⟩
    · exact ⟨(2 + 2 * j + 1) * (1 + j), by ring⟩
  have hmul : 2 * (2 + k).choose 2 = (2 + k) * (1 + k) := by
    rw [Nat.choose_two_right, hsub, Nat.mul_div_cancel' heven]
  have hcast : (2 : ℝ) * ((2 + k).choose 2 : ℝ) = ((2 + k : ℕ) : ℝ) * ((1 + k : ℕ) : ℝ) := by
    exact_mod_cast hmul
  push_cast at hcast ⊢
  nlinarith

private lemma tendsto_const_div_sqrt_zero (K : ℝ) {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) :
    Tendsto (fun n ↦ K / Real.sqrt (u n)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let B : ℝ := (|K| / ε + 1) ^ 2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_atTop.mp hu) B)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hu_ge : B ≤ u n := hN₀ n hn
  have hsqrt_pos : 0 < |K| / ε + 1 := by positivity
  have hsqrt_ge : |K| / ε + 1 ≤ Real.sqrt (u n) :=
    (Real.sqrt_sq hsqrt_pos.le).symm.trans_le (Real.sqrt_le_sqrt hu_ge)
  have hrt_pos : 0 < Real.sqrt (u n) := lt_of_lt_of_le hsqrt_pos hsqrt_ge
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hrt_pos]
  exact (div_lt_iff₀ hrt_pos).mpr (by
    have h1 : |K| < ε * (|K| / ε + 1) := by
      rw [mul_add, mul_div_cancel₀ _ hε.ne', mul_one]; linarith
    nlinarith)

/-- **Asymptotic Normality of `irgStandardizedGKSSSq` Across Sparse and Dense Regimes**: for any
sequence of inhomogeneous random graphs on `V n` with uniform product-kernel bounds, active-pair
edge probabilities comparable to `p_scale n` with `C * p_scale n ≤ 1 - δ` (`0 < δ`) and asymmetry
`γ > 0`, active-pair fraction `N_0(n) ≥ f * (card (V n)).choose 2`, and diverging expected edge
scale `(card (V n))² * p_scale n → ∞` (`p(n) ≫ n⁻²`), the `1`-Wasserstein distance to `N(0, 1)`
converges to `0`. -/
theorem tendsto_wassersteinEDist_irgStandardizedGKSSSq_zero_of_asym
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℝ (H n)]
    [∀ n, CompleteSpace (H n)] [∀ n, RKHS ℝ (H n) (SimpleGraph (V n)) ℝ]
    {H_s : (n : ℕ) → Sym2 (V n) → Type*} [∀ n s, NormedAddCommGroup (H_s n s)]
    [∀ n s, InnerProductSpace ℝ (H_s n s)] [∀ n s, CompleteSpace (H_s n s)]
    [∀ n s, RKHS ℝ (H_s n s) Bool ℝ] (hH : ∀ n, IsProductGraphRKHS (H n) (H_s n))
    {p : (n : ℕ) → Sym2 (V n) → unitInterval} {p_scale : ℕ → ℝ}
    {d_min d_max c C δ f γ : ℝ} (hd_min : 0 < d_min) (hc : 0 < c) (hcC : c ≤ C)
    (hδ : 0 < δ) (hf : 0 < f) (hγ : 0 < γ)
    (hupper : ∀ᶠ n in atTop, C * p_scale n ≤ 1 - δ)
    (hd : ∀ᶠ n in atTop, ∀ s ∈ nonDiagSym2Finset (V n),
      d_min ≤ |siteKernelDiff (H_s n) s| ∧ |siteKernelDiff (H_s n) s| ≤ d_max)
    (hp : ∀ᶠ n in atTop, ∀ s ∈ irgActivePairs (V n) (p n),
      c * p_scale n ≤ (p n s : ℝ) ∧ (p n s : ℝ) ≤ C * p_scale n ∧ γ ≤ |1 - 2 * (p n s : ℝ)|)
    (hN₀ : ∀ᶠ n in atTop,
      f * ((Fintype.card (V n)).choose 2 : ℝ) ≤ (irgActivePairCount (V n) (p n) : ℝ))
    (hdiv : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ) ^ 2 * p_scale n) atTop atTop) :
    Tendsto
      (fun n ↦ TauCeti.wassersteinEDist 1
        ((inhomogeneousRandomMeasure (V n) (p n)).map (irgStandardizedGKSSSq (H n) (p n)))
        (gaussianReal 0 1))
      atTop (nhds 0) := by
  have hC_pos : 0 < C := lt_of_lt_of_le hc hcC
  let K_const : ℝ := irgUniformSparseConst d_min d_max (c * min δ 1) C γ
  let u : ℕ → ℝ := fun n ↦ (f * (c * min δ 1) / 4) * ((Fintype.card (V n) : ℝ) ^ 2 * p_scale n)
  have hu_top : Tendsto u atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) hdiv
  have hlim_real : Tendsto (fun n ↦ K_const / Real.sqrt (u n)) atTop (nhds 0) :=
    tendsto_const_div_sqrt_zero K_const hu_top
  have hlim_enn : Tendsto (fun n ↦ ENNReal.ofReal (K_const / Real.sqrt (u n))) atTop (nhds 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim_real
  have hbig : ∀ᶠ n in atTop, max 1 (4 / C) ≤ (Fintype.card (V n) : ℝ) ^ 2 * p_scale n :=
    (tendsto_atTop.mp hdiv) (max 1 (4 / C))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_enn
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hupper, hd, hp, hN₀, hbig] with n hn_up hn_d hn_p hn_N₀ hn_big
  have hprod_ge1 : 1 ≤ (Fintype.card (V n) : ℝ) ^ 2 * p_scale n :=
    le_trans (le_max_left _ _) hn_big
  have hp_pos : 0 < p_scale n := by
    by_contra hle
    have hnonpos : (Fintype.card (V n) : ℝ) ^ 2 * p_scale n ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_lt.mp hle)
    linarith
  have hCp_le1 : C * p_scale n ≤ 1 := by
    by_cases hδ1 : δ ≤ 1
    · linarith
    · linarith [mul_pos hC_pos hp_pos]
  have hcard2 : 2 ≤ Fintype.card (V n) := by
    have hprod_ge4 : 4 / C ≤ (Fintype.card (V n) : ℝ) ^ 2 * p_scale n :=
      le_trans (le_max_right _ _) hn_big
    have hsq_ge4 : (4 : ℝ) ≤ (Fintype.card (V n) : ℝ) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hprod_ge4 hC_pos.le
      rw [mul_div_cancel₀ 4 hC_pos.ne'] at h1
      have h2 : C * ((Fintype.card (V n) : ℝ) ^ 2 * p_scale n) =
          (Fintype.card (V n) : ℝ) ^ 2 * (C * p_scale n) := by ring
      rw [h2] at h1
      nlinarith [sq_nonneg (Fintype.card (V n) : ℝ)]
    by_contra hlt
    replace hlt := Nat.lt_of_not_le hlt
    interval_cases Fintype.card (V n) <;> norm_num at hsq_ge4
  have hch_ge : (Fintype.card (V n) : ℝ) ^ 2 / 4 ≤ ((Fintype.card (V n)).choose 2 : ℝ) :=
    sq_div_four_le_choose_two hcard2
  have hch_pos : 0 < ((Fintype.card (V n)).choose 2 : ℝ) := by
    have : (2 : ℝ) ≤ (Fintype.card (V n) : ℝ) := Nat.ofNat_le_cast.mpr hcard2
    nlinarith
  have hN₀_pos : 0 < (irgActivePairCount (V n) (p n) : ℝ) :=
    lt_of_lt_of_le (mul_pos hf hch_pos) hn_N₀
  have hA : (irgActivePairs (V n) (p n)).Nonempty := by
    rw [irgActivePairCount_def] at hN₀_pos
    exact Finset.card_pos.mp (Nat.cast_pos.mp hN₀_pos)
  set δ' := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
  have hp_var_bounds : ∀ s ∈ irgActivePairs (V n) (p n),
      (c * δ' * p_scale n) ≤ (p n s : ℝ) * (1 - (p n s : ℝ)) ∧
        (p n s : ℝ) * (1 - (p n s : ℝ)) ≤ C * p_scale n ∧
        γ ≤ |1 - 2 * (p n s : ℝ)| := fun s hs ↦ by
    obtain ⟨hlo, hhi, hgam⟩ := hn_p s hs
    have h1ms : δ' ≤ 1 - (p n s : ℝ) := by
      have : δ' ≤ δ := min_le_left δ 1
      linarith
    refine ⟨?_, ?_, hgam⟩
    · calc c * δ' * p_scale n = (c * p_scale n) * δ' := by ring
        _ ≤ (p n s : ℝ) * (1 - (p n s : ℝ)) :=
          mul_le_mul hlo h1ms hδ'_pos.le (p n s).2.1
    · calc (p n s : ℝ) * (1 - (p n s : ℝ)) ≤ (p n s : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (sub_le_self 1 (p n s).2.1) (p n s).2.1
        _ = (p n s : ℝ) := mul_one _
        _ ≤ C * p_scale n := hhi
  have hw := wassersteinEDist_irgStandardizedGKSSSq_sparse_le_of_bounds (hH n) hA hd_min
    (by positivity) hγ hn_d hp_var_bounds
  refine hw.trans (ENNReal.ofReal_le_ofReal ?_)
  have hconst_eq : irgUniformSparseConst d_min d_max (c * δ' * p_scale n) (C * p_scale n) γ =
      K_const := by
    dsimp only [K_const, δ']
    rw [irgUniformSparseConst_def, irgUniformSparseConst_def]
    have hrat : (C * p_scale n) / (c * min δ 1 * p_scale n) = C / (c * min δ 1) :=
      mul_div_mul_right C (c * min δ 1) hp_pos.ne'
    rw [hrat]
  rw [hconst_eq]
  obtain ⟨s₀, hs₀E⟩ := Finset.card_pos.mp
    (by rw [card_nonDiagSym2Finset (V n)]; exact Nat.cast_pos.mp hch_pos)
  have hd_le : d_min ≤ d_max := (hn_d s₀ hs₀E).1.trans (hn_d s₀ hs₀E).2
  have hK_nn : 0 ≤ K_const := by
    have : 0 ≤ C / (c * min δ 1) := by positivity
    have : 0 ≤ d_max / d_min := div_nonneg (hd_min.le.trans hd_le) hd_min.le
    dsimp only [K_const]; rw [irgUniformSparseConst_def]; positivity
  have hu_pos : 0 < u n := mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one hprod_ge1)
  have hu_le : u n ≤ (irgActivePairCount (V n) (p n) : ℝ) * (c * δ' * p_scale n) := by
    dsimp only [u, δ']
    calc (f * (c * min δ 1) / 4) * ((Fintype.card (V n) : ℝ) ^ 2 * p_scale n)
        = (f * ((Fintype.card (V n) : ℝ) ^ 2 / 4)) * (c * min δ 1 * p_scale n) := by ring
      _ ≤ (f * ((Fintype.card (V n)).choose 2 : ℝ)) * (c * min δ 1 * p_scale n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hch_ge hf.le) (by positivity)
      _ ≤ (irgActivePairCount (V n) (p n) : ℝ) * (c * min δ 1 * p_scale n) :=
          mul_le_mul_of_nonneg_right hn_N₀ (by positivity)
  exact div_le_div_of_nonneg_left hK_nn (Real.sqrt_pos.mpr hu_pos) (Real.sqrt_le_sqrt hu_le)

/-- **Sparse-Regime Asymptotic Normality (`p(n) → 0` and `n² p(n) → ∞`)**: when `p_scale n → 0`
and `(card (V n))² * p_scale n → ∞`, active edge probabilities eventually lie below `1 / 4`, so
asymmetry holds automatically and `W₁(Law(W_n), N(0, 1)) → 0` with no separate `p ≠ 1 / 2`
assumption. -/
theorem tendsto_wassersteinEDist_irgStandardizedGKSSSq_sparse_zero
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℝ (H n)]
    [∀ n, CompleteSpace (H n)] [∀ n, RKHS ℝ (H n) (SimpleGraph (V n)) ℝ]
    {H_s : (n : ℕ) → Sym2 (V n) → Type*} [∀ n s, NormedAddCommGroup (H_s n s)]
    [∀ n s, InnerProductSpace ℝ (H_s n s)] [∀ n s, CompleteSpace (H_s n s)]
    [∀ n s, RKHS ℝ (H_s n s) Bool ℝ] (hH : ∀ n, IsProductGraphRKHS (H n) (H_s n))
    {p : (n : ℕ) → Sym2 (V n) → unitInterval} {p_scale : ℕ → ℝ}
    {d_min d_max c C f : ℝ} (hd_min : 0 < d_min) (hc : 0 < c) (hcC : c ≤ C) (hf : 0 < f)
    (hp_zero : Tendsto p_scale atTop (nhds 0))
    (hd : ∀ᶠ n in atTop, ∀ s ∈ nonDiagSym2Finset (V n),
      d_min ≤ |siteKernelDiff (H_s n) s| ∧ |siteKernelDiff (H_s n) s| ≤ d_max)
    (hp : ∀ᶠ n in atTop, ∀ s ∈ irgActivePairs (V n) (p n),
      c * p_scale n ≤ (p n s : ℝ) ∧ (p n s : ℝ) ≤ C * p_scale n)
    (hN₀ : ∀ᶠ n in atTop,
      f * ((Fintype.card (V n)).choose 2 : ℝ) ≤ (irgActivePairCount (V n) (p n) : ℝ))
    (hdiv : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ) ^ 2 * p_scale n) atTop atTop) :
    Tendsto
      (fun n ↦ TauCeti.wassersteinEDist 1
        ((inhomogeneousRandomMeasure (V n) (p n)).map (irgStandardizedGKSSSq (H n) (p n)))
        (gaussianReal 0 1))
      atTop (nhds 0) := by
  have hC_pos : 0 < C := lt_of_lt_of_le hc hcC
  have hsmall : ∀ᶠ n in atTop, C * p_scale n ≤ 1 / 4 := by
    have hlim : Tendsto (fun n ↦ C * p_scale n) atTop (nhds 0) := by
      simpa only [mul_zero] using hp_zero.const_mul C
    exact (tendsto_order.mp hlim).2 (1 / 4) (by norm_num) |>.mono fun _ h ↦ h.le
  refine tendsto_wassersteinEDist_irgStandardizedGKSSSq_zero_of_asym hH hd_min hc hcC
    (δ := 3 / 4) (γ := 1 / 2) (by norm_num) hf (by norm_num)
    (hsmall.mono fun n hn ↦ by linarith) hd ?_ hN₀ hdiv
  filter_upwards [hp, hsmall] with n hn_p hn_sm s hs
  obtain ⟨hlo, hhi⟩ := hn_p s hs
  refine ⟨hlo, hhi, ?_⟩
  have h12 : 1 / 2 ≤ 1 - 2 * (p n s : ℝ) := by linarith
  exact h12.trans (le_abs_self _)

end SparseRegime

/-! ### 2. Kolmogorov–Smirnov Normal Approximation Bounds -/

section KolmogorovSmirnovBounds

variable {V : Type*} [Fintype V] [DecidableEq V]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (SimpleGraph V) ℝ]
  {H_s : Sym2 V → Type*} [∀ s, NormedAddCommGroup (H_s s)]
  [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
  [∀ s, RKHS ℝ (H_s s) Bool ℝ]

/-- Sparse-regime Kolmogorov–Smirnov normal approximation bound for `irgStandardizedGKSSSq`. -/
theorem kolmogorovSmirnovDist_irgStandardizedGKSSSq_sparse_le (hH : IsProductGraphRKHS H H_s)
    {p : Sym2 V → unitInterval} (hA : (irgActivePairs V p).Nonempty)
    (hasym : ∀ s ∈ irgActivePairs V p, (p s : ℝ) ≠ 1 / 2) :
    let _ : IsProbabilityMeasure ((inhomogeneousRandomMeasure V p).map
        (irgStandardizedGKSSSq H p)) :=
      ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ]; simp⟩
    kolmogorovSmirnovDist
        ((inhomogeneousRandomMeasure V p).map (irgStandardizedGKSSSq H p))
        (gaussianReal 0 1) ≤
      2 * Real.sqrt (irgSparseApproxConst H_s p /
        Real.sqrt ((irgActivePairCount V p : ℝ) * irgVarMin p)) := by
  intro _
  exact kolmogorovSmirnovDist_gaussianReal_zero_one_le_of_le
    (wassersteinEDist_irgStandardizedGKSSSq_sparse_le hH hA hasym)

/-- Active-pair Kolmogorov–Smirnov normal approximation bound for `irgStandardizedGKSSSq`. -/
theorem kolmogorovSmirnovDist_irgStandardizedGKSSSq_active_le (hH : IsProductGraphRKHS H H_s)
    {p : Sym2 V → unitInterval} (hA : (irgActivePairs V p).Nonempty)
    (hasym : ∀ s ∈ irgActivePairs V p, (p s : ℝ) ≠ 1 / 2) :
    let _ : IsProbabilityMeasure ((inhomogeneousRandomMeasure V p).map
        (irgStandardizedGKSSSq H p)) :=
      ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ]; simp⟩
    kolmogorovSmirnovDist
        ((inhomogeneousRandomMeasure V p).map (irgStandardizedGKSSSq H p))
        (gaussianReal 0 1) ≤
      2 * Real.sqrt (irgNormalApproxConst H_s p / Real.sqrt (irgActivePairCount V p)) := by
  intro _
  exact kolmogorovSmirnovDist_gaussianReal_zero_one_le_of_le
    (wassersteinEDist_irgStandardizedGKSSSq_active_le hH hA hasym)

/-- **Kolmogorov–Smirnov Normal Approximation Bound (`\eqref{eq:dtv}` + Theorem 5.2)**:
`sup_x |ℙ(W ≤ x) - Φ(x)| ≤ 2 * √((C₁ / √N) * (N / N_0)³)`. -/
theorem kolmogorovSmirnovDist_irgStandardizedGKSSSq_le (hH : IsProductGraphRKHS H H_s)
    {p : Sym2 V → unitInterval} (hA : (irgActivePairs V p).Nonempty)
    (hasym : ∀ s ∈ irgActivePairs V p, (p s : ℝ) ≠ 1 / 2) :
    let _ : IsProbabilityMeasure ((inhomogeneousRandomMeasure V p).map
        (irgStandardizedGKSSSq H p)) :=
      ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ]; simp⟩
    kolmogorovSmirnovDist
        ((inhomogeneousRandomMeasure V p).map (irgStandardizedGKSSSq H p))
        (gaussianReal 0 1) ≤
      2 * Real.sqrt
        ((irgNormalApproxConst H_s p / Real.sqrt ((Fintype.card V).choose 2)) *
          (((Fintype.card V).choose 2 : ℝ) / (irgActivePairCount V p : ℝ)) ^ 3) := by
  intro _
  exact kolmogorovSmirnovDist_gaussianReal_zero_one_le_of_le
    (wassersteinEDist_irgStandardizedGKSSSq_le hH hA hasym)

end KolmogorovSmirnovBounds

/-- Sparse-regime uniform CDF convergence (`kolmogorovSmirnovDist → 0`) when `p_scale n → 0` and
`(card (V n))² * p_scale n → ∞`. -/
theorem tendsto_kolmogorovSmirnovDist_irgStandardizedGKSSSq_sparse_zero
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℝ (H n)]
    [∀ n, CompleteSpace (H n)] [∀ n, RKHS ℝ (H n) (SimpleGraph (V n)) ℝ]
    {H_s : (n : ℕ) → Sym2 (V n) → Type*} [∀ n s, NormedAddCommGroup (H_s n s)]
    [∀ n s, InnerProductSpace ℝ (H_s n s)] [∀ n s, CompleteSpace (H_s n s)]
    [∀ n s, RKHS ℝ (H_s n s) Bool ℝ] (hH : ∀ n, IsProductGraphRKHS (H n) (H_s n))
    {p : (n : ℕ) → Sym2 (V n) → unitInterval} {p_scale : ℕ → ℝ}
    {d_min d_max c C f : ℝ} (hd_min : 0 < d_min) (hc : 0 < c) (hcC : c ≤ C) (hf : 0 < f)
    (hp_zero : Tendsto p_scale atTop (nhds 0))
    (hd : ∀ᶠ n in atTop, ∀ s ∈ nonDiagSym2Finset (V n),
      d_min ≤ |siteKernelDiff (H_s n) s| ∧ |siteKernelDiff (H_s n) s| ≤ d_max)
    (hp : ∀ᶠ n in atTop, ∀ s ∈ irgActivePairs (V n) (p n),
      c * p_scale n ≤ (p n s : ℝ) ∧ (p n s : ℝ) ≤ C * p_scale n)
    (hN₀ : ∀ᶠ n in atTop,
      f * ((Fintype.card (V n)).choose 2 : ℝ) ≤ (irgActivePairCount (V n) (p n) : ℝ))
    (hdiv : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ) ^ 2 * p_scale n) atTop atTop) :
    Tendsto
      (fun n ↦ kolmogorovSmirnovDist
        ((inhomogeneousRandomMeasure (V n) (p n)).map (irgStandardizedGKSSSq (H n) (p n)))
        (gaussianReal 0 1))
      atTop (nhds 0) := by
  have hw := tendsto_wassersteinEDist_irgStandardizedGKSSSq_sparse_zero hH hd_min hc hcC hf
    hp_zero hd hp hN₀ hdiv
  have hw_fin : ∀ᶠ n in atTop,
      TauCeti.wassersteinEDist 1
        ((inhomogeneousRandomMeasure (V n) (p n)).map (irgStandardizedGKSSSq (H n) (p n)))
        (gaussianReal 0 1) ≠ ⊤ :=
    ((tendsto_order.mp hw).2 1 zero_lt_one).mono fun _ hlt ↦ ne_top_of_lt hlt
  have htoReal : Tendsto
      (fun n ↦ (TauCeti.wassersteinEDist 1
        ((inhomogeneousRandomMeasure (V n) (p n)).map (irgStandardizedGKSSSq (H n) (p n)))
        (gaussianReal 0 1)).toReal)
      atTop (nhds 0) := by
    simpa only [ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hw
  have hbound : Tendsto
      (fun n ↦ 2 * Real.sqrt ((TauCeti.wassersteinEDist 1
        ((inhomogeneousRandomMeasure (V n) (p n)).map (irgStandardizedGKSSSq (H n) (p n)))
        (gaussianReal 0 1)).toReal))
      atTop (nhds 0) := by
    have hs := (Real.continuous_sqrt.tendsto 0).comp htoReal
    simpa only [Real.sqrt_zero, mul_zero, Function.comp_def] using hs.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun n ↦ kolmogorovSmirnovDist_nonneg _ _)
    (hw_fin.mono fun n hn ↦ ?_)
  have _ : IsProbabilityMeasure ((inhomogeneousRandomMeasure (V n) (p n)).map
      (irgStandardizedGKSSSq (H n) (p n))) :=
    ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ]; simp⟩
  exact kolmogorovSmirnovDist_gaussianReal_zero_one_le hn

end Papers.arxiv_2505_21580
