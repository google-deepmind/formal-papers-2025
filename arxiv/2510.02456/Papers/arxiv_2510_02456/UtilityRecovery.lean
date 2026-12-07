module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Jha, Valentin Leplat, and Anh Huy
   Phan, "Market-Driven Subset Selection for Budgeted Training", arXiv:2510.02456 (v2),
   https://arxiv.org/abs/2510.02456v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2510_02456.MarketFramework

/-!
# Utility Recovery Under Noisy Signals for LMSR Subset Selection

This module formalizes Section 4.2 of Ashish Jha, Valentin
Leplat, and Anh Huy Phan, *"Market-Driven Subset Selection for Budgeted Training"*
(`arXiv:2510.02456v2`):

1. **Top-$K$ subset predicate and noisy signal model**: `Papers.arxiv_2510_02456.IsTopKSubset`,
   order-preservation equivalence for LMSR prices (`isTopKSubset_lmsrPrice_iff`), the additive
   signal-plus-noise model `Papers.arxiv_2510_02456.noisySignal`, and linearity of
   `aggregateShare` under noisy signals (`aggregateShare_noisySignal`).
2. **Deterministic and high-probability utility recovery**: pairwise-to-sum error propagation
   (`sum_sub_sum_le_of_isTopKSubset`), top-$K$ sum optimality (`sum_le_sum_of_isTopKSubset`),
   deterministic additive and multiplicative utility recovery under a positive lower slope bound
   $\Gamma > 0$, and high-probability utility recovery for independent sub-Gaussian signal noise
   averaged across $M = |\text{signals}|$ signals.
3. **Counterexamples and non-vacuity**: finite counterexamples for degenerate monotone signals,
   deterministic $M = 1$ noise, true probabilistic failure ($\ge 1/4$) under independent
   zero-mean sub-Gaussian Rademacher noise for every $K \ge 1$, the resulting asymptotic
   $O(\sqrt{\log(2K/\delta)/K})$ failure theorem, and a joint-hypothesis non-vacuity witness.

## Main declarations

- `Papers.arxiv_2510_02456.IsTopKSubset`, `Papers.arxiv_2510_02456.isTopKSubset_def`,
  `Papers.arxiv_2510_02456.isTopKSubset_iff`,
  `Papers.arxiv_2510_02456.isTopKSubset_lmsrPrice_iff`
- `Papers.arxiv_2510_02456.noisySignal`, `Papers.arxiv_2510_02456.noisySignal_def`,
  `Papers.arxiv_2510_02456.noisySignal_apply`,
  `Papers.arxiv_2510_02456.aggregateShare_noisySignal`
- `Papers.arxiv_2510_02456.sum_sub_sum_le_of_isTopKSubset`,
  `Papers.arxiv_2510_02456.sum_le_sum_of_isTopKSubset`
- `Papers.arxiv_2510_02456.topK_lmsrPrice_utility_recovery_additive`,
  `Papers.arxiv_2510_02456.topK_lmsrPrice_utility_recovery_multiplicative`,
  `Papers.arxiv_2510_02456.measure_topK_lmsrPrice_utility_recovery_subgaussian`
- `Papers.arxiv_2510_02456.exists_monotone_signal_zero_noise_not_topK_utility_recovery`,
  `Papers.arxiv_2510_02456.exists_single_signal_noise_topK_utility_zero_for_all_K`,
  `Papers.arxiv_2510_02456.exists_single_signal_subgaussian_prob_utility_recovery_fails`,
  `Papers.arxiv_2510_02456.not_prob_topK_utility_recovery_O_sqrt_inv_K`,
  `Papers.arxiv_2510_02456.nonvacuity_utility_recovery`

## Source correspondence

- Proposition: `IsTopKSubset`, `isTopKSubset_def`,
  `isTopKSubset_iff`, `isTopKSubset_lmsrPrice_iff`, `noisySignal`, `noisySignal_def`,
  `noisySignal_apply`, `aggregateShare_noisySignal`, `sum_sub_sum_le_of_isTopKSubset`,
  `sum_le_sum_of_isTopKSubset`, `topK_lmsrPrice_utility_recovery_additive`,
  `topK_lmsrPrice_utility_recovery_multiplicative`,
  `measure_topK_lmsrPrice_utility_recovery_subgaussian`,
  `exists_monotone_signal_zero_noise_not_topK_utility_recovery`,
  `exists_single_signal_noise_topK_utility_zero_for_all_K`,
  `exists_single_signal_subgaussian_prob_utility_recovery_fails`,
  `not_prob_topK_utility_recovery_O_sqrt_inv_K`, `nonvacuity_utility_recovery`.

## Formalization notes

- In `arXiv:2510.02456v2`, Proposition 4.2 assumes only weak
  monotonicity of each signal response $f_m$ and writes the subset budget $K$ in the denominator
  of the error bound $\varepsilon = O(\sigma \sqrt{\log(N / \delta) / (K \Gamma^2)})$ (mirroring
  Algorithm 1, which overloaded $K$ for the number of signals). Because itemwise top-$K$ selection
  compares $q_i = \sum_{m=1}^M w_m (f_m(U_i) + \epsilon^{(m)}_i)$, independent zero-mean
  sub-Gaussian noise averages across the $M = |\text{signals}|$ signals per example rather than
  across the $K$ selected examples, and utility inversion requires a strict lower slope bound
  $f_m(u) - f_m(v) \ge \Gamma (u - v)$ with $\Gamma > 0$ (plus $\mathrm{OPT}_K \ge K u_{\min} > 0$
  for the multiplicative form).
- We formalize the repaired deterministic and high-probability guarantees on standard Lean axioms,
  together with deterministic counterexamples for flat monotone signals and fixed $M = 1$, a true
  probabilistic counterexample with failure probability at least $1 / 4$ under independent
  zero-mean sub-Gaussian Rademacher noise for every $K \ge 1$, and an asymptotic refutation of
  any $O(\sqrt{\log(2K / \delta) / K})$ error decay when $M = 1$.
-/

public section

open Finset Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2510_02456

section UtilityRecovery

variable {κ ι : Type*}

/-- `IsTopKSubset s S K score` states that `S` is a top-$K$ subset of `s` with respect to `score`:
`S ⊆ s`, `S.card = K`, and every selected example `i ∈ S` has score at least that of every
unselected example `j ∈ s` with `j ∉ S`. -/
@[expose] def IsTopKSubset (s S : Finset ι) (K : ℕ) (score : ι → ℝ) : Prop :=
  S ⊆ s ∧ S.card = K ∧ ∀ i ∈ S, ∀ j ∈ s, j ∉ S → score j ≤ score i

/-- Definitional expansion of `IsTopKSubset`. -/
lemma isTopKSubset_def (s S : Finset ι) (K : ℕ) (score : ι → ℝ) :
    IsTopKSubset s S K score =
      (S ⊆ s ∧ S.card = K ∧ ∀ i ∈ S, ∀ j ∈ s, j ∉ S → score j ≤ score i) :=
  rfl

/-- Unfolding equivalence for `IsTopKSubset`. -/
lemma isTopKSubset_iff {s S : Finset ι} {K : ℕ} {score : ι → ℝ} :
    IsTopKSubset s S K score ↔
      S ⊆ s ∧ S.card = K ∧ ∀ i ∈ S, ∀ j ∈ s, j ∉ S → score j ≤ score i :=
  Iff.rfl

/-- For positive liquidity `0 < β`, top-$K$ selection by LMSR prices `lmsrPrice s β q` is equivalent
to top-$K$ selection by aggregated shares `q`. -/
theorem isTopKSubset_lmsrPrice_iff {s S : Finset ι} {K : ℕ} {β : ℝ} (hβ : 0 < β) (q : ι → ℝ) :
    IsTopKSubset s S K (lmsrPrice s β q) ↔ IsTopKSubset s S K q := by
  simp only [isTopKSubset_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun i _ ↦ forall₂_congr fun j hj ↦ imp_congr_right fun _ ↦ ?_
  exact lmsrPrice_le_lmsrPrice_iff ⟨j, hj⟩ hβ q j i

/-- The noisy signal model $s^{(m)}_i = f_m(U_i) + \epsilon^{(m)}_i$ of Section 4.2, combining
signal response functions `f : κ → ℝ → ℝ`, true example utilities `U : ι → ℝ`, and additive noise
terms `ε : κ → ι → ℝ`. -/
@[expose] def noisySignal (f : κ → ℝ → ℝ) (U : ι → ℝ) (ε : κ → ι → ℝ) (m : κ) (i : ι) : ℝ :=
  f m (U i) + ε m i

/-- Function-level definitional expansion of `noisySignal`. -/
lemma noisySignal_def (f : κ → ℝ → ℝ) (U : ι → ℝ) (ε : κ → ι → ℝ) :
    noisySignal f U ε = fun m i ↦ f m (U i) + ε m i :=
  rfl

/-- Pointwise evaluation formula for `noisySignal`. -/
lemma noisySignal_apply (f : κ → ℝ → ℝ) (U : ι → ℝ) (ε : κ → ι → ℝ) (m : κ) (i : ι) :
    noisySignal f U ε m i = f m (U i) + ε m i :=
  rfl

/-- Linearity of `aggregateShare` on `noisySignal`, decomposing the combined share into its
deterministic signal component and aggregated noise component. -/
theorem aggregateShare_noisySignal (signals : Finset κ) (w : κ → ℝ) (f : κ → ℝ → ℝ)
    (U : ι → ℝ) (ε : κ → ι → ℝ) (i : ι) :
    aggregateShare signals w (noisySignal f U ε) i =
      aggregateShare signals w (fun m j ↦ f m (U j)) i + aggregateShare signals w ε i := by
  simp only [aggregateShare_apply, noisySignal_apply, mul_add, Finset.sum_add_distrib]

/-- Pairwise-to-sum error propagation between $K$-subsets `S` and `SStar ⊆ s`: if every pair
`i ∈ S` and `j ∈ s \ S` satisfies `U j - U i ≤ δ` with `0 ≤ δ`, then
$\sum_{j \in S^\star} U_j - \sum_{i \in S} U_i \le K \delta$. -/
theorem sum_sub_sum_le_of_isTopKSubset {s S SStar : Finset ι} {K : ℕ} {U : ι → ℝ} {δ : ℝ}
    (hS_card : S.card = K) (hSStar : SStar ⊆ s) (hSStar_card : SStar.card = K)
    (hδ : 0 ≤ δ) (hpair : ∀ i ∈ S, ∀ j ∈ s, j ∉ S → U j - U i ≤ δ) :
    ∑ j ∈ SStar, U j - ∑ i ∈ S, U i ≤ (K : ℝ) * δ := by
  classical
  have hsum_SStar : ∑ j ∈ SStar ∩ S, U j + ∑ j ∈ SStar \ S, U j = ∑ j ∈ SStar, U j :=
    Finset.sum_inter_add_sum_sdiff SStar S U
  have hsum_S : ∑ i ∈ S ∩ SStar, U i + ∑ i ∈ S \ SStar, U i = ∑ i ∈ S, U i :=
    Finset.sum_inter_add_sum_sdiff S SStar U
  rw [Finset.inter_comm S SStar] at hsum_S
  have hdiff_eq :
      ∑ j ∈ SStar, U j - ∑ i ∈ S, U i = ∑ j ∈ SStar \ S, U j - ∑ i ∈ S \ SStar, U i := by
    linarith [hsum_SStar, hsum_S]
  have hcard1 : (SStar ∩ S).card + (SStar \ S).card = K := by
    rw [Finset.card_inter_add_card_sdiff, hSStar_card]
  have hcard2 : (SStar ∩ S).card + (S \ SStar).card = K := by
    rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff, hS_card]
  have hcard_eq : (SStar \ S).card = (S \ SStar).card := by omega
  have hcard_le : (SStar \ S).card ≤ K := by omega
  set m := (SStar \ S).card
  rw [hdiff_eq]
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have h1 : SStar \ S = ∅ := Finset.card_eq_zero.mp hm0
    have h2 : S \ SStar = ∅ := Finset.card_eq_zero.mp (hcard_eq.symm.trans hm0)
    rw [h1, h2, Finset.sum_empty, sub_self]
    exact mul_nonneg (Nat.cast_nonneg K) hδ
  · have hm_pos' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hdouble_le :
        ∑ j ∈ SStar \ S, ∑ i ∈ S \ SStar, (U j - U i) ≤ (m : ℝ) * ((m : ℝ) * δ) := by
      calc
        ∑ j ∈ SStar \ S, ∑ i ∈ S \ SStar, (U j - U i)
          ≤ ∑ _ ∈ SStar \ S, ∑ _ ∈ S \ SStar, δ := by
            refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun i hi ↦ ?_
            rw [Finset.mem_sdiff] at hj hi
            exact hpair i hi.1 j (hSStar hj.1) hj.2
        _ = (m : ℝ) * ((m : ℝ) * δ) := by
            simp only [Finset.sum_const, nsmul_eq_mul, ← hcard_eq, m]
    have hdouble_eq :
        ∑ j ∈ SStar \ S, ∑ i ∈ S \ SStar, (U j - U i) =
          (m : ℝ) * (∑ j ∈ SStar \ S, U j - ∑ i ∈ S \ SStar, U i) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hcard_eq, m,
        ← Finset.mul_sum, mul_sub]
    rw [hdouble_eq] at hdouble_le
    have hle_m : ∑ j ∈ SStar \ S, U j - ∑ i ∈ S \ SStar, U i ≤ (m : ℝ) * δ :=
      le_of_mul_le_mul_left hdouble_le hm_pos'
    exact hle_m.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) hδ)

/-- Top-$K$ subset optimality: if `IsTopKSubset s S K score`, then `S` maximizes
`∑ i ∈ S, score i` among all $K$-element subsets `SStar ⊆ s`. -/
theorem sum_le_sum_of_isTopKSubset {s S SStar : Finset ι} {K : ℕ} {score : ι → ℝ}
    (htop : IsTopKSubset s S K score) (hSStar : SStar ⊆ s) (hSStar_card : SStar.card = K) :
    ∑ j ∈ SStar, score j ≤ ∑ i ∈ S, score i := by
  have h :=
    sum_sub_sum_le_of_isTopKSubset htop.2.1 hSStar hSStar_card le_rfl
      fun i hi j hj hjS ↦ sub_nonpos.mpr (htop.2.2 i hi j hj hjS)
  linarith

/-- **Deterministic Additive Utility Recovery for Top-$K$ LMSR Selection (Proposition 4.2)**: if
each signal function $f_m$ ($m \in \text{signals}$) satisfies
the positive lower slope bound $f_m(u) - f_m(v) \ge \Gamma (u - v)$ ($\Gamma > 0$) for $v \le u$,
the signal weights `w` lie in the simplex on `signals`, and the aggregated noise is uniformly
bounded by $\Delta \ge 0$ on `s`, then any top-$K$ subset `S` selected by LMSR prices at liquidity
$\beta > 0$ achieves total utility within $2 K \Delta / \Gamma$ of any $K$-element subset
`SStar ⊆ s`. -/
theorem topK_lmsrPrice_utility_recovery_additive {s S SStar : Finset ι} {signals : Finset κ}
    {K : ℕ} {β Γ Δ : ℝ} {w : κ → ℝ} {f : κ → ℝ → ℝ} {U : ι → ℝ} {ε : κ → ι → ℝ}
    (hβ : 0 < β) (hΓ : 0 < Γ) (hΔ : 0 ≤ Δ) (hw : signals.IsSimplexWeightOn w)
    (hf : ∀ m ∈ signals, ∀ u v, v ≤ u → Γ * (u - v) ≤ f m u - f m v)
    (hnoise : ∀ i ∈ s, |aggregateShare signals w ε i| ≤ Δ)
    (htop : IsTopKSubset s S K (lmsrPrice s β (aggregateShare signals w (noisySignal f U ε))))
    (hSStar : SStar ⊆ s) (hSStar_card : SStar.card = K) :
    ∑ j ∈ SStar, U j - 2 * (K : ℝ) * Δ / Γ ≤ ∑ i ∈ S, U i := by
  have htop_q : IsTopKSubset s S K (aggregateShare signals w (noisySignal f U ε)) :=
    (isTopKSubset_lmsrPrice_iff hβ _).mp htop
  have hδ : 0 ≤ 2 * Δ / Γ := div_nonneg (by linarith) hΓ.le
  have hpair : ∀ i ∈ S, ∀ j ∈ s, j ∉ S → U j - U i ≤ 2 * Δ / Γ := by
    intro i hi j hj hjS
    rcases le_total (U j) (U i) with hle | hle
    · exact (sub_nonpos.mpr hle).trans hδ
    · have hslope :
          Γ * (U j - U i) ≤
            aggregateShare signals w (fun m k ↦ f m (U k)) j -
              aggregateShare signals w (fun m k ↦ f m (U k)) i := by
        calc
          Γ * (U j - U i)
            = (∑ m ∈ signals, w m) * (Γ * (U j - U i)) := by rw [hw.2, one_mul]
          _ = ∑ m ∈ signals, w m * (Γ * (U j - U i)) := Finset.sum_mul _ _ _
          _ ≤ ∑ m ∈ signals, w m * (f m (U j) - f m (U i)) :=
              Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (hf m hm _ _ hle) (hw.1 m hm)
          _ = aggregateShare signals w (fun m k ↦ f m (U k)) j -
                aggregateShare signals w (fun m k ↦ f m (U k)) i := by
              simp only [aggregateShare_apply, ← Finset.sum_sub_distrib, mul_sub]
      have hq_le := htop_q.2.2 i hi j hj hjS
      rw [aggregateShare_noisySignal, aggregateShare_noisySignal] at hq_le
      have hni := (abs_le.mp (hnoise i (htop_q.1 hi))).2
      have hnj := (abs_le.mp (hnoise j hj)).1
      have hΓ_le : Γ * (U j - U i) ≤ 2 * Δ := by linarith
      rwa [le_div_iff₀ hΓ, mul_comm]
  have hsum := sum_sub_sum_le_of_isTopKSubset htop_q.2.1 hSStar hSStar_card hδ hpair
  linarith [show (K : ℝ) * (2 * Δ / Γ) = 2 * (K : ℝ) * Δ / Γ by ring]

/-- **Multiplicative Utility Recovery for Top-$K$ LMSR Selection (Proposition 4.2)**: under the
hypotheses of
`topK_lmsrPrice_utility_recovery_additive`, if the benchmark $K$-subset `SStar` has average utility
at least `uMin > 0` (`K * uMin ≤ ∑ j ∈ SStar, U j`), then the selected subset `S` achieves at
least $(1 - 2 \Delta / (\Gamma u_{\min})) \sum_{j \in S^\star} U_j$. -/
theorem topK_lmsrPrice_utility_recovery_multiplicative {s S SStar : Finset ι}
    {signals : Finset κ} {K : ℕ} {β Γ Δ uMin : ℝ} {w : κ → ℝ} {f : κ → ℝ → ℝ}
    {U : ι → ℝ} {ε : κ → ι → ℝ}
    (hβ : 0 < β) (hΓ : 0 < Γ) (hΔ : 0 ≤ Δ) (huMin : 0 < uMin)
    (hw : signals.IsSimplexWeightOn w)
    (hf : ∀ m ∈ signals, ∀ u v, v ≤ u → Γ * (u - v) ≤ f m u - f m v)
    (hnoise : ∀ i ∈ s, |aggregateShare signals w ε i| ≤ Δ)
    (htop : IsTopKSubset s S K (lmsrPrice s β (aggregateShare signals w (noisySignal f U ε))))
    (hSStar : SStar ⊆ s) (hSStar_card : SStar.card = K)
    (hOPT : (K : ℝ) * uMin ≤ ∑ j ∈ SStar, U j) :
    (1 - 2 * Δ / (Γ * uMin)) * ∑ j ∈ SStar, U j ≤ ∑ i ∈ S, U i := by
  have hadd :=
    topK_lmsrPrice_utility_recovery_additive hβ hΓ hΔ hw hf hnoise htop hSStar hSStar_card
  have hcoef_nonneg : 0 ≤ 2 * Δ / (Γ * uMin) := div_nonneg (by linarith) (mul_pos hΓ huMin).le
  have hmul := mul_le_mul_of_nonneg_left hOPT hcoef_nonneg
  have hident : 2 * Δ / (Γ * uMin) * ((K : ℝ) * uMin) = 2 * (K : ℝ) * Δ / Γ := by
    have hΓ_ne : Γ ≠ 0 := hΓ.ne'
    have hu_ne : uMin ≠ 0 := huMin.ne'
    field_simp [hΓ_ne, hu_ne]
  rw [hident] at hmul
  linarith

/-- **Sub-Gaussian High-Probability Utility Recovery for Top-$K$ LMSR Selection (Proposition
4.2)**: if for every example `i ∈ s`, the noise family
`fun m ω ↦ ε ω m i` is independent across signals `m` and sub-Gaussian with parameter `c`, and
shares are aggregated with `uniformSignalWeight signals` over `M = signals.card` signals, then with
probability at least $1 - 2 |s| \exp(-M \Delta^2 / (2 c))$ every top-$K$ LMSR subset `S` satisfies
$\sum_{i \in S} U_i \ge \sum_{j \in S^\star} U_j - 2 K \Delta / \Gamma$. -/
theorem measure_topK_lmsrPrice_utility_recovery_subgaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s SStar : Finset ι} {signals : Finset κ} (hsignals : signals.Nonempty)
    {K : ℕ} {β Γ Δ : ℝ} (hβ : 0 < β) (hΓ : 0 < Γ) (hΔ : 0 ≤ Δ) (c : ℝ≥0)
    {f : κ → ℝ → ℝ} {U : ι → ℝ} {ε : Ω → κ → ι → ℝ}
    (hf : ∀ m ∈ signals, ∀ u v, v ≤ u → Γ * (u - v) ≤ f m u - f m v)
    (hindep : ∀ i ∈ s, iIndepFun (fun m ω ↦ ε ω m i) μ)
    (hsubG : ∀ i ∈ s, ∀ m ∈ signals, HasSubgaussianMGF (fun ω ↦ ε ω m i) c μ)
    (hSStar : SStar ⊆ s) (hSStar_card : SStar.card = K) :
    1 - 2 * (s.card : ℝ) * Real.exp (-((signals.card : ℝ) * Δ ^ 2) / (2 * (c : ℝ))) ≤
      μ.real {ω | ∀ S : Finset ι,
        IsTopKSubset s S K
          (lmsrPrice s β (aggregateShare signals (uniformSignalWeight signals)
            (noisySignal f U (ε ω)))) →
        ∑ j ∈ SStar, U j - 2 * (K : ℝ) * Δ / Γ ≤ ∑ i ∈ S, U i} := by
  classical
  set M : ℝ := (signals.card : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr hsignals.card_pos
  have hM_ne : M ≠ 0 := hM_pos.ne'
  let B : ι → Set Ω := fun i ↦
    {ω | M * Δ ≤ ∑ m ∈ signals, ε ω m i} ∪ {ω | M * Δ ≤ -(∑ m ∈ signals, ε ω m i)}
  let Bad : Set Ω := ⋃ i ∈ s, B i
  let Good : Set Ω :=
    {ω | ∀ S : Finset ι,
      IsTopKSubset s S K
        (lmsrPrice s β (aggregateShare signals (uniformSignalWeight signals)
          (noisySignal f U (ε ω)))) →
      ∑ j ∈ SStar, U j - 2 * (K : ℝ) * Δ / Γ ≤ ∑ i ∈ S, U i}
  have hBi_le (i : ι) (hi : i ∈ s) :
      μ.real (B i) ≤ 2 * Real.exp (-(M * Δ ^ 2) / (2 * (c : ℝ))) := by
    have hsum_subG :
        HasSubgaussianMGF (fun ω ↦ ∑ m ∈ signals, ε ω m i) (∑ _ ∈ signals, c) μ :=
      HasSubgaussianMGF.sum_of_iIndepFun (hindep i hi) (hsubG i hi)
    have hMΔ : 0 ≤ M * Δ := mul_nonneg hM_pos.le hΔ
    have hpos_tail := hsum_subG.measure_ge_le hMΔ
    have hneg_tail := hsum_subG.neg.measure_ge_le hMΔ
    have hexp_eq :
        Real.exp (-(M * Δ) ^ 2 / (2 * ↑(∑ _ ∈ signals, c))) =
          Real.exp (-(M * Δ ^ 2) / (2 * (c : ℝ))) := by
      congr 1
      rw [Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
      have hnum : -(M * Δ) ^ 2 = M * -(M * Δ ^ 2) := by ring
      have hden : 2 * (M * (c : ℝ)) = M * (2 * (c : ℝ)) := by ring
      rw [hnum, hden, mul_div_mul_left _ _ hM_ne]
    rw [hexp_eq] at hpos_tail hneg_tail
    simp only [Pi.neg_apply] at hneg_tail
    calc
      μ.real (B i)
        ≤ μ.real {ω | M * Δ ≤ ∑ m ∈ signals, ε ω m i} +
            μ.real {ω | M * Δ ≤ -(∑ m ∈ signals, ε ω m i)} :=
          measureReal_union_le _ _
      _ ≤ 2 * Real.exp (-(M * Δ ^ 2) / (2 * (c : ℝ))) := by linarith
  have hBad_le :
      μ.real Bad ≤ 2 * (s.card : ℝ) * Real.exp (-(M * Δ ^ 2) / (2 * (c : ℝ))) := by
    calc
      μ.real Bad
        ≤ ∑ i ∈ s, μ.real (B i) := measureReal_biUnion_finset_le s B
      _ ≤ ∑ _ ∈ s, 2 * Real.exp (-(M * Δ ^ 2) / (2 * (c : ℝ))) :=
          Finset.sum_le_sum hBi_le
      _ = 2 * (s.card : ℝ) * Real.exp (-(M * Δ ^ 2) / (2 * (c : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  have hsub_univ : Set.univ ⊆ Good ∪ Bad := by
    intro ω _
    by_cases hω : ω ∈ Bad
    · exact Or.inr hω
    · refine Or.inl fun S htop ↦ ?_
      refine topK_lmsrPrice_utility_recovery_additive hβ hΓ hΔ
        (isSimplexWeightOn_uniformSignalWeight hsignals) hf (fun i hi ↦ ?_) htop hSStar hSStar_card
      rw [aggregateShare_uniformSignalWeight, abs_div, abs_of_pos hM_pos, div_le_iff₀ hM_pos,
        mul_comm Δ M, abs_le]
      simp only [Bad, B, Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists,
        not_or, not_le] at hω
      obtain ⟨h1, h2⟩ := hω i hi
      exact ⟨by linarith, h1.le⟩
  have h1 : (1 : ℝ) ≤ μ.real Good + μ.real Bad := by
    calc
      (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ ≤ μ.real (Good ∪ Bad) := measureReal_mono hsub_univ
      _ ≤ μ.real Good + μ.real Bad := measureReal_union_le Good Bad
  linarith

/-- **Counterexample to unguarded Proposition 4.2 (degenerate monotone signal)**:
with a constant (hence monotone increasing) signal response $f_m(u) = 0$ and zero noise
$\epsilon = 0$ on `Fin 2` with utilities $U_0 = 0, U_1 = 1$, $S = \{0\}$ is a valid top-$1$ LMSR
price subset with total utility $0$, whereas $S^\star = \{1\}$ has optimal utility
$\mathrm{OPT}_1 = 1$. -/
theorem exists_monotone_signal_zero_noise_not_topK_utility_recovery :
    ∃ (U : Fin 2 → ℝ) (f : Unit → ℝ → ℝ) (ε : Unit → Fin 2 → ℝ) (S SStar : Finset (Fin 2)),
      (∀ m, Monotone (f m)) ∧
      (∀ m i, ε m i = 0) ∧
      IsTopKSubset Finset.univ S 1
        (lmsrPrice Finset.univ 1 (aggregateShare {()} (fun _ ↦ 1) (noisySignal f U ε))) ∧
      SStar ⊆ Finset.univ ∧ SStar.card = 1 ∧
      ∑ i ∈ S, U i = 0 ∧ ∑ j ∈ SStar, U j = 1 := by
  refine ⟨fun i ↦ if i = 0 then 0 else 1, fun _ _ ↦ 0, fun _ _ ↦ 0, {0}, {1},
    fun _ _ _ _ ↦ le_rfl, fun _ _ ↦ rfl, ?_, Finset.subset_univ _, Finset.card_singleton 1,
    by simp, by simp⟩
  rw [isTopKSubset_lmsrPrice_iff zero_lt_one]
  refine ⟨Finset.subset_univ _, Finset.card_singleton 0, fun i _ j _ _ ↦ ?_⟩
  simp [aggregateShare_apply, noisySignal_apply]

/-- **Counterexample to unguarded Proposition 4.2 ($K$ vs. $M$ in the sub-Gaussian denominator)**:
for every budget size $K \ge 1$, on a pool of $N = 2 K$ examples with $M = 1$ identity signal
$f(u) = u$ (strict slope $\Gamma = 1$), utilities $U_i \in \{0, 1\}$, and bounded noise
$|\epsilon_i| \le 1$, top-$K$ LMSR selection selects a subset $S$ with total utility $0$ while
$\mathrm{OPT}_K = K$, demonstrating that for fixed signal count $M = 1$ the recovery error does not
decay with the subset size $K$. -/
theorem exists_single_signal_noise_topK_utility_zero_for_all_K {K : ℕ} (hK : 0 < K) :
    ∃ (U : Fin (2 * K) → ℝ) (f : Unit → ℝ → ℝ) (ε : Unit → Fin (2 * K) → ℝ)
      (S SStar : Finset (Fin (2 * K))),
      (∀ u v, v ≤ u → 1 * (u - v) ≤ f () u - f () v) ∧
      (∀ i, |ε () i| ≤ 1) ∧
      IsTopKSubset Finset.univ S K
        (lmsrPrice Finset.univ 1 (aggregateShare {()} (fun _ ↦ 1) (noisySignal f U ε))) ∧
      SStar ⊆ Finset.univ ∧ SStar.card = K ∧
      ∑ i ∈ S, U i = 0 ∧ ∑ j ∈ SStar, U j = (K : ℝ) := by
  let U : Fin (2 * K) → ℝ := fun i ↦ if i.val < K then 1 else 0
  let f : Unit → ℝ → ℝ := fun _ u ↦ u
  let ε : Unit → Fin (2 * K) → ℝ := fun _ i ↦ if i.val < K then -1 else 1
  let S : Finset (Fin (2 * K)) := Finset.univ.filter (fun i : Fin (2 * K) ↦ K ≤ i.val)
  let SStar : Finset (Fin (2 * K)) := Finset.univ.filter (fun i : Fin (2 * K) ↦ i.val < K)
  have hSStar_card : SStar.card = K := by
    have hbij : SStar.card = (Finset.range K).card := by
      refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ Fin.ext h)
        (fun n hn ↦ ?_)
      · exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · have hnK : n < K := Finset.mem_range.mp hn
        refine ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnK⟩, rfl⟩
    simpa using hbij
  have hS_card : S.card = K := by
    have hcompl : SStar.card + S.card = (Finset.univ : Finset (Fin (2 * K))).card := by
      have h :=
        Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (2 * K)))) (fun i : Fin (2 * K) ↦ i.val < K)
      simpa only [SStar, S, not_lt] using h
    rw [Finset.card_univ, Fintype.card_fin, hSStar_card] at hcompl
    omega
  refine ⟨U, f, ε, S, SStar, fun u v _ ↦ by ring_nf; exact le_rfl, fun i ↦ ?_, ?_,
    Finset.subset_univ _, hSStar_card, ?_, ?_⟩
  · dsimp only [ε]
    split_ifs <;> norm_num
  · rw [isTopKSubset_lmsrPrice_iff zero_lt_one]
    refine ⟨Finset.subset_univ _, hS_card, fun i hi j _ hjS ↦ ?_⟩
    have hiK : ¬ i.val < K := not_lt.mpr (Finset.mem_filter.mp hi).2
    have hjK : j.val < K := by
      by_contra hnot
      exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_lt.mp hnot⟩)
    simp only [aggregateShare_singleton, one_mul, noisySignal_apply, f, U, ε, hiK, hjK, ↓reduceIte]
    norm_num
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hiK : ¬ i.val < K := not_lt.mpr (Finset.mem_filter.mp hi).2
    simp [U, hiK]
  · calc
      ∑ j ∈ SStar, U j = ∑ _ ∈ SStar, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjK : j.val < K := (Finset.mem_filter.mp hj).2
        simp [U, hjK]
      _ = (K : ℝ) := by rw [Finset.sum_const, hSStar_card, nsmul_eq_mul, mul_one]

/-! ### Probabilistic Sub-Gaussian Counterexample and Non-Vacuity Witness -/

private theorem exists_isTopKSubset {s : Finset ι} {K : ℕ} (hK : K ≤ s.card) (score : ι → ℝ) :
    ∃ S : Finset ι, IsTopKSubset s S K score := by
  classical
  have hne : (s.powersetCard K).Nonempty := Finset.powersetCard_nonempty.mpr hK
  obtain ⟨S, hS_mem, hS_max⟩ :=
    Finset.exists_max_image (s.powersetCard K) (fun T ↦ ∑ i ∈ T, score i) hne
  rw [Finset.mem_powersetCard] at hS_mem
  refine ⟨S, hS_mem.1, hS_mem.2, fun i hi j hj hjS ↦ ?_⟩
  let S' : Finset ι := insert j (S.erase i)
  have hj_erase : j ∉ S.erase i := fun h ↦ hjS (Finset.erase_subset i S h)
  have hS'_mem : S' ∈ s.powersetCard K := by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.insert_subset_iff.mpr ⟨hj, (Finset.erase_subset i S).trans hS_mem.1⟩, ?_⟩
    rw [Finset.card_insert_of_notMem hj_erase, Finset.card_erase_of_mem hi, hS_mem.2]
    exact Nat.sub_add_cancel (hS_mem.2 ▸ Finset.card_pos.mpr ⟨i, hi⟩)
  have hle := hS_max S' hS'_mem
  have hsum_S' : ∑ k ∈ S', score k = score j + ∑ k ∈ S.erase i, score k :=
    Finset.sum_insert hj_erase
  have hsum_S : score i + ∑ k ∈ S.erase i, score k = ∑ k ∈ S, score k :=
    Finset.add_sum_erase S score hi
  linarith

private noncomputable def fairBoolMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0) • Measure.dirac true + (2⁻¹ : ℝ≥0) • Measure.dirac false

private instance : IsProbabilityMeasure fairBoolMeasure := by
  refine ⟨?_⟩
  simp only [fairBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one]
  norm_cast
  norm_num

private lemma measurePreserving_not_fairBoolMeasure :
    MeasurePreserving Bool.not fairBoolMeasure fairBoolMeasure := by
  refine ⟨measurable_from_top, ?_⟩
  rw [fairBoolMeasure, Measure.map_add _ _ measurable_from_top,
    Measure.map_smul _ measurable_from_top.aemeasurable,
    Measure.map_smul _ measurable_from_top.aemeasurable,
    Measure.map_dirac' measurable_from_top, Measure.map_dirac' measurable_from_top, add_comm]
  rfl

private lemma integral_fairBoolMeasure_rad (a : ℝ) :
    ∫ b, (if b then a else -a) ∂fairBoolMeasure = 0 := by
  have hint (x : Bool) :
      Integrable (fun b : Bool ↦ if b then a else -a) ((2⁻¹ : ℝ≥0) • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure_nnreal
  rw [fairBoolMeasure, integral_add_measure (hint true) (hint false)]
  simp only [integral_smul_nnreal_measure, integral_dirac, ↓reduceIte, Bool.false_eq_true,
    smul_neg, add_neg_cancel]

private noncomputable def countTrue {α : Type*} [Fintype α] (ω : α → Bool) : ℕ :=
  (Finset.univ.filter (fun i ↦ ω i = true)).card

private lemma measurable_countTrue {α : Type*} [Fintype α] :
    Measurable (countTrue (α := α)) := by
  have h_eq : (countTrue (α := α)) = fun ω ↦ ∑ i : α, if ω i = true then (1 : ℕ) else 0 := by
    ext ω
    rw [countTrue, Finset.card_filter]
  rw [h_eq]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  exact Measurable.ite ((measurableSet_singleton true).preimage (measurable_pi_apply i))
    measurable_const measurable_const

private lemma countTrue_add_flip {α : Type*} [Fintype α] (ω : α → Bool) :
    countTrue ω + countTrue (fun i ↦ ! ω i) = Fintype.card α := by
  have hnot :
      (Finset.univ.filter (fun i : α ↦ (! ω i) = true)) =
        Finset.univ.filter (fun i : α ↦ ¬ ω i = true) := by
    ext i
    simp
  simp only [countTrue, hnot]
  exact Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : α ↦ ω i = true)

private lemma half_le_pi_real_countTrue_le {α : Type*} [Fintype α] :
    (1 / 2 : ℝ) ≤
      (Measure.pi (fun _ : α ↦ fairBoolMeasure)).real
        {ω | (countTrue ω : ℝ) ≤ (Fintype.card α : ℝ) / 2} := by
  let μ : Measure (α → Bool) := Measure.pi (fun _ : α ↦ fairBoolMeasure)
  let E : Set (α → Bool) := {ω | (countTrue ω : ℝ) ≤ (Fintype.card α : ℝ) / 2}
  let flip : (α → Bool) → (α → Bool) := fun ω i ↦ ! ω i
  have hmp : MeasurePreserving flip μ μ :=
    measurePreserving_pi _ _ fun _ ↦ measurePreserving_not_fairBoolMeasure
  have hE_meas : MeasurableSet E :=
    measurableSet_le (measurable_from_top.comp measurable_countTrue) measurable_const
  have huniv : Set.univ ⊆ E ∪ flip ⁻¹' E := by
    intro ω _
    by_contra hnot
    simp only [Set.mem_union, Set.mem_preimage, E, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have hsum :
        (Fintype.card α : ℝ) < (countTrue ω : ℝ) + (countTrue (flip ω) : ℝ) := by
      linarith [hnot.1, hnot.2]
    have hcard : (countTrue ω : ℝ) + (countTrue (flip ω) : ℝ) = (Fintype.card α : ℝ) := by
      exact_mod_cast countTrue_add_flip ω
    linarith
  have hpre : μ.real (flip ⁻¹' E) = μ.real E := by
    rw [measureReal_def, hmp.measure_preimage hE_meas.nullMeasurableSet]
    rfl
  have h1 : (1 : ℝ) ≤ μ.real E + μ.real (flip ⁻¹' E) := by
    calc
      (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ ≤ μ.real (E ∪ flip ⁻¹' E) := measureReal_mono huniv
      _ ≤ μ.real E + μ.real (flip ⁻¹' E) := measureReal_union_le E (flip ⁻¹' E)
  linarith

private lemma half_le_pi_real_half_le_countTrue {α : Type*} [Fintype α] :
    (1 / 2 : ℝ) ≤
      (Measure.pi (fun _ : α ↦ fairBoolMeasure)).real
        {ω | (Fintype.card α : ℝ) / 2 ≤ (countTrue ω : ℝ)} := by
  let μ : Measure (α → Bool) := Measure.pi (fun _ : α ↦ fairBoolMeasure)
  let E : Set (α → Bool) := {ω | (Fintype.card α : ℝ) / 2 ≤ (countTrue ω : ℝ)}
  let flip : (α → Bool) → (α → Bool) := fun ω i ↦ ! ω i
  have hmp : MeasurePreserving flip μ μ :=
    measurePreserving_pi _ _ fun _ ↦ measurePreserving_not_fairBoolMeasure
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const (measurable_from_top.comp measurable_countTrue)
  have huniv : Set.univ ⊆ E ∪ flip ⁻¹' E := by
    intro ω _
    by_contra hnot
    simp only [Set.mem_union, Set.mem_preimage, E, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have hsum :
        (countTrue ω : ℝ) + (countTrue (flip ω) : ℝ) < (Fintype.card α : ℝ) := by
      linarith [hnot.1, hnot.2]
    have hcard : (countTrue ω : ℝ) + (countTrue (flip ω) : ℝ) = (Fintype.card α : ℝ) := by
      exact_mod_cast countTrue_add_flip ω
    linarith
  have hpre : μ.real (flip ⁻¹' E) = μ.real E := by
    rw [measureReal_def, hmp.measure_preimage hE_meas.nullMeasurableSet]
    rfl
  have h1 : (1 : ℝ) ≤ μ.real E + μ.real (flip ⁻¹' E) := by
    calc
      (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ ≤ μ.real (E ∪ flip ⁻¹' E) := measureReal_mono huniv
      _ ≤ μ.real E + μ.real (flip ⁻¹' E) := measureReal_union_le E (flip ⁻¹' E)
  linarith

private lemma card_subtype_lt_fin_two_mul (K : ℕ) :
    Fintype.card {i : Fin (2 * K) // i.val < K} = K := by
  rw [Fintype.card_subtype]
  have hbij : (Finset.univ.filter (fun i : Fin (2 * K) ↦ i.val < K)).card =
      (Finset.range K).card := by
    refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ Fin.ext h)
      (fun n hn ↦ ?_)
    · exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · have hnK : n < K := Finset.mem_range.mp hn
      exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnK⟩, rfl⟩
  simpa using hbij

private lemma card_subtype_not_lt_fin_two_mul (K : ℕ) :
    Fintype.card {i : Fin (2 * K) // ¬ i.val < K} = K := by
  rw [Fintype.card_subtype]
  have hcompl :=
    Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * K)))) (fun i : Fin (2 * K) ↦ i.val < K)
  have hlt : (Finset.univ.filter (fun i : Fin (2 * K) ↦ i.val < K)).card = K := by
    simpa [Fintype.card_subtype] using card_subtype_lt_fin_two_mul K
  rw [Finset.card_univ, Fintype.card_fin, hlt] at hcompl
  omega

private noncomputable def badRademacherEvent (K : ℕ) : Set (Fin (2 * K) → Bool) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (2 * K) ↦ Bool) (fun i ↦ i.val < K)) ⁻¹'
    ({ω₁ | (countTrue ω₁ : ℝ) ≤ (K : ℝ) / 2} ×ˢ {ω₂ | (K : ℝ) / 2 ≤ (countTrue ω₂ : ℝ)})

private lemma measurableSet_badRademacherEvent (K : ℕ) :
    MeasurableSet (badRademacherEvent K) := by
  let p : Fin (2 * K) → Prop := fun i ↦ i.val < K
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (2 * K) ↦ Bool) p
  let E₁ : Set ({i : Fin (2 * K) // p i} → Bool) :=
    {ω₁ | (countTrue ω₁ : ℝ) ≤ (K : ℝ) / 2}
  let E₂ : Set ({i : Fin (2 * K) // ¬ p i} → Bool) :=
    {ω₂ | (K : ℝ) / 2 ≤ (countTrue ω₂ : ℝ)}
  have hE₁_meas : MeasurableSet E₁ :=
    measurableSet_le (measurable_from_top.comp measurable_countTrue) measurable_const
  have hE₂_meas : MeasurableSet E₂ :=
    measurableSet_le measurable_const (measurable_from_top.comp measurable_countTrue)
  exact (hE₁_meas.prod hE₂_meas).preimage e.measurable

private lemma quarter_le_badRademacherEvent (K : ℕ) :
    (1 / 4 : ℝ) ≤ (Measure.pi (fun _ : Fin (2 * K) ↦ fairBoolMeasure)).real
      (badRademacherEvent K) := by
  let p : Fin (2 * K) → Prop := fun i ↦ i.val < K
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (2 * K) ↦ Bool) p
  let μ : Measure (Fin (2 * K) → Bool) := Measure.pi (fun _ : Fin (2 * K) ↦ fairBoolMeasure)
  let μ₁ : Measure ({i : Fin (2 * K) // p i} → Bool) := Measure.pi (fun _ ↦ fairBoolMeasure)
  let μ₂ : Measure ({i : Fin (2 * K) // ¬ p i} → Bool) := Measure.pi (fun _ ↦ fairBoolMeasure)
  let E₁ : Set ({i : Fin (2 * K) // p i} → Bool) :=
    {ω₁ | (countTrue ω₁ : ℝ) ≤ (K : ℝ) / 2}
  let E₂ : Set ({i : Fin (2 * K) // ¬ p i} → Bool) :=
    {ω₂ | (K : ℝ) / 2 ≤ (countTrue ω₂ : ℝ)}
  have hE₁_meas : MeasurableSet E₁ :=
    measurableSet_le (measurable_from_top.comp measurable_countTrue) measurable_const
  have hE₂_meas : MeasurableSet E₂ :=
    measurableSet_le measurable_const (measurable_from_top.comp measurable_countTrue)
  have hE₁_half : (1 / 2 : ℝ) ≤ μ₁.real E₁ := by
    simpa only [μ₁, E₁, p, card_subtype_lt_fin_two_mul K] using
      (half_le_pi_real_countTrue_le (α := {i : Fin (2 * K) // p i}))
  have hE₂_half : (1 / 2 : ℝ) ≤ μ₂.real E₂ := by
    simpa only [μ₂, E₂, p, card_subtype_not_lt_fin_two_mul K] using
      (half_le_pi_real_half_le_countTrue (α := {i : Fin (2 * K) // ¬ p i}))
  have hmp_split : MeasurePreserving e μ (μ₁.prod μ₂) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Fin (2 * K) ↦ fairBoolMeasure) p
  have hprod_real : μ.real (badRademacherEvent K) = μ₁.real E₁ * μ₂.real E₂ := by
    rw [badRademacherEvent, measureReal_def,
      hmp_split.measure_preimage (hE₁_meas.prod hE₂_meas).nullMeasurableSet,
      Measure.prod_prod, ENNReal.toReal_mul]
    rfl
  rw [hprod_real]
  nlinarith [hE₁_half, hE₂_half]

private lemma badRademacherEvent_subset_fail {K : ℕ} (hK : 0 < K) :
    badRademacherEvent K ⊆
      {ω : Fin (2 * K) → Bool | ∃ SStar : Finset (Fin (2 * K)),
        SStar ⊆ Finset.univ ∧ SStar.card = K ∧
        (∃ S, IsTopKSubset Finset.univ S K
          (lmsrPrice Finset.univ 1
            (aggregateShare {()} (fun _ ↦ 1)
              (noisySignal (fun _ u ↦ u) (fun i : Fin (2 * K) ↦ if i.val < K then 1 else 0)
                (fun _ i ↦ if ω i then 2 else -2))))) ∧
        ∀ S, IsTopKSubset Finset.univ S K
          (lmsrPrice Finset.univ 1
            (aggregateShare {()} (fun _ ↦ 1)
              (noisySignal (fun _ u ↦ u) (fun i : Fin (2 * K) ↦ if i.val < K then 1 else 0)
                (fun _ i ↦ if ω i then 2 else -2)))) →
          ∑ i ∈ S, (if i.val < K then (1 : ℝ) else 0) ≤
            (1 / 2 : ℝ) * ∑ j ∈ SStar, (if j.val < K then (1 : ℝ) else 0)} := by
  let U : Fin (2 * K) → ℝ := fun i ↦ if i.val < K then 1 else 0
  let f : Unit → ℝ → ℝ := fun _ u ↦ u
  let rad : Bool → ℝ := fun b ↦ if b then 2 else -2
  let SStar : Finset (Fin (2 * K)) := Finset.univ.filter (fun i : Fin (2 * K) ↦ i.val < K)
  have hSStar_card : SStar.card = K := by
    simpa [SStar, Fintype.card_subtype] using card_subtype_lt_fin_two_mul K
  have hSStar_sum : ∑ j ∈ SStar, U j = (K : ℝ) := by
    calc
      ∑ j ∈ SStar, U j = ∑ _ ∈ SStar, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjK : j.val < K := (Finset.mem_filter.mp hj).2
        simp [U, hjK]
      _ = (K : ℝ) := by rw [Finset.sum_const, hSStar_card, nsmul_eq_mul, mul_one]
  intro ω hω
  obtain ⟨hω₁, hω₂⟩ := Set.mem_prod.mp hω
  let A_set : Finset (Fin (2 * K)) :=
    Finset.univ.filter (fun i : Fin (2 * K) ↦ i.val < K ∧ ω i = true)
  let B_set : Finset (Fin (2 * K)) :=
    Finset.univ.filter (fun i : Fin (2 * K) ↦ ¬ i.val < K ∧ ω i = true)
  have hA_card : (A_set.card : ℝ) ≤ (K : ℝ) / 2 := by
    have hcard_eq : A_set.card =
        countTrue ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (2 * K) ↦ Bool)
          (fun i ↦ i.val < K)) ω).1 := by
      refine Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2.1⟩)
        (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ congrArg Subtype.val h) (fun x hx ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Finset.mem_filter.mp hi).2.2
      · refine ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, ?_⟩, Subtype.ext rfl⟩
        exact (Finset.mem_filter.mp hx).2
    rw [hcard_eq]
    exact hω₁
  have hB_card : (K : ℝ) / 2 ≤ (B_set.card : ℝ) := by
    have hcard_eq : B_set.card =
        countTrue ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (2 * K) ↦ Bool)
          (fun i ↦ i.val < K)) ω).2 := by
      refine Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2.1⟩)
        (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ congrArg Subtype.val h) (fun x hx ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Finset.mem_filter.mp hi).2.2
      · refine ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, ?_⟩, Subtype.ext rfl⟩
        exact (Finset.mem_filter.mp hx).2
    rw [hcard_eq]
    exact hω₂
  have hK_le : K ≤ (Finset.univ : Finset (Fin (2 * K))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨S₀, hS₀⟩ :=
    exists_isTopKSubset hK_le
      (lmsrPrice Finset.univ 1
        (aggregateShare {()} (fun _ ↦ 1) (noisySignal f U (fun _ i ↦ rad (ω i)))))
  refine ⟨SStar, Finset.subset_univ _, hSStar_card, ⟨S₀, hS₀⟩, fun S htop ↦ ?_⟩
  rw [isTopKSubset_lmsrPrice_iff zero_lt_one] at htop
  have hS_hi_sum : ∑ i ∈ S, U i = ((S.filter (fun i : Fin (2 * K) ↦ i.val < K)).card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun i : Fin (2 * K) ↦ i.val < K) U]
    have hzero : ∑ i ∈ S.filter (fun i : Fin (2 * K) ↦ ¬ i.val < K), U i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp [U, (Finset.mem_filter.mp hi).2]
    have hone :
        ∑ i ∈ S.filter (fun i : Fin (2 * K) ↦ i.val < K), U i =
          ((S.filter (fun i : Fin (2 * K) ↦ i.val < K)).card : ℝ) := by
      calc
        ∑ i ∈ S.filter (fun i : Fin (2 * K) ↦ i.val < K), U i
          = ∑ _ ∈ S.filter (fun i : Fin (2 * K) ↦ i.val < K), (1 : ℝ) := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              simp [U, (Finset.mem_filter.mp hi).2]
        _ = ((S.filter (fun i : Fin (2 * K) ↦ i.val < K)).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hzero, add_zero, hone]
  let S_hi := S.filter (fun i : Fin (2 * K) ↦ i.val < K)
  have hS_hi_le : (S_hi.card : ℝ) ≤ (K : ℝ) / 2 := by
    by_cases hB_sub : B_set ⊆ S
    · have hdisj : Disjoint S_hi B_set := by
        rw [Finset.disjoint_left]
        intro i hiS hiB
        exact (Finset.mem_filter.mp hiB).2.1 (Finset.mem_filter.mp hiS).2
      have hunion_sub : S_hi ∪ B_set ⊆ S :=
        Finset.union_subset (Finset.filter_subset _ _) hB_sub
      have hcard_le : S_hi.card + B_set.card ≤ K := by
        have hle := Finset.card_le_card hunion_sub
        rw [Finset.card_union_of_disjoint hdisj, htop.2.1] at hle
        exact hle
      have hcard_le' : (S_hi.card : ℝ) + (B_set.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hcard_le
      linarith
    · obtain ⟨j, hjB, hjS⟩ := Finset.not_subset.mp hB_sub
      have hj_nlt : ¬ j.val < K := (Finset.mem_filter.mp hjB).2.1
      have hj_true : ω j = true := (Finset.mem_filter.mp hjB).2.2
      have hS_hi_sub : S_hi ⊆ A_set := by
        intro i hi
        obtain ⟨hiS, hi_lt⟩ := Finset.mem_filter.mp hi
        have hq_le := htop.2.2 i hiS j (Finset.mem_univ j) hjS
        have hqi_true : ω i = true := by
          by_contra hi_false
          have hi_f : ω i = false := Bool.eq_false_iff.mpr hi_false
          simp only [aggregateShare_singleton, one_mul, noisySignal_apply,
            hi_lt, hj_nlt, hi_f, hj_true, ↓reduceIte, Bool.false_eq_true] at hq_le
          norm_num at hq_le
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_lt, hqi_true⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hS_hi_sub)).trans hA_card
  rw [hS_hi_sum, hSStar_sum]
  linarith

private lemma single_signal_rademacher_indep_mean_subG (K : ℕ) :
    let μ : Measure (Fin (2 * K) → Bool) := Measure.pi (fun _ ↦ fairBoolMeasure)
    let ε : (Fin (2 * K) → Bool) → Unit → Fin (2 * K) → ℝ :=
      fun ω _ i ↦ if ω i then 2 else -2
    iIndepFun (fun i ω ↦ ε ω () i) μ ∧
      (∀ i, ∫ ω, ε ω () i ∂μ = 0) ∧
      (∀ i, HasSubgaussianMGF (fun ω ↦ ε ω () i) 4 μ) := by
  intro μ ε
  have hrad_meas : Measurable (fun b : Bool ↦ if b then (2 : ℝ) else -2) :=
    Measurable.ite (measurableSet_singleton true) measurable_const measurable_const
  have hindep : iIndepFun (fun i ω ↦ ε ω () i) μ :=
    iIndepFun_pi (X := fun _ (b : Bool) ↦ if b then (2 : ℝ) else -2) fun _ ↦
      hrad_meas.aemeasurable
  have hmean : ∀ i, ∫ ω, ε ω () i ∂μ = 0 := by
    intro i
    have heval := measurePreserving_eval (fun _ : Fin (2 * K) ↦ fairBoolMeasure) i
    have h0 := integral_fairBoolMeasure_rad 2
    rw [← heval.map_eq, integral_map (measurable_pi_apply i).aemeasurable] at h0
    · exact h0
    · rw [heval.map_eq]
      exact hrad_meas.aestronglyMeasurable
  have hsubG : ∀ i, HasSubgaussianMGF (fun ω ↦ ε ω () i) 4 μ := by
    intro i
    have hmeas : AEMeasurable (fun ω ↦ ε ω () i) μ :=
      (hrad_meas.comp (measurable_pi_apply i)).aemeasurable
    have hmem : ∀ᵐ ω ∂μ, ε ω () i ∈ Set.Icc (-2 : ℝ) 2 := by
      refine ae_of_all μ fun ω ↦ ?_
      dsimp only [ε]
      split_ifs <;> norm_num
    have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hmeas hmem (hmean i)
    have h4 : (‖(2 : ℝ) - (-2 : ℝ)‖₊ / 2) ^ 2 = (4 : ℝ≥0) := by
      ext
      norm_num
    rwa [h4] at hsg
  exact ⟨hindep, hmean, hsubG⟩

/-- **True Probabilistic Counterexample to Unguarded Proposition 4.2 ($M = 1$ with Sub-Gaussian
Noise)**: for every subset size $K \ge 1$, on a pool of $N = 2 K$ examples with utilities
$U_i \in \{0, 1\}$, $M = 1$ identity signal $f(u) = u$ (strict slope $\Gamma = 1$), and
independent zero-mean sub-Gaussian Rademacher noise $\epsilon_i \in \{-2, 2\}$
(`HasSubgaussianMGF ... 4 μ`), with probability at least $1 / 4$ every top-$K$ LMSR subset $S$
recovers at most half of the optimal utility $\mathrm{OPT}_K = K$. -/
theorem exists_single_signal_subgaussian_prob_utility_recovery_fails {K : ℕ} (hK : 0 < K) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω),
      IsProbabilityMeasure μ ∧
      ∃ (U : Fin (2 * K) → ℝ) (f : Unit → ℝ → ℝ) (ε : Ω → Unit → Fin (2 * K) → ℝ),
        (∀ i, U i ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ u v, v ≤ u → 1 * (u - v) ≤ f () u - f () v) ∧
        iIndepFun (fun i ω ↦ ε ω () i) μ ∧
        (∀ i, ∫ ω, ε ω () i ∂μ = 0) ∧
        (∀ i, HasSubgaussianMGF (fun ω ↦ ε ω () i) 4 μ) ∧
        (1 / 4 : ℝ) ≤ μ.real {ω | ∃ SStar : Finset (Fin (2 * K)),
          SStar ⊆ Finset.univ ∧ SStar.card = K ∧
          (∃ S, IsTopKSubset Finset.univ S K
            (lmsrPrice Finset.univ 1
              (aggregateShare {()} (fun _ ↦ 1) (noisySignal f U (ε ω))))) ∧
          ∀ S, IsTopKSubset Finset.univ S K
            (lmsrPrice Finset.univ 1
              (aggregateShare {()} (fun _ ↦ 1) (noisySignal f U (ε ω)))) →
            ∑ i ∈ S, U i ≤ (1 / 2 : ℝ) * ∑ j ∈ SStar, U j} := by
  let Ω := Fin (2 * K) → Bool
  let μ : Measure Ω := Measure.pi (fun _ : Fin (2 * K) ↦ fairBoolMeasure)
  let U : Fin (2 * K) → ℝ := fun i ↦ if i.val < K then 1 else 0
  let f : Unit → ℝ → ℝ := fun _ u ↦ u
  let ε : Ω → Unit → Fin (2 * K) → ℝ := fun ω _ i ↦ if ω i then 2 else -2
  have hμ_prob : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  obtain ⟨hindep, hmean, hsubG⟩ := single_signal_rademacher_indep_mean_subG K
  have hprob_ge :
      (1 / 4 : ℝ) ≤ μ.real {ω | ∃ SStar : Finset (Fin (2 * K)),
        SStar ⊆ Finset.univ ∧ SStar.card = K ∧
        (∃ S, IsTopKSubset Finset.univ S K
          (lmsrPrice Finset.univ 1
            (aggregateShare {()} (fun _ ↦ 1) (noisySignal f U (ε ω))))) ∧
        ∀ S, IsTopKSubset Finset.univ S K
          (lmsrPrice Finset.univ 1
            (aggregateShare {()} (fun _ ↦ 1) (noisySignal f U (ε ω)))) →
          ∑ i ∈ S, U i ≤ (1 / 2 : ℝ) * ∑ j ∈ SStar, U j} :=
    (quarter_le_badRademacherEvent K).trans (measureReal_mono (badRademacherEvent_subset_fail hK))
  refine ⟨Ω, inferInstance, μ, hμ_prob, U, f, ε, fun i ↦ ?_, fun _ _ _ ↦ by ring_nf; exact le_rfl,
    hindep, hmean, hsubG, hprob_ge⟩
  dsimp only [U]
  split_ifs <;> norm_num

/-- **Asymptotic Refutation of $O(\sqrt{\log(2K/\delta)/K})$ Recovery Rate for $M = 1$**: for every
constant $C > 0$ and failure tolerance $\delta \in (0, 1/4)$, there exist a subset size $K \ge 1$
and a single-signal instance satisfying all standing assumptions (`U i ∈ [0, 1]`, $\Gamma = 1$,
independent zero-mean sub-Gaussian noise with parameter $4$, an optimal $K$-subset of utility $K$,
and a top-$K$ LMSR subset existing on every outcome $\omega$) such that the nominal rate
$C \sqrt{\log(2K/\delta)/K}$ falls below $1/2$, yet $(1 - C \sqrt{\log(2K/\delta)/K}) K$
recovery fails with probability exceeding $\delta$ (in fact, holds with probability $< 1 - \delta$).
-/
theorem not_prob_topK_utility_recovery_O_sqrt_inv_K {C δ : ℝ} (hC : 0 < C)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    ∃ (K : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω),
      1 ≤ K ∧ IsProbabilityMeasure μ ∧
      ∃ (U : Fin (2 * K) → ℝ) (f : Unit → ℝ → ℝ) (ε : Ω → Unit → Fin (2 * K) → ℝ),
        (∀ i, U i ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ u v, v ≤ u → 1 * (u - v) ≤ f () u - f () v) ∧
        iIndepFun (fun i ω ↦ ε ω () i) μ ∧
        (∀ i, ∫ ω, ε ω () i ∂μ = 0) ∧
        (∀ i, HasSubgaussianMGF (fun ω ↦ ε ω () i) 4 μ) ∧
        (∃ SStar : Finset (Fin (2 * K)),
          SStar ⊆ Finset.univ ∧ SStar.card = K ∧ ∑ j ∈ SStar, U j = (K : ℝ)) ∧
        (∀ ω : Ω, ∃ S : Finset (Fin (2 * K)), IsTopKSubset Finset.univ S K
          (lmsrPrice Finset.univ 1
            (aggregateShare {()} (fun _ ↦ 1) (noisySignal f U (ε ω))))) ∧
        C * Real.sqrt (Real.log ((2 * (K : ℝ)) / δ) / (K : ℝ)) < 1 / 2 ∧
        μ.real {ω | ∀ S, IsTopKSubset Finset.univ S K
          (lmsrPrice Finset.univ 1
            (aggregateShare {()} (fun _ ↦ 1) (noisySignal f U (ε ω)))) →
          (1 - C * Real.sqrt (Real.log ((2 * (K : ℝ)) / δ) / (K : ℝ))) * (K : ℝ) ≤
            ∑ i ∈ S, U i} < 1 - δ := by
  have hδ_pos : 0 < δ := hδ.1
  have hδ_lt : δ < 1 / 4 := hδ.2
  have htwo_div_gt : (1 : ℝ) < 2 / δ := by
    rw [one_lt_div hδ_pos]
    linarith
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos htwo_div_gt
  let B : ℝ := Real.log (2 / δ) + 2
  have hB_pos : 0 < B := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (4 * C ^ 2 * B))
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
    exact_mod_cast this.le
  have hn_bound : 4 * C ^ 2 * B < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
  let K : ℕ := n ^ 2
  have hK_ge : 1 ≤ K := Nat.one_le_pow 2 n hn1
  have hK_pos : 0 < K := hK_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hK_cast : (K : ℝ) = (n : ℝ) ^ 2 := by push_cast [K]; ring
  have hrate_lt : C * Real.sqrt (Real.log ((2 * (K : ℝ)) / δ) / (K : ℝ)) < 1 / 2 := by
    have hlog_eq : Real.log ((2 * (K : ℝ)) / δ) = Real.log (2 / δ) + 2 * Real.log (n : ℝ) := by
      have hprod : (2 * (K : ℝ)) / δ = (2 / δ) * (n : ℝ) ^ 2 := by
        rw [hK_cast]
        ring
      rw [hprod, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      ring
    have hlog_n : Real.log (n : ℝ) ≤ (n : ℝ) :=
      (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
    have hlog_le : Real.log ((2 * (K : ℝ)) / δ) ≤ B * (n : ℝ) := by
      rw [hlog_eq]
      have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hmul : Real.log (2 / δ) ≤ Real.log (2 / δ) * (n : ℝ) :=
        le_mul_of_one_le_right hlog_pos.le h1n
      dsimp only [B]
      nlinarith
    have hdiv_lt : Real.log ((2 * (K : ℝ)) / δ) / (K : ℝ) < 1 / (4 * C ^ 2) := by
      have h1 : Real.log ((2 * (K : ℝ)) / δ) / (K : ℝ) ≤ B / (n : ℝ) := by
        have hlog_le' : Real.log ((2 * (n : ℝ) ^ 2) / δ) ≤ B * (n : ℝ) := hK_cast ▸ hlog_le
        rw [hK_cast, div_le_div_iff₀ (by positivity) hn_pos]
        nlinarith
      have h2 : B / (n : ℝ) < 1 / (4 * C ^ 2) := by
        rw [div_lt_div_iff₀ hn_pos (by positivity)]
        linarith
      exact h1.trans_lt h2
    have hsqrt_lt :
        Real.sqrt (Real.log ((2 * (K : ℝ)) / δ) / (K : ℝ)) < 1 / (2 * C) := by
      have hsqrt_eq : Real.sqrt (1 / (4 * C ^ 2)) = 1 / (2 * C) := by
        have heq : 1 / (4 * C ^ 2) = (1 / (2 * C)) ^ 2 := by ring
        rw [heq, Real.sqrt_sq (by positivity)]
      rw [← hsqrt_eq]
      exact Real.sqrt_lt_sqrt (div_nonneg (Real.log_nonneg (by
        rw [one_le_div hδ_pos]
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge
        linarith)) (Nat.cast_nonneg K)) hdiv_lt
    calc
      C * Real.sqrt (Real.log ((2 * (K : ℝ)) / δ) / (K : ℝ))
        < C * (1 / (2 * C)) := mul_lt_mul_of_pos_left hsqrt_lt hC
      _ = 1 / 2 := by field_simp [hC.ne']
  let Ω := Fin (2 * K) → Bool
  let μ : Measure Ω := Measure.pi (fun _ : Fin (2 * K) ↦ fairBoolMeasure)
  let U : Fin (2 * K) → ℝ := fun i ↦ if i.val < K then 1 else 0
  let f : Unit → ℝ → ℝ := fun _ u ↦ u
  let ε : Ω → Unit → Fin (2 * K) → ℝ := fun ω _ i ↦ if ω i then 2 else -2
  have hμ_prob : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  obtain ⟨hindep, hmean, hsubG⟩ := single_signal_rademacher_indep_mean_subG K
  have hSStar_ex :
      ∃ SStar : Finset (Fin (2 * K)),
        SStar ⊆ Finset.univ ∧ SStar.card = K ∧ ∑ j ∈ SStar, U j = (K : ℝ) := by
    let SStar0 : Finset (Fin (2 * K)) := Finset.univ.filter (fun i : Fin (2 * K) ↦ i.val < K)
    have hSStar0_card : SStar0.card = K := by
      simpa [SStar0, Fintype.card_subtype] using card_subtype_lt_fin_two_mul K
    refine ⟨SStar0, Finset.subset_univ _, hSStar0_card, ?_⟩
    calc
      ∑ j ∈ SStar0, U j = ∑ _ ∈ SStar0, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjK : j.val < K := (Finset.mem_filter.mp hj).2
        simp [U, hjK]
      _ = (K : ℝ) := by rw [Finset.sum_const, hSStar0_card, nsmul_eq_mul, mul_one]
  have htop_ex :
      ∀ ω : Ω, ∃ S : Finset (Fin (2 * K)), IsTopKSubset Finset.univ S K
        (lmsrPrice Finset.univ 1
          (aggregateShare {()} (fun _ ↦ 1) (noisySignal f U (ε ω)))) := by
    intro ω
    have hK_le : K ≤ (Finset.univ : Finset (Fin (2 * K))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    exact exists_isTopKSubset hK_le _
  let E_good : Set Ω :=
    {ω | ∀ S, IsTopKSubset Finset.univ S K
      (lmsrPrice Finset.univ 1
        (aggregateShare {()} (fun _ ↦ 1) (noisySignal f U (ε ω)))) →
      (1 - C * Real.sqrt (Real.log ((2 * (K : ℝ)) / δ) / (K : ℝ))) * (K : ℝ) ≤ ∑ i ∈ S, U i}
  have hsub_compl : E_good ⊆ (badRademacherEvent K)ᶜ := by
    intro ω hω_good hω_bad
    obtain ⟨SStar, _, hSStar_card, ⟨S, hS⟩, hS_le⟩ :=
      badRademacherEvent_subset_fail hK_pos hω_bad
    have hgood := hω_good S hS
    have hbad := hS_le S hS
    have hSStar_le_K : ∑ j ∈ SStar, U j ≤ (K : ℝ) := by
      calc
        ∑ j ∈ SStar, U j ≤ ∑ _ ∈ SStar, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          dsimp only [U]
          split_ifs <;> norm_num
        _ = (K : ℝ) := by rw [Finset.sum_const, hSStar_card, nsmul_eq_mul, mul_one]
    have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have hlt :
        (1 / 2 : ℝ) * (K : ℝ) <
          (1 - C * Real.sqrt (Real.log ((2 * (K : ℝ)) / δ) / (K : ℝ))) * (K : ℝ) :=
      mul_lt_mul_of_pos_right (by linarith) hK_real_pos
    linarith
  have hgood_lt : μ.real E_good < 1 - δ := by
    have hle1 : μ (badRademacherEvent K) ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    have hcompl_eq : μ.real (badRademacherEvent K)ᶜ = 1 - μ.real (badRademacherEvent K) := by
      rw [measureReal_def,
        measure_compl (measurableSet_badRademacherEvent K) (measure_ne_top μ _),
        measure_univ, ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one]
      rfl
    have hquarter := quarter_le_badRademacherEvent K
    calc
      μ.real E_good ≤ μ.real (badRademacherEvent K)ᶜ := measureReal_mono hsub_compl
      _ = 1 - μ.real (badRademacherEvent K) := hcompl_eq
      _ ≤ 3 / 4 := by linarith
      _ < 1 - δ := by linarith
  refine ⟨K, Ω, inferInstance, μ, hK_ge, hμ_prob, U, f, ε, fun i ↦ ?_,
    fun _ _ _ ↦ by ring_nf; exact le_rfl, hindep, hmean, hsubG, hSStar_ex, htop_ex, hrate_lt,
    hgood_lt⟩
  dsimp only [U]
  split_ifs <;> norm_num

/-- **Joint-Hypothesis Non-Vacuity Witness for Proposition 4.2**: constructs a non-degenerate
2-example pool `Fin 2` with $M = 4$ independent sub-Gaussian noise signals ($\epsilon_{m, i} \in
\{-1, 1\}$, `HasSubgaussianMGF ... 1 μ`), utilities $U_i \in [0, 1]$ ($U_0 = 0, U_1 = 1$), strict
signal slope $\Gamma = 4$ ($f_m(u) = 4 u$), positive benchmark utility $u_{\min} = 1$, and noise
margin $\Delta = 1$, simultaneously satisfying all hypotheses of
`measure_topK_lmsrPrice_utility_recovery_subgaussian` and
`topK_lmsrPrice_utility_recovery_multiplicative` with strictly positive probability and
multiplicative recovery bounds $0 < 1 - 2 \cdot 2 \exp(-(4 \cdot 1^2) / (2 \cdot 1))$ and
$0 < 1 - 2 \cdot 1 / (4 \cdot 1)$. -/
theorem nonvacuity_utility_recovery :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω),
      IsProbabilityMeasure μ ∧
      ∃ (S SStar : Finset (Fin 2)) (f : Fin 4 → ℝ → ℝ) (U : Fin 2 → ℝ)
        (ε : Ω → Fin 4 → Fin 2 → ℝ) (ω₀ : Ω),
        (Finset.univ : Finset (Fin 4)).Nonempty ∧
        (Finset.univ : Finset (Fin 4)).IsSimplexWeightOn
          (uniformSignalWeight (Finset.univ : Finset (Fin 4))) ∧
        (∀ i, U i ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ m ∈ (Finset.univ : Finset (Fin 4)), ∀ u v, v ≤ u → 4 * (u - v) ≤ f m u - f m v) ∧
        (∀ i ∈ (Finset.univ : Finset (Fin 2)), iIndepFun (fun m ω ↦ ε ω m i) μ) ∧
        (∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ m ∈ (Finset.univ : Finset (Fin 4)),
          HasSubgaussianMGF (fun ω ↦ ε ω m i) 1 μ) ∧
        (∀ i ∈ (Finset.univ : Finset (Fin 2)),
          |aggregateShare (Finset.univ : Finset (Fin 4))
            (uniformSignalWeight (Finset.univ : Finset (Fin 4))) (ε ω₀) i| ≤ 1) ∧
        IsTopKSubset Finset.univ S 1
          (lmsrPrice Finset.univ 1
            (aggregateShare (Finset.univ : Finset (Fin 4))
              (uniformSignalWeight (Finset.univ : Finset (Fin 4))) (noisySignal f U (ε ω₀)))) ∧
        SStar ⊆ Finset.univ ∧ SStar.card = 1 ∧
        U 0 ≠ U 1 ∧
        (1 : ℝ) * 1 ≤ ∑ j ∈ SStar, U j ∧
        0 < 1 - 2 * 2 * Real.exp (-(4 * 1 ^ 2) / (2 * 1)) ∧
        0 < 1 - 2 * 1 / (4 * 1) := by
  let Ω := (Fin 4 × Fin 2) → Bool
  let μ : Measure Ω := Measure.pi (fun _ : Fin 4 × Fin 2 ↦ fairBoolMeasure)
  let S : Finset (Fin 2) := {1}
  let SStar : Finset (Fin 2) := {1}
  let f : Fin 4 → ℝ → ℝ := fun _ u ↦ 4 * u
  let U : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let ε : Ω → Fin 4 → Fin 2 → ℝ := fun ω m i ↦ if ω (m, i) then 1 else -1
  let ω₀ : Ω := fun _ ↦ true
  have hμ_prob : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  have hrad_meas : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else -1) :=
    Measurable.ite (measurableSet_singleton true) measurable_const measurable_const
  have hindep : ∀ i ∈ (Finset.univ : Finset (Fin 2)), iIndepFun (fun m ω ↦ ε ω m i) μ := by
    intro i _
    have hinj : Function.Injective (fun m : Fin 4 ↦ (m, i)) :=
      fun m₁ m₂ h ↦ (Prod.mk.inj h).1
    exact (iIndepFun_pi (X := fun _ (b : Bool) ↦ if b then (1 : ℝ) else -1) fun _ ↦
      hrad_meas.aemeasurable).precomp hinj
  have hsubG :
      ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ m ∈ (Finset.univ : Finset (Fin 4)),
        HasSubgaussianMGF (fun ω ↦ ε ω m i) 1 μ := by
    intro i _ m _
    have hmeas : AEMeasurable (fun ω ↦ ε ω m i) μ :=
      (hrad_meas.comp (measurable_pi_apply (m, i))).aemeasurable
    have hmem : ∀ᵐ ω ∂μ, ε ω m i ∈ Set.Icc (-1 : ℝ) 1 := by
      refine ae_of_all μ fun ω ↦ ?_
      dsimp only [ε]
      split_ifs <;> norm_num
    have hmean : ∫ ω, ε ω m i ∂μ = 0 := by
      have heval := measurePreserving_eval (fun _ : Fin 4 × Fin 2 ↦ fairBoolMeasure) (m, i)
      have h0 := integral_fairBoolMeasure_rad 1
      rw [← heval.map_eq, integral_map (measurable_pi_apply (m, i)).aemeasurable] at h0
      · exact h0
      · rw [heval.map_eq]
        exact hrad_meas.aestronglyMeasurable
    have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hmeas hmem hmean
    have h1 : (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by
      ext
      norm_num
    rwa [h1] at hsg
  have hnoise :
      ∀ i ∈ (Finset.univ : Finset (Fin 2)),
        |aggregateShare (Finset.univ : Finset (Fin 4))
          (uniformSignalWeight (Finset.univ : Finset (Fin 4))) (ε ω₀) i| ≤ 1 := by
    intro i _
    rw [aggregateShare_uniformSignalWeight]
    simp only [ε, ω₀, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    norm_num
  have htop :
      IsTopKSubset Finset.univ S 1
        (lmsrPrice Finset.univ 1
          (aggregateShare (Finset.univ : Finset (Fin 4))
            (uniformSignalWeight (Finset.univ : Finset (Fin 4))) (noisySignal f U (ε ω₀)))) := by
    rw [isTopKSubset_lmsrPrice_iff zero_lt_one]
    refine ⟨Finset.subset_univ _, Finset.card_singleton 1, fun i hi j _ hjS ↦ ?_⟩
    have hi1 : i = 1 := Finset.mem_singleton.mp hi
    have hj0 : j = 0 := by
      fin_cases j
      · rfl
      · exact False.elim (hjS (Finset.mem_singleton.mpr rfl))
    subst hi1
    subst hj0
    simp only [aggregateShare_uniformSignalWeight, noisySignal_apply, f, U, ε, ω₀, ↓reduceIte,
      Fin.isValue]
    norm_num
  have hexp_pos : 0 < 1 - 2 * 2 * Real.exp (-(4 * 1 ^ 2) / (2 * 1)) := by
    have h2 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have h4 : (4 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    have hexp_eq : -(4 * (1 : ℝ) ^ 2) / (2 * 1) = -2 := by norm_num
    rw [hexp_eq, Real.exp_neg]
    have hinv : (Real.exp 2)⁻¹ < 1 / 4 := inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
    linarith
  refine ⟨Ω, inferInstance, μ, hμ_prob, S, SStar, f, U, ε, ω₀, Finset.univ_nonempty,
    isSimplexWeightOn_uniformSignalWeight Finset.univ_nonempty, fun i ↦ ?_,
    fun _ _ _ _ _ ↦ by dsimp only [f]; linarith, hindep, hsubG, hnoise, htop,
    Finset.subset_univ _, Finset.card_singleton 1, ?_, ?_, hexp_pos, by norm_num⟩
  · dsimp only [U]
    split_ifs <;> norm_num
  · simp [U]
  · simp [SStar, U]

end UtilityRecovery

end Papers.arxiv_2510_02456
