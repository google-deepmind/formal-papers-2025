module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radoslaw Czaja, Stefanie Sonner, "A
   panoramic view of exponential attractors", arXiv:2506.10388,
   https://arxiv.org/abs/2506.10388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10388.SemigroupAttractorDefs

import Mathlib.Data.Nat.Nth

/-!
# Existence Criteria for Discrete Exponential Attractors

This module formalizes Theorem 2.6, Remarks 2.7 and 2.8, and Corollary 2.9 of R. Czaja and
S. Sonner, *A panoramic view of exponential attractors* (arXiv:2506.10388), uniformly over
general ordered time monoids `𝒯` covering both continuous time `ℝ≥0` and discrete time `ℕ`
(with Theorem 2.10, Remark 2.11, and discrete-time equivalence in
`Papers.arxiv_2506_10388.TimeStepSubdivision`):
1. Iterated open-ball covering criterion (`Papers.arxiv_2506_10388.HasIteratedBallCover`) and
   positive invariance upgrade
   (`Papers.arxiv_2506_10388.exists_isPositivelyInvariant_of_hasIteratedBallCover`, Remark 2.7
   `\label{rem:POSINV}`).
2. Countable core construction
   (`Papers.arxiv_2506_10388.exists_countable_core_of_hasIteratedBallCover`) producing a
   countable precompact $S(T)$-positively invariant subset `E₀ ⊆ B` with
   `realUpperBoxDim E₀ ≤ Real.logb (1 / q) h` and exponential attraction of all bounded sets at
   every rate `ξ ∈ (0, -(Real.log q) / (T • 1))`.
3. Theorem 2.6: construction of the $T$-discrete exponential attractor
   `M₀ = A ∪ E₀ = closure E₀ ⊆ B` on complete metric spaces for asymptotically closed semigroups
   (`Papers.arxiv_2506_10388.exists_isDiscreteExponentialAttractor_of_hasIteratedBallCover`) and
   full necessary-and-sufficient equivalence
   (`Papers.arxiv_2506_10388.exists_isDiscreteExponentialAttractor_iff_covering`).
4. Remark 2.8 and Corollary 2.9: existence
   without asymptotic closedness when `S(T)` is sequentially closed on `closure B`
   (`Papers.arxiv_2506_10388.exists_isDiscreteExponentialAttractor_of_isSeqClosedMapOn`), and
   existence without asymptotic closedness or completeness when a global attractor `A` is known in
   advance
  (`Papers.arxiv_2506_10388.exists_isDiscreteExponentialAttractor_of_isGlobalAttractorSemigroup`).

## Main declarations

* `Papers.arxiv_2506_10388.HasIteratedBallCover`: iterated open-ball covering condition
  $N^V(S(kT)\mathbf{B}, a q^k) \le b h^k$ for $k \ge k_0$.
* `Papers.arxiv_2506_10388.exists_isPositivelyInvariant_of_hasIteratedBallCover`: Remark 2.7
  upgrade to a positively invariant bounded absorbing set.
* `Papers.arxiv_2506_10388.exists_countable_core_of_hasIteratedBallCover`: countable precompact
  $S(T)$-invariant core $\mathbf{E_0} \subseteq \mathbf{B}$ with explicit finite-set
  decomposition, upper box-counting dimension bound, and exponential attraction.
* `Papers.arxiv_2506_10388.exists_isDiscreteExponentialAttractor_of_hasIteratedBallCover`,
  `Papers.arxiv_2506_10388.exists_isDiscreteExponentialAttractor_iff_covering`: Theorem 2.6
  existence and necessary-and-sufficient equivalence.
* `Papers.arxiv_2506_10388.exists_isDiscreteExponentialAttractor_of_isSeqClosedMapOn`,
  `Papers.arxiv_2506_10388.exists_isDiscreteExponentialAttractor_of_isGlobalAttractorSemigroup`:
  Remark 2.8 and Corollary 2.9 variants.

## Source correspondence

* `Czaja-Sonner.tex`, Section 2 (Theorem 2.6 `\label{thm:EXDEXPAT}`,
  Remark 2.7 `\label{rem:POSINV}`, Remark 2.8 `\label{rem:closed}`, Corollary 2.9
  `\label{cor:WITHGLOBALATTR}`, lines 334–525).

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Topology Bornology Dynamics.Semigroup
open scoped NNReal ENNReal

namespace Papers.arxiv_2506_10388

/-! ### Iterated open-ball covering condition and positive-invariance upgrade -/

section IteratedBallCover

/-- The iterated open-ball covering condition on `B ⊆ V` at time step `T` with parameters
`(k₀, a, b, q, h)`: `0 < a`, `0 < b`, `q ∈ Ioo 0 1`, `1 ≤ h`, and for all `k ≥ k₀`,
`(Metric.internalOpenCoveringNumber (S (k • T) '' B) (a * q ^ k) : ℝ≥0∞) ≤`
`ENNReal.ofReal (b * h ^ k)`. -/
def HasIteratedBallCover {𝒯 V : Type*} [SMul ℕ 𝒯] [PseudoMetricSpace V]
    (S : 𝒯 → V → V) (T : 𝒯) (B : Set V) (k₀ : ℕ) (a b q h : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ q ∈ Set.Ioo 0 1 ∧ 1 ≤ h ∧
    ∀ k ≥ k₀,
      (Metric.internalOpenCoveringNumber (S (k • T) '' B) (a * q ^ k) : ℝ≥0∞) ≤
        ENNReal.ofReal (b * h ^ k)

lemma hasIteratedBallCover_def {𝒯 V : Type*} [SMul ℕ 𝒯] [PseudoMetricSpace V] :
    HasIteratedBallCover (𝒯 := 𝒯) (V := V) = fun S T B k₀ a b q h ↦
      0 < a ∧ 0 < b ∧ q ∈ Set.Ioo 0 1 ∧ 1 ≤ h ∧
        ∀ k ≥ k₀,
          (Metric.internalOpenCoveringNumber (S (k • T) '' B) (a * q ^ k) : ℝ≥0∞) ≤
            ENNReal.ofReal (b * h ^ k) := rfl

@[simp, grind =]
lemma hasIteratedBallCover_iff {𝒯 V : Type*} [SMul ℕ 𝒯] [PseudoMetricSpace V]
    {S : 𝒯 → V → V} {T : 𝒯} {B : Set V} {k₀ : ℕ} {a b q h : ℝ} :
    HasIteratedBallCover S T B k₀ a b q h ↔
      0 < a ∧ 0 < b ∧ q ∈ Set.Ioo 0 1 ∧ 1 ≤ h ∧
        ∀ k ≥ k₀,
          (Metric.internalOpenCoveringNumber (S (k • T) '' B) (a * q ^ k) : ℝ≥0∞) ≤
            ENNReal.ofReal (b * h ^ k) := Iff.rfl

lemma HasIteratedBallCover.pos_a {𝒯 V : Type*} [SMul ℕ 𝒯] [PseudoMetricSpace V]
    {S : 𝒯 → V → V} {T : 𝒯} {B : Set V} {k₀ : ℕ} {a b q h : ℝ}
    (hc : HasIteratedBallCover S T B k₀ a b q h) : 0 < a := hc.1

lemma HasIteratedBallCover.pos_b {𝒯 V : Type*} [SMul ℕ 𝒯] [PseudoMetricSpace V]
    {S : 𝒯 → V → V} {T : 𝒯} {B : Set V} {k₀ : ℕ} {a b q h : ℝ}
    (hc : HasIteratedBallCover S T B k₀ a b q h) : 0 < b := hc.2.1

lemma HasIteratedBallCover.q_mem_Ioo {𝒯 V : Type*} [SMul ℕ 𝒯] [PseudoMetricSpace V]
    {S : 𝒯 → V → V} {T : 𝒯} {B : Set V} {k₀ : ℕ} {a b q h : ℝ}
    (hc : HasIteratedBallCover S T B k₀ a b q h) : q ∈ Set.Ioo 0 1 := hc.2.2.1

lemma HasIteratedBallCover.one_le_h {𝒯 V : Type*} [SMul ℕ 𝒯] [PseudoMetricSpace V]
    {S : 𝒯 → V → V} {T : 𝒯} {B : Set V} {k₀ : ℕ} {a b q h : ℝ}
    (hc : HasIteratedBallCover S T B k₀ a b q h) : 1 ≤ h := hc.2.2.2.1

lemma HasIteratedBallCover.bound {𝒯 V : Type*} [SMul ℕ 𝒯] [PseudoMetricSpace V]
    {S : 𝒯 → V → V} {T : 𝒯} {B : Set V} {k₀ : ℕ} {a b q h : ℝ}
    (hc : HasIteratedBallCover S T B k₀ a b q h) {k : ℕ} (hk : k₀ ≤ k) :
    (Metric.internalOpenCoveringNumber (S (k • T) '' B) (a * q ^ k) : ℝ≥0∞) ≤
      ENNReal.ofReal (b * h ^ k) := hc.2.2.2.2 k hk

/-- Any nonempty bounded absorbing set `B₀` satisfying `HasIteratedBallCover` admits a nonempty
bounded positively invariant absorbing subset `B ⊆ B₀` satisfying `HasIteratedBallCover` with
doubled radius prefactor `2 * a` and identical `(k₀, b, q, h)`. -/
theorem exists_isPositivelyInvariant_of_hasIteratedBallCover {𝒯 V : Type*} [AddCommMonoid 𝒯]
    [LinearOrder 𝒯] [CanonicallyOrderedAdd 𝒯] [PseudoMetricSpace V]
    {S : 𝒯 → V → V} (hS : IsTimeSemigroup S) {T : 𝒯} {B₀ : Set V} (hB₀_ne : B₀.Nonempty)
    (hB₀_bdd : IsBounded B₀) (hB₀_abs : IsAbsorbingSemigroup S B₀)
    {k₀ : ℕ} {a b q h : ℝ} (hcov : HasIteratedBallCover S T B₀ k₀ a b q h) :
    ∃ B : Set V, B ⊆ B₀ ∧ B.Nonempty ∧ IsBounded B ∧ IsPositivelyInvariant S B ∧
      IsAbsorbingSemigroup S B ∧ HasIteratedBallCover S T B k₀ (2 * a) b q h := by
  rcases hB₀_abs B₀ hB₀_bdd with ⟨t₀, ht₀⟩
  let B : Set V := ⋃ t ≥ t₀, S t '' B₀
  have hB_sub : B ⊆ B₀ := by
    rintro y hy
    rcases mem_iUnion₂.mp hy with ⟨t, ht, hyt⟩
    exact ht₀ ht hyt
  have hB_ne : B.Nonempty := by
    rcases hB₀_ne with ⟨x₀, hx₀⟩
    exact ⟨S t₀ x₀, mem_iUnion₂.mpr ⟨t₀, le_rfl, ⟨x₀, hx₀, rfl⟩⟩⟩
  have hB_bdd : IsBounded B := hB₀_bdd.subset hB_sub
  have hB_inv : IsPositivelyInvariant S B := by
    rintro s _ ⟨y, hy, rfl⟩
    rcases mem_iUnion₂.mp hy with ⟨t, ht, x, hxB₀, rfl⟩
    rw [← hS.map_add]
    exact mem_iUnion₂.mpr ⟨s + t, le_trans ht le_add_self, ⟨x, hxB₀, rfl⟩⟩
  have hB_abs : IsAbsorbingSemigroup S B := fun G hG ↦ by
    rcases hB₀_abs G hG with ⟨t_G, ht_G⟩
    refine ⟨t₀ + t_G, ?_⟩
    rintro t ht y ⟨g, hgG, rfl⟩
    rcases exists_add_of_le ht with ⟨d, rfl⟩
    rw [show t₀ + t_G + d = (t₀ + d) + t_G by abel, hS.map_add]
    exact mem_iUnion₂.mpr ⟨t₀ + d, le_self_add, ⟨S t_G g, ht_G le_rfl ⟨g, hgG, rfl⟩, rfl⟩⟩
  have hB_cov : HasIteratedBallCover S T B k₀ (2 * a) b q h := by
    refine ⟨by linarith [hcov.pos_a], hcov.pos_b, hcov.q_mem_Ioo, hcov.one_le_h, fun k hk ↦ ?_⟩
    have himg : S (k • T) '' B ⊆ S (k • T) '' B₀ := image_mono hB_sub
    have hsub_cov : Metric.internalOpenCoveringNumber (S (k • T) '' B) ((2 * a) * q ^ k) ≤
        Metric.internalOpenCoveringNumber (S (k • T) '' B₀) (a * q ^ k) := by
      simpa [show (2 * a) * q ^ k / 2 = a * q ^ k by ring] using
        Metric.internalOpenCoveringNumber_mono_set_half (ρ := (2 * a) * q ^ k) himg
    exact (ENat.toENNReal_mono hsub_cov).trans (hcov.bound hk)
  exact ⟨B, hB_sub, hB_ne, hB_bdd, hB_inv, hB_abs, hB_cov⟩

/-- Every `T`-discrete exponential attractor `M₀` yields a nonempty bounded absorbing neighborhood
`B = ⋃ x ∈ M₀, ball x 1` satisfying `HasIteratedBallCover`. -/
theorem hasIteratedBallCover_of_isDiscreteExponentialAttractor {𝒯 V : Type*} [Semiring 𝒯]
    [LinearOrder 𝒯] [CanonicallyOrderedAdd 𝒯] [Archimedean 𝒯] [Module 𝒯 ℝ]
    [SMulPosMono 𝒯 ℝ] [SMulPosStrictMono 𝒯 ℝ] [PseudoMetricSpace V]
    {S : 𝒯 → V → V} {T : 𝒯} {M₀ : Set V} (hM₀ : IsDiscreteExponentialAttractor S T M₀) :
    ∃ B : Set V, B.Nonempty ∧ IsBounded B ∧ IsAbsorbingSemigroup S B ∧
      ∃ k₀ : ℕ, ∃ a b q h : ℝ, HasIteratedBallCover S T B k₀ a b q h := by
  rcases hM₀.exists_rate with ⟨ξ, hξ, hattr⟩
  let B : Set V := ⋃ x ∈ M₀, Metric.ball x 1
  obtain ⟨hB_bdd, hB_abs⟩ := isAbsorbingSemigroup_biUnion_ball_of_attractsBoundedSets
    hM₀.isCompact.isBounded (hattr.attractsBoundedSets hξ.le) zero_lt_one
  have hB_ne : B.Nonempty := ⟨hM₀.nonempty.some, mem_iUnion₂.mpr
    ⟨hM₀.nonempty.some, hM₀.nonempty.some_mem, Metric.mem_ball_self zero_lt_one⟩⟩
  have hT_real : 0 < T • (1 : ℝ) := by
    simpa [zero_smul] using smul_lt_smul_of_pos_right hM₀.pos (zero_lt_one : (0 : ℝ) < 1)
  have hnsmul_real : ∀ k : ℕ, (k • T) • (1 : ℝ) = (k : ℝ) * (T • (1 : ℝ)) := fun k ↦ by
    induction k with
    | zero => simp [zero_smul]
    | succ k ih =>
        rw [add_nsmul, one_nsmul, add_smul, ih]
        push_cast; ring
  let q : ℝ := Real.exp (-ξ * (T • (1 : ℝ)))
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  let χ₀ : ℝ := Metric.realUpperBoxDim M₀ + 1
  have hχ₀_lt : Metric.realUpperBoxDim M₀ < χ₀ := by dsimp [χ₀]; linarith
  have hev_dim := eventually_internalOpenCoveringNumber_le_rpow_of_hasFiniteUpperBoxDim
    hM₀.hasFiniteUpperBoxDim hχ₀_lt
  rcases mem_nhdsGT_iff_exists_Ioo_subset.mp hev_dim with ⟨δ, hδ, hδ_le⟩
  have hq_pow_tend : Tendsto (fun k : ℕ ↦ q ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
  have hev_k1 : ∀ᶠ k : ℕ in atTop, q ^ k < δ := hq_pow_tend.eventually (Iio_mem_nhds hδ)
  have hev_attr : ∀ᶠ t : 𝒯 in atTop,
      ENNReal.ofReal (Real.exp (ξ * (t • (1 : ℝ)))) * Metric.hausdorffESemidist (S t '' B) M₀ ≤
        ENNReal.ofReal (1 / 2) :=
    (ENNReal.tendsto_nhds_zero.mp (hattr B hB_bdd)) _ (ENNReal.ofReal_pos.mpr (by norm_num))
  rcases eventually_atTop.mp hev_attr with ⟨t₁, ht₁⟩
  rcases Archimedean.arch t₁ hM₀.pos with ⟨k₂, hk₂⟩
  rcases eventually_atTop.mp hev_k1 with ⟨k₁, hk₁⟩
  let k₀ : ℕ := max k₁ k₂
  let h : ℝ := Real.exp (χ₀ * ξ * (T • (1 : ℝ)))
  have hh1 : 1 ≤ h := Real.one_le_exp (mul_nonneg (mul_nonneg
    (by dsimp [χ₀]; linarith [Metric.realUpperBoxDim_nonneg M₀]) hξ.le) hT_real.le)
  refine ⟨B, hB_ne, hB_bdd, hB_abs, k₀, 4, 1, q, h, by norm_num, by norm_num, ⟨hq0, hq1⟩, hh1,
    fun k hk ↦ ?_⟩
  have hk1 : k₁ ≤ k := (le_max_left k₁ k₂).trans hk
  have hk2 : k₂ ≤ k := (le_max_right k₁ k₂).trans hk
  have hqk_mem : q ^ k ∈ Ioo 0 δ := ⟨pow_pos hq0 k, hk₁ k hk1⟩
  have hcov_M₀ : (Metric.internalOpenCoveringNumber M₀ (q ^ k) : ℝ≥0∞) ≤
      ENNReal.ofReal (1 * h ^ k) := by
    refine (hδ_le hqk_mem).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [one_mul]
    calc (q ^ k) ^ (-χ₀) = Real.exp (Real.log (q ^ k) * -χ₀) := by
          rw [Real.rpow_def_of_pos (pow_pos hq0 k)]
      _ = h ^ k := by
          dsimp [h, q]
          rw [Real.log_pow, Real.log_exp, ← Real.exp_nat_mul]
          congr 1; ring
  have ht_ge : t₁ ≤ k • T := hk₂.trans (nsmul_le_nsmul_left hM₀.pos.le hk2)
  have h_dist_lt : ENNReal.ofReal (Real.exp (ξ * ((k • T) • (1 : ℝ)))) *
      Metric.hausdorffESemidist (S (k • T) '' B) M₀ ≤ ENNReal.ofReal (1 / 2) := ht₁ (k • T) ht_ge
  have h_haus : Metric.hausdorffESemidist (S (k • T) '' B) M₀ < ENNReal.ofReal (q ^ k) := by
    have hmul := mul_le_mul_of_nonneg_left h_dist_lt
      (zero_le : 0 ≤ ENNReal.ofReal (Real.exp (-ξ * ((k • T) • (1 : ℝ)))))
    have hlhs : ENNReal.ofReal (Real.exp (-ξ * ((k • T) • (1 : ℝ)))) *
        (ENNReal.ofReal (Real.exp (ξ * ((k • T) • (1 : ℝ)))) *
          Metric.hausdorffESemidist (S (k • T) '' B) M₀) =
        Metric.hausdorffESemidist (S (k • T) '' B) M₀ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        show -ξ * ((k • T) • (1 : ℝ)) + ξ * ((k • T) • (1 : ℝ)) = 0 by ring,
        Real.exp_zero, ENNReal.ofReal_one, one_mul]
    rw [hlhs] at hmul
    refine hmul.trans_lt ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_lt_ofReal_iff (pow_pos hq0 k)]
    calc Real.exp (-ξ * ((k • T) • (1 : ℝ))) * (1 / 2)
      _ < Real.exp (-ξ * ((k • T) • (1 : ℝ))) * 1 :=
          mul_lt_mul_of_pos_left (by norm_num) (Real.exp_pos _)
      _ = q ^ k := by
          rw [mul_one, hnsmul_real k]
          dsimp [q]
          rw [← Real.exp_nat_mul]
          congr 1; ring
  have hsub : S (k • T) '' B ⊆ ⋃ x ∈ M₀, Metric.ball x (q ^ k) := fun y hy ↦ by
    rcases Metric.exists_dist_lt_of_hausdorffESemidist_lt h_haus hy with ⟨x, hxM₀, hyx⟩
    exact mem_iUnion₂.mpr ⟨x, hxM₀, Metric.mem_ball.mpr hyx⟩
  exact (ENat.toENNReal_mono
    (internalOpenCoveringNumber_four_mul_le_of_subset_iUnion_ball hsub)).trans hcov_M₀

end IteratedBallCover

/-! ### Countable core construction and $T$-discrete exponential attractor criterion -/

section DiscreteExponentialAttractorExistence

private lemma nsmul_smul_one_eq {𝒯 : Type*} [Semiring 𝒯] [Module 𝒯 ℝ]
    (k : ℕ) (T : 𝒯) : (k • T) • (1 : ℝ) = (k : ℝ) * (T • (1 : ℝ)) := by
  induction k with
  | zero => simp [zero_smul]
  | succ k ih =>
      rw [add_nsmul, one_nsmul, add_smul, ih]
      push_cast; ring

private lemma sum_geom_pow_le {h : ℝ} (hh : 1 ≤ h) {k₀ k : ℕ} (hk : k₀ ≤ k) :
    (∑ l ∈ Finset.range (k - k₀ + 1), h ^ (k - l)) ≤ ((k : ℝ) - (k₀ : ℝ) + 1) * h ^ k := by
  calc (∑ l ∈ Finset.range (k - k₀ + 1), h ^ (k - l))
    _ ≤ ∑ _l ∈ Finset.range (k - k₀ + 1), h ^ k :=
        Finset.sum_le_sum fun l _ ↦ pow_le_pow_right₀ hh (Nat.sub_le k l)
    _ = ((k - k₀ + 1 : ℕ) : ℝ) * h ^ k := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ((k : ℝ) - (k₀ : ℝ) + 1) * h ^ k := by
        congr 1; push_cast [hk]; ring

private lemma sum_sum_geom_pow_add_le {h : ℝ} (hh : 1 ≤ h) {k₀ k : ℕ} (hk : k₀ ≤ k) :
    (∑ l ∈ Finset.Icc k₀ k, ∑ m ∈ Finset.range (l - k₀ + 1), h ^ (l - m)) + h ^ k ≤
      2 * ((k : ℝ) - (k₀ : ℝ) + 1) ^ 2 * h ^ k := by
  have hk0 : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : (∑ l ∈ Finset.Icc k₀ k, ∑ m ∈ Finset.range (l - k₀ + 1), h ^ (l - m)) ≤
      ((k : ℝ) - (k₀ : ℝ) + 1) ^ 2 * h ^ k := by
    calc (∑ l ∈ Finset.Icc k₀ k, ∑ m ∈ Finset.range (l - k₀ + 1), h ^ (l - m))
      _ ≤ ∑ l ∈ Finset.Icc k₀ k, ((l : ℝ) - (k₀ : ℝ) + 1) * h ^ l := by
          refine Finset.sum_le_sum fun l hl ↦ sum_geom_pow_le hh (Finset.mem_Icc.mp hl).1
      _ ≤ ∑ _l ∈ Finset.Icc k₀ k, ((k : ℝ) - (k₀ : ℝ) + 1) * h ^ k := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          rcases Finset.mem_Icc.mp hl with ⟨hl1, hl2⟩
          have hl1r : (k₀ : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
          have hl2r : (l : ℝ) ≤ (k : ℝ) := by exact_mod_cast hl2
          exact mul_le_mul (by linarith) (pow_le_pow_right₀ hh hl2)
            (pow_nonneg (zero_le_one.trans hh) l) (by linarith)
      _ = ((k + 1 - k₀ : ℕ) : ℝ) * (((k : ℝ) - (k₀ : ℝ) + 1) * h ^ k) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      _ = ((k : ℝ) - (k₀ : ℝ) + 1) ^ 2 * h ^ k := by
          have hk1 : k₀ ≤ k + 1 := hk.trans (Nat.le_succ k)
          push_cast [hk1]; ring
  have h2 : h ^ k ≤ ((k : ℝ) - (k₀ : ℝ) + 1) ^ 2 * h ^ k := by
    have hsq : 1 ≤ ((k : ℝ) - (k₀ : ℝ) + 1) ^ 2 := by nlinarith
    simpa using mul_le_mul_of_nonneg_right hsq (pow_nonneg (zero_le_one.trans hh) k)
  linarith

/-- **Countable core construction from an iterated ball cover**: given a nonempty bounded
positively invariant absorbing set `B` satisfying `HasIteratedBallCover S T B k₀ a b q h`, there
exists a countable subset `E₀ ⊆ B` such that:
* `E₀` is nonempty, `S T '' E₀ ⊆ E₀`, and `E₀ = ⋃ k ≥ k₀, Q k` for finite sets
  `Q k ⊆ S (k • T) '' B` with `((Q k).card : ℝ) ≤ b * ((k : ℝ) - k₀ + 1) * h ^ k`;
* `E₀` is totally bounded, satisfies
  `(Metric.internalOpenCoveringNumber E₀ (2 * a * q ^ k) : ℝ≥0∞) ≤`
  `ENNReal.ofReal (2 * b * (k - k₀ + 1)^2 * h^k)` for `k ≥ k₀`, and has finite upper
  box-counting dimension bounded by `Real.logb (1 / q) h`;
* `E₀` exponentially attracts every bounded subset of `V` at every rate
  `ξ ∈ (0, -(Real.log q) / (T • 1))`. -/
theorem exists_countable_core_of_hasIteratedBallCover {𝒯 V : Type*} [Semiring 𝒯]
    [LinearOrder 𝒯] [IsOrderedCancelAddMonoid 𝒯] [CanonicallyOrderedAdd 𝒯] [Sub 𝒯] [OrderedSub 𝒯]
    [Archimedean 𝒯] [Module 𝒯 ℝ] [SMulPosMono 𝒯 ℝ] [SMulPosStrictMono 𝒯 ℝ]
    [PseudoMetricSpace V] {S : 𝒯 → V → V} (hS : IsTimeSemigroup S) {T : 𝒯} (hT : 0 < T)
    {B : Set V} (hB_ne : B.Nonempty) (hB_inv : IsPositivelyInvariant S B)
    (hB_abs : IsAbsorbingSemigroup S B) {k₀ : ℕ} {a b q h : ℝ}
    (hcov : HasIteratedBallCover S T B k₀ a b q h) :
    ∃ E₀ : Set V, E₀ ⊆ B ∧ E₀.Nonempty ∧ E₀.Countable ∧ TotallyBounded E₀ ∧
      S T '' E₀ ⊆ E₀ ∧ Metric.HasFiniteUpperBoxDim E₀ ∧
      Metric.realUpperBoxDim E₀ ≤ Real.logb (1 / q) h ∧
      (∃ Q : ℕ → Finset V, E₀ = (⋃ k ≥ k₀, (Q k : Set V)) ∧
        ∀ k ≥ k₀, (Q k : Set V) ⊆ S (k • T) '' B ∧
          ((Q k).card : ℝ) ≤ b * ((k : ℝ) - (k₀ : ℝ) + 1) * h ^ k) ∧
      (∀ k ≥ k₀, (Metric.internalOpenCoveringNumber E₀ (2 * a * q ^ k) : ℝ≥0∞) ≤
        ENNReal.ofReal (2 * b * ((k : ℝ) - (k₀ : ℝ) + 1) ^ 2 * h ^ k)) ∧
      (∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log q) / (T • (1 : ℝ)) →
        ExponentiallyAttractsAt S ξ E₀) := by
  classical
  have ha := hcov.pos_a
  have hb := hcov.pos_b
  have hq := hcov.q_mem_Ioo
  have hh := hcov.one_le_h
  have hh_nn : 0 ≤ h := zero_le_one.trans hh
  have hW_ex : ∀ k : ℕ, ∃ W : Finset V,
      (k₀ ≤ k → (W : Set V) ⊆ S (k • T) '' B ∧
        S (k • T) '' B ⊆ ⋃ x ∈ W, Metric.ball x (a * q ^ k) ∧
        (W.card : ℝ) ≤ b * h ^ k) := fun k ↦ by
    by_cases hk : k₀ ≤ k
    · have hB_nn : 0 ≤ b * h ^ k := mul_nonneg hb.le (pow_nonneg hh_nn k)
      rcases (coe_internalOpenCoveringNumber_le_ofReal_iff hB_nn).mp (hcov.bound hk) with
        ⟨W, hWB, hWcov, hWcard⟩
      exact ⟨W, fun _ ↦ ⟨hWB, hWcov, hWcard⟩⟩
    · exact ⟨∅, fun hle ↦ (hk hle).elim⟩
  choose W hW using hW_ex
  let Q : ℕ → Finset V := fun k ↦
    (Finset.range (k - k₀ + 1)).biUnion fun l ↦ (W (k - l)).image (S (l • T))
  have hQ_base : Q k₀ = W k₀ := by
    simp only [Q, Nat.sub_self, zero_add, Finset.range_one]
    ext y
    simp [hS.map_zero]
  have hQ_img : ∀ k ≥ k₀, S T '' (Q k : Set V) ⊆ (Q (k + 1) : Set V) := fun k hk ↦ by
    rintro _ ⟨y, hyQ, rfl⟩
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hyQ) with ⟨l, hl, hy_img⟩
    rcases Finset.mem_image.mp hy_img with ⟨x, hxW, rfl⟩
    rw [Finset.mem_range] at hl
    refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨l + 1, Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨x, ?_, ?_⟩⟩)
    · rwa [show k + 1 - (l + 1) = k - l by omega]
    · rw [add_nsmul, one_nsmul, add_comm (l • T) T, hS.map_add]
  have hQ_sub : ∀ k ≥ k₀, (Q k : Set V) ⊆ S (k • T) '' B := fun k hk y hyQ ↦ by
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hyQ) with ⟨l, hl, hy_img⟩
    rcases Finset.mem_image.mp hy_img with ⟨x, hxW, rfl⟩
    rw [Finset.mem_range] at hl
    have hkl : k₀ ≤ k - l := by omega
    rcases (hW (k - l) hkl).1 (Finset.mem_coe.mpr hxW) with ⟨z, hzB, hzx⟩
    rw [← hzx, ← hS.map_add, ← add_nsmul, show l + (k - l) = k by omega]
    exact ⟨z, hzB, rfl⟩
  have hQ_eq : ∀ k ≥ k₀, (Q k : Set V) = ⋃ l ∈ Finset.range (k - k₀ + 1),
      S (l • T) '' (W (k - l) : Set V) := fun k _ ↦ by
    ext y
    simp only [Q, Finset.coe_biUnion, Finset.coe_image, mem_iUnion, mem_image, Finset.mem_coe,
      Finset.mem_range, exists_prop]
  have hQ_card_sum : ∀ k ≥ k₀, ((Q k).card : ℝ) ≤
      b * ∑ l ∈ Finset.range (k - k₀ + 1), h ^ (k - l) := fun k hk ↦ by
    dsimp only [Q]
    calc (((Finset.range (k - k₀ + 1)).biUnion fun l ↦ (W (k - l)).image (S (l • T))).card : ℝ)
      _ ≤ ∑ l ∈ Finset.range (k - k₀ + 1), (((W (k - l)).image (S (l • T))).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ l ∈ Finset.range (k - k₀ + 1), ((W (k - l)).card : ℝ) := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          exact_mod_cast Finset.card_image_le
      _ ≤ ∑ l ∈ Finset.range (k - k₀ + 1), b * h ^ (k - l) := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hkl : k₀ ≤ k - l := by
            rw [Finset.mem_range] at hl; omega
          exact (hW (k - l) hkl).2.2
      _ = b * ∑ l ∈ Finset.range (k - k₀ + 1), h ^ (k - l) := by rw [Finset.mul_sum]
  have hQ_card : ∀ k ≥ k₀, ((Q k).card : ℝ) ≤ b * ((k : ℝ) - (k₀ : ℝ) + 1) * h ^ k :=
    fun k hk ↦ (hQ_card_sum k hk).trans <| by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (sum_geom_pow_le hh hk) hb.le
  let E₀ : Set V := ⋃ k ≥ k₀, (Q k : Set V)
  have hE₀_sub_B : E₀ ⊆ B := by
    rintro y hy
    rcases mem_iUnion₂.mp hy with ⟨k, hk, hyQ⟩
    rcases hQ_sub k hk hyQ with ⟨x, hxB, rfl⟩
    exact hB_inv.mem_of_mem (k • T) hxB
  have hW_ne : ∀ k ≥ k₀, (W k).Nonempty := fun k hk ↦ by
    rcases hB_ne with ⟨x₀, hx₀⟩
    have hmem : S (k • T) x₀ ∈ S (k • T) '' B := ⟨x₀, hx₀, rfl⟩
    rcases mem_iUnion₂.mp ((hW k hk).2.1 hmem) with ⟨w, hwW, _⟩
    exact ⟨w, hwW⟩
  have hE₀_ne : E₀.Nonempty := by
    rcases hW_ne k₀ le_rfl with ⟨w, hw⟩
    refine ⟨w, mem_iUnion₂.mpr ⟨k₀, le_rfl, ?_⟩⟩
    rw [hQ_base]; exact hw
  have hE₀_count : E₀.Countable :=
    countable_iUnion fun k ↦ countable_iUnion fun _ ↦ (Q k).countable_toSet
  have hE₀_inv : S T '' E₀ ⊆ E₀ := by
    rintro _ ⟨y, hy, rfl⟩
    rcases mem_iUnion₂.mp hy with ⟨k, hk, hyQ⟩
    exact mem_iUnion₂.mpr ⟨k + 1, hk.trans (Nat.le_succ k), hQ_img k hk ⟨y, hyQ, rfl⟩⟩
  have hE₀_cov : ∀ k ≥ k₀, (Metric.internalOpenCoveringNumber E₀ (2 * a * q ^ k) : ℝ≥0∞) ≤
      ENNReal.ofReal (2 * b * ((k : ℝ) - (k₀ : ℝ) + 1) ^ 2 * h ^ k) := fun k hk ↦ by
    let Ffin : Finset V := (Finset.Icc k₀ k).biUnion Q
    have hF_sub : (Ffin : Set V) ⊆ E₀ := by
      intro y hy
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hy) with ⟨l, hl, hyQ⟩
      exact mem_iUnion₂.mpr ⟨l, (Finset.mem_Icc.mp hl).1, hyQ⟩
    have hE₀_split : E₀ ⊆ (Ffin : Set V) ∪ (S (k • T) '' B ∩ E₀) := by
      intro y hy
      rcases mem_iUnion₂.mp hy with ⟨l, hl, hyQ⟩
      rcases le_or_gt l k with hlk | hkl
      · left
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨l, Finset.mem_Icc.mpr ⟨hl, hlk⟩, hyQ⟩)
      · right
        refine ⟨?_, hy⟩
        rcases hQ_sub l hl hyQ with ⟨x, hxB, rfl⟩
        rcases Nat.le.dest hkl.le with ⟨d, hd⟩
        rw [← hd, add_nsmul, hS.map_add]
        exact ⟨S (d • T) x, hB_inv.mem_of_mem (d • T) hxB, rfl⟩
    have hF_card : (Ffin.card : ℝ) ≤
        b * ∑ l ∈ Finset.Icc k₀ k, ∑ m ∈ Finset.range (l - k₀ + 1), h ^ (l - m) := by
      calc (Ffin.card : ℝ)
        _ ≤ ∑ l ∈ Finset.Icc k₀ k, ((Q l).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ l ∈ Finset.Icc k₀ k, b * ∑ m ∈ Finset.range (l - k₀ + 1), h ^ (l - m) :=
            Finset.sum_le_sum fun l hl ↦ hQ_card_sum l (Finset.mem_Icc.mp hl).1
        _ = b * ∑ l ∈ Finset.Icc k₀ k, ∑ m ∈ Finset.range (l - k₀ + 1), h ^ (l - m) := by
            rw [Finset.mul_sum]
    have hS_cov : (Metric.internalOpenCoveringNumber (S (k • T) '' B ∩ E₀) (2 * a * q ^ k) :
        ℝ≥0∞) ≤ ENNReal.ofReal (b * h ^ k) := by
      have hsub_cov : Metric.internalOpenCoveringNumber (S (k • T) '' B ∩ E₀) (2 * a * q ^ k) ≤
          Metric.internalOpenCoveringNumber (S (k • T) '' B) (a * q ^ k) := by
        simpa [show 2 * a * q ^ k / 2 = a * q ^ k by ring] using
          Metric.internalOpenCoveringNumber_mono_set_half (ρ := 2 * a * q ^ k) inter_subset_left
      exact (ENat.toENNReal_mono hsub_cov).trans (hcov.bound hk)
    have hB_nn : 0 ≤ b * h ^ k := mul_nonneg hb.le (pow_nonneg hh_nn k)
    rcases (coe_internalOpenCoveringNumber_le_ofReal_iff hB_nn).mp hS_cov with
      ⟨Z, hZ_sub, hZ_cov, hZ_card⟩
    have hpos_r : 0 < 2 * a * q ^ k := mul_pos (mul_pos two_pos ha) (pow_pos hq.1 k)
    have hpos_sq : 0 ≤ ((k : ℝ) - (k₀ : ℝ) + 1) ^ 2 := sq_nonneg _
    have h_bound_nn : 0 ≤ 2 * b * ((k : ℝ) - (k₀ : ℝ) + 1) ^ 2 * h ^ k :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hb.le) hpos_sq) (pow_nonneg hh_nn k)
    refine (coe_internalOpenCoveringNumber_le_ofReal_iff h_bound_nn).mpr
      ⟨Ffin ∪ Z, ?_, ?_, ?_⟩
    · rw [Finset.coe_union]
      exact union_subset hF_sub (hZ_sub.trans inter_subset_right)
    · intro y hy
      rcases hE₀_split hy with hyF | hyS
      · exact mem_iUnion₂.mpr ⟨y, Finset.mem_union_left _ (Finset.mem_coe.mp hyF),
          Metric.mem_ball_self hpos_r⟩
      · rcases mem_iUnion₂.mp (hZ_cov hyS) with ⟨z, hzZ, hyz⟩
        exact mem_iUnion₂.mpr ⟨z, Finset.mem_union_right _ hzZ, hyz⟩
    · calc ((Ffin ∪ Z).card : ℝ)
        _ ≤ (Ffin.card : ℝ) + (Z.card : ℝ) := by exact_mod_cast Finset.card_union_le Ffin Z
        _ ≤ b * ∑ l ∈ Finset.Icc k₀ k, ∑ m ∈ Finset.range (l - k₀ + 1), h ^ (l - m) +
              b * h ^ k := add_le_add hF_card hZ_card
        _ = b * ((∑ l ∈ Finset.Icc k₀ k, ∑ m ∈ Finset.range (l - k₀ + 1), h ^ (l - m)) +
              h ^ k) := by ring
        _ ≤ b * (2 * ((k : ℝ) - (k₀ : ℝ) + 1) ^ 2 * h ^ k) :=
            mul_le_mul_of_nonneg_left (sum_sum_geom_pow_add_le hh hk) hb.le
        _ = 2 * b * ((k : ℝ) - (k₀ : ℝ) + 1) ^ 2 * h ^ k := by ring
  obtain ⟨hE₀_dim, hE₀_dim_le⟩ :=
    hasFiniteUpperBoxDim_and_realUpperBoxDim_le_of_internalOpenCoveringNumber_geom_zero
      (by positivity) (by positivity) hq hh hE₀_cov
  have hE₀_attr : ∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log q) / (T • (1 : ℝ)) →
      ExponentiallyAttractsAt S ξ E₀ := fun ξ hξ0 hξ_lt G hG ↦ by
    have hT_real : 0 < T • (1 : ℝ) := by
      simpa [zero_smul] using smul_lt_smul_of_pos_right hT (zero_lt_one : (0 : ℝ) < 1)
    have h_rate_neg : ξ * (T • (1 : ℝ)) + Real.log q < 0 := by
      have hmul := mul_lt_mul_of_pos_right hξ_lt hT_real
      rw [div_mul_cancel₀ _ hT_real.ne'] at hmul
      linarith
    have hW_mem_E₀ : ∀ k ≥ k₀, (W k : Set V) ⊆ E₀ := fun k hk x hxW ↦ by
      refine mem_iUnion₂.mpr ⟨k, hk, ?_⟩
      rw [hQ_eq k hk]
      refine mem_iUnion₂.mpr ⟨0, by simp, x, ?_, by simp [hS.map_zero]⟩
      simpa using hxW
    have h_kB : ∀ k ≥ k₀,
        Metric.hausdorffESemidist (S (k • T) '' B) E₀ ≤ ENNReal.ofReal (a * q ^ k) := fun k hk ↦ by
      refine Metric.hausdorffESemidist_le_iff.mpr fun y hy ↦ ?_
      rcases mem_iUnion₂.mp ((hW k hk).2.1 hy) with ⟨w, hwW, hyw⟩
      exact (Metric.infEDist_le_edist_of_mem (hW_mem_E₀ k hk hwW)).trans
        ((edist_dist y w).trans_le (ENNReal.ofReal_le_ofReal (Metric.mem_ball.mp hyw).le))
    rcases hB_abs G hG with ⟨t_G, ht_G⟩
    have hlim_seq : Tendsto (fun k : ℕ ↦
        ENNReal.ofReal (Real.exp (ξ * (t_G • (1 : ℝ)) + ξ * (T • (1 : ℝ)))) *
          ENNReal.ofReal (Real.exp ((ξ * (T • (1 : ℝ)) + Real.log q) * k) * a)) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun k : ℕ ↦
          Real.exp ((ξ * (T • (1 : ℝ)) + Real.log q) * (k : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp ((tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg
          h_rate_neg)
      have hreal0 : Tendsto (fun k : ℕ ↦
          Real.exp (ξ * (t_G • (1 : ℝ)) + ξ * (T • (1 : ℝ))) *
            (Real.exp ((ξ * (T • (1 : ℝ)) + Real.log q) * (k : ℝ)) * a)) atTop (𝓝 0) := by
        simpa [mul_zero] using tendsto_const_nhds.mul (hexp0.mul tendsto_const_nhds)
      have h0 : ENNReal.ofReal 0 = 0 := ENNReal.ofReal_zero
      refine (h0 ▸ (ENNReal.continuous_ofReal.tendsto 0).comp hreal0).congr fun k ↦ ?_
      change ENNReal.ofReal (Real.exp (ξ * (t_G • (1 : ℝ)) + ξ * (T • (1 : ℝ))) *
          (Real.exp ((ξ * (T • (1 : ℝ)) + Real.log q) * (k : ℝ)) * a)) =
        ENNReal.ofReal (Real.exp (ξ * (t_G • (1 : ℝ)) + ξ * (T • (1 : ℝ)))) *
          ENNReal.ofReal (Real.exp ((ξ * (T • (1 : ℝ)) + Real.log q) * (k : ℝ)) * a)
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    rcases eventually_atTop.mp ((ENNReal.tendsto_nhds_zero.mp hlim_seq) ε hε) with ⟨k₁, hk₁⟩
    let k₂ : ℕ := max k₀ k₁
    refine eventually_atTop.mpr ⟨t_G + k₂ • T, fun t ht ↦ ?_⟩
    rcases exists_add_of_le ht with ⟨s, rfl⟩
    let u : 𝒯 := k₂ • T + s
    have h_arch : ∃ n : ℕ, u < (n + 1) • T := by
      rcases Archimedean.arch u hT with ⟨n, hn⟩
      refine ⟨n, hn.trans_lt ?_⟩
      rw [add_nsmul, one_nsmul]
      exact lt_add_of_pos_right (n • T) hT
    have h_ex_k : ∃ n : ℕ, k₂ ≤ n ∧ u < (n + 1) • T := by
      rcases h_arch with ⟨n, hn⟩
      refine ⟨max k₂ n, le_max_left _ _, hn.trans_le ?_⟩
      exact nsmul_le_nsmul_left hT.le (Nat.add_le_add_right (le_max_right _ _) 1)
    let k : ℕ := Nat.find h_ex_k
    have hk_spec : k₂ ≤ k ∧ u < (k + 1) • T := Nat.find_spec h_ex_k
    have hk_ge_k₂ : k₂ ≤ k := hk_spec.1
    have hk_le_u : k • T ≤ u := by
      by_cases hkeq : k = k₂
      · rw [hkeq]; exact le_self_add
      · have hk_gt : k₂ < k := lt_of_le_of_ne hk_ge_k₂ (Ne.symm hkeq)
        have hpos_k : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le k₂) hk_gt
        let m : ℕ := k - 1
        have hm : m + 1 = k := Nat.sub_add_cancel hpos_k
        have hm_lt : m < k := by omega
        have hm_not := Nat.find_min h_ex_k hm_lt
        push Not at hm_not
        have hm_ge : k₂ ≤ m := by omega
        have hle := hm_not hm_ge
        rwa [hm] at hle
    have hu_lt_succ : u < k • T + T := by
      have h2 := hk_spec.2
      rwa [add_nsmul, one_nsmul] at h2
    let r₀ : 𝒯 := u - k • T
    have hu_eq : k • T + r₀ = u := add_tsub_cancel_of_le hk_le_u
    have hr₀_lt : r₀ < T := by
      refine lt_of_add_lt_add_left (a := k • T) ?_
      rwa [hu_eq]
    have ht_eq : t_G + k₂ • T + s = (k • T + r₀) + t_G := by
      rw [hu_eq]
      dsimp [u]
      abel
    have hsmul_le : (t_G + k₂ • T + s) • (1 : ℝ) ≤
        t_G • (1 : ℝ) + (k : ℝ) * (T • (1 : ℝ)) + T • (1 : ℝ) := by
      rw [ht_eq, add_smul, add_smul, nsmul_smul_one_eq k T]
      have hr₀_le : r₀ • (1 : ℝ) ≤ T • (1 : ℝ) :=
        smul_le_smul_of_nonneg_right hr₀_lt.le zero_le_one
      linarith
    have h_img_sub : S (t_G + k₂ • T + s) '' G ⊆ S (k • T) '' B := by
      rw [ht_eq, hS.image_add, hS.image_add]
      exact image_mono <| (image_mono (ht_G le_rfl)).trans (hB_inv r₀)
    have h_haus_le : Metric.hausdorffESemidist (S (t_G + k₂ • T + s) '' G) E₀ ≤
        ENNReal.ofReal (a * q ^ k) :=
      (Metric.hausdorffESemidist_mono_left h_img_sub).trans
        (h_kB k ((le_max_left k₀ k₁).trans hk_ge_k₂))
    have hexp_le : ENNReal.ofReal (Real.exp (ξ * ((t_G + k₂ • T + s) • (1 : ℝ)))) *
        Metric.hausdorffESemidist (S (t_G + k₂ • T + s) '' G) E₀ ≤
        ENNReal.ofReal (Real.exp (ξ * (t_G • (1 : ℝ)) + ξ * (T • (1 : ℝ)))) *
          ENNReal.ofReal (Real.exp ((ξ * (T • (1 : ℝ)) + Real.log q) * k) * a) := by
      calc ENNReal.ofReal (Real.exp (ξ * ((t_G + k₂ • T + s) • (1 : ℝ)))) *
            Metric.hausdorffESemidist (S (t_G + k₂ • T + s) '' G) E₀
        _ ≤ ENNReal.ofReal (Real.exp (ξ * (t_G • (1 : ℝ) + (k : ℝ) * (T • (1 : ℝ)) +
              T • (1 : ℝ)))) * ENNReal.ofReal (a * q ^ k) := by
            refine mul_le_mul' ?_ h_haus_le
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left hsmul_le hξ0.le))
        _ = ENNReal.ofReal (Real.exp (ξ * (t_G • (1 : ℝ)) + ξ * (T • (1 : ℝ)))) *
              ENNReal.ofReal (Real.exp ((ξ * (T • (1 : ℝ)) + Real.log q) * k) * a) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
              ← ENNReal.ofReal_mul (Real.exp_pos _).le]
            congr 1
            have hqk : q ^ k = Real.exp (Real.log q * k) := by
              calc q ^ k = (Real.exp (Real.log q)) ^ k := by rw [Real.exp_log hq.1]
                _ = Real.exp ((k : ℝ) * Real.log q) := (Real.exp_nat_mul (Real.log q) k).symm
                _ = Real.exp (Real.log q * (k : ℝ)) := by ring_nf
            rw [hqk]
            calc Real.exp (ξ * (t_G • (1 : ℝ) + (k : ℝ) * (T • (1 : ℝ)) + T • (1 : ℝ))) *
                  (a * Real.exp (Real.log q * (k : ℝ)))
              _ = a * (Real.exp (ξ * (t_G • (1 : ℝ) + (k : ℝ) * (T • (1 : ℝ)) + T • (1 : ℝ))) *
                    Real.exp (Real.log q * (k : ℝ))) := by ring
              _ = a * Real.exp ((ξ * (t_G • (1 : ℝ)) + ξ * (T • (1 : ℝ))) +
                    (ξ * (T • (1 : ℝ)) + Real.log q) * (k : ℝ)) := by
                  rw [← Real.exp_add]; congr 2; ring
              _ = Real.exp (ξ * (t_G • (1 : ℝ)) + ξ * (T • (1 : ℝ))) *
                    (Real.exp ((ξ * (T • (1 : ℝ)) + Real.log q) * (k : ℝ)) * a) := by
                  rw [Real.exp_add]; ring
    exact hexp_le.trans (hk₁ k ((le_max_right k₀ k₁).trans hk_ge_k₂))
  exact ⟨E₀, hE₀_sub_B, hE₀_ne, hE₀_count, hE₀_dim.totallyBounded, hE₀_inv, hE₀_dim,
    hE₀_dim_le, ⟨Q, rfl, fun k hk ↦ ⟨hQ_sub k hk, hQ_card k hk⟩⟩, hE₀_cov, hE₀_attr⟩

/-- Closure decomposition `closure (⋃ k ≥ k₀, Q k) = A ∪ ⋃ k ≥ k₀, Q k` for a sequence of finite
blocks `Q k ⊆ S (k • T) '' B` when `A` is a global attractor contained in `closure (⋃ k ≥ k₀, Q k)`.
-/
theorem closure_union_subset_of_finite_blocks {𝒯 V : Type*} [AddCommMonoid 𝒯] [LinearOrder 𝒯]
    [IsOrderedCancelAddMonoid 𝒯] [Archimedean 𝒯] [MetricSpace V]
    {S : 𝒯 → V → V} {T : 𝒯} (hT : 0 < T)
    {A B : Set V} (hA : IsGlobalAttractorSemigroup S A) (hB_bdd : IsBounded B)
    {k₀ : ℕ} {Q : ℕ → Finset V} (hQ_sub : ∀ k ≥ k₀, (Q k : Set V) ⊆ S (k • T) '' B)
    (hA_sub : A ⊆ closure (⋃ k ≥ k₀, (Q k : Set V))) :
    closure (⋃ k ≥ k₀, (Q k : Set V)) = A ∪ ⋃ k ≥ k₀, (Q k : Set V) := by
  let E₀ : Set V := ⋃ k ≥ k₀, (Q k : Set V)
  refine Subset.antisymm ?_ (union_subset hA_sub subset_closure)
  intro x hxM₀
  rcases mem_closure_iff_seq_limit.mp hxM₀ with ⟨x_seq, hx_mem, hx_lim⟩
  have hex_k : ∀ l : ℕ, ∃ k, k ≥ k₀ ∧ x_seq l ∈ (Q k : Set V) := fun l ↦ by
    rcases mem_iUnion₂.mp (hx_mem l) with ⟨k, hk, hxk⟩
    exact ⟨k, hk, hxk⟩
  choose k_seq hk_ge hk_mem using hex_k
  by_cases hbdd_k : ∃ N : ℕ, ∀ l : ℕ, k_seq l ≤ N
  · rcases hbdd_k with ⟨N, hN⟩
    let F : Set V := ⋃ k ∈ Icc k₀ N, (Q k : Set V)
    have hF_fin : F.Finite :=
      (Set.finite_Icc k₀ N).biUnion fun k _ ↦ (Q k).finite_toSet
    have hxF : x ∈ F := hF_fin.isClosed.mem_of_tendsto hx_lim (Eventually.of_forall fun l ↦
      mem_iUnion₂.mpr ⟨k_seq l, ⟨hk_ge l, hN l⟩, hk_mem l⟩)
    rcases mem_iUnion₂.mp hxF with ⟨k, hk_Icc, hxk⟩
    right; exact mem_iUnion₂.mpr ⟨k, hk_Icc.1, hxk⟩
  · push Not at hbdd_k
    have hsub_seq : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, j ≤ k_seq (φ j) := by
      have hstep : ∀ (n m : ℕ), ∃ l > m, k_seq l ≥ n := fun n m ↦ by
        by_contra hnone; push Not at hnone
        let M : ℕ := max n ((Finset.range (m + 1)).sup k_seq)
        rcases hbdd_k M with ⟨l, hl⟩
        have hl_gt : m < l := by
          by_contra hle
          have hmem : l ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
          have hsup : k_seq l ≤ (Finset.range (m + 1)).sup k_seq := Finset.le_sup hmem
          omega
        have hk_lt : k_seq l < n := hnone l hl_gt
        omega
      let φ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0 0)) fun j prev ↦
        Classical.choose (hstep (j + 1) prev)
      exact ⟨φ, strictMono_nat_of_lt_succ fun j ↦ (Classical.choose_spec (hstep (j + 1) (φ j))).1,
        fun j ↦ by
          cases j with
          | zero => exact Nat.zero_le _
          | succ j => exact (Classical.choose_spec (hstep (j + 1) (φ j))).2⟩
    rcases hsub_seq with ⟨φ, hφ_strict, hφ_ge⟩
    have h_inf_zero : Tendsto (fun j : ℕ ↦ Metric.infEDist (x_seq (φ j)) A) atTop (𝓝 0) := by
      have hattr_B := hA.attractsBoundedSets B hB_bdd
      have hτ_top : Tendsto (fun j ↦ (k_seq (φ j)) • T) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ by
          rcases Archimedean.arch b hT with ⟨n, hn⟩
          refine ⟨n, fun j hj ↦ hn.trans (nsmul_le_nsmul_left hT.le (hj.trans (hφ_ge j)))⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hattr_B.comp hτ_top) (fun _ ↦ zero_le) fun j ↦
        Metric.infEDist_le_hausdorffESemidist (hQ_sub (k_seq (φ j)) (hk_ge (φ j)) (hk_mem (φ j)))
    have h_lim_edist : Tendsto (fun j : ℕ ↦ Metric.infEDist (x_seq (φ j)) A) atTop
        (𝓝 (Metric.infEDist x A)) :=
      (Metric.continuous_infEDist.tendsto x).comp (hx_lim.comp hφ_strict.tendsto_atTop)
    left
    exact (Metric.mem_iff_infEDist_zero_of_closed hA.isCompact.isClosed).mpr
      (tendsto_nhds_unique h_lim_edist h_inf_zero)

/-- Upper box-counting dimension bound `realUpperBoxDim A ≤ Real.logb (1 / q) h` for a global
attractor `A ⊆ B` under an iterated open-ball cover `HasIteratedBallCover S T B k₀ a b q h`. -/
theorem globalAttractor_upperBoxDim_le_of_cover {𝒯 V : Type*} [SMul ℕ 𝒯] [Preorder 𝒯]
    [PseudoMetricSpace V] {S : 𝒯 → V → V} {T : 𝒯} {A B : Set V}
    (hA : IsGlobalAttractorSemigroup S A) (hA_sub_B : A ⊆ B)
    {k₀ : ℕ} {a b q h : ℝ} (hcov : HasIteratedBallCover S T B k₀ a b q h) :
    Metric.HasFiniteUpperBoxDim A ∧ Metric.realUpperBoxDim A ≤ Real.logb (1 / q) h := by
  have hA_cov : ∀ k ≥ k₀, (Metric.internalOpenCoveringNumber A (2 * a * q ^ k) : ℝ≥0∞) ≤
      ENNReal.ofReal (b * ((k : ℝ) - (k₀ : ℝ) + 1) ^ 2 * h ^ k) := fun k hk ↦ by
    have hsub : A ⊆ S (k • T) '' B := by
      have hinvA : S (k • T) '' A = A := hA.isInvariantSemigroup (k • T)
      rw [← hinvA]
      exact image_mono hA_sub_B
    have hsub_cov : Metric.internalOpenCoveringNumber A (2 * a * q ^ k) ≤
        Metric.internalOpenCoveringNumber (S (k • T) '' B) (a * q ^ k) := by
      simpa [show 2 * a * q ^ k / 2 = a * q ^ k by ring] using
        Metric.internalOpenCoveringNumber_mono_set_half (ρ := 2 * a * q ^ k) hsub
    have h1 : (Metric.internalOpenCoveringNumber A (2 * a * q ^ k) : ℝ≥0∞) ≤
        ENNReal.ofReal (b * h ^ k) :=
      (ENat.toENNReal_mono hsub_cov).trans (hcov.bound hk)
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have hk0 : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsq : 1 ≤ ((k : ℝ) - (k₀ : ℝ) + 1) ^ 2 := by nlinarith
    calc b * h ^ k = b * 1 * h ^ k := by ring
      _ ≤ b * ((k : ℝ) - (k₀ : ℝ) + 1) ^ 2 * h ^ k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hcov.pos_b.le)
            (pow_nonneg (zero_le_one.trans hcov.one_le_h) k)
  exact hasFiniteUpperBoxDim_and_realUpperBoxDim_le_of_internalOpenCoveringNumber_geom_zero
    (by linarith [hcov.pos_a]) hcov.pos_b hcov.q_mem_Ioo hcov.one_le_h hA_cov

private lemma rate_half_spec {𝒯 : Type*} [Semiring 𝒯] [Preorder 𝒯] [Module 𝒯 ℝ]
    [SMulPosStrictMono 𝒯 ℝ] {T : 𝒯} (hT : 0 < T) {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    0 < (-(Real.log q) / (T • (1 : ℝ))) / 2 ∧
      (-(Real.log q) / (T • (1 : ℝ))) / 2 < -(Real.log q) / (T • (1 : ℝ)) := by
  have hT_real : 0 < T • (1 : ℝ) := by
    simpa [zero_smul] using smul_lt_smul_of_pos_right hT (zero_lt_one : (0 : ℝ) < 1)
  have hpos : 0 < -(Real.log q) / (T • (1 : ℝ)) :=
    div_pos (neg_pos.mpr (Real.log_neg hq.1 hq.2)) hT_real
  exact ⟨half_pos hpos, half_lt_self hpos⟩

/-- **Existence of a $T$-discrete exponential attractor from an iterated ball cover**: on a complete
metric space `V`, if `S` is an asymptotically closed semigroup admitting a nonempty bounded
absorbing set `B₀` satisfying `HasIteratedBallCover S T B₀ k₀ a b q h`, then there exists a
`T`-discrete exponential attractor `M₀ = A ∪ E₀ = closure E₀ ⊆ B₀` with
`realUpperBoxDim M₀ ≤ Real.logb (1 / q) h`, exponential attraction at every rate
`ξ ∈ (0, -(Real.log q) / (T • 1))`, and global attractor `A = omegaLimit atTop S M₀` of upper
box-counting dimension at most `Real.logb (1 / q) h`. -/
theorem exists_isDiscreteExponentialAttractor_of_hasIteratedBallCover {𝒯 V : Type*}
    [Semiring 𝒯] [LinearOrder 𝒯] [IsOrderedCancelAddMonoid 𝒯] [CanonicallyOrderedAdd 𝒯]
    [Sub 𝒯] [OrderedSub 𝒯] [Archimedean 𝒯] [Module 𝒯 ℝ] [SMulPosMono 𝒯 ℝ]
    [SMulPosStrictMono 𝒯 ℝ] [MetricSpace V] [CompleteSpace V] {S : 𝒯 → V → V}
    (hS : IsTimeSemigroup S) (hcl : IsAsymptoticallyClosed S) {T : 𝒯} (hT : 0 < T)
    {B₀ : Set V} (hB₀_ne : B₀.Nonempty) (hB₀_bdd : IsBounded B₀)
    (hB₀_abs : IsAbsorbingSemigroup S B₀)
    {k₀ : ℕ} {a b q h : ℝ} (hcov : HasIteratedBallCover S T B₀ k₀ a b q h) :
    ∃ M₀ E₀ A : Set V,
      IsDiscreteExponentialAttractor S T M₀ ∧
      IsGlobalAttractorSemigroup S A ∧
      E₀.Countable ∧ E₀ ⊆ B₀ ∧ M₀ ⊆ B₀ ∧
      M₀ = A ∪ E₀ ∧ M₀ = closure E₀ ∧ A = omegaLimit atTop S (closure E₀) ∧
      Metric.realUpperBoxDim M₀ ≤ Real.logb (1 / q) h ∧
      Metric.realUpperBoxDim A ≤ Real.logb (1 / q) h ∧
      ∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log q) / (T • (1 : ℝ)) →
        ExponentiallyAttractsAt S ξ M₀ := by
  obtain ⟨B, hB_sub, hB_ne, hB_bdd, hB_inv, hB_abs, hB_cov⟩ :=
    exists_isPositivelyInvariant_of_hasIteratedBallCover hS hB₀_ne hB₀_bdd hB₀_abs hcov
  obtain ⟨E₀, hE₀_sub_B, hE₀_ne, hE₀_count, hE₀_tb, hE₀_inv, hE₀_dim, hE₀_dim_le,
    ⟨Q, hE₀_eq, hQ_prop⟩, _, hE₀_attr⟩ :=
    exists_countable_core_of_hasIteratedBallCover hS hT hB_ne hB_inv hB_abs hB_cov
  have hQ_sub : ∀ k ≥ k₀, (Q k : Set V) ⊆ S (k • T) '' B := fun k hk ↦ (hQ_prop k hk).1
  let M₀ : Set V := closure E₀
  have hM₀_comp : IsCompact M₀ :=
    (totallyBounded_closure.mpr hE₀_tb).isCompact_of_isComplete isClosed_closure.isComplete
  have hM₀_ne : M₀.Nonempty := hE₀_ne.closure
  have hq := hcov.q_mem_Ioo
  obtain ⟨hξ_pos, hξ_lt⟩ := rate_half_spec hT hq
  have hM₀_attr : ∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log q) / (T • (1 : ℝ)) →
      ExponentiallyAttractsAt S ξ M₀ := fun ξ hξ0 hξ1 ↦
    (hE₀_attr ξ hξ0 hξ1).mono_right subset_closure
  have hA : IsGlobalAttractorSemigroup S (omegaLimit atTop S M₀) :=
    isGlobalAttractorSemigroup_omegaLimit_of_isCompact_attractsBoundedSets hS hcl hM₀_ne hM₀_comp
      ((hM₀_attr _ hξ_pos hξ_lt).attractsBoundedSets hξ_pos.le)
  let A : Set V := omegaLimit atTop S M₀
  have hA_sub_M₀ : A ⊆ M₀ :=
    hA.subset_of_isCompact_attractsBoundedSets hM₀_comp
      ((hM₀_attr _ hξ_pos hξ_lt).attractsBoundedSets hξ_pos.le)
  have hA_sub_B : A ⊆ B := hA.subset_of_isAbsorbingSemigroup hB_abs
  obtain ⟨hA_dim, hA_dim_le⟩ := globalAttractor_upperBoxDim_le_of_cover hA hA_sub_B hB_cov
  have hM₀_eq_union : M₀ = A ∪ E₀ := by
    have hcl := closure_union_subset_of_finite_blocks hT hA hB_bdd hQ_sub
      (by rwa [← hE₀_eq])
    rwa [← hE₀_eq] at hcl
  have hM₀_sub_B : M₀ ⊆ B := by
    rw [hM₀_eq_union]; exact union_subset hA_sub_B hE₀_sub_B
  have hM₀_inv : S T '' M₀ ⊆ M₀ := by
    rw [hM₀_eq_union, image_union, hA.isInvariantSemigroup T]
    exact union_subset subset_union_left (hE₀_inv.trans subset_union_right)
  have hM₀_dim : Metric.HasFiniteUpperBoxDim M₀ ∧
      Metric.realUpperBoxDim M₀ ≤ Real.logb (1 / q) h := by
    have h := hasFiniteUpperBoxDim_union_and_realUpperBoxDim_le hA_dim hE₀_dim hA_dim_le hE₀_dim_le
    rwa [← hM₀_eq_union] at h
  exact ⟨M₀, E₀, A, ⟨hT, hM₀_ne, hM₀_comp, hM₀_inv, hM₀_dim.1, _, hξ_pos,
    hM₀_attr _ hξ_pos hξ_lt⟩, hA, hE₀_count, hE₀_sub_B.trans hB_sub, hM₀_sub_B.trans hB_sub,
    hM₀_eq_union, rfl, rfl, hM₀_dim.2, hA_dim_le, hM₀_attr⟩

/-- **Necessary and sufficient covering criterion for $T$-discrete exponential attractors**: for an
asymptotically closed semigroup `S` on a complete metric space `V` and `T > 0`, a `T`-discrete
exponential attractor exists iff there exists a nonempty bounded absorbing set `B ⊆ V` satisfying
`HasIteratedBallCover`. -/
theorem exists_isDiscreteExponentialAttractor_iff_covering {𝒯 V : Type*} [Semiring 𝒯]
    [LinearOrder 𝒯] [IsOrderedCancelAddMonoid 𝒯] [CanonicallyOrderedAdd 𝒯] [Sub 𝒯] [OrderedSub 𝒯]
    [Archimedean 𝒯] [Module 𝒯 ℝ] [SMulPosMono 𝒯 ℝ] [SMulPosStrictMono 𝒯 ℝ]
    [MetricSpace V] [CompleteSpace V] {S : 𝒯 → V → V} (hS : IsTimeSemigroup S)
    (hcl : IsAsymptoticallyClosed S) {T : 𝒯} (hT : 0 < T) :
    (∃ M₀ : Set V, IsDiscreteExponentialAttractor S T M₀) ↔
      ∃ B : Set V, B.Nonempty ∧ IsBounded B ∧ IsAbsorbingSemigroup S B ∧
        ∃ k₀ : ℕ, ∃ a b q h : ℝ, HasIteratedBallCover S T B k₀ a b q h := by
  constructor
  · rintro ⟨M₀, hM₀⟩
    exact hasIteratedBallCover_of_isDiscreteExponentialAttractor hM₀
  · rintro ⟨B, hB_ne, hB_bdd, hB_abs, k₀, a, b, q, h, hcov⟩
    rcases exists_isDiscreteExponentialAttractor_of_hasIteratedBallCover hS hcl hT
      hB_ne hB_bdd hB_abs hcov with ⟨M₀, _, _, hM₀, _⟩
    exact ⟨M₀, hM₀⟩

end DiscreteExponentialAttractorExistence

/-! ### Sequentially closed `S(T)` and pre-existing global attractor variants -/

section RemarkClosedAndCorollaryGlobalAttractor

/-- **Existence of a $T$-discrete exponential attractor for sequentially closed `S T`**: without
assuming `IsAsymptoticallyClosed S`, if `V` is complete, `B₀` is a nonempty bounded absorbing set
satisfying `HasIteratedBallCover S T B₀ k₀ a b q h`, and `S T` is sequentially closed on
`closure B₀`, then `M₀ = closure E₀ ⊆ closure B₀` is a `T`-discrete exponential attractor with
`realUpperBoxDim M₀ ≤ Real.logb (1 / q) h` and exponential attraction at all rates
`ξ ∈ (0, -(Real.log q) / (T • 1))`. -/
theorem exists_isDiscreteExponentialAttractor_of_isSeqClosedMapOn {𝒯 V : Type*}
    [Semiring 𝒯] [LinearOrder 𝒯] [IsOrderedCancelAddMonoid 𝒯] [CanonicallyOrderedAdd 𝒯]
    [Sub 𝒯] [OrderedSub 𝒯] [Archimedean 𝒯] [Module 𝒯 ℝ] [SMulPosMono 𝒯 ℝ]
    [SMulPosStrictMono 𝒯 ℝ] [MetricSpace V] [CompleteSpace V] {S : 𝒯 → V → V}
    (hS : IsTimeSemigroup S) {T : 𝒯} (hT : 0 < T) {B₀ : Set V} (hB₀_ne : B₀.Nonempty)
    (hB₀_bdd : IsBounded B₀) (hB₀_abs : IsAbsorbingSemigroup S B₀)
    (hclosed : IsSeqClosedMapOn (S T) (closure B₀))
    {k₀ : ℕ} {a b q h : ℝ} (hcov : HasIteratedBallCover S T B₀ k₀ a b q h) :
    ∃ M₀ E₀ : Set V,
      IsDiscreteExponentialAttractor S T M₀ ∧
      E₀.Countable ∧ E₀ ⊆ B₀ ∧ M₀ ⊆ closure B₀ ∧ M₀ = closure E₀ ∧
      Metric.realUpperBoxDim M₀ ≤ Real.logb (1 / q) h ∧
      ∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log q) / (T • (1 : ℝ)) →
        ExponentiallyAttractsAt S ξ M₀ := by
  obtain ⟨B, hB_sub, hB_ne, _, hB_inv, hB_abs, hB_cov⟩ :=
    exists_isPositivelyInvariant_of_hasIteratedBallCover hS hB₀_ne hB₀_bdd hB₀_abs hcov
  obtain ⟨E₀, hE₀_sub_B, hE₀_ne, hE₀_count, hE₀_tb, hE₀_inv, hE₀_dim, hE₀_dim_le, _, _,
    hE₀_attr⟩ :=
    exists_countable_core_of_hasIteratedBallCover hS hT hB_ne hB_inv hB_abs hB_cov
  let M₀ : Set V := closure E₀
  have hE₀_sub_B₀ : E₀ ⊆ B₀ := hE₀_sub_B.trans hB_sub
  have hM₀_sub_cl : M₀ ⊆ closure B₀ := closure_mono hE₀_sub_B₀
  have hM₀_comp : IsCompact M₀ :=
    (totallyBounded_closure.mpr hE₀_tb).isCompact_of_isComplete isClosed_closure.isComplete
  have hM₀_inv : S T '' M₀ ⊆ M₀ := by
    rintro _ ⟨x, hx, rfl⟩
    rcases mem_closure_iff_seq_limit.mp hx with ⟨x_seq, hx_mem, hx_lim⟩
    have hx_sub : ∀ k, S T (x_seq k) ∈ E₀ := fun k ↦ hE₀_inv ⟨x_seq k, hx_mem k, rfl⟩
    have hcomp : IsCompact (closure E₀) := hM₀_comp
    rcases hcomp.isSeqCompact (fun k ↦ subset_closure (hx_sub k)) with ⟨y, hyM₀, φ, hφ, hy_lim⟩
    have heq : S T x = y := hclosed (x_seq ∘ φ)
      (fun k ↦ (hE₀_sub_B₀.trans subset_closure) (hx_mem (φ k)))
      (hM₀_sub_cl hx) (hM₀_sub_cl hyM₀) (hx_lim.comp hφ.tendsto_atTop) hy_lim
    exact heq ▸ hyM₀
  have hM₀_dim : Metric.HasFiniteUpperBoxDim M₀ ∧
      Metric.realUpperBoxDim M₀ ≤ Real.logb (1 / q) h := by
    have hfin := hE₀_dim.closure
    refine ⟨hfin, ?_⟩
    rw [Metric.realUpperBoxDim_closure E₀]
    exact hE₀_dim_le
  have hq := hcov.q_mem_Ioo
  obtain ⟨hξ_pos, hξ_lt⟩ := rate_half_spec hT hq
  have hM₀_attr : ∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log q) / (T • (1 : ℝ)) →
      ExponentiallyAttractsAt S ξ M₀ := fun ξ hξ0 hξ1 ↦
    (hE₀_attr ξ hξ0 hξ1).mono_right subset_closure
  exact ⟨M₀, E₀, ⟨hT, hE₀_ne.closure, hM₀_comp, hM₀_inv, hM₀_dim.1, _, hξ_pos,
    hM₀_attr _ hξ_pos hξ_lt⟩, hE₀_count, hE₀_sub_B₀, hM₀_sub_cl, rfl, hM₀_dim.2, hM₀_attr⟩

/-- Continuous-map specialization of `exists_isDiscreteExponentialAttractor_of_isSeqClosedMapOn`:
if `ContinuousOn (S T) (closure B₀)` in a complete metric space and `B₀` is a nonempty bounded
absorbing set satisfying `HasIteratedBallCover`, then a `T`-discrete exponential attractor
exists. -/
theorem exists_isDiscreteExponentialAttractor_of_continuousOn {𝒯 V : Type*}
    [Semiring 𝒯] [LinearOrder 𝒯] [IsOrderedCancelAddMonoid 𝒯] [CanonicallyOrderedAdd 𝒯]
    [Sub 𝒯] [OrderedSub 𝒯] [Archimedean 𝒯] [Module 𝒯 ℝ] [SMulPosMono 𝒯 ℝ]
    [SMulPosStrictMono 𝒯 ℝ] [MetricSpace V] [CompleteSpace V] {S : 𝒯 → V → V}
    (hS : IsTimeSemigroup S) {T : 𝒯} (hT : 0 < T) {B₀ : Set V} (hB₀_ne : B₀.Nonempty)
    (hB₀_bdd : IsBounded B₀) (hB₀_abs : IsAbsorbingSemigroup S B₀)
    (hcont : ContinuousOn (S T) (closure B₀))
    {k₀ : ℕ} {a b q h : ℝ} (hcov : HasIteratedBallCover S T B₀ k₀ a b q h) :
    ∃ M₀ E₀ : Set V,
      IsDiscreteExponentialAttractor S T M₀ ∧
      E₀.Countable ∧ E₀ ⊆ B₀ ∧ M₀ ⊆ closure B₀ ∧ M₀ = closure E₀ ∧
      Metric.realUpperBoxDim M₀ ≤ Real.logb (1 / q) h ∧
      ∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log q) / (T • (1 : ℝ)) →
        ExponentiallyAttractsAt S ξ M₀ :=
  exists_isDiscreteExponentialAttractor_of_isSeqClosedMapOn hS hT hB₀_ne hB₀_bdd hB₀_abs
    (isSeqClosedMapOn_of_continuousOn hcont) hcov

/-- **Existence of a $T$-discrete exponential attractor given a global attractor**: without assuming
completeness of `V` or asymptotic closedness of `S`, if `S` already possesses a global attractor
`A` and a nonempty bounded absorbing set `B₀` satisfying `HasIteratedBallCover S T B₀ k₀ a b q h`,
then `M₀ = A ∪ E₀ = closure E₀ ⊆ B₀` is a `T`-discrete exponential attractor with
`realUpperBoxDim M₀ ≤ Real.logb (1 / q) h` and exponential attraction at all rates
`ξ ∈ (0, -(Real.log q) / (T • 1))`. -/
theorem exists_isDiscreteExponentialAttractor_of_isGlobalAttractorSemigroup {𝒯 V : Type*}
    [Semiring 𝒯] [LinearOrder 𝒯] [IsOrderedCancelAddMonoid 𝒯] [CanonicallyOrderedAdd 𝒯]
    [Sub 𝒯] [OrderedSub 𝒯] [Archimedean 𝒯] [Module 𝒯 ℝ] [SMulPosMono 𝒯 ℝ]
    [SMulPosStrictMono 𝒯 ℝ] [MetricSpace V] {S : 𝒯 → V → V} (hS : IsTimeSemigroup S)
    {A : Set V} (hA : IsGlobalAttractorSemigroup S A) {T : 𝒯} (hT : 0 < T)
    {B₀ : Set V} (hB₀_ne : B₀.Nonempty) (hB₀_bdd : IsBounded B₀)
    (hB₀_abs : IsAbsorbingSemigroup S B₀) {k₀ : ℕ} {a b q h : ℝ}
    (hcov : HasIteratedBallCover S T B₀ k₀ a b q h) :
    ∃ M₀ E₀ : Set V,
      IsDiscreteExponentialAttractor S T M₀ ∧
      E₀.Countable ∧ E₀ ⊆ B₀ ∧ M₀ ⊆ B₀ ∧
      M₀ = A ∪ E₀ ∧ M₀ = closure E₀ ∧
      Metric.realUpperBoxDim M₀ ≤ Real.logb (1 / q) h ∧
      Metric.realUpperBoxDim A ≤ Real.logb (1 / q) h ∧
      ∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log q) / (T • (1 : ℝ)) →
        ExponentiallyAttractsAt S ξ M₀ := by
  obtain ⟨B, hB_sub, hB_ne, hB_bdd, hB_inv, hB_abs, hB_cov⟩ :=
    exists_isPositivelyInvariant_of_hasIteratedBallCover hS hB₀_ne hB₀_bdd hB₀_abs hcov
  obtain ⟨E₀, hE₀_sub_B, hE₀_ne, hE₀_count, _, hE₀_inv, hE₀_dim, hE₀_dim_le,
    ⟨Q, hE₀_eq, hQ_prop⟩, _, hE₀_attr⟩ :=
    exists_countable_core_of_hasIteratedBallCover hS hT hB_ne hB_inv hB_abs hB_cov
  have hQ_sub : ∀ k ≥ k₀, (Q k : Set V) ⊆ S (k • T) '' B := fun k hk ↦ (hQ_prop k hk).1
  let M₀ : Set V := A ∪ E₀
  have hA_sub_B : A ⊆ B := hA.subset_of_isAbsorbingSemigroup hB_abs
  have hM₀_sub_B : M₀ ⊆ B := union_subset hA_sub_B hE₀_sub_B
  have hM₀_inv : S T '' M₀ ⊆ M₀ := by
    dsimp [M₀]; rw [image_union, hA.isInvariantSemigroup T]
    exact union_subset subset_union_left (hE₀_inv.trans subset_union_right)
  have hM₀_comp : IsCompact M₀ := by
    rw [isCompact_iff_isSeqCompact]
    intro x_seq hx_mem
    let S₁ : Set ℕ := {l | x_seq l ∈ A}
    by_cases hS₁_inf : S₁.Infinite
    · let φ := Nat.nth (· ∈ S₁)
      have hφ_strict : StrictMono φ := Nat.nth_strictMono hS₁_inf
      have hφ_mem : ∀ j, x_seq (φ j) ∈ A := fun j ↦ Nat.nth_mem_of_infinite hS₁_inf j
      rcases hA.isCompact.isSeqCompact hφ_mem with ⟨y, hyA, ψ, hψ_strict, hy_lim⟩
      exact ⟨y, Or.inl hyA, φ ∘ ψ, hφ_strict.comp hψ_strict, hy_lim⟩
    · have hS₁_fin : S₁.Finite := Set.not_infinite.mp hS₁_inf
      obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℕ, ∀ l ≥ L₀, x_seq l ∈ E₀ := by
        rcases hS₁_fin.bddAbove with ⟨m, hm⟩
        refine ⟨m + 1, fun l hl ↦ ?_⟩
        have hnot : x_seq l ∉ A := fun hmem ↦ by
          have := hm hmem
          omega
        exact (hx_mem l).resolve_left hnot
      have hex_k : ∀ j : ℕ, ∃ k, k ≥ k₀ ∧ x_seq (j + L₀) ∈ (Q k : Set V) := fun j ↦ by
        have hj := hL₀ (j + L₀) (Nat.le_add_left L₀ j)
        rw [hE₀_eq] at hj
        rcases mem_iUnion₂.mp hj with ⟨k, hk, hxk⟩
        exact ⟨k, hk, hxk⟩
      choose k_seq hk_ge hk_mem using hex_k
      by_cases hbdd_k : ∃ N : ℕ, ∀ j : ℕ, k_seq j ≤ N
      · rcases hbdd_k with ⟨N, hN⟩
        let F : Set V := ⋃ k ∈ Icc k₀ N, (Q k : Set V)
        have hF_comp : IsCompact F :=
          (Set.finite_Icc k₀ N).isCompact_biUnion fun k _ ↦ (Q k).finite_toSet.isCompact
        have hx_in_F : ∀ j, x_seq (j + L₀) ∈ F := fun j ↦
          mem_iUnion₂.mpr ⟨k_seq j, ⟨hk_ge j, hN j⟩, hk_mem j⟩
        rcases hF_comp.isSeqCompact hx_in_F with ⟨y, hyF, φ, hφ_strict, hy_lim⟩
        rcases mem_iUnion₂.mp hyF with ⟨k, hk_Icc, hyQ⟩
        have hyE₀ : y ∈ E₀ := by rw [hE₀_eq]; exact mem_iUnion₂.mpr ⟨k, hk_Icc.1, hyQ⟩
        exact ⟨y, Or.inr hyE₀, fun j ↦ φ j + L₀,
          strictMono_nat_of_lt_succ fun j ↦
            Nat.add_lt_add_right (hφ_strict (Nat.lt_succ_self j)) L₀,
          hy_lim⟩
      · push Not at hbdd_k
        have hsub_seq : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, j ≤ k_seq (φ j) := by
          have hstep : ∀ (n m : ℕ), ∃ j > m, k_seq j ≥ n := fun n m ↦ by
            by_contra hnone
            push Not at hnone
            let M : ℕ := max n ((Finset.range (m + 1)).sup k_seq)
            rcases hbdd_k M with ⟨j, hj⟩
            have hj_gt : m < j := by
              by_contra hle
              have hmem : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
              have hsup : k_seq j ≤ (Finset.range (m + 1)).sup k_seq := Finset.le_sup hmem
              omega
            have hk_lt : k_seq j < n := hnone j hj_gt
            omega
          let φ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0 0)) fun j prev ↦
            Classical.choose (hstep (j + 1) prev)
          have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦
            (Classical.choose_spec (hstep (j + 1) (φ j))).1
          have hφ_ge : ∀ j, j ≤ k_seq (φ j) := fun j ↦ by
            cases j with
            | zero => exact Nat.zero_le _
            | succ j => exact (Classical.choose_spec (hstep (j + 1) (φ j))).2
          exact ⟨φ, hφ_strict, hφ_ge⟩
        rcases hsub_seq with ⟨φ, hφ_strict, hφ_ge⟩
        have hpair := (attractsBoundedSets_iff_hausdorffSemidist hA.nonempty
          hA.isCompact.isBounded).mp hA.attractsBoundedSets B hB_bdd
        have hτ_top : Tendsto (fun j ↦ (k_seq (φ j)) • T) atTop atTop :=
          tendsto_atTop_atTop.mpr fun b ↦ by
            rcases Archimedean.arch b hT with ⟨n, hn⟩
            refine ⟨n, fun j hj ↦ hn.trans (nsmul_le_nsmul_left hT.le (hj.trans (hφ_ge j)))⟩
        have hbdd_ev : ∀ᶠ j in atTop, IsBounded (S ((k_seq (φ j)) • T) '' B) :=
          hτ_top.eventually hpair.1
        choose p hpA hp_dist using fun j ↦
          hA.isCompact.exists_infDist_eq_dist hA.nonempty (x_seq (φ j + L₀))
        rcases hA.isCompact.isSeqCompact hpA with ⟨y, hyA, ψ, hψ_strict, hp_lim⟩
        refine ⟨y, Or.inl hyA, fun m ↦ φ (ψ m) + L₀,
          strictMono_nat_of_lt_succ fun m ↦
            Nat.add_lt_add_right (hφ_strict (hψ_strict (Nat.lt_succ_self m))) L₀,
          Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
        have hd0 : Tendsto (fun m ↦ dist (x_seq (φ (ψ m) + L₀)) (p (ψ m))) atTop (𝓝 0) := by
          refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
            ((hpair.2.comp hτ_top).comp hψ_strict.tendsto_atTop)
          filter_upwards [hψ_strict.tendsto_atTop.eventually hbdd_ev] with m hbm
          rw [← hp_dist (ψ m)]
          exact Metric.infDist_le_hausdorffSemidist hbm
            (hQ_sub (k_seq (φ (ψ m))) (hk_ge (φ (ψ m))) (hk_mem (φ (ψ m))))
        filter_upwards [(Metric.tendsto_nhds.mp hd0) (ε / 2) (half_pos hε),
          (Metric.tendsto_nhds.mp hp_lim) (ε / 2) (half_pos hε)] with m hm₁ hm₂
        rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hm₁
        exact ((dist_triangle (x_seq (φ (ψ m) + L₀)) (p (ψ m)) y).trans_lt
          (add_lt_add hm₁ hm₂)).trans_eq (add_halves ε)
  have hA_sub_B : A ⊆ B := hA.subset_of_isAbsorbingSemigroup hB_abs
  obtain ⟨hA_dim, hA_dim_le⟩ := globalAttractor_upperBoxDim_le_of_cover hA hA_sub_B hB_cov
  have hq := hcov.q_mem_Ioo
  obtain ⟨hξ_pos, hξ_lt⟩ := rate_half_spec hT hq
  have hM₀_attr : ∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log q) / (T • (1 : ℝ)) →
      ExponentiallyAttractsAt S ξ M₀ := fun ξ hξ0 hξ1 ↦
    (hE₀_attr ξ hξ0 hξ1).mono_right subset_union_right
  have hA_sub_cl : A ⊆ closure E₀ :=
    hA.subset_of_isClosed_attractsBoundedSets isClosed_closure
      ((hE₀_attr _ hξ_pos hξ_lt).mono_right subset_closure |>.attractsBoundedSets hξ_pos.le)
  have hM₀_eq_cl : M₀ = closure E₀ :=
    Subset.antisymm (union_subset hA_sub_cl subset_closure)
      (hM₀_comp.isClosed.closure_subset_iff.mpr subset_union_right)
  have hM₀_dim : Metric.HasFiniteUpperBoxDim M₀ ∧
      Metric.realUpperBoxDim M₀ ≤ Real.logb (1 / q) h :=
    hasFiniteUpperBoxDim_union_and_realUpperBoxDim_le hA_dim hE₀_dim hA_dim_le hE₀_dim_le
  exact ⟨M₀, E₀, ⟨hT, hE₀_ne.mono subset_union_right, hM₀_comp, hM₀_inv, hM₀_dim.1, _, hξ_pos,
    hM₀_attr _ hξ_pos hξ_lt⟩, hE₀_count, hE₀_sub_B.trans hB_sub, hM₀_sub_B.trans hB_sub, rfl,
    hM₀_eq_cl, hM₀_dim.2, hA_dim_le, hM₀_attr⟩

end RemarkClosedAndCorollaryGlobalAttractor

end Papers.arxiv_2506_10388
