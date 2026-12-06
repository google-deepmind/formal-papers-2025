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

public import Papers.arxiv_2506_10388.QuasiStability

/-!
# Existence Results for Classical and Non-Autonomous Exponential Attractors

This module formalizes Section 9 (`\label{sec:EA}`, lines 1532–1787) and the Section 10
exponential-global-attractor observation (`\label{sec:FC}`, line 1808) of R. Czaja and S. Sonner,
*A panoramic view of exponential attractors* (arXiv:2506.10388), over continuous time `ℝ≥0`:
1. **Classical exponential attractors from covering and local time-Hölder continuity**:
   Uniform-in-`(T₂, ζ, ν)` master theorem, single-parameter specialization, and `ℝ`-indexed bridge.
2. **Classical exponential attractors for quasi-stable semigroups**:
   Uniform-in-`(T₂, ζ, ν)` and single-parameter existence theorems via `IsQuasiStableOn`.
3. **Non-autonomous exponential attractors**: `IsNonAutonomousExponentialAttractor`, constant-family
   equivalence, $T$-discrete bridge, and existence from spatial Lipschitz continuity.
4. **Exponentially attracting global attractors and `[Nontrivial]` witnesses**: upgrade of global
   attractors of finite upper box-counting dimension (in particular under `IsQuasiStableOn`), plus
   `[Nontrivial]` positive and infinite-dimensional `ℓ^∞(ℕ, ℝ)` negative witnesses.

## Main declarations (in `Papers.arxiv_2506_10388`)

* `exists_isExponentialAttractorSemigroup_uniform_of_hasIteratedBallCover`,
  `exists_isExponentialAttractorSemigroup_of_hasIteratedBallCover`,
  `exists_isExponentialAttractor_of_hasIteratedBallCover`
* `exists_isExponentialAttractorSemigroup_uniform_of_isQuasiStableOn`,
  `exists_isExponentialAttractorSemigroup_of_isQuasiStableOn`
* `IsNonAutonomousExponentialAttractor`, `isNonAutonomousExponentialAttractor_const_iff`,
  `exists_isNonAutonomousExponentialAttractor_of_hasIteratedBallCover`
* `IsGlobalAttractorSemigroup.isExponentialAttractorSemigroup_iff`,
  `IsGlobalAttractorSemigroup.hasFiniteUpperBoxDim_of_isQuasiStableOn`,
  `IsGlobalAttractorSemigroup.isExponentialAttractorSemigroup_of_isQuasiStableOn`

## Source correspondence

Corresponds to `Czaja-Sonner.tex`:
* Section 9, Theorem 9.1 (`\label{thm:SEM3}`,
  lines 1537–1719): `exists_isExponentialAttractorSemigroup_uniform_of_hasIteratedBallCover`,
  `exists_isExponentialAttractorSemigroup_of_hasIteratedBallCover`,
  `exists_isExponentialAttractor_of_hasIteratedBallCover`.
* Section 9, Theorem 9.2 (`\label{e:LIPTSEMK}`, lines 1723–1758; note
  `\label{e:LIPTSEMK}` is `IsQuasiStableOn.exists_dist_nsmul_le` in `QuasiStability.lean`):
  `exists_isExponentialAttractorSemigroup_uniform_of_isQuasiStableOn`,
  `exists_isExponentialAttractorSemigroup_of_isQuasiStableOn`.
* Section 9, Definition 9.3 (lines 1761–1767) and Proposition 9.4 (lines 1771–1786):
  `IsNonAutonomousExponentialAttractor`, `isNonAutonomousExponentialAttractor_const_iff`,
  `IsNonAutonomousExponentialAttractor.isDiscreteExponentialAttractor_of_periodic`,
  `exists_isNonAutonomousExponentialAttractor_of_hasIteratedBallCover`.
* Section 10 (`\label{sec:FC}`, line 1808):
  `IsGlobalAttractorSemigroup.isExponentialAttractorSemigroup_iff`,
  `IsGlobalAttractorSemigroup.isExponentialAttractorSemigroup_of_hasFiniteUpperBoxDim`,
  `IsGlobalAttractorSemigroup.hasFiniteUpperBoxDim_of_isQuasiStableOn`,
  `IsGlobalAttractorSemigroup.isExponentialAttractorSemigroup_of_isQuasiStableOn`.

## Formalization Notes

None.
-/

@[expose] public section
open Set Filter Topology Bornology
open scoped NNReal ENNReal
namespace Papers.arxiv_2506_10388

open Metric Dynamics.Semigroup

section ExponentialAttractorProjections
variable {𝒯 V : Type*} [Preorder 𝒯] [SMul 𝒯 ℝ] [PseudoMetricSpace V] {S : 𝒯 → V → V} {M : Set V}
lemma IsExponentialAttractorSemigroup.nonempty (h : IsExponentialAttractorSemigroup S M) :
    M.Nonempty := (isExponentialAttractorSemigroup_iff.mp h).1
lemma IsExponentialAttractorSemigroup.isCompact (h : IsExponentialAttractorSemigroup S M) :
    IsCompact M := (isExponentialAttractorSemigroup_iff.mp h).2.1
lemma IsExponentialAttractorSemigroup.isPositivelyInvariant
    (h : IsExponentialAttractorSemigroup S M) : IsPositivelyInvariant S M :=
  (isExponentialAttractorSemigroup_iff.mp h).2.2.1
lemma IsExponentialAttractorSemigroup.hasFiniteUpperBoxDim
    (h : IsExponentialAttractorSemigroup S M) : Metric.HasFiniteUpperBoxDim M :=
  (isExponentialAttractorSemigroup_iff.mp h).2.2.2.1
lemma IsExponentialAttractorSemigroup.exists_rate (h : IsExponentialAttractorSemigroup S M) :
    ∃ ξ > 0, ExponentiallyAttractsAt S ξ M := (isExponentialAttractorSemigroup_iff.mp h).2.2.2.2
end ExponentialAttractorProjections
section SharedHelpers
private noncomputable def periodRem (T t : ℝ≥0) : ℝ≥0 := t - ⌊(t : ℝ) / (T : ℝ)⌋₊ • T
private lemma coe_nsmul_nnreal (k : ℕ) (x : ℝ≥0) : ((k • x : ℝ≥0) : ℝ) = (k : ℝ) * (x : ℝ) := by
  rw [NNReal.coe_nsmul, nsmul_eq_mul]
private lemma nsmul_floor_add_periodRem {T : ℝ≥0} (hT : 0 < T) (t : ℝ≥0) :
    ⌊(t : ℝ) / (T : ℝ)⌋₊ • T + periodRem T t = t ∧ periodRem T t < T := by
  have hT_real : 0 < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hle : ⌊(t : ℝ) / (T : ℝ)⌋₊ • T ≤ t := by
    rw [← NNReal.coe_le_coe, coe_nsmul_nnreal]
    exact (le_div_iff₀ hT_real).mp (Nat.floor_le (div_nonneg t.coe_nonneg hT_real.le))
  refine ⟨add_tsub_cancel_of_le hle, lt_of_add_lt_add_left (a := ⌊(t : ℝ) / (T : ℝ)⌋₊ • T) ?_⟩
  change ⌊(t : ℝ) / (T : ℝ)⌋₊ • T + (t - ⌊(t : ℝ) / (T : ℝ)⌋₊ • T) < ⌊(t : ℝ) / (T : ℝ)⌋₊ • T + T
  rw [add_tsub_cancel_of_le hle, ← NNReal.coe_lt_coe, NNReal.coe_add, coe_nsmul_nnreal]
  simpa [add_mul, one_mul] using (div_lt_iff₀ hT_real).mp (Nat.lt_floor_add_one ((t : ℝ) / (T : ℝ)))
private lemma periodRem_eq_of_eq_nsmul_add {T t r : ℝ≥0} (hT : 0 < T) (m : ℕ)
    (ht : t = m • T + r) (hr : r < T) : ⌊(t : ℝ) / (T : ℝ)⌋₊ = m ∧ periodRem T t = r := by
  have hT_real : 0 < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hdiv : (t : ℝ) / (T : ℝ) = (m : ℝ) + (r : ℝ) / (T : ℝ) := by
    rw [ht, NNReal.coe_add, coe_nsmul_nnreal, add_div, mul_div_cancel_right₀ _ hT_real.ne']
  have hfl : ⌊(t : ℝ) / (T : ℝ)⌋₊ = m := by
    rw [Nat.floor_eq_iff (div_nonneg t.coe_nonneg hT_real.le), hdiv]
    exact ⟨le_add_of_nonneg_right (div_nonneg r.coe_nonneg hT_real.le),
      by linarith [(div_lt_one hT_real).mpr (NNReal.coe_lt_coe.mpr hr)]⟩
  exact ⟨hfl, by dsimp [periodRem]; rw [hfl, ht, add_tsub_cancel_left]⟩
private lemma periodRem_zero {T : ℝ≥0} (hT : 0 < T) : periodRem T 0 = 0 :=
  (periodRem_eq_of_eq_nsmul_add hT 0 (by simp) hT).2
private lemma periodRem_add_period {T : ℝ≥0} (hT : 0 < T) (t : ℝ≥0) :
    periodRem T (t + T) = periodRem T t := by
  obtain ⟨heq, hlt⟩ := nsmul_floor_add_periodRem hT t
  refine (periodRem_eq_of_eq_nsmul_add hT (⌊(t : ℝ) / (T : ℝ)⌋₊ + 1) ?_ hlt).2
  conv_lhs => rw [← heq]
  rw [add_nsmul, one_nsmul]; abel
private lemma periodRem_add_eq {T : ℝ≥0} (hT : 0 < T) (t s : ℝ≥0) :
    periodRem T (t + s) = periodRem T (t + periodRem T s) ∧
      ⌊((t + periodRem T s : ℝ≥0) : ℝ) / (T : ℝ)⌋₊ • T + periodRem T (t + s) =
        t + periodRem T s := by
  obtain ⟨hs_eq, _⟩ := nsmul_floor_add_periodRem hT s
  obtain ⟨htr_eq, htr_lt⟩ := nsmul_floor_add_periodRem hT (t + periodRem T s)
  have hts : t + s = (⌊(s : ℝ) / (T : ℝ)⌋₊ + ⌊((t + periodRem T s : ℝ≥0) : ℝ) / (T : ℝ)⌋₊) • T +
      periodRem T (t + periodRem T s) := by
    calc t + s = t + (⌊(s : ℝ) / (T : ℝ)⌋₊ • T + periodRem T s) := by rw [hs_eq]
      _ = ⌊(s : ℝ) / (T : ℝ)⌋₊ • T + (t + periodRem T s) := by abel
      _ = ⌊(s : ℝ) / (T : ℝ)⌋₊ • T + (⌊((t + periodRem T s : ℝ≥0) : ℝ) / (T : ℝ)⌋₊ • T +
            periodRem T (t + periodRem T s)) := by congr 1; exact htr_eq.symm
      _ = _ := by rw [add_nsmul]; abel
  have hrem := (periodRem_eq_of_eq_nsmul_add hT _ hts htr_lt).2
  exact ⟨hrem, hrem ▸ htr_eq⟩

private lemma exponentiallyAttractsAt_image_of_lipschitzOn {V : Type*} [PseudoMetricSpace V]
    {S : ℝ≥0 → V → V} (hS : IsTimeSemigroup S) {B₀ E₀ : Set V}
    (hB₀_abs : IsAbsorbingSemigroup S B₀) (hE₀_ne : E₀.Nonempty) (hE₀_sub : E₀ ⊆ B₀)
    {r : ℝ≥0} {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x ∈ B₀, ∀ y ∈ B₀, dist (S r x) (S r y) ≤ L * dist x y)
    {ξ : ℝ} (hattr : ExponentiallyAttractsAt S ξ E₀) : ExponentiallyAttractsAt S ξ (S r '' E₀) := by
  rw [exponentiallyAttractsAt_iff] at hattr ⊢; intro G hG
  rcases isAbsorbingSemigroup_iff.mp hB₀_abs G hG with ⟨t_G, ht_G⟩
  let C : ℝ≥0∞ := ENNReal.ofReal (Real.exp (ξ * (r : ℝ))) * ENNReal.ofReal L
  have hshift : Tendsto (fun t : ℝ≥0 ↦ t - r) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + r, fun _ ht ↦ le_tsub_of_add_le_right ht⟩
  have hlim : Tendsto (fun t : ℝ≥0 ↦ C * (ENNReal.ofReal (Real.exp (ξ * ((t - r) • (1 : ℝ)))) *
      Metric.hausdorffESemidist (S (t - r) '' G) E₀)) atTop (𝓝 0) := by
    simpa [mul_zero] using ENNReal.Tendsto.const_mul ((hattr G hG).comp hshift)
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop (r + t_G)] with t ht
  have ht_eq : r + (t - r) = t := add_tsub_cancel_of_le (le_self_add.trans ht)
  have hSG_sub : S (t - r) '' G ⊆ B₀ := ht_G (le_tsub_of_add_le_left ht)
  have himg : S t '' G = S r '' (S (t - r) '' G) := by
    conv_lhs => rw [← ht_eq]
    exact hS.image_add r (t - r) G
  have hexp : ENNReal.ofReal (Real.exp (ξ * (t • (1 : ℝ)))) =
      ENNReal.ofReal (Real.exp (ξ * (r : ℝ))) *
        ENNReal.ofReal (Real.exp (ξ * ((t - r) • (1 : ℝ)))) := by
    simp only [NNReal.smul_def, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_add]
    congr 3; exact_mod_cast ht_eq.symm
  have hhaus : Metric.hausdorffESemidist (S r '' (S (t - r) '' G)) (S r '' E₀) ≤
      ENNReal.ofReal L * Metric.hausdorffESemidist (S (t - r) '' G) E₀ := by
    simpa [ENNReal.rpow_one] using Metric.hausdorffESemidist_image_le_of_dist_le_mul_rpow
      hE₀_ne hL zero_lt_one fun x hx y hy ↦ by
        simpa [Real.rpow_one] using hlip x (hSG_sub hx) y (hE₀_sub hy)
  rw [himg, hexp]; exact (mul_le_mul_of_nonneg_left hhaus zero_le).trans_eq (by dsimp [C]; ring)

private lemma closure_iUnion_eq_union_of_isClosed_subset {V : Type*} [MetricSpace V]
    {S : ℝ≥0 → V → V} {T : ℝ≥0} (hT : 0 < T) {A B : Set V} (hA : IsGlobalAttractorSemigroup S A)
    (hB_bdd : IsBounded B) {k₀ : ℕ} {F : ℕ → Set V} (hF_closed : ∀ k ≥ k₀, IsClosed (F k))
    (hF_sub : ∀ k ≥ k₀, F k ⊆ S (k • T) '' B) (hA_sub : A ⊆ closure (⋃ k ≥ k₀, F k)) :
    closure (⋃ k ≥ k₀, F k) = A ∪ ⋃ k ≥ k₀, F k := by
  refine Subset.antisymm ?_ (union_subset hA_sub subset_closure)
  intro x hx; rcases mem_closure_iff_seq_limit.mp hx with ⟨x_seq, hx_mem, hx_lim⟩
  choose k_seq hk_ge hk_mem using fun l ↦ show ∃ k ≥ k₀, x_seq l ∈ F k from
    let ⟨k, hk, hxk⟩ := mem_iUnion₂.mp (hx_mem l); ⟨k, hk, hxk⟩
  by_cases hbdd_k : ∃ K : ℕ, ∀ l : ℕ, k_seq l ≤ K
  · rcases hbdd_k with ⟨K, hK⟩; rcases mem_iUnion₂.mp (((Set.finite_Icc k₀ K).isClosed_biUnion
      fun k hk ↦ hF_closed k hk.1).mem_of_tendsto hx_lim (Eventually.of_forall fun l ↦
        mem_iUnion₂.mpr ⟨k_seq l, ⟨hk_ge l, hK l⟩, hk_mem l⟩)) with ⟨k, hk_Icc, hxk⟩
    exact Or.inr (mem_iUnion₂.mpr ⟨k, hk_Icc.1, hxk⟩)
  · push Not at hbdd_k
    refine Or.inl ((Metric.mem_iff_infEDist_zero_of_closed hA.isCompact.isClosed).mpr
      (le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le)); rw [zero_add]
    have hε2 : (0 : ℝ≥0∞) < ((ε / 2 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_pos.mpr (half_pos hε)
    rcases eventually_atTop.mp ((EMetric.tendsto_nhds.mp hx_lim) _ hε2) with ⟨L₁, hL₁⟩
    rcases eventually_atTop.mp ((ENNReal.tendsto_nhds_zero.mp
      (attractsBoundedSets_iff.mp hA.attractsBoundedSets B hB_bdd)) _ hε2) with ⟨t₀, ht₀⟩
    rcases Archimedean.arch t₀ hT with ⟨N, hN⟩
    rcases hbdd_k (max N ((Finset.range (L₁ + 1)).sup k_seq)) with ⟨l, hl⟩
    have hl_ge : L₁ ≤ l := not_lt.mp fun hlt ↦ not_le_of_gt
      (lt_of_le_of_lt (le_max_right _ _) hl) (Finset.le_sup (Finset.mem_range.mpr (by omega)))
    have ht_le : t₀ ≤ (k_seq l) • T :=
      hN.trans (nsmul_le_nsmul_left hT.le (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hl)))
    calc Metric.infEDist x A
      _ ≤ edist x (x_seq l) + Metric.infEDist (x_seq l) A := Metric.infEDist_le_edist_add_infEDist
      _ ≤ ((ε / 2 : ℝ≥0) : ℝ≥0∞) + ((ε / 2 : ℝ≥0) : ℝ≥0∞) := add_le_add
          (by rw [edist_comm]; exact (hL₁ l hl_ge).le)
          ((Metric.infEDist_le_hausdorffESemidist (hF_sub _ (hk_ge l) (hk_mem l))).trans
            (ht₀ _ ht_le))
      _ = (ε : ℝ≥0∞) := by rw [← ENNReal.coe_add, add_halves]

private lemma rate_half_nnreal_pos {T : ℝ≥0} (hT : 0 < T) {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    0 < (-(Real.log q) / (T : ℝ)) / 2 ∧ (-(Real.log q) / (T : ℝ)) / 2 < -(Real.log q) / T := by
  have hp := div_pos (neg_pos.mpr (Real.log_neg hq.1 hq.2)) (NNReal.coe_pos.mpr hT)
  exact ⟨half_pos hp, half_lt_self hp⟩
private lemma iter_image_subset_of_image_subset {V : Type*} {S : ℝ≥0 → V → V}
    (hS : IsTimeSemigroup S) {T : ℝ≥0} {E₀ : Set V} (hE₀_inv : S T '' E₀ ⊆ E₀) :
    ∀ l : ℕ, S (l • T) '' E₀ ⊆ E₀
  | 0 => by rw [zero_smul, hS.image_zero]
  | l + 1 => by
      rw [add_nsmul, one_nsmul, hS.image_add]
      exact (image_mono hE₀_inv).trans (iter_image_subset_of_image_subset hS hE₀_inv l)
private lemma extract_core_and_globalAttractor {V : Type*} [MetricSpace V] [CompleteSpace V]
    [Nonempty V] {S : ℝ≥0 → V → V} (hS : IsTimeSemigroup S) (hcl : IsAsymptoticallyClosed S)
    {T : ℝ≥0} (hT : 0 < T) {B₀ : Set V} (hB₀_bdd : IsBounded B₀)
    (hB₀_abs : IsAbsorbingSemigroup S B₀)
    {k₀ : ℕ} {a b q h : ℝ} (hcov : HasIteratedBallCover S T B₀ k₀ a b q h) :
    ∃ (B E₀ : Set V) (Q : ℕ → Finset V),
      B ⊆ B₀ ∧ IsBounded B ∧ IsPositivelyInvariant S B ∧
      HasIteratedBallCover S T B k₀ (2 * a) b q h ∧ E₀ ⊆ B ∧ E₀.Nonempty ∧ E₀.Countable ∧
      S T '' E₀ ⊆ E₀ ∧ Metric.HasFiniteUpperBoxDim E₀ ∧
      Metric.realUpperBoxDim E₀ ≤ Real.logb (1 / q) h ∧ E₀ = (⋃ k ≥ k₀, (Q k : Set V)) ∧
      (∀ k ≥ k₀, (Q k : Set V) ⊆ S (k • T) '' B ∧
        ((Q k).card : ℝ) ≤ b * ((k : ℝ) - (k₀ : ℝ) + 1) * h ^ k) ∧
      (∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log q) / (T : ℝ) → ExponentiallyAttractsAt S ξ E₀) ∧
      IsDiscreteExponentialAttractor S T (closure E₀) ∧
      IsGlobalAttractorSemigroup S (omegaLimit atTop S (closure E₀)) ∧
      omegaLimit atTop S (closure E₀) ⊆ closure E₀ ∧ omegaLimit atTop S (closure E₀) ⊆ B ∧
      Metric.realUpperBoxDim (omegaLimit atTop S (closure E₀)) ≤ Real.logb (1 / q) h := by
  obtain ⟨B, hB_sub, hB_ne, hB_bdd, hB_inv, hB_abs, hB_cov⟩ :=
    exists_isPositivelyInvariant_of_hasIteratedBallCover hS hB₀_abs.nonempty_of_nonempty
      hB₀_bdd hB₀_abs hcov
  obtain ⟨E₀, hE₀_sub_B, hE₀_ne, hE₀_count, hE₀_tb, hE₀_inv, hE₀_dim, hE₀_dim_le,
    ⟨Q, hE₀_eq, hQ_prop⟩, _, hE₀_attr⟩ :=
    exists_countable_core_of_hasIteratedBallCover hS hT hB_ne hB_inv hB_abs hB_cov
  have hE₀_attr' : ∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log q) / (T : ℝ) → ExponentiallyAttractsAt S ξ E₀ :=
    fun ξ hξ0 hξ1 ↦ hE₀_attr ξ hξ0 (by simpa [NNReal.smul_def] using hξ1)
  have hM₀_comp : IsCompact (closure E₀) :=
    (totallyBounded_closure.mpr hE₀_tb).isCompact_of_isComplete isClosed_closure.isComplete
  obtain ⟨hξ_pos, hξ_lt⟩ := rate_half_nnreal_pos hT hcov.q_mem_Ioo
  have hM₀_attr₀ := (hE₀_attr' _ hξ_pos hξ_lt).mono_right subset_closure
  have hA := isGlobalAttractorSemigroup_omegaLimit_of_isCompact_attractsBoundedSets hS hcl
    hE₀_ne.closure hM₀_comp (hM₀_attr₀.attractsBoundedSets hξ_pos.le)
  have hA_sub_M₀ := hA.subset_of_isCompact_attractsBoundedSets hM₀_comp
    (hM₀_attr₀.attractsBoundedSets hξ_pos.le)
  have hM₀_eq_union : closure E₀ = omegaLimit atTop S (closure E₀) ∪ E₀ := by
    have hcl_eq := closure_iUnion_eq_union_of_isClosed_subset hT hA hB_bdd
      (fun k _ ↦ (Q k).finite_toSet.isClosed) (fun k hk ↦ (hQ_prop k hk).1) (by rwa [← hE₀_eq])
    rwa [← hE₀_eq] at hcl_eq
  have hM₀_inv : S T '' closure E₀ ⊆ closure E₀ := by
    rw [hM₀_eq_union, image_union, hA.isInvariantSemigroup T]
    exact union_subset subset_union_left (hE₀_inv.trans subset_union_right)
  exact ⟨B, E₀, Q, hB_sub, hB_bdd, hB_inv, hB_cov, hE₀_sub_B, hE₀_ne, hE₀_count, hE₀_inv,
    hE₀_dim, hE₀_dim_le, hE₀_eq, hQ_prop, hE₀_attr', isDiscreteExponentialAttractor_iff.mpr
      ⟨hT, hE₀_ne.closure, hM₀_comp, hM₀_inv, hE₀_dim.closure, _, hξ_pos, hM₀_attr₀⟩,
    hA, hA_sub_M₀, hA.subset_of_isAbsorbingSemigroup hB_abs,
    (Metric.realUpperBoxDim_mono_of_hasFiniteUpperBoxDim hA_sub_M₀ hE₀_dim.closure).trans
      ((Metric.realUpperBoxDim_closure E₀).trans_le hE₀_dim_le)⟩

end SharedHelpers
section ClassicalExponentialAttractor
private lemma dist_le_of_T₁_le_and_sub_le {V : Type*} [PseudoMetricSpace V]
    {S : ℝ≥0 → V → V} (hS : IsTimeSemigroup S) {B B₀ : Set V} (hB_sub : B ⊆ B₀)
    (hB_inv : IsPositivelyInvariant S B) {T₁ T₂ : ℝ≥0} {ζ ν : ℝ}
    (hhold : ∀ t₁ ∈ Set.Icc T₁ T₂, ∀ t₂ ∈ Set.Icc T₁ T₂, ∀ x ∈ B₀,
      dist (S t₁ x) (S t₂ x) ≤ ζ * |(t₁ : ℝ) - (t₂ : ℝ)| ^ ν)
    {s p : ℝ≥0} (hT₁_s : T₁ ≤ s) (hsp : s ≤ p) (hsub : (p : ℝ) - (s : ℝ) ≤ (T₂ : ℝ) - (T₁ : ℝ))
    {x : V} (hx : x ∈ B) : dist (S p x) (S s x) ≤ ζ * ((p : ℝ) - (s : ℝ)) ^ ν := by
  let u : ℝ≥0 := s - T₁
  have hu₁ : u ≤ p := tsub_le_self.trans hsp; have hu₂ : u ≤ s := tsub_le_self
  have hp_u : p - u ∈ Set.Icc T₁ T₂ := ⟨le_tsub_of_add_le_right
    ((add_tsub_cancel_of_le hT₁_s).trans_le hsp), tsub_le_iff_right.mpr
      (by rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_sub hT₁_s]; linarith)⟩
  have hs_u : s - u ∈ Set.Icc T₁ T₂ := ⟨le_tsub_of_add_le_right (add_tsub_cancel_of_le hT₁_s).le,
    (tsub_le_tsub_right hsp u).trans hp_u.2⟩
  have heq₁ : S p x = S (p - u) (S u x) := by rw [← hS.map_add, tsub_add_cancel_of_le hu₁]
  have heq₂ : S s x = S (s - u) (S u x) := by rw [← hS.map_add, tsub_add_cancel_of_le hu₂]
  have hd := hhold (p - u) hp_u (s - u) hs_u (S u x) (hB_sub (hB_inv.mem_of_mem u hx))
  rw [NNReal.coe_sub hu₁, NNReal.coe_sub hu₂, sub_sub_sub_cancel_right,
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hsp))] at hd; rwa [heq₁, heq₂]
private lemma continuousOn_trajectory_Ici_of_holder {V : Type*} [PseudoMetricSpace V]
    {S : ℝ≥0 → V → V} (hS : IsTimeSemigroup S) {B B₀ : Set V} (hB_sub : B ⊆ B₀)
    (hB_inv : IsPositivelyInvariant S B) {T₁ T₂ : ℝ≥0} (hT₁₂ : T₁ < T₂) {ζ ν : ℝ} (hν : 0 < ν)
    (hhold : ∀ t₁ ∈ Set.Icc T₁ T₂, ∀ t₂ ∈ Set.Icc T₁ T₂, ∀ x ∈ B₀,
      dist (S t₁ x) (S t₂ x) ≤ ζ * |(t₁ : ℝ) - (t₂ : ℝ)| ^ ν)
    {x : V} (hx : x ∈ B) : ContinuousOn (fun p : ℝ≥0 ↦ S p x) (Set.Ici T₁) := by
  intro p₀ hp₀
  have hlim_zero : Tendsto (fun p : ℝ≥0 ↦ ζ * |(p : ℝ) - (p₀ : ℝ)| ^ ν)
      (𝓝[Set.Ici T₁] p₀) (𝓝 0) := by
    have hcont : Continuous (fun p : ℝ≥0 ↦ ζ * |(p : ℝ) - (p₀ : ℝ)| ^ ν) := continuous_const.mul
      ((NNReal.continuous_coe.sub continuous_const).abs.rpow_const fun _ ↦ Or.inr hν.le)
    simpa [Real.zero_rpow hν.ne'] using (hcont.tendsto p₀).mono_left nhdsWithin_le_nhds
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hlim_zero
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (Metric.ball_mem_nhds p₀ (sub_pos.mpr (NNReal.coe_lt_coe.mpr hT₁₂)))] with p hp hball
  have habs : |(p : ℝ) - (p₀ : ℝ)| ≤ (T₂ : ℝ) - (T₁ : ℝ) :=
    (NNReal.dist_eq p p₀ ▸ Metric.mem_ball.mp hball).le
  rcases le_total p₀ p with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))] at habs ⊢
    exact dist_le_of_T₁_le_and_sub_le hS hB_sub hB_inv hhold (mem_Ici.mp hp₀) hle habs hx
  · rw [dist_comm]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))] at habs ⊢
    exact dist_le_of_T₁_le_and_sub_le hS hB_sub hB_inv hhold (mem_Ici.mp hp) hle habs hx
private lemma card_biUnion_Q_le {V : Type*} [DecidableEq V] {Q : ℕ → Finset V} {k₀ m : ℕ}
    {b h : ℝ} (hb : 0 < b) (hh : 1 ≤ h)
    (hQ_card : ∀ k ≥ k₀, ((Q k).card : ℝ) ≤ b * ((k : ℝ) - (k₀ : ℝ) + 1) * h ^ k) :
    (((Finset.Icc k₀ m).biUnion Q).card : ℝ) ≤ b * ((m : ℝ) + 1) ^ 2 * h ^ m := by
  calc (((Finset.Icc k₀ m).biUnion Q).card : ℝ)
    _ ≤ ∑ k ∈ Finset.Icc k₀ m, ((Q k).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.Icc k₀ m, b * ((m : ℝ) + 1) * h ^ m := by
        refine Finset.sum_le_sum fun k hk ↦ (hQ_card k (Finset.mem_Icc.mp hk).1).trans ?_
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
        have hk1r : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hk2r : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk2
        exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hb.le)
          (pow_le_pow_right₀ hh hk2) (pow_nonneg (zero_le_one.trans hh) k) (by positivity)
    _ = ((m + 1 - k₀ : ℕ) : ℝ) * (b * ((m : ℝ) + 1) * h ^ m) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    _ ≤ ((m : ℝ) + 1) * (b * ((m : ℝ) + 1) * h ^ m) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (m + 1) k₀) (by positivity)
    _ = b * ((m : ℝ) + 1) ^ 2 * h ^ m := by ring
private lemma hasFiniteUpperBoxDim_iUnion_Icc_of_holder {V : Type*} [PseudoMetricSpace V]
    {S : ℝ≥0 → V → V} (hS : IsTimeSemigroup S) {T : ℝ≥0} {B B₀ : Set V} (hB_sub : B ⊆ B₀)
    (hB_inv : IsPositivelyInvariant S B) {k₀ : ℕ} {a' b q h : ℝ}
    (hB_cov : HasIteratedBallCover S T B k₀ a' b q h) {Q : ℕ → Finset V}
    (hQ_sub : ∀ k ≥ k₀, (Q k : Set V) ⊆ S (k • T) '' B)
    (hQ_card : ∀ k ≥ k₀, ((Q k).card : ℝ) ≤ b * ((k : ℝ) - (k₀ : ℝ) + 1) * h ^ k)
    {N : ℕ} {T₁ T₂ : ℝ≥0} (hT₁_le : T₁ ≤ N • T) (hT₁₂ : T₁ < T₂) {ζ ν : ℝ} (hζ : 0 < ζ)
    (hν : 0 < ν) (hhold : ∀ t₁ ∈ Set.Icc T₁ T₂, ∀ t₂ ∈ Set.Icc T₁ T₂, ∀ x ∈ B₀,
      dist (S t₁ x) (S t₂ x) ≤ ζ * |(t₁ : ℝ) - (t₂ : ℝ)| ^ ν) :
    let E : Set V := ⋃ t ∈ Set.Icc (N • T) ((N + 1) • T), S t '' (⋃ k ≥ k₀, (Q k : Set V))
    Metric.HasFiniteUpperBoxDim E ∧ Metric.realUpperBoxDim E ≤ 1 / ν + Real.logb (1 / q) h := by
  classical
  intro E; have ha' := hB_cov.pos_a; have hb := hB_cov.pos_b; have hh := hB_cov.one_le_h
  rcases hB_cov.q_mem_Ioo with ⟨hq0, hq1⟩
  have hτ_real : 0 < ((T₂ - T₁ : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (tsub_pos_of_lt hT₁₂)
  have hpow0 : Tendsto (fun m : ℕ ↦ a' * q ^ m) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1)
  rcases eventually_atTop.mp (hpow0.eventually (Iic_mem_nhds (by positivity :
    0 < 2 * ζ * ((T₂ - T₁ : ℝ≥0) : ℝ) ^ ν))) with ⟨m₁, hm₁⟩
  let α : ℝ := 1 / ν; have hα_pos : 0 < α := one_div_pos.mpr hν
  let K_grid : ℝ := (T : ℝ) * (2 * ζ / a') ^ α + 1
  have hK_pos : 0 < K_grid := by dsimp [K_grid]; positivity
  refine hasFiniteUpperBoxDim_and_realUpperBoxDim_le_of_internalOpenCoveringNumber_geom
    (k₀ := max k₀ m₁) (a := 2 * a') (c := (K_grid + 1) * b) (by positivity) (by positivity)
    ⟨hq0, hq1⟩ hh hα_pos.le fun m hm ↦ ?_
  have hm_k₀ : k₀ ≤ m := (le_max_left k₀ m₁).trans hm
  let δ_real : ℝ := (a' * q ^ m / (2 * ζ)) ^ α
  have hδ_real_pos : 0 < δ_real := by dsimp [δ_real]; positivity
  have hdiv_le : a' * q ^ m / (2 * ζ) ≤ ((T₂ - T₁ : ℝ≥0) : ℝ) ^ ν :=
    (div_le_iff₀ (mul_pos two_pos hζ)).mpr (by linarith [hm₁ m ((le_max_right k₀ m₁).trans hm)])
  have hδ_le_τ : δ_real ≤ ((T₂ - T₁ : ℝ≥0) : ℝ) := (Real.rpow_le_rpow (by positivity) hdiv_le
    hα_pos.le).trans_eq (by
      rw [← Real.rpow_mul hτ_real.le, show ν * α = 1 from mul_one_div_cancel hν.ne', Real.rpow_one])
  let δ : ℝ≥0 := ⟨δ_real, hδ_real_pos.le⟩; have hδ_coe : (δ : ℝ) = δ_real := rfl
  let J : ℕ := ⌊(T : ℝ) / δ_real⌋₊ + 1; let F_Q : Finset V := (Finset.Icc k₀ m).biUnion Q
  let gridPt : ℕ → ℝ≥0 := fun j ↦ N • T + j • δ
  have hgrid_coe : ∀ j : ℕ, (gridPt j : ℝ) = ((N • T : ℝ≥0) : ℝ) + (j : ℝ) * δ_real := fun j ↦ by
    rw [show gridPt j = N • T + j • δ from rfl, NNReal.coe_add, coe_nsmul_nnreal j δ, hδ_coe]
  let F_grid : Finset V := F_Q.biUnion fun x ↦ (Finset.range J).image fun j ↦ S (gridPt j) x
  have hF_sub : (F_grid : Set V) ⊆ E := by
    intro y hy; rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hy) with ⟨x, hxFQ, hy_img⟩
    rcases Finset.mem_biUnion.mp hxFQ with ⟨k, hk, hxQ⟩
    rcases Finset.mem_image.mp hy_img with ⟨j, hj, rfl⟩
    have hjδ_nn : j • δ ≤ T := by
      rw [← NNReal.coe_le_coe, coe_nsmul_nnreal, hδ_coe]; exact (le_div_iff₀ hδ_real_pos).mp
        ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans
          (Nat.floor_le (div_nonneg T.coe_nonneg hδ_real_pos.le)))
    exact mem_iUnion₂.mpr ⟨gridPt j,
      ⟨le_self_add, by rw [add_nsmul, one_nsmul]; exact add_le_add_right hjδ_nn (N • T)⟩,
      ⟨x, mem_iUnion₂.mpr ⟨k, (Finset.mem_Icc.mp hk).1, hxQ⟩, rfl⟩⟩
  have hS_cov : (Metric.internalOpenCoveringNumber (S (m • T) '' B ∩ E) ((2 * a') * q ^ m) :
      ℝ≥0∞) ≤ ENNReal.ofReal (b * h ^ m) := by
    have hsub_cov : Metric.internalOpenCoveringNumber (S (m • T) '' B ∩ E) ((2 * a') * q ^ m) ≤
        Metric.internalOpenCoveringNumber (S (m • T) '' B) (a' * q ^ m) := by
      simpa [show (2 * a') * q ^ m / 2 = a' * q ^ m by ring] using
        Metric.internalOpenCoveringNumber_mono_set_half (ρ := (2 * a') * q ^ m) inter_subset_left
    exact (ENat.toENNReal_mono hsub_cov).trans (hB_cov.bound hm_k₀)
  rcases (coe_internalOpenCoveringNumber_le_ofReal_iff (mul_nonneg hb.le
    (pow_nonneg (zero_le_one.trans hh) m))).mp hS_cov with ⟨Z, hZ_sub, hZ_cov, hZ_card⟩
  refine (coe_internalOpenCoveringNumber_le_ofReal_iff (by positivity)).mpr ⟨F_grid ∪ Z,
    by rw [Finset.coe_union]; exact union_subset hF_sub (hZ_sub.trans inter_subset_right), ?_, ?_⟩
  · intro y hyE; rcases mem_iUnion₂.mp hyE with ⟨p, hpI, x, hxU, rfl⟩
    rcases mem_iUnion₂.mp hxU with ⟨k, hk, hxQ⟩; rcases le_or_gt k m with hkm | hmk
    · have hxFQ : x ∈ F_Q := Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, hkm⟩, hxQ⟩
      have hxB : x ∈ B := by
        rcases hQ_sub k hk hxQ with ⟨z, hzB, rfl⟩; exact hB_inv.mem_of_mem (k • T) hzB
      have hp_sub_le : (p : ℝ) - ((N • T : ℝ≥0) : ℝ) ≤ (T : ℝ) := by
        have := hpI.2; rw [add_nsmul, one_nsmul] at this
        linarith [show (p : ℝ) ≤ ((N • T : ℝ≥0) : ℝ) + (T : ℝ) by exact_mod_cast this]
      have hp_sub_nn : 0 ≤ (p : ℝ) - ((N • T : ℝ≥0) : ℝ) := sub_nonneg.mpr (by exact_mod_cast hpI.1)
      let j : ℕ := ⌊((p : ℝ) - ((N • T : ℝ≥0) : ℝ)) / δ_real⌋₊
      have hj_mem : j ∈ Finset.range J := Finset.mem_range.mpr <| Nat.lt_succ_of_le <|
        Nat.floor_mono (div_le_div_of_nonneg_right hp_sub_le hδ_real_pos.le)
      have hpj_le_p : gridPt j ≤ p := by
        rw [← NNReal.coe_le_coe, hgrid_coe]
        linarith [(le_div_iff₀ hδ_real_pos).mp (Nat.floor_le (div_nonneg hp_sub_nn hδ_real_pos.le))]
      have hp_lt_pj : (p : ℝ) - (gridPt j : ℝ) < δ_real := by
        rw [hgrid_coe]; linarith [(div_lt_iff₀ hδ_real_pos).mp
          (Nat.lt_floor_add_one (((p : ℝ) - ((N • T : ℝ≥0) : ℝ)) / δ_real))]
      have hd := dist_le_of_T₁_le_and_sub_le hS hB_sub hB_inv hhold (hT₁_le.trans le_self_add)
        hpj_le_p ((hp_lt_pj.le.trans hδ_le_τ).trans_eq (NNReal.coe_sub hT₁₂.le)) hxB
      have hδ_pow : ζ * δ_real ^ ν = a' * q ^ m / 2 := by
        dsimp [δ_real]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hν.ne',
          Real.rpow_one]; field_simp [hζ.ne']
      have hdist_le : dist (S p x) (S (gridPt j) x) < (2 * a') * q ^ m :=
        (hd.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (sub_nonneg.mpr (by exact_mod_cast hpj_le_p)) hp_lt_pj.le hν.le) hζ.le)).trans_lt
          (hδ_pow.trans_lt (by linarith [mul_pos ha' (pow_pos hq0 m)]))
      exact mem_iUnion₂.mpr ⟨S (gridPt j) x, Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨x, hxFQ, Finset.mem_image.mpr ⟨j, hj_mem, rfl⟩⟩),
        Metric.mem_ball.mpr hdist_le⟩
    · rcases hQ_sub k hk hxQ with ⟨z, hzB, rfl⟩; rcases Nat.le.dest hmk.le with ⟨d, hd⟩
      have hy_tail : S p (S (k • T) z) ∈ S (m • T) '' B ∩ E := ⟨by
        rw [← hd, add_nsmul, ← hS.map_add, show p + (m • T + d • T) = m • T + (p + d • T) by abel,
          hS.map_add]; exact ⟨S (p + d • T) z, hB_inv.mem_of_mem (p + d • T) hzB, rfl⟩, hyE⟩
      rcases mem_iUnion₂.mp (hZ_cov hy_tail) with ⟨w, hwZ, hyw⟩
      exact mem_iUnion₂.mpr ⟨w, Finset.mem_union_right _ hwZ, hyw⟩
  · have hFQ_card := card_biUnion_Q_le hb hh hQ_card (m := m)
    have hqm_rpow_ge : 1 ≤ (q ^ m) ^ (-α) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
      (pow_pos hq0 m) (pow_le_one₀ hq0.le hq1.le) (neg_nonpos.mpr hα_pos.le)
    have hinv : δ_real⁻¹ = (2 * ζ / a') ^ α * (q ^ m) ^ (-α) := by
      dsimp [δ_real]; rw [← Real.inv_rpow (by positivity),
        show (a' * q ^ m / (2 * ζ))⁻¹ = (2 * ζ / a') * (q ^ m)⁻¹ by
          field_simp [ha'.ne', (pow_pos hq0 m).ne', hζ.ne'],
        Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (pow_pos hq0 m).le,
        Real.rpow_neg (pow_pos hq0 m).le]
    have hfl : (J : ℝ) ≤ (T : ℝ) * δ_real⁻¹ + 1 := by
      dsimp [J]; push_cast; simpa [div_eq_mul_inv] using
        add_le_add_right (Nat.floor_le (div_nonneg T.coe_nonneg hδ_real_pos.le)) 1
    have hJ_le : (J : ℝ) ≤ K_grid * (q ^ m) ^ (-α) := by
      rw [hinv] at hfl
      exact (hfl.trans (add_le_add_right hqm_rpow_ge _)).trans_eq (by dsimp [K_grid]; ring)
    have h1 : F_grid.card ≤ F_Q.card * J := Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le.trans_eq (Finset.card_range J)).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul]))
    have hF_card : (F_grid.card : ℝ) ≤ K_grid * b * ((m : ℝ) + 1) ^ 2 * h ^ m * (q ^ m) ^ (-α) :=
      ((by exact_mod_cast h1 : (F_grid.card : ℝ) ≤ (F_Q.card : ℝ) * (J : ℝ)).trans
        (mul_le_mul hFQ_card hJ_le (Nat.cast_nonneg J) (by positivity))).trans_eq (by ring)
    have hsq : 1 ≤ ((m : ℝ) + 1) ^ 2 := (by ring : (1 : ℝ) = 1 ^ 2).trans_le
      (pow_le_pow_left₀ zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) m]) 2)
    have hZ_le : (Z.card : ℝ) ≤ b * ((m : ℝ) + 1) ^ 2 * h ^ m * (q ^ m) ^ (-α) :=
      hZ_card.trans ((by ring : b * h ^ m = b * 1 * h ^ m * 1).trans_le
        (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hb.le)
          (pow_nonneg (zero_le_one.trans hh) m)) hqm_rpow_ge zero_le_one (by positivity)))
    calc ((F_grid ∪ Z).card : ℝ)
      _ ≤ (F_grid.card : ℝ) + (Z.card : ℝ) := by exact_mod_cast Finset.card_union_le F_grid Z
      _ ≤ ((K_grid + 1) * b) * ((m : ℝ) + 1) ^ 2 * h ^ m * (q ^ m) ^ (-α) := by linarith

variable {V : Type*} [MetricSpace V] [CompleteSpace V] [Nonempty V]

/-- **Uniform-in-`(T₂, ζ, ν)` existence of a classical exponential attractor**: on a nonempty
complete metric space `V`, if `S : ℝ≥0 → V → V` is asymptotically closed with a bounded absorbing
set `B₀` satisfying `HasIteratedBallCover S T B₀ k₀ a b q h` at `T > 0`, and for `T₁ > 0` some
`N • T ≥ T₁` makes `S (N • T)` Lipschitz on `B₀`, then there exist `N : ℕ` and `M, E, E₀, A`
constructed **independently of `(T₂, ζ, ν)`** such that for every `T₂ > T₁`, `ζ > 0`, `ν > 0` with
`(ζ, ν)`-Hölder trajectories on `[T₁, T₂] × B₀`, `M = A ∪ E = closure E ⊆ B₀` is an exponential
attractor with `realUpperBoxDim M ≤ 1 / ν + Real.logb (1 / q) h`. -/
theorem exists_isExponentialAttractorSemigroup_uniform_of_hasIteratedBallCover
    {S : ℝ≥0 → V → V} (hS : IsTimeSemigroup S) (hcl : IsAsymptoticallyClosed S) {T : ℝ≥0}
    (hT : 0 < T) {B₀ : Set V} (hB₀_bdd : IsBounded B₀) (hB₀_abs : IsAbsorbingSemigroup S B₀)
    {k₀ : ℕ} {a b q h : ℝ} (hcov : HasIteratedBallCover S T B₀ k₀ a b q h) (T₁ : ℝ≥0)
    (hlip : 0 < T₁ → ∃ (N : ℕ) (L_N : ℝ), 0 < N ∧ T₁ ≤ N • T ∧ 0 ≤ L_N ∧
      ∀ x ∈ B₀, ∀ y ∈ B₀, dist (S (N • T) x) (S (N • T) y) ≤ L_N * dist x y) :
    ∃ (N : ℕ) (M E E₀ A : Set V),
      T₁ ≤ N • T ∧ E = (⋃ t ∈ Set.Icc (N • T) ((N + 1) • T), S t '' E₀) ∧
      M = closure E ∧ A = omegaLimit atTop S (closure E₀) ∧ E₀ ⊆ B₀ ∧ E₀.Nonempty ∧ E₀.Countable ∧
      S T '' E₀ ⊆ E₀ ∧ IsDiscreteExponentialAttractor S T (closure E₀) ∧
      IsGlobalAttractorSemigroup S A ∧ Metric.realUpperBoxDim A ≤ Real.logb (1 / q) h ∧
      E ⊆ B₀ ∧ IsPositivelyInvariant S E ∧
      (∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log q) / (T : ℝ) → ExponentiallyAttractsAt S ξ E) ∧
      ∀ ⦃T₂ : ℝ≥0⦄, T₁ < T₂ → ∀ ⦃ζ ν : ℝ⦄, 0 < ζ → 0 < ν →
        (∀ t₁ ∈ Set.Icc T₁ T₂, ∀ t₂ ∈ Set.Icc T₁ T₂, ∀ x ∈ B₀,
          dist (S t₁ x) (S t₂ x) ≤ ζ * |(t₁ : ℝ) - (t₂ : ℝ)| ^ ν) →
        TotallyBounded E ∧ Metric.HasFiniteUpperBoxDim E ∧
          Metric.realUpperBoxDim E ≤ 1 / ν + Real.logb (1 / q) h ∧
          IsExponentialAttractorSemigroup S M ∧ M = A ∪ E ∧ M = closure E ∧ M ⊆ B₀ ∧
          Metric.realUpperBoxDim M ≤ 1 / ν + Real.logb (1 / q) h ∧
          ∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log q) / (T : ℝ) → ExponentiallyAttractsAt S ξ M := by
  obtain ⟨B, E₀, Q, hB_sub, hB_bdd, hB_inv, hB_cov, hE₀_sub_B, hE₀_ne, hE₀_count, hE₀_inv,
    _, _, hE₀_eq, hQ_prop, hE₀_attr', hM₀_disc, hA, _, hA_sub_B, hA_dim_le⟩ :=
    extract_core_and_globalAttractor hS hcl hT hB₀_bdd hB₀_abs hcov
  have hQ_sub : ∀ k ≥ k₀, (Q k : Set V) ⊆ S (k • T) '' B := fun k hk ↦ (hQ_prop k hk).1
  have hE₀_sub_B₀ : E₀ ⊆ B₀ := hE₀_sub_B.trans hB_sub
  obtain ⟨hξ_pos, hξ_lt⟩ := rate_half_nnreal_pos hT hcov.q_mem_Ioo
  let A : Set V := omegaLimit atTop S (closure E₀)
  rcases (eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T₁)).elim
    (fun h0 ↦ (⟨0, by simp [← h0], Or.inl ⟨h0.symm, rfl⟩⟩ :
      ∃ N : ℕ, T₁ ≤ N • T ∧ (T₁ = 0 ∧ N = 0 ∨ ∃ L_N : ℝ, 0 ≤ L_N ∧
        ∀ x ∈ B₀, ∀ y ∈ B₀, dist (S (N • T) x) (S (N • T) y) ≤ L_N * dist x y)))
    (fun hp ↦ let ⟨N, L_N, _, hNT, hL_nn, hL_lip⟩ := hlip hp
      ⟨N, hNT, Or.inr ⟨L_N, hL_nn, hL_lip⟩⟩) with ⟨N, hT₁_le, hN_cases⟩
  let I : Set ℝ≥0 := Set.Icc (N • T) ((N + 1) • T)
  let E : Set V := ⋃ t ∈ I, S t '' E₀; let M : Set V := closure E
  have hNT_mem_I : N • T ∈ I := ⟨le_rfl, nsmul_le_nsmul_left hT.le (Nat.le_succ N)⟩
  have hE_ne : E.Nonempty :=
    ⟨S (N • T) hE₀_ne.some, mem_iUnion₂.mpr ⟨N • T, hNT_mem_I, ⟨hE₀_ne.some, hE₀_ne.some_mem, rfl⟩⟩⟩
  have hE_sub_B : E ⊆ B := fun _ hy ↦
    let ⟨p, _, x, hxE₀, hpx⟩ := mem_iUnion₂.mp hy; hpx ▸ hB_inv.mem_of_mem p (hE₀_sub_B hxE₀)
  have hE_inv : IsPositivelyInvariant S E := isPositivelyInvariant_iff.mpr fun t ↦ by
    rintro _ ⟨_, hyE, rfl⟩; rcases mem_iUnion₂.mp hyE with ⟨p, hpI, x, hxE₀, rfl⟩; rw [← hS.map_add]
    let u : ℝ≥0 := (t + p) - N • T
    have hu_eq : N • T + u = t + p := add_tsub_cancel_of_le (hpI.1.trans le_add_self)
    obtain ⟨hs_eq, hs_lt⟩ := nsmul_floor_add_periodRem hT u
    have htp_eq : t + p = (N • T + periodRem T u) + ⌊(u : ℝ) / (T : ℝ)⌋₊ • T := by
      calc t + p = N • T + (⌊(u : ℝ) / (T : ℝ)⌋₊ • T + periodRem T u) := by
            rw [← hu_eq]; congr 1; exact hs_eq.symm
        _ = _ := by abel
    rw [htp_eq, hS.map_add]; exact mem_iUnion₂.mpr ⟨N • T + periodRem T u,
      ⟨le_self_add, by rw [add_nsmul, one_nsmul]; exact add_le_add_right hs_lt.le (N • T)⟩,
      ⟨_, iter_image_subset_of_image_subset hS hE₀_inv _ ⟨x, hxE₀, rfl⟩, rfl⟩⟩
  have hE_attr : ∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log q) / (T : ℝ) → ExponentiallyAttractsAt S ξ E :=
    fun ξ hξ0 hξ1 ↦ hN_cases.elim
      (fun ⟨_, hN0⟩ ↦ (hE₀_attr' ξ hξ0 hξ1).mono_right fun x hx ↦
        mem_iUnion₂.mpr ⟨0, by simpa [hN0] using hNT_mem_I, ⟨x, hx, hS.map_zero x⟩⟩)
      (fun ⟨_, hL_nn, hL_lip⟩ ↦ (exponentiallyAttractsAt_image_of_lipschitzOn hS hB₀_abs hE₀_ne
        hE₀_sub_B₀ hL_nn hL_lip (hE₀_attr' ξ hξ0 hξ1)).mono_right
          (subset_biUnion_of_mem (u := fun t ↦ S t '' E₀) hNT_mem_I))
  refine ⟨N, M, E, E₀, A, hT₁_le, rfl, rfl, rfl, hE₀_sub_B₀, hE₀_ne, hE₀_count, hE₀_inv,
    hM₀_disc, hA, hA_dim_le, hE_sub_B.trans hB_sub, hE_inv, hE_attr,
    fun T₂ hT₁₂ ζ ν hζ hν hhold ↦ ?_⟩
  have hE_eq_Q : E = ⋃ t ∈ I, S t '' (⋃ k ≥ k₀, (Q k : Set V)) := by rw [← hE₀_eq]
  obtain ⟨hE_dim, hE_dim_le⟩ := by
    have h := hasFiniteUpperBoxDim_iUnion_Icc_of_holder hS hB_sub hB_inv hB_cov hQ_sub
      (fun k hk ↦ (hQ_prop k hk).2) hT₁_le hT₁₂ hζ hν hhold; rwa [← hE_eq_Q] at h
  have hM_comp : IsCompact M := (totallyBounded_closure.mpr hE_dim.totallyBounded)
    |>.isCompact_of_isComplete isClosed_closure.isComplete
  have hM_attr : ∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log q) / (T : ℝ) → ExponentiallyAttractsAt S ξ M :=
    fun ξ hξ0 hξ1 ↦ (hE_attr ξ hξ0 hξ1).mono_right subset_closure
  have hA_sub_M : A ⊆ M := hA.subset_of_isClosed_attractsBoundedSets isClosed_closure
    ((hM_attr _ hξ_pos hξ_lt).attractsBoundedSets hξ_pos.le)
  let F : ℕ → Set V := fun k ↦ ⋃ p ∈ I, S p '' (Q k : Set V)
  have hE_eq_F : E = ⋃ k ≥ k₀, F k := by
    ext y; simp only [E, F, hE₀_eq, mem_iUnion, mem_image, exists_prop]
    exact ⟨fun ⟨p, hp, x, ⟨k, hk, hx⟩, hpx⟩ ↦ ⟨k, hk, p, hp, x, hx, hpx⟩,
      fun ⟨k, hk, p, hp, x, hx, hpx⟩ ↦ ⟨p, hp, x, ⟨k, hk, hx⟩, hpx⟩⟩
  have hF_closed : ∀ k ≥ k₀, IsClosed (F k) := fun k hk ↦ by
    have hF_rw : F k = ⋃ x ∈ Q k, (fun p : ℝ≥0 ↦ S p x) '' I := by
      ext y; simp only [F, mem_iUnion, mem_image, exists_prop, Finset.mem_coe]
      exact ⟨fun ⟨p, hp, x, hx, hpx⟩ ↦ ⟨x, hx, p, hp, hpx⟩,
        fun ⟨x, hx, p, hp, hpx⟩ ↦ ⟨p, hp, x, hx, hpx⟩⟩
    rw [hF_rw]; refine ((Q k).finite_toSet.isCompact_biUnion fun x hx ↦ ?_).isClosed
    rcases hQ_sub k hk hx with ⟨z, hzB, rfl⟩
    exact isCompact_Icc.image_of_continuousOn ((continuousOn_trajectory_Ici_of_holder hS hB_sub
      hB_inv hT₁₂ hν hhold (hB_inv.mem_of_mem (k • T) hzB)).mono fun p hp ↦ hT₁_le.trans hp.1)
  have hF_sub : ∀ k ≥ k₀, F k ⊆ S (k • T) '' B := fun k hk _ hy ↦ by
    rcases mem_iUnion₂.mp hy with ⟨p, _, x, hxQ, rfl⟩; rcases hQ_sub k hk hxQ with ⟨z, hzB, rfl⟩
    rw [← hS.map_add, add_comm p (k • T), hS.map_add]; exact ⟨S p z, hB_inv.mem_of_mem p hzB, rfl⟩
  have hM_eq_union : M = A ∪ E := by
    dsimp [M] at hA_sub_M ⊢; rw [hE_eq_F] at hA_sub_M ⊢
    exact closure_iUnion_eq_union_of_isClosed_subset hT hA hB_bdd hF_closed hF_sub hA_sub_M
  have hM_inv : IsPositivelyInvariant S M := isPositivelyInvariant_iff.mpr fun t ↦ by
    rw [hM_eq_union, image_union, hA.isInvariantSemigroup t]
    exact union_subset subset_union_left
      ((isPositivelyInvariant_iff.mp hE_inv t).trans subset_union_right)
  have hM_dim_le : Metric.realUpperBoxDim M ≤ 1 / ν + Real.logb (1 / q) h :=
    (Metric.realUpperBoxDim_closure E).trans_le hE_dim_le
  exact ⟨hE_dim.totallyBounded, hE_dim, hE_dim_le, isExponentialAttractorSemigroup_iff.mpr
    ⟨hE_ne.closure, hM_comp, hM_inv, hE_dim.closure, _, hξ_pos, hM_attr _ hξ_pos hξ_lt⟩,
    hM_eq_union, rfl, hM_eq_union ▸ (union_subset hA_sub_B hE_sub_B).trans hB_sub,
    hM_dim_le, hM_attr⟩

/-- Single-`(T₂, ζ, ν)` specialization of
`exists_isExponentialAttractorSemigroup_uniform_of_hasIteratedBallCover`. -/
theorem exists_isExponentialAttractorSemigroup_of_hasIteratedBallCover
    {S : ℝ≥0 → V → V} (hS : IsTimeSemigroup S) (hcl : IsAsymptoticallyClosed S) {T : ℝ≥0}
    (hT : 0 < T) {B₀ : Set V} (hB₀_bdd : IsBounded B₀) (hB₀_abs : IsAbsorbingSemigroup S B₀)
    {k₀ : ℕ} {a b q h : ℝ} (hcov : HasIteratedBallCover S T B₀ k₀ a b q h) {T₁ T₂ : ℝ≥0}
    (hT₁₂ : T₁ < T₂) {ζ ν : ℝ} (hζ : 0 < ζ) (hν : 0 < ν)
    (hhold : ∀ t₁ ∈ Set.Icc T₁ T₂, ∀ t₂ ∈ Set.Icc T₁ T₂, ∀ x ∈ B₀,
      dist (S t₁ x) (S t₂ x) ≤ ζ * |(t₁ : ℝ) - (t₂ : ℝ)| ^ ν)
    (hlip : 0 < T₁ → ∃ (N : ℕ) (L_N : ℝ), 0 < N ∧ T₁ ≤ N • T ∧ 0 ≤ L_N ∧
      ∀ x ∈ B₀, ∀ y ∈ B₀, dist (S (N • T) x) (S (N • T) y) ≤ L_N * dist x y) :
    ∃ (N : ℕ) (M E E₀ A : Set V),
      T₁ ≤ N • T ∧ E = (⋃ t ∈ Set.Icc (N • T) ((N + 1) • T), S t '' E₀) ∧
      IsExponentialAttractorSemigroup S M ∧ IsDiscreteExponentialAttractor S T (closure E₀) ∧
      IsGlobalAttractorSemigroup S A ∧ E₀ ⊆ B₀ ∧ E₀.Nonempty ∧ E₀.Countable ∧ S T '' E₀ ⊆ E₀ ∧
      E ⊆ B₀ ∧ TotallyBounded E ∧ IsPositivelyInvariant S E ∧ Metric.HasFiniteUpperBoxDim E ∧
      Metric.realUpperBoxDim E ≤ 1 / ν + Real.logb (1 / q) h ∧ M = A ∪ E ∧ M = closure E ∧
      A = omegaLimit atTop S (closure E₀) ∧ M ⊆ B₀ ∧
      Metric.realUpperBoxDim M ≤ 1 / ν + Real.logb (1 / q) h ∧
      Metric.realUpperBoxDim A ≤ Real.logb (1 / q) h ∧
      (∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log q) / (T : ℝ) → ExponentiallyAttractsAt S ξ E) ∧
      ∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log q) / (T : ℝ) → ExponentiallyAttractsAt S ξ M := by
  obtain ⟨N, M, E, E₀, A, hNT, hE_def, _, hA_def, hE₀_sub, hE₀_ne, hE₀_count, hE₀_inv,
    hM₀_disc, hA, hA_dim, hE_sub, hE_inv, hE_attr, hunif⟩ :=
    exists_isExponentialAttractorSemigroup_uniform_of_hasIteratedBallCover
      hS hcl hT hB₀_bdd hB₀_abs hcov T₁ hlip
  obtain ⟨hE_tb, hE_dim, hE_dim_le, hM, hM_union, hM_cl, hM_sub, hM_dim, hM_attr⟩ :=
    hunif hT₁₂ hζ hν hhold
  exact ⟨N, M, E, E₀, A, hNT, hE_def, hM, hM₀_disc, hA, hE₀_sub, hE₀_ne, hE₀_count, hE₀_inv,
    hE_sub, hE_tb, hE_inv, hE_dim, hE_dim_le, hM_union, hM_cl, hA_def, hM_sub, hM_dim, hA_dim,
    hE_attr, hM_attr⟩
/-- Bridge to `ℝ`-indexed `Dynamics.Semigroup.IsExponentialAttractor` and
`Dynamics.Semigroup.IsCompactGlobalAttractor` when bounded sets have bounded trajectories on
`[0, R]`. -/
theorem exists_isExponentialAttractor_of_hasIteratedBallCover
    {S : ℝ → V → V} (hS : IsTimeSemigroup (fun t : ℝ≥0 ↦ S t))
    (hcl : IsAsymptoticallyClosed (fun t : ℝ≥0 ↦ S t))
    (hbdd : ∀ D : Set V, IsBounded D → ∀ R ≥ 0, IsBounded (⋃ t ∈ Set.Icc (0 : ℝ) R, S t '' D))
    {T : ℝ≥0} (hT : 0 < T) {B₀ : Set V} (hB₀_bdd : IsBounded B₀)
    (hB₀_abs : IsAbsorbingSemigroup (fun t : ℝ≥0 ↦ S t) B₀)
    {k₀ : ℕ} {a b q h : ℝ} (hcov : HasIteratedBallCover (fun t : ℝ≥0 ↦ S t) T B₀ k₀ a b q h)
    {T₁ T₂ : ℝ≥0} (hT₁₂ : T₁ < T₂) {ζ ν : ℝ} (hζ : 0 < ζ) (hν : 0 < ν)
    (hhold : ∀ t₁ ∈ Set.Icc T₁ T₂, ∀ t₂ ∈ Set.Icc T₁ T₂, ∀ x ∈ B₀,
      dist (S t₁ x) (S t₂ x) ≤ ζ * |(t₁ : ℝ) - (t₂ : ℝ)| ^ ν)
    (hlip : 0 < T₁ → ∃ (N : ℕ) (L_N : ℝ), 0 < N ∧ T₁ ≤ N • T ∧ 0 ≤ L_N ∧
      ∀ x ∈ B₀, ∀ y ∈ B₀, dist (S (N • T) x) (S (N • T) y) ≤ L_N * dist x y) :
    ∃ M A : Set V, IsExponentialAttractor S M ∧ IsCompactGlobalAttractor S A ∧ A ⊆ M ∧ M ⊆ B₀ ∧
      Metric.realUpperBoxDim M ≤ 1 / ν + Real.logb (1 / q) h ∧
      Metric.realUpperBoxDim A ≤ Real.logb (1 / q) h := by
  obtain ⟨_, M, _, _, A, _, _, hM, _, hA, _, _, _, _, _, _, _, _, _, hM_union, _, _, hM_sub,
    hM_dim, hA_dim, _, _⟩ := exists_isExponentialAttractorSemigroup_of_hasIteratedBallCover
      hS hcl hT hB₀_bdd hB₀_abs hcov hT₁₂ hζ hν hhold hlip
  exact ⟨M, A, (isExponentialAttractorSemigroup_nnreal_iff_isExponentialAttractor hbdd).mp hM,
    isGlobalAttractorSemigroup_nnreal_iff_isCompactGlobalAttractor.mp hA,
    hM_union ▸ subset_union_left, hM_sub, hM_dim, hA_dim⟩
end ClassicalExponentialAttractor
section QuasiStableClassicalAttractor
variable {V : Type*} [MetricSpace V] [CompleteSpace V] [Nonempty V]
  {𝕜 : Type*} [RCLike 𝕜] {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
/-- **Uniform-in-`(T₂, ζ, ν)` existence of classical exponential attractors for quasi-stable
semigroups**: if `S : ℝ≥0 → V → V` is asymptotically closed on a nonempty complete metric space `V`
and quasi-stable on a bounded absorbing set `B₀` at `T > 0` with respect to `p : Seminorm 𝕜 Z` and
`(η, κ)`, then for every `σ ∈ (0, 1 - η)` and `T₁ : ℝ≥0` there exist `N : ℕ` and `M, E, E₀, A ⊆ V`
constructed **independently of `(T₂, ζ, ν)`** such that for every `(T₂, ζ, ν)` satisfying the
time-Hölder bound on `[T₁, T₂] × B₀`, `M = A ∪ E = closure E ⊆ B₀` is an exponential attractor with
`realUpperBoxDim M ≤ 1 / ν + Real.logb (1 / (η + σ)) (seminormUnitBallCapacity p (σ / (2 * κ)))`. -/
theorem exists_isExponentialAttractorSemigroup_uniform_of_isQuasiStableOn
    {S : ℝ≥0 → V → V} (hS : IsTimeSemigroup S) (hcl : IsAsymptoticallyClosed S) {T : ℝ≥0}
    (hT : 0 < T) {B₀ : Set V} (hB₀_bdd : IsBounded B₀) (hB₀_abs : IsAbsorbingSemigroup S B₀)
    {p : Seminorm 𝕜 Z} {η κ : ℝ} (hqs : IsQuasiStableOn S B₀ T p η κ)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 (1 - η)) (T₁ : ℝ≥0) :
    ∃ (N : ℕ) (M E E₀ A : Set V),
      T₁ ≤ N • T ∧ E = (⋃ t ∈ Set.Icc (N • T) ((N + 1) • T), S t '' E₀) ∧
      M = closure E ∧ A = omegaLimit atTop S (closure E₀) ∧ E₀ ⊆ B₀ ∧ E₀.Nonempty ∧ E₀.Countable ∧
      S T '' E₀ ⊆ E₀ ∧ IsDiscreteExponentialAttractor S T (closure E₀) ∧
      IsGlobalAttractorSemigroup S A ∧ Metric.realUpperBoxDim A ≤
        Real.logb (1 / (η + σ)) (seminormUnitBallCapacity p (σ / (2 * κ))) ∧
      E ⊆ B₀ ∧ IsPositivelyInvariant S E ∧
      (∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log (η + σ)) / (T : ℝ) → ExponentiallyAttractsAt S ξ E) ∧
      ∀ ⦃T₂ : ℝ≥0⦄, T₁ < T₂ → ∀ ⦃ζ ν : ℝ⦄, 0 < ζ → 0 < ν →
        (∀ t₁ ∈ Set.Icc T₁ T₂, ∀ t₂ ∈ Set.Icc T₁ T₂, ∀ x ∈ B₀,
          dist (S t₁ x) (S t₂ x) ≤ ζ * |(t₁ : ℝ) - (t₂ : ℝ)| ^ ν) →
        TotallyBounded E ∧ Metric.HasFiniteUpperBoxDim E ∧ Metric.realUpperBoxDim E ≤
            1 / ν + Real.logb (1 / (η + σ)) (seminormUnitBallCapacity p (σ / (2 * κ))) ∧
          IsExponentialAttractorSemigroup S M ∧ M = A ∪ E ∧ M = closure E ∧ M ⊆ B₀ ∧
          Metric.realUpperBoxDim M ≤
            1 / ν + Real.logb (1 / (η + σ)) (seminormUnitBallCapacity p (σ / (2 * κ))) ∧
          ∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log (η + σ)) / (T : ℝ) → ExponentiallyAttractsAt S ξ M := by
  obtain ⟨B, hB_sub, hB_ne, hB_bdd, hB_inv, hB_abs⟩ :=
    exists_positivelyInvariant_absorbing_subset hS hB₀_abs.nonempty_of_nonempty hB₀_bdd hB₀_abs
  have hBT : S T '' B ⊆ B := isPositivelyInvariant_iff.mp hB_inv T
  have hcov_B := hasIteratedBallCover_of_isQuasiStableOn hS hB_ne hB_bdd hBT (hqs.mono hB_sub) hσ
  obtain ⟨L, hL_nn, hL_iter⟩ := (hqs.mono hB_sub).exists_dist_nsmul_le hS hBT
  have hlip_B : 0 < T₁ → ∃ (N : ℕ) (L_N : ℝ), 0 < N ∧ T₁ ≤ N • T ∧ 0 ≤ L_N ∧
      ∀ x ∈ B, ∀ y ∈ B, dist (S (N • T) x) (S (N • T) y) ≤ L_N * dist x y := fun _ ↦
    let ⟨k, hk⟩ := Archimedean.arch T₁ hT
    ⟨max k 1, L ^ max k 1, lt_of_lt_of_le zero_lt_one (le_max_right k 1),
      hk.trans (nsmul_le_nsmul_left hT.le (le_max_left k 1)), pow_nonneg hL_nn _, hL_iter (max k 1)⟩
  obtain ⟨N, M, E, E₀, A, hNT, hE_def, hM_def, hA_def, hE₀_sub, hE₀_ne, hE₀_count, hE₀_inv,
    hM₀_disc, hA, hA_dim, hE_sub, hE_inv, hE_attr, hunif⟩ :=
    exists_isExponentialAttractorSemigroup_uniform_of_hasIteratedBallCover
      hS hcl hT hB_bdd hB_abs hcov_B T₁ hlip_B
  refine ⟨N, M, E, E₀, A, hNT, hE_def, hM_def, hA_def, hE₀_sub.trans hB_sub, hE₀_ne, hE₀_count,
    hE₀_inv, hM₀_disc, hA, hA_dim, hE_sub.trans hB_sub, hE_inv, hE_attr,
    fun T₂ hT₁₂ ζ ν hζ hν hhold ↦ ?_⟩
  obtain ⟨hE_tb, hE_dim, hE_dim_le, hM, hM_union, hM_cl, hM_sub, hM_dim, hM_attr⟩ :=
    hunif hT₁₂ hζ hν fun t₁ ht₁ t₂ ht₂ x hxB ↦ hhold t₁ ht₁ t₂ ht₂ x (hB_sub hxB)
  exact ⟨hE_tb, hE_dim, hE_dim_le, hM, hM_union, hM_cl, hM_sub.trans hB_sub, hM_dim, hM_attr⟩
/-- Single-`(T₂, ζ, ν)` specialization of
`exists_isExponentialAttractorSemigroup_uniform_of_isQuasiStableOn`. -/
theorem exists_isExponentialAttractorSemigroup_of_isQuasiStableOn
    {S : ℝ≥0 → V → V} (hS : IsTimeSemigroup S) (hcl : IsAsymptoticallyClosed S) {T : ℝ≥0}
    (hT : 0 < T) {B₀ : Set V} (hB₀_bdd : IsBounded B₀) (hB₀_abs : IsAbsorbingSemigroup S B₀)
    {p : Seminorm 𝕜 Z} {η κ : ℝ} (hqs : IsQuasiStableOn S B₀ T p η κ) {T₁ T₂ : ℝ≥0}
    (hT₁₂ : T₁ < T₂) {ζ ν : ℝ} (hζ : 0 < ζ) (hν : 0 < ν)
    (hhold : ∀ t₁ ∈ Set.Icc T₁ T₂, ∀ t₂ ∈ Set.Icc T₁ T₂, ∀ x ∈ B₀,
      dist (S t₁ x) (S t₂ x) ≤ ζ * |(t₁ : ℝ) - (t₂ : ℝ)| ^ ν)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 (1 - η)) :
    ∃ (N : ℕ) (M E E₀ A : Set V),
      T₁ ≤ N • T ∧ E = (⋃ t ∈ Set.Icc (N • T) ((N + 1) • T), S t '' E₀) ∧
      IsExponentialAttractorSemigroup S M ∧ IsDiscreteExponentialAttractor S T (closure E₀) ∧
      IsGlobalAttractorSemigroup S A ∧ E ⊆ B₀ ∧ M = A ∪ E ∧ M = closure E ∧
      A = omegaLimit atTop S (closure E₀) ∧ M ⊆ B₀ ∧ Metric.realUpperBoxDim M ≤
        1 / ν + Real.logb (1 / (η + σ)) (seminormUnitBallCapacity p (σ / (2 * κ))) ∧
      Metric.realUpperBoxDim A ≤
        Real.logb (1 / (η + σ)) (seminormUnitBallCapacity p (σ / (2 * κ))) ∧
      ∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log (η + σ)) / (T : ℝ) → ExponentiallyAttractsAt S ξ M := by
  obtain ⟨N, M, E, E₀, A, hNT, hE_def, _, hA_def, _, _, _, _, hM₀_disc, hA, hA_dim, hE_sub, _, _,
    hunif⟩ := exists_isExponentialAttractorSemigroup_uniform_of_isQuasiStableOn
      hS hcl hT hB₀_bdd hB₀_abs hqs hσ T₁
  obtain ⟨_, _, _, hM, hM_union, hM_cl, hM_sub, hM_dim, hM_attr⟩ := hunif hT₁₂ hζ hν hhold
  exact ⟨N, M, E, E₀, A, hNT, hE_def, hM, hM₀_disc, hA, hE_sub, hM_union, hM_cl, hA_def,
    hM_sub, hM_dim, hA_dim, hM_attr⟩
end QuasiStableClassicalAttractor
section NonAutonomousExponentialAttractor
/-- A **non-autonomous exponential attractor** for a continuous-time semigroup `S : ℝ≥0 → V → V` on
`V` is a time-periodic (`T > 0`) family `M : ℝ≥0 → Set V` of nonempty compact subsets satisfying
`S t '' M s ⊆ M (t + s)` for all `t, s ≥ 0`, a uniform upper box-counting dimension bound `χ ≥ 0`,
and exponential attraction of all bounded sets at a uniform rate `ξ > 0`. -/
def IsNonAutonomousExponentialAttractor {V : Type*} [PseudoMetricSpace V]
    (S : ℝ≥0 → V → V) (M : ℝ≥0 → Set V) : Prop :=
  (∀ t : ℝ≥0, (M t).Nonempty ∧ IsCompact (M t)) ∧
    (∃ T : ℝ≥0, 0 < T ∧ ∀ t : ℝ≥0, M (t + T) = M t) ∧ (∀ t s : ℝ≥0, S t '' M s ⊆ M (t + s)) ∧
    (∃ χ ≥ (0 : ℝ), ∀ t : ℝ≥0, Metric.HasFiniteUpperBoxDim (M t) ∧
      Metric.realUpperBoxDim (M t) ≤ χ) ∧ ∃ ξ > 0, ∀ t : ℝ≥0, ExponentiallyAttractsAt S ξ (M t)
lemma isNonAutonomousExponentialAttractor_def {V : Type*} [PseudoMetricSpace V] :
    IsNonAutonomousExponentialAttractor (V := V) = fun S M ↦
      (∀ t : ℝ≥0, (M t).Nonempty ∧ IsCompact (M t)) ∧
        (∃ T : ℝ≥0, 0 < T ∧ ∀ t : ℝ≥0, M (t + T) = M t) ∧ (∀ t s : ℝ≥0, S t '' M s ⊆ M (t + s)) ∧
        (∃ χ ≥ (0 : ℝ), ∀ t : ℝ≥0, Metric.HasFiniteUpperBoxDim (M t) ∧
          Metric.realUpperBoxDim (M t) ≤ χ) ∧
        ∃ ξ > 0, ∀ t : ℝ≥0, ExponentiallyAttractsAt S ξ (M t) := rfl
@[simp, grind =]
lemma isNonAutonomousExponentialAttractor_iff {V : Type*} [PseudoMetricSpace V]
    {S : ℝ≥0 → V → V} {M : ℝ≥0 → Set V} :
    IsNonAutonomousExponentialAttractor S M ↔
      (∀ t : ℝ≥0, (M t).Nonempty ∧ IsCompact (M t)) ∧
        (∃ T : ℝ≥0, 0 < T ∧ ∀ t : ℝ≥0, M (t + T) = M t) ∧ (∀ t s : ℝ≥0, S t '' M s ⊆ M (t + s)) ∧
        (∃ χ ≥ (0 : ℝ), ∀ t : ℝ≥0, Metric.HasFiniteUpperBoxDim (M t) ∧
          Metric.realUpperBoxDim (M t) ≤ χ) ∧
        ∃ ξ > 0, ∀ t : ℝ≥0, ExponentiallyAttractsAt S ξ (M t) := Iff.rfl
section Projections
variable {V : Type*} [PseudoMetricSpace V] {S : ℝ≥0 → V → V} {M : ℝ≥0 → Set V}

lemma IsNonAutonomousExponentialAttractor.nonempty
    (h : IsNonAutonomousExponentialAttractor S M) (t : ℝ≥0) : (M t).Nonempty := (h.1 t).1
lemma IsNonAutonomousExponentialAttractor.isCompact
    (h : IsNonAutonomousExponentialAttractor S M) (t : ℝ≥0) : IsCompact (M t) := (h.1 t).2
lemma IsNonAutonomousExponentialAttractor.exists_period
    (h : IsNonAutonomousExponentialAttractor S M) :
    ∃ T : ℝ≥0, 0 < T ∧ ∀ t : ℝ≥0, M (t + T) = M t := h.2.1
lemma IsNonAutonomousExponentialAttractor.image_subset
    (h : IsNonAutonomousExponentialAttractor S M) (t s : ℝ≥0) : S t '' M s ⊆ M (t + s) :=
  h.2.2.1 t s
lemma IsNonAutonomousExponentialAttractor.exists_dim_bound
    (h : IsNonAutonomousExponentialAttractor S M) : ∃ χ ≥ (0 : ℝ), ∀ t : ℝ≥0,
      Metric.HasFiniteUpperBoxDim (M t) ∧ Metric.realUpperBoxDim (M t) ≤ χ := h.2.2.2.1
lemma IsNonAutonomousExponentialAttractor.hasFiniteUpperBoxDim
    (h : IsNonAutonomousExponentialAttractor S M) (t : ℝ≥0) : Metric.HasFiniteUpperBoxDim (M t) :=
  let ⟨_, _, hd⟩ := h.exists_dim_bound; (hd t).1
lemma IsNonAutonomousExponentialAttractor.exists_rate
    (h : IsNonAutonomousExponentialAttractor S M) :
    ∃ ξ > 0, ∀ t : ℝ≥0, ExponentiallyAttractsAt S ξ (M t) := h.2.2.2.2

/-- Every fiber `M s` of a `T`-periodic non-autonomous exponential attractor (`T > 0`) is a
`T`-discrete exponential attractor for `S`. -/
theorem IsNonAutonomousExponentialAttractor.isDiscreteExponentialAttractor_of_periodic
    (h : IsNonAutonomousExponentialAttractor S M) {T : ℝ≥0} (hT : 0 < T)
    (hper : ∀ t : ℝ≥0, M (t + T) = M t) (s : ℝ≥0) : IsDiscreteExponentialAttractor S T (M s) :=
  let ⟨ξ, hξ, hattr⟩ := h.exists_rate
  isDiscreteExponentialAttractor_iff.mpr ⟨hT, h.nonempty s, h.isCompact s,
    (h.image_subset T s).trans_eq ((congrArg M (add_comm T s)).trans (hper s)),
    h.hasFiniteUpperBoxDim s, ξ, hξ, hattr s⟩

end Projections

/-- A constant family `fun _ ↦ M₀` is a non-autonomous exponential attractor for `S` if and only if
`M₀` is a classical exponential attractor (`IsExponentialAttractorSemigroup S M₀`). -/
theorem isNonAutonomousExponentialAttractor_const_iff {V : Type*} [PseudoMetricSpace V]
    {S : ℝ≥0 → V → V} {M₀ : Set V} : IsNonAutonomousExponentialAttractor S (fun _ : ℝ≥0 ↦ M₀) ↔
      IsExponentialAttractorSemigroup S M₀ := by
  rw [isNonAutonomousExponentialAttractor_iff, isExponentialAttractorSemigroup_iff]
  exact ⟨fun ⟨hnc, _, hinv, ⟨_, _, hd⟩, ξ, hξ, hattr⟩ ↦ ⟨(hnc 0).1, (hnc 0).2,
    isPositivelyInvariant_iff.mpr fun t ↦ hinv t 0, (hd 0).1, ξ, hξ, hattr 0⟩,
    fun ⟨hne, hcomp, hinv, hdim, ξ, hξ, hattr⟩ ↦ ⟨fun _ ↦ ⟨hne, hcomp⟩, ⟨1, zero_lt_one,
      fun _ ↦ rfl⟩, fun t _ ↦ isPositivelyInvariant_iff.mp hinv t, ⟨Metric.realUpperBoxDim M₀,
      Metric.realUpperBoxDim_nonneg M₀, fun _ ↦ ⟨hdim, le_rfl⟩⟩, ⟨ξ, hξ, fun _ ↦ hattr⟩⟩⟩

/-- Every classical exponential attractor `M₀` induces the constant non-autonomous exponential
attractor `fun _ ↦ M₀`. -/
theorem IsExponentialAttractorSemigroup.isNonAutonomousExponentialAttractor_const
    {V : Type*} [PseudoMetricSpace V] {S : ℝ≥0 → V → V} {M₀ : Set V}
    (hM₀ : IsExponentialAttractorSemigroup S M₀) :
    IsNonAutonomousExponentialAttractor S (fun _ : ℝ≥0 ↦ M₀) :=
  isNonAutonomousExponentialAttractor_const_iff.mpr hM₀

/-- **Existence of a non-autonomous exponential attractor from spatial Lipschitz continuity**:
on a nonempty complete metric space `V`, if `S : ℝ≥0 → V → V` is asymptotically closed with a
bounded absorbing set `B₀` satisfying `HasIteratedBallCover S T B₀ k₀ a b q h` at `T > 0`, and each
`S t` (`t ≥ 0`) is Lipschitz on `B₀`, then there exist a $T$-periodic non-autonomous exponential
attractor `M : ℝ≥0 → Set V`, $T$-discrete exponential attractor `M₀ = closure E₀`, and global
attractor `A = omegaLimit atTop S M₀` with `M (t + T) = M t ⊆ B₀`,
`realUpperBoxDim (M t) ≤ Real.logb (1 / q) h`, and `A ⊆ M₀ ∧ M₀ ⊆ M 0 ∧ M 0 ⊆ B₀` (`M 0 = M₀`). -/
theorem exists_isNonAutonomousExponentialAttractor_of_hasIteratedBallCover
    {V : Type*} [MetricSpace V] [CompleteSpace V] [Nonempty V] {S : ℝ≥0 → V → V}
    (hS : IsTimeSemigroup S) (hcl : IsAsymptoticallyClosed S) {T : ℝ≥0} (hT : 0 < T)
    {B₀ : Set V} (hB₀_bdd : IsBounded B₀) (hB₀_abs : IsAbsorbingSemigroup S B₀)
    {k₀ : ℕ} {a b q h : ℝ} (hcov : HasIteratedBallCover S T B₀ k₀ a b q h)
    (hlip : ∀ t : ℝ≥0, ∃ L > 0, ∀ x ∈ B₀, ∀ y ∈ B₀, dist (S t x) (S t y) ≤ L * dist x y) :
    ∃ (M : ℝ≥0 → Set V) (M₀ E₀ A : Set V),
      IsNonAutonomousExponentialAttractor S M ∧ (∀ t : ℝ≥0, M (t + T) = M t ∧ M t ⊆ B₀) ∧
      (∀ t : ℝ≥0, Metric.realUpperBoxDim (M t) ≤ Real.logb (1 / q) h) ∧
      (∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log q) / (T : ℝ) → ∀ t : ℝ≥0,
        ExponentiallyAttractsAt S ξ (M t)) ∧
      IsGlobalAttractorSemigroup S A ∧ IsDiscreteExponentialAttractor S T M₀ ∧
      M₀ = closure E₀ ∧ A = omegaLimit atTop S M₀ ∧ M 0 = M₀ ∧ A ⊆ M₀ ∧ M₀ ⊆ M 0 ∧ M 0 ⊆ B₀ ∧
      ∀ t : ℝ≥0, M t = A ∪ S (t - ⌊(t : ℝ) / (T : ℝ)⌋₊ • T) '' E₀ := by
  obtain ⟨B, E₀, Q, hB_sub, hB_bdd, hB_inv, _, hE₀_sub_B, hE₀_ne, _, hE₀_inv,
    hE₀_dim, hE₀_dim_le, hE₀_eq, hQ_prop, hE₀_attr', hM₀_disc, hA, hA_sub_M₀, hA_sub_B, _⟩ :=
    extract_core_and_globalAttractor hS hcl hT hB₀_bdd hB₀_abs hcov
  have hQ_sub : ∀ k ≥ k₀, (Q k : Set V) ⊆ S (k • T) '' B := fun k hk ↦ (hQ_prop k hk).1
  have hE₀_sub_B₀ : E₀ ⊆ B₀ := hE₀_sub_B.trans hB_sub
  obtain ⟨hξ_pos, hξ_lt⟩ := rate_half_nnreal_pos hT hcov.q_mem_Ioo
  let M₀ : Set V := closure E₀; let A : Set V := omegaLimit atTop S M₀
  let M : ℝ≥0 → Set V := fun t ↦ closure (S (periodRem T t) '' E₀)
  have hM_zero : M 0 = M₀ := by dsimp [M, M₀]; rw [periodRem_zero hT, hS.image_zero]
  have hM_per : ∀ t : ℝ≥0, M (t + T) = M t := fun t ↦ by dsimp [M]; rw [periodRem_add_period hT t]
  have hfiber_dim : ∀ r : ℝ≥0, Metric.HasFiniteUpperBoxDim (closure (S r '' E₀)) ∧
      Metric.realUpperBoxDim (closure (S r '' E₀)) ≤ Real.logb (1 / q) h := fun r ↦ by
    rcases hlip r with ⟨L, hL, hL_lip⟩
    have hpow1 : ∀ x ∈ E₀, ∀ y ∈ E₀, dist (S r x) (S r y) ≤ L * dist x y ^ (1 : ℝ) :=
      fun x hx y hy ↦ by simpa [Real.rpow_one] using hL_lip x (hE₀_sub_B₀ hx) y (hE₀_sub_B₀ hy)
    have h1 : Metric.realUpperBoxDim (S r '' E₀) ≤ Metric.realUpperBoxDim E₀ := by
      simpa only [inv_one, one_mul] using
        Metric.realUpperBoxDim_image_le_of_dist_le_mul_rpow hL.le zero_lt_one hpow1 hE₀_dim
    exact ⟨(hE₀_dim.image_of_dist_le_mul_rpow hL.le zero_lt_one hpow1).closure,
      (Metric.realUpperBoxDim_closure _).trans_le (h1.trans hE₀_dim_le)⟩
  have hfiber_comp : ∀ r : ℝ≥0, IsCompact (closure (S r '' E₀)) := fun r ↦
    (hfiber_dim r).1.totallyBounded.isCompact_of_isComplete isClosed_closure.isComplete
  have hfiber_attr : ∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log q) / (T : ℝ) → ∀ r : ℝ≥0,
      ExponentiallyAttractsAt S ξ (closure (S r '' E₀)) := fun ξ hξ0 hξ1 r ↦
    let ⟨L, hL, hL_lip⟩ := hlip r
    (exponentiallyAttractsAt_image_of_lipschitzOn hS hB₀_abs hE₀_ne hE₀_sub_B₀ hL.le hL_lip
      (hE₀_attr' ξ hξ0 hξ1)).mono_right subset_closure
  have hfiber_union : ∀ r : ℝ≥0, closure (S r '' E₀) = A ∪ S r '' E₀ := fun r ↦ by
    have hA_sub_cl : A ⊆ closure (S r '' E₀) := hA.subset_of_isClosed_attractsBoundedSets
      isClosed_closure ((hfiber_attr _ hξ_pos hξ_lt r).attractsBoundedSets hξ_pos.le)
    let F : ℕ → Set V := fun k ↦ S r '' (Q k : Set V)
    have hSr_eq : S r '' E₀ = ⋃ k ≥ k₀, F k := by
      ext y; simp only [F, hE₀_eq, mem_iUnion, mem_image, exists_prop]
      exact ⟨fun ⟨x, ⟨k, hk, hx⟩, hrx⟩ ↦ ⟨k, hk, x, hx, hrx⟩,
        fun ⟨k, hk, x, hx, hrx⟩ ↦ ⟨x, ⟨k, hk, hx⟩, hrx⟩⟩
    have hF_sub : ∀ k ≥ k₀, F k ⊆ S (k • T) '' B := fun k hk _ hy ↦ by
      rcases hy with ⟨x, hxQ, rfl⟩; rcases hQ_sub k hk hxQ with ⟨z, hzB, rfl⟩
      rw [← hS.map_add, add_comm r (k • T), hS.map_add]; exact ⟨S r z, hB_inv.mem_of_mem r hzB, rfl⟩
    rw [hSr_eq] at hA_sub_cl ⊢
    exact closure_iUnion_eq_union_of_isClosed_subset hT hA hB_bdd
      (fun k _ ↦ ((Q k).finite_toSet.image (S r)).isClosed) hF_sub hA_sub_cl
  have hM_union : ∀ t : ℝ≥0, M t = A ∪ S (periodRem T t) '' E₀ := fun t ↦
    hfiber_union (periodRem T t)
  have hM_sub_B₀ : ∀ t : ℝ≥0, M t ⊆ B₀ := fun t ↦ hM_union t ▸ (union_subset hA_sub_B (by
    rintro _ ⟨x, hxE₀, rfl⟩; exact hB_inv.mem_of_mem _ (hE₀_sub_B hxE₀))).trans hB_sub
  have hM_inv : ∀ t s : ℝ≥0, S t '' M s ⊆ M (t + s) := fun t s ↦ by
    rw [hM_union s, hM_union (t + s), image_union, hA.isInvariantSemigroup t]
    obtain ⟨_, hadd_rem⟩ := periodRem_add_eq hT t s
    refine union_subset subset_union_left ?_
    rw [← hS.image_add, ← hadd_rem, add_comm _ (periodRem T (t + s)), hS.image_add]
    exact (image_mono (iter_image_subset_of_image_subset hS hE₀_inv _)).trans subset_union_right
  have hχ_nn : 0 ≤ Real.logb (1 / q) h :=
    (Metric.realUpperBoxDim_nonneg (M 0)).trans (hfiber_dim (periodRem T 0)).2
  exact ⟨M, M₀, E₀, A, isNonAutonomousExponentialAttractor_iff.mpr
    ⟨fun t ↦ ⟨(hE₀_ne.image _).closure, hfiber_comp (periodRem T t)⟩, ⟨T, hT, hM_per⟩, hM_inv,
      ⟨Real.logb (1 / q) h, hχ_nn, fun t ↦ hfiber_dim (periodRem T t)⟩,
      ⟨_, hξ_pos, fun t ↦ hfiber_attr _ hξ_pos hξ_lt (periodRem T t)⟩⟩,
    fun t ↦ ⟨hM_per t, hM_sub_B₀ t⟩, fun t ↦ (hfiber_dim (periodRem T t)).2,
    fun ξ hξ0 hξ1 t ↦ hfiber_attr ξ hξ0 hξ1 (periodRem T t),
    hA, hM₀_disc, rfl, rfl, hM_zero, hA_sub_M₀, hM_zero.symm.subset, hM_sub_B₀ 0, hM_union⟩
end NonAutonomousExponentialAttractor
section ExponentialGlobalAttractorAndWitnesses
/-- A global attractor `A` of `S` is itself an exponential attractor
(`IsExponentialAttractorSemigroup S A`) iff `A` has finite upper box-counting dimension and
exponentially attracts bounded sets at some positive rate `ξ > 0`. -/
theorem IsGlobalAttractorSemigroup.isExponentialAttractorSemigroup_iff
    {𝒯 V : Type*} [Preorder 𝒯] [SMul 𝒯 ℝ] [PseudoMetricSpace V] {S : 𝒯 → V → V} {A : Set V}
    (hA : IsGlobalAttractorSemigroup S A) : IsExponentialAttractorSemigroup S A ↔
      Metric.HasFiniteUpperBoxDim A ∧ ∃ ξ > 0, ExponentiallyAttractsAt S ξ A := by
  rw [Papers.arxiv_2506_10388.isExponentialAttractorSemigroup_iff]
  exact ⟨fun h ↦ ⟨h.2.2.2.1, h.2.2.2.2⟩, fun ⟨hdim, hrate⟩ ↦
    ⟨hA.nonempty, hA.isCompact, hA.isInvariantSemigroup.isPositivelyInvariant, hdim, hrate⟩⟩
/-- Any global attractor `A` of finite upper box-counting dimension that exponentially attracts
bounded sets at rate `ξ > 0` is an exponential attractor (`IsExponentialAttractorSemigroup S A`). -/
theorem IsGlobalAttractorSemigroup.isExponentialAttractorSemigroup_of_hasFiniteUpperBoxDim
    {𝒯 V : Type*} [Preorder 𝒯] [SMul 𝒯 ℝ] [PseudoMetricSpace V] {S : 𝒯 → V → V} {A : Set V}
    (hA : IsGlobalAttractorSemigroup S A) (hdim : Metric.HasFiniteUpperBoxDim A) {ξ : ℝ}
    (hξ : 0 < ξ) (hattr : ExponentiallyAttractsAt S ξ A) : IsExponentialAttractorSemigroup S A :=
  hA.isExponentialAttractorSemigroup_iff.mpr ⟨hdim, ξ, hξ, hattr⟩
/-- If `A` is a global attractor of `S` and `S` is quasi-stable on `A` at time `T` with respect to
`p : Seminorm 𝕜 Z` and `(η, κ)`, then `A` has finite upper box-counting dimension bounded by
`Real.logb (1 / (η + σ)) (seminormUnitBallCapacity p (σ / (2 * κ)))` for every `σ ∈ (0, 1 - η)`. -/
theorem IsGlobalAttractorSemigroup.hasFiniteUpperBoxDim_of_isQuasiStableOn
    {𝒯 V : Type*} [AddMonoid 𝒯] [Preorder 𝒯] [PseudoMetricSpace V] {𝕜 : Type*} [RCLike 𝕜]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {S : 𝒯 → V → V} (hS : IsTimeSemigroup S)
    {A : Set V} (hA : IsGlobalAttractorSemigroup S A) {T : 𝒯} {p : Seminorm 𝕜 Z} {η κ : ℝ}
    (hqs : IsQuasiStableOn S A T p η κ) {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 (1 - η)) :
    Metric.HasFiniteUpperBoxDim A ∧ Metric.realUpperBoxDim A ≤
      Real.logb (1 / (η + σ)) (seminormUnitBallCapacity p (σ / (2 * κ))) := by
  have hcov := hasIteratedBallCover_of_isQuasiStableOn hS hA.nonempty hA.isCompact.isBounded
    (hA.isInvariantSemigroup T).subset hqs hσ
  refine hasFiniteUpperBoxDim_and_realUpperBoxDim_le_of_internalOpenCoveringNumber_geom_zero
    (k₀ := 0) hcov.pos_a zero_lt_one hcov.q_mem_Ioo hcov.one_le_h fun k _ ↦ ?_
  have h1 := hcov.bound (Nat.zero_le k); rw [hA.isInvariantSemigroup (k • T)] at h1
  have hsq : 1 ≤ ((k : ℝ) - (0 : ℝ) + 1) ^ 2 := (by ring : (1 : ℝ) = 1 ^ 2).trans_le
    (pow_le_pow_left₀ zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) k]) 2)
  exact h1.trans (ENNReal.ofReal_le_ofReal (by
    simpa [one_mul] using
      mul_le_mul_of_nonneg_right hsq (pow_nonneg (zero_le_one.trans hcov.one_le_h) k)))
/-- If `A` is a global attractor of `S` that exponentially attracts bounded sets at rate `ξ > 0`
and `S` is quasi-stable on `A` at some time `T`, then `IsExponentialAttractorSemigroup S A`. -/
theorem IsGlobalAttractorSemigroup.isExponentialAttractorSemigroup_of_isQuasiStableOn
    {𝒯 V : Type*} [AddMonoid 𝒯] [Preorder 𝒯] [SMul 𝒯 ℝ] [PseudoMetricSpace V]
    {𝕜 : Type*} [RCLike 𝕜] {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    {S : 𝒯 → V → V} (hS : IsTimeSemigroup S) {A : Set V} (hA : IsGlobalAttractorSemigroup S A)
    {T : 𝒯} {p : Seminorm 𝕜 Z} {η κ : ℝ} (hqs : IsQuasiStableOn S A T p η κ) {ξ : ℝ} (hξ : 0 < ξ)
    (hattr : ExponentiallyAttractsAt S ξ A) : IsExponentialAttractorSemigroup S A :=
  hA.isExponentialAttractorSemigroup_of_hasFiniteUpperBoxDim
    (hA.hasFiniteUpperBoxDim_of_isQuasiStableOn hS hqs
      ⟨half_pos (sub_pos.mpr hqs.eta_lt_one), half_lt_self (sub_pos.mpr hqs.eta_lt_one)⟩).1 hξ hattr
/-- Positive `[Nontrivial]` witness for `IsExponentialAttractorSemigroup` and
`IsNonAutonomousExponentialAttractor` via `expContractionFlow γ` (`γ > 0`) on `[Nontrivial X]`. -/
theorem exists_isExponentialAttractorSemigroup_expContractionFlow
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X] {γ : ℝ} (hγ : 0 < γ) :
    ∃ x : X, expContractionFlow γ 1 x ≠ x ∧
      IsExponentialAttractorSemigroup (fun t : ℝ≥0 ↦ expContractionFlow (E := X) γ t) {0} ∧
      IsNonAutonomousExponentialAttractor (fun t : ℝ≥0 ↦ expContractionFlow (E := X) γ t)
        (fun _ ↦ {0}) := by
  rcases exists_ne (0 : X) with ⟨x, hx⟩
  have hmove : expContractionFlow γ 1 x ≠ x := fun heq ↦ by
    rw [expContractionFlow_apply, mul_one] at heq
    have hsub : (Real.exp (-γ) - 1) • x = 0 := by rw [sub_smul, one_smul, heq, sub_self]
    exact hx ((smul_eq_zero.mp hsub).resolve_left
      (sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hγ)).ne))
  have hM₀ := IsExponentialAttractor.isExponentialAttractorSemigroup_nnreal
    (isExponentialAttractor_singleton_zero_expContractionFlow (E := X) hγ)
  exact ⟨x, hmove, hM₀, hM₀.isNonAutonomousExponentialAttractor_const⟩
/-- Positive genuinely time-periodic (non-constant) witness for
`IsNonAutonomousExponentialAttractor`: `M t = [0, exp (-(t mod 1))]` in `ℝ` satisfies
`M (1 / 2) ≠ M 0`, `realUpperBoxDim (M 0) = 1`, and `IsNonAutonomousExponentialAttractor`. -/
theorem exists_isNonAutonomousExponentialAttractor_nonconst :
    ∃ M : ℝ≥0 → Set ℝ, M (1 / 2) ≠ M 0 ∧ Metric.realUpperBoxDim (M 0) = 1 ∧
      IsNonAutonomousExponentialAttractor (fun t : ℝ≥0 ↦ expContractionFlow (E := ℝ) 1 t) M := by
  let M : ℝ≥0 → Set ℝ := fun t ↦ Set.Icc 0 (Real.exp (-((periodRem 1 t : ℝ≥0) : ℝ)))
  have hM0 : M 0 = Set.Icc 0 1 := by
    dsimp [M]; rw [periodRem_zero zero_lt_one, NNReal.coe_zero, neg_zero, Real.exp_zero]
  have hne_half : M (1 / 2) ≠ M 0 := fun heq ↦ by
    have hrem : periodRem 1 (1 / 2 : ℝ≥0) = 1 / 2 :=
      (periodRem_eq_of_eq_nsmul_add zero_lt_one 0 (by simp) (by norm_num)).2
    have h1 : (1 : ℝ) ∈ M (1 / 2) := by rw [heq, hM0]; exact ⟨zero_le_one, le_rfl⟩
    dsimp [M] at h1; rw [hrem] at h1
    linarith [h1.2, Real.exp_lt_one_iff.mpr (by push_cast; norm_num : -(((1 / 2 : ℝ≥0) : ℝ)) < 0)]
  rcases (IsExponentialAttractor.isExponentialAttractorSemigroup_nnreal
    (isExponentialAttractor_singleton_zero_expContractionFlow (E := ℝ) zero_lt_one)).exists_rate
    with ⟨ξ, hξ, hattr₀⟩
  refine ⟨M, hne_half, hM0.symm ▸ Metric.realUpperBoxDim_Icc zero_lt_one,
    isNonAutonomousExponentialAttractor_iff.mpr
      ⟨fun _ ↦ ⟨⟨0, le_rfl, (Real.exp_pos _).le⟩, isCompact_Icc⟩,
       ⟨1, zero_lt_one, fun t ↦ by dsimp [M]; rw [periodRem_add_period zero_lt_one t]⟩,
       fun t s ↦ ?_,
       ⟨1, zero_le_one, fun _ ↦ ⟨Metric.hasFiniteUpperBoxDim_Icc _ _,
         Metric.realUpperBoxDim_Icc_le_one _ _⟩⟩,
       ⟨ξ, hξ, fun _ ↦ hattr₀.mono_right (singleton_subset_iff.mpr ⟨le_rfl, (Real.exp_pos _).le⟩)⟩⟩⟩
  rintro _ ⟨x, hx, rfl⟩; rw [expContractionFlow_apply, neg_mul, one_mul, smul_eq_mul]
  obtain ⟨_, hadd_rem⟩ := periodRem_add_eq (zero_lt_one : (0 : ℝ≥0) < 1) t s
  have hrem_coe : ((periodRem 1 (t + s) : ℝ≥0) : ℝ) ≤ (t : ℝ) + (periodRem 1 s : ℝ) := by
    exact_mod_cast le_add_self.trans_eq hadd_rem
  exact ⟨mul_nonneg (Real.exp_pos _).le hx.1, (mul_le_mul_of_nonneg_left hx.2 (Real.exp_pos _).le)
    |>.trans ((by rw [← Real.exp_add]; ring_nf :
      Real.exp (-(t : ℝ)) * Real.exp (-((periodRem 1 s : ℝ≥0) : ℝ)) =
        Real.exp (-((t : ℝ) + (periodRem 1 s : ℝ)))).trans_le
      (Real.exp_le_exp.mpr (neg_le_neg hrem_coe)))⟩
/-- Negative `[Nontrivial]` witness: under `expContractionFlow 0` on `[Nontrivial X]`, `{0}` is
neither a classical nor a constant non-autonomous exponential attractor. -/
theorem not_isExponentialAttractorSemigroup_expContractionFlow_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X] :
    ¬ IsExponentialAttractorSemigroup (fun t : ℝ≥0 ↦ expContractionFlow (E := X) 0 t) {0} ∧
      ¬ IsNonAutonomousExponentialAttractor (fun t : ℝ≥0 ↦ expContractionFlow (E := X) 0 t)
        (fun _ ↦ {0}) := by
  have hbdd : ∀ D : Set X, IsBounded D → ∀ R ≥ 0,
      IsBounded (⋃ t ∈ Set.Icc (0 : ℝ) R, expContractionFlow 0 t '' D) := fun D hD _ _ ↦
    hD.subset (by
      rintro _ ⟨_, ⟨t, rfl⟩, _, ⟨_, rfl⟩, x, hxD, rfl⟩; simpa [expContractionFlow_apply] using hxD)
  have hnot : ¬ IsExponentialAttractorSemigroup
      (fun t : ℝ≥0 ↦ expContractionFlow (E := X) 0 t) {0} := fun h ↦
    not_isExponentialAttractor_singleton_zero_expContractionFlow_zero
      ((isExponentialAttractorSemigroup_nnreal_iff_isExponentialAttractor hbdd).mp h)
  exact ⟨hnot, fun h ↦ hnot (isNonAutonomousExponentialAttractor_const_iff.mp h)⟩
/-- Infinite-dimensional negative witness on `ℓ^∞(ℕ, ℝ)`: `closedBall 0 1` is not a classical
exponential attractor even for `expContractionFlow 1`. -/
theorem not_isExponentialAttractorSemigroup_closedBall_lp_top :
    ¬ IsExponentialAttractorSemigroup
      (fun t : ℝ≥0 ↦ expContractionFlow (E := lp (fun _ : ℕ ↦ ℝ) ⊤) 1 t) (Metric.closedBall 0 1) :=
  fun h ↦ Metric.not_hasFiniteUpperBoxDim_closedBall_lp_top h.hasFiniteUpperBoxDim
/-- Infinite-dimensional impossibility witness on `ℓ^∞(ℕ, ℝ)`: the identity semigroup on
`lp (fun _ : ℕ ↦ ℝ) ⊤` admits neither a classical nor a non-autonomous exponential attractor. -/
theorem not_exists_isExponentialAttractorSemigroup_id_lp_top :
    (¬ ∃ M₀ : Set (lp (fun _ : ℕ ↦ ℝ) ⊤),
        IsExponentialAttractorSemigroup (fun (_ : ℝ≥0) x ↦ x) M₀) ∧
      ¬ ∃ M : ℝ≥0 → Set (lp (fun _ : ℕ ↦ ℝ) ⊤),
        IsNonAutonomousExponentialAttractor (fun (_ : ℝ≥0) x ↦ x) M := by
  have hna : ¬ ∃ M : ℝ≥0 → Set (lp (fun _ : ℕ ↦ ℝ) ⊤),
      IsNonAutonomousExponentialAttractor (fun (_ : ℝ≥0) x ↦ x) M := by
    rintro ⟨M, hM⟩; rcases hM.exists_rate with ⟨ξ, hξ, hattr⟩
    let B : Set (lp (fun _ : ℕ ↦ ℝ) ⊤) := Metric.closedBall 0 1
    have hlim : Tendsto (fun _ : ℝ≥0 ↦ Metric.hausdorffESemidist B (M 0)) atTop (𝓝 0) := by
      simpa using attractsBoundedSets_iff.mp ((hattr 0).attractsBoundedSets hξ.le) B
        Metric.isBounded_closedBall
    exact Metric.not_hasFiniteUpperBoxDim_closedBall_lp_top ((hM.hasFiniteUpperBoxDim 0).mono
      ((hM.isCompact 0).isClosed.hausdorffESemidist_eq_zero_iff.mp
        (tendsto_nhds_unique tendsto_const_nhds hlim)))
  exact ⟨fun ⟨M₀, hM₀⟩ ↦ hna ⟨fun _ ↦ M₀, hM₀.isNonAutonomousExponentialAttractor_const⟩, hna⟩
end ExponentialGlobalAttractorAndWitnesses
end Papers.arxiv_2506_10388
