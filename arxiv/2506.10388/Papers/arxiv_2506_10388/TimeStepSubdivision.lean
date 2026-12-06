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

public import Papers.arxiv_2506_10388.DiscreteCriteria

/-!
# Quantitative Time-Step Subdivision and Discrete-Time Equivalence

This module formalizes Theorem 2.10, Remark 2.11, and the
discrete-time (`𝒯 = ℕ`) equivalence of R. Czaja and S. Sonner, *A panoramic view of exponential
attractors* (arXiv:2506.10388), Section 2 (lines 527–599), together with non-vacuity and
threshold-sharpness witnesses for `Papers.arxiv_2506_10388.HasIteratedBallCover`:
1. Quantitative time-step subdivision `M₁ = ⋃ l < N, S (l • T₀) '' M₀` from `N • T₀` to `T₀`
   preserving upper box-counting dimension and attraction-rate bounds
   (`exists_isDiscreteExponentialAttractor_subdivision_of_hasIteratedBallCover`,
   `exists_isDiscreteExponentialAttractor_div_nat_of_hasIteratedBallCover`).
2. Qualitative `N • T₀ ↔ T₀` and `T ↔ T / N` subdivision equivalences
   (`exists_isDiscreteExponentialAttractor_nsmul_iff`,
   `exists_isDiscreteExponentialAttractor_div_nat_iff`).
3. Discrete-time (`𝒯 = ℕ`) `1`-step exponential attractors and `k`-step equivalence
   (`isDiscreteExponentialAttractor_one_iff_isExponentialAttractorSemigroup`,
   `exists_isDiscreteExponentialAttractor_nat_iff`).
4. Positive and negative witnesses for `HasIteratedBallCover` (`hasIteratedBallCover_const`,
   `not_hasIteratedBallCover_of_b_lt_one`).

## Main declarations

* `exists_isDiscreteExponentialAttractor_subdivision_of_hasIteratedBallCover`: Theorem 2.10
  quantitative time-step subdivision from `N • T₀` to `T₀`.
* `exists_isDiscreteExponentialAttractor_div_nat_of_hasIteratedBallCover`: continuous-time `T / N`
  quantitative time-step subdivision.
* `exists_isDiscreteExponentialAttractor_nsmul_iff`,
  `exists_isDiscreteExponentialAttractor_div_nat_iff`: qualitative time-step subdivision
  equivalences.
* `isDiscreteExponentialAttractor_one_iff_isExponentialAttractorSemigroup`,
  `exists_isDiscreteExponentialAttractor_nat_iff`: Remark 2.11 discrete-time (`ℕ`) equivalence.
* `Papers.arxiv_2506_10388.hasIteratedBallCover_const`,
  `Papers.arxiv_2506_10388.not_hasIteratedBallCover_of_b_lt_one`: positive and negative witnesses
  for `HasIteratedBallCover`.

## Source correspondence

* `Czaja-Sonner.tex`, Section 2 (Theorem 2.10
  `\label{thm:SMALLEXPATTR}`
  and Remark 2.11, lines 527–599).

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Topology Bornology Dynamics.Semigroup
open scoped NNReal ENNReal

namespace Papers.arxiv_2506_10388

private lemma rate_half_spec {𝒯 : Type*} [Semiring 𝒯] [Preorder 𝒯] [Module 𝒯 ℝ]
    [SMulPosStrictMono 𝒯 ℝ] {T : 𝒯} (hT : 0 < T) {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    0 < (-(Real.log q) / (T • (1 : ℝ))) / 2 ∧
      (-(Real.log q) / (T • (1 : ℝ))) / 2 < -(Real.log q) / (T • (1 : ℝ)) := by
  have hT_real : 0 < T • (1 : ℝ) := by
    simpa [zero_smul] using smul_lt_smul_of_pos_right hT (zero_lt_one : (0 : ℝ) < 1)
  have hpos : 0 < -(Real.log q) / (T • (1 : ℝ)) :=
    div_pos (neg_pos.mpr (Real.log_neg hq.1 hq.2)) hT_real
  exact ⟨half_pos hpos, half_lt_self hpos⟩

/-! ### Time-step subdivision and discrete-time equivalence -/

section SmallTimeStepAndDiscreteTime

/-- **Quantitative time-step subdivision from `N • T0` to `T0`**: on a complete metric space `V`, if
`S` is an asymptotically closed semigroup, `0 < T0`, `0 < N`, and `B₀` is a nonempty bounded
absorbing set satisfying `HasIteratedBallCover S (N • T0) B₀ k₀ a b q h`, then there exist an
`(N • T0)`-discrete exponential attractor `M₀ = A ∪ E₀ = closure E₀ ⊆ B₀` and a `T0`-discrete
exponential attractor `M₁ = A ∪ E₁ = closure E₁ = ⋃ l ∈ Finset.range N, S (l • T0) '' M₀ ⊆ B₀`
(with countable `E₀, E₁ ⊆ B₀` and global attractor `A = omegaLimit atTop S M₀`) that share the
same upper box-counting dimension bound `Real.logb (1 / q) h` and the same exponential attraction
rate interval `ξ ∈ (0, -(Real.log q) / ((N • T0) • 1))`. -/
theorem exists_isDiscreteExponentialAttractor_subdivision_of_hasIteratedBallCover {𝒯 V : Type*}
    [Semiring 𝒯] [LinearOrder 𝒯] [IsOrderedCancelAddMonoid 𝒯] [CanonicallyOrderedAdd 𝒯]
    [Sub 𝒯] [OrderedSub 𝒯] [Archimedean 𝒯] [Module 𝒯 ℝ] [SMulPosMono 𝒯 ℝ]
    [SMulPosStrictMono 𝒯 ℝ] [MetricSpace V] [CompleteSpace V] {S : 𝒯 → V → V}
    (hS : IsTimeSemigroup S) (hcl : IsAsymptoticallyClosed S) {T0 : 𝒯} (hT0 : 0 < T0)
    {N : ℕ} (hN : 0 < N) {B₀ : Set V} (hB₀_ne : B₀.Nonempty) (hB₀_bdd : IsBounded B₀)
    (hB₀_abs : IsAbsorbingSemigroup S B₀)
    {k₀ : ℕ} {a b q h : ℝ} (hcov : HasIteratedBallCover S (N • T0) B₀ k₀ a b q h) :
    ∃ M₀ M₁ E₀ E₁ A : Set V,
      IsDiscreteExponentialAttractor S (N • T0) M₀ ∧
      IsDiscreteExponentialAttractor S T0 M₁ ∧
      IsGlobalAttractorSemigroup S A ∧
      E₀.Countable ∧ E₁.Countable ∧ E₀ ⊆ B₀ ∧ E₁ ⊆ B₀ ∧
      A ⊆ M₀ ∧ M₀ ⊆ M₁ ∧ M₁ ⊆ B₀ ∧
      M₀ = A ∪ E₀ ∧ M₀ = closure E₀ ∧ A = omegaLimit atTop S M₀ ∧
      E₁ = (⋃ l ∈ Finset.range N, S (l • T0) '' E₀) ∧
      M₁ = A ∪ E₁ ∧ M₁ = closure E₁ ∧
      M₁ = (⋃ l ∈ Finset.range N, S (l • T0) '' M₀) ∧
      Metric.realUpperBoxDim M₀ ≤ Real.logb (1 / q) h ∧
      Metric.realUpperBoxDim M₁ ≤ Real.logb (1 / q) h ∧
      Metric.realUpperBoxDim A ≤ Real.logb (1 / q) h ∧
      ∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log q) / ((N • T0) • (1 : ℝ)) →
        ExponentiallyAttractsAt S ξ M₀ ∧ ExponentiallyAttractsAt S ξ M₁ := by
  classical
  have hNT0 : 0 < N • T0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    rw [succ_nsmul']; exact add_pos_of_pos_of_nonneg hT0 (zero_le : 0 ≤ m • T0)
  obtain ⟨B, hB_sub, hB_ne, hB_bdd, hB_inv, hB_abs, hB_cov⟩ :=
    exists_isPositivelyInvariant_of_hasIteratedBallCover hS hB₀_ne hB₀_bdd hB₀_abs hcov
  obtain ⟨E₀, hE₀_sub_B, hE₀_ne, hE₀_count, hE₀_tb, hE₀_inv, hE₀_dim, hE₀_dim_le,
    ⟨Q, hE₀_eq, hQ_prop⟩, _, hE₀_attr⟩ :=
    exists_countable_core_of_hasIteratedBallCover hS hNT0 hB_ne hB_inv hB_abs hB_cov
  have hQ_sub : ∀ k ≥ k₀, (Q k : Set V) ⊆ S (k • (N • T0)) '' B := fun k hk ↦ (hQ_prop k hk).1
  have hQ_card : ∀ k ≥ k₀, ((Q k).card : ℝ) ≤ b * ((k : ℝ) - (k₀ : ℝ) + 1) * h ^ k :=
    fun k hk ↦ (hQ_prop k hk).2
  let M₀ : Set V := closure E₀
  have hM₀_comp : IsCompact M₀ :=
    (totallyBounded_closure.mpr hE₀_tb).isCompact_of_isComplete isClosed_closure.isComplete
  have hq := hcov.q_mem_Ioo
  obtain ⟨hξ_pos, hξ_lt⟩ := rate_half_spec hNT0 hq
  have hM₀_attr : ∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log q) / ((N • T0) • (1 : ℝ)) →
      ExponentiallyAttractsAt S ξ M₀ := fun ξ hξ0 hξ1 ↦
    (hE₀_attr ξ hξ0 hξ1).mono_right subset_closure
  have hA : IsGlobalAttractorSemigroup S (omegaLimit atTop S M₀) :=
    isGlobalAttractorSemigroup_omegaLimit_of_isCompact_attractsBoundedSets hS hcl hE₀_ne.closure
      hM₀_comp ((hM₀_attr _ hξ_pos hξ_lt).attractsBoundedSets hξ_pos.le)
  let A : Set V := omegaLimit atTop S M₀
  have hA_sub_M₀ : A ⊆ M₀ := hA.subset_of_isCompact_attractsBoundedSets hM₀_comp
    ((hM₀_attr _ hξ_pos hξ_lt).attractsBoundedSets hξ_pos.le)
  have hA_sub_B : A ⊆ B := hA.subset_of_isAbsorbingSemigroup hB_abs
  obtain ⟨hA_dim, hA_dim_le⟩ := globalAttractor_upperBoxDim_le_of_cover hA hA_sub_B hB_cov
  have hM₀_eq_union : M₀ = A ∪ E₀ := by
    have hcl := closure_union_subset_of_finite_blocks hNT0 hA hB_bdd hQ_sub (by rwa [← hE₀_eq])
    rwa [← hE₀_eq] at hcl
  have hM₀_inv : S (N • T0) '' M₀ ⊆ M₀ := by
    rw [hM₀_eq_union, image_union, hA.isInvariantSemigroup (N • T0)]
    exact union_subset subset_union_left (hE₀_inv.trans subset_union_right)
  have hM₀_dim : Metric.HasFiniteUpperBoxDim M₀ ∧
      Metric.realUpperBoxDim M₀ ≤ Real.logb (1 / q) h := by
    have hd := hasFiniteUpperBoxDim_union_and_realUpperBoxDim_le hA_dim hE₀_dim hA_dim_le hE₀_dim_le
    rwa [← hM₀_eq_union] at hd
  let E₁ : Set V := ⋃ l ∈ Finset.range N, S (l • T0) '' E₀
  have hE₁_count : E₁.Countable :=
    (Finset.countable_toSet _).biUnion fun l _ ↦ hE₀_count.image (S (l • T0))
  have hE₁_sub_B : E₁ ⊆ B := fun _ hy ↦
    let ⟨l, _, z, hzE₀, hzy⟩ := mem_iUnion₂.mp hy
    hzy ▸ hB_inv.mem_of_mem (l • T0) (hE₀_sub_B hzE₀)
  let Q₁ : ℕ → Finset V := fun k ↦ (Finset.range N).biUnion fun l ↦ (Q k).image (S (l • T0))
  have hE₁_eq : E₁ = ⋃ k ≥ k₀, (Q₁ k : Set V) := by
    ext y; simp only [E₁, Q₁, Finset.coe_biUnion, Finset.coe_image, mem_iUnion, mem_image,
      Finset.mem_coe, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨l, hl, x, hxE₀, rfl⟩
      rw [hE₀_eq] at hxE₀; rcases mem_iUnion₂.mp hxE₀ with ⟨k, hk, hxQ⟩
      exact ⟨k, hk, l, hl, x, hxQ, rfl⟩
    · rintro ⟨k, hk, l, hl, x, hxQ, rfl⟩
      exact ⟨l, hl, x, by rw [hE₀_eq]; exact mem_iUnion₂.mpr ⟨k, hk, hxQ⟩, rfl⟩
  have hQ₁_sub : ∀ k ≥ k₀, (Q₁ k : Set V) ⊆ S (k • (N • T0)) '' B := fun k hk y hy ↦ by
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hy) with ⟨l, _, hy_img⟩
    rcases Finset.mem_image.mp hy_img with ⟨x, hxQ, rfl⟩
    rcases hQ_sub k hk hxQ with ⟨z, hzB, hzx⟩
    rw [← hzx, ← hS.map_add, add_comm (l • T0), hS.map_add]
    exact ⟨S (l • T0) z, hB_inv.mem_of_mem (l • T0) hzB, rfl⟩
  have hQ₁_card : ∀ k ≥ k₀, ((Q₁ k).card : ℝ) ≤
      ((N : ℝ) * b) * ((k : ℝ) - (k₀ : ℝ) + 1) * h ^ k := fun k hk ↦ by
    calc ((Q₁ k).card : ℝ)
      _ ≤ ∑ _l ∈ Finset.range N, (((Q k).image (S (_l • T0))).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _l ∈ Finset.range N, ((Q k).card : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ by exact_mod_cast Finset.card_image_le
      _ = (N : ℝ) * ((Q k).card : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((N : ℝ) * b) * ((k : ℝ) - (k₀ : ℝ) + 1) * h ^ k :=
          (mul_le_mul_of_nonneg_left (hQ_card k hk) (Nat.cast_nonneg N)).trans_eq (by ring)
  have hE₁_cov : ∀ k ≥ k₀, (Metric.internalOpenCoveringNumber E₁ (4 * a * q ^ k) : ℝ≥0∞) ≤
      ENNReal.ofReal (2 * ((N : ℝ) * b) * ((k : ℝ) - (k₀ : ℝ) + 1) ^ 2 * h ^ k) := fun k hk ↦ by
    let Ffin : Finset V := (Finset.Icc k₀ k).biUnion Q₁
    have hF_sub : (Ffin : Set V) ⊆ E₁ := fun y hy ↦ by
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hy) with ⟨l, hl, hyQ⟩
      rw [hE₁_eq]; exact mem_iUnion₂.mpr ⟨l, (Finset.mem_Icc.mp hl).1, hyQ⟩
    have hE₁_split : E₁ ⊆ (Ffin : Set V) ∪ (S (k • (N • T0)) '' B ∩ E₁) := fun y hy ↦ by
      rw [hE₁_eq] at hy; rcases mem_iUnion₂.mp hy with ⟨l, hl, hyQ⟩
      rcases le_or_gt l k with hlk | hkl
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨l, Finset.mem_Icc.mpr ⟨hl, hlk⟩, hyQ⟩))
      · refine Or.inr ⟨?_, by rw [hE₁_eq]; exact mem_iUnion₂.mpr ⟨l, hl, hyQ⟩⟩
        rcases hQ₁_sub l hl hyQ with ⟨x, hxB, rfl⟩; rcases Nat.le.dest hkl.le with ⟨d, hd⟩
        rw [← hd, add_nsmul, hS.map_add]
        exact ⟨S (d • (N • T0)) x, hB_inv.mem_of_mem (d • (N • T0)) hxB, rfl⟩
    have hS_cov : (Metric.internalOpenCoveringNumber (S (k • (N • T0)) '' B ∩ E₁)
        (4 * a * q ^ k) : ℝ≥0∞) ≤ ENNReal.ofReal (b * h ^ k) := by
      have hsub_cov : Metric.internalOpenCoveringNumber (S (k • (N • T0)) '' B ∩ E₁)
          (4 * a * q ^ k) ≤
          Metric.internalOpenCoveringNumber (S (k • (N • T0)) '' B) (2 * a * q ^ k) := by
        simpa [show 4 * a * q ^ k / 2 = 2 * a * q ^ k by ring] using
          Metric.internalOpenCoveringNumber_mono_set_half (ρ := 4 * a * q ^ k) inter_subset_left
      exact (ENat.toENNReal_mono hsub_cov).trans (hB_cov.bound hk)
    have hB_nn : 0 ≤ b * h ^ k :=
      mul_nonneg hcov.pos_b.le (pow_nonneg (zero_le_one.trans hcov.one_le_h) k)
    rcases (coe_internalOpenCoveringNumber_le_ofReal_iff hB_nn).mp hS_cov with
      ⟨Z, hZ_sub, hZ_cov, hZ_card⟩
    have hpos_r : 0 < 4 * a * q ^ k := mul_pos (mul_pos (by norm_num) hcov.pos_a) (pow_pos hq.1 k)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h_nb_nn : 0 ≤ (N : ℝ) * b := mul_nonneg (Nat.cast_nonneg N) hcov.pos_b.le
    have hF_card : (Ffin.card : ℝ) ≤ (N : ℝ) * b * ((k : ℝ) - (k₀ : ℝ) + 1) ^ 2 * h ^ k := by
      have hk0 : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      calc (Ffin.card : ℝ)
        _ ≤ ∑ l ∈ Finset.Icc k₀ k, ((Q₁ l).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ l ∈ Finset.Icc k₀ k, ((N : ℝ) * b) * ((l : ℝ) - (k₀ : ℝ) + 1) * h ^ l :=
            Finset.sum_le_sum fun l hl ↦ hQ₁_card l (Finset.mem_Icc.mp hl).1
        _ ≤ ∑ _l ∈ Finset.Icc k₀ k, ((N : ℝ) * b) * ((k : ℝ) - (k₀ : ℝ) + 1) * h ^ k :=
            Finset.sum_le_sum fun l hl ↦ by
              rcases Finset.mem_Icc.mp hl with ⟨hl1, hl2⟩
              have hl2r : (l : ℝ) ≤ (k : ℝ) := by exact_mod_cast hl2
              exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) h_nb_nn)
                (pow_le_pow_right₀ hcov.one_le_h hl2)
                (pow_nonneg (zero_le_one.trans hcov.one_le_h) l)
                (mul_nonneg h_nb_nn (by linarith))
        _ = (N : ℝ) * b * ((k : ℝ) - (k₀ : ℝ) + 1) ^ 2 * h ^ k := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have hk1 : k₀ ≤ k + 1 := hk.trans (Nat.le_succ k); push_cast [hk1]; ring
    have h_bound_nn : 0 ≤ 2 * ((N : ℝ) * b) * ((k : ℝ) - (k₀ : ℝ) + 1) ^ 2 * h ^ k :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two h_nb_nn) (sq_nonneg _))
        (pow_nonneg (zero_le_one.trans hcov.one_le_h) k)
    refine (coe_internalOpenCoveringNumber_le_ofReal_iff h_bound_nn).mpr
      ⟨Ffin ∪ Z, ?_, fun y hy ↦ ?_, ?_⟩
    · rw [Finset.coe_union]; exact union_subset hF_sub (hZ_sub.trans inter_subset_right)
    · rcases hE₁_split hy with hyF | hyS
      · exact mem_iUnion₂.mpr ⟨y, Finset.mem_union_left _ (Finset.mem_coe.mp hyF),
          Metric.mem_ball_self hpos_r⟩
      · rcases mem_iUnion₂.mp (hZ_cov hyS) with ⟨z, hzZ, hyz⟩
        exact mem_iUnion₂.mpr ⟨z, Finset.mem_union_right _ hzZ, hyz⟩
    · have hk0 : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hsq : 1 ≤ ((k : ℝ) - (k₀ : ℝ) + 1) ^ 2 := by nlinarith
      have hZ_le : (Z.card : ℝ) ≤ (N : ℝ) * b * ((k : ℝ) - (k₀ : ℝ) + 1) ^ 2 * h ^ k :=
        hZ_card.trans ((by ring : b * h ^ k = 1 * b * 1 * h ^ k).trans_le
          (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hN1 hcov.pos_b.le)
            hsq zero_le_one h_nb_nn) (pow_nonneg (zero_le_one.trans hcov.one_le_h) k)))
      exact (show ((Ffin ∪ Z).card : ℝ) ≤ (Ffin.card : ℝ) + (Z.card : ℝ) by
        exact_mod_cast Finset.card_union_le Ffin Z).trans (by linarith)
  obtain ⟨hE₁_dim, hE₁_dim_le⟩ :=
    hasFiniteUpperBoxDim_and_realUpperBoxDim_le_of_internalOpenCoveringNumber_geom_zero
      (mul_pos (by norm_num) hcov.pos_a)
      (mul_pos zero_lt_two (mul_pos (Nat.cast_pos.mpr hN) hcov.pos_b)) hq hcov.one_le_h hE₁_cov
  have hE₀_sub_E₁ : E₀ ⊆ E₁ := fun y hy ↦
    mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr hN, y, hy, by simp [hS.map_zero]⟩
  let M₁ : Set V := closure E₁
  have hM₀_sub_M₁ : M₀ ⊆ M₁ := closure_mono hE₀_sub_E₁
  have hM₁_comp : IsCompact M₁ :=
    (totallyBounded_closure.mpr hE₁_dim.totallyBounded).isCompact_of_isComplete
      isClosed_closure.isComplete
  have hM₁_ne : M₁.Nonempty := (hE₀_ne.mono hE₀_sub_E₁).closure
  have hM₁_attr : ∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log q) / ((N • T0) • (1 : ℝ)) →
      ExponentiallyAttractsAt S ξ M₁ := fun ξ hξ0 hξ1 ↦ (hM₀_attr ξ hξ0 hξ1).mono_right hM₀_sub_M₁
  have hA_sub_M₁ : A ⊆ closure E₁ := hA_sub_M₀.trans hM₀_sub_M₁
  have hM₁_eq_union : M₁ = A ∪ E₁ := by
    have hcl := closure_union_subset_of_finite_blocks hNT0 hA hB_bdd hQ₁_sub
      (by rwa [hE₁_eq] at hA_sub_M₁)
    rwa [← hE₁_eq] at hcl
  have hM₁_sub_B : M₁ ⊆ B := hM₁_eq_union ▸ union_subset hA_sub_B hE₁_sub_B
  have hM₁_eq_biUnion : M₁ = ⋃ l ∈ Finset.range N, S (l • T0) '' M₀ := by
    rw [hM₁_eq_union]; ext y
    simp only [E₁, mem_union, mem_iUnion, exists_prop, Finset.mem_range]
    exact ⟨fun h ↦ h.elim
        (fun hyA ↦ ⟨0, hN, by rw [zero_smul, hS.image_zero, hM₀_eq_union]; exact Or.inl hyA⟩)
        (fun ⟨l, hl, hyE⟩ ↦ ⟨l, hl, by rw [hM₀_eq_union, image_union]; exact Or.inr hyE⟩),
      fun ⟨l, hl, hy⟩ ↦ by
        rw [hM₀_eq_union, image_union, hA.isInvariantSemigroup (l • T0)] at hy
        exact hy.imp id fun hyE ↦ ⟨l, hl, hyE⟩⟩
  have hM₁_inv : S T0 '' M₁ ⊆ M₁ := by
    rw [hM₁_eq_union]; rintro _ ⟨y, hyA | hyE₁, rfl⟩
    · left; have hinvA : S T0 '' A = A := hA.isInvariantSemigroup T0
      rw [← hinvA]; exact ⟨y, hyA, rfl⟩
    · rcases mem_iUnion₂.mp hyE₁ with ⟨l, hl, z, hzE₀, rfl⟩
      rw [Finset.mem_range] at hl; rw [← hS.map_add]
      by_cases hlt : l + 1 < N
      · exact Or.inr (mem_iUnion₂.mpr ⟨l + 1, Finset.mem_range.mpr hlt, z, hzE₀,
          by rw [add_nsmul, one_nsmul, add_comm (l • T0) T0]⟩)
      · have hle : l + 1 = N := by omega
        exact Or.inr (mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr hN, S (N • T0) z,
          hE₀_inv ⟨z, hzE₀, rfl⟩,
          by rw [zero_smul, hS.map_zero, ← hle, add_nsmul, one_nsmul, add_comm (l • T0) T0]⟩)
  have hM₁_dim : Metric.HasFiniteUpperBoxDim M₁ ∧
      Metric.realUpperBoxDim M₁ ≤ Real.logb (1 / q) h := by
    have hd := hasFiniteUpperBoxDim_union_and_realUpperBoxDim_le hA_dim hE₁_dim hA_dim_le hE₁_dim_le
    rwa [← hM₁_eq_union] at hd
  exact ⟨M₀, M₁, E₀, E₁, A,
    ⟨hNT0, hE₀_ne.closure, hM₀_comp, hM₀_inv, hM₀_dim.1, _, hξ_pos, hM₀_attr _ hξ_pos hξ_lt⟩,
    ⟨hT0, hM₁_ne, hM₁_comp, hM₁_inv, hM₁_dim.1, _, hξ_pos, hM₁_attr _ hξ_pos hξ_lt⟩,
    hA, hE₀_count, hE₁_count, hE₀_sub_B.trans hB_sub, hE₁_sub_B.trans hB_sub,
    hA_sub_M₀, hM₀_sub_M₁, hM₁_sub_B.trans hB_sub,
    hM₀_eq_union, rfl, rfl, rfl, hM₁_eq_union, rfl, hM₁_eq_biUnion,
    hM₀_dim.2, hM₁_dim.2, hA_dim_le, fun ξ hξ0 hξ1 ↦ ⟨hM₀_attr ξ hξ0 hξ1, hM₁_attr ξ hξ0 hξ1⟩⟩

/-- **Continuous-time `T / N` quantitative subdivision**: on a complete metric space `V`, if
`S : ℝ≥0 → V → V` is asymptotically closed, `T > 0`, `N ≥ 1`, and `B₀` is a nonempty bounded
absorbing set satisfying `HasIteratedBallCover S T B₀ k₀ a b q h`, then there exist a `T`-discrete
exponential attractor `M₀ ⊆ B₀` and a `(T / N)`-discrete exponential attractor
`M₁ = ⋃ l ∈ Finset.range N, S (l • (T / N)) '' M₀ ⊆ B₀` sharing the same upper box-counting
dimension bound `Real.logb (1 / q) h` and exponential attraction rates
`ξ ∈ (0, -(Real.log q) / (T : ℝ))`. -/
theorem exists_isDiscreteExponentialAttractor_div_nat_of_hasIteratedBallCover {V : Type*}
    [MetricSpace V] [CompleteSpace V] {S : ℝ≥0 → V → V} (hS : IsTimeSemigroup S)
    (hcl : IsAsymptoticallyClosed S) {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {B₀ : Set V} (hB₀_ne : B₀.Nonempty) (hB₀_bdd : IsBounded B₀)
    (hB₀_abs : IsAbsorbingSemigroup S B₀)
    {k₀ : ℕ} {a b q h : ℝ} (hcov : HasIteratedBallCover S T B₀ k₀ a b q h) :
    ∃ M₀ M₁ E₀ E₁ A : Set V,
      IsDiscreteExponentialAttractor S T M₀ ∧
      IsDiscreteExponentialAttractor S (T / (N : ℝ≥0)) M₁ ∧
      IsGlobalAttractorSemigroup S A ∧
      E₀.Countable ∧ E₁.Countable ∧ E₀ ⊆ B₀ ∧ E₁ ⊆ B₀ ∧
      A ⊆ M₀ ∧ M₀ ⊆ M₁ ∧ M₁ ⊆ B₀ ∧
      M₀ = A ∪ E₀ ∧ M₀ = closure E₀ ∧ A = omegaLimit atTop S M₀ ∧
      E₁ = (⋃ l ∈ Finset.range N, S (l • (T / (N : ℝ≥0))) '' E₀) ∧
      M₁ = A ∪ E₁ ∧ M₁ = closure E₁ ∧
      M₁ = (⋃ l ∈ Finset.range N, S (l • (T / (N : ℝ≥0))) '' M₀) ∧
      Metric.realUpperBoxDim M₀ ≤ Real.logb (1 / q) h ∧
      Metric.realUpperBoxDim M₁ ≤ Real.logb (1 / q) h ∧
      Metric.realUpperBoxDim A ≤ Real.logb (1 / q) h ∧
      ∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log q) / (T : ℝ) →
        ExponentiallyAttractsAt S ξ M₀ ∧ ExponentiallyAttractsAt S ξ M₁ := by
  have hN_nnreal : (0 : ℝ≥0) < (N : ℝ≥0) := Nat.cast_pos.mpr hN
  have hT0 : 0 < T / (N : ℝ≥0) := div_pos hT hN_nnreal
  have h_eq : N • (T / (N : ℝ≥0)) = T := by
    rw [nsmul_eq_mul, mul_div_cancel₀ _ hN_nnreal.ne']
  have hT_smul : (T : ℝ≥0) • (1 : ℝ) = (T : ℝ) := by simp [NNReal.smul_def]
  have hcov' : HasIteratedBallCover S (N • (T / (N : ℝ≥0))) B₀ k₀ a b q h := by
    rwa [h_eq]
  simpa only [h_eq, hT_smul] using
    exists_isDiscreteExponentialAttractor_subdivision_of_hasIteratedBallCover
      hS hcl hT0 hN hB₀_ne hB₀_bdd hB₀_abs hcov'

/-- **General-time `N • T0 ↔ T0` subdivision equivalence**: for any `N ≥ 1` and `T0 > 0` in an
ordered time monoid `𝒯`, an asymptotically closed semigroup `S` on a complete metric space admits an
`(N • T0)`-discrete exponential attractor iff it admits a `T0`-discrete exponential attractor. -/
theorem exists_isDiscreteExponentialAttractor_nsmul_iff {𝒯 V : Type*} [Semiring 𝒯]
    [LinearOrder 𝒯] [IsOrderedCancelAddMonoid 𝒯] [CanonicallyOrderedAdd 𝒯] [Sub 𝒯] [OrderedSub 𝒯]
    [Archimedean 𝒯] [Module 𝒯 ℝ] [SMulPosMono 𝒯 ℝ] [SMulPosStrictMono 𝒯 ℝ]
    [MetricSpace V] [CompleteSpace V] {S : 𝒯 → V → V} (hS : IsTimeSemigroup S)
    (hcl : IsAsymptoticallyClosed S) {T0 : 𝒯} (hT0 : 0 < T0) {N : ℕ} (hN : 0 < N) :
    (∃ M₀ : Set V, IsDiscreteExponentialAttractor S (N • T0) M₀) ↔
      ∃ M₁ : Set V, IsDiscreteExponentialAttractor S T0 M₁ := by
  constructor
  · rintro ⟨M₀, hM₀⟩
    obtain ⟨B₀, hB₀_ne, hB₀_bdd, hB₀_abs, k₀, a, b, q, h, hcov⟩ :=
      hasIteratedBallCover_of_isDiscreteExponentialAttractor hM₀
    obtain ⟨_, M₁, _, _, _, _, hM₁, _⟩ :=
      exists_isDiscreteExponentialAttractor_subdivision_of_hasIteratedBallCover
        hS hcl hT0 hN hB₀_ne hB₀_bdd hB₀_abs hcov
    exact ⟨M₁, hM₁⟩
  · rintro ⟨M₁, hM₁⟩
    exact ⟨M₁, hM₁.isDiscreteExponentialAttractor_nsmul hS hN⟩

/-- **Continuous-time `T ↔ T / N` subdivision equivalence**: for an asymptotically closed semigroup
`S : ℝ≥0 → V → V` on a complete metric space, `T > 0`, and `N ≥ 1`, `S` admits a `T`-discrete
exponential attractor iff `S` admits a `(T / N)`-discrete exponential attractor. -/
theorem exists_isDiscreteExponentialAttractor_div_nat_iff {V : Type*} [MetricSpace V]
    [CompleteSpace V] {S : ℝ≥0 → V → V} (hS : IsTimeSemigroup S) (hcl : IsAsymptoticallyClosed S)
    {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N) :
    (∃ M₀ : Set V, IsDiscreteExponentialAttractor S T M₀) ↔
      ∃ M₁ : Set V, IsDiscreteExponentialAttractor S (T / (N : ℝ≥0)) M₁ := by
  have hN_nnreal : (0 : ℝ≥0) < (N : ℝ≥0) := Nat.cast_pos.mpr hN
  have hT0 : 0 < T / (N : ℝ≥0) := div_pos hT hN_nnreal
  have h_eq : N • (T / (N : ℝ≥0)) = T := by
    rw [nsmul_eq_mul, mul_div_cancel₀ _ hN_nnreal.ne']
  simpa [h_eq] using exists_isDiscreteExponentialAttractor_nsmul_iff hS hcl hT0 hN

/-- For a discrete-time semigroup `S : ℕ → V → V`, a `1`-discrete exponential attractor is
identical to an exponential attractor (`IsExponentialAttractorSemigroup`). -/
theorem isDiscreteExponentialAttractor_one_iff_isExponentialAttractorSemigroup {V : Type*}
    [PseudoMetricSpace V] {S : ℕ → V → V} (hS : IsTimeSemigroup S) {M : Set V} :
    IsDiscreteExponentialAttractor S 1 M ↔ IsExponentialAttractorSemigroup S M := by
  rw [isDiscreteExponentialAttractor_iff, isExponentialAttractorSemigroup_iff]
  constructor
  · rintro ⟨_, hne, hcomp, h1, hdim, hrate⟩
    refine ⟨hne, hcomp, fun k ↦ ?_, hdim, hrate⟩
    rw [show k = k • (1 : ℕ) from (smul_eq_mul k 1 |>.trans (mul_one k)).symm,
      hS.image_nsmul k 1 M]
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ', image_comp]; exact (image_mono ih).trans h1
  · rintro ⟨hne, hcomp, hinv, hdim, hrate⟩
    exact ⟨zero_lt_one, hne, hcomp, hinv 1, hdim, hrate⟩

/-- Discrete-time (`𝒯 = ℕ`) equivalence: an asymptotically closed discrete-time semigroup
`S : ℕ → V → V` on a complete metric space admits an exponential attractor iff it admits a
`k`-discrete exponential attractor for some `k ≥ 1`. -/
theorem exists_isDiscreteExponentialAttractor_nat_iff {V : Type*} [MetricSpace V] [CompleteSpace V]
    {S : ℕ → V → V} (hS : IsTimeSemigroup S) (hcl : IsAsymptoticallyClosed S) {k : ℕ}
    (hk : 0 < k) :
    (∃ M : Set V, IsExponentialAttractorSemigroup S M) ↔
      ∃ M₀ : Set V, IsDiscreteExponentialAttractor S k M₀ := by
  have heq : (∃ M : Set V, IsExponentialAttractorSemigroup S M) ↔
      ∃ M : Set V, IsDiscreteExponentialAttractor S 1 M :=
    exists_congr fun M ↦
      (isDiscreteExponentialAttractor_one_iff_isExponentialAttractorSemigroup hS).symm
  rw [heq]
  have hk_eq : k • (1 : ℕ) = k := (smul_eq_mul k 1).trans (mul_one k)
  simpa [hk_eq] using (exists_isDiscreteExponentialAttractor_nsmul_iff hS hcl zero_lt_one hk).symm

/-- Positive witness for `HasIteratedBallCover`: the constant semigroup on any
`[PseudoMetricSpace V]` satisfies `HasIteratedBallCover` on `{x₀}` with
`a = 1`, `b = 1`, `q = 1 / 2`, `h = 1`. -/
theorem hasIteratedBallCover_const {V : Type*} [PseudoMetricSpace V] (x₀ : V) :
    HasIteratedBallCover (fun (_ : ℝ≥0) (_ : V) ↦ x₀) 1 ({x₀} : Set V) 0 1 1 (1 / 2) 1 := by
  refine ⟨zero_lt_one, zero_lt_one, ⟨by norm_num, by norm_num⟩, le_rfl, fun k _ ↦ ?_⟩
  refine (coe_internalOpenCoveringNumber_le_ofReal_iff (by positivity)).mpr
    ⟨{x₀}, by simp, ?_, by simp⟩
  rintro y ⟨_, _, rfl⟩
  exact mem_iUnion₂.mpr ⟨x₀, Finset.mem_singleton_self _, Metric.mem_ball_self (by positivity)⟩

/-- Negative witness for `HasIteratedBallCover`: on any `[MetricSpace V]` metric space, no
iterated ball cover can exist when `b < 1` (even for `{x₀}`). -/
theorem not_hasIteratedBallCover_of_b_lt_one {V : Type*} [MetricSpace V] (x₀ : V) :
    ¬ HasIteratedBallCover (fun (_ : ℝ≥0) (_ : V) ↦ x₀) 1 ({x₀} : Set V) 0 1 (1 / 2) (1 / 2) 1 := by
  intro hc
  have h0 := hc.bound (le_refl 0)
  rcases (coe_internalOpenCoveringNumber_le_ofReal_iff (by norm_num)).mp h0 with
    ⟨W, _, hcov, hcard⟩
  have hmem : x₀ ∈ (fun (_ : ℝ≥0) (_ : V) ↦ x₀) (0 • (1 : ℝ≥0)) '' ({x₀} : Set V) :=
    ⟨x₀, rfl, rfl⟩
  rcases mem_iUnion₂.mp (hcov hmem) with ⟨w, hwW, _⟩
  have hpos : (1 : ℝ) ≤ (W.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨w, hwW⟩
  norm_num at hcard
  linarith

end SmallTimeStepAndDiscreteTime

end Papers.arxiv_2506_10388
