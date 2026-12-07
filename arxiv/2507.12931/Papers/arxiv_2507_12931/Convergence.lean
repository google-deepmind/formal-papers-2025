module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongze Tan, Yuchen Li, "Improving DAPO from
   a Mixed-Policy Perspective", arXiv:2507.12931 (v3), https://arxiv.org/abs/2507.12931v3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12931.Foundations
public import Papers.arxiv_2507_12931.Method1
public import Papers.arxiv_2507_12931.Method2

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Cross-Section Convergence Guarantees

This module connects the policy-gradient convergence theory in `Foundations.lean` (Section 2,
Theorem 1 of Hongze Tan and Yuchen Li, *"Improving DAPO from a Mixed-Policy Perspective"*,
`arXiv:2507.12931v3`) to the mixed-policy objectives of `Method1.lean` (Section 3.1) and
`Method2.lean` (Section 3.2), under standard Lean axioms. The joint intended-domain non-vacuity
witness for `mixedObjective2` is formalized in `Papers/arxiv_2507_12931/JointWitness.lean`.

## Main declarations

- **Smoothness and bounded-gradient preservation**:
  `Papers.arxiv_2507_12931.isLipschitzSmooth_convex_comb`,
  `Papers.arxiv_2507_12931.isLipschitzSmooth_half_add`,
  `Papers.arxiv_2507_12931.hasBoundedGradient_convex_comb`,
  `Papers.arxiv_2507_12931.hasBoundedGradient_half_add`,
  `Papers.arxiv_2507_12931.isLipschitzSmooth_tokenAverage`,
  `Papers.arxiv_2507_12931.hasBoundedGradient_tokenAverage`,
  `Papers.arxiv_2507_12931.isLipschitzSmooth_offPolicyObjective`,
  `Papers.arxiv_2507_12931.hasBoundedGradient_offPolicyObjective`,
  `Papers.arxiv_2507_12931.isLipschitzSmooth_mixedObjective1`,
  `Papers.arxiv_2507_12931.hasBoundedGradient_mixedObjective1`,
  `Papers.arxiv_2507_12931.isLipschitzSmooth_mixedPoolObjective`,
  `Papers.arxiv_2507_12931.hasBoundedGradient_mixedPoolObjective`,
  `Papers.arxiv_2507_12931.isLipschitzSmooth_mixedObjective2`,
  `Papers.arxiv_2507_12931.hasBoundedGradient_mixedObjective2`.
- **Stochastic and deterministic convergence corollaries**:
  `Papers.arxiv_2507_12931.offPolicyObjective_min_expected_grad_norm_sq_le`,
  `Papers.arxiv_2507_12931.mixedObjective1_min_expected_grad_norm_sq_le`,
  `Papers.arxiv_2507_12931.mixedPoolObjective_min_expected_grad_norm_sq_le`,
  `Papers.arxiv_2507_12931.mixedObjective2_min_expected_grad_norm_sq_le`,
  `Papers.arxiv_2507_12931.offPolicyObjective_min_grad_norm_sq_le`,
  `Papers.arxiv_2507_12931.mixedObjective1_min_grad_norm_sq_le`,
  `Papers.arxiv_2507_12931.mixedPoolObjective_min_grad_norm_sq_le`,
  `Papers.arxiv_2507_12931.mixedObjective2_min_grad_norm_sq_le`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2507.12931v3`):
- Section 2 (Theorem 1, lines 71–80) and Section 3.1.1 (lines 119–133):
  `isLipschitzSmooth_offPolicyObjective`, `isLipschitzSmooth_mixedObjective1`,
  `offPolicyObjective_min_expected_grad_norm_sq_le`, `offPolicyObjective_min_grad_norm_sq_le`,
  `mixedObjective1_min_expected_grad_norm_sq_le`, `mixedObjective1_min_grad_norm_sq_le`.
- Section 3.2 (Eqs. (8)–(10) and convergence analysis, lines 159–176):
  `isLipschitzSmooth_mixedPoolObjective`, `isLipschitzSmooth_mixedObjective2`,
  `mixedPoolObjective_min_expected_grad_norm_sq_le`, `mixedPoolObjective_min_grad_norm_sq_le`,
  `mixedObjective2_min_expected_grad_norm_sq_le`, `mixedObjective2_min_grad_norm_sq_le`; the
  joint intended-domain non-vacuity witness `exists_joint_intended_domain_dapo_model` lives in
  `Papers/arxiv_2507_12931/JointWitness.lean`.
-/

public section

open Filter Set MeasureTheory InnerProductSpace
open scoped BigOperators Gradient InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2507_12931

/-! ### 1. Smoothness and Bounded-Gradient Preservation -/

section Preservation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Helper computing the Hilbert-space gradient of a linear combination $l_1 J_1 + l_2 J_2$. -/
private theorem hasGradientAt_linear_comb {J₁ J₂ : E → ℝ} {l₁ l₂ : ℝ} {θ : E}
    (h₁ : DifferentiableAt ℝ J₁ θ) (h₂ : DifferentiableAt ℝ J₂ θ) :
    HasGradientAt (fun x ↦ l₁ * J₁ x + l₂ * J₂ x) (l₁ • ∇ J₁ θ + l₂ • ∇ J₂ θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul]
  exact (h₁.hasGradientAt.hasFDerivAt.const_smul l₁).add
    (h₂.hasGradientAt.hasFDerivAt.const_smul l₂)

/-- Helper computing the Hilbert-space gradient of a token-averaged objective. -/
private theorem hasGradientAt_tokenAverage {ι : Type*} [Fintype ι] {len : ι → ℕ}
    {f : ι → ℕ → E → ℝ} {θ : E}
    (hdiff : ∀ i : ι, ∀ t ∈ Finset.range (len i), DifferentiableAt ℝ (f i t) θ) :
    HasGradientAt
      (fun x ↦ (totalTokenCount len : ℝ)⁻¹ * ∑ i : ι, ∑ t ∈ Finset.range (len i), f i t x)
      ((totalTokenCount len : ℝ)⁻¹ • ∑ i : ι, ∑ t ∈ Finset.range (len i), ∇ (f i t) θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul, map_sum]
  have hsum : HasFDerivAt (fun x : E ↦ ∑ i : ι, ∑ t ∈ Finset.range (len i), f i t x)
      (∑ i : ι, (toDual ℝ E) (∑ t ∈ Finset.range (len i), ∇ (f i t) θ)) θ := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    rw [map_sum]
    exact HasFDerivAt.fun_sum fun t ht ↦ (hdiff i t ht).hasGradientAt.hasFDerivAt
  simpa using hsum.const_mul (totalTokenCount len : ℝ)⁻¹

/-- A convex combination $l_1 J_1 + l_2 J_2$ ($l_1, l_2 \ge 0$, $l_1 + l_2 = 1$) of two
$L$-Lipschitz-smooth objectives is $L$-Lipschitz smooth. -/
theorem isLipschitzSmooth_convex_comb {J₁ J₂ : E → ℝ} {l₁ l₂ L : ℝ}
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hsum : l₁ + l₂ = 1)
    (hJ₁ : IsLipschitzSmooth J₁ L) (hJ₂ : IsLipschitzSmooth J₂ L) :
    IsLipschitzSmooth (fun θ ↦ l₁ * J₁ θ + l₂ * J₂ θ) L := by
  have hdiff₁ : Differentiable ℝ J₁ := ((isLipschitzSmooth_iff J₁ L).mp hJ₁).2.1
  have hdiff₂ : Differentiable ℝ J₂ := ((isLipschitzSmooth_iff J₂ L).mp hJ₂).2.1
  rw [isLipschitzSmooth_iff]
  refine ⟨hJ₁.nonneg, fun θ ↦ (hasGradientAt_linear_comb (hdiff₁ θ) (hdiff₂ θ)).differentiableAt,
    fun θ₁ θ₂ ↦ ?_⟩
  rw [(hasGradientAt_linear_comb (hdiff₁ θ₁) (hdiff₂ θ₁)).gradient,
    (hasGradientAt_linear_comb (hdiff₁ θ₂) (hdiff₂ θ₂)).gradient]
  have hsub :
      (l₁ • ∇ J₁ θ₁ + l₂ • ∇ J₂ θ₁) - (l₁ • ∇ J₁ θ₂ + l₂ • ∇ J₂ θ₂) =
        l₁ • (∇ J₁ θ₁ - ∇ J₁ θ₂) + l₂ • (∇ J₂ θ₁ - ∇ J₂ θ₂) := by
    rw [smul_sub, smul_sub]; abel
  rw [hsub]
  calc ‖l₁ • (∇ J₁ θ₁ - ∇ J₁ θ₂) + l₂ • (∇ J₂ θ₁ - ∇ J₂ θ₂)‖
      ≤ ‖l₁ • (∇ J₁ θ₁ - ∇ J₁ θ₂)‖ + ‖l₂ • (∇ J₂ θ₁ - ∇ J₂ θ₂)‖ := norm_add_le _ _
    _ = l₁ * ‖∇ J₁ θ₁ - ∇ J₁ θ₂‖ + l₂ * ‖∇ J₂ θ₁ - ∇ J₂ θ₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hl₁, Real.norm_of_nonneg hl₂]
    _ ≤ l₁ * (L * ‖θ₁ - θ₂‖) + l₂ * (L * ‖θ₁ - θ₂‖) :=
        add_le_add (mul_le_mul_of_nonneg_left (hJ₁.lipschitz θ₁ θ₂) hl₁)
          (mul_le_mul_of_nonneg_left (hJ₂.lipschitz θ₁ θ₂) hl₂)
    _ = (l₁ + l₂) * (L * ‖θ₁ - θ₂‖) := by ring
    _ = L * ‖θ₁ - θ₂‖ := by rw [hsum, one_mul]

/-- The equal-weight average $\frac{1}{2} J_1 + \frac{1}{2} J_2$ of two $L$-Lipschitz-smooth
objectives is $L$-Lipschitz smooth. -/
theorem isLipschitzSmooth_half_add {J₁ J₂ : E → ℝ} {L : ℝ}
    (hJ₁ : IsLipschitzSmooth J₁ L) (hJ₂ : IsLipschitzSmooth J₂ L) :
    IsLipschitzSmooth (fun θ ↦ (1 / 2 : ℝ) * J₁ θ + (1 / 2 : ℝ) * J₂ θ) L :=
  isLipschitzSmooth_convex_comb (by norm_num) (by norm_num) (by norm_num) hJ₁ hJ₂

/-- A convex combination $l_1 J_1 + l_2 J_2$ ($l_1, l_2 \ge 0$, $l_1 + l_2 = 1$) of two
differentiable objectives with $\sigma$-bounded gradients has $\sigma$-bounded gradients. -/
theorem hasBoundedGradient_convex_comb {J₁ J₂ : E → ℝ} {l₁ l₂ σ : ℝ}
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hsum : l₁ + l₂ = 1)
    (hdiff₁ : Differentiable ℝ J₁) (hdiff₂ : Differentiable ℝ J₂)
    (hbdd₁ : HasBoundedGradient J₁ σ) (hbdd₂ : HasBoundedGradient J₂ σ) :
    HasBoundedGradient (fun θ ↦ l₁ * J₁ θ + l₂ * J₂ θ) σ := by
  intro θ
  rw [(hasGradientAt_linear_comb (hdiff₁ θ) (hdiff₂ θ)).gradient]
  calc ‖l₁ • ∇ J₁ θ + l₂ • ∇ J₂ θ‖
      ≤ ‖l₁ • ∇ J₁ θ‖ + ‖l₂ • ∇ J₂ θ‖ := norm_add_le _ _
    _ = l₁ * ‖∇ J₁ θ‖ + l₂ * ‖∇ J₂ θ‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hl₁, Real.norm_of_nonneg hl₂]
    _ ≤ l₁ * σ + l₂ * σ :=
        add_le_add (mul_le_mul_of_nonneg_left (hbdd₁ θ) hl₁)
          (mul_le_mul_of_nonneg_left (hbdd₂ θ) hl₂)
    _ = (l₁ + l₂) * σ := by ring
    _ = σ := by rw [hsum, one_mul]

/-- The equal-weight average $\frac{1}{2} J_1 + \frac{1}{2} J_2$ of two differentiable objectives
with $\sigma$-bounded gradients has $\sigma$-bounded gradients. -/
theorem hasBoundedGradient_half_add {J₁ J₂ : E → ℝ} {σ : ℝ}
    (hdiff₁ : Differentiable ℝ J₁) (hdiff₂ : Differentiable ℝ J₂)
    (hbdd₁ : HasBoundedGradient J₁ σ) (hbdd₂ : HasBoundedGradient J₂ σ) :
    HasBoundedGradient (fun θ ↦ (1 / 2 : ℝ) * J₁ θ + (1 / 2 : ℝ) * J₂ θ) σ :=
  hasBoundedGradient_convex_comb (by norm_num) (by norm_num) (by norm_num)
    hdiff₁ hdiff₂ hbdd₁ hbdd₂

/-- A token-normalized average over a batch with positive total token count preserves
$L$-Lipschitz smoothness. -/
theorem isLipschitzSmooth_tokenAverage {ι : Type*} [Fintype ι] {len : ι → ℕ}
    (hlen : 0 < totalTokenCount len) {f : ι → ℕ → E → ℝ} {L : ℝ}
    (hf : ∀ i : ι, ∀ t ∈ Finset.range (len i), IsLipschitzSmooth (f i t) L) :
    IsLipschitzSmooth
      (fun θ ↦ (totalTokenCount len : ℝ)⁻¹ * ∑ i : ι, ∑ t ∈ Finset.range (len i), f i t θ) L := by
  have hsum_ne : ∑ i : ι, len i ≠ 0 := by
    rw [← totalTokenCount_def]
    exact hlen.ne'
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  have hL : 0 ≤ L := (hf i₀ 0 (Finset.mem_range.mpr (Nat.pos_of_ne_zero hi₀))).nonneg
  have hdiff : ∀ θ : E, ∀ i : ι, ∀ t ∈ Finset.range (len i), DifferentiableAt ℝ (f i t) θ :=
    fun θ i t ht ↦ ((isLipschitzSmooth_iff (f i t) L).mp (hf i t ht)).2.1 θ
  rw [isLipschitzSmooth_iff]
  refine ⟨hL, fun θ ↦ (hasGradientAt_tokenAverage (hdiff θ)).differentiableAt, fun θ₁ θ₂ ↦ ?_⟩
  rw [(hasGradientAt_tokenAverage (hdiff θ₁)).gradient,
    (hasGradientAt_tokenAverage (hdiff θ₂)).gradient, ← smul_sub, ← Finset.sum_sub_distrib]
  have hinner :
      ∑ i : ι, ((∑ t ∈ Finset.range (len i), ∇ (f i t) θ₁) -
          ∑ t ∈ Finset.range (len i), ∇ (f i t) θ₂) =
        ∑ i : ι, ∑ t ∈ Finset.range (len i), (∇ (f i t) θ₁ - ∇ (f i t) θ₂) :=
    Finset.sum_congr rfl fun i _ ↦ (Finset.sum_sub_distrib _ _).symm
  rw [hinner, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsum :
      ‖∑ i : ι, ∑ t ∈ Finset.range (len i), (∇ (f i t) θ₁ - ∇ (f i t) θ₂)‖ ≤
        (totalTokenCount len : ℝ) * (L * ‖θ₁ - θ₂‖) := by
    calc ‖∑ i : ι, ∑ t ∈ Finset.range (len i), (∇ (f i t) θ₁ - ∇ (f i t) θ₂)‖
        ≤ ∑ i : ι, ‖∑ t ∈ Finset.range (len i), (∇ (f i t) θ₁ - ∇ (f i t) θ₂)‖ := norm_sum_le _ _
      _ ≤ ∑ i : ι, ∑ t ∈ Finset.range (len i), ‖∇ (f i t) θ₁ - ∇ (f i t) θ₂‖ :=
          Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
      _ ≤ ∑ i : ι, ∑ _t ∈ Finset.range (len i), (L * ‖θ₁ - θ₂‖) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t ht ↦ (hf i t ht).lipschitz θ₁ θ₂
      _ = ∑ i : ι, (len i : ℝ) * (L * ‖θ₁ - θ₂‖) := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (totalTokenCount len : ℝ) * (L * ‖θ₁ - θ₂‖) := by
          rw [← Finset.sum_mul, totalTokenCount_def, Nat.cast_sum]
  calc (totalTokenCount len : ℝ)⁻¹ *
        ‖∑ i : ι, ∑ t ∈ Finset.range (len i), (∇ (f i t) θ₁ - ∇ (f i t) θ₂)‖
      ≤ (totalTokenCount len : ℝ)⁻¹ * ((totalTokenCount len : ℝ) * (L * ‖θ₁ - θ₂‖)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = L * ‖θ₁ - θ₂‖ := by
        rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hlen.ne'), one_mul]

/-- A token-normalized average over a batch with positive total token count preserves
$\sigma$-bounded gradients. -/
theorem hasBoundedGradient_tokenAverage {ι : Type*} [Fintype ι] {len : ι → ℕ}
    (hlen : 0 < totalTokenCount len) {f : ι → ℕ → E → ℝ} {σ : ℝ}
    (hdiff : ∀ i : ι, ∀ t ∈ Finset.range (len i), Differentiable ℝ (f i t))
    (hbdd : ∀ i : ι, ∀ t ∈ Finset.range (len i), HasBoundedGradient (f i t) σ) :
    HasBoundedGradient
      (fun θ ↦ (totalTokenCount len : ℝ)⁻¹ * ∑ i : ι, ∑ t ∈ Finset.range (len i), f i t θ) σ := by
  intro θ
  rw [(hasGradientAt_tokenAverage fun i t ht ↦ hdiff i t ht θ).gradient,
    norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsum :
      ‖∑ i : ι, ∑ t ∈ Finset.range (len i), ∇ (f i t) θ‖ ≤ (totalTokenCount len : ℝ) * σ := by
    calc ‖∑ i : ι, ∑ t ∈ Finset.range (len i), ∇ (f i t) θ‖
        ≤ ∑ i : ι, ‖∑ t ∈ Finset.range (len i), ∇ (f i t) θ‖ := norm_sum_le _ _
      _ ≤ ∑ i : ι, ∑ t ∈ Finset.range (len i), ‖∇ (f i t) θ‖ :=
          Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
      _ ≤ ∑ i : ι, ∑ _t ∈ Finset.range (len i), σ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t ht ↦ hbdd i t ht θ
      _ = ∑ i : ι, (len i : ℝ) * σ := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (totalTokenCount len : ℝ) * σ := by
          rw [← Finset.sum_mul, totalTokenCount_def, Nat.cast_sum]
  calc (totalTokenCount len : ℝ)⁻¹ * ‖∑ i : ι, ∑ t ∈ Finset.range (len i), ∇ (f i t) θ‖
      ≤ (totalTokenCount len : ℝ)⁻¹ * ((totalTokenCount len : ℝ) * σ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = σ := by
        rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hlen.ne'), one_mul]

/-- Tokenwise $L$-Lipschitz smoothness transfers to `offPolicyObjective`. -/
theorem isLipschitzSmooth_offPolicyObjective {ι : Type*} [Fintype ι] {len : ι → ℕ}
    (hlen : 0 < totalTokenCount len) (R : ι → ℝ) (π_on π_guide : E → ι → ℕ → ℝ) (φ : E)
    {γ L : ℝ}
    (hterm : ∀ j : ι, ∀ t ∈ Finset.range (len j),
      IsLipschitzSmooth
        (fun θ ↦ shapingFun γ (tokenImportanceRatio π_on π_guide θ φ j t) *
          normalizedAdvantage R j) L) :
    IsLipschitzSmooth (offPolicyObjective len R π_on π_guide φ γ) L := by
  have heq : offPolicyObjective len R π_on π_guide φ γ =
      fun θ ↦ (totalTokenCount len : ℝ)⁻¹ * ∑ j : ι, ∑ t ∈ Finset.range (len j),
        shapingFun γ (tokenImportanceRatio π_on π_guide θ φ j t) * normalizedAdvantage R j :=
    funext fun θ ↦ offPolicyObjective_def len R π_on π_guide φ γ θ
  rw [heq]
  exact isLipschitzSmooth_tokenAverage hlen hterm

/-- Tokenwise $\sigma$-bounded gradients transfer to `offPolicyObjective`. -/
theorem hasBoundedGradient_offPolicyObjective {ι : Type*} [Fintype ι] {len : ι → ℕ}
    (hlen : 0 < totalTokenCount len) (R : ι → ℝ) (π_on π_guide : E → ι → ℕ → ℝ) (φ : E)
    {γ σ : ℝ}
    (hdiff : ∀ j : ι, ∀ t ∈ Finset.range (len j),
      Differentiable ℝ
        (fun θ ↦ shapingFun γ (tokenImportanceRatio π_on π_guide θ φ j t) *
          normalizedAdvantage R j))
    (hbdd : ∀ j : ι, ∀ t ∈ Finset.range (len j),
      HasBoundedGradient
        (fun θ ↦ shapingFun γ (tokenImportanceRatio π_on π_guide θ φ j t) *
          normalizedAdvantage R j) σ) :
    HasBoundedGradient (offPolicyObjective len R π_on π_guide φ γ) σ := by
  have heq : offPolicyObjective len R π_on π_guide φ γ =
      fun θ ↦ (totalTokenCount len : ℝ)⁻¹ * ∑ j : ι, ∑ t ∈ Finset.range (len j),
        shapingFun γ (tokenImportanceRatio π_on π_guide θ φ j t) * normalizedAdvantage R j :=
    funext fun θ ↦ offPolicyObjective_def len R π_on π_guide φ γ θ
  rw [heq]
  exact hasBoundedGradient_tokenAverage hlen hdiff hbdd

/-- $L$-Lipschitz smoothness of `onPolicyObjective` and `offPolicyObjective` transfers to
`mixedObjective1`. -/
theorem isLipschitzSmooth_mixedObjective1 {ι_on ι_off : Type*} [Fintype ι_on] [Fintype ι_off]
    {len_on : ι_on → ℕ} {R_on : ι_on → ℝ} {π_on π_old : E → ι_on → ℕ → ℝ} {θ_old : E} {ε : ℝ}
    {len_off : ι_off → ℕ} {R_off : ι_off → ℝ} {π_on_off π_guide : E → ι_off → ℕ → ℝ} {φ : E}
    {γ L : ℝ}
    (h_on : IsLipschitzSmooth (onPolicyObjective len_on R_on π_on π_old θ_old ε) L)
    (h_off : IsLipschitzSmooth (offPolicyObjective len_off R_off π_on_off π_guide φ γ) L) :
    IsLipschitzSmooth
      (mixedObjective1 len_on R_on π_on π_old θ_old ε len_off R_off π_on_off π_guide φ γ) L := by
  have heq : mixedObjective1 len_on R_on π_on π_old θ_old ε len_off R_off π_on_off π_guide φ γ =
      fun θ ↦ (1 / 2 : ℝ) * onPolicyObjective len_on R_on π_on π_old θ_old ε θ +
        (1 / 2 : ℝ) * offPolicyObjective len_off R_off π_on_off π_guide φ γ θ :=
    funext fun θ ↦ mixedObjective1_def ..
  rw [heq]
  exact isLipschitzSmooth_half_add h_on h_off

/-- Differentiability and $\sigma$-bounded gradients of `onPolicyObjective` and
`offPolicyObjective` transfer to `mixedObjective1`. -/
theorem hasBoundedGradient_mixedObjective1 {ι_on ι_off : Type*} [Fintype ι_on] [Fintype ι_off]
    {len_on : ι_on → ℕ} {R_on : ι_on → ℝ} {π_on π_old : E → ι_on → ℕ → ℝ} {θ_old : E} {ε : ℝ}
    {len_off : ι_off → ℕ} {R_off : ι_off → ℝ} {π_on_off π_guide : E → ι_off → ℕ → ℝ} {φ : E}
    {γ σ : ℝ}
    (hdiff_on : Differentiable ℝ (onPolicyObjective len_on R_on π_on π_old θ_old ε))
    (hdiff_off : Differentiable ℝ (offPolicyObjective len_off R_off π_on_off π_guide φ γ))
    (hbdd_on : HasBoundedGradient (onPolicyObjective len_on R_on π_on π_old θ_old ε) σ)
    (hbdd_off : HasBoundedGradient (offPolicyObjective len_off R_off π_on_off π_guide φ γ) σ) :
    HasBoundedGradient
      (mixedObjective1 len_on R_on π_on π_old θ_old ε len_off R_off π_on_off π_guide φ γ) σ := by
  have heq : mixedObjective1 len_on R_on π_on π_old θ_old ε len_off R_off π_on_off π_guide φ γ =
      fun θ ↦ (1 / 2 : ℝ) * onPolicyObjective len_on R_on π_on π_old θ_old ε θ +
        (1 / 2 : ℝ) * offPolicyObjective len_off R_off π_on_off π_guide φ γ θ :=
    funext fun θ ↦ mixedObjective1_def ..
  rw [heq]
  exact hasBoundedGradient_half_add hdiff_on hdiff_off hbdd_on hbdd_off

/-- $L$-Lipschitz smoothness of the off-policy and zero-reward components transfers to
`mixedPoolObjective`. -/
theorem isLipschitzSmooth_mixedPoolObjective {ι_off ι_zero : Type*} [Fintype ι_off]
    [Fintype ι_zero] {len_off : ι_off → ℕ} {len_zero : ι_zero → ℕ}
    (hoff : 0 < totalTokenCount len_off) (hzero : 0 < totalTokenCount len_zero)
    {R_off : ι_off → ℝ} {R_zero : ι_zero → ℝ}
    {π_off π_guide_off : E → ι_off → ℕ → ℝ} {π_zero π_guide_zero : E → ι_zero → ℕ → ℝ}
    {φ : E} {γ ε L : ℝ}
    (hJ₁ : IsLipschitzSmooth
      (method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ) L)
    (hJ₂ : IsLipschitzSmooth
      (method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε) L) :
    IsLipschitzSmooth
      (mixedPoolObjective len_off len_zero R_off R_zero
        π_off π_guide_off π_zero π_guide_zero φ γ ε) L := by
  have heq : mixedPoolObjective len_off len_zero R_off R_zero
        π_off π_guide_off π_zero π_guide_zero φ γ ε =
      fun θ ↦ offPolicyTokenWeight len_off len_zero *
          method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ θ +
        zeroRewardTokenWeight len_off len_zero *
          method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε θ :=
    funext fun θ ↦ mixedPoolObjective_eq_weighted_sum hoff hzero R_off R_zero
      π_off π_guide_off π_zero π_guide_zero φ γ ε θ
  rw [heq]
  exact isLipschitzSmooth_convex_comb (offPolicyTokenWeight_nonneg len_off len_zero)
    (zeroRewardTokenWeight_nonneg len_off len_zero)
    (tokenWeights_add_eq_one (Nat.add_pos_left hoff _)) hJ₁ hJ₂

/-- Differentiability and $\sigma$-bounded gradients of the off-policy and zero-reward components
transfer to `mixedPoolObjective`. -/
theorem hasBoundedGradient_mixedPoolObjective {ι_off ι_zero : Type*} [Fintype ι_off]
    [Fintype ι_zero] {len_off : ι_off → ℕ} {len_zero : ι_zero → ℕ}
    (hoff : 0 < totalTokenCount len_off) (hzero : 0 < totalTokenCount len_zero)
    {R_off : ι_off → ℝ} {R_zero : ι_zero → ℝ}
    {π_off π_guide_off : E → ι_off → ℕ → ℝ} {π_zero π_guide_zero : E → ι_zero → ℕ → ℝ}
    {φ : E} {γ ε σ : ℝ}
    (hdiff₁ : Differentiable ℝ
      (method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ))
    (hdiff₂ : Differentiable ℝ
      (method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε))
    (hbdd₁ : HasBoundedGradient
      (method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ) σ)
    (hbdd₂ : HasBoundedGradient
      (method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε) σ) :
    HasBoundedGradient
      (mixedPoolObjective len_off len_zero R_off R_zero
        π_off π_guide_off π_zero π_guide_zero φ γ ε) σ := by
  have heq : mixedPoolObjective len_off len_zero R_off R_zero
        π_off π_guide_off π_zero π_guide_zero φ γ ε =
      fun θ ↦ offPolicyTokenWeight len_off len_zero *
          method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ θ +
        zeroRewardTokenWeight len_off len_zero *
          method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε θ :=
    funext fun θ ↦ mixedPoolObjective_eq_weighted_sum hoff hzero R_off R_zero
      π_off π_guide_off π_zero π_guide_zero φ γ ε θ
  rw [heq]
  exact hasBoundedGradient_convex_comb (offPolicyTokenWeight_nonneg len_off len_zero)
    (zeroRewardTokenWeight_nonneg len_off len_zero)
    (tokenWeights_add_eq_one (Nat.add_pos_left hoff _)) hdiff₁ hdiff₂ hbdd₁ hbdd₂

/-- $L$-Lipschitz smoothness of $J_{\mathrm{on}}$, $J_1$, and $J_2$ transfers to
`mixedObjective2`. -/
theorem isLipschitzSmooth_mixedObjective2 {ι_on ι_off ι_zero : Type*}
    [Fintype ι_on] [Fintype ι_off] [Fintype ι_zero]
    {len_on : ι_on → ℕ} {R_on : ι_on → ℝ} {π_on π_old : E → ι_on → ℕ → ℝ} {θ_old : E}
    {len_off : ι_off → ℕ} {len_zero : ι_zero → ℕ}
    (hoff : 0 < totalTokenCount len_off) (hzero : 0 < totalTokenCount len_zero)
    {R_off : ι_off → ℝ} {R_zero : ι_zero → ℝ}
    {π_off π_guide_off : E → ι_off → ℕ → ℝ} {π_zero π_guide_zero : E → ι_zero → ℕ → ℝ}
    {φ : E} {γ ε L : ℝ}
    (h_on : IsLipschitzSmooth (onPolicyObjective len_on R_on π_on π_old θ_old ε) L)
    (hJ₁ : IsLipschitzSmooth
      (method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ) L)
    (hJ₂ : IsLipschitzSmooth
      (method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε) L) :
    IsLipschitzSmooth
      (mixedObjective2 len_on R_on π_on π_old θ_old
        len_off len_zero R_off R_zero π_off π_guide_off π_zero π_guide_zero φ γ ε) L := by
  have heq : mixedObjective2 len_on R_on π_on π_old θ_old
        len_off len_zero R_off R_zero π_off π_guide_off π_zero π_guide_zero φ γ ε =
      fun θ ↦ (1 / 2 : ℝ) * onPolicyObjective len_on R_on π_on π_old θ_old ε θ +
        (1 / 2 : ℝ) * mixedPoolObjective len_off len_zero R_off R_zero
          π_off π_guide_off π_zero π_guide_zero φ γ ε θ :=
    funext fun θ ↦ mixedObjective2_def ..
  rw [heq]
  exact isLipschitzSmooth_half_add h_on (isLipschitzSmooth_mixedPoolObjective hoff hzero hJ₁ hJ₂)

/-- Differentiability and $\sigma$-bounded gradients of $J_{\mathrm{on}}$, $J_1$, and $J_2$
transfer to `mixedObjective2`. -/
theorem hasBoundedGradient_mixedObjective2 {ι_on ι_off ι_zero : Type*}
    [Fintype ι_on] [Fintype ι_off] [Fintype ι_zero]
    {len_on : ι_on → ℕ} {R_on : ι_on → ℝ} {π_on π_old : E → ι_on → ℕ → ℝ} {θ_old : E}
    {len_off : ι_off → ℕ} {len_zero : ι_zero → ℕ}
    (hoff : 0 < totalTokenCount len_off) (hzero : 0 < totalTokenCount len_zero)
    {R_off : ι_off → ℝ} {R_zero : ι_zero → ℝ}
    {π_off π_guide_off : E → ι_off → ℕ → ℝ} {π_zero π_guide_zero : E → ι_zero → ℕ → ℝ}
    {φ : E} {γ ε σ : ℝ}
    (hdiff_on : Differentiable ℝ (onPolicyObjective len_on R_on π_on π_old θ_old ε))
    (hdiff₁ : Differentiable ℝ
      (method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ))
    (hdiff₂ : Differentiable ℝ
      (method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε))
    (hbdd_on : HasBoundedGradient (onPolicyObjective len_on R_on π_on π_old θ_old ε) σ)
    (hbdd₁ : HasBoundedGradient
      (method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ) σ)
    (hbdd₂ : HasBoundedGradient
      (method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε) σ) :
    HasBoundedGradient
      (mixedObjective2 len_on R_on π_on π_old θ_old
        len_off len_zero R_off R_zero π_off π_guide_off π_zero π_guide_zero φ γ ε) σ := by
  have heq : mixedObjective2 len_on R_on π_on π_old θ_old
        len_off len_zero R_off R_zero π_off π_guide_off π_zero π_guide_zero φ γ ε =
      fun θ ↦ (1 / 2 : ℝ) * onPolicyObjective len_on R_on π_on π_old θ_old ε θ +
        (1 / 2 : ℝ) * mixedPoolObjective len_off len_zero R_off R_zero
          π_off π_guide_off π_zero π_guide_zero φ γ ε θ :=
    funext fun θ ↦ mixedObjective2_def ..
  rw [heq]
  have hdiff_mix : Differentiable ℝ
      (mixedPoolObjective len_off len_zero R_off R_zero
        π_off π_guide_off π_zero π_guide_zero φ γ ε) :=
    fun θ ↦ (hasFDerivAt_mixedPoolObjective_eq_weighted_sum hoff hzero R_off R_zero
      π_off π_guide_off π_zero π_guide_zero φ γ ε
      (hdiff₁ θ).hasFDerivAt (hdiff₂ θ).hasFDerivAt).differentiableAt
  exact hasBoundedGradient_half_add hdiff_on hdiff_mix hbdd_on
    (hasBoundedGradient_mixedPoolObjective hoff hzero hdiff₁ hdiff₂ hbdd₁ hbdd₂)

end Preservation

/-! ### 2. Stochastic and Deterministic Policy-Gradient Convergence Corollaries -/

section ConvergenceCorollaries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Shared stochastic policy-gradient convergence bound for an $L$-Lipschitz-smooth objective. -/
private theorem min_expected_grad_norm_sq_le_of_isLipschitzSmooth {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {J : E → ℝ} {L σ w_low w_high : ℝ}
    {G : ℕ → E → Ω → E} {θ₀ θ_star : E} {K : ℕ} [NeZero K]
    (hJ : IsLipschitzSmooth J L) (hL : 0 < L) (hσ : 0 < σ)
    (hopt : ∀ θ : E, J θ ≤ J θ_star)
    (hw_low : 0 < w_low) (hw_high : 0 < w_high)
    (hint_J : ∀ k ≤ K, Integrable (fun ω ↦
      J (stochPolicyGradAscent G (constantLearningRate (J θ_star) (J θ₀) L σ w_high K)
        θ₀ k ω)) μ)
    (hint_inner : ∀ k < K, Integrable (fun ω ↦
      let θ_k := stochPolicyGradAscent G (constantLearningRate (J θ_star) (J θ₀) L σ w_high K)
        θ₀ k ω
      ⟪∇ J θ_k, G k θ_k ω⟫_ℝ) μ)
    (hint_norm : ∀ k < K, Integrable (fun ω ↦
      let θ_k := stochPolicyGradAscent G (constantLearningRate (J θ_star) (J θ₀) L σ w_high K)
        θ₀ k ω
      ‖G k θ_k ω‖ ^ 2) μ)
    (halign : ∀ k < K,
      let θ_k := stochPolicyGradAscent G (constantLearningRate (J θ_star) (J θ₀) L σ w_high K)
        θ₀ k
      w_low * ∫ ω, ‖∇ J (θ_k ω)‖ ^ 2 ∂μ ≤ ∫ ω, ⟪∇ J (θ_k ω), G k (θ_k ω) ω⟫_ℝ ∂μ)
    (hsecond : ∀ k < K,
      let θ_k := stochPolicyGradAscent G (constantLearningRate (J θ_star) (J θ₀) L σ w_high K)
        θ₀ k
      ∫ ω, ‖G k (θ_k ω) ω‖ ^ 2 ∂μ ≤ w_high * σ ^ 2) :
    let α := constantLearningRate (J θ_star) (J θ₀) L σ w_high K
    (Finset.univ : Finset (Fin K)).inf' Finset.univ_nonempty
        (fun k ↦ ∫ ω, ‖∇ J (stochPolicyGradAscent G α θ₀ k ω)‖ ^ 2 ∂μ) ≤
      w_low⁻¹ * Real.sqrt (2 * (J θ_star - J θ₀) * L * w_high / (K : ℝ)) * σ :=
  min_expected_grad_norm_sq_le_repaired
    (mem_finiteSumLipschitzSmooth_of_isLipschitzSmooth one_pos hJ)
    hL hσ hopt hw_low hw_high hint_J hint_inner hint_norm halign hsecond

/-- Shared deterministic policy-gradient convergence bound for an $L$-Lipschitz-smooth objective
with $\sigma$-bounded gradient. -/
private theorem min_grad_norm_sq_le_of_isLipschitzSmooth_and_bdd
    {J : E → ℝ} {L σ w_low w_high : ℝ} {w : ℕ → ℝ} {θ₀ θ_star : E} {K : ℕ} [NeZero K]
    (hJ : IsLipschitzSmooth J L) (hL : 0 < L) (hbdd : HasBoundedGradient J σ) (hσ : 0 < σ)
    (hopt : ∀ θ : E, J θ ≤ J θ_star)
    (hw_low : 0 < w_low) (hw_le_one : w_high ≤ 1)
    (hw_mem : ∀ k < K, w k ∈ Icc w_low w_high) :
    let α := constantLearningRate (J θ_star) (J θ₀) L σ w_high K
    (Finset.univ : Finset (Fin K)).inf' Finset.univ_nonempty
        (fun k ↦ ‖∇ J (policyGradientIterates J α w θ₀ k)‖ ^ 2) ≤
      w_low⁻¹ * Real.sqrt (2 * (J θ_star - J θ₀) * L * w_high / (K : ℝ)) * σ :=
  min_grad_norm_sq_le_repaired_of_w_high_le_one
    (mem_finiteSumLipschitzSmooth_of_isLipschitzSmooth one_pos hJ)
    hL hbdd hσ hopt hw_low hw_le_one hw_mem

/-- Stochastic policy-gradient convergence bound for `offPolicyObjective`. -/
theorem offPolicyObjective_min_expected_grad_norm_sq_le {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι] {len : ι → ℕ}
    (hlen : 0 < totalTokenCount len) {R : ι → ℝ} {π_on π_guide : E → ι → ℕ → ℝ} {φ : E}
    {γ L σ w_low w_high : ℝ} {G : ℕ → E → Ω → E} {θ₀ θ_star : E} {K : ℕ} [NeZero K]
    (hterm : ∀ j : ι, ∀ t ∈ Finset.range (len j),
      IsLipschitzSmooth
        (fun θ ↦ shapingFun γ (tokenImportanceRatio π_on π_guide θ φ j t) *
          normalizedAdvantage R j) L)
    (hL : 0 < L) (hσ : 0 < σ)
    (hopt : ∀ θ : E,
      offPolicyObjective len R π_on π_guide φ γ θ ≤
        offPolicyObjective len R π_on π_guide φ γ θ_star)
    (hw_low : 0 < w_low) (hw_high : 0 < w_high)
    (hint_J : ∀ k ≤ K, Integrable (fun ω ↦
      let J := offPolicyObjective len R π_on π_guide φ γ
      J (stochPolicyGradAscent G (constantLearningRate (J θ_star) (J θ₀) L σ w_high K)
        θ₀ k ω)) μ)
    (hint_inner : ∀ k < K, Integrable (fun ω ↦
      let J := offPolicyObjective len R π_on π_guide φ γ
      let θ_k := stochPolicyGradAscent G (constantLearningRate (J θ_star) (J θ₀) L σ w_high K)
        θ₀ k ω
      ⟪∇ J θ_k, G k θ_k ω⟫_ℝ) μ)
    (hint_norm : ∀ k < K, Integrable (fun ω ↦
      let J := offPolicyObjective len R π_on π_guide φ γ
      let θ_k := stochPolicyGradAscent G (constantLearningRate (J θ_star) (J θ₀) L σ w_high K)
        θ₀ k ω
      ‖G k θ_k ω‖ ^ 2) μ)
    (halign : ∀ k < K,
      let J := offPolicyObjective len R π_on π_guide φ γ
      let θ_k := stochPolicyGradAscent G (constantLearningRate (J θ_star) (J θ₀) L σ w_high K)
        θ₀ k
      w_low * ∫ ω, ‖∇ J (θ_k ω)‖ ^ 2 ∂μ ≤ ∫ ω, ⟪∇ J (θ_k ω), G k (θ_k ω) ω⟫_ℝ ∂μ)
    (hsecond : ∀ k < K,
      let J := offPolicyObjective len R π_on π_guide φ γ
      let θ_k := stochPolicyGradAscent G (constantLearningRate (J θ_star) (J θ₀) L σ w_high K)
        θ₀ k
      ∫ ω, ‖G k (θ_k ω) ω‖ ^ 2 ∂μ ≤ w_high * σ ^ 2) :
    let J := offPolicyObjective len R π_on π_guide φ γ
    let α := constantLearningRate (J θ_star) (J θ₀) L σ w_high K
    (Finset.univ : Finset (Fin K)).inf' Finset.univ_nonempty
        (fun k ↦ ∫ ω, ‖∇ J (stochPolicyGradAscent G α θ₀ k ω)‖ ^ 2 ∂μ) ≤
      w_low⁻¹ * Real.sqrt (2 * (J θ_star - J θ₀) * L * w_high / (K : ℝ)) * σ := by
  have hsm := isLipschitzSmooth_offPolicyObjective hlen R π_on π_guide φ hterm
  exact min_expected_grad_norm_sq_le_of_isLipschitzSmooth
    hsm hL hσ hopt hw_low hw_high hint_J hint_inner hint_norm halign hsecond

/-- Stochastic policy-gradient convergence bound for `mixedObjective1`. -/
theorem mixedObjective1_min_expected_grad_norm_sq_le {Ω ι_on ι_off : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι_on] [Fintype ι_off]
    {len_on : ι_on → ℕ} {R_on : ι_on → ℝ} {π_on π_old : E → ι_on → ℕ → ℝ} {θ_old : E} {ε : ℝ}
    {len_off : ι_off → ℕ} {R_off : ι_off → ℝ} {π_on_off π_guide : E → ι_off → ℕ → ℝ} {φ : E}
    {γ L σ w_low w_high : ℝ} {G : ℕ → E → Ω → E} {θ₀ θ_star : E} {K : ℕ} [NeZero K]
    (h_on : IsLipschitzSmooth (onPolicyObjective len_on R_on π_on π_old θ_old ε) L)
    (h_off : IsLipschitzSmooth (offPolicyObjective len_off R_off π_on_off π_guide φ γ) L)
    (hL : 0 < L) (hσ : 0 < σ)
    (hopt : ∀ θ : E,
      mixedObjective1 len_on R_on π_on π_old θ_old ε len_off R_off π_on_off π_guide φ γ θ ≤
        mixedObjective1 len_on R_on π_on π_old θ_old ε len_off R_off π_on_off π_guide φ γ θ_star)
    (hw_low : 0 < w_low) (hw_high : 0 < w_high)
    (hint_J : ∀ k ≤ K, Integrable (fun ω ↦
      let J := mixedObjective1 len_on R_on π_on π_old θ_old ε
        len_off R_off π_on_off π_guide φ γ
      J (stochPolicyGradAscent G (constantLearningRate (J θ_star) (J θ₀) L σ w_high K)
        θ₀ k ω)) μ)
    (hint_inner : ∀ k < K, Integrable (fun ω ↦
      let J := mixedObjective1 len_on R_on π_on π_old θ_old ε
        len_off R_off π_on_off π_guide φ γ
      let θ_k := stochPolicyGradAscent G (constantLearningRate (J θ_star) (J θ₀) L σ w_high K)
        θ₀ k ω
      ⟪∇ J θ_k, G k θ_k ω⟫_ℝ) μ)
    (hint_norm : ∀ k < K, Integrable (fun ω ↦
      let J := mixedObjective1 len_on R_on π_on π_old θ_old ε
        len_off R_off π_on_off π_guide φ γ
      let θ_k := stochPolicyGradAscent G (constantLearningRate (J θ_star) (J θ₀) L σ w_high K)
        θ₀ k ω
      ‖G k θ_k ω‖ ^ 2) μ)
    (halign : ∀ k < K,
      let J := mixedObjective1 len_on R_on π_on π_old θ_old ε
        len_off R_off π_on_off π_guide φ γ
      let θ_k := stochPolicyGradAscent G (constantLearningRate (J θ_star) (J θ₀) L σ w_high K)
        θ₀ k
      w_low * ∫ ω, ‖∇ J (θ_k ω)‖ ^ 2 ∂μ ≤ ∫ ω, ⟪∇ J (θ_k ω), G k (θ_k ω) ω⟫_ℝ ∂μ)
    (hsecond : ∀ k < K,
      let J := mixedObjective1 len_on R_on π_on π_old θ_old ε
        len_off R_off π_on_off π_guide φ γ
      let θ_k := stochPolicyGradAscent G (constantLearningRate (J θ_star) (J θ₀) L σ w_high K)
        θ₀ k
      ∫ ω, ‖G k (θ_k ω) ω‖ ^ 2 ∂μ ≤ w_high * σ ^ 2) :
    let J := mixedObjective1 len_on R_on π_on π_old θ_old ε len_off R_off π_on_off π_guide φ γ
    let α := constantLearningRate (J θ_star) (J θ₀) L σ w_high K
    (Finset.univ : Finset (Fin K)).inf' Finset.univ_nonempty
        (fun k ↦ ∫ ω, ‖∇ J (stochPolicyGradAscent G α θ₀ k ω)‖ ^ 2 ∂μ) ≤
      w_low⁻¹ * Real.sqrt (2 * (J θ_star - J θ₀) * L * w_high / (K : ℝ)) * σ := by
  have hsm := isLipschitzSmooth_mixedObjective1 h_on h_off
  exact min_expected_grad_norm_sq_le_of_isLipschitzSmooth
    hsm hL hσ hopt hw_low hw_high hint_J hint_inner hint_norm halign hsecond

/-- Stochastic policy-gradient convergence bound for `mixedPoolObjective`. -/
theorem mixedPoolObjective_min_expected_grad_norm_sq_le {Ω ι_off ι_zero : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι_off] [Fintype ι_zero]
    {len_off : ι_off → ℕ} {len_zero : ι_zero → ℕ}
    (hoff : 0 < totalTokenCount len_off) (hzero : 0 < totalTokenCount len_zero)
    {R_off : ι_off → ℝ} {R_zero : ι_zero → ℝ}
    {π_off π_guide_off : E → ι_off → ℕ → ℝ} {π_zero π_guide_zero : E → ι_zero → ℕ → ℝ}
    {φ : E} {γ ε L σ w_low w_high : ℝ} {G : ℕ → E → Ω → E} {θ₀ θ_star : E} {K : ℕ} [NeZero K]
    (hJ₁ : IsLipschitzSmooth
      (method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ) L)
    (hJ₂ : IsLipschitzSmooth
      (method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε) L)
    (hL : 0 < L) (hσ : 0 < σ)
    (hopt : ∀ θ : E,
      mixedPoolObjective len_off len_zero R_off R_zero
          π_off π_guide_off π_zero π_guide_zero φ γ ε θ ≤
        mixedPoolObjective len_off len_zero R_off R_zero
          π_off π_guide_off π_zero π_guide_zero φ γ ε θ_star)
    (hw_low : 0 < w_low) (hw_high : 0 < w_high)
    (hint_J : ∀ k ≤ K, Integrable (fun ω ↦
      let J := mixedPoolObjective len_off len_zero R_off R_zero
        π_off π_guide_off π_zero π_guide_zero φ γ ε
      J (stochPolicyGradAscent G (constantLearningRate (J θ_star) (J θ₀) L σ w_high K)
        θ₀ k ω)) μ)
    (hint_inner : ∀ k < K, Integrable (fun ω ↦
      let J := mixedPoolObjective len_off len_zero R_off R_zero
        π_off π_guide_off π_zero π_guide_zero φ γ ε
      let θ_k := stochPolicyGradAscent G (constantLearningRate (J θ_star) (J θ₀) L σ w_high K)
        θ₀ k ω
      ⟪∇ J θ_k, G k θ_k ω⟫_ℝ) μ)
    (hint_norm : ∀ k < K, Integrable (fun ω ↦
      let J := mixedPoolObjective len_off len_zero R_off R_zero
        π_off π_guide_off π_zero π_guide_zero φ γ ε
      let θ_k := stochPolicyGradAscent G (constantLearningRate (J θ_star) (J θ₀) L σ w_high K)
        θ₀ k ω
      ‖G k θ_k ω‖ ^ 2) μ)
    (halign : ∀ k < K,
      let J := mixedPoolObjective len_off len_zero R_off R_zero
        π_off π_guide_off π_zero π_guide_zero φ γ ε
      let θ_k := stochPolicyGradAscent G (constantLearningRate (J θ_star) (J θ₀) L σ w_high K)
        θ₀ k
      w_low * ∫ ω, ‖∇ J (θ_k ω)‖ ^ 2 ∂μ ≤ ∫ ω, ⟪∇ J (θ_k ω), G k (θ_k ω) ω⟫_ℝ ∂μ)
    (hsecond : ∀ k < K,
      let J := mixedPoolObjective len_off len_zero R_off R_zero
        π_off π_guide_off π_zero π_guide_zero φ γ ε
      let θ_k := stochPolicyGradAscent G (constantLearningRate (J θ_star) (J θ₀) L σ w_high K)
        θ₀ k
      ∫ ω, ‖G k (θ_k ω) ω‖ ^ 2 ∂μ ≤ w_high * σ ^ 2) :
    let J := mixedPoolObjective len_off len_zero R_off R_zero
      π_off π_guide_off π_zero π_guide_zero φ γ ε
    let α := constantLearningRate (J θ_star) (J θ₀) L σ w_high K
    (Finset.univ : Finset (Fin K)).inf' Finset.univ_nonempty
        (fun k ↦ ∫ ω, ‖∇ J (stochPolicyGradAscent G α θ₀ k ω)‖ ^ 2 ∂μ) ≤
      w_low⁻¹ * Real.sqrt (2 * (J θ_star - J θ₀) * L * w_high / (K : ℝ)) * σ := by
  have hsm := isLipschitzSmooth_mixedPoolObjective hoff hzero hJ₁ hJ₂
  exact min_expected_grad_norm_sq_le_of_isLipschitzSmooth
    hsm hL hσ hopt hw_low hw_high hint_J hint_inner hint_norm halign hsecond

/-- Stochastic policy-gradient convergence bound for `mixedObjective2`. -/
theorem mixedObjective2_min_expected_grad_norm_sq_le {Ω ι_on ι_off ι_zero : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype ι_on] [Fintype ι_off] [Fintype ι_zero]
    {len_on : ι_on → ℕ} {R_on : ι_on → ℝ} {π_on π_old : E → ι_on → ℕ → ℝ} {θ_old : E}
    {len_off : ι_off → ℕ} {len_zero : ι_zero → ℕ}
    (hoff : 0 < totalTokenCount len_off) (hzero : 0 < totalTokenCount len_zero)
    {R_off : ι_off → ℝ} {R_zero : ι_zero → ℝ}
    {π_off π_guide_off : E → ι_off → ℕ → ℝ} {π_zero π_guide_zero : E → ι_zero → ℕ → ℝ}
    {φ : E} {γ ε L σ w_low w_high : ℝ} {G : ℕ → E → Ω → E} {θ₀ θ_star : E} {K : ℕ} [NeZero K]
    (h_on : IsLipschitzSmooth (onPolicyObjective len_on R_on π_on π_old θ_old ε) L)
    (hJ₁ : IsLipschitzSmooth
      (method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ) L)
    (hJ₂ : IsLipschitzSmooth
      (method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε) L)
    (hL : 0 < L) (hσ : 0 < σ)
    (hopt : ∀ θ : E,
      mixedObjective2 len_on R_on π_on π_old θ_old
          len_off len_zero R_off R_zero π_off π_guide_off π_zero π_guide_zero φ γ ε θ ≤
        mixedObjective2 len_on R_on π_on π_old θ_old
          len_off len_zero R_off R_zero π_off π_guide_off π_zero π_guide_zero φ γ ε θ_star)
    (hw_low : 0 < w_low) (hw_high : 0 < w_high)
    (hint_J : ∀ k ≤ K, Integrable (fun ω ↦
      let J := mixedObjective2 len_on R_on π_on π_old θ_old
        len_off len_zero R_off R_zero π_off π_guide_off π_zero π_guide_zero φ γ ε
      J (stochPolicyGradAscent G (constantLearningRate (J θ_star) (J θ₀) L σ w_high K)
        θ₀ k ω)) μ)
    (hint_inner : ∀ k < K, Integrable (fun ω ↦
      let J := mixedObjective2 len_on R_on π_on π_old θ_old
        len_off len_zero R_off R_zero π_off π_guide_off π_zero π_guide_zero φ γ ε
      let θ_k := stochPolicyGradAscent G (constantLearningRate (J θ_star) (J θ₀) L σ w_high K)
        θ₀ k ω
      ⟪∇ J θ_k, G k θ_k ω⟫_ℝ) μ)
    (hint_norm : ∀ k < K, Integrable (fun ω ↦
      let J := mixedObjective2 len_on R_on π_on π_old θ_old
        len_off len_zero R_off R_zero π_off π_guide_off π_zero π_guide_zero φ γ ε
      let θ_k := stochPolicyGradAscent G (constantLearningRate (J θ_star) (J θ₀) L σ w_high K)
        θ₀ k ω
      ‖G k θ_k ω‖ ^ 2) μ)
    (halign : ∀ k < K,
      let J := mixedObjective2 len_on R_on π_on π_old θ_old
        len_off len_zero R_off R_zero π_off π_guide_off π_zero π_guide_zero φ γ ε
      let θ_k := stochPolicyGradAscent G (constantLearningRate (J θ_star) (J θ₀) L σ w_high K)
        θ₀ k
      w_low * ∫ ω, ‖∇ J (θ_k ω)‖ ^ 2 ∂μ ≤ ∫ ω, ⟪∇ J (θ_k ω), G k (θ_k ω) ω⟫_ℝ ∂μ)
    (hsecond : ∀ k < K,
      let J := mixedObjective2 len_on R_on π_on π_old θ_old
        len_off len_zero R_off R_zero π_off π_guide_off π_zero π_guide_zero φ γ ε
      let θ_k := stochPolicyGradAscent G (constantLearningRate (J θ_star) (J θ₀) L σ w_high K)
        θ₀ k
      ∫ ω, ‖G k (θ_k ω) ω‖ ^ 2 ∂μ ≤ w_high * σ ^ 2) :
    let J := mixedObjective2 len_on R_on π_on π_old θ_old
      len_off len_zero R_off R_zero π_off π_guide_off π_zero π_guide_zero φ γ ε
    let α := constantLearningRate (J θ_star) (J θ₀) L σ w_high K
    (Finset.univ : Finset (Fin K)).inf' Finset.univ_nonempty
        (fun k ↦ ∫ ω, ‖∇ J (stochPolicyGradAscent G α θ₀ k ω)‖ ^ 2 ∂μ) ≤
      w_low⁻¹ * Real.sqrt (2 * (J θ_star - J θ₀) * L * w_high / (K : ℝ)) * σ := by
  have hsm := isLipschitzSmooth_mixedObjective2 hoff hzero h_on hJ₁ hJ₂
  exact min_expected_grad_norm_sq_le_of_isLipschitzSmooth
    hsm hL hσ hopt hw_low hw_high hint_J hint_inner hint_norm halign hsecond

/-- Deterministic policy-gradient convergence bound for `offPolicyObjective` with
$0 < \underline{w} \le w_k \le \bar{w} \le 1$. -/
theorem offPolicyObjective_min_grad_norm_sq_le {ι : Type*} [Fintype ι] {len : ι → ℕ}
    (hlen : 0 < totalTokenCount len) {R : ι → ℝ} {π_on π_guide : E → ι → ℕ → ℝ} {φ : E}
    {γ L σ w_low w_high : ℝ} {w : ℕ → ℝ} {θ₀ θ_star : E} {K : ℕ} [NeZero K]
    (hterm : ∀ j : ι, ∀ t ∈ Finset.range (len j),
      IsLipschitzSmooth
        (fun θ ↦ shapingFun γ (tokenImportanceRatio π_on π_guide θ φ j t) *
          normalizedAdvantage R j) L)
    (hbdd : ∀ j : ι, ∀ t ∈ Finset.range (len j),
      HasBoundedGradient
        (fun θ ↦ shapingFun γ (tokenImportanceRatio π_on π_guide θ φ j t) *
          normalizedAdvantage R j) σ)
    (hL : 0 < L) (hσ : 0 < σ)
    (hopt : ∀ θ : E,
      offPolicyObjective len R π_on π_guide φ γ θ ≤
        offPolicyObjective len R π_on π_guide φ γ θ_star)
    (hw_low : 0 < w_low) (hw_le_one : w_high ≤ 1)
    (hw_mem : ∀ k < K, w k ∈ Icc w_low w_high) :
    let J := offPolicyObjective len R π_on π_guide φ γ
    let α := constantLearningRate (J θ_star) (J θ₀) L σ w_high K
    (Finset.univ : Finset (Fin K)).inf' Finset.univ_nonempty
        (fun k ↦ ‖∇ J (policyGradientIterates J α w θ₀ k)‖ ^ 2) ≤
      w_low⁻¹ * Real.sqrt (2 * (J θ_star - J θ₀) * L * w_high / (K : ℝ)) * σ := by
  have hsm := isLipschitzSmooth_offPolicyObjective hlen R π_on π_guide φ hterm
  have hbddJ := hasBoundedGradient_offPolicyObjective hlen R π_on π_guide φ
    (fun j t ht ↦ ((isLipschitzSmooth_iff _ L).mp (hterm j t ht)).2.1) hbdd
  exact min_grad_norm_sq_le_of_isLipschitzSmooth_and_bdd
    hsm hL hbddJ hσ hopt hw_low hw_le_one hw_mem

/-- Deterministic policy-gradient convergence bound for `mixedObjective1` with
$0 < \underline{w} \le w_k \le \bar{w} \le 1$. -/
theorem mixedObjective1_min_grad_norm_sq_le {ι_on ι_off : Type*} [Fintype ι_on] [Fintype ι_off]
    {len_on : ι_on → ℕ} {R_on : ι_on → ℝ} {π_on π_old : E → ι_on → ℕ → ℝ} {θ_old : E} {ε : ℝ}
    {len_off : ι_off → ℕ} {R_off : ι_off → ℝ} {π_on_off π_guide : E → ι_off → ℕ → ℝ} {φ : E}
    {γ L σ w_low w_high : ℝ} {w : ℕ → ℝ} {θ₀ θ_star : E} {K : ℕ} [NeZero K]
    (h_on : IsLipschitzSmooth (onPolicyObjective len_on R_on π_on π_old θ_old ε) L)
    (h_off : IsLipschitzSmooth (offPolicyObjective len_off R_off π_on_off π_guide φ γ) L)
    (hbdd_on : HasBoundedGradient (onPolicyObjective len_on R_on π_on π_old θ_old ε) σ)
    (hbdd_off : HasBoundedGradient (offPolicyObjective len_off R_off π_on_off π_guide φ γ) σ)
    (hL : 0 < L) (hσ : 0 < σ)
    (hopt : ∀ θ : E,
      mixedObjective1 len_on R_on π_on π_old θ_old ε len_off R_off π_on_off π_guide φ γ θ ≤
        mixedObjective1 len_on R_on π_on π_old θ_old ε len_off R_off π_on_off π_guide φ γ θ_star)
    (hw_low : 0 < w_low) (hw_le_one : w_high ≤ 1)
    (hw_mem : ∀ k < K, w k ∈ Icc w_low w_high) :
    let J := mixedObjective1 len_on R_on π_on π_old θ_old ε len_off R_off π_on_off π_guide φ γ
    let α := constantLearningRate (J θ_star) (J θ₀) L σ w_high K
    (Finset.univ : Finset (Fin K)).inf' Finset.univ_nonempty
        (fun k ↦ ‖∇ J (policyGradientIterates J α w θ₀ k)‖ ^ 2) ≤
      w_low⁻¹ * Real.sqrt (2 * (J θ_star - J θ₀) * L * w_high / (K : ℝ)) * σ := by
  have hsm := isLipschitzSmooth_mixedObjective1 h_on h_off
  have hbddJ := hasBoundedGradient_mixedObjective1
    ((isLipschitzSmooth_iff _ L).mp h_on).2.1
    ((isLipschitzSmooth_iff _ L).mp h_off).2.1 hbdd_on hbdd_off
  exact min_grad_norm_sq_le_of_isLipschitzSmooth_and_bdd
    hsm hL hbddJ hσ hopt hw_low hw_le_one hw_mem

/-- Deterministic policy-gradient convergence bound for `mixedPoolObjective` with
$0 < \underline{w} \le w_k \le \bar{w} \le 1$. -/
theorem mixedPoolObjective_min_grad_norm_sq_le {ι_off ι_zero : Type*} [Fintype ι_off]
    [Fintype ι_zero] {len_off : ι_off → ℕ} {len_zero : ι_zero → ℕ}
    (hoff : 0 < totalTokenCount len_off) (hzero : 0 < totalTokenCount len_zero)
    {R_off : ι_off → ℝ} {R_zero : ι_zero → ℝ}
    {π_off π_guide_off : E → ι_off → ℕ → ℝ} {π_zero π_guide_zero : E → ι_zero → ℕ → ℝ}
    {φ : E} {γ ε L σ w_low w_high : ℝ} {w : ℕ → ℝ} {θ₀ θ_star : E} {K : ℕ} [NeZero K]
    (hJ₁ : IsLipschitzSmooth
      (method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ) L)
    (hJ₂ : IsLipschitzSmooth
      (method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε) L)
    (hbdd₁ : HasBoundedGradient
      (method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ) σ)
    (hbdd₂ : HasBoundedGradient
      (method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε) σ)
    (hL : 0 < L) (hσ : 0 < σ)
    (hopt : ∀ θ : E,
      mixedPoolObjective len_off len_zero R_off R_zero
          π_off π_guide_off π_zero π_guide_zero φ γ ε θ ≤
        mixedPoolObjective len_off len_zero R_off R_zero
          π_off π_guide_off π_zero π_guide_zero φ γ ε θ_star)
    (hw_low : 0 < w_low) (hw_le_one : w_high ≤ 1)
    (hw_mem : ∀ k < K, w k ∈ Icc w_low w_high) :
    let J := mixedPoolObjective len_off len_zero R_off R_zero
      π_off π_guide_off π_zero π_guide_zero φ γ ε
    let α := constantLearningRate (J θ_star) (J θ₀) L σ w_high K
    (Finset.univ : Finset (Fin K)).inf' Finset.univ_nonempty
        (fun k ↦ ‖∇ J (policyGradientIterates J α w θ₀ k)‖ ^ 2) ≤
      w_low⁻¹ * Real.sqrt (2 * (J θ_star - J θ₀) * L * w_high / (K : ℝ)) * σ := by
  have hsm := isLipschitzSmooth_mixedPoolObjective hoff hzero hJ₁ hJ₂
  have hbddJ := hasBoundedGradient_mixedPoolObjective hoff hzero
    ((isLipschitzSmooth_iff _ L).mp hJ₁).2.1
    ((isLipschitzSmooth_iff _ L).mp hJ₂).2.1 hbdd₁ hbdd₂
  exact min_grad_norm_sq_le_of_isLipschitzSmooth_and_bdd
    hsm hL hbddJ hσ hopt hw_low hw_le_one hw_mem

/-- Deterministic policy-gradient convergence bound for `mixedObjective2` with
$0 < \underline{w} \le w_k \le \bar{w} \le 1$. -/
theorem mixedObjective2_min_grad_norm_sq_le {ι_on ι_off ι_zero : Type*}
    [Fintype ι_on] [Fintype ι_off] [Fintype ι_zero]
    {len_on : ι_on → ℕ} {R_on : ι_on → ℝ} {π_on π_old : E → ι_on → ℕ → ℝ} {θ_old : E}
    {len_off : ι_off → ℕ} {len_zero : ι_zero → ℕ}
    (hoff : 0 < totalTokenCount len_off) (hzero : 0 < totalTokenCount len_zero)
    {R_off : ι_off → ℝ} {R_zero : ι_zero → ℝ}
    {π_off π_guide_off : E → ι_off → ℕ → ℝ} {π_zero π_guide_zero : E → ι_zero → ℕ → ℝ}
    {φ : E} {γ ε L σ w_low w_high : ℝ} {w : ℕ → ℝ} {θ₀ θ_star : E} {K : ℕ} [NeZero K]
    (h_on : IsLipschitzSmooth (onPolicyObjective len_on R_on π_on π_old θ_old ε) L)
    (hJ₁ : IsLipschitzSmooth
      (method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ) L)
    (hJ₂ : IsLipschitzSmooth
      (method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε) L)
    (hbdd_on : HasBoundedGradient (onPolicyObjective len_on R_on π_on π_old θ_old ε) σ)
    (hbdd₁ : HasBoundedGradient
      (method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ) σ)
    (hbdd₂ : HasBoundedGradient
      (method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε) σ)
    (hL : 0 < L) (hσ : 0 < σ)
    (hopt : ∀ θ : E,
      mixedObjective2 len_on R_on π_on π_old θ_old
          len_off len_zero R_off R_zero π_off π_guide_off π_zero π_guide_zero φ γ ε θ ≤
        mixedObjective2 len_on R_on π_on π_old θ_old
          len_off len_zero R_off R_zero π_off π_guide_off π_zero π_guide_zero φ γ ε θ_star)
    (hw_low : 0 < w_low) (hw_le_one : w_high ≤ 1)
    (hw_mem : ∀ k < K, w k ∈ Icc w_low w_high) :
    let J := mixedObjective2 len_on R_on π_on π_old θ_old
      len_off len_zero R_off R_zero π_off π_guide_off π_zero π_guide_zero φ γ ε
    let α := constantLearningRate (J θ_star) (J θ₀) L σ w_high K
    (Finset.univ : Finset (Fin K)).inf' Finset.univ_nonempty
        (fun k ↦ ‖∇ J (policyGradientIterates J α w θ₀ k)‖ ^ 2) ≤
      w_low⁻¹ * Real.sqrt (2 * (J θ_star - J θ₀) * L * w_high / (K : ℝ)) * σ := by
  have hsm := isLipschitzSmooth_mixedObjective2 hoff hzero h_on hJ₁ hJ₂
  have hbddJ := hasBoundedGradient_mixedObjective2 hoff hzero
    ((isLipschitzSmooth_iff _ L).mp h_on).2.1
    ((isLipschitzSmooth_iff _ L).mp hJ₁).2.1
    ((isLipschitzSmooth_iff _ L).mp hJ₂).2.1 hbdd_on hbdd₁ hbdd₂
  exact min_grad_norm_sq_le_of_isLipschitzSmooth_and_bdd
    hsm hL hbddJ hσ hopt hw_low hw_le_one hw_mem

end ConvergenceCorollaries

end Papers.arxiv_2507_12931
