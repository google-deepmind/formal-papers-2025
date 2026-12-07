module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Hoppe, Léo Baty, Louis Bouvier, Axel
   Parmentier, Maximilian Schiffer, "Structured Reinforcement Learning for Combinatorial
   Decision-Making", arXiv:2505.19053 (v2), https://arxiv.org/abs/2505.19053. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_19053.ActorAndGeometry
public import Papers.arxiv_2505_19053.SimplexDuality
public import Papers.arxiv_2505_19053.SparsePerturbation

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.Data.EReal.Operations
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Sampling-Based Static Primal–Dual Actor Update and Boundary Sharpness (`arXiv:2505.19053v2`)

Complete formalization of the static sampling-based primal–dual equivalence, Gaussian-smoothed
actor objective calculus, and exposed-face subdifferential boundary sharpness for
*Structured Reinforcement Learning for Combinatorial Decision-Making* (`arXiv:2505.19053v2`),
proved under standard Lean axioms:

1. **Critic score vector and empirical sparse boundary subdifferentials**: `criticScoreVec`,
   relative-boundary sparsity of `empiricalSimplexDist`
   (`empiricalSimplexDist_notMem_probSimplexInt_iff`,
   `empiricalSimplexDist_notMem_probSimplexInt_of_card_gt`), and the shifted extended-real
   negentropy subgradient formulas (`mem_extendedSubdiffNegentropy_empiricalSimplexDist_iff`,
   `shifted_empirical_subgradient_iff`).
2. **Sample partition normalization and recovery of the softmax target action**:
   `samplePartitionZ_eq_sum_exp`, `samplePartitionZ_pos`,
   `extendedGradNegentropyConj_empirical_add_criticScore_apply`,
   `actionMatrixOp_extendedGradNegentropyConj_empirical_eq_sum`,
   `sum_sampleMultiplicity_exp_div_eq_softmaxTargetAction`, and
   `actionMatrixOp_extendedGradNegentropyConj_empirical_eq_softmaxTargetAction`.
3. **Smoothness of the Gaussian-perturbed actor loss and dual update equivalence**:
   `perturbedActorLoss`, `convexOn_perturbedActorLoss`,
   `actionMatrixOp_perturbedArgmaxDist_eq_integral_coLayer`, `hasGradientAt_perturbedActorLoss`,
   `hasGradientAt_perturbedActorLoss_eq_integral`,
   `mem_subdifferential_sparsePerturbMomentReg_iff_isMinOn_fenchelYoungLoss`, and
   `mem_subdifferential_sparsePerturbMomentReg_iff_isMinOn_perturbedActorLoss`.
4. **Static primal–dual actor equivalence and exposed-face boundary sharpness**:
   `IsStaticPrimalDualStep`, `relation_primal_dual_static`,
   `exists_isStaticPrimalDualStep_of_surjective`,
   `subdifferential_sparsePerturbMomentReg_eq_empty_of_exposed`, and
   `not_exists_isStaticPrimalDualStep_fin2_single_sample`.

## Main declarations

- `Papers.«arxiv-2505.19053».criticScoreVec`,
  `Papers.«arxiv-2505.19053».empiricalSimplexDist_notMem_probSimplexInt_of_card_gt`,
  `Papers.«arxiv-2505.19053».shifted_empirical_subgradient_iff`, and
  `actionMatrixOp_extendedGradNegentropyConj_empirical_eq_softmaxTargetAction`
  (extended-real empirical score recovery).
- `Papers.«arxiv-2505.19053».perturbedActorLoss`,
  `Papers.«arxiv-2505.19053».convexOn_perturbedActorLoss`,
  `Papers.«arxiv-2505.19053».hasGradientAt_perturbedActorLoss`, and
  `mem_subdifferential_sparsePerturbMomentReg_iff_isMinOn_fenchelYoungLoss`
  (dual Fenchel–Young update equivalence).
- `Papers.«arxiv-2505.19053».IsStaticPrimalDualStep`,
  `Papers.«arxiv-2505.19053».relation_primal_dual_static`,
  `Papers.«arxiv-2505.19053».exists_isStaticPrimalDualStep_of_surjective`,
  `Papers.«arxiv-2505.19053».subdifferential_sparsePerturbMomentReg_eq_empty_of_exposed`,
  `Papers.«arxiv-2505.19053».not_exists_isStaticPrimalDualStep_fin2_single_sample`.

## Source correspondence

Anchored to `neurips_2025.tex` (`arXiv:2505.19053v2`):
- `\label{subsec:SRL}`, `\label{eq:FYloss_def}`, `\label{eq:target_action}`:
  `perturbedActorLoss`, `convexOn_perturbedActorLoss`, `hasGradientAt_perturbedActorLoss`,
  `hasGradientAt_perturbedActorLoss_eq_integral`.
- `\label{prop:relation_primal_dual_static}`, `\label{eq:primal_dual_theta_MC}`,
  `\label{eq:primal_dual_sampling}`, `\label{eq:primal_dual_empirical_dist}`,
  `\label{eq:primal_dual_score}`, `\label{eq:primal_dual_moment}`,
  `\label{eq:primal_dual_dual}`, and Appendix B.3: `criticScoreVec`,
  `IsStaticPrimalDualStep`, `relation_primal_dual_static`, and all step-by-step intermediate
  identities.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open TauCeti (fenchelConjugate subdifferential)
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2505_19053

/-! ### 1. Critic Score Vector and Empirical Sparse Boundary Subdifferentials -/

section EmpiricalBoundarySubdiff

variable {E : Type*}

/-- Critic score vector $\gamma_\beta = (Q(a))_{a \in \mathcal{A}} \in \mathbb{R}^{\mathcal{A}}$
evaluating a scalar action-value function `Q : E → ℝ` on each feasible action in `𝒜`. -/
noncomputable def criticScoreVec (𝒜 : Finset E) (Q : E → ℝ) : EuclideanSpace ℝ 𝒜 :=
  WithLp.toLp 2 (fun a : 𝒜 ↦ Q (a : E))

lemma criticScoreVec_def (𝒜 : Finset E) (Q : E → ℝ) :
    criticScoreVec 𝒜 Q = WithLp.toLp 2 (fun a : 𝒜 ↦ Q (a : E)) := by rfl

@[simp, grind =]
lemma criticScoreVec_apply (𝒜 : Finset E) (Q : E → ℝ) (a : 𝒜) :
    criticScoreVec 𝒜 Q a = Q (a : E) := by rfl

private lemma sampleMultiplicity_pos_iff {𝒜 : Finset E} {m : ℕ}
    (samples : Fin m → 𝒜) (a : 𝒜) :
    0 < sampleMultiplicity samples a ↔ ∃ i : Fin m, samples i = a := by
  rw [sampleMultiplicity_def, Set.ncard_pos (Set.toFinite _), Set.Nonempty]
  rfl

private lemma empiricalSimplexDist_eq_zero_iff {𝒜 : Finset E} {m : ℕ} [NeZero m]
    (samples : Fin m → 𝒜) (a : 𝒜) :
    empiricalSimplexDist samples a = 0 ↔ sampleMultiplicity samples a = 0 := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [empiricalSimplexDist_apply, mul_eq_zero, inv_eq_zero]
  simp [hm]

private lemma empiricalSimplexDist_pos_iff {𝒜 : Finset E} {m : ℕ} [NeZero m]
    (samples : Fin m → 𝒜) (a : 𝒜) :
    0 < empiricalSimplexDist samples a ↔ 0 < sampleMultiplicity samples a := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  rw [empiricalSimplexDist_apply, mul_pos_iff_of_pos_left (inv_pos.mpr hm), Nat.cast_pos]

/-- For a nonempty sample batch `samples : Fin m → 𝒜`, the empirical distribution
`empiricalSimplexDist samples` lies outside the relative interior `Convex.probSimplexInt 𝒜` if and
only if at least one action in `𝒜` has zero sample multiplicity. -/
theorem empiricalSimplexDist_notMem_probSimplexInt_iff {𝒜 : Finset E} {m : ℕ} [NeZero m]
    (samples : Fin m → 𝒜) :
    empiricalSimplexDist samples ∉ Convex.probSimplexInt 𝒜 ↔
      ∃ a : 𝒜, sampleMultiplicity samples a = 0 := by
  rw [Convex.mem_probSimplexInt_iff, not_and, not_forall]
  simp_rw [empiricalSimplexDist_pos_iff, Nat.not_lt, Nat.le_zero]
  exact ⟨fun h ↦ h (empiricalSimplexDist_mem_probSimplex samples), fun h _ ↦ h⟩

/-- Whenever `m < 𝒜.card`, the empirical distribution `empiricalSimplexDist samples` belongs to the
relative boundary `Convex.probSimplex 𝒜 \ Convex.probSimplexInt 𝒜` because at least one feasible
action goes unsampled. -/
theorem empiricalSimplexDist_notMem_probSimplexInt_of_card_gt {𝒜 : Finset E} {m : ℕ} [NeZero m]
    (samples : Fin m → 𝒜) (hm : m < 𝒜.card) :
    empiricalSimplexDist samples ∈ Convex.probSimplex 𝒜 \ Convex.probSimplexInt 𝒜 := by
  refine ⟨empiricalSimplexDist_mem_probSimplex samples, ?_⟩
  rw [empiricalSimplexDist_notMem_probSimplexInt_iff]
  by_contra! hpos
  have hle : 𝒜.card ≤ ∑ a : 𝒜, sampleMultiplicity samples a := by
    have hcard : 𝒜.card = ∑ _a : 𝒜, 1 := by simp
    rw [hcard]
    exact Finset.sum_le_sum fun a _ ↦ Nat.pos_iff_ne_zero.mpr (hpos a)
  rw [sum_sampleMultiplicity] at hle
  omega

/-- Extended-real negentropy subgradient characterization at `empiricalSimplexDist samples`:
$\gamma_m \in \partial \Omega_\Delta(\hat{q}_m)$ if and only if $\gamma_m(a) = -\infty$ whenever
$k_a = 0$ and $\gamma_m(a) = \alpha + \log k_a$ on $\{a \in \mathcal{A} \mid k_a > 0\}$ for some
constant $\alpha \in \mathbb{R}$. -/
theorem mem_extendedSubdiffNegentropy_empiricalSimplexDist_iff {𝒜 : Finset E} {m : ℕ} [NeZero m]
    (samples : Fin m → 𝒜) {γm : 𝒜 → EReal} :
    γm ∈ extendedSubdiffNegentropy 𝒜 (empiricalSimplexDist samples) ↔
      (∀ a : 𝒜, sampleMultiplicity samples a = 0 → γm a = ⊥) ∧
        ∃ α : ℝ, ∀ a : 𝒜, 0 < sampleMultiplicity samples a →
          γm a = ((α + Real.log (sampleMultiplicity samples a : ℝ) : ℝ) : EReal) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  rw [mem_extendedSubdiffNegentropy_iff_exists_const (empiricalSimplexDist_mem_probSimplex samples)]
  simp_rw [empiricalSimplexDist_eq_zero_iff, empiricalSimplexDist_pos_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    refine ⟨c - Real.log (m : ℝ), fun a ha ↦ ?_⟩
    have hk_ne : (sampleMultiplicity samples a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    rw [hc a ha, empiricalSimplexDist_apply, Real.log_mul (inv_ne_zero hm_pos.ne') hk_ne,
      Real.log_inv]
    congr 1; ring
  · rintro ⟨α, hα⟩
    refine ⟨α + Real.log (m : ℝ), fun a ha ↦ ?_⟩
    have hk_ne : (sampleMultiplicity samples a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    rw [hα a ha, empiricalSimplexDist_apply, Real.log_mul (inv_ne_zero hm_pos.ne') hk_ne,
      Real.log_inv]
    congr 1; ring

/-- Shifted extended-real subgradient formula: $\gamma_m \in \partial \Omega_\Delta(\hat{q}_m)$ if
and only if there exists $\alpha \in \mathbb{R}$ such that the critic-shifted score
$\gamma_m + \tau^{-1} \gamma_\beta$ equals $-\infty$ when $k_a = 0$ and
$\alpha + \log k_a + Q(a) / \tau$ when $k_a > 0$. -/
theorem shifted_empirical_subgradient_iff {𝒜 : Finset E} {m : ℕ} [NeZero m]
    (samples : Fin m → 𝒜) (Q : E → ℝ) (τ : ℝ) {γm : 𝒜 → EReal} :
    γm ∈ extendedSubdiffNegentropy 𝒜 (empiricalSimplexDist samples) ↔
      ∃ α : ℝ,
        (∀ a : 𝒜, sampleMultiplicity samples a = 0 →
          γm a + ((τ⁻¹ * criticScoreVec 𝒜 Q a : ℝ) : EReal) = ⊥) ∧
        (∀ a : 𝒜, 0 < sampleMultiplicity samples a →
          γm a + ((τ⁻¹ * criticScoreVec 𝒜 Q a : ℝ) : EReal) =
            ((α + Real.log (sampleMultiplicity samples a : ℝ) + Q (a : E) / τ : ℝ) : EReal)) := by
  rw [mem_extendedSubdiffNegentropy_empiricalSimplexDist_iff]
  constructor
  · rintro ⟨hbot, α, hα⟩
    refine ⟨α, fun a h0 ↦ by rw [hbot a h0, EReal.bot_add], fun a hp ↦ ?_⟩
    rw [hα a hp, criticScoreVec_apply, ← EReal.coe_add]
    congr 1; ring
  · rintro ⟨α, hbot, hα⟩
    refine ⟨fun a h0 ↦ ?_, α, fun a hp ↦ ?_⟩
    · specialize hbot a h0
      induction h : γm a with
      | bot => rfl
      | top => rw [h, EReal.top_add_coe] at hbot; simp at hbot
      | coe r => rw [h, ← EReal.coe_add] at hbot; exact absurd hbot (EReal.coe_ne_bot _)
    · specialize hα a hp
      rw [criticScoreVec_apply] at hα
      induction h : γm a with
      | bot => rw [h, EReal.bot_add] at hα; exact absurd hα (EReal.coe_ne_bot _).symm
      | top => rw [h, EReal.top_add_coe] at hα; exact absurd hα (EReal.coe_ne_top _).symm
      | coe r =>
        rw [h, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hα
        rw [EReal.coe_eq_coe_iff]; linarith [div_eq_inv_mul (Q (a : E)) τ]

/-! ### 2. Sample Partition Normalization and Recovery of `softmaxTargetAction` -/

/-- Fiberwise identity equating the multiplicity-weighted partition sum
$\mathcal{Z}_{m, \beta} = \sum_{a \in \mathcal{A}} k_a \exp(Q(a) / \tau)$ with the sample-indexed
sum $\sum_{i=1}^m \exp(Q(a_i) / \tau)$. -/
theorem samplePartitionZ_eq_sum_exp {𝒜 : Finset E} {m : ℕ} (samples : Fin m → 𝒜)
    (Q : E → ℝ) (τ : ℝ) :
    samplePartitionZ samples Q τ = ∑ i : Fin m, Real.exp (Q (samples i : E) / τ) := by
  classical
  rw [samplePartitionZ_def]
  have hterm (a : 𝒜) : (sampleMultiplicity samples a : ℝ) * Real.exp (Q (a : E) / τ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ samples i = a),
        Real.exp (Q (samples i : E) / τ) := by
    have hcard : sampleMultiplicity samples a =
        (Finset.univ.filter (fun i : Fin m ↦ samples i = a)).card := by
      rw [sampleMultiplicity_def, show {i : Fin m | samples i = a} =
          ((Finset.univ.filter (fun i : Fin m ↦ samples i = a)) : Set (Fin m)) by ext; simp,
        Set.ncard_coe_finset]
    rw [hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  simp_rw [hterm]
  exact Finset.sum_fiberwise (Finset.univ : Finset (Fin m)) samples
    (fun i ↦ Real.exp (Q (samples i : E) / τ))

/-- For any positive sample count `m`, the sample partition constant `samplePartitionZ samples Q τ`
is strictly positive. -/
theorem samplePartitionZ_pos {𝒜 : Finset E} {m : ℕ} [NeZero m] (samples : Fin m → 𝒜)
    (Q : E → ℝ) (τ : ℝ) :
    0 < samplePartitionZ samples Q τ := by
  rw [samplePartitionZ_eq_sum_exp]
  exact Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Evaluating `extendedGradNegentropyConj 𝒜` on $\gamma_m + \tau^{-1} \gamma_\beta$ for any
$\gamma_m \in \partial \Omega_\Delta(\hat{q}_m)$ yields the multiplicity-weighted Boltzmann
probabilities $k_a \exp(Q(a) / \tau) / \mathcal{Z}_{m, \beta}$. -/
theorem extendedGradNegentropyConj_empirical_add_criticScore_apply {𝒜 : Finset E} {m : ℕ}
    [NeZero m] (samples : Fin m → 𝒜) (Q : E → ℝ) (τ : ℝ) {γm : 𝒜 → EReal}
    (hγm : γm ∈ extendedSubdiffNegentropy 𝒜 (empiricalSimplexDist samples)) (a : 𝒜) :
    extendedGradNegentropyConj 𝒜
        (fun b ↦ γm b + ((τ⁻¹ * criticScoreVec 𝒜 Q b : ℝ) : EReal)) a =
      (sampleMultiplicity samples a : ℝ) * Real.exp (Q (a : E) / τ) /
        samplePartitionZ samples Q τ := by
  obtain ⟨α, hbot, hα⟩ := (shifted_empirical_subgradient_iff samples Q τ).mp hγm
  let w : 𝒜 → ℝ := fun b ↦ (sampleMultiplicity samples b : ℝ) * Real.exp (Q (b : E) / τ)
  have hw_nonneg : ∀ b : 𝒜, 0 ≤ w b := fun b ↦
    mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  let i₀ : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
  have hw_pos : ∃ b : 𝒜, 0 < w b := by
    refine ⟨samples i₀, mul_pos (Nat.cast_pos.mpr ?_) (Real.exp_pos _)⟩
    exact (sampleMultiplicity_pos_iff samples (samples i₀)).mpr ⟨i₀, rfl⟩
  have hdiv := (extendedGradNegentropyConj_eq_div_sum_of_log hw_nonneg hw_pos
    (c := α)
    (fun b hb0 ↦ by
      have hk0 : sampleMultiplicity samples b = 0 := by
        rcases mul_eq_zero.mp hb0 with hk | hexp
        · exact Nat.cast_eq_zero.mp hk
        · exact absurd hexp (Real.exp_ne_zero _)
      exact hbot b hk0)
    (fun b hbp ↦ by
      have hkp : 0 < sampleMultiplicity samples b := by
        by_contra hk0
        have h0 : sampleMultiplicity samples b = 0 := Nat.eq_zero_of_not_pos hk0
        simp [w, h0] at hbp
      have hk_ne : (sampleMultiplicity samples b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkp.ne'
      rw [hα b hkp]
      congr 1
      simp only [w, Real.log_mul hk_ne (Real.exp_ne_zero _), Real.log_exp]
      ring)).2.2 a
  rwa [← samplePartitionZ_def] at hdiv

end EmpiricalBoundarySubdiff

section SoftmaxTargetRecovery

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Applying `actionMatrixOp 𝒜` to the extended softmax distribution at
$\gamma_m + \tau^{-1} \gamma_\beta$ yields the multiplicity-weighted action sum
$\sum_{a \in \mathcal{A}} \frac{k_a \exp(Q(a) / \tau)}{\mathcal{Z}_{m, \beta}} a$. -/
theorem actionMatrixOp_extendedGradNegentropyConj_empirical_eq_sum {𝒜 : Finset E} {m : ℕ}
    [NeZero m] (samples : Fin m → 𝒜) (Q : E → ℝ) (τ : ℝ) {γm : 𝒜 → EReal}
    (hγm : γm ∈ extendedSubdiffNegentropy 𝒜 (empiricalSimplexDist samples)) :
    actionMatrixOp 𝒜 (extendedGradNegentropyConj 𝒜
        (fun b ↦ γm b + ((τ⁻¹ * criticScoreVec 𝒜 Q b : ℝ) : EReal))) =
      ∑ a : 𝒜, ((sampleMultiplicity samples a : ℝ) * Real.exp (Q (a : E) / τ) /
        samplePartitionZ samples Q τ) • (a : E) := by
  rw [actionMatrixOp_apply]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [extendedGradNegentropyConj_empirical_add_criticScore_apply samples Q τ hγm a]

/-- Re-indexing the multiplicity-weighted action average over distinct actions $a \in \mathcal{A}$
recovers the sample-wise softmax target action `softmaxTargetAction`. -/
theorem sum_sampleMultiplicity_exp_div_eq_softmaxTargetAction {𝒜 : Finset E} {m : ℕ}
    (samples : Fin m → 𝒜) (Q : E → ℝ) (τ : ℝ) :
    ∑ a : 𝒜, ((sampleMultiplicity samples a : ℝ) * Real.exp (Q (a : E) / τ) /
        samplePartitionZ samples Q τ) • (a : E) =
      softmaxTargetAction (fun i : Fin m ↦ (samples i : E)) Q τ := by
  classical
  rw [softmaxTargetAction_def]
  have hsoft (i : Fin m) :
      Finset.univ.softmax (fun j : Fin m ↦ Q (samples j : E) / τ) i =
        Real.exp (Q (samples i : E) / τ) / samplePartitionZ samples Q τ := by
    rw [Finset.softmax_apply, samplePartitionZ_eq_sum_exp]
  simp_rw [hsoft]
  have hterm (a : 𝒜) :
      ((sampleMultiplicity samples a : ℝ) * Real.exp (Q (a : E) / τ) /
          samplePartitionZ samples Q τ) • (a : E) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ samples i = a),
          (Real.exp (Q (samples i : E) / τ) / samplePartitionZ samples Q τ) • (samples i : E) := by
    have hcard : sampleMultiplicity samples a =
        (Finset.univ.filter (fun i : Fin m ↦ samples i = a)).card := by
      rw [sampleMultiplicity_def, show {i : Fin m | samples i = a} =
          ((Finset.univ.filter (fun i : Fin m ↦ samples i = a)) : Set (Fin m)) by ext; simp,
        Set.ncard_coe_finset]
    rw [mul_div_assoc, mul_smul, hcard, Nat.cast_smul_eq_nsmul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  simp_rw [hterm]
  exact Finset.sum_fiberwise (Finset.univ : Finset (Fin m)) samples
    (fun i ↦ (Real.exp (Q (samples i : E) / τ) / samplePartitionZ samples Q τ) • (samples i : E))

/-- **Primal moment update recovery**: for any empirical negentropy subgradient
$\gamma_m \in \partial \Omega_\Delta(\hat{q}_m)$, the primal moment update
$A \nabla \Omega_\Delta^*(\gamma_m + \tau^{-1} \gamma_\beta)$ equals the critic-weighted
`softmaxTargetAction` on the sampled actions. -/
theorem actionMatrixOp_extendedGradNegentropyConj_empirical_eq_softmaxTargetAction
    {𝒜 : Finset E} {m : ℕ} [NeZero m] (samples : Fin m → 𝒜) (Q : E → ℝ) (τ : ℝ)
    {γm : 𝒜 → EReal}
    (hγm : γm ∈ extendedSubdiffNegentropy 𝒜 (empiricalSimplexDist samples)) :
    actionMatrixOp 𝒜 (extendedGradNegentropyConj 𝒜
        (fun b ↦ γm b + ((τ⁻¹ * criticScoreVec 𝒜 Q b : ℝ) : EReal))) =
      softmaxTargetAction (fun i : Fin m ↦ (samples i : E)) Q τ :=
  (actionMatrixOp_extendedGradNegentropyConj_empirical_eq_sum samples Q τ hγm).trans
    (sum_sampleMultiplicity_exp_div_eq_softmaxTargetAction samples Q τ)

end SoftmaxTargetRecovery

/-! ### 3. Gaussian-Perturbed Actor Loss and Dual Update Equivalence -/

section PerturbedActorLoss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Gaussian-perturbed actor Fenchel–Young objective
$\mathbb{E}_Z[\max_{a \in \mathcal{A}} \langle \theta + \varepsilon Z, a \rangle] -
\langle \theta, \widehat{a} \rangle$ under $Z \sim \mathcal{N}(0, I)$. -/
noncomputable def perturbedActorLoss (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ)
    (θ aHat : E) : ℝ :=
  (∫ z, 𝒜.sup' h𝒜 (fun a ↦ ⟪θ + ε • z, a⟫_ℝ) ∂(stdGaussian E)) - ⟪θ, aHat⟫_ℝ

lemma perturbedActorLoss_def (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ) (θ aHat : E) :
    perturbedActorLoss 𝒜 h𝒜 ε θ aHat =
      (∫ z, 𝒜.sup' h𝒜 (fun a ↦ ⟪θ + ε • z, a⟫_ℝ) ∂(stdGaussian E)) - ⟪θ, aHat⟫_ℝ := by rfl

/-- Representation of `perturbedActorLoss` via `sparsePerturbPotential` and `scoreLiftOp`. -/
theorem perturbedActorLoss_eq_sparsePerturbPotential (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ)
    (θ aHat : E) :
    perturbedActorLoss 𝒜 h𝒜 ε θ aHat =
      sparsePerturbPotential 𝒜 h𝒜 ε (scoreLiftOp 𝒜 θ) - ⟪θ, aHat⟫_ℝ := by
  rw [perturbedActorLoss_def, sparsePerturbPotential_scoreLiftOp]

variable [BorelSpace E]

/-- Global convexity of
$\theta \mapsto \text{perturbedActorLoss}\;\mathcal{A}\;h\;\varepsilon\;\theta\;\widehat{a}$. -/
theorem convexOn_perturbedActorLoss (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ) (aHat : E) :
    ConvexOn ℝ Set.univ (fun θ ↦ perturbedActorLoss 𝒜 h𝒜 ε θ aHat) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ u v hu hv huv ↦ ?_⟩
  simp only [perturbedActorLoss_eq_sparsePerturbPotential, smul_eq_mul, inner_add_left,
    real_inner_smul_left, map_add, map_smul]
  have hconv := (convexOn_sparsePerturbPotential 𝒜 h𝒜 ε).2
    (Set.mem_univ (scoreLiftOp 𝒜 θ₁)) (Set.mem_univ (scoreLiftOp 𝒜 θ₂)) hu hv huv
  simp only [smul_eq_mul] at hconv
  linarith

/-- Expectation of the perturbed combinatorial optimization layer equals the moment pushforward of
`perturbedArgmaxDist`:
$\mathbb{E}_Z[f(\theta + \varepsilon Z)] = A \nabla \Omega_{\varepsilon, \Delta}^*(A^\top \theta)$.
-/
theorem actionMatrixOp_perturbedArgmaxDist_eq_integral_coLayer (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty)
    {ε : ℝ} (hε : ε ≠ 0) (θ : E) :
    actionMatrixOp 𝒜 (perturbedArgmaxDist 𝒜 h𝒜 ε (scoreLiftOp 𝒜 θ)) =
      ∫ z, coLayer 𝒜 h𝒜 (θ + ε • z) ∂(stdGaussian E) := by
  classical
  let S : 𝒜 → Set E := fun a ↦
    {z : E | ∀ b : 𝒜, ⟪θ, (b : E)⟫_ℝ + ε * ⟪z, (b : E)⟫_ℝ ≤
      ⟪θ, (a : E)⟫_ℝ + ε * ⟪z, (a : E)⟫_ℝ}
  have hS_meas (a : 𝒜) : MeasurableSet (S a) := by
    have heq : S a = ⋂ b : 𝒜,
        {z : E | ⟪θ, (b : E)⟫_ℝ + ε * ⟪z, (b : E)⟫_ℝ ≤
          ⟪θ, (a : E)⟫_ℝ + ε * ⟪z, (a : E)⟫_ℝ} := by
      ext z; simp [S]
    rw [heq]
    exact MeasurableSet.iInter fun b ↦ (isClosed_le
      (continuous_const.add (continuous_const.mul (continuous_id.inner continuous_const)))
      (continuous_const.add (continuous_const.mul
        (continuous_id.inner continuous_const)))).measurableSet
  have hint_ind (a : 𝒜) :
      Integrable (fun z : E ↦ (S a).indicator (fun _ ↦ (a : E)) z) (stdGaussian E) :=
    (integrable_const (a : E)).indicator (hS_meas a)
  have hae : ∀ᵐ z ∂(stdGaussian E),
      coLayer 𝒜 h𝒜 (θ + ε • z) = ∑ a : 𝒜, (S a).indicator (fun _ ↦ (a : E)) z := by
    filter_upwards [ae_stdGaussian_injective_perturbedScore 𝒜 hε (scoreLiftOp 𝒜 θ)] with z hz
    let c : 𝒜 := ⟨coLayer 𝒜 h𝒜 (θ + ε • z), coLayer_mem 𝒜 h𝒜 (θ + ε • z)⟩
    have hc_mem : z ∈ S c := fun b ↦ by
      have hsup := inner_coLayer_eq_sup' 𝒜 h𝒜 (θ + ε • z)
      have hle : ⟪θ + ε • z, (b : E)⟫_ℝ ≤ ⟪θ + ε • z, (c : E)⟫_ℝ := by
        change ⟪θ + ε • z, (b : E)⟫_ℝ ≤ ⟪θ + ε • z, coLayer 𝒜 h𝒜 (θ + ε • z)⟫_ℝ
        rw [hsup]
        exact Finset.le_sup' (fun d ↦ ⟪θ + ε • z, d⟫_ℝ) b.2
      simpa [inner_add_left, real_inner_smul_left] using hle
    have hnot_mem : ∀ a : 𝒜, a ≠ c → z ∉ S a := fun a hac hmem ↦ by
      have hle1 : scoreLiftOp 𝒜 θ a + ε * ⟪z, (a : E)⟫_ℝ ≤
          scoreLiftOp 𝒜 θ c + ε * ⟪z, (c : E)⟫_ℝ := by
        simpa [scoreLiftOp_apply] using hc_mem a
      have hle2 : scoreLiftOp 𝒜 θ c + ε * ⟪z, (c : E)⟫_ℝ ≤
          scoreLiftOp 𝒜 θ a + ε * ⟪z, (a : E)⟫_ℝ := by
        simpa [scoreLiftOp_apply] using hmem c
      exact hac (hz (le_antisymm hle1 hle2))
    rw [Finset.sum_eq_single c
      (fun a _ hac ↦ Set.indicator_of_notMem (hnot_mem a hac) (fun _ ↦ (a : E)))
      (fun hc_univ ↦ absurd (Finset.mem_univ c) hc_univ)]
    exact (Set.indicator_of_mem hc_mem (fun _ ↦ (c : E))).symm
  rw [integral_congr_ae hae, integral_finsetSum Finset.univ (fun a _ ↦ hint_ind a),
    actionMatrixOp_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_indicator (hS_meas a), setIntegral_const, perturbedArgmaxDist_apply]
  congr 1
  simp only [S, scoreLiftOp_apply]

/-- **Pathwise Fréchet gradient of `perturbedActorLoss`**: for $\varepsilon \ne 0$,
$\nabla_\theta \mathcal{L}_{\Omega_{\varepsilon, \mathcal{C}}}(\theta; \widehat{a}) =
A \nabla \Omega_{\varepsilon, \Delta}^*(A^\top \theta) - \widehat{a}$. -/
theorem hasGradientAt_perturbedActorLoss (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) {ε : ℝ} (hε : ε ≠ 0)
    (θ aHat : E) :
    HasGradientAt (fun θ' ↦ perturbedActorLoss 𝒜 h𝒜 ε θ' aHat)
      (actionMatrixOp 𝒜 (perturbedArgmaxDist 𝒜 h𝒜 ε (scoreLiftOp 𝒜 θ)) - aHat) θ := by
  have h1 : HasFDerivAt (fun θ' ↦ sparsePerturbPotential 𝒜 h𝒜 ε (scoreLiftOp 𝒜 θ'))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ 𝒜)
          (perturbedArgmaxDist 𝒜 h𝒜 ε (scoreLiftOp 𝒜 θ))).comp (scoreLiftOp 𝒜)) θ :=
    (hasGradientAt_sparsePerturbPotential 𝒜 h𝒜 hε (scoreLiftOp 𝒜 θ)).hasFDerivAt.comp θ
      (scoreLiftOp 𝒜).hasFDerivAt
  have h2 : HasFDerivAt (fun θ' : E ↦ ⟪θ', aHat⟫_ℝ) (innerSL ℝ aHat) θ := by
    simpa [innerSL_apply_apply, real_inner_comm] using (innerSL ℝ aHat).hasFDerivAt
  have hsub := h1.sub h2
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hsub.congr_of_eventuallyEq (Eventually.of_forall fun θ' ↦
    perturbedActorLoss_eq_sparsePerturbPotential 𝒜 h𝒜 ε θ' aHat)).congr_fderiv ?_
  ext v
  rw [sub_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, inner_sub_left,
    real_inner_comm (scoreLiftOp 𝒜 v) (perturbedArgmaxDist 𝒜 h𝒜 ε (scoreLiftOp 𝒜 θ)),
    inner_scoreLiftOp_eq_inner_actionMatrixOp,
    real_inner_comm (actionMatrixOp 𝒜 (perturbedArgmaxDist 𝒜 h𝒜 ε (scoreLiftOp 𝒜 θ))) v]

/-- Pathwise expectation gradient identity for `perturbedActorLoss`:
$\nabla_\theta \mathcal{L}_{\Omega_{\varepsilon, \mathcal{C}}}(\theta; \widehat{a}) =
\mathbb{E}_Z[f(\theta + \varepsilon Z)] - \widehat{a}$. -/
theorem hasGradientAt_perturbedActorLoss_eq_integral (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) {ε : ℝ}
    (hε : ε ≠ 0) (θ aHat : E) :
    HasGradientAt (fun θ' ↦ perturbedActorLoss 𝒜 h𝒜 ε θ' aHat)
      ((∫ z, coLayer 𝒜 h𝒜 (θ + ε • z) ∂(stdGaussian E)) - aHat) θ := by
  rw [← actionMatrixOp_perturbedArgmaxDist_eq_integral_coLayer 𝒜 h𝒜 hε θ]
  exact hasGradientAt_perturbedActorLoss 𝒜 h𝒜 hε θ aHat

/-- Dual update equivalence in terms of `fenchelYoungLoss`:
for $\mu \in \mathcal{C}$, $\theta \in \partial \Omega_{\varepsilon, \mathcal{C}}(\mu)$ if and
only if $\theta$ globally minimizes $\theta' \mapsto
\mathcal{L}_{\Omega_{\varepsilon, \mathcal{C}}}(\theta'; \mu)$. -/
theorem mem_subdifferential_sparsePerturbMomentReg_iff_isMinOn_fenchelYoungLoss
    (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ) {μ : E} (hμ : μ ∈ momentPolytope 𝒜) (θ : E) :
    θ ∈ subdifferential (innerₗ E) (sparsePerturbMomentReg 𝒜 h𝒜 ε) μ ↔
      IsMinOn (fun θ' ↦ fenchelYoungLoss (sparsePerturbMomentReg 𝒜 h𝒜 ε) θ' μ) Set.univ θ :=
  mem_subdifferential_iff_isMinOn_fenchelYoungLoss (inGamma0_sparsePerturbMomentReg 𝒜 h𝒜 ε)
    ((sparsePerturbMomentReg_ne_top_iff h𝒜 ε).mpr hμ) θ

/-- Dual update equivalence in terms of `perturbedActorLoss`: for $\mu \in \mathcal{C}$,
$\theta \in \partial \Omega_{\varepsilon, \mathcal{C}}(\mu)$ if and only if $\theta$ globally
minimizes $\theta' \mapsto \text{perturbedActorLoss}\;\mathcal{A}\;h\;\varepsilon\;\theta'\;\mu$.
-/
theorem mem_subdifferential_sparsePerturbMomentReg_iff_isMinOn_perturbedActorLoss
    (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ) {μ : E} (hμ : μ ∈ momentPolytope 𝒜) (θ : E) :
    θ ∈ subdifferential (innerₗ E) (sparsePerturbMomentReg 𝒜 h𝒜 ε) μ ↔
      IsMinOn (fun θ' ↦ perturbedActorLoss 𝒜 h𝒜 ε θ' μ) Set.univ θ := by
  rw [mem_subdifferential_sparsePerturbMomentReg_iff_isMinOn_fenchelYoungLoss 𝒜 h𝒜 ε hμ θ,
    isMinOn_univ_iff, isMinOn_univ_iff]
  have hbot : sparsePerturbMomentReg 𝒜 h𝒜 ε μ ≠ ⊥ :=
    (inGamma0_sparsePerturbMomentReg 𝒜 h𝒜 ε).ne_bot μ
  have htop : sparsePerturbMomentReg 𝒜 h𝒜 ε μ ≠ ⊤ :=
    (sparsePerturbMomentReg_ne_top_iff h𝒜 ε).mpr hμ
  let r : ℝ := (sparsePerturbMomentReg 𝒜 h𝒜 ε μ).toReal
  have hcoe : sparsePerturbMomentReg 𝒜 h𝒜 ε μ = (r : EReal) := (EReal.coe_toReal htop hbot).symm
  refine forall_congr' fun θ' ↦ ?_
  rw [fenchelYoungLoss_sparsePerturbMomentReg_eq, fenchelYoungLoss_sparsePerturbMomentReg_eq,
    hcoe, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, ← perturbedActorLoss_def,
    ← perturbedActorLoss_def]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end PerturbedActorLoss

/-! ### 4. Static Primal–Dual Equivalence and Exposed-Face Boundary Sharpness -/

section StaticPrimalDual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Static primal–dual update equations for empirical distribution `qHat`, extended negentropy
subgradient `γm`, primal moment target `μNext`, and dual score update `θNext`. -/
def IsStaticPrimalDualStep (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ) {m : ℕ}
    (Q : E → ℝ) (τ : ℝ) (samples : Fin m → 𝒜) (qHat : EuclideanSpace ℝ 𝒜)
    (γm : 𝒜 → EReal) (μNext θNext : E) : Prop :=
  qHat = empiricalSimplexDist samples ∧
    γm ∈ extendedSubdiffNegentropy 𝒜 qHat ∧
    μNext = actionMatrixOp 𝒜
      (extendedGradNegentropyConj 𝒜
        (fun b ↦ γm b + ((τ⁻¹ * criticScoreVec 𝒜 Q b : ℝ) : EReal))) ∧
    θNext ∈ subdifferential (innerₗ E) (sparsePerturbMomentReg 𝒜 h𝒜 ε) μNext

lemma isStaticPrimalDualStep_def (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ) {m : ℕ}
    (Q : E → ℝ) (τ : ℝ) (samples : Fin m → 𝒜) (qHat : EuclideanSpace ℝ 𝒜)
    (γm : 𝒜 → EReal) (μNext θNext : E) :
    IsStaticPrimalDualStep 𝒜 h𝒜 ε Q τ samples qHat γm μNext θNext =
      (qHat = empiricalSimplexDist samples ∧
        γm ∈ extendedSubdiffNegentropy 𝒜 qHat ∧
        μNext = actionMatrixOp 𝒜
          (extendedGradNegentropyConj 𝒜
            (fun b ↦ γm b + ((τ⁻¹ * criticScoreVec 𝒜 Q b : ℝ) : EReal))) ∧
        θNext ∈ subdifferential (innerₗ E) (sparsePerturbMomentReg 𝒜 h𝒜 ε) μNext) := by rfl

@[simp, grind =]
lemma isStaticPrimalDualStep_iff {𝒜 : Finset E} {h𝒜 : 𝒜.Nonempty} {ε : ℝ} {m : ℕ}
    {Q : E → ℝ} {τ : ℝ} {samples : Fin m → 𝒜} {qHat : EuclideanSpace ℝ 𝒜}
    {γm : 𝒜 → EReal} {μNext θNext : E} :
    IsStaticPrimalDualStep 𝒜 h𝒜 ε Q τ samples qHat γm μNext θNext ↔
      qHat = empiricalSimplexDist samples ∧
        γm ∈ extendedSubdiffNegentropy 𝒜 qHat ∧
        μNext = actionMatrixOp 𝒜
          (extendedGradNegentropyConj 𝒜
            (fun b ↦ γm b + ((τ⁻¹ * criticScoreVec 𝒜 Q b : ℝ) : EReal))) ∧
        θNext ∈ subdifferential (innerₗ E) (sparsePerturbMomentReg 𝒜 h𝒜 ε) μNext := by rfl

variable [BorelSpace E]

/-- **Static primal–dual actor equivalence**:
1. Drawing $m$ i.i.d. standard Gaussians $(Z_i)_{i \in [m]}$ and solving $f(\theta^{(t)} +
   \varepsilon Z_i)$ yields the exact i.i.d. sampling law $\nabla \Omega_{\varepsilon, \Delta}^*
   (A^\top \theta^{(t)})$.
2. For any sampled actions `samples : Fin m → 𝒜` ($m \ne 0$), an empirical distribution `qHat`
   and extended negentropy subgradient `γm` exist, and the extended primal moment update recovers
   $\mu^{(t+1)} = \widehat{a} \in \mathcal{C}$.
3. `IsStaticPrimalDualStep` holds if and only if `qHat` is the empirical distribution, `γm` is an
   extended negentropy subgradient, $\mu^{(t+1)}$ equals `softmaxTargetAction`, and $\theta^{(t+1)}$
   globally minimizes `fenchelYoungLoss` (equivalently `perturbedActorLoss`) toward $\widehat{a}$.
-/
theorem relation_primal_dual_static (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) {ε : ℝ} (hε : ε ≠ 0)
    (θCurr : E) {m : ℕ} [NeZero m] (Q : E → ℝ) (τ : ℝ) (samples : Fin m → 𝒜)
    (qHat : EuclideanSpace ℝ 𝒜) (γm : 𝒜 → EReal) (μNext θNext : E) :
    ((∀ as : Fin m → 𝒜,
        (Measure.pi (fun _ : Fin m ↦ stdGaussian E)).real
            {z : Fin m → E | ∀ i : Fin m, coLayer 𝒜 h𝒜 (θCurr + ε • z i) = (as i : E)} =
          ∏ i : Fin m, gradient
            (fun γ ↦ (fenchelConjugate (innerₗ (EuclideanSpace ℝ 𝒜))
              (sparsePerturbSimplexReg 𝒜 h𝒜 ε) γ).toReal) (scoreLiftOp 𝒜 θCurr) (as i)) ∧
      (∃ qHat₀ γm₀ μNext₀,
        qHat₀ = empiricalSimplexDist samples ∧
        γm₀ ∈ extendedSubdiffNegentropy 𝒜 qHat₀ ∧
        μNext₀ = actionMatrixOp 𝒜
          (extendedGradNegentropyConj 𝒜
            (fun b ↦ γm₀ b + ((τ⁻¹ * criticScoreVec 𝒜 Q b : ℝ) : EReal))) ∧
        μNext₀ = softmaxTargetAction (fun i : Fin m ↦ (samples i : E)) Q τ ∧
        μNext₀ ∈ momentPolytope 𝒜)) ∧
      (IsStaticPrimalDualStep 𝒜 h𝒜 ε Q τ samples qHat γm μNext θNext ↔
        qHat = empiricalSimplexDist samples ∧
        γm ∈ extendedSubdiffNegentropy 𝒜 qHat ∧
        μNext = softmaxTargetAction (fun i : Fin m ↦ (samples i : E)) Q τ ∧
        IsMinOn (fun θ ↦ fenchelYoungLoss (sparsePerturbMomentReg 𝒜 h𝒜 ε) θ
          (softmaxTargetAction (fun i : Fin m ↦ (samples i : E)) Q τ)) Set.univ θNext ∧
        IsMinOn (fun θ ↦ perturbedActorLoss 𝒜 h𝒜 ε θ
          (softmaxTargetAction (fun i : Fin m ↦ (samples i : E)) Q τ)) Set.univ θNext) := by
  have haHat_mem :
      softmaxTargetAction (fun i : Fin m ↦ (samples i : E)) Q τ ∈ momentPolytope 𝒜 :=
    softmaxTargetAction_mem_momentPolytope (fun i ↦ (samples i).2) Q τ
  refine ⟨⟨fun as ↦ pi_stdGaussian_real_coLayer_eq_prod_gradient 𝒜 h𝒜 hε θCurr as, ?_⟩, ?_⟩
  · obtain ⟨γm₀, hγm₀⟩ :=
      extendedSubdiffNegentropy_nonempty (empiricalSimplexDist_mem_probSimplex samples)
    refine ⟨empiricalSimplexDist samples, γm₀,
      actionMatrixOp 𝒜 (extendedGradNegentropyConj 𝒜
        (fun b ↦ γm₀ b + ((τ⁻¹ * criticScoreVec 𝒜 Q b : ℝ) : EReal))),
      rfl, hγm₀, rfl, ?_, ?_⟩
    · exact actionMatrixOp_extendedGradNegentropyConj_empirical_eq_softmaxTargetAction
        samples Q τ hγm₀
    · rw [actionMatrixOp_extendedGradNegentropyConj_empirical_eq_softmaxTargetAction
        samples Q τ hγm₀]
      exact haHat_mem
  · constructor
    · rintro ⟨rfl, hγm, hμ_eq, hθ⟩
      have hμ_target : μNext = softmaxTargetAction (fun i : Fin m ↦ (samples i : E)) Q τ :=
        hμ_eq.trans
          (actionMatrixOp_extendedGradNegentropyConj_empirical_eq_softmaxTargetAction
            samples Q τ hγm)
      rw [hμ_target] at hθ
      exact ⟨rfl, hγm, hμ_target,
        (mem_subdifferential_sparsePerturbMomentReg_iff_isMinOn_fenchelYoungLoss
          𝒜 h𝒜 ε haHat_mem θNext).mp hθ,
        (mem_subdifferential_sparsePerturbMomentReg_iff_isMinOn_perturbedActorLoss
          𝒜 h𝒜 ε haHat_mem θNext).mp hθ⟩
    · rintro ⟨rfl, hγm, rfl, hminFY, _⟩
      refine ⟨rfl, hγm,
        (actionMatrixOp_extendedGradNegentropyConj_empirical_eq_softmaxTargetAction
          samples Q τ hγm).symm,
        (mem_subdifferential_sparsePerturbMomentReg_iff_isMinOn_fenchelYoungLoss
          𝒜 h𝒜 ε haHat_mem θNext).mpr hminFY⟩

/-- **Existence of static primal–dual iterates under full action coverage**: whenever every
feasible action in $\mathcal{A}$ is sampled at least once (`Function.Surjective samples`), the
target action lies in the strict relative interior of the convex hull, so a dual iterate
$\theta^{(t+1)}$ satisfying `IsStaticPrimalDualStep` exists. -/
theorem exists_isStaticPrimalDualStep_of_surjective {𝒜 : Finset E} (h𝒜 : 𝒜.Nonempty) (ε : ℝ)
    {m : ℕ} [NeZero m] (Q : E → ℝ) (τ : ℝ) {samples : Fin m → 𝒜}
    (hsurj : Function.Surjective samples) :
    ∃ qHat γm μNext θNext, IsStaticPrimalDualStep 𝒜 h𝒜 ε Q τ samples qHat γm μNext θNext := by
  let qHat := empiricalSimplexDist samples
  obtain ⟨γm, hγm⟩ :=
    extendedSubdiffNegentropy_nonempty (empiricalSimplexDist_mem_probSimplex samples)
  let μNext := actionMatrixOp 𝒜 (extendedGradNegentropyConj 𝒜
    (fun b ↦ γm b + ((τ⁻¹ * criticScoreVec 𝒜 Q b : ℝ) : EReal)))
  let w : 𝒜 → ℝ := fun a ↦
    (sampleMultiplicity samples a : ℝ) * Real.exp (Q (a : E) / τ) / samplePartitionZ samples Q τ
  have hZ_pos : 0 < samplePartitionZ samples Q τ := samplePartitionZ_pos samples Q τ
  have hw_pos (a : 𝒜) : 0 < w a := by
    have hk : 0 < sampleMultiplicity samples a :=
      (sampleMultiplicity_pos_iff samples a).mpr (hsurj a)
    exact div_pos (mul_pos (Nat.cast_pos.mpr hk) (Real.exp_pos _)) hZ_pos
  have hw_sum : ∑ a : 𝒜, w a = 1 := by
    simp_rw [w, ← Finset.sum_div, ← samplePartitionZ_def]
    exact div_self hZ_pos.ne'
  have hμ_sum : μNext = ∑ a : 𝒜, w a • (a : E) :=
    actionMatrixOp_extendedGradNegentropyConj_empirical_eq_sum samples Q τ hγm
  obtain ⟨θNext, hθNext⟩ :=
    subdifferential_sparsePerturbMomentReg_nonempty_of_pos_weights h𝒜 ε hw_pos hw_sum hμ_sum
  exact ⟨qHat, γm, μNext, θNext, rfl, hγm, rfl, hθNext⟩

/-- **Exposed-face boundary sharpness**: when $\varepsilon \ne 0$, if $\mu \in \mathcal{C}$ lies
on an exposed supporting hyperplane $\{x \mid \langle v, x \rangle = M\}$ while some action
$b \in \mathcal{A}$ with nonempty strict normal cone satisfies $\langle v, b \rangle < M$, then
$\partial \Omega_{\varepsilon, \mathcal{C}}(\mu) = \emptyset$. -/
theorem subdifferential_sparsePerturbMomentReg_eq_empty_of_exposed {𝒜 : Finset E}
    (h𝒜 : 𝒜.Nonempty) {ε : ℝ} (hε : ε ≠ 0) {μ : E} (hμ : μ ∈ momentPolytope 𝒜)
    {v : E} {M : ℝ} (hle : ∀ a ∈ 𝒜, ⟪v, a⟫_ℝ ≤ M) (heq : ⟪v, μ⟫_ℝ = M)
    {b : E} (hb : b ∈ 𝒜) (hlt : ⟪v, b⟫_ℝ < M) (hcone : (strictNormalCone 𝒜 b).Nonempty) :
    subdifferential (innerₗ E) (sparsePerturbMomentReg 𝒜 h𝒜 ε) μ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro θ hθ
  have hmin : IsMinOn (fun θ' ↦ perturbedActorLoss 𝒜 h𝒜 ε θ' μ) Set.univ θ :=
    (mem_subdifferential_sparsePerturbMomentReg_iff_isMinOn_perturbedActorLoss
      𝒜 h𝒜 ε hμ θ).mp hθ
  have hgrad0 : actionMatrixOp 𝒜 (perturbedArgmaxDist 𝒜 h𝒜 ε (scoreLiftOp 𝒜 θ)) - μ = 0 := by
    have hf0 := (hmin.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero
      (hasGradientAt_perturbedActorLoss 𝒜 h𝒜 hε θ μ).hasFDerivAt
    exact (InnerProductSpace.toDual ℝ E).injective (by simpa using hf0)
  have hgrad_eq : actionMatrixOp 𝒜 (perturbedArgmaxDist 𝒜 h𝒜 ε (scoreLiftOp 𝒜 θ)) = μ :=
    sub_eq_zero.mp hgrad0
  let p := perturbedArgmaxDist 𝒜 h𝒜 ε (scoreLiftOp 𝒜 θ)
  have hp_mem : p ∈ Convex.probSimplex 𝒜 := perturbedArgmaxDist_mem_probSimplex 𝒜 h𝒜 hε _
  have hp_spec := Convex.mem_probSimplex_iff.mp hp_mem
  obtain ⟨u, hu⟩ := hcone
  let U : Set E := (fun z : E ↦ θ + ε • z) ⁻¹' strictNormalCone 𝒜 b
  have hU_open : IsOpen U := (isOpen_strictNormalCone 𝒜 b).preimage
    (continuous_const.add (continuous_const.smul continuous_id))
  let z₀ : E := ε⁻¹ • (u - θ)
  have hz₀ : z₀ ∈ U := by
    change θ + ε • (ε⁻¹ • (u - θ)) ∈ strictNormalCone 𝒜 b
    rwa [smul_smul, mul_inv_cancel₀ hε, one_smul, add_sub_cancel]
  have hU_pos : 0 < (stdGaussian E) U :=
    (Measure.mem_support_iff_forall z₀).mp
      (TauCeti.Probability.support_stdGaussian E ▸ Set.mem_univ z₀) U (hU_open.mem_nhds hz₀)
  have hU_sub : U ⊆ {z : E | coLayer 𝒜 h𝒜 (θ + ε • z) = b} := fun z hz ↦
    coLayer_eq_of_mem_strictNormalCone h𝒜 hb hz
  let bIdx : 𝒜 := ⟨b, hb⟩
  have hpb_pos : 0 < p bIdx := by
    change 0 < perturbedArgmaxDist 𝒜 h𝒜 ε (scoreLiftOp 𝒜 θ) bIdx
    rw [perturbedArgmaxDist_scoreLiftOp_apply 𝒜 h𝒜 hε θ bIdx, Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨lt_of_lt_of_le hU_pos (measure_mono hU_sub), measure_lt_top _ _⟩
  have hinner_lt : ⟪v, actionMatrixOp 𝒜 p⟫_ℝ < M := by
    rw [actionMatrixOp_apply, inner_sum]
    calc ∑ a : 𝒜, ⟪v, p a • (a : E)⟫_ℝ
        = ∑ a : 𝒜, p a * ⟪v, (a : E)⟫_ℝ :=
          Finset.sum_congr rfl fun a _ ↦ real_inner_smul_right v (a : E) (p a)
      _ < ∑ a : 𝒜, p a * M := by
          refine Finset.sum_lt_sum (fun a _ ↦ mul_le_mul_of_nonneg_left (hle a a.2) (hp_spec.1 a))
            ⟨bIdx, Finset.mem_univ bIdx, mul_lt_mul_of_pos_left hlt hpb_pos⟩
      _ = M := by rw [← Finset.sum_mul, hp_spec.2, one_mul]
  rw [hgrad_eq, heq] at hinner_lt
  exact lt_irrefl M hinner_lt

/-- **Single-sample counterexample on `{e₀, e₁}`**: with `m = 1` sample on a two-action set
$\mathcal{A} = \{e_0, e_1\} \subset \mathbb{R}^2$, no static primal–dual iterate satisfies
`IsStaticPrimalDualStep` when $\varepsilon \ne 0$. -/
theorem not_exists_isStaticPrimalDualStep_fin2_single_sample {ε : ℝ} (hε : ε ≠ 0)
    (Q : EuclideanSpace ℝ (Fin 2) → ℝ) (τ : ℝ) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let 𝒜 : Finset (EuclideanSpace ℝ (Fin 2)) := {e₀, e₁}
    ∀ (h𝒜 : 𝒜.Nonempty) (samples : Fin 1 → 𝒜) (qHat : EuclideanSpace ℝ 𝒜) (γm : 𝒜 → EReal)
      (μNext θNext : EuclideanSpace ℝ (Fin 2)),
      ¬ IsStaticPrimalDualStep 𝒜 h𝒜 ε Q τ samples qHat γm μNext θNext := by
  classical
  intro e₀ e₁ 𝒜 h𝒜 samples qHat γm μNext θNext hstep
  rcases isStaticPrimalDualStep_iff.mp hstep with ⟨rfl, hγm, hμ_eq, hθNext⟩
  have hμ_target : μNext = (samples 0 : EuclideanSpace ℝ (Fin 2)) := by
    rw [hμ_eq, actionMatrixOp_extendedGradNegentropyConj_empirical_eq_softmaxTargetAction
      samples Q τ hγm, softmaxTargetAction_def, Fin.sum_univ_one]
    have hsoft : Finset.univ.softmax (fun j : Fin 1 ↦ Q (samples j : EuclideanSpace ℝ (Fin 2)) / τ)
        0 = 1 := by
      have hs := Finset.sum_softmax (Finset.univ_nonempty (α := Fin 1))
        (fun j : Fin 1 ↦ Q (samples j : EuclideanSpace ℝ (Fin 2)) / τ)
      rwa [Fin.sum_univ_one] at hs
    rw [hsoft, one_smul]
  have he0_cone : e₀ ∈ strictNormalCone 𝒜 e₀ := by
    rw [mem_strictNormalCone_iff]; intro b hb hne
    rcases Finset.mem_insert.mp hb with rfl | hb1
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.mp hb1]; simp [e₀, e₁, PiLp.inner_apply]
  have he1_cone : e₁ ∈ strictNormalCone 𝒜 e₁ := by
    rw [mem_strictNormalCone_iff]; intro b hb hne
    rcases Finset.mem_insert.mp hb with rfl | hb1
    · simp [e₀, e₁, PiLp.inner_apply]
    · exact absurd (Finset.mem_singleton.mp hb1) hne
  have he0_inner : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
  have he1_inner : ⟪e₁, e₁⟫_ℝ = 1 := by simp [e₁]
  have he01_inner : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, PiLp.inner_apply]
  have he10_inner : ⟪e₁, e₀⟫_ℝ = 0 := by simp [e₀, e₁, PiLp.inner_apply]
  rcases Finset.mem_insert.mp (samples 0).2 with hs0 | hs1
  · have hμ_e0 : μNext = e₀ := hμ_target.trans hs0
    have hempty := subdifferential_sparsePerturbMomentReg_eq_empty_of_exposed h𝒜 hε
      (hμ_e0 ▸ subset_momentPolytope 𝒜 (Finset.mem_insert_self _ _)) (v := e₀) (M := 1)
      (fun a ha ↦ by
        rcases Finset.mem_insert.mp ha with rfl | ha1
        · rw [he0_inner]
        · rw [Finset.mem_singleton.mp ha1, he01_inner]; norm_num)
      (hμ_e0 ▸ he0_inner) (Finset.mem_insert_of_mem (Finset.mem_singleton_self e₁))
      (by rw [he01_inner]; norm_num) ⟨e₁, he1_cone⟩
    exact absurd (hempty ▸ hθNext) (Set.notMem_empty θNext)
  · have hμ_e1 : μNext = e₁ := hμ_target.trans (Finset.mem_singleton.mp hs1)
    have hempty := subdifferential_sparsePerturbMomentReg_eq_empty_of_exposed h𝒜 hε
      (hμ_e1 ▸ subset_momentPolytope 𝒜 (Finset.mem_insert_of_mem (Finset.mem_singleton_self e₁)))
      (v := e₁) (M := 1)
      (fun a ha ↦ by
        rcases Finset.mem_insert.mp ha with rfl | ha1
        · rw [he10_inner]; norm_num
        · rw [Finset.mem_singleton.mp ha1, he1_inner])
      (hμ_e1 ▸ he1_inner) (Finset.mem_insert_self e₀ _)
      (by rw [he10_inner]; norm_num) ⟨e₀, he0_cone⟩
    exact absurd (hempty ▸ hθNext) (Set.notMem_empty θNext)

end StaticPrimalDual

end Papers.arxiv_2505_19053
