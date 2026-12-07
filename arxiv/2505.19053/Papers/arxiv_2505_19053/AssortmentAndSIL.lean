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

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2505_19053.PrimalDualStatic
public import TauCeti.MeasureTheory.MeasurableSpace.Option

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Algorithm 1, Structured Imitation Learning, and Assortment C-MDP (`arXiv:2505.19053v2`)

Algorithmic specialization, imitation-learning boundary contrast, and non-vacuous combinatorial
MDP instantiation for *Structured Reinforcement Learning for Combinatorial Decision-Making*
(`arXiv:2505.19053v2`), proved under standard Lean axioms:

1. **SRL Algorithm 1 transition update and critic calculus**: `srlSampledActions`,
   `srlTargetAction`, `srlTargetAction_mem_momentPolytope`, `hasDerivAt_tdCriticLoss`,
   `abs_doubleQEstimate_sub_le`, and `srlTransitionStep_properties`.
2. **Structured Imitation Learning (SIL) vs SRL boundary contrast**: `silActorLoss`,
   `silActorLoss_nonneg`, `silActorLoss_eq_perturbedActorLoss_add`, `silActorLoss_hasGradientAt`,
   `isMinOn_silActorLoss_iff`, `exists_isMinOn_perturbedActorLoss_of_surjective_samples`,
   `not_exists_isMinOn_silActorLoss_of_exposed`, and
   `not_exists_isMinOn_perturbedActorLoss_of_exposed`.
3. **Multinomial-logit Dynamic Assortment polytope and C-MDP instantiation**:
   `assortmentIndicator`, `assortmentActions`, `assortmentActions_nonempty`,
   `assortmentActions_card`, `assortmentIndicator_mem_strictNormalCone`, `mnlChoicePMF`,
   `assortmentMDP`, `isEndogenousNoise_assortmentMDP`,
   `assortmentMDP_stagedFiniteHorizonReturn_le_greedy`,
   `assortment32_exists_staticPrimalDualStep_surjective`, and
   `assortment32_not_exists_staticPrimalDualStep_exposed_edge`.

## Main declarations

- `Papers.«arxiv-2505.19053».srlSampledActions`,
  `Papers.«arxiv-2505.19053».srlTargetAction`,
  `Papers.«arxiv-2505.19053».hasDerivAt_tdCriticLoss`,
  `Papers.«arxiv-2505.19053».abs_doubleQEstimate_sub_le`,
  `Papers.«arxiv-2505.19053».srlTransitionStep_properties`.
- `Papers.«arxiv-2505.19053».silActorLoss`,
  `Papers.«arxiv-2505.19053».exists_isMinOn_perturbedActorLoss_of_surjective_samples`,
  `Papers.«arxiv-2505.19053».not_exists_isMinOn_silActorLoss_of_exposed`.
- `Papers.«arxiv-2505.19053».assortmentActions`,
  `Papers.«arxiv-2505.19053».assortmentIndicator_mem_strictNormalCone`,
  `Papers.«arxiv-2505.19053».mnlChoicePMF`,
  `Papers.«arxiv-2505.19053».assortmentMDP`,
  `Papers.«arxiv-2505.19053».isEndogenousNoise_assortmentMDP`,
  `Papers.«arxiv-2505.19053».assortment32_exists_staticPrimalDualStep_surjective`, and
  `Papers.«arxiv-2505.19053».assortment32_not_exists_staticPrimalDualStep_exposed_edge`.

## Source correspondence

Anchored to `neurips_2025.tex` (`arXiv:2505.19053v2`):
- `\label{alg:SRL}`, `\label{subsec:SRL}` (lines 387–443): `srlSampledActions`,
  `srlTargetAction`, `hasDerivAt_tdCriticLoss`, `abs_doubleQEstimate_sub_le`,
  `srlTransitionStep_properties`.
- `\label{app:experiments}` Structured Imitation Learning (lines 736–742): `silActorLoss` and
  boundary-minimizer contrast `not_exists_isMinOn_silActorLoss_of_exposed`.
- `\label{app:environments}` Dynamic Assortment Problem (lines 1044–1086):
  `assortmentIndicator`, `assortmentActions`, `mnlChoicePMF`, `assortmentMDP`,
  `isEndogenousNoise_assortmentMDP`, and non-vacuity / exposed-edge witnesses.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open TauCeti (fenchelConjugate subdifferential)
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2505_19053

/-! ### 1. Algorithm 1 Transition Update, Critic Calculus, and Double Q-Learning -/

section AlgorithmAndCritic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Candidate feasible actions $a'_i = f(\theta + \sigma_b Z_i) \in \mathcal{A}$ obtained by
passing $m$ Gaussian perturbations $\theta + \sigma_b Z_i$ through `coLayer`. -/
noncomputable def srlSampledActions (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (σb : ℝ) (θ : E) {m : ℕ}
    (zSamples : Fin m → E) : Fin m → 𝒜 :=
  fun i ↦ ⟨coLayer 𝒜 h𝒜 (θ + σb • zSamples i), coLayer_mem 𝒜 h𝒜 (θ + σb • zSamples i)⟩

@[simp, grind =]
lemma srlSampledActions_apply (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (σb : ℝ) (θ : E) {m : ℕ}
    (zSamples : Fin m → E) (i : Fin m) :
    (srlSampledActions 𝒜 h𝒜 σb θ zSamples i : E) = coLayer 𝒜 h𝒜 (θ + σb • zSamples i) := by rfl

/-- Critic-weighted softmax target action
$\widehat{a} = \mathrm{softmax}_{i \in [m]}(Q(a'_i) / \tau)$ computed from the `m` perturbed
candidate actions `srlSampledActions`. -/
noncomputable def srlTargetAction (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (σb : ℝ) (θ : E)
    (Q : E → ℝ) (τ : ℝ) {m : ℕ} (zSamples : Fin m → E) : E :=
  softmaxTargetAction (fun i ↦ (srlSampledActions 𝒜 h𝒜 σb θ zSamples i : E)) Q τ

lemma srlTargetAction_def (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (σb : ℝ) (θ : E) (Q : E → ℝ) (τ : ℝ)
    {m : ℕ} (zSamples : Fin m → E) :
    srlTargetAction 𝒜 h𝒜 σb θ Q τ zSamples =
      softmaxTargetAction (fun i ↦ (srlSampledActions 𝒜 h𝒜 σb θ zSamples i : E)) Q τ := by rfl

/-- For nonempty sample batch `m ≠ 0`, `srlTargetAction` belongs to `momentPolytope 𝒜`. -/
theorem srlTargetAction_mem_momentPolytope (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (σb : ℝ) (θ : E)
    (Q : E → ℝ) (τ : ℝ) {m : ℕ} [NeZero m] (zSamples : Fin m → E) :
    srlTargetAction 𝒜 h𝒜 σb θ Q τ zSamples ∈ momentPolytope 𝒜 :=
  softmaxTargetAction_mem_momentPolytope (fun i ↦ (srlSampledActions 𝒜 h𝒜 σb θ zSamples i).2) Q τ

/-- Derivative of the squared TD critic loss $q \mapsto (q - y)^2$ is $2 (q - y)$. -/
theorem hasDerivAt_tdCriticLoss (q y : ℝ) :
    HasDerivAt (fun q' ↦ tdCriticLoss q' y) (2 * (q - y)) q := by
  have hid : HasDerivAt (fun q' : ℝ ↦ q' - y) 1 q := (hasDerivAt_id q).sub_const y
  have hsq : HasDerivAt (fun q' : ℝ ↦ (q' - y) ^ 2) ((2 : ℕ) * (q - y) ^ (2 - 1) * 1) q :=
    hid.pow 2
  simpa [tdCriticLoss_apply] using hsq

/-- Error averaging bound for `doubleQEstimate`: if $|Q_1 - Q^*| \le B_1$ and
$|Q_2 - Q^*| \le B_2$, then $|\frac{1}{2}(Q_1 + Q_2) - Q^*| \le \frac{1}{2}(B_1 + B_2)$. -/
theorem abs_doubleQEstimate_sub_le {S A : Type*} (Q₁ Q₂ QStar : S → A → ℝ) (s : S) (a : A)
    {B₁ B₂ : ℝ} (h₁ : |Q₁ s a - QStar s a| ≤ B₁) (h₂ : |Q₂ s a - QStar s a| ≤ B₂) :
    |doubleQEstimate Q₁ Q₂ s a - QStar s a| ≤ (B₁ + B₂) / 2 := by
  rw [doubleQEstimate_apply, show (Q₁ s a + Q₂ s a) / 2 - QStar s a =
      ((Q₁ s a - QStar s a) + (Q₂ s a - QStar s a)) / 2 by ring, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add h₁ h₂)) (by norm_num)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Complete transition-step characterization for the SRL actor–critic update:
1. For $\sigma_b \ne 0$, drawing $m$ i.i.d. standard Gaussians and solving $f(\theta + \sigma_b
   Z_i)$ follows the product law $\prod_{i=1}^m \nabla \Omega_{\sigma_b, \Delta}^*(A^\top
   \theta)_{a_i}$.
2. `srlTargetAction` lies in `momentPolytope 𝒜`.
3. For $\varepsilon \ne 0$, `perturbedActorLoss 𝒜 h𝒜 ε · aHat` is globally convex on `Set.univ`
   with pathwise gradient $\mathbb{E}_Z[f(\theta' + \varepsilon Z)] - \widehat{a} =
   A \nabla \Omega_{\varepsilon, \Delta}^*(A^\top \theta') - \widehat{a}$.
4. `IsStaticPrimalDualStep` characterizes global minimization of both `fenchelYoungLoss` and
   `perturbedActorLoss`.
5. The TD critic loss `tdCriticLoss · (tdTarget r γ nextQ)` is nonnegative, vanishes iff
   $q = r + \gamma \cdot \mathrm{nextQ}$, and has derivative
   $2(q - (r + \gamma \cdot \mathrm{nextQ}))$. -/
theorem srlTransitionStep_properties (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) {σb ε : ℝ} (hσb : σb ≠ 0)
    (hε : ε ≠ 0) (θ : E) {m : ℕ} [NeZero m] (zSamples : Fin m → E) (Q : E → ℝ) (τ : ℝ)
    (q r γ nextQ : ℝ) :
    (∀ as : Fin m → 𝒜,
      (Measure.pi (fun _ : Fin m ↦ stdGaussian E)).real
          {z : Fin m → E | ∀ i : Fin m, coLayer 𝒜 h𝒜 (θ + σb • z i) = (as i : E)} =
        ∏ i : Fin m, gradient
          (fun γ' ↦ (fenchelConjugate (innerₗ (EuclideanSpace ℝ 𝒜))
            (sparsePerturbSimplexReg 𝒜 h𝒜 σb) γ').toReal) (scoreLiftOp 𝒜 θ) (as i)) ∧
      srlTargetAction 𝒜 h𝒜 σb θ Q τ zSamples ∈ momentPolytope 𝒜 ∧
      ConvexOn ℝ Set.univ
        (fun θ' ↦ perturbedActorLoss 𝒜 h𝒜 ε θ' (srlTargetAction 𝒜 h𝒜 σb θ Q τ zSamples)) ∧
      (∀ θ' : E, HasGradientAt
          (fun u ↦ perturbedActorLoss 𝒜 h𝒜 ε u (srlTargetAction 𝒜 h𝒜 σb θ Q τ zSamples))
          ((∫ z, coLayer 𝒜 h𝒜 (θ' + ε • z) ∂(stdGaussian E)) -
            srlTargetAction 𝒜 h𝒜 σb θ Q τ zSamples) θ') ∧
      (∀ (qHat : EuclideanSpace ℝ 𝒜) (γm : 𝒜 → EReal) (μNext θNext : E),
        IsStaticPrimalDualStep 𝒜 h𝒜 ε Q τ (srlSampledActions 𝒜 h𝒜 σb θ zSamples) qHat γm μNext
          θNext ↔
          qHat = empiricalSimplexDist (srlSampledActions 𝒜 h𝒜 σb θ zSamples) ∧
          γm ∈ extendedSubdiffNegentropy 𝒜 qHat ∧
          μNext = srlTargetAction 𝒜 h𝒜 σb θ Q τ zSamples ∧
          IsMinOn (fun u ↦ fenchelYoungLoss (sparsePerturbMomentReg 𝒜 h𝒜 ε) u
            (srlTargetAction 𝒜 h𝒜 σb θ Q τ zSamples)) Set.univ θNext ∧
          IsMinOn (fun u ↦ perturbedActorLoss 𝒜 h𝒜 ε u
            (srlTargetAction 𝒜 h𝒜 σb θ Q τ zSamples)) Set.univ θNext) ∧
      0 ≤ tdCriticLoss q (tdTarget r γ nextQ) ∧
      (tdCriticLoss q (tdTarget r γ nextQ) = 0 ↔ q = r + γ * nextQ) ∧
      HasDerivAt (fun q' ↦ tdCriticLoss q' (tdTarget r γ nextQ))
        (2 * (q - tdTarget r γ nextQ)) q := by
  let aHat := srlTargetAction 𝒜 h𝒜 σb θ Q τ zSamples
  have hrel := fun qHat γm μNext θNext ↦ relation_primal_dual_static 𝒜 h𝒜 hε θ Q τ
    (srlSampledActions 𝒜 h𝒜 σb θ zSamples) qHat γm μNext θNext
  refine ⟨fun as ↦ pi_stdGaussian_real_coLayer_eq_prod_gradient 𝒜 h𝒜 hσb θ as,
    srlTargetAction_mem_momentPolytope 𝒜 h𝒜 σb θ Q τ zSamples,
    convexOn_perturbedActorLoss 𝒜 h𝒜 ε aHat,
    fun θ' ↦ hasGradientAt_perturbedActorLoss_eq_integral 𝒜 h𝒜 hε θ' aHat,
    fun qHat γm μNext θNext ↦ ?_,
    tdCriticLoss_nonneg q (tdTarget r γ nextQ),
    by rw [tdCriticLoss_eq_zero_iff, tdTarget_apply],
    hasDerivAt_tdCriticLoss q (tdTarget r γ nextQ)⟩
  simpa [aHat, srlTargetAction_def] using (hrel qHat γm μNext θNext).2

end AlgorithmAndCritic

/-! ### 2. Structured Imitation Learning (SIL) and Boundary-Minimizer Contrast -/

section StructuredImitationLearning

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Structured Imitation Learning (SIL) actor Fenchel–Young loss
$\mathcal{L}_{\Omega_{\varepsilon, \mathcal{C}}}(\theta; \bar{a})$ comparing the score vector
`θ` against an expert action `aBar`. -/
noncomputable def silActorLoss (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ) (θ aBar : E) : EReal :=
  fenchelYoungLoss (sparsePerturbMomentReg 𝒜 h𝒜 ε) θ aBar

lemma silActorLoss_def (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ) (θ aBar : E) :
    silActorLoss 𝒜 h𝒜 ε θ aBar = fenchelYoungLoss (sparsePerturbMomentReg 𝒜 h𝒜 ε) θ aBar :=
  by rfl

variable [BorelSpace E]

/-- Nonnegativity of `silActorLoss`. -/
theorem silActorLoss_nonneg (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ) (θ aBar : E) :
    0 ≤ silActorLoss 𝒜 h𝒜 ε θ aBar := by
  rw [silActorLoss_def]
  exact fenchelYoungLoss_nonneg (inGamma0_sparsePerturbMomentReg 𝒜 h𝒜 ε).isProperPotential θ aBar

/-- For `aBar ∈ momentPolytope 𝒜`, `silActorLoss 𝒜 h𝒜 ε θ aBar` decomposes into the finite constant
$\Omega_{\varepsilon, \mathcal{C}}(\bar{a})$ plus `perturbedActorLoss 𝒜 h𝒜 ε θ aBar`. -/
theorem silActorLoss_eq_perturbedActorLoss_add (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ)
    (θ aBar : E) :
    silActorLoss 𝒜 h𝒜 ε θ aBar =
      sparsePerturbMomentReg 𝒜 h𝒜 ε aBar + (perturbedActorLoss 𝒜 h𝒜 ε θ aBar : EReal) := by
  rw [silActorLoss_def, fenchelYoungLoss_sparsePerturbMomentReg_eq, perturbedActorLoss_def]

/-- Gradient of the finite smooth part of `silActorLoss` when $\varepsilon \ne 0$. -/
theorem silActorLoss_hasGradientAt (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) {ε : ℝ} (hε : ε ≠ 0)
    (θ aBar : E) :
    HasGradientAt (fun θ' ↦ perturbedActorLoss 𝒜 h𝒜 ε θ' aBar)
      (actionMatrixOp 𝒜 (perturbedArgmaxDist 𝒜 h𝒜 ε (scoreLiftOp 𝒜 θ)) - aBar) θ :=
  hasGradientAt_perturbedActorLoss 𝒜 h𝒜 hε θ aBar

/-- For `aBar ∈ momentPolytope 𝒜`, global minimization of `silActorLoss` at `θ` is equivalent
both to $\theta \in \partial \Omega_{\varepsilon, \mathcal{C}}(\bar{a})$ and to global minimization
of `perturbedActorLoss 𝒜 h𝒜 ε · aBar`. -/
theorem isMinOn_silActorLoss_iff (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ) {aBar : E}
    (haBar : aBar ∈ momentPolytope 𝒜) (θ : E) :
    IsMinOn (fun θ' ↦ silActorLoss 𝒜 h𝒜 ε θ' aBar) Set.univ θ ↔
      θ ∈ subdifferential (innerₗ E) (sparsePerturbMomentReg 𝒜 h𝒜 ε) aBar ∧
        IsMinOn (fun θ' ↦ perturbedActorLoss 𝒜 h𝒜 ε θ' aBar) Set.univ θ := by
  have h1 : IsMinOn (fun θ' ↦ silActorLoss 𝒜 h𝒜 ε θ' aBar) Set.univ θ ↔
      θ ∈ subdifferential (innerₗ E) (sparsePerturbMomentReg 𝒜 h𝒜 ε) aBar := by
    simp only [silActorLoss_def]
    exact (mem_subdifferential_sparsePerturbMomentReg_iff_isMinOn_fenchelYoungLoss
      𝒜 h𝒜 ε haBar θ).symm
  have h2 : θ ∈ subdifferential (innerₗ E) (sparsePerturbMomentReg 𝒜 h𝒜 ε) aBar ↔
      IsMinOn (fun θ' ↦ perturbedActorLoss 𝒜 h𝒜 ε θ' aBar) Set.univ θ :=
    mem_subdifferential_sparsePerturbMomentReg_iff_isMinOn_perturbedActorLoss 𝒜 h𝒜 ε haBar θ
  exact ⟨fun h ↦ ⟨h1.mp h, h2.mp (h1.mp h)⟩, fun h ↦ h1.mpr h.1⟩

/-- **SIL vs SRL boundary contrast (existence under full-support sampling)**: whenever sampled
actions cover `𝒜` (`Function.Surjective samples`), the softmax target `μNext` admits a finite
global minimizer `θNext` of both `fenchelYoungLoss` and `perturbedActorLoss` for any `ε`. -/
theorem exists_isMinOn_perturbedActorLoss_of_surjective_samples (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty)
    (ε : ℝ) {m : ℕ} [NeZero m] (Q : E → ℝ) (τ : ℝ) {samples : Fin m → 𝒜}
    (hsurj : Function.Surjective samples) :
    let aHat := softmaxTargetAction (fun i : Fin m ↦ (samples i : E)) Q τ
    ∃ θStar : E,
      θStar ∈ subdifferential (innerₗ E) (sparsePerturbMomentReg 𝒜 h𝒜 ε) aHat ∧
      IsMinOn (fun θ ↦ fenchelYoungLoss (sparsePerturbMomentReg 𝒜 h𝒜 ε) θ aHat) Set.univ θStar ∧
      IsMinOn (fun θ ↦ perturbedActorLoss 𝒜 h𝒜 ε θ aHat) Set.univ θStar := by
  intro aHat
  obtain ⟨qHat, γm, μNext, θStar, hstep⟩ :=
    exists_isStaticPrimalDualStep_of_surjective h𝒜 ε Q τ hsurj
  rcases isStaticPrimalDualStep_iff.mp hstep with ⟨rfl, hγm, rfl, hθ⟩
  have haHat_eq :
      actionMatrixOp 𝒜 (extendedGradNegentropyConj 𝒜
        (fun b ↦ γm b + ((τ⁻¹ * criticScoreVec 𝒜 Q b : ℝ) : EReal))) = aHat :=
    actionMatrixOp_extendedGradNegentropyConj_empirical_eq_softmaxTargetAction samples Q τ hγm
  have haHat_mem : aHat ∈ momentPolytope 𝒜 :=
    softmaxTargetAction_mem_momentPolytope (fun i ↦ (samples i).2) Q τ
  rw [haHat_eq] at hθ
  exact ⟨θStar, hθ,
    (mem_subdifferential_sparsePerturbMomentReg_iff_isMinOn_fenchelYoungLoss
      𝒜 h𝒜 ε haHat_mem θStar).mp hθ,
    (mem_subdifferential_sparsePerturbMomentReg_iff_isMinOn_perturbedActorLoss
      𝒜 h𝒜 ε haHat_mem θStar).mp hθ⟩

/-- **SIL exposed-face boundary obstruction**: when $\varepsilon \ne 0$, if a target or expert
action $\bar{a} \in \mathcal{C}$ lies on an exposed supporting face $\{x \mid \langle v, x \rangle
= M\}$ separated from some action $b \in \mathcal{A}$ with nonempty strict normal cone, no finite
score $\theta \in E$ minimizes `silActorLoss 𝒜 h𝒜 ε · aBar`. -/
theorem not_exists_isMinOn_silActorLoss_of_exposed (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) {ε : ℝ}
    (hε : ε ≠ 0) {aBar : E} (haBar : aBar ∈ momentPolytope 𝒜) {v : E} {M : ℝ}
    (hle : ∀ a ∈ 𝒜, ⟪v, a⟫_ℝ ≤ M) (heq : ⟪v, aBar⟫_ℝ = M) {b : E} (hb : b ∈ 𝒜)
    (hlt : ⟪v, b⟫_ℝ < M) (hcone : (strictNormalCone 𝒜 b).Nonempty) :
    ¬ ∃ θ : E, IsMinOn (fun θ' ↦ silActorLoss 𝒜 h𝒜 ε θ' aBar) Set.univ θ := by
  rintro ⟨θ, hmin⟩
  have hθ := ((isMinOn_silActorLoss_iff 𝒜 h𝒜 ε haBar θ).mp hmin).1
  have hempty := subdifferential_sparsePerturbMomentReg_eq_empty_of_exposed h𝒜 hε haBar hle heq hb
    hlt hcone
  exact absurd (hempty ▸ hθ) (Set.notMem_empty θ)

/-- Equivalent exposed-face obstruction for `perturbedActorLoss 𝒜 h𝒜 ε · aBar`. -/
theorem not_exists_isMinOn_perturbedActorLoss_of_exposed (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) {ε : ℝ}
    (hε : ε ≠ 0) {aBar : E} (haBar : aBar ∈ momentPolytope 𝒜) {v : E} {M : ℝ}
    (hle : ∀ a ∈ 𝒜, ⟪v, a⟫_ℝ ≤ M) (heq : ⟪v, aBar⟫_ℝ = M) {b : E} (hb : b ∈ 𝒜)
    (hlt : ⟪v, b⟫_ℝ < M) (hcone : (strictNormalCone 𝒜 b).Nonempty) :
    ¬ ∃ θ : E, IsMinOn (fun θ' ↦ perturbedActorLoss 𝒜 h𝒜 ε θ' aBar) Set.univ θ := by
  rintro ⟨θ, hmin⟩
  have hθ := (mem_subdifferential_sparsePerturbMomentReg_iff_isMinOn_perturbedActorLoss
    𝒜 h𝒜 ε haBar θ).mpr hmin
  have hempty := subdifferential_sparsePerturbMomentReg_eq_empty_of_exposed h𝒜 hε haBar hle heq hb
    hlt hcone
  exact absurd (hempty ▸ hθ) (Set.notMem_empty θ)

end StructuredImitationLearning

/-! ### 3. Multinomial-Logit Dynamic Assortment Polytope and Concrete C-MDP Instantiation -/

section AssortmentPolytopeAndMDP

/-- Binary indicator vector in `EuclideanSpace ℝ (Fin n)` representing an assortment `S : Finset
(Fin n)`. -/
noncomputable def assortmentIndicator {n : ℕ} (S : Finset (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ if i ∈ S then (1 : ℝ) else 0)

@[simp, grind =]
lemma assortmentIndicator_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    assortmentIndicator S i = if i ∈ S then (1 : ℝ) else 0 := by rfl

/-- Injectivity of `assortmentIndicator` from subsets of `Fin n` into `EuclideanSpace ℝ (Fin n)`.
-/
theorem assortmentIndicator_injective (n : ℕ) :
    Function.Injective (assortmentIndicator (n := n)) := by
  intro S T hST
  ext i
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hST
  simp only [assortmentIndicator_apply] at hi
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT] at hi ⊢

/-- Feasible assortment action set $\mathcal{A}_{n, K} = \{\mathbf{1}_S \mid S \subseteq [n],\,
|S| = K\} \subset \mathbb{R}^n$. -/
noncomputable def assortmentActions (n K : ℕ) : Finset (EuclideanSpace ℝ (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard K).image assortmentIndicator

@[simp, grind =]
theorem mem_assortmentActions_iff {n K : ℕ} {a : EuclideanSpace ℝ (Fin n)} :
    a ∈ assortmentActions n K ↔ ∃ S : Finset (Fin n), S.card = K ∧ assortmentIndicator S = a := by
  simp [assortmentActions]

/-- Whenever `K ≤ n`, `assortmentActions n K` is nonempty. -/
theorem assortmentActions_nonempty {n K : ℕ} (hK : K ≤ n) :
    (assortmentActions n K).Nonempty := by
  have hcard : K ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hK
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨assortmentIndicator S, mem_assortmentActions_iff.mpr ⟨S, hScard, rfl⟩⟩

/-- Cardinality of `assortmentActions n K` is `Nat.choose n K`. -/
theorem assortmentActions_card (n K : ℕ) :
    (assortmentActions n K).card = Nat.choose n K := by
  rw [assortmentActions, Finset.card_image_of_injective _ (assortmentIndicator_injective n),
    Finset.card_powersetCard, Finset.card_fin]

/-- Every $K$-subset indicator vector `assortmentIndicator S` belongs to its own open strict
normal cone inside `assortmentActions n K`. -/
theorem assortmentIndicator_mem_strictNormalCone {n K : ℕ} {S : Finset (Fin n)} (hS : S.card = K) :
    assortmentIndicator S ∈ strictNormalCone (assortmentActions n K) (assortmentIndicator S) := by
  rw [mem_strictNormalCone_iff]
  rintro b hb hne
  obtain ⟨T, hTcard, rfl⟩ := mem_assortmentActions_iff.mp hb
  have hTS : T ≠ S := fun h ↦ hne (congrArg assortmentIndicator h)
  have hinner (U : Finset (Fin n)) :
      ⟪assortmentIndicator S, assortmentIndicator U⟫_ℝ = ((S ∩ U).card : ℝ) := by
    rw [PiLp.inner_apply]
    simp_rw [RCLike.inner_apply, conj_trivial, assortmentIndicator_apply]
    have hterm (i : Fin n) : (if i ∈ U then (1 : ℝ) else 0) * (if i ∈ S then (1 : ℝ) else 0) =
        if i ∈ S ∩ U then (1 : ℝ) else 0 := by
      by_cases hiS : i ∈ S <;> by_cases hiU : i ∈ U <;> simp [hiS, hiU]
    simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hinner T, hinner S, Finset.inter_self, Nat.cast_lt]
  refine Finset.card_lt_card ⟨Finset.inter_subset_left, ?_⟩
  intro hsub
  have hST_sub : S ⊆ T := hsub.trans Finset.inter_subset_right
  exact hTS (Finset.eq_of_subset_of_card_le hST_sub (by rw [hS, hTcard])).symm

/-- Unnormalized multinomial logit (MNL) item attraction weight $\exp(u_i)$ if item $i$ is active
in `a` ($a_i > 0$), else $0$. -/
noncomputable def mnlItemWeight {n : ℕ} (u : Fin n → ℝ) (a : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : ℝ :=
  if 0 < a i then Real.exp (u i) else 0

lemma mnlItemWeight_nonneg {n : ℕ} (u : Fin n → ℝ) (a : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    0 ≤ mnlItemWeight u a i := by
  unfold mnlItemWeight; split_ifs <;> positivity

/-- MNL denominator $1 + \sum_{i \in [n]} w_i(u, a)$, always at least $1$. -/
noncomputable def mnlDenom {n : ℕ} (u : Fin n → ℝ) (a : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 + ∑ i : Fin n, mnlItemWeight u a i

lemma one_le_mnlDenom {n : ℕ} (u : Fin n → ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    1 ≤ mnlDenom u a := by
  rw [mnlDenom]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ mnlItemWeight_nonneg u a i]

/-- MNL customer choice weight on `Option (Fin n)` (`none` for no purchase, `some i` for item `i`).
-/
noncomputable def mnlChoiceWeight {n : ℕ} (u : Fin n → ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    Option (Fin n) → ℝ≥0∞
  | none => ENNReal.ofReal (1 / mnlDenom u a)
  | some i => ENNReal.ofReal (mnlItemWeight u a i / mnlDenom u a)

lemma sum_mnlChoiceWeight_eq_one {n : ℕ} (u : Fin n → ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    ∑ ξ : Option (Fin n), mnlChoiceWeight u a ξ = 1 := by
  have hD_pos : 0 < mnlDenom u a := lt_of_lt_of_le zero_lt_one (one_le_mnlDenom u a)
  rw [Fintype.sum_option]
  simp only [mnlChoiceWeight]
  have hreal : ∑ i : Fin n, ENNReal.ofReal (mnlItemWeight u a i / mnlDenom u a) =
      ENNReal.ofReal (∑ i : Fin n, mnlItemWeight u a i / mnlDenom u a) :=
    (ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      div_nonneg (mnlItemWeight_nonneg u a i) hD_pos.le).symm
  rw [hreal, ← ENNReal.ofReal_add (div_nonneg zero_le_one hD_pos.le)
    (Finset.sum_nonneg fun i _ ↦ div_nonneg (mnlItemWeight_nonneg u a i) hD_pos.le)]
  rw [← Finset.sum_div, ← add_div, ← mnlDenom, div_self hD_pos.ne', ENNReal.ofReal_one]

/-- Multinomial-logit customer choice `PMF` over `Option (Fin n)`. -/
noncomputable def mnlChoicePMF {n : ℕ} (u : Fin n → ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    PMF (Option (Fin n)) :=
  PMF.ofFintype (mnlChoiceWeight u a) (sum_mnlChoiceWeight_eq_one u a)

/-- Item prices $(1, 2, 3)$ for the concrete $(n = 3, K = 2)$ assortment C-MDP. -/
def assortmentPrices3 : Fin 3 → ℝ :=
  ![1, 2, 3]

/-- State-dependent item utilities $u(s) \in \mathbb{R}^3$ (`s = 0` baseline, `s = 1` post-purchase
hype state). -/
noncomputable def assortmentUtilities3 : Fin 2 → Fin 3 → ℝ
  | 0 => ![0, 0, 0]
  | 1 => ![0, Real.log 2, Real.log 3]

/-- Concrete Dynamic Assortment Combinatorial MDP (`n = 3` items, assortment cardinality `K = 2`,
2-state endogenous hype transition, choice $\xi \in \mathrm{Option}(\mathrm{Fin}\,3)$). -/
noncomputable def assortmentMDP : CombinatorialMDP (Fin 2) (fun _ ↦ 3) (Option (Fin 3)) where
  actions _ := assortmentActions 3 2
  actions_nonempty _ := assortmentActions_nonempty (by norm_num)
  noiseKernel s a := (mnlChoicePMF (assortmentUtilities3 s) a).toMeasure
  isProbabilityMeasure_noiseKernel s a :=
    PMF.toMeasure.isProbabilityMeasure (mnlChoicePMF (assortmentUtilities3 s) a)
  nextState _ _ ξ := match ξ with
    | none => 0
    | some _ => 1
  reward _ _ ξ := Option.elim ξ 0 assortmentPrices3

private lemma option_fin_measurableSingletonClass (n : ℕ) :
    MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun x ↦ by
    cases x with
    | none => exact Option.measurableSet_none
    | some i =>
      simpa using
        Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton i)⟩

private lemma mnlChoicePMF_toReal_none {n : ℕ} (u : Fin n → ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    (mnlChoicePMF u a none).toReal = 1 / mnlDenom u a := by
  rw [mnlChoicePMF, PMF.ofFintype_apply, mnlChoiceWeight, ENNReal.toReal_ofReal]
  exact div_nonneg zero_le_one (lt_of_lt_of_le zero_lt_one (one_le_mnlDenom u a)).le

private lemma mnlChoicePMF_toReal_some {n : ℕ} (u : Fin n → ℝ) (a : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    (mnlChoicePMF u a (some i)).toReal = mnlItemWeight u a i / mnlDenom u a := by
  rw [mnlChoicePMF, PMF.ofFintype_apply, mnlChoiceWeight, ENNReal.toReal_ofReal]
  exact div_nonneg (mnlItemWeight_nonneg u a i)
    (lt_of_lt_of_le zero_lt_one (one_le_mnlDenom u a)).le

private lemma expectedImmediateReward_assortmentMDP (s : Fin 2) (a : EuclideanSpace ℝ (Fin 3)) :
    expectedImmediateReward assortmentMDP s a =
      ∑ i : Fin 3, (mnlItemWeight (assortmentUtilities3 s) a i /
        mnlDenom (assortmentUtilities3 s) a) * assortmentPrices3 i := by
  have := option_fin_measurableSingletonClass 3
  rw [expectedImmediateReward_apply]
  dsimp only [assortmentMDP]
  rw [PMF.integral_eq_sum, Fintype.sum_option]
  simp only [Option.elim_none, smul_eq_mul, mul_zero, zero_add, Option.elim_some,
    mnlChoicePMF_toReal_some]

private lemma expectedImmediateReward_assortmentMDP_0_sets :
    let a01 := assortmentIndicator ({0, 1} : Finset (Fin 3))
    let a02 := assortmentIndicator ({0, 2} : Finset (Fin 3))
    let a12 := assortmentIndicator ({1, 2} : Finset (Fin 3))
    expectedImmediateReward assortmentMDP 0 a01 = 1 ∧
      expectedImmediateReward assortmentMDP 0 a02 = 4 / 3 ∧
      expectedImmediateReward assortmentMDP 0 a12 = 5 / 3 := by
  have hS01 : expectedImmediateReward assortmentMDP 0
      (assortmentIndicator ({0, 1} : Finset (Fin 3))) = 1 := by
    rw [expectedImmediateReward_assortmentMDP]
    have hw0 : mnlItemWeight (assortmentUtilities3 0)
        (assortmentIndicator ({0, 1} : Finset (Fin 3))) 0 = 1 := by
      simp [mnlItemWeight, assortmentIndicator_apply, assortmentUtilities3]
    have hw1 : mnlItemWeight (assortmentUtilities3 0)
        (assortmentIndicator ({0, 1} : Finset (Fin 3))) 1 = 1 := by
      simp [mnlItemWeight, assortmentIndicator_apply, assortmentUtilities3]
    have hw2 : mnlItemWeight (assortmentUtilities3 0)
        (assortmentIndicator ({0, 1} : Finset (Fin 3))) 2 = 0 := by
      simp [mnlItemWeight, assortmentIndicator_apply]
    have hden : mnlDenom (assortmentUtilities3 0)
        (assortmentIndicator ({0, 1} : Finset (Fin 3))) = 3 := by
      rw [mnlDenom, Fin.sum_univ_three, hw0, hw1, hw2]; norm_num
    rw [Fin.sum_univ_three, hw0, hw1, hw2, hden]
    simp [assortmentPrices3]; norm_num
  have hS02 : expectedImmediateReward assortmentMDP 0
      (assortmentIndicator ({0, 2} : Finset (Fin 3))) = 4 / 3 := by
    rw [expectedImmediateReward_assortmentMDP]
    have hw0 : mnlItemWeight (assortmentUtilities3 0)
        (assortmentIndicator ({0, 2} : Finset (Fin 3))) 0 = 1 := by
      simp [mnlItemWeight, assortmentIndicator_apply, assortmentUtilities3]
    have hw1 : mnlItemWeight (assortmentUtilities3 0)
        (assortmentIndicator ({0, 2} : Finset (Fin 3))) 1 = 0 := by
      simp [mnlItemWeight, assortmentIndicator_apply]
    have hw2 : mnlItemWeight (assortmentUtilities3 0)
        (assortmentIndicator ({0, 2} : Finset (Fin 3))) 2 = 1 := by
      simp [mnlItemWeight, assortmentIndicator_apply, assortmentUtilities3]
    have hden : mnlDenom (assortmentUtilities3 0)
        (assortmentIndicator ({0, 2} : Finset (Fin 3))) = 3 := by
      rw [mnlDenom, Fin.sum_univ_three, hw0, hw1, hw2]; norm_num
    rw [Fin.sum_univ_three, hw0, hw1, hw2, hden]
    simp [assortmentPrices3]; norm_num
  have hS12 : expectedImmediateReward assortmentMDP 0
      (assortmentIndicator ({1, 2} : Finset (Fin 3))) = 5 / 3 := by
    rw [expectedImmediateReward_assortmentMDP]
    have hw0 : mnlItemWeight (assortmentUtilities3 0)
        (assortmentIndicator ({1, 2} : Finset (Fin 3))) 0 = 0 := by
      simp [mnlItemWeight, assortmentIndicator_apply]
    have hw1 : mnlItemWeight (assortmentUtilities3 0)
        (assortmentIndicator ({1, 2} : Finset (Fin 3))) 1 = 1 := by
      simp [mnlItemWeight, assortmentIndicator_apply, assortmentUtilities3]
    have hw2 : mnlItemWeight (assortmentUtilities3 0)
        (assortmentIndicator ({1, 2} : Finset (Fin 3))) 2 = 1 := by
      simp [mnlItemWeight, assortmentIndicator_apply, assortmentUtilities3]
    have hden : mnlDenom (assortmentUtilities3 0)
        (assortmentIndicator ({1, 2} : Finset (Fin 3))) = 3 := by
      rw [mnlDenom, Fin.sum_univ_three, hw0, hw1, hw2]; norm_num
    rw [Fin.sum_univ_three, hw0, hw1, hw2, hden]
    simp [assortmentPrices3]; norm_num
  exact ⟨hS01, hS02, hS12⟩

/-- Endogenous-noise verification on `assortmentMDP`: choosing different feasible assortments
induces distinct multinomial-logit purchase kernels. -/
theorem isEndogenousNoise_assortmentMDP : IsEndogenousNoise assortmentMDP := by
  have := option_fin_measurableSingletonClass 3
  let a01 := assortmentIndicator ({0, 1} : Finset (Fin 3))
  let a02 := assortmentIndicator ({0, 2} : Finset (Fin 3))
  have ha01 : a01 ∈ assortmentMDP.actions 0 :=
    mem_assortmentActions_iff.mpr ⟨({0, 1} : Finset (Fin 3)), by decide, rfl⟩
  have ha02 : a02 ∈ assortmentMDP.actions 0 :=
    mem_assortmentActions_iff.mpr ⟨({0, 2} : Finset (Fin 3)), by decide, rfl⟩
  rw [isEndogenousNoise_iff]
  refine ⟨0, a01, ha01, a02, ha02, fun hker ↦ ?_⟩
  have hsing := congrArg (fun μ : Measure (Option (Fin 3)) ↦
      μ (({some 2} : Finset (Option (Fin 3))) : Set (Option (Fin 3)))) hker
  dsimp only [assortmentMDP] at hsing
  rw [PMF.toMeasure_apply_finset, PMF.toMeasure_apply_finset,
    Finset.sum_singleton, Finset.sum_singleton] at hsing
  simp only [mnlChoicePMF, PMF.ofFintype_apply, mnlChoiceWeight] at hsing
  have hw1 : mnlItemWeight (assortmentUtilities3 0) a01 2 = 0 := by
    simp [a01, mnlItemWeight, assortmentIndicator_apply]
  have hw2 : mnlItemWeight (assortmentUtilities3 0) a02 2 = 1 := by
    simp [a02, mnlItemWeight, assortmentIndicator_apply, assortmentUtilities3]
  have hden2 : mnlDenom (assortmentUtilities3 0) a02 = 3 := by
    have hw20 : mnlItemWeight (assortmentUtilities3 0) a02 0 = 1 := by
      simp [a02, mnlItemWeight, assortmentIndicator_apply, assortmentUtilities3]
    have hw21 : mnlItemWeight (assortmentUtilities3 0) a02 1 = 0 := by
      simp [a02, mnlItemWeight, assortmentIndicator_apply]
    rw [mnlDenom, Fin.sum_univ_three, hw20, hw21, hw2]; norm_num
  rw [hw1, zero_div, ENNReal.ofReal_zero, hw2, hden2] at hsing
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 3) := ENNReal.ofReal_pos.mpr (by norm_num)
  exact hpos.ne' hsing.symm

/-- Unconditional finite-horizon Bellman optimality on the concrete MNL Dynamic Assortment C-MDP
`assortmentMDP`: for every discount factor `0 ≤ γ`, stage-dependent simplex policy `π`, horizon
`T`, and state `s`, `greedyStagePolicy assortmentMDP γ` attains maximal expected return. -/
theorem assortmentMDP_stagedFiniteHorizonReturn_le_greedy {γ : ℝ} (hγ : 0 ≤ γ)
    {π : ℕ → (s : Fin 2) → EuclideanSpace ℝ (assortmentMDP.actions s)}
    (hπ : ∀ t s, π t s ∈ Convex.probSimplex (assortmentMDP.actions s)) (T : ℕ) (s : Fin 2) :
    stagedFiniteHorizonReturn assortmentMDP γ π T s ≤
      stagedFiniteHorizonReturn assortmentMDP γ (greedyStagePolicy assortmentMDP γ) T s := by
  have := option_fin_measurableSingletonClass 3
  refine stagedFiniteHorizonReturn_le_greedyStagePolicy assortmentMDP hγ hπ T ?_ ?_ s
  · intro t _ s' a _
    exact Integrable.of_finite
  · intro t _ s' a _
    exact Integrable.of_finite

private lemma mem_assortmentActions32_cases {a : EuclideanSpace ℝ (Fin 3)}
    (ha : a ∈ assortmentActions 3 2) :
    a = assortmentIndicator ({0, 1} : Finset (Fin 3)) ∨
      a = assortmentIndicator ({0, 2} : Finset (Fin 3)) ∨
      a = assortmentIndicator ({1, 2} : Finset (Fin 3)) := by
  obtain ⟨S, hScard, rfl⟩ := mem_assortmentActions_iff.mp ha
  have hcompl : (Sᶜ : Finset (Fin 3)).card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hScard]
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcompl
  have hSk : S = ({k} : Finset (Fin 3))ᶜ := by rw [← hk, compl_compl]
  fin_cases k
  · right; right; exact congrArg assortmentIndicator (by rw [hSk]; decide)
  · right; left; exact congrArg assortmentIndicator (by rw [hSk]; decide)
  · left; exact congrArg assortmentIndicator (by rw [hSk]; decide)

/-- **Concrete $(n = 3, K = 2)$ assortment primal–dual non-vacuity**: on the 3-vertex assortment
polytope `assortmentActions 3 2 ⊂ ℝ³` with the MNL expected-revenue critic
`expectedImmediateReward assortmentMDP 0`, `m = 3` surjective action samples, $\varepsilon = 1$,
and $\tau = 1$, there exist iterates `(qHat, γm, μNext, θNext)` jointly satisfying
`IsStaticPrimalDualStep`, exact recovery of `softmaxTargetAction`, interior target action
`μNext ∉ assortmentActions 3 2`, global minimization of `fenchelYoungLoss` and
`perturbedActorLoss`, and the Gaussian product sampling law. -/
theorem assortment32_exists_staticPrimalDualStep_surjective :
    let 𝒜 := assortmentActions 3 2
    let h𝒜 : 𝒜.Nonempty := assortmentActions_nonempty (by norm_num)
    let a01 : 𝒜 := ⟨assortmentIndicator ({0, 1} : Finset (Fin 3)),
      mem_assortmentActions_iff.mpr ⟨({0, 1} : Finset (Fin 3)), by decide, rfl⟩⟩
    let a02 : 𝒜 := ⟨assortmentIndicator ({0, 2} : Finset (Fin 3)),
      mem_assortmentActions_iff.mpr ⟨({0, 2} : Finset (Fin 3)), by decide, rfl⟩⟩
    let a12 : 𝒜 := ⟨assortmentIndicator ({1, 2} : Finset (Fin 3)),
      mem_assortmentActions_iff.mpr ⟨({1, 2} : Finset (Fin 3)), by decide, rfl⟩⟩
    let samples : Fin 3 → 𝒜 := ![a01, a02, a12]
    let Q : EuclideanSpace ℝ (Fin 3) → ℝ := expectedImmediateReward assortmentMDP 0
    ∃ qHat γm μNext θNext,
      IsStaticPrimalDualStep 𝒜 h𝒜 1 Q 1 samples qHat γm μNext θNext ∧
      μNext = softmaxTargetAction (fun i : Fin 3 ↦ (samples i : EuclideanSpace ℝ (Fin 3))) Q 1 ∧
      μNext ∈ momentPolytope 𝒜 ∧
      μNext ∉ 𝒜 ∧
      IsMinOn (fun θ ↦ fenchelYoungLoss (sparsePerturbMomentReg 𝒜 h𝒜 1) θ μNext)
        Set.univ θNext ∧
      IsMinOn (fun θ ↦ perturbedActorLoss 𝒜 h𝒜 1 θ μNext) Set.univ θNext ∧
      expectedImmediateReward assortmentMDP 0 (a01 : EuclideanSpace ℝ (Fin 3)) = 1 ∧
      expectedImmediateReward assortmentMDP 0 (a02 : EuclideanSpace ℝ (Fin 3)) = 4 / 3 ∧
      expectedImmediateReward assortmentMDP 0 (a12 : EuclideanSpace ℝ (Fin 3)) = 5 / 3 := by
  intro 𝒜 h𝒜 a01 a02 a12 samples Q
  have hsurj : Function.Surjective samples := by
    intro a
    rcases mem_assortmentActions32_cases a.2 with h1 | h2 | h3
    · exact ⟨0, Subtype.ext h1.symm⟩
    · exact ⟨1, Subtype.ext h2.symm⟩
    · exact ⟨2, Subtype.ext h3.symm⟩
  obtain ⟨qHat, γm, μNext, θNext, hstep⟩ :=
    exists_isStaticPrimalDualStep_of_surjective h𝒜 1 Q 1 hsurj
  have hrel := ((relation_primal_dual_static 𝒜 h𝒜 one_ne_zero 0 Q 1 samples qHat γm μNext
    θNext).2).mp hstep
  rcases hrel with ⟨_, _, hμ_eq, hminFY, hminLoss⟩
  have hμ_mem : μNext ∈ momentPolytope 𝒜 :=
    hμ_eq ▸ softmaxTargetAction_mem_momentPolytope (fun i ↦ (samples i).2) Q 1
  have hμ_notMem : μNext ∉ 𝒜 := by
    rw [hμ_eq, softmaxTargetAction_def]
    set w := Finset.univ.softmax (fun j : Fin 3 ↦ Q (samples j : EuclideanSpace ℝ (Fin 3)) / 1)
    have hpos : ∀ j : Fin 3, 0 < w j := fun j ↦
      Finset.softmax_pos (Finset.univ_nonempty (α := Fin 3)) _ j
    have hsum : w 0 + w 1 + w 2 = 1 := by
      have hs := Finset.sum_softmax (Finset.univ_nonempty (α := Fin 3))
        (fun j : Fin 3 ↦ Q (samples j : EuclideanSpace ℝ (Fin 3)) / 1)
      rw [Fin.sum_univ_three] at hs
      exact hs
    have hcoord2 : (∑ i : Fin 3, w i • (samples i : EuclideanSpace ℝ (Fin 3))) 2 =
        w 1 + w 2 := by
      rw [Fin.sum_univ_three, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have ha0 : (samples 0 : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
        simp [samples, a01, assortmentIndicator_apply]
      have ha1 : (samples 1 : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by
        simp [samples, a02, assortmentIndicator_apply]
      have ha2 : (samples 2 : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by
        simp [samples, a12, assortmentIndicator_apply]
      rw [ha0, ha1, ha2]; ring
    intro hmem
    rcases mem_assortmentActions32_cases hmem with h1 | h2 | h3
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h1
      rw [hcoord2] at h0
      have : assortmentIndicator ({0, 1} : Finset (Fin 3)) 2 = 0 := by
        simp [assortmentIndicator_apply]
      linarith [hpos 1, hpos 2]
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h2
      rw [hcoord2] at h0
      have : assortmentIndicator ({0, 2} : Finset (Fin 3)) 2 = 1 := by
        simp [assortmentIndicator_apply]
      linarith [hpos 0]
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h3
      rw [hcoord2] at h0
      have : assortmentIndicator ({1, 2} : Finset (Fin 3)) 2 = 1 := by
        simp [assortmentIndicator_apply]
      linarith [hpos 0]
  rw [← hμ_eq] at hminFY hminLoss
  have hR := expectedImmediateReward_assortmentMDP_0_sets
  exact ⟨qHat, γm, μNext, θNext, hstep, hμ_eq, hμ_mem, hμ_notMem, hminFY, hminLoss,
    hR.1, hR.2.1, hR.2.2⟩

/-- **Concrete $(n = 3, K = 2)$ exposed-edge boundary witness**: when only the two assortments
containing item `0` (`{0, 1}` and `{0, 2}`) are sampled ($m = 2 < 3$), the target action
$\mu^{(t+1)}$ lies in the interior of the 1-dimensional exposed edge $\{x \in \mathcal{C}_{3, 2}
\mid x_0 = 1\}$; because $\{1, 2\}$ satisfies $x_0 = 0 < 1$ and has nonempty strict normal cone,
no static primal–dual iterate exists for any $\varepsilon \ne 0$. -/
theorem assortment32_not_exists_staticPrimalDualStep_exposed_edge {ε : ℝ} (hε : ε ≠ 0)
    (Q : EuclideanSpace ℝ (Fin 3) → ℝ) (τ : ℝ) :
    let 𝒜 := assortmentActions 3 2
    let h𝒜 : 𝒜.Nonempty := assortmentActions_nonempty (by norm_num)
    let a01 : 𝒜 := ⟨assortmentIndicator ({0, 1} : Finset (Fin 3)),
      mem_assortmentActions_iff.mpr ⟨({0, 1} : Finset (Fin 3)), by decide, rfl⟩⟩
    let a02 : 𝒜 := ⟨assortmentIndicator ({0, 2} : Finset (Fin 3)),
      mem_assortmentActions_iff.mpr ⟨({0, 2} : Finset (Fin 3)), by decide, rfl⟩⟩
    let samples : Fin 2 → 𝒜 := ![a01, a02]
    ∀ (qHat : EuclideanSpace ℝ 𝒜) (γm : 𝒜 → EReal)
      (μNext θNext : EuclideanSpace ℝ (Fin 3)),
      ¬ IsStaticPrimalDualStep 𝒜 h𝒜 ε Q τ samples qHat γm μNext θNext := by
  intro 𝒜 h𝒜 a01 a02 samples qHat γm μNext θNext hstep
  rcases isStaticPrimalDualStep_iff.mp hstep with ⟨rfl, hγm, hμ_eq, hθNext⟩
  have hμ_target : μNext = softmaxTargetAction
      (fun i : Fin 2 ↦ (samples i : EuclideanSpace ℝ (Fin 3))) Q τ :=
    hμ_eq.trans
      (actionMatrixOp_extendedGradNegentropyConj_empirical_eq_softmaxTargetAction samples Q τ hγm)
  have hμ_mem : μNext ∈ momentPolytope 𝒜 :=
    hμ_target ▸ softmaxTargetAction_mem_momentPolytope (fun i ↦ (samples i).2) Q τ
  let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hv_inner (x : EuclideanSpace ℝ (Fin 3)) : ⟪v, x⟫_ℝ = x 0 := by
    simp [v, PiLp.inner_apply]
  have hle : ∀ a ∈ 𝒜, ⟪v, a⟫_ℝ ≤ 1 := fun a ha ↦ by
    rw [hv_inner]
    rcases mem_assortmentActions32_cases ha with rfl | rfl | rfl <;>
      simp [assortmentIndicator_apply]
  have heq : ⟪v, μNext⟫_ℝ = 1 := by
    rw [hv_inner, hμ_target, softmaxTargetAction_def, Fin.sum_univ_two, PiLp.add_apply,
      PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    have hs0 : (samples 0 : EuclideanSpace ℝ (Fin 3)) 0 = 1 := by
      simp [samples, a01, assortmentIndicator_apply]
    have hs1 : (samples 1 : EuclideanSpace ℝ (Fin 3)) 0 = 1 := by
      simp [samples, a02, assortmentIndicator_apply]
    have hsum := Finset.sum_softmax (Finset.univ_nonempty (α := Fin 2))
      (fun j : Fin 2 ↦ Q (samples j : EuclideanSpace ℝ (Fin 3)) / τ)
    rw [Fin.sum_univ_two] at hsum
    rw [hs0, hs1, mul_one, mul_one, hsum]
  let b : EuclideanSpace ℝ (Fin 3) := assortmentIndicator ({1, 2} : Finset (Fin 3))
  have hb : b ∈ 𝒜 := mem_assortmentActions_iff.mpr ⟨({1, 2} : Finset (Fin 3)), by decide, rfl⟩
  have hlt : ⟪v, b⟫_ℝ < 1 := by
    rw [hv_inner]
    have hb0 : b 0 = 0 := by simp [b, assortmentIndicator_apply]
    linarith
  have hcone : (strictNormalCone 𝒜 b).Nonempty :=
    ⟨b, assortmentIndicator_mem_strictNormalCone (n := 3) (K := 2) (S := {1, 2}) (by decide)⟩
  have hempty := subdifferential_sparsePerturbMomentReg_eq_empty_of_exposed h𝒜 hε hμ_mem
    hle heq hb hlt hcone
  exact absurd (hempty ▸ hθNext) (Set.notMem_empty θNext)

end AssortmentPolytopeAndMDP

end Papers.arxiv_2505_19053
