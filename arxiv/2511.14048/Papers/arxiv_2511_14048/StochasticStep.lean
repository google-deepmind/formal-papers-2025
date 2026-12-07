module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zifan Wang, Georgios Pantazis, Sergio
   Grammatico, Michael M. Zavlanos, Karl H. Johansson, "Wasserstein Distributionally Robust Nash
   Equilibrium Seeking with Heterogeneous Data: A Lagrangian Approach", arXiv:2511.14048,
   https://arxiv.org/abs/2511.14048. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14048.AlgorithmDynamics

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Single-Step Squared-Norm Bound and Measurability/Independence Integrability Helpers

This module establishes the deterministic single-step squared-norm contraction estimate for
`algoStep` alongside boundedness, measurability, and independence integrability lemmas used in the
convergence proof of Theorem 13 in Section 3.2 of Zifan Wang, Georgios Pantazis, Sergio Grammatico,
Michael M. Zavlanos, and Karl H. Johansson, *Wasserstein Distributionally Robust Nash Equilibrium
Seeking with Heterogeneous Data: A Lagrangian Approach* (`arXiv:2511.14048v2`), in Lean with
standard axioms (followed by `Papers.arxiv_2511_14048.StochasticContraction` and
`Papers.arxiv_2511_14048.StochasticConvergence`):

1. **Deterministic single-step inequality**: `norm_algoStep_sub_sq_le` bounds
   `‖algoStep ... x z - xStar‖ ^ 2` relative to any Lagrangian DRNE `xStar`.
2. **Integrability, continuity, and independence lemmas**:
   `integrable_of_bounded_measurable`, `integral_comp_indepFun_of_bounded`,
   `integrable_finset_sum_of_integrable`, `integral_finset_sum_of_integrable`,
   `continuous_innerMaxMap_of_xi_grad_cont`, `mem_jointStrategySet_ae_map`, and
   `integrable_comp_pair_of_bounded`.

## Main declarations

- `Papers.arxiv_2511_14048.norm_algoStep_sub_sq_le`,
  `Papers.arxiv_2511_14048.integrable_of_bounded_measurable`,
  `Papers.arxiv_2511_14048.integral_comp_indepFun_of_bounded`,
  `Papers.arxiv_2511_14048.integrable_finset_sum_of_integrable`,
  `Papers.arxiv_2511_14048.integral_finset_sum_of_integrable`,
  `Papers.arxiv_2511_14048.continuous_innerMaxMap_of_xi_grad_cont`,
  `Papers.arxiv_2511_14048.mem_jointStrategySet_ae_map`,
  `Papers.arxiv_2511_14048.integrable_comp_pair_of_bounded`.

## Source correspondence

Source file: `ifacconf.tex` (`\label{sec:algorithm}`, lines
389–419):

- Single-step squared-norm recursion: `norm_algoStep_sub_sq_le`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2511_14048

section StochasticStep

/-- Single-step Euclidean squared-norm bound on `algoStep` relative to any feasible equilibrium
point `xStar ∈ jointStrategySet X` satisfying the variational inequality for
`lagrangianPseudoGrad f Ξ ξSample lam`:
for any uniform step size `η₀ ≥ 0`, exact inner-maximizer evaluation vector `gExact`, and bounded
gradient error `‖gApprox - gExact‖`,
$$\sum_{i=1}^N \|x_{i,+} - x_i^\star\|^2 \le \|x - x^\star\|^2
  - 2 \eta_0 \langle \tilde{g}(x, z) - F_K(x^\star), x - x^\star \rangle
  + 2 \eta_0^2 \|\tilde{g}(x, z)\|^2,$$
more directly separated into the variance term, the inner-approximation bias term, and the
pseudo-gradient variational term. Here we state the exact per-agent and summed squared-norm
expansion relative to `xStar`. -/
theorem norm_algoStep_sub_sq_le {N n m : ℕ} {K : Fin N → ℕ}
    {X : Fin N → Set (DecisionVec n)} (hX : IsStandingStrategySet X)
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)}
    {ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m}
    {lam L_x ε : Fin N → ℝ}
    {approxMax : Fin N → JointDecision N n → UncertaintyVec m → UncertaintyVec m}
    {η₀ : ℝ} {x xStar : JointDecision N n} {z : Fin N → UncertaintyVec m}
    (hx : x ∈ jointStrategySet X)
    (hxStar : IsLagrangianDRNE X f (fun u v ↦ ‖u - v‖ ^ 2) Ξ ξSample lam xStar)
    (hΞ_ne : ∀ i, (Ξ i).Nonempty)
    (hΞ_closed : ∀ i, IsClosed (Ξ i)) (hΞ_conv : ∀ i, Convex ℝ (Ξ i))
    (hlam : ∀ i, 0 < lam i)
    (hf_conc : ∀ i z', ConcaveOn ℝ (Ξ i) (f i z'))
    (hf_diff : ∀ i z', Differentiable ℝ (f i z'))
    (hf_conv_x : ∀ i z' ξ, ξ ∈ Ξ i →
      ConvexOn ℝ (X i) (fun y ↦ f i (updateDecision z' i y) ξ))
    {gx : Fin N → JointDecision N n → UncertaintyVec m → JointDecision N n}
    (hgrad_xi_cont : ∀ i z' k, ContinuousAt
      (fun w ↦ gradient (f i w) (innerMaxMap f Ξ lam i z' (ξSample i k))) z')
    (hf_grad_x : ∀ i z' k, ∀ᶠ p in 𝓝 (z', innerMaxMap f Ξ lam i z' (ξSample i k)),
      HasGradientAt (fun w ↦ f i w p.2) (gx i p.1 p.2) p.1)
    (hgx_cont : ∀ i z' k,
      ContinuousAt (fun p : JointDecision N n × UncertaintyVec m ↦ gx i p.1 p.2)
        (z', innerMaxMap f Ξ lam i z' (ξSample i k)))
    (hLipX : IsOwnGradLipschitzInUncertainty X f Ξ L_x)
    (hLx : ∀ i, 0 ≤ L_x i)
    (happrox : IsApproxInnerMaximizer X f Ξ lam ε approxMax)
    (hη : 0 ≤ η₀) :
    let η : Fin N → ℝ := fun _ ↦ η₀
    let gApprox : JointDecision N n := WithLp.toLp 2 fun i : Fin N ↦
      gradient (fun y : DecisionVec n ↦
        f i (updateDecision x i y) (approxMax i x (z i))) (x i)
    let gExact : JointDecision N n := WithLp.toLp 2 fun i : Fin N ↦
      gradient (fun y : DecisionVec n ↦
        f i (updateDecision x i y) (innerMaxMap f Ξ lam i x (z i))) (x i)
    ‖algoStep X hX f η approxMax x z - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2
        - 2 * η₀ * inner ℝ (gExact - lagrangianPseudoGrad f Ξ ξSample lam xStar) (x - xStar)
        + 2 * η₀ * (∑ i : Fin N, L_x i * ε i * ‖x i - xStar i‖)
        + η₀ ^ 2 * ‖gApprox‖ ^ 2 := by
  intro η gApprox gExact
  have hxStar_mem : xStar ∈ jointStrategySet X := hxStar.1
  have hxStar_vi : GameTheory.IsVariationalInequalitySol (jointStrategySet X)
      (lagrangianPseudoGrad f Ξ ξSample lam) xStar :=
    (isVariationalInequalitySol_iff_isLagrangianDRNE (fun i ↦ (hX i).2.1) hΞ_ne hΞ_closed
      hΞ_conv hlam hf_conc hf_diff hf_conv_x hgrad_xi_cont hf_grad_x hgx_cont).mpr hxStar
  have hagent_bound : ∀ i : Fin N,
      ‖algoStep X hX f η approxMax x z i - xStar i‖ ^ 2 ≤
        ‖x i - xStar i‖ ^ 2 - 2 * η₀ * inner ℝ (gExact i) (x i - xStar i)
          + 2 * η₀ * (L_x i * ε i * ‖x i - xStar i‖) + η₀ ^ 2 * ‖gApprox i‖ ^ 2 := by
    intro i
    have hxiStar : xStar i ∈ X i := mem_jointStrategySet_iff.mp hxStar_mem i
    have hproj_self : GameTheory.hilbertProjection (X i) (hX i).2.2
        (hX i).1.isComplete (hX i).2.1 (xStar i) = xStar i :=
      GameTheory.hilbertProjection_eq_self (hX i).2.2 (hX i).1.isComplete (hX i).2.1 hxiStar
    have hlip := (GameTheory.lipschitzWith_one_hilbertProjection (X i) (hX i).2.2
      (hX i).1.isComplete (hX i).2.1).dist_le_mul
      (x i - η i • gApprox i) (xStar i)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, hproj_self] at hlip
    have hstep_i : algoStep X hX f η approxMax x z i =
        GameTheory.hilbertProjection (X i) (hX i).2.2 (hX i).1.isComplete (hX i).2.1
          (x i - η i • gApprox i) := rfl
    have hsq1 : ‖algoStep X hX f η approxMax x z i - xStar i‖ ^ 2 ≤
        ‖(x i - xStar i) - η₀ • gApprox i‖ ^ 2 := by
      rw [hstep_i]
      have hrew : x i - η i • gApprox i - xStar i = (x i - xStar i) - η₀ • gApprox i := by
        simp only [η]
        abel
      rw [hrew] at hlip
      have hnonneg : 0 ≤ ‖GameTheory.hilbertProjection (X i) (hX i).2.2 (hX i).1.isComplete
          (hX i).2.1 (x i - η i • gApprox i) - xStar i‖ := norm_nonneg _
      nlinarith
    have hexp : ‖(x i - xStar i) - η₀ • gApprox i‖ ^ 2 =
        ‖x i - xStar i‖ ^ 2 - 2 * η₀ * inner ℝ (gApprox i) (x i - xStar i) +
          η₀ ^ 2 * ‖gApprox i‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη, real_inner_smul_right,
        real_inner_comm]
      ring
    have herr_in :
        ‖gApprox i - gExact i‖ ≤ L_x i * ε i := by
      have happrox_mem : approxMax i x (z i) ∈ Ξ i := (happrox i).2.1 x hx (z i)
      have hexact_mem : innerMaxMap f Ξ lam i x (z i) ∈ Ξ i :=
        innerMaxMap_mem (hΞ_ne i) (hΞ_closed i) (hΞ_conv i)
          (hf_diff i x).continuous.continuousOn (hf_conc i x) (hlam i)
      have hlip_i := hLipX i x hx (approxMax i x (z i)) happrox_mem
        (innerMaxMap f Ξ lam i x (z i)) hexact_mem
      have hdist_i := (happrox i).2.2 x hx (z i)
      exact hlip_i.trans (mul_le_mul_of_nonneg_left hdist_i (hLx i))
    have hinner_diff :
        -inner ℝ (gApprox i) (x i - xStar i) ≤
          -inner ℝ (gExact i) (x i - xStar i) + L_x i * ε i * ‖x i - xStar i‖ := by
      have hcs : inner ℝ (gExact i - gApprox i) (x i - xStar i) ≤
          ‖gExact i - gApprox i‖ * ‖x i - xStar i‖ :=
        real_inner_le_norm _ _
      rw [norm_sub_rev] at hcs
      have hmul : ‖gApprox i - gExact i‖ * ‖x i - xStar i‖ ≤
          L_x i * ε i * ‖x i - xStar i‖ :=
        mul_le_mul_of_nonneg_right herr_in (norm_nonneg _)
      rw [inner_sub_left] at hcs
      linarith
    have hmul_diff :
        -(2 * η₀ * inner ℝ (gApprox i) (x i - xStar i)) ≤
          -(2 * η₀ * inner ℝ (gExact i) (x i - xStar i)) +
            2 * η₀ * (L_x i * ε i * ‖x i - xStar i‖) := by
      have h2η : 0 ≤ 2 * η₀ := by positivity
      calc -(2 * η₀ * inner ℝ (gApprox i) (x i - xStar i))
          = (2 * η₀) * (-inner ℝ (gApprox i) (x i - xStar i)) := by ring
        _ ≤ (2 * η₀) * (-inner ℝ (gExact i) (x i - xStar i) + L_x i * ε i * ‖x i - xStar i‖) :=
            mul_le_mul_of_nonneg_left hinner_diff h2η
        _ = -(2 * η₀ * inner ℝ (gExact i) (x i - xStar i)) +
              2 * η₀ * (L_x i * ε i * ‖x i - xStar i‖) := by ring
    linarith [hsq1, hexp, hmul_diff]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hagent_bound i
  have hvi_term : 0 ≤ inner ℝ (lagrangianPseudoGrad f Ξ ξSample lam xStar) (x - xStar) :=
    hxStar_vi.inner_nonneg hx
  have hnorm_step :
      ‖algoStep X hX f η approxMax x z - xStar‖ ^ 2 =
        ∑ i : Fin N, ‖algoStep X hX f η approxMax x z i - xStar i‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rfl
  have hnorm_x :
      ‖x - xStar‖ ^ 2 = ∑ i : Fin N, ‖x i - xStar i‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rfl
  have hnorm_g :
      ‖gApprox‖ ^ 2 = ∑ i : Fin N, ‖gApprox i‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
  have hinner_gExact :
      inner ℝ gExact (x - xStar) = ∑ i : Fin N, inner ℝ (gExact i) (x i - xStar i) := by
    rw [PiLp.inner_apply]
    rfl
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← hnorm_step, ← hnorm_x, ← hnorm_g, ← hinner_gExact] at hsum
  have hinner_split :
      inner ℝ (gExact - lagrangianPseudoGrad f Ξ ξSample lam xStar) (x - xStar) =
        inner ℝ gExact (x - xStar) -
          inner ℝ (lagrangianPseudoGrad f Ξ ξSample lam xStar) (x - xStar) :=
    inner_sub_left _ _ _
  rw [hinner_split]
  have hη_vi : 0 ≤ 2 * η₀ * inner ℝ (lagrangianPseudoGrad f Ξ ξSample lam xStar) (x - xStar) :=
    mul_nonneg (by positivity) hvi_term
  linarith

/-- A uniformly norm-bounded measurable map on a finite measure space is Bochner integrable. -/
lemma integrable_of_bounded_measurable {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {g : α → E} {C : ℝ} (hg : Measurable g) (hbdd : ∀ a, ‖g a‖ ≤ C) :
    Integrable g μ :=
  ⟨hg.aestronglyMeasurable, HasFiniteIntegral.of_bounded (Eventually.of_forall hbdd)⟩

/-- Fubini factorization of `∫ ω, φ (X ω) (Z ω) ∂P` into iterated marginal integrals for a
bounded measurable function `φ` of independent random variables `X ⟂ᵢ[P] Z`. -/
lemma integral_comp_indepFun_of_bounded {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Z : Ω → β} (hX : Measurable X) (hZ : Measurable Z) (hXZ : X ⟂ᵢ[P] Z)
    {φ : α → β → ℝ} (hφ : Measurable (Function.uncurry φ)) {C : ℝ}
    (hbdd : ∀ a b, ‖φ a b‖ ≤ C) :
    ∫ ω, φ (X ω) (Z ω) ∂P = ∫ a, (∫ b, φ a b ∂(P.map Z)) ∂(P.map X) := by
  have : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P.map Z) :=
    ⟨by rw [Measure.map_apply hZ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  change ∫ ω, Function.uncurry φ (X ω, Z ω) ∂P = _
  rw [← integral_map (hX.prodMk hZ).aemeasurable hφ.aestronglyMeasurable]
  rw [hXZ.map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable]
  have hint : Integrable (Function.uncurry φ) ((P.map X).prod (P.map Z)) :=
    integrable_of_bounded_measurable hφ (fun p ↦ hbdd p.1 p.2)
  exact MeasureTheory.integral_prod (Function.uncurry φ) hint

/-- Finite sums of integrable real-valued functions remain integrable. -/
lemma integrable_finset_sum_of_integrable {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {g : ι → α → ℝ}
    (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, g i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- Linearity of the Bochner integral over finite sums of integrable real-valued functions. -/
lemma integral_finset_sum_of_integrable {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {g : ι → α → ℝ}
    (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ a, ∑ i ∈ s, g i a ∂μ = ∑ i ∈ s, ∫ a, g i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add (hg i (Finset.mem_insert_self i s))
          (integrable_finset_sum_of_integrable s fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)),
        ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

/-- Joint continuity of `(x, z) ↦ innerMaxMap f Ξ lam i x z` under pointwise continuity at
every `x` of `w ↦ gradient (f i w) ξ`. -/
lemma continuous_innerMaxMap_of_xi_grad_cont {N n m : ℕ}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)} {lam : Fin N → ℝ} {i : Fin N}
    (hΞ_ne : (Ξ i).Nonempty) (hΞ_closed : IsClosed (Ξ i)) (hΞ_conv : Convex ℝ (Ξ i))
    (hlam : 0 < lam i)
    (hf_conc : ∀ x, ConcaveOn ℝ (Ξ i) (f i x))
    (hf_diff : ∀ x, Differentiable ℝ (f i x))
    (hgrad_xi_cont : ∀ x ξ, ContinuousAt (fun z ↦ gradient (f i z) ξ) x) :
    Continuous (fun p : JointDecision N n × UncertaintyVec m ↦
      innerMaxMap f Ξ lam i p.1 p.2) :=
  continuous_innerMaxMap hΞ_ne hΞ_closed hΞ_conv hlam hf_conc hf_diff
    fun ξ ↦ continuous_iff_continuousAt.mpr fun x ↦ hgrad_xi_cont x ξ

/-- Under `IsStandingStrategySet X`, the pushforward law of iterate `algoIterates ... t` under
`trajectoryMeasure ξSample` is supported almost surely on `jointStrategySet X`. -/
lemma mem_jointStrategySet_ae_map {N n m : ℕ} {K : Fin N → ℕ}
    {X : Fin N → Set (DecisionVec n)} (hX : IsStandingStrategySet X)
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ} {η : Fin N → ℝ}
    {approxMax : Fin N → JointDecision N n → UncertaintyVec m → UncertaintyVec m}
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m) (hK : ∀ i, 0 < K i)
    (happrox_meas : ∀ i, Measurable (Function.uncurry (approxMax i)))
    (hgrad_meas : ∀ i, Measurable (fun p : JointDecision N n × UncertaintyVec m ↦
      gradient (fun y : DecisionVec n ↦ f i (updateDecision p.1 i y) p.2) (p.1 i)))
    {x₀ : JointDecision N n} (hx₀ : x₀ ∈ jointStrategySet X) (t : ℕ) :
    ∀ᵐ x' ∂((trajectoryMeasure ξSample).map
        (fun ω : SamplePath N m ↦ algoIterates X hX f η approxMax x₀ ω t)),
      x' ∈ jointStrategySet X := by
  have : IsProbabilityMeasure (stepSampleMeasure ξSample) :=
    isProbabilityMeasure_stepSampleMeasure ξSample hK
  have : IsProbabilityMeasure (trajectoryMeasure ξSample) :=
    isProbabilityMeasure_trajectoryMeasure ξSample hK
  have hmeas_x : Measurable (fun ω : SamplePath N m ↦ algoIterates X hX f η approxMax x₀ ω t) :=
    measurable_algoIterates hX happrox_meas hgrad_meas x₀ t
  have hclosed : IsClosed (jointStrategySet X) :=
    isClosed_jointStrategySet fun i ↦ (hX i).1
  have hcompl : {a : JointDecision N n | a ∉ jointStrategySet X} = (jointStrategySet X)ᶜ := rfl
  rw [ae_iff, hcompl, Measure.map_apply hmeas_x hclosed.measurableSet.compl]
  have hpre : (fun ω : SamplePath N m ↦ algoIterates X hX f η approxMax x₀ ω t) ⁻¹'
      (jointStrategySet X)ᶜ = ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
    exact algoIterates_mem_jointStrategySet hX f η approxMax hx₀ ω t
  rw [hpre, measure_empty]

/-- Integrability of `ω ↦ φ (Xrv ω, Zrv ω)` for bounded measurable `φ` and measurable `Xrv`,
`Zrv` on a finite measure space. -/
lemma integrable_comp_pair_of_bounded {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsFiniteMeasure P]
    {φ : α × β → ℝ} (hφ : Measurable φ) {C : ℝ} (hbdd : ∀ a b, ‖φ (a, b)‖ ≤ C)
    {Xrv : Ω → α} {Zrv : Ω → β}
    (hX_meas : Measurable Xrv) (hZ_meas : Measurable Zrv) :
    Integrable (fun ω ↦ φ (Xrv ω, Zrv ω)) P :=
  integrable_of_bounded_measurable (hφ.comp (hX_meas.prodMk hZ_meas))
    fun ω ↦ hbdd (Xrv ω) (Zrv ω)

end StochasticStep

end Papers.arxiv_2511_14048
