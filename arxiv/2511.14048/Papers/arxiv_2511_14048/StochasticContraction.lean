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

public import Papers.arxiv_2511_14048.StochasticStep

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Expected One-Step Contraction for Projected Stochastic Pseudo-Gradient Iterates

This module derives the expected one-step squared-norm contraction bound for Algorithm 1 in
Section 3.2 of Zifan Wang, Georgios Pantazis, Sergio Grammatico, Michael M. Zavlanos, and Karl H.
Johansson, *Wasserstein Distributionally Robust Nash Equilibrium Seeking with Heterogeneous Data: A
Lagrangian Approach* (`arXiv:2511.14048v2`), in Lean with standard axioms (followed by
`Papers.arxiv_2511_14048.StochasticConvergence`):

- Combining `norm_algoStep_sub_sq_le` (`StochasticStep`), iterate-sample independence
  (`indepFun_algoIterates_eval`), and $\bar{\mu}$-strong monotonicity of `lagrangianPseudoGrad`
  yields `integral_norm_algoIterates_succ_sub_sq_le`.

## Main declarations

- `Papers.arxiv_2511_14048.integral_norm_algoIterates_succ_sub_sq_le`.

## Source correspondence

Source file: `ifacconf.tex` (`\label{sec:algorithm}`, lines
389–437):

- Expected one-step contraction: `integral_norm_algoIterates_succ_sub_sq_le`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2511_14048

section StochasticContraction

private def phi2TruncDef {N n m : ℕ} {K : Fin N → ℕ}
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (Ξ : Fin N → Set (UncertaintyVec m))
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (lam : Fin N → ℝ) (D U : ℝ) (xStar : JointDecision N n)
    (x' : JointDecision N n) (z : Fin N → UncertaintyVec m) : ℝ :=
  let Fstar := lagrangianPseudoGrad f Ξ ξSample lam xStar
  ∑ i : Fin N,
    if ‖gradient (fun y : DecisionVec n ↦
        f i (updateDecision x' i y) (innerMaxMap f Ξ lam i x' (z i))) (x' i)‖ ≤ U ∧
        ‖x' - xStar‖ ≤ D then
      inner ℝ (gradient (fun y : DecisionVec n ↦
          f i (updateDecision x' i y) (innerMaxMap f Ξ lam i x' (z i))) (x' i) -
        Fstar i) (x' i - xStar i)
    else 0

private lemma measurable_phi2TruncDef {N n m : ℕ} {K : Fin N → ℕ}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)}
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (lam : Fin N → ℝ) (D U : ℝ) (xStar : JointDecision N n)
    (hinnerMax_meas : ∀ i : Fin N, Measurable (fun p : JointDecision N n × UncertaintyVec m ↦
      innerMaxMap f Ξ lam i p.1 p.2))
    (hgrad_meas : ∀ i : Fin N, Measurable (fun p : JointDecision N n × UncertaintyVec m ↦
      gradient (fun y : DecisionVec n ↦ f i (updateDecision p.1 i y) p.2) (p.1 i))) :
    Measurable (Function.uncurry (phi2TruncDef f Ξ ξSample lam D U xStar)) := by
  let Fstar := lagrangianPseudoGrad f Ξ ξSample lam xStar
  refine Finset.measurable_sum (Finset.univ : Finset (Fin N)) fun i _ ↦ ?_
  have hgrad_i : Measurable (fun p : JointDecision N n × (Fin N → UncertaintyVec m) ↦
      gradient (fun y : DecisionVec n ↦
        f i (updateDecision p.1 i y) (innerMaxMap f Ξ lam i p.1 (p.2 i))) (p.1 i)) :=
    (hgrad_meas i).comp (measurable_fst.prodMk
      ((hinnerMax_meas i).comp
        (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))))
  have hset : MeasurableSet {p : JointDecision N n × (Fin N → UncertaintyVec m) |
      ‖gradient (fun y : DecisionVec n ↦
        f i (updateDecision p.1 i y) (innerMaxMap f Ξ lam i p.1 (p.2 i))) (p.1 i)‖ ≤ U ∧
      ‖p.1 - xStar‖ ≤ D} :=
    (measurableSet_le hgrad_i.norm measurable_const).inter
      (measurableSet_le (measurable_fst.sub_const xStar).norm measurable_const)
  have hval : Measurable (fun p : JointDecision N n × (Fin N → UncertaintyVec m) ↦
      inner ℝ (gradient (fun y : DecisionVec n ↦
          f i (updateDecision p.1 i y) (innerMaxMap f Ξ lam i p.1 (p.2 i))) (p.1 i) -
        Fstar i) (p.1 i - xStar i)) :=
    continuous_inner.measurable.comp
      ((hgrad_i.sub_const (Fstar i)).prodMk
        (((PiLp.continuous_apply 2 (fun _ : Fin N ↦ DecisionVec n) i).measurable.comp
          measurable_fst).sub_const (xStar i)))
  exact hval.ite hset measurable_const

private lemma phi2TruncDef_bdd {N n m : ℕ} {K : Fin N → ℕ}
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (Ξ : Fin N → Set (UncertaintyVec m))
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (lam : Fin N → ℝ) (D U : ℝ) (xStar : JointDecision N n)
    (x' : JointDecision N n) (z : Fin N → UncertaintyVec m) :
    ‖phi2TruncDef f Ξ ξSample lam D U xStar x' z‖ ≤
      ∑ i : Fin N, (max U 0 + ‖lagrangianPseudoGrad f Ξ ξSample lam xStar i‖) * max D 0 := by
  let Fstar := lagrangianPseudoGrad f Ξ ξSample lam xStar
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  split_ifs with hcond
  · have h1 : ‖gradient (fun y : DecisionVec n ↦
        f i (updateDecision x' i y) (innerMaxMap f Ξ lam i x' (z i))) (x' i) - Fstar i‖ ≤
        max U 0 + ‖Fstar i‖ :=
      (norm_sub_le _ _).trans (add_le_add (hcond.1.trans (le_max_left _ _)) le_rfl)
    have h2 : ‖x' i - xStar i‖ ≤ max D 0 :=
      (PiLp.norm_apply_le (x' - xStar) i).trans (hcond.2.trans (le_max_left _ _))
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul h1 h2 (norm_nonneg _) (add_nonneg (le_max_right _ _) (norm_nonneg _)))
  · simp only [norm_zero]
    exact mul_nonneg (add_nonneg (le_max_right _ _) (norm_nonneg _)) (le_max_right _ _)

private lemma integral_phi2_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N n m : ℕ} {K : Fin N → ℕ}
    {X : Fin N → Set (DecisionVec n)}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)}
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (lam : Fin N → ℝ) {μBar D U : ℝ} {xStar : JointDecision N n}
    {Xrv : Ω → JointDecision N n} {Zrv : Ω → (Fin N → UncertaintyVec m)}
    (hK : ∀ i, 0 < K i)
    (hxStar_mem : xStar ∈ jointStrategySet X)
    (hΞ_ne : ∀ i, (Ξ i).Nonempty) (hΞ_closed : ∀ i, IsClosed (Ξ i)) (hΞ_conv : ∀ i, Convex ℝ (Ξ i))
    (hlam : ∀ i, 0 < lam i)
    (hf_conc : ∀ i z', ConcaveOn ℝ (Ξ i) (f i z'))
    (hf_diff : ∀ i z', Differentiable ℝ (f i z'))
    (hinnerMax_meas : ∀ i : Fin N, Measurable (fun p : JointDecision N n × UncertaintyVec m ↦
      innerMaxMap f Ξ lam i p.1 p.2))
    (hgrad_meas : ∀ i : Fin N, Measurable (fun p : JointDecision N n × UncertaintyVec m ↦
      gradient (fun y : DecisionVec n ↦ f i (updateDecision p.1 i y) p.2) (p.1 i)))
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn (jointStrategySet X) μBar
      (lagrangianPseudoGrad f Ξ ξSample lam))
    (hX_bdd : ∀ x ∈ jointStrategySet X, ‖x - xStar‖ ≤ D)
    (hgrad_bdd : ∀ x ∈ jointStrategySet X, ∀ i : Fin N, ∀ ξ ∈ Ξ i,
      ‖gradient (fun y : DecisionVec n ↦ f i (updateDecision x i y) ξ) (x i)‖ ≤ U)
    (hX_meas : Measurable Xrv) (hZ_meas : Measurable Zrv)
    (hXZ : Xrv ⟂ᵢ[P] Zrv)
    (hZ_law : P.map Zrv = stepSampleMeasure ξSample)
    (hX_ae : ∀ᵐ x' ∂(P.map Xrv), x' ∈ jointStrategySet X) :
    μBar * ∫ ω, ‖Xrv ω - xStar‖ ^ 2 ∂P ≤
      ∫ ω, phi2TruncDef f Ξ ξSample lam D U xStar (Xrv ω) (Zrv ω) ∂P := by
  have : IsProbabilityMeasure (stepSampleMeasure ξSample) :=
    isProbabilityMeasure_stepSampleMeasure ξSample hK
  have hphi2Trunc_meas := measurable_phi2TruncDef ξSample lam D U xStar hinnerMax_meas hgrad_meas
  have hphi2Trunc_bdd := phi2TruncDef_bdd f Ξ ξSample lam D U xStar
  have heq2 : ∫ ω, phi2TruncDef f Ξ ξSample lam D U xStar (Xrv ω) (Zrv ω) ∂P =
      ∫ x', (∫ z, phi2TruncDef f Ξ ξSample lam D U xStar x' z ∂(P.map Zrv)) ∂(P.map Xrv) :=
    integral_comp_indepFun_of_bounded hX_meas hZ_meas hXZ hphi2Trunc_meas hphi2Trunc_bdd
  rw [heq2, hZ_law]
  let Fstar := lagrangianPseudoGrad f Ξ ξSample lam xStar
  have hinner_eq : ∀ x' ∈ jointStrategySet X,
      ∫ z, phi2TruncDef f Ξ ξSample lam D U xStar x' z ∂stepSampleMeasure ξSample =
        inner ℝ (lagrangianPseudoGrad f Ξ ξSample lam x' - Fstar) (x' - xStar) := by
    intro x' hx'
    have heq_x' : (fun z ↦ phi2TruncDef f Ξ ξSample lam D U xStar x' z) = fun z ↦
        ∑ i : Fin N, inner ℝ (gradient (fun y : DecisionVec n ↦
            f i (updateDecision x' i y) (innerMaxMap f Ξ lam i x' (z i))) (x' i) -
          Fstar i) (x' i - xStar i) := by
      funext z
      simp only [phi2TruncDef, Fstar]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have himem : innerMaxMap f Ξ lam i x' (z i) ∈ Ξ i :=
        innerMaxMap_mem (hΞ_ne i) (hΞ_closed i) (hΞ_conv i)
          (hf_diff i x').continuous.continuousOn (hf_conc i x') (hlam i)
      have hbd1 := hgrad_bdd x' hx' i (innerMaxMap f Ξ lam i x' (z i)) himem
      have hbd2 := hX_bdd x' hx'
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hbd1, hbd2⟩ hnot
    rw [heq_x']
    have hterm_int : ∀ i : Fin N,
        Integrable (fun z : Fin N → UncertaintyVec m ↦
          inner ℝ (gradient (fun y : DecisionVec n ↦
              f i (updateDecision x' i y) (innerMaxMap f Ξ lam i x' (z i))) (x' i) -
            Fstar i) (x' i - xStar i)) (stepSampleMeasure ξSample) := by
      intro i
      have hi_meas : Measurable (fun z : Fin N → UncertaintyVec m ↦
          inner ℝ (gradient (fun y : DecisionVec n ↦
              f i (updateDecision x' i y) (innerMaxMap f Ξ lam i x' (z i))) (x' i) -
            Fstar i) (x' i - xStar i)) := by
        have hg : Measurable (fun ζ : UncertaintyVec m ↦
            gradient (fun y : DecisionVec n ↦
              f i (updateDecision x' i y) (innerMaxMap f Ξ lam i x' ζ)) (x' i)) :=
          (hgrad_meas i).comp (measurable_const.prodMk
            ((hinnerMax_meas i).comp (measurable_const.prodMk measurable_id)))
        exact continuous_inner.measurable.comp
          (((hg.sub_const (Fstar i)).comp (measurable_pi_apply i)).prodMk measurable_const)
      refine integrable_of_bounded_measurable hi_meas
        (C := (max U 0 + ‖Fstar i‖) * ‖x' i - xStar i‖) fun z ↦ ?_
      have him : innerMaxMap f Ξ lam i x' (z i) ∈ Ξ i :=
        innerMaxMap_mem (hΞ_ne i) (hΞ_closed i) (hΞ_conv i)
          (hf_diff i x').continuous.continuousOn (hf_conc i x') (hlam i)
      have hbi : ‖gradient (fun y : DecisionVec n ↦
          f i (updateDecision x' i y) (innerMaxMap f Ξ lam i x' (z i))) (x' i) - Fstar i‖ ≤
          max U 0 + ‖Fstar i‖ :=
        (norm_sub_le _ _).trans
          (add_le_add ((hgrad_bdd x' hx' i _ him).trans (le_max_left _ _)) le_rfl)
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hbi (norm_nonneg _))
    rw [integral_finset_sum_of_integrable Finset.univ (fun i _ ↦ hterm_int i)]
    have hcoord : ∀ i : Fin N,
        ∫ z : Fin N → UncertaintyVec m,
          inner ℝ (gradient (fun y : DecisionVec n ↦
              f i (updateDecision x' i y) (innerMaxMap f Ξ lam i x' (z i))) (x' i) -
            Fstar i) (x' i - xStar i) ∂stepSampleMeasure ξSample =
          inner ℝ (lagrangianPseudoGrad f Ξ ξSample lam x' i - Fstar i) (x' i - xStar i) := by
      intro i
      let g : UncertaintyVec m → ℝ := fun ζ ↦
        inner ℝ (gradient (fun y : DecisionVec n ↦
            f i (updateDecision x' i y) (innerMaxMap f Ξ lam i x' ζ)) (x' i) -
          Fstar i) (x' i - xStar i)
      have hg_meas : Measurable g :=
        continuous_inner.measurable.comp
          ((((hgrad_meas i).comp (measurable_const.prodMk
            ((hinnerMax_meas i).comp (measurable_const.prodMk measurable_id)))).sub_const
            (Fstar i)).prodMk measurable_const)
      change ∫ z, g (z i) ∂stepSampleMeasure ξSample = _
      rw [integral_comp_eval_stepSampleMeasure_measurable ξSample hK i g hg_meas, smul_eq_mul]
      simp only [g, lagrangianPseudoGrad_apply, real_inner_smul_left, inner_sub_left, sum_inner]
      have hsum_const : ∑ _ : Fin (K i), inner ℝ (Fstar i) (x' i - xStar i) =
          (K i : ℝ) * inner ℝ (Fstar i) (x' i - xStar i) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hK_pos : (0 : ℝ) < K i := Nat.cast_pos.mpr (hK i)
      rw [Finset.sum_sub_distrib, hsum_const, mul_sub, ← mul_assoc,
        inv_mul_cancel₀ hK_pos.ne', one_mul]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcoord i]
    rfl
  have hlow_ae : (fun x' ↦ μBar * ‖x' - xStar‖ ^ 2) ≤ᵐ[(P.map Xrv)]
      fun x' ↦ ∫ z, phi2TruncDef f Ξ ξSample lam D U xStar x' z ∂stepSampleMeasure ξSample := by
    filter_upwards [hX_ae] with x' hx'
    rw [hinner_eq x' hx']
    exact hstrong x' hx' xStar hxStar_mem
  have hmap_int1 : Integrable (fun x' : JointDecision N n ↦ μBar * ‖x' - xStar‖ ^ 2)
      (P.map Xrv) := by
    have hm : Measurable (fun x' : JointDecision N n ↦ μBar * ‖x' - xStar‖ ^ 2) :=
      ((measurable_id.sub_const xStar).norm.pow_const 2).const_mul μBar
    refine ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := |μBar| * D ^ 2) ?_⟩
    filter_upwards [hX_ae] with x' hx'
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (‖x' - xStar‖))]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hX_bdd x' hx') 2) (abs_nonneg _)
  have hmap_int2 : Integrable (fun x' : JointDecision N n ↦
      ∫ z, phi2TruncDef f Ξ ξSample lam D U xStar x' z ∂stepSampleMeasure ξSample) (P.map Xrv) := by
    have : IsProbabilityMeasure (P.map Xrv) :=
      ⟨by rw [Measure.map_apply hX_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hprod_int : Integrable (Function.uncurry (phi2TruncDef f Ξ ξSample lam D U xStar))
        ((P.map Xrv).prod (stepSampleMeasure ξSample)) :=
      integrable_of_bounded_measurable hphi2Trunc_meas fun p ↦ hphi2Trunc_bdd p.1 p.2
    exact hprod_int.integral_prod_left
  have hlow_int := integral_mono_ae hmap_int1 hmap_int2 hlow_ae
  have hpull : ∫ x', μBar * ‖x' - xStar‖ ^ 2 ∂(P.map Xrv) = μBar * ∫ ω, ‖Xrv ω - xStar‖ ^ 2 ∂P := by
    have hm : Measurable (fun x' : JointDecision N n ↦ μBar * ‖x' - xStar‖ ^ 2) :=
      ((measurable_id.sub_const xStar).norm.pow_const 2).const_mul μBar
    rw [integral_map hX_meas.aemeasurable hm.aestronglyMeasurable, integral_const_mul]
  rwa [hpull] at hlow_int

/-- **Expected one-step contraction**: under the standing assumptions, strong monotonicity with
modulus `μBar` (`lagrangianPseudoGrad` on `jointStrategySet X`), bounded domain diameter
`∀ x ∈ jointStrategySet X, ‖x - xStar‖ ≤ D`, and bounded sample partial gradients
`‖∇_{x_i} f_i(x, ξ)‖ ≤ U` on `X × Ξ_i`, for any uniform step size `η₀ ≥ 0`,
$$\mathbb{E}[\|x_{t+1} - x^\star\|^2]
  \le (1 - 2\eta_0 \bar{\mu})\,\mathbb{E}[\|x_t - x^\star\|^2]
    + 2 \eta_0 \sum_{i=1}^N L_{x_i} \varepsilon_i\,\mathbb{E}[\|x_{i,t} - x_i^\star\|]
    + \eta_0^2 N U^2.$$ -/
theorem integral_norm_algoIterates_succ_sub_sq_le {N n m : ℕ} {K : Fin N → ℕ}
    {X : Fin N → Set (DecisionVec n)} (hX : IsStandingStrategySet X)
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)}
    {ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m}
    {lam L_x ε : Fin N → ℝ}
    {approxMax : Fin N → JointDecision N n → UncertaintyVec m → UncertaintyVec m}
    {η₀ μBar D U : ℝ} {x₀ xStar : JointDecision N n}
    (hK : ∀ i, 0 < K i)
    (hx₀ : x₀ ∈ jointStrategySet X)
    (hxStar : IsLagrangianDRNE X f (fun u v ↦ ‖u - v‖ ^ 2) Ξ ξSample lam xStar)
    (hΞ_ne : ∀ i, (Ξ i).Nonempty)
    (hΞ_closed : ∀ i, IsClosed (Ξ i)) (hΞ_conv : ∀ i, Convex ℝ (Ξ i))
    (hlam : ∀ i, 0 < lam i)
    (hf_conc : ∀ i z', ConcaveOn ℝ (Ξ i) (f i z'))
    (hf_diff : ∀ i z', Differentiable ℝ (f i z'))
    (hf_conv_x : ∀ i z' ξ, ξ ∈ Ξ i →
      ConvexOn ℝ (X i) (fun y ↦ f i (updateDecision z' i y) ξ))
    {gx : Fin N → JointDecision N n → UncertaintyVec m → JointDecision N n}
    (hgrad_xi_cont : ∀ i z' ξ, ContinuousAt (fun w ↦ gradient (f i w) ξ) z')
    (hf_grad_x : ∀ i z' k, ∀ᶠ p in 𝓝 (z', innerMaxMap f Ξ lam i z' (ξSample i k)),
      HasGradientAt (fun w ↦ f i w p.2) (gx i p.1 p.2) p.1)
    (hgx_cont : ∀ i z' k,
      ContinuousAt (fun p : JointDecision N n × UncertaintyVec m ↦ gx i p.1 p.2)
        (z', innerMaxMap f Ξ lam i z' (ξSample i k)))
    (hLipX : IsOwnGradLipschitzInUncertainty X f Ξ L_x)
    (hLx : ∀ i, 0 ≤ L_x i)
    (happrox : IsApproxInnerMaximizer X f Ξ lam ε approxMax)
    (hgrad_meas : ∀ i, Measurable (fun p : JointDecision N n × UncertaintyVec m ↦
      gradient (fun y : DecisionVec n ↦ f i (updateDecision p.1 i y) p.2) (p.1 i)))
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn (jointStrategySet X) μBar
      (lagrangianPseudoGrad f Ξ ξSample lam))
    (hX_bdd : ∀ x ∈ jointStrategySet X, ‖x - xStar‖ ≤ D)
    (hgrad_bdd : ∀ x ∈ jointStrategySet X, ∀ i : Fin N, ∀ ξ ∈ Ξ i,
      ‖gradient (fun y : DecisionVec n ↦ f i (updateDecision x i y) ξ) (x i)‖ ≤ U)
    (hη : 0 ≤ η₀) (t : ℕ) :
    let η : Fin N → ℝ := fun _ ↦ η₀
    let P := trajectoryMeasure ξSample
    let x := algoIterates X hX f η approxMax x₀
    ∫ ω, ‖x ω (t + 1) - xStar‖ ^ 2 ∂P ≤
      (1 - 2 * η₀ * μBar) * (∫ ω, ‖x ω t - xStar‖ ^ 2 ∂P)
        + 2 * η₀ * ∫ ω, ∑ i : Fin N, L_x i * ε i * ‖x ω t i - xStar i‖ ∂P
        + η₀ ^ 2 * ((N : ℝ) * U ^ 2) := by
  intro η
  set P := trajectoryMeasure ξSample
  set x := algoIterates X hX f η approxMax x₀
  have : IsProbabilityMeasure (stepSampleMeasure ξSample) :=
    isProbabilityMeasure_stepSampleMeasure ξSample hK
  have : IsProbabilityMeasure P := isProbabilityMeasure_trajectoryMeasure ξSample hK
  have hx_mem : ∀ ω, x ω t ∈ jointStrategySet X := fun ω ↦
    algoIterates_mem_jointStrategySet hX f η approxMax hx₀ ω t
  have hx1_mem : ∀ ω, x ω (t + 1) ∈ jointStrategySet X := fun ω ↦
    algoIterates_mem_jointStrategySet hX f η approxMax hx₀ ω (t + 1)
  have hxStar_mem : xStar ∈ jointStrategySet X := hxStar.1
  have hmeas_x : Measurable (fun ω ↦ x ω t) :=
    measurable_algoIterates hX (fun i ↦ (happrox i).1) hgrad_meas x₀ t
  have hmeas_x1 : Measurable (fun ω ↦ x ω (t + 1)) :=
    measurable_algoIterates hX (fun i ↦ (happrox i).1) hgrad_meas x₀ (t + 1)
  have hmeas_z : Measurable (fun ω : SamplePath N m ↦ ω t) := measurable_pi_apply t
  have hind : (fun ω ↦ x ω t) ⟂ᵢ[P] (fun ω ↦ ω t) :=
    indepFun_algoIterates_eval hX ξSample hK (fun i ↦ (happrox i).1) hgrad_meas x₀ t
  have hinnerMax_meas : ∀ i : Fin N, Measurable (fun p : JointDecision N n × UncertaintyVec m ↦
      innerMaxMap f Ξ lam i p.1 p.2) := fun i ↦
    (continuous_innerMaxMap_of_xi_grad_cont (hΞ_ne i) (hΞ_closed i) (hΞ_conv i) (hlam i)
      (hf_conc i) (hf_diff i) (hgrad_xi_cont i)).measurable
  let gEx : JointDecision N n → (Fin N → UncertaintyVec m) → JointDecision N n :=
    fun x' z ↦ WithLp.toLp 2 fun i : Fin N ↦
      gradient (fun y : DecisionVec n ↦
        f i (updateDecision x' i y) (innerMaxMap f Ξ lam i x' (z i))) (x' i)
  let gAp : JointDecision N n → (Fin N → UncertaintyVec m) → JointDecision N n :=
    fun x' z ↦ WithLp.toLp 2 fun i : Fin N ↦
      gradient (fun y : DecisionVec n ↦
        f i (updateDecision x' i y) (approxMax i x' (z i))) (x' i)
  have hpoint : ∀ ω : SamplePath N m,
      ‖x ω (t + 1) - xStar‖ ^ 2 ≤
        ‖x ω t - xStar‖ ^ 2
          - 2 * η₀ * inner ℝ (gEx (x ω t) (ω t) -
              lagrangianPseudoGrad f Ξ ξSample lam xStar) (x ω t - xStar)
          + 2 * η₀ * (∑ i : Fin N, L_x i * ε i * ‖x ω t i - xStar i‖)
          + η₀ ^ 2 * ‖gAp (x ω t) (ω t)‖ ^ 2 := fun ω ↦
    norm_algoStep_sub_sq_le hX (hx_mem ω) hxStar hΞ_ne hΞ_closed hΞ_conv hlam
      hf_conc hf_diff hf_conv_x (fun i z' k ↦ hgrad_xi_cont i z' _) hf_grad_x hgx_cont
      hLipX hLx happrox hη
  have hgEx_meas : Measurable (Function.uncurry gEx) := by
    have hcomp : ∀ i : Fin N, Measurable (fun p : JointDecision N n × (Fin N → UncertaintyVec m) ↦
        gradient (fun y : DecisionVec n ↦
          f i (updateDecision p.1 i y) (innerMaxMap f Ξ lam i p.1 (p.2 i))) (p.1 i)) := by
      intro i
      have harg : Measurable (fun p : JointDecision N n × (Fin N → UncertaintyVec m) ↦
          (p.1, p.2 i)) :=
        measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
      exact (hgrad_meas i).comp (measurable_fst.prodMk ((hinnerMax_meas i).comp harg))
    exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr hcomp)
  have hgAp_meas : Measurable (Function.uncurry gAp) := by
    have hcomp : ∀ i : Fin N, Measurable (fun p : JointDecision N n × (Fin N → UncertaintyVec m) ↦
        gradient (fun y : DecisionVec n ↦
          f i (updateDecision p.1 i y) (approxMax i p.1 (p.2 i))) (p.1 i)) := by
      intro i
      have harg : Measurable (fun p : JointDecision N n × (Fin N → UncertaintyVec m) ↦
          (p.1, p.2 i)) :=
        measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
      exact (hgrad_meas i).comp (measurable_fst.prodMk ((happrox i).1.comp harg))
    exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr hcomp)
  let phi1 : SamplePath N m → ℝ := fun ω ↦ ‖x ω t - xStar‖ ^ 2
  let phi2 : JointDecision N n → (Fin N → UncertaintyVec m) → ℝ := fun x' z ↦
    inner ℝ (gEx x' z - lagrangianPseudoGrad f Ξ ξSample lam xStar) (x' - xStar)
  let phi3 : SamplePath N m → ℝ := fun ω ↦ ∑ i : Fin N, L_x i * ε i * ‖x ω t i - xStar i‖
  let phi4 : SamplePath N m → ℝ := fun ω ↦ ‖gAp (x ω t) (ω t)‖ ^ 2
  have hphi1_meas : Measurable phi1 := ((hmeas_x.sub_const xStar).norm).pow_const 2
  have hphi3_meas : Measurable phi3 := by
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    have hi : Measurable (fun ω ↦ ‖x ω t i - xStar i‖) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin N ↦ DecisionVec n) i).measurable.comp
        hmeas_x).sub_const _).norm
    exact hi.const_mul (L_x i * ε i)
  have hphi4_meas : Measurable phi4 :=
    ((hgAp_meas.comp (hmeas_x.prodMk hmeas_z)).norm).pow_const 2
  have hLHS_meas : Measurable (fun ω ↦ ‖x ω (t + 1) - xStar‖ ^ 2) :=
    ((hmeas_x1.sub_const xStar).norm).pow_const 2
  have hphi2_eq_trunc : ∀ x' ∈ jointStrategySet X, ∀ z : Fin N → UncertaintyVec m,
      phi2 x' z = phi2TruncDef f Ξ ξSample lam D U xStar x' z := by
    intro x' hx' z
    simp only [phi2, phi2TruncDef, gEx, PiLp.inner_apply, PiLp.sub_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have himem : innerMaxMap f Ξ lam i x' (z i) ∈ Ξ i :=
      innerMaxMap_mem (hΞ_ne i) (hΞ_closed i) (hΞ_conv i)
        (hf_diff i x').continuous.continuousOn (hf_conc i x') (hlam i)
    have hbd1 := hgrad_bdd x' hx' i (innerMaxMap f Ξ lam i x' (z i)) himem
    have hbd2 := hX_bdd x' hx'
    exact (ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hbd1, hbd2⟩ hnot).symm
  have hLHS_int : Integrable (fun ω ↦ ‖x ω (t + 1) - xStar‖ ^ 2) P :=
    integrable_of_bounded_measurable hLHS_meas fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hX_bdd _ (hx1_mem ω)) 2
  have hphi1_int : Integrable phi1 P :=
    integrable_of_bounded_measurable hphi1_meas fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hX_bdd _ (hx_mem ω)) 2
  have hphi2_int : Integrable (fun ω ↦ phi2 (x ω t) (ω t)) P := by
    have heq : (fun ω ↦ phi2 (x ω t) (ω t)) =
        fun ω ↦ Function.uncurry (phi2TruncDef f Ξ ξSample lam D U xStar) (x ω t, ω t) :=
      funext fun ω ↦ hphi2_eq_trunc (x ω t) (hx_mem ω) (ω t)
    rw [heq]
    exact integrable_comp_pair_of_bounded
      (measurable_phi2TruncDef ξSample lam D U xStar hinnerMax_meas hgrad_meas)
      (phi2TruncDef_bdd f Ξ ξSample lam D U xStar) hmeas_x hmeas_z
  have hphi3_int : Integrable phi3 P :=
    integrable_of_bounded_measurable hphi3_meas fun ω ↦ by
      calc ‖phi3 ω‖
          ≤ ∑ i : Fin N, ‖L_x i * ε i * ‖x ω t i - xStar i‖‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin N, L_x i * |ε i| * D := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hLx i),
              abs_of_nonneg (norm_nonneg _)]
            exact mul_le_mul_of_nonneg_left
              ((PiLp.norm_apply_le (x ω t - xStar) i).trans (hX_bdd _ (hx_mem ω)))
              (mul_nonneg (hLx i) (abs_nonneg _))
  have hphi4_int : Integrable phi4 P :=
    integrable_of_bounded_measurable hphi4_meas fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hsq : ‖gAp (x ω t) (ω t)‖ ^ 2 = ∑ i : Fin N, ‖gAp (x ω t) (ω t) i‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
      rw [hsq]
      calc ∑ i : Fin N, ‖gAp (x ω t) (ω t) i‖ ^ 2
          ≤ ∑ _ : Fin N, max U 0 ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have him : approxMax i (x ω t) (ω t i) ∈ Ξ i :=
              (happrox i).2.1 (x ω t) (hx_mem ω) (ω t i)
            have hbi := hgrad_bdd (x ω t) (hx_mem ω) i (approxMax i (x ω t) (ω t i)) him
            exact pow_le_pow_left₀ (norm_nonneg _) (hbi.trans (le_max_left _ _)) 2
        _ = (N : ℝ) * max U 0 ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hphi4_bound : ∀ ω : SamplePath N m, phi4 ω ≤ (N : ℝ) * U ^ 2 := by
    intro ω
    dsimp only [phi4]
    have hsq : ‖gAp (x ω t) (ω t)‖ ^ 2 = ∑ i : Fin N, ‖gAp (x ω t) (ω t) i‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
    rw [hsq]
    calc ∑ i : Fin N, ‖gAp (x ω t) (ω t) i‖ ^ 2
        ≤ ∑ _ : Fin N, U ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have him : approxMax i (x ω t) (ω t i) ∈ Ξ i :=
            (happrox i).2.1 (x ω t) (hx_mem ω) (ω t i)
          have hbi := hgrad_bdd (x ω t) (hx_mem ω) i (approxMax i (x ω t) (ω t i)) him
          exact pow_le_pow_left₀ (norm_nonneg _) hbi 2
      _ = (N : ℝ) * U ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hphi4_int_le : ∫ ω, phi4 ω ∂P ≤ (N : ℝ) * U ^ 2 := by
    calc ∫ ω, phi4 ω ∂P ≤ ∫ _ : SamplePath N m, (N : ℝ) * U ^ 2 ∂P :=
          integral_mono hphi4_int (integrable_const _) hphi4_bound
      _ = (N : ℝ) * U ^ 2 := by simp
  have hphi2_int_ge :
      μBar * ∫ ω, phi1 ω ∂P ≤ ∫ ω, phi2 (x ω t) (ω t) ∂P := by
    have heq1 : ∫ ω, phi2 (x ω t) (ω t) ∂P =
        ∫ ω, phi2TruncDef f Ξ ξSample lam D U xStar (x ω t) (ω t) ∂P :=
      integral_congr_ae (ae_of_all _ fun ω ↦ hphi2_eq_trunc (x ω t) (hx_mem ω) (ω t))
    rw [heq1]
    exact integral_phi2_ge ξSample lam hK hxStar_mem hΞ_ne hΞ_closed hΞ_conv hlam
      hf_conc hf_diff hinnerMax_meas hgrad_meas hstrong hX_bdd hgrad_bdd
      hmeas_x hmeas_z hind (map_eval_trajectoryMeasure ξSample hK t)
      (mem_jointStrategySet_ae_map hX ξSample hK (fun i ↦ (happrox i).1) hgrad_meas hx₀ t)
  have h12_int : Integrable (fun ω ↦ phi1 ω - 2 * η₀ * phi2 (x ω t) (ω t)) P :=
    hphi1_int.sub (hphi2_int.const_mul (2 * η₀))
  have h123_int : Integrable
      (fun ω ↦ phi1 ω - 2 * η₀ * phi2 (x ω t) (ω t) + 2 * η₀ * phi3 ω) P :=
    h12_int.add (hphi3_int.const_mul (2 * η₀))
  have hRHS_int : Integrable (fun ω ↦
      phi1 ω - 2 * η₀ * phi2 (x ω t) (ω t) + 2 * η₀ * phi3 ω + η₀ ^ 2 * phi4 ω) P :=
    h123_int.add (hphi4_int.const_mul (η₀ ^ 2))
  have hmono := integral_mono hLHS_int hRHS_int hpoint
  rw [integral_add h123_int (hphi4_int.const_mul (η₀ ^ 2)),
      integral_add h12_int (hphi3_int.const_mul (2 * η₀)),
      integral_sub hphi1_int (hphi2_int.const_mul (2 * η₀)),
      integral_const_mul, integral_const_mul, integral_const_mul] at hmono
  have h_eta_phi2 : -(2 * η₀ * ∫ ω, phi2 (x ω t) (ω t) ∂P) ≤
      -(2 * η₀ * (μBar * ∫ ω, phi1 ω ∂P)) := by
    have hmul := mul_le_mul_of_nonneg_left hphi2_int_ge (by positivity : 0 ≤ 2 * η₀)
    linarith
  have h_eta_phi4 : η₀ ^ 2 * ∫ ω, phi4 ω ∂P ≤ η₀ ^ 2 * ((N : ℝ) * U ^ 2) :=
    mul_le_mul_of_nonneg_left hphi4_int_le (sq_nonneg η₀)
  dsimp only [phi1, phi3] at hmono h_eta_phi2
  linarith

end StochasticContraction

end Papers.arxiv_2511_14048
