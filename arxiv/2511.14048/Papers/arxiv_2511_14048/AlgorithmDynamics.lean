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

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2511_14048.StrongMonotonicity

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Stochastic Projected Pseudo-Gradient Algorithm and Product Trajectory Space

This module formalizes Algorithm 1 and the canonical infinite-horizon product probability space in
Section 3.2 of Zifan Wang, Georgios Pantazis, Sergio Grammatico, Michael M. Zavlanos, and Karl H.
Johansson, *Wasserstein Distributionally Robust Nash Equilibrium Seeking with Heterogeneous Data: A
Lagrangian Approach* (`arXiv:2511.14048v2`), in Lean with standard axioms (followed by
`Papers.arxiv_2511_14048.StochasticConvergence`):

1. **Inexact inner-maximization oracle and suboptimality bridge**: measurable
   $\varepsilon_i$-inexact inner-maximization maps (`IsApproxInnerMaximizer`), exact realization
   by `innerMaxMap` under joint continuity (`continuous_innerMaxMap`,
   `isApproxInnerMaximizer_innerMaxMap`), and the $2\lambda_i$-strong concavity bridge from
   $\lambda_i \varepsilon_i^2$-objective suboptimality to $\varepsilon_i$-distance accuracy
   (`norm_sub_innerMaxMap_le_of_subopt`).
2. **Projected stochastic pseudo-gradient dynamics**: one-step projected update `algoStep` onto
   `jointStrategySet X`, recursive trajectory `algoIterates` on `SamplePath N m`, and feasibility
   invariance (`algoStep_mem_jointStrategySet`, `algoIterates_mem_jointStrategySet`).
3. **Canonical infinite-horizon product probability space**: one-step empirical product measure
   `stepSampleMeasure` with coordinate-marginal evaluation
   (`integral_comp_eval_stepSampleMeasure`, `integral_comp_eval_stepSampleMeasure_measurable`),
   infinite product trajectory measure `trajectoryMeasure` via `Measure.infinitePi`, measurability
   and pre-`t` factorization of `algoIterates`, and independence of `algoIterates ... t` from the
   time-`t` sample (`indepFun_algoIterates_eval`).

## Main declarations

- `Papers.arxiv_2511_14048.IsApproxInnerMaximizer`,
  `Papers.arxiv_2511_14048.continuous_innerMaxMap`,
  `Papers.arxiv_2511_14048.isApproxInnerMaximizer_innerMaxMap`,
  `Papers.arxiv_2511_14048.norm_sub_innerMaxMap_le_of_subopt`.
- `Papers.arxiv_2511_14048.algoStep`, `Papers.arxiv_2511_14048.algoIterates`,
  `Papers.arxiv_2511_14048.algoStep_mem_jointStrategySet`,
  `Papers.arxiv_2511_14048.algoIterates_mem_jointStrategySet`.
- `Papers.arxiv_2511_14048.SamplePath`, `Papers.arxiv_2511_14048.stepSampleMeasure`,
  `Papers.arxiv_2511_14048.trajectoryMeasure`,
  `Papers.arxiv_2511_14048.measurable_algoIterates`,
  `Papers.arxiv_2511_14048.indepFun_algoIterates_eval`.

## Source correspondence

Source file: `ifacconf.tex` (Section 3.2, lines 363–388):

- Algorithm 1 (lines 367–381): `IsApproxInnerMaximizer`, `algoStep`, `algoIterates`,
  `SamplePath`, `stepSampleMeasure`, `trajectoryMeasure`, `indepFun_algoIterates_eval`.
  See `README.md#formalization-notes` for discussion of the sampling distribution and inner
  domain conventions.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2511_14048

/-! ### 1. Inexact Inner-Maximization Oracle and Suboptimality Bridge -/

section InexactOracle

/-- An inexact inner-maximization oracle `approxMax` for accuracy vector `ε : Fin N → ℝ` is a
jointly measurable family of maps `(x, z) ↦ approxMax i x z` returning points in `Ξ i` within
Euclidean distance `ε i` of the exact maximizer `innerMaxMap f Ξ lam i x z` for every feasible
strategy profile `x ∈ jointStrategySet X` and sample `z`. -/
def IsApproxInnerMaximizer {N n m : ℕ} (X : Fin N → Set (DecisionVec n))
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (Ξ : Fin N → Set (UncertaintyVec m)) (lam ε : Fin N → ℝ)
    (approxMax : Fin N → JointDecision N n → UncertaintyVec m → UncertaintyVec m) : Prop :=
  ∀ i : Fin N,
    Measurable (Function.uncurry (approxMax i)) ∧
    (∀ x ∈ jointStrategySet X, ∀ z : UncertaintyVec m, approxMax i x z ∈ Ξ i) ∧
    (∀ x ∈ jointStrategySet X, ∀ z : UncertaintyVec m,
      ‖approxMax i x z - innerMaxMap f Ξ lam i x z‖ ≤ ε i)

/-- Definitional unfolding of `IsApproxInnerMaximizer`. -/
theorem isApproxInnerMaximizer_def {N n m : ℕ} (X : Fin N → Set (DecisionVec n))
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (Ξ : Fin N → Set (UncertaintyVec m)) (lam ε : Fin N → ℝ)
    (approxMax : Fin N → JointDecision N n → UncertaintyVec m → UncertaintyVec m) :
    IsApproxInnerMaximizer X f Ξ lam ε approxMax =
      (∀ i : Fin N,
        Measurable (Function.uncurry (approxMax i)) ∧
        (∀ x ∈ jointStrategySet X, ∀ z : UncertaintyVec m, approxMax i x z ∈ Ξ i) ∧
        (∀ x ∈ jointStrategySet X, ∀ z : UncertaintyVec m,
          ‖approxMax i x z - innerMaxMap f Ξ lam i x z‖ ≤ ε i)) :=
  rfl

@[simp, grind =]
theorem isApproxInnerMaximizer_iff {N n m : ℕ} {X : Fin N → Set (DecisionVec n)}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)} {lam ε : Fin N → ℝ}
    {approxMax : Fin N → JointDecision N n → UncertaintyVec m → UncertaintyVec m} :
    IsApproxInnerMaximizer X f Ξ lam ε approxMax ↔
      ∀ i : Fin N,
        Measurable (Function.uncurry (approxMax i)) ∧
        (∀ x ∈ jointStrategySet X, ∀ z : UncertaintyVec m, approxMax i x z ∈ Ξ i) ∧
        (∀ x ∈ jointStrategySet X, ∀ z : UncertaintyVec m,
          ‖approxMax i x z - innerMaxMap f Ξ lam i x z‖ ≤ ε i) :=
  Iff.rfl

private lemma hasFDerivAt_lagrangianInnerObj_snd_helper {N n m : ℕ}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {lam : Fin N → ℝ} {i : Fin N} {x : JointDecision N n} {ξ z : UncertaintyVec m}
    (hf : DifferentiableAt ℝ (f i x) ξ) :
    HasFDerivAt
      (fun ζ ↦ lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i x ζ z)
      (innerSL ℝ (gradient (f i x) ξ - (2 * lam i) • (ξ - z))) ξ := by
  have hsub : HasFDerivAt (fun ζ ↦ ζ - z) (ContinuousLinearMap.id ℝ (UncertaintyVec m)) ξ :=
    (hasFDerivAt_id ξ).sub_const z
  have hpen0 := hsub.norm_sq.neg.const_mul (lam i)
  have hfun_pen : (fun ζ : UncertaintyVec m ↦ lam i * (-‖ζ - z‖ ^ 2)) =
      fun ζ ↦ -(lam i * ‖ζ - z‖ ^ 2) := funext fun ζ ↦ by ring
  have hlin_pen : lam i • -(2 • (innerSL ℝ (ξ - z) ∘L ContinuousLinearMap.id ℝ _)) =
      innerSL ℝ (-((2 * lam i) • (ξ - z))) := by
    ext v
    simp only [smul_apply, FunLike.coe_neg, Pi.neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, real_inner_comm v]
    rw [inner_neg_right, real_inner_smul_right]
    ring
  have hpen : HasFDerivAt (fun ζ ↦ -(lam i * ‖ζ - z‖ ^ 2))
      (innerSL ℝ (-((2 * lam i) • (ξ - z)))) ξ :=
    hfun_pen ▸ hlin_pen ▸ hpen0
  have hf1 : HasFDerivAt (f i x) (innerSL ℝ (gradient (f i x) ξ)) ξ :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp hf.hasGradientAt
  have hadd := hf1.add hpen
  have hfun : (fun ζ ↦ f i x ζ + -(lam i * ‖ζ - z‖ ^ 2)) =
      fun ζ ↦ lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i x ζ z :=
    funext fun ζ ↦ by rw [lagrangianInnerObj_apply]; ring
  have hlin : innerSL ℝ (gradient (f i x) ξ) + innerSL ℝ (-((2 * lam i) • (ξ - z))) =
      innerSL ℝ (gradient (f i x) ξ - (2 * lam i) • (ξ - z)) := by
    ext v
    simp only [add_apply, innerSL_apply_apply, inner_sub_left, inner_neg_left]
    ring
  exact hfun ▸ hlin ▸ hadd

private lemma norm_innerMaxMap_sub_right_le {N n m : ℕ}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)} {lam : Fin N → ℝ} {i : Fin N}
    {x : JointDecision N n} {z₁ z₂ : UncertaintyVec m}
    (hΞ_ne : (Ξ i).Nonempty) (hΞ_closed : IsClosed (Ξ i)) (hΞ_conv : Convex ℝ (Ξ i))
    (hlam : 0 < lam i) (hconc : ConcaveOn ℝ (Ξ i) (f i x)) (hdiff : Differentiable ℝ (f i x)) :
    ‖innerMaxMap f Ξ lam i x z₁ - innerMaxMap f Ξ lam i x z₂‖ ≤ ‖z₁ - z₂‖ := by
  set u₁ := innerMaxMap f Ξ lam i x z₁
  set u₂ := innerMaxMap f Ξ lam i x z₂
  have hu₁ : u₁ ∈ Ξ i :=
    innerMaxMap_mem hΞ_ne hΞ_closed hΞ_conv hdiff.continuous.continuousOn hconc hlam
  have hu₂ : u₂ ∈ Ξ i :=
    innerMaxMap_mem hΞ_ne hΞ_closed hΞ_conv hdiff.continuous.continuousOn hconc hlam
  have hmax₁ := isMaxOn_innerMaxMap (Ξ := Ξ) (lam := lam) (x := x) (ξHat := z₁)
    hΞ_ne hΞ_closed hΞ_conv hdiff.continuous.continuousOn hconc hlam
  have hmax₂ := isMaxOn_innerMaxMap (Ξ := Ξ) (lam := lam) (x := x) (ξHat := z₂)
    hΞ_ne hΞ_closed hΞ_conv hdiff.continuous.continuousOn hconc hlam
  have hdx1 := hasFDerivAt_lagrangianInnerObj_snd_helper (f := f) (lam := lam) (i := i)
    (x := x) (ξ := u₁) (z := z₁) (hdiff u₁)
  have hdx2 := hasFDerivAt_lagrangianInnerObj_snd_helper (f := f) (lam := lam) (i := i)
    (x := x) (ξ := u₂) (z := z₁) (hdiff u₂)
  have hdy2 := hasFDerivAt_lagrangianInnerObj_snd_helper (f := f) (lam := lam) (i := i)
    (x := x) (ξ := u₂) (z := z₂) (hdiff u₂)
  have hstab := Optimization.norm_sub_le_of_isMaxOn_strongConcaveOn (by linarith : 0 < 2 * lam i)
    (strongConcaveOn_lagrangianInnerObj hΞ_conv hconc hlam.le)
    hu₁ hu₂ hmax₁ hmax₂ hdx1 hdx2 hdy2
  have hdiff_grad :
      (gradient (f i x) u₂ - (2 * lam i) • (u₂ - z₁)) -
      (gradient (f i x) u₂ - (2 * lam i) • (u₂ - z₂)) = (2 * lam i) • (z₁ - z₂) := by
    module
  rw [hdiff_grad, norm_smul, Real.norm_of_nonneg (by positivity)] at hstab
  have hcancel : (2 * lam i * ‖z₁ - z₂‖) / (2 * lam i) = ‖z₁ - z₂‖ := by
    field_simp [(by positivity : 2 * lam i ≠ 0)]
  exact hstab.trans_eq hcancel

/-- Joint continuity of `(x, z) ↦ innerMaxMap f Ξ lam i x z` when `Ξ i` is nonempty, closed, and
convex, `0 < lam i`, `f i x` is concave on `Ξ i` and differentiable, and `x ↦ gradient (f i x) ξ`
is continuous at each fixed `ξ`. -/
theorem continuous_innerMaxMap {N n m : ℕ}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)} {lam : Fin N → ℝ} {i : Fin N}
    (hΞ_ne : (Ξ i).Nonempty) (hΞ_closed : IsClosed (Ξ i)) (hΞ_conv : Convex ℝ (Ξ i))
    (hlam : 0 < lam i)
    (hf_conc : ∀ x, ConcaveOn ℝ (Ξ i) (f i x))
    (hf_diff : ∀ x, Differentiable ℝ (f i x))
    (hgrad_cont : ∀ ξ, Continuous (fun x ↦ gradient (f i x) ξ)) :
    Continuous (fun p : JointDecision N n × UncertaintyVec m ↦
      innerMaxMap f Ξ lam i p.1 p.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨x₀, z₀⟩ ε hε
  have hcx : ContinuousAt (fun x ↦ innerMaxMap f Ξ lam i x z₀) x₀ :=
    continuousAt_innerMaxMap hΞ_ne hΞ_closed hΞ_conv hlam
      (Eventually.of_forall hf_conc) (Eventually.of_forall hf_diff)
      (hgrad_cont _).continuousAt
  obtain ⟨δ₁, hδ₁, hx_ball⟩ := Metric.continuousAt_iff.mp hcx (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), ?_⟩
  rintro ⟨x, z⟩ hdist
  have hx_dist : dist x x₀ < δ₁ :=
    (le_max_left (dist x x₀) (dist z z₀)).trans_lt (hdist.trans_le (min_le_left _ _))
  have hz_dist : dist z z₀ < ε / 2 :=
    (le_max_right (dist x x₀) (dist z z₀)).trans_lt (hdist.trans_le (min_le_right _ _))
  have h1 : dist (innerMaxMap f Ξ lam i x z) (innerMaxMap f Ξ lam i x z₀) ≤ dist z z₀ := by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_innerMaxMap_sub_right_le hΞ_ne hΞ_closed hΞ_conv hlam (hf_conc x) (hf_diff x)
  have h2 : dist (innerMaxMap f Ξ lam i x z₀) (innerMaxMap f Ξ lam i x₀ z₀) < ε / 2 :=
    hx_ball hx_dist
  exact (dist_triangle _ _ _).trans_lt (by linarith)

/-- Exact oracle instantiation: under joint continuity hypotheses, `innerMaxMap f Ξ lam` itself
is a valid `IsApproxInnerMaximizer` for any nonnegative accuracy vector `0 ≤ ε`. -/
theorem isApproxInnerMaximizer_innerMaxMap {N n m : ℕ}
    {X : Fin N → Set (DecisionVec n)}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)} {lam ε : Fin N → ℝ}
    (hΞ_ne : ∀ i, (Ξ i).Nonempty) (hΞ_closed : ∀ i, IsClosed (Ξ i))
    (hΞ_conv : ∀ i, Convex ℝ (Ξ i)) (hlam : ∀ i, 0 < lam i) (hε : ∀ i, 0 ≤ ε i)
    (hf_conc : ∀ i x, ConcaveOn ℝ (Ξ i) (f i x))
    (hf_diff : ∀ i x, Differentiable ℝ (f i x))
    (hgrad_cont : ∀ i ξ, Continuous (fun x ↦ gradient (f i x) ξ)) :
    IsApproxInnerMaximizer X f Ξ lam ε (innerMaxMap f Ξ lam) := by
  intro i
  refine ⟨?_, ?_, ?_⟩
  · have hcont : Continuous (fun p : JointDecision N n × UncertaintyVec m ↦
        innerMaxMap f Ξ lam i p.1 p.2) :=
      continuous_innerMaxMap (hΞ_ne i) (hΞ_closed i) (hΞ_conv i) (hlam i)
        (hf_conc i) (hf_diff i) (hgrad_cont i)
    exact hcont.measurable
  · intro x _ z
    exact innerMaxMap_mem (hΞ_ne i) (hΞ_closed i) (hΞ_conv i)
      (hf_diff i x).continuous.continuousOn (hf_conc i x) (hlam i)
  · intro x _ z
    rw [sub_self, norm_zero]
    exact hε i

/-- Function-value suboptimality to iterate-distance bridge: if `zBar ∈ Ξ i` achieves within
`lam i * (ε i) ^ 2` of the exact maximum value of the inner penalized objective at `(x, z)`, then
by $2\lambda_i$-strong concavity `‖zBar - innerMaxMap f Ξ lam i x z‖ ≤ ε i`. -/
theorem norm_sub_innerMaxMap_le_of_subopt {N n m : ℕ}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)} {lam ε : Fin N → ℝ} {i : Fin N}
    {x : JointDecision N n} {z zBar : UncertaintyVec m}
    (hΞ_ne : (Ξ i).Nonempty) (hΞ_closed : IsClosed (Ξ i)) (hΞ_conv : Convex ℝ (Ξ i))
    (hlam : 0 < lam i) (hε : 0 ≤ ε i)
    (hf_conc : ConcaveOn ℝ (Ξ i) (f i x)) (hf_diff : Differentiable ℝ (f i x))
    (hzBar : zBar ∈ Ξ i)
    (hsubopt : lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i x
        (innerMaxMap f Ξ lam i x z) z - lam i * (ε i) ^ 2 ≤
      lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i x zBar z) :
    ‖zBar - innerMaxMap f Ξ lam i x z‖ ≤ ε i := by
  set u := innerMaxMap f Ξ lam i x z
  have hu : u ∈ Ξ i :=
    innerMaxMap_mem hΞ_ne hΞ_closed hΞ_conv hf_diff.continuous.continuousOn hf_conc hlam
  have hmax := isMaxOn_innerMaxMap (Ξ := Ξ) (lam := lam) (x := x) (ξHat := z)
    hΞ_ne hΞ_closed hΞ_conv hf_diff.continuous.continuousOn hf_conc hlam
  have hsc := strongConcaveOn_lagrangianInnerObj (Ξ := Ξ) (lam := lam) (i := i)
    (x := x) (ξHat := z) hΞ_conv hf_conc hlam.le
  have hgrow := Optimization.half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn
    hsc hmax hu hzBar
  have hhalf : (2 * lam i) / 2 = lam i := by ring
  rw [hhalf] at hgrow
  have hmul : lam i * ‖zBar - u‖ ^ 2 ≤ lam i * (ε i) ^ 2 := by linarith
  have hsq : ‖zBar - u‖ ^ 2 ≤ (ε i) ^ 2 := le_of_mul_le_mul_left hmul hlam
  exact (abs_le_of_sq_le_sq' hsq hε).2

end InexactOracle

/-! ### 2. Projected Stochastic Pseudo-Gradient Dynamics -/

section AlgorithmDynamics

/-- One projected stochastic pseudo-gradient step updating each player `i`'s decision from `x`
using sample vector `z : Fin N → UncertaintyVec m` and inexact inner maximizer `approxMax`:
$$x_{i, t+1} = \mathrm{proj}_{X_i}\!\bigl(x_{i,t} - \eta_i \nabla_{x_i}
f_i(x_t, \mathrm{approxMax}_i(x_t, z_i))\bigr).$$ -/
def algoStep {N n m : ℕ} (X : Fin N → Set (DecisionVec n)) (hX : IsStandingStrategySet X)
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ) (η : Fin N → ℝ)
    (approxMax : Fin N → JointDecision N n → UncertaintyVec m → UncertaintyVec m)
    (x : JointDecision N n) (z : Fin N → UncertaintyVec m) : JointDecision N n :=
  WithLp.toLp 2 fun i : Fin N ↦
    GameTheory.hilbertProjection (X i) (hX i).2.2 (hX i).1.isComplete (hX i).2.1
      (x i - η i • gradient (fun y : DecisionVec n ↦
        f i (updateDecision x i y) (approxMax i x (z i))) (x i))

/-- Definitional unfolding of `algoStep`. -/
theorem algoStep_def {N n m : ℕ} (X : Fin N → Set (DecisionVec n))
    (hX : IsStandingStrategySet X)
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ) (η : Fin N → ℝ)
    (approxMax : Fin N → JointDecision N n → UncertaintyVec m → UncertaintyVec m)
    (x : JointDecision N n) (z : Fin N → UncertaintyVec m) :
    algoStep X hX f η approxMax x z =
      WithLp.toLp 2 fun i : Fin N ↦
        GameTheory.hilbertProjection (X i) (hX i).2.2 (hX i).1.isComplete (hX i).2.1
          (x i - η i • gradient (fun y : DecisionVec n ↦
            f i (updateDecision x i y) (approxMax i x (z i))) (x i)) :=
  rfl

@[simp, grind =]
theorem algoStep_apply {N n m : ℕ} (X : Fin N → Set (DecisionVec n))
    (hX : IsStandingStrategySet X)
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ) (η : Fin N → ℝ)
    (approxMax : Fin N → JointDecision N n → UncertaintyVec m → UncertaintyVec m)
    (x : JointDecision N n) (z : Fin N → UncertaintyVec m) (i : Fin N) :
    algoStep X hX f η approxMax x z i =
      GameTheory.hilbertProjection (X i) (hX i).2.2 (hX i).1.isComplete (hX i).2.1
        (x i - η i • gradient (fun y : DecisionVec n ↦
          f i (updateDecision x i y) (approxMax i x (z i))) (x i)) :=
  rfl

/-- Every iterate produced by `algoStep` lies in `jointStrategySet X`. -/
theorem algoStep_mem_jointStrategySet {N n m : ℕ} {X : Fin N → Set (DecisionVec n)}
    (hX : IsStandingStrategySet X)
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ) (η : Fin N → ℝ)
    (approxMax : Fin N → JointDecision N n → UncertaintyVec m → UncertaintyVec m)
    (x : JointDecision N n) (z : Fin N → UncertaintyVec m) :
    algoStep X hX f η approxMax x z ∈ jointStrategySet X := by
  rw [mem_jointStrategySet_iff]
  intro i
  rw [algoStep_apply]
  exact GameTheory.hilbertProjection_mem (X i) (hX i).2.2 (hX i).1.isComplete (hX i).2.1 _

/-- Sample trajectory space $\Omega = \mathbb{N} \to \prod_{i=1}^N \mathbb{R}^m$ containing the
infinite sequence of per-step uncertainty sample vectors. -/
abbrev SamplePath (N m : ℕ) : Type := ℕ → (Fin N → UncertaintyVec m)

/-- Recursive trajectory `(algoIterates ... x₀ ω t)` generated by applying `algoStep` along sample
path `ω : SamplePath N m` starting from initial profile `x₀`. -/
def algoIterates {N n m : ℕ} (X : Fin N → Set (DecisionVec n)) (hX : IsStandingStrategySet X)
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ) (η : Fin N → ℝ)
    (approxMax : Fin N → JointDecision N n → UncertaintyVec m → UncertaintyVec m)
    (x₀ : JointDecision N n) (ω : SamplePath N m) : ℕ → JointDecision N n
  | 0 => x₀
  | t + 1 => algoStep X hX f η approxMax (algoIterates X hX f η approxMax x₀ ω t) (ω t)

/-- Definitional unfolding of `algoIterates` at time `0`. -/
@[simp]
theorem algoIterates_zero {N n m : ℕ} (X : Fin N → Set (DecisionVec n))
    (hX : IsStandingStrategySet X)
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ) (η : Fin N → ℝ)
    (approxMax : Fin N → JointDecision N n → UncertaintyVec m → UncertaintyVec m)
    (x₀ : JointDecision N n) (ω : SamplePath N m) :
    algoIterates X hX f η approxMax x₀ ω 0 = x₀ :=
  rfl

/-- Definitional unfolding of `algoIterates` at step `t + 1`. -/
@[simp]
theorem algoIterates_succ {N n m : ℕ} (X : Fin N → Set (DecisionVec n))
    (hX : IsStandingStrategySet X)
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ) (η : Fin N → ℝ)
    (approxMax : Fin N → JointDecision N n → UncertaintyVec m → UncertaintyVec m)
    (x₀ : JointDecision N n) (ω : SamplePath N m) (t : ℕ) :
    algoIterates X hX f η approxMax x₀ ω (t + 1) =
      algoStep X hX f η approxMax (algoIterates X hX f η approxMax x₀ ω t) (ω t) :=
  rfl

/-- Starting from `x₀ ∈ jointStrategySet X`, every iterate `algoIterates ... x₀ ω t` remains in
`jointStrategySet X`. -/
theorem algoIterates_mem_jointStrategySet {N n m : ℕ} {X : Fin N → Set (DecisionVec n)}
    (hX : IsStandingStrategySet X)
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ) (η : Fin N → ℝ)
    (approxMax : Fin N → JointDecision N n → UncertaintyVec m → UncertaintyVec m)
    {x₀ : JointDecision N n} (hx₀ : x₀ ∈ jointStrategySet X) (ω : SamplePath N m) (t : ℕ) :
    algoIterates X hX f η approxMax x₀ ω t ∈ jointStrategySet X := by
  induction t with
  | zero => exact hx₀
  | succ t _ => exact algoStep_mem_jointStrategySet hX f η approxMax _ (ω t)

end AlgorithmDynamics

/-! ### 3. Canonical Infinite-Horizon Product Probability Space -/

section ProbabilitySpace

/-- Product empirical measure $\bigotimes_{i=1}^N \hat{\mathbb{P}}_{K_i}$ for one step's vector of
player uncertainty samples `(z_i)_{i=1}^N`. -/
def stepSampleMeasure {N m : ℕ} {K : Fin N → ℕ}
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m) :
    Measure (Fin N → UncertaintyVec m) :=
  Measure.pi (fun i ↦ empiricalDist ξSample i)

/-- Definitional unfolding of `stepSampleMeasure`. -/
theorem stepSampleMeasure_def {N m : ℕ} {K : Fin N → ℕ}
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m) :
    stepSampleMeasure ξSample = Measure.pi (fun i ↦ empiricalDist ξSample i) :=
  rfl

/-- When every player has at least one empirical sample (`∀ i, 0 < K i`), `stepSampleMeasure` is a
probability measure. -/
theorem isProbabilityMeasure_stepSampleMeasure {N m : ℕ} {K : Fin N → ℕ}
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m) (hK : ∀ i, 0 < K i) :
    IsProbabilityMeasure (stepSampleMeasure ξSample) := by
  have : ∀ i, IsProbabilityMeasure (empiricalDist ξSample i) := fun i ↦
    isProbabilityMeasure_empiricalDist ξSample (hK i)
  rw [stepSampleMeasure_def]
  infer_instance

/-- Marginal expectation under `stepSampleMeasure`: integrating a continuous coordinate function
`z ↦ g (z i)` recovers the uniform average `(K i : ℝ)⁻¹ • ∑ k, g (ξSample i k)` over player `i`'s
empirical samples. -/
theorem integral_comp_eval_stepSampleMeasure {N m : ℕ} {K : Fin N → ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m) (hK : ∀ i, 0 < K i)
    (i : Fin N) (g : UncertaintyVec m → E) (hg : Continuous g) :
    ∫ z, g (z i) ∂stepSampleMeasure ξSample =
      (K i : ℝ)⁻¹ • ∑ k : Fin (K i), g (ξSample i k) := by
  have : ∀ j, IsProbabilityMeasure (empiricalDist ξSample j) := fun j ↦
    isProbabilityMeasure_empiricalDist ξSample (hK j)
  rw [stepSampleMeasure_def]
  rw [MeasureTheory.integral_comp_eval (μ := fun j ↦ empiricalDist ξSample j) (i := i)
    hg.aestronglyMeasurable, integral_empiricalDist]

/-- Same marginal expectation lemma for arbitrary Borel-measurable functions `g` when `E` carries
a matching Borel measurable space. -/
theorem integral_comp_eval_stepSampleMeasure_measurable {N m : ℕ} {K : Fin N → ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m) (hK : ∀ i, 0 < K i)
    (i : Fin N) (g : UncertaintyVec m → E) (hg : Measurable g) :
    ∫ z, g (z i) ∂stepSampleMeasure ξSample =
      (K i : ℝ)⁻¹ • ∑ k : Fin (K i), g (ξSample i k) := by
  have : ∀ j, IsProbabilityMeasure (empiricalDist ξSample j) := fun j ↦
    isProbabilityMeasure_empiricalDist ξSample (hK j)
  rw [stepSampleMeasure_def]
  rw [MeasureTheory.integral_comp_eval (μ := fun j ↦ empiricalDist ξSample j) (i := i)
    hg.aestronglyMeasurable, integral_empiricalDist]

/-- Canonical infinite-horizon product probability measure $\bigotimes_{t=0}^{\infty}
\bigotimes_{i=1}^N \hat{\mathbb{P}}_{K_i}$ on `SamplePath N m` via `Measure.infinitePi`. -/
def trajectoryMeasure {N m : ℕ} {K : Fin N → ℕ}
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m) :
    Measure (SamplePath N m) :=
  Measure.infinitePi (fun _ : ℕ ↦ stepSampleMeasure ξSample)

/-- Definitional unfolding of `trajectoryMeasure`. -/
theorem trajectoryMeasure_def {N m : ℕ} {K : Fin N → ℕ}
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m) :
    trajectoryMeasure ξSample = Measure.infinitePi (fun _ : ℕ ↦ stepSampleMeasure ξSample) :=
  rfl

/-- When `∀ i, 0 < K i`, `trajectoryMeasure ξSample` is a probability measure on `SamplePath N m`.
-/
theorem isProbabilityMeasure_trajectoryMeasure {N m : ℕ} {K : Fin N → ℕ}
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m) (hK : ∀ i, 0 < K i) :
    IsProbabilityMeasure (trajectoryMeasure ξSample) := by
  have : IsProbabilityMeasure (stepSampleMeasure ξSample) :=
    isProbabilityMeasure_stepSampleMeasure ξSample hK
  rw [trajectoryMeasure_def]
  infer_instance

/-- Law of the `t`-th coordinate evaluation `ω ↦ ω t` under `trajectoryMeasure ξSample`: it pushes
forward to `stepSampleMeasure ξSample`. -/
theorem map_eval_trajectoryMeasure {N m : ℕ} {K : Fin N → ℕ}
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m) (hK : ∀ i, 0 < K i) (t : ℕ) :
    (trajectoryMeasure ξSample).map (fun ω : SamplePath N m ↦ ω t) =
      stepSampleMeasure ξSample := by
  have : IsProbabilityMeasure (stepSampleMeasure ξSample) :=
    isProbabilityMeasure_stepSampleMeasure ξSample hK
  rw [trajectoryMeasure_def, Measure.infinitePi_map_eval]

private lemma measurable_algoStep {N n m : ℕ} {X : Fin N → Set (DecisionVec n)}
    (hX : IsStandingStrategySet X)
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ} {η : Fin N → ℝ}
    {approxMax : Fin N → JointDecision N n → UncertaintyVec m → UncertaintyVec m}
    (happrox_meas : ∀ i, Measurable (Function.uncurry (approxMax i)))
    (hgrad_meas : ∀ i, Measurable (fun p : JointDecision N n × UncertaintyVec m ↦
      gradient (fun y : DecisionVec n ↦ f i (updateDecision p.1 i y) p.2) (p.1 i))) :
    Measurable (fun p : JointDecision N n × (Fin N → UncertaintyVec m) ↦
      algoStep X hX f η approxMax p.1 p.2) := by
  rw [show (fun p : JointDecision N n × (Fin N → UncertaintyVec m) ↦
      algoStep X hX f η approxMax p.1 p.2) =
      fun p ↦ WithLp.toLp 2 (fun i : Fin N ↦
        GameTheory.hilbertProjection (X i) (hX i).2.2 (hX i).1.isComplete (hX i).2.1
          (p.1 i - η i • gradient (fun y : DecisionVec n ↦
            f i (updateDecision p.1 i y) (approxMax i p.1 (p.2 i))) (p.1 i))) from rfl]
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  have hproj_cont : Continuous (GameTheory.hilbertProjection (X i) (hX i).2.2
      (hX i).1.isComplete (hX i).2.1) :=
    GameTheory.continuous_hilbertProjection (X i) (hX i).2.2 (hX i).1.isComplete (hX i).2.1
  have hcomp_grad : Measurable (fun p : JointDecision N n × (Fin N → UncertaintyVec m) ↦
      gradient (fun y : DecisionVec n ↦
        f i (updateDecision p.1 i y) (approxMax i p.1 (p.2 i))) (p.1 i)) := by
    have hpair : Measurable (fun p : JointDecision N n × (Fin N → UncertaintyVec m) ↦
        (p.1, approxMax i p.1 (p.2 i))) := by
      refine measurable_fst.prodMk ?_
      have harg : Measurable (fun p : JointDecision N n × (Fin N → UncertaintyVec m) ↦
          (p.1, p.2 i)) :=
        measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
      exact (happrox_meas i).comp harg
    exact (hgrad_meas i).comp hpair
  have hxi : Measurable (fun p : JointDecision N n × (Fin N → UncertaintyVec m) ↦ p.1 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ DecisionVec n) i).measurable.comp measurable_fst
  exact hproj_cont.measurable.comp (hxi.sub (hcomp_grad.const_smul (η i)))

/-- Explicit factorization of `algoIterates ... t` through the finite prefix `s ↦ ω s.val`
(`s : Fin t`), witnessing pre-`t` adaptedness. -/
private def algoIteratesPrefix {N n m : ℕ} (X : Fin N → Set (DecisionVec n))
    (hX : IsStandingStrategySet X)
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ) (η : Fin N → ℝ)
    (approxMax : Fin N → JointDecision N n → UncertaintyVec m → UncertaintyVec m)
    (x₀ : JointDecision N n) : (t : ℕ) → (Fin t → (Fin N → UncertaintyVec m)) → JointDecision N n
  | 0, _ => x₀
  | t + 1, v => algoStep X hX f η approxMax
      (algoIteratesPrefix X hX f η approxMax x₀ t (fun s : Fin t ↦ v s.castSucc))
      (v (Fin.last t))

private lemma algoIterates_eq_prefix {N n m : ℕ} (X : Fin N → Set (DecisionVec n))
    (hX : IsStandingStrategySet X)
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ) (η : Fin N → ℝ)
    (approxMax : Fin N → JointDecision N n → UncertaintyVec m → UncertaintyVec m)
    (x₀ : JointDecision N n) (ω : SamplePath N m) (t : ℕ) :
    algoIterates X hX f η approxMax x₀ ω t =
      algoIteratesPrefix X hX f η approxMax x₀ t (fun s : Fin t ↦ ω s.val) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [algoIterates_succ, algoIteratesPrefix, ih, Fin.val_castSucc, Fin.val_last]

private lemma measurable_algoIteratesPrefix {N n m : ℕ} {X : Fin N → Set (DecisionVec n)}
    (hX : IsStandingStrategySet X)
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ} {η : Fin N → ℝ}
    {approxMax : Fin N → JointDecision N n → UncertaintyVec m → UncertaintyVec m}
    (happrox_meas : ∀ i, Measurable (Function.uncurry (approxMax i)))
    (hgrad_meas : ∀ i, Measurable (fun p : JointDecision N n × UncertaintyVec m ↦
      gradient (fun y : DecisionVec n ↦ f i (updateDecision p.1 i y) p.2) (p.1 i)))
    (x₀ : JointDecision N n) (t : ℕ) :
    Measurable (algoIteratesPrefix X hX f η approxMax x₀ t) := by
  have hstep := measurable_algoStep hX (η := η) happrox_meas hgrad_meas
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
      have hprev : Measurable (fun v : Fin (t + 1) → (Fin N → UncertaintyVec m) ↦
          algoIteratesPrefix X hX f η approxMax x₀ t (fun s : Fin t ↦ v s.castSucc)) := by
        have hproj : Measurable (fun (v : Fin (t + 1) → (Fin N → UncertaintyVec m))
            (s : Fin t) ↦ v s.castSucc) :=
          measurable_pi_iff.mpr fun s ↦ measurable_pi_apply s.castSucc
        exact ih.comp hproj
      have hcur : Measurable (fun v : Fin (t + 1) → (Fin N → UncertaintyVec m) ↦
          v (Fin.last t)) :=
        measurable_pi_apply (Fin.last t)
      have heq : algoIteratesPrefix X hX f η approxMax x₀ (t + 1) =
          (fun p : JointDecision N n × (Fin N → UncertaintyVec m) ↦
            algoStep X hX f η approxMax p.1 p.2) ∘
          fun v : Fin (t + 1) → (Fin N → UncertaintyVec m) ↦
            (algoIteratesPrefix X hX f η approxMax x₀ t (fun s : Fin t ↦ v s.castSucc),
             v (Fin.last t)) := rfl
      rw [heq]
      exact hstep.comp (hprev.prodMk hcur)

/-- Measurability of `ω ↦ algoIterates ... t ω` on `SamplePath N m` when `approxMax` and the
unilateral partial gradient `(x, ξ) ↦ ∇_{x_i} f_i(x, ξ)` are measurable. -/
theorem measurable_algoIterates {N n m : ℕ} {X : Fin N → Set (DecisionVec n)}
    (hX : IsStandingStrategySet X)
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ} {η : Fin N → ℝ}
    {approxMax : Fin N → JointDecision N n → UncertaintyVec m → UncertaintyVec m}
    (happrox_meas : ∀ i, Measurable (Function.uncurry (approxMax i)))
    (hgrad_meas : ∀ i, Measurable (fun p : JointDecision N n × UncertaintyVec m ↦
      gradient (fun y : DecisionVec n ↦ f i (updateDecision p.1 i y) p.2) (p.1 i)))
    (x₀ : JointDecision N n) (t : ℕ) :
    Measurable (fun ω : SamplePath N m ↦ algoIterates X hX f η approxMax x₀ ω t) := by
  have heq : (fun ω : SamplePath N m ↦ algoIterates X hX f η approxMax x₀ ω t) =
      fun ω ↦ algoIteratesPrefix X hX f η approxMax x₀ t (fun s : Fin t ↦ ω s.val) :=
    funext fun ω ↦ algoIterates_eq_prefix X hX f η approxMax x₀ ω t
  rw [heq]
  exact (measurable_algoIteratesPrefix hX happrox_meas hgrad_meas x₀ t).comp
    (measurable_pi_iff.mpr fun s ↦ measurable_pi_apply s.val)

/-- Independence of iterate `x_t(ω) = algoIterates ... t ω` and the time-`t` sample `ω t` under
`trajectoryMeasure ξSample`: `x_t` factors measurably through coordinates `< t` while `ω t` depends
only on coordinate `t`. -/
theorem indepFun_algoIterates_eval {N n m : ℕ} {K : Fin N → ℕ}
    {X : Fin N → Set (DecisionVec n)} (hX : IsStandingStrategySet X)
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ} {η : Fin N → ℝ}
    {approxMax : Fin N → JointDecision N n → UncertaintyVec m → UncertaintyVec m}
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m) (hK : ∀ i, 0 < K i)
    (happrox_meas : ∀ i, Measurable (Function.uncurry (approxMax i)))
    (hgrad_meas : ∀ i, Measurable (fun p : JointDecision N n × UncertaintyVec m ↦
      gradient (fun y : DecisionVec n ↦ f i (updateDecision p.1 i y) p.2) (p.1 i)))
    (x₀ : JointDecision N n) (t : ℕ) :
    (fun ω : SamplePath N m ↦ algoIterates X hX f η approxMax x₀ ω t) ⟂ᵢ[trajectoryMeasure ξSample]
      (fun ω : SamplePath N m ↦ ω t) := by
  have : IsProbabilityMeasure (stepSampleMeasure ξSample) :=
    isProbabilityMeasure_stepSampleMeasure ξSample hK
  have hiind : iIndepFun (fun (s : ℕ) (ω : SamplePath N m) ↦ ω s)
      (trajectoryMeasure ξSample) := by
    rw [trajectoryMeasure_def]
    exact ProbabilityTheory.iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hdisj : Disjoint (Finset.range t) ({t} : Finset ℕ) := by
    simp [Finset.disjoint_singleton_right]
  have hind_set : IndepFun
      (fun ω (s : Finset.range t) ↦ ω s.val)
      (fun ω (s : ({t} : Finset ℕ)) ↦ ω s.val)
      (trajectoryMeasure ξSample) :=
    hiind.indepFun_finset (Finset.range t) {t} hdisj (fun s ↦ measurable_pi_apply s)
  let φ : (Finset.range t → (Fin N → UncertaintyVec m)) → JointDecision N n :=
    fun u ↦ algoIteratesPrefix X hX f η approxMax x₀ t
      (fun s : Fin t ↦ u ⟨s.val, Finset.mem_range.mpr s.isLt⟩)
  let ψ : (({t} : Finset ℕ) → (Fin N → UncertaintyVec m)) → (Fin N → UncertaintyVec m) :=
    fun u ↦ u ⟨t, Finset.mem_singleton_self t⟩
  have hφ : Measurable φ := by
    have hproj : Measurable (fun (u : Finset.range t → (Fin N → UncertaintyVec m)) (s : Fin t) ↦
        u ⟨s.val, Finset.mem_range.mpr s.isLt⟩) :=
      measurable_pi_iff.mpr fun s ↦ measurable_pi_apply
        (⟨s.val, Finset.mem_range.mpr s.isLt⟩ : Finset.range t)
    exact (measurable_algoIteratesPrefix hX happrox_meas hgrad_meas x₀ t).comp hproj
  have hψ : Measurable ψ :=
    measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : ({t} : Finset ℕ))
  have hcomp := hind_set.comp hφ hψ
  have hleft : (φ ∘ fun ω : SamplePath N m ↦ fun s : Finset.range t ↦ ω s.val) =
      fun ω ↦ algoIterates X hX f η approxMax x₀ ω t := by
    funext ω
    simp only [Function.comp_apply, φ]
    exact (algoIterates_eq_prefix X hX f η approxMax x₀ ω t).symm
  have hright : (ψ ∘ fun ω : SamplePath N m ↦ fun s : ({t} : Finset ℕ) ↦ ω s.val) =
      fun ω ↦ ω t := rfl
  rwa [hleft, hright] at hcomp

end ProbabilitySpace

end Papers.arxiv_2511_14048
