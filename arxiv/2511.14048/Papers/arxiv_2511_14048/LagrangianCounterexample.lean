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

public import Papers.arxiv_2511_14048.LagrangianDuality
public import Papers.arxiv_2511_14048.StrongMonotonicity

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Sharpness Counterexample to Unpowered $p > 1$ Reformulation ($p = 2, K_1 = 2$)

This module formalizes the $p = 2$ counterexample to Lemma 2 in
Section 2 of Zifan Wang, Georgios Pantazis, Sergio Grammatico, Michael M. Zavlanos, and Karl H.
Johansson, *Wasserstein Distributionally Robust Nash Equilibrium Seeking with Heterogeneous Data: A
Lagrangian Approach* (`arXiv:2511.14048v2`), in Lean with standard axioms:

- **Smooth strongly convex-concave game instance**: compact strategy set
  `counterexampleX` ($[2, 3]$), compact uncertainty support `counterexampleSupport` ($[0, 2]$),
  two-point empirical sample `counterexampleSample` ($\{0, 2\}$), and globally differentiable
  $1$-strongly convex-in-$x$, $1$-strongly concave-in-$\xi$ cost `counterexampleCost` satisfying
  all standing convexity, concavity, differentiability, Lipschitz gradient (Assumptions 7 & 10),
  and nominal strong monotonicity (Assumption 11) assumptions
  (`counterexample_standing_assumptions`).
- **Exact $p = 2$ supremum and strict gap**: closed-form attainment of the $p = 2$ Wasserstein
  penalized supremum (`sSup_penalizedWassersteinObj_two_counterexample_eq`) and proof that it lies
  strictly below `lagrangianAgentCost` (`sSup_penalizedWassersteinObj_two_lt_lagrangianAgentCost`).
- **Strict separation of unique equilibria**: `xStarLag` is the unique `IsLagrangianDRNE`,
  `xStarW2` is the unique `IsPenalizedWassersteinNE` at $p = 2$, and `xStarW2 ≠ xStarLag`
  (`penalizedWassersteinNE_two_ne_lagrangianDRNE`).

## Main declarations

- `Papers.arxiv_2511_14048.counterexampleX`, `Papers.arxiv_2511_14048.counterexampleSupport`,
  `Papers.arxiv_2511_14048.counterexampleSample`, `Papers.arxiv_2511_14048.counterexampleCost`,
  `Papers.arxiv_2511_14048.counterexample_standing_assumptions`.
- `Papers.arxiv_2511_14048.xStarLag`, `Papers.arxiv_2511_14048.xStarW2`,
  `Papers.arxiv_2511_14048.sSup_penalizedWassersteinObj_two_counterexample_eq`,
  `Papers.arxiv_2511_14048.sSup_penalizedWassersteinObj_two_lt_lagrangianAgentCost`,
  `Papers.arxiv_2511_14048.isLagrangianDRNE_counterexample_iff`,
  `Papers.arxiv_2511_14048.isPenalizedWassersteinNE_two_counterexample_iff`,
  `Papers.arxiv_2511_14048.penalizedWassersteinNE_two_ne_lagrangianDRNE`.

## Source correspondence

Source file: `ifacconf.tex` (`\label{sec:1_problem}`, lines
196–208).
See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2511_14048

section CounterexampleP2

private abbrev vec1 (t : ℝ) : UncertaintyVec 1 :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

private lemma norm_vec1_sub (a b : ℝ) : ‖vec1 a - vec1 b‖ = |a - b| := by
  have hsq : ‖vec1 a - vec1 b‖ ^ 2 = |a - b| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

private lemma norm_sub_eq_abs_apply (u v : UncertaintyVec 1) : ‖u - v‖ = |u 0 - v 0| := by
  have hu : u = vec1 (u 0) := by ext j; obtain rfl := Subsingleton.elim j 0; rfl
  have hv : v = vec1 (v 0) := by ext j; obtain rfl := Subsingleton.elim j 0; rfl
  conv_lhs => rw [hu, hv]
  exact norm_vec1_sub (u 0) (v 0)

/-- Closed convex strategy set $X_0 = [2, 3] \subseteq \mathbb{R}^1$ for the $p = 2$
counterexample. -/
def counterexampleX : Fin 1 → Set (DecisionVec 1) := fun _ ↦ {u | u 0 ∈ Set.Icc (2 : ℝ) 3}

/-- Definitional unfolding of `counterexampleX`. -/
theorem counterexampleX_def :
    counterexampleX = fun _ : Fin 1 ↦ {u : DecisionVec 1 | u 0 ∈ Set.Icc (2 : ℝ) 3} := rfl

@[simp, grind =]
theorem mem_counterexampleX_iff {i : Fin 1} {u : DecisionVec 1} :
    u ∈ counterexampleX i ↔ 2 ≤ u 0 ∧ u 0 ≤ 3 := Iff.rfl

/-- Closed convex compact uncertainty support $\Xi_0 = [0, 2] \subseteq \mathbb{R}^1$ for the
$p = 2$ counterexample. -/
def counterexampleSupport : Fin 1 → Set (UncertaintyVec 1) :=
  fun _ ↦ {ξ | ξ 0 ∈ Set.Icc (0 : ℝ) 2}

/-- Definitional unfolding of `counterexampleSupport`. -/
theorem counterexampleSupport_def :
    counterexampleSupport = fun _ : Fin 1 ↦ {ξ : UncertaintyVec 1 | ξ 0 ∈ Set.Icc (0 : ℝ) 2} := rfl

@[simp, grind =]
theorem mem_counterexampleSupport_iff {i : Fin 1} {ξ : UncertaintyVec 1} :
    ξ ∈ counterexampleSupport i ↔ 0 ≤ ξ 0 ∧ ξ 0 ≤ 2 := Iff.rfl

/-- Two-point empirical sample $\xi_1^{(1)} = 0, \xi_1^{(2)} = 2$ in $\Xi_0 = [0, 2]$. -/
def counterexampleSample : ∀ i : Fin 1, Fin ((fun _ : Fin 1 ↦ 2) i) → UncertaintyVec 1 :=
  fun _ k ↦ if k = 0 then WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ))
    else WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))

/-- Definitional unfolding of `counterexampleSample`. -/
theorem counterexampleSample_def :
    counterexampleSample = fun (_ : Fin 1) (k : Fin 2) ↦
      if k = 0 then WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ))
      else WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ)) := rfl

@[simp, grind =]
theorem counterexampleSample_apply (i : Fin 1) (k : Fin 2) :
    counterexampleSample i k = if k = 0 then WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ))
      else WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ)) := rfl

/-- Smooth strongly convex-in-$x$, strongly concave-in-$\xi$ cost function
$f_0(x, \xi) = \frac{1}{2}(x - 4)^2 + x \xi - \frac{1}{2}\xi^2$ satisfying all standing
convexity, concavity, differentiability, Lipschitz gradient, and monotonicity assumptions. -/
def counterexampleCost : Fin 1 → JointDecision 1 1 → UncertaintyVec 1 → ℝ :=
  fun _ x ξ ↦ (1 / 2 : ℝ) * (x 0 0 - 4) ^ 2 + (x 0 0) * (ξ 0) - (1 / 2 : ℝ) * (ξ 0) ^ 2

/-- Definitional unfolding of `counterexampleCost`. -/
theorem counterexampleCost_def :
    counterexampleCost = fun (_ : Fin 1) (x : JointDecision 1 1) (ξ : UncertaintyVec 1) ↦
      (1 / 2 : ℝ) * (x 0 0 - 4) ^ 2 + (x 0 0) * (ξ 0) - (1 / 2 : ℝ) * (ξ 0) ^ 2 := rfl

@[simp, grind =]
theorem counterexampleCost_apply (i : Fin 1) (x : JointDecision 1 1) (ξ : UncertaintyVec 1) :
    counterexampleCost i x ξ =
      (1 / 2 : ℝ) * (x 0 0 - 4) ^ 2 + (x 0 0) * (ξ 0) - (1 / 2 : ℝ) * (ξ 0) ^ 2 := rfl

private lemma hasFDerivAt_coord0 (t₀ : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun t : EuclideanSpace ℝ (Fin 1) ↦ t 0) (innerSL ℝ (vec1 1)) t₀ := by
  have heq : (fun t : EuclideanSpace ℝ (Fin 1) ↦ t 0) = fun t ↦ innerSL ℝ (vec1 1) t := by
    funext t; simp [innerSL_apply_apply, PiLp.inner_apply]
  rw [heq]; exact (innerSL ℝ (vec1 1)).hasFDerivAt

private lemma counterexample_hasFDerivAt_xi (i : Fin 1) (x : JointDecision 1 1)
    (ξ : UncertaintyVec 1) :
    HasFDerivAt (counterexampleCost i x) (innerSL ℝ (vec1 (x 0 0 - ξ 0))) ξ := by
  have hproj := hasFDerivAt_coord0 ξ
  have hcomb := ((hasFDerivAt_const ((1 / 2 : ℝ) * (x 0 0 - 4) ^ 2) ξ).add
    (hproj.const_mul (x 0 0))).sub ((hproj.pow 2).const_mul (1 / 2 : ℝ))
  convert hcomb using 1
  · funext ζ; simp [counterexampleCost_apply]
  · ext v
    simp only [sub_apply, add_apply, zero_apply, smul_apply, smul_eq_mul,
      innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_one,
      RCLike.inner_apply, conj_trivial, nsmul_eq_mul, Nat.cast_ofNat]
    simp; ring

private lemma counterexample_grad_xi (i : Fin 1) (x : JointDecision 1 1)
    (ξ : UncertaintyVec 1) :
    gradient (counterexampleCost i x) ξ = vec1 (x 0 0 - ξ 0) :=
  (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr
    (counterexample_hasFDerivAt_xi i x ξ)).gradient

private lemma counterexample_grad_x_slice (i : Fin 1) (x : JointDecision 1 1)
    (ξ : UncertaintyVec 1) :
    gradient (fun y : DecisionVec 1 ↦ counterexampleCost i (updateDecision x i y) ξ) (x i) =
      WithLp.toLp 2 fun _ : Fin 1 ↦ x 0 0 - 4 + ξ 0 := by
  obtain rfl := Subsingleton.elim i 0
  have hproj := hasFDerivAt_coord0 (x 0)
  have hcomb := ((((hproj.sub_const 4).pow 2).const_mul (1 / 2 : ℝ)).add
    (hproj.mul_const (ξ 0))).sub (hasFDerivAt_const ((1 / 2 : ℝ) * (ξ 0) ^ 2) (x 0))
  have hfd : HasFDerivAt
      (fun y : DecisionVec 1 ↦ counterexampleCost 0 (updateDecision x 0 y) ξ)
      (innerSL ℝ (WithLp.toLp 2 fun _ : Fin 1 ↦ x 0 0 - 4 + ξ 0)) (x 0) := by
    convert hcomb using 1
    · funext y; simp [counterexampleCost_apply]
    · ext v
      simp only [sub_apply, add_apply, zero_apply, smul_apply, smul_eq_mul,
        innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_one,
        RCLike.inner_apply, conj_trivial, nsmul_eq_mul, Nat.cast_ofNat]
      simp; ring
  exact (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr hfd).gradient

/-- All standing convexity, strong concavity, strong convexity in own action, global
differentiability, cross-gradient Lipschitz (Assumption 7), own-gradient Lipschitz (Assumption 10),
and nominal strong monotonicity (Assumption 11) assumptions verified for the $p = 2$
counterexample. -/
theorem counterexample_standing_assumptions :
    IsStandingStrategySet counterexampleX ∧
    (∀ i, IsCompact (counterexampleSupport i) ∧ Convex ℝ (counterexampleSupport i) ∧
      (∀ k, counterexampleSample i k ∈ counterexampleSupport i)) ∧
    IsStandingCostConcave counterexampleCost counterexampleSupport ∧
    (∀ i x, StrongConcaveOn Set.univ 1 (counterexampleCost i x)) ∧
    (∀ i x ξ, ConvexOn ℝ (counterexampleX i)
      (fun y ↦ counterexampleCost i (updateDecision x i y) ξ)) ∧
    (∀ i x ξ, StrongConvexOn (counterexampleX i) 1
      (fun y ↦ counterexampleCost i (updateDecision x i y) ξ)) ∧
    (∀ i ξ, Differentiable ℝ (fun w : JointDecision 1 1 ↦ counterexampleCost i w ξ)) ∧
    IsCrossGradientLipschitz counterexampleX counterexampleCost counterexampleSupport
      (fun _ ↦ 1) ∧
    IsOwnGradLipschitzInUncertainty counterexampleX counterexampleCost counterexampleSupport
      (fun _ ↦ 1) ∧
    IsNominalStrongMonotone counterexampleX counterexampleCost counterexampleSupport 1 := by
  have hX : IsStandingStrategySet counterexampleX := by
    refine fun i ↦ ⟨?_, ?_, ⟨vec1 2, by rw [mem_counterexampleX_iff]; norm_num⟩⟩
    · have heq : counterexampleX i = (fun u : DecisionVec 1 ↦ u 0) ⁻¹' Set.Icc 2 3 := rfl
      rw [heq]; exact isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)
    · intro u hu v hv a b ha hb _
      rw [mem_counterexampleX_iff] at hu hv ⊢
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; exact ⟨by nlinarith, by nlinarith⟩
  have hΞ : ∀ i, IsCompact (counterexampleSupport i) ∧ Convex ℝ (counterexampleSupport i) ∧
      (∀ k, counterexampleSample i k ∈ counterexampleSupport i) := by
    refine fun i ↦ ⟨?_, ?_, Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩
    · have hcl : IsClosed (counterexampleSupport i) := by
        have heq : counterexampleSupport i =
            (fun u : UncertaintyVec 1 ↦ u 0) ⁻¹' Set.Icc 0 2 := rfl
        rw [heq]; exact isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : UncertaintyVec 1) 2) hcl ?_
      intro u hu
      rw [mem_counterexampleSupport_iff] at hu
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_eq_abs_apply]
      simp only [PiLp.zero_apply, sub_zero, abs_of_nonneg hu.1, hu.2]
    · intro u hu v hv a b ha hb _
      rw [mem_counterexampleSupport_iff] at hu hv ⊢
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; exact ⟨by nlinarith, by nlinarith⟩
  have hsc_xi : ∀ i x, StrongConcaveOn Set.univ 1 (counterexampleCost i x) := by
    intro i x
    rw [strongConcaveOn_iff_convex]
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have hid : ∀ ζ : UncertaintyVec 1,
        counterexampleCost i x ζ + (1 : ℝ) / 2 * ‖ζ‖ ^ 2 =
          (1 / 2 : ℝ) * (x 0 0 - 4) ^ 2 + x 0 0 * ζ 0 := fun ζ ↦ by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [counterexampleCost_apply, Real.norm_eq_abs, sq_abs]; ring
    simp only [hid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hab]
  have hf_conc : IsStandingCostConcave counterexampleCost counterexampleSupport := by
    intro i x
    refine ⟨⟨(hΞ i).2.1, fun u _ v _ a b ha hb hab ↦ ?_⟩,
      fun ξ ↦ (counterexample_hasFDerivAt_xi i x ξ).differentiableAt⟩
    have hsc := (hsc_xi i x).2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
    nlinarith [sq_nonneg ‖u - v‖, mul_nonneg ha hb]
  have hsc_x : ∀ i x ξ, StrongConvexOn (counterexampleX i) 1
      (fun y ↦ counterexampleCost i (updateDecision x i y) ξ) := by
    intro i x ξ
    obtain rfl := Subsingleton.elim i 0
    rw [strongConvexOn_iff_convex]
    refine ⟨(hX 0).2.1, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have hid : ∀ y : DecisionVec 1,
        counterexampleCost 0 (updateDecision x 0 y) ξ - (1 : ℝ) / 2 * ‖y‖ ^ 2 =
          (-4 + ξ 0) * y 0 + (8 - (1 / 2 : ℝ) * (ξ 0) ^ 2) := fun y ↦ by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [counterexampleCost_apply, updateDecision_self, Real.norm_eq_abs, sq_abs]; ring
    simp only [hid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hab]
  have hconv_x : ∀ i x ξ, ConvexOn ℝ (counterexampleX i)
      (fun y ↦ counterexampleCost i (updateDecision x i y) ξ) := by
    intro i x ξ
    refine ⟨(hX i).2.1, fun u hu v hv a b ha hb hab ↦ ?_⟩
    have hsc := (hsc_x i x ξ).2 hu hv ha hb hab
    nlinarith [sq_nonneg ‖u - v‖, mul_nonneg ha hb]
  have hdiff_w : ∀ i ξ,
      Differentiable ℝ (fun w : JointDecision 1 1 ↦ counterexampleCost i w ξ) := by
    intro i ξ w
    let e00 : JointDecision 1 1 := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    have hproj : HasFDerivAt (fun z : JointDecision 1 1 ↦ z 0 0) (innerSL ℝ e00) w := by
      have heq : (fun z : JointDecision 1 1 ↦ z 0 0) = fun z ↦ innerSL ℝ e00 z := by
        funext z; simp [innerSL_apply_apply, PiLp.inner_apply, e00]
      rw [heq]; exact (innerSL ℝ e00).hasFDerivAt
    have hsq := ((hproj.sub_const 4).pow 2).const_mul (1 / 2 : ℝ)
    have hcomb := (hsq.add (hproj.mul_const (ξ 0))).sub
      (hasFDerivAt_const ((1 / 2 : ℝ) * (ξ 0) ^ 2) w)
    exact hcomb.differentiableAt
  have hLipXi : IsCrossGradientLipschitz counterexampleX counterexampleCost
      counterexampleSupport (fun _ ↦ 1) := by
    intro i x _ y _ ξ _
    rw [counterexample_grad_xi, counterexample_grad_xi]
    have hsq : ‖vec1 (x 0 0 - ξ 0) - vec1 (y 0 0 - ξ 0)‖ ^ 2 = (1 * ‖x - y‖) ^ 2 := by
      rw [one_mul, norm_vec1_sub, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      ring
    exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq)
  have hLipX : IsOwnGradLipschitzInUncertainty counterexampleX counterexampleCost
      counterexampleSupport (fun _ ↦ 1) := by
    intro i x _ ξ₁ _ ξ₂ _
    rw [counterexample_grad_x_slice, counterexample_grad_x_slice]
    have hsq : ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0 0 - 4 + ξ₁ 0) : DecisionVec 1) -
        WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0 0 - 4 + ξ₂ 0)‖ ^ 2 = (1 * ‖ξ₁ - ξ₂‖) ^ 2 := by
      rw [one_mul, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      ring
    exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq)
  have hMono : IsNominalStrongMonotone counterexampleX counterexampleCost
      counterexampleSupport 1 := by
    intro ξ _ x _ y _
    rw [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [one_mul, PiLp.sub_apply, nominalPseudoGrad_apply, counterexample_grad_x_slice,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, PiLp.inner_apply, Real.norm_eq_abs,
      RCLike.inner_apply, conj_trivial, sq_abs]
    ring_nf; rfl
  exact ⟨hX, hΞ, hf_conc, hsc_xi, hconv_x, hsc_x, hdiff_w, hLipXi, hLipX, hMono⟩

private lemma counterexample_lagrangianAgentCost_eq {x : JointDecision 1 1}
    (hx : x ∈ jointStrategySet counterexampleX) :
    lagrangianAgentCost counterexampleCost (fun u v ↦ ‖u - v‖) counterexampleSupport
      counterexampleSample (fun _ ↦ 1) 0 x =
      (1 / 2 : ℝ) * (x 0 0 - 4) ^ 2 + (1 / 4 : ℝ) * (x 0 0 - 1) ^ 2 + (x 0 0 - 1) := by
  have hx0 : 2 ≤ x 0 0 ∧ x 0 0 ≤ 3 := mem_counterexampleX_iff.mp (mem_jointStrategySet_iff.mp hx 0)
  rw [lagrangianAgentCost_eq_sum, Fin.sum_univ_two]
  have hmax0 : lagrangianEnvelope counterexampleCost (fun u v ↦ ‖u - v‖) counterexampleSupport
      (fun _ ↦ 1) 0 x (counterexampleSample 0 0) =
      (1 / 2 : ℝ) * (x 0 0 - 4) ^ 2 + (1 / 2 : ℝ) * (x 0 0 - 1) ^ 2 := by
    have hmem : vec1 (x 0 0 - 1) ∈ counterexampleSupport 0 :=
      mem_counterexampleSupport_iff.mpr ⟨by linarith, by linarith⟩
    have hisMax : IsMaxOn (fun ξ ↦ lagrangianInnerObj counterexampleCost (fun u v ↦ ‖u - v‖)
        (fun _ ↦ 1) 0 x ξ (counterexampleSample 0 0))
        (counterexampleSupport 0) (vec1 (x 0 0 - 1)) := by
      rw [isMaxOn_iff]; intro ξ hξ
      have hξ0 := mem_counterexampleSupport_iff.mp hξ
      simp only [lagrangianInnerObj_apply, counterexampleCost_apply, counterexampleSample_apply,
        ite_true, norm_sub_eq_abs_apply, sub_zero, abs_of_nonneg hξ0.1,
        abs_of_nonneg (show 0 ≤ x 0 0 - 1 by linarith), one_mul]
      nlinarith [sq_nonneg (ξ 0 - (x 0 0 - 1))]
    rw [lagrangianEnvelope_eq_of_isMaxOn hmem hisMax]
    simp only [lagrangianInnerObj_apply, counterexampleCost_apply, counterexampleSample_apply,
      ite_true, norm_sub_eq_abs_apply, sub_zero,
      abs_of_nonneg (show 0 ≤ x 0 0 - 1 by linarith), one_mul]
    ring
  have hmax1 : lagrangianEnvelope counterexampleCost (fun u v ↦ ‖u - v‖) counterexampleSupport
      (fun _ ↦ 1) 0 x (counterexampleSample 0 1) =
      (1 / 2 : ℝ) * (x 0 0 - 4) ^ 2 + 2 * x 0 0 - 2 := by
    have hmem : vec1 2 ∈ counterexampleSupport 0 := by simp
    have hisMax : IsMaxOn (fun ξ ↦ lagrangianInnerObj counterexampleCost (fun u v ↦ ‖u - v‖)
        (fun _ ↦ 1) 0 x ξ (counterexampleSample 0 1)) (counterexampleSupport 0) (vec1 2) := by
      rw [isMaxOn_iff]; intro ξ hξ
      have hξ0 := mem_counterexampleSupport_iff.mp hξ
      have habs : |ξ 0 - 2| = 2 - ξ 0 := by rw [abs_of_nonpos (by linarith)]; ring
      simp only [lagrangianInnerObj_apply, counterexampleCost_apply, counterexampleSample_apply,
        Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, norm_sub_eq_abs_apply,
        habs, sub_self, abs_zero, one_mul]
      have hdiff : (1 / 2 : ℝ) * (x 0 0 - 4) ^ 2 + x 0 0 * 2 - (1 / 2 : ℝ) * 2 ^ 2 - 0 -
          ((1 / 2 : ℝ) * (x 0 0 - 4) ^ 2 + x 0 0 * ξ 0 - (1 / 2 : ℝ) * ξ 0 ^ 2 - (2 - ξ 0)) =
          (2 - ξ 0) * (x 0 0 - (1 / 2 : ℝ) * ξ 0) := by ring
      nlinarith
    rw [lagrangianEnvelope_eq_of_isMaxOn hmem hisMax]
    simp only [lagrangianInnerObj_apply, counterexampleCost_apply, counterexampleSample_apply,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, norm_sub_eq_abs_apply, sub_self, abs_zero]
    ring
  rw [hmax0, hmax1]; ring

private lemma counterexample_p2_upper_bound {x : JointDecision 1 1}
    (hx : x ∈ jointStrategySet counterexampleX) {Q : Measure (UncertaintyVec 1)}
    (hQ : Q ∈ wassersteinRegularMeasures counterexampleCost (fun u v ↦ ‖u - v‖) 2
      counterexampleSupport counterexampleSample 0 x) :
    penalizedWassersteinObj counterexampleCost (fun u v ↦ ‖u - v‖) 2
      counterexampleSample (fun _ ↦ 1) 0 x Q ≤
      (1 / 2 : ℝ) * (x 0 0 - 4) ^ 2 + (1 / 4 : ℝ) * (x 0 0 - Real.sqrt 2) ^ 2 + (x 0 0 - 1) := by
  rcases hQ with ⟨hQ_prob, hQ_supp, hf_int, hW_fin⟩
  have hx0 : 2 ≤ x 0 0 ∧ x 0 0 ≤ 3 :=
    mem_counterexampleX_iff.mp (mem_jointStrategySet_iff.mp hx 0)
  let P₀ := empiricalDist counterexampleSample 0
  have hP₀_prob : IsProbabilityMeasure P₀ :=
    isProbabilityMeasure_empiricalDist counterexampleSample (by decide)
  let T_enn : ℝ≥0∞ :=
    TauCeti.transportCost (fun z : UncertaintyVec 1 × UncertaintyVec 1 ↦
      ENNReal.ofReal (‖z.2 - z.1‖ ^ (2 : ℝ))) P₀ Q
  have hT_fin : T_enn ≠ ⊤ := by
    intro htop; apply hW_fin
    rw [wassersteinCostDist_def]
    change T_enn ^ (1 / (2 : ℝ)) = ⊤
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)]
  let W : ℝ := (wassersteinCostDist (fun ξHat ξ ↦ ‖ξ - ξHat‖) 2 P₀ Q).toReal
  have hW_nonneg : 0 ≤ W := ENNReal.toReal_nonneg
  have hW_sq : W ^ 2 = T_enn.toReal := by
    dsimp only [W]; rw [wassersteinCostDist_def]
    change ((T_enn ^ (1 / (2 : ℝ))).toReal) ^ 2 = T_enn.toReal
    rw [← ENNReal.toReal_rpow, ← Real.rpow_two, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
  rw [penalizedWassersteinObj_def, one_mul]
  change ∫ ξ, counterexampleCost 0 x ξ ∂Q - W ≤ _
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let δ' : ℝ := 2 * W * δ + δ ^ 2
  have hδ' : 0 < δ' := by positivity
  have hlt : T_enn < ENNReal.ofReal ((W + δ) ^ 2) := by
    have heq : ENNReal.ofReal (W ^ 2) = T_enn := by rw [hW_sq, ENNReal.ofReal_toReal hT_fin]
    have hsq_lt : W ^ 2 < (W + δ) ^ 2 := by
      have hexp : (W + δ) ^ 2 = W ^ 2 + δ' := by dsimp [δ']; ring
      linarith
    rw [← heq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hsq_lt
  obtain ⟨π, hπ, hπ_lt⟩ := TauCeti.transportCost_lt_iff.mp hlt
  have hπ_prob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let ψ : UncertaintyVec 1 → ℝ := fun u ↦ (Real.sqrt 2 / 2) * (2 - u 0)
  have hψ_cont : Continuous ψ :=
    continuous_const.mul (continuous_const.sub (PiLp.continuous_apply 2 _ 0))
  have hint_sq : Integrable (fun z : UncertaintyVec 1 × UncertaintyVec 1 ↦ ‖z.2 - z.1‖ ^ 2) π := by
    refine ⟨((continuous_snd.sub continuous_fst).norm.pow 2).measurable.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun z : UncertaintyVec 1 × UncertaintyVec 1 ↦ ‖‖z.2 - z.1‖ ^ 2‖ₑ) =
        fun z ↦ ENNReal.ofReal (‖z.2 - z.1‖ ^ (2 : ℝ)) := by
      funext z; rw [Real.rpow_two, Real.eNorm_eq_ofReal (sq_nonneg _)]
    rw [heq]; exact hπ_lt.trans_le le_top
  have hint_sq_le : ∫ z, ‖z.2 - z.1‖ ^ 2 ∂π ≤ (W + δ) ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all π fun _ ↦ sq_nonneg _)
      hint_sq.aestronglyMeasurable]
    have heq : (∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) ∂π) =
        ∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ (2 : ℝ)) ∂π := by
      congr 1; funext z; rw [Real.rpow_two]
    rw [heq]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hπ_lt.le
  have hint_ψ_sq_P : Integrable (fun u ↦ ψ u ^ 2) P₀ := integrable_empiricalDist _ _ _
  have hint_ψ_sq : Integrable (fun z : UncertaintyVec 1 × UncertaintyVec 1 ↦ ψ z.1 ^ 2) π :=
    hπ.integrable_comp_fst hint_ψ_sq_P
  have hψ_sq_val : ∫ z, ψ z.1 ^ 2 ∂π = 1 := by
    rw [hπ.integral_comp_fst hint_ψ_sq_P.aestronglyMeasurable,
      integral_empiricalDist, Fin.sum_univ_two]
    simp only [ψ, counterexampleSample_apply, ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      ite_false, smul_eq_mul]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hint_prod : Integrable (fun z : UncertaintyVec 1 × UncertaintyVec 1 ↦
      ψ z.1 * ‖z.2 - z.1‖) π := by
    refine (hint_ψ_sq.add hint_sq).mono
      ((hψ_cont.comp continuous_fst).mul
        (continuous_snd.sub continuous_fst).norm).measurable.aestronglyMeasurable
      (ae_of_all π fun z ↦ ?_)
    rw [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    nlinarith [sq_nonneg (|ψ z.1| - ‖z.2 - z.1‖), sq_abs (ψ z.1)]
  let B : ℝ := ∫ z, ψ z.1 * ‖z.2 - z.1‖ ∂π
  let I2 : ℝ := ∫ z, ‖z.2 - z.1‖ ^ 2 ∂π
  have hB_sq_le : B ^ 2 ≤ I2 := by
    have hnonneg : 0 ≤ ∫ z, (B * ψ z.1 - ‖z.2 - z.1‖) ^ 2 ∂π :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun z : UncertaintyVec 1 × UncertaintyVec 1 ↦ (B * ψ z.1 - ‖z.2 - z.1‖) ^ 2) =
        fun z ↦ B ^ 2 * ψ z.1 ^ 2 - 2 * B * (ψ z.1 * ‖z.2 - z.1‖) + ‖z.2 - z.1‖ ^ 2 := by
      funext z; ring
    have hint_diff : Integrable
        (fun z : UncertaintyVec 1 × UncertaintyVec 1 ↦
          B ^ 2 * ψ z.1 ^ 2 - 2 * B * (ψ z.1 * ‖z.2 - z.1‖)) π :=
      (hint_ψ_sq.const_mul (B ^ 2)).sub (hint_prod.const_mul (2 * B))
    rw [hexp, integral_add hint_diff hint_sq,
      integral_sub (hint_ψ_sq.const_mul (B ^ 2)) (hint_prod.const_mul (2 * B)),
      integral_const_mul, integral_const_mul, hψ_sq_val, mul_one] at hnonneg
    dsimp only [B, I2] at hnonneg ⊢; nlinarith
  have hB_le : B ≤ W + δ :=
    (abs_le_of_sq_le_sq' (hB_sq_le.trans hint_sq_le) (by positivity)).2
  let env2 : UncertaintyVec 1 → ℝ := fun u ↦
    (1 - u 0 / 2) * ((1 / 2 : ℝ) * (x 0 0 - 4) ^ 2 + (1 / 2 : ℝ) * (x 0 0 - Real.sqrt 2) ^ 2) +
      (u 0 / 2) * ((1 / 2 : ℝ) * (x 0 0 - 4) ^ 2 + 2 * x 0 0 - 2)
  have hint_f : Integrable (fun z : UncertaintyVec 1 × UncertaintyVec 1 ↦
      counterexampleCost 0 x z.2) π := hπ.integrable_comp_snd hf_int
  have hint_env2_P : Integrable env2 P₀ := integrable_empiricalDist _ _ _
  have hint_env2 : Integrable (fun z : UncertaintyVec 1 × UncertaintyVec 1 ↦ env2 z.1) π :=
    hπ.integrable_comp_fst hint_env2_P
  have hae_fst : ∀ᵐ z ∂π, ∃ k : Fin 2, counterexampleSample 0 k = z.1 :=
    hπ.measurePreserving_fst.quasiMeasurePreserving.ae
      (empiricalDist_ae_mem_range counterexampleSample 0)
  have hae_snd : ∀ᵐ z ∂π, z.2 ∈ counterexampleSupport 0 :=
    hπ.measurePreserving_snd.quasiMeasurePreserving.ae (ae_iff.mpr hQ_supp)
  have hae_le : ∀ᵐ z ∂π, counterexampleCost 0 x z.2 - ψ z.1 * ‖z.2 - z.1‖ ≤ env2 z.1 := by
    filter_upwards [hae_fst, hae_snd] with z hfst hz2
    have hz2_0 := mem_counterexampleSupport_iff.mp hz2
    rcases Fin.exists_fin_two.mp hfst with hk | hk <;> rw [← hk]
    · simp only [ψ, env2, counterexampleSample_apply, ite_true, sub_zero,
        norm_sub_eq_abs_apply, abs_of_nonneg hz2_0.1, counterexampleCost_apply]
      nlinarith [sq_nonneg (z.2 0 - (x 0 0 - Real.sqrt 2))]
    · simp only [ψ, env2, counterexampleSample_apply, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        ite_false, sub_self, mul_zero, zero_mul, sub_zero, counterexampleCost_apply]
      have hdiff : ((1 / 2 : ℝ) * (x 0 0 - 4) ^ 2 + 2 * x 0 0 - 2) -
          ((1 / 2 : ℝ) * (x 0 0 - 4) ^ 2 + x 0 0 * z.2 0 - (1 / 2 : ℝ) * z.2 0 ^ 2) =
          (2 - z.2 0) * ((x 0 0 - 2) + (1 / 2 : ℝ) * (2 - z.2 0)) := by ring
      nlinarith
  have hint_mono : ∫ z, (counterexampleCost 0 x z.2 - ψ z.1 * ‖z.2 - z.1‖) ∂π ≤
      ∫ z, env2 z.1 ∂π :=
    integral_mono_ae (hint_f.sub hint_prod) hint_env2 hae_le
  rw [integral_sub hint_f hint_prod,
    hπ.integral_comp_snd hf_int.aestronglyMeasurable,
    hπ.integral_comp_fst hint_env2_P.aestronglyMeasurable] at hint_mono
  have henv2_val : ∫ u, env2 u ∂P₀ =
      (1 / 2 : ℝ) * (x 0 0 - 4) ^ 2 + (1 / 4 : ℝ) * (x 0 0 - Real.sqrt 2) ^ 2 + (x 0 0 - 1) := by
    rw [integral_empiricalDist, Fin.sum_univ_two]
    simp only [env2, counterexampleSample_apply, ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      ite_false, smul_eq_mul]
    ring
  rw [henv2_val] at hint_mono
  dsimp only [B] at hB_le
  linarith [hint_mono, hB_le]

private lemma counterexample_p2_attainment {x : JointDecision 1 1}
    (hx : x ∈ jointStrategySet counterexampleX) :
    ∃ Q ∈ wassersteinRegularMeasures counterexampleCost (fun u v ↦ ‖u - v‖) 2
      counterexampleSupport counterexampleSample 0 x,
      penalizedWassersteinObj counterexampleCost (fun u v ↦ ‖u - v‖) 2
        counterexampleSample (fun _ ↦ 1) 0 x Q =
        (1 / 2 : ℝ) * (x 0 0 - 4) ^ 2 + (1 / 4 : ℝ) * (x 0 0 - Real.sqrt 2) ^ 2 +
          (x 0 0 - 1) := by
  classical
  have hx0 : 2 ≤ x 0 0 ∧ x 0 0 ≤ 3 :=
    mem_counterexampleX_iff.mp (mem_jointStrategySet_iff.mp hx 0)
  have hsqrt2_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_bounds : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := ⟨by nlinarith, by nlinarith⟩
  let ξCand : Fin 2 → UncertaintyVec 1 :=
    fun k ↦ if k = 0 then vec1 (x 0 0 - Real.sqrt 2) else vec1 2
  have hCand_mem : ∀ k, ξCand k ∈ counterexampleSupport 0 :=
    Fin.forall_fin_two.mpr ⟨by
      simp only [ξCand, ite_true, mem_counterexampleSupport_iff]
      exact ⟨by linarith, by linarith⟩, by simp [ξCand]⟩
  let Q := MeasureTheory.uniformProbMeasure ξCand
  have hQ_prob : IsProbabilityMeasure Q := MeasureTheory.isProbabilityMeasure_uniformProbMeasure _
  have hQ_supp : Q (counterexampleSupport 0)ᶜ = 0 := by
    dsimp only [Q]
    rw [MeasureTheory.uniformProbMeasure_def,
      MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [Set.indicator_of_notMem, hCand_mem k]
  have hf_int : Integrable (counterexampleCost 0 x) Q := by
    dsimp only [Q]
    rw [MeasureTheory.uniformProbMeasure_def]
    exact MeasureTheory.integrable_finiteProbMeasure _ _ _
  let w : Fin 2 → ℝ := fun _ ↦ (2 : ℝ)⁻¹
  let W_mat : Fin 2 → Fin 2 → ℝ := fun k l ↦ if k = l then w k else 0
  have hW_mat : MeasureTheory.IsDiscreteCoupling w w W_mat :=
    MeasureTheory.isDiscreteCoupling_diag fun _ ↦ by positivity
  let π := MeasureTheory.discreteCouplingMeasure (counterexampleSample 0) ξCand W_mat
  have hπ : TauCeti.IsCoupling π (empiricalDist counterexampleSample 0) Q := by
    have hQ_eq : Q = MeasureTheory.finiteProbMeasure ξCand w := by
      dsimp only [Q, w]; rw [MeasureTheory.uniformProbMeasure_def, Fintype.card_fin]; norm_num
    rw [empiricalDist_eq_finiteProbMeasure, hQ_eq]
    exact MeasureTheory.isCoupling_discreteCouplingMeasure (counterexampleSample 0) ξCand hW_mat
  let r : ℝ := (Real.sqrt 2 / 2) * (x 0 0 - Real.sqrt 2)
  have hr_nonneg : 0 ≤ r := by dsimp [r]; nlinarith
  have hr_sq : r ^ 2 = (2 : ℝ)⁻¹ * (x 0 0 - Real.sqrt 2) ^ 2 := by dsimp [r]; nlinarith [hsq2]
  have htc_le : TauCeti.transportCost
      (fun z : UncertaintyVec 1 × UncertaintyVec 1 ↦ ENNReal.ofReal (‖z.2 - z.1‖ ^ (2 : ℝ)))
      (empiricalDist counterexampleSample 0) Q ≤ ENNReal.ofReal (r ^ 2) := by
    refine (TauCeti.transportCost_le_lintegral hπ _).trans_eq ?_
    rw [MeasureTheory.lintegral_discreteCouplingMeasure]
    have hsum_diag : (∑ k : Fin 2, ∑ l : Fin 2,
        ENNReal.ofReal (W_mat k l) *
          ENNReal.ofReal (‖ξCand l - counterexampleSample 0 k‖ ^ (2 : ℝ))) =
        ∑ k : Fin 2,
          ENNReal.ofReal ((2 : ℝ)⁻¹ * (‖ξCand k - counterexampleSample 0 k‖ ^ (2 : ℝ))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp only [W_mat, w, ite_true, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2⁻¹)]
      · intro l _ hlk; simp [W_mat, Ne.symm hlk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hsum_diag, Fin.sum_univ_two]
    have hsub_nonneg : 0 ≤ x 0 0 - Real.sqrt 2 := by linarith
    simp only [ξCand, counterexampleSample_apply, ite_true, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, ite_false, norm_sub_eq_abs_apply, sub_zero, sub_self,
      abs_of_nonneg hsub_nonneg, Real.rpow_two]
    rw [← hr_sq]; simp
  have hW_le : wassersteinCostDist (fun ξHat ξ ↦ ‖ξ - ξHat‖) 2
      (empiricalDist counterexampleSample 0) Q ≤ ENNReal.ofReal r := by
    rw [wassersteinCostDist_def]
    refine (ENNReal.rpow_le_rpow htc_le (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg r) (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.rpow_two, ← Real.rpow_mul hr_nonneg]
    norm_num
  have hW_fin : wassersteinCostDist (fun ξHat ξ ↦ ‖ξ - ξHat‖) 2
      (empiricalDist counterexampleSample 0) Q ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW_le
  have hQ_mem : Q ∈ wassersteinRegularMeasures counterexampleCost (fun u v ↦ ‖u - v‖) 2
      counterexampleSupport counterexampleSample 0 x :=
    ⟨hQ_prob, hQ_supp, hf_int, hW_fin⟩
  have htoReal_le : (wassersteinCostDist (fun ξHat ξ ↦ ‖ξ - ξHat‖) 2
      (empiricalDist counterexampleSample 0) Q).toReal ≤ r :=
    ENNReal.toReal_le_of_le_ofReal hr_nonneg hW_le
  have hint_Q : ∫ ξ, counterexampleCost 0 x ξ ∂Q =
      (2 : ℝ)⁻¹ * (counterexampleCost 0 x (ξCand 0) + counterexampleCost 0 x (ξCand 1)) := by
    dsimp only [Q]
    rw [MeasureTheory.integral_uniformProbMeasure, Fintype.card_fin, Fin.sum_univ_two, smul_eq_mul]
    norm_num
  have hge : (1 / 2 : ℝ) * (x 0 0 - 4) ^ 2 + (1 / 4 : ℝ) * (x 0 0 - Real.sqrt 2) ^ 2 +
      (x 0 0 - 1) ≤ penalizedWassersteinObj counterexampleCost (fun u v ↦ ‖u - v‖) 2
        counterexampleSample (fun _ ↦ 1) 0 x Q := by
    rw [penalizedWassersteinObj_def, hint_Q, one_mul]
    have hexp : (2 : ℝ)⁻¹ * (counterexampleCost 0 x (ξCand 0) + counterexampleCost 0 x (ξCand 1)) -
        r = (1 / 2 : ℝ) * (x 0 0 - 4) ^ 2 + (1 / 4 : ℝ) * (x 0 0 - Real.sqrt 2) ^ 2 +
          (x 0 0 - 1) := by
      simp only [ξCand, r, ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false,
        counterexampleCost_apply]
      ring
    linarith [htoReal_le, hexp]
  exact ⟨Q, hQ_mem, le_antisymm (counterexample_p2_upper_bound hx hQ_mem) hge⟩

/-- **Exact closed-form evaluation of the $p = 2$ penalized Wasserstein supremum**: for every
feasible profile `x ∈ jointStrategySet counterexampleX`, the supremum of `penalizedWassersteinObj`
at `p = 2` equals $\frac{1}{2}(x - 4)^2 + \frac{1}{4}(x - \sqrt{2})^2 + (x - 1)$. -/
theorem sSup_penalizedWassersteinObj_two_counterexample_eq {x : JointDecision 1 1}
    (hx : x ∈ jointStrategySet counterexampleX) :
    sSup (penalizedWassersteinObj counterexampleCost (fun u v ↦ ‖u - v‖) 2
        counterexampleSample (fun _ ↦ 1) 0 x ''
        wassersteinRegularMeasures counterexampleCost (fun u v ↦ ‖u - v‖) 2
          counterexampleSupport counterexampleSample 0 x) =
      (1 / 2 : ℝ) * (x 0 0 - 4) ^ 2 + (1 / 4 : ℝ) * (x 0 0 - Real.sqrt 2) ^ 2 + (x 0 0 - 1) := by
  obtain ⟨Q₀, hQ₀, heq₀⟩ := counterexample_p2_attainment hx
  have hupper : ∀ v ∈ penalizedWassersteinObj counterexampleCost (fun u v ↦ ‖u - v‖) 2
      counterexampleSample (fun _ ↦ 1) 0 x ''
      wassersteinRegularMeasures counterexampleCost (fun u v ↦ ‖u - v‖) 2
        counterexampleSupport counterexampleSample 0 x,
      v ≤ (1 / 2 : ℝ) * (x 0 0 - 4) ^ 2 + (1 / 4 : ℝ) * (x 0 0 - Real.sqrt 2) ^ 2 +
        (x 0 0 - 1) := by
    rintro _ ⟨Q, hQ, rfl⟩; exact counterexample_p2_upper_bound hx hQ
  refine le_antisymm (csSup_le ⟨_, ⟨Q₀, hQ₀, rfl⟩⟩ hupper) ?_
  rw [← heq₀]
  exact le_csSup ⟨_, hupper⟩ ⟨Q₀, hQ₀, rfl⟩

/-- **Strict objective gap for unpowered $p = 2$ Wasserstein penalty**: for every feasible profile
`x ∈ jointStrategySet counterexampleX`, the $p = 2$ penalized Wasserstein supremum is strictly
smaller than the finite-sum empirical envelope `lagrangianAgentCost`. -/
theorem sSup_penalizedWassersteinObj_two_lt_lagrangianAgentCost {x : JointDecision 1 1}
    (hx : x ∈ jointStrategySet counterexampleX) :
    sSup (penalizedWassersteinObj counterexampleCost (fun u v ↦ ‖u - v‖) 2
        counterexampleSample (fun _ ↦ 1) 0 x ''
        wassersteinRegularMeasures counterexampleCost (fun u v ↦ ‖u - v‖) 2
          counterexampleSupport counterexampleSample 0 x) <
      lagrangianAgentCost counterexampleCost (fun u v ↦ ‖u - v‖) counterexampleSupport
        counterexampleSample (fun _ ↦ 1) 0 x := by
  have hx0 : 2 ≤ x 0 0 ∧ x 0 0 ≤ 3 :=
    mem_counterexampleX_iff.mp (mem_jointStrategySet_iff.mp hx 0)
  have hsqrt2_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_bounds : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := ⟨by nlinarith, by nlinarith⟩
  rw [sSup_penalizedWassersteinObj_two_counterexample_eq hx,
    counterexample_lagrangianAgentCost_eq hx]
  have hdiff : ((1 / 2 : ℝ) * (x 0 0 - 4) ^ 2 + (1 / 4 : ℝ) * (x 0 0 - 1) ^ 2 + (x 0 0 - 1)) -
      ((1 / 2 : ℝ) * (x 0 0 - 4) ^ 2 + (1 / 4 : ℝ) * (x 0 0 - Real.sqrt 2) ^ 2 + (x 0 0 - 1)) =
      (1 / 4 : ℝ) * (Real.sqrt 2 - 1) * (2 * x 0 0 - 1 - Real.sqrt 2) := by ring
  nlinarith

/-- Unique equilibrium point $x^\star_{\mathrm{Lag}} = \frac{7}{3} \in [2, 3]$ of the finite-sum
Lagrangian game `IsLagrangianDRNE` on the $p = 2$ counterexample. -/
def xStarLag : JointDecision 1 1 :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (7 / 3 : ℝ)))

/-- Definitional unfolding of `xStarLag`. -/
theorem xStarLag_def :
    xStarLag = WithLp.toLp 2 (fun _ : Fin 1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (7 / 3 : ℝ))) := rfl

@[simp, grind =]
theorem xStarLag_apply (i j : Fin 1) : xStarLag i j = 7 / 3 := rfl

/-- Unique equilibrium point $x^\star_{W_2} = 2 + \frac{\sqrt{2}}{3} \in [2, 3]$ of the unpowered
$p = 2$ penalized Wasserstein game `IsPenalizedWassersteinNE` on the $p = 2$ counterexample. -/
def xStarW2 : JointDecision 1 1 :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 + Real.sqrt 2 / 3))

/-- Definitional unfolding of `xStarW2`. -/
theorem xStarW2_def :
    xStarW2 =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 + Real.sqrt 2 / 3)) := rfl

@[simp, grind =]
theorem xStarW2_apply (i j : Fin 1) : xStarW2 i j = 2 + Real.sqrt 2 / 3 := rfl

/-- Characterization of `xStarLag` as the unique `IsLagrangianDRNE` on the $p = 2$
counterexample. -/
theorem isLagrangianDRNE_counterexample_iff {y : JointDecision 1 1} :
    IsLagrangianDRNE counterexampleX counterexampleCost (fun u v ↦ ‖u - v‖)
      counterexampleSupport counterexampleSample (fun _ ↦ 1) y ↔ y = xStarLag := by
  have hxStar_mem : xStarLag ∈ jointStrategySet counterexampleX := by
    rw [mem_jointStrategySet_iff]; intro i; rw [mem_counterexampleX_iff, xStarLag_apply]; norm_num
  constructor
  · intro hy
    rw [isLagrangianDRNE_iff] at hy
    rcases hy with ⟨hy_mem, hy_min⟩
    have hdev_mem : xStarLag 0 ∈ counterexampleX 0 := mem_jointStrategySet_iff.mp hxStar_mem 0
    have hineq := hy_min 0 (xStarLag 0) hdev_mem
    have hupd_mem : updateDecision y 0 (xStarLag 0) ∈ jointStrategySet counterexampleX :=
      updateDecision_mem_jointStrategySet hy_mem hdev_mem
    rw [counterexample_lagrangianAgentCost_eq hy_mem,
      counterexample_lagrangianAgentCost_eq hupd_mem, updateDecision_self, xStarLag_apply] at hineq
    have hy_val : y 0 0 = 7 / 3 := by nlinarith [sq_nonneg (y 0 0 - 7 / 3)]
    ext i j
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    simpa only [xStarLag_apply] using hy_val
  · rintro rfl
    rw [isLagrangianDRNE_iff]
    refine ⟨hxStar_mem, fun i x_i hxi ↦ ?_⟩
    obtain rfl := Subsingleton.elim i 0
    have hupd_mem : updateDecision xStarLag 0 x_i ∈ jointStrategySet counterexampleX :=
      updateDecision_mem_jointStrategySet hxStar_mem hxi
    rw [counterexample_lagrangianAgentCost_eq hxStar_mem,
      counterexample_lagrangianAgentCost_eq hupd_mem, updateDecision_self, xStarLag_apply]
    nlinarith [sq_nonneg (x_i 0 - 7 / 3)]

/-- Characterization of `xStarW2` as the unique `IsPenalizedWassersteinNE` at exponent `p = 2` on
the counterexample. -/
theorem isPenalizedWassersteinNE_two_counterexample_iff {y : JointDecision 1 1} :
    IsPenalizedWassersteinNE counterexampleX counterexampleCost (fun u v ↦ ‖u - v‖) 2
      counterexampleSupport counterexampleSample (fun _ ↦ 1) y ↔ y = xStarW2 := by
  have hsqrt2_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 2 := by nlinarith
  have hxW2_mem : xStarW2 ∈ jointStrategySet counterexampleX := by
    rw [mem_jointStrategySet_iff]; intro i
    rw [mem_counterexampleX_iff, xStarW2_apply]; exact ⟨by linarith, by linarith⟩
  let V : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (t - 4) ^ 2 + (1 / 4 : ℝ) * (t - Real.sqrt 2) ^ 2 + (t - 1)
  have hV_diff : ∀ t : ℝ, V t - V (2 + Real.sqrt 2 / 3) =
      (3 / 4 : ℝ) * (t - (2 + Real.sqrt 2 / 3)) ^ 2 := fun t ↦ by dsimp [V]; ring
  have hiSup_eq : ∀ z ∈ jointStrategySet counterexampleX,
      (⨆ Q ∈ wassersteinRegularMeasures counterexampleCost (fun u v ↦ ‖u - v‖) 2
        counterexampleSupport counterexampleSample 0 z,
        ((penalizedWassersteinObj counterexampleCost (fun u v ↦ ‖u - v‖) 2
          counterexampleSample (fun _ ↦ 1) 0 z Q : ℝ) : EReal)) =
      ((V (z 0 0) : ℝ) : EReal) := by
    intro z hz
    obtain ⟨Q₀, hQ₀, _⟩ := counterexample_p2_attainment hz
    have hbdd : BddAbove (penalizedWassersteinObj counterexampleCost (fun u v ↦ ‖u - v‖) 2
        counterexampleSample (fun _ ↦ 1) 0 z ''
        wassersteinRegularMeasures counterexampleCost (fun u v ↦ ‖u - v‖) 2
          counterexampleSupport counterexampleSample 0 z) :=
      ⟨V (z 0 0), fun _ ⟨_, hQ, hQr⟩ ↦ hQr ▸ counterexample_p2_upper_bound hz hQ⟩
    rw [iSup_coe_eq_coe_sSup ⟨Q₀, hQ₀⟩ hbdd,
      sSup_penalizedWassersteinObj_two_counterexample_eq hz]
  constructor
  · intro hy
    rw [isPenalizedWassersteinNE_iff] at hy
    rcases hy with ⟨hy_mem, hy_min⟩
    have hdev_mem : xStarW2 0 ∈ counterexampleX 0 := mem_jointStrategySet_iff.mp hxW2_mem 0
    have hineq := hy_min 0 (xStarW2 0) hdev_mem
    have hupd_mem : updateDecision y 0 (xStarW2 0) ∈ jointStrategySet counterexampleX :=
      updateDecision_mem_jointStrategySet hy_mem hdev_mem
    rw [hiSup_eq y hy_mem, hiSup_eq _ hupd_mem, EReal.coe_le_coe_iff,
      updateDecision_self, xStarW2_apply] at hineq
    have hy_val : y 0 0 = 2 + Real.sqrt 2 / 3 := by
      nlinarith [hV_diff (y 0 0), sq_nonneg (y 0 0 - (2 + Real.sqrt 2 / 3))]
    ext i j
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    simpa only [xStarW2_apply] using hy_val
  · rintro rfl
    rw [isPenalizedWassersteinNE_iff]
    refine ⟨hxW2_mem, fun i x_i hxi ↦ ?_⟩
    obtain rfl := Subsingleton.elim i 0
    have hupd_mem : updateDecision xStarW2 0 x_i ∈ jointStrategySet counterexampleX :=
      updateDecision_mem_jointStrategySet hxW2_mem hxi
    rw [hiSup_eq xStarW2 hxW2_mem, hiSup_eq _ hupd_mem, EReal.coe_le_coe_iff,
      updateDecision_self, xStarW2_apply]
    nlinarith [hV_diff (x_i 0), sq_nonneg (x_i 0 - (2 + Real.sqrt 2 / 3))]

/-- **Strict separation of unique equilibria for $p = 2$**: under all standing convexity,
compactness, strong concavity/convexity, differentiability, Lipschitz gradient (Assumptions 7 & 10),
and nominal strong monotonicity (Assumption 11) assumptions (`counterexample_standing_assumptions`),
`xStarLag` is the unique `IsLagrangianDRNE`, `xStarW2` is the unique `IsPenalizedWassersteinNE`
at `p = 2`, and `xStarW2 ≠ xStarLag`. -/
theorem penalizedWassersteinNE_two_ne_lagrangianDRNE :
    (IsStandingStrategySet counterexampleX ∧
      (∀ i, IsCompact (counterexampleSupport i) ∧ Convex ℝ (counterexampleSupport i) ∧
        (∀ k, counterexampleSample i k ∈ counterexampleSupport i)) ∧
      IsStandingCostConcave counterexampleCost counterexampleSupport ∧
      (∀ i x, StrongConcaveOn Set.univ 1 (counterexampleCost i x)) ∧
      (∀ i x ξ, ConvexOn ℝ (counterexampleX i)
        (fun y ↦ counterexampleCost i (updateDecision x i y) ξ)) ∧
      (∀ i x ξ, StrongConvexOn (counterexampleX i) 1
        (fun y ↦ counterexampleCost i (updateDecision x i y) ξ)) ∧
      (∀ i ξ, Differentiable ℝ (fun w : JointDecision 1 1 ↦ counterexampleCost i w ξ)) ∧
      IsCrossGradientLipschitz counterexampleX counterexampleCost counterexampleSupport
        (fun _ ↦ 1) ∧
      IsOwnGradLipschitzInUncertainty counterexampleX counterexampleCost counterexampleSupport
        (fun _ ↦ 1) ∧
      IsNominalStrongMonotone counterexampleX counterexampleCost counterexampleSupport 1) ∧
    (∀ y, IsLagrangianDRNE counterexampleX counterexampleCost (fun u v ↦ ‖u - v‖)
        counterexampleSupport counterexampleSample (fun _ ↦ 1) y ↔ y = xStarLag) ∧
    (∀ y, IsPenalizedWassersteinNE counterexampleX counterexampleCost (fun u v ↦ ‖u - v‖) 2
        counterexampleSupport counterexampleSample (fun _ ↦ 1) y ↔ y = xStarW2) ∧
    xStarW2 ≠ xStarLag := by
  refine ⟨counterexample_standing_assumptions, fun _ ↦ isLagrangianDRNE_counterexample_iff,
    fun _ ↦ isPenalizedWassersteinNE_two_counterexample_iff, ?_⟩
  intro heq
  have hval : xStarW2 0 0 = xStarLag 0 0 := congr_arg (fun z : JointDecision 1 1 ↦ z 0 0) heq
  rw [xStarW2_apply, xStarLag_apply] at hval
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

end CounterexampleP2

end Papers.arxiv_2511_14048
