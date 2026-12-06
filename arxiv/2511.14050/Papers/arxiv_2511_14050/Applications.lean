module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqian Qin, Aviv Gibali, Cuijie Zhang,
   Yuchao Tang, "Nonlinear three-operator splitting algorithms with momentum for monotone
   inclusions", arXiv:2511.14050, https://arxiv.org/abs/2511.14050. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14050.WeightedSetting
public import PaperLib.Optimization.MonotoneOperator.Yosida

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Constrained Optimization and Portfolio Operator Models (Section 4)

Formalization of the monotone inclusion reformulations and operator regularity properties from
Section 4 of *Nonlinear three-operator splitting algorithms with momentum for monotone inclusions*
(`arXiv:2511.14050v1`):

1. **Product Hilbert space monotone operators**: coordinatewise $L^2$-product `opProd` of two
   set-valued operators on `WithLp 2 (H₁ × H₂)` and preservation of monotonicity and maximal
   monotonicity (`IsMaximalMonotone.prod`).
2. **Euclidean cocoercivity bridge**: conversion of Baillon–Haddad gradient Lipschitzness on
   `Set.univ` (`Optimization.baillon_haddad_of_hasGradientAt`) into `IsMetricCocoercive` with
   respect to the identity metric operator `isMetricOperator_id`.
3. **Nonlinear & linear-quadratic constrained optimization**:
   - Monotonicity of the general Lagrangian saddle-point operator `generalSaddleOp` on
     `H × ℝ₊^q` for differentiable convex constraints.
   - Maximal monotonicity of `boxNonnegNormalOp`, monotonicity and `‖D‖`-Lipschitz continuity of
     `skewLinearSaddleOp`, `β⁻¹`-cocoercivity of `leastSquaresGradOp`, and maximal monotonicity of
     `A + B₁` for the symmetric half-splitting `B = B₁ + B₂` (`halfSkewLinearSaddleOp`).
4. **Mean-variance portfolio optimization**:
   - Nonemptiness, closedness, and convexity of the probability simplex `portfolioSimplex`,
     maximal monotonicity of `portfolioNormalOp`, monotonicity and `‖D‖`-Lipschitzness of
     `portfolioSaddleOp`, `β⁻¹`-cocoercivity of `portfolioQuadGradOp` for symmetric positive
     semidefinite covariance operators (and `Matrix.PosSemidef`), and maximal monotonicity of
     `A + B₁` under the half-splitting `portfolioSaddleOp = B₁ + B₂`.

## Source correspondence

- `momentum.tex:1300-1317`: `generalSaddleOp`,
  `generalSaddleOp_isSetMonotone_on_nonneg`.
- `momentum.tex:1318-1337`: `boxNonnegNormalOp`,
  `isMaximalMonotone_boxNonnegNormalOp`, `skewLinearSaddleOp`,
  `isMonotoneOperator_skewLinearSaddleOp`, `isMetricLipschitz_skewLinearSaddleOp`,
  `leastSquaresGradOp`, `isMetricCocoercive_leastSquaresGradOp`,
  `isMetricCocoercive_leastSquaresGradOp_of_ne_zero`, `halfSkewLinearSaddleOp`,
  `isMetricLipschitz_halfSkewLinearSaddleOp`,
  `isMaximalMonotone_boxNonnegNormalOp_add_halfSkewLinearSaddleOp`.
- `momentum.tex:1374-1430`: `portfolioSimplex`,
  `nonempty_portfolioSimplex`, `isClosed_portfolioSimplex`, `convex_portfolioSimplex`,
  `portfolioNormalOp`, `isMaximalMonotone_portfolioNormalOp`, `portfolioSaddleOp`,
  `isMonotoneOperator_portfolioSaddleOp`, `isMetricLipschitz_portfolioSaddleOp`,
  `portfolioQuadGradOp`, `isMetricCocoercive_portfolioQuadGradOp`,
  `isMetricCocoercive_portfolioQuadGradOp_of_ne_zero`, `portfolioSaddleHalfShiftOp`,
  `isMaximalMonotone_portfolioNormalOp_add_halfSkewLinearSaddleOp`.
-/

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2511_14050

open MonotoneOperator

public section

section ProductMonotone

variable {H₁ H₂ : Type*}

/-- Coordinatewise $L^2$-product of two set-valued operators on `WithLp 2 (H₁ × H₂)`. -/
@[nolint defsWithUnderscore, expose]
def opProd (A₁ : H₁ → Set H₁) (A₂ : H₂ → Set H₂) (p : WithLp 2 (H₁ × H₂)) :
    Set (WithLp 2 (H₁ × H₂)) :=
  {w | w.ofLp.1 ∈ A₁ p.ofLp.1 ∧ w.ofLp.2 ∈ A₂ p.ofLp.2}

/-- Definitional unfolding of `opProd`. -/
theorem opProd_def (A₁ : H₁ → Set H₁) (A₂ : H₂ → Set H₂) (p : WithLp 2 (H₁ × H₂)) :
    opProd A₁ A₂ p = {w | w.ofLp.1 ∈ A₁ p.ofLp.1 ∧ w.ofLp.2 ∈ A₂ p.ofLp.2} := rfl

/-- Membership characterization for `opProd`. -/
@[simp, grind =]
theorem mem_opProd_iff {A₁ : H₁ → Set H₁} {A₂ : H₂ → Set H₂} {p w : WithLp 2 (H₁ × H₂)} :
    w ∈ opProd A₁ A₂ p ↔ w.ofLp.1 ∈ A₁ p.ofLp.1 ∧ w.ofLp.2 ∈ A₂ p.ofLp.2 := Iff.rfl

section ProductHilbert

variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

omit [InnerProductSpace ℝ H₁] [InnerProductSpace ℝ H₂] in
/-- Zero-set membership characterization for `opProd`. -/
theorem mem_zeroSet_opProd_iff
    {A₁ : H₁ → Set H₁} {A₂ : H₂ → Set H₂} {p : WithLp 2 (H₁ × H₂)} :
    p ∈ zeroSet (opProd A₁ A₂) ↔ p.ofLp.1 ∈ zeroSet A₁ ∧ p.ofLp.2 ∈ zeroSet A₂ := by
  simp [mem_zeroSet_iff]

/-- The $L^2$-product `opProd A₁ A₂` of two monotone operators is monotone. -/
theorem isSetMonotone_opProd {A₁ : H₁ → Set H₁} {A₂ : H₂ → Set H₂}
    (hA₁ : IsSetMonotone A₁) (hA₂ : IsSetMonotone A₂) :
    IsSetMonotone (opProd A₁ A₂) := by
  intro p q u v hu hv
  rw [WithLp.prod_inner_apply]
  exact add_nonneg (hA₁ hu.1 hv.1) (hA₂ hu.2 hv.2)

/-- The $L^2$-product `opProd A₁ A₂` of two maximally monotone operators is maximally monotone. -/
theorem IsMaximalMonotone.prod {A₁ : H₁ → Set H₁} {A₂ : H₂ → Set H₂}
    (hA₁ : IsMaximalMonotone A₁) (hA₂ : IsMaximalMonotone A₂) :
    IsMaximalMonotone (opProd A₁ A₂) := by
  rw [isMaximalMonotone_iff]
  refine ⟨isSetMonotone_opProd hA₁.isSetMonotone hA₂.isSetMonotone, fun p u h ↦ ?_⟩
  have h1 : u.ofLp.1 ∈ A₁ p.ofLp.1 := by
    refine hA₁.mem_of_monotone fun y₁ v₁ hv₁ ↦ ?_
    by_contra hlt
    push Not at hlt
    by_cases hu2 : u.ofLp.2 ∈ A₂ p.ofLp.2
    · have hnn := h (y := WithLp.toLp 2 (y₁, p.ofLp.2)) (v := WithLp.toLp 2 (v₁, u.ofLp.2))
        ⟨hv₁, hu2⟩
      rw [WithLp.prod_inner_apply] at hnn
      simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, sub_self, inner_zero_left,
        add_zero] at hnn
      exact not_lt_of_ge hnn hlt
    · have hnot2 : ¬ ∀ ⦃y₂ v₂ : H₂⦄, v₂ ∈ A₂ y₂ → 0 ≤ ⟪p.ofLp.2 - y₂, u.ofLp.2 - v₂⟫_ℝ :=
        fun hm ↦ hu2 (hA₂.mem_of_monotone hm)
      push Not at hnot2
      obtain ⟨y₂, v₂, hv₂, hlt₂⟩ := hnot2
      have hnn := h (y := WithLp.toLp 2 (y₁, y₂)) (v := WithLp.toLp 2 (v₁, v₂)) ⟨hv₁, hv₂⟩
      rw [WithLp.prod_inner_apply] at hnn
      simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub] at hnn
      linarith
  have h2 : u.ofLp.2 ∈ A₂ p.ofLp.2 := by
    refine hA₂.mem_of_monotone fun y₂ v₂ hv₂ ↦ ?_
    have hnn := h (y := WithLp.toLp 2 (p.ofLp.1, y₂)) (v := WithLp.toLp 2 (u.ofLp.1, v₂))
      ⟨h1, hv₂⟩
    rw [WithLp.prod_inner_apply] at hnn
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, sub_self, inner_zero_left,
      zero_add] at hnn
    exact hnn
  exact ⟨h1, h2⟩

end ProductHilbert

end ProductMonotone

section IdentityMetricAndCocoercivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The metric norm induced by the identity operator equals the ambient Hilbert norm. -/
@[simp]
theorem metricNorm_id (x : H) : metricNorm (ContinuousLinearMap.id ℝ H) x = ‖x‖ := by
  rw [metricNorm_def, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg x)]

/-- The inverse metric norm induced by the identity operator equals the ambient Hilbert norm. -/
@[simp]
theorem metricNorm_metricInv_id [CompleteSpace H] (x : H) :
    metricNorm (metricInv (isMetricOperator_id (H := H))) x = ‖x‖ := by
  have hx : metricInv (isMetricOperator_id (H := H)) x = x := by
    simpa using metricInv_apply (hS := isMetricOperator_id) x
  rw [← metricNorm_apply_metricInv (hS := isMetricOperator_id) x, hx, metricNorm_id]

/-- **Baillon–Haddad cocoercivity bridge**: if $f : H \to \mathbb{R}$ is convex on `Set.univ`,
differentiable everywhere with gradient $g$, and $g$ is $\beta$-Lipschitz ($\beta > 0$), then $g$
is $\beta^{-1}$-cocoercive with respect to the identity metric operator. -/
theorem isMetricCocoercive_id_of_hasGradientAt [CompleteSpace H]
    {f : H → ℝ} {g : H → H} {β : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ x : H, HasGradientAt f (g x) x)
    (hβ : 0 < β) (hlip : ∀ x y : H, ‖g x - g y‖ ≤ β * ‖x - y‖) :
    IsMetricCocoercive (isMetricOperator_id (H := H)) β g := by
  intro x y
  have hM : LipschitzWith ⟨β, hβ.le⟩ g := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact hlip u v
  have hbh : ‖g x - g y‖ ^ 2 ≤ β * ⟪g x - g y, x - y⟫_ℝ :=
    PaperLib.Optimization.FirstOrder.baillon_haddad_of_hasGradientAt hf hg hM y x
  rw [metricNorm_metricInv_id]
  exact (inv_mul_le_iff₀ hβ).mpr hbh

private lemma norm_sq_prodLp {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (p : WithLp 2 (E₁ × E₂)) :
    ‖p‖ ^ 2 = ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

private lemma norm_adjoint_eq {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (D : E₁ →L[ℝ] E₂) :
    ‖D.adjoint‖ = ‖D‖ :=
  LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint D

end IdentityMetricAndCocoercivity

section ConstrainedOptimizationModel

/-- General Lagrangian saddle-point operator (Eq. (65), `momentum.tex:1316`)
$B(x, u) = \bigl(\sum_{i=1}^q u_i \nabla g_i(x), (-g_1(x), \dots, -g_q(x))\bigr)$ on
$\mathcal{H} \times \mathbb{R}^q$. -/
@[nolint defsWithUnderscore, expose]
def generalSaddleOp {H : Type*} [AddCommMonoid H] [Module ℝ H] {q : ℕ}
    (g : Fin q → H → ℝ) (gradG : Fin q → H → H)
    (p : WithLp 2 (H × EuclideanSpace ℝ (Fin q))) :
    WithLp 2 (H × EuclideanSpace ℝ (Fin q)) :=
  WithLp.toLp 2 (∑ i, p.ofLp.2 i • gradG i p.ofLp.1, WithLp.toLp 2 fun i ↦ -g i p.ofLp.1)

/-- Definitional unfolding of `generalSaddleOp`. -/
theorem generalSaddleOp_def {H : Type*} [AddCommMonoid H] [Module ℝ H] {q : ℕ}
    (g : Fin q → H → ℝ) (gradG : Fin q → H → H)
    (p : WithLp 2 (H × EuclideanSpace ℝ (Fin q))) :
    generalSaddleOp g gradG p =
      WithLp.toLp 2 (∑ i, p.ofLp.2 i • gradG i p.ofLp.1, WithLp.toLp 2 fun i ↦ -g i p.ofLp.1) :=
  rfl

/-- Evaluation formula for `generalSaddleOp`. -/
@[simp, grind =]
theorem generalSaddleOp_apply {H : Type*} [AddCommMonoid H] [Module ℝ H] {q : ℕ}
    (g : Fin q → H → ℝ) (gradG : Fin q → H → H)
    (p : WithLp 2 (H × EuclideanSpace ℝ (Fin q))) :
    generalSaddleOp g gradG p =
      WithLp.toLp 2 (∑ i, p.ofLp.2 i • gradG i p.ofLp.1, WithLp.toLp 2 fun i ↦ -g i p.ofLp.1) :=
  rfl

/-- Monotonicity of `generalSaddleOp` on the dual nonnegativity region
$\{(x, u) \in \mathcal{H} \times \mathbb{R}^q \mid u_i \ge 0 \ \forall i\}$ when each constraint
$g_i$ is convex on `Set.univ` with gradient $\nabla g_i$. -/
theorem generalSaddleOp_isSetMonotone_on_nonneg {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {q : ℕ}
    {g : Fin q → H → ℝ} {gradG : Fin q → H → H}
    (hg_conv : ∀ i : Fin q, ConvexOn ℝ Set.univ (g i))
    (hg_grad : ∀ (i : Fin q) (x : H), HasGradientAt (g i) (gradG i x) x) :
    ∀ ⦃p₁ p₂ : WithLp 2 (H × EuclideanSpace ℝ (Fin q))⦄,
      p₁ ∈ {p | ∀ i, 0 ≤ p.ofLp.2 i} →
      p₂ ∈ {p | ∀ i, 0 ≤ p.ofLp.2 i} →
      0 ≤ ⟪p₁ - p₂, generalSaddleOp g gradG p₁ - generalSaddleOp g gradG p₂⟫_ℝ := by
  intro p₁ p₂ hu₁ hu₂
  set x₁ := p₁.ofLp.1
  set u₁ := p₁.ofLp.2
  set x₂ := p₂.ofLp.1
  set u₂ := p₂.ofLp.2
  have hsub1 : (generalSaddleOp g gradG p₁ - generalSaddleOp g gradG p₂).ofLp.1 =
      ∑ i : Fin q, (u₁ i • gradG i x₁ - u₂ i • gradG i x₂) := by
    simp [x₁, u₁, x₂, u₂, Finset.sum_sub_distrib]
  have hsub2 : ∀ i : Fin q,
      (generalSaddleOp g gradG p₁ - generalSaddleOp g gradG p₂).ofLp.2 i =
        g i x₂ - g i x₁ := by
    intro i
    simp only [generalSaddleOp_apply, WithLp.ofLp_sub, Prod.snd_sub, PiLp.sub_apply]
    ring
  rw [WithLp.prod_inner_apply, hsub1, PiLp.inner_apply, inner_sum, ← Finset.sum_add_distrib]
  change 0 ≤ ∑ i : Fin q,
      (⟪x₁ - x₂, u₁ i • gradG i x₁ - u₂ i • gradG i x₂⟫_ℝ +
        ⟪(u₁ - u₂) i, (generalSaddleOp g gradG p₁ - generalSaddleOp g gradG p₂).ofLp.2 i⟫_ℝ)
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hconv1 : g i x₁ + ⟪gradG i x₁, x₂ - x₁⟫_ℝ ≤ g i x₂ :=
    (PaperLib.Optimization.FirstOrder.convexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun z _ ↦ hg_grad i z)).mp (hg_conv i) x₁ (mem_univ x₁) x₂ (mem_univ x₂)
  have hconv2 : g i x₂ + ⟪gradG i x₂, x₁ - x₂⟫_ℝ ≤ g i x₁ :=
    (PaperLib.Optimization.FirstOrder.convexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun z _ ↦ hg_grad i z)).mp (hg_conv i) x₂ (mem_univ x₂) x₁ (mem_univ x₁)
  have h1 : 0 ≤ g i x₂ - g i x₁ - ⟪gradG i x₁, x₂ - x₁⟫_ℝ := by linarith
  have h2 : 0 ≤ g i x₁ - g i x₂ - ⟪gradG i x₂, x₁ - x₂⟫_ℝ := by linarith
  have hinner_x : ⟪x₁ - x₂, u₁ i • gradG i x₁ - u₂ i • gradG i x₂⟫_ℝ =
      u₁ i * (-⟪gradG i x₁, x₂ - x₁⟫_ℝ) + u₂ i * (-⟪gradG i x₂, x₁ - x₂⟫_ℝ) := by
    rw [inner_sub_right, inner_smul_right, inner_smul_right,
      real_inner_comm (gradG i x₁) (x₁ - x₂), real_inner_comm (gradG i x₂) (x₁ - x₂),
      show x₁ - x₂ = -(x₂ - x₁) by abel, inner_neg_right]
    ring
  have hinner_u : ⟪(u₁ - u₂) i,
      (generalSaddleOp g gradG p₁ - generalSaddleOp g gradG p₂).ofLp.2 i⟫_ℝ =
      u₁ i * (g i x₂ - g i x₁) + u₂ i * (g i x₁ - g i x₂) := by
    rw [PiLp.sub_apply, hsub2 i, RCLike.inner_apply, conj_trivial]
    ring
  have hterm :
      ⟪x₁ - x₂, u₁ i • gradG i x₁ - u₂ i • gradG i x₂⟫_ℝ +
        ⟪(u₁ - u₂) i, (generalSaddleOp g gradG p₁ - generalSaddleOp g gradG p₂).ofLp.2 i⟫_ℝ =
      u₁ i * (g i x₂ - g i x₁ - ⟪gradG i x₁, x₂ - x₁⟫_ℝ) +
        u₂ i * (g i x₁ - g i x₂ - ⟪gradG i x₂, x₁ - x₂⟫_ℝ) := by
    rw [hinner_x, hinner_u]
    ring
  rw [hterm]
  exact add_nonneg (mul_nonneg (hu₁ i) h1) (mul_nonneg (hu₂ i) h2)

/-- The unit box $[0, 1]^N \subset \mathbb{R}^N$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def unitBox (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- The nonnegative orthant $\mathbb{R}_+^q \subset \mathbb{R}^q$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def nonnegOrthant (q : ℕ) : Set (EuclideanSpace ℝ (Fin q)) :=
  {u | ∀ j, 0 ≤ u j}

/-- Nonemptiness of the unit box $[0, 1]^N$. -/
theorem nonempty_unitBox (N : ℕ) : (unitBox N).Nonempty :=
  ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

/-- Closedness of the unit box $[0, 1]^N$. -/
theorem isClosed_unitBox (N : ℕ) : IsClosed (unitBox N) := by
  have heq : unitBox N = ⋂ i : Fin N, {x : EuclideanSpace ℝ (Fin N) | x i ∈ Icc (0 : ℝ) 1} := by
    ext x
    simp [unitBox]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

/-- Convexity of the unit box $[0, 1]^N$. -/
theorem convex_unitBox (N : ℕ) : Convex ℝ (unitBox N) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha (hx i).1) (mul_nonneg hb (hy i).1), ?_⟩
  calc a * x i + b * y i ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha) (mul_le_mul_of_nonneg_left (hy i).2 hb)
    _ = 1 := by linarith

/-- Nonemptiness of the nonnegative orthant $\mathbb{R}_+^q$. -/
theorem nonempty_nonnegOrthant (q : ℕ) : (nonnegOrthant q).Nonempty :=
  ⟨0, fun _ ↦ le_rfl⟩

/-- Closedness of the nonnegative orthant $\mathbb{R}_+^q$. -/
theorem isClosed_nonnegOrthant (q : ℕ) : IsClosed (nonnegOrthant q) := by
  have heq : nonnegOrthant q = ⋂ j : Fin q, {u : EuclideanSpace ℝ (Fin q) | u j ∈ Ici (0 : ℝ)} := by
    ext u
    simp [nonnegOrthant]
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_Ici.preimage (PiLp.continuous_apply 2 _ j)

/-- Convexity of the nonnegative orthant $\mathbb{R}_+^q$. -/
theorem convex_nonnegOrthant (q : ℕ) : Convex ℝ (nonnegOrthant q) := by
  intro u hu v hv a b ha hb _ j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hu j)) (mul_nonneg hb (hv j))

/-- Product normal-cone operator $A(x, u) = N_{[0, 1]^N}(x) \times N_{\mathbb{R}_+^q}(u)$ from
Section 4.1 (`momentum.tex:1322`). -/
@[nolint defsWithUnderscore, expose]
noncomputable def boxNonnegNormalOp (N q : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin q))) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin q))) :=
  opProd
    (VariationalAnalysis.convexNormalCone {x : EuclideanSpace ℝ (Fin N) | ∀ i, 0 ≤ x i ∧ x i ≤ 1})
    (VariationalAnalysis.convexNormalCone {u : EuclideanSpace ℝ (Fin q) | ∀ j, 0 ≤ u j}) p

/-- Definitional unfolding of `boxNonnegNormalOp`. -/
theorem boxNonnegNormalOp_def (N q : ℕ) :
    boxNonnegNormalOp N q =
      opProd (VariationalAnalysis.convexNormalCone (unitBox N))
        (VariationalAnalysis.convexNormalCone (nonnegOrthant q)) := rfl

/-- Maximal monotonicity of $A(x, u) = N_{[0, 1]^N}(x) \times N_{\mathbb{R}_+^q}(u)$. -/
theorem isMaximalMonotone_boxNonnegNormalOp (N q : ℕ) :
    IsMaximalMonotone (boxNonnegNormalOp N q) :=
  IsMaximalMonotone.prod
    (isMaximalMonotone_convexNormalCone (nonempty_unitBox N) (isClosed_unitBox N)
      (convex_unitBox N))
    (isMaximalMonotone_convexNormalCone (nonempty_nonnegOrthant q) (isClosed_nonnegOrthant q)
      (convex_nonnegOrthant q))

/-- Continuous linear map realizing the skew-symmetric saddle operator
$(x, u) \mapsto (D^* u, -D x)$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def skewLinearSaddleCLM {N q : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin q)) :
    WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin q)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin q)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin q))).symm.toContinuousLinearMap.comp
    ((D.adjoint.comp (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin q)))).prod
      (-(D.comp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin q))))))

/-- Skew-symmetric linear saddle operator $B(x, u) = (D^* u, -D x)$ (`momentum.tex:1323`). -/
@[nolint defsWithUnderscore, expose]
noncomputable def skewLinearSaddleOp {N q : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (p : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin q))) :
    WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin q)) :=
  WithLp.toLp 2 (D.adjoint p.ofLp.2, -D p.ofLp.1)

/-- Definitional unfolding of `skewLinearSaddleOp`. -/
theorem skewLinearSaddleOp_def {N q : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (p : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin q))) :
    skewLinearSaddleOp D p = WithLp.toLp 2 (D.adjoint p.ofLp.2, -D p.ofLp.1) := rfl

/-- Evaluation formula for `skewLinearSaddleOp`. -/
@[simp, grind =]
theorem skewLinearSaddleOp_apply {N q : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (p : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin q))) :
    skewLinearSaddleOp D p = WithLp.toLp 2 (D.adjoint p.ofLp.2, -D p.ofLp.1) := rfl

private lemma skewLinearSaddleCLM_apply {N q : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (p : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin q))) :
    skewLinearSaddleCLM D p = skewLinearSaddleOp D p := rfl

private lemma inner_skewLinearSaddleOp_self {N q : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (p : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin q))) :
    ⟪p, skewLinearSaddleOp D p⟫_ℝ = 0 := by
  rw [WithLp.prod_inner_apply]
  simp only [skewLinearSaddleOp_apply, WithLp.ofLp_toLp, inner_neg_right,
    ContinuousLinearMap.adjoint_inner_right, real_inner_comm (D p.ofLp.1) p.ofLp.2,
    add_neg_cancel]

private lemma norm_skewLinearSaddleOp_le {N q : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (p : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin q))) :
    ‖skewLinearSaddleOp D p‖ ≤ ‖D‖ * ‖p‖ := by
  have hsq : ‖skewLinearSaddleOp D p‖ ^ 2 ≤ (‖D‖ * ‖p‖) ^ 2 := by
    rw [norm_sq_prodLp (skewLinearSaddleOp D p), mul_pow, norm_sq_prodLp p]
    simp only [skewLinearSaddleOp_apply, WithLp.ofLp_toLp, norm_neg]
    have h1 : ‖D.adjoint p.ofLp.2‖ ≤ ‖D‖ * ‖p.ofLp.2‖ := by
      calc ‖D.adjoint p.ofLp.2‖ ≤ ‖D.adjoint‖ * ‖p.ofLp.2‖ := D.adjoint.le_opNorm _
        _ = ‖D‖ * ‖p.ofLp.2‖ := by rw [norm_adjoint_eq]
    have h2 : ‖D p.ofLp.1‖ ≤ ‖D‖ * ‖p.ofLp.1‖ := D.le_opNorm _
    have h1sq : ‖D.adjoint p.ofLp.2‖ ^ 2 ≤ (‖D‖ * ‖p.ofLp.2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h2sq : ‖D p.ofLp.1‖ ^ 2 ≤ (‖D‖ * ‖p.ofLp.1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith
  have hrhs : 0 ≤ ‖D‖ * ‖p‖ := mul_nonneg (norm_nonneg D) (norm_nonneg p)
  calc ‖skewLinearSaddleOp D p‖ = Real.sqrt (‖skewLinearSaddleOp D p‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((‖D‖ * ‖p‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ‖D‖ * ‖p‖ := Real.sqrt_sq hrhs

/-- Monotonicity of $B(x, u) = (D^* u, -D x)$. -/
theorem isMonotoneOperator_skewLinearSaddleOp {N q : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin q)) :
    IsMonotoneOperator (skewLinearSaddleOp D) := by
  intro p₁ p₂
  have hdiff : skewLinearSaddleOp D p₁ - skewLinearSaddleOp D p₂ =
      skewLinearSaddleOp D (p₁ - p₂) := by
    rw [← skewLinearSaddleCLM_apply, ← skewLinearSaddleCLM_apply, ← skewLinearSaddleCLM_apply,
      map_sub]
  rw [hdiff, real_inner_comm, inner_skewLinearSaddleOp_self]

/-- $B(x, u) = (D^* u, -D x)$ is $\|D\|$-Lipschitz continuous with respect to
`isMetricOperator_id` (`momentum.tex:1327`). -/
theorem isMetricLipschitz_skewLinearSaddleOp {N q : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin q)) :
    IsMetricLipschitz isMetricOperator_id ‖D‖ (skewLinearSaddleOp D) := by
  intro p₁ p₂
  have hdiff : skewLinearSaddleOp D p₁ - skewLinearSaddleOp D p₂ =
      skewLinearSaddleOp D (p₁ - p₂) := by
    rw [← skewLinearSaddleCLM_apply, ← skewLinearSaddleCLM_apply, ← skewLinearSaddleCLM_apply,
      map_sub]
  rw [metricNorm_metricInv_id, metricNorm_id, hdiff]
  exact norm_skewLinearSaddleOp_le D (p₁ - p₂)

/-- Least-squares gradient operator $C(x, u) = (G^*(G x - b), 0)$ (`momentum.tex:1324`). -/
@[nolint defsWithUnderscore, expose]
noncomputable def leastSquaresGradOp {N q m : ℕ}
    (G : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m))
    (p : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin q))) :
    WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin q)) :=
  WithLp.toLp 2 (G.adjoint (G p.ofLp.1 - b), 0)

/-- Definitional unfolding of `leastSquaresGradOp`. -/
theorem leastSquaresGradOp_def {N q m : ℕ}
    (G : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m))
    (p : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin q))) :
    leastSquaresGradOp G b p = WithLp.toLp 2 (G.adjoint (G p.ofLp.1 - b), 0) := rfl

/-- Evaluation formula for `leastSquaresGradOp`. -/
@[simp, grind =]
theorem leastSquaresGradOp_apply {N q m : ℕ}
    (G : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m))
    (p : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin q))) :
    leastSquaresGradOp G b p = WithLp.toLp 2 (G.adjoint (G p.ofLp.1 - b), 0) := rfl

private lemma leastSquaresGradOp_cocoercive_sq {N q m : ℕ}
    (G : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m))
    (p₁ p₂ : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin q))) :
    ‖leastSquaresGradOp G b p₁ - leastSquaresGradOp G b p₂‖ ^ 2 ≤
      ‖G‖ ^ 2 * ⟪leastSquaresGradOp G b p₁ - leastSquaresGradOp G b p₂, p₁ - p₂⟫_ℝ := by
  have hdiff1 : (leastSquaresGradOp G b p₁ - leastSquaresGradOp G b p₂).ofLp.1 =
      G.adjoint (G (p₁.ofLp.1 - p₂.ofLp.1)) := by
    simp only [leastSquaresGradOp_apply, WithLp.ofLp_sub, Prod.fst_sub, ← map_sub]
    congr 1
    calc G p₁.ofLp.1 - b - (G p₂.ofLp.1 - b) = G p₁.ofLp.1 - G p₂.ofLp.1 := by abel
      _ = G (p₁.ofLp.1 - p₂.ofLp.1) := (map_sub G _ _).symm
  have hdiff2 : (leastSquaresGradOp G b p₁ - leastSquaresGradOp G b p₂).ofLp.2 = 0 := by
    simp
  have hnorm_sq : ‖leastSquaresGradOp G b p₁ - leastSquaresGradOp G b p₂‖ ^ 2 ≤
      ‖G‖ ^ 2 * ‖G (p₁.ofLp.1 - p₂.ofLp.1)‖ ^ 2 := by
    rw [norm_sq_prodLp, hdiff1, hdiff2, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    have h1 : ‖G.adjoint (G (p₁.ofLp.1 - p₂.ofLp.1))‖ ≤ ‖G‖ * ‖G (p₁.ofLp.1 - p₂.ofLp.1)‖ := by
      calc ‖G.adjoint (G (p₁.ofLp.1 - p₂.ofLp.1))‖
          ≤ ‖G.adjoint‖ * ‖G (p₁.ofLp.1 - p₂.ofLp.1)‖ := G.adjoint.le_opNorm _
        _ = ‖G‖ * ‖G (p₁.ofLp.1 - p₂.ofLp.1)‖ := by rw [norm_adjoint_eq]
    calc ‖G.adjoint (G (p₁.ofLp.1 - p₂.ofLp.1))‖ ^ 2
        ≤ (‖G‖ * ‖G (p₁.ofLp.1 - p₂.ofLp.1)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = ‖G‖ ^ 2 * ‖G (p₁.ofLp.1 - p₂.ofLp.1)‖ ^ 2 := by ring
  have hinner : ⟪leastSquaresGradOp G b p₁ - leastSquaresGradOp G b p₂, p₁ - p₂⟫_ℝ =
      ‖G (p₁.ofLp.1 - p₂.ofLp.1)‖ ^ 2 := by
    rw [WithLp.prod_inner_apply, hdiff1, hdiff2, inner_zero_left, add_zero]
    simp only [WithLp.ofLp_sub, Prod.fst_sub]
    rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  rw [hinner]
  exact hnorm_sq

/-- $C(x, u) = (G^*(G x - b), 0)$ is $\beta^{-1}$-cocoercive with respect to `isMetricOperator_id`
for $\beta = \max(\|G\|^2, 1)$ (unconditionally valid even when $G = 0$). -/
theorem isMetricCocoercive_leastSquaresGradOp {N q m : ℕ}
    (G : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) :
    IsMetricCocoercive isMetricOperator_id (max (‖G‖ ^ 2) 1) (leastSquaresGradOp (q := q) G b) := by
  intro p₁ p₂
  have hβ : 0 < max (‖G‖ ^ 2) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hinner_nn : 0 ≤ ⟪leastSquaresGradOp G b p₁ - leastSquaresGradOp G b p₂, p₁ - p₂⟫_ℝ := by
    have hsq := leastSquaresGradOp_cocoercive_sq G b p₁ p₂
    by_cases hG : ‖G‖ ^ 2 = 0
    · rw [WithLp.prod_inner_apply]
      simp only [leastSquaresGradOp_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
        sub_self, inner_zero_left, add_zero]
      have hG0 : G = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hG)
      simp [hG0]
    · have hGpos : 0 < ‖G‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hG)
      nlinarith [sq_nonneg ‖leastSquaresGradOp G b p₁ - leastSquaresGradOp G b p₂‖]
  have hbound : ‖leastSquaresGradOp G b p₁ - leastSquaresGradOp G b p₂‖ ^ 2 ≤
      max (‖G‖ ^ 2) 1 * ⟪leastSquaresGradOp G b p₁ - leastSquaresGradOp G b p₂, p₁ - p₂⟫_ℝ :=
    (leastSquaresGradOp_cocoercive_sq G b p₁ p₂).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hinner_nn)
  rw [metricNorm_metricInv_id]
  exact (inv_mul_le_iff₀ hβ).mpr hbound

/-- When $G \ne 0$, $C(x, u) = (G^*(G x - b), 0)$ is $\|G\|^{-2}$-cocoercive with respect to
`isMetricOperator_id` (`momentum.tex:1327`). -/
theorem isMetricCocoercive_leastSquaresGradOp_of_ne_zero {N q m : ℕ}
    {G : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin m)} (hG : G ≠ 0)
    (b : EuclideanSpace ℝ (Fin m)) :
    IsMetricCocoercive isMetricOperator_id (‖G‖ ^ 2) (leastSquaresGradOp (q := q) G b) := by
  intro p₁ p₂
  have hβ : 0 < ‖G‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hG)
  rw [metricNorm_metricInv_id]
  exact (inv_mul_le_iff₀ hβ).mpr (leastSquaresGradOp_cocoercive_sq G b p₁ p₂)

/-- Half-scaled skew-symmetric saddle operator $B_1(x, u) = B_2(x, u) = (\frac{1}{2} D^* u,
-\frac{1}{2} D x)$ from the four-operator decomposition (Eq. (66), `momentum.tex:1333`). -/
@[nolint defsWithUnderscore, expose]
noncomputable def halfSkewLinearSaddleOp {N q : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (p : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin q))) :
    WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin q)) :=
  (1 / 2 : ℝ) • skewLinearSaddleOp D p

/-- Definitional unfolding of `halfSkewLinearSaddleOp`. -/
theorem halfSkewLinearSaddleOp_def {N q : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (p : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin q))) :
    halfSkewLinearSaddleOp D p = (1 / 2 : ℝ) • skewLinearSaddleOp D p := rfl

/-- Evaluation formula for `halfSkewLinearSaddleOp`. -/
@[simp, grind =]
theorem halfSkewLinearSaddleOp_apply {N q : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (p : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin q))) :
    halfSkewLinearSaddleOp D p = (1 / 2 : ℝ) • skewLinearSaddleOp D p := rfl

/-- Additive splitting $B = B_1 + B_2$ (Eq. (66), `momentum.tex:1329`). -/
theorem skewLinearSaddleOp_eq_half_add_half {N q : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (p : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin q))) :
    skewLinearSaddleOp D p = halfSkewLinearSaddleOp D p + halfSkewLinearSaddleOp D p := by
  simp only [halfSkewLinearSaddleOp_apply, ← add_smul]
  norm_num

/-- Monotonicity of $B_1 = B_2 = \frac{1}{2} B$. -/
theorem isMonotoneOperator_halfSkewLinearSaddleOp {N q : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin q)) :
    IsMonotoneOperator (halfSkewLinearSaddleOp D) := by
  intro p₁ p₂
  simp only [halfSkewLinearSaddleOp_apply, ← smul_sub, inner_smul_left, RCLike.conj_to_real]
  exact mul_nonneg (by norm_num) (isMonotoneOperator_skewLinearSaddleOp D p₁ p₂)

/-- $B_1 = B_2 = \frac{1}{2} B$ is $(\|D\| / 2)$-Lipschitz continuous with respect to
`isMetricOperator_id` (`momentum.tex:1337`). -/
theorem isMetricLipschitz_halfSkewLinearSaddleOp {N q : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin q)) :
    IsMetricLipschitz isMetricOperator_id (‖D‖ / 2) (halfSkewLinearSaddleOp D) := by
  intro p₁ p₂
  simp only [halfSkewLinearSaddleOp_apply, ← smul_sub, metricNorm_smul]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2 : ℝ) * metricNorm (metricInv isMetricOperator_id)
        (skewLinearSaddleOp D p₁ - skewLinearSaddleOp D p₂)
      ≤ (1 / 2 : ℝ) * (‖D‖ * metricNorm (ContinuousLinearMap.id ℝ _) (p₁ - p₂)) :=
        mul_le_mul_of_nonneg_left (isMetricLipschitz_skewLinearSaddleOp D p₁ p₂) (by norm_num)
    _ = (‖D‖ / 2) * metricNorm (ContinuousLinearMap.id ℝ _) (p₁ - p₂) := by ring

/-- Maximal monotonicity of $A + B_1$ for the box-constrained saddle-point problem
(`momentum.tex:1337`). -/
theorem isMaximalMonotone_boxNonnegNormalOp_add_halfSkewLinearSaddleOp (N q : ℕ)
    (D : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin q)) :
    IsMaximalMonotone (opAdd (boxNonnegNormalOp N q) (ofFun (halfSkewLinearSaddleOp D))) := by
  refine (isMaximalMonotone_boxNonnegNormalOp N q).add_continuousLinearMap
    (S := (1 / 2 : ℝ) • skewLinearSaddleCLM D) fun p ↦ ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, skewLinearSaddleCLM_apply, inner_smul_right,
    inner_skewLinearSaddleOp_self, mul_zero, le_rfl]

/-- Equivalence of the zero sets for the three-operator formulation $A + B + C$ and the
four-operator split formulation $(A + B_1) + B_2 + C$ in Section 4.1. -/
theorem zeroSet_boxLeastSquares_split_eq {N q m : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (G : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) :
    zeroSet (opAdd (boxNonnegNormalOp N q)
      (ofFun fun p ↦ skewLinearSaddleOp D p + leastSquaresGradOp G b p)) =
    zeroSet (opAdd (opAdd (boxNonnegNormalOp N q) (ofFun (halfSkewLinearSaddleOp D)))
      (ofFun fun p ↦ halfSkewLinearSaddleOp D p + leastSquaresGradOp G b p)) := by
  ext p
  simp only [mem_zeroSet_iff, mem_opAdd_iff, mem_ofFun_iff, exists_eq_left,
    skewLinearSaddleOp_eq_half_add_half, add_assoc]
  constructor
  · rintro ⟨a, ha, heq⟩
    exact ⟨a + halfSkewLinearSaddleOp D p, ⟨a, ha, rfl⟩, by rw [← heq]; abel⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, heq⟩
    exact ⟨a, ha, by rw [← heq]; abel⟩

/-- Standing three-operator assumptions (`ThreeOperatorAssumption`) for the unsplit
box-constrained least-squares problem (Eq. (65), `momentum.tex:1322`). -/
theorem threeOperatorAssumption_boxLeastSquares {N q m : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (G : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m))
    (hzer : (zeroSet (opAdd (boxNonnegNormalOp N q)
      (ofFun fun p ↦ skewLinearSaddleOp D p + leastSquaresGradOp G b p))).Nonempty) :
    ThreeOperatorAssumption isMetricOperator_id (boxNonnegNormalOp N q)
      (skewLinearSaddleOp D) (leastSquaresGradOp G b) ‖D‖ (max (‖G‖ ^ 2) 1) where
  maximalMonotone_A := isMaximalMonotone_boxNonnegNormalOp N q
  monotone_B := isMonotoneOperator_skewLinearSaddleOp D
  mu_nonneg := norm_nonneg D
  lipschitz_B := isMetricLipschitz_skewLinearSaddleOp D
  beta_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  cocoercive_C := isMetricCocoercive_leastSquaresGradOp G b
  nonempty_zer := hzer

/-- Standing three-operator assumptions (`ThreeOperatorAssumption`) for the four-operator split
$(A + B_1) + B_2 + C$ (Eq. (66), `momentum.tex:1330`). -/
theorem threeOperatorAssumption_boxLeastSquares_split {N q m : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (G : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m))
    (hzer : (zeroSet (opAdd (boxNonnegNormalOp N q)
      (ofFun fun p ↦ skewLinearSaddleOp D p + leastSquaresGradOp G b p))).Nonempty) :
    ThreeOperatorAssumption isMetricOperator_id
      (opAdd (boxNonnegNormalOp N q) (ofFun (halfSkewLinearSaddleOp D)))
      (halfSkewLinearSaddleOp D) (leastSquaresGradOp G b) (‖D‖ / 2) (max (‖G‖ ^ 2) 1) where
  maximalMonotone_A := isMaximalMonotone_boxNonnegNormalOp_add_halfSkewLinearSaddleOp N q D
  monotone_B := isMonotoneOperator_halfSkewLinearSaddleOp D
  mu_nonneg := div_nonneg (norm_nonneg D) (by norm_num)
  lipschitz_B := isMetricLipschitz_halfSkewLinearSaddleOp D
  beta_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  cocoercive_C := isMetricCocoercive_leastSquaresGradOp G b
  nonempty_zer := (zeroSet_boxLeastSquares_split_eq D G b) ▸ hzer

end ConstrainedOptimizationModel

section PortfolioOptimizationModel

/-- The probability simplex
$C_2 = \{x \in \mathbb{R}^n \mid \sum_{i=1}^n x_i = 1,\ 0 \le x_i \le 1\}$
for the portfolio optimization problem (Eq. (67), `momentum.tex:1412`). -/
@[nolint defsWithUnderscore, expose]
noncomputable def portfolioSimplex (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∑ i, x i = 1) ∧ ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- Definitional unfolding of `portfolioSimplex`. -/
theorem portfolioSimplex_def (n : ℕ) :
    portfolioSimplex n = {x | (∑ i, x i = 1) ∧ ∀ i, 0 ≤ x i ∧ x i ≤ 1} := rfl

/-- Membership characterization for `portfolioSimplex`. -/
@[simp, grind =]
theorem mem_portfolioSimplex_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ portfolioSimplex n ↔ (∑ i, x i = 1) ∧ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := Iff.rfl

/-- Nonemptiness of the probability simplex `portfolioSimplex n` for $n > 0$ (witnessed by the
uniform portfolio $x_i = 1/n$). -/
theorem nonempty_portfolioSimplex {n : ℕ} (hn : 0 < n) : (portfolioSimplex n).Nonempty := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨WithLp.toLp 2 fun _ : Fin n ↦ (1 / (n : ℝ)), ?_, fun i ↦ ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  · refine ⟨div_nonneg zero_le_one hn_pos.le, ?_⟩
    exact (div_le_one hn_pos).mpr hn_ge_one

/-- Closedness of the probability simplex `portfolioSimplex n`. -/
theorem isClosed_portfolioSimplex (n : ℕ) : IsClosed (portfolioSimplex n) := by
  have heq : portfolioSimplex n =
      {x : EuclideanSpace ℝ (Fin n) | ∑ i, x i = 1} ∩ unitBox n := by
    ext x
    simp [portfolioSimplex, unitBox]
  rw [heq]
  refine IsClosed.inter ?_ (isClosed_unitBox n)
  have hsum_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, x i) := by
    classical
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (PiLp.continuous_apply 2 _ a).add ih
  exact isClosed_eq hsum_cont continuous_const

/-- Convexity of the probability simplex `portfolioSimplex n`. -/
theorem convex_portfolioSimplex (n : ℕ) : Convex ℝ (portfolioSimplex n) := by
  have heq : portfolioSimplex n =
      {x : EuclideanSpace ℝ (Fin n) | ∑ i, x i = 1} ∩ unitBox n := by
    ext x
    simp [portfolioSimplex, unitBox]
  rw [heq]
  refine Convex.inter ?_ (convex_unitBox n)
  intro x hx y hy a b _ _ hab
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  calc ∑ i : Fin n, (a * x i + b * y i)
      = a * ∑ i : Fin n, x i + b * ∑ i : Fin n, y i := by
          simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ = a * 1 + b * 1 := by rw [hx, hy]
    _ = 1 := by linarith

/-- Product normal-cone operator $A(x, u) = N_{C_2}(x) \times N_{\mathbb{R}_+^4}(u)$ for the
portfolio optimization problem (`momentum.tex:1424`). -/
@[nolint defsWithUnderscore, expose]
noncomputable def portfolioNormalOp (n : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 4))) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 4))) :=
  opProd (VariationalAnalysis.convexNormalCone (portfolioSimplex n))
    (VariationalAnalysis.convexNormalCone {u : EuclideanSpace ℝ (Fin 4) | ∀ j, 0 ≤ u j}) p

/-- Definitional unfolding of `portfolioNormalOp`. -/
theorem portfolioNormalOp_def (n : ℕ) :
    portfolioNormalOp n =
      opProd (VariationalAnalysis.convexNormalCone (portfolioSimplex n))
        (VariationalAnalysis.convexNormalCone (nonnegOrthant 4)) := rfl

/-- Maximal monotonicity of $A(x, u) = N_{C_2}(x) \times N_{\mathbb{R}_+^4}(u)$ for $n > 0$. -/
theorem isMaximalMonotone_portfolioNormalOp {n : ℕ} (hn : 0 < n) :
    IsMaximalMonotone (portfolioNormalOp n) :=
  IsMaximalMonotone.prod
    (isMaximalMonotone_convexNormalCone (nonempty_portfolioSimplex hn)
      (isClosed_portfolioSimplex n) (convex_portfolioSimplex n))
    (isMaximalMonotone_convexNormalCone (nonempty_nonnegOrthant 4)
      (isClosed_nonnegOrthant 4) (convex_nonnegOrthant 4))

/-- Affine saddle operator $B(x, u) = (D^* u, -D x - b)$ for the portfolio problem
(`momentum.tex:1425`). -/
@[nolint defsWithUnderscore, expose]
noncomputable def portfolioSaddleOp {n : ℕ}
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (b : EuclideanSpace ℝ (Fin 4))
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 4))) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 4)) :=
  WithLp.toLp 2 (D.adjoint p.ofLp.2, -D p.ofLp.1 - b)

/-- Definitional unfolding of `portfolioSaddleOp`. -/
theorem portfolioSaddleOp_def {n : ℕ}
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (b : EuclideanSpace ℝ (Fin 4))
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 4))) :
    portfolioSaddleOp D b p = WithLp.toLp 2 (D.adjoint p.ofLp.2, -D p.ofLp.1 - b) := rfl

/-- Evaluation formula for `portfolioSaddleOp`. -/
@[simp, grind =]
theorem portfolioSaddleOp_apply {n : ℕ}
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (b : EuclideanSpace ℝ (Fin 4))
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 4))) :
    portfolioSaddleOp D b p = WithLp.toLp 2 (D.adjoint p.ofLp.2, -D p.ofLp.1 - b) := rfl

private lemma portfolioSaddleOp_sub_eq {n : ℕ}
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (b : EuclideanSpace ℝ (Fin 4))
    (p₁ p₂ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 4))) :
    portfolioSaddleOp D b p₁ - portfolioSaddleOp D b p₂ =
      skewLinearSaddleOp D p₁ - skewLinearSaddleOp D p₂ := by
  refine WithLp.ofLp_injective (p := 2) (Prod.ext ?_ ?_)
  · simp only [portfolioSaddleOp_apply, skewLinearSaddleOp_apply, WithLp.ofLp_sub, Prod.fst_sub]
  · simp only [portfolioSaddleOp_apply, skewLinearSaddleOp_apply, WithLp.ofLp_sub, Prod.snd_sub]
    abel

/-- Monotonicity of $B(x, u) = (D^* u, -D x - b)$ (`momentum.tex:1429`). -/
theorem isMonotoneOperator_portfolioSaddleOp {n : ℕ}
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (b : EuclideanSpace ℝ (Fin 4)) :
    IsMonotoneOperator (portfolioSaddleOp D b) := by
  intro p₁ p₂
  rw [portfolioSaddleOp_sub_eq]
  exact isMonotoneOperator_skewLinearSaddleOp D p₁ p₂

/-- $B(x, u) = (D^* u, -D x - b)$ is $\|D\|$-Lipschitz continuous with respect to
`isMetricOperator_id` (`momentum.tex:1429`). -/
theorem isMetricLipschitz_portfolioSaddleOp {n : ℕ}
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (b : EuclideanSpace ℝ (Fin 4)) :
    IsMetricLipschitz isMetricOperator_id ‖D‖ (portfolioSaddleOp D b) := by
  intro p₁ p₂
  rw [portfolioSaddleOp_sub_eq]
  exact isMetricLipschitz_skewLinearSaddleOp D p₁ p₂

/-- Quadratic risk gradient operator $C(x, u) = (H x, 0)$ (`momentum.tex:1426`). -/
@[nolint defsWithUnderscore, expose]
noncomputable def portfolioQuadGradOp {n : ℕ}
    (Hmat : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 4))) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 4)) :=
  WithLp.toLp 2 (Hmat p.ofLp.1, 0)

/-- Definitional unfolding of `portfolioQuadGradOp`. -/
theorem portfolioQuadGradOp_def {n : ℕ}
    (Hmat : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 4))) :
    portfolioQuadGradOp Hmat p = WithLp.toLp 2 (Hmat p.ofLp.1, 0) := rfl

/-- Evaluation formula for `portfolioQuadGradOp`. -/
@[simp, grind =]
theorem portfolioQuadGradOp_apply {n : ℕ}
    (Hmat : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 4))) :
    portfolioQuadGradOp Hmat p = WithLp.toLp 2 (Hmat p.ofLp.1, 0) := rfl

private lemma norm_sq_le_opNorm_mul_inner_of_symm_psd {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} (hT_symm : T.toLinearMap.IsSymmetric)
    (hT_psd : ∀ x : E, 0 ≤ ⟪x, T x⟫_ℝ) (d : E) :
    ‖T d‖ ^ 2 ≤ ‖T‖ * ⟪T d, d⟫_ℝ := by
  rw [real_inner_comm]
  by_cases hT0 : ‖T‖ = 0
  · have hTz : T = 0 := norm_eq_zero.mp hT0
    simp [hTz]
  · have hTpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT0)
    set t : ℝ := ‖T‖⁻¹
    have ht_pos : 0 < t := inv_pos.mpr hTpos
    have hpsd := hT_psd (d - t • T d)
    have hmap : T (d - t • T d) = T d - t • T (T d) := by rw [map_sub, map_smul]
    rw [hmap] at hpsd
    have hexp : ⟪d - t • T d, T d - t • T (T d)⟫_ℝ =
        ⟪d, T d⟫_ℝ - 2 * t * ‖T d‖ ^ 2 + t ^ 2 * ⟪T d, T (T d)⟫_ℝ := by
      have hsym : ⟪d, T (T d)⟫_ℝ = ‖T d‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        exact (hT_symm d (T d)).symm
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hsym]
      ring
    have hcs : ⟪T d, T (T d)⟫_ℝ ≤ ‖T‖ * ‖T d‖ ^ 2 := by
      calc ⟪T d, T (T d)⟫_ℝ ≤ ‖T d‖ * ‖T (T d)‖ := real_inner_le_norm _ _
        _ ≤ ‖T d‖ * (‖T‖ * ‖T d‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
        _ = ‖T‖ * ‖T d‖ ^ 2 := by ring
    have hquad : 0 ≤ ⟪d, T d⟫_ℝ - 2 * t * ‖T d‖ ^ 2 + t ^ 2 * (‖T‖ * ‖T d‖ ^ 2) := by
      nlinarith [sq_nonneg t]
    have hsimp : 2 * t * ‖T d‖ ^ 2 - t ^ 2 * (‖T‖ * ‖T d‖ ^ 2) = ‖T‖⁻¹ * ‖T d‖ ^ 2 := by
      dsimp only [t]
      field_simp [hTpos.ne']
      ring
    have hinv : ‖T‖⁻¹ * ‖T d‖ ^ 2 ≤ ⟪d, T d⟫_ℝ := by linarith
    exact (inv_mul_le_iff₀ hTpos).mp hinv

private lemma portfolioQuadGradOp_cocoercive_bound {n : ℕ}
    {Hmat : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH_symm : Hmat.toLinearMap.IsSymmetric)
    (hH_psd : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪x, Hmat x⟫_ℝ)
    (p₁ p₂ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 4))) :
    ‖portfolioQuadGradOp Hmat p₁ - portfolioQuadGradOp Hmat p₂‖ ^ 2 ≤
      ‖Hmat‖ * ⟪portfolioQuadGradOp Hmat p₁ - portfolioQuadGradOp Hmat p₂, p₁ - p₂⟫_ℝ := by
  have hsub : portfolioQuadGradOp Hmat p₁ - portfolioQuadGradOp Hmat p₂ =
      WithLp.toLp 2 (Hmat (p₁.ofLp.1 - p₂.ofLp.1), 0) := by
    refine WithLp.ofLp_injective (p := 2) (Prod.ext ?_ ?_)
    · simp [map_sub]
    · simp
  rw [hsub, norm_sq_prodLp, WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, norm_zero,
    inner_zero_left, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  exact norm_sq_le_opNorm_mul_inner_of_symm_psd hH_symm hH_psd (p₁.ofLp.1 - p₂.ofLp.1)

/-- When $H$ is symmetric and positive semidefinite, $C(x, u) = (H x, 0)$ is
$\beta^{-1}$-cocoercive with respect to `isMetricOperator_id` for $\beta = \max(\|H\|, 1)$
(unconditionally valid even when $H = 0$). -/
theorem isMetricCocoercive_portfolioQuadGradOp {n : ℕ}
    {Hmat : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH_symm : Hmat.toLinearMap.IsSymmetric)
    (hH_psd : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪x, Hmat x⟫_ℝ) :
    IsMetricCocoercive isMetricOperator_id (max ‖Hmat‖ 1) (portfolioQuadGradOp Hmat) := by
  intro p₁ p₂
  have hβ : 0 < max ‖Hmat‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hinner_nn : 0 ≤ ⟪portfolioQuadGradOp Hmat p₁ - portfolioQuadGradOp Hmat p₂, p₁ - p₂⟫_ℝ := by
    rw [WithLp.prod_inner_apply]
    simp only [portfolioQuadGradOp_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
      sub_self, inner_zero_left, add_zero, ← map_sub, real_inner_comm]
    exact hH_psd (p₁.ofLp.1 - p₂.ofLp.1)
  have hbound : ‖portfolioQuadGradOp Hmat p₁ - portfolioQuadGradOp Hmat p₂‖ ^ 2 ≤
      max ‖Hmat‖ 1 * ⟪portfolioQuadGradOp Hmat p₁ - portfolioQuadGradOp Hmat p₂, p₁ - p₂⟫_ℝ :=
    (portfolioQuadGradOp_cocoercive_bound hH_symm hH_psd p₁ p₂).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hinner_nn)
  rw [metricNorm_metricInv_id]
  exact (inv_mul_le_iff₀ hβ).mpr hbound

/-- When $H \ne 0$ is symmetric and positive semidefinite, $C(x, u) = (H x, 0)$ is
$\|H\|^{-1}$-cocoercive with respect to `isMetricOperator_id` (`momentum.tex:1429`). -/
theorem isMetricCocoercive_portfolioQuadGradOp_of_ne_zero {n : ℕ}
    {Hmat : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hH : Hmat ≠ 0)
    (hH_symm : Hmat.toLinearMap.IsSymmetric)
    (hH_psd : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪x, Hmat x⟫_ℝ) :
    IsMetricCocoercive isMetricOperator_id ‖Hmat‖ (portfolioQuadGradOp Hmat) := by
  intro p₁ p₂
  have hβ : 0 < ‖Hmat‖ := norm_pos_iff.mpr hH
  rw [metricNorm_metricInv_id]
  exact (inv_mul_le_iff₀ hβ).mpr (portfolioQuadGradOp_cocoercive_bound hH_symm hH_psd p₁ p₂)

/-- Second half-split operator $B_2(x, u) = (\frac{1}{2} D^* u, -\frac{1}{2} D x - b)$ for the
portfolio problem (`momentum.tex:1429`). -/
@[nolint defsWithUnderscore, expose]
noncomputable def portfolioSaddleHalfShiftOp {n : ℕ}
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (b : EuclideanSpace ℝ (Fin 4))
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 4))) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 4)) :=
  WithLp.toLp 2 ((1 / 2 : ℝ) • D.adjoint p.ofLp.2, -((1 / 2 : ℝ) • D p.ofLp.1) - b)

/-- Definitional unfolding of `portfolioSaddleHalfShiftOp`. -/
theorem portfolioSaddleHalfShiftOp_def {n : ℕ}
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (b : EuclideanSpace ℝ (Fin 4))
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 4))) :
    portfolioSaddleHalfShiftOp D b p =
      WithLp.toLp 2 ((1 / 2 : ℝ) • D.adjoint p.ofLp.2, -((1 / 2 : ℝ) • D p.ofLp.1) - b) := rfl

/-- Evaluation formula for `portfolioSaddleHalfShiftOp`. -/
@[simp, grind =]
theorem portfolioSaddleHalfShiftOp_apply {n : ℕ}
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (b : EuclideanSpace ℝ (Fin 4))
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 4))) :
    portfolioSaddleHalfShiftOp D b p =
      WithLp.toLp 2 ((1 / 2 : ℝ) • D.adjoint p.ofLp.2, -((1 / 2 : ℝ) • D p.ofLp.1) - b) := rfl

/-- Four-operator additive splitting $B = B_1 + B_2$ for the portfolio saddle operator
(`momentum.tex:1429`). -/
theorem portfolioSaddleOp_eq_half_add_halfShift {n : ℕ}
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (b : EuclideanSpace ℝ (Fin 4))
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 4))) :
    portfolioSaddleOp D b p = halfSkewLinearSaddleOp D p + portfolioSaddleHalfShiftOp D b p := by
  refine WithLp.ofLp_injective (p := 2) (Prod.ext ?_ ?_)
  · simp only [portfolioSaddleOp_apply, halfSkewLinearSaddleOp_apply,
      portfolioSaddleHalfShiftOp_apply, skewLinearSaddleOp_apply, WithLp.ofLp_add,
      WithLp.ofLp_smul, Prod.fst_add, Prod.smul_fst]
    rw [← add_smul]
    norm_num
  · simp only [portfolioSaddleOp_apply, halfSkewLinearSaddleOp_apply,
      portfolioSaddleHalfShiftOp_apply, skewLinearSaddleOp_apply, WithLp.ofLp_add,
      WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd]
    module

private lemma portfolioSaddleHalfShiftOp_sub_eq {n : ℕ}
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (b : EuclideanSpace ℝ (Fin 4))
    (p₁ p₂ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 4))) :
    portfolioSaddleHalfShiftOp D b p₁ - portfolioSaddleHalfShiftOp D b p₂ =
      halfSkewLinearSaddleOp D p₁ - halfSkewLinearSaddleOp D p₂ := by
  refine WithLp.ofLp_injective (p := 2) (Prod.ext ?_ ?_)
  · simp only [portfolioSaddleHalfShiftOp_apply, halfSkewLinearSaddleOp_apply,
      skewLinearSaddleOp_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, Prod.fst_sub, Prod.smul_fst]
  · simp only [portfolioSaddleHalfShiftOp_apply, halfSkewLinearSaddleOp_apply,
      skewLinearSaddleOp_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, Prod.snd_sub, Prod.smul_snd]
    module

/-- Monotonicity of $B_2(x, u) = (\frac{1}{2} D^* u, -\frac{1}{2} D x - b)$. -/
theorem isMonotoneOperator_portfolioSaddleHalfShiftOp {n : ℕ}
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (b : EuclideanSpace ℝ (Fin 4)) :
    IsMonotoneOperator (portfolioSaddleHalfShiftOp D b) := by
  intro p₁ p₂
  rw [portfolioSaddleHalfShiftOp_sub_eq]
  exact isMonotoneOperator_halfSkewLinearSaddleOp D p₁ p₂

/-- $B_2(x, u) = (\frac{1}{2} D^* u, -\frac{1}{2} D x - b)$ is $(\|D\| / 2)$-Lipschitz
continuous with respect to `isMetricOperator_id` (`momentum.tex:1429`). -/
theorem isMetricLipschitz_portfolioSaddleHalfShiftOp {n : ℕ}
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (b : EuclideanSpace ℝ (Fin 4)) :
    IsMetricLipschitz isMetricOperator_id (‖D‖ / 2) (portfolioSaddleHalfShiftOp D b) := by
  intro p₁ p₂
  rw [portfolioSaddleHalfShiftOp_sub_eq]
  exact isMetricLipschitz_halfSkewLinearSaddleOp D p₁ p₂

/-- Maximal monotonicity of $A + B_1$ for the portfolio optimization problem ($n > 0$)
(`momentum.tex:1429`). -/
theorem isMaximalMonotone_portfolioNormalOp_add_halfSkewLinearSaddleOp {n : ℕ} (hn : 0 < n)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :
    IsMaximalMonotone (opAdd (portfolioNormalOp n) (ofFun (halfSkewLinearSaddleOp D))) := by
  refine (isMaximalMonotone_portfolioNormalOp hn).add_continuousLinearMap
    (S := (1 / 2 : ℝ) • skewLinearSaddleCLM D) fun p ↦ ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, skewLinearSaddleCLM_apply, inner_smul_right,
    inner_skewLinearSaddleOp_self, mul_zero, le_rfl]

/-- Equivalence of the zero sets for the three-operator formulation $A + B + C$ and the
four-operator split formulation $(A + B_1) + B_2 + C$ in Section 4.2. -/
theorem zeroSet_portfolio_split_eq {n : ℕ}
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (b : EuclideanSpace ℝ (Fin 4))
    (Hmat : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    zeroSet (opAdd (portfolioNormalOp n)
      (ofFun fun p ↦ portfolioSaddleOp D b p + portfolioQuadGradOp Hmat p)) =
    zeroSet (opAdd (opAdd (portfolioNormalOp n) (ofFun (halfSkewLinearSaddleOp D)))
      (ofFun fun p ↦ portfolioSaddleHalfShiftOp D b p + portfolioQuadGradOp Hmat p)) := by
  ext p
  simp only [mem_zeroSet_iff, mem_opAdd_iff, mem_ofFun_iff, exists_eq_left,
    portfolioSaddleOp_eq_half_add_halfShift, add_assoc]
  constructor
  · rintro ⟨a, ha, heq⟩
    exact ⟨a + halfSkewLinearSaddleOp D p, ⟨a, ha, rfl⟩, by rw [← heq]; abel⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, heq⟩
    exact ⟨a, ha, by rw [← heq]; abel⟩

/-- Standing three-operator assumptions (`ThreeOperatorAssumption`) for the unsplit portfolio
optimization inclusion (`momentum.tex:1424`). -/
theorem threeOperatorAssumption_portfolio {n : ℕ} (hn : 0 < n)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (b : EuclideanSpace ℝ (Fin 4))
    {Hmat : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH_symm : Hmat.toLinearMap.IsSymmetric)
    (hH_psd : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪x, Hmat x⟫_ℝ)
    (hzer : (zeroSet (opAdd (portfolioNormalOp n)
      (ofFun fun p ↦ portfolioSaddleOp D b p + portfolioQuadGradOp Hmat p))).Nonempty) :
    ThreeOperatorAssumption isMetricOperator_id (portfolioNormalOp n)
      (portfolioSaddleOp D b) (portfolioQuadGradOp Hmat) ‖D‖ (max ‖Hmat‖ 1) where
  maximalMonotone_A := isMaximalMonotone_portfolioNormalOp hn
  monotone_B := isMonotoneOperator_portfolioSaddleOp D b
  mu_nonneg := norm_nonneg D
  lipschitz_B := isMetricLipschitz_portfolioSaddleOp D b
  beta_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  cocoercive_C := isMetricCocoercive_portfolioQuadGradOp hH_symm hH_psd
  nonempty_zer := hzer

/-- Standing three-operator assumptions (`ThreeOperatorAssumption`) for the four-operator split
$(A + B_1) + B_2 + C$ of the portfolio optimization problem (`momentum.tex:1429`). -/
theorem threeOperatorAssumption_portfolio_split {n : ℕ} (hn : 0 < n)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (b : EuclideanSpace ℝ (Fin 4))
    {Hmat : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH_symm : Hmat.toLinearMap.IsSymmetric)
    (hH_psd : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪x, Hmat x⟫_ℝ)
    (hzer : (zeroSet (opAdd (portfolioNormalOp n)
      (ofFun fun p ↦ portfolioSaddleOp D b p + portfolioQuadGradOp Hmat p))).Nonempty) :
    ThreeOperatorAssumption isMetricOperator_id
      (opAdd (portfolioNormalOp n) (ofFun (halfSkewLinearSaddleOp D)))
      (portfolioSaddleHalfShiftOp D b) (portfolioQuadGradOp Hmat) (‖D‖ / 2) (max ‖Hmat‖ 1) where
  maximalMonotone_A := isMaximalMonotone_portfolioNormalOp_add_halfSkewLinearSaddleOp hn D
  monotone_B := isMonotoneOperator_portfolioSaddleHalfShiftOp D b
  mu_nonneg := div_nonneg (norm_nonneg D) (by norm_num)
  lipschitz_B := isMetricLipschitz_portfolioSaddleHalfShiftOp D b
  beta_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  cocoercive_C := isMetricCocoercive_portfolioQuadGradOp hH_symm hH_psd
  nonempty_zer := (zeroSet_portfolio_split_eq D b Hmat) ▸ hzer

end PortfolioOptimizationModel

end

end Papers.arxiv_2511_14050
