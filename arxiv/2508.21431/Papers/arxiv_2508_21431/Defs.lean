module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Huang, Jinming Xu, Jiming Chen, Karl
   Henrik Johansson, "An Optimistic Gradient Tracking Method for Distributed Minimax
   Optimization", arXiv:2508.21431 (v1), https://arxiv.org/abs/2508.21431. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.AcceleratedGossip.Basic
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Order.SaddlePoint

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Problem Formulation, Assumptions, Surrogate, and DOGT Recursion

This module formalizes the foundational definitions, standing assumptions, surrogate saddle-point
characterization, and Distributed Optimistic Gradient Tracking (DOGT) recursion from
Yan Huang, Jinming Xu, Jiming Chen, and Karl Henrik Johansson, *An Optimistic Gradient Tracking
Method for Distributed Minimax Optimization* (`arXiv:2508.21431v1`), proved under standard Lean
axioms.

## Main declarations

- **Stacked node vectors, consensus, and minimax objectives**: `constVec`, `nodeAvg`,
  `IsConsensus`, `avgObj`, `decentralizedObj`, `isSaddlePointOn_decentralizedObj_iff`,
  `norm_sub_constVec_nodeAvg_sq`, `norm_nodeAvg_sq_le`.
- **Standing assumptions**: `IsStronglyConvexConcave`, `HasJointLipschitzGrad`, `spectralGapSq`,
  `HasConsensusGap`, `add_inner_add_half_le_of_strongConvex`,
  `le_add_inner_sub_half_of_strongConcave`, `isStronglyConvexConcave_avgObj`,
  `hasJointLipschitzGrad_avgObj`, `mu_le_L_of_nontrivial`,
  `norm_kronIdMap_sub_constVec_sq_le`, `norm_kronIdMap_sub_constVec_nodeAvg_sq_le`.
- **Joint saddle operator and unique saddle point**: `JointSpace`, `saddleGrad`, `avgSaddleGrad`,
  `norm_saddleGrad_sub_sq_le`, `norm_saddleGrad_sub_le`, `isStronglyMonotone_saddleGrad`,
  `isSaddlePointOn_iff_saddleGrad_eq_zero`, `existsUnique_saddlePoint`.
- **Surrogate minimax objective**: `surrogateObj`, `sourceSurrogateObj`,
  `isStronglyConvexConcave_surrogateObj`, `isSaddlePointOn_surrogateObj_iff`.
- **DOGT recursion and average conservation**: `stackedGrad`, `stackedGradX`, `stackedGradY`,
  `dogtState`, `dogtZ`, `dogtZPrev`, `dogtR`, `dogtX`, `dogtY`, `dogtP`, `dogtQ`, componentwise
  updates, `nodeAvg_dogtR`, `nodeAvg_dogtZ_succ`, `xiGap`, `xiGap_zero`, `xiGap_succ`,
  `nodeAvg_dogtZ_succ_sub_eq`, `xiGap_succ_add_grad_eq`.
-/

public section

namespace Papers.arxiv_2508_21431

open scoped BigOperators InnerProductSpace

/-! ### 1. Stacked Node Vectors, Consensus, and Minimax Objectives -/

section ConsensusBasics

variable {ι E E₁ E₂ : Type*}

/-- Stack a single vector `x` identically across every node index in `ι`. -/
@[expose] def constVec (x : E) : PiLp 2 fun _ : ι ↦ E :=
  WithLp.toLp 2 fun _ ↦ x

/-- Definitional expansion of `constVec`. -/
theorem constVec_def (x : E) : constVec (ι := ι) x = WithLp.toLp 2 (fun _ ↦ x) := rfl

/-- Evaluating a constant stacked vector at any node index returns the underlying vector. -/
@[simp] theorem constVec_apply (x : E) (i : ι) : constVec (ι := ι) x i = x := rfl

/-- A stacked node vector is in consensus when all node coordinates are equal. -/
@[expose] def IsConsensus (X : PiLp 2 fun _ : ι ↦ E) : Prop :=
  ∀ i j, X i = X j

/-- Definitional equality for `IsConsensus`. -/
theorem isConsensus_def (X : PiLp 2 fun _ : ι ↦ E) :
    IsConsensus X = ∀ i j, X i = X j := rfl

/-- Characterization of `IsConsensus` in terms of coordinate equality. -/
@[simp] theorem isConsensus_iff {X : PiLp 2 fun _ : ι ↦ E} :
    IsConsensus X ↔ ∀ i j, X i = X j := Iff.rfl

/-- Every constant stacked vector satisfies consensus. -/
theorem isConsensus_constVec (x : E) : IsConsensus (constVec (ι := ι) x) :=
  fun _ _ ↦ rfl

/-- Over a nonempty node set, consensus is equivalent to being a constant stacked vector. -/
theorem isConsensus_iff_exists_constVec [Nonempty ι] (X : PiLp 2 fun _ : ι ↦ E) :
    IsConsensus X ↔ ∃ x : E, X = constVec x := by
  constructor
  · intro h
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨X i₀, by apply (WithLp.ofLp_injective 2).eq_iff.mp; funext i; exact h i i₀⟩
  · rintro ⟨x, rfl⟩
    exact isConsensus_constVec x

/-- Global minimax objective obtained by averaging local objectives `f i` across all nodes. -/
@[expose] noncomputable def avgObj [Fintype ι] (f : ι → E₁ → E₂ → ℝ) (x : E₁) (y : E₂) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, f i x y

/-- Definitional expansion of `avgObj`. -/
theorem avgObj_def [Fintype ι] (f : ι → E₁ → E₂ → ℝ) :
    avgObj f = fun x y ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i, f i x y := rfl

/-- Pointwise evaluation of `avgObj`. -/
@[simp] theorem avgObj_apply [Fintype ι] (f : ι → E₁ → E₂ → ℝ) (x : E₁) (y : E₂) :
    avgObj f x y = (Fintype.card ι : ℝ)⁻¹ * ∑ i, f i x y := rfl

/-- Decentralized minimax objective evaluated on node-indexed primal and dual stacks. -/
@[expose] noncomputable def decentralizedObj [Fintype ι] (f : ι → E₁ → E₂ → ℝ)
    (X : PiLp 2 fun _ : ι ↦ E₁) (Y : PiLp 2 fun _ : ι ↦ E₂) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, f i (X i) (Y i)

/-- Definitional expansion of `decentralizedObj`. -/
theorem decentralizedObj_def [Fintype ι] (f : ι → E₁ → E₂ → ℝ) :
    decentralizedObj f = fun X Y ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i, f i (X i) (Y i) := rfl

/-- Pointwise evaluation of `decentralizedObj`. -/
@[simp] theorem decentralizedObj_apply [Fintype ι] (f : ι → E₁ → E₂ → ℝ)
    (X : PiLp 2 fun _ : ι ↦ E₁) (Y : PiLp 2 fun _ : ι ↦ E₂) :
    decentralizedObj f X Y = (Fintype.card ι : ℝ)⁻¹ * ∑ i, f i (X i) (Y i) := rfl

/-- On constant stacked vectors, `decentralizedObj` reduces to `avgObj`. -/
theorem decentralizedObj_constVec [Fintype ι] (f : ι → E₁ → E₂ → ℝ) (x : E₁) (y : E₂) :
    decentralizedObj f (constVec (ι := ι) x) (constVec (ι := ι) y) = avgObj f x y := rfl

/-- A consensus pair `(constVec xStar, constVec yStar)` is a saddle point of the consensus
decentralized objective if and only if `(xStar, yStar)` is a saddle point of `avgObj f`. -/
theorem isSaddlePointOn_decentralizedObj_iff [Fintype ι] [Nonempty ι] (f : ι → E₁ → E₂ → ℝ)
    (xStar : E₁) (yStar : E₂) :
    IsSaddlePointOn {X | IsConsensus X} {Y | IsConsensus Y} (decentralizedObj f)
        (constVec (ι := ι) xStar) (constVec (ι := ι) yStar) ↔
      IsSaddlePointOn Set.univ Set.univ (avgObj f) xStar yStar := by
  constructor
  · intro h x _ y _
    simpa only [decentralizedObj_constVec] using
      h (constVec x) (isConsensus_constVec x) (constVec y) (isConsensus_constVec y)
  · intro h X hX Y hY
    obtain ⟨x, rfl⟩ := (isConsensus_iff_exists_constVec X).mp hX
    obtain ⟨y, rfl⟩ := (isConsensus_iff_exists_constVec Y).mp hY
    simpa only [decentralizedObj_constVec] using h x (Set.mem_univ x) y (Set.mem_univ y)

end ConsensusBasics

section ConstVecAlgebra

variable {ι E : Type*} [NormedAddCommGroup E]

/-- The constant stacked zero vector is zero. -/
@[simp] theorem constVec_zero : constVec (ι := ι) (0 : E) = 0 := by ext i; rfl

/-- Constant stacking preserves addition. -/
@[simp] theorem constVec_add (x y : E) :
    constVec (ι := ι) (x + y) = constVec x + constVec y := by ext i; rfl

/-- Constant stacking preserves subtraction. -/
@[simp] theorem constVec_sub (x y : E) :
    constVec (ι := ι) (x - y) = constVec x - constVec y := by ext i; rfl

/-- Constant stacking preserves negation. -/
@[simp] theorem constVec_neg (x : E) :
    constVec (ι := ι) (-x) = -constVec x := by ext i; rfl

/-- Constant stacking preserves real scalar multiplication. -/
@[simp] theorem constVec_smul [NormedSpace ℝ E] (c : ℝ) (x : E) :
    constVec (ι := ι) (c • x) = c • constVec x := by ext i; rfl

/-- The squared `L²` norm of a constant stacked vector equals `(card ι) * ‖x‖ ^ 2`. -/
theorem norm_constVec_sq [Fintype ι] (x : E) :
    ‖constVec (ι := ι) x‖ ^ 2 = (Fintype.card ι : ℝ) * ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [constVec_apply]

end ConstVecAlgebra

section NodeAverage

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform average of a stacked node vector across all nodes in `ι`. -/
@[expose] noncomputable def nodeAvg (X : PiLp 2 fun _ : ι ↦ E) : E :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i, X i

/-- Definitional expansion of `nodeAvg`. -/
theorem nodeAvg_def (X : PiLp 2 fun _ : ι ↦ E) :
    nodeAvg X = (Fintype.card ι : ℝ)⁻¹ • ∑ i, X i := rfl

/-- The node average of the zero stacked vector is zero. -/
@[simp] theorem nodeAvg_zero : nodeAvg (0 : PiLp 2 fun _ : ι ↦ E) = 0 := by
  simp [nodeAvg_def]

/-- Node averaging distributes over addition. -/
@[simp] theorem nodeAvg_add (X Y : PiLp 2 fun _ : ι ↦ E) :
    nodeAvg (X + Y) = nodeAvg X + nodeAvg Y := by
  simp [nodeAvg_def, Finset.sum_add_distrib, smul_add]

/-- Node averaging distributes over subtraction. -/
@[simp] theorem nodeAvg_sub (X Y : PiLp 2 fun _ : ι ↦ E) :
    nodeAvg (X - Y) = nodeAvg X - nodeAvg Y := by
  simp [nodeAvg_def, Finset.sum_sub_distrib, smul_sub]

/-- Node averaging commutes with negation. -/
@[simp] theorem nodeAvg_neg (X : PiLp 2 fun _ : ι ↦ E) :
    nodeAvg (-X) = -nodeAvg X := by
  simp [nodeAvg_def, Finset.sum_neg_distrib]

/-- Node averaging commutes with real scalar multiplication. -/
@[simp] theorem nodeAvg_smul (c : ℝ) (X : PiLp 2 fun _ : ι ↦ E) :
    nodeAvg (c • X) = c • nodeAvg X := by
  rw [nodeAvg_def, nodeAvg_def]
  simp only [PiLp.smul_apply, ← Finset.smul_sum]
  rw [smul_comm]

/-- The node average of a constant stacked vector recovers the underlying vector. -/
@[simp] theorem nodeAvg_constVec [Nonempty ι] (x : E) :
    nodeAvg (constVec (ι := ι) x) = x := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [nodeAvg_def]
  simp only [constVec_apply, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hcard, one_smul]

/-- Consensus is equivalent to agreeing with the constant stacking of the node average. -/
theorem isConsensus_iff_eq_constVec_nodeAvg [Nonempty ι] (X : PiLp 2 fun _ : ι ↦ E) :
    IsConsensus X ↔ X = constVec (nodeAvg X) := by
  rw [isConsensus_iff_exists_constVec]
  exact ⟨fun ⟨x, hx⟩ ↦ by subst hx; rw [nodeAvg_constVec], fun h ↦ ⟨nodeAvg X, h⟩⟩

end NodeAverage

section NodeAverageInner

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Applying `kronIdMap (completeConsensus ι)` yields the constant stack of `nodeAvg X`. -/
theorem kronIdMap_completeConsensus_eq_constVec_nodeAvg (X : PiLp 2 fun _ : ι ↦ E) :
    Matrix.kronIdMap (Matrix.completeConsensus ι) X = constVec (nodeAvg X) := by
  ext i
  rw [Matrix.kronIdMap_completeConsensus_apply, constVec_apply, nodeAvg_def]

/-- Consensus is equivalent to invariance under the Kronecker averaging projector. -/
theorem isConsensus_iff_kronIdMap_completeConsensus [Nonempty ι] (X : PiLp 2 fun _ : ι ↦ E) :
    IsConsensus X ↔ Matrix.kronIdMap (Matrix.completeConsensus ι) X = X := by
  rw [isConsensus_iff_eq_constVec_nodeAvg, kronIdMap_completeConsensus_eq_constVec_nodeAvg, eq_comm]

/-- Balanced consensus Kronecker lifts preserve the uniform node average. -/
theorem nodeAvg_kronIdMap_of_isBalancedConsensus {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) (X : PiLp 2 fun _ : ι ↦ E) :
    nodeAvg (Matrix.kronIdMap W X) = nodeAvg X := by
  have hcol : ∀ j, ∑ i, W i j = 1 := (Matrix.isBalancedConsensus_iff_sum.mp hW).2
  rw [nodeAvg_def, nodeAvg_def]
  congr 1
  calc
    ∑ i, Matrix.kronIdMap W X i = ∑ i, ∑ j, W i j • X j :=
      Finset.sum_congr rfl fun i _ ↦ Matrix.kronIdMap_apply W X i
    _ = ∑ j, ∑ i, W i j • X j := Finset.sum_comm
    _ = ∑ j, (∑ i, W i j) • X j :=
      Finset.sum_congr rfl fun j _ ↦ (Finset.sum_smul ..).symm
    _ = ∑ j, X j := Finset.sum_congr rfl fun j _ ↦ by rw [hcol j, one_smul]

/-- Orthogonal splitting of `‖X‖ ^ 2` into its consensus average and disagreement residual. -/
theorem norm_sub_constVec_nodeAvg_sq (X : PiLp 2 fun _ : ι ↦ E) :
    ‖X‖ ^ 2 = (Fintype.card ι : ℝ) * ‖nodeAvg X‖ ^ 2 + ‖X - constVec (nodeAvg X)‖ ^ 2 := by
  have hsplit := Matrix.norm_sq_eq_completeConsensus_add_sub X
  rw [kronIdMap_completeConsensus_eq_constVec_nodeAvg, norm_constVec_sq] at hsplit
  exact hsplit

/-- Any constant stacked vector is orthogonal to `X - constVec (nodeAvg X)`. -/
theorem inner_constVec_sub_constVec_nodeAvg (c : E) (X : PiLp 2 fun _ : ι ↦ E) :
    ⟪constVec (ι := ι) c, X - constVec (nodeAvg X)⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  simp only [PiLp.sub_apply, constVec_apply, inner_sub_right, Finset.sum_sub_distrib,
    ← inner_sum]
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · simp
  · have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, nodeAvg_def,
      inner_smul_right, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul,
      sub_self]

/-- Cauchy–Schwarz bound relating `‖nodeAvg X‖ ^ 2` to `(card ι)⁻¹ * ‖X‖ ^ 2`. -/
theorem norm_nodeAvg_sq_le (X : PiLp 2 fun _ : ι ↦ E) :
    ‖nodeAvg X‖ ^ 2 ≤ (Fintype.card ι : ℝ)⁻¹ * ‖X‖ ^ 2 := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · simp [nodeAvg_def]
  · have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hsplit := norm_sub_constVec_nodeAvg_sq X
    have hle : (Fintype.card ι : ℝ) * ‖nodeAvg X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
      nlinarith [sq_nonneg ‖X - constVec (nodeAvg X)‖]
    calc
      ‖nodeAvg X‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * ‖nodeAvg X‖ ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]
      _ ≤ (Fintype.card ι : ℝ)⁻¹ * ‖X‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hcard.le)

end NodeAverageInner

/-! ### 2. Standing Assumptions: Strong Convexity-Concavity, Joint Smoothness, and Mixing Gap -/

section AvgGradients

variable {ι E₁ E₂ : Type*} [Fintype ι]

/-- Uniform average of the local primal partial gradients across all nodes. -/
@[expose] noncomputable def avgGradX [AddCommMonoid E₁] [Module ℝ E₁]
    (gx : ι → E₁ → E₂ → E₁) (x : E₁) (y : E₂) : E₁ :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i, gx i x y

/-- Definitional expansion of `avgGradX`. -/
theorem avgGradX_def [AddCommMonoid E₁] [Module ℝ E₁] (gx : ι → E₁ → E₂ → E₁) :
    avgGradX gx = fun x y ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i, gx i x y := rfl

/-- Pointwise evaluation of `avgGradX`. -/
@[simp] theorem avgGradX_apply [AddCommMonoid E₁] [Module ℝ E₁]
    (gx : ι → E₁ → E₂ → E₁) (x : E₁) (y : E₂) :
    avgGradX gx x y = (Fintype.card ι : ℝ)⁻¹ • ∑ i, gx i x y := rfl

/-- Uniform average of the local dual partial gradients across all nodes. -/
@[expose] noncomputable def avgGradY [AddCommMonoid E₂] [Module ℝ E₂]
    (gy : ι → E₁ → E₂ → E₂) (x : E₁) (y : E₂) : E₂ :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i, gy i x y

/-- Definitional expansion of `avgGradY`. -/
theorem avgGradY_def [AddCommMonoid E₂] [Module ℝ E₂] (gy : ι → E₁ → E₂ → E₂) :
    avgGradY gy = fun x y ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i, gy i x y := rfl

/-- Pointwise evaluation of `avgGradY`. -/
@[simp] theorem avgGradY_apply [AddCommMonoid E₂] [Module ℝ E₂]
    (gy : ι → E₁ → E₂ → E₂) (x : E₁) (y : E₂) :
    avgGradY gy x y = (Fintype.card ι : ℝ)⁻¹ • ∑ i, gy i x y := rfl

end AvgGradients

section StrongConvexConcaveAndSmooth

variable {ι E₁ E₂ : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- A minimax objective `f : E₁ → E₂ → ℝ` is `μ`-strongly convex in `x` and `μ`-strongly
concave in `y` with `μ > 0`. -/
@[expose] def IsStronglyConvexConcave (μ : ℝ) (f : E₁ → E₂ → ℝ) : Prop :=
  0 < μ ∧
    (∀ y, StrongConvexOn Set.univ μ fun x ↦ f x y) ∧
    (∀ x, StrongConcaveOn Set.univ μ fun y ↦ f x y)

/-- Definitional equality for `IsStronglyConvexConcave`. -/
theorem isStronglyConvexConcave_def (μ : ℝ) (f : E₁ → E₂ → ℝ) :
    IsStronglyConvexConcave μ f =
      (0 < μ ∧
        (∀ y, StrongConvexOn Set.univ μ fun x ↦ f x y) ∧
        (∀ x, StrongConcaveOn Set.univ μ fun y ↦ f x y)) := rfl

/-- Characterization of `IsStronglyConvexConcave`. -/
@[simp] theorem isStronglyConvexConcave_iff {μ : ℝ} {f : E₁ → E₂ → ℝ} :
    IsStronglyConvexConcave μ f ↔
      0 < μ ∧
        (∀ y, StrongConvexOn Set.univ μ fun x ↦ f x y) ∧
        (∀ x, StrongConcaveOn Set.univ μ fun y ↦ f x y) := Iff.rfl

/-- Strict positivity of the strong convexity-concavity modulus. -/
theorem IsStronglyConvexConcave.pos {μ : ℝ} {f : E₁ → E₂ → ℝ}
    (h : IsStronglyConvexConcave μ f) : 0 < μ := h.1

/-- Primal strong convexity at any fixed dual point. -/
theorem IsStronglyConvexConcave.strongConvexOn {μ : ℝ} {f : E₁ → E₂ → ℝ}
    (h : IsStronglyConvexConcave μ f) (y : E₂) :
    StrongConvexOn Set.univ μ fun x ↦ f x y := h.2.1 y

/-- Dual strong concavity at any fixed primal point. -/
theorem IsStronglyConvexConcave.strongConcaveOn {μ : ℝ} {f : E₁ → E₂ → ℝ}
    (h : IsStronglyConvexConcave μ f) (x : E₁) :
    StrongConcaveOn Set.univ μ fun y ↦ f x y := h.2.2 x

private lemma convexOn_finset_sum {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset α) (φ : α → E → ℝ) (hφ : ∀ i ∈ s, ConvexOn ℝ Set.univ (φ i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, φ i x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi ↦ (hφ i hi).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab

private lemma concaveOn_finset_sum {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset α) (φ : α → E → ℝ) (hφ : ∀ i ∈ s, ConcaveOn ℝ Set.univ (φ i)) :
    ConcaveOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, φ i x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi ↦ (hφ i hi).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab

/-- Averaging `μ`-strongly convex-concave local objectives preserves `IsStronglyConvexConcave`. -/
theorem isStronglyConvexConcave_avgObj [Fintype ι] [Nonempty ι] {μ : ℝ}
    {f : ι → E₁ → E₂ → ℝ} (hf : ∀ i, IsStronglyConvexConcave μ (f i)) :
    IsStronglyConvexConcave μ (avgObj f) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := hcard_pos.ne'
  refine ⟨(hf i₀).pos, fun y ↦ ?_, fun x ↦ ?_⟩
  · rw [strongConvexOn_iff_convex]
    have hsum := convexOn_finset_sum Finset.univ (fun i x ↦ f i x y - μ / 2 * ‖x‖ ^ 2)
      fun i _ ↦ strongConvexOn_iff_convex.mp ((hf i).strongConvexOn y)
    convert hsum.smul (inv_nonneg.mpr hcard_pos.le) using 1
    ext x
    simp only [avgObj_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard_ne]
  · rw [strongConcaveOn_iff_convex]
    have hsum := concaveOn_finset_sum Finset.univ (fun i y ↦ f i x y + μ / 2 * ‖y‖ ^ 2)
      fun i _ ↦ strongConcaveOn_iff_convex.mp ((hf i).strongConcaveOn x)
    convert hsum.smul (inv_nonneg.mpr hcard_pos.le) using 1
    ext y
    simp only [avgObj_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard_ne]

/-- First-order quadratic lower bound for a differentiable `μ`-strongly convex function. -/
theorem add_inner_add_half_le_of_strongConvex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : ℝ} {f : E → ℝ} {v x : E}
    (hf : StrongConvexOn Set.univ μ f) (hd : HasFDerivAt f (innerSL ℝ v) x) (x' : E) :
    f x + ⟪v, x' - x⟫_ℝ + μ / 2 * ‖x' - x‖ ^ 2 ≤ f x' :=
  StrongConvexOn.add_inner_add_half_le_of_hasFDerivAt (g := fun _ ↦ v) hf hd x'

/-- First-order quadratic upper bound for a differentiable `μ`-strongly concave function. -/
theorem le_add_inner_sub_half_of_strongConcave {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : ℝ} {f : E → ℝ} {v y : E}
    (hf : StrongConcaveOn Set.univ μ f) (hd : HasFDerivAt f (innerSL ℝ v) y) (y' : E) :
    f y' ≤ f y + ⟪v, y' - y⟫_ℝ - μ / 2 * ‖y' - y‖ ^ 2 := by
  have hd_neg : HasFDerivAt (-f) (innerSL ℝ (-v)) y := by simpa only [map_neg] using hd.neg
  have h := StrongConvexOn.add_inner_add_half_le_of_hasFDerivAt (g := fun _ ↦ -v)
    hf.neg hd_neg y'
  simp only [Pi.neg_apply, inner_neg_left] at h
  linarith

/-- Joint `L`-smoothness of `f : E₁ → E₂ → ℝ` with partial gradients `gx` and `gy`. -/
@[expose]
def HasJointLipschitzGrad (L : ℝ) (f : E₁ → E₂ → ℝ) (gx : E₁ → E₂ → E₁) (gy : E₁ → E₂ → E₂) :
    Prop :=
  0 < L ∧
    (∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x) ∧
    (∀ x y, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y) ∧
    (∀ x x' y y', ‖gx x y - gx x' y'‖ ^ 2 ≤ L ^ 2 * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2)) ∧
    (∀ x x' y y', ‖gy x y - gy x' y'‖ ^ 2 ≤ L ^ 2 * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2))

/-- Definitional equality for `HasJointLipschitzGrad`. -/
theorem hasJointLipschitzGrad_def (L : ℝ) (f : E₁ → E₂ → ℝ)
    (gx : E₁ → E₂ → E₁) (gy : E₁ → E₂ → E₂) :
    HasJointLipschitzGrad L f gx gy =
      (0 < L ∧
        (∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x) ∧
        (∀ x y, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y) ∧
        (∀ x x' y y', ‖gx x y - gx x' y'‖ ^ 2 ≤ L ^ 2 * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2)) ∧
        (∀ x x' y y', ‖gy x y - gy x' y'‖ ^ 2 ≤ L ^ 2 * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2))) := rfl

/-- Characterization of `HasJointLipschitzGrad`. -/
@[simp] theorem hasJointLipschitzGrad_iff {L : ℝ} {f : E₁ → E₂ → ℝ}
    {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} :
    HasJointLipschitzGrad L f gx gy ↔
      0 < L ∧
        (∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x) ∧
        (∀ x y, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y) ∧
        (∀ x x' y y', ‖gx x y - gx x' y'‖ ^ 2 ≤ L ^ 2 * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2)) ∧
        (∀ x x' y y', ‖gy x y - gy x' y'‖ ^ 2 ≤ L ^ 2 * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2)) := Iff.rfl

section JointGradProj

variable {L : ℝ} {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}

/-- Strict positivity of the smoothness constant `L`. -/
theorem HasJointLipschitzGrad.pos (h : HasJointLipschitzGrad L f gx gy) : 0 < L := h.1

/-- Partial primal Fréchet derivative at `(x, y)`. -/
theorem HasJointLipschitzGrad.hasFDerivAt_x (h : HasJointLipschitzGrad L f gx gy)
    (x : E₁) (y : E₂) : HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x := h.2.1 x y

/-- Partial dual Fréchet derivative at `(x, y)`. -/
theorem HasJointLipschitzGrad.hasFDerivAt_y (h : HasJointLipschitzGrad L f gx gy)
    (x : E₁) (y : E₂) : HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y := h.2.2.1 x y

/-- Joint squared Lipschitz inequality for the primal partial gradient. -/
theorem HasJointLipschitzGrad.lipschitz_x_sq (h : HasJointLipschitzGrad L f gx gy)
    (x x' : E₁) (y y' : E₂) :
    ‖gx x y - gx x' y'‖ ^ 2 ≤ L ^ 2 * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2) := h.2.2.2.1 x x' y y'

/-- Joint squared Lipschitz inequality for the dual partial gradient. -/
theorem HasJointLipschitzGrad.lipschitz_y_sq (h : HasJointLipschitzGrad L f gx gy)
    (x x' : E₁) (y y' : E₂) :
    ‖gy x y - gy x' y'‖ ^ 2 ≤ L ^ 2 * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2) := h.2.2.2.2 x x' y y'

/-- Restricting a jointly `L`-smooth objective to fixed `y` yields an `L`-smooth primal map. -/
theorem HasJointLipschitzGrad.hasLipschitzGrad_x (h : HasJointLipschitzGrad L f gx gy) (y : E₂) :
    TauCeti.HasLipschitzGrad L (fun x ↦ f x y) (fun x ↦ gx x y) := by
  refine ⟨h.pos.le, fun x ↦ h.hasFDerivAt_x x y, fun x x' ↦ ?_⟩
  have hsq := h.lipschitz_x_sq x x' y y
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at hsq
  have hmul : ‖gx x y - gx x' y‖ ^ 2 ≤ (L * ‖x - x'‖) ^ 2 := by rw [mul_pow]; exact hsq
  nlinarith [norm_nonneg (gx x y - gx x' y), mul_nonneg h.pos.le (norm_nonneg (x - x'))]

/-- Restricting a jointly `L`-smooth objective to fixed `x` yields an `L`-smooth dual map. -/
theorem HasJointLipschitzGrad.hasLipschitzGrad_y (h : HasJointLipschitzGrad L f gx gy) (x : E₁) :
    TauCeti.HasLipschitzGrad L (fun y ↦ f x y) (fun y ↦ gy x y) := by
  refine ⟨h.pos.le, fun y ↦ h.hasFDerivAt_y x y, fun y y' ↦ ?_⟩
  have hsq := h.lipschitz_y_sq x x y y'
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add] at hsq
  have hmul : ‖gy x y - gy x y'‖ ^ 2 ≤ (L * ‖y - y'‖) ^ 2 := by rw [mul_pow]; exact hsq
  nlinarith [norm_nonneg (gy x y - gy x y'), mul_nonneg h.pos.le (norm_nonneg (y - y'))]

/-- On a nontrivial primal space, strong convexity-concavity and smoothness force `μ ≤ L`. -/
theorem mu_le_L_of_nontrivial_left [Nontrivial E₁] {μ : ℝ} (hconv : IsStronglyConvexConcave μ f)
    (hsmooth : HasJointLipschitzGrad L f gx gy) : μ ≤ L :=
  StrongConvexOn.le_of_hasLipschitzGrad (hconv.strongConvexOn 0) (hsmooth.hasLipschitzGrad_x 0)

/-- On a nontrivial dual space, strong convexity-concavity and smoothness force `μ ≤ L`. -/
theorem mu_le_L_of_nontrivial_right [Nontrivial E₂] {μ : ℝ} (hconv : IsStronglyConvexConcave μ f)
    (hsmooth : HasJointLipschitzGrad L f gx gy) : μ ≤ L :=
  StrongConvexOn.le_of_hasLipschitzGrad (hconv.strongConcaveOn 0).neg
    (hsmooth.hasLipschitzGrad_y 0).neg

/-- Whenever the joint primal-dual space is nontrivial, strong convexity-concavity and joint
smoothness force `μ ≤ L`. -/
theorem mu_le_L_of_nontrivial [Nontrivial (WithLp 2 (E₁ × E₂))] {μ : ℝ}
    (hconv : IsStronglyConvexConcave μ f) (hsmooth : HasJointLipschitzGrad L f gx gy) :
    μ ≤ L := by
  by_cases h1 : Nontrivial E₁
  · exact mu_le_L_of_nontrivial_left hconv hsmooth
  · have h2 : Nontrivial E₂ := by
      rw [not_nontrivial_iff_subsingleton] at h1
      obtain ⟨z₁, z₂, hne⟩ := exists_pair_ne (WithLp 2 (E₁ × E₂))
      refine ⟨(WithLp.ofLp z₁).2, (WithLp.ofLp z₂).2, fun h2eq ↦ hne ?_⟩
      exact (WithLp.ofLp_injective 2).eq_iff.mp (Prod.ext (Subsingleton.elim _ _) h2eq)
    exact mu_le_L_of_nontrivial_right hconv hsmooth

end JointGradProj

/-- Averaging jointly `L`-smooth local objectives preserves `HasJointLipschitzGrad`. -/
theorem hasJointLipschitzGrad_avgObj [Fintype ι] [Nonempty ι] {L : ℝ}
    {f : ι → E₁ → E₂ → ℝ} {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂}
    (hf : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i)) :
    HasJointLipschitzGrad L (avgObj f) (avgGradX gx) (avgGradY gy) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨(hf i₀).pos, fun x y ↦ ?_, fun x y ↦ ?_, fun x x' y y' ↦ ?_, fun x x' y y' ↦ ?_⟩
  · have hmul := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (hf i).hasFDerivAt_x x y).const_mul (Fintype.card ι : ℝ)⁻¹
    rw [← map_sum, ← map_smul] at hmul
    exact hmul
  · have hmul := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (hf i).hasFDerivAt_y x y).const_mul (Fintype.card ι : ℝ)⁻¹
    rw [← map_sum, ← map_smul] at hmul
    exact hmul
  · let D : PiLp 2 fun _ : ι ↦ E₁ := WithLp.toLp 2 fun i ↦ gx i x y - gx i x' y'
    have hD : avgGradX gx x y - avgGradX gx x' y' = nodeAvg D := by
      simp [avgGradX_apply, nodeAvg_def, D, Finset.sum_sub_distrib, smul_sub]
    rw [hD]
    calc
      ‖nodeAvg D‖ ^ 2 ≤ (Fintype.card ι : ℝ)⁻¹ * ‖D‖ ^ 2 := norm_nodeAvg_sq_le D
      _ = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖gx i x y - gx i x' y'‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
      _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, L ^ 2 * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2) := by
        gcongr with i; exact (hf i).lipschitz_x_sq x x' y y'
      _ = L ^ 2 * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hcard_ne]
  · let D : PiLp 2 fun _ : ι ↦ E₂ := WithLp.toLp 2 fun i ↦ gy i x y - gy i x' y'
    have hD : avgGradY gy x y - avgGradY gy x' y' = nodeAvg D := by
      simp [avgGradY_apply, nodeAvg_def, D, Finset.sum_sub_distrib, smul_sub]
    rw [hD]
    calc
      ‖nodeAvg D‖ ^ 2 ≤ (Fintype.card ι : ℝ)⁻¹ * ‖D‖ ^ 2 := norm_nodeAvg_sq_le D
      _ = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖gy i x y - gy i x' y'‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
      _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, L ^ 2 * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2) := by
        gcongr with i; exact (hf i).lipschitz_y_sq x x' y y'
      _ = L ^ 2 * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hcard_ne]

end StrongConvexConcaveAndSmooth

section ConsensusGap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Squared spectral mixing rate `‖W - J‖₂²` of a gossip matrix `W`. -/
@[expose] noncomputable def spectralGapSq (W : Matrix ι ι ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - Matrix.completeConsensus ι)‖ ^ 2

/-- Definitional expansion of `spectralGapSq`. -/
theorem spectralGapSq_def (W : Matrix ι ι ℝ) :
    spectralGapSq W =
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - Matrix.completeConsensus ι)‖ ^ 2 := rfl

/-- The squared spectral mixing rate is nonnegative. -/
theorem spectralGapSq_nonneg (W : Matrix ι ι ℝ) : 0 ≤ spectralGapSq W := sq_nonneg _

/-- Graph mixing hypothesis: `W` is doubly stochastic with consensus gap `‖W - J‖₂² < 1`. -/
@[expose] def HasConsensusGap (W : Matrix ι ι ℝ) : Prop :=
  W ∈ doublyStochastic ℝ ι ∧ spectralGapSq W < 1

/-- Definitional equality for `HasConsensusGap`. -/
theorem hasConsensusGap_def (W : Matrix ι ι ℝ) :
    HasConsensusGap W =
      (W ∈ doublyStochastic ℝ ι ∧
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - Matrix.completeConsensus ι)‖ ^ 2 < 1) := rfl

/-- Characterization of `HasConsensusGap`. -/
@[simp] theorem hasConsensusGap_iff {W : Matrix ι ι ℝ} :
    HasConsensusGap W ↔ W ∈ doublyStochastic ℝ ι ∧ spectralGapSq W < 1 := Iff.rfl

/-- A matrix satisfying `HasConsensusGap` is doubly stochastic. -/
theorem HasConsensusGap.mem_doublyStochastic {W : Matrix ι ι ℝ} (hW : HasConsensusGap W) :
    W ∈ doublyStochastic ℝ ι := hW.1

/-- A matrix satisfying `HasConsensusGap` is a balanced consensus matrix. -/
theorem HasConsensusGap.isBalancedConsensus {W : Matrix ι ι ℝ} (hW : HasConsensusGap W) :
    W.IsBalancedConsensus := Matrix.IsBalancedConsensus.of_mem_doublyStochastic hW.1

/-- Strict contraction inequality `spectralGapSq W < 1` from `HasConsensusGap`. -/
theorem HasConsensusGap.spectralGapSq_lt_one {W : Matrix ι ι ℝ} (hW : HasConsensusGap W) :
    spectralGapSq W < 1 := hW.2

/-- Positivity of the consensus gap `1 - spectralGapSq W`. -/
theorem HasConsensusGap.one_sub_spectralGapSq_pos {W : Matrix ι ι ℝ} (hW : HasConsensusGap W) :
    0 < 1 - spectralGapSq W := sub_pos.mpr hW.2

/-- For any balanced consensus matrix `W`, `kronIdMap W` contracts the squared disagreement error
by at most `spectralGapSq W`. -/
theorem norm_kronIdMap_sub_constVec_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {W : Matrix ι ι ℝ} (hW : W.IsBalancedConsensus)
    (X : PiLp 2 fun _ : ι ↦ E) :
    ‖Matrix.kronIdMap W X - constVec (nodeAvg X)‖ ^ 2 ≤
      spectralGapSq W * ‖X - constVec (nodeAvg X)‖ ^ 2 := by
  rw [← kronIdMap_completeConsensus_eq_constVec_nodeAvg X,
    ← Matrix.kronIdMap_sub_completeConsensus_eq hW X]
  have hnorm := Matrix.norm_kronIdMap_le_l2OpNorm_mul_norm (W - Matrix.completeConsensus ι)
    (X - Matrix.kronIdMap (Matrix.completeConsensus ι) X)
  have hsq : ‖Matrix.kronIdMap (W - Matrix.completeConsensus ι)
      (X - Matrix.kronIdMap (Matrix.completeConsensus ι) X)‖ ^ 2 ≤
      (‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - Matrix.completeConsensus ι)‖ *
        ‖X - Matrix.kronIdMap (Matrix.completeConsensus ι) X‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow] at hsq
  simpa [spectralGapSq_def] using hsq

/-- Squared disagreement contraction written in terms of `nodeAvg (kronIdMap W X)`. -/
theorem norm_kronIdMap_sub_constVec_nodeAvg_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {W : Matrix ι ι ℝ} (hW : W.IsBalancedConsensus)
    (X : PiLp 2 fun _ : ι ↦ E) :
    ‖Matrix.kronIdMap W X - constVec (nodeAvg (Matrix.kronIdMap W X))‖ ^ 2 ≤
      spectralGapSq W * ‖X - constVec (nodeAvg X)‖ ^ 2 := by
  rw [nodeAvg_kronIdMap_of_isBalancedConsensus hW]
  exact norm_kronIdMap_sub_constVec_sq_le hW X

end ConsensusGap

/-! ### 3. Joint Saddle Operator, Strong Monotonicity, and Unique Saddle Point -/

section SaddleOperatorDefs

variable {ι E₁ E₂ : Type*}

/-- Joint primal-dual Hilbert product space equipped with the `L²` product norm and inner
product. -/
abbrev JointSpace (E₁ E₂ : Type*) := WithLp 2 (E₁ × E₂)

/-- Monotone saddle gradient operator `(x, y) ↦ (gx x y, -gy x y)` on `JointSpace E₁ E₂`. -/
@[expose] def saddleGrad [Neg E₂] (gx : E₁ → E₂ → E₁) (gy : E₁ → E₂ → E₂) (z : JointSpace E₁ E₂) :
    JointSpace E₁ E₂ :=
  WithLp.toLp 2 (gx (WithLp.ofLp z).1 (WithLp.ofLp z).2,
    -gy (WithLp.ofLp z).1 (WithLp.ofLp z).2)

/-- Definitional expansion of `saddleGrad`. -/
theorem saddleGrad_def [Neg E₂] (gx : E₁ → E₂ → E₁) (gy : E₁ → E₂ → E₂) :
    saddleGrad gx gy = fun z ↦
      WithLp.toLp 2 (gx (WithLp.ofLp z).1 (WithLp.ofLp z).2,
        -gy (WithLp.ofLp z).1 (WithLp.ofLp z).2) := rfl

/-- Pointwise evaluation of `saddleGrad`. -/
@[simp] theorem saddleGrad_apply [Neg E₂] (gx : E₁ → E₂ → E₁) (gy : E₁ → E₂ → E₂)
    (z : JointSpace E₁ E₂) :
    saddleGrad gx gy z =
      WithLp.toLp 2 (gx (WithLp.ofLp z).1 (WithLp.ofLp z).2,
        -gy (WithLp.ofLp z).1 (WithLp.ofLp z).2) := rfl

/-- Global average saddle gradient operator across all nodes in `ι`. -/
@[expose] noncomputable def avgSaddleGrad [Fintype ι] [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (gx : ι → E₁ → E₂ → E₁) (gy : ι → E₁ → E₂ → E₂)
    (z : JointSpace E₁ E₂) : JointSpace E₁ E₂ :=
  saddleGrad (avgGradX gx) (avgGradY gy) z

/-- Definitional expansion of `avgSaddleGrad`. -/
theorem avgSaddleGrad_def [Fintype ι] [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (gx : ι → E₁ → E₂ → E₁) (gy : ι → E₁ → E₂ → E₂) :
    avgSaddleGrad gx gy = saddleGrad (avgGradX gx) (avgGradY gy) := rfl

/-- Pointwise evaluation of `avgSaddleGrad`. -/
theorem avgSaddleGrad_apply [Fintype ι] [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (gx : ι → E₁ → E₂ → E₁) (gy : ι → E₁ → E₂ → E₂)
    (z : JointSpace E₁ E₂) :
    avgSaddleGrad gx gy z = saddleGrad (avgGradX gx) (avgGradY gy) z := rfl

end SaddleOperatorDefs

section SaddleOperatorProps

variable {ι E₁ E₂ : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Squared Lipschitz bound for the joint saddle gradient operator. -/
theorem norm_saddleGrad_sub_sq_le {L : ℝ} {f : E₁ → E₂ → ℝ}
    {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} (hsmooth : HasJointLipschitzGrad L f gx gy)
    (z z' : JointSpace E₁ E₂) :
    ‖saddleGrad gx gy z - saddleGrad gx gy z'‖ ^ 2 ≤ 2 * L ^ 2 * ‖z - z'‖ ^ 2 := by
  have h1 := hsmooth.lipschitz_x_sq (WithLp.ofLp z).1 (WithLp.ofLp z').1
    (WithLp.ofLp z).2 (WithLp.ofLp z').2
  have h2 := hsmooth.lipschitz_y_sq (WithLp.ofLp z).1 (WithLp.ofLp z').1
    (WithLp.ofLp z).2 (WithLp.ofLp z').2
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖gx (WithLp.ofLp z).1 (WithLp.ofLp z).2 - gx (WithLp.ofLp z').1 (WithLp.ofLp z').2‖ ^ 2 +
      ‖-gy (WithLp.ofLp z).1 (WithLp.ofLp z).2 - -gy (WithLp.ofLp z').1 (WithLp.ofLp z').2‖ ^ 2 ≤
    2 * L ^ 2 * (‖(WithLp.ofLp z).1 - (WithLp.ofLp z').1‖ ^ 2 +
      ‖(WithLp.ofLp z).2 - (WithLp.ofLp z').2‖ ^ 2)
  have hneg : ‖-gy (WithLp.ofLp z).1 (WithLp.ofLp z).2 -
      -gy (WithLp.ofLp z').1 (WithLp.ofLp z').2‖ =
      ‖gy (WithLp.ofLp z).1 (WithLp.ofLp z).2 - gy (WithLp.ofLp z').1 (WithLp.ofLp z').2‖ := by
    rw [sub_neg_eq_add, ← sub_eq_neg_add, norm_sub_rev]
  rw [hneg]
  linarith

/-- Non-squared Lipschitz bound `√2 * L` for the joint saddle gradient operator. -/
theorem norm_saddleGrad_sub_le {L : ℝ} {f : E₁ → E₂ → ℝ}
    {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} (hsmooth : HasJointLipschitzGrad L f gx gy)
    (z z' : JointSpace E₁ E₂) :
    ‖saddleGrad gx gy z - saddleGrad gx gy z'‖ ≤ Real.sqrt 2 * L * ‖z - z'‖ := by
  have hsq := norm_saddleGrad_sub_sq_le hsmooth z z'
  have hrhs_sq : (Real.sqrt 2 * L * ‖z - z'‖) ^ 2 = 2 * L ^ 2 * ‖z - z'‖ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hrhs_nn : 0 ≤ Real.sqrt 2 * L * ‖z - z'‖ := by have hL := hsmooth.pos.le; positivity
  nlinarith [norm_nonneg (saddleGrad gx gy z - saddleGrad gx gy z')]

/-- Strong monotonicity of `saddleGrad gx gy` from strong convexity-concavity and partial
differentiability. -/
theorem isStronglyMonotone_saddleGrad_of_hasFDerivAt {μ : ℝ} {f : E₁ → E₂ → ℝ}
    {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} (hconv : IsStronglyConvexConcave μ f)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y) :
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ μ (saddleGrad gx gy) := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
  intro z _ z' _
  set x := (WithLp.ofLp z).1
  set y := (WithLp.ofLp z).2
  set x' := (WithLp.ofLp z').1
  set y' := (WithLp.ofLp z').2
  have hx1 := add_inner_add_half_le_of_strongConvex (hconv.strongConvexOn y) (hdx x y) x'
  have hx2 := add_inner_add_half_le_of_strongConvex (hconv.strongConvexOn y') (hdx x' y') x
  have hy1 := le_add_inner_sub_half_of_strongConcave (hconv.strongConcaveOn x) (hdy x y) y'
  have hy2 := le_add_inner_sub_half_of_strongConcave (hconv.strongConcaveOn x') (hdy x' y') y
  rw [norm_sub_rev x' x] at hx1
  rw [norm_sub_rev y' y] at hy1
  have hix : ⟪gx x y - gx x' y', x - x'⟫_ℝ = -⟪gx x y, x' - x⟫_ℝ - ⟪gx x' y', x - x'⟫_ℝ := by
    rw [inner_sub_left, ← neg_sub x x', inner_neg_right]; ring
  have hiy : ⟪-gy x y - -gy x' y', y - y'⟫_ℝ = ⟪gy x y, y' - y⟫_ℝ + ⟪gy x' y', y - y'⟫_ℝ := by
    rw [inner_sub_left, inner_neg_left, inner_neg_left, ← neg_sub y y', inner_neg_right]; ring
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_inner_apply]
  change μ * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2) ≤
    ⟪gx x y - gx x' y', x - x'⟫_ℝ + ⟪-gy x y - -gy x' y', y - y'⟫_ℝ
  rw [hix, hiy]
  linarith

/-- Strong monotonicity of `saddleGrad gx gy` under strong convexity-concavity and smoothness. -/
theorem isStronglyMonotone_saddleGrad {μ L : ℝ} {f : E₁ → E₂ → ℝ}
    {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} (hconv : IsStronglyConvexConcave μ f)
    (hsmooth : HasJointLipschitzGrad L f gx gy) :
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ μ (saddleGrad gx gy) :=
  isStronglyMonotone_saddleGrad_of_hasFDerivAt hconv hsmooth.hasFDerivAt_x hsmooth.hasFDerivAt_y

/-- On `Set.univ`, a variational inequality solution is precisely a zero of the operator. -/
theorem isVariationalInequalitySol_univ_iff_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : E → E} {z : E} :
    GameTheory.IsVariationalInequalitySol Set.univ G z ↔ G z = 0 := by
  rw [GameTheory.isVariationalInequalitySol_iff]
  constructor
  · rintro ⟨-, h⟩
    have hneg := h (z - G z) (Set.mem_univ _)
    rw [sub_sub_cancel_left, inner_neg_right, real_inner_self_eq_norm_sq] at hneg
    have hsq : ‖G z‖ ^ 2 ≤ 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  · intro hz
    exact ⟨Set.mem_univ z, fun w _ ↦ by simp [hz]⟩

/-- First-order saddle-point characterization from strong convexity-concavity and partial
differentiability. -/
theorem isSaddlePointOn_iff_saddleGrad_eq_zero_of_hasFDerivAt {μ : ℝ} {f : E₁ → E₂ → ℝ}
    {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} (hconv : IsStronglyConvexConcave μ f)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y)
    (xStar : E₁) (yStar : E₂) :
    IsSaddlePointOn Set.univ Set.univ f xStar yStar ↔
      saddleGrad gx gy (WithLp.toLp 2 (xStar, yStar)) = 0 := by
  constructor
  · intro h
    have hmin : IsMinOn (fun x ↦ f x yStar) Set.univ xStar :=
      fun x _ ↦ h x (Set.mem_univ x) yStar (Set.mem_univ yStar)
    have hmax : IsMaxOn (fun y ↦ f xStar y) Set.univ yStar :=
      fun y _ ↦ h xStar (Set.mem_univ xStar) y (Set.mem_univ y)
    have hgx_sl := (hmin.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero (hdx xStar yStar)
    have hgy_sl := (hmax.isLocalMax Filter.univ_mem).hasFDerivAt_eq_zero (hdy xStar yStar)
    have hgx : gx xStar yStar = 0 := by
      simpa [innerSL_apply_apply] using DFunLike.congr_fun hgx_sl (gx xStar yStar)
    have hgy : gy xStar yStar = 0 := by
      simpa [innerSL_apply_apply] using DFunLike.congr_fun hgy_sl (gy xStar yStar)
    apply (WithLp.ofLp_injective 2).eq_iff.mp
    simp [saddleGrad_apply, hgx, hgy]
  · intro h0
    have hpair : (gx xStar yStar, -gy xStar yStar) = (0, 0) := by
      simpa [saddleGrad_apply] using congrArg WithLp.ofLp h0
    have hgx : gx xStar yStar = 0 := congrArg Prod.fst hpair
    have hgy : gy xStar yStar = 0 := neg_eq_zero.mp (congrArg Prod.snd hpair)
    intro x _ y _
    have hx := add_inner_add_half_le_of_strongConvex (hconv.strongConvexOn yStar)
      (hdx xStar yStar) x
    have hy := le_add_inner_sub_half_of_strongConcave (hconv.strongConcaveOn xStar)
      (hdy xStar yStar) y
    rw [hgx, inner_zero_left, add_zero] at hx
    rw [hgy, inner_zero_left, add_zero] at hy
    have hμ := hconv.pos.le
    nlinarith [sq_nonneg ‖y - yStar‖, sq_nonneg ‖x - xStar‖]

/-- First-order saddle-point characterization under strong convexity-concavity and smoothness. -/
theorem isSaddlePointOn_iff_saddleGrad_eq_zero {μ L : ℝ} {f : E₁ → E₂ → ℝ}
    {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} (hconv : IsStronglyConvexConcave μ f)
    (hsmooth : HasJointLipschitzGrad L f gx gy) (xStar : E₁) (yStar : E₂) :
    IsSaddlePointOn Set.univ Set.univ f xStar yStar ↔
      saddleGrad gx gy (WithLp.toLp 2 (xStar, yStar)) = 0 :=
  isSaddlePointOn_iff_saddleGrad_eq_zero_of_hasFDerivAt hconv
    hsmooth.hasFDerivAt_x hsmooth.hasFDerivAt_y xStar yStar

/-- Saddle points of a smooth strongly convex-concave objective coincide with unconstrained
variational inequality solutions of `saddleGrad gx gy`. -/
theorem isSaddlePointOn_iff_isVariationalInequalitySol {μ L : ℝ} {f : E₁ → E₂ → ℝ}
    {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} (hconv : IsStronglyConvexConcave μ f)
    (hsmooth : HasJointLipschitzGrad L f gx gy) (zStar : JointSpace E₁ E₂) :
    IsSaddlePointOn Set.univ Set.univ f (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2 ↔
      GameTheory.IsVariationalInequalitySol Set.univ (saddleGrad gx gy) zStar := by
  rw [isSaddlePointOn_iff_saddleGrad_eq_zero hconv hsmooth,
    isVariationalInequalitySol_univ_iff_eq_zero]

/-- Unique existence of the saddle point for a smooth strongly convex-concave minimax objective on
a product of real Hilbert spaces. -/
theorem existsUnique_saddlePoint_single [CompleteSpace E₁] [CompleteSpace E₂]
    {μ L : ℝ} {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    (hconv : IsStronglyConvexConcave μ f) (hsmooth : HasJointLipschitzGrad L f gx gy) :
    ∃! zStar : JointSpace E₁ E₂,
      IsSaddlePointOn Set.univ Set.univ f (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2 ∧
        saddleGrad gx gy zStar = 0 := by
  have hlip : ∀ z ∈ (Set.univ : Set (JointSpace E₁ E₂)),
      ∀ z' ∈ (Set.univ : Set (JointSpace E₁ E₂)),
        ‖saddleGrad gx gy z - saddleGrad gx gy z'‖ ≤
          max μ (Real.sqrt 2 * L) * ‖z - z'‖ := fun z _ z' _ ↦
    (norm_saddleGrad_sub_le hsmooth z z').trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  obtain ⟨zStar, hzStar, huniq⟩ :=
    GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      (K := (Set.univ : Set (JointSpace E₁ E₂))) Set.univ_nonempty isComplete_univ convex_univ
      hconv.pos (le_max_left _ _) (isStronglyMonotone_saddleGrad hconv hsmooth) hlip
  refine ⟨zStar, ⟨(isSaddlePointOn_iff_isVariationalInequalitySol hconv hsmooth zStar).mpr hzStar,
    isVariationalInequalitySol_univ_iff_eq_zero.mp hzStar⟩, fun z hz ↦ ?_⟩
  exact huniq z ((isSaddlePointOn_iff_isVariationalInequalitySol hconv hsmooth z).mp hz.1)

/-- Unique existence of the global saddle point of `avgObj f` under nodewise strong
convexity-concavity and joint smoothness on real Hilbert spaces. -/
theorem existsUnique_saddlePoint [Fintype ι] [Nonempty ι] [CompleteSpace E₁] [CompleteSpace E₂]
    {μ L : ℝ} {f : ι → E₁ → E₂ → ℝ} {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂}
    (hconv : ∀ i, IsStronglyConvexConcave μ (f i))
    (hsmooth : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i)) :
    ∃! zStar : JointSpace E₁ E₂,
      IsSaddlePointOn Set.univ Set.univ (avgObj f)
        (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2 ∧
        avgSaddleGrad gx gy zStar = 0 := by
  simpa only [avgSaddleGrad_apply] using
    existsUnique_saddlePoint_single
      (isStronglyConvexConcave_avgObj hconv) (hasJointLipschitzGrad_avgObj hsmooth)

end SaddleOperatorProps

/-! ### 4. Proximal Surrogate Objective -/

section Surrogate

variable {E₁ E₂ : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Repaired proximal-gradient-tracking surrogate objective with concave dual regularization
`-(1 / (2 * γ)) * ‖y - yk‖ ^ 2`. -/
@[expose] noncomputable def surrogateObj (f : E₁ → E₂ → ℝ) (gx : E₁ → E₂ → E₁) (gy : E₁ → E₂ → E₂)
    (γ : ℝ) (xk pk : E₁) (yk qk : E₂) (x : E₁) (y : E₂) : ℝ :=
  f x y + (1 / (2 * γ)) * ‖x - xk‖ ^ 2 - (1 / (2 * γ)) * ‖y - yk‖ ^ 2 +
    ⟪pk - gx xk yk, x - xk⟫_ℝ + ⟪qk - gy xk yk, y - yk⟫_ℝ

/-- Definitional expansion of `surrogateObj`. -/
theorem surrogateObj_def (f : E₁ → E₂ → ℝ) (gx : E₁ → E₂ → E₁) (gy : E₁ → E₂ → E₂)
    (γ : ℝ) (xk pk : E₁) (yk qk : E₂) :
    surrogateObj f gx gy γ xk pk yk qk = fun x y ↦
      f x y + (1 / (2 * γ)) * ‖x - xk‖ ^ 2 - (1 / (2 * γ)) * ‖y - yk‖ ^ 2 +
        ⟪pk - gx xk yk, x - xk⟫_ℝ + ⟪qk - gy xk yk, y - yk⟫_ℝ := rfl

/-- Pointwise evaluation of `surrogateObj`. -/
@[simp] theorem surrogateObj_apply (f : E₁ → E₂ → ℝ) (gx : E₁ → E₂ → E₁) (gy : E₁ → E₂ → E₂)
    (γ : ℝ) (xk pk : E₁) (yk qk : E₂) (x : E₁) (y : E₂) :
    surrogateObj f gx gy γ xk pk yk qk x y =
      f x y + (1 / (2 * γ)) * ‖x - xk‖ ^ 2 - (1 / (2 * γ)) * ‖y - yk‖ ^ 2 +
        ⟪pk - gx xk yk, x - xk⟫_ℝ + ⟪qk - gy xk yk, y - yk⟫_ℝ := rfl

/-- Literal source surrogate objective with a positive sign on the dual quadratic penalty
`+(1 / (2 * γ)) * ‖y - yk‖ ^ 2`. -/
@[expose]
noncomputable def sourceSurrogateObj (f : E₁ → E₂ → ℝ) (gx : E₁ → E₂ → E₁) (gy : E₁ → E₂ → E₂)
    (γ : ℝ) (xk pk : E₁) (yk qk : E₂) (x : E₁) (y : E₂) : ℝ :=
  f x y + (1 / (2 * γ)) * ‖x - xk‖ ^ 2 + (1 / (2 * γ)) * ‖y - yk‖ ^ 2 +
    ⟪pk - gx xk yk, x - xk⟫_ℝ + ⟪qk - gy xk yk, y - yk⟫_ℝ

/-- Definitional expansion of `sourceSurrogateObj`. -/
theorem sourceSurrogateObj_def (f : E₁ → E₂ → ℝ) (gx : E₁ → E₂ → E₁) (gy : E₁ → E₂ → E₂)
    (γ : ℝ) (xk pk : E₁) (yk qk : E₂) :
    sourceSurrogateObj f gx gy γ xk pk yk qk = fun x y ↦
      f x y + (1 / (2 * γ)) * ‖x - xk‖ ^ 2 + (1 / (2 * γ)) * ‖y - yk‖ ^ 2 +
        ⟪pk - gx xk yk, x - xk⟫_ℝ + ⟪qk - gy xk yk, y - yk⟫_ℝ := rfl

/-- Pointwise evaluation of `sourceSurrogateObj`. -/
@[simp] theorem sourceSurrogateObj_apply (f : E₁ → E₂ → ℝ) (gx : E₁ → E₂ → E₁)
    (gy : E₁ → E₂ → E₂) (γ : ℝ) (xk pk : E₁) (yk qk : E₂) (x : E₁) (y : E₂) :
    sourceSurrogateObj f gx gy γ xk pk yk qk x y =
      f x y + (1 / (2 * γ)) * ‖x - xk‖ ^ 2 + (1 / (2 * γ)) * ‖y - yk‖ ^ 2 +
        ⟪pk - gx xk yk, x - xk⟫_ℝ + ⟪qk - gy xk yk, y - yk⟫_ℝ := rfl

private lemma convexOn_inner_add_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) (c : ℝ) : ConvexOn ℝ Set.univ (fun x : E ↦ ⟪a, x⟫_ℝ + c) :=
  ((innerSL ℝ a).toLinearMap.convexOn convex_univ).add (convexOn_const c convex_univ)

private lemma concaveOn_inner_add_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) (c : ℝ) : ConcaveOn ℝ Set.univ (fun x : E ↦ ⟪a, x⟫_ℝ + c) :=
  ((innerSL ℝ a).toLinearMap.concaveOn convex_univ).add (concaveOn_const c convex_univ)

/-- The repaired surrogate objective is `(μ + 1 / γ)`-strongly convex in `x` and
`(μ + 1 / γ)`-strongly concave in `y`. -/
theorem isStronglyConvexConcave_surrogateObj {μ γ : ℝ} {f : E₁ → E₂ → ℝ}
    {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} (hconv : IsStronglyConvexConcave μ f) (hγ : 0 < γ)
    (xk pk : E₁) (yk qk : E₂) :
    IsStronglyConvexConcave (μ + 1 / γ) (surrogateObj f gx gy γ xk pk yk qk) := by
  have hγ_ne : γ ≠ 0 := hγ.ne'
  refine ⟨by linarith [hconv.pos, one_div_pos.mpr hγ], fun y ↦ ?_, fun x ↦ ?_⟩
  · rw [strongConvexOn_iff_convex]
    have hf := strongConvexOn_iff_convex.mp (hconv.strongConvexOn y)
    have haff := convexOn_inner_add_const (pk - gx xk yk - γ⁻¹ • xk)
      ((1 / (2 * γ)) * ‖xk‖ ^ 2 - (1 / (2 * γ)) * ‖y - yk‖ ^ 2 -
        ⟪pk - gx xk yk, xk⟫_ℝ + ⟪qk - gy xk yk, y - yk⟫_ℝ)
    convert hf.add haff using 1
    ext x
    simp only [surrogateObj_apply, Pi.add_apply, norm_sub_sq_real, inner_sub_right,
      inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    rw [real_inner_comm xk x]; field_simp [hγ_ne]; ring
  · rw [strongConcaveOn_iff_convex]
    have hf := strongConcaveOn_iff_convex.mp (hconv.strongConcaveOn x)
    have haff := concaveOn_inner_add_const (qk - gy xk yk + γ⁻¹ • yk)
      ((1 / (2 * γ)) * ‖x - xk‖ ^ 2 - (1 / (2 * γ)) * ‖yk‖ ^ 2 +
        ⟪pk - gx xk yk, x - xk⟫_ℝ - ⟪qk - gy xk yk, yk⟫_ℝ)
    convert hf.add haff using 1
    ext y
    simp only [surrogateObj_apply, Pi.add_apply, norm_sub_sq_real, inner_sub_right,
      inner_add_left, inner_smul_left, RCLike.conj_to_real]
    rw [real_inner_comm yk y]; field_simp [hγ_ne]; ring

private lemma hasFDerivAt_quad_prox {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ : ℝ) (hγ : γ ≠ 0) (c u : E) :
    HasFDerivAt (fun v : E ↦ (1 / (2 * γ)) * ‖v - c‖ ^ 2)
      (innerSL ℝ (γ⁻¹ • (u - c))) u := by
  have hsub : HasFDerivAt (fun v : E ↦ v - c) (ContinuousLinearMap.id ℝ E) u :=
    (hasFDerivAt_id u).sub_const c
  refine (hsub.norm_sq.const_mul (1 / (2 * γ))).congr_fderiv ?_
  ext w
  simp only [smul_apply, ContinuousLinearMap.comp_id, innerSL_apply_apply, real_inner_smul_left,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [hγ]

/-- Exact saddle-point optimality condition for `surrogateObj`: `(x', y')` is a saddle point if
and only if it satisfies the implicit proximal-gradient-tracking fixed-point equations. -/
theorem isSaddlePointOn_surrogateObj_iff {μ L γ : ℝ} {f : E₁ → E₂ → ℝ}
    {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} (hconv : IsStronglyConvexConcave μ f)
    (hsmooth : HasJointLipschitzGrad L f gx gy) (hγ : 0 < γ)
    (xk pk : E₁) (yk qk : E₂) (x' : E₁) (y' : E₂) :
    IsSaddlePointOn Set.univ Set.univ (surrogateObj f gx gy γ xk pk yk qk) x' y' ↔
      x' = xk - γ • (gx x' y' + pk - gx xk yk) ∧
        y' = yk + γ • (gy x' y' + qk - gy xk yk) := by
  have hγ_ne : γ ≠ 0 := hγ.ne'
  let gx' : E₁ → E₂ → E₁ := fun x y ↦ gx x y + γ⁻¹ • (x - xk) + (pk - gx xk yk)
  let gy' : E₁ → E₂ → E₂ := fun x y ↦ gy x y - γ⁻¹ • (y - yk) + (qk - gy xk yk)
  have hdx : ∀ x y,
      HasFDerivAt (fun u ↦ surrogateObj f gx gy γ xk pk yk qk u y) (innerSL ℝ (gx' x y)) x := by
    intro x y
    have h4 : HasFDerivAt (fun u : E₁ ↦ ⟪pk - gx xk yk, u - xk⟫_ℝ)
        (innerSL ℝ (pk - gx xk yk)) x :=
      ((innerSL ℝ (pk - gx xk yk)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const xk)).congr_fderiv (ContinuousLinearMap.comp_id _)
    refine (((((hsmooth.hasFDerivAt_x x y).add (hasFDerivAt_quad_prox γ hγ_ne xk x)).sub
      (hasFDerivAt_const _ x)).add h4).add (hasFDerivAt_const _ x)).congr_fderiv ?_
    ext w; simp [gx']
  have hdy : ∀ x y,
      HasFDerivAt (fun v ↦ surrogateObj f gx gy γ xk pk yk qk x v) (innerSL ℝ (gy' x y)) y := by
    intro x y
    have h5 : HasFDerivAt (fun v : E₂ ↦ ⟪qk - gy xk yk, v - yk⟫_ℝ)
        (innerSL ℝ (qk - gy xk yk)) y :=
      ((innerSL ℝ (qk - gy xk yk)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub_const yk)).congr_fderiv (ContinuousLinearMap.comp_id _)
    refine (((((hsmooth.hasFDerivAt_y x y).add (hasFDerivAt_const _ y)).sub
      (hasFDerivAt_quad_prox γ hγ_ne yk y)).add (hasFDerivAt_const _ y)).add h5).congr_fderiv ?_
    ext w; simp [gy']
  rw [isSaddlePointOn_iff_saddleGrad_eq_zero_of_hasFDerivAt
    (isStronglyConvexConcave_surrogateObj hconv hγ xk pk yk qk) hdx hdy x' y']
  have hzero_iff : saddleGrad gx' gy' (WithLp.toLp 2 (x', y')) = 0 ↔
      gx' x' y' = 0 ∧ gy' x' y' = 0 := by
    constructor
    · intro h
      have hp : (gx' x' y', -gy' x' y') = (0, 0) := by
        simpa [saddleGrad_apply] using congrArg WithLp.ofLp h
      exact ⟨congrArg Prod.fst hp, neg_eq_zero.mp (congrArg Prod.snd hp)⟩
    · rintro ⟨hx, hy⟩
      exact (WithLp.ofLp_injective 2).eq_iff.mp (by simp [saddleGrad_apply, hx, hy])
  rw [hzero_iff]
  constructor
  · rintro ⟨hx, hy⟩
    refine ⟨?_, ?_⟩
    · have h1 : γ⁻¹ • (x' - xk) = -(gx x' y' + pk - gx xk yk) := by
        dsimp only [gx'] at hx
        exact eq_neg_of_add_eq_zero_left (by rw [← hx]; abel)
      have h2 : x' - xk = -(γ • (gx x' y' + pk - gx xk yk)) := by
        rw [← smul_neg, ← h1, smul_smul, mul_inv_cancel₀ hγ_ne, one_smul]
      calc x' = xk + (x' - xk) := by abel
        _ = xk - γ • (gx x' y' + pk - gx xk yk) := by rw [h2]; abel
    · have h1 : γ⁻¹ • (y' - yk) = gy x' y' + qk - gy xk yk := by
        dsimp only [gy'] at hy
        exact (sub_eq_zero.mp (by rw [← hy]; abel)).symm
      have h2 : y' - yk = γ • (gy x' y' + qk - gy xk yk) := by
        rw [← h1, smul_smul, mul_inv_cancel₀ hγ_ne, one_smul]
      calc y' = yk + (y' - yk) := by abel
        _ = yk + γ • (gy x' y' + qk - gy xk yk) := by rw [h2]
  · rintro ⟨hx, hy⟩
    refine ⟨?_, ?_⟩
    · have hx' : x' - xk = -(γ • (gx x' y' + pk - gx xk yk)) := by
        calc x' - xk = (xk - γ • (gx x' y' + pk - gx xk yk)) - xk := by rw [← hx]
          _ = -(γ • (gx x' y' + pk - gx xk yk)) := by abel
      dsimp only [gx']
      rw [hx', smul_neg, smul_smul, inv_mul_cancel₀ hγ_ne, one_smul]; abel
    · have hy' : y' - yk = γ • (gy x' y' + qk - gy xk yk) := by
        calc y' - yk = (yk + γ • (gy x' y' + qk - gy xk yk)) - yk := by rw [← hy]
          _ = γ • (gy x' y' + qk - gy xk yk) := by abel
      dsimp only [gy']
      rw [hy', smul_smul, inv_mul_cancel₀ hγ_ne, one_smul]; abel

end Surrogate

/-! ### 5. Stacked Gradients, DOGT Recursion, Average Conservation, and Optimality Gap -/

section StackedGradients

variable {ι E₁ E₂ : Type*}

/-- Stacked joint saddle gradient evaluated nodewise on a stacked primal-dual vector `Z`. -/
@[expose] def stackedGrad [Neg E₂] (gx : ι → E₁ → E₂ → E₁) (gy : ι → E₁ → E₂ → E₂)
    (Z : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂ :=
  WithLp.toLp 2 fun i ↦ saddleGrad (gx i) (gy i) (Z i)

/-- Definitional expansion of `stackedGrad`. -/
theorem stackedGrad_def [Neg E₂] (gx : ι → E₁ → E₂ → E₁) (gy : ι → E₁ → E₂ → E₂) :
    stackedGrad gx gy = fun Z ↦ WithLp.toLp 2 fun i ↦ saddleGrad (gx i) (gy i) (Z i) := rfl

/-- Nodewise evaluation of `stackedGrad`. -/
@[simp] theorem stackedGrad_apply [Neg E₂] (gx : ι → E₁ → E₂ → E₁) (gy : ι → E₁ → E₂ → E₂)
    (Z : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) (i : ι) :
    stackedGrad gx gy Z i = saddleGrad (gx i) (gy i) (Z i) := rfl

/-- Stacked primal partial gradients evaluated nodewise on `Z`. -/
@[expose] def stackedGradX (gx : ι → E₁ → E₂ → E₁) (Z : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) :
    PiLp 2 fun _ : ι ↦ E₁ :=
  WithLp.toLp 2 fun i ↦ gx i (WithLp.ofLp (Z i)).1 (WithLp.ofLp (Z i)).2

/-- Definitional expansion of `stackedGradX`. -/
theorem stackedGradX_def (gx : ι → E₁ → E₂ → E₁) :
    stackedGradX gx = fun Z ↦
      WithLp.toLp 2 fun i ↦ gx i (WithLp.ofLp (Z i)).1 (WithLp.ofLp (Z i)).2 := rfl

/-- Nodewise evaluation of `stackedGradX`. -/
@[simp] theorem stackedGradX_apply (gx : ι → E₁ → E₂ → E₁)
    (Z : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) (i : ι) :
    stackedGradX gx Z i = gx i (WithLp.ofLp (Z i)).1 (WithLp.ofLp (Z i)).2 := rfl

/-- Stacked dual partial gradients evaluated nodewise on `Z`. -/
@[expose] def stackedGradY (gy : ι → E₁ → E₂ → E₂) (Z : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) :
    PiLp 2 fun _ : ι ↦ E₂ :=
  WithLp.toLp 2 fun i ↦ gy i (WithLp.ofLp (Z i)).1 (WithLp.ofLp (Z i)).2

/-- Definitional expansion of `stackedGradY`. -/
theorem stackedGradY_def (gy : ι → E₁ → E₂ → E₂) :
    stackedGradY gy = fun Z ↦
      WithLp.toLp 2 fun i ↦ gy i (WithLp.ofLp (Z i)).1 (WithLp.ofLp (Z i)).2 := rfl

/-- Nodewise evaluation of `stackedGradY`. -/
@[simp] theorem stackedGradY_apply (gy : ι → E₁ → E₂ → E₂)
    (Z : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) (i : ι) :
    stackedGradY gy Z i = gy i (WithLp.ofLp (Z i)).1 (WithLp.ofLp (Z i)).2 := rfl

end StackedGradients

section StackedGradientBounds

variable {ι E₁ E₂ : Type*} [Fintype ι]
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- On a consensus stack `constVec z`, the node average of `stackedGrad` equals
`avgSaddleGrad gx gy z`. -/
theorem nodeAvg_stackedGrad_constVec (gx : ι → E₁ → E₂ → E₁) (gy : ι → E₁ → E₂ → E₂)
    (z : JointSpace E₁ E₂) :
    nodeAvg (stackedGrad gx gy (constVec (ι := ι) z)) = avgSaddleGrad gx gy z := by
  apply (WithLp.ofLp_injective 2).eq_iff.mp
  apply Prod.ext
  · simp [nodeAvg_def, avgSaddleGrad_apply, saddleGrad_apply, avgGradX_apply,
      WithLp.ofLp_smul, WithLp.ofLp_sum, Prod.fst_sum]
  · simp [nodeAvg_def, avgSaddleGrad_apply, saddleGrad_apply, avgGradY_apply,
      WithLp.ofLp_smul, WithLp.ofLp_sum, Prod.snd_sum]

/-- Squared Lipschitz bound for the stacked nodewise saddle gradient. -/
theorem norm_stackedGrad_sub_sq_le {L : ℝ} {f : ι → E₁ → E₂ → ℝ}
    {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂}
    (hsmooth : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i))
    (Z Z' : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) :
    ‖stackedGrad gx gy Z - stackedGrad gx gy Z'‖ ^ 2 ≤ 2 * L ^ 2 * ‖Z - Z'‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [PiLp.sub_apply, stackedGrad_apply] using
    norm_saddleGrad_sub_sq_le (hsmooth i) (Z i) (Z' i)

/-- Consensus-error bound between the average of local gradients at `Z` and the global saddle
gradient at `nodeAvg Z`. -/
theorem norm_nodeAvg_stackedGrad_sub_avgSaddleGrad_sq_le {L : ℝ}
    {f : ι → E₁ → E₂ → ℝ} {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂}
    (hsmooth : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i))
    (Z : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) :
    ‖nodeAvg (stackedGrad gx gy Z) - avgSaddleGrad gx gy (nodeAvg Z)‖ ^ 2 ≤
      2 * L ^ 2 / (Fintype.card ι : ℝ) * ‖Z - constVec (nodeAvg Z)‖ ^ 2 := by
  rw [← nodeAvg_stackedGrad_constVec gx gy (nodeAvg Z), ← nodeAvg_sub]
  calc
    ‖nodeAvg (stackedGrad gx gy Z - stackedGrad gx gy (constVec (nodeAvg Z)))‖ ^ 2
        ≤ (Fintype.card ι : ℝ)⁻¹ *
            ‖stackedGrad gx gy Z - stackedGrad gx gy (constVec (nodeAvg Z))‖ ^ 2 :=
      norm_nodeAvg_sq_le _
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * (2 * L ^ 2 * ‖Z - constVec (nodeAvg Z)‖ ^ 2) := by
      gcongr; exact norm_stackedGrad_sub_sq_le hsmooth Z (constVec (nodeAvg Z))
    _ = 2 * L ^ 2 / (Fintype.card ι : ℝ) * ‖Z - constVec (nodeAvg Z)‖ ^ 2 := by
      rw [div_eq_mul_inv]; ring

end StackedGradientBounds

section DOGTRecursion

variable {ι E₁ E₂ : Type*} [Fintype ι]
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
variable (W : Matrix ι ι ℝ) (gx : ι → E₁ → E₂ → E₁) (gy : ι → E₁ → E₂ → E₂)
variable (γ : ℝ) (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂)

/-- Joint recursive state `(Z_k, Z_{k-1}, R_k)` of the Distributed Optimistic Gradient Tracking
(DOGT) algorithm with mixing matrix `W`, step size `γ`, and initial point `z0`. -/
@[expose] noncomputable def dogtState :
    ℕ → (PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) ×
        (PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) ×
        (PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂)
  | 0 => (z0, z0, stackedGrad gx gy z0)
  | k + 1 =>
    let st := dogtState k
    let znext := Matrix.kronIdMap W
      (st.1 - γ • (st.2.2 + stackedGrad gx gy st.1 - stackedGrad gx gy st.2.1))
    let rnext := Matrix.kronIdMap W
      (st.2.2 + stackedGrad gx gy znext - stackedGrad gx gy st.1)
    (znext, st.1, rnext)

/-- Joint primal-dual DOGT iterate `Z_k`. -/
@[expose] noncomputable def dogtZ (k : ℕ) : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂ :=
  (dogtState W gx gy γ z0 k).1

/-- Previous joint DOGT iterate `Z_{k-1}`, with `Z_{-1} = z0` at `k = 0`. -/
@[expose] noncomputable def dogtZPrev (k : ℕ) : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂ :=
  (dogtState W gx gy γ z0 k).2.1

/-- Joint gradient-tracking DOGT iterate `R_k = (P_k, -Q_k)`. -/
@[expose] noncomputable def dogtR (k : ℕ) : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂ :=
  (dogtState W gx gy γ z0 k).2.2

/-- Initial joint DOGT iterate equals `z0`. -/
@[simp] theorem dogtZ_zero : dogtZ W gx gy γ z0 0 = z0 := rfl

/-- Initial previous joint DOGT iterate equals `z0`. -/
@[simp] theorem dogtZPrev_zero : dogtZPrev W gx gy γ z0 0 = z0 := rfl

/-- Initial joint gradient-tracking iterate equals `stackedGrad gx gy z0`. -/
@[simp] theorem dogtR_zero : dogtR W gx gy γ z0 0 = stackedGrad gx gy z0 := rfl

/-- For `k + 1`, the previous iterate `dogtZPrev` equals `dogtZ` at `k`. -/
@[simp] theorem dogtZPrev_succ (k : ℕ) :
    dogtZPrev W gx gy γ z0 (k + 1) = dogtZ W gx gy γ z0 k := rfl

/-- One-step DOGT update for the joint primal-dual iterate `Z_{k+1}`. -/
theorem dogtZ_succ (k : ℕ) :
    dogtZ W gx gy γ z0 (k + 1) =
      Matrix.kronIdMap W
        (dogtZ W gx gy γ z0 k -
          γ • (dogtR W gx gy γ z0 k +
            stackedGrad gx gy (dogtZ W gx gy γ z0 k) -
            stackedGrad gx gy (dogtZPrev W gx gy γ z0 k))) := rfl

/-- One-step DOGT update for the joint gradient-tracking iterate `R_{k+1}`. -/
theorem dogtR_succ (k : ℕ) :
    dogtR W gx gy γ z0 (k + 1) =
      Matrix.kronIdMap W
        (dogtR W gx gy γ z0 k +
          stackedGrad gx gy (dogtZ W gx gy γ z0 (k + 1)) -
          stackedGrad gx gy (dogtZ W gx gy γ z0 k)) := rfl

/-- Primal component `X_k` of the DOGT iterate `Z_k`. -/
@[expose] noncomputable def dogtX (k : ℕ) : PiLp 2 fun _ : ι ↦ E₁ :=
  WithLp.toLp 2 fun i ↦ (WithLp.ofLp (dogtZ W gx gy γ z0 k i)).1

/-- Dual component `Y_k` of the DOGT iterate `Z_k`. -/
@[expose] noncomputable def dogtY (k : ℕ) : PiLp 2 fun _ : ι ↦ E₂ :=
  WithLp.toLp 2 fun i ↦ (WithLp.ofLp (dogtZ W gx gy γ z0 k i)).2

/-- Primal gradient-tracking component `P_k` of `R_k`. -/
@[expose] noncomputable def dogtP (k : ℕ) : PiLp 2 fun _ : ι ↦ E₁ :=
  WithLp.toLp 2 fun i ↦ (WithLp.ofLp (dogtR W gx gy γ z0 k i)).1

/-- Dual gradient-tracking component `Q_k` given by negating the second block of `R_k`. -/
@[expose] noncomputable def dogtQ (k : ℕ) : PiLp 2 fun _ : ι ↦ E₂ :=
  WithLp.toLp 2 fun i ↦ -(WithLp.ofLp (dogtR W gx gy γ z0 k i)).2

/-- Nodewise evaluation of `dogtX`. -/
@[simp] theorem dogtX_apply (k : ℕ) (i : ι) :
    dogtX W gx gy γ z0 k i = (WithLp.ofLp (dogtZ W gx gy γ z0 k i)).1 := rfl

/-- Nodewise evaluation of `dogtY`. -/
@[simp] theorem dogtY_apply (k : ℕ) (i : ι) :
    dogtY W gx gy γ z0 k i = (WithLp.ofLp (dogtZ W gx gy γ z0 k i)).2 := rfl

/-- Nodewise evaluation of `dogtP`. -/
@[simp] theorem dogtP_apply (k : ℕ) (i : ι) :
    dogtP W gx gy γ z0 k i = (WithLp.ofLp (dogtR W gx gy γ z0 k i)).1 := rfl

/-- Nodewise evaluation of `dogtQ`. -/
@[simp] theorem dogtQ_apply (k : ℕ) (i : ι) :
    dogtQ W gx gy γ z0 k i = -(WithLp.ofLp (dogtR W gx gy γ z0 k i)).2 := rfl

/-- Initial primal gradient-tracking variable equals `stackedGradX gx z0`. -/
@[simp] theorem dogtP_zero : dogtP W gx gy γ z0 0 = stackedGradX gx z0 := by ext i; rfl

/-- Initial dual gradient-tracking variable equals `stackedGradY gy z0`. -/
@[simp] theorem dogtQ_zero : dogtQ W gx gy γ z0 0 = stackedGradY gy z0 := by
  ext i; simp [dogtQ_apply, dogtR_zero, stackedGrad_apply, saddleGrad_apply, stackedGradY_apply]

/-- Componentwise primal DOGT update `X_{k+1} = W (X_k - γ (P_k + ∇_x F_k - ∇_x F_{k-1}))`. -/
theorem dogtX_succ (k : ℕ) :
    dogtX W gx gy γ z0 (k + 1) =
      Matrix.kronIdMap W
        (dogtX W gx gy γ z0 k -
          γ • (dogtP W gx gy γ z0 k +
            stackedGradX gx (dogtZ W gx gy γ z0 k) -
            stackedGradX gx (dogtZPrev W gx gy γ z0 k))) := by
  ext i
  rw [dogtX_apply, dogtZ_succ, Matrix.kronIdMap_apply, Matrix.kronIdMap_apply]
  simp only [WithLp.ofLp_sum, Prod.fst_sum, WithLp.ofLp_smul, Prod.smul_fst,
    PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sub, WithLp.ofLp_add,
    Prod.fst_sub, Prod.fst_add, dogtX_apply, dogtP_apply, stackedGrad_apply, saddleGrad_apply,
    stackedGradX_apply]

/-- Componentwise dual DOGT update `Y_{k+1} = W (Y_k + γ (Q_k + ∇_y F_k - ∇_y F_{k-1}))`. -/
theorem dogtY_succ (k : ℕ) :
    dogtY W gx gy γ z0 (k + 1) =
      Matrix.kronIdMap W
        (dogtY W gx gy γ z0 k +
          γ • (dogtQ W gx gy γ z0 k +
            stackedGradY gy (dogtZ W gx gy γ z0 k) -
            stackedGradY gy (dogtZPrev W gx gy γ z0 k))) := by
  ext i
  rw [dogtY_apply, dogtZ_succ, Matrix.kronIdMap_apply, Matrix.kronIdMap_apply]
  simp only [WithLp.ofLp_sum, Prod.snd_sum, WithLp.ofLp_smul, Prod.smul_snd,
    PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sub, WithLp.ofLp_add,
    Prod.snd_sub, Prod.snd_add, dogtY_apply, dogtQ_apply, stackedGrad_apply, saddleGrad_apply,
    stackedGradY_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [← neg_neg (WithLp.ofLp (dogtR W gx gy γ z0 k j)).2]; module

/-- Componentwise primal gradient-tracking update
`P_{k+1} = W (P_k + ∇_x F_{k+1} - ∇_x F_k)`. -/
theorem dogtP_succ (k : ℕ) :
    dogtP W gx gy γ z0 (k + 1) =
      Matrix.kronIdMap W
        (dogtP W gx gy γ z0 k +
          stackedGradX gx (dogtZ W gx gy γ z0 (k + 1)) -
          stackedGradX gx (dogtZ W gx gy γ z0 k)) := by
  ext i
  rw [dogtP_apply, dogtR_succ, Matrix.kronIdMap_apply, Matrix.kronIdMap_apply]
  simp only [WithLp.ofLp_sum, Prod.fst_sum, WithLp.ofLp_smul, Prod.smul_fst,
    PiLp.sub_apply, PiLp.add_apply, WithLp.ofLp_sub, WithLp.ofLp_add,
    Prod.fst_sub, Prod.fst_add, dogtP_apply, stackedGrad_apply, saddleGrad_apply,
    stackedGradX_apply]

/-- Componentwise dual gradient-tracking update
`Q_{k+1} = W (Q_k + ∇_y F_{k+1} - ∇_y F_k)`. -/
theorem dogtQ_succ (k : ℕ) :
    dogtQ W gx gy γ z0 (k + 1) =
      Matrix.kronIdMap W
        (dogtQ W gx gy γ z0 k +
          stackedGradY gy (dogtZ W gx gy γ z0 (k + 1)) -
          stackedGradY gy (dogtZ W gx gy γ z0 k)) := by
  ext i
  rw [dogtQ_apply, dogtR_succ, Matrix.kronIdMap_apply, Matrix.kronIdMap_apply]
  simp only [WithLp.ofLp_sum, Prod.snd_sum, WithLp.ofLp_smul, Prod.smul_snd,
    PiLp.sub_apply, PiLp.add_apply, WithLp.ofLp_sub, WithLp.ofLp_add,
    Prod.snd_sub, Prod.snd_add, dogtQ_apply, stackedGrad_apply, saddleGrad_apply,
    stackedGradY_apply, ← Finset.sum_neg_distrib, ← smul_neg]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; abel

/-- Optimality-gap vector `Ξ_k = z̄_k - γ (ḡ_k - ḡ_{k-1}) - zStar`. -/
@[expose] noncomputable def xiGap (zStar : JointSpace E₁ E₂) (k : ℕ) : JointSpace E₁ E₂ :=
  nodeAvg (dogtZ W gx gy γ z0 k) -
    γ • (nodeAvg (stackedGrad gx gy (dogtZ W gx gy γ z0 k)) -
      nodeAvg (stackedGrad gx gy (dogtZPrev W gx gy γ z0 k))) - zStar

/-- Definitional expansion of `xiGap`. -/
theorem xiGap_def (zStar : JointSpace E₁ E₂) (k : ℕ) :
    xiGap W gx gy γ z0 zStar k =
      nodeAvg (dogtZ W gx gy γ z0 k) -
        γ • (nodeAvg (stackedGrad gx gy (dogtZ W gx gy γ z0 k)) -
          nodeAvg (stackedGrad gx gy (dogtZPrev W gx gy γ z0 k))) - zStar := rfl

/-- At `k = 0`, the optimality gap reduces to `nodeAvg z0 - zStar`. -/
@[simp] theorem xiGap_zero (zStar : JointSpace E₁ E₂) :
    xiGap W gx gy γ z0 zStar 0 = nodeAvg z0 - zStar := by
  simp [xiGap_def]

/-- Algebraic identity relating `Ξ_{k+1} + γ ḡ_{k+1}` to `(z̄_{k+1} - zStar) + γ ḡ_k`. -/
theorem xiGap_succ_add_grad_eq (zStar : JointSpace E₁ E₂) (k : ℕ) :
    xiGap W gx gy γ z0 zStar (k + 1) +
        γ • nodeAvg (stackedGrad gx gy (dogtZ W gx gy γ z0 (k + 1))) =
      (nodeAvg (dogtZ W gx gy γ z0 (k + 1)) - zStar) +
        γ • nodeAvg (stackedGrad gx gy (dogtZ W gx gy γ z0 k)) := by
  rw [xiGap_def, dogtZPrev_succ]; module

section Conservation

variable {W gx gy γ z0}

/-- Gradient-tracking conservation law: under any balanced consensus matrix `W`, the node average
of `R_k` equals the node average of `stackedGrad gx gy Z_k`. -/
theorem nodeAvg_dogtR (hW : W.IsBalancedConsensus) (k : ℕ) :
    nodeAvg (dogtR W gx gy γ z0 k) =
      nodeAvg (stackedGrad gx gy (dogtZ W gx gy γ z0 k)) := by
  induction k with
  | zero => rw [dogtR_zero, dogtZ_zero]
  | succ k ih =>
    rw [dogtR_succ, nodeAvg_kronIdMap_of_isBalancedConsensus hW, nodeAvg_sub, nodeAvg_add, ih]
    abel

/-- Primal gradient-tracking average conservation law. -/
theorem nodeAvg_dogtP (hW : W.IsBalancedConsensus) (k : ℕ) :
    nodeAvg (dogtP W gx gy γ z0 k) =
      nodeAvg (stackedGradX gx (dogtZ W gx gy γ z0 k)) := by
  induction k with
  | zero => rw [dogtP_zero, dogtZ_zero]
  | succ k ih =>
    rw [dogtP_succ, nodeAvg_kronIdMap_of_isBalancedConsensus hW, nodeAvg_sub, nodeAvg_add, ih]
    abel

/-- Dual gradient-tracking average conservation law. -/
theorem nodeAvg_dogtQ (hW : W.IsBalancedConsensus) (k : ℕ) :
    nodeAvg (dogtQ W gx gy γ z0 k) =
      nodeAvg (stackedGradY gy (dogtZ W gx gy γ z0 k)) := by
  induction k with
  | zero => rw [dogtQ_zero, dogtZ_zero]
  | succ k ih =>
    rw [dogtQ_succ, nodeAvg_kronIdMap_of_isBalancedConsensus hW, nodeAvg_sub, nodeAvg_add, ih]
    abel

/-- Average joint iterate update: on average, DOGT executes an optimistic gradient step. -/
theorem nodeAvg_dogtZ_succ (hW : W.IsBalancedConsensus) (k : ℕ) :
    nodeAvg (dogtZ W gx gy γ z0 (k + 1)) =
      nodeAvg (dogtZ W gx gy γ z0 k) -
        γ • (2 • nodeAvg (stackedGrad gx gy (dogtZ W gx gy γ z0 k)) -
          nodeAvg (stackedGrad gx gy (dogtZPrev W gx gy γ z0 k))) := by
  rw [dogtZ_succ, nodeAvg_kronIdMap_of_isBalancedConsensus hW, nodeAvg_sub, nodeAvg_smul,
    nodeAvg_sub, nodeAvg_add, nodeAvg_dogtR hW]
  congr 2; rw [two_nsmul]

/-- Average primal iterate update for DOGT. -/
theorem nodeAvg_dogtX_succ (hW : W.IsBalancedConsensus) (k : ℕ) :
    nodeAvg (dogtX W gx gy γ z0 (k + 1)) =
      nodeAvg (dogtX W gx gy γ z0 k) -
        γ • (2 • nodeAvg (stackedGradX gx (dogtZ W gx gy γ z0 k)) -
          nodeAvg (stackedGradX gx (dogtZPrev W gx gy γ z0 k))) := by
  rw [dogtX_succ, nodeAvg_kronIdMap_of_isBalancedConsensus hW, nodeAvg_sub, nodeAvg_smul,
    nodeAvg_sub, nodeAvg_add, nodeAvg_dogtP hW]
  congr 2; rw [two_nsmul]

/-- Average dual iterate update for DOGT. -/
theorem nodeAvg_dogtY_succ (hW : W.IsBalancedConsensus) (k : ℕ) :
    nodeAvg (dogtY W gx gy γ z0 (k + 1)) =
      nodeAvg (dogtY W gx gy γ z0 k) +
        γ • (2 • nodeAvg (stackedGradY gy (dogtZ W gx gy γ z0 k)) -
          nodeAvg (stackedGradY gy (dogtZPrev W gx gy γ z0 k))) := by
  rw [dogtY_succ, nodeAvg_kronIdMap_of_isBalancedConsensus hW, nodeAvg_add, nodeAvg_smul,
    nodeAvg_sub, nodeAvg_add, nodeAvg_dogtQ hW]
  congr 2; rw [two_nsmul]

/-- One-step recursion for the optimality gap `Ξ_{k+1} = Ξ_k - γ ḡ_{k+1}`. -/
theorem xiGap_succ (hW : W.IsBalancedConsensus) (zStar : JointSpace E₁ E₂) (k : ℕ) :
    xiGap W gx gy γ z0 zStar (k + 1) =
      xiGap W gx gy γ z0 zStar k -
        γ • nodeAvg (stackedGrad gx gy (dogtZ W gx gy γ z0 (k + 1))) := by
  rw [xiGap_def, xiGap_def, dogtZPrev_succ, nodeAvg_dogtZ_succ hW, two_nsmul]; module

/-- Identity expressing `z̄_{k+1} - zStar` as `Ξ_k - γ ḡ_k`. -/
theorem nodeAvg_dogtZ_succ_sub_eq (hW : W.IsBalancedConsensus)
    (zStar : JointSpace E₁ E₂) (k : ℕ) :
    nodeAvg (dogtZ W gx gy γ z0 (k + 1)) - zStar =
      xiGap W gx gy γ z0 zStar k -
        γ • nodeAvg (stackedGrad gx gy (dogtZ W gx gy γ z0 k)) := by
  rw [nodeAvg_dogtZ_succ hW, xiGap_def, two_nsmul]; module

end Conservation

end DOGTRecursion

end Papers.arxiv_2508_21431

end
