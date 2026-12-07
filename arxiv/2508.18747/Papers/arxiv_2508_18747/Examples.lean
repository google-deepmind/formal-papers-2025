module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Babenko, V. Kolesnyk, O. Kovalenko,
   "Some optimal recovery problems for operators on classes of L-space valued functions",
   arXiv:2508.18747 (v1), https://arxiv.org/abs/2508.18747v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Blaschke
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Topology.MetricSpace.Closeds
public import Papers.arxiv_2508_18747.FunctionSpaces

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Sets.VietorisTopology

/-! # Examples and Counterexamples of $L$-Spaces and $(\lambda, \varphi)$-Operators

Concrete $L$-space examples, non-isotropy and continuity-of-scaling counterexamples, Rådström
cancellation for convex bodies, and the non-additive monotone-norm $(\lambda, \varphi)$-operator
(`arXiv:2508.18747v1`).

## Main declarations
* `NonnegMaxSpace`, `NonnegMaxSpace.instIsLSpace`, `not_isIsotropicLSpace_nonnegMaxSpace`,
  `isConvexElem_nonnegMaxSpace_iff`, `isInvertibleElem_nonnegMaxSpace_iff`.
* `minkowskiZero`, `minkowskiAdd`, `minkowskiSMul`, `minkowskiAddCommMonoid`,
  `minkowskiDistribMulAction`, `nonemptyCompacts_isLSpace`,
  `isConvexElem_singleton_nonemptyCompacts`, `isInvertibleElem_singleton_nonemptyCompacts`,
  `convexHullConvexifyingOperator`, `not_isIsotropicLSpace_nonemptyCompacts_real`.
* `convexBody_separableSpace`, `convexBody_dist_add_right`, `convexBody_isIsotropicLSpace`,
  `isConvexElem_convexBody_singleton`, `isInvertibleElem_convexBody_singleton`.
* `TwistedComplex`, `TwistedComplex.dist_smul_eq`, `TwistedComplex.dist_add_right_eq`,
  `not_continuousSMul_twistedComplex`, `not_isLSpace_twistedComplex`.
* `monotoneNormMap`, `monotoneNormOp`, `isLambdaPhiOperator_monotoneNormOp`,
  `not_additive_monotoneNormOp`, `supSeminorm`, `not_additive_supSeminorm_Icc`.

## Source correspondence
* Section 2.1: `NonnegMaxSpace`, `NonnegMaxSpace.instIsLSpace`,
  `not_isIsotropicLSpace_nonnegMaxSpace`, `nonemptyCompacts_isLSpace`,
  `convexHullConvexifyingOperator`, `convexBody_dist_add_right`, `convexBody_isIsotropicLSpace`,
  `TwistedComplex`, `not_continuousSMul_twistedComplex`.
* Section 2.5 (equation (11), `output.tex:378-383`, Example 2): `monotoneNormMap`, `monotoneNormOp`,
  `isLambdaPhiOperator_monotoneNormOp`, `not_additive_monotoneNormOp`, `supSeminorm`,
  `isLambdaPhiOperator_supSeminorm_real`, `not_additive_supSeminorm_Icc`.

## Formalization Notes
* Section 2.1 (`output.tex:168`): $\Omega(X)$ is an $L$-space (`nonemptyCompacts_isLSpace`), while
  isotropy fails on $\Omega(\mathbb{R})$ (`not_isIsotropicLSpace_nonemptyCompacts_real`) and holds
  on the convex-body subspace $\Omega_{\mathrm{conv}}(E)$ (`convexBody_isIsotropicLSpace`).
* Section 2.1 (`output.tex:146-154`): Continuity of scalar multiplication (`ContinuousSMul ℝ X`) is
  not follows-from-metric automatic (`not_continuousSMul_twistedComplex`); see
  `README.md#formalization-notes`.
-/

public section

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2508_18747

/-! ### 1. Non-Isotropic `[0, ∞)` Max-$L$-Space -/

/-- Nonnegative reals `[0, ∞)` equipped with `x ⊕ y = max x y` and `α ⊙ x = |α| * x`. -/
structure NonnegMaxSpace where
  /-- Underlying nonnegative real number. -/ toNNReal : ℝ≥0

namespace NonnegMaxSpace

@[ext] theorem ext {a b : NonnegMaxSpace} (h : a.toNNReal = b.toNNReal) : a = b := by
  cases a; cases b; congr

@[simp] theorem toNNReal_mk (x : ℝ≥0) : (mk x).toNNReal = x := by rfl

noncomputable instance instMetricSpace : MetricSpace NonnegMaxSpace :=
  MetricSpace.induced toNNReal (fun _ _ h ↦ ext h) inferInstance

/-- Metric on `NonnegMaxSpace`: `dist a b = |(a.toNNReal : ℝ) - b.toNNReal|`. -/
theorem dist_eq (a b : NonnegMaxSpace) : dist a b = |(a.toNNReal : ℝ) - b.toNNReal| := by
  rw [show dist a b = dist a.toNNReal b.toNNReal by rfl, NNReal.dist_eq]

private lemma isometry_toNNReal : Isometry toNNReal := fun _ _ ↦ by rfl

private lemma isClosedEmbedding_toNNReal : Topology.IsClosedEmbedding toNNReal where
  __ := isometry_toNNReal.isEmbedding
  isClosed_range := by
    rw [show Set.range toNNReal = Set.univ from Set.range_eq_univ.mpr fun x ↦ ⟨⟨x⟩, rfl⟩]
    exact isClosed_univ

instance instAddCommMonoid : AddCommMonoid NonnegMaxSpace :=
  let _ : Zero NonnegMaxSpace := ⟨⟨0⟩⟩
  let _ : Add NonnegMaxSpace := ⟨fun a b ↦ ⟨max a.toNNReal b.toNNReal⟩⟩
  { zero := ⟨0⟩, add := fun a b ↦ ⟨max a.toNNReal b.toNNReal⟩
    add_assoc := fun _ _ _ ↦ ext (max_assoc _ _ _), zero_add := fun _ ↦ ext (zero_max _)
    add_zero := fun _ ↦ ext (max_zero _), add_comm := fun _ _ ↦ ext (max_comm _ _)
    nsmul := nsmulRec }

@[simp, grind =] theorem toNNReal_zero : (0 : NonnegMaxSpace).toNNReal = 0 := by rfl
@[simp, grind =] theorem toNNReal_add (a b : NonnegMaxSpace) :
    (a + b).toNNReal = max a.toNNReal b.toNNReal := by rfl

instance instDistribMulActionReal : DistribMulAction ℝ NonnegMaxSpace :=
  let _ : SMul ℝ NonnegMaxSpace := ⟨fun α x ↦ ⟨‖α‖₊ * x.toNNReal⟩⟩
  { smul := fun α x ↦ ⟨‖α‖₊ * x.toNNReal⟩
    one_smul := fun x ↦ ext <| by change ‖(1 : ℝ)‖₊ * x.toNNReal = x.toNNReal; simp
    mul_smul := fun α β x ↦ ext <| by
      change ‖α * β‖₊ * x.toNNReal = ‖α‖₊ * (‖β‖₊ * x.toNNReal); simp [nnNorm_mul, mul_assoc]
    smul_zero := fun α ↦ ext <| by
      change ‖α‖₊ * (0 : NonnegMaxSpace).toNNReal = (0 : NonnegMaxSpace).toNNReal; simp
    smul_add := fun α x y ↦ ext <| NNReal.eq <| by
      change ((‖α‖₊ * (x + y).toNNReal : ℝ≥0) : ℝ) =
        ((max (⟨‖α‖₊ * x.toNNReal⟩ : NonnegMaxSpace).toNNReal (‖α‖₊ * y.toNNReal) : ℝ≥0) : ℝ)
      simp [NNReal.coe_max, mul_max_of_nonneg] }
@[simp, grind =] theorem toNNReal_smul (α : ℝ) (x : NonnegMaxSpace) :
    (α • x).toNNReal = ‖α‖₊ * x.toNNReal := by rfl
instance instIsSemilinearSpace : IsSemilinearSpace NonnegMaxSpace := ⟨fun _ ↦ ext <| by simp⟩
instance instCompleteSpace : CompleteSpace NonnegMaxSpace :=
  isometry_toNNReal.isUniformInducing.completeSpace
    isClosedEmbedding_toNNReal.isClosed_range.isComplete
instance instSeparableSpace : SeparableSpace NonnegMaxSpace :=
  have _ := isClosedEmbedding_toNNReal.isEmbedding.secondCountableTopology; inferInstance
instance instContinuousSMul : ContinuousSMul ℝ NonnegMaxSpace :=
  ⟨isClosedEmbedding_toNNReal.isEmbedding.continuous_iff.mpr <|
    (continuous_nnNorm.comp continuous_fst).mul
      (isometry_toNNReal.continuous.comp continuous_snd)⟩

instance instIsLSpace : IsLSpace NonnegMaxSpace where
  dist_smul_eq α x y := by
    simp only [dist_eq, toNNReal_smul, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, ← mul_sub,
      abs_mul, abs_abs]
  dist_add_right_le x y z := by
    simpa [dist_eq, NNReal.coe_max] using
      abs_max_sub_max_le_abs (x.toNNReal : ℝ) y.toNNReal z.toNNReal

end NonnegMaxSpace

/-- `NonnegMaxSpace` is not an isotropic $L$-space. -/
theorem not_isIsotropicLSpace_nonnegMaxSpace : ¬ IsIsotropicLSpace NonnegMaxSpace := fun h ↦ by
  have heq := h.dist_add_right_eq ⟨0⟩ ⟨1⟩ ⟨2⟩; simp [NonnegMaxSpace.dist_eq] at heq

/-- In `NonnegMaxSpace`, the convex elements are precisely `0`. -/
@[simp, grind =] theorem isConvexElem_nonnegMaxSpace_iff {x : NonnegMaxSpace} :
    IsConvexElem x ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ isConvexElem_zero⟩
  have hcoe := congrArg (fun a : NonnegMaxSpace ↦ (a.toNNReal : ℝ))
    (isConvexElem_iff.mp hx zero_le_one zero_le_one)
  simp only [NonnegMaxSpace.toNNReal_smul, NonnegMaxSpace.toNNReal_add, NNReal.coe_mul,
    coe_nnNorm, Real.norm_eq_abs, max_self, one_add_one_eq_two,
    abs_of_pos (zero_lt_two' ℝ), abs_one, one_mul] at hcoe
  exact NonnegMaxSpace.ext <| NNReal.eq <| by
    rw [NonnegMaxSpace.toNNReal_zero, NNReal.coe_zero]; linarith

/-- In `NonnegMaxSpace`, the invertible elements are precisely `0`. -/
@[simp, grind =] theorem isInvertibleElem_nonnegMaxSpace_iff {x : NonnegMaxSpace} :
    IsInvertibleElem x ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ isInvertibleElem_zero⟩
  rcases isInvertibleElem_iff.mp hx with ⟨y, hy⟩
  have hcoe := congrArg NonnegMaxSpace.toNNReal hy
  rw [NonnegMaxSpace.toNNReal_add, NonnegMaxSpace.toNNReal_zero] at hcoe
  exact NonnegMaxSpace.ext (le_antisymm (le_trans (le_max_left _ _) hcoe.le) bot_le)

/-! ### 2. Hyperspace $\Omega(E)$ of Nonempty Compact Subsets -/

section HyperspaceDefs
variable {E : Type*} [TopologicalSpace E]

/-- Zero element `{0}` of the Minkowski semilinear structure on `NonemptyCompacts E`. -/
def minkowskiZero [Zero E] : NonemptyCompacts E := {(0 : E)}
theorem minkowskiZero_def [Zero E] : (minkowskiZero : NonemptyCompacts E) = {(0 : E)} := by rfl
@[simp, grind =] theorem coe_minkowskiZero [Zero E] :
    ((minkowskiZero : NonemptyCompacts E) : Set E) = {0} := by rfl

/-- Minkowski sum `K + L` in `TopologicalSpace.NonemptyCompacts E`. -/
def minkowskiAdd [AddCommMonoid E] [ContinuousAdd E]
    (K L : NonemptyCompacts E) : NonemptyCompacts E :=
  ⟨⟨(K : Set E) + L, K.isCompact.add L.isCompact⟩, K.nonempty.add L.nonempty⟩
theorem minkowskiAdd_def [AddCommMonoid E] [ContinuousAdd E] (K L : NonemptyCompacts E) :
    minkowskiAdd K L =
      ⟨⟨(K : Set E) + L, K.isCompact.add L.isCompact⟩, K.nonempty.add L.nonempty⟩ := by rfl
@[simp, grind =] theorem coe_minkowskiAdd [AddCommMonoid E] [ContinuousAdd E]
    (K L : NonemptyCompacts E) : (minkowskiAdd K L : Set E) = (K : Set E) + L := by rfl

/-- Real scalar dilation `α • K` in `TopologicalSpace.NonemptyCompacts E`. -/
def minkowskiSMul [SMul ℝ E] [ContinuousSMul ℝ E]
    (α : ℝ) (K : NonemptyCompacts E) : NonemptyCompacts E :=
  K.map (α • ·) (continuous_const_smul α)
theorem minkowskiSMul_def [SMul ℝ E] [ContinuousSMul ℝ E] (α : ℝ) (K : NonemptyCompacts E) :
    minkowskiSMul α K = K.map (α • ·) (continuous_const_smul α) := by rfl
@[simp, grind =] theorem coe_minkowskiSMul [SMul ℝ E] [ContinuousSMul ℝ E]
    (α : ℝ) (K : NonemptyCompacts E) : (minkowskiSMul α K : Set E) = α • (K : Set E) := by rfl
end HyperspaceDefs

/-- Minkowski `AddCommMonoid` structure on `NonemptyCompacts E` (explicit non-instance def). -/
@[instance_reducible]
def minkowskiAddCommMonoid (E : Type*) [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E] :
    AddCommMonoid (NonemptyCompacts E) :=
  let _ : Zero (NonemptyCompacts E) := ⟨minkowskiZero⟩
  let _ : Add (NonemptyCompacts E) := ⟨minkowskiAdd⟩
  { zero := minkowskiZero, add := minkowskiAdd
    add_assoc := fun K L M ↦ NonemptyCompacts.ext (add_assoc (K : Set E) L M)
    zero_add := fun K ↦ NonemptyCompacts.ext (by
      change (minkowskiAdd minkowskiZero K : Set E) = K; simp)
    add_zero := fun K ↦ NonemptyCompacts.ext (by
      change (minkowskiAdd K minkowskiZero : Set E) = K; simp)
    add_comm := fun K L ↦ NonemptyCompacts.ext (add_comm (K : Set E) L), nsmul := nsmulRec }

/-- Minkowski `DistribMulAction ℝ` on `NonemptyCompacts E` (explicit non-instance def). -/
@[instance_reducible]
def minkowskiDistribMulAction (E : Type*) [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] [DistribMulAction ℝ E] [ContinuousSMul ℝ E] :
    @DistribMulAction ℝ (NonemptyCompacts E) _ (minkowskiAddCommMonoid E).toAddMonoid :=
  let _ := minkowskiAddCommMonoid E
  { smul := minkowskiSMul
    one_smul := fun K ↦ NonemptyCompacts.ext (one_smul ℝ (K : Set E))
    mul_smul := fun α β K ↦ NonemptyCompacts.ext (mul_smul α β (K : Set E))
    smul_zero := fun α ↦ NonemptyCompacts.ext (by
      change ((minkowskiSMul α (minkowskiZero (E := E)) : NonemptyCompacts E) : Set E) =
        ((minkowskiZero (E := E) : NonemptyCompacts E) : Set E); simp [smul_zero])
    smul_add := fun α K L ↦ NonemptyCompacts.ext (smul_add α (K : Set E) L) }

private lemma minkowski_zero_eq {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] :
    (let _ := minkowskiAddCommMonoid E; (0 : NonemptyCompacts E)) = minkowskiZero := by rfl
private lemma minkowski_add_eq {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] (K L : NonemptyCompacts E) :
    (let _ := minkowskiAddCommMonoid E; K + L) = minkowskiAdd K L := by rfl
private lemma minkowski_smul_eq {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] [DistribMulAction ℝ E] [ContinuousSMul ℝ E]
    (α : ℝ) (K : NonemptyCompacts E) :
    (let _ := minkowskiAddCommMonoid E; let _ := minkowskiDistribMulAction E; α • K) =
      minkowskiSMul α K := by rfl
private lemma nonemptyCompacts_edist_ne_top {E : Type*} [NormedAddCommGroup E]
    (A B : NonemptyCompacts E) : hausdorffEDist (A : Set E) B ≠ ⊤ :=
  hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty B.nonempty
    A.isCompact.isBounded B.isCompact.isBounded

section HyperspaceMetric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Dilation homogeneity of Hausdorff distance on `NonemptyCompacts E`. -/
theorem dist_minkowski_smul_eq (α : ℝ) (K L : NonemptyCompacts E) :
    dist (minkowskiSMul α K) (minkowskiSMul α L) = |α| * dist K L := by
  have hdir : ∀ (a : ℝ) (A B : NonemptyCompacts E) (z : E), z ∈ minkowskiSMul a A →
      ∃ w ∈ minkowskiSMul a B, dist z w ≤ |a| * dist A B := by
    rintro a A B _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty x
    refine ⟨a • y, smul_mem_smul_set hy, ?_⟩; rw [dist_smul₀, Real.norm_eq_abs, ← hxy]
    exact mul_le_mul_of_nonneg_left
      (infDist_le_hausdorffDist_of_mem hx (nonemptyCompacts_edist_ne_top A B)) (abs_nonneg a)
  have hle : ∀ (a : ℝ) (A B : NonemptyCompacts E),
      dist (minkowskiSMul a A) (minkowskiSMul a B) ≤ |a| * dist A B := fun a A B ↦
    hausdorffDist_le_of_mem_dist (by positivity) (hdir a A B)
      (fun z hz ↦ by rw [dist_comm A B]; exact hdir a B A z hz)
  refine le_antisymm (hle α K L) ?_
  by_cases hα : α = 0
  · subst hα
    have h0 : ∀ A : NonemptyCompacts E, minkowskiSMul (0 : ℝ) A = minkowskiZero := fun A ↦
      NonemptyCompacts.ext (by
        rw [coe_minkowskiSMul, coe_minkowskiZero, Set.zero_smul_set A.nonempty]; rfl)
    simp [h0 K, h0 L]
  · have h1 := hle α⁻¹ (minkowskiSMul α K) (minkowskiSMul α L)
    have hinv : ∀ A : NonemptyCompacts E, minkowskiSMul α⁻¹ (minkowskiSMul α A) = A := fun A ↦
      NonemptyCompacts.ext (by simp [← mul_smul, inv_mul_cancel₀ hα])
    rwa [hinv K, hinv L, abs_inv, inv_mul_eq_div, le_div_iff₀' (abs_pos.mpr hα)] at h1

omit [NormedSpace ℝ E] in
/-- Subadditivity of Hausdorff distance under Minkowski addition of nonempty compacts. -/
theorem dist_minkowski_add_add_le (K₁ K₂ L₁ L₂ : NonemptyCompacts E) :
    dist (minkowskiAdd K₁ K₂) (minkowskiAdd L₁ L₂) ≤ dist K₁ L₁ + dist K₂ L₂ := by
  have hdir : ∀ (A₁ A₂ B₁ B₂ : NonemptyCompacts E) (z : E), z ∈ minkowskiAdd A₁ A₂ →
      ∃ w ∈ minkowskiAdd B₁ B₂, dist z w ≤ dist A₁ B₁ + dist A₂ B₂ := by
    rintro A₁ A₂ B₁ B₂ _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    obtain ⟨y₁, hy₁, hxy₁⟩ := B₁.isCompact.exists_infDist_eq_dist B₁.nonempty x₁
    obtain ⟨y₂, hy₂, hxy₂⟩ := B₂.isCompact.exists_infDist_eq_dist B₂.nonempty x₂
    refine ⟨y₁ + y₂, add_mem_add hy₁ hy₂, (_root_.dist_add_add_le x₁ x₂ y₁ y₂).trans ?_⟩
    rw [← hxy₁, ← hxy₂]
    exact add_le_add (infDist_le_hausdorffDist_of_mem hx₁ (nonemptyCompacts_edist_ne_top A₁ B₁))
      (infDist_le_hausdorffDist_of_mem hx₂ (nonemptyCompacts_edist_ne_top A₂ B₂))
  exact hausdorffDist_le_of_mem_dist (add_nonneg dist_nonneg dist_nonneg) (hdir K₁ K₂ L₁ L₂)
    fun z hz ↦ by rw [dist_comm K₁ L₁, dist_comm K₂ L₂]; exact hdir L₁ L₂ K₁ K₂ z hz

omit [NormedSpace ℝ E] in
/-- Semi-isotropy of Hausdorff distance under Minkowski addition on `NonemptyCompacts E`. -/
theorem dist_minkowski_add_le (K L M : NonemptyCompacts E) :
    dist (minkowskiAdd K M) (minkowskiAdd L M) ≤ dist K L := by
  simpa using dist_minkowski_add_add_le K M L M

omit [NormedSpace ℝ E] in
/-- Joint continuity of Minkowski addition on `NonemptyCompacts E × NonemptyCompacts E`. -/
theorem continuous_minkowski_add :
    Continuous fun p : NonemptyCompacts E × NonemptyCompacts E ↦ minkowskiAdd p.1 p.2 := by
  rw [Metric.continuous_iff]; rintro ⟨K₁, K₂⟩ ε hε
  refine ⟨ε / 2, half_pos hε, fun {p} hp ↦ ?_⟩; rw [Prod.dist_eq, max_lt_iff] at hp
  exact (dist_minkowski_add_add_le p.1 p.2 K₁ K₂).trans_lt (by linarith [hp.1, hp.2])

/-- Joint continuity of scalar dilation on `ℝ × NonemptyCompacts E`. -/
theorem continuous_minkowski_smul :
    Continuous fun p : ℝ × NonemptyCompacts E ↦ minkowskiSMul p.1 p.2 := by
  rw [continuous_iff_continuousAt]; rintro ⟨c₀, K₀⟩; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨M, hM_pos, hM⟩ := K₀.isCompact.isBounded.exists_pos_norm_le
  let δ := min 1 (ε / (|c₀| + 1 + M))
  refine ⟨δ, lt_min zero_lt_one (div_pos hε (by positivity)), fun ⟨c, K⟩ h ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at h
  have hc_lt : |c - c₀| < δ := by simpa [Real.dist_eq] using h.1
  have hc_abs : |c| ≤ |c₀| + 1 := by
    linarith [abs_sub_abs_le_abs_sub c c₀, hc_lt.trans_le (min_le_left _ _)]
  have hsmul_self : dist (minkowskiSMul c K₀) (minkowskiSMul c₀ K₀) ≤ |c - c₀| * M := by
    have hdir : ∀ (a b : ℝ) (z : E), z ∈ minkowskiSMul a K₀ →
        ∃ w ∈ minkowskiSMul b K₀, dist z w ≤ |a - b| * M := by
      rintro a b _ ⟨x, hx, rfl⟩; refine ⟨b • x, smul_mem_smul_set hx, ?_⟩
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM x hx) (abs_nonneg _)
    exact hausdorffDist_le_of_mem_dist (mul_nonneg (abs_nonneg _) hM_pos.le) (hdir c c₀)
      fun z hz ↦ by rw [abs_sub_comm]; exact hdir c₀ c z hz
  have hne : |c₀| + 1 + M ≠ 0 := by positivity
  calc
    dist (minkowskiSMul c K) (minkowskiSMul c₀ K₀)
      ≤ (|c₀| + 1) * dist K K₀ + |c - c₀| * M := (dist_triangle _ (minkowskiSMul c K₀) _).trans
          (by rw [dist_minkowski_smul_eq]; exact add_le_add (by gcongr) hsmul_self)
    _ < (|c₀| + 1) * (ε / (|c₀| + 1 + M)) + (ε / (|c₀| + 1 + M)) * M :=
        add_lt_add (mul_lt_mul_of_pos_left (h.2.trans_le (min_le_right _ _)) (by positivity))
          (mul_lt_mul_of_pos_right (hc_lt.trans_le (min_le_right _ _)) hM_pos)
    _ = ε := by rw [mul_comm (ε / _), ← add_mul, mul_div_cancel₀ _ hne]

/-- For a separable real Banach space `E`, `NonemptyCompacts E` is an $L$-space. -/
theorem nonemptyCompacts_isLSpace [CompleteSpace E] [SeparableSpace E] :
    @IsLSpace (NonemptyCompacts E) _ (minkowskiAddCommMonoid E)
      (minkowskiDistribMulAction E) := by
  let _ := minkowskiAddCommMonoid E; let _ := minkowskiDistribMulAction E
  have _ : IsSemilinearSpace (NonemptyCompacts E) :=
    ⟨fun K ↦ NonemptyCompacts.ext (by
      rw [minkowski_smul_eq, minkowski_zero_eq, coe_minkowskiSMul, coe_minkowskiZero,
        Set.zero_smul_set K.nonempty]; rfl)⟩
  have _ : ContinuousSMul ℝ (NonemptyCompacts E) :=
    ⟨by simpa only [minkowski_smul_eq] using continuous_minkowski_smul⟩
  exact ⟨fun α K L ↦ by simpa only [minkowski_smul_eq] using dist_minkowski_smul_eq α K L,
    fun K L M ↦ by simpa only [minkowski_add_eq] using dist_minkowski_add_le K L M⟩

/-- Convex elements of `NonemptyCompacts E` coincide with convex subsets of `E`. -/
theorem isConvexElem_nonemptyCompacts_iff_convex (K : NonemptyCompacts E) :
    @IsConvexElem (NonemptyCompacts E) (minkowskiAddCommMonoid E)
      (minkowskiDistribMulAction E).toSMul K ↔ Convex ℝ (K : Set E) := by
  let _ := minkowskiAddCommMonoid E; let _ := minkowskiDistribMulAction E
  rw [isConvexElem_iff]
  refine ⟨fun hK x hx y hy a b ha hb hab ↦ ?_, fun hK α β hα hβ ↦ NonemptyCompacts.ext ?_⟩
  · have heq := congrArg (fun A : NonemptyCompacts E ↦ (A : Set E)) (hK ha hb)
    simp only [minkowski_smul_eq, minkowski_add_eq, coe_minkowskiSMul, coe_minkowskiAdd] at heq
    rw [hab, one_smul] at heq
    exact heq.symm ▸ Set.add_mem_add (Set.smul_mem_smul_set hx) (Set.smul_mem_smul_set hy)
  · simpa only [minkowski_smul_eq, minkowski_add_eq, coe_minkowskiSMul, coe_minkowskiAdd] using
      Convex.add_smul hK hα hβ

/-- Every singleton `{x}` is a convex element of `NonemptyCompacts E`. -/
theorem isConvexElem_singleton_nonemptyCompacts (x : E) :
    @IsConvexElem (NonemptyCompacts E) (minkowskiAddCommMonoid E)
      (minkowskiDistribMulAction E).toSMul ({x} : NonemptyCompacts E) :=
  (isConvexElem_nonemptyCompacts_iff_convex {x}).mpr (convex_singleton x)

omit [NormedSpace ℝ E] in
/-- Every singleton `{x}` is an invertible element of `NonemptyCompacts E`. -/
theorem isInvertibleElem_singleton_nonemptyCompacts (x : E) :
    @IsInvertibleElem (NonemptyCompacts E) (minkowskiAddCommMonoid E)
      ({x} : NonemptyCompacts E) :=
  let _ := minkowskiAddCommMonoid E
  isInvertibleElem_iff.mpr
    ⟨{-x}, NonemptyCompacts.ext (by simp [minkowski_add_eq, minkowski_zero_eq])⟩

/-- In finite dimensions, convex hull defines a `ConvexifyingOperator` on `NonemptyCompacts E`. -/
def convexHullConvexifyingOperator [FiniteDimensional ℝ E] :
    @ConvexifyingOperator (NonemptyCompacts E) _ (minkowskiAddCommMonoid E)
      (minkowskiDistribMulAction E) :=
  let _ := minkowskiAddCommMonoid E; let _ := minkowskiDistribMulAction E
  { toFun := fun A ↦ A.convexHullBody.toNonemptyCompacts
    nonexpansive' := isNonexpansiveMap_iff.mpr fun A B ↦ by
      rw [ConvexBody.dist_toNonemptyCompacts]; exact A.dist_convexHullBody_le B
    isConvexElem_map' := fun A ↦
      (isConvexElem_nonemptyCompacts_iff_convex _).mpr A.convexHullBody.convex
    surj_convex' := fun A hA ↦ ⟨A, NonemptyCompacts.ext <|
      ((isConvexElem_nonemptyCompacts_iff_convex A).mp hA).convexHull_eq⟩
    idem' := fun A ↦ by rw [ConvexBody.toNonemptyCompacts_convexHullBody]
    map_linear' := fun α β A B ↦ NonemptyCompacts.ext <| by
      simp [minkowski_smul_eq, minkowski_add_eq, convexHull_add, convexHull_smul] }

@[simp, grind =] theorem convexHullConvexifyingOperator_apply [FiniteDimensional ℝ E]
    (A : NonemptyCompacts E) :
    (convexHullConvexifyingOperator (E := E)) A = A.convexHullBody.toNonemptyCompacts := by rfl
end HyperspaceMetric

/-- `NonemptyCompacts ℝ` is not isotropic (`{0, 2} + [0, 2] = [0, 2] + [0, 2] = [0, 4]` while
`dist {0, 2} [0, 2] = 1`). -/
theorem not_isIsotropicLSpace_nonemptyCompacts_real :
    ¬ @IsIsotropicLSpace (NonemptyCompacts ℝ) _ (minkowskiAddCommMonoid ℝ)
      (minkowskiDistribMulAction ℝ) := by
  let _ := minkowskiAddCommMonoid ℝ; let _ := minkowskiDistribMulAction ℝ
  intro h
  let A : NonemptyCompacts ℝ := NonemptyCompacts.twoPointZeroTwo
  let B : NonemptyCompacts ℝ := ⟨⟨Set.Icc 0 2, isCompact_Icc⟩, ⟨0, by norm_num⟩⟩
  have hadd : A + B = B + B := NonemptyCompacts.ext <| by
    simp only [minkowski_add_eq, coe_minkowskiAdd]; ext z; constructor
    · rintro ⟨a, (rfl | rfl), b, hb, rfl⟩
      · exact ⟨0, ⟨le_rfl, by norm_num⟩, b, hb, by ring⟩
      · exact ⟨2, ⟨by norm_num, le_rfl⟩, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      by_cases hsum : a + b ≤ 2
      · exact ⟨0, Set.mem_insert 0 {2}, a + b, ⟨by linarith [ha.1, hb.1], hsum⟩, by ring⟩
      · exact ⟨2, Set.mem_insert_of_mem 0 rfl, a + b - 2,
          ⟨by linarith, by linarith [ha.2, hb.2]⟩, by ring⟩
  have hdist0 : dist (A + B) (B + B) = 0 := by rw [hadd, dist_self]
  have hdist1 : dist A B = 1 := le_antisymm (hausdorffDist_le_of_mem_dist zero_le_one
    (fun x hx ↦ by
      rcases hx with rfl | rfl
      · exact ⟨0, ⟨le_rfl, by norm_num⟩, by norm_num⟩
      · exact ⟨2, ⟨by norm_num, le_rfl⟩, by norm_num⟩)
    (fun x ⟨hx0, hx2⟩ ↦ by
      by_cases hx1 : x ≤ 1
      · exact ⟨0, Set.mem_insert 0 {2}, by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]; linarith⟩
      · exact ⟨2, Set.mem_insert_of_mem 0 rfl, by
          rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith⟩)) <| by
    have h1inf : 1 ≤ infDist (1 : ℝ) (A : Set ℝ) :=
      (le_infDist A.nonempty).2 fun a ha ↦ by rcases ha with rfl | rfl <;> norm_num [Real.dist_eq]
    exact h1inf.trans <| (infDist_le_hausdorffDist_of_mem (⟨by norm_num, by norm_num⟩ : (1 : ℝ) ∈
      (B : Set ℝ)) (nonemptyCompacts_edist_ne_top B A)).trans_eq
        (by rw [← TopologicalSpace.NonemptyCompacts.dist_eq, dist_comm])
  linarith [h.dist_add_right_eq A B B]

/-! ### 3. Convex Bodies $\Omega_{\mathrm{conv}}(E)$ and Rådström Cancellation -/

section ConvexBodyLSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `ConvexBody E` is separable whenever `E` is separable (no orphan global instance). -/
theorem convexBody_separableSpace [SeparableSpace E] : SeparableSpace (ConvexBody E) := by
  have _ : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  have _ : SecondCountableTopology (ConvexBody E) :=
    ConvexBody.isClosedEmbedding_toNonemptyCompacts.isEmbedding.secondCountableTopology
  exact inferInstance

private lemma infDist_le_hausdorffDist_add_right (K L M : ConvexBody E) {x₀ : E} (hx₀ : x₀ ∈ K) :
    infDist x₀ (L : Set E) ≤ dist (K + M) (L + M) := by
  rw [le_iff_forall_pos_le_add]; intro ε hε
  obtain ⟨w₀, hw₀⟩ := L.nonempty; obtain ⟨y₀, hy₀⟩ := M.nonempty
  obtain ⟨C, _, hC⟩ := M.isBounded.exists_pos_norm_le
  let r := dist (K + M) (L + M)
  have hstep : ∀ y ∈ (M : Set E), ∃ p : E × E, p.1 ∈ (L : Set E) ∧ p.2 ∈ (M : Set E) ∧
        dist (x₀ + y) (p.1 + p.2) < r + ε / 2 := fun y hy ↦ by
    obtain ⟨z, ⟨w, hw, y', hy', rfl⟩, hdz⟩ := exists_dist_lt_of_hausdorffDist_lt
      (show x₀ + y ∈ ((K + M : ConvexBody E) : Set E) from add_mem_add hx₀ hy)
      (show Metric.hausdorffDist ((K + M : ConvexBody E) : Set E) (L + M : ConvexBody E) <
        r + ε / 2 by change r < r + ε / 2; linarith)
      (ConvexBody.hausdorffEDist_ne_top (K := K + M) (L := L + M))
    exact ⟨(w, y'), hw, hy', hdz⟩
  let seq : ℕ → {p : E × E // p.1 ∈ (L : Set E) ∧ p.2 ∈ (M : Set E)} :=
    Nat.rec ⟨(w₀, y₀), hw₀, hy₀⟩ fun _ s ↦
      let h := hstep s.1.2 s.2.2; ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩
  have hseq_dist : ∀ k : ℕ,
      dist (x₀ + (seq k).1.2) ((seq (k + 1)).1.1 + (seq (k + 1)).1.2) < r + ε / 2 :=
    fun k ↦ (Classical.choose_spec (hstep (seq k).1.2 (seq k).2.2)).2.2
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε / (2 * (2 * C)) by positivity)
  have hNpos : 0 < (N + 1 : ℝ) := by positivity
  let wavg : E := ((N + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (N + 1), (seq (k + 1)).1.1
  have hwavg_mem : wavg ∈ (L : Set E) := by
    have hsum_w : ∑ _k ∈ Finset.range (N + 1), ((N + 1 : ℝ)⁻¹) = 1 := by
      simp [Finset.sum_const, mul_inv_cancel₀ hNpos.ne']
    simpa [wavg, Finset.smul_sum] using
      L.convex.sum_mem (fun _ _ ↦ inv_nonneg.mpr hNpos.le) hsum_w (fun k _ ↦ (seq (k + 1)).2.1)
  refine (infDist_le_dist_of_mem hwavg_mem).trans ?_
  have htel : (N + 1 : ℝ) • x₀ - ∑ k ∈ Finset.range (N + 1), (seq (k + 1)).1.1 =
      (∑ k ∈ Finset.range (N + 1),
        ((x₀ + (seq k).1.2) - ((seq (k + 1)).1.1 + (seq (k + 1)).1.2))) +
        ((seq (N + 1)).1.2 - (seq 0).1.2) := by
    have hsplit : ∑ k ∈ Finset.range (N + 1),
          ((x₀ + (seq k).1.2) - ((seq (k + 1)).1.1 + (seq (k + 1)).1.2)) =
        (∑ k ∈ Finset.range (N + 1), (x₀ - (seq (k + 1)).1.1)) +
          ∑ k ∈ Finset.range (N + 1), ((seq k).1.2 - (seq (k + 1)).1.2) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by abel
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      Finset.sum_range_sub' (fun k ↦ (seq k).1.2) (N + 1)]; norm_cast; abel
  have hdiff : x₀ - wavg = ((N + 1 : ℝ)⁻¹) •
      ((N + 1 : ℝ) • x₀ - ∑ k ∈ Finset.range (N + 1), (seq (k + 1)).1.1) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hNpos.ne', one_smul]
  rw [dist_eq_norm, hdiff, htel, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
  have hsum_norm : ‖∑ k ∈ Finset.range (N + 1),
        ((x₀ + (seq k).1.2) - ((seq (k + 1)).1.1 + (seq (k + 1)).1.2))‖ ≤
      (N + 1 : ℝ) * (r + ε / 2) := (norm_sum_le _ _).trans <|
    (Finset.sum_le_sum (g := fun _ ↦ r + ε / 2) fun k _ ↦ by
      rw [← dist_eq_norm]; exact (hseq_dist k).le).trans_eq (by simp [Finset.sum_const]; ring)
  have htail_norm : ‖(seq (N + 1)).1.2 - (seq 0).1.2‖ ≤ 2 * C := (norm_sub_le _ _).trans <|
    (add_le_add (hC _ (seq (N + 1)).2.2) (hC _ (seq 0).2.2)).trans_eq (two_mul C).symm
  have htail_lt : (N + 1 : ℝ)⁻¹ * (2 * C) < ε / 2 := by
    calc (N + 1 : ℝ)⁻¹ * (2 * C) = (1 / (N + 1 : ℝ)) * (2 * C) := by rw [one_div]
      _ < (ε / (2 * (2 * C))) * (2 * C) := mul_lt_mul_of_pos_right hN (by positivity)
      _ = ε / 2 := by field_simp
  calc
    (N + 1 : ℝ)⁻¹ * ‖(∑ k ∈ Finset.range (N + 1),
        ((x₀ + (seq k).1.2) - ((seq (k + 1)).1.1 + (seq (k + 1)).1.2))) +
        ((seq (N + 1)).1.2 - (seq 0).1.2)‖
      ≤ (N + 1 : ℝ)⁻¹ * ((N + 1 : ℝ) * (r + ε / 2) + 2 * C) := by
        gcongr; exact (norm_add_le _ _).trans (add_le_add hsum_norm htail_norm)
    _ = r + ε / 2 + (N + 1 : ℝ)⁻¹ * (2 * C) := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
    _ ≤ r + ε := by linarith

/-- **Rådström cancellation** for convex bodies: `dist (K + M) (L + M) = dist K L`. -/
theorem convexBody_dist_add_right (K L M : ConvexBody E) :
    dist (K + M) (L + M) = dist K L :=
  le_antisymm (by simpa using ConvexBody.dist_add_add_le K M L M)
    (hausdorffDist_le_of_infDist dist_nonneg
      (fun _ hx ↦ infDist_le_hausdorffDist_add_right K L M hx)
      (fun _ hy ↦ (infDist_le_hausdorffDist_add_right L K M hy).trans_eq (dist_comm _ _)))

/-- For a separable real Banach space `E`, `ConvexBody E` is an isotropic $L$-space. -/
theorem convexBody_isIsotropicLSpace [CompleteSpace E] [SeparableSpace E] :
    IsIsotropicLSpace (ConvexBody E) := by
  have _ : SeparableSpace (ConvexBody E) := convexBody_separableSpace
  have _ : IsSemilinearSpace (ConvexBody E) :=
    ⟨fun K ↦ ConvexBody.ext (Set.zero_smul_set K.nonempty)⟩
  have _ : IsLSpace (ConvexBody E) :=
    ⟨ConvexBody.dist_smul, fun K L M ↦ by simpa using ConvexBody.dist_add_add_le K M L M⟩
  exact ⟨convexBody_dist_add_right⟩

/-- Every convex body is a convex element of `ConvexBody E`. -/
theorem isConvexElem_convexBody (K : ConvexBody E) : IsConvexElem K :=
  isConvexElem_iff.mpr fun _ _ hα hβ ↦ ConvexBody.ext (Convex.add_smul K.convex hα hβ)

/-- Every singleton convex body `{x}` is convex. -/
theorem isConvexElem_convexBody_singleton (x : E) :
    IsConvexElem (ConvexBody.singleton x) := isConvexElem_convexBody _

/-- Every singleton convex body `{x}` is invertible. -/
theorem isInvertibleElem_convexBody_singleton (x : E) :
    IsInvertibleElem (ConvexBody.singleton x) :=
  isInvertibleElem_iff.mpr ⟨ConvexBody.singleton (-x), ConvexBody.ext (by
    rw [ConvexBody.coe_add, ConvexBody.coe_singleton, ConvexBody.coe_singleton,
      ConvexBody.coe_zero, Set.singleton_add_singleton, add_neg_cancel]; rfl)⟩
end ConvexBodyLSpace

/-! ### 4. Continuity of Scalar Multiplication Is Independent of Definition 3 -/

/-- Complex numbers equipped with a twisted non-continuous real scalar action. -/
structure TwistedComplex where
  /-- Underlying complex number. -/ toComplex : ℂ

namespace TwistedComplex

@[ext] theorem ext {x y : TwistedComplex} (h : x.toComplex = y.toComplex) : x = y := by
  cases x; cases y; congr

@[simp] theorem toComplex_mk (z : ℂ) : (mk z).toComplex = z := by rfl

noncomputable instance instMetricSpace : MetricSpace TwistedComplex :=
  MetricSpace.induced toComplex (fun _ _ h ↦ ext h) inferInstance

/-- Metric on `TwistedComplex`: `dist x y = dist x.toComplex y.toComplex`. -/
theorem dist_eq (x y : TwistedComplex) : dist x y = dist x.toComplex y.toComplex := by rfl

private lemma isometry_toComplex : Isometry toComplex := fun _ _ ↦ by rfl

private lemma isClosedEmbedding_toComplex : Topology.IsClosedEmbedding toComplex where
  __ := isometry_toComplex.isEmbedding
  isClosed_range := by
    rw [show Set.range toComplex = Set.univ from Set.range_eq_univ.mpr fun z ↦ ⟨⟨z⟩, rfl⟩]
    exact isClosed_univ

instance instAddCommMonoid : AddCommMonoid TwistedComplex :=
  let _ : Zero TwistedComplex := ⟨⟨0⟩⟩
  let _ : Add TwistedComplex := ⟨fun x y ↦ ⟨x.toComplex + y.toComplex⟩⟩
  { zero := ⟨0⟩, add := fun x y ↦ ⟨x.toComplex + y.toComplex⟩
    add_assoc := fun _ _ _ ↦ ext (add_assoc _ _ _), zero_add := fun _ ↦ ext (zero_add _)
    add_zero := fun _ ↦ ext (add_zero _), add_comm := fun _ _ ↦ ext (add_comm _ _)
    nsmul := nsmulRec }

@[simp, grind =] theorem toComplex_zero : (0 : TwistedComplex).toComplex = 0 := by rfl
@[simp, grind =] theorem toComplex_add (x y : TwistedComplex) :
    (x + y).toComplex = x.toComplex + y.toComplex := by rfl

instance instCompleteSpace : CompleteSpace TwistedComplex :=
  isometry_toComplex.isUniformInducing.completeSpace
    isClosedEmbedding_toComplex.isClosed_range.isComplete
instance instSeparableSpace : SeparableSpace TwistedComplex :=
  have _ := isClosedEmbedding_toComplex.isEmbedding.secondCountableTopology; inferInstance

private lemma sqrt_two_notMem_span_one : Real.sqrt 2 ∉ Submodule.span ℚ {(1 : ℝ)} := by
  intro h; rw [Submodule.mem_span_singleton] at h; rcases h with ⟨q, hq⟩
  exact irrational_sqrt_two ⟨q, by simpa [Rat.smul_def] using hq⟩

/-- `ℚ`-linear map `ℝ →ₗ[ℚ] ℝ` sending `1 ↦ 0` and `√2 ↦ 1`. -/
noncomputable def twistedPhaseMap : ℝ →ₗ[ℚ] ℝ :=
  (LinearMap.exists_extend_of_notMem (0 : Submodule.span ℚ {(1 : ℝ)} →ₗ[ℚ] ℝ)
    sqrt_two_notMem_span_one 1).choose

theorem twistedPhaseMap_one : twistedPhaseMap 1 = 0 := by
  have hspec := (LinearMap.exists_extend_of_notMem (0 : Submodule.span ℚ {(1 : ℝ)} →ₗ[ℚ] ℝ)
    sqrt_two_notMem_span_one 1).choose_spec.1
  change (LinearMap.exists_extend_of_notMem (0 : Submodule.span ℚ {(1 : ℝ)} →ₗ[ℚ] ℝ)
    sqrt_two_notMem_span_one 1).choose 1 = 0
  simpa using LinearMap.congr_fun hspec ⟨1, Submodule.subset_span rfl⟩

theorem twistedPhaseMap_rat (q : ℚ) : twistedPhaseMap (q : ℝ) = 0 := by
  rw [show (q : ℝ) = q • (1 : ℝ) by simp [Rat.smul_def], twistedPhaseMap.map_smul,
    twistedPhaseMap_one, smul_zero]

theorem twistedPhaseMap_sqrt_two : twistedPhaseMap (Real.sqrt 2) = 1 :=
  (LinearMap.exists_extend_of_notMem (0 : Submodule.span ℚ {(1 : ℝ)} →ₗ[ℚ] ℝ)
    sqrt_two_notMem_span_one 1).choose_spec.2

/-- Multiplicative twisted scaling factor `α · exp(i π φ(log |α|))` for `α ≠ 0`. -/
noncomputable def twistedFactor (α : ℝ) : ℂ :=
  if α = 0 then 0 else
    (α : ℂ) * Complex.exp (Complex.I * ((Real.pi * twistedPhaseMap (Real.log |α|) : ℝ) : ℂ))

theorem norm_twistedFactor (α : ℝ) : ‖twistedFactor α‖ = |α| := by
  by_cases hα : α = 0; · simp [twistedFactor, hα]
  · simp only [twistedFactor, hα, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_I_mul_ofReal, mul_one]

theorem twistedFactor_one : twistedFactor 1 = 1 := by simp [twistedFactor, Real.log_one]
theorem twistedFactor_mul (α β : ℝ) :
    twistedFactor (α * β) = twistedFactor α * twistedFactor β := by
  by_cases hα : α = 0; · simp [twistedFactor, hα]
  by_cases hβ : β = 0; · simp [twistedFactor, hβ]
  simp only [twistedFactor, hα, hβ, mul_ne_zero hα hβ, ↓reduceIte]
  rw [abs_mul, Real.log_mul (abs_ne_zero.mpr hα) (abs_ne_zero.mpr hβ), twistedPhaseMap.map_add]
  push_cast; rw [mul_add, mul_add, Complex.exp_add]; ring

noncomputable instance instDistribMulActionReal : DistribMulAction ℝ TwistedComplex :=
  let _ : SMul ℝ TwistedComplex := ⟨fun α x ↦ ⟨twistedFactor α * x.toComplex⟩⟩
  { smul := fun α x ↦ ⟨twistedFactor α * x.toComplex⟩
    one_smul := fun x ↦ ext <| by
      change twistedFactor 1 * x.toComplex = x.toComplex; simp [twistedFactor_one]
    mul_smul := fun α β x ↦ ext <| by
      change twistedFactor (α * β) * x.toComplex =
        twistedFactor α * (twistedFactor β * x.toComplex); simp [twistedFactor_mul, mul_assoc]
    smul_zero := fun α ↦ ext <| by
      change twistedFactor α * (0 : TwistedComplex).toComplex = (0 : TwistedComplex).toComplex
      simp
    smul_add := fun α x y ↦ ext <| by
      change twistedFactor α * (x + y).toComplex =
        twistedFactor α * x.toComplex + twistedFactor α * y.toComplex; simp [mul_add] }

@[simp, grind =] theorem toComplex_smul (α : ℝ) (x : TwistedComplex) :
    (α • x).toComplex = twistedFactor α * x.toComplex := by rfl
instance instIsSemilinearSpace : IsSemilinearSpace TwistedComplex :=
  ⟨fun _ ↦ ext <| by simp [twistedFactor]⟩

/-- Scalar multiplication on `TwistedComplex` scales distances by `|α|`. -/
theorem dist_smul_eq (α : ℝ) (x y : TwistedComplex) :
    dist (α • x) (α • y) = |α| * dist x y := by
  rw [dist_eq, dist_eq, toComplex_smul, toComplex_smul, Complex.dist_eq, Complex.dist_eq,
    ← mul_sub, norm_mul, norm_twistedFactor]

/-- Addition on `TwistedComplex` is exactly isotropic. -/
theorem dist_add_right_eq (x y z : TwistedComplex) :
    dist (x + z) (y + z) = dist x y := by simp [dist_eq]

end TwistedComplex

/-- `TwistedComplex` satisfies every algebraic, metric-scaling, completeness, separability, and
isotropy condition, yet real scalar multiplication is discontinuous. -/
theorem not_continuousSMul_twistedComplex : ¬ ContinuousSMul ℝ TwistedComplex := by
  intro hcont
  have hex : ∀ n : ℕ,
      ∃ r : ℚ, Real.sqrt 2 - 1 / ((n : ℝ) + 1) < (r : ℝ) ∧ (r : ℝ) < Real.sqrt 2 :=
    fun n ↦ exists_rat_btwn (sub_lt_self _ (by positivity))
  let r : ℕ → ℚ := fun n ↦ (hex n).choose
  have hr_tendsto : Tendsto (fun n : ℕ ↦ (r n : ℝ)) atTop (nhds (Real.sqrt 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun n ↦ ((hex n).choose_spec).1.le) (fun n ↦ ((hex n).choose_spec).2.le)
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub h0
  let α : ℕ → ℝ := fun n ↦ Real.exp ((r n : ℝ) - Real.sqrt 2)
  have hα_tendsto : Tendsto α atTop (nhds 1) := by
    simpa [α, Real.exp_zero, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp
      (by simpa using hr_tendsto.sub (tendsto_const_nhds (x := Real.sqrt 2)))
  have hsmul_eq : ∀ n : ℕ, α n • (⟨1⟩ : TwistedComplex) = ⟨-(α n : ℂ)⟩ := fun n ↦ by
    apply TwistedComplex.ext
    have hpos : 0 < α n := Real.exp_pos _
    rw [TwistedComplex.toComplex_smul, TwistedComplex.twistedFactor,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hpos.ne'), abs_of_pos hpos, mul_one, Real.log_exp,
      TwistedComplex.twistedPhaseMap.map_sub, TwistedComplex.twistedPhaseMap_rat,
      TwistedComplex.twistedPhaseMap_sqrt_two, zero_sub,
      show Complex.I * ((Real.pi * (-1 : ℝ) : ℝ) : ℂ) = -(Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have hlim1 : Tendsto (fun n ↦ α n • (⟨1⟩ : TwistedComplex)) atTop (nhds ⟨1⟩) := by
    simpa [Function.comp_def] using
      ((hcont.continuous_smul.comp (continuous_id.prodMk continuous_const)).tendsto 1).comp
        hα_tendsto
  have hlim2 : Tendsto (fun n ↦ α n • (⟨1⟩ : TwistedComplex)) atTop (nhds ⟨-1⟩) := by
    simp_rw [hsmul_eq]
    have hcn : Continuous fun t : ℝ ↦ (⟨-(t : ℂ)⟩ : TwistedComplex) :=
      TwistedComplex.isClosedEmbedding_toComplex.isEmbedding.continuous_iff.mpr
        Complex.continuous_ofReal.neg
    simpa [Function.comp_def] using (hcn.tendsto 1).comp hα_tendsto
  have heqC : (1 : ℂ) = -1 := congrArg TwistedComplex.toComplex (tendsto_nhds_unique hlim1 hlim2)
  norm_num at heqC

/-- Consequently `TwistedComplex` fails `IsLSpace` (`ContinuousSMul ℝ` fails). -/
theorem not_isLSpace_twistedComplex : ¬ IsLSpace TwistedComplex :=
  fun h ↦ not_continuousSMul_twistedComplex h.toContinuousSMul

/-! ### 5. Section 2.5 Example 2: Monotone Seminorm $(\lambda, \varphi)$-Operators -/

section MonotoneNormOperator

/-- Base map `lam(x) = dist x 0 • y`. -/
def monotoneNormMap {X Y : Type*} [MetricSpace X] [Zero X] [SMul ℝ Y] (y : Y) (x : X) : Y :=
  dist x 0 • y
theorem monotoneNormMap_def {X Y : Type*} [MetricSpace X] [Zero X] [SMul ℝ Y] (y : Y) :
    monotoneNormMap (X := X) y = fun x ↦ dist x 0 • y := by rfl
@[simp, grind =] theorem monotoneNormMap_apply {X Y : Type*} [MetricSpace X] [Zero X] [SMul ℝ Y]
    (y : Y) (x : X) : monotoneNormMap y x = dist x 0 • y := by rfl

/-- Monotone-seminorm operator `Λ(f) = N(dist (f ·) 0) • y`. -/
noncomputable def monotoneNormOp {T X Y : Type*} [MeasurableSpace T] [MetricSpace X] [Zero X]
    [SeparableSpace X] [SMul ℝ Y] (N : Seminorm ℝ (BoundedMeasurableFun T ℝ)) (y : Y)
    (f : BoundedMeasurableFun T X) : Y :=
  N (BoundedMeasurableFun.distFun f 0) • y
theorem monotoneNormOp_def {T X Y : Type*} [MeasurableSpace T] [MetricSpace X] [Zero X]
    [SeparableSpace X] [SMul ℝ Y] (N : Seminorm ℝ (BoundedMeasurableFun T ℝ)) (y : Y) :
    monotoneNormOp (X := X) N y = fun f ↦ N (BoundedMeasurableFun.distFun f 0) • y := by rfl
@[simp, grind =] theorem monotoneNormOp_apply {T X Y : Type*} [MeasurableSpace T] [MetricSpace X]
    [Zero X] [SeparableSpace X] [SMul ℝ Y] (N : Seminorm ℝ (BoundedMeasurableFun T ℝ)) (y : Y)
    (f : BoundedMeasurableFun T X) :
    monotoneNormOp N y f = N (BoundedMeasurableFun.distFun f 0) • y := by rfl

private lemma seminorm_abs_sub_le_of_mono {T : Type*} [MeasurableSpace T]
    (N : Seminorm ℝ (BoundedMeasurableFun T ℝ))
    (hN : ∀ ⦃u v : BoundedMeasurableFun T ℝ⦄, (∀ t, 0 ≤ u t) → (∀ t, u t ≤ v t) → N u ≤ N v)
    {u v : BoundedMeasurableFun T ℝ} (hu : ∀ t, 0 ≤ u t) (hv : ∀ t, 0 ≤ v t) :
    |N u - N v| ≤ N (BoundedMeasurableFun.distFun u v) := by
  have h1 : N u ≤ N v + N (BoundedMeasurableFun.distFun u v) :=
    (hN hu fun t ↦ by
      simp only [BoundedMeasurableFun.add_apply, BoundedMeasurableFun.distFun_apply, Real.dist_eq]
      linarith [le_abs_self (u t - v t)]).trans (map_add_le_add N v _)
  have h2 : N v ≤ N u + N (BoundedMeasurableFun.distFun u v) :=
    (hN hv fun t ↦ by
      simp only [BoundedMeasurableFun.add_apply, BoundedMeasurableFun.distFun_apply, Real.dist_eq]
      linarith [neg_le_abs (u t - v t)]).trans (map_add_le_add N u _)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- A monotone seminorm on `B(T, ℝ)` induces a `(monotoneNormMap y, N)`-type operator
`monotoneNormOp N y`. -/
theorem isLambdaPhiOperator_monotoneNormOp {T X Y : Type*} [MeasurableSpace T]
    [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]
    [MetricSpace Y] [AddCommMonoid Y] [DistribMulAction ℝ Y] [IsIsotropicLSpace Y]
    {y : Y} (hyc : IsConvexElem y) (hy1 : dist y 0 ≤ 1)
    (N : Seminorm ℝ (BoundedMeasurableFun T ℝ))
    (hN : ∀ ⦃u v : BoundedMeasurableFun T ℝ⦄, (∀ t, 0 ≤ u t) → (∀ t, u t ≤ v t) → N u ≤ N v) :
    IsLambdaPhiOperator (monotoneNormMap y) (fun u ↦ N u) (monotoneNormOp (X := X) N y) := by
  have hlam : IsHomogeneousLipschitz (monotoneNormMap (X := X) y) :=
    isHomogeneousLipschitz_iff.mpr ⟨isPosHomogeneous_iff.mpr fun α hα x ↦ by
      simp only [monotoneNormMap_apply, dist_smul_zero_of_isLSpace, abs_of_nonneg hα, mul_smul],
     isNonexpansiveMap_iff.mpr fun x₁ x₂ ↦
      (dist_smul_of_isConvexElem_le hyc dist_nonneg dist_nonneg).trans <|
        (mul_le_of_le_one_right (abs_nonneg _) hy1).trans (abs_dist_sub_le x₁ x₂ 0)⟩
  refine ⟨hlam, isMonotoneFunctional_iff.mpr fun u v hu huv ↦ hN hu huv, fun f g ↦ ?_,
      fun u hu x ↦ ?_⟩
  · have hdist_comp : BoundedMeasurableFun.distFun
          (f.compNonexpansive (monotoneNormMap y) hlam.isNonexpansiveMap)
          (g.compNonexpansive (monotoneNormMap y) hlam.isNonexpansiveMap) =
        dist y 0 • BoundedMeasurableFun.distFun
          (BoundedMeasurableFun.distFun f 0) (BoundedMeasurableFun.distFun g 0) := by
      ext t
      simp [Real.dist_eq, dist_smul_of_isConvexElem_eq hyc dist_nonneg dist_nonneg, mul_comm]
    calc
      dist (monotoneNormOp N y f) (monotoneNormOp N y g)
        = |N (BoundedMeasurableFun.distFun f 0) - N (BoundedMeasurableFun.distFun g 0)| *
            dist y 0 := dist_smul_of_isConvexElem_eq hyc (apply_nonneg N _) (apply_nonneg N _)
      _ ≤ N (BoundedMeasurableFun.distFun
            (BoundedMeasurableFun.distFun f 0) (BoundedMeasurableFun.distFun g 0)) *
            dist y 0 := by
          gcongr
          exact seminorm_abs_sub_le_of_mono N hN
            (fun _ ↦ by rw [BoundedMeasurableFun.distFun_apply]; exact dist_nonneg)
            (fun _ ↦ by rw [BoundedMeasurableFun.distFun_apply]; exact dist_nonneg)
      _ = N (BoundedMeasurableFun.distFun
            (f.compNonexpansive (monotoneNormMap y) hlam.isNonexpansiveMap)
            (g.compNonexpansive (monotoneNormMap y) hlam.isNonexpansiveMap)) := by
          rw [hdist_comp, map_smul_eq_mul, Real.norm_of_nonneg dist_nonneg, mul_comm]
  · have hu_dist : BoundedMeasurableFun.distFun (u.smulConst x) 0 = dist x 0 • u := by
      ext t; simp [dist_smul_zero_of_isLSpace, abs_of_nonneg (hu t), mul_comm]
    rw [monotoneNormOp_apply, hu_dist, map_smul_eq_mul, Real.norm_of_nonneg dist_nonneg,
      mul_comm, mul_smul, monotoneNormMap_apply]

/-- For any nontrivial $L$-space `X`, `y ∈ Y^c \ {0}`, and monotone seminorm `N` failing
additivity on nonnegative `u, v ∈ B(T, ℝ)`, `monotoneNormOp N y` is not additive. -/
theorem not_additive_monotoneNormOp {T X Y : Type*} [MeasurableSpace T]
    [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]
    [MetricSpace Y] [AddCommMonoid Y] [DistribMulAction ℝ Y] [IsIsotropicLSpace Y]
    {y : Y} (hyc : IsConvexElem y) (hy0 : y ≠ 0) (hx : ∃ x : X, x ≠ 0)
    (N : Seminorm ℝ (BoundedMeasurableFun T ℝ))
    (hN : ∀ ⦃u v : BoundedMeasurableFun T ℝ⦄, (∀ t, 0 ≤ u t) → (∀ t, u t ≤ v t) → N u ≤ N v)
    (huv : ∃ u v : BoundedMeasurableFun T ℝ,
      (∀ t, 0 ≤ u t) ∧ (∀ t, 0 ≤ v t) ∧ N (u + v) ≠ N u + N v) :
    ¬ ∀ f g : BoundedMeasurableFun T X,
        monotoneNormOp N y (f + g) = monotoneNormOp N y f + monotoneNormOp N y g := by
  intro hadd; rcases hx with ⟨x, hx0⟩; rcases huv with ⟨u, v, hu, hv, hNne⟩
  have hlt : N (u + v) < N u + N v := (map_add_le_add N u v).lt_of_ne hNne
  let f : BoundedMeasurableFun T X := u.smulConst x
  let g : BoundedMeasurableFun T X := v.smulConst x
  have hfg_le : N (BoundedMeasurableFun.distFun (f + g) 0) ≤ dist x 0 * N (u + v) := by
    have hle : N (BoundedMeasurableFun.distFun (f + g) 0) ≤ N (dist x 0 • (u + v)) :=
      hN (fun _ ↦ by rw [BoundedMeasurableFun.distFun_apply]; exact dist_nonneg) fun t ↦ by
        simpa [f, g, dist_smul_zero_of_isLSpace, abs_of_nonneg (hu t), abs_of_nonneg (hv t),
          mul_comm, mul_add] using dist_add_add_le (u t • x) 0 (v t • x) 0
    rwa [map_smul_eq_mul, Real.norm_of_nonneg dist_nonneg] at hle
  have hmap : ∀ w : BoundedMeasurableFun T ℝ, (∀ t, 0 ≤ w t) →
      monotoneNormOp N y (w.smulConst x) = (dist x 0 * N w) • y := fun w hw ↦ by
    have hw_dist : BoundedMeasurableFun.distFun (w.smulConst x) 0 = dist x 0 • w := by
      ext t; simp [dist_smul_zero_of_isLSpace, abs_of_nonneg (hw t), mul_comm]
    rw [monotoneNormOp_apply, hw_dist, map_smul_eq_mul, Real.norm_of_nonneg dist_nonneg]
  have heq := hadd f g
  rw [hmap u hu, hmap v hv, ← isConvexElem_iff.mp hyc (mul_nonneg dist_nonneg (apply_nonneg N u))
    (mul_nonneg dist_nonneg (apply_nonneg N v)), ← mul_add, monotoneNormOp_apply] at heq
  have hdist : dist (N (BoundedMeasurableFun.distFun (f + g) 0) • y)
      ((dist x 0 * (N u + N v)) • y) = 0 := by rw [heq, dist_self]
  rw [dist_smul_of_isConvexElem_eq hyc (apply_nonneg N _)
    (mul_nonneg dist_nonneg (add_nonneg (apply_nonneg N u) (apply_nonneg N v)))] at hdist
  rcases mul_eq_zero.mp hdist with hdiff | hyz
  · linarith [abs_eq_zero.mp hdiff, mul_lt_mul_of_pos_left hlt (dist_pos.mpr hx0)]
  · exact hy0 (dist_eq_zero.mp hyz)

/-- Uniform supremum seminorm `u ↦ dist u 0` on `BoundedMeasurableFun T ℝ`. -/
noncomputable def supSeminorm (T : Type*) [MeasurableSpace T] :
    Seminorm ℝ (BoundedMeasurableFun T ℝ) where
  toFun u := dist u 0
  map_zero' := dist_self 0
  add_le' u v := by
    rw [BoundedMeasurableFun.dist_le_iff (add_nonneg dist_nonneg dist_nonneg)]; intro t
    simpa [Real.dist_eq] using (abs_add_le (u t) (v t)).trans
      (add_le_add (by simpa [Real.dist_eq] using BoundedMeasurableFun.dist_apply_le_dist u 0 t)
        (by simpa [Real.dist_eq] using BoundedMeasurableFun.dist_apply_le_dist v 0 t))
  neg' u := by
    simp only [BoundedMeasurableFun.dist_eq_iSup, BoundedMeasurableFun.neg_apply,
      BoundedMeasurableFun.zero_apply, Real.dist_eq, sub_zero, abs_neg]
  smul' a u := by
    by_cases hT : Nonempty T
    · simp only [BoundedMeasurableFun.dist_eq_iSup, BoundedMeasurableFun.smul_apply,
        BoundedMeasurableFun.zero_apply, Real.dist_eq, sub_zero, smul_eq_mul, abs_mul,
        Real.norm_eq_abs]
      exact (Real.mul_iSup_of_nonneg (abs_nonneg a) _).symm
    · rw [not_nonempty_iff] at hT; simp [BoundedMeasurableFun.dist_eq_iSup]

@[simp, grind =] theorem supSeminorm_apply {T : Type*} [MeasurableSpace T]
    (u : BoundedMeasurableFun T ℝ) : supSeminorm T u = dist u 0 := by rfl

/-- The uniform supremum seminorm `supSeminorm T` is monotone on nonnegative functions. -/
theorem supSeminorm_mono {T : Type*} [MeasurableSpace T]
    {u v : BoundedMeasurableFun T ℝ} (hu : ∀ t, 0 ≤ u t) (huv : ∀ t, u t ≤ v t) :
    supSeminorm T u ≤ supSeminorm T v := by
  rw [supSeminorm_apply, supSeminorm_apply, BoundedMeasurableFun.dist_le_iff dist_nonneg]; intro t
  have hvt : dist (u t) 0 ≤ dist (v t) 0 := by
    simpa [Real.dist_eq, abs_of_nonneg (hu t), abs_of_nonneg ((hu t).trans (huv t))] using huv t
  rw [BoundedMeasurableFun.zero_apply]
  exact hvt.trans (by simpa only [BoundedMeasurableFun.zero_apply] using
    BoundedMeasurableFun.dist_apply_le_dist v 0 t)

/-- Concrete `(monotoneNormMap 1, supSeminorm T)`-operator on real-valued functions. -/
theorem isLambdaPhiOperator_supSeminorm_real (T : Type*) [MeasurableSpace T] :
    IsLambdaPhiOperator (monotoneNormMap (X := ℝ) (1 : ℝ)) (fun u ↦ supSeminorm T u)
      (monotoneNormOp (supSeminorm T) (1 : ℝ)) :=
  isLambdaPhiOperator_monotoneNormOp (isConvexElem_of_module 1) (by simp) (supSeminorm T)
    (fun _ _ hu huv ↦ supSeminorm_mono hu huv)

/-- Concrete non-additivity witness on `T = Set.Icc (0 : ℝ) 1` with `X = Y = ℝ`, `y = 1`,
`N = supSeminorm`, and disjoint half-interval indicators: `Λ(f + g) = 1 ≠ 2 = Λ f + Λ g`. -/
theorem not_additive_supSeminorm_Icc :
    ∃ f g : BoundedMeasurableFun (Set.Icc (0 : ℝ) 1) ℝ,
      monotoneNormOp (supSeminorm _) (1 : ℝ) (f + g) = 1 ∧
      monotoneNormOp (supSeminorm _) (1 : ℝ) f +
        monotoneNormOp (supSeminorm _) (1 : ℝ) g = 2 ∧
      monotoneNormOp (supSeminorm _) (1 : ℝ) (f + g) ≠
        monotoneNormOp (supSeminorm _) (1 : ℝ) f +
          monotoneNormOp (supSeminorm _) (1 : ℝ) g := by
  let T := Set.Icc (0 : ℝ) 1
  let Q₁ : Set T := {t : T | (t : ℝ) ≤ 1 / 2}
  let Q₂ : Set T := {t : T | 1 / 2 < (t : ℝ)}
  have hQ₁ : MeasurableSet Q₁ :=
    (isClosed_le continuous_subtype_val continuous_const).measurableSet
  have hQ₂ : MeasurableSet Q₂ := (isOpen_lt continuous_const continuous_subtype_val).measurableSet
  let f : BoundedMeasurableFun T ℝ := BoundedMeasurableFun.indicatorOne hQ₁
  let g : BoundedMeasurableFun T ℝ := BoundedMeasurableFun.indicatorOne hQ₂
  have hval : ∀ {Q : Set T} (hQ : MeasurableSet Q) {t₀ : T}, t₀ ∈ Q →
      monotoneNormOp (supSeminorm T) (1 : ℝ) (BoundedMeasurableFun.indicatorOne hQ) = 1 :=
    fun {Q} hQ {t₀} ht₀ ↦ by
      have hdist : BoundedMeasurableFun.distFun (BoundedMeasurableFun.indicatorOne hQ) 0 =
          BoundedMeasurableFun.indicatorOne hQ :=
        BoundedMeasurableFun.ext fun t ↦ by by_cases ht : t ∈ Q <;> simp [ht]
      have hd : dist (BoundedMeasurableFun.indicatorOne hQ) 0 = 1 := le_antisymm
        ((BoundedMeasurableFun.dist_le_iff zero_le_one).2 fun t ↦ by
          by_cases ht : t ∈ Q <;> simp [ht])
        (by simpa [ht₀] using
          BoundedMeasurableFun.dist_apply_le_dist (BoundedMeasurableFun.indicatorOne hQ) 0 t₀)
      rw [monotoneNormOp_apply, hdist, supSeminorm_apply, hd, smul_eq_mul, mul_one]
  have hf1 := hval hQ₁ (t₀ := ⟨0, ⟨le_rfl, zero_le_one⟩⟩) (by norm_num [Q₁])
  have hg1 := hval hQ₂ (t₀ := ⟨1, ⟨zero_le_one, le_rfl⟩⟩) (by norm_num [Q₂])
  have hfg1 : monotoneNormOp (supSeminorm T) (1 : ℝ) (f + g) = 1 := by
    have hfg : f + g = BoundedMeasurableFun.indicatorOne MeasurableSet.univ :=
      BoundedMeasurableFun.ext fun t ↦ by
        simp only [BoundedMeasurableFun.add_apply, f, g, BoundedMeasurableFun.indicatorOne_apply]
        by_cases ht : (t : ℝ) ≤ 1 / 2
        · simp [show t ∈ Q₁ from ht, show t ∉ Q₂ from not_lt_of_ge ht]
        · simp [show t ∉ Q₁ from ht, show t ∈ Q₂ from lt_of_not_ge ht]
    simpa only [hfg] using hval MeasurableSet.univ (t₀ := ⟨0, ⟨le_rfl, zero_le_one⟩⟩) trivial
  exact ⟨f, g, hfg1, by rw [hf1, hg1]; norm_num, by rw [hfg1, hf1, hg1]; norm_num⟩

end MonotoneNormOperator

end Papers.arxiv_2508_18747
