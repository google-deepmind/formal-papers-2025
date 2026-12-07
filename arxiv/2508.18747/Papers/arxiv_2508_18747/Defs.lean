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

public import Mathlib.Analysis.Normed.Module.Basic

/-! # Optimal Recovery Framework, $L$-Spaces, and Hölder Classes

Foundational definitions and algebraic-metric infrastructure in `Papers.arxiv_2508_18747` for
optimal recovery, semilinear spaces, $L$-spaces, convexifying operators, invertible elements,
signed lifts, moduli of continuity, and Hölder classes $H^\omega(T, X)$ (`arXiv:2508.18747v1`).

## Main declarations
* `recoveryError`, `optimalRecoveryError`, `IsOptimalRecoveryMethod`,
  `half_edist_le_optimalRecoveryError`, `ofReal_half_dist_le_optimalRecoveryError`.
* `IsSemilinearSpace`, `IsConvexElem`, `convexSubmonoid`, `IsLSpace`, `IsIsotropicLSpace`.
* `IsNonexpansiveMap`, `IsInvertibleElem`, `invElem`, `ConvexifyingOperator`,
  `posPart`, `negPart`, `signedLift`, `ModulusOfContinuity`, `hoelderClass`.

## Source correspondence
* Sections 1 & 4.1:
  `recoveryError`, `optimalRecoveryError`, `IsOptimalRecoveryMethod`,
  `half_edist_le_optimalRecoveryError`, `ofReal_half_dist_le_optimalRecoveryError`.
* Section 2.1: `IsSemilinearSpace`,
  `IsConvexElem`, `isConvexElem_of_module`, `IsLSpace`, `dist_add_add_le`, `IsIsotropicLSpace`.
* Sections 2.3–2.4: `ConvexifyingOperator`,
  `ConvexifyingOperator.apply_eq_self_of_isConvexElem`,
  `ConvexifyingOperator.map_invElem`, `IsInvertibleElem.isConvexElem_invElem`,
  `dist_self_invElem_eq_two_mul`, `signedLift`, `signedLift_mem_hoelderClass`,
  `nonneg_smul_mem_hoelderClass`.

## Formalization Notes
* Section 2.1 Definition 3 (`IsLSpace`): Continuity of real scalar multiplication
  (`ContinuousSMul ℝ X`) is not stated explicitly in the preprint's definition of an $L$-space,
  but is implicitly required for scalar products `t ↦ u t • x` to be measurable when $x \notin X^c$
  and is satisfied by all standard examples; see `README.md#formalization-notes`.
-/

public section

open TopologicalSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_18747

/-! ### 1. Optimal Recovery Framework and Auxiliary Lower Bound -/

section EMetric

variable {Z Y X : Type*} [PseudoEMetricSpace X]

section Defs

variable (Λ : Z → X) (W : Set Z) (I : W → Y) (Φ : Y → X)

/-- Worst-case error `⨆ w : W, edist (Λ w) (Φ (I w))` of recovering `Λ` on `W` from `I` by `Φ`. -/
noncomputable def recoveryError : ℝ≥0∞ := ⨆ w : W, edist (Λ w.1) (Φ (I w))

/-- Optimal recovery error `⨅ Φ : Y → X, recoveryError Λ W I Φ` of `Λ` on `W` given `I`. -/
noncomputable def optimalRecoveryError : ℝ≥0∞ := ⨅ Ψ : Y → X, recoveryError Λ W I Ψ

/-- Optimality predicate `recoveryError Λ W I Φ = optimalRecoveryError Λ W I` for `Φ`. -/
def IsOptimalRecoveryMethod : Prop := recoveryError Λ W I Φ = optimalRecoveryError Λ W I

theorem recoveryError_def : recoveryError Λ W I Φ = ⨆ w : W, edist (Λ w.1) (Φ (I w)) := by rfl

theorem optimalRecoveryError_def : optimalRecoveryError Λ W I = ⨅ Ψ, recoveryError Λ W I Ψ := by rfl

end Defs

variable {Λ : Z → X} {W : Set Z} {I : W → Y} {Φ : Y → X}

theorem edist_le_recoveryError {w : Z} (hw : w ∈ W) :
    edist (Λ w) (Φ (I ⟨w, hw⟩)) ≤ recoveryError Λ W I Φ :=
  le_iSup (fun u : W ↦ edist (Λ u.1) (Φ (I u))) ⟨w, hw⟩

@[simp, grind =] theorem recoveryError_le_iff {C : ℝ≥0∞} :
    recoveryError Λ W I Φ ≤ C ↔ ∀ (w : Z) (hw : w ∈ W), edist (Λ w) (Φ (I ⟨w, hw⟩)) ≤ C :=
  iSup_le_iff.trans Subtype.forall

theorem optimalRecoveryError_le (Φ : Y → X) : optimalRecoveryError Λ W I ≤ recoveryError Λ W I Φ :=
  iInf_le _ Φ

@[simp, grind =] theorem le_optimalRecoveryError_iff {C : ℝ≥0∞} :
    C ≤ optimalRecoveryError Λ W I ↔ ∀ Ψ : Y → X, C ≤ recoveryError Λ W I Ψ := le_iInf_iff

theorem isOptimalRecoveryMethod_iff :
    IsOptimalRecoveryMethod Λ W I Φ ↔ recoveryError Λ W I Φ = optimalRecoveryError Λ W I := by
  exact Iff.rfl

/-- Matching upper and lower bounds certify optimality of `Φ`. -/
theorem IsOptimalRecoveryMethod.of_recoveryError_le_of_le {C : ℝ≥0∞}
    (h1 : recoveryError Λ W I Φ ≤ C) (h2 : C ≤ optimalRecoveryError Λ W I) :
    IsOptimalRecoveryMethod Λ W I Φ := le_antisymm (h1.trans h2) (optimalRecoveryError_le Φ)

/-- Lower bound on optimal recovery for inputs `f, g ∈ W` with identical information. -/
theorem half_edist_le_optimalRecoveryError {f g : Z} (hf : f ∈ W) (hg : g ∈ W)
    (hI : I ⟨f, hf⟩ = I ⟨g, hg⟩) : edist (Λ f) (Λ g) / 2 ≤ optimalRecoveryError Λ W I := by
  rw [le_optimalRecoveryError_iff]; intro Ψ
  rw [ENNReal.div_le_iff_le_mul (by norm_num) (by norm_num), mul_two]
  refine (edist_triangle _ (Ψ (I ⟨f, hf⟩)) _).trans ?_; rw [hI, edist_comm (Ψ (I ⟨g, hg⟩)) (Λ g)]
  exact add_le_add (hI ▸ edist_le_recoveryError hf) (edist_le_recoveryError hg)

/-- Multiplicative `1 / 2` form of `half_edist_le_optimalRecoveryError`. -/
theorem one_half_mul_edist_le_optimalRecoveryError {f g : Z} (hf : f ∈ W) (hg : g ∈ W)
    (hI : I ⟨f, hf⟩ = I ⟨g, hg⟩) : (1 / 2) * edist (Λ f) (Λ g) ≤ optimalRecoveryError Λ W I := by
  simpa [div_eq_mul_inv, mul_comm] using half_edist_le_optimalRecoveryError hf hg hI

end EMetric

section Metric

variable {Z Y X : Type*} [PseudoMetricSpace X] {Λ : Z → X} {W : Set Z} {I : W → Y} {Φ : Y → X}

theorem recoveryError_le_ofReal_iff {C : ℝ} (hC : 0 ≤ C) : recoveryError Λ W I Φ ≤ .ofReal C ↔
    ∀ (w : Z) (hw : w ∈ W), dist (Λ w) (Φ (I ⟨w, hw⟩)) ≤ C := by
  simp_rw [recoveryError_le_iff, edist_dist, ENNReal.ofReal_le_ofReal_iff hC]

/-- Lower bound on `optimalRecoveryError` from a metric witness for every recovery method. -/
theorem ofReal_le_optimalRecoveryError_of_forall {C : ℝ}
    (h : ∀ Ψ : Y → X, ∃ (w : Z) (hw : w ∈ W), C ≤ dist (Λ w) (Ψ (I ⟨w, hw⟩))) :
    ENNReal.ofReal C ≤ optimalRecoveryError Λ W I := by
  rw [le_optimalRecoveryError_iff]; intro Ψ; rcases h Ψ with ⟨w, hw, hwC⟩
  exact (ENNReal.ofReal_le_ofReal hwC).trans (edist_dist (Λ w) _ ▸ edist_le_recoveryError hw)

/-- Metric-distance lower bound on optimal recovery for indistinguishable `f, g ∈ W`. -/
theorem ofReal_half_dist_le_optimalRecoveryError {f g : Z} (hf : f ∈ W) (hg : g ∈ W)
    (hI : I ⟨f, hf⟩ = I ⟨g, hg⟩) : .ofReal (dist (Λ f) (Λ g) / 2) ≤ optimalRecoveryError Λ W I := by
  rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat, ← edist_dist]
  exact half_edist_le_optimalRecoveryError hf hg hI

end Metric

/-! ### 2. Semilinear Spaces and $L$-Spaces -/

/-- Commutative additive monoid with distributive real action satisfying `(0 : ℝ) • x = 0`. -/
class IsSemilinearSpace (X : Type*) [AddCommMonoid X] [DistribMulAction ℝ X] : Prop where
  /-- Scalar multiplication by `0 : ℝ` annihilates every element. -/
  zero_smul_eq (x : X) : (0 : ℝ) • x = 0

@[scoped simp, scoped grind =] theorem zero_smul_semilinear {X : Type*} [AddCommMonoid X]
    [DistribMulAction ℝ X] [IsSemilinearSpace X] (x : X) : (0 : ℝ) • x = 0 :=
  IsSemilinearSpace.zero_smul_eq x

/-- Every real module is a semilinear space. -/
instance instIsSemilinearSpaceOfModule (X : Type*) [AddCommMonoid X] [Module ℝ X] :
    IsSemilinearSpace X := ⟨zero_smul ℝ⟩

/-- An element `x` is convex (`x ∈ X^c`) if `(α + β) • x = α • x + β • x` for all `α, β ≥ 0`. -/
def IsConvexElem {X : Type*} [AddCommMonoid X] [SMul ℝ X] (x : X) : Prop :=
  ∀ ⦃α β : ℝ⦄, 0 ≤ α → 0 ≤ β → (α + β) • x = α • x + β • x

theorem isConvexElem_iff {X : Type*} [AddCommMonoid X] [SMul ℝ X] {x : X} :
    IsConvexElem x ↔ ∀ ⦃α β : ℝ⦄, 0 ≤ α → 0 ≤ β → (α + β) • x = α • x + β • x := by exact Iff.rfl

section ConvexElem

variable {X : Type*} [AddCommMonoid X] [DistribMulAction ℝ X]

@[simp] theorem isConvexElem_zero : IsConvexElem (0 : X) := fun _ _ _ _ ↦ by simp

/-- Sums of convex elements are convex. -/
theorem IsConvexElem.add {x y : X} (hx : IsConvexElem x) (hy : IsConvexElem y) :
    IsConvexElem (x + y) := fun α β hα hβ ↦ by
  rw [smul_add, hx hα hβ, hy hα hβ, smul_add, smul_add, add_add_add_comm]

/-- Any real scalar multiple (including negative scalars) of a convex element is convex. -/
theorem IsConvexElem.smul {x : X} (hx : IsConvexElem x) (γ : ℝ) : IsConvexElem (γ • x) :=
  fun α β hα hβ ↦ by rw [smul_smul, mul_comm, ← smul_smul, hx hα hβ, smul_add, smul_smul,
    smul_smul, mul_comm γ α, mul_comm γ β, ← smul_smul, ← smul_smul]

private lemma two_smul_of_isConvexElem {x : X} (hx : IsConvexElem x) : (2 : ℝ) • x = x + x := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, hx zero_le_one zero_le_one, one_smul]

end ConvexElem

/-- The additive submonoid `X^c` of convex elements of `X`. -/
def convexSubmonoid (X : Type*) [AddCommMonoid X] [DistribMulAction ℝ X] : AddSubmonoid X :=
  ⟨⟨{x : X | IsConvexElem x}, fun {_ _} hx hy ↦ hx.add hy⟩, isConvexElem_zero⟩

@[simp, grind =] theorem mem_convexSubmonoid_iff {X : Type*} [AddCommMonoid X]
    [DistribMulAction ℝ X] {x : X} : x ∈ convexSubmonoid X ↔ IsConvexElem x := by exact Iff.rfl

/-- In a real module, every element is convex (`X = X^c`). -/
theorem isConvexElem_of_module {X : Type*} [AddCommMonoid X] [Module ℝ X] (x : X) :
    IsConvexElem x := fun _ _ _ _ ↦ add_smul _ _ x

/-- Complete, separable semilinear metric space with continuous scalar action, absolute homogeneity,
and semi-isotropy `dist (x + z) (y + z) ≤ dist x y`. -/
class IsLSpace (X : Type*) [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] : Prop
    extends IsSemilinearSpace X, CompleteSpace X, SeparableSpace X, ContinuousSMul ℝ X where
  /-- Scalar multiplication scales distances by `|α|`. -/
  dist_smul_eq (α : ℝ) (x y : X) : dist (α • x) (α • y) = |α| * dist x y
  /-- Semi-isotropy of the metric under right translation. -/
  dist_add_right_le (x y z : X) : dist (x + z) (y + z) ≤ dist x y

/-- Every separable real Banach space is an $L$-space. -/
instance instIsLSpaceOfNormedSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [SeparableSpace X] : IsLSpace X :=
  ⟨fun α x y ↦ by simpa [Real.norm_eq_abs] using dist_smul₀ α x y,
    fun x y z ↦ (dist_add_right x y z).le⟩

section LSpace

variable {X : Type*} [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]

theorem dist_smul_zero_of_isLSpace (α : ℝ) (x : X) : dist (α • x) 0 = |α| * dist x 0 := by
  simpa using IsLSpace.dist_smul_eq α x 0

/-- Semi-isotropy of the metric under left translation. -/
theorem dist_add_left_le (z x y : X) : dist (z + x) (z + y) ≤ dist x y := by
  simpa only [add_comm z] using IsLSpace.dist_add_right_le x y z

/-- Subadditivity of distance between sums: `dist (x + z) (y + w) ≤ dist x y + dist z w`. -/
theorem dist_add_add_le (x y z w : X) : dist (x + z) (y + w) ≤ dist x y + dist z w :=
  (dist_triangle (x + z) (y + z) (y + w)).trans
    (add_le_add (IsLSpace.dist_add_right_le x y z) (dist_add_left_le y z w))

/-- Distance between finite sums in an $L$-space is bounded by the sum of pointwise distances. -/
theorem dist_sum_sum_le {ι : Type*} (s : Finset ι) (f g : ι → X) :
    dist (∑ i ∈ s, f i) (∑ i ∈ s, g i) ≤ ∑ i ∈ s, dist (f i) (g i) := by
  classical
  exact Finset.induction_on s (by simp) fun a s ha ih ↦ by
    simp only [Finset.sum_insert ha]; exact (dist_add_add_le _ _ _ _).trans (add_le_add le_rfl ih)

/-- Addition is jointly continuous on any $L$-space. -/
theorem continuous_add_of_isLSpace : Continuous fun p : X × X ↦ p.1 + p.2 := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q ↦ ?_).continuous
  exact (dist_add_add_le _ _ _ _).trans <|
    (add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq
      (by simp only [Prod.dist_eq]; push_cast; ring)

/-- The subset `{x : X | IsConvexElem x}` of convex elements is closed in any $L$-space. -/
theorem isClosed_setOf_isConvexElem : IsClosed {x : X | IsConvexElem x} := by
  simp only [IsConvexElem, Set.ofPred_forall]
  exact isClosed_iInter fun α ↦ isClosed_iInter fun β ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_eq (continuous_const_smul (α + β))
      (continuous_add_of_isLSpace.comp ((continuous_const_smul α).prodMk (continuous_const_smul β)))

private lemma dist_smul_of_isConvexElem_le_aux {x : X} (hx : IsConvexElem x) {α β : ℝ}
    (hβ : 0 ≤ β) (h : β ≤ α) : dist (α • x) (β • x) ≤ |α - β| * dist x 0 := by
  rw [show α = (α - β) + β by ring, hx (sub_nonneg.mpr h) hβ]
  simpa [dist_smul_zero_of_isLSpace] using IsLSpace.dist_add_right_le ((α - β) • x) 0 (β • x)

/-- For `x ∈ X^c` in an $L$-space and `α, β ≥ 0`, `dist (α • x) (β • x) ≤ |α - β| * dist x 0`. -/
theorem dist_smul_of_isConvexElem_le {x : X} (hx : IsConvexElem x) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) : dist (α • x) (β • x) ≤ |α - β| * dist x 0 := by
  rcases le_total β α with h | h; · exact dist_smul_of_isConvexElem_le_aux hx hβ h
  · rw [dist_comm, abs_sub_comm]; exact dist_smul_of_isConvexElem_le_aux hx hα h

end LSpace

/-- An $L$-space is isotropic if right translation preserves distances with equality. -/
class IsIsotropicLSpace (X : Type*) [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] :
    Prop extends IsLSpace X where
  /-- Exact translation invariance of the metric on the right. -/
  dist_add_right_eq (x y z : X) : dist (x + z) (y + z) = dist x y

/-- Every separable real Banach space is an isotropic $L$-space. -/
instance instIsIsotropicLSpaceOfNormedSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [SeparableSpace X] : IsIsotropicLSpace X := ⟨dist_add_right⟩

section IsotropicLSpace

variable {X : Type*} [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsIsotropicLSpace X]

/-- Left translation preserves distances in an isotropic $L$-space. -/
theorem dist_add_left_eq (z x y : X) : dist (z + x) (z + y) = dist x y := by
  simpa only [add_comm z] using IsIsotropicLSpace.dist_add_right_eq x y z

private lemma dist_smul_of_isConvexElem_eq_aux {x : X} (hx : IsConvexElem x) {α β : ℝ}
    (hβ : 0 ≤ β) (h : β ≤ α) : dist (α • x) (β • x) = |α - β| * dist x 0 := by
  rw [show α = (α - β) + β by ring, hx (sub_nonneg.mpr h) hβ]
  simpa [dist_smul_zero_of_isLSpace] using
    IsIsotropicLSpace.dist_add_right_eq ((α - β) • x) 0 (β • x)

/-- Equality `dist (α • x) (β • x) = |α - β| * dist x 0` for `x ∈ X^c` and `α, β ≥ 0`. -/
theorem dist_smul_of_isConvexElem_eq {x : X} (hx : IsConvexElem x) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) : dist (α • x) (β • x) = |α - β| * dist x 0 := by
  rcases le_total β α with h | h; · exact dist_smul_of_isConvexElem_eq_aux hx hβ h
  · rw [dist_comm, abs_sub_comm]; exact dist_smul_of_isConvexElem_eq_aux hx hα h

end IsotropicLSpace

/-! ### 3. Convexifying Operators, Invertible Elements, Signed Lift, and $H^\omega(T, X)$ -/

section Nonexpansive

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {lam : X → Y}

/-- A map `lam : X → Y` is nonexpansive ($1$-Lipschitz) if `dist (lam x) (lam y) ≤ dist x y`. -/
def IsNonexpansiveMap (lam : X → Y) : Prop := ∀ x y : X, dist (lam x) (lam y) ≤ dist x y

theorem isNonexpansiveMap_iff :
    IsNonexpansiveMap lam ↔ ∀ x y, dist (lam x) (lam y) ≤ dist x y := by exact Iff.rfl

/-- Every nonexpansive map satisfies `LipschitzWith 1`. -/
theorem IsNonexpansiveMap.lipschitzWith (h : IsNonexpansiveMap lam) : LipschitzWith 1 lam :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simpa using h x y

/-- Every nonexpansive map is continuous. -/
theorem IsNonexpansiveMap.continuous (h : IsNonexpansiveMap lam) : Continuous lam :=
  h.lipschitzWith.continuous

end Nonexpansive

/-- An element `x` is invertible (`x ∈ X^inv`) if there exists `x'` with `x + x' = 0`. -/
def IsInvertibleElem {X : Type*} [AddCommMonoid X] (x : X) : Prop := ∃ x' : X, x + x' = 0

theorem isInvertibleElem_iff {X : Type*} [AddCommMonoid X] {x : X} :
    IsInvertibleElem x ↔ ∃ x' : X, x + x' = 0 := by exact Iff.rfl

/-- Additive inverse `x'` of `x` when `IsInvertibleElem x`, and `0` otherwise. -/
noncomputable def invElem {X : Type*} [AddCommMonoid X] (x : X) : X :=
  @dite X (IsInvertibleElem x) (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ 0)

section InvertibleElem

variable {X : Type*} [AddCommMonoid X] {x y : X}

theorem add_invElem (hx : IsInvertibleElem x) : x + invElem x = 0 := by
  simp only [invElem, dite_eq_left_of_eq_true (eq_true hx)]; exact hx.choose_spec

theorem invElem_add (hx : IsInvertibleElem x) : invElem x + x = 0 :=
  add_comm (invElem x) x ▸ add_invElem hx

theorem eq_invElem_of_add_eq_zero {x' : X} (h : x + x' = 0) : x' = invElem x := by
  rw [← add_zero x', ← add_invElem ⟨x', h⟩, ← add_assoc, add_comm x' x, h, zero_add]

@[simp] theorem isInvertibleElem_zero : IsInvertibleElem (0 : X) := ⟨0, add_zero 0⟩

@[simp, grind =] theorem invElem_zero : invElem (0 : X) = 0 :=
  (eq_invElem_of_add_eq_zero (add_zero 0)).symm

protected theorem IsInvertibleElem.invElem (hx : IsInvertibleElem x) :
    IsInvertibleElem (invElem x) := ⟨x, invElem_add hx⟩

theorem invElem_invElem (hx : IsInvertibleElem x) : invElem (invElem x) = x :=
  (eq_invElem_of_add_eq_zero (invElem_add hx)).symm

theorem IsInvertibleElem.add (hx : IsInvertibleElem x) (hy : IsInvertibleElem y) :
    IsInvertibleElem (x + y) :=
  ⟨invElem x + invElem y, by rw [add_add_add_comm, add_invElem hx, add_invElem hy, add_zero]⟩

theorem invElem_add_distrib (hx : IsInvertibleElem x) (hy : IsInvertibleElem y) :
    invElem (x + y) = invElem x + invElem y := (eq_invElem_of_add_eq_zero <| by
  rw [add_add_add_comm, add_invElem hx, add_invElem hy, add_zero]).symm

variable [DistribMulAction ℝ X]

theorem IsInvertibleElem.smul (hx : IsInvertibleElem x) (α : ℝ) : IsInvertibleElem (α • x) :=
  ⟨α • invElem x, by rw [← smul_add, add_invElem hx, smul_zero]⟩

theorem invElem_smul (hx : IsInvertibleElem x) (α : ℝ) : invElem (α • x) = α • invElem x :=
  (eq_invElem_of_add_eq_zero <| by rw [← smul_add, add_invElem hx, smul_zero]).symm

/-- If `x ∈ X^inv ∩ X^c`, then `invElem x ∈ X^inv ∩ X^c`. -/
theorem IsInvertibleElem.isConvexElem_invElem (hx : IsInvertibleElem x) (hxc : IsConvexElem x) :
    IsInvertibleElem (invElem x) ∧ IsConvexElem (invElem x) :=
  ⟨hx.invElem, fun α β hα hβ ↦ (eq_invElem_of_add_eq_zero (by
    rw [← smul_add, add_invElem hx, smul_zero])).trans (eq_invElem_of_add_eq_zero (by
    rw [hxc hα hβ, add_add_add_comm, ← smul_add, ← smul_add, add_invElem hx, smul_zero,
      smul_zero, add_zero])).symm⟩

end InvertibleElem

section LSpaceInvertible

variable {X : Type*} [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]

private lemma dist_add_right_of_isInvertibleElem {z : X} (hz : IsInvertibleElem z) (x y : X) :
    dist (x + z) (y + z) = dist x y := le_antisymm (IsLSpace.dist_add_right_le x y z) <| by
  simpa [add_assoc, add_invElem hz] using IsLSpace.dist_add_right_le (x + z) (y + z) (invElem z)

/-- In any $L$-space, an invertible element and its inverse have the same distance to `0`. -/
theorem dist_invElem_zero {x : X} (hx : IsInvertibleElem x) : dist (invElem x) 0 = dist x 0 := by
  rw [← dist_add_right_of_isInvertibleElem hx, invElem_add hx, zero_add, dist_comm]

/-- For `x ∈ X^inv ∩ X^c` in an $L$-space, `dist x (invElem x) = 2 * dist x 0`. -/
theorem dist_self_invElem_eq_two_mul {x : X} (hx : IsInvertibleElem x) (hxc : IsConvexElem x) :
    dist x (invElem x) = 2 * dist x 0 := by
  rw [← dist_add_right_of_isInvertibleElem hx, invElem_add hx, ← two_smul_of_isConvexElem hxc,
    dist_smul_zero_of_isLSpace]; norm_num

end LSpaceInvertible

/-- Nonexpansive, idempotent, real-linear projection `P : X → X` onto `X^c`. -/
structure ConvexifyingOperator (X : Type*) [MetricSpace X] [AddCommMonoid X]
    [DistribMulAction ℝ X] where
  /-- Underlying map `X → X`. -/ toFun : X → X
  /-- Nonexpansiveness. -/ nonexpansive' : IsNonexpansiveMap toFun
  /-- Convexity of values. -/ isConvexElem_map' : ∀ x : X, IsConvexElem (toFun x)
  /-- Surjectivity onto `X^c`. -/ surj_convex' : ∀ x : X, IsConvexElem x → ∃ y : X, toFun y = x
  /-- Idempotence `P (P x) = P x`. -/ idem' : ∀ x : X, toFun (toFun x) = toFun x
  /-- Real linearity `P (α • x + β • y) = α • P x + β • P y`. -/
  map_linear' : ∀ (α β : ℝ) (x y : X), toFun (α • x + β • y) = α • toFun x + β • toFun y

namespace ConvexifyingOperator

section General

variable {X : Type*} [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X]
  (P : ConvexifyingOperator X)

/-- Function-like coercion for `ConvexifyingOperator X`. -/
instance instFunLike : FunLike (ConvexifyingOperator X) X X :=
  ⟨toFun, fun P Q h ↦ by cases P; cases Q; congr⟩

@[ext] theorem ext {P Q : ConvexifyingOperator X} (h : ∀ x : X, P x = Q x) : P = Q :=
  DFunLike.ext P Q h

@[simp, grind =] theorem coe_mk (f : X → X) (h1 h2 h3 h4 h5) : ⇑(mk f h1 h2 h3 h4 h5) = f := by rfl

theorem nonexpansive : IsNonexpansiveMap P := P.nonexpansive'

theorem dist_apply_le (x y : X) : dist (P x) (P y) ≤ dist x y := P.nonexpansive' x y

theorem continuous : Continuous P := P.nonexpansive.continuous

@[simp, grind =] theorem idem (x : X) : P (P x) = P x := P.idem' x

@[simp] theorem isConvexElem_apply (x : X) : IsConvexElem (P x) := P.isConvexElem_map' x

theorem map_linear (α β : ℝ) (x y : X) : P (α • x + β • y) = α • P x + β • P y :=
  P.map_linear' α β x y

@[simp, grind =] theorem map_add (x y : X) : P (x + y) = P x + P y := by
  simpa using P.map_linear 1 1 x y

/-- A convexifying operator acts as the identity on every convex element `x ∈ X^c`. -/
theorem apply_eq_self_of_isConvexElem {x : X} (hx : IsConvexElem x) : P x = x := by
  rcases P.surj_convex' x hx with ⟨y, rfl⟩; exact P.idem y

theorem isConvexElem_iff_apply_eq_self {x : X} : IsConvexElem x ↔ P x = x :=
  ⟨P.apply_eq_self_of_isConvexElem, fun h ↦ h ▸ P.isConvexElem_apply x⟩

end General

section Semilinear

variable {X : Type*} [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X]
  [IsSemilinearSpace X] (P : ConvexifyingOperator X)

@[simp, grind =] theorem map_zero : P 0 = 0 := by simpa using P.map_linear 0 0 0 0

@[simp, grind =] theorem map_smul (α : ℝ) (x : X) : P (α • x) = α • P x := by
  simpa using P.map_linear α 0 x 0

@[simp, grind =] theorem map_finset_sum {ι : Type*} (s : Finset ι) (f : ι → X) :
    P (∑ i ∈ s, f i) = ∑ i ∈ s, P (f i) := by
  classical
  exact Finset.induction_on s (by simp) fun a s ha ih ↦ by simp [Finset.sum_insert ha, ih]

theorem isInvertibleElem_apply {x : X} (hx : IsInvertibleElem x) : IsInvertibleElem (P x) :=
  ⟨P (invElem x), by rw [← P.map_add, add_invElem hx, P.map_zero]⟩

/-- Convexifying operators commute with additive inversion: `P (invElem x) = invElem (P x)`. -/
theorem map_invElem {x : X} (hx : IsInvertibleElem x) : P (invElem x) = invElem (P x) :=
  eq_invElem_of_add_eq_zero (by rw [← P.map_add, add_invElem hx, P.map_zero])

end Semilinear

/-- Identity convexifying operator on any metric real module. -/
def id (X : Type*) [MetricSpace X] [AddCommMonoid X] [Module ℝ X] : ConvexifyingOperator X :=
  ⟨fun x ↦ x, fun (_ _ : X) ↦ le_rfl, isConvexElem_of_module, fun x _ ↦ ⟨x, rfl⟩,
    fun _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

@[simp, grind =] theorem id_apply {X : Type*} [MetricSpace X] [AddCommMonoid X] [Module ℝ X]
    (x : X) : ConvexifyingOperator.id X x = x := by rfl

end ConvexifyingOperator

/-- Positive part `ξ_+ = max ξ 0` of `ξ : ℝ`. -/
def posPart (ξ : ℝ) : ℝ := max ξ 0

/-- Negative part `ξ_- = max (-ξ) 0` of `ξ : ℝ`. -/
def negPart (ξ : ℝ) : ℝ := max (-ξ) 0

theorem posPart_def (ξ : ℝ) : posPart ξ = max ξ 0 := by rfl

theorem negPart_def (ξ : ℝ) : negPart ξ = max (-ξ) 0 := by rfl

@[simp] theorem posPart_nonneg (ξ : ℝ) : 0 ≤ posPart ξ := le_max_right ξ 0

@[simp] theorem negPart_nonneg (ξ : ℝ) : 0 ≤ negPart ξ := le_max_right (-ξ) 0

@[simp, grind =] theorem posPart_sub_negPart (ξ : ℝ) : posPart ξ - negPart ξ = ξ := by
  rcases le_total 0 ξ with h | h
  · simp [posPart, negPart, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · simp [posPart, negPart, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

@[simp, grind =] theorem posPart_add_negPart (ξ : ℝ) : posPart ξ + negPart ξ = |ξ| := by
  rcases le_total 0 ξ with h | h
  · simp [posPart, negPart, max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
  · simp [posPart, negPart, max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]

theorem posPart_of_nonneg {ξ : ℝ} (h : 0 ≤ ξ) : posPart ξ = ξ := max_eq_left h

theorem negPart_of_nonneg {ξ : ℝ} (h : 0 ≤ ξ) : negPart ξ = 0 := max_eq_right (neg_nonpos.mpr h)

theorem posPart_of_nonpos {ξ : ℝ} (h : ξ ≤ 0) : posPart ξ = 0 := max_eq_right h

theorem negPart_of_nonpos {ξ : ℝ} (h : ξ ≤ 0) : negPart ξ = -ξ := max_eq_left (neg_nonneg.mpr h)

theorem posPart_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (ξ : ℝ) : posPart (c * ξ) = c * posPart ξ := by
  simp only [posPart, mul_max_of_nonneg _ _ hc, mul_zero]

theorem negPart_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (ξ : ℝ) : negPart (c * ξ) = c * negPart ξ := by
  simp only [negPart, ← mul_neg, mul_max_of_nonneg _ _ hc, mul_zero]

@[simp, grind =] theorem posPart_neg (ξ : ℝ) : posPart (-ξ) = negPart ξ := by rfl

@[simp, grind =] theorem negPart_neg (ξ : ℝ) : negPart (-ξ) = posPart ξ := by
  simp [negPart, posPart]

theorem lipschitzWith_posPart : LipschitzWith 1 posPart :=
  (LipschitzWith.id.max (.const 0)).weaken (by norm_num)

theorem lipschitzWith_negPart : LipschitzWith 1 negPart :=
  (lipschitzWith_posPart.comp LipschitzWith.id.neg).weaken (by norm_num)

section SignedLiftBase

variable {T X : Type*} [AddCommMonoid X] [SMul ℝ X] (f : T → ℝ) (x : X)

/-- Signed lift `f_x(t) = f_+(t) • x + f_-(t) • invElem x` of `f : T → ℝ` along `x : X`. -/
noncomputable def signedLift (t : T) : X := posPart (f t) • x + negPart (f t) • invElem x

theorem signedLift_def :
    signedLift f x = fun t ↦ posPart (f t) • x + negPart (f t) • invElem x := by rfl

@[simp, grind =] theorem signedLift_apply (t : T) :
    signedLift f x t = posPart (f t) • x + negPart (f t) • invElem x := by rfl

end SignedLiftBase

section SignedLiftSemilinear

variable {T X : Type*} [AddCommMonoid X] [DistribMulAction ℝ X] [IsSemilinearSpace X]

theorem signedLift_of_nonneg {f : T → ℝ} {x : X} {t : T} (h : 0 ≤ f t) :
    signedLift f x t = f t • x := by simp [posPart_of_nonneg h, negPart_of_nonneg h]

theorem signedLift_of_nonpos {f : T → ℝ} {x : X} {t : T} (h : f t ≤ 0) :
    signedLift f x t = (-f t) • invElem x := by simp [posPart_of_nonpos h, negPart_of_nonpos h]

/-- Cancellation law reducing `a • x + b • invElem x` for `a, b ≥ 0` and `x ∈ X^inv ∩ X^c`. -/
theorem smul_add_smul_invElem_eq_posPart_negPart {x : X} (hx : IsInvertibleElem x)
    (hxc : IsConvexElem x) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a • x + b • invElem x = posPart (a - b) • x + negPart (a - b) • invElem x := by
  rcases le_total b a with h | h
  · have hsub : 0 ≤ a - b := sub_nonneg.mpr h
    rw [show a • x + b • invElem x = (a - b) • x + (b • x + b • invElem x) by
      rw [← add_assoc, ← hxc hsub hb, sub_add_cancel], ← smul_add, add_invElem hx, smul_zero,
      add_zero, posPart_of_nonneg hsub, negPart_of_nonneg hsub, zero_smul_semilinear, add_zero]
  · have hsub : a - b ≤ 0 := sub_nonpos.mpr h
    have hx'c : IsConvexElem (invElem x) := (IsInvertibleElem.isConvexElem_invElem hx hxc).2
    rw [show a • x + b • invElem x = (a • x + a • invElem x) + (b - a) • invElem x by
      rw [add_assoc, ← hx'c ha (sub_nonneg.mpr h), add_sub_cancel], ← smul_add, add_invElem hx,
      smul_zero, zero_add, posPart_of_nonpos hsub, negPart_of_nonpos hsub]; simp

end SignedLiftSemilinear

section SignedLiftMetric

variable {T X : Type*} [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]

private lemma dist_smul_invElem_le {x : X} (hx : IsInvertibleElem x) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ 0) : dist (a • x) ((-b) • invElem x) ≤ (a - b) * dist x 0 := by
  refine (dist_triangle _ 0 _).trans ?_
  rw [dist_comm 0, dist_smul_zero_of_isLSpace, dist_smul_zero_of_isLSpace, abs_of_nonneg ha,
    abs_of_nonneg (neg_nonneg.mpr hb), dist_invElem_zero hx]; linarith

private lemma dist_signedLift_le {x : X} (hx : IsInvertibleElem x) (hxc : IsConvexElem x)
    (f : T → ℝ) (s t : T) :
    dist (signedLift f x s) (signedLift f x t) ≤ dist (f s) (f t) * dist x 0 := by
  rcases le_total 0 (f s) with hs | hs <;> rcases le_total 0 (f t) with ht | ht
  · rw [signedLift_of_nonneg hs, signedLift_of_nonneg ht, Real.dist_eq]
    exact dist_smul_of_isConvexElem_le hxc hs ht
  · rw [signedLift_of_nonneg hs, signedLift_of_nonpos ht, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (ht.trans hs))]; exact dist_smul_invElem_le hx hs ht
  · rw [signedLift_of_nonpos hs, signedLift_of_nonneg ht, dist_comm, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (hs.trans ht))]; exact dist_smul_invElem_le hx ht hs
  · rw [signedLift_of_nonpos hs, signedLift_of_nonpos ht, Real.dist_eq]
    exact (dist_smul_of_isConvexElem_le (hx.isConvexElem_invElem hxc).2 (neg_nonneg.mpr hs)
      (neg_nonneg.mpr ht)).trans_eq (by rw [dist_invElem_zero hx, neg_sub_neg, abs_sub_comm])

end SignedLiftMetric

/-- Modulus of continuity `ω` on `[0, ∞)`: vanishing at `0`, monotone, continuous, subadditive. -/
structure ModulusOfContinuity where
  /-- Underlying function `ℝ → ℝ`. -/ toFun : ℝ → ℝ
  /-- Vanishing at zero: `ω 0 = 0`. -/ map_zero' : toFun 0 = 0
  /-- Monotonicity on `[0, ∞)`. -/ monotoneOn' : MonotoneOn toFun (Set.Ici 0)
  /-- Continuity on `[0, ∞)`. -/ continuousOn' : ContinuousOn toFun (Set.Ici 0)
  /-- Subadditivity `ω (u + v) ≤ ω u + ω v` for `u, v ≥ 0`. -/
  subadditive' : ∀ ⦃u v : ℝ⦄, 0 ≤ u → 0 ≤ v → toFun (u + v) ≤ toFun u + toFun v

namespace ModulusOfContinuity

variable (ω : ModulusOfContinuity)

/-- Function-like coercion for `ModulusOfContinuity`. -/
instance instFunLike : FunLike ModulusOfContinuity ℝ ℝ :=
  ⟨toFun, fun a b h ↦ by cases a; cases b; congr⟩

@[ext] theorem ext {a b : ModulusOfContinuity} (h : ∀ u, a u = b u) : a = b := DFunLike.ext a b h

@[simp, grind =] theorem coe_mk (f : ℝ → ℝ) (h0 hm hc hs) : ⇑(mk f h0 hm hc hs) = f := by rfl

@[simp, grind =] theorem map_zero : ω 0 = 0 := ω.map_zero'

theorem mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : ω u ≤ ω v := ω.monotoneOn' hu (hu.trans huv) huv

theorem apply_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ ω u := ω.map_zero ▸ ω.mono le_rfl hu

theorem subadditive {u v} (hu : 0 ≤ u) (hv : 0 ≤ v) : ω (u + v) ≤ ω u + ω v := ω.subadditive' hu hv

theorem continuousOn : ContinuousOn ω (Set.Ici 0) := ω.continuousOn'

theorem sub_le_apply_sub {u v : ℝ} (hv : 0 ≤ v) (h : v ≤ u) : |ω u - ω v| ≤ ω |u - v| := by
  rw [abs_of_nonneg (sub_nonneg.mpr (ω.mono hv h)), abs_of_nonneg (sub_nonneg.mpr h)]
  exact sub_le_iff_le_add.mpr (by simpa [sub_add_cancel] using ω.subadditive (sub_nonneg.mpr h) hv)

theorem abs_apply_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : |ω u - ω v| ≤ ω |u - v| := by
  rcases le_total v u with h | h; · exact ω.sub_le_apply_sub hv h
  · rw [abs_sub_comm, abs_sub_comm u v]; exact ω.sub_le_apply_sub hu h

/-- Identically zero modulus of continuity. -/
def zero : ModulusOfContinuity :=
  ⟨fun _ ↦ 0, rfl, fun _ _ _ _ _ ↦ le_rfl, continuousOn_const, fun _ _ _ _ ↦ by simp⟩

@[simp, grind =] theorem zero_apply (u : ℝ) : zero u = 0 := by rfl

/-- Linear identity modulus of continuity `ω(u) = u`. -/
def id : ModulusOfContinuity :=
  ⟨fun u ↦ u, rfl, fun _ _ _ _ huv ↦ huv, continuousOn_id, fun _ _ _ _ ↦ le_rfl⟩

@[simp, grind =] theorem id_apply (u : ℝ) : ModulusOfContinuity.id u = u := by rfl

/-- Nonnegative scalar multiple `c * ω` of a modulus of continuity. -/
def constMul {c : ℝ} (hc : 0 ≤ c) : ModulusOfContinuity :=
  ⟨fun u ↦ c * ω u, by simp, fun _ hu _ hv huv ↦ mul_le_mul_of_nonneg_left
    (ω.monotoneOn' hu hv huv) hc, continuousOn_const.mul ω.continuousOn,
    fun _ _ hu hv ↦ by simpa [mul_add] using mul_le_mul_of_nonneg_left (ω.subadditive hu hv) hc⟩

@[simp, grind =] theorem constMul_apply {c : ℝ} (hc : 0 ≤ c) (u : ℝ) :
    ω.constMul hc u = c * ω u := by rfl

/-- Truncation `min (ω u) c` of a modulus of continuity by `c ≥ 0`. -/
def minConst {c : ℝ} (hc : 0 ≤ c) : ModulusOfContinuity :=
  ⟨fun u ↦ min (ω u) c, by simp [hc], fun _ hu _ hv huv ↦ min_le_min_right c
    (ω.monotoneOn' hu hv huv), continuous_min.comp_continuousOn
    (ω.continuousOn.prodMk continuousOn_const), fun u v hu hv ↦ by
      rcases min_cases (ω u) c with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases min_cases (ω v) c with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        linarith [min_le_left (ω (u + v)) c, min_le_right (ω (u + v)) c,
          ω.subadditive hu hv, ω.apply_nonneg hu, ω.apply_nonneg hv]⟩

@[simp, grind =] theorem minConst_apply {c : ℝ} (hc : 0 ≤ c) (u : ℝ) :
    ω.minConst hc u = min (ω u) c := by rfl

end ModulusOfContinuity

/-- Hölder-continuity class `H^ω(T, X) = {f : T → X | ∀ t s, dist (f s) (f t) ≤ ω (dist t s)}`. -/
def hoelderClass (ω : ModulusOfContinuity) (T X : Type*) [PseudoMetricSpace T]
    [PseudoMetricSpace X] : Set (T → X) := {f | ∀ t s : T, dist (f s) (f t) ≤ ω (dist t s)}

section HoelderClass

variable {ω : ModulusOfContinuity} {T X : Type*} [PseudoMetricSpace T]

section PseudoMetric

variable [PseudoMetricSpace X]

@[simp, grind =] theorem mem_hoelderClass_iff {f : T → X} :
    f ∈ hoelderClass ω T X ↔ ∀ t s : T, dist (f s) (f t) ≤ ω (dist t s) := by exact Iff.rfl

/-- Constant maps belong to `H^ω(T, X)`. -/
theorem const_mem_hoelderClass (x : X) : (fun _ : T ↦ x) ∈ hoelderClass ω T X :=
  fun _ _ ↦ by simpa using ω.apply_nonneg dist_nonneg

/-- Every function in `H^ω(T, X)` is continuous. -/
theorem continuous_of_mem_hoelderClass {f : T → X} (hf : f ∈ hoelderClass ω T X) :
    Continuous f := by
  rw [Metric.continuous_iff]; intro b ε hε
  rcases Metric.continuousWithinAt_iff.mp (ω.continuousOn 0 (le_rfl : (0 : ℝ) ≤ 0)) ε hε with
    ⟨δ, hδ, hωδ⟩
  refine ⟨δ, hδ, fun a hab ↦ (hf b a).trans_lt ((le_abs_self _).trans_lt ?_)⟩
  simpa [Real.dist_eq, ω.map_zero] using hωδ dist_nonneg
    (by simpa [Real.dist_eq, abs_of_nonneg (dist_nonneg (x := b) (y := a)), dist_comm] using hab)

end PseudoMetric

/-- Distance-profile `s ↦ ω (dist t₀ s)` belongs to `H^ω(T, ℝ)`. -/
theorem dist_point_mem_hoelderClass (t₀ : T) : (fun s : T ↦ ω (dist t₀ s)) ∈ hoelderClass ω T ℝ :=
  fun t s ↦ by
    rw [Real.dist_eq]; exact (ω.abs_apply_sub_le dist_nonneg dist_nonneg).trans
      (ω.mono (abs_nonneg _) <| by simpa [dist_comm] using abs_dist_sub_le s t t₀)

/-- Translating a scalar `H^ω(T, ℝ)` function by a constant preserves `H^ω(T, ℝ)`. -/
theorem sub_const_mem_hoelderClass {f : T → ℝ} (hf : f ∈ hoelderClass ω T ℝ) (c : ℝ) :
    (fun t : T ↦ f t - c) ∈ hoelderClass ω T ℝ := fun t s ↦ by simpa using hf t s

lemma bddBelow_range_omega_dist {n : ℕ} (ω : ModulusOfContinuity) (x : Fin n → T) (t : T) :
    BddBelow (Set.range fun i : Fin n ↦ ω (dist (x i) t)) :=
  ⟨0, by rintro _ ⟨i, rfl⟩; exact ω.apply_nonneg dist_nonneg⟩

/-- Pointwise minimum `t ↦ ⨅ i : Fin n, ω (dist (x i) t)` over `n ≥ 1` nodes is in `H^ω(T, ℝ)`. -/
theorem infi_omega_dist_mem_hoelderClass {n : ℕ} [NeZero n] (x : Fin n → T) :
    (fun t : T ↦ ⨅ i : Fin n, ω (dist (x i) t)) ∈ hoelderClass ω T ℝ := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  have key (u v : T) : (⨅ i, ω (dist (x i) u)) - (⨅ i, ω (dist (x i) v)) ≤ ω (dist v u) := by
    rw [sub_le_iff_le_add', ← sub_le_iff_le_add]; exact le_ciInf fun i ↦ sub_le_iff_le_add.mpr <|
      (ciInf_le (bddBelow_range_omega_dist ω x u) i).trans <|
        (ω.mono dist_nonneg (dist_triangle _ _ _)).trans (ω.subadditive dist_nonneg dist_nonneg)
  exact fun t s ↦ by rw [Real.dist_eq, abs_sub_le_iff]; exact ⟨key s t, dist_comm t s ▸ key t s⟩

theorem infi_omega_dist_apply_self {n : ℕ} [NeZero n] (ω : ModulusOfContinuity) (x : Fin n → T)
    (j : Fin n) : (⨅ i : Fin n, ω (dist (x i) (x j))) = 0 := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  exact le_antisymm (by simpa using ciInf_le (bddBelow_range_omega_dist ω x (x j)) j)
    (le_ciInf fun _ ↦ ω.apply_nonneg dist_nonneg)

variable [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]

/-- If `f ∈ H^ω(T, ℝ)` and `x ∈ X^inv ∩ X^c` has `dist x 0 ≤ 1`, `signedLift f x ∈ H^ω(T, X)`. -/
theorem signedLift_mem_hoelderClass {f : T → ℝ} (hf : f ∈ hoelderClass ω T ℝ) {x : X}
    (hx : IsInvertibleElem x) (hxc : IsConvexElem x) (hdist : dist x 0 ≤ 1) :
    signedLift f x ∈ hoelderClass ω T X := fun t s ↦ (dist_signedLift_le hx hxc f s t).trans
  ((mul_le_of_le_one_right dist_nonneg hdist).trans (hf t s))

/-- Nonnegative `f ∈ H^ω(T, ℝ)` and `x ∈ X^c` with `dist x 0 ≤ 1` give `(f · • x) ∈ H^ω(T, X)`. -/
theorem nonneg_smul_mem_hoelderClass {f : T → ℝ} (hf : f ∈ hoelderClass ω T ℝ)
    (hnonneg : ∀ t : T, 0 ≤ f t) {x : X} (hxc : IsConvexElem x) (hdist : dist x 0 ≤ 1) :
    (fun t : T ↦ f t • x) ∈ hoelderClass ω T X := fun t s ↦
  (dist_smul_of_isConvexElem_le hxc (hnonneg s) (hnonneg t)).trans
    ((mul_le_of_le_one_right (abs_nonneg _) hdist).trans (hf t s))

end HoelderClass

end Papers.arxiv_2508_18747
