module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "An Equivalence Result on the
Order of Differentiability in Frobenius' Theorem", arXiv:2512.24218 (v3),
https://arxiv.org/abs/2512.24218 (DOI: 10.23952/cot.2027.11). Original paper copyright (c)
2025-2026 Yuhki Hosoya, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.Calculus.Gradient

/-!
# Euclidean Coordinates, Order Relations, and Lipschitz Maps

Foundational Euclidean coordinate splitting, coordinate-swap isometries, order/monotonicity
predicates, and Rademacher's theorem on open sets for the formalization of Yuhki Hosoya's
"An Equivalence Result on the Order of Differentiability in Frobenius' Theorem"
(`arXiv:2512.24218v3`).

## Main declarations

- **Euclidean coordinates, coordinate-swap isometries, and last-coordinate splitting**:
  `TotalDiffEq.eVec`, `TotalDiffEq.swapCoordLIE`, `TotalDiffEq.lastIdx`, `TotalDiffEq.castInit`,
  `TotalDiffEq.projInit`, `TotalDiffEq.projInitCLM`, `TotalDiffEq.coordLast`,
  `TotalDiffEq.joinLast`, `TotalDiffEq.splitLastLIE`, `TotalDiffEq.openBox`,
  `TotalDiffEq.closedBox`.
- **Order, orthant, monotonicity, and monotone-transformation APIs**:
  `TotalDiffEq.nonnegOrthant`, `TotalDiffEq.posOrthant`, `TotalDiffEq.VecLE`,
  `TotalDiffEq.VecLeNe`, `TotalDiffEq.VecStrictLt`, `TotalDiffEq.IsIncreasingVecOn`,
  `TotalDiffEq.IsDecreasingVecOn`, `TotalDiffEq.IsStrictlyIncreasingVecOn`,
  `TotalDiffEq.IsStrictlyDecreasingVecOn`, `TotalDiffEq.IsRealInterval`,
  `TotalDiffEq.IsMonotoneIntervalOn`, `TotalDiffEq.IsIncreasingTransformOn`,
  `TotalDiffEq.IsDecreasingTransformOn`, `TotalDiffEq.IsMonotoneTransformOn`.
- **Lipschitz functions and Rademacher's theorem on open sets**:
  `TotalDiffEq.locallyLipschitzOn_iff_forall_isCompact`,
  `TotalDiffEq.LocallyLipschitzOn.ae_differentiableAt_of_isOpen`.

## Source correspondence

Read against `LI4.tex` (`arXiv:2512.24218v3`):
- Section 2.1 (lines 97-102, 137 fn 4, 197 fn 5): Euclidean coordinates, orthants, vector orders,
  real intervals, monotone intervals, and monotone transforms.
- Section 2.2 (lines 104-110): local Lipschitz characterization on compact subsets and
  Rademacher's theorem on open sets.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal Gradient NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2512_24218

namespace TotalDiffEq

/-! ### 1. Euclidean Coordinates, Coordinate Swaps, and Last-Coordinate Splitting -/

section EuclideanCoordinates

/-- The `i`-th standard unit basis vector in `EuclideanSpace ℝ (Fin n)`. -/
def eVec {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i (1 : ℝ)

/-- Unfolding formula for `TotalDiffEq.eVec`. -/
theorem eVec_def {n : ℕ} (i : Fin n) :
    eVec i = EuclideanSpace.single i (1 : ℝ) :=
  rfl

@[simp, grind =]
theorem eVec_apply {n : ℕ} (i j : Fin n) :
    eVec i j = if j = i then 1 else 0 := by
  rw [eVec_def, EuclideanSpace.single, PiLp.single_apply]

@[simp]
theorem norm_eVec {n : ℕ} (i : Fin n) : ‖eVec i‖ = 1 := by
  rw [eVec_def, EuclideanSpace.single, PiLp.norm_single, norm_one]

@[simp]
theorem eVec_ne_zero {n : ℕ} (i : Fin n) : eVec i ≠ 0 := by
  intro h
  have h1 := norm_eVec i
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

@[simp]
theorem inner_eVec_right {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪x, eVec i⟫ = x i := by
  rw [eVec_def, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]

@[simp]
theorem inner_eVec_left {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪eVec i, x⟫ = x i := by
  rw [real_inner_comm, inner_eVec_right]

theorem inner_gradient_eVec_right {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪gradient u x, eVec i⟫ = fderiv ℝ u x (eVec i) := by
  rw [inner_gradient_left]

@[simp]
theorem gradient_apply_eq_fderiv_eVec {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gradient u x i = fderiv ℝ u x (eVec i) := by
  rw [← inner_eVec_right (gradient u x) i, inner_gradient_left]

/-- Linear isometry equivalence on `EuclideanSpace ℝ (Fin n)` swapping coordinates `i` and `j`. -/
def swapCoordLIE {n : ℕ} (i j : Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)

/-- Unfolding formula for `TotalDiffEq.swapCoordLIE`. -/
theorem swapCoordLIE_def {n : ℕ} (i j : Fin n) :
    swapCoordLIE i j = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j) :=
  rfl

@[simp, grind =]
theorem swapCoordLIE_apply {n : ℕ} (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    swapCoordLIE i j x k = x (Equiv.swap i j k) := by
  rw [swapCoordLIE_def]
  simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

@[simp]
theorem swapCoordLIE_symm {n : ℕ} (i j : Fin n) :
    (swapCoordLIE i j).symm = swapCoordLIE i j := by
  rw [swapCoordLIE_def, LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.symm_swap]

@[simp]
theorem swapCoordLIE_self_apply {n : ℕ} (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    swapCoordLIE i j (swapCoordLIE i j x) = x := by
  conv_lhs => rhs; rw [← swapCoordLIE_symm i j]
  exact (swapCoordLIE i j).apply_symm_apply x

@[simp]
theorem swapCoordLIE_comp_self {n : ℕ} (i j : Fin n) :
    (swapCoordLIE i j : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ∘
      swapCoordLIE i j = id := by
  ext x k
  simp

@[simp]
theorem swapCoordLIE_eVec {n : ℕ} (i j k : Fin n) :
    swapCoordLIE i j (eVec k) = eVec (Equiv.swap i j k) := by
  rw [swapCoordLIE_def, eVec_def, eVec_def]
  exact EuclideanSpace.piLpCongrLeft_single (Equiv.swap i j) k (1 : ℝ)

@[simp]
theorem isOpen_preimage_swapCoordLIE_iff {n : ℕ} (i j : Fin n)
    (s : Set (EuclideanSpace ℝ (Fin n))) :
    IsOpen (swapCoordLIE i j ⁻¹' s) ↔ IsOpen s :=
  (swapCoordLIE i j).toHomeomorph.isOpen_preimage

theorem locallyLipschitzOn_comp_swapCoordLIE_iff {n : ℕ} {F : Type*} [PseudoMetricSpace F]
    (i j : Fin n) {s : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → F} :
    LocallyLipschitzOn (swapCoordLIE i j ⁻¹' s) (f ∘ swapCoordLIE i j) ↔
      LocallyLipschitzOn s f := by
  let e := swapCoordLIE i j
  have he_lip : ∀ {s' : Set (EuclideanSpace ℝ (Fin n))} {f' : EuclideanSpace ℝ (Fin n) → F},
      LocallyLipschitzOn s' f' →
        LocallyLipschitzOn (e ⁻¹' s') (f' ∘ e) := by
    intro s' f' h y hy
    obtain ⟨K, t, ht, hft⟩ := h hy
    refine ⟨K, e ⁻¹' t, ?_, ?_⟩
    · have hcont : ContinuousWithinAt e (e ⁻¹' s') y := e.continuous.continuousWithinAt
      exact hcont.tendsto_nhdsWithin (mapsTo_preimage _ _) ht
    · rw [lipschitzOnWith_iff_dist_le_mul] at hft ⊢
      intro a ha b hb
      simpa [e, dist_eq_norm, ← map_sub] using hft (e a) ha (e b) hb
  constructor
  · intro h
    have hcomp := he_lip h
    have hpre : e ⁻¹' (e ⁻¹' s) = s := by ext z; simp [e]
    have hfn : (f ∘ e) ∘ e = f := by ext z; simp [e]
    rwa [hpre, hfn] at hcomp
  · exact he_lip

theorem contDiffOn_comp_swapCoordLIE_iff {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {r : WithTop ℕ∞} (i j : Fin n)
    {s : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → F} :
    ContDiffOn ℝ r (f ∘ swapCoordLIE i j) (swapCoordLIE i j ⁻¹' s) ↔ ContDiffOn ℝ r f s :=
  (swapCoordLIE i j).toContinuousLinearEquiv.contDiffOn_comp_iff

theorem differentiableAt_comp_swapCoordLIE_iff {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (i j : Fin n) {f : EuclideanSpace ℝ (Fin n) → F}
    {x : EuclideanSpace ℝ (Fin n)} :
    DifferentiableAt ℝ (f ∘ swapCoordLIE i j) x ↔ DifferentiableAt ℝ f (swapCoordLIE i j x) :=
  (swapCoordLIE i j).toContinuousLinearEquiv.comp_right_differentiableAt_iff

theorem gradient_comp_swapCoordLIE {n : ℕ} (i j : Fin n)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (u ∘ swapCoordLIE i j) x = swapCoordLIE i j (gradient u (swapCoordLIE i j x)) := by
  simpa only [swapCoordLIE_symm] using
    TauCeti.gradient_comp_linearIsometryEquiv_right (swapCoordLIE i j) u x

end EuclideanCoordinates

section LastCoordinateSplitting

/-- The last index `n - 1` of `Fin n` when `[NeZero n]`. -/
def lastIdx (n : ℕ) [NeZero n] : Fin n :=
  ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩

/-- Unfolding formula for `TotalDiffEq.lastIdx`. -/
theorem lastIdx_def (n : ℕ) [NeZero n] :
    lastIdx n = ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ :=
  rfl

@[simp]
theorem val_lastIdx (n : ℕ) [NeZero n] : (lastIdx n).1 = n - 1 :=
  rfl

/-- Inclusion `Fin (n - 1) → Fin n` onto the initial `n - 1` coordinates when `[NeZero n]`. -/
def castInit (n : ℕ) [NeZero n] (i : Fin (n - 1)) : Fin n :=
  ⟨i.1, by have := NeZero.pos n; omega⟩

/-- Unfolding formula for `TotalDiffEq.castInit`. -/
theorem castInit_def (n : ℕ) [NeZero n] (i : Fin (n - 1)) :
    castInit n i = ⟨i.1, by have := NeZero.pos n; omega⟩ :=
  rfl

@[simp]
theorem val_castInit (n : ℕ) [NeZero n] (i : Fin (n - 1)) : (castInit n i).1 = i.1 :=
  rfl

@[simp]
theorem castInit_ne_lastIdx (n : ℕ) [NeZero n] (i : Fin (n - 1)) :
    castInit n i ≠ lastIdx n := by
  intro h
  have := congrArg Fin.val h
  simp only [val_castInit, val_lastIdx] at this
  omega

theorem castInit_injective (n : ℕ) [NeZero n] : Function.Injective (castInit n) := by
  intro i j h
  ext
  simpa using congrArg Fin.val h

theorem eq_lastIdx_or_exists_castInit {n : ℕ} [NeZero n] (k : Fin n) :
    k = lastIdx n ∨ ∃ i : Fin (n - 1), k = castInit n i := by
  by_cases hk : k.1 = n - 1
  · exact Or.inl (Fin.ext hk)
  · have hlt : k.1 < n - 1 := by
      have := k.2
      omega
    exact Or.inr ⟨⟨k.1, hlt⟩, Fin.ext rfl⟩

/-- Projection onto the first `n - 1` Euclidean coordinates. -/
def projInit {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n - 1)) :=
  WithLp.toLp 2 fun i ↦ x (castInit n i)

/-- Unfolding formula for `TotalDiffEq.projInit`. -/
theorem projInit_def {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    projInit x = WithLp.toLp 2 fun i ↦ x (castInit n i) :=
  rfl

@[simp, grind =]
theorem projInit_apply {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) (i : Fin (n - 1)) :
    projInit x i = x (castInit n i) :=
  rfl

/-- Continuous linear map projecting onto the first `n - 1` coordinates. -/
def projInitCLM (n : ℕ) [NeZero n] :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) where
  toFun := projInit
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ PiLp.continuous_apply 2 _ _)

@[simp, grind =]
theorem coe_projInitCLM {n : ℕ} [NeZero n] : ⇑(projInitCLM n) = projInit :=
  rfl

/-- Evaluation of the last Euclidean coordinate. -/
def coordLast {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  x (lastIdx n)

/-- Unfolding formula for `TotalDiffEq.coordLast`. -/
theorem coordLast_def {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    coordLast x = x (lastIdx n) :=
  rfl

/-- Adjoining a last coordinate `z : ℝ` to `y : EuclideanSpace ℝ (Fin (n - 1))`. -/
def joinLast {n : ℕ} [NeZero n] (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k ↦ if h : k.1 < (lastIdx n).1 then y ⟨k.1, h⟩ else z

/-- Unfolding formula for `TotalDiffEq.joinLast`. -/
theorem joinLast_def {n : ℕ} [NeZero n] (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) :
    joinLast y z = WithLp.toLp 2 fun k ↦ if h : k.1 < (lastIdx n).1 then y ⟨k.1, h⟩ else z :=
  rfl

@[simp, grind =]
theorem joinLast_castInit {n : ℕ} [NeZero n] (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ)
    (i : Fin (n - 1)) :
    joinLast y z (castInit n i) = y i := by
  simp [joinLast_def, castInit_def, i.2]

@[simp, grind =]
theorem joinLast_lastIdx {n : ℕ} [NeZero n] (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) :
    joinLast y z (lastIdx n) = z := by
  simp [joinLast_def, lastIdx_def]

@[simp, grind =]
theorem projInit_joinLast {n : ℕ} [NeZero n] (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) :
    projInit (joinLast y z) = y := by
  ext i
  simp

@[simp, grind =]
theorem coordLast_joinLast {n : ℕ} [NeZero n] (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) :
    coordLast (joinLast y z) = z := by
  simp [coordLast_def]

@[simp, grind =]
theorem joinLast_projInit_coordLast {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    joinLast (projInit x) (coordLast x) = x := by
  ext k
  rcases eq_lastIdx_or_exists_castInit k with rfl | ⟨i, rfl⟩
  · simp [coordLast_def]
  · simp

@[simp]
theorem joinLast_add {n : ℕ} [NeZero n] (y₁ y₂ : EuclideanSpace ℝ (Fin (n - 1))) (z₁ z₂ : ℝ) :
    joinLast (y₁ + y₂) (z₁ + z₂) = joinLast y₁ z₁ + joinLast y₂ z₂ := by
  ext k
  rcases eq_lastIdx_or_exists_castInit k with rfl | ⟨i, rfl⟩ <;> simp

@[simp]
theorem joinLast_sub {n : ℕ} [NeZero n] (y₁ y₂ : EuclideanSpace ℝ (Fin (n - 1))) (z₁ z₂ : ℝ) :
    joinLast (y₁ - y₂) (z₁ - z₂) = joinLast y₁ z₁ - joinLast y₂ z₂ := by
  ext k
  rcases eq_lastIdx_or_exists_castInit k with rfl | ⟨i, rfl⟩ <;> simp

@[simp]
theorem joinLast_smul {n : ℕ} [NeZero n] (c : ℝ) (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) :
    joinLast (c • y) (c * z) = c • joinLast y z := by
  ext k
  rcases eq_lastIdx_or_exists_castInit k with rfl | ⟨i, rfl⟩ <;> simp

@[simp]
theorem joinLast_zero {n : ℕ} [NeZero n] :
    joinLast (0 : EuclideanSpace ℝ (Fin (n - 1))) 0 = 0 := by
  ext k
  rcases eq_lastIdx_or_exists_castInit k with rfl | ⟨i, rfl⟩ <;> simp

@[simp]
theorem projInit_add {n : ℕ} [NeZero n] (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    projInit (x₁ + x₂) = projInit x₁ + projInit x₂ :=
  rfl

@[simp]
theorem projInit_sub {n : ℕ} [NeZero n] (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    projInit (x₁ - x₂) = projInit x₁ - projInit x₂ :=
  rfl

@[simp]
theorem projInit_smul {n : ℕ} [NeZero n] (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    projInit (c • x) = c • projInit x :=
  rfl

@[simp]
theorem projInit_zero {n : ℕ} [NeZero n] : projInit (0 : EuclideanSpace ℝ (Fin n)) = 0 :=
  rfl

@[simp]
theorem coordLast_add {n : ℕ} [NeZero n] (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    coordLast (x₁ + x₂) = coordLast x₁ + coordLast x₂ :=
  rfl

@[simp]
theorem coordLast_sub {n : ℕ} [NeZero n] (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    coordLast (x₁ - x₂) = coordLast x₁ - coordLast x₂ :=
  rfl

@[simp]
theorem coordLast_smul {n : ℕ} [NeZero n] (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    coordLast (c • x) = c * coordLast x :=
  rfl

@[simp]
theorem coordLast_zero {n : ℕ} [NeZero n] : coordLast (0 : EuclideanSpace ℝ (Fin n)) = 0 :=
  rfl

@[simp]
theorem joinLast_eVec_castInit {n : ℕ} [NeZero n] (i : Fin (n - 1)) :
    joinLast (eVec i) 0 = eVec (castInit n i) := by
  ext k
  rcases eq_lastIdx_or_exists_castInit k with rfl | ⟨j, rfl⟩
  · simp [(castInit_ne_lastIdx n i).symm]
  · simp only [joinLast_castInit, eVec_apply]
    by_cases hj : j = i
    · subst hj; simp
    · have hc : castInit n j ≠ castInit n i := fun h ↦ hj (castInit_injective n h)
      simp [hj, hc]

@[simp]
theorem joinLast_zero_one {n : ℕ} [NeZero n] :
    joinLast (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 = eVec (lastIdx n) := by
  ext k
  rcases eq_lastIdx_or_exists_castInit k with rfl | ⟨i, rfl⟩
  · simp
  · simp [castInit_ne_lastIdx n i]

private theorem sum_fin_eq_sum_init_add_last {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    ∑ k : Fin n, f k = (∑ i : Fin (n - 1), f (castInit n i)) + f (lastIdx n) := by
  have hn : n = (n - 1) + 1 := by have := NeZero.pos n; omega
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr hn.symm
  rw [← Equiv.sum_comp e f, Fin.sum_univ_castSucc]
  rfl

@[simp]
theorem inner_joinLast {n : ℕ} [NeZero n] (y₁ y₂ : EuclideanSpace ℝ (Fin (n - 1))) (z₁ z₂ : ℝ) :
    ⟪joinLast y₁ z₁, joinLast y₂ z₂⟫ = ⟪y₁, y₂⟫ + z₁ * z₂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [sum_fin_eq_sum_init_add_last]
  simp [mul_comm]

theorem inner_eq_inner_projInit_add_coordLast {n : ℕ} [NeZero n]
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    ⟪x₁, x₂⟫ = ⟪projInit x₁, projInit x₂⟫ + coordLast x₁ * coordLast x₂ := by
  conv_lhs => rw [← joinLast_projInit_coordLast x₁, ← joinLast_projInit_coordLast x₂]
  exact inner_joinLast _ _ _ _

@[simp]
theorem norm_sq_joinLast {n : ℕ} [NeZero n] (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) :
    ‖joinLast y z‖ ^ 2 = ‖y‖ ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_joinLast, real_inner_self_eq_norm_sq, sq]
  ring

/-- Linear isometry equivalence between `EuclideanSpace ℝ (Fin n)` and
`WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)`. -/
def splitLastLIE (n : ℕ) [NeZero n] :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) where
  toFun x := WithLp.toLp 2 (projInit x, coordLast x)
  invFun p := joinLast (WithLp.ofLp p).1 (WithLp.ofLp p).2
  left_inv x := joinLast_projInit_coordLast x
  right_inv p := by
    rw [WithLp.ext_iff]
    ext <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    change ‖projInit x‖ ^ 2 + ‖coordLast x‖ ^ 2 = ‖x‖ ^ 2
    conv_rhs => rw [← joinLast_projInit_coordLast x]
    rw [norm_sq_joinLast, Real.norm_eq_abs, sq_abs]

@[continuity, fun_prop]
theorem continuous_projInit {n : ℕ} [NeZero n] :
    Continuous (projInit : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n - 1))) :=
  (projInitCLM n).continuous

@[continuity, fun_prop]
theorem continuous_coordLast {n : ℕ} [NeZero n] :
    Continuous (coordLast : EuclideanSpace ℝ (Fin n) → ℝ) :=
  PiLp.continuous_apply 2 _ (lastIdx n)

@[continuity, fun_prop]
theorem continuous_joinLast {n : ℕ} [NeZero n] :
    Continuous (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ joinLast p.1 p.2) :=
  (splitLastLIE n).symm.continuous.comp (WithLp.prod_continuous_toLp 2 _ _)

theorem contDiff_projInit {n : ℕ} [NeZero n] {r : WithTop ℕ∞} :
    ContDiff ℝ r (projInit : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n - 1))) :=
  (projInitCLM n).contDiff

theorem contDiff_coordLast {n : ℕ} [NeZero n] {r : WithTop ℕ∞} :
    ContDiff ℝ r (coordLast : EuclideanSpace ℝ (Fin n) → ℝ) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (lastIdx n)).contDiff

theorem contDiff_joinLast {n : ℕ} [NeZero n] {r : WithTop ℕ∞} :
    ContDiff ℝ r (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ joinLast p.1 p.2) :=
  (splitLastLIE n).symm.contDiff.comp WithLp.contDiff_toLp

@[fun_prop]
theorem ContDiffOn.joinLast {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} [NeZero n] {r : WithTop ℕ∞} {s : Set E}
    {f : E → EuclideanSpace ℝ (Fin (n - 1))} {g : E → ℝ}
    (hf : ContDiffOn ℝ r f s) (hg : ContDiffOn ℝ r g s) :
    ContDiffOn ℝ r (fun x ↦ joinLast (f x) (g x)) s :=
  contDiff_joinLast.comp_contDiffOn (hf.prodMk hg)

/-- Open coordinate box `∏ i, (c i - r, c i + r)` in `EuclideanSpace ℝ (Fin n)`. -/
def openBox {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Ioo (c i - r) (c i + r)}

/-- Unfolding formula for `TotalDiffEq.openBox`. -/
theorem openBox_def {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    openBox c r = {x | ∀ i, x i ∈ Ioo (c i - r) (c i + r)} :=
  rfl

@[simp, grind =]
theorem mem_openBox_iff {n : ℕ} {c x : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    x ∈ openBox c r ↔ ∀ i, x i ∈ Ioo (c i - r) (c i + r) :=
  Iff.rfl

/-- Closed coordinate box `∏ i, [c i - r, c i + r]` in `EuclideanSpace ℝ (Fin n)`. -/
def closedBox {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Icc (c i - r) (c i + r)}

/-- Unfolding formula for `TotalDiffEq.closedBox`. -/
theorem closedBox_def {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    closedBox c r = {x | ∀ i, x i ∈ Icc (c i - r) (c i + r)} :=
  rfl

@[simp, grind =]
theorem mem_closedBox_iff {n : ℕ} {c x : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    x ∈ closedBox c r ↔ ∀ i, x i ∈ Icc (c i - r) (c i + r) :=
  Iff.rfl

theorem isOpen_openBox {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    IsOpen (openBox c r) := by
  have heq : openBox c r = ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹'
      Ioo (c i - r) (c i + r) := by
    ext x
    simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)

theorem isClosed_closedBox {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    IsClosed (closedBox c r) := by
  have heq : closedBox c r = ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹'
      Icc (c i - r) (c i + r) := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

theorem isCompact_closedBox {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    IsCompact (closedBox c r) := by
  have hsub : closedBox c r ⊆ closedBall c (√n * max r 0) := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
      EuclideanSpace.real_norm_sq_eq]
    have hcoord (i : Fin n) : (x i - c i) ^ 2 ≤ (max r 0) ^ 2 := by
      have hxi := mem_closedBox_iff.1 hx i
      rw [sq_le_sq, abs_of_nonneg (le_max_right r 0), abs_le]
      constructor <;> linarith [hxi.1, hxi.2, le_max_left r 0]
    calc ∑ i : Fin n, ((x - c) i) ^ 2
        = ∑ i : Fin n, (x i - c i) ^ 2 := rfl
      _ ≤ ∑ _i : Fin n, (max r 0) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (n : ℝ) * (max r 0) ^ 2 := by simp
      _ = (√n * max r 0) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact (isCompact_closedBall c _).of_isClosed_subset (isClosed_closedBox c r) hsub

theorem convex_openBox {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Convex ℝ (openBox c r) := by
  intro x hx y hy a b ha hb hab i
  simp only [mem_openBox_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  exact (convex_Ioo (c i - r) (c i + r)) (hx i) (hy i) ha hb hab

theorem convex_closedBox {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Convex ℝ (closedBox c r) := by
  intro x hx y hy a b ha hb hab i
  simp only [mem_closedBox_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  exact (convex_Icc (c i - r) (c i + r)) (hx i) (hy i) ha hb hab

theorem center_mem_openBox {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) :
    c ∈ openBox c r := fun i ↦
  ⟨by linarith, by linarith⟩

theorem center_mem_closedBox {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 ≤ r) :
    c ∈ closedBox c r := fun i ↦
  ⟨by linarith, by linarith⟩

theorem openBox_subset_closedBox {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    openBox c r ⊆ closedBox c r := fun _ hx i ↦
  Ioo_subset_Icc_self (hx i)

theorem openBox_subset_openBox {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    openBox c r₁ ⊆ openBox c r₂ := fun _ hx i ↦
  ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

theorem closedBox_subset_closedBox {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) :
    closedBox c r₁ ⊆ closedBox c r₂ := fun _ hx i ↦
  ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

theorem closedBox_subset_openBox {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ}
    (hr : r₁ < r₂) :
    closedBox c r₁ ⊆ openBox c r₂ := fun _ hx i ↦
  ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

theorem exists_closedBox_subset_of_isOpen {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {c : EuclideanSpace ℝ (Fin n)} (hc : c ∈ U) :
    ∃ r > 0, closedBox c r ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU c hc
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, zero_lt_one, fun x _ ↦ hball ?_⟩
    rw [mem_ball, dist_eq_norm, Subsingleton.elim x c, sub_self, norm_zero]
    exact hε
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hr_pos : 0 < ε / (2 * √n) := by positivity
    refine ⟨ε / (2 * √n), hr_pos, fun x hx ↦ hball ?_⟩
    rw [mem_ball, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (x - c)),
      EuclideanSpace.real_norm_sq_eq]
    have hsum : ∑ i : Fin n, (x i - c i) ^ 2 ≤ (ε / 2) ^ 2 := by
      calc ∑ i : Fin n, (x i - c i) ^ 2
          ≤ ∑ _i : Fin n, (ε / (2 * √n)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hi := hx i
            rw [sq_le_sq, abs_of_nonneg hr_pos.le, abs_le]
            constructor <;> linarith [hi.1, hi.2]
        _ = (n : ℝ) * (ε / (2 * √n)) ^ 2 := by simp
        _ = (ε / 2) ^ 2 := by
            rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
            field_simp
    calc √(∑ i : Fin n, (x i - c i) ^ 2) ≤ √((ε / 2) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = ε / 2 := Real.sqrt_sq (by positivity)
      _ < ε := half_lt_self hε

theorem joinLast_mem_openBox_iff {n : ℕ} [NeZero n] {c : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    {y : EuclideanSpace ℝ (Fin (n - 1))} {z : ℝ} :
    joinLast y z ∈ openBox c r ↔
      y ∈ openBox (projInit c) r ∧ z ∈ Ioo (coordLast c - r) (coordLast c + r) := by
  simp only [mem_openBox_iff, projInit_apply, coordLast_def]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, ?_⟩
    · simpa using h (castInit n i)
    · simpa using h (lastIdx n)
  · rintro ⟨hy, hz⟩ k
    rcases eq_lastIdx_or_exists_castInit k with rfl | ⟨i, rfl⟩
    · simpa using hz
    · simpa using hy i

theorem joinLast_mem_closedBox_iff {n : ℕ} [NeZero n] {c : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    {y : EuclideanSpace ℝ (Fin (n - 1))} {z : ℝ} :
    joinLast y z ∈ closedBox c r ↔
      y ∈ closedBox (projInit c) r ∧ z ∈ Icc (coordLast c - r) (coordLast c + r) := by
  simp only [mem_closedBox_iff, projInit_apply, coordLast_def]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, ?_⟩
    · simpa using h (castInit n i)
    · simpa using h (lastIdx n)
  · rintro ⟨hy, hz⟩ k
    rcases eq_lastIdx_or_exists_castInit k with rfl | ⟨i, rfl⟩
    · simpa using hz
    · simpa using hy i

end LastCoordinateSplitting

/-! ### 2. Section 2.1: Orthants, Vector Orders, Intervals, and Monotone Transforms -/

section GeneralSymbols

/-- The nonnegative orthant `ℝ^n_+ = {x | ∀ i, 0 ≤ x i}`. -/
def nonnegOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, 0 ≤ x i}

/-- Unfolding formula for `TotalDiffEq.nonnegOrthant`. -/
theorem nonnegOrthant_def (n : ℕ) :
    nonnegOrthant n = {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i} :=
  rfl

@[simp, grind =]
theorem mem_nonnegOrthant_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ nonnegOrthant n ↔ ∀ i, 0 ≤ x i :=
  Iff.rfl

/-- The strictly positive orthant `ℝ^n_{++} = {x | ∀ i, 0 < x i}`. -/
def posOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, 0 < x i}

/-- Unfolding formula for `TotalDiffEq.posOrthant`. -/
theorem posOrthant_def (n : ℕ) :
    posOrthant n = {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < x i} :=
  rfl

@[simp, grind =]
theorem mem_posOrthant_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ posOrthant n ↔ ∀ i, 0 < x i :=
  Iff.rfl

theorem posOrthant_subset_nonnegOrthant (n : ℕ) : posOrthant n ⊆ nonnegOrthant n :=
  fun _ hx i ↦ (hx i).le

theorem isOpen_posOrthant (n : ℕ) : IsOpen (posOrthant n) := by
  have heq : posOrthant n = ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Ioi 0 := by
    ext x
    simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ i)

theorem isClosed_nonnegOrthant (n : ℕ) : IsClosed (nonnegOrthant n) := by
  have heq : nonnegOrthant n = ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Ici 0 := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (PiLp.continuous_apply 2 _ i)

theorem convex_nonnegOrthant (n : ℕ) : Convex ℝ (nonnegOrthant n) := by
  intro x hx y hy a b ha hb _ i
  simp only [mem_nonnegOrthant_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

theorem convex_posOrthant (n : ℕ) : Convex ℝ (posOrthant n) := by
  intro x hx y hy a b ha hb hab i
  simp only [mem_posOrthant_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb' : b = 1 := by linarith
    subst hb'
    simpa using hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx i)) (mul_nonneg hb (hy i).le)

theorem add_mem_nonnegOrthant {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) (hy : y ∈ nonnegOrthant n) : x + y ∈ nonnegOrthant n :=
  fun i ↦ add_nonneg (hx i) (hy i)

theorem smul_mem_nonnegOrthant {n : ℕ} {c : ℝ} (hc : 0 ≤ c) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) : c • x ∈ nonnegOrthant n :=
  fun i ↦ mul_nonneg hc (hx i)

theorem add_mem_posOrthant {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ posOrthant n) (hy : y ∈ posOrthant n) : x + y ∈ posOrthant n :=
  fun i ↦ add_pos (hx i) (hy i)

theorem smul_mem_posOrthant {n : ℕ} {c : ℝ} (hc : 0 < c) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ posOrthant n) : c • x ∈ posOrthant n :=
  fun i ↦ mul_pos hc (hx i)

/-- Coordinatewise nonstrict inequality `y ≤ x` (`x - y ∈ ℝ^n_+`). -/
def VecLE {n : ℕ} (y x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i, y i ≤ x i

/-- Unfolding formula for `TotalDiffEq.VecLE`. -/
theorem vecLE_def {n : ℕ} (y x : EuclideanSpace ℝ (Fin n)) :
    VecLE y x ↔ ∀ i, y i ≤ x i :=
  Iff.rfl

@[simp, grind =]
theorem vecLE_iff {n : ℕ} {y x : EuclideanSpace ℝ (Fin n)} :
    VecLE y x ↔ ∀ i, y i ≤ x i :=
  Iff.rfl

/-- Coordinatewise inequality with non-equality `y ⪇ x` (`x - y ∈ ℝ^n_+ \ {0}`). -/
def VecLeNe {n : ℕ} (y x : EuclideanSpace ℝ (Fin n)) : Prop :=
  VecLE y x ∧ y ≠ x

/-- Unfolding formula for `TotalDiffEq.VecLeNe`. -/
theorem vecLeNe_def {n : ℕ} (y x : EuclideanSpace ℝ (Fin n)) :
    VecLeNe y x ↔ VecLE y x ∧ y ≠ x :=
  Iff.rfl

@[simp, grind =]
theorem vecLeNe_iff {n : ℕ} {y x : EuclideanSpace ℝ (Fin n)} :
    VecLeNe y x ↔ (∀ i, y i ≤ x i) ∧ y ≠ x :=
  Iff.rfl

/-- Coordinatewise strict inequality `y ≪ x` (`x - y ∈ ℝ^n_{++}`). -/
def VecStrictLt {n : ℕ} (y x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i, y i < x i

/-- Unfolding formula for `TotalDiffEq.VecStrictLt`. -/
theorem vecStrictLt_def {n : ℕ} (y x : EuclideanSpace ℝ (Fin n)) :
    VecStrictLt y x ↔ ∀ i, y i < x i :=
  Iff.rfl

@[simp, grind =]
theorem vecStrictLt_iff {n : ℕ} {y x : EuclideanSpace ℝ (Fin n)} :
    VecStrictLt y x ↔ ∀ i, y i < x i :=
  Iff.rfl

theorem vecStrictLt_of_vecLE_of_ne_mem {n : ℕ} {y x : EuclideanSpace ℝ (Fin n)}
    (h : VecStrictLt y x) [NeZero n] : VecLeNe y x := by
  refine ⟨fun i ↦ (h i).le, fun heq ↦ ?_⟩
  have h0 := h ⟨0, NeZero.pos n⟩
  rw [heq] at h0
  exact lt_irrefl _ h0

/-- A real-valued function `f` is increasing on `U` if `y ≪ x` implies `f y < f x`. -/
def IsIncreasingVecOn {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, VecStrictLt y x → f y < f x

/-- Unfolding formula for `TotalDiffEq.IsIncreasingVecOn`. -/
theorem isIncreasingVecOn_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsIncreasingVecOn U f ↔ ∀ x ∈ U, ∀ y ∈ U, VecStrictLt y x → f y < f x :=
  Iff.rfl

@[simp, grind =]
theorem isIncreasingVecOn_iff {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsIncreasingVecOn U f ↔ ∀ x ∈ U, ∀ y ∈ U, VecStrictLt y x → f y < f x :=
  Iff.rfl

/-- A real-valued function `f` is decreasing on `U` if `y ≪ x` implies `f x < f y`. -/
def IsDecreasingVecOn {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, VecStrictLt y x → f x < f y

/-- Unfolding formula for `TotalDiffEq.IsDecreasingVecOn`. -/
theorem isDecreasingVecOn_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsDecreasingVecOn U f ↔ ∀ x ∈ U, ∀ y ∈ U, VecStrictLt y x → f x < f y :=
  Iff.rfl

@[simp, grind =]
theorem isDecreasingVecOn_iff {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsDecreasingVecOn U f ↔ ∀ x ∈ U, ∀ y ∈ U, VecStrictLt y x → f x < f y :=
  Iff.rfl

/-- A real-valued function `f` is strictly increasing on `U` if `y ⪇ x` implies `f y < f x`. -/
def IsStrictlyIncreasingVecOn {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, VecLeNe y x → f y < f x

/-- Unfolding formula for `TotalDiffEq.IsStrictlyIncreasingVecOn`. -/
theorem isStrictlyIncreasingVecOn_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsStrictlyIncreasingVecOn U f ↔ ∀ x ∈ U, ∀ y ∈ U, VecLeNe y x → f y < f x :=
  Iff.rfl

@[simp, grind =]
theorem isStrictlyIncreasingVecOn_iff {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStrictlyIncreasingVecOn U f ↔ ∀ x ∈ U, ∀ y ∈ U, VecLeNe y x → f y < f x :=
  Iff.rfl

/-- A real-valued function `f` is strictly decreasing on `U` if `y ⪇ x` implies `f x < f y`. -/
def IsStrictlyDecreasingVecOn {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, VecLeNe y x → f x < f y

/-- Unfolding formula for `TotalDiffEq.IsStrictlyDecreasingVecOn`. -/
theorem isStrictlyDecreasingVecOn_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsStrictlyDecreasingVecOn U f ↔ ∀ x ∈ U, ∀ y ∈ U, VecLeNe y x → f x < f y :=
  Iff.rfl

@[simp, grind =]
theorem isStrictlyDecreasingVecOn_iff {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStrictlyDecreasingVecOn U f ↔ ∀ x ∈ U, ∀ y ∈ U, VecLeNe y x → f x < f y :=
  Iff.rfl

/-- A set `I ⊆ ℝ` is a nondegenerate interval if it is convex and contains at least two points. -/
def IsRealInterval (I : Set ℝ) : Prop :=
  Convex ℝ I ∧ I.Nontrivial

/-- Unfolding formula for `TotalDiffEq.IsRealInterval`. -/
theorem isRealInterval_def (I : Set ℝ) :
    IsRealInterval I ↔ Convex ℝ I ∧ I.Nontrivial :=
  Iff.rfl

@[simp, grind =]
theorem isRealInterval_iff {I : Set ℝ} :
    IsRealInterval I ↔ Convex ℝ I ∧ I.Nontrivial :=
  Iff.rfl

theorem IsRealInterval.isPreconnected {I : Set ℝ} (hI : IsRealInterval I) : IsPreconnected I :=
  hI.1.isPreconnected

theorem IsRealInterval.nonempty {I : Set ℝ} (hI : IsRealInterval I) : I.Nonempty :=
  hI.2.nonempty

theorem isRealInterval_Icc {a b : ℝ} (hab : a < b) : IsRealInterval (Icc a b) :=
  ⟨convex_Icc a b, ⟨a, left_mem_Icc.2 hab.le, b, right_mem_Icc.2 hab.le, hab.ne⟩⟩

theorem isRealInterval_Ioo {a b : ℝ} (hab : a < b) : IsRealInterval (Ioo a b) :=
  ⟨convex_Ioo a b, ⟨a + (b - a) / 3, ⟨by linarith, by linarith⟩,
    a + 2 * (b - a) / 3, ⟨by linarith, by linarith⟩, by linarith⟩⟩

/-- A real function `f : ℝ → ℝ` is monotone on `I` if it is strictly increasing or strictly
decreasing on `I`. -/
def IsMonotoneIntervalOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  StrictMonoOn f I ∨ StrictAntiOn f I

/-- Unfolding formula for `TotalDiffEq.IsMonotoneIntervalOn`. -/
theorem isMonotoneIntervalOn_def (f : ℝ → ℝ) (I : Set ℝ) :
    IsMonotoneIntervalOn f I ↔ StrictMonoOn f I ∨ StrictAntiOn f I :=
  Iff.rfl

@[simp, grind =]
theorem isMonotoneIntervalOn_iff {f : ℝ → ℝ} {I : Set ℝ} :
    IsMonotoneIntervalOn f I ↔ StrictMonoOn f I ∨ StrictAntiOn f I :=
  Iff.rfl

/-- `u₂` is an increasing transform of `u₁` on `V` if `u₂ = φ ∘ u₁` on `V` for some strictly
increasing `φ` on `u₁ '' V`. -/
def IsIncreasingTransformOn {α : Type*} (V : Set α) (u₁ u₂ : α → ℝ) : Prop :=
  ∃ φ : ℝ → ℝ, StrictMonoOn φ (u₁ '' V) ∧ ∀ x ∈ V, u₂ x = φ (u₁ x)

/-- Unfolding formula for `TotalDiffEq.IsIncreasingTransformOn`. -/
theorem isIncreasingTransformOn_def {α : Type*} (V : Set α) (u₁ u₂ : α → ℝ) :
    IsIncreasingTransformOn V u₁ u₂ ↔
      ∃ φ : ℝ → ℝ, StrictMonoOn φ (u₁ '' V) ∧ ∀ x ∈ V, u₂ x = φ (u₁ x) :=
  Iff.rfl

@[simp, grind =]
theorem isIncreasingTransformOn_iff {α : Type*} {V : Set α} {u₁ u₂ : α → ℝ} :
    IsIncreasingTransformOn V u₁ u₂ ↔
      ∃ φ : ℝ → ℝ, StrictMonoOn φ (u₁ '' V) ∧ ∀ x ∈ V, u₂ x = φ (u₁ x) :=
  Iff.rfl

/-- `u₂` is a decreasing transform of `u₁` on `V` if `u₂ = φ ∘ u₁` on `V` for some strictly
decreasing `φ` on `u₁ '' V`. -/
def IsDecreasingTransformOn {α : Type*} (V : Set α) (u₁ u₂ : α → ℝ) : Prop :=
  ∃ φ : ℝ → ℝ, StrictAntiOn φ (u₁ '' V) ∧ ∀ x ∈ V, u₂ x = φ (u₁ x)

/-- Unfolding formula for `TotalDiffEq.IsDecreasingTransformOn`. -/
theorem isDecreasingTransformOn_def {α : Type*} (V : Set α) (u₁ u₂ : α → ℝ) :
    IsDecreasingTransformOn V u₁ u₂ ↔
      ∃ φ : ℝ → ℝ, StrictAntiOn φ (u₁ '' V) ∧ ∀ x ∈ V, u₂ x = φ (u₁ x) :=
  Iff.rfl

@[simp, grind =]
theorem isDecreasingTransformOn_iff {α : Type*} {V : Set α} {u₁ u₂ : α → ℝ} :
    IsDecreasingTransformOn V u₁ u₂ ↔
      ∃ φ : ℝ → ℝ, StrictAntiOn φ (u₁ '' V) ∧ ∀ x ∈ V, u₂ x = φ (u₁ x) :=
  Iff.rfl

/-- `u₂` is a monotone transform of `u₁` on `V` if `u₂ = φ ∘ u₁` on `V` for some strictly
monotone (increasing or decreasing) `φ` on `u₁ '' V`. -/
def IsMonotoneTransformOn {α : Type*} (V : Set α) (u₁ u₂ : α → ℝ) : Prop :=
  ∃ φ : ℝ → ℝ, (StrictMonoOn φ (u₁ '' V) ∨ StrictAntiOn φ (u₁ '' V)) ∧
    ∀ x ∈ V, u₂ x = φ (u₁ x)

/-- Unfolding formula for `TotalDiffEq.IsMonotoneTransformOn`. -/
theorem isMonotoneTransformOn_def {α : Type*} (V : Set α) (u₁ u₂ : α → ℝ) :
    IsMonotoneTransformOn V u₁ u₂ ↔
      ∃ φ : ℝ → ℝ, (StrictMonoOn φ (u₁ '' V) ∨ StrictAntiOn φ (u₁ '' V)) ∧
        ∀ x ∈ V, u₂ x = φ (u₁ x) :=
  Iff.rfl

@[simp, grind =]
theorem isMonotoneTransformOn_iff {α : Type*} {V : Set α} {u₁ u₂ : α → ℝ} :
    IsMonotoneTransformOn V u₁ u₂ ↔
      ∃ φ : ℝ → ℝ, (StrictMonoOn φ (u₁ '' V) ∨ StrictAntiOn φ (u₁ '' V)) ∧
        ∀ x ∈ V, u₂ x = φ (u₁ x) :=
  Iff.rfl

theorem IsIncreasingTransformOn.isMonotoneTransformOn {α : Type*} {V : Set α} {u₁ u₂ : α → ℝ}
    (h : IsIncreasingTransformOn V u₁ u₂) : IsMonotoneTransformOn V u₁ u₂ :=
  let ⟨φ, hφ, heq⟩ := h
  ⟨φ, Or.inl hφ, heq⟩

theorem IsDecreasingTransformOn.isMonotoneTransformOn {α : Type*} {V : Set α} {u₁ u₂ : α → ℝ}
    (h : IsDecreasingTransformOn V u₁ u₂) : IsMonotoneTransformOn V u₁ u₂ :=
  let ⟨φ, hφ, heq⟩ := h
  ⟨φ, Or.inr hφ, heq⟩

theorem IsMonotoneTransformOn.levelSet_eq {α : Type*} {V : Set α} {u₁ u₂ : α → ℝ}
    (h : IsMonotoneTransformOn V u₁ u₂) {x₀ : α} (hx₀ : x₀ ∈ V) :
    {x ∈ V | u₁ x = u₁ x₀} = {x ∈ V | u₂ x = u₂ x₀} := by
  obtain ⟨φ, hφ, heq⟩ := h
  have hinj : InjOn φ (u₁ '' V) := by
    rcases hφ with hmono | hanti
    · exact hmono.injOn
    · exact hanti.injOn
  ext x
  simp only [mem_ofPred_eq]
  refine and_congr_right fun hx ↦ ?_
  rw [heq x hx, heq x₀ hx₀]
  exact ⟨fun hu ↦ congrArg φ hu, fun hφu ↦ hinj ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩ hφu⟩

end GeneralSymbols

/-! ### 3. Section 2.2: Local Lipschitz Equivalence and Rademacher's Theorem on Open Sets -/

section LipschitzAndRademacher

/-- On an open subset `U` of a proper metric space, `LocallyLipschitzOn U f` holds if and only if
`f` is Lipschitz on every compact subset of `U`. -/
theorem locallyLipschitzOn_iff_forall_isCompact {α β : Type*} [PseudoMetricSpace α] [ProperSpace α]
    [PseudoMetricSpace β] {U : Set α} (hU : IsOpen U) {f : α → β} :
    LocallyLipschitzOn U f ↔ ∀ K ⊆ U, IsCompact K → ∃ L : ℝ≥0, LipschitzOnWith L f K := by
  constructor
  · intro hf K hKU hK
    exact (hf.mono hKU).exists_lipschitzOnWith_of_compact hK
  · intro h x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hx
    obtain ⟨L, hL⟩ := h (closedBall x (r / 2))
      ((closedBall_subset_ball (half_lt_self hr)).trans hball) (isCompact_closedBall x (r / 2))
    refine ⟨L, U ∩ ball x (r / 2), inter_mem_nhdsWithin U (ball_mem_nhds x (half_pos hr)), ?_⟩
    exact hL.mono (inter_subset_right.trans ball_subset_closedBall)

/-- **Rademacher's theorem on open subsets.** A locally Lipschitz map on an open subset `U` of a
finite-dimensional real normed space into a finite-dimensional real normed space is Fréchet
differentiable almost everywhere on `U`. -/
theorem LocallyLipschitzOn.ae_differentiableAt_of_isOpen {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set E} (hU : IsOpen U) {f : E → F} (hf : LocallyLipschitzOn U f) :
    ∀ᵐ x ∂μ, x ∈ U → DifferentiableAt ℝ f x := by
  have hB : ∀ x : U, ∃ r > 0, closedBall (x : E) r ⊆ U := fun ⟨x, hx⟩ ↦
    nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  choose r hr_pos hrU using hB
  obtain ⟨T, hTc, hT_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : U ↦ ball (x : E) (r x)) (fun _ ↦ isOpen_ball)
  have hU_cov : U = ⋃ x : T, ball (x.1 : E) (r x.1) := by
    rw [biUnion_eq_iUnion] at hT_cov
    rw [hT_cov]
    exact Subset.antisymm (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr_pos ⟨x, hx⟩)⟩)
      (iUnion_subset fun x ↦ ball_subset_closedBall.trans (hrU x))
  have : Countable T := hTc.to_subtype
  have hLip : ∀ x : T, ∃ L : ℝ≥0, LipschitzOnWith L f (closedBall (x.1 : E) (r x.1)) := fun x ↦
    (hf.mono (hrU x.1)).exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  choose L hL using hLip
  have hall : ∀ x : T, ∀ᵐ z ∂μ, z ∈ ball (x.1 : E) (r x.1) → DifferentiableAt ℝ f z := by
    intro x
    let A := (Basis.ofVectorSpace ℝ F).equivFun.toContinuousLinearEquiv
    have hLA : LipschitzOnWith (‖A.toContinuousLinearMap‖₊ * L x) (A ∘ f)
        (closedBall (x.1 : E) (r x.1)) :=
      A.toContinuousLinearMap.lipschitzWith.comp_lipschitzOnWith (hL x)
    obtain ⟨g, hg_lip, hg_eq⟩ := hLA.extend_pi
    filter_upwards [hg_lip.ae_differentiableAt (μ := μ)] with z hgz hzB
    have hcomp : DifferentiableAt ℝ (A ∘ f) z := by
      refine hgz.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hzB] with w hwB
      exact hg_eq (ball_subset_closedBall hwB)
    have hid : f = A.symm ∘ (A ∘ f) := by
      ext1 w
      simp
    rw [hid]
    exact A.symm.differentiableAt.comp z hcomp
  filter_upwards [ae_all_iff.2 hall] with z hz hzU
  rw [hU_cov, mem_iUnion] at hzU
  obtain ⟨x, hx⟩ := hzU
  exact hz x hx

end LipschitzAndRademacher

end TotalDiffEq

end Papers.arxiv_2512_24218
