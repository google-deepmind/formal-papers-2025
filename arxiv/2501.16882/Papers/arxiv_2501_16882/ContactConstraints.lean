module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Burman, Peter Hansbo, Mats G. Larson,
   "Hybridized Augmented Lagrangian Methods for Contact Problems", arXiv:2501.16882 (v1),
   https://arxiv.org/abs/2501.16882. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Contact Constraints, Rockafellar Calculus, Hooke Constitutive Law, and Mesh Boundary Norms

This module formalizes the foundational analytical, algebraic, and measure-theoretic ingredients
for hybridized augmented Lagrangian methods for friction-free elastic contact in Lean with standard
axioms:

1. **Scalar and Euclidean negative-part calculus and Rockafellar equivalence**:
   the negative-part truncation `negPart x = min x 0`, its exact continuously differentiable
   antiderivative `halfNegPartSq x = (1 / 2) * negPart x ^ 2`, the scalar Kuhn--Tucker
   complementarity equivalence `(a ≤ 0 ∧ b ≤ 0 ∧ a * b = 0) ↔ a = negPart (a - b)`, Rockafellar's
   augmented Lagrangian reformulation of frictionless contact for any penalty parameter `γ > 0`,
   and componentwise Euclidean monotonicity `‖vecNegPart (B v) - vecNegPart (B w)‖² ≤
   ⟪vecNegPart (B v) - vecNegPart (B w), B.linear (v - w)⟫` for arbitrary affine maps `B`.
2. **Unified equality/inequality constraint operator and `L²(μ)` lifting**:
   `ConstraintMode`, `constraintOp`, `halfConstraintSq`, the unified kick-back lower bound
   `(1 / 2) * (constraintOp mode a - constraintOp mode a₀)² - (1 / 2) * constraintOp mode a₀² ≤
   constraintOp mode a * (a - a₀)`, the measure-space lift `lpConstraintOp` on `Lp ℝ 2 μ` for
   arbitrary measures `μ`, `1`-Lipschitz continuity, monotonicity, kick-back inequality, and
   directional line differentiability of `(1 / 2) * ‖lpConstraintOp mode (f + t • g)‖²`.
3. **Isotropic Hooke--Lamé constitutive algebra, weak forms, and contact gap kinematics**:
   matrix symmetric strain `symmStrainMat`, Hooke stress `hookeStressMat`, normal traction
   `normalTractionVec`, scalar normal stress `scalarNormalStress`, weak body bilinear and volume
   force forms `elasticBodyBilinearForm` and `elasticBodyForceForm` bridged to
   `TauCeti.PDE.isotropicElasticBilin` and `TauCeti.PDE.sobolevSymmStrainL`, initial and deformed
   normal contact gaps `initialNormalGap`, `normalDispJump`, `deformedNormalGap`, normal-opposition
   jump reduction, and pointwise and `L²(μ)` equality/contact Rockafellar characterizations.
4. **Mesh-scaled boundary `H_h^s` inner products and norms**:
   `meshBoundaryInner`, `meshBoundaryNormSq`, `meshBoundaryNorm`, specializations at
   `s = -1 / 2`, `0`, `1 / 2`, Cauchy--Schwarz, triangle inequality, and `H_h^{-1/2}`--`H_h^{1/2}`
   duality for `0 < h`.

## Main declarations

* Negative-part & Rockafellar calculus: `negPart`, `halfNegPartSq`, `hasDerivAt_halfNegPartSq`,
  `kuhn_tucker_iff_negPart_sub`, `contact_kuhn_tucker_iff_rockafellar`, `vecNegPart`,
  `norm_vecNegPart_sub_sq_le_inner_linear`.
* Unified constraint operator & `L²` calculus: `ConstraintMode`, `constraintOp`,
  `halfConstraintSq`, `half_sq_sub_le_constraintOp_mul_sub`, `lpConstraintOp`,
  `norm_lpConstraintOp_sub_sq_le_inner`, `half_norm_sub_sq_le_inner_lpConstraintOp`,
  `hasDerivAt_half_norm_lpConstraintOp_sq`.
* Elasticity & contact kinematics: `symmStrainMat`, `hookeStressMat`, `normalTractionVec`,
  `scalarNormalStress`, `elasticBodyBilinearForm`, `elasticBodyForceForm`, `initialNormalGap`,
  `normalDispJump`, `deformedNormalGap`, `SatisfiesPointwiseEquality`, `SatisfiesPointwiseContact`,
  `SatisfiesLpEquality`, `SatisfiesLpContact`, `SatisfiesLpConstraint`,
  `satisfiesLpConstraint_iff_lpConstraintOp_eq`.
* Mesh-scaled boundary norms: `meshBoundaryInner`, `meshBoundaryNormSq`, `meshBoundaryNorm`,
  `abs_meshBoundaryInner_le`, `meshBoundaryNorm_add_le`,
  `abs_inner_le_meshBoundaryNorm_neg_half_mul_half`.

## Source correspondence

Corresponds to `contact-hybrid-arXiv.tex` (`arXiv:2501.16882v1`):
* Section 2.1 (eqs. (1)--(4), (5), (10), Remark 2.1, (13), (14)--(16), (17)):
  `symmStrainMat`, `hookeStressMat`, `normalTractionVec`, `scalarNormalStress`,
  `elasticBodyBilinearForm`, `elasticBodyForceForm`, `initialNormalGap`, `normalDispJump`,
  `deformedNormalGap`, `inner_deformed_points_eq_deformedNormalGap`,
  `normalDispJump_eq_add_of_opposing_normals`, `SatisfiesPointwiseEquality`,
  `SatisfiesPointwiseContact`.
* Section 2.2 (eqs. (21)--(25), (31)--(32), lines 225--301):
  `ConstraintMode`, `constraintOp`, `nitscheNormalStressScalar`, `nitscheConstraintScalar`,
  `lpConstraintOp`, `SatisfiesLpEquality`, `SatisfiesLpContact`, `SatisfiesLpConstraint`,
  `satisfiesLpConstraint_iff_lpConstraintOp_eq`, `meshBoundaryInner`, `meshBoundaryNormSq`,
  `meshBoundaryNorm`.
* Appendix A (eqs. (108)--(115), lines 895--949):
  `kuhn_tucker_iff_negPart_sub`, `contact_kuhn_tucker_iff_rockafellar`, `vecNegPart`,
  `norm_vecNegPart_sub_sq_le_inner_linear`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_16882

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

/-! ### 1. Negative-Part Calculus, Rockafellar Complementarity, and Euclidean Monotonicity -/

/-- The scalar negative-part operator `[x]_- = min x 0`. -/
@[expose]
def negPart (x : ℝ) : ℝ := min x 0
/-- Definitional unfolding of `negPart`. -/
theorem negPart_def (x : ℝ) : negPart x = min x 0 := rfl
/-- The negative part of `0` is `0`. -/
@[simp, grind =] theorem negPart_zero : negPart 0 = 0 := min_self 0
/-- The negative part of any real number is nonpositive. -/
theorem negPart_nonpos (x : ℝ) : negPart x ≤ 0 := min_le_right x 0
/-- The negative part of `x` never exceeds `x`. -/
theorem negPart_le_self (x : ℝ) : negPart x ≤ x := min_le_left x 0
/-- Characterization of fixed points of `negPart`: `negPart x = x` iff `x ≤ 0`. -/
@[simp] theorem negPart_eq_self_iff {x : ℝ} : negPart x = x ↔ x ≤ 0 := min_eq_left_iff
/-- Characterization of the zero locus of `negPart`: `negPart x = 0` iff `0 ≤ x`. -/
@[simp, grind =] theorem negPart_eq_zero_iff {x : ℝ} : negPart x = 0 ↔ 0 ≤ x := min_eq_right_iff
/-- On `(-∞, 0]`, `negPart` acts as the identity. -/
theorem negPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : negPart x = x := min_eq_left hx
/-- On `[0, ∞)`, `negPart` vanishes identically. -/
theorem negPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : negPart x = 0 := min_eq_right hx

/-- Nonnegative scalar multiplication commutes with `negPart`. -/
theorem negPart_mul_of_nonneg_left {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    negPart (c * x) = c * negPart x := by
  rcases le_total x 0 with hx | hx
  · rw [negPart_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc hx), negPart_of_nonpos hx]
  · rw [negPart_of_nonneg (mul_nonneg hc hx), negPart_of_nonneg hx, mul_zero]

/-- Pointwise modulus domination `|negPart x| ≤ |x|`. -/
theorem abs_negPart_le_abs (x : ℝ) : |negPart x| ≤ |x| := by
  rcases le_total x 0 with hx | hx
  · rw [negPart_of_nonpos hx]
  · rw [negPart_of_nonneg hx, abs_zero]; exact abs_nonneg x

/-- Orthogonality of `negPart a` against the positive part gives `negPart a * a = negPart a ^ 2`. -/
theorem negPart_mul_self (a : ℝ) : negPart a * a = negPart a ^ 2 := by
  rcases le_total a 0 with ha | ha
  · rw [negPart_of_nonpos ha, sq]
  · rw [negPart_of_nonneg ha]; ring

/-- Cross-product inequality `negPart a * b ≤ negPart a * negPart b` for all `a b : ℝ`. -/
theorem negPart_mul_le (a b : ℝ) : negPart a * b ≤ negPart a * negPart b :=
  mul_le_mul_of_nonpos_left (negPart_le_self b) (negPart_nonpos a)

/-- Scalar firm nonexpansiveness / monotonicity of `negPart`:
`(negPart a - negPart b) ^ 2 ≤ (negPart a - negPart b) * (a - b)`. -/
theorem sq_sub_negPart_le_mul_sub (a b : ℝ) :
    (negPart a - negPart b) ^ 2 ≤ (negPart a - negPart b) * (a - b) := by
  nlinarith [negPart_mul_self a, negPart_mul_self b, negPart_mul_le a b, negPart_mul_le b a]

/-- `negPart` is nonexpansive: `|negPart a - negPart b| ≤ |a - b|`. -/
theorem abs_negPart_sub_le (a b : ℝ) : |negPart a - negPart b| ≤ |a - b| := by
  have hmon := sq_sub_negPart_le_mul_sub a b
  have hprod : (negPart a - negPart b) * (a - b) ≤ |negPart a - negPart b| * |a - b| :=
    (le_abs_self _).trans_eq (abs_mul _ _)
  have hsq : |negPart a - negPart b| ^ 2 ≤ |negPart a - negPart b| * |a - b| := by
    rw [sq_abs]; exact hmon.trans hprod
  rcases eq_or_lt_of_le (abs_nonneg (negPart a - negPart b)) with h0 | hpos
  · rw [← h0]; exact abs_nonneg _
  · exact le_of_mul_le_mul_left (by simpa [sq] using hsq) hpos

/-- `negPart` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_one_negPart : LipschitzWith 1 negPart :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    simpa [Real.dist_eq, one_mul] using abs_negPart_sub_le a b
/-- `negPart` is continuous on `ℝ`. -/
theorem continuous_negPart : Continuous negPart := lipschitzWith_one_negPart.continuous
/-- `negPart` is monotone on `ℝ`. -/
theorem monotone_negPart : Monotone negPart := fun _ _ hab ↦ min_le_min_right 0 hab

/-- Exact continuously differentiable antiderivative `(1 / 2) * negPart x ^ 2` of `negPart`. -/
@[expose]
def halfNegPartSq (x : ℝ) : ℝ := (1 / 2 : ℝ) * negPart x ^ 2
/-- Definitional unfolding of `halfNegPartSq`. -/
theorem halfNegPartSq_def (x : ℝ) : halfNegPartSq x = (1 / 2 : ℝ) * negPart x ^ 2 := rfl
/-- `halfNegPartSq` vanishes at `0`. -/
@[simp, grind =] theorem halfNegPartSq_zero : halfNegPartSq 0 = 0 := by simp [halfNegPartSq]
/-- `halfNegPartSq` is everywhere nonnegative. -/
theorem halfNegPartSq_nonneg (x : ℝ) : 0 ≤ halfNegPartSq x :=
  mul_nonneg (by positivity) (sq_nonneg _)
/-- Formula for `halfNegPartSq` on `(-∞, 0]`. -/
theorem halfNegPartSq_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    halfNegPartSq x = (1 / 2 : ℝ) * x ^ 2 := by rw [halfNegPartSq, negPart_of_nonpos hx]
/-- Formula for `halfNegPartSq` on `[0, ∞)`. -/
theorem halfNegPartSq_of_nonneg {x : ℝ} (hx : 0 ≤ x) : halfNegPartSq x = 0 := by
  rw [halfNegPartSq, negPart_of_nonneg hx, zero_pow two_ne_zero, mul_zero]

/-- Everywhere differentiability of `halfNegPartSq` with derivative `negPart x`, including at the
hinge point `x = 0`. -/
theorem hasDerivAt_halfNegPartSq (x : ℝ) : HasDerivAt halfNegPartSq (negPart x) x := by
  have hquad : ∀ z : ℝ, HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) z z := fun z ↦ by
    convert (hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ) using 1; ring
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [negPart_of_nonpos hx.le]
    refine (hquad x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy using halfNegPartSq_of_nonpos hy.le
  · rw [negPart_zero, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · exact (hquad 0).hasDerivWithinAt.congr (fun _ hy ↦ halfNegPartSq_of_nonpos hy)
        (halfNegPartSq_of_nonpos le_rfl)
    · exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
        (fun _ hy ↦ halfNegPartSq_of_nonneg hy) (halfNegPartSq_of_nonneg le_rfl)
  · rw [negPart_of_nonneg hx.le]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy using halfNegPartSq_of_nonneg hy.le

/-- The `deriv` of `halfNegPartSq` equals `negPart` everywhere on `ℝ`. -/
@[simp, grind =] theorem deriv_halfNegPartSq (x : ℝ) : deriv halfNegPartSq x = negPart x :=
  (hasDerivAt_halfNegPartSq x).deriv
/-- `halfNegPartSq` is continuous on `ℝ`. -/
theorem continuous_halfNegPartSq : Continuous halfNegPartSq :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_halfNegPartSq x).continuousAt

/-- Scalar Kuhn--Tucker complementarity equivalence:
`a ≤ 0 ∧ b ≤ 0 ∧ a * b = 0` holds if and only if `a = negPart (a - b)`. -/
theorem kuhn_tucker_iff_negPart_sub (a b : ℝ) :
    (a ≤ 0 ∧ b ≤ 0 ∧ a * b = 0) ↔ a = negPart (a - b) := by
  constructor
  · rintro ⟨ha, hb, hab⟩
    rcases mul_eq_zero.mp hab with rfl | rfl
    · symm; rw [zero_sub, negPart_eq_zero_iff]; linarith
    · rw [sub_zero, negPart_of_nonpos ha]
  · intro h
    have ha : a ≤ 0 := h ▸ negPart_nonpos (a - b)
    rcases eq_or_lt_of_le ha with rfl | haneg
    · have h0 : 0 ≤ -b := negPart_eq_zero_iff.mp (by simpa using h.symm)
      exact ⟨le_rfl, by linarith, zero_mul b⟩
    · have hab_le : a - b ≤ 0 := by
        by_contra hpos; push Not at hpos
        linarith [h.trans (negPart_of_nonneg hpos.le)]
      have hb0 : b = 0 := by linarith [h.trans (negPart_of_nonpos hab_le)]
      exact ⟨ha, hb0.le, by rw [hb0, mul_zero]⟩

/-- Rockafellar's augmented Lagrangian equivalence for friction-free contact: for any `γ > 0`,
`-ρTilde ≤ 0 ∧ σn ≤ 0 ∧ σn * ρTilde = 0` holds iff `σn = negPart (σn + γ * ρTilde)`. -/
theorem contact_kuhn_tucker_iff_rockafellar {γ : ℝ} (hγ : 0 < γ) (σn ρTilde : ℝ) :
    (-ρTilde ≤ 0 ∧ σn ≤ 0 ∧ σn * ρTilde = 0) ↔ σn = negPart (σn + γ * ρTilde) := by
  have hiff := kuhn_tucker_iff_negPart_sub σn (-γ * ρTilde)
  rw [show σn - -γ * ρTilde = σn + γ * ρTilde by ring] at hiff
  refine ⟨fun ⟨hρ, hσ, hcomp⟩ ↦ hiff.mp ⟨hσ, by nlinarith, ?_⟩, fun h ↦ ?_⟩
  · linear_combination -γ * hcomp
  · obtain ⟨hσ, hγρ, hcomp⟩ := hiff.mpr h
    have hmul : σn * ρTilde = 0 :=
      (mul_eq_zero.mp (show (-γ) * (σn * ρTilde) = 0 by linarith)).resolve_left
        (neg_ne_zero.mpr hγ.ne')
    exact ⟨by nlinarith, hσ, hmul⟩

/-- Normal-jump form of Rockafellar's contact equivalence with `ρTilde = ρ - jump`. -/
theorem contact_kuhn_tucker_iff_rockafellar_jump {γ : ℝ} (hγ : 0 < γ) (σn ρ jump : ℝ) :
    (-(ρ - jump) ≤ 0 ∧ σn ≤ 0 ∧ σn * (ρ - jump) = 0) ↔
      σn = negPart (σn - γ * (jump - ρ)) := by
  rw [contact_kuhn_tucker_iff_rockafellar hγ σn (ρ - jump),
    show σn + γ * (ρ - jump) = σn - γ * (jump - ρ) by ring]

/-- Componentwise negative-part operator on `EuclideanSpace ℝ (Fin m)`. -/
@[expose]
def vecNegPart {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j ↦ negPart (y.ofLp j))
/-- Definitional unfolding of `vecNegPart`. -/
theorem vecNegPart_def {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    vecNegPart y = WithLp.toLp 2 (fun j ↦ negPart (y.ofLp j)) := rfl
/-- Coordinatewise evaluation of `vecNegPart`. -/
@[simp, grind =] theorem vecNegPart_apply {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    vecNegPart y j = negPart (y j) := rfl
/-- `vecNegPart` maps the zero vector to the zero vector. -/
@[simp, grind =] theorem vecNegPart_zero {m : ℕ} : vecNegPart (0 : EuclideanSpace ℝ (Fin m)) = 0 :=
  by ext j; simp

/-- Euclidean norm contraction `‖vecNegPart y‖ ≤ ‖y‖`. -/
theorem norm_vecNegPart_le {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) : ‖vecNegPart y‖ ≤ ‖y‖ :=
  le_of_sq_le_sq
    (by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_le_sum fun j _ ↦ by
        simp only [vecNegPart_apply, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_negPart_le_abs (y j)) 2)
    (norm_nonneg y)

/-- Euclidean firm nonexpansiveness of `vecNegPart`:
`‖vecNegPart y - vecNegPart z‖ ^ 2 ≤ ⟪vecNegPart y - vecNegPart z, y - z⟫_ℝ`. -/
theorem norm_vecNegPart_sub_sq_le_inner {m : ℕ} (y z : EuclideanSpace ℝ (Fin m)) :
    ‖vecNegPart y - vecNegPart z‖ ^ 2 ≤ inner ℝ (vecNegPart y - vecNegPart z) (y - z) := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [PiLp.sub_apply, vecNegPart_apply, Real.norm_eq_abs, sq_abs, RCLike.inner_apply,
    conj_trivial]
  rw [mul_comm]; exact sq_sub_negPart_le_mul_sub (y j) (z j)

/-- Euclidean nonexpansiveness `‖vecNegPart y - vecNegPart z‖ ≤ ‖y - z‖`. -/
theorem norm_vecNegPart_sub_le {m : ℕ} (y z : EuclideanSpace ℝ (Fin m)) :
    ‖vecNegPart y - vecNegPart z‖ ≤ ‖y - z‖ :=
  le_of_sq_le_sq
    (by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_le_sum fun j _ ↦ by
        simp only [PiLp.sub_apply, vecNegPart_apply, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_negPart_sub_le (y j) (z j)) 2)
    (norm_nonneg _)

/-- `vecNegPart` is `1`-Lipschitz on `EuclideanSpace ℝ (Fin m)`. -/
theorem lipschitzWith_one_vecNegPart {m : ℕ} : LipschitzWith 1 (vecNegPart (m := m)) :=
  LipschitzWith.of_dist_le_mul fun y z ↦ by
    simpa [dist_eq_norm, one_mul] using norm_vecNegPart_sub_le y z

/-- Monotonicity of `vecNegPart` composed with an arbitrary affine map
`B : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m)`. -/
theorem norm_vecNegPart_sub_sq_le_inner_linear {n m : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m))
    (v w : EuclideanSpace ℝ (Fin n)) :
    ‖vecNegPart (B v) - vecNegPart (B w)‖ ^ 2 ≤
      inner ℝ (vecNegPart (B v) - vecNegPart (B w)) (B.linear (v - w)) := by
  have hlin : B.linear (v - w) = B v - B w := by
    simpa only [vsub_eq_sub] using B.linear_apply_vsub v w
  rw [hlin]; exact norm_vecNegPart_sub_sq_le_inner (B v) (B w)

/-! ### 2. Unified Constraint Mode, Kick-Back Inequality, and `L²(μ)` Operator -/

/-- Selector distinguishing hybridized bilateral equality constraints from unilateral frictionless
contact inequality constraints. -/
inductive ConstraintMode : Type
  | equality
  | inequality
  deriving DecidableEq, Repr

/-- Unified scalar constraint operator acting as the identity in `.equality` mode and as `negPart`
in `.inequality` mode. -/
@[expose]
def constraintOp (mode : ConstraintMode) (x : ℝ) : ℝ :=
  match mode with | .equality => x | .inequality => negPart x
/-- Definitional unfolding of `constraintOp`. -/
theorem constraintOp_def (mode : ConstraintMode) (x : ℝ) :
    constraintOp mode x = match mode with | .equality => x | .inequality => negPart x := rfl
/-- In `.equality` mode, `constraintOp` is the identity. -/
@[simp, grind =] theorem constraintOp_equality (x : ℝ) : constraintOp .equality x = x := rfl
/-- In `.inequality` mode, `constraintOp` is `negPart`. -/
@[simp, grind =]
theorem constraintOp_inequality (x : ℝ) : constraintOp .inequality x = negPart x := rfl
/-- `constraintOp` maps `0` to `0` in both constraint modes. -/
@[simp, grind =] theorem constraintOp_zero (mode : ConstraintMode) : constraintOp mode 0 = 0 := by
  cases mode <;> simp

/-- Pointwise modulus contraction `|constraintOp mode x| ≤ |x|`. -/
theorem abs_constraintOp_le_abs (mode : ConstraintMode) (x : ℝ) : |constraintOp mode x| ≤ |x| := by
  cases mode with | equality => exact le_rfl | inequality => exact abs_negPart_le_abs x

/-- Orthogonality identity `constraintOp mode a * a = constraintOp mode a ^ 2` in both modes. -/
theorem constraintOp_mul_self (mode : ConstraintMode) (a : ℝ) :
    constraintOp mode a * a = constraintOp mode a ^ 2 := by
  cases mode with | equality => exact (sq a).symm | inequality => exact negPart_mul_self a

/-- Nonexpansiveness `|constraintOp mode a - constraintOp mode b| ≤ |a - b|` in both modes. -/
theorem abs_constraintOp_sub_le (mode : ConstraintMode) (a b : ℝ) :
    |constraintOp mode a - constraintOp mode b| ≤ |a - b| := by
  cases mode with | equality => exact le_rfl | inequality => exact abs_negPart_sub_le a b

/-- `constraintOp mode` is `1`-Lipschitz on `ℝ` in both modes. -/
theorem lipschitzWith_one_constraintOp (mode : ConstraintMode) :
    LipschitzWith 1 (constraintOp mode) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    simpa [Real.dist_eq, one_mul] using abs_constraintOp_sub_le mode a b
/-- `constraintOp mode` is continuous on `ℝ`. -/
theorem continuous_constraintOp (mode : ConstraintMode) : Continuous (constraintOp mode) :=
  (lipschitzWith_one_constraintOp mode).continuous

/-- Firm nonexpansiveness `(constraintOp mode a - constraintOp mode b) ^ 2 ≤
(constraintOp mode a - constraintOp mode b) * (a - b)` in both modes. -/
theorem sq_sub_constraintOp_le_mul_sub (mode : ConstraintMode) (a b : ℝ) :
    (constraintOp mode a - constraintOp mode b) ^ 2 ≤
      (constraintOp mode a - constraintOp mode b) * (a - b) := by
  cases mode with
  | equality => exact (sq (a - b)).le
  | inequality => exact sq_sub_negPart_le_mul_sub a b

/-- Unified pointwise kick-back inequality valid in both `.equality` and `.inequality` modes
without assuming linearity of `constraintOp`:
`(1 / 2) * (constraintOp mode a - constraintOp mode a₀) ^ 2 - (1 / 2) * constraintOp mode a₀ ^ 2 ≤
constraintOp mode a * (a - a₀)`. -/
theorem half_sq_sub_le_constraintOp_mul_sub (mode : ConstraintMode) (a a₀ : ℝ) :
    (1 / 2 : ℝ) * (constraintOp mode a - constraintOp mode a₀) ^ 2 -
        (1 / 2 : ℝ) * constraintOp mode a₀ ^ 2 ≤
      constraintOp mode a * (a - a₀) := by
  cases mode with
  | equality => simp only [constraintOp_equality]; nlinarith [sq_nonneg a]
  | inequality =>
    simp only [constraintOp_inequality]
    nlinarith [negPart_mul_self a, negPart_mul_le a a₀, sq_nonneg (negPart a)]

/-- Scalar Nitsche normal stress `Σ_{n,i} = σ_n - γ_0 * h_i⁻¹ * (jump - ρ)`. -/
@[expose]
def nitscheNormalStressScalar (γ₀ h σn ρ jump : ℝ) : ℝ := σn - γ₀ * h⁻¹ * (jump - ρ)
/-- Definitional unfolding of `nitscheNormalStressScalar`. -/
theorem nitscheNormalStressScalar_def (γ₀ h σn ρ jump : ℝ) :
    nitscheNormalStressScalar γ₀ h σn ρ jump = σn - γ₀ * h⁻¹ * (jump - ρ) := rfl
/-- Unified Nitsche boundary stress operator `S_i = constraintOp mode Σ_{n,i}`. -/
@[expose]
def nitscheConstraintScalar (mode : ConstraintMode) (γ₀ h σn ρ jump : ℝ) : ℝ :=
  constraintOp mode (nitscheNormalStressScalar γ₀ h σn ρ jump)
/-- Definitional unfolding of `nitscheConstraintScalar`. -/
theorem nitscheConstraintScalar_def (mode : ConstraintMode) (γ₀ h σn ρ jump : ℝ) :
    nitscheConstraintScalar mode γ₀ h σn ρ jump =
      constraintOp mode (nitscheNormalStressScalar γ₀ h σn ρ jump) := rfl

/-- Unified continuously differentiable antiderivative `(1 / 2) * constraintOp mode x ^ 2`. -/
@[expose]
def halfConstraintSq (mode : ConstraintMode) (x : ℝ) : ℝ := (1 / 2 : ℝ) * constraintOp mode x ^ 2
/-- Definitional unfolding of `halfConstraintSq`. -/
theorem halfConstraintSq_def (mode : ConstraintMode) (x : ℝ) :
    halfConstraintSq mode x = (1 / 2 : ℝ) * constraintOp mode x ^ 2 := rfl
/-- In `.equality` mode, `halfConstraintSq` is `(1 / 2) * x ^ 2`. -/
@[simp, grind =]
theorem halfConstraintSq_equality (x : ℝ) : halfConstraintSq .equality x = (1 / 2 : ℝ) * x ^ 2 :=
  rfl
/-- In `.inequality` mode, `halfConstraintSq` equals `halfNegPartSq`. -/
@[simp, grind =]
theorem halfConstraintSq_inequality (x : ℝ) : halfConstraintSq .inequality x = halfNegPartSq x :=
  rfl
/-- `halfConstraintSq` vanishes at `0` in both modes. -/
@[simp, grind =] theorem halfConstraintSq_zero (mode : ConstraintMode) :
    halfConstraintSq mode 0 = 0 := by simp [halfConstraintSq]
/-- `halfConstraintSq` is everywhere nonnegative. -/
theorem halfConstraintSq_nonneg (mode : ConstraintMode) (x : ℝ) : 0 ≤ halfConstraintSq mode x :=
  mul_nonneg (by positivity) (sq_nonneg _)

/-- Pointwise domination `|halfConstraintSq mode x| ≤ (1 / 2) * x ^ 2`. -/
theorem abs_halfConstraintSq_le (mode : ConstraintMode) (x : ℝ) :
    |halfConstraintSq mode x| ≤ (1 / 2 : ℝ) * x ^ 2 := by
  rw [abs_of_nonneg (halfConstraintSq_nonneg mode x), halfConstraintSq]
  have hsq : constraintOp mode x ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs, ← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_constraintOp_le_abs mode x) 2
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

/-- Everywhere differentiability of `halfConstraintSq mode` with derivative `constraintOp mode x`.
-/
theorem hasDerivAt_halfConstraintSq (mode : ConstraintMode) (x : ℝ) :
    HasDerivAt (halfConstraintSq mode) (constraintOp mode x) x := by
  cases mode with
  | equality =>
    change HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) x x
    convert (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ) using 1; ring
  | inequality => exact hasDerivAt_halfNegPartSq x

/-- `halfConstraintSq mode` is continuous on `ℝ`. -/
theorem continuous_halfConstraintSq (mode : ConstraintMode) : Continuous (halfConstraintSq mode) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_halfConstraintSq mode x).continuousAt

section LpConstraintOp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Composing an `Lᵖ(μ)` function with `constraintOp mode` preserves `MemLp` for any measure `μ`. -/
theorem memLp_constraintOp_comp (mode : ConstraintMode) {p : ℝ≥0∞} {f : α → ℝ}
    (hf : MemLp f p μ) : MemLp (fun z ↦ constraintOp mode (f z)) p μ :=
  hf.mono ((continuous_constraintOp mode).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact abs_constraintOp_le_abs mode (f z))

/-- Measure-space lift of `constraintOp mode` to `Lp ℝ 2 μ` for an arbitrary measure `μ`. -/
@[expose]
def lpConstraintOp (mode : ConstraintMode) (f : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (memLp_constraintOp_comp mode (Lp.memLp f)).toLp (fun z ↦ constraintOp mode (f z))
/-- Definitional unfolding of `lpConstraintOp`. -/
theorem lpConstraintOp_def (mode : ConstraintMode) (f : Lp ℝ 2 μ) :
    lpConstraintOp mode f =
      (memLp_constraintOp_comp mode (Lp.memLp f)).toLp (fun z ↦ constraintOp mode (f z)) := rfl
/-- Almost-everywhere pointwise formula for `lpConstraintOp mode f`. -/
theorem coeFn_lpConstraintOp (mode : ConstraintMode) (f : Lp ℝ 2 μ) :
    lpConstraintOp mode f =ᵐ[μ] fun z ↦ constraintOp mode (f z) :=
  (memLp_constraintOp_comp mode (Lp.memLp f)).coeFn_toLp

/-- `lpConstraintOp mode` maps `0` to `0`. -/
@[simp, grind =]
theorem lpConstraintOp_zero (mode : ConstraintMode) : lpConstraintOp mode (0 : Lp ℝ 2 μ) = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpConstraintOp mode (0 : Lp ℝ 2 μ), Lp.coeFn_zero ℝ 2 μ] with z hz hz0
  rw [hz, hz0, Pi.zero_apply, constraintOp_zero]

/-- In `.equality` mode, `lpConstraintOp` is the identity on `Lp ℝ 2 μ`. -/
@[simp, grind =]
theorem lpConstraintOp_equality (f : Lp ℝ 2 μ) : lpConstraintOp .equality f = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpConstraintOp .equality f] with z hz using by simpa using hz

/-- `L²` norm contraction `‖lpConstraintOp mode f‖ ≤ ‖f‖`. -/
theorem norm_lpConstraintOp_le (mode : ConstraintMode) (f : Lp ℝ 2 μ) :
    ‖lpConstraintOp mode f‖ ≤ ‖f‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [coeFn_lpConstraintOp mode f] with z hz
  rw [hz, Real.norm_eq_abs, Real.norm_eq_abs]; exact abs_constraintOp_le_abs mode (f z)

/-- `lpConstraintOp mode` is `1`-Lipschitz in `L²(μ)` norm:
`‖lpConstraintOp mode f - lpConstraintOp mode g‖ ≤ ‖f - g‖`. -/
theorem norm_lpConstraintOp_sub_le (mode : ConstraintMode) (f g : Lp ℝ 2 μ) :
    ‖lpConstraintOp mode f - lpConstraintOp mode g‖ ≤ ‖f - g‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [Lp.coeFn_sub (lpConstraintOp mode f) (lpConstraintOp mode g),
    coeFn_lpConstraintOp mode f, coeFn_lpConstraintOp mode g, Lp.coeFn_sub f g]
    with z hsub₁ hf hg hsub₂
  rw [hsub₁, Pi.sub_apply, hf, hg, hsub₂, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs]
  exact abs_constraintOp_sub_le mode (f z) (g z)

/-- `lpConstraintOp mode` satisfies `LipschitzWith 1` on `Lp ℝ 2 μ`. -/
theorem lipschitzWith_one_lpConstraintOp (mode : ConstraintMode) :
    LipschitzWith 1 (lpConstraintOp (μ := μ) mode) :=
  LipschitzWith.of_dist_le_mul fun f g ↦ by
    simpa [dist_eq_norm, one_mul] using norm_lpConstraintOp_sub_le mode f g
/-- `lpConstraintOp mode` is continuous on `Lp ℝ 2 μ`. -/
theorem continuous_lpConstraintOp (mode : ConstraintMode) :
    Continuous (lpConstraintOp (μ := μ) mode) :=
  (lipschitzWith_one_lpConstraintOp mode).continuous

/-- `L²(μ)` orthogonality identity `⟪lpConstraintOp mode f, f⟫_ℝ = ‖lpConstraintOp mode f‖ ^ 2`. -/
theorem inner_lpConstraintOp_self (mode : ConstraintMode) (f : Lp ℝ 2 μ) :
    inner ℝ (lpConstraintOp mode f) f = ‖lpConstraintOp mode f‖ ^ 2 := by
  rw [L2.inner_def, ← Lp.integral_norm_sq_eq_norm_sq (lpConstraintOp mode f)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lpConstraintOp mode f] with z hz
  simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, hz]
  rw [mul_comm]; exact constraintOp_mul_self mode (f z)

/-- Firm nonexpansiveness / monotonicity of `lpConstraintOp mode` on `Lp ℝ 2 μ`:
`‖lpConstraintOp mode f - lpConstraintOp mode g‖ ^ 2 ≤
⟪lpConstraintOp mode f - lpConstraintOp mode g, f - g⟫_ℝ`. -/
theorem norm_lpConstraintOp_sub_sq_le_inner (mode : ConstraintMode) (f g : Lp ℝ 2 μ) :
    ‖lpConstraintOp mode f - lpConstraintOp mode g‖ ^ 2 ≤
      inner ℝ (lpConstraintOp mode f - lpConstraintOp mode g) (f - g) := by
  set diffOp := lpConstraintOp mode f - lpConstraintOp mode g
  rw [← Lp.integral_norm_sq_eq_norm_sq diffOp, L2.inner_def]
  refine integral_mono_ae (Lp.memLp diffOp).norm.integrable_sq
    (L2.integrable_inner (𝕜 := ℝ) diffOp (f - g)) ?_
  filter_upwards [Lp.coeFn_sub (lpConstraintOp mode f) (lpConstraintOp mode g),
    coeFn_lpConstraintOp mode f, coeFn_lpConstraintOp mode g, Lp.coeFn_sub f g]
    with z hsub₁ hf hg hsub₂
  change ‖diffOp z‖ ^ 2 ≤ inner ℝ (diffOp z) ((f - g) z)
  rw [hsub₁, Pi.sub_apply, hf, hg, hsub₂, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [mul_comm]; exact sq_sub_constraintOp_le_mul_sub mode (f z) (g z)

/-- Monotonicity of `lpConstraintOp mode` composed with any real affine map `B : V →ᵃ[ℝ] Lp ℝ 2 μ`.
-/
theorem norm_lpConstraintOp_sub_sq_le_inner_linear {V : Type*} [AddCommGroup V] [Module ℝ V]
    (mode : ConstraintMode) (B : V →ᵃ[ℝ] Lp ℝ 2 μ) (v w : V) :
    ‖lpConstraintOp mode (B v) - lpConstraintOp mode (B w)‖ ^ 2 ≤
      inner ℝ (lpConstraintOp mode (B v) - lpConstraintOp mode (B w)) (B.linear (v - w)) := by
  have hlin : B.linear (v - w) = B v - B w := by
    simpa only [vsub_eq_sub] using B.linear_apply_vsub v w
  rw [hlin]; exact norm_lpConstraintOp_sub_sq_le_inner mode (B v) (B w)

/-- Measure-space kick-back inequality on `Lp ℝ 2 μ`:
`(1 / 2) * ‖lpConstraintOp mode f - lpConstraintOp mode f₀‖ ^ 2 -
(1 / 2) * ‖lpConstraintOp mode f₀‖ ^ 2 ≤ ⟪lpConstraintOp mode f, f - f₀⟫_ℝ`. -/
theorem half_norm_sub_sq_le_inner_lpConstraintOp (mode : ConstraintMode) (f f₀ : Lp ℝ 2 μ) :
    (1 / 2 : ℝ) * ‖lpConstraintOp mode f - lpConstraintOp mode f₀‖ ^ 2 -
        (1 / 2 : ℝ) * ‖lpConstraintOp mode f₀‖ ^ 2 ≤
      inner ℝ (lpConstraintOp mode f) (f - f₀) := by
  set diffOp := lpConstraintOp mode f - lpConstraintOp mode f₀
  set zOp := lpConstraintOp mode f₀
  have hint₁ : Integrable (fun z ↦ ‖diffOp z‖ ^ 2) μ := (Lp.memLp diffOp).norm.integrable_sq
  have hint₂ : Integrable (fun z ↦ ‖zOp z‖ ^ 2) μ := (Lp.memLp zOp).norm.integrable_sq
  rw [← Lp.integral_norm_sq_eq_norm_sq diffOp, ← Lp.integral_norm_sq_eq_norm_sq zOp,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hint₁.const_mul (1 / 2 : ℝ)) (hint₂.const_mul (1 / 2 : ℝ)), L2.inner_def]
  refine integral_mono_ae
    ((hint₁.const_mul (1 / 2 : ℝ)).sub (hint₂.const_mul (1 / 2 : ℝ)))
    (L2.integrable_inner (𝕜 := ℝ) (lpConstraintOp mode f) (f - f₀)) ?_
  filter_upwards [Lp.coeFn_sub (lpConstraintOp mode f) (lpConstraintOp mode f₀),
    coeFn_lpConstraintOp mode f, coeFn_lpConstraintOp mode f₀, Lp.coeFn_sub f f₀]
    with z hsub₁ hf hf₀ hsub₂
  change (1 / 2 : ℝ) * ‖diffOp z‖ ^ 2 - (1 / 2 : ℝ) * ‖zOp z‖ ^ 2 ≤
    inner ℝ (lpConstraintOp mode f z) ((f - f₀) z)
  rw [hsub₁, Pi.sub_apply, hf, hf₀, hsub₂, Pi.sub_apply, Real.norm_eq_abs, sq_abs,
    Real.norm_eq_abs, sq_abs]
  simp only [RCLike.inner_apply, conj_trivial]
  nlinarith [half_sq_sub_le_constraintOp_mul_sub mode (f z) (f₀ z)]

/-- Dominated line derivative of the quadratic `L²(μ)` constraint penalty:
`t ↦ (1 / 2) * ‖lpConstraintOp mode (f + t • g)‖ ^ 2` has derivative
`⟪lpConstraintOp mode (f + t₀ • g), g⟫_ℝ` at every `t₀ : ℝ`. -/
theorem hasDerivAt_half_norm_lpConstraintOp_sq (mode : ConstraintMode) (f g : Lp ℝ 2 μ)
    (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖lpConstraintOp mode (f + t • g)‖ ^ 2)
      (inner ℝ (lpConstraintOp mode (f + t₀ • g)) g) t₀ := by
  let F : ℝ → α → ℝ := fun t z ↦ halfConstraintSq mode (f z + t * g z)
  let F' : ℝ → α → ℝ := fun t z ↦ constraintOp mode (f z + t * g z) * g z
  let bound : α → ℝ := fun z ↦ ‖f z‖ * ‖g z‖ + (|t₀| + 1) * ‖g z‖ ^ 2
  have hfun : (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖lpConstraintOp mode (f + t • g)‖ ^ 2) =
      fun t : ℝ ↦ ∫ z, F t z ∂μ := by
    ext t
    rw [← Lp.integral_norm_sq_eq_norm_sq (lpConstraintOp mode (f + t • g)), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_lpConstraintOp mode (f + t • g), Lp.coeFn_add f (t • g),
      Lp.coeFn_smul t g] with z h1 h2 h3
    rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]; rfl
  have hinner : inner ℝ (lpConstraintOp mode (f + t₀ • g)) g = ∫ z, F' t₀ z ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_lpConstraintOp mode (f + t₀ • g), Lp.coeFn_add f (t₀ • g),
      Lp.coeFn_smul t₀ g] with z h1 h2 h3
    simp only [F', RCLike.inner_apply, conj_trivial, h1, h2, Pi.add_apply, h3, Pi.smul_apply,
      smul_eq_mul]; ring
  have hlin_meas : ∀ t : ℝ, AEStronglyMeasurable (fun z ↦ f z + t * g z) μ := fun t ↦
    (Lp.aestronglyMeasurable f).add ((Lp.aestronglyMeasurable g).const_smul t)
  have hf_norm : MemLp (fun z ↦ ‖f z‖) 2 μ := (Lp.memLp f).norm
  have hg_norm : MemLp (fun z ↦ ‖g z‖) 2 μ := (Lp.memLp g).norm
  have hfg_int : Integrable (fun z ↦ ‖f z‖ * ‖g z‖) μ := by
    simpa [RCLike.inner_apply, conj_trivial, mul_comm] using
      hf_norm.integrable_inner (𝕜 := ℝ) hg_norm
  have hg2_int : Integrable (fun z ↦ ‖g z‖ ^ 2) μ := by simpa using hg_norm.integrable_sq
  have hbound_int : Integrable bound μ := hfg_int.add (hg2_int.const_mul (|t₀| + 1))
  have hFt₀_int : Integrable (F t₀) μ := by
    have hmem : MemLp (fun z ↦ f z + t₀ * g z) 2 μ :=
      (Lp.memLp f).add ((Lp.memLp g).const_smul t₀)
    refine (hmem.norm.integrable_sq.const_mul (1 / 2 : ℝ)).mono'
      ((continuous_halfConstraintSq mode).comp_aestronglyMeasurable (hlin_meas t₀)) ?_
    exact Eventually.of_forall fun z ↦ by
      simpa [F, Real.norm_eq_abs, sq_abs] using abs_halfConstraintSq_le mode (f z + t₀ * g z)
  rw [hfun, hinner]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := ball t₀ 1) (bound := bound) (ball_mem_nhds t₀ zero_lt_one)
    (Eventually.of_forall fun t ↦
      (continuous_halfConstraintSq mode).comp_aestronglyMeasurable (hlin_meas t))
    hFt₀_int
    (((continuous_constraintOp mode).comp_aestronglyMeasurable (hlin_meas t₀)).mul
      (Lp.aestronglyMeasurable g))
    ?_ hbound_int ?_).2
  · refine Eventually.of_forall fun z t ht ↦ ?_
    have ht_abs : |t| ≤ |t₀| + 1 := by
      have hdist : |t - t₀| < 1 := by simpa [Real.dist_eq] using mem_ball.mp ht
      linarith [abs_sub_abs_le_abs_sub t t₀]
    calc
      ‖F' t z‖ = |constraintOp mode (f z + t * g z)| * |g z| := by simp [F', Real.norm_eq_abs]
      _ ≤ |f z + t * g z| * |g z| :=
        mul_le_mul_of_nonneg_right (abs_constraintOp_le_abs mode _) (abs_nonneg _)
      _ ≤ (|f z| + |t| * |g z|) * |g z| :=
        mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans_eq (by rw [abs_mul])) (abs_nonneg _)
      _ ≤ (|f z| + (|t₀| + 1) * |g z|) * |g z| := by gcongr
      _ = bound z := by simp only [bound, Real.norm_eq_abs]; ring
  · refine Eventually.of_forall fun z t _ ↦ ?_
    have hinner_deriv : HasDerivAt (fun r : ℝ ↦ f z + r * g z) (g z) t := by
      have h1 := ((hasDerivAt_id t).mul_const (g z)).const_add (f z); rwa [one_mul] at h1
    change HasDerivAt ((halfConstraintSq mode) ∘ fun r : ℝ ↦ f z + r * g z)
      (constraintOp mode (f z + t * g z) * g z) t
    exact HasDerivAt.comp t (hasDerivAt_halfConstraintSq mode (f z + t * g z)) hinner_deriv

end LpConstraintOp

/-! ### 3. Hooke Constitutive Law, Weak Elasticity Forms, and Contact Gap Kinematics -/

section ElasticityAndContact

variable {d : ℕ}

/-- Matrix symmetric strain operator `ε(G) = (1 / 2) • (G + Gᵀ)`. -/
@[expose]
def symmStrainMat (G : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (G + G.transpose)
/-- Definitional unfolding of `symmStrainMat`. -/
theorem symmStrainMat_def (G : Matrix (Fin d) (Fin d) ℝ) :
    symmStrainMat G = (1 / 2 : ℝ) • (G + G.transpose) := rfl
/-- Entrywise formula for `symmStrainMat`. -/
@[simp, grind =] theorem symmStrainMat_apply (G : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    symmStrainMat G i j = (1 / 2 : ℝ) * (G i j + G j i) := rfl
/-- `symmStrainMat` maps the zero matrix to `0`. -/
@[simp, grind =] theorem symmStrainMat_zero : symmStrainMat (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  ext i j; simp
/-- `symmStrainMat` is additive. -/
theorem symmStrainMat_add (G₁ G₂ : Matrix (Fin d) (Fin d) ℝ) :
    symmStrainMat (G₁ + G₂) = symmStrainMat G₁ + symmStrainMat G₂ := by
  ext i j; simp [symmStrainMat_apply]; ring
/-- `symmStrainMat` commutes with scalar multiplication. -/
theorem symmStrainMat_smul (c : ℝ) (G : Matrix (Fin d) (Fin d) ℝ) :
    symmStrainMat (c • G) = c • symmStrainMat G := by ext i j; simp [symmStrainMat_apply]; ring
/-- Every matrix produced by `symmStrainMat` is symmetric. -/
theorem isSymm_symmStrainMat (G : Matrix (Fin d) (Fin d) ℝ) : (symmStrainMat G).IsSymm := by
  ext i j; simp [symmStrainMat_apply, add_comm]
/-- `symmStrainMat` fixes symmetric matrices. -/
theorem symmStrainMat_eq_self_of_isSymm {E : Matrix (Fin d) (Fin d) ℝ} (hE : E.IsSymm) :
    symmStrainMat E = E := by
  ext i j; have hij : E j i = E i j := congrFun (congrFun hE i) j
  simp [symmStrainMat_apply, hij]; ring

/-- `symmStrainMat` preserves the matrix trace. -/
@[simp, grind =] theorem trace_symmStrainMat (G : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace (symmStrainMat G) = Matrix.trace G := by
  simp only [Matrix.trace, Matrix.diag, symmStrainMat_apply, ← Finset.mul_sum]
  have hsum : (∑ i : Fin d, (G i i + G i i)) = 2 * ∑ i : Fin d, G i i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (two_mul (G i i)).symm
  rw [hsum]; ring

/-- Isotropic Hooke--Lamé stress tensor `σ(ε) = λ tr(ε) I + 2 μ ε` on `d × d` matrices. -/
@[expose]
def hookeStressMat (lam μ : ℝ) (eps : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  lam • Matrix.trace eps • (1 : Matrix (Fin d) (Fin d) ℝ) + (2 * μ) • eps
/-- Definitional unfolding of `hookeStressMat`. -/
theorem hookeStressMat_def (lam μ : ℝ) (eps : Matrix (Fin d) (Fin d) ℝ) :
    hookeStressMat lam μ eps =
      lam • Matrix.trace eps • (1 : Matrix (Fin d) (Fin d) ℝ) + (2 * μ) • eps := rfl
/-- Entrywise formula for `hookeStressMat`. -/
@[simp, grind =] theorem hookeStressMat_apply (lam μ : ℝ) (eps : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) : hookeStressMat lam μ eps i j =
      lam * Matrix.trace eps * (1 : Matrix (Fin d) (Fin d) ℝ) i j + 2 * μ * eps i j := by
  simp [hookeStressMat, mul_assoc]
/-- `hookeStressMat` maps `0` to `0`. -/
@[simp, grind =] theorem hookeStressMat_zero (lam μ : ℝ) :
    hookeStressMat lam μ (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by ext i j; simp
/-- `hookeStressMat` is additive in the strain tensor. -/
theorem hookeStressMat_add (lam μ : ℝ) (E₁ E₂ : Matrix (Fin d) (Fin d) ℝ) :
    hookeStressMat lam μ (E₁ + E₂) = hookeStressMat lam μ E₁ + hookeStressMat lam μ E₂ := by
  ext i j; simp [hookeStressMat_apply, Matrix.trace_add]; ring
/-- `hookeStressMat` is homogeneous in the strain tensor. -/
theorem hookeStressMat_smul (lam μ c : ℝ) (E : Matrix (Fin d) (Fin d) ℝ) :
    hookeStressMat lam μ (c • E) = c • hookeStressMat lam μ E := by
  ext i j; simp [hookeStressMat_apply, Matrix.trace_smul]; ring

/-- `hookeStressMat` preserves matrix symmetry. -/
theorem isSymm_hookeStressMat (lam μ : ℝ) {E : Matrix (Fin d) (Fin d) ℝ} (hE : E.IsSymm) :
    (hookeStressMat lam μ E).IsSymm := by
  ext i j
  have hij : E j i = E i j := congrFun (congrFun hE i) j
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) j i = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
    simp [Matrix.one_apply, eq_comm]
  simp [hookeStressMat_apply, hij, h1]

/-- Matrix trace of `hookeStressMat`: `tr(σ(ε)) = (d * λ + 2 * μ) * tr(ε)`. -/
theorem trace_hookeStressMat (lam μ : ℝ) (E : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace (hookeStressMat lam μ E) = ((d : ℝ) * lam + 2 * μ) * Matrix.trace E := by
  simp only [hookeStressMat, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul]; ring

/-- Exact Frobenius inner-product decomposition for `hookeStressMat`:
`∑ i, ∑ j, σ(E₁)_{ij} * (E₂)_{ij} = λ * tr(E₁) * tr(E₂) + 2 * μ * ∑ i, ∑ j, (E₁)_{ij} * (E₂)_{ij}`.
-/
theorem sum_hookeStressMat_mul (lam μ : ℝ) (E₁ E₂ : Matrix (Fin d) (Fin d) ℝ) :
    (∑ i : Fin d, ∑ j : Fin d, hookeStressMat lam μ E₁ i j * E₂ i j) =
      lam * Matrix.trace E₁ * Matrix.trace E₂ +
        2 * μ * ∑ i : Fin d, ∑ j : Fin d, E₁ i j * E₂ i j := by
  have hterm : ∀ i j : Fin d, hookeStressMat lam μ E₁ i j * E₂ i j =
      lam * Matrix.trace E₁ * ((1 : Matrix (Fin d) (Fin d) ℝ) i j * E₂ i j) +
        2 * μ * (E₁ i j * E₂ i j) := fun i j ↦ by rw [hookeStressMat_apply]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdiag : (∑ x : Fin d, ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) x j * E₂ x j) =
      Matrix.trace E₂ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : ∀ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j * E₂ i j =
        if i = j then E₂ i j else 0 := fun j ↦ by by_cases h : i = j <;> simp [Matrix.one_apply, h]
    simp_rw [hij]; simp
  rw [hdiag]

/-- Symmetry of the Frobenius pairing induced by `hookeStressMat`. -/
theorem sum_hookeStressMat_mul_comm (lam μ : ℝ) (E₁ E₂ : Matrix (Fin d) (Fin d) ℝ) :
    (∑ i : Fin d, ∑ j : Fin d, hookeStressMat lam μ E₁ i j * E₂ i j) =
      ∑ i : Fin d, ∑ j : Fin d, E₁ i j * hookeStressMat lam μ E₂ i j := by
  have hswap : (∑ i : Fin d, ∑ j : Fin d, E₁ i j * hookeStressMat lam μ E₂ i j) =
      ∑ i : Fin d, ∑ j : Fin d, hookeStressMat lam μ E₂ i j * E₁ i j :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hswap, sum_hookeStressMat_mul, sum_hookeStressMat_mul]
  have hcomm : (∑ i : Fin d, ∑ j : Fin d, E₂ i j * E₁ i j) =
      ∑ i : Fin d, ∑ j : Fin d, E₁ i j * E₂ i j :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm]; ring

/-- Normal traction vector `σ_n(G) = σ(ε(G)) n` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def normalTractionVec (lam μ : ℝ) (n : EuclideanSpace ℝ (Fin d))
    (G : Matrix (Fin d) (Fin d) ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((hookeStressMat lam μ (symmStrainMat G)).mulVec n.ofLp)
/-- Definitional unfolding of `normalTractionVec`. -/
theorem normalTractionVec_def (lam μ : ℝ) (n : EuclideanSpace ℝ (Fin d))
    (G : Matrix (Fin d) (Fin d) ℝ) :
    normalTractionVec lam μ n G =
      WithLp.toLp 2 ((hookeStressMat lam μ (symmStrainMat G)).mulVec n.ofLp) := rfl
/-- Coordinatewise formula for `normalTractionVec`. -/
@[simp, grind =] theorem normalTractionVec_apply (lam μ : ℝ) (n : EuclideanSpace ℝ (Fin d))
    (G : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    normalTractionVec lam μ n G i =
      ((hookeStressMat lam μ (symmStrainMat G)).mulVec n.ofLp) i := rfl
/-- `normalTractionVec` vanishes at zero displacement gradient. -/
@[simp, grind =] theorem normalTractionVec_zero_right (lam μ : ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    normalTractionVec lam μ n 0 = 0 := by ext i; simp [normalTractionVec]
/-- `normalTractionVec` is additive in the displacement gradient `G`. -/
theorem normalTractionVec_add (lam μ : ℝ) (n : EuclideanSpace ℝ (Fin d))
    (G₁ G₂ : Matrix (Fin d) (Fin d) ℝ) :
    normalTractionVec lam μ n (G₁ + G₂) =
      normalTractionVec lam μ n G₁ + normalTractionVec lam μ n G₂ := by
  ext i; simp [normalTractionVec, symmStrainMat_add, hookeStressMat_add, Matrix.add_mulVec]
/-- `normalTractionVec` commutes with scalar multiplication in `G`. -/
theorem normalTractionVec_smul (lam μ c : ℝ) (n : EuclideanSpace ℝ (Fin d))
    (G : Matrix (Fin d) (Fin d) ℝ) :
    normalTractionVec lam μ n (c • G) = c • normalTractionVec lam μ n G := by
  ext i; simp [normalTractionVec, symmStrainMat_smul, hookeStressMat_smul, Matrix.smul_mulVec]

/-- Scalar normal surface stress `σ_n = ⟪n, σ(ε(G)) n⟫_ℝ`. -/
@[expose]
def scalarNormalStress (lam μ : ℝ) (n : EuclideanSpace ℝ (Fin d))
    (G : Matrix (Fin d) (Fin d) ℝ) : ℝ := inner ℝ n (normalTractionVec lam μ n G)
/-- Definitional unfolding of `scalarNormalStress`. -/
theorem scalarNormalStress_def (lam μ : ℝ) (n : EuclideanSpace ℝ (Fin d))
    (G : Matrix (Fin d) (Fin d) ℝ) :
    scalarNormalStress lam μ n G = inner ℝ n (normalTractionVec lam μ n G) := rfl
/-- `scalarNormalStress` vanishes at zero displacement gradient. -/
@[simp, grind =] theorem scalarNormalStress_zero_right (lam μ : ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    scalarNormalStress lam μ n 0 = 0 := by simp [scalarNormalStress]
/-- `scalarNormalStress` is additive in the displacement gradient `G`. -/
theorem scalarNormalStress_add (lam μ : ℝ) (n : EuclideanSpace ℝ (Fin d))
    (G₁ G₂ : Matrix (Fin d) (Fin d) ℝ) :
    scalarNormalStress lam μ n (G₁ + G₂) =
      scalarNormalStress lam μ n G₁ + scalarNormalStress lam μ n G₂ := by
  rw [scalarNormalStress, normalTractionVec_add, inner_add_right]; rfl
/-- `scalarNormalStress` commutes with scalar multiplication in `G`. -/
theorem scalarNormalStress_smul (lam μ c : ℝ) (n : EuclideanSpace ℝ (Fin d))
    (G : Matrix (Fin d) (Fin d) ℝ) :
    scalarNormalStress lam μ n (c • G) = c * scalarNormalStress lam μ n G := by
  rw [scalarNormalStress, normalTractionVec_smul, real_inner_smul_right]; rfl

/-- Explicit quadratic expansion of `scalarNormalStress`:
`scalarNormalStress lam μ n G = lam * tr(G) * ‖n‖ ^ 2 + 2 * μ * ∑ i, ∑ j, n i * ε(G)_{ij} * n j`.
-/
theorem scalarNormalStress_eq_quadratic (lam μ : ℝ) (n : EuclideanSpace ℝ (Fin d))
    (G : Matrix (Fin d) (Fin d) ℝ) :
    scalarNormalStress lam μ n G =
      lam * Matrix.trace G * ‖n‖ ^ 2 +
        2 * μ * ∑ i : Fin d, ∑ j : Fin d, n i * symmStrainMat G i j * n j := by
  rw [scalarNormalStress, PiLp.inner_apply, PiLp.norm_sq_eq_of_L2]
  have hrow : ∀ i : Fin d,
      inner ℝ (n i) (normalTractionVec lam μ n G i) =
        lam * Matrix.trace G * ‖n i‖ ^ 2 +
          2 * μ * ∑ j : Fin d, n i * symmStrainMat G i j * n j := fun i ↦ by
    simp only [normalTractionVec_apply, Matrix.mulVec, dotProduct, hookeStressMat_apply,
      trace_symmStrainMat, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    have hsum : (∑ j : Fin d, (lam * Matrix.trace G * (1 : Matrix (Fin d) (Fin d) ℝ) i j +
          2 * μ * symmStrainMat G i j) * n.ofLp j) =
        lam * Matrix.trace G * n i + 2 * μ * ∑ j : Fin d, symmStrainMat G i j * n j := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      have h1 : (∑ j : Fin d, lam * Matrix.trace G * (1 : Matrix (Fin d) (Fin d) ℝ) i j *
            n.ofLp j) = lam * Matrix.trace G * n i := by
        have hij : ∀ j : Fin d,
            lam * Matrix.trace G * (1 : Matrix (Fin d) (Fin d) ℝ) i j * n.ofLp j =
              if i = j then lam * Matrix.trace G * n j else 0 := fun j ↦ by
          by_cases h : i = j <;> simp [Matrix.one_apply, h]
        simp_rw [hij]; simp
      have h2 : (∑ j : Fin d, 2 * μ * symmStrainMat G i j * n.ofLp j) =
          2 * μ * ∑ j : Fin d, symmStrainMat G i j * n j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
      rw [h1, h2]
    rw [hsum, add_mul]
    congr 1
    · ring
    · simp_rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by change _ = 2 * μ * (n.ofLp i * _ * n.ofLp j); ring
  simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum]

section WeakForms

variable {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private theorem lp_coeFn_finset_sum {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {ν : Measure α} (s : Finset ι) (F : ι → Lp E 2 ν) :
    (∑ i ∈ s, F i : Lp E 2 ν) =ᵐ[ν] fun x ↦ ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero E 2 ν] with x hx
    simpa using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ s, F i), ih] with x hadd hih
    rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]

private theorem integrable_and_integral_finset_sum {ι α : Type*} [MeasurableSpace α]
    {ν : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) ν ∧
      (∫ x, (∑ i ∈ s, f i x) ∂ν) = ∑ i ∈ s, ∫ x, f i x ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hInt, hEq⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have haInt := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    exact ⟨haInt.add hInt, (integral_add haInt hInt).trans (by rw [hEq])⟩

/-- Weak isotropic elastic body bilinear form `a_i(v, w) = (σ_i(v), ε(w))_{Ω_i}` on
`TauCeti.PDE.SobolevH1Vec Ω` with Lamé parameters `(lam, μ)`. -/
@[expose]
def elasticBodyBilinearForm (lam μ : ℝ) :
    TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] ℝ :=
  TauCeti.PDE.isotropicElasticBilin μ lam
/-- Definitional bridge from `elasticBodyBilinearForm` to `TauCeti.PDE.isotropicElasticBilin`. -/
theorem elasticBodyBilinearForm_def (lam μ : ℝ) :
    elasticBodyBilinearForm (Ω := Ω) lam μ = TauCeti.PDE.isotropicElasticBilin μ lam := rfl
/-- Evaluation of `elasticBodyBilinearForm` in terms of `sobolevSymmStrainL` and `sobolevDivL`. -/
@[simp, grind =]
theorem elasticBodyBilinearForm_apply (lam μ : ℝ) (u v : TauCeti.PDE.SobolevH1Vec Ω) :
    elasticBodyBilinearForm lam μ u v =
      2 * μ * ⟪TauCeti.PDE.sobolevSymmStrainL u, TauCeti.PDE.sobolevSymmStrainL v⟫_ℝ +
        lam * ⟪TauCeti.PDE.sobolevDivL u, TauCeti.PDE.sobolevDivL v⟫_ℝ :=
  TauCeti.PDE.isotropicElasticBilin_apply μ lam u v
/-- `elasticBodyBilinearForm` is symmetric. -/
theorem elasticBodyBilinearForm_symm (lam μ : ℝ) (u v : TauCeti.PDE.SobolevH1Vec Ω) :
    elasticBodyBilinearForm lam μ u v = elasticBodyBilinearForm lam μ v u :=
  TauCeti.PDE.isotropicElasticBilin_symm μ lam u v

/-- Thermodynamic strain coercivity of `elasticBodyBilinearForm` when `0 < μ` and
`0 < 2 * μ + d * lam`. -/
theorem elasticBodyBilinearForm_strain_coercive {lam μ : ℝ} (hμ : 0 < μ)
    (hbulk : 0 < 2 * μ + (d : ℝ) * lam) (u : TauCeti.PDE.SobolevH1Vec Ω) :
    min (2 * μ) (2 * μ + (d : ℝ) * lam) * ‖TauCeti.PDE.sobolevSymmStrainL u‖ ^ 2 ≤
      elasticBodyBilinearForm lam μ u u :=
  (TauCeti.PDE.isotropicElasticBilin_strain_coercive hμ hbulk).2 u

/-- Pointwise matrix representative `ε(u)(x)` of `TauCeti.PDE.sobolevSymmStrainL u` at `x`. -/
@[expose]
def sobolevStrainMat (u : TauCeti.PDE.SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦ (TauCeti.PDE.sobolevSymmStrainL u i j : EuclideanSpace ℝ (Fin d) → ℝ) x
/-- Entrywise evaluation of `sobolevStrainMat`. -/
@[simp, grind =]
theorem sobolevStrainMat_apply (u : TauCeti.PDE.SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) : sobolevStrainMat u x i j =
      (TauCeti.PDE.sobolevSymmStrainL u i j : EuclideanSpace ℝ (Fin d) → ℝ) x := rfl

/-- Exact integral Hooke stress representation of `elasticBodyBilinearForm`:
`elasticBodyBilinearForm lam μ u v` equals the Bochner integral over `Ω` of the Frobenius inner
product between `hookeStressMat lam μ (sobolevStrainMat u x)` and `sobolevStrainMat v x`. -/
theorem elasticBodyBilinearForm_eq_integral_hookeStressMat (lam μ : ℝ)
    (u v : TauCeti.PDE.SobolevH1Vec Ω) :
    elasticBodyBilinearForm lam μ u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ i : Fin d, ∑ j : Fin d,
          hookeStressMat lam μ (sobolevStrainMat u x) i j * sobolevStrainMat v x i j := by
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hdiv_ae (w : TauCeti.PDE.SobolevH1Vec Ω) :
      (TauCeti.PDE.sobolevDivL w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[ν]
        fun x ↦ Matrix.trace (sobolevStrainMat w x) := by
    have hdiag : TauCeti.PDE.sobolevDivL w =
        ∑ i : Fin d, TauCeti.PDE.sobolevSymmStrainL w i i := by
      simp only [TauCeti.PDE.sobolevDivL_apply, TauCeti.PDE.sobolevSymmStrainL_diag]
    rw [hdiag]
    filter_upwards [lp_coeFn_finset_sum Finset.univ
      (fun i : Fin d ↦ TauCeti.PDE.sobolevSymmStrainL w i i)] with x hx
    rw [hx]; rfl
  have hdiv_inner : ⟪TauCeti.PDE.sobolevDivL u, TauCeti.PDE.sobolevDivL v⟫_ℝ =
      ∫ x, Matrix.trace (sobolevStrainMat u x) * Matrix.trace (sobolevStrainMat v x) ∂ν := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hdiv_ae u, hdiv_ae v] with x hux hvx
    simp only [RCLike.inner_apply, conj_trivial, hux, hvx]; ring
  have hstrain_int (i j : Fin d) :
      Integrable (fun x ↦ sobolevStrainMat u x i j * sobolevStrainMat v x i j) ν := by
    have hint := L2.integrable_inner (𝕜 := ℝ)
      (TauCeti.PDE.sobolevSymmStrainL u i j) (TauCeti.PDE.sobolevSymmStrainL v i j)
    exact hint.congr (Eventually.of_forall fun x ↦ by
      simp only [RCLike.inner_apply, conj_trivial, sobolevStrainMat_apply]; ring)
  have hrow_int (i : Fin d) :
      Integrable (fun x ↦ ∑ j : Fin d, sobolevStrainMat u x i j * sobolevStrainMat v x i j) ν :=
    (integrable_and_integral_finset_sum Finset.univ fun j _ ↦ hstrain_int i j).1
  have hstrain_inner :
      ⟪TauCeti.PDE.sobolevSymmStrainL u, TauCeti.PDE.sobolevSymmStrainL v⟫_ℝ =
        ∫ x, (∑ i : Fin d, ∑ j : Fin d,
          sobolevStrainMat u x i j * sobolevStrainMat v x i j) ∂ν := by
    rw [PiLp.inner_apply]
    have h1 : ∀ i : Fin d,
        ⟪TauCeti.PDE.sobolevSymmStrainL u i, TauCeti.PDE.sobolevSymmStrainL v i⟫_ℝ =
          ∫ x, (∑ j : Fin d, sobolevStrainMat u x i j * sobolevStrainMat v x i j) ∂ν := fun i ↦ by
      rw [PiLp.inner_apply,
        (integrable_and_integral_finset_sum Finset.univ fun j _ ↦ hstrain_int i j).2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [RCLike.inner_apply, conj_trivial, sobolevStrainMat_apply]; ring
    simp_rw [h1, ← (integrable_and_integral_finset_sum Finset.univ fun i _ ↦ hrow_int i).2]
  have hdiv_int :
      Integrable (fun x ↦ Matrix.trace (sobolevStrainMat u x) *
        Matrix.trace (sobolevStrainMat v x)) ν :=
    (L2.integrable_inner (𝕜 := ℝ) (TauCeti.PDE.sobolevDivL u) (TauCeti.PDE.sobolevDivL v)).congr
      (by
        filter_upwards [hdiv_ae u, hdiv_ae v] with x hux hvx
        simp only [RCLike.inner_apply, conj_trivial, hux, hvx]; ring)
  have hsum_int : Integrable (fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
      sobolevStrainMat u x i j * sobolevStrainMat v x i j) ν :=
    (integrable_and_integral_finset_sum Finset.univ fun i _ ↦ hrow_int i).1
  rw [elasticBodyBilinearForm_apply, hstrain_inner, hdiv_inner, ← integral_const_mul,
    ← integral_const_mul, ← integral_add (hsum_int.const_mul (2 * μ)) (hdiv_int.const_mul lam)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hfrob := sum_hookeStressMat_mul lam μ (sobolevStrainMat u x) (sobolevStrainMat v x)
  change 2 * μ * (∑ i : Fin d, ∑ j : Fin d, sobolevStrainMat u x i j * sobolevStrainMat v x i j) +
      lam * (Matrix.trace (sobolevStrainMat u x) * Matrix.trace (sobolevStrainMat v x)) =
    ∑ i : Fin d, ∑ j : Fin d,
      hookeStressMat lam μ (sobolevStrainMat u x) i j * sobolevStrainMat v x i j
  linarith

/-- Continuous linear map placing a scalar in coordinate `i` of `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def euclidSingleCLM (i : Fin d) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ WithLp.toLp 2 (fun j ↦ if j = i then y else 0)
      map_add' := fun y₁ y₂ ↦ PiLp.ext fun j ↦ by by_cases hj : j = i <;> simp [hj]
      map_smul' := fun c y ↦ PiLp.ext fun j ↦ by by_cases hj : j = i <;> simp [hj] }
    1 fun y ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg y)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [PiLp.norm_sq_eq_of_L2]
      have hsum : (∑ j : Fin d, ‖if j = i then y else (0 : ℝ)‖ ^ 2) =
          ∑ j : Fin d, if j = i then ‖y‖ ^ 2 else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      rw [hsum, Finset.sum_ite_eq' Finset.univ i]; simp
/-- Coordinatewise evaluation of `euclidSingleCLM`. -/
@[simp, grind =] theorem euclidSingleCLM_apply (i j : Fin d) (y : ℝ) :
    euclidSingleCLM i y j = if j = i then y else 0 := rfl

/-- Canonical continuous linear embedding sending `v ∈ SobolevH1Vec Ω` to its vector `L²(Ω; ℝ^d)`
value class in `Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Ω)`. -/
@[expose]
def sobolevH1VecToLpEuclidL :
    TauCeti.PDE.SobolevH1Vec Ω →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ∑ i : Fin d,
    ((euclidSingleCLM i).compLpL 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).comp
      (W1p.valueL.comp (PiLp.proj 2 (fun _ : Fin d ↦ W1p volume Ω 2) i))

/-- Almost-everywhere coordinate evaluation of `sobolevH1VecToLpEuclidL`. -/
theorem sobolevH1VecToLpEuclidL_ae (v : TauCeti.PDE.SobolevH1Vec Ω) :
    sobolevH1VecToLpEuclidL v =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ W1p.value (v i) x) := by
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have happ : sobolevH1VecToLpEuclidL v =
      ∑ i : Fin d, (euclidSingleCLM i).compLpL 2 ν (W1p.value (v i)) := by
    simp [sobolevH1VecToLpEuclidL, ν]
  rw [happ]
  filter_upwards [lp_coeFn_finset_sum Finset.univ
      (fun i : Fin d ↦ (euclidSingleCLM i).compLpL 2 ν (W1p.value (v i))),
    ae_all_iff.mpr fun i : Fin d ↦ (euclidSingleCLM i).coeFn_compLpL (W1p.value (v i))]
    with x hsum hcoord
  rw [hsum]; ext j
  have hfun : ∀ s : Finset (Fin d),
      (∑ i ∈ s, ((euclidSingleCLM i).compLpL 2 ν (W1p.value (v i))) x) j =
        ∑ i ∈ s, if j = i then W1p.value (v i) x else 0 := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha, hcoord a,
        euclidSingleCLM_apply]
  rw [hfun Finset.univ, Finset.sum_ite_eq Finset.univ j]; simp

/-- Isometric agreement between `‖sobolevH1VecToLpEuclidL v‖` and `‖sobolevH1VecValueL v‖`. -/
theorem norm_sobolevH1VecToLpEuclidL_eq (v : TauCeti.PDE.SobolevH1Vec Ω) :
    ‖sobolevH1VecToLpEuclidL v‖ = ‖TauCeti.PDE.sobolevH1VecValueL v‖ := by
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hsq : ‖sobolevH1VecToLpEuclidL v‖ ^ 2 = ‖TauCeti.PDE.sobolevH1VecValueL v‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (sobolevH1VecToLpEuclidL v),
      TauCeti.PDE.norm_sobolevH1VecValueL_sq_eq]
    have hcomp (i : Fin d) : ‖W1p.value (v i)‖ ^ 2 = ∫ x, (W1p.value (v i) x) ^ 2 ∂ν := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (W1p.value (v i))]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
    have hint (i : Fin d) : Integrable (fun x ↦ (W1p.value (v i) x) ^ 2) ν :=
      ((Lp.memLp (W1p.value (v i))).norm.integrable_sq).congr
        (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
    simp_rw [hcomp, ← (integrable_and_integral_finset_sum Finset.univ fun i _ ↦ hint i).2]
    refine integral_congr_ae ?_
    filter_upwards [sobolevH1VecToLpEuclidL_ae v] with x hx
    rw [hx, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _)) (le_of_sq_le_sq hsq.ge (norm_nonneg _))

/-- Weak volume-force linear functional `l_i(v) = (f_i, v_i)_{Ω_i}` on `TauCeti.PDE.SobolevH1Vec Ω`
for a body load `f ∈ Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Ω)`. -/
@[expose]
def elasticBodyForceForm
    (f : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] ℝ :=
  (innerSL ℝ f).comp sobolevH1VecToLpEuclidL
/-- Definitional unfolding of `elasticBodyForceForm`. -/
theorem elasticBodyForceForm_def
    (f : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    elasticBodyForceForm f = (innerSL ℝ f).comp sobolevH1VecToLpEuclidL := rfl
/-- Hilbert-space inner product evaluation of `elasticBodyForceForm`. -/
@[simp, grind =] theorem elasticBodyForceForm_apply
    (f : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.PDE.SobolevH1Vec Ω) :
    elasticBodyForceForm f v = inner ℝ f (sobolevH1VecToLpEuclidL v) := rfl

/-- Bochner integral representation of `elasticBodyForceForm`:
`elasticBodyForceForm f v = ∫ x in Ω, ⟪f x, v(x)⟫_ℝ`. -/
theorem elasticBodyForceForm_eq_integral
    (f : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.PDE.SobolevH1Vec Ω) :
    elasticBodyForceForm f v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        inner ℝ (f x) (WithLp.toLp 2 (fun i : Fin d ↦ W1p.value (v i) x)) := by
  rw [elasticBodyForceForm_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [sobolevH1VecToLpEuclidL_ae v] with x hx using by rw [hx]

/-- Continuity bound `|elasticBodyForceForm f v| ≤ ‖f‖ * ‖v‖` on `SobolevH1Vec Ω`. -/
theorem abs_elasticBodyForceForm_le
    (f : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.PDE.SobolevH1Vec Ω) :
    |elasticBodyForceForm f v| ≤ ‖f‖ * ‖v‖ := by
  calc
    |elasticBodyForceForm f v| ≤ ‖f‖ * ‖sobolevH1VecToLpEuclidL v‖ :=
      abs_real_inner_le_norm f (sobolevH1VecToLpEuclidL v)
    _ = ‖f‖ * ‖TauCeti.PDE.sobolevH1VecValueL v‖ := by rw [norm_sobolevH1VecToLpEuclidL_eq]
    _ ≤ ‖f‖ * ‖v‖ :=
      mul_le_mul_of_nonneg_left (TauCeti.PDE.norm_sobolevH1VecValueL_le v) (norm_nonneg f)

end WeakForms

/-- Initial normal gap `ρ_{i,0}(z) = ⟪n_{i,0}(z), z - p_0(z)⟫_ℝ` between body `Ω_i` and the
interstitial hybrid surface `Ω_0` along the closest-point map `p_0`. -/
@[expose]
def initialNormalGap (n_i0 p_0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) : ℝ := inner ℝ (n_i0 z) (z - p_0 z)
/-- Definitional unfolding of `initialNormalGap`. -/
theorem initialNormalGap_def (n_i0 p_0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) : initialNormalGap n_i0 p_0 z = inner ℝ (n_i0 z) (z - p_0 z) :=
  rfl

/-- Normal displacement jump `[v_n(z)]_i = ⟪n_{i,0}(z), v_0(p_0(z)) - v_i(z)⟫_ℝ` across the
hybrid interface. -/
@[expose]
def normalDispJump (n_i0 p_0 v_0 v_i : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) : ℝ := inner ℝ (n_i0 z) (v_0 (p_0 z) - v_i z)
/-- Definitional unfolding of `normalDispJump`. -/
theorem normalDispJump_def
    (n_i0 p_0 v_0 v_i : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    normalDispJump n_i0 p_0 v_0 v_i z = inner ℝ (n_i0 z) (v_0 (p_0 z) - v_i z) := rfl
/-- `normalDispJump` vanishes when both displacement fields are zero. -/
@[simp, grind =]
theorem normalDispJump_zero (n_i0 p_0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) : normalDispJump n_i0 p_0 0 0 z = 0 := by simp [normalDispJump]

/-- Deformed normal gap `ρ̃_{i,0}(z, v_0, v_i) = ρ_{i,0}(z) - [v_n(z)]_i`. -/
@[expose]
def deformedNormalGap (n_i0 p_0 v_0 v_i : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  initialNormalGap n_i0 p_0 z - normalDispJump n_i0 p_0 v_0 v_i z
/-- Definitional unfolding of `deformedNormalGap`. -/
theorem deformedNormalGap_def
    (n_i0 p_0 v_0 v_i : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    deformedNormalGap n_i0 p_0 v_0 v_i z =
      initialNormalGap n_i0 p_0 z - normalDispJump n_i0 p_0 v_0 v_i z := rfl
/-- At zero displacement, the deformed normal gap equals the initial normal gap. -/
@[simp, grind =]
theorem deformedNormalGap_zero (n_i0 p_0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    deformedNormalGap n_i0 p_0 0 0 z = initialNormalGap n_i0 p_0 z := by simp [deformedNormalGap]

/-- Kinematic identity relating deformed material positions `z + v_i(z)` and `p_0(z) + v_0(p_0(z))`
to `deformedNormalGap`:
`⟪n_{i,0}(z), (z + v_i(z)) - (p_0(z) + v_0(p_0(z)))⟫_ℝ = deformedNormalGap n_i0 p_0 v_0 v_i z`. -/
theorem inner_deformed_points_eq_deformedNormalGap
    (n_i0 p_0 v_0 v_i : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (n_i0 z) ((z + v_i z) - (p_0 z + v_0 (p_0 z))) =
      deformedNormalGap n_i0 p_0 v_0 v_i z := by
  rw [deformedNormalGap, initialNormalGap, normalDispJump, ← inner_sub_right]; congr 1; abel

/-- Opposing-normal reduction of the normal displacement jump: whenever the exterior body normal
satisfies `n_i z = -n_0 (p_0 z)` and `n_i0 z = n_0 (p_0 z)`, the jump equals the standard sum of
outward normal displacements `⟪n_i z, v_i z⟫_ℝ + ⟪n_0 (p_0 z), v_0 (p_0 z)⟫_ℝ`. -/
theorem normalDispJump_eq_add_of_opposing_normals
    (n_i0 n_i n_0 p_0 v_0 v_i : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d))
    (hni : n_i z = -n_0 (p_0 z)) (hni0 : n_i0 z = n_0 (p_0 z)) :
    normalDispJump n_i0 p_0 v_0 v_i z =
      inner ℝ (n_i z) (v_i z) + inner ℝ (n_0 (p_0 z)) (v_0 (p_0 z)) := by
  rw [normalDispJump, hni0, hni, inner_sub_right, inner_neg_left]; ring

/-- Pointwise hybridized equality constraint `deformedNormalGap n_i0 p_0 u_0 u_i z = 0`. -/
@[expose]
def SatisfiesPointwiseEquality
    (n_i0 p_0 u_0 u_i : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) : Prop := deformedNormalGap n_i0 p_0 u_0 u_i z = 0
/-- Definitional unfolding of `SatisfiesPointwiseEquality`. -/
theorem satisfiesPointwiseEquality_iff
    (n_i0 p_0 u_0 u_i : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    SatisfiesPointwiseEquality n_i0 p_0 u_0 u_i z ↔ deformedNormalGap n_i0 p_0 u_0 u_i z = 0 :=
  Iff.rfl
/-- `SatisfiesPointwiseEquality` holds iff the normal displacement jump equals the initial gap. -/
theorem satisfiesPointwiseEquality_iff_jump_eq_gap
    (n_i0 p_0 u_0 u_i : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    SatisfiesPointwiseEquality n_i0 p_0 u_0 u_i z ↔
      normalDispJump n_i0 p_0 u_0 u_i z = initialNormalGap n_i0 p_0 z := by
  rw [satisfiesPointwiseEquality_iff, deformedNormalGap, sub_eq_zero, eq_comm]

/-- Pointwise hybridized Kuhn--Tucker contact conditions at `z`:
`-deformedNormalGap ≤ 0`, `σn z ≤ 0`, and `σn z * deformedNormalGap = 0`. -/
@[expose]
def SatisfiesPointwiseContact
    (n_i0 p_0 u_0 u_i : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σn : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) : Prop :=
  -deformedNormalGap n_i0 p_0 u_0 u_i z ≤ 0 ∧
    σn z ≤ 0 ∧ σn z * deformedNormalGap n_i0 p_0 u_0 u_i z = 0
/-- Definitional unfolding of `SatisfiesPointwiseContact`. -/
theorem satisfiesPointwiseContact_iff
    (n_i0 p_0 u_0 u_i : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σn : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    SatisfiesPointwiseContact n_i0 p_0 u_0 u_i σn z ↔
      -deformedNormalGap n_i0 p_0 u_0 u_i z ≤ 0 ∧
        σn z ≤ 0 ∧ σn z * deformedNormalGap n_i0 p_0 u_0 u_i z = 0 := Iff.rfl

/-- Pointwise Rockafellar characterization of `SatisfiesPointwiseContact` for any `γ > 0`. -/
theorem satisfiesPointwiseContact_iff_rockafellar {γ : ℝ} (hγ : 0 < γ)
    (n_i0 p_0 u_0 u_i : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σn : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    SatisfiesPointwiseContact n_i0 p_0 u_0 u_i σn z ↔
      σn z =
        negPart (σn z - γ * (normalDispJump n_i0 p_0 u_0 u_i z - initialNormalGap n_i0 p_0 z)) :=
  contact_kuhn_tucker_iff_rockafellar_jump hγ (σn z)
    (initialNormalGap n_i0 p_0 z) (normalDispJump n_i0 p_0 u_0 u_i z)

end ElasticityAndContact

section LpConstraints

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- `L²(μ)` hybridized equality constraint `jump = ρ`. -/
@[expose]
def SatisfiesLpEquality (ρ jump : Lp ℝ 2 μ) : Prop := jump = ρ
/-- Definitional unfolding of `SatisfiesLpEquality`. -/
@[simp, grind =]
theorem satisfiesLpEquality_iff (ρ jump : Lp ℝ 2 μ) : SatisfiesLpEquality ρ jump ↔ jump = ρ :=
  Iff.rfl
/-- Almost-everywhere gap vanishing characterization of `SatisfiesLpEquality`. -/
theorem satisfiesLpEquality_iff_ae_sub_eq_zero (ρ jump : Lp ℝ 2 μ) :
    SatisfiesLpEquality ρ jump ↔ ∀ᵐ z ∂μ, ρ z - jump z = 0 := by
  rw [satisfiesLpEquality_iff, Lp.ext_iff]
  exact ⟨fun h ↦ h.mono fun _ hz ↦ by linarith, fun h ↦ h.mono fun _ hz ↦ by linarith⟩

/-- `L²(μ)` almost-everywhere hybridized Kuhn--Tucker contact conditions on `(σn, ρ, jump)`. -/
@[expose]
def SatisfiesLpContact (σn ρ jump : Lp ℝ 2 μ) : Prop :=
  ∀ᵐ z ∂μ, -(ρ z - jump z) ≤ 0 ∧ σn z ≤ 0 ∧ σn z * (ρ z - jump z) = 0
/-- Definitional unfolding of `SatisfiesLpContact`. -/
theorem satisfiesLpContact_iff (σn ρ jump : Lp ℝ 2 μ) :
    SatisfiesLpContact σn ρ jump ↔
      ∀ᵐ z ∂μ, -(ρ z - jump z) ≤ 0 ∧ σn z ≤ 0 ∧ σn z * (ρ z - jump z) = 0 := Iff.rfl

/-- Unified `L²(μ)` boundary constraint predicate parameterized by `ConstraintMode`. -/
@[expose]
def SatisfiesLpConstraint (mode : ConstraintMode) (σn ρ jump : Lp ℝ 2 μ) : Prop :=
  match mode with
  | .equality => SatisfiesLpEquality ρ jump
  | .inequality => SatisfiesLpContact σn ρ jump
/-- Definitional unfolding of `SatisfiesLpConstraint`. -/
theorem satisfiesLpConstraint_def (mode : ConstraintMode) (σn ρ jump : Lp ℝ 2 μ) :
    SatisfiesLpConstraint mode σn ρ jump =
      match mode with
      | .equality => SatisfiesLpEquality ρ jump
      | .inequality => SatisfiesLpContact σn ρ jump := rfl
/-- Specialization of `SatisfiesLpConstraint` to `.equality`. -/
@[simp, grind =] theorem satisfiesLpConstraint_equality (σn ρ jump : Lp ℝ 2 μ) :
    SatisfiesLpConstraint .equality σn ρ jump ↔ SatisfiesLpEquality ρ jump := Iff.rfl
/-- Specialization of `SatisfiesLpConstraint` to `.inequality`. -/
@[simp, grind =] theorem satisfiesLpConstraint_inequality (σn ρ jump : Lp ℝ 2 μ) :
    SatisfiesLpConstraint .inequality σn ρ jump ↔ SatisfiesLpContact σn ρ jump := Iff.rfl

/-- Unified `L²(μ)` Rockafellar nonlinear-equality characterization: for every `γ > 0` and both
constraint modes, `SatisfiesLpConstraint mode σn ρ jump` holds if and only if
`lpConstraintOp mode (σn - γ • (jump - ρ)) = σn`. -/
theorem satisfiesLpConstraint_iff_lpConstraintOp_eq {γ : ℝ} (hγ : 0 < γ)
    (mode : ConstraintMode) (σn ρ jump : Lp ℝ 2 μ) :
    SatisfiesLpConstraint mode σn ρ jump ↔
      lpConstraintOp mode (σn - γ • (jump - ρ)) = σn := by
  cases mode with
  | equality =>
    rw [satisfiesLpConstraint_equality, satisfiesLpEquality_iff, lpConstraintOp_equality,
      sub_eq_self, smul_eq_zero, or_iff_right hγ.ne', sub_eq_zero]
  | inequality =>
    rw [satisfiesLpConstraint_inequality, satisfiesLpContact_iff, Lp.ext_iff]
    have hae : lpConstraintOp .inequality (σn - γ • (jump - ρ)) =ᵐ[μ]
        fun z ↦ negPart (σn z - γ * (jump z - ρ z)) := by
      filter_upwards [coeFn_lpConstraintOp .inequality (σn - γ • (jump - ρ)),
        Lp.coeFn_sub σn (γ • (jump - ρ)), Lp.coeFn_smul γ (jump - ρ), Lp.coeFn_sub jump ρ]
        with z h1 h2 h3 h4
      rw [h1, constraintOp_inequality, h2, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul,
        h4, Pi.sub_apply]
    constructor
    · intro hkt; filter_upwards [hae, hkt] with z hz hzkt
      rw [hz]
      exact ((contact_kuhn_tucker_iff_rockafellar_jump hγ (σn z) (ρ z) (jump z)).mp hzkt).symm
    · intro heq; filter_upwards [hae, heq] with z hz hzeq
      refine (contact_kuhn_tucker_iff_rockafellar_jump hγ (σn z) (ρ z) (jump z)).mpr ?_
      rw [← hz, hzeq]

end LpConstraints

/-! ### 4. Mesh-Scaled Boundary `H_h^s` Inner Products, Norms, and Duality -/

section MeshBoundaryNorms

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Mesh-scaled boundary inner product `(v, w)_{H_h^s} = h ^ (-2 * s) * ⟪v, w⟫_ℝ` on `Lp ℝ 2 μ`. -/
@[expose]
def meshBoundaryInner (h s : ℝ) (v w : Lp ℝ 2 μ) : ℝ := h ^ (-2 * s) * inner ℝ v w
/-- Definitional unfolding of `meshBoundaryInner`. -/
theorem meshBoundaryInner_def (h s : ℝ) (v w : Lp ℝ 2 μ) :
    meshBoundaryInner h s v w = h ^ (-2 * s) * inner ℝ v w := rfl
/-- Squared mesh-scaled boundary norm `‖v‖_{H_h^s}^2 = h ^ (-2 * s) * ‖v‖ ^ 2` on `Lp ℝ 2 μ`. -/
@[expose]
def meshBoundaryNormSq (h s : ℝ) (v : Lp ℝ 2 μ) : ℝ := h ^ (-2 * s) * ‖v‖ ^ 2
/-- Definitional unfolding of `meshBoundaryNormSq`. -/
theorem meshBoundaryNormSq_def (h s : ℝ) (v : Lp ℝ 2 μ) :
    meshBoundaryNormSq h s v = h ^ (-2 * s) * ‖v‖ ^ 2 := rfl
/-- Mesh-scaled boundary norm `‖v‖_{H_h^s} = √(h ^ (-2 * s) * ‖v‖ ^ 2)` on `Lp ℝ 2 μ`. -/
@[expose]
def meshBoundaryNorm (h s : ℝ) (v : Lp ℝ 2 μ) : ℝ := Real.sqrt (meshBoundaryNormSq h s v)
/-- Definitional unfolding of `meshBoundaryNorm`. -/
theorem meshBoundaryNorm_def (h s : ℝ) (v : Lp ℝ 2 μ) :
    meshBoundaryNorm h s v = Real.sqrt (meshBoundaryNormSq h s v) := rfl

/-- Symmetry of `meshBoundaryInner`. -/
theorem meshBoundaryInner_comm (h s : ℝ) (v w : Lp ℝ 2 μ) :
    meshBoundaryInner h s v w = meshBoundaryInner h s w v := by
  rw [meshBoundaryInner, meshBoundaryInner, real_inner_comm]
/-- `meshBoundaryInner` vanishes when the left argument is `0`. -/
@[simp, grind =] theorem meshBoundaryInner_zero_left (h s : ℝ) (w : Lp ℝ 2 μ) :
    meshBoundaryInner h s (0 : Lp ℝ 2 μ) w = 0 := by simp [meshBoundaryInner]
/-- `meshBoundaryInner` vanishes when the right argument is `0`. -/
@[simp, grind =] theorem meshBoundaryInner_zero_right (h s : ℝ) (v : Lp ℝ 2 μ) :
    meshBoundaryInner h s v (0 : Lp ℝ 2 μ) = 0 := by simp [meshBoundaryInner]
/-- Left additivity of `meshBoundaryInner`. -/
theorem meshBoundaryInner_add_left (h s : ℝ) (v₁ v₂ w : Lp ℝ 2 μ) :
    meshBoundaryInner h s (v₁ + v₂) w =
      meshBoundaryInner h s v₁ w + meshBoundaryInner h s v₂ w := by
  rw [meshBoundaryInner, inner_add_left, mul_add]; rfl
/-- Right additivity of `meshBoundaryInner`. -/
theorem meshBoundaryInner_add_right (h s : ℝ) (v w₁ w₂ : Lp ℝ 2 μ) :
    meshBoundaryInner h s v (w₁ + w₂) =
      meshBoundaryInner h s v w₁ + meshBoundaryInner h s v w₂ := by
  rw [meshBoundaryInner, inner_add_right, mul_add]; rfl
/-- Left scalar homogeneity of `meshBoundaryInner`. -/
theorem meshBoundaryInner_smul_left (h s c : ℝ) (v w : Lp ℝ 2 μ) :
    meshBoundaryInner h s (c • v) w = c * meshBoundaryInner h s v w := by
  rw [meshBoundaryInner, real_inner_smul_left, meshBoundaryInner]; ring
/-- Right scalar homogeneity of `meshBoundaryInner`. -/
theorem meshBoundaryInner_smul_right (h s c : ℝ) (v w : Lp ℝ 2 μ) :
    meshBoundaryInner h s v (c • w) = c * meshBoundaryInner h s v w := by
  rw [meshBoundaryInner, real_inner_smul_right, meshBoundaryInner]; ring

/-- The squared `H_h^s` norm agrees with the diagonal `H_h^s` inner product. -/
theorem meshBoundaryNormSq_eq_inner (h s : ℝ) (v : Lp ℝ 2 μ) :
    meshBoundaryNormSq h s v = meshBoundaryInner h s v v := by
  rw [meshBoundaryNormSq, meshBoundaryInner, real_inner_self_eq_norm_sq]
/-- `meshBoundaryNormSq` vanishes at `v = 0`. -/
@[simp, grind =] theorem meshBoundaryNormSq_zero_right (h s : ℝ) :
    meshBoundaryNormSq h s (0 : Lp ℝ 2 μ) = 0 := by simp [meshBoundaryNormSq]
/-- `meshBoundaryNorm` vanishes at `v = 0`. -/
@[simp, grind =] theorem meshBoundaryNorm_zero_right (h s : ℝ) :
    meshBoundaryNorm h s (0 : Lp ℝ 2 μ) = 0 := by simp [meshBoundaryNorm]
/-- For `0 ≤ h`, `meshBoundaryNormSq h s v` is nonnegative. -/
theorem meshBoundaryNormSq_nonneg {h : ℝ} (hh : 0 ≤ h) (s : ℝ) (v : Lp ℝ 2 μ) :
    0 ≤ meshBoundaryNormSq h s v := mul_nonneg (Real.rpow_nonneg hh (-2 * s)) (sq_nonneg ‖v‖)
/-- `meshBoundaryNorm h s v` is nonnegative. -/
theorem meshBoundaryNorm_nonneg (h s : ℝ) (v : Lp ℝ 2 μ) : 0 ≤ meshBoundaryNorm h s v :=
  Real.sqrt_nonneg _
/-- Squaring `meshBoundaryNorm h s v` recovers `meshBoundaryNormSq h s v` when `0 ≤ h`. -/
theorem meshBoundaryNorm_sq {h : ℝ} (hh : 0 ≤ h) (s : ℝ) (v : Lp ℝ 2 μ) :
    meshBoundaryNorm h s v ^ 2 = meshBoundaryNormSq h s v :=
  Real.sq_sqrt (meshBoundaryNormSq_nonneg hh s v)

/-- For `0 < h`, `meshBoundaryNorm h s v = h ^ (-s) * ‖v‖`. -/
theorem meshBoundaryNorm_eq_rpow_mul_norm {h : ℝ} (hh : 0 < h) (s : ℝ) (v : Lp ℝ 2 μ) :
    meshBoundaryNorm h s v = h ^ (-s) * ‖v‖ := by
  have hrpow : h ^ (-2 * s) = (h ^ (-s)) ^ 2 := by
    rw [← Real.rpow_natCast (h ^ (-s)) 2, ← Real.rpow_mul hh.le]; congr 1; ring
  rw [meshBoundaryNorm, meshBoundaryNormSq, hrpow, ← mul_pow]
  exact Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hh.le (-s)) (norm_nonneg v))

/-- At `s = -(1 / 2)` (equivalently `-1 / 2`), `meshBoundaryInner h (-1 / 2) v w = h * ⟪v, w⟫_ℝ`. -/
@[grind =] theorem meshBoundaryInner_neg_half (h : ℝ) (v w : Lp ℝ 2 μ) :
    meshBoundaryInner h (-(1 / 2)) v w = h * inner ℝ v w := by
  rw [meshBoundaryInner, show (-2 : ℝ) * -(1 / 2 : ℝ) = 1 by ring, Real.rpow_one]
/-- Simp-normal specialization of `meshBoundaryInner_neg_half` at `-2⁻¹`. -/
@[simp, grind =] theorem meshBoundaryInner_neg_inv_two (h : ℝ) (v w : Lp ℝ 2 μ) :
    meshBoundaryInner h (-2⁻¹) v w = h * inner ℝ v w := by
  simpa only [one_div] using meshBoundaryInner_neg_half h v w
/-- At `s = -1 / 2`, `meshBoundaryNormSq h (-1 / 2) v = h * ‖v‖ ^ 2`. -/
@[grind =] theorem meshBoundaryNormSq_neg_half (h : ℝ) (v : Lp ℝ 2 μ) :
    meshBoundaryNormSq h (-(1 / 2)) v = h * ‖v‖ ^ 2 := by
  rw [meshBoundaryNormSq, show (-2 : ℝ) * -(1 / 2 : ℝ) = 1 by ring, Real.rpow_one]
/-- Simp-normal specialization of `meshBoundaryNormSq_neg_half` at `-2⁻¹`. -/
@[simp, grind =] theorem meshBoundaryNormSq_neg_inv_two (h : ℝ) (v : Lp ℝ 2 μ) :
    meshBoundaryNormSq h (-2⁻¹) v = h * ‖v‖ ^ 2 := by
  simpa only [one_div] using meshBoundaryNormSq_neg_half h v
/-- At `s = 1 / 2`, `meshBoundaryNormSq h (1 / 2) v = h⁻¹ * ‖v‖ ^ 2`. -/
@[grind =] theorem meshBoundaryNormSq_half (h : ℝ) (v : Lp ℝ 2 μ) :
    meshBoundaryNormSq h (1 / 2) v = h⁻¹ * ‖v‖ ^ 2 := by
  rw [meshBoundaryNormSq, show (-2 : ℝ) * (1 / 2 : ℝ) = (-1 : ℤ) by norm_num, Real.rpow_intCast,
    zpow_neg_one]
/-- Simp-normal specialization of `meshBoundaryNormSq_half` at `2⁻¹`. -/
@[simp, grind =] theorem meshBoundaryNormSq_inv_two (h : ℝ) (v : Lp ℝ 2 μ) :
    meshBoundaryNormSq h 2⁻¹ v = h⁻¹ * ‖v‖ ^ 2 := by
  simpa only [one_div] using meshBoundaryNormSq_half h v
/-- At `s = -1 / 2` with `0 ≤ h`, `meshBoundaryNorm h (-1 / 2) v = √h * ‖v‖`. -/
theorem meshBoundaryNorm_neg_half {h : ℝ} (hh : 0 ≤ h) (v : Lp ℝ 2 μ) :
    meshBoundaryNorm h (-1 / 2) v = Real.sqrt h * ‖v‖ := by
  rw [meshBoundaryNorm, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, meshBoundaryNormSq_neg_half,
    Real.sqrt_mul hh, Real.sqrt_sq (norm_nonneg v)]
/-- At `s = 1 / 2` with `0 ≤ h`, `meshBoundaryNorm h (1 / 2) v = (√h)⁻¹ * ‖v‖`. -/
theorem meshBoundaryNorm_half {h : ℝ} (hh : 0 ≤ h) (v : Lp ℝ 2 μ) :
    meshBoundaryNorm h (1 / 2) v = (Real.sqrt h)⁻¹ * ‖v‖ := by
  rw [meshBoundaryNorm, meshBoundaryNormSq_half, Real.sqrt_mul (inv_nonneg.mpr hh), Real.sqrt_inv,
    Real.sqrt_sq (norm_nonneg v)]
/-- At `s = 0`, `meshBoundaryNormSq h 0 v = ‖v‖ ^ 2`. -/
@[simp, grind =] theorem meshBoundaryNormSq_zero (h : ℝ) (v : Lp ℝ 2 μ) :
    meshBoundaryNormSq h 0 v = ‖v‖ ^ 2 := by
  rw [meshBoundaryNormSq, mul_zero, Real.rpow_zero, one_mul]
/-- At `s = 0`, `meshBoundaryNorm h 0 v = ‖v‖`. -/
@[simp, grind =] theorem meshBoundaryNorm_zero (h : ℝ) (v : Lp ℝ 2 μ) :
    meshBoundaryNorm h 0 v = ‖v‖ := by
  rw [meshBoundaryNorm, meshBoundaryNormSq_zero, Real.sqrt_sq (norm_nonneg v)]

/-- Cauchy--Schwarz inequality for `meshBoundaryInner` when `0 < h`. -/
theorem abs_meshBoundaryInner_le {h : ℝ} (hh : 0 < h) (s : ℝ) (v w : Lp ℝ 2 μ) :
    |meshBoundaryInner h s v w| ≤ meshBoundaryNorm h s v * meshBoundaryNorm h s w := by
  rw [meshBoundaryInner, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hh (-2 * s)),
    meshBoundaryNorm_eq_rpow_mul_norm hh s v, meshBoundaryNorm_eq_rpow_mul_norm hh s w]
  have hrpow : h ^ (-2 * s) = h ^ (-s) * h ^ (-s) := by
    rw [← Real.rpow_add hh]; congr 1; ring
  calc
    h ^ (-2 * s) * |inner ℝ v w| ≤ h ^ (-2 * s) * (‖v‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v w) (Real.rpow_nonneg hh.le _)
    _ = h ^ (-s) * ‖v‖ * (h ^ (-s) * ‖w‖) := by rw [hrpow]; ring

/-- Triangle inequality for `meshBoundaryNorm` when `0 < h`. -/
theorem meshBoundaryNorm_add_le {h : ℝ} (hh : 0 < h) (s : ℝ) (v w : Lp ℝ 2 μ) :
    meshBoundaryNorm h s (v + w) ≤ meshBoundaryNorm h s v + meshBoundaryNorm h s w := by
  rw [meshBoundaryNorm_eq_rpow_mul_norm hh s (v + w), meshBoundaryNorm_eq_rpow_mul_norm hh s v,
    meshBoundaryNorm_eq_rpow_mul_norm hh s w, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le v w) (Real.rpow_nonneg hh.le (-s))

/-- Scalar homogeneity of `meshBoundaryNorm` when `0 < h`. -/
theorem meshBoundaryNorm_smul {h : ℝ} (hh : 0 < h) (s c : ℝ) (v : Lp ℝ 2 μ) :
    meshBoundaryNorm h s (c • v) = |c| * meshBoundaryNorm h s v := by
  rw [meshBoundaryNorm_eq_rpow_mul_norm hh s (c • v), meshBoundaryNorm_eq_rpow_mul_norm hh s v,
    norm_smul, Real.norm_eq_abs]; ring

/-- `H_h^{-1/2}`--`H_h^{1/2}` duality bound for the unscaled boundary `L²(μ)` inner product when
`0 < h`: `|⟪v, w⟫_ℝ| ≤ meshBoundaryNorm h (-1 / 2) v * meshBoundaryNorm h (1 / 2) w`. -/
theorem abs_inner_le_meshBoundaryNorm_neg_half_mul_half {h : ℝ} (hh : 0 < h)
    (v w : Lp ℝ 2 μ) :
    |inner ℝ v w| ≤ meshBoundaryNorm h (-1 / 2) v * meshBoundaryNorm h (1 / 2) w := by
  rw [meshBoundaryNorm_eq_rpow_mul_norm hh (-1 / 2) v,
    meshBoundaryNorm_eq_rpow_mul_norm hh (1 / 2) w]
  have hcancel : h ^ (-(-1 / 2 : ℝ)) * h ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hh, show -(-1 / 2 : ℝ) + -(1 / 2 : ℝ) = 0 by ring, Real.rpow_zero]
  calc
    |inner ℝ v w| ≤ ‖v‖ * ‖w‖ := abs_real_inner_le_norm v w
    _ = (h ^ (-(-1 / 2 : ℝ)) * h ^ (-(1 / 2 : ℝ))) * (‖v‖ * ‖w‖) := by rw [hcancel, one_mul]
    _ = h ^ (-(-1 / 2 : ℝ)) * ‖v‖ * (h ^ (-(1 / 2 : ℝ)) * ‖w‖) := by ring

end MeshBoundaryNorms

end Papers.arxiv_2501_16882
