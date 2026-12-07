module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Jiang, "The Axial Electric Potential
   and Length of a Torus Knot", arXiv:2503.01104, https://arxiv.org/abs/2503.01104v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Electromagnetism.DipoleKernel
public import PaperLib.Geometry.Euclidean.SignedDistance.Torus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.KnotTheory.SmoothCircle

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FinCases
import TauCeti.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# The $(p, q)$-Torus Knot Parametrization, Electrostatic Potential, and Electric Field

This module formalizes Section 2 (together with the axial symmetry and scaling properties used in
Sections 4 and 5) of Henry Jiang, *"The Axial Electric Potential and Length of a Torus Knot"*
(`arXiv:2503.01104v1`).

## Main declarations

* `torusKnot3D`: explicit $(p, q)$-torus knot parametrization
  $t \mapsto \bigl((\cos(qt) + 2)\cos(pt),\; (\cos(qt) + 2)\sin(pt),\; -\sin(qt)\bigr)$ in
  $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`), identified with `EuclideanGeometry.torusParam 2 1`.
* `torusSignedDist_torusKnot3D` and `torus_equation_torusKnot3D`: every point lies on $T_{2, 1}$.
* `hasDerivAt_torusKnot3D` and `norm_deriv_torusKnot3D`: velocity and speed formula
  $\|r'_{p,q}(t)\| = \sqrt{q^2 + p^2(2 + \cos(qt))^2}$.
* `torusKnotEmbedding`: for coprime integers $p, q$, the bundled
  `TauCeti.SmoothCircleEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))`.
* `curvePotential`, `curveFieldIntegral`, `torusKnotPotential`, `torusKnotFieldIntegral`:
  the electrostatic potential $\Phi(x)$ and field integral $\int_0^{2\pi} \frac{x - r(t)}{\|x -
  r(t)\|^3}\|r'(t)\|\,dt$ along a closed $C^1$ curve in $\mathbb{R}^3$.
* `curvePotential_comp_of_deriv_nonneg`, `curvePotential_comp_of_deriv_nonpos`,
  `curveFieldIntegral_comp_of_deriv_nonneg`, `curveFieldIntegral_comp_of_deriv_nonpos`:
  arc-length reparametrization invariance of the potential and field integral.
* `hasGradientAt_curvePotential`, `gradient_curvePotential`,
  `hasGradientAt_torusKnotPotential`, `gradient_torusKnotPotential`: rigorous differentiation under
  the integral sign showing $\nabla \Phi(x) = -\int_0^{2\pi}\frac{x - r(t)}{\|x - r(t)\|^3}
  \|r'(t)\|\,dt$ away from the curve.
* `torusKnotLength`, `reducedTorusKnotLength`, `reducedAxialPotential`, `reducedAxialFieldZ`:
  arc length and reduced $u = qt$ axial integrals, homogeneity in $(p, q)$, rotational invariance
  under `Electromagnetism.zRotation (2π p / q)`, and the strict separation
  `torusKnotLength 2 3 < torusKnotLength 3 2`.

## Source correspondence

Corresponds to `Axial_Electric_Potential_And_Length.tex`
(Section 2.1, Section 2.2, Section 2.3, Section 4.2, Section 4.5, and Section 5.1).

## Formalization Notes

Two discrepancies from Section 2 are recorded in `README.md#formalization-notes` and
witnessed in `Papers/arxiv_2503_01104/AxialFieldZeros.lean`:
* Section 2.1 writes $(\sqrt{x^2 + y^2} - R)^2 + z^2 = r$ instead of $r^2$ for the general torus
  of minor radius $r$ (no effect at $r = 1$).
* Section 2.3 computes $-\frac{a_1}{(a_1^2 + a_2^2 + a_3^2)^{3/2}}$ for the partial derivative of
  $\|x - r(t)\|^{-1}$ but omits the minus sign in its display for $\nabla \Phi(x)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_01104

open Filter InnerProductSpace MeasureTheory PaperLib Real Set Function Topology
open scoped Interval Manifold ContDiff RealInnerProductSpace

attribute [local instance] _root_.finrank_real_complex_fact'

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### Explicit Parametrization on the Torus $T_{2, 1}$ -/

/-- The $(p, q)$-torus knot parametrization in $\mathbb{R}^3$:
`r(t) = ((cos(q*t) + 2)*cos(p*t), (cos(q*t) + 2)*sin(p*t), -sin(q*t))`. -/
def torusKnot3D (p q t : ℝ) : E3 :=
  WithLp.toLp 2
    ![(Real.cos (q * t) + 2) * Real.cos (p * t),
      (Real.cos (q * t) + 2) * Real.sin (p * t),
      -Real.sin (q * t)]

theorem torusKnot3D_def (p q t : ℝ) :
    torusKnot3D p q t =
      WithLp.toLp 2
        ![(Real.cos (q * t) + 2) * Real.cos (p * t),
          (Real.cos (q * t) + 2) * Real.sin (p * t),
          -Real.sin (q * t)] := by rfl

@[simp, grind =]
theorem torusKnot3D_apply_zero (p q t : ℝ) :
    torusKnot3D p q t 0 = (Real.cos (q * t) + 2) * Real.cos (p * t) := by rfl

@[simp, grind =]
theorem torusKnot3D_apply_one (p q t : ℝ) :
    torusKnot3D p q t 1 = (Real.cos (q * t) + 2) * Real.sin (p * t) := by rfl

@[simp, grind =]
theorem torusKnot3D_apply_two (p q t : ℝ) :
    torusKnot3D p q t 2 = -Real.sin (q * t) := by rfl

/-- `torusKnot3D p q t` coincides with `EuclideanGeometry.torusParam 2 1 (p * t) (-q * t)`. -/
theorem torusKnot3D_eq_torusParam (p q t : ℝ) :
    torusKnot3D p q t = EuclideanGeometry.torusParam 2 1 (p * t) (-q * t) := by
  ext i
  fin_cases i
  · simp [EuclideanGeometry.torusParam_def, add_comm]
  · simp [EuclideanGeometry.torusParam_def, add_comm]
  · simp [EuclideanGeometry.torusParam_def]

/-- Every point of `torusKnot3D p q t` lies on the standard revolution torus $T_{2, 1}$. -/
theorem torusSignedDist_torusKnot3D (p q t : ℝ) :
    EuclideanGeometry.torusSignedDist 2 1 (torusKnot3D p q t) = 0 := by
  rw [torusKnot3D_eq_torusParam]
  exact EuclideanGeometry.torusSignedDist_torusParam_zero zero_le_one (by norm_num)

/-- The explicit torus equation `(\sqrt{x^2 + y^2} - 2)^2 + z^2 = 1` holds along
`torusKnot3D p q t`. -/
theorem torus_equation_torusKnot3D (p q t : ℝ) :
    (Real.sqrt (torusKnot3D p q t 0 ^ 2 + torusKnot3D p q t 1 ^ 2) - 2) ^ 2 +
      torusKnot3D p q t 2 ^ 2 = 1 := by
  have h := torusSignedDist_torusKnot3D p q t
  rw [EuclideanGeometry.torusSignedDist_eq_zero_iff] at h
  have hsq := congrArg (· ^ 2) h
  rw [EuclideanGeometry.torusTubeRadius_def,
    Real.sq_sqrt (by positivity), EuclideanGeometry.torusCylRadius_def] at hsq
  simpa using hsq

/-- Cylindrical radius $\sqrt{x^2 + y^2}$ along `torusKnot3D p q t` equals `cos(q * t) + 2`. -/
theorem torusCylRadius_torusKnot3D (p q t : ℝ) :
    EuclideanGeometry.torusCylRadius (torusKnot3D p q t) = Real.cos (q * t) + 2 := by
  rw [torusKnot3D_eq_torusParam, EuclideanGeometry.torusCylRadius_torusParam
    (by nlinarith [Real.neg_one_le_cos (-q * t)])]
  simp [add_comm]

/-- A point `(0, 0, α)` on the $z$-axis in $\mathbb{R}^3$. -/
def zAxis (α : ℝ) : E3 := WithLp.toLp 2 ![0, 0, α]

theorem zAxis_def (α : ℝ) : zAxis α = WithLp.toLp 2 ![0, 0, α] := by rfl

@[simp, grind =]
theorem zAxis_apply_zero (α : ℝ) : zAxis α 0 = 0 := by rfl

@[simp, grind =]
theorem zAxis_apply_one (α : ℝ) : zAxis α 1 = 0 := by rfl

@[simp, grind =]
theorem zAxis_apply_two (α : ℝ) : zAxis α 2 = α := by rfl

@[simp]
theorem zAxis_zero : zAxis 0 = 0 := by
  ext i
  fin_cases i <;> rfl

theorem zRotation_zAxis (θ α : ℝ) :
    Electromagnetism.zRotation θ (zAxis α) = zAxis α := by
  ext i
  fin_cases i <;> simp

/-- The torus knot stays at cylindrical distance at least `1` from the $z$-axis. -/
theorem one_le_torusCylRadius_torusKnot3D (p q t : ℝ) :
    1 ≤ EuclideanGeometry.torusCylRadius (torusKnot3D p q t) := by
  rw [torusCylRadius_torusKnot3D]
  linarith [Real.neg_one_le_cos (q * t)]

theorem torusKnot3D_ne_zAxis (p q t α : ℝ) : torusKnot3D p q t ≠ zAxis α := by
  intro h
  have h0 : torusKnot3D p q t 0 = 0 := by rw [h]; rfl
  have h1 : torusKnot3D p q t 1 = 0 := by rw [h]; rfl
  have hr := one_le_torusCylRadius_torusKnot3D p q t
  rw [EuclideanGeometry.torusCylRadius_def, h0, h1] at hr
  norm_num at hr

theorem one_le_dist_zAxis_torusKnot3D (p q t α : ℝ) :
    1 ≤ ‖zAxis α - torusKnot3D p q t‖ := by
  have hsq : 1 ≤ ‖zAxis α - torusKnot3D p q t‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hc : 1 ≤ torusKnot3D p q t 0 ^ 2 + torusKnot3D p q t 1 ^ 2 := by
      have hcr := one_le_torusCylRadius_torusKnot3D p q t
      rw [EuclideanGeometry.torusCylRadius_def] at hcr
      have hsq' := Real.sq_sqrt
        (by positivity : 0 ≤ torusKnot3D p q t 0 ^ 2 + torusKnot3D p q t 1 ^ 2)
      nlinarith
    simp only [Real.norm_eq_abs, sq_abs, WithLp.ofLp_sub, Pi.sub_apply, zAxis_apply_zero,
      zAxis_apply_one, zero_sub, neg_sq]
    nlinarith [sq_nonneg ((zAxis α - torusKnot3D p q t) 2)]
  nlinarith [norm_nonneg (zAxis α - torusKnot3D p q t)]

/-- Exact squared distance from `zAxis α` to `torusKnot3D p q t`. -/
theorem norm_sq_zAxis_sub_torusKnot3D (p q t α : ℝ) :
    ‖zAxis α - torusKnot3D p q t‖ ^ 2 =
      α ^ 2 + 2 * α * Real.sin (q * t) + 5 + 4 * Real.cos (q * t) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hxy : torusKnot3D p q t 0 ^ 2 + torusKnot3D p q t 1 ^ 2 =
      (Real.cos (q * t) + 2) ^ 2 := by
    have hcr := torusCylRadius_torusKnot3D p q t
    rw [EuclideanGeometry.torusCylRadius_def] at hcr
    have hsq := congrArg (· ^ 2) hcr
    rwa [Real.sq_sqrt (by positivity)] at hsq
  simp only [Real.norm_eq_abs, sq_abs, WithLp.ofLp_sub, Pi.sub_apply, zAxis_apply_zero,
    zAxis_apply_one, zAxis_apply_two, zero_sub, neg_sq, torusKnot3D_apply_two, sub_neg_eq_add]
  have hcs := Real.cos_sq_add_sin_sq (q * t)
  nlinarith

theorem axialDistSq_pos (α u : ℝ) :
    0 < α ^ 2 + 2 * α * Real.sin u + 5 + 4 * Real.cos u := by
  have h1 : 0 ≤ (α + Real.sin u) ^ 2 := sq_nonneg _
  have h2 : 1 ≤ (Real.cos u + 2) ^ 2 := by nlinarith [Real.neg_one_le_cos u]
  have hcs := Real.cos_sq_add_sin_sq u
  nlinarith

theorem one_le_axialDistSq (α u : ℝ) :
    1 ≤ α ^ 2 + 2 * α * Real.sin u + 5 + 4 * Real.cos u := by
  have h1 : 0 ≤ (α + Real.sin u) ^ 2 := sq_nonneg _
  have h2 : 1 ≤ (Real.cos u + 2) ^ 2 := by nlinarith [Real.neg_one_le_cos u]
  have hcs := Real.cos_sq_add_sin_sq u
  nlinarith

/-! ### Periodicity, Symmetries, Derivatives, and Speed -/

/-- For integer frequencies `p, q : ℤ`, `torusKnot3D p q` is `2π`-periodic. -/
theorem periodic_torusKnot3D (p q : ℤ) :
    Function.Periodic (torusKnot3D p q) (2 * Real.pi) := by
  intro t
  ext i
  fin_cases i
  · change (Real.cos ((q : ℝ) * (t + 2 * Real.pi)) + 2) *
        Real.cos ((p : ℝ) * (t + 2 * Real.pi)) =
      (Real.cos ((q : ℝ) * t) + 2) * Real.cos ((p : ℝ) * t)
    rw [mul_add, mul_add, Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  · change (Real.cos ((q : ℝ) * (t + 2 * Real.pi)) + 2) *
        Real.sin ((p : ℝ) * (t + 2 * Real.pi)) =
      (Real.cos ((q : ℝ) * t) + 2) * Real.sin ((p : ℝ) * t)
    rw [mul_add, mul_add, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  · change -Real.sin ((q : ℝ) * (t + 2 * Real.pi)) = -Real.sin ((q : ℝ) * t)
    rw [mul_add, Real.sin_add_int_mul_two_pi]

/-- Negating both parameters reverses orientation (`t ↦ -t`). -/
theorem torusKnot3D_neg_neg (p q t : ℝ) :
    torusKnot3D (-p) (-q) t = torusKnot3D p q (-t) := by
  ext i
  fin_cases i <;> simp

/-- Shifting `t` by `2π / q` rotates `torusKnot3D p q` around the $z$-axis by `2π * p / q`. -/
theorem torusKnot3D_add_two_pi_div (p q : ℝ) (hq : q ≠ 0) (t : ℝ) :
    torusKnot3D p q (t + 2 * Real.pi / q) =
      Electromagnetism.zRotation (2 * Real.pi * p / q) (torusKnot3D p q t) := by
  have hq' : q * (t + 2 * Real.pi / q) = q * t + 2 * Real.pi := by field_simp [hq]
  have hp' : p * (t + 2 * Real.pi / q) = p * t + 2 * Real.pi * p / q := by ring
  ext i
  fin_cases i
  · simp [torusKnot3D_apply_zero, torusKnot3D_apply_one,
      Electromagnetism.zRotation_apply_zero, hq', hp', Real.cos_add]
    ring
  · simp [torusKnot3D_apply_zero, torusKnot3D_apply_one,
      Electromagnetism.zRotation_apply_one, hq', hp', Real.cos_add, Real.sin_add]
    ring
  · simp [torusKnot3D_apply_two, Electromagnetism.zRotation_apply_two, hq']

/-- Explicit velocity vector of `torusKnot3D p q` at `t`. -/
def torusKnot3DDeriv (p q t : ℝ) : E3 :=
  WithLp.toLp 2
    ![-q * Real.sin (q * t) * Real.cos (p * t) -
        p * (Real.cos (q * t) + 2) * Real.sin (p * t),
      -q * Real.sin (q * t) * Real.sin (p * t) +
        p * (Real.cos (q * t) + 2) * Real.cos (p * t),
      -q * Real.cos (q * t)]

theorem torusKnot3DDeriv_def (p q t : ℝ) :
    torusKnot3DDeriv p q t =
      WithLp.toLp 2
        ![-q * Real.sin (q * t) * Real.cos (p * t) -
            p * (Real.cos (q * t) + 2) * Real.sin (p * t),
          -q * Real.sin (q * t) * Real.sin (p * t) +
            p * (Real.cos (q * t) + 2) * Real.cos (p * t),
          -q * Real.cos (q * t)] := by rfl

theorem hasDerivAt_torusKnot3D (p q t : ℝ) :
    HasDerivAt (torusKnot3D p q) (torusKnot3DDeriv p q t) t := by
  have hqt : HasDerivAt (fun s : ℝ ↦ q * s) q t := by simpa using (hasDerivAt_id t).const_mul q
  have hpt : HasDerivAt (fun s : ℝ ↦ p * s) p t := by simpa using (hasDerivAt_id t).const_mul p
  have hrho : HasDerivAt (fun s : ℝ ↦ Real.cos (q * s) + 2) (-q * Real.sin (q * t)) t := by
    have hd := ((Real.hasDerivAt_cos (q * t)).comp t hqt).add_const (2 : ℝ)
    simpa [Function.comp_def, mul_comm] using hd
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (p * s)) (-p * Real.sin (p * t)) t := by
    have hd := (Real.hasDerivAt_cos (p * t)).comp t hpt
    simpa [Function.comp_def, mul_comm] using hd
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (p * s)) (p * Real.cos (p * t)) t := by
    have hd := (Real.hasDerivAt_sin (p * t)).comp t hpt
    simpa [Function.comp_def, mul_comm] using hd
  have h0 : HasDerivAt (fun s ↦ torusKnot3D p q s 0) (torusKnot3DDeriv p q t 0) t := by
    change HasDerivAt (fun s ↦ (Real.cos (q * s) + 2) * Real.cos (p * s))
      (-q * Real.sin (q * t) * Real.cos (p * t) -
        p * (Real.cos (q * t) + 2) * Real.sin (p * t)) t
    exact (hrho.mul hcos).congr_deriv (by ring)
  have h1 : HasDerivAt (fun s ↦ torusKnot3D p q s 1) (torusKnot3DDeriv p q t 1) t := by
    change HasDerivAt (fun s ↦ (Real.cos (q * s) + 2) * Real.sin (p * s))
      (-q * Real.sin (q * t) * Real.sin (p * t) +
        p * (Real.cos (q * t) + 2) * Real.cos (p * t)) t
    exact (hrho.mul hsin).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s ↦ torusKnot3D p q s 2) (torusKnot3DDeriv p q t 2) t := by
    change HasDerivAt (fun s ↦ -Real.sin (q * s)) (-q * Real.cos (q * t)) t
    have hd : HasDerivAt (fun s ↦ -Real.sin (q * s)) (-(Real.cos (q * t) * q)) t :=
      ((Real.hasDerivAt_sin (q * t)).comp t hqt).neg
    exact hd.congr_deriv (by ring)
  have hpi : HasDerivAt (fun s (i : Fin 3) ↦ torusKnot3D p q s i)
      (fun i : Fin 3 ↦ torusKnot3DDeriv p q t i) t :=
    hasDerivAt_pi.2 fun i ↦ by fin_cases i <;> assumption
  have hcomp := (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi
  refine (hcomp.congr_of_eventuallyEq ?_).congr_deriv (by ext i; rfl)
  exact Filter.EventuallyEq.of_eq (funext fun s ↦ by ext i; rfl)

theorem deriv_torusKnot3D (p q t : ℝ) :
    deriv (torusKnot3D p q) t = torusKnot3DDeriv p q t :=
  (hasDerivAt_torusKnot3D p q t).deriv

theorem contDiff_torusKnot3D (p q : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (torusKnot3D p q) := by
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · exact ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).add contDiff_const).mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  · exact ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).add contDiff_const).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  · exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).neg

/-- Exact squared speed of `torusKnot3D p q`: `‖r'(t)‖^2 = q^2 + p^2 * (2 + cos(q * t))^2`. -/
theorem norm_sq_torusKnot3DDeriv (p q t : ℝ) :
    ‖torusKnot3DDeriv p q t‖ ^ 2 = q ^ 2 + p ^ 2 * (2 + Real.cos (q * t)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [torusKnot3DDeriv, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hcp := Real.cos_sq_add_sin_sq (p * t)
  have hcq := Real.cos_sq_add_sin_sq (q * t)
  nlinarith [sq_nonneg (q * Real.sin (q * t)), sq_nonneg (p * (Real.cos (q * t) + 2))]

/-- Exact speed formula: `‖deriv (torusKnot3D p q) t‖ = √(q^2 + p^2 * (2 + cos(q * t))^2)`. -/
theorem norm_deriv_torusKnot3D (p q t : ℝ) :
    ‖deriv (torusKnot3D p q) t‖ =
      Real.sqrt (q ^ 2 + p ^ 2 * (2 + Real.cos (q * t)) ^ 2) := by
  rw [deriv_torusKnot3D, ← Real.sqrt_sq (norm_nonneg _), norm_sq_torusKnot3DDeriv]

theorem speed_pos_of_ne_zero {p q : ℝ} (hpq : p ≠ 0 ∨ q ≠ 0) (t : ℝ) :
    0 < Real.sqrt (q ^ 2 + p ^ 2 * (2 + Real.cos (q * t)) ^ 2) := by
  rw [Real.sqrt_pos]
  have h2 : 1 ≤ (2 + Real.cos (q * t)) ^ 2 := by nlinarith [Real.neg_one_le_cos (q * t)]
  rcases hpq with hp | hq
  · have hp2 : 0 < p ^ 2 := sq_pos_of_ne_zero hp
    nlinarith [sq_nonneg q]
  · have hq2 : 0 < q ^ 2 := sq_pos_of_ne_zero hq
    nlinarith [sq_nonneg p]

theorem norm_deriv_torusKnot3D_pos {p q : ℝ} (hpq : p ≠ 0 ∨ q ≠ 0) (t : ℝ) :
    0 < ‖deriv (torusKnot3D p q) t‖ := by
  rw [norm_deriv_torusKnot3D]
  exact speed_pos_of_ne_zero hpq t

/-! ### Bundled Smooth Circle Embedding in $\mathbb{R}^3$ -/

/-- The $(p, q)$-torus curve as a map from the standard `Circle` to `EuclideanSpace ℝ (Fin 3)`. -/
def torusKnotCircleMap (p q : ℤ) (z : Circle) : E3 :=
  WithLp.toLp 2
    ![(((z ^ q : Circle) : ℂ).re + 2) * ((z ^ p : Circle) : ℂ).re,
      (((z ^ q : Circle) : ℂ).re + 2) * ((z ^ p : Circle) : ℂ).im,
      -((z ^ q : Circle) : ℂ).im]

theorem torusKnotCircleMap_def (p q : ℤ) (z : Circle) :
    torusKnotCircleMap p q z =
      WithLp.toLp 2
        ![(((z ^ q : Circle) : ℂ).re + 2) * ((z ^ p : Circle) : ℂ).re,
          (((z ^ q : Circle) : ℂ).re + 2) * ((z ^ p : Circle) : ℂ).im,
          -((z ^ q : Circle) : ℂ).im] := by rfl

@[simp]
theorem torusKnotCircleMap_exp (p q : ℤ) (t : ℝ) :
    torusKnotCircleMap p q (Circle.exp t) = torusKnot3D p q t := by
  ext i
  have hexp (k : ℤ) : ((Circle.exp t ^ k : Circle) : ℂ) =
      Complex.exp ((k * t : ℝ) * Complex.I) := by
    rw [Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  fin_cases i
  · change ((((Circle.exp t ^ q : Circle) : ℂ).re + 2) * ((Circle.exp t ^ p : Circle) : ℂ).re) =
      (Real.cos ((q : ℝ) * t) + 2) * Real.cos ((p : ℝ) * t)
    rw [hexp q, hexp p, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
  · change ((((Circle.exp t ^ q : Circle) : ℂ).re + 2) * ((Circle.exp t ^ p : Circle) : ℂ).im) =
      (Real.cos ((q : ℝ) * t) + 2) * Real.sin ((p : ℝ) * t)
    rw [hexp q, hexp p, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · change -((Circle.exp t ^ q : Circle) : ℂ).im = -Real.sin ((q : ℝ) * t)
    rw [hexp q, Complex.exp_ofReal_mul_I_im]

private theorem contMDiff_torusKnotCircleMap (p q : ℤ) :
    ContMDiff (𝓡 1) 𝓘(ℝ, E3) ∞ (torusKnotCircleMap p q) := by
  have hpow (k : ℤ) :
      ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun z : Circle ↦ ((z ^ k : Circle) : ℂ) :=
    contMDiff_coe_sphere.comp (TauCeti.contMDiff_zpow k)
  let Φ : ℂ × ℂ → E3 := fun zw ↦
    WithLp.toLp 2 ![(zw.1.re + 2) * zw.2.re, (zw.1.re + 2) * zw.2.im, -zw.1.im]
  have hΦ : ContDiff ℝ ∞ Φ := by
    rw [contDiff_piLp]
    intro i
    fin_cases i
    · exact ((Complex.reCLM.contDiff.comp contDiff_fst).add contDiff_const).mul
        (Complex.reCLM.contDiff.comp contDiff_snd)
    · exact ((Complex.reCLM.contDiff.comp contDiff_fst).add contDiff_const).mul
        (Complex.imCLM.contDiff.comp contDiff_snd)
    · exact (Complex.imCLM.contDiff.comp contDiff_fst).neg
  have hfun : torusKnotCircleMap p q =
      fun z ↦ Φ (((z ^ q : Circle) : ℂ), ((z ^ p : Circle) : ℂ)) := by rfl
  rw [hfun]
  exact hΦ.contMDiff.comp ((hpow q).prodMk_space (hpow p))

private theorem circle_re_sq_add_im_sq (u : Circle) :
    (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  have h := Complex.normSq_eq_norm_sq (u : ℂ)
  rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
  linarith [show (u : ℂ).re ^ 2 = (u : ℂ).re * (u : ℂ).re from sq _,
    show (u : ℂ).im ^ 2 = (u : ℂ).im * (u : ℂ).im from sq _]

private theorem torusKnotCircleMap_injective {p q : ℤ} (h : IsCoprime p q) :
    Injective (torusKnotCircleMap p q) := by
  intro z w hzw
  have hx := congrArg (fun v : E3 ↦ v 0) hzw
  have hy := congrArg (fun v : E3 ↦ v 1) hzw
  have hz := congrArg (fun v : E3 ↦ v 2) hzw
  simp only [torusKnotCircleMap, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hx hy hz
  have him_q : ((z ^ q : Circle) : ℂ).im = ((w ^ q : Circle) : ℂ).im := by linarith
  have hrho_z : 1 ≤ ((z ^ q : Circle) : ℂ).re + 2 := by
    have hre_le : |((z ^ q : Circle) : ℂ).re| ≤ 1 := by
      have := Complex.abs_re_le_norm ((z ^ q : Circle) : ℂ)
      rwa [Circle.norm_coe] at this
    linarith [(abs_le.mp hre_le).1]
  have hrho_w : 1 ≤ ((w ^ q : Circle) : ℂ).re + 2 := by
    have hre_le : |((w ^ q : Circle) : ℂ).re| ≤ 1 := by
      have := Complex.abs_re_le_norm ((w ^ q : Circle) : ℂ)
      rwa [Circle.norm_coe] at this
    linarith [(abs_le.mp hre_le).1]
  have hp_norm_z : ((z ^ p : Circle) : ℂ).re ^ 2 + ((z ^ p : Circle) : ℂ).im ^ 2 = 1 :=
    circle_re_sq_add_im_sq (z ^ p)
  have hp_norm_w : ((w ^ p : Circle) : ℂ).re ^ 2 + ((w ^ p : Circle) : ℂ).im ^ 2 = 1 :=
    circle_re_sq_add_im_sq (w ^ p)
  have hrho_eq : ((z ^ q : Circle) : ℂ).re + 2 = ((w ^ q : Circle) : ℂ).re + 2 := by
    have hsq_eq : (((z ^ q : Circle) : ℂ).re + 2) ^ 2 =
        (((w ^ q : Circle) : ℂ).re + 2) ^ 2 := by
      calc (((z ^ q : Circle) : ℂ).re + 2) ^ 2
          = (((z ^ q : Circle) : ℂ).re + 2) ^ 2 *
              (((z ^ p : Circle) : ℂ).re ^ 2 + ((z ^ p : Circle) : ℂ).im ^ 2) := by
            rw [hp_norm_z, mul_one]
        _ = ((((z ^ q : Circle) : ℂ).re + 2) * ((z ^ p : Circle) : ℂ).re) ^ 2 +
              ((((z ^ q : Circle) : ℂ).re + 2) * ((z ^ p : Circle) : ℂ).im) ^ 2 := by
            ring
        _ = ((((w ^ q : Circle) : ℂ).re + 2) * ((w ^ p : Circle) : ℂ).re) ^ 2 +
              ((((w ^ q : Circle) : ℂ).re + 2) * ((w ^ p : Circle) : ℂ).im) ^ 2 := by
            rw [hx, hy]
        _ = (((w ^ q : Circle) : ℂ).re + 2) ^ 2 *
              (((w ^ p : Circle) : ℂ).re ^ 2 + ((w ^ p : Circle) : ℂ).im ^ 2) := by
            ring
        _ = (((w ^ q : Circle) : ℂ).re + 2) ^ 2 := by rw [hp_norm_w, mul_one]
    nlinarith [hrho_z, hrho_w]
  have hzq : z ^ q = w ^ q := by
    apply Circle.coe_inj.1
    exact Complex.ext (by linarith) him_q
  have hzp : z ^ p = w ^ p := by
    apply Circle.coe_inj.1
    have hrho_ne : ((w ^ q : Circle) : ℂ).re + 2 ≠ 0 := by linarith
    rw [hrho_eq] at hx hy
    exact Complex.ext (mul_left_cancel₀ hrho_ne hx) (mul_left_cancel₀ hrho_ne hy)
  have hgcd : (z / w) ^ (p.gcd q) = 1 :=
    pow_intGCD_eq_one.2 ⟨by rw [div_zpow, hzp, div_self'], by rw [div_zpow, hzq, div_self']⟩
  rwa [Int.isCoprime_iff_gcd_eq_one.1 h, pow_one, div_eq_one] at hgcd

/-- For coprime integers `p, q`, `torusKnotCircleMap p q` is a smooth embedding of `Circle` into
`EuclideanSpace ℝ (Fin 3)`. -/
theorem isSmoothEmbedding_torusKnotCircleMap {p q : ℤ} (h : IsCoprime p q) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E3) ∞ (torusKnotCircleMap p q) := by
  have hsmooth := contMDiff_torusKnotCircleMap p q
  have hinj := torusKnotCircleMap_injective h
  have hpq : (p : ℝ) ≠ 0 ∨ (q : ℝ) ≠ 0 := by
    by_contra h0
    push Not at h0
    have hp0 : p = 0 := Int.cast_eq_zero.mp h0.1
    have hq0 : q = 0 := Int.cast_eq_zero.mp h0.2
    rw [hp0, hq0] at h
    exact not_isCoprime_zero_zero h
  refine ⟨hsmooth.isImmersion_of_injective_mfderiv (by simp) fun z ↦ ?_,
    (hsmooth.continuous.isClosedEmbedding hinj).isEmbedding⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  refine TauCeti.injective_mfderiv_of_deriv_comp_circleExp_ne_zero
    (hsmooth.mdifferentiableAt (by simp)) ?_
  have hfun : torusKnotCircleMap p q ∘ Circle.exp = torusKnot3D p q :=
    funext (torusKnotCircleMap_exp p q)
  rw [hfun]
  exact norm_ne_zero_iff.mp (norm_deriv_torusKnot3D_pos hpq t).ne'

/-- The **`(p, q)`-torus knot in $\mathbb{R}^3$** for coprime integers `p, q`, bundled as a
`TauCeti.SmoothCircleEmbedding` into `EuclideanSpace ℝ (Fin 3)`. -/
def torusKnotEmbedding (p q : ℤ) (h : IsCoprime p q) :
    TauCeti.SmoothCircleEmbedding 𝓘(ℝ, E3) E3 :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (torusKnotCircleMap p q)
    (isSmoothEmbedding_torusKnotCircleMap h)

@[simp]
theorem torusKnotEmbedding_apply {p q : ℤ} (h : IsCoprime p q) (z : Circle) :
    torusKnotEmbedding p q h z = torusKnotCircleMap p q z := by
  rw [torusKnotEmbedding, TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply]

theorem torusKnotEmbedding_exp {p q : ℤ} (h : IsCoprime p q) (t : ℝ) :
    torusKnotEmbedding p q h (Circle.exp t) = torusKnot3D p q t := by
  simp

theorem torusSignedDist_torusKnotEmbedding {p q : ℤ} (h : IsCoprime p q) (z : Circle) :
    EuclideanGeometry.torusSignedDist 2 1 (torusKnotEmbedding p q h z) = 0 := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  simpa using torusSignedDist_torusKnot3D p q t

theorem torusKnotEmbedding_ne_zAxis {p q : ℤ} (h : IsCoprime p q) (z : Circle) (α : ℝ) :
    torusKnotEmbedding p q h z ≠ zAxis α := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  simpa using torusKnot3D_ne_zAxis p q t α

/-! ### Electrostatic Potential and Electric Field Along Closed Curves -/

/-- The electrostatic potential $\Phi(x) = \int_0^{2\pi} \frac{\|r'(t)\|}{\|x - r(t)\|}\,dt$
of a uniform unit charge distributed along a parametrized curve $r : \mathbb{R} \to \mathbb{R}^3$.
-/
def curvePotential (r : ℝ → E3) (x : E3) : ℝ :=
  ∫ t in (0 : ℝ)..2 * Real.pi, ‖deriv r t‖ / ‖x - r t‖

theorem curvePotential_def (r : ℝ → E3) (x : E3) :
    curvePotential r x = ∫ t in (0 : ℝ)..2 * Real.pi, ‖deriv r t‖ / ‖x - r t‖ := by rfl

/-- The electrostatic field integral
$\int_0^{2\pi} \frac{\|r'(t)\|}{\|x - r(t)\|^3}(x - r(t))\,dt$ along $r$. Note that the
gradient of `curvePotential r` is `-curveFieldIntegral r x` (the physical electric field of a
positive charge is $-\nabla\Phi$). -/
def curveFieldIntegral (r : ℝ → E3) (x : E3) : E3 :=
  ∫ t in (0 : ℝ)..2 * Real.pi, (‖deriv r t‖ / ‖x - r t‖ ^ 3) • (x - r t)

theorem curveFieldIntegral_def (r : ℝ → E3) (x : E3) :
    curveFieldIntegral r x =
      ∫ t in (0 : ℝ)..2 * Real.pi, (‖deriv r t‖ / ‖x - r t‖ ^ 3) • (x - r t) := by rfl

/-- The electrostatic potential of the $(p, q)$-torus knot parametrization at $x \in \mathbb{R}^3$.
-/
def torusKnotPotential (p q : ℝ) (x : E3) : ℝ :=
  curvePotential (torusKnot3D p q) x

theorem torusKnotPotential_def (p q : ℝ) (x : E3) :
    torusKnotPotential p q x =
      ∫ t in (0 : ℝ)..2 * Real.pi,
        ‖deriv (torusKnot3D p q) t‖ / ‖x - torusKnot3D p q t‖ := by rfl

/-- The electrostatic field integral of the $(p, q)$-torus knot parametrization at $x$. -/
def torusKnotFieldIntegral (p q : ℝ) (x : E3) : E3 :=
  curveFieldIntegral (torusKnot3D p q) x

theorem torusKnotFieldIntegral_def (p q : ℝ) (x : E3) :
    torusKnotFieldIntegral p q x =
      ∫ t in (0 : ℝ)..2 * Real.pi,
        (‖deriv (torusKnot3D p q) t‖ / ‖x - torusKnot3D p q t‖ ^ 3) •
          (x - torusKnot3D p q t) := by rfl

/-- Arc length of the $(p, q)$-torus knot parametrization over $[0, 2\pi]$. -/
def torusKnotLength (p q : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..2 * Real.pi, ‖deriv (torusKnot3D p q) t‖

theorem torusKnotLength_def (p q : ℝ) :
    torusKnotLength p q = ∫ t in (0 : ℝ)..2 * Real.pi, ‖deriv (torusKnot3D p q) t‖ := by rfl

/-! #### Reparametrization Invariance and Isometry Equivariance -/

private lemma deriv_comp_of_c1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ → E} {φ : ℝ → ℝ} (hr_c1 : ContDiff ℝ 1 r) (hφ_c1 : ContDiff ℝ 1 φ) (t : ℝ) :
    deriv (r ∘ φ) t = deriv φ t • deriv r (φ t) := by
  have hr_diff : Differentiable ℝ r := hr_c1.differentiable one_ne_zero
  have hφ_diff : Differentiable ℝ φ := hφ_c1.differentiable one_ne_zero
  have hcomp := (hr_diff (φ t)).hasFDerivAt.comp_hasDerivAt t (hφ_diff t).hasDerivAt
  simpa [ContinuousLinearMap.smulRight_apply] using hcomp.deriv

private lemma deriv_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ → E} (hr_per : Function.Periodic r (2 * Real.pi)) (u : ℝ) :
    deriv r (u + 2 * Real.pi) = deriv r u := by
  have h1 : r ∘ (fun s ↦ s + 2 * Real.pi) = r := funext hr_per
  have h2 := congrFun (congrArg deriv h1) u
  simpa [Function.comp_def, deriv_comp_add_const] using h2

private lemma integral_deriv_smul_periodic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ → ℝ} {g : ℝ → F} (hφ_c1 : ContDiff ℝ 1 φ) (hg_cont : Continuous g)
    (hg_per : Function.Periodic g (2 * Real.pi))
    (hφ_shift : φ (2 * Real.pi) = φ 0 + 2 * Real.pi) :
    (∫ t in (0 : ℝ)..2 * Real.pi, deriv φ t • (g ∘ φ) t) =
      ∫ u in (0 : ℝ)..2 * Real.pi, g u := by
  have hφ_diff : Differentiable ℝ φ := hφ_c1.differentiable one_ne_zero
  have hφ'_cont : Continuous (deriv φ) := hφ_c1.continuous_deriv le_rfl
  have hcov := intervalIntegral.integral_deriv_smul_comp' (a := 0) (b := 2 * Real.pi)
    (f := φ) (f' := deriv φ) (g := g) (fun t _ ↦ (hφ_diff t).hasDerivAt)
    hφ'_cont.continuousOn hg_cont.continuousOn
  rw [hcov, hφ_shift]
  simpa [zero_add] using hg_per.intervalIntegral_add_eq (φ 0) 0

private lemma neg_integral_deriv_smul_periodic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ → ℝ} {g : ℝ → F} (hφ_c1 : ContDiff ℝ 1 φ) (hg_cont : Continuous g)
    (hg_per : Function.Periodic g (2 * Real.pi))
    (hφ_shift : φ (2 * Real.pi) = φ 0 - 2 * Real.pi) :
    -(∫ t in (0 : ℝ)..2 * Real.pi, deriv φ t • (g ∘ φ) t) =
      ∫ u in (0 : ℝ)..2 * Real.pi, g u := by
  have hφ_diff : Differentiable ℝ φ := hφ_c1.differentiable one_ne_zero
  have hφ'_cont : Continuous (deriv φ) := hφ_c1.continuous_deriv le_rfl
  have hcov := intervalIntegral.integral_deriv_smul_comp' (a := 0) (b := 2 * Real.pi)
    (f := φ) (f' := deriv φ) (g := g) (fun t _ ↦ (hφ_diff t).hasDerivAt)
    hφ'_cont.continuousOn hg_cont.continuousOn
  rw [hcov, hφ_shift, intervalIntegral.integral_symm, neg_neg]
  simpa [sub_add_cancel, zero_add] using hg_per.intervalIntegral_add_eq (φ 0 - 2 * Real.pi) 0

private lemma continuous_curvePotentialIntegrand {r : ℝ → E3} (hr_c1 : ContDiff ℝ 1 r)
    {x : E3} (havoid : ∀ t, r t ≠ x) :
    Continuous fun u ↦ ‖deriv r u‖ / ‖x - r u‖ := by
  refine (hr_c1.continuous_deriv le_rfl).norm.div (continuous_const.sub hr_c1.continuous).norm
    fun u ↦ ?_
  exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (havoid u).symm)

private lemma continuous_curveFieldIntegrand {r : ℝ → E3} (hr_c1 : ContDiff ℝ 1 r)
    {x : E3} (havoid : ∀ t, r t ≠ x) :
    Continuous fun u ↦ (‖deriv r u‖ / ‖x - r u‖ ^ 3) • (x - r u) := by
  have hc : Continuous (fun u ↦ ‖deriv r u‖ / ‖x - r u‖ ^ 3) :=
    (hr_c1.continuous_deriv le_rfl).norm.div
      ((continuous_const.sub hr_c1.continuous).norm.pow 3) fun u ↦
      pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (havoid u).symm))
  exact hc.smul (continuous_const.sub hr_c1.continuous)

/-- Orientation-preserving $C^1$ reparametrization invariance of `curvePotential`. -/
theorem curvePotential_comp_of_deriv_nonneg {r : ℝ → E3} {φ : ℝ → ℝ} {x : E3}
    (hr_per : Function.Periodic r (2 * Real.pi))
    (hr_c1 : ContDiff ℝ 1 r)
    (hφ_c1 : ContDiff ℝ 1 φ)
    (hφ_mono : ∀ t ∈ Ioo 0 (2 * Real.pi), 0 ≤ deriv φ t)
    (hφ_shift : φ (2 * Real.pi) = φ 0 + 2 * Real.pi)
    (havoid : ∀ t, r t ≠ x) :
    curvePotential (r ∘ φ) x = curvePotential r x := by
  let g : ℝ → ℝ := fun u ↦ ‖deriv r u‖ / ‖x - r u‖
  have hg_cont : Continuous g := continuous_curvePotentialIntegrand hr_c1 havoid
  have hg_per : Function.Periodic g (2 * Real.pi) := fun u ↦ by
    simp [g, hr_per u, deriv_periodic hr_per u]
  rw [curvePotential_def, curvePotential_def]
  have hint_congr :
      (∫ t in (0 : ℝ)..2 * Real.pi, ‖deriv (r ∘ φ) t‖ / ‖x - (r ∘ φ) t‖) =
        ∫ t in (0 : ℝ)..2 * Real.pi, deriv φ t • (g ∘ φ) t := by
    refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
    have ht' : t ∈ Ioo 0 (2 * Real.pi) := by simpa [uIoo_of_le Real.two_pi_pos.le] using ht
    rw [deriv_comp_of_c1 hr_c1 hφ_c1 t, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ_mono t ht')]
    simp [g, smul_eq_mul, mul_div_assoc]
  rw [hint_congr]
  exact integral_deriv_smul_periodic hφ_c1 hg_cont hg_per hφ_shift

/-- Orientation-reversing $C^1$ reparametrization invariance of `curvePotential`. -/
theorem curvePotential_comp_of_deriv_nonpos {r : ℝ → E3} {φ : ℝ → ℝ} {x : E3}
    (hr_per : Function.Periodic r (2 * Real.pi))
    (hr_c1 : ContDiff ℝ 1 r)
    (hφ_c1 : ContDiff ℝ 1 φ)
    (hφ_anti : ∀ t ∈ Ioo 0 (2 * Real.pi), deriv φ t ≤ 0)
    (hφ_shift : φ (2 * Real.pi) = φ 0 - 2 * Real.pi)
    (havoid : ∀ t, r t ≠ x) :
    curvePotential (r ∘ φ) x = curvePotential r x := by
  let g : ℝ → ℝ := fun u ↦ ‖deriv r u‖ / ‖x - r u‖
  have hg_cont : Continuous g := continuous_curvePotentialIntegrand hr_c1 havoid
  have hg_per : Function.Periodic g (2 * Real.pi) := fun u ↦ by
    simp [g, hr_per u, deriv_periodic hr_per u]
  rw [curvePotential_def, curvePotential_def]
  have hint_congr :
      (∫ t in (0 : ℝ)..2 * Real.pi, ‖deriv (r ∘ φ) t‖ / ‖x - (r ∘ φ) t‖) =
        -(∫ t in (0 : ℝ)..2 * Real.pi, deriv φ t • (g ∘ φ) t) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
    have ht' : t ∈ Ioo 0 (2 * Real.pi) := by simpa [uIoo_of_le Real.two_pi_pos.le] using ht
    rw [deriv_comp_of_c1 hr_c1 hφ_c1 t, norm_smul, Real.norm_eq_abs, abs_of_nonpos (hφ_anti t ht')]
    simp only [g, Function.comp_apply, smul_eq_mul, neg_mul]
    ring
  rw [hint_congr]
  exact neg_integral_deriv_smul_periodic hφ_c1 hg_cont hg_per hφ_shift

/-- Orientation-preserving $C^1$ reparametrization invariance of `curveFieldIntegral`. -/
theorem curveFieldIntegral_comp_of_deriv_nonneg {r : ℝ → E3} {φ : ℝ → ℝ} {x : E3}
    (hr_per : Function.Periodic r (2 * Real.pi))
    (hr_c1 : ContDiff ℝ 1 r)
    (hφ_c1 : ContDiff ℝ 1 φ)
    (hφ_mono : ∀ t ∈ Ioo 0 (2 * Real.pi), 0 ≤ deriv φ t)
    (hφ_shift : φ (2 * Real.pi) = φ 0 + 2 * Real.pi)
    (havoid : ∀ t, r t ≠ x) :
    curveFieldIntegral (r ∘ φ) x = curveFieldIntegral r x := by
  let g : ℝ → E3 := fun u ↦ (‖deriv r u‖ / ‖x - r u‖ ^ 3) • (x - r u)
  have hg_cont : Continuous g := continuous_curveFieldIntegrand hr_c1 havoid
  have hg_per : Function.Periodic g (2 * Real.pi) := fun u ↦ by
    simp [g, hr_per u, deriv_periodic hr_per u]
  rw [curveFieldIntegral_def, curveFieldIntegral_def]
  have hint_congr :
      (∫ t in (0 : ℝ)..2 * Real.pi,
          (‖deriv (r ∘ φ) t‖ / ‖x - (r ∘ φ) t‖ ^ 3) • (x - (r ∘ φ) t)) =
        ∫ t in (0 : ℝ)..2 * Real.pi, deriv φ t • (g ∘ φ) t := by
    refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
    have ht' : t ∈ Ioo 0 (2 * Real.pi) := by simpa [uIoo_of_le Real.two_pi_pos.le] using ht
    rw [deriv_comp_of_c1 hr_c1 hφ_c1 t, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ_mono t ht'),
      mul_div_assoc, mul_smul]
    rfl
  rw [hint_congr]
  exact integral_deriv_smul_periodic hφ_c1 hg_cont hg_per hφ_shift

/-- Orientation-reversing $C^1$ reparametrization invariance of `curveFieldIntegral`. -/
theorem curveFieldIntegral_comp_of_deriv_nonpos {r : ℝ → E3} {φ : ℝ → ℝ} {x : E3}
    (hr_per : Function.Periodic r (2 * Real.pi))
    (hr_c1 : ContDiff ℝ 1 r)
    (hφ_c1 : ContDiff ℝ 1 φ)
    (hφ_anti : ∀ t ∈ Ioo 0 (2 * Real.pi), deriv φ t ≤ 0)
    (hφ_shift : φ (2 * Real.pi) = φ 0 - 2 * Real.pi)
    (havoid : ∀ t, r t ≠ x) :
    curveFieldIntegral (r ∘ φ) x = curveFieldIntegral r x := by
  let g : ℝ → E3 := fun u ↦ (‖deriv r u‖ / ‖x - r u‖ ^ 3) • (x - r u)
  have hg_cont : Continuous g := continuous_curveFieldIntegrand hr_c1 havoid
  have hg_per : Function.Periodic g (2 * Real.pi) := fun u ↦ by
    simp [g, hr_per u, deriv_periodic hr_per u]
  rw [curveFieldIntegral_def, curveFieldIntegral_def]
  have hint_congr :
      (∫ t in (0 : ℝ)..2 * Real.pi,
          (‖deriv (r ∘ φ) t‖ / ‖x - (r ∘ φ) t‖ ^ 3) • (x - (r ∘ φ) t)) =
        -(∫ t in (0 : ℝ)..2 * Real.pi, deriv φ t • (g ∘ φ) t) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
    have ht' : t ∈ Ioo 0 (2 * Real.pi) := by simpa [uIoo_of_le Real.two_pi_pos.le] using ht
    rw [deriv_comp_of_c1 hr_c1 hφ_c1 t, norm_smul, Real.norm_eq_abs, abs_of_nonpos (hφ_anti t ht'),
      mul_div_assoc, mul_smul, neg_smul]
    rfl
  rw [hint_congr]
  exact neg_integral_deriv_smul_periodic hφ_c1 hg_cont hg_per hφ_shift

private lemma deriv_linearIsometryEquiv_comp (Q : E3 ≃ₗᵢ[ℝ] E3) (r : ℝ → E3) (t : ℝ) :
    deriv (Q ∘ r) t = Q (deriv r t) := by
  by_cases hr : DifferentiableAt ℝ r t
  · exact (Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      hr.hasDerivAt).deriv
  · have hnot : ¬ DifferentiableAt ℝ (Q ∘ r) t := by
      intro hq
      have hcomp : DifferentiableAt ℝ (fun s ↦ Q.symm (Q (r s))) t :=
        (Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
          t hq.hasDerivAt).differentiableAt
      have hfun : (fun s ↦ Q.symm (Q (r s))) = r := funext fun s ↦ Q.symm_apply_apply (r s)
      rw [hfun] at hcomp
      exact hr hcomp
    rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hr, map_zero]

/-- Rigid linear isometries preserve `curvePotential`. -/
theorem curvePotential_linearIsometryEquiv (Q : E3 ≃ₗᵢ[ℝ] E3) (r : ℝ → E3) (x : E3) :
    curvePotential (Q ∘ r) (Q x) = curvePotential r x := by
  rw [curvePotential_def, curvePotential_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [deriv_linearIsometryEquiv_comp Q r t, Q.norm_map, Function.comp_apply, ← map_sub, Q.norm_map]

/-- Rigid linear isometries are equivariant on `curveFieldIntegral`. -/
theorem curveFieldIntegral_linearIsometryEquiv (Q : E3 ≃ₗᵢ[ℝ] E3) (r : ℝ → E3) (x : E3)
    (hr_int : IntervalIntegrable
      (fun t ↦ (‖deriv r t‖ / ‖x - r t‖ ^ 3) • (x - r t)) volume 0 (2 * Real.pi)) :
    curveFieldIntegral (Q ∘ r) (Q x) = Q (curveFieldIntegral r x) := by
  have hL : (Q.toContinuousLinearEquiv.toContinuousLinearMap) (curveFieldIntegral r x) =
      Q (curveFieldIntegral r x) := rfl
  rw [curveFieldIntegral_def, ← hL, curveFieldIntegral_def,
    ← Q.toContinuousLinearEquiv.toContinuousLinearMap.intervalIntegral_comp_comm hr_int]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [Function.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, map_smul, ← map_sub,
    deriv_linearIsometryEquiv_comp Q r t, Q.norm_map]

/-! #### Rigorous Gradient Relation: $\nabla \Phi(x) = -\int \frac{x - r(t)}{\|x - r(t)\|^3}
\|r'(t)\|\,dt$ -/

private lemma hasFDerivAt_inv_norm_sub (a x : E3) (hx : x ≠ a) :
    HasFDerivAt (fun y : E3 ↦ ‖y - a‖⁻¹)
      ((-(‖x - a‖ ^ 3)⁻¹) • innerSL ℝ (x - a)) x := by
  have hne : x - a ≠ 0 := sub_ne_zero.mpr hx
  have hn : 0 < ‖x - a‖ := norm_pos_iff.mpr hne
  have hsub : HasFDerivAt (fun y : E3 ↦ y - a) (ContinuousLinearMap.id ℝ E3) x :=
    (hasFDerivAt_id x).sub_const a
  have hsq : HasFDerivAt (fun y : E3 ↦ ‖y - a‖ ^ 2) (2 • innerSL ℝ (x - a)) x := by
    have hd := (hasStrictFDerivAt_norm_sq (x - a)).hasFDerivAt.comp x hsub
    simpa [Function.comp_def] using hd
  have hrpow := hsq.rpow_const (p := (-1 / 2 : ℝ)) (Or.inl (pow_ne_zero 2 hn.ne'))
  have heq : (fun y : E3 ↦ ‖y - a‖⁻¹) = fun y : E3 ↦ (‖y - a‖ ^ 2) ^ (-1 / 2 : ℝ) := by
    ext y
    rw [← Real.rpow_natCast ‖y - a‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
    rw [Real.rpow_neg_one]
  rw [heq]
  convert hrpow using 1
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  have hpow : (‖x - a‖ ^ 2) ^ ((-1 / 2 : ℝ) - 1) = (‖x - a‖ ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast ‖x - a‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [hpow]
  ring

/-- **Differentiation under the integral sign for `curvePotential`.** For any $C^1$ curve
`r : ℝ → E3` and any point `x₀` avoiding `r '' [0, 2π]`, `curvePotential r` has gradient
`-curveFieldIntegral r x₀` at `x₀`. -/
theorem hasGradientAt_curvePotential {r : ℝ → E3} (hr : ContDiff ℝ 1 r) {x₀ : E3}
    (havoid : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), r t ≠ x₀) :
    HasGradientAt (curvePotential r) (-curveFieldIntegral r x₀) x₀ := by
  have hr_cont : Continuous r := hr.continuous
  have hr'_cont : Continuous (deriv r) := hr.continuous_deriv le_rfl
  have hdist_cont : Continuous (fun t : ℝ ↦ ‖x₀ - r t‖) :=
    (continuous_const.sub hr_cont).norm
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, le_rfl, Real.two_pi_pos.le⟩ : (Icc (0 : ℝ) (2 * Real.pi)).Nonempty)
    hdist_cont.continuousOn
  set δ : ℝ := ‖x₀ - r t₀‖
  have hδ : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr (havoid t₀ ht₀).symm)
  let s : Set E3 := Metric.ball x₀ (δ / 2)
  have hs : s ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ (half_pos hδ)
  have hball_lb : ∀ x ∈ s, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), δ / 2 ≤ ‖x - r t‖ := by
    intro x hx t ht
    have h1 : δ ≤ ‖x₀ - r t‖ := hmin ht
    have h2 : ‖x₀ - x‖ < δ / 2 := by simpa [s, dist_eq_norm, norm_sub_rev] using hx
    have htri := norm_add_le (x₀ - x) (x - r t)
    have hsub : (x₀ - x) + (x - r t) = x₀ - r t := by abel
    rw [hsub] at htri
    linarith
  let F : E3 → ℝ → ℝ := fun x t ↦ ‖deriv r t‖ / ‖x - r t‖
  let F' : E3 → ℝ → E3 →L[ℝ] ℝ := fun x t ↦
    (-(‖deriv r t‖ / ‖x - r t‖ ^ 3)) • innerSL ℝ (x - r t)
  have hF_cont : ∀ x ∈ s, ContinuousOn (F x) (Icc 0 (2 * Real.pi)) := fun x hx t ht ↦ by
    have hne : ‖x - r t‖ ≠ 0 := (lt_of_lt_of_le (half_pos hδ) (hball_lb x hx t ht)).ne'
    exact (hr'_cont.norm.continuousAt.div
      ((continuous_const.sub hr_cont).norm.continuousAt) hne).continuousWithinAt
  have hF_meas : ∀ᶠ x in 𝓝 x₀,
      AEStronglyMeasurable (F x) (volume.restrict (Ι 0 (2 * Real.pi))) := by
    refine Filter.Eventually.mono hs fun x hx ↦ ?_
    have hIcc : uIoc 0 (2 * Real.pi) ⊆ Icc 0 (2 * Real.pi) := by
      rw [uIoc_of_le Real.two_pi_pos.le]
      exact Ioc_subset_Icc_self
    exact ((hF_cont x hx).mono hIcc).aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (F x₀) volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le Real.two_pi_pos.le]
    exact (hF_cont x₀ (Metric.mem_ball_self (half_pos hδ))).integrableOn_Icc
  have hF'_cont : ContinuousOn (F' x₀) (Icc 0 (2 * Real.pi)) := fun t ht ↦ by
    have hne : ‖x₀ - r t‖ ^ 3 ≠ 0 :=
      pow_ne_zero 3 (lt_of_lt_of_le (half_pos hδ)
        (hball_lb x₀ (Metric.mem_ball_self (half_pos hδ)) t ht)).ne'
    have hcoef : ContinuousAt (fun u ↦ -(‖deriv r u‖ / ‖x₀ - r u‖ ^ 3)) t :=
      (hr'_cont.norm.continuousAt.div
        (((continuous_const.sub hr_cont).norm.pow 3).continuousAt) hne).neg
    have hdual : ContinuousAt (fun u ↦ innerSL ℝ (x₀ - r u)) t :=
      ((innerSL ℝ : E3 →L[ℝ] StrongDual ℝ E3).continuous.comp
        (continuous_const.sub hr_cont)).continuousAt
    exact (hcoef.smul hdual).continuousWithinAt
  have hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (Ι 0 (2 * Real.pi))) := by
    have hIcc : uIoc 0 (2 * Real.pi) ⊆ Icc 0 (2 * Real.pi) := by
      rw [uIoc_of_le Real.two_pi_pos.le]
      exact Ioc_subset_Icc_self
    exact (hF'_cont.mono hIcc).aestronglyMeasurable measurableSet_Ioc
  let bound : ℝ → ℝ := fun t ↦ ‖deriv r t‖ / (δ / 2) ^ 2
  have hbound_int : IntervalIntegrable bound volume 0 (2 * Real.pi) :=
    (hr'_cont.norm.div_const ((δ / 2) ^ 2)).intervalIntegrable 0 (2 * Real.pi)
  have h_bound : ∀ᵐ t ∂volume.restrict (Ι 0 (2 * Real.pi)), ∀ x ∈ s, ‖F' x t‖ ≤ bound t := by
    refine (ae_restrict_mem measurableSet_uIoc).mono fun t ht x hx ↦ ?_
    rw [uIoc_of_le Real.two_pi_pos.le] at ht
    have hlb : δ / 2 ≤ ‖x - r t‖ := hball_lb x hx t (Ioc_subset_Icc_self ht)
    have hpos : 0 < ‖x - r t‖ := lt_of_lt_of_le (half_pos hδ) hlb
    have hnorm_dual : ‖innerSL ℝ (x - r t)‖ ≤ ‖x - r t‖ := by
      rw [show innerSL ℝ (x - r t) = toDualMap ℝ E3 (x - r t) from rfl, LinearIsometry.norm_map]
    calc ‖F' x t‖
        = |-(‖deriv r t‖ / ‖x - r t‖ ^ 3)| * ‖innerSL ℝ (x - r t)‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (‖deriv r t‖ / ‖x - r t‖ ^ 3) * ‖x - r t‖ := by
          rw [abs_neg, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left hnorm_dual (by positivity)
      _ = ‖deriv r t‖ / ‖x - r t‖ ^ 2 := by
          field_simp [hpos.ne']
      _ ≤ ‖deriv r t‖ / (δ / 2) ^ 2 := by
          gcongr
  have h_diff : ∀ᵐ t ∂volume.restrict (Ι 0 (2 * Real.pi)),
      ∀ x ∈ s, HasFDerivAt (F · t) (F' x t) x := by
    refine (ae_restrict_mem measurableSet_uIoc).mono fun t ht x hx ↦ ?_
    rw [uIoc_of_le Real.two_pi_pos.le] at ht
    have hne : x ≠ r t := by
      intro h
      have hlb := hball_lb x hx t (Ioc_subset_Icc_self ht)
      rw [h, sub_self, norm_zero] at hlb
      linarith [half_pos hδ]
    have hd := (hasFDerivAt_inv_norm_sub (r t) x hne).const_mul ‖deriv r t‖
    have hfun : (fun y : E3 ↦ F y t) = fun y : E3 ↦ ‖deriv r t‖ * ‖y - r t‖⁻¹ := by
      ext y; simp [F, div_eq_mul_inv]
    rw [hfun]
    convert hd using 1
    ext v
    simp only [F', smul_apply, smul_eq_mul, innerSL_apply_apply]
    ring
  have hfderiv := _root_.hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (μ := volume) (F := F) (F' := F') (a := 0) (b := 2 * Real.pi)
    hs hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  have hint_vec : IntervalIntegrable
      (fun t ↦ (‖deriv r t‖ / ‖x₀ - r t‖ ^ 3) • (x₀ - r t)) volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le Real.two_pi_pos.le]
    refine ContinuousOn.integrableOn_Icc fun t ht ↦ ?_
    have hne : ‖x₀ - r t‖ ^ 3 ≠ 0 :=
      pow_ne_zero 3 (lt_of_lt_of_le (half_pos hδ)
        (hball_lb x₀ (Metric.mem_ball_self (half_pos hδ)) t ht)).ne'
    have hcoef : ContinuousAt (fun u ↦ ‖deriv r u‖ / ‖x₀ - r u‖ ^ 3) t :=
      hr'_cont.norm.continuousAt.div
        (((continuous_const.sub hr_cont).norm.pow 3).continuousAt) hne
    exact (hcoef.smul (continuous_const.sub hr_cont).continuousAt).continuousWithinAt
  have hL : (∫ t in (0 : ℝ)..2 * Real.pi, F' x₀ t) =
      toDual ℝ E3 (-curveFieldIntegral r x₀) := by
    let Ldual : E3 →L[ℝ] StrongDual ℝ E3 :=
      (toDual ℝ E3).toLinearIsometry.toContinuousLinearMap
    have htoDual :
        (fun t ↦ F' x₀ t) =
          fun t ↦ Ldual (-((‖deriv r t‖ / ‖x₀ - r t‖ ^ 3) • (x₀ - r t))) := by
      ext t v
      change -(‖deriv r t‖ / ‖x₀ - r t‖ ^ 3) * ⟪x₀ - r t, v⟫ =
        ⟪-((‖deriv r t‖ / ‖x₀ - r t‖ ^ 3) • (x₀ - r t)), v⟫
      rw [inner_neg_left, inner_smul_left]
      simp
    have hcomm := Ldual.intervalIntegral_comp_comm
      (f := fun t ↦ -((‖deriv r t‖ / ‖x₀ - r t‖ ^ 3) • (x₀ - r t))) hint_vec.neg
    rw [htoDual, hcomm, intervalIntegral.integral_neg]
    rfl
  rw [hasGradientAt_iff_hasFDerivAt, ← hL]
  exact hfderiv

theorem gradient_curvePotential {r : ℝ → E3} (hr : ContDiff ℝ 1 r) {x : E3}
    (havoid : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), r t ≠ x) :
    gradient (curvePotential r) x = -curveFieldIntegral r x :=
  (hasGradientAt_curvePotential hr havoid).gradient

theorem hasGradientAt_torusKnotPotential (p q : ℝ) {x : E3}
    (havoid : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), torusKnot3D p q t ≠ x) :
    HasGradientAt (torusKnotPotential p q) (-torusKnotFieldIntegral p q x) x :=
  hasGradientAt_curvePotential (contDiff_torusKnot3D p q) havoid

theorem gradient_torusKnotPotential (p q : ℝ) {x : E3}
    (havoid : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), torusKnot3D p q t ≠ x) :
    gradient (torusKnotPotential p q) x = -torusKnotFieldIntegral p q x :=
  (hasGradientAt_torusKnotPotential p q havoid).gradient

theorem hasGradientAt_torusKnotPotential_zAxis (p q α : ℝ) :
    HasGradientAt (torusKnotPotential p q) (-torusKnotFieldIntegral p q (zAxis α)) (zAxis α) :=
  hasGradientAt_torusKnotPotential p q fun t _ ↦ torusKnot3D_ne_zAxis p q t α

theorem gradient_torusKnotPotential_zAxis (p q α : ℝ) :
    gradient (torusKnotPotential p q) (zAxis α) = -torusKnotFieldIntegral p q (zAxis α) :=
  (hasGradientAt_torusKnotPotential_zAxis p q α).gradient

/-! ### Reduced Axial Integrals, Rotational Symmetry, and Length Comparisons -/

/-- The reduced `[0, 2π]` length integral after substituting `u = q * t` (valid for integer `q`).
-/
def reducedTorusKnotLength (p q : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..2 * Real.pi, Real.sqrt (q ^ 2 + p ^ 2 * (2 + Real.cos u) ^ 2)

theorem reducedTorusKnotLength_def (p q : ℝ) :
    reducedTorusKnotLength p q =
      ∫ u in (0 : ℝ)..2 * Real.pi, Real.sqrt (q ^ 2 + p ^ 2 * (2 + Real.cos u) ^ 2) := by rfl

/-- The reduced `[0, 2π]` axial electric potential integral at `(0, 0, α)`. -/
def reducedAxialPotential (p q α : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..2 * Real.pi,
    Real.sqrt ((q ^ 2 + p ^ 2 * (2 + Real.cos u) ^ 2) /
      (α ^ 2 + 2 * α * Real.sin u + 5 + 4 * Real.cos u))

theorem reducedAxialPotential_def (p q α : ℝ) :
    reducedAxialPotential p q α =
      ∫ u in (0 : ℝ)..2 * Real.pi,
        Real.sqrt ((q ^ 2 + p ^ 2 * (2 + Real.cos u) ^ 2) /
          (α ^ 2 + 2 * α * Real.sin u + 5 + 4 * Real.cos u)) := by rfl

/-- The reduced `[0, 2π]` axial ($z$-component) field integral at `(0, 0, α)`. -/
def reducedAxialFieldZ (p q α : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..2 * Real.pi,
    (α + Real.sin u) * Real.sqrt (q ^ 2 + p ^ 2 * (2 + Real.cos u) ^ 2) /
      (α ^ 2 + 2 * α * Real.sin u + 5 + 4 * Real.cos u) ^ (3 / 2 : ℝ)

theorem reducedAxialFieldZ_def (p q α : ℝ) :
    reducedAxialFieldZ p q α =
      ∫ u in (0 : ℝ)..2 * Real.pi,
        (α + Real.sin u) * Real.sqrt (q ^ 2 + p ^ 2 * (2 + Real.cos u) ^ 2) /
          (α ^ 2 + 2 * α * Real.sin u + 5 + 4 * Real.cos u) ^ (3 / 2 : ℝ) := by rfl

theorem torusKnotLength_eq_integral_sqrt (p q : ℝ) :
    torusKnotLength p q =
      ∫ t in (0 : ℝ)..2 * Real.pi, Real.sqrt (q ^ 2 + p ^ 2 * (2 + Real.cos (q * t)) ^ 2) := by
  rw [torusKnotLength_def]
  exact intervalIntegral.integral_congr fun t _ ↦ norm_deriv_torusKnot3D p q t

private lemma integral_comp_int_mul_periodic (g : ℝ → ℝ) (hg_cont : Continuous g)
    (hg_per : Function.Periodic g (2 * Real.pi)) {q : ℤ} (hq : q ≠ 0) :
    (∫ t in (0 : ℝ)..2 * Real.pi, g ((q : ℝ) * t)) =
      ∫ u in (0 : ℝ)..2 * Real.pi, g u := by
  have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
  have hmul := intervalIntegral.integral_comp_mul_left g hq' (a := 0) (b := 2 * Real.pi)
  have hper := hg_per.intervalIntegral_add_zsmul_eq q 0 fun a b ↦ hg_cont.intervalIntegrable a b
  simp only [zero_add, zsmul_eq_mul, mul_zero] at hmul hper
  rw [hper, smul_eq_mul] at hmul
  calc ∫ t in (0 : ℝ)..2 * Real.pi, g ((q : ℝ) * t)
      = (q : ℝ)⁻¹ * ((q : ℝ) * ∫ u in (0 : ℝ)..2 * Real.pi, g u) := by
        simpa [mul_comm (q : ℝ)] using hmul
    _ = ∫ u in (0 : ℝ)..2 * Real.pi, g u := by field_simp [hq']

theorem torusKnotLength_eq_reduced (p : ℝ) {q : ℤ} (hq : q ≠ 0) :
    torusKnotLength p q = reducedTorusKnotLength p q := by
  rw [torusKnotLength_eq_integral_sqrt, reducedTorusKnotLength]
  let g : ℝ → ℝ := fun u ↦ Real.sqrt ((q : ℝ) ^ 2 + p ^ 2 * (2 + Real.cos u) ^ 2)
  have hg_per : Function.Periodic g (2 * Real.pi) := fun u ↦ by simp [g, Real.cos_add_two_pi]
  exact integral_comp_int_mul_periodic g (by fun_prop) hg_per hq

theorem torusKnotLength_eq_reduced_Icc_pi (p : ℝ) {q : ℤ} (hq : q ≠ 0) :
    torusKnotLength p q =
      ∫ u in -Real.pi..Real.pi, Real.sqrt ((q : ℝ) ^ 2 + p ^ 2 * (2 + Real.cos u) ^ 2) := by
  rw [torusKnotLength_eq_reduced p hq, reducedTorusKnotLength]
  let g : ℝ → ℝ := fun u ↦ Real.sqrt ((q : ℝ) ^ 2 + p ^ 2 * (2 + Real.cos u) ^ 2)
  have hg_per : Function.Periodic g (2 * Real.pi) := fun u ↦ by simp [g, Real.cos_add_two_pi]
  simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using
    hg_per.intervalIntegral_add_eq 0 (-Real.pi)

/-- Explicit integral formula for `torusKnotPotential p q (zAxis α)`. -/
theorem torusKnotPotential_zAxis_eq_integral (p q α : ℝ) :
    torusKnotPotential p q (zAxis α) =
      ∫ t in (0 : ℝ)..2 * Real.pi,
        Real.sqrt ((q ^ 2 + p ^ 2 * (2 + Real.cos (q * t)) ^ 2) /
          (α ^ 2 + 2 * α * Real.sin (q * t) + 5 + 4 * Real.cos (q * t))) := by
  rw [torusKnotPotential_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hdist_pos : 0 < ‖zAxis α - torusKnot3D p q t‖ :=
    lt_of_lt_of_le zero_lt_one (one_le_dist_zAxis_torusKnot3D p q t α)
  rw [norm_deriv_torusKnot3D, ← Real.sqrt_sq hdist_pos.le, norm_sq_zAxis_sub_torusKnot3D,
    Real.sqrt_div (by positivity)]

/-- For nonzero integer $q$, `torusKnotPotential p q (zAxis α)` reduces to `reducedAxialPotential`
via $u = qt$. -/
theorem torusKnotPotential_zAxis_eq_reduced (p : ℝ) {q : ℤ} (hq : q ≠ 0) (α : ℝ) :
    torusKnotPotential p q (zAxis α) = reducedAxialPotential p q α := by
  rw [torusKnotPotential_zAxis_eq_integral, reducedAxialPotential]
  let g : ℝ → ℝ := fun u ↦
    Real.sqrt (((q : ℝ) ^ 2 + p ^ 2 * (2 + Real.cos u) ^ 2) /
      (α ^ 2 + 2 * α * Real.sin u + 5 + 4 * Real.cos u))
  have hg_per : Function.Periodic g (2 * Real.pi) := fun u ↦ by
    simp [g, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hg_cont : Continuous g := by
    refine Continuous.sqrt ?_
    refine Continuous.div (by fun_prop) (by fun_prop) fun u ↦ (axialDistSq_pos α u).ne'
  exact integral_comp_int_mul_periodic g hg_cont hg_per hq

theorem torusKnotPotential_zAxis_eq_reduced_Icc_pi (p : ℝ) {q : ℤ} (hq : q ≠ 0) (α : ℝ) :
    torusKnotPotential p q (zAxis α) =
      ∫ u in -Real.pi..Real.pi,
        Real.sqrt (((q : ℝ) ^ 2 + p ^ 2 * (2 + Real.cos u) ^ 2) /
          (α ^ 2 + 2 * α * Real.sin u + 5 + 4 * Real.cos u)) := by
  rw [torusKnotPotential_zAxis_eq_reduced p hq α, reducedAxialPotential]
  let g : ℝ → ℝ := fun u ↦
    Real.sqrt (((q : ℝ) ^ 2 + p ^ 2 * (2 + Real.cos u) ^ 2) /
      (α ^ 2 + 2 * α * Real.sin u + 5 + 4 * Real.cos u))
  have hg_per : Function.Periodic g (2 * Real.pi) := fun u ↦ by
    simp [g, Real.cos_add_two_pi, Real.sin_add_two_pi]
  simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using
    hg_per.intervalIntegral_add_eq 0 (-Real.pi)

/-- Exact integral formula for the $z$-component of `torusKnotFieldIntegral p q (zAxis α)`. -/
theorem torusKnotFieldIntegral_zAxis_coord2 (p q α : ℝ) :
    torusKnotFieldIntegral p q (zAxis α) 2 =
      ∫ t in (0 : ℝ)..2 * Real.pi,
        (α + Real.sin (q * t)) * Real.sqrt (q ^ 2 + p ^ 2 * (2 + Real.cos (q * t)) ^ 2) /
          (α ^ 2 + 2 * α * Real.sin (q * t) + 5 + 4 * Real.cos (q * t)) ^ (3 / 2 : ℝ) := by
  let proj2 : E3 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2
  have hproj : proj2 (torusKnotFieldIntegral p q (zAxis α)) =
      torusKnotFieldIntegral p q (zAxis α) 2 := rfl
  have hint : IntervalIntegrable
      (fun t ↦ (‖deriv (torusKnot3D p q) t‖ / ‖zAxis α - torusKnot3D p q t‖ ^ 3) •
        (zAxis α - torusKnot3D p q t)) volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le Real.two_pi_pos.le]
    refine Continuous.integrableOn_Icc ?_
    have hr'_cont : Continuous (deriv (torusKnot3D p q)) :=
      (contDiff_torusKnot3D p q (n := 1)).continuous_deriv le_rfl
    have hc : Continuous (fun t ↦ ‖deriv (torusKnot3D p q) t‖ /
        ‖zAxis α - torusKnot3D p q t‖ ^ 3) :=
      hr'_cont.norm.div ((continuous_const.sub
        (contDiff_torusKnot3D p q (n := 1)).continuous).norm.pow 3) fun t ↦
        pow_ne_zero 3 (lt_of_lt_of_le zero_lt_one (one_le_dist_zAxis_torusKnot3D p q t α)).ne'
    exact hc.smul (continuous_const.sub (contDiff_torusKnot3D p q (n := 1)).continuous)
  rw [← hproj, torusKnotFieldIntegral_def, ← proj2.intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hdist_nonneg : 0 ≤ ‖zAxis α - torusKnot3D p q t‖ := norm_nonneg _
  have hpow : ‖zAxis α - torusKnot3D p q t‖ ^ 3 =
      (α ^ 2 + 2 * α * Real.sin (q * t) + 5 + 4 * Real.cos (q * t)) ^ (3 / 2 : ℝ) := by
    rw [← norm_sq_zAxis_sub_torusKnot3D p q t α,
      ← Real.rpow_natCast ‖zAxis α - torusKnot3D p q t‖ 2, ← Real.rpow_mul hdist_nonneg]
    norm_num
  change ((‖deriv (torusKnot3D p q) t‖ / ‖zAxis α - torusKnot3D p q t‖ ^ 3) •
      (zAxis α - torusKnot3D p q t)) 2 = _
  simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sub, Pi.sub_apply,
    zAxis_apply_two, torusKnot3D_apply_two, sub_neg_eq_add, norm_deriv_torusKnot3D, hpow]
  ring

/-- For nonzero integer $q$, the $z$-component of `torusKnotFieldIntegral p q (zAxis α)` equals
`reducedAxialFieldZ p q α`. -/
theorem torusKnotFieldIntegral_zAxis_coord2_eq_reduced (p : ℝ) {q : ℤ} (hq : q ≠ 0) (α : ℝ) :
    torusKnotFieldIntegral p q (zAxis α) 2 = reducedAxialFieldZ p q α := by
  rw [torusKnotFieldIntegral_zAxis_coord2, reducedAxialFieldZ]
  let g : ℝ → ℝ := fun u ↦
    (α + Real.sin u) * Real.sqrt ((q : ℝ) ^ 2 + p ^ 2 * (2 + Real.cos u) ^ 2) /
      (α ^ 2 + 2 * α * Real.sin u + 5 + 4 * Real.cos u) ^ (3 / 2 : ℝ)
  have hg_per : Function.Periodic g (2 * Real.pi) := fun u ↦ by
    simp [g, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hg_cont : Continuous g := by
    refine Continuous.div ?_ (Continuous.rpow_const (by fun_prop) fun u ↦ ?_) fun u ↦ ?_
    · exact (continuous_const.add Real.continuous_sin).mul (Continuous.sqrt (by fun_prop))
    · exact Or.inl (axialDistSq_pos α u).ne'
    · exact (Real.rpow_pos_of_pos (axialDistSq_pos α u) _).ne'
  exact integral_comp_int_mul_periodic g hg_cont hg_per hq

/-- Homogeneity of `reducedTorusKnotLength` and `reducedAxialPotential` under positive scaling
`(p, q) ↦ (c * p, c * q)`. -/
theorem reducedTorusKnotLength_smul {c : ℝ} (hc : 0 ≤ c) (p q : ℝ) :
    reducedTorusKnotLength (c * p) (c * q) = c * reducedTorusKnotLength p q := by
  rw [reducedTorusKnotLength, reducedTorusKnotLength, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [show (c * q) ^ 2 + (c * p) ^ 2 * (2 + Real.cos u) ^ 2 =
      c ^ 2 * (q ^ 2 + p ^ 2 * (2 + Real.cos u) ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem reducedAxialPotential_smul {c : ℝ} (hc : 0 ≤ c) (p q α : ℝ) :
    reducedAxialPotential (c * p) (c * q) α = c * reducedAxialPotential p q α := by
  rw [reducedAxialPotential, reducedAxialPotential, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hnum : (c * q) ^ 2 + (c * p) ^ 2 * (2 + Real.cos u) ^ 2 =
      c ^ 2 * (q ^ 2 + p ^ 2 * (2 + Real.cos u) ^ 2) := by ring
  rw [hnum, mul_div_assoc, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem reducedAxialFieldZ_smul {c : ℝ} (hc : 0 ≤ c) (p q α : ℝ) :
    reducedAxialFieldZ (c * p) (c * q) α = c * reducedAxialFieldZ p q α := by
  rw [reducedAxialFieldZ, reducedAxialFieldZ, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hnum : (c * q) ^ 2 + (c * p) ^ 2 * (2 + Real.cos u) ^ 2 =
      c ^ 2 * (q ^ 2 + p ^ 2 * (2 + Real.cos u) ^ 2) := by ring
  rw [hnum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  ring

theorem reducedAxialPotential_div_reducedLength_smul {c : ℝ} (hc : 0 < c) (p q α : ℝ) :
    reducedAxialPotential (c * p) (c * q) α / reducedTorusKnotLength (c * p) (c * q) =
      reducedAxialPotential p q α / reducedTorusKnotLength p q := by
  rw [reducedAxialPotential_smul hc.le, reducedTorusKnotLength_smul hc.le,
    mul_div_mul_left _ _ hc.ne']

/-- Axial symmetry: for integer frequencies `p, q : ℤ` with `q ≠ 0`, `torusKnotFieldIntegral p q
(zAxis α)` is fixed by axial rotation through `2π * p / q`. -/
theorem zRotation_torusKnotFieldIntegral_zAxis (p : ℤ) {q : ℤ} (hq : q ≠ 0) (α : ℝ) :
    Electromagnetism.zRotation (2 * Real.pi * p / q) (torusKnotFieldIntegral p q (zAxis α)) =
      torusKnotFieldIntegral p q (zAxis α) := by
  have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
  have hr_int : IntervalIntegrable
      (fun t ↦ (‖deriv (torusKnot3D p q) t‖ / ‖zAxis α - torusKnot3D p q t‖ ^ 3) •
        (zAxis α - torusKnot3D p q t)) volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le Real.two_pi_pos.le]
    refine Continuous.integrableOn_Icc ?_
    have hr'_cont : Continuous (deriv (torusKnot3D p q)) :=
      (contDiff_torusKnot3D p q (n := 1)).continuous_deriv le_rfl
    have hc : Continuous (fun t ↦ ‖deriv (torusKnot3D p q) t‖ /
        ‖zAxis α - torusKnot3D p q t‖ ^ 3) :=
      hr'_cont.norm.div ((continuous_const.sub
        (contDiff_torusKnot3D p q (n := 1)).continuous).norm.pow 3) fun t ↦
        pow_ne_zero 3 (lt_of_lt_of_le zero_lt_one (one_le_dist_zAxis_torusKnot3D p q t α)).ne'
    exact hc.smul (continuous_const.sub (contDiff_torusKnot3D p q (n := 1)).continuous)
  have heq_shift :
      ((Electromagnetism.zRotation (2 * Real.pi * p / q) : E3 → E3) ∘ torusKnot3D p q) =
        fun t ↦ torusKnot3D p q (t + 2 * Real.pi / q) :=
    funext fun t ↦ (torusKnot3D_add_two_pi_div p q hq' t).symm
  have h1 := curveFieldIntegral_linearIsometryEquiv
    (Electromagnetism.zRotation (2 * Real.pi * p / q)) (torusKnot3D p q) (zAxis α) hr_int
  rw [heq_shift, zRotation_zAxis] at h1
  have h2 := curveFieldIntegral_comp_of_deriv_nonneg
    (r := torusKnot3D p q) (φ := fun t ↦ t + 2 * Real.pi / q) (x := zAxis α)
    (periodic_torusKnot3D p q) (contDiff_torusKnot3D p q) (contDiff_id.add contDiff_const)
    (fun t _ ↦ by simp) (by simp [add_comm]) (fun t ↦ torusKnot3D_ne_zAxis p q t α)
  exact h1.symm.trans h2

/-- Invariance of `torusKnotPotential` under the axial symmetry rotation `zRotation (2π * p / q)`
for integer frequencies `p, q : ℤ` with `q ≠ 0`. -/
theorem torusKnotPotential_zRotation_invariant (p : ℤ) {q : ℤ} (hq : q ≠ 0) (x : E3)
    (havoid : ∀ t, torusKnot3D p q t ≠ x) :
    torusKnotPotential p q (Electromagnetism.zRotation (2 * Real.pi * p / q) x) =
      torusKnotPotential p q x := by
  have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
  have heq_shift :
      ((Electromagnetism.zRotation (2 * Real.pi * p / q) : E3 → E3) ∘ torusKnot3D p q) =
        fun t ↦ torusKnot3D p q (t + 2 * Real.pi / q) :=
    funext fun t ↦ (torusKnot3D_add_two_pi_div p q hq' t).symm
  have havoid_Q : ∀ t, torusKnot3D p q t ≠
      Electromagnetism.zRotation (2 * Real.pi * p / q) x := fun t ht ↦ by
    have hshift := torusKnot3D_add_two_pi_div p q hq' (t - 2 * Real.pi / q)
    rw [sub_add_cancel] at hshift
    exact havoid (t - 2 * Real.pi / q)
      ((Electromagnetism.zRotation (2 * Real.pi * p / q)).injective
        (ht.symm.trans hshift).symm)
  have h1 := curvePotential_linearIsometryEquiv
    (Electromagnetism.zRotation (2 * Real.pi * p / q)) (torusKnot3D p q) x
  rw [heq_shift] at h1
  calc torusKnotPotential p q (Electromagnetism.zRotation (2 * Real.pi * p / q) x)
      = curvePotential (fun t ↦ torusKnot3D p q (t + 2 * Real.pi / q))
          (Electromagnetism.zRotation (2 * Real.pi * p / q) x) :=
        (curvePotential_comp_of_deriv_nonneg (periodic_torusKnot3D p q)
          (contDiff_torusKnot3D p q) (contDiff_id.add contDiff_const)
          (fun t _ ↦ by simp) (by simp [add_comm]) havoid_Q).symm
    _ = torusKnotPotential p q x := h1

/-- The `(2, 3)` and `(3, 2)` torus knots are topologically equivalent but have strictly different
arc lengths in this parametrization: `torusKnotLength 2 3 < torusKnotLength 3 2`. -/
theorem torusKnotLength_two_three_lt_three_two :
    torusKnotLength 2 3 < torusKnotLength 3 2 := by
  rw [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, show (3 : ℝ) = ((3 : ℤ) : ℝ) by norm_num,
    torusKnotLength_eq_reduced (p := ((2 : ℤ) : ℝ)) (q := (3 : ℤ)) (by decide),
    torusKnotLength_eq_reduced (p := ((3 : ℤ) : ℝ)) (q := (2 : ℤ)) (by decide),
    reducedTorusKnotLength, reducedTorusKnotLength]
  let f : ℝ → ℝ := fun u ↦
    Real.sqrt (((3 : ℤ) : ℝ) ^ 2 + ((2 : ℤ) : ℝ) ^ 2 * (2 + Real.cos u) ^ 2)
  let g : ℝ → ℝ := fun u ↦
    Real.sqrt (((2 : ℤ) : ℝ) ^ 2 + ((3 : ℤ) : ℝ) ^ 2 * (2 + Real.cos u) ^ 2)
  have hf_cont : Continuous f := by fun_prop
  have hg_cont : Continuous g := by fun_prop
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    Real.two_pi_pos hf_cont.continuousOn hg_cont.continuousOn (fun u _ ↦ ?_)
    ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, ?_⟩
  · refine Real.sqrt_le_sqrt ?_
    have hcos : 1 ≤ (2 + Real.cos u) ^ 2 := by nlinarith [Real.neg_one_le_cos u]
    norm_num
    nlinarith
  · change f 0 < g 0
    simp only [f, g, Real.cos_zero]
    norm_num

end Papers.arxiv_2503_01104
