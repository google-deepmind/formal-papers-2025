module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Data.Rat.Lemmas

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery Asiryan, "On the Irreducibility of
   the Cuboid Polynomial $P_{a,u}(t)$", arXiv:2510.07643 (v2), https://arxiv.org/abs/2510.07643.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Definitions and Basic API for the Cuboid Polynomial $P_{a,u}(t)$

This module defines the cuboid (Euler) polynomial $P_{a,u}(t) \in \mathbb{Z}[t]$ of degree $8$,
its underlying quartic $Q(x)$ with $P_{a,u}(t) = Q(t^2)$, the necessary Diophantine condition
$(\star)$ for a $4+4$ factorization, and the auxiliary rational elliptic curves
$E_0 : y^2 = x(x+1)(x+9)$ and $E : y^2 = x^3 + x^2 - 24x + 36$ (LMFDB `48a3`) from
Valery Asiryan, *On the Irreducibility of the Cuboid Polynomial $P_{a,u}(t)$*,
`arXiv:2510.07643v2` (Sections 1–3 and 6).
-/

public section

namespace Papers.arxiv_2510_07643

open Polynomial

/-- The parameter $\Delta := u^2 - a^2$ attached to integers $a, u$. -/
@[expose] def cuboidDelta (a u : ℤ) : ℤ := u ^ 2 - a ^ 2

@[simp]
lemma cuboidDelta_apply (a u : ℤ) : cuboidDelta a u = u ^ 2 - a ^ 2 := rfl

/-- The $t^6$-coefficient $A := 6\Delta$ of $P_{a,u}(t)$. -/
@[expose] def cuboidCoeffA (a u : ℤ) : ℤ := 6 * cuboidDelta a u

@[simp]
lemma cuboidCoeffA_apply (a u : ℤ) : cuboidCoeffA a u = 6 * cuboidDelta a u := rfl

/-- The $t^4$-coefficient $B := \Delta^2 - 2a^2 u^2$ of $P_{a,u}(t)$. -/
@[expose] def cuboidCoeffB (a u : ℤ) : ℤ := (cuboidDelta a u) ^ 2 - 2 * a ^ 2 * u ^ 2

@[simp]
lemma cuboidCoeffB_apply (a u : ℤ) :
    cuboidCoeffB a u = (cuboidDelta a u) ^ 2 - 2 * a ^ 2 * u ^ 2 := rfl

/-- The $t^2$-coefficient $C := -a^2 u^2 A$ of $P_{a,u}(t)$. -/
@[expose] def cuboidCoeffC (a u : ℤ) : ℤ := -(a ^ 2 * u ^ 2) * cuboidCoeffA a u

@[simp]
lemma cuboidCoeffC_apply (a u : ℤ) :
    cuboidCoeffC a u = -(a ^ 2 * u ^ 2) * cuboidCoeffA a u := rfl

/-- The constant term $D := a^4 u^4$ of $P_{a,u}(t)$. -/
@[expose] def cuboidCoeffD (a u : ℤ) : ℤ := a ^ 4 * u ^ 4

@[simp]
lemma cuboidCoeffD_apply (a u : ℤ) : cuboidCoeffD a u = a ^ 4 * u ^ 4 := rfl

/-- The quartic polynomial $Q(x) := x^4 + A x^3 + B x^2 + C x + D \in \mathbb{Z}[x]$ satisfying
$P_{a,u}(t) = Q(t^2)$. -/
@[expose] noncomputable def cuboidQuartic (a u : ℤ) : Polynomial ℤ :=
  X ^ 4 + C (cuboidCoeffA a u) * X ^ 3 + C (cuboidCoeffB a u) * X ^ 2 +
    C (cuboidCoeffC a u) * X + C (cuboidCoeffD a u)

lemma cuboidQuartic_def (a u : ℤ) :
    cuboidQuartic a u =
      X ^ 4 + C (cuboidCoeffA a u) * X ^ 3 + C (cuboidCoeffB a u) * X ^ 2 +
        C (cuboidCoeffC a u) * X + C (cuboidCoeffD a u) := rfl

@[simp]
lemma cuboidQuartic_eval (a u x : ℤ) :
    (cuboidQuartic a u).eval x =
      x ^ 4 + cuboidCoeffA a u * x ^ 3 + cuboidCoeffB a u * x ^ 2 +
        cuboidCoeffC a u * x + cuboidCoeffD a u := by
  simp [cuboidQuartic_def]

/-- The even monic degree-$8$ cuboid polynomial
$P_{a,u}(t) := t^8 + A t^6 + B t^4 + C t^2 + D \in \mathbb{Z}[t]$. -/
@[expose] noncomputable def cuboidPoly (a u : ℤ) : Polynomial ℤ :=
  X ^ 8 + C (cuboidCoeffA a u) * X ^ 6 + C (cuboidCoeffB a u) * X ^ 4 +
    C (cuboidCoeffC a u) * X ^ 2 + C (cuboidCoeffD a u)

lemma cuboidPoly_def (a u : ℤ) :
    cuboidPoly a u =
      X ^ 8 + C (cuboidCoeffA a u) * X ^ 6 + C (cuboidCoeffB a u) * X ^ 4 +
        C (cuboidCoeffC a u) * X ^ 2 + C (cuboidCoeffD a u) := rfl

@[simp]
lemma cuboidPoly_eval (a u t : ℤ) :
    (cuboidPoly a u).eval t =
      t ^ 8 + cuboidCoeffA a u * t ^ 6 + cuboidCoeffB a u * t ^ 4 +
        cuboidCoeffC a u * t ^ 2 + cuboidCoeffD a u := by
  simp [cuboidPoly_def]

/-- Identity $P_{a,u}(t) = Q(t^2)$ expressing $P_{a,u}$ as a composition with $X^2$. -/
lemma cuboidPoly_eq_comp_X_sq (a u : ℤ) :
    cuboidPoly a u = (cuboidQuartic a u).comp (X ^ 2) := by
  simp only [cuboidPoly_def, cuboidQuartic_def, add_comp, X_pow_comp, C_comp, mul_comp, X_comp]
  ring

/-- Evenness of $P_{a,u}$: $P_{a,u}(-t) = P_{a,u}(t)$ in $\mathbb{Z}[t]$. -/
lemma cuboidPoly_comp_neg_X (a u : ℤ) :
    (cuboidPoly a u).comp (-X) = cuboidPoly a u := by
  simp only [cuboidPoly_def, add_comp, X_pow_comp, C_comp, mul_comp]
  ring

/-- $P_{a,u}(t)$ is monic of degree $8$. -/
lemma cuboidPoly_monic (a u : ℤ) : (cuboidPoly a u).Monic := by
  rw [cuboidPoly_def]
  monicity!

@[simp]
lemma cuboidPoly_natDegree (a u : ℤ) : (cuboidPoly a u).natDegree = 8 := by
  rw [cuboidPoly_def]
  compute_degree!

@[simp]
lemma cuboidPoly_coeff_zero (a u : ℤ) :
    (cuboidPoly a u).coeff 0 = cuboidCoeffD a u := by
  simp [cuboidPoly_def, coeff_zero_eq_eval_zero]

/-- Since $P_{a,u}(t)$ is monic, it is primitive in $\mathbb{Z}[t]$
($\mathrm{cont}(P_{a,u}) = 1$). -/
lemma cuboidPoly_isPrimitive (a u : ℤ) : (cuboidPoly a u).IsPrimitive :=
  (cuboidPoly_monic a u).isPrimitive

/-- For distinct positive integers $a, u$, $\Delta = u^2 - a^2 \neq 0$. -/
lemma cuboidDelta_ne_zero {a u : ℤ} (ha : 0 < a) (hu : 0 < u) (hne : a ≠ u) :
    cuboidDelta a u ≠ 0 := by
  intro h
  have hsq : u ^ 2 = a ^ 2 := sub_eq_zero.mp h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | hneg
  · exact hne rfl
  · linarith

/-- The necessary Diophantine equation $(\star)$ for a $4+4$ factorization:
$(X^2 - 8\Delta^2)(X^2 - 9\Delta^2) = 4 a^2 u^2 X^2$. -/
@[expose] def starEquation (a u X : ℤ) : Prop :=
  (X ^ 2 - 8 * (cuboidDelta a u) ^ 2) * (X ^ 2 - 9 * (cuboidDelta a u) ^ 2) =
    4 * a ^ 2 * u ^ 2 * X ^ 2

@[simp]
lemma starEquation_iff (a u X : ℤ) :
    starEquation a u X ↔
      (X ^ 2 - 8 * (cuboidDelta a u) ^ 2) * (X ^ 2 - 9 * (cuboidDelta a u) ^ 2) =
        4 * a ^ 2 * u ^ 2 * X ^ 2 := Iff.rfl

/-- The auxiliary rational elliptic curve $E_0 : y^2 = x(x+1)(x+9) = x^3 + 10x^2 + 9x$. -/
@[expose] def cuboidEllipticCurve : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := 10
  a₃ := 0
  a₄ := 9
  a₆ := 0

@[simp]
lemma cuboidEllipticCurve_equation_iff (x y : ℚ) :
    cuboidEllipticCurve.toAffine.Equation x y ↔ y ^ 2 = x * (x + 1) * (x + 9) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [cuboidEllipticCurve, WeierstrassCurve.toAffine]
  constructor <;> intro h <;> linear_combination h

instance cuboidEllipticCurve_isElliptic : cuboidEllipticCurve.IsElliptic where
  isUnit := by
    have hΔ : cuboidEllipticCurve.Δ = 82944 := by
      simp only [cuboidEllipticCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      norm_num
    rw [hΔ]
    norm_num

/-- The minimal integral Weierstrass model $E : y^2 = x^3 + x^2 - 24x + 36$ (LMFDB `48a3`)
$\mathbb{Q}$-isomorphic to $E_0$. -/
@[expose] def cuboidMinimalEllipticCurve : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := 1
  a₃ := 0
  a₄ := -24
  a₆ := 36

@[simp]
lemma cuboidMinimalEllipticCurve_equation_iff (x y : ℚ) :
    cuboidMinimalEllipticCurve.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + x ^ 2 - 24 * x + 36 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [cuboidMinimalEllipticCurve, WeierstrassCurve.toAffine]
  constructor <;> intro h <;> linear_combination h

instance cuboidMinimalEllipticCurve_isElliptic : cuboidMinimalEllipticCurve.IsElliptic where
  isUnit := by
    have hΔ : cuboidMinimalEllipticCurve.Δ = 82944 := by
      simp only [cuboidMinimalEllipticCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      norm_num
    rw [hΔ]
    norm_num

end Papers.arxiv_2510_07643
