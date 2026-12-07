module

public import Papers.arxiv_2510_07643.Defs
public import Papers.arxiv_2510_07643.ArithmeticHelpers
public import Papers.arxiv_2510_07643.BiquadraticDescent
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange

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
# Mordell–Weil Group of the Auxiliary Elliptic Curve $E_0 : y^2 = x(x+1)(x+9)$

This module establishes the minimal Weierstrass model isomorphism between
$E_0 : y^2 = x(x+1)(x+9)$ and $E : y^2 = x^3 + x^2 - 24x + 36$ (LMFDB `48a3`), and proves
unconditionally via elementary 2-descent and infinite descent that the rational Mordell–Weil group
is purely torsion of order $8$:
$$E_0(\mathbb{Q}) = \{O, (0, 0), (-1, 0), (-9, 0), (3, \pm 12), (-3, \pm 6)\}
\simeq \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}.$$
Consequently, $(0, 0)$ is the unique rational point on $E_0$ whose $x$-coordinate is a rational
square.

## Main declarations

* `cuboidMinimalVariableChange`: the admissible variable change $(u, r, s, t) = (1, -3, 0, 0)$
  mapping $E_0$ to the minimal model $E$.
* `cuboidMinimalPointEquiv`: explicit additive group isomorphism
  $E_0(\mathbb{Q}) \simeq+ E(\mathbb{Q})$.
* `addOrderOf_pointT0`, `addOrderOf_pointT1`, `addOrderOf_pointT9`, `addOrderOf_pointP3`,
  `addOrderOf_pointPm3`: exact additive orders ($2$ and $4$) of the rational torsion points on
  $E_0$.
* `cuboidEllipticCurve_rat_point_classification`: classification of all rational solutions to
  $y^2 = x(x+1)(x+9)$.
* `cuboidEllipticCurvePointEquiv`, `cuboidEllipticCurve_point_equiv`,
  `cuboidMinimalEllipticCurve_point_equiv`: the group isomorphisms
  $E_0(\mathbb{Q}) \simeq+ \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$ and
  $E(\mathbb{Q}) \simeq+ \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$.
* `cuboidEllipticCurve_torsion_eq_top`, `cuboidEllipticCurve_torsion_eq_set`,
  `cuboidEllipticCurve_torsion_equiv`: complete determination of the torsion subgroup of
  $E_0(\mathbb{Q})$.
* `cuboidEllipticCurve_finrank_eq_zero`, `cuboidMinimalEllipticCurve_finrank_eq_zero`: rank zero
  ($\mathrm{rank}_{\mathbb{Z}} E_0(\mathbb{Q}) = \mathrm{rank}_{\mathbb{Z}} E(\mathbb{Q}) = 0$).
* `cuboidEllipticCurve_no_square_x`: proof that $(0, 0)$ is the sole rational point with $x = r^2$.

## Source correspondence

* Valery Asiryan, *On the Irreducibility of the Cuboid Polynomial $P_{a,u}(t)$*,
  `arXiv:2510.07643v2`, Section 3 (`prop:torsion-E0`, `thm:rank-zero`, `cor:no-square-x`).

## Source notes

* In `prop:torsion-E0` (line 518 of `cuboid_conjecture_1.tex`), the text writes
  `2(-3, 6) = (-1, 0)`. On $E_0 : y^2 = x^3 + 10x^2 + 9x$, the tangent at $(-3, 6)$ has slope
  $-2$, giving $2 \cdot (-3, 6) = (0, 0)$ and $(3, 12) - (-3, 6) = (-1, 0)$; the group
  isomorphism $E_0(\mathbb{Q}) \simeq \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$ holds
  unchanged with generators $(-1, 0)$ of order $2$ and $(3, 12)$ of order $4$.
-/

public section

namespace Papers.arxiv_2510_07643

open WeierstrassCurve WeierstrassCurve.Affine

/-! ### Minimal Weierstrass Model Isomorphism -/

private lemma cuboidEllipticCurve_def : cuboidEllipticCurve = ⟨0, 10, 0, 9, 0⟩ := rfl

private lemma cuboidMinimalEllipticCurve_def :
    cuboidMinimalEllipticCurve = ⟨0, 1, 0, -24, 36⟩ := rfl

/-- The admissible linear change of variables `(u, r, s, t) = (1, -3, 0, 0)` (corresponding to
`x = x' - 3`, `y = y'`) sending `cuboidEllipticCurve` to `cuboidMinimalEllipticCurve`. -/
@[expose] def cuboidMinimalVariableChange : VariableChange ℚ := ⟨1, -3, 0, 0⟩

/-- Applying `cuboidMinimalVariableChange` to `cuboidEllipticCurve` yields
`cuboidMinimalEllipticCurve`. -/
lemma cuboidMinimalVariableChange_smul :
    cuboidMinimalVariableChange • cuboidEllipticCurve = cuboidMinimalEllipticCurve := by
  rw [variableChange_def, cuboidEllipticCurve_def, cuboidMinimalEllipticCurve_def]
  ext <;> simp only [cuboidMinimalVariableChange, inv_one, Units.val_one] <;> norm_num

/-- `cuboidEllipticCurve` and `cuboidMinimalEllipticCurve` have the same `j`-invariant. -/
lemma cuboidEllipticCurve_j_eq : cuboidEllipticCurve.j = cuboidMinimalEllipticCurve.j := by
  simpa only [cuboidMinimalVariableChange_smul] using
    (variableChange_j cuboidEllipticCurve cuboidMinimalVariableChange).symm

/-- Explicit additive group isomorphism between the rational points of `cuboidEllipticCurve`
and its minimal integral model `cuboidMinimalEllipticCurve` (`48a3`) via `(x, y) ↦ (x + 3, y)`. -/
noncomputable def cuboidMinimalPointEquiv :
    cuboidEllipticCurve.toAffine.Point ≃+ cuboidMinimalEllipticCurve.toAffine.Point :=
  (Point.addEquivVariableChange cuboidEllipticCurve cuboidMinimalVariableChange).symm.trans
    (cuboidMinimalVariableChange_smul ▸ AddEquiv.refl _)

/-! ### Explicit Rational Torsion Points on $E_0$ -/

private lemma mkE0_ns {x y : ℚ} (h : y ^ 2 = x * (x + 1) * (x + 9)) :
    cuboidEllipticCurve.toAffine.Nonsingular x y :=
  equation_iff_nonsingular.mp ((cuboidEllipticCurve_equation_iff x y).mpr h)

/-- The 2-torsion point `T₀ = (0, 0)` on `cuboidEllipticCurve`. -/
noncomputable def pointT0 : cuboidEllipticCurve.toAffine.Point :=
  Point.some (W' := cuboidEllipticCurve.toAffine) 0 0 (mkE0_ns (by norm_num))

/-- The 2-torsion point `T₁ = (-1, 0)` on `cuboidEllipticCurve`. -/
noncomputable def pointT1 : cuboidEllipticCurve.toAffine.Point :=
  Point.some (W' := cuboidEllipticCurve.toAffine) (-1) 0 (mkE0_ns (by norm_num))

/-- The 2-torsion point `T₉ = (-9, 0)` on `cuboidEllipticCurve`. -/
noncomputable def pointT9 : cuboidEllipticCurve.toAffine.Point :=
  Point.some (W' := cuboidEllipticCurve.toAffine) (-9) 0 (mkE0_ns (by norm_num))

/-- The 4-torsion point `P₃ = (3, 12)` on `cuboidEllipticCurve`. -/
noncomputable def pointP3 : cuboidEllipticCurve.toAffine.Point :=
  Point.some (W' := cuboidEllipticCurve.toAffine) 3 12 (mkE0_ns (by norm_num))

/-- The 4-torsion point `P₋₃ = (-3, 6)` on `cuboidEllipticCurve`. -/
noncomputable def pointPm3 : cuboidEllipticCurve.toAffine.Point :=
  Point.some (W' := cuboidEllipticCurve.toAffine) (-3) 6 (mkE0_ns (by norm_num))

/-- `2 • T₀ = 0` on `cuboidEllipticCurve`. -/
lemma two_nsmul_pointT0 : 2 • pointT0 = 0 := by
  rw [two_nsmul]; exact Point.add_of_Y_eq rfl (by rw [cuboidEllipticCurve_def]; simp)

/-- `2 • T₁ = 0` on `cuboidEllipticCurve`. -/
lemma two_nsmul_pointT1 : 2 • pointT1 = 0 := by
  rw [two_nsmul]; exact Point.add_of_Y_eq rfl (by rw [cuboidEllipticCurve_def]; simp)

/-- `2 • T₉ = 0` on `cuboidEllipticCurve`. -/
lemma two_nsmul_pointT9 : 2 • pointT9 = 0 := by
  rw [two_nsmul]; exact Point.add_of_Y_eq rfl (by rw [cuboidEllipticCurve_def]; simp)

/-- `2 • (3, 12) = (0, 0)` on `cuboidEllipticCurve`. -/
lemma two_nsmul_pointP3 : 2 • pointP3 = pointT0 := by
  rw [two_nsmul]; change Point.some 3 12 _ + Point.some 3 12 _ = Point.some 0 0 _
  rw [Point.add_self_of_Y_ne (by rw [cuboidEllipticCurve_def]; simp; norm_num)]
  congr 1 <;>
    (rw [cuboidEllipticCurve_def]
     simp only [addX, addY, negAddY, negY, WeierstrassCurve.toAffine]; norm_num)

/-- `2 • (-3, 6) = (0, 0)` on `cuboidEllipticCurve`. -/
lemma two_nsmul_pointPm3 : 2 • pointPm3 = pointT0 := by
  rw [two_nsmul]; change Point.some (-3) 6 _ + Point.some (-3) 6 _ = Point.some 0 0 _
  rw [Point.add_self_of_Y_ne (by rw [cuboidEllipticCurve_def]; simp; norm_num)]
  congr 1 <;>
    (rw [cuboidEllipticCurve_def]
     simp only [addX, addY, negAddY, negY, WeierstrassCurve.toAffine]; norm_num)

private lemma addOrderOf_eq_two_of_two_nsmul {P : cuboidEllipticCurve.toAffine.Point}
    (h0 : P ≠ 0) (h2 : 2 • P = 0) : addOrderOf P = 2 := by
  have hdvd : addOrderOf P ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2
  have hle : addOrderOf P ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : addOrderOf P
  · exact absurd hdvd (by decide)
  · have h10 : 1 • P = 0 := h ▸ addOrderOf_nsmul_eq_zero (x := P)
    rw [one_smul] at h10; exact absurd h10 h0
  · rfl

/-- The point `T₀ = (0, 0)` has exact additive order `2` on `cuboidEllipticCurve`. -/
lemma addOrderOf_pointT0 : addOrderOf pointT0 = 2 :=
  addOrderOf_eq_two_of_two_nsmul (Point.some_ne_zero _) two_nsmul_pointT0

/-- The point `T₁ = (-1, 0)` has exact additive order `2` on `cuboidEllipticCurve`. -/
lemma addOrderOf_pointT1 : addOrderOf pointT1 = 2 :=
  addOrderOf_eq_two_of_two_nsmul (Point.some_ne_zero _) two_nsmul_pointT1

/-- The point `T₉ = (-9, 0)` has exact additive order `2` on `cuboidEllipticCurve`. -/
lemma addOrderOf_pointT9 : addOrderOf pointT9 = 2 :=
  addOrderOf_eq_two_of_two_nsmul (Point.some_ne_zero _) two_nsmul_pointT9

private lemma addOrderOf_eq_four_of_two_nsmul_eq_T0 {P : cuboidEllipticCurve.toAffine.Point}
    (h0 : P ≠ 0) (h2 : 2 • P = pointT0) : addOrderOf P = 4 := by
  have h4 : 4 • P = 0 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, mul_nsmul, h2, two_nsmul_pointT0]
  have hdvd : addOrderOf P ∣ 4 := addOrderOf_dvd_of_nsmul_eq_zero h4
  have hle : addOrderOf P ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : addOrderOf P
  · exact absurd hdvd (by decide)
  · have h10 : 1 • P = 0 := h ▸ addOrderOf_nsmul_eq_zero (x := P)
    rw [one_smul] at h10; exact absurd h10 h0
  · have h20 : 2 • P = 0 := h ▸ addOrderOf_nsmul_eq_zero (x := P)
    rw [h2] at h20
    exact absurd h20 (Point.some_ne_zero _)
  · norm_num at hdvd
  · rfl

/-- The point `P₃ = (3, 12)` has exact additive order `4` on `cuboidEllipticCurve`. -/
lemma addOrderOf_pointP3 : addOrderOf pointP3 = 4 :=
  addOrderOf_eq_four_of_two_nsmul_eq_T0 (Point.some_ne_zero _) two_nsmul_pointP3

/-- The point `P₋₃ = (-3, 6)` has exact additive order `4` on `cuboidEllipticCurve`. -/
lemma addOrderOf_pointPm3 : addOrderOf pointPm3 = 4 :=
  addOrderOf_eq_four_of_two_nsmul_eq_T0 (Point.some_ne_zero _) two_nsmul_pointPm3

/-- `(0, 0) + (-1, 0) = (-9, 0)` on `cuboidEllipticCurve`. -/
lemma pointT0_add_pointT1 : pointT0 + pointT1 = pointT9 := by
  change Point.some 0 0 _ + Point.some (-1) 0 _ = Point.some (-9) 0 _
  rw [Point.add_of_X_ne (by norm_num)]
  congr 1 <;>
    (rw [cuboidEllipticCurve_def]
     simp only [addX, addY, negAddY, slope_of_X_ne (by norm_num : (0 : ℚ) ≠ -1), negY,
       WeierstrassCurve.toAffine]; norm_num)

/-- `(3, 12) + (-3, 6) = (-9, 0)` on `cuboidEllipticCurve`. -/
lemma pointP3_add_pointPm3 : pointP3 + pointPm3 = pointT9 := by
  have hx : (3 : ℚ) ≠ -3 := by norm_num
  change Point.some 3 12 _ + Point.some (-3) 6 _ = Point.some (-9) 0 _
  rw [Point.add_of_X_ne hx]
  congr 1 <;>
    (rw [cuboidEllipticCurve_def]
     simp only [addX, addY, negAddY, slope_of_X_ne hx, negY, WeierstrassCurve.toAffine]; norm_num)

/-- `(3, 12) - (-3, 6) = (-1, 0)` on `cuboidEllipticCurve`. -/
lemma pointP3_sub_pointPm3 : pointP3 - pointPm3 = pointT1 := by
  have hx : (3 : ℚ) ≠ -3 := by norm_num
  change Point.some 3 12 _ - Point.some (-3) 6 _ = Point.some (-1) 0 _
  rw [sub_eq_add_neg, Point.neg_some, Point.add_of_X_ne hx]
  congr 1 <;>
    (rw [cuboidEllipticCurve_def]
     simp only [addX, addY, negAddY, slope_of_X_ne hx, negY, WeierstrassCurve.toAffine]; norm_num)

/-- `(0, 0) ≠ (-1, 0)` on `cuboidEllipticCurve`. -/
lemma pointT0_ne_pointT1 : pointT0 ≠ pointT1 := by
  intro h
  have hx := congr_arg (fun P : cuboidEllipticCurve.toAffine.Point ↦
    match P with | 0 => (0 : ℚ) | .some x _ _ => x) h
  dsimp only [pointT0, pointT1] at hx
  norm_num at hx

private lemma pointT1_add_pointP3 : pointT1 + pointP3 = pointPm3 := by
  have h1 : pointT1 + pointP3 = (pointP3 - pointPm3) + pointP3 := by rw [pointP3_sub_pointPm3]
  rw [h1, sub_add_eq_add_sub, ← two_nsmul, two_nsmul_pointP3]
  have h2 : pointT0 = 2 • pointPm3 := two_nsmul_pointPm3.symm
  rw [h2, two_nsmul, add_sub_cancel_right]

private lemma pointT1_sub_pointP3 : pointT1 - pointP3 = -pointPm3 := by
  have h1 : pointT1 = -pointT1 := by
    rw [eq_neg_iff_add_eq_zero, ← two_nsmul, two_nsmul_pointT1]
  rw [← neg_inj, neg_sub, sub_eq_add_neg, ← h1, neg_neg, add_comm pointP3 pointT1,
    pointT1_add_pointP3]

private lemma zmod2_val_cases (a : ZMod 2) : (a = 0 ∧ a.val = 0) ∨ (a = 1 ∧ a.val = 1) := by
  decide +revert

private lemma zmod4_val_cases (b : ZMod 4) :
    (b = 0 ∧ b.val = 0) ∨ (b = 1 ∧ b.val = 1) ∨ (b = 2 ∧ b.val = 2) ∨ (b = 3 ∧ b.val = 3) := by
  decide +revert

private noncomputable def zmod2ToE0 : ZMod 2 →+ cuboidEllipticCurve.toAffine.Point where
  toFun a := a.val • pointT1
  map_zero' := by simp
  map_add' a b := by
    rcases zmod2_val_cases a with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ <;>
      rcases zmod2_val_cases b with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
    · rw [zero_add, ha, zero_smul, add_zero]
    · rw [zero_add, ha, zero_smul, zero_add]
    · rw [add_zero, hb, zero_smul, add_zero]
    · rw [show ((1 : ZMod 2) + 1).val = 0 from rfl, ha, zero_smul, one_smul,
        ← two_nsmul, two_nsmul_pointT1]

private noncomputable def zmod4ToE0 : ZMod 4 →+ cuboidEllipticCurve.toAffine.Point where
  toFun b := b.val • pointP3
  map_zero' := by simp
  map_add' a b := by
    have h4 : (4 : ℕ) • pointP3 = 0 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, mul_nsmul, two_nsmul_pointP3, two_nsmul_pointT0]
    have hmod := Nat.div_add_mod (a.val + b.val) 4
    have hsum : (a.val + b.val) • pointP3 = ((a.val + b.val) % 4) • pointP3 := by
      conv_lhs => rw [← hmod, add_nsmul, mul_nsmul, h4, smul_zero, zero_add]
    rw [ZMod.val_add, ← hsum, add_nsmul]

private noncomputable def zmod2ProdZMod4ToE0 :
    ZMod 2 × ZMod 4 →+ cuboidEllipticCurve.toAffine.Point :=
  zmod2ToE0.coprod zmod4ToE0

private lemma zmod2ProdZMod4ToE0_apply (p : ZMod 2 × ZMod 4) :
    zmod2ProdZMod4ToE0 p = p.1.val • pointT1 + p.2.val • pointP3 := by
  simp only [zmod2ProdZMod4ToE0, AddMonoidHom.coprod_apply, zmod2ToE0, zmod4ToE0,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk]

/-! ### 2-Descent Coset Analysis and Main Classification Theorems -/

private lemma two_descent_factorization {x y : ℚ} (heq : y ^ 2 = x * (x + 1) * (x + 9))
    (hx0 : x ≠ 0) (hx1 : x ≠ -1) (hx9 : x ≠ -9) :
    ∃ (ε : ℤ) (α β : ℕ) (b z₁ z₂ z₃ : ℤ),
      (ε = 1 ∨ ε = -1) ∧ α ≤ 1 ∧ β ≤ 1 ∧
      0 < b ∧ 0 < z₁ ∧ 0 < z₂ ∧ 0 < z₃ ∧
      x = ((ε * (3 : ℤ) ^ β * z₁ ^ 2 : ℤ) : ℚ) / (b : ℚ) ^ 2 ∧
      IsCoprime (ε * (3 : ℤ) ^ β * z₁ ^ 2) b ∧
      ε * (3 : ℤ) ^ β * z₁ ^ 2 + b ^ 2 = ε * (2 : ℤ) ^ α * z₂ ^ 2 ∧
      ε * (3 : ℤ) ^ β * z₁ ^ 2 + 9 * b ^ 2 = (2 : ℤ) ^ α * (3 : ℤ) ^ β * z₃ ^ 2 := by
  set u : ℤ := x.num; set v : ℤ := (x.den : ℤ)
  have hv_pos : 0 < v := Nat.cast_pos.mpr x.pos
  have hv_ne : (v : ℚ) ≠ 0 := by exact_mod_cast hv_pos.ne'
  have hx_eq : x = (u : ℚ) / (v : ℚ) := (Rat.num_div_den x).symm
  have hu_ne : u ≠ 0 := Rat.num_ne_zero.mpr hx0
  have hu1_ne : u + v ≠ 0 := fun h => hx1 (by
    rw [hx_eq, div_eq_iff hv_ne]; exact_mod_cast show u = -1 * v by linarith only [h])
  have hu9_ne : u + 9 * v ≠ 0 := fun h => hx9 (by
    rw [hx_eq, div_eq_iff hv_ne]; exact_mod_cast show u = -9 * v by linarith only [h])
  have hM_rat : (y * (v : ℚ) ^ 2) ^ 2 = ((v * (u * (u + v) * (u + 9 * v)) : ℤ) : ℚ) := by
    push_cast; rw [show (y * (v : ℚ) ^ 2) ^ 2 = y ^ 2 * (v : ℚ) ^ 4 by ring, heq, hx_eq]; field_simp
  obtain ⟨M, hM⟩ := int_exists_sq_of_rat_sq hM_rat
  have hcop_uv : IsCoprime u v := Int.isCoprime_iff_gcd_eq_one.mpr x.reduced
  have hcop_v_u1 : IsCoprime v (u + v) := by
    convert IsCoprime.add_mul_left_right hcop_uv.symm 1 using 1; ring
  have hcop_v_u9 : IsCoprime v (u + 9 * v) := by
    convert IsCoprime.add_mul_left_right hcop_uv.symm 9 using 1; ring
  have hcop_v_rest : IsCoprime v (u * (u + v) * (u + 9 * v)) :=
    IsCoprime.mul_right (IsCoprime.mul_right hcop_uv.symm hcop_v_u1) hcop_v_u9
  have hrest_ne : u * (u + v) * (u + 9 * v) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hu_ne hu1_ne) hu9_ne
  obtain ⟨ε₀, b, N₁, hε₀, hb_pos, hN₁_pos, hv_eq, hrest_eq⟩ :=
    int_coprime_mul_eq_sq hv_pos.ne' hrest_ne hcop_v_rest hM.symm
  have hε₀1 : ε₀ = 1 := by
    rcases hε₀ with rfl | rfl <;> [rfl; nlinarith only [hv_eq, hv_pos, hb_pos]]
  subst hε₀1; rw [one_mul] at hv_eq hrest_eq
  have hcop_ub : IsCoprime u b := isCoprime_of_pow (m := 1) (n := 2) (by decide) (by decide)
    (by rw [← hv_eq, pow_one]; exact hcop_uv)
  obtain ⟨ε₁, w₁, _, hε₁, hw₁_pos, _, hu_gcd_eq, _⟩ :=
    int_mul_eq_sq_gcd (A := u) (B := (u + b ^ 2) * (u + 9 * b ^ 2)) (C := N₁) hu_ne
      (mul_ne_zero (by rwa [← hv_eq]) (by rwa [← hv_eq]))
      (by rw [← hv_eq, ← mul_assoc]; exact hrest_eq)
  set g₁ : ℤ := (Int.gcd u ((u + b ^ 2) * (u + 9 * b ^ 2)) : ℤ)
  have hg₁_pos : 0 < g₁ := Nat.cast_pos.mpr (Int.gcd_pos_of_ne_zero_left _ hu_ne)
  have hg₁_dvd_9 : g₁ ∣ 9 := ((hcop_ub.of_isCoprime_of_dvd_left
      (Int.gcd_dvd_left _ _)).pow_right (n := 4)).dvd_of_dvd_mul_right
    (by rw [show 9 * b ^ 4 = (u + b ^ 2) * (u + 9 * b ^ 2) - u * (u + 10 * b ^ 2) by ring]
        exact dvd_sub (Int.gcd_dvd_right _ _) (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _))
  have hfac_u : ∃ (β : ℕ) (z₁ : ℤ), β ≤ 1 ∧ 0 < z₁ ∧ u = ε₁ * (3 : ℤ) ^ β * z₁ ^ 2 := by
    have hle9 : g₁ ≤ 9 := Int.le_of_dvd (by decide) hg₁_dvd_9
    interval_cases g₁ <;> norm_num at hg₁_dvd_9
    · exact ⟨0, w₁, by decide, hw₁_pos, by rw [hu_gcd_eq]; ring⟩
    · exact ⟨1, w₁, by decide, hw₁_pos, by rw [hu_gcd_eq]; ring⟩
    · exact ⟨0, 3 * w₁, by decide, by positivity, by rw [hu_gcd_eq]; ring⟩
  obtain ⟨ε₂, w₂, _, hε₂, hw₂_pos, _, hu1_gcd_eq, _⟩ :=
    int_mul_eq_sq_gcd (A := u + b ^ 2) (B := u * (u + 9 * b ^ 2)) (C := N₁) (by rwa [← hv_eq])
      (mul_ne_zero hu_ne (by rwa [← hv_eq]))
      (by rw [← hv_eq, ← mul_assoc, mul_comm (u + v) u]; exact hrest_eq)
  set g₂ : ℤ := (Int.gcd (u + b ^ 2) (u * (u + 9 * b ^ 2)) : ℤ)
  have hg₂_pos : 0 < g₂ := Nat.cast_pos.mpr (Int.gcd_pos_of_ne_zero_left _ (by rwa [← hv_eq]))
  have hcop_u1b : IsCoprime (u + b ^ 2) b := by
    convert IsCoprime.add_mul_right_left hcop_ub b using 1; ring
  have hg₂_dvd_8 : g₂ ∣ 8 := ((hcop_u1b.of_isCoprime_of_dvd_left
      (Int.gcd_dvd_left _ _)).pow_right (n := 4)).dvd_of_dvd_mul_right
    (by rw [show 8 * b ^ 4 = (u + b ^ 2) * (u + 8 * b ^ 2) - u * (u + 9 * b ^ 2) by ring]
        exact dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _) (Int.gcd_dvd_right _ _))
  have hfac_u1 : ∃ (α : ℕ) (z₂ : ℤ), α ≤ 1 ∧ 0 < z₂ ∧ u + b ^ 2 = ε₂ * (2 : ℤ) ^ α * z₂ ^ 2 := by
    have hle8 : g₂ ≤ 8 := Int.le_of_dvd (by decide) hg₂_dvd_8
    interval_cases g₂ <;> norm_num at hg₂_dvd_8
    · exact ⟨0, w₂, by decide, hw₂_pos, by rw [hu1_gcd_eq]; ring⟩
    · exact ⟨1, w₂, by decide, hw₂_pos, by rw [hu1_gcd_eq]; ring⟩
    · exact ⟨0, 2 * w₂, by decide, by positivity, by rw [hu1_gcd_eq]; ring⟩
    · exact ⟨1, 2 * w₂, by decide, by positivity, by rw [hu1_gcd_eq]; ring⟩
  obtain ⟨ε₃, w₃, _, hε₃, hw₃_pos, _, hu9_gcd_eq, _⟩ :=
    int_mul_eq_sq_gcd (A := u + 9 * b ^ 2) (B := u * (u + b ^ 2)) (C := N₁) (by rwa [← hv_eq])
      (mul_ne_zero hu_ne (by rwa [← hv_eq]))
      (by rw [← hv_eq]; exact mul_comm (u * (u + v)) (u + 9 * v) ▸ hrest_eq)
  set g₃ : ℤ := (Int.gcd (u + 9 * b ^ 2) (u * (u + b ^ 2)) : ℤ)
  have hg₃_pos : 0 < g₃ := Nat.cast_pos.mpr (Int.gcd_pos_of_ne_zero_left _ (by rwa [← hv_eq]))
  have hcop_u9b : IsCoprime (u + 9 * b ^ 2) b := by
    convert IsCoprime.add_mul_right_left hcop_ub (9 * b) using 1; ring
  have hg₃_dvd_72 : g₃ ∣ 72 := ((hcop_u9b.of_isCoprime_of_dvd_left
      (Int.gcd_dvd_left _ _)).pow_right (n := 4)).dvd_of_dvd_mul_right
    (by rw [show 72 * b ^ 4 = u * (u + b ^ 2) - (u + 9 * b ^ 2) * (u - 8 * b ^ 2) by ring]
        exact dvd_sub (Int.gcd_dvd_right _ _) (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _))
  have hfac_u9 : ∃ (α' β' : ℕ) (z₃ : ℤ), α' ≤ 1 ∧ β' ≤ 1 ∧ 0 < z₃ ∧
      u + 9 * b ^ 2 = ε₃ * (2 : ℤ) ^ α' * (3 : ℤ) ^ β' * z₃ ^ 2 := by
    have hle72 : g₃ ≤ 72 := Int.le_of_dvd (by decide) hg₃_dvd_72
    interval_cases g₃ <;> norm_num at hg₃_dvd_72
    · exact ⟨0, 0, w₃, by decide, by decide, hw₃_pos, by rw [hu9_gcd_eq]; ring⟩
    · exact ⟨1, 0, w₃, by decide, by decide, hw₃_pos, by rw [hu9_gcd_eq]; ring⟩
    · exact ⟨0, 1, w₃, by decide, by decide, hw₃_pos, by rw [hu9_gcd_eq]; ring⟩
    · exact ⟨0, 0, 2 * w₃, by decide, by decide, by positivity, by rw [hu9_gcd_eq]; ring⟩
    · exact ⟨1, 1, w₃, by decide, by decide, hw₃_pos, by rw [hu9_gcd_eq]; ring⟩
    · exact ⟨1, 0, 2 * w₃, by decide, by decide, by positivity, by rw [hu9_gcd_eq]; ring⟩
    · exact ⟨0, 0, 3 * w₃, by decide, by decide, by positivity, by rw [hu9_gcd_eq]; ring⟩
    · exact ⟨0, 1, 2 * w₃, by decide, by decide, by positivity, by rw [hu9_gcd_eq]; ring⟩
    · exact ⟨1, 0, 3 * w₃, by decide, by decide, by positivity, by rw [hu9_gcd_eq]; ring⟩
    · exact ⟨1, 1, 2 * w₃, by decide, by decide, by positivity, by rw [hu9_gcd_eq]; ring⟩
    · exact ⟨0, 0, 6 * w₃, by decide, by decide, by positivity, by rw [hu9_gcd_eq]; ring⟩
    · exact ⟨1, 0, 6 * w₃, by decide, by decide, by positivity, by rw [hu9_gcd_eq]; ring⟩
  obtain ⟨β, z₁, hβ, hz₁, hu_eq⟩ := hfac_u
  obtain ⟨α, z₂, hα, hz₂, hu1_eq⟩ := hfac_u1
  obtain ⟨α', β', z₃, hα', hβ', hz₃, hu9_eq⟩ := hfac_u9
  have hpow_pos : 0 < ((2 : ℤ) ^ (α + α') * (3 : ℤ) ^ (β + β')) * (z₁ * z₂ * z₃) ^ 2 := by
    positivity
  have hprod_N1 :
      ε₁ * ε₂ * ε₃ * ((2 : ℤ) ^ (α + α') * (3 : ℤ) ^ (β + β')) * (z₁ * z₂ * z₃) ^ 2 = N₁ ^ 2 := by
    have hsplit : ε₁ * ε₂ * ε₃ * ((2 : ℤ) ^ (α + α') * (3 : ℤ) ^ (β + β')) * (z₁ * z₂ * z₃) ^ 2 =
        (ε₁ * (3 : ℤ) ^ β * z₁ ^ 2) * (ε₂ * (2 : ℤ) ^ α * z₂ ^ 2) *
          (ε₃ * (2 : ℤ) ^ α' * (3 : ℤ) ^ β' * z₃ ^ 2) := by rw [pow_add, pow_add]; ring
    rw [hsplit, ← hu_eq, ← hu1_eq, ← hu9_eq, ← hv_eq]; exact hrest_eq
  have hε₃1 : ε₃ = 1 := by
    rcases hε₃ with rfl | rfl
    · rfl
    · exfalso
      have hp3 : 0 < (2 : ℤ) ^ α' * (3 : ℤ) ^ β' * z₃ ^ 2 := by positivity
      have hu9_neg : u + 9 * b ^ 2 < 0 := by linarith only [hu9_eq, hp3]
      have hu_neg : u < 0 := by nlinarith only [hu9_neg, hb_pos]
      have hε₁_neg : ε₁ = -1 := by
        rcases hε₁ with rfl | rfl <;> [exfalso; rfl]
        have hp1 : 0 < (3 : ℤ) ^ β * z₁ ^ 2 := by positivity
        linarith only [hu_eq, hu_neg, hp1]
      have hε₂_neg : ε₂ = -1 := by
        rcases hε₂ with rfl | rfl <;> [exfalso; rfl]
        have hp2 : 0 < (2 : ℤ) ^ α * z₂ ^ 2 := by positivity
        nlinarith only [hu1_eq, hu9_neg, hb_pos, hp2]
      rw [hε₁_neg, hε₂_neg] at hprod_N1; nlinarith only [hprod_N1, hpow_pos, sq_nonneg N₁]
  subst hε₃1
  have hε₁₂ : ε₁ = ε₂ := by
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;>
      first | rfl | { exfalso; nlinarith only [hprod_N1, hpow_pos, sq_nonneg N₁] }
  subst hε₁₂; rw [mul_one] at hprod_N1
  have heps2 : ε₁ * ε₁ = 1 := by rcases hε₁ with rfl | rfl <;> norm_num
  rw [heps2, one_mul] at hprod_N1
  have hαβ_eq : α = α' ∧ β = β' := by
    have hrat_sq : ((N₁ : ℚ) / ((z₁ * z₂ * z₃ : ℤ) : ℚ)) ^ 2 =
        (((2 : ℤ) ^ (α + α') * (3 : ℤ) ^ (β + β') : ℤ) : ℚ) := by
      have hz_ne : ((z₁ * z₂ * z₃ : ℤ) : ℚ) ≠ 0 := by
        exact_mod_cast (mul_ne_zero (mul_ne_zero hz₁.ne' hz₂.ne') hz₃.ne')
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hz_ne)]; exact_mod_cast hprod_N1.symm
    obtain ⟨K, hK⟩ := int_exists_sq_of_rat_sq hrat_sq
    set k := K.natAbs
    have hK2 : (k : ℤ) ^ 2 = (2 : ℤ) ^ (α + α') * (3 : ℤ) ^ (β + β') := Int.natAbs_sq K ▸ hK
    have hK_le : k ≤ 6 := by
      have hpow_le : (2 : ℤ) ^ (α + α') * (3 : ℤ) ^ (β + β') ≤ 36 := by
        interval_cases α <;> interval_cases α' <;> interval_cases β <;> interval_cases β' <;>
          norm_num
      nlinarith only [hK2, hpow_le]
    interval_cases α <;> interval_cases α' <;> interval_cases β <;> interval_cases β' <;>
      simp only [Nat.zero_add, Nat.add_zero, Nat.reduceAdd, true_and, and_true] at hK2 ⊢
    all_goals { exfalso; interval_cases k <;> norm_num at hK2 }
  obtain ⟨rfl, rfl⟩ := hαβ_eq
  refine ⟨ε₁, α, β, b, z₁, z₂, z₃, hε₁, hα, hβ, hb_pos, hz₁, hz₂, hz₃, ?_, ?_, ?_, ?_⟩
  · rw [hx_eq, ← hu_eq, hv_eq]; push_cast; rfl
  · rwa [← hu_eq]
  · linarith only [hu_eq, hu1_eq]
  · linarith only [hu_eq, hu9_eq]

/-- Complete rational point classification on $E_0 : y^2 = x(x+1)(x+9)$: every rational solution
$(x, y) \in \mathbb{Q}^2$ belongs to the $7$-element affine torsion set
$\{(0, 0), (-1, 0), (-9, 0), (3, \pm 12), (-3, \pm 6)\}$. -/
theorem cuboidEllipticCurve_rat_point_classification (x y : ℚ)
    (h : y ^ 2 = x * (x + 1) * (x + 9)) :
    (x = 0 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = -9 ∧ y = 0) ∨
      (x = 3 ∧ (y = 12 ∨ y = -12)) ∨ (x = -3 ∧ (y = 6 ∨ y = -6)) := by
  by_cases hx0 : x = 0
  · exact Or.inl ⟨hx0, by rw [hx0] at h; nlinarith only [h]⟩
  by_cases hx1 : x = -1
  · exact Or.inr (Or.inl ⟨hx1, by rw [hx1] at h; nlinarith only [h]⟩)
  by_cases hx9 : x = -9
  · exact Or.inr (Or.inr (Or.inl ⟨hx9, by rw [hx9] at h; nlinarith only [h]⟩))
  obtain ⟨ε, α, β, b, z₁, z₂, z₃, hε, hα, hβ, hb, hz₁, hz₂, hz₃, hx_eq, hcop_ub, heq1, heq9⟩ :=
    two_descent_factorization h hx0 hx1 hx9
  have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  rcases hε with rfl | rfl <;> interval_cases α <;> interval_cases β
  · exfalso
    simp only [one_mul, pow_zero] at heq1 heq9 hcop_ub
    exact no_pos_trivial_coset hz₁ hb hz₂ hz₃
      (isCoprime_of_pow (m := 2) (n := 1) (by decide) (by decide) (by rwa [pow_one]))
      (by linarith only [heq1]) (by linarith only [heq9])
  · simp only [one_mul, pow_zero, pow_one] at hx_eq heq1 heq9 hcop_ub
    by_cases hz₁b : z₁ ^ 2 = b ^ 2
    · right; right; right; left
      have hx3 : x = 3 := by rw [hx_eq, hz₁b]; push_cast; field_simp
      refine ⟨hx3, ?_⟩; rw [hx3] at h
      rcases mul_eq_zero.mp (by linarith only [h] : (y - 12) * (y + 12) = 0) with h12 | hm12
      · exact Or.inl (by linarith only [h12])
      · exact Or.inr (by linarith only [hm12])
    · exfalso
      have hden_ne : ((z₁ ^ 2 - b ^ 2 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hz₁b
      set q₁ : ℚ := ((z₂ * z₃ : ℤ) : ℚ) - 4 * ((z₁ * b : ℤ) : ℚ)
      set d₀ : ℚ := ((z₁ ^ 2 - b ^ 2 : ℤ) : ℚ)
      have hrel1 : (z₂ : ℚ) ^ 2 = 3 * (z₁ : ℚ) ^ 2 + (b : ℚ) ^ 2 := by exact_mod_cast heq1.symm
      have hrel2 : 3 * (z₃ : ℚ) ^ 2 = 3 * (z₁ : ℚ) ^ 2 + 9 * (b : ℚ) ^ 2 := by
        exact_mod_cast heq9.symm
      have hq₁_ne : q₁ / d₀ ≠ 0 := by
        intro hq0
        have hqnum : q₁ = 0 := (div_eq_zero_iff.mp hq0).resolve_right hden_ne
        have hsq0 : ((z₂ : ℚ) * (z₃ : ℚ)) ^ 2 = (4 * ((z₁ : ℚ) * (b : ℚ))) ^ 2 := by
          rw [show (z₂ : ℚ) * (z₃ : ℚ) = 4 * ((z₁ : ℚ) * (b : ℚ)) by
            simp only [q₁, Int.cast_mul] at hqnum; linarith only [hqnum]]
        have h9sq : 9 * ((z₁ : ℚ) ^ 2 - (b : ℚ) ^ 2) ^ 2 = 0 := by
          linear_combination 3 * hsq0 - 3 * (z₃ : ℚ) ^ 2 * hrel1 -
            (3 * (z₁ : ℚ) ^ 2 + (b : ℚ) ^ 2) * hrel2
        have hsq0' : ((z₁ : ℚ) ^ 2 - (b : ℚ) ^ 2) ^ 2 = 0 := by linarith only [h9sq]
        exact hz₁b (by exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0'))
      refine no_rat_trivial_coset (q₁ := q₁ / d₀)
        (q₂ := (2 * (((z₁ * z₃ : ℤ) : ℚ) - ((z₂ * b : ℤ) : ℚ))) / d₀)
        (q₃ := (2 * (((z₁ * z₂ : ℤ) : ℚ) - ((z₃ * b : ℤ) : ℚ))) / d₀) hq₁_ne ?_ ?_
      · rw [div_pow, div_pow, div_add_one (pow_ne_zero 2 hden_ne)]
        congr 1; simp only [q₁, d₀, Int.cast_mul, Int.cast_sub, Int.cast_pow]
        linear_combination ((z₃ : ℚ) ^ 2 - 4 * (b : ℚ) ^ 2) * hrel1 +
          (((b : ℚ) ^ 2 - (z₁ : ℚ) ^ 2) / 3) * hrel2
      · rw [div_pow, div_pow, div_add' _ _ _ (pow_ne_zero 2 hden_ne)]
        congr 1; simp only [q₁, d₀, Int.cast_mul, Int.cast_sub, Int.cast_pow]
        linear_combination ((z₃ : ℚ) ^ 2 - 4 * (z₁ : ℚ) ^ 2) * hrel1 +
          ((z₁ : ℚ) ^ 2 - (b : ℚ) ^ 2) * hrel2
  · exfalso
    simp only [one_mul, pow_zero, pow_one] at heq1 heq9 hcop_ub
    exact no_pos_coset_110 hb hz₁ hz₂ hz₃
      (isCoprime_of_pow (m := 2) (n := 1) (by decide) (by decide) (by rwa [pow_one]))
      (by linarith only [heq1]) (by linarith only [heq9])
  · exfalso
    simp only [one_mul, pow_one] at heq1 hcop_ub
    rcases sq_mod3_cases b with ⟨hb0, hb2⟩ | ⟨_, hb2⟩
    · rcases Int.isUnit_iff.mp (hcop_ub.isUnit_of_dvd' (dvd_mul_right 3 _)
        ⟨b / 3, by omega⟩) with h | h <;> omega
    · rcases sq_mod3_cases z₂ with ⟨_, hz2⟩ | ⟨_, hz2⟩ <;> omega
  · exfalso
    simp only [pow_zero, mul_one, neg_mul, one_mul] at heq1 heq9 hcop_ub
    rcases sq_mod3_cases b with ⟨hb0, hb2⟩ | ⟨_, hb2⟩
    · have h3_b : (3 : ℤ) ∣ b := ⟨b / 3, by omega⟩
      have hz1_0 : z₁ % 3 = 0 := by
        obtain ⟨kb, hkb⟩ := h3_b
        rcases sq_mod3_cases z₁ with ⟨h0, _⟩ | ⟨_, h1⟩
        · exact h0
        · rcases sq_mod3_cases z₃ with ⟨_, h30⟩ | ⟨_, h31⟩ <;> { rw [hkb] at heq9; omega }
      rcases Int.isUnit_iff.mp (hcop_ub.isUnit_of_dvd' (dvd_neg.mpr
        (dvd_pow (Int.dvd_of_emod_eq_zero hz1_0) (by decide : 2 ≠ 0))) h3_b) with h | h <;> omega
    · have h1' : z₁ ^ 2 = b ^ 2 + z₂ ^ 2 := by linarith only [heq1]
      have h9' : z₁ ^ 2 + z₃ ^ 2 = 3 * (3 * b ^ 2) := by linarith only [heq9]
      rcases sq_mod3_cases z₁ with ⟨_, hz1⟩ | ⟨_, hz1⟩ <;>
        rcases sq_mod3_cases z₂ with ⟨_, hz2⟩ | ⟨_, hz2⟩ <;>
        rcases sq_mod3_cases z₃ with ⟨_, hz3⟩ | ⟨_, hz3⟩ <;> omega
  · exfalso
    simp only [pow_zero, pow_one, mul_one, neg_mul, one_mul] at heq1 heq9 hcop_ub
    rcases sq_mod3_cases b with ⟨hb0, hb2⟩ | ⟨_, hb2⟩
    · have hz1_0 : z₁ % 3 = 0 := by
        rcases sq_mod3_cases z₁ with ⟨h0, _⟩ | ⟨_, h1⟩
        · exact h0
        · exfalso; rcases sq_mod3_cases z₃ with ⟨_, h3⟩ | ⟨_, h3⟩ <;> omega
      rcases Int.isUnit_iff.mp (hcop_ub.isUnit_of_dvd' (dvd_neg.mpr (dvd_mul_of_dvd_right
        (dvd_pow (Int.dvd_of_emod_eq_zero hz1_0) (by decide : 2 ≠ 0)) 3))
        ⟨b / 3, by omega⟩) with h | h <;> omega
    · rcases sq_mod3_cases z₂ with ⟨_, hz2⟩ | ⟨_, hz2⟩ <;> omega
  · exfalso
    simp only [pow_zero, pow_one, mul_one, neg_mul, one_mul] at heq1 heq9
    have hrel1 : (z₁ : ℚ) ^ 2 = (b : ℚ) ^ 2 + 2 * (z₂ : ℚ) ^ 2 := by
      exact_mod_cast show z₁ ^ 2 = b ^ 2 + 2 * z₂ ^ 2 by linarith only [heq1]
    have hrel2 : 2 * (z₃ : ℚ) ^ 2 = 9 * (b : ℚ) ^ 2 - (z₁ : ℚ) ^ 2 := by
      exact_mod_cast show 2 * z₃ ^ 2 = 9 * b ^ 2 - z₁ ^ 2 by linarith only [heq9]
    have hz₃_ne : (z₃ : ℚ) ≠ 0 := by exact_mod_cast hz₃.ne'
    have hq₁_ne : (3 * (z₂ : ℚ)) / (z₃ : ℚ) ≠ 0 := by
      have hz₂_ne : (z₂ : ℚ) ≠ 0 := by exact_mod_cast hz₂.ne'
      positivity
    refine no_rat_trivial_coset (q₁ := (3 * (z₂ : ℚ)) / (z₃ : ℚ))
      (q₂ := (2 * (z₁ : ℚ)) / (z₃ : ℚ)) (q₃ := (6 * (b : ℚ)) / (z₃ : ℚ)) hq₁_ne ?_ ?_
    · rw [div_pow, div_pow, div_add_one (pow_ne_zero 2 hz₃_ne)]; congr 1
      linear_combination (-9 / 2) * hrel1 + (1 / 2) * hrel2
    · rw [div_pow, div_pow, div_add' _ _ _ (pow_ne_zero 2 hz₃_ne)]; congr 1
      linear_combination (-9 / 2) * hrel1 + (9 / 2) * hrel2
  · simp only [pow_one, neg_mul, one_mul] at hx_eq heq1 heq9 hcop_ub
    by_cases hz₁b : z₁ ^ 2 = b ^ 2
    · right; right; right; right
      have hxm3 : x = -3 := by rw [hx_eq, hz₁b]; push_cast; field_simp
      refine ⟨hxm3, ?_⟩; rw [hxm3] at h
      rcases mul_eq_zero.mp (by linarith only [h] : (y - 6) * (y + 6) = 0) with h6 | hm6
      · exact Or.inl (by linarith only [h6])
      · exact Or.inr (by linarith only [hm6])
    · exfalso
      have hden_ne : ((z₁ ^ 2 - b ^ 2 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hz₁b
      set d₀ : ℚ := ((z₁ ^ 2 - b ^ 2 : ℤ) : ℚ)
      have hrel1 : 2 * (z₂ : ℚ) ^ 2 = 3 * (z₁ : ℚ) ^ 2 - (b : ℚ) ^ 2 := by
        exact_mod_cast show 2 * z₂ ^ 2 = 3 * z₁ ^ 2 - b ^ 2 by linarith only [heq1]
      have hrel2 : 6 * (z₃ : ℚ) ^ 2 = 9 * (b : ℚ) ^ 2 - 3 * (z₁ : ℚ) ^ 2 := by
        exact_mod_cast show 6 * z₃ ^ 2 = 9 * b ^ 2 - 3 * z₁ ^ 2 by linarith only [heq9]
      set q₁ : ℚ := 2 * (((z₂ * z₃ : ℤ) : ℚ) - ((b * z₁ : ℤ) : ℚ))
      have hq₁_ne : q₁ / d₀ ≠ 0 := by
        intro hq0
        have hqnum : q₁ = 0 := (div_eq_zero_iff.mp hq0).resolve_right hden_ne
        have hsq0 : ((z₂ : ℚ) * (z₃ : ℚ)) ^ 2 = ((b : ℚ) * (z₁ : ℚ)) ^ 2 := by
          rw [show (z₂ : ℚ) * (z₃ : ℚ) = (b : ℚ) * (z₁ : ℚ) by
            simp only [q₁, Int.cast_mul] at hqnum; linarith only [hqnum]]
        have h9sq : 9 * ((z₁ : ℚ) ^ 2 - (b : ℚ) ^ 2) ^ 2 = 0 := by
          linear_combination -12 * hsq0 + 6 * (z₃ : ℚ) ^ 2 * hrel1 +
            (3 * (z₁ : ℚ) ^ 2 - (b : ℚ) ^ 2) * hrel2
        have hsq0' : ((z₁ : ℚ) ^ 2 - (b : ℚ) ^ 2) ^ 2 = 0 := by linarith only [h9sq]
        exact hz₁b (by exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0'))
      refine no_rat_trivial_coset (q₁ := q₁ / d₀)
        (q₂ := (2 * (((z₁ * z₃ : ℤ) : ℚ) - ((b * z₂ : ℤ) : ℚ))) / d₀)
        (q₃ := (2 * (((z₁ * z₂ : ℤ) : ℚ) - ((b * z₃ : ℤ) : ℚ))) / d₀) hq₁_ne ?_ ?_
      · rw [div_pow, div_pow, div_add_one (pow_ne_zero 2 hden_ne)]
        congr 1; simp only [q₁, d₀, Int.cast_mul, Int.cast_sub, Int.cast_pow]
        linear_combination (2 * (z₃ : ℚ) ^ 2 - 2 * (b : ℚ) ^ 2) * hrel1 +
          (((z₁ : ℚ) ^ 2 - (b : ℚ) ^ 2) / 3) * hrel2
      · rw [div_pow, div_pow, div_add' _ _ _ (pow_ne_zero 2 hden_ne)]
        congr 1; simp only [q₁, d₀, Int.cast_mul, Int.cast_sub, Int.cast_pow]
        linear_combination (2 * (z₃ : ℚ) ^ 2 - 2 * (z₁ : ℚ) ^ 2) * hrel1 +
          ((z₁ : ℚ) ^ 2 - (b : ℚ) ^ 2) * hrel2

private lemma three_nsmul_pointP3 : (3 : ℕ) • pointP3 = -pointP3 := by
  rw [eq_neg_iff_add_eq_zero, ← succ_nsmul]; change (4 : ℕ) • pointP3 = 0
  rw [show (4 : ℕ) = 2 * 2 by rfl, mul_nsmul, two_nsmul_pointP3, two_nsmul_pointT0]

private lemma point_eq_eight_list (P : cuboidEllipticCurve.toAffine.Point) :
    P = 0 ∨ P = pointT0 ∨ P = pointT1 ∨ P = pointT9 ∨
      P = pointP3 ∨ P = -pointP3 ∨ P = pointPm3 ∨ P = -pointPm3 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact Or.inl rfl
  · right
    have heq : y ^ 2 = x * (x + 1) * (x + 9) :=
      (cuboidEllipticCurve_equation_iff x y).mp (equation_iff_nonsingular.mpr h)
    rcases cuboidEllipticCurve_rat_point_classification x y heq with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · simp only [pointT0, true_or]
    · simp only [pointT1, true_or, or_true]
    · simp only [pointT9, true_or, or_true]
    · simp only [pointP3, true_or, or_true]
    · right; right; right; right; left; rw [pointP3, Point.neg_some, Point.some.injEq]
      exact ⟨rfl, by rw [cuboidEllipticCurve_def]; simp [negY]⟩
    · simp only [pointPm3, true_or, or_true]
    · right; right; right; right; right; right; rw [pointPm3, Point.neg_some, Point.some.injEq]
      exact ⟨rfl, by rw [cuboidEllipticCurve_def]; simp [negY]⟩

private lemma zmod2ProdZMod4ToE0_surjective : Function.Surjective zmod2ProdZMod4ToE0 := by
  intro P
  have hv2_1 : (1 : ZMod 2).val = 1 := rfl; have hv4_1 : (1 : ZMod 4).val = 1 := rfl
  have hv2 : (2 : ZMod 4).val = 2 := rfl; have hv3 : (3 : ZMod 4).val = 3 := rfl
  rcases point_eq_eight_list P with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0, 0), by simp [zmod2ProdZMod4ToE0_apply]⟩
  · exact ⟨(0, 2), by simp [zmod2ProdZMod4ToE0_apply, hv2, two_nsmul_pointP3]⟩
  · exact ⟨(1, 0), by simp [zmod2ProdZMod4ToE0_apply, hv2_1]⟩
  · exact ⟨(1, 2), by rw [zmod2ProdZMod4ToE0_apply, hv2_1, one_smul, hv2, two_nsmul_pointP3,
      add_comm, pointT0_add_pointT1]⟩
  · exact ⟨(0, 1), by simp [zmod2ProdZMod4ToE0_apply, hv4_1]⟩
  · exact ⟨(0, 3), by simp [zmod2ProdZMod4ToE0_apply, hv3, three_nsmul_pointP3]⟩
  · exact ⟨(1, 1), by rw [zmod2ProdZMod4ToE0_apply, hv2_1, hv4_1, one_smul, one_smul,
      pointT1_add_pointP3]⟩
  · exact ⟨(1, 3), by rw [zmod2ProdZMod4ToE0_apply, hv2_1, one_smul, hv3, three_nsmul_pointP3,
      ← sub_eq_add_neg, pointT1_sub_pointP3]⟩

private lemma zmod2ProdZMod4ToE0_injective : Function.Injective zmod2ProdZMod4ToE0 := by
  rw [injective_iff_map_eq_zero]; rintro ⟨a, b⟩ hab; rw [zmod2ProdZMod4ToE0_apply] at hab
  have hne := @Point.some_ne_zero ℚ _ cuboidEllipticCurve.toAffine
  rcases zmod2_val_cases a with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ <;>
    rcases zmod4_val_cases b with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · rfl
  · rw [ha, hb, zero_smul, zero_add, one_smul] at hab; exact absurd hab (hne _)
  · rw [ha, hb, zero_smul, zero_add, two_nsmul_pointP3] at hab; exact absurd hab (hne _)
  · rw [ha, hb, zero_smul, zero_add, three_nsmul_pointP3, neg_eq_zero] at hab
    exact absurd hab (hne _)
  · rw [ha, hb, one_smul, zero_smul, add_zero] at hab; exact absurd hab (hne _)
  · rw [ha, hb, one_smul, one_smul, pointT1_add_pointP3] at hab; exact absurd hab (hne _)
  · rw [ha, hb, one_smul, two_nsmul_pointP3, add_comm, pointT0_add_pointT1] at hab
    exact absurd hab (hne _)
  · rw [ha, hb, one_smul, three_nsmul_pointP3, ← sub_eq_add_neg, pointT1_sub_pointP3,
      neg_eq_zero] at hab
    exact absurd hab (hne _)

/-- Explicit additive group isomorphism
$E_0(\mathbb{Q}) \simeq+ \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$. -/
noncomputable def cuboidEllipticCurvePointEquiv :
    cuboidEllipticCurve.toAffine.Point ≃+ ZMod 2 × ZMod 4 :=
  (AddEquiv.ofBijective zmod2ProdZMod4ToE0
    ⟨zmod2ProdZMod4ToE0_injective, zmod2ProdZMod4ToE0_surjective⟩).symm

/-- The Mordell–Weil group $E_0(\mathbb{Q})$ is isomorphic to
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$ (and therefore has rank $0$). -/
theorem cuboidEllipticCurve_point_equiv :
    Nonempty (cuboidEllipticCurve.toAffine.Point ≃+ ZMod 2 × ZMod 4) :=
  ⟨cuboidEllipticCurvePointEquiv⟩

/-- Every rational point of $E_0$ has finite order: the torsion subgroup is the whole group. -/
theorem cuboidEllipticCurve_torsion_eq_top :
    AddCommGroup.torsion cuboidEllipticCurve.toAffine.Point = ⊤ :=
  AddCommGroup.torsion_eq_top_iff.mpr <|
    @isAddTorsion_of_finite _ _ (Finite.of_equiv _ cuboidEllipticCurvePointEquiv.toEquiv.symm)

/-- The torsion subgroup $E_0(\mathbb{Q})_{\mathrm{tors}}$ consists precisely of the $8$ points
$\{O, (0, 0), (-1, 0), (-9, 0), \pm(3, 12), \pm(-3, 6)\}$. -/
theorem cuboidEllipticCurve_torsion_eq_set :
    (AddCommGroup.torsion cuboidEllipticCurve.toAffine.Point : Set _) =
      {0, pointT0, pointT1, pointT9, pointP3, -pointP3, pointPm3, -pointPm3} := by
  ext P
  simp only [cuboidEllipticCurve_torsion_eq_top, AddSubgroup.coe_top, Set.mem_univ,
    Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
  exact point_eq_eight_list P

/-- The torsion subgroup $E_0(\mathbb{Q})_{\mathrm{tors}}$ is isomorphic to
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$. -/
theorem cuboidEllipticCurve_torsion_equiv :
    Nonempty (AddCommGroup.torsion cuboidEllipticCurve.toAffine.Point ≃+ ZMod 2 × ZMod 4) :=
  ⟨cuboidEllipticCurve_torsion_eq_top ▸
    (AddSubgroup.topEquiv.trans cuboidEllipticCurvePointEquiv)⟩

private lemma module_finite_of_equiv_zmod {M : Type*} [AddCommGroup M]
    (e : M ≃+ ZMod 2 × ZMod 4) : Module.Finite ℤ M := by
  let _ : Fintype M := Fintype.ofEquiv _ e.toEquiv.symm
  exact ⟨⟨Finset.univ, Submodule.ext fun x ↦ by simp⟩⟩

/-- The Mordell–Weil rank of $E_0(\mathbb{Q})$ is $0$. -/
theorem cuboidEllipticCurve_finrank_eq_zero :
    Module.finrank ℤ cuboidEllipticCurve.toAffine.Point = 0 := by
  have _ : Module.Finite ℤ cuboidEllipticCurve.toAffine.Point :=
    module_finite_of_equiv_zmod cuboidEllipticCurvePointEquiv
  rw [Module.finrank_eq_zero_iff]
  intro P
  refine ⟨8, by norm_num, cuboidEllipticCurvePointEquiv.injective ?_⟩
  rw [map_zsmul, map_zero]
  generalize cuboidEllipticCurvePointEquiv P = q
  decide +revert

/-- The minimal model $E(\mathbb{Q})$ (`48a3`) is isomorphic to
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$. -/
theorem cuboidMinimalEllipticCurve_point_equiv :
    Nonempty (cuboidMinimalEllipticCurve.toAffine.Point ≃+ ZMod 2 × ZMod 4) :=
  ⟨cuboidMinimalPointEquiv.symm.trans cuboidEllipticCurvePointEquiv⟩

/-- The Mordell–Weil rank of the minimal model $E(\mathbb{Q})$ (`48a3`) is $0$. -/
theorem cuboidMinimalEllipticCurve_finrank_eq_zero :
    Module.finrank ℤ cuboidMinimalEllipticCurve.toAffine.Point = 0 := by
  have _ : Module.Finite ℤ cuboidEllipticCurve.toAffine.Point :=
    module_finite_of_equiv_zmod cuboidEllipticCurvePointEquiv
  have _ : Module.Finite ℤ cuboidMinimalEllipticCurve.toAffine.Point :=
    module_finite_of_equiv_zmod (cuboidMinimalPointEquiv.symm.trans cuboidEllipticCurvePointEquiv)
  rw [Module.finrank_eq_zero_iff]
  intro P
  obtain ⟨a, ha, h0⟩ := Module.finrank_eq_zero_iff.mp
    cuboidEllipticCurve_finrank_eq_zero (cuboidMinimalPointEquiv.symm P)
  refine ⟨a, ha, cuboidMinimalPointEquiv.symm.injective ?_⟩
  rw [map_zsmul, h0, map_zero]

/-- The only rational point $(x, y)$ on $E_0 : y^2 = x(x+1)(x+9)$ whose $x$-coordinate is a
rational square $x = r^2$ is $(0, 0)$. -/
theorem cuboidEllipticCurve_no_square_x (x y r : ℚ)
    (h : cuboidEllipticCurve.toAffine.Equation x y) (hx : x = r ^ 2) : x = 0 ∧ y = 0 := by
  have heq : y ^ 2 = x * (x + 1) * (x + 9) := (cuboidEllipticCurve_equation_iff x y).mp h
  rcases cuboidEllipticCurve_rat_point_classification x y heq with
    h0 | ⟨hx1, _⟩ | ⟨hx9, _⟩ | ⟨hx3, _⟩ | ⟨hxm3, _⟩
  · exact h0
  · exfalso; nlinarith only [hx, hx1, sq_nonneg r]
  · exfalso; nlinarith only [hx, hx9, sq_nonneg r]
  · exfalso
    obtain ⟨M, hM⟩ := int_exists_sq_of_rat_sq
      (by exact_mod_cast (by linarith only [hx, hx3] : r ^ 2 = (3 : ℚ)) : r ^ 2 = ((3 : ℤ) : ℚ))
    rcases sq_mod3_cases M with ⟨hm0, _⟩ | ⟨_, hm3⟩
    · obtain ⟨k, hk⟩ : ∃ k, M = 3 * k := ⟨M / 3, by omega⟩
      have hM' : 3 * (3 * k ^ 2) = 3 := by rw [hk] at hM; linarith only [hM]
      omega
    · rw [hM] at hm3; norm_num at hm3
  · exfalso; nlinarith only [hx, hxm3, sq_nonneg r]

end Papers.arxiv_2510_07643
