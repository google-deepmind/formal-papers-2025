module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingying Yu, Yashu Liu, Jiaxuan Li, Xin Li,
   Ye Ji, Chungang Zhu, "Regularity analysis and verification of Coons volume mappings",
   arXiv:2512.21656v1, https://arxiv.org/abs/2512.21656. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BezierBlossom.Univariate
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coons Volume Mappings, Blending Pairs, and Boundary Compatibility

Formalizes Section 2.1 (Eqs. (1)–(6) and (8)–(9)) of `arXiv:2512.21656v1`: Euclidean vector
carriers `Vec3`, `3 × 3` Jacobian determinant `det3` with Hadamard's bound, blending function pairs
`BlendingPair` (including linear and cubic Bézier blending and Eq. (6) Bernstein representation),
compatible hexahedral boundary surfaces `BoundarySurfaces`, the transfinite Coons volume mapping
`coonsMap` (Eq. (2)) with its six boundary-face interpolation theorems (Eq. (4)), the deviation
vector fields `λ₁, λ₂, λ₃` (Eq. (8)), the blended boundary-tangent fields `φ₁, φ₂, φ₃` (Eq. (9)),
and constructive counterexamples witnessing source typos in Eqs. (1) and (5).

## Main declarations

- `Papers.arxiv_2512_21656.Vec3`, `Papers.arxiv_2512_21656.mkVec3`
- `Papers.arxiv_2512_21656.det3`, `Papers.arxiv_2512_21656.det3_abs_le_mul_norm`
- `Papers.arxiv_2512_21656.BlendingPair`, `Papers.arxiv_2512_21656.linearBlending`,
  `Papers.arxiv_2512_21656.cubicBezierBlending`,
  `Papers.arxiv_2512_21656.cubicBezierBlending_eq_bernstein`,
  `Papers.arxiv_2512_21656.linear_blending_typo_counterexample`
- `Papers.arxiv_2512_21656.BoundarySurfaces`,
  `Papers.arxiv_2512_21656.boundary_compatibility_index_mismatch_witness`
- `Papers.arxiv_2512_21656.coonsMap`, `Papers.arxiv_2512_21656.coonsMap_boundary_*`
- `Papers.arxiv_2512_21656.lambda1`, `Papers.arxiv_2512_21656.lambda2`,
  `Papers.arxiv_2512_21656.lambda3`, `Papers.arxiv_2512_21656.phi1`,
  `Papers.arxiv_2512_21656.phi2`, `Papers.arxiv_2512_21656.phi3`

## Source correspondence

From `manuscript_elsevier.tex` (`arXiv:2512.21656v1`):
- Section 2.1: Eqs. (1)–(6), (8)–(9).

## Formalization Notes

See `README.md#formalization-notes` for verified discrepancies in `arXiv:2512.21656v1`:
1. Boundary compatibility indexing in Eq. (1) vs Eq. (4) (`S₅` vs `S₆` swap).
2. Swapped linear blending formula `F₀(t) = t, F₁(t) = 1 - t` in Eq. (5) vs Eq. (3).
3. Swapped `S₅` and `S₆` partial derivatives in `φ₂` and `φ₃` in Eq. (9).
-/

public section

namespace Papers.arxiv_2512_21656

/-- Three-dimensional Euclidean space `ℝ³` equipped with the standard Euclidean (`ℓ²`) norm. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Construct a vector in `Vec3` from its three real coordinates. -/
def mkVec3 (x y z : ℝ) : Vec3 :=
  WithLp.toLp 2 ![x, y, z]

/-- Definitional formula for `mkVec3`. -/
theorem mkVec3_def (x y z : ℝ) : mkVec3 x y z = WithLp.toLp 2 ![x, y, z] := by rfl

@[simp, grind =]
theorem mkVec3_apply_zero (x y z : ℝ) : mkVec3 x y z 0 = x := by rfl

@[simp, grind =]
theorem mkVec3_apply_one (x y z : ℝ) : mkVec3 x y z 1 = y := by rfl

@[simp, grind =]
theorem mkVec3_apply_two (x y z : ℝ) : mkVec3 x y z 2 = z := by rfl

/-- Determinant of the `3 × 3` real matrix whose columns are `a, b, c : Vec3`. -/
def det3 (a b c : Vec3) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin 3 ↦
    match j with
    | ⟨0, _⟩ => a i
    | ⟨1, _⟩ => b i
    | ⟨2, _⟩ => c i)

/-- Definitional formula for `det3`. -/
theorem det3_def (a b c : Vec3) :
    det3 a b c = Matrix.det (Matrix.of fun i j : Fin 3 ↦
      match j with
      | ⟨0, _⟩ => a i
      | ⟨1, _⟩ => b i
      | ⟨2, _⟩ => c i) := by rfl

/-- Explicit expanded formula for `det3`. -/
theorem det3_eq (a b c : Vec3) :
    det3 a b c =
      a 0 * (b 1 * c 2 - b 2 * c 1) -
      a 1 * (b 0 * c 2 - b 2 * c 0) +
      a 2 * (b 0 * c 1 - b 1 * c 0) := by
  simp only [det3_def, Matrix.det_fin_three, Matrix.of_apply]
  ring

@[simp, grind =]
theorem det3_zero_left (b c : Vec3) : det3 0 b c = 0 := by
  simp [det3_eq]

@[simp, grind =]
theorem det3_zero_mid (a c : Vec3) : det3 a 0 c = 0 := by
  simp [det3_eq]

@[simp, grind =]
theorem det3_zero_right (a b : Vec3) : det3 a b 0 = 0 := by
  simp [det3_eq]

/-- Additivity of `det3` in the first column. -/
theorem det3_add_left (a₁ a₂ b c : Vec3) :
    det3 (a₁ + a₂) b c = det3 a₁ b c + det3 a₂ b c := by
  simp only [det3_eq, PiLp.add_apply]; ring

/-- Additivity of `det3` in the second column. -/
theorem det3_add_mid (a b₁ b₂ c : Vec3) :
    det3 a (b₁ + b₂) c = det3 a b₁ c + det3 a b₂ c := by
  simp only [det3_eq, PiLp.add_apply]; ring

/-- Additivity of `det3` in the third column. -/
theorem det3_add_right (a b c₁ c₂ : Vec3) :
    det3 a b (c₁ + c₂) = det3 a b c₁ + det3 a b c₂ := by
  simp only [det3_eq, PiLp.add_apply]; ring

/-- Scalar homogeneity of `det3` in the first column. -/
@[simp, grind =]
theorem det3_smul_left (r : ℝ) (a b c : Vec3) :
    det3 (r • a) b c = r * det3 a b c := by
  simp only [det3_eq, PiLp.smul_apply, smul_eq_mul]; ring

/-- Scalar homogeneity of `det3` in the second column. -/
@[simp, grind =]
theorem det3_smul_mid (r : ℝ) (a b c : Vec3) :
    det3 a (r • b) c = r * det3 a b c := by
  simp only [det3_eq, PiLp.smul_apply, smul_eq_mul]; ring

/-- Scalar homogeneity of `det3` in the third column. -/
@[simp, grind =]
theorem det3_smul_right (r : ℝ) (a b c : Vec3) :
    det3 a b (r • c) = r * det3 a b c := by
  simp only [det3_eq, PiLp.smul_apply, smul_eq_mul]; ring

/-- Euclidean squared norm of `v : Vec3` in coordinates. -/
theorem norm_sq_vec3 (v : Vec3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Hadamard's inequality in `ℝ³`: `|det3 a b c| ≤ ‖a‖ * ‖b‖ * ‖c‖`. -/
theorem det3_abs_le_mul_norm (a b c : Vec3) :
    |det3 a b c| ≤ ‖a‖ * ‖b‖ * ‖c‖ := by
  have hsq : (det3 a b c) ^ 2 ≤ (‖a‖ * ‖b‖ * ‖c‖) ^ 2 := by
    have hmul : (‖a‖ * ‖b‖ * ‖c‖) ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 * ‖c‖ ^ 2 := by ring
    rw [hmul, det3_eq, norm_sq_vec3 a, norm_sq_vec3 b, norm_sq_vec3 c]
    let x := b 1 * c 2 - b 2 * c 1
    let y := b 2 * c 0 - b 0 * c 2
    let z := b 0 * c 1 - b 1 * c 0
    have hcs : (a 0 * x + a 1 * y + a 2 * z) ^ 2 ≤
        (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) := by
      have hdiff : (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) -
          (a 0 * x + a 1 * y + a 2 * z) ^ 2 =
          (a 0 * y - a 1 * x) ^ 2 + (a 0 * z - a 2 * x) ^ 2 + (a 1 * z - a 2 * y) ^ 2 := by ring
      nlinarith [sq_nonneg (a 0 * y - a 1 * x), sq_nonneg (a 0 * z - a 2 * x),
        sq_nonneg (a 1 * z - a 2 * y)]
    have hlag : x ^ 2 + y ^ 2 + z ^ 2 ≤
        (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2) := by
      have hdiff : (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2) -
          (x ^ 2 + y ^ 2 + z ^ 2) = (b 0 * c 0 + b 1 * c 1 + b 2 * c 2) ^ 2 := by
        simp only [x, y, z]; ring
      nlinarith [sq_nonneg (b 0 * c 0 + b 1 * c 1 + b 2 * c 2)]
    have ha_nn : 0 ≤ a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by positivity
    have hdet_eq : a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
        a 2 * (b 0 * c 1 - b 1 * c 0) = a 0 * x + a 1 * y + a 2 * z := by
      simp only [x, y, z]; ring
    rw [hdet_eq]
    calc
      (a 0 * x + a 1 * y + a 2 * z) ^ 2
          ≤ (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) := hcs
      _ ≤ (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) *
            ((b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2)) :=
          mul_le_mul_of_nonneg_left hlag ha_nn
      _ = (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) *
            (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2) := by ring
  have hnn : 0 ≤ ‖a‖ * ‖b‖ * ‖c‖ := by positivity
  rw [← sq_abs] at hsq
  nlinarith [abs_nonneg (det3 a b c)]

/-- Pair of differentiable blending functions `(F₀, F₁)` satisfying the Kronecker-delta endpoint
interpolation conditions `F₀(0) = 1, F₀(1) = 0, F₁(0) = 0, F₁(1) = 1` and partition of unity
`F₀(t) + F₁(t) = 1` for all `t : ℝ`. -/
structure BlendingPair where
  /-- First blending function `F₀` (evaluates to `1` at `0` and `0` at `1`). -/
  F₀ : ℝ → ℝ
  /-- Second blending function `F₁` (evaluates to `0` at `0` and `1` at `1`). -/
  F₁ : ℝ → ℝ
  /-- Derivative of `F₁`. -/
  F₁' : ℝ → ℝ
  /-- Partition of unity `F₀(t) + F₁(t) = 1`. -/
  add_eq_one : ∀ t : ℝ, F₀ t + F₁ t = 1
  /-- Endpoint condition `F₁(0) = 0`. -/
  F₁_zero : F₁ 0 = 0
  /-- Endpoint condition `F₁(1) = 1`. -/
  F₁_one : F₁ 1 = 1
  /-- Differentiability of `F₁` with derivative `F₁'`. -/
  hasDerivAt_F₁ : ∀ t : ℝ, HasDerivAt F₁ (F₁' t) t

theorem BlendingPair.F₀_eq_one_sub (B : BlendingPair) (t : ℝ) : B.F₀ t = 1 - B.F₁ t := by
  linarith [B.add_eq_one t]

@[simp, grind =]
theorem BlendingPair.F₀_zero (B : BlendingPair) : B.F₀ 0 = 1 := by
  rw [B.F₀_eq_one_sub, B.F₁_zero, sub_zero]

@[simp, grind =]
theorem BlendingPair.F₀_one (B : BlendingPair) : B.F₀ 1 = 0 := by
  rw [B.F₀_eq_one_sub, B.F₁_one, sub_self]

/-- Derivative of `F₀ = 1 - F₁` is `-F₁'`. -/
theorem BlendingPair.hasDerivAt_F₀ (B : BlendingPair) (t : ℝ) :
    HasDerivAt B.F₀ (-B.F₁' t) t := by
  have hfun : B.F₀ = fun x : ℝ ↦ 1 - B.F₁ x := funext B.F₀_eq_one_sub
  rw [hfun]
  simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (B.hasDerivAt_F₁ t)

/-- Standard linear blending pair `F₀(t) = 1 - t`, `F₁(t) = t` (repaired Eq. (5) satisfying
Eq. (3)). -/
def linearBlending : BlendingPair where
  F₀ := fun t ↦ 1 - t
  F₁ := fun t ↦ t
  F₁' := fun _ ↦ 1
  add_eq_one := fun t ↦ by ring
  F₁_zero := rfl
  F₁_one := rfl
  hasDerivAt_F₁ := fun t ↦ hasDerivAt_id t

@[simp, grind =]
theorem linearBlending_F₀ (t : ℝ) : linearBlending.F₀ t = 1 - t := by rfl

@[simp, grind =]
theorem linearBlending_F₁ (t : ℝ) : linearBlending.F₁ t = t := by rfl

@[simp, grind =]
theorem linearBlending_F₁' (t : ℝ) : linearBlending.F₁' t = 1 := by rfl

/-- Cubic Hermite / Bézier blending pair `F₀(t) = 2 t^3 - 3 t^2 + 1`, `F₁(t) = -2 t^3 + 3 t^2`
from Eq. (6). -/
def cubicBezierBlending : BlendingPair where
  F₀ := fun t ↦ 2 * t ^ 3 - 3 * t ^ 2 + 1
  F₁ := fun t ↦ -2 * t ^ 3 + 3 * t ^ 2
  F₁' := fun t ↦ -6 * t ^ 2 + 6 * t
  add_eq_one := fun t ↦ by ring
  F₁_zero := by norm_num
  F₁_one := by norm_num
  hasDerivAt_F₁ := fun t ↦ by
    have h3 : HasDerivAt (fun x : ℝ ↦ (-2 : ℝ) * x ^ 3) ((-2 : ℝ) * (3 * t ^ 2)) t :=
      (hasDerivAt_pow 3 t).const_mul (-2)
    have h2 : HasDerivAt (fun x : ℝ ↦ (3 : ℝ) * x ^ 2) ((3 : ℝ) * (2 * t ^ 1)) t :=
      (hasDerivAt_pow 2 t).const_mul 3
    convert h3.fun_add h2 using 1
    ring

@[simp, grind =]
theorem cubicBezierBlending_F₀ (t : ℝ) :
    cubicBezierBlending.F₀ t = 2 * t ^ 3 - 3 * t ^ 2 + 1 := by rfl

@[simp, grind =]
theorem cubicBezierBlending_F₁ (t : ℝ) :
    cubicBezierBlending.F₁ t = -2 * t ^ 3 + 3 * t ^ 2 := by rfl

@[simp, grind =]
theorem cubicBezierBlending_F₁' (t : ℝ) :
    cubicBezierBlending.F₁' t = -6 * t ^ 2 + 6 * t := by rfl

/-- Cubic Bernstein basis expansion (Eq. (6)): `F₀(t) = B₀³(t) + B₁³(t)` and
`F₁(t) = B₂³(t) + B₃³(t)`. -/
theorem cubicBezierBlending_eq_bernstein (t : ℝ) :
    cubicBezierBlending.F₀ t = Bezier.bernsteinEval 3 0 t + Bezier.bernsteinEval 3 1 t ∧
    cubicBezierBlending.F₁ t = Bezier.bernsteinEval 3 2 t + Bezier.bernsteinEval 3 3 t := by
  simp only [cubicBezierBlending_F₀, cubicBezierBlending_F₁, Bezier.bernsteinEval_def]
  norm_num [Nat.choose]
  constructor <;> ring

/-- Counterexample recording the swapped linear blending typo in Eq. (5) of `arXiv:2512.21656v1`:
`F₀(t) = t, F₁(t) = 1 - t` violates the Kronecker-delta endpoint conditions `F₀(0) = 1`,
`F₁(1) = 1` of Eq. (3). -/
theorem linear_blending_typo_counterexample :
    let F₀ : ℝ → ℝ := fun t ↦ t
    let F₁ : ℝ → ℝ := fun t ↦ 1 - t
    F₀ 0 ≠ 1 ∧ F₁ 0 ≠ 0 ∧ F₀ 1 ≠ 0 ∧ F₁ 1 ≠ 1 := by
  norm_num

/-- Six compatible boundary surfaces of a hexahedral Coons volume, indexed consistently with
Eq. (4) of `arXiv:2512.21656v1`:
- `S₁(u, v) = T(u, v, 0)` (bottom face `w = 0`),
- `S₂(u, v) = T(u, v, 1)` (top face `w = 1`),
- `S₃(u, w) = T(u, 0, w)` (front face `v = 0`),
- `S₄(u, w) = T(u, 1, w)` (back face `v = 1`),
- `S₅(v, w) = T(1, v, w)` (right face `u = 1`),
- `S₆(v, w) = T(0, v, w)` (left face `u = 0`).

The twelve shared-edge compatibility identities follow the geometric identifications of Eq. (4). -/
structure BoundarySurfaces where
  /-- Bottom boundary surface `S₁(u, v) = T(u, v, 0)`. -/
  S₁ : ℝ → ℝ → Vec3
  /-- Top boundary surface `S₂(u, v) = T(u, v, 1)`. -/
  S₂ : ℝ → ℝ → Vec3
  /-- Front boundary surface `S₃(u, w) = T(u, 0, w)`. -/
  S₃ : ℝ → ℝ → Vec3
  /-- Back boundary surface `S₄(u, w) = T(u, 1, w)`. -/
  S₄ : ℝ → ℝ → Vec3
  /-- Right boundary surface `S₅(v, w) = T(1, v, w)`. -/
  S₅ : ℝ → ℝ → Vec3
  /-- Left boundary surface `S₆(v, w) = T(0, v, w)`. -/
  S₆ : ℝ → ℝ → Vec3
  /-- Shared edge `u = 0, w = 0`: `S₁(0, v) = S₆(v, 0)`. -/
  compat_S₁_S₆ : ∀ v, S₁ 0 v = S₆ v 0
  /-- Shared edge `u = 1, w = 0`: `S₁(1, v) = S₅(v, 0)`. -/
  compat_S₁_S₅ : ∀ v, S₁ 1 v = S₅ v 0
  /-- Shared edge `v = 0, w = 0`: `S₁(u, 0) = S₃(u, 0)`. -/
  compat_S₁_S₃ : ∀ u, S₁ u 0 = S₃ u 0
  /-- Shared edge `v = 1, w = 0`: `S₁(u, 1) = S₄(u, 0)`. -/
  compat_S₁_S₄ : ∀ u, S₁ u 1 = S₄ u 0
  /-- Shared edge `v = 0, w = 1`: `S₂(u, 0) = S₃(u, 1)`. -/
  compat_S₂_S₃ : ∀ u, S₂ u 0 = S₃ u 1
  /-- Shared edge `v = 1, w = 1`: `S₂(u, 1) = S₄(u, 1)`. -/
  compat_S₂_S₄ : ∀ u, S₂ u 1 = S₄ u 1
  /-- Shared edge `u = 0, w = 1`: `S₂(0, v) = S₆(v, 1)`. -/
  compat_S₂_S₆ : ∀ v, S₂ 0 v = S₆ v 1
  /-- Shared edge `u = 1, w = 1`: `S₂(1, v) = S₅(v, 1)`. -/
  compat_S₂_S₅ : ∀ v, S₂ 1 v = S₅ v 1
  /-- Shared edge `u = 0, v = 0`: `S₃(0, w) = S₆(0, w)`. -/
  compat_S₃_S₆ : ∀ w, S₃ 0 w = S₆ 0 w
  /-- Shared edge `u = 1, v = 0`: `S₃(1, w) = S₅(0, w)`. -/
  compat_S₃_S₅ : ∀ w, S₃ 1 w = S₅ 0 w
  /-- Shared edge `u = 0, v = 1`: `S₄(0, w) = S₆(1, w)`. -/
  compat_S₄_S₆ : ∀ w, S₄ 0 w = S₆ 1 w
  /-- Shared edge `u = 1, v = 1`: `S₄(1, w) = S₅(1, w)`. -/
  compat_S₄_S₅ : ∀ w, S₄ 1 w = S₅ 1 w

/-- Witness showing that the literal edge-compatibility indices in Eq. (1) of `arXiv:2512.21656v1`
(`S₁(0, v) = S₅(v, 0)`, `S₁(1, v) = S₆(v, 1)`, etc.) are inconsistent with the face assignments in
Eq. (4) (`S₁(u, v) = T(u, v, 0)`, `S₅(v, w) = T(1, v, w)`, `S₆(v, w) = T(0, v, w)`) even on the
identity unit cube `T(u, v, w) = (u, v, w)`. -/
theorem boundary_compatibility_index_mismatch_witness :
    let T : ℝ → ℝ → ℝ → Vec3 := fun u v w ↦ mkVec3 u v w
    let S₁ : ℝ → ℝ → Vec3 := fun u v ↦ T u v 0
    let S₅ : ℝ → ℝ → Vec3 := fun v w ↦ T 1 v w
    let S₆ : ℝ → ℝ → Vec3 := fun v w ↦ T 0 v w
    S₁ 0 0 ≠ S₅ 0 0 ∧ S₁ 1 0 ≠ S₆ 0 1 ∧ S₁ 0 0 = S₆ 0 0 ∧ S₁ 1 0 = S₅ 0 0 := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro h
    have h0 := congrArg (fun x : Vec3 ↦ x 0) h
    simp only [mkVec3_apply_zero] at h0
    norm_num at h0
  · intro h
    have h0 := congrArg (fun x : Vec3 ↦ x 0) h
    simp only [mkVec3_apply_zero] at h0
    norm_num at h0

/-- The Coons volume mapping `T(u, v, w)` of Eq. (2) constructed from six compatible boundary
surfaces `S` and blending pair `B`. -/
def coonsMap (B : BlendingPair) (S : BoundarySurfaces) (u v w : ℝ) : Vec3 :=
  B.F₀ u • S.S₆ v w + B.F₁ u • S.S₅ v w +
  B.F₀ v • S.S₃ u w + B.F₁ v • S.S₄ u w +
  B.F₀ w • S.S₁ u v + B.F₁ w • S.S₂ u v -
  ((B.F₀ u * B.F₀ v) • S.S₃ 0 w + (B.F₀ u * B.F₁ v) • S.S₄ 0 w +
   (B.F₁ u * B.F₀ v) • S.S₃ 1 w + (B.F₁ u * B.F₁ v) • S.S₄ 1 w) -
  ((B.F₀ v * B.F₀ w) • S.S₁ u 0 + (B.F₀ v * B.F₁ w) • S.S₂ u 0 +
   (B.F₁ v * B.F₀ w) • S.S₁ u 1 + (B.F₁ v * B.F₁ w) • S.S₂ u 1) -
  ((B.F₀ w * B.F₀ u) • S.S₁ 0 v + (B.F₀ w * B.F₁ u) • S.S₁ 1 v +
   (B.F₁ w * B.F₀ u) • S.S₂ 0 v + (B.F₁ w * B.F₁ u) • S.S₂ 1 v) +
  (B.F₀ w * B.F₀ u * B.F₀ v) • S.S₁ 0 0 + (B.F₀ w * B.F₀ u * B.F₁ v) • S.S₁ 0 1 +
  (B.F₀ w * B.F₁ u * B.F₀ v) • S.S₁ 1 0 + (B.F₀ w * B.F₁ u * B.F₁ v) • S.S₁ 1 1 +
  (B.F₁ w * B.F₀ u * B.F₀ v) • S.S₂ 0 0 + (B.F₁ w * B.F₀ u * B.F₁ v) • S.S₂ 0 1 +
  (B.F₁ w * B.F₁ u * B.F₀ v) • S.S₂ 1 0 + (B.F₁ w * B.F₁ u * B.F₁ v) • S.S₂ 1 1

/-- Definitional formula for `coonsMap`. -/
theorem coonsMap_def (B : BlendingPair) (S : BoundarySurfaces) (u v w : ℝ) :
    coonsMap B S u v w =
      B.F₀ u • S.S₆ v w + B.F₁ u • S.S₅ v w +
      B.F₀ v • S.S₃ u w + B.F₁ v • S.S₄ u w +
      B.F₀ w • S.S₁ u v + B.F₁ w • S.S₂ u v -
      ((B.F₀ u * B.F₀ v) • S.S₃ 0 w + (B.F₀ u * B.F₁ v) • S.S₄ 0 w +
       (B.F₁ u * B.F₀ v) • S.S₃ 1 w + (B.F₁ u * B.F₁ v) • S.S₄ 1 w) -
      ((B.F₀ v * B.F₀ w) • S.S₁ u 0 + (B.F₀ v * B.F₁ w) • S.S₂ u 0 +
       (B.F₁ v * B.F₀ w) • S.S₁ u 1 + (B.F₁ v * B.F₁ w) • S.S₂ u 1) -
      ((B.F₀ w * B.F₀ u) • S.S₁ 0 v + (B.F₀ w * B.F₁ u) • S.S₁ 1 v +
       (B.F₁ w * B.F₀ u) • S.S₂ 0 v + (B.F₁ w * B.F₁ u) • S.S₂ 1 v) +
      (B.F₀ w * B.F₀ u * B.F₀ v) • S.S₁ 0 0 + (B.F₀ w * B.F₀ u * B.F₁ v) • S.S₁ 0 1 +
      (B.F₀ w * B.F₁ u * B.F₀ v) • S.S₁ 1 0 + (B.F₀ w * B.F₁ u * B.F₁ v) • S.S₁ 1 1 +
      (B.F₁ w * B.F₀ u * B.F₀ v) • S.S₂ 0 0 + (B.F₁ w * B.F₀ u * B.F₁ v) • S.S₂ 0 1 +
      (B.F₁ w * B.F₁ u * B.F₀ v) • S.S₂ 1 0 + (B.F₁ w * B.F₁ u * B.F₁ v) • S.S₂ 1 1 := by rfl

@[simp, grind =]
theorem coonsMap_boundary_w0 (B : BlendingPair) (S : BoundarySurfaces) (u v : ℝ) :
    coonsMap B S u v 0 = S.S₁ u v := by
  simp only [coonsMap_def, B.F₀_zero, B.F₁_zero, one_mul, zero_mul, mul_zero, one_smul, zero_smul,
    add_zero, S.compat_S₁_S₆, S.compat_S₁_S₅, S.compat_S₁_S₃, S.compat_S₁_S₄,
    S.compat_S₃_S₆, S.compat_S₃_S₅, S.compat_S₄_S₆, S.compat_S₄_S₅]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

@[simp, grind =]
theorem coonsMap_boundary_w1 (B : BlendingPair) (S : BoundarySurfaces) (u v : ℝ) :
    coonsMap B S u v 1 = S.S₂ u v := by
  simp only [coonsMap_def, B.F₀_one, B.F₁_one, one_mul, zero_mul, mul_zero, one_smul, zero_smul,
    add_zero, zero_add, S.compat_S₂_S₆, S.compat_S₂_S₅, S.compat_S₂_S₃, S.compat_S₂_S₄,
    S.compat_S₃_S₆, S.compat_S₃_S₅, S.compat_S₄_S₆, S.compat_S₄_S₅]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

@[simp, grind =]
theorem coonsMap_boundary_v0 (B : BlendingPair) (S : BoundarySurfaces) (u w : ℝ) :
    coonsMap B S u 0 w = S.S₃ u w := by
  simp only [coonsMap_def, B.F₀_zero, B.F₁_zero, one_mul, zero_mul, mul_zero, mul_one, one_smul,
    zero_smul, add_zero, S.compat_S₁_S₃, S.compat_S₂_S₃, S.compat_S₃_S₆, S.compat_S₃_S₅]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

@[simp, grind =]
theorem coonsMap_boundary_v1 (B : BlendingPair) (S : BoundarySurfaces) (u w : ℝ) :
    coonsMap B S u 1 w = S.S₄ u w := by
  simp only [coonsMap_def, B.F₀_one, B.F₁_one, one_mul, zero_mul, mul_zero, mul_one, one_smul,
    zero_smul, add_zero, zero_add, S.compat_S₁_S₄, S.compat_S₂_S₄, S.compat_S₄_S₆, S.compat_S₄_S₅]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

@[simp, grind =]
theorem coonsMap_boundary_u1 (B : BlendingPair) (S : BoundarySurfaces) (v w : ℝ) :
    coonsMap B S 1 v w = S.S₅ v w := by
  simp only [coonsMap_def, B.F₀_one, B.F₁_one, one_mul, zero_mul, mul_zero, mul_one, one_smul,
    zero_smul, add_zero, zero_add, S.compat_S₁_S₅, S.compat_S₂_S₅, S.compat_S₃_S₅, S.compat_S₄_S₅]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

@[simp, grind =]
theorem coonsMap_boundary_u0 (B : BlendingPair) (S : BoundarySurfaces) (v w : ℝ) :
    coonsMap B S 0 v w = S.S₆ v w := by
  simp only [coonsMap_def, B.F₀_zero, B.F₁_zero, one_mul, zero_mul, mul_zero, mul_one, one_smul,
    zero_smul, add_zero, S.compat_S₁_S₆, S.compat_S₂_S₆, S.compat_S₃_S₆, S.compat_S₄_S₆]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Deviation vector field `λ₁(v, w)` from Eq. (8) appearing in `∂_u T = F₁'(u) λ₁ + φ₁`. -/
def lambda1 (B : BlendingPair) (S : BoundarySurfaces) (v w : ℝ) : Vec3 :=
  (S.S₅ v w - S.S₆ v w) +
  B.F₀ v • (S.S₃ 0 w - S.S₃ 1 w) + B.F₁ v • (S.S₄ 0 w - S.S₄ 1 w) +
  B.F₀ w • (S.S₁ 0 v - S.S₁ 1 v) + B.F₁ w • (S.S₂ 0 v - S.S₂ 1 v) -
  (B.F₀ v * B.F₀ w) • (S.S₁ 0 0 - S.S₁ 1 0) -
  (B.F₁ v * B.F₀ w) • (S.S₁ 0 1 - S.S₁ 1 1) -
  (B.F₀ v * B.F₁ w) • (S.S₂ 0 0 - S.S₂ 1 0) -
  (B.F₁ v * B.F₁ w) • (S.S₂ 0 1 - S.S₂ 1 1)

/-- Definitional formula for `lambda1`. -/
theorem lambda1_def (B : BlendingPair) (S : BoundarySurfaces) (v w : ℝ) :
    lambda1 B S v w =
      (S.S₅ v w - S.S₆ v w) +
      B.F₀ v • (S.S₃ 0 w - S.S₃ 1 w) + B.F₁ v • (S.S₄ 0 w - S.S₄ 1 w) +
      B.F₀ w • (S.S₁ 0 v - S.S₁ 1 v) + B.F₁ w • (S.S₂ 0 v - S.S₂ 1 v) -
      (B.F₀ v * B.F₀ w) • (S.S₁ 0 0 - S.S₁ 1 0) -
      (B.F₁ v * B.F₀ w) • (S.S₁ 0 1 - S.S₁ 1 1) -
      (B.F₀ v * B.F₁ w) • (S.S₂ 0 0 - S.S₂ 1 0) -
      (B.F₁ v * B.F₁ w) • (S.S₂ 0 1 - S.S₂ 1 1) := by rfl

/-- Deviation vector field `λ₂(u, w)` from Eq. (8) appearing in `∂_v T = F₁'(v) λ₂ + φ₂`. -/
def lambda2 (B : BlendingPair) (S : BoundarySurfaces) (u w : ℝ) : Vec3 :=
  (S.S₄ u w - S.S₃ u w) +
  B.F₀ u • (S.S₃ 0 w - S.S₄ 0 w) + B.F₁ u • (S.S₃ 1 w - S.S₄ 1 w) +
  B.F₀ w • (S.S₁ u 0 - S.S₁ u 1) + B.F₁ w • (S.S₂ u 0 - S.S₂ u 1) -
  (B.F₀ u * B.F₀ w) • (S.S₁ 0 0 - S.S₁ 0 1) -
  (B.F₁ u * B.F₀ w) • (S.S₁ 1 0 - S.S₁ 1 1) -
  (B.F₀ u * B.F₁ w) • (S.S₂ 0 0 - S.S₂ 0 1) -
  (B.F₁ u * B.F₁ w) • (S.S₂ 1 0 - S.S₂ 1 1)

/-- Definitional formula for `lambda2`. -/
theorem lambda2_def (B : BlendingPair) (S : BoundarySurfaces) (u w : ℝ) :
    lambda2 B S u w =
      (S.S₄ u w - S.S₃ u w) +
      B.F₀ u • (S.S₃ 0 w - S.S₄ 0 w) + B.F₁ u • (S.S₃ 1 w - S.S₄ 1 w) +
      B.F₀ w • (S.S₁ u 0 - S.S₁ u 1) + B.F₁ w • (S.S₂ u 0 - S.S₂ u 1) -
      (B.F₀ u * B.F₀ w) • (S.S₁ 0 0 - S.S₁ 0 1) -
      (B.F₁ u * B.F₀ w) • (S.S₁ 1 0 - S.S₁ 1 1) -
      (B.F₀ u * B.F₁ w) • (S.S₂ 0 0 - S.S₂ 0 1) -
      (B.F₁ u * B.F₁ w) • (S.S₂ 1 0 - S.S₂ 1 1) := by rfl

/-- Deviation vector field `λ₃(u, v)` from Eq. (8) appearing in `∂_w T = F₁'(w) λ₃ + φ₃`. -/
def lambda3 (B : BlendingPair) (S : BoundarySurfaces) (u v : ℝ) : Vec3 :=
  (S.S₂ u v - S.S₁ u v) +
  B.F₀ u • (S.S₁ 0 v - S.S₂ 0 v) + B.F₁ u • (S.S₁ 1 v - S.S₂ 1 v) +
  B.F₀ v • (S.S₁ u 0 - S.S₂ u 0) + B.F₁ v • (S.S₁ u 1 - S.S₂ u 1) -
  (B.F₀ u * B.F₀ v) • (S.S₁ 0 0 - S.S₂ 0 0) -
  (B.F₁ u * B.F₀ v) • (S.S₁ 1 0 - S.S₂ 1 0) -
  (B.F₀ u * B.F₁ v) • (S.S₁ 0 1 - S.S₂ 0 1) -
  (B.F₁ u * B.F₁ v) • (S.S₁ 1 1 - S.S₂ 1 1)

/-- Definitional formula for `lambda3`. -/
theorem lambda3_def (B : BlendingPair) (S : BoundarySurfaces) (u v : ℝ) :
    lambda3 B S u v =
      (S.S₂ u v - S.S₁ u v) +
      B.F₀ u • (S.S₁ 0 v - S.S₂ 0 v) + B.F₁ u • (S.S₁ 1 v - S.S₂ 1 v) +
      B.F₀ v • (S.S₁ u 0 - S.S₂ u 0) + B.F₁ v • (S.S₁ u 1 - S.S₂ u 1) -
      (B.F₀ u * B.F₀ v) • (S.S₁ 0 0 - S.S₂ 0 0) -
      (B.F₁ u * B.F₀ v) • (S.S₁ 1 0 - S.S₂ 1 0) -
      (B.F₀ u * B.F₁ v) • (S.S₁ 0 1 - S.S₂ 0 1) -
      (B.F₁ u * B.F₁ v) • (S.S₁ 1 1 - S.S₂ 1 1) := by rfl

/-- Blended boundary-tangent vector field `φ₁(u, v, w)` from Eq. (9) given the `u`-derivatives of
the boundary surfaces `S₁, S₂, S₃, S₄`. -/
def phi1 (B : BlendingPair) (dS₁u dS₂u dS₃u dS₄u : ℝ → ℝ → Vec3) (u v w : ℝ) : Vec3 :=
  B.F₀ v • dS₃u u w + B.F₁ v • dS₄u u w + B.F₀ w • dS₁u u v + B.F₁ w • dS₂u u v -
  (B.F₀ v * B.F₀ w) • dS₁u u 0 - (B.F₁ v * B.F₀ w) • dS₁u u 1 -
  (B.F₀ v * B.F₁ w) • dS₂u u 0 - (B.F₁ v * B.F₁ w) • dS₂u u 1

/-- Definitional formula for `phi1`. -/
theorem phi1_def (B : BlendingPair) (dS₁u dS₂u dS₃u dS₄u : ℝ → ℝ → Vec3) (u v w : ℝ) :
    phi1 B dS₁u dS₂u dS₃u dS₄u u v w =
      B.F₀ v • dS₃u u w + B.F₁ v • dS₄u u w + B.F₀ w • dS₁u u v + B.F₁ w • dS₂u u v -
      (B.F₀ v * B.F₀ w) • dS₁u u 0 - (B.F₁ v * B.F₀ w) • dS₁u u 1 -
      (B.F₀ v * B.F₁ w) • dS₂u u 0 - (B.F₁ v * B.F₁ w) • dS₂u u 1 := by rfl

/-- Blended boundary-tangent vector field `φ₂(u, v, w)` (repaired Eq. (9)) given the
`v`-derivatives of `S₁, S₂, S₅, S₆`, pairing `F₀(u)` with `S₆ = T(0, ·, ·)` and `F₁(u)` with
`S₅ = T(1, ·, ·)`. -/
def phi2 (B : BlendingPair) (dS₁v dS₂v dS₅v dS₆v : ℝ → ℝ → Vec3) (u v w : ℝ) : Vec3 :=
  B.F₀ u • dS₆v v w + B.F₁ u • dS₅v v w + B.F₀ w • dS₁v u v + B.F₁ w • dS₂v u v -
  (B.F₀ u * B.F₀ w) • dS₁v 0 v - (B.F₁ u * B.F₀ w) • dS₁v 1 v -
  (B.F₀ u * B.F₁ w) • dS₂v 0 v - (B.F₁ u * B.F₁ w) • dS₂v 1 v

/-- Definitional formula for `phi2`. -/
theorem phi2_def (B : BlendingPair) (dS₁v dS₂v dS₅v dS₆v : ℝ → ℝ → Vec3) (u v w : ℝ) :
    phi2 B dS₁v dS₂v dS₅v dS₆v u v w =
      B.F₀ u • dS₆v v w + B.F₁ u • dS₅v v w + B.F₀ w • dS₁v u v + B.F₁ w • dS₂v u v -
      (B.F₀ u * B.F₀ w) • dS₁v 0 v - (B.F₁ u * B.F₀ w) • dS₁v 1 v -
      (B.F₀ u * B.F₁ w) • dS₂v 0 v - (B.F₁ u * B.F₁ w) • dS₂v 1 v := by rfl

/-- Blended boundary-tangent vector field `φ₃(u, v, w)` (repaired Eq. (9)) given the
`w`-derivatives of `S₃, S₄, S₅, S₆`, pairing `F₀(u)` with `S₆ = T(0, ·, ·)` and `F₁(u)` with
`S₅ = T(1, ·, ·)`. -/
def phi3 (B : BlendingPair) (dS₃w dS₄w dS₅w dS₆w : ℝ → ℝ → Vec3) (u v w : ℝ) : Vec3 :=
  B.F₀ u • dS₆w v w + B.F₁ u • dS₅w v w + B.F₀ v • dS₃w u w + B.F₁ v • dS₄w u w -
  (B.F₀ u * B.F₀ v) • dS₃w 0 w - (B.F₁ u * B.F₀ v) • dS₃w 1 w -
  (B.F₀ u * B.F₁ v) • dS₄w 0 w - (B.F₁ u * B.F₁ v) • dS₄w 1 w

/-- Definitional formula for `phi3`. -/
theorem phi3_def (B : BlendingPair) (dS₃w dS₄w dS₅w dS₆w : ℝ → ℝ → Vec3) (u v w : ℝ) :
    phi3 B dS₃w dS₄w dS₅w dS₆w u v w =
      B.F₀ u • dS₆w v w + B.F₁ u • dS₅w v w + B.F₀ v • dS₃w u w + B.F₁ v • dS₄w u w -
      (B.F₀ u * B.F₀ v) • dS₃w 0 w - (B.F₁ u * B.F₀ v) • dS₃w 1 w -
      (B.F₀ u * B.F₁ v) • dS₄w 0 w - (B.F₁ u * B.F₁ v) • dS₄w 1 w := by rfl

end Papers.arxiv_2512_21656
