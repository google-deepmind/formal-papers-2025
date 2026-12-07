module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoav Segev, "Two axes in non-associative
   algebras with a Frobenius form", arXiv:2506.11303v6, https://arxiv.org/abs/2506.11303v6.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11303.Defs
public import TauCeti.Algebra.Lie.Derivation.Basic

import Mathlib.Tactic.LinearCombination

/-!
# Derivation Criterion for Left-Multiplication Commutators

Derivation criteria for commutators of left-multiplication operators $[L_a, L_v]$ and $[L_a, L_b]$
associated with a primitive axis `a` of Jordan type $1/2$ in a commutative nonassociative algebra
equipped with a Frobenius bilinear form over a field of characteristic $\ne 2$, formalizing
Section 3 (lines 604–964) and the introductory derivation theorem Theorem 1.2 of Yoav Segev,
*Two axes in non-associative algebras with a Frobenius form* (`arXiv:2506.11303v6`,
`Yoav261final.tex`, https://arxiv.org/abs/2506.11303v6).

## Main declarations

- `mulLeftCommutator`, `mulLeftCommutator_def`, `mulLeftCommutator_apply`,
  `mulLeftCommutator_eq_lie`, `mulLeftCommutator_self`, `mulLeftCommutator_skew`,
  `mulLeftCommutator_zero_left`, `mulLeftCommutator_zero_right`, `mulLeftCommutator_add_left`,
  `mulLeftCommutator_add_right`, `mulLeftCommutator_neg_left`, `mulLeftCommutator_neg_right`,
  `mulLeftCommutator_sub_left`, `mulLeftCommutator_sub_right`, `mulLeftCommutator_smul_left`,
  `mulLeftCommutator_smul_right`, `mulLeftCommutator_axis_zeroPart`,
  `mulLeftCommutator_axis_eq_etaPart`, `mulLeftCommutator_mem_derivation_iff_etaPart`
- Peirce-component multiplication formulas: `jordanZeroPart_mul_of_mem_zero`,
  `jordanEtaPart_mul_of_mem_zero`, `frobenius_axis_mul_of_mem_half`,
  `jordanZeroPart_mul_of_mem_half`, `jordanEtaPart_mul_of_mem_half`, `half_mul_half_mul_half_mem`
- `der1_part1`, `der1_part2`, `der1_part3`, `der1_part4`, `der1_part5`, `der1_part6`
- `der2_part1`, `der2_part2`, `der2_part3`, `der2_part4`
- `der3_part1`, `der3_part2`, `der3_part3`, `der3_part4`
- `der4_part1`, `der4_part2`, `der4_part3`, `der4_part4`
- `der5_part1`, `der5_part2`, `der5_part3`, `der5_part4`
- `mulLeftCommutator_half_axis`, `mulLeftCommutator_half_leibniz_axis`,
  `frobenius_axis_mulLeftCommutator_half`, `frobenius_axis_mulLeftCommutator_half_leibniz`,
  `mulLeftCommutator_half_mem_derivation_iff`, `thm_der`

## Source correspondence

- `Yoav261final.tex`:
  - Section 3, Definition 3.1 (lines 610–621) — `TauCeti.derivationLieAlgebra`,
    `mulLeftCommutator`
  - Section 3, Lemma 3.2 (lines 624–669) — `der1_part1` through `der1_part6`
  - Section 3, Lemma 3.3 (lines 672–714) — `der2_part1` through `der2_part4`
  - Section 3, Lemma 3.4 (lines 719–757) — `der3_part1` through `der3_part4`
  - Section 3, Lemma 3.5 (lines 760–823) — `der4_part1` through `der4_part4`
  - Section 3, Lemma 3.6 (lines 826–880) — `der5_part1` through `der5_part4`
  - Section 3, Equation (3.1) (lines 906–910) — `mulLeftCommutator_axis_zeroPart`,
    `mulLeftCommutator_axis_eq_etaPart`, `mulLeftCommutator_mem_derivation_iff_etaPart`
  - Section 3, Theorem 3.7 (lines 883–964) and Section 1, Theorem 1.2
    (lines 333–353) — `mulLeftCommutator_half_mem_derivation_iff`, `thm_der`
-/

public section

namespace Papers.arxiv_2506_11303

open AxialAlgebra

private lemma isScalarTower_of_comm {R M : Type*} [NonUnitalNonAssocCommRing M]
    [SMul R M] [SMulCommClass R M M] : IsScalarTower R M M :=
  ⟨fun _ _ _ ↦ by simp only [smul_eq_mul]; rw [mul_comm, mul_smul_comm, mul_comm]⟩

private lemma four_ne_zero {K : Type*} [Field K] [NeZero (2 : K)] : (4 : K) ≠ 0 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [show (4 : K) = 2 * 2 by ring]
  exact mul_ne_zero h2 h2

private lemma eight_ne_zero {K : Type*} [Field K] [NeZero (2 : K)] : (8 : K) ≠ 0 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  rw [show (8 : K) = 2 * 4 by ring]
  exact mul_ne_zero h2 h4

private lemma two_inv_mul_two_inv {K : Type*} [Field K] [NeZero (2 : K)] :
    (2⁻¹ : K) * (2⁻¹ : K) = 4⁻¹ := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  field_simp
  ring

private lemma two_inv_mul_four_inv {K : Type*} [Field K] [NeZero (2 : K)] :
    (2⁻¹ : K) * (4⁻¹ : K) = 8⁻¹ := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h8 : (8 : K) ≠ 0 := eight_ne_zero
  field_simp
  ring

private lemma four_inv_add_four_inv {K : Type*} [Field K] [NeZero (2 : K)] :
    (4⁻¹ : K) + (4⁻¹ : K) = 2⁻¹ := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  field_simp
  ring

private lemma neg_two_inv_ne_zero {K : Type*} [Field K] [NeZero (2 : K)] :
    -(2⁻¹ : K) ≠ 0 :=
  neg_ne_zero.mpr two_inv_ne_zero

/-! ### 1. Commutators of left-multiplication operators -/

/-- The commutator $[L_x, L_y] = L_x L_y - L_y L_x$ of two left-multiplication endomorphisms on a
nonassociative `K`-algebra `A`, acting by $[L_x, L_y](z) = x(y z) - y(x z)$. -/
def mulLeftCommutator (K : Type*) {A : Type*} [Semiring K] [NonUnitalNonAssocRing A]
    [Module K A] [SMulCommClass K A A] (x y : A) : Module.End K A :=
  LinearMap.mulLeft K x * LinearMap.mulLeft K y - LinearMap.mulLeft K y * LinearMap.mulLeft K x

section MulLeftCommutatorBasic

variable {K A : Type*} [Semiring K] [NonUnitalNonAssocRing A] [Module K A] [SMulCommClass K A A]

/-- Unfolding formula for `mulLeftCommutator`. -/
theorem mulLeftCommutator_def (x y : A) :
    mulLeftCommutator K x y =
      LinearMap.mulLeft K x * LinearMap.mulLeft K y -
        LinearMap.mulLeft K y * LinearMap.mulLeft K x := by rfl

/-- Evaluation of the left-multiplication commutator: $[L_x, L_y](z) = x(y z) - y(x z)$. -/
@[simp, grind =] theorem mulLeftCommutator_apply (x y z : A) :
    mulLeftCommutator K x y z = x * (y * z) - y * (x * z) := by rfl

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Under the associative-ring Lie bracket on `Module.End K A`, `mulLeftCommutator K x y` equals
the commutator bracket `⁅LinearMap.mulLeft K x, LinearMap.mulLeft K y⁆`. -/
theorem mulLeftCommutator_eq_lie (x y : A) :
    mulLeftCommutator K x y = ⁅LinearMap.mulLeft K x, LinearMap.mulLeft K y⁆ := by rfl

/-- Every left-multiplication operator commutes with itself: $[L_x, L_x] = 0$. -/
@[simp, grind =] theorem mulLeftCommutator_self (x : A) :
    mulLeftCommutator K x x = 0 := by
  ext z
  simp

/-- Skew-symmetry $[L_x, L_y] = -[L_y, L_x]$ of the left-multiplication commutator. -/
theorem mulLeftCommutator_skew (x y : A) :
    mulLeftCommutator K x y = -mulLeftCommutator K y x := by
  ext z
  simp

/-- Vanishing $[L_0, L_y] = 0$ in the first argument. -/
@[simp, grind =] theorem mulLeftCommutator_zero_left (y : A) :
    mulLeftCommutator K (0 : A) y = 0 := by
  ext z
  simp

/-- Vanishing $[L_x, L_0] = 0$ in the second argument. -/
@[simp, grind =] theorem mulLeftCommutator_zero_right (x : A) :
    mulLeftCommutator K x (0 : A) = 0 := by
  ext z
  simp

/-- Additivity $[L_{x_1 + x_2}, L_y] = [L_{x_1}, L_y] + [L_{x_2}, L_y]$ in the first argument. -/
theorem mulLeftCommutator_add_left (x₁ x₂ y : A) :
    mulLeftCommutator K (x₁ + x₂) y = mulLeftCommutator K x₁ y + mulLeftCommutator K x₂ y := by
  ext z
  simp only [mulLeftCommutator_apply, LinearMap.add_apply, add_mul, mul_add]
  abel

/-- Additivity $[L_x, L_{y_1 + y_2}] = [L_x, L_{y_1}] + [L_x, L_{y_2}]$ in the second argument. -/
theorem mulLeftCommutator_add_right (x y₁ y₂ : A) :
    mulLeftCommutator K x (y₁ + y₂) = mulLeftCommutator K x y₁ + mulLeftCommutator K x y₂ := by
  ext z
  simp only [mulLeftCommutator_apply, LinearMap.add_apply, add_mul, mul_add]
  abel

/-- Negation $[L_{-x}, L_y] = -[L_x, L_y]$ in the first argument. -/
theorem mulLeftCommutator_neg_left (x y : A) :
    mulLeftCommutator K (-x) y = -mulLeftCommutator K x y := by
  ext z
  simp only [mulLeftCommutator_apply, LinearMap.neg_apply, neg_mul, mul_neg]
  abel

/-- Negation $[L_x, L_{-y}] = -[L_x, L_y]$ in the second argument. -/
theorem mulLeftCommutator_neg_right (x y : A) :
    mulLeftCommutator K x (-y) = -mulLeftCommutator K x y := by
  ext z
  simp only [mulLeftCommutator_apply, LinearMap.neg_apply, neg_mul, mul_neg]
  abel

/-- Subtraction $[L_{x_1 - x_2}, L_y] = [L_{x_1}, L_y] - [L_{x_2}, L_y]$ in the first argument. -/
theorem mulLeftCommutator_sub_left (x₁ x₂ y : A) :
    mulLeftCommutator K (x₁ - x₂) y = mulLeftCommutator K x₁ y - mulLeftCommutator K x₂ y := by
  rw [sub_eq_add_neg, mulLeftCommutator_add_left, mulLeftCommutator_neg_left, sub_eq_add_neg]

/-- Subtraction $[L_x, L_{y_1 - y_2}] = [L_x, L_{y_1}] - [L_x, L_{y_2}]$ in the second argument. -/
theorem mulLeftCommutator_sub_right (x y₁ y₂ : A) :
    mulLeftCommutator K x (y₁ - y₂) = mulLeftCommutator K x y₁ - mulLeftCommutator K x y₂ := by
  rw [sub_eq_add_neg, mulLeftCommutator_add_right, mulLeftCommutator_neg_right, sub_eq_add_neg]

end MulLeftCommutatorBasic

section MulLeftCommutatorSMul

variable {K A : Type*} [CommSemiring K] [NonUnitalNonAssocRing A] [Module K A]
  [SMulCommClass K A A] [IsScalarTower K A A]

/-- Scalar homogeneity $[L_{r x}, L_y] = r [L_x, L_y]$ in the first argument. -/
theorem mulLeftCommutator_smul_left (r : K) (x y : A) :
    mulLeftCommutator K (r • x) y = r • mulLeftCommutator K x y := by
  ext z
  simp only [mulLeftCommutator_apply, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm,
    smul_sub]

/-- Scalar homogeneity $[L_x, L_{r y}] = r [L_x, L_y]$ in the second argument. -/
theorem mulLeftCommutator_smul_right (r : K) (x y : A) :
    mulLeftCommutator K x (r • y) = r • mulLeftCommutator K x y := by
  ext z
  simp only [mulLeftCommutator_apply, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm,
    smul_sub]

end MulLeftCommutatorSMul

section MulLeftCommutatorAxis

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

/-- By Seress's lemma, left multiplication by a primitive axis `a` of Jordan type $1/2$ commutes
with left multiplication by any $x_0 \in A_0(a)$: $[L_a, L_{x_0}] = 0$. -/
theorem mulLeftCommutator_axis_zeroPart {B : LinearMap.BilinForm K A} {a : A}
    (ha : IsJordanHalfAxis B a) {x₀ : A} (hx₀ : x₀ ∈ eigenspace K a 0) :
    mulLeftCommutator K a x₀ = 0 := by
  ext z
  simp only [mulLeftCommutator_apply, LinearMap.zero_apply, axis_mul_zero_mul ha hx₀ z, sub_self]

/-- For a primitive axis `a` of Jordan type $1/2$ under a Frobenius form `B` and any $x \in A$,
the commutator $[L_a, L_x]$ depends only on the $1/2$-component $x_{1/2}$ of $x$. -/
theorem mulLeftCommutator_axis_eq_etaPart {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a) (x : A) :
    mulLeftCommutator K a x =
      mulLeftCommutator K a (jordanEtaPart ha.isPrimitiveAxis x) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  nth_rw 1 [eq_frobenius_add_jordanParts hB ha x]
  rw [mulLeftCommutator_add_right, mulLeftCommutator_add_right, mulLeftCommutator_smul_right,
    mulLeftCommutator_self, smul_zero, zero_add,
    mulLeftCommutator_axis_zeroPart ha (jordanZeroPart_mem ha.isPrimitiveAxis x), zero_add]

/-- For a primitive axis `a` of Jordan type $1/2$ under a Frobenius form `B` and any $x \in A$,
$[L_a, L_x]$ is a derivation of `A` if and only if $[L_a, L_{x_{1/2}}]$ is a derivation of `A`. -/
theorem mulLeftCommutator_mem_derivation_iff_etaPart [IsScalarTower K A A]
    {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) (x : A) :
    mulLeftCommutator K a x ∈ TauCeti.derivationLieAlgebra K A ↔
      mulLeftCommutator K a (jordanEtaPart ha.isPrimitiveAxis x) ∈
        TauCeti.derivationLieAlgebra K A := by
  rw [mulLeftCommutator_axis_eq_etaPart hB ha x]

end MulLeftCommutatorAxis

/-! ### 2. Peirce-component formulas for products with eigenvectors -/

section PeirceProductHelpers

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

/-- The $0$-component of $x y_0$ for $y_0 \in A_0(a)$ equals $x_0 y_0$. -/
theorem jordanZeroPart_mul_of_mem_zero {B : LinearMap.BilinForm K A}
    {a : A} (ha : IsJordanHalfAxis B a) (x : A) {y₀ : A} (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanZeroPart ha.isPrimitiveAxis (x * y₀) = jordanZeroPart ha.isPrimitiveAxis x * y₀ := by
  have := isScalarTower_of_comm (R := K) (M := A)
  nth_rw 1 [eq_axisProj_add_jordanParts ha.isPrimitiveAxis x]
  rw [add_mul, add_mul, smul_mul_assoc, axis_mul_of_mem_zero hy₀, smul_zero, zero_add,
    jordanZeroPart_add,
    jordanZeroPart_eq_self_of_mem_zero ha.isPrimitiveAxis
      (zero_mul_zero_mem ha (jordanZeroPart_mem ha.isPrimitiveAxis x) hy₀),
    jordanZeroPart_eq_zero_of_mem_half ha
      (half_mul_zero_mem ha (jordanEtaPart_mem ha.isPrimitiveAxis x) hy₀),
    add_zero]

/-- The $1/2$-component of $x y_0$ for $y_0 \in A_0(a)$ equals $x_{1/2} y_0$. -/
theorem jordanEtaPart_mul_of_mem_zero {B : LinearMap.BilinForm K A}
    {a : A} (ha : IsJordanHalfAxis B a) (x : A) {y₀ : A} (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanEtaPart ha.isPrimitiveAxis (x * y₀) = jordanEtaPart ha.isPrimitiveAxis x * y₀ := by
  have := isScalarTower_of_comm (R := K) (M := A)
  nth_rw 1 [eq_axisProj_add_jordanParts ha.isPrimitiveAxis x]
  rw [add_mul, add_mul, smul_mul_assoc, axis_mul_of_mem_zero hy₀, smul_zero, zero_add,
    jordanEtaPart_add,
    jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis
      (zero_mul_zero_mem ha (jordanZeroPart_mem ha.isPrimitiveAxis x) hy₀),
    jordanEtaPart_eq_self_of_mem_half ha
      (half_mul_zero_mem ha (jordanEtaPart_mem ha.isPrimitiveAxis x) hy₀),
    zero_add]

/-- The Frobenius pairing $B(a, x y_{1/2})$ for $y_{1/2} \in A_{1/2}(a)$ depends only on
$x_{1/2}$: $B(a, x y_{1/2}) = B(a, x_{1/2} y_{1/2})$. -/
theorem frobenius_axis_mul_of_mem_half {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) (x : A) {y₂ : A} (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    B a (x * y₂) = B a (jordanEtaPart ha.isPrimitiveAxis x * y₂) := by
  rw [mul_comm x y₂, frobenius_axis_half_mul_half hB hy₂,
    frobenius_eq_etaPart_left_of_mem_half hB ha hy₂ x,
    ← frobenius_axis_half_mul_half hB hy₂, mul_comm y₂]

/-- The $0$-component of $x y_{1/2}$ for $y_{1/2} \in A_{1/2}(a)$ equals $(x_{1/2} y_{1/2})_0$. -/
theorem jordanZeroPart_mul_of_mem_half {B : LinearMap.BilinForm K A}
    {a : A} (ha : IsJordanHalfAxis B a) (x : A) {y₂ : A} (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    jordanZeroPart ha.isPrimitiveAxis (x * y₂) =
      jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis x * y₂) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  nth_rw 1 [eq_axisProj_add_jordanParts ha.isPrimitiveAxis x]
  rw [add_mul, add_mul, smul_mul_assoc, axis_mul_of_mem_half hy₂,
    jordanZeroPart_add, jordanZeroPart_add, jordanZeroPart_smul, jordanZeroPart_smul,
    jordanZeroPart_eq_zero_of_mem_half ha hy₂,
    jordanZeroPart_eq_zero_of_mem_half ha
      (zero_mul_half_mem ha (jordanZeroPart_mem ha.isPrimitiveAxis x) hy₂),
    smul_zero, smul_zero, zero_add, zero_add]

/-- The $1/2$-component of $x y_{1/2}$ for $y_{1/2} \in A_{1/2}(a)$ equals
$2^{-1} B(a, x) y_{1/2} + x_0 y_{1/2}$. -/
theorem jordanEtaPart_mul_of_mem_half {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) (x : A) {y₂ : A} (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    jordanEtaPart ha.isPrimitiveAxis (x * y₂) =
      (2⁻¹ * B a x) • y₂ + jordanZeroPart ha.isPrimitiveAxis x * y₂ := by
  have := isScalarTower_of_comm (R := K) (M := A)
  nth_rw 1 [eq_frobenius_add_jordanParts hB ha x]
  rw [add_mul, add_mul, smul_mul_assoc, axis_mul_of_mem_half hy₂, smul_smul, mul_comm (B a x),
    jordanEtaPart_add, jordanEtaPart_add, jordanEtaPart_smul,
    jordanEtaPart_eq_self_of_mem_half ha hy₂,
    jordanEtaPart_eq_self_of_mem_half ha
      (zero_mul_half_mem ha (jordanZeroPart_mem ha.isPrimitiveAxis x) hy₂),
    jordanEtaPart_half_mul_half ha (jordanEtaPart_mem ha.isPrimitiveAxis x) hy₂, add_zero]

/-- For three elements $u_{1/2}, v_{1/2}, w_{1/2} \in A_{1/2}(a)$, the product
$(u_{1/2} v_{1/2}) w_{1/2}$ lies in $A_{1/2}(a)$. -/
theorem half_mul_half_mul_half_mem {B : LinearMap.BilinForm K A}
    {a : A} (ha : IsJordanHalfAxis B a) {u₂ v₂ w₂ : A}
    (hu₂ : u₂ ∈ eigenspace K a 2⁻¹) (hv₂ : v₂ ∈ eigenspace K a 2⁻¹)
    (hw₂ : w₂ ∈ eigenspace K a 2⁻¹) :
    (u₂ * v₂) * w₂ ∈ eigenspace K a 2⁻¹ := by
  have := isScalarTower_of_comm (R := K) (M := A)
  obtain ⟨u, hu, z₀, hz₀, hprod⟩ := Submodule.mem_sup.mp (half_mul_half_mem ha hu₂ hv₂)
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
  rw [← hprod, add_mul, smul_mul_assoc, axis_mul_of_mem_half hw₂]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hw₂))
    (zero_mul_half_mem ha hz₀ hw₂)

end PeirceProductHelpers

/-! ### 3. Action of $[L_a, L_v]$ for $v \in A_{1/2}(a)$ -/

section Der1

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

private lemma axis_mul_eq_miyamoto {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) (z : A) :
    a * z = (4⁻¹ : K) • (z - miyamoto ha.isPrimitiveAxis z) + B a z • a := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have hsub : z - miyamoto ha.isPrimitiveAxis z =
      (2 : K) • jordanEtaPart ha.isPrimitiveAxis z := by
    nth_rw 1 [eq_frobenius_add_jordanParts hB ha z]
    rw [miyamoto_eq_frobenius_add_sub hB ha z]
    module
  rw [axis_mul_eq hB ha z, hsub, smul_smul, show (4⁻¹ : K) * 2 = 2⁻¹ by field_simp; ring,
    add_comm]

private lemma miyamoto_eq_add_sub_axis_mul {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) (x : A) :
    miyamoto ha.isPrimitiveAxis x = x + (4 * B a x) • a - (4 : K) • (a * x) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  nth_rw 2 [eq_frobenius_add_jordanParts hB ha x]
  rw [miyamoto_eq_frobenius_add_sub hB ha x, axis_mul_eq hB ha x]
  simp only [smul_add, smul_smul, show (4 : K) * 2⁻¹ = 2 by field_simp; ring]
  module

/-- Formula $[L_a, L_v](x) = -2 v(a x) + 2^{-1}(v x + B(v, x) a + B(a, x) v)$ for
$v \in A_{1/2}(a)$ and $x \in A$. -/
theorem der1_part1 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) {v : A} (hv : v ∈ eigenspace K a 2⁻¹) (x : A) :
    mulLeftCommutator K a v x =
      -(2 : K) • (v * (a * x)) + (2⁻¹ : K) • (v * x + B v x • a + B a x • v) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have hmiya_vx : miyamoto ha.isPrimitiveAxis (v * x) = -(v * miyamoto ha.isPrimitiveAxis x) := by
    rw [miyamoto_mul, miyamoto_of_mem_half ha hv, neg_mul]
  have hBavx : B a (v * x) = 2⁻¹ * B v x := frobenius_axis_half_mul_half hB hv
  have havx : a * (v * x) = -(v * (a * x)) + (2⁻¹ : K) • (v * x + B v x • a + B a x • v) := by
    rw [axis_mul_eq_miyamoto hB ha (v * x), hmiya_vx, hBavx, sub_neg_eq_add,
      miyamoto_eq_add_sub_axis_mul hB ha x]
    simp only [mul_sub, mul_add, mul_smul_comm, mul_axis_of_mem_half hv, smul_add, smul_sub,
      smul_smul]
    have h42 : (4⁻¹ : K) * (4 * B a x * 2⁻¹) = 2⁻¹ * B a x := by field_simp
    have h44 : (4⁻¹ : K) * 4 = 1 := inv_mul_cancel₀ h4
    rw [h42, h44, one_smul]
    calc (4⁻¹ : K) • (v * x) + ((4⁻¹ : K) • (v * x) + (2⁻¹ * B a x) • v - v * (a * x)) +
          (2⁻¹ * B v x) • a
        = -(v * (a * x)) + ((4⁻¹ + 4⁻¹ : K) • (v * x) + (2⁻¹ * B v x) • a +
            (2⁻¹ * B a x) • v) := by module
      _ = -(v * (a * x)) + ((2⁻¹ : K) • (v * x) + (2⁻¹ * B v x) • a + (2⁻¹ * B a x) • v) := by
            rw [four_inv_add_four_inv]
  rw [mulLeftCommutator_apply, havx]
  module

/-- Peirce-decomposed formula
$[L_a, L_v](x) = 2^{-1} B(v, x) a - 2^{-1} v x_{1/2} - 4^{-1} B(a, x) v + 2^{-1} v x_0$
for $v \in A_{1/2}(a)$ and $x \in A$. -/
theorem der1_part2 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) {v : A} (hv : v ∈ eigenspace K a 2⁻¹) (x : A) :
    mulLeftCommutator K a v x =
      (2⁻¹ * B v x) • a - (2⁻¹ : K) • (v * jordanEtaPart ha.isPrimitiveAxis x) -
        (4⁻¹ * B a x) • v + (2⁻¹ : K) • (v * jordanZeroPart ha.isPrimitiveAxis x) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  rw [der1_part1 hB ha hv x]
  nth_rw 2 [eq_frobenius_add_jordanParts hB ha x]
  rw [axis_mul_eq hB ha x]
  simp only [mul_add, mul_smul_comm, mul_axis_of_mem_half hv, smul_add, smul_smul]
  have h_coeff_v :
      -2 * (B a x * 2⁻¹) + (2⁻¹ * (B a x * 2⁻¹) + 2⁻¹ * B a x) = -(4⁻¹ * B a x) := by
    field_simp; ring
  have h_coeff_x2 : (-2 : K) * 2⁻¹ + 2⁻¹ = -(2⁻¹ : K) := by field_simp; ring
  calc (-2 * (B a x * 2⁻¹)) • v + (-2 * 2⁻¹ : K) • (v * jordanEtaPart ha.isPrimitiveAxis x) +
        ((2⁻¹ * (B a x * 2⁻¹)) • v + (2⁻¹ : K) • (v * jordanZeroPart ha.isPrimitiveAxis x) +
          (2⁻¹ : K) • (v * jordanEtaPart ha.isPrimitiveAxis x) + (2⁻¹ * B v x) • a +
          (2⁻¹ * B a x) • v)
      = (2⁻¹ * B v x) • a + ((-2 : K) * 2⁻¹ + 2⁻¹) • (v * jordanEtaPart ha.isPrimitiveAxis x) +
          (-2 * (B a x * 2⁻¹) + (2⁻¹ * (B a x * 2⁻¹) + 2⁻¹ * B a x)) • v +
          (2⁻¹ : K) • (v * jordanZeroPart ha.isPrimitiveAxis x) := by module
    _ = (2⁻¹ * B v x) • a - (2⁻¹ : K) • (v * jordanEtaPart ha.isPrimitiveAxis x) -
          (4⁻¹ * B a x) • v + (2⁻¹ : K) • (v * jordanZeroPart ha.isPrimitiveAxis x) := by
          rw [h_coeff_x2, h_coeff_v]; module

/-- The $0$-component of $[L_a, L_v](x)$ equals $-2^{-1} (v x_{1/2})_0$ for $v \in A_{1/2}(a)$. -/
theorem der1_part3 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) {v : A} (hv : v ∈ eigenspace K a 2⁻¹) (x : A) :
    jordanZeroPart ha.isPrimitiveAxis (mulLeftCommutator K a v x) =
      -(2⁻¹ : K) • jordanZeroPart ha.isPrimitiveAxis (v * jordanEtaPart ha.isPrimitiveAxis x) := by
  rw [der1_part2 hB ha hv x]
  simp only [jordanZeroPart_add, jordanZeroPart_sub, jordanZeroPart_smul, jordanZeroPart_self,
    jordanZeroPart_eq_zero_of_mem_half ha hv,
    jordanZeroPart_eq_zero_of_mem_half ha
      (half_mul_zero_mem ha hv (jordanZeroPart_mem ha.isPrimitiveAxis x)),
    smul_zero, zero_sub, sub_zero, add_zero, neg_smul]

/-- The $1/2$-component of $[L_a, L_v](x)$ equals $2^{-1} v x_0 - 4^{-1} B(a, x) v$ for
$v \in A_{1/2}(a)$. -/
theorem der1_part4 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) {v : A} (hv : v ∈ eigenspace K a 2⁻¹) (x : A) :
    jordanEtaPart ha.isPrimitiveAxis (mulLeftCommutator K a v x) =
      (2⁻¹ : K) • (v * jordanZeroPart ha.isPrimitiveAxis x) - (4⁻¹ * B a x) • v := by
  rw [der1_part2 hB ha hv x]
  simp only [jordanEtaPart_add, jordanEtaPart_sub, jordanEtaPart_smul, jordanEtaPart_self,
    jordanEtaPart_half_mul_half ha hv (jordanEtaPart_mem ha.isPrimitiveAxis x),
    jordanEtaPart_eq_self_of_mem_half ha hv,
    jordanEtaPart_eq_self_of_mem_half ha
      (half_mul_zero_mem ha hv (jordanZeroPart_mem ha.isPrimitiveAxis x)),
    smul_zero, sub_zero, zero_sub]
  abel

/-- On $A_0(a)$, $[L_a, L_v](x_0) = 2^{-1} (v x_0)$ for $v \in A_{1/2}(a)$. -/
theorem der1_part5 {B : LinearMap.BilinForm K A} {a : A} (ha : IsJordanHalfAxis B a)
    {v : A} (hv : v ∈ eigenspace K a 2⁻¹) {x₀ : A} (hx₀ : x₀ ∈ eigenspace K a 0) :
    mulLeftCommutator K a v x₀ = (2⁻¹ : K) • (v * x₀) := by
  rw [mulLeftCommutator_apply, axis_mul_of_mem_half (half_mul_zero_mem ha hv hx₀),
    axis_mul_of_mem_zero hx₀, mul_zero, sub_zero]

/-- On $A_{1/2}(a)$, $[L_a, L_v](x_{1/2}) = 2^{-1} B(v, x_{1/2}) a - 2^{-1} (v x_{1/2})$ for
$v \in A_{1/2}(a)$. -/
theorem der1_part6 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) {v : A} (hv : v ∈ eigenspace K a 2⁻¹)
    {x₂ : A} (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    mulLeftCommutator K a v x₂ = (2⁻¹ * B v x₂) • a - (2⁻¹ : K) • (v * x₂) := by
  rw [mulLeftCommutator_apply, axis_mul_half_mul_half hB ha hv hx₂,
    frobenius_axis_half_mul_half hB hv, axis_mul_of_mem_half hx₂, mul_smul_comm]

end Der1

/-! ### 4. Leibniz conditions on $x y_0$ and $x y_{1/2}$ -/

section Der2To5

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

/-- The $1/2$-component of $[L_a, L_v](x y_0)$ equals $2^{-1} v(y_0 x_0)$ for
$v \in A_{1/2}(a)$ and $y_0 \in A_0(a)$. -/
theorem der2_part1 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) {v : A} (hv : v ∈ eigenspace K a 2⁻¹)
    (x : A) {y₀ : A} (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanEtaPart ha.isPrimitiveAxis (mulLeftCommutator K a v (x * y₀)) =
      (2⁻¹ : K) • (v * (y₀ * jordanZeroPart ha.isPrimitiveAxis x)) := by
  have hBxy₀ : B a (x * y₀) = 0 := by rw [mul_comm, frobenius_axis_zero_mul hB hy₀]
  rw [der1_part4 hB ha hv (x * y₀), jordanZeroPart_mul_of_mem_zero ha x hy₀, hBxy₀,
    mul_zero, zero_smul, sub_zero, mul_comm (jordanZeroPart ha.isPrimitiveAxis x) y₀]

/-- The $1/2$-component of $([L_a, L_v](x)) y_0$ equals
$2^{-1} (v x_0) y_0 - 4^{-1} B(a, x) (v y_0)$ for $v \in A_{1/2}(a)$ and $y_0 \in A_0(a)$. -/
theorem der2_part2 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) {v : A} (hv : v ∈ eigenspace K a 2⁻¹)
    (x : A) {y₀ : A} (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanEtaPart ha.isPrimitiveAxis (mulLeftCommutator K a v x * y₀) =
      (2⁻¹ : K) • ((v * jordanZeroPart ha.isPrimitiveAxis x) * y₀) -
        (4⁻¹ * B a x) • (v * y₀) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  rw [jordanEtaPart_mul_of_mem_zero ha _ hy₀, der1_part4 hB ha hv x,
    sub_mul, smul_mul_assoc, smul_mul_assoc]

/-- The $1/2$-component of $([L_a, L_v](y_0)) x$ equals
$2^{-1} (v y_0) x_0 + 4^{-1} B(a, x) (v y_0)$ for $v \in A_{1/2}(a)$ and $y_0 \in A_0(a)$. -/
theorem der2_part3 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) {v : A} (hv : v ∈ eigenspace K a 2⁻¹)
    (x : A) {y₀ : A} (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanEtaPart ha.isPrimitiveAxis (mulLeftCommutator K a v y₀ * x) =
      (2⁻¹ : K) • ((v * y₀) * jordanZeroPart ha.isPrimitiveAxis x) +
        (4⁻¹ * B a x) • (v * y₀) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  rw [der1_part5 ha hv hy₀, smul_mul_assoc, jordanEtaPart_smul, mul_comm (v * y₀) x,
    jordanEtaPart_mul_of_mem_half hB ha x (half_mul_zero_mem ha hv hy₀),
    smul_add, smul_smul, ← mul_assoc, two_inv_mul_two_inv, mul_comm (jordanZeroPart _ x), add_comm]

/-- Equivalence between the $1/2$-component of the Leibniz identity for $[L_a, L_v]$ on $(x, y_0)$
and the identity $v(x_0 y_0) = (v x_0) y_0 + (v y_0) x_0$. -/
theorem der2_part4 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) {v : A} (hv : v ∈ eigenspace K a 2⁻¹)
    (x : A) {y₀ : A} (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanEtaPart ha.isPrimitiveAxis (mulLeftCommutator K a v (x * y₀)) =
        jordanEtaPart ha.isPrimitiveAxis (mulLeftCommutator K a v x * y₀) +
          jordanEtaPart ha.isPrimitiveAxis (mulLeftCommutator K a v y₀ * x) ↔
      v * (jordanZeroPart ha.isPrimitiveAxis x * y₀) =
        (v * jordanZeroPart ha.isPrimitiveAxis x) * y₀ +
          (v * y₀) * jordanZeroPart ha.isPrimitiveAxis x := by
  rw [der2_part1 hB ha hv x hy₀, der2_part2 hB ha hv x hy₀, der2_part3 hB ha hv x hy₀,
    mul_comm y₀ (jordanZeroPart ha.isPrimitiveAxis x)]
  have hrhs :
      (2⁻¹ : K) • ((v * jordanZeroPart ha.isPrimitiveAxis x) * y₀) - (4⁻¹ * B a x) • (v * y₀) +
        ((2⁻¹ : K) • ((v * y₀) * jordanZeroPart ha.isPrimitiveAxis x) +
          (4⁻¹ * B a x) • (v * y₀)) =
      (2⁻¹ : K) • ((v * jordanZeroPart ha.isPrimitiveAxis x) * y₀ +
        (v * y₀) * jordanZeroPart ha.isPrimitiveAxis x) := by module
  rw [hrhs, smul_right_inj two_inv_ne_zero]

/-- The $0$-component of $[L_a, L_v](x y_0)$ equals $-2^{-1} (v(x_{1/2} y_0))_0$ for
$v \in A_{1/2}(a)$ and $y_0 \in A_0(a)$. -/
theorem der3_part1 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) {v : A} (hv : v ∈ eigenspace K a 2⁻¹)
    (x : A) {y₀ : A} (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanZeroPart ha.isPrimitiveAxis (mulLeftCommutator K a v (x * y₀)) =
      -(2⁻¹ : K) • jordanZeroPart ha.isPrimitiveAxis
        (v * (jordanEtaPart ha.isPrimitiveAxis x * y₀)) := by
  rw [der1_part3 hB ha hv (x * y₀), jordanEtaPart_mul_of_mem_zero ha x hy₀]

/-- The $0$-component of $([L_a, L_v](y_0)) x$ equals $2^{-1} ((v y_0) x_{1/2})_0$ for
$v \in A_{1/2}(a)$ and $y_0 \in A_0(a)$. -/
theorem der3_part2 {B : LinearMap.BilinForm K A}
    {a : A} (ha : IsJordanHalfAxis B a) {v : A} (hv : v ∈ eigenspace K a 2⁻¹)
    (x : A) {y₀ : A} (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanZeroPart ha.isPrimitiveAxis (mulLeftCommutator K a v y₀ * x) =
      (2⁻¹ : K) • jordanZeroPart ha.isPrimitiveAxis
        ((v * y₀) * jordanEtaPart ha.isPrimitiveAxis x) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  rw [der1_part5 ha hv hy₀, smul_mul_assoc, jordanZeroPart_smul, mul_comm (v * y₀) x,
    jordanZeroPart_mul_of_mem_half ha x (half_mul_zero_mem ha hv hy₀),
    mul_comm (jordanEtaPart ha.isPrimitiveAxis x)]

/-- The $0$-component of $([L_a, L_v](x)) y_0$ equals $-2^{-1} (v x_{1/2}) y_0$ for
$v \in A_{1/2}(a)$ and $y_0 \in A_0(a)$. -/
theorem der3_part3 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) {v : A} (hv : v ∈ eigenspace K a 2⁻¹)
    (x : A) {y₀ : A} (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanZeroPart ha.isPrimitiveAxis (mulLeftCommutator K a v x * y₀) =
      -(2⁻¹ : K) • ((v * jordanEtaPart ha.isPrimitiveAxis x) * y₀) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  rw [jordanZeroPart_mul_of_mem_zero ha _ hy₀, der1_part3 hB ha hv x, smul_mul_assoc,
    ← half_mul_half_mul_zero ha hv (jordanEtaPart_mem ha.isPrimitiveAxis x) hy₀]

/-- Equivalence between the $0$-component of the Leibniz identity for $[L_a, L_v]$ on $(x, y_0)$
and the identity $(v(x_{1/2} y_0))_0 = (v x_{1/2}) y_0 - ((v y_0) x_{1/2})_0$. -/
theorem der3_part4 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) {v : A} (hv : v ∈ eigenspace K a 2⁻¹)
    (x : A) {y₀ : A} (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanZeroPart ha.isPrimitiveAxis (mulLeftCommutator K a v (x * y₀)) =
        jordanZeroPart ha.isPrimitiveAxis (mulLeftCommutator K a v x) * y₀ +
          jordanZeroPart ha.isPrimitiveAxis (mulLeftCommutator K a v y₀ * x) ↔
      jordanZeroPart ha.isPrimitiveAxis (v * (jordanEtaPart ha.isPrimitiveAxis x * y₀)) =
        (v * jordanEtaPart ha.isPrimitiveAxis x) * y₀ -
          jordanZeroPart ha.isPrimitiveAxis ((v * y₀) * jordanEtaPart ha.isPrimitiveAxis x) := by
  rw [← jordanZeroPart_mul_of_mem_zero ha (mulLeftCommutator K a v x) hy₀,
    der3_part1 hB ha hv x hy₀, der3_part2 ha hv x hy₀, der3_part3 hB ha hv x hy₀]
  have hrhs :
      -(2⁻¹ : K) • ((v * jordanEtaPart ha.isPrimitiveAxis x) * y₀) +
        (2⁻¹ : K) • jordanZeroPart ha.isPrimitiveAxis
          ((v * y₀) * jordanEtaPart ha.isPrimitiveAxis x) =
      -(2⁻¹ : K) • ((v * jordanEtaPart ha.isPrimitiveAxis x) * y₀ -
        jordanZeroPart ha.isPrimitiveAxis ((v * y₀) * jordanEtaPart ha.isPrimitiveAxis x)) := by
    module
  rw [hrhs, smul_right_inj neg_two_inv_ne_zero]

/-- The $1/2$-component of $[L_a, L_v](x y_{1/2})$ equals
$2^{-1} v(x_{1/2} y_{1/2}) - 2^{-1} B(a, x_{1/2} y_{1/2}) v$ for
$v, y_{1/2} \in A_{1/2}(a)$. -/
theorem der4_part1 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) {v : A} (hv : v ∈ eigenspace K a 2⁻¹)
    (x : A) {y₂ : A} (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    jordanEtaPart ha.isPrimitiveAxis (mulLeftCommutator K a v (x * y₂)) =
      (2⁻¹ : K) • (v * (jordanEtaPart ha.isPrimitiveAxis x * y₂)) -
        (2⁻¹ * B a (jordanEtaPart ha.isPrimitiveAxis x * y₂)) • v := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  rw [der1_part4 hB ha hv (x * y₂), jordanZeroPart_mul_of_mem_half ha x hy₂,
    frobenius_axis_mul_of_mem_half hB ha x hy₂,
    jordanZeroPart_half_mul_half_eq_sub hB ha (jordanEtaPart_mem ha.isPrimitiveAxis x) hy₂,
    mul_sub, mul_smul_comm, mul_axis_of_mem_half hv, smul_sub, smul_smul, smul_smul]
  have hcoeff :
      2⁻¹ * B a (jordanEtaPart ha.isPrimitiveAxis x * y₂) * 2⁻¹ +
        4⁻¹ * B a (jordanEtaPart ha.isPrimitiveAxis x * y₂) =
      2⁻¹ * B a (jordanEtaPart ha.isPrimitiveAxis x * y₂) := by
    field_simp; ring
  calc (2⁻¹ : K) • (v * (jordanEtaPart ha.isPrimitiveAxis x * y₂)) -
        (2⁻¹ * B a (jordanEtaPart ha.isPrimitiveAxis x * y₂) * 2⁻¹) • v -
        (4⁻¹ * B a (jordanEtaPart ha.isPrimitiveAxis x * y₂)) • v
      = (2⁻¹ : K) • (v * (jordanEtaPart ha.isPrimitiveAxis x * y₂)) -
          (2⁻¹ * B a (jordanEtaPart ha.isPrimitiveAxis x * y₂) * 2⁻¹ +
            4⁻¹ * B a (jordanEtaPart ha.isPrimitiveAxis x * y₂)) • v := by module
    _ = (2⁻¹ : K) • (v * (jordanEtaPart ha.isPrimitiveAxis x * y₂)) -
          (2⁻¹ * B a (jordanEtaPart ha.isPrimitiveAxis x * y₂)) • v := by rw [hcoeff]

/-- The $1/2$-component of $([L_a, L_v](x)) y_{1/2}$ equals
$4^{-1} B(v, x) y_{1/2} - 2^{-1} (v x_{1/2}) y_{1/2}$ for $v, y_{1/2} \in A_{1/2}(a)$. -/
theorem der4_part2 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) {v : A} (hv : v ∈ eigenspace K a 2⁻¹)
    (x : A) {y₂ : A} (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    jordanEtaPart ha.isPrimitiveAxis (mulLeftCommutator K a v x * y₂) =
      (4⁻¹ * B v x) • y₂ - (2⁻¹ : K) • ((v * jordanEtaPart ha.isPrimitiveAxis x) * y₂) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  rw [der1_part2 hB ha hv x]
  simp only [add_mul, sub_mul, smul_mul_assoc, axis_mul_of_mem_half hy₂, smul_smul,
    jordanEtaPart_add, jordanEtaPart_sub, jordanEtaPart_smul,
    jordanEtaPart_eq_self_of_mem_half ha hy₂,
    jordanEtaPart_eq_self_of_mem_half ha
      (half_mul_half_mul_half_mem ha hv (jordanEtaPart_mem ha.isPrimitiveAxis x) hy₂),
    jordanEtaPart_half_mul_half ha hv hy₂,
    jordanEtaPart_half_mul_half ha
      (half_mul_zero_mem ha hv (jordanZeroPart_mem ha.isPrimitiveAxis x)) hy₂,
    smul_zero, sub_zero, add_zero]
  rw [mul_comm (2⁻¹ * B v x) (2⁻¹ : K), ← mul_assoc, two_inv_mul_two_inv]

/-- The $1/2$-component of $([L_a, L_v](y_{1/2})) x$ equals
$4^{-1} B(v, y_{1/2}) x_{1/2} - 2^{-1} (v y_{1/2}) x_{1/2}$ for $v, y_{1/2} \in A_{1/2}(a)$.
Note that $B(v, y) = B(v, y_{1/2})$ for any $y \in A$ with $1/2$-part $y_{1/2}$. -/
theorem der4_part3 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) {v : A} (hv : v ∈ eigenspace K a 2⁻¹)
    (x : A) {y₂ : A} (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    jordanEtaPart ha.isPrimitiveAxis (mulLeftCommutator K a v y₂ * x) =
      (4⁻¹ * B v y₂) • jordanEtaPart ha.isPrimitiveAxis x -
        (2⁻¹ : K) • ((v * y₂) * jordanEtaPart ha.isPrimitiveAxis x) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have hvy_x : jordanEtaPart ha.isPrimitiveAxis ((v * y₂) * x) =
      (v * y₂) * jordanEtaPart ha.isPrimitiveAxis x := by
    nth_rw 1 [eq_frobenius_add_jordanParts hB ha x]
    rw [mul_add, mul_add, mul_smul_comm, mul_comm (v * y₂) a, axis_mul_half_mul_half hB ha hv hy₂,
      half_mul_half_mul_zero ha hv hy₂ (jordanZeroPart_mem ha.isPrimitiveAxis x),
      jordanEtaPart_add, jordanEtaPart_add, jordanEtaPart_smul, jordanEtaPart_smul,
      jordanEtaPart_self, smul_zero, smul_zero, zero_add,
      jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis
        (zero_mul_zero_mem ha (jordanZeroPart_mem ha.isPrimitiveAxis (v * y₂))
          (jordanZeroPart_mem ha.isPrimitiveAxis x)),
      zero_add,
      jordanEtaPart_eq_self_of_mem_half ha
        (half_mul_half_mul_half_mem ha hv hy₂ (jordanEtaPart_mem ha.isPrimitiveAxis x))]
  rw [der1_part6 hB ha hv hy₂, sub_mul, smul_mul_assoc, smul_mul_assoc, jordanEtaPart_sub,
    jordanEtaPart_smul, jordanEtaPart_smul, jordanEtaPart_axis_mul, hvy_x, smul_smul,
    mul_comm (2⁻¹ * B v y₂) (2⁻¹ : K), ← mul_assoc, two_inv_mul_two_inv]

/-- Equivalence between the $1/2$-component of the Leibniz identity for $[L_a, L_v]$ on
$(x, y_{1/2})$ and the symmetric cubic identity
$v(x_{1/2} y_{1/2}) + (v x_{1/2}) y_{1/2} + (v y_{1/2}) x_{1/2} =
2^{-1} B(v, x) y_{1/2} + 2^{-1} B(v, y_{1/2}) x_{1/2} + B(a, x_{1/2} y_{1/2}) v$. -/
theorem der4_part4 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) {v : A} (hv : v ∈ eigenspace K a 2⁻¹)
    (x : A) {y₂ : A} (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    jordanEtaPart ha.isPrimitiveAxis (mulLeftCommutator K a v (x * y₂)) =
        jordanEtaPart ha.isPrimitiveAxis (mulLeftCommutator K a v x * y₂) +
          jordanEtaPart ha.isPrimitiveAxis (mulLeftCommutator K a v y₂ * x) ↔
      v * (jordanEtaPart ha.isPrimitiveAxis x * y₂) +
          (v * jordanEtaPart ha.isPrimitiveAxis x) * y₂ +
          (v * y₂) * jordanEtaPart ha.isPrimitiveAxis x =
        (2⁻¹ * B v x) • y₂ + (2⁻¹ * B v y₂) • jordanEtaPart ha.isPrimitiveAxis x +
          B a (jordanEtaPart ha.isPrimitiveAxis x * y₂) • v := by
  rw [der4_part1 hB ha hv x hy₂, der4_part2 hB ha hv x hy₂, der4_part3 hB ha hv x hy₂]
  set x₂ := jordanEtaPart ha.isPrimitiveAxis x
  rw [← sub_eq_zero, ← sub_eq_zero (b := (2⁻¹ * B v x) • y₂ + (2⁻¹ * B v y₂) • x₂ +
    B a (x₂ * y₂) • v)]
  have heq :
      (2⁻¹ : K) • (v * (x₂ * y₂)) - (2⁻¹ * B a (x₂ * y₂)) • v -
        ((4⁻¹ * B v x) • y₂ - (2⁻¹ : K) • ((v * x₂) * y₂) +
          ((4⁻¹ * B v y₂) • x₂ - (2⁻¹ : K) • ((v * y₂) * x₂))) =
      (2⁻¹ : K) • (v * (x₂ * y₂) + (v * x₂) * y₂ + (v * y₂) * x₂ -
        ((2⁻¹ * B v x) • y₂ + (2⁻¹ * B v y₂) • x₂ + B a (x₂ * y₂) • v)) := by
    simp only [smul_sub, smul_add, smul_smul, ← mul_assoc, two_inv_mul_two_inv]
    module
  rw [heq, smul_eq_zero, or_iff_right two_inv_ne_zero]

/-- The $0$-component of $[L_a, L_v](x y_{1/2})$ equals
$-4^{-1} B(a, x) (v y_{1/2})_0 - 2^{-1} (v(x_0 y_{1/2}))_0$ for $v, y_{1/2} \in A_{1/2}(a)$. -/
theorem der5_part1 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) {v : A} (hv : v ∈ eigenspace K a 2⁻¹)
    (x : A) {y₂ : A} (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    jordanZeroPart ha.isPrimitiveAxis (mulLeftCommutator K a v (x * y₂)) =
      -(4⁻¹ * B a x) • jordanZeroPart ha.isPrimitiveAxis (v * y₂) -
        (2⁻¹ : K) • jordanZeroPart ha.isPrimitiveAxis
          (v * (jordanZeroPart ha.isPrimitiveAxis x * y₂)) := by
  rw [der1_part3 hB ha hv (x * y₂), jordanEtaPart_mul_of_mem_half hB ha x hy₂,
    mul_add, mul_smul_comm, jordanZeroPart_add, jordanZeroPart_smul, smul_add, smul_smul,
    neg_mul, ← mul_assoc, two_inv_mul_two_inv, neg_smul, neg_smul, sub_eq_add_neg]

/-- The $0$-component of $([L_a, L_v](x)) y_{1/2}$ equals
$2^{-1} ((v x_0) y_{1/2})_0 - 4^{-1} B(a, x) (v y_{1/2})_0$ for $v, y_{1/2} \in A_{1/2}(a)$. -/
theorem der5_part2 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) {v : A} (hv : v ∈ eigenspace K a 2⁻¹)
    (x : A) {y₂ : A} (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    jordanZeroPart ha.isPrimitiveAxis (mulLeftCommutator K a v x * y₂) =
      (2⁻¹ : K) • jordanZeroPart ha.isPrimitiveAxis
          ((v * jordanZeroPart ha.isPrimitiveAxis x) * y₂) -
        (4⁻¹ * B a x) • jordanZeroPart ha.isPrimitiveAxis (v * y₂) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  rw [jordanZeroPart_mul_of_mem_half ha _ hy₂, der1_part4 hB ha hv x,
    sub_mul, smul_mul_assoc, smul_mul_assoc, jordanZeroPart_sub, jordanZeroPart_smul,
    jordanZeroPart_smul]

/-- The $0$-component of $([L_a, L_v](y_{1/2})) x$ equals $-2^{-1} (v y_{1/2}) x_0$ for
$v, y_{1/2} \in A_{1/2}(a)$. -/
theorem der5_part3 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) {v : A} (hv : v ∈ eigenspace K a 2⁻¹)
    (x : A) {y₂ : A} (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    jordanZeroPart ha.isPrimitiveAxis (mulLeftCommutator K a v y₂ * x) =
      -(2⁻¹ : K) • ((v * y₂) * jordanZeroPart ha.isPrimitiveAxis x) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have hvy_x : jordanZeroPart ha.isPrimitiveAxis ((v * y₂) * x) =
      (v * y₂) * jordanZeroPart ha.isPrimitiveAxis x := by
    nth_rw 1 [half_mul_half_eq hB ha hv hy₂]
    rw [add_mul, smul_mul_assoc, jordanZeroPart_add,
      jordanZeroPart_smul, jordanZeroPart_axis_mul, smul_zero, zero_add, mul_comm _ x,
      jordanZeroPart_mul_of_mem_zero ha x (jordanZeroPart_mem ha.isPrimitiveAxis (v * y₂)),
      mul_comm (jordanZeroPart ha.isPrimitiveAxis x),
      ← half_mul_half_mul_zero ha hv hy₂ (jordanZeroPart_mem ha.isPrimitiveAxis x)]
  rw [der1_part6 hB ha hv hy₂, sub_mul, smul_mul_assoc, smul_mul_assoc, jordanZeroPart_sub,
    jordanZeroPart_smul, jordanZeroPart_smul, jordanZeroPart_axis_mul, smul_zero, zero_sub,
    hvy_x, neg_smul]

/-- Equivalence between the $0$-component of the Leibniz identity for $[L_a, L_v]$ on
$(x, y_{1/2})$ and the identity $(v(y_{1/2} x_0))_0 = (v y_{1/2}) x_0 - ((v x_0) y_{1/2})_0$. -/
theorem der5_part4 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) {v : A} (hv : v ∈ eigenspace K a 2⁻¹)
    (x : A) {y₂ : A} (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    jordanZeroPart ha.isPrimitiveAxis (mulLeftCommutator K a v (x * y₂)) =
        jordanZeroPart ha.isPrimitiveAxis (mulLeftCommutator K a v x * y₂) +
          jordanZeroPart ha.isPrimitiveAxis (mulLeftCommutator K a v y₂ * x) ↔
      jordanZeroPart ha.isPrimitiveAxis (v * (y₂ * jordanZeroPart ha.isPrimitiveAxis x)) =
        (v * y₂) * jordanZeroPart ha.isPrimitiveAxis x -
          jordanZeroPart ha.isPrimitiveAxis ((v * jordanZeroPart ha.isPrimitiveAxis x) * y₂) := by
  rw [der5_part1 hB ha hv x hy₂, der5_part2 hB ha hv x hy₂, der5_part3 hB ha hv x hy₂,
    mul_comm (jordanZeroPart ha.isPrimitiveAxis x) y₂]
  set x₀ := jordanZeroPart ha.isPrimitiveAxis x
  rw [← sub_eq_zero, ← sub_eq_zero (b := (v * y₂) * x₀ -
    jordanZeroPart ha.isPrimitiveAxis ((v * x₀) * y₂))]
  have heq :
      -(4⁻¹ * B a x) • jordanZeroPart ha.isPrimitiveAxis (v * y₂) -
          (2⁻¹ : K) • jordanZeroPart ha.isPrimitiveAxis (v * (y₂ * x₀)) -
        ((2⁻¹ : K) • jordanZeroPart ha.isPrimitiveAxis ((v * x₀) * y₂) -
          (4⁻¹ * B a x) • jordanZeroPart ha.isPrimitiveAxis (v * y₂) +
          -(2⁻¹ : K) • ((v * y₂) * x₀)) =
      -(2⁻¹ : K) • (jordanZeroPart ha.isPrimitiveAxis (v * (y₂ * x₀)) -
        ((v * y₂) * x₀ - jordanZeroPart ha.isPrimitiveAxis ((v * x₀) * y₂))) := by
    module
  rw [heq, smul_eq_zero, or_iff_right neg_two_inv_ne_zero]

end Der2To5

/-! ### 5. Criterion for $[L_a, L_b]$ to be a derivation -/

section DerivationCriterion

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

/-- Evaluation $[L_a, L_v](a) = -4^{-1} v$ for $v \in A_{1/2}(a)$. -/
theorem mulLeftCommutator_half_axis {B : LinearMap.BilinForm K A} {a : A}
    (ha : IsJordanHalfAxis B a) {v : A} (hv : v ∈ eigenspace K a 2⁻¹) :
    mulLeftCommutator K a v a = -(4⁻¹ : K) • v := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  rw [mulLeftCommutator_apply, mul_axis_of_mem_half hv, mul_smul_comm, axis_mul_of_mem_half hv,
    ha.mul_self, mul_axis_of_mem_half hv, smul_smul, two_inv_mul_two_inv]
  calc (4⁻¹ : K) • v - (2⁻¹ : K) • v = (4⁻¹ - 2⁻¹ : K) • v := by module
    _ = -(4⁻¹ : K) • v := by rw [show (4⁻¹ - 2⁻¹ : K) = -(4⁻¹ : K) by field_simp; ring]

/-- The operator $[L_a, L_v]$ always obeys the Leibniz rule against the axis `a`:
$[L_a, L_v](x a) = [L_a, L_v](x) a + x [L_a, L_v](a)$ for all $v \in A_{1/2}(a)$ and $x \in A$. -/
theorem mulLeftCommutator_half_leibniz_axis {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) {v : A} (hv : v ∈ eigenspace K a 2⁻¹) (x : A) :
    mulLeftCommutator K a v (x * a) =
      mulLeftCommutator K a v x * a + x * mulLeftCommutator K a v a := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have ha_case :
      mulLeftCommutator K a v (a * a) =
        mulLeftCommutator K a v a * a + a * mulLeftCommutator K a v a := by
    rw [ha.mul_self, mulLeftCommutator_half_axis ha hv, smul_mul_assoc, mul_smul_comm,
      mul_axis_of_mem_half hv, axis_mul_of_mem_half hv, smul_smul, neg_mul,
      mul_comm (4⁻¹ : K) 2⁻¹, two_inv_mul_four_inv]
    calc -(4⁻¹ : K) • v = (-(8⁻¹ : K) + -(8⁻¹ : K)) • v := by
          congr 1; have h8 : (8 : K) ≠ 0 := eight_ne_zero; field_simp; ring
      _ = -(8⁻¹ : K) • v + -(8⁻¹ : K) • v := by module
  have h0_case : ∀ x₀ ∈ eigenspace K a 0,
      mulLeftCommutator K a v (x₀ * a) =
        mulLeftCommutator K a v x₀ * a + x₀ * mulLeftCommutator K a v a := by
    intro x₀ hx₀
    rw [mul_axis_of_mem_zero hx₀, map_zero, der1_part5 ha hv hx₀, mulLeftCommutator_half_axis ha hv,
      smul_mul_assoc, mul_axis_of_mem_half (half_mul_zero_mem ha hv hx₀), mul_smul_comm,
      mul_comm x₀ v, smul_smul, two_inv_mul_two_inv, neg_smul, add_neg_cancel]
  have h2_case : ∀ x₂ ∈ eigenspace K a 2⁻¹,
      mulLeftCommutator K a v (x₂ * a) =
        mulLeftCommutator K a v x₂ * a + x₂ * mulLeftCommutator K a v a := by
    intro x₂ hx₂
    rw [mul_axis_of_mem_half hx₂, map_smul, der1_part6 hB ha hv hx₂,
      mulLeftCommutator_half_axis ha hv, sub_mul, smul_mul_assoc, smul_mul_assoc, ha.mul_self,
      mul_comm (v * x₂) a, axis_mul_half_mul_half hB ha hv hx₂,
      frobenius_axis_half_mul_half hB hv, mul_smul_comm, mul_comm x₂ v, smul_smul, smul_sub,
      smul_smul, smul_smul, ← mul_assoc, two_inv_mul_two_inv]
    have hcoeff : 2⁻¹ * B v x₂ - 4⁻¹ * B v x₂ = 4⁻¹ * B v x₂ := by
      field_simp; ring
    calc (4⁻¹ * B v x₂) • a - (4⁻¹ : K) • (v * x₂)
        = (2⁻¹ * B v x₂ - 4⁻¹ * B v x₂) • a + -(4⁻¹ : K) • (v * x₂) := by
            rw [hcoeff]; module
      _ = (2⁻¹ * B v x₂) • a - (4⁻¹ * B v x₂) • a + -(4⁻¹ : K) • (v * x₂) := by
            module
  nth_rw 1 2 3 [eq_frobenius_add_jordanParts hB ha x]
  simp only [add_mul, smul_mul_assoc, map_add, map_smul,
    ha_case, h0_case _ (jordanZeroPart_mem ha.isPrimitiveAxis x),
    h2_case _ (jordanEtaPart_mem ha.isPrimitiveAxis x), smul_add]
  abel

/-- Pairing of the axis `a` with $[L_a, L_v](x)$: $B(a, [L_a, L_v](x)) = 4^{-1} B(v, x)$ for
$v \in A_{1/2}(a)$ and $x \in A$. -/
theorem frobenius_axis_mulLeftCommutator_half {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) {v : A} (hv : v ∈ eigenspace K a 2⁻¹) (x : A) :
    B a (mulLeftCommutator K a v x) = 4⁻¹ * B v x := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  rw [mulLeftCommutator_apply, map_sub, frobenius_mul_right hB a a (v * x), ha.mul_self,
    frobenius_axis_half_mul_half hB hv, frobenius_axis_half_mul_half hB hv,
    frobenius_mul_right hB v a x, mul_axis_of_mem_half hv, LinearMap.map_smul₂, smul_eq_mul]
  field_simp
  ring

/-- The Frobenius pairing with `a` of the Leibniz identity for $[L_a, L_v]$ always holds:
$B(a, [L_a, L_v](x y)) = B(a, [L_a, L_v](x) y) + B(a, x [L_a, L_v](y))$ for all
$v \in A_{1/2}(a)$ and $x, y \in A$. -/
theorem frobenius_axis_mulLeftCommutator_half_leibniz {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a : A} (ha : IsJordanHalfAxis B a)
    {v : A} (hv : v ∈ eigenspace K a 2⁻¹) (x y : A) :
    B a (mulLeftCommutator K a v (x * y)) =
      B a (mulLeftCommutator K a v x * y) + B a (x * mulLeftCommutator K a v y) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h8 : (8 : K) ≠ 0 := eight_ne_zero
  have hx₀ := jordanZeroPart_mem ha.isPrimitiveAxis x
  have hx₂ := jordanEtaPart_mem ha.isPrimitiveAxis x
  have hy₀ := jordanZeroPart_mem ha.isPrimitiveAxis y
  have hy₂ := jordanEtaPart_mem ha.isPrimitiveAxis y
  have hBxy : B v (x * y) =
      (2⁻¹ * B a x) * B v y + (2⁻¹ * B a y) * B v x +
        B v (jordanZeroPart ha.isPrimitiveAxis x * jordanEtaPart ha.isPrimitiveAxis y) +
        B v (jordanZeroPart ha.isPrimitiveAxis y * jordanEtaPart ha.isPrimitiveAxis x) := by
    have hxy : x * y =
        (B a x * B a y) • a + (2⁻¹ * B a x) • jordanEtaPart ha.isPrimitiveAxis y +
          jordanZeroPart ha.isPrimitiveAxis x * jordanZeroPart ha.isPrimitiveAxis y +
          jordanZeroPart ha.isPrimitiveAxis x * jordanEtaPart ha.isPrimitiveAxis y +
          (2⁻¹ * B a y) • jordanEtaPart ha.isPrimitiveAxis x +
          jordanEtaPart ha.isPrimitiveAxis x * jordanZeroPart ha.isPrimitiveAxis y +
          jordanEtaPart ha.isPrimitiveAxis x * jordanEtaPart ha.isPrimitiveAxis y := by
      nth_rw 1 [eq_frobenius_add_jordanParts hB ha x, eq_frobenius_add_jordanParts hB ha y]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ha.mul_self,
        axis_mul_jordanZeroPart, jordanZeroPart_mul_axis, axis_mul_jordanEtaPart,
        jordanEtaPart_mul_axis, smul_add, smul_smul, smul_zero, zero_add, add_zero]
      have hcomm1 : B a x * (2⁻¹ : K) = 2⁻¹ * B a x := mul_comm _ _
      have hcomm2 : B a y * (2⁻¹ : K) = 2⁻¹ * B a y := mul_comm _ _
      have hcomm3 : B a y * B a x = B a x * B a y := mul_comm _ _
      rw [hcomm1, hcomm2, hcomm3]
      abel
    have hBvx₂y₂ : B v (jordanEtaPart ha.isPrimitiveAxis x * jordanEtaPart ha.isPrimitiveAxis y) =
        0 := by
      rw [half_mul_half_eq hB ha hx₂ hy₂, map_add, map_smul, smul_eq_mul,
        frobenius_of_mem_half_axis hB ha hv,
        frobenius_half_zero_eq_zero hB hv (jordanZeroPart_mem ha.isPrimitiveAxis _),
        mul_zero, add_zero]
    rw [hxy]
    simp only [map_add, map_smul, smul_eq_mul, frobenius_of_mem_half_axis hB ha hv,
      frobenius_half_zero_eq_zero hB hv (zero_mul_zero_mem ha hx₀ hy₀), hBvx₂y₂,
      mul_zero, zero_add, add_zero,
      mul_comm (jordanEtaPart ha.isPrimitiveAxis x) (jordanZeroPart ha.isPrimitiveAxis y)]
    rw [← frobenius_eq_etaPart_left_of_mem_half hB ha hv y,
      ← frobenius_eq_etaPart_left_of_mem_half hB ha hv x]
    ring
  have hterm : ∀ u w : A,
      B a (mulLeftCommutator K a v u * w) =
        4⁻¹ * B a w * B v u - 8⁻¹ * B a u * B v w +
          4⁻¹ * B v (jordanZeroPart ha.isPrimitiveAxis u * jordanEtaPart ha.isPrimitiveAxis w) := by
    intro u w
    have hu₀ : jordanZeroPart ha.isPrimitiveAxis u ∈ eigenspace K a 0 :=
      jordanZeroPart_mem ha.isPrimitiveAxis u
    have hD : a * mulLeftCommutator K a v u =
        (4⁻¹ * B v u) • a + (4⁻¹ : K) • (v * jordanZeroPart ha.isPrimitiveAxis u) -
          (8⁻¹ * B a u) • v := by
      rw [axis_mul_eq hB ha, frobenius_axis_mulLeftCommutator_half hB ha hv u,
        der1_part4 hB ha hv u, smul_sub, smul_smul, smul_smul, ← mul_assoc,
        two_inv_mul_two_inv, two_inv_mul_four_inv, add_sub_assoc]
    rw [mul_comm (mulLeftCommutator K a v u) w, frobenius_mul_right hB a w, mul_comm a w,
      ← frobenius_mul_right hB w a, hD]
    simp only [map_sub, map_add, map_smul, smul_eq_mul, frobenius_symm hB w a,
      frobenius_symm hB w v]
    have hBwu : B w (v * jordanZeroPart ha.isPrimitiveAxis u) =
        B v (jordanZeroPart ha.isPrimitiveAxis u * jordanEtaPart ha.isPrimitiveAxis w) := by
      rw [frobenius_eq_etaPart_of_mem_half hB ha w (half_mul_zero_mem ha hv hu₀),
        frobenius_symm hB, frobenius_mul_right hB v]
    rw [hBwu]
    ring
  rw [frobenius_axis_mulLeftCommutator_half hB ha hv (x * y), hBxy, hterm x y,
    mul_comm x (mulLeftCommutator K a v y), hterm y x]
  field_simp
  ring

/-- General derivation criterion for $[L_a, L_v]$ with $v \in A_{1/2}(a)$: $[L_a, L_v]$ is a
derivation of `A` if and only if the three identities on $(A_0, A_0)$, $(A_{1/2}, A_0)$, and
$(A_{1/2}, A_{1/2})$ hold. -/
theorem mulLeftCommutator_half_mem_derivation_iff [IsScalarTower K A A]
    {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) {v : A} (hv : v ∈ eigenspace K a 2⁻¹) :
    mulLeftCommutator K a v ∈ TauCeti.derivationLieAlgebra K A ↔
      (∀ x₀ ∈ eigenspace K a 0, ∀ y₀ ∈ eigenspace K a 0,
        v * (x₀ * y₀) = (v * x₀) * y₀ + (v * y₀) * x₀) ∧
      (∀ x₂ ∈ eigenspace K a 2⁻¹, ∀ y₀ ∈ eigenspace K a 0,
        jordanZeroPart ha.isPrimitiveAxis (v * (x₂ * y₀)) =
          (v * x₂) * y₀ - jordanZeroPart ha.isPrimitiveAxis ((v * y₀) * x₂)) ∧
      (∀ x₂ ∈ eigenspace K a 2⁻¹, ∀ y₂ ∈ eigenspace K a 2⁻¹,
        v * (x₂ * y₂) + (v * x₂) * y₂ + (v * y₂) * x₂ =
          (2⁻¹ * B v y₂) • x₂ + (2⁻¹ * B v x₂) • y₂ + B a (x₂ * y₂) • v) := by
  rw [TauCeti.mem_derivationLieAlgebra]
  constructor
  · intro hD
    refine ⟨?_, ?_, ?_⟩
    · intro x₀ hx₀ y₀ hy₀
      have heq : jordanEtaPart ha.isPrimitiveAxis (mulLeftCommutator K a v (x₀ * y₀)) =
          jordanEtaPart ha.isPrimitiveAxis (mulLeftCommutator K a v x₀ * y₀) +
            jordanEtaPart ha.isPrimitiveAxis (mulLeftCommutator K a v y₀ * x₀) := by
        rw [hD x₀ y₀, jordanEtaPart_add, mul_comm x₀ (mulLeftCommutator K a v y₀)]
      have hres := (der2_part4 hB ha hv x₀ hy₀).mp heq
      rwa [jordanZeroPart_eq_self_of_mem_zero ha.isPrimitiveAxis hx₀] at hres
    · intro x₂ hx₂ y₀ hy₀
      have heq : jordanZeroPart ha.isPrimitiveAxis (mulLeftCommutator K a v (x₂ * y₀)) =
          jordanZeroPart ha.isPrimitiveAxis (mulLeftCommutator K a v x₂) * y₀ +
            jordanZeroPart ha.isPrimitiveAxis (mulLeftCommutator K a v y₀ * x₂) := by
        rw [hD x₂ y₀, jordanZeroPart_add, jordanZeroPart_mul_of_mem_zero ha _ hy₀,
          mul_comm x₂ (mulLeftCommutator K a v y₀)]
      have hres := (der3_part4 hB ha hv x₂ hy₀).mp heq
      rwa [jordanEtaPart_eq_self_of_mem_half ha hx₂] at hres
    · intro x₂ hx₂ y₂ hy₂
      have heq : jordanEtaPart ha.isPrimitiveAxis (mulLeftCommutator K a v (x₂ * y₂)) =
          jordanEtaPart ha.isPrimitiveAxis (mulLeftCommutator K a v x₂ * y₂) +
            jordanEtaPart ha.isPrimitiveAxis (mulLeftCommutator K a v y₂ * x₂) := by
        rw [hD x₂ y₂, jordanEtaPart_add, mul_comm x₂ (mulLeftCommutator K a v y₂)]
      have hres := (der4_part4 hB ha hv x₂ hy₂).mp heq
      rw [jordanEtaPart_eq_self_of_mem_half ha hx₂] at hres
      rw [hres, add_comm ((2⁻¹ * B v x₂) • y₂)]
  · rintro ⟨ha_cond, hb_cond, hc_cond⟩ x y
    have h_zero : ∀ y₀ ∈ eigenspace K a 0,
        mulLeftCommutator K a v (x * y₀) =
          mulLeftCommutator K a v x * y₀ + x * mulLeftCommutator K a v y₀ := by
      intro y₀ hy₀
      rw [eq_iff_parts_eq hB ha]
      refine ⟨?_, ?_, ?_⟩
      · rw [map_add]
        exact frobenius_axis_mulLeftCommutator_half_leibniz hB ha hv x y₀
      · rw [jordanZeroPart_add, jordanZeroPart_mul_of_mem_zero ha _ hy₀,
          mul_comm x (mulLeftCommutator K a v y₀)]
        exact (der3_part4 hB ha hv x hy₀).mpr
          (hb_cond _ (jordanEtaPart_mem ha.isPrimitiveAxis x) y₀ hy₀)
      · rw [jordanEtaPart_add, mul_comm x (mulLeftCommutator K a v y₀)]
        exact (der2_part4 hB ha hv x hy₀).mpr
          (ha_cond _ (jordanZeroPart_mem ha.isPrimitiveAxis x) y₀ hy₀)
    have h_half : ∀ y₂ ∈ eigenspace K a 2⁻¹,
        mulLeftCommutator K a v (x * y₂) =
          mulLeftCommutator K a v x * y₂ + x * mulLeftCommutator K a v y₂ := by
      intro y₂ hy₂
      rw [eq_iff_parts_eq hB ha]
      refine ⟨?_, ?_, ?_⟩
      · rw [map_add]
        exact frobenius_axis_mulLeftCommutator_half_leibniz hB ha hv x y₂
      · rw [jordanZeroPart_add, mul_comm x (mulLeftCommutator K a v y₂)]
        exact (der5_part4 hB ha hv x hy₂).mpr
          (hb_cond y₂ hy₂ _ (jordanZeroPart_mem ha.isPrimitiveAxis x))
      · rw [jordanEtaPart_add, mul_comm x (mulLeftCommutator K a v y₂)]
        refine (der4_part4 hB ha hv x hy₂).mpr ?_
        have h := hc_cond _ (jordanEtaPart_mem ha.isPrimitiveAxis x) y₂ hy₂
        rw [← frobenius_eq_etaPart_left_of_mem_half hB ha hv x,
          add_comm ((2⁻¹ * B v y₂) • jordanEtaPart ha.isPrimitiveAxis x)] at h
        exact h
    nth_rw 1 2 3 [eq_frobenius_add_jordanParts hB ha y]
    simp only [mul_add, mul_smul_comm, map_add, map_smul,
      mulLeftCommutator_half_leibniz_axis hB ha hv x,
      h_zero _ (jordanZeroPart_mem ha.isPrimitiveAxis y),
      h_half _ (jordanEtaPart_mem ha.isPrimitiveAxis y), smul_add]
    abel

/-- Derivation criterion for $[L_a, L_b]$ along a primitive axis `a` of Jordan type $1/2$ and any
element `b : A` (in particular, any second primitive axis `b` of Jordan type $1/2$):
$[L_a, L_b]$ is a derivation of `A` if and only if the three eigenspace identities hold for
$b_{1/2}$. -/
theorem thm_der [IsScalarTower K A A] {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) (b : A) :
    mulLeftCommutator K a b ∈ TauCeti.derivationLieAlgebra K A ↔
      (∀ x₀ ∈ eigenspace K a 0, ∀ y₀ ∈ eigenspace K a 0,
        jordanEtaPart ha.isPrimitiveAxis b * (x₀ * y₀) =
          (jordanEtaPart ha.isPrimitiveAxis b * x₀) * y₀ +
            (jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₀) ∧
      (∀ x₂ ∈ eigenspace K a 2⁻¹, ∀ y₀ ∈ eigenspace K a 0,
        jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₀)) =
          (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀ -
            jordanZeroPart ha.isPrimitiveAxis ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂)) ∧
      (∀ x₂ ∈ eigenspace K a 2⁻¹, ∀ y₂ ∈ eigenspace K a 2⁻¹,
        jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₂) +
            (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₂ +
            (jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₂ =
          (2⁻¹ * B b y₂) • x₂ + (2⁻¹ * B b x₂) • y₂ +
            B a (x₂ * y₂) • jordanEtaPart ha.isPrimitiveAxis b) := by
  rw [mulLeftCommutator_mem_derivation_iff_etaPart hB ha b,
    mulLeftCommutator_half_mem_derivation_iff hB ha (jordanEtaPart_mem ha.isPrimitiveAxis b)]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun x₂ hx₂ ↦ forall₂_congr fun y₂ hy₂ ↦ ?_
  rw [frobenius_eq_etaPart_of_mem_half hB ha b hx₂, frobenius_eq_etaPart_of_mem_half hB ha b hy₂]

end DerivationCriterion

end Papers.arxiv_2506_11303
