module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoav Segev, "Two axes in non-associative
   algebras with a Frobenius form", arXiv:2506.11303v6, https://arxiv.org/abs/2506.11303v6.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11303.MixedIdentities

import Mathlib.Tactic.LinearCombination

/-!
# Half-Half Two-Axis Identities from Seress's Lemma and $P_b$

Identities for pairs of elements $x_{1/2}, y_{1/2} \in A_{1/2}(a)$ relative to two primitive axes
`a` and `b` of Jordan type $1/2$ in a commutative nonassociative algebra equipped with a Frobenius
bilinear form over a field of characteristic $\ne 2$, proved under standard Lean axioms. This
module formalizes Section 4 (Part 3) of Yoav Segev, *Two axes in non-associative algebras with a
Frobenius form* (`arXiv:2506.11303v6`, `Yoav261final.tex`, https://arxiv.org/abs/2506.11303v6).

Because parts (7)–(8) of Lemma 4.5 depend on parts (5) and (7) of Lemma 4.13, while
Lemma 4.13 depends on parts (3b), (4), and (6) of Lemma 4.5, the results are placed in acyclic
order inside this module.

## Main declarations

- Lemma 4.5 (parts 1–6): `lemma1212_part1`, `lemma1212_part2`, `lemma1212_part3a`,
  `lemma1212_part3b`, `lemma1212_part3b'`, `lemma1212_part4`, `lemma1212_part4'`,
  `lemma1212_part5`, `lemma1212_part6`, `lemma1212_part6'`
- Lemma 4.13 (parts 1–8): `lemmaP1212_part1`, `lemmaP1212_part1_zeroPart`,
  `lemmaP1212_part2`, `lemmaP1212_part2'`, `lemmaP1212_part3`, `lemmaP1212_part4`,
  `lemmaP1212_part5a`, `lemmaP1212_part5b`, `lemmaP1212_part6`, `lemmaP1212_part7a`,
  `lemmaP1212_part7b`, `lemmaP1212_part8`
- Lemma 4.5 (parts 7–8): `lemma1212_part7`, `lemma1212_part8`

## Source correspondence

- `Yoav261final.tex`:
  - Section 4, Lemma 4.5 (lines 2286–2551)
  - Section 4, Lemma 4.13 (lines 3787–4468)
-/

public section

namespace Papers.arxiv_2506_11303

open AxialAlgebra

private lemma isScalarTower_of_comm {R M : Type*} [NonUnitalNonAssocCommRing M]
    [SMul R M] [SMulCommClass R M M] : IsScalarTower R M M :=
  ⟨fun _ _ _ ↦ by simp only [smul_eq_mul]; rw [mul_comm, mul_smul_comm, mul_comm]⟩

private lemma four_ne_zero {K : Type*} [Field K] [NeZero (2 : K)] : (4 : K) ≠ 0 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  simpa only [show (4 : K) = 2 * 2 by ring] using mul_ne_zero h2 h2

private lemma eight_ne_zero {K : Type*} [Field K] [NeZero (2 : K)] : (8 : K) ≠ 0 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  simpa only [show (8 : K) = 2 * 4 by ring] using mul_ne_zero h2 (four_ne_zero (K := K))

private lemma sixteen_ne_zero {K : Type*} [Field K] [NeZero (2 : K)] : (16 : K) ≠ 0 := by
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  simpa only [show (16 : K) = 4 * 4 by ring] using mul_ne_zero h4 h4

private lemma half_mul_half_mul_zero_mem {K A : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {B : LinearMap.BilinForm K A} {a x₂ y₂ z₀ : A} (ha : IsJordanHalfAxis B a)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹)
    (hz₀ : z₀ ∈ eigenspace K a 0) : (x₂ * y₂) * z₀ ∈ eigenspace K a 0 := by
  rw [half_mul_half_mul_zero ha hx₂ hy₂ hz₀]
  exact zero_mul_zero_mem ha (jordanZeroPart_mem ha.isPrimitiveAxis _) hz₀

private lemma half_mul_half_mul_half_mem {K A : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B) {a x₂ y₂ z₂ : A}
    (ha : IsJordanHalfAxis B a) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹)
    (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) (hz₂ : z₂ ∈ eigenspace K a 2⁻¹) :
    (x₂ * y₂) * z₂ ∈ eigenspace K a 2⁻¹ := by
  have := isScalarTower_of_comm (R := K) (M := A)
  rw [half_mul_half_eq hB ha hx₂ hy₂, add_mul, smul_mul_assoc, axis_mul_of_mem_half hz₂]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hz₂))
    (zero_mul_half_mem ha (jordanZeroPart_mem ha.isPrimitiveAxis _) hz₂)

private lemma jordanEtaPart_mul_of_mem_half_mul_half {K A : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B) {a u₂ v₂ w₂ z₂ : A}
    (ha : IsJordanHalfAxis B a) (hu₂ : u₂ ∈ eigenspace K a 2⁻¹)
    (hv₂ : v₂ ∈ eigenspace K a 2⁻¹) (hw₂ : w₂ ∈ eigenspace K a 2⁻¹)
    (hz₂ : z₂ ∈ eigenspace K a 2⁻¹) :
    jordanEtaPart ha.isPrimitiveAxis ((u₂ * v₂) * (w₂ * z₂)) = 0 := by
  have := isScalarTower_of_comm (R := K) (M := A)
  rw [half_mul_half_eq hB ha hu₂ hv₂, half_mul_half_eq hB ha hw₂ hz₂]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ha.mul_self,
    axis_mul_jordanZeroPart, jordanZeroPart_mul_axis, smul_zero, add_zero, zero_add,
    jordanEtaPart_add, jordanEtaPart_smul, jordanEtaPart_self,
    jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis
      (zero_mul_zero_mem ha (jordanZeroPart_mem ha.isPrimitiveAxis _)
        (jordanZeroPart_mem ha.isPrimitiveAxis _))]

private lemma b_mul_mem_half {K A : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B) {a b x₂ : A}
    (ha : IsJordanHalfAxis B a) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    b * x₂ = (2⁻¹ * B a b) • x₂ + jordanZeroPart ha.isPrimitiveAxis b * x₂ +
      jordanEtaPart ha.isPrimitiveAxis b * x₂ := by
  have := isScalarTower_of_comm (R := K) (M := A)
  nth_rw 1 [eq_frobenius_add_jordanParts hB ha b]
  simp only [add_mul, smul_mul_assoc, axis_mul_of_mem_half hx₂, smul_smul, mul_comm (B a b)]

private lemma frobenius_b_half_mul_half {K A : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B) {a b x₂ y₂ : A}
    (ha : IsJordanHalfAxis B a) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹)
    (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    B b (x₂ * y₂) =
      B a b * B a (x₂ * y₂) + B (jordanZeroPart ha.isPrimitiveAxis b) (x₂ * y₂) := by
  rw [frobenius_decomp hB ha b (x₂ * y₂), jordanEtaPart_half_mul_half ha hx₂ hy₂, map_zero,
    add_zero, ← frobenius_eq_zeroPart_left_of_mem_zero hB ha
      (jordanZeroPart_mem ha.isPrimitiveAxis b)]

private lemma frobenius_b_half_mul_bZero {K A : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B) {a b x₂ : A}
    (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    B b (x₂ * jordanZeroPart ha.isPrimitiveAxis b) = 2⁻¹ * (1 - B a b) * B b x₂ := by
  rw [frobenius_eq_etaPart_of_mem_half hB ha b
      (half_mul_zero_mem ha hx₂ (jordanZeroPart_mem ha.isPrimitiveAxis b)),
    mul_comm x₂ (jordanZeroPart ha.isPrimitiveAxis b),
    frobenius_mul_right hB (jordanEtaPart ha.isPrimitiveAxis b)
      (jordanZeroPart ha.isPrimitiveAxis b) x₂,
    lemmaQ_part3e hB ha hb, LinearMap.map_smul₂, smul_eq_mul,
    ← frobenius_eq_etaPart_of_mem_half hB ha b hx₂]

private lemma bParts_half_mem {K A : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B) {a b x₂ y₂ : A}
    (ha : IsJordanHalfAxis B a) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹)
    (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    jordanZeroPart ha.isPrimitiveAxis b ∈ eigenspace K a 0 ∧
      jordanEtaPart ha.isPrimitiveAxis b ∈ eigenspace K a 2⁻¹ ∧
      x₂ * jordanZeroPart ha.isPrimitiveAxis b ∈ eigenspace K a 2⁻¹ ∧
      y₂ * jordanZeroPart ha.isPrimitiveAxis b ∈ eigenspace K a 2⁻¹ ∧
      (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₂ ∈ eigenspace K a 2⁻¹ ∧
      (jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₂ ∈ eigenspace K a 2⁻¹ := by
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ := jordanEtaPart_mem ha.isPrimitiveAxis b
  exact ⟨hb₀, hb₂, half_mul_zero_mem ha hx₂ hb₀, half_mul_zero_mem ha hy₂ hb₀,
    half_mul_half_mul_half_mem hB ha hb₂ hx₂ hy₂,
    half_mul_half_mul_half_mem hB ha hb₂ hy₂ hx₂⟩

/-! ### 1. Seress half-half identities (parts 1–6) -/

section Lemma1212PartA

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

/-- Master Seress expansion specialized to $x_{1/2}, y_{1/2} \in A_{1/2}(a)$. -/
theorem lemma1212_part1 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (2⁻¹ * B a b * (1 - B a b) * B x₂ y₂) • a +
      (1 - B a b) • ((x₂ * y₂) * jordanZeroPart ha.isPrimitiveAxis b) +
      (1 - B a b) • (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₂)) -
      (B a b * B x₂ (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) • a -
      (2 : K) • ((x₂ * (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) *
        jordanZeroPart ha.isPrimitiveAxis b) -
      (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        (x₂ * (y₂ * jordanZeroPart ha.isPrimitiveAxis b))) -
      (2 : K) • (((jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₂) *
        jordanZeroPart ha.isPrimitiveAxis b) -
      (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        ((jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₂)) =
    (2⁻¹ * B a b * (1 - B a b)) • (x₂ * y₂) +
      (1 - B a b) • (y₂ * (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (1 - B a b) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₂) -
      B a b • (x₂ * (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) -
      (2 : K) • ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) *
        (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) -
      (2 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * y₂) *
        (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) -
      (2 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) *
        (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) -
      (2 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) *
        (jordanEtaPart ha.isPrimitiveAxis b * y₂)) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hp := lemmaP_part2 hB ha hb x₂ y₂
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hb₀ : b₀ ∈ eigenspace K a 0 := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ : b₂ ∈ eigenspace K a 2⁻¹ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have ha_xy : a * (x₂ * y₂) = (2⁻¹ * B x₂ y₂) • a := by
    rw [axis_mul_half_mul_half hB ha hx₂ hy₂, frobenius_axis_half_mul_half hB hx₂]
  have ha_b₀yx : a * ((b₀ * y₂) * x₂) = (2⁻¹ * B x₂ (y₂ * b₀)) • a := by
    rw [mul_comm (b₀ * y₂) x₂, mul_comm b₀ y₂,
      axis_mul_half_mul_half hB ha hx₂ (half_mul_zero_mem ha hy₂ hb₀),
      frobenius_axis_half_mul_half hB hx₂]
  have ha_b₂yx : a * ((b₂ * y₂) * x₂) = (2⁻¹ : K) • ((b₂ * y₂) * x₂) :=
    axis_mul_of_mem_half (half_mul_half_mul_half_mem hB ha hb₂ hy₂ hx₂)
  simp only [axis_mul_of_mem_half hx₂, axis_mul_of_mem_half hy₂, ha_xy, ha_b₀yx, ha_b₂yx,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, ← mul_assoc] at hp
  rw [show B a b * (1 - B a b) * 2⁻¹ * B x₂ y₂ = 2⁻¹ * B a b * (1 - B a b) * B x₂ y₂ by ring,
    show B a b * (1 - B a b) * 2⁻¹ = 2⁻¹ * B a b * (1 - B a b) by ring,
    show (2 : K) * B a b * 2⁻¹ = B a b by field_simp] at hp
  simp only [mul_comm b₀ (x₂ * y₂), mul_comm y₂ x₂, mul_comm b₀ y₂, mul_comm (y₂ * b₀) x₂,
    mul_comm b₀ (x₂ * (y₂ * b₀)), mul_comm b₀ ((b₂ * y₂) * x₂), mul_comm b₀ x₂,
    mul_comm (x₂ * b₀) y₂, mul_comm (x₂ * b₀) (b₂ * y₂), mul_comm x₂ (b₂ * y₂)] at hp
  simp only [sub_smul, one_smul]
  linear_combination (norm := abel) hp

/-- The $1/2$-component of the Seress expansion for $x_{1/2}, y_{1/2} \in A_{1/2}(a)$. -/
theorem lemma1212_part2 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (1 - B a b) • (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₂)) +
      (2 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * y₂) *
        (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (2 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) *
        (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) =
    (1 - B a b) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₂) +
      (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        (x₂ * (y₂ * jordanZeroPart ha.isPrimitiveAxis b))) +
      (2 : K) • (((jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₂) *
        jordanZeroPart ha.isPrimitiveAxis b) := by
  have hp := congrArg (jordanEtaPart ha.isPrimitiveAxis) (lemma1212_part1 hB ha hb hx₂ hy₂)
  obtain ⟨hb₀, hb₂, hx₂b₀, hy₂b₀, hb₂x₂y₂, hb₂y₂x₂⟩ := bParts_half_mem hB (b := b) ha hx₂ hy₂
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  simp only [jordanEtaPart_sub, jordanEtaPart_add, jordanEtaPart_smul, jordanEtaPart_self,
    jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis
      (half_mul_half_mul_zero_mem ha hx₂ hy₂ hb₀),
    jordanEtaPart_eq_self_of_mem_half ha
      (mul_comm b₂ _ ▸ half_mul_half_mul_half_mem hB ha hx₂ hy₂ hb₂),
    jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis
      (half_mul_half_mul_zero_mem ha hx₂ hy₂b₀ hb₀),
    jordanEtaPart_eq_self_of_mem_half ha
      (mul_comm b₂ _ ▸ half_mul_half_mul_half_mem hB ha hx₂ hy₂b₀ hb₂),
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_zero_mem ha hb₂y₂x₂ hb₀),
    jordanEtaPart_half_mul_half ha hb₂ hb₂y₂x₂,
    jordanEtaPart_half_mul_half ha hx₂ hy₂,
    jordanEtaPart_half_mul_half ha hy₂ hx₂b₀,
    jordanEtaPart_eq_self_of_mem_half ha hb₂x₂y₂,
    jordanEtaPart_half_mul_half ha hx₂ hy₂b₀,
    jordanEtaPart_half_mul_half ha hx₂b₀ hy₂b₀,
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_half_mul_half_mem hB ha hb₂ hy₂ hx₂b₀),
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_half_mul_half_mem hB ha hb₂ hx₂ hy₂b₀),
    jordanEtaPart_mul_of_mem_half_mul_half hB ha hb₂ hx₂ hb₂ hy₂,
    smul_zero, add_zero, zero_add, sub_zero] at hp
  linear_combination (norm := abel) hp

/-- Antisymmetrized $1/2$-component Seress identity for $x_{1/2}, y_{1/2} \in A_{1/2}(a)$. -/
theorem lemma1212_part3a {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (1 - B a b) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₂) +
      (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        (x₂ * (y₂ * jordanZeroPart ha.isPrimitiveAxis b))) +
      (2 : K) • (((jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₂) *
        jordanZeroPart ha.isPrimitiveAxis b) =
    (1 - B a b) • ((jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₂) +
      (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        (y₂ * (x₂ * jordanZeroPart ha.isPrimitiveAxis b))) +
      (2 : K) • (((jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₂) *
        jordanZeroPart ha.isPrimitiveAxis b) := by
  have hxy := lemma1212_part2 hB ha hb hx₂ hy₂
  have hyx := lemma1212_part2 hB ha hb hy₂ hx₂
  rw [mul_comm y₂ x₂] at hyx
  linear_combination (norm := abel) hyx - hxy

/-- Symmetrized $1/2$-component Seress identity for $x_{1/2}, y_{1/2} \in A_{1/2}(a)$. -/
theorem lemma1212_part3b {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (2 * (1 - B a b)) • (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₂)) +
      (4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * y₂) *
        (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) *
        (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) =
    (1 - B a b) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₂ +
        (jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₂) +
      (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        (x₂ * (y₂ * jordanZeroPart ha.isPrimitiveAxis b))) +
      (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        (y₂ * (x₂ * jordanZeroPart ha.isPrimitiveAxis b))) +
      (2 : K) • (((jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₂) *
        jordanZeroPart ha.isPrimitiveAxis b) +
      (2 : K) • (((jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₂) *
        jordanZeroPart ha.isPrimitiveAxis b) := by
  have hxy := lemma1212_part2 hB ha hb hx₂ hy₂
  have hyx := lemma1212_part2 hB ha hb hy₂ hx₂
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  rw [mul_comm y₂ x₂] at hyx
  have h2s : (2 * (1 - B a b)) • (b₂ * (x₂ * y₂)) =
      (1 - B a b) • (b₂ * (x₂ * y₂)) + (1 - B a b) • (b₂ * (x₂ * y₂)) := by module
  have h4 : ∀ z : A, (4 : K) • z = (2 : K) • z + (2 : K) • z := fun z ↦ by module
  rw [h2s, h4 ((b₂ * y₂) * (x₂ * b₀)), h4 ((b₂ * x₂) * (y₂ * b₀)), smul_add]
  linear_combination (norm := abel) hxy + hyx

/-- Rearranged symmetrized $1/2$-component Seress identity isolating the $(B(a, b) - 1)$
and $4$-multiplied terms for $x_{1/2}, y_{1/2} \in A_{1/2}(a)$. -/
theorem lemma1212_part3b' {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (B a b - 1) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₂ +
        (jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₂) +
      (4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * y₂) *
        (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) *
        (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) =
    (2 * (B a b - 1)) • (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₂)) +
      (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        (x₂ * (y₂ * jordanZeroPart ha.isPrimitiveAxis b))) +
      (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        (y₂ * (x₂ * jordanZeroPart ha.isPrimitiveAxis b))) +
      (2 : K) • (((jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₂) *
        jordanZeroPart ha.isPrimitiveAxis b) +
      (2 : K) • (((jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₂) *
        jordanZeroPart ha.isPrimitiveAxis b) := by
  have h := lemma1212_part3b hB ha hb hx₂ hy₂
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hc1 : (B a b - 1) • ((b₂ * x₂) * y₂ + (b₂ * y₂) * x₂) =
      -((1 - B a b) • ((b₂ * x₂) * y₂ + (b₂ * y₂) * x₂)) := by module
  have hc2 : (2 * (B a b - 1)) • (b₂ * (x₂ * y₂)) =
      -((2 * (1 - B a b)) • (b₂ * (x₂ * y₂))) := by module
  rw [hc1, hc2]
  linear_combination (norm := abel) h

/-- The $0$-component of the Seress expansion for $x_{1/2}, y_{1/2} \in A_{1/2}(a)$. -/
theorem lemma1212_part4 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (1 - B a b) • ((x₂ * y₂) * jordanZeroPart ha.isPrimitiveAxis b) -
      (2⁻¹ * B a b * (1 - B a b)) • jordanZeroPart ha.isPrimitiveAxis (x₂ * y₂) +
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) *
          (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        ((jordanEtaPart ha.isPrimitiveAxis b * x₂) *
          (jordanEtaPart ha.isPrimitiveAxis b * y₂)) =
    (1 - B a b) • jordanZeroPart ha.isPrimitiveAxis
        (y₂ * (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) -
      B a b • jordanZeroPart ha.isPrimitiveAxis
        (x₂ * (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (2 : K) • ((x₂ * (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) *
        jordanZeroPart ha.isPrimitiveAxis b) +
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          ((jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₂)) := by
  have hp := congrArg (jordanZeroPart ha.isPrimitiveAxis) (lemma1212_part1 hB ha hb hx₂ hy₂)
  obtain ⟨hb₀, hb₂, hx₂b₀, hy₂b₀, hb₂x₂y₂, hb₂y₂x₂⟩ := bParts_half_mem hB (b := b) ha hx₂ hy₂
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  simp only [jordanZeroPart_sub, jordanZeroPart_add, jordanZeroPart_smul, jordanZeroPart_self,
    jordanZeroPart_eq_self_of_mem_zero ha.isPrimitiveAxis
      (half_mul_half_mul_zero_mem ha hx₂ hy₂ hb₀),
    jordanZeroPart_eq_zero_of_mem_half ha
      (mul_comm b₂ _ ▸ half_mul_half_mul_half_mem hB ha hx₂ hy₂ hb₂),
    jordanZeroPart_eq_self_of_mem_zero ha.isPrimitiveAxis
      (half_mul_half_mul_zero_mem ha hx₂ hy₂b₀ hb₀),
    jordanZeroPart_eq_zero_of_mem_half ha
      (mul_comm b₂ _ ▸ half_mul_half_mul_half_mem hB ha hx₂ hy₂b₀ hb₂),
    jordanZeroPart_eq_zero_of_mem_half ha (half_mul_zero_mem ha hb₂y₂x₂ hb₀),
    jordanZeroPart_eq_zero_of_mem_half ha hb₂x₂y₂,
    jordanZeroPart_eq_zero_of_mem_half ha (half_mul_half_mul_half_mem hB ha hb₂ hy₂ hx₂b₀),
    jordanZeroPart_eq_zero_of_mem_half ha (half_mul_half_mul_half_mem hB ha hb₂ hx₂ hy₂b₀),
    smul_zero, add_zero, zero_add, sub_zero] at hp
  linear_combination (norm := abel) hp

/-- Doubled and rearranged form of the $0$-component Seress identity for
$x_{1/2}, y_{1/2} \in A_{1/2}(a)$. -/
theorem lemma1212_part4' {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (B a b * (1 - B a b)) • jordanZeroPart ha.isPrimitiveAxis (x₂ * y₂) -
      (4 : K) • jordanZeroPart ha.isPrimitiveAxis
        ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) *
          (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) -
      (4 : K) • jordanZeroPart ha.isPrimitiveAxis
        ((jordanEtaPart ha.isPrimitiveAxis b * x₂) *
          (jordanEtaPart ha.isPrimitiveAxis b * y₂)) =
    -(2 * (1 - B a b)) • jordanZeroPart ha.isPrimitiveAxis
        (y₂ * (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (2 * B a b) • jordanZeroPart ha.isPrimitiveAxis
        (x₂ * (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) -
      (4 : K) • ((x₂ * (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) *
        jordanZeroPart ha.isPrimitiveAxis b) -
      (4 : K) • jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          ((jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₂)) +
      (2 * (1 - B a b)) • ((x₂ * y₂) * jordanZeroPart ha.isPrimitiveAxis b) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h := congrArg ((-2 : K) • ·) (lemma1212_part4 hB ha hb hx₂ hy₂)
  simp only [smul_add, smul_sub, smul_smul, neg_smul, neg_mul] at h
  rw [show (2 : K) * (2⁻¹ * B a b * (1 - B a b)) = B a b * (1 - B a b) by field_simp,
    show (2 : K) * 2 = 4 by ring] at h
  rw [neg_smul]
  linear_combination (norm := abel) h

/-- Antisymmetrized $0$-component Seress identity for $x_{1/2}, y_{1/2} \in A_{1/2}(a)$. -/
theorem lemma1212_part5 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    jordanZeroPart ha.isPrimitiveAxis (y₂ * (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (2 : K) • ((x₂ * (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) *
        jordanZeroPart ha.isPrimitiveAxis b) +
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          ((jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₂)) =
    jordanZeroPart ha.isPrimitiveAxis (x₂ * (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (2 : K) • ((y₂ * (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) *
        jordanZeroPart ha.isPrimitiveAxis b) +
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          ((jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₂)) := by
  have hxy := lemma1212_part4 hB ha hb hx₂ hy₂
  have hyx := lemma1212_part4 hB ha hb hy₂ hx₂
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  rw [mul_comm y₂ x₂, mul_comm (y₂ * b₀) (x₂ * b₀), mul_comm (b₂ * y₂) (b₂ * x₂)] at hyx
  simp only [sub_smul, one_smul] at hxy hyx
  linear_combination (norm := abel) hyx - hxy

/-- Symmetrized $0$-component Seress identity for $x_{1/2}, y_{1/2} \in A_{1/2}(a)$. -/
theorem lemma1212_part6 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (2 * (1 - B a b)) • ((x₂ * y₂) * jordanZeroPart ha.isPrimitiveAxis b) -
      (B a b * (1 - B a b)) • jordanZeroPart ha.isPrimitiveAxis (x₂ * y₂) +
      (4 : K) • jordanZeroPart ha.isPrimitiveAxis
        ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) *
          (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (4 : K) • jordanZeroPart ha.isPrimitiveAxis
        ((jordanEtaPart ha.isPrimitiveAxis b * x₂) *
          (jordanEtaPart ha.isPrimitiveAxis b * y₂)) =
    (1 - 2 * B a b) • jordanZeroPart ha.isPrimitiveAxis
        (y₂ * (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (1 - 2 * B a b) • jordanZeroPart ha.isPrimitiveAxis
        (x₂ * (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (2 : K) • ((x₂ * (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) *
        jordanZeroPart ha.isPrimitiveAxis b) +
      (2 : K) • ((y₂ * (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) *
        jordanZeroPart ha.isPrimitiveAxis b) +
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          ((jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₂)) +
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          ((jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₂)) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hxy := lemma1212_part4 hB ha hb hx₂ hy₂
  have hyx := lemma1212_part4 hB ha hb hy₂ hx₂
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  rw [mul_comm y₂ x₂, mul_comm (y₂ * b₀) (x₂ * b₀), mul_comm (b₂ * y₂) (b₂ * x₂)] at hyx
  have hc1 : (2 * (1 - B a b)) • ((x₂ * y₂) * b₀) =
      (1 - B a b) • ((x₂ * y₂) * b₀) + (1 - B a b) • ((x₂ * y₂) * b₀) := by module
  have hc2 : (B a b * (1 - B a b)) • jordanZeroPart ha.isPrimitiveAxis (x₂ * y₂) =
      (2⁻¹ * B a b * (1 - B a b)) • jordanZeroPart ha.isPrimitiveAxis (x₂ * y₂) +
      (2⁻¹ * B a b * (1 - B a b)) • jordanZeroPart ha.isPrimitiveAxis (x₂ * y₂) := by
    rw [← add_smul]; congr 1; field_simp; ring
  have hc3 : ∀ z : A, (4 : K) • z = (2 : K) • z + (2 : K) • z := fun z ↦ by module
  have hc4 : ∀ z : A, (1 - 2 * B a b) • z = (1 - B a b) • z - B a b • z := fun z ↦ by module
  rw [hc1, hc2, hc3 (jordanZeroPart ha.isPrimitiveAxis ((x₂ * b₀) * (y₂ * b₀))),
    hc3 (jordanZeroPart ha.isPrimitiveAxis ((b₂ * x₂) * (b₂ * y₂))),
    hc4 (jordanZeroPart ha.isPrimitiveAxis (y₂ * (x₂ * b₀))),
    hc4 (jordanZeroPart ha.isPrimitiveAxis (x₂ * (y₂ * b₀)))]
  linear_combination (norm := abel) hxy + hyx

/-- Rearranged symmetrized $0$-component Seress identity grouping all $0$-part terms on the
left for $x_{1/2}, y_{1/2} \in A_{1/2}(a)$. -/
theorem lemma1212_part6' {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (B a b * (B a b - 1)) • jordanZeroPart ha.isPrimitiveAxis (x₂ * y₂) +
      (2 * B a b - 1) • (jordanZeroPart ha.isPrimitiveAxis
          (y₂ * (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
        jordanZeroPart ha.isPrimitiveAxis
          (x₂ * (y₂ * jordanZeroPart ha.isPrimitiveAxis b))) +
      (4 : K) • jordanZeroPart ha.isPrimitiveAxis
        ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) *
          (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (4 : K) • jordanZeroPart ha.isPrimitiveAxis
        ((jordanEtaPart ha.isPrimitiveAxis b * x₂) *
          (jordanEtaPart ha.isPrimitiveAxis b * y₂)) =
    -(2 * (1 - B a b)) • ((x₂ * y₂) * jordanZeroPart ha.isPrimitiveAxis b) +
      (2 : K) • ((x₂ * (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) *
        jordanZeroPart ha.isPrimitiveAxis b) +
      (2 : K) • ((y₂ * (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) *
        jordanZeroPart ha.isPrimitiveAxis b) +
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          ((jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₂)) +
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          ((jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₂)) := by
  have h := lemma1212_part6 hB ha hb hx₂ hy₂
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  have hc1 : (B a b * (B a b - 1)) • jordanZeroPart ha.isPrimitiveAxis (x₂ * y₂) =
      -((B a b * (1 - B a b)) • jordanZeroPart ha.isPrimitiveAxis (x₂ * y₂)) := by module
  have hc2 : (2 * B a b - 1) • (jordanZeroPart ha.isPrimitiveAxis (y₂ * (x₂ * b₀)) +
        jordanZeroPart ha.isPrimitiveAxis (x₂ * (y₂ * b₀))) =
      -((1 - 2 * B a b) • jordanZeroPart ha.isPrimitiveAxis (y₂ * (x₂ * b₀))) -
      (1 - 2 * B a b) • jordanZeroPart ha.isPrimitiveAxis (x₂ * (y₂ * b₀)) := by module
  rw [hc1, hc2, neg_smul]
  linear_combination (norm := abel) h

end Lemma1212PartA

/-! ### 2. Identities from $P_b(x_{1/2}, y_{1/2}) = 0$ -/

section LemmaP1212

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

private lemma lemmaP1212_full {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    ((2 * B a b - 1) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₂ +
        (jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₂) +
      (4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) *
        (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * y₂) *
        (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) -
      (2⁻¹ * B a b) • (B b y₂ • x₂ + B b x₂ • y₂) -
      B b y₂ • (x₂ * jordanZeroPart ha.isPrimitiveAxis b) -
      B b x₂ • (y₂ * jordanZeroPart ha.isPrimitiveAxis b) -
      B b (x₂ * y₂) • jordanEtaPart ha.isPrimitiveAxis b +
      (x₂ * y₂) * jordanEtaPart ha.isPrimitiveAxis b) +
    ((B a b * (B a b - 1)) • (x₂ * y₂) +
      (2 * B a b - 1) • (x₂ * (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (2 * B a b - 1) • (y₂ * (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (4 : K) • ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) *
        (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (4 : K) • ((x₂ * jordanEtaPart ha.isPrimitiveAxis b) *
        (y₂ * jordanEtaPart ha.isPrimitiveAxis b)) -
      B b y₂ • (x₂ * jordanEtaPart ha.isPrimitiveAxis b) -
      B b x₂ • (y₂ * jordanEtaPart ha.isPrimitiveAxis b) -
      (B b (x₂ * y₂) * B a b) • a -
      B b (x₂ * y₂) • jordanZeroPart ha.isPrimitiveAxis b +
      B a b • (a * (x₂ * y₂)) +
      (x₂ * y₂) * jordanZeroPart ha.isPrimitiveAxis b) = 0 := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hp := lemmaP1_part1 hB hb x₂ y₂
  have hBb : B b (x₂ * y₂) • b =
      B b (x₂ * y₂) • (B a b • a + jordanZeroPart ha.isPrimitiveAxis b +
        jordanEtaPart ha.isPrimitiveAxis b) :=
    congrArg (B b (x₂ * y₂) • ·) (eq_frobenius_add_jordanParts hB ha b)
  have hbmul : b * (x₂ * y₂) =
      B a b • (a * (x₂ * y₂)) + jordanZeroPart ha.isPrimitiveAxis b * (x₂ * y₂) +
        jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₂) := by
    nth_rw 1 [eq_frobenius_add_jordanParts hB ha b]
    simp only [add_mul, smul_mul_assoc]
  rw [b_mul_mem_half hB ha hx₂, b_mul_mem_half hB ha hy₂, hBb, hbmul] at hp
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
    ← mul_assoc] at hp
  rw [show (4 : K) * 2⁻¹ * B a b * 2⁻¹ * B a b = B a b * B a b by field_simp; ring,
    show (4 : K) * 2⁻¹ * B a b = 2 * B a b by field_simp; ring] at hp
  simp only [mul_comm b₀ x₂, mul_comm b₀ y₂, mul_comm b₀ (x₂ * y₂), mul_comm b₂ (x₂ * y₂),
    mul_comm (x₂ * b₀) y₂, mul_comm (y₂ * b₀) x₂, mul_comm y₂ x₂,
    mul_comm x₂ (b₂ * y₂), mul_comm (x₂ * b₀) (b₂ * y₂)] at hp
  simp only [smul_add, smul_smul, sub_smul, one_smul, mul_comm x₂ b₂, mul_comm y₂ b₂]
  have hc1 : (B a b * (B a b - 1)) • (x₂ * y₂) =
      (B a b * B a b) • (x₂ * y₂) - (2⁻¹ * B a b) • (x₂ * y₂) - (2⁻¹ * B a b) • (x₂ * y₂) := by
    rw [← sub_smul, ← sub_smul]; congr 1; field_simp; ring
  have hc2 : (2⁻¹ * B a b * B b y₂) • x₂ = (B b y₂ * 2⁻¹ * B a b) • x₂ := by congr 1; ring
  have hc3 : (2⁻¹ * B a b * B b x₂) • y₂ = (B b x₂ * 2⁻¹ * B a b) • y₂ := by congr 1; ring
  rw [hc1, hc2, hc3]
  linear_combination (norm := abel) hp

/-- The $1/2$-component of $P_b(x_{1/2}, y_{1/2}) = 0$ for $x_{1/2}, y_{1/2} \in A_{1/2}(a)$. -/
theorem lemmaP1212_part2 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (0 : A) =
      (2 * B a b - 1) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₂ +
        (jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₂) +
      (4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) *
        (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * y₂) *
        (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) -
      (2⁻¹ * B a b) • (B b y₂ • x₂ + B b x₂ • y₂) -
      B b y₂ • (x₂ * jordanZeroPart ha.isPrimitiveAxis b) -
      B b x₂ • (y₂ * jordanZeroPart ha.isPrimitiveAxis b) -
      B b (x₂ * y₂) • jordanEtaPart ha.isPrimitiveAxis b +
      (x₂ * y₂) * jordanEtaPart ha.isPrimitiveAxis b := by
  have hfull := congrArg (jordanEtaPart ha.isPrimitiveAxis) (lemmaP1212_full hB ha hb hx₂ hy₂)
  obtain ⟨hb₀, hb₂, hx₂b₀, hy₂b₀, hb₂x₂y₂, hb₂y₂x₂⟩ := bParts_half_mem hB (b := b) ha hx₂ hy₂
  simp only [jordanEtaPart_zero, jordanEtaPart_add, jordanEtaPart_sub, jordanEtaPart_smul,
    jordanEtaPart_self, jordanEtaPart_axis_mul,
    jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis hb₀,
    jordanEtaPart_eq_self_of_mem_half ha hb₂,
    jordanEtaPart_eq_self_of_mem_half ha hx₂,
    jordanEtaPart_eq_self_of_mem_half ha hy₂,
    jordanEtaPart_eq_self_of_mem_half ha hx₂b₀,
    jordanEtaPart_eq_self_of_mem_half ha hy₂b₀,
    jordanEtaPart_eq_self_of_mem_half ha hb₂x₂y₂,
    jordanEtaPart_eq_self_of_mem_half ha hb₂y₂x₂,
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_half_mul_half_mem hB ha hb₂ hx₂ hy₂b₀),
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_half_mul_half_mem hB ha hb₂ hy₂ hx₂b₀),
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_half_mul_half_mem hB ha hx₂ hy₂ hb₂),
    jordanEtaPart_half_mul_half ha hx₂ hy₂,
    jordanEtaPart_half_mul_half ha hx₂ hy₂b₀,
    jordanEtaPart_half_mul_half ha hy₂ hx₂b₀,
    jordanEtaPart_half_mul_half ha hx₂b₀ hy₂b₀,
    jordanEtaPart_mul_of_mem_half_mul_half hB ha hx₂ hb₂ hy₂ hb₂,
    jordanEtaPart_half_mul_half ha hx₂ hb₂,
    jordanEtaPart_half_mul_half ha hy₂ hb₂,
    jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis
      (half_mul_half_mul_zero_mem ha hx₂ hy₂ hb₀),
    smul_zero, add_zero, sub_zero] at hfull
  exact hfull.symm

/-- Rearranged $1/2$-component of $P_b(x_{1/2}, y_{1/2}) = 0$ for
$x_{1/2}, y_{1/2} \in A_{1/2}(a)$. -/
theorem lemmaP1212_part2' {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (2 * B a b - 1) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₂ +
        (jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₂) +
      (4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) *
        (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * y₂) *
        (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) =
    (2⁻¹ * B a b) • (B b y₂ • x₂ + B b x₂ • y₂) +
      B b y₂ • (x₂ * jordanZeroPart ha.isPrimitiveAxis b) +
      B b x₂ • (y₂ * jordanZeroPart ha.isPrimitiveAxis b) +
      B b (x₂ * y₂) • jordanEtaPart ha.isPrimitiveAxis b -
      (x₂ * y₂) * jordanEtaPart ha.isPrimitiveAxis b := by
  have h := lemmaP1212_part2 hB ha hb hx₂ hy₂
  linear_combination (norm := abel) -h

/-- The $1 + 0$-component of $P_b(x_{1/2}, y_{1/2}) = 0$ for $x_{1/2}, y_{1/2} \in A_{1/2}(a)$. -/
theorem lemmaP1212_part1 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (0 : A) =
      (B a b * (B a b - 1)) • (x₂ * y₂) +
      (2 * B a b - 1) • (x₂ * (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (2 * B a b - 1) • (y₂ * (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (4 : K) • ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) *
        (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (4 : K) • ((x₂ * jordanEtaPart ha.isPrimitiveAxis b) *
        (y₂ * jordanEtaPart ha.isPrimitiveAxis b)) -
      B b y₂ • (x₂ * jordanEtaPart ha.isPrimitiveAxis b) -
      B b x₂ • (y₂ * jordanEtaPart ha.isPrimitiveAxis b) -
      (B b (x₂ * y₂) * B a b) • a -
      B b (x₂ * y₂) • jordanZeroPart ha.isPrimitiveAxis b +
      B a b • (a * (x₂ * y₂)) +
      (x₂ * y₂) * jordanZeroPart ha.isPrimitiveAxis b := by
  have hfull := lemmaP1212_full hB ha hb hx₂ hy₂
  rw [← lemmaP1212_part2 hB ha hb hx₂ hy₂, zero_add] at hfull
  exact hfull.symm

/-- The $0$-component of $P_b(x_{1/2}, y_{1/2}) = 0$ for $x_{1/2}, y_{1/2} \in A_{1/2}(a)$. -/
theorem lemmaP1212_part1_zeroPart {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (2 * B a b - 1) • jordanZeroPart ha.isPrimitiveAxis
        (x₂ * (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (2 * B a b - 1) • jordanZeroPart ha.isPrimitiveAxis
        (y₂ * (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) -
      B b y₂ • jordanZeroPart ha.isPrimitiveAxis (x₂ * jordanEtaPart ha.isPrimitiveAxis b) -
      B b x₂ • jordanZeroPart ha.isPrimitiveAxis (y₂ * jordanEtaPart ha.isPrimitiveAxis b) +
      (x₂ * y₂) * jordanZeroPart ha.isPrimitiveAxis b -
      B b (x₂ * y₂) • jordanZeroPart ha.isPrimitiveAxis b =
    (B a b * (1 - B a b)) • jordanZeroPart ha.isPrimitiveAxis (x₂ * y₂) -
      (4 : K) • jordanZeroPart ha.isPrimitiveAxis
        ((x₂ * jordanEtaPart ha.isPrimitiveAxis b) *
          (y₂ * jordanEtaPart ha.isPrimitiveAxis b)) -
      (4 : K) • jordanZeroPart ha.isPrimitiveAxis
        ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) *
          (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) := by
  have h1 := congrArg (jordanZeroPart ha.isPrimitiveAxis) (lemmaP1212_part1 hB ha hb hx₂ hy₂)
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  have hb₀ : b₀ ∈ eigenspace K a 0 := jordanZeroPart_mem ha.isPrimitiveAxis b
  simp only [jordanZeroPart_zero, jordanZeroPart_add, jordanZeroPart_sub, jordanZeroPart_smul,
    jordanZeroPart_self, jordanZeroPart_axis_mul,
    jordanZeroPart_eq_self_of_mem_zero ha.isPrimitiveAxis hb₀,
    jordanZeroPart_eq_self_of_mem_zero ha.isPrimitiveAxis
      (half_mul_half_mul_zero_mem ha hx₂ hy₂ hb₀),
    smul_zero, add_zero, sub_zero] at h1
  have hc : (B a b * (1 - B a b)) • jordanZeroPart ha.isPrimitiveAxis (x₂ * y₂) =
      -((B a b * (B a b - 1)) • jordanZeroPart ha.isPrimitiveAxis (x₂ * y₂)) := by module
  rw [hc]
  linear_combination (norm := abel) -h1

/-- Combined $1/2$-component identity obtained from the symmetrized Seress relation and
$P_b(x_{1/2}, y_{1/2}) = 0$. -/
theorem lemmaP1212_part3 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    -B a b • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₂ +
        (jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₂) +
      (2⁻¹ * B a b) • (B b y₂ • x₂ + B b x₂ • y₂) +
      B b y₂ • (x₂ * jordanZeroPart ha.isPrimitiveAxis b) +
      B b x₂ • (y₂ * jordanZeroPart ha.isPrimitiveAxis b) +
      B b (x₂ * y₂) • jordanEtaPart ha.isPrimitiveAxis b =
    (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        (x₂ * (y₂ * jordanZeroPart ha.isPrimitiveAxis b))) +
      (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        (y₂ * (x₂ * jordanZeroPart ha.isPrimitiveAxis b))) +
      (2 : K) • (((jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₂) *
        jordanZeroPart ha.isPrimitiveAxis b) +
      (2 : K) • (((jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₂) *
        jordanZeroPart ha.isPrimitiveAxis b) +
      (2 * B a b - 1) • (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₂)) := by
  have h3b := lemma1212_part3b' hB ha hb hx₂ hy₂
  have hp2 := lemmaP1212_part2' hB ha hb hx₂ hy₂
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  rw [mul_comm (x₂ * y₂) b₂] at hp2
  have hc1 : -B a b • ((b₂ * x₂) * y₂ + (b₂ * y₂) * x₂) =
      (B a b - 1) • ((b₂ * x₂) * y₂ + (b₂ * y₂) * x₂) -
      (2 * B a b - 1) • ((b₂ * x₂) * y₂ + (b₂ * y₂) * x₂) := by module
  have hc2 : (2 * B a b - 1) • (b₂ * (x₂ * y₂)) =
      (2 * (B a b - 1)) • (b₂ * (x₂ * y₂)) + b₂ * (x₂ * y₂) := by module
  rw [hc1, hc2]
  linear_combination (norm := abel) h3b - hp2

/-- Fundamental $b_0$-multiplied half-half identity expressing
$B(b, y_{1/2}) x_{1/2} b_0 + B(b, x_{1/2}) y_{1/2} b_0 - 2(((b_{1/2} y_{1/2}) x_{1/2}) b_0
  + ((b_{1/2} x_{1/2}) y_{1/2}) b_0)$ in terms of $b_{1/2}$. -/
theorem lemmaP1212_part4 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    ((B b y₂ • (x₂ * jordanZeroPart ha.isPrimitiveAxis b) +
        B b x₂ • (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) -
      (2 : K) • (((jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₂) *
          jordanZeroPart ha.isPrimitiveAxis b +
        ((jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₂) *
          jordanZeroPart ha.isPrimitiveAxis b) =
      (2⁻¹ * B (jordanZeroPart ha.isPrimitiveAxis b) (x₂ * y₂)) •
        jordanEtaPart ha.isPrimitiveAxis b -
      (2⁻¹ * (1 - B a b) * B a (x₂ * y₂)) • jordanEtaPart ha.isPrimitiveAxis b) ∧
    ((2⁻¹ * B (jordanZeroPart ha.isPrimitiveAxis b) (x₂ * y₂)) •
        jordanEtaPart ha.isPrimitiveAxis b -
      (2⁻¹ * (1 - B a b) * B a (x₂ * y₂)) • jordanEtaPart ha.isPrimitiveAxis b =
      (2⁻¹ * B b (x₂ * y₂)) • jordanEtaPart ha.isPrimitiveAxis b -
      (2⁻¹ * B a (x₂ * y₂)) • jordanEtaPart ha.isPrimitiveAxis b) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have hb₂ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have hBb := frobenius_b_half_mul_half hB (b := b) ha hx₂ hy₂
  refine ⟨?_, ?_⟩
  · have hmul := congrArg (· * jordanZeroPart ha.isPrimitiveAxis b)
      (lemmaP1212_part3 hB ha hb hx₂ hy₂)
    simp only [add_mul, smul_mul_assoc, thmSI_part1 hB ha hb hx₂, thmSI_part1 hB ha hb hy₂,
      lemmaQ_part3e hB ha hb, lemmaSSI_part2 hB ha hb hx₂ hy₂, lemmaSSI_part2 hB ha hb hy₂ hx₂,
      thmSI_part1 hB ha hb (half_mul_half_mul_half_mem hB ha hb₂ hy₂ hx₂),
      thmSI_part1 hB ha hb (half_mul_half_mul_half_mem hB ha hb₂ hx₂ hy₂),
      lemmaSSI_part1 hB ha hb hx₂ hy₂, mul_comm y₂ x₂, smul_add, smul_smul] at hmul
    have hmul2 := congrArg ((2 : K) • ·) hmul
    simp only [smul_add, smul_neg, smul_smul, neg_smul, hBb] at hmul2
    set b₀ := jordanZeroPart ha.isPrimitiveAxis b
    set b₂ := jordanEtaPart ha.isPrimitiveAxis b
    have hx_comb : (2 * (2⁻¹ * B a b * B b y₂)) • (x₂ * b₀) +
        (2 * (B b y₂ * (2⁻¹ * (1 - B a b)))) • (x₂ * b₀) = B b y₂ • (x₂ * b₀) := by
      rw [← add_smul]; congr 1; field_simp; ring
    have hy_comb : (2 * (2⁻¹ * B a b * B b x₂)) • (y₂ * b₀) +
        (2 * (B b x₂ * (2⁻¹ * (1 - B a b)))) • (y₂ * b₀) = B b x₂ • (y₂ * b₀) := by
      rw [← add_smul]; congr 1; field_simp; ring
    have ht_comb : ∀ z : A, (2 * (2 * (2⁻¹ * (1 - B a b)))) • z + (2 * B a b) • z =
        (2 : K) • z := fun z ↦ by
      rw [← add_smul]; congr 1; field_simp; ring
    have hb_comb : (2 * (2 * (4⁻¹ * (1 - B a b) * B b₀ (x₂ * y₂)))) • b₂ +
          (2 * (2 * (4⁻¹ * (1 - B a b) * B b₀ (x₂ * y₂)))) • b₂ +
          (2 * ((2 * B a b - 1) * (4⁻¹ * (1 - B a b) * B a (x₂ * y₂)))) • b₂ +
          (2 * ((2 * B a b - 1) * (4⁻¹ * B b₀ (x₂ * y₂)))) • b₂ -
          (2 * ((B a b * B a (x₂ * y₂) + B b₀ (x₂ * y₂)) * (2⁻¹ * (1 - B a b)))) • b₂ =
        (2⁻¹ * B b₀ (x₂ * y₂)) • b₂ - (2⁻¹ * (1 - B a b) * B a (x₂ * y₂)) • b₂ := by
      rw [← add_smul, ← add_smul, ← add_smul, ← sub_smul, ← sub_smul]
      congr 1; field_simp; ring
    rw [smul_add]
    linear_combination (norm := abel)
      hmul2 - hx_comb - hy_comb + ht_comb (((b₂ * y₂) * x₂) * b₀) +
        ht_comb (((b₂ * x₂) * y₂) * b₀) + hb_comb
  · rw [hBb, ← sub_smul, ← sub_smul]
    congr 1; ring

/-- For $x_{1/2}, y_{1/2} \in A_{1/2}(a)$,
$((b_{1/2} y_{1/2})(x_{1/2} b_0)) b_0 = 4^{-1}(1 - B(a, b)) B(b, y_{1/2}) (x_{1/2} b_0)$. -/
theorem lemmaP1212_part5a {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    ((jordanEtaPart ha.isPrimitiveAxis b * y₂) *
        (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) *
      jordanZeroPart ha.isPrimitiveAxis b =
    (4⁻¹ * (1 - B a b) * B b y₂) • (x₂ * jordanZeroPart ha.isPrimitiveAxis b) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h8 : (8 : K) ≠ 0 := eight_ne_zero
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hb₀ : b₀ ∈ eigenspace K a 0 := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hx₂b₀ := half_mul_zero_mem ha hx₂ hb₀
  have h4eq := (lemmaP1212_part4 hB ha hb hx₂b₀ hy₂).1
  have hterm : ((b₂ * (x₂ * b₀)) * y₂) * b₀ =
      (4⁻¹ * (1 - B a b) * B b x₂) • (y₂ * b₀) := by
    rw [lemmaSSI_part9 hB ha hb hx₂ hy₂, add_mul, smul_mul_assoc, smul_mul_assoc,
      thmSI_part1 hB ha hb hy₂, smul_smul, ← add_smul]
    congr 1; field_simp; ring
  rw [thmSI_part1 hB ha hb hx₂, frobenius_b_half_mul_bZero hB ha hb hx₂, hterm,
    lemmaSSI_part4 hB ha hb hx₂, lemmaSSI_part3 hB ha hx₂, smul_add, smul_smul, smul_smul] at h4eq
  have hrhs : (2⁻¹ * (2⁻¹ * (1 - B a b) * B b₀ (x₂ * y₂))) • b₂ -
      (2⁻¹ * (1 - B a b) * (2⁻¹ * B b₀ (x₂ * y₂))) • b₂ = 0 := by
    rw [← sub_smul, show (2⁻¹ * (2⁻¹ * (1 - B a b) * B b₀ (x₂ * y₂)) -
      2⁻¹ * (1 - B a b) * (2⁻¹ * B b₀ (x₂ * y₂)) : K) = 0 by ring, zero_smul]
  have hy_cancel : (2⁻¹ * (1 - B a b) * B b x₂) • (y₂ * b₀) -
      (2 * (4⁻¹ * (1 - B a b) * B b x₂)) • (y₂ * b₀) = 0 := by
    rw [← sub_smul, show (2⁻¹ * (1 - B a b) * B b x₂ -
      2 * (4⁻¹ * (1 - B a b) * B b x₂) : K) = 0 by field_simp; ring, zero_smul]
  rw [hrhs] at h4eq
  have h2eq : (2 : K) • (((b₂ * y₂) * (x₂ * b₀)) * b₀) =
      (B b y₂ * (2⁻¹ * (1 - B a b))) • (x₂ * b₀) := by
    linear_combination (norm := abel) -h4eq + hy_cancel
  have hinv := congrArg ((2⁻¹ : K) • ·) h2eq
  simp only [smul_smul, inv_mul_cancel₀ h2, one_smul] at hinv
  rw [hinv]; congr 1; field_simp; ring

/-- For $x_{1/2}, y_{1/2} \in A_{1/2}(a)$,
$((b_{1/2} y_{1/2})_0 (x_{1/2} b_0)) b_0 = 8^{-1}(1 - B(a, b)) B(b, y_{1/2}) (x_{1/2} b_0)$. -/
theorem lemmaP1212_part5b {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * y₂) *
        (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) *
      jordanZeroPart ha.isPrimitiveAxis b =
    (8⁻¹ * (1 - B a b) * B b y₂) • (x₂ * jordanZeroPart ha.isPrimitiveAxis b) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h8 : (8 : K) ≠ 0 := eight_ne_zero
  have hb₂ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have hx₂b₀ := half_mul_zero_mem ha hx₂ (jordanZeroPart_mem ha.isPrimitiveAxis b)
  rw [jordanZeroPart_half_mul_half_eq_sub hB ha hb₂ hy₂, frobenius_axis_half_mul_half hB hb₂,
    ← frobenius_eq_etaPart_of_mem_half hB ha b hy₂, sub_mul, smul_mul_assoc,
    axis_mul_of_mem_half hx₂b₀, smul_smul, sub_mul, smul_mul_assoc,
    lemmaP1212_part5a hB ha hb hx₂ hy₂, thmSI_part1 hB ha hb hx₂, smul_smul, ← sub_smul]
  congr 1; field_simp; ring

/-- Half-half identity expressing $2 b_{1/2}(x_{1/2}(y_{1/2} b_0))
+ 2 b_{1/2}(y_{1/2}(x_{1/2} b_0))$ after eliminating the $b_0$-multiplied terms. -/
theorem lemmaP1212_part6 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (1 - 2 * B a b) • (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₂)) -
      B a b • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₂ +
        (jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₂) +
      (2⁻¹ * B a b) • (B b y₂ • x₂ + B b x₂ • y₂) +
      (2⁻¹ * B (jordanZeroPart ha.isPrimitiveAxis b) (x₂ * y₂)) •
        jordanEtaPart ha.isPrimitiveAxis b -
      (2⁻¹ * (1 - B a b) * B a (x₂ * y₂)) • jordanEtaPart ha.isPrimitiveAxis b +
      B b (x₂ * y₂) • jordanEtaPart ha.isPrimitiveAxis b =
    (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        (x₂ * (y₂ * jordanZeroPart ha.isPrimitiveAxis b))) +
      (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        (y₂ * (x₂ * jordanZeroPart ha.isPrimitiveAxis b))) := by
  have h3 := lemmaP1212_part3 hB ha hb hx₂ hy₂
  have h4 := (lemmaP1212_part4 hB ha hb hx₂ hy₂).1
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  rw [neg_smul] at h3
  rw [smul_add] at h4
  have hc : (1 - 2 * B a b) • (b₂ * (x₂ * y₂)) = -((2 * B a b - 1) • (b₂ * (x₂ * y₂))) := by
    module
  rw [hc]
  linear_combination (norm := abel) h3 - h4

/-- For $x_{1/2}, y_{1/2} \in A_{1/2}(a)$,
$b_{1/2}((x_{1/2} b_0)(y_{1/2} b_0)) = 4^{-1}(1 - B(a, b)) B(b_0, x_{1/2} y_{1/2}) b_{1/2}$. -/
theorem lemmaP1212_part7a {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    jordanEtaPart ha.isPrimitiveAxis b *
      ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) *
        (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) =
    (4⁻¹ * (1 - B a b) * B (jordanZeroPart ha.isPrimitiveAxis b) (x₂ * y₂)) •
      jordanEtaPart ha.isPrimitiveAxis b := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  have h6 := lemmaP1212_part6 hB ha hb (half_mul_zero_mem ha hx₂ hb₀) (half_mul_zero_mem ha hy₂ hb₀)
  rw [lemmaSSI_part10 hB ha hb hx₂ hy₂, lemmaSSI_part10 hB ha hb hy₂ hx₂,
    frobenius_b_half_mul_bZero hB ha hb hx₂, frobenius_b_half_mul_bZero hB ha hb hy₂,
    lemmaSSI_part6 hB ha hb hx₂, lemmaSSI_part5 hB ha hb hx₂, lemmaSSI_part8 hB ha hb hx₂ hy₂,
    thmSI_part1 hB ha hb hx₂, thmSI_part1 hB ha hb hy₂] at h6
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  simp only [mul_smul_comm, smul_add, smul_smul, mul_comm (y₂ * b₀) (x₂ * b₀)] at h6
  have hcancel1 : -((B a b * (4⁻¹ * (1 - B a b) * B b x₂)) • (y₂ * b₀) +
        (B a b * (4⁻¹ * (1 - B a b) * B b y₂)) • (x₂ * b₀)) +
      ((2⁻¹ * B a b * (2⁻¹ * (1 - B a b) * B b y₂)) • (x₂ * b₀) +
        (2⁻¹ * B a b * (2⁻¹ * (1 - B a b) * B b x₂)) • (y₂ * b₀)) = 0 := by
    have hcx : -(B a b * (4⁻¹ * (1 - B a b) * B b y₂)) +
        2⁻¹ * B a b * (2⁻¹ * (1 - B a b) * B b y₂) = 0 := by field_simp; ring
    have hcy : -(B a b * (4⁻¹ * (1 - B a b) * B b x₂)) +
        2⁻¹ * B a b * (2⁻¹ * (1 - B a b) * B b x₂) = 0 := by field_simp; ring
    have hsum : -((B a b * (4⁻¹ * (1 - B a b) * B b x₂)) • (y₂ * b₀) +
          (B a b * (4⁻¹ * (1 - B a b) * B b y₂)) • (x₂ * b₀)) +
        ((2⁻¹ * B a b * (2⁻¹ * (1 - B a b) * B b y₂)) • (x₂ * b₀) +
          (2⁻¹ * B a b * (2⁻¹ * (1 - B a b) * B b x₂)) • (y₂ * b₀)) =
        (-(B a b * (4⁻¹ * (1 - B a b) * B b y₂)) +
          2⁻¹ * B a b * (2⁻¹ * (1 - B a b) * B b y₂)) • (x₂ * b₀) +
        (-(B a b * (4⁻¹ * (1 - B a b) * B b x₂)) +
          2⁻¹ * B a b * (2⁻¹ * (1 - B a b) * B b x₂)) • (y₂ * b₀) := by module
    rw [hsum, hcx, hcy, zero_smul, zero_smul, add_zero]
  have hcancel2 : (2⁻¹ * (4⁻¹ * (1 - B a b) ^ 2 * B b₀ (x₂ * y₂))) • b₂ -
      (2⁻¹ * (1 - B a b) * (4⁻¹ * (1 - B a b) * B b₀ (x₂ * y₂))) • b₂ = 0 := by
    rw [← sub_smul, show (2⁻¹ * (4⁻¹ * (1 - B a b) ^ 2 * B b₀ (x₂ * y₂)) -
      2⁻¹ * (1 - B a b) * (4⁻¹ * (1 - B a b) * B b₀ (x₂ * y₂)) : K) = 0 by ring, zero_smul]
  have hcomb : (2 * (2⁻¹ * (1 - B a b))) • (b₂ * ((x₂ * b₀) * (y₂ * b₀))) +
      (2 * (2⁻¹ * (1 - B a b))) • (b₂ * ((x₂ * b₀) * (y₂ * b₀))) -
      (1 - 2 * B a b) • (b₂ * ((x₂ * b₀) * (y₂ * b₀))) =
      b₂ * ((x₂ * b₀) * (y₂ * b₀)) := by
    rw [← add_smul, ← sub_smul,
      show (2 * (2⁻¹ * (1 - B a b)) + 2 * (2⁻¹ * (1 - B a b)) - (1 - 2 * B a b) : K) = 1 by
        field_simp; ring, one_smul]
  linear_combination (norm := abel) -h6 + hcancel1 + hcancel2 - hcomb

/-- For $x_{1/2}, y_{1/2} \in A_{1/2}(a)$,
$((x_{1/2} b_0)(y_{1/2} b_0)) b_0 = 4^{-1}(1 - B(a, b)) B(b_0, x_{1/2} y_{1/2}) b_0$. -/
theorem lemmaP1212_part7b {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) *
        (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) *
      jordanZeroPart ha.isPrimitiveAxis b =
    (4⁻¹ * (1 - B a b) * B (jordanZeroPart ha.isPrimitiveAxis b) (x₂ * y₂)) •
      jordanZeroPart ha.isPrimitiveAxis b := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h16 : (16 : K) ≠ 0 := sixteen_ne_zero
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  have h1 := lemmaP1212_part1_zeroPart hB ha hb
    (half_mul_zero_mem ha hx₂ hb₀) (half_mul_zero_mem ha hy₂ hb₀)
  have hprod0 : jordanZeroPart ha.isPrimitiveAxis
      (((x₂ * jordanZeroPart ha.isPrimitiveAxis b) * jordanEtaPart ha.isPrimitiveAxis b) *
        ((y₂ * jordanZeroPart ha.isPrimitiveAxis b) * jordanEtaPart ha.isPrimitiveAxis b)) =
      (16⁻¹ * (1 - B a b) * B b x₂ * B b y₂) • jordanZeroPart ha.isPrimitiveAxis b := by
    rw [thmSI_part5 hB ha hb hx₂, thmSI_part5 hB ha hb hy₂]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ha.mul_self,
      axis_mul_jordanZeroPart, jordanZeroPart_mul_axis, (lemmaQ_part3c hB ha hb).1,
      smul_zero, add_zero, zero_add, jordanZeroPart_add, jordanZeroPart_smul,
      jordanZeroPart_self, jordanZeroPart_jordanZeroPart, smul_smul]
    congr 1; field_simp; ring
  rw [thmSI_part1 hB ha hb hx₂, thmSI_part1 hB ha hb hy₂,
    frobenius_b_half_mul_bZero hB ha hb hx₂, frobenius_b_half_mul_bZero hB ha hb hy₂,
    mul_comm (x₂ * jordanZeroPart ha.isPrimitiveAxis b) (jordanEtaPart ha.isPrimitiveAxis b),
    mul_comm (y₂ * jordanZeroPart ha.isPrimitiveAxis b) (jordanEtaPart ha.isPrimitiveAxis b),
    lemmaP_part5b hB ha hb hx₂, lemmaP_part5b hB ha hb hy₂,
    mul_comm (jordanEtaPart ha.isPrimitiveAxis b) (x₂ * jordanZeroPart ha.isPrimitiveAxis b),
    mul_comm (jordanEtaPart ha.isPrimitiveAxis b) (y₂ * jordanZeroPart ha.isPrimitiveAxis b),
    hprod0, lemmaSSI_part8 hB ha hb hx₂ hy₂] at h1
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  simp only [mul_smul_comm, smul_mul_assoc, jordanZeroPart_smul, smul_smul,
    mul_comm (y₂ * b₀) (x₂ * b₀)] at h1
  have hcomb1 : ((2 * B a b - 1) * (2⁻¹ * (1 - B a b))) •
        jordanZeroPart ha.isPrimitiveAxis ((x₂ * b₀) * (y₂ * b₀)) +
      ((2 * B a b - 1) * (2⁻¹ * (1 - B a b))) •
        jordanZeroPart ha.isPrimitiveAxis ((x₂ * b₀) * (y₂ * b₀)) =
      (B a b * (1 - B a b)) • jordanZeroPart ha.isPrimitiveAxis ((x₂ * b₀) * (y₂ * b₀)) -
      (4 * (2⁻¹ * (1 - B a b) * (2⁻¹ * (1 - B a b)))) •
        jordanZeroPart ha.isPrimitiveAxis ((x₂ * b₀) * (y₂ * b₀)) := by
    rw [← add_smul, ← sub_smul]; congr 1; field_simp; ring
  have hcomb2 : -(2⁻¹ * (1 - B a b) * B b y₂ * (4⁻¹ * B b x₂)) • b₀ -
      (2⁻¹ * (1 - B a b) * B b x₂ * (4⁻¹ * B b y₂)) • b₀ =
      -(4 * (16⁻¹ * (1 - B a b) * B b x₂ * B b y₂)) • b₀ := by
    rw [← sub_smul]; congr 1; field_simp; ring
  rw [neg_smul, neg_smul] at hcomb2
  linear_combination (norm := abel) h1 - hcomb1 - hcomb2

/-- Under $B(a, b) \ne 0$, for all $x_{1/2}, y_{1/2} \in A_{1/2}(a)$,
$b_{1/2}(y_{1/2}(x_{1/2} b_0)) + (b_{1/2} y_{1/2})(x_{1/2} b_0)
  = 2^{-1} B(b, y_{1/2})(x_{1/2} b_0) - 4^{-1} B(b, x_{1/2})(y_{1/2} b_0)
  + 8^{-1}(1 - B(a, b)) B(b, x_{1/2}) y_{1/2} + 2^{-1} B(b_0, x_{1/2} y_{1/2}) b_{1/2}$. -/
theorem lemmaP1212_part8 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹)
    (hab : B a b ≠ 0) :
    jordanEtaPart ha.isPrimitiveAxis b * (y₂ * (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (jordanEtaPart ha.isPrimitiveAxis b * y₂) * (x₂ * jordanZeroPart ha.isPrimitiveAxis b) =
    (2⁻¹ * B b y₂) • (x₂ * jordanZeroPart ha.isPrimitiveAxis b) -
      (4⁻¹ * B b x₂) • (y₂ * jordanZeroPart ha.isPrimitiveAxis b) +
      (8⁻¹ * (1 - B a b) * B b x₂) • y₂ +
      (2⁻¹ * B (jordanZeroPart ha.isPrimitiveAxis b) (x₂ * y₂)) •
        jordanEtaPart ha.isPrimitiveAxis b := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h8 : (8 : K) ≠ 0 := eight_ne_zero
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hb₀ : b₀ ∈ eigenspace K a 0 := jordanZeroPart_mem ha.isPrimitiveAxis b
  have h6 := lemmaP1212_part6 hB ha hb (half_mul_zero_mem ha hx₂ hb₀) hy₂
  rw [lemmaSSI_part9 hB ha hb hx₂ hy₂, frobenius_b_half_mul_bZero hB ha hb hx₂,
    lemmaSSI_part4 hB ha hb hx₂, lemmaSSI_part3 hB ha hx₂, lemmaSSI_part7 hB ha hb hx₂ hy₂,
    lemmaP1212_part7a hB ha hb hx₂ hy₂, thmSI_part1 hB ha hb hx₂] at h6
  simp only [mul_smul_comm, smul_add, smul_smul, mul_comm (x₂ * b₀) y₂] at h6
  have hc_main : (2 * (2⁻¹ * (1 - B a b))) • (b₂ * (y₂ * (x₂ * b₀))) -
      (1 - 2 * B a b) • (b₂ * (y₂ * (x₂ * b₀))) =
      B a b • (b₂ * (y₂ * (x₂ * b₀))) := by
    rw [← sub_smul]; congr 1; field_simp; ring
  have hc_y : (2⁻¹ * B a b * (2⁻¹ * (1 - B a b) * B b x₂)) • y₂ -
      (B a b * (8⁻¹ * (1 - B a b) * B b x₂)) • y₂ =
      (B a b * (8⁻¹ * (1 - B a b) * B b x₂)) • y₂ := by
    rw [← sub_smul]; congr 1; field_simp; ring
  have hc_b₂ : (2⁻¹ * (2⁻¹ * (1 - B a b) * B b₀ (x₂ * y₂))) • b₂ -
      (2⁻¹ * (1 - B a b) * (2⁻¹ * B b₀ (x₂ * y₂))) • b₂ +
      (2⁻¹ * B b₀ (x₂ * y₂)) • b₂ -
      (2 * (4⁻¹ * (1 - B a b) * B b₀ (x₂ * y₂))) • b₂ =
      (B a b * (2⁻¹ * B b₀ (x₂ * y₂))) • b₂ := by
    rw [← sub_smul, ← add_smul, ← sub_smul]; congr 1; field_simp; ring
  have hc_x : (2⁻¹ * B a b * B b y₂) • (x₂ * b₀) = (B a b * (2⁻¹ * B b y₂)) • (x₂ * b₀) := by
    congr 1; ring
  have hscaled : B a b • (b₂ * (y₂ * (x₂ * b₀)) + (b₂ * y₂) * (x₂ * b₀)) =
      B a b • ((2⁻¹ * B b y₂) • (x₂ * b₀) - (4⁻¹ * B b x₂) • (y₂ * b₀) +
        (8⁻¹ * (1 - B a b) * B b x₂) • y₂ + (2⁻¹ * B b₀ (x₂ * y₂)) • b₂) := by
    simp only [smul_add, smul_sub, smul_smul]
    linear_combination (norm := abel) -h6 - hc_main + hc_y + hc_b₂ + hc_x
  simpa only [smul_smul, inv_mul_cancel₀ hab, one_smul] using
    congrArg ((B a b)⁻¹ • ·) hscaled

end LemmaP1212

/-! ### 3. Seress half-half identities (parts 7–8, assuming $B(a, b) \ne 1$) -/

section Lemma1212PartB

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

/-- Under $B(a, b) \ne 1$, for all $x_{1/2}, y_{1/2} \in A_{1/2}(a)$,
$((b_{1/2} x_{1/2}) y_{1/2}) b_0 + ((b_{1/2} y_{1/2}) x_{1/2}) b_0
  = 2^{-1}(B(b, y_{1/2}) x_{1/2} b_0 + B(b, x_{1/2}) y_{1/2} b_0)
  + 4^{-1}(1 - B(a, b)) B(a, x_{1/2} y_{1/2}) b_{1/2} - 4^{-1} B(b_0, x_{1/2} y_{1/2}) b_{1/2}$. -/
theorem lemma1212_part7 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹)
    (hab : B a b ≠ 1) :
    ((jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₂) * jordanZeroPart ha.isPrimitiveAxis b +
      ((jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₂) * jordanZeroPart ha.isPrimitiveAxis b =
    (2⁻¹ : K) • (B b y₂ • (x₂ * jordanZeroPart ha.isPrimitiveAxis b) +
        B b x₂ • (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (4⁻¹ * (1 - B a b) * B a (x₂ * y₂)) • jordanEtaPart ha.isPrimitiveAxis b -
      (4⁻¹ * B (jordanZeroPart ha.isPrimitiveAxis b) (x₂ * y₂)) •
        jordanEtaPart ha.isPrimitiveAxis b := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h1ab : (1 - B a b : K) ≠ 0 := sub_ne_zero.mpr hab.symm
  have hb₂ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have hmul := congrArg (· * jordanZeroPart ha.isPrimitiveAxis b) (lemma1212_part2 hB ha hb hx₂ hy₂)
  simp only [add_mul, smul_mul_assoc, lemmaP1212_part5a hB ha hb hx₂ hy₂,
    lemmaP1212_part5a hB ha hb hy₂ hx₂, lemmaSSI_part2 hB ha hb hx₂ hy₂,
    thmSI_part1 hB ha hb (half_mul_half_mul_half_mem hB ha hb₂ hy₂ hx₂), smul_smul] at hmul
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hscaled : (1 - B a b) • (((b₂ * x₂) * y₂) * b₀ + ((b₂ * y₂) * x₂) * b₀) =
      (1 - B a b) • ((b₂ * (x₂ * y₂)) * b₀ +
        (2⁻¹ : K) • (B b y₂ • (x₂ * b₀) + B b x₂ • (y₂ * b₀)) -
        (2⁻¹ * B b₀ (x₂ * y₂)) • b₂) := by
    simp only [smul_add, smul_sub, smul_smul]
    have hc1 : (2 * (4⁻¹ * (1 - B a b) * B b y₂) : K) = (1 - B a b) * (2⁻¹ * B b y₂) := by
      field_simp; ring
    have hc2 : (2 * (4⁻¹ * (1 - B a b) * B b x₂) : K) = (1 - B a b) * (2⁻¹ * B b x₂) := by
      field_simp; ring
    have hc3 : (2 * (4⁻¹ * (1 - B a b) * B b₀ (x₂ * y₂)) : K) =
        (1 - B a b) * (2⁻¹ * B b₀ (x₂ * y₂)) := by field_simp; ring
    have hc4 : (2 * (2⁻¹ * (1 - B a b)) : K) = 1 - B a b := by field_simp
    rw [hc1, hc2, hc3, hc4] at hmul
    linear_combination (norm := abel) -hmul
  have hdiv := congrArg ((1 - B a b)⁻¹ • ·) hscaled
  simp only [smul_smul, inv_mul_cancel₀ h1ab, one_smul] at hdiv
  rw [hdiv, lemmaSSI_part1 hB ha hb hx₂ hy₂]
  have hcb : (4⁻¹ * B b₀ (x₂ * y₂)) • b₂ - (2⁻¹ * B b₀ (x₂ * y₂)) • b₂ =
      -((4⁻¹ * B b₀ (x₂ * y₂)) • b₂) := by
    rw [← sub_smul, ← neg_smul]; congr 1; field_simp; ring
  linear_combination (norm := abel) hcb

/-- Under $B(a, b) \ne 1$, for all $x_{1/2}, y_{1/2} \in A_{1/2}(a)$,
$b_{1/2}((x_{1/2} b_0) y_{1/2}) + (b_{1/2} y_{1/2})(x_{1/2} b_0)
  = 2^{-1} B(b, y_{1/2})(x_{1/2} b_0) - 4^{-1} B(b, x_{1/2})(y_{1/2} b_0)
  + 8^{-1}(1 - B(a, b)) B(b, x_{1/2}) y_{1/2} + 2^{-1} B(b_0, x_{1/2} y_{1/2}) b_{1/2}$. -/
theorem lemma1212_part8 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹)
    (hab : B a b ≠ 1) :
    jordanEtaPart ha.isPrimitiveAxis b * ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) * y₂) +
      (jordanEtaPart ha.isPrimitiveAxis b * y₂) * (x₂ * jordanZeroPart ha.isPrimitiveAxis b) =
    (2⁻¹ * B b y₂) • (x₂ * jordanZeroPart ha.isPrimitiveAxis b) -
      (4⁻¹ * B b x₂) • (y₂ * jordanZeroPart ha.isPrimitiveAxis b) +
      (8⁻¹ * (1 - B a b) * B b x₂) • y₂ +
      (2⁻¹ * B (jordanZeroPart ha.isPrimitiveAxis b) (x₂ * y₂)) •
        jordanEtaPart ha.isPrimitiveAxis b := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h8 : (8 : K) ≠ 0 := eight_ne_zero
  have h1ab : (1 - B a b : K) ≠ 0 := sub_ne_zero.mpr hab.symm
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hb₀ : b₀ ∈ eigenspace K a 0 := jordanZeroPart_mem ha.isPrimitiveAxis b
  have h2eq := lemma1212_part2 hB ha hb (half_mul_zero_mem ha hx₂ hb₀) hy₂
  rw [thmSI_part1 hB ha hb hx₂, lemmaSSI_part10 hB ha hb hx₂ hy₂,
    lemmaSSI_part9 hB ha hb hx₂ hy₂, lemmaP1212_part7a hB ha hb hx₂ hy₂,
    lemmaP1212_part5a hB ha hb hx₂ hy₂] at h2eq
  simp only [mul_smul_comm, smul_add, smul_smul] at h2eq
  have hscaled : (1 - B a b) • (b₂ * ((x₂ * b₀) * y₂) + (b₂ * y₂) * (x₂ * b₀)) =
      (1 - B a b) • ((2⁻¹ * B b y₂) • (x₂ * b₀) - (4⁻¹ * B b x₂) • (y₂ * b₀) +
        (8⁻¹ * (1 - B a b) * B b x₂) • y₂ + (2⁻¹ * B b₀ (x₂ * y₂)) • b₂) := by
    simp only [smul_add, smul_sub, smul_smul]
    have hc1 : (2 * (2⁻¹ * (1 - B a b)) : K) = 1 - B a b := by field_simp
    have hc2 : ((1 - B a b) * (4⁻¹ * B b x₂) - 2 * (4⁻¹ * (1 - B a b) * B b x₂) : K) =
        -((1 - B a b) * (4⁻¹ * B b x₂)) := by field_simp; ring
    have hc3 : (2 * (4⁻¹ * (1 - B a b) * B b₀ (x₂ * y₂)) : K) =
        (1 - B a b) * (2⁻¹ * B b₀ (x₂ * y₂)) := by field_simp; ring
    have hc4 : (2 * (4⁻¹ * (1 - B a b) * B b y₂) : K) =
        (1 - B a b) * (2⁻¹ * B b y₂) := by field_simp; ring
    have hyb : ((1 - B a b) * (4⁻¹ * B b x₂)) • (y₂ * b₀) -
        (2 * (4⁻¹ * (1 - B a b) * B b x₂)) • (y₂ * b₀) =
        -(((1 - B a b) * (4⁻¹ * B b x₂)) • (y₂ * b₀)) := by
      rw [← sub_smul, hc2, neg_smul]
    rw [hc1, hc3, hc4] at h2eq
    linear_combination (norm := abel) h2eq + hyb
  simpa only [smul_smul, inv_mul_cancel₀ h1ab, one_smul] using
    congrArg ((1 - B a b)⁻¹ • ·) hscaled

end Lemma1212PartB

end Papers.arxiv_2506_11303
