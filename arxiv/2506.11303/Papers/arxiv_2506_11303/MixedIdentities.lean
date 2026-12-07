module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoav Segev, "Two axes in non-associative
   algebras with a Frobenius form", arXiv:2506.11303v6, https://arxiv.org/abs/2506.11303v6.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11303.IdentitiesQAndP

import Mathlib.Tactic.LinearCombination

/-!
# Mixed Two-Axis Identities from Seress's Lemma, $P_b$, and Summary Identities

Mixed Peirce-component identities for a pair of primitive axes `a` and `b` of Jordan type $1/2$
in a commutative nonassociative algebra equipped with a Frobenius bilinear form over a field of
characteristic $\ne 2$, proved under standard Lean axioms. This module formalizes Section 4
(Part 2) of Yoav Segev, *Two axes in non-associative algebras with a Frobenius form*
(`arXiv:2506.11303v6`, `Yoav261final.tex`, https://arxiv.org/abs/2506.11303v6).

## Main declarations

- Lemma 4.3: `lemma120_part1`, `lemma120_part2`, `lemma120_part3`
- Lemma 4.4: `lemma012_part1`, `lemma012_part2`, `lemma012_part3`
- Lemma 4.10: `lemmaP00_part1`, `lemmaP00_part2`, `lemmaP00_part3`, `lemmaP00_part4`
- Lemma 4.11: `lemmaP120_part1`, `lemmaP120_part2`
- Lemma 4.12: `lemmaSSI_part1`, `lemmaSSI_part2`, `lemmaSSI_part3`,
  `lemmaSSI_part4`, `lemmaSSI_part5`, `lemmaSSI_part6`, `lemmaSSI_part7`, `lemmaSSI_part8`,
  `lemmaSSI_part9`, `lemmaSSI_part10`

## Source correspondence

- `Yoav261final.tex`:
  - Section 4, Lemma 4.3 (lines 1968–2064)
  - Section 4, Lemma 4.4 (lines 2168–2282)
  - Section 4, Lemma 4.10 (lines 2836–3301)
  - Section 4, Lemma 4.11 (lines 3343–3728)
  - Section 4, Lemma 4.12 (lines 3731–3783)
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

private lemma b_mul_mem_zero {K A : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B) {a b x₀ : A}
    (ha : IsJordanHalfAxis B a) (hx₀ : x₀ ∈ eigenspace K a 0) :
    b * x₀ = jordanZeroPart ha.isPrimitiveAxis b * x₀ +
      jordanEtaPart ha.isPrimitiveAxis b * x₀ := by
  have := isScalarTower_of_comm (R := K) (M := A)
  nth_rw 1 [eq_frobenius_add_jordanParts hB ha b]
  simp [add_mul, smul_mul_assoc, axis_mul_of_mem_zero hx₀]

private lemma b_mul_mem_half {K A : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B) {a b x₂ : A}
    (ha : IsJordanHalfAxis B a) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    b * x₂ = (2⁻¹ * B a b) • x₂ + jordanZeroPart ha.isPrimitiveAxis b * x₂ +
      jordanEtaPart ha.isPrimitiveAxis b * x₂ := by
  have := isScalarTower_of_comm (R := K) (M := A)
  nth_rw 1 [eq_frobenius_add_jordanParts hB ha b]
  simp only [add_mul, smul_mul_assoc, axis_mul_of_mem_half hx₂, smul_smul, mul_comm (B a b)]

/-! ### 1. Mixed Seress identities for $x_{1/2} \in A_{1/2}(a)$ and $y_0 \in A_0(a)$ -/

section Lemma120

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

/-- Master Seress expansion specialized to $x_{1/2} \in A_{1/2}(a)$ and $y_0 \in A_0(a)$. -/
theorem lemma120_part1 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    (x₂ * y₀) * jordanZeroPart ha.isPrimitiveAxis b +
      jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₀) -
      (2 : K) • ((x₂ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) *
          jordanZeroPart ha.isPrimitiveAxis b +
        jordanEtaPart ha.isPrimitiveAxis b *
          (x₂ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) +
        B a b • (a * ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂)) +
        (x₂ * (jordanEtaPart ha.isPrimitiveAxis b * y₀)) *
          jordanZeroPart ha.isPrimitiveAxis b +
        jordanEtaPart ha.isPrimitiveAxis b *
          (x₂ * (jordanEtaPart ha.isPrimitiveAxis b * y₀))) =
    (x₂ * jordanZeroPart ha.isPrimitiveAxis b) * y₀ +
      (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀ -
      B a b • (x₂ * (jordanEtaPart ha.isPrimitiveAxis b * y₀)) -
      (2 : K) • ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) *
          (y₀ * jordanZeroPart ha.isPrimitiveAxis b) +
        (x₂ * jordanZeroPart ha.isPrimitiveAxis b) *
          (jordanEtaPart ha.isPrimitiveAxis b * y₀)) -
      (2 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) *
          (y₀ * jordanZeroPart ha.isPrimitiveAxis b) +
        (jordanEtaPart ha.isPrimitiveAxis b * x₂) *
          (jordanEtaPart ha.isPrimitiveAxis b * y₀)) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hp := lemmaP_part2 hB ha hb x₂ y₀
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hb₀ : b₀ ∈ eigenspace K a 0 := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hax₂y₀ : a * (x₂ * y₀) = (2⁻¹ : K) • (x₂ * y₀) :=
    axis_mul_of_mem_half (half_mul_zero_mem ha hx₂ hy₀)
  have hab₀y₀x₂ : a * ((b₀ * y₀) * x₂) = (2⁻¹ : K) • ((b₀ * y₀) * x₂) :=
    axis_mul_of_mem_half (zero_mul_half_mem ha (zero_mul_zero_mem ha hb₀ hy₀) hx₂)
  simp only [axis_mul_of_mem_half hx₂, axis_mul_of_mem_zero hy₀, hax₂y₀, hab₀y₀x₂,
    zero_mul, mul_zero, smul_mul_assoc, smul_zero, add_zero, zero_add, sub_zero] at hp
  simp only [smul_add, smul_smul, ← mul_assoc,
    show (2 : K) * B a b * 2⁻¹ = B a b by field_simp,
    mul_comm b₀ (x₂ * y₀), mul_comm b₀ x₂, mul_comm b₀ y₀, mul_comm (y₀ * b₀) x₂,
    mul_comm b₀ (x₂ * (y₀ * b₀)), mul_comm (b₂ * y₀) x₂,
    mul_comm b₀ (x₂ * (b₂ * y₀))] at hp
  simp only [smul_add, smul_smul, mul_comm (b₂ * y₀) x₂]
  linear_combination (norm := abel) hp

/-- The $1/2$-component of the Seress expansion for $x_{1/2} \in A_{1/2}(a)$ and
$y_0 \in A_0(a)$. -/
theorem lemma120_part2 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    (x₂ * y₀) * jordanZeroPart ha.isPrimitiveAxis b -
      (2 : K) • ((x₂ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) *
        jordanZeroPart ha.isPrimitiveAxis b) -
      (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        (x₂ * (jordanEtaPart ha.isPrimitiveAxis b * y₀))) =
    (x₂ * jordanZeroPart ha.isPrimitiveAxis b) * y₀ -
      (2 : K) • ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) *
        (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) -
      (2 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) *
        (jordanEtaPart ha.isPrimitiveAxis b * y₀)) := by
  have hp := congrArg (jordanEtaPart ha.isPrimitiveAxis) (lemma120_part1 hB ha hb hx₂ hy₀)
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hb₀ : b₀ ∈ eigenspace K a 0 := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ : b₂ ∈ eigenspace K a 2⁻¹ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have hx₂y₀ := half_mul_zero_mem ha hx₂ hy₀
  have hy₀b₀ := zero_mul_zero_mem ha hy₀ hb₀
  have hx₂b₀ := half_mul_zero_mem ha hx₂ hb₀
  have hb₂y₀ := half_mul_zero_mem ha hb₂ hy₀
  have hx₂_y₀b₀ := half_mul_zero_mem ha hx₂ hy₀b₀
  have hb₂_in : b₂ * (x₂ * (b₂ * y₀)) ∈ eigenspace K a 2⁻¹ :=
    mul_comm b₂ _ ▸ half_mul_half_mul_half_mem hB ha hx₂ hb₂y₀ hb₂
  simp only [jordanEtaPart_sub, jordanEtaPart_add, jordanEtaPart_smul, jordanEtaPart_axis_mul,
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_zero_mem ha hx₂y₀ hb₀),
    jordanEtaPart_half_mul_half ha hb₂ hx₂y₀,
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_zero_mem ha hx₂_y₀b₀ hb₀),
    jordanEtaPart_half_mul_half ha hb₂ hx₂_y₀b₀,
    jordanEtaPart_half_mul_half ha hb₂y₀ hx₂,
    jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis
      (half_mul_half_mul_zero_mem ha hx₂ hb₂y₀ hb₀),
    jordanEtaPart_eq_self_of_mem_half ha hb₂_in,
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_zero_mem ha hx₂b₀ hy₀),
    jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis
      (half_mul_half_mul_zero_mem ha hb₂ hx₂ hy₀),
    jordanEtaPart_half_mul_half ha hx₂ hb₂y₀,
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_zero_mem ha hx₂b₀ hy₀b₀),
    jordanEtaPart_half_mul_half ha hx₂b₀ hb₂y₀,
    jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis
      (half_mul_half_mul_zero_mem ha hb₂ hx₂ hy₀b₀),
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_half_mul_half_mem hB ha hb₂ hx₂ hb₂y₀),
    smul_zero, add_zero, zero_add, sub_zero] at hp
  simp only [smul_add] at hp
  linear_combination (norm := abel) hp

/-- The $1 + 0$-component of the Seress expansion for $x_{1/2} \in A_{1/2}(a)$ and
$y_0 \in A_0(a)$. -/
theorem lemma120_part3 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₀) +
      B a b • ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) -
      (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀ +
      (2 : K) • ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) *
        (jordanEtaPart ha.isPrimitiveAxis b * y₀)) +
      (2 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) *
        (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) -
      (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        (x₂ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b))) -
      (2 * B a b) • (a * (x₂ * (jordanEtaPart ha.isPrimitiveAxis b * y₀))) -
      (2 : K) • (((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) *
        jordanZeroPart ha.isPrimitiveAxis b) = 0 := by
  have h1 := lemma120_part1 hB ha hb hx₂ hy₀
  have h2 := lemma120_part2 hB ha hb hx₂ hy₀
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  simp only [smul_add, smul_smul, mul_comm (b₂ * y₀) x₂] at h1 ⊢
  linear_combination (norm := abel) h1 - h2

end Lemma120

/-! ### 2. Mixed Seress identities for $x_0 \in A_0(a)$ and $y_{1/2} \in A_{1/2}(a)$ -/

section Lemma012

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

/-- Master Seress expansion specialized to $x_0 \in A_0(a)$ and $y_{1/2} \in A_{1/2}(a)$. -/
theorem lemma012_part1 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (2⁻¹ * B a b * (1 - B a b)) • (y₂ * x₀) +
      (1 - B a b) • ((y₂ * x₀) * jordanZeroPart ha.isPrimitiveAxis b) +
      (1 - B a b) • (jordanEtaPart ha.isPrimitiveAxis b * (y₂ * x₀)) -
      B a b • ((y₂ * jordanZeroPart ha.isPrimitiveAxis b) * x₀) -
      (2 : K) • (((y₂ * jordanZeroPart ha.isPrimitiveAxis b) * x₀) *
        jordanZeroPart ha.isPrimitiveAxis b) -
      (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        ((y₂ * jordanZeroPart ha.isPrimitiveAxis b) * x₀)) -
      (2 : K) • (((jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₀) *
        jordanZeroPart ha.isPrimitiveAxis b) -
      (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        ((jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₀)) =
    (1 - B a b) • (y₂ * (x₀ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (1 - B a b) • (y₂ * (jordanEtaPart ha.isPrimitiveAxis b * x₀)) -
      (2 : K) • ((y₂ * jordanZeroPart ha.isPrimitiveAxis b) *
        (jordanZeroPart ha.isPrimitiveAxis b * x₀)) -
      (2 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * y₂) *
        (jordanZeroPart ha.isPrimitiveAxis b * x₀)) -
      (2 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₀) *
        (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) -
      (2 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₀) *
        (jordanEtaPart ha.isPrimitiveAxis b * y₂)) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hp := lemmaP_part2 hB ha hb x₀ y₂
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hb₀ : b₀ ∈ eigenspace K a 0 := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ : b₂ ∈ eigenspace K a 2⁻¹ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have hax₀y₂ : a * (x₀ * y₂) = (2⁻¹ : K) • (x₀ * y₂) :=
    axis_mul_of_mem_half (zero_mul_half_mem ha hx₀ hy₂)
  have hab₀y₂x₀ : a * ((b₀ * y₂) * x₀) = (2⁻¹ : K) • ((b₀ * y₂) * x₀) :=
    axis_mul_of_mem_half (half_mul_zero_mem ha (zero_mul_half_mem ha hb₀ hy₂) hx₀)
  have hab₂y₂x₀ : a * ((b₂ * y₂) * x₀) = 0 :=
    axis_mul_of_mem_zero (half_mul_half_mul_zero_mem ha hb₂ hy₂ hx₀)
  simp only [axis_mul_of_mem_zero hx₀, axis_mul_of_mem_half hy₂, hax₀y₂, hab₀y₂x₀, hab₂y₂x₀,
    zero_mul, smul_mul_assoc, mul_smul_comm, smul_zero, add_zero, zero_add, sub_zero] at hp
  simp only [smul_add, smul_smul, ← mul_assoc,
    show (2 : K) * B a b * 2⁻¹ = B a b by field_simp,
    show B a b * (1 - B a b) * 2⁻¹ = 2⁻¹ * B a b * (1 - B a b) by ring,
    mul_comm x₀ y₂, mul_comm b₀ (y₂ * x₀), mul_comm b₀ y₂, mul_comm b₀ ((y₂ * b₀) * x₀),
    mul_comm b₀ ((b₂ * y₂) * x₀), mul_comm (b₀ * x₀) y₂, mul_comm (b₂ * x₀) y₂,
    mul_comm (b₀ * x₀) (y₂ * b₀), mul_comm (b₀ * x₀) (b₂ * y₂)] at hp
  simp only [sub_smul, one_smul, mul_comm x₀ b₀]
  linear_combination (norm := abel) hp

/-- The $1/2$-component of the Seress expansion for $x_0 \in A_0(a)$ and
$y_{1/2} \in A_{1/2}(a)$. -/
theorem lemma012_part2 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (2⁻¹ * B a b * (1 - B a b)) • (y₂ * x₀) +
      (1 - B a b) • ((y₂ * x₀) * jordanZeroPart ha.isPrimitiveAxis b) -
      B a b • ((y₂ * jordanZeroPart ha.isPrimitiveAxis b) * x₀) -
      (2 : K) • (((y₂ * jordanZeroPart ha.isPrimitiveAxis b) * x₀) *
        jordanZeroPart ha.isPrimitiveAxis b) -
      (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        ((jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₀)) =
    (1 - B a b) • (y₂ * (x₀ * jordanZeroPart ha.isPrimitiveAxis b)) -
      (2 : K) • ((y₂ * jordanZeroPart ha.isPrimitiveAxis b) *
        (jordanZeroPart ha.isPrimitiveAxis b * x₀)) -
      (2 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₀) *
        (jordanEtaPart ha.isPrimitiveAxis b * y₂)) := by
  have hp := congrArg (jordanEtaPart ha.isPrimitiveAxis) (lemma012_part1 hB ha hb hx₀ hy₂)
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hb₀ : b₀ ∈ eigenspace K a 0 := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ : b₂ ∈ eigenspace K a 2⁻¹ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have hy₂x₀ := half_mul_zero_mem ha hy₂ hx₀
  have hy₂b₀ := half_mul_zero_mem ha hy₂ hb₀
  have hy₂b₀x₀ := half_mul_zero_mem ha hy₂b₀ hx₀
  have hx₀b₀ := zero_mul_zero_mem ha hx₀ hb₀
  have hb₀x₀ := zero_mul_zero_mem ha hb₀ hx₀
  have hb₂x₀ := half_mul_zero_mem ha hb₂ hx₀
  have hb₂y₂x₀ := half_mul_half_mul_zero_mem ha hb₂ hy₂ hx₀
  simp only [jordanEtaPart_sub, jordanEtaPart_add, jordanEtaPart_smul,
    jordanEtaPart_eq_self_of_mem_half ha hy₂x₀,
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_zero_mem ha hy₂x₀ hb₀),
    jordanEtaPart_half_mul_half ha hb₂ hy₂x₀,
    jordanEtaPart_eq_self_of_mem_half ha hy₂b₀x₀,
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_zero_mem ha hy₂b₀x₀ hb₀),
    jordanEtaPart_half_mul_half ha hb₂ hy₂b₀x₀,
    jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis (zero_mul_zero_mem ha hb₂y₂x₀ hb₀),
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_zero_mem ha hb₂ hb₂y₂x₀),
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_zero_mem ha hy₂ hx₀b₀),
    jordanEtaPart_half_mul_half ha hy₂ hb₂x₀,
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_zero_mem ha hy₂b₀ hb₀x₀),
    jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis
      (half_mul_half_mul_zero_mem ha hb₂ hy₂ hb₀x₀),
    jordanEtaPart_half_mul_half ha hb₂x₀ hy₂b₀,
    jordanEtaPart_eq_self_of_mem_half ha
      (mul_comm (b₂ * x₀) _ ▸ half_mul_half_mul_half_mem hB ha hb₂ hy₂ hb₂x₀),
    smul_zero, add_zero, sub_zero] at hp
  exact hp

/-- The $1 + 0$-component of the Seress expansion for $x_0 \in A_0(a)$ and
$y_{1/2} \in A_{1/2}(a)$. -/
theorem lemma012_part3 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (1 - B a b) • (jordanEtaPart ha.isPrimitiveAxis b * (y₂ * x₀)) -
      (1 - B a b) • ((jordanEtaPart ha.isPrimitiveAxis b * x₀) * y₂) +
      (2 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₀) *
        (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (2 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * y₂) *
        (x₀ * jordanZeroPart ha.isPrimitiveAxis b)) -
      (2 : K) • (((jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₀) *
        jordanZeroPart ha.isPrimitiveAxis b) -
      (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        ((y₂ * jordanZeroPart ha.isPrimitiveAxis b) * x₀)) = 0 := by
  have h1 := lemma012_part1 hB ha hb hx₀ hy₂
  have h2 := lemma012_part2 hB ha hb hx₀ hy₂
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  rw [mul_comm y₂ (b₂ * x₀)] at h1
  rw [mul_comm b₀ x₀] at h1 h2
  linear_combination (norm := abel) h1 - h2

end Lemma012

/-! ### 3. Identities from $P_b(x_0, y_0) = 0$ for $x_0, y_0 \in A_0(a)$ -/

section LemmaP00

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

private lemma lemmaP00_full {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) (hy₀ : y₀ ∈ eigenspace K a 0) :
    ((4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * y₀) *
        (x₀ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₀) *
        (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) -
      (jordanEtaPart ha.isPrimitiveAxis b * x₀) * y₀ -
      (jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₀ -
      B b y₀ • (jordanEtaPart ha.isPrimitiveAxis b * x₀) -
      B b x₀ • (jordanEtaPart ha.isPrimitiveAxis b * y₀) -
      B b (x₀ * y₀) • jordanEtaPart ha.isPrimitiveAxis b +
      jordanEtaPart ha.isPrimitiveAxis b * (x₀ * y₀)) +
    ((4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₀) *
        (jordanEtaPart ha.isPrimitiveAxis b * y₀)) +
      (4 : K) • ((x₀ * jordanZeroPart ha.isPrimitiveAxis b) *
        (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) -
      y₀ * (x₀ * jordanZeroPart ha.isPrimitiveAxis b) -
      x₀ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b) +
      (x₀ * y₀) * jordanZeroPart ha.isPrimitiveAxis b -
      (B b y₀ • (x₀ * jordanZeroPart ha.isPrimitiveAxis b) +
        B b x₀ • (y₀ * jordanZeroPart ha.isPrimitiveAxis b) +
        B b (x₀ * y₀) • jordanZeroPart ha.isPrimitiveAxis b +
        (B b (x₀ * y₀) * B a b) • a)) = 0 := by
  have hp := lemmaP1_part1 hB hb x₀ y₀
  have hBb : B b (x₀ * y₀) • b =
      B b (x₀ * y₀) • (B a b • a + jordanZeroPart ha.isPrimitiveAxis b +
        jordanEtaPart ha.isPrimitiveAxis b) :=
    congrArg (B b (x₀ * y₀) • ·) (eq_frobenius_add_jordanParts hB ha b)
  rw [b_mul_mem_zero hB ha hx₀, b_mul_mem_zero hB ha hy₀,
    b_mul_mem_zero hB ha (zero_mul_zero_mem ha hx₀ hy₀), hBb] at hp
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  simp only [add_mul, mul_add, smul_add, smul_smul,
    mul_comm b₀ x₀, mul_comm b₀ y₀, mul_comm b₀ (x₀ * y₀),
    mul_comm (x₀ * b₀) (b₂ * y₀), mul_comm (x₀ * b₀) y₀, mul_comm (y₀ * b₀) x₀] at hp
  linear_combination (norm := abel) hp

/-- The $1/2$-component of $P_b(x_0, y_0) = 0$ for $x_0, y_0 \in A_0(a)$. -/
theorem lemmaP00_part1 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) (hy₀ : y₀ ∈ eigenspace K a 0) :
    (0 : A) =
      (4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * y₀) *
        (x₀ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₀) *
        (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) -
      (jordanEtaPart ha.isPrimitiveAxis b * x₀) * y₀ -
      (jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₀ -
      B b y₀ • (jordanEtaPart ha.isPrimitiveAxis b * x₀) -
      B b x₀ • (jordanEtaPart ha.isPrimitiveAxis b * y₀) -
      B b (x₀ * y₀) • jordanEtaPart ha.isPrimitiveAxis b +
      jordanEtaPart ha.isPrimitiveAxis b * (x₀ * y₀) := by
  have hfull := congrArg (jordanEtaPart ha.isPrimitiveAxis) (lemmaP00_full hB ha hb hx₀ hy₀)
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hb₀ : b₀ ∈ eigenspace K a 0 := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ : b₂ ∈ eigenspace K a 2⁻¹ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have hx₀b₀ := zero_mul_zero_mem ha hx₀ hb₀
  have hy₀b₀ := zero_mul_zero_mem ha hy₀ hb₀
  have hb₂x₀ := half_mul_zero_mem ha hb₂ hx₀
  have hb₂y₀ := half_mul_zero_mem ha hb₂ hy₀
  simp only [jordanEtaPart_zero, jordanEtaPart_add, jordanEtaPart_sub, jordanEtaPart_smul,
    jordanEtaPart_self,
    jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis hb₀,
    jordanEtaPart_eq_self_of_mem_half ha hb₂,
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_zero_mem ha hb₂y₀ hx₀b₀),
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_zero_mem ha hb₂x₀ hy₀b₀),
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_zero_mem ha hb₂x₀ hy₀),
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_zero_mem ha hb₂y₀ hx₀),
    jordanEtaPart_eq_self_of_mem_half ha hb₂x₀,
    jordanEtaPart_eq_self_of_mem_half ha hb₂y₀,
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_zero_mem ha hb₂ (zero_mul_zero_mem ha hx₀ hy₀)),
    jordanEtaPart_half_mul_half ha hb₂x₀ hb₂y₀,
    jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis (zero_mul_zero_mem ha hx₀b₀ hy₀b₀),
    jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis (zero_mul_zero_mem ha hy₀ hx₀b₀),
    jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis (zero_mul_zero_mem ha hx₀ hy₀b₀),
    jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis
      (zero_mul_zero_mem ha (zero_mul_zero_mem ha hx₀ hy₀) hb₀),
    jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis hx₀b₀,
    jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis hy₀b₀,
    smul_zero, add_zero, sub_zero] at hfull
  exact hfull.symm

/-- Rearranged $1/2$-component identity expressing
$b_{1/2}(x_0 y_0) - (b_{1/2} x_0) y_0 - (b_{1/2} y_0) x_0$ for $x_0, y_0 \in A_0(a)$. -/
theorem lemmaP00_part2 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanEtaPart ha.isPrimitiveAxis b * (x₀ * y₀) -
      (jordanEtaPart ha.isPrimitiveAxis b * x₀) * y₀ -
      (jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₀ =
    -(4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * y₀) *
        (x₀ * jordanZeroPart ha.isPrimitiveAxis b)) -
      (4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₀) *
        (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) +
      B b y₀ • (jordanEtaPart ha.isPrimitiveAxis b * x₀) +
      B b x₀ • (jordanEtaPart ha.isPrimitiveAxis b * y₀) +
      B b (x₀ * y₀) • jordanEtaPart ha.isPrimitiveAxis b := by
  have h1 := lemmaP00_part1 hB ha hb hx₀ hy₀
  rw [neg_smul]
  linear_combination (norm := abel) -h1

/-- Symmetrized triple product identity
$((b_{1/2} y_0) x_0) b_0 + ((b_{1/2} x_0) y_0) b_0 = 4^{-1} B(b, x_0 y_0) b_{1/2}$
for $x_0, y_0 \in A_0(a)$. -/
theorem lemmaP00_part3 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) (hy₀ : y₀ ∈ eigenspace K a 0) :
    ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₀) * jordanZeroPart ha.isPrimitiveAxis b +
      ((jordanEtaPart ha.isPrimitiveAxis b * x₀) * y₀) * jordanZeroPart ha.isPrimitiveAxis b =
      (4⁻¹ * B b (x₀ * y₀)) • jordanEtaPart ha.isPrimitiveAxis b := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h8b := lemmaP_part8b hB ha hb hx₀ hy₀
  have hp2 := lemmaP00_part2 hB ha hb hx₀ hy₀
  have hb₀ : jordanZeroPart ha.isPrimitiveAxis b ∈ eigenspace K a 0 :=
    jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ : jordanEtaPart ha.isPrimitiveAxis b ∈ eigenspace K a 2⁻¹ :=
    jordanEtaPart_mem ha.isPrimitiveAxis b
  have hx₀y₀ := zero_mul_zero_mem ha hx₀ hy₀
  have hx₀b₀ := zero_mul_zero_mem ha hx₀ hb₀
  have hy₀b₀ := zero_mul_zero_mem ha hy₀ hb₀
  have hmid : jordanEtaPart ha.isPrimitiveAxis b * (x₀ * y₀) +
        B b y₀ • (jordanEtaPart ha.isPrimitiveAxis b * x₀) +
        B b x₀ • (jordanEtaPart ha.isPrimitiveAxis b * y₀) +
        B b (x₀ * y₀) • jordanEtaPart ha.isPrimitiveAxis b =
      B a b • ((jordanEtaPart ha.isPrimitiveAxis b * x₀) * y₀) +
      B a b • ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₀) +
      (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        ((y₀ * jordanZeroPart ha.isPrimitiveAxis b) * x₀)) +
      (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        ((x₀ * jordanZeroPart ha.isPrimitiveAxis b) * y₀)) +
      (2 : K) • (((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₀) *
        jordanZeroPart ha.isPrimitiveAxis b) +
      (2 : K) • (((jordanEtaPart ha.isPrimitiveAxis b * x₀) * y₀) *
        jordanZeroPart ha.isPrimitiveAxis b) := by
    rw [neg_smul] at hp2
    rw [add_smul, add_smul, one_smul, one_smul,
      show (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b * (x₀ * y₀)) =
        jordanEtaPart ha.isPrimitiveAxis b * (x₀ * y₀) +
        jordanEtaPart ha.isPrimitiveAxis b * (x₀ * y₀) by module] at h8b
    linear_combination (norm := abel) h8b - hp2
  have hmul := congrArg (· * jordanZeroPart ha.isPrimitiveAxis b) hmid
  simp only [add_mul, smul_mul_assoc,
    lemmaPa0_part4 hB ha hb hx₀y₀, lemmaPa0_part4 hB ha hb hx₀, lemmaPa0_part4 hB ha hb hy₀,
    lemmaPa0_part4 hB ha hb (zero_mul_zero_mem ha hy₀b₀ hx₀),
    lemmaPa0_part4 hB ha hb (zero_mul_zero_mem ha hx₀b₀ hy₀),
    lemmaQ_part3e hB ha hb,
    thmSI_part1 hB ha hb (half_mul_zero_mem ha (half_mul_zero_mem ha hb₂ hy₀) hx₀),
    thmSI_part1 hB ha hb (half_mul_zero_mem ha (half_mul_zero_mem ha hb₂ hx₀) hy₀),
    smul_smul] at hmul
  have hpair : ∀ u₀ v₀ : A, u₀ ∈ eigenspace K a 0 → v₀ ∈ eigenspace K a 0 →
      B b ((u₀ * jordanZeroPart ha.isPrimitiveAxis b) * v₀) =
        2⁻¹ * (1 - B a b) * B b (u₀ * v₀) + 2⁻¹ * B b u₀ * B b v₀ := by
    intro u₀ v₀ hu₀ hv₀
    rw [frobenius_eq_zeroPart_of_mem_zero hB ha b
        (zero_mul_zero_mem ha (zero_mul_zero_mem ha hu₀ hb₀) hv₀),
      frobenius_mul_right hB _ (u₀ * jordanZeroPart ha.isPrimitiveAxis b) v₀,
      mul_comm (jordanZeroPart ha.isPrimitiveAxis b) (u₀ * jordanZeroPart ha.isPrimitiveAxis b),
      thmSI_part2 hB ha hb hu₀, map_add, LinearMap.add_apply, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_comm u₀ (jordanZeroPart ha.isPrimitiveAxis b), hB.mul_left,
      ← frobenius_eq_zeroPart_of_mem_zero hB ha b (zero_mul_zero_mem ha hu₀ hv₀),
      ← frobenius_eq_zeroPart_of_mem_zero hB ha b hv₀]
  rw [hpair y₀ x₀ hy₀ hx₀, hpair x₀ y₀ hx₀ hy₀, mul_comm y₀ x₀] at hmul
  have hc1 : (B b y₀ * (4⁻¹ * B b x₀) + B b x₀ * (4⁻¹ * B b y₀) +
      B b (x₀ * y₀) * (2⁻¹ * (1 - B a b)) : K) =
      2 * (4⁻¹ * (2⁻¹ * (1 - B a b) * B b (x₀ * y₀) + 2⁻¹ * B b y₀ * B b x₀)) +
      2 * (4⁻¹ * (2⁻¹ * (1 - B a b) * B b (x₀ * y₀) + 2⁻¹ * B b x₀ * B b y₀)) := by
    field_simp; ring
  have hc2 : (2 : K) * (2⁻¹ * (1 - B a b)) = 1 - B a b := by field_simp
  rw [hc2, sub_smul, sub_smul, one_smul, one_smul] at hmul
  have hcancel : (B b y₀ * (4⁻¹ * B b x₀)) • jordanEtaPart ha.isPrimitiveAxis b +
      (B b x₀ * (4⁻¹ * B b y₀)) • jordanEtaPart ha.isPrimitiveAxis b +
      (B b (x₀ * y₀) * (2⁻¹ * (1 - B a b))) • jordanEtaPart ha.isPrimitiveAxis b =
      (2 * (4⁻¹ * (2⁻¹ * (1 - B a b) * B b (x₀ * y₀) + 2⁻¹ * B b y₀ * B b x₀))) •
        jordanEtaPart ha.isPrimitiveAxis b +
      (2 * (4⁻¹ * (2⁻¹ * (1 - B a b) * B b (x₀ * y₀) + 2⁻¹ * B b x₀ * B b y₀))) •
        jordanEtaPart ha.isPrimitiveAxis b := by
    simp only [← add_smul, hc1]
  linear_combination (norm := abel) -hmul + hcancel

/-- The $1 + 0$-component of $P_b(x_0, y_0) = 0$ for $x_0, y_0 \in A_0(a)$. -/
theorem lemmaP00_part4 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) (hy₀ : y₀ ∈ eigenspace K a 0) :
    (4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₀) *
        (jordanEtaPart ha.isPrimitiveAxis b * y₀)) +
      (4 : K) • ((x₀ * jordanZeroPart ha.isPrimitiveAxis b) *
        (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) -
      y₀ * (x₀ * jordanZeroPart ha.isPrimitiveAxis b) -
      x₀ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b) +
      (x₀ * y₀) * jordanZeroPart ha.isPrimitiveAxis b =
    B b y₀ • (x₀ * jordanZeroPart ha.isPrimitiveAxis b) +
      B b x₀ • (y₀ * jordanZeroPart ha.isPrimitiveAxis b) +
      B b (x₀ * y₀) • jordanZeroPart ha.isPrimitiveAxis b +
      (B b (x₀ * y₀) * B a b) • a := by
  have hfull := lemmaP00_full hB ha hb hx₀ hy₀
  rw [← lemmaP00_part1 hB ha hb hx₀ hy₀, zero_add] at hfull
  exact sub_eq_zero.mp hfull

end LemmaP00

/-! ### 4. Identities from $P_b(x_{1/2}, y_0) = 0$ for $x_{1/2} \in A_{1/2}(a)$, $y_0 \in A_0(a)$ -/

section LemmaP120

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

private lemma lemmaP120_full {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    ((2 * B a b - 1) • (x₂ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (4 : K) • ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) *
        (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (4 : K) • ((x₂ * jordanEtaPart ha.isPrimitiveAxis b) *
        (jordanEtaPart ha.isPrimitiveAxis b * y₀)) -
      (x₂ * jordanZeroPart ha.isPrimitiveAxis b) * y₀ -
      (2⁻¹ * B b y₀ * B a b) • x₂ -
      B b y₀ • (x₂ * jordanZeroPart ha.isPrimitiveAxis b) -
      B b x₂ • (jordanEtaPart ha.isPrimitiveAxis b * y₀) -
      B b (x₂ * y₀) • jordanEtaPart ha.isPrimitiveAxis b +
      (x₂ * y₀) * jordanZeroPart ha.isPrimitiveAxis b) +
    (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₀) +
      (2 * B a b - 1) • ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) -
      (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀ +
      (4 : K) • ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) *
        (jordanEtaPart ha.isPrimitiveAxis b * y₀)) +
      (4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) *
        (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) -
      B b y₀ • (x₂ * jordanEtaPart ha.isPrimitiveAxis b) -
      B b x₂ • (y₀ * jordanZeroPart ha.isPrimitiveAxis b) -
      (B b (x₂ * y₀) * B a b) • a -
      B b (x₂ * y₀) • jordanZeroPart ha.isPrimitiveAxis b) = 0 := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hp := lemmaP1_part1 hB hb x₂ y₀
  have hBb : B b (x₂ * y₀) • b =
      B b (x₂ * y₀) • (B a b • a + jordanZeroPart ha.isPrimitiveAxis b +
        jordanEtaPart ha.isPrimitiveAxis b) :=
    congrArg (B b (x₂ * y₀) • ·) (eq_frobenius_add_jordanParts hB ha b)
  rw [b_mul_mem_half hB ha hx₂, b_mul_mem_zero hB ha hy₀,
    b_mul_mem_half hB ha (half_mul_zero_mem ha hx₂ hy₀), hBb] at hp
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  simp only [add_mul, mul_add, smul_mul_assoc, smul_add, smul_smul,
    show (4 : K) * (2⁻¹ * B a b) = 2 * B a b by field_simp; ring,
    show B b y₀ * (2⁻¹ * B a b) = 2⁻¹ * B b y₀ * B a b by ring,
    mul_comm b₀ x₂, mul_comm b₀ y₀, mul_comm b₀ (x₂ * y₀),
    mul_comm (y₀ * b₀) x₂, mul_comm b₂ x₂, mul_comm (b₂ * y₀) x₂] at hp
  simp only [sub_smul, one_smul, mul_comm b₂ x₂, mul_comm (b₂ * y₀) x₂]
  linear_combination (norm := abel) hp

/-- The $1/2$-component of $P_b(x_{1/2}, y_0) = 0$ for $x_{1/2} \in A_{1/2}(a)$ and
$y_0 \in A_0(a)$. -/
theorem lemmaP120_part1 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    (0 : A) =
      (2 * B a b - 1) • (x₂ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (4 : K) • ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) *
        (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (4 : K) • ((x₂ * jordanEtaPart ha.isPrimitiveAxis b) *
        (jordanEtaPart ha.isPrimitiveAxis b * y₀)) -
      (x₂ * jordanZeroPart ha.isPrimitiveAxis b) * y₀ -
      (2⁻¹ * B b y₀ * B a b) • x₂ -
      B b y₀ • (x₂ * jordanZeroPart ha.isPrimitiveAxis b) -
      B b x₂ • (jordanEtaPart ha.isPrimitiveAxis b * y₀) -
      B b (x₂ * y₀) • jordanEtaPart ha.isPrimitiveAxis b +
      (x₂ * y₀) * jordanZeroPart ha.isPrimitiveAxis b := by
  have hfull := congrArg (jordanEtaPart ha.isPrimitiveAxis) (lemmaP120_full hB ha hb hx₂ hy₀)
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hb₀ : b₀ ∈ eigenspace K a 0 := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ : b₂ ∈ eigenspace K a 2⁻¹ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have hx₂y₀ := half_mul_zero_mem ha hx₂ hy₀
  have hx₂b₀ := half_mul_zero_mem ha hx₂ hb₀
  have hy₀b₀ := zero_mul_zero_mem ha hy₀ hb₀
  have hb₂y₀ := half_mul_zero_mem ha hb₂ hy₀
  simp only [jordanEtaPart_zero, jordanEtaPart_add, jordanEtaPart_sub, jordanEtaPart_smul,
    jordanEtaPart_self,
    jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis hb₀,
    jordanEtaPart_eq_self_of_mem_half ha hb₂,
    jordanEtaPart_eq_self_of_mem_half ha hx₂,
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_zero_mem ha hx₂ hy₀b₀),
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_zero_mem ha hx₂b₀ hy₀b₀),
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_half_mul_half_mem hB ha hx₂ hb₂ hb₂y₀),
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_zero_mem ha hx₂b₀ hy₀),
    jordanEtaPart_eq_self_of_mem_half ha hx₂b₀,
    jordanEtaPart_eq_self_of_mem_half ha hb₂y₀,
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_zero_mem ha hx₂y₀ hb₀),
    jordanEtaPart_half_mul_half ha hb₂ hx₂y₀,
    jordanEtaPart_half_mul_half ha hb₂y₀ hx₂,
    jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis
      (half_mul_half_mul_zero_mem ha hb₂ hx₂ hy₀),
    jordanEtaPart_half_mul_half ha hx₂b₀ hb₂y₀,
    jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis
      (half_mul_half_mul_zero_mem ha hb₂ hx₂ hy₀b₀),
    jordanEtaPart_half_mul_half ha hx₂ hb₂,
    jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis hy₀b₀,
    smul_zero, add_zero, sub_zero] at hfull
  exact hfull.symm

/-- The $1 + 0$-component of $P_b(x_{1/2}, y_0) = 0$ for $x_{1/2} \in A_{1/2}(a)$ and
$y_0 \in A_0(a)$. -/
theorem lemmaP120_part2 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    (0 : A) =
      jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₀) +
      (2 * B a b - 1) • ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) -
      (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀ +
      (4 : K) • ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) *
        (jordanEtaPart ha.isPrimitiveAxis b * y₀)) +
      (4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) *
        (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) -
      B b y₀ • (x₂ * jordanEtaPart ha.isPrimitiveAxis b) -
      B b x₂ • (y₀ * jordanZeroPart ha.isPrimitiveAxis b) -
      (B b (x₂ * y₀) * B a b) • a -
      B b (x₂ * y₀) • jordanZeroPart ha.isPrimitiveAxis b := by
  have hfull := lemmaP120_full hB ha hb hx₂ hy₀
  rw [← lemmaP120_part1 hB ha hb hx₂ hy₀, zero_add] at hfull
  exact hfull.symm

end LemmaP120

/-! ### 5. Derived Frobenius pairing and product identities for $x_{1/2}, y_{1/2} \in A_{1/2}(a)$ -/

section LemmaSSI

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

/-- For $x_{1/2}, y_{1/2} \in A_{1/2}(a)$,
$(b_{1/2}(x_{1/2} y_{1/2})) b_0 = 4^{-1}(1 - B(a, b)) B(a, x_{1/2} y_{1/2}) b_{1/2}
  + 4^{-1} B(b_0, x_{1/2} y_{1/2}) b_{1/2}$. -/
theorem lemmaSSI_part1 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₂)) * jordanZeroPart ha.isPrimitiveAxis b =
      (4⁻¹ * (1 - B a b) * B a (x₂ * y₂)) • jordanEtaPart ha.isPrimitiveAxis b +
      (4⁻¹ * B (jordanZeroPart ha.isPrimitiveAxis b) (x₂ * y₂)) •
        jordanEtaPart ha.isPrimitiveAxis b := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  nth_rw 1 [half_mul_half_eq hB ha hx₂ hy₂]
  rw [mul_add, mul_smul_comm, mul_axis_of_mem_half (jordanEtaPart_mem ha.isPrimitiveAxis b),
    add_mul, smul_mul_assoc, smul_mul_assoc, lemmaQ_part3e hB ha hb,
    lemmaPa0_part4 hB ha hb (jordanZeroPart_mem ha.isPrimitiveAxis (x₂ * y₂)), smul_smul,
    smul_smul, frobenius_eq_zeroPart_of_mem_zero hB ha b
      (jordanZeroPart_mem ha.isPrimitiveAxis (x₂ * y₂)),
    ← frobenius_eq_zeroPart_left_of_mem_zero hB ha (jordanZeroPart_mem ha.isPrimitiveAxis b)]
  congr 2; field_simp; ring

/-- For $x_{1/2}, y_{1/2} \in A_{1/2}(a)$,
$(b_{1/2}(x_{1/2}(y_{1/2} b_0))) b_0 = 4^{-1}(1 - B(a, b)) B(b_0, x_{1/2} y_{1/2}) b_{1/2}$. -/
theorem lemmaSSI_part2 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (jordanEtaPart ha.isPrimitiveAxis b *
        (x₂ * (y₂ * jordanZeroPart ha.isPrimitiveAxis b))) *
      jordanZeroPart ha.isPrimitiveAxis b =
      (4⁻¹ * (1 - B a b) * B (jordanZeroPart ha.isPrimitiveAxis b) (x₂ * y₂)) •
        jordanEtaPart ha.isPrimitiveAxis b := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have ha_pair : B a (x₂ * (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) =
      2⁻¹ * B (jordanZeroPart ha.isPrimitiveAxis b) (x₂ * y₂) := by
    rw [mul_comm x₂, frobenius_axis_half_mul_half hB
        (half_mul_zero_mem ha hy₂ (jordanZeroPart_mem ha.isPrimitiveAxis b)),
      mul_comm y₂ (jordanZeroPart ha.isPrimitiveAxis b), hB.mul_left, mul_comm y₂ x₂]
  have hb₀_pair : B (jordanZeroPart ha.isPrimitiveAxis b)
      (x₂ * (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) =
      2⁻¹ * (1 - B a b) * B (jordanZeroPart ha.isPrimitiveAxis b) (x₂ * y₂) := by
    rw [mul_comm x₂, frobenius_mul_right hB (jordanZeroPart ha.isPrimitiveAxis b)
        (y₂ * jordanZeroPart ha.isPrimitiveAxis b) x₂,
      mul_comm (jordanZeroPart ha.isPrimitiveAxis b), thmSI_part1 hB ha hb hy₂,
      LinearMap.map_smul₂, smul_eq_mul, mul_comm y₂ (jordanZeroPart ha.isPrimitiveAxis b),
      hB.mul_left, mul_comm y₂ x₂]
  rw [lemmaSSI_part1 hB ha hb hx₂
      (half_mul_zero_mem ha hy₂ (jordanZeroPart_mem ha.isPrimitiveAxis b)),
    ha_pair, hb₀_pair, ← add_smul]
  congr 1; field_simp; ring

/-- Frobenius pairing $B(a, (x_{1/2} b_0) y) = 2^{-1} B(b_0, x_{1/2} y)$ for
$x_{1/2} \in A_{1/2}(a)$ and any $b, y \in A$ (in particular for an axis `b` and
$y = y_{1/2} \in A_{1/2}(a)$). -/
theorem lemmaSSI_part3 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    B a ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) * y₂) =
      2⁻¹ * B (jordanZeroPart ha.isPrimitiveAxis b) (x₂ * y₂) := by
  rw [frobenius_axis_half_mul_half hB
      (half_mul_zero_mem ha hx₂ (jordanZeroPart_mem ha.isPrimitiveAxis b)),
    mul_comm x₂ (jordanZeroPart ha.isPrimitiveAxis b), hB.mul_left]

/-- Frobenius pairing $B(b_0, (x_{1/2} b_0) y) = 2^{-1}(1 - B(a, b)) B(b_0, x_{1/2} y)$ for
$x_{1/2} \in A_{1/2}(a)$ and any $y \in A$ (in particular for $y = y_{1/2} \in A_{1/2}(a)$). -/
theorem lemmaSSI_part4 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    B (jordanZeroPart ha.isPrimitiveAxis b) ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) * y₂) =
      2⁻¹ * (1 - B a b) * B (jordanZeroPart ha.isPrimitiveAxis b) (x₂ * y₂) := by
  rw [frobenius_mul_right hB (jordanZeroPart ha.isPrimitiveAxis b)
      (x₂ * jordanZeroPart ha.isPrimitiveAxis b) y₂,
    mul_comm (jordanZeroPart ha.isPrimitiveAxis b) (x₂ * jordanZeroPart ha.isPrimitiveAxis b),
    thmSI_part1 hB ha hb hx₂, LinearMap.map_smul₂, smul_eq_mul,
    mul_comm x₂ (jordanZeroPart ha.isPrimitiveAxis b), hB.mul_left]

/-- Frobenius pairing
$B(a, (x_{1/2} b_0)(y b_0)) = 4^{-1}(1 - B(a, b)) B(b_0, x_{1/2} y)$ for $x_{1/2} \in A_{1/2}(a)$
and any $y \in A$ (in particular for $y = y_{1/2} \in A_{1/2}(a)$). -/
theorem lemmaSSI_part5 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    B a ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) *
        (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) =
      4⁻¹ * (1 - B a b) * B (jordanZeroPart ha.isPrimitiveAxis b) (x₂ * y₂) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  rw [frobenius_axis_half_mul_half hB
      (half_mul_zero_mem ha hx₂ (jordanZeroPart_mem ha.isPrimitiveAxis b)),
    mul_comm y₂ (jordanZeroPart ha.isPrimitiveAxis b),
    frobenius_mul_right hB (x₂ * jordanZeroPart ha.isPrimitiveAxis b)
      (jordanZeroPart ha.isPrimitiveAxis b) y₂,
    thmSI_part1 hB ha hb hx₂, LinearMap.map_smul₂, smul_eq_mul,
    mul_comm x₂ (jordanZeroPart ha.isPrimitiveAxis b), hB.mul_left]
  field_simp; ring

/-- Frobenius pairing
$B(b_0, (x_{1/2} b_0)(y b_0)) = 4^{-1}(1 - B(a, b))^2 B(b_0, x_{1/2} y)$ for
$x_{1/2} \in A_{1/2}(a)$ and any $y \in A$ (in particular for $y = y_{1/2} \in A_{1/2}(a)$). -/
theorem lemmaSSI_part6 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    B (jordanZeroPart ha.isPrimitiveAxis b)
      ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) *
        (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) =
      4⁻¹ * (1 - B a b) ^ 2 * B (jordanZeroPart ha.isPrimitiveAxis b) (x₂ * y₂) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  rw [frobenius_mul_right hB (jordanZeroPart ha.isPrimitiveAxis b)
      (x₂ * jordanZeroPart ha.isPrimitiveAxis b) (y₂ * jordanZeroPart ha.isPrimitiveAxis b),
    mul_comm (jordanZeroPart ha.isPrimitiveAxis b) (x₂ * jordanZeroPart ha.isPrimitiveAxis b),
    thmSI_part1 hB ha hb hx₂, LinearMap.map_smul₂, smul_eq_mul,
    mul_comm y₂ (jordanZeroPart ha.isPrimitiveAxis b),
    frobenius_mul_right hB (x₂ * jordanZeroPart ha.isPrimitiveAxis b)
      (jordanZeroPart ha.isPrimitiveAxis b) y₂,
    thmSI_part1 hB ha hb hx₂, LinearMap.map_smul₂, smul_eq_mul,
    mul_comm x₂ (jordanZeroPart ha.isPrimitiveAxis b), hB.mul_left]
  field_simp; ring

/-- Frobenius pairing $B(b, (x_{1/2} b_0) y_{1/2}) = 2^{-1} B(b_0, x_{1/2} y_{1/2})$ for
$x_{1/2}, y_{1/2} \in A_{1/2}(a)$. -/
theorem lemmaSSI_part7 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    B b ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) * y₂) =
      2⁻¹ * B (jordanZeroPart ha.isPrimitiveAxis b) (x₂ * y₂) := by
  have hb₂_pair :
      B (jordanEtaPart ha.isPrimitiveAxis b)
        ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) * y₂) = 0 := by
    rw [frobenius_eq_etaPart_left_of_mem_half hB ha (jordanEtaPart_mem ha.isPrimitiveAxis b),
      jordanEtaPart_half_mul_half ha
        (half_mul_zero_mem ha hx₂ (jordanZeroPart_mem ha.isPrimitiveAxis b)) hy₂, map_zero]
  nth_rw 1 [eq_frobenius_add_jordanParts hB ha b]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    lemmaSSI_part3 hB ha hx₂, lemmaSSI_part4 hB ha hb hx₂, hb₂_pair, add_zero]
  ring

/-- Frobenius pairing
$B(b, (x_{1/2} b_0)(y_{1/2} b_0)) = 4^{-1}(1 - B(a, b)) B(b_0, x_{1/2} y_{1/2})$ for
$x_{1/2}, y_{1/2} \in A_{1/2}(a)$. -/
theorem lemmaSSI_part8 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    B b ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) *
        (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) =
      4⁻¹ * (1 - B a b) * B (jordanZeroPart ha.isPrimitiveAxis b) (x₂ * y₂) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  rw [lemmaSSI_part7 hB ha hb hx₂
      (half_mul_zero_mem ha hy₂ (jordanZeroPart_mem ha.isPrimitiveAxis b)),
    mul_comm x₂ (y₂ * jordanZeroPart ha.isPrimitiveAxis b),
    lemmaSSI_part4 hB ha hb hy₂, mul_comm y₂ x₂]
  field_simp; ring

/-- For $x_{1/2}, y_{1/2} \in A_{1/2}(a)$,
$(b_{1/2}(x_{1/2} b_0)) y_{1/2} = 8^{-1}(1 - B(a, b)) B(b, x_{1/2}) y_{1/2}
  + 4^{-1} B(b, x_{1/2}) (y_{1/2} b_0)$. -/
theorem lemmaSSI_part9 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) * y₂ =
      (8⁻¹ * (1 - B a b) * B b x₂) • y₂ +
      (4⁻¹ * B b x₂) • (y₂ * jordanZeroPart ha.isPrimitiveAxis b) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h8 : (8 : K) ≠ 0 := eight_ne_zero
  rw [lemmaP_part5c hB ha hb hx₂, add_mul, smul_mul_assoc, smul_mul_assoc,
    axis_mul_of_mem_half hy₂, smul_smul, mul_comm (jordanZeroPart ha.isPrimitiveAxis b) y₂]
  congr 2; field_simp; ring

/-- For $x_{1/2}, y_{1/2} \in A_{1/2}(a)$,
$(b_{1/2}(x_{1/2} b_0))(y_{1/2} b_0) = 4^{-1}(1 - B(a, b)) B(b, x_{1/2}) (y_{1/2} b_0)$. -/
theorem lemmaSSI_part10 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) *
      (y₂ * jordanZeroPart ha.isPrimitiveAxis b) =
      (4⁻¹ * (1 - B a b) * B b x₂) • (y₂ * jordanZeroPart ha.isPrimitiveAxis b) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h8 : (8 : K) ≠ 0 := eight_ne_zero
  rw [lemmaSSI_part9 hB ha hb hx₂
      (half_mul_zero_mem ha hy₂ (jordanZeroPart_mem ha.isPrimitiveAxis b)),
    thmSI_part1 hB ha hb hy₂, smul_smul, ← add_smul]
  congr 1; field_simp; ring

end LemmaSSI

end Papers.arxiv_2506_11303
