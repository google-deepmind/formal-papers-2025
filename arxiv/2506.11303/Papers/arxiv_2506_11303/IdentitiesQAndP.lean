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

import Mathlib.Tactic.LinearCombination

/-!
# Identities for Two Axes from $Q_b$, $P_b$, and Seress's Lemma

Identities for a pair of primitive axes `a` and `b` of Jordan type $1/2$ in a commutative
nonassociative algebra equipped with a Frobenius bilinear form over a field of characteristic
$\ne 2$, proved under standard Lean axioms. This module formalizes Section 4 (Part 1) and the
introductory summary theorem of Yoav Segev, *Two axes in non-associative algebras with a Frobenius
form* (`arXiv:2506.11303v6`, `Yoav261final.tex`, https://arxiv.org/abs/2506.11303v6).

## Main declarations

- Lemma 4.1: `lemmaQ_part1`, `lemmaQ_part2`, `lemmaQ_part3a`, `lemmaQ_part3b`,
  `frobenius_bZero_self`, `lemmaQ_part3c`, `lemmaQ_part3d`, `lemmaQ_part3e`, `lemmaQ_part4`,
  `lemmaQ_part5a`, `lemmaQ_part5b`
- Lemma 4.2: `lemmaP_part1`, `lemmaP_part1'`, `lemmaP_part2`, `lemmaP_part3`,
  `lemmaP_part4a`, `lemmaP_part4b`, `lemmaP_part4c`, `lemmaP_part4d`, `lemmaP_part5a`,
  `lemmaP_part5b`, `lemmaP_part5c`, `lemmaP_part5d`, `lemmaP_part6`, `lemmaP_part7`,
  `lemmaP_part8a`, `lemmaP_part8b`, `lemmaP_part9`, `lemmaP_part10a`, `lemmaP_part10b`
- Lemma 4.6: `lemmaP1_part1`, `lemmaP1_part2`, `lemmaP1_part3`, `lemmaP1_part4`,
  `lemmaP1_part5`
- Lemma 4.8: `lemmaPa0_part1`, `lemmaPa0_part2`, `lemmaPa0_part3`, `lemmaPa0_part4`
- Theorem 4.9 / Theorem 1.4: `thmSI_part1`, `thmSI_part2`,
  `thmSI_part3`, `thmSI_part4a`, `thmSI_part4b`, `thmSI_part5`, `thmSI_part6`, `thmSI_part7`,
  `thmSI_part8`, `thmSI`

## Source correspondence

- `Yoav261final.tex`:
  - Section 4, Lemma 4.1 (lines 980–1145)
  - Section 4, Lemma 4.2 (lines 1148–1965)
  - Section 4, Lemma 4.6 (lines 2554–2591)
  - Section 4, Lemma 4.8 (lines 2631–2706)
  - Section 4, Theorem 4.9 (lines 2711–2747) and Section 1, Theorem 1.4
    (lines 365–398)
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

private lemma two_mul_four_inv {K : Type*} [Field K] [NeZero (2 : K)] :
    (2 : K) * (4 : K)⁻¹ = 2⁻¹ := by
  have := NeZero.ne (2 : K); have := four_ne_zero (K := K); field_simp; ring

private lemma four_mul_two_inv {K : Type*} [Field K] [NeZero (2 : K)] :
    (4 : K) * (2 : K)⁻¹ = 2 := by
  have := NeZero.ne (2 : K); field_simp; ring

private lemma two_inv_mul_two_inv {K : Type*} [Field K] [NeZero (2 : K)] :
    (2⁻¹ : K) * (2⁻¹ : K) = 4⁻¹ := by
  have := NeZero.ne (2 : K); have := four_ne_zero (K := K); field_simp; ring

/-! ### 1. Lemma 4.1 -/

section LemmaQ

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

private lemma b_mul_bZero {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b : A} (ha : IsJordanHalfAxis B a) :
    b * jordanZeroPart ha.isPrimitiveAxis b =
      jordanZeroPart ha.isPrimitiveAxis b * jordanZeroPart ha.isPrimitiveAxis b +
      jordanEtaPart ha.isPrimitiveAxis b * jordanZeroPart ha.isPrimitiveAxis b := by
  have := isScalarTower_of_comm (R := K) (M := A)
  nth_rw 1 [eq_frobenius_add_jordanParts hB ha b]
  simp [add_mul, smul_mul_assoc]

private lemma b_mul_bHalf {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b : A} (ha : IsJordanHalfAxis B a) :
    b * jordanEtaPart ha.isPrimitiveAxis b =
      (2⁻¹ * B a b) • jordanEtaPart ha.isPrimitiveAxis b +
      jordanZeroPart ha.isPrimitiveAxis b * jordanEtaPart ha.isPrimitiveAxis b +
      jordanEtaPart ha.isPrimitiveAxis b * jordanEtaPart ha.isPrimitiveAxis b := by
  have := isScalarTower_of_comm (R := K) (M := A)
  nth_rw 1 [eq_frobenius_add_jordanParts hB ha b]
  simp only [add_mul, smul_mul_assoc, axis_mul_jordanEtaPart, smul_smul, mul_comm (B a b)]

private lemma b_mul_mem_zero {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ : A} (ha : IsJordanHalfAxis B a) (hx₀ : x₀ ∈ eigenspace K a 0) :
    b * x₀ = jordanZeroPart ha.isPrimitiveAxis b * x₀ +
      jordanEtaPart ha.isPrimitiveAxis b * x₀ := by
  have := isScalarTower_of_comm (R := K) (M := A)
  nth_rw 1 [eq_frobenius_add_jordanParts hB ha b]
  simp [add_mul, smul_mul_assoc, axis_mul_of_mem_zero hx₀]

private lemma b_mul_mem_half {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ : A} (ha : IsJordanHalfAxis B a) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    b * x₂ = (2⁻¹ * B a b) • x₂ + jordanZeroPart ha.isPrimitiveAxis b * x₂ +
      jordanEtaPart ha.isPrimitiveAxis b * x₂ := by
  have := isScalarTower_of_comm (R := K) (M := A)
  nth_rw 1 [eq_frobenius_add_jordanParts hB ha b]
  simp only [add_mul, smul_mul_assoc, axis_mul_of_mem_half hx₂, smul_smul, mul_comm (B a b)]

/-- Expanding $b \cdot x_0^{(b)} = 0$ along the Peirce decomposition
$b = B(a, b) a + b_0 + b_{1/2}$ of `b` with respect to `a`. -/
theorem lemmaQ_part1 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b) (x : A) :
    0 = B a b • (a * x) + (B a b * B b x) • (a * b) - (2 * B a b) • (a * (b * x)) +
      jordanZeroPart ha.isPrimitiveAxis b * x +
      B b x • (b * jordanZeroPart ha.isPrimitiveAxis b) -
      (2 : K) • ((b * x) * jordanZeroPart ha.isPrimitiveAxis b) +
      jordanEtaPart ha.isPrimitiveAxis b * x +
      B b x • (b * jordanEtaPart ha.isPrimitiveAxis b) -
      (2 : K) • ((b * x) * jordanEtaPart ha.isPrimitiveAxis b) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h0 : (0 : A) = b * (x - (2 : K) • (b * x) + B b x • b) := by
    rw [← jordanZeroPart_eq hB hb x, axis_mul_jordanZeroPart]
  nth_rw 1 [eq_frobenius_add_jordanParts hB ha b] at h0
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  rw [h0]
  simp only [add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_smul, mul_comm b₀ b, mul_comm b₂ b, mul_comm b₀ (b * x), mul_comm b₂ (b * x),
    mul_comm (2 : K) (B a b), mul_comm (B b x) (B a b)]
  abel

/-- Relation $(b_{1/2}^2)_0 = B(a, b) (b_0^2 + (b_{1/2}^2)_0)$ for two primitive axes `a`, `b`
of Jordan type $1/2$. -/
theorem lemmaQ_part2 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b) :
    jordanZeroPart ha.isPrimitiveAxis
      (jordanEtaPart ha.isPrimitiveAxis b * jordanEtaPart ha.isPrimitiveAxis b) =
      B a b • (jordanZeroPart ha.isPrimitiveAxis b * jordanZeroPart ha.isPrimitiveAxis b +
        jordanZeroPart ha.isPrimitiveAxis
          (jordanEtaPart ha.isPrimitiveAxis b * jordanEtaPart ha.isPrimitiveAxis b)) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h1 := congrArg (jordanZeroPart ha.isPrimitiveAxis) (lemmaQ_part1 hB ha hb a)
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hb₀ : b₀ ∈ eigenspace K a 0 := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ : b₂ ∈ eigenspace K a 2⁻¹ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have hba : b * a = B a b • a + (2⁻¹ : K) • b₂ := mul_axis_eq hB ha b
  have hbb₀ : jordanZeroPart ha.isPrimitiveAxis (b * b₀) = b₀ * b₀ := by
    rw [b_mul_bZero hB ha, jordanZeroPart_add,
      jordanZeroPart_eq_self_of_mem_zero ha.isPrimitiveAxis (zero_mul_zero_mem ha hb₀ hb₀),
      jordanZeroPart_eq_zero_of_mem_half ha (half_mul_zero_mem ha hb₂ hb₀), add_zero]
  have hbb₂ : jordanZeroPart ha.isPrimitiveAxis (b * b₂) =
      jordanZeroPart ha.isPrimitiveAxis (b₂ * b₂) := by
    rw [b_mul_bHalf hB ha, jordanZeroPart_add, jordanZeroPart_add, jordanZeroPart_smul,
      jordanZeroPart_jordanEtaPart, smul_zero, zero_add,
      jordanZeroPart_eq_zero_of_mem_half ha (zero_mul_half_mem ha hb₀ hb₂), zero_add]
  have hbab₀ : jordanZeroPart ha.isPrimitiveAxis ((b * a) * b₀) = 0 := by
    rw [hba, add_mul, smul_mul_assoc, smul_mul_assoc, axis_mul_of_mem_zero hb₀, smul_zero,
      zero_add, jordanZeroPart_smul,
      jordanZeroPart_eq_zero_of_mem_half ha (half_mul_zero_mem ha hb₂ hb₀), smul_zero]
  have hbab₂ : jordanZeroPart ha.isPrimitiveAxis ((b * a) * b₂) =
      (2⁻¹ : K) • jordanZeroPart ha.isPrimitiveAxis (b₂ * b₂) := by
    rw [hba, add_mul, smul_mul_assoc, smul_mul_assoc, axis_mul_of_mem_half hb₂, smul_smul,
      jordanZeroPart_add, jordanZeroPart_smul, jordanZeroPart_jordanEtaPart, smul_zero, zero_add,
      jordanZeroPart_smul]
  simp only [jordanZeroPart_zero, jordanZeroPart_sub, jordanZeroPart_add, jordanZeroPart_smul,
    jordanZeroPart_axis_mul, jordanZeroPart_mul_axis', hbb₀, hbb₂, hbab₀, hbab₂,
    frobenius_axes_symm hB hb ha, smul_smul, mul_inv_cancel₀ h2, one_smul, smul_zero,
    add_zero, zero_add, sub_zero] at h1
  rw [smul_add]
  linear_combination (norm := abel) h1

private lemma b_sq_parts {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b) :
    let b₀ := jordanZeroPart ha.isPrimitiveAxis b
    let b₂ := jordanEtaPart ha.isPrimitiveAxis b
    B a b = B a b * B a b + 2⁻¹ * B b₂ b₂ ∧
      b₀ = b₀ * b₀ + jordanZeroPart ha.isPrimitiveAxis (b₂ * b₂) ∧
      b₂ = B a b • b₂ + (2 : K) • (b₂ * b₀) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  intro b₀ b₂
  have hb₀ : b₀ ∈ eigenspace K a 0 := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ : b₂ ∈ eigenspace K a 2⁻¹ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have hsq : b = (B a b * B a b + 2⁻¹ * B b₂ b₂) • a +
      (b₀ * b₀ + jordanZeroPart ha.isPrimitiveAxis (b₂ * b₂)) +
      (B a b • b₂ + (2 : K) • (b₂ * b₀)) := by
    calc b = b * b := hb.mul_self.symm
      _ = (B a b • a + b₀ + b₂) * (B a b • a + b₀ + b₂) := by
          rw [← eq_frobenius_add_jordanParts hB ha b]
      _ = (B a b * B a b) • a + b₀ * b₀ + b₂ * b₂ +
            (B a b • b₂ + (2 : K) • (b₂ * b₀)) := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, ha.mul_self,
            axis_mul_of_mem_zero hb₀, mul_axis_of_mem_zero hb₀,
            axis_mul_of_mem_half hb₂, mul_axis_of_mem_half hb₂, mul_comm b₀ b₂,
            smul_smul, smul_zero, add_zero, zero_add]
          have hhalf : (B a b * 2⁻¹ : K) • b₂ + (B a b * 2⁻¹ : K) • b₂ = B a b • b₂ := by
            rw [← add_smul]; congr 1; field_simp; ring
          rw [show (2 : K) • (b₂ * b₀) = b₂ * b₀ + b₂ * b₀ by module]
          linear_combination (norm := abel) hhalf
      _ = (B a b * B a b + 2⁻¹ * B b₂ b₂) • a +
            (b₀ * b₀ + jordanZeroPart ha.isPrimitiveAxis (b₂ * b₂)) +
            (B a b • b₂ + (2 : K) • (b₂ * b₀)) := by
          nth_rw 1 [half_mul_half_eq' hB ha hb₂ hb₂]; rw [add_smul]; abel
  have hmem0 : b₀ * b₀ + jordanZeroPart ha.isPrimitiveAxis (b₂ * b₂) ∈ eigenspace K a 0 :=
    Submodule.add_mem _ (zero_mul_zero_mem ha hb₀ hb₀) (jordanZeroPart_mem ha.isPrimitiveAxis _)
  have hmem2 : B a b • b₂ + (2 : K) • (b₂ * b₀) ∈ eigenspace K a 2⁻¹ :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hb₂)
      (Submodule.smul_mem _ _ (half_mul_zero_mem ha hb₂ hb₀))
  have huniq := jordan_decomp_unique_frobenius hB ha hmem0 hmem2 hsq
  exact ⟨huniq.1.symm, huniq.2.1.symm, huniq.2.2.symm⟩

/-- Frobenius inner products $B(b_{1/2}, b_{1/2}) = B(b, b_{1/2}) = 2 B(a, b)(1 - B(a, b))$. -/
theorem lemmaQ_part3a {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b) :
    B (jordanEtaPart ha.isPrimitiveAxis b) (jordanEtaPart ha.isPrimitiveAxis b) =
      B b (jordanEtaPart ha.isPrimitiveAxis b) ∧
    B b (jordanEtaPart ha.isPrimitiveAxis b) = (2 : K) * B a b * (1 - B a b) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h1 := (b_sq_parts hB ha hb).1
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hbb₂ : B b b₂ = B b₂ b₂ :=
    frobenius_eq_etaPart_of_mem_half hB ha b (jordanEtaPart_mem ha.isPrimitiveAxis b)
  have hval : B b₂ b₂ = (2 : K) * B a b * (1 - B a b) := by
    have hmul := congrArg ((2 : K) * ·) h1
    rw [mul_add, ← mul_assoc (2 : K) (2⁻¹ : K), mul_inv_cancel₀ h2, one_mul] at hmul
    linear_combination -hmul
  exact ⟨hbb₂.symm, hbb₂.trans hval⟩

/-- Frobenius inner product $B(b, b_0) = (1 - B(a, b))^2$. -/
theorem lemmaQ_part3b {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b) :
    B b (jordanZeroPart ha.isPrimitiveAxis b) = (1 - B a b) ^ 2 := by
  have hdec := frobenius_decomp hB ha b b
  rw [hb.frobenius_self] at hdec
  have h3a := lemmaQ_part3a hB ha hb
  rw [frobenius_eq_zeroPart_of_mem_zero hB ha b (jordanZeroPart_mem ha.isPrimitiveAxis b)]
  linear_combination -(h3a.1.trans h3a.2) - hdec

/-- Self-pairing $B(b_0, b_0) = (1 - B(a, b))^2$ of the $0$-part of `b` relative to `a`. -/
theorem frobenius_bZero_self {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b) :
    B (jordanZeroPart ha.isPrimitiveAxis b) (jordanZeroPart ha.isPrimitiveAxis b) =
      (1 - B a b) ^ 2 := by
  rw [← frobenius_eq_zeroPart_of_mem_zero hB ha b (jordanZeroPart_mem ha.isPrimitiveAxis b)]
  exact lemmaQ_part3b hB ha hb

/-- Squares $b_0^2 = (1 - B(a, b)) b_0$ and $(b_{1/2}^2)_0 = B(a, b) b_0$. -/
theorem lemmaQ_part3c {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b) :
    jordanZeroPart ha.isPrimitiveAxis b * jordanZeroPart ha.isPrimitiveAxis b =
      (1 - B a b) • jordanZeroPart ha.isPrimitiveAxis b ∧
    jordanZeroPart ha.isPrimitiveAxis
      (jordanEtaPart ha.isPrimitiveAxis b * jordanEtaPart ha.isPrimitiveAxis b) =
      B a b • jordanZeroPart ha.isPrimitiveAxis b := by
  have hsum := (b_sq_parts hB ha hb).2.1
  have h2 := lemmaQ_part2 hB ha hb
  rw [← hsum] at h2
  refine ⟨?_, h2⟩
  rw [h2] at hsum; rw [sub_smul, one_smul]; linear_combination (norm := abel) -hsum

/-- Square of the $1/2$-part: $b_{1/2}^2 = B(a, b)(1 - B(a, b)) a + B(a, b) b_0$. -/
theorem lemmaQ_part3d {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b) :
    jordanEtaPart ha.isPrimitiveAxis b * jordanEtaPart ha.isPrimitiveAxis b =
      (B a b * (1 - B a b)) • a + B a b • jordanZeroPart ha.isPrimitiveAxis b := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hb₂ := jordanEtaPart_mem ha.isPrimitiveAxis b
  rw [half_mul_half_eq' hB ha hb₂ hb₂, (lemmaQ_part3a hB ha hb).1, (lemmaQ_part3a hB ha hb).2,
    (lemmaQ_part3c hB ha hb).2]
  congr 2; field_simp

/-- Cross product of Peirce parts: $b_{1/2} b_0 = 2^{-1}(1 - B(a, b)) b_{1/2}$. -/
theorem lemmaQ_part3e {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b) :
    jordanEtaPart ha.isPrimitiveAxis b * jordanZeroPart ha.isPrimitiveAxis b =
      (2⁻¹ * (1 - B a b)) • jordanEtaPart ha.isPrimitiveAxis b := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hhalf := (b_sq_parts hB ha hb).2.2
  have hmul : (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b * jordanZeroPart ha.isPrimitiveAxis b) =
      (1 - B a b) • jordanEtaPart ha.isPrimitiveAxis b := by
    rw [sub_smul, one_smul]; linear_combination (norm := abel) -hhalf
  simpa only [smul_smul, inv_mul_cancel₀ h2, one_smul] using congrArg ((2⁻¹ : K) • ·) hmul

private lemma jordanZeroPart_b_mul_bZero {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b) :
    jordanZeroPart ha.isPrimitiveAxis (b * jordanZeroPart ha.isPrimitiveAxis b) =
      (1 - B a b) • jordanZeroPart ha.isPrimitiveAxis b := by
  rw [b_mul_bZero hB ha, jordanZeroPart_add, (lemmaQ_part3c hB ha hb).1, jordanZeroPart_smul,
    jordanZeroPart_jordanZeroPart, jordanZeroPart_eq_zero_of_mem_half ha
      (half_mul_zero_mem ha (jordanEtaPart_mem ha.isPrimitiveAxis b)
        (jordanZeroPart_mem ha.isPrimitiveAxis b)), add_zero]

private lemma jordanZeroPart_b_mul_bHalf {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b) :
    jordanZeroPart ha.isPrimitiveAxis (b * jordanEtaPart ha.isPrimitiveAxis b) =
      B a b • jordanZeroPart ha.isPrimitiveAxis b := by
  rw [b_mul_bHalf hB ha, jordanZeroPart_add, jordanZeroPart_add, jordanZeroPart_smul,
    jordanZeroPart_jordanEtaPart, smul_zero, zero_add,
    jordanZeroPart_eq_zero_of_mem_half ha
      (zero_mul_half_mem ha (jordanZeroPart_mem ha.isPrimitiveAxis b)
        (jordanEtaPart_mem ha.isPrimitiveAxis b)),
    zero_add, (lemmaQ_part3c hB ha hb).2]

/-- For $x_0 \in A_0(a)$,
$2 (b_{1/2}(b_{1/2} x_0))_0 = x_0 b_0 + B(b, x_0) b_0 - 2 (x_0 b_0) b_0$. -/
theorem lemmaQ_part4 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) :
    (2 : K) • jordanZeroPart ha.isPrimitiveAxis
      (jordanEtaPart ha.isPrimitiveAxis b * (jordanEtaPart ha.isPrimitiveAxis b * x₀)) =
      x₀ * jordanZeroPart ha.isPrimitiveAxis b +
      B b x₀ • jordanZeroPart ha.isPrimitiveAxis b -
      (2 : K) • ((x₀ * jordanZeroPart ha.isPrimitiveAxis b) *
        jordanZeroPart ha.isPrimitiveAxis b) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h1 := congrArg (jordanZeroPart ha.isPrimitiveAxis) (lemmaQ_part1 hB ha hb x₀)
  have hbb₀ := jordanZeroPart_b_mul_bZero hB ha hb
  have hbb₂ := jordanZeroPart_b_mul_bHalf hB ha hb
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hb₀ : b₀ ∈ eigenspace K a 0 := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ : b₂ ∈ eigenspace K a 2⁻¹ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have hbx₀_b₀ : jordanZeroPart ha.isPrimitiveAxis ((b * x₀) * b₀) = (x₀ * b₀) * b₀ := by
    rw [b_mul_mem_zero hB ha hx₀, add_mul, mul_comm b₀ x₀, jordanZeroPart_add,
      jordanZeroPart_eq_self_of_mem_zero ha.isPrimitiveAxis
        (zero_mul_zero_mem ha (zero_mul_zero_mem ha hx₀ hb₀) hb₀),
      jordanZeroPart_eq_zero_of_mem_half ha
        (half_mul_zero_mem ha (half_mul_zero_mem ha hb₂ hx₀) hb₀), add_zero]
  have hbx₀_b₂ : jordanZeroPart ha.isPrimitiveAxis ((b * x₀) * b₂) =
      jordanZeroPart ha.isPrimitiveAxis (b₂ * (b₂ * x₀)) := by
    rw [b_mul_mem_zero hB ha hx₀, add_mul, jordanZeroPart_add,
      jordanZeroPart_eq_zero_of_mem_half ha
        (zero_mul_half_mem ha (zero_mul_zero_mem ha hb₀ hx₀) hb₂), zero_add,
      mul_comm (b₂ * x₀) b₂]
  have hb₀x₀ : jordanZeroPart ha.isPrimitiveAxis (b₀ * x₀) = x₀ * b₀ := by
    rw [mul_comm b₀ x₀]
    exact jordanZeroPart_eq_self_of_mem_zero ha.isPrimitiveAxis (zero_mul_zero_mem ha hx₀ hb₀)
  have hb₂x₀ : jordanZeroPart ha.isPrimitiveAxis (b₂ * x₀) = 0 :=
    jordanZeroPart_eq_zero_of_mem_half ha (half_mul_zero_mem ha hb₂ hx₀)
  simp only [jordanZeroPart_zero, jordanZeroPart_sub, jordanZeroPart_add, jordanZeroPart_smul,
    jordanZeroPart_axis_mul, hbb₀, hbb₂, hbx₀_b₀, hbx₀_b₂, hb₀x₀, hb₂x₀,
    smul_zero, add_zero, zero_add, sub_zero] at h1
  have hcomb : B b x₀ • (1 - B a b) • b₀ + B b x₀ • B a b • b₀ = B b x₀ • b₀ := by
    simp only [smul_smul, ← add_smul]; congr 1; ring
  linear_combination (norm := abel) h1 + hcomb

/-- The $0$-part identity for $x_{1/2} \in A_{1/2}(a)$:
$(1 - B(a, b)) (b_{1/2} x_{1/2})_0 - 2 (b_{1/2} x_{1/2})_0 b_0 + B(b, x_{1/2}) b_0
  - 2 (b_{1/2} (x_{1/2} b_0))_0 = 0$. -/
theorem lemmaQ_part5a {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    (1 - B a b) • jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * x₂) -
      (2 : K) • (jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * x₂) *
        jordanZeroPart ha.isPrimitiveAxis b) +
      B b x₂ • jordanZeroPart ha.isPrimitiveAxis b -
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) = 0 := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h1 := congrArg (jordanZeroPart ha.isPrimitiveAxis) (lemmaQ_part1 hB ha hb x₂)
  have hbb₀ := jordanZeroPart_b_mul_bZero hB ha hb
  have hbb₂ := jordanZeroPart_b_mul_bHalf hB ha hb
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hb₀ : b₀ ∈ eigenspace K a 0 := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ : b₂ ∈ eigenspace K a 2⁻¹ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have hbx₂_b₀ : jordanZeroPart ha.isPrimitiveAxis ((b * x₂) * b₀) =
      jordanZeroPart ha.isPrimitiveAxis (b₂ * x₂) * b₀ := by
    rw [b_mul_mem_half hB ha hx₂, add_mul, add_mul, smul_mul_assoc, jordanZeroPart_add,
      jordanZeroPart_add, jordanZeroPart_smul,
      jordanZeroPart_eq_zero_of_mem_half ha (half_mul_zero_mem ha hx₂ hb₀), smul_zero, zero_add,
      jordanZeroPart_eq_zero_of_mem_half ha
        (half_mul_zero_mem ha (zero_mul_half_mem ha hb₀ hx₂) hb₀), zero_add,
      half_mul_half_mul_zero ha hb₂ hx₂ hb₀,
      jordanZeroPart_eq_self_of_mem_zero ha.isPrimitiveAxis
        (zero_mul_zero_mem ha (jordanZeroPart_mem ha.isPrimitiveAxis _) hb₀)]
  have hbx₂_b₂ : jordanZeroPart ha.isPrimitiveAxis ((b * x₂) * b₂) =
      (2⁻¹ * B a b) • jordanZeroPart ha.isPrimitiveAxis (b₂ * x₂) +
      jordanZeroPart ha.isPrimitiveAxis (b₂ * (x₂ * b₀)) := by
    have hthird : jordanZeroPart ha.isPrimitiveAxis ((b₂ * x₂) * b₂) = 0 := by
      rw [half_mul_half_eq hB ha hb₂ hx₂, add_mul, smul_mul_assoc,
        axis_mul_of_mem_half hb₂, smul_smul, jordanZeroPart_add, jordanZeroPart_smul,
        jordanZeroPart_jordanEtaPart, smul_zero, zero_add,
        jordanZeroPart_eq_zero_of_mem_half ha
          (zero_mul_half_mem ha (jordanZeroPart_mem ha.isPrimitiveAxis _) hb₂)]
    rw [b_mul_mem_half hB ha hx₂, add_mul, add_mul, smul_mul_assoc, jordanZeroPart_add,
      jordanZeroPart_add, jordanZeroPart_smul, hthird, add_zero, mul_comm x₂ b₂,
      mul_comm (b₀ * x₂) b₂, mul_comm b₀ x₂]
  have hb₀x₂ : jordanZeroPart ha.isPrimitiveAxis (b₀ * x₂) = 0 :=
    jordanZeroPart_eq_zero_of_mem_half ha (zero_mul_half_mem ha hb₀ hx₂)
  simp only [jordanZeroPart_zero, jordanZeroPart_sub, jordanZeroPart_add, jordanZeroPart_smul,
    jordanZeroPart_axis_mul, hbb₀, hbb₂, hbx₂_b₀, hbx₂_b₂, hb₀x₂,
    smul_zero, add_zero, zero_add, sub_zero] at h1
  have hsc1 : (2 : K) • ((2⁻¹ * B a b) • jordanZeroPart ha.isPrimitiveAxis (b₂ * x₂)) =
      B a b • jordanZeroPart ha.isPrimitiveAxis (b₂ * x₂) := by
    rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  have hsc2 : B b x₂ • (1 - B a b) • b₀ + B b x₂ • B a b • b₀ = B b x₂ • b₀ := by
    simp only [smul_smul, ← add_smul]; congr 1; ring
  rw [smul_add, hsc1] at h1; rw [sub_smul, one_smul]
  linear_combination (norm := abel) -h1 - hsc2

/-- The $1/2$-part identity for $x_{1/2} \in A_{1/2}(a)$:
$2^{-1} B(a, b)(1 - B(a, b)) x_{1/2} - 2 (b_{1/2} x_{1/2})_0 b_{1/2}
  + 2^{-1} B(b, x_{1/2}) b_{1/2} - 2 (x_{1/2} b_0) b_0 + (1 - 2 B(a, b)) x_{1/2} b_0 = 0$. -/
theorem lemmaQ_part5b {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    (2⁻¹ * B a b * (1 - B a b)) • x₂ -
      (2 : K) • (jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * x₂) *
        jordanEtaPart ha.isPrimitiveAxis b) +
      (2⁻¹ * B b x₂) • jordanEtaPart ha.isPrimitiveAxis b -
      (2 : K) • ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) *
        jordanZeroPart ha.isPrimitiveAxis b) +
      (1 - 2 * B a b) • (x₂ * jordanZeroPart ha.isPrimitiveAxis b) = 0 := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h1 := congrArg (jordanEtaPart ha.isPrimitiveAxis) (lemmaQ_part1 hB ha hb x₂)
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hb₀ : b₀ ∈ eigenspace K a 0 := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ : b₂ ∈ eigenspace K a 2⁻¹ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have hbx₂_half : jordanEtaPart ha.isPrimitiveAxis (b * x₂) =
      (2⁻¹ * B a b) • x₂ + x₂ * b₀ := by
    rw [b_mul_mem_half hB ha hx₂, jordanEtaPart_add, jordanEtaPart_add, jordanEtaPart_smul,
      jordanEtaPart_eq_self_of_mem_half ha hx₂,
      jordanEtaPart_eq_self_of_mem_half ha (zero_mul_half_mem ha hb₀ hx₂),
      jordanEtaPart_half_mul_half ha hb₂ hx₂, add_zero, mul_comm b₀ x₂]
  have hbb₀ : jordanEtaPart ha.isPrimitiveAxis (b * b₀) = (2⁻¹ * (1 - B a b)) • b₂ := by
    rw [b_mul_bZero hB ha, jordanEtaPart_add,
      jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis (zero_mul_zero_mem ha hb₀ hb₀),
      zero_add, lemmaQ_part3e hB ha hb, jordanEtaPart_smul, jordanEtaPart_jordanEtaPart]
  have hbb₂ : jordanEtaPart ha.isPrimitiveAxis (b * b₂) = (2⁻¹ : K) • b₂ := by
    rw [b_mul_bHalf hB ha, jordanEtaPart_add, jordanEtaPart_add, jordanEtaPart_smul,
      jordanEtaPart_jordanEtaPart, mul_comm b₀ b₂, lemmaQ_part3e hB ha hb, jordanEtaPart_smul,
      jordanEtaPart_jordanEtaPart, jordanEtaPart_half_mul_half ha hb₂ hb₂, add_zero, ← add_smul]
    congr 1; ring
  have hbx₂_b₀ : jordanEtaPart ha.isPrimitiveAxis ((b * x₂) * b₀) =
      (2⁻¹ * B a b) • (x₂ * b₀) + (x₂ * b₀) * b₀ := by
    rw [b_mul_mem_half hB ha hx₂, add_mul, add_mul, smul_mul_assoc, jordanEtaPart_add,
      jordanEtaPart_add, jordanEtaPart_smul,
      jordanEtaPart_eq_self_of_mem_half ha (half_mul_zero_mem ha hx₂ hb₀), mul_comm b₀ x₂,
      jordanEtaPart_eq_self_of_mem_half ha
        (half_mul_zero_mem ha (half_mul_zero_mem ha hx₂ hb₀) hb₀),
      half_mul_half_mul_zero ha hb₂ hx₂ hb₀,
      jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis
        (zero_mul_zero_mem ha (jordanZeroPart_mem ha.isPrimitiveAxis _) hb₀), add_zero]
  have hbx₂_b₂ : jordanEtaPart ha.isPrimitiveAxis ((b * x₂) * b₂) =
      (4⁻¹ * B b x₂) • b₂ + jordanZeroPart ha.isPrimitiveAxis (b₂ * x₂) * b₂ := by
    have h1' : jordanEtaPart ha.isPrimitiveAxis ((b₂ * x₂) * b₂) =
        (4⁻¹ * B b x₂) • b₂ + jordanZeroPart ha.isPrimitiveAxis (b₂ * x₂) * b₂ := by
      nth_rw 1 [half_mul_half_eq' hB ha hb₂ hx₂]
      rw [← frobenius_eq_etaPart_of_mem_half hB ha b hx₂, add_mul, smul_mul_assoc,
        axis_mul_of_mem_half hb₂, smul_smul, mul_comm (2⁻¹ : K), mul_assoc,
        two_inv_mul_two_inv, mul_comm (B b x₂), jordanEtaPart_add, jordanEtaPart_smul,
        jordanEtaPart_jordanEtaPart,
        jordanEtaPart_eq_self_of_mem_half ha
          (zero_mul_half_mem ha (jordanZeroPart_mem ha.isPrimitiveAxis _) hb₂)]
    rw [b_mul_mem_half hB ha hx₂, add_mul, add_mul, smul_mul_assoc, jordanEtaPart_add,
      jordanEtaPart_add, jordanEtaPart_smul, jordanEtaPart_half_mul_half ha hx₂ hb₂, smul_zero,
      zero_add, jordanEtaPart_half_mul_half ha (zero_mul_half_mem ha hb₀ hx₂) hb₂, zero_add, h1']
  simp only [jordanEtaPart_zero, jordanEtaPart_sub, jordanEtaPart_add, jordanEtaPart_smul,
    jordanEtaPart_axis_mul, jordanEtaPart_eq_self_of_mem_half ha hx₂,
    jordanEtaPart_half_mul_half ha hb₂ hx₂, hbx₂_half, hbb₀, hbb₂, hbx₂_b₀, hbx₂_b₂,
    mul_comm b₀ x₂, jordanEtaPart_eq_self_of_mem_half ha (half_mul_zero_mem ha hx₂ hb₀),
    add_zero, smul_add, smul_smul, ← mul_assoc, two_mul_four_inv] at h1
  have hc1 : (2⁻¹ * B a b * (1 - B a b) : K) =
      B a b * 2⁻¹ - 2 * B a b * 2⁻¹ * 2⁻¹ * B a b := by field_simp
  have hc2 : (2⁻¹ * B b x₂ : K) =
      B a b * B b x₂ * 2⁻¹ + B b x₂ * 2⁻¹ * (1 - B a b) + B b x₂ * 2⁻¹ - 2⁻¹ * B b x₂ := by
    field_simp; ring
  have hc3 : (1 - 2 * B a b : K) = -(2 * B a b * 2⁻¹) + 1 - 2 * 2⁻¹ * B a b := by
    field_simp; ring
  have hstep : (2⁻¹ * B a b * (1 - B a b)) • x₂ -
      (2 : K) • (jordanZeroPart ha.isPrimitiveAxis (b₂ * x₂) * b₂) + (2⁻¹ * B b x₂) • b₂ -
      (2 : K) • ((x₂ * b₀) * b₀) + (1 - 2 * B a b) • (x₂ * b₀) =
      (B a b * 2⁻¹) • x₂ + (B a b * B b x₂ * 2⁻¹) • b₂ -
        ((2 * B a b * 2⁻¹ * 2⁻¹ * B a b) • x₂ + (2 * B a b * 2⁻¹) • (x₂ * b₀)) + x₂ * b₀ +
        (B b x₂ * 2⁻¹ * (1 - B a b)) • b₂ -
        ((2 * 2⁻¹ * B a b) • (x₂ * b₀) + (2 : K) • ((x₂ * b₀) * b₀)) +
        (B b x₂ * 2⁻¹) • b₂ -
        ((2⁻¹ * B b x₂) • b₂ + (2 : K) • (jordanZeroPart ha.isPrimitiveAxis (b₂ * x₂) * b₂)) := by
    rw [hc1, hc2, hc3]; module
  rw [hstep]; exact h1.symm

end LemmaQ

/-! ### 2. Lemma 4.2 -/

section LemmaP

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

/-- Seress associativity in expanded form:
$a (x (y + B(a, y) a - 2 a y)) = (a x) (y + B(a, y) a - 2 a y)$ for all $x, y \in A$. -/
theorem lemmaP_part1 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) (x y : A) :
    a * (x * (y + B a y • a - (2 : K) • (a * y))) =
      (a * x) * (y + B a y • a - (2 : K) • (a * y)) := by
  rw [show y + B a y • a - (2 : K) • (a * y) = jordanZeroPart ha.isPrimitiveAxis y by
    rw [jordanZeroPart_eq hB ha y]; abel]
  exact axis_mul_mul_of_mem_zero ha x (jordanZeroPart_mem ha.isPrimitiveAxis y)

/-- Simplified Seress associativity:
$a (x y) - 2 a ((a y) x) = (a x) y - 2 (a x) (a y)$ for all $x, y \in A$. -/
theorem lemmaP_part1' {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsJordanHalfAxis B a) (x y : A) :
    a * (x * y) - (2 : K) • (a * ((a * y) * x)) =
      (a * x) * y - (2 : K) • ((a * x) * (a * y)) := by
  have h1 := lemmaP_part1 hB ha x y
  simp only [mul_sub, mul_add, mul_smul_comm] at h1
  rw [show a * (x * a) = (a * x) * a by rw [mul_comm x a, mul_comm (a * x) a],
    mul_comm x (a * y)] at h1
  linear_combination (norm := abel) h1

/-- Master expansion of the simplified Seress identity applied to `b` after substituting
$b = B(a, b) a + b_0 + b_{1/2}$ and subtracting $B(a, b)^2$ times the same identity for `a`. -/
theorem lemmaP_part2 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b) (x y : A) :
    (B a b * (1 - B a b)) • (a * (x * y)) +
      jordanZeroPart ha.isPrimitiveAxis b * (x * y) +
      jordanEtaPart ha.isPrimitiveAxis b * (x * y) -
      (2 : K) • (B a b • (jordanZeroPart ha.isPrimitiveAxis b * ((a * y) * x)) +
        B a b • (jordanEtaPart ha.isPrimitiveAxis b * ((a * y) * x))) -
      (2 : K) • (B a b • (a * ((jordanZeroPart ha.isPrimitiveAxis b * y) * x)) +
        jordanZeroPart ha.isPrimitiveAxis b * ((jordanZeroPart ha.isPrimitiveAxis b * y) * x) +
        jordanEtaPart ha.isPrimitiveAxis b * ((jordanZeroPart ha.isPrimitiveAxis b * y) * x) +
        B a b • (a * ((jordanEtaPart ha.isPrimitiveAxis b * y) * x)) +
        jordanZeroPart ha.isPrimitiveAxis b * ((jordanEtaPart ha.isPrimitiveAxis b * y) * x) +
        jordanEtaPart ha.isPrimitiveAxis b * ((jordanEtaPart ha.isPrimitiveAxis b * y) * x)) =
    (B a b * (1 - B a b)) • ((a * x) * y) +
      (jordanZeroPart ha.isPrimitiveAxis b * x) * y +
      (jordanEtaPart ha.isPrimitiveAxis b * x) * y -
      (2 : K) • (B a b • ((a * x) * (jordanZeroPart ha.isPrimitiveAxis b * y)) +
        B a b • ((a * x) * (jordanEtaPart ha.isPrimitiveAxis b * y))) -
      (2 : K) • (B a b • ((jordanZeroPart ha.isPrimitiveAxis b * x) * (a * y)) +
        (jordanZeroPart ha.isPrimitiveAxis b * x) * (jordanZeroPart ha.isPrimitiveAxis b * y) +
        (jordanZeroPart ha.isPrimitiveAxis b * x) * (jordanEtaPart ha.isPrimitiveAxis b * y)) -
      (2 : K) • (B a b • ((jordanEtaPart ha.isPrimitiveAxis b * x) * (a * y)) +
        (jordanEtaPart ha.isPrimitiveAxis b * x) * (jordanZeroPart ha.isPrimitiveAxis b * y) +
        (jordanEtaPart ha.isPrimitiveAxis b * x) * (jordanEtaPart ha.isPrimitiveAxis b * y)) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have hbp := lemmaP_part1' hB hb x y
  have hap := congrArg ((B a b * B a b) • ·) (lemmaP_part1' hB ha x y)
  rw [eq_frobenius_add_jordanParts hB ha b] at hbp
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add, smul_smul]
    at hbp hap ⊢
  have hsub := congrArg₂ (· - ·) hbp hap
  rw [show B a b * (1 - B a b) = B a b - B a b * B a b by ring, sub_smul, sub_smul]
  rw [show (2 : K) * (B a b * B a b) = B a b * B a b * 2 by ring] at hsub
  linear_combination (norm := abel) hsub

/-- For $x_0 \in A_0(a)$,
$(1 - B(a, b)) (b_{1/2} x_0) - 2 b_{1/2} (x_0 b_0) + 2 (b_{1/2} x_0) b_0 = 0$. -/
theorem lemmaP_part3 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) :
    (1 - B a b) • (jordanEtaPart ha.isPrimitiveAxis b * x₀) -
      (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b * (x₀ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (2 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₀) *
        jordanZeroPart ha.isPrimitiveAxis b) = 0 := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hp := lemmaP_part2 hB ha hb x₀ a
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hb₀ : b₀ ∈ eigenspace K a 0 := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ : b₂ ∈ eigenspace K a 2⁻¹ := jordanEtaPart_mem ha.isPrimitiveAxis b
  simp only [mul_axis_of_mem_zero hx₀, axis_mul_of_mem_zero hx₀, ha.mul_self,
    mul_axis_of_mem_zero hb₀, mul_axis_of_mem_half hb₂,
    mul_axis_of_mem_zero (zero_mul_zero_mem ha hb₀ hx₀),
    mul_axis_of_mem_half (half_mul_zero_mem ha hb₂ hx₀),
    axis_mul_of_mem_half (half_mul_zero_mem ha hb₂ hx₀), zero_mul, mul_zero,
    smul_mul_assoc, mul_smul_comm, smul_zero, add_zero, zero_add, sub_zero] at hp
  have hp2 := congrArg ((2 : K) • ·) hp
  simp only [smul_sub, smul_add, smul_neg, smul_smul, zero_sub, ← mul_assoc,
    mul_comm b₀ (b₂ * x₀), mul_comm (b₂ * x₀) b₂, mul_comm b₀ x₀, mul_comm (x₀ * b₀) b₂] at hp2
  rw [show (2 : K) * 2 * B a b * 2⁻¹ * 2⁻¹ = B a b by field_simp,
    show (2 : K) * 2 * B a b * 2⁻¹ = 2 * B a b by field_simp,
    show (2 : K) * 2 * 2⁻¹ = 2 by field_simp, mul_inv_cancel₀ h2, one_smul,
    two_mul, add_smul] at hp2
  rw [sub_smul, one_smul]; linear_combination (norm := abel) -hp2

/-- For $y_{1/2} \in A_{1/2}(a)$,
$2^{-1} B(a, b)(1 - B(a, b)) y_{1/2} - 2 b_{1/2} (y_{1/2} b_{1/2})_0
  + 2^{-1} B(b, y_{1/2}) b_{1/2} + 2 (y_{1/2} b_0) b_0 - y_{1/2} b_0 = 0$. -/
theorem lemmaP_part4a {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (2⁻¹ * B a b * (1 - B a b)) • y₂ -
      (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        jordanZeroPart ha.isPrimitiveAxis (y₂ * jordanEtaPart ha.isPrimitiveAxis b)) +
      (2⁻¹ * B b y₂) • jordanEtaPart ha.isPrimitiveAxis b +
      (2 : K) • ((y₂ * jordanZeroPart ha.isPrimitiveAxis b) *
        jordanZeroPart ha.isPrimitiveAxis b) -
      y₂ * jordanZeroPart ha.isPrimitiveAxis b = 0 := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have hp := congrArg (jordanEtaPart ha.isPrimitiveAxis) (lemmaP_part2 hB ha hb a y₂)
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hb₀ : b₀ ∈ eigenspace K a 0 := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ : b₂ ∈ eigenspace K a 2⁻¹ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have hy₂b₀ : y₂ * b₀ ∈ eigenspace K a 2⁻¹ := half_mul_zero_mem ha hy₂ hb₀
  have hb₂y₂_a : (b₂ * y₂) * a = (2⁻¹ * B b y₂) • a := by
    rw [mul_comm, axis_mul_half_mul_half hB ha hb₂ hy₂, frobenius_axis_half_mul_half hB hb₂,
      frobenius_eq_etaPart_of_mem_half hB ha b hy₂]
  have hb₂_b₂y₂ : jordanEtaPart ha.isPrimitiveAxis (b₂ * (b₂ * y₂)) =
      (4⁻¹ * B b y₂) • b₂ + b₂ * jordanZeroPart ha.isPrimitiveAxis (y₂ * b₂) := by
    nth_rw 1 [half_mul_half_eq' hB ha hb₂ hy₂]
    rw [← frobenius_eq_etaPart_of_mem_half hB ha b hy₂, mul_add, mul_smul_comm,
      mul_axis_of_mem_half hb₂, smul_smul, mul_comm (2⁻¹ : K), mul_assoc, two_inv_mul_two_inv,
      mul_comm (B b y₂), jordanEtaPart_add, jordanEtaPart_smul, jordanEtaPart_jordanEtaPart,
      jordanEtaPart_eq_self_of_mem_half ha
        (half_mul_zero_mem ha hb₂ (jordanZeroPart_mem ha.isPrimitiveAxis _)), mul_comm b₂ y₂]
  simp only [axis_mul_of_mem_half hy₂, mul_axis_of_mem_half hy₂, ha.mul_self,
    mul_axis_of_mem_zero hb₀, mul_axis_of_mem_half hb₂, hb₂y₂_a, zero_mul,
    smul_mul_assoc, mul_smul_comm, mul_comm b₀ y₂, mul_axis_of_mem_half hy₂b₀,
    mul_comm b₀ (y₂ * b₀), jordanEtaPart_sub, jordanEtaPart_add, jordanEtaPart_smul,
    jordanEtaPart_axis_mul, jordanEtaPart_self, jordanEtaPart_eq_self_of_mem_half ha hb₂,
    jordanEtaPart_eq_self_of_mem_half ha hy₂, jordanEtaPart_eq_self_of_mem_half ha hy₂b₀,
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_zero_mem ha hy₂b₀ hb₀),
    jordanEtaPart_half_mul_half ha hb₂ hy₂, jordanEtaPart_half_mul_half ha hb₂ hy₂b₀,
    hb₂_b₂y₂, smul_zero, add_zero, zero_add, sub_zero] at hp
  have hp2 := congrArg ((2 : K) • ·) hp
  simp only [smul_sub, smul_add, smul_smul, ← mul_assoc] at hp2
  rw [show (2 : K) * B a b * (1 - B a b) * 2⁻¹ * 2⁻¹ = 2⁻¹ * B a b * (1 - B a b) by field_simp,
    show (2 : K) * B a b * (1 - B a b) * 2⁻¹ = B a b * (1 - B a b) by field_simp,
    show (2 : K) * 2 * B a b * 2⁻¹ * 2⁻¹ = B a b by field_simp,
    show (2 : K) * 2 * B a b * 2⁻¹ = 2 * B a b by field_simp,
    show (2 : K) * 2 * 2⁻¹ * B b y₂ * 2⁻¹ = B b y₂ by field_simp,
    show (2 : K) * 2 * 2⁻¹ * 4⁻¹ * B b y₂ = 2⁻¹ * B b y₂ by field_simp; ring,
    show (2 : K) * 2 * 2⁻¹ = 2 by field_simp, mul_inv_cancel₀ h2, one_smul,
    two_mul (B a b), add_smul] at hp2
  have hsub : (B a b * (1 - B a b) - 2⁻¹ * B a b * (1 - B a b)) • y₂ -
      (2 : K) • (b₂ * jordanZeroPart ha.isPrimitiveAxis (y₂ * b₂)) +
      (B b y₂ - 2⁻¹ * B b y₂) • b₂ + (2 : K) • ((y₂ * b₀) * b₀) - y₂ * b₀ = 0 := by
    rw [sub_smul, sub_smul]; linear_combination (norm := abel) -hp2
  rwa [show (B a b * (1 - B a b) - 2⁻¹ * B a b * (1 - B a b) : K) =
      2⁻¹ * B a b * (1 - B a b) by field_simp; ring,
    show (B b y₂ - 2⁻¹ * B b y₂ : K) = 2⁻¹ * B b y₂ by field_simp; ring] at hsub

/-- For $x_{1/2} \in A_{1/2}(a)$, $(x_{1/2} b_0) b_0 = 2^{-1}(1 - B(a, b)) (x_{1/2} b_0)$. -/
theorem lemmaP_part4b {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    (x₂ * jordanZeroPart ha.isPrimitiveAxis b) * jordanZeroPart ha.isPrimitiveAxis b =
      (2⁻¹ * (1 - B a b)) • (x₂ * jordanZeroPart ha.isPrimitiveAxis b) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h4a := lemmaP_part4a hB ha hb hx₂
  have hq5b := lemmaQ_part5b hB ha hb hx₂
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  rw [mul_comm x₂ b₂, mul_comm b₂ (jordanZeroPart ha.isPrimitiveAxis (b₂ * x₂))] at h4a
  have hsub : (4 : K) • ((x₂ * b₀) * b₀) = (2 * (1 - B a b)) • (x₂ * b₀) := by
    have h4z : (4 : K) • ((x₂ * b₀) * b₀) =
        (2 : K) • ((x₂ * b₀) * b₀) + (2 : K) • ((x₂ * b₀) * b₀) := by module
    have h2c : (2 * (1 - B a b) : K) • (x₂ * b₀) =
        x₂ * b₀ + (1 - 2 * B a b) • (x₂ * b₀) := by module
    rw [h4z, h2c]; linear_combination (norm := abel) h4a - hq5b
  have hinv := congrArg ((4⁻¹ : K) • ·) hsub
  simp only [smul_smul, inv_mul_cancel₀ h4, one_smul] at hinv
  rw [hinv]; congr 1; field_simp; ring

/-- For $x_{1/2} \in A_{1/2}(a)$,
$b_{1/2} (b_{1/2} x_{1/2})_0 = 4^{-1} B(a, b)(1 - B(a, b)) x_{1/2}
  - 2^{-1} B(a, b) (x_{1/2} b_0) + 4^{-1} B(b, x_{1/2}) b_{1/2}$. -/
theorem lemmaP_part4c {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    jordanEtaPart ha.isPrimitiveAxis b *
      jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * x₂) =
      (4⁻¹ * B a b * (1 - B a b)) • x₂ -
      (2⁻¹ * B a b) • (x₂ * jordanZeroPart ha.isPrimitiveAxis b) +
      (4⁻¹ * B b x₂) • jordanEtaPart ha.isPrimitiveAxis b := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have hq5b := lemmaQ_part5b hB ha hb hx₂
  have h4b := lemmaP_part4b hB ha hb hx₂
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  rw [h4b, mul_comm (jordanZeroPart ha.isPrimitiveAxis (b₂ * x₂)) b₂] at hq5b
  have h2eq : (2 : K) • (b₂ * jordanZeroPart ha.isPrimitiveAxis (b₂ * x₂)) =
      (2⁻¹ * B a b * (1 - B a b)) • x₂ - B a b • (x₂ * b₀) + (2⁻¹ * B b x₂) • b₂ := by
    have hc : (2 : K) • ((2⁻¹ * (1 - B a b)) • (x₂ * b₀)) - (1 - 2 * B a b) • (x₂ * b₀) =
        B a b • (x₂ * b₀) := by rw [smul_smul, ← sub_smul]; congr 1; field_simp; ring
    linear_combination (norm := abel) -hq5b - hc
  have hinv := congrArg ((2⁻¹ : K) • ·) h2eq
  simp only [smul_add, smul_sub, smul_smul, inv_mul_cancel₀ h2, one_smul] at hinv
  rw [hinv]
  have hc1 : (2⁻¹ : K) * (2⁻¹ * B a b * (1 - B a b)) = 4⁻¹ * B a b * (1 - B a b) := by
    field_simp; ring
  have hc2 : (2⁻¹ : K) * (2⁻¹ * B b x₂) = 4⁻¹ * B b x₂ := by field_simp; ring
  rw [hc1, hc2]

/-- For $x_{1/2} \in A_{1/2}(a)$,
$b_{1/2} (b_{1/2} x_{1/2}) = 4^{-1} B(a, b)(1 - B(a, b)) x_{1/2}
  - 2^{-1} B(a, b) (x_{1/2} b_0) + 2^{-1} B(b, x_{1/2}) b_{1/2}$. -/
theorem lemmaP_part4d {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    jordanEtaPart ha.isPrimitiveAxis b * (jordanEtaPart ha.isPrimitiveAxis b * x₂) =
      (4⁻¹ * B a b * (1 - B a b)) • x₂ -
      (2⁻¹ * B a b) • (x₂ * jordanZeroPart ha.isPrimitiveAxis b) +
      (2⁻¹ * B b x₂) • jordanEtaPart ha.isPrimitiveAxis b := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h4c := lemmaP_part4c hB ha hb hx₂
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hb₂ := jordanEtaPart_mem ha.isPrimitiveAxis b
  nth_rw 1 [half_mul_half_eq' hB ha hb₂ hx₂]
  rw [← frobenius_eq_etaPart_of_mem_half hB ha b hx₂, mul_add, mul_smul_comm,
    mul_axis_of_mem_half hb₂, smul_smul, h4c]
  have hc : (2⁻¹ * B b x₂ * 2⁻¹ : K) • b₂ + (4⁻¹ * B b x₂) • b₂ = (2⁻¹ * B b x₂) • b₂ := by
    rw [← add_smul]; congr 1; field_simp; ring
  linear_combination (norm := abel) hc

/-- For $x_{1/2} \in A_{1/2}(a)$,
$(1 - B(a, b)) (b_{1/2} x_{1/2})_0 - 2 (b_{1/2} x_{1/2}) b_0 + 2 (b_{1/2} (x_{1/2} b_0))_0 = 0$. -/
theorem lemmaP_part5a {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    (1 - B a b) • jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * x₂) -
      (2 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) *
        jordanZeroPart ha.isPrimitiveAxis b) +
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) = 0 := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hp := congrArg (jordanZeroPart ha.isPrimitiveAxis) (lemmaP_part2 hB ha hb x₂ a)
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hb₀ : b₀ ∈ eigenspace K a 0 := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ : b₂ ∈ eigenspace K a 2⁻¹ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have hb₀_b₂x₂ : jordanZeroPart ha.isPrimitiveAxis (b₀ * (b₂ * x₂)) = (b₂ * x₂) * b₀ := by
    rw [mul_comm b₀, half_mul_half_mul_zero ha hb₂ hx₂ hb₀,
      jordanZeroPart_eq_self_of_mem_zero ha.isPrimitiveAxis
        (zero_mul_zero_mem ha (jordanZeroPart_mem ha.isPrimitiveAxis _) hb₀)]
  have hb₂_b₂x₂ : jordanZeroPart ha.isPrimitiveAxis (b₂ * (b₂ * x₂)) = 0 := by
    rw [lemmaP_part4d hB ha hb hx₂, jordanZeroPart_add, jordanZeroPart_sub, jordanZeroPart_smul,
      jordanZeroPart_smul, jordanZeroPart_smul, jordanZeroPart_eq_zero_of_mem_half ha hx₂,
      jordanZeroPart_eq_zero_of_mem_half ha (half_mul_zero_mem ha hx₂ hb₀),
      jordanZeroPart_jordanEtaPart, smul_zero, smul_zero, smul_zero, sub_zero, add_zero]
  simp only [mul_axis_of_mem_half hx₂, axis_mul_of_mem_half hx₂, ha.mul_self,
    mul_axis_of_mem_zero hb₀, mul_axis_of_mem_half hb₂, zero_mul, mul_zero, smul_mul_assoc,
    mul_smul_comm, jordanZeroPart_sub, jordanZeroPart_add, jordanZeroPart_smul,
    jordanZeroPart_axis_mul, jordanZeroPart_mul_axis', jordanZeroPart_eq_zero_of_mem_half ha hx₂,
    hb₀_b₂x₂, hb₂_b₂x₂, mul_comm x₂ b₂, mul_comm b₀ x₂, mul_comm (x₂ * b₀) b₂,
    jordanZeroPart_eq_zero_of_mem_half ha (half_mul_zero_mem ha hx₂ hb₀),
    mul_comm (b₂ * x₂) b₂, smul_zero, add_zero, zero_add, sub_zero] at hp
  have hp2 := congrArg ((2 : K) • ·) hp
  simp only [smul_sub, smul_neg, smul_smul, zero_sub, ← mul_assoc] at hp2
  have hc4 : (2 : K) * 2 * B a b * 2⁻¹ * 2⁻¹ = B a b := by field_simp
  have hc2 : (2 : K) * 2 * B a b * 2⁻¹ = 2 * B a b := by field_simp
  have hc3 : (2 : K) * 2 * 2⁻¹ = 2 := by field_simp
  have hc1 : (2 : K) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  rw [hc4, hc2, hc3, hc1, one_smul, two_mul, add_smul] at hp2
  rw [sub_smul, one_smul]
  linear_combination (norm := abel) hp2

/-- For $x_{1/2} \in A_{1/2}(a)$, $(b_{1/2} (x_{1/2} b_0))_0 = 4^{-1} B(b, x_{1/2}) b_0$. -/
theorem lemmaP_part5b {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    jordanZeroPart ha.isPrimitiveAxis
      (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) =
      (4⁻¹ * B b x₂) • jordanZeroPart ha.isPrimitiveAxis b := by
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h5a := lemmaP_part5a hB ha hb hx₂
  have hq5a := lemmaQ_part5a hB ha hb hx₂
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  rw [half_mul_half_mul_zero ha (jordanEtaPart_mem ha.isPrimitiveAxis b) hx₂
    (jordanZeroPart_mem ha.isPrimitiveAxis b)] at h5a
  have h4eq : (4 : K) • jordanZeroPart ha.isPrimitiveAxis (b₂ * (x₂ * b₀)) = B b x₂ • b₀ := by
    have h4z : (4 : K) • jordanZeroPart ha.isPrimitiveAxis (b₂ * (x₂ * b₀)) =
        (2 : K) • jordanZeroPart ha.isPrimitiveAxis (b₂ * (x₂ * b₀)) +
        (2 : K) • jordanZeroPart ha.isPrimitiveAxis (b₂ * (x₂ * b₀)) := by module
    rw [h4z]; linear_combination (norm := abel) h5a - hq5a
  simpa only [smul_smul, inv_mul_cancel₀ h4, one_smul] using congrArg ((4⁻¹ : K) • ·) h4eq

/-- For $x_{1/2} \in A_{1/2}(a)$,
$b_{1/2} (x_{1/2} b_0) = 4^{-1} (1 - B(a, b)) B(b, x_{1/2}) a + 4^{-1} B(b, x_{1/2}) b_0$. -/
theorem lemmaP_part5c {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    jordanEtaPart ha.isPrimitiveAxis b * (x₂ * jordanZeroPart ha.isPrimitiveAxis b) =
      (4⁻¹ * (1 - B a b) * B b x₂) • a +
      (4⁻¹ * B b x₂) • jordanZeroPart ha.isPrimitiveAxis b := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  rw [half_mul_half_eq' hB ha (jordanEtaPart_mem ha.isPrimitiveAxis b)
      (half_mul_zero_mem ha hx₂ (jordanZeroPart_mem ha.isPrimitiveAxis b)),
    lemmaP_part5b hB ha hb hx₂]
  have hpair : B b₂ (x₂ * b₀) = (2⁻¹ * (1 - B a b)) * B b x₂ := by
    rw [mul_comm x₂ b₀, frobenius_mul_right hB b₂ b₀ x₂, lemmaQ_part3e hB ha hb,
      LinearMap.map_smul₂, smul_eq_mul, ← frobenius_eq_etaPart_of_mem_half hB ha b hx₂]
  rw [hpair]; congr 2; field_simp; ring

/-- For $x_{1/2} \in A_{1/2}(a)$,
$(b_{1/2} x_{1/2}) b_0 = 2^{-1} (1 - B(a, b)) (b_{1/2} x_{1/2})_0 + 4^{-1} B(b, x_{1/2}) b_0$. -/
theorem lemmaP_part5d {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    (jordanEtaPart ha.isPrimitiveAxis b * x₂) * jordanZeroPart ha.isPrimitiveAxis b =
      (2⁻¹ * (1 - B a b)) •
        jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * x₂) +
      (4⁻¹ * B b x₂) • jordanZeroPart ha.isPrimitiveAxis b := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h5a := lemmaP_part5a hB ha hb hx₂
  rw [lemmaP_part5b hB ha hb hx₂] at h5a
  have h2eq : (2 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) *
      jordanZeroPart ha.isPrimitiveAxis b) =
      (1 - B a b) • jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * x₂) +
      (2 : K) • ((4⁻¹ * B b x₂) • jordanZeroPart ha.isPrimitiveAxis b) := by
    linear_combination (norm := abel) -h5a
  have hinv := congrArg ((2⁻¹ : K) • ·) h2eq
  simp only [smul_add, smul_smul, inv_mul_cancel₀ h2, one_smul] at hinv
  rw [hinv]; congr 2; field_simp

/-- Master Seress expansion specialized to $x_0, y_0 \in A_0(a)$. -/
theorem lemmaP_part6 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanZeroPart ha.isPrimitiveAxis b * (x₀ * y₀) +
      jordanEtaPart ha.isPrimitiveAxis b * (x₀ * y₀) -
      (2 : K) • (jordanZeroPart ha.isPrimitiveAxis b *
          ((jordanZeroPart ha.isPrimitiveAxis b * y₀) * x₀) +
        jordanEtaPart ha.isPrimitiveAxis b *
          ((jordanZeroPart ha.isPrimitiveAxis b * y₀) * x₀) +
        (2⁻¹ * B a b) • ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₀) +
        jordanZeroPart ha.isPrimitiveAxis b *
          ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₀) +
        jordanEtaPart ha.isPrimitiveAxis b *
          ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₀)) =
    (jordanZeroPart ha.isPrimitiveAxis b * x₀) * y₀ +
      (jordanEtaPart ha.isPrimitiveAxis b * x₀) * y₀ -
      (2 : K) • ((jordanZeroPart ha.isPrimitiveAxis b * x₀) *
          (jordanZeroPart ha.isPrimitiveAxis b * y₀) +
        (jordanZeroPart ha.isPrimitiveAxis b * x₀) *
          (jordanEtaPart ha.isPrimitiveAxis b * y₀)) -
      (2 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₀) *
          (jordanZeroPart ha.isPrimitiveAxis b * y₀) +
        (jordanEtaPart ha.isPrimitiveAxis b * x₀) *
          (jordanEtaPart ha.isPrimitiveAxis b * y₀)) := by
  have hp := lemmaP_part2 hB ha hb x₀ y₀
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hb₀ : b₀ ∈ eigenspace K a 0 := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ : b₂ ∈ eigenspace K a 2⁻¹ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have ha_xy : a * (x₀ * y₀) = 0 := axis_mul_of_mem_zero (zero_mul_zero_mem ha hx₀ hy₀)
  have ha_b₀yx : a * ((b₀ * y₀) * x₀) = 0 :=
    axis_mul_of_mem_zero (zero_mul_zero_mem ha (zero_mul_zero_mem ha hb₀ hy₀) hx₀)
  have ha_b₂yx : a * ((b₂ * y₀) * x₀) = (2⁻¹ : K) • ((b₂ * y₀) * x₀) :=
    axis_mul_of_mem_half (half_mul_zero_mem ha (half_mul_zero_mem ha hb₂ hy₀) hx₀)
  simp only [axis_mul_of_mem_zero hx₀, axis_mul_of_mem_zero hy₀, ha_xy, ha_b₀yx, ha_b₂yx,
    zero_mul, mul_zero, smul_zero, smul_smul, mul_comm (B a b) (2⁻¹ : K),
    add_zero, zero_add, sub_zero] at hp
  exact hp

/-- The $1/2$-component of the Seress expansion for $x_0, y_0 \in A_0(a)$. -/
theorem lemmaP_part7 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanEtaPart ha.isPrimitiveAxis b * (x₀ * y₀) +
      (2 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * y₀) *
        (x₀ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (2 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₀) *
        (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) =
    (jordanEtaPart ha.isPrimitiveAxis b * x₀) * y₀ +
      (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        (x₀ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b))) +
      B a b • ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₀) +
      (2 : K) • (((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₀) *
        jordanZeroPart ha.isPrimitiveAxis b) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hp := congrArg (jordanEtaPart ha.isPrimitiveAxis) (lemmaP_part6 hB ha hb hx₀ hy₀)
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hb₀ : b₀ ∈ eigenspace K a 0 := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ : b₂ ∈ eigenspace K a 2⁻¹ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have hb₀x₀ := zero_mul_zero_mem ha hb₀ hx₀
  have hb₀y₀ := zero_mul_zero_mem ha hb₀ hy₀
  have hb₂x₀ := half_mul_zero_mem ha hb₂ hx₀
  have hb₂y₀ := half_mul_zero_mem ha hb₂ hy₀
  have hb₂y₀x₀ := half_mul_zero_mem ha hb₂y₀ hx₀
  simp only [jordanEtaPart_sub, jordanEtaPart_add, jordanEtaPart_smul,
    jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis
      (zero_mul_zero_mem ha hb₀ (zero_mul_zero_mem ha hx₀ hy₀)),
    jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis
      (zero_mul_zero_mem ha hb₀ (zero_mul_zero_mem ha hb₀y₀ hx₀)),
    jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis (zero_mul_zero_mem ha hb₀x₀ hy₀),
    jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis (zero_mul_zero_mem ha hb₀x₀ hb₀y₀),
    jordanEtaPart_half_mul_half ha hb₂ hb₂y₀x₀,
    jordanEtaPart_half_mul_half ha hb₂x₀ hb₂y₀,
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_zero_mem ha hb₂ (zero_mul_zero_mem ha hx₀ hy₀)),
    jordanEtaPart_eq_self_of_mem_half ha
      (half_mul_zero_mem ha hb₂ (zero_mul_zero_mem ha hb₀y₀ hx₀)),
    jordanEtaPart_eq_self_of_mem_half ha hb₂y₀x₀,
    jordanEtaPart_eq_self_of_mem_half ha (zero_mul_half_mem ha hb₀ hb₂y₀x₀),
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_zero_mem ha hb₂x₀ hy₀),
    jordanEtaPart_eq_self_of_mem_half ha (zero_mul_half_mem ha hb₀x₀ hb₂y₀),
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_zero_mem ha hb₂x₀ hb₀y₀),
    add_zero, zero_add] at hp
  simp only [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ h2, one_mul,
    mul_comm b₀ x₀, mul_comm b₀ y₀, mul_comm (x₀ * b₀) (b₂ * y₀), mul_comm (y₀ * b₀) x₀,
    mul_comm b₀ ((b₂ * y₀) * x₀)] at hp
  linear_combination (norm := abel) hp

/-- Antisymmetrized $1/2$-component Seress identity in $x_0, y_0 \in A_0(a)$. -/
theorem lemmaP_part8a {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) (hy₀ : y₀ ∈ eigenspace K a 0) :
    (1 - B a b) • ((jordanEtaPart ha.isPrimitiveAxis b * x₀) * y₀) -
      (1 - B a b) • ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₀) =
    (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        (y₀ * (x₀ * jordanZeroPart ha.isPrimitiveAxis b))) -
      (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        (x₀ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b))) +
      (2 : K) • (((jordanEtaPart ha.isPrimitiveAxis b * x₀) * y₀) *
        jordanZeroPart ha.isPrimitiveAxis b) -
      (2 : K) • (((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₀) *
        jordanZeroPart ha.isPrimitiveAxis b) := by
  have hxy := lemmaP_part7 hB ha hb hx₀ hy₀
  have hyx := lemmaP_part7 hB ha hb hy₀ hx₀
  rw [mul_comm y₀ x₀] at hyx
  rw [sub_smul, sub_smul, one_smul, one_smul]
  linear_combination (norm := abel) hyx - hxy

/-- Symmetrized $1/2$-component Seress identity in $x_0, y_0 \in A_0(a)$. -/
theorem lemmaP_part8b {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) (hy₀ : y₀ ∈ eigenspace K a 0) :
    (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b * (x₀ * y₀)) +
      (4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * y₀) *
        (x₀ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₀) *
        (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) =
    (1 + B a b) • ((jordanEtaPart ha.isPrimitiveAxis b * x₀) * y₀) +
      (1 + B a b) • ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₀) +
      (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        ((y₀ * jordanZeroPart ha.isPrimitiveAxis b) * x₀)) +
      (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        ((x₀ * jordanZeroPart ha.isPrimitiveAxis b) * y₀)) +
      (2 : K) • (((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₀) *
        jordanZeroPart ha.isPrimitiveAxis b) +
      (2 : K) • (((jordanEtaPart ha.isPrimitiveAxis b * x₀) * y₀) *
        jordanZeroPart ha.isPrimitiveAxis b) := by
  have hxy := lemmaP_part7 hB ha hb hx₀ hy₀
  have hyx := lemmaP_part7 hB ha hb hy₀ hx₀
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  rw [mul_comm y₀ x₀, mul_comm y₀ (x₀ * b₀)] at hyx
  rw [mul_comm x₀ (y₀ * b₀)] at hxy
  have hsum := congrArg₂ (· + ·) hxy hyx
  rw [add_smul, add_smul, one_smul, one_smul]
  have h4 : ∀ z : A, (4 : K) • z = (2 : K) • z + (2 : K) • z := fun z ↦ by module
  have h2' : ∀ z : A, (2 : K) • z = z + z := fun z ↦ by module
  rw [h2' (b₂ * (x₀ * y₀)), h4 ((b₂ * y₀) * (x₀ * b₀)), h4 ((b₂ * x₀) * (y₀ * b₀))]
  linear_combination (norm := abel) hsum

/-- The $0$-component of the Seress expansion for $x_0, y_0 \in A_0(a)$. -/
theorem lemmaP_part9 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) (hy₀ : y₀ ∈ eigenspace K a 0) :
    (x₀ * y₀) * jordanZeroPart ha.isPrimitiveAxis b +
      (2 : K) • ((x₀ * jordanZeroPart ha.isPrimitiveAxis b) *
        (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        ((jordanEtaPart ha.isPrimitiveAxis b * x₀) *
          (jordanEtaPart ha.isPrimitiveAxis b * y₀)) =
    y₀ * (x₀ * jordanZeroPart ha.isPrimitiveAxis b) +
      (2 : K) • ((x₀ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) *
        jordanZeroPart ha.isPrimitiveAxis b) +
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₀)) := by
  have hp := congrArg (jordanZeroPart ha.isPrimitiveAxis) (lemmaP_part6 hB ha hb hx₀ hy₀)
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hb₀ : b₀ ∈ eigenspace K a 0 := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ : b₂ ∈ eigenspace K a 2⁻¹ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have hb₀x₀ := zero_mul_zero_mem ha hb₀ hx₀
  have hb₀y₀ := zero_mul_zero_mem ha hb₀ hy₀
  have hb₂x₀ := half_mul_zero_mem ha hb₂ hx₀
  have hb₂y₀ := half_mul_zero_mem ha hb₂ hy₀
  have hb₂y₀x₀ := half_mul_zero_mem ha hb₂y₀ hx₀
  simp only [jordanZeroPart_sub, jordanZeroPart_add, jordanZeroPart_smul,
    jordanZeroPart_eq_self_of_mem_zero ha.isPrimitiveAxis
      (zero_mul_zero_mem ha hb₀ (zero_mul_zero_mem ha hx₀ hy₀)),
    jordanZeroPart_eq_self_of_mem_zero ha.isPrimitiveAxis
      (zero_mul_zero_mem ha hb₀ (zero_mul_zero_mem ha hb₀y₀ hx₀)),
    jordanZeroPart_eq_self_of_mem_zero ha.isPrimitiveAxis (zero_mul_zero_mem ha hb₀x₀ hy₀),
    jordanZeroPart_eq_self_of_mem_zero ha.isPrimitiveAxis (zero_mul_zero_mem ha hb₀x₀ hb₀y₀),
    jordanZeroPart_eq_zero_of_mem_half ha (half_mul_zero_mem ha hb₂ (zero_mul_zero_mem ha hx₀ hy₀)),
    jordanZeroPart_eq_zero_of_mem_half ha
      (half_mul_zero_mem ha hb₂ (zero_mul_zero_mem ha hb₀y₀ hx₀)),
    jordanZeroPart_eq_zero_of_mem_half ha hb₂y₀x₀,
    jordanZeroPart_eq_zero_of_mem_half ha (zero_mul_half_mem ha hb₀ hb₂y₀x₀),
    jordanZeroPart_eq_zero_of_mem_half ha (half_mul_zero_mem ha hb₂x₀ hy₀),
    jordanZeroPart_eq_zero_of_mem_half ha (zero_mul_half_mem ha hb₀x₀ hb₂y₀),
    jordanZeroPart_eq_zero_of_mem_half ha (half_mul_zero_mem ha hb₂x₀ hb₀y₀),
    smul_zero, add_zero, zero_add] at hp
  simp only [smul_add, mul_comm b₀ (x₀ * y₀), mul_comm b₀ x₀, mul_comm b₀ y₀,
    mul_comm (x₀ * b₀) y₀, mul_comm (y₀ * b₀) x₀, mul_comm b₀ (x₀ * (y₀ * b₀))] at hp
  linear_combination (norm := abel) hp

/-- Antisymmetrized $0$-component Seress identity in $x_0, y_0 \in A_0(a)$. -/
theorem lemmaP_part10a {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) (hy₀ : y₀ ∈ eigenspace K a 0) :
    (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          ((jordanEtaPart ha.isPrimitiveAxis b * x₀) * y₀)) -
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₀)) =
    y₀ * (x₀ * jordanZeroPart ha.isPrimitiveAxis b) +
      (2 : K) • ((x₀ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) *
        jordanZeroPart ha.isPrimitiveAxis b) -
      x₀ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b) -
      (2 : K) • ((y₀ * (x₀ * jordanZeroPart ha.isPrimitiveAxis b)) *
        jordanZeroPart ha.isPrimitiveAxis b) := by
  have hxy := lemmaP_part9 hB ha hb hx₀ hy₀
  have hyx := lemmaP_part9 hB ha hb hy₀ hx₀
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  rw [mul_comm y₀ x₀, mul_comm (y₀ * b₀) (x₀ * b₀), mul_comm (b₂ * y₀) (b₂ * x₀)] at hyx
  linear_combination (norm := abel) hxy - hyx

/-- Symmetrized $0$-component Seress identity in $x_0, y_0 \in A_0(a)$. -/
theorem lemmaP_part10b {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) (hy₀ : y₀ ∈ eigenspace K a 0) :
    (4 : K) • ((x₀ * jordanZeroPart ha.isPrimitiveAxis b) *
        (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (4 : K) • jordanZeroPart ha.isPrimitiveAxis
        ((jordanEtaPart ha.isPrimitiveAxis b * x₀) *
          (jordanEtaPart ha.isPrimitiveAxis b * y₀)) -
      y₀ * (x₀ * jordanZeroPart ha.isPrimitiveAxis b) -
      x₀ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b) +
      (x₀ * y₀) * jordanZeroPart ha.isPrimitiveAxis b =
    (2 : K) • ((x₀ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) *
        jordanZeroPart ha.isPrimitiveAxis b) +
      (2 : K) • ((y₀ * (x₀ * jordanZeroPart ha.isPrimitiveAxis b)) *
        jordanZeroPart ha.isPrimitiveAxis b) +
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₀)) +
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          ((jordanEtaPart ha.isPrimitiveAxis b * x₀) * y₀)) -
      (x₀ * y₀) * jordanZeroPart ha.isPrimitiveAxis b := by
  have hxy := lemmaP_part9 hB ha hb hx₀ hy₀
  have hyx := lemmaP_part9 hB ha hb hy₀ hx₀
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  rw [mul_comm y₀ x₀, mul_comm (y₀ * b₀) (x₀ * b₀), mul_comm (b₂ * y₀) (b₂ * x₀)] at hyx
  have h4 : ∀ z : A, (4 : K) • z = (2 : K) • z + (2 : K) • z := fun z ↦ by module
  rw [h4 ((x₀ * b₀) * (y₀ * b₀)), h4 (jordanZeroPart ha.isPrimitiveAxis ((b₂ * x₀) * (b₂ * y₀)))]
  linear_combination (norm := abel) hxy + hyx

end LemmaP

/-! ### 3. Lemma 4.6 -/

section LemmaP1

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

/-- Vanishing of the bilinear polynomial $P_b(x, y) = 0$ for a primitive axis `b` of Jordan
type $1/2$. -/
theorem lemmaP1_part1 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {b : A} (hb : IsJordanHalfAxis B b) (x y : A) :
    (4 : K) • ((b * x) * (b * y)) - (b * x) * y - (b * y) * x -
      B b y • (b * x) - B b x • (b * y) - B b (x * y) • b + b * (x * y) = 0 := by
  have hp := hb.polyP_eq_zero hB x y
  rw [polyP_def] at hp
  linear_combination (norm := abel) hp

/-- Expansion of $4 (b x)(b y)$ along the Peirce decomposition $b = B(a, b) a + b_0 + b_{1/2}$. -/
theorem lemmaP1_part2 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b : A} (ha : IsJordanHalfAxis B a) (x y : A) :
    (4 : K) • ((b * x) * (b * y)) =
      (4 * B a b ^ 2) • ((a * x) * (a * y)) +
      (4 * B a b) • ((a * x) * (y * jordanZeroPart ha.isPrimitiveAxis b)) +
      (4 * B a b) • ((a * y) * (x * jordanZeroPart ha.isPrimitiveAxis b)) +
      (4 * B a b) • ((a * x) * (y * jordanEtaPart ha.isPrimitiveAxis b)) +
      (4 * B a b) • ((a * y) * (x * jordanEtaPart ha.isPrimitiveAxis b)) +
      (4 : K) • ((x * jordanZeroPart ha.isPrimitiveAxis b) *
        (y * jordanZeroPart ha.isPrimitiveAxis b)) +
      (4 : K) • ((x * jordanEtaPart ha.isPrimitiveAxis b) *
        (y * jordanEtaPart ha.isPrimitiveAxis b)) +
      (4 : K) • ((x * jordanZeroPart ha.isPrimitiveAxis b) *
        (y * jordanEtaPart ha.isPrimitiveAxis b)) +
      (4 : K) • ((y * jordanZeroPart ha.isPrimitiveAxis b) *
        (x * jordanEtaPart ha.isPrimitiveAxis b)) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  calc (4 : K) • ((b * x) * (b * y))
      = (4 : K) • (((B a b • a + b₀ + b₂) * x) * ((B a b • a + b₀ + b₂) * y)) := by
          rw [← eq_frobenius_add_jordanParts hB ha b]
    _ = _ := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, sq,
            mul_comm b₀ x, mul_comm b₀ y, mul_comm b₂ x, mul_comm b₂ y,
            mul_comm (x * b₀) (a * y), mul_comm (x * b₂) (a * y), mul_comm (x * b₂) (y * b₀),
            ← mul_assoc]; abel

/-- Expansions of $-(b x) y$ and $-(b y) x$ along $b = B(a, b) a + b_0 + b_{1/2}$. -/
theorem lemmaP1_part3 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b : A} (ha : IsJordanHalfAxis B a) (x y : A) :
    -((b * x) * y) = -B a b • ((a * x) * y) -
      (x * jordanZeroPart ha.isPrimitiveAxis b) * y -
      (x * jordanEtaPart ha.isPrimitiveAxis b) * y ∧
    -((b * y) * x) = -B a b • ((a * y) * x) -
      (y * jordanZeroPart ha.isPrimitiveAxis b) * x -
      (y * jordanEtaPart ha.isPrimitiveAxis b) * x := by
  have h1 : ∀ u v : A, -((b * u) * v) = -B a b • ((a * u) * v) -
      (u * jordanZeroPart ha.isPrimitiveAxis b) * v -
      (u * jordanEtaPart ha.isPrimitiveAxis b) * v := fun u v ↦ by
    have := isScalarTower_of_comm (R := K) (M := A)
    calc -((b * u) * v) = -(((B a b • a + jordanZeroPart ha.isPrimitiveAxis b +
            jordanEtaPart ha.isPrimitiveAxis b) * u) * v) := by
          rw [← eq_frobenius_add_jordanParts hB ha b]
      _ = _ := by
          simp only [add_mul, smul_mul_assoc, mul_comm (jordanZeroPart ha.isPrimitiveAxis b) u,
            mul_comm (jordanEtaPart ha.isPrimitiveAxis b) u, neg_smul]; abel
  exact ⟨h1 x y, h1 y x⟩

/-- Expansions of $-B(b, y)(b x)$ and $-B(b, x)(b y)$ along $b = B(a, b) a + b_0 + b_{1/2}$. -/
theorem lemmaP1_part4 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b : A} (ha : IsJordanHalfAxis B a) (x y : A) :
    -(B b y • (b * x)) = -(B b y * B a b) • (a * x) -
      B b y • (x * jordanZeroPart ha.isPrimitiveAxis b) -
      B b y • (x * jordanEtaPart ha.isPrimitiveAxis b) ∧
    -(B b x • (b * y)) = -(B b x * B a b) • (a * y) -
      B b x • (y * jordanZeroPart ha.isPrimitiveAxis b) -
      B b x • (y * jordanEtaPart ha.isPrimitiveAxis b) := by
  have h1 : ∀ u v : A, -(B b v • (b * u)) = -(B b v * B a b) • (a * u) -
      B b v • (u * jordanZeroPart ha.isPrimitiveAxis b) -
      B b v • (u * jordanEtaPart ha.isPrimitiveAxis b) := fun u v ↦ by
    have := isScalarTower_of_comm (R := K) (M := A)
    calc -(B b v • (b * u)) = -(B b v • ((B a b • a + jordanZeroPart ha.isPrimitiveAxis b +
            jordanEtaPart ha.isPrimitiveAxis b) * u)) := by
          rw [← eq_frobenius_add_jordanParts hB ha b]
      _ = _ := by
          simp only [add_mul, smul_mul_assoc, smul_add, smul_smul, neg_smul,
            mul_comm (jordanZeroPart ha.isPrimitiveAxis b) u,
            mul_comm (jordanEtaPart ha.isPrimitiveAxis b) u]; abel
  exact ⟨h1 x y, h1 y x⟩

/-- Expansion of $-B(b, x y) b + b (x y)$ along $b = B(a, b) a + b_0 + b_{1/2}$. -/
theorem lemmaP1_part5 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b : A} (ha : IsJordanHalfAxis B a) (x y : A) :
    -(B b (x * y) • b) + b * (x * y) =
      -(B b (x * y) * B a b) • a -
      B b (x * y) • jordanZeroPart ha.isPrimitiveAxis b -
      B b (x * y) • jordanEtaPart ha.isPrimitiveAxis b +
      B a b • (a * (x * y)) +
      (x * y) * jordanZeroPart ha.isPrimitiveAxis b +
      (x * y) * jordanEtaPart ha.isPrimitiveAxis b := by
  have := isScalarTower_of_comm (R := K) (M := A)
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  calc -(B b (x * y) • b) + b * (x * y)
      = -(B b (x * y) • (B a b • a + b₀ + b₂)) + (B a b • a + b₀ + b₂) * (x * y) := by
          rw [← eq_frobenius_add_jordanParts hB ha b]
    _ = _ := by
          simp only [add_mul, smul_mul_assoc, smul_add, smul_smul, neg_smul,
            mul_comm b₀ (x * y), mul_comm b₂ (x * y)]; abel

end LemmaP1

/-! ### 4. Lemma 4.8 -/

section LemmaPa0

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

private lemma lemmaPa0_sum {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) :
    ((B a b - 1) • (jordanEtaPart ha.isPrimitiveAxis b * x₀) +
      (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b * (x₀ * jordanZeroPart ha.isPrimitiveAxis b)) -
      (2⁻¹ * B b x₀) • jordanEtaPart ha.isPrimitiveAxis b) +
    ((2 : K) • (jordanEtaPart ha.isPrimitiveAxis b * (jordanEtaPart ha.isPrimitiveAxis b * x₀)) -
      (B a b * B b x₀) • a - B a b • (x₀ * jordanZeroPart ha.isPrimitiveAxis b)) = 0 := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hp := lemmaP1_part1 hB hb x₀ a
  have hba : b * a = B a b • a + (2⁻¹ : K) • jordanEtaPart ha.isPrimitiveAxis b :=
    mul_axis_eq hB ha b
  have hbx₀ := b_mul_mem_zero (b := b) hB ha hx₀
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hb₀ : b₀ ∈ eigenspace K a 0 := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ : b₂ ∈ eigenspace K a 2⁻¹ := jordanEtaPart_mem ha.isPrimitiveAxis b
  rw [hba, hbx₀, mul_axis_of_mem_zero hx₀, map_zero, zero_smul, mul_zero,
    frobenius_axes_symm hB hb ha] at hp
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
    mul_axis_of_mem_half (half_mul_zero_mem ha hb₂ hx₀), axis_mul_of_mem_zero hx₀,
    mul_comm b₀ x₀, mul_axis_of_mem_zero (zero_mul_zero_mem ha hx₀ hb₀),
    mul_comm (x₀ * b₀) b₂, mul_comm (b₂ * x₀) b₂, mul_comm (B b x₀) (B a b),
    four_mul_two_inv, ← mul_assoc, smul_zero, add_zero, zero_add, sub_zero] at hp
  have h42 : (4 : K) * B a b * 2⁻¹ = 2 * B a b := by field_simp; ring
  have hc1 : (B a b - 1 : K) = 2 * B a b - 2⁻¹ - 2⁻¹ - B a b := by field_simp; ring
  have hc2 : (2⁻¹ * B b x₀ : K) = B b x₀ * 2⁻¹ := mul_comm _ _
  rw [h42] at hp
  rw [hc1, hc2]
  have hstep : ((2 * B a b - 2⁻¹ - 2⁻¹ - B a b) • (b₂ * x₀) + (2 : K) • (b₂ * (x₀ * b₀)) -
      (B b x₀ * 2⁻¹) • b₂) +
      ((2 : K) • (b₂ * (b₂ * x₀)) - (B a b * B b x₀) • a - B a b • (x₀ * b₀)) =
      (2 * B a b) • (b₂ * x₀) + ((2 : K) • (b₂ * (x₀ * b₀)) + (2 : K) • (b₂ * (b₂ * x₀))) -
        (2⁻¹ : K) • (b₂ * x₀) - (2⁻¹ : K) • (b₂ * x₀) -
        (B a b • (x₀ * b₀) + B a b • (b₂ * x₀)) -
        ((B a b * B b x₀) • a + (B b x₀ * 2⁻¹) • b₂) := by module
  exact hstep.trans hp

/-- For $x_0 \in A_0(a)$,
$2 b_{1/2} (x_0 b_0) = (1 - B(a, b)) (b_{1/2} x_0) + 2^{-1} B(b, x_0) b_{1/2}$. -/
theorem lemmaPa0_part1 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) :
    (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b * (x₀ * jordanZeroPart ha.isPrimitiveAxis b)) =
      (1 - B a b) • (jordanEtaPart ha.isPrimitiveAxis b * x₀) +
      (2⁻¹ * B b x₀) • jordanEtaPart ha.isPrimitiveAxis b := by
  have hsum := congrArg (jordanEtaPart ha.isPrimitiveAxis) (lemmaPa0_sum hB ha hb hx₀)
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hb₀ : b₀ ∈ eigenspace K a 0 := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ : b₂ ∈ eigenspace K a 2⁻¹ := jordanEtaPart_mem ha.isPrimitiveAxis b
  simp only [jordanEtaPart_zero, jordanEtaPart_add, jordanEtaPart_sub, jordanEtaPart_smul,
    jordanEtaPart_self, jordanEtaPart_eq_self_of_mem_half ha hb₂,
    jordanEtaPart_eq_self_of_mem_half ha (half_mul_zero_mem ha hb₂ hx₀),
    jordanEtaPart_eq_self_of_mem_half ha
      (half_mul_zero_mem ha hb₂ (zero_mul_zero_mem ha hx₀ hb₀)),
    jordanEtaPart_half_mul_half ha hb₂ (half_mul_zero_mem ha hb₂ hx₀),
    jordanEtaPart_eq_zero_of_mem_zero ha.isPrimitiveAxis (zero_mul_zero_mem ha hx₀ hb₀),
    smul_zero, sub_zero, add_zero] at hsum
  rw [sub_smul, one_smul] at hsum ⊢
  linear_combination (norm := abel) hsum

/-- For $x_0 \in A_0(a)$,
$2 b_{1/2} (b_{1/2} x_0) = B(a, b) B(b, x_0) a + B(a, b) (x_0 b_0)$. -/
theorem lemmaPa0_part2 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) :
    (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b * (jordanEtaPart ha.isPrimitiveAxis b * x₀)) =
      (B a b * B b x₀) • a + B a b • (x₀ * jordanZeroPart ha.isPrimitiveAxis b) := by
  have hsum := lemmaPa0_sum hB ha hb hx₀
  rw [lemmaPa0_part1 hB ha hb hx₀, sub_smul, sub_smul, one_smul] at hsum
  linear_combination (norm := abel) hsum

/-- For $x_0 \in A_0(a)$,
$2 (x_0 b_0) b_0 = (1 - B(a, b)) (x_0 b_0) + B(b, x_0) b_0$. -/
theorem lemmaPa0_part3 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) :
    (2 : K) • ((x₀ * jordanZeroPart ha.isPrimitiveAxis b) * jordanZeroPart ha.isPrimitiveAxis b) =
      (1 - B a b) • (x₀ * jordanZeroPart ha.isPrimitiveAxis b) +
      B b x₀ • jordanZeroPart ha.isPrimitiveAxis b := by
  have h2z := congrArg (jordanZeroPart ha.isPrimitiveAxis) (lemmaPa0_part2 hB ha hb hx₀)
  have hq4 := lemmaQ_part4 hB ha hb hx₀
  simp only [jordanZeroPart_smul, jordanZeroPart_add, jordanZeroPart_self, smul_zero, zero_add,
    jordanZeroPart_eq_self_of_mem_zero ha.isPrimitiveAxis
      (zero_mul_zero_mem ha hx₀ (jordanZeroPart_mem ha.isPrimitiveAxis b))] at h2z
  rw [sub_smul, one_smul]
  linear_combination (norm := abel) hq4 - h2z

/-- For $x_0 \in A_0(a)$, $(b_{1/2} x_0) b_0 = 4^{-1} B(b, x_0) b_{1/2}$. -/
theorem lemmaPa0_part4 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) :
    (jordanEtaPart ha.isPrimitiveAxis b * x₀) * jordanZeroPart ha.isPrimitiveAxis b =
      (4⁻¹ * B b x₀) • jordanEtaPart ha.isPrimitiveAxis b := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have hp3 := lemmaP_part3 hB ha hb hx₀
  rw [lemmaPa0_part1 hB ha hb hx₀] at hp3
  have h2eq : (2 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₀) *
      jordanZeroPart ha.isPrimitiveAxis b) =
      (2⁻¹ * B b x₀) • jordanEtaPart ha.isPrimitiveAxis b := by
    linear_combination (norm := abel) hp3
  have hinv := congrArg ((2⁻¹ : K) • ·) h2eq
  simp only [smul_smul, inv_mul_cancel₀ h2, one_smul] at hinv
  rw [hinv]; congr 1; field_simp; ring

end LemmaPa0

/-! ### 5. Theorem 4.9 / Theorem 1.4 -/

section TheoremSI

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

/-- Summary identity for $x_{1/2} \in A_{1/2}(a)$:
$(x_{1/2} b_0) b_0 = 2^{-1} (1 - B(a, b)) (x_{1/2} b_0)$. -/
theorem thmSI_part1 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    (x₂ * jordanZeroPart ha.isPrimitiveAxis b) * jordanZeroPart ha.isPrimitiveAxis b =
      (2⁻¹ * (1 - B a b)) • (x₂ * jordanZeroPart ha.isPrimitiveAxis b) :=
  lemmaP_part4b hB ha hb hx₂

/-- Summary identity for $x_0 \in A_0(a)$:
$(x_0 b_0) b_0 = 2^{-1} (1 - B(a, b)) (x_0 b_0) + 2^{-1} B(b, x_0) b_0$. -/
theorem thmSI_part2 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) :
    (x₀ * jordanZeroPart ha.isPrimitiveAxis b) * jordanZeroPart ha.isPrimitiveAxis b =
      (2⁻¹ * (1 - B a b)) • (x₀ * jordanZeroPart ha.isPrimitiveAxis b) +
      (2⁻¹ * B b x₀) • jordanZeroPart ha.isPrimitiveAxis b := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  simpa only [smul_add, smul_smul, inv_mul_cancel₀ h2, one_smul] using
    congrArg ((2⁻¹ : K) • ·) (lemmaPa0_part3 hB ha hb hx₀)

/-- Summary identity for $x_0 \in A_0(a)$:
$(x_0 b_{1/2}) b_{1/2} = 2^{-1} B(a, b) B(b, x_0) a + 2^{-1} B(a, b) (x_0 b_0)$. -/
theorem thmSI_part3 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) :
    (x₀ * jordanEtaPart ha.isPrimitiveAxis b) * jordanEtaPart ha.isPrimitiveAxis b =
      (2⁻¹ * B a b * B b x₀) • a +
      (2⁻¹ * B a b) • (x₀ * jordanZeroPart ha.isPrimitiveAxis b) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h := congrArg ((2⁻¹ : K) • ·) (lemmaPa0_part2 hB ha hb hx₀)
  simp only [smul_add, smul_smul, inv_mul_cancel₀ h2, one_smul, ← mul_assoc] at h
  rwa [mul_comm (jordanEtaPart ha.isPrimitiveAxis b) x₀,
    mul_comm (jordanEtaPart ha.isPrimitiveAxis b) (x₀ * jordanEtaPart ha.isPrimitiveAxis b)] at h

/-- Summary identity for $x_{1/2} \in A_{1/2}(a)$:
$(x_{1/2} b_{1/2})_0 b_{1/2} = 4^{-1} B(a, b)(1 - B(a, b)) x_{1/2} - 2^{-1} B(a, b)(x_{1/2} b_0)
  + 4^{-1} B(b, x_{1/2}) b_{1/2}$. -/
theorem thmSI_part4a {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    jordanZeroPart ha.isPrimitiveAxis (x₂ * jordanEtaPart ha.isPrimitiveAxis b) *
      jordanEtaPart ha.isPrimitiveAxis b =
      (4⁻¹ * B a b * (1 - B a b)) • x₂ -
      (2⁻¹ * B a b) • (x₂ * jordanZeroPart ha.isPrimitiveAxis b) +
      (4⁻¹ * B b x₂) • jordanEtaPart ha.isPrimitiveAxis b := by
  rw [mul_comm x₂ (jordanEtaPart ha.isPrimitiveAxis b),
    mul_comm (jordanZeroPart ha.isPrimitiveAxis _) (jordanEtaPart ha.isPrimitiveAxis b)]
  exact lemmaP_part4c hB ha hb hx₂

/-- Summary identity for $x_{1/2} \in A_{1/2}(a)$:
$(x_{1/2} b_{1/2}) b_{1/2} = 4^{-1} B(a, b)(1 - B(a, b)) x_{1/2} - 2^{-1} B(a, b)(x_{1/2} b_0)
  + 2^{-1} B(b, x_{1/2}) b_{1/2}$. -/
theorem thmSI_part4b {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    (x₂ * jordanEtaPart ha.isPrimitiveAxis b) * jordanEtaPart ha.isPrimitiveAxis b =
      (4⁻¹ * B a b * (1 - B a b)) • x₂ -
      (2⁻¹ * B a b) • (x₂ * jordanZeroPart ha.isPrimitiveAxis b) +
      (2⁻¹ * B b x₂) • jordanEtaPart ha.isPrimitiveAxis b := by
  rw [mul_comm x₂ (jordanEtaPart ha.isPrimitiveAxis b),
    mul_comm _ (jordanEtaPart ha.isPrimitiveAxis b)]
  exact lemmaP_part4d hB ha hb hx₂

/-- Summary identity for $x_{1/2} \in A_{1/2}(a)$:
$(x_{1/2} b_0) b_{1/2} = 4^{-1} (1 - B(a, b)) B(b, x_{1/2}) a + 4^{-1} B(b, x_{1/2}) b_0$. -/
theorem thmSI_part5 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    (x₂ * jordanZeroPart ha.isPrimitiveAxis b) * jordanEtaPart ha.isPrimitiveAxis b =
      (4⁻¹ * (1 - B a b) * B b x₂) • a +
      (4⁻¹ * B b x₂) • jordanZeroPart ha.isPrimitiveAxis b := by
  rw [mul_comm _ (jordanEtaPart ha.isPrimitiveAxis b)]; exact lemmaP_part5c hB ha hb hx₂

/-- Summary identity for $x_{1/2} \in A_{1/2}(a)$:
$(x_{1/2} b_{1/2}) b_0 = 2^{-1} (1 - B(a, b)) (b_{1/2} x_{1/2})_0 + 4^{-1} B(b, x_{1/2}) b_0$. -/
theorem thmSI_part6 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    (x₂ * jordanEtaPart ha.isPrimitiveAxis b) * jordanZeroPart ha.isPrimitiveAxis b =
      (2⁻¹ * (1 - B a b)) •
        jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * x₂) +
      (4⁻¹ * B b x₂) • jordanZeroPart ha.isPrimitiveAxis b := by
  rw [mul_comm x₂ (jordanEtaPart ha.isPrimitiveAxis b)]; exact lemmaP_part5d hB ha hb hx₂

/-- Summary identity for $x_0 \in A_0(a)$:
$(x_0 b_0) b_{1/2} = 2^{-1} (1 - B(a, b)) (b_{1/2} x_0) + 4^{-1} B(b, x_0) b_{1/2}$. -/
theorem thmSI_part7 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) :
    (x₀ * jordanZeroPart ha.isPrimitiveAxis b) * jordanEtaPart ha.isPrimitiveAxis b =
      (2⁻¹ * (1 - B a b)) • (jordanEtaPart ha.isPrimitiveAxis b * x₀) +
      (4⁻¹ * B b x₀) • jordanEtaPart ha.isPrimitiveAxis b := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h := congrArg ((2⁻¹ : K) • ·) (lemmaPa0_part1 hB ha hb hx₀)
  simp only [smul_add, smul_smul, inv_mul_cancel₀ h2, one_smul,
    mul_comm (jordanEtaPart ha.isPrimitiveAxis b) (x₀ * jordanZeroPart ha.isPrimitiveAxis b)] at h
  rw [h]; congr 2; field_simp; ring

/-- Summary identity for $x_0 \in A_0(a)$:
$(x_0 b_{1/2}) b_0 = 4^{-1} B(b, x_0) b_{1/2}$. -/
theorem thmSI_part8 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) :
    (x₀ * jordanEtaPart ha.isPrimitiveAxis b) * jordanZeroPart ha.isPrimitiveAxis b =
      (4⁻¹ * B b x₀) • jordanEtaPart ha.isPrimitiveAxis b := by
  rw [mul_comm x₀ (jordanEtaPart ha.isPrimitiveAxis b)]; exact lemmaPa0_part4 hB ha hb hx₀

/-- Bundled summary of the eight two-axis multiplication identities for $x_0 \in A_0(a)$ and
$x_{1/2} \in A_{1/2}(a)$ against the Peirce components $b_0$ and $b_{1/2}$ of a second axis `b`. -/
theorem thmSI {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ x₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) * jordanZeroPart ha.isPrimitiveAxis b =
      (2⁻¹ * (1 - B a b)) • (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) ∧
    ((x₀ * jordanZeroPart ha.isPrimitiveAxis b) * jordanZeroPart ha.isPrimitiveAxis b =
      (2⁻¹ * (1 - B a b)) • (x₀ * jordanZeroPart ha.isPrimitiveAxis b) +
      (2⁻¹ * B b x₀) • jordanZeroPart ha.isPrimitiveAxis b) ∧
    ((x₀ * jordanEtaPart ha.isPrimitiveAxis b) * jordanEtaPart ha.isPrimitiveAxis b =
      (2⁻¹ * B a b * B b x₀) • a +
      (2⁻¹ * B a b) • (x₀ * jordanZeroPart ha.isPrimitiveAxis b)) ∧
    (jordanZeroPart ha.isPrimitiveAxis (x₂ * jordanEtaPart ha.isPrimitiveAxis b) *
      jordanEtaPart ha.isPrimitiveAxis b =
      (4⁻¹ * B a b * (1 - B a b)) • x₂ -
      (2⁻¹ * B a b) • (x₂ * jordanZeroPart ha.isPrimitiveAxis b) +
      (4⁻¹ * B b x₂) • jordanEtaPart ha.isPrimitiveAxis b) ∧
    ((x₂ * jordanEtaPart ha.isPrimitiveAxis b) * jordanEtaPart ha.isPrimitiveAxis b =
      (4⁻¹ * B a b * (1 - B a b)) • x₂ -
      (2⁻¹ * B a b) • (x₂ * jordanZeroPart ha.isPrimitiveAxis b) +
      (2⁻¹ * B b x₂) • jordanEtaPart ha.isPrimitiveAxis b) ∧
    ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) * jordanEtaPart ha.isPrimitiveAxis b =
      (4⁻¹ * (1 - B a b) * B b x₂) • a +
      (4⁻¹ * B b x₂) • jordanZeroPart ha.isPrimitiveAxis b) ∧
    ((x₂ * jordanEtaPart ha.isPrimitiveAxis b) * jordanZeroPart ha.isPrimitiveAxis b =
      (2⁻¹ * (1 - B a b)) •
        jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * x₂) +
      (4⁻¹ * B b x₂) • jordanZeroPart ha.isPrimitiveAxis b) ∧
    ((x₀ * jordanZeroPart ha.isPrimitiveAxis b) * jordanEtaPart ha.isPrimitiveAxis b =
      (2⁻¹ * (1 - B a b)) • (jordanEtaPart ha.isPrimitiveAxis b * x₀) +
      (4⁻¹ * B b x₀) • jordanEtaPart ha.isPrimitiveAxis b) ∧
    ((x₀ * jordanEtaPart ha.isPrimitiveAxis b) * jordanZeroPart ha.isPrimitiveAxis b =
      (4⁻¹ * B b x₀) • jordanEtaPart ha.isPrimitiveAxis b) :=
  ⟨thmSI_part1 hB ha hb hx₂, thmSI_part2 hB ha hb hx₀, thmSI_part3 hB ha hb hx₀,
    thmSI_part4a hB ha hb hx₂, thmSI_part4b hB ha hb hx₂, thmSI_part5 hB ha hb hx₂,
    thmSI_part6 hB ha hb hx₂, thmSI_part7 hB ha hb hx₀, thmSI_part8 hB ha hb hx₀⟩

end TheoremSI

end Papers.arxiv_2506_11303
