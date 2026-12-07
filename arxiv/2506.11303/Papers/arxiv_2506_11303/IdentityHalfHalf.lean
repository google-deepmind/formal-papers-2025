module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoav Segev, "Two axes in non-associative
   algebras with a Frobenius form", arXiv:2506.11303v6, https://arxiv.org/abs/2506.11303v6.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11303.HalfHalfIdentities
public import Papers.arxiv_2506_11303.IdentityZeroZero

import Mathlib.Tactic.LinearCombination

/-!
# Derivation Identity on $A_{1/2}(a) \times A_{1/2}(a)$

Proof that for two primitive axes `a` and `b` of Jordan type $1/2$ in a commutative nonassociative
algebra equipped with a Frobenius bilinear form over a field of characteristic $\ne 2$, the
Peirce $1/2$-component $b_{1/2}$ satisfies the $A_{1/2}(a) \times A_{1/2}(a)$ derivation identity
whenever $B(a, b) \notin \{1, 4^{-1}\}$, proved under standard Lean axioms. This module formalizes
Section 6 (lines 5232–5396) and Theorem 1.5(1) of Yoav Segev, *Two axes in non-associative
algebras with a Frobenius form* (`arXiv:2506.11303v6`, `Yoav261final.tex`,
https://arxiv.org/abs/2506.11303v6).

## Main declarations

- Lemma 6.2: `lem121212_part1`, `lem121212_part2`, `lem121212_part3`
- Theorem 6.1 / Theorem 1.5(1): `thm_121212`

## Source correspondence

- `Yoav261final.tex`:
  - Section 6, Lemma 6.2 (lines 5254–5377) — `lem121212_part1`,
    `lem121212_part2`, `lem121212_part3`
  - Section 6, Theorem 6.1 (lines 5242–5249, 5378–5396) and Section 1, Theorem 1.5(1)
    (lines 405–411) — `thm_121212`

## Formalization notes

None. (In the display of Lemma 6.2(3), a `+` sign before the $4^{-1}[(b, y_{1/2}) x_{1/2} b_0 +
(b, x_{1/2}) y_{1/2} b_0]$ term is omitted by a typesetting slip; the proof restores it.)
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

private lemma jordanZeroPart_bEta_mul_half_mul_half {K A : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B) {a b x₂ z₂ : A}
    (ha : IsJordanHalfAxis B a) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹)
    (hz₂ : z₂ ∈ eigenspace K a 2⁻¹) :
    jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * x₂) * z₂ =
      (jordanEtaPart ha.isPrimitiveAxis b * x₂) * z₂ - (4⁻¹ * B b x₂) • z₂ := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have hb₂ := jordanEtaPart_mem ha.isPrimitiveAxis b
  rw [jordanZeroPart_half_mul_half_eq_sub hB ha hb₂ hx₂, sub_mul, smul_mul_assoc,
    axis_mul_of_mem_half hz₂, smul_smul, frobenius_axis_half_mul_half hB hb₂,
    ← frobenius_eq_etaPart_of_mem_half hB ha b hx₂]
  congr 2; field_simp; ring

section IdentityHalfHalf

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

/-- Mixed $b_0$-associativity identity for $x_0 \in A_0(a)$ and $y_{1/2} \in A_{1/2}(a)$ under
$B(a, b) \ne 4^{-1}$:
$$(1 - B(a, b)) (y_{1/2} x_0) b_0 - 2 ((y_{1/2} b_0) x_0) b_0
  = (1 - B(a, b)) y_{1/2} (x_0 b_0) - 2 (y_{1/2} b_0) (b_0 x_0).$$ -/
theorem lem121212_part1 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b ≠ (4⁻¹ : K))
    (hx₀ : x₀ ∈ eigenspace K a 0) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (1 - B a b) • ((y₂ * x₀) * jordanZeroPart ha.isPrimitiveAxis b) -
      (2 : K) • (((y₂ * jordanZeroPart ha.isPrimitiveAxis b) * x₀) *
        jordanZeroPart ha.isPrimitiveAxis b) =
    (1 - B a b) • (y₂ * (x₀ * jordanZeroPart ha.isPrimitiveAxis b)) -
      (2 : K) • ((y₂ * jordanZeroPart ha.isPrimitiveAxis b) *
        (jordanZeroPart ha.isPrimitiveAxis b * x₀)) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hb₂ : b₂ ∈ eigenspace K a 2⁻¹ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have h012 := lemma012_part2 hB ha hb hx₀ hy₂
  have hder : b₂ * ((b₂ * y₂) * x₀) =
      (b₂ * jordanZeroPart ha.isPrimitiveAxis (b₂ * y₂)) * x₀ +
      (b₂ * x₀) * jordanZeroPart ha.isPrimitiveAxis (b₂ * y₂) := by
    rw [half_mul_half_mul_zero ha hb₂ hy₂ hx₀]
    exact thm_0012_symm hB ha hb hab (jordanZeroPart_mem ha.isPrimitiveAxis (b₂ * y₂)) hx₀
  have hsi : b₂ * jordanZeroPart ha.isPrimitiveAxis (b₂ * y₂) =
      (4⁻¹ * B a b * (1 - B a b)) • y₂ - (2⁻¹ * B a b) • (y₂ * b₀) + (4⁻¹ * B b y₂) • b₂ := by
    rw [mul_comm b₂ (jordanZeroPart ha.isPrimitiveAxis (b₂ * y₂)), mul_comm b₂ y₂]
    exact thmSI_part4a hB ha hb hy₂
  have hdiff : (b₂ * x₀) * jordanZeroPart ha.isPrimitiveAxis (b₂ * y₂) =
      (b₂ * x₀) * (b₂ * y₂) - (4⁻¹ * B b y₂) • (b₂ * x₀) := by
    rw [mul_comm (b₂ * x₀), jordanZeroPart_bEta_mul_half_mul_half hB ha hy₂
      (half_mul_zero_mem ha hb₂ hx₀), mul_comm (b₂ * y₂)]
  rw [hder, hsi, hdiff] at h012
  simp only [add_mul, sub_mul, smul_mul_assoc, smul_add, smul_sub, smul_smul] at h012
  have hc1 : (2 : K) * (4⁻¹ * B a b * (1 - B a b)) = 2⁻¹ * B a b * (1 - B a b) := by
    field_simp; ring
  have hc2 : (2 : K) * (2⁻¹ * B a b) = B a b := by field_simp
  rw [hc1, hc2] at h012
  linear_combination (norm := abel) h012

/-- For two primitive axes `a` and `b` of Jordan type $1/2$ with $B(a, b) \notin \{1, 4^{-1}\}$
and $x_{1/2}, y_{1/2} \in A_{1/2}(a)$,
$$((b_{1/2} x_{1/2}) y_{1/2}) b_0 + (y_{1/2} b_0)(b_{1/2} x_{1/2})
  = 2^{-1}(1 - B(a, b)) (b_{1/2} x_{1/2}) y_{1/2}
    - 8^{-1}(1 - B(a, b)) B(b, x_{1/2}) y_{1/2}
    + \frac{3}{4} B(b, x_{1/2}) (y_{1/2} b_0).$$ -/
theorem lem121212_part2 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab1 : B a b ≠ 1) (hab4 : B a b ≠ (4⁻¹ : K))
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    ((jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₂) * jordanZeroPart ha.isPrimitiveAxis b +
      (y₂ * jordanZeroPart ha.isPrimitiveAxis b) * (jordanEtaPart ha.isPrimitiveAxis b * x₂) =
    (2⁻¹ * (1 - B a b)) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₂) -
      (8⁻¹ * (1 - B a b) * B b x₂) • y₂ +
      ((3 : K) / 4 * B b x₂) • (y₂ * jordanZeroPart ha.isPrimitiveAxis b) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h8 : (8 : K) ≠ 0 := eight_ne_zero
  have h1ab : (1 - B a b : K) ≠ 0 := sub_ne_zero.mpr hab1.symm
  have h1 := lem121212_part1 hB ha hb hab4
    (jordanZeroPart_mem ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * x₂)) hy₂
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hb₀ : b₀ ∈ eigenspace K a 0 := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ : b₂ ∈ eigenspace K a 2⁻¹ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have hy₂b₀ : y₂ * b₀ ∈ eigenspace K a 2⁻¹ := half_mul_zero_mem ha hy₂ hb₀
  have hmul_b₀ : jordanZeroPart ha.isPrimitiveAxis (b₂ * x₂) * b₀ =
      (2⁻¹ * (1 - B a b)) • jordanZeroPart ha.isPrimitiveAxis (b₂ * x₂) +
      (4⁻¹ * B b x₂) • b₀ := by
    rw [← half_mul_half_mul_zero ha hb₂ hx₂ hb₀]
    nth_rw 1 [mul_comm b₂ x₂]
    exact thmSI_part6 hB ha hb hx₂
  have hlhs2 : ((y₂ * b₀) * jordanZeroPart ha.isPrimitiveAxis (b₂ * x₂)) * b₀ =
      (8⁻¹ * (1 - B a b) * B b x₂) • (y₂ * b₀) := by
    rw [mul_comm (y₂ * b₀)]
    exact lemmaP1212_part5b hB ha hb hy₂ hx₂
  have hy_z : y₂ * jordanZeroPart ha.isPrimitiveAxis (b₂ * x₂) =
      (b₂ * x₂) * y₂ - (4⁻¹ * B b x₂) • y₂ := by
    rw [mul_comm y₂]
    exact jordanZeroPart_bEta_mul_half_mul_half hB ha hx₂ hy₂
  have hyb_z : (y₂ * b₀) * jordanZeroPart ha.isPrimitiveAxis (b₂ * x₂) =
      (y₂ * b₀) * (b₂ * x₂) - (4⁻¹ * B b x₂) • (y₂ * b₀) := by
    rw [mul_comm (y₂ * b₀), jordanZeroPart_bEta_mul_half_mul_half hB ha hx₂ hy₂b₀,
      mul_comm (b₂ * x₂)]
  have hsi1 : (y₂ * b₀) * b₀ = (2⁻¹ * (1 - B a b)) • (y₂ * b₀) := thmSI_part1 hB ha hb hy₂
  rw [hlhs2, mul_comm b₀ (jordanZeroPart ha.isPrimitiveAxis (b₂ * x₂)), hmul_b₀] at h1
  simp only [mul_add, mul_smul_comm, hy_z, hyb_z, hsi1] at h1
  rw [sub_mul ((b₂ * x₂) * y₂)] at h1
  simp only [smul_mul_assoc, smul_add, smul_sub, smul_smul] at h1
  have hc2 : (1 - B a b) * (2⁻¹ * (1 - B a b) * (4⁻¹ * B b x₂)) =
      (1 - B a b) * (8⁻¹ * (1 - B a b) * B b x₂) := by field_simp; ring
  have hc3 : (2 : K) * (2⁻¹ * (1 - B a b)) = 1 - B a b := by field_simp
  have hc4 : (1 - B a b) * (4⁻¹ * B b x₂) +
      (2 * (8⁻¹ * (1 - B a b) * B b x₂)) +
      (1 - B a b) * (4⁻¹ * B b x₂) +
      (2 * (2⁻¹ * (1 - B a b) * (4⁻¹ * B b x₂))) -
      (2 * (4⁻¹ * B b x₂ * (2⁻¹ * (1 - B a b)))) =
      (1 - B a b) * ((3 : K) / 4 * B b x₂) := by field_simp; ring
  have hcomb : ((1 - B a b) * (4⁻¹ * B b x₂)) • (y₂ * b₀) +
      (2 * (8⁻¹ * (1 - B a b) * B b x₂)) • (y₂ * b₀) +
      ((1 - B a b) * (4⁻¹ * B b x₂)) • (y₂ * b₀) +
      (2 * (2⁻¹ * (1 - B a b) * (4⁻¹ * B b x₂))) • (y₂ * b₀) -
      (2 * (4⁻¹ * B b x₂ * (2⁻¹ * (1 - B a b)))) • (y₂ * b₀) =
      ((1 - B a b) * ((3 : K) / 4 * B b x₂)) • (y₂ * b₀) := by
    rw [← add_smul, ← add_smul, ← add_smul, ← sub_smul, hc4]
  have hscaled : (1 - B a b) • (((b₂ * x₂) * y₂) * b₀ + (y₂ * b₀) * (b₂ * x₂)) =
      (1 - B a b) • ((2⁻¹ * (1 - B a b)) • ((b₂ * x₂) * y₂) -
        (8⁻¹ * (1 - B a b) * B b x₂) • y₂ +
        ((3 : K) / 4 * B b x₂) • (y₂ * b₀)) := by
    simp only [smul_add, smul_sub, smul_smul]
    rw [hc2, hc3] at h1
    linear_combination (norm := abel) h1 + hcomb
  simpa only [smul_smul, inv_mul_cancel₀ h1ab, one_smul] using
    congrArg ((1 - B a b)⁻¹ • ·) hscaled

/-- Symmetrized identity for $x_{1/2}, y_{1/2} \in A_{1/2}(a)$ under
$B(a, b) \notin \{1, 4^{-1}\}$:
$$(y_{1/2} b_0)(b_{1/2} x_{1/2}) + (x_{1/2} b_0)(b_{1/2} y_{1/2})
  = 2^{-1}(1 - B(a, b)) (b_{1/2} x_{1/2}) y_{1/2}
    + 2^{-1}(1 - B(a, b)) (b_{1/2} y_{1/2}) x_{1/2}
    - 8^{-1}(1 - B(a, b)) B(b, x_{1/2}) y_{1/2}
    - 8^{-1}(1 - B(a, b)) B(b, y_{1/2}) x_{1/2}
    + 4^{-1} \bigl(B(b, y_{1/2}) (x_{1/2} b_0) + B(b, x_{1/2}) (y_{1/2} b_0)\bigr)
    + 4^{-1} B(b, x_{1/2} y_{1/2}) b_{1/2} - 4^{-1} B(a, x_{1/2} y_{1/2}) b_{1/2}.$$ -/
theorem lem121212_part3 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab1 : B a b ≠ 1) (hab4 : B a b ≠ (4⁻¹ : K))
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (y₂ * jordanZeroPart ha.isPrimitiveAxis b) * (jordanEtaPart ha.isPrimitiveAxis b * x₂) +
      (x₂ * jordanZeroPart ha.isPrimitiveAxis b) * (jordanEtaPart ha.isPrimitiveAxis b * y₂) =
    (2⁻¹ * (1 - B a b)) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₂) +
      (2⁻¹ * (1 - B a b)) • ((jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₂) -
      (8⁻¹ * (1 - B a b) * B b x₂) • y₂ -
      (8⁻¹ * (1 - B a b) * B b y₂) • x₂ +
      (4⁻¹ : K) • (B b y₂ • (x₂ * jordanZeroPart ha.isPrimitiveAxis b) +
        B b x₂ • (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (4⁻¹ * B b (x₂ * y₂)) • jordanEtaPart ha.isPrimitiveAxis b -
      (4⁻¹ * B a (x₂ * y₂)) • jordanEtaPart ha.isPrimitiveAxis b := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hxy := lem121212_part2 hB ha hb hab1 hab4 hx₂ hy₂
  have hyx := lem121212_part2 hB ha hb hab1 hab4 hy₂ hx₂
  have hp4 := congrArg ((2⁻¹ : K) • ·)
    ((lemmaP1212_part4 hB ha hb hx₂ hy₂).1.trans (lemmaP1212_part4 hB ha hb hx₂ hy₂).2)
  simp only [smul_add, smul_sub, smul_smul, inv_mul_cancel₀ h2, one_smul] at hp4
  have hc24 : (2⁻¹ : K) * 2⁻¹ = 4⁻¹ := by field_simp; ring
  have hcx : ((3 : K) / 4 * B b y₂) • (x₂ * b₀) - (2⁻¹ * B b y₂) • (x₂ * b₀) =
      (4⁻¹ * B b y₂) • (x₂ * b₀) := by
    rw [← sub_smul]; congr 1; field_simp; ring
  have hcy : ((3 : K) / 4 * B b x₂) • (y₂ * b₀) - (2⁻¹ * B b x₂) • (y₂ * b₀) =
      (4⁻¹ * B b x₂) • (y₂ * b₀) := by
    rw [← sub_smul]; congr 1; field_simp; ring
  rw [← mul_assoc, ← mul_assoc, hc24] at hp4
  simp only [smul_add, smul_smul]
  linear_combination (norm := abel) hxy + hyx + hp4 + hcx + hcy

/-- Derivation identity on $A_{1/2}(a) \times A_{1/2}(a)$: for two primitive axes `a` and `b` of
Jordan type $1/2$ with $B(a, b) \notin \{1, 4^{-1}\}$ and all $x_{1/2}, y_{1/2} \in A_{1/2}(a)$,
$$b_{1/2}(x_{1/2} y_{1/2}) + (b_{1/2} x_{1/2}) y_{1/2} + (b_{1/2} y_{1/2}) x_{1/2}
  = 2^{-1} B(b, y_{1/2}) x_{1/2} + 2^{-1} B(b, x_{1/2}) y_{1/2}
    + B(a, x_{1/2} y_{1/2}) b_{1/2}.$$ -/
theorem thm_121212 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab1 : B a b ≠ 1) (hab4 : B a b ≠ (4⁻¹ : K))
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₂) +
      (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₂ +
      (jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₂ =
    (2⁻¹ * B b y₂) • x₂ + (2⁻¹ * B b x₂) • y₂ +
      B a (x₂ * y₂) • jordanEtaPart ha.isPrimitiveAxis b := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h8 : (8 : K) ≠ 0 := eight_ne_zero
  have hp2 := lemmaP1212_part2 hB ha hb hx₂ hy₂
  have h3 := congrArg ((4 : K) • ·) (lem121212_part3 hB ha hb hab1 hab4 hx₂ hy₂)
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  simp only [smul_add, smul_sub, smul_smul, ← mul_assoc, mul_inv_cancel₀ h4, one_mul] at h3
  rw [mul_comm (b₂ * x₂) (y₂ * b₀), mul_comm (b₂ * y₂) (x₂ * b₀), mul_comm (x₂ * y₂) b₂] at hp2
  simp only [smul_add, smul_smul] at hp2
  have hc_xy : (2 * B a b - 1) • ((b₂ * x₂) * y₂) +
      (4 * 2⁻¹ * (1 - B a b)) • ((b₂ * x₂) * y₂) = (b₂ * x₂) * y₂ := by
    rw [← add_smul, show (2 * B a b - 1 + 4 * 2⁻¹ * (1 - B a b) : K) = 1 by field_simp; ring,
      one_smul]
  have hc_yx : (2 * B a b - 1) • ((b₂ * y₂) * x₂) +
      (4 * 2⁻¹ * (1 - B a b)) • ((b₂ * y₂) * x₂) = (b₂ * y₂) * x₂ := by
    rw [← add_smul, show (2 * B a b - 1 + 4 * 2⁻¹ * (1 - B a b) : K) = 1 by field_simp; ring,
      one_smul]
  have hc_x : (4 * 8⁻¹ * (1 - B a b) * B b y₂) • x₂ +
      (2⁻¹ * B a b * B b y₂) • x₂ = (2⁻¹ * B b y₂) • x₂ := by
    rw [← add_smul]; congr 1; field_simp; ring
  have hc_y : (4 * 8⁻¹ * (1 - B a b) * B b x₂) • y₂ +
      (2⁻¹ * B a b * B b x₂) • y₂ = (2⁻¹ * B b x₂) • y₂ := by
    rw [← add_smul]; congr 1; field_simp; ring
  linear_combination (norm := abel) -hp2 - h3 - hc_xy - hc_yx + hc_x + hc_y

end IdentityHalfHalf

end Papers.arxiv_2506_11303
