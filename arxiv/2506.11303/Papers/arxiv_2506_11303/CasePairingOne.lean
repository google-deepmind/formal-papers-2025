module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoav Segev, "Two axes in non-associative
   algebras with a Frobenius form", arXiv:2506.11303v6, https://arxiv.org/abs/2506.11303v6.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11303.IdentityHalfZero

import Mathlib.Tactic.LinearCombination

/-!
# The Case $(a, b) = 1$

Proof that for two primitive axes `a` and `b` of Jordan type $1/2$ in a commutative nonassociative
algebra equipped with a Frobenius bilinear form over a field of characteristic $\ne 2$ satisfying
$B(a, b) = 1$, the commutator $[L_a, L_b]$ is a derivation of `A` whenever either $b_0 = 0$ or
$\mathrm{char}\, K \ne 3$, together with the Section 8 auxiliary identities, proved under standard
Lean axioms. This module formalizes Section 8 (Equation (8.1), Lemmas 8.2–8.5, Theorem 8.1)
and the corresponding introductory theorem Theorem 1.6 (lines 422–432) of Yoav Segev, *Two axes
in non-associative algebras with a Frobenius form* (`arXiv:2506.11303v6`, `Yoav261final.tex`,
https://arxiv.org/abs/2506.11303v6).

## Main declarations

- Specialization of the summary identities to $B(a, b) = 1$ (Equation (8.1)):
  `eqSI_part1`, `eqSI_part2`, `eqSI_part3`, `eqSI_part4a`, `eqSI_part4b`, `eqSI_part5a`,
  `eqSI_part5b`, `eqSI_part6`, `eqSI_part7a`, `eqSI_part7b`, `eqSI_part8`
- Lemma 8.2: `lemab11_part1`, `lemab11_part2`, `lemab11_part3`,
  `lemab11_part4`, `lemab11_part5`, `lemab11_part6`
- Lemma 8.3: `claim1_part1`, `claim1_part2`, `claim1_part3`, `claim1_part4`,
  `claim1_part5`, `claim1_part6`, `claim1_part7i`, `claim1_part7ii`, `claim1_part7iii`
- Lemma 8.4: `lem_8_5`
- Lemma 8.5: `fact7_part1`, `fact7_part2`, `fact7_part3`, `fact7_part4i`,
  `fact7_part4ii`, `fact7_part5i`, `fact7_part5ii`, `fact7_part5iii`
- Theorem 8.1 and Theorem 1.6 (lines 422–432):
  `thm_ab12_part1`, `thm_ab12_part2i`, `thm_ab12_part2ii`, `thm_ab12_part2_derivation`

## Source correspondence

- `Yoav261final.tex`:
  - Section 8, Equation (8.1) (lines 6112–6124) — `eqSI_part1` through `eqSI_part8`
  - Section 8, Lemma 8.2 (lines 6156–6257) — `lemab11_part1` through
    `lemab11_part6`
  - Section 8, Lemma 8.3 (lines 6270–6434) — `claim1_part1` through
    `claim1_part7iii`
  - Section 8, Lemma 8.4 (lines 6437–6445) — `lem_8_5`
  - Section 8, Lemma 8.5 (lines 6448–6563) — `fact7_part1` through
    `fact7_part5iii`
  - Section 8, Theorem 8.1 (lines 6067–6096, 6258–6265, 6564–6569) and Section 1,
    Theorem 1.6 (lines 422–432) — `thm_ab12_part1`, `thm_ab12_part2i`, `thm_ab12_part2ii`,
    `thm_ab12_part2_derivation`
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

private lemma three_ne_zero_of_ringChar_ne_three {K : Type*} [Field K]
    (hchar3 : ringChar K ≠ 3) : (3 : K) ≠ 0 := by
  intro h3
  have hdvd : ringChar K ∣ 3 := (ringChar.spec K 3).mp (by exact_mod_cast h3)
  rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3c
  · exact CharP.ringChar_ne_one h1
  · exact hchar3 h3c

private lemma one_ne_four_inv {K : Type*} [Field K] [NeZero (2 : K)]
    (hchar3 : ringChar K ≠ 3) : (1 : K) ≠ 4⁻¹ := by
  intro h
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h41 : (4 : K) = 1 := by
    have hmul := congrArg ((4 : K) * ·) h
    rw [mul_one, mul_inv_cancel₀ h4] at hmul
    exact hmul
  have h3 : (3 : K) = 0 := by
    calc (3 : K) = 4 - 1 := by ring
      _ = 1 - 1 := by rw [h41]
      _ = 0 := sub_self 1
  exact three_ne_zero_of_ringChar_ne_three hchar3 h3

/-! ### 1. Equation (8.1): Summary identities when $B(a, b) = 1$ -/

section EqSI

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

/-- When $B(a, b) = 1$, $(x_{1/2} b_0) b_0 = 0$ for all $x_{1/2} \in A_{1/2}(a)$. -/
theorem eqSI_part1 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    (x₂ * jordanZeroPart ha.isPrimitiveAxis b) * jordanZeroPart ha.isPrimitiveAxis b = 0 := by
  rw [thmSI_part1 hB ha hb hx₂, hab, sub_self, mul_zero, zero_smul]

/-- When $B(a, b) = 1$, $(x_0 b_0) b_0 = 2^{-1} B(b, x_0) b_0$ for all $x_0 \in A_0(a)$. -/
theorem eqSI_part2 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₀ : x₀ ∈ eigenspace K a 0) :
    (x₀ * jordanZeroPart ha.isPrimitiveAxis b) * jordanZeroPart ha.isPrimitiveAxis b =
      (2⁻¹ * B b x₀) • jordanZeroPart ha.isPrimitiveAxis b := by
  rw [thmSI_part2 hB ha hb hx₀, hab, sub_self, mul_zero, zero_smul, zero_add]

/-- When $B(a, b) = 1$, $b_{1/2}(b_{1/2} x_0) = 2^{-1} B(b, x_0) a + 2^{-1} (x_0 b_0)$ for all
$x_0 \in A_0(a)$. -/
theorem eqSI_part3 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₀ : x₀ ∈ eigenspace K a 0) :
    jordanEtaPart ha.isPrimitiveAxis b * (jordanEtaPart ha.isPrimitiveAxis b * x₀) =
      (2⁻¹ * B b x₀) • a + (2⁻¹ : K) • (x₀ * jordanZeroPart ha.isPrimitiveAxis b) := by
  have h := thmSI_part3 hB ha hb hx₀
  rw [hab, mul_one, mul_comm x₀ (jordanEtaPart ha.isPrimitiveAxis b),
    mul_comm (jordanEtaPart ha.isPrimitiveAxis b * x₀) (jordanEtaPart ha.isPrimitiveAxis b)] at h
  exact h

/-- When $B(a, b) = 1$,
$b_{1/2}(b_{1/2} x_{1/2}) = -2^{-1} (x_{1/2} b_0) + 2^{-1} B(b, x_{1/2}) b_{1/2}$
for all $x_{1/2} \in A_{1/2}(a)$. -/
theorem eqSI_part4a {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    jordanEtaPart ha.isPrimitiveAxis b * (jordanEtaPart ha.isPrimitiveAxis b * x₂) =
      -(2⁻¹ : K) • (x₂ * jordanZeroPart ha.isPrimitiveAxis b) +
      (2⁻¹ * B b x₂) • jordanEtaPart ha.isPrimitiveAxis b := by
  have h := thmSI_part4b hB ha hb hx₂
  rw [hab, sub_self, mul_zero, zero_smul, mul_one, zero_sub, ← neg_smul,
    mul_comm x₂ (jordanEtaPart ha.isPrimitiveAxis b),
    mul_comm (jordanEtaPart ha.isPrimitiveAxis b * x₂) (jordanEtaPart ha.isPrimitiveAxis b)] at h
  exact h

/-- When $B(a, b) = 1$,
$b_{1/2}(b_{1/2} x_{1/2})_0 = -2^{-1} (x_{1/2} b_0) + 4^{-1} B(b, x_{1/2}) b_{1/2}$
for all $x_{1/2} \in A_{1/2}(a)$. -/
theorem eqSI_part4b {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    jordanEtaPart ha.isPrimitiveAxis b *
        jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * x₂) =
      -(2⁻¹ : K) • (x₂ * jordanZeroPart ha.isPrimitiveAxis b) +
      (4⁻¹ * B b x₂) • jordanEtaPart ha.isPrimitiveAxis b := by
  have h := thmSI_part4a hB ha hb hx₂
  rw [hab, sub_self, mul_zero, zero_smul, mul_one, zero_sub, ← neg_smul,
    mul_comm x₂ (jordanEtaPart ha.isPrimitiveAxis b),
    mul_comm (jordanZeroPart ha.isPrimitiveAxis _) (jordanEtaPart ha.isPrimitiveAxis b)] at h
  exact h

/-- When $B(a, b) = 1$, $b_{1/2}(x_{1/2} b_0) = 4^{-1} B(b, x_{1/2}) b_0$ for all
$x_{1/2} \in A_{1/2}(a)$. -/
theorem eqSI_part5a {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    jordanEtaPart ha.isPrimitiveAxis b * (x₂ * jordanZeroPart ha.isPrimitiveAxis b) =
      (4⁻¹ * B b x₂) • jordanZeroPart ha.isPrimitiveAxis b := by
  have h := thmSI_part5 hB ha hb hx₂
  rw [hab, sub_self, mul_zero, zero_mul, zero_smul, zero_add,
    mul_comm (x₂ * jordanZeroPart ha.isPrimitiveAxis b)] at h
  exact h

/-- When $B(a, b) = 1$, $(b_{1/2} x_{1/2}) b_0 = 4^{-1} B(b, x_{1/2}) b_0$ for all
$x_{1/2} \in A_{1/2}(a)$. -/
theorem eqSI_part5b {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    (jordanEtaPart ha.isPrimitiveAxis b * x₂) * jordanZeroPart ha.isPrimitiveAxis b =
      (4⁻¹ * B b x₂) • jordanZeroPart ha.isPrimitiveAxis b := by
  have h := thmSI_part6 hB ha hb hx₂
  rw [hab, sub_self, mul_zero, zero_smul, zero_add,
    mul_comm x₂ (jordanEtaPart ha.isPrimitiveAxis b)] at h
  exact h

/-- When $B(a, b) = 1$, $b_{1/2}(x_0 b_0) = 4^{-1} B(b, x_0) b_{1/2}$ for all $x_0 \in A_0(a)$. -/
theorem eqSI_part6 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₀ : x₀ ∈ eigenspace K a 0) :
    jordanEtaPart ha.isPrimitiveAxis b * (x₀ * jordanZeroPart ha.isPrimitiveAxis b) =
      (4⁻¹ * B b x₀) • jordanEtaPart ha.isPrimitiveAxis b := by
  have h := thmSI_part7 hB ha hb hx₀
  rw [hab, sub_self, mul_zero, zero_smul, zero_add,
    mul_comm (x₀ * jordanZeroPart ha.isPrimitiveAxis b)] at h
  exact h

/-- When $B(a, b) = 1$, $b_{1/2} b_0 = 0$, $b_0^2 = 0$, and $b_{1/2}^2 = b_0$. -/
theorem eqSI_part8 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b) (hab : B a b = 1) :
    jordanEtaPart ha.isPrimitiveAxis b * jordanZeroPart ha.isPrimitiveAxis b = 0 ∧
      jordanZeroPart ha.isPrimitiveAxis b * jordanZeroPart ha.isPrimitiveAxis b = 0 ∧
      jordanEtaPart ha.isPrimitiveAxis b * jordanEtaPart ha.isPrimitiveAxis b =
        jordanZeroPart ha.isPrimitiveAxis b := by
  refine ⟨?_, ?_, ?_⟩
  · rw [lemmaQ_part3e hB ha hb, hab, sub_self, mul_zero, zero_smul]
  · rw [(lemmaQ_part3c hB ha hb).1, hab, sub_self, zero_smul]
  · rw [lemmaQ_part3d hB ha hb, hab, sub_self, mul_zero, zero_smul, zero_add, one_smul]

/-- When $B(a, b) = 1$, $B(b_0, (x_{1/2} b_0) y) = 0$ for all $x_{1/2} \in A_{1/2}(a)$ and
$y \in A$. -/
theorem eqSI_part7a {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (y : A) :
    B (jordanZeroPart ha.isPrimitiveAxis b)
      ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) * y) = 0 := by
  rw [frobenius_mul_right hB, mul_comm (jordanZeroPart ha.isPrimitiveAxis b),
    eqSI_part1 hB ha hb hab hx₂, LinearMap.map_zero₂]

/-- When $B(a, b) = 1$, $B(b_{1/2}, y b_0) = 0$ for all $y \in A$. -/
theorem eqSI_part7b {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (y : A) :
    B (jordanEtaPart ha.isPrimitiveAxis b) (y * jordanZeroPart ha.isPrimitiveAxis b) = 0 := by
  rw [mul_comm y (jordanZeroPart ha.isPrimitiveAxis b), frobenius_mul_right hB,
    (eqSI_part8 hB ha hb hab).1, LinearMap.map_zero₂]

end EqSI

section PrivateHelpers

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

private lemma frobenius_b_half_mul_bZero_of_eq_one {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a b x₂ : A} (ha : IsJordanHalfAxis B a)
    (hb : IsJordanHalfAxis B b) (hab : B a b = 1) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    B b (x₂ * jordanZeroPart ha.isPrimitiveAxis b) = 0 := by
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  rw [frobenius_eq_etaPart_of_mem_half hB ha b (half_mul_zero_mem ha hx₂ hb₀),
    eqSI_part7b hB ha hb hab x₂]

private lemma frobenius_b_zero_mul_bZero_of_eq_one {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a b y₀ : A} (ha : IsJordanHalfAxis B a)
    (hb : IsJordanHalfAxis B b) (hab : B a b = 1) (hy₀ : y₀ ∈ eigenspace K a 0) :
    B b (y₀ * jordanZeroPart ha.isPrimitiveAxis b) = 0 := by
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  rw [frobenius_eq_zeroPart_of_mem_zero hB ha b (zero_mul_zero_mem ha hy₀ hb₀),
    mul_comm y₀ (jordanZeroPart ha.isPrimitiveAxis b), frobenius_mul_right hB,
    (eqSI_part8 hB ha hb hab).2.1, LinearMap.map_zero₂]

private lemma frobenius_b_half_mul_half_of_eq_one {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a b u₂ v₂ : A} (ha : IsJordanHalfAxis B a)
    (hab : B a b = 1) (hu₂ : u₂ ∈ eigenspace K a 2⁻¹) (hv₂ : v₂ ∈ eigenspace K a 2⁻¹) :
    B b (u₂ * v₂) = B a (u₂ * v₂) + B (jordanZeroPart ha.isPrimitiveAxis b) (u₂ * v₂) := by
  rw [frobenius_decomp hB ha b (u₂ * v₂), hab, one_mul,
    jordanEtaPart_half_mul_half ha hu₂ hv₂, map_zero, add_zero,
    ← frobenius_eq_zeroPart_left_of_mem_zero hB ha (jordanZeroPart_mem ha.isPrimitiveAxis b)]

private lemma frobenius_a_half_mul_bZero_mul_half {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    B a ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) * y₂) =
      2⁻¹ * B (jordanZeroPart ha.isPrimitiveAxis b) (x₂ * y₂) := by
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  rw [frobenius_axis_half_mul_half hB (half_mul_zero_mem ha hx₂ hb₀),
    mul_comm x₂ (jordanZeroPart ha.isPrimitiveAxis b), hB.mul_left]

private lemma frobenius_b_half_mul_bZero_mul_half_of_eq_one {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a)
    (hb : IsJordanHalfAxis B b) (hab : B a b = 1)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    B b ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) * y₂) =
      2⁻¹ * B (jordanZeroPart ha.isPrimitiveAxis b) (x₂ * y₂) := by
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  rw [frobenius_b_half_mul_half_of_eq_one hB ha hab (half_mul_zero_mem ha hx₂ hb₀) hy₂,
    frobenius_a_half_mul_bZero_mul_half hB ha hx₂, eqSI_part7a hB ha hb hab hx₂ y₂, add_zero]

private lemma frobenius_b_bEta_mul_zero_of_eq_one {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a b y₀ : A} (ha : IsJordanHalfAxis B a)
    (hb : IsJordanHalfAxis B b) (hab : B a b = 1) (hy₀ : y₀ ∈ eigenspace K a 0) :
    B b (jordanEtaPart ha.isPrimitiveAxis b * y₀) = B b y₀ := by
  have hb₂ := jordanEtaPart_mem ha.isPrimitiveAxis b
  rw [frobenius_eq_etaPart_of_mem_half hB ha b (half_mul_zero_mem ha hb₂ hy₀),
    frobenius_mul_right hB, (eqSI_part8 hB ha hb hab).2.2,
    ← frobenius_eq_zeroPart_of_mem_zero hB ha b hy₀]

private lemma frobenius_bZero_bEta_mul_zero_mul_half {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a)
    (hb : IsJordanHalfAxis B b) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹)
    (hy₀ : y₀ ∈ eigenspace K a 0) :
    B (jordanZeroPart ha.isPrimitiveAxis b) ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) =
      4⁻¹ * B b y₀ * B b x₂ := by
  rw [frobenius_mul_right hB, mul_comm (jordanZeroPart ha.isPrimitiveAxis b),
    mul_comm (jordanEtaPart ha.isPrimitiveAxis b) y₀, thmSI_part8 hB ha hb hy₀,
    LinearMap.map_smul₂, smul_eq_mul, ← frobenius_eq_etaPart_of_mem_half hB ha b hx₂]

private lemma frobenius_b_half_mul_bEta_mul_zero_of_eq_one {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a)
    (hb : IsJordanHalfAxis B b) (hab : B a b = 1)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    B b (x₂ * (jordanEtaPart ha.isPrimitiveAxis b * y₀)) =
      2⁻¹ * B b (x₂ * y₀) + 4⁻¹ * B b y₀ * B b x₂ := by
  have hb₂ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have hb₂y₀ := half_mul_zero_mem ha hb₂ hy₀
  rw [frobenius_b_half_mul_half_of_eq_one hB ha hab hx₂ hb₂y₀,
    frobenius_axis_half_mul_half hB hx₂, frobenius_symm hB x₂, hB.mul_left,
    mul_comm y₀ x₂, ← frobenius_eq_etaPart_of_mem_half hB ha b (half_mul_zero_mem ha hx₂ hy₀),
    mul_comm x₂ (jordanEtaPart ha.isPrimitiveAxis b * y₀),
    frobenius_bZero_bEta_mul_zero_mul_half hB ha hb hx₂ hy₀]

private lemma bEta_mul_half_mul_half_mul_bZero_of_eq_one {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a b u₂ v₂ : A} (ha : IsJordanHalfAxis B a)
    (hb : IsJordanHalfAxis B b) (hab : B a b = 1)
    (hu₂ : u₂ ∈ eigenspace K a 2⁻¹) (hv₂ : v₂ ∈ eigenspace K a 2⁻¹) :
    (jordanEtaPart ha.isPrimitiveAxis b * (u₂ * v₂)) * jordanZeroPart ha.isPrimitiveAxis b =
      (4⁻¹ * B (jordanZeroPart ha.isPrimitiveAxis b) (u₂ * v₂)) •
        jordanEtaPart ha.isPrimitiveAxis b := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have hdecomp : u₂ * v₂ = B a (u₂ * v₂) • a + jordanZeroPart ha.isPrimitiveAxis (u₂ * v₂) :=
    half_mul_half_eq hB ha hu₂ hv₂
  have h1 : (jordanEtaPart ha.isPrimitiveAxis b * a) * jordanZeroPart ha.isPrimitiveAxis b = 0 := by
    rw [mul_axis_of_mem_half hb₂, smul_mul_assoc, (eqSI_part8 hB ha hb hab).1, smul_zero]
  nth_rw 1 [hdecomp]
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1, smul_zero, zero_add,
    mul_comm (jordanEtaPart ha.isPrimitiveAxis b),
    thmSI_part8 hB ha hb (jordanZeroPart_mem ha.isPrimitiveAxis (u₂ * v₂)),
    frobenius_eq_zeroPart_of_mem_zero hB ha b (jordanZeroPart_mem ha.isPrimitiveAxis (u₂ * v₂)),
    ← frobenius_eq_zeroPart_left_of_mem_zero hB ha hb₀]

private lemma jordanZeroPart_bEta_mul_half_mul_bZero_of_eq_one {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a b x₂ : A} (ha : IsJordanHalfAxis B a)
    (hb : IsJordanHalfAxis B b) (hab : B a b = 1) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) =
      (4⁻¹ * B b x₂) • jordanZeroPart ha.isPrimitiveAxis b := by
  rw [eqSI_part5a hB ha hb hab hx₂, jordanZeroPart_smul, jordanZeroPart_jordanZeroPart]

private lemma lemma120_part3_zeroPart_of_eq_one {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a)
    (hb : IsJordanHalfAxis B b) (hab : B a b = 1)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₀)) +
      jordanZeroPart ha.isPrimitiveAxis ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) -
      (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀ +
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) * (jordanEtaPart ha.isPrimitiveAxis b * y₀)) +
      (2 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) *
        (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) -
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b))) -
      (2 : K) • (((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) *
        jordanZeroPart ha.isPrimitiveAxis b) = 0 := by
  have h120 := congrArg (jordanZeroPart ha.isPrimitiveAxis) (lemma120_part3 hB ha hb hx₂ hy₀)
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hb₀ : b₀ ∈ eigenspace K a 0 := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ : b₂ ∈ eigenspace K a 2⁻¹ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have hb₂x₂y₀ : jordanZeroPart ha.isPrimitiveAxis ((b₂ * x₂) * y₀) = (b₂ * x₂) * y₀ := by
    rw [jordanZeroPart_mul_of_mem_zero ha _ hy₀, ← half_mul_half_mul_zero ha hb₂ hx₂ hy₀]
  have hb₂x₂y₀b₀ : jordanZeroPart ha.isPrimitiveAxis ((b₂ * x₂) * (y₀ * b₀)) =
      (b₂ * x₂) * (y₀ * b₀) := by
    rw [jordanZeroPart_mul_of_mem_zero ha _ (zero_mul_zero_mem ha hy₀ hb₀),
      ← half_mul_half_mul_zero ha hb₂ hx₂ (zero_mul_zero_mem ha hy₀ hb₀)]
  have hb₂y₀x₂b₀ : jordanZeroPart ha.isPrimitiveAxis (((b₂ * y₀) * x₂) * b₀) =
      ((b₂ * y₀) * x₂) * b₀ := by
    rw [jordanZeroPart_mul_of_mem_zero ha _ hb₀,
      ← half_mul_half_mul_zero ha (half_mul_zero_mem ha hb₂ hy₀) hx₂ hb₀]
  simp only [hab, one_smul, jordanZeroPart_zero, jordanZeroPart_add, jordanZeroPart_sub,
    jordanZeroPart_smul, jordanZeroPart_axis_mul, hb₂x₂y₀, hb₂x₂y₀b₀, hb₂y₀x₂b₀,
    smul_zero, sub_zero] at h120
  exact h120

end PrivateHelpers

/-! ### 2. Lemma 8.2: Half-half identities when $B(a, b) = 1$ -/

section Lemab11

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

private lemma eqab17 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₂ +
      (jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₂ +
      (4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) *
        (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * y₂) *
        (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) =
    (2⁻¹ : K) • (B b y₂ • x₂ + B b x₂ • y₂) +
      B b y₂ • (x₂ * jordanZeroPart ha.isPrimitiveAxis b) +
      B b x₂ • (y₂ * jordanZeroPart ha.isPrimitiveAxis b) +
      B b (x₂ * y₂) • jordanEtaPart ha.isPrimitiveAxis b -
      (x₂ * y₂) * jordanEtaPart ha.isPrimitiveAxis b := by
  have h := lemmaP1212_part2' hB ha hb hx₂ hy₂
  rw [hab, mul_one, mul_one, show (2 - 1 : K) = 1 by ring, one_smul] at h
  exact h

/-- When $B(a, b) = 1$, for all $x_{1/2}, y_{1/2} \in A_{1/2}(a)$,
$$(b_{1/2} y_{1/2})(x_{1/2} b_0) = 2^{-1} B(b, y_{1/2}) (x_{1/2} b_0)
  - 4^{-1} B(b, x_{1/2}) (y_{1/2} b_0) + 2^{-1} B(b_0, x_{1/2} y_{1/2}) b_{1/2}
  - b_{1/2}(y_{1/2}(x_{1/2} b_0)).$$ -/
theorem lemab11_part1 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (jordanEtaPart ha.isPrimitiveAxis b * y₂) * (x₂ * jordanZeroPart ha.isPrimitiveAxis b) =
      (2⁻¹ * B b y₂) • (x₂ * jordanZeroPart ha.isPrimitiveAxis b) -
      (4⁻¹ * B b x₂) • (y₂ * jordanZeroPart ha.isPrimitiveAxis b) +
      (2⁻¹ * B (jordanZeroPart ha.isPrimitiveAxis b) (x₂ * y₂)) •
        jordanEtaPart ha.isPrimitiveAxis b -
      jordanEtaPart ha.isPrimitiveAxis b *
        (y₂ * (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  have h := eqab17 hB ha hb hab (half_mul_zero_mem ha hx₂ hb₀) hy₂
  rw [eqSI_part5a hB ha hb hab hx₂, eqSI_part1 hB ha hb hab hx₂,
    frobenius_b_half_mul_bZero_of_eq_one hB ha hb hab hx₂,
    frobenius_b_half_mul_bZero_mul_half_of_eq_one hB ha hb hab hx₂ hy₂,
    smul_mul_assoc, mul_zero, zero_smul, smul_zero, add_zero, smul_add, smul_smul,
    mul_comm (jordanZeroPart ha.isPrimitiveAxis b) y₂,
    mul_comm ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) * y₂),
    mul_comm (x₂ * jordanZeroPart ha.isPrimitiveAxis b) y₂] at h
  simp only [smul_mul_assoc, mul_comm (jordanZeroPart ha.isPrimitiveAxis b),
    eqSI_part1 hB ha hb hab hy₂, smul_zero, zero_smul, add_zero] at h
  linear_combination (norm := abel) h

/-- Symmetrized identity for $B(a, b) = 1$ and $x_{1/2}, y_{1/2} \in A_{1/2}(a)$:
$$4(b_{1/2} y_{1/2})(x_{1/2} b_0) + 4(b_{1/2} x_{1/2})(y_{1/2} b_0)
  = B(b, y_{1/2})(x_{1/2} b_0) + B(b, x_{1/2})(y_{1/2} b_0)
    + 4 B(b_0, x_{1/2} y_{1/2}) b_{1/2}
    - 4 b_{1/2}(y_{1/2}(x_{1/2} b_0)) - 4 b_{1/2}(x_{1/2}(y_{1/2} b_0)).$$ -/
theorem lemab11_part2 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * y₂) *
        (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) *
        (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) =
    B b y₂ • (x₂ * jordanZeroPart ha.isPrimitiveAxis b) +
      B b x₂ • (y₂ * jordanZeroPart ha.isPrimitiveAxis b) +
      (4 * B (jordanZeroPart ha.isPrimitiveAxis b) (x₂ * y₂)) •
        jordanEtaPart ha.isPrimitiveAxis b -
      (4 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        (y₂ * (x₂ * jordanZeroPart ha.isPrimitiveAxis b))) -
      (4 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        (x₂ * (y₂ * jordanZeroPart ha.isPrimitiveAxis b))) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have hxy := congrArg ((4 : K) • ·) (lemab11_part1 hB ha hb hab hx₂ hy₂)
  have hyx := congrArg ((4 : K) • ·) (lemab11_part1 hB ha hb hab hy₂ hx₂)
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  rw [mul_comm y₂ x₂] at hyx
  simp only [smul_add, smul_sub, smul_smul, ← mul_assoc,
    show (4 : K) * 2⁻¹ = 2 by field_simp; ring, mul_inv_cancel₀ h4, one_mul] at hxy hyx
  have hcx : (2 * B b y₂) • (x₂ * b₀) - B b y₂ • (x₂ * b₀) = B b y₂ • (x₂ * b₀) := by module
  have hcy : (2 * B b x₂) • (y₂ * b₀) - B b x₂ • (y₂ * b₀) = B b x₂ • (y₂ * b₀) := by module
  have hcb : (2 * B b₀ (x₂ * y₂)) • b₂ + (2 * B b₀ (x₂ * y₂)) • b₂ =
      (4 * B b₀ (x₂ * y₂)) • b₂ := by module
  linear_combination (norm := abel) hxy + hyx + hcx + hcy + hcb

/-- When $B(a, b) = 1$, $((b_{1/2} y_{1/2})(x_{1/2} b_0)) b_0 = 0$ for all
$x_{1/2}, y_{1/2} \in A_{1/2}(a)$. -/
theorem lemab11_part3 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    ((jordanEtaPart ha.isPrimitiveAxis b * y₂) *
      (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) * jordanZeroPart ha.isPrimitiveAxis b = 0 := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  have h := congrArg (· * jordanZeroPart ha.isPrimitiveAxis b)
    (lemab11_part1 hB ha hb hab hx₂ hy₂)
  rw [sub_mul, add_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
    eqSI_part1 hB ha hb hab hx₂, eqSI_part1 hB ha hb hab hy₂, (eqSI_part8 hB ha hb hab).1,
    bEta_mul_half_mul_half_mul_bZero_of_eq_one hB ha hb hab hy₂ (half_mul_zero_mem ha hx₂ hb₀),
    mul_comm y₂ (x₂ * jordanZeroPart ha.isPrimitiveAxis b), eqSI_part7a hB ha hb hab hx₂ y₂,
    mul_zero, zero_smul, smul_zero, smul_zero, smul_zero, sub_self, add_zero, sub_self] at h
  exact h

/-- When $B(a, b) = 1$, for all $x_{1/2}, y_{1/2} \in A_{1/2}(a)$,
$$((b_{1/2} x_{1/2}) y_{1/2}) b_0 + ((b_{1/2} y_{1/2}) x_{1/2}) b_0
  = 2^{-1}\bigl(B(b, y_{1/2})(x_{1/2} b_0) + B(b, x_{1/2})(y_{1/2} b_0)\bigr)
    - 4^{-1} B(b_0, x_{1/2} y_{1/2}) b_{1/2}.$$ -/
theorem lemab11_part4 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    ((jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₂) * jordanZeroPart ha.isPrimitiveAxis b +
      ((jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₂) * jordanZeroPart ha.isPrimitiveAxis b =
    (2⁻¹ : K) • (B b y₂ • (x₂ * jordanZeroPart ha.isPrimitiveAxis b) +
        B b x₂ • (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) -
      (4⁻¹ * B (jordanZeroPart ha.isPrimitiveAxis b) (x₂ * y₂)) •
        jordanEtaPart ha.isPrimitiveAxis b := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h := congrArg (· * jordanZeroPart ha.isPrimitiveAxis b) (eqab17 hB ha hb hab hx₂ hy₂)
  simp only [add_mul, sub_mul, smul_mul_assoc,
    lemab11_part3 hB ha hb hab hx₂ hy₂, lemab11_part3 hB ha hb hab hy₂ hx₂,
    eqSI_part1 hB ha hb hab hx₂, eqSI_part1 hB ha hb hab hy₂,
    (eqSI_part8 hB ha hb hab).1, mul_comm (x₂ * y₂) (jordanEtaPart ha.isPrimitiveAxis b),
    bEta_mul_half_mul_half_mul_bZero_of_eq_one hB ha hb hab hx₂ hy₂,
    smul_zero, add_zero] at h
  exact h

/-- Alternative expression for $4(b_{1/2} y_{1/2})(x_{1/2} b_0) + 4(b_{1/2} x_{1/2})(y_{1/2} b_0)$
when $B(a, b) = 1$:
$$4(b_{1/2} y_{1/2})(x_{1/2} b_0) + 4(b_{1/2} x_{1/2})(y_{1/2} b_0)
  = B(b, y_{1/2})(x_{1/2} b_0) + B(b, x_{1/2})(y_{1/2} b_0)
    - 2^{-1} B(b_0, x_{1/2} y_{1/2}) b_{1/2}
    + 2 b_{1/2}(x_{1/2}(y_{1/2} b_0)) + 2 b_{1/2}(y_{1/2}(x_{1/2} b_0)).$$ -/
theorem lemab11_part5 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * y₂) *
        (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) *
        (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) =
    B b y₂ • (x₂ * jordanZeroPart ha.isPrimitiveAxis b) +
      B b x₂ • (y₂ * jordanZeroPart ha.isPrimitiveAxis b) -
      (2⁻¹ * B (jordanZeroPart ha.isPrimitiveAxis b) (x₂ * y₂)) •
        jordanEtaPart ha.isPrimitiveAxis b +
      (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        (x₂ * (y₂ * jordanZeroPart ha.isPrimitiveAxis b))) +
      (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        (y₂ * (x₂ * jordanZeroPart ha.isPrimitiveAxis b))) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h3b := lemma1212_part3b hB ha hb hx₂ hy₂
  have h4' := congrArg ((2 : K) • ·) (lemab11_part4 hB ha hb hab hx₂ hy₂)
  simp only [hab, sub_self, mul_zero, zero_smul, zero_add] at h3b
  simp only [smul_add, smul_sub, smul_smul, ← mul_assoc, mul_inv_cancel₀ h2, one_mul,
    show (2 : K) * 4⁻¹ = 2⁻¹ by field_simp; ring] at h4'
  linear_combination (norm := abel) h3b + h4'

/-- When $B(a, b) = 1$, for all $x_{1/2}, y_{1/2} \in A_{1/2}(a)$,
$$6\bigl(b_{1/2}(y_{1/2}(x_{1/2} b_0)) + b_{1/2}(x_{1/2}(y_{1/2} b_0))\bigr)
  = \tfrac{9}{2} B(b_0, x_{1/2} y_{1/2}) b_{1/2}.$$ -/
theorem lemab11_part6 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (6 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
          (y₂ * (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
        jordanEtaPart ha.isPrimitiveAxis b *
          (x₂ * (y₂ * jordanZeroPart ha.isPrimitiveAxis b))) =
      ((9 : K) / 2 * B (jordanZeroPart ha.isPrimitiveAxis b) (x₂ * y₂)) •
        jordanEtaPart ha.isPrimitiveAxis b := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hp2 := lemab11_part2 hB ha hb hab hx₂ hy₂
  have hp5 := lemab11_part5 hB ha hb hab hx₂ hy₂
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have h6 : (6 : K) • (b₂ * (y₂ * (x₂ * b₀)) + b₂ * (x₂ * (y₂ * b₀))) =
      (4 : K) • (b₂ * (y₂ * (x₂ * b₀))) + (2 : K) • (b₂ * (y₂ * (x₂ * b₀))) +
      ((4 : K) • (b₂ * (x₂ * (y₂ * b₀))) + (2 : K) • (b₂ * (x₂ * (y₂ * b₀)))) := by module
  have h92 : ((9 : K) / 2 * B b₀ (x₂ * y₂)) • b₂ =
      (4 * B b₀ (x₂ * y₂)) • b₂ + (2⁻¹ * B b₀ (x₂ * y₂)) • b₂ := by
    rw [← add_smul]
    congr 1
    field_simp
    ring
  rw [h6, h92]
  linear_combination (norm := abel) hp2 - hp5

end Lemab11

/-! ### 3. Lemma 8.3 and Lemma 8.4 -/

section Claim1AndLem85

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

private lemma eq1P12121 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    jordanZeroPart ha.isPrimitiveAxis (x₂ * (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      jordanZeroPart ha.isPrimitiveAxis (y₂ * (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (4 : K) • jordanZeroPart ha.isPrimitiveAxis
        ((x₂ * jordanEtaPart ha.isPrimitiveAxis b) *
          (y₂ * jordanEtaPart ha.isPrimitiveAxis b)) +
      (4 : K) • jordanZeroPart ha.isPrimitiveAxis
        ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) *
          (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) =
    B b y₂ • jordanZeroPart ha.isPrimitiveAxis (x₂ * jordanEtaPart ha.isPrimitiveAxis b) +
      B b x₂ • jordanZeroPart ha.isPrimitiveAxis (y₂ * jordanEtaPart ha.isPrimitiveAxis b) -
      (x₂ * y₂) * jordanZeroPart ha.isPrimitiveAxis b +
      B b (x₂ * y₂) • jordanZeroPart ha.isPrimitiveAxis b := by
  have h := lemmaP1212_part1_zeroPart hB ha hb hx₂ hy₂
  simp only [hab, show (2 * (1 : K) - 1) = 1 by ring, sub_self, mul_zero, one_smul, zero_smul] at h
  linear_combination (norm := abel) h

/-- When $B(a, b) = 1$, for all $x_{1/2} \in A_{1/2}(a)$ and $y_0 \in A_0(a)$,
$$((b_{1/2} y_0)(x_{1/2} b_0))_0 + 2(x_{1/2} b_{1/2})(y_0 b_0)
  = \tfrac{3}{4} B(b, y_0) (x_{1/2} b_{1/2})_0 + 2^{-1} B(b, x_{1/2}) (y_0 b_0)
    - (x_{1/2}(b_{1/2} y_0)) b_0 + 2^{-1} B(b, x_{1/2} y_0) b_0.$$ -/
theorem claim1_part1 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanZeroPart ha.isPrimitiveAxis
        ((jordanEtaPart ha.isPrimitiveAxis b * y₀) *
          (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (2 : K) • ((x₂ * jordanEtaPart ha.isPrimitiveAxis b) *
        (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) =
    ((3 : K) / 4 * B b y₀) •
        jordanZeroPart ha.isPrimitiveAxis (x₂ * jordanEtaPart ha.isPrimitiveAxis b) +
      (2⁻¹ * B b x₂) • (y₀ * jordanZeroPart ha.isPrimitiveAxis b) -
      (x₂ * (jordanEtaPart ha.isPrimitiveAxis b * y₀)) * jordanZeroPart ha.isPrimitiveAxis b +
      (2⁻¹ * B b (x₂ * y₀)) • jordanZeroPart ha.isPrimitiveAxis b := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have h := eq1P12121 hB ha hb hab hx₂ (half_mul_zero_mem ha hb₂ hy₀)
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have ht1 : jordanZeroPart ha.isPrimitiveAxis (x₂ * ((b₂ * y₀) * b₀)) =
      (4⁻¹ * B b y₀) • jordanZeroPart ha.isPrimitiveAxis (x₂ * b₂) := by
    rw [mul_comm b₂ y₀, thmSI_part8 hB ha hb hy₀, mul_smul_comm, jordanZeroPart_smul]
  have ht3_mid : (b₂ * y₀) * b₂ = (2⁻¹ * B b y₀) • a + (2⁻¹ : K) • (y₀ * b₀) := by
    rw [mul_comm (b₂ * y₀) b₂]
    exact eqSI_part3 hB ha hb hab hy₀
  have ht3 : (4 : K) • jordanZeroPart ha.isPrimitiveAxis ((x₂ * b₂) * ((b₂ * y₀) * b₂)) =
      (2 : K) • ((x₂ * b₂) * (y₀ * b₀)) := by
    rw [ht3_mid, mul_add, mul_smul_comm, mul_smul_comm, jordanZeroPart_add, jordanZeroPart_smul,
      jordanZeroPart_smul, mul_comm (x₂ * b₂) a, jordanZeroPart_axis_mul, smul_zero, zero_add,
      jordanZeroPart_mul_of_mem_zero ha _ (zero_mul_zero_mem ha hy₀ hb₀),
      ← half_mul_half_mul_zero ha hx₂ hb₂ (zero_mul_zero_mem ha hy₀ hb₀), smul_smul,
      show (4 : K) * 2⁻¹ = 2 by field_simp; ring]
  have ht4 : (4 : K) • jordanZeroPart ha.isPrimitiveAxis ((x₂ * b₀) * ((b₂ * y₀) * b₀)) =
      (4⁻¹ * B b y₀ * B b x₂) • b₀ := by
    rw [mul_comm b₂ y₀, thmSI_part8 hB ha hb hy₀, mul_smul_comm, jordanZeroPart_smul,
      mul_comm (x₂ * b₀) b₂, jordanZeroPart_bEta_mul_half_mul_bZero_of_eq_one hB ha hb hab hx₂,
      smul_smul, smul_smul]
    congr 1; field_simp
  have hr2 : jordanZeroPart ha.isPrimitiveAxis ((b₂ * y₀) * b₂) = (2⁻¹ : K) • (y₀ * b₀) := by
    rw [ht3_mid, jordanZeroPart_add, jordanZeroPart_smul, jordanZeroPart_self, smul_zero, zero_add,
      jordanZeroPart_smul,
      jordanZeroPart_eq_self_of_mem_zero ha.isPrimitiveAxis (zero_mul_zero_mem ha hy₀ hb₀)]
  rw [ht1, ht3, ht4, hr2, frobenius_b_bEta_mul_zero_of_eq_one hB ha hb hab hy₀,
    frobenius_b_half_mul_bEta_mul_zero_of_eq_one hB ha hb hab hx₂ hy₀,
    smul_smul, add_smul, show B b x₂ * 2⁻¹ = 2⁻¹ * B b x₂ by ring] at h
  have h34 : ((3 : K) / 4 * B b y₀) • jordanZeroPart ha.isPrimitiveAxis (x₂ * b₂) =
      B b y₀ • jordanZeroPart ha.isPrimitiveAxis (x₂ * b₂) -
      (4⁻¹ * B b y₀) • jordanZeroPart ha.isPrimitiveAxis (x₂ * b₂) := by
    rw [← sub_smul]; congr 1; field_simp; ring
  rw [h34]
  linear_combination (norm := abel) h

/-- When $B(a, b) = 1$, for all $x_{1/2}, y_{1/2} \in A_{1/2}(a)$,
$$((x_{1/2} b_0)(y_{1/2} b_0))_0 + ((x_{1/2} b_0) y_{1/2}) b_0
  - 2^{-1} B(b_0, x_{1/2} y_{1/2}) b_0 = 0.$$ -/
theorem claim1_part2 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    jordanZeroPart ha.isPrimitiveAxis
        ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) *
          (y₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) * y₂) * jordanZeroPart ha.isPrimitiveAxis b -
      (2⁻¹ * B (jordanZeroPart ha.isPrimitiveAxis b) (x₂ * y₂)) •
        jordanZeroPart ha.isPrimitiveAxis b = 0 := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  have h := eq1P12121 hB ha hb hab (half_mul_zero_mem ha hx₂ hb₀) hy₂
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hprod : ((x₂ * b₀) * b₂) * (y₂ * b₂) = (4⁻¹ * B b x₂) • (b₀ * (y₂ * b₂)) := by
    rw [mul_comm (x₂ * b₀) b₂, eqSI_part5a hB ha hb hab hx₂, smul_mul_assoc]
  have h4term : (4 : K) • jordanZeroPart ha.isPrimitiveAxis (((x₂ * b₀) * b₂) * (y₂ * b₂)) =
      (4⁻¹ * B b x₂ * B b y₂) • b₀ := by
    rw [hprod, mul_comm b₀ (y₂ * b₂), mul_comm y₂ b₂, eqSI_part5b hB ha hb hab hy₂,
      smul_smul, jordanZeroPart_smul, jordanZeroPart_jordanZeroPart, smul_smul]
    congr 1; field_simp
  rw [eqSI_part1 hB ha hb hab hx₂, mul_zero, zero_mul, jordanZeroPart_zero, smul_zero, add_zero,
    h4term, frobenius_b_half_mul_bZero_of_eq_one hB ha hb hab hx₂, zero_smul, add_zero,
    mul_comm (x₂ * b₀) b₂, jordanZeroPart_bEta_mul_half_mul_bZero_of_eq_one hB ha hb hab hx₂,
    frobenius_b_half_mul_bZero_mul_half_of_eq_one hB ha hb hab hx₂ hy₂, smul_smul,
    show B b y₂ * (4⁻¹ * B b x₂) = 4⁻¹ * B b x₂ * B b y₂ by ring] at h
  linear_combination (norm := abel) h

/-- When $B(a, b) = 1$, for all $x_{1/2} \in A_{1/2}(a)$ and $y_0 \in A_0(a)$,
$$((x_{1/2} b_0)(b_{1/2} y_0)) b_0 = 16^{-1} B(b, x_{1/2}) B(b, y_0) b_0.$$ -/
theorem claim1_part3 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) *
        (jordanEtaPart ha.isPrimitiveAxis b * y₀)) * jordanZeroPart ha.isPrimitiveAxis b =
      ((16⁻¹ : K) * B b x₂ * B b y₀) • jordanZeroPart ha.isPrimitiveAxis b := by
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have h := cor120a hB ha hb hx₂ hy₀
  rw [hab, sub_self, mul_zero, zero_smul, zero_add,
    ← half_mul_half_mul_zero ha (half_mul_zero_mem ha hb₂ hy₀) (half_mul_zero_mem ha hx₂ hb₀) hb₀,
    mul_comm (jordanEtaPart ha.isPrimitiveAxis b * y₀)
      (x₂ * jordanZeroPart ha.isPrimitiveAxis b)] at h
  exact h

/-- When $B(a, b) = 1$, for all $x_{1/2} \in A_{1/2}(a)$ and $y_0 \in A_0(a)$,
$$(b_{1/2}(x_{1/2}(y_0 b_0)))_0 + 4^{-1} B(b, y_0) (b_{1/2} x_{1/2})_0
  - (b_{1/2} x_{1/2})(y_0 b_0) = 0.$$ -/
theorem claim1_part4 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          (x₂ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b))) +
      (4⁻¹ * B b y₀) •
        jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * x₂) -
      (jordanEtaPart ha.isPrimitiveAxis b * x₂) * (y₀ * jordanZeroPart ha.isPrimitiveAxis b) =
      0 := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h8 : (8 : K) ≠ 0 := eight_ne_zero
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have h := lemma120_part3_zeroPart_of_eq_one hB ha hb hab hx₂ (zero_mul_zero_mem ha hy₀ hb₀)
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have ht2 : jordanZeroPart ha.isPrimitiveAxis ((b₂ * (y₀ * b₀)) * x₂) =
      (4⁻¹ * B b y₀) • jordanZeroPart ha.isPrimitiveAxis (b₂ * x₂) := by
    rw [eqSI_part6 hB ha hb hab hy₀, smul_mul_assoc, jordanZeroPart_smul]
  have ht4 : (2 : K) • jordanZeroPart ha.isPrimitiveAxis ((x₂ * b₀) * (b₂ * (y₀ * b₀))) =
      (8⁻¹ * B b y₀ * B b x₂) • b₀ := by
    rw [eqSI_part6 hB ha hb hab hy₀, mul_smul_comm, jordanZeroPart_smul, mul_comm (x₂ * b₀) b₂,
      jordanZeroPart_bEta_mul_half_mul_bZero_of_eq_one hB ha hb hab hx₂, smul_smul, smul_smul]
    congr 1; field_simp; ring
  have ht5 : (2 : K) • ((b₂ * x₂) * ((y₀ * b₀) * b₀)) = (4⁻¹ * B b y₀ * B b x₂) • b₀ := by
    rw [eqSI_part2 hB ha hb hab hy₀, mul_smul_comm, eqSI_part5b hB ha hb hab hx₂,
      smul_smul, smul_smul]
    congr 1; field_simp
  have ht6 : (2 : K) • jordanZeroPart ha.isPrimitiveAxis (b₂ * (x₂ * ((y₀ * b₀) * b₀))) =
      (4⁻¹ * B b y₀ * B b x₂) • b₀ := by
    rw [eqSI_part2 hB ha hb hab hy₀, mul_smul_comm, mul_smul_comm, jordanZeroPart_smul,
      jordanZeroPart_bEta_mul_half_mul_bZero_of_eq_one hB ha hb hab hx₂, smul_smul, smul_smul]
    congr 1; field_simp
  have ht7 : (2 : K) • (((b₂ * (y₀ * b₀)) * x₂) * b₀) = (8⁻¹ * B b y₀ * B b x₂) • b₀ := by
    rw [eqSI_part6 hB ha hb hab hy₀, smul_mul_assoc, smul_mul_assoc, eqSI_part5b hB ha hb hab hx₂,
      smul_smul, smul_smul]
    congr 1; field_simp; ring
  rw [ht2, ht4, ht5, ht6, ht7] at h
  linear_combination (norm := abel) h

/-- When $B(a, b) = 1$, for all $x_{1/2} \in A_{1/2}(a)$ and $y_0 \in A_0(a)$,
$$(b_{1/2}(x_{1/2} y_0))_0 + ((b_{1/2} y_0) x_{1/2})_0 - (b_{1/2} x_{1/2}) y_0
  + 2 ((x_{1/2} b_0)(b_{1/2} y_0))_0 + 2^{-1} B(b, y_0) (b_{1/2} x_{1/2})_0
  - 2 ((b_{1/2} y_0) x_{1/2}) b_0 = 0.$$ -/
theorem claim1_part5 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₀)) +
      jordanZeroPart ha.isPrimitiveAxis ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) -
      (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀ +
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) *
          (jordanEtaPart ha.isPrimitiveAxis b * y₀)) +
      (2⁻¹ * B b y₀) •
        jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * x₂) -
      (2 : K) • (((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) *
        jordanZeroPart ha.isPrimitiveAxis b) = 0 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h120 := lemma120_part3_zeroPart_of_eq_one hB ha hb hab hx₂ hy₀
  have hc4 := congrArg ((2 : K) • ·) (claim1_part4 hB ha hb hab hx₂ hy₀)
  simp only [smul_add, smul_sub, smul_zero, smul_smul, ← mul_assoc,
    show (2 : K) * 4⁻¹ = 2⁻¹ by field_simp; ring] at hc4
  linear_combination (norm := abel) h120 + hc4

/-- When $B(a, b) = 1$, for all $x_{1/2} \in A_{1/2}(a)$ and $y_0 \in A_0(a)$,
$$(b_{1/2}((x_{1/2} b_0) y_0))_0 + ((b_{1/2} y_0)(x_{1/2} b_0))_0
  - 4^{-1} B(b, x_{1/2}) (y_0 b_0) = 0.$$ -/
theorem claim1_part6 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) * y₀)) +
      jordanZeroPart ha.isPrimitiveAxis
        ((jordanEtaPart ha.isPrimitiveAxis b * y₀) *
          (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) -
      (4⁻¹ * B b x₂) • (y₀ * jordanZeroPart ha.isPrimitiveAxis b) = 0 := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h8 : (8 : K) ≠ 0 := eight_ne_zero
  have h16 : (16 : K) ≠ 0 := sixteen_ne_zero
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  have h := claim1_part5 hB ha hb hab (half_mul_zero_mem ha hx₂ hb₀) hy₀
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  rw [eqSI_part5a hB ha hb hab hx₂, eqSI_part1 hB ha hb hab hx₂, zero_mul, jordanZeroPart_zero,
    smul_zero, add_zero, smul_mul_assoc, jordanZeroPart_smul, jordanZeroPart_jordanZeroPart,
    mul_comm (b₂ * y₀) (x₂ * b₀), claim1_part3 hB ha hb hab hx₂ hy₀,
    smul_smul, smul_smul, mul_comm b₀ y₀] at h
  have hcancel : (2⁻¹ * B b y₀ * (4⁻¹ * B b x₂)) • b₀ -
      (2 * ((16⁻¹ : K) * B b x₂ * B b y₀)) • b₀ = 0 := by
    rw [← sub_smul,
      show (2⁻¹ * B b y₀ * (4⁻¹ * B b x₂) - 2 * ((16⁻¹ : K) * B b x₂ * B b y₀) : K) = 0 by
        field_simp; ring,
      zero_smul]
  rw [mul_comm (x₂ * b₀) (b₂ * y₀)] at h
  linear_combination (norm := abel) h - hcancel

/-- When $B(a, b) = 1$, for all $x_{1/2} \in A_{1/2}(a)$ and $y_0 \in A_0(a)$,
$$\bigl((b_{1/2}(x_{1/2} y_0))_0 + ((b_{1/2} y_0) x_{1/2})_0 - (b_{1/2} x_{1/2}) y_0\bigr) b_0
  = 4^{-1} B(b, x_{1/2} y_0) b_0 + ((b_{1/2} y_0) x_{1/2}) b_0 - ((b_{1/2} x_{1/2}) y_0) b_0
  = 0.$$ -/
theorem claim1_part7i {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    (jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₀)) +
        jordanZeroPart ha.isPrimitiveAxis ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) -
        (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀) *
      jordanZeroPart ha.isPrimitiveAxis b =
      (4⁻¹ * B b (x₂ * y₀)) • jordanZeroPart ha.isPrimitiveAxis b +
        ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) * jordanZeroPart ha.isPrimitiveAxis b -
        ((jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀) * jordanZeroPart ha.isPrimitiveAxis b ∧
    (4⁻¹ * B b (x₂ * y₀)) • jordanZeroPart ha.isPrimitiveAxis b +
      ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) * jordanZeroPart ha.isPrimitiveAxis b -
      ((jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀) * jordanZeroPart ha.isPrimitiveAxis b =
      0 := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h8 : (8 : K) ≠ 0 := eight_ne_zero
  have h16 : (16 : K) ≠ 0 := sixteen_ne_zero
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have hb₂y₀ := half_mul_zero_mem ha hb₂ hy₀
  have hfirst :
      (jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₀)) +
        jordanZeroPart ha.isPrimitiveAxis ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) -
        (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀) * jordanZeroPart ha.isPrimitiveAxis b =
      (4⁻¹ * B b (x₂ * y₀)) • jordanZeroPart ha.isPrimitiveAxis b +
        ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) * jordanZeroPart ha.isPrimitiveAxis b -
        ((jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀) * jordanZeroPart ha.isPrimitiveAxis b := by
    rw [sub_mul, add_mul, ← half_mul_half_mul_zero ha hb₂ (half_mul_zero_mem ha hx₂ hy₀) hb₀,
      eqSI_part5b hB ha hb hab (half_mul_zero_mem ha hx₂ hy₀),
      ← half_mul_half_mul_zero ha hb₂y₀ hx₂ hb₀]
  refine ⟨hfirst, ?_⟩
  have h5 := congrArg (· * jordanZeroPart ha.isPrimitiveAxis b) (claim1_part5 hB ha hb hab hx₂ hy₀)
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hterm4 : jordanZeroPart ha.isPrimitiveAxis ((x₂ * b₀) * (b₂ * y₀)) * b₀ =
      ((16⁻¹ : K) * B b x₂ * B b y₀) • b₀ := by
    rw [← half_mul_half_mul_zero ha (half_mul_zero_mem ha hx₂ hb₀) hb₂y₀ hb₀]
    exact claim1_part3 hB ha hb hab hx₂ hy₀
  have hterm5 : jordanZeroPart ha.isPrimitiveAxis (b₂ * x₂) * b₀ = (4⁻¹ * B b x₂) • b₀ := by
    rw [← half_mul_half_mul_zero ha hb₂ hx₂ hb₀]
    exact eqSI_part5b hB ha hb hab hx₂
  have hterm6 : (((b₂ * y₀) * x₂) * b₀) * b₀ = (8⁻¹ * B b y₀ * B b x₂) • b₀ := by
    rw [half_mul_half_mul_zero ha hb₂y₀ hx₂ hb₀,
      eqSI_part2 hB ha hb hab (jordanZeroPart_mem ha.isPrimitiveAxis ((b₂ * y₀) * x₂)),
      frobenius_eq_zeroPart_of_mem_zero hB ha b
        (jordanZeroPart_mem ha.isPrimitiveAxis ((b₂ * y₀) * x₂)),
      ← frobenius_eq_zeroPart_left_of_mem_zero hB ha hb₀,
      frobenius_bZero_bEta_mul_zero_mul_half hB ha hb hx₂ hy₀]
    congr 1; field_simp; ring
  rw [zero_mul, sub_mul, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
    hfirst, hterm4, hterm5, hterm6, smul_smul, smul_smul, smul_smul] at h5
  have hcancel : (2 * ((16⁻¹ : K) * B b x₂ * B b y₀)) • b₀ +
      (2⁻¹ * B b y₀ * (4⁻¹ * B b x₂)) • b₀ - (2 * (8⁻¹ * B b y₀ * B b x₂)) • b₀ = 0 := by
    rw [← add_smul, ← sub_smul,
      show (2 * ((16⁻¹ : K) * B b x₂ * B b y₀) + 2⁻¹ * B b y₀ * (4⁻¹ * B b x₂) -
        2 * (8⁻¹ * B b y₀ * B b x₂) : K) = 0 by field_simp; ring,
      zero_smul]
  linear_combination (norm := abel) h5 - hcancel

/-- When $B(a, b) = 1$, for all $x_{1/2} \in A_{1/2}(a)$ and $y_0 \in A_0(a)$,
$$(b_{1/2}(x_{1/2} y_0))_0 - (b_{1/2} x_{1/2}) y_0 + ((b_{1/2} y_0) x_{1/2})_0
  = 2 (b_{1/2}(x_{1/2}(y_0 b_0)))_0 - 2 (b_{1/2}((x_{1/2} b_0) y_0))_0
    - 2^{-1} B(b, x_{1/2} y_0) b_0.$$ -/
theorem claim1_part7ii {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₀)) -
        (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀ +
        jordanZeroPart ha.isPrimitiveAxis ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) =
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          (x₂ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b))) -
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) * y₀)) -
      (2⁻¹ * B b (x₂ * y₀)) • jordanZeroPart ha.isPrimitiveAxis b := by
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have himp := importantprop1 hB ha hb hx₂ hy₀
  have h7i := claim1_part7i hB ha hb hab hx₂ hy₀
  have hzero :
      (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₀) -
        (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀ +
        (jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) *
      jordanZeroPart ha.isPrimitiveAxis b = 0 := by
    rw [add_mul, sub_mul, half_mul_half_mul_zero ha hb₂ (half_mul_zero_mem ha hx₂ hy₀) hb₀,
      half_mul_half_mul_zero ha (half_mul_zero_mem ha hb₂ hy₀) hx₂ hb₀]
    have hsum :
        (jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₀)) +
          jordanZeroPart ha.isPrimitiveAxis ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) -
          (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀) *
        jordanZeroPart ha.isPrimitiveAxis b = 0 :=
      h7i.1.trans h7i.2
    rw [sub_mul, add_mul] at hsum
    linear_combination (norm := abel) hsum
  rw [hzero, smul_zero, zero_add] at himp
  exact himp

/-- When $B(a, b) = 1$, for all $x_{1/2} \in A_{1/2}(a)$ and $y_0 \in A_0(a)$,
$$((b_{1/2} y_0) x_{1/2}) b_0 - 2^{-1} B(b, x_{1/2} y_0) b_0
  = -\tfrac{3}{4} B(b, x_{1/2} y_0) b_0 + ((b_{1/2} x_{1/2}) y_0) b_0.$$ -/
theorem claim1_part7iii {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) * jordanZeroPart ha.isPrimitiveAxis b -
        (2⁻¹ * B b (x₂ * y₀)) • jordanZeroPart ha.isPrimitiveAxis b =
      -((3 : K) / 4 * B b (x₂ * y₀)) • jordanZeroPart ha.isPrimitiveAxis b +
        ((jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀) * jordanZeroPart ha.isPrimitiveAxis b := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h := (claim1_part7i hB ha hb hab hx₂ hy₀).2
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  have h34 : -((3 : K) / 4 * B b (x₂ * y₀)) • b₀ =
      -((4⁻¹ * B b (x₂ * y₀)) • b₀) - (2⁻¹ * B b (x₂ * y₀)) • b₀ := by
    rw [← neg_smul, ← sub_smul]
    congr 1; field_simp; ring
  rw [h34]
  linear_combination (norm := abel) h

/-- When $B(a, b) = 1$, for all $x_{1/2} \in A_{1/2}(a)$ and $y_0 \in A_0(a)$,
$$2 (b_{1/2} y_0)(x_{1/2} b_0) + 2 (b_{1/2} x_{1/2})(y_0 b_0)
  - 2 ((b_{1/2} x_{1/2}) y_0) b_0 - 2 b_{1/2}((x_{1/2} b_0) y_0) = 0.$$ -/
theorem lem_8_5 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    (2 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * y₀) *
        (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (2 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) *
        (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) -
      (2 : K) • (((jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀) *
        jordanZeroPart ha.isPrimitiveAxis b) -
      (2 : K) • (jordanEtaPart ha.isPrimitiveAxis b *
        ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) * y₀)) = 0 := by
  have h := lemma012_part3 hB ha hb hy₀ hx₂
  simp only [hab, sub_self, zero_smul, zero_add] at h
  exact h

end Claim1AndLem85

/-! ### 4. Lemma 8.5 -/

section Fact7

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

/-- When $B(a, b) = 1$, $(x_0 b_0)(y_0 b_0) = (x_0(y_0 b_0)) b_0$ for all
$x_0, y_0 \in A_0(a)$. -/
theorem fact7_part1 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₀ : x₀ ∈ eigenspace K a 0) (hy₀ : y₀ ∈ eigenspace K a 0) :
    (x₀ * jordanZeroPart ha.isPrimitiveAxis b) * (y₀ * jordanZeroPart ha.isPrimitiveAxis b) =
      (x₀ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) * jordanZeroPart ha.isPrimitiveAxis b := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have h := lemmaP_part9 hB ha hb hx₀ (zero_mul_zero_mem ha hy₀ hb₀)
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hl2 : (2 : K) • ((x₀ * b₀) * ((y₀ * b₀) * b₀)) = (2⁻¹ * B b x₀ * B b y₀) • b₀ := by
    rw [eqSI_part2 hB ha hb hab hy₀, mul_smul_comm, eqSI_part2 hB ha hb hab hx₀,
      smul_smul, smul_smul]
    congr 1; field_simp
  have hl3 : (2 : K) • jordanZeroPart ha.isPrimitiveAxis ((b₂ * x₀) * (b₂ * (y₀ * b₀))) =
      (4⁻¹ * B b y₀) • (x₀ * b₀) := by
    rw [eqSI_part6 hB ha hb hab hy₀, mul_smul_comm, jordanZeroPart_smul,
      mul_comm (b₂ * x₀) b₂, eqSI_part3 hB ha hb hab hx₀, jordanZeroPart_add,
      jordanZeroPart_smul, jordanZeroPart_self, smul_zero, zero_add, jordanZeroPart_smul,
      jordanZeroPart_eq_self_of_mem_zero ha.isPrimitiveAxis (zero_mul_zero_mem ha hx₀ hb₀),
      smul_smul, smul_smul]
    congr 1; field_simp
  have hr2 : (2 : K) • ((x₀ * ((y₀ * b₀) * b₀)) * b₀) = (2⁻¹ * B b x₀ * B b y₀) • b₀ := by
    rw [eqSI_part2 hB ha hb hab hy₀, mul_smul_comm, smul_mul_assoc, eqSI_part2 hB ha hb hab hx₀,
      smul_smul, smul_smul]
    congr 1; field_simp
  have hr3 : (2 : K) • jordanZeroPart ha.isPrimitiveAxis (b₂ * ((b₂ * (y₀ * b₀)) * x₀)) =
      (4⁻¹ * B b y₀) • (x₀ * b₀) := by
    rw [eqSI_part6 hB ha hb hab hy₀, smul_mul_assoc, mul_smul_comm, jordanZeroPart_smul,
      eqSI_part3 hB ha hb hab hx₀, jordanZeroPart_add, jordanZeroPart_smul, jordanZeroPart_self,
      smul_zero, zero_add, jordanZeroPart_smul,
      jordanZeroPart_eq_self_of_mem_zero ha.isPrimitiveAxis (zero_mul_zero_mem ha hx₀ hb₀),
      smul_smul, smul_smul]
    congr 1; field_simp
  rw [hl2, hl3, hr2, hr3, mul_comm (y₀ * b₀) (x₀ * b₀)] at h
  linear_combination (norm := abel) -h

/-- When $B(a, b) = 1$, for all $x_0, y_0 \in A_0(a)$,
$$(x_0 y_0) b_0 + 2 ((b_{1/2} x_0)(b_{1/2} y_0))_0
  = y_0(x_0 b_0) + 2 (b_{1/2}((b_{1/2} y_0) x_0))_0.$$ -/
theorem fact7_part2 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₀ : x₀ ∈ eigenspace K a 0) (hy₀ : y₀ ∈ eigenspace K a 0) :
    (x₀ * y₀) * jordanZeroPart ha.isPrimitiveAxis b +
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        ((jordanEtaPart ha.isPrimitiveAxis b * x₀) *
          (jordanEtaPart ha.isPrimitiveAxis b * y₀)) =
    y₀ * (x₀ * jordanZeroPart ha.isPrimitiveAxis b) +
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₀)) := by
  have h9 := lemmaP_part9 hB ha hb hx₀ hy₀
  rw [fact7_part1 hB ha hb hab hx₀ hy₀] at h9
  linear_combination (norm := abel) h9

/-- When $B(a, b) = 1$ and $\mathrm{char}\, K \ne 3$, for all $x_0, y_0 \in A_0(a)$,
$$4 ((b_{1/2} x_0)(b_{1/2} y_0))_0 = y_0(x_0 b_0) + x_0(y_0 b_0) - (x_0 y_0) b_0.$$ -/
theorem fact7_part3 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hchar3 : ringChar K ≠ 3)
    (hx₀ : x₀ ∈ eigenspace K a 0) (hy₀ : y₀ ∈ eigenspace K a 0) :
    (4 : K) • jordanZeroPart ha.isPrimitiveAxis
        ((jordanEtaPart ha.isPrimitiveAxis b * x₀) *
          (jordanEtaPart ha.isPrimitiveAxis b * y₀)) =
      y₀ * (x₀ * jordanZeroPart ha.isPrimitiveAxis b) +
        x₀ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b) -
        (x₀ * y₀) * jordanZeroPart ha.isPrimitiveAxis b := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hab4 : B a b ≠ (4⁻¹ : K) := hab ▸ one_ne_four_inv hchar3
  have hxy := fact7_part2 hB ha hb hab hx₀ hy₀
  have hyx := fact7_part2 hB ha hb hab hy₀ hx₀
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  rw [mul_comm y₀ x₀, mul_comm (b₂ * y₀) (b₂ * x₀)] at hyx
  have h0012 := thm_0012_symm hB ha hb hab4 hx₀ hy₀
  have hsum : (2 : K) • jordanZeroPart ha.isPrimitiveAxis (b₂ * ((b₂ * y₀) * x₀)) +
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis (b₂ * ((b₂ * x₀) * y₀)) =
      (x₀ * y₀) * b₀ := by
    rw [← smul_add, ← jordanZeroPart_add, ← mul_add, add_comm ((b₂ * y₀) * x₀), ← h0012,
      eqSI_part3 hB ha hb hab (zero_mul_zero_mem ha hx₀ hy₀), jordanZeroPart_add,
      jordanZeroPart_smul, jordanZeroPart_self, smul_zero, zero_add, jordanZeroPart_smul,
      jordanZeroPart_eq_self_of_mem_zero ha.isPrimitiveAxis
        (zero_mul_zero_mem ha (zero_mul_zero_mem ha hx₀ hy₀) hb₀),
      smul_smul, mul_inv_cancel₀ h2, one_smul]
  have h4s : (4 : K) • jordanZeroPart ha.isPrimitiveAxis ((b₂ * x₀) * (b₂ * y₀)) =
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis ((b₂ * x₀) * (b₂ * y₀)) +
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis ((b₂ * x₀) * (b₂ * y₀)) := by module
  rw [h4s]
  linear_combination (norm := abel) hxy + hyx + hsum

/-- When $B(a, b) = 1$, for all $x_{1/2} \in A_{1/2}(a)$ and $y_0 \in A_0(a)$,
$$2 ((b_{1/2} y_0)(x_{1/2} b_0))_0 + 2 (b_{1/2}((x_{1/2} b_0) y_0))_0
  - 2^{-1} B(b, x_{1/2}) (y_0 b_0) = 0.$$ -/
theorem fact7_part4ii {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        ((jordanEtaPart ha.isPrimitiveAxis b * y₀) *
          (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) * y₀)) -
      (2⁻¹ * B b x₂) • (y₀ * jordanZeroPart ha.isPrimitiveAxis b) = 0 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h6 := congrArg ((2 : K) • ·) (claim1_part6 hB ha hb hab hx₂ hy₀)
  simp only [smul_add, smul_sub, smul_zero, smul_smul, ← mul_assoc,
    show (2 : K) * 4⁻¹ = 2⁻¹ by field_simp; ring] at h6
  linear_combination (norm := abel) h6

/-- When $B(a, b) = 1$, for all $x_{1/2} \in A_{1/2}(a)$ and $y_0 \in A_0(a)$,
$$2 ((x_{1/2} b_0)(b_{1/2} y_0))_0 - 4^{-1} B(b, x_{1/2}) (y_0 b_0)
  + (b_{1/2} x_{1/2})(y_0 b_0) - ((b_{1/2} x_{1/2}) y_0) b_0 = 0.$$ -/
theorem fact7_part4i {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) *
          (jordanEtaPart ha.isPrimitiveAxis b * y₀)) -
      (4⁻¹ * B b x₂) • (y₀ * jordanZeroPart ha.isPrimitiveAxis b) +
      (jordanEtaPart ha.isPrimitiveAxis b * x₂) * (y₀ * jordanZeroPart ha.isPrimitiveAxis b) -
      ((jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀) * jordanZeroPart ha.isPrimitiveAxis b =
      0 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have h85 := congrArg (jordanZeroPart ha.isPrimitiveAxis) (lem_8_5 hB ha hb hab hx₂ hy₀)
  have h4ii := fact7_part4ii hB ha hb hab hx₂ hy₀
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hm1 : jordanZeroPart ha.isPrimitiveAxis ((b₂ * x₂) * (y₀ * b₀)) =
      (b₂ * x₂) * (y₀ * b₀) := by
    rw [jordanZeroPart_mul_of_mem_zero ha _ (zero_mul_zero_mem ha hy₀ hb₀),
      ← half_mul_half_mul_zero ha hb₂ hx₂ (zero_mul_zero_mem ha hy₀ hb₀)]
  have hm2 : jordanZeroPart ha.isPrimitiveAxis (((b₂ * x₂) * y₀) * b₀) =
      ((b₂ * x₂) * y₀) * b₀ := by
    have hb₂x₂y₀ : (b₂ * x₂) * y₀ ∈ eigenspace K a 0 := by
      rw [half_mul_half_mul_zero ha hb₂ hx₂ hy₀]
      exact zero_mul_zero_mem ha (jordanZeroPart_mem ha.isPrimitiveAxis (b₂ * x₂)) hy₀
    exact jordanZeroPart_eq_self_of_mem_zero ha.isPrimitiveAxis (zero_mul_zero_mem ha hb₂x₂y₀ hb₀)
  simp only [jordanZeroPart_zero, jordanZeroPart_sub, jordanZeroPart_add, jordanZeroPart_smul,
    hm1, hm2] at h85
  have h2eq : (2 : K) • ((2 : K) • jordanZeroPart ha.isPrimitiveAxis ((x₂ * b₀) * (b₂ * y₀)) -
      (4⁻¹ * B b x₂) • (y₀ * b₀) + (b₂ * x₂) * (y₀ * b₀) - ((b₂ * x₂) * y₀) * b₀) = 0 := by
    simp only [smul_sub, smul_add, smul_smul, ← mul_assoc,
      show (2 : K) * 4⁻¹ = 2⁻¹ by field_simp; ring]
    rw [mul_comm (x₂ * b₀) (b₂ * y₀)]
    have h4s : (2 * 2 : K) • jordanZeroPart ha.isPrimitiveAxis ((b₂ * y₀) * (x₂ * b₀)) =
        (2 : K) • jordanZeroPart ha.isPrimitiveAxis ((b₂ * y₀) * (x₂ * b₀)) +
        (2 : K) • jordanZeroPart ha.isPrimitiveAxis ((b₂ * y₀) * (x₂ * b₀)) := by module
    rw [h4s]
    linear_combination (norm := abel) h85 + h4ii
  exact (smul_eq_zero.mp h2eq).resolve_left h2

/-- When $B(a, b) = 1$ and $\mathrm{char}\, K \ne 3$, for all $x_{1/2} \in A_{1/2}(a)$ and
$y_0 \in A_0(a)$,
$$((b_{1/2} y_0)(x_{1/2} b_0))_0 + (x_{1/2} b_{1/2})(y_0 b_0) - 4^{-1} B(b, x_{1/2} y_0) b_0
  = 4^{-1} B(b, y_0) (x_{1/2} b_{1/2})_0 + 4^{-1} B(b, x_{1/2}) (y_0 b_0).$$ -/
theorem fact7_part5i {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hchar3 : ringChar K ≠ 3)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanZeroPart ha.isPrimitiveAxis
        ((jordanEtaPart ha.isPrimitiveAxis b * y₀) *
          (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      (x₂ * jordanEtaPart ha.isPrimitiveAxis b) * (y₀ * jordanZeroPart ha.isPrimitiveAxis b) -
      (4⁻¹ * B b (x₂ * y₀)) • jordanZeroPart ha.isPrimitiveAxis b =
    (4⁻¹ * B b y₀) •
        jordanZeroPart ha.isPrimitiveAxis (x₂ * jordanEtaPart ha.isPrimitiveAxis b) +
      (4⁻¹ * B b x₂) • (y₀ * jordanZeroPart ha.isPrimitiveAxis b) := by
  have h3 : (3 : K) ≠ 0 := three_ne_zero_of_ringChar_ne_three hchar3
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have hc1 := claim1_part1 hB ha hb hab hx₂ hy₀
  have hc7iii := claim1_part7iii hB ha hb hab hx₂ hy₀
  have h4i := fact7_part4i hB ha hb hab hx₂ hy₀
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  rw [mul_comm x₂ (b₂ * y₀)] at hc1
  rw [neg_smul] at hc7iii
  rw [mul_comm (x₂ * b₀) (b₂ * y₀), mul_comm b₂ x₂] at h4i
  have h3eq : (3 : K) • (jordanZeroPart ha.isPrimitiveAxis ((b₂ * y₀) * (x₂ * b₀)) +
      (x₂ * b₂) * (y₀ * b₀) - (4⁻¹ * B b (x₂ * y₀)) • b₀ -
      ((4⁻¹ * B b y₀) • jordanZeroPart ha.isPrimitiveAxis (x₂ * b₂) +
        (4⁻¹ * B b x₂) • (y₀ * b₀))) = 0 := by
    simp only [smul_sub, smul_add, smul_smul, ← mul_assoc]
    have h1 : (3 : K) • jordanZeroPart ha.isPrimitiveAxis ((b₂ * y₀) * (x₂ * b₀)) =
        jordanZeroPart ha.isPrimitiveAxis ((b₂ * y₀) * (x₂ * b₀)) +
        (2 : K) • jordanZeroPart ha.isPrimitiveAxis ((b₂ * y₀) * (x₂ * b₀)) := by module
    have h2' : (3 : K) • ((x₂ * b₂) * (y₀ * b₀)) =
        (2 : K) • ((x₂ * b₂) * (y₀ * b₀)) + (x₂ * b₂) * (y₀ * b₀) := by module
    have h3' : ((3 : K) * 4⁻¹ * B b (x₂ * y₀)) • b₀ =
        ((3 : K) / 4 * B b (x₂ * y₀)) • b₀ := by congr 1; field_simp
    have h4' : ((3 : K) * 4⁻¹ * B b y₀) • jordanZeroPart ha.isPrimitiveAxis (x₂ * b₂) =
        ((3 : K) / 4 * B b y₀) • jordanZeroPart ha.isPrimitiveAxis (x₂ * b₂) := by
      congr 1; field_simp
    have h5' : ((3 : K) * 4⁻¹ * B b x₂) • (y₀ * b₀) =
        (2⁻¹ * B b x₂) • (y₀ * b₀) + (4⁻¹ * B b x₂) • (y₀ * b₀) := by
      rw [← add_smul]; congr 1; field_simp; ring
    rw [h1, h2', h3', h4', h5', mul_comm b₂ x₂] at *
    linear_combination (norm := abel) hc1 - hc7iii + h4i
  exact sub_eq_zero.mp ((smul_eq_zero.mp h3eq).resolve_left h3)

/-- When $B(a, b) = 1$ and $\mathrm{char}\, K \ne 3$, for all $x_{1/2} \in A_{1/2}(a)$ and
$y_0 \in A_0(a)$,
$$((b_{1/2} y_0)(x_{1/2} b_0))_0 + (b_{1/2}(x_{1/2}(y_0 b_0)))_0 - 4^{-1} B(b, x_{1/2} y_0) b_0
  = 4^{-1} B(b, x_{1/2}) (y_0 b_0).$$ -/
theorem fact7_part5ii {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hchar3 : ringChar K ≠ 3)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanZeroPart ha.isPrimitiveAxis
        ((jordanEtaPart ha.isPrimitiveAxis b * y₀) *
          (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          (x₂ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b))) -
      (4⁻¹ * B b (x₂ * y₀)) • jordanZeroPart ha.isPrimitiveAxis b =
    (4⁻¹ * B b x₂) • (y₀ * jordanZeroPart ha.isPrimitiveAxis b) := by
  have h5i := fact7_part5i hB ha hb hab hchar3 hx₂ hy₀
  have hc4 := claim1_part4 hB ha hb hab hx₂ hy₀
  rw [mul_comm x₂ (jordanEtaPart ha.isPrimitiveAxis b)] at h5i
  linear_combination (norm := abel) h5i + hc4

/-- When $B(a, b) = 1$ and $\mathrm{char}\, K \ne 3$, for all $x_{1/2} \in A_{1/2}(a)$ and
$y_0 \in A_0(a)$,
$$-(b_{1/2}((x_{1/2} b_0) y_0))_0 + (b_{1/2}(x_{1/2}(y_0 b_0)))_0
  - 4^{-1} B(b, x_{1/2} y_0) b_0 = 0.$$ -/
theorem fact7_part5iii {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hchar3 : ringChar K ≠ 3)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    -jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) * y₀)) +
      jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          (x₂ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b))) -
      (4⁻¹ * B b (x₂ * y₀)) • jordanZeroPart ha.isPrimitiveAxis b = 0 := by
  have h5ii := fact7_part5ii hB ha hb hab hchar3 hx₂ hy₀
  have hc6 := claim1_part6 hB ha hb hab hx₂ hy₀
  linear_combination (norm := abel) h5ii - hc6

end Fact7

/-! ### 5. Theorem 8.1 and Theorem 1.6 (lines 422–432) -/

section TheoremAb12

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

/-- If $B(a, b) = 1$ and $b_0 = 0$, then the left-multiplication commutator $[L_a, L_b]$ is a
derivation of `A` (over any field of characteristic $\ne 2$). -/
theorem thm_ab12_part1 [IsScalarTower K A A] {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hb₀ : jordanZeroPart ha.isPrimitiveAxis b = 0) :
    mulLeftCommutator K a b ∈ TauCeti.derivationLieAlgebra K A := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [thm_der hB ha b]
  refine ⟨?_, ?_, ?_⟩
  · intro x₀ hx₀ y₀ hy₀
    have heq := eq0012a hB ha hb hx₀ hy₀
    have hBx₀ : B b x₀ = 0 := by
      rw [frobenius_eq_zeroPart_of_mem_zero hB ha b hx₀, hb₀, LinearMap.map_zero₂]
    simp only [hab, mul_one, hBx₀, zero_smul, hb₀, mul_zero, smul_zero, add_zero, sub_zero] at heq
    have hdiff := (smul_eq_zero.mp heq).resolve_left h2
    linear_combination (norm := abel) -hdiff
  · intro x₂ hx₂ y₀ hy₀
    have h120 := lemma120_part3_zeroPart_of_eq_one hB ha hb hab hx₂ hy₀
    simp only [hb₀, mul_zero, zero_mul, jordanZeroPart_zero, smul_zero, add_zero, sub_zero] at h120
    linear_combination (norm := abel) h120
  · intro x₂ hx₂ y₂ hy₂
    have h := eqab17 hB ha hb hab hx₂ hy₂
    have hBb : B b (x₂ * y₂) = B a (x₂ * y₂) := by
      rw [frobenius_b_half_mul_half_of_eq_one hB ha hab hx₂ hy₂, hb₀, LinearMap.map_zero₂, add_zero]
    simp only [hb₀, mul_zero, smul_zero, add_zero, hBb, smul_add, smul_smul,
      mul_comm (x₂ * y₂)] at h
    linear_combination (norm := abel) h

/-- If $B(a, b) = 1$ and $\mathrm{char}\, K \ne 3$, then for all
$x_{1/2}, y_{1/2} \in A_{1/2}(a)$,
$$(x_{1/2} y_{1/2}) b_{1/2} + (b_{1/2} x_{1/2}) y_{1/2} + (b_{1/2} y_{1/2}) x_{1/2}
  = 2^{-1} B(b, y_{1/2}) x_{1/2} + 2^{-1} B(b, x_{1/2}) y_{1/2}
    + B(a, x_{1/2} y_{1/2}) b_{1/2}.$$ -/
theorem thm_ab12_part2i {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hchar3 : ringChar K ≠ 3)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₂ : y₂ ∈ eigenspace K a 2⁻¹) :
    (x₂ * y₂) * jordanEtaPart ha.isPrimitiveAxis b +
        (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₂ +
        (jordanEtaPart ha.isPrimitiveAxis b * y₂) * x₂ =
      (2⁻¹ * B b y₂) • x₂ + (2⁻¹ * B b x₂) • y₂ +
        B a (x₂ * y₂) • jordanEtaPart ha.isPrimitiveAxis b := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h3 : (3 : K) ≠ 0 := three_ne_zero_of_ringChar_ne_three hchar3
  have h6 : (6 : K) ≠ 0 := by
    simpa only [show (6 : K) = 2 * 3 by ring] using mul_ne_zero h2 h3
  have h17 := eqab17 hB ha hb hab hx₂ hy₂
  rw [frobenius_b_half_mul_half_of_eq_one hB ha hab hx₂ hy₂, add_smul, smul_add, smul_smul,
    smul_smul] at h17
  have hl2 := lemab11_part2 hB ha hb hab hx₂ hy₂
  have hl6 := lemab11_part6 hB ha hb hab hx₂ hy₂
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have h4sum : (4 : K) • (b₂ * (y₂ * (x₂ * b₀))) + (4 : K) • (b₂ * (x₂ * (y₂ * b₀))) =
      (3 * B b₀ (x₂ * y₂)) • b₂ := by
    have hmul := congrArg (((4 : K) / 6) • ·) hl6
    simp only [smul_add, smul_smul, ← mul_assoc,
      show (4 : K) / 6 * 6 = 4 by field_simp,
      show (4 : K) / 6 * ((9 : K) / 2) = 3 by field_simp; ring] at hmul
    exact hmul
  have h3sub : (4 * B b₀ (x₂ * y₂)) • b₂ - B b₀ (x₂ * y₂) • b₂ =
      (3 * B b₀ (x₂ * y₂)) • b₂ := by module
  linear_combination (norm := abel) h17 - hl2 + h4sum - h3sub

/-- If $B(a, b) = 1$ and $\mathrm{char}\, K \ne 3$, then for all $x_{1/2} \in A_{1/2}(a)$ and
$y_0 \in A_0(a)$,
$$(b_{1/2}(x_{1/2} y_0))_0 + ((b_{1/2} y_0) x_{1/2})_0 - (b_{1/2} x_{1/2}) y_0 = 0.$$ -/
theorem thm_ab12_part2ii {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hchar3 : ringChar K ≠ 3)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₀)) +
        jordanZeroPart ha.isPrimitiveAxis ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) -
        (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀ = 0 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have hc7ii := claim1_part7ii hB ha hb hab hx₂ hy₀
  have hf5iii := congrArg ((2 : K) • ·) (fact7_part5iii hB ha hb hab hchar3 hx₂ hy₀)
  simp only [smul_sub, smul_add, smul_neg, smul_zero, smul_smul, ← mul_assoc,
    show (2 : K) * 4⁻¹ = 2⁻¹ by field_simp; ring] at hf5iii
  linear_combination (norm := abel) hc7ii + hf5iii

/-- If $B(a, b) = 1$ and $\mathrm{char}\, K \ne 3$, then the left-multiplication commutator
$[L_a, L_b]$ is a derivation of `A`. -/
theorem thm_ab12_part2_derivation [IsScalarTower K A A]
    {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b = 1) (hchar3 : ringChar K ≠ 3) :
    mulLeftCommutator K a b ∈ TauCeti.derivationLieAlgebra K A := by
  have hab4 : B a b ≠ (4⁻¹ : K) := hab ▸ one_ne_four_inv hchar3
  rw [thm_der hB ha b]
  refine ⟨?_, ?_, ?_⟩
  · intro x₀ hx₀ y₀ hy₀
    exact thm_0012_symm hB ha hb hab4 hx₀ hy₀
  · intro x₂ hx₂ y₀ hy₀
    linear_combination (norm := abel) thm_ab12_part2ii hB ha hb hab hchar3 hx₂ hy₀
  · intro x₂ hx₂ y₂ hy₂
    rw [mul_comm (jordanEtaPart ha.isPrimitiveAxis b) (x₂ * y₂)]
    exact thm_ab12_part2i hB ha hb hab hchar3 hx₂ hy₂

end TheoremAb12

end Papers.arxiv_2506_11303
