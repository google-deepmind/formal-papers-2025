module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoav Segev, "Two axes in non-associative
   algebras with a Frobenius form", arXiv:2506.11303v6, https://arxiv.org/abs/2506.11303v6.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11303.IdentityHalfHalf
public import Papers.arxiv_2506_11303.Derivations

import Mathlib.Tactic.LinearCombination

/-!
# Derivation Identity on $A_{1/2}(a) \times A_0(a)$ and Derivation Criterion

Proof that for two primitive axes `a` and `b` of Jordan type $1/2$ in a commutative nonassociative
algebra equipped with a Frobenius bilinear form over a field of characteristic $\ne 2$, the
Peirce $1/2$-component $b_{1/2}$ satisfies the $A_{1/2}(a) \times A_0(a)$ derivation identity
whenever $B(a, b) \notin \{1, 4^{-1}\}$, and hence the left-multiplication commutator $[L_a, L_b]$
is a derivation of the algebra, proved under standard Lean axioms. This module formalizes Section 7
and part (2) together with the derivation conclusion of Theorem 1.5 of Yoav Segev, *Two axes in
non-associative algebras with a Frobenius form* (`arXiv:2506.11303v6`, `Yoav261final.tex`,
https://arxiv.org/abs/2506.11303v6).

## Main declarations

- Proposition 7.2 / Equation (7.1): `importantprop1`
- Lemma 7.3 / Equation (7.4): `eq2x120b_120c`
- Proposition 7.4: `prop120a_part1`, `prop120a_part2`
- Lemma 7.5: `important_part1`, `important_part2a`, `important_part2b`,
  `important_part3a`, `important_part3b`
- Corollary 7.6: `cor120_part1`, `cor120_part2`
- Corollary 7.7: `cor120a`
- Proposition 7.8: `prop120b_part1`, `prop120b_part2`
- Theorem 7.1 / Theorem 1.5(2): `thm_120`
- Theorem 1.5 derivation conclusion: `thm_2thms_derivation`

## Source correspondence

- `Yoav261final.tex`:
  - Section 7, Proposition 7.2 (lines 5416–5461) — `importantprop1`
  - Section 7, Lemma 7.3 (lines 5494–5521) — `eq2x120b_120c`
  - Section 7, Proposition 7.4 (lines 5524–5558) — `prop120a_part1`,
    `prop120a_part2`
  - Section 7, Lemma 7.5 (lines 5561–5679) — `important_part1`,
    `important_part2a`, `important_part2b`, `important_part3a`, `important_part3b`
  - Section 7, Corollary 7.6 (lines 5682–5746) — `cor120_part1`, `cor120_part2`
  - Section 7, Corollary 7.7 (lines 5749–5760) — `cor120a`
  - Section 7, Proposition 7.8 (lines 5765–5798) — `prop120b_part1`,
    `prop120b_part2`
  - Section 7, Theorem 7.1 (lines 5409–5413, 5803–5814) and Section 1, Theorem 1.5(2)
    (lines 405–417) — `thm_120`, `thm_2thms_derivation`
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

section PrivateHelpers

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

private lemma jordanZeroPart_half_mul_half_mul_zero {B : LinearMap.BilinForm K A}
    {a u₂ v₂ w₀ : A} (ha : IsJordanHalfAxis B a)
    (hu₂ : u₂ ∈ eigenspace K a 2⁻¹) (hv₂ : v₂ ∈ eigenspace K a 2⁻¹)
    (hw₀ : w₀ ∈ eigenspace K a 0) :
    jordanZeroPart ha.isPrimitiveAxis ((u₂ * v₂) * w₀) = (u₂ * v₂) * w₀ := by
  rw [jordanZeroPart_mul_of_mem_zero ha _ hw₀, ← half_mul_half_mul_zero ha hu₂ hv₂ hw₀]

private lemma jordanZeroPart_bEta_mul_half_mul_bZero {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a b x₂ : A} (ha : IsJordanHalfAxis B a)
    (hb : IsJordanHalfAxis B b) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) =
      (4⁻¹ * B b x₂) • jordanZeroPart ha.isPrimitiveAxis b := by
  rw [mul_comm (jordanEtaPart ha.isPrimitiveAxis b), thmSI_part5 hB ha hb hx₂,
    jordanZeroPart_add, jordanZeroPart_smul, jordanZeroPart_smul, jordanZeroPart_self,
    jordanZeroPart_jordanZeroPart, smul_zero, zero_add]

private lemma bEta_mul_zero_mul_bZero {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanEtaPart ha.isPrimitiveAxis b * (y₀ * jordanZeroPart ha.isPrimitiveAxis b) =
      (2⁻¹ * (1 - B a b)) • (jordanEtaPart ha.isPrimitiveAxis b * y₀) +
      (4⁻¹ * B b y₀) • jordanEtaPart ha.isPrimitiveAxis b := by
  rw [mul_comm (jordanEtaPart ha.isPrimitiveAxis b)]
  exact thmSI_part7 hB ha hb hy₀

private lemma bEta_mul_half_mul_bZero {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    (jordanEtaPart ha.isPrimitiveAxis b * x₂) * jordanZeroPart ha.isPrimitiveAxis b =
      (2⁻¹ * (1 - B a b)) •
        jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * x₂) +
      (4⁻¹ * B b x₂) • jordanZeroPart ha.isPrimitiveAxis b := by
  nth_rw 1 [mul_comm (jordanEtaPart ha.isPrimitiveAxis b) x₂]
  exact thmSI_part6 hB ha hb hx₂

private lemma jordanZeroPart_bEta_mul_half_mul_bZero_eq {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a b x₂ : A} (ha : IsJordanHalfAxis B a)
    (hb : IsJordanHalfAxis B b) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * x₂) *
      jordanZeroPart ha.isPrimitiveAxis b =
      (2⁻¹ * (1 - B a b)) •
        jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * x₂) +
      (4⁻¹ * B b x₂) • jordanZeroPart ha.isPrimitiveAxis b := by
  rw [← half_mul_half_mul_zero ha (jordanEtaPart_mem ha.isPrimitiveAxis b) hx₂
    (jordanZeroPart_mem ha.isPrimitiveAxis b)]
  exact bEta_mul_half_mul_bZero hB ha hb hx₂

private lemma frobenius_b_half_mul_bZero {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) :
    B b (x₂ * jordanZeroPart ha.isPrimitiveAxis b) = 2⁻¹ * (1 - B a b) * B b x₂ := by
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  rw [frobenius_eq_etaPart_of_mem_half hB ha b (half_mul_zero_mem ha hx₂ hb₀),
    mul_comm x₂ (jordanZeroPart ha.isPrimitiveAxis b),
    frobenius_mul_right hB (jordanEtaPart ha.isPrimitiveAxis b)
      (jordanZeroPart ha.isPrimitiveAxis b) x₂,
    lemmaQ_part3e hB ha hb, LinearMap.map_smul₂, smul_eq_mul,
    ← frobenius_eq_etaPart_of_mem_half hB ha b hx₂]

private lemma frobenius_b_zero_mul_bZero {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hy₀ : y₀ ∈ eigenspace K a 0) :
    B b (y₀ * jordanZeroPart ha.isPrimitiveAxis b) = (1 - B a b) * B b y₀ := by
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  rw [frobenius_eq_zeroPart_of_mem_zero hB ha b (zero_mul_zero_mem ha hy₀ hb₀),
    mul_comm y₀ (jordanZeroPart ha.isPrimitiveAxis b),
    frobenius_mul_right hB (jordanZeroPart ha.isPrimitiveAxis b)
      (jordanZeroPart ha.isPrimitiveAxis b) y₀,
    (lemmaQ_part3c hB ha hb).1, LinearMap.map_smul₂, smul_eq_mul,
    ← frobenius_eq_zeroPart_of_mem_zero hB ha b hy₀]

private lemma frobenius_b_half_mul_zero_mul_bZero {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a)
    (hb : IsJordanHalfAxis B b) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    B b (x₂ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) =
      2⁻¹ * (1 - B a b) * B b (x₂ * y₀) + 4⁻¹ * B b y₀ * B b x₂ := by
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hy₀b₀ := zero_mul_zero_mem ha hy₀ hb₀
  rw [frobenius_eq_etaPart_of_mem_half hB ha b (half_mul_zero_mem ha hx₂ hy₀b₀),
    mul_comm x₂ (y₀ * jordanZeroPart ha.isPrimitiveAxis b),
    frobenius_mul_right hB (jordanEtaPart ha.isPrimitiveAxis b)
      (y₀ * jordanZeroPart ha.isPrimitiveAxis b) x₂,
    mul_comm (jordanEtaPart ha.isPrimitiveAxis b) (y₀ * jordanZeroPart ha.isPrimitiveAxis b),
    thmSI_part7 hB ha hb hy₀, LinearMap.map_add₂, LinearMap.map_smul₂, LinearMap.map_smul₂,
    smul_eq_mul, smul_eq_mul,
    ← frobenius_mul_right hB (jordanEtaPart ha.isPrimitiveAxis b) y₀ x₂,
    mul_comm y₀ x₂, ← frobenius_eq_etaPart_of_mem_half hB ha b (half_mul_zero_mem ha hx₂ hy₀),
    ← frobenius_eq_etaPart_of_mem_half hB ha b hx₂]

private lemma frobenius_b_half_mul_bZero_mul_zero {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a)
    (hb : IsJordanHalfAxis B b) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    B b ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) * y₀) = 4⁻¹ * B b x₂ * B b y₀ := by
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hx₂b₀ := half_mul_zero_mem ha hx₂ hb₀
  rw [frobenius_eq_etaPart_of_mem_half hB ha b (half_mul_zero_mem ha hx₂b₀ hy₀),
    mul_comm (x₂ * jordanZeroPart ha.isPrimitiveAxis b) y₀,
    frobenius_mul_right hB (jordanEtaPart ha.isPrimitiveAxis b) y₀
      (x₂ * jordanZeroPart ha.isPrimitiveAxis b),
    mul_comm x₂ (jordanZeroPart ha.isPrimitiveAxis b),
    frobenius_mul_right hB (jordanEtaPart ha.isPrimitiveAxis b * y₀)
      (jordanZeroPart ha.isPrimitiveAxis b) x₂,
    mul_comm (jordanEtaPart ha.isPrimitiveAxis b) y₀, thmSI_part8 hB ha hb hy₀,
    LinearMap.map_smul₂, smul_eq_mul, ← frobenius_eq_etaPart_of_mem_half hB ha b hx₂]
  ring

private lemma frobenius_bZero_bEta_mul_zero_mul_half {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a)
    (hb : IsJordanHalfAxis B b) (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    B (jordanZeroPart ha.isPrimitiveAxis b) ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) =
      4⁻¹ * B b x₂ * B b y₀ := by
  rw [frobenius_mul_right hB (jordanZeroPart ha.isPrimitiveAxis b)
      (jordanEtaPart ha.isPrimitiveAxis b * y₀) x₂,
    mul_comm (jordanZeroPart ha.isPrimitiveAxis b) (jordanEtaPart ha.isPrimitiveAxis b * y₀),
    mul_comm (jordanEtaPart ha.isPrimitiveAxis b) y₀, thmSI_part8 hB ha hb hy₀,
    LinearMap.map_smul₂, smul_eq_mul, ← frobenius_eq_etaPart_of_mem_half hB ha b hx₂]
  ring

private lemma lemma120_part3_zeroPart {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₀)) +
      B a b • jordanZeroPart ha.isPrimitiveAxis ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) -
      (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀ +
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) * (jordanEtaPart ha.isPrimitiveAxis b * y₀)) +
      (2 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) *
        (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) -
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          (x₂ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b))) -
      (2 : K) • (((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) *
        jordanZeroPart ha.isPrimitiveAxis b) = 0 := by
  have h := congrArg (jordanZeroPart ha.isPrimitiveAxis) (lemma120_part3 hB ha hb hx₂ hy₀)
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ := jordanEtaPart_mem ha.isPrimitiveAxis b
  simp only [jordanZeroPart_sub, jordanZeroPart_add, jordanZeroPart_smul, jordanZeroPart_zero,
    jordanZeroPart_axis_mul, smul_zero, sub_zero,
    jordanZeroPart_half_mul_half_mul_zero ha hb₂ hx₂ hy₀,
    jordanZeroPart_half_mul_half_mul_zero ha hb₂ hx₂ (zero_mul_zero_mem ha hy₀ hb₀),
    jordanZeroPart_half_mul_half_mul_zero ha (half_mul_zero_mem ha hb₂ hy₀) hx₂ hb₀] at h
  exact h

private lemma lemmaP120_part2_zeroPart {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    (0 : A) =
      jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₀)) +
      (2 * B a b - 1) •
        jordanZeroPart ha.isPrimitiveAxis ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) -
      (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀ +
      (4 : K) • jordanZeroPart ha.isPrimitiveAxis
        ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) * (jordanEtaPart ha.isPrimitiveAxis b * y₀)) +
      (4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₂) *
        (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) -
      B b y₀ • jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * x₂) -
      B b x₂ • (y₀ * jordanZeroPart ha.isPrimitiveAxis b) -
      B b (x₂ * y₀) • jordanZeroPart ha.isPrimitiveAxis b := by
  have h := congrArg (jordanZeroPart ha.isPrimitiveAxis) (lemmaP120_part2 hB ha hb hx₂ hy₀)
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ := jordanEtaPart_mem ha.isPrimitiveAxis b
  simp only [jordanZeroPart_sub, jordanZeroPart_add, jordanZeroPart_smul, jordanZeroPart_zero,
    jordanZeroPart_self, jordanZeroPart_jordanZeroPart, smul_zero, sub_zero,
    jordanZeroPart_half_mul_half_mul_zero ha hb₂ hx₂ hy₀,
    jordanZeroPart_half_mul_half_mul_zero ha hb₂ hx₂ (zero_mul_zero_mem ha hy₀ hb₀),
    jordanZeroPart_eq_self_of_mem_zero ha.isPrimitiveAxis (zero_mul_zero_mem ha hy₀ hb₀),
    mul_comm x₂ (jordanEtaPart ha.isPrimitiveAxis b)] at h
  exact h

end PrivateHelpers

section IdentityHalfZero

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

/-- Mixed $0$-component identity relating the $A_{1/2}(a) \times A_0(a)$ derivation defect of
$b_{1/2}$ to $b_0$-multiplications:
$$(b_{1/2}(x_{1/2} y_0))_0 - (b_{1/2} x_{1/2}) y_0 + ((b_{1/2} y_0) x_{1/2})_0
  = 2\bigl(b_{1/2}(x_{1/2} y_0) - (b_{1/2} x_{1/2}) y_0 + (b_{1/2} y_0) x_{1/2}\bigr) b_0
    + 2(b_{1/2}(x_{1/2}(y_0 b_0)))_0 - 2(b_{1/2}((x_{1/2} b_0) y_0))_0
    - 2^{-1} B(b, x_{1/2} y_0) b_0.$$ -/
theorem importantprop1 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₀)) -
        (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀ +
        jordanZeroPart ha.isPrimitiveAxis ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) =
      (2 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₀) -
          (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀ +
          (jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) *
        jordanZeroPart ha.isPrimitiveAxis b) +
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          (x₂ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b))) -
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) * y₀)) -
      (2⁻¹ * B b (x₂ * y₀)) • jordanZeroPart ha.isPrimitiveAxis b := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have h012 := congrArg (jordanZeroPart ha.isPrimitiveAxis) (lemma012_part3 hB ha hb hy₀ hx₂)
  have h120 := lemma120_part3_zeroPart hB ha hb hx₂ hy₀
  have hsi := congrArg ((2 : K) • ·) (thmSI_part6 hB ha hb (half_mul_zero_mem ha hx₂ hy₀))
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  have hb₂x₂y₀_mem : (b₂ * x₂) * y₀ ∈ eigenspace K a 0 := by
    rw [half_mul_half_mul_zero ha hb₂ hx₂ hy₀]
    exact zero_mul_zero_mem ha (jordanZeroPart_mem ha.isPrimitiveAxis (b₂ * x₂)) hy₀
  simp only [jordanZeroPart_sub, jordanZeroPart_add, jordanZeroPart_smul, jordanZeroPart_zero,
    jordanZeroPart_half_mul_half_mul_zero ha hb₂ hx₂ (zero_mul_zero_mem ha hy₀ hb₀),
    jordanZeroPart_eq_self_of_mem_zero ha.isPrimitiveAxis (zero_mul_zero_mem ha hb₂x₂y₀_mem hb₀),
    mul_comm (b₂ * y₀) (x₂ * b₀)] at h012
  rw [mul_comm (x₂ * y₀) b₂] at hsi
  simp only [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ h2, one_mul,
    show (2 : K) * 4⁻¹ = 2⁻¹ by field_simp; ring] at hsi
  simp only [sub_smul, one_smul] at h012 hsi
  simp only [add_mul, sub_mul, smul_add, smul_sub]
  linear_combination (norm := abel) h120 - h012 - hsi

/-- Linear combination of mixed $1 + 0$-component identities expressing the
$A_{1/2}(a) \times A_0(a)$ derivation defect of $b_{1/2}$:
$$(b_{1/2}(x_{1/2} y_0))_0 + ((b_{1/2} y_0) x_{1/2})_0 - (b_{1/2} x_{1/2}) y_0
  = 4(b_{1/2}(x_{1/2}(y_0 b_0)))_0 + 4((b_{1/2} y_0) x_{1/2}) b_0
    - B(b, y_0)(b_{1/2} x_{1/2})_0 - B(b, x_{1/2})(y_0 b_0) - B(b, x_{1/2} y_0) b_0.$$ -/
theorem eq2x120b_120c {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₀)) +
        jordanZeroPart ha.isPrimitiveAxis ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) -
        (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀ =
      (4 : K) • jordanZeroPart ha.isPrimitiveAxis
          (jordanEtaPart ha.isPrimitiveAxis b *
            (x₂ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b))) +
        (4 : K) • (((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) *
          jordanZeroPart ha.isPrimitiveAxis b) -
        B b y₀ • jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * x₂) -
        B b x₂ • (y₀ * jordanZeroPart ha.isPrimitiveAxis b) -
        B b (x₂ * y₀) • jordanZeroPart ha.isPrimitiveAxis b := by
  have h120 := congrArg ((2 : K) • ·) (lemma120_part3_zeroPart hB ha hb hx₂ hy₀)
  have hp120 := lemmaP120_part2_zeroPart hB ha hb hx₂ hy₀
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  simp only [smul_zero, smul_add, smul_sub, smul_smul, show (2 : K) * 2 = 4 by ring] at h120
  simp only [sub_smul, one_smul] at hp120
  have h2z : (2 : K) • jordanZeroPart ha.isPrimitiveAxis (b₂ * (x₂ * y₀)) =
      jordanZeroPart ha.isPrimitiveAxis (b₂ * (x₂ * y₀)) +
      jordanZeroPart ha.isPrimitiveAxis (b₂ * (x₂ * y₀)) := by module
  have h2y : (2 : K) • ((b₂ * x₂) * y₀) = (b₂ * x₂) * y₀ + (b₂ * x₂) * y₀ := by module
  rw [h2z, h2y] at h120
  linear_combination (norm := abel) h120 + hp120

/-- Scaling law under substituting $y_0 \mapsto y_0 b_0$ into the $A_{1/2}(a) \times A_0(a)$
derivation defect of $b_{1/2}$:
$$2^{-1}(1 - B(a, b))\bigl((b_{1/2}(x_{1/2} y_0))_0 + ((b_{1/2} y_0) x_{1/2})_0
    - (b_{1/2} x_{1/2}) y_0\bigr)
  = (b_{1/2}(x_{1/2}(y_0 b_0)))_0 + ((b_{1/2}(y_0 b_0)) x_{1/2})_0
    - (b_{1/2} x_{1/2})(y_0 b_0).$$ -/
theorem prop120a_part1 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    (2⁻¹ * (1 - B a b)) •
        (jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₀)) +
          jordanZeroPart ha.isPrimitiveAxis ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) -
          (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀) =
      jordanZeroPart ha.isPrimitiveAxis
          (jordanEtaPart ha.isPrimitiveAxis b *
            (x₂ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b))) +
        jordanZeroPart ha.isPrimitiveAxis
          ((jordanEtaPart ha.isPrimitiveAxis b *
            (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) * x₂) -
        (jordanEtaPart ha.isPrimitiveAxis b * x₂) *
          (y₀ * jordanZeroPart ha.isPrimitiveAxis b) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hy₀b₀ := zero_mul_zero_mem ha hy₀ hb₀
  have hbase := congrArg ((2⁻¹ * (1 - B a b)) • ·) (eq2x120b_120c hB ha hb hx₂ hy₀)
  have hsub := eq2x120b_120c hB ha hb hx₂ hy₀b₀
  have hsi2 := thmSI_part2 hB ha hb hy₀
  have hsi7 := bEta_mul_zero_mul_bZero hB ha hb hy₀
  have hsi6 := bEta_mul_half_mul_bZero hB ha hb hx₂
  have hzb := jordanZeroPart_bEta_mul_half_mul_bZero hB ha hb hx₂
  have hBy₀b₀ := frobenius_b_zero_mul_bZero hB ha hb hy₀
  have hBx₂y₀b₀ := frobenius_b_half_mul_zero_mul_bZero hB ha hb hx₂ hy₀
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  rw [hsi2, hBy₀b₀, hBx₂y₀b₀] at hsub
  nth_rw 2 [hsi7] at hsub
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, jordanZeroPart_add,
    jordanZeroPart_smul, hzb, hsi6, smul_add, smul_sub, smul_smul] at hsub hbase
  have hc1 : (4 : K) * (2⁻¹ * (1 - B a b)) = 2⁻¹ * (1 - B a b) * 4 := by ring
  have hc2 : (4 : K) * (2⁻¹ * B b y₀ * (4⁻¹ * B b x₂)) = 2⁻¹ * B b y₀ * B b x₂ := by
    field_simp
  have hc3 : (4 : K) * (4⁻¹ * B b y₀ * (2⁻¹ * (1 - B a b))) =
      2⁻¹ * (1 - B a b) * B b y₀ := by field_simp
  have hc4 : (4 : K) * (4⁻¹ * B b y₀ * (4⁻¹ * B b x₂)) = 4⁻¹ * B b y₀ * B b x₂ := by
    field_simp
  have hc5 : ((1 - B a b) * B b y₀) • jordanZeroPart ha.isPrimitiveAxis (b₂ * x₂) =
      (2⁻¹ * (1 - B a b) * B b y₀) • jordanZeroPart ha.isPrimitiveAxis (b₂ * x₂) +
      (2⁻¹ * (1 - B a b) * B b y₀) • jordanZeroPart ha.isPrimitiveAxis (b₂ * x₂) := by
    rw [← add_smul]; congr 1; field_simp; ring
  have hc6 : (B b x₂ * (2⁻¹ * (1 - B a b))) = 2⁻¹ * (1 - B a b) * B b x₂ := by ring
  have hc7 : (B b x₂ * (2⁻¹ * B b y₀)) = 2⁻¹ * B b y₀ * B b x₂ := by ring
  have hc8 : (2⁻¹ * (1 - B a b) * B b (x₂ * y₀) + 4⁻¹ * B b y₀ * B b x₂) • b₀ =
      (2⁻¹ * (1 - B a b) * B b (x₂ * y₀)) • b₀ + (4⁻¹ * B b y₀ * B b x₂) • b₀ := add_smul _ _ _
  rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8] at hsub
  simp only [smul_add, smul_sub]
  linear_combination (norm := abel) hbase - hsub

/-- Refined $y_0 \mapsto y_0 b_0$ scaling identity isolating
$(b_{1/2}(x_{1/2}(y_0 b_0)))_0 - (b_{1/2} x_{1/2})(y_0 b_0)$:
$$(b_{1/2}(x_{1/2}(y_0 b_0)))_0 - (b_{1/2} x_{1/2})(y_0 b_0)
  = 2^{-1}(1 - B(a, b))\bigl((b_{1/2}(x_{1/2} y_0))_0 - (b_{1/2} x_{1/2}) y_0\bigr)
    - 4^{-1} B(b, y_0)(b_{1/2} x_{1/2})_0.$$ -/
theorem prop120a_part2 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          (x₂ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b))) -
      (jordanEtaPart ha.isPrimitiveAxis b * x₂) * (y₀ * jordanZeroPart ha.isPrimitiveAxis b) =
    (2⁻¹ * (1 - B a b)) •
        (jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₀)) -
          (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀) -
      (4⁻¹ * B b y₀) •
        jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * x₂) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h1 := prop120a_part1 hB ha hb hx₂ hy₀
  have hsi7 := bEta_mul_zero_mul_bZero hB ha hb hy₀
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  rw [hsi7] at h1
  simp only [add_mul, smul_mul_assoc, jordanZeroPart_add, jordanZeroPart_smul,
    smul_add, smul_sub] at h1 ⊢
  linear_combination (norm := abel) -h1

/-- Cancellation identity for $x_{1/2} b_0$ and $y_0$:
$$(b_{1/2}((x_{1/2} b_0) y_0))_0 + ((b_{1/2} y_0)(x_{1/2} b_0))_0
  - 4^{-1} B(b, x_{1/2})(y_0 b_0) = 0.$$ -/
theorem important_part1 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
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
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hx₂b₀ := half_mul_zero_mem ha hx₂ hb₀
  have hp := lemmaP120_part2_zeroPart hB ha hb hx₂b₀ hy₀
  have hsi1 := thmSI_part1 hB ha hb hx₂
  have hsi2 := thmSI_part2 hB ha hb hy₀
  have hsi5 : jordanEtaPart ha.isPrimitiveAxis b * (x₂ * jordanZeroPart ha.isPrimitiveAxis b) =
      (4⁻¹ * (1 - B a b) * B b x₂) • a + (4⁻¹ * B b x₂) • jordanZeroPart ha.isPrimitiveAxis b := by
    rw [mul_comm (jordanEtaPart ha.isPrimitiveAxis b)]
    exact thmSI_part5 hB ha hb hx₂
  have hzb := jordanZeroPart_bEta_mul_half_mul_bZero hB ha hb hx₂
  have hBx₂b₀ := frobenius_b_half_mul_bZero hB ha hb hx₂
  have hBx₂b₀y₀ := frobenius_b_half_mul_bZero_mul_zero hB ha hb hx₂ hy₀
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  rw [hsi1, hzb, hBx₂b₀, hBx₂b₀y₀] at hp
  rw [hsi5] at hp
  simp only [add_mul, smul_mul_assoc, axis_mul_of_mem_zero hy₀,
    axis_mul_of_mem_zero (zero_mul_zero_mem ha hy₀ hb₀), smul_zero, zero_add,
    mul_comm b₀ y₀, mul_comm b₀ (y₀ * b₀), hsi2, jordanZeroPart_smul,
    mul_comm (x₂ * b₀) (b₂ * y₀), smul_add, smul_smul] at hp
  have hc1 : (2 * B a b - 1) • jordanZeroPart ha.isPrimitiveAxis ((b₂ * y₀) * (x₂ * b₀)) +
      (4 * (2⁻¹ * (1 - B a b))) • jordanZeroPart ha.isPrimitiveAxis ((b₂ * y₀) * (x₂ * b₀)) =
      jordanZeroPart ha.isPrimitiveAxis ((b₂ * y₀) * (x₂ * b₀)) := by
    rw [← add_smul, show (2 * B a b - 1 + 4 * (2⁻¹ * (1 - B a b)) : K) = 1 by field_simp; ring,
      one_smul]
  have hc2 : (4 * (4⁻¹ * B b x₂ * (2⁻¹ * (1 - B a b)))) = 2⁻¹ * (1 - B a b) * B b x₂ := by
    field_simp
  have hc3 : (4 * (4⁻¹ * B b x₂ * (2⁻¹ * B b y₀))) • b₀ -
      (B b y₀ * (4⁻¹ * B b x₂)) • b₀ - (4⁻¹ * B b x₂ * B b y₀) • b₀ = 0 := by
    rw [← sub_smul, ← sub_smul,
      show (4 * (4⁻¹ * B b x₂ * (2⁻¹ * B b y₀)) - B b y₀ * (4⁻¹ * B b x₂) -
        4⁻¹ * B b x₂ * B b y₀ : K) = 0 by field_simp; ring, zero_smul]
  rw [hc2] at hp
  linear_combination (norm := abel) -hp - hc1 - hc3

/-- Expansion of $(b_{1/2}((x_{1/2} b_0)(y_0 b_0)))_0$ in terms of $((b_{1/2} y_0)(x_{1/2} b_0))_0$:
$$(b_{1/2}((x_{1/2} b_0)(y_0 b_0)))_0
  = -2^{-1}(1 - B(a, b))((b_{1/2} y_0)(x_{1/2} b_0))_0
    + 8^{-1}(1 - B(a, b)) B(b, x_{1/2})(y_0 b_0)
    + 16^{-1} B(b, y_0) B(b, x_{1/2}) b_0.$$ -/
theorem important_part2a {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) *
            (y₀ * jordanZeroPart ha.isPrimitiveAxis b))) =
      -(2⁻¹ * (1 - B a b)) •
          jordanZeroPart ha.isPrimitiveAxis
            ((jordanEtaPart ha.isPrimitiveAxis b * y₀) *
              (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
        (8⁻¹ * (1 - B a b) * B b x₂) • (y₀ * jordanZeroPart ha.isPrimitiveAxis b) +
        ((16⁻¹ : K) * B b y₀ * B b x₂) • jordanZeroPart ha.isPrimitiveAxis b := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h8 : (8 : K) ≠ 0 := eight_ne_zero
  have h16 : (16 : K) ≠ 0 := sixteen_ne_zero
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  have h1 := important_part1 hB ha hb hx₂ (zero_mul_zero_mem ha hy₀ hb₀)
  have hsi2 := thmSI_part2 hB ha hb hy₀
  have hsi7 := bEta_mul_zero_mul_bZero hB ha hb hy₀
  have hzb := jordanZeroPart_bEta_mul_half_mul_bZero hB ha hb hx₂
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  rw [hsi7, hsi2] at h1
  simp only [add_mul, smul_mul_assoc, jordanZeroPart_add, jordanZeroPart_smul, hzb,
    smul_add, smul_smul] at h1
  have hc1 : (4⁻¹ * B b x₂ * (2⁻¹ * (1 - B a b))) = 8⁻¹ * (1 - B a b) * B b x₂ := by
    field_simp; ring
  have hc2 : -((4⁻¹ * B b y₀ * (4⁻¹ * B b x₂)) • b₀) +
      (4⁻¹ * B b x₂ * (2⁻¹ * B b y₀)) • b₀ = ((16⁻¹ : K) * B b y₀ * B b x₂) • b₀ := by
    rw [← neg_smul, ← add_smul]; congr 1; field_simp; ring
  rw [hc1] at h1
  rw [neg_smul]
  linear_combination (norm := abel) h1 + hc2

/-- Equivalent form of $(b_{1/2}((x_{1/2} b_0)(y_0 b_0)))_0$ in terms of
$(b_{1/2}((x_{1/2} b_0) y_0))_0$:
$$(b_{1/2}((x_{1/2} b_0)(y_0 b_0)))_0
  = 2^{-1}(1 - B(a, b))(b_{1/2}((x_{1/2} b_0) y_0))_0
    + 16^{-1} B(b, y_0) B(b, x_{1/2}) b_0.$$ -/
theorem important_part2b {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) *
            (y₀ * jordanZeroPart ha.isPrimitiveAxis b))) =
      (2⁻¹ * (1 - B a b)) •
          jordanZeroPart ha.isPrimitiveAxis
            (jordanEtaPart ha.isPrimitiveAxis b *
              ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) * y₀)) +
        ((16⁻¹ : K) * B b y₀ * B b x₂) • jordanZeroPart ha.isPrimitiveAxis b := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h8 : (8 : K) ≠ 0 := eight_ne_zero
  have h1 := congrArg ((2⁻¹ * (1 - B a b)) • ·) (important_part1 hB ha hb hx₂ hy₀)
  have h2a := important_part2a hB ha hb hx₂ hy₀
  simp only [smul_zero, smul_add, smul_sub, smul_smul,
    show 2⁻¹ * (1 - B a b) * (4⁻¹ * B b x₂) = 8⁻¹ * (1 - B a b) * B b x₂ by field_simp; ring]
    at h1
  rw [neg_smul] at h2a
  linear_combination (norm := abel) h2a - h1

/-- Reduction of $(b_{1/2}(x_{1/2}(y_0 b_0)))_0$ when $B(a, b) \notin \{1, 4^{-1}\}$:
$$(b_{1/2}(x_{1/2}(y_0 b_0)))_0
  = -((b_{1/2} y_0)(x_{1/2} b_0))_0 + 4^{-1} B(b, x_{1/2})(y_0 b_0)
    + 4^{-1} B(b, x_{1/2} y_0) b_0.$$ -/
theorem important_part3a {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab1 : B a b ≠ 1) (hab4 : B a b ≠ (4⁻¹ : K))
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          (x₂ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b))) =
      -jordanZeroPart ha.isPrimitiveAxis
          ((jordanEtaPart ha.isPrimitiveAxis b * y₀) *
            (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
        (4⁻¹ * B b x₂) • (y₀ * jordanZeroPart ha.isPrimitiveAxis b) +
        (4⁻¹ * B b (x₂ * y₀)) • jordanZeroPart ha.isPrimitiveAxis b := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h8 : (8 : K) ≠ 0 := eight_ne_zero
  have h16 : (16 : K) ≠ 0 := sixteen_ne_zero
  have h1ab : (1 - B a b : K) ≠ 0 := sub_ne_zero.mpr hab1.symm
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hx₂y₀ := half_mul_zero_mem ha hx₂ hy₀
  have hx₂b₀y₀ := half_mul_zero_mem ha (half_mul_zero_mem ha hx₂ hb₀) hy₀
  have hlem := congrArg (fun u ↦ jordanZeroPart ha.isPrimitiveAxis
    (jordanEtaPart ha.isPrimitiveAxis b * u)) (lem121212_part1 hB ha hb hab4 hy₀ hx₂)
  have hzb1 := jordanZeroPart_bEta_mul_half_mul_bZero hB ha hb hx₂y₀
  have hzb2 := jordanZeroPart_bEta_mul_half_mul_bZero hB ha hb hx₂b₀y₀
  have hBx₂b₀y₀ := frobenius_b_half_mul_bZero_mul_zero hB ha hb hx₂ hy₀
  have h2a := important_part2a hB ha hb hx₂ hy₀
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  simp only [mul_sub, mul_smul_comm, jordanZeroPart_sub, jordanZeroPart_smul,
    hzb1, hzb2, hBx₂b₀y₀, mul_comm b₀ y₀] at hlem
  rw [h2a] at hlem
  simp only [neg_smul, smul_add, smul_neg, smul_smul] at hlem
  have hc1 : (2 : K) * (4⁻¹ * (4⁻¹ * B b x₂ * B b y₀)) = 8⁻¹ * B b x₂ * B b y₀ := by
    field_simp; ring
  have hc2 : (2 : K) * (2⁻¹ * (1 - B a b)) = 1 - B a b := by field_simp
  have hc3 : (2 : K) * (8⁻¹ * (1 - B a b) * B b x₂) = (1 - B a b) * (4⁻¹ * B b x₂) := by
    field_simp; ring
  have hc4 : (2 : K) * ((16⁻¹ : K) * B b y₀ * B b x₂) = 8⁻¹ * B b x₂ * B b y₀ := by
    field_simp; ring
  rw [hc1, hc2, hc3, hc4] at hlem
  have hscaled : (1 - B a b) • jordanZeroPart ha.isPrimitiveAxis (b₂ * (x₂ * (y₀ * b₀))) =
      (1 - B a b) • (-jordanZeroPart ha.isPrimitiveAxis ((b₂ * y₀) * (x₂ * b₀)) +
        (4⁻¹ * B b x₂) • (y₀ * b₀) + (4⁻¹ * B b (x₂ * y₀)) • b₀) := by
    simp only [smul_add, smul_neg, smul_smul]
    linear_combination (norm := abel) -hlem
  simpa only [smul_smul, inv_mul_cancel₀ h1ab, one_smul] using
    congrArg ((1 - B a b)⁻¹ • ·) hscaled

/-- Equivalent form of $(b_{1/2}(x_{1/2}(y_0 b_0)))_0$ when $B(a, b) \notin \{1, 4^{-1}\}$:
$$(b_{1/2}(x_{1/2}(y_0 b_0)))_0
  = (b_{1/2}((x_{1/2} b_0) y_0))_0 + 4^{-1} B(b, x_{1/2} y_0) b_0.$$ -/
theorem important_part3b {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab1 : B a b ≠ 1) (hab4 : B a b ≠ (4⁻¹ : K))
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          (x₂ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b))) =
      jordanZeroPart ha.isPrimitiveAxis
          (jordanEtaPart ha.isPrimitiveAxis b *
            ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) * y₀)) +
        (4⁻¹ * B b (x₂ * y₀)) • jordanZeroPart ha.isPrimitiveAxis b := by
  have h1 := important_part1 hB ha hb hx₂ hy₀
  have h3a := important_part3a hB ha hb hab1 hab4 hx₂ hy₀
  linear_combination (norm := abel) h3a - h1

/-- Unconditional identity linking $(2 B(a, b) - 1)$ times the $A_{1/2}(a) \times A_0(a)$
derivation defect of $b_{1/2}$ to the associator difference in $b_0$:
$$(2 B(a, b) - 1)\bigl((b_{1/2}(x_{1/2} y_0))_0 - (b_{1/2} x_{1/2}) y_0
    + ((b_{1/2} y_0) x_{1/2})_0\bigr)
  - 4(b_{1/2}((x_{1/2} b_0) y_0))_0 + 4(b_{1/2}(x_{1/2}(y_0 b_0)))_0
  - B(b, x_{1/2} y_0) b_0 = 0.$$ -/
theorem cor120_part1 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    (2 * B a b - 1) •
        (jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₀)) -
          (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀ +
          jordanZeroPart ha.isPrimitiveAxis ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂)) -
      (4 : K) • jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) * y₀)) +
      (4 : K) • jordanZeroPart ha.isPrimitiveAxis
        (jordanEtaPart ha.isPrimitiveAxis b *
          (x₂ * (y₀ * jordanZeroPart ha.isPrimitiveAxis b))) -
      B b (x₂ * y₀) • jordanZeroPart ha.isPrimitiveAxis b = 0 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have hp2 := congrArg ((4 : K) • ·) (prop120a_part2 hB ha hb hx₂ hy₀)
  have hp120 := lemmaP120_part2_zeroPart hB ha hb hx₂ hy₀
  have himp := congrArg ((4 : K) • ·) (important_part1 hB ha hb hx₂ hy₀)
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  simp only [smul_zero, smul_add, smul_sub, smul_smul, ← mul_assoc, mul_inv_cancel₀ h4, one_mul,
    show (4 : K) * 2⁻¹ * (1 - B a b) = 2 - 2 * B a b by field_simp; ring] at hp2 himp
  rw [mul_comm (x₂ * b₀) (b₂ * y₀)] at hp120
  have hcoeff : ∀ u : A, (2 * B a b - 1) • u = u - (2 - 2 * B a b) • u := fun u ↦ by
    rw [sub_smul, sub_smul]; module
  simp only [smul_add, smul_sub, hcoeff (jordanZeroPart ha.isPrimitiveAxis (b₂ * (x₂ * y₀))),
    hcoeff ((b₂ * x₂) * y₀)]
  linear_combination (norm := abel) -hp120 + hp2 - himp

/-- Scaled vanishing of the $A_{1/2}(a) \times A_0(a)$ derivation defect of $b_{1/2}$ whenever
$B(a, b) \notin \{1, 4^{-1}\}$:
$$(2 B(a, b) - 1)\bigl((b_{1/2}(x_{1/2} y_0))_0 - (b_{1/2} x_{1/2}) y_0
    + ((b_{1/2} y_0) x_{1/2})_0\bigr) = 0.$$ -/
theorem cor120_part2 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab1 : B a b ≠ 1) (hab4 : B a b ≠ (4⁻¹ : K))
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    (2 * B a b - 1) •
      (jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₀)) -
        (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀ +
        jordanZeroPart ha.isPrimitiveAxis
          ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂)) = 0 := by
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have hc1 := cor120_part1 hB ha hb hx₂ hy₀
  have h3b := congrArg ((4 : K) • ·) (important_part3b hB ha hb hab1 hab4 hx₂ hy₀)
  simp only [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ h4, one_mul] at h3b
  linear_combination (norm := abel) hc1 - h3b

/-- Action of $b_0$ on $((b_{1/2} y_0)(x_{1/2} b_0))_0$:
$$((b_{1/2} y_0)(x_{1/2} b_0))_0 b_0
  = 2^{-1}(1 - B(a, b))((b_{1/2} y_0)(x_{1/2} b_0))_0
    + 16^{-1} B(b, x_{1/2}) B(b, y_0) b_0.$$ -/
theorem cor120a {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanZeroPart ha.isPrimitiveAxis
        ((jordanEtaPart ha.isPrimitiveAxis b * y₀) *
          (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) *
        jordanZeroPart ha.isPrimitiveAxis b =
      (2⁻¹ * (1 - B a b)) •
        jordanZeroPart ha.isPrimitiveAxis
          ((jordanEtaPart ha.isPrimitiveAxis b * y₀) *
            (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) +
      ((16⁻¹ : K) * B b x₂ * B b y₀) • jordanZeroPart ha.isPrimitiveAxis b := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h16 : (16 : K) ≠ 0 := sixteen_ne_zero
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hx₂b₀y₀ := half_mul_zero_mem ha (half_mul_zero_mem ha hx₂ hb₀) hy₀
  have h1 := important_part1 hB ha hb hx₂ hy₀
  have hz : jordanZeroPart ha.isPrimitiveAxis
      ((jordanEtaPart ha.isPrimitiveAxis b * y₀) *
        (x₂ * jordanZeroPart ha.isPrimitiveAxis b)) =
      -jordanZeroPart ha.isPrimitiveAxis
          (jordanEtaPart ha.isPrimitiveAxis b *
            ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) * y₀)) +
        (4⁻¹ * B b x₂) • (y₀ * jordanZeroPart ha.isPrimitiveAxis b) := by
    linear_combination (norm := abel) h1
  have hsi6 := jordanZeroPart_bEta_mul_half_mul_bZero_eq hB ha hb hx₂b₀y₀
  have hsi2 := thmSI_part2 hB ha hb hy₀
  have hBval := frobenius_b_half_mul_bZero_mul_zero hB ha hb hx₂ hy₀
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  rw [hBval] at hsi6
  rw [hz, add_mul, neg_mul, smul_mul_assoc, hsi6, hsi2]
  simp only [smul_add, smul_neg, smul_smul]
  have hc1 : (4⁻¹ * B b x₂ * (2⁻¹ * (1 - B a b))) = 2⁻¹ * (1 - B a b) * (4⁻¹ * B b x₂) := by
    ring
  have hc2 : -((4⁻¹ * (4⁻¹ * B b x₂ * B b y₀)) • b₀) +
      (4⁻¹ * B b x₂ * (2⁻¹ * B b y₀)) • b₀ = ((16⁻¹ : K) * B b x₂ * B b y₀) • b₀ := by
    rw [← neg_smul, ← add_smul]; congr 1; field_simp; ring
  rw [hc1]
  linear_combination (norm := abel) hc2

/-- Linear relation expressing $B(a, b)$ times the $A_{1/2}(a) \times A_0(a)$ derivation defect of
$b_{1/2}$:
$$B(a, b)\bigl((b_{1/2}(x_{1/2} y_0))_0 - (b_{1/2} x_{1/2}) y_0
    + ((b_{1/2} y_0) x_{1/2})_0\bigr)
  + 2((x_{1/2} b_0)(b_{1/2} y_0))_0 - 2((b_{1/2} y_0) x_{1/2}) b_0
  + 2^{-1} B(b, y_0)(b_{1/2} x_{1/2})_0 = 0.$$ -/
theorem prop120b_part1 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    B a b • (jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₀)) -
        (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀ +
        jordanZeroPart ha.isPrimitiveAxis ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂)) +
      (2 : K) • jordanZeroPart ha.isPrimitiveAxis
        ((x₂ * jordanZeroPart ha.isPrimitiveAxis b) * (jordanEtaPart ha.isPrimitiveAxis b * y₀)) -
      (2 : K) • (((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) *
        jordanZeroPart ha.isPrimitiveAxis b) +
      (2⁻¹ * B b y₀) •
        jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * x₂) = 0 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h120 := lemma120_part3_zeroPart hB ha hb hx₂ hy₀
  have hp2 := congrArg ((2 : K) • ·) (prop120a_part2 hB ha hb hx₂ hy₀)
  simp only [smul_sub, smul_smul, ← mul_assoc, mul_inv_cancel₀ h2, one_mul,
    show (2 : K) * 4⁻¹ = 2⁻¹ by field_simp; ring] at hp2
  simp only [sub_smul, one_smul] at hp2
  simp only [smul_add, smul_sub]
  linear_combination (norm := abel) h120 + hp2

/-- Eigenvalue equation under multiplication by $b_0$ for the $A_{1/2}(a) \times A_0(a)$
derivation defect of $b_{1/2}$ whenever $B(a, b) \ne 0$: for
$z := (b_{1/2}(x_{1/2} y_0))_0 - (b_{1/2} x_{1/2}) y_0 + ((b_{1/2} y_0) x_{1/2})_0$,
$$z b_0 = 2^{-1}(1 - B(a, b)) z.$$ -/
theorem prop120b_part2 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab0 : B a b ≠ 0)
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    (jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₀)) -
        (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀ +
        jordanZeroPart ha.isPrimitiveAxis ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂)) *
      jordanZeroPart ha.isPrimitiveAxis b =
    (2⁻¹ * (1 - B a b)) •
      (jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₀)) -
        (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀ +
        jordanZeroPart ha.isPrimitiveAxis ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂)) := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have h8 : (8 : K) ≠ 0 := eight_ne_zero
  have h16 : (16 : K) ≠ 0 := sixteen_ne_zero
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ := jordanEtaPart_mem ha.isPrimitiveAxis b
  have hb₂y₀ := half_mul_zero_mem ha hb₂ hy₀
  have hp1 := prop120b_part1 hB ha hb hx₂ hy₀
  have hc120a := cor120a hB ha hb hx₂ hy₀
  have hsi2 := thmSI_part2 hB ha hb
    (jordanZeroPart_mem ha.isPrimitiveAxis ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂))
  have hsi6 := jordanZeroPart_bEta_mul_half_mul_bZero_eq hB ha hb hx₂
  have hBmid : B b (jordanZeroPart ha.isPrimitiveAxis
      ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂)) = 4⁻¹ * B b x₂ * B b y₀ := by
    rw [frobenius_eq_zeroPart_of_mem_zero hB ha b (jordanZeroPart_mem ha.isPrimitiveAxis _),
      ← frobenius_eq_zeroPart_left_of_mem_zero hB ha hb₀,
      frobenius_bZero_bEta_mul_zero_mul_half hB ha hb hx₂ hy₀]
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  set z := jordanZeroPart ha.isPrimitiveAxis (b₂ * (x₂ * y₀)) - (b₂ * x₂) * y₀ +
    jordanZeroPart ha.isPrimitiveAxis ((b₂ * y₀) * x₂)
  set w := (2 : K) • jordanZeroPart ha.isPrimitiveAxis ((x₂ * b₀) * (b₂ * y₀)) -
    (2 : K) • (((b₂ * y₀) * x₂) * b₀) +
    (2⁻¹ * B b y₀) • jordanZeroPart ha.isPrimitiveAxis (b₂ * x₂)
  have hzw : B a b • z = -w := by
    dsimp only [w]
    linear_combination (norm := abel) hp1
  have hmid : (((b₂ * y₀) * x₂) * b₀) * b₀ =
      (2⁻¹ * (1 - B a b)) • (((b₂ * y₀) * x₂) * b₀) +
      (2⁻¹ * (4⁻¹ * B b x₂ * B b y₀)) • b₀ := by
    rw [half_mul_half_mul_zero ha hb₂y₀ hx₂ hb₀, hsi2, hBmid]
  have hwb₀ : w * b₀ = (2⁻¹ * (1 - B a b)) • w := by
    dsimp only [w]
    rw [add_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      mul_comm (x₂ * b₀) (b₂ * y₀), hc120a, hmid, hsi6]
    simp only [smul_add, smul_sub, smul_smul]
    have hcb : (2 * ((16⁻¹ : K) * B b x₂ * B b y₀)) • b₀ -
        (2 * (2⁻¹ * (4⁻¹ * B b x₂ * B b y₀))) • b₀ +
        (2⁻¹ * B b y₀ * (4⁻¹ * B b x₂)) • b₀ = 0 := by
      rw [← sub_smul, ← add_smul,
        show (2 * ((16⁻¹ : K) * B b x₂ * B b y₀) - 2 * (2⁻¹ * (4⁻¹ * B b x₂ * B b y₀)) +
          2⁻¹ * B b y₀ * (4⁻¹ * B b x₂) : K) = 0 by field_simp; ring, zero_smul]
    have hc1 : (2 : K) * (2⁻¹ * (1 - B a b)) = 2⁻¹ * (1 - B a b) * 2 := by ring
    have hc2 : 2⁻¹ * B b y₀ * (2⁻¹ * (1 - B a b)) = 2⁻¹ * (1 - B a b) * (2⁻¹ * B b y₀) := by ring
    rw [hc1, hc2]
    linear_combination (norm := abel) hcb
  have hscaled : B a b • (z * b₀) = B a b • ((2⁻¹ * (1 - B a b)) • z) := by
    calc B a b • (z * b₀) = (B a b • z) * b₀ := (smul_mul_assoc _ _ _).symm
      _ = (-w) * b₀ := by rw [hzw]
      _ = -(w * b₀) := neg_mul _ _
      _ = -((2⁻¹ * (1 - B a b)) • w) := by rw [hwb₀]
      _ = (2⁻¹ * (1 - B a b)) • (-w) := (smul_neg _ _).symm
      _ = (2⁻¹ * (1 - B a b)) • (B a b • z) := by rw [← hzw]
      _ = B a b • ((2⁻¹ * (1 - B a b)) • z) := smul_comm _ _ _
  simpa only [smul_smul, ← mul_assoc, inv_mul_cancel₀ hab0, one_smul, one_mul] using
    congrArg ((B a b)⁻¹ • ·) hscaled

/-- Derivation identity on $A_{1/2}(a) \times A_0(a)$: for two primitive axes `a` and `b` of
Jordan type $1/2$ with $B(a, b) \notin \{1, 4^{-1}\}$ and all $x_{1/2} \in A_{1/2}(a)$,
$y_0 \in A_0(a)$,
$$(b_{1/2}(x_{1/2} y_0))_0 - (b_{1/2} x_{1/2}) y_0 + ((b_{1/2} y_0) x_{1/2})_0 = 0.$$ -/
theorem thm_120 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₂ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab1 : B a b ≠ 1) (hab4 : B a b ≠ (4⁻¹ : K))
    (hx₂ : x₂ ∈ eigenspace K a 2⁻¹) (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanZeroPart ha.isPrimitiveAxis (jordanEtaPart ha.isPrimitiveAxis b * (x₂ * y₀)) -
        (jordanEtaPart ha.isPrimitiveAxis b * x₂) * y₀ +
        jordanZeroPart ha.isPrimitiveAxis ((jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₂) = 0 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have hb₀ := jordanZeroPart_mem ha.isPrimitiveAxis b
  have hb₂ := jordanEtaPart_mem ha.isPrimitiveAxis b
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  set z := jordanZeroPart ha.isPrimitiveAxis (b₂ * (x₂ * y₀)) - (b₂ * x₂) * y₀ +
    jordanZeroPart ha.isPrimitiveAxis ((b₂ * y₀) * x₂)
  by_cases h2ab : (2 * B a b - 1 : K) = 0
  · have hab0 : B a b ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_sub, neg_eq_zero] at h2ab
      exact one_ne_zero h2ab
    have hzb₀ : z * b₀ = (2⁻¹ * (1 - B a b)) • z := prop120b_part2 hB ha hb hab0 hx₂ hy₀
    have himp := importantprop1 hB ha hb hx₂ hy₀
    have h3b := congrArg ((2 : K) • ·) (important_part3b hB ha hb hab1 hab4 hx₂ hy₀)
    have hmul_z : (b₂ * (x₂ * y₀) - (b₂ * x₂) * y₀ + (b₂ * y₀) * x₂) * b₀ = z * b₀ := by
      dsimp only [z]
      rw [add_mul, sub_mul, add_mul, sub_mul,
        half_mul_half_mul_zero ha hb₂ (half_mul_zero_mem ha hx₂ hy₀) hb₀,
        half_mul_half_mul_zero ha (half_mul_zero_mem ha hb₂ hy₀) hx₂ hb₀]
    rw [hmul_z, hzb₀, smul_smul, ← mul_assoc, mul_inv_cancel₀ h2, one_mul] at himp
    simp only [smul_add, smul_smul, ← mul_assoc,
      show (2 : K) * 4⁻¹ = 2⁻¹ by field_simp; ring] at h3b
    have hzeq : z = (1 - B a b) • z := by
      dsimp only [z] at himp ⊢
      linear_combination (norm := abel) himp + h3b
    have hBabz : B a b • z = 0 := by
      rw [sub_smul, one_smul] at hzeq
      linear_combination (norm := abel) hzeq
    exact (smul_eq_zero.mp hBabz).resolve_left hab0
  · exact (smul_eq_zero.mp (cor120_part2 hB ha hb hab1 hab4 hx₂ hy₀)).resolve_left h2ab

/-- For two primitive axes `a` and `b` of Jordan type $1/2$ in a commutative nonassociative algebra
equipped with a Frobenius bilinear form over a field of characteristic $\ne 2$ with
$B(a, b) \notin \{1, 4^{-1}\}$, the commutator $[L_a, L_b]$ of left-multiplication operators is a
derivation of the algebra. -/
theorem thm_2thms_derivation [IsScalarTower K A A]
    {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab1 : B a b ≠ 1) (hab4 : B a b ≠ (4⁻¹ : K)) :
    mulLeftCommutator K a b ∈ TauCeti.derivationLieAlgebra K A := by
  rw [thm_der hB ha b]
  refine ⟨?_, ?_, ?_⟩
  · intro x₀ hx₀ y₀ hy₀
    exact thm_0012_symm hB ha hb hab4 hx₀ hy₀
  · intro x₂ hx₂ y₀ hy₀
    linear_combination (norm := abel) thm_120 hB ha hb hab1 hab4 hx₂ hy₀
  · intro x₂ hx₂ y₂ hy₂
    exact thm_121212 hB ha hb hab1 hab4 hx₂ hy₂

end IdentityHalfZero

end Papers.arxiv_2506_11303
