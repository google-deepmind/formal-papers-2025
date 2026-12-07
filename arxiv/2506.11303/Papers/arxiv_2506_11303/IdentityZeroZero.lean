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

/-!
# Derivation Identity on $A_0(a) \times A_0(a)$

Proof that for two primitive axes `a` and `b` of Jordan type $1/2$ in a commutative nonassociative
algebra equipped with a Frobenius bilinear form over a field of characteristic $\ne 2$, the
Peirce $1/2$-component $b_{1/2}$ acts as a derivation on $A_0(a) \times A_0(a)$ whenever
$B(a, b) \ne 4^{-1}$, proved under standard Lean axioms. This module formalizes Section 5
(Theorem 5.1) and the corresponding introductory theorem Theorem 1.3 of Yoav Segev,
*Two axes in non-associative algebras with a Frobenius form* (`arXiv:2506.11303v6`,
`Yoav261final.tex`, https://arxiv.org/abs/2506.11303v6).

## Main declarations

- Equation (5.1): `eq0012a`
- Unconditional scaled identity: `thm0012_scaled`
- Theorem 5.1 and Theorem 1.3: `thm_0012`, `thm_0012_symm`

## Source correspondence

- `Yoav261final.tex`:
  - Section 5, Equation (5.1) (lines 4483–4538) — `eq0012a`
  - Section 5, Theorem 5.1 (lines 4476–4564) — `thm0012_scaled`, `thm_0012`
  - Section 1, Theorem 1.3 (lines 358–362) — `thm_0012_symm`

## Formalization notes

None.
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

private lemma frobenius_b_etaPart_mul_zero {K A : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) :
    B b (jordanEtaPart ha.isPrimitiveAxis b * x₀) = B a b * B b x₀ := by
  have hb₂ : jordanEtaPart ha.isPrimitiveAxis b ∈ eigenspace K a 2⁻¹ :=
    jordanEtaPart_mem ha.isPrimitiveAxis b
  rw [frobenius_eq_etaPart_of_mem_half hB ha b (half_mul_zero_mem ha hb₂ hx₀),
    frobenius_mul_right hB (jordanEtaPart ha.isPrimitiveAxis b)
      (jordanEtaPart ha.isPrimitiveAxis b) x₀,
    lemmaQ_part3d hB ha hb, map_add, LinearMap.add_apply, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    frobenius_axis_of_mem_zero hB ha hx₀, mul_zero, zero_add,
    ← frobenius_eq_zeroPart_of_mem_zero hB ha b hx₀]

private lemma frobenius_b_etaPart_mul_zero_mul_zero {K A : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) (hy₀ : y₀ ∈ eigenspace K a 0) :
    B b ((jordanEtaPart ha.isPrimitiveAxis b * x₀) * y₀) =
      2⁻¹ * B a b * B b (x₀ * y₀) := by
  have hb₂ : jordanEtaPart ha.isPrimitiveAxis b ∈ eigenspace K a 2⁻¹ :=
    jordanEtaPart_mem ha.isPrimitiveAxis b
  rw [frobenius_eq_etaPart_of_mem_half hB ha b
      (half_mul_zero_mem ha (half_mul_zero_mem ha hb₂ hx₀) hy₀),
    frobenius_mul_right hB (jordanEtaPart ha.isPrimitiveAxis b)
      (jordanEtaPart ha.isPrimitiveAxis b * x₀) y₀,
    mul_comm (jordanEtaPart ha.isPrimitiveAxis b) (jordanEtaPart ha.isPrimitiveAxis b * x₀),
    mul_comm (jordanEtaPart ha.isPrimitiveAxis b) x₀,
    thmSI_part3 hB ha hb hx₀, map_add, LinearMap.add_apply, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    frobenius_axis_of_mem_zero hB ha hy₀, mul_zero, zero_add,
    mul_comm x₀ (jordanZeroPart ha.isPrimitiveAxis b), hB.mul_left,
    ← frobenius_eq_zeroPart_of_mem_zero hB ha b (zero_mul_zero_mem ha hx₀ hy₀)]

section IdentityZeroZero

variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

/-- Auxiliary identity on $A_0(a) \times A_0(a)$ relating the derivation defect of $b_{1/2}$ to
$b_0$-multiplications, valid for all pairs of primitive axes `a` and `b` of Jordan type $1/2$:
$$2 B(a, b)\bigl((b_{1/2} x_0) y_0 + (b_{1/2} y_0) x_0 - b_{1/2}(x_0 y_0)\bigr)
  + B(b, x_0) b_{1/2} y_0 + 4((b_{1/2} x_0) y_0) b_0 - 4(b_{1/2} x_0)(y_0 b_0) = 0.$$ -/
theorem eq0012a {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) (hy₀ : y₀ ∈ eigenspace K a 0) :
    (2 * B a b) • ((jordanEtaPart ha.isPrimitiveAxis b * x₀) * y₀ +
        (jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₀ -
        jordanEtaPart ha.isPrimitiveAxis b * (x₀ * y₀)) +
      B b x₀ • (jordanEtaPart ha.isPrimitiveAxis b * y₀) +
      (4 : K) • (((jordanEtaPart ha.isPrimitiveAxis b * x₀) * y₀) *
        jordanZeroPart ha.isPrimitiveAxis b) -
      (4 : K) • ((jordanEtaPart ha.isPrimitiveAxis b * x₀) *
        (y₀ * jordanZeroPart ha.isPrimitiveAxis b)) = 0 := by
  have := isScalarTower_of_comm (R := K) (M := A)
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have hb₂ : jordanEtaPart ha.isPrimitiveAxis b ∈ eigenspace K a 2⁻¹ :=
    jordanEtaPart_mem ha.isPrimitiveAxis b
  have hb₂x₀ : jordanEtaPart ha.isPrimitiveAxis b * x₀ ∈ eigenspace K a 2⁻¹ :=
    half_mul_zero_mem ha hb₂ hx₀
  have hb₂y₀ : jordanEtaPart ha.isPrimitiveAxis b * y₀ ∈ eigenspace K a 2⁻¹ :=
    half_mul_zero_mem ha hb₂ hy₀
  have hp := lemmaP120_part1 hB ha hb hb₂x₀ hy₀
  have hp00 := lemmaP00_part2 hB ha hb hx₀ hy₀
  have h1 : (jordanEtaPart ha.isPrimitiveAxis b * x₀) * jordanZeroPart ha.isPrimitiveAxis b =
      (4⁻¹ * B b x₀) • jordanEtaPart ha.isPrimitiveAxis b :=
    lemmaPa0_part4 hB ha hb hx₀
  have h2' : (jordanEtaPart ha.isPrimitiveAxis b * x₀) * jordanEtaPart ha.isPrimitiveAxis b =
      (2⁻¹ * B a b * B b x₀) • a +
      (2⁻¹ * B a b) • (x₀ * jordanZeroPart ha.isPrimitiveAxis b) := by
    rw [mul_comm (jordanEtaPart ha.isPrimitiveAxis b) x₀]
    exact thmSI_part3 hB ha hb hx₀
  have h3 : jordanEtaPart ha.isPrimitiveAxis b * (y₀ * jordanZeroPart ha.isPrimitiveAxis b) =
      (2⁻¹ * (1 - B a b)) • (jordanEtaPart ha.isPrimitiveAxis b * y₀) +
      (4⁻¹ * B b y₀) • jordanEtaPart ha.isPrimitiveAxis b := by
    rw [mul_comm (jordanEtaPart ha.isPrimitiveAxis b)]
    exact thmSI_part7 hB ha hb hy₀
  have hB1 := frobenius_b_etaPart_mul_zero hB ha hb hx₀
  have hB2 := frobenius_b_etaPart_mul_zero_mul_zero hB ha hb hx₀ hy₀
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  rw [h1, h2', hB1, hB2] at hp
  simp only [smul_mul_assoc, add_mul, h3, axis_mul_of_mem_half hb₂y₀,
    mul_comm (x₀ * b₀) (b₂ * y₀), smul_add, smul_smul] at hp
  have hp4 := congrArg ((4 : K) • ·) hp
  simp only [smul_zero, smul_add, smul_sub, smul_smul] at hp4
  have hp00' := congrArg ((2 * B a b) • ·) hp00
  simp only [smul_add, smul_sub, smul_smul] at hp00'
  have hc1 : (4 : K) * (2 * B a b - 1) = (2 * B a b) * 4 - 4 := by ring
  have hc2 : (4 : K) * (4 * (4⁻¹ * B b x₀ * (2⁻¹ * (1 - B a b)))) =
      2 * B b x₀ - 2 * B a b * B b x₀ := by field_simp; ring
  have hc3 : (4 : K) * (4 * (4⁻¹ * B b x₀ * (4⁻¹ * B b y₀))) = B b x₀ * B b y₀ := by
    field_simp
  have hc4 : (4 : K) * (4 * (2⁻¹ * B a b * B b x₀ * 2⁻¹)) = 4 * B a b * B b x₀ := by
    field_simp; ring
  have hc5 : (4 : K) * (4 * (2⁻¹ * B a b)) = (2 * B a b) * 4 := by field_simp; ring
  have hc6 : (4 : K) * (4⁻¹ * B b x₀) = B b x₀ := by field_simp
  have hc7 : (4 : K) * (2⁻¹ * B b y₀ * B a b) = 2 * B a b * B b y₀ := by field_simp; ring
  have hc8 : (4 : K) * (B b y₀ * (4⁻¹ * B b x₀)) = B b x₀ * B b y₀ := by field_simp
  have hc9 : (4 : K) * (B a b * B b x₀) = 4 * B a b * B b x₀ := by ring
  have hc10 : (4 : K) * (2⁻¹ * B a b * B b (x₀ * y₀)) = 2 * B a b * B b (x₀ * y₀) := by
    field_simp; ring
  rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10] at hp4
  have hp00_sub : (2 * B a b) • (b₂ * (x₀ * y₀)) - (2 * B a b) • ((b₂ * x₀) * y₀) -
      (2 * B a b) • ((b₂ * y₀) * x₀) -
      ((2 * B a b * -4) • ((b₂ * y₀) * (x₀ * b₀)) -
        (2 * B a b * 4) • ((b₂ * x₀) * (y₀ * b₀)) +
        (2 * B a b * B b y₀) • (b₂ * x₀) +
        (2 * B a b * B b x₀) • (b₂ * y₀) +
        (2 * B a b * B b (x₀ * y₀)) • b₂) = 0 :=
    sub_eq_zero.mpr hp00'
  have hcomb : (2 * B a b) • ((b₂ * x₀) * y₀ + (b₂ * y₀) * x₀ - b₂ * (x₀ * y₀)) +
      B b x₀ • (b₂ * y₀) + (4 : K) • (((b₂ * x₀) * y₀) * b₀) -
      (4 : K) • ((b₂ * x₀) * (y₀ * b₀)) =
      (((2 * B a b) * 4 - 4) • ((b₂ * x₀) * (y₀ * b₀)) +
        ((2 * B b x₀ - 2 * B a b * B b x₀) • (b₂ * y₀) + (B b x₀ * B b y₀) • b₂) +
        ((4 * B a b * B b x₀) • (b₂ * y₀) + ((2 * B a b) * 4) • ((b₂ * y₀) * (x₀ * b₀))) -
        B b x₀ • (b₂ * y₀) - (2 * B a b * B b y₀) • (b₂ * x₀) -
        (B b x₀ * B b y₀) • b₂ - (4 * B a b * B b x₀) • (b₂ * y₀) -
        (2 * B a b * B b (x₀ * y₀)) • b₂ + (4 : K) • (((b₂ * x₀) * y₀) * b₀)) -
      ((2 * B a b) • (b₂ * (x₀ * y₀)) - (2 * B a b) • ((b₂ * x₀) * y₀) -
        (2 * B a b) • ((b₂ * y₀) * x₀) -
        ((2 * B a b * -4) • ((b₂ * y₀) * (x₀ * b₀)) -
          (2 * B a b * 4) • ((b₂ * x₀) * (y₀ * b₀)) +
          (2 * B a b * B b y₀) • (b₂ * x₀) +
          (2 * B a b * B b x₀) • (b₂ * y₀) +
          (2 * B a b * B b (x₀ * y₀)) • b₂)) := by
    module
  rw [hcomb, ← hp4, hp00_sub, sub_zero]

/-- Unconditional scaled form of the derivation identity on $A_0(a) \times A_0(a)$:
$(4 B(a, b) - 1)\bigl((b_{1/2} x_0) y_0 + (b_{1/2} y_0) x_0 - b_{1/2}(x_0 y_0)\bigr) = 0$
for all primitive axes `a`, `b` of Jordan type $1/2$ and all $x_0, y_0 \in A_0(a)$. -/
theorem thm0012_scaled {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hx₀ : x₀ ∈ eigenspace K a 0) (hy₀ : y₀ ∈ eigenspace K a 0) :
    (4 * B a b - 1) • ((jordanEtaPart ha.isPrimitiveAxis b * x₀) * y₀ +
        (jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₀ -
        jordanEtaPart ha.isPrimitiveAxis b * (x₀ * y₀)) = 0 := by
  have h4 : (4 : K) ≠ 0 := four_ne_zero
  have hxy := eq0012a hB ha hb hx₀ hy₀
  have hyx := eq0012a hB ha hb hy₀ hx₀
  have hp2 := lemmaP00_part2 hB ha hb hx₀ hy₀
  have hp3 := congrArg ((4 : K) • ·) (lemmaP00_part3 hB ha hb hx₀ hy₀)
  set b₀ := jordanZeroPart ha.isPrimitiveAxis b
  set b₂ := jordanEtaPart ha.isPrimitiveAxis b
  rw [mul_comm y₀ x₀] at hyx
  rw [smul_add, smul_smul, show (4 : K) * (4⁻¹ * B b (x₀ * y₀)) = B b (x₀ * y₀) by field_simp]
    at hp3
  rw [neg_smul] at hp2
  have hsum : (4 * B a b - 1) • ((b₂ * x₀) * y₀ + (b₂ * y₀) * x₀ - b₂ * (x₀ * y₀)) =
      ((2 * B a b) • ((b₂ * x₀) * y₀ + (b₂ * y₀) * x₀ - b₂ * (x₀ * y₀)) +
        B b x₀ • (b₂ * y₀) + (4 : K) • (((b₂ * x₀) * y₀) * b₀) -
        (4 : K) • ((b₂ * x₀) * (y₀ * b₀))) +
      ((2 * B a b) • ((b₂ * y₀) * x₀ + (b₂ * x₀) * y₀ - b₂ * (x₀ * y₀)) +
        B b y₀ • (b₂ * x₀) + (4 : K) • (((b₂ * y₀) * x₀) * b₀) -
        (4 : K) • ((b₂ * y₀) * (x₀ * b₀))) -
      ((4 : K) • (((b₂ * y₀) * x₀) * b₀) + (4 : K) • (((b₂ * x₀) * y₀) * b₀) -
        B b (x₀ * y₀) • b₂) +
      ((b₂ * (x₀ * y₀) - (b₂ * x₀) * y₀ - (b₂ * y₀) * x₀) -
        (-((4 : K) • ((b₂ * y₀) * (x₀ * b₀))) - (4 : K) • ((b₂ * x₀) * (y₀ * b₀)) +
          B b y₀ • (b₂ * x₀) + B b x₀ • (b₂ * y₀) + B b (x₀ * y₀) • b₂)) := by
    module
  rw [hsum, hxy, hyx, sub_eq_zero.mpr hp3, sub_eq_zero.mpr hp2]
  abel

/-- For two primitive axes `a` and `b` of Jordan type $1/2$ with $B(a, b) \ne 4^{-1}$,
$b_{1/2}(x_0 y_0) = (b_{1/2} x_0) y_0 + (b_{1/2} y_0) x_0$ for all $x_0, y_0 \in A_0(a)$. -/
theorem thm_0012_symm {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b ≠ (4⁻¹ : K))
    (hx₀ : x₀ ∈ eigenspace K a 0) (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanEtaPart ha.isPrimitiveAxis b * (x₀ * y₀) =
      (jordanEtaPart ha.isPrimitiveAxis b * x₀) * y₀ +
        (jordanEtaPart ha.isPrimitiveAxis b * y₀) * x₀ := by
  have hne : (4 * B a b - 1 : K) ≠ 0 := by
    intro h0
    apply hab
    have h4 : (4 : K) ≠ 0 := four_ne_zero
    calc B a b = 4⁻¹ * (4 * B a b) := by rw [← mul_assoc, inv_mul_cancel₀ h4, one_mul]
      _ = 4⁻¹ * 1 := by rw [sub_eq_zero.mp h0]
      _ = 4⁻¹ := mul_one _
  have h0 := (smul_eq_zero.mp (thm0012_scaled hB ha hb hx₀ hy₀)).resolve_left hne
  exact (sub_eq_zero.mp h0).symm

/-- For two primitive axes `a` and `b` of Jordan type $1/2$ with $B(a, b) \ne 4^{-1}$,
$b_{1/2}(x_0 y_0) = (b_{1/2} x_0) y_0 + x_0 (b_{1/2} y_0)$ for all $x_0, y_0 \in A_0(a)$. -/
theorem thm_0012 {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a b x₀ y₀ : A} (ha : IsJordanHalfAxis B a) (hb : IsJordanHalfAxis B b)
    (hab : B a b ≠ (4⁻¹ : K))
    (hx₀ : x₀ ∈ eigenspace K a 0) (hy₀ : y₀ ∈ eigenspace K a 0) :
    jordanEtaPart ha.isPrimitiveAxis b * (x₀ * y₀) =
      (jordanEtaPart ha.isPrimitiveAxis b * x₀) * y₀ +
        x₀ * (jordanEtaPart ha.isPrimitiveAxis b * y₀) := by
  rw [mul_comm x₀ (jordanEtaPart ha.isPrimitiveAxis b * y₀)]
  exact thm_0012_symm hB ha hb hab hx₀ hy₀

end IdentityZeroZero

end Papers.arxiv_2506_11303
