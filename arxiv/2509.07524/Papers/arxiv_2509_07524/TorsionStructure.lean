module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leena Mondal, Amrutha Chalil, Kalyan
   Banerjee, "Nagell-Lutz Theorem for Imaginary Quadratic Fields and class groups of quadratic
   fields", arXiv:2509.07524 (v2), https://arxiv.org/abs/2509.07524v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2509_07524.Defs
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass

import TauCeti.Algebra.Squarefree

/-!
# Section 3.1 Refutation and `2`-Torsion of the Soleng Family (`arXiv:2509.07524v2`)

This module formalizes the elliptic-curve torsion results from the v2 additions of
Mondal–Chalil–Banerjee (`arXiv:2509.07524v2`) under standard Lean axioms:

1. **Section 3 / Subsection 3.1 (`main.tex:767-930`)**: A Case-2 formal refutation showing that
   for every nonzero `c ∈ ℚ(i)`, the elliptic curve `E : y² = x³ + c x` has no `3`-torsion points
   over `ℚ(i)` (and hence contains no subgroup isomorphic to `ℤ/3ℤ` or `ℤ/6ℤ`), refuting the
   claimed `ℤ/3ℤ` and `ℤ/6ℤ` torsion subgroups at `main.tex:924, 929`.
2. **`2`-torsion structure of `y² = x³ + c x` and the Soleng family**: Definitions of the
   `2`-torsion subgroup `E(F)[2]` and the family `y² = x³ + (-2 m + b √(-d)) x` over `ℚ(√(-d))`,
   together with an injective homomorphism from the `2`-torsion subgroup of `y² = x³ + c x`
   (`c ≠ 0`) into `ℤ/2ℤ × ℤ/2ℤ`.

## Main definitions

- `Papers.arxiv_2509_07524.twoTorsionSubgroup`: the `2`-torsion subgroup `E(F)[2]` of an
  elliptic curve `W` over a field `F`.
- `Papers.arxiv_2509_07524.solengCurve`: the elliptic curve `y² = x³ + (-2 m + b √(-d)) x`
  over `ℚ(√(-d))`.
- `Papers.arxiv_2509_07524.zmod2ProdHom`: the additive homomorphism `ℤ/2ℤ × ℤ/2ℤ →+ A`
  determined by two `2`-torsion elements.

## Main results

- `Papers.arxiv_2509_07524.subsection31_no_three_torsion`,
  `Papers.arxiv_2509_07524.subsection31_no_zmod3_subgroup`,
  `Papers.arxiv_2509_07524.subsection31_no_zmod6_subgroup`,
  `Papers.arxiv_2509_07524.subsection31_disproof_forall`,
  `Papers.arxiv_2509_07524.subsection31_disproof_specific`: formal disproof of the claimed
  `ℤ/3ℤ` and `ℤ/6ℤ` torsion subgroups in Subsection 3.1 (`main.tex:924, 929`).
- `Papers.arxiv_2509_07524.solengCurve_isElliptic`: ellipticity of `solengCurve d m b`.
- `Papers.arxiv_2509_07524.twoTorsionSubgroup_shortCurve_embeds_zmod2_prod`: injective
  embedding of the `2`-torsion subgroup of `y² = x³ + c x` into `ℤ/2ℤ × ℤ/2ℤ`.

## Source correspondence (`main.tex`, `arXiv:2509.07524v2`)

- Section 3 / Subsection 3.1 (`main.tex:817-930`): `subsection31_no_three_torsion`,
  `subsection31_no_zmod3_subgroup`, `subsection31_no_zmod6_subgroup`,
  `subsection31_disproof_forall`, `subsection31_disproof_specific`.
- Section 1 (`main.tex:138-142`) and Section 4 (`main.tex:936-938`): `twoTorsionSubgroup`,
  `solengCurve`, `solengCurve_isElliptic`, `twoTorsionSubgroup_shortCurve_embeds_zmod2_prod`.
-/

public section

namespace Papers.arxiv_2509_07524

open WeierstrassCurve
open scoped QuadraticAlgebra

/-! ### 1. Subsection 3.1 (`main.tex:817-930`): Absence of `3`-Torsion over `ℚ(i)` -/

/-- `3` is not a square in `ℚ(i)`. -/
theorem not_isSquare_three_in_KField_one : ¬ IsSquare (3 : KField 1) := by
  rintro ⟨z, hz⟩
  have hre := congrArg QuadraticAlgebra.re hz
  have him := congrArg QuadraticAlgebra.im hz
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_ofNat,
    QuadraticAlgebra.im_ofNat, Nat.cast_one, Int.cast_neg, Int.cast_one, zero_mul, add_zero]
    at hre him
  have hzero : z.re = 0 ∨ z.im = 0 := by
    have hmul : z.re * z.im = 0 := by linarith
    exact mul_eq_zero.mp hmul
  rcases hzero with hre0 | him0
  · rw [hre0] at hre
    nlinarith [sq_nonneg z.im]
  · rw [him0] at hre
    have hsq : IsSquare ((3 : ℤ) : ℚ) := ⟨z.re, by norm_num; linarith⟩
    exact not_isSquare_intCast_of_squarefree_of_ne_one
      (Int.prime_three.squarefree) (by norm_num) hsq

/-- Over any characteristic-zero field `F` in which `3` is not a square, the short Weierstrass
curve `y² = x³ + c x` (`c ≠ 0`) has no nonzero `3`-torsion points. -/
theorem no_three_torsion_shortCurve_zero {F : Type*} [Field F] [DecidableEq F] [CharZero F]
    (h3 : ¬ IsSquare (3 : F)) {c : F} (hc : c ≠ 0) :
    ¬ ∃ P : (shortCurve c 0).toAffine.Point, P ≠ 0 ∧ (3 : ℕ) • P = 0 := by
  rintro ⟨P, hP0, h3P⟩
  rcases P with _ | ⟨x, y, hns⟩
  · exact hP0 rfl
  let W := (shortCurve c 0).toAffine
  have heq : y ^ 2 = x ^ 3 + c * x := by
    simpa [shortCurve_equation_iff] using hns.1
  have h2P : (2 : ℕ) • Affine.Point.some x y hns = -Affine.Point.some x y hns := by
    apply eq_neg_of_add_eq_zero_left
    simpa [succ_nsmul] using h3P
  have hnegY : W.negY x y = -y := by
    simp [W, Affine.negY]
  have hy0 : y ≠ 0 := by
    intro hy
    have hneg_eq : -Affine.Point.some x y hns = Affine.Point.some x y hns := by
      rw [Affine.Point.neg_some]
      simp only [Affine.Point.some.injEq, true_and]
      change W.negY x y = y
      rw [hnegY, hy, neg_zero]
    have h2zero : (2 : ℕ) • Affine.Point.some x y hns = 0 := by
      rw [two_nsmul]
      conv_rhs => rw [← add_neg_cancel (Affine.Point.some x y hns)]
      rw [hneg_eq]
    rw [h2zero] at h2P
    exact hP0 (neg_eq_zero.mp h2P.symm)
  have hney : y ≠ W.negY x y := by
    rw [hnegY]
    intro h
    have h2y : (2 : F) * y = 0 := by linear_combination h
    exact hy0 ((mul_eq_zero.mp h2y).resolve_left (by norm_num))
  have hx_eq : W.addX x x (W.slope x x y y) = x := by
    have h2P' := h2P
    rw [two_nsmul, Affine.Point.add_self_of_Y_ne hney, Affine.Point.neg_some,
      Affine.Point.some.injEq] at h2P'
    exact h2P'.1
  have hslope : W.slope x x y y = (3 * x ^ 2 + c) / (2 * y) := by
    rw [Affine.slope_of_Y_ne rfl hney, hnegY]
    simp only [W, shortCurve_a₁, shortCurve_a₂, shortCurve_a₄]
    ring
  have haddX : W.addX x x (W.slope x x y y) = (W.slope x x y y) ^ 2 - 2 * x := by
    simp only [W, Affine.addX, shortCurve_a₁, shortCurve_a₂]
    ring
  have hrel : ((3 * x ^ 2 + c) / (2 * y)) ^ 2 = 3 * x := by
    rw [haddX, hslope] at hx_eq
    linear_combination hx_eq
  have h2y_ne : (2 : F) * y ≠ 0 := mul_ne_zero (by norm_num) hy0
  have hpoly : 3 * x ^ 4 + 6 * c * x ^ 2 - c ^ 2 = 0 := by
    have hclear : (3 * x ^ 2 + c) ^ 2 = 3 * x * (2 * y) ^ 2 := by
      rw [div_pow] at hrel
      exact (div_eq_iff (pow_ne_zero 2 h2y_ne)).mp hrel
    linear_combination -12 * x * heq - hclear
  have h2c_ne : (2 : F) * c ≠ 0 := mul_ne_zero (by norm_num) hc
  apply h3
  refine ⟨(3 * x ^ 2 + 3 * c) / (2 * c), ?_⟩
  rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 h2c_ne)]
  linear_combination -3 * hpoly

/-- For every nonzero `c : KField 1`, the curve `y² = x³ + c x` over `ℚ(i)` has no nonzero
`3`-torsion points. -/
theorem subsection31_no_three_torsion (c : KField 1) (hc : c ≠ 0) :
    ¬ ∃ P : (shortCurve c 0).toAffine.Point, P ≠ 0 ∧ (3 : ℕ) • P = 0 :=
  no_three_torsion_shortCurve_zero not_isSquare_three_in_KField_one hc

/-- For every nonzero `c : KField 1`, the torsion group of `y² = x³ + c x` over `ℚ(i)` admits no
injective homomorphism from `ℤ/3ℤ` (refuting `main.tex:924, 929`). -/
theorem subsection31_no_zmod3_subgroup (c : KField 1) (hc : c ≠ 0) :
    ¬ ∃ f : ZMod 3 →+ (shortCurve c 0).toAffine.Point, Function.Injective f := by
  rintro ⟨f, hf⟩
  apply subsection31_no_three_torsion c hc
  refine ⟨f 1, ?_, ?_⟩
  · intro h0
    have h10 : (1 : ZMod 3) = 0 := hf (h0.trans (map_zero f).symm)
    exact absurd h10 (by decide)
  · rw [← map_nsmul]
    have h31 : (3 : ℕ) • (1 : ZMod 3) = 0 := by decide
    rw [h31, map_zero]

/-- For every nonzero `c : KField 1`, the torsion group of `y² = x³ + c x` over `ℚ(i)` admits no
injective homomorphism from `ℤ/6ℤ` (refuting `main.tex:929`). -/
theorem subsection31_no_zmod6_subgroup (c : KField 1) (hc : c ≠ 0) :
    ¬ ∃ f : ZMod 6 →+ (shortCurve c 0).toAffine.Point, Function.Injective f := by
  rintro ⟨f, hf⟩
  apply subsection31_no_three_torsion c hc
  refine ⟨f 2, ?_, ?_⟩
  · intro h0
    have h20 : (2 : ZMod 6) = 0 := hf (h0.trans (map_zero f).symm)
    exact absurd h20 (by decide)
  · rw [← map_nsmul]
    have h32 : (3 : ℕ) • (2 : ZMod 6) = 0 := by decide
    rw [h32, map_zero]

private lemma shortCurve_zero_isElliptic {F : Type*} [Field F] [CharZero F] {c : F}
    (hc : c ≠ 0) : (shortCurve c 0).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]
  have hΔ : -16 * (4 * c ^ 3 + 27 * (0 : F) ^ 2) = -64 * c ^ 3 := by ring
  rw [hΔ]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hc)

/-- Universal Case-2 refutation for Subsection 3.1 (`main.tex:817-930`): for every `a, b : ℤ`
with `a² + b²` prime, `y² = x³ + (a + i b) x` is elliptic over `ℚ(i)` and has no `3`-torsion,
no `ℤ/3ℤ` subgroup, and no `ℤ/6ℤ` subgroup. -/
theorem subsection31_disproof_forall (a b : ℤ) (hp : (a ^ 2 + b ^ 2).natAbs.Prime) :
    let c : KField 1 := ⟨(a : ℚ), (b : ℚ)⟩
    (shortCurve c 0).IsElliptic ∧
      (¬ ∃ P : (shortCurve c 0).toAffine.Point, P ≠ 0 ∧ (3 : ℕ) • P = 0) ∧
      (¬ ∃ f : ZMod 3 →+ (shortCurve c 0).toAffine.Point, Function.Injective f) ∧
      (¬ ∃ f : ZMod 6 →+ (shortCurve c 0).toAffine.Point, Function.Injective f) := by
  dsimp only
  set c : KField 1 := ⟨(a : ℚ), (b : ℚ)⟩
  have hc : c ≠ 0 := by
    intro h0
    have ha : a = 0 := by
      have hre := congrArg QuadraticAlgebra.re h0
      simp only [c, QuadraticAlgebra.re_zero] at hre
      exact_mod_cast hre
    have hb : b = 0 := by
      have him := congrArg QuadraticAlgebra.im h0
      simp only [c, QuadraticAlgebra.im_zero] at him
      exact_mod_cast him
    exact Nat.not_prime_zero (by simpa [ha, hb] using hp)
  exact ⟨shortCurve_zero_isElliptic hc, subsection31_no_three_torsion c hc,
    subsection31_no_zmod3_subgroup c hc, subsection31_no_zmod6_subgroup c hc⟩

/-- Concrete standing-hypothesis witness and Case-2 refutation for Subsection 3.1 (`a = 1, b = 2`,
`a² + b² = 5 ≡ 1 (mod 4)`). -/
theorem subsection31_disproof_specific :
    ∃ a b : ℤ, (a ^ 2 + b ^ 2).natAbs.Prime ∧ (a ^ 2 + b ^ 2).natAbs % 4 = 1 ∧
      let c : KField 1 := ⟨(a : ℚ), (b : ℚ)⟩
      (shortCurve c 0).IsElliptic ∧
        (¬ ∃ P : (shortCurve c 0).toAffine.Point, P ≠ 0 ∧ (3 : ℕ) • P = 0) ∧
        (¬ ∃ f : ZMod 3 →+ (shortCurve c 0).toAffine.Point, Function.Injective f) ∧
        (¬ ∃ f : ZMod 6 →+ (shortCurve c 0).toAffine.Point, Function.Injective f) := by
  have hp5 : ((1 : ℤ) ^ 2 + (2 : ℤ) ^ 2).natAbs.Prime := by decide
  refine ⟨1, 2, hp5, by decide, ?_⟩
  exact subsection31_disproof_forall 1 2 hp5

/-! ### 2. `2`-Torsion Subgroup of `y² = x³ + c x` and the Soleng Family -/

/-- The `2`-torsion subgroup `E(F)[2] = {P ∈ E(F) | 2 • P = 0}` of a Weierstrass curve over a
field `F`. -/
def twoTorsionSubgroup {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F) :
    AddSubgroup W.toAffine.Point where
  carrier := {P | (2 : ℕ) • P = 0}
  zero_mem' := by simp
  add_mem' {P Q} hP hQ := by
    change (2 : ℕ) • (P + Q) = 0
    rw [nsmul_add, hP, hQ, add_zero]
  neg_mem' {P} hP := by
    change (2 : ℕ) • (-P) = 0
    rw [smul_neg, hP, neg_zero]

/-- Membership characterization for `twoTorsionSubgroup`. -/
@[simp]
theorem mem_twoTorsionSubgroup {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve F}
    {P : W.toAffine.Point} :
    P ∈ twoTorsionSubgroup W ↔ (2 : ℕ) • P = 0 :=
  Iff.rfl

/-- The elliptic curve `y² = x³ + (-2 m + b √(-d)) x` over `ℚ(√(-d))` from Theorem 2 /
Theorem 5 (`arXiv:2509.07524v2`, `main.tex:140-142, 936-938`). -/
abbrev solengCurve (d m : ℕ) (b : ℚ) : WeierstrassCurve (KField d) :=
  shortCurve ⟨-(2 * (m : ℚ)), b⟩ 0

/-- For every `d ≠ 0`, `m > 0`, and `b : ℚ`, `solengCurve d m b` is an elliptic curve. -/
theorem solengCurve_isElliptic {d m : ℕ} [NeZero d] (hm : 0 < m) (b : ℚ) :
    (solengCurve d m b).IsElliptic := by
  apply shortCurve_zero_isElliptic
  intro h0
  have hre := congrArg QuadraticAlgebra.re h0
  simp only [QuadraticAlgebra.re_zero] at hre
  have hm0 : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  linarith

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hx : x.val < 2 := x.val_lt
  have hv : (x.val : ZMod 2) = x := ZMod.natCast_zmod_val x
  interval_cases h : x.val
  · left; simpa [h] using hv.symm
  · right; simpa [h] using hv.symm

private def zmod2Hom {A : Type*} [AddCommGroup A] (Q : A) (hQ : (2 : ℕ) • Q = 0) :
    ZMod 2 →+ A where
  toFun x := if x = 0 then 0 else Q
  map_zero' := by simp
  map_add' x y := by
    rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl
    · simp
    · simp
    · simp
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp [h11, ← two_nsmul, hQ]

private lemma zmod2Hom_apply {A : Type*} [AddCommGroup A] (Q : A) (hQ : (2 : ℕ) • Q = 0)
    (x : ZMod 2) : zmod2Hom Q hQ x = if x = 0 then 0 else Q :=
  rfl

/-- Additive homomorphism `ℤ/2ℤ × ℤ/2ℤ →+ A` mapping `(1, 0) ↦ Q₁` and `(0, 1) ↦ Q₂` for
`2`-torsion elements `Q₁, Q₂ : A`. -/
def zmod2ProdHom {A : Type*} [AddCommGroup A] (Q₁ Q₂ : A)
    (hQ₁ : (2 : ℕ) • Q₁ = 0) (hQ₂ : (2 : ℕ) • Q₂ = 0) :
    ZMod 2 × ZMod 2 →+ A :=
  (zmod2Hom Q₁ hQ₁).comp (AddMonoidHom.fst (ZMod 2) (ZMod 2)) +
    (zmod2Hom Q₂ hQ₂).comp (AddMonoidHom.snd (ZMod 2) (ZMod 2))

/-- Evaluation of `zmod2ProdHom` on an element of `ℤ/2ℤ × ℤ/2ℤ`. -/
@[simp]
theorem zmod2ProdHom_apply {A : Type*} [AddCommGroup A] (Q₁ Q₂ : A)
    (hQ₁ : (2 : ℕ) • Q₁ = 0) (hQ₂ : (2 : ℕ) • Q₂ = 0) (v : ZMod 2 × ZMod 2) :
    zmod2ProdHom Q₁ Q₂ hQ₁ hQ₂ v = (if v.1 = 0 then 0 else Q₁) + (if v.2 = 0 then 0 else Q₂) := by
  rfl

/-- Injectivity criterion for `zmod2ProdHom`: it is injective whenever `Q₁`, `Q₂`, and `Q₁ + Q₂`
are nonzero. -/
theorem zmod2ProdHom_injective {A : Type*} [AddCommGroup A] (Q₁ Q₂ : A)
    (hQ₁ : (2 : ℕ) • Q₁ = 0) (hQ₂ : (2 : ℕ) • Q₂ = 0)
    (h1 : Q₁ ≠ 0) (h2 : Q₂ ≠ 0) (h12 : Q₁ + Q₂ ≠ 0) :
    Function.Injective (zmod2ProdHom Q₁ Q₂ hQ₁ hQ₂) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rcases v with ⟨a, b⟩
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rfl
  · simp only [zmod2ProdHom_apply, ↓reduceIte, one_ne_zero, zero_add] at hv
    exact absurd hv h2
  · simp only [zmod2ProdHom_apply, ↓reduceIte, one_ne_zero, add_zero] at hv
    exact absurd hv h1
  · simp only [zmod2ProdHom_apply, ↓reduceIte, one_ne_zero] at hv
    exact absurd hv h12

private lemma two_nsmul_eq_zero_iff_eq_neg {A : Type*} [AddCommGroup A] {x : A} :
    (2 : ℕ) • x = 0 ↔ x = -x := by
  rw [two_nsmul, add_eq_zero_iff_eq_neg]

private lemma twoTorsion_shortCurve_coords {F : Type*} [Field F] [DecidableEq F] [CharZero F]
    {c : F} {x y : F} {hns : (shortCurve c 0).toAffine.Nonsingular x y}
    (h2 : (2 : ℕ) • Affine.Point.some x y hns = 0) :
    y = 0 ∧ (x = 0 ∨ x ^ 2 = -c) := by
  have hneg : Affine.Point.some x y hns = -Affine.Point.some x y hns :=
    two_nsmul_eq_zero_iff_eq_neg.mp h2
  rw [Affine.Point.neg_some, Affine.Point.some.injEq] at hneg
  have hy_eq : y = (shortCurve c 0).toAffine.negY x y := hneg.2
  simp only [Affine.negY, shortCurve_a₁, shortCurve_a₃] at hy_eq
  have hy : y = 0 := by
    have h2y : (2 : F) * y = 0 := by linear_combination hy_eq
    exact (mul_eq_zero.mp h2y).resolve_left (by norm_num)
  have heq : y ^ 2 = x ^ 3 + c * x := by
    simpa [shortCurve_equation_iff] using hns.1
  rw [hy] at heq
  have hfac : x * (x ^ 2 + c) = 0 := by linear_combination -heq
  refine ⟨hy, ?_⟩
  rcases mul_eq_zero.mp hfac with hx0 | hx2
  · exact Or.inl hx0
  · exact Or.inr (eq_neg_of_add_eq_zero_left hx2)

private lemma some_zero_two_nsmul {F : Type*} [Field F] [DecidableEq F] {c x : F}
    (hns : (shortCurve c 0).toAffine.Nonsingular x 0) :
    (2 : ℕ) • Affine.Point.some x 0 hns = 0 := by
  rw [two_nsmul_eq_zero_iff_eq_neg, Affine.Point.neg_some]
  simp [Affine.negY]

/-- The `2`-torsion subgroup of `y² = x³ + c x` (`c ≠ 0`, `CharZero F`) embeds injectively into
`ZMod 2 × ZMod 2`. -/
theorem twoTorsionSubgroup_shortCurve_embeds_zmod2_prod {F : Type*} [Field F] [DecidableEq F]
    [CharZero F] {c : F} (hc : c ≠ 0) :
    ∃ ψ : twoTorsionSubgroup (shortCurve c 0) →+ ZMod 2 × ZMod 2, Function.Injective ψ := by
  have : (shortCurve c 0).IsElliptic := shortCurve_zero_isElliptic hc
  have hns0 : (shortCurve c 0).toAffine.Nonsingular 0 0 :=
    Affine.equation_iff_nonsingular.mp (by rw [shortCurve_equation_iff]; ring)
  let P₀ : twoTorsionSubgroup (shortCurve c 0) :=
    ⟨Affine.Point.some 0 0 hns0, some_zero_two_nsmul hns0⟩
  have hP₀_ne : P₀ ≠ 0 := fun h ↦ Affine.Point.some_ne_zero _ (congrArg Subtype.val h)
  have h2P₀ : (2 : ℕ) • P₀ = 0 := Subtype.ext (some_zero_two_nsmul hns0)
  by_cases hsq : IsSquare (-c)
  · rcases hsq with ⟨r, hr⟩
    have hr2 : r ^ 2 = -c := by rw [sq, ← hr]
    have hr_ne : r ≠ 0 := by
      intro hr0; rw [hr0, zero_pow (by norm_num)] at hr2; exact hc (neg_eq_zero.mp hr2.symm)
    have hnsr : (shortCurve c 0).toAffine.Nonsingular r 0 :=
      Affine.equation_iff_nonsingular.mp (by
        rw [shortCurve_equation_iff]; linear_combination -r * hr2)
    let Pᵣ : twoTorsionSubgroup (shortCurve c 0) :=
      ⟨Affine.Point.some r 0 hnsr, some_zero_two_nsmul hnsr⟩
    have hPᵣ_ne : Pᵣ ≠ 0 := fun h ↦ Affine.Point.some_ne_zero _ (congrArg Subtype.val h)
    have h2Pᵣ : (2 : ℕ) • Pᵣ = 0 := Subtype.ext (some_zero_two_nsmul hnsr)
    have hsum_val : P₀.1 + Pᵣ.1 = Affine.Point.some (-r) 0
        (Affine.equation_iff_nonsingular.mp (by
          rw [shortCurve_equation_iff]; linear_combination r * hr2)) := by
      have h0r : (0 : F) ≠ r := hr_ne.symm
      rw [Affine.Point.add_of_X_ne h0r]
      simp only [Affine.Point.some.injEq]
      have hsl : (shortCurve c 0).toAffine.slope 0 r 0 0 = 0 := by
        rw [Affine.slope_of_X_ne h0r]; ring
      refine ⟨?_, ?_⟩
      · rw [Affine.addX, hsl]; simp only [shortCurve_a₁, shortCurve_a₂]; ring
      · rw [Affine.addY, Affine.negAddY, Affine.addX, hsl]
        simp only [Affine.negY, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃]; ring
    have hsum_ne : P₀ + Pᵣ ≠ 0 := by
      intro h
      have hval : P₀.1 + Pᵣ.1 = 0 := congrArg Subtype.val h
      rw [hsum_val] at hval
      exact Affine.Point.some_ne_zero _ hval
    let f := zmod2ProdHom P₀ Pᵣ h2P₀ h2Pᵣ
    have hf_inj : Function.Injective f :=
      zmod2ProdHom_injective P₀ Pᵣ h2P₀ h2Pᵣ hP₀_ne hPᵣ_ne hsum_ne
    have hf_surj : Function.Surjective f := by
      rintro ⟨P, hP⟩
      rcases P with _ | ⟨x, y, hns⟩
      · exact ⟨(0, 0), Subtype.ext (by simp [f, Affine.Point.zero_def])⟩
      · obtain ⟨hy, hx⟩ := twoTorsion_shortCurve_coords hP
        subst hy
        rcases hx with rfl | hx2
        · refine ⟨(1, 0), Subtype.ext ?_⟩
          simp [f, P₀]
        · have hxr : x = r ∨ x = -r := sq_eq_sq_iff_eq_or_eq_neg.mp (hx2.trans hr2.symm)
          rcases hxr with rfl | rfl
          · refine ⟨(0, 1), Subtype.ext ?_⟩
            simp [f, Pᵣ]
          · refine ⟨(1, 1), Subtype.ext ?_⟩
            simpa [f] using hsum_val
    let e := AddEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
    exact ⟨e.symm.toAddMonoidHom, e.symm.injective⟩
  · let f : ZMod 2 →+ twoTorsionSubgroup (shortCurve c 0) := zmod2Hom P₀ h2P₀
    have hf_inj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      rcases zmod2_cases a with rfl | rfl
      · rfl
      · change zmod2Hom P₀ h2P₀ 1 = 0 at ha
        simp only [zmod2Hom_apply, one_ne_zero, ↓reduceIte] at ha
        exact absurd ha hP₀_ne
    have hf_surj : Function.Surjective f := by
      rintro ⟨P, hP⟩
      rcases P with _ | ⟨x, y, hns⟩
      · exact ⟨0, Subtype.ext (by simp [f, zmod2Hom_apply, Affine.Point.zero_def])⟩
      · obtain ⟨hy, hx⟩ := twoTorsion_shortCurve_coords hP
        subst hy
        rcases hx with rfl | hx2
        · refine ⟨1, Subtype.ext ?_⟩
          simp [f, zmod2Hom_apply, P₀]
        · exact absurd ⟨x, by rw [← sq, hx2]⟩ hsq
    let e := AddEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
    exact ⟨(AddMonoidHom.inl (ZMod 2) (ZMod 2)).comp e.symm.toAddMonoidHom,
      (fun _ _ h ↦ e.symm.injective (Prod.mk.inj h).1)⟩

end Papers.arxiv_2509_07524
