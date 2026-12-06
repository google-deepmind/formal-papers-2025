module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leena Mondal, Amrutha Chalil, Kalyan
   Banerjee, "Nagell-Lutz Theorem for Imaginary Quadratic Fields and class groups of quadratic
   fields", arXiv:2509.07524 (v2), https://arxiv.org/abs/2509.07524v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07524.Defs
public import Mathlib.RingTheory.Localization.NumDen
public import Mathlib.RingTheory.Multiplicity

import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic

/-!
# Coordinate Denominators, Order-Two Points, and Transformed Curve Lemmas (`arXiv:2509.07524v2`)

Denominator symmetry, order-`2` torsion integrality, `p`-adic filtration membership,
vertical-line uniqueness, and secant/tangent slope bounds on `E' : s = t³ + A t s² + B s³`
for Mondal–Chalil–Banerjee (`arXiv:2509.07524v2`).

## Source correspondence (`main.tex`, `arXiv:2509.07524v2`)

- Lemmas 1 & 7 (`main.tex:187-207`, `519-543`): `prime_dvd_den_x_iff_dvd_den_y`,
  `den_x_mem_span_iff_den_y_mem_span`, `exists_q_multiplicity_den_eq`,
  `three_mul_multiplicity_den_x_eq_two_mul_multiplicity_den_y`,
  `pAdicVal_x_lt_zero_iff_y`, `pAdicVal_x_nonneg_iff_y`, `exists_pole_order_pAdicVal`.
- Lemmas 2 & 8 (`main.tex:224-268`, `557-601`): `addOrderOf_eq_two_iff_two_zsmul_eq_zero`,
  `order_two_torsion_coords`, `order_two_torsion_coords_of_addOrderOf`.
- Lemmas 3 & 9 (`main.tex:291-306`, `626-650`): `mem_filtrationE_iff_pAdicVal_s_and_t`,
  `phi_mem_pAdicVal_of_mem_filtrationE`, `phi_mem_transformedCurve_of_mem_filtrationE`.
- Lemmas 4 & 10 (`main.tex:307-355`, `652-697`): `transformedCurve_vertical_cong_pow`,
  `transformedCurve_vertical_unique`, `transformedCurve_tangent_denom_pAdicVal_eq_zero`.
- Lemmas 5 & 11 (`main.tex:356-381`, `698-723`): `lemma5_literal_typo_counterexample`,
  `lemma5_vanishing_denom_counterexample`, `transformedCurve_secant_denom_mul_eq`,
  `transformedCurve_secant_slope_eq`, `transformedCurve_tangent_slope_eq_secant`,
  `transformedCurve_line_coeffs_mem_pAdicVal`.

## Formalization notes

- Lemma 5 (`main.tex:359`) and Lemma 11 (`main.tex:701`) omit `+` between `t₂²` and `t₁ t₂` in
  `α` and omit the `p`-adic smallness hypothesis ensuring a nonzero denominator
  (`lemma5_literal_typo_counterexample`, `lemma5_vanishing_denom_counterexample`).
-/

public section

namespace Papers.arxiv_2509_07524

open NumberField IsDedekindDomain WeierstrassCurve

/-! ### 1. Additional `p`-adic Valuation Helpers -/

section PAdicValHelpers

variable {d : ℕ} [NeZero d] {p : 𝓞 (KField d)} (hp : Prime p)

@[simp] theorem pAdicVal_one : pAdicVal hp 1 = 0 := by rw [pAdicVal_def, Valuation.ord_one]

@[simp] theorem pAdicVal_pow (x : KField d) (n : ℕ) :
    pAdicVal hp (x ^ n) = n * pAdicVal hp x := by
  rw [pAdicVal_def, Valuation.ord_pow, ← pAdicVal_def]

/-- Elements of `𝓞 (KField d)` have nonnegative `p`-adic valuation. -/
theorem pAdicVal_algebraMap_nonneg (a : 𝓞 (KField d)) :
    0 ≤ pAdicVal hp (algebraMap (𝓞 (KField d)) (KField d) a) := by
  rw [← RingOfIntegers.coe_eq_algebraMap]; exact pAdicVal_nonneg_of_mem_ringOfIntegers hp a

/-- Rational integers have nonnegative `p`-adic valuation in `KField d`. -/
theorem pAdicVal_intCast_nonneg (n : ℤ) : 0 ≤ pAdicVal hp (n : KField d) := by
  simpa only [map_intCast] using pAdicVal_algebraMap_nonneg hp (n : 𝓞 (KField d))

/-- Ultrametric inequality for `pAdicVal` on a nonzero sum. -/
theorem le_pAdicVal_add {x y : KField d} (hxy : x + y ≠ 0) :
    min (pAdicVal hp x) (pAdicVal hp y) ≤ pAdicVal hp (x + y) := by
  have hv := ((primeSpectrum hp).valuation (KField d)).ne_zero_iff.mpr hxy
  simp only [pAdicVal_def]; exact Valuation.min_ord_le_ord_add _ hv

/-- Ultrametric lower bound for `pAdicVal` of a nonzero sum. -/
theorem pAdicVal_add_ge_min {x y : KField d} (hxy : x + y ≠ 0) :
    min (pAdicVal hp x) (pAdicVal hp y) ≤ pAdicVal hp (x + y) := le_pAdicVal_add hp hxy

/-- Ultrametric lower bound for `pAdicVal` of a nonzero difference. -/
theorem pAdicVal_sub_ge_min {x y : KField d} (hxy : x - y ≠ 0) :
    min (pAdicVal hp x) (pAdicVal hp y) ≤ pAdicVal hp (x - y) := by
  rw [sub_eq_add_neg] at hxy ⊢; simpa only [pAdicVal_neg] using le_pAdicVal_add hp hxy

/-- If `a ≠ 0` and `pAdicVal hp a < pAdicVal hp b`, then `a + b ≠ 0` and
`pAdicVal hp (a + b) = pAdicVal hp a`. -/
theorem pAdicVal_add_eq_left_of_lt {a b : KField d} (ha : a ≠ 0)
    (hlt : pAdicVal hp a < pAdicVal hp b) : a + b ≠ 0 ∧ pAdicVal hp (a + b) = pAdicVal hp a := by
  refine ⟨fun h0 ↦ by rw [eq_neg_of_add_eq_zero_right h0, pAdicVal_neg] at hlt; omega, ?_⟩
  by_cases hb : b = 0; · subst hb; simp
  have hva := ((primeSpectrum hp).valuation (KField d)).ne_zero_iff.mpr ha
  have hvb := ((primeSpectrum hp).valuation (KField d)).ne_zero_iff.mpr hb
  simp only [pAdicVal_def] at hlt ⊢
  rw [Valuation.ord_add_eq_min_of_ord_ne _ hva hvb hlt.ne, min_eq_left hlt.le]

/-- Adding `x` with `x = 0 ∨ 1 ≤ pAdicVal hp x` to `1` yields `pAdicVal hp (1 + x) = 0` and
`1 + x ≠ 0`. -/
theorem pAdicVal_eq_zero_of_one_add {x : KField d} (hx : x = 0 ∨ 1 ≤ pAdicVal hp x) :
    pAdicVal hp (1 + x) = 0 ∧ 1 + x ≠ 0 := by
  rcases hx with rfl | hx; · simp
  have h := pAdicVal_add_eq_left_of_lt hp one_ne_zero (b := x) (by rw [pAdicVal_one]; omega)
  rw [pAdicVal_one] at h; exact ⟨h.2, h.1⟩

/-- Subtracting `x` with `x = 0 ∨ 1 ≤ pAdicVal hp x` from `1` yields `pAdicVal hp (1 - x) = 0`
and `1 - x ≠ 0`. -/
theorem pAdicVal_eq_zero_of_one_sub {x : KField d} (hx : x = 0 ∨ 1 ≤ pAdicVal hp x) :
    pAdicVal hp (1 - x) = 0 ∧ 1 - x ≠ 0 := by
  rw [sub_eq_add_neg]; exact pAdicVal_eq_zero_of_one_add hp
    (hx.elim (fun h ↦ Or.inl (by simp [h])) fun h ↦ Or.inr (by simpa only [pAdicVal_neg] using h))

/-- `0` trivially satisfies the `zero_or_le_pAdicVal` condition at any threshold `m`. -/
theorem zero_or_le_pAdicVal_zero (m : ℤ) : (0 : KField d) = 0 ∨ m ≤ pAdicVal hp 0 := Or.inl rfl

/-- Monotonicity of `x = 0 ∨ m ≤ pAdicVal hp x` in the threshold `m`. -/
theorem zero_or_le_pAdicVal_mono {m n : ℤ} (hmn : n ≤ m) {x : KField d}
    (hx : x = 0 ∨ m ≤ pAdicVal hp x) : x = 0 ∨ n ≤ pAdicVal hp x :=
  hx.imp_right fun h ↦ le_trans hmn h

/-- Closure of `x = 0 ∨ m ≤ pAdicVal hp x` under negation. -/
theorem zero_or_le_pAdicVal_neg {m : ℤ} {x : KField d} (hx : x = 0 ∨ m ≤ pAdicVal hp x) :
    -x = 0 ∨ m ≤ pAdicVal hp (-x) :=
  hx.elim (fun h ↦ Or.inl (by simp [h])) fun h ↦ Or.inr (by simpa only [pAdicVal_neg] using h)

/-- Closure of `x = 0 ∨ m ≤ pAdicVal hp x` under addition. -/
theorem zero_or_le_pAdicVal_add {m : ℤ} {x y : KField d}
    (hx : x = 0 ∨ m ≤ pAdicVal hp x) (hy : y = 0 ∨ m ≤ pAdicVal hp y) :
    x + y = 0 ∨ m ≤ pAdicVal hp (x + y) := by
  by_cases hxy : x + y = 0; · exact Or.inl hxy
  rcases hx with rfl | hx; · simpa using hy
  rcases hy with rfl | hy; · simpa using Or.inr hx
  exact Or.inr ((le_min hx hy).trans (le_pAdicVal_add hp hxy))

/-- Closure of `x = 0 ∨ m ≤ pAdicVal hp x` under subtraction. -/
theorem zero_or_le_pAdicVal_sub {m : ℤ} {x y : KField d}
    (hx : x = 0 ∨ m ≤ pAdicVal hp x) (hy : y = 0 ∨ m ≤ pAdicVal hp y) :
    x - y = 0 ∨ m ≤ pAdicVal hp (x - y) := by
  rw [sub_eq_add_neg]; exact zero_or_le_pAdicVal_add hp hx (zero_or_le_pAdicVal_neg hp hy)

/-- Closure of `x = 0 ∨ m ≤ pAdicVal hp x` under multiplication (thresholds add). -/
theorem zero_or_le_pAdicVal_mul {m n : ℤ} {x y : KField d}
    (hx : x = 0 ∨ m ≤ pAdicVal hp x) (hy : y = 0 ∨ n ≤ pAdicVal hp y) :
    x * y = 0 ∨ m + n ≤ pAdicVal hp (x * y) := by
  by_cases hxy : x * y = 0; · exact Or.inl hxy
  rcases hx with rfl | hx; · exact absurd (zero_mul y) hxy
  rcases hy with rfl | hy; · exact absurd (mul_zero x) hxy
  refine Or.inr ?_
  rw [pAdicVal_mul hp (left_ne_zero_of_mul hxy) (right_ne_zero_of_mul hxy)]; omega

/-- Closure of `x = 0 ∨ m ≤ pAdicVal hp x` under left multiplication by an integer `a : 𝓞 K`. -/
theorem zero_or_le_pAdicVal_mul_ringOfIntegers {m : ℤ} (a : 𝓞 (KField d)) {x : KField d}
    (hx : x = 0 ∨ m ≤ pAdicVal hp x) :
    (a : KField d) * x = 0 ∨ m ≤ pAdicVal hp ((a : KField d) * x) := by
  simpa using zero_or_le_pAdicVal_mul hp (m := 0) (n := m)
    (Or.inr (pAdicVal_nonneg_of_mem_ringOfIntegers hp a)) hx

/-- Closure of `x = 0 ∨ m ≤ pAdicVal hp x` under natural powers. -/
theorem zero_or_le_pAdicVal_pow {m : ℤ} {x : KField d}
    (hx : x = 0 ∨ m ≤ pAdicVal hp x) (k : ℕ) :
    x ^ k = 0 ∨ (k : ℤ) * m ≤ pAdicVal hp (x ^ k) := by
  rcases eq_or_ne k 0 with rfl | hk; · simp
  rcases hx with rfl | hx; · exact Or.inl (zero_pow hk)
  refine Or.inr ?_; rw [pAdicVal_pow]; nlinarith

/-- Closure of `x = 0 ∨ m ≤ pAdicVal hp x` under division by a `p`-unit `u`. -/
theorem zero_or_le_pAdicVal_div_unit {m : ℤ} {x u : KField d}
    (hx : x = 0 ∨ m ≤ pAdicVal hp x) (hu0 : u ≠ 0) (hu : pAdicVal hp u = 0) :
    x / u = 0 ∨ m ≤ pAdicVal hp (x / u) := by
  by_cases hx0 : x = 0; · subst hx0; simp
  refine Or.inr ?_; rw [pAdicVal_div hp hx0 hu0, hu, sub_zero]; exact hx.resolve_left hx0

private lemma pAdicVal_algebraMap_pos_iff_dvd {a : 𝓞 (KField d)} (ha : a ≠ 0) :
    0 < pAdicVal hp (algebraMap (𝓞 (KField d)) (KField d) a) ↔ p ∣ a := by
  have haK : algebraMap (𝓞 (KField d)) (KField d) a ≠ 0 := by
    rw [← RingOfIntegers.coe_eq_algebraMap]; exact RingOfIntegers.coe_eq_zero_iff.not.mpr ha
  have h1 : (1 : ℤ) ≤ pAdicVal hp (algebraMap (𝓞 (KField d)) (KField d) a) ↔ p ∣ a := by
    rw [← valuation_le_exp_neg_iff_le_pAdicVal hp haK 1,
      HeightOneSpectrum.valuation_of_algebraMap, ← Nat.cast_one (R := ℤ),
      HeightOneSpectrum.intValuation_le_pow_iff_mem, primeSpectrum_asIdeal, pow_one,
      Ideal.mem_span_singleton]
  have hge := pAdicVal_algebraMap_nonneg hp a
  exact ⟨fun h ↦ h1.mp (by omega), fun h ↦ by have := h1.mpr h; omega⟩

/-- A prime `p` divides the reduced denominator of `x : KField d` iff `pAdicVal hp x < 0`. -/
theorem prime_dvd_den_iff_pAdicVal_lt_zero [UniqueFactorizationMonoid (𝓞 (KField d))]
    (x : KField d) :
    p ∣ (IsFractionRing.den (𝓞 (KField d)) x : 𝓞 (KField d)) ↔ pAdicVal hp x < 0 := by
  let nx := IsFractionRing.num (𝓞 (KField d)) x
  let dx : 𝓞 (KField d) := (IsFractionRing.den (𝓞 (KField d)) x : 𝓞 (KField d))
  have hdx0 : dx ≠ 0 := nonZeroDivisors.coe_ne_zero _
  by_cases hx : x = 0
  · subst hx; simp only [pAdicVal_zero, lt_self_iff_false, iff_false]
    exact fun hd ↦ hp.not_isUnit (isUnit_of_dvd_unit hd IsFractionRing.isUnit_den_zero)
  · let f := algebraMap (𝓞 (KField d)) (KField d)
    have hnx0 : nx ≠ 0 := (IsFractionRing.num_eq_zero x).not.mpr hx
    have hcoe : ∀ r : 𝓞 (KField d), r ≠ 0 → f r ≠ 0 := fun r hr ↦ by
      dsimp [f]; rw [← RingOfIntegers.coe_eq_algebraMap]
      exact RingOfIntegers.coe_eq_zero_iff.not.mpr hr
    have hval : pAdicVal hp x = pAdicVal hp (f nx) - pAdicVal hp (f dx) := by
      conv_lhs => rw [← IsFractionRing.mk'_num_den' (𝓞 (KField d)) x]
      exact pAdicVal_div hp (hcoe nx hnx0) (hcoe dx hdx0)
    have hnx_ge := pAdicVal_algebraMap_nonneg hp nx
    have hdx_ge := pAdicVal_algebraMap_nonneg hp dx
    dsimp only [f] at hval; rw [hval]
    refine ⟨fun hpdx ↦ ?_, fun hlt ↦ (pAdicVal_algebraMap_pos_iff_dvd hp hdx0).mp (by omega)⟩
    have hpos := (pAdicVal_algebraMap_pos_iff_dvd hp hnx0).not.mpr fun hd ↦
      hp.not_isUnit (IsFractionRing.num_den_reduced (𝓞 (KField d)) x hd hpdx)
    have hdx_pos := (pAdicVal_algebraMap_pos_iff_dvd hp hdx0).mpr hpdx
    omega

end PAdicValHelpers

/-! ### 2. Denominator Symmetry and `(2q, 3q)` Pole Orders (Lemmas 1 & 7) -/

section DenominatorSymmetry

private lemma pAdicVal_pole_relation {d : ℕ} [NeZero d] {A B : 𝓞 (KField d)}
    {p : 𝓞 (KField d)} (hp : Prime p) {x y : KField d}
    (h : (shortCurve (A : KField d) (B : KField d)).toAffine.Equation x y)
    (hx : pAdicVal hp x < 0) :
    2 * pAdicVal hp y = 3 * pAdicVal hp x := by
  have heq : y ^ 2 = x ^ 3 + ((A : KField d) * x + (B : KField d)) := by
    have h' := (shortCurve_equation_iff (A : KField d) (B : KField d) x y).mp h
    linear_combination h'
  have hx0 : x ≠ 0 := fun h0 ↦ by subst h0; simp at hx
  have hx30 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx0
  have hAxB : (A : KField d) * x + (B : KField d) = 0 ∨
      pAdicVal hp x ≤ pAdicVal hp ((A : KField d) * x + (B : KField d)) :=
    zero_or_le_pAdicVal_add hp
      (zero_or_le_pAdicVal_mul_ringOfIntegers hp A (Or.inr (le_refl (pAdicVal hp x))))
      (Or.inr (le_trans hx.le (pAdicVal_nonneg_of_mem_ringOfIntegers hp B)))
  have hy2 : pAdicVal hp (y ^ 2) = 3 * pAdicVal hp x := by
    rw [heq]
    rcases hAxB with h0 | hle
    · rw [h0, add_zero, pAdicVal_pow]; simp only [Nat.cast_ofNat]
    · have hlt : pAdicVal hp (x ^ 3) < pAdicVal hp ((A : KField d) * x + (B : KField d)) := by
        rw [pAdicVal_pow]; push_cast; omega
      rw [(pAdicVal_add_eq_left_of_lt hp hx30 hlt).2, pAdicVal_pow]; simp only [Nat.cast_ofNat]
  rw [pAdicVal_pow] at hy2; push_cast at hy2; omega

private lemma pAdicVal_algebraMap_eq_multiplicity {d : ℕ} [NeZero d]
    {p : 𝓞 (KField d)} (hp : Prime p) {a : 𝓞 (KField d)} (ha : a ≠ 0) :
    pAdicVal hp (algebraMap (𝓞 (KField d)) (KField d) a) = (multiplicity p a : ℤ) := by
  have haK : algebraMap (𝓞 (KField d)) (KField d) a ≠ 0 := by
    rw [← RingOfIntegers.coe_eq_algebraMap]; exact RingOfIntegers.coe_eq_zero_iff.not.mpr ha
  have hdvd : ∀ n : ℕ, (n : ℤ) ≤ pAdicVal hp (algebraMap (𝓞 (KField d)) (KField d) a) ↔
      p ^ n ∣ a := fun n ↦ by
    rw [← valuation_le_exp_neg_iff_le_pAdicVal hp haK n,
      HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_le_pow_iff_mem, primeSpectrum_asIdeal,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hge := pAdicVal_algebraMap_nonneg hp a
  set k := (pAdicVal hp (algebraMap (𝓞 (KField d)) (KField d) a)).toNat
  have hk_eq : (k : ℤ) = pAdicVal hp (algebraMap (𝓞 (KField d)) (KField d) a) :=
    Int.toNat_of_nonneg hge
  have hm : multiplicity p a = k :=
    multiplicity_eq_of_dvd_of_not_dvd ((hdvd k).mp hk_eq.le)
      (fun hsucc ↦ by have := (hdvd (k + 1)).mpr hsucc; push_cast at this; omega)
  rw [hm, hk_eq]

private lemma multiplicity_den_eq_neg_pAdicVal {d : ℕ} [NeZero d]
    {p : 𝓞 (KField d)} (hp : Prime p) [UniqueFactorizationMonoid (𝓞 (KField d))]
    {z : KField d} (hz : pAdicVal hp z < 0) :
    (multiplicity p (IsFractionRing.den (𝓞 (KField d)) z : 𝓞 (KField d)) : ℤ) =
      -pAdicVal hp z := by
  have hz0 : z ≠ 0 := fun h0 ↦ by subst h0; simp at hz
  let nz := IsFractionRing.num (𝓞 (KField d)) z
  let dz : 𝓞 (KField d) := (IsFractionRing.den (𝓞 (KField d)) z : 𝓞 (KField d))
  have hdz0 : dz ≠ 0 := nonZeroDivisors.coe_ne_zero _
  have hnz0 : nz ≠ 0 := (IsFractionRing.num_eq_zero z).not.mpr hz0
  have hpdz : p ∣ dz := (prime_dvd_den_iff_pAdicVal_lt_zero hp z).mpr hz
  have hcoe : ∀ r : 𝓞 (KField d), r ≠ 0 → algebraMap (𝓞 (KField d)) (KField d) r ≠ 0 :=
    fun r hr ↦ by
      rw [← RingOfIntegers.coe_eq_algebraMap]; exact RingOfIntegers.coe_eq_zero_iff.not.mpr hr
  have hval : pAdicVal hp z =
      pAdicVal hp (algebraMap (𝓞 (KField d)) (KField d) nz) -
        pAdicVal hp (algebraMap (𝓞 (KField d)) (KField d) dz) := by
    conv_lhs => rw [← IsFractionRing.mk'_num_den' (𝓞 (KField d)) z]
    exact pAdicVal_div hp (hcoe nz hnz0) (hcoe dz hdz0)
  have hnz_ge := pAdicVal_algebraMap_nonneg hp nz
  have hnz_not_pos := (pAdicVal_algebraMap_pos_iff_dvd hp hnz0).not.mpr fun hd ↦
    hp.not_isUnit (IsFractionRing.num_den_reduced (𝓞 (KField d)) z hd hpdz)
  have hdz_eq := pAdicVal_algebraMap_eq_multiplicity hp hdz0
  change (multiplicity p dz : ℤ) = -pAdicVal hp z
  omega

/-- For an affine point `(x, y)` on `y² = x³ + A x + B` with `A, B ∈ 𝓞 K`,
`0 ≤ pAdicVal hp x ↔ 0 ≤ pAdicVal hp y`. -/
theorem pAdicVal_x_nonneg_iff_y {d : ℕ} [NeZero d] {A B : 𝓞 (KField d)}
    {p : 𝓞 (KField d)} (hp : Prime p) {x y : KField d}
    (h : (shortCurve (A : KField d) (B : KField d)).toAffine.Equation x y) :
    0 ≤ pAdicVal hp x ↔ 0 ≤ pAdicVal hp y := by
  refine ⟨fun hx ↦ ?_, fun hy ↦ by_contra fun hx ↦ by
    have := pAdicVal_pole_relation hp h (not_le.mp hx); omega⟩
  have heq : y ^ 2 = x ^ 3 + (A : KField d) * x + (B : KField d) :=
    (shortCurve_equation_iff (A : KField d) (B : KField d) x y).mp h
  have hx3 : x ^ 3 = 0 ∨ 0 ≤ pAdicVal hp (x ^ 3) := by
    simpa only [mul_zero] using zero_or_le_pAdicVal_pow hp (Or.inr hx) 3
  have hy2 := zero_or_le_pAdicVal_add hp
    (zero_or_le_pAdicVal_add hp hx3 (zero_or_le_pAdicVal_mul_ringOfIntegers hp A (Or.inr hx)))
    (Or.inr (pAdicVal_nonneg_of_mem_ringOfIntegers hp B))
  rw [← heq] at hy2
  rcases hy2 with h0 | hle
  · rw [eq_zero_of_pow_eq_zero h0, pAdicVal_zero]
  · rw [pAdicVal_pow] at hle; push_cast at hle; omega

/-- For an affine point `(x, y)` on `y² = x³ + A x + B` with `A, B ∈ 𝓞 K`,
`pAdicVal hp x < 0 ↔ pAdicVal hp y < 0`. -/
theorem pAdicVal_x_lt_zero_iff_y {d : ℕ} [NeZero d] {A B : 𝓞 (KField d)}
    {p : 𝓞 (KField d)} (hp : Prime p) {x y : KField d}
    (h : (shortCurve (A : KField d) (B : KField d)).toAffine.Equation x y) :
    pAdicVal hp x < 0 ↔ pAdicVal hp y < 0 := by
  simp only [← not_le, pAdicVal_x_nonneg_iff_y hp h]

/-- If `pAdicVal hp x < 0` on `y² = x³ + A x + B` (`A, B ∈ 𝓞 K`), then there exists `q : ℕ`
with `0 < q`, `pAdicVal hp x = -2q`, and `pAdicVal hp y = -3q`. -/
theorem exists_pole_order_pAdicVal {d : ℕ} [NeZero d] {A B : 𝓞 (KField d)}
    {p : 𝓞 (KField d)} (hp : Prime p) {x y : KField d}
    (h : (shortCurve (A : KField d) (B : KField d)).toAffine.Equation x y)
    (hx : pAdicVal hp x < 0) :
    ∃ q : ℕ, 0 < q ∧ pAdicVal hp x = -2 * (q : ℤ) ∧ pAdicVal hp y = -3 * (q : ℤ) := by
  have hrel := pAdicVal_pole_relation hp h hx
  exact ⟨(pAdicVal hp x - pAdicVal hp y).toNat, by omega, by omega, by omega⟩

/-- For `A, B ∈ 𝓞 (KField d)`, a prime `p` divides `den(x)` if and only if it divides `den(y)`. -/
theorem prime_dvd_den_x_iff_dvd_den_y {d : ℕ} [NeZero d] {A B : 𝓞 (KField d)}
    {x y : KField d} (h : (shortCurve (A : KField d) (B : KField d)).toAffine.Equation x y)
    {p : 𝓞 (KField d)} (hp : Prime p) [UniqueFactorizationMonoid (𝓞 (KField d))] :
    p ∣ (IsFractionRing.den (𝓞 (KField d)) x : 𝓞 (KField d)) ↔
      p ∣ (IsFractionRing.den (𝓞 (KField d)) y : 𝓞 (KField d)) := by
  rw [prime_dvd_den_iff_pAdicVal_lt_zero hp, prime_dvd_den_iff_pAdicVal_lt_zero hp,
    pAdicVal_x_lt_zero_iff_y hp h]

/-- Ideal-membership form: `den(x) ∈ ⟨p⟩` if and only if `den(y) ∈ ⟨p⟩`. -/
theorem den_x_mem_span_iff_den_y_mem_span {d : ℕ} [NeZero d] {A B : 𝓞 (KField d)}
    {x y : KField d} (h : (shortCurve (A : KField d) (B : KField d)).toAffine.Equation x y)
    {p : 𝓞 (KField d)} (hp : Prime p) [UniqueFactorizationMonoid (𝓞 (KField d))] :
    (IsFractionRing.den (𝓞 (KField d)) x : 𝓞 (KField d)) ∈ Ideal.span {p} ↔
      (IsFractionRing.den (𝓞 (KField d)) y : 𝓞 (KField d)) ∈ Ideal.span {p} := by
  simp only [Ideal.mem_span_singleton]; exact prime_dvd_den_x_iff_dvd_den_y h hp

/-- Exact multiplicity relation `3 * v_p(den x) = 2 * v_p(den y)` for `A, B ∈ 𝓞 (KField d)`. -/
theorem three_mul_multiplicity_den_x_eq_two_mul_multiplicity_den_y {d : ℕ} [NeZero d]
    {A B : 𝓞 (KField d)} {x y : KField d}
    (h : (shortCurve (A : KField d) (B : KField d)).toAffine.Equation x y)
    {p : 𝓞 (KField d)} (hp : Prime p) [UniqueFactorizationMonoid (𝓞 (KField d))] :
    3 * multiplicity p (IsFractionRing.den (𝓞 (KField d)) x : 𝓞 (KField d)) =
      2 * multiplicity p (IsFractionRing.den (𝓞 (KField d)) y : 𝓞 (KField d)) := by
  by_cases hx : pAdicVal hp x < 0
  · have hy : pAdicVal hp y < 0 := (pAdicVal_x_lt_zero_iff_y hp h).mp hx
    have hrel := pAdicVal_pole_relation hp h hx
    have hmx := multiplicity_den_eq_neg_pAdicVal hp hx
    have hmy := multiplicity_den_eq_neg_pAdicVal hp hy
    omega
  · have hnx : ¬ p ∣ (IsFractionRing.den (𝓞 (KField d)) x : 𝓞 (KField d)) :=
      (prime_dvd_den_iff_pAdicVal_lt_zero hp x).not.mpr hx
    have hny : ¬ p ∣ (IsFractionRing.den (𝓞 (KField d)) y : 𝓞 (KField d)) :=
      (prime_dvd_den_iff_pAdicVal_lt_zero hp y).not.mpr (mt (pAdicVal_x_lt_zero_iff_y hp h).mpr hx)
    simp only [multiplicity_eq_zero_of_not_dvd hnx, multiplicity_eq_zero_of_not_dvd hny, mul_zero]

/-- Existence of a common factor `q : ℕ` with `v_p(den x) = 2q` and `v_p(den y) = 3q`. -/
theorem exists_q_multiplicity_den_eq {d : ℕ} [NeZero d] {A B : 𝓞 (KField d)}
    {x y : KField d} (h : (shortCurve (A : KField d) (B : KField d)).toAffine.Equation x y)
    {p : 𝓞 (KField d)} (hp : Prime p) [UniqueFactorizationMonoid (𝓞 (KField d))] :
    ∃ q : ℕ,
      multiplicity p (IsFractionRing.den (𝓞 (KField d)) x : 𝓞 (KField d)) = 2 * q ∧
      multiplicity p (IsFractionRing.den (𝓞 (KField d)) y : 𝓞 (KField d)) = 3 * q := by
  have hm := three_mul_multiplicity_den_x_eq_two_mul_multiplicity_den_y h hp
  exact ⟨multiplicity p (IsFractionRing.den (𝓞 (KField d)) y : 𝓞 (KField d)) -
    multiplicity p (IsFractionRing.den (𝓞 (KField d)) x : 𝓞 (KField d)), by omega, by omega⟩

end DenominatorSymmetry

/-! ### 3. Order-Two Torsion Coordinates (Lemmas 2 & 8) -/

section OrderTwoTorsion

/-- A nonzero element `P` of an additive commutative group has order `2` if and only if
`(2 : ℤ) • P = 0`. -/
theorem addOrderOf_eq_two_iff_two_zsmul_eq_zero {G : Type*} [AddCommGroup G]
    {P : G} (hP : P ≠ 0) : addOrderOf P = 2 ↔ (2 : ℤ) • P = 0 := by
  refine ⟨fun hord ↦ by simpa only [two_nsmul, two_zsmul] using
      (hord ▸ addOrderOf_nsmul_eq_zero P : (2 : ℕ) • P = 0), fun h2 ↦ ?_⟩
  have h2n : (2 : ℕ) • P = 0 := by simpa only [two_nsmul, two_zsmul] using h2
  rcases (Nat.dvd_prime Nat.prime_two).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2n) with
    h1 | h2'
  · exact absurd (by simpa [h1] using addOrderOf_nsmul_eq_zero P) hP
  · exact h2'

/-- Any order-`2` point `(x, y)` on `y² = x³ + Ax + B` (`A, B ∈ 𝓞 K`) over `K = ℚ(√(-d))`
(`d ∈ TauCeti.heegnerNumbers`) satisfies `y = 0` and `x ∈ 𝓞 K`. -/
theorem order_two_torsion_coords {d : ℕ} [NeZero d] (hd : d ∈ TauCeti.heegnerNumbers)
    {A B : 𝓞 (KField d)} {x y : KField d}
    {hns : (shortCurve (A : KField d) (B : KField d)).toAffine.Nonsingular x y}
    (h2 : (2 : ℤ) • Affine.Point.some x y hns = 0) :
    y = 0 ∧ x ∈ (algebraMap (𝓞 (KField d)) (KField d)).range := by
  have hy : y = 0 := by
    have hneg := eq_neg_of_add_eq_zero_left (by simpa only [two_zsmul] using h2)
    rw [Affine.Point.neg_some, Affine.Point.some.injEq] at hneg
    simp only [Affine.negY, shortCurve_a₁, shortCurve_a₃, zero_mul, sub_zero] at hneg
    exact (mul_eq_zero.mp (by linear_combination hneg.2 : (2 : KField d) * y = 0)).resolve_left
      two_ne_zero
  refine ⟨hy, ?_⟩
  have hx3 : x ^ 3 + (A : KField d) * x + (B : KField d) = 0 := by
    have heq := (shortCurve_equation_iff (A : KField d) (B : KField d) x y).mp hns.left
    rw [hy] at heq; linear_combination -heq
  have : IsPrincipalIdealRing (𝓞 (KField d)) := isPrincipalIdealRing_ringOfIntegers hd
  obtain ⟨a, b, hrel, hx_mk⟩ := IsFractionRing.exists_reduced_fraction (𝓞 (KField d)) x
  let b₀ : 𝓞 (KField d) := b; let f := algebraMap (𝓞 (KField d)) (KField d)
  have hx_div : f a / f b₀ = x := by rw [← hx_mk, IsFractionRing.mk'_eq_div]
  have hb0 : f b₀ ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := KField d) b.2
  have hclearedK : f (a ^ 3 + A * a * b₀ ^ 2 + B * b₀ ^ 3) = 0 := by
    simp only [f, map_add, map_mul, map_pow, ← RingOfIntegers.coe_eq_algebraMap]
    rw [← hx_div] at hx3; field_simp at hx3; linear_combination hx3
  have hcleared := IsFractionRing.injective (𝓞 (KField d)) (KField d)
    (hclearedK.trans (map_zero _).symm)
  have ha3_mem : a ^ 3 ∈ Ideal.span {b₀} := Ideal.mem_span_singleton.mpr
    ⟨-(A * a * b₀ + B * b₀ ^ 2), by linear_combination hcleared⟩
  have hspan_top : Ideal.span {a, b₀} = ⊤ := by
    set I := Ideal.span {a, b₀}; set c := Submodule.IsPrincipal.generator I
    have hIc : I = Ideal.span {c} := (Submodule.IsPrincipal.span_singleton_generator I).symm
    have hca : c ∣ a := Ideal.mem_span_singleton.mp (hIc ▸ Ideal.subset_span (by simp))
    have hcb : c ∣ b₀ := Ideal.mem_span_singleton.mp (hIc ▸ Ideal.subset_span (by simp))
    exact hIc.trans (Ideal.span_singleton_eq_top.mpr (hrel hca hcb))
  have hone_mem_cube : (1 : 𝓞 (KField d)) ∈ Ideal.span {a ^ 3, b₀} := by
    have h1 : (1 : 𝓞 (KField d)) ∈ Ideal.span {a, b₀} := hspan_top ▸ Submodule.mem_top
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp h1
    rw [Ideal.mem_span_pair]
    refine ⟨u ^ 3, 3 * u ^ 2 * a ^ 2 * v + 3 * u * a * v ^ 2 * b₀ + v ^ 3 * b₀ ^ 2, ?_⟩
    linear_combination ((u * a + v * b₀) ^ 2 + (u * a + v * b₀) + 1) * huv
  have hspan_b : Ideal.span {a ^ 3, b₀} ≤ Ideal.span {b₀} := Ideal.span_le.mpr fun z hz ↦ by
    rcases hz with rfl | rfl; exacts [ha3_mem, Ideal.subset_span (Set.mem_singleton b₀)]
  have hb_unit : IsUnit b₀ :=
    Ideal.span_singleton_eq_top.mp ((Ideal.eq_top_iff_one _).mpr (hspan_b hone_mem_cube))
  refine ⟨a * ((hb_unit.unit⁻¹ : (𝓞 (KField d))ˣ) : 𝓞 (KField d)), ?_⟩
  rw [← hx_div, map_mul, eq_div_iff hb0]
  have hinv : f b₀ * f ((hb_unit.unit⁻¹ : (𝓞 (KField d))ˣ) : 𝓞 (KField d)) = 1 := by
    rw [← map_mul, hb_unit.mul_val_inv, map_one]
  linear_combination f a * hinv

/-- Order-`2` torsion coordinate integrality phrased with `addOrderOf P = 2`. -/
theorem order_two_torsion_coords_of_addOrderOf {d : ℕ} [NeZero d]
    (hd : d ∈ TauCeti.heegnerNumbers) {A B : 𝓞 (KField d)} {x y : KField d}
    {hns : (shortCurve (A : KField d) (B : KField d)).toAffine.Nonsingular x y}
    (hord : addOrderOf (Affine.Point.some x y hns) = 2) :
    y = 0 ∧ x ∈ (algebraMap (𝓞 (KField d)) (KField d)).range :=
  order_two_torsion_coords hd
    ((addOrderOf_eq_two_iff_two_zsmul_eq_zero (Affine.Point.some_ne_zero hns)).mp hord)

end OrderTwoTorsion

/-! ### 4. Filtration Membership in `E'` Coordinates (Lemmas 3 & 9) -/

section FiltrationMembership

/-- For `r ≥ 1` and a finite point `P = (x, y)` with `y ≠ 0` and `(t, s) = φ(P)`:
`P ∈ E_r ↔ 3r ≤ g_p(s)`, and `3r ≤ g_p(s) → t = 0 ∨ r ≤ g_p(t)`. -/
theorem mem_filtrationE_iff_pAdicVal_s_and_t {d : ℕ} [NeZero d] {A B : 𝓞 (KField d)}
    {p : 𝓞 (KField d)} (hp : Prime p) {r : ℕ} (hr : 1 ≤ r)
    {x y : KField d} {hns : (shortCurve (A : KField d) (B : KField d)).toAffine.Nonsingular x y}
    (hy : y ≠ 0) :
    let t := (phi (Affine.Point.some x y hns)).1
    let s := (phi (Affine.Point.some x y hns)).2
    (Affine.Point.some x y hns ∈ filtrationE A B hp r ↔ 3 * (r : ℤ) ≤ pAdicVal hp s) ∧
      (3 * (r : ℤ) ≤ pAdicVal hp s → t = 0 ∨ (r : ℤ) ≤ pAdicVal hp t) := by
  intro t s
  have hs_val : pAdicVal hp s = -pAdicVal hp y := by
    dsimp [s]; rw [phi_some_eq, one_div, pAdicVal_inv]
  have hpole : 3 * (r : ℤ) ≤ pAdicVal hp s → ∃ q : ℕ, r ≤ q ∧ x ≠ 0 ∧
      pAdicVal hp x = -2 * (q : ℤ) ∧ pAdicVal hp y = -3 * (q : ℤ) := by
    intro hs_ge; rw [hs_val] at hs_ge
    obtain ⟨q, -, hxq, hyq⟩ := exists_pole_order_pAdicVal hp hns.left
      ((pAdicVal_x_lt_zero_iff_y hp hns.left).mpr (by omega))
    exact ⟨q, by omega, fun h0 ↦ by subst h0; simp at hxq; omega, hxq, hyq⟩
  refine ⟨⟨fun hP ↦ ?_, fun hs_ge ↦ ?_⟩, fun hs_ge ↦ ?_⟩
  · rw [mem_filtrationE_iff] at hP
    rcases hP with h0 | ⟨_, y', _, hsome, -, -, -, _⟩
    · exact absurd h0 (Affine.Point.some_ne_zero hns)
    · rw [Affine.Point.some.injEq] at hsome; rcases hsome with ⟨-, rfl⟩; rw [hs_val]; omega
  · obtain ⟨q, hqr, hx0, hxq, hyq⟩ := hpole hs_ge
    rw [mem_filtrationE_iff]
    exact Or.inr ⟨x, y, hns, rfl, hx0, hy, by rw [hxq]; omega, by rw [hyq]; omega⟩
  · obtain ⟨q, hqr, hx0, hxq, hyq⟩ := hpole hs_ge
    refine Or.inr ?_; dsimp [t]; rw [phi_some_eq, pAdicVal_div hp hx0 hy, hxq, hyq]; omega

/-- For any `P ∈ E_r`, `(t, s) = φ(P)` satisfies `t = 0 ∨ r ≤ g_p(t)` and
`s = 0 ∨ 3r ≤ g_p(s)`. -/
theorem phi_mem_pAdicVal_of_mem_filtrationE {d : ℕ} [NeZero d] {A B : 𝓞 (KField d)}
    {p : 𝓞 (KField d)} (hp : Prime p) {r : ℕ}
    {P : (shortCurve (A : KField d) (B : KField d)).toAffine.Point}
    (hP : P ∈ filtrationE A B hp r) :
    ((phi P).1 = 0 ∨ (r : ℤ) ≤ pAdicVal hp (phi P).1) ∧
      ((phi P).2 = 0 ∨ 3 * (r : ℤ) ≤ pAdicVal hp (phi P).2) := by
  rw [mem_filtrationE_iff] at hP
  rcases hP with rfl | ⟨x, y, hns, rfl, hx0, hy0, hx, hy⟩; · simp
  rw [phi_some_eq]; refine ⟨Or.inr ?_, Or.inr (by rw [one_div, pAdicVal_inv]; omega)⟩
  rw [pAdicVal_div hp hx0 hy0]
  by_cases hxlt : pAdicVal hp x < 0
  · obtain ⟨q, _, hxq, hyq⟩ := exists_pole_order_pAdicVal hp hns.left hxlt; omega
  · have hyge := (pAdicVal_x_nonneg_iff_y hp hns.left).mp (not_lt.mp hxlt); omega

/-- Every point `P ∈ E_r` maps under `φ` into `E'`. -/
theorem phi_mem_transformedCurve_of_mem_filtrationE {d : ℕ} [NeZero d] {A B : 𝓞 (KField d)}
    {p : 𝓞 (KField d)} (hp : Prime p) {r : ℕ}
    {P : (shortCurve (A : KField d) (B : KField d)).toAffine.Point}
    (hP : P ∈ filtrationE A B hp r) :
    OnTransformedCurve (A : KField d) (B : KField d) (phi P).1 (phi P).2 := by
  rw [mem_filtrationE_iff] at hP
  rcases hP with rfl | ⟨x, y, hns, rfl, -, hy0, -, -⟩
  · exact phi_mem_transformedCurve 0 (Or.inl rfl)
  · exact phi_mem_transformedCurve _ (Or.inr ⟨x, y, hns, rfl, hy0⟩)

end FiltrationMembership

/-! ### 5. Vertical Lines on `E'` and Non-Vanishing Tangent Denominator (Lemmas 4 & 10) -/

section VerticalLines

private lemma transformedCurve_denom_sub_mem_pAdicVal {d : ℕ} [NeZero d] (A B : 𝓞 (KField d))
    {p : 𝓞 (KField d)} (hp : Prime p) {t s₁ s₂ : KField d}
    (ht : t = 0 ∨ 1 ≤ pAdicVal hp t) (hs₁ : s₁ = 0 ∨ 1 ≤ pAdicVal hp s₁)
    (hs₂ : s₂ = 0 ∨ 1 ≤ pAdicVal hp s₂) :
    (A : KField d) * (s₁ + s₂) * t + (B : KField d) * (s₂ ^ 2 + s₁ * s₂ + s₁ ^ 2) = 0 ∨
      1 ≤ pAdicVal hp ((A : KField d) * (s₁ + s₂) * t +
        (B : KField d) * (s₂ ^ 2 + s₁ * s₂ + s₁ ^ 2)) := by
  have hterm1 := zero_or_le_pAdicVal_mono hp (m := 2) (n := 1) (by omega)
    (zero_or_le_pAdicVal_mul_ringOfIntegers hp A
      (zero_or_le_pAdicVal_mul hp (zero_or_le_pAdicVal_add hp hs₁ hs₂) ht))
  have hsq : ∀ {z : KField d}, (z = 0 ∨ 1 ≤ pAdicVal hp z) →
      z ^ 2 = 0 ∨ 2 ≤ pAdicVal hp (z ^ 2) := fun hz ↦ by
    simpa using zero_or_le_pAdicVal_pow hp hz 2
  have hterm2 := zero_or_le_pAdicVal_mono hp (m := 2) (n := 1) (by omega)
    (zero_or_le_pAdicVal_mul_ringOfIntegers hp B (zero_or_le_pAdicVal_add hp
      (zero_or_le_pAdicVal_add hp (hsq hs₂) (zero_or_le_pAdicVal_mul hp hs₁ hs₂)) (hsq hs₁)))
  simpa only [mul_assoc] using zero_or_le_pAdicVal_add hp hterm1 hterm2

/-- Inductive `p`-adic congruence step for two intersections `(k, s₁)` and `(k, s₂)` of `t = k`
with `E'` satisfying `k, s₁, s₂ ∈ p R_p`: `p^n ∣ s₁ - s₂` for all `n : ℕ`. -/
theorem transformedCurve_vertical_cong_pow {d : ℕ} [NeZero d] {A B : 𝓞 (KField d)}
    {p : 𝓞 (KField d)} (hp : Prime p) {k s₁ s₂ : KField d}
    (h1 : OnTransformedCurve (A : KField d) (B : KField d) k s₁)
    (h2 : OnTransformedCurve (A : KField d) (B : KField d) k s₂)
    (hk : k = 0 ∨ 1 ≤ pAdicVal hp k)
    (hs₁ : s₁ = 0 ∨ 1 ≤ pAdicVal hp s₁) (hs₂ : s₂ = 0 ∨ 1 ≤ pAdicVal hp s₂) :
    ∀ n : ℕ, s₁ - s₂ = 0 ∨ (n : ℤ) ≤ pAdicVal hp (s₁ - s₂) := by
  rw [onTransformedCurve_iff] at h1 h2
  set M := (A : KField d) * (s₁ + s₂) * k + (B : KField d) * (s₂ ^ 2 + s₁ * s₂ + s₁ ^ 2)
  have hdiff : s₁ - s₂ = (s₁ - s₂) * M := by dsimp [M]; linear_combination h1 - h2
  have hM := transformedCurve_denom_sub_mem_pAdicVal A B hp hk hs₁ hs₂
  intro n; induction n with
  | zero => exact zero_or_le_pAdicVal_mono hp (by omega) (zero_or_le_pAdicVal_sub hp hs₁ hs₂)
  | succ n ih =>
    have hstep := zero_or_le_pAdicVal_mul hp ih hM
    rw [← hdiff] at hstep; simpa only [Nat.cast_succ] using hstep

/-- Uniqueness on vertical lines: any vertical line `t = k` with `k ∈ p R_p` intersects `E'` in
at most one point `(k, s)` with `s ∈ p R_p`. -/
theorem transformedCurve_vertical_unique {d : ℕ} [NeZero d] {A B : 𝓞 (KField d)}
    {p : 𝓞 (KField d)} (hp : Prime p) {k s₁ s₂ : KField d}
    (h1 : OnTransformedCurve (A : KField d) (B : KField d) k s₁)
    (h2 : OnTransformedCurve (A : KField d) (B : KField d) k s₂)
    (hk : k = 0 ∨ 1 ≤ pAdicVal hp k)
    (hs₁ : s₁ = 0 ∨ 1 ≤ pAdicVal hp s₁) (hs₂ : s₂ = 0 ∨ 1 ≤ pAdicVal hp s₂) : s₁ = s₂ := by
  rcases transformedCurve_vertical_cong_pow hp h1 h2 hk hs₁ hs₂
      ((pAdicVal hp (s₁ - s₂)).natAbs + 1) with h0 | hle
  · exact sub_eq_zero.mp h0
  · omega

/-- For `t, s ∈ p R_p`, the tangent-line denominator `1 - 2 A s t - 3 B s²` is nonzero and has
`p`-adic valuation `0`. -/
theorem transformedCurve_tangent_denom_pAdicVal_eq_zero {d : ℕ} [NeZero d]
    {A B : 𝓞 (KField d)} {p : 𝓞 (KField d)} (hp : Prime p) {t s : KField d}
    (ht : t = 0 ∨ 1 ≤ pAdicVal hp t) (hs : s = 0 ∨ 1 ≤ pAdicVal hp s) :
    pAdicVal hp (1 - 2 * (A : KField d) * s * t - 3 * (B : KField d) * s ^ 2) = 0 ∧
      1 - 2 * (A : KField d) * s * t - 3 * (B : KField d) * s ^ 2 ≠ 0 := by
  rw [show 1 - 2 * (A : KField d) * s * t - 3 * (B : KField d) * s ^ 2 =
      1 - ((A : KField d) * (s + s) * t + (B : KField d) * (s ^ 2 + s * s + s ^ 2)) by ring]
  exact pAdicVal_eq_zero_of_one_sub hp (transformedCurve_denom_sub_mem_pAdicVal A B hp ht hs hs)

end VerticalLines

/-! ### 6. Secant and Tangent Slopes on `E'` (Lemmas 5 & 11, Counterexamples and Repairs) -/

section SecantAndTangent

private lemma shortCurve_delta_eq {F : Type*} [CommRing F] (A B : F) :
    (shortCurve A B).Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, shortCurve_a₁, shortCurve_a₂,
    shortCurve_a₃, shortCurve_a₄, shortCurve_a₆]; ring

/-- Counterexample refuting the missing-`+` literal typo in the secant-slope numerator:
on `y² = x³ + x - 1` over `ℚ(i)`, `(1, 1)` and `(2/3, 1/3)` on `E'` satisfy `t₁ ≠ t₂` and have
nonzero denominator, yet `(s₂ - s₁) / (t₂ - t₁) = 2 ≠ 19/15`. -/
theorem lemma5_literal_typo_counterexample :
    ∃ (A B : 𝓞 (KField 1)),
      (shortCurve (A : KField 1) (B : KField 1)).IsElliptic ∧
      ∃ (t₁ s₁ t₂ s₂ : KField 1),
        OnTransformedCurve (A : KField 1) (B : KField 1) t₁ s₁ ∧
        OnTransformedCurve (A : KField 1) (B : KField 1) t₂ s₂ ∧ t₁ ≠ t₂ ∧
        1 - (A : KField 1) * (s₁ + s₂) * t₁ -
          (B : KField 1) * (s₂ ^ 2 + s₁ * s₂ + s₁ ^ 2) ≠ 0 ∧
        (s₂ - s₁) / (t₂ - t₁) ≠ (t₂ ^ 2 * t₁ * t₂ + t₁ ^ 2 + (A : KField 1) * s₂ ^ 2) /
          (1 - (A : KField 1) * (s₁ + s₂) * t₁ -
            (B : KField 1) * (s₂ ^ 2 + s₁ * s₂ + s₁ ^ 2)) := by
  refine ⟨1, -1, ?_, 1, 1, 2 / 3, 1 / 3, by rw [onTransformedCurve_iff]; norm_num,
    by rw [onTransformedCurve_iff]; norm_num, by norm_num, by norm_num, by norm_num⟩
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, shortCurve_delta_eq]; norm_num

/-- Counterexample refuting the unconditional secant-slope claim outside `p R_p`:
on `y² = x³ - x + 1` over `ℚ(i)`, the distinct points `(0, 0)` and `(1, 1)` on `E'` lie on the
non-vertical line `s = t` (`α = 1, β = 0`) with `t₁ ≠ t₂`, yet have vanishing denominator
`1 - A (s₁ + s₂) t₁ - B (s₂² + s₁ s₂ + s₁²) = 0`. -/
theorem lemma5_vanishing_denom_counterexample :
    ∃ (A B : 𝓞 (KField 1)),
      (shortCurve (A : KField 1) (B : KField 1)).IsElliptic ∧
      ∃ (t₁ s₁ t₂ s₂ : KField 1),
        OnTransformedCurve (A : KField 1) (B : KField 1) t₁ s₁ ∧
        OnTransformedCurve (A : KField 1) (B : KField 1) t₂ s₂ ∧ t₁ ≠ t₂ ∧
        (∃ α β : KField 1, s₁ = α * t₁ + β ∧ s₂ = α * t₂ + β) ∧
        1 - (A : KField 1) * (s₁ + s₂) * t₁ -
          (B : KField 1) * (s₂ ^ 2 + s₁ * s₂ + s₁ ^ 2) = 0 := by
  refine ⟨-1, 1, ?_, 0, 0, 1, 1, by rw [onTransformedCurve_iff]; norm_num,
    by rw [onTransformedCurve_iff]; norm_num, by norm_num,
    ⟨1, 0, by norm_num, by norm_num⟩, by norm_num⟩
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, shortCurve_delta_eq]; norm_num

/-- Core polynomial identity for two points `(t₁, s₁)` and `(t₂, s₂)` on `E'`. -/
theorem transformedCurve_secant_denom_mul_eq {F : Type*} [CommRing F]
    {A B t₁ s₁ t₂ s₂ : F}
    (h1 : OnTransformedCurve A B t₁ s₁) (h2 : OnTransformedCurve A B t₂ s₂) :
    (s₂ - s₁) * (1 - A * (s₁ + s₂) * t₁ - B * (s₂ ^ 2 + s₁ * s₂ + s₁ ^ 2)) =
      (t₂ - t₁) * (t₂ ^ 2 + t₁ * t₂ + t₁ ^ 2 + A * s₂ ^ 2) := by
  rw [onTransformedCurve_iff] at h1 h2; linear_combination h2 - h1

/-- Repaired secant-slope formula on `E'` when `t₁ ≠ t₂` and the denominator is nonzero. -/
theorem transformedCurve_secant_slope_eq {F : Type*} [Field F]
    {A B t₁ s₁ t₂ s₂ : F}
    (h1 : OnTransformedCurve A B t₁ s₁) (h2 : OnTransformedCurve A B t₂ s₂) (ht : t₁ ≠ t₂)
    (hd : 1 - A * (s₁ + s₂) * t₁ - B * (s₂ ^ 2 + s₁ * s₂ + s₁ ^ 2) ≠ 0) :
    (s₂ - s₁) / (t₂ - t₁) = (t₂ ^ 2 + t₁ * t₂ + t₁ ^ 2 + A * s₂ ^ 2) /
      (1 - A * (s₁ + s₂) * t₁ - B * (s₂ ^ 2 + s₁ * s₂ + s₁ ^ 2)) := by
  rw [div_eq_div_iff (sub_ne_zero.mpr (Ne.symm ht)) hd, mul_comm _ (t₂ - t₁)]
  exact transformedCurve_secant_denom_mul_eq h1 h2

/-- When `t₁ = t₂` and `s₁ = s₂`, the repaired secant-slope expression specializes to the tangent
slope `(3 t₁² + A s₁²) / (1 - 2 A s₁ t₁ - 3 B s₁²)`. -/
theorem transformedCurve_tangent_slope_eq_secant {F : Type*} [Field F]
    {A B t₁ s₁ t₂ s₂ : F} (ht : t₁ = t₂) (hs : s₁ = s₂) :
    (t₂ ^ 2 + t₁ * t₂ + t₁ ^ 2 + A * s₂ ^ 2) /
        (1 - A * (s₁ + s₂) * t₁ - B * (s₂ ^ 2 + s₁ * s₂ + s₁ ^ 2)) =
      (3 * t₁ ^ 2 + A * s₁ ^ 2) / (1 - 2 * A * s₁ * t₁ - 3 * B * s₁ ^ 2) := by
  subst ht hs; congr 1 <;> ring

/-- For any `P₁, P₂ ∈ E_r` (`r ≥ 1`), the secant/tangent line `s = α t + β` through
`φ(P₁) = (t₁, s₁)` and `φ(P₂) = (t₂, s₂)` has unit denominator at `p`, passes through `(t₁, s₁)`
and `(t₂, s₂)`, and satisfies `α ∈ p^{2r} R_p` and `β ∈ p^{3r} R_p`. -/
theorem transformedCurve_line_coeffs_mem_pAdicVal {d : ℕ} [NeZero d]
    {A B : 𝓞 (KField d)} {p : 𝓞 (KField d)} (hp : Prime p) {r : ℕ} (hr : 1 ≤ r)
    {P₁ P₂ : (shortCurve (A : KField d) (B : KField d)).toAffine.Point}
    (hP₁ : P₁ ∈ filtrationE A B hp r) (hP₂ : P₂ ∈ filtrationE A B hp r) :
    let t₁ := (phi P₁).1; let s₁ := (phi P₁).2
    let t₂ := (phi P₂).1; let s₂ := (phi P₂).2
    let den := 1 - (A : KField d) * (s₁ + s₂) * t₁ -
      (B : KField d) * (s₂ ^ 2 + s₁ * s₂ + s₁ ^ 2)
    let α := (t₂ ^ 2 + t₁ * t₂ + t₁ ^ 2 + (A : KField d) * s₂ ^ 2) / den
    let β := s₁ - α * t₁
    (pAdicVal hp den = 0 ∧ den ≠ 0) ∧ α * t₁ + β = s₁ ∧ α * t₂ + β = s₂ ∧
      (α = 0 ∨ 2 * (r : ℤ) ≤ pAdicVal hp α) ∧ (β = 0 ∨ 3 * (r : ℤ) ≤ pAdicVal hp β) := by
  intro t₁ s₁ t₂ s₂ den α β
  obtain ⟨ht₁, hs₁⟩ := phi_mem_pAdicVal_of_mem_filtrationE hp hP₁
  obtain ⟨ht₂, hs₂⟩ := phi_mem_pAdicVal_of_mem_filtrationE hp hP₂
  have hc₁ := phi_mem_transformedCurve_of_mem_filtrationE hp hP₁
  have hc₂ := phi_mem_transformedCurve_of_mem_filtrationE hp hP₂
  have ht₁_1 := zero_or_le_pAdicVal_mono hp (n := 1) (by omega) ht₁
  have hs₁_1 := zero_or_le_pAdicVal_mono hp (n := 1) (by omega) hs₁
  have hs₂_1 := zero_or_le_pAdicVal_mono hp (n := 1) (by omega) hs₂
  have hden : pAdicVal hp den = 0 ∧ den ≠ 0 := by
    rw [show den = 1 - ((A : KField d) * (s₁ + s₂) * t₁ +
        (B : KField d) * (s₂ ^ 2 + s₁ * s₂ + s₁ ^ 2)) by dsimp [den]; ring]
    exact pAdicVal_eq_zero_of_one_sub hp
      (transformedCurve_denom_sub_mem_pAdicVal A B hp ht₁_1 hs₁_1 hs₂_1)
  have hα_val : α = 0 ∨ 2 * (r : ℤ) ≤ pAdicVal hp α := by
    have hsq : ∀ {z : KField d}, (z = 0 ∨ (r : ℤ) ≤ pAdicVal hp z) →
        z ^ 2 = 0 ∨ 2 * (r : ℤ) ≤ pAdicVal hp (z ^ 2) := fun hz ↦ by
      simpa [mul_comm] using zero_or_le_pAdicVal_pow hp hz 2
    have ht12 : t₁ * t₂ = 0 ∨ 2 * (r : ℤ) ≤ pAdicVal hp (t₁ * t₂) := by
      simpa [two_mul] using zero_or_le_pAdicVal_mul hp ht₁ ht₂
    have hAs2 := zero_or_le_pAdicVal_mul_ringOfIntegers hp A
      (hsq (zero_or_le_pAdicVal_mono hp (n := r) (by omega) hs₂))
    exact zero_or_le_pAdicVal_div_unit hp (zero_or_le_pAdicVal_add hp
      (zero_or_le_pAdicVal_add hp (zero_or_le_pAdicVal_add hp (hsq ht₂) ht12) (hsq ht₁)) hAs2)
      hden.2 hden.1
  refine ⟨hden, by dsimp [β]; ring, ?_, hα_val, ?_⟩
  · by_cases ht : t₁ = t₂
    · have hs : s₁ = s₂ := transformedCurve_vertical_unique hp hc₁
        (by change OnTransformedCurve _ _ t₁ s₂; rw [ht]; exact hc₂) ht₁_1 hs₁_1 hs₂_1
      rw [← ht, ← hs]; dsimp [β]; ring
    · have hα := (transformedCurve_secant_slope_eq hc₁ hc₂ ht hden.2).symm
      dsimp [β]; rw [show α = (s₂ - s₁) / (t₂ - t₁) from hα]
      have ht21 : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm ht); field_simp; ring
  · exact zero_or_le_pAdicVal_sub hp hs₁ (by
      simpa [show (2 : ℤ) * r + r = 3 * (r : ℤ) by ring] using
        zero_or_le_pAdicVal_mul hp hα_val ht₁)

end SecantAndTangent

end Papers.arxiv_2509_07524
