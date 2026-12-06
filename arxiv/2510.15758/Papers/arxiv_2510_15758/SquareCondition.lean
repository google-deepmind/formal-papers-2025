module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Hormazábal, Carlos
   Martínez-Ranero, "The Diophantine problem for addition and divisibility for rings of
   $S$-integers of quadratic imaginary extensions of $\mathbb{Q}$", arXiv:2510.15758 (v1),
   https://arxiv.org/abs/2510.15758. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15758.UnitMultiplication

import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Algebraic Squaring Characterization in Imaginary Quadratic `S`-Integers

For an imaginary quadratic extension `K` of `ℚ` (`[IsTotallyComplex K]`, `Module.finrank ℚ K = 2`)
and a finite nonempty set `S` of height-one prime ideals of `𝓞 K`, this module formalizes the
Section 5 arithmetic machinery establishing the equivalence between `y = x ^ 2` in `S.integer K`
and the existential divisibility predicate `PhiSqCond`:

1. **Complex-embedding shift lemma**: if `(c₁ * x) ^ 2 = -1` in `K` for nonzero `c₁, c₂ : ℕ`,
   then `(c₂ * (x + 1)) ^ 2 ≠ -1`, eliminating the imaginary quadratic root-of-unity obstruction
   `(x, y) = (±i * p^{-α}, -p^{-2α})` from the literal Section 5 base formula.
2. **Claim B and archimedean height contradiction**: given bounded-pole representations
   `X = a / b`, `Y = c / d`, `ε = u / v` (`IsKeyLemmaRepr`), valuation separation
   `ord 𝔭 X ≠ ord 𝔭 (ε ^ 17)`, Section 4 height domination
   `max (2 / C) |a| |b| |c| |d| ≤ max |u|^2 |v|^2`, and `X ± ε ^ 17 ∣ Y - ε ^ 34`, we prove Claim B
   (`ord 𝔭 (a * v ^ 17 ± u ^ 17 * b) ≤ h_K + ord 𝔭 a + ord 𝔭 b`), bounded poles of
   `b ^ 2 * c - a ^ 2 * d`, the product-formula cube bound on `e^± * a * b`, and derive a
   contradiction whenever `Y ≠ X ^ 2`.
3. **Soundness and shifted completeness**: `PhiZeroCond` is unconditionally sound (`→ y = x ^ 2`)
   and complete whenever `∀ α, (p^α * x) ^ 2 ≠ -1`, while `PhiSqCond` (`PhiZeroCond x y ∨
   PhiZeroCond (x + 1) (y + 2 * x + 1)`) is universally equivalent to `y = x ^ 2` over
   `S.integer K`.

## Main declarations

* `Papers.arxiv_2510_15758.not_sq_eq_neg_one_add_one`: complex-embedding obstruction shift.
* `Papers.arxiv_2510_15758.ord_cross_pow_le`: Section 5 Claim B valuation bound.
* `Papers.arxiv_2510_15758.eq_sq_of_div_cond`: Section 5 height-contradiction proof that
  `Y = X ^ 2`.
* `Papers.arxiv_2510_15758.PhiZeroCond` and `Papers.arxiv_2510_15758.PhiSqCond`: the base
  Section 5 formula and its shifted parameter-free completion.
* `Papers.arxiv_2510_15758.phiSqCond_iff_sq`: universal equivalence `PhiSqCond ↔ y = x ^ 2`.

## Source correspondence

* Section 5, Theorem 5.1 (`main.tex` lines 337–520): `PhiZeroCond`,
  `phiZeroCond_sound`, `phiZeroCond_complete_of_sq_ne_neg_one`, `ord_cross_pow_le`,
  `eq_sq_of_div_cond`, `PhiSqCond`, `phiSqCond_iff_sq`.

## Formalization notes

See `Papers/arxiv_2510_15758/MainResults.lean` and `README.md#formalization-notes` for
explicit counterexamples on `ℚ(i)` at `S = {(1 + i)}` showing that the unshifted formula
`PhiZeroCond` fails at `(i, -1)` and requires the nonzero guard `y ≠ 0` prior to Claim A.
-/

public section

open IsDedekindDomain NumberField
open scoped NumberField

namespace Papers.arxiv_2510_15758

section ShiftLemma

private lemma complex_re_eq_zero_of_sq_eq_neg_one {w : ℂ} (hw : w ^ 2 = -1) : w.re = 0 := by
  have hre : w.re ^ 2 - w.im ^ 2 = -1 := by
    have := congrArg Complex.re hw
    simpa [sq, Complex.mul_re] using this
  have hmul : w.re * w.im = 0 := by
    have him := congrArg Complex.im hw
    simp only [sq, Complex.mul_im, Complex.neg_im, Complex.one_im, neg_zero] at him
    linarith
  rcases mul_eq_zero.mp hmul with h0 | him0
  · exact h0
  · have hneg : w.re ^ 2 = -1 := by rw [him0] at hre; linarith
    nlinarith [sq_nonneg w.re]

/-- If `(c₁ * x) ^ 2 = -1` in a number field `K` for nonzero `c₁, c₂ : ℕ`, then
`(c₂ * (x + 1)) ^ 2 ≠ -1`. Under any complex embedding `K →+* ℂ`, `x` is purely imaginary while
`x + 1` has real part `1`. -/
theorem not_sq_eq_neg_one_add_one {K : Type*} [Field K] [NumberField K] {c₁ c₂ : ℕ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) {x : K} (h₁ : ((c₁ : K) * x) ^ 2 = -1) :
    ((c₂ : K) * (x + 1)) ^ 2 ≠ -1 := by
  intro h₂
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  let σ : K →+* ℂ := w.embedding
  have hw₁ : (((c₁ : ℕ) : ℂ) * σ x) ^ 2 = -1 := by
    simpa [σ] using congrArg σ h₁
  have hw₂ : (((c₂ : ℕ) : ℂ) * (σ x + 1)) ^ 2 = -1 := by
    simpa [σ] using congrArg σ h₂
  have hre₁ : (((c₁ : ℕ) : ℂ) * σ x).re = 0 := complex_re_eq_zero_of_sq_eq_neg_one hw₁
  have hre₂ : (((c₂ : ℕ) : ℂ) * (σ x + 1)).re = 0 := complex_re_eq_zero_of_sq_eq_neg_one hw₂
  have hc₁R : (c₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc₁
  have hc₂R : (c₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc₂
  have hmul₁ : (c₁ : ℝ) * (σ x).re = 0 := by
    simpa [Complex.mul_re] using hre₁
  have hmul₂ : (c₂ : ℝ) * ((σ x).re + 1) = 0 := by
    simpa [Complex.mul_re] using hre₂
  have hxre : (σ x).re = 0 := (mul_eq_zero.mp hmul₁).resolve_left hc₁R
  rw [hxre, zero_add, mul_one] at hmul₂
  exact hc₂R hmul₂

/-- Corollary of `not_sq_eq_neg_one_add_one` for `primeMultiPow` monomials: if
`((primeMultiPow hS_fin α : K) * x) ^ 2 = -1` for some `α`, then
`((primeMultiPow hS_fin β : K) * (x + 1)) ^ 2 ≠ -1` for every `β`. -/
theorem not_primeMultiPow_mul_add_one_sq_eq_neg_one {K : Type*} [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite)
    {α β : primesBelow hS_fin → Fin 7} {x : K}
    (h₁ : ((primeMultiPow hS_fin (fun i ↦ (α i).1) : K) * x) ^ 2 = -1) :
    ((primeMultiPow hS_fin (fun i ↦ (β i).1) : K) * (x + 1)) ^ 2 ≠ -1 :=
  not_sq_eq_neg_one_add_one
    (primeMultiPow_ne_zero hS_fin _) (primeMultiPow_ne_zero hS_fin _) h₁

end ShiftLemma

section ClaimBAndContradiction

variable {K : Type*} [Field K] [NumberField K]

/-- **Section 5 Claim B**: under `IsKeyLemmaRepr` decompositions `X = a / b` and `ε = u / v`,
together with `ord 𝔭 X ≠ ord 𝔭 (ε ^ 17)` at `𝔭 ∈ S`, the linear combination
`a * v ^ 17 + η * (u ^ 17 * b)` (`η = ±1`) is nonzero and satisfies
`ord 𝔭 (a * v ^ 17 + η * (u ^ 17 * b)) ≤ h_K + ord 𝔭 a + ord 𝔭 b`. -/
theorem ord_cross_pow_le {S : Set (HeightOneSpectrum (𝓞 K))} {hS_fin : S.Finite}
    {X : S.integer K} {ε : (S.integer K)ˣ} {a u : S.integer K} {b v : 𝓞 K}
    (h_ab : IsKeyLemmaRepr hS_fin X a b)
    (h_uv : IsKeyLemmaRepr hS_fin (ε : S.integer K) u v)
    {𝔭 : HeightOneSpectrum (𝓞 K)} (h𝔭 : 𝔭 ∈ S)
    {η : ℤ} (hη : η = 1 ∨ η = -1)
    (hord_ne : ord 𝔭 (X : K) ≠ ord 𝔭 (((ε ^ 17 : (S.integer K)ˣ) : S.integer K) : K)) :
    (a : K) * (v : K) ^ 17 + (η : K) * ((u : K) ^ 17 * (b : K)) ≠ 0 ∧
      ord 𝔭 ((a : K) * (v : K) ^ 17 + (η : K) * ((u : K) ^ 17 * (b : K))) ≤
        (Fintype.card (ClassGroup (𝓞 K)) : ℤ) + ord 𝔭 (a : K) + ord 𝔭 (b : K) := by
  have ha_ne : (a : K) ≠ 0 := h_ab.num_ne_zero
  have hb_ne : (b : K) ≠ 0 := h_ab.coe_den_ne_zero
  have hu_ne : (u : K) ≠ 0 := h_uv.num_ne_zero
  have hv_ne : (v : K) ≠ 0 := h_uv.coe_den_ne_zero
  have hη_ne : (η : K) ≠ 0 := by rcases hη with rfl | rfl <;> norm_num
  have hη_ord : ord 𝔭 (η : K) = 0 := by rcases hη with rfl | rfl <;> simp
  have hv17_ne : (v : K) ^ 17 ≠ 0 := pow_ne_zero 17 hv_ne
  have hu17_ne : (u : K) ^ 17 ≠ 0 := pow_ne_zero 17 hu_ne
  have h1_ne : (a : K) * (v : K) ^ 17 ≠ 0 := mul_ne_zero ha_ne hv17_ne
  have h2_ne : (η : K) * ((u : K) ^ 17 * (b : K)) ≠ 0 :=
    mul_ne_zero hη_ne (mul_ne_zero hu17_ne hb_ne)
  have hεK_pow : (((ε ^ 17 : (S.integer K)ˣ) : S.integer K) : K) =
      ((u : K) / (v : K)) ^ 17 := by
    change (((ε : S.integer K) : K) ^ 17) = _
    rw [h_uv.eq_div]
  have hord_diff : ord 𝔭 ((a : K) * (v : K) ^ 17) ≠
      ord 𝔭 ((η : K) * ((u : K) ^ 17 * (b : K))) := by
    intro heq
    apply hord_ne
    rw [h_ab.eq_div, hεK_pow, div_pow,
      ord_div 𝔭 ha_ne hb_ne, ord_div 𝔭 hu17_ne hv17_ne]
    rw [ord_mul 𝔭 ha_ne hv17_ne, ord_mul 𝔭 hη_ne (mul_ne_zero hu17_ne hb_ne),
      hη_ord, zero_add, ord_mul 𝔭 hu17_ne hb_ne] at heq
    omega
  obtain ⟨hsum_ne, hmin⟩ := ord_add_eq_min_of_ne 𝔭 h1_ne h2_ne hord_diff
  refine ⟨hsum_ne, ?_⟩
  rw [hmin, ord_mul 𝔭 ha_ne hv17_ne, ord_pow 𝔭 hv_ne 17,
    ord_mul 𝔭 hη_ne (mul_ne_zero hu17_ne hb_ne), hη_ord, zero_add,
    ord_mul 𝔭 hu17_ne hb_ne, ord_pow 𝔭 hu_ne 17]
  have hb_nn : 0 ≤ ord 𝔭 (b : K) := ord_nonneg_of_mem_ringOfIntegers 𝔭 h_ab.den_ne_zero
  have hv_nn : 0 ≤ ord 𝔭 (v : K) := ord_nonneg_of_mem_ringOfIntegers 𝔭 h_uv.den_ne_zero
  have ha_gt : -(Fintype.card (ClassGroup (𝓞 K)) : ℤ) < ord 𝔭 (a : K) :=
    h_ab.ord_num_gt 𝔭 h𝔭
  have hh_pos : (0 : ℤ) < Fintype.card (ClassGroup (𝓞 K)) := Nat.cast_pos.mpr Fintype.card_pos
  rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
  · have hle1 : min (ord 𝔭 (a : K) + (17 : ℕ) * ord 𝔭 (v : K))
        ((17 : ℕ) * ord 𝔭 (u : K) + ord 𝔭 (b : K)) ≤
        ord 𝔭 (a : K) + (17 : ℕ) * ord 𝔭 (v : K) := min_le_left _ _
    rw [← hv0, mul_zero, add_zero] at hle1
    omega
  · have hu_le : ord 𝔭 (u : K) ≤ 0 := h_uv.ord_num_nonpos_of_ord_den_pos h𝔭 hv_pos
    have hle2 : min (ord 𝔭 (a : K) + (17 : ℕ) * ord 𝔭 (v : K))
        ((17 : ℕ) * ord 𝔭 (u : K) + ord 𝔭 (b : K)) ≤
        (17 : ℕ) * ord 𝔭 (u : K) + ord 𝔭 (b : K) := min_le_right _ _
    omega

private lemma ord_cross_num_gt {S : Set (HeightOneSpectrum (𝓞 K))} {hS_fin : S.Finite}
    {X Y : S.integer K} {a c : S.integer K} {b d : 𝓞 K}
    (h_ab : IsKeyLemmaRepr hS_fin X a b)
    (h_cd : IsKeyLemmaRepr hS_fin Y c d)
    {𝔭 : HeightOneSpectrum (𝓞 K)} (h𝔭 : 𝔭 ∈ S)
    (hne : (b : K) ^ 2 * (c : K) - (a : K) ^ 2 * (d : K) ≠ 0) :
    -(2 * (Fintype.card (ClassGroup (𝓞 K)) : ℤ)) <
      ord 𝔭 ((b : K) ^ 2 * (c : K) - (a : K) ^ 2 * (d : K)) := by
  have h1_ne : (b : K) ^ 2 * (c : K) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 h_ab.coe_den_ne_zero) h_cd.num_ne_zero
  have h2_ne : (a : K) ^ 2 * (d : K) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 h_ab.num_ne_zero) h_cd.coe_den_ne_zero
  have hmin := ord_sub_ge_min 𝔭 h1_ne h2_ne hne
  have hord1 : ord 𝔭 ((b : K) ^ 2 * (c : K)) = 2 * ord 𝔭 (b : K) + ord 𝔭 (c : K) := by
    rw [ord_mul 𝔭 (pow_ne_zero 2 h_ab.coe_den_ne_zero) h_cd.num_ne_zero,
      ord_pow 𝔭 h_ab.coe_den_ne_zero 2]
    ring
  have hord2 : ord 𝔭 ((a : K) ^ 2 * (d : K)) = 2 * ord 𝔭 (a : K) + ord 𝔭 (d : K) := by
    rw [ord_mul 𝔭 (pow_ne_zero 2 h_ab.num_ne_zero) h_cd.coe_den_ne_zero,
      ord_pow 𝔭 h_ab.num_ne_zero 2]
    ring
  have hb_nn : 0 ≤ ord 𝔭 (b : K) := ord_nonneg_of_mem_ringOfIntegers 𝔭 h_ab.den_ne_zero
  have hd_nn : 0 ≤ ord 𝔭 (d : K) := ord_nonneg_of_mem_ringOfIntegers 𝔭 h_cd.den_ne_zero
  have ha_gt := h_ab.ord_num_gt 𝔭 h𝔭
  have hc_gt := h_cd.ord_num_gt 𝔭 h𝔭
  have hh_pos : (0 : ℤ) < Fintype.card (ClassGroup (𝓞 K)) := Nat.cast_pos.mpr Fintype.card_pos
  omega

private lemma keyLemmaConst_cube_mul_le_archAbs [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite)
    {X Y : S.integer K} (hYX : Y ≠ X ^ 2) {ε : (S.integer K)ˣ}
    {a c u : S.integer K} {b d v : 𝓞 K}
    (h_ab : IsKeyLemmaRepr hS_fin X a b)
    (h_cd : IsKeyLemmaRepr hS_fin Y c d)
    (h_uv : IsKeyLemmaRepr hS_fin (ε : S.integer K) u v)
    (hord_sep : ∀ 𝔭 ∈ S,
      ord 𝔭 (X : K) ≠ ord 𝔭 (((ε ^ 17 : (S.integer K)ˣ) : S.integer K) : K))
    {η : ℤ} (hη : η = 1 ∨ η = -1)
    (hdvd : X + (η : S.integer K) * ((ε : S.integer K) ^ 17) ∣
      Y - (ε : S.integer K) ^ 34) :
    (keyLemmaConst hS_fin) ^ 3 *
        archAbs ((a : K) * (v : K) ^ 17 + (η : K) * ((u : K) ^ 17 * (b : K))) ≤
      archAbs ((b : K) ^ 2 * (c : K) - (a : K) ^ 2 * (d : K)) *
        archAbs (a : K) * archAbs (b : K) := by
  let bS : S.integer K := algebraMap (𝓞 K) (S.integer K) b
  let dS : S.integer K := algebraMap (𝓞 K) (S.integer K) d
  let vS : S.integer K := algebraMap (𝓞 K) (S.integer K) v
  let εS : S.integer K := (ε : S.integer K)
  have hdvd_YX : X + (η : S.integer K) * εS ^ 17 ∣ Y - X ^ 2 := by
    have hdvd_X2 : X + (η : S.integer K) * εS ^ 17 ∣ X ^ 2 - εS ^ 34 := by
      refine ⟨X - (η : S.integer K) * εS ^ 17, ?_⟩
      have hη2 : (η : S.integer K) ^ 2 = 1 := by rcases hη with rfl | rfl <;> norm_num
      calc X ^ 2 - εS ^ 34
          = X ^ 2 - (η : S.integer K) ^ 2 * (εS ^ 17) ^ 2 := by rw [hη2, one_mul]; ring
        _ = (X + (η : S.integer K) * εS ^ 17) * (X - (η : S.integer K) * εS ^ 17) := by ring
    have hdiff : Y - X ^ 2 = (Y - εS ^ 34) - (X ^ 2 - εS ^ 34) := by ring
    rw [hdiff]
    exact dvd_sub hdvd hdvd_X2
  let lhs : S.integer K := a * vS ^ 17 + (η : S.integer K) * (u ^ 17 * bS)
  let rhs : S.integer K := bS ^ 2 * c - a ^ 2 * dS
  have hlhs_eq : lhs = (bS * vS ^ 17) * (X + (η : S.integer K) * εS ^ 17) := by
    have hbv : vS * εS = u := h_uv.mul_eq
    have hbx : bS * X = a := h_ab.mul_eq
    calc lhs = (bS * X) * vS ^ 17 + (η : S.integer K) * ((vS * εS) ^ 17 * bS) := by
          simp only [lhs, hbx, hbv]
      _ = (bS * vS ^ 17) * (X + (η : S.integer K) * εS ^ 17) := by ring
  have hrhs_eq : rhs = (bS ^ 2 * dS) * (Y - X ^ 2) := by
    have hdy : dS * Y = c := h_cd.mul_eq
    have hbx : bS * X = a := h_ab.mul_eq
    calc rhs = bS ^ 2 * (dS * Y) - (bS * X) ^ 2 * dS := by simp only [rhs, hdy, hbx]
      _ = (bS ^ 2 * dS) * (Y - X ^ 2) := by ring
  have hlhs_dvd_rhs : lhs ∣ rhs := by
    have hunit_bv : IsUnit (bS * vS ^ 17) := h_ab.isUnit_den.mul (h_uv.isUnit_den.pow 17)
    have h1 : lhs ∣ X + (η : S.integer K) * εS ^ 17 := by
      have h_inv_bv :
          ((hunit_bv.unit⁻¹ : (S.integer K)ˣ) : S.integer K) * (bS * vS ^ 17) = 1 := by
        calc ((hunit_bv.unit⁻¹ : (S.integer K)ˣ) : S.integer K) * (bS * vS ^ 17)
            = ((hunit_bv.unit⁻¹ : (S.integer K)ˣ) : S.integer K) *
                (hunit_bv.unit : S.integer K) := by rw [hunit_bv.unit_spec]
          _ = 1 := hunit_bv.unit.inv_val
      refine ⟨((hunit_bv.unit⁻¹ : (S.integer K)ˣ) : S.integer K), ?_⟩
      calc X + (η : S.integer K) * εS ^ 17
          = 1 * (X + (η : S.integer K) * εS ^ 17) := (one_mul _).symm
        _ = (((hunit_bv.unit⁻¹ : (S.integer K)ˣ) : S.integer K) * (bS * vS ^ 17)) *
              (X + (η : S.integer K) * εS ^ 17) := by rw [h_inv_bv]
        _ = lhs * ((hunit_bv.unit⁻¹ : (S.integer K)ˣ) : S.integer K) := by rw [hlhs_eq]; ring
    exact h1.trans (hdvd_YX.trans (by rw [hrhs_eq]; exact dvd_mul_left _ _))
  obtain ⟨e, he⟩ := hlhs_dvd_rhs
  let w : S.integer K := e * a * bS
  have hrhsK_ne : (rhs : K) ≠ 0 := by
    have hunit_bd : (bS ^ 2 * dS : S.integer K) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (Subtype.coe_ne_coe.mp h_ab.coe_den_ne_zero))
        (Subtype.coe_ne_coe.mp h_cd.coe_den_ne_zero)
    have hYX_ne : Y - X ^ 2 ≠ 0 := sub_ne_zero.mpr hYX
    exact Subtype.coe_ne_coe.mpr (hrhs_eq ▸ mul_ne_zero hunit_bd hYX_ne)
  have he_ne : e ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at he
    exact hrhsK_ne (congrArg Subtype.val he)
  have hlhs_ne : lhs ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at he
    exact hrhsK_ne (congrArg Subtype.val he)
  have heK_ne : (e : K) ≠ 0 := Subtype.coe_ne_coe.mpr he_ne
  have hlhsK_ne : (lhs : K) ≠ 0 := Subtype.coe_ne_coe.mpr hlhs_ne
  have hwK_ne : (w : K) ≠ 0 :=
    mul_ne_zero (mul_ne_zero heK_ne h_ab.num_ne_zero) h_ab.coe_den_ne_zero
  have hw_ord : ∀ 𝔭 ∈ S, -((3 : ℕ) * Fintype.card (ClassGroup (𝓞 K)) : ℤ) ≤ ord 𝔭 (w : K) := by
    intro 𝔭 h𝔭
    have heK_mul : (lhs : K) * (e : K) = (rhs : K) := congrArg Subtype.val he.symm
    have hord_e : ord 𝔭 (e : K) = ord 𝔭 (rhs : K) - ord 𝔭 (lhs : K) := by
      have hm := ord_mul 𝔭 hlhsK_ne heK_ne
      rw [heK_mul] at hm
      omega
    have hclaimB := (ord_cross_pow_le h_ab h_uv h𝔭 hη (hord_sep 𝔭 h𝔭)).2
    have hpoles := ord_cross_num_gt h_ab h_cd h𝔭 hrhsK_ne
    have hord_w : ord 𝔭 (w : K) = ord 𝔭 (e : K) + ord 𝔭 (a : K) + ord 𝔭 (b : K) := by
      change ord 𝔭 ((e : K) * (a : K) * (b : K)) = _
      rw [ord_mul 𝔭 (mul_ne_zero heK_ne h_ab.num_ne_zero) h_ab.coe_den_ne_zero,
        ord_mul 𝔭 heK_ne h_ab.num_ne_zero]
    change ord 𝔭 ((a : K) * (v : K) ^ 17 + (η : K) * ((u : K) ^ 17 * (b : K))) ≤ _ at hclaimB
    change -(_ * _) < ord 𝔭 ((b : K) ^ 2 * (c : K) - (a : K) ^ 2 * (d : K)) at hpoles
    have hlhsK_eq : (lhs : K) = (a : K) * (v : K) ^ 17 + (η : K) * ((u : K) ^ 17 * (b : K)) := rfl
    have hrhsK_eq : (rhs : K) = (b : K) ^ 2 * (c : K) - (a : K) ^ 2 * (d : K) := rfl
    rw [hlhsK_eq, hrhsK_eq] at hord_e
    omega
  have hC3 : (keyLemmaConst hS_fin) ^ 3 ≤ archAbs (w : K) :=
    keyLemmaConst_pow_le_archAbs_of_mem_sInteger hK hS_fin 3 w.property hwK_ne hw_ord
  have hw_abs : archAbs (w : K) = archAbs (e : K) * archAbs (a : K) * archAbs (b : K) := by
    change archAbs ((e : K) * (a : K) * (b : K)) = _
    rw [archAbs_mul hK, archAbs_mul hK]
  have hrhs_abs : archAbs (rhs : K) = archAbs (lhs : K) * archAbs (e : K) := by
    have hrhsK_eq : (rhs : K) = (lhs : K) * (e : K) := congrArg Subtype.val he
    rw [hrhsK_eq, archAbs_mul hK]
  have hlhs_nn : 0 ≤ archAbs (lhs : K) := archAbs_nonneg _
  calc (keyLemmaConst hS_fin) ^ 3 * archAbs (lhs : K)
      ≤ archAbs (w : K) * archAbs (lhs : K) := mul_le_mul_of_nonneg_right hC3 hlhs_nn
    _ = (archAbs (lhs : K) * archAbs (e : K)) * archAbs (a : K) * archAbs (b : K) := by
        rw [hw_abs]; ring
    _ = archAbs (rhs : K) * archAbs (a : K) * archAbs (b : K) := by rw [hrhs_abs]

/-- **Section 5 height-contradiction theorem**: if `X, Y : S.integer K` and an infinite-order unit
`ε : (S.integer K)ˣ` satisfy the valuation separation conditions of Claim A, the Section 4
divisibility bounds `X ± 1 ∣ ε - 1`, `Y ± 1 ∣ ε - 1`, `q ∣ ε - 1`, and the Section 5 divisibility
conditions `X ± ε ^ 17 ∣ Y - ε ^ 34`, then `Y = X ^ 2`. -/
theorem eq_sq_of_div_cond [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite) (hS_ne : S.Nonempty)
    {q : ℕ} (hq_prime : Nat.Prime q) (hq_gt : 4 * (keyLemmaConst hS_fin)⁻¹ ^ 2 < (q : ℝ))
    (hq_not_S : ∀ 𝔭 ∈ S, ord 𝔭 (q : K) = 0)
    {X Y : S.integer K} (hX : X ≠ 0) (hY : Y ≠ 0)
    {ε : (S.integer K)ˣ} (hε_inf : ¬ IsOfFinOrder ε)
    (hX_ord : ∀ 𝔭 ∈ S, ord 𝔭 (X : K) ≠ 0)
    (hY_ord : ∀ 𝔭 ∈ S, ord 𝔭 (Y : K) ≠ 0)
    (hsep : ∀ 𝔭 ∈ S, ord 𝔭 (X : K) ≠ ord 𝔭 (((ε ^ 17 : (S.integer K)ˣ) : S.integer K) : K))
    (hX_add : X + 1 ∣ (ε : S.integer K) - 1)
    (hX_sub : X - 1 ∣ (ε : S.integer K) - 1)
    (hY_add : Y + 1 ∣ (ε : S.integer K) - 1)
    (hY_sub : Y - 1 ∣ (ε : S.integer K) - 1)
    (hq_dvd : (q : S.integer K) ∣ (ε : S.integer K) - 1)
    (hXY_add : X + (ε : S.integer K) ^ 17 ∣ Y - (ε : S.integer K) ^ 34)
    (hXY_sub : X - (ε : S.integer K) ^ 17 ∣ Y - (ε : S.integer K) ^ 34) :
    Y = X ^ 2 := by
  by_contra hYX
  obtain ⟨a, b, h_ab⟩ := exists_isKeyLemmaRepr hK hS_fin hS_ne hX
  obtain ⟨c, d, h_cd⟩ := exists_isKeyLemmaRepr hK hS_fin hS_ne hY
  obtain ⟨u, v, h_uv⟩ :=
    exists_isKeyLemmaRepr hK hS_fin hS_ne (Units.ne_zero ε)
  let C : ℝ := keyLemmaConst hS_fin
  let M : ℝ := max (archAbs (u : K)) (archAbs (v : K))
  have hC_pos : 0 < C := keyLemmaConst_pos hS_fin
  have hC_lt_one : C < 1 := keyLemmaConst_lt_one hS_fin hS_ne
  have hM_gt_2C : 2 / C < M :=
    two_div_keyLemmaConst_lt_max_archAbs hK hS_fin hS_ne hq_prime hq_gt hq_not_S hε_inf hq_dvd
      h_uv
  have h2C_gt_2 : 2 < 2 / C := by rw [lt_div_iff₀ hC_pos]; linarith
  have hM_gt_2 : 2 < M := h2C_gt_2.trans hM_gt_2C
  have hM_pos : 0 < M := by linarith
  have hdomX := max_le_max_sq_of_dvd_sub_one hK hS_fin hS_ne hq_prime hq_gt hq_not_S hX hX_ord
    hε_inf hX_add hX_sub hq_dvd h_ab h_uv
  have hdomY := max_le_max_sq_of_dvd_sub_one hK hS_fin hS_ne hq_prime hq_gt hq_not_S hY hY_ord
    hε_inf hY_add hY_sub hq_dvd h_cd h_uv
  have hM2_eq : M ^ 2 = max ((archAbs (u : K)) ^ 2) ((archAbs (v : K)) ^ 2) := by
    dsimp only [M]
    rcases le_total (archAbs (u : K)) (archAbs (v : K)) with hle | hle
    · rw [max_eq_right hle, max_eq_right (pow_le_pow_left₀ (archAbs_nonneg _) hle 2)]
    · rw [max_eq_left hle, max_eq_left (pow_le_pow_left₀ (archAbs_nonneg _) hle 2)]
  have ha_le : archAbs (a : K) ≤ M ^ 2 := by
    rw [hM2_eq]; exact (le_max_right _ _).trans ((le_max_left _ _).trans hdomX)
  have hb_le : archAbs (b : K) ≤ M ^ 2 := by
    rw [hM2_eq]; exact (le_max_right _ _).trans hdomX
  have hc_le : archAbs (c : K) ≤ M ^ 2 := by
    rw [hM2_eq]; exact (le_max_right _ _).trans ((le_max_left _ _).trans hdomY)
  have hd_le : archAbs (d : K) ≤ M ^ 2 := by
    rw [hM2_eq]; exact (le_max_right _ _).trans hdomY
  have hplus := keyLemmaConst_cube_mul_le_archAbs hK hS_fin hYX h_ab h_cd h_uv hsep (Or.inl rfl)
    (by simpa using hXY_add)
  have hminus := keyLemmaConst_cube_mul_le_archAbs hK hS_fin hYX h_ab h_cd h_uv hsep (Or.inr rfl)
    (by simpa [sub_eq_add_neg] using hXY_sub)
  let A : K := (a : K) * (v : K) ^ 17
  let B : K := (u : K) ^ 17 * (b : K)
  let R : K := (b : K) ^ 2 * (c : K) - (a : K) ^ 2 * (d : K)
  have hplus' : C ^ 3 * archAbs (A + B) ≤ archAbs R * archAbs (a : K) * archAbs (b : K) := by
    simpa [A, B, R, C] using hplus
  have hminus' : C ^ 3 * archAbs (A - B) ≤ archAbs R * archAbs (a : K) * archAbs (b : K) := by
    simpa [A, B, R, C, sub_eq_add_neg] using hminus
  have h2_eq : ((2 : ℕ) : K) = (2 : K) := by norm_num
  have h2A : 2 * archAbs A ≤ archAbs (A + B) + archAbs (A - B) := by
    have heq : (2 : K) * A = (A + B) + (A - B) := by ring
    have htri := archAbs_add_le (A + B) (A - B)
    rw [← heq, archAbs_mul hK, ← h2_eq, archAbs_natCast, Nat.cast_ofNat] at htri
    exact htri
  have h2B : 2 * archAbs B ≤ archAbs (A + B) + archAbs (A - B) := by
    have heq : (2 : K) * B = (A + B) - (A - B) := by ring
    have htri := archAbs_sub_le (A + B) (A - B)
    rw [← heq, archAbs_mul hK, ← h2_eq, archAbs_natCast, Nat.cast_ofNat] at htri
    exact htri
  have hA_abs : archAbs A = archAbs (a : K) * archAbs (v : K) ^ 17 := by
    simp only [A, archAbs_mul hK, archAbs_pow hK]
  have hB_abs : archAbs B = archAbs (u : K) ^ 17 * archAbs (b : K) := by
    simp only [B, archAbs_mul hK, archAbs_pow hK]
  have ha_pos : 0 < archAbs (a : K) := (archAbs_pos_iff hK).mpr h_ab.num_ne_zero
  have hb_pos : 0 < archAbs (b : K) := (archAbs_pos_iff hK).mpr h_ab.coe_den_ne_zero
  have hsum_le : C ^ 3 * (archAbs (A + B) + archAbs (A - B)) ≤
      2 * archAbs R * archAbs (a : K) * archAbs (b : K) := by linarith
  have hv_bound : C ^ 3 * archAbs (v : K) ^ 17 ≤ archAbs R * archAbs (b : K) := by
    have h1 : C ^ 3 * (2 * (archAbs (a : K) * archAbs (v : K) ^ 17)) ≤
        2 * archAbs R * archAbs (a : K) * archAbs (b : K) := by
      rw [← hA_abs]
      exact (mul_le_mul_of_nonneg_left h2A (pow_nonneg hC_pos.le 3)).trans hsum_le
    have h2 : (2 * archAbs (a : K)) * (C ^ 3 * archAbs (v : K) ^ 17) ≤
        (2 * archAbs (a : K)) * (archAbs R * archAbs (b : K)) := by linarith
    exact le_of_mul_le_mul_left h2 (mul_pos zero_lt_two ha_pos)
  have hu_bound : C ^ 3 * archAbs (u : K) ^ 17 ≤ archAbs R * archAbs (a : K) := by
    have h1 : C ^ 3 * (2 * (archAbs (u : K) ^ 17 * archAbs (b : K))) ≤
        2 * archAbs R * archAbs (a : K) * archAbs (b : K) := by
      rw [← hB_abs]
      exact (mul_le_mul_of_nonneg_left h2B (pow_nonneg hC_pos.le 3)).trans hsum_le
    have h2 : (2 * archAbs (b : K)) * (C ^ 3 * archAbs (u : K) ^ 17) ≤
        (2 * archAbs (b : K)) * (archAbs R * archAbs (a : K)) := by linarith
    exact le_of_mul_le_mul_left h2 (mul_pos zero_lt_two hb_pos)
  have hR_upper : archAbs R ≤ 2 * M ^ 6 := by
    have htri := archAbs_sub_le ((b : K) ^ 2 * (c : K)) ((a : K) ^ 2 * (d : K))
    rw [archAbs_mul hK, archAbs_mul hK, archAbs_pow hK, archAbs_pow hK] at htri
    have hb2 : archAbs (b : K) ^ 2 ≤ (M ^ 2) ^ 2 :=
      pow_le_pow_left₀ (archAbs_nonneg _) hb_le 2
    have ha2 : archAbs (a : K) ^ 2 ≤ (M ^ 2) ^ 2 :=
      pow_le_pow_left₀ (archAbs_nonneg _) ha_le 2
    have hbc : archAbs (b : K) ^ 2 * archAbs (c : K) ≤ M ^ 6 := by
      calc archAbs (b : K) ^ 2 * archAbs (c : K)
          ≤ (M ^ 2) ^ 2 * M ^ 2 :=
            mul_le_mul hb2 hc_le (archAbs_nonneg _) (pow_nonneg (sq_nonneg M) 2)
        _ = M ^ 6 := by ring
    have had : archAbs (a : K) ^ 2 * archAbs (d : K) ≤ M ^ 6 := by
      calc archAbs (a : K) ^ 2 * archAbs (d : K)
          ≤ (M ^ 2) ^ 2 * M ^ 2 :=
            mul_le_mul ha2 hd_le (archAbs_nonneg _) (pow_nonneg (sq_nonneg M) 2)
        _ = M ^ 6 := by ring
    change archAbs ((b : K) ^ 2 * (c : K) - (a : K) ^ 2 * (d : K)) ≤ 2 * M ^ 6
    linarith
  have hCM_gt : 2 < M * C := (div_lt_iff₀ hC_pos).mp hM_gt_2C
  have hC_gt_2M : 2 / M < C := (div_lt_iff₀ hM_pos).mpr (by linarith)
  have h2M_pos : 0 < 2 / M := div_pos zero_lt_two hM_pos
  have hC3_gt : (2 / M) ^ 3 < C ^ 3 := pow_lt_pow_left₀ hC_gt_2M h2M_pos.le (by decide)
  have hM17_pos : 0 < M ^ 17 := pow_pos hM_pos 17
  have h8M14_lt : 8 * M ^ 14 < C ^ 3 * M ^ 17 := by
    have heq : (2 / M) ^ 3 * M ^ 17 = 8 * M ^ 14 := by field_simp [hM_pos.ne']; ring
    rw [← heq]
    exact mul_lt_mul_of_pos_right hC3_gt hM17_pos
  have hC3M17_le : C ^ 3 * M ^ 17 ≤ 2 * M ^ 8 := by
    rcases le_total (archAbs (u : K)) (archAbs (v : K)) with huv | hvu
    · have hM_eq : M = archAbs (v : K) := max_eq_right huv
      rw [← hM_eq] at hv_bound
      have hRb : archAbs R * archAbs (b : K) ≤ (2 * M ^ 6) * M ^ 2 :=
        mul_le_mul hR_upper hb_le (archAbs_nonneg _) (by positivity)
      calc C ^ 3 * M ^ 17 ≤ archAbs R * archAbs (b : K) := hv_bound
        _ ≤ (2 * M ^ 6) * M ^ 2 := hRb
        _ = 2 * M ^ 8 := by ring
    · have hM_eq : M = archAbs (u : K) := max_eq_left hvu
      rw [← hM_eq] at hu_bound
      have hRa : archAbs R * archAbs (a : K) ≤ (2 * M ^ 6) * M ^ 2 :=
        mul_le_mul hR_upper ha_le (archAbs_nonneg _) (by positivity)
      calc C ^ 3 * M ^ 17 ≤ archAbs R * archAbs (a : K) := hu_bound
        _ ≤ (2 * M ^ 6) * M ^ 2 := hRa
        _ = 2 * M ^ 8 := by ring
  have hcontra : 8 * M ^ 14 < 2 * M ^ 8 := h8M14_lt.trans_le hC3M17_le
  have hM8_pos : 0 < M ^ 8 := pow_pos hM_pos 8
  have hM6_gt : 2 ^ 6 < M ^ 6 := pow_lt_pow_left₀ hM_gt_2 zero_le_two (by decide)
  have h_eq14 : M ^ 14 = M ^ 6 * M ^ 8 := by ring
  rw [h_eq14] at hcontra
  nlinarith

end ClaimBAndContradiction

section PhiConditions

variable {K : Type*} [Field K] [NumberField K]

/-- Base Section 5 squaring predicate `φ₀(x, y)` on `S.integer K`: parenthesized correction of
`main.tex` Equations (3)–(4) with multi-index range `J = (primesBelow hS_fin → Fin 7)` and
nonzero guards `x ≠ 0 ∧ y ≠ 0` prior to Claim A. -/
@[expose] def PhiZeroCond {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite)
    (q : ℕ) (x y : S.integer K) : Prop :=
  (x = 0 ∧ y = 0) ∨
  (∃ α : primesBelow hS_fin → Fin 7,
    ((primeMultiPow hS_fin (fun i ↦ (α i).1) : S.integer K) * x = 1 ∨
      (primeMultiPow hS_fin (fun i ↦ (α i).1) : S.integer K) * x = -1) ∧
    (primeMultiPow hS_fin (fun i ↦ (α i).1) : S.integer K) ^ 2 * y = 1) ∨
  (x ≠ 0 ∧ y ≠ 0 ∧
    ∃ (ε ε₁ : S.integer K) (hε : IsUnit ε), ¬ IsOfFinOrder hε.unit ∧ ε₁ = ε ^ 17 ∧
      (q : S.integer K) ∣ ε - 1 ∧
      (∀ α : primesBelow hS_fin → Fin 7,
        let pα : S.integer K := (primeMultiPow hS_fin (fun i ↦ (α i).1) : S.integer K)
        (pα * x + 1 ∣ ε - 1) ∧ (pα * x - 1 ∣ ε - 1) ∧
        (pα ^ 2 * y + 1 ∣ ε - 1) ∧ (pα ^ 2 * y - 1 ∣ ε - 1) ∧
        (pα * x + ε₁ ∣ pα ^ 2 * y - ε₁ ^ 2) ∧
        (pα * x - ε₁ ∣ pα ^ 2 * y - ε₁ ^ 2)))

/-- Unfolding lemma for `PhiZeroCond`. -/
theorem phiZeroCond_def {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite)
    (q : ℕ) (x y : S.integer K) :
    PhiZeroCond hS_fin q x y =
      ((x = 0 ∧ y = 0) ∨
      (∃ α : primesBelow hS_fin → Fin 7,
        ((primeMultiPow hS_fin (fun i ↦ (α i).1) : S.integer K) * x = 1 ∨
          (primeMultiPow hS_fin (fun i ↦ (α i).1) : S.integer K) * x = -1) ∧
        (primeMultiPow hS_fin (fun i ↦ (α i).1) : S.integer K) ^ 2 * y = 1) ∨
      (x ≠ 0 ∧ y ≠ 0 ∧
        ∃ (ε ε₁ : S.integer K) (hε : IsUnit ε), ¬ IsOfFinOrder hε.unit ∧ ε₁ = ε ^ 17 ∧
          (q : S.integer K) ∣ ε - 1 ∧
          (∀ α : primesBelow hS_fin → Fin 7,
            let pα : S.integer K := (primeMultiPow hS_fin (fun i ↦ (α i).1) : S.integer K)
            (pα * x + 1 ∣ ε - 1) ∧ (pα * x - 1 ∣ ε - 1) ∧
            (pα ^ 2 * y + 1 ∣ ε - 1) ∧ (pα ^ 2 * y - 1 ∣ ε - 1) ∧
            (pα * x + ε₁ ∣ pα ^ 2 * y - ε₁ ^ 2) ∧
            (pα * x - ε₁ ∣ pα ^ 2 * y - ε₁ ^ 2)))) := rfl

/-- Shifted parameter-free Section 5 squaring predicate
`φ_sq(x, y) := φ₀(x, y) ∨ φ₀(x + 1, y + 2 * x + 1)`, valid for all imaginary quadratic fields
including `ℚ(i)`. -/
@[expose] def PhiSqCond {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite)
    (q : ℕ) (x y : S.integer K) : Prop :=
  PhiZeroCond hS_fin q x y ∨ PhiZeroCond hS_fin q (x + 1) (y + 2 * x + 1)

/-- Unfolding lemma for `PhiSqCond`. -/
theorem phiSqCond_def {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite)
    (q : ℕ) (x y : S.integer K) :
    PhiSqCond hS_fin q x y =
      (PhiZeroCond hS_fin q x y ∨ PhiZeroCond hS_fin q (x + 1) (y + 2 * x + 1)) := rfl

/-- Unconditional soundness of `PhiZeroCond`: over any imaginary quadratic field `K` and finite
nonempty `S` with `q > 4 * C⁻²` avoiding `S`, `PhiZeroCond hS_fin q x y` implies `y = x ^ 2`. -/
theorem phiZeroCond_sound [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite) (hS_ne : S.Nonempty)
    {q : ℕ} (hq_prime : Nat.Prime q) (hq_gt : 4 * (keyLemmaConst hS_fin)⁻¹ ^ 2 < (q : ℝ))
    (hq_not_S : ∀ 𝔭 ∈ S, ord 𝔭 (q : K) = 0)
    {x y : S.integer K} (hφ : PhiZeroCond hS_fin q x y) :
    y = x ^ 2 := by
  rw [phiZeroCond_def] at hφ
  rcases hφ with ⟨rfl, rfl⟩ | ⟨α, hx_eq, hy_eq⟩ |
      ⟨hx_ne, hy_ne, ε, ε₁, hε_unit, hε_inf, hε₁, hq_dvd, hα_all⟩
  · ring
  · let pα : S.integer K := (primeMultiPow hS_fin (fun i ↦ (α i).1) : S.integer K)
    have hpα_ne : pα ≠ 0 := by
      intro h0
      have hK0 : (primeMultiPow hS_fin (fun i ↦ (α i).1) : K) = 0 := congrArg Subtype.val h0
      exact primeMultiPow_ne_zero hS_fin _ (Nat.cast_eq_zero.mp hK0)
    have hmul : pα ^ 2 * y = pα ^ 2 * x ^ 2 := by
      rcases hx_eq with hx1 | hx1
      · calc pα ^ 2 * y = 1 := hy_eq
          _ = (pα * x) ^ 2 := by rw [hx1, one_pow]
          _ = pα ^ 2 * x ^ 2 := by ring
      · calc pα ^ 2 * y = 1 := hy_eq
          _ = (pα * x) ^ 2 := by rw [hx1]; ring
          _ = pα ^ 2 * x ^ 2 := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hpα_ne) hmul
  · let εu : (S.integer K)ˣ := hε_unit.unit
    have hεu_coe : (εu : S.integer K) = ε := hε_unit.unit_spec
    obtain ⟨α, hα⟩ := exists_multiIndex_fin7_sInteger hK hS_fin hx_ne hy_ne (εu ^ 17)
    let pα : S.integer K := (primeMultiPow hS_fin (fun i ↦ (α i).1) : S.integer K)
    have hpα_ne : pα ≠ 0 := by
      intro h0
      have hK0 : (primeMultiPow hS_fin (fun i ↦ (α i).1) : K) = 0 := congrArg Subtype.val h0
      exact primeMultiPow_ne_zero hS_fin _ (Nat.cast_eq_zero.mp hK0)
    let X : S.integer K := pα * x
    let Y : S.integer K := pα ^ 2 * y
    have hX_ne : X ≠ 0 := mul_ne_zero hpα_ne hx_ne
    have hY_ne : Y ≠ 0 := mul_ne_zero (pow_ne_zero 2 hpα_ne) hy_ne
    have hX_ord : ∀ 𝔭 ∈ S, ord 𝔭 (X : K) ≠ 0 := fun 𝔭 h𝔭 ↦ (hα 𝔭 h𝔭).1
    have hY_ord : ∀ 𝔭 ∈ S, ord 𝔭 (Y : K) ≠ 0 := fun 𝔭 h𝔭 ↦ (hα 𝔭 h𝔭).2.1
    have hsep : ∀ 𝔭 ∈ S,
        ord 𝔭 (X : K) ≠ ord 𝔭 (((εu ^ 17 : (S.integer K)ˣ) : S.integer K) : K) := by
      intro 𝔭 h𝔭
      have h3 := (hα 𝔭 h𝔭).2.2
      simpa [X, pα, Units.val_pow_eq_pow_val] using h3
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hα_all α
    have hε34 : (ε ^ 17) ^ 2 = (εu : S.integer K) ^ 34 := by
      rw [hεu_coe, ← pow_mul]
    have hYX : Y = X ^ 2 := by
      refine eq_sq_of_div_cond hK hS_fin hS_ne hq_prime hq_gt hq_not_S hX_ne hY_ne hε_inf
        hX_ord hY_ord hsep (by simpa [X, pα, hεu_coe] using h1)
        (by simpa [X, pα, hεu_coe] using h2) (by simpa [Y, pα, hεu_coe] using h3)
        (by simpa [Y, pα, hεu_coe] using h4) (by simpa [hεu_coe] using hq_dvd)
        (by simpa [X, Y, pα, hεu_coe, hε₁, hε34] using h5)
        (by simpa [X, Y, pα, hεu_coe, hε₁, hε34] using h6)
    have hmul : pα ^ 2 * y = pα ^ 2 * x ^ 2 := by
      calc pα ^ 2 * y = Y := rfl
        _ = X ^ 2 := hYX
        _ = pα ^ 2 * x ^ 2 := by simp [X]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hpα_ne) hmul

/-- Conditional completeness of `PhiZeroCond`: if `y = x ^ 2` and `(p^α * x) ^ 2 ≠ -1` for every
`α : primesBelow hS_fin → Fin 7`, then `PhiZeroCond hS_fin q x y` holds. -/
theorem phiZeroCond_complete_of_sq_ne_neg_one
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite) (hS_ne : S.Nonempty)
    {q : ℕ} (hq_prime : Nat.Prime q) {x y : S.integer K} (hy : y = x ^ 2)
    (hno_i : ∀ α : primesBelow hS_fin → Fin 7,
      ((primeMultiPow hS_fin (fun i ↦ (α i).1) : K) * (x : K)) ^ 2 ≠ -1) :
    PhiZeroCond hS_fin q x y := by
  rw [phiZeroCond_def]
  by_cases hx0 : x = 0
  · left
    subst hx0
    exact ⟨rfl, by rw [hy]; ring⟩
  · by_cases hx_pm : ∃ α : primesBelow hS_fin → Fin 7,
        (primeMultiPow hS_fin (fun i ↦ (α i).1) : S.integer K) * x = 1 ∨
        (primeMultiPow hS_fin (fun i ↦ (α i).1) : S.integer K) * x = -1
    · right; left
      obtain ⟨α, hα⟩ := hx_pm
      refine ⟨α, hα, ?_⟩
      let pα : S.integer K := (primeMultiPow hS_fin (fun i ↦ (α i).1) : S.integer K)
      calc pα ^ 2 * y = (pα * x) ^ 2 := by rw [hy]; ring
        _ = 1 := by rcases hα with h | h <;> rw [h] <;> norm_num
    · right; right
      push Not at hx_pm
      have hy0 : y ≠ 0 := by rw [hy]; exact pow_ne_zero 2 hx0
      let term : (primesBelow hS_fin → Fin 7) → S.integer K := fun α ↦
        let pα : S.integer K := (primeMultiPow hS_fin (fun i ↦ (α i).1) : S.integer K)
        (pα * x + 1) * (pα * x - 1) * (pα ^ 2 * y + 1) * (pα ^ 2 * y - 1)
      have hterm_ne : ∀ α, term α ≠ 0 := by
        intro α
        let pα : S.integer K := (primeMultiPow hS_fin (fun i ↦ (α i).1) : S.integer K)
        have h1 : pα * x + 1 ≠ 0 := by
          intro h0
          exact (hx_pm α).2 (eq_neg_of_add_eq_zero_left h0)
        have h2 : pα * x - 1 ≠ 0 := by
          intro h0
          exact (hx_pm α).1 (sub_eq_zero.mp h0)
        have hp2y : pα ^ 2 * y = (pα * x) ^ 2 := by rw [hy]; ring
        have h3 : pα ^ 2 * y + 1 ≠ 0 := by
          intro h0
          apply hno_i α
          have hK0 : ((pα * x) ^ 2 : K) + 1 = 0 := by
            have := congrArg Subtype.val h0
            simpa [hp2y] using this
          exact eq_neg_of_add_eq_zero_left hK0
        have h4 : pα ^ 2 * y - 1 ≠ 0 := by
          have heq : pα ^ 2 * y - 1 = (pα * x + 1) * (pα * x - 1) := by
            rw [hp2y]; ring
          rw [heq]
          exact mul_ne_zero h1 h2
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4
      let m : S.integer K := (q : S.integer K) * ∏ α : primesBelow hS_fin → Fin 7, term α
      have hq_ne : (q : S.integer K) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
      have hm_ne : m ≠ 0 :=
        mul_ne_zero hq_ne (Finset.prod_ne_zero_iff.mpr fun α _ ↦ hterm_ne α)
      obtain ⟨ε, hε_inf, hm_dvd⟩ := exists_infiniteOrder_unit_dvd_sub_one hS_ne hm_ne
      refine ⟨hx0, hy0, (ε : S.integer K), (ε : S.integer K) ^ 17, ε.isUnit, ?_, rfl, ?_, ?_⟩
      · simpa using hε_inf
      · exact (dvd_mul_right (q : S.integer K) _).trans hm_dvd
      · intro α
        let pα : S.integer K := (primeMultiPow hS_fin (fun i ↦ (α i).1) : S.integer K)
        have hterm_dvd : term α ∣ (ε : S.integer K) - 1 := by
          have hprod : term α ∣ ∏ β : primesBelow hS_fin → Fin 7, term β :=
            Finset.dvd_prod_of_mem term (Finset.mem_univ α)
          exact (hprod.trans (dvd_mul_left _ (q : S.integer K))).trans hm_dvd
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact ((dvd_mul_right _ _).trans (dvd_mul_right _ _) |>.trans
            (dvd_mul_right _ _)).trans hterm_dvd
        · exact ((dvd_mul_left _ _).trans (dvd_mul_right _ _) |>.trans
            (dvd_mul_right _ _)).trans hterm_dvd
        · exact ((dvd_mul_left _ _).trans (dvd_mul_right _ _)).trans hterm_dvd
        · exact (dvd_mul_left _ _).trans hterm_dvd
        · refine ⟨pα * x - (ε : S.integer K) ^ 17, ?_⟩
          rw [hy]; ring
        · refine ⟨pα * x + (ε : S.integer K) ^ 17, ?_⟩
          rw [hy]; ring

/-- **Full equivalence of the shifted Section 5 formula**: over any imaginary quadratic field `K`
and any finite nonempty set `S` of height-one primes of `𝓞 K`, with a rational prime
`q > 4 * C⁻²` avoiding `S`, `PhiSqCond hS_fin q x y ↔ y = x ^ 2` holds for all `x, y : S.integer K`.
-/
theorem phiSqCond_iff_sq [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite) (hS_ne : S.Nonempty)
    {q : ℕ} (hq_prime : Nat.Prime q) (hq_gt : 4 * (keyLemmaConst hS_fin)⁻¹ ^ 2 < (q : ℝ))
    (hq_not_S : ∀ 𝔭 ∈ S, ord 𝔭 (q : K) = 0)
    (x y : S.integer K) :
    PhiSqCond hS_fin q x y ↔ y = x ^ 2 := by
  constructor
  · intro h
    rw [phiSqCond_def] at h
    rcases h with h0 | h1
    · exact phiZeroCond_sound hK hS_fin hS_ne hq_prime hq_gt hq_not_S h0
    · have hsq := phiZeroCond_sound hK hS_fin hS_ne hq_prime hq_gt hq_not_S h1
      have hadd : y + 2 * x + 1 = x ^ 2 + 2 * x + 1 := by
        calc y + 2 * x + 1 = (x + 1) ^ 2 := hsq
          _ = x ^ 2 + 2 * x + 1 := by ring
      exact add_right_cancel (add_right_cancel hadd)
  · intro hy
    rw [phiSqCond_def]
    by_cases hno_i : ∀ α : primesBelow hS_fin → Fin 7,
        ((primeMultiPow hS_fin (fun i ↦ (α i).1) : K) * (x : K)) ^ 2 ≠ -1
    · exact Or.inl (phiZeroCond_complete_of_sq_ne_neg_one hS_fin hS_ne hq_prime hy hno_i)
    · push Not at hno_i
      obtain ⟨α₀, hα₀⟩ := hno_i
      right
      refine phiZeroCond_complete_of_sq_ne_neg_one hS_fin hS_ne hq_prime ?_ fun β ↦ ?_
      · rw [hy]; ring
      · simpa using not_primeMultiPow_mul_add_one_sq_eq_neg_one hS_fin (β := β) hα₀

end PhiConditions

end Papers.arxiv_2510_15758

end
