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

public import Papers.arxiv_2509_07524.TransformedCurve

import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic

/-!
# Filtration Subgroups, Torsion-Freeness of `E₁`, and Integrality (`arXiv:2509.07524v2`)

Non-closure counterexample for `E'`, subgroup structure and `5r`-adic congruence on the
filtration `E_r` (`1 ≤ r`), torsion-freeness of `E₁`, integrality of all torsion points over
class-number-one imaginary quadratic fields, and the sound `D ∈ {-1, -2}` restriction of the
Extended Nagell-Lutz theorem for Mondal–Chalil–Banerjee (`arXiv:2509.07524v2`), using only
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_07524.lemma6_nonclosed_counterexample`: counterexample showing `E'`
  need not be closed under the elliptic-curve addition law (`y² = x³ + 4x`, `P = (2, 4)`).
- `Papers.arxiv_2509_07524.phi_neg`, `Papers.arxiv_2509_07524.neg_mem_filtrationE`,
  `Papers.arxiv_2509_07524.filtrationE_add_spec`,
  `Papers.arxiv_2509_07524.filtrationE_addSubgroup`,
  `Papers.arxiv_2509_07524.phi_image_filtrationE_group_closure`,
  `Papers.arxiv_2509_07524.nsmul_mem_filtrationE`,
  `Papers.arxiv_2509_07524.filtrationE_nsmul_t_congruence`: repaired subgroup structure of `E_r`
  (`1 ≤ r`) and `5r`-adic congruence for `t(Q) = x / y`.
- `Papers.arxiv_2509_07524.pAdicVal_natPrime_le_two`,
  `Papers.arxiv_2509_07524.filtrationE_one_torsion_free`: bound `g_p(q) ≤ 2` for rational primes
  and torsion-freeness of `E₁`.
- `Papers.arxiv_2509_07524.torsion_mem_ringOfIntegers`: integrality `x, y ∈ 𝓞 K` for all
  torsion points over class-number-one imaginary quadratic fields.
- `Papers.arxiv_2509_07524.extendedNagellLutz_modFourNeOne`: sound `ℤ[√D]` integrality of
  torsion points for `D ∈ {-1, -2}`.

## Source correspondence (`main.tex`, `arXiv:2509.07524v2`)

- Lemmas 6 & 12 (`main.tex:382-400`, `725-749`): `lemma6_nonclosed_counterexample`,
  `neg_mem_filtrationE`, `filtrationE_add_spec`, `filtrationE_addSubgroup`,
  `phi_image_filtrationE_group_closure`, `nsmul_mem_filtrationE`,
  `filtrationE_nsmul_t_congruence`.
- Remarks (`main.tex:401-413`, `751-760`): `pAdicVal_natPrime_le_two`,
  `filtrationE_one_torsion_free`.
- Proposition (`main.tex:414-416`): `torsion_mem_ringOfIntegers`.
- Theorems (`main.tex:132-134`, Theorem 1 / `\label{main thm}`; `main.tex:491-493`, Theorem 3 /
  `\label{thm1}`) restricted to `D ∈ {-1, -2}`: `extendedNagellLutz_modFourNeOne`.

## Formalization notes

- Lemmas 6 & 12 (`main.tex:382-400`, `725-749`) state that `E'_r = φ(E_r)` is a subgroup of
  `E'(ℚ(√D))`, whereas `E'(ℚ(√D))` is not a group under the transported law because doubling a
  point with `y ≠ 0` can yield a `2`-torsion point with `y = 0`
  (`lemma6_nonclosed_counterexample`); the proof also drops `-` on `s₃` and writes `2 B α² β`
  for `3 B α² β`.
- Theorem 1 (`\label{main thm}`, `main.tex:132-134`) and Theorem 3 (`\label{thm1}`,
  `main.tex:491-493`) hold in `ℤ[√D]` for `D ∈ {-1, -2}` (`extendedNagellLutz_modFourNeOne`),
  while failing for `D ∈ {-3, -7, -11, -19, -43, -67, -163}` (formalized in `Refutations.lean`).
-/

public section

namespace Papers.arxiv_2509_07524

open NumberField IsDedekindDomain WeierstrassCurve

/-! ### 1. Non-Closure Counterexample for Lemmas 6 & 12 -/

section NonClosedCounterexample

/-- On `y² = x³ + 4x` over `ℚ(i)` (`A = 4, B = 0`), the point `P = (2, 4)` lies in the domain of
`φ : E \ {(x, 0)} → E'`, whereas `P + P = (0, 0)` has `y = 0` and falls outside the domain of `φ`.
Hence `E'(ℚ(i))` is not closed under the group law transported from `E`
(`main.tex:382-384`, `725-727`). -/
theorem lemma6_nonclosed_counterexample :
    ∃ (A B : 𝓞 (KField 1)),
      (shortCurve (A : KField 1) (B : KField 1)).IsElliptic ∧
      let domain := {Q : (shortCurve (A : KField 1) (B : KField 1)).toAffine.Point |
        Q = 0 ∨ ∃ x y hns, Q = Affine.Point.some x y hns ∧ y ≠ 0}
      ∃ P ∈ domain, P + P ∉ domain := by
  let A : 𝓞 (KField 1) := 4
  let B : 𝓞 (KField 1) := 0
  have h4 : (A : KField 1) = 4 := by
    dsimp [A]; rw [RingOfIntegers.coe_eq_algebraMap, map_ofNat]
  have h0 : (B : KField 1) = 0 := by
    dsimp [B]; rw [RingOfIntegers.coe_eq_algebraMap, map_zero]
  let E := shortCurve (A : KField 1) (B : KField 1)
  have hE : E.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, Δ_of_isShortNF, shortCurve_a₄,
      shortCurve_a₆, h4, h0]
    norm_num
  refine ⟨A, B, hE, ?_⟩
  have heq : E.toAffine.Equation 2 4 := by
    dsimp [E]; rw [shortCurve_equation_iff, h4, h0]; norm_num
  have hns : E.toAffine.Nonsingular 2 4 := Affine.equation_iff_nonsingular.mp heq
  let P : E.toAffine.Point := Affine.Point.some 2 4 hns
  refine ⟨P, Or.inr ⟨2, 4, hns, rfl, by norm_num⟩, ?_⟩
  have hnegY : E.toAffine.negY 2 4 = -4 := by simp [E, Affine.negY]
  have hney : (4 : KField 1) ≠ E.toAffine.negY 2 4 := by
    rw [hnegY]; intro h; have h8 : (8 : KField 1) = 0 := by linear_combination h
    norm_num at h8
  have hslope : E.toAffine.slope 2 2 4 4 = 2 := by
    rw [Affine.slope_of_Y_ne rfl hney, hnegY]
    simp only [E, shortCurve_a₁, shortCurve_a₂, shortCurve_a₄, h4]; norm_num
  have haddX : E.toAffine.addX 2 2 (E.toAffine.slope 2 2 4 4) = 0 := by
    rw [hslope, Affine.addX]; simp only [E, shortCurve_a₁, shortCurve_a₂]; norm_num
  have haddY : E.toAffine.addY 2 2 4 (E.toAffine.slope 2 2 4 4) = 0 := by
    rw [Affine.addY, Affine.negAddY, haddX, hslope]
    simp only [E, Affine.negY, shortCurve_a₁, shortCurve_a₃]; norm_num
  have heq0 : E.toAffine.Equation 0 0 := by
    dsimp [E]; rw [shortCurve_equation_iff, h4, h0]; norm_num
  have hns0 : E.toAffine.Nonsingular 0 0 := Affine.equation_iff_nonsingular.mp heq0
  have hPP : P + P = Affine.Point.some 0 0 hns0 := by
    dsimp [P]; rw [Affine.Point.add_self_of_Y_ne hney]
    simp only [Affine.Point.some.injEq]; exact ⟨haddX, haddY⟩
  rw [hPP]
  rintro (hinf | ⟨x, y, hns', hsome, hy⟩)
  · exact Affine.Point.some_ne_zero hns0 hinf
  · rw [Affine.Point.some.injEq] at hsome; exact hy hsome.2.symm

end NonClosedCounterexample

/-! ### 2. Negation, Addition in `E_r`, and `5r` Congruence (`1 ≤ r`) -/

section FiltrationGroup

/-- `φ(-P) = -(φ P)` on `shortCurve A B` (`(-t, -s)` in `E'` coordinates). -/
theorem phi_neg {F : Type*} [Field F] {A B : F}
    (P : (shortCurve A B).toAffine.Point) :
    phi (-P) = (-(phi P).1, -(phi P).2) := by
  by_cases hP : P = 0
  · subst hP; simp
  · rcases P with _ | ⟨x, y, hns⟩
    · exact absurd rfl hP
    · rw [Affine.Point.neg_some, phi_some_eq, phi_some_eq]
      simp only [Affine.negY, shortCurve_a₁, shortCurve_a₃, zero_mul, sub_zero, div_neg]

/-- Every filtration level `E_r` is closed under negation. -/
theorem neg_mem_filtrationE {d : ℕ} [NeZero d] {A B : 𝓞 (KField d)}
    {p : 𝓞 (KField d)} (hp : Prime p) {r : ℕ}
    {P : (shortCurve (A : KField d) (B : KField d)).toAffine.Point}
    (hP : P ∈ filtrationE A B hp r) :
    -P ∈ filtrationE A B hp r := by
  rw [mem_filtrationE_iff] at hP ⊢
  rcases hP with rfl | ⟨x, y, hns, rfl, hx0, hy0, hx, hy⟩
  · simp
  · rw [Affine.Point.neg_some]
    refine Or.inr ⟨x, (shortCurve (A : KField d) (B : KField d)).toAffine.negY x y, _, rfl,
      hx0, ?_, hx, ?_⟩
    · simp only [Affine.negY, shortCurve_a₁, shortCurve_a₃, zero_mul, sub_zero]
      exact neg_ne_zero.mpr hy0
    · simp only [Affine.negY, shortCurve_a₁, shortCurve_a₃, zero_mul, sub_zero, pAdicVal_neg]
      exact hy

private lemma poly_linear_sq {F : Type*} [CommRing F] (a b : F) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ 2 =
      Polynomial.C (a ^ 2) * Polynomial.X ^ 2 + Polynomial.C (2 * a * b) * Polynomial.X +
        Polynomial.C (b ^ 2) := by
  simp only [map_mul, map_pow, map_ofNat]; ring

private lemma poly_linear_cube {F : Type*} [CommRing F] (a b : F) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ 3 =
      Polynomial.C (a ^ 3) * Polynomial.X ^ 3 + Polynomial.C (3 * a ^ 2 * b) * Polynomial.X ^ 2 +
        Polynomial.C (3 * a * b ^ 2) * Polynomial.X + Polynomial.C (b ^ 3) := by
  simp only [map_mul, map_pow, map_ofNat]; ring

private lemma poly_cubic_derivative {F : Type*} [CommRing F] (a₃ a₂ a₁ a₀ : F) :
    (Polynomial.C a₃ * Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 +
      Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀).derivative =
      Polynomial.C (3 * a₃) * Polynomial.X ^ 2 + Polynomial.C (2 * a₂) * Polynomial.X +
        Polynomial.C a₁ := by
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_X, Polynomial.derivative_X_pow, Nat.cast_ofNat, zero_mul, zero_add,
    mul_one, add_zero, map_mul, map_ofNat]
  ring

private lemma transformedCurve_cubic_eq {F : Type*} [Field F]
    {A B t₁ s₁ t₂ s₂ den α β D₃ C₂ t₃ : F}
    (hc₁ : OnTransformedCurve A B t₁ s₁) (hc₂ : OnTransformedCurve A B t₂ s₂)
    (hden_def : den = 1 - A * (s₁ + s₂) * t₁ - B * (s₂ ^ 2 + s₁ * s₂ + s₁ ^ 2))
    (hden : den ≠ 0)
    (hα_def : α = (t₂ ^ 2 + t₁ * t₂ + t₁ ^ 2 + A * s₂ ^ 2) / den)
    (hlin₁ : α * t₁ + β = s₁) (hlin₂ : α * t₂ + β = s₂)
    (ht_vert : t₁ = t₂ → s₁ = s₂)
    (hD₃_def : D₃ = 1 + A * α ^ 2 + B * α ^ 3) (hD₃ : D₃ ≠ 0)
    (hC₂_def : C₂ = 2 * A * α * β + 3 * B * α ^ 2 * β)
    (ht₃_def : t₃ = t₁ + t₂ + C₂ / D₃) :
    let P : Polynomial F :=
      Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X * (Polynomial.C α * Polynomial.X +
        Polynomial.C β) ^ 2 +
      Polynomial.C B * (Polynomial.C α * Polynomial.X + Polynomial.C β) ^ 3 -
      (Polynomial.C α * Polynomial.X + Polynomial.C β)
    let Q : Polynomial F :=
      Polynomial.C D₃ * (Polynomial.X - Polynomial.C t₁) * (Polynomial.X - Polynomial.C t₂) *
        (Polynomial.X + Polynomial.C t₃)
    P = Q := by
  intro P Q
  let c₁P : F := A * β ^ 2 + 3 * B * α * β ^ 2 - α
  let c₀P : F := B * β ^ 3 - β
  let c₁Q : F := D₃ * (t₁ * t₂ - (t₁ + t₂) * t₃)
  let c₀Q : F := D₃ * (t₁ * t₂ * t₃)
  have hCD : C₂ = D₃ * (t₃ - t₁ - t₂) := by
    rw [ht₃_def]; field_simp [hD₃]; ring
  have hP_exp : P = Polynomial.C D₃ * Polynomial.X ^ 3 + Polynomial.C C₂ * Polynomial.X ^ 2 +
      Polynomial.C c₁P * Polynomial.X + Polynomial.C c₀P := by
    dsimp [P, c₁P, c₀P]
    rw [poly_linear_sq, poly_linear_cube, hD₃_def, hC₂_def]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]; ring
  have hQ_exp : Q = Polynomial.C D₃ * Polynomial.X ^ 3 + Polynomial.C C₂ * Polynomial.X ^ 2 +
      Polynomial.C c₁Q * Polynomial.X + Polynomial.C c₀Q := by
    dsimp [Q, c₁Q, c₀Q]; rw [hCD]; simp only [map_add, map_sub, map_mul]; ring
  have hsub : P - Q = Polynomial.C (c₁P - c₁Q) * Polynomial.X + Polynomial.C (c₀P - c₀Q) := by
    rw [hP_exp, hQ_exp]; simp only [map_sub]; ring
  have hPeval : ∀ t s : F, OnTransformedCurve A B t s → α * t + β = s → P.eval t = 0 := by
    intro t s hts hlin; dsimp [P]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    rw [hlin]; rw [onTransformedCurve_iff] at hts; linear_combination -hts
  have hPQ_sub : ∀ u : F, (P - Q).eval u = (c₁P - c₁Q) * u + (c₀P - c₀Q) := by
    intro u; rw [hsub]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hc₁_eq : c₁P - c₁Q = 0 := by
    by_cases ht : t₁ = t₂
    · have hs : s₁ = s₂ := ht_vert ht
      have hα_mul : α * (1 - 2 * A * s₁ * t₁ - 3 * B * s₁ ^ 2) = 3 * t₁ ^ 2 + A * s₁ ^ 2 := by
        rw [hα_def]
        have hden1 : den = 1 - 2 * A * s₁ * t₁ - 3 * B * s₁ ^ 2 := by
          rw [hden_def, ← hs]; ring
        have hnum1 : t₂ ^ 2 + t₁ * t₂ + t₁ ^ 2 + A * s₂ ^ 2 = 3 * t₁ ^ 2 + A * s₁ ^ 2 := by
          rw [← ht, ← hs]; ring
        rw [← hden1, hnum1]; field_simp [hden]
      have hPderiv : P.derivative.eval t₁ = 0 := by
        rw [hP_exp, poly_cubic_derivative]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
        rw [hD₃_def, hC₂_def]
        dsimp [c₁P]
        have hlin₁' : β = s₁ - α * t₁ := by linear_combination hlin₁
        rw [hlin₁']
        linear_combination -hα_mul
      have hQderiv : Q.derivative.eval t₁ = 0 := by
        rw [hQ_exp, poly_cubic_derivative]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
        rw [hCD]
        dsimp [c₁Q]
        rw [← ht]
        ring
      have hRderiv : (P - Q).derivative.eval t₁ = c₁P - c₁Q := by
        rw [hsub]
        simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
          Polynomial.derivative_X, zero_mul, zero_add, mul_one, add_zero, Polynomial.eval_C]
      rw [← hRderiv, Polynomial.derivative_sub, Polynomial.eval_sub, hPderiv, hQderiv, sub_zero]
    · have h1 : (c₁P - c₁Q) * t₁ + (c₀P - c₀Q) = 0 := by
        rw [← hPQ_sub, Polynomial.eval_sub, hPeval t₁ s₁ hc₁ hlin₁]
        dsimp [Q]
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X, sub_self, mul_zero, zero_mul]
      have h2 : (c₁P - c₁Q) * t₂ + (c₀P - c₀Q) = 0 := by
        rw [← hPQ_sub, Polynomial.eval_sub, hPeval t₂ s₂ hc₂ hlin₂]
        dsimp [Q]
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X, sub_self, mul_zero, zero_mul]
      have hmul : (c₁P - c₁Q) * (t₁ - t₂) = 0 := by linear_combination h1 - h2
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr ht)
  have hc₀_eq : c₀P - c₀Q = 0 := by
    have h1 : (c₁P - c₁Q) * t₁ + (c₀P - c₀Q) = 0 := by
      rw [← hPQ_sub, Polynomial.eval_sub, hPeval t₁ s₁ hc₁ hlin₁]
      dsimp [Q]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, sub_self, mul_zero, zero_mul]
    rw [hc₁_eq, zero_mul, zero_add] at h1; exact h1
  apply sub_eq_zero.mp; rw [hsub, hc₁_eq, hc₀_eq]; simp

private lemma transformedCurve_add_coords {F : Type*} [Field F] [DecidableEq F]
    {A B x₁ y₁ x₂ y₂ den α β D₃ C₂ t₃ s₃ : F}
    (hn₁ : (shortCurve A B).toAffine.Nonsingular x₁ y₁)
    (hn₂ : (shortCurve A B).toAffine.Nonsingular x₂ y₂)
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (shortCurve A B).toAffine.negY x₂ y₂))
    (hden_def : den = 1 - A * (1 / y₁ + 1 / y₂) * (x₁ / y₁) -
      B * ((1 / y₂) ^ 2 + (1 / y₁) * (1 / y₂) + (1 / y₁) ^ 2))
    (hden : den ≠ 0)
    (hα_def : α = ((x₂ / y₂) ^ 2 + (x₁ / y₁) * (x₂ / y₂) + (x₁ / y₁) ^ 2 +
      A * (1 / y₂) ^ 2) / den)
    (hlin₁ : α * (x₁ / y₁) + β = 1 / y₁) (hlin₂ : α * (x₂ / y₂) + β = 1 / y₂)
    (ht_vert : x₁ / y₁ = x₂ / y₂ → 1 / y₁ = 1 / y₂)
    (hD₃_def : D₃ = 1 + A * α ^ 2 + B * α ^ 3) (hD₃ : D₃ ≠ 0)
    (hC₂_def : C₂ = 2 * A * α * β + 3 * B * α ^ 2 * β)
    (ht₃_def : t₃ = x₁ / y₁ + x₂ / y₂ + C₂ / D₃)
    (hs₃_def : s₃ = α * t₃ - β) :
    OnTransformedCurve A B t₃ s₃ ∧ β ≠ 0 ∧ s₃ ≠ 0 ∧
      (shortCurve A B).toAffine.addX x₁ x₂
        ((shortCurve A B).toAffine.slope x₁ x₂ y₁ y₂) = t₃ / s₃ ∧
      (shortCurve A B).toAffine.addY x₁ x₂ y₁
        ((shortCurve A B).toAffine.slope x₁ x₂ y₁ y₂) = 1 / s₃ := by
  let t₁ := x₁ / y₁
  let s₁ := 1 / y₁
  let t₂ := x₂ / y₂
  let s₂ := 1 / y₂
  have hs₁0 : s₁ ≠ 0 := one_div_ne_zero hy₁
  have hs₂0 : s₂ ≠ 0 := one_div_ne_zero hy₂
  have hc₁ : OnTransformedCurve A B t₁ s₁ := by
    simpa only [phi_some_eq] using
      phi_mem_transformedCurve (Affine.Point.some x₁ y₁ hn₁) (Or.inr ⟨x₁, y₁, hn₁, rfl, hy₁⟩)
  have hc₂ : OnTransformedCurve A B t₂ s₂ := by
    simpa only [phi_some_eq] using
      phi_mem_transformedCurve (Affine.Point.some x₂ y₂ hn₂) (Or.inr ⟨x₂, y₂, hn₂, rfl, hy₂⟩)
  have hPQ := transformedCurve_cubic_eq hc₁ hc₂ hden_def hden hα_def hlin₁ hlin₂ ht_vert
    hD₃_def hD₃ hC₂_def ht₃_def
  set P : Polynomial F :=
    Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X * (Polynomial.C α * Polynomial.X +
      Polynomial.C β) ^ 2 +
    Polynomial.C B * (Polynomial.C α * Polynomial.X + Polynomial.C β) ^ 3 -
    (Polynomial.C α * Polynomial.X + Polynomial.C β)
  set Q : Polynomial F :=
    Polynomial.C D₃ * (Polynomial.X - Polynomial.C t₁) * (Polynomial.X - Polynomial.C t₂) *
      (Polynomial.X + Polynomial.C t₃)
  have hc₃ : OnTransformedCurve A B t₃ s₃ := by
    have hPe := congrArg (Polynomial.eval (-t₃)) hPQ
    have hQe : Q.eval (-t₃) = 0 := by
      dsimp [Q]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, neg_add_cancel, mul_zero]
    rw [hQe] at hPe
    dsimp [P] at hPe
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hPe
    have hs₃_neg : α * (-t₃) + β = -s₃ := by rw [hs₃_def]; ring
    rw [hs₃_neg] at hPe
    rw [onTransformedCurve_iff]
    linear_combination hPe
  have hβ0 : β ≠ 0 := by
    intro hβ
    have hαx₁ : α * x₁ = 1 := by
      have h := hlin₁
      rw [hβ, add_zero] at h
      field_simp [hy₁] at h ⊢
      exact h
    have hαx₂ : α * x₂ = 1 := by
      have h := hlin₂
      rw [hβ, add_zero] at h
      field_simp [hy₂] at h ⊢
      exact h
    have hα0 : α ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hαx₁; exact zero_ne_one hαx₁
    have hx₁0 : x₁ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hαx₁; exact zero_ne_one hαx₁
    have hx₁₂ : x₁ = x₂ := mul_left_cancel₀ hα0 (hαx₁.trans hαx₂.symm)
    have ht₁0 : t₁ ≠ 0 := div_ne_zero hx₁0 hy₁
    have ht₂0 : t₂ ≠ 0 := div_ne_zero (hx₁₂ ▸ hx₁0) hy₂
    have ht₃_eq : t₃ = t₁ + t₂ := by dsimp [t₁, t₂]; rw [ht₃_def, hC₂_def, hβ]; simp
    have hPe := congrArg (Polynomial.eval 0) hPQ
    have hP0 : P.eval 0 = 0 := by
      dsimp [P]
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, hβ]
      ring
    rw [hP0] at hPe
    dsimp [Q] at hPe
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, zero_sub, zero_add, ht₃_eq] at hPe
    have ht12 : t₁ + t₂ = 0 := by
      rcases mul_eq_zero.mp hPe.symm with h | h
      · rcases mul_eq_zero.mp h with h' | h'
        · rcases mul_eq_zero.mp h' with hD | ht1
          · exact absurd hD hD₃
          · exact absurd (neg_eq_zero.mp ht1) ht₁0
        · exact absurd (neg_eq_zero.mp h') ht₂0
      · exact h
    have hy12 : y₁ = (shortCurve A B).toAffine.negY x₂ y₂ := by
      simp only [Affine.negY, shortCurve_a₁, shortCurve_a₃, zero_mul, sub_zero]
      dsimp [t₁, t₂] at ht12
      rw [← hx₁₂] at ht12
      field_simp [hy₁, hy₂] at ht12
      have hxy0 : x₁ * (y₂ + y₁) = 0 := by linear_combination ht12
      have hy0 := (mul_eq_zero.mp hxy0).resolve_left hx₁0
      linear_combination hy0
    exact hxy ⟨hx₁₂, hy12⟩
  have hs₃0 : s₃ ≠ 0 := by
    intro hs₃
    have htc := hc₃
    rw [onTransformedCurve_iff, hs₃] at htc
    have ht30 : t₃ = 0 := eq_zero_of_pow_eq_zero (by linear_combination -htc : t₃ ^ 3 = 0)
    rw [hs₃, ht30, mul_zero, zero_sub] at hs₃_def
    exact hβ0 (neg_eq_zero.mp hs₃_def.symm)
  let W := (shortCurve A B).toAffine
  have hslope : W.slope x₁ x₂ y₁ y₂ = -α / β := by
    by_cases hx : x₁ = x₂
    · have hney : y₁ ≠ W.negY x₂ y₂ := fun h ↦ hxy ⟨hx, h⟩
      have hnegY : W.negY x₂ y₂ = -y₂ := by simp [W, Affine.negY]
      have hy_eq : y₁ = y₂ := by
        have he₁ := (shortCurve_equation_iff A B x₁ y₁).mp hn₁.left
        have he₂ := (shortCurve_equation_iff A B x₂ y₂).mp hn₂.left
        have hsq : (y₁ - y₂) * (y₁ + y₂) = 0 := by rw [hx] at he₁; linear_combination he₁ - he₂
        rw [hnegY] at hney
        have hne : y₁ + y₂ ≠ 0 := fun h ↦ hney (eq_neg_of_add_eq_zero_left h)
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right hne)
      have ht : t₁ = t₂ := by dsimp [t₁, t₂]; rw [hx, hy_eq]
      have hs : s₁ = s₂ := by dsimp [s₁, s₂]; rw [hy_eq]
      have hα_mul : α * (1 - 2 * A * s₁ * t₁ - 3 * B * s₁ ^ 2) = 3 * t₁ ^ 2 + A * s₁ ^ 2 := by
        rw [hα_def]
        have hden1 : den = 1 - 2 * A * s₁ * t₁ - 3 * B * s₁ ^ 2 := by
          rw [hden_def]
          change 1 - A * (s₁ + s₂) * t₁ - B * (s₂ ^ 2 + s₁ * s₂ + s₁ ^ 2) = _
          rw [← hs]; ring
        have hnum1 : t₂ ^ 2 + t₁ * t₂ + t₁ ^ 2 + A * s₂ ^ 2 = 3 * t₁ ^ 2 + A * s₁ ^ 2 := by
          rw [← ht, ← hs]; ring
        rw [← hden1]; change (t₂ ^ 2 + t₁ * t₂ + t₁ ^ 2 + A * s₂ ^ 2) / den * den = _
        rw [hnum1]; field_simp [hden]
      rw [Affine.slope_of_Y_ne hx hney]
      simp only [W, Affine.negY, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄,
        zero_mul, sub_zero, mul_zero, add_zero, sub_neg_eq_add]
      have h2y₁ : y₁ + y₁ ≠ 0 := by
        rw [hnegY, ← hy_eq] at hney; intro h; apply hney; linear_combination h
      have hc₁_eq := (onTransformedCurve_iff A B t₁ s₁).mp hc₁
      have hβ_eq : β = s₁ - α * t₁ := eq_sub_of_add_eq' hlin₁
      rw [div_eq_div_iff h2y₁ hβ0]
      have hx₁t : x₁ = t₁ / s₁ := by dsimp [t₁, s₁]; field_simp [hy₁]
      have hy₁s : y₁ = 1 / s₁ := by dsimp [s₁]; rw [one_div_one_div]
      rw [hx₁t, hy₁s, hβ_eq]; field_simp [hs₁0]
      linear_combination -s₁ * hα_mul + 3 * α * hc₁_eq
    · rw [Affine.slope_of_X_ne hx, div_eq_div_iff (sub_ne_zero.mpr hx) hβ0]
      have hx₁t : x₁ = t₁ / s₁ := by dsimp [t₁, s₁]; field_simp [hy₁]
      have hx₂t : x₂ = t₂ / s₂ := by dsimp [t₂, s₂]; field_simp [hy₂]
      have hy₁s : y₁ = 1 / s₁ := by dsimp [s₁]; rw [one_div_one_div]
      have hy₂s : y₂ = 1 / s₂ := by dsimp [s₂]; rw [one_div_one_div]
      rw [hx₁t, hx₂t, hy₁s, hy₂s]; field_simp [hs₁0, hs₂0]
      have hs₁_eq : s₁ = α * t₁ + β := hlin₁.symm
      have hs₂_eq : s₂ = α * t₂ + β := hlin₂.symm
      rw [hs₁_eq, hs₂_eq]; ring
  have haddX : W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) = t₃ / s₃ := by
    rw [hslope, Affine.addX]
    simp only [W, shortCurve_a₁, shortCurve_a₂, zero_mul, add_zero, sub_zero]
    by_cases hα0 : α = 0
    · have hs₁_eq : s₁ = β := by change 1 / y₁ = β; rw [← hlin₁, hα0, zero_mul, zero_add]
      have hs₂_eq : s₂ = β := by change 1 / y₂ = β; rw [← hlin₂, hα0, zero_mul, zero_add]
      have hs₃_eq : s₃ = -β := by rw [hs₃_def, hα0, zero_mul, zero_sub]
      have ht₃_eq : t₃ = t₁ + t₂ := by dsimp [t₁, t₂]; rw [ht₃_def, hC₂_def, hα0]; simp
      have hx₁t : x₁ = t₁ / β := by
        dsimp [t₁]; rw [← hs₁_eq]; dsimp [s₁]; field_simp [hy₁]
      have hx₂t : x₂ = t₂ / β := by
        dsimp [t₂]; rw [← hs₂_eq]; dsimp [s₂]; field_simp [hy₂]
      rw [hα0, neg_zero, zero_div, zero_pow two_ne_zero, zero_sub, hx₁t, hx₂t, hs₃_eq, ht₃_eq]
      field_simp [hβ0]; ring
    · let u : F := -β / α
      have hαu : α * u + β = 0 := by dsimp [u]; field_simp [hα0]; ring
      have hPe := congrArg (Polynomial.eval u) hPQ
      have hPu : P.eval u = u ^ 3 := by
        dsimp [P]
        simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, hαu]
        ring
      have hut₁ : u - t₁ = -s₁ / α := by
        have h : s₁ = α * t₁ + β := hlin₁.symm
        dsimp [u]; field_simp [hα0]; linear_combination h
      have hut₂ : u - t₂ = -s₂ / α := by
        have h : s₂ = α * t₂ + β := hlin₂.symm
        dsimp [u]; field_simp [hα0]; linear_combination h
      have hut₃ : u + t₃ = s₃ / α := by
        dsimp [u]; field_simp [hα0]; linear_combination -hs₃_def
      have hprod : D₃ * s₁ * s₂ * s₃ = -β ^ 3 := by
        rw [hPu] at hPe
        dsimp [Q] at hPe
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X, hut₁, hut₂, hut₃] at hPe
        have hPe' : (-β / α) ^ 3 = D₃ * (-s₁ / α) * (-s₂ / α) * (s₃ / α) := hPe
        field_simp [hα0] at hPe'
        linear_combination -hPe'
      have hPder : P.derivative.eval u = 3 * u ^ 2 - α := by
        have hP_exp : P = Polynomial.C D₃ * Polynomial.X ^ 3 + Polynomial.C C₂ * Polynomial.X ^ 2 +
            Polynomial.C (A * β ^ 2 + 3 * B * α * β ^ 2 - α) * Polynomial.X +
            Polynomial.C (B * β ^ 3 - β) := by
          dsimp [P]; rw [poly_linear_sq, poly_linear_cube, hD₃_def, hC₂_def]
          simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]; ring
        rw [hP_exp, poly_cubic_derivative]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
        rw [hD₃_def, hC₂_def]
        dsimp [u]
        field_simp [hα0]; ring
      have hQder : Q.derivative.eval u = D₃ * (-s₂ * s₃ - s₁ * s₃ + s₁ * s₂) / α ^ 2 := by
        have hCD : C₂ = D₃ * (t₃ - t₁ - t₂) := by
          dsimp [t₁, t₂]; rw [ht₃_def]; field_simp [hD₃]; ring
        have hQ_exp : Q = Polynomial.C D₃ * Polynomial.X ^ 3 + Polynomial.C C₂ * Polynomial.X ^ 2 +
            Polynomial.C (D₃ * (t₁ * t₂ - (t₁ + t₂) * t₃)) * Polynomial.X +
            Polynomial.C (D₃ * (t₁ * t₂ * t₃)) := by
          dsimp [Q]; rw [hCD]; simp only [map_add, map_sub, map_mul]; ring
        rw [hQ_exp, poly_cubic_derivative]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
        rw [hCD]
        have hs₁' : s₁ = α * t₁ + β := hlin₁.symm
        have hs₂' : s₂ = α * t₂ + β := hlin₂.symm
        rw [hs₁', hs₂', hs₃_def]
        dsimp [u]
        field_simp [hα0]; ring
      have hderiv : 3 * β ^ 2 - α ^ 3 = D₃ * (-s₂ * s₃ - s₁ * s₃ + s₁ * s₂) := by
        have hde := congrArg (fun f : Polynomial F ↦ f.derivative.eval u) hPQ
        rw [hPder, hQder] at hde
        dsimp [u] at hde
        field_simp [hα0] at hde
        linear_combination hde
      have hx₁t : x₁ = t₁ / s₁ := by dsimp [t₁, s₁]; field_simp [hy₁]
      have hx₂t : x₂ = t₂ / s₂ := by dsimp [t₂, s₂]; field_simp [hy₂]
      rw [hx₁t, hx₂t]
      have htot : D₃ * s₁ * s₂ * s₃ * β ^ 2 * α ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hD₃ hs₁0) hs₂0) hs₃0)
          (pow_ne_zero 2 hβ0)) hα0
      apply mul_left_cancel₀ htot
      have ht1_eq : α * t₁ = s₁ - β := by linear_combination hlin₁
      have ht2_eq : α * t₂ = s₂ - β := by linear_combination hlin₂
      have ht3_eq : α * t₃ = s₃ + β := by linear_combination -hs₃_def
      have hzero : (-β ^ 3) * α ^ 3 - D₃ * β ^ 2 * (s₂ * s₃ * (s₁ - β) + s₁ * s₃ * (s₂ - β)) -
          D₃ * β ^ 2 * (s₁ * s₂ * (s₃ + β)) =
          -β ^ 3 * (α ^ 3 + D₃ * (-s₂ * s₃ - s₁ * s₃ + s₁ * s₂)) -
            3 * β ^ 2 * (D₃ * s₁ * s₂ * s₃) := by
        ring
      calc
        D₃ * s₁ * s₂ * s₃ * β ^ 2 * α * ((-α / β) ^ 2 - t₁ / s₁ - t₂ / s₂)
          = D₃ * s₁ * s₂ * s₃ * α ^ 3 -
              D₃ * β ^ 2 * (s₂ * s₃ * (α * t₁) + s₁ * s₃ * (α * t₂)) := by
            field_simp [hs₁0, hs₂0, hβ0]; ring
        _ = (-β ^ 3) * α ^ 3 - D₃ * β ^ 2 * (s₂ * s₃ * (s₁ - β) + s₁ * s₃ * (s₂ - β)) := by
            rw [hprod, ht1_eq, ht2_eq]
        _ = D₃ * β ^ 2 * (s₁ * s₂ * (s₃ + β)) := by
            apply sub_eq_zero.mp
            rw [hzero, hprod, ← hderiv]
            ring
        _ = D₃ * β ^ 2 * (s₁ * s₂ * (α * t₃)) := by rw [ht3_eq]
        _ = D₃ * s₁ * s₂ * s₃ * β ^ 2 * α * (t₃ / s₃) := by
            field_simp [hs₃0]
  have haddY : W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂) = 1 / s₃ := by
    rw [Affine.addY, Affine.negAddY, haddX, hslope]
    simp only [W, Affine.negY, shortCurve_a₁, shortCurve_a₃, zero_mul, sub_zero]
    have hx₁t : x₁ = t₁ / s₁ := by dsimp [t₁, s₁]; field_simp [hy₁]
    have hy₁s : y₁ = 1 / s₁ := by dsimp [s₁]; rw [one_div_one_div]
    rw [hx₁t, hy₁s]
    field_simp [hs₁0, hs₃0, hβ0]
    have h1 : α * t₃ = s₃ + β := by linear_combination -hs₃_def
    have h2 : α * t₁ = s₁ - β := by linear_combination hlin₁
    have hcalc : -(-(α * (t₃ * s₁ - s₃ * t₁)) + β * s₃) =
        s₁ * (α * t₃) - s₃ * (α * t₁) - β * s₃ := by ring
    rw [hcalc, h1, h2]
    ring
  exact ⟨hc₃, hβ0, hs₃0, haddX, haddY⟩

/-- For `1 ≤ r` and `P₁, P₂ ∈ E_r`, the sum `P₁ + P₂` lies in `E_r` and
`t(P₁ + P₂) ≡ t(P₁) + t(P₂) (mod p^{5r})`, where `t(Q) = (phi Q).1` (`main.tex:382-412`,
`725-760`). -/
theorem filtrationE_add_spec {d : ℕ} [NeZero d] {A B : 𝓞 (KField d)}
    {p : 𝓞 (KField d)} (hp : Prime p) {r : ℕ} (hr : 1 ≤ r)
    {P₁ P₂ : (shortCurve (A : KField d) (B : KField d)).toAffine.Point}
    (hP₁ : P₁ ∈ filtrationE A B hp r) (hP₂ : P₂ ∈ filtrationE A B hp r) :
    P₁ + P₂ ∈ filtrationE A B hp r ∧
      ((phi (P₁ + P₂)).1 - ((phi P₁).1 + (phi P₂).1) = 0 ∨
        5 * (r : ℤ) ≤ pAdicVal hp ((phi (P₁ + P₂)).1 - ((phi P₁).1 + (phi P₂).1))) := by
  classical
  by_cases h1 : P₁ = 0
  · subst h1; simpa [zero_add, phi_zero_eq] using hP₂
  by_cases h2 : P₂ = 0
  · subst h2; simpa [add_zero, phi_zero_eq] using hP₁
  by_cases h12 : P₁ + P₂ = 0
  · refine ⟨h12 ▸ zero_mem_filtrationE A B hp r, Or.inl ?_⟩
    have hP2_eq : P₂ = -P₁ := eq_neg_of_add_eq_zero_right h12
    rw [h12, hP2_eq, phi_neg, phi_zero_eq]; ring
  rw [mem_filtrationE_iff] at hP₁ hP₂
  rcases hP₁ with rfl | ⟨x₁, y₁, hn₁, rfl, hx₁0, hy₁0, hx₁, hy₁⟩
  · exact absurd rfl h1
  rcases hP₂ with rfl | ⟨x₂, y₂, hn₂, rfl, hx₂0, hy₂0, hx₂, hy₂⟩
  · exact absurd rfl h2
  have hP₁_mem : Affine.Point.some x₁ y₁ hn₁ ∈ filtrationE A B hp r := by
    rw [mem_filtrationE_iff]; exact Or.inr ⟨x₁, y₁, hn₁, rfl, hx₁0, hy₁0, hx₁, hy₁⟩
  have hP₂_mem : Affine.Point.some x₂ y₂ hn₂ ∈ filtrationE A B hp r := by
    rw [mem_filtrationE_iff]; exact Or.inr ⟨x₂, y₂, hn₂, rfl, hx₂0, hy₂0, hx₂, hy₂⟩
  obtain ⟨ht₁_val, hs₁_val⟩ := phi_mem_pAdicVal_of_mem_filtrationE hp hP₁_mem
  obtain ⟨ht₂_val, hs₂_val⟩ := phi_mem_pAdicVal_of_mem_filtrationE hp hP₂_mem
  have hline := transformedCurve_line_coeffs_mem_pAdicVal hp hr hP₁_mem hP₂_mem
  simp only [phi_some_eq] at ht₁_val hs₁_val ht₂_val hs₂_val hline
  rcases hline with ⟨hden, hlin₁, hlin₂, hα_val, hβ_val⟩
  let t₁ := x₁ / y₁
  let s₁ := 1 / y₁
  let t₂ := x₂ / y₂
  let s₂ := 1 / y₂
  have hxy : ¬(x₁ = x₂ ∧ y₁ = (shortCurve (A : KField d) (B : KField d)).toAffine.negY x₂ y₂) :=
    fun ⟨hx, hy⟩ ↦ h12 (Affine.Point.add_of_Y_eq hx hy)
  have ht_vert : t₁ = t₂ → s₁ = s₂ := fun ht ↦ by
    have hc₁ := phi_mem_transformedCurve_of_mem_filtrationE hp hP₁_mem
    have hc₂ := phi_mem_transformedCurve_of_mem_filtrationE hp hP₂_mem
    simp only [phi_some_eq] at hc₁ hc₂
    change OnTransformedCurve (A : KField d) (B : KField d) t₂ s₂ at hc₂
    rw [← ht] at hc₂
    exact transformedCurve_vertical_unique hp hc₁ hc₂
      (zero_or_le_pAdicVal_mono hp (n := 1) (by omega) ht₁_val)
      (zero_or_le_pAdicVal_mono hp (n := 1) (by omega) hs₁_val)
      (zero_or_le_pAdicVal_mono hp (n := 1) (by omega) hs₂_val)
  suffices hmain : ∀ (den α β D₃ C₂ t₃ s₃ : KField d),
      den = 1 - (A : KField d) * (s₁ + s₂) * t₁ -
        (B : KField d) * (s₂ ^ 2 + s₁ * s₂ + s₁ ^ 2) →
      pAdicVal hp den = 0 ∧ den ≠ 0 →
      α = (t₂ ^ 2 + t₁ * t₂ + t₁ ^ 2 + (A : KField d) * s₂ ^ 2) / den →
      β = s₁ - α * t₁ →
      α * t₁ + β = s₁ → α * t₂ + β = s₂ →
      (α = 0 ∨ 2 * (r : ℤ) ≤ pAdicVal hp α) →
      (β = 0 ∨ 3 * (r : ℤ) ≤ pAdicVal hp β) →
      D₃ = 1 + (A : KField d) * α ^ 2 + (B : KField d) * α ^ 3 →
      C₂ = 2 * (A : KField d) * α * β + 3 * (B : KField d) * α ^ 2 * β →
      t₃ = t₁ + t₂ + C₂ / D₃ →
      s₃ = α * t₃ - β →
      Affine.Point.some x₁ y₁ hn₁ + Affine.Point.some x₂ y₂ hn₂ ∈ filtrationE A B hp r ∧
        ((phi (Affine.Point.some x₁ y₁ hn₁ + Affine.Point.some x₂ y₂ hn₂)).1 -
          (t₁ + t₂) = 0 ∨
          5 * (r : ℤ) ≤ pAdicVal hp
            ((phi (Affine.Point.some x₁ y₁ hn₁ + Affine.Point.some x₂ y₂ hn₂)).1 -
              (t₁ + t₂))) by
    simpa only [phi_some_eq] using hmain _ _ _ _ _ _ _ rfl hden rfl rfl hlin₁ hlin₂ hα_val hβ_val
      rfl rfl rfl rfl
  intro den α β D₃ C₂ t₃ s₃ hden_def hden hα_def _ hlin₁ hlin₂ hα_val hβ_val
    hD₃_def hC₂_def ht₃_def hs₃_def
  have hα2 : α ^ 2 = 0 ∨ 1 ≤ pAdicVal hp (α ^ 2) := by
    have h := zero_or_le_pAdicVal_pow hp hα_val 2
    rw [show ((2 : ℕ) : ℤ) * (2 * (r : ℤ)) = 4 * (r : ℤ) by ring] at h
    exact zero_or_le_pAdicVal_mono hp (n := 1) (by omega) h
  have hα3 : α ^ 3 = 0 ∨ 1 ≤ pAdicVal hp (α ^ 3) := by
    have h := zero_or_le_pAdicVal_pow hp hα_val 3
    rw [show ((3 : ℕ) : ℤ) * (2 * (r : ℤ)) = 6 * (r : ℤ) by ring] at h
    exact zero_or_le_pAdicVal_mono hp (n := 1) (by omega) h
  have hD₃ : pAdicVal hp D₃ = 0 ∧ D₃ ≠ 0 := by
    rw [show D₃ = 1 + ((A : KField d) * α ^ 2 + (B : KField d) * α ^ 3) by rw [hD₃_def]; ring]
    exact pAdicVal_eq_zero_of_one_add hp (zero_or_le_pAdicVal_add hp
      (zero_or_le_pAdicVal_mul_ringOfIntegers hp A hα2)
      (zero_or_le_pAdicVal_mul_ringOfIntegers hp B hα3))
  obtain ⟨_, _, hs₃0, haddX, haddY⟩ :=
    transformedCurve_add_coords hn₁ hn₂ hy₁0 hy₂0 hxy hden_def hden.2 hα_def hlin₁ hlin₂
      ht_vert hD₃_def hD₃.2 hC₂_def ht₃_def hs₃_def
  have hC₂_val : C₂ = 0 ∨ 5 * (r : ℤ) ≤ pAdicVal hp C₂ := by
    have hαβ := zero_or_le_pAdicVal_mul hp hα_val hβ_val
    rw [show 2 * (r : ℤ) + 3 * (r : ℤ) = 5 * (r : ℤ) by ring] at hαβ
    have h1_val : 2 * (A : KField d) * α * β = 0 ∨
        5 * (r : ℤ) ≤ pAdicVal hp (2 * (A : KField d) * α * β) := by
      have h2 := zero_or_le_pAdicVal_mul hp (m := 0)
        (Or.inr (pAdicVal_intCast_nonneg hp 2)) (zero_or_le_pAdicVal_mul_ringOfIntegers hp A hαβ)
      rw [zero_add, show ((2 : ℤ) : KField d) * ((A : KField d) * (α * β)) =
        2 * (A : KField d) * α * β by push_cast; ring] at h2
      exact h2
    have hα2r : α ^ 2 = 0 ∨ 4 * (r : ℤ) ≤ pAdicVal hp (α ^ 2) := by
      have h := zero_or_le_pAdicVal_pow hp hα_val 2
      rwa [show ((2 : ℕ) : ℤ) * (2 * (r : ℤ)) = 4 * (r : ℤ) by ring] at h
    have hα2β := zero_or_le_pAdicVal_mul hp hα2r hβ_val
    rw [show 4 * (r : ℤ) + 3 * (r : ℤ) = 7 * (r : ℤ) by ring] at hα2β
    have h2_val : 3 * (B : KField d) * α ^ 2 * β = 0 ∨
        5 * (r : ℤ) ≤ pAdicVal hp (3 * (B : KField d) * α ^ 2 * β) := by
      have h3 := zero_or_le_pAdicVal_mul hp (m := 0)
        (Or.inr (pAdicVal_intCast_nonneg hp 3))
        (zero_or_le_pAdicVal_mul_ringOfIntegers hp B hα2β)
      rw [zero_add, show ((3 : ℤ) : KField d) * ((B : KField d) * (α ^ 2 * β)) =
        3 * (B : KField d) * α ^ 2 * β by push_cast; ring] at h3
      exact zero_or_le_pAdicVal_mono hp (n := 5 * (r : ℤ)) (by omega) h3
    rw [hC₂_def]
    exact zero_or_le_pAdicVal_add hp h1_val h2_val
  have hCD_val : C₂ / D₃ = 0 ∨ 5 * (r : ℤ) ≤ pAdicVal hp (C₂ / D₃) :=
    zero_or_le_pAdicVal_div_unit hp hC₂_val hD₃.2 hD₃.1
  have ht₃_val : t₃ = 0 ∨ (r : ℤ) ≤ pAdicVal hp t₃ := by
    rw [ht₃_def]
    exact zero_or_le_pAdicVal_add hp (zero_or_le_pAdicVal_add hp ht₁_val ht₂_val)
      (zero_or_le_pAdicVal_mono hp (n := (r : ℤ)) (by omega) hCD_val)
  have hs₃_val : s₃ = 0 ∨ 3 * (r : ℤ) ≤ pAdicVal hp s₃ := by
    have h := zero_or_le_pAdicVal_mul hp hα_val ht₃_val
    rw [show 2 * (r : ℤ) + (r : ℤ) = 3 * (r : ℤ) by ring] at h
    rw [hs₃_def]
    exact zero_or_le_pAdicVal_sub hp h hβ_val
  have hs₃_ge : 3 * (r : ℤ) ≤ pAdicVal hp s₃ := hs₃_val.resolve_left hs₃0
  rw [Affine.Point.add_some (h₁ := hn₁) (h₂ := hn₂) hxy]
  have hy₃0 : (shortCurve (A : KField d) (B : KField d)).toAffine.addY x₁ x₂ y₁
      ((shortCurve (A : KField d) (B : KField d)).toAffine.slope x₁ x₂ y₁ y₂) ≠ 0 := by
    rw [haddY]; exact one_div_ne_zero hs₃0
  have hphi_x : (t₃ / s₃) / (1 / s₃) = t₃ := by field_simp [hs₃0]
  have hphi_y : 1 / (1 / s₃) = s₃ := one_div_one_div s₃
  refine ⟨?_, ?_⟩
  · refine (mem_filtrationE_iff_pAdicVal_s_and_t hp hr hy₃0).1.mpr ?_
    rw [phi_some_eq, haddX, haddY, hphi_y]
    exact hs₃_ge
  · rw [phi_some_eq, haddX, haddY, hphi_x]
    have hdiff : t₃ - (t₁ + t₂) = C₂ / D₃ := by rw [ht₃_def]; ring
    rw [hdiff]
    exact hCD_val

/-- For `1 ≤ r`, the filtration `E_r` is an additive subgroup of `E(ℚ(√(-d)))`
(`main.tex:382-384`, `725-727`). -/
def filtrationE_addSubgroup {d : ℕ} [NeZero d] (A B : 𝓞 (KField d))
    {p : 𝓞 (KField d)} (hp : Prime p) {r : ℕ} (hr : 1 ≤ r) :
    AddSubgroup (shortCurve (A : KField d) (B : KField d)).toAffine.Point where
  carrier := filtrationE A B hp r
  zero_mem' := zero_mem_filtrationE A B hp r
  add_mem' h₁ h₂ := (filtrationE_add_spec hp hr h₁ h₂).1
  neg_mem' h := neg_mem_filtrationE hp h

@[simp]
theorem coe_filtrationE_addSubgroup {d : ℕ} [NeZero d] (A B : 𝓞 (KField d))
    {p : 𝓞 (KField d)} (hp : Prime p) {r : ℕ} (hr : 1 ≤ r) :
    (filtrationE_addSubgroup A B hp hr :
      Set (shortCurve (A : KField d) (B : KField d)).toAffine.Point) =
      filtrationE A B hp r := by
  dsimp [filtrationE_addSubgroup]

theorem mem_filtrationE_addSubgroup {d : ℕ} [NeZero d] {A B : 𝓞 (KField d)}
    {p : 𝓞 (KField d)} (hp : Prime p) {r : ℕ} (hr : 1 ≤ r)
    {P : (shortCurve (A : KField d) (B : KField d)).toAffine.Point} :
    P ∈ filtrationE_addSubgroup A B hp hr ↔ P ∈ filtrationE A B hp r := by
  change P ∈ (filtrationE_addSubgroup A B hp hr :
    Set (shortCurve (A : KField d) (B : KField d)).toAffine.Point) ↔ _
  rw [coe_filtrationE_addSubgroup]

/-- For `1 ≤ r`, the image `E'_r = φ(E_r)` contains `(0, 0)` and is closed under addition and
negation transported from `E` (`main.tex:382-384`, `725-727`). -/
theorem phi_image_filtrationE_group_closure {d : ℕ} [NeZero d] {A B : 𝓞 (KField d)}
    {p : 𝓞 (KField d)} (hp : Prime p) {r : ℕ} (hr : 1 ≤ r) :
    (0, 0) ∈ phi '' filtrationE A B hp r ∧
    (∀ P₁ ∈ filtrationE A B hp r, ∀ P₂ ∈ filtrationE A B hp r,
      phi (P₁ + P₂) ∈ phi '' filtrationE A B hp r) ∧
    (∀ P ∈ filtrationE A B hp r, phi (-P) ∈ phi '' filtrationE A B hp r) :=
  ⟨⟨0, zero_mem_filtrationE A B hp r, phi_zero_eq _ _⟩,
    fun P₁ h₁ P₂ h₂ ↦ ⟨P₁ + P₂, (filtrationE_add_spec hp hr h₁ h₂).1, rfl⟩,
    fun P h ↦ ⟨-P, neg_mem_filtrationE hp h, rfl⟩⟩

/-- For `1 ≤ r` and `P ∈ E_r`, every natural multiple `n • P` belongs to `E_r`. -/
theorem nsmul_mem_filtrationE {d : ℕ} [NeZero d] {A B : 𝓞 (KField d)}
    {p : 𝓞 (KField d)} (hp : Prime p) {r : ℕ} (hr : 1 ≤ r)
    {P : (shortCurve (A : KField d) (B : KField d)).toAffine.Point}
    (hP : P ∈ filtrationE A B hp r) (n : ℕ) :
    n • P ∈ filtrationE A B hp r :=
  (filtrationE_addSubgroup A B hp hr).nsmul_mem hP n

/-- For `1 ≤ r`, `P ∈ E_r`, and `n : ℕ`, `t(n • P) ≡ n * t(P) (mod p^{5r})`
(`main.tex:401-413`, `751-760`). -/
theorem filtrationE_nsmul_t_congruence {d : ℕ} [NeZero d] {A B : 𝓞 (KField d)}
    {p : 𝓞 (KField d)} (hp : Prime p) {r : ℕ} (hr : 1 ≤ r)
    {P : (shortCurve (A : KField d) (B : KField d)).toAffine.Point}
    (hP : P ∈ filtrationE A B hp r) (n : ℕ) :
    (phi (n • P)).1 - (n : KField d) * (phi P).1 = 0 ∨
      5 * (r : ℤ) ≤ pAdicVal hp ((phi (n • P)).1 - (n : KField d) * (phi P).1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul]
    have hadd := (filtrationE_add_spec hp hr (nsmul_mem_filtrationE hp hr hP n) hP).2
    have hsum := zero_or_le_pAdicVal_add hp hadd ih
    have heq : ((phi (n • P + P)).1 - ((phi (n • P)).1 + (phi P).1)) +
        ((phi (n • P)).1 - (n : KField d) * (phi P).1) =
        (phi (n • P + P)).1 - ((n + 1 : ℕ) : KField d) * (phi P).1 := by
      push_cast; ring
    rwa [heq] at hsum

end FiltrationGroup

/-! ### 3. Torsion-Freeness of `E₁` (`main.tex:401-413`, `751-760`) -/

section TorsionFree

/-- Any rational prime `q : ℕ` has `p`-adic valuation at most `2` at every prime `p ∈ 𝓞 K`
because `N(⟨p⟩)^k ∣ N(⟨q⟩) = q^2` and `N(⟨p⟩) > 1`. -/
theorem pAdicVal_natPrime_le_two {d : ℕ} [NeZero d] {p : 𝓞 (KField d)} (hp : Prime p)
    {q : ℕ} (hq : q.Prime) :
    pAdicVal hp (q : KField d) ≤ 2 := by
  have hq_ne : (q : KField d) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hq_coe : (q : KField d) = algebraMap (𝓞 (KField d)) (KField d) (q : 𝓞 (KField d)) := by
    simp
  have hnonneg : 0 ≤ pAdicVal hp (q : KField d) := by
    rw [hq_coe]
    exact pAdicVal_algebraMap_nonneg hp (q : 𝓞 (KField d))
  set k : ℕ := (pAdicVal hp (q : KField d)).natAbs
  have hk_eq : (k : ℤ) = pAdicVal hp (q : KField d) := Int.natAbs_of_nonneg hnonneg
  by_cases hk0 : k = 0
  · omega
  have hval : (primeSpectrum hp).valuation (KField d)
      (algebraMap (𝓞 (KField d)) (KField d) (q : 𝓞 (KField d))) ≤ WithZero.exp (-(k : ℤ)) := by
    rw [← hq_coe]
    exact (valuation_le_exp_neg_iff_le_pAdicVal hp hq_ne (k : ℤ)).mpr hk_eq.le
  rw [HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_le_pow_iff_mem, primeSpectrum_asIdeal] at hval
  have hle : Ideal.span {(q : 𝓞 (KField d))} ≤ Ideal.span {p} ^ k :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hval)
  have hdvd : Ideal.absNorm (Ideal.span {p}) ^ k ∣
      Ideal.absNorm (Ideal.span {(q : 𝓞 (KField d))}) := by
    rw [← map_pow]
    exact Ideal.absNorm_dvd_absNorm_of_le hle
  have hnorm_q : Ideal.absNorm (Ideal.span {(q : 𝓞 (KField d))}) = q ^ 2 := by
    rw [Ideal.absNorm_span_singleton]
    have hqZ : (q : 𝓞 (KField d)) = algebraMap ℤ (𝓞 (KField d)) (q : ℤ) := by simp
    rw [hqZ, Algebra.norm_algebraMap, RingOfIntegers.rank]
    have hfr : Module.finrank ℚ (KField d) = 2 := QuadraticAlgebra.finrank_eq_two _ _
    rw [hfr, ← Nat.cast_pow, Int.natAbs_natCast]
  rw [hnorm_q] at hdvd
  set a := Ideal.absNorm (Ideal.span {p})
  have ha_ne1 : a ≠ 1 := by
    intro ha1
    have htop : Ideal.span {p} = ⊤ := Ideal.absNorm_eq_one_iff.mp ha1
    exact hp.not_isUnit (Ideal.span_singleton_eq_top.mp htop)
  have ha_dvd : a ∣ q ^ 2 := dvd_trans (dvd_pow_self a hk0) hdvd
  obtain ⟨i, hi_le, hi_eq⟩ := (Nat.dvd_prime_pow hq).mp ha_dvd
  have hi_pos : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [pow_zero] at hi_eq; exact absurd hi_eq ha_ne1
    · exact hi
  have hq_pow : q ^ (i * k) ∣ q ^ 2 := by
    rw [pow_mul, ← hi_eq]; exact hdvd
  have hik_le : i * k ≤ 2 :=
    (Nat.pow_le_pow_iff_right hq.one_lt).mp (Nat.le_of_dvd (pow_pos hq.pos 2) hq_pow)
  have hk_le : k ≤ 2 := le_trans (Nat.le_mul_of_pos_left k hi_pos) hik_le
  omega

/-- `E₁` has no nontrivial torsion points (`main.tex:401-413`, `751-760`). -/
theorem filtrationE_one_torsion_free {d : ℕ} [NeZero d] {A B : 𝓞 (KField d)}
    {p : 𝓞 (KField d)} (hp : Prime p)
    {P : (shortCurve (A : KField d) (B : KField d)).toAffine.Point}
    (hP : P ∈ filtrationE A B hp 1) (hfin : IsOfFinAddOrder P) :
    P = 0 := by
  by_contra hP0
  set m := addOrderOf P
  have hm_pos : 0 < m := addOrderOf_pos_iff.mpr hfin
  have hm_ne1 : m ≠ 1 := by
    intro hm1
    apply hP0
    simpa [m, hm1] using addOrderOf_nsmul_eq_zero P
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm_ne1
  let Q := (m / q) • P
  have hQ_mem1 : Q ∈ filtrationE A B hp 1 := nsmul_mem_filtrationE hp (le_refl 1) hP (m / q)
  have hQ0 : Q ≠ 0 := by
    intro hQ
    have hdvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hQ
    have hlt : m / q < m := Nat.div_lt_self hm_pos hq.one_lt
    have hmq_pos : 0 < m / q := Nat.div_pos (Nat.le_of_dvd hm_pos hqm) hq.pos
    exact absurd (Nat.le_of_dvd hmq_pos hdvd) (not_le_of_gt hlt)
  have hqQ : q • Q = 0 := by
    dsimp [Q]
    rw [← mul_nsmul', Nat.mul_div_cancel' hqm]
    exact addOrderOf_nsmul_eq_zero P
  rw [mem_filtrationE_iff] at hQ_mem1
  rcases hQ_mem1 with hQ_zero | ⟨x, y, hns, hQ_eq, hx0, hy0, hx_le, _⟩
  · exact absurd hQ_zero hQ0
  have hx_lt : pAdicVal hp x < 0 := by omega
  obtain ⟨r, hr_pos, hxr, hyr⟩ := exists_pole_order_pAdicVal hp hns.left hx_lt
  have hr1 : 1 ≤ r := hr_pos
  have hQ_memr : Q ∈ filtrationE A B hp r := by
    rw [hQ_eq, mem_filtrationE_iff]
    exact Or.inr ⟨x, y, hns, rfl, hx0, hy0, hxr.le, hyr.le⟩
  have htQ_val : pAdicVal hp (phi Q).1 = (r : ℤ) := by
    rw [hQ_eq, phi_some_eq, pAdicVal_div hp hx0 hy0, hxr, hyr]
    ring
  have htQ0 : (phi Q).1 ≠ 0 := by
    rw [hQ_eq, phi_some_eq]
    exact div_ne_zero hx0 hy0
  have hcong := filtrationE_nsmul_t_congruence hp hr1 hQ_memr q
  rw [hqQ, phi_zero_eq, zero_sub, pAdicVal_neg] at hcong
  have hqK : (q : KField d) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hprod0 : -((q : KField d) * (phi Q).1) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hqK htQ0)
  rcases hcong with h0 | hle
  · exact absurd h0 hprod0
  · rw [pAdicVal_mul hp hqK htQ0, htQ_val] at hle
    have hq_le := pAdicVal_natPrime_le_two hp hq
    omega

end TorsionFree

/-! ### 4. Torsion Integrality over `𝓞 K` (Proposition, `main.tex:414-416`) -/

section TorsionIntegrality

private lemma mem_ringOfIntegers_of_nonneg_pAdicVal {d : ℕ} [NeZero d]
    [UniqueFactorizationMonoid (𝓞 (KField d))] {z : KField d}
    (hz : ∀ {p : 𝓞 (KField d)} (hp : Prime p), 0 ≤ pAdicVal hp z) :
    z ∈ (algebraMap (𝓞 (KField d)) (KField d)).range := by
  by_cases hunit : IsUnit (IsFractionRing.den (𝓞 (KField d)) z : 𝓞 (KField d))
  · exact (IsFractionRing.isUnit_den_iff z).mp hunit
  · have hne0 : (IsFractionRing.den (𝓞 (KField d)) z : 𝓞 (KField d)) ≠ 0 :=
      nonZeroDivisors.coe_ne_zero _
    obtain ⟨p, hirr, hdvd⟩ := WfDvdMonoid.exists_irreducible_factor hunit hne0
    have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
    have hlt := (prime_dvd_den_iff_pAdicVal_lt_zero hp z).mp hdvd
    exact absurd (hz hp) (not_le_of_gt hlt)

/-- Every finite-order point `(x, y)` on `y² = x³ + Ax + B` (`A, B ∈ 𝓞 K`) over `ℚ(√(-d))`
(`d ∈ TauCeti.heegnerNumbers`) satisfies `x, y ∈ 𝓞 K` (`main.tex:414-416`). -/
theorem torsion_mem_ringOfIntegers {d : ℕ} [NeZero d] (hd : d ∈ TauCeti.heegnerNumbers)
    {A B : 𝓞 (KField d)} {x y : KField d}
    {hns : (shortCurve (A : KField d) (B : KField d)).toAffine.Nonsingular x y}
    (hfin : IsOfFinAddOrder (Affine.Point.some x y hns)) :
    x ∈ (algebraMap (𝓞 (KField d)) (KField d)).range ∧
      y ∈ (algebraMap (𝓞 (KField d)) (KField d)).range := by
  have : UniqueFactorizationMonoid (𝓞 (KField d)) := uniqueFactorizationMonoid_ringOfIntegers hd
  have hx_nonneg : ∀ {p : 𝓞 (KField d)} (hp : Prime p), 0 ≤ pAdicVal hp x := by
    intro p hp
    by_contra hlt
    push Not at hlt
    obtain ⟨q, hq, hxq, hyq⟩ := exists_pole_order_pAdicVal hp hns.left hlt
    have hx0 : x ≠ 0 := fun h0 ↦ by subst h0; simp at hxq; omega
    have hy0 : y ≠ 0 := fun h0 ↦ by subst h0; simp at hyq; omega
    have hmem : Affine.Point.some x y hns ∈ filtrationE A B hp 1 := by
      rw [mem_filtrationE_iff]
      exact Or.inr ⟨x, y, hns, rfl, hx0, hy0, by rw [hxq]; omega, by rw [hyq]; omega⟩
    exact Affine.Point.some_ne_zero hns (filtrationE_one_torsion_free hp hmem hfin)
  have hy_nonneg : ∀ {p : 𝓞 (KField d)} (hp : Prime p), 0 ≤ pAdicVal hp y :=
    fun hp ↦ (pAdicVal_x_nonneg_iff_y hp hns.left).mp (hx_nonneg hp)
  exact ⟨mem_ringOfIntegers_of_nonneg_pAdicVal hx_nonneg,
    mem_ringOfIntegers_of_nonneg_pAdicVal hy_nonneg⟩

end TorsionIntegrality

/-! ### 5. Extended Nagell-Lutz Theorem for `D ∈ {-1, -2}` (`main.tex:132-134`, `491-493`) -/

section ExtendedNagellLutzModFourNeOne

/-- For `d ∈ {1, 2}` (`D ∈ {-1, -2}`), any finite-order point `(x, y)` on `y² = x³ + Ax + B`
(`A, B ∈ 𝓞 K`) satisfies `x, y ∈ ℤ[√(-d)]` (`main.tex:132-134`, `491-493`). -/
theorem extendedNagellLutz_modFourNeOne {d : ℕ} [NeZero d] (hd : d ∈ modFourNeOneHeegner)
    {A B : 𝓞 (KField d)} {x y : KField d}
    {hns : (shortCurve (A : KField d) (B : KField d)).toAffine.Nonsingular x y}
    (hfin : IsOfFinAddOrder (Affine.Point.some x y hns)) :
    inZsqrtd d x ∧ inZsqrtd d y := by
  have hd_mem : d ∈ TauCeti.heegnerNumbers := mem_heegnerNumbers_iff_modFour.mpr (Or.inl hd)
  obtain ⟨hx, hy⟩ := torsion_mem_ringOfIntegers hd_mem hfin
  exact ⟨(mem_ringOfIntegers_iff_inZsqrtd_of_modFourNeOne hd x).mp hx,
    (mem_ringOfIntegers_iff_inZsqrtd_of_modFourNeOne hd y).mp hy⟩

end ExtendedNagellLutzModFourNeOne

end Papers.arxiv_2509_07524
