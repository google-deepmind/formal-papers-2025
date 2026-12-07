module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. C. Ajeyakashi, H. S. Sumanth Bharadwaj,
   S. Chandankumar, "Extending Recent Congruence Results on $t$-Schur overpartitions",
   arXiv:2508.16346 (v1), https://arxiv.org/abs/2508.16346. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16346.BinomialAndThetaPrelims
public import Papers.arxiv_2508_16346.CuiGuLiuWang
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

/-!
# Quadratic-Form Congruences and Prime-Family Vanishing Theorems

Binary quadratic form divisibility modulo $p$, Legendre-symbol equivalences, parity identities,
and the $p$-dissection coefficient vanishing theorems (`coeff_E1_E3_vanish_p`,
`coeff_E1_E2_vanish_p`, `coeff_E2_sq_vanish_p`, `coeff_psi1_psi3_vanish_p`,
`coeff_psi_mul_E_vanish_p`, `coeff_E_mul_psi3_vanish_p`, `coeff_E1_cube_vanish_p`,
`coeff_psi_mul_E1_cube_vanish_p`) used in Sections 3 and 4 of K. C. Ajeyakashi, H. S. Sumanth
Bharadwaj, and S. Chandankumar, *Extending Recent Congruence Results on $t$-Schur Overpartitions*
(`arXiv:2508.16346v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_16346.pentagonalSeries_sq_eq_ramanujanPsi_mul`,
  `Papers.arxiv_2508_16346.jacobiCubeSeries_mod_two`,
  `Papers.arxiv_2508_16346.coeff_jacobiCubeSeries_modEq_two`,
  `Papers.arxiv_2508_16346.coeff_mul_expand_jacobiCubeSeries_modEq_two`.
- `Papers.arxiv_2508_16346.prime_dvd_of_mul_sq_add_mul_sq_eq_zero`,
  `Papers.arxiv_2508_16346.dvd_six_add_one_of_sq_cong`,
  `Papers.arxiv_2508_16346.dvd_two_add_one_six_add_one_of_sq_cong`,
  `Papers.arxiv_2508_16346.dvd_two_add_one_of_sq_cong`,
  `Papers.arxiv_2508_16346.dvd_two_add_one_of_sq_eq_zero`,
  `Papers.arxiv_2508_16346.legendreSym_neg_three_of_mod_six_eq_five`,
  `Papers.arxiv_2508_16346.legendreSym_neg_twelve_eq`,
  `Papers.arxiv_2508_16346.legendreSym_neg_twentyFour_eq`,
  `Papers.arxiv_2508_16346.legendreSym_neg_fortyEight_eq`,
  `Papers.arxiv_2508_16346.legendreSym_neg_nine_eq`,
  `Papers.arxiv_2508_16346.legendreSym_neg_eighteen_eq`.
- `Papers.arxiv_2508_16346.coeff_E1_E3_vanish_p`,
  `Papers.arxiv_2508_16346.coeff_E1_E2_vanish_p`,
  `Papers.arxiv_2508_16346.coeff_E2_sq_vanish_p`,
  `Papers.arxiv_2508_16346.coeff_psi1_psi3_vanish_p`,
  `Papers.arxiv_2508_16346.coeff_psi_mul_E_vanish_p`,
  `Papers.arxiv_2508_16346.coeff_E_mul_psi3_vanish_p`,
  `Papers.arxiv_2508_16346.coeff_E1_cube_vanish_p`,
  `Papers.arxiv_2508_16346.coeff_psi_mul_E1_cube_vanish_p`.

## Source correspondence

- `t-_Schur_Overpartions.tex`, Sections 3 and 4:
  quadratic-form congruence arguments and $p$-dissection extractions across Theorems 3.4–3.9,
  4.4–4.10, and lines 1058–1071, 1254–1263.

## Formalization Notes

None.
-/

public section

open QAnalogue
open PowerSeries (X expand rescale pentagonalSeries ramanujanPsi jacobiCubeSeries)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2508_16346

/-! ### Private Helpers -/

private lemma two_mul_tri_nat' (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma prime_odd_of_three_le' {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) : Odd p :=
  Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))

private lemma negOnePow_mul_odd' {p : ℕ} (hp : Odd p) (a b : ℤ) :
    ((p : ℤ) * a + b).negOnePow = a.negOnePow * b.negOnePow := by
  rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]
  rcases hp with ⟨m, rfl⟩; exact ⟨(m : ℤ) * a, by push_cast; ring⟩

private lemma odd_prime_mod_six' {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h3 : p % 3 ≠ 0 := fun h ↦
    absurd (hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)) (by omega)
  have := Nat.mod_lt p (by decide : 0 < 6); interval_cases h6 : p % 6 <;> omega

private lemma twentyFour_dvd_sq_sub_one' {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    24 ∣ p ^ 2 - 1 := by
  set q := p / 6
  rcases odd_prime_mod_six' hp hp5 with h | h
  · have hq : p = 6 * q + 1 := by omega
    obtain ⟨k, hk⟩ : 2 ∣ q * (3 * q + 1) := by
      rcases Nat.even_or_odd q with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨m * (3 * q + 1), by rw [hm]; ring⟩
      · exact ⟨q * (3 * m + 2), by rw [show 3 * q + 1 = 2 * (3 * m + 2) by omega]; ring⟩
    have hp_sq : p ^ 2 = 12 * (q * (3 * q + 1)) + 1 := by rw [hq]; ring
    rw [hk] at hp_sq; exact ⟨k, by omega⟩
  · have hq : p = 6 * q + 5 := by omega
    obtain ⟨k, hk⟩ : 2 ∣ (q + 1) * (3 * q + 2) := by
      rcases Nat.even_or_odd q with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨(q + 1) * (3 * m + 1), by rw [show 3 * q + 2 = 2 * (3 * m + 1) by omega]; ring⟩
      · exact ⟨(m + 1) * (3 * q + 2), by rw [show q + 1 = 2 * (m + 1) by omega]; ring⟩
    have hp_sq : p ^ 2 = 12 * ((q + 1) * (3 * q + 2)) + 1 := by rw [hq]; ring
    rw [hk] at hp_sq; exact ⟨k, by omega⟩

private lemma twentyFour_sq_sub_one_int' {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (24 : ℤ) * ((p ^ 2 - 1) / 24 : ℕ) = (p : ℤ) ^ 2 - 1 := by
  obtain ⟨c, hc⟩ := twentyFour_dvd_sq_sub_one' hp hp5
  rw [hc, Nat.mul_div_right _ (by decide)]; zify [show 1 ≤ p ^ 2 by nlinarith] at hc; linarith

private lemma eight_dvd_sq_sub_one' {p : ℕ} (hp : Odd p) : 8 ∣ p ^ 2 - 1 := by
  rcases hp with ⟨m, rfl⟩; obtain ⟨t, ht⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self m)
  have : (2 * m + 1) ^ 2 = 8 * t + 1 := by nlinarith
  exact ⟨t, by omega⟩

private lemma eight_sq_sub_one_int' {p : ℕ} (hp : Odd p) :
    (8 : ℤ) * ((p ^ 2 - 1) / 8 : ℕ) = (p : ℤ) ^ 2 - 1 := by
  obtain ⟨c, hc⟩ := eight_dvd_sq_sub_one' hp; have : 1 ≤ p := by rcases hp with ⟨m, rfl⟩; omega
  rw [hc, Nat.mul_div_right _ (by decide)]; zify [show 1 ≤ p ^ 2 by nlinarith] at hc; linarith

private lemma int_prime_dvd_of_dvd_pow' {p : ℕ} (hp : p.Prime) {a : ℤ} {n : ℕ}
    (h : (p : ℤ) ∣ a ^ n) : (p : ℤ) ∣ a := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h

/-! ### Quadratic-Form Congruences and Parity Identities -/

section QuadraticForms

/-- Identity `f_2^2 = ψ(q) * f_1` over any commutative ring `R`. -/
theorem pentagonalSeries_sq_eq_ramanujanPsi_mul (R : Type*) [CommRing R] :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 = ramanujanPsi R * pentagonalSeries R := by
  rw [mul_comm, PowerSeries.pentagonalSeries_mul_ramanujanPsi]

/-- Modulo `2`, `f_1^3 ≡ ψ(q) (mod 2)` (`jacobiCubeSeries` mapped to `ZMod 2`). -/
theorem jacobiCubeSeries_mod_two :
    PowerSeries.map (Int.castRingHom (ZMod 2)) (jacobiCubeSeries ℤ) = ramanujanPsi (ZMod 2) := by
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_jacobiCubeSeries, PowerSeries.coeff_ramanujanPsi]
  dsimp only; split_ifs with h
  · simp [show (2 : ZMod 2) = 0 from rfl, show (-1 : ZMod 2) = 1 from rfl]
  · simp

/-- Coefficient congruence `(jacobiCubeSeries ℤ).coeff n ≡ (ramanujanPsi ℤ).coeff n [ZMOD 2]`. -/
theorem coeff_jacobiCubeSeries_modEq_two (n : ℕ) :
    PowerSeries.coeff n (jacobiCubeSeries ℤ) ≡ PowerSeries.coeff n (ramanujanPsi ℤ) [ZMOD 2] := by
  rw [PowerSeries.coeff_jacobiCubeSeries, PowerSeries.coeff_ramanujanPsi, Int.modEq_iff_dvd]
  dsimp only; split_ifs
  · set k := ((8 * n + 1).sqrt - 1) / 2
    rcases Nat.even_or_odd k with hk | hk
    · rw [hk.neg_one_pow]; exact ⟨-(k : ℤ), by ring⟩
    · rw [hk.neg_one_pow]; exact ⟨(k : ℤ) + 1, by ring⟩
  · exact ⟨0, by ring⟩

/-- Modulo `2` congruence for products `f * expand d (jacobiCubeSeries ℤ)` vs
`f * expand d (ramanujanPsi ℤ)`. -/
theorem coeff_mul_expand_jacobiCubeSeries_modEq_two (f : ℤ⟦X⟧) {d : ℕ} (hd : d ≠ 0) (n : ℕ) :
    PowerSeries.coeff n (f * expand d hd (jacobiCubeSeries ℤ)) ≡
      PowerSeries.coeff n (f * expand d hd (ramanujanPsi ℤ)) [ZMOD 2] := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun x _ ↦ ?_
  rw [← mul_sub]; refine dvd_mul_of_dvd_right ?_ _
  by_cases hdx : d ∣ x.2
  · obtain ⟨k, hk⟩ := hdx
    rw [hk, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul]
    exact Int.modEq_iff_dvd.mp (coeff_jacobiCubeSeries_modEq_two k)
  · rw [PowerSeries.coeff_expand_of_not_dvd d hd _ hdx,
      PowerSeries.coeff_expand_of_not_dvd d hd _ hdx, sub_self]; exact dvd_zero 2

/-- Generic binary quadratic form divisibility modulo `p`: if `legendreSym p (-a * b) = -1` and
`a * x^2 + b * y^2 ≡ 0 [ZMOD p]`, then `p ∣ x ∧ p ∣ y`. -/
theorem prime_dvd_of_mul_sq_add_mul_sq_eq_zero {p : ℕ} [Fact p.Prime] {a b x y : ℤ}
    (hleg : legendreSym p (-a * b) = -1) (h : a * x ^ 2 + b * y ^ 2 ≡ 0 [ZMOD p]) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have hdvd : (p : ℤ) ∣ (a * x) ^ 2 - (-a * b) * y ^ 2 := by
    rw [Int.modEq_zero_iff_dvd] at h
    rw [show (a * x) ^ 2 - (-a * b) * y ^ 2 = a * (a * x ^ 2 + b * y ^ 2) by ring]
    exact dvd_mul_of_dvd_right h a
  obtain ⟨hx, hy⟩ := legendreSym.prime_dvd_of_eq_neg_one hleg hdvd
  have ha0 : ¬ (p : ℤ) ∣ a := fun ha ↦ by
    have h0 : ((-a * b : ℤ) : ZMod p) = 0 := by
      have : (a : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr ha; simp [this]
    have hls : legendreSym p (-a * b) = 0 := (legendreSym.eq_zero_iff p _).mpr h0; omega
  exact ⟨((Nat.prime_iff_prime_int.mp Fact.out).dvd_mul.mp hx).resolve_left ha0, hy⟩

/-- Specialization of `prime_dvd_of_mul_sq_add_mul_sq_eq_zero` to `(6m + 1, 6k + 1)`. -/
theorem dvd_six_add_one_of_sq_cong {p : ℕ} [Fact p.Prime] {a b m k : ℤ}
    (hleg : legendreSym p (-a * b) = -1)
    (h : a * (6 * m + 1) ^ 2 + b * (6 * k + 1) ^ 2 ≡ 0 [ZMOD p]) :
    (p : ℤ) ∣ 6 * m + 1 ∧ (p : ℤ) ∣ 6 * k + 1 :=
  prime_dvd_of_mul_sq_add_mul_sq_eq_zero hleg h

/-- Specialization to `(2m + 1, 6k + 1)`. -/
theorem dvd_two_add_one_six_add_one_of_sq_cong {p : ℕ} [Fact p.Prime] {a b m k : ℤ}
    (hleg : legendreSym p (-a * b) = -1)
    (h : a * (2 * m + 1) ^ 2 + b * (6 * k + 1) ^ 2 ≡ 0 [ZMOD p]) :
    (p : ℤ) ∣ 2 * m + 1 ∧ (p : ℤ) ∣ 6 * k + 1 :=
  prime_dvd_of_mul_sq_add_mul_sq_eq_zero hleg h

/-- Specialization to `(2m + 1, 2k + 1)`. -/
theorem dvd_two_add_one_of_sq_cong {p : ℕ} [Fact p.Prime] {a b m k : ℤ}
    (hleg : legendreSym p (-a * b) = -1)
    (h : a * (2 * m + 1) ^ 2 + b * (2 * k + 1) ^ 2 ≡ 0 [ZMOD p]) :
    (p : ℤ) ∣ 2 * m + 1 ∧ (p : ℤ) ∣ 2 * k + 1 :=
  prime_dvd_of_mul_sq_add_mul_sq_eq_zero hleg h

/-- `(2k + 1)^2 ≡ 0 [ZMOD p]` implies `p ∣ 2k + 1`. -/
theorem dvd_two_add_one_of_sq_eq_zero {p : ℕ} (hp : p.Prime) {k : ℤ}
    (h : (2 * k + 1) ^ 2 ≡ 0 [ZMOD p]) : (p : ℤ) ∣ 2 * k + 1 :=
  int_prime_dvd_of_dvd_pow' hp (Int.modEq_zero_iff_dvd.mp h)

private lemma legendreSym_neg_three_aux {p : ℕ} [Fact p.Prime] (h6 : p % 6 = 5) :
    legendreSym p (-3) = -1 := by
  have h3p : legendreSym 3 (p : ℤ) = -1 := by
    rw [legendreSym.mod 3 (p : ℤ), show (p : ℤ) % (3 : ℕ) = 2 by omega]
    exact (legendreSym.eq_neg_one_iff 3).mpr (show ¬ IsSquare (2 : ZMod 3) by decide)
  rw [show (-3 : ℤ) = (-1) * ((3 : ℕ) : ℤ) by ring, legendreSym.mul]
  have h4lt : p % 4 < 4 := Nat.mod_lt p (by decide)
  interval_cases h4 : p % 4
  · omega
  · have hm1 : legendreSym p (-1) = 1 := by
      rw [legendreSym.eq_one_iff p (by simp), Int.cast_neg, Int.cast_one]
      exact (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
    rw [hm1, one_mul, ← legendreSym.quadratic_reciprocity_one_mod_four h4 (by omega : 3 ≠ 2), h3p]
  · omega
  · have hm1 : legendreSym p (-1) = -1 := by
      rw [legendreSym.eq_neg_one_iff p, Int.cast_neg, Int.cast_one,
        ZMod.exists_sq_eq_neg_one_iff (p := p)]
      omega
    have hqr := legendreSym.quadratic_reciprocity_three_mod_four h4 (by decide : 3 % 4 = 3)
    rw [hm1]
    exact_mod_cast (by linarith [h3p, hqr] : (-1 : ℤ) * legendreSym p (3 : ℕ) = -1)

/-- If `p` is prime with `p % 6 = 5`, then `5 ≤ p` and `legendreSym p (-3) = -1`. -/
theorem legendreSym_neg_three_of_mod_six_eq_five {p : ℕ} [Fact p.Prime] (h6 : p % 6 = 5) :
    5 ≤ p ∧ legendreSym p (-3) = -1 :=
  ⟨by have := (Fact.out : p.Prime).two_le; omega, legendreSym_neg_three_aux h6⟩

private lemma legendreSym_mul_natCast_sq_eq {p : ℕ} [Fact p.Prime] {a : ℤ} {c : ℕ}
    (hc0 : 0 < c) (hcp : c < p) : legendreSym p (a * (c : ℤ) ^ 2) = legendreSym p a := by
  have hc : ¬ (p : ℤ) ∣ c := fun h ↦ by
    have : p ∣ c := by exact_mod_cast h
    have := Nat.le_of_dvd hc0 this; omega
  rw [legendreSym.mul,
    legendreSym.sq_one' p ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).not.mpr hc), mul_one]

/-- For prime `p ≥ 5`, `legendreSym p (-12) = legendreSym p (-3)`. -/
theorem legendreSym_neg_twelve_eq {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    legendreSym p (-12) = legendreSym p (-3) := by
  simpa only [show (-12 : ℤ) = (-3) * (2 : ℕ) ^ 2 by decide] using
    legendreSym_mul_natCast_sq_eq (c := 2) (by decide) (by omega)

/-- For prime `p ≥ 5`, `legendreSym p (-24) = legendreSym p (-6)`. -/
theorem legendreSym_neg_twentyFour_eq {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    legendreSym p (-24) = legendreSym p (-6) := by
  simpa only [show (-24 : ℤ) = (-6) * (2 : ℕ) ^ 2 by decide] using
    legendreSym_mul_natCast_sq_eq (c := 2) (by decide) (by omega)

/-- For prime `p ≥ 5`, `legendreSym p (-48) = legendreSym p (-3)`. -/
theorem legendreSym_neg_fortyEight_eq {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    legendreSym p (-48) = legendreSym p (-3) := by
  simpa only [show (-48 : ℤ) = (-3) * (4 : ℕ) ^ 2 by decide] using
    legendreSym_mul_natCast_sq_eq (c := 4) (by decide) (by omega)

/-- For prime `p ≥ 5`, `legendreSym p (-9) = legendreSym p (-1)`. -/
theorem legendreSym_neg_nine_eq {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    legendreSym p (-9) = legendreSym p (-1) := by
  simpa only [show (-9 : ℤ) = (-1) * (3 : ℕ) ^ 2 by decide] using
    legendreSym_mul_natCast_sq_eq (c := 3) (by decide) (by omega)

/-- For prime `p ≥ 5`, `legendreSym p (-18) = legendreSym p (-2)`. -/
theorem legendreSym_neg_eighteen_eq {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    legendreSym p (-18) = legendreSym p (-2) := by
  simpa only [show (-18 : ℤ) = (-2) * (3 : ℕ) ^ 2 by decide] using
    legendreSym_mul_natCast_sq_eq (c := 3) (by decide) (by omega)

end QuadraticForms

/-! ### Generic $p$-Dissection Extraction Engine and Prime-Family Vanishing Theorems -/

section ExtractionEngine

private lemma mod_p_dvd_of_mul_sub {p : ℕ} {M C X Y : ℤ} (hmod : X ≡ Y [ZMOD p]) (K : ℤ)
    (hdiff : M * (Y - X) = K * (p : ℤ) ^ 2 - C) : C ≡ 0 [ZMOD p] := by
  rw [Int.modEq_iff_dvd] at hmod; rw [Int.modEq_zero_iff_dvd]
  have hmul : (p : ℤ) ∣ K * (p : ℤ) ^ 2 - C := by
    rw [← hdiff]; exact dvd_mul_of_dvd_right hmod M
  simpa using dvd_sub (dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)) K) hmul

private theorem coeff_mul_extract_of_quad {ι₁ ι₂ : Type*}
    {A B : ℤ⟦X⟧} {e₁ : ι₁ → ℕ} {e₂ : ι₂ → ℕ} {w₁ : ι₁ → ℤ} {w₂ : ι₂ → ℤ}
    (hA : (∀ m, A.coeff (e₁ m) = w₁ m) ∧ ∀ j, j ∉ Set.range e₁ → A.coeff j = 0)
    (hB : (∀ k, B.coeff (e₂ k) = w₂ k) ∧ ∀ j, j ∉ Set.range e₂ → B.coeff j = 0)
    (φ₁ : ι₁ → ι₁) (φ₂ : ι₂ → ι₂) {p r₁ r₂ : ℕ} (hp : 0 < p) (ε : ℤ)
    (hs₁ : ∀ m', e₁ (φ₁ m') = p ^ 2 * e₁ m' + r₁)
    (hs₂ : ∀ k', e₂ (φ₂ k') = p ^ 2 * e₂ k' + r₂)
    (hcong : ∀ m k, (e₁ m + e₂ k : ℤ) ≡ (r₁ + r₂ : ℤ) [ZMOD p] →
      (∃ m', φ₁ m' = m) ∧ ∃ k', φ₂ k' = k)
    (hw : ∀ m' k', w₁ (φ₁ m') * w₂ (φ₂ k') = ε * (w₁ m' * w₂ k')) :
    (∀ n : ℕ, (A * B).coeff (p ^ 2 * n + (r₁ + r₂)) = ε * (A * B).coeff n) ∧
    (∀ n i : ℕ, 1 ≤ i → i < p → (A * B).coeff (p ^ 2 * n + p * i + (r₁ + r₂)) = 0) := by
  classical
  have hp2 : 0 < p ^ 2 := sq_pos_of_pos hp
  let filt : ℕ → Finset (ℕ × ℕ) := fun N ↦
    (Finset.antidiagonal N).filter fun x ↦ x.1 ∈ Set.range e₁ ∧ x.2 ∈ Set.range e₂
  have hsum_filt : ∀ N : ℕ, (A * B).coeff N = ∑ x ∈ filt N, A.coeff x.1 * B.coeff x.2 :=
    fun N ↦ by
      rw [PowerSeries.coeff_mul, Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs with h
      · rfl
      · simp only [not_and] at h
        by_cases hx1 : x.1 ∈ Set.range e₁
        · rw [hB.2 x.2 (h hx1), mul_zero]
        · rw [hA.2 x.1 hx1, zero_mul]
  have hinv_mem : ∀ (q : ℤ) (x : ℕ × ℕ) (m : ι₁) (k : ι₂),
      x.1 + x.2 = p ^ 2 * q.toNat + (r₁ + r₂) → x.1 = e₁ m → x.2 = e₂ k →
      (e₁ m + e₂ k : ℤ) ≡ (r₁ + r₂ : ℤ) [ZMOD p] := fun q x m k hadd hm hk ↦ by
    rw [← hm, ← hk, Int.modEq_iff_dvd]; exact ⟨-(p : ℤ) * q.toNat, by zify at hadd; linarith⟩
  constructor
  · intro n
    rw [hsum_filt (p ^ 2 * n + (r₁ + r₂)), hsum_filt n, Finset.mul_sum]
    refine (Finset.sum_nbij'
      (fun y : ℕ × ℕ ↦ (p ^ 2 * y.1 + r₁, p ^ 2 * y.2 + r₂))
      (fun x : ℕ × ℕ ↦ ((x.1 - r₁) / p ^ 2, (x.2 - r₂) / p ^ 2))
      (fun y hy ↦ by
        simp only [filt, Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_range] at hy ⊢
        rcases hy with ⟨hadd, ⟨m', hm'⟩, ⟨k', hk'⟩⟩
        exact ⟨by linear_combination p ^ 2 * hadd,
          ⟨φ₁ m', by rw [hs₁, hm']⟩, ⟨φ₂ k', by rw [hs₂, hk']⟩⟩)
      (fun x hx ↦ by
        simp only [filt, Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_range] at hx ⊢
        rcases hx with ⟨hadd, ⟨m, hm⟩, ⟨k, hk⟩⟩
        obtain ⟨⟨m', rfl⟩, ⟨k', rfl⟩⟩ := hcong m k (hinv_mem n x m k hadd hm.symm hk.symm)
        rw [hs₁] at hm; rw [hs₂] at hk
        rw [← hm, Nat.add_sub_cancel, Nat.mul_div_right _ hp2,
          ← hk, Nat.add_sub_cancel, Nat.mul_div_right _ hp2]
        exact ⟨Nat.mul_left_cancel hp2 (by linarith), ⟨m', rfl⟩, ⟨k', rfl⟩⟩)
      (fun y _ ↦ by ext <;> dsimp only <;> rw [Nat.add_sub_cancel, Nat.mul_div_right _ hp2])
      (fun x hx ↦ by
        simp only [filt, Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_range] at hx
        rcases hx with ⟨hadd, ⟨m, hm⟩, ⟨k, hk⟩⟩
        obtain ⟨⟨m', rfl⟩, ⟨k', rfl⟩⟩ := hcong m k (hinv_mem n x m k hadd hm.symm hk.symm)
        rw [hs₁] at hm; rw [hs₂] at hk
        ext <;> dsimp only <;>
          [rw [← hm, Nat.add_sub_cancel, Nat.mul_div_right _ hp2];
           rw [← hk, Nat.add_sub_cancel, Nat.mul_div_right _ hp2]])
      (fun y hy ↦ by
        simp only [filt, Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_range] at hy
        rcases hy with ⟨_, ⟨m', hm'⟩, ⟨k', hk'⟩⟩
        rw [← hm', ← hk', ← hs₁ m', ← hs₂ k', hA.1, hB.1, hA.1, hB.1, hw])).symm
  · intro n i hi1 hip
    rw [hsum_filt]; refine Finset.sum_eq_zero fun x hx ↦ ?_
    simp only [filt, Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_range] at hx
    rcases hx with ⟨hadd, ⟨m, hm⟩, ⟨k, hk⟩⟩
    have hmod : (e₁ m + e₂ k : ℤ) ≡ (r₁ + r₂ : ℤ) [ZMOD p] := by
      rw [hm, hk, Int.modEq_iff_dvd]; exact ⟨-((p : ℤ) * n + i), by zify at hadd; linarith⟩
    obtain ⟨⟨m', rfl⟩, ⟨k', rfl⟩⟩ := hcong m k hmod
    rw [hs₁] at hm; rw [hs₂] at hk
    have h1 : p ^ 2 * (e₁ m' + e₂ k') = p ^ 2 * n + p * i := by linarith
    have hpi : p * (e₁ m' + e₂ k') = p * n + i :=
      Nat.mul_left_cancel hp (by linear_combination h1)
    have hdvd : p ∣ i := ⟨e₁ m' + e₂ k' - n, by
      have hle : n ≤ e₁ m' + e₂ k' := by nlinarith
      zify [hle] at hpi ⊢; linarith⟩
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

private theorem coeff_vanish_iter_of_extract {f : ℤ⟦X⟧} {p r : ℕ} (hp : 1 ≤ p) (ε : ℤ)
    (hrec : ∀ n : ℕ, f.coeff (p ^ 2 * n + r) = ε * f.coeff n)
    (hvan : ∀ n i : ℕ, 1 ≤ i → i < p → f.coeff (p ^ 2 * n + p * i + r) = 0)
    {C D : ℕ} (hD : 0 < D) (hCD : D * r = C * (p ^ 2 - 1)) :
    ∀ α n i : ℕ, 1 ≤ i → i < p →
      f.coeff (p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + C * (p ^ (2 * α + 2) - 1) / D) =
        0 := by
  let R : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ p ^ 2 * prev + r
  have hR_step : ∀ α : ℕ, R (α + 1) = p ^ (2 * α) * r + R α := fun α ↦ by
    induction α with
    | zero => simp [R]
    | succ α ih =>
      change p ^ 2 * R (α + 1) + r = p ^ (2 * (α + 1)) * r + (p ^ 2 * R α + r)
      rw [ih, show 2 * (α + 1) = 2 + 2 * α by ring, pow_add]; ring
  have hR_eq : ∀ α : ℕ, D * R α = C * (p ^ (2 * α) - 1) := fun α ↦ by
    induction α with
    | zero => simp [R]
    | succ α ih =>
      have h1 : p ^ (2 * (α + 1)) - 1 = p ^ 2 * (p ^ (2 * α) - 1) + (p ^ 2 - 1) := by
        zify [Nat.one_le_pow (2 * α) p hp, Nat.one_le_pow 2 p hp,
          Nat.one_le_pow (2 * (α + 1)) p hp]; ring
      change D * (p ^ 2 * R α + r) = C * (p ^ (2 * (α + 1)) - 1)
      rw [mul_add, mul_left_comm, ih, hCD, h1]; ring
  have hR_rec : ∀ α m : ℕ, f.coeff (p ^ (2 * α) * m + R α) = ε ^ α * f.coeff m := fun α ↦ by
    induction α with
    | zero => simp [R]
    | succ α ih =>
      intro m
      have h1 : p ^ (2 * (α + 1)) * m + R (α + 1) = p ^ (2 * α) * (p ^ 2 * m + r) + R α := by
        rw [hR_step, show 2 * (α + 1) = 2 * α + 2 by ring, pow_add]; ring
      rw [h1, ih, hrec, pow_succ]; ring
  intro α n i hi1 hip
  have hidx : p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + C * (p ^ (2 * α + 2) - 1) / D =
      p ^ (2 * α) * (p ^ 2 * n + p * i + r) + R α := by
    rw [show 2 * α + 2 = 2 * (α + 1) by ring, ← hR_eq (α + 1), Nat.mul_div_right _ hD, hR_step,
      show 2 * (α + 1) = 2 * α + 2 by ring, pow_add, pow_add]; ring
  rw [hidx, hR_rec α _, hvan n i hi1 hip, mul_zero]

private lemma pentagonal_scale_lift {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {m : ℤ}
    (hm : (p : ℤ) ∣ 6 * m - 1) :
    ∃ m' : ℤ, (if p % 6 = 1 then (p : ℤ) * m' - signedDivSixPM p
      else -(p : ℤ) * m' - signedDivSixPM p) = m := by
  have hs := six_mul_signedDivSixPM_add_one hp hp5
  have hcop : IsCoprime (p : ℤ) 6 := by
    have : ¬ p ∣ 6 := fun h ↦ by
      rcases hp.dvd_mul.mp (show p ∣ 2 * 3 from h) with h' | h' <;>
        have := Nat.le_of_dvd (by decide) h' <;> omega
    exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr this).isCoprime
  rcases odd_prime_mod_six' hp hp5 with h6 | h6 <;>
      simp only [h6, ↓reduceIte, Nat.reduceEqDiff] at hs ⊢
  · obtain ⟨m', hm'⟩ := hcop.dvd_of_dvd_mul_left (show (p : ℤ) ∣ 6 * (m + signedDivSixPM p) by
      rw [show 6 * (m + signedDivSixPM p) = (6 * m - 1) + p by linarith]
      exact dvd_add hm (dvd_refl _))
    exact ⟨m', by linarith⟩
  · have hs' : 6 * signedDivSixPM p + 1 = -(p : ℤ) := by simpa using hs
    obtain ⟨m', hm'⟩ := hcop.dvd_of_dvd_mul_left (show (p : ℤ) ∣ 6 * (m + signedDivSixPM p) by
      rw [show 6 * (m + signedDivSixPM p) = (6 * m - 1) - p by linarith]
      exact dvd_sub hm (dvd_refl _))
    exact ⟨-m', by linear_combination -hm'⟩

private lemma pentagonal_scale_eval {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (m' : ℤ) :
    let φ := if p % 6 = 1 then (p : ℤ) * m' - signedDivSixPM p
      else -(p : ℤ) * m' - signedDivSixPM p
    pentagonal φ = p ^ 2 * pentagonal m' + (p ^ 2 - 1) / 24 ∧
    φ.negOnePow = (signedDivSixPM p).negOnePow * m'.negOnePow := by
  have hp_odd : Odd p := prime_odd_of_three_le' hp (by omega)
  have hs := six_mul_signedDivSixPM_add_one hp hp5
  have h24 := twentyFour_sq_sub_one_int' hp hp5
  dsimp only
  rcases odd_prime_mod_six' hp hp5 with h6 | h6 <;>
      simp only [h6, ↓reduceIte, Nat.reduceEqDiff] at hs ⊢
  · refine ⟨?_, ?_⟩
    · have h1 := two_mul_natCast_pentagonal ((p : ℤ) * m' - signedDivSixPM p)
      have h2 := two_mul_natCast_pentagonal m'
      have h24eq : (24 : ℤ) * (pentagonal ((p : ℤ) * m' - signedDivSixPM p) : ℤ) =
          24 * ((p : ℤ) ^ 2 * (pentagonal m' : ℤ) + (((p ^ 2 - 1) / 24 : ℕ) : ℤ)) := by
        linear_combination 12 * h1 - 12 * (p : ℤ) ^ 2 * h2 +
          (6 * signedDivSixPM p + 1 + (p : ℤ) - 12 * (p : ℤ) * m') * hs - h24
      exact_mod_cast (by omega : (pentagonal ((p : ℤ) * m' - signedDivSixPM p) : ℤ) =
        (p : ℤ) ^ 2 * (pentagonal m' : ℤ) + (((p ^ 2 - 1) / 24 : ℕ) : ℤ))
    · rw [sub_eq_add_neg, negOnePow_mul_odd' hp_odd m' (-signedDivSixPM p),
        Int.negOnePow_neg, mul_comm]
  · have hs' : 6 * signedDivSixPM p + 1 = -(p : ℤ) := by simpa using hs
    refine ⟨?_, ?_⟩
    · have h1 := two_mul_natCast_pentagonal (-(p : ℤ) * m' - signedDivSixPM p)
      have h2 := two_mul_natCast_pentagonal m'
      have h24eq : (24 : ℤ) * (pentagonal (-(p : ℤ) * m' - signedDivSixPM p) : ℤ) =
          24 * ((p : ℤ) ^ 2 * (pentagonal m' : ℤ) + (((p ^ 2 - 1) / 24 : ℕ) : ℤ)) := by
        linear_combination 12 * h1 - 12 * (p : ℤ) ^ 2 * h2 +
          (6 * signedDivSixPM p + 1 - (p : ℤ) + 12 * (p : ℤ) * m') * hs' - h24
      exact_mod_cast (by omega : (pentagonal (-(p : ℤ) * m' - signedDivSixPM p) : ℤ) =
        (p : ℤ) ^ 2 * (pentagonal m' : ℤ) + (((p ^ 2 - 1) / 24 : ℕ) : ℤ))
    · rw [show -(p : ℤ) * m' - signedDivSixPM p = (p : ℤ) * (-m') + (-signedDivSixPM p) by ring,
        negOnePow_mul_odd' hp_odd (-m') (-signedDivSixPM p),
        Int.negOnePow_neg, Int.negOnePow_neg, mul_comm]

private lemma pentagonal_pair_support (d : ℕ) (hd : d ≠ 0) :
    (∀ m : ℤ, PowerSeries.coeff (d * pentagonal m) (expand d hd (pentagonalSeries ℤ)) =
        m.negOnePow) ∧
      ∀ j : ℕ, j ∉ Set.range (fun m : ℤ ↦ d * pentagonal m) →
        PowerSeries.coeff j (expand d hd (pentagonalSeries ℤ)) = 0 := by
  refine ⟨fun m ↦ ?_, fun j hj ↦ ?_⟩
  · rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_pentagonalSeries_pentagonal]; rfl
  · by_cases hdj : d ∣ j
    · obtain ⟨r, rfl⟩ := hdj; rw [PowerSeries.coeff_expand_mul]
      refine PowerSeries.coeff_pentagonalSeries_eq_zero ℤ fun ⟨m, hm⟩ ↦ hj ⟨m, by dsimp; rw [hm]⟩
    · exact PowerSeries.coeff_expand_of_not_dvd d hd _ hdj

private lemma tri_pair_support (d : ℕ) (hd : d ≠ 0) :
    (∀ k : ℕ, PowerSeries.coeff (d * (k * (k + 1) / 2)) (expand d hd (ramanujanPsi ℤ)) = 1) ∧
      ∀ j : ℕ, j ∉ Set.range (fun k : ℕ ↦ d * (k * (k + 1) / 2)) →
        PowerSeries.coeff j (expand d hd (ramanujanPsi ℤ)) = 0 := by
  refine ⟨fun k ↦ ?_, fun j hj ↦ ?_⟩
  · rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_ramanujanPsi_tri]
  · by_cases hdj : d ∣ j
    · obtain ⟨r, rfl⟩ := hdj; rw [PowerSeries.coeff_expand_mul]
      refine PowerSeries.coeff_ramanujanPsi_eq_zero ℤ fun k hk ↦ hj ⟨k, by dsimp; rw [hk]⟩
    · exact PowerSeries.coeff_expand_of_not_dvd d hd _ hdj

private lemma tri_scale_lift' {p : ℕ} (hp : Odd p) {k : ℕ}
    (hk : (p : ℤ) ∣ 2 * (k : ℤ) + 1) : ∃ k' : ℕ, p * k' + (p - 1) / 2 = k := by
  have hk_nat : p ∣ 2 * k + 1 := by exact_mod_cast hk
  rcases hk_nat with ⟨t, ht⟩
  have ht_odd : Odd t := by
    by_contra hte; rw [Nat.not_odd_iff_even] at hte; rcases hte with ⟨u, rfl⟩
    rcases hp with ⟨m, rfl⟩; have : 2 ∣ 2 * k + 1 := ⟨(2 * m + 1) * u, by linarith⟩; omega
  rcases ht_odd with ⟨q, rfl⟩
  rcases hp with ⟨m, rfl⟩
  have hm2 : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hm2]; exact ⟨q, by linarith⟩

private lemma tri_scale_eval' {p : ℕ} (hp : Odd p) (k' : ℕ) :
    (p * k' + (p - 1) / 2) * (p * k' + (p - 1) / 2 + 1) / 2 =
      p ^ 2 * (k' * (k' + 1) / 2) + (p ^ 2 - 1) / 8 := by
  set s := (p - 1) / 2
  have h8 : 8 * ((p ^ 2 - 1) / 8) = p ^ 2 - 1 := Nat.mul_div_cancel' (eight_dvd_sq_sub_one' hp)
  have hp2 : 2 * s + 1 = p := by rcases hp with ⟨m, rfl⟩; dsimp [s]; omega
  have h1 := two_mul_tri_nat' (p * k' + s); have h2 := two_mul_tri_nat' k'
  have hp1 : 1 ≤ p ^ 2 := by rcases hp with ⟨m, rfl⟩; nlinarith
  have hpol : 4 * ((p * k' + s) * (p * k' + s + 1)) + 1 =
      4 * p ^ 2 * (k' * (k' + 1)) + (2 * s + 1) ^ 2 := by rw [← hp2]; ring
  rw [hp2] at hpol
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8)
  zify [hp1] at h1 h2 h8 hpol ⊢; linear_combination 4 * h1 - 4 * (p : ℤ) ^ 2 * h2 - h8 + hpol

private theorem coeff_E_mul_E_vanish_p {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hleg : legendreSym p (-(a : ℤ) * (b : ℤ)) = -1)
    {D : ℕ} (hD : 0 < D) (hCD : D * (a + b) = 24)
    (α n i : ℕ) (hi1 : 1 ≤ i) (hip : i < p) :
    PowerSeries.coeff (p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (p ^ (2 * α + 2) - 1) / D)
      (expand a ha (pentagonalSeries ℤ) * expand b hb (pentagonalSeries ℤ)) = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨c24, hc24⟩ := twentyFour_dvd_sq_sub_one' hp hp5
  have h24div : (p ^ 2 - 1) / 24 = c24 := by rw [hc24, Nat.mul_div_right _ (by decide)]
  have h24z := twentyFour_sq_sub_one_int' hp hp5
  let φ : ℤ → ℤ := fun m' ↦
    if p % 6 = 1 then (p : ℤ) * m' - signedDivSixPM p else -(p : ℤ) * m' - signedDivSixPM p
  obtain ⟨hrec, hvan⟩ := coeff_mul_extract_of_quad
    (e₁ := fun m : ℤ ↦ a * pentagonal m) (e₂ := fun k : ℤ ↦ b * pentagonal k)
    (r₁ := a * ((p ^ 2 - 1) / 24)) (r₂ := b * ((p ^ 2 - 1) / 24))
    (pentagonal_pair_support a ha) (pentagonal_pair_support b hb)
    φ φ hp.pos ((signedDivSixPM p).negOnePow * (signedDivSixPM p).negOnePow)
    (fun m' ↦ by dsimp only [φ]; rw [(pentagonal_scale_eval hp hp5 m').1]; ring)
    (fun k' ↦ by dsimp only [φ]; rw [(pentagonal_scale_eval hp hp5 k').1]; ring)
    (fun m k hmod ↦ by
      have hm1 := two_mul_natCast_pentagonal m; have hk1 := two_mul_natCast_pentagonal k
      simp only [Nat.cast_mul] at hmod
      have hq := mod_p_dvd_of_mul_sub (M := 24)
        (C := (a : ℤ) * (6 * m - 1) ^ 2 + (b : ℤ) * (6 * k - 1) ^ 2) hmod ((a : ℤ) + b) (by
          linear_combination ((a : ℤ) + b) * h24z - 12 * (a : ℤ) * hm1 - 12 * (b : ℤ) * hk1)
      obtain ⟨hm', hk'⟩ := prime_dvd_of_mul_sq_add_mul_sq_eq_zero (a := (a : ℤ)) (b := (b : ℤ))
        hleg hq
      exact ⟨pentagonal_scale_lift hp hp5 hm', pentagonal_scale_lift hp hp5 hk'⟩)
    (fun m' k' ↦ by
      dsimp only [φ]
      rw [(pentagonal_scale_eval hp hp5 m').2, (pentagonal_scale_eval hp hp5 k').2]
      push_cast; ring)
  have hcd : D * (a * ((p ^ 2 - 1) / 24) + b * ((p ^ 2 - 1) / 24)) = 1 * (p ^ 2 - 1) := by
    rw [h24div, hc24]; linear_combination c24 * hCD
  simpa only [one_mul] using
    coeff_vanish_iter_of_extract hp.pos _ hrec hvan hD hcd α n i hi1 hip

/-- `f_1 * f_3` vanishing theorem (used in Theorem 3.4, Eq. (3.21)). -/
theorem coeff_E1_E3_vanish_p {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hleg : legendreSym p (-3) = -1) (α n i : ℕ) (hi1 : 1 ≤ i) (hip : i < p) :
    PowerSeries.coeff (p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (p ^ (2 * α + 2) - 1) / 6)
      (pentagonalSeries ℤ * expand 3 (NeZero.ne 3) (pentagonalSeries ℤ)) = 0 := by
  simpa only [PowerSeries.expand_one, AlgHom.coe_id, id_eq] using
    coeff_E_mul_E_vanish_p one_ne_zero (NeZero.ne 3) hp5 (by simpa using hleg)
      (D := 6) (by decide) (by decide) α n i hi1 hip

/-- `f_1 * f_2` vanishing theorem under `legendreSym p (-2) = -1`. -/
theorem coeff_E1_E2_vanish_p {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hleg : legendreSym p (-2) = -1) (α n i : ℕ) (hi1 : 1 ≤ i) (hip : i < p) :
    PowerSeries.coeff (p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (p ^ (2 * α + 2) - 1) / 8)
      (pentagonalSeries ℤ * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) = 0 := by
  simpa only [PowerSeries.expand_one, AlgHom.coe_id, id_eq] using
    coeff_E_mul_E_vanish_p one_ne_zero (NeZero.ne 2) hp5 (by simpa using hleg)
      (D := 8) (by decide) (by decide) α n i hi1 hip

/-- `ψ(q) * ψ(q^3)` vanishing theorem (used in Eq. (3.34)). -/
theorem coeff_psi1_psi3_vanish_p {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hleg : legendreSym p (-3) = -1) (α n i : ℕ) (hi1 : 1 ≤ i) (hip : i < p) :
    PowerSeries.coeff (p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (p ^ (2 * α + 2) - 1) / 2)
      (ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) = 0 := by
  have hp : p.Prime := Fact.out
  have hp_odd : Odd p := prime_odd_of_three_le' hp (by omega)
  obtain ⟨c8, hc8⟩ := eight_dvd_sq_sub_one' hp_odd
  have h8div : (p ^ 2 - 1) / 8 = c8 := by rw [hc8, Nat.mul_div_right _ (by decide)]
  have h8z := eight_sq_sub_one_int' hp_odd
  let φ : ℕ → ℕ := fun m' ↦ p * m' + (p - 1) / 2
  obtain ⟨hrec, hvan⟩ := coeff_mul_extract_of_quad
    (e₁ := fun m : ℕ ↦ m * (m + 1) / 2) (e₂ := fun k : ℕ ↦ 3 * (k * (k + 1) / 2))
    (r₁ := (p ^ 2 - 1) / 8) (r₂ := 3 * ((p ^ 2 - 1) / 8))
    (by simpa only [one_mul] using tri_pair_support 1 one_ne_zero)
    (tri_pair_support 3 (NeZero.ne 3)) φ φ hp.pos 1
    (fun m' ↦ tri_scale_eval' hp_odd m')
    (fun k' ↦ by dsimp only [φ]; rw [tri_scale_eval' hp_odd k']; ring)
    (fun m k hmod ↦ by
      have hm1 : (2 : ℤ) * ((m * (m + 1) / 2 : ℕ) : ℤ) = (m : ℤ) * (m + 1) := by
        exact_mod_cast two_mul_tri_nat' m
      have hk1 : (2 : ℤ) * ((k * (k + 1) / 2 : ℕ) : ℤ) = (k : ℤ) * (k + 1) := by
        exact_mod_cast two_mul_tri_nat' k
      simp only [Nat.cast_mul] at hmod
      have hq := mod_p_dvd_of_mul_sub (M := 8)
        (C := 1 * (2 * (m : ℤ) + 1) ^ 2 + 3 * (2 * (k : ℤ) + 1) ^ 2) hmod 4 (by
          linear_combination 4 * h8z - 4 * hm1 - 12 * hk1)
      obtain ⟨hm', hk'⟩ := dvd_two_add_one_of_sq_cong (a := 1) (b := 3) (by simpa using hleg) hq
      exact ⟨tri_scale_lift' hp_odd hm', tri_scale_lift' hp_odd hk'⟩)
    (fun _ _ ↦ rfl)
  have hcd : 2 * ((p ^ 2 - 1) / 8 + 3 * ((p ^ 2 - 1) / 8)) = 1 * (p ^ 2 - 1) := by
    rw [h8div, hc8]; ring
  simpa only [one_mul, PowerSeries.expand_one, AlgHom.coe_id, id_eq] using
    coeff_vanish_iter_of_extract hp.pos _ hrec hvan (D := 2) (by decide) hcd α n i hi1 hip

private theorem coeff_psi_mul_E_general_vanish_p {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hleg : legendreSym p (-3 * (a : ℤ) * (b : ℤ)) = -1)
    (α n i : ℕ) (hi1 : 1 ≤ i) (hip : i < p) :
    PowerSeries.coeff (p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i +
        (3 * a + b) * (p ^ (2 * α + 2) - 1) / 24)
      (expand a ha (ramanujanPsi ℤ) * expand b hb (pentagonalSeries ℤ)) = 0 := by
  have hp : p.Prime := Fact.out
  have hp_odd : Odd p := prime_odd_of_three_le' hp (by omega)
  obtain ⟨c24, hc24⟩ := twentyFour_dvd_sq_sub_one' hp hp5
  obtain ⟨c8, hc8⟩ := eight_dvd_sq_sub_one' hp_odd
  have h24div : (p ^ 2 - 1) / 24 = c24 := by rw [hc24, Nat.mul_div_right _ (by decide)]
  have h8div : (p ^ 2 - 1) / 8 = c8 := by rw [hc8, Nat.mul_div_right _ (by decide)]
  have h24z := twentyFour_sq_sub_one_int' hp hp5
  have h8z := eight_sq_sub_one_int' hp_odd
  have hleg' : legendreSym p (-(3 * (a : ℤ)) * (b : ℤ)) = -1 := by
    rw [show -(3 * (a : ℤ)) * (b : ℤ) = -3 * (a : ℤ) * (b : ℤ) by ring]; exact hleg
  let φ₁ : ℕ → ℕ := fun m' ↦ p * m' + (p - 1) / 2
  let φ₂ : ℤ → ℤ := fun k' ↦
    if p % 6 = 1 then (p : ℤ) * k' - signedDivSixPM p else -(p : ℤ) * k' - signedDivSixPM p
  have hstep : ∀ (m : ℕ) (k : ℤ),
      ((a * (m * (m + 1) / 2) : ℕ) + (b * pentagonal k : ℕ) : ℤ) ≡
        ((a * ((p ^ 2 - 1) / 8) : ℕ) + (b * ((p ^ 2 - 1) / 24) : ℕ) : ℤ) [ZMOD p] →
      (∃ m', φ₁ m' = m) ∧ ∃ k', φ₂ k' = k := by
    intro m k hmod
    have hm1 : (2 : ℤ) * ((m * (m + 1) / 2 : ℕ) : ℤ) = (m : ℤ) * (m + 1) := by
      exact_mod_cast two_mul_tri_nat' m
    have hk1 := two_mul_natCast_pentagonal k
    simp only [Nat.cast_mul] at hmod
    have hq := mod_p_dvd_of_mul_sub (M := 24)
      (C := 3 * (a : ℤ) * (2 * (m : ℤ) + 1) ^ 2 + (b : ℤ) * (6 * (-k) + 1) ^ 2) hmod
      (3 * (a : ℤ) + b) (by
        linear_combination
          3 * (a : ℤ) * h8z + (b : ℤ) * h24z - 12 * (a : ℤ) * hm1 - 12 * (b : ℤ) * hk1)
    obtain ⟨hm', hk'⟩ := dvd_two_add_one_six_add_one_of_sq_cong (a := 3 * (a : ℤ))
      (b := (b : ℤ)) (m := (m : ℤ)) (k := -k) hleg' hq
    have hk'' : (p : ℤ) ∣ 6 * k - 1 := by
      rw [show 6 * k - 1 = -(6 * (-k) + 1) by ring]; exact dvd_neg.mpr hk'
    exact ⟨tri_scale_lift' hp_odd hm', pentagonal_scale_lift hp hp5 hk''⟩
  obtain ⟨hrec, hvan⟩ := coeff_mul_extract_of_quad
    (e₁ := fun m : ℕ ↦ a * (m * (m + 1) / 2)) (e₂ := fun k : ℤ ↦ b * pentagonal k)
    (r₁ := a * ((p ^ 2 - 1) / 8)) (r₂ := b * ((p ^ 2 - 1) / 24))
    (tri_pair_support a ha) (pentagonal_pair_support b hb)
    φ₁ φ₂ hp.pos ((signedDivSixPM p).negOnePow)
    (fun m' ↦ by dsimp only [φ₁]; rw [tri_scale_eval' hp_odd m']; ring)
    (fun k' ↦ by dsimp only [φ₂]; rw [(pentagonal_scale_eval hp hp5 k').1]; ring)
    hstep
    (fun _ k' ↦ by
      dsimp only [φ₂]; rw [(pentagonal_scale_eval hp hp5 k').2]; simp only [Units.val_mul]; ring)
  have hcd : 24 * (a * ((p ^ 2 - 1) / 8) + b * ((p ^ 2 - 1) / 24)) =
      (3 * a + b) * (p ^ 2 - 1) := by
    rw [h8div, h24div]
    calc 24 * (a * c8 + b * c24) = 3 * a * (8 * c8) + b * (24 * c24) := by ring
      _ = (3 * a + b) * (p ^ 2 - 1) := by rw [← hc8, ← hc24]; ring
  exact coeff_vanish_iter_of_extract hp.pos _ hrec hvan (D := 24) (by decide) hcd α n i hi1 hip

/-- `ψ(q) * f_d` vanishing theorem under `legendreSym p (-3 * d) = -1`. -/
theorem coeff_psi_mul_E_vanish_p {d : ℕ} (hd : d ≠ 0) {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hleg : legendreSym p (-3 * (d : ℤ)) = -1) (α n i : ℕ) (hi1 : 1 ≤ i) (hip : i < p) :
    PowerSeries.coeff (p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i +
        (3 + d) * (p ^ (2 * α + 2) - 1) / 24)
      (ramanujanPsi ℤ * expand d hd (pentagonalSeries ℤ)) = 0 := by
  have h := coeff_psi_mul_E_general_vanish_p one_ne_zero hd hp5 (by simpa using hleg)
    α n i hi1 hip
  simpa only [PowerSeries.expand_one, AlgHom.coe_id, id_eq, mul_one] using h

/-- `f_d * ψ(q^3)` vanishing theorem under `legendreSym p (-9 * d) = -1`. -/
theorem coeff_E_mul_psi3_vanish_p {d : ℕ} (hd : d ≠ 0) {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hleg : legendreSym p (-9 * (d : ℤ)) = -1) (α n i : ℕ) (hi1 : 1 ≤ i) (hip : i < p) :
    PowerSeries.coeff (p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i +
        (d + 9) * (p ^ (2 * α + 2) - 1) / 24)
      (expand d hd (pentagonalSeries ℤ) * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) = 0 := by
  have h := coeff_psi_mul_E_general_vanish_p (NeZero.ne 3) hd hp5 (by simpa using hleg)
    α n i hi1 hip
  rw [mul_comm (expand d hd _), show d + 9 = 3 * 3 + d by omega]; exact h

/-- `f_1^3` vanishing theorem (used in Eq. (4.101)): holds for any odd prime `p`. -/
theorem coeff_E1_cube_vanish_p {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (α n i : ℕ) (hi1 : 1 ≤ i) (hip : i < p) :
    PowerSeries.coeff (p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (p ^ (2 * α + 2) - 1) / 8)
      (pentagonalSeries ℤ ^ 3) = 0 := by
  have hp_odd : Odd p := prime_odd_of_three_le' hp hp3
  obtain ⟨c8, hc8⟩ := eight_dvd_sq_sub_one' hp_odd
  have h8div : (p ^ 2 - 1) / 8 = c8 := by rw [hc8, Nat.mul_div_right _ (by decide)]
  rw [PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries]
  have hrec : ∀ m : ℕ, PowerSeries.coeff (p ^ 2 * m + (p ^ 2 - 1) / 8) (jacobiCubeSeries ℤ) =
      ((((p - 1) / 2 : ℕ) : ℤ).negOnePow * (p : ℤ)) *
        PowerSeries.coeff m (jacobiCubeSeries ℤ) := fun m ↦ by
    rw [show p ^ 2 * m + (p ^ 2 - 1) / 8 = p * (p * m) + (p ^ 2 - 1) / 8 by ring,
      coeff_jacobiCubeSeries_extract_p_mul hp hp3, PowerSeries.coeff_expand_mul]
    simp only [Int.cast_id]
  have hvan : ∀ m j : ℕ, 1 ≤ j → j < p →
      PowerSeries.coeff (p ^ 2 * m + p * j + (p ^ 2 - 1) / 8) (jacobiCubeSeries ℤ) = 0 :=
    fun m j hj1 hjp ↦ by
      rw [show p ^ 2 * m + p * j + (p ^ 2 - 1) / 8 = p * (p * m + j) + (p ^ 2 - 1) / 8 by ring,
        coeff_jacobiCubeSeries_extract_p_mul hp hp3,
        PowerSeries.coeff_expand_of_not_dvd p hp.ne_zero _ (fun hdvd ↦ by
          have hdj : p ∣ j := (Nat.dvd_add_right ⟨m, rfl⟩).mp hdvd
          exact absurd (Nat.le_of_dvd (by omega) hdj) (by omega)), mul_zero]
  have hcd : 8 * ((p ^ 2 - 1) / 8) = 1 * (p ^ 2 - 1) := by rw [h8div, hc8]; ring
  simpa only [one_mul] using
    coeff_vanish_iter_of_extract hp.pos _ hrec hvan (D := 8) (by decide) hcd α n i hi1 hip

/-- `ψ(q) * f_1^3` vanishing theorem under `legendreSym p (-1) = -1`. -/
theorem coeff_psi_mul_E1_cube_vanish_p {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (hleg : legendreSym p (-1) = -1) (α n i : ℕ) (hi1 : 1 ≤ i) (hip : i < p) :
    PowerSeries.coeff (p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (p ^ (2 * α + 2) - 1) / 4)
      (ramanujanPsi ℤ * pentagonalSeries ℤ ^ 3) = 0 := by
  have hp : p.Prime := Fact.out
  have hp_odd : Odd p := prime_odd_of_three_le' hp hp3
  obtain ⟨c8, hc8⟩ := eight_dvd_sq_sub_one' hp_odd
  have h8div : (p ^ 2 - 1) / 8 = c8 := by rw [hc8, Nat.mul_div_right _ (by decide)]
  have h8z := eight_sq_sub_one_int' hp_odd
  rw [PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries]
  let φ : ℕ → ℕ := fun m' ↦ p * m' + (p - 1) / 2
  obtain ⟨hrec, hvan⟩ := coeff_mul_extract_of_quad
    (e₁ := fun m : ℕ ↦ m * (m + 1) / 2) (e₂ := fun k : ℕ ↦ k * (k + 1) / 2)
    (r₁ := (p ^ 2 - 1) / 8) (r₂ := (p ^ 2 - 1) / 8)
    (by simpa only [one_mul] using tri_pair_support 1 one_ne_zero)
    ⟨fun k ↦ PowerSeries.coeff_jacobiCubeSeries_tri ℤ k,
      fun j hj ↦ PowerSeries.coeff_jacobiCubeSeries_eq_zero ℤ fun k hk ↦ hj ⟨k, hk⟩⟩
    φ φ hp.pos (((-1 : ℤ) ^ ((p - 1) / 2)) * (p : ℤ))
    (fun m' ↦ tri_scale_eval' hp_odd m') (fun k' ↦ tri_scale_eval' hp_odd k')
    (fun m k hmod ↦ by
      have hm1 : (2 : ℤ) * ((m * (m + 1) / 2 : ℕ) : ℤ) = (m : ℤ) * (m + 1) := by
        exact_mod_cast two_mul_tri_nat' m
      have hk1 : (2 : ℤ) * ((k * (k + 1) / 2 : ℕ) : ℤ) = (k : ℤ) * (k + 1) := by
        exact_mod_cast two_mul_tri_nat' k
      have hq := mod_p_dvd_of_mul_sub (M := 8)
        (C := 1 * (2 * (m : ℤ) + 1) ^ 2 + 1 * (2 * (k : ℤ) + 1) ^ 2) hmod 2 (by
          linear_combination 2 * h8z - 4 * hm1 - 4 * hk1)
      obtain ⟨hm', hk'⟩ := dvd_two_add_one_of_sq_cong (a := 1) (b := 1)
        (by rw [neg_mul, one_mul]; exact hleg) hq
      exact ⟨tri_scale_lift' hp_odd hm', tri_scale_lift' hp_odd hk'⟩)
    (fun _ k' ↦ by
      dsimp only [φ]
      have hpar : (-1 : ℤ) ^ (p * k' + (p - 1) / 2) =
          (-1 : ℤ) ^ ((p - 1) / 2) * (-1 : ℤ) ^ k' := by
        rw [pow_add, mul_comm ((-1 : ℤ) ^ _), pow_mul, hp_odd.neg_one_pow]
      have hlin : (2 * ((p * k' + (p - 1) / 2 : ℕ) : ℤ) + 1) =
          (p : ℤ) * (2 * (k' : ℤ) + 1) := by
        have hp2 : 2 * ((p - 1) / 2) + 1 = p := by rcases hp_odd with ⟨u, rfl⟩; omega
        exact_mod_cast (by linarith : 2 * (p * k' + (p - 1) / 2) + 1 = p * (2 * k' + 1))
      rw [one_mul, one_mul, hpar, hlin]; ring)
  have hcd : 4 * ((p ^ 2 - 1) / 8 + (p ^ 2 - 1) / 8) = 1 * (p ^ 2 - 1) := by
    rw [h8div, hc8]; ring
  simpa only [one_mul, PowerSeries.expand_one, AlgHom.coe_id, id_eq] using
    coeff_vanish_iter_of_extract hp.pos _ hrec hvan (D := 4) (by decide) hcd α n i hi1 hip

/-- `f_2^2` vanishing theorem under `legendreSym p (-3) = -1` (used in Theorem 3.7, Eq. (3.38) at
line 531): via `f_2^2 = φ(-q^2) * f_4`, exponents satisfy `2m^2 + 4 * pentagonal k ≡ (p^2-1)/6`. -/
theorem coeff_E2_sq_vanish_p {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hleg : legendreSym p (-3) = -1) (α n i : ℕ) (hi1 : 1 ≤ i) (hip : i < p) :
    PowerSeries.coeff (p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (p ^ (2 * α + 2) - 1) / 6)
      (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2) = 0 := by
  have hp : p.Prime := Fact.out
  have hp_odd : Odd p := prime_odd_of_three_le' hp (by omega)
  obtain ⟨c24, hc24⟩ := twentyFour_dvd_sq_sub_one' hp hp5
  have h24div : (p ^ 2 - 1) / 24 = c24 := by rw [hc24, Nat.mul_div_right _ (by decide)]
  have h24z := twentyFour_sq_sub_one_int' hp hp5
  have hfac : expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 =
      expand 2 (NeZero.ne 2) (rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) *
        expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) := by
    have h := congrArg (expand 2 (NeZero.ne 2)) (rescale_neg_one_ramanujanPhi_mul_expand_two ℤ)
    rw [map_mul, map_pow, expand_expand_eq' (NeZero.ne 2) (NeZero.ne 2)] at h
    exact h.symm
  rw [hfac]
  let w₁ : ℕ → ℤ := fun m ↦ if m = 0 then 1 else (-1 : ℤ) ^ m * 2
  have hA : (∀ m : ℕ, PowerSeries.coeff (2 * m ^ 2)
        (expand 2 (NeZero.ne 2) (rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ))) = w₁ m) ∧
      ∀ j : ℕ, j ∉ Set.range (fun m : ℕ ↦ 2 * m ^ 2) →
        PowerSeries.coeff j
          (expand 2 (NeZero.ne 2) (rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ))) = 0 := by
    refine ⟨fun m ↦ ?_, fun j hj ↦ ?_⟩
    · rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_rescale]
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [w₁, PowerSeries.coeff_ramanujanPhi_zero]
      · simp only [w₁, hm0, ↓reduceIte, PowerSeries.coeff_ramanujanPhi_sq (R := ℤ) hm0]
        rw [sq, pow_mul, mul_comm ((-1 : ℤ) ^ m) 2]
        rcases Nat.even_or_odd m with hm | hm
        · rw [hm.neg_one_pow, one_pow, one_mul]; ring
        · rw [hm.neg_one_pow]; rw [hm.neg_one_pow]; ring
    · by_cases h2j : 2 ∣ j
      · obtain ⟨s, rfl⟩ := h2j; rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_rescale]
        have hnsq : ¬ IsSquare s := fun ⟨m, hm⟩ ↦ hj ⟨m, by rw [← sq] at hm; rw [hm]⟩
        rw [PowerSeries.coeff_ramanujanPhi_eq_zero ℤ hnsq, mul_zero]
      · exact PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2j
  let φ₂ : ℤ → ℤ := fun k' ↦
    if p % 6 = 1 then (p : ℤ) * k' - signedDivSixPM p else -(p : ℤ) * k' - signedDivSixPM p
  have hleg31 : legendreSym p (-3 * 1) = -1 := by simpa using hleg
  obtain ⟨hrec, hvan⟩ := coeff_mul_extract_of_quad
    (e₁ := fun m : ℕ ↦ 2 * m ^ 2) (e₂ := fun k : ℤ ↦ 4 * pentagonal k)
    (r₁ := 0) (r₂ := 4 * ((p ^ 2 - 1) / 24))
    hA (pentagonal_pair_support 4 (NeZero.ne 4))
    (fun m' ↦ p * m') φ₂ hp.pos ((signedDivSixPM p).negOnePow)
    (fun m' ↦ by ring)
    (fun k' ↦ by dsimp only [φ₂]; rw [(pentagonal_scale_eval hp hp5 k').1]; ring)
    (fun m k hmod ↦ by
      have hk1 := two_mul_natCast_pentagonal k
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, zero_add] at hmod
      have hq := mod_p_dvd_of_mul_sub (M := 6)
        (C := 3 * (2 * (m : ℤ)) ^ 2 + 1 * (6 * k - 1) ^ 2) hmod 1 (by
          linear_combination h24z - 12 * hk1)
      obtain ⟨hm', hk'⟩ := prime_dvd_of_mul_sq_add_mul_sq_eq_zero (a := 3) (b := 1) hleg31 hq
      have hcop : IsCoprime (p : ℤ) 2 := (Nat.coprime_two_right.mpr hp_odd).isCoprime
      have hpm : p ∣ m := by exact_mod_cast hcop.dvd_of_dvd_mul_left hm'
      exact ⟨⟨m / p, Nat.mul_div_cancel' hpm⟩, pentagonal_scale_lift hp hp5 hk'⟩)
    (fun m' k' ↦ by
      dsimp only [φ₂]
      rw [(pentagonal_scale_eval hp hp5 k').2]
      have hw1 : w₁ (p * m') = w₁ m' := by
        dsimp only [w₁]
        rcases eq_or_ne m' 0 with rfl | hm0
        · simp
        · have hpm0 : p * m' ≠ 0 := mul_ne_zero hp.ne_zero hm0
          simp only [hm0, hpm0, ↓reduceIte]
          rw [pow_mul, hp_odd.neg_one_pow]
      rw [hw1]; push_cast; ring)
  have hcd : 6 * (0 + 4 * ((p ^ 2 - 1) / 24)) = 1 * (p ^ 2 - 1) := by
    rw [h24div, hc24]; ring
  simpa only [zero_add, one_mul] using
    coeff_vanish_iter_of_extract hp.pos _ hrec hvan (D := 6) (by decide) hcd α n i hi1 hip

end ExtractionEngine

end Papers.arxiv_2508_16346
