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

public import Papers.arxiv_2508_16346.GeneratingSeries
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.Tactic

/-!
# Ramanujan's General Theta Function and Cui–Gu / Liu–Wang $p$-Dissections

Formalization of Ramanujan's general theta function `ramanujanF` ($f(a, b)$), the Cui–Gu
$p$-dissections of $f_1$ (Eq. (2.22)) and $\psi(q)$ (Eq. (2.23)), and the Liu–Wang
$p$-dissection of $f_1^3$ (Eq. (2.24)) together with coefficient extraction for
`jacobiCubeSeries` (`coeff_jacobiCubeSeries_extract_p_mul`), from Section 2 of
K. C. Ajeyakashi, H. S. Sumanth Bharadwaj, and S. Chandankumar,
*Extending Recent Congruence Results on $t$-Schur Overpartitions* (`arXiv:2508.16346v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_16346.ramanujanF`, `Papers.arxiv_2508_16346.ramanujanF_def`,
  `Papers.arxiv_2508_16346.ramanujanF_comm`,
  `Papers.arxiv_2508_16346.ramanujanF_neg_X_neg_X_sq`,
  `Papers.arxiv_2508_16346.ramanujanF_X_X_cube`.
- `Papers.arxiv_2508_16346.signedDivSixPM`,
  `Papers.arxiv_2508_16346.pentagonalSeries_p_dissect`,
  `Papers.arxiv_2508_16346.pentagonal_residue_iff`.
- `Papers.arxiv_2508_16346.ramanujanPsi_p_dissect`,
  `Papers.arxiv_2508_16346.ramanujanPsi_p_dissect_quot`,
  `Papers.arxiv_2508_16346.tri_residue_ne`.
- `Papers.arxiv_2508_16346.liuWangBDoubled`, `Papers.arxiv_2508_16346.liuWangB`,
  `Papers.arxiv_2508_16346.two_mul_pentagonalSeries_cube_p_dissect`,
  `Papers.arxiv_2508_16346.pentagonalSeries_cube_p_dissect_field`,
  `Papers.arxiv_2508_16346.coeff_jacobiCubeSeries_extract_p_mul`.

## Source correspondence

- `t-_Schur_Overpartions.tex`, Section 2 (`Preliminaries`,
  lines 172–181 and lines 300–334): $f(a,b)$, Eq. (2.22), Eq. (2.23), and Eq. (2.24).

## Formalization Notes

None.
-/

public section

open QAnalogue
open PowerSeries (X expand rescale pentagonalSeries ramanujanPsi jacobiCubeSeries)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2508_16346

/-! ### Private Helpers -/

private lemma two_mul_tri_nat (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma prime_odd_of_three_le {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) : Odd p :=
  Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))

private lemma negOnePow_mul_odd {p : ℕ} (hp : Odd p) (a b : ℤ) :
    ((p : ℤ) * a + b).negOnePow = a.negOnePow * b.negOnePow := by
  rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]
  rcases hp with ⟨m, rfl⟩; exact ⟨(m : ℤ) * a, by push_cast; ring⟩

private lemma negOnePow_eq_pow_natAbs {R : Type*} [Ring R] (k : ℤ) :
    (k.negOnePow : R) = (-1 : R) ^ k.natAbs := by simp [Int.coe_negOnePow]

private lemma odd_prime_mod_six {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h3 : p % 3 ≠ 0 := fun h ↦
    absurd (hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)) (by omega)
  have := Nat.mod_lt p (by decide : 0 < 6); interval_cases h6 : p % 6 <;> omega

private lemma twentyFour_dvd_sq_sub_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    24 ∣ p ^ 2 - 1 := by
  set q := p / 6
  rcases odd_prime_mod_six hp hp5 with h | h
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

private lemma twentyFour_sq_sub_one_int {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (24 : ℤ) * ((p ^ 2 - 1) / 24 : ℕ) = (p : ℤ) ^ 2 - 1 := by
  obtain ⟨c, hc⟩ := twentyFour_dvd_sq_sub_one hp hp5
  rw [hc, Nat.mul_div_right _ (by decide)]; zify [show 1 ≤ p ^ 2 by nlinarith] at hc; linarith

private lemma eight_dvd_sq_sub_one {p : ℕ} (hp : Odd p) : 8 ∣ p ^ 2 - 1 := by
  rcases hp with ⟨m, rfl⟩; obtain ⟨t, ht⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self m)
  have : (2 * m + 1) ^ 2 = 8 * t + 1 := by nlinarith
  exact ⟨t, by omega⟩

private lemma eight_sq_sub_one_int {p : ℕ} (hp : Odd p) :
    (8 : ℤ) * ((p ^ 2 - 1) / 8 : ℕ) = (p : ℤ) ^ 2 - 1 := by
  obtain ⟨c, hc⟩ := eight_dvd_sq_sub_one hp; have : 1 ≤ p := by rcases hp with ⟨m, rfl⟩; omega
  rw [hc, Nat.mul_div_right _ (by decide)]; zify [show 1 ≤ p ^ 2 by nlinarith] at hc; linarith

private lemma int_prime_dvd_of_dvd_pow {p : ℕ} (hp : p.Prime) {a : ℤ} {n : ℕ}
    (h : (p : ℤ) ∣ a ^ n) : (p : ℤ) ∣ a := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h

/-! ### Ramanujan's General Theta Function $f(a, b)$ -/

section RamanujanF

/-- Ramanujan's general theta function
`f(a, b) = ∑_{k ∈ ℤ} a^{k(k+1)/2} b^{k(k-1)/2}` in `R⟦X⟧`. -/
noncomputable def ramanujanF {R : Type*} [CommRing R] (a b : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff n (∑ k ∈ Finset.Icc (-(n : ℤ)) n, jacobiTerm a b k)

theorem ramanujanF_def {R : Type*} [CommRing R] (a b : R⟦X⟧) :
    ramanujanF a b = PowerSeries.mk fun n ↦
      PowerSeries.coeff n (∑ k ∈ Finset.Icc (-(n : ℤ)) n, jacobiTerm a b k) := by rfl

@[simp, grind =] lemma coeff_ramanujanF {R : Type*} [CommRing R] (a b : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (ramanujanF a b) =
      PowerSeries.coeff n (∑ k ∈ Finset.Icc (-(n : ℤ)) n, jacobiTerm a b k) := by
  rw [ramanujanF_def, PowerSeries.coeff_mk]

/-- Convergence of `∑_{k ∈ ℤ} jacobiTerm a b k` to `ramanujanF a b`. -/
theorem hasSum_ramanujanF {R : Type*} [CommRing R] [TopologicalSpace R] {a b : R⟦X⟧}
    (ha : PowerSeries.constantCoeff a = 0) (hb : PowerSeries.constantCoeff b = 0) :
    HasSum (jacobiTerm a b) (ramanujanF a b) := by
  rw [ramanujanF_def]; exact PowerSeries.hasSum_jacobiTerm ha hb

/-- `tsum` representation `ramanujanF a b = ∑' k : ℤ, jacobiTerm a b k`. -/
theorem ramanujanF_eq_tsum {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] {a b : R⟦X⟧}
    (ha : PowerSeries.constantCoeff a = 0) (hb : PowerSeries.constantCoeff b = 0) :
    ramanujanF a b = ∑' k : ℤ, jacobiTerm a b k := (hasSum_ramanujanF ha hb).tsum_eq.symm

/-- Symmetry `f(a, b) = f(b, a)` of Ramanujan's general theta function. -/
theorem ramanujanF_comm {R : Type*} [CommRing R] (a b : R⟦X⟧) :
    ramanujanF a b = ramanujanF b a := by
  ext n; rw [coeff_ramanujanF, coeff_ramanujanF, map_sum, map_sum]
  refine Finset.sum_nbij' (fun k : ℤ ↦ -k) (fun k : ℤ ↦ -k)
    (fun _ hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
    (fun _ hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega) (fun _ _ ↦ neg_neg _) (fun _ _ ↦ neg_neg _)
    (fun k _ ↦ congrArg (PowerSeries.coeff n) (jacobiTerm_neg b a k).symm)

/-- `expand m` commutes with `ramanujanF`. -/
theorem expand_ramanujanF {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) {a b : R⟦X⟧}
    (ha : PowerSeries.constantCoeff a = 0) (hb : PowerSeries.constantCoeff b = 0) :
    expand m hm (ramanujanF a b) = ramanujanF (expand m hm a) (expand m hm b) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  rw [ramanujanF_eq_tsum ha hb,
    PowerSeries.expand_tsum (PowerSeries.summable_jacobiTerm ha hb) m hm,
    ramanujanF_eq_tsum (by simp [ha]) (by simp [hb])]
  exact tsum_congr fun k ↦ map_jacobiTerm (expand m hm : R⟦X⟧ →ₐ[R] R⟦X⟧).toRingHom a b k

private lemma jacobiTerm_X_pow_pair_ofNat {R : Type*} [CommRing R] (u v n : ℕ) :
    jacobiTerm ((X : R⟦X⟧) ^ u) (X ^ v) (n : ℤ) =
      (X : R⟦X⟧) ^ (u * (n * (n + 1) / 2) + v * (n * (n - 1) / 2)) := by
  rw [← Int.ofNat_eq_natCast]; simp [← pow_mul, ← pow_add]

private lemma jacobiTerm_X_pow_pair_negSucc {R : Type*} [CommRing R] (u v n : ℕ) :
    jacobiTerm ((X : R⟦X⟧) ^ u) (X ^ v) (Int.negSucc n) =
      (X : R⟦X⟧) ^ (u * (n * (n + 1) / 2) + v * ((n + 1) * (n + 2) / 2)) := by
  simp [← pow_mul, ← pow_add]

private lemma jacobiTerm_neg_X_neg_X_sq {R : Type*} [CommRing R] (k : ℤ) :
    jacobiTerm (-X : R⟦X⟧) (-(X ^ 2)) k = (k.negOnePow : R⟦X⟧) * X ^ pentagonal k := by
  rw [jacobiTerm_neg_neg, negOnePow_eq_pow_natAbs]; congr 1
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast]; have hc := two_mul_natCast_pentagonal (n : ℤ)
    simpa only [pow_one] using (jacobiTerm_X_pow_pair_ofNat (R := R) 1 2 n).trans
      (congrArg ((X : R⟦X⟧) ^ ·) (by
        rcases n with _ | m
        · simp [pentagonal_def]
        · have ha := two_mul_tri_nat (m + 1); have hb := two_mul_tri_nat m
          rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]
          zify at ha hb ⊢; push_cast at ha hb hc ⊢; linarith))
  | negSucc n =>
    have ha := two_mul_tri_nat n; have hb := two_mul_tri_nat (n + 1)
    have hc := two_mul_natCast_pentagonal (Int.negSucc n)
    simpa only [pow_one] using (jacobiTerm_X_pow_pair_negSucc (R := R) 1 2 n).trans
      (congrArg ((X : R⟦X⟧) ^ ·) (by
        rw [show n + 2 = n + 1 + 1 from rfl]
        rw [Int.negSucc_eq] at hc ⊢; zify at ha hb ⊢; linarith))

/-- `f(-X, -X^2) = f_1` (`pentagonalSeries R`). -/
theorem ramanujanF_neg_X_neg_X_sq (R : Type*) [CommRing R] :
    ramanujanF (-X : R⟦X⟧) (-(X ^ 2)) = pentagonalSeries R := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  rw [ramanujanF_eq_tsum (by simp) (by simp), PowerSeries.WithPiTopology.pentagonalSeries_eq_tsum]
  exact tsum_congr fun k ↦ jacobiTerm_neg_X_neg_X_sq k

/-- `f(-X^m, -X^(2m)) = f_m` (`expand m (pentagonalSeries R)`). -/
theorem ramanujanF_neg_X_pow_eq_expand {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) :
    ramanujanF (-X ^ m : R⟦X⟧) (-X ^ (2 * m)) = expand m hm (pentagonalSeries R) := by
  rw [← ramanujanF_neg_X_neg_X_sq R, expand_ramanujanF hm (by simp) (by simp)]
  simp [← pow_mul, mul_comm 2 m]

/-- `f(X, X^3) = ψ(X)` (`ramanujanPsi R`). -/
theorem ramanujanF_X_X_cube (R : Type*) [CommRing R] :
    ramanujanF (X : R⟦X⟧) (X ^ 3) = ramanujanPsi R := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  rw [ramanujanF_comm, ramanujanF_eq_tsum (by simp) (by simp), PowerSeries.ramanujanPsi_eq_tsum]
  let e : ℤ ≃ ℕ :=
    { toFun := fun | Int.ofNat n => 2 * n | Int.negSucc n => 2 * n + 1
      invFun := fun n ↦ if n % 2 = 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2)
      left_inv := fun k ↦ by cases k <;> simp [Nat.mul_add_div]
      right_inv := fun n ↦ by
        rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
        · simp
        · simp [show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega] }
  rw [← e.tsum_eq]; refine tsum_congr fun k ↦ ?_; cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast]
    simpa only [pow_one] using (jacobiTerm_X_pow_pair_ofNat (R := R) 3 1 n).trans
      (congrArg ((X : R⟦X⟧) ^ ·) (by
        change 3 * (n * (n + 1) / 2) + 1 * (n * (n - 1) / 2) = 2 * n * (2 * n + 1) / 2
        rcases n with _ | m
        · simp
        · have ha := two_mul_tri_nat (m + 1); have hb := two_mul_tri_nat m
          have hc := two_mul_tri_nat (2 * (m + 1))
          rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]; zify at ha hb hc ⊢; linarith))
  | negSucc n =>
    simpa only [pow_one] using (jacobiTerm_X_pow_pair_negSucc (R := R) 3 1 n).trans
      (congrArg ((X : R⟦X⟧) ^ ·) (by
        change 3 * (n * (n + 1) / 2) + 1 * ((n + 1) * (n + 1 + 1) / 2) =
          (2 * n + 1) * (2 * n + 1 + 1) / 2
        have ha := two_mul_tri_nat n; have hb := two_mul_tri_nat (n + 1)
        have hc := two_mul_tri_nat (2 * n + 1); zify at ha hb hc ⊢; linarith))

end RamanujanF

/-! ### Cui–Gu $p$-Dissection of $f_1$ (Eq. (2.22)) -/

section CuiGuPentagonal

/-- The distinguished residue `(±p - 1) / 6` in Cui–Gu's $p$-dissection of $f_1$ (Eq. (2.22)). -/
def signedDivSixPM (p : ℕ) : ℤ := if p % 6 = 1 then ((p : ℤ) - 1) / 6 else (-(p : ℤ) - 1) / 6

theorem signedDivSixPM_def (p : ℕ) :
    signedDivSixPM p = if p % 6 = 1 then ((p : ℤ) - 1) / 6 else (-(p : ℤ) - 1) / 6 := by rfl

lemma six_mul_signedDivSixPM_add_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    6 * signedDivSixPM p + 1 = if p % 6 = 1 then (p : ℤ) else -(p : ℤ) := by
  rw [signedDivSixPM_def]; rcases odd_prime_mod_six hp hp5 with h | h <;> simp [h] <;> omega

lemma signedDivSixPM_mem_Icc {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    signedDivSixPM p ∈ Finset.Icc ((1 - (p : ℤ)) / 2) (((p : ℤ) - 1) / 2) := by
  rw [Finset.mem_Icc, signedDivSixPM_def]
  rcases odd_prime_mod_six hp hp5 with h | h <;> simp only [h, ↓reduceIte] <;> omega

lemma pentagonal_signedDivSixPM {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ((3 * signedDivSixPM p ^ 2 + signedDivSixPM p) / 2).toNat = (p ^ 2 - 1) / 24 := by
  have hs := six_mul_signedDivSixPM_add_one hp hp5
  obtain ⟨c, hc⟩ := twentyFour_dvd_sq_sub_one hp hp5
  have h24z : (24 : ℤ) * c = (p : ℤ) ^ 2 - 1 := by
    zify [show 1 ≤ p ^ 2 by nlinarith] at hc; linarith
  have heq : 12 * (3 * signedDivSixPM p ^ 2 + signedDivSixPM p) = (p : ℤ) ^ 2 - 1 := by
    split_ifs at hs <;> nlinarith
  rw [show (3 * signedDivSixPM p ^ 2 + signedDivSixPM p) / 2 = (c : ℤ) by omega,
    Int.toNat_natCast, hc, Nat.mul_div_right _ (by decide)]

/-- For prime `p ≥ 5` and `(1 - p)/2 ≤ k ≤ (p - 1)/2`,
`(3k^2 + k)/2 ≡ (p^2 - 1)/24 [ZMOD p] ↔ (6k + 1)^2 ≡ 0 [ZMOD p] ↔ k = signedDivSixPM p`. -/
theorem pentagonal_residue_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {k : ℤ}
    (hk1 : (1 - (p : ℤ)) / 2 ≤ k) (hk2 : k ≤ ((p : ℤ) - 1) / 2) :
    ((3 * k ^ 2 + k) / 2 ≡ (((p ^ 2 - 1) / 24 : ℕ) : ℤ) [ZMOD p] ↔
      (6 * k + 1) ^ 2 ≡ 0 [ZMOD p]) ∧
    ((6 * k + 1) ^ 2 ≡ 0 [ZMOD p] ↔ k = signedDivSixPM p) := by
  have hcop : IsCoprime (24 : ℤ) (p : ℤ) := by
    refine ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun h ↦ ?_).symm.isCoprime
    rcases hp.dvd_mul.mp (show p ∣ 8 * 3 from h) with h' | h'
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from h')); omega
    · have := Nat.le_of_dvd (by decide) h'; omega
  have h24 := twentyFour_sq_sub_one_int hp hp5
  have hdiff : 24 * ((((p ^ 2 - 1) / 24 : ℕ) : ℤ) - (3 * k ^ 2 + k) / 2) =
      (p : ℤ) ^ 2 - (6 * k + 1) ^ 2 := by
    rcases Int.even_mul_succ_self k with ⟨u, hu⟩
    have ht : 3 * k ^ 2 + k = 2 * (k ^ 2 + u) := by linarith
    rw [ht, Int.mul_ediv_cancel_left _ two_ne_zero]; linarith
  refine ⟨?_, ?_⟩
  · rw [Int.modEq_iff_dvd, Int.modEq_zero_iff_dvd]
    refine ⟨fun h ↦ ?_, fun h ↦ hcop.symm.dvd_of_dvd_mul_left
      (by rw [hdiff]; exact dvd_sub (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)) h)⟩
    have hmul : (p : ℤ) ∣ (p : ℤ) ^ 2 - (6 * k + 1) ^ 2 := by
      rw [← hdiff]; exact dvd_mul_of_dvd_right h 24
    simpa using dvd_sub (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)) hmul
  · refine ⟨fun h ↦ ?_, ?_⟩
    · rcases int_prime_dvd_of_dvd_pow hp (Int.modEq_zero_iff_dvd.mp h) with ⟨q, hq⟩
      have hs := six_mul_signedDivSixPM_add_one hp hp5
      rcases prime_odd_of_three_le hp (by omega) with ⟨m, rfl⟩
      have hm1 : -(m : ℤ) ≤ k := by
        have : (1 - ((2 * m + 1 : ℕ) : ℤ)) / 2 = -(m : ℤ) := by push_cast; omega
        omega
      have hm2 : k ≤ (m : ℤ) := by
        have : (((2 * m + 1 : ℕ) : ℤ) - 1) / 2 = (m : ℤ) := by push_cast; omega
        omega
      push_cast at hq; have : -2 ≤ q := by nlinarith
      have : q ≤ 2 := by nlinarith
      rcases odd_prime_mod_six hp hp5 with h6 | h6 <;> simp only [h6, ↓reduceIte] at hs
      · have hq1 : q = 1 := by interval_cases q <;> omega
        subst q; omega
      · have hq1 : q = -1 := by interval_cases q <;> omega
        subst q; omega
    · rintro rfl; rw [Int.modEq_zero_iff_dvd]
      have hs := six_mul_signedDivSixPM_add_one hp hp5; split_ifs at hs <;> rw [hs] <;> simp

private lemma jacobiTerm_neg_X_pow_pentagonal {R : Type*} [CommRing R] {p : ℕ} (hp : Odd p)
    {k : ℤ} (hk1 : (1 - (p : ℤ)) / 2 ≤ k) (hk2 : k ≤ ((p : ℤ) - 1) / 2) (j : ℤ) :
    ((k.negOnePow : R⟦X⟧) * X ^ ((3 * k ^ 2 + k) / 2).toNat) *
        jacobiTerm (-(X ^ ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat))
          (-(X ^ ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat)) j =
      (((-(p * j + k)).negOnePow : R⟦X⟧) * X ^ pentagonal (-(p * j + k))) := by
  obtain ⟨m, rfl⟩ := hp
  have hm1 : -(m : ℤ) ≤ k := by
    have : (1 - ((2 * m + 1 : ℕ) : ℤ)) / 2 = -(m : ℤ) := by push_cast; omega
    omega
  have hm2 : k ≤ (m : ℤ) := by
    have : (((2 * m + 1 : ℕ) : ℤ) - 1) / 2 = (m : ℤ) := by push_cast; omega
    omega
  have hu_pos : 0 < 3 * ((2 * m + 1 : ℕ) : ℤ) ^ 2 + (6 * k + 1) * (2 * m + 1 : ℕ) := by
    push_cast; nlinarith
  have hv_pos : 0 < 3 * ((2 * m + 1 : ℕ) : ℤ) ^ 2 - (6 * k + 1) * (2 * m + 1 : ℕ) := by
    push_cast; nlinarith
  have hu_div_nonneg :
      0 ≤ (3 * ((2 * m + 1 : ℕ) : ℤ) ^ 2 + (6 * k + 1) * (2 * m + 1 : ℕ)) / 2 :=
    Int.ediv_nonneg hu_pos.le (by decide)
  have hv_div_nonneg :
      0 ≤ (3 * ((2 * m + 1 : ℕ) : ℤ) ^ 2 - (6 * k + 1) * (2 * m + 1 : ℕ)) / 2 :=
    Int.ediv_nonneg hv_pos.le (by decide)
  set u := ((3 * ((2 * m + 1 : ℕ) : ℤ) ^ 2 + (6 * k + 1) * (2 * m + 1 : ℕ)) / 2).toNat
  set v := ((3 * ((2 * m + 1 : ℕ) : ℤ) ^ 2 - (6 * k + 1) * (2 * m + 1 : ℕ)) / 2).toNat
  have hu_eq : 2 * (u : ℤ) =
      3 * ((2 * m + 1 : ℕ) : ℤ) ^ 2 + (6 * k + 1) * (2 * m + 1 : ℕ) := by
    dsimp only [u]; rw [Int.toNat_of_nonneg hu_div_nonneg,
      show 3 * ((2 * m + 1 : ℕ) : ℤ) ^ 2 + (6 * k + 1) * (2 * m + 1 : ℕ) =
        2 * (6 * (m : ℤ) ^ 2 + 7 * m + 2 + 6 * k * m + 3 * k) by push_cast; ring,
      Int.mul_ediv_cancel_left _ two_ne_zero]
  have hv_eq : 2 * (v : ℤ) =
      3 * ((2 * m + 1 : ℕ) : ℤ) ^ 2 - (6 * k + 1) * (2 * m + 1 : ℕ) := by
    dsimp only [v]; rw [Int.toNat_of_nonneg hv_div_nonneg,
      show 3 * ((2 * m + 1 : ℕ) : ℤ) ^ 2 - (6 * k + 1) * (2 * m + 1 : ℕ) =
        2 * (6 * (m : ℤ) ^ 2 + 5 * m + 1 - 6 * k * m - 3 * k) by push_cast; ring,
      Int.mul_ediv_cancel_left _ two_ne_zero]
  have hek_eq : 2 * (((3 * k ^ 2 + k) / 2).toNat : ℤ) = 3 * k ^ 2 + k := by
    rcases Int.even_mul_succ_self k with ⟨t, ht⟩
    have hnn : 0 ≤ (3 * k ^ 2 + k) / 2 :=
      Int.ediv_nonneg (by rcases le_or_gt 0 k with hk | hk <;> nlinarith) (by decide)
    rw [Int.toNat_of_nonneg hnn, show 3 * k ^ 2 + k = 2 * (k ^ 2 + t) by linarith,
      Int.mul_ediv_cancel_left _ two_ne_zero]
  have hsign : (k.negOnePow : R⟦X⟧) * (j.negOnePow : R⟦X⟧) =
      (((-(((2 * m + 1 : ℕ) : ℤ) * j + k)).negOnePow : ℤ) : R⟦X⟧) := by
    rw [Int.negOnePow_neg, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, add_comm k j]
    congr 2; rw [negOnePow_mul_odd ⟨m, rfl⟩ j k, ← Int.negOnePow_add]
  rw [jacobiTerm_neg_neg, ← negOnePow_eq_pow_natAbs, ← mul_assoc, mul_right_comm _ (X ^ _),
    mul_assoc, hsign]; congr 1
  cases j with
  | ofNat q =>
    rw [Int.ofNat_eq_natCast, jacobiTerm_X_pow_pair_ofNat, ← pow_add]; congr 1
    have hq3 := two_mul_natCast_pentagonal_neg (((2 * m + 1 : ℕ) : ℤ) * q + k)
    rcases q with _ | q'
    · push_cast at hq3 hu_eq hv_eq ⊢; simp at hq3 ⊢; linarith
    · rw [Nat.add_sub_cancel, Nat.mul_comm (q' + 1) q']
      have hq1' : 2 * (u : ℤ) * (2 * ((q' + 1) * (q' + 1 + 1) / 2 : ℕ)) =
          2 * (u : ℤ) * ((q' + 1 : ℕ) * ((q' + 1 : ℕ) + 1)) := by
        exact_mod_cast congrArg (2 * u * ·) (two_mul_tri_nat (q' + 1))
      have hq2' : 2 * (v : ℤ) * (2 * (q' * (q' + 1) / 2 : ℕ)) =
          2 * (v : ℤ) * ((q' : ℕ) * ((q' : ℕ) + 1)) := by
        exact_mod_cast congrArg (2 * v * ·) (two_mul_tri_nat q')
      push_cast at hq3 hu_eq hv_eq hq1' hq2' ⊢; zify
      exact Int.eq_of_mul_eq_mul_left (by decide : (4 : ℤ) ≠ 0) (by
        linear_combination 2 * hek_eq + hq1' + hq2' +
          ((q' : ℤ) + 1) * ((q' : ℤ) + 2) * hu_eq + (q' : ℤ) * ((q' : ℤ) + 1) * hv_eq - 2 * hq3)
  | negSucc q =>
    rw [jacobiTerm_X_pow_pair_negSucc, ← pow_add]; congr 1
    have hq3 := two_mul_natCast_pentagonal_neg (((2 * m + 1 : ℕ) : ℤ) * Int.negSucc q + k)
    have hq1' : 2 * (u : ℤ) * (2 * (q * (q + 1) / 2 : ℕ)) =
        2 * (u : ℤ) * ((q : ℕ) * ((q : ℕ) + 1)) := by
      exact_mod_cast congrArg (2 * u * ·) (two_mul_tri_nat q)
    have hq2' : 2 * (v : ℤ) * (2 * ((q + 1) * (q + 2) / 2 : ℕ)) =
        2 * (v : ℤ) * ((q + 1 : ℕ) * ((q + 1 : ℕ) + 1)) := by
      exact_mod_cast congrArg (2 * v * ·) (two_mul_tri_nat (q + 1))
    rw [Int.negSucc_eq] at hq3 ⊢; push_cast at hq3 hu_eq hv_eq hq1' hq2' ⊢; zify
    exact Int.eq_of_mul_eq_mul_left (by decide : (4 : ℤ) ≠ 0) (by
      linear_combination 2 * hek_eq + hq1' + hq2' + (q : ℤ) * ((q : ℤ) + 1) * hu_eq +
        ((q : ℤ) + 1) * ((q : ℤ) + 2) * hv_eq - 2 * hq3)

/-- **Cui–Gu $p$-dissection of $f_1$ (Eq. (2.22))**: for any prime `p ≥ 5` and any commutative
ring `R`, `pentagonalSeries R` splits over `k ∈ [(1 - p) / 2, (p - 1) / 2]` with the isolated
`k = signedDivSixPM p` term yielding `(-1)^{(±p-1)/6} q^{(p^2-1)/24} f_{p^2}`. -/
theorem pentagonalSeries_p_dissect {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (R : Type*) [CommRing R] :
    pentagonalSeries R =
      (∑ k ∈ (Finset.Icc ((1 - (p : ℤ)) / 2) (((p : ℤ) - 1) / 2)).erase (signedDivSixPM p),
        (k.negOnePow : R⟦X⟧) * X ^ ((3 * k ^ 2 + k) / 2).toNat *
          ramanujanF (-(X ^ ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat))
            (-(X ^ ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat))) +
      ((signedDivSixPM p).negOnePow : R⟦X⟧) * X ^ ((p ^ 2 - 1) / 24) *
        expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero) (pentagonalSeries R) := by
  let : UniformSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have : DiscreteUniformity R := ⟨rfl⟩
  have hp_odd : Odd p := prime_odd_of_three_le hp (by omega)
  set s := Finset.Icc ((1 - (p : ℤ)) / 2) (((p : ℤ) - 1) / 2); set h : ℤ := ((p : ℤ) - 1) / 2
  have hp_eq : (p : ℤ) = 2 * h + 1 := by rcases hp_odd with ⟨m, rfl⟩; dsimp [h]; omega
  let e : s × ℤ ≃ ℤ :=
    { toFun := fun x ↦ (p : ℤ) * x.2 + x.1.1
      invFun := fun n ↦ (⟨(n + h) % (p : ℤ) - h, Finset.mem_Icc.mpr (by
        have := Int.emod_nonneg (n + h) (by omega : (p : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos (n + h) (by omega : (0 : ℤ) < p); omega)⟩, (n + h) / (p : ℤ))
      left_inv := fun ⟨⟨k, hk⟩, j⟩ ↦ by
        rw [Finset.mem_Icc] at hk; have hlt : 0 ≤ k + h ∧ k + h < (p : ℤ) := by omega
        have hsum : (p : ℤ) * j + k + h = (p : ℤ) * j + (k + h) := by ring
        ext
        · simp only [hsum, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hlt.1 hlt.2]; omega
        · simp only [hsum, Int.mul_add_ediv_left _ _ (by omega : (p : ℤ) ≠ 0),
            Int.ediv_eq_zero_of_lt hlt.1 hlt.2, add_zero]
      right_inv := fun n ↦ by
        have hdiv := Int.mul_ediv_add_emod (n + h) (p : ℤ); dsimp only; linarith }
  have hsum_all : Summable fun n : ℤ ↦ (((-n).negOnePow : R⟦X⟧) * X ^ pentagonal (-n)) :=
    (Equiv.neg ℤ).summable_iff.mpr
      (PowerSeries.WithPiTopology.hasSum_pentagonalSeries (R := R)).summable
  have hsum_prod : Summable fun x : s × ℤ ↦
      (((-e x).negOnePow : R⟦X⟧) * X ^ pentagonal (-e x)) := e.summable_iff.mpr hsum_all
  have hp_eq_sum : pentagonalSeries R =
      ∑ k ∈ s, (k.negOnePow : R⟦X⟧) * X ^ ((3 * k ^ 2 + k) / 2).toNat *
        ramanujanF (-(X ^ ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat))
          (-(X ^ ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat)) := by
    rw [PowerSeries.WithPiTopology.pentagonalSeries_eq_tsum, ← (Equiv.neg ℤ).tsum_eq]
    simp only [Equiv.neg_apply]
    rw [← e.tsum_eq,
      hsum_prod.tsum_prod' (fun b ↦ hsum_prod.comp_injective (Prod.mk_right_injective b)),
      tsum_fintype, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun ⟨k, hk⟩ _ ↦ ?_; dsimp only
    have hk' := Finset.mem_Icc.mp hk
    have h1 : 1 - (p : ℤ) ≤ 2 * k := by omega
    have h2 : 2 * k ≤ (p : ℤ) - 1 := by omega
    have hu_pos : 0 < ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat := by
      have : 2 ≤ 3 * (p : ℤ) ^ 2 + (6 * k + 1) * p := by nlinarith
      omega
    have hv_pos : 0 < ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat := by
      have : 2 ≤ 3 * (p : ℤ) ^ 2 - (6 * k + 1) * p := by nlinarith
      omega
    have hcu : PowerSeries.constantCoeff
        (-(X ^ ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat) : R⟦X⟧) = 0 := by
      simp [hu_pos.ne']
    have hcv : PowerSeries.constantCoeff
        (-(X ^ ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat) : R⟦X⟧) = 0 := by
      simp [hv_pos.ne']
    rw [ramanujanF_eq_tsum hcu hcv, ← (PowerSeries.summable_jacobiTerm hcu hcv).tsum_mul_left]
    exact tsum_congr fun j ↦ (jacobiTerm_neg_X_pow_pentagonal hp_odd hk'.1 hk'.2 j).symm
  conv_lhs => rw [hp_eq_sum]
  rw [← Finset.add_sum_erase s _ (signedDivSixPM_mem_Icc hp hp5), add_comm,
    pentagonal_signedDivSixPM hp hp5]
  have hs6 := six_mul_signedDivSixPM_add_one hp hp5; have hp2_ne := pow_ne_zero 2 hp.ne_zero
  have hdiv2 : ∀ a : ℕ, ((2 * ((a : ℤ) ^ 2)) / 2).toNat = a ^ 2 := fun a ↦ by
    rw [Int.mul_ediv_cancel_left _ two_ne_zero]; exact Int.toNat_natCast (a ^ 2)
  have hdiv4 : ∀ a : ℕ, ((2 * (2 * ((a : ℤ) ^ 2))) / 2).toNat = 2 * a ^ 2 := fun a ↦ by
    rw [Int.mul_ediv_cancel_left _ two_ne_zero]; exact_mod_cast Int.toNat_natCast (2 * a ^ 2)
  rcases odd_prime_mod_six hp hp5 with h6 | h6
  · simp only [h6, ↓reduceIte] at hs6
    rw [hs6, show 3 * (p : ℤ) ^ 2 + (p : ℤ) * p = 2 * (2 * (p : ℤ) ^ 2) by ring,
      show 3 * (p : ℤ) ^ 2 - (p : ℤ) * p = 2 * (p : ℤ) ^ 2 by ring, hdiv4, hdiv2,
      ramanujanF_comm, ramanujanF_neg_X_pow_eq_expand hp2_ne, mul_assoc]
  · have hs6' : 6 * signedDivSixPM p + 1 = -(p : ℤ) := by
      simp only [h6, show (5 : ℕ) ≠ 1 by decide, ↓reduceIte] at hs6; exact hs6
    rw [hs6', show 3 * (p : ℤ) ^ 2 + -(p : ℤ) * p = 2 * (p : ℤ) ^ 2 by ring,
      show 3 * (p : ℤ) ^ 2 - -(p : ℤ) * p = 2 * (2 * (p : ℤ) ^ 2) by ring, hdiv2, hdiv4,
      ramanujanF_neg_X_pow_eq_expand hp2_ne, mul_assoc]

end CuiGuPentagonal

/-! ### Cui–Gu $p$-Dissection of $\psi(q)$ (Eq. (2.23)) -/

section CuiGuPsi

/-- Non-coincidence lemma in Eq. (2.23): for an odd prime `p` and `0 ≤ m ≤ (p - 3) / 2`,
`(m^2 + m) / 2 ≢ (p^2 - 1) / 8 [ZMOD p]`. -/
theorem tri_residue_ne {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {m : ℕ} (hm : m ≤ (p - 3) / 2) :
    ¬ ((m * (m + 1) / 2 : ℤ) ≡ (((p ^ 2 - 1) / 8 : ℕ) : ℤ) [ZMOD p]) := by
  intro hcong
  have hp_odd : Odd p := prime_odd_of_three_le hp hp3
  have h8_eq := eight_sq_sub_one_int hp_odd
  have h2m : 2 * ((m : ℤ) * (m + 1) / 2) = (m : ℤ) * (m + 1) := by
    exact_mod_cast two_mul_tri_nat m
  rw [Int.modEq_iff_dvd] at hcong
  have hdvd : (p : ℤ) ∣ (2 * (m : ℤ) + 1) ^ 2 := by
    have hmul : (p : ℤ) ∣ 8 * (((p ^ 2 - 1) / 8 : ℕ) - (m : ℤ) * (m + 1) / 2) :=
      dvd_mul_of_dvd_right hcong 8
    have hdiff : 8 * ((((p ^ 2 - 1) / 8 : ℕ) : ℤ) - (m : ℤ) * (m + 1) / 2) =
        (p : ℤ) ^ 2 - (2 * (m : ℤ) + 1) ^ 2 := by linear_combination h8_eq - 4 * h2m
    rw [hdiff] at hmul; simpa using dvd_sub (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)) hmul
  have hm2 : (2 * (m : ℤ) + 1) ≤ (p : ℤ) - 2 := by
    rcases hp_odd with ⟨k, rfl⟩; push_cast at hm ⊢; omega
  rcases int_prime_dvd_of_dvd_pow hp hdvd with ⟨q, hq⟩
  have hq_pos : 1 ≤ q := by nlinarith
  nlinarith

private def oddPrimeTriEquiv (p : ℕ) (hp : Odd p) :
    ℕ ≃ (Fin ((p - 1) / 2) × ℤ) ⊕ ℕ where
  toFun n :=
    if h1 : n % p < (p - 1) / 2 then Sum.inl (⟨n % p, h1⟩, Int.ofNat (n / p))
    else if h2 : n % p = (p - 1) / 2 then Sum.inr (n / p)
    else Sum.inl (⟨p - 1 - n % p, by
      rcases hp with ⟨k, rfl⟩
      have := Nat.mod_lt n (by omega : 0 < 2 * k + 1); omega⟩, Int.negSucc (n / p))
  invFun
    | Sum.inl (m, Int.ofNat q) => p * q + m.1
    | Sum.inl (m, Int.negSucc q) => p * q + (p - 1 - m.1)
    | Sum.inr q => p * q + (p - 1) / 2
  left_inv n := by
    have hp0 : 0 < p := by rcases hp with ⟨k, rfl⟩; omega
    have hlt := Nat.mod_lt n hp0; dsimp only; split_ifs with h1 h2
    · exact Nat.div_add_mod n p
    · have hn := Nat.div_add_mod n p; rw [h2] at hn; exact hn
    · have hn := Nat.div_add_mod n p; dsimp only
      rw [show p - 1 - (p - 1 - n % p) = n % p by omega]; exact hn
  right_inv x := by
    have hp0 : 0 < p := by rcases hp with ⟨k, rfl⟩; omega
    rcases x with ⟨⟨m, hm⟩, j⟩ | q
    · have hmp : m < p := by omega
      cases j with
      | ofNat q =>
        dsimp only; simp [Nat.mod_eq_of_lt hmp, Nat.mul_add_div hp0, Nat.div_eq_of_lt hmp, hm]
      | negSucc q =>
        have hrm : p - 1 - m < p := by omega
        have hge1 : ¬ p - 1 - m < (p - 1) / 2 := by rcases hp with ⟨k, rfl⟩; omega
        have hge2 : ¬ p - 1 - m = (p - 1) / 2 := by rcases hp with ⟨k, rfl⟩; omega
        dsimp only; simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hrm, Nat.mul_add_div hp0,
          Nat.div_eq_of_lt hrm, add_zero, hge1, ↓reduceDIte, hge2, Sum.inl.injEq,
          Prod.mk.injEq, Fin.ext_iff]
        exact ⟨by omega, trivial⟩
    · have hhp : (p - 1) / 2 < p := by omega
      dsimp only; simp [Nat.mod_eq_of_lt hhp, Nat.mul_add_div hp0, Nat.div_eq_of_lt hhp]

private lemma jacobiTerm_X_pow_tri {R : Type*} [CommRing R] {p : ℕ} (hp : Odd p)
    {m : ℕ} (hm : m < (p - 1) / 2) (j : ℤ) :
    (X : R⟦X⟧) ^ (m * (m + 1) / 2) *
        jacobiTerm (X ^ ((p ^ 2 + (2 * m + 1) * p) / 2))
          (X ^ ((p ^ 2 - (2 * m + 1) * p) / 2)) j =
      (X : R⟦X⟧) ^ (let n := match j with
          | Int.ofNat q => p * q + m
          | Int.negSucc q => p * q + (p - 1 - m)
        n * (n + 1) / 2) := by
  have hp3 : 3 ≤ p := by rcases hp with ⟨k, rfl⟩; omega
  have hm2 : 2 * m + 1 < p := by rcases hp with ⟨k, rfl⟩; omega
  have hmp : (2 * m + 1) * p < p ^ 2 := by nlinarith
  set u := (p ^ 2 + (2 * m + 1) * p) / 2
  set v := (p ^ 2 - (2 * m + 1) * p) / 2
  have hu2 : 2 * u = p ^ 2 + (2 * m + 1) * p :=
    Nat.mul_div_cancel' (by rcases hp with ⟨k, rfl⟩; exact ⟨(2 * k + 1) * (k + m + 1), by ring⟩)
  have hv2 : 2 * v = p ^ 2 - (2 * m + 1) * p :=
    Nat.mul_div_cancel' (by
      rcases hp with ⟨k, rfl⟩; refine ⟨(2 * k + 1) * (k - m), ?_⟩
      zify [show m ≤ k by omega, hmp.le]; ring)
  have htm := two_mul_tri_nat m
  cases j with
  | ofNat q =>
    rw [Int.ofNat_eq_natCast, jacobiTerm_X_pow_pair_ofNat, ← pow_add]; congr 1
    rcases q with _ | q'
    · simp
    · have h1 := two_mul_tri_nat (q' + 1); have h2 := two_mul_tri_nat q'
      have h3 := two_mul_tri_nat (p * (q' + 1) + m)
      rw [Nat.add_sub_cancel, Nat.mul_comm (q' + 1) q']
      have hu1'' := congrArg (2 * u * ·) h1; have hv2'' := congrArg (2 * v * ·) h2
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      zify [hmp.le] at htm hu2 hv2 hu1'' hv2'' h3 ⊢
      linear_combination 2 * htm + hu1'' + hv2'' +
        ((q' : ℤ) + 1) * ((q' : ℤ) + 2) * hu2 + (q' : ℤ) * ((q' : ℤ) + 1) * hv2 - 2 * h3
  | negSucc q =>
    rw [jacobiTerm_X_pow_pair_negSucc, ← pow_add]; congr 1
    have h1 := two_mul_tri_nat q; have h2 := two_mul_tri_nat (q + 1)
    have h3 := two_mul_tri_nat (p * q + (p - 1 - m))
    have hle1 : 1 ≤ p := by omega
    have hle2 : m ≤ p - 1 := by omega
    have hu1'' := congrArg (2 * u * ·) h1; have hv2'' := congrArg (2 * v * ·) h2
    rw [show q + 2 = q + 1 + 1 from rfl]
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    zify [hmp.le, hle1, hle2] at htm hu2 hv2 hu1'' hv2'' h3 ⊢
    linear_combination 2 * htm + hu1'' + hv2'' +
      (q : ℤ) * ((q : ℤ) + 1) * hu2 + ((q : ℤ) + 1) * ((q : ℤ) + 2) * hv2 - 2 * h3

/-- **Cui–Gu $p$-dissection of $\psi(q)$ (Eq. (2.23))**: for any odd prime `p` and any
commutative ring `R`, `ramanujanPsi R` splits over `0 ≤ m ≤ (p - 3) / 2` plus
`q^{(p^2-1)/8} ψ(q^{p^2})`. -/
theorem ramanujanPsi_p_dissect {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (R : Type*) [CommRing R] :
    ramanujanPsi R =
      (∑ m ∈ Finset.Icc 0 ((p - 3) / 2),
        (X : R⟦X⟧) ^ (m * (m + 1) / 2) *
          ramanujanF (X ^ ((p ^ 2 + (2 * m + 1) * p) / 2))
            (X ^ ((p ^ 2 - (2 * m + 1) * p) / 2))) +
      (X : R⟦X⟧) ^ ((p ^ 2 - 1) / 8) *
        expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero) (ramanujanPsi R) := by
  let : UniformSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have : DiscreteUniformity R := ⟨rfl⟩
  have hp_odd : Odd p := prime_odd_of_three_le hp hp3
  have hIcc : Finset.Icc 0 ((p - 3) / 2) = Finset.range ((p - 1) / 2) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  rw [hIcc, PowerSeries.ramanujanPsi_eq_tsum]
  conv_lhs => rw [← (oddPrimeTriEquiv p hp_odd).symm.tsum_eq]
  have hsum_all : Summable fun n : ℕ ↦ (X : R⟦X⟧) ^ (n * (n + 1) / 2) :=
    (PowerSeries.hasSum_ramanujanPsi (R := R)).summable
  have hsum_equiv : Summable fun x : (Fin ((p - 1) / 2) × ℤ) ⊕ ℕ ↦
      (X : R⟦X⟧) ^ ((oddPrimeTriEquiv p hp_odd).symm x *
        ((oddPrimeTriEquiv p hp_odd).symm x + 1) / 2) :=
    (oddPrimeTriEquiv p hp_odd).symm.summable_iff.mpr hsum_all
  have hinl := hsum_equiv.comp_injective Sum.inl_injective
  have hinr := hsum_equiv.comp_injective Sum.inr_injective
  have hinl' : Summable fun a : Fin ((p - 1) / 2) × ℤ ↦
      (X : R⟦X⟧) ^ ((oddPrimeTriEquiv p hp_odd).symm (Sum.inl a) *
        ((oddPrimeTriEquiv p hp_odd).symm (Sum.inl a) + 1) / 2) := hinl
  rw [hinl.tsum_sum hinr,
    hinl'.tsum_prod' (fun b ↦ hinl'.comp_injective (Prod.mk_right_injective b)),
    tsum_fintype, Finset.sum_fin_eq_sum_range]
  congr 1
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm; simp only [hm, ↓reduceDIte]
    have hm2 : 2 * m + 1 < p := by rcases hp_odd with ⟨k, rfl⟩; omega
    have hu_pos : 0 < (p ^ 2 + (2 * m + 1) * p) / 2 := Nat.div_pos (by nlinarith) (by decide)
    have hv_pos : 0 < (p ^ 2 - (2 * m + 1) * p) / 2 :=
      Nat.div_pos (by have : (2 * m + 1) * p + 2 ≤ p ^ 2 := by nlinarith
                      omega) (by decide)
    have hsum_jt : Summable
        (jacobiTerm (X ^ ((p ^ 2 + (2 * m + 1) * p) / 2) : R⟦X⟧)
          (X ^ ((p ^ 2 - (2 * m + 1) * p) / 2))) :=
      PowerSeries.summable_jacobiTerm (by simp [hu_pos.ne']) (by simp [hv_pos.ne'])
    rw [ramanujanF_eq_tsum (by simp [hu_pos.ne']) (by simp [hv_pos.ne']), ← hsum_jt.tsum_mul_left]
    refine tsum_congr fun j ↦ ((jacobiTerm_X_pow_tri hp_odd hm j).trans ?_).symm
    cases j <;> rfl
  · have hexp_sum :=
      (PowerSeries.hasSum_expand hsum_all.hasSum (p ^ 2) (pow_ne_zero 2 hp.ne_zero)).summable
    rw [PowerSeries.expand_tsum hsum_all (p ^ 2) (pow_ne_zero 2 hp.ne_zero),
      ← hexp_sum.tsum_mul_left]
    refine tsum_congr fun q ↦ ?_
    rw [map_pow, PowerSeries.expand_X, ← pow_mul, ← pow_add]; congr 1
    have h8 := eight_sq_sub_one_int hp_odd
    have hq1 : (2 : ℤ) * ((q * (q + 1) / 2 : ℕ) : ℤ) = (q : ℤ) * (q + 1) := by
      exact_mod_cast two_mul_tri_nat q
    have hq2 : (2 : ℤ) * (((p * q + (p - 1) / 2) * (p * q + (p - 1) / 2 + 1) / 2 : ℕ) : ℤ) =
        ((p : ℤ) * q + (((p - 1) / 2 : ℕ) : ℤ)) *
          ((p : ℤ) * q + (((p - 1) / 2 : ℕ) : ℤ) + 1) := by
      exact_mod_cast two_mul_tri_nat (p * q + (p - 1) / 2)
    have hp2 : (2 : ℤ) * (((p - 1) / 2 : ℕ) : ℤ) + 1 = (p : ℤ) := by
      exact_mod_cast (by rcases hp_odd with ⟨k, rfl⟩; omega : 2 * ((p - 1) / 2) + 1 = p)
    have hlin :
        (8 : ℤ) * (((p * q + (p - 1) / 2) * (p * q + (p - 1) / 2 + 1) / 2 : ℕ) : ℤ) =
        8 * ((((p ^ 2 - 1) / 8 : ℕ) : ℤ) +
          (p : ℤ) ^ 2 * ((q * (q + 1) / 2 : ℕ) : ℤ)) := by
      linear_combination 4 * hq2 - 4 * (p : ℤ) ^ 2 * hq1 - h8 +
        (4 * (p : ℤ) * q + 2 * (((p - 1) / 2 : ℕ) : ℤ) + 1 + (p : ℤ)) * hp2
    exact_mod_cast Int.eq_of_mul_eq_mul_left (by decide : (8 : ℤ) ≠ 0) hlin

/-- Quotient form of Eq. (2.23) expressing `\psi(q^{p^2})` as
`f_{2p^2}^2 * Ring.inverse f_{p^2}`. -/
theorem ramanujanPsi_p_dissect_quot {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (R : Type*) [CommRing R] :
    ramanujanPsi R =
      (∑ m ∈ Finset.Icc 0 ((p - 3) / 2),
        (X : R⟦X⟧) ^ (m * (m + 1) / 2) *
          ramanujanF (X ^ ((p ^ 2 + (2 * m + 1) * p) / 2))
            (X ^ ((p ^ 2 - (2 * m + 1) * p) / 2))) +
      (X : R⟦X⟧) ^ ((p ^ 2 - 1) / 8) *
        (expand (2 * p ^ 2) (mul_ne_zero (NeZero.ne 2) (pow_ne_zero 2 hp.ne_zero))
            (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero) (pentagonalSeries R))) := by
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  have hpsi : expand (p ^ 2) hp2 (ramanujanPsi R) =
      expand (2 * p ^ 2) (mul_ne_zero (NeZero.ne 2) hp2) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand (p ^ 2) hp2 (pentagonalSeries R)) := by
    have h1 := congrArg (expand (p ^ 2) hp2)
      (PowerSeries.pentagonalSeries_mul_ramanujanPsi (R := R))
    rw [map_mul, map_pow, ← PowerSeries.expand_mul (p ^ 2) hp2 2 (NeZero.ne 2)] at h1
    have heq : expand (p ^ 2 * 2) (mul_ne_zero hp2 (NeZero.ne 2)) (pentagonalSeries R) =
        expand (2 * p ^ 2) (mul_ne_zero (NeZero.ne 2) hp2) (pentagonalSeries R) := by
      generalize mul_ne_zero hp2 (NeZero.ne 2) = ha
      generalize mul_ne_zero (NeZero.ne 2) hp2 = hb
      revert ha hb; rw [mul_comm (p ^ 2) 2]; intro ha hb; rfl
    rw [heq] at h1
    have hu := PowerSeries.isUnit_expand_pentagonalSeries R hp2
    calc expand (p ^ 2) hp2 (ramanujanPsi R)
        = Ring.inverse (expand (p ^ 2) hp2 (pentagonalSeries R)) *
            (expand (p ^ 2) hp2 (pentagonalSeries R) * expand (p ^ 2) hp2 (ramanujanPsi R)) := by
          rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
      _ = expand (2 * p ^ 2) (mul_ne_zero (NeZero.ne 2) hp2) (pentagonalSeries R) ^ 2 *
            Ring.inverse (expand (p ^ 2) hp2 (pentagonalSeries R)) := by rw [h1, mul_comm]
  rw [← hpsi]; exact ramanujanPsi_p_dissect hp hp3 R

end CuiGuPsi

/-! ### Liu–Wang $p$-Dissection of $f_1^3$ (Eq. (2.24)) -/

section LiuWangCube

/-- Doubled integer-ring form `2 * B_k(q)` of the Liu–Wang series (Eq. (2.24)), avoiding
division by `2` so it is well-defined over any commutative ring `R`. -/
noncomputable def liuWangBDoubled (p : ℕ) (k : ℤ) (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun d ↦
    ∑ n ∈ Finset.Icc (-(2 * (k.natAbs : ℤ) + 2 + 2 * d))
        (2 * (k.natAbs : ℤ) + 2 + 2 * d),
      if (p : ℤ) * n ^ 2 + (2 * k + 1) * n = 2 * (d : ℤ) then
        (n.negOnePow : R) * (2 * (p : R) * (n : R) + 2 * (k : R) + 1)
      else 0

theorem liuWangB_doubled_def (p : ℕ) (k : ℤ) (R : Type*) [CommRing R] :
    liuWangBDoubled p k R = PowerSeries.mk fun d ↦
      ∑ n ∈ Finset.Icc (-(2 * (k.natAbs : ℤ) + 2 + 2 * d))
          (2 * (k.natAbs : ℤ) + 2 + 2 * d),
        if (p : ℤ) * n ^ 2 + (2 * k + 1) * n = 2 * (d : ℤ) then
          (n.negOnePow : R) * (2 * (p : R) * (n : R) + 2 * (k : R) + 1)
        else 0 :=
  by rfl

@[simp, grind =] lemma coeff_liuWangB_doubled (p : ℕ) (k : ℤ) (R : Type*) [CommRing R] (d : ℕ) :
    PowerSeries.coeff d (liuWangBDoubled p k R) =
      ∑ n ∈ Finset.Icc (-(2 * (k.natAbs : ℤ) + 2 + 2 * d))
          (2 * (k.natAbs : ℤ) + 2 + 2 * d),
        if (p : ℤ) * n ^ 2 + (2 * k + 1) * n = 2 * (d : ℤ) then
          (n.negOnePow : R) * (2 * (p : R) * (n : R) + 2 * (k : R) + 1)
        else 0 :=
  by rw [liuWangB_doubled_def, PowerSeries.coeff_mk]

/-- The Liu–Wang series
`B_k(q) := (1 / 2) * ∑_{n ∈ ℤ} (-1)^n (2pn + 2k + 1) q^{(pn^2 + (2k+1)n)/2}` over a
field `K`. -/
noncomputable def liuWangB (p : ℕ) (k : ℤ) (K : Type*) [Field K] : K⟦X⟧ :=
  (2 : K)⁻¹ • liuWangBDoubled p k K

theorem liuWangB_def (p : ℕ) (k : ℤ) (K : Type*) [Field K] :
    liuWangB p k K = (2 : K)⁻¹ • liuWangBDoubled p k K :=
  by rfl

@[simp, grind =] lemma coeff_liuWangB (p : ℕ) (k : ℤ) (K : Type*) [Field K] (d : ℕ) :
    PowerSeries.coeff d (liuWangB p k K) =
      (2 : K)⁻¹ * PowerSeries.coeff d (liuWangBDoubled p k K) := by
  rw [liuWangB_def, map_smul, smul_eq_mul]

private lemma liuWang_abs_bound {p : ℕ} (k n : ℤ) (d : ℕ)
    (h : (p : ℤ) * n ^ 2 + (2 * k + 1) * n = 2 * (d : ℤ)) :
    |n| ≤ 2 * (k.natAbs : ℤ) + 2 + 2 * (d : ℤ) := by
  by_contra hnot
  have hge : 2 * (k.natAbs : ℤ) + 3 + 2 * (d : ℤ) ≤ |n| := by omega
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [Nat.cast_zero, zero_mul, zero_add] at h
    have habs : |2 * k + 1| * |n| = 2 * (d : ℤ) := by
      rw [← abs_mul, h, abs_of_nonneg (by omega)]
    have h1 : 1 ≤ |2 * k + 1| := by
      rcases le_or_gt 0 (2 * k + 1) with hk | hk <;>
        [rw [abs_of_nonneg hk]; rw [abs_of_neg hk]] <;> omega
    nlinarith [abs_nonneg n]
  · have ha : |(2 * k + 1) * n| ≤ (2 * (k.natAbs : ℤ) + 1) * |n| := by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg n)
      rcases Int.natAbs_eq k with hk' | hk'
      · rw [hk']; exact (abs_add_le _ _).trans (by simp)
      · rw [hk']; rcases le_or_gt 0 (2 * (-(k.natAbs : ℤ)) + 1) with h' | h' <;>
          [rw [abs_of_nonneg h']; rw [abs_of_neg h']] <;> omega
    have hkn : -(2 * (k.natAbs : ℤ) + 1) * |n| ≤ (2 * k + 1) * n := by
      linarith [neg_abs_le ((2 * k + 1) * n)]
    have hsq : |n| ^ 2 ≤ (p : ℤ) * n ^ 2 := by
      rw [sq_abs]; exact le_mul_of_one_le_left (sq_nonneg n) (by exact_mod_cast hp)
    have h1 : (|n| - (2 * (k.natAbs : ℤ) + 1)) * |n| ≤ 2 * (d : ℤ) := by nlinarith
    have h2 : (2 + 2 * (d : ℤ)) * |n| ≤ (|n| - (2 * (k.natAbs : ℤ) + 1)) * |n| :=
      mul_le_mul_of_nonneg_right (by omega) (abs_nonneg n)
    nlinarith

private lemma liuWang_quad_props {p : ℕ} (hp : Odd p) {k : ℤ}
    (hk1 : -(p : ℤ) < 2 * k + 1) (hk2 : 2 * k + 1 < (p : ℤ)) (n : ℤ) :
    0 ≤ (p : ℤ) * n ^ 2 + (2 * k + 1) * n ∧
      (2 : ℤ) ∣ (p : ℤ) * n ^ 2 + (2 * k + 1) * n := by
  refine ⟨?_, ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have h2 : -(p : ℤ) * |n| ≤ (2 * k + 1) * n := by
        rcases le_or_gt 0 n with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg h]] <;> nlinarith
      have h3 : (p : ℤ) * |n| ≤ (p : ℤ) * |n| ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [Int.one_le_abs hn0]) (Nat.cast_nonneg p)
      rw [sq_abs] at h3; linarith
  · rcases hp with ⟨m, rfl⟩
    obtain ⟨t, ht⟩ := Int.even_mul_succ_self n
    exact ⟨(m : ℤ) * n ^ 2 + k * n + t, by push_cast; linarith⟩

/-- Involution symmetry `liuWangBDoubled p (-1 - k) R = -liuWangBDoubled p k R`. -/
theorem liuWangB_doubled_neg_sub_one (p : ℕ) (k : ℤ) (R : Type*) [CommRing R] :
    liuWangBDoubled p (-1 - k) R = -liuWangBDoubled p k R := by
  ext d; rw [map_neg, coeff_liuWangB_doubled, coeff_liuWangB_doubled, ← Finset.sum_neg_distrib]
  set B1 := 2 * ((-1 - k).natAbs : ℤ) + 2 + 2 * d
  set B2 := 2 * (k.natAbs : ℤ) + 2 + 2 * d
  set M := max B1 B2
  have hsub : ∀ (B : ℤ) (hB : B ≤ M) (f : ℤ → R), (∀ n, f n ≠ 0 → |n| ≤ B) →
      (∑ n ∈ Finset.Icc (-B) B, f n) = ∑ n ∈ Finset.Icc (-M) M, f n := fun B hB f hf ↦ by
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun n _ hn ↦ ?_
    by_contra hne; exact hn (Finset.mem_Icc.mpr (abs_le.mp (hf n hne)))
  rw [hsub B1 (le_max_left _ _) _ (fun n hn ↦ by
      split_ifs at hn with heq
      · exact liuWang_abs_bound (-1 - k) n d heq
      · simp at hn),
    hsub B2 (le_max_right _ _) _ (fun n hn ↦ by
      split_ifs at hn with heq
      · exact liuWang_abs_bound k n d heq
      · simp at hn)]
  refine Finset.sum_nbij' (fun n : ℤ ↦ -n) (fun n : ℤ ↦ -n)
    (fun _ hn ↦ by rw [Finset.mem_Icc] at hn ⊢; omega)
    (fun _ hn ↦ by rw [Finset.mem_Icc] at hn ⊢; omega)
    (fun _ _ ↦ neg_neg _) (fun _ _ ↦ neg_neg _) fun n _ ↦ ?_
  rw [show (p : ℤ) * n ^ 2 + (2 * (-1 - k) + 1) * n =
    (p : ℤ) * (-n) ^ 2 + (2 * k + 1) * (-n) by ring]
  split_ifs
  · rw [Int.negOnePow_neg]; push_cast; ring
  · rw [neg_zero]

private lemma liuWangBDoubled_hasSum {p : ℕ} (hp : Odd p) {k : ℤ}
    (hk1 : -(p : ℤ) < 2 * k + 1) (hk2 : 2 * k + 1 < (p : ℤ))
    (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℤ ↦
        ((n.negOnePow : R) * (2 * (p : R) * (n : R) + 2 * (k : R) + 1)) •
          (X : R⟦X⟧) ^ (((p : ℤ) * n ^ 2 + (2 * k + 1) * n) / 2).toNat)
      (liuWangBDoubled p k R) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d
  set s := Finset.Icc (-(2 * (k.natAbs : ℤ) + 2 + 2 * d))
    (2 * (k.natAbs : ℤ) + 2 + 2 * d)
  have hiff : ∀ n : ℤ, d = (((p : ℤ) * n ^ 2 + (2 * k + 1) * n) / 2).toNat ↔
      (p : ℤ) * n ^ 2 + (2 * k + 1) * n = 2 * (d : ℤ) := fun n ↦ by
    obtain ⟨_, t, ht⟩ := liuWang_quad_props hp hk1 hk2 n
    rw [ht, Int.mul_ediv_cancel_left _ two_ne_zero]; omega
  have hsum_eq : ∑ n ∈ s,
      PowerSeries.coeff d (((n.negOnePow : R) * (2 * (p : R) * (n : R) + 2 * (k : R) + 1)) •
        (X : R⟦X⟧) ^ (((p : ℤ) * n ^ 2 + (2 * k + 1) * n) / 2).toNat) =
      PowerSeries.coeff d (liuWangBDoubled p k R) := by
    rw [coeff_liuWangB_doubled]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_X_pow]
    split_ifs with h1 h2 h2
    · exact mul_one _
    · exact absurd ((hiff n).mp h1) h2
    · exact absurd ((hiff n).mpr h2) h1
    · exact mul_zero _
  rw [← hsum_eq]; refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
  simp only [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_X_pow]
  split_ifs with h1
  · exact absurd (Finset.mem_Icc.mpr (abs_le.mp (liuWang_abs_bound k n d ((hiff n).mp h1)))) hn
  · simp

/-- `tsum` representation of `liuWangBDoubled` for odd `p` and `|2k + 1| < p`. -/
theorem liuWangB_doubled_eq_tsum {p : ℕ} (hp : Odd p) {k : ℤ}
    (hk1 : -(p : ℤ) < 2 * k + 1) (hk2 : 2 * k + 1 < (p : ℤ))
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    liuWangBDoubled p k R = ∑' n : ℤ,
      ((n.negOnePow : R) * (2 * (p : R) * (n : R) + 2 * (k : R) + 1)) •
        (X : R⟦X⟧) ^ (((p : ℤ) * n ^ 2 + (2 * k + 1) * n) / 2).toNat :=
  (liuWangBDoubled_hasSum hp hk1 hk2 R).tsum_eq.symm

/-- `tsum` representation of `liuWangB` (`B_k(q)`) over `[Field K] [CharZero K]`. -/
theorem liuWangB_eq_tsum {p : ℕ} (hp : Odd p) {k : ℤ}
    (hk1 : -(p : ℤ) < 2 * k + 1) (hk2 : 2 * k + 1 < (p : ℤ))
    (K : Type*) [Field K] [CharZero K] [TopologicalSpace K] [T2Space K] :
    liuWangB p k K = ∑' n : ℤ,
      ((2 : K)⁻¹ * ((n.negOnePow : K) * (2 * (p : K) * (n : K) + 2 * (k : K) + 1))) •
        (X : K⟦X⟧) ^ (((p : ℤ) * n ^ 2 + (2 * k + 1) * n) / 2).toNat := by
  suffices h : HasSum (fun n : ℤ ↦
      ((2 : K)⁻¹ * ((n.negOnePow : K) * (2 * (p : K) * (n : K) + 2 * (k : K) + 1))) •
        (X : K⟦X⟧) ^ (((p : ℤ) * n ^ 2 + (2 * k + 1) * n) / 2).toNat) (liuWangB p k K) from
    h.tsum_eq.symm
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d
  set s := Finset.Icc (-(2 * (k.natAbs : ℤ) + 2 + 2 * d))
    (2 * (k.natAbs : ℤ) + 2 + 2 * d)
  have hiff : ∀ n : ℤ, d = (((p : ℤ) * n ^ 2 + (2 * k + 1) * n) / 2).toNat ↔
      (p : ℤ) * n ^ 2 + (2 * k + 1) * n = 2 * (d : ℤ) := fun n ↦ by
    obtain ⟨_, t, ht⟩ := liuWang_quad_props hp hk1 hk2 n
    rw [ht, Int.mul_ediv_cancel_left _ two_ne_zero]; omega
  have hsum_eq : ∑ n ∈ s,
      PowerSeries.coeff d
        (((2 : K)⁻¹ * ((n.negOnePow : K) * (2 * (p : K) * (n : K) + 2 * (k : K) + 1))) •
          (X : K⟦X⟧) ^ (((p : ℤ) * n ^ 2 + (2 * k + 1) * n) / 2).toNat) =
      PowerSeries.coeff d (liuWangB p k K) := by
    rw [coeff_liuWangB, coeff_liuWangB_doubled, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_X_pow]
    split_ifs with h1 h2 h2
    · ring
    · exact absurd ((hiff n).mp h1) h2
    · exact absurd ((hiff n).mpr h2) h1
    · ring
  rw [← hsum_eq]; refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
  simp only [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_X_pow]
  split_ifs with h1
  · exact absurd (Finset.mem_Icc.mpr (abs_le.mp (liuWang_abs_bound k n d ((hiff n).mp h1)))) hn
  · simp

private lemma jacobiCube_branch_term {R : Type*} [CommRing R] {p : ℕ} (hp : Odd p) (hp0 : p ≠ 0)
    {m : ℕ} (hm : m < (p - 1) / 2) (j : ℤ) :
    ((m : ℤ).negOnePow : R⟦X⟧) * X ^ (m * (m + 1) / 2) *
      expand p hp0
        (((j.negOnePow : R) * (2 * (p : R) * (j : R) + 2 * (m : R) + 1)) •
          ((X : R⟦X⟧) ^ (((p : ℤ) * j ^ 2 + (2 * ((m : ℕ) : ℤ) + 1) * j) / 2).toNat)) =
    (let n : ℕ := match j with | Int.ofNat q => p * q + m | Int.negSucc q => p * q + (p - 1 - m)
     ((-1 : R) ^ n * (2 * (n : R) + 1)) • ((X : R⟦X⟧) ^ (n * (n + 1) / 2))) := by
  have hk1 : -(p : ℤ) < 2 * (m : ℤ) + 1 := by omega
  have hk2 : 2 * (m : ℤ) + 1 < (p : ℤ) := by rcases hp with ⟨k, rfl⟩; omega
  obtain ⟨_, u, hu⟩ := liuWang_quad_props hp hk1 hk2 j
  have h2j : (2 : ℤ) * (((((p : ℤ) * j ^ 2 + (2 * (m : ℤ) + 1) * j) / 2).toNat : ℕ) : ℤ) =
      (p : ℤ) * j ^ 2 + (2 * (m : ℤ) + 1) * j := by
    rw [hu, Int.mul_ediv_cancel_left _ two_ne_zero]; omega
  dsimp only
  rw [map_smul, map_pow, PowerSeries.expand_X, ← pow_mul, Algebra.smul_def, Algebra.smul_def,
    ← mul_assoc]
  have hpow_m : (((m : ℤ).negOnePow : R⟦X⟧)) = (-1 : R⟦X⟧) ^ m := by
    rw [negOnePow_eq_pow_natAbs, Int.natAbs_natCast]
  have h2 : (2 : ℤ) * ((m * (m + 1) / 2 : ℕ) : ℤ) = (m : ℤ) * (m + 1) := by
    exact_mod_cast two_mul_tri_nat m
  cases j with
  | ofNat q =>
    dsimp only
    have h1 : (2 : ℤ) * (((p * q + m) * (p * q + m + 1) / 2 : ℕ) : ℤ) =
        ((p : ℤ) * q + m) * ((p : ℤ) * q + m + 1) := by
      exact_mod_cast two_mul_tri_nat (p * q + m)
    have hexp_eq : (p * q + m) * (p * q + m + 1) / 2 =
        m * (m + 1) / 2 + p * (((p : ℤ) * (q : ℤ) ^ 2 + (2 * m + 1) * q) / 2).toNat := by
      rw [Int.ofNat_eq_natCast] at h2j
      have hlin : (2 : ℤ) * (((p * q + m) * (p * q + m + 1) / 2 : ℕ) : ℤ) =
          2 * (((m * (m + 1) / 2 : ℕ) : ℤ) +
            (p : ℤ) * ((((p : ℤ) * (q : ℤ) ^ 2 + (2 * m + 1) * q) / 2).toNat : ℤ)) := by
        linear_combination h1 - h2 - (p : ℤ) * h2j
      exact_mod_cast Int.eq_of_mul_eq_mul_left two_ne_zero hlin
    have hpar : (-1 : R) ^ (p * q + m) = (-1 : R) ^ m * (((q : ℤ).negOnePow : R)) := by
      rw [negOnePow_eq_pow_natAbs, Int.natAbs_natCast, pow_add, mul_comm ((-1 : R) ^ m),
        pow_mul, hp.neg_one_pow]
    rw [hpar, hexp_eq, pow_add, hpow_m, Int.ofNat_eq_natCast]
    simp only [map_mul, map_pow, map_neg, map_one, map_add, map_natCast,
      Nat.cast_add, Nat.cast_mul, Int.cast_natCast]
    ring
  | negSucc q =>
    dsimp only
    have hle1 : 1 ≤ p := by omega
    have hle2 : m ≤ p - 1 := by omega
    have h1 : (2 : ℤ) * (((p * q + (p - 1 - m)) * (p * q + (p - 1 - m) + 1) / 2 : ℕ) : ℤ) =
        ((p : ℤ) * q + ((p : ℤ) - 1 - m)) * ((p : ℤ) * q + ((p : ℤ) - 1 - m) + 1) := by
      have h' := two_mul_tri_nat (p * q + (p - 1 - m))
      zify [hle1, hle2] at h' ⊢; exact h'
    have hexp_eq : (p * q + (p - 1 - m)) * (p * q + (p - 1 - m) + 1) / 2 =
        m * (m + 1) / 2 +
          p * (((p : ℤ) * (Int.negSucc q) ^ 2 + (2 * m + 1) * Int.negSucc q) / 2).toNat := by
      rw [Int.negSucc_eq] at h2j ⊢
      have hlin :
          (2 : ℤ) * (((p * q + (p - 1 - m)) * (p * q + (p - 1 - m) + 1) / 2 : ℕ) : ℤ) =
          2 * (((m * (m + 1) / 2 : ℕ) : ℤ) +
            (p : ℤ) * ((((p : ℤ) * (-((q : ℤ) + 1)) ^ 2 +
              (2 * (m : ℤ) + 1) * -((q : ℤ) + 1)) / 2).toNat : ℤ)) := by
        linear_combination h1 - h2 - (p : ℤ) * h2j
      exact_mod_cast Int.eq_of_mul_eq_mul_left two_ne_zero hlin
    have hpar : (-1 : R) ^ (p * q + (p - 1 - m)) =
        -((-1 : R) ^ m * (((Int.negSucc q).negOnePow : R))) := by
      rw [negOnePow_eq_pow_natAbs, Int.natAbs_negSucc]
      set A := p * q + (p - 1 - m); set B := m + (q + 1)
      have hodd : Odd (A + B) := by
        rcases hp with ⟨t, rfl⟩
        exact ⟨t * q + t + q, by
          dsimp [A, B]; rw [show (2 * t + 1) * q = 2 * (t * q) + q by ring]; omega⟩
      calc (-1 : R) ^ A = (-1 : R) ^ A * ((-1 : R) ^ B * (-1 : R) ^ B) := by
              rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨B, two_mul B⟩, mul_one]
        _ = (-1 : R) ^ (A + B) * (-1 : R) ^ B := by rw [← mul_assoc, ← pow_add]
        _ = -((-1 : R) ^ m * (-1 : R) ^ (q + 1)) := by
              rw [hodd.neg_one_pow]; dsimp [B]; rw [pow_add]; ring
    have hc : ((p - 1 - m : ℕ) : R⟦X⟧) = (p : R⟦X⟧) - 1 - (m : R⟦X⟧) := by
      have hnat : p = (p - 1 - m) + m + 1 := by omega
      have hcast : (p : R⟦X⟧) = ((p - 1 - m : ℕ) : R⟦X⟧) + (m : R⟦X⟧) + 1 := by
        simpa only [Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast (R := R⟦X⟧)) hnat
      linear_combination -hcast
    rw [hpar, hexp_eq, pow_add, hpow_m]
    simp only [map_mul, map_pow, map_neg, map_one, map_add, map_ofNat, map_natCast, map_intCast,
      Int.cast_negSucc, Nat.cast_add, Nat.cast_mul]
    rw [hc]; ring

/-- Denominator-free integer-ring form of Liu–Wang's $p$-dissection (Eq. (2.24)) over any
commutative ring `R` and any odd prime `p`. -/
theorem two_mul_pentagonalSeries_cube_p_dissect {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (R : Type*) [CommRing R] :
    (2 : R) • (pentagonalSeries R ^ 3) =
      (∑ k ∈ Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 3) / 2),
        (k.negOnePow : R⟦X⟧) * X ^ ((k ^ 2 + k) / 2).toNat *
          expand p hp.ne_zero (liuWangBDoubled p k R)) +
      (2 : R) • ((((((p - 1) / 2 : ℕ) : ℤ).negOnePow : R⟦X⟧) * (p : R⟦X⟧) *
        X ^ ((p ^ 2 - 1) / 8) *
        expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero) (pentagonalSeries R ^ 3))) := by
  let : UniformSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have : DiscreteUniformity R := ⟨rfl⟩
  have hp_odd : Odd p := prime_odd_of_three_le hp hp3
  have hsum_all : Summable fun n : ℕ ↦
      (((-1 : R) ^ n * (2 * (n : R) + 1)) • (X : R⟦X⟧) ^ (n * (n + 1) / 2)) :=
    (PowerSeries.hasSum_jacobiCubeSeries (R := R)).summable
  have hsum_equiv : Summable fun x : (Fin ((p - 1) / 2) × ℤ) ⊕ ℕ ↦
      (((-1 : R) ^ ((oddPrimeTriEquiv p hp_odd).symm x) *
        (2 * (((oddPrimeTriEquiv p hp_odd).symm x : ℕ) : R) + 1)) •
        (X : R⟦X⟧) ^ ((oddPrimeTriEquiv p hp_odd).symm x *
          ((oddPrimeTriEquiv p hp_odd).symm x + 1) / 2)) :=
    (oddPrimeTriEquiv p hp_odd).symm.summable_iff.mpr hsum_all
  have hjc_split : jacobiCubeSeries R =
      (∑ m ∈ Finset.range ((p - 1) / 2),
        (((m : ℤ).negOnePow : R⟦X⟧) * X ^ (m * (m + 1) / 2) *
          expand p hp.ne_zero (liuWangBDoubled p m R))) +
      (((((p - 1) / 2 : ℕ) : ℤ).negOnePow : R⟦X⟧) * (p : R⟦X⟧) *
        X ^ ((p ^ 2 - 1) / 8) *
        expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero) (jacobiCubeSeries R)) := by
    rw [PowerSeries.jacobiCubeSeries_eq_tsum]
    conv_lhs => rw [← (oddPrimeTriEquiv p hp_odd).symm.tsum_eq]
    have hinl := hsum_equiv.comp_injective Sum.inl_injective
    have hinr := hsum_equiv.comp_injective Sum.inr_injective
    have hinl' : Summable fun a : Fin ((p - 1) / 2) × ℤ ↦
        (((-1 : R) ^ ((oddPrimeTriEquiv p hp_odd).symm (Sum.inl a)) *
          (2 * (((oddPrimeTriEquiv p hp_odd).symm (Sum.inl a) : ℕ) : R) + 1)) •
          (X : R⟦X⟧) ^ ((oddPrimeTriEquiv p hp_odd).symm (Sum.inl a) *
            ((oddPrimeTriEquiv p hp_odd).symm (Sum.inl a) + 1) / 2)) := hinl
    rw [hinl.tsum_sum hinr,
      hinl'.tsum_prod' (fun b ↦ hinl'.comp_injective (Prod.mk_right_injective b)),
      tsum_fintype, Finset.sum_fin_eq_sum_range]
    congr 1
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm; simp only [hm, ↓reduceDIte]
      have hk1 : -(p : ℤ) < 2 * (m : ℤ) + 1 := by omega
      have hk2 : 2 * (m : ℤ) + 1 < (p : ℤ) := by rcases hp_odd with ⟨k, rfl⟩; omega
      have hB := liuWangBDoubled_hasSum hp_odd hk1 hk2 R
      have hBexp := (PowerSeries.hasSum_expand hB p hp.ne_zero).summable
      rw [liuWangB_doubled_eq_tsum hp_odd hk1 hk2 R,
        PowerSeries.expand_tsum hB.summable p hp.ne_zero, ← hBexp.tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      simpa only [Int.cast_natCast] using
        ((jacobiCube_branch_term (R := R) hp_odd hp.ne_zero hm j).trans
          (by cases j <;> rfl)).symm
    · have hexp_sum :=
        (PowerSeries.hasSum_expand hsum_all.hasSum (p ^ 2) (pow_ne_zero 2 hp.ne_zero)).summable
      rw [PowerSeries.expand_tsum hsum_all (p ^ 2) (pow_ne_zero 2 hp.ne_zero),
        ← hexp_sum.tsum_mul_left]
      refine tsum_congr fun q ↦ ?_
      change (((-1 : R) ^ (p * q + (p - 1) / 2) * (2 * ((p * q + (p - 1) / 2 : ℕ) : R) + 1)) •
          (X : R⟦X⟧) ^ ((p * q + (p - 1) / 2) * (p * q + (p - 1) / 2 + 1) / 2)) =
        ((((p - 1) / 2 : ℕ) : ℤ).negOnePow : R⟦X⟧) * (p : R⟦X⟧) * X ^ ((p ^ 2 - 1) / 8) *
          expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero)
            (((-1 : R) ^ q * (2 * (q : R) + 1)) • (X : R⟦X⟧) ^ (q * (q + 1) / 2))
      rw [map_smul, map_pow, PowerSeries.expand_X, ← pow_mul, Algebra.smul_def, Algebra.smul_def,
        ← mul_assoc]
      have h8 := eight_sq_sub_one_int hp_odd
      have hq1 : (2 : ℤ) * ((q * (q + 1) / 2 : ℕ) : ℤ) = (q : ℤ) * (q + 1) := by
        exact_mod_cast two_mul_tri_nat q
      have hq2 : (2 : ℤ) * (((p * q + (p - 1) / 2) * (p * q + (p - 1) / 2 + 1) / 2 : ℕ) : ℤ) =
          ((p : ℤ) * q + (((p - 1) / 2 : ℕ) : ℤ)) *
            ((p : ℤ) * q + (((p - 1) / 2 : ℕ) : ℤ) + 1) := by
        exact_mod_cast two_mul_tri_nat (p * q + (p - 1) / 2)
      have hp2 : (2 : ℤ) * (((p - 1) / 2 : ℕ) : ℤ) + 1 = (p : ℤ) := by
        exact_mod_cast (by rcases hp_odd with ⟨k, rfl⟩; omega : 2 * ((p - 1) / 2) + 1 = p)
      have hexp : (p * q + (p - 1) / 2) * (p * q + (p - 1) / 2 + 1) / 2 =
          (p ^ 2 - 1) / 8 + p ^ 2 * (q * (q + 1) / 2) := by
        have hlin :
            (8 : ℤ) * (((p * q + (p - 1) / 2) * (p * q + (p - 1) / 2 + 1) / 2 : ℕ) : ℤ) =
            8 * ((((p ^ 2 - 1) / 8 : ℕ) : ℤ) +
              (p : ℤ) ^ 2 * ((q * (q + 1) / 2 : ℕ) : ℤ)) := by
          linear_combination 4 * hq2 - 4 * (p : ℤ) ^ 2 * hq1 - h8 +
            (4 * (p : ℤ) * q + 2 * (((p - 1) / 2 : ℕ) : ℤ) + 1 + (p : ℤ)) * hp2
        exact_mod_cast Int.eq_of_mul_eq_mul_left (by decide : (8 : ℤ) ≠ 0) hlin
      have hpar : (-1 : R) ^ (p * q + (p - 1) / 2) =
          (-1 : R) ^ ((p - 1) / 2) * (-1 : R) ^ q := by
        rw [pow_add, mul_comm ((-1 : R) ^ _), pow_mul, hp_odd.neg_one_pow]
      have hcoeff : 2 * (((p * q + (p - 1) / 2 : ℕ) : R)) + 1 =
          (p : R) * (2 * (q : R) + 1) := by
        have hnat : 2 * (p * q + (p - 1) / 2) + 1 = p * (2 * q + 1) := by
          rcases hp_odd with ⟨k, rfl⟩
          rw [show (2 * k + 1 - 1) / 2 = k by omega]; ring
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
          congrArg (Nat.cast (R := R)) hnat
      rw [hpar, hexp, pow_add, hcoeff, negOnePow_eq_pow_natAbs, Int.natAbs_natCast]
      simp only [map_mul, map_pow, map_neg, map_one, map_add, map_ofNat, map_natCast]
      ring
  conv_lhs => rw [PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries R, hjc_split, smul_add]
  conv_rhs => rw [PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries R]
  congr 1
  set h : ℤ := ((p : ℤ) - 1) / 2
  have hIcc_split : Finset.Icc (-h) (((p : ℤ) - 3) / 2) =
      Finset.Icc (-h) (-1) ∪ Finset.Icc 0 (((p : ℤ) - 3) / 2) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (-h) (-1)) (Finset.Icc 0 (((p : ℤ) - 3) / 2)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; rw [Finset.mem_Icc] at hk1 hk2; omega
  have hhalf1 : (∑ k ∈ Finset.Icc 0 (((p : ℤ) - 3) / 2),
      (k.negOnePow : R⟦X⟧) * X ^ ((k ^ 2 + k) / 2).toNat *
        expand p hp.ne_zero (liuWangBDoubled p k R)) =
      ∑ m ∈ Finset.range ((p - 1) / 2),
        (((m : ℤ).negOnePow : R⟦X⟧) * X ^ (m * (m + 1) / 2) *
          expand p hp.ne_zero (liuWangBDoubled p m R)) := by
    refine Finset.sum_nbij' Int.toNat (fun m : ℕ ↦ (m : ℤ))
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
      (fun m hm ↦ by rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega) (fun m _ ↦ Int.toNat_natCast m)
      fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk_eq : k = (k.toNat : ℤ) := by omega
    have hexp : ((k ^ 2 + k) / 2).toNat = k.toNat * (k.toNat + 1) / 2 := by
      have h2 : (k ^ 2 + k) / 2 = ((k.toNat * (k.toNat + 1) / 2 : ℕ) : ℤ) := by
        rw [hk_eq, sq, ← mul_add_one]; norm_cast
      rw [h2, Int.toNat_natCast]
    rw [hexp]; conv_lhs => rw [hk_eq]
    simp only [Int.toNat_natCast]
  have hhalf2 : (∑ k ∈ Finset.Icc (-h) (-1),
      (k.negOnePow : R⟦X⟧) * X ^ ((k ^ 2 + k) / 2).toNat *
        expand p hp.ne_zero (liuWangBDoubled p k R)) =
      ∑ k ∈ Finset.Icc 0 (((p : ℤ) - 3) / 2),
        (k.negOnePow : R⟦X⟧) * X ^ ((k ^ 2 + k) / 2).toNat *
          expand p hp.ne_zero (liuWangBDoubled p k R) := by
    refine Finset.sum_nbij' (fun k ↦ -1 - k) (fun k ↦ -1 - k)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) fun k _ ↦ ?_
    have hk_pow : ((-1 - k).negOnePow : R⟦X⟧) = -(k.negOnePow : R⟦X⟧) := by
      have : (-1 - k).negOnePow = -k.negOnePow := by
        rw [show -1 - k = -(k + 1) by ring, Int.negOnePow_neg, Int.negOnePow_add,
          Int.negOnePow_one]; simp
      rw [this, Units.val_neg, Int.cast_neg]
    rw [hk_pow, show (-1 - k) ^ 2 + (-1 - k) = k ^ 2 + k by ring,
      liuWangB_doubled_neg_sub_one, map_neg]; ring
  rw [hIcc_split, Finset.sum_union hdisj, hhalf2, hhalf1, two_smul]

/-- Verbatim Liu–Wang $p$-dissection of $f_1^3$ (Eq. (2.24)) over a characteristic-zero
field `K`. -/
theorem pentagonalSeries_cube_p_dissect_field {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (K : Type*) [Field K] [CharZero K] :
    pentagonalSeries K ^ 3 =
      (∑ k ∈ Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 3) / 2),
        (k.negOnePow : K⟦X⟧) * X ^ ((k ^ 2 + k) / 2).toNat *
          expand p hp.ne_zero (liuWangB p k K)) +
      (((((p - 1) / 2 : ℕ) : ℤ).negOnePow : K⟦X⟧) * (p : K⟦X⟧) *
        X ^ ((p ^ 2 - 1) / 8) *
        expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero) (pentagonalSeries K ^ 3)) := by
  have h2 := congrArg ((2 : K)⁻¹ • ·) (two_mul_pentagonalSeries_cube_p_dissect hp hp3 K)
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  rw [smul_smul, inv_mul_cancel₀ h2ne, one_smul, smul_add, smul_smul, inv_mul_cancel₀ h2ne,
    one_smul, Finset.smul_sum] at h2
  conv_lhs => rw [h2]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [liuWangB_def, map_smul, mul_smul_comm]

private lemma tri_scale_lift {p : ℕ} (hp : Odd p) {k : ℕ}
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

private lemma tri_scale_eval {p : ℕ} (hp : Odd p) (k' : ℕ) :
    (p * k' + (p - 1) / 2) * (p * k' + (p - 1) / 2 + 1) / 2 =
      p ^ 2 * (k' * (k' + 1) / 2) + (p ^ 2 - 1) / 8 := by
  set s := (p - 1) / 2
  have h8 : 8 * ((p ^ 2 - 1) / 8) = p ^ 2 - 1 := Nat.mul_div_cancel' (eight_dvd_sq_sub_one hp)
  have hp2 : 2 * s + 1 = p := by rcases hp with ⟨m, rfl⟩; dsimp [s]; omega
  have h1 := two_mul_tri_nat (p * k' + s); have h2 := two_mul_tri_nat k'
  have hp1 : 1 ≤ p ^ 2 := by rcases hp with ⟨m, rfl⟩; nlinarith
  have hpol : 4 * ((p * k' + s) * (p * k' + s + 1)) + 1 =
      4 * p ^ 2 * (k' * (k' + 1)) + (2 * s + 1) ^ 2 := by rw [← hp2]; ring
  rw [hp2] at hpol
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8)
  zify [hp1] at h1 h2 h8 hpol ⊢; linear_combination 4 * h1 - 4 * (p : ℤ) ^ 2 * h2 - h8 + hpol

private lemma lift_tri_p_mul_add_eight {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (n k : ℕ)
    (hk : k * (k + 1) / 2 = p * n + (p ^ 2 - 1) / 8) :
    ∃ q : ℕ, n = p * (q * (q + 1) / 2) := by
  have hp_odd : Odd p := prime_odd_of_three_le hp hp3
  have h8 : 8 * ((p ^ 2 - 1) / 8) = p ^ 2 - 1 := Nat.mul_div_cancel' (eight_dvd_sq_sub_one hp_odd)
  have hk2 := two_mul_tri_nat k
  have hmul : (2 * (k : ℤ) + 1) ^ (2 : ℕ) = (p : ℤ) * (8 * (n : ℤ) + p) := by
    zify [show 1 ≤ p ^ 2 by nlinarith] at hk hk2 h8 ⊢; linarith
  obtain ⟨q, rfl⟩ := tri_scale_lift hp_odd (int_prime_dvd_of_dvd_pow hp ⟨8 * (n : ℤ) + p, hmul⟩)
  rw [tri_scale_eval hp_odd q] at hk
  exact ⟨q, Nat.mul_left_cancel hp.pos (by linarith)⟩

/-- Direct coefficient extraction for `jacobiCubeSeries R` at `p * n + (p^2 - 1) / 8` over any
commutative ring `R`. -/
theorem coeff_jacobiCubeSeries_extract_p_mul {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff (p * n + (p ^ 2 - 1) / 8) (jacobiCubeSeries R) =
      ((((p - 1) / 2 : ℕ) : ℤ).negOnePow : R) * (p : R) *
        PowerSeries.coeff n (expand p hp.ne_zero (jacobiCubeSeries R)) := by
  have hp_odd : Odd p := prime_odd_of_three_le hp hp3
  have hp2 : 2 * ((p - 1) / 2) + 1 = p := by rcases hp_odd with ⟨u, rfl⟩; omega
  by_cases hpn : p ∣ n
  · obtain ⟨m, rfl⟩ := hpn
    rw [PowerSeries.coeff_expand_mul]
    by_cases hm : ∃ q : ℕ, q * (q + 1) / 2 = m
    · obtain ⟨q, rfl⟩ := hm
      have hk_eq : p * (p * (q * (q + 1) / 2)) + (p ^ 2 - 1) / 8 =
          (p * q + (p - 1) / 2) * (p * q + (p - 1) / 2 + 1) / 2 := by
        rw [tri_scale_eval hp_odd q]; ring
      rw [hk_eq, PowerSeries.coeff_jacobiCubeSeries_tri, PowerSeries.coeff_jacobiCubeSeries_tri]
      have hpar : (-1 : R) ^ (p * q + (p - 1) / 2) =
          (-1 : R) ^ ((p - 1) / 2) * (-1 : R) ^ q := by
        rw [pow_add, mul_comm ((-1 : R) ^ _), pow_mul, hp_odd.neg_one_pow]
      have hnat : 2 * (p * q + (p - 1) / 2) + 1 = p * (2 * q + 1) := by linarith
      have hlin : (2 * ((p * q + (p - 1) / 2 : ℕ) : R) + 1) = (p : R) * (2 * (q : R) + 1) := by
        have hcast := congrArg (Nat.cast : ℕ → R) hnat
        push_cast at hcast ⊢; exact hcast
      rw [hpar, hlin, negOnePow_eq_pow_natAbs, Int.natAbs_natCast]; ring
    · push Not at hm
      rw [PowerSeries.coeff_jacobiCubeSeries_eq_zero R hm, mul_zero]
      refine PowerSeries.coeff_jacobiCubeSeries_eq_zero R fun k hk ↦ ?_
      obtain ⟨q, hq⟩ := lift_tri_p_mul_add_eight hp hp3 (p * m) k hk
      exact hm q (Nat.mul_left_cancel hp.pos hq).symm
  · rw [PowerSeries.coeff_expand_of_not_dvd p hp.ne_zero _ hpn, mul_zero]
    refine PowerSeries.coeff_jacobiCubeSeries_eq_zero R fun k hk ↦ ?_
    obtain ⟨q, hq⟩ := lift_tri_p_mul_add_eight hp hp3 n k hk
    exact hpn ⟨q * (q + 1) / 2, hq⟩

end LiuWangCube

end Papers.arxiv_2508_16346
