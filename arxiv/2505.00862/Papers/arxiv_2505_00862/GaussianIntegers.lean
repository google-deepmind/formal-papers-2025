/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-Gen Xia, Guangpu Guo, "Prime and
   Co-prime Integer Matrices", arXiv:2505.00862 (v4), https://arxiv.org/abs/2505.00862. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00862.Defs
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.LinearAlgebra.FreeModule.PID
import PaperLib.NumberTheory.GeometryOfNumbers.LLLReduction

/-!
# Gaussian Integers and Prime Integer Matrix Factorizations

This module formalizes Section 3 of Xiang-Gen Xia and Guangpu Guo, *Prime and Co-prime Integer
Matrices* (`arXiv:2505.00862v4`), connecting `2 × 2` integer matrices with Gaussian integers
`ℤ[i]`, together with existence of prime matrix factorizations, uniqueness of the multiset of
prime determinant absolute values, and a counterexample to factor-up-to-associates uniqueness in
dimension `D ≥ 2`.

## Main declarations

* `Papers.«arxiv-2505.00862».gaussianMatrix`: the ring embedding `ℤ[i] →+* Matrix (Fin 2) (Fin 2) ℤ`
  mapping `a + b i ↦ !![a, -b; b, a]` (equation `(3.1)`).
* `Papers.«arxiv-2505.00862».isPrimeMatrix_gaussianMatrix_iff`: exact characterization of when
  `gaussianMatrix z` is a prime integer matrix (`z.re ≠ 0 ∧ z.im ≠ 0 ∧ Prime z` for non-units).
* `Papers.«arxiv-2505.00862».proposition3_prime_gaussianMatrix_imp_prime` and
  `Papers.«arxiv-2505.00862».proposition3_converse_counterexample`: Proposition 6 (`\label{P3}`),
  showing matrix primality implies Gaussian primality while `3` is a Gaussian prime whose matrix
  representation `diag(3, 3)` is composite.
* `Papers.«arxiv-2505.00862».proposition4_gaussian_coprime_iff_matrix_coprime` and
  `Papers.«arxiv-2505.00862».example_four_plus_five_i_coprime`: Proposition 7 (`\label{P4}`) and
  the worked example `4 + 5i` and `4 - 5i`.
* `Papers.«arxiv-2505.00862».exists_prime_factorization`,
  `Papers.«arxiv-2505.00862».prime_factorization_det_multiset_unique`, and
  `Papers.«arxiv-2505.00862».proposition5_uniqueness_counterexample`: sharp positive forms of
  Proposition 8 (`\label{P5}`) and a concrete counterexample for `D = 2` on `diag(2, 2)`.

## Source correspondence

* Section 3 (`paper_2c.tex:554-688`): equation `(3.1)` (`\label{3.1}`), Proposition 6
  (`\label{P3}`), Proposition 7 (`\label{P4}`), example `4 + 5j` and `4 - 5j`, and Proposition 8
  (`\label{P5}`).
* Note on Proposition 8 (`\label{P5}`, `paper_2c.tex:670-688`): while existence of a prime
  factorization and uniqueness of the multiset of prime determinant absolute values hold, the
  factor matrices themselves are not unique up to right (or left) unimodular equivalence in
  dimension `D ≥ 2`, as shown by `proposition5_uniqueness_counterexample` on `diag(2, 2)`.
-/

public section

namespace Papers.arxiv_2505_00862

open scoped Matrix

section GaussianRepresentation

/-- Equation `(3.1)` (`\label{3.1}`, `paper_2c.tex:554-556`): the standard `2 × 2` integer matrix
representation `z = a + b i ↦ !![a, -b; b, a]` of a Gaussian integer as a ring homomorphism. -/
@[expose] def gaussianMatrix : GaussianInt →+* Matrix (Fin 2) (Fin 2) ℤ where
  toFun z := !![z.re, -z.im; z.im, z.re]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp; ring

theorem gaussianMatrix_def :
    gaussianMatrix = fun z : GaussianInt ↦ !![z.re, -z.im; z.im, z.re] := rfl

@[simp]
theorem gaussianMatrix_apply (z : GaussianInt) :
    gaussianMatrix z = !![z.re, -z.im; z.im, z.re] := rfl

/-- The matrix representation `gaussianMatrix` is injective. -/
theorem gaussianMatrix_injective : Function.Injective gaussianMatrix := by
  intro z w h
  have hre : z.re = w.re := by
    simpa using congrFun (congrFun h 0) 0
  have him : z.im = w.im := by
    simpa using congrFun (congrFun h 1) 0
  exact Zsqrtd.ext hre him

/-- The determinant of `gaussianMatrix z` equals the Gaussian norm `z.re ^ 2 + z.im ^ 2`. -/
theorem det_gaussianMatrix (z : GaussianInt) : (gaussianMatrix z).det = z.norm := by
  simp [gaussianMatrix_apply, Zsqrtd.norm]

/-- `gaussianMatrix z` is nonsingular if and only if `z ≠ 0`. -/
theorem isNonsingular_gaussianMatrix_iff {z : GaussianInt} :
    IsNonsingular (gaussianMatrix z) ↔ z ≠ 0 := by
  rw [isNonsingular_iff, det_gaussianMatrix, ne_eq, GaussianInt.norm_eq_zero]

/-- `gaussianMatrix z` is unimodular if and only if `z` is a unit in `ℤ[i]`
(`paper_2c.tex:559-562`). -/
theorem isUnimodular_gaussianMatrix_iff {z : GaussianInt} :
    IsUnimodular (gaussianMatrix z) ↔ IsUnit z := by
  rw [isUnimodular_iff, det_gaussianMatrix, ← Zsqrtd.isUnit_iff_norm_isUnit]

end GaussianRepresentation

section Proposition3

private lemma isPrimeMatrix_of_natPrime_det {D : ℕ} {A : Matrix (Fin D) (Fin D) ℤ}
    (hp : Nat.Prime A.det.natAbs) : IsPrimeMatrix A := by
  refine ⟨?_, fun B C hBC ↦ ?_⟩
  · rw [isNonsingular_iff]
    intro h0
    rw [h0, Int.natAbs_zero] at hp
    exact hp.ne_zero rfl
  · have hmul : A.det.natAbs = B.det.natAbs * C.det.natAbs := by
      rw [hBC, Matrix.det_mul, Int.natAbs_mul]
    rw [hmul, Nat.prime_mul_iff] at hp
    rcases hp with ⟨_, hC1⟩ | ⟨_, hB1⟩
    · right
      rw [isUnimodular_iff, Int.isUnit_iff_natAbs_eq]
      exact hC1
    · left
      rw [isUnimodular_iff, Int.isUnit_iff_natAbs_eq]
      exact hB1

private lemma prime_of_natPrime_norm {z : GaussianInt} (hp : Nat.Prime z.norm.natAbs) :
    Prime z := by
  refine irreducible_iff_prime.mp ⟨?_, fun u v huv ↦ ?_⟩
  · rw [← Zsqrtd.norm_eq_one_iff]
    exact hp.ne_one
  · have hmul : z.norm.natAbs = u.norm.natAbs * v.norm.natAbs := by
      rw [huv, Zsqrtd.norm_mul, Int.natAbs_mul]
    rw [hmul, Nat.prime_mul_iff] at hp
    rcases hp with ⟨_, hv1⟩ | ⟨_, hu1⟩
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp hv1)
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp hu1)

private lemma exists_natPrime_dvd_of_prime_dvd_natCast {z : GaussianInt} (hpz : Prime z) :
    ∀ k : ℕ, k ≠ 0 → z ∣ (k : GaussianInt) →
      ∃ p : ℕ, Nat.Prime p ∧ p ∣ k ∧ z ∣ (p : GaussianInt) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk0 hzk
    have hk1 : k ≠ 1 := by
      rintro rfl
      rw [Nat.cast_one] at hzk
      exact hpz.not_isUnit (isUnit_of_dvd_one hzk)
    by_cases hkp : Nat.Prime k
    · exact ⟨k, hkp, dvd_rfl, hzk⟩
    · have hge2 : 2 ≤ k := by omega
      obtain ⟨a, ha_dvd, ha1, hak⟩ := (Nat.not_prime_iff_exists_dvd_ne hge2).mp hkp
      obtain ⟨b, rfl⟩ := ha_dvd
      have ha0 : a ≠ 0 := by rintro rfl; simp at hk0
      have hb0 : b ≠ 0 := by rintro rfl; simp at hk0
      have hb1 : b ≠ 1 := by rintro rfl; simp at hak
      have ha2 : 2 ≤ a := by omega
      have hb2 : 2 ≤ b := by omega
      have ha_lt : a < a * b := by nlinarith
      have hb_lt : b < a * b := by nlinarith
      rw [Nat.cast_mul] at hzk
      rcases hpz.dvd_mul.mp hzk with hza | hzb
      · obtain ⟨p, hp, hpa, hzp⟩ := ih a ha_lt ha0 hza
        exact ⟨p, hp, dvd_mul_of_dvd_left hpa b, hzp⟩
      · obtain ⟨p, hp, hpb, hzp⟩ := ih b hb_lt hb0 hzb
        exact ⟨p, hp, dvd_mul_of_dvd_right hpb a, hzp⟩

private lemma natPrime_norm_of_re_ne_zero_of_im_ne_zero_of_prime {z : GaussianInt}
    (hre : z.re ≠ 0) (him : z.im ≠ 0) (hpz : Prime z) : Nat.Prime z.norm.natAbs := by
  have hz0 : z ≠ 0 := hpz.ne_zero
  have hzu : ¬ IsUnit z := hpz.not_isUnit
  have hnorm0 : z.norm.natAbs ≠ 0 := by
    intro h0
    apply hz0
    rw [← GaussianInt.norm_eq_zero]
    exact Int.natAbs_eq_zero.mp h0
  have hnorm1 : z.norm.natAbs ≠ 1 := by
    rwa [ne_eq, Zsqrtd.norm_eq_one_iff]
  have hzdvd_norm : z ∣ (z.norm.natAbs : GaussianInt) := by
    refine ⟨star z, ?_⟩
    rw [← Int.cast_natCast, GaussianInt.abs_natCast_norm, Zsqrtd.norm_eq_mul_conj]
  obtain ⟨p, hp, _, hzp⟩ :=
    exists_natPrime_dvd_of_prime_dvd_natCast hpz z.norm.natAbs hnorm0 hzdvd_norm
  obtain ⟨w, hw⟩ := hzp
  have hnorm_eq : p * p = z.norm.natAbs * w.norm.natAbs := by
    have h1 : ((p : GaussianInt).norm).natAbs = (z * w).norm.natAbs := by rw [hw]
    rwa [Zsqrtd.norm_natCast, Int.natAbs_mul, Int.natAbs_natCast,
      Zsqrtd.norm_mul, Int.natAbs_mul] at h1
  have hdvd_p2 : z.norm.natAbs ∣ p ^ 2 := ⟨w.norm.natAbs, by rw [sq, hnorm_eq]⟩
  obtain ⟨i, hi2, hi_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd_p2
  interval_cases i
  · simp only [pow_zero] at hi_eq
    exact absurd hi_eq hnorm1
  · simpa [hi_eq] using hp
  · have hw1 : w.norm.natAbs = 1 := by
      have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
      have hmul : p ^ 2 * 1 = p ^ 2 * w.norm.natAbs := by
        calc
          p ^ 2 * 1 = p * p := by ring
          _ = z.norm.natAbs * w.norm.natAbs := hnorm_eq
          _ = p ^ 2 * w.norm.natAbs := by rw [hi_eq]
      exact (Nat.mul_left_cancel hp2_pos hmul).symm
    obtain ⟨u, rfl⟩ := Zsqrtd.norm_eq_one_iff.mp hw1
    let v : GaussianInt := ((u⁻¹ : GaussianIntˣ) : GaussianInt)
    have hzv : z = (p : GaussianInt) * v := by
      calc
        z = z * ((u : GaussianInt) * v) := by
          have huv : ((u : GaussianInt) * v) = 1 := by
            dsimp [v]
            exact_mod_cast u.mul_inv
          rw [huv, mul_one]
        _ = (z * (u : GaussianInt)) * v := (mul_assoc z _ v).symm
        _ = (p : GaussianInt) * v := by rw [← hw]
    have hv_norm : v.re * v.re + v.im * v.im = 1 := by
      have hv_unit : IsUnit v := (u⁻¹).isUnit
      have h1 : v.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by decide) v).mpr hv_unit
      simpa [Zsqrtd.norm] using h1
    have hv0 : v.re = 0 ∨ v.im = 0 := by
      by_contra h
      push Not at h
      nlinarith [mul_self_pos.mpr h.1, mul_self_pos.mpr h.2]
    have hzre : z.re = (p : ℤ) * v.re := by simp [hzv]
    have hzim : z.im = (p : ℤ) * v.im := by simp [hzv]
    rcases hv0 with hvr | hvi
    · exact absurd (by simp [hzre, hvr]) hre
    · exact absurd (by simp [hzim, hvi]) him

/-- Classification of when the matrix representation of a non-unit Gaussian integer `z` is a
prime integer matrix (`paper_2c.tex:570-588`): `gaussianMatrix z` is prime if and only if
`z.re ≠ 0`, `z.im ≠ 0`, and `z` is a Gaussian prime. -/
theorem isPrimeMatrix_gaussianMatrix_iff {z : GaussianInt} (hz : ¬ IsUnit z) :
    IsPrimeMatrix (gaussianMatrix z) ↔ z.re ≠ 0 ∧ z.im ≠ 0 ∧ Prime z := by
  refine ⟨fun hpm ↦ ?_, fun ⟨hre, him, hpz⟩ ↦ ?_⟩
  · have hre : z.re ≠ 0 := by
      intro hre0
      have hfac : gaussianMatrix z = !![0, -z.im; 1, 0] * !![z.im, 0; 0, 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [gaussianMatrix_apply, hre0, Matrix.mul_apply]
      have hnot_u : ¬ IsUnit z.im := by
        intro hu
        apply hz
        rw [Zsqrtd.isUnit_iff_norm_isUnit z, Zsqrtd.norm, hre0]
        simpa using hu.mul hu
      have hdet1 : (!![(0 : ℤ), -z.im; 1, 0]).det = z.im := by simp [Matrix.det_fin_two]
      have hdet2 : (!![z.im, (0 : ℤ); 0, 1]).det = z.im := by simp [Matrix.det_fin_two]
      rcases hpm.2 _ _ hfac with h1 | h2
      · rw [isUnimodular_iff, hdet1] at h1
        exact hnot_u h1
      · rw [isUnimodular_iff, hdet2] at h2
        exact hnot_u h2
    have him : z.im ≠ 0 := by
      intro him0
      have hfac : gaussianMatrix z = !![z.re, 0; 0, 1] * !![1, 0; 0, z.re] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [gaussianMatrix_apply, him0, Matrix.mul_apply]
      have hnot_u : ¬ IsUnit z.re := by
        intro hu
        apply hz
        rw [Zsqrtd.isUnit_iff_norm_isUnit z, Zsqrtd.norm, him0]
        simpa using hu.mul hu
      have hdet1 : (!![z.re, (0 : ℤ); 0, 1]).det = z.re := by simp [Matrix.det_fin_two]
      have hdet2 : (!![(1 : ℤ), 0; 0, z.re]).det = z.re := by simp [Matrix.det_fin_two]
      rcases hpm.2 _ _ hfac with h1 | h2
      · rw [isUnimodular_iff, hdet1] at h1
        exact hnot_u h1
      · rw [isUnimodular_iff, hdet2] at h2
        exact hnot_u h2
    refine ⟨hre, him, irreducible_iff_prime.mp ⟨hz, fun u v huv ↦ ?_⟩⟩
    have hfac : gaussianMatrix z = gaussianMatrix u * gaussianMatrix v := by
      rw [huv, map_mul]
    rcases hpm.2 _ _ hfac with hu | hv
    · exact Or.inl (isUnimodular_gaussianMatrix_iff.mp hu)
    · exact Or.inr (isUnimodular_gaussianMatrix_iff.mp hv)
  · have hnat : Nat.Prime (gaussianMatrix z).det.natAbs := by
      rw [det_gaussianMatrix]
      exact natPrime_norm_of_re_ne_zero_of_im_ne_zero_of_prime hre him hpz
    exact isPrimeMatrix_of_natPrime_det hnat

/-- Proposition 6 (`\label{P3}`, `paper_2c.tex:590-593`): if the matrix representation of a
non-unit Gaussian integer is a prime integer matrix, then `z` is a Gaussian prime. -/
theorem proposition3_prime_gaussianMatrix_imp_prime {z : GaussianInt} (hz : ¬ IsUnit z)
    (h : IsPrimeMatrix (gaussianMatrix z)) : Prime z :=
  ((isPrimeMatrix_gaussianMatrix_iff hz).mp h).2.2

/-- Unit-inclusive form of Proposition 6: if `gaussianMatrix z` is a prime integer matrix, then
`z ≠ 0` and `z` cannot be factored into two non-unit Gaussian integers. -/
theorem proposition3_prime_gaussianMatrix_imp_no_nonunit_factor {z : GaussianInt}
    (h : IsPrimeMatrix (gaussianMatrix z)) :
    z ≠ 0 ∧ ∀ u v : GaussianInt, z = u * v → IsUnit u ∨ IsUnit v := by
  refine ⟨isNonsingular_gaussianMatrix_iff.mp h.1, fun u v huv ↦ ?_⟩
  rcases h.2 (gaussianMatrix u) (gaussianMatrix v) (by rw [huv, map_mul]) with hu | hv
  · exact Or.inl (isUnimodular_gaussianMatrix_iff.mp hu)
  · exact Or.inr (isUnimodular_gaussianMatrix_iff.mp hv)

/-- Converse counterexample for Proposition 6 (`paper_2c.tex:585-587`): `3` is a Gaussian prime,
whereas its matrix representation `diag(3, 3)` is not a prime integer matrix. -/
theorem proposition3_converse_counterexample :
    Prime (3 : GaussianInt) ∧ ¬ IsPrimeMatrix (gaussianMatrix 3) := by
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hprime3 : Prime (3 : GaussianInt) := by
    have h3 : ((3 : ℕ) : GaussianInt) = (3 : GaussianInt) := by norm_num
    rw [← h3, GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 3]
  refine ⟨hprime3, fun hpm ↦ ?_⟩
  have him : ((3 : GaussianInt).im) ≠ 0 :=
    ((isPrimeMatrix_gaussianMatrix_iff hprime3.not_isUnit).mp hpm).2.1
  exact him rfl

end Proposition3

section Proposition4

/-- Proposition 7 (`\label{P4}`, `paper_2c.tex:619-623`): two Gaussian integers are coprime if
and only if their matrix representations are left co-prime integer matrices. -/
theorem proposition4_gaussian_coprime_iff_matrix_coprime (z w : GaussianInt) :
    IsCoprime z w ↔ IsLeftCoprime (gaussianMatrix z) (gaussianMatrix w) := by
  rw [isLeftCoprime_iff_exists_bezout]
  refine ⟨fun ⟨u, v, huv⟩ ↦ ?_, fun hbez ↦ ?_⟩
  · refine ⟨gaussianMatrix u, gaussianMatrix v, ?_⟩
    have h1 : gaussianMatrix (z * u + w * v) = gaussianMatrix 1 := by
      rw [mul_comm z u, mul_comm w v, huv]
    simpa only [map_add, map_mul, map_one] using h1
  · have hcop : IsLeftCoprime (gaussianMatrix z) (gaussianMatrix w) :=
      isLeftCoprime_iff_exists_bezout.mpr hbez
    let g := EuclideanDomain.gcd z w
    by_cases hg0 : g = 0
    · rw [EuclideanDomain.gcd_eq_zero_iff] at hg0
      rcases hg0 with ⟨rfl, rfl⟩
      exfalso
      obtain ⟨X, Y, hXY⟩ := hbez
      rw [map_zero, Matrix.zero_mul, zero_add, Matrix.zero_mul] at hXY
      have h00 := congrFun (congrFun hXY 0) 0
      simp at h00
    · obtain ⟨a, ha⟩ := EuclideanDomain.gcd_dvd_left z w
      obtain ⟨b, hb⟩ := EuclideanDomain.gcd_dvd_right z w
      have hG : IsNonsingular (gaussianMatrix g) := isNonsingular_gaussianMatrix_iff.mpr hg0
      have hcld : IsCommonLeftDivisor (gaussianMatrix g) (gaussianMatrix z) (gaussianMatrix w) :=
        ⟨⟨hG, gaussianMatrix a, by rw [← map_mul, ← ha]⟩,
         ⟨hG, gaussianMatrix b, by rw [← map_mul, ← hb]⟩⟩
      have hgu : IsUnit g := isUnimodular_gaussianMatrix_iff.mp (hcop _ hcld)
      obtain ⟨u, hu⟩ := hgu
      let inv_g : GaussianInt := ((u⁻¹ : GaussianIntˣ) : GaussianInt)
      refine ⟨EuclideanDomain.gcdA z w * inv_g, EuclideanDomain.gcdB z w * inv_g, ?_⟩
      calc
        EuclideanDomain.gcdA z w * inv_g * z + EuclideanDomain.gcdB z w * inv_g * w
            = (z * EuclideanDomain.gcdA z w + w * EuclideanDomain.gcdB z w) * inv_g := by ring
        _ = g * inv_g := by rw [← EuclideanDomain.gcd_eq_gcd_ab z w]
        _ = 1 := by
          rw [← hu]
          dsimp [inv_g]
          exact_mod_cast u.mul_inv

/-- Worked example (`paper_2c.tex:640-642`): `4 + 5i` and `4 - 5i` are both Gaussian primes of
norm `41`, their matrix representations are left co-prime, and they are not right associates. -/
theorem example_four_plus_five_i_coprime :
    let z₁ : GaussianInt := ⟨4, 5⟩
    let z₂ : GaussianInt := ⟨4, -5⟩
    Prime z₁ ∧ Prime z₂ ∧ z₁.norm = 41 ∧ z₂.norm = 41 ∧
      IsLeftCoprime (gaussianMatrix z₁) (gaussianMatrix z₂) ∧
      ¬ RightAssociated (gaussianMatrix z₁) (gaussianMatrix z₂) := by
  dsimp only
  have hn₁ : (⟨4, 5⟩ : GaussianInt).norm = 41 := by decide
  have hn₂ : (⟨4, -5⟩ : GaussianInt).norm = 41 := by decide
  have hp₁ : Prime (⟨4, 5⟩ : GaussianInt) :=
    prime_of_natPrime_norm (by rw [hn₁]; decide)
  have hp₂ : Prime (⟨4, -5⟩ : GaussianInt) :=
    prime_of_natPrime_norm (by rw [hn₂]; decide)
  have hcop_z : IsCoprime (⟨4, 5⟩ : GaussianInt) ⟨4, -5⟩ :=
    ⟨⟨4, -1⟩, ⟨0, -4⟩, by decide⟩
  have hcop_m : IsLeftCoprime (gaussianMatrix ⟨4, 5⟩) (gaussianMatrix ⟨4, -5⟩) :=
    (proposition4_gaussian_coprime_iff_matrix_coprime ⟨4, 5⟩ ⟨4, -5⟩).mp hcop_z
  refine ⟨hp₁, hp₂, hn₁, hn₂, hcop_m, ?_⟩
  rintro ⟨U, _, hU⟩
  have h00 : (4 : ℤ) = 4 * U 0 0 + 5 * U 1 0 := by
    simpa [gaussianMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two] using
      congrFun (congrFun hU 0) 0
  have h10 : (5 : ℤ) = -5 * U 0 0 + 4 * U 1 0 := by
    simpa [gaussianMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two] using
      congrFun (congrFun hU 1) 0
  have h01 : (-5 : ℤ) = 4 * U 0 1 + 5 * U 1 1 := by
    simpa [gaussianMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two] using
      congrFun (congrFun hU 0) 1
  have h11 : (4 : ℤ) = -5 * U 0 1 + 4 * U 1 1 := by
    simpa [gaussianMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two] using
      congrFun (congrFun hU 1) 1
  omega

end Proposition4

section Proposition5

private noncomputable def basisChangeMatrix {D : ℕ}
    (b : Module.Basis (Fin D) ℤ (Fin D → ℤ)) : Matrix (Fin D) (Fin D) ℤ :=
  LinearMap.toMatrix' ((Pi.basisFun ℤ (Fin D)).equiv b (Equiv.refl (Fin D)) :
    (Fin D → ℤ) →ₗ[ℤ] (Fin D → ℤ))

private noncomputable def basisChangeMatrixInv {D : ℕ}
    (b : Module.Basis (Fin D) ℤ (Fin D → ℤ)) : Matrix (Fin D) (Fin D) ℤ :=
  LinearMap.toMatrix' (((Pi.basisFun ℤ (Fin D)).equiv b (Equiv.refl (Fin D))).symm :
    (Fin D → ℤ) →ₗ[ℤ] (Fin D → ℤ))

private lemma basisChangeMatrix_mul_inv {D : ℕ} (b : Module.Basis (Fin D) ℤ (Fin D → ℤ)) :
    basisChangeMatrix b * basisChangeMatrixInv b = 1 := by
  rw [basisChangeMatrix, basisChangeMatrixInv, ← LinearMap.toMatrix'_comp]
  have hcomp :
      (((Pi.basisFun ℤ (Fin D)).equiv b (Equiv.refl (Fin D)) :
        (Fin D → ℤ) →ₗ[ℤ] (Fin D → ℤ)).comp
      (((Pi.basisFun ℤ (Fin D)).equiv b (Equiv.refl (Fin D))).symm :
        (Fin D → ℤ) →ₗ[ℤ] (Fin D → ℤ))) = LinearMap.id := by
    ext v
    simp
  rw [hcomp, LinearMap.toMatrix'_id]

private lemma basisChangeMatrixInv_mul {D : ℕ} (b : Module.Basis (Fin D) ℤ (Fin D → ℤ)) :
    basisChangeMatrixInv b * basisChangeMatrix b = 1 := by
  rw [basisChangeMatrix, basisChangeMatrixInv, ← LinearMap.toMatrix'_comp]
  have hcomp :
      ((((Pi.basisFun ℤ (Fin D)).equiv b (Equiv.refl (Fin D))).symm :
        (Fin D → ℤ) →ₗ[ℤ] (Fin D → ℤ)).comp
      ((Pi.basisFun ℤ (Fin D)).equiv b (Equiv.refl (Fin D)) :
        (Fin D → ℤ) →ₗ[ℤ] (Fin D → ℤ))) = LinearMap.id := by
    ext v
    simp
  rw [hcomp, LinearMap.toMatrix'_id]

private lemma isUnimodular_basisChangeMatrix {D : ℕ} (b : Module.Basis (Fin D) ℤ (Fin D → ℤ)) :
    IsUnimodular (basisChangeMatrix b) := by
  rw [isUnimodular_iff]
  refine isUnit_iff_exists_inv.mpr ⟨(basisChangeMatrixInv b).det, ?_⟩
  rw [← Matrix.det_mul, basisChangeMatrix_mul_inv, Matrix.det_one]

private lemma isUnimodular_basisChangeMatrixInv {D : ℕ}
    (b : Module.Basis (Fin D) ℤ (Fin D → ℤ)) :
    IsUnimodular (basisChangeMatrixInv b) := by
  rw [isUnimodular_iff]
  refine isUnit_iff_exists_inv.mpr ⟨(basisChangeMatrix b).det, ?_⟩
  rw [← Matrix.det_mul, basisChangeMatrixInv_mul, Matrix.det_one]

private lemma basisChangeMatrix_mulVec_basisFun {D : ℕ}
    (b : Module.Basis (Fin D) ℤ (Fin D → ℤ)) (j : Fin D) :
    basisChangeMatrix b *ᵥ Pi.basisFun ℤ (Fin D) j = b j := by
  rw [basisChangeMatrix, LinearMap.toMatrix'_mulVec]
  simp only [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply]

private lemma exists_smith_diagonal_decomp {D : ℕ} {A : Matrix (Fin D) (Fin D) ℤ}
    (hA : IsNonsingular A) :
    ∃ (U V : Matrix (Fin D) (Fin D) ℤ) (d : Fin D → ℤ),
      IsUnimodular U ∧ IsUnimodular V ∧ A = U * Matrix.diagonal d * V := by
  let e := Pi.basisFun ℤ (Fin D)
  let N := LinearMap.range A.mulVecLin
  have hinj : Function.Injective A.mulVecLin :=
    LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr
      fun _ hv ↦ Matrix.eq_zero_of_mulVec_eq_zero hA hv)
  let eA : (Fin D → ℤ) ≃ₗ[ℤ] N := LinearEquiv.ofInjective A.mulVecLin hinj
  have hrank : Module.finrank ℤ N = Module.finrank ℤ (Fin D → ℤ) := eA.finrank_eq.symm
  obtain ⟨b', d, ab', hab'⟩ := Submodule.exists_smith_normal_form_of_rank_eq e hrank
  let b'' : Module.Basis (Fin D) ℤ (Fin D → ℤ) := ab'.map eA.symm
  let U := basisChangeMatrix b'
  let V' := basisChangeMatrix b''
  let V := basisChangeMatrixInv b''
  refine ⟨U, V, d, isUnimodular_basisChangeMatrix b', isUnimodular_basisChangeMatrixInv b'', ?_⟩
  have hAV' : A * V' = U * Matrix.diagonal d := by
    have hlin : (A * V').mulVecLin = (U * Matrix.diagonal d).mulVecLin := by
      refine e.ext fun j ↦ ?_
      simp only [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
      have hV'j : V' *ᵥ e j = b'' j := basisChangeMatrix_mulVec_basisFun b'' j
      have hUj : U *ᵥ e j = b' j := basisChangeMatrix_mulVec_basisFun b' j
      have hAb'' : A *ᵥ b'' j = d j • b' j := by
        have h1 : A.mulVecLin (eA.symm (ab' j)) = (eA (eA.symm (ab' j)) : Fin D → ℤ) := rfl
        rw [LinearEquiv.apply_symm_apply] at h1
        simpa [b'', Matrix.mulVecLin_apply, hab' j] using h1
      have hdj : Matrix.diagonal d *ᵥ e j = d j • e j := by
        ext i
        by_cases hij : i = j <;>
          simp [e, Pi.basisFun_apply, Matrix.mulVec_diagonal, hij]
      rw [hV'j, hAb'', hdj, Matrix.mulVec_smul, hUj]
    ext i j
    have hcol := congrFun (LinearMap.congr_fun hlin (e j)) i
    have hmulVec_ej : ∀ M : Matrix (Fin D) (Fin D) ℤ, (M *ᵥ e j) i = M i j := by
      intro M
      simp [e, Pi.basisFun_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    simpa only [Matrix.mulVecLin_apply, hmulVec_ej] using hcol
  calc
    A = A * 1 := (Matrix.mul_one A).symm
    _ = A * (V' * V) := by rw [basisChangeMatrix_mul_inv]
    _ = (A * V') * V := (Matrix.mul_assoc A V' V).symm
    _ = U * Matrix.diagonal d * V := by rw [hAV']

private lemma exists_natAbs_mul_split {x y a b : ℕ} (ha : 0 < a)
    (hxy : x * y = a * b) :
    ∃ x₁ x₂ y₁ y₂ : ℕ, x = x₁ * x₂ ∧ y = y₁ * y₂ ∧ a = x₁ * y₁ ∧ b = x₂ * y₂ := by
  let g := Nat.gcd x a
  have hg : 0 < g := Nat.pos_of_ne_zero fun h0 ↦ by
    have ha0 : a = 0 := (Nat.gcd_eq_zero_iff.mp h0).2
    omega
  obtain ⟨x', hx'⟩ := Nat.gcd_dvd_left x a
  obtain ⟨a', ha'⟩ := Nat.gcd_dvd_right x a
  have hcop : Nat.Coprime x' a' := by
    have h := Nat.coprime_div_gcd_div_gcd hg
    have hxdiv : x / g = x' := Nat.div_eq_of_eq_mul_right hg hx'
    have hadiv : a / g = a' := Nat.div_eq_of_eq_mul_right hg ha'
    rwa [hxdiv, hadiv] at h
  have ha'pos : 0 < a' := by
    rcases Nat.eq_zero_or_pos a' with h0 | hpos
    · rw [h0, mul_zero] at ha'; omega
    · exact hpos
  have hcancel : x' * y = a' * b := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      g * (x' * y) = (g * x') * y := (mul_assoc g x' y).symm
      _ = x * y := by rw [← hx']
      _ = a * b := hxy
      _ = (g * a') * b := by rw [ha']
      _ = g * (a' * b) := mul_assoc g a' b
  have hdvd : a' ∣ y := hcop.symm.dvd_of_dvd_mul_left ⟨b, hcancel⟩
  obtain ⟨y', hy'⟩ := hdvd
  have hb_eq : b = x' * y' := by
    apply Nat.eq_of_mul_eq_mul_left ha'pos
    calc
      a' * b = x' * y := hcancel.symm
      _ = x' * (a' * y') := by rw [hy']
      _ = a' * (x' * y') := mul_left_comm x' a' y'
  exact ⟨g, x', a', y', hx', hy', ha', hb_eq⟩

private lemma exists_diag_factorization {n : ℕ} (d : Fin n → ℤ) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hprod : (∏ i, (d i).natAbs) = a * b) :
    ∃ d₁ d₂ : Fin n → ℤ, (∀ i, d i = d₁ i * d₂ i) ∧
      (∏ i, (d₁ i).natAbs) = a ∧ (∏ i, (d₂ i).natAbs) = b := by
  induction n generalizing a b with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty] at hprod ⊢
    obtain ⟨rfl, rfl⟩ := mul_eq_one.mp hprod.symm
    exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, rfl, rfl⟩
  | succ n ih =>
    rw [Fin.prod_univ_succ] at hprod
    obtain ⟨x₁, x₂, y₁, y₂, hx, hy, ha_eq, hb_eq⟩ := exists_natAbs_mul_split ha hprod
    have hy₁ : 0 < y₁ := by
      rcases Nat.eq_zero_or_pos y₁ with h0 | hp
      · rw [h0, mul_zero] at ha_eq; omega
      · exact hp
    have hy₂ : 0 < y₂ := by
      rcases Nat.eq_zero_or_pos y₂ with h0 | hp
      · rw [h0, mul_zero] at hb_eq; omega
      · exact hp
    obtain ⟨d₁', d₂', hfac', hp₁', hp₂'⟩ :=
      ih (fun i : Fin n ↦ d i.succ) hy₁ hy₂ hy
    have habs0 : (d 0).natAbs = ((x₁ : ℤ) * (x₂ : ℤ)).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, hx]
    rcases Int.natAbs_eq_natAbs_iff.mp habs0 with hpos0 | hneg0
    · refine ⟨Fin.cons (x₁ : ℤ) d₁', Fin.cons (x₂ : ℤ) d₂', ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · exact hpos0
        · intro j; exact hfac' j
      · rw [Fin.prod_univ_succ]
        simp [hp₁', ha_eq]
      · rw [Fin.prod_univ_succ]
        simp [hp₂', hb_eq]
    · refine ⟨Fin.cons (-(x₁ : ℤ)) d₁', Fin.cons (x₂ : ℤ) d₂', ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · simp [hneg0, neg_mul]
        · intro j; exact hfac' j
      · rw [Fin.prod_univ_succ]
        simp [hp₁', ha_eq]
      · rw [Fin.prod_univ_succ]
        simp [hp₂', hb_eq]

private lemma natPrime_det_of_isPrimeMatrix_of_not_isUnimodular {D : ℕ}
    {P : Matrix (Fin D) (Fin D) ℤ} (hP : IsPrimeMatrix P) (hPu : ¬ IsUnimodular P) :
    Nat.Prime P.det.natAbs := by
  have hpos : 0 < P.det.natAbs := Int.natAbs_pos.mpr hP.1
  have hne1 : P.det.natAbs ≠ 1 := by
    rwa [ne_eq, ← Int.isUnit_iff_natAbs_eq, ← isUnimodular_iff]
  have hge2 : 2 ≤ P.det.natAbs := by omega
  by_contra hnot
  obtain ⟨a, hdvd, ha1, hane⟩ := (Nat.not_prime_iff_exists_dvd_ne hge2).mp hnot
  obtain ⟨b, hab⟩ := hdvd
  have ha_pos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | hp
    · rw [h0, zero_mul] at hab; omega
    · exact hp
  have hb_pos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | hp
    · rw [h0, mul_zero] at hab; omega
    · exact hp
  have hb1 : b ≠ 1 := by
    rintro rfl
    rw [mul_one] at hab
    exact hane hab.symm
  obtain ⟨U, V, d, hU, hV, hdecomp⟩ := exists_smith_diagonal_decomp hP.1
  have hdet_prod : (∏ i, (d i).natAbs) = a * b := by
    have h1 : P.det.natAbs = ∏ i, (d i).natAbs := by
      rw [hdecomp, Matrix.det_mul, Matrix.det_mul, Int.natAbs_mul, Int.natAbs_mul,
        hU.natAbs_det_eq_one, hV.natAbs_det_eq_one, one_mul, mul_one,
        Matrix.det_diagonal, Int.natAbs_prod]
    rw [← h1, hab]
  obtain ⟨d₁, d₂, hfac, hp₁, hp₂⟩ := exists_diag_factorization d ha_pos hb_pos hdet_prod
  have hdiag : Matrix.diagonal d = Matrix.diagonal d₁ * Matrix.diagonal d₂ := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hfac]
    · simp [hij]
  have hPfac : P = (U * Matrix.diagonal d₁) * (Matrix.diagonal d₂ * V) := by
    rw [hdecomp, hdiag, ← Matrix.mul_assoc U, Matrix.mul_assoc (U * Matrix.diagonal d₁)]
  rcases hP.2 (U * Matrix.diagonal d₁) (Matrix.diagonal d₂ * V) hPfac with h1 | h2
  · have h1abs := h1.natAbs_det_eq_one
    rw [Matrix.det_mul, Int.natAbs_mul, hU.natAbs_det_eq_one, one_mul,
      Matrix.det_diagonal, Int.natAbs_prod, hp₁] at h1abs
    exact ha1 h1abs
  · have h2abs := h2.natAbs_det_eq_one
    rw [Matrix.det_mul, Int.natAbs_mul, hV.natAbs_det_eq_one, mul_one,
      Matrix.det_diagonal, Int.natAbs_prod, hp₂] at h2abs
    exact hb1 h2abs

private lemma prod_natAbs_det_eq_natAbs_det_prod {D : ℕ}
    (Ps : List (Matrix (Fin D) (Fin D) ℤ)) :
    (Ps.map fun P ↦ P.det.natAbs).prod = Ps.prod.det.natAbs := by
  induction Ps with
  | nil => simp
  | cons P Ps ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.det_mul, Int.natAbs_mul, ih]

private lemma exists_prime_factorization_aux {D : ℕ} :
    ∀ n : ℕ, ∀ A : Matrix (Fin D) (Fin D) ℤ,
      A.det.natAbs = n → IsNonsingular A → ¬ IsUnimodular A →
      ∃ Ps : List (Matrix (Fin D) (Fin D) ℤ),
        (∀ P ∈ Ps, IsPrimeMatrix P ∧ ¬ IsUnimodular P) ∧ Ps.prod = A := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A hn hA hAu
    by_cases hP : IsPrimeMatrix A
    · exact ⟨[A], by intro P hPmem; rw [List.mem_singleton.mp hPmem]; exact ⟨hP, hAu⟩, by simp⟩
    · simp only [isPrimeMatrix_iff, hA, true_and, not_forall, not_or] at hP
      obtain ⟨B, C, hBC, hBu, hCu⟩ := hP
      have hBC_ns : IsNonsingular (B * C) := hBC ▸ hA
      have hB : IsNonsingular B := hBC_ns.left_of_mul
      have hC : IsNonsingular C := hBC_ns.right_of_mul
      have hB_pos : 0 < B.det.natAbs := Int.natAbs_pos.mpr hB
      have hC_pos : 0 < C.det.natAbs := Int.natAbs_pos.mpr hC
      have hB_ne1 : B.det.natAbs ≠ 1 := by
        rwa [ne_eq, ← Int.isUnit_iff_natAbs_eq, ← isUnimodular_iff]
      have hC_ne1 : C.det.natAbs ≠ 1 := by
        rwa [ne_eq, ← Int.isUnit_iff_natAbs_eq, ← isUnimodular_iff]
      have hB2 : 2 ≤ B.det.natAbs := by omega
      have hC2 : 2 ≤ C.det.natAbs := by omega
      have hn_mul : n = B.det.natAbs * C.det.natAbs := by
        rw [← hn, hBC, Matrix.det_mul, Int.natAbs_mul]
      have hB_lt : B.det.natAbs < n := by
        rw [hn_mul]
        nlinarith
      have hC_lt : C.det.natAbs < n := by
        rw [hn_mul]
        nlinarith
      obtain ⟨Ps₁, hPs₁, hprod₁⟩ := ih B.det.natAbs hB_lt B rfl hB hBu
      obtain ⟨Ps₂, hPs₂, hprod₂⟩ := ih C.det.natAbs hC_lt C rfl hC hCu
      refine ⟨Ps₁ ++ Ps₂, fun P hPmem ↦ ?_, by rw [List.prod_append, hprod₁, hprod₂, ← hBC]⟩
      rcases List.mem_append.mp hPmem with h1 | h2
      · exact hPs₁ P h1
      · exact hPs₂ P h2

/-- Existence of prime matrix factorization (first half of Proposition 8, `\label{P5}`):
every nonsingular, non-unimodular integer matrix factors as a finite product of non-unimodular
prime integer matrices. -/
theorem exists_prime_factorization {D : ℕ} {A : Matrix (Fin D) (Fin D) ℤ}
    (hA : IsNonsingular A) (hAu : ¬ IsUnimodular A) :
    ∃ Ps : List (Matrix (Fin D) (Fin D) ℤ),
      (∀ P ∈ Ps, IsPrimeMatrix P ∧ ¬ IsUnimodular P) ∧ Ps.prod = A :=
  exists_prime_factorization_aux A.det.natAbs A rfl hA hAu

/-- General prime matrix factorization allowing a unimodular prefactor (`A = U * Ps.prod` with
`Ps = []` when `A` is unimodular, matching `paper_2c.tex:676`). -/
theorem exists_unimodular_mul_prime_factorization {D : ℕ} {A : Matrix (Fin D) (Fin D) ℤ}
    (hA : IsNonsingular A) :
    ∃ (U : Matrix (Fin D) (Fin D) ℤ) (Ps : List (Matrix (Fin D) (Fin D) ℤ)),
      IsUnimodular U ∧ (∀ P ∈ Ps, IsPrimeMatrix P ∧ ¬ IsUnimodular P) ∧ U * Ps.prod = A := by
  by_cases hAu : IsUnimodular A
  · exact ⟨A, [], hAu, by simp, by simp⟩
  · obtain ⟨Ps, hPs, hprod⟩ := exists_prime_factorization hA hAu
    exact ⟨1, Ps, isUnimodular_one, hPs, by rw [Matrix.one_mul, hprod]⟩

/-- Uniqueness of prime determinant multisets (second half of Proposition 8,
`\label{P5}`): in any two factorizations of the same integer matrix into non-unimodular prime
matrices, the multisets (lists up to permutation) of determinant absolute values coincide. -/
theorem prime_factorization_det_multiset_unique {D : ℕ}
    {Ps Qs : List (Matrix (Fin D) (Fin D) ℤ)}
    (hPs : ∀ P ∈ Ps, IsPrimeMatrix P ∧ ¬ IsUnimodular P)
    (hQs : ∀ Q ∈ Qs, IsPrimeMatrix Q ∧ ¬ IsUnimodular Q)
    (hprod : Ps.prod = Qs.prod) :
    (Ps.map fun P ↦ P.det.natAbs).Perm (Qs.map fun Q ↦ Q.det.natAbs) := by
  have hp_list : ∀ p ∈ Ps.map (fun P ↦ P.det.natAbs), Nat.Prime p := by
    intro p hp
    obtain ⟨P, hPmem, rfl⟩ := List.mem_map.mp hp
    exact natPrime_det_of_isPrimeMatrix_of_not_isUnimodular (hPs P hPmem).1 (hPs P hPmem).2
  have hq_list : ∀ q ∈ Qs.map (fun Q ↦ Q.det.natAbs), Nat.Prime q := by
    intro q hq
    obtain ⟨Q, hQmem, rfl⟩ := List.mem_map.mp hq
    exact natPrime_det_of_isPrimeMatrix_of_not_isUnimodular (hQs Q hQmem).1 (hQs Q hQmem).2
  have hprod_eq : (Ps.map fun P ↦ P.det.natAbs).prod = (Qs.map fun Q ↦ Q.det.natAbs).prod := by
    rw [prod_natAbs_det_eq_natAbs_det_prod, prod_natAbs_det_eq_natAbs_det_prod, hprod]
  exact (Nat.primeFactorsList_unique hprod_eq hp_list).trans
    (Nat.primeFactorsList_unique rfl hq_list).symm

/-- In particular, any two factorizations of the same integer matrix into non-unimodular prime
matrices have the same number of prime factors. -/
theorem prime_factorization_length_unique {D : ℕ}
    {Ps Qs : List (Matrix (Fin D) (Fin D) ℤ)}
    (hPs : ∀ P ∈ Ps, IsPrimeMatrix P ∧ ¬ IsUnimodular P)
    (hQs : ∀ Q ∈ Qs, IsPrimeMatrix Q ∧ ¬ IsUnimodular Q)
    (hprod : Ps.prod = Qs.prod) :
    Ps.length = Qs.length := by
  have hperm := prime_factorization_det_multiset_unique hPs hQs hprod
  simpa using hperm.length_eq

/-- Counterexample to Proposition 8 (`\label{P5}`, `paper_2c.tex:670-688`) for `D = 2`:
`A = diag(2, 2)` has two prime matrix factorizations `P₁ * P₂ = A = Q₁ * Q₂` whose first factor
`Q₁` is not right-associated to either `P₁` or `P₂` (nor is `Q₂` right-associated to `P₂`). -/
theorem proposition5_uniqueness_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; 0, 2]
    let P₁ : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; 0, 1]
    let P₂ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 2]
    let Q₁ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, 2]
    let Q₂ : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; -1, 1]
    IsNonsingular A ∧
      (IsPrimeMatrix P₁ ∧ ¬ IsUnimodular P₁) ∧
      (IsPrimeMatrix P₂ ∧ ¬ IsUnimodular P₂) ∧
      (IsPrimeMatrix Q₁ ∧ ¬ IsUnimodular Q₁) ∧
      (IsPrimeMatrix Q₂ ∧ ¬ IsUnimodular Q₂) ∧
      P₁ * P₂ = A ∧ Q₁ * Q₂ = A ∧
      ¬ RightAssociated Q₁ P₁ ∧ ¬ RightAssociated Q₁ P₂ ∧ ¬ RightAssociated Q₂ P₂ := by
  dsimp only
  have h2 : Nat.Prime 2 := by decide
  have hP₁_det : (!![(2 : ℤ), 0; 0, 1]).det = 2 := by decide
  have hP₂_det : (!![(1 : ℤ), 0; 0, 2]).det = 2 := by decide
  have hQ₁_det : (!![(1 : ℤ), 0; 1, 2]).det = 2 := by decide
  have hQ₂_det : (!![(2 : ℤ), 0; -1, 1]).det = 2 := by decide
  refine ⟨by rw [isNonsingular_iff]; decide,
    ⟨isPrimeMatrix_of_natPrime_det (by rw [hP₁_det]; exact h2),
      by rw [isUnimodular_iff, hP₁_det]; decide⟩,
    ⟨isPrimeMatrix_of_natPrime_det (by rw [hP₂_det]; exact h2),
      by rw [isUnimodular_iff, hP₂_det]; decide⟩,
    ⟨isPrimeMatrix_of_natPrime_det (by rw [hQ₁_det]; exact h2),
      by rw [isUnimodular_iff, hQ₁_det]; decide⟩,
    ⟨isPrimeMatrix_of_natPrime_det (by rw [hQ₂_det]; exact h2),
      by rw [isUnimodular_iff, hQ₂_det]; decide⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · rintro ⟨U, _, hU⟩
    have h00 : (1 : ℤ) = 2 * U 0 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hU 0) 0
    omega
  · rintro ⟨U, _, hU⟩
    have h10 : (1 : ℤ) = 2 * U 1 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hU 1) 0
    omega
  · rintro ⟨U, _, hU⟩
    have h11 : (1 : ℤ) = 2 * U 1 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hU 1) 1
    omega

end Proposition5

end Papers.arxiv_2505_00862
