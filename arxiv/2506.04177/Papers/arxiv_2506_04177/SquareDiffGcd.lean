module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Debarre, Chen Jiang, "Numerical
   invariants of hyper-Kähler manifolds", arXiv:2506.04177v1, https://arxiv.org/abs/2506.04177.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Square-Difference GCD Invariants $C_n$

This module formalizes Section 3 of Debarre--Jiang (`arXiv:2506.04177v1`), defining the universal
square-difference product `squareDiffProd n r = ∏_{0 ≤ j < k ≤ n} (r_j^2 - r_k^2)` and its
positive greatest common divisor `squareDiffGcd n = gcd_{r ∈ ℤ^{n+1}} squareDiffProd n r` (`C_n`).

## Main declarations

* `Papers.«arxiv-2506.04177».squareDiffProd`, `squareDiffProd_def`,
  `squareDiffProd_eq_vandermonde_det`: square-difference product and Vandermonde determinant link.
* `Papers.«arxiv-2506.04177».squareDiffGcd`, `squareDiffGcd_pos`, `squareDiffGcd_dvd`,
  `dvd_squareDiffGcd`, `squareDiffGcd_eq_iff`, `squareDiffGcd_eq_of_witness`: definition and
  universal divisibility characterization of `C_n`.
* `Papers.«arxiv-2506.04177».squareDiffVandermondeDiv`: Vandermonde linear-system divisibility
  lemma for Proposition 3.1.
* `Papers.«arxiv-2506.04177».prime_dvd_squareDiffGcd_iff`: Footnote 1 prime characterization
  `p ∣ C_n ↔ p ≤ 2 * n - 1` for prime `p` and `n ≥ 1`.
* `Papers.«arxiv-2506.04177».squareDiffGcd_one` through `squareDiffGcd_seven`: exact values of
  `C_1, ..., C_7`.
-/

public section

namespace Papers.arxiv_2506_04177

open Polynomial

section DefinitionsAndBasic

/-- The square-difference product `∏_{0 ≤ j < k ≤ n} (r j ^ 2 - r k ^ 2)` over `Fin (n + 1)`. -/
def squareDiffProd (n : ℕ) (r : Fin (n + 1) → ℤ) : ℤ :=
  ∏ j : Fin (n + 1), ∏ k ∈ Finset.Ioi j, (r j ^ 2 - r k ^ 2)

/-- Unfolding equation for `squareDiffProd`. -/
theorem squareDiffProd_def (n : ℕ) (r : Fin (n + 1) → ℤ) :
    squareDiffProd n r = ∏ j : Fin (n + 1), ∏ k ∈ Finset.Ioi j, (r j ^ 2 - r k ^ 2) := by
  rfl

private def standardTuple (n : ℕ) : Fin (n + 1) → ℤ := fun j ↦ (j.1 : ℤ)

private lemma squareDiffProd_standardTuple_ne_zero (n : ℕ) :
    squareDiffProd n (standardTuple n) ≠ 0 := by
  rw [squareDiffProd_def]
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
  rw [Finset.mem_Ioi] at hk
  have hlt : j.1 < k.1 := hk
  have hfac : standardTuple n j ^ 2 - standardTuple n k ^ 2 =
      ((j.1 : ℤ) - k.1) * (j.1 + k.1) := by simp only [standardTuple]; ring
  rw [hfac]
  exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hlt.ne)) (by omega)

private lemma sum_card_Ioi_fin (n : ℕ) :
    (∑ j : Fin (n + 1), (Finset.Ioi j).card) = n * (n + 1) / 2 := by
  have h1 : ∀ j : Fin (n + 1), (Finset.Ioi j).card = n - j.1 := fun j ↦ by
    rw [Fin.card_Ioi]; omega
  simp_rw [h1]
  have hsum : (∑ j : Fin (n + 1), (n - j.1)) = ∑ i ∈ Finset.range (n + 1), i := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ n - j),
      ← Finset.sum_range_reflect (fun i ↦ i) (n + 1)]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [Finset.mem_range] at hi; omega
  rw [hsum, Finset.sum_range_id, add_tsub_cancel_right, Nat.mul_comm]

/-- Relation to the Vandermonde determinant:
`squareDiffProd n r = (-1) ^ (n * (n + 1) / 2) * (Matrix.vandermonde (fun j ↦ r j ^ 2)).det`. -/
theorem squareDiffProd_eq_vandermonde_det (n : ℕ) (r : Fin (n + 1) → ℤ) :
    squareDiffProd n r =
      (-1 : ℤ) ^ (n * (n + 1) / 2) * (Matrix.vandermonde (fun j ↦ r j ^ 2)).det := by
  rw [squareDiffProd_def, Matrix.det_vandermonde]
  have hinner : ∀ j : Fin (n + 1),
      (∏ k ∈ Finset.Ioi j, (r j ^ 2 - r k ^ 2)) =
        (-1 : ℤ) ^ (Finset.Ioi j).card * ∏ k ∈ Finset.Ioi j, (r k ^ 2 - r j ^ 2) := fun j ↦ by
    have hneg : ∀ k ∈ Finset.Ioi j,
        r j ^ 2 - r k ^ 2 = (-1 : ℤ) * (r k ^ 2 - r j ^ 2) := fun k _ ↦ by ring
    rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const]
  simp_rw [hinner, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_card_Ioi_fin]

private noncomputable def commonDivisorsFinset (n : ℕ) : Finset ℕ :=
  let _ := Classical.propDecidable
  (squareDiffProd n (standardTuple n)).natAbs.divisors.filter
    fun d ↦ ∀ r : Fin (n + 1) → ℤ, (d : ℤ) ∣ squareDiffProd n r

/-- The positive integer `C_n = gcd_{r_0,...,r_n ∈ ℤ} ∏_{0 ≤ j < k ≤ n} (r_j^2 - r_k^2)`. -/
noncomputable def squareDiffGcd (n : ℕ) : ℕ :=
  (commonDivisorsFinset n).lcm id

/-- `squareDiffGcd n` divides `squareDiffProd n r` for every `r : Fin (n + 1) → ℤ`. -/
theorem squareDiffGcd_dvd (n : ℕ) (r : Fin (n + 1) → ℤ) :
    (squareDiffGcd n : ℤ) ∣ squareDiffProd n r := by
  classical
  rw [squareDiffGcd, Int.natCast_dvd]
  exact Finset.lcm_dvd fun d hd ↦
    Int.natCast_dvd.mp ((Finset.mem_filter.mp hd).2 r)

/-- `squareDiffGcd n` is strictly positive for all `n : ℕ`. -/
theorem squareDiffGcd_pos (n : ℕ) : 0 < squareDiffGcd n := by
  refine Nat.pos_of_ne_zero fun h0 ↦ squareDiffProd_standardTuple_ne_zero n ?_
  have hd := squareDiffGcd_dvd n (standardTuple n)
  rwa [h0, Nat.cast_zero, zero_dvd_iff] at hd

/-- Any integer `d` dividing `squareDiffProd n r` for all `r` divides `squareDiffGcd n`. -/
theorem dvd_squareDiffGcd {n : ℕ} {d : ℤ}
    (hd : ∀ r : Fin (n + 1) → ℤ, d ∣ squareDiffProd n r) :
    d ∣ (squareDiffGcd n : ℤ) := by
  classical
  rw [← Int.natAbs_dvd (b := (squareDiffGcd n : ℤ)), squareDiffGcd, Int.natCast_dvd_natCast]
  exact Finset.dvd_lcm (Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr (hd (standardTuple n)),
      Int.natAbs_ne_zero.mpr (squareDiffProd_standardTuple_ne_zero n)⟩,
      fun r ↦ Int.natAbs_dvd.mpr (hd r)⟩)

/-- Universal characterization of `squareDiffGcd n`. -/
theorem squareDiffGcd_eq_iff {n m : ℕ} :
    squareDiffGcd n = m ↔
      (∀ r : Fin (n + 1) → ℤ, (m : ℤ) ∣ squareDiffProd n r) ∧
        (∀ d : ℕ, (∀ r : Fin (n + 1) → ℤ, (d : ℤ) ∣ squareDiffProd n r) → d ∣ m) := by
  constructor
  · rintro rfl
    exact ⟨squareDiffGcd_dvd n, fun d hd ↦ Int.natCast_dvd_natCast.mp (dvd_squareDiffGcd hd)⟩
  · rintro ⟨hm1, hm2⟩
    exact Nat.dvd_antisymm (hm2 (squareDiffGcd n) (squareDiffGcd_dvd n))
      (Int.natCast_dvd_natCast.mp (dvd_squareDiffGcd hm1))

/-- Exact computation rule: if `m` divides every `squareDiffProd n r` and equals
`(squareDiffProd n r₀).natAbs` for some witness `r₀`, then `squareDiffGcd n = m`. -/
theorem squareDiffGcd_eq_of_witness {n m : ℕ}
    (hm : ∀ r : Fin (n + 1) → ℤ, (m : ℤ) ∣ squareDiffProd n r)
    {r₀ : Fin (n + 1) → ℤ} (hr₀ : (squareDiffProd n r₀).natAbs = m) :
    squareDiffGcd n = m :=
  squareDiffGcd_eq_iff.mpr ⟨hm, fun _ hd ↦ hr₀ ▸ Int.natCast_dvd.mp (hd r₀)⟩

end DefinitionsAndBasic

section VandermondeDivisibility

/-- Vandermonde linear-system divisibility lemma for Proposition 3.1:
if `P ∈ ℚ[X]` has degree `≤ n` and `P(r^2 * q) ∈ ℤ` for all `r : ℤ`, then
`(squareDiffGcd n : ℚ) * q^i * P.coeff i ∈ ℤ` for every `i : Fin (n + 1)`. -/
theorem squareDiffVandermondeDiv {n : ℕ} {P : Polynomial ℚ} (hdeg : P.natDegree ≤ n)
    {q : ℤ} (hP : ∀ r : ℤ, ∃ k : ℤ, P.eval (((r ^ 2 : ℤ) : ℚ) * (q : ℚ)) = (k : ℚ))
    (i : Fin (n + 1)) :
    ∃ z : ℤ, ((squareDiffGcd n : ℤ) : ℚ) * (q : ℚ) ^ i.1 * P.coeff i.1 = (z : ℚ) := by
  have hprod : ∀ r : Fin (n + 1) → ℤ,
      ∃ m : ℤ, (squareDiffProd n r : ℚ) * ((q : ℚ) ^ i.1 * P.coeff i.1) = (m : ℚ) := by
    intro r
    let b : Fin (n + 1) → ℤ := fun j ↦ Classical.choose (hP (r j))
    have hb : ∀ j : Fin (n + 1), P.eval (((r j ^ 2 : ℤ) : ℚ) * (q : ℚ)) = (b j : ℚ) :=
      fun j ↦ Classical.choose_spec (hP (r j))
    let Mℤ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.vandermonde (fun j ↦ r j ^ 2)
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := Mℤ.map (Int.castRingHom ℚ)
    let x : Fin (n + 1) → ℚ := fun k ↦ (q : ℚ) ^ k.1 * P.coeff k.1
    have hMx : M.mulVec x = fun j ↦ (b j : ℚ) := by
      ext j
      rw [Matrix.mulVec, ← hb j, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [M, Mℤ, Matrix.map_apply, Matrix.vandermonde_apply, eq_intCast, x]
      push_cast; ring
    have hline := congrFun (by rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec] : M.adjugate.mulVec (M.mulVec x) = M.det • x) i
    rw [hMx, Pi.smul_apply, smul_eq_mul] at hline
    have hdet : M.det = (Mℤ.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) Mℤ).symm
    have hdet_eq : Mℤ.det = (-1 : ℤ) ^ (n * (n + 1) / 2) * squareDiffProd n r := by
      rw [squareDiffProd_eq_vandermonde_det, ← mul_assoc, ← pow_add, ← two_mul,
        pow_mul, neg_one_sq, one_pow, one_mul]
    have hadj_map : M.adjugate = Mℤ.adjugate.map (Int.castRingHom ℚ) :=
      (RingHom.map_adjugate (Int.castRingHom ℚ) Mℤ).symm
    have hvec : (M.adjugate.mulVec fun j ↦ (b j : ℚ)) i = ((Mℤ.adjugate.mulVec b) i : ℚ) := by
      rw [hadj_map, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      push_cast; exact Finset.sum_congr rfl fun j _ ↦ by simp
    rw [hvec, hdet, hdet_eq] at hline
    refine ⟨(-1 : ℤ) ^ (n * (n + 1) / 2) * (Mℤ.adjugate.mulVec b) i, ?_⟩
    have hsgn : ((-1 : ℤ) ^ (n * (n + 1) / 2) : ℚ) ^ 2 = 1 := by
      push_cast; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hline' : ((Mℤ.adjugate.mulVec b) i : ℚ) =
        ((-1 : ℤ) ^ (n * (n + 1) / 2) : ℚ) * (squareDiffProd n r : ℚ) * x i := by
      simpa [mul_assoc] using hline
    calc (squareDiffProd n r : ℚ) * ((q : ℚ) ^ i.1 * P.coeff i.1)
        = ((-1 : ℤ) ^ (n * (n + 1) / 2) : ℚ) ^ 2 * ((squareDiffProd n r : ℚ) * x i) := by
            rw [hsgn, one_mul]
      _ = ((-1 : ℤ) ^ (n * (n + 1) / 2) : ℚ) *
            (((-1 : ℤ) ^ (n * (n + 1) / 2) : ℚ) * (squareDiffProd n r : ℚ) * x i) := by ring
      _ = ((-1 : ℤ) ^ (n * (n + 1) / 2) : ℚ) * ((Mℤ.adjugate.mulVec b) i : ℚ) := by rw [hline']
      _ = (((-1 : ℤ) ^ (n * (n + 1) / 2) * (Mℤ.adjugate.mulVec b) i : ℤ) : ℚ) := by
            push_cast; ring
  let α : ℚ := (q : ℚ) ^ i.1 * P.coeff i.1
  have hα : α * (α.den : ℚ) = (α.num : ℚ) := Rat.mul_den_eq_num α
  have hden_dvd : ∀ r : Fin (n + 1) → ℤ, (α.den : ℤ) ∣ squareDiffProd n r := fun r ↦ by
    obtain ⟨m, hm⟩ := hprod r
    have hrat : (squareDiffProd n r : ℚ) * (α.num : ℚ) = (m : ℚ) * (α.den : ℚ) := by
      rw [← hα, ← mul_assoc, hm]
    have hint : squareDiffProd n r * α.num = m * (α.den : ℤ) := by exact_mod_cast hrat
    have hcop : IsCoprime (α.den : ℤ) α.num := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact Nat.coprime_iff_gcd_eq_one.mp α.reduced.symm
    exact hcop.dvd_of_dvd_mul_right ⟨m, by rw [hint, mul_comm]⟩
  obtain ⟨c, hc⟩ := dvd_squareDiffGcd hden_dvd
  refine ⟨c * α.num, ?_⟩
  calc ((squareDiffGcd n : ℤ) : ℚ) * (q : ℚ) ^ i.1 * P.coeff i.1
      = ((c : ℚ) * (α.den : ℚ)) * α := by
          rw [mul_assoc, hc, mul_comm (α.den : ℤ) c]; push_cast; rfl
    _ = (c : ℚ) * (α * (α.den : ℚ)) := by ring
    _ = ((c * α.num : ℤ) : ℚ) := by rw [hα]; push_cast; rfl

end VandermondeDivisibility

section PrimeCharacterization

private lemma card_sq_zmod_le_of_odd {p : ℕ} [NeZero p] (hp_odd : p % 2 = 1) :
    (Finset.univ.image (fun x : ZMod p ↦ x ^ 2)).card ≤ (p + 1) / 2 := by
  let A : Finset (ZMod p) := (Finset.range ((p + 1) / 2)).image (fun k : ℕ ↦ (k : ZMod p) ^ 2)
  have hsub : Finset.univ.image (fun x : ZMod p ↦ x ^ 2) ⊆ A := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_image]
    by_cases hx : x.val < (p + 1) / 2
    · exact ⟨x.val, Finset.mem_range.mpr hx, by simp⟩
    · refine ⟨p - x.val, Finset.mem_range.mpr (by omega), ?_⟩
      have hcast : ((p - x.val : ℕ) : ZMod p) = -x := by
        rw [Nat.cast_sub (ZMod.val_lt x).le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
      rw [hcast, neg_sq]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

/-- Footnote 1 of Debarre--Jiang: for any prime `p` and `n ≥ 1`, `p` divides `squareDiffGcd n`
if and only if `p ≤ 2 * n - 1`. -/
theorem prime_dvd_squareDiffGcd_iff {p n : ℕ} (hp : Nat.Prime p) (hn : 1 ≤ n) :
    p ∣ squareDiffGcd n ↔ p ≤ 2 * n - 1 := by
  constructor
  · intro hdvd
    by_contra! hgt
    have hp_dvd : (p : ℤ) ∣ squareDiffProd n (standardTuple n) :=
      (Int.natCast_dvd_natCast.mpr hdvd).trans (squareDiffGcd_dvd n (standardTuple n))
    rw [squareDiffProd_def] at hp_dvd
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hnot_factor : ∀ (j k : Fin (n + 1)), k ∈ Finset.Ioi j →
        ¬ ((p : ℤ) ∣ standardTuple n j ^ 2 - standardTuple n k ^ 2) := fun j k hk hjk ↦ by
      rw [Finset.mem_Ioi] at hk
      have hlt : j.1 < k.1 := hk
      have hk_le : k.1 ≤ n := Nat.le_of_lt_succ k.2
      have hdiff : ((k.1 - j.1 : ℕ) : ℤ) * ((j.1 + k.1 : ℕ) : ℤ) =
          -(standardTuple n j ^ 2 - standardTuple n k ^ 2) := by
        simp only [standardTuple]; rw [Nat.cast_sub hlt.le, Nat.cast_add]; ring
      have hp_prod : p ∣ (k.1 - j.1) * (j.1 + k.1) := by
        rw [← Int.natCast_dvd_natCast, Nat.cast_mul, hdiff, dvd_neg]; exact hjk
      rcases hp.dvd_mul.mp hp_prod with h1 | h2
      · exact absurd h1 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      · exact absurd h2 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    exact Finset.prod_induction _ (fun x ↦ ¬ ((p : ℤ) ∣ x))
      (fun a b ha hb hab ↦ (hp_int.dvd_or_dvd hab).elim ha hb) hp_int.not_dvd_one
      (fun j _ ↦ Finset.prod_induction _ (fun x ↦ ¬ ((p : ℤ) ∣ x))
        (fun a b ha hb hab ↦ (hp_int.dvd_or_dvd hab).elim ha hb) hp_int.not_dvd_one
        (fun k hk ↦ hnot_factor j k hk)) hp_dvd
  · intro hle
    rw [← Int.natCast_dvd_natCast]
    refine dvd_squareDiffGcd fun r ↦ ?_
    have : NeZero p := ⟨hp.ne_zero⟩
    let S : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p ↦ x ^ 2)
    have hS_card : S.card ≤ n := by
      rcases hp.eq_two_or_odd with rfl | hp_odd
      · exact (Finset.card_le_univ S).trans (by rw [ZMod.card 2]; omega)
      · exact (card_sq_zmod_le_of_odd hp_odd).trans (by omega)
    let f : Fin (n + 1) → { y : ZMod p // y ∈ S } := fun j ↦
      ⟨(r j : ZMod p) ^ 2, Finset.mem_image.mpr ⟨(r j : ZMod p), Finset.mem_univ _, rfl⟩⟩
    obtain ⟨j, k, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
      (by rw [Fintype.card_coe, Fintype.card_fin]; omega)
    have hdvd_jk : (p : ℤ) ∣ r j ^ 2 - r k ^ 2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      exact sub_eq_zero.mpr (congrArg Subtype.val heq)
    have hpair : ∀ (a b : Fin (n + 1)), a < b → (p : ℤ) ∣ r a ^ 2 - r b ^ 2 →
        (p : ℤ) ∣ squareDiffProd n r := by
      intro a b hab hd
      rw [squareDiffProd_def]
      refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ a))
      exact dvd_trans hd (Finset.dvd_prod_of_mem _ (Finset.mem_Ioi.mpr hab))
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hpair j k hlt hdvd_jk
    · exact hpair k j hlt (by rw [← neg_sub, dvd_neg]; exact hdvd_jk)

end PrimeCharacterization

section PadicLowerBoundsAndExactValues

private def pairSquareDiffProd {m : ℕ} (r : Fin m → ℤ) : ℤ :=
  ∏ j : Fin m, ∏ k ∈ Finset.Ioi j, (r j ^ 2 - r k ^ 2)

private def upperPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

private lemma pairSquareDiffProd_eq_prod_upperPairs {m : ℕ} (r : Fin m → ℤ) :
    pairSquareDiffProd r = ∏ pq ∈ upperPairs m, (r pq.1 ^ 2 - r pq.2 ^ 2) := by
  rw [pairSquareDiffProd, upperPairs, Finset.prod_filter, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Finset.prod_filter]
  exact Finset.prod_congr (by ext k; simp) fun _ _ ↦ rfl

private lemma card_upperPairs (m : ℕ) : (upperPairs m).card = m.choose 2 := by
  have hcard : (upperPairs m).card = ∑ j : Fin m, (Finset.Ioi j).card := by
    rw [upperPairs, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.card_filter]; congr 1; ext k; simp
  rw [hcard]
  rcases m with _ | n
  · simp
  · rw [sum_card_Ioi_fin, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]

private lemma pairSquareDiffProd_split_dvd {m : ℕ} (r : Fin m → ℤ) (A : Finset (Fin m)) :
    pairSquareDiffProd (r ∘ A.orderEmbOfFin rfl) *
        pairSquareDiffProd (r ∘ (Aᶜ).orderEmbOfFin rfl) ∣
      pairSquareDiffProd r := by
  let B : Finset (Fin m) := Aᶜ
  let eA := A.orderEmbOfFin rfl
  let eB := B.orderEmbOfFin rfl
  let mapA : Fin A.card × Fin A.card ↪ Fin m × Fin m :=
    ⟨fun pq ↦ (eA pq.1, eA pq.2), fun _ _ h ↦
      Prod.ext (eA.injective (Prod.ext_iff.mp h).1) (eA.injective (Prod.ext_iff.mp h).2)⟩
  let mapB : Fin B.card × Fin B.card ↪ Fin m × Fin m :=
    ⟨fun pq ↦ (eB pq.1, eB pq.2), fun _ _ h ↦
      Prod.ext (eB.injective (Prod.ext_iff.mp h).1) (eB.injective (Prod.ext_iff.mp h).2)⟩
  have hdisj : Disjoint ((upperPairs A.card).map mapA) ((upperPairs B.card).map mapB) := by
    rw [Finset.disjoint_left]
    rintro pq hA hB
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hB
    have hmemB := B.orderEmbOfFin_mem rfl v.1
    obtain ⟨hv1, _⟩ := Prod.ext_iff.mp hv
    change eB v.1 = eA u.1 at hv1
    rw [hv1] at hmemB
    exact Finset.mem_compl.mp hmemB (A.orderEmbOfFin_mem rfl u.1)
  have hsubA : (upperPairs A.card).map mapA ⊆ upperPairs m := by
    rintro _ h
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp h
    rw [upperPairs, Finset.mem_filter] at hu ⊢
    exact ⟨Finset.mem_univ _, eA.lt_iff_lt.mpr hu.2⟩
  have hsubB : (upperPairs B.card).map mapB ⊆ upperPairs m := by
    rintro _ h
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp h
    rw [upperPairs, Finset.mem_filter] at hu ⊢
    exact ⟨Finset.mem_univ _, eB.lt_iff_lt.mpr hu.2⟩
  have hA : pairSquareDiffProd (r ∘ eA) =
      ∏ pq ∈ (upperPairs A.card).map mapA, (r pq.1 ^ 2 - r pq.2 ^ 2) := by
    rw [pairSquareDiffProd_eq_prod_upperPairs, Finset.prod_map]; rfl
  have hB : pairSquareDiffProd (r ∘ eB) =
      ∏ pq ∈ (upperPairs B.card).map mapB, (r pq.1 ^ 2 - r pq.2 ^ 2) := by
    rw [pairSquareDiffProd_eq_prod_upperPairs, Finset.prod_map]; rfl
  rw [hA, hB, pairSquareDiffProd_eq_prod_upperPairs, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.union_subset hsubA hsubB)

private lemma pairSquareDiffProd_mul_eq {m : ℕ} (c : ℤ) (s : Fin m → ℤ) :
    pairSquareDiffProd (fun j ↦ c * s j) = c ^ (2 * m.choose 2) * pairSquareDiffProd s := by
  rw [pairSquareDiffProd_eq_prod_upperPairs, pairSquareDiffProd_eq_prod_upperPairs]
  rw [Finset.prod_congr rfl (fun pq _ ↦ show (c * s pq.1) ^ 2 - (c * s pq.2) ^ 2 =
      c ^ 2 * (s pq.1 ^ 2 - s pq.2 ^ 2) by ring),
    Finset.prod_mul_distrib, Finset.prod_const, card_upperPairs, ← pow_mul]

private def divCount (p E : ℕ) (d : ℤ) : ℕ :=
  ((Finset.Ico 1 (E + 1)).filter fun t ↦ ((p ^ t : ℕ) : ℤ) ∣ d).card

private lemma pow_divCount_dvd (p E : ℕ) (d : ℤ) : ((p ^ divCount p E d : ℕ) : ℤ) ∣ d := by
  let S := (Finset.Ico 1 (E + 1)).filter fun t ↦ ((p ^ t : ℕ) : ℤ) ∣ d
  change ((p ^ S.card : ℕ) : ℤ) ∣ d
  rcases S.eq_empty_or_nonempty with h0 | hne
  · simp [h0]
  · let M := S.max' hne
    have hM := Finset.mem_filter.mp (S.max'_mem hne)
    have hM_le : M ≤ E := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hM.1).2
    have hS_eq : S = Finset.Ico 1 (M + 1) := by
      ext t; rw [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ico]
      refine ⟨fun ⟨ht, htd⟩ ↦ ⟨ht.1, Nat.lt_succ_of_le (S.le_max' t
        (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ht, htd⟩))⟩, fun ⟨ht1, htm⟩ ↦ ?_⟩
      have hle : t ≤ M := Nat.lt_succ_iff.mp htm
      exact ⟨⟨ht1, lt_of_le_of_lt hle (Nat.lt_succ_of_le hM_le)⟩,
        (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hle)).trans hM.2⟩
    rw [show S.card = M by rw [hS_eq, Nat.card_Ico]; omega]
    exact hM.2

private lemma sum_pairs_ite_eq {b : ℕ} {α : Type*} [DecidableEq α]
    (U : Finset α) (f : Fin b → α) (hf : ∀ j, f j ∈ U) :
    (∑ pq ∈ upperPairs b, if f pq.1 = f pq.2 then 1 else 0) =
      ∑ u ∈ U, (Finset.univ.filter fun j : Fin b ↦ f j = u).card.choose 2 := by
  have hpart : ∀ pq ∈ upperPairs b,
      (if f pq.1 = f pq.2 then (1 : ℕ) else 0) =
        ∑ u ∈ U, if f pq.1 = u ∧ f pq.2 = u then 1 else 0 := fun pq _ ↦ by
    by_cases heq : f pq.1 = f pq.2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h), Finset.sum_eq_single (f pq.1)]
      · simp [heq]
      · intro u _ hne; simp [hne.symm]
      · intro hmem; exact absurd (hf pq.1) hmem
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq), Finset.sum_eq_zero]
      intro u _; simp [show ¬(f pq.1 = u ∧ f pq.2 = u) from fun h ↦ heq (h.1.trans h.2.symm)]
  rw [Finset.sum_congr rfl hpart, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  let F := Finset.univ.filter fun j : Fin b ↦ f j = u
  have hfilter : (upperPairs b).filter (fun pq ↦ f pq.1 = u ∧ f pq.2 = u) =
      (F ×ˢ F).filter (fun pq ↦ pq.1 < pq.2) := by
    ext ⟨j, k⟩
    simp only [Finset.mem_filter, upperPairs, Finset.mem_univ, true_and, Finset.mem_product, F]
    tauto
  rw [← Finset.sum_filter, hfilter, Finset.sum_const, smul_eq_mul, mul_one]
  let e := F.orderEmbOfFin rfl
  let emb : Fin F.card × Fin F.card ↪ Fin b × Fin b :=
    ⟨fun pq ↦ (e pq.1, e pq.2), fun _ _ h ↦
      Prod.ext (e.injective (Prod.ext_iff.mp h).1) (e.injective (Prod.ext_iff.mp h).2)⟩
  have himg : (upperPairs F.card).map emb = (F ×ˢ F).filter (fun pq ↦ pq.1 < pq.2) := by
    ext ⟨j, k⟩
    simp only [Finset.mem_map, upperPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, emb]
    constructor
    · rintro ⟨⟨a, b⟩, hab, hjk⟩; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hjk
      exact ⟨⟨F.orderEmbOfFin_mem rfl a, F.orderEmbOfFin_mem rfl b⟩, e.lt_iff_lt.mpr hab⟩
    · rintro ⟨⟨hj, hk⟩, hjk⟩
      rw [← Finset.mem_coe, ← F.range_orderEmbOfFin rfl] at hj hk
      obtain ⟨a, rfl⟩ := hj; obtain ⟨b, rfl⟩ := hk
      exact ⟨⟨a, b⟩, e.lt_iff_lt.mp hjk, rfl⟩
  rw [← himg, Finset.card_map, card_upperPairs]

private def minComb (b B : ℕ) : ℕ :=
  (b % B) * (b / B + 1).choose 2 + (B - b % B) * (b / B).choose 2

private lemma two_mul_choose_two_int (c : ℕ) :
    (2 * c.choose 2 : ℤ) = (c : ℤ) * ((c : ℤ) - 1) := by
  rcases c with _ | _ | c
  · simp
  · simp
  · have hev : Even ((c + 2) * (c + 1)) := by
      rw [mul_comm]; exact Nat.even_mul_succ_self (c + 1)
    have h2 : 2 * (c + 2).choose 2 = (c + 2) * (c + 1) := by
      rw [Nat.choose_two_right, show c + 2 - 1 = c + 1 by omega]
      exact Nat.mul_div_cancel' hev.two_dvd
    have hz : (2 * (c + 2).choose 2 : ℤ) = ((c + 2 : ℕ) : ℤ) * ((c + 1 : ℕ) : ℤ) := by
      exact_mod_cast h2
    rw [hz]; push_cast; ring

private lemma minComb_le_sum_choose {α : Type*}
    (U : Finset α) (c : α → ℕ) (b B : ℕ) (hB : 0 < B)
    (hU : U.card ≤ B) (hsum : ∑ u ∈ U, c u = b) :
    minComb b B ≤ ∑ u ∈ U, (c u).choose 2 := by
  let q : ℤ := (b / B : ℕ)
  let rem : ℤ := (b % B : ℕ)
  have hpt : ∀ u ∈ U,
      (-q * (q + 1)) + (2 * q) * (c u : ℤ) ≤ (2 * (c u).choose 2 : ℤ) := fun u _ ↦ by
    rw [two_mul_choose_two_int]
    have hnonneg : (0 : ℤ) ≤ ((c u : ℤ) - q) * ((c u : ℤ) - q - 1) := by
      by_cases h1 : (c u : ℤ) - q ≤ 0
      · exact mul_nonneg_of_nonpos_of_nonpos h1 (by linarith)
      · exact mul_nonneg (by linarith) (by linarith)
    linarith
  have hsum_ineq := Finset.sum_le_sum hpt
  have hsumZ : (∑ u ∈ U, (c u : ℤ)) = (b : ℤ) := by exact_mod_cast hsum
  have hLHS : (∑ u ∈ U, ((-q * (q + 1)) + (2 * q) * (c u : ℤ))) =
      (U.card : ℤ) * (-q * (q + 1)) + 2 * q * (b : ℤ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hsumZ]
  have hle_B : (B : ℤ) * (-q * (q + 1)) + 2 * q * (b : ℤ) ≤
      (U.card : ℤ) * (-q * (q + 1)) + 2 * q * (b : ℤ) := by
    have hdiff : 0 ≤ ((B : ℤ) - (U.card : ℤ)) * (q * (q + 1)) :=
      mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hU)) (by positivity)
    linarith
  have hdiv : (B : ℤ) * q + rem = (b : ℤ) := by
    dsimp only [q, rem]; exact_mod_cast Nat.div_add_mod b B
  have hminZ : (2 * minComb b B : ℤ) = (B : ℤ) * (-q * (q + 1)) + 2 * q * (b : ℤ) := by
    have hmc : (2 * minComb b B : ℤ) =
        rem * (2 * (b / B + 1).choose 2 : ℤ) + ((B : ℤ) - rem) * (2 * (b / B).choose 2 : ℤ) := by
      simp only [minComb, rem]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (Nat.mod_lt b hB).le]; ring
    rw [hmc, two_mul_choose_two_int (b / B + 1), two_mul_choose_two_int (b / B),
      Nat.cast_add, Nat.cast_one]
    change rem * ((q + 1) * (q + 1 - 1)) + ((B : ℤ) - rem) * (q * (q - 1)) =
      (B : ℤ) * (-q * (q + 1)) + 2 * q * (b : ℤ)
    rw [← hdiv]; ring
  have hRHS : (∑ u ∈ U, (2 * (c u).choose 2 : ℤ)) =
      2 * ((∑ u ∈ U, (c u).choose 2 : ℕ) : ℤ) := by
    push_cast; rw [Finset.mul_sum]
  rw [hLHS, hRHS] at hsum_ineq
  have h2le : (2 * minComb b B : ℤ) ≤ 2 * ((∑ u ∈ U, (c u).choose 2 : ℕ) : ℤ) := by linarith
  omega

private def sumRange1 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | E + 1 => sumRange1 f E + f (E + 1)

private lemma sumRange1_eq_sum_Ico (f : ℕ → ℕ) (E : ℕ) :
    sumRange1 f E = ∑ t ∈ Finset.Ico 1 (E + 1), f t := by
  induction E with
  | zero => simp [sumRange1]
  | succ E ih => rw [sumRange1, Finset.sum_Ico_succ_top (by omega : 1 ≤ E + 1), ih]

private def unitColBound (B : ℕ → ℕ) (E b : ℕ) : ℕ :=
  sumRange1 (fun t ↦ minComb b (B t)) E

private lemma unit_pow_dvd_pairSquareDiffProd {p E : ℕ} (B : ℕ → ℕ)
    (hB_pos : ∀ t ∈ Finset.Ico 1 (E + 1), 0 < B t)
    (hU : ∀ t ∈ Finset.Ico 1 (E + 1), ∃ U : Finset (ZMod (p ^ t)),
      U.card ≤ B t ∧ ∀ x : ℤ, ¬ ((p : ℤ) ∣ x) → (x : ZMod (p ^ t)) ^ 2 ∈ U)
    {b : ℕ} (r : Fin b → ℤ) (hr : ∀ j : Fin b, ¬ ((p : ℤ) ∣ r j)) :
    ((p ^ unitColBound B E b : ℕ) : ℤ) ∣ pairSquareDiffProd r := by
  have hprod_dvd :
      ((p ^ (∑ pq ∈ upperPairs b, divCount p E (r pq.1 ^ 2 - r pq.2 ^ 2)) : ℕ) : ℤ) ∣
        pairSquareDiffProd r := by
    rw [pairSquareDiffProd_eq_prod_upperPairs, ← Finset.prod_pow_eq_pow_sum, Nat.cast_prod]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun pq _ ↦ pow_divCount_dvd p E _
  have hge : unitColBound B E b ≤
      ∑ pq ∈ upperPairs b, divCount p E (r pq.1 ^ 2 - r pq.2 ^ 2) := by
    simp_rw [divCount, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm, unitColBound, sumRange1_eq_sum_Ico]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    obtain ⟨U, hU_card, hU_mem⟩ := hU t ht
    have hmod : ∀ pq ∈ upperPairs b,
        (if ((p ^ t : ℕ) : ℤ) ∣ r pq.1 ^ 2 - r pq.2 ^ 2 then (1 : ℕ) else 0) =
          (if (r pq.1 : ZMod (p ^ t)) ^ 2 = (r pq.2 : ZMod (p ^ t)) ^ 2 then 1 else 0) :=
      fun pq _ ↦ by
        congr 1; rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [sub_eq_zero]
    rw [Finset.sum_congr rfl hmod,
      sum_pairs_ite_eq U (fun j : Fin b ↦ (r j : ZMod (p ^ t)) ^ 2) (fun j ↦ hU_mem (r j) (hr j))]
    refine minComb_le_sum_choose U _ b (B t) (hB_pos t ht) hU_card ?_
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]; rw [Finset.sum_comm]
    have h1 : ∀ j : Fin b, (∑ u ∈ U, if (r j : ZMod (p ^ t)) ^ 2 = u then 1 else 0) = 1 :=
      fun j ↦ (Finset.sum_eq_single ((r j : ZMod (p ^ t)) ^ 2)
        (fun u _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm)
        (fun hmem ↦ absurd (hU_mem (r j) (hr j)) hmem)).trans
        (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
    simp [h1]
  exact (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hge)).trans hprod_dvd

private def branchMinAux (B : ℕ → ℕ) (E target : ℕ) : ℕ → List ℕ → ℕ
  | a, [ea] => 2 * a.choose 2 + ea + unitColBound B E (target - a)
  | a + 1, ea :: eb :: rest =>
      min (2 * (a + 1).choose 2 + ea + unitColBound B E (target - (a + 1)))
        (branchMinAux B E target a (eb :: rest))
  | _, _ => 0

private def padicRevList (B : ℕ → ℕ) (E : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 0]
  | m + 2 =>
      let prev := padicRevList B E (m + 1)
      branchMinAux B E (m + 2) (m + 1) prev :: prev

private def padicLowerExp (B : ℕ → ℕ) (E m : ℕ) : ℕ :=
  (padicRevList B E m).headD 0

private lemma padicRevList_succ (B : ℕ → ℕ) (E k : ℕ) :
    padicRevList B E (k + 1) = padicLowerExp B E (k + 1) :: padicRevList B E k := by
  cases k <;> rfl

private lemma branchMinAux_le (B : ℕ → ℕ) (E target k a : ℕ) (ha : a ≤ k) :
    branchMinAux B E target k (padicRevList B E k) ≤
      2 * a.choose 2 + padicLowerExp B E a + unitColBound B E (target - a) := by
  induction k generalizing a with
  | zero => obtain rfl : a = 0 := Nat.le_zero.mp ha; rfl
  | succ k ih =>
    rw [padicRevList_succ B E k]
    cases hL : padicRevList B E k with
    | nil => rcases k with _ | _ | k <;> simp [padicRevList] at hL
    | cons eb rest =>
      rw [branchMinAux]
      rcases Nat.lt_or_eq_of_le ha with hlt | rfl
      · exact (min_le_right _ _).trans (by rw [← hL]; exact ih a (Nat.lt_succ_iff.mp hlt))
      · exact min_le_left _ _

private lemma prime_pow_padicLowerExp_dvd_pairSquareDiffProd {p E : ℕ} (hp : 2 ≤ p)
    (B : ℕ → ℕ) (hB_pos : ∀ t ∈ Finset.Ico 1 (E + 1), 0 < B t)
    (hU : ∀ t ∈ Finset.Ico 1 (E + 1), ∃ U : Finset (ZMod (p ^ t)),
      U.card ≤ B t ∧ ∀ x : ℤ, ¬ ((p : ℤ) ∣ x) → (x : ZMod (p ^ t)) ^ 2 ∈ U) :
    ∀ m : ℕ, ∀ r : Fin m → ℤ,
      ((p ^ padicLowerExp B E m : ℕ) : ℤ) ∣ pairSquareDiffProd r := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih_m =>
    rcases m with _ | _ | m
    · intro r; simp [padicLowerExp, padicRevList]
    · intro r; simp [padicLowerExp, padicRevList]
    · have hS : ∀ S : ℕ, ∀ r : Fin (m + 2) → ℤ,
          (∑ j : Fin (m + 2), (r j).natAbs) = S →
          ((p ^ padicLowerExp B E (m + 2) : ℕ) : ℤ) ∣ pairSquareDiffProd r := by
        intro S
        induction S using Nat.strong_induction_on with
        | ind S ih_S =>
          intro r hS_eq
          by_cases hzero : ∀ j : Fin (m + 2), r j = 0
          · have h0 : pairSquareDiffProd r = 0 := by
              rw [pairSquareDiffProd_eq_prod_upperPairs]
              exact Finset.prod_eq_zero (i := (⟨0, by omega⟩, ⟨1, by omega⟩))
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩) (by simp [hzero])
            rw [h0]; exact dvd_zero _
          · push Not at hzero
            obtain ⟨j₀, hj₀⟩ := hzero
            let A : Finset (Fin (m + 2)) := Finset.univ.filter fun j ↦ (p : ℤ) ∣ r j
            by_cases hfull : A.card = m + 2
            · have hall : ∀ j : Fin (m + 2), (p : ℤ) ∣ r j := by
                have hAeq := Finset.eq_univ_of_card A (by simpa [Fintype.card_fin] using hfull)
                intro j; have hj : j ∈ A := hAeq ▸ Finset.mem_univ j
                exact (Finset.mem_filter.mp hj).2
              let s : Fin (m + 2) → ℤ := fun j ↦ r j / (p : ℤ)
              have hrs : ∀ j, r j = (p : ℤ) * s j :=
                fun j ↦ (Int.mul_ediv_cancel' (hall j)).symm
              have hle_j : ∀ j, (s j).natAbs ≤ (r j).natAbs := fun j ↦ by
                rw [hrs j, Int.natAbs_mul, Int.natAbs_natCast]
                exact Nat.le_mul_of_pos_left _ (by omega)
              have hlt_j₀ : (s j₀).natAbs < (r j₀).natAbs := by
                have hs0 : s j₀ ≠ 0 := fun h0 ↦ hj₀ (by rw [hrs j₀, h0, mul_zero])
                rw [hrs j₀, Int.natAbs_mul, Int.natAbs_natCast]
                have hpos : 0 < (s j₀).natAbs := Int.natAbs_pos.mpr hs0
                nlinarith
              have hsum_lt : (∑ j : Fin (m + 2), (s j).natAbs) < S := by
                rw [← hS_eq]
                exact Finset.sum_lt_sum (fun j _ ↦ hle_j j) ⟨j₀, Finset.mem_univ j₀, hlt_j₀⟩
              have hdvd_s := ih_S _ hsum_lt s rfl
              rw [show r = fun j ↦ (p : ℤ) * s j from funext hrs, pairSquareDiffProd_mul_eq]
              exact dvd_mul_of_dvd_right hdvd_s _
            · have ha_lt : A.card < m + 2 :=
                lt_of_le_of_ne (A.card_le_univ.trans (by simp)) hfull
              let Bset := Aᶜ
              have hdisj : A.card + Bset.card = m + 2 := by
                rw [Finset.card_add_card_compl A, Fintype.card_fin]
              have hb_eq : Bset.card = m + 2 - A.card := by omega
              let rA : Fin A.card → ℤ := r ∘ A.orderEmbOfFin rfl
              let rB : Fin Bset.card → ℤ := r ∘ Bset.orderEmbOfFin rfl
              let sA : Fin A.card → ℤ := fun i ↦ rA i / (p : ℤ)
              have hrsA : rA = fun i ↦ (p : ℤ) * sA i := funext fun i ↦
                (Int.mul_ediv_cancel' (Finset.mem_filter.mp (A.orderEmbOfFin_mem rfl i)).2).symm
              have hdvd_rA :
                  ((p ^ (2 * A.card.choose 2 + padicLowerExp B E A.card) : ℕ) : ℤ) ∣
                    pairSquareDiffProd rA := by
                rw [pow_add, Nat.cast_mul, hrsA, pairSquareDiffProd_mul_eq]; push_cast
                exact mul_dvd_mul_left _ (ih_m A.card ha_lt sA)
              have hdvd_rB := unit_pow_dvd_pairSquareDiffProd B hB_pos hU rB fun j hdiv ↦
                Finset.mem_compl.mp (Bset.orderEmbOfFin_mem rfl j)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiv⟩)
              have hdvd_both :
                  ((p ^ (2 * A.card.choose 2 + padicLowerExp B E A.card +
                      unitColBound B E (m + 2 - A.card)) : ℕ) : ℤ) ∣
                    pairSquareDiffProd r := by
                rw [← hb_eq, pow_add, Nat.cast_mul]
                exact (mul_dvd_mul hdvd_rA hdvd_rB).trans (pairSquareDiffProd_split_dvd r A)
              have hle_exp := branchMinAux_le B E (m + 2) (m + 1) A.card (Nat.lt_succ_iff.mp ha_lt)
              exact (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hle_exp)).trans hdvd_both
      exact fun r ↦ hS _ r rfl

private lemma zmod_pow_eq (N : ℕ) (x c : ℤ) (h : ((N : ℕ) : ℤ) ∣ x ^ 2 - c) :
    (x : ZMod N) ^ 2 = (c : ZMod N) := by
  rw [← Int.cast_pow, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact h

private lemma odd_sq_mod_eight {x : ℤ} (hx : ¬ ((2 : ℤ) ∣ x)) : ∃ m : ℤ, x ^ 2 = 8 * m + 1 := by
  rcases (by omega : x % 4 = 1 ∨ x % 4 = 3) with h | h
  · refine ⟨2 * (x / 4) ^ 2 + (x / 4), ?_⟩
    have hx4 : x = 4 * (x / 4) + 1 := by omega
    nlinarith
  · refine ⟨2 * (x / 4) ^ 2 + 3 * (x / 4) + 1, ?_⟩
    have hx4 : x = 4 * (x / 4) + 3 := by omega
    nlinarith

private def B2 (t : ℕ) : ℕ := if t ≤ 3 then 1 else if t = 4 then 2 else 4

private lemma two_pow_padicLowerExp_dvd (n : ℕ) :
    ((2 ^ padicLowerExp B2 5 (n + 1) : ℕ) : ℤ) ∣ (squareDiffGcd n : ℤ) := by
  refine dvd_squareDiffGcd fun r ↦ ?_
  refine prime_pow_padicLowerExp_dvd_pairSquareDiffProd (p := 2) (E := 5) le_rfl B2
    (fun t ht ↦ by rw [Finset.mem_Ico] at ht; simp only [B2]; split_ifs <;> omega)
    (fun t ht ↦ ?_) (n + 1) r
  rw [Finset.mem_Ico] at ht
  rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5) with rfl | rfl | rfl | rfl | rfl
  · refine ⟨{1}, by simp [B2], fun x hx ↦ ?_⟩
    obtain ⟨m, hm⟩ := odd_sq_mod_eight hx; simp [zmod_pow_eq (2 ^ 1) x 1 ⟨4 * m, by rw [hm]; ring⟩]
  · refine ⟨{1}, by simp [B2], fun x hx ↦ ?_⟩
    obtain ⟨m, hm⟩ := odd_sq_mod_eight hx; simp [zmod_pow_eq (2 ^ 2) x 1 ⟨2 * m, by rw [hm]; ring⟩]
  · refine ⟨{1}, by simp [B2], fun x hx ↦ ?_⟩
    obtain ⟨m, hm⟩ := odd_sq_mod_eight hx; simp [zmod_pow_eq (2 ^ 3) x 1 ⟨m, by rw [hm]; ring⟩]
  · refine ⟨{1, 9}, by decide, fun x hx ↦ ?_⟩
    obtain ⟨m, hm⟩ := odd_sq_mod_eight hx
    rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with h | h
    · simp [zmod_pow_eq (2 ^ 4) x 1 ⟨m / 2, by rw [hm]; norm_num; omega⟩]
    · simp [zmod_pow_eq (2 ^ 4) x 9 ⟨m / 2, by rw [hm]; norm_num; omega⟩]
  · refine ⟨{1, 9, 17, 25}, by decide, fun x hx ↦ ?_⟩
    obtain ⟨m, hm⟩ := odd_sq_mod_eight hx
    rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with h | h | h | h
    · simp [zmod_pow_eq (2 ^ 5) x 1 ⟨m / 4, by rw [hm]; norm_num; omega⟩]
    · simp [zmod_pow_eq (2 ^ 5) x 9 ⟨m / 4, by rw [hm]; norm_num; omega⟩]
    · simp [zmod_pow_eq (2 ^ 5) x 17 ⟨m / 4, by rw [hm]; norm_num; omega⟩]
    · simp [zmod_pow_eq (2 ^ 5) x 25 ⟨m / 4, by rw [hm]; norm_num; omega⟩]

private def B3 (t : ℕ) : ℕ := if t ≤ 1 then 1 else 3

private lemma nondiv3_sq_mod_three {x : ℤ} (hx : ¬ ((3 : ℤ) ∣ x)) : ∃ m : ℤ, x ^ 2 = 3 * m + 1 := by
  rcases (by omega : x % 3 = 1 ∨ x % 3 = 2) with h | h
  · refine ⟨3 * (x / 3) ^ 2 + 2 * (x / 3), ?_⟩
    have hx3 : x = 3 * (x / 3) + 1 := by omega
    nlinarith
  · refine ⟨3 * (x / 3) ^ 2 + 4 * (x / 3) + 1, ?_⟩
    have hx3 : x = 3 * (x / 3) + 2 := by omega
    nlinarith

private lemma three_pow_padicLowerExp_dvd (n : ℕ) :
    ((3 ^ padicLowerExp B3 2 (n + 1) : ℕ) : ℤ) ∣ (squareDiffGcd n : ℤ) := by
  refine dvd_squareDiffGcd fun r ↦ ?_
  refine prime_pow_padicLowerExp_dvd_pairSquareDiffProd (p := 3) (E := 2) (by omega) B3
    (fun t ht ↦ by rw [Finset.mem_Ico] at ht; simp only [B3]; split_ifs <;> omega)
    (fun t ht ↦ ?_) (n + 1) r
  rw [Finset.mem_Ico] at ht
  rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
  · refine ⟨{1}, by simp [B3], fun x hx ↦ ?_⟩
    obtain ⟨m, hm⟩ := nondiv3_sq_mod_three hx; simp [zmod_pow_eq (3 ^ 1) x 1 ⟨m, by rw [hm]; ring⟩]
  · refine ⟨{1, 4, 7}, by decide, fun x hx ↦ ?_⟩
    obtain ⟨m, hm⟩ := nondiv3_sq_mod_three hx
    rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h
    · simp [zmod_pow_eq (3 ^ 2) x 1 ⟨m / 3, by rw [hm]; norm_num; omega⟩]
    · simp [zmod_pow_eq (3 ^ 2) x 4 ⟨m / 3, by rw [hm]; norm_num; omega⟩]
    · simp [zmod_pow_eq (3 ^ 2) x 7 ⟨m / 3, by rw [hm]; norm_num; omega⟩]

private lemma odd_prime_pow_padicLowerExp_dvd {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) (n : ℕ) :
    ((p ^ padicLowerExp (fun _ ↦ (p - 1) / 2) 1 (n + 1) : ℕ) : ℤ) ∣ (squareDiffGcd n : ℤ) := by
  refine dvd_squareDiffGcd fun r ↦ ?_
  refine prime_pow_padicLowerExp_dvd_pairSquareDiffProd hp.two_le (fun _ ↦ (p - 1) / 2)
    (fun _ _ ↦ by omega) (fun t ht ↦ ?_) (n + 1) r
  rw [Finset.mem_Ico] at ht
  obtain rfl : t = 1 := by omega
  rw [pow_one]
  have hp_odd : p % 2 = 1 := by rcases hp.eq_two_or_odd with rfl | h <;> [omega; exact h]
  have : NeZero p := ⟨hp.ne_zero⟩
  let U : Finset (ZMod p) := (Finset.Ico 1 ((p + 1) / 2)).image (fun k : ℕ ↦ (k : ZMod p) ^ 2)
  refine ⟨U, (Finset.card_image_le).trans (by rw [Nat.card_Ico]; omega), fun x hx ↦ ?_⟩
  have h1 : (x : ZMod p) = ((x : ZMod p).val : ZMod p) := by simp
  have hv_lt : (x : ZMod p).val < p := ZMod.val_lt _
  have hv_pos : 1 ≤ (x : ZMod p).val := Nat.pos_of_ne_zero fun h0 ↦ by
    have hd : (p : ℤ) ∣ x - ((x : ZMod p).val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.mpr h1
    rw [h0, Nat.cast_zero, sub_zero] at hd; exact hx hd
  rw [Finset.mem_image]
  by_cases hlt : (x : ZMod p).val < (p + 1) / 2
  · exact ⟨(x : ZMod p).val, Finset.mem_Ico.mpr ⟨hv_pos, hlt⟩, by simp⟩
  · refine ⟨p - (x : ZMod p).val, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    have hcast : ((p - (x : ZMod p).val : ℕ) : ZMod p) = -(x : ZMod p) := by
      rw [Nat.cast_sub hv_lt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
    rw [hcast, neg_sq]

private lemma squareDiffProd_succ (n : ℕ) (r : Fin (n + 2) → ℤ) :
    squareDiffProd (n + 1) r =
      squareDiffProd n (fun j : Fin (n + 1) ↦ r j.castSucc) *
        ∏ j : Fin (n + 1), (r j.castSucc ^ 2 - r (Fin.last (n + 1)) ^ 2) := by
  rw [squareDiffProd_def, squareDiffProd_def, Fin.prod_univ_castSucc]
  have h0 : Finset.Ioi (Fin.last (n + 1)) = ∅ := by
    ext k; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]; exact Fin.le_last k
  rw [h0, Finset.prod_empty, mul_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hIoi : Finset.Ioi j.castSucc =
      insert (Fin.last (n + 1)) ((Finset.Ioi j).map Fin.castSuccEmb) := by
    ext k; simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Fin.coe_castSuccEmb]
    constructor
    · intro hjk; revert hjk
      refine k.lastCases (fun _ ↦ Or.inl rfl) fun k' hjk ↦
        Or.inr ⟨k', Fin.castSucc_lt_castSucc_iff.mp hjk, rfl⟩
    · rintro (rfl | ⟨k', hk', rfl⟩)
      · exact Fin.castSucc_lt_last j
      · exact Fin.castSucc_lt_castSucc_iff.mpr hk'
  have hnot : Fin.last (n + 1) ∉ (Finset.Ioi j).map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Finset.mem_Ioi, Fin.coe_castSuccEmb, not_exists, not_and]
    intro k' _ hk'; exact (Fin.castSucc_lt_last k').ne hk'
  rw [hIoi, Finset.prod_insert hnot, Finset.prod_map, mul_comm]; rfl

private def tailProdRec (n : ℕ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => tailProdRec n k * ((k : ℤ) ^ 2 - ((n + 1 : ℕ) : ℤ) ^ 2)

private lemma tailProdRec_eq (n : ℕ) :
    tailProdRec n (n + 1) =
      ∏ j : Fin (n + 1), ((j.1 : ℤ) ^ 2 - ((n + 1 : ℕ) : ℤ) ^ 2) := by
  rw [Fin.prod_univ_eq_prod_range (fun j ↦ (j : ℤ) ^ 2 - ((n + 1 : ℕ) : ℤ) ^ 2)]
  suffices ∀ k, tailProdRec n k = ∏ j ∈ Finset.range k, ((j : ℤ) ^ 2 - ((n + 1 : ℕ) : ℤ) ^ 2) from
    this (n + 1)
  intro k; induction k with
  | zero => simp [tailProdRec]
  | succ k ih => rw [tailProdRec, Finset.prod_range_succ, ih]

private def stdProdRec : ℕ → ℤ
  | 0 => 1
  | n + 1 => stdProdRec n * tailProdRec n (n + 1)

private lemma squareDiffProd_standardTuple_eq (n : ℕ) :
    squareDiffProd n (standardTuple n) = stdProdRec n := by
  induction n with
  | zero => simp [squareDiffProd_def, stdProdRec]
  | succ n ih =>
    rw [squareDiffProd_succ, stdProdRec, ← ih]
    rw [show (fun j : Fin (n + 1) ↦ standardTuple (n + 1) j.castSucc) = standardTuple n from
      funext fun j ↦ by simp [standardTuple]]
    congr 1; simp only [standardTuple, Fin.val_castSucc, Fin.val_last]
    exact (tailProdRec_eq n).symm

private def listGetD : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetD xs n

private def checkRevList (B : ℕ → ℕ) (E : ℕ) : ℕ → List ℕ → Bool
  | 0, L => L == [0]
  | 1, L => L == [0, 0]
  | m + 2, e :: L => (branchMinAux B E (m + 2) (m + 1) L == e) && checkRevList B E (m + 1) L
  | _ + 2, [] => false

private lemma padicRevList_of_check {B : ℕ → ℕ} {E : ℕ} :
    ∀ (k : ℕ) (L : List ℕ), checkRevList B E k L = true → padicRevList B E k = L
  | 0, L, h => by simp only [checkRevList, beq_iff_eq] at h; rw [padicRevList, h]
  | 1, L, h => by simp only [checkRevList, beq_iff_eq] at h; rw [padicRevList, h]
  | m + 2, e :: L, h => by
    simp only [checkRevList, Bool.and_eq_true, beq_iff_eq] at h
    rw [padicRevList, padicRevList_of_check (m + 1) L h.2, h.1]
  | _ + 2, [], h => by simp [checkRevList] at h

private lemma padicRevList_getD (B : ℕ → ℕ) (E : ℕ) :
    ∀ k i, i ≤ k → listGetD (padicRevList B E k) (k - i) = padicLowerExp B E i
  | 0, i, hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; rfl
  | k + 1, i, hi => by
    rw [padicRevList_succ]
    rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · rw [Nat.succ_sub (Nat.lt_succ_iff.mp hlt), listGetD]
      exact padicRevList_getD B E k i (Nat.lt_succ_iff.mp hlt)
    · rw [Nat.sub_self]; rfl

private lemma padicLowerExp_of_check {B : ℕ → ℕ} {E k : ℕ} {L : List ℕ}
    (hc : checkRevList B E k L = true) (i : ℕ) (hi : i ≤ k) :
    padicLowerExp B E i = listGetD L (k - i) := by
  rw [← padicRevList_getD B E k i hi, padicRevList_of_check k L hc]

private lemma hc2 : checkRevList B2 5 8 [37, 27, 18, 11, 5, 2, 0, 0, 0] = true := by decide
private lemma hc3 : checkRevList B3 2 8 [19, 14, 9, 5, 3, 1, 0, 0, 0] = true := by decide
private lemma hcC2 : checkRevList (fun _ ↦ 2) 1 8 [8, 6, 4, 2, 1, 0, 0, 0, 0] = true := by decide
private lemma hcC3 : checkRevList (fun _ ↦ 3) 1 8 [5, 3, 2, 1, 0, 0, 0, 0, 0] = true := by decide
private lemma hcC5 : checkRevList (fun _ ↦ 5) 1 8 [2, 1, 0, 0, 0, 0, 0, 0, 0] = true := by decide
private lemma hcC6 : checkRevList (fun _ ↦ 6) 1 8 [1, 0, 0, 0, 0, 0, 0, 0, 0] = true := by decide

private lemma dvd_sqGcd_two {n e : ℕ} (h : padicLowerExp B2 5 (n + 1) = e) :
    2 ^ e ∣ squareDiffGcd n := by
  rw [← h]; exact Int.natCast_dvd_natCast.mp (two_pow_padicLowerExp_dvd n)

private lemma dvd_sqGcd_three {n e : ℕ} (h : padicLowerExp B3 2 (n + 1) = e) :
    3 ^ e ∣ squareDiffGcd n := by
  rw [← h]; exact Int.natCast_dvd_natCast.mp (three_pow_padicLowerExp_dvd n)

private lemma dvd_sqGcd_odd (p : ℕ) {n e : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (h : padicLowerExp (fun _ ↦ (p - 1) / 2) 1 (n + 1) = e) : p ^ e ∣ squareDiffGcd n := by
  rw [← h]; exact Int.natCast_dvd_natCast.mp (odd_prime_pow_padicLowerExp_dvd hp hp3 n)

private lemma dvd_mul_prime_pow_of_lt {a b p e : ℕ} (ha : a ∣ b) (hp : Nat.Prime p)
    (hlt : ∀ q ∈ a.primeFactors, q < p) (hpe : p ^ e ∣ b) : a * p ^ e ∣ b := by
  by_cases ha0 : a = 0
  · subst ha0; simpa using ha
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow_right e ?_) ha hpe
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  exact fun hdvd ↦ (hlt p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, ha0⟩)).false

private lemma pf_mul {a b p : ℕ} (hb : ∀ q ∈ b.primeFactors, q < p)
    (hc : ∀ q ∈ a.primeFactors, q < p) : ∀ q ∈ (b * a).primeFactors, q < p := fun q hq ↦ by
  rcases Nat.mem_primeFactors.mp hq with ⟨hq_pr, hq_dvd, hba⟩
  rcases hq_pr.dvd_mul.mp hq_dvd with h | h
  · exact hb q (Nat.mem_primeFactors.mpr ⟨hq_pr, h, left_ne_zero_of_mul hba⟩)
  · exact hc q (Nat.mem_primeFactors.mpr ⟨hq_pr, h, right_ne_zero_of_mul hba⟩)

private lemma pf_pow {r e p : ℕ} (hr : Nat.Prime r) (hrp : r < p) :
    ∀ q ∈ (r ^ e).primeFactors, q < p := fun q hq ↦ by
  rcases Nat.mem_primeFactors.mp hq with ⟨hq_pr, hq_dvd, _⟩
  rwa [(Nat.prime_dvd_prime_iff_eq hq_pr hr).mp (hq_pr.dvd_of_dvd_pow hq_dvd)]

private lemma squareDiffGcd_eq_of_dvd_witness {n m : ℕ}
    (hm : m ∣ squareDiffGcd n) (hr₀ : (stdProdRec n).natAbs = m) :
    squareDiffGcd n = m :=
  squareDiffGcd_eq_of_witness
    (fun r ↦ (Int.natCast_dvd_natCast.mpr hm).trans (squareDiffGcd_dvd n r))
    (by rw [squareDiffProd_standardTuple_eq]; exact hr₀)

/-- Exact value `C_1 = 1`. -/
theorem squareDiffGcd_one : squareDiffGcd 1 = 1 :=
  squareDiffGcd_eq_of_dvd_witness (one_dvd _) (by decide)

/-- Exact value `C_2 = 12`. -/
theorem squareDiffGcd_two : squareDiffGcd 2 = 12 := by
  have hm : 2 ^ 2 * 3 ^ 1 ∣ squareDiffGcd 2 := dvd_mul_prime_pow_of_lt
    (dvd_sqGcd_two (n := 2) (e := 2) (padicLowerExp_of_check hc2 3 (by decide))) (by decide)
    (pf_pow (by decide) (by decide))
    (dvd_sqGcd_three (n := 2) (e := 1) (padicLowerExp_of_check hc3 3 (by decide)))
  exact squareDiffGcd_eq_of_dvd_witness (by simpa using hm) (by decide)

private lemma dvd_step23 (n e2 e3 : ℕ) (h2 : 2 ^ e2 ∣ squareDiffGcd n)
    (h3 : 3 ^ e3 ∣ squareDiffGcd n) : 2 ^ e2 * 3 ^ e3 ∣ squareDiffGcd n :=
  dvd_mul_prime_pow_of_lt h2 (by decide) (pf_pow (by decide) (by decide)) h3

private lemma pf_23 {e2 e3 p : ℕ} (hp2 : 2 < p) (hp3 : 3 < p) :
    ∀ q ∈ (2 ^ e2 * 3 ^ e3).primeFactors, q < p :=
  pf_mul (pf_pow (by decide) hp2) (pf_pow (by decide) hp3)

/-- Exact value `C_3 = 2^5 * 3^3 * 5`. -/
theorem squareDiffGcd_three : squareDiffGcd 3 = 2 ^ 5 * 3 ^ 3 * 5 := by
  have h23 := dvd_step23 3 5 3
    (dvd_sqGcd_two (padicLowerExp_of_check hc2 4 (by decide)))
    (dvd_sqGcd_three (padicLowerExp_of_check hc3 4 (by decide)))
  have hm := dvd_mul_prime_pow_of_lt h23 (by decide) (pf_23 (by decide) (by decide))
    (dvd_sqGcd_odd 5 (by decide) (by decide) (n := 3) (e := 1)
      (padicLowerExp_of_check hcC2 4 (by decide)))
  exact squareDiffGcd_eq_of_dvd_witness (by simpa using hm) (by decide)

/-- Exact value `C_4 = 2^11 * 3^5 * 5^2 * 7`. -/
theorem squareDiffGcd_four : squareDiffGcd 4 = 2 ^ 11 * 3 ^ 5 * 5 ^ 2 * 7 := by
  have h23 := dvd_step23 4 11 5
    (dvd_sqGcd_two (padicLowerExp_of_check hc2 5 (by decide)))
    (dvd_sqGcd_three (padicLowerExp_of_check hc3 5 (by decide)))
  have h235 := dvd_mul_prime_pow_of_lt h23 (by decide) (pf_23 (by decide) (by decide))
    (dvd_sqGcd_odd 5 (by decide) (by decide) (n := 4) (e := 2)
      (padicLowerExp_of_check hcC2 5 (by decide)))
  have hm := dvd_mul_prime_pow_of_lt h235 (by decide)
    (pf_mul (pf_23 (by decide) (by decide)) (pf_pow (by decide) (by decide)))
    (dvd_sqGcd_odd 7 (by decide) (by decide) (n := 4) (e := 1)
      (padicLowerExp_of_check hcC3 5 (by decide)))
  exact squareDiffGcd_eq_of_dvd_witness (by simpa using hm) (by decide)

/-- Exact value `C_5 = 2^18 * 3^9 * 5^4 * 7^2`. -/
theorem squareDiffGcd_five : squareDiffGcd 5 = 2 ^ 18 * 3 ^ 9 * 5 ^ 4 * 7 ^ 2 := by
  have h23 := dvd_step23 5 18 9
    (dvd_sqGcd_two (padicLowerExp_of_check hc2 6 (by decide)))
    (dvd_sqGcd_three (padicLowerExp_of_check hc3 6 (by decide)))
  have h235 := dvd_mul_prime_pow_of_lt h23 (by decide) (pf_23 (by decide) (by decide))
    (dvd_sqGcd_odd 5 (by decide) (by decide) (n := 5) (e := 4)
      (padicLowerExp_of_check hcC2 6 (by decide)))
  have hm := dvd_mul_prime_pow_of_lt h235 (by decide)
    (pf_mul (pf_23 (by decide) (by decide)) (pf_pow (by decide) (by decide)))
    (dvd_sqGcd_odd 7 (by decide) (by decide) (n := 5) (e := 2)
      (padicLowerExp_of_check hcC3 6 (by decide)))
  exact squareDiffGcd_eq_of_dvd_witness hm (by decide)

/-- Exact value `C_6 = 2^27 * 3^14 * 5^6 * 7^3 * 11`. -/
theorem squareDiffGcd_six : squareDiffGcd 6 = 2 ^ 27 * 3 ^ 14 * 5 ^ 6 * 7 ^ 3 * 11 := by
  have h23 := dvd_step23 6 27 14
    (dvd_sqGcd_two (padicLowerExp_of_check hc2 7 (by decide)))
    (dvd_sqGcd_three (padicLowerExp_of_check hc3 7 (by decide)))
  have h235 := dvd_mul_prime_pow_of_lt h23 (by decide) (pf_23 (by decide) (by decide))
    (dvd_sqGcd_odd 5 (by decide) (by decide) (n := 6) (e := 6)
      (padicLowerExp_of_check hcC2 7 (by decide)))
  have hpf7 : ∀ q ∈ (2 ^ 27 * 3 ^ 14 * 5 ^ 6).primeFactors, q < 7 :=
    pf_mul (pf_23 (by decide) (by decide)) (pf_pow (by decide) (by decide))
  have h2357 := dvd_mul_prime_pow_of_lt h235 (by decide) hpf7
    (dvd_sqGcd_odd 7 (by decide) (by decide) (n := 6) (e := 3)
      (padicLowerExp_of_check hcC3 7 (by decide)))
  have hm := dvd_mul_prime_pow_of_lt h2357 (by decide)
    (pf_mul (fun q hq ↦ lt_trans (hpf7 q hq) (by decide)) (pf_pow (by decide) (by decide)))
    (dvd_sqGcd_odd 11 (by decide) (by decide) (n := 6) (e := 1)
      (padicLowerExp_of_check hcC5 7 (by decide)))
  exact squareDiffGcd_eq_of_dvd_witness (by simpa using hm) (by decide)

/-- Exact value `C_7 = 2^37 * 3^19 * 5^8 * 7^5 * 11^2 * 13`. -/
theorem squareDiffGcd_seven :
    squareDiffGcd 7 = 2 ^ 37 * 3 ^ 19 * 5 ^ 8 * 7 ^ 5 * 11 ^ 2 * 13 := by
  have h23 := dvd_step23 7 37 19
    (dvd_sqGcd_two (padicLowerExp_of_check hc2 8 (by decide)))
    (dvd_sqGcd_three (padicLowerExp_of_check hc3 8 (by decide)))
  have h235 := dvd_mul_prime_pow_of_lt h23 (by decide) (pf_23 (by decide) (by decide))
    (dvd_sqGcd_odd 5 (by decide) (by decide) (n := 7) (e := 8)
      (padicLowerExp_of_check hcC2 8 (by decide)))
  have hpf7 : ∀ q ∈ (2 ^ 37 * 3 ^ 19 * 5 ^ 8).primeFactors, q < 7 :=
    pf_mul (pf_23 (by decide) (by decide)) (pf_pow (by decide) (by decide))
  have h2357 := dvd_mul_prime_pow_of_lt h235 (by decide) hpf7
    (dvd_sqGcd_odd 7 (by decide) (by decide) (n := 7) (e := 5)
      (padicLowerExp_of_check hcC3 8 (by decide)))
  have hpf11 : ∀ q ∈ (2 ^ 37 * 3 ^ 19 * 5 ^ 8 * 7 ^ 5).primeFactors, q < 11 :=
    pf_mul (fun q hq ↦ lt_trans (hpf7 q hq) (by decide)) (pf_pow (by decide) (by decide))
  have h235711 := dvd_mul_prime_pow_of_lt h2357 (by decide) hpf11
    (dvd_sqGcd_odd 11 (by decide) (by decide) (n := 7) (e := 2)
      (padicLowerExp_of_check hcC5 8 (by decide)))
  have hm := dvd_mul_prime_pow_of_lt h235711 (by decide)
    (pf_mul (fun q hq ↦ lt_trans (hpf11 q hq) (by decide)) (pf_pow (by decide) (by decide)))
    (dvd_sqGcd_odd 13 (by decide) (by decide) (n := 7) (e := 1)
      (padicLowerExp_of_check hcC6 8 (by decide)))
  exact squareDiffGcd_eq_of_dvd_witness (by simpa using hm) (by decide)

end PadicLowerBoundsAndExactValues

end Papers.arxiv_2506_04177
