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

import Mathlib.Tactic

/-!
# Basic 2-Dissection Identities and the 3-Dissection of $\psi(q)$

Formalization of the basic $2$-dissection identities (Eq. (2.6), Eq. (2.7),
Eq. (2.14), Eq. (2.9), repaired Eq. (2.11), and Eq. (2.10)), together with
the Jacobi triple product evaluation `f(X, X^2)` and the $3$-dissection Eq. (2.19) of
$\psi(q)$, from Section 2 of K. C. Ajeyakashi, H. S. Sumanth Bharadwaj, and S. Chandankumar,
*Extending Recent Congruence Results on $t$-Schur Overpartitions* (`arXiv:2508.16346v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_16346.pentagonalSeries_sq_mul_dissect_two`,
  `Papers.arxiv_2508_16346.pentagonalSeries_sq_dissect_two` (Eq. (2.6)).
- `Papers.arxiv_2508_16346.pentagonalSeries_sq_mul_inv_dissect_two`,
  `Papers.arxiv_2508_16346.ringInverse_pentagonalSeries_sq_dissect_two` (Eq. (2.7)).
- `Papers.arxiv_2508_16346.ringInverse_pentagonalSeries_mul_expand_three_dissect_two`
  (Eq. (2.14)),
  `Papers.arxiv_2508_16346.pentagonalSeries_mul_expand_three_dissect_two`.
- `Papers.arxiv_2508_16346.expand_three_pentagonalSeries_cube_mul_inv_dissect_two`
  (Eq. (2.9)).
- `Papers.arxiv_2508_16346.pentagonalSeries_cube_mul_inv_expand_three_dissect_two`
  (repaired Eq. (2.11)), `Papers.arxiv_2508_16346.gr_literal_false`.
- `Papers.arxiv_2508_16346.expand_three_pentagonalSeries_mul_inv_cube_dissect_two`
  (Eq. (2.10)).
- `Papers.arxiv_2508_16346.ramanujanF_X_X_sq`,
  `Papers.arxiv_2508_16346.ramanujanPsi_dissect_three_eq` (Eq. (2.19)).

## Source correspondence

- `t-_Schur_Overpartions.tex`, Section 2 (`Preliminaries`,
  lines 188–215, 217–223, 249–251, 283–288): Eq. (2.6), Eq. (2.7), Eq. (2.9),
  Eq. (2.11), Eq. (2.10), Eq. (2.14), and Eq. (2.19).

## Formalization Notes

- Eq. (2.11) (line 219) prints $f_4^2$ instead of $f_4$ in the second denominator
  (`gr_literal_false` shows mismatch at $q^5$: cleared-denominator $6 \ne 3$, corresponding
  to uncleared $0 \ne -3$). Repaired in `pentagonalSeries_cube_mul_inv_expand_three_dissect_two`.
-/

public section

open QAnalogue
open PowerSeries (X C expand rescale pentagonalSeries ramanujanPhi ramanujanPsi)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2508_16346

/-! ### Private Algebraic Helpers -/

private noncomputable def pser (R : Type*) [CommRing R] (k : ℕ) [NeZero k] : R⟦X⟧ :=
  expand k (NeZero.ne k) (pentagonalSeries R)

private lemma pser_def (R : Type*) [CommRing R] (k : ℕ) [NeZero k] :
    pser R k = expand k (NeZero.ne k) (pentagonalSeries R) := rfl

private lemma pser_one (R : Type*) [CommRing R] : pser R 1 = pentagonalSeries R := by
  simp [pser_def]

private lemma isUnit_pser {R : Type*} [CommRing R] (k : ℕ) [NeZero k] : IsUnit (pser R k) := by
  rw [pser_def]; exact isUnit_expand_E k

private lemma rescale_neg_one_pser_even {R : Type*} [CommRing R] (k : ℕ) [NeZero k]
    (hk : Even k) : rescale (-1 : R) (pser R k) = pser R k := by
  rw [pser_def, rescale_neg_one_expand_even (NeZero.ne k) hk]

private lemma expand_four_ramanujanPhi_mul (R : Type*) [CommRing R] :
    expand 4 (NeZero.ne 4) (ramanujanPhi R) *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
        expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 =
      expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 5 := by
  have h := congrArg (expand 4 (NeZero.ne 4))
    (PowerSeries.ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := R))
  rwa [map_mul, map_mul, map_pow, map_pow, map_pow,
    expand_expand_eq' (NeZero.ne 4) (NeZero.ne 4),
    expand_expand_eq' (NeZero.ne 4) (NeZero.ne 2)] at h

private lemma expand_E_mul_expand_psi (R : Type*) [CommRing R] (k : ℕ) [NeZero k] :
    expand k (NeZero.ne k) (pentagonalSeries R) * expand k (NeZero.ne k) (ramanujanPsi R) =
      expand (2 * k) (NeZero.ne (2 * k)) (pentagonalSeries R) ^ 2 := by
  have h := congrArg (expand k (NeZero.ne k))
    (PowerSeries.pentagonalSeries_mul_ramanujanPsi (R := R))
  rwa [map_mul, map_pow, expand_mul_comm' (NeZero.ne k) (NeZero.ne 2)] at h

private lemma expand_phi_mul_expand_E (R : Type*) [CommRing R] (k : ℕ) [NeZero k] :
    expand k (NeZero.ne k) (ramanujanPhi R) *
        expand k (NeZero.ne k) (pentagonalSeries R) ^ 2 *
        expand (4 * k) (NeZero.ne (4 * k)) (pentagonalSeries R) ^ 2 =
      expand (2 * k) (NeZero.ne (2 * k)) (pentagonalSeries R) ^ 5 := by
  have h := congrArg (expand k (NeZero.ne k))
    (PowerSeries.ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := R))
  rwa [map_mul, map_mul, map_pow, map_pow, map_pow,
    expand_mul_comm' (NeZero.ne k) (NeZero.ne 4),
    expand_mul_comm' (NeZero.ne k) (NeZero.ne 2)] at h

private lemma expand_phi_neg_mul_expand_E (R : Type*) [CommRing R] (k : ℕ) [NeZero k] :
    expand k (NeZero.ne k) (rescale (-1 : R) (ramanujanPhi R)) *
        expand (2 * k) (NeZero.ne (2 * k)) (pentagonalSeries R) =
      expand k (NeZero.ne k) (pentagonalSeries R) ^ 2 := by
  have h := congrArg (expand k (NeZero.ne k)) (rescale_neg_one_ramanujanPhi_mul_expand_two R)
  rwa [map_mul, map_pow, expand_mul_comm' (NeZero.ne k) (NeZero.ne 2)] at h

private lemma rescale_neg_one_expand_three_mul (R : Type*) [CommRing R] :
    rescale (-1 : R) (expand 3 (NeZero.ne 3) (pentagonalSeries R)) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 :=
  rescale_neg_one_expand_odd_mul (R := R) ⟨1, rfl⟩ (NeZero.ne 3)

private lemma expand_four_sub_expand_eight_psi (R : Type*) [CommRing R] :
    rescale (-1 : R) (ramanujanPhi R) =
      expand 4 (NeZero.ne 4) (ramanujanPhi R) -
        2 * (X * expand 8 (NeZero.ne 8) (ramanujanPsi R)) := by
  have hphi := congrArg (rescale (-1 : R)) (PowerSeries.ramanujanPhi_eq_expand_four_add (R := R))
  rw [map_add, rescale_neg_one_expand_even (NeZero.ne 4) ⟨2, rfl⟩,
    map_nsmul, nsmul_eq_mul, Nat.cast_ofNat, map_mul, PowerSeries.rescale_X, map_neg, map_one,
    neg_one_mul, rescale_neg_one_expand_even (NeZero.ne 8) ⟨4, rfl⟩] at hphi
  rw [hphi]; ring

/-! ### Exact Low-Degree Coefficient Evaluators -/

private def pentSign (k : ℤ) : ℤ := if k % 2 = 0 then 1 else -1

private lemma negOnePow_eq_pentSign (k : ℤ) : (k.negOnePow : ℤ) = pentSign k := by
  unfold pentSign
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : (m + m) % 2 = 0 := by omega
    rw [show m + m = 2 * m by ring, Int.negOnePow_two_mul]; simp
  · have hm : ¬ ((2 * m + 1) % 2 = 0) := by omega
    rw [Int.negOnePow_add, Int.negOnePow_two_mul, one_mul, Int.negOnePow_one]; simp

private def pentCoeff (n : ℕ) : ℤ :=
  ((List.range (2 * n + 3)).map (fun j : ℕ ↦ (j : ℤ) - (n : ℤ) - 1)).foldl
    (fun acc k ↦ if (k * (3 * k - 1) / 2).toNat = n then acc + pentSign k else acc) 0

private lemma coeff_pentagonalSeries_eq_pentCoeff (n : ℕ) :
    (pentagonalSeries ℤ).coeff n = pentCoeff n := by
  have hfold : ∀ (L : List ℤ) (a : ℤ),
      L.foldl (fun acc k ↦ if (k * (3 * k - 1) / 2).toNat = n then acc + pentSign k else acc) a =
        a + (L.map (fun k ↦ if (k * (3 * k - 1) / 2).toNat = n then pentSign k else 0)).sum := by
    intro L; induction L with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      split_ifs <;> ring
  unfold pentCoeff; rw [hfold, zero_add]
  have hnod : ((List.range (2 * n + 3)).map (fun j : ℕ ↦ (j : ℤ) - (n : ℤ) - 1)).Nodup :=
    List.nodup_range.map (fun (a b : ℕ) h ↦ by omega)
  have hsum : (((List.range (2 * n + 3)).map (fun j : ℕ ↦ (j : ℤ) - (n : ℤ) - 1)).map
      (fun k ↦ if (k * (3 * k - 1) / 2).toNat = n then pentSign k else 0)).sum =
      ∑ k ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1),
        if pentagonal k = n then pentSign k else 0 := by
    rw [← List.sum_toFinset _ hnod]
    refine Finset.sum_congr ?_ fun k _ ↦ by rw [pentagonal_def]
    ext z; simp only [List.mem_toFinset, List.mem_map, Finset.mem_Icc]
    refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨(z + n + 1).toNat, List.mem_range.mpr (by omega), by omega⟩⟩
    rintro ⟨j, hj, rfl⟩; rw [List.mem_range] at hj; omega
  rw [hsum]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Finset.sum_eq_single k,
      negOnePow_eq_pentSign]
    · simp
    · intro b _ hbk; simp only [ite_eq_right_iff]; intro h
      exact absurd (pentagonal_injective h) hbk
    · intro hnk; exfalso; apply hnk; rw [Finset.mem_Icc]
      have := two_mul_natCast_pentagonal k
      rcases le_or_gt k 0 with hk | hk <;> constructor <;> nlinarith
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hn, Finset.sum_eq_zero]
    intro b _; simp only [ite_eq_right_iff]; intro h; exact absurd ⟨b, h⟩ hn

private def serMul (f g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ((List.range (n + 1)).map (fun i ↦ f i * g (n - i))).sum

private def serPow (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n => serMul (serPow f k) f n

private def serExp (m : ℕ) (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  if m ∣ n then f (n / m) else 0

private lemma coeff_mul_eq_serMul {f g : ℤ⟦X⟧} {cf cg : ℕ → ℤ}
    (hf : ∀ k, f.coeff k = cf k) (hg : ∀ k, g.coeff k = cg k) (n : ℕ) :
    (f * g).coeff n = serMul cf cg n := by
  unfold serMul; rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h1 : (∑ i ∈ Finset.range (n + 1), f.coeff i * g.coeff (n - i)) =
      ∑ i ∈ Finset.range (n + 1), cf i * cg (n - i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hf, hg]
  rw [h1, ← List.sum_toFinset _ List.nodup_range]
  exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl

private lemma coeff_pow_eq_serPow {f : ℤ⟦X⟧} {cf : ℕ → ℤ} (hf : ∀ k, f.coeff k = cf k)
    (k n : ℕ) : (f ^ k).coeff n = serPow cf k n := by
  induction k generalizing n with
  | zero => simp [serPow, PowerSeries.coeff_one]
  | succ k ih => rw [pow_succ]; exact coeff_mul_eq_serMul ih hf n

private lemma coeff_expand_eq_serExp {f : ℤ⟦X⟧} {cf : ℕ → ℤ} {m : ℕ} (hm : m ≠ 0)
    (hf : ∀ k, f.coeff k = cf k) (n : ℕ) :
    (expand m hm f).coeff n = serExp m cf n := by
  unfold serExp; rw [PowerSeries.coeff_expand]; split_ifs <;> simp [hf]

private lemma coeff_X_pow_mul_ser {f : ℤ⟦X⟧} {cf : ℕ → ℤ} (hf : ∀ k, f.coeff k = cf k)
    (m n : ℕ) : ((X : ℤ⟦X⟧) ^ m * f).coeff n = if m ≤ n then cf (n - m) else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']; split_ifs <;> simp [hf]

/-! ### Basic `2`-Dissections (Eq. (2.6) through Eq. (2.10)) -/

section BasicTwoDissections

/-- Denominator-free `2`-dissection Eq. (2.6) for `f_1^2`:
`f_1^2 * f_4^2 * f_{16}^2 * f_8 = f_2 * f_8^6 - 2 X f_2 * f_4^2 * f_{16}^4`. -/
theorem pentagonalSeries_sq_mul_dissect_two (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
        expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 6 -
        2 * (X * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 4) := by
  simp only [← pser_def]
  calc pentagonalSeries R ^ 2 * pser R 4 ^ 2 * pser R 16 ^ 2 * pser R 8
      = (rescale (-1 : R) (ramanujanPhi R) * pser R 2) * pser R 4 ^ 2 * pser R 16 ^ 2 *
          pser R 8 := by rw [pser_def R 2, rescale_neg_one_ramanujanPhi_mul_expand_two R]
    _ = (expand 4 (NeZero.ne 4) (ramanujanPhi R) -
          2 * (X * expand 8 (NeZero.ne 8) (ramanujanPsi R))) *
          pser R 2 * pser R 4 ^ 2 * pser R 16 ^ 2 * pser R 8 := by
          rw [expand_four_sub_expand_eight_psi R]
    _ = pser R 2 * pser R 8 * (expand 4 (NeZero.ne 4) (ramanujanPhi R) *
          pser R 4 ^ 2 * pser R 16 ^ 2) -
          2 * (X * pser R 2 * pser R 4 ^ 2 * pser R 16 ^ 2 *
            (pser R 8 * expand 8 (NeZero.ne 8) (ramanujanPsi R))) := by ring
    _ = pser R 2 * pser R 8 ^ 6 - 2 * (X * pser R 2 * pser R 4 ^ 2 * pser R 16 ^ 4) := by
          rw [pser_def R 4, pser_def R 16, pser_def R 8, expand_four_ramanujanPhi_mul R,
            expand_E_mul_expand_psi R 8]
          simp only [← pser_def]; ring

/-- `2`-dissection Eq. (2.6) for `f_1^2`:
`f_1^2 = f_2 f_8^5 (f_4^2 f_{16}^2)^{-1} - 2 X f_2 f_{16}^2 f_8^{-1}`. -/
theorem pentagonalSeries_sq_dissect_two (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 5 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
            expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2) -
        2 * (X * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries R))) := by
  simp only [← pser_def]
  have hu24 : IsUnit (pser R 4 ^ 2 * pser R 16 ^ 2) :=
    ((isUnit_pser 4).pow 2).mul ((isUnit_pser 16).pow 2)
  have hu8 : IsUnit (pser R 8) := isUnit_pser 8
  refine (hu24.mul hu8).mul_right_cancel ?_
  calc pentagonalSeries R ^ 2 * (pser R 4 ^ 2 * pser R 16 ^ 2 * pser R 8)
      = pentagonalSeries R ^ 2 * pser R 4 ^ 2 * pser R 16 ^ 2 * pser R 8 := by ring
    _ = pser R 2 * pser R 8 ^ 6 - 2 * (X * pser R 2 * pser R 4 ^ 2 * pser R 16 ^ 4) := by
          simpa only [pser_def] using pentagonalSeries_sq_mul_dissect_two R
    _ = pser R 2 * pser R 8 ^ 5 *
          (pser R 8 * (Ring.inverse (pser R 4 ^ 2 * pser R 16 ^ 2) *
            (pser R 4 ^ 2 * pser R 16 ^ 2))) -
          2 * (X * pser R 2 * pser R 16 ^ 2 *
            (pser R 4 ^ 2 * pser R 16 ^ 2 * (Ring.inverse (pser R 8) * pser R 8))) := by
        rw [Ring.inverse_mul_cancel _ hu24, Ring.inverse_mul_cancel _ hu8]; ring
    _ = _ := by ring

/-- Denominator-free `2`-dissection Eq. (2.7) for `1 / f_1^2`:
`f_1^2 * (f_8^6 + 2 X f_4^2 f_{16}^4) = f_2^5 f_{16}^2 f_8`. -/
theorem pentagonalSeries_sq_mul_inv_dissect_two (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 2 *
        (expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 6 +
          2 * (X * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
            expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 4)) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 5 *
        expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) := by
  have hphi := PowerSeries.ramanujanPhi_eq_expand_four_add (R := R)
  rw [nsmul_eq_mul, Nat.cast_ofNat] at hphi
  simp only [← pser_def]
  calc pentagonalSeries R ^ 2 * (pser R 8 ^ 6 + 2 * (X * pser R 4 ^ 2 * pser R 16 ^ 4))
      = pentagonalSeries R ^ 2 *
          (pser R 8 * (expand 4 (NeZero.ne 4) (ramanujanPhi R) * pser R 4 ^ 2 * pser R 16 ^ 2) +
            2 * (X * pser R 4 ^ 2 * pser R 16 ^ 2 *
              (pser R 8 * expand 8 (NeZero.ne 8) (ramanujanPsi R)))) := by
          rw [pser_def R 4, pser_def R 16, pser_def R 8, expand_four_ramanujanPhi_mul R,
            expand_E_mul_expand_psi R 8]
          simp only [← pser_def]; ring
    _ = ((expand 4 (NeZero.ne 4) (ramanujanPhi R) +
          2 * (X * expand 8 (NeZero.ne 8) (ramanujanPsi R))) *
          pentagonalSeries R ^ 2 * pser R 4 ^ 2) * pser R 16 ^ 2 * pser R 8 := by ring
    _ = pser R 2 ^ 5 * pser R 16 ^ 2 * pser R 8 := by
          rw [← hphi, pser_def R 4, pser_def R 2,
            PowerSeries.ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq]

/-- `2`-dissection Eq. (2.7) for `1 / f_1^2`:
`f_1^{-2} = f_8^5 (f_2^5 f_{16}^2)^{-1} + 2 X f_4^2 f_{16}^2 (f_2^5 f_8)^{-1}`. -/
theorem ringInverse_pentagonalSeries_sq_dissect_two (R : Type*) [CommRing R] :
    Ring.inverse (pentagonalSeries R ^ 2) =
      expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 5 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 5 *
            expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2) +
        2 * (X * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 5 *
            expand 8 (NeZero.ne 8) (pentagonalSeries R))) := by
  simp only [← pser_def]
  have hu1 : IsUnit (pentagonalSeries R ^ 2) := (PowerSeries.isUnit_pentagonalSeries R).pow 2
  have hu2 : IsUnit (pser R 2 ^ 5 * pser R 16 ^ 2) :=
    ((isUnit_pser 2).pow 5).mul ((isUnit_pser 16).pow 2)
  have hu3 : IsUnit (pser R 2 ^ 5 * pser R 8) := ((isUnit_pser 2).pow 5).mul (isUnit_pser 8)
  refine (hu1.mul (hu2.mul hu3)).mul_right_cancel ?_
  calc Ring.inverse (pentagonalSeries R ^ 2) *
        (pentagonalSeries R ^ 2 * (pser R 2 ^ 5 * pser R 16 ^ 2 * (pser R 2 ^ 5 * pser R 8)))
      = (Ring.inverse (pentagonalSeries R ^ 2) * pentagonalSeries R ^ 2) *
          (pser R 2 ^ 5 * pser R 16 ^ 2 * (pser R 2 ^ 5 * pser R 8)) := by ring
    _ = (pser R 2 ^ 5 * pser R 16 ^ 2 * pser R 8) * pser R 2 ^ 5 := by
        rw [Ring.inverse_mul_cancel _ hu1]; ring
    _ = pentagonalSeries R ^ 2 * (pser R 8 ^ 6 + 2 * (X * pser R 4 ^ 2 * pser R 16 ^ 4)) *
          pser R 2 ^ 5 := by
        simpa only [pser_def] using congrArg (· * pser R 2 ^ 5)
          (pentagonalSeries_sq_mul_inv_dissect_two R).symm
    _ = (pser R 8 ^ 5 *
          (Ring.inverse (pser R 2 ^ 5 * pser R 16 ^ 2) * (pser R 2 ^ 5 * pser R 16 ^ 2))) *
          (pentagonalSeries R ^ 2 * pser R 8 * pser R 2 ^ 5) +
        2 * (X * pser R 4 ^ 2 * pser R 16 ^ 2 *
          (Ring.inverse (pser R 2 ^ 5 * pser R 8) * (pser R 2 ^ 5 * pser R 8))) *
          (pentagonalSeries R ^ 2 * pser R 2 ^ 5 * pser R 16 ^ 2) := by
        rw [Ring.inverse_mul_cancel _ hu2, Ring.inverse_mul_cancel _ hu3]; ring
    _ = _ := by ring

/-- `2`-dissection Eq. (2.14) for `1 / (f_1 f_3)`:
`(f_1 f_3)^{-1} = f_8^2 f_{12}^5 (f_2^2 f_4 f_6^4 f_{24}^2)^{-1}`
`+ X f_4^5 f_{24}^2 (f_2^4 f_6^2 f_8^2 f_{12})^{-1}`. -/
theorem ringInverse_pentagonalSeries_mul_expand_three_dissect_two (R : Type*) [CommRing R] :
    Ring.inverse (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R)) =
      expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 5 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
            expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 2) +
        X * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 5 *
          expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
            expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R)) := by
  simp only [← pser_def]
  refine ringInverse_eq_add_ringInverse
    ((PowerSeries.isUnit_pentagonalSeries R).mul (isUnit_pser 3))
    ((((isUnit_pser 2).pow 2).mul (isUnit_pser 4)).mul ((isUnit_pser 6).pow 4) |>.mul
      ((isUnit_pser 24).pow 2))
    ((((isUnit_pser 2).pow 4).mul ((isUnit_pser 6).pow 2)).mul ((isUnit_pser 8).pow 2) |>.mul
      (isUnit_pser 12)) ?_
  calc (pser R 2 ^ 2 * pser R 4 * pser R 6 ^ 4 * pser R 24 ^ 2) *
        (pser R 2 ^ 4 * pser R 6 ^ 2 * pser R 8 ^ 2 * pser R 12)
      = (pentagonalSeries R * ramanujanPsi R) *
          (pser R 3 * expand 3 (NeZero.ne 3) (ramanujanPsi R)) *
          (pser R 2 ^ 4 * pser R 4 * pser R 6 ^ 4 * pser R 8 ^ 2 * pser R 12 * pser R 24 ^ 2) := by
          rw [PowerSeries.pentagonalSeries_mul_ramanujanPsi, pser_def R 3,
            expand_E_mul_expand_psi R 3]
          simp only [← pser_def]; ring
    _ = (pentagonalSeries R * pser R 3) *
          ((ramanujanPsi R * expand 3 (NeZero.ne 3) (ramanujanPsi R)) *
          (pser R 2 ^ 4 * pser R 4 * pser R 6 ^ 4 * pser R 8 ^ 2 * pser R 12 * pser R 24 ^ 2)) := by
          ring
    _ = (pentagonalSeries R * pser R 3) *
          ((expand 6 (NeZero.ne 6) (ramanujanPhi R) * pser R 6 ^ 2 * pser R 24 ^ 2) *
            (pser R 4 * expand 4 (NeZero.ne 4) (ramanujanPsi R)) *
            pser R 2 ^ 4 * pser R 6 ^ 2 * pser R 8 ^ 2 * pser R 12 +
          X * (expand 2 (NeZero.ne 2) (ramanujanPhi R) * pser R 2 ^ 2 * pser R 8 ^ 2) *
            (pser R 12 * expand 12 (NeZero.ne 12) (ramanujanPsi R)) *
            pser R 2 ^ 2 * pser R 4 * pser R 6 ^ 4 * pser R 24 ^ 2) := by
          rw [ramanujanPsi_mul_expand_three_ramanujanPsi]; ring
    _ = _ := by
          simp only [pser_def]
          rw [expand_phi_mul_expand_E R 6, expand_E_mul_expand_psi R 4,
            expand_phi_mul_expand_E R 2, expand_E_mul_expand_psi R 12]
          simp only [← pser_def]; ring

private lemma cleared_two_dissect_alg {M : Type*} [CommRing M]
    (E1 E2 E3 E4 E6 E8 E12 E24 N1 N3 x iN13 iA iB : M)
    (huN13 : IsUnit (N1 * N3)) (hu2 : IsUnit E2) (hu4 : IsUnit E4)
    (hu6 : IsUnit E6) (hu12 : IsUnit E12)
    (hiN13 : iN13 * (N1 * N3) = 1)
    (hiA : iA * (E2 ^ 2 * E4 * E6 ^ 4 * E24 ^ 2) = 1)
    (hiB : iB * (E2 ^ 4 * E6 ^ 2 * E8 ^ 2 * E12) = 1)
    (h13' : iN13 = E8 ^ 2 * E12 ^ 5 * iA - x * E4 ^ 5 * E24 ^ 2 * iB)
    (hN13_mul : (N1 * N3) * (E1 * E3) * (E4 * E12) = E2 ^ 3 * E6 ^ 3) :
    (E1 * E3) * ((E4 ^ 2 * E6 * E24 ^ 2) * (E2 * E8 ^ 2 * E12 ^ 2)) =
      E2 ^ 2 * E8 ^ 4 * E12 ^ 6 - x * E4 ^ 6 * E6 ^ 2 * E24 ^ 4 := by
  let A := E2 ^ 2 * E4 * E6 ^ 4 * E24 ^ 2
  let B := E2 ^ 4 * E6 ^ 2 * E8 ^ 2 * E12
  have hmid : (N1 * N3) * (E8 ^ 2 * E12 ^ 5 * B - x * E4 ^ 5 * E24 ^ 2 * A) = A * B := by
    have hmul := congrArg (· * (N1 * N3 * A * B)) h13'
    have hL : iN13 * (N1 * N3 * A * B) = A * B := by
      calc iN13 * (N1 * N3 * A * B) = (iN13 * (N1 * N3)) * (A * B) := by ring
        _ = A * B := by rw [hiN13, one_mul]
    have hR : (E8 ^ 2 * E12 ^ 5 * iA - x * E4 ^ 5 * E24 ^ 2 * iB) * (N1 * N3 * A * B) =
        (N1 * N3) * (E8 ^ 2 * E12 ^ 5 * B - x * E4 ^ 5 * E24 ^ 2 * A) := by
      calc _ = (N1 * N3) * (E8 ^ 2 * E12 ^ 5 * B * (iA * A) -
              x * E4 ^ 5 * E24 ^ 2 * A * (iB * B)) := by ring
        _ = _ := by rw [hiA, hiB]; ring
    rw [hL, hR] at hmul; exact hmul.symm
  refine (huN13.mul (((hu2.pow 2).mul (hu6.pow 2)).mul (hu4.mul hu12))).mul_left_cancel ?_
  calc _
      = ((N1 * N3) * (E1 * E3) * (E4 * E12)) *
          (E2 ^ 3 * E4 ^ 2 * E6 ^ 3 * E8 ^ 2 * E12 ^ 2 * E24 ^ 2) := by ring
    _ = E2 ^ 6 * E4 ^ 2 * E6 ^ 6 * E8 ^ 2 * E12 ^ 2 * E24 ^ 2 := by rw [hN13_mul]; ring
    _ = (A * B) * (E4 * E12) := by dsimp only [A, B]; ring
    _ = ((N1 * N3) * (E8 ^ 2 * E12 ^ 5 * B - x * E4 ^ 5 * E24 ^ 2 * A)) * (E4 * E12) := by
          rw [← hmid]
    _ = _ := by dsimp only [A, B]; ring

/-- Denominator-free `2`-dissection for `f_1 f_3` obtained directly by clearing denominators from
`ringInverse_pentagonalSeries_mul_expand_three_dissect_two` at `-X`:
`(f_1 f_3) * (f_4^2 f_6 f_{24}^2) * (f_2 f_8^2 f_{12}^2)`
`= f_2^2 f_8^4 f_{12}^6 - X f_4^6 f_6^2 f_{24}^4`. -/
theorem pentagonalSeries_mul_expand_three_cleared_dissect_two (R : Type*) [CommRing R] :
    (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R)) *
        ((expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 2) *
        (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2)) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 4 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 6 -
        X * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 6 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 4 := by
  simp only [← pser_def]
  let E1 := pentagonalSeries R
  let E2 := pser R 2; let E3 := pser R 3; let E4 := pser R 4
  let E6 := pser R 6; let E8 := pser R 8; let E12 := pser R 12; let E24 := pser R 24
  let N1 := rescale (-1 : R) E1
  let N3 := rescale (-1 : R) E3
  let A := E2 ^ 2 * E4 * E6 ^ 4 * E24 ^ 2
  let B := E2 ^ 4 * E6 ^ 2 * E8 ^ 2 * E12
  have huA : IsUnit A :=
    (((isUnit_pser 2).pow 2).mul (isUnit_pser 4)).mul ((isUnit_pser 6).pow 4) |>.mul
      ((isUnit_pser 24).pow 2)
  have huB : IsUnit B :=
    (((isUnit_pser 2).pow 4).mul ((isUnit_pser 6).pow 2)).mul ((isUnit_pser 8).pow 2) |>.mul
      (isUnit_pser 12)
  have huN13 : IsUnit (N1 * N3) :=
    ((PowerSeries.isUnit_pentagonalSeries R).map _).mul ((isUnit_pser (R := R) 3).map _)
  have hresA : rescale (-1 : R) A = A := by
    dsimp only [A, E2, E4, E6, E24]
    simp only [map_mul, map_pow,
      rescale_neg_one_pser_even 2 (by decide), rescale_neg_one_pser_even 4 (by decide),
      rescale_neg_one_pser_even 6 (by decide), rescale_neg_one_pser_even 24 (by decide)]
  have hresB : rescale (-1 : R) B = B := by
    dsimp only [B, E2, E6, E8, E12]
    simp only [map_mul, map_pow,
      rescale_neg_one_pser_even 2 (by decide), rescale_neg_one_pser_even 6 (by decide),
      rescale_neg_one_pser_even 8 (by decide), rescale_neg_one_pser_even 12 (by decide)]
  have h13 := congrArg (rescale (-1 : R))
    (ringInverse_pentagonalSeries_mul_expand_three_dissect_two R)
  simp only [← pser_def, map_add, map_mul, map_pow, PowerSeries.rescale_X, map_neg, map_one,
    neg_one_mul] at h13
  rw [map_ringInverse_of_isUnit _ ((PowerSeries.isUnit_pentagonalSeries R).mul (isUnit_pser 3)),
    map_mul (rescale (-1 : R)) (pentagonalSeries R) (pser R 3),
    map_ringInverse_of_isUnit _ huA, map_ringInverse_of_isUnit _ huB, hresA, hresB,
    rescale_neg_one_pser_even 4 (by decide), rescale_neg_one_pser_even 8 (by decide),
    rescale_neg_one_pser_even 12 (by decide), rescale_neg_one_pser_even 24 (by decide)] at h13
  have h13' : Ring.inverse (N1 * N3) =
      E8 ^ 2 * E12 ^ 5 * Ring.inverse A - X * E4 ^ 5 * E24 ^ 2 * Ring.inverse B := by
    rw [neg_mul, neg_mul, neg_mul, ← sub_eq_add_neg] at h13; exact h13
  have hN13_mul : (N1 * N3) * (E1 * E3) * (E4 * E12) = E2 ^ 3 * E6 ^ 3 := by
    calc (N1 * N3) * (E1 * E3) * (E4 * E12)
        = (N1 * E1 * E4) * (N3 * E3 * E12) := by ring
      _ = E2 ^ 3 * E6 ^ 3 := by
          simp only [N1, N3, E1, E2, E3, E4, E6, E12, pser_def]
          rw [rescale_neg_one_pentagonalSeries_mul, rescale_neg_one_expand_three_mul]
  exact cleared_two_dissect_alg E1 E2 E3 E4 E6 E8 E12 E24 N1 N3 X
    (Ring.inverse (N1 * N3)) (Ring.inverse A) (Ring.inverse B)
    huN13 (isUnit_pser 2) (isUnit_pser 4) (isUnit_pser 6) (isUnit_pser 12)
    (Ring.inverse_mul_cancel _ huN13) (Ring.inverse_mul_cancel _ huA)
    (Ring.inverse_mul_cancel _ huB) h13' hN13_mul

/-- `2`-dissection for `f_1 f_3`:
`f_1 f_3 = f_2 f_8^2 f_{12}^4 (f_4^2 f_6 f_{24}^2)^{-1}`
`- X f_4^4 f_6 f_{24}^2 (f_2 f_8^2 f_{12}^2)^{-1}`. -/
theorem pentagonalSeries_mul_expand_three_dissect_two (R : Type*) [CommRing R] :
    pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 4 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) *
            expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 2) -
        X * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
            expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2) := by
  simp only [← pser_def]
  rw [← mul_one (pentagonalSeries R * pser R 3), ← Ring.inverse_one, sub_eq_add_neg, ← neg_mul]
  refine mul_ringInverse_eq_add_ringInverse isUnit_one
    ((((isUnit_pser 4).pow 2).mul (isUnit_pser 6)).mul ((isUnit_pser 24).pow 2))
    (((isUnit_pser 2).mul ((isUnit_pser 8).pow 2)).mul ((isUnit_pser 12).pow 2)) ?_
  have hcl := pentagonalSeries_mul_expand_three_cleared_dissect_two R
  simp only [← pser_def] at hcl
  rw [one_mul, hcl]; ring

/-- `2`-dissection Eq. (2.9) for `f_3^3 / f_1`:
`f_3^3 f_1^{-1} = f_4^3 f_6^2 (f_2^2 f_{12})^{-1} + X f_{12}^3 f_4^{-1}`. -/
theorem expand_three_pentagonalSeries_cube_mul_inv_dissect_two (R : Type*) [CommRing R] :
    expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 * Ring.inverse (pentagonalSeries R) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 3 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R)) +
        X * expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 3 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R)) := by
  refine mul_ringInverse_eq_add_ringInverse (PowerSeries.isUnit_pentagonalSeries R)
    ((isUnit_expand_E_pow 2 2).mul (isUnit_expand_E 12)) (isUnit_expand_E 4) ?_
  calc expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
        (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R))
      = pentagonalSeries R *
          (ramanujanPsi R * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) := by
          rw [← PowerSeries.pentagonalSeries_mul_ramanujanPsi]; ring
    _ = pentagonalSeries R *
          ((expand 6 (NeZero.ne 6) (rescale (-1 : R) (ramanujanPhi R)) *
              expand 12 (NeZero.ne 12) (pentagonalSeries R)) *
              expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 +
            X * (expand 2 (NeZero.ne 2) (rescale (-1 : R) (ramanujanPhi R)) *
              expand 4 (NeZero.ne 4) (pentagonalSeries R)) *
              expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 4) := by
          rw [ramanujanPsi_mul_expand_three_pentagonalSeries_cube]; ring
    _ = _ := by rw [expand_phi_neg_mul_expand_E R 6, expand_phi_neg_mul_expand_E R 2]; ring

/-- Repaired `2`-dissection Eq. (2.11) for `f_1^3 / f_3` (with `f_4` instead of `f_4^2` in the
second denominator):
`f_1^3 f_3^{-1} = f_4^3 f_{12}^{-1} - 3 X f_2^2 f_{12}^3 (f_4 f_6^2)^{-1}`. -/
theorem pentagonalSeries_cube_mul_inv_expand_three_dissect_two (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 3 * Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R)) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 3 *
          Ring.inverse (expand 12 (NeZero.ne 12) (pentagonalSeries R)) -
        3 * (X * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 3 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R) *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2)) := by
  have hneg : ∀ a b : R⟦X⟧,
      a - 3 * (b * Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2)) =
      a + -(3 * b) * Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2) := fun _ _ ↦ by ring
  rw [hneg]
  refine mul_ringInverse_eq_add_ringInverse (isUnit_expand_E 3) (isUnit_expand_E 12)
    ((isUnit_expand_E 4).mul (isUnit_expand_E_pow 6 2)) ?_
  calc pentagonalSeries R ^ 3 * (expand 12 (NeZero.ne 12) (pentagonalSeries R) *
        (expand 4 (NeZero.ne 4) (pentagonalSeries R) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2))
      = expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          (expand 3 (NeZero.ne 3) (ramanujanPsi R) * pentagonalSeries R ^ 3) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) := by
          rw [← expand_E_mul_expand_psi R 3]; ring
    _ = expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          ((expand 6 (NeZero.ne 6) (rescale (-1 : R) (ramanujanPhi R)) *
              expand 12 (NeZero.ne 12) (pentagonalSeries R)) *
              expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 -
            3 * (X * (expand 2 (NeZero.ne 2) (rescale (-1 : R) (ramanujanPhi R)) *
              expand 4 (NeZero.ne 4) (pentagonalSeries R)) *
              expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 4)) := by
          rw [expand_three_ramanujanPsi_mul_pentagonalSeries_cube]; ring
    _ = _ := by rw [expand_phi_neg_mul_expand_E R 6, expand_phi_neg_mul_expand_E R 2]; ring

/-- Counterexample showing the literal Eq. (2.11) denominator `f_4^2 f_6^2` (source line 219)
fails at `q^5`: the cleared-denominator polynomials have `q^5`-coefficients `6 ≠ 3`
(corresponding to `0 ≠ -3` in the uncleared Eq. (2.11)). -/
theorem gr_literal_false :
    ∃ n : ℕ,
      (pentagonalSeries ℤ ^ 3 * expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries ℤ)).coeff n ≠
        (expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) *
          (expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 5 *
              expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 2 -
            3 * (X * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 *
              expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) ^ 4))).coeff n := by
  refine ⟨5, ?_⟩
  have hL : (pentagonalSeries ℤ ^ 3 * expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 2 *
        expand 12 (NeZero.ne 12) (pentagonalSeries ℤ)).coeff 5 =
      serMul (serMul (serMul (serPow pentCoeff 3) (serPow (serExp 4 pentCoeff) 2))
        (serPow (serExp 6 pentCoeff) 2)) (serExp 12 pentCoeff) 5 :=
    coeff_mul_eq_serMul
      (coeff_mul_eq_serMul
        (coeff_mul_eq_serMul (coeff_pow_eq_serPow coeff_pentagonalSeries_eq_pentCoeff 3)
          (coeff_pow_eq_serPow
            (coeff_expand_eq_serExp (NeZero.ne 4) coeff_pentagonalSeries_eq_pentCoeff) 2))
        (coeff_pow_eq_serPow
          (coeff_expand_eq_serExp (NeZero.ne 6) coeff_pentagonalSeries_eq_pentCoeff) 2))
      (coeff_expand_eq_serExp (NeZero.ne 12) coeff_pentagonalSeries_eq_pentCoeff) 5
  have hR : (expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) *
        (expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 5 *
            expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 2 -
          3 * (X * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) ^ 4))).coeff 5 =
      serMul (serExp 3 pentCoeff) (fun k ↦
        serMul (serPow (serExp 4 pentCoeff) 5) (serPow (serExp 6 pentCoeff) 2) k -
          3 * serMul (fun j ↦ if 1 ≤ j then serPow (serExp 2 pentCoeff) 2 (j - 1) else 0)
            (serPow (serExp 12 pentCoeff) 4) k) 5 := by
    refine coeff_mul_eq_serMul
      (coeff_expand_eq_serExp (NeZero.ne 3) coeff_pentagonalSeries_eq_pentCoeff) (fun k ↦ ?_) 5
    rw [map_sub, coeff_mul_eq_serMul
        (coeff_pow_eq_serPow
          (coeff_expand_eq_serExp (NeZero.ne 4) coeff_pentagonalSeries_eq_pentCoeff) 5)
        (coeff_pow_eq_serPow
          (coeff_expand_eq_serExp (NeZero.ne 6) coeff_pentagonalSeries_eq_pentCoeff) 2),
      show (3 : ℤ⟦X⟧) = C 3 by rfl, PowerSeries.coeff_C_mul]
    congr 2
    refine coeff_mul_eq_serMul (fun j ↦ ?_)
      (coeff_pow_eq_serPow
        (coeff_expand_eq_serExp (NeZero.ne 12) coeff_pentagonalSeries_eq_pentCoeff) 4) k
    simpa only [pow_one] using coeff_X_pow_mul_ser
      (coeff_pow_eq_serPow
        (coeff_expand_eq_serExp (NeZero.ne 2) coeff_pentagonalSeries_eq_pentCoeff) 2) 1 j
  rw [hL, hR]; decide

/-- `2`-dissection Eq. (2.10) for `f_3 / f_1^3`:
`f_3 f_1^{-3} = f_4^6 f_6^3 (f_2^9 f_{12}^2)^{-1} + 3 X f_4^2 f_6 f_{12}^2 f_2^{-7}`. -/
theorem expand_three_pentagonalSeries_mul_inv_cube_dissect_two (R : Type*) [CommRing R] :
    expand 3 (NeZero.ne 3) (pentagonalSeries R) * Ring.inverse (pentagonalSeries R ^ 3) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 6 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 9 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2) +
        3 * (X * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 7)) := by
  have hgr_neg := congrArg (rescale (-1 : R))
    (pentagonalSeries_cube_mul_inv_expand_three_dissect_two R)
  simp only [map_sub, map_mul, map_pow, map_ofNat, PowerSeries.rescale_X, map_neg, map_one,
    neg_one_mul, map_ringInverse_of_isUnit _ (isUnit_expand_E (R := R) 3),
    map_ringInverse_of_isUnit _ (isUnit_expand_E (R := R) 12),
    map_ringInverse_of_isUnit _
      ((isUnit_expand_E (R := R) 4).mul (isUnit_expand_E_pow (R := R) 6 2)),
    rescale_neg_one_expand_even (NeZero.ne 2) ⟨1, rfl⟩,
    rescale_neg_one_expand_even (NeZero.ne 4) ⟨2, rfl⟩,
    rescale_neg_one_expand_even (NeZero.ne 6) ⟨3, rfl⟩,
    rescale_neg_one_expand_even (NeZero.ne 12) ⟨6, rfl⟩] at hgr_neg
  have hadd : ∀ a b : R⟦X⟧,
      a + 3 * (b * Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 7)) =
      a + (3 * b) * Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 7) := fun _ _ ↦ by
    ring
  rw [hadd]
  refine mul_ringInverse_eq_add_ringInverse ((PowerSeries.isUnit_pentagonalSeries R).pow 3)
    ((isUnit_expand_E_pow 2 9).mul (isUnit_expand_E_pow 12 2)) (isUnit_expand_E_pow 2 7) ?_
  simp only [← pser_def]
  let N1 := rescale (-1 : R) (pentagonalSeries R)
  let N3 := rescale (-1 : R) (pser R 3)
  have huN3 : IsUnit N3 := (isUnit_pser (R := R) 3).map _
  have hu12 : IsUnit (pser R 12) := isUnit_pser 12
  have hu46 : IsUnit (pser R 4 * pser R 6 ^ 2) := (isUnit_pser 4).mul ((isUnit_pser 6).pow 2)
  have h1alt : N1 * pentagonalSeries R * pser R 4 = pser R 2 ^ 3 := by
    simp only [N1, pser_def]; exact rescale_neg_one_pentagonalSeries_mul R
  have h3alt : N3 * pser R 3 * pser R 12 = pser R 6 ^ 3 := by
    simp only [N3, pser_def]; exact rescale_neg_one_expand_three_mul R
  have huN3inv : Ring.inverse N3 * N3 = 1 := Ring.inverse_mul_cancel _ huN3
  have hN1_cube : N1 ^ 3 * Ring.inverse N3 =
      pser R 4 ^ 3 * Ring.inverse (pser R 12) +
        3 * (X * pser R 2 ^ 2 * pser R 12 ^ 3 * Ring.inverse (pser R 4 * pser R 6 ^ 2)) := by
    simpa [N1, N3, ← pser_def] using hgr_neg
  calc pser R 3 * (pser R 2 ^ 9 * pser R 12 ^ 2 * pser R 2 ^ 7)
      = pser R 3 * pser R 12 ^ 2 * pser R 2 ^ 7 * (pser R 2 ^ 3) ^ 3 := by ring
    _ = pser R 3 * pser R 12 ^ 2 * pser R 2 ^ 7 *
          (N1 * pentagonalSeries R * pser R 4) ^ 3 := by rw [← h1alt]
    _ = pentagonalSeries R ^ 3 * pser R 4 ^ 3 * pser R 12 * pser R 2 ^ 7 *
          (N1 ^ 3 * (Ring.inverse N3 * N3) * pser R 3 * pser R 12) := by
          rw [huN3inv, mul_one]; ring
    _ = pentagonalSeries R ^ 3 * pser R 4 ^ 3 * pser R 12 * pser R 2 ^ 7 *
          ((N1 ^ 3 * Ring.inverse N3) * (N3 * pser R 3 * pser R 12)) := by ring
    _ = pentagonalSeries R ^ 3 * pser R 2 ^ 7 *
          (pser R 4 ^ 6 * pser R 6 ^ 3 * (Ring.inverse (pser R 12) * pser R 12) +
            3 * (X * pser R 2 ^ 2 * pser R 4 ^ 2 * pser R 6 * pser R 12 ^ 4 *
              (Ring.inverse (pser R 4 * pser R 6 ^ 2) * (pser R 4 * pser R 6 ^ 2)))) := by
          rw [hN1_cube, h3alt]; ring
    _ = _ := by
        rw [Ring.inverse_mul_cancel _ hu12, Ring.inverse_mul_cancel _ hu46]; ring

end BasicTwoDissections

/-! ### Jacobi Triple Product Evaluation and `3`-Dissection of $\psi(q)$ -/

section PsiThreeDissection

/-- Jacobi triple product evaluation `f(X, X^2) = f_2 f_3^2 (f_1 f_6)^{-1}`. -/
theorem ramanujanF_X_X_sq (R : Type*) [CommRing R] :
    ramanujanF (X : R⟦X⟧) (X ^ 2) * pentagonalSeries R *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have hcc1 : PowerSeries.constantCoeff (X : R⟦X⟧) = 0 := PowerSeries.constantCoeff_X
  have hcc2 : PowerSeries.constantCoeff ((X : R⟦X⟧) ^ 2) = 0 := by simp
  have hjtp := PowerSeries.jacobi_triple_product (a := (X : R⟦X⟧)) (b := X ^ 2) hcc1 hcc2
  have hf : ramanujanF (X : R⟦X⟧) (X ^ 2) = ∑' k : ℤ, jacobiTerm (X : R⟦X⟧) (X ^ 2) k :=
    ramanujanF_eq_tsum hcc1 hcc2
  rw [hf, ← hjtp, show (X : R⟦X⟧) * X ^ 2 = X ^ 3 by ring]
  have h3a : (∏' n : ℕ, (1 - ((X : R⟦X⟧) ^ 3) ^ (n + 1))) =
      expand 3 (NeZero.ne 3) (pentagonalSeries R) := by
    rw [PowerSeries.expand_pentagonalSeries_eq_tprod (R := R) (NeZero.ne 3)]
    congr 1; funext n; rw [← pow_mul]
  have h1p : (∏' n : ℕ, (1 + (X : R⟦X⟧) * (X ^ 3) ^ n)) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ 2 * (X ^ 3) ^ n)) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 3))) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1)) := by
    have hsplit := PowerSeries.tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 3)
      (g := fun i : ℕ ↦ 1 + (X : R⟦X⟧) ^ (i + 1)) (fun d ↦ ⟨d + 1, fun i hi ↦ by
        rw [add_sub_cancel_left]; exact pow_dvd_pow (X : R⟦X⟧) (by omega)⟩)
    rw [hsplit, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    congr 1
    congr 1
    · congr 1; funext n; rw [← pow_mul, ← pow_succ']
    · congr 1; funext n; rw [← pow_mul, ← pow_add, show 2 + 3 * n = 3 * n + 1 + 1 by omega]
  have h3p : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 3))) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) := by
    have h := congrArg (expand 3 (NeZero.ne 3))
      (PowerSeries.tprod_one_add_succ_mul_pentagonalSeries (R := R))
    have hmul_c : Multipliable (fun n : ℕ ↦ 1 + (X : R⟦X⟧) ^ (n + 1)) :=
      (PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
        fun d i hi ↦ by
          rw [add_sub_cancel_left]
          exact pow_dvd_pow (X : R⟦X⟧) (by
            have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega)).multipliable
    rw [map_mul, PowerSeries.expand_tprod hmul_c 3 (NeZero.ne 3),
      expand_expand_eq' (NeZero.ne 3) (NeZero.ne 2)] at h
    rw [← h]; congr 2; funext n
    rw [map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul,
      show 3 * (n + 1) = 3 * n + 3 by ring]
  have hu3p : IsUnit (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 3))) := by
    refine PowerSeries.isUnit_iff_constantCoeff.mpr ?_
    have hp := PowerSeries.isUnit_tprod_one_add_mul_pow (R := R)
      (c := (X : R⟦X⟧) ^ 3) (q := (X : R⟦X⟧) ^ 3) (by simp) (by simp)
    have heq : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 3))) =
        ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ 3 * ((X : R⟦X⟧) ^ 3) ^ n) := by
      congr 1; funext n; rw [← pow_mul, ← pow_add, show 3 + 3 * n = 3 * n + 3 by omega]
    rw [heq]; exact PowerSeries.isUnit_iff_constantCoeff.mp hp
  refine hu3p.mul_right_cancel ?_
  calc _ = ((∏' n : ℕ, (1 - ((X : R⟦X⟧) ^ 3) ^ (n + 1))) *
            (((∏' n : ℕ, (1 + (X : R⟦X⟧) * (X ^ 3) ^ n)) *
              (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ 2 * (X ^ 3) ^ n)) *
              (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 3)))) *
            pentagonalSeries R)) * expand 6 (NeZero.ne 6) (pentagonalSeries R) := by ring
    _ = expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) := by
          rw [h3a, h1p, PowerSeries.tprod_one_add_succ_mul_pentagonalSeries]
    _ = _ := by rw [← h3p]; ring

/-- `3`-dissection Eq. (2.19) for `\psi(q) = f_2^2 / f_1`:
`\psi(q) = f_6 f_9^2 (f_3 f_{18})^{-1} + X f_{18}^2 f_9^{-1}`. -/
theorem ramanujanPsi_dissect_three_eq (R : Type*) [CommRing R] :
    ramanujanPsi R =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) *
            expand 18 (NeZero.ne 18) (pentagonalSeries R)) +
        X * expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 9 (NeZero.ne 9) (pentagonalSeries R)) := by
  have h := ramanujanPsi_p_dissect_quot (p := 3) Nat.prime_three (by decide) R
  have hsub : Finset.Icc 0 ((3 - 3) / 2 : ℕ) = {0} := by decide
  rw [hsub, Finset.sum_singleton] at h
  norm_num at h
  have hF3 : ramanujanF ((X : R⟦X⟧) ^ 6) (X ^ 3) =
      expand 3 (NeZero.ne 3) (ramanujanF (X : R⟦X⟧) (X ^ 2)) := by
    rw [ramanujanF_comm, show (X : R⟦X⟧) ^ 6 = (X ^ 3) ^ 2 by ring,
      expand_ramanujanF (NeZero.ne 3) PowerSeries.constantCoeff_X (by simp),
      map_pow, PowerSeries.expand_X]
  have hFx : ramanujanF (X : R⟦X⟧) (X ^ 2) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
        Ring.inverse (pentagonalSeries R * expand 6 (NeZero.ne 6) (pentagonalSeries R)) := by
    have hu := (PowerSeries.isUnit_pentagonalSeries R).mul (isUnit_expand_E (R := R) 6)
    refine hu.mul_right_cancel ?_
    calc ramanujanF (X : R⟦X⟧) (X ^ 2) *
          (pentagonalSeries R * expand 6 (NeZero.ne 6) (pentagonalSeries R))
        = ramanujanF (X : R⟦X⟧) (X ^ 2) * pentagonalSeries R *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) := by ring
      _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 := ramanujanF_X_X_sq R
      _ = _ := by rw [mul_assoc _ (Ring.inverse _), Ring.inverse_mul_cancel _ hu, mul_one]
  have hF3_eval : ramanujanF ((X : R⟦X⟧) ^ 6) (X ^ 3) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R)) := by
    rw [hF3, hFx, map_mul, map_mul, map_pow, expand_expand_eq' (NeZero.ne 3) (NeZero.ne 2),
      expand_expand_eq' (NeZero.ne 3) (NeZero.ne 3),
      map_ringInverse_of_isUnit _
        ((PowerSeries.isUnit_pentagonalSeries R).mul (isUnit_expand_E (R := R) 6)),
      map_mul, expand_expand_eq' (NeZero.ne 3) (NeZero.ne 6)]
  simpa only [pow_zero, one_mul, pow_one, hF3_eval, mul_assoc] using h

end PsiThreeDissection

end Papers.arxiv_2508_16346
