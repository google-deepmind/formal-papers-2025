module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabi Biswas, Nipen Saikia, "Some New
   Congruences and Partition-Theoretic Interpretations for the Coefficients of Some
   Rogers-Ramanujan Type Identities", arXiv:2507.10020v1, https://arxiv.org/abs/2507.10020v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10020.Dissections
public import Papers.arxiv_2507_10020.CuiGuDissections

/-!
# Three-Dissection Identities $\eqref{eq14}$ and $\eqref{eq12}$ of Lemma 2.3 (`arXiv:2507.10020`)

Exact $3$-dissections of $\psi(q) = \ell_2^2 / \ell_1$ and $\ell_3^3 / \ell_1$ from Lemma 2.3 of
Sabi Biswas and Nipen Saikia, *Some New Congruences and Partition-Theoretic Interpretations for the
Coefficients of Some Rogers-Ramanujan Type Identities* (`arXiv:2507.10020`), proved under standard
Lean axioms:

* `\eqref{eq14}` (`ell_two_sq_mul_inv_ell_one_eq_dissect`):
  $\ell_2^2 / \ell_1 = \ell_6 \ell_9^2 / (\ell_3 \ell_{18}) + q \ell_{18}^2 / \ell_9$.
* `\eqref{eq12}` (`ell_three_cube_mul_inv_ell_one_eq_dissect`):
  $\ell_3^3 / \ell_1 = \ell_4^3 \ell_6^2 / (\ell_2^2 \ell_{12}) + q \ell_{12}^3 / \ell_4$.

## Source correspondence

Section 2, Lemma 2.3 (`\eqref{eq12}`, `\eqref{eq14}`) and Section 4 (`\eqref{11}`) of
`Rogers-Ramanujan-identities.tex` (`arXiv:2507.10020`).
-/

@[expose] public section

open PowerSeries QAnalogue
open scoped Finset PowerSeries.WithPiTopology

namespace Papers.arxiv_2507_10020

private lemma neg_one_pow_nat (n : ℕ) : (-1 : ℤ) ^ n = ((n : ℤ).negOnePow : ℤ) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, Int.negOnePow_succ, Units.val_neg, pow_succ', ih]; ring

private lemma neg_one_pow_natAbs (k : ℤ) : (-1 : ℤ) ^ k.natAbs = (k.negOnePow : ℤ) := by
  cases k with
  | ofNat n => rw [Int.ofNat_eq_natCast, Int.natAbs_natCast, neg_one_pow_nat]
  | negSucc n =>
    rw [Int.negSucc_eq, Int.natAbs_neg, ← Nat.cast_succ, Int.natAbs_natCast,
      Int.negOnePow_neg, neg_one_pow_nat]

/-! ### Part 1: Auxiliary $q$-Pochhammer Product Expansions and $\eqref{eq14}$ -/

section Eq14

private lemma multipliable_one_add_X_pow_step {R : Type*} [CommRing R] [TopologicalSpace R]
    {a b : ℕ} (ha : a ≠ 0) :
    Multipliable fun n : ℕ ↦ 1 + (X : R⟦X⟧) ^ (a * n + b) := by
  refine (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
    fun d i hi ↦ ?_).multipliable
  have h1 : d + 1 ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
  have h2 : i ≤ a * i := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero ha)
  rw [add_sub_cancel_left]; exact pow_dvd_pow (X : R⟦X⟧) (by omega)

private lemma expand_tprod_one_add_succ {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {k : ℕ} (hk : k ≠ 0) :
    expand k hk (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (k * (n + 1))) := by
  have hm : Multipliable fun n : ℕ ↦ 1 + (X : R⟦X⟧) ^ (1 * n + 1) :=
    multipliable_one_add_X_pow_step (R := R) one_ne_zero
  simp only [one_mul] at hm
  rw [expand_tprod hm]; congr 1; funext n
  rw [map_add, map_one, map_pow, expand_X, ← pow_mul]

private lemma tprod_one_add_succ_eq_ell_quot (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) =
      ell 2 (NeZero.ne 2) R * Ring.inverse (ell 1 one_ne_zero R) := by
  have hu1 := isUnit_ell 1 one_ne_zero R
  have h1 : ell 1 one_ne_zero R * Ring.inverse (ell 1 one_ne_zero R ^ 2) =
      Ring.inverse (ell 1 one_ne_zero R) := by
    simpa using unit_pow_mul_inv_ge hu1 (by decide : 1 ≤ 2)
  have h := congrArg (· * ell 1 one_ne_zero R) (overpartitionQuot_eq_ell_quot (R := R))
  have hL : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) * Ring.inverse (ell 1 one_ne_zero R) *
      ell 1 one_ne_zero R = ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1)) := by
    rw [mul_assoc, Ring.inverse_mul_cancel _ hu1, mul_one]
  have hR : ell 2 (NeZero.ne 2) R * Ring.inverse (ell 1 one_ne_zero R ^ 2) *
      ell 1 one_ne_zero R = ell 2 (NeZero.ne 2) R * Ring.inverse (ell 1 one_ne_zero R) := by
    rw [mul_assoc, mul_comm (Ring.inverse _) (ell 1 one_ne_zero R), h1]
  rw [hL, hR] at h
  exact h

private lemma tprod_one_add_mul_eq_ell_quot {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {k m : ℕ} (hk : k ≠ 0) (hm : m ≠ 0) (hkm : 2 * k = m) :
    (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (k * (n + 1)))) =
      ell m hm R * Ring.inverse (ell k hk R) := by
  have h := congrArg (expand k hk) (tprod_one_add_succ_eq_ell_quot R)
  rw [map_mul, expand_tprod_one_add_succ hk,
    expand_ringInverse_unit hk (isUnit_ell 1 one_ne_zero R),
    expand_ell_to hk (NeZero.ne 2) hm (by omega) R,
    expand_ell_to hk one_ne_zero hk (mul_one k) R] at h
  exact h

private lemma tprod_one_add_nine_split {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * (n + 1)))) =
      (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * (3 * n + 1)))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * (3 * n + 2)))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * (n + 1)))) := by
  have hdvd : ∀ d, ∃ B, ∀ i, B ≤ i →
      (X : R⟦X⟧) ^ (d + 1) ∣ (1 + (X : R⟦X⟧) ^ (3 * (i + 1))) - 1 := by
    intro d; refine ⟨d + 1, fun i hi ↦ ?_⟩
    rw [add_sub_cancel_left]; exact pow_dvd_pow (X : R⟦X⟧) (by omega)
  rw [tprod_eq_prod_range_tprod_mul_add (R := R) (by decide : 3 ≠ 0) hdvd,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
  have h0 : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * (3 * n + 0 + 1)))) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * (3 * n + 1))) := rfl
  have h1 : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * (3 * n + 1 + 1)))) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * (3 * n + 2))) := rfl
  have h2 : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * (3 * n + 2 + 1)))) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * (n + 1))) :=
    congrArg tprod (funext fun n ↦ by congr 2; ring)
  rw [h0, h1, h2]

private lemma thetaF_X_six_X_cube_eq_ell :
    thetaF ((X : ℤ⟦X⟧) ^ 6) ((X : ℤ⟦X⟧) ^ 3) =
      ell 6 (NeZero.ne 6) ℤ * ell 9 (NeZero.ne 9) ℤ ^ 2 *
        Ring.inverse (ell 3 (NeZero.ne 3) ℤ) * Ring.inverse (ell 18 (NeZero.ne 18) ℤ) := by
  rw [thetaF_eq_tprod (by simp) (by simp),
    show (X : ℤ⟦X⟧) ^ 6 * (X : ℤ⟦X⟧) ^ 3 = (X : ℤ⟦X⟧) ^ 9 by ring]
  have h9 : (∏' n : ℕ, (1 - ((X : ℤ⟦X⟧) ^ 9) ^ (n + 1))) = ell 9 (NeZero.ne 9) ℤ := by
    rw [ell_eq_tprod 9 (NeZero.ne 9)]; exact congrArg tprod (funext fun n ↦ by rw [← pow_mul])
  have hp1 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ 6 * ((X : ℤ⟦X⟧) ^ 9) ^ n)) =
      ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (3 * (3 * n + 2))) :=
    congrArg tprod (funext fun n ↦ by rw [← pow_mul, ← pow_add]; congr 2; ring)
  have hp2 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ 3 * ((X : ℤ⟦X⟧) ^ 9) ^ n)) =
      ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (3 * (3 * n + 1))) :=
    congrArg tprod (funext fun n ↦ by rw [← pow_mul, ← pow_add]; congr 2; ring)
  have hsplit := tprod_one_add_nine_split (R := ℤ)
  rw [tprod_one_add_mul_eq_ell_quot (NeZero.ne 3) (NeZero.ne 6) rfl,
    tprod_one_add_mul_eq_ell_quot (NeZero.ne 9) (NeZero.ne 18) rfl] at hsplit
  rw [h9, hp1, hp2]
  have hu9 := isUnit_ell 9 (NeZero.ne 9) ℤ
  have hu18 := isUnit_ell 18 (NeZero.ne 18) ℤ
  generalize (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (3 * (3 * n + 1)))) = p1 at hsplit ⊢
  generalize (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (3 * (3 * n + 2)))) = p2 at hsplit ⊢
  have hpair : p2 * p1 =
      ell 6 (NeZero.ne 6) ℤ * ell 9 (NeZero.ne 9) ℤ *
        Ring.inverse (ell 3 (NeZero.ne 3) ℤ) * Ring.inverse (ell 18 (NeZero.ne 18) ℤ) := by
    calc p2 * p1
        = (p1 * p2 * (ell 18 (NeZero.ne 18) ℤ * Ring.inverse (ell 9 (NeZero.ne 9) ℤ))) *
            ell 9 (NeZero.ne 9) ℤ * Ring.inverse (ell 18 (NeZero.ne 18) ℤ) := by
          calc p2 * p1
              = (p1 * p2) * (Ring.inverse (ell 9 (NeZero.ne 9) ℤ) * ell 9 (NeZero.ne 9) ℤ) *
                  (ell 18 (NeZero.ne 18) ℤ * Ring.inverse (ell 18 (NeZero.ne 18) ℤ)) := by
                rw [Ring.inverse_mul_cancel _ hu9, Ring.mul_inverse_cancel _ hu18]; ring
            _ = _ := by ring
      _ = _ := by rw [← hsplit]; ring
  rw [mul_assoc, hpair]; ring

/-- Three-dissection identity `\eqref{eq14}`:
$\frac{\ell_2^2}{\ell_1} =
\frac{\ell_6 \ell_9^2}{\ell_3 \ell_{18}} + q \frac{\ell_{18}^2}{\ell_9}$. -/
theorem ell_two_sq_mul_inv_ell_one_eq_dissect :
    ell 2 (NeZero.ne 2) ℤ ^ 2 * Ring.inverse (ell 1 one_ne_zero ℤ) =
      ell 6 (NeZero.ne 6) ℤ * ell 9 (NeZero.ne 9) ℤ ^ 2 *
          Ring.inverse (ell 3 (NeZero.ne 3) ℤ) * Ring.inverse (ell 18 (NeZero.ne 18) ℤ) +
        X * (ell 18 (NeZero.ne 18) ℤ ^ 2 * Ring.inverse (ell 9 (NeZero.ne 9) ℤ)) := by
  have h := ramanujanPsi_eq_sum_thetaF_add Nat.prime_three (by decide)
  rw [show (3 - 1) / 2 = 1 by decide, Finset.sum_range_one] at h
  simp only [Nat.zero_mul, mul_zero, zero_add, one_mul, show 3 ^ 2 = 9 by decide] at h
  rw [pow_zero, one_mul, show (9 + 3) / 2 = 6 by decide,
    show (9 - 3) / 2 = 3 by decide, show (9 - 1) / 8 = 1 by decide, pow_one] at h
  rw [ramanujanPsi_eq_ell_quot, thetaF_X_six_X_cube_eq_ell, map_mul,
    expand_ell_pow (NeZero.ne 9) (NeZero.ne 2) (NeZero.ne 18) rfl 2,
    expand_ringInverse_unit (NeZero.ne 9) (isUnit_ell 1 one_ne_zero ℤ),
    expand_ell_to (NeZero.ne 9) one_ne_zero (NeZero.ne 9) rfl ℤ] at h
  exact h

end Eq14

/-! ### Part 2: Bilinear Theta Product and Identity $\eqref{eq12}$ -/

section Eq12

private lemma hasSum_mul_prod_int {ι κ : Type*}
    {f : ι → ℤ⟦X⟧} {g : κ → ℤ⟦X⟧}
    {A B : ℤ⟦X⟧} (hf : HasSum f A) (hg : HasSum g B) :
    HasSum (fun p : ι × κ ↦ f p.1 * g p.2) (A * B) := by
  classical
  rw [HasSum, WithPiTopology.tendsto_iff_coeff_tendsto] at hf hg ⊢
  intro d
  have hsum_coeff : (fun s : Finset (ι × κ) ↦ (∑ p ∈ s, f p.1 * g p.2).coeff d) =
      fun s : Finset (ι × κ) ↦ ∑ p ∈ s, ∑ k ∈ Finset.antidiagonal d,
        (f p.1).coeff k.1 * (g p.2).coeff k.2 := by
    funext s
    rw [map_sum (coeff d) _ s]
    refine Finset.sum_congr rfl fun p _ ↦ coeff_mul d (f p.1) (g p.2)
  rw [hsum_coeff, coeff_mul]
  change HasSum (fun p : ι × κ ↦ ∑ k ∈ Finset.antidiagonal d, (f p.1).coeff k.1 * (g p.2).coeff k.2)
    (∑ k ∈ Finset.antidiagonal d, A.coeff k.1 * B.coeff k.2)
  refine hasSum_sum fun k _ ↦ ?_
  have hfk : HasSum (fun i ↦ (f i).coeff k.1) (A.coeff k.1) := by
    rw [HasSum]; convert hf k.1 using 1; funext s; exact (map_sum (coeff k.1) f s).symm
  have hgk : HasSum (fun j ↦ (g j).coeff k.2) (B.coeff k.2) := by
    rw [HasSum]; convert hg k.2 using 1; funext s; exact (map_sum (coeff k.2) g s).symm
  have hsupp1 : (fun i ↦ (f i).coeff k.1).support.Finite := by
    obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp
      (hfk ((isOpen_discrete _).mem_nhds (Set.mem_singleton _)))
    refine S.finite_toSet.subset fun i hi ↦ ?_
    by_contra hiS
    have h1 : ∑ j ∈ S, (f j).coeff k.1 = A.coeff k.1 := hS S Finset.Subset.rfl
    have h2 : ∑ j ∈ insert i S, (f j).coeff k.1 = A.coeff k.1 :=
      hS (insert i S) (Finset.subset_insert i S)
    rw [Finset.sum_insert hiS] at h2; exact hi (by linarith)
  have hsupp2 : (fun j ↦ (g j).coeff k.2).support.Finite := by
    obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp
      (hgk ((isOpen_discrete _).mem_nhds (Set.mem_singleton _)))
    refine S.finite_toSet.subset fun j hj ↦ ?_
    by_contra hjS
    have h1 : ∑ l ∈ S, (g l).coeff k.2 = B.coeff k.2 := hS S Finset.Subset.rfl
    have h2 : ∑ l ∈ insert j S, (g l).coeff k.2 = B.coeff k.2 :=
      hS (insert j S) (Finset.subset_insert j S)
    rw [Finset.sum_insert hjS] at h2; exact hj (by linarith)
  have hsum_prod : Summable fun p : ι × κ ↦ (f p.1).coeff k.1 * (g p.2).coeff k.2 := by
    refine summable_of_ne_finset_zero (s := hsupp1.toFinset ×ˢ hsupp2.toFinset) fun p hp ↦ ?_
    rw [Finset.mem_product, not_and_or] at hp
    rcases hp with hp1 | hp2
    · have h0 : (f p.1).coeff k.1 = 0 := by
        by_contra hne; exact hp1 (hsupp1.mem_toFinset.mpr hne)
      rw [h0, zero_mul]
    · have h0 : (g p.2).coeff k.2 = 0 := by
        by_contra hne; exact hp2 (hsupp2.mem_toFinset.mpr hne)
      rw [h0, mul_zero]
  exact hfk.mul hgk hsum_prod

private lemma thetaF_X_X_five_eq_ell :
    thetaF (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 5) =
      ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 3 (NeZero.ne 3) ℤ * ell 12 (NeZero.ne 12) ℤ *
        Ring.inverse (ell 1 one_ne_zero ℤ) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) *
        Ring.inverse (ell 6 (NeZero.ne 6) ℤ) := by
  rw [thetaF_eq_tprod (constantCoeff_X (R := ℤ)) (by simp),
    show (X : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ 5 = (X : ℤ⟦X⟧) ^ 6 by ring]
  have h6 : (∏' n : ℕ, (1 - ((X : ℤ⟦X⟧) ^ 6) ^ (n + 1))) = ell 6 (NeZero.ne 6) ℤ := by
    rw [ell_eq_tprod 6 (NeZero.ne 6)]; congr 1; funext n; rw [← pow_mul]
  have hp1 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ 6) ^ n)) =
      ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 1)) := by
    congr 1; funext n; rw [← pow_mul, ← pow_succ']
  have hp5 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ 5 * ((X : ℤ⟦X⟧) ^ 6) ^ n)) =
      ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 5)) := by
    congr 1; funext n; rw [← pow_mul, ← pow_add]; congr 2; ring
  have hdvd : ∀ d, ∃ B, ∀ i, B ≤ i →
      (X : ℤ⟦X⟧) ^ (d + 1) ∣ (1 + (X : ℤ⟦X⟧) ^ (2 * i + 1)) - 1 := by
    intro d; refine ⟨d + 1, fun i hi ↦ ?_⟩
    rw [add_sub_cancel_left]; exact pow_dvd_pow (X : ℤ⟦X⟧) (by omega)
  have hsplit := tprod_eq_prod_range_tprod_mul_add (R := ℤ) (by decide : 3 ≠ 0) hdvd
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one,
    tprod_one_add_odd_eq_ell_quot (R := ℤ)] at hsplit
  have h0 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * (3 * n + 0) + 1))) =
      ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 1)) :=
    congrArg tprod (funext fun n ↦ by congr 2; ring)
  have h1 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * (3 * n + 1) + 1))) =
      ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 3)) :=
    congrArg tprod (funext fun n ↦ by congr 2; ring)
  have h2 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * (3 * n + 2) + 1))) =
      ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 5)) :=
    congrArg tprod (funext fun n ↦ by congr 2; ring)
  have hmid : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 3))) =
      ell 6 (NeZero.ne 6) ℤ ^ 2 *
        Ring.inverse (ell 3 (NeZero.ne 3) ℤ) * Ring.inverse (ell 12 (NeZero.ne 12) ℤ) := by
    have he := congrArg (expand 3 (NeZero.ne 3)) (tprod_one_add_odd_eq_ell_quot (R := ℤ))
    have hm : Multipliable fun n : ℕ ↦ 1 + (X : ℤ⟦X⟧) ^ (2 * n + 1) :=
      multipliable_one_add_X_pow_step (R := ℤ) (NeZero.ne 2)
    rw [expand_tprod hm, map_mul, map_mul,
      expand_ell_pow (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl 2,
      expand_ringInverse_unit (NeZero.ne 3) (isUnit_ell 1 one_ne_zero ℤ),
      expand_ringInverse_unit (NeZero.ne 3) (isUnit_ell 4 (NeZero.ne 4) ℤ),
      expand_ell_to (NeZero.ne 3) one_ne_zero (NeZero.ne 3) rfl ℤ,
      expand_ell_to (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl ℤ] at he
    have he' : (∏' n : ℕ, expand 3 (NeZero.ne 3) (1 + (X : ℤ⟦X⟧) ^ (2 * n + 1))) =
        ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 3)) :=
      congrArg tprod (funext fun n ↦ by
        rw [map_add, map_one, map_pow, expand_X, ← pow_mul]; congr 2; ring)
    rwa [he'] at he
  rw [h0, h1, h2, hmid] at hsplit
  have hu3 := isUnit_ell 3 (NeZero.ne 3) ℤ
  have hu6 := isUnit_ell 6 (NeZero.ne 6) ℤ
  have hu12 := isUnit_ell 12 (NeZero.ne 12) ℤ
  rw [h6, hp1, hp5, mul_assoc]
  generalize (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 1))) = p1 at hsplit ⊢
  generalize (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 5))) = p5 at hsplit ⊢
  have hpair : p1 * p5 =
      ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 3 (NeZero.ne 3) ℤ * ell 12 (NeZero.ne 12) ℤ *
        Ring.inverse (ell 1 one_ne_zero ℤ) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) *
        Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 2) := by
    calc p1 * p5
        = (p1 * (ell 6 (NeZero.ne 6) ℤ ^ 2 *
              Ring.inverse (ell 3 (NeZero.ne 3) ℤ) * Ring.inverse (ell 12 (NeZero.ne 12) ℤ)) * p5) *
            ell 3 (NeZero.ne 3) ℤ * ell 12 (NeZero.ne 12) ℤ *
            Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 2) := by
          calc p1 * p5
              = (p1 * p5) * (Ring.inverse (ell 3 (NeZero.ne 3) ℤ) * ell 3 (NeZero.ne 3) ℤ) *
                  (Ring.inverse (ell 12 (NeZero.ne 12) ℤ) * ell 12 (NeZero.ne 12) ℤ) *
                  (ell 6 (NeZero.ne 6) ℤ ^ 2 * Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 2)) := by
                rw [Ring.inverse_mul_cancel _ hu3, Ring.inverse_mul_cancel _ hu12,
                  Ring.mul_inverse_cancel _ (hu6.pow 2)]; ring
            _ = _ := by ring
      _ = _ := by rw [← hsplit]; ring
  have h6_red : ell 6 (NeZero.ne 6) ℤ * Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 2) =
      Ring.inverse (ell 6 (NeZero.ne 6) ℤ) := by
    simpa using unit_pow_mul_inv_ge hu6 (by decide : 1 ≤ 2)
  rw [hpair]
  calc ell 6 (NeZero.ne 6) ℤ *
        (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 3 (NeZero.ne 3) ℤ * ell 12 (NeZero.ne 12) ℤ *
          Ring.inverse (ell 1 one_ne_zero ℤ) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) *
          Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 2))
      = ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 3 (NeZero.ne 3) ℤ * ell 12 (NeZero.ne 12) ℤ *
          Ring.inverse (ell 1 one_ne_zero ℤ) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) *
          (ell 6 (NeZero.ne 6) ℤ * Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 2)) := by ring
    _ = _ := by rw [h6_red]

private lemma thetaF_neg_X_ten_neg_X_two_eq_ell :
    thetaF (-(X : ℤ⟦X⟧) ^ 10) (-(X : ℤ⟦X⟧) ^ 2) =
      ell 2 (NeZero.ne 2) ℤ * ell 12 (NeZero.ne 12) ℤ ^ 2 *
        Ring.inverse (ell 4 (NeZero.ne 4) ℤ) * Ring.inverse (ell 6 (NeZero.ne 6) ℤ) := by
  rw [thetaF_eq_tprod (by simp) (by simp),
    show (-(X : ℤ⟦X⟧) ^ 10) * (-(X : ℤ⟦X⟧) ^ 2) = (X : ℤ⟦X⟧) ^ 12 by ring]
  have h12 : (∏' n : ℕ, (1 - ((X : ℤ⟦X⟧) ^ 12) ^ (n + 1))) = ell 12 (NeZero.ne 12) ℤ := by
    rw [ell_eq_tprod 12 (NeZero.ne 12)]; exact congrArg tprod (funext fun n ↦ by rw [← pow_mul])
  have hp10 : (∏' n : ℕ, (1 + (-(X : ℤ⟦X⟧) ^ 10) * ((X : ℤ⟦X⟧) ^ 12) ^ n)) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (12 * n + 10)) :=
    congrArg tprod (funext fun n ↦ by
      rw [← pow_mul, neg_mul, ← pow_add, sub_eq_add_neg]; congr 3; ring)
  have hp2 : (∏' n : ℕ, (1 + (-(X : ℤ⟦X⟧) ^ 2) * ((X : ℤ⟦X⟧) ^ 12) ^ n)) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (12 * n + 2)) :=
    congrArg tprod (funext fun n ↦ by
      rw [← pow_mul, neg_mul, ← pow_add, sub_eq_add_neg]; congr 3; ring)
  have hdvd2 : ∀ d, ∃ B, ∀ i, B ≤ i →
      (X : ℤ⟦X⟧) ^ (d + 1) ∣ (1 - (X : ℤ⟦X⟧) ^ (2 * (i + 1))) - 1 := by
    intro d; refine ⟨d + 1, fun i hi ↦ ?_⟩
    rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))
  have hs6 := tprod_eq_prod_range_tprod_mul_add (R := ℤ) (by decide : 6 ≠ 0) hdvd2
  rw [← ell_eq_tprod 2 (NeZero.ne 2),
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hs6
  have hr0 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (6 * n + 0 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (12 * n + 2)) :=
    congrArg tprod (funext fun n ↦ by congr 2; ring)
  have hr1 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (6 * n + 1 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (12 * n + 4)) :=
    congrArg tprod (funext fun n ↦ by congr 2; ring)
  have hr2 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (6 * n + 2 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (12 * n + 6)) :=
    congrArg tprod (funext fun n ↦ by congr 2; ring)
  have hr3 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (6 * n + 3 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (12 * n + 8)) :=
    congrArg tprod (funext fun n ↦ by congr 2; ring)
  have hr4 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (6 * n + 4 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (12 * n + 10)) :=
    congrArg tprod (funext fun n ↦ by congr 2; ring)
  have hr5 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (6 * n + 5 + 1)))) =
      ell 12 (NeZero.ne 12) ℤ := by
    rw [ell_eq_tprod 12 (NeZero.ne 12)]; exact congrArg tprod (funext fun n ↦ by congr 2; ring)
  rw [hr0, hr1, hr2, hr3, hr4, hr5] at hs6
  have hdvd4 : ∀ d, ∃ B, ∀ i, B ≤ i →
      (X : ℤ⟦X⟧) ^ (d + 1) ∣ (1 - (X : ℤ⟦X⟧) ^ (4 * (i + 1))) - 1 := by
    intro d; refine ⟨d + 1, fun i hi ↦ ?_⟩
    rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))
  have hs3 := tprod_eq_prod_range_tprod_mul_add (R := ℤ) (by decide : 3 ≠ 0) hdvd4
  rw [← ell_eq_tprod 4 (NeZero.ne 4),
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hs3
  have ha0 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (4 * (3 * n + 0 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (12 * n + 4)) :=
    congrArg tprod (funext fun n ↦ by congr 2; ring)
  have ha1 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (4 * (3 * n + 1 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (12 * n + 8)) :=
    congrArg tprod (funext fun n ↦ by congr 2; ring)
  have ha2 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (4 * (3 * n + 2 + 1)))) =
      ell 12 (NeZero.ne 12) ℤ := by
    rw [ell_eq_tprod 12 (NeZero.ne 12)]; exact congrArg tprod (funext fun n ↦ by congr 2; ring)
  rw [ha0, ha1, ha2] at hs3
  have hdvd6 : ∀ d, ∃ B, ∀ i, B ≤ i →
      (X : ℤ⟦X⟧) ^ (d + 1) ∣ (1 - (X : ℤ⟦X⟧) ^ (6 * (i + 1))) - 1 := by
    intro d; refine ⟨d + 1, fun i hi ↦ ?_⟩
    rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))
  have hs2 := tprod_eq_prod_range_tprod_mul_add (R := ℤ) (by decide : 2 ≠ 0) hdvd6
  rw [← ell_eq_tprod 6 (NeZero.ne 6),
    Finset.prod_range_succ, Finset.prod_range_one] at hs2
  have hb0 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * (2 * n + 0 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (12 * n + 6)) :=
    congrArg tprod (funext fun n ↦ by congr 2; ring)
  have hb1 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * (2 * n + 1 + 1)))) =
      ell 12 (NeZero.ne 12) ℤ := by
    rw [ell_eq_tprod 12 (NeZero.ne 12)]; exact congrArg tprod (funext fun n ↦ by congr 2; ring)
  rw [hb0, hb1] at hs2
  rw [h12, hp10, hp2, mul_assoc]
  generalize (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (12 * n + 2))) = q2 at hs6 ⊢
  generalize (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (12 * n + 4))) = q4 at hs6 hs3 ⊢
  generalize (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (12 * n + 6))) = q6 at hs6 hs2 ⊢
  generalize (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (12 * n + 8))) = q8 at hs6 hs3 ⊢
  generalize (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (12 * n + 10))) = q10 at hs6 ⊢
  have h12_eq : ell 2 (NeZero.ne 2) ℤ * ell 12 (NeZero.ne 12) ℤ =
      q10 * q2 * ell 4 (NeZero.ne 4) ℤ * ell 6 (NeZero.ne 6) ℤ := by
    calc ell 2 (NeZero.ne 2) ℤ * ell 12 (NeZero.ne 12) ℤ
        = (q2 * q4 * q6 * q8 * q10 * ell 12 (NeZero.ne 12) ℤ) * ell 12 (NeZero.ne 12) ℤ := by
          rw [← hs6]
      _ = q10 * q2 * (q4 * q8 * ell 12 (NeZero.ne 12) ℤ) * (q6 * ell 12 (NeZero.ne 12) ℤ) := by
          ring
      _ = _ := by rw [← hs3, ← hs2]
  have hu4 := isUnit_ell 4 (NeZero.ne 4) ℤ
  have hu6 := isUnit_ell 6 (NeZero.ne 6) ℤ
  calc ell 12 (NeZero.ne 12) ℤ * (q10 * q2)
      = (q10 * q2 * ell 4 (NeZero.ne 4) ℤ * ell 6 (NeZero.ne 6) ℤ) *
          ell 12 (NeZero.ne 12) ℤ *
          Ring.inverse (ell 4 (NeZero.ne 4) ℤ) * Ring.inverse (ell 6 (NeZero.ne 6) ℤ) := by
        calc ell 12 (NeZero.ne 12) ℤ * (q10 * q2)
            = (ell 12 (NeZero.ne 12) ℤ * (q10 * q2)) *
                (ell 4 (NeZero.ne 4) ℤ * Ring.inverse (ell 4 (NeZero.ne 4) ℤ)) *
                (ell 6 (NeZero.ne 6) ℤ * Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) := by
              rw [Ring.mul_inverse_cancel _ hu4, Ring.mul_inverse_cancel _ hu6]; ring
          _ = _ := by ring
    _ = _ := by rw [← h12_eq]; ring

private lemma thetaF_neg_X_cube_self_eq_ell :
    thetaF (-(X : ℤ⟦X⟧) ^ 3) (-(X : ℤ⟦X⟧) ^ 3) =
      ell 3 (NeZero.ne 3) ℤ ^ 2 * Ring.inverse (ell 6 (NeZero.ne 6) ℤ) := by
  rw [thetaF_eq_tprod (by simp) (by simp),
    show (-(X : ℤ⟦X⟧) ^ 3) * (-(X : ℤ⟦X⟧) ^ 3) = (X : ℤ⟦X⟧) ^ 6 by ring]
  have h6 : (∏' n : ℕ, (1 - ((X : ℤ⟦X⟧) ^ 6) ^ (n + 1))) = ell 6 (NeZero.ne 6) ℤ := by
    rw [ell_eq_tprod 6 (NeZero.ne 6)]; exact congrArg tprod (funext fun n ↦ by rw [← pow_mul])
  have hp3 : (∏' n : ℕ, (1 + (-(X : ℤ⟦X⟧) ^ 3) * ((X : ℤ⟦X⟧) ^ 6) ^ n)) =
      ell 3 (NeZero.ne 3) ℤ * Ring.inverse (ell 6 (NeZero.ne 6) ℤ) := by
    have he := congrArg (expand 3 (NeZero.ne 3)) (tprod_one_sub_odd_eq_ell_quot (R := ℤ))
    have hm : Multipliable fun n : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (2 * n + 1) := by
      refine (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
        fun d i hi ↦ ?_).multipliable
      have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))
    rw [expand_tprod hm, map_mul,
      expand_ell_to (NeZero.ne 3) one_ne_zero (NeZero.ne 3) rfl ℤ,
      expand_ringInverse_unit (NeZero.ne 3) (isUnit_ell 2 (NeZero.ne 2) ℤ),
      expand_ell_to (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl ℤ] at he
    have he' : (∏' n : ℕ, expand 3 (NeZero.ne 3) (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))) =
        ∏' n : ℕ, (1 + (-(X : ℤ⟦X⟧) ^ 3) * ((X : ℤ⟦X⟧) ^ 6) ^ n) :=
      congrArg tprod (funext fun n ↦ by
        rw [map_sub, map_one, map_pow, expand_X, ← pow_mul, ← pow_mul, neg_mul, ← pow_add,
          sub_eq_add_neg]; congr 3; ring)
    rwa [he'] at he
  have hu6 := isUnit_ell 6 (NeZero.ne 6) ℤ
  rw [h6, hp3]
  calc ell 6 (NeZero.ne 6) ℤ * (ell 3 (NeZero.ne 3) ℤ * Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) *
        (ell 3 (NeZero.ne 3) ℤ * Ring.inverse (ell 6 (NeZero.ne 6) ℤ))
      = ell 3 (NeZero.ne 3) ℤ ^ 2 *
          (ell 6 (NeZero.ne 6) ℤ * Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) *
          Ring.inverse (ell 6 (NeZero.ne 6) ℤ) := by ring
    _ = _ := by rw [Ring.mul_inverse_cancel _ hu6, mul_one]

private def paritySplitProdEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | Sum.inl (m, n) => (m + n, m - n)
    | Sum.inr (m, n) => (m + n + 1, m - n)
  invFun p :=
    if (p.1 + p.2) % 2 = 0 then
      Sum.inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
    else
      Sum.inr ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2)
  left_inv x := by
    rcases x with ⟨m, n⟩ | ⟨m, n⟩
    · dsimp only
      split_ifs with hev
      · simp only [Sum.inl.injEq, Prod.mk.injEq]; exact ⟨by omega, by omega⟩
      · exfalso; omega
    · dsimp only
      split_ifs with hev
      · exfalso; omega
      · simp only [Sum.inr.injEq, Prod.mk.injEq]; exact ⟨by omega, by omega⟩
  right_inv p := by
    rcases p with ⟨r, s⟩
    by_cases hev : (r + s) % 2 = 0
    · simp only [hev, ↓reduceIte, Prod.mk.injEq]; exact ⟨by omega, by omega⟩
    · simp only [hev, ↓reduceIte, Prod.mk.injEq]; exact ⟨by omega, by omega⟩

private lemma hasSum_ell_four_tsum :
    HasSum (fun m : ℤ ↦ m.negOnePow • (X : ℤ⟦X⟧) ^ (4 * ((3 * m ^ 2 - m) / 2).toNat))
      (ell 4 (NeZero.ne 4) ℤ) := by
  have h1 := WithPiTopology.hasSum_pentagonalSeries (R := ℤ)
  rw [← ell_one ℤ] at h1
  have h2 : HasSum (fun m : ℤ ↦ m.negOnePow • (X : ℤ⟦X⟧) ^ ((3 * m ^ 2 - m) / 2).toNat)
      (ell 1 one_ne_zero ℤ) := by
    refine h1.congr_fun fun m ↦ ?_
    have heq : ((3 * m ^ 2 - m) / 2).toNat = pentagonal m := by
      have hp := two_mul_natCast_pentagonal m
      have hring : m * (3 * m - 1) = 3 * m ^ 2 - m := by ring
      rw [hring] at hp
      have hnn : 0 ≤ (3 * m ^ 2 - m) / 2 := by
        have : 0 ≤ 3 * m ^ 2 - m := by nlinarith [sq_nonneg m, sq_nonneg (2 * m - 1)]
        omega
      zify; rw [Int.toNat_of_nonneg hnn]; omega
    rw [heq, Units.smul_def, zsmul_eq_mul]
  have h4 := hasSum_expand h2 4 (NeZero.ne 4)
  rw [expand_ell_to (NeZero.ne 4) one_ne_zero (NeZero.ne 4) rfl ℤ] at h4
  refine h4.congr_fun fun m ↦ ?_
  rw [units_smul_eq_C_mul, units_smul_eq_C_mul, map_mul,
    show expand 4 (NeZero.ne 4) (C (m.negOnePow : ℤ)) = C (m.negOnePow : ℤ) by
      ext n; cases n <;> simp,
    map_pow, expand_X, ← pow_mul]

private lemma hasSum_thetaF_X_X_five :
    HasSum (fun r : ℤ ↦ (X : ℤ⟦X⟧) ^ (3 * r ^ 2 - 2 * r).toNat)
      (thetaF (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 5)) := by
  have hj := hasSum_jacobiTerm (constantCoeff_X (R := ℤ))
    (by simp : constantCoeff ((X : ℤ⟦X⟧) ^ 5) = 0)
  rw [thetaF_def, hj.tsum_eq]
  refine hj.congr_fun fun r ↦ ?_
  cases r with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, jacobiTerm_natCast, ← pow_mul, ← pow_add]; congr 1
    have h1 : 2 * (n * (n + 1) / 2) = n * (n + 1) := two_mul_nat_tri n
    have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
      cases n with | zero => simp | succ k =>
        simp only [Nat.add_sub_cancel, mul_comm (k + 1)]; exact two_mul_nat_tri k
    have hnn : 0 ≤ 3 * (n : ℤ) ^ 2 - 2 * (n : ℤ) := by nlinarith
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel] at h2 ⊢
      zify at h1 h2 ⊢; push_cast at h1 h2 hnn ⊢; rw [Int.toNat_of_nonneg hnn]
      ring_nf at h1 h2 ⊢; omega
  | negSucc n =>
    simp only [jacobiTerm_negSucc, ← pow_mul, ← pow_add]; congr 1
    have h1 : 2 * (n * (n + 1) / 2) = n * (n + 1) := two_mul_nat_tri n
    have h2 : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) := by
      have h := two_mul_nat_tri (n + 1); rwa [show n + 1 + 1 = n + 2 by omega] at h
    have heqN : 3 * (n + 1) ^ 2 + 2 * (n + 1) =
        n * (n + 1) / 2 + 5 * ((n + 1) * (n + 2) / 2) := by
      ring_nf at h1 h2 ⊢; omega
    rw [Int.negSucc_eq]
    have hnn : 0 ≤ 3 * (-((n : ℤ) + 1)) ^ 2 - 2 * (-((n : ℤ) + 1)) := by nlinarith
    zify at heqN ⊢; rw [Int.toNat_of_nonneg hnn]; linarith

private lemma hasSum_thetaF_neg_X_cube :
    HasSum (fun s : ℤ ↦ s.negOnePow • (X : ℤ⟦X⟧) ^ (3 * s.natAbs ^ 2))
      (thetaF (-(X : ℤ⟦X⟧) ^ 3) (-(X : ℤ⟦X⟧) ^ 3)) := by
  have hj := hasSum_jacobiTerm (by simp : constantCoeff (-(X : ℤ⟦X⟧) ^ 3) = 0)
    (by simp : constantCoeff (-(X : ℤ⟦X⟧) ^ 3) = 0)
  rw [thetaF_def, hj.tsum_eq]
  refine hj.congr_fun fun s ↦ ?_
  have hs_sign : (-1 : ℤ⟦X⟧) ^ s.natAbs = C (s.negOnePow : ℤ) := by
    rw [← neg_one_pow_natAbs s, map_pow, map_neg, map_one]
  rw [jacobiTerm_neg_neg, hs_sign, units_smul_eq_C_mul]; congr 1
  cases s with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast, jacobiTerm_natCast, ← pow_mul, ← pow_add]
    congr 1
    have h1 : 2 * (n * (n + 1) / 2) = n * (n + 1) := two_mul_nat_tri n
    have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
      cases n with | zero => simp | succ k =>
        simp only [Nat.add_sub_cancel, mul_comm (k + 1)]; exact two_mul_nat_tri k
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel] at h2 ⊢
      ring_nf at h1 h2 ⊢; omega
  | negSucc n =>
    simp only [Int.natAbs_negSucc, jacobiTerm_negSucc, ← pow_mul, ← pow_add]; congr 1
    have h1 : 2 * (n * (n + 1) / 2) = n * (n + 1) := two_mul_nat_tri n
    have h2 : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) := by
      have h := two_mul_nat_tri (n + 1); rwa [show n + 1 + 1 = n + 2 by omega] at h
    simp only [Nat.succ_eq_add_one]
    ring_nf at h1 h2 ⊢; omega

private lemma hasSum_thetaF_neg_X_ten_neg_X_two :
    HasSum (fun m : ℤ ↦ m.negOnePow • (X : ℤ⟦X⟧) ^ (6 * m ^ 2 + 4 * m).toNat)
      (thetaF (-(X : ℤ⟦X⟧) ^ 10) (-(X : ℤ⟦X⟧) ^ 2)) := by
  have hj := hasSum_jacobiTerm (by simp : constantCoeff (-(X : ℤ⟦X⟧) ^ 10) = 0)
    (by simp : constantCoeff (-(X : ℤ⟦X⟧) ^ 2) = 0)
  rw [thetaF_def, hj.tsum_eq]
  refine hj.congr_fun fun m ↦ ?_
  have hm_sign : (-1 : ℤ⟦X⟧) ^ m.natAbs = C (m.negOnePow : ℤ) := by
    rw [← neg_one_pow_natAbs m, map_pow, map_neg, map_one]
  rw [jacobiTerm_neg_neg, hm_sign, units_smul_eq_C_mul]; congr 1
  cases m with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, jacobiTerm_natCast, ← pow_mul, ← pow_add]; congr 1
    have h1 : 2 * (n * (n + 1) / 2) = n * (n + 1) := two_mul_nat_tri n
    have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
      cases n with | zero => simp | succ k =>
        simp only [Nat.add_sub_cancel, mul_comm (k + 1)]; exact two_mul_nat_tri k
    have hnn : 0 ≤ 6 * (n : ℤ) ^ 2 + 4 * (n : ℤ) := by nlinarith
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel] at h2 ⊢
      zify at h1 h2 ⊢; push_cast at h1 h2 hnn ⊢; rw [Int.toNat_of_nonneg hnn]
      ring_nf at h1 h2 ⊢; omega
  | negSucc n =>
    simp only [jacobiTerm_negSucc, ← pow_mul, ← pow_add]; congr 1
    have h1 : 2 * (n * (n + 1) / 2) = n * (n + 1) := two_mul_nat_tri n
    have h2 : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) := by
      have h := two_mul_nat_tri (n + 1); rwa [show n + 1 + 1 = n + 2 by omega] at h
    have heqN : 6 * (n + 1) ^ 2 - 4 * (n + 1) =
        10 * (n * (n + 1) / 2) + 2 * ((n + 1) * (n + 2) / 2) := by
      have hle : 4 * (n + 1) ≤ 6 * (n + 1) ^ 2 := by nlinarith
      zify [hle] at h1 h2 ⊢; linear_combination -5 * h1 - h2
    rw [Int.negSucc_eq]
    have hnn : 0 ≤ 6 * (-((n : ℤ) + 1)) ^ 2 + 4 * (-((n : ℤ) + 1)) := by nlinarith
    zify at heqN ⊢; rw [Int.toNat_of_nonneg hnn]; linarith

private lemma thetaF_X_X_five_even_term (m n : ℤ) :
    (X : ℤ⟦X⟧) ^ (3 * (m + n) ^ 2 - 2 * (m + n)).toNat *
        ((m - n).negOnePow • (X : ℤ⟦X⟧) ^ (3 * (m - n).natAbs ^ 2)) =
      m.negOnePow • (X : ℤ⟦X⟧) ^ (4 * ((3 * m ^ 2 - m) / 2).toNat) *
        (n.negOnePow • (X : ℤ⟦X⟧) ^ (4 * ((3 * n ^ 2 - n) / 2).toNat)) := by
  have hsign : ((m - n).negOnePow : ℤ) = (m.negOnePow : ℤ) * (n.negOnePow : ℤ) := by
    rw [sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_neg, Units.val_mul]
  have hexp : (3 * (m + n) ^ 2 - 2 * (m + n)).toNat + 3 * (m - n).natAbs ^ 2 =
      4 * ((3 * m ^ 2 - m) / 2).toNat + 4 * ((3 * n ^ 2 - n) / 2).toNat := by
    have hnnL : 0 ≤ 3 * (m + n) ^ 2 - 2 * (m + n) := by
      nlinarith [sq_nonneg (m + n), sq_nonneg (2 * (m + n) - 1)]
    have hnn1 : 0 ≤ (3 * m ^ 2 - m) / 2 := by
      have : 0 ≤ 3 * m ^ 2 - m := by nlinarith [sq_nonneg m, sq_nonneg (2 * m - 1)]
      omega
    have hnn2 : 0 ≤ (3 * n ^ 2 - n) / 2 := by
      have : 0 ≤ 3 * n ^ 2 - n := by nlinarith [sq_nonneg n, sq_nonneg (2 * n - 1)]
      omega
    have hd1 : (2 : ℤ) * ((3 * m ^ 2 - m) / 2) = 3 * m ^ 2 - m := by
      rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk]; exact Int.mul_ediv_cancel' ⟨6 * k ^ 2 - k, by ring⟩
      · rw [hk]; exact Int.mul_ediv_cancel' ⟨6 * k ^ 2 + 5 * k + 1, by ring⟩
    have hd2 : (2 : ℤ) * ((3 * n ^ 2 - n) / 2) = 3 * n ^ 2 - n := by
      rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk]; exact Int.mul_ediv_cancel' ⟨6 * k ^ 2 - k, by ring⟩
      · rw [hk]; exact Int.mul_ediv_cancel' ⟨6 * k ^ 2 + 5 * k + 1, by ring⟩
    zify
    rw [Int.toNat_of_nonneg hnnL, Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2, sq_abs]
    linear_combination -2 * hd1 - 2 * hd2
  rw [units_smul_eq_C_mul, units_smul_eq_C_mul, units_smul_eq_C_mul]
  calc (X : ℤ⟦X⟧) ^ (3 * (m + n) ^ 2 - 2 * (m + n)).toNat *
        (C ((m - n).negOnePow : ℤ) * (X : ℤ⟦X⟧) ^ (3 * (m - n).natAbs ^ 2))
      = C ((m - n).negOnePow : ℤ) *
          (X : ℤ⟦X⟧) ^ ((3 * (m + n) ^ 2 - 2 * (m + n)).toNat + 3 * (m - n).natAbs ^ 2) := by
        rw [pow_add]; ring
    _ = (C (m.negOnePow : ℤ) * (X : ℤ⟦X⟧) ^ (4 * ((3 * m ^ 2 - m) / 2).toNat)) *
          (C (n.negOnePow : ℤ) * (X : ℤ⟦X⟧) ^ (4 * ((3 * n ^ 2 - n) / 2).toNat)) := by
        rw [hsign, map_mul, hexp, pow_add]; ring

private lemma thetaF_X_X_five_odd_term (m n : ℤ) :
    (X : ℤ⟦X⟧) ^ (3 * (m + n + 1) ^ 2 - 2 * (m + n + 1)).toNat *
        ((m - n).negOnePow • (X : ℤ⟦X⟧) ^ (3 * (m - n).natAbs ^ 2)) =
      (X : ℤ⟦X⟧) *
        (m.negOnePow • (X : ℤ⟦X⟧) ^ (6 * m ^ 2 + 4 * m).toNat *
          (n.negOnePow • (X : ℤ⟦X⟧) ^ (6 * n ^ 2 + 4 * n).toNat)) := by
  have hsign : ((m - n).negOnePow : ℤ) = (m.negOnePow : ℤ) * (n.negOnePow : ℤ) := by
    rw [sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_neg, Units.val_mul]
  have hexp : (3 * (m + n + 1) ^ 2 - 2 * (m + n + 1)).toNat + 3 * (m - n).natAbs ^ 2 =
      1 + ((6 * m ^ 2 + 4 * m).toNat + (6 * n ^ 2 + 4 * n).toNat) := by
    have hnnL : 0 ≤ 3 * (m + n + 1) ^ 2 - 2 * (m + n + 1) := by
      nlinarith [sq_nonneg (m + n + 1), sq_nonneg (2 * (m + n + 1) - 1)]
    have hnn1 : 0 ≤ 6 * m ^ 2 + 4 * m := by
      nlinarith [sq_nonneg m, sq_nonneg (3 * m + 1)]
    have hnn2 : 0 ≤ 6 * n ^ 2 + 4 * n := by
      nlinarith [sq_nonneg n, sq_nonneg (3 * n + 1)]
    zify
    rw [Int.toNat_of_nonneg hnnL, Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2, sq_abs]
    ring
  rw [units_smul_eq_C_mul, units_smul_eq_C_mul, units_smul_eq_C_mul]
  calc (X : ℤ⟦X⟧) ^ (3 * (m + n + 1) ^ 2 - 2 * (m + n + 1)).toNat *
        (C ((m - n).negOnePow : ℤ) * (X : ℤ⟦X⟧) ^ (3 * (m - n).natAbs ^ 2))
      = C ((m - n).negOnePow : ℤ) *
          (X : ℤ⟦X⟧) ^ ((3 * (m + n + 1) ^ 2 - 2 * (m + n + 1)).toNat +
            3 * (m - n).natAbs ^ 2) := by
        rw [pow_add]; ring
    _ = (X : ℤ⟦X⟧) *
          ((C (m.negOnePow : ℤ) * (X : ℤ⟦X⟧) ^ (6 * m ^ 2 + 4 * m).toNat) *
            (C (n.negOnePow : ℤ) * (X : ℤ⟦X⟧) ^ (6 * n ^ 2 + 4 * n).toNat)) := by
        rw [hsign, map_mul, hexp, pow_add, pow_one, pow_add]; ring

-- Doubly-infinite product sum equivalence for four theta/Euler products.
private lemma thetaF_X_X_five_mul_thetaF_neg_X_cube_eq :
    thetaF (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 5) * thetaF (-(X : ℤ⟦X⟧) ^ 3) (-(X : ℤ⟦X⟧) ^ 3) =
      ell 4 (NeZero.ne 4) ℤ ^ 2 +
        X * thetaF (-(X : ℤ⟦X⟧) ^ 10) (-(X : ℤ⟦X⟧) ^ 2) ^ 2 := by
  have hprodL := hasSum_mul_prod_int hasSum_thetaF_X_X_five hasSum_thetaF_neg_X_cube
  have hprodE := hasSum_mul_prod_int hasSum_ell_four_tsum hasSum_ell_four_tsum
  have hprodO :=
    (hasSum_mul_prod_int hasSum_thetaF_neg_X_ten_neg_X_two
      hasSum_thetaF_neg_X_ten_neg_X_two).mul_left (X : ℤ⟦X⟧)
  rw [← sq] at hprodE hprodO
  let fsum : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℤ⟦X⟧ := Sum.elim
    (fun p : ℤ × ℤ ↦ p.1.negOnePow • (X : ℤ⟦X⟧) ^ (4 * ((3 * p.1 ^ 2 - p.1) / 2).toNat) *
      p.2.negOnePow • (X : ℤ⟦X⟧) ^ (4 * ((3 * p.2 ^ 2 - p.2) / 2).toNat))
    (fun p : ℤ × ℤ ↦ (X : ℤ⟦X⟧) *
      (p.1.negOnePow • (X : ℤ⟦X⟧) ^ (6 * p.1 ^ 2 + 4 * p.1).toNat *
        p.2.negOnePow • (X : ℤ⟦X⟧) ^ (6 * p.2 ^ 2 + 4 * p.2).toNat))
  have hboth : HasSum fsum (ell 4 (NeZero.ne 4) ℤ ^ 2 +
      X * thetaF (-(X : ℤ⟦X⟧) ^ 10) (-(X : ℤ⟦X⟧) ^ 2) ^ 2) :=
    HasSum.sum hprodE hprodO
  have htrans : HasSum (fsum ∘ paritySplitProdEquiv.symm)
      (ell 4 (NeZero.ne 4) ℤ ^ 2 + X * thetaF (-(X : ℤ⟦X⟧) ^ 10) (-(X : ℤ⟦X⟧) ^ 2) ^ 2) :=
    paritySplitProdEquiv.symm.hasSum_iff.mpr hboth
  refine hprodL.unique (htrans.congr_fun fun p ↦ ?_)
  rcases p with ⟨r, s⟩
  dsimp only [Function.comp_def, fsum]
  simp only [paritySplitProdEquiv, Equiv.coe_fn_symm_mk]
  split_ifs with hev
  · simp only [Sum.elim_inl]
    set m := (r + s) / 2; set n := (r - s) / 2
    have hr : r = m + n := by omega
    have hs : s = m - n := by omega
    rw [hr, hs]
    exact thetaF_X_X_five_even_term m n
  · simp only [Sum.elim_inr]
    set m := (r + s - 1) / 2; set n := (r - s - 1) / 2
    have hr : r = m + n + 1 := by omega
    have hs : s = m - n := by omega
    rw [hr, hs]
    exact thetaF_X_X_five_odd_term m n

/-- Three-dissection identity `\eqref{eq12}`:
$\ell_3^3 / \ell_1 = \ell_4^3 \ell_6^2 / (\ell_2^2 \ell_{12}) + q \ell_{12}^3 / \ell_4$. -/
theorem ell_three_cube_mul_inv_ell_one_eq_dissect :
    ell 3 (NeZero.ne 3) ℤ ^ 3 * Ring.inverse (ell 1 one_ne_zero ℤ) =
      ell 4 (NeZero.ne 4) ℤ ^ 3 * ell 6 (NeZero.ne 6) ℤ ^ 2 *
          Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) * Ring.inverse (ell 12 (NeZero.ne 12) ℤ) +
        X * (ell 12 (NeZero.ne 12) ℤ ^ 3 * Ring.inverse (ell 4 (NeZero.ne 4) ℤ)) := by
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hu4 := isUnit_ell 4 (NeZero.ne 4) ℤ
  have hu6 := isUnit_ell 6 (NeZero.ne 6) ℤ
  have hu12 := isUnit_ell 12 (NeZero.ne 12) ℤ
  have hprod := thetaF_X_X_five_mul_thetaF_neg_X_cube_eq
  rw [thetaF_X_X_five_eq_ell, thetaF_neg_X_cube_self_eq_ell,
    thetaF_neg_X_ten_neg_X_two_eq_ell] at hprod
  have hL : (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 3 (NeZero.ne 3) ℤ * ell 12 (NeZero.ne 12) ℤ *
        Ring.inverse (ell 1 one_ne_zero ℤ) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) *
        Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) *
      (ell 3 (NeZero.ne 3) ℤ ^ 2 * Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) =
      (ell 3 (NeZero.ne 3) ℤ ^ 3 * Ring.inverse (ell 1 one_ne_zero ℤ)) *
        (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 12 (NeZero.ne 12) ℤ *
          Ring.inverse (ell 4 (NeZero.ne 4) ℤ) * Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 2)) := by
    rw [ringInverse_pow_unit hu6 2, sq (Ring.inverse (ell 6 (NeZero.ne 6) ℤ))]; ring
  rw [hL] at hprod
  have hsolve := congrArg (· * (ell 4 (NeZero.ne 4) ℤ * ell 6 (NeZero.ne 6) ℤ ^ 2 *
    Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) * Ring.inverse (ell 12 (NeZero.ne 12) ℤ))) hprod
  have hcancelL : ((ell 3 (NeZero.ne 3) ℤ ^ 3 * Ring.inverse (ell 1 one_ne_zero ℤ)) *
        (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 12 (NeZero.ne 12) ℤ *
          Ring.inverse (ell 4 (NeZero.ne 4) ℤ) * Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 2))) *
      (ell 4 (NeZero.ne 4) ℤ * ell 6 (NeZero.ne 6) ℤ ^ 2 *
        Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) * Ring.inverse (ell 12 (NeZero.ne 12) ℤ)) =
      ell 3 (NeZero.ne 3) ℤ ^ 3 * Ring.inverse (ell 1 one_ne_zero ℤ) := by
    calc _ = (ell 3 (NeZero.ne 3) ℤ ^ 3 * Ring.inverse (ell 1 one_ne_zero ℤ)) *
          (ell 2 (NeZero.ne 2) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2)) *
          (ell 12 (NeZero.ne 12) ℤ * Ring.inverse (ell 12 (NeZero.ne 12) ℤ)) *
          (Ring.inverse (ell 4 (NeZero.ne 4) ℤ) * ell 4 (NeZero.ne 4) ℤ) *
          (Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 2) * ell 6 (NeZero.ne 6) ℤ ^ 2) := by ring
      _ = _ := by
          rw [Ring.mul_inverse_cancel _ (hu2.pow 2), Ring.mul_inverse_cancel _ hu12,
            Ring.inverse_mul_cancel _ hu4, Ring.inverse_mul_cancel _ (hu6.pow 2)]; ring
  rw [hcancelL, add_mul] at hsolve
  rw [hsolve]
  refine congrArg₂ (· + ·) ?_ ?_
  · ring
  · have h4 : Ring.inverse (ell 4 (NeZero.ne 4) ℤ ^ 2) * ell 4 (NeZero.ne 4) ℤ =
        Ring.inverse (ell 4 (NeZero.ne 4) ℤ) := by
      rw [mul_comm]; simpa using unit_pow_mul_inv_ge hu4 (by decide : 1 ≤ 2)
    have h12 : ell 12 (NeZero.ne 12) ℤ ^ 4 * Ring.inverse (ell 12 (NeZero.ne 12) ℤ) =
        ell 12 (NeZero.ne 12) ℤ ^ 3 := unit_pow_mul_inv_one hu12 (by decide)
    calc (X * (ell 2 (NeZero.ne 2) ℤ * ell 12 (NeZero.ne 12) ℤ ^ 2 *
          Ring.inverse (ell 4 (NeZero.ne 4) ℤ) * Ring.inverse (ell 6 (NeZero.ne 6) ℤ)) ^ 2) *
        (ell 4 (NeZero.ne 4) ℤ * ell 6 (NeZero.ne 6) ℤ ^ 2 *
          Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) * Ring.inverse (ell 12 (NeZero.ne 12) ℤ))
      _ = X * (ell 2 (NeZero.ne 2) ℤ ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2)) *
            (Ring.inverse (ell 6 (NeZero.ne 6) ℤ) ^ 2 * ell 6 (NeZero.ne 6) ℤ ^ 2) *
            (Ring.inverse (ell 4 (NeZero.ne 4) ℤ) ^ 2 * ell 4 (NeZero.ne 4) ℤ) *
            (ell 12 (NeZero.ne 12) ℤ ^ 4 * Ring.inverse (ell 12 (NeZero.ne 12) ℤ)) := by ring
      _ = _ := by
          rw [Ring.mul_inverse_cancel _ (hu2.pow 2), ← ringInverse_pow_unit hu6 2,
            Ring.inverse_mul_cancel _ (hu6.pow 2), ← ringInverse_pow_unit hu4 2, h4, h12]; ring

end Eq12

end Papers.arxiv_2507_10020
