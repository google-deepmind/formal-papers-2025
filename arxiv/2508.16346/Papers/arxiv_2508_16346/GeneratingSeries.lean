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

public import Papers.arxiv_2508_16346.Defs
public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Generating Functions and Euler-Product Identities for $t$-Schur Overpartitions

Infinite-product and denominator-free Euler-product identities for `schurSeries`,
`schurDistinctsSeries`, `schurOverpartitionSeries`, and `schurOverpartitionTupleSeries`,
formalizing Eq. (1.2) and Eq. (1.3) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_16346.hasProd_schurSeries`,
  `Papers.arxiv_2508_16346.hasProd_schurSeries_quot`,
  `Papers.arxiv_2508_16346.schurSeries_mul_euler`,
  `Papers.arxiv_2508_16346.schurSeries_eq_euler_ringInverse`.
- `Papers.arxiv_2508_16346.hasProd_schurDistinctsSeries`,
  `Papers.arxiv_2508_16346.schurDistinctsSeries_mul_expand_oddDistinctsSeries`.
- `Papers.arxiv_2508_16346.hasProd_schurOverpartitionSeries`,
  `Papers.arxiv_2508_16346.schurOverpartitionSeries_mul_euler`,
  `Papers.arxiv_2508_16346.schurOverpartitionSeries_eq_euler_ringInverse`.
- `Papers.arxiv_2508_16346.hasProd_schurOverpartitionTupleSeries`,
  `Papers.arxiv_2508_16346.schurOverpartitionTupleSeries_mul_euler`,
  `Papers.arxiv_2508_16346.schurOverpartitionTupleSeries_eq_euler_ringInverse`.

## Source correspondence

- `t-_Schur_Overpartions.tex`, Section 1 (`Introduction`,
  lines 74–100): generating function for $S_t(n)$, Eq. (1.2), and Eq. (1.3).

## Formalization Notes

None.
-/

public section

open Nat.Partition
open PowerSeries (X expand rescale pentagonalSeries)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2508_16346

/-! ### Private Helpers -/

private theorem hasProd_of_eventually_coeff_eq {R : Type*} [CommSemiring R] [TopologicalSpace R]
    {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (h : ∀ d : ℕ, ∀ᶠ s : Finset ℕ in Filter.atTop, (∏ i ∈ s, f i).coeff d = g.coeff d) :
    HasProd f g := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  exact fun d ↦ tendsto_nhds_of_eventually_eq (h d)

private theorem eventually_coeff_of_hasProd_discrete {R : Type*} [CommSemiring R]
    [TopologicalSpace R] [DiscreteTopology R] {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (h : HasProd f g) (d : ℕ) :
    ∀ᶠ s : Finset ℕ in Filter.atTop, (∏ i ∈ s, f i).coeff d = g.coeff d := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at h
  have hd := h d; rwa [nhds_discrete, Filter.tendsto_pure] at hd

private theorem hasProd_odd_reindex {M : Type*} [CommMonoid M] [TopologicalSpace M]
    (t : ℕ → M) {a : M} (h : HasProd (fun i : ℕ ↦ if Odd (i + 1) then t (i + 1) else 1) a) :
    HasProd (fun n : ℕ ↦ t (2 * n + 1)) a := by
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun x y hxy ↦ by dsimp at hxy; omega
  refine ((hinj.hasProd_iff fun i hi ↦ ?_).mpr h).congr_fun fun n ↦ ?_
  · have hne : ¬ Odd (i + 1) := fun ⟨k, hk⟩ ↦ hi ⟨k, by dsimp; omega⟩; simp [hne]
  · have ho : Odd (2 * n + 1) := ⟨n, rfl⟩; simp [ho]

private theorem hasProd_mul_reindex_of_odd {M : Type*} [CommMonoid M] [TopologicalSpace M]
    {t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t) (f : ℕ → M) {a : M}
    (h : HasProd (fun k : ℕ ↦ f (t * (2 * k + 1))) a) :
    HasProd (fun n : ℕ ↦ if t ∣ (2 * n + 1) then f (2 * n + 1) else 1) a := by
  have ht0 : 0 < t := Nat.lt_of_lt_of_le (by decide) ht
  let e : ℕ → ℕ := fun k ↦ (t * (2 * k + 1) - 1) / 2
  have he_mul : ∀ k : ℕ, 2 * e k + 1 = t * (2 * k + 1) := fun k ↦ by
    obtain ⟨m, rfl⟩ := ht_odd
    have hmul : (2 * m + 1) * (2 * k + 1) = 2 * (2 * m * k + m + k) + 1 := by ring
    dsimp [e]; rw [hmul]; omega
  have he_inj : Function.Injective e := fun a b hab ↦ by
    have h1 := congrArg (fun x ↦ 2 * x + 1) hab; rw [he_mul, he_mul] at h1
    have h2 := Nat.mul_left_cancel ht0 h1; omega
  refine (he_inj.hasProd_iff fun n hn ↦ ?_).mp (h.congr_fun fun k ↦ ?_)
  · have hnd : ¬ t ∣ (2 * n + 1) := by
      rintro ⟨q, hq⟩; have hq_odd : Odd q := by
        by_contra hq_even; rw [Nat.not_odd_iff_even] at hq_even
        exact Nat.not_even_iff_odd.mpr ⟨n, rfl⟩ (hq ▸ hq_even.mul_left t)
      obtain ⟨k, rfl⟩ := hq_odd; have hk := he_mul k; exact hn ⟨k, by omega⟩
    simp [hnd]
  · simp [he_mul k]

private theorem hasProd_mul_succ_reindex {M : Type*} [CommMonoid M] [TopologicalSpace M]
    {t : ℕ} (ht : 3 ≤ t) (f : ℕ → M) {a : M}
    (h : HasProd (fun k : ℕ ↦ f (t * (k + 1))) a) :
    HasProd (fun i : ℕ ↦ if t ∣ (i + 1) then f (i + 1) else 1) a := by
  have ht0 : 0 < t := Nat.lt_of_lt_of_le (by decide) ht
  let e : ℕ → ℕ := fun k ↦ t * (k + 1) - 1
  have he_mul : ∀ k : ℕ, e k + 1 = t * (k + 1) := fun k ↦ by
    dsimp [e]; have : 1 ≤ t * (k + 1) := Nat.mul_pos ht0 (Nat.succ_pos k); omega
  have he_inj : Function.Injective e := fun a b hab ↦ by
    have h1 := congrArg (· + 1) hab; rw [he_mul, he_mul] at h1
    have h2 := Nat.mul_left_cancel ht0 h1; omega
  refine (he_inj.hasProd_iff fun i hi ↦ ?_).mp (h.congr_fun fun k ↦ ?_)
  · have hnd : ¬ t ∣ (i + 1) := by
      rintro ⟨q, hq⟩; rcases Nat.eq_zero_or_pos q with rfl | hq0
      · omega
      · exact hi ⟨q - 1, by have h1 := he_mul (q - 1); rw [Nat.sub_add_cancel hq0] at h1; omega⟩
    simp [hnd]
  · simp [he_mul k]

private theorem eq_ringInverse_of_mul_eq_one {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (h : a * b = 1) : Ring.inverse b = a := by
  have hb : IsUnit b := .of_mul_eq_one_right a h
  calc Ring.inverse b = (a * b) * Ring.inverse b := by rw [h, one_mul]
    _ = a * (b * Ring.inverse b) := mul_assoc a b _
    _ = a := by rw [Ring.mul_inverse_cancel b hb, mul_one]

private theorem ringInverse_eq_inv_of_mul_eq_one {K : Type*} [Field K] {a b : K⟦X⟧}
    (h : a * b = 1) : Ring.inverse b = b⁻¹ := by
  have h0 : b.constantCoeff ≠ 0 := fun hc ↦ by
    have h1 := congrArg PowerSeries.constantCoeff h; simp [hc] at h1
  rw [eq_ringInverse_of_mul_eq_one (R := K) h]
  calc a = a * (b * b⁻¹) := by rw [PowerSeries.mul_inv_cancel b h0, mul_one]
    _ = (a * b) * b⁻¹ := (mul_assoc a b _).symm
    _ = b⁻¹ := by rw [h, one_mul]

private theorem tsum_X_pow_eq_ringInverse {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] {m : ℕ} (hm : m ≠ 0) :
    (∑' j : ℕ, (X : R⟦X⟧) ^ (m * j)) = Ring.inverse (1 - X ^ m : R⟦X⟧) := by
  symm; refine eq_ringInverse_of_mul_eq_one (R := R) ?_; simp_rw [pow_mul]
  exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp [hm])

private theorem hasProd_pow_of_hasProd {M : Type*} [CommMonoid M] [TopologicalSpace M]
    [ContinuousMul M] {f : ℕ → M} {a : M} (h : HasProd f a) (r : ℕ) :
    HasProd (fun n ↦ f n ^ r) (a ^ r) := by
  induction r with | zero => simp | succ r ih => simpa only [pow_succ] using ih.mul h

private theorem expand_mul_comm {R : Type*} [CommRing R] {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (f : R⟦X⟧) : expand p hp (expand q hq f) = expand (q * p) (mul_ne_zero hq hp) f := by
  rw [← PowerSeries.expand_mul p hp q hq]; have h : p * q = q * p := mul_comm p q
  generalize p.mul_ne_zero hp hq = h1; generalize mul_ne_zero hq hp = h2
  revert h1 h2; rw [h]; intro h1 h2; rfl

private theorem isUnit_one_add_X_pow {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) :
    IsUnit (1 + (X : R⟦X⟧) ^ m) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one, map_pow, PowerSeries.constantCoeff_X,
    zero_pow hm, add_zero]; exact isUnit_one

private theorem isUnit_one_sub_X_pow {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) :
    IsUnit (1 - (X : R⟦X⟧) ^ m) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X,
    zero_pow hm, sub_zero]; exact isUnit_one

private theorem isUnit_rescale_neg_one_of_cc_one {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f.constantCoeff = 1) : IsUnit (rescale (-1 : R) f) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff, hf]
  exact isUnit_one

private theorem X_pow_dvd_ringInverse_one_add_sub_one {R : Type*} [CommRing R] {m : ℕ}
    (hm : m ≠ 0) : (X : R⟦X⟧) ^ m ∣ Ring.inverse (1 + X ^ m : R⟦X⟧) - 1 := by
  have hcancel := Ring.inverse_mul_cancel _ (isUnit_one_add_X_pow (R := R) hm)
  exact ⟨-Ring.inverse (1 + X ^ m : R⟦X⟧), by
    calc Ring.inverse (1 + X ^ m : R⟦X⟧) - 1
        = Ring.inverse (1 + X ^ m : R⟦X⟧) -
            Ring.inverse (1 + X ^ m : R⟦X⟧) * (1 + X ^ m) := by rw [hcancel]
      _ = (X : R⟦X⟧) ^ m * (-Ring.inverse (1 + X ^ m : R⟦X⟧)) := by ring⟩


/-! ### Generating Functions for $S_t(n)$ -/

section SchurSeriesIdentities

/-- Generating series of partitions into distinct parts satisfying predicate `P`. -/
theorem hasProd_distinct_filter_genFun {R : Type*} [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] (P : ℕ → Prop) [DecidablePred P] :
    HasProd (fun i : ℕ ↦ if P (i + 1) then (1 + X ^ (i + 1) : R⟦X⟧) else 1)
      (PowerSeries.mk fun n ↦ ((Finset.univ.filter fun p : Nat.Partition n ↦
        p.parts.Nodup ∧ ∀ a ∈ p.parts, P a).card : R)) := by
  let w : ℕ → ℕ → R := fun i c ↦ if P i ∧ c = 1 then 1 else 0
  convert hasProd_genFun w using 1
  · ext1 i; by_cases hp : P (i + 1)
    · rw [ite_eq_left hp, tsum_eq_single 0 fun j hj ↦ by simp [w, hj]]; simp [w, hp]
    · simp [hp, w]
  · ext n; rw [PowerSeries.coeff_mk, coeff_genFun]
    simp_rw [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply, w,
      Finset.prod_boole, Multiset.mem_toFinset, Finset.sum_boole]
    refine congrArg (fun s : Finset (Nat.Partition n) ↦ (s.card : R)) (Finset.ext fun p ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.nodup_iff_count_le_one]
    refine ⟨fun ⟨h1, h2⟩ i hi ↦ ⟨h2 i hi, ?_⟩, fun h ↦ ⟨fun a ↦ ?_, fun a ha ↦ (h a ha).1⟩⟩
    · have := Multiset.one_le_count_iff_mem.mpr hi; have := h1 i; omega
    · by_cases ha : a ∈ p.parts
      · exact (h a ha).2.le
      · exact (Multiset.count_eq_zero_of_notMem ha).le.trans (Nat.zero_le 1)

private theorem hasProd_schurSeries_discrete {t : ℕ} (ht_odd : Odd t)
    (R : Type*) [CommRing R] [TopologicalSpace R] [DiscreteTopology R] :
    HasProd (fun n : ℕ ↦
        if ¬ t ∣ (2 * n + 1) then Ring.inverse (1 - X ^ (2 * n + 1) : R⟦X⟧) else 1)
      (schurSeries t R) := by
  have hr : HasProd (fun i : ℕ ↦
      if Odd (i + 1) ∧ ¬ t ∣ (i + 1) then ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j) else 1)
      (schurSeries t R) := by
    convert hasProd_powerSeriesMk_card_restricted R (fun a ↦ Odd a ∧ ¬ t ∣ a) using 1
    ext n; rw [coeff_schurSeries, PowerSeries.coeff_mk, schurCount_def,
      schurPartitions_eq_restricted ht_odd]
  refine (hasProd_odd_reindex (fun m ↦
      if ¬ t ∣ m then ∑' j : ℕ, (X : R⟦X⟧) ^ (m * j) else 1) ?_).congr_fun fun n ↦ ?_
  · refine hr.congr_fun fun i ↦ ?_; by_cases ho : Odd (i + 1) <;> simp [ho]
  · by_cases hd : t ∣ (2 * n + 1)
    · simp [hd]
    · simp [hd, (tsum_X_pow_eq_ringInverse (Nat.succ_ne_zero (2 * n))).symm]

/-- Filtered infinite product `∏_{n ≥ 0, t ∤ (2n + 1)} (1 - X^{2n + 1})^{-1} = schurSeries t R`
for odd `t` in `PowerSeries.WithPiTopology`. -/
theorem hasProd_schurSeries {t : ℕ} (ht_odd : Odd t) (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun n : ℕ ↦
        if ¬ t ∣ (2 * n + 1) then Ring.inverse (1 - X ^ (2 * n + 1) : R⟦X⟧) else 1)
      (schurSeries t R) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let instTop : TopologicalSpace R := ⊥; have instDisc : DiscreteTopology R := ⟨rfl⟩
  exact eventually_coeff_of_hasProd_discrete (hasProd_schurSeries_discrete ht_odd R) d

private theorem hasProd_expand_one_sub_X_pow_odd {t : ℕ} (ht : 3 ≤ t)
    (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun k : ℕ ↦ (1 - X ^ (t * (2 * k + 1)) : R⟦X⟧))
      (expand t (by omega) (rescale (-1) (oddDistinctsSeries R))) :=
  (PowerSeries.hasProd_expand_comp (hasProd_one_sub_X_pow_odd R) t (by omega)).congr_fun
    fun _ ↦ by simp [← pow_mul]

/-- Algebraic relation
`schurSeries t R * rescale (-1) (oddDistinctsSeries R) =`
`expand t (rescale (-1) (oddDistinctsSeries R))` for odd `t ≥ 3` over any commutative ring `R`. -/
theorem schurSeries_mul_rescale_neg_one_oddDistinctsSeries {t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t)
    (R : Type*) [CommRing R] :
    schurSeries t R * rescale (-1) (oddDistinctsSeries R) =
      expand t (by omega) (rescale (-1) (oddDistinctsSeries R)) := by
  let instTop : TopologicalSpace R := ⊥; have instDisc : DiscreteTopology R := ⟨rfl⟩
  have hmul := (hasProd_schurSeries_discrete ht_odd R).mul (hasProd_one_sub_X_pow_odd R)
  have hterm : (fun n : ℕ ↦
      (if ¬ t ∣ (2 * n + 1) then Ring.inverse (1 - X ^ (2 * n + 1) : R⟦X⟧) else 1) *
        (1 - X ^ (2 * n + 1))) =
      fun n : ℕ ↦ if t ∣ (2 * n + 1) then (1 - X ^ (2 * n + 1) : R⟦X⟧) else 1 := by
    ext1 n; by_cases hd : t ∣ (2 * n + 1)
    · simp [hd]
    · simp [hd, Ring.inverse_mul_cancel _
        (isUnit_one_sub_X_pow (R := R) (Nat.succ_pos (2 * n)).ne')]
  rw [hterm] at hmul
  exact hmul.unique (hasProd_mul_reindex_of_odd ht_odd ht (fun m ↦ (1 - X ^ m : R⟦X⟧))
    (hasProd_expand_one_sub_X_pow_odd ht R))

/-- Quotient infinite product
`∏_{n ≥ 0} (1 - X^{t(2n + 1)}) (1 - X^{2n + 1})^{-1} = schurSeries t R` for odd `t ≥ 3`. -/
theorem hasProd_schurSeries_quot {t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t)
    (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun n : ℕ ↦
        (1 - X ^ (t * (2 * n + 1))) * Ring.inverse (1 - X ^ (2 * n + 1) : R⟦X⟧))
      (schurSeries t R) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let instTop : TopologicalSpace R := ⊥; have instDisc : DiscreteTopology R := ⟨rfl⟩
  have hmul := (hasProd_expand_one_sub_X_pow_odd ht R).mul (hasProd_oddsSeries R)
  have hlim : expand t (by omega) (rescale (-1) (oddDistinctsSeries R)) *
      oddsSeries R = schurSeries t R := by
    rw [← schurSeries_mul_rescale_neg_one_oddDistinctsSeries ht_odd ht R, mul_assoc,
      ← (hasProd_one_sub_X_pow_odd R).tprod_eq, mul_comm (∏' n : ℕ, _),
      oddsSeries_mul_tprod_one_sub_odd, mul_one]
  rw [hlim] at hmul; exact eventually_coeff_of_hasProd_discrete hmul d

/-- Equality form `schurSeries t R = ∏' n, (1 - X^{t(2n + 1)}) (1 - X^{2n + 1})^{-1}` over a
Hausdorff commutative ring `R` for odd `t ≥ 3`. -/
theorem schurSeries_eq_tprod {t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t)
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    schurSeries t R =
      ∏' n : ℕ, (1 - X ^ (t * (2 * n + 1))) * Ring.inverse (1 - X ^ (2 * n + 1) : R⟦X⟧) :=
  (hasProd_schurSeries_quot ht_odd ht R).tprod_eq.symm

/-- Filtered `tprod` representation of `schurSeries t R` over a Hausdorff commutative ring `R` for
odd `t`. -/
theorem schurSeries_eq_tprod_filter {t : ℕ} (ht_odd : Odd t)
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    schurSeries t R =
      ∏' n : ℕ, if ¬ t ∣ (2 * n + 1) then Ring.inverse (1 - X ^ (2 * n + 1) : R⟦X⟧) else 1 :=
  (hasProd_schurSeries ht_odd R).tprod_eq.symm

/-- Quotient of `tprod`s representation of `schurSeries t R` over a Hausdorff commutative ring `R`
for odd `t ≥ 3`. -/
theorem schurSeries_eq_tprod_mul_ringInverse {t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t)
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    schurSeries t R =
      (∏' n : ℕ, (1 - X ^ (t * (2 * n + 1)) : R⟦X⟧)) *
        Ring.inverse (∏' n : ℕ, (1 - X ^ (2 * n + 1) : R⟦X⟧)) := by
  have hden := (hasProd_one_sub_X_pow_odd R).tprod_eq
  rw [(hasProd_expand_one_sub_X_pow_odd ht R).tprod_eq,
    ← schurSeries_mul_rescale_neg_one_oddDistinctsSeries ht_odd ht R, ← hden, mul_assoc,
    eq_ringInverse_of_mul_eq_one (oddsSeries_mul_tprod_one_sub_odd R),
    mul_comm (∏' n : ℕ, _), oddsSeries_mul_tprod_one_sub_odd, mul_one]

/-- Field specialization of `schurSeries_eq_tprod_mul_ringInverse`. -/
theorem schurSeries_eq_tprod_inv {t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t)
    (K : Type*) [Field K] [TopologicalSpace K] [T2Space K] :
    schurSeries t K =
      (∏' n : ℕ, (1 - X ^ (t * (2 * n + 1)) : K⟦X⟧)) *
        (∏' n : ℕ, (1 - X ^ (2 * n + 1) : K⟦X⟧))⁻¹ := by
  rw [schurSeries_eq_tprod_mul_ringInverse ht_odd ht K,
    ringInverse_eq_inv_of_mul_eq_one (oddsSeries_mul_tprod_one_sub_odd K)]

/-- Denominator-free Euler-product identity for `t`-Schur partitions (odd `t ≥ 3`):
`schurSeries t R * E(X) * E(X^{2t}) = E(X^2) * E(X^t)` over any commutative ring `R`. -/
theorem schurSeries_mul_euler {t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t)
    (R : Type*) [CommRing R] :
    schurSeries t R * pentagonalSeries R * expand (2 * t) (by omega) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) * expand t (by omega) (pentagonalSeries R) := by
  have hO : rescale (-1) (oddDistinctsSeries R) * expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      pentagonalSeries R := by
    let instTop : TopologicalSpace R := ⊥; have instDisc : DiscreteTopology R := ⟨rfl⟩
    rw [← (hasProd_one_sub_X_pow_odd R).tprod_eq, PowerSeries.tprod_one_sub_odd_mul_expand_two]
  have hOt : expand t (by omega) (rescale (-1) (oddDistinctsSeries R)) *
      expand (2 * t) (by omega) (pentagonalSeries R) =
      expand t (by omega) (pentagonalSeries R) := by
    have h := congrArg (expand t (by omega)) hO; rwa [map_mul, expand_mul_comm] at h
  calc schurSeries t R * pentagonalSeries R * expand (2 * t) (by omega) (pentagonalSeries R)
      = (schurSeries t R * (rescale (-1) (oddDistinctsSeries R) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R))) *
          expand (2 * t) (by omega) (pentagonalSeries R) := by rw [hO]
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          (expand t (by omega) (rescale (-1) (oddDistinctsSeries R)) *
            expand (2 * t) (by omega) (pentagonalSeries R)) := by
          rw [← mul_assoc (schurSeries t R),
            schurSeries_mul_rescale_neg_one_oddDistinctsSeries ht_odd ht R]; ring
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand t (by omega) (pentagonalSeries R) := by rw [hOt]

/-- `Ring.inverse` Euler-product identity for `schurSeries t R` (odd `t ≥ 3`). -/
theorem schurSeries_eq_euler_ringInverse {t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t)
    (R : Type*) [CommRing R] :
    schurSeries t R =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) * expand t (by omega) (pentagonalSeries R) *
        Ring.inverse (pentagonalSeries R * expand (2 * t) (by omega) (pentagonalSeries R)) := by
  have hu := (PowerSeries.isUnit_pentagonalSeries R).mul
    (PowerSeries.isUnit_expand_pentagonalSeries R (by omega : 2 * t ≠ 0))
  have h := congrArg (· * Ring.inverse (pentagonalSeries R *
      expand (2 * t) (by omega) (pentagonalSeries R))) (schurSeries_mul_euler ht_odd ht R)
  rwa [mul_assoc (schurSeries t R), mul_assoc (schurSeries t R), Ring.mul_inverse_cancel _ hu,
    mul_one] at h


end SchurSeriesIdentities

/-! ### Generating Functions for $\overline{S_t}(n)$ and $\overline{S_t^r}(n)$ -/

section SchurOverpartitionGeneratingFunctions

private theorem hasProd_schurDistinctsSeries_discrete {t : ℕ} (ht_odd : Odd t)
    (R : Type*) [CommRing R] [TopologicalSpace R] [DiscreteTopology R] :
    HasProd (fun n : ℕ ↦ if ¬ t ∣ (2 * n + 1) then (1 + X ^ (2 * n + 1) : R⟦X⟧) else 1)
      (schurDistinctsSeries t R) := by
  have hr : HasProd (fun i : ℕ ↦
      if Odd (i + 1) ∧ ¬ t ∣ (i + 1) then (1 + X ^ (i + 1) : R⟦X⟧) else 1)
      (schurDistinctsSeries t R) := by
    convert hasProd_distinct_filter_genFun (R := R) (fun a ↦ Odd a ∧ ¬ t ∣ a) using 1
    ext n; rw [coeff_schurDistinctsSeries, PowerSeries.coeff_mk]
    refine congrArg (fun s : Finset (Nat.Partition n) ↦ (s.card : R)) (Finset.ext fun p ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_schurDistincts,
      mem_schurPartitions]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, fun a ha ↦ (mod_mem_schurModSet_iff ht_odd).mp (h1 a ha)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun a ha ↦ (mod_mem_schurModSet_iff ht_odd).mpr (h2 a ha), h1⟩⟩
  refine (hasProd_odd_reindex (fun m ↦ if ¬ t ∣ m then (1 + X ^ m : R⟦X⟧) else 1) ?_).congr_fun
    fun n ↦ by by_cases hd : t ∣ (2 * n + 1) <;> simp [hd]
  refine hr.congr_fun fun i ↦ ?_; by_cases ho : Odd (i + 1) <;> simp [ho]

/-- Filtered infinite product
`∏_{n ≥ 0, t ∤ (2n + 1)} (1 + X^{2n + 1}) = schurDistinctsSeries t R` for odd `t`. -/
theorem hasProd_schurDistinctsSeries {t : ℕ} (ht_odd : Odd t)
    (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun n : ℕ ↦ if ¬ t ∣ (2 * n + 1) then (1 + X ^ (2 * n + 1) : R⟦X⟧) else 1)
      (schurDistinctsSeries t R) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let instTop : TopologicalSpace R := ⊥; have instDisc : DiscreteTopology R := ⟨rfl⟩
  exact eventually_coeff_of_hasProd_discrete (hasProd_schurDistinctsSeries_discrete ht_odd R) d

private theorem hasProd_expand_one_add_X_pow_odd {t : ℕ} (ht : 3 ≤ t)
    (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun k : ℕ ↦ (1 + X ^ (t * (2 * k + 1)) : R⟦X⟧))
      (expand t (by omega) (oddDistinctsSeries R)) :=
  (PowerSeries.hasProd_expand_comp (hasProd_oddDistinctsSeries R) t (by omega)).congr_fun
    fun _ ↦ by simp [← pow_mul]

/-- Algebraic relation
`schurDistinctsSeries t R * expand t (oddDistinctsSeries R) = oddDistinctsSeries R` for odd
`t ≥ 3` over any commutative ring `R`. -/
theorem schurDistinctsSeries_mul_expand_oddDistinctsSeries {t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t)
    (R : Type*) [CommRing R] :
    schurDistinctsSeries t R * expand t (by omega) (oddDistinctsSeries R) =
      oddDistinctsSeries R := by
  let instTop : TopologicalSpace R := ⊥; have instDisc : DiscreteTopology R := ⟨rfl⟩
  have h1 := hasProd_schurDistinctsSeries_discrete ht_odd R
  have h2 := hasProd_mul_reindex_of_odd ht_odd ht (fun m ↦ (1 + X ^ m : R⟦X⟧))
    (hasProd_expand_one_add_X_pow_odd ht R)
  have hmul := h1.mul h2
  have hterm : (fun n : ℕ ↦
      (if ¬ t ∣ (2 * n + 1) then (1 + X ^ (2 * n + 1) : R⟦X⟧) else 1) *
        (if t ∣ (2 * n + 1) then (1 + X ^ (2 * n + 1) : R⟦X⟧) else 1)) =
      fun n : ℕ ↦ (1 + X ^ (2 * n + 1) : R⟦X⟧) := by
    ext1 n; by_cases hd : t ∣ (2 * n + 1) <;> simp [hd]
  rw [hterm] at hmul; exact hmul.unique (hasProd_oddDistinctsSeries R)

private theorem hasProd_ringInverse_one_add_X_pow_mul_discrete {t : ℕ} (ht : 3 ≤ t)
    (R : Type*) [CommRing R] [TopologicalSpace R] [DiscreteTopology R] :
    HasProd (fun n : ℕ ↦ Ring.inverse (1 + X ^ (t * (2 * n + 1)) : R⟦X⟧))
      (Ring.inverse (expand t (by omega) (oddDistinctsSeries R))) := by
  have ht0 : 0 < t := Nat.lt_of_lt_of_le (by decide) ht
  have hconv : HasProd (fun n : ℕ ↦ Ring.inverse (1 + X ^ (t * (2 * n + 1)) : R⟦X⟧))
      (∏' n : ℕ, Ring.inverse (1 + X ^ (t * (2 * n + 1)) : R⟦X⟧)) := by
    refine (PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
      (fun d ↦ Finset.range (d + 1)) fun d i hi ↦ ?_).multipliable.hasProd
    have hge : d + 1 ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
    have hpow : d + 1 ≤ t * (2 * i + 1) := by nlinarith
    exact (pow_dvd_pow (X : R⟦X⟧) hpow).trans
      (X_pow_dvd_ringInverse_one_add_sub_one (Nat.mul_pos ht0 (Nat.succ_pos (2 * i))).ne')
  have hmul := (hasProd_expand_one_add_X_pow_odd ht R).mul hconv
  have hterm : (fun n : ℕ ↦
      (1 + X ^ (t * (2 * n + 1)) : R⟦X⟧) * Ring.inverse (1 + X ^ (t * (2 * n + 1)) : R⟦X⟧)) =
      fun _ ↦ (1 : R⟦X⟧) := by
    ext1 n; exact Ring.mul_inverse_cancel _
      (isUnit_one_add_X_pow (Nat.mul_pos ht0 (Nat.succ_pos (2 * n))).ne')
  rw [hterm] at hmul
  have heq : (∏' n : ℕ, Ring.inverse (1 + X ^ (t * (2 * n + 1)) : R⟦X⟧)) *
      expand t (by omega) (oddDistinctsSeries R) = 1 := by
    rw [mul_comm]; exact hmul.unique hasProd_one
  rwa [← eq_ringInverse_of_mul_eq_one heq] at hconv

/-- Filtered infinite product for `\overline{S_t}(n)` (odd `t`):
`∏_{n ≥ 0, t ∤ (2n + 1)} (1 + X^{2n + 1}) (1 - X^{2n + 1})^{-1} = schurOverpartitionSeries t R`. -/
theorem hasProd_schurOverpartitionSeries_filter {t : ℕ} (ht_odd : Odd t)
    (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun n : ℕ ↦ if ¬ t ∣ (2 * n + 1) then
        (1 + X ^ (2 * n + 1)) * Ring.inverse (1 - X ^ (2 * n + 1) : R⟦X⟧) else 1)
      (schurOverpartitionSeries t R) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let instTop : TopologicalSpace R := ⊥; have instDisc : DiscreteTopology R := ⟨rfl⟩
  have hmul := (hasProd_schurDistinctsSeries_discrete ht_odd R).mul
    (hasProd_schurSeries_discrete ht_odd R)
  have hterm : (fun n : ℕ ↦
      (if ¬ t ∣ (2 * n + 1) then (1 + X ^ (2 * n + 1) : R⟦X⟧) else 1) *
        (if ¬ t ∣ (2 * n + 1) then Ring.inverse (1 - X ^ (2 * n + 1) : R⟦X⟧) else 1)) =
      fun n : ℕ ↦ if ¬ t ∣ (2 * n + 1) then
        (1 + X ^ (2 * n + 1)) * Ring.inverse (1 - X ^ (2 * n + 1) : R⟦X⟧) else 1 := by
    ext1 n; by_cases hd : ¬ t ∣ (2 * n + 1) <;> simp [hd]
  rw [hterm, ← schurOverpartitionSeries_eq_schurDistinctsSeries_mul_schurSeries] at hmul
  exact eventually_coeff_of_hasProd_discrete hmul d

/-- Infinite product representation matching Eq. (1.2) (odd `t ≥ 3`):
`∏_{n ≥ 0} (1 + X^{2n + 1}) (1 - X^{t(2n + 1)}) ((1 + X^{t(2n + 1)})(1 - X^{2n + 1}))^{-1}`
equals `schurOverpartitionSeries t R`. -/
theorem hasProd_schurOverpartitionSeries {t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t)
    (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun n : ℕ ↦
        (1 + X ^ (2 * n + 1)) * (1 - X ^ (t * (2 * n + 1))) *
          Ring.inverse ((1 + X ^ (t * (2 * n + 1))) * (1 - X ^ (2 * n + 1) : R⟦X⟧)))
      (schurOverpartitionSeries t R) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let instTop : TopologicalSpace R := ⊥; have instDisc : DiscreteTopology R := ⟨rfl⟩
  have ht0 : 0 < t := Nat.lt_of_lt_of_le (by decide) ht
  have h1 : HasProd (fun n : ℕ ↦ (1 + X ^ (2 * n + 1)) *
        Ring.inverse (1 + X ^ (t * (2 * n + 1)) : R⟦X⟧)) (schurDistinctsSeries t R) := by
    have hm := (hasProd_oddDistinctsSeries R).mul
      (hasProd_ringInverse_one_add_X_pow_mul_discrete ht R)
    have hlim : oddDistinctsSeries R *
        Ring.inverse (expand t (by omega) (oddDistinctsSeries R)) = schurDistinctsSeries t R := by
      have hu : IsUnit (expand t (by omega) (oddDistinctsSeries R)) :=
        PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
      conv_lhs => arg 1; rw [← schurDistinctsSeries_mul_expand_oddDistinctsSeries ht_odd ht R]
      rw [mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
    rwa [hlim] at hm
  have hmul := h1.mul (hasProd_schurSeries_quot ht_odd ht R)
  rw [← schurOverpartitionSeries_eq_schurDistinctsSeries_mul_schurSeries] at hmul
  have hterm : (fun n : ℕ ↦
      ((1 + X ^ (2 * n + 1)) * Ring.inverse (1 + X ^ (t * (2 * n + 1)) : R⟦X⟧)) *
        ((1 - X ^ (t * (2 * n + 1))) * Ring.inverse (1 - X ^ (2 * n + 1) : R⟦X⟧))) =
      fun n : ℕ ↦ (1 + X ^ (2 * n + 1)) * (1 - X ^ (t * (2 * n + 1))) *
        Ring.inverse ((1 + X ^ (t * (2 * n + 1))) * (1 - X ^ (2 * n + 1) : R⟦X⟧)) := by
    ext1 n
    have huA := isUnit_one_add_X_pow (R := R) (Nat.mul_pos ht0 (Nat.succ_pos (2 * n))).ne'
    have huB := isUnit_one_sub_X_pow (R := R) (Nat.succ_pos (2 * n)).ne'
    have hinv : Ring.inverse ((1 + X ^ (t * (2 * n + 1))) * (1 - X ^ (2 * n + 1) : R⟦X⟧)) =
        Ring.inverse (1 + X ^ (t * (2 * n + 1)) : R⟦X⟧) *
          Ring.inverse (1 - X ^ (2 * n + 1) : R⟦X⟧) := by
      refine eq_ringInverse_of_mul_eq_one ?_
      calc (Ring.inverse (1 + X ^ (t * (2 * n + 1)) : R⟦X⟧) *
            Ring.inverse (1 - X ^ (2 * n + 1) : R⟦X⟧)) *
            ((1 + X ^ (t * (2 * n + 1))) * (1 - X ^ (2 * n + 1)))
          = (Ring.inverse (1 + X ^ (t * (2 * n + 1)) : R⟦X⟧) * (1 + X ^ (t * (2 * n + 1)))) *
              (Ring.inverse (1 - X ^ (2 * n + 1) : R⟦X⟧) * (1 - X ^ (2 * n + 1))) := by ring
        _ = 1 := by rw [Ring.inverse_mul_cancel _ huA, Ring.inverse_mul_cancel _ huB, one_mul]
    rw [hinv]; ring
  rw [hterm] at hmul; exact eventually_coeff_of_hasProd_discrete hmul d

/-- Equality `tprod` form matching Eq. (1.2) for odd `t ≥ 3` over a Hausdorff ring `R`. -/
theorem schurOverpartitionSeries_eq_tprod {t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t)
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    schurOverpartitionSeries t R =
      ∏' n : ℕ, (1 + X ^ (2 * n + 1)) * (1 - X ^ (t * (2 * n + 1))) *
        Ring.inverse ((1 + X ^ (t * (2 * n + 1))) * (1 - X ^ (2 * n + 1) : R⟦X⟧)) :=
  (hasProd_schurOverpartitionSeries ht_odd ht R).tprod_eq.symm

/-- Quotient of `tprod`s form matching Eq. (1.2) for odd `t ≥ 3` over a Hausdorff ring `R`. -/
theorem schurOverpartitionSeries_eq_tprod_mul_ringInverse {t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t)
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    schurOverpartitionSeries t R =
      (∏' n : ℕ, (1 + X ^ (2 * n + 1) : R⟦X⟧)) *
        (∏' n : ℕ, (1 - X ^ (t * (2 * n + 1)) : R⟦X⟧)) *
        Ring.inverse ((∏' n : ℕ, (1 + X ^ (t * (2 * n + 1)) : R⟦X⟧)) *
          (∏' n : ℕ, (1 - X ^ (2 * n + 1) : R⟦X⟧))) := by
  rw [(hasProd_oddDistinctsSeries R).tprod_eq, (hasProd_expand_one_sub_X_pow_odd ht R).tprod_eq,
    (hasProd_expand_one_add_X_pow_odd ht R).tprod_eq, (hasProd_one_sub_X_pow_odd R).tprod_eq]
  have hprod : schurOverpartitionSeries t R *
      (expand t (by omega) (oddDistinctsSeries R) * rescale (-1) (oddDistinctsSeries R)) =
      oddDistinctsSeries R * expand t (by omega) (rescale (-1) (oddDistinctsSeries R)) := by
    calc schurOverpartitionSeries t R *
          (expand t (by omega) (oddDistinctsSeries R) * rescale (-1) (oddDistinctsSeries R))
        = (schurDistinctsSeries t R * expand t (by omega) (oddDistinctsSeries R)) *
            (schurSeries t R * rescale (-1) (oddDistinctsSeries R)) := by
            rw [schurOverpartitionSeries_eq_schurDistinctsSeries_mul_schurSeries]; ring
      _ = oddDistinctsSeries R * expand t (by omega) (rescale (-1) (oddDistinctsSeries R)) := by
            rw [schurDistinctsSeries_mul_expand_oddDistinctsSeries ht_odd ht R,
              schurSeries_mul_rescale_neg_one_oddDistinctsSeries ht_odd ht R]
  have hu : IsUnit (expand t (by omega) (oddDistinctsSeries R) *
      rescale (-1) (oddDistinctsSeries R)) :=
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)).mul
      (isUnit_rescale_neg_one_of_cc_one (constantCoeff_oddDistinctsSeries R))
  have hres := congrArg (· * Ring.inverse (expand t (by omega) (oddDistinctsSeries R) *
      rescale (-1) (oddDistinctsSeries R))) hprod
  rwa [mul_assoc (schurOverpartitionSeries t R), Ring.mul_inverse_cancel _ hu, mul_one] at hres

/-- Field specialization of `schurOverpartitionSeries_eq_tprod_mul_ringInverse`. -/
theorem schurOverpartitionSeries_eq_tprod_inv {t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t)
    (K : Type*) [Field K] [TopologicalSpace K] [T2Space K] :
    schurOverpartitionSeries t K =
      (∏' n : ℕ, (1 + X ^ (2 * n + 1) : K⟦X⟧)) *
        (∏' n : ℕ, (1 - X ^ (t * (2 * n + 1)) : K⟦X⟧)) *
        ((∏' n : ℕ, (1 + X ^ (t * (2 * n + 1)) : K⟦X⟧)) *
          (∏' n : ℕ, (1 - X ^ (2 * n + 1) : K⟦X⟧)))⁻¹ := by
  have hu : ((∏' n : ℕ, (1 + X ^ (t * (2 * n + 1)) : K⟦X⟧)) *
      (∏' n : ℕ, (1 - X ^ (2 * n + 1) : K⟦X⟧))).constantCoeff ≠ 0 := by
    rw [(hasProd_expand_one_add_X_pow_odd ht K).tprod_eq, (hasProd_one_sub_X_pow_odd K).tprod_eq,
      map_mul, PowerSeries.constantCoeff_expand, constantCoeff_oddDistinctsSeries, one_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_oddDistinctsSeries]
    exact one_ne_zero
  rw [schurOverpartitionSeries_eq_tprod_mul_ringInverse ht_odd ht K,
    ringInverse_eq_inv_of_mul_eq_one (PowerSeries.inv_mul_cancel _ hu)]

/-- Denominator-free Euler-product identity Eq. (1.2) for `t`-Schur overpartitions (odd
`t ≥ 3`) over any commutative ring `R`. -/
theorem schurOverpartitionSeries_mul_euler {t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t)
    (R : Type*) [CommRing R] :
    schurOverpartitionSeries t R * pentagonalSeries R ^ 2 *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) *
        expand (2 * t) (by omega) (pentagonalSeries R) ^ 3 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
        expand t (by omega) (pentagonalSeries R) ^ 2 *
        expand (4 * t) (by omega) (pentagonalSeries R) := by
  have hodd : oddDistinctsSeries R * pentagonalSeries R *
      expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 := by
    rw [mul_right_comm (oddDistinctsSeries R), oddDistinctsSeries_mul_expand_four_pentagonalSeries,
      mul_right_comm, distinctsSeries_mul_pentagonalSeries, sq]
  have hoddt : expand t (by omega) (oddDistinctsSeries R) *
      expand t (by omega) (pentagonalSeries R) *
      expand (4 * t) (by omega) (pentagonalSeries R) =
      expand (2 * t) (by omega) (pentagonalSeries R) ^ 2 := by
    have h := congrArg (expand t (by omega)) hodd
    rwa [map_mul, map_mul, map_pow, expand_mul_comm, expand_mul_comm] at h
  have hmul : (schurOverpartitionSeries t R * pentagonalSeries R ^ 2 *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) *
        expand (2 * t) (by omega) (pentagonalSeries R) ^ 3) *
        expand t (by omega) (oddDistinctsSeries R) =
      (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
        expand t (by omega) (pentagonalSeries R) ^ 2 *
        expand (4 * t) (by omega) (pentagonalSeries R)) *
        expand t (by omega) (oddDistinctsSeries R) := by
    calc _ = (schurDistinctsSeries t R * expand t (by omega) (oddDistinctsSeries R)) *
            (schurSeries t R * pentagonalSeries R *
              expand (2 * t) (by omega) (pentagonalSeries R)) *
            pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R) *
            expand (2 * t) (by omega) (pentagonalSeries R) ^ 2 := by
            rw [schurOverpartitionSeries_eq_schurDistinctsSeries_mul_schurSeries]; ring
      _ = (oddDistinctsSeries R * pentagonalSeries R *
              expand 4 (NeZero.ne 4) (pentagonalSeries R)) *
            (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
              expand t (by omega) (pentagonalSeries R)) *
            expand (2 * t) (by omega) (pentagonalSeries R) ^ 2 := by
            rw [schurDistinctsSeries_mul_expand_oddDistinctsSeries ht_odd ht R,
              schurSeries_mul_euler ht_odd ht R]; ring
      _ = _ := by rw [hodd, ← hoddt]; ring
  exact (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)).mul_right_cancel hmul

/-- `Ring.inverse` Euler-product identity Eq. (1.2) for `schurOverpartitionSeries t R` (odd
`t ≥ 3`). -/
theorem schurOverpartitionSeries_eq_euler_ringInverse {t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t)
    (R : Type*) [CommRing R] :
    schurOverpartitionSeries t R =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
        expand t (by omega) (pentagonalSeries R) ^ 2 *
        expand (4 * t) (by omega) (pentagonalSeries R) *
        Ring.inverse (pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) *
          expand (2 * t) (by omega) (pentagonalSeries R) ^ 3) := by
  have hu := (((PowerSeries.isUnit_pentagonalSeries R).pow 2).mul
    (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 4))).mul
    ((PowerSeries.isUnit_expand_pentagonalSeries R (by omega : 2 * t ≠ 0)).pow 3)
  have h' : schurOverpartitionSeries t R * (pentagonalSeries R ^ 2 *
      expand 4 (NeZero.ne 4) (pentagonalSeries R) *
      expand (2 * t) (by omega) (pentagonalSeries R) ^ 3) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
        expand t (by omega) (pentagonalSeries R) ^ 2 *
        expand (4 * t) (by omega) (pentagonalSeries R) := by
    rw [← schurOverpartitionSeries_mul_euler ht_odd ht R]; ring
  have h := congrArg (· * Ring.inverse (pentagonalSeries R ^ 2 *
      expand 4 (NeZero.ne 4) (pentagonalSeries R) *
      expand (2 * t) (by omega) (pentagonalSeries R) ^ 3)) h'
  rwa [mul_assoc (schurOverpartitionSeries t R), Ring.mul_inverse_cancel _ hu, mul_one] at h

/-- Infinite product representation matching Eq. (1.3) for `r`-tuples of `t`-Schur
overpartitions (odd `t ≥ 3`). -/
theorem hasProd_schurOverpartitionTupleSeries {t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t) (r : ℕ)
    (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun n : ℕ ↦
        ((1 + X ^ (2 * n + 1)) * (1 - X ^ (t * (2 * n + 1))) *
          Ring.inverse ((1 + X ^ (t * (2 * n + 1))) * (1 - X ^ (2 * n + 1) : R⟦X⟧))) ^ r)
      (schurOverpartitionTupleSeries t r R) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let instTop : TopologicalSpace R := ⊥; have instDisc : DiscreteTopology R := ⟨rfl⟩
  have hp := hasProd_pow_of_hasProd (hasProd_schurOverpartitionSeries ht_odd ht R) r
  rw [← schurOverpartitionTupleSeries_eq_pow] at hp
  exact eventually_coeff_of_hasProd_discrete hp d

/-- Equality `tprod` form matching Eq. (1.3) for odd `t ≥ 3` over a Hausdorff ring `R`. -/
theorem schurOverpartitionTupleSeries_eq_tprod {t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t) (r : ℕ)
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    schurOverpartitionTupleSeries t r R =
      ∏' n : ℕ, ((1 + X ^ (2 * n + 1)) * (1 - X ^ (t * (2 * n + 1))) *
        Ring.inverse ((1 + X ^ (t * (2 * n + 1))) * (1 - X ^ (2 * n + 1) : R⟦X⟧))) ^ r :=
  (hasProd_schurOverpartitionTupleSeries ht_odd ht r R).tprod_eq.symm

/-- Quotient of `tprod`s form matching Eq. (1.3) for odd `t ≥ 3` over a Hausdorff ring `R`. -/
theorem schurOverpartitionTupleSeries_eq_tprod_mul_ringInverse {t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t)
    (r : ℕ) (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    schurOverpartitionTupleSeries t r R =
      (∏' n : ℕ, (1 + X ^ (2 * n + 1) : R⟦X⟧)) ^ r *
        (∏' n : ℕ, (1 - X ^ (t * (2 * n + 1)) : R⟦X⟧)) ^ r *
        Ring.inverse ((∏' n : ℕ, (1 + X ^ (t * (2 * n + 1)) : R⟦X⟧)) *
          (∏' n : ℕ, (1 - X ^ (2 * n + 1) : R⟦X⟧))) ^ r := by
  rw [schurOverpartitionTupleSeries_eq_pow,
    schurOverpartitionSeries_eq_tprod_mul_ringInverse ht_odd ht R]; ring

/-- Field specialization of `schurOverpartitionTupleSeries_eq_tprod_mul_ringInverse`. -/
theorem schurOverpartitionTupleSeries_eq_tprod_inv {t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t) (r : ℕ)
    (K : Type*) [Field K] [TopologicalSpace K] [T2Space K] :
    schurOverpartitionTupleSeries t r K =
      (∏' n : ℕ, (1 + X ^ (2 * n + 1) : K⟦X⟧)) ^ r *
        (∏' n : ℕ, (1 - X ^ (t * (2 * n + 1)) : K⟦X⟧)) ^ r *
        (((∏' n : ℕ, (1 + X ^ (t * (2 * n + 1)) : K⟦X⟧)) *
          (∏' n : ℕ, (1 - X ^ (2 * n + 1) : K⟦X⟧)))⁻¹) ^ r := by
  rw [schurOverpartitionTupleSeries_eq_pow, schurOverpartitionSeries_eq_tprod_inv ht_odd ht K]; ring

/-- Denominator-free Euler-product identity Eq. (1.3) for `r`-tuples of `t`-Schur
overpartitions (odd `t ≥ 3`) over any commutative ring `R`. -/
theorem schurOverpartitionTupleSeries_mul_euler {t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t) (r : ℕ)
    (R : Type*) [CommRing R] :
    schurOverpartitionTupleSeries t r R * pentagonalSeries R ^ (2 * r) *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ r *
        expand (2 * t) (by omega) (pentagonalSeries R) ^ (3 * r) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ (3 * r) *
        expand t (by omega) (pentagonalSeries R) ^ (2 * r) *
        expand (4 * t) (by omega) (pentagonalSeries R) ^ r := by
  have h := congrArg (· ^ r) (schurOverpartitionSeries_mul_euler ht_odd ht R)
  rw [schurOverpartitionTupleSeries_eq_pow]; simpa only [mul_pow, ← pow_mul] using h

/-- `Ring.inverse` Euler-product identity Eq. (1.3) for `schurOverpartitionTupleSeries t r R`
(odd `t ≥ 3`). -/
theorem schurOverpartitionTupleSeries_eq_euler_ringInverse {t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t)
    (r : ℕ) (R : Type*) [CommRing R] :
    schurOverpartitionTupleSeries t r R =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ (3 * r) *
        expand t (by omega) (pentagonalSeries R) ^ (2 * r) *
        expand (4 * t) (by omega) (pentagonalSeries R) ^ r *
        Ring.inverse (pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) *
          expand (2 * t) (by omega) (pentagonalSeries R) ^ 3) ^ r := by
  rw [schurOverpartitionTupleSeries_eq_pow,
    schurOverpartitionSeries_eq_euler_ringInverse ht_odd ht R]
  simp only [mul_pow, ← pow_mul]

end SchurOverpartitionGeneratingFunctions

end Papers.arxiv_2508_16346
