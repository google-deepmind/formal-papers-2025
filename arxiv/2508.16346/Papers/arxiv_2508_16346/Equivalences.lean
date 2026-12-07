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

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Section 1 Combinatorial Equivalences and Exact Evaluations

Combinatorial partition equivalences for $t$-Schur partitions $S_t(n)$, Nadji–Ahmia's $2n$
partition equivalence for $\overline{S_t}(n)$, the exact evaluation $\overline{S_5}(6) = 8$,
and non-vacuity witnesses for `IsSchurOverpartition`.

## Main declarations

- `Papers.arxiv_2508_16346.twoRegularTDistinctPartitions`,
  `Papers.arxiv_2508_16346.distinctNotDivisiblePartitions`,
  `Papers.arxiv_2508_16346.schurCount_eq_card_twoRegularTDistinct`,
  `Papers.arxiv_2508_16346.schurCount_eq_card_distinctNotDivisible`.
- `Papers.arxiv_2508_16346.nadjiDoublePartitions`,
  `Papers.arxiv_2508_16346.schurOverpartitionCount_eq_card_nadjiDoublePartitions`.
- `Papers.arxiv_2508_16346.schurOverpartitionCount_five_six`,
  `Papers.arxiv_2508_16346.schurOverpartitions_five_six_eq`,
  `Papers.arxiv_2508_16346.exists_isSchurOverpartition_and_not`.

## Source correspondence

- `t-_Schur_Overpartions.tex`, Section 1 (`Introduction`,
  lines 80–105): 2-regular $t$-distinct and distinct non-$t$-divisible equivalences,
  $\overline{S_5}(6) = 8$, and Nadji–Ahmia's $2n$ equivalence.

## Formalization Notes

None.
-/

public section

open Nat.Partition
open PowerSeries (X expand rescale pentagonalSeries)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2508_16346

/-! ### Private Helpers -/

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

private theorem hasProd_expand_one_sub_X_pow_odd {t : ℕ} (ht : 3 ≤ t)
    (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun k : ℕ ↦ (1 - X ^ (t * (2 * k + 1)) : R⟦X⟧))
      (expand t (by omega) (rescale (-1) (oddDistinctsSeries R))) :=
  (PowerSeries.hasProd_expand_comp (hasProd_one_sub_X_pow_odd R) t (by omega)).congr_fun
    fun _ ↦ by simp [← pow_mul]

/-! ### Equivalent Partition Classes for $S_t(n)$ -/

section PartitionEquivalences

/-- Finite set of partitions of `n` into `2`-regular (odd) and `t`-distinct (multiplicity `< t`)
parts. -/
def twoRegularTDistinctPartitions (t n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun p ↦ (∀ a ∈ p.parts, Odd a) ∧ (∀ a ∈ p.parts, p.parts.count a < t)
theorem twoRegularTDistinctPartitions_def (t n : ℕ) :
    twoRegularTDistinctPartitions t n =
      Finset.univ.filter fun p ↦ (∀ a ∈ p.parts, Odd a) ∧ (∀ a ∈ p.parts, p.parts.count a < t) :=
  by rfl
@[simp, grind =] theorem mem_twoRegularTDistinctPartitions {t n : ℕ} {p : Nat.Partition n} :
    p ∈ twoRegularTDistinctPartitions t n ↔
      (∀ a ∈ p.parts, Odd a) ∧ (∀ a ∈ p.parts, p.parts.count a < t) := by
  simp [twoRegularTDistinctPartitions_def]

/-- Finite set of partitions of `n` into distinct parts not divisible by `t`. -/
def distinctNotDivisiblePartitions (t n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun p ↦ p.parts.Nodup ∧ ∀ a ∈ p.parts, ¬ t ∣ a
theorem distinctNotDivisiblePartitions_def (t n : ℕ) : distinctNotDivisiblePartitions t n =
    Finset.univ.filter fun p ↦ p.parts.Nodup ∧ ∀ a ∈ p.parts, ¬ t ∣ a := by rfl
@[simp, grind =] theorem mem_distinctNotDivisiblePartitions {t n : ℕ} {p : Nat.Partition n} :
    p ∈ distinctNotDivisiblePartitions t n ↔ p.parts.Nodup ∧ ∀ a ∈ p.parts, ¬ t ∣ a := by
  simp [distinctNotDivisiblePartitions_def]


private theorem twoRegularTDistinctSeries_eq_schurSeries {t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t)
    (R : Type*) [CommRing R] :
    (PowerSeries.mk fun k ↦ ((twoRegularTDistinctPartitions t k).card : R)) = schurSeries t R := by
  have ht0 : 0 < t := Nat.lt_of_lt_of_le (by decide) ht
  let instTop : TopologicalSpace R := ⊥; have instDisc : DiscreteTopology R := ⟨rfl⟩
  let S2t : R⟦X⟧ := PowerSeries.mk fun k ↦ ((twoRegularTDistinctPartitions t k).card : R)
  let w : ℕ → ℕ → R := fun i c ↦ if Odd i ∧ c < t then 1 else 0
  have hgf : HasProd (fun i : ℕ ↦
      if Odd (i + 1) then ∑ j ∈ Finset.range t, (X : R⟦X⟧) ^ ((i + 1) * j) else 1) S2t := by
    convert hasProd_genFun w using 1
    · ext1 i; by_cases ho : Odd (i + 1)
      · have hts : (∑' j : ℕ, w (i + 1) (j + 1) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) =
            ∑ k ∈ Finset.range (t - 1), (X : R⟦X⟧) ^ ((i + 1) * (1 + k)) := by
          rw [tsum_eq_sum (s := Finset.range (t - 1)) fun b hb ↦ by
            have hnot : ¬ b + 1 < t := by simp only [Finset.mem_range] at hb; omega
            simp [w, ho, hnot]]
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          have hlt : b + 1 < t := by rw [Finset.mem_range] at hb; omega
          simp [w, ho, hlt, add_comm 1 b]
        rw [ite_eq_left ho, Finset.sum_range_eq_add_Ico _ ht0, Finset.sum_Ico_eq_sum_range,
          mul_zero, pow_zero]
        exact congrArg (1 + ·) hts.symm
      · rw [ite_eq_right ho]; simp [w, ho]
    · ext k; rw [PowerSeries.coeff_mk, coeff_genFun]
      simp_rw [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply, w,
        Finset.prod_boole, Multiset.mem_toFinset, Finset.sum_boole]
      refine congrArg (fun s : Finset (Nat.Partition k) ↦ (s.card : R)) (Finset.ext fun p ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_twoRegularTDistinctPartitions,
        forall_and]
  have hodd := hasProd_odd_reindex (fun m ↦ ∑ j ∈ Finset.range t, (X : R⟦X⟧) ^ (m * j)) hgf
  have hmul := hodd.mul (hasProd_one_sub_X_pow_odd R)
  have hterm : (fun k : ℕ ↦
      (∑ j ∈ Finset.range t, (X : R⟦X⟧) ^ ((2 * k + 1) * j)) * (1 - X ^ (2 * k + 1))) =
      fun k : ℕ ↦ (1 - X ^ (t * (2 * k + 1)) : R⟦X⟧) := by
    ext1 k; simp_rw [pow_mul, geom_sum_mul_neg, ← pow_mul, mul_comm (2 * k + 1) t]
  rw [hterm] at hmul
  have hmul_eq : S2t * rescale (-1) (oddDistinctsSeries R) =
      schurSeries t R * rescale (-1) (oddDistinctsSeries R) := by
    rw [schurSeries_mul_rescale_neg_one_oddDistinctsSeries ht_odd ht R]
    exact hmul.unique (hasProd_expand_one_sub_X_pow_odd ht R)
  exact (isUnit_rescale_neg_one_of_cc_one (constantCoeff_oddDistinctsSeries R)).mul_right_cancel
    hmul_eq

/-- For odd `t ≥ 3`, `S_t(n)` equals the number of partitions of `n` into `2`-regular (odd) and
`t`-distinct parts. -/
theorem schurCount_eq_card_twoRegularTDistinct {t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t) (n : ℕ) :
    schurCount t n = (twoRegularTDistinctPartitions t n).card := by
  have h := congrArg (PowerSeries.coeff n) (twoRegularTDistinctSeries_eq_schurSeries ht_odd ht ℤ)
  simpa using h.symm

private theorem distinctNotDivisibleSeries_eq_schurSeries {t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t)
    (R : Type*) [CommRing R] :
    (PowerSeries.mk fun k ↦ ((distinctNotDivisiblePartitions t k).card : R)) = schurSeries t R := by
  let Snd : R⟦X⟧ := PowerSeries.mk fun k ↦ ((distinctNotDivisiblePartitions t k).card : R)
  have hdist : Snd * expand t (by omega) (distinctsSeries R) = distinctsSeries R := by
    let instTop : TopologicalSpace R := ⊥; have instDisc : DiscreteTopology R := ⟨rfl⟩
    have h1 : HasProd (fun i : ℕ ↦ if ¬ t ∣ (i + 1) then (1 + X ^ (i + 1) : R⟦X⟧) else 1) Snd := by
      simpa [Snd, distinctNotDivisiblePartitions_def] using
        hasProd_distinct_filter_genFun (R := R) (fun a ↦ ¬ t ∣ a)
    have hexp : HasProd (fun k : ℕ ↦ (1 + X ^ (t * (k + 1)) : R⟦X⟧))
        (expand t (by omega) (distinctsSeries R)) :=
      (PowerSeries.hasProd_expand_comp (hasProd_distinctsSeries R) t (by omega)).congr_fun
        fun _ ↦ by simp [← pow_mul]
    have hmul := h1.mul (hasProd_mul_succ_reindex ht (fun m ↦ (1 + X ^ m : R⟦X⟧)) hexp)
    have hterm : (fun i : ℕ ↦
        (if ¬ t ∣ (i + 1) then (1 + X ^ (i + 1) : R⟦X⟧) else 1) *
          (if t ∣ (i + 1) then (1 + X ^ (i + 1) : R⟦X⟧) else 1)) =
        fun i : ℕ ↦ (1 + X ^ (i + 1) : R⟦X⟧) := by
      ext1 i; by_cases hd : t ∣ (i + 1) <;> simp [hd]
    rw [hterm] at hmul; exact hmul.unique (hasProd_distinctsSeries R)
  have hexp : expand t (by omega) (distinctsSeries R) * expand t (by omega) (pentagonalSeries R) =
      expand (2 * t) (by omega) (pentagonalSeries R) := by
    rw [← map_mul, distinctsSeries_mul_pentagonalSeries, expand_mul_comm]
  have heuler : Snd * pentagonalSeries R * expand (2 * t) (by omega) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) * expand t (by omega) (pentagonalSeries R) := by
    calc Snd * pentagonalSeries R * expand (2 * t) (by omega) (pentagonalSeries R)
        = (Snd * expand t (by omega) (distinctsSeries R)) * pentagonalSeries R *
            expand t (by omega) (pentagonalSeries R) := by rw [← hexp]; ring
      _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) *
            expand t (by omega) (pentagonalSeries R) := by
          rw [hdist, distinctsSeries_mul_pentagonalSeries]
  rw [← schurSeries_mul_euler ht_odd ht R] at heuler
  exact (PowerSeries.isUnit_pentagonalSeries R).mul_right_cancel
    ((PowerSeries.isUnit_expand_pentagonalSeries R (by omega : 2 * t ≠ 0)).mul_right_cancel heuler)

/-- For odd `t ≥ 3`, `S_t(n)` equals the number of partitions of `n` into distinct parts not
divisible by `t`. -/
theorem schurCount_eq_card_distinctNotDivisible {t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t) (n : ℕ) :
    schurCount t n = (distinctNotDivisiblePartitions t n).card := by
  have h := congrArg (PowerSeries.coeff n) (distinctNotDivisibleSeries_eq_schurSeries ht_odd ht ℤ)
  simpa using h.symm


end PartitionEquivalences

/-! ### Nadji–Ahmia's $2n$ Partition Equivalence -/

section NadjiDoublePartitions

/-- The finite set of partitions of `2 * n` into parts not divisible by `t` where every odd part
present has multiplicity `2` and every even part present has multiplicity `1`. -/
def nadjiDoublePartitions (t n : ℕ) : Finset (Nat.Partition (2 * n)) :=
  Finset.univ.filter fun p ↦ (∀ a ∈ p.parts, ¬ t ∣ a) ∧
    (∀ a ∈ p.parts, Odd a → p.parts.count a = 2) ∧ (∀ a ∈ p.parts, Even a → p.parts.count a = 1)
theorem nadjiDoublePartitions_def (t n : ℕ) :
    nadjiDoublePartitions t n = Finset.univ.filter fun p ↦ (∀ a ∈ p.parts, ¬ t ∣ a) ∧
      (∀ a ∈ p.parts, Odd a → p.parts.count a = 2) ∧
      (∀ a ∈ p.parts, Even a → p.parts.count a = 1) := by rfl
@[simp, grind =] theorem mem_nadjiDoublePartitions {t n : ℕ} {p : Nat.Partition (2 * n)} :
    p ∈ nadjiDoublePartitions t n ↔ (∀ a ∈ p.parts, ¬ t ∣ a) ∧
      (∀ a ∈ p.parts, Odd a → p.parts.count a = 2) ∧
      (∀ a ∈ p.parts, Even a → p.parts.count a = 1) := by simp [nadjiDoublePartitions_def]

private theorem nadjiAllSeries_eq {t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t) (R : Type*) [CommRing R] :
    (PowerSeries.mk fun m ↦ ((Finset.univ.filter fun p : Nat.Partition m ↦
        (∀ a ∈ p.parts, ¬ t ∣ a) ∧ (∀ a ∈ p.parts, Odd a → p.parts.count a = 2) ∧
        (∀ a ∈ p.parts, Even a → p.parts.count a = 1)).card : R)) =
      expand 2 (NeZero.ne 2) (schurOverpartitionSeries t R) := by
  let instTop : TopologicalSpace R := ⊥; have instDisc : DiscreteTopology R := ⟨rfl⟩
  let nadjiAll (m : ℕ) : Finset (Nat.Partition m) := Finset.univ.filter fun p ↦
    (∀ a ∈ p.parts, ¬ t ∣ a) ∧ (∀ a ∈ p.parts, Odd a → p.parts.count a = 2) ∧
      (∀ a ∈ p.parts, Even a → p.parts.count a = 1)
  let F : R⟦X⟧ := PowerSeries.mk fun m ↦ ((nadjiAll m).card : R)
  let w : ℕ → ℕ → R := fun i c ↦
    if ¬ t ∣ i ∧ ((Odd i ∧ c = 2) ∨ (Even i ∧ c = 1)) then 1 else 0
  have hF : HasProd (fun i : ℕ ↦
      if ¬ t ∣ (i + 1) then
        if Odd (i + 1) then (1 + X ^ (2 * (i + 1)) : R⟦X⟧) else (1 + X ^ (i + 1) : R⟦X⟧)
      else 1) F := by
    convert hasProd_genFun w using 1
    · ext1 i; by_cases hd : t ∣ (i + 1)
      · simp [hd, w]
      · by_cases ho : Odd (i + 1)
        · have he : ¬ Even (i + 1) := Nat.not_even_iff_odd.mpr ho
          rw [ite_eq_left hd, ite_eq_left ho, tsum_eq_single 1 fun j hj ↦ by
            have hj2 : j + 1 ≠ 2 := by omega
            simp [w, hd, ho, he, hj2]]
          simp [w, hd, ho, mul_comm 2 (i + 1)]
        · have he : Even (i + 1) := Nat.not_odd_iff_even.mp ho
          rw [ite_eq_left hd, ite_eq_right ho, tsum_eq_single 0 fun j hj ↦ by
            simp [w, hd, ho, he, hj]]
          simp [w, hd, he]
    · ext m; rw [PowerSeries.coeff_mk, coeff_genFun]
      simp_rw [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply, w,
        Finset.prod_boole, Multiset.mem_toFinset, Finset.sum_boole]
      refine congrArg (fun s : Finset (Nat.Partition m) ↦ (s.card : R)) (Finset.ext fun p ↦ ?_)
      simp only [nadjiAll, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨h1, h2, h3⟩ a ha ↦ ⟨h1 a ha, ?_⟩,
        fun h ↦ ⟨fun a ha ↦ (h a ha).1, fun a ha ho ↦ ?_, fun a ha he ↦ ?_⟩⟩
      · rcases Nat.even_or_odd a with he | ho
        · exact Or.inr ⟨he, h3 a ha he⟩
        · exact Or.inl ⟨ho, h2 a ha ho⟩
      · rcases (h a ha).2 with ⟨_, h2⟩ | ⟨he, _⟩
        · exact h2
        · exact absurd ho (Nat.not_odd_iff_even.mpr he)
      · rcases (h a ha).2 with ⟨ho, _⟩ | ⟨_, h1⟩
        · exact absurd he (Nat.not_even_iff_odd.mpr ho)
        · exact h1
  have hodd : HasProd (fun i : ℕ ↦
      if Odd (i + 1) ∧ ¬ t ∣ (i + 1) then (1 + X ^ (2 * (i + 1)) : R⟦X⟧) else 1)
      (expand 2 (NeZero.ne 2) (schurDistinctsSeries t R)) := by
    have hexp : HasProd (fun k : ℕ ↦
        if ¬ t ∣ (2 * k + 1) then (1 + X ^ (2 * (2 * k + 1)) : R⟦X⟧) else 1)
        (expand 2 (NeZero.ne 2) (schurDistinctsSeries t R)) :=
      (PowerSeries.hasProd_expand_comp
        (hasProd_schurDistinctsSeries ht_odd R) 2 (NeZero.ne 2)).congr_fun fun k ↦ by
        by_cases hd : ¬ t ∣ (2 * k + 1) <;> simp [hd, ← pow_mul]
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b h ↦ by dsimp at h; omega
    refine (hinj.hasProd_iff fun i hi ↦ ?_).mp (hexp.congr_fun fun k ↦ ?_)
    · have hne : ¬ Odd (i + 1) := fun ⟨k, hk⟩ ↦ hi ⟨k, by dsimp; omega⟩
      simp [hne]
    · have ho : Odd (2 * k + 1) := ⟨k, rfl⟩; simp [ho]
  have heven : HasProd (fun i : ℕ ↦
      if Even (i + 1) ∧ ¬ t ∣ (i + 1) then (1 + X ^ (i + 1) : R⟦X⟧) else 1)
      (expand 2 (NeZero.ne 2) (schurSeries t R)) := by
    rw [← distinctNotDivisibleSeries_eq_schurSeries ht_odd ht R]
    let Snd : R⟦X⟧ := PowerSeries.mk fun k ↦ ((distinctNotDivisiblePartitions t k).card : R)
    have h1 : HasProd (fun k : ℕ ↦ if ¬ t ∣ (k + 1) then (1 + X ^ (k + 1) : R⟦X⟧) else 1) Snd := by
      simpa [Snd, distinctNotDivisiblePartitions_def] using
        hasProd_distinct_filter_genFun (R := R) (fun a ↦ ¬ t ∣ a)
    have hexp : HasProd (fun k : ℕ ↦
        if ¬ t ∣ (k + 1) then (1 + X ^ (2 * (k + 1)) : R⟦X⟧) else 1)
        (expand 2 (NeZero.ne 2) Snd) :=
      (PowerSeries.hasProd_expand_comp h1 2 (NeZero.ne 2)).congr_fun fun k ↦ by
        by_cases hd : ¬ t ∣ (k + 1) <;> simp [hd, ← pow_mul]
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b h ↦ by dsimp at h; omega
    refine (hinj.hasProd_iff fun i hi ↦ ?_).mp (hexp.congr_fun fun k ↦ ?_)
    · have hne : ¬ Even (i + 1) := by
        rw [Nat.not_even_iff_odd]; rcases Nat.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m, by omega⟩
        · exact absurd ⟨m, rfl⟩ hi
      simp [hne]
    · have hev : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
      have hdvd : t ∣ (2 * k + 1 + 1) ↔ t ∣ (k + 1) := by
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
        exact (by rw [Nat.coprime_comm]; exact ht_odd.coprime_two_left :
          Nat.Coprime t 2).dvd_mul_left
      simp [hev, hdvd, show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
  have hmul := hodd.mul heven
  have hterm : (fun i : ℕ ↦
      (if Odd (i + 1) ∧ ¬ t ∣ (i + 1) then (1 + X ^ (2 * (i + 1)) : R⟦X⟧) else 1) *
        (if Even (i + 1) ∧ ¬ t ∣ (i + 1) then (1 + X ^ (i + 1) : R⟦X⟧) else 1)) =
      fun i : ℕ ↦ if ¬ t ∣ (i + 1) then
        if Odd (i + 1) then (1 + X ^ (2 * (i + 1)) : R⟦X⟧) else (1 + X ^ (i + 1) : R⟦X⟧)
      else 1 := by
    ext1 i; by_cases hd : t ∣ (i + 1)
    · simp [hd]
    · rcases Nat.even_or_odd (i + 1) with he | ho
      · simp [hd, he, Nat.not_odd_iff_even.mpr he]
      · simp [hd, ho, Nat.not_even_iff_odd.mpr ho]
  rw [hterm, ← map_mul, ← schurOverpartitionSeries_eq_schurDistinctsSeries_mul_schurSeries] at hmul
  exact hF.unique hmul

/-- Nadji–Ahmia's $2n$ equivalence (odd `t ≥ 3`): `\overline{S_t}(n)` equals the number of
partitions of `2 * n` into parts not divisible by `t`, where every odd part present has
multiplicity `2` and every even part present has multiplicity `1`. -/
theorem schurOverpartitionCount_eq_card_nadjiDoublePartitions {t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t)
    (n : ℕ) :
    schurOverpartitionCount t n = (nadjiDoublePartitions t n).card := by
  have hc := congrArg (PowerSeries.coeff (2 * n)) (nadjiAllSeries_eq ht_odd ht ℤ)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_expand_mul, coeff_schurOverpartitionSeries] at hc
  exact_mod_cast hc.symm

end NadjiDoublePartitions

/-! ### Exact Evaluation $\overline{S_5}(6) = 8$ and Non-Vacuity Witnesses -/

section SmallEvaluationsAndWitnesses

/-- Exact evaluation `\overline{S_5}(6) = 8`, computed via `X ^ 7`-truncated generating series. -/
theorem schurOverpartitionCount_five_six : schurOverpartitionCount 5 6 = 8 := by
  let S : ℤ⟦X⟧ := 1 + (2 : ℤ) • X + (2 : ℤ) • X ^ 2 + (4 : ℤ) • X ^ 3 +
    (6 : ℤ) • X ^ 4 + (6 : ℤ) • X ^ 5 + (8 : ℤ) • X ^ 6
  have hS6 : S.coeff 6 = 8 := by simp [S, PowerSeries.coeff_X]
  have htrunc : (X : ℤ⟦X⟧) ^ 7 ∣ schurOverpartitionSeries 5 ℤ -
      ((1 + X) * Ring.inverse (1 - X : ℤ⟦X⟧)) *
        ((1 + X ^ 3) * Ring.inverse (1 - X ^ 3 : ℤ⟦X⟧)) := by
    let instTop : TopologicalSpace ℤ := ⊥; have instDisc : DiscreteTopology ℤ := ⟨rfl⟩
    let g : ℕ → ℤ⟦X⟧ := fun n ↦ if ¬ 5 ∣ (2 * n + 1) then
      (1 + X ^ (2 * n + 1)) * Ring.inverse (1 - X ^ (2 * n + 1) : ℤ⟦X⟧) else 1
    have hp := hasProd_schurOverpartitionSeries_filter (by decide : Odd 5) ℤ
    rw [PowerSeries.X_pow_dvd_iff]; intro d hd
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (eventually_coeff_of_hasProd_discrete hp d)
    have hcut : (∏ i ∈ s₀ ∪ Finset.range 3, g i).coeff d = (∏ i ∈ Finset.range 3, g i).coeff d := by
      refine PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
        Finset.subset_union_right fun i hi ↦ ?_
      have hi3 : 3 ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2)
      dsimp only [g]; by_cases h5 : 5 ∣ (2 * i + 1)
      · rw [ite_eq_right (not_not.mpr h5), sub_self]; exact dvd_zero _
      · rw [ite_eq_left h5]
        have hc := Ring.inverse_mul_cancel _
          (isUnit_one_sub_X_pow (R := ℤ) (Nat.succ_pos (2 * i)).ne')
        have hdiff : (1 + (X : ℤ⟦X⟧) ^ (2 * i + 1)) *
              Ring.inverse (1 - X ^ (2 * i + 1) : ℤ⟦X⟧) - 1 =
            (X : ℤ⟦X⟧) ^ (2 * i + 1) * (2 * Ring.inverse (1 - X ^ (2 * i + 1) : ℤ⟦X⟧)) := by
          calc _ = (1 + X ^ (2 * i + 1)) * Ring.inverse (1 - X ^ (2 * i + 1) : ℤ⟦X⟧) -
                  Ring.inverse (1 - X ^ (2 * i + 1) : ℤ⟦X⟧) * (1 - X ^ (2 * i + 1)) := by rw [hc]
            _ = _ := by ring
        rw [hdiff]; exact dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) (by omega)) _
    have hprod3 : (∏ i ∈ Finset.range 3, g i) =
        ((1 + X) * Ring.inverse (1 - X : ℤ⟦X⟧)) *
          ((1 + X ^ 3) * Ring.inverse (1 - X ^ 3 : ℤ⟦X⟧)) := by
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
      have h0 : g 0 = (1 + X) * Ring.inverse (1 - X : ℤ⟦X⟧) := by simp [g]
      have h1 : g 1 = (1 + X ^ 3) * Ring.inverse (1 - X ^ 3 : ℤ⟦X⟧) := by simp [g]
      have h2 : g 2 = 1 := by simp [g]
      rw [h0, h1, h2, mul_one]
    rw [map_sub, sub_eq_zero, ← hs₀ _ Finset.subset_union_left, hcut, hprod3]
  have hu1 : IsUnit (1 - X : ℤ⟦X⟧) := by simpa using isUnit_one_sub_X_pow (R := ℤ) one_ne_zero
  have hu3 : IsUnit (1 - X ^ 3 : ℤ⟦X⟧) := isUnit_one_sub_X_pow (by decide)
  have hmul_dvd : (X : ℤ⟦X⟧) ^ 7 ∣
      (1 - X) * (1 - X ^ 3) * schurOverpartitionSeries 5 ℤ - (1 + X) * (1 + X ^ 3) := by
    have h1 := dvd_mul_of_dvd_right htrunc ((1 - X : ℤ⟦X⟧) * (1 - X ^ 3))
    have heq : (1 - (X : ℤ⟦X⟧)) * (1 - X ^ 3) * (((1 + X) * Ring.inverse (1 - X : ℤ⟦X⟧)) *
          ((1 + X ^ 3) * Ring.inverse (1 - X ^ 3 : ℤ⟦X⟧))) = (1 + X) * (1 + X ^ 3) := by
      calc _ = ((1 - X) * Ring.inverse (1 - X : ℤ⟦X⟧)) *
              ((1 - X ^ 3) * Ring.inverse (1 - X ^ 3 : ℤ⟦X⟧)) * ((1 + X) * (1 + X ^ 3)) := by ring
        _ = _ := by
          rw [Ring.mul_inverse_cancel _ hu1, Ring.mul_inverse_cancel _ hu3, one_mul, one_mul]
    rwa [mul_sub, heq] at h1
  have hpoly : (X : ℤ⟦X⟧) ^ 7 ∣ (1 + X) * (1 + X ^ 3) - (1 - X) * (1 - X ^ 3) * S :=
    ⟨10 + 2 * X ^ 2 - 8 * X ^ 3, by dsimp [S]; ring⟩
  obtain ⟨q, hq⟩ := show (X : ℤ⟦X⟧) ^ 7 ∣ (1 - X) * (1 - X ^ 3) * (schurOverpartitionSeries 5 ℤ - S)
    by have h := dvd_add hmul_dvd hpoly; rwa [sub_add_sub_cancel, ← mul_sub] at h
  have hdvdS : (X : ℤ⟦X⟧) ^ 7 ∣ schurOverpartitionSeries 5 ℤ - S :=
    ⟨Ring.inverse ((1 - X : ℤ⟦X⟧) * (1 - X ^ 3)) * q, by
      calc _ = Ring.inverse ((1 - X : ℤ⟦X⟧) * (1 - X ^ 3)) *
              ((1 - X) * (1 - X ^ 3) * (schurOverpartitionSeries 5 ℤ - S)) := by
              rw [← mul_assoc, Ring.inverse_mul_cancel _ (hu1.mul hu3), one_mul]
        _ = _ := by rw [hq]; ring⟩
  have hcoeff6 := PowerSeries.X_pow_dvd_iff.mp hdvdS 6 (by decide)
  rw [map_sub, sub_eq_zero, coeff_schurOverpartitionSeries, hS6] at hcoeff6
  exact_mod_cast hcoeff6

/-- Explicit enumeration of all $8$ `5`-Schur overpartitions of `6`:
`(1^6), (\overline{1},1^5), (3,1^3), (\overline{3},1^3), (3,\overline{1},1^2),
(\overline{3},\overline{1},1^2), (3^2), (\overline{3},3)`. -/
theorem schurOverpartitions_five_six_eq :
    let p1 : Nat.Partition 6 := ⟨[1, 1, 1, 1, 1, 1], by decide, by decide⟩
    let p2 : Nat.Partition 6 := ⟨[3, 1, 1, 1], by decide, by decide⟩
    let p3 : Nat.Partition 6 := ⟨[3, 3], by decide, by decide⟩
    schurOverpartitions 5 6 =
      {(p1, ∅), (p1, {1}), (p2, ∅), (p2, {3}), (p2, {1}), (p2, {1, 3}), (p3, ∅), (p3, {3})} := by
  intro p1 p2 p3
  let L : List (Nat.Partition 6 × Finset ℕ) :=
    [(p1, ∅), (p1, {1}), (p2, ∅), (p2, {3}), (p2, {1}), (p2, {1, 3}), (p3, ∅), (p3, {3})]
  have hnod : L.Nodup := List.Nodup.of_map (fun x ↦ (x.1.parts.count 3, x.2)) (by decide)
  have hW_card : L.toFinset.card = 8 := by rw [List.toFinset_card_of_nodup hnod]; rfl
  have hm1 : p1 ∈ schurPartitions 5 6 := by
    rw [mem_schurPartitions]; intro a ha; rw [mem_schurModSet]
    simp only [p1, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false, or_self] at ha
    subst ha; exact ⟨by decide, by decide, by decide⟩
  have hm2 : p2 ∈ schurPartitions 5 6 := by
    rw [mem_schurPartitions]; intro a ha; rw [mem_schurModSet]
    simp only [p2, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false, or_self] at ha
    rcases ha with rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
  have hm3 : p3 ∈ schurPartitions 5 6 := by
    rw [mem_schurPartitions]; intro a ha; rw [mem_schurModSet]
    simp only [p3, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false, or_self] at ha
    subst ha; exact ⟨by decide, by decide, by decide⟩
  have hW_sub : L.toFinset ⊆ schurOverpartitions 5 6 := by
    intro x hx; rw [mem_schurOverpartitions, isSchurOverpartition_iff, isOverpartition_iff]
    dsimp [L] at hx; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hm1, by decide⟩
    · exact ⟨hm1, by decide⟩
    · exact ⟨hm2, by decide⟩
    · exact ⟨hm2, by decide⟩
    · exact ⟨hm2, by decide⟩
    · exact ⟨hm2, by decide⟩
    · exact ⟨hm3, by decide⟩
    · exact ⟨hm3, by decide⟩
  have hL : L.toFinset =
      {(p1, ∅), (p1, {1}), (p2, ∅), (p2, {3}), (p2, {1}), (p2, {1, 3}), (p3, ∅), (p3, {3})} := by
    simp [L]
  rw [← hL]; exact (Finset.eq_of_subset_of_card_le hW_sub
    (by rw [hW_card, ← schurOverpartitionCount_def, schurOverpartitionCount_five_six])).symm

/-- Non-vacuity and non-tautology witness for `IsSchurOverpartition` at `t = 5, n = 6`. -/
theorem exists_isSchurOverpartition_and_not :
    (∃ p : Nat.Partition 6, ∃ S : Finset ℕ, IsSchurOverpartition 5 p S) ∧
      (∃ p : Nat.Partition 6, ∃ S : Finset ℕ, ¬ IsSchurOverpartition 5 p S) := by
  refine ⟨⟨⟨[3, 3], by decide, by decide⟩, {3}, ?_⟩, ⟨⟨[5, 1], by decide, by decide⟩, ∅, ?_⟩⟩
  · rw [isSchurOverpartition_iff, mem_schurPartitions, isOverpartition_iff]
    refine ⟨fun a ha ↦ ?_, by decide⟩
    rw [mem_schurModSet]
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false, or_self] at ha
    subst ha; exact ⟨by decide, by decide, by decide⟩
  · rw [isSchurOverpartition_iff, mem_schurPartitions, not_and]
    intro h _; have hbad := h 5 (by decide); simp [mem_schurModSet] at hbad

end SmallEvaluationsAndWitnesses

end Papers.arxiv_2508_16346
