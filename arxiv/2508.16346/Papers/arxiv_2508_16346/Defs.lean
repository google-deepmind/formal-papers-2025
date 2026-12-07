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

public import PaperLib.Combinatorics.Overpartition.GeneratingSeries

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Definitions and Counting API for $t$-Schur Partitions and Overpartitions

Combinatorial definitions, membership characterizations, generating series, and convolution API for
$t$-Schur partitions $S_t(n)$, $t$-Schur overpartitions $\overline{S_t}(n)$, and $r$-tuples
$\overline{S_t^r}(n)$, following Section 1 of K. C. Ajeyakashi, H. S. Sumanth Bharadwaj, and
S. Chandankumar, *Extending Recent Congruence Results on $t$-Schur Overpartitions*
(`arXiv:2508.16346v1`, Section 1).

## Main declarations

- `Papers.arxiv_2508_16346.schurModSet`, `Papers.arxiv_2508_16346.schurPartitions`,
  `Papers.arxiv_2508_16346.schurCount`, `Papers.arxiv_2508_16346.schurSeries`.
- `Papers.arxiv_2508_16346.schurDistincts`, `Papers.arxiv_2508_16346.schurDistinctsSeries`.
- `Papers.arxiv_2508_16346.IsSchurOverpartition`,
  `Papers.arxiv_2508_16346.schurOverpartitions`,
  `Papers.arxiv_2508_16346.schurOverpartitionCount`,
  `Papers.arxiv_2508_16346.schurOverpartitionSeries`,
  `Papers.arxiv_2508_16346.schurOverpartitionsEquiv`,
  `Papers.arxiv_2508_16346.schurOverpartitionSeries_eq_schurDistinctsSeries_mul_schurSeries`.
- `Papers.arxiv_2508_16346.schurOverpartitionTuples`,
  `Papers.arxiv_2508_16346.schurOverpartitionTupleCount`,
  `Papers.arxiv_2508_16346.schurOverpartitionTupleSeries`,
  `Papers.arxiv_2508_16346.schurOverpartitionTupleSeries_eq_pow`.

## Source correspondence

- `t-_Schur_Overpartions.tex`, Section 1 (`Introduction`,
  lines 64–100): $I(t)$, $S_t(n)$, $\overline{S_t}(n)$, and $\overline{S_t^r}(n)$.

## Formalization Notes

None.
-/

public section

open Nat.Partition
open PowerSeries (X expand rescale pentagonalSeries)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2508_16346

/-! ### Private Helpers -/

private theorem card_eq_one_zero (s : Finset (Nat.Partition 0)) (h : default ∈ s) : s.card = 1 := by
  rw [show s = {default} by ext p; simp [Subsingleton.elim p default, h], Finset.card_singleton]

private theorem sigma_snd_heq_of_eq {α : Type*} {β : α → Type*} {a b : Sigma β} (h : a = b) :
    HEq a.2 b.2 := by
  subst h; rfl

/-! ### Mod-$2t$ Residue Set and $t$-Schur Partitions -/

section SchurPartitions

/-- The mod-`2 * t` residue set `I(t) = {1, 3, ..., 2t - 1} \ {t}` for `t`-Schur partitions. -/
def schurModSet (t : ℕ) : Finset ℕ := ((Finset.range t).image (fun k ↦ 2 * k + 1)).erase t
theorem schurModSet_def (t : ℕ) :
    schurModSet t = ((Finset.range t).image (fun k ↦ 2 * k + 1)).erase t :=
  by rfl
@[simp, grind =] theorem mem_schurModSet {t i : ℕ} :
    i ∈ schurModSet t ↔ i < 2 * t ∧ Odd i ∧ i ≠ t := by
  rw [schurModSet_def, Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hne, k, hk, rfl⟩; rw [Finset.mem_range] at hk; exact ⟨by omega, ⟨k, by omega⟩, hne⟩
  · rintro ⟨hlt, ⟨k, rfl⟩, hne⟩; exact ⟨hne, k, Finset.mem_range.mpr (by omega), by omega⟩

/-- For odd `t`, `m % (2 * t) ∈ schurModSet t` iff `m` is odd and not divisible by `t`. -/
theorem mod_mem_schurModSet_iff {t m : ℕ} (ht_odd : Odd t) :
    m % (2 * t) ∈ schurModSet t ↔ Odd m ∧ ¬ t ∣ m := by
  have ht0 : 0 < t := Nat.pos_of_ne_zero fun h ↦ by simp [h] at ht_odd
  have hmod_lt : m % (2 * t) < 2 * t := Nat.mod_lt m (by omega)
  have hdiv : 2 * (t * (m / (2 * t))) + m % (2 * t) = m := by
    rw [← mul_assoc]; exact Nat.div_add_mod m (2 * t)
  have hodd_iff : Odd (m % (2 * t)) ↔ Odd m :=
    ⟨fun ⟨k, hk⟩ ↦ ⟨t * (m / (2 * t)) + k, by omega⟩, fun hm ↦
      Nat.not_even_iff_odd.mp fun ⟨s, hs⟩ ↦
        Nat.not_even_iff_odd.mpr hm ⟨t * (m / (2 * t)) + s, by omega⟩⟩
  have hdvd_iff : t ∣ m ↔ t ∣ m % (2 * t) := by
    have h1 : t ∣ 2 * (t * (m / (2 * t))) := dvd_mul_of_dvd_right (dvd_mul_right t _) 2
    exact ⟨fun hm ↦ by rw [← hdiv] at hm; exact (Nat.dvd_add_right h1).mp hm,
      fun hr ↦ by rw [← hdiv]; exact dvd_add h1 hr⟩
  rw [mem_schurModSet, hodd_iff, hdvd_iff]
  refine ⟨fun ⟨_, hodd, hne⟩ ↦ ⟨hodd, fun ⟨q, hq⟩ ↦ ?_⟩,
    fun ⟨hodd, hndvd⟩ ↦ ⟨hmod_lt, hodd, fun heq ↦ hndvd ⟨1, by omega⟩⟩⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · exact Nat.not_even_iff_odd.mpr hodd ⟨t * (m / (2 * t)), by simp at hq; omega⟩
  · have hlt : t * q < t * 2 := by linarith
    have : q = 1 := by have := Nat.lt_of_mul_lt_mul_left hlt; omega
    subst this; exact hne (by omega)

/-- The finite set of `t`-Schur partitions of `n`. -/
def schurPartitions (t n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun p ↦ ∀ a ∈ p.parts, a % (2 * t) ∈ schurModSet t
theorem schurPartitions_def (t n : ℕ) : schurPartitions t n =
    Finset.univ.filter fun p ↦ ∀ a ∈ p.parts, a % (2 * t) ∈ schurModSet t :=
  by rfl
@[simp, grind =] theorem mem_schurPartitions {t n : ℕ} {p : Nat.Partition n} :
    p ∈ schurPartitions t n ↔ ∀ a ∈ p.parts, a % (2 * t) ∈ schurModSet t := by
  simp [schurPartitions_def]

/-- For odd `t`, `schurPartitions t n` coincides with `restricted n (fun a ↦ Odd a ∧ ¬ t ∣ a)`. -/
theorem schurPartitions_eq_restricted {t : ℕ} (ht_odd : Odd t) (n : ℕ) :
    schurPartitions t n = restricted n (fun a ↦ Odd a ∧ ¬ t ∣ a) := by
  ext p; simp only [mem_schurPartitions, restricted, Finset.mem_filter, Finset.mem_univ, true_and]
  exact forall₂_congr fun a _ ↦ mod_mem_schurModSet_iff ht_odd

/-- The `t`-Schur partition counting function `S_t(n)`. -/
def schurCount (t n : ℕ) : ℕ := (schurPartitions t n).card
theorem schurCount_def (t n : ℕ) : schurCount t n = (schurPartitions t n).card :=
  by rfl
@[simp] theorem schurCount_zero (t : ℕ) : schurCount t 0 = 1 :=
  by exact card_eq_one_zero _ (by simp)

/-- Ordinary generating series `∑_{n ≥ 0} S_t(n) X^n ∈ R⟦X⟧` of `t`-Schur partitions. -/
noncomputable def schurSeries (t : ℕ) (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (schurCount t n : R)
theorem schurSeries_def (t : ℕ) (R : Type*) [Semiring R] :
    schurSeries t R = PowerSeries.mk fun n ↦ (schurCount t n : R) :=
  by rfl
@[simp, grind =] lemma coeff_schurSeries (t : ℕ) (R : Type*) [Semiring R] (n : ℕ) :
    (schurSeries t R).coeff n = (schurCount t n : R) :=
  by exact PowerSeries.coeff_mk n _
@[simp] lemma constantCoeff_schurSeries (t : ℕ) (R : Type*) [Semiring R] :
    (schurSeries t R).constantCoeff = 1 := by simp [← PowerSeries.coeff_zero_eq_constantCoeff]
@[simp] lemma map_schurSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (t : ℕ) :
    PowerSeries.map f (schurSeries t R) = schurSeries t S :=
  by exact PowerSeries.ext fun _ ↦ by simp

/-- Finite set of partitions of `n` into distinct `t`-Schur parts. -/
def schurDistincts (t n : ℕ) : Finset (Nat.Partition n) := schurPartitions t n ∩ distincts n
theorem schurDistincts_def (t n : ℕ) :
    schurDistincts t n = schurPartitions t n ∩ distincts n :=
  by rfl
@[simp, grind =] theorem mem_schurDistincts {t n : ℕ} {p : Nat.Partition n} :
    p ∈ schurDistincts t n ↔ p ∈ schurPartitions t n ∧ p.parts.Nodup := by
  simp [schurDistincts_def, distincts]

/-- Ordinary generating series `∑_{n ≥ 0} #(schurDistincts t n) X^n ∈ R⟦X⟧`. -/
noncomputable def schurDistinctsSeries (t : ℕ) (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((schurDistincts t n).card : R)
theorem schurDistinctsSeries_def (t : ℕ) (R : Type*) [Semiring R] :
    schurDistinctsSeries t R = PowerSeries.mk fun n ↦ ((schurDistincts t n).card : R) :=
  by rfl
@[simp, grind =] lemma coeff_schurDistinctsSeries (t : ℕ) (R : Type*) [Semiring R] (n : ℕ) :
    (schurDistinctsSeries t R).coeff n = ((schurDistincts t n).card : R) :=
  by exact PowerSeries.coeff_mk n _
@[simp] lemma constantCoeff_schurDistinctsSeries (t : ℕ) (R : Type*) [Semiring R] :
    (schurDistinctsSeries t R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_schurDistinctsSeries,
    card_eq_one_zero _ (by simp), Nat.cast_one]
@[simp] lemma map_schurDistinctsSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (t : ℕ) : PowerSeries.map f (schurDistinctsSeries t R) = schurDistinctsSeries t S :=
  by exact PowerSeries.ext fun _ ↦ by simp


end SchurPartitions

/-! ### $t$-Schur Overpartitions ($\overline{S_t}(n)$) and $r$-Tuples ($\overline{S_t^r}(n)$) -/

section SchurOverpartitions

/-- A pair `(p, S)` is a `t`-Schur overpartition of `n` if `p ∈ schurPartitions t n` and
`IsOverpartition p S`. -/
def IsSchurOverpartition (t : ℕ) {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) : Prop :=
  p ∈ schurPartitions t n ∧ IsOverpartition p S
theorem IsSchurOverpartition_def (t : ℕ) {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) :
    IsSchurOverpartition t p S ↔ p ∈ schurPartitions t n ∧ IsOverpartition p S := by exact Iff.rfl
@[simp, grind =] theorem isSchurOverpartition_iff {t n : ℕ} {p : Nat.Partition n} {S : Finset ℕ} :
    IsSchurOverpartition t p S ↔ p ∈ schurPartitions t n ∧ IsOverpartition p S := by exact Iff.rfl
instance instDecidableIsSchurOverpartition (t : ℕ) {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) :
    Decidable (IsSchurOverpartition t p S) :=
  by exact inferInstanceAs (Decidable (p ∈ schurPartitions t n ∧ IsOverpartition p S))

/-- The finite set of all `t`-Schur overpartitions of `n`. -/
def schurOverpartitions (t n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  ((schurPartitions t n).sigma fun p ↦ p.parts.toFinset.powerset).map
    ⟨fun x ↦ (x.1, x.2), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl⟩
theorem schurOverpartitions_def (t n : ℕ) : schurOverpartitions t n =
    ((schurPartitions t n).sigma fun p ↦ p.parts.toFinset.powerset).map
      ⟨fun x ↦ (x.1, x.2), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl⟩ :=
  by rfl
@[simp, grind =] theorem mem_schurOverpartitions {t n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ schurOverpartitions t n ↔ IsSchurOverpartition t x.1 x.2 := by
  rw [schurOverpartitions_def, Finset.mem_map]; constructor
  · rintro ⟨⟨p, S⟩, hmem, h⟩; change (p, S) = x at h; subst h
    simpa [Finset.mem_sigma, Finset.mem_powerset] using hmem
  · intro hx; exact ⟨⟨x.1, x.2⟩, by simpa [Finset.mem_sigma, Finset.mem_powerset] using hx, rfl⟩

/-- The `t`-Schur overpartition counting function `\overline{S_t}(n)`. -/
def schurOverpartitionCount (t n : ℕ) : ℕ := (schurOverpartitions t n).card
theorem schurOverpartitionCount_def (t n : ℕ) :
    schurOverpartitionCount t n = (schurOverpartitions t n).card :=
  by rfl

/-- Fiberwise formula expressing `\overline{S_t}(n)` as
`∑ p ∈ schurPartitions t n, 2 ^ p.parts.toFinset.card`. -/
theorem schurOverpartitionCount_eq_sum_two_pow (t n : ℕ) :
    schurOverpartitionCount t n = ∑ p ∈ schurPartitions t n, 2 ^ p.parts.toFinset.card := by
  rw [schurOverpartitionCount_def, schurOverpartitions_def, Finset.card_map, Finset.card_sigma]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.card_powerset _

@[simp] theorem schurOverpartitionCount_zero (t : ℕ) : schurOverpartitionCount t 0 = 1 := by
  rw [schurOverpartitionCount_eq_sum_two_pow,
    show schurPartitions t 0 = {default} by ext p; simp [Subsingleton.elim p default]]; simp

/-- Ordinary generating series `∑_{n ≥ 0} \overline{S_t}(n) X^n ∈ R⟦X⟧`. -/
noncomputable def schurOverpartitionSeries (t : ℕ) (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (schurOverpartitionCount t n : R)
theorem schurOverpartitionSeries_def (t : ℕ) (R : Type*) [Semiring R] :
    schurOverpartitionSeries t R = PowerSeries.mk fun n ↦ (schurOverpartitionCount t n : R) :=
  by rfl
@[simp, grind =] lemma coeff_schurOverpartitionSeries (t : ℕ) (R : Type*) [Semiring R] (n : ℕ) :
    (schurOverpartitionSeries t R).coeff n = (schurOverpartitionCount t n : R) :=
  by exact PowerSeries.coeff_mk n _
@[simp] lemma constantCoeff_schurOverpartitionSeries (t : ℕ) (R : Type*) [Semiring R] :
    (schurOverpartitionSeries t R).constantCoeff = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]
@[simp] lemma map_schurOverpartitionSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (t : ℕ) : PowerSeries.map f (schurOverpartitionSeries t R) = schurOverpartitionSeries t S :=
  by exact PowerSeries.ext fun _ ↦ by simp

/-- Canonical bijection splitting `(p, S) ∈ schurOverpartitions t n` into `d ∈ schurDistincts t k`
and `q ∈ schurPartitions t (n - k)`. -/
def schurOverpartitionsEquiv (t n : ℕ) :
    {x // x ∈ schurOverpartitions t n} ≃
      Σ k : Fin (n + 1),
        {d // d ∈ schurDistincts t k.1} × {q // q ∈ schurPartitions t (n - k.1)} where
  toFun x :=
    have hx := mem_schurOverpartitions.mp x.2
    have hle : x.1.2.val ≤ x.1.1.parts :=
      (Multiset.le_iff_subset x.1.2.nodup).mpr fun _ ha ↦ Multiset.mem_toFinset.mp (hx.2 ha)
    have hadd : (x.1.1.parts - x.1.2.val).sum + x.1.2.val.sum = x.1.1.parts.sum := by
      rw [← Multiset.sum_add, Multiset.sub_add_cancel hle]
    let k : Fin (n + 1) := ⟨x.1.2.val.sum, Nat.lt_succ_of_le (by have := x.1.1.parts_sum; omega)⟩
    ⟨k, ⟨⟨x.1.2.val, fun hi ↦ x.1.1.parts_pos (Multiset.mem_toFinset.mp (hx.2 hi)), rfl⟩,
      mem_schurDistincts.mpr ⟨mem_schurPartitions.mpr fun a ha ↦
        (mem_schurPartitions.mp hx.1) a (Multiset.mem_toFinset.mp (hx.2 ha)), x.1.2.nodup⟩⟩,
      ⟨⟨x.1.1.parts - x.1.2.val,
        fun hi ↦ x.1.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi),
        by change (x.1.1.parts - x.1.2.val).sum = n - x.1.2.val.sum
           have := x.1.1.parts_sum; omega⟩,
        mem_schurPartitions.mpr fun a ha ↦
          (mem_schurPartitions.mp hx.1) a (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha)⟩⟩
  invFun y :=
    have hk : y.1.1 ≤ n := Nat.lt_succ_iff.mp y.1.2
    ⟨(⟨y.2.1.1.parts + y.2.2.1.parts,
        fun hi ↦ (Multiset.mem_add.mp hi).elim y.2.1.1.parts_pos y.2.2.1.parts_pos,
        by rw [Multiset.sum_add, y.2.1.1.parts_sum, y.2.2.1.parts_sum, Nat.add_sub_of_le hk]⟩,
      y.2.1.1.parts.toFinset), mem_schurOverpartitions.mpr ⟨mem_schurPartitions.mpr fun a ha ↦
        (Multiset.mem_add.mp ha).elim
          (mem_schurPartitions.mp (mem_schurDistincts.mp y.2.1.2).1 a)
          (mem_schurPartitions.mp y.2.2.2 a),
        fun a ha ↦ Multiset.mem_toFinset.mpr
          (Multiset.mem_add.mpr (Or.inl (Multiset.mem_toFinset.mp ha)))⟩⟩
  left_inv x := by
    obtain ⟨⟨p, S⟩, hx⟩ := x
    have hle : S.val ≤ p.parts := (Multiset.le_iff_subset S.nodup).mpr fun _ ha ↦
      Multiset.mem_toFinset.mp ((mem_schurOverpartitions.mp hx).2 ha)
    exact Subtype.ext (Prod.ext (Nat.Partition.ext (by
      dsimp; rw [add_comm, Multiset.sub_add_cancel hle])) (by dsimp; ext a; simp))
  right_inv y := by
    obtain ⟨k, ⟨d, hd⟩, ⟨q, hq⟩⟩ := y
    have hdedup : d.parts.dedup = d.parts := Multiset.dedup_eq_self.mpr (mem_schurDistincts.mp hd).2
    have h1 : (⟨d.parts.toFinset.val.sum, Nat.lt_succ_of_le (by
        change d.parts.dedup.sum ≤ n; rw [hdedup, d.parts_sum]; exact Nat.lt_succ_iff.mp k.2)⟩ :
          Fin (n + 1)) = k := Fin.ext (by dsimp; rw [hdedup, d.parts_sum])
    refine Sigma.ext h1 ?_
    have : ∀ (k₁ k₂ : Fin (n + 1)) (hk : k₁ = k₂)
        (d₁ : {d // d ∈ schurDistincts t k₁.1}) (q₁ : {q // q ∈ schurPartitions t (n - k₁.1)})
        (d₂ : {d // d ∈ schurDistincts t k₂.1}) (q₂ : {q // q ∈ schurPartitions t (n - k₂.1)}),
        d₁.1.parts = d₂.1.parts → q₁.1.parts = q₂.1.parts → HEq (d₁, q₁) (d₂, q₂) := by
      intro k₁ k₂ hk d₁ q₁ d₂ q₂ hd' hq'; subst hk
      rw [Subtype.ext (Nat.Partition.ext hd'), Subtype.ext (Nat.Partition.ext hq')]
    exact this _ k h1 _ _ ⟨d, hd⟩ ⟨q, hq⟩ (by dsimp; exact hdedup)
      (by dsimp; rw [hdedup, add_tsub_cancel_left])

/-- Antidiagonal convolution formula for `\overline{S_t}(n)`. -/
theorem schurOverpartitionCount_eq_sum_antidiagonal (t n : ℕ) :
    schurOverpartitionCount t n =
      ∑ x ∈ Finset.antidiagonal n, (schurDistincts t x.1).card * schurCount t x.2 := by
  rw [schurOverpartitionCount_def, ← Fintype.card_coe,
    Fintype.card_congr (schurOverpartitionsEquiv t n), Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_coe, schurCount_def]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ (schurDistincts t a).card * (schurPartitions t b).card)]
  exact Fin.sum_univ_eq_sum_range
    (fun k ↦ (schurDistincts t k).card * (schurPartitions t (n - k)).card) (n + 1)

/-- Cauchy-convolution factorization
`schurOverpartitionSeries t R = schurDistinctsSeries t R * schurSeries t R`. -/
theorem schurOverpartitionSeries_eq_schurDistinctsSeries_mul_schurSeries (t : ℕ)
    (R : Type*) [Semiring R] :
    schurOverpartitionSeries t R = schurDistinctsSeries t R * schurSeries t R := by
  ext n; rw [coeff_schurOverpartitionSeries, PowerSeries.coeff_mul,
    schurOverpartitionCount_eq_sum_antidiagonal, Nat.cast_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Nat.cast_mul, coeff_schurDistinctsSeries, coeff_schurSeries]

/-- The finite set of `r`-tuples of `t`-Schur overpartitions whose sizes sum to `n`. -/
def schurOverpartitionTuples (t r n : ℕ) :
    Finset (Fin r → Σ m : Fin (n + 1), {x // x ∈ schurOverpartitions t m.1}) :=
  Finset.univ.filter fun f ↦ ∑ i, (f i).1.1 = n
theorem schurOverpartitionTuples_def (t r n : ℕ) :
    schurOverpartitionTuples t r n = Finset.univ.filter fun f ↦ ∑ i, (f i).1.1 = n :=
  by rfl
@[simp, grind =] theorem mem_schurOverpartitionTuples {t r n : ℕ}
    {f : Fin r → Σ m : Fin (n + 1), {x // x ∈ schurOverpartitions t m.1}} :
    f ∈ schurOverpartitionTuples t r n ↔ ∑ i, (f i).1.1 = n := by
  simp [schurOverpartitionTuples_def]

/-- The `r`-tuple `t`-Schur overpartition counting function `\overline{S_t^r}(n)`. -/
def schurOverpartitionTupleCount (t r n : ℕ) : ℕ := (schurOverpartitionTuples t r n).card
theorem schurOverpartitionTupleCount_def (t r n : ℕ) :
    schurOverpartitionTupleCount t r n = (schurOverpartitionTuples t r n).card :=
  by rfl

@[simp] theorem schurOverpartitionTupleCount_zero_right (t n : ℕ) :
    schurOverpartitionTupleCount t 0 n = if n = 0 then 1 else 0 := by
  rw [schurOverpartitionTupleCount_def, schurOverpartitionTuples_def]
  by_cases hn : n = 0
  · subst hn
    have huniq : (Finset.univ.filter fun f : Fin 0 → Σ m : Fin 1,
        {x // x ∈ schurOverpartitions t m.1} ↦ ∑ i, (f i).1.1 = 0) = {Fin.elim0} := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim f Fin.elim0, fun _ ↦ Finset.sum_empty⟩
    rw [huniq, Finset.card_singleton, ite_eq_left rfl]
  · have hemp : (Finset.univ.filter fun f : Fin 0 → Σ m : Fin (n + 1),
        {x // x ∈ schurOverpartitions t m.1} ↦ ∑ i, (f i).1.1 = n) = ∅ := by
      ext f; simp [eq_comm, hn]
    rw [hemp, Finset.card_empty, ite_eq_right hn]

private def castSchurOverpartition {t a b : ℕ} (h : a = b)
    (x : {y // y ∈ schurOverpartitions t a}) : {y // y ∈ schurOverpartitions t b} := h ▸ x

private lemma heq_castSchurOverpartition {t a b : ℕ} (h : a = b)
    (x : {y // y ∈ schurOverpartitions t a}) : HEq (castSchurOverpartition h x) x := by
  subst h; rfl

private lemma sigma_tuple_ext {t r n : ℕ} {k₁ k₂ : Fin (n + 1)} (hk : k₁ = k₂)
    {g₁ : {g // g ∈ schurOverpartitionTuples t r k₁.1}}
    {g₂ : {g // g ∈ schurOverpartitionTuples t r k₂.1}}
    {x₁ : {x // x ∈ schurOverpartitions t (n - k₁.1)}}
    {x₂ : {x // x ∈ schurOverpartitions t (n - k₂.1)}}
    (hg : ∀ i : Fin r, (g₁.1 i).1.1 = (g₂.1 i).1.1 ∧ HEq (g₁.1 i).2 (g₂.1 i).2)
    (hx : HEq x₁ x₂) :
    (⟨k₁, g₁, x₁⟩ : Σ k : Fin (n + 1),
      {g // g ∈ schurOverpartitionTuples t r k.1} × {x // x ∈ schurOverpartitions t (n - k.1)}) =
      ⟨k₂, g₂, x₂⟩ := by
  subst hk
  have hg' : g₁ = g₂ := Subtype.ext (funext fun i ↦ Sigma.ext (Fin.ext (hg i).1) (hg i).2)
  rw [hg', eq_of_heq hx]

private def schurOverpartitionTuplesSuccEquiv (t r n : ℕ) :
    {f // f ∈ schurOverpartitionTuples t (r + 1) n} ≃
      Σ k : Fin (n + 1),
        {g // g ∈ schurOverpartitionTuples t r k.1} ×
          {x // x ∈ schurOverpartitions t (n - k.1)} where
  toFun f :=
    let kVal : ℕ := ∑ i : Fin r, (f.1 i.castSucc).1.1
    have hsum : kVal + (f.1 (Fin.last r)).1.1 = n := by
      have hf := mem_schurOverpartitionTuples.mp f.2; rwa [Fin.sum_univ_castSucc] at hf
    let k : Fin (n + 1) := ⟨kVal, Nat.lt_succ_of_le (by omega)⟩
    let g : Fin r → Σ m : Fin (k.1 + 1), {x // x ∈ schurOverpartitions t m.1} := fun i ↦
      ⟨⟨(f.1 i.castSucc).1.1, Nat.lt_succ_of_le (Finset.single_le_sum
        (f := fun j : Fin r ↦ (f.1 j.castSucc).1.1) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i))⟩, (f.1 i.castSucc).2⟩
    ⟨k, ⟨g, mem_schurOverpartitionTuples.mpr rfl⟩,
      castSchurOverpartition (by dsimp [k, kVal]; omega : (f.1 (Fin.last r)).1.1 = n - k.1)
        (f.1 (Fin.last r)).2⟩
  invFun y :=
    have hk_le : y.1.1 ≤ n := Nat.lt_succ_iff.mp y.1.2
    let f := Fin.snoc (α := fun _ ↦ Σ m : Fin (n + 1), {x // x ∈ schurOverpartitions t m.1})
      (fun i : Fin r ↦ ⟨⟨(y.2.1.1 i).1.1, Nat.lt_succ_of_le
        ((Nat.lt_succ_iff.mp (y.2.1.1 i).1.2).trans hk_le)⟩, (y.2.1.1 i).2⟩)
      ⟨⟨n - y.1.1, Nat.lt_succ_of_le (Nat.sub_le n y.1.1)⟩, y.2.2⟩
    ⟨f, by
      rw [mem_schurOverpartitionTuples, Fin.sum_univ_castSucc]
      dsimp [f]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [mem_schurOverpartitionTuples.mp y.2.1.2, Nat.add_sub_of_le hk_le]⟩
  left_inv f := Subtype.ext (funext fun i ↦ Fin.lastCases (by
    dsimp; rw [Fin.snoc_last]
    have hf := mem_schurOverpartitionTuples.mp f.2; rw [Fin.sum_univ_castSucc] at hf
    exact Sigma.ext (Fin.ext (by dsimp; omega)) (heq_castSchurOverpartition _ _))
    (fun j ↦ by dsimp; rw [Fin.snoc_castSucc]) i)
  right_inv y := by
    obtain ⟨k, ⟨g, hg⟩, x⟩ := y
    have hsum : (∑ i : Fin r, (g i).1.1) = k.1 := mem_schurOverpartitionTuples.mp hg
    let p : ∀ _ : Fin r, Σ m : Fin (n + 1), {x // x ∈ schurOverpartitions t m.1} := fun i ↦
      ⟨⟨(g i).1.1, Nat.lt_succ_of_le
        ((Nat.lt_succ_iff.mp (g i).1.2).trans (Nat.lt_succ_iff.mp k.2))⟩, (g i).2⟩
    let a : Σ m : Fin (n + 1), {x // x ∈ schurOverpartitions t m.1} :=
      ⟨⟨n - k.1, Nat.lt_succ_of_le (Nat.sub_le n k.1)⟩, x⟩
    let fsn := Fin.snoc (α := fun _ ↦ Σ m : Fin (n + 1), {x // x ∈ schurOverpartitions t m.1}) p a
    have hsn : ∀ i : Fin r, fsn i.castSucc = p i := fun i ↦ by simp [fsn]
    have hk : (⟨∑ i : Fin r, (fsn i.castSucc).1.1, Nat.lt_succ_of_le (by
        simp [hsn, p, hsum, Nat.lt_succ_iff.mp k.2])⟩ : Fin (n + 1)) = k :=
      Fin.ext (by simp [hsn, p, hsum])
    refine sigma_tuple_ext hk (fun i ↦ ⟨by dsimp [p]; exact congrArg (fun z ↦ z.1.1) (hsn i),
      by dsimp; exact sigma_snd_heq_of_eq (hsn i)⟩) ?_
    dsimp
    have hx2 : HEq (fsn (Fin.last r)).2 a.2 := sigma_snd_heq_of_eq (by dsimp [fsn]; simp)
    exact (heq_castSchurOverpartition _ _).trans hx2

/-- Step recurrence for `\overline{S_t^{r + 1}}(n)` over `Finset.antidiagonal n`. -/
theorem schurOverpartitionTupleCount_succ (t r n : ℕ) :
    schurOverpartitionTupleCount t (r + 1) n =
      ∑ x ∈ Finset.antidiagonal n,
        schurOverpartitionTupleCount t r x.1 * schurOverpartitionCount t x.2 := by
  rw [schurOverpartitionTupleCount_def, ← Fintype.card_coe,
    Fintype.card_congr (schurOverpartitionTuplesSuccEquiv t r n), Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_coe, schurOverpartitionTupleCount_def,
    schurOverpartitionCount_def]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ (schurOverpartitionTuples t r a).card * (schurOverpartitions t b).card)]
  exact Fin.sum_univ_eq_sum_range
    (fun k ↦ (schurOverpartitionTuples t r k).card * (schurOverpartitions t (n - k)).card) (n + 1)

/-- Ordinary generating series `∑_{n ≥ 0} \overline{S_t^r}(n) X^n ∈ R⟦X⟧`. -/
noncomputable def schurOverpartitionTupleSeries (t r : ℕ) (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (schurOverpartitionTupleCount t r n : R)
theorem schurOverpartitionTupleSeries_def (t r : ℕ) (R : Type*) [Semiring R] :
    schurOverpartitionTupleSeries t r R =
      PowerSeries.mk fun n ↦ (schurOverpartitionTupleCount t r n : R) :=
  by rfl
@[simp, grind =] lemma coeff_schurOverpartitionTupleSeries (t r : ℕ) (R : Type*) [Semiring R]
    (n : ℕ) :
    (schurOverpartitionTupleSeries t r R).coeff n = (schurOverpartitionTupleCount t r n : R) :=
  by exact PowerSeries.coeff_mk n _
@[simp] lemma constantCoeff_schurOverpartitionTupleSeries (t r : ℕ) (R : Type*) [Semiring R] :
    (schurOverpartitionTupleSeries t r R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_schurOverpartitionTupleSeries]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [schurOverpartitionTupleCount_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simpa [schurOverpartitionCount_zero] using ih
@[simp] theorem schurOverpartitionTupleCount_zero (t r : ℕ) :
    schurOverpartitionTupleCount t r 0 = 1 := by
  have h := constantCoeff_schurOverpartitionTupleSeries t r ℤ
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_schurOverpartitionTupleSeries] at h
  exact_mod_cast h
@[simp] lemma map_schurOverpartitionTupleSeries {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (t r : ℕ) :
    PowerSeries.map f (schurOverpartitionTupleSeries t r R) =
      schurOverpartitionTupleSeries t r S := by exact PowerSeries.ext fun _ ↦ by simp

/-- Generating series of `r`-tuples of `t`-Schur overpartitions equals the `r`-th power of
`schurOverpartitionSeries t R`. -/
theorem schurOverpartitionTupleSeries_eq_pow (t r : ℕ) (R : Type*) [Semiring R] :
    schurOverpartitionTupleSeries t r R = schurOverpartitionSeries t R ^ r := by
  induction r with
  | zero =>
    ext n; rw [coeff_schurOverpartitionTupleSeries, schurOverpartitionTupleCount_zero_right,
      pow_zero, PowerSeries.coeff_one]; split_ifs <;> simp
  | succ r ih =>
    ext n; rw [coeff_schurOverpartitionTupleSeries, schurOverpartitionTupleCount_succ, Nat.cast_sum,
      pow_succ, PowerSeries.coeff_mul, ← ih]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [Nat.cast_mul, coeff_schurOverpartitionTupleSeries, coeff_schurOverpartitionSeries]

/-- A `1`-tuple of `t`-Schur overpartitions is equinumerous with a single `t`-Schur overpartition.
-/
@[simp] theorem schurOverpartitionTupleCount_one (t n : ℕ) :
    schurOverpartitionTupleCount t 1 n = schurOverpartitionCount t n := by
  have h := congrArg (PowerSeries.coeff n) (schurOverpartitionTupleSeries_eq_pow t 1 ℤ)
  simpa using h

end SchurOverpartitions

end Papers.arxiv_2508_16346
