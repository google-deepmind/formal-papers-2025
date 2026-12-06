module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Jones, Brittany Ohlinger,
   Jennifer Wilson, "Sequential Apportionment from Stationary Divisor Methods", arXiv:2512.20686
   (v2), https://arxiv.org/abs/2512.20686. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20686.TwoPartyClassification
public import Papers.arxiv_2512_20686.MultiPartyCharacterization
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting Distinct Multi-Party Apportionment Sequences

This module formalizes Section 4.1 (`Counting the number of distinct apportionment sequences for
n parties`) and the multi-party counting examples of `arXiv:2512.20686v2` under standard Lean
axioms:
1. Uniform rational left-endpoint sets `endpointSet m = {0, 1/m, ..., (m - 1)/m}`, their
   denominator-divisibility characterization (`mem_endpointSet_iff`), and the intersection-to-gcd
   identities (`endpointSet_inter`, `inf'_endpointSet_eq`, `biInter_endpointSet_tuple`).
2. Pairwise moduli `pairModulus`, ordered party pairs `orderedPairs` of cardinality `n.choose 2`,
   the refined partition endpoint union `endpointUnion`, multi-party cut-point equivalence on
   `[0, 1]`, finiteness of the set of stationary apportionment sequences (`seqApport_image_finite`,
   `seqApport_image_finite_antitone`), and the inclusion-exclusion counting formulas
   (`ncard_seqApport_eq_one_add_card_endpointUnion`, `ncard_seqApport_eq_inclusion_exclusion_inf'`,
   `ncard_seqApport_eq_inclusion_exclusion`, `ncard_seqApport_eq_sum_powersetCard_inter`,
   `ncard_seqApport_eq_sum_powersetCard`).
3. Tie-block consecutive seat allocation for equal-vote parties (`seqApport_succ_of_eq_votes`) and
   the reduction of the sequence count for general antitone vote vectors with ties to a maximal
   subset of parties with distinct vote totals (`ncard_seqApport_antitone_eq_distinct_subset`).
4. Worked multi-party counting examples for `p = (16, 11, 7)` (`example_count_16_11_7`),
   `p = (25, 17, 13, 5)` (`example_moduli_25_17_13_5`, `example_count_25_17_13_5`),
   `p = (27, 25, 17, 9)` (`example_count_27_25_17_9`), and a tied-vote vector
   `p = (16, 11, 11, 7)` (`example_count_16_11_11_7`).

## Main declarations
* `Papers.«arxiv-2512.20686».endpointSet`: finite set `{0, 1/m, ..., (m - 1)/m} ⊆ ℚ`.
* `Papers.«arxiv-2512.20686».inf'_endpointSet_eq`,
  `Papers.«arxiv-2512.20686».biInter_endpointSet_tuple`: intersection of uniform endpoint sets
  equals the endpoint set of the greatest common divisor.
* `Papers.«arxiv-2512.20686».orderedPairs`, `Papers.«arxiv-2512.20686».pairModulus`,
  `Papers.«arxiv-2512.20686».endpointUnion`: ordered pairs of parties, reduced pairwise differences
  `(p_i - p_j) / gcd(p_i, p_j)`, and the union of all pairwise endpoint sets.
* `Papers.«arxiv-2512.20686».ncard_seqApport_eq_one_add_card_endpointUnion`,
  `Papers.«arxiv-2512.20686».ncard_seqApport_eq_inclusion_exclusion`,
  `Papers.«arxiv-2512.20686».ncard_seqApport_eq_sum_powersetCard`: exact multi-party sequence count
  and inclusion-exclusion formulas.
* `Papers.«arxiv-2512.20686».ncard_seqApport_antitone_eq_distinct_subset`: invariance of the count
  of stationary apportionment sequences when restricting an antitone vote vector to a maximal
  distinct-vote subset.

## Source correspondence
* `jones-wilson-arxiv2.tex`:
  Section 4.1 (Lemma 2, Theorem 8, Corollary 5, and worked examples) and Section 5.
-/

public section

namespace Papers.arxiv_2512_20686

/-! ### Rational Endpoint Sets and Greatest Common Divisors -/

/-- The finite set `{0, 1/m, 2/m, ..., (m - 1)/m}` of rational left endpoints partitioning
`[0, 1)` into `m` equal subintervals. -/
def endpointSet (m : ℕ) : Finset ℚ :=
  (Finset.range m).image fun r : ℕ ↦ (r : ℚ) / m

theorem endpointSet_def (m : ℕ) :
    endpointSet m = (Finset.range m).image fun r : ℕ ↦ (r : ℚ) / m := by
  unfold endpointSet; rfl

@[simp]
theorem endpointSet_zero : endpointSet 0 = ∅ := by
  simp [endpointSet_def]

@[simp]
theorem endpointSet_one : endpointSet 1 = {0} := by
  simp [endpointSet_def]

theorem zero_mem_endpointSet {m : ℕ} (hm : 0 < m) : (0 : ℚ) ∈ endpointSet m := by
  rw [endpointSet_def, Finset.mem_image]
  exact ⟨0, Finset.mem_range.mpr hm, by simp⟩

/-- The uniform endpoint set `endpointSet m` has cardinality `m`. -/
@[simp]
theorem card_endpointSet (m : ℕ) : (endpointSet m).card = m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [endpointSet_def, Finset.card_image_of_injective, Finset.card_range]
    intro r₁ r₂ h
    have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hQ : (r₁ : ℚ) = (r₂ : ℚ) := by
      have := congrArg (· * (m : ℚ)) h
      simpa [div_mul_cancel₀ _ hmQ] using this
    exact Nat.cast_inj.mp hQ

/-- For `0 < m`, a rational number `q` belongs to `endpointSet m` if and only if `0 ≤ q < 1` and
the reduced denominator `q.den` divides `m`. -/
theorem mem_endpointSet_iff {m : ℕ} (hm : 0 < m) {q : ℚ} :
    q ∈ endpointSet m ↔ 0 ≤ q ∧ q < 1 ∧ q.den ∣ m := by
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
  have hdenQ : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hnum_eq : (q.num : ℚ) = q * q.den :=
    (div_eq_iff hdenQ.ne').mp (Rat.num_div_den q)
  constructor
  · rw [endpointSet_def, Finset.mem_image]
    rintro ⟨r, hr_mem, rfl⟩
    have hr : r < m := Finset.mem_range.mp hr_mem
    have hq_nn : (0 : ℚ) ≤ (r : ℚ) / m := by positivity
    have hq_lt : (r : ℚ) / m < 1 := (div_lt_one hmQ).mpr (by exact_mod_cast hr)
    refine ⟨hq_nn, hq_lt, ?_⟩
    set q₀ : ℚ := (r : ℚ) / m
    have hdenQ₀ : (0 : ℚ) < q₀.den := by exact_mod_cast q₀.den_pos
    have hnum₀ : (q₀.num : ℚ) = q₀ * q₀.den :=
      (div_eq_iff hdenQ₀.ne').mp (Rat.num_div_den q₀)
    have hnum_nnQ : (0 : ℚ) ≤ q₀.num := by rw [hnum₀]; positivity
    have hnum_nn : 0 ≤ q₀.num := by exact_mod_cast hnum_nnQ
    have hcrossQ : (q₀.num : ℚ) * m = (r : ℚ) * q₀.den := by
      rw [hnum₀]
      have : (r : ℚ) / m * q₀.den * m = (r : ℚ) / m * m * q₀.den := by ring
      rw [this, div_mul_cancel₀ _ hmQ.ne']
    have hcrossZ : q₀.num * (m : ℤ) = (r : ℤ) * (q₀.den : ℤ) := by exact_mod_cast hcrossQ
    rw [← Int.natAbs_of_nonneg hnum_nn] at hcrossZ
    have hcrossN : q₀.num.natAbs * m = r * q₀.den := by exact_mod_cast hcrossZ
    have hdvd_mul : q₀.den ∣ q₀.num.natAbs * m := ⟨r, by linarith⟩
    exact q₀.reduced.symm.dvd_of_dvd_mul_left hdvd_mul
  · rintro ⟨hq0, hq1, k, hk⟩
    have hk_pos : 0 < k := by
      by_contra hk0
      simp [Nat.eq_zero_of_not_pos hk0] at hk
      omega
    have hnum_nnQ : (0 : ℚ) ≤ q.num := by rw [hnum_eq]; positivity
    have hnum_nn : 0 ≤ q.num := by exact_mod_cast hnum_nnQ
    set a : ℕ := q.num.natAbs
    have haZ : (a : ℤ) = q.num := Int.natAbs_of_nonneg hnum_nn
    have haQ : (a : ℚ) = q * q.den := by
      have : (a : ℚ) = (q.num : ℚ) := by exact_mod_cast haZ
      rw [this, hnum_eq]
    have ha_ltQ : (a : ℚ) < q.den := by nlinarith
    have ha_lt : a < q.den := by exact_mod_cast ha_ltQ
    have hak_lt : a * k < m := by
      rw [hk]
      exact Nat.mul_lt_mul_of_pos_right ha_lt hk_pos
    rw [endpointSet_def, Finset.mem_image]
    refine ⟨a * k, Finset.mem_range.mpr hak_lt, ?_⟩
    have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    rw [hk]
    push_cast
    rw [mul_div_mul_right _ _ hkQ, haQ, mul_div_cancel_right₀ _ hdenQ.ne']

/-- Binary intersection of uniform endpoint sets for positive moduli equals the endpoint set of
their greatest common divisor. -/
theorem endpointSet_inter {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    endpointSet m₁ ∩ endpointSet m₂ = endpointSet (Nat.gcd m₁ m₂) := by
  have hgcd : 0 < Nat.gcd m₁ m₂ := Nat.gcd_pos_of_pos_left m₂ hm₁
  ext q
  simp only [Finset.mem_inter, mem_endpointSet_iff hm₁, mem_endpointSet_iff hm₂,
    mem_endpointSet_iff hgcd, Nat.dvd_gcd_iff]
  tauto

/-- Inclusion between positive endpoint sets corresponds to divisibility of their moduli. -/
theorem endpointSet_subset_iff {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    endpointSet m₁ ⊆ endpointSet m₂ ↔ m₁ ∣ m₂ := by
  rw [← Finset.inter_eq_left, endpointSet_inter hm₁ hm₂]
  constructor
  · intro h
    have hcard := congrArg Finset.card h
    rw [card_endpointSet, card_endpointSet] at hcard
    rw [← hcard]
    exact Nat.gcd_dvd_right m₁ m₂
  · intro hdvd
    rw [Nat.gcd_eq_left hdvd]

/-- Intersection of a nonempty finite family of positive-modulus endpoint sets equals the endpoint
set of the family's greatest common divisor. -/
theorem inf'_endpointSet_eq {ι : Type*} {t : Finset ι} (ht : t.Nonempty) {m : ι → ℕ}
    (hm : ∀ i ∈ t, 0 < m i) :
    t.inf' ht (fun i ↦ endpointSet (m i)) = endpointSet (t.gcd m) := by
  obtain ⟨i₀, hi₀⟩ := ht.exists_mem
  have hgcd_pos : 0 < t.gcd m := Nat.pos_of_dvd_of_pos (Finset.gcd_dvd hi₀) (hm i₀ hi₀)
  ext q
  rw [Finset.mem_inf', mem_endpointSet_iff hgcd_pos, Finset.dvd_gcd_iff]
  constructor
  · intro h
    have h0 := (mem_endpointSet_iff (hm i₀ hi₀)).mp (h i₀ hi₀)
    exact ⟨h0.1, h0.2.1, fun i hi ↦ ((mem_endpointSet_iff (hm i hi)).mp (h i hi)).2.2⟩
  · rintro ⟨hq0, hq1, hdvd⟩ i hi
    exact (mem_endpointSet_iff (hm i hi)).mpr ⟨hq0, hq1, hdvd i hi⟩

/-- Tuple form of the endpoint-set intersection identity along an order embedding
`idx : Fin k ↪o Fin M` of `k ≥ 1` indices. -/
theorem biInter_endpointSet_tuple {M k : ℕ} [NeZero k] {m : Fin M → ℕ} (hm : ∀ i, 0 < m i)
    (idx : Fin k ↪o Fin M) :
    (Finset.univ : Finset (Fin k)).inf' Finset.univ_nonempty
        (fun r ↦ endpointSet (m (idx r))) =
      endpointSet ((Finset.univ : Finset (Fin k)).gcd fun r ↦ m (idx r)) :=
  inf'_endpointSet_eq Finset.univ_nonempty fun r _ ↦ hm (idx r)

/-! ### Ordered Party Pairs, Pairwise Moduli, and Endpoint Unions -/

/-- The finite set of strictly ordered pairs `(i, j)` with `i < j` in `Fin n × Fin n`. -/
def orderedPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e ↦ e.1 < e.2

theorem orderedPairs_def (n : ℕ) :
    orderedPairs n = Finset.univ.filter fun e ↦ e.1 < e.2 := by
  unfold orderedPairs; rfl

@[simp]
theorem mem_orderedPairs {n : ℕ} {e : Fin n × Fin n} :
    e ∈ orderedPairs n ↔ e.1 < e.2 := by
  simp [orderedPairs_def]

/-- There are `Nat.choose n 2` strictly ordered pairs in `Fin n × Fin n`. -/
@[simp]
theorem card_orderedPairs (n : ℕ) : (orderedPairs n).card = Nat.choose n 2 := by
  have hpow : ((Finset.univ : Finset (Fin n)).powersetCard 2).card = Nat.choose n 2 := by
    rw [Finset.card_powersetCard, Finset.card_fin]
  rw [← hpow]
  refine Finset.card_bij (fun e _ ↦ ({e.1, e.2} : Finset (Fin n))) ?_ ?_ ?_
  · intro e he
    rw [mem_orderedPairs] at he
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair he.ne⟩
  · intro e₁ he₁ e₂ he₂ heq
    rw [mem_orderedPairs] at he₁ he₂
    have h₁ : e₁.1 ∈ ({e₂.1, e₂.2} : Finset (Fin n)) := by
      rw [← heq]; exact Finset.mem_insert_self _ _
    have h₂ : e₂.1 ∈ ({e₁.1, e₁.2} : Finset (Fin n)) := by
      rw [heq]; exact Finset.mem_insert_self _ _
    have h₃ : e₁.2 ∈ ({e₂.1, e₂.2} : Finset (Fin n)) := by
      rw [← heq]; simp
    have h₄ : e₂.2 ∈ ({e₁.1, e₁.2} : Finset (Fin n)) := by
      rw [heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂ h₃ h₄
    ext
    · rcases h₁ with h11 | h12
      · exact congrArg Fin.val h11
      · rcases h₂ with h21 | h22 <;> omega
    · rcases h₃ with h31 | h32
      · rcases h₄ with h41 | h42 <;> omega
      · exact congrArg Fin.val h32
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨(a, b), mem_orderedPairs.mpr hlt, rfl⟩
    · exact ⟨(b, a), mem_orderedPairs.mpr hgt, Finset.pair_comm b a⟩

/-- The reduced pairwise vote difference `(p i - p j) / Nat.gcd (p i) (p j)` governing the
two-party cut-point partition for `e = (i, j)`. -/
def pairModulus {n : ℕ} (p : Fin n → ℕ) (e : Fin n × Fin n) : ℕ :=
  (p e.1 - p e.2) / Nat.gcd (p e.1) (p e.2)

theorem pairModulus_def {n : ℕ} (p : Fin n → ℕ) :
    pairModulus p = fun e : Fin n × Fin n ↦ (p e.1 - p e.2) / Nat.gcd (p e.1) (p e.2) := by
  unfold pairModulus; rfl

@[simp]
theorem pairModulus_apply {n : ℕ} (p : Fin n → ℕ) (e : Fin n × Fin n) :
    pairModulus p e = (p e.1 - p e.2) / Nat.gcd (p e.1) (p e.2) := by
  unfold pairModulus; rfl

/-- The pairwise modulus equals the difference of the coprime reduced pairwise votes. -/
theorem pairModulus_eq_sub_reducedVotes {n : ℕ} (p : Fin n → ℕ) (e : Fin n × Fin n) :
    pairModulus p e = reducedVotes₁ p e.1 e.2 - reducedVotes₂ p e.1 e.2 := by
  set d := Nat.gcd (p e.1) (p e.2)
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · rw [pairModulus_apply, reducedVotes₁_def, reducedVotes₂_def]
    change (p e.1 - p e.2) / d = p e.1 / d - p e.2 / d
    simp [hd0]
  · rw [pairModulus_apply]
    have hsub : p e.1 - p e.2 = d * (reducedVotes₁ p e.1 e.2 - reducedVotes₂ p e.1 e.2) := by
      rw [Nat.mul_sub_left_distrib, gcd_mul_reducedVotes₁, gcd_mul_reducedVotes₂]
    rw [hsub]
    exact Nat.mul_div_right _ hd_pos

theorem pairModulus_pos_of_lt {n : ℕ} {p : Fin n → ℕ} {e : Fin n × Fin n} (hlt : p e.2 < p e.1) :
    0 < pairModulus p e := by
  rw [pairModulus_eq_sub_reducedVotes]
  exact Nat.sub_pos_of_lt (reducedVotes₂_lt_reducedVotes₁_of_lt hlt)

theorem pairModulus_pos {n : ℕ} {p : Fin n → ℕ} (hp_strict : StrictAnti p) {e : Fin n × Fin n}
    (he : e ∈ orderedPairs n) :
    0 < pairModulus p e :=
  pairModulus_pos_of_lt (hp_strict (mem_orderedPairs.mp he))

theorem pairModulus_eq_zero_of_le {n : ℕ} {p : Fin n → ℕ} {e : Fin n × Fin n}
    (hle : p e.1 ≤ p e.2) :
    pairModulus p e = 0 := by
  simp [Nat.sub_eq_zero_of_le hle]

/-- Union of the rational endpoint sets `endpointSet (pairModulus p e)` across all ordered pairs
`e ∈ orderedPairs n`, refining the pairwise partitions of `[0, 1)`. -/
def endpointUnion {n : ℕ} (p : Fin n → ℕ) : Finset ℚ :=
  (orderedPairs n).biUnion fun e ↦ endpointSet (pairModulus p e)

theorem endpointUnion_def {n : ℕ} (p : Fin n → ℕ) :
    endpointUnion p = (orderedPairs n).biUnion fun e ↦ endpointSet (pairModulus p e) := by
  unfold endpointUnion; rfl

theorem mem_endpointUnion {n : ℕ} {p : Fin n → ℕ} {q : ℚ} :
    q ∈ endpointUnion p ↔ ∃ e ∈ orderedPairs n, q ∈ endpointSet (pairModulus p e) := by
  simp [endpointUnion_def]

theorem endpointUnion_bounds {n : ℕ} {p : Fin n → ℕ} {q : ℚ} (hq : q ∈ endpointUnion p) :
    0 ≤ q ∧ q < 1 := by
  obtain ⟨e, _, hqe⟩ := mem_endpointUnion.mp hq
  have hm_pos : 0 < pairModulus p e := by
    by_contra hm0
    rw [Nat.eq_zero_of_not_pos hm0, endpointSet_zero] at hqe
    exact Finset.notMem_empty q hqe
  have h := (mem_endpointSet_iff hm_pos).mp hqe
  exact ⟨h.1, h.2.1⟩

/-! ### Multi-Party Cut-Point Equivalence and Inclusion-Exclusion Counting -/

/-- Exact pairwise floor equivalence for multi-party sequential apportionment on `[0, 1)` under
positive antitone integer votes: two cut points `c, c' ∈ [0, 1)` produce the same apportionment
sequence if and only if `⌊c * pairModulus p e⌋ = ⌊c' * pairModulus p e⌋` for all
`e ∈ orderedPairs n`. -/
theorem seqApport_eq_iff_forall_floor_eq_of_lt_one {n : ℕ} [NeZero n] {p : Fin n → ℕ}
    (hp : ∀ i, 0 < p i) (hp_anti : Antitone p) {c c' : ℝ}
    (hc : c ∈ Set.Ico (0 : ℝ) 1) (hc' : c' ∈ Set.Ico (0 : ℝ) 1) :
    seqApport (fun k ↦ (p k : ℝ)) c = seqApport (fun k ↦ (p k : ℝ)) c' ↔
      ∀ e ∈ orderedPairs n,
        ⌊c * (pairModulus p e : ℝ)⌋ = ⌊c' * (pairModulus p e : ℝ)⌋ := by
  have hpR : ∀ k, 0 < (p k : ℝ) := fun k ↦ by exact_mod_cast hp k
  have hc_Icc : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc.1, hc.2.le⟩
  have hc'_Icc : c' ∈ Set.Icc (0 : ℝ) 1 := ⟨hc'.1, hc'.2.le⟩
  constructor
  · intro heq e he
    rw [mem_orderedPairs] at he
    rcases eq_or_lt_of_le (hp_anti he.le) with hp_eq | hp_lt
    · rw [pairModulus_eq_zero_of_le hp_eq.symm.le]
      simp
    · have hpair : seqApport (twoPartyVotes (p e.1 : ℝ) (p e.2)) c =
          seqApport (twoPartyVotes (p e.1 : ℝ) (p e.2)) c' := by
        rw [← pairVotes_eq_twoPartyVotes (fun k ↦ (p k : ℝ)) e.1 e.2,
          ← extractPair_seqApport hpR hc.1 he, ← extractPair_seqApport hpR hc'.1 he, heq]
      have hiff := (seqApport_twoParty_eq_iff_general (hp e.2) hp_lt hc_Icc hc'_Icc).mp hpair
      rcases hiff with ⟨rfl, _⟩ | ⟨_, _, hfl⟩
      · exact absurd rfl hc.2.ne
      · simpa [pairModulus_apply] using hfl
  · intro hfl
    refine eq_of_extractPair_eq fun i j hij ↦ ?_
    rw [extractPair_seqApport hpR hc.1 hij, extractPair_seqApport hpR hc'.1 hij,
      pairVotes_eq_twoPartyVotes]
    rcases eq_or_lt_of_le (hp_anti hij.le) with hp_eq | hp_lt
    · rw [hp_eq, seqApport_twoParty_same (hpR i) hc.1, seqApport_twoParty_same (hpR i) hc'.1]
    · refine (seqApport_twoParty_eq_iff_general (hp j) hp_lt hc_Icc hc'_Icc).mpr ?_
      right
      exact ⟨hc.2, hc'.2,
        by simpa [pairModulus_apply] using hfl (i, j) (mem_orderedPairs.mpr hij)⟩

private noncomputable def endpointRepresentative {n : ℕ} [NeZero n] (p : Fin n → ℕ) :
    Option {q // q ∈ endpointUnion p} → (ℕ → Fin n)
  | none => seqApport (fun k ↦ (p k : ℝ)) 1
  | some q => seqApport (fun k ↦ (p k : ℝ)) (q.1 : ℝ)

private theorem endpointRepresentative_injective {n : ℕ} [NeZero n] {p : Fin n → ℕ}
    (hp : ∀ i, 0 < p i) (hp_anti : Antitone p) :
    Function.Injective (endpointRepresentative p) := by
  have hpR : ∀ k, 0 < (p k : ℝ) := fun k ↦ by exact_mod_cast hp k
  have hne_one : ∀ q : {q // q ∈ endpointUnion p},
      endpointRepresentative p none ≠ endpointRepresentative p (some q) := by
    rintro ⟨q, hq⟩ heq
    obtain ⟨e, he, hqe⟩ := mem_endpointUnion.mp hq
    rw [mem_orderedPairs] at he
    have hm_pos : 0 < pairModulus p e := by
      by_contra hm0
      rw [Nat.eq_zero_of_not_pos hm0, endpointSet_zero] at hqe
      exact Finset.notMem_empty q hqe
    have hp_lt : p e.2 < p e.1 := by
      rcases eq_or_lt_of_le (hp_anti he.le) with hp_eq | hlt
      · rw [pairModulus_eq_zero_of_le hp_eq.symm.le] at hm_pos
        exact absurd hm_pos (lt_irrefl 0)
      · exact hlt
    obtain ⟨hq0, hq1⟩ := endpointUnion_bounds hq
    have hqR0 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
    have hqR1 : (q : ℝ) < 1 := by exact_mod_cast hq1
    have hpair : seqApport (twoPartyVotes (p e.1 : ℝ) (p e.2)) 1 =
        seqApport (twoPartyVotes (p e.1 : ℝ) (p e.2)) (q : ℝ) := by
      rw [← pairVotes_eq_twoPartyVotes (fun k ↦ (p k : ℝ)) e.1 e.2,
        ← extractPair_seqApport hpR zero_le_one he, ← extractPair_seqApport hpR hqR0 he]
      exact congrArg (fun S ↦ extractPair S e.1 e.2) heq
    have hiff := (seqApport_twoParty_eq_iff_general (hp e.2) hp_lt ⟨zero_le_one, le_rfl⟩
      ⟨hqR0, hqR1.le⟩).mp hpair
    rcases hiff with ⟨_, hq_eq1⟩ | ⟨h1_lt, _, _⟩
    · linarith
    · linarith
  have hlt_ne : ∀ (q₁ q₂ : {q // q ∈ endpointUnion p}), q₁.1 < q₂.1 →
      endpointRepresentative p (some q₁) ≠ endpointRepresentative p (some q₂) := by
    intro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ hlt heq
    obtain ⟨hq₁0, hq₁1⟩ := endpointUnion_bounds hq₁
    obtain ⟨hq₂0, hq₂1⟩ := endpointUnion_bounds hq₂
    have hc₁ : (q₁ : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by exact_mod_cast hq₁0, by exact_mod_cast hq₁1⟩
    have hc₂ : (q₂ : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by exact_mod_cast hq₂0, by exact_mod_cast hq₂1⟩
    obtain ⟨e, he, hq₂e⟩ := mem_endpointUnion.mp hq₂
    rw [endpointSet_def, Finset.mem_image] at hq₂e
    obtain ⟨r, hr_mem, hr_eq⟩ := hq₂e
    set m := pairModulus p e
    have hr_lt : r < m := Finset.mem_range.mp hr_mem
    have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le r) hr_lt
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm_pos
    have hfl_eq := (seqApport_eq_iff_forall_floor_eq_of_lt_one hp hp_anti hc₁ hc₂).mp heq e he
    change ⌊(q₁ : ℝ) * (m : ℝ)⌋ = ⌊(q₂ : ℝ) * (m : ℝ)⌋ at hfl_eq
    have hq₂m : (q₂ : ℝ) * (m : ℝ) = (r : ℝ) := by
      have hQ : q₂ * (m : ℚ) = (r : ℚ) := by
        rw [← hr_eq, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm_pos.ne')]
      exact_mod_cast hQ
    have hfl₂ : ⌊(q₂ : ℝ) * (m : ℝ)⌋ = (r : ℤ) := by
      rw [hq₂m]
      exact Int.floor_natCast r
    have hq₁_lt_q₂R : (q₁ : ℝ) < (q₂ : ℝ) := by exact_mod_cast hlt
    have hq₁m_lt : (q₁ : ℝ) * (m : ℝ) < (r : ℝ) := by
      rw [← hq₂m]
      exact mul_lt_mul_of_pos_right hq₁_lt_q₂R hmR
    have hfl₁_lt : ⌊(q₁ : ℝ) * (m : ℝ)⌋ < (r : ℤ) :=
      Int.floor_lt.mpr (by simpa using hq₁m_lt)
    omega
  intro x y hxy
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some q => exact absurd hxy (hne_one q)
  | some q₁ =>
    cases y with
    | none => exact absurd hxy.symm (hne_one q₁)
    | some q₂ =>
      rcases lt_trichotomy q₁.1 q₂.1 with hlt | heq | hgt
      · exact absurd hxy (hlt_ne q₁ q₂ hlt)
      · exact congrArg some (Subtype.ext heq)
      · exact absurd hxy.symm (hlt_ne q₂ q₁ hgt)

private theorem range_endpointRepresentative_eq_image {n : ℕ} [NeZero n] {p : Fin n → ℕ}
    (hp : ∀ i, 0 < p i) (hp_anti : Antitone p) :
    Set.range (endpointRepresentative p) =
      (fun c : ℝ ↦ seqApport (fun k ↦ (p k : ℝ)) c) '' Set.Icc 0 1 := by
  have hpR : ∀ k, 0 < (p k : ℝ) := fun k ↦ by exact_mod_cast hp k
  ext S
  simp only [Set.mem_range, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨x, rfl⟩
    cases x with
    | none => exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    | some q =>
      obtain ⟨hq0, hq1⟩ := endpointUnion_bounds q.2
      exact ⟨(q.1 : ℝ), ⟨by exact_mod_cast hq0, (by exact_mod_cast hq1 : (q.1 : ℝ) < 1).le⟩, rfl⟩
  · rintro ⟨c, ⟨hc0, hc1⟩, rfl⟩
    rcases eq_or_lt_of_le hc1 with rfl | hclt
    · exact ⟨none, rfl⟩
    · rcases (endpointUnion p).eq_empty_or_nonempty with hemp | hne
      · refine ⟨none, ?_⟩
        change seqApport (fun k ↦ (p k : ℝ)) 1 = seqApport (fun k ↦ (p k : ℝ)) c
        refine eq_of_extractPair_eq fun i j hij ↦ ?_
        have hm0 : pairModulus p (i, j) = 0 := by
          by_contra hm_ne
          have h0 : (0 : ℚ) ∈ endpointUnion p :=
            mem_endpointUnion.mpr ⟨(i, j), mem_orderedPairs.mpr hij,
              zero_mem_endpointSet (Nat.pos_of_ne_zero hm_ne)⟩
          rw [hemp] at h0
          exact Finset.notMem_empty 0 h0
        have hp_eq : p i = p j := by
          rcases eq_or_lt_of_le (hp_anti hij.le) with heq | hlt
          · exact heq.symm
          · have hpos := pairModulus_pos_of_lt (e := (i, j)) hlt
            rw [hm0] at hpos
            exact absurd hpos (lt_irrefl 0)
        rw [extractPair_seqApport hpR zero_le_one hij, extractPair_seqApport hpR hc0 hij,
          pairVotes_eq_twoPartyVotes, hp_eq, seqApport_twoParty_same (hpR j) zero_le_one,
          seqApport_twoParty_same (hpR j) hc0]
      · obtain ⟨q₀, hq₀⟩ := hne
        obtain ⟨e₀, he₀, hq₀e⟩ := mem_endpointUnion.mp hq₀
        have hm₀_pos : 0 < pairModulus p e₀ := by
          by_contra hm0
          rw [Nat.eq_zero_of_not_pos hm0, endpointSet_zero] at hq₀e
          exact Finset.notMem_empty q₀ hq₀e
        have hzero_mem : (0 : ℚ) ∈ (endpointUnion p).filter (fun q : ℚ ↦ (q : ℝ) ≤ c) :=
          Finset.mem_filter.mpr
            ⟨mem_endpointUnion.mpr ⟨e₀, he₀, zero_mem_endpointSet hm₀_pos⟩, by simpa using hc0⟩
        set U_le := (endpointUnion p).filter (fun q : ℚ ↦ (q : ℝ) ≤ c)
        set q := U_le.max' ⟨0, hzero_mem⟩
        have hq_mem_filter : q ∈ U_le := Finset.max'_mem U_le ⟨0, hzero_mem⟩
        obtain ⟨hq_union, hq_le_c⟩ := Finset.mem_filter.mp hq_mem_filter
        obtain ⟨hq0, hq1⟩ := endpointUnion_bounds hq_union
        have hq_Ico : (q : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
          ⟨by exact_mod_cast hq0, by exact_mod_cast hq1⟩
        refine ⟨some ⟨q, hq_union⟩, ?_⟩
        change seqApport (fun k ↦ (p k : ℝ)) (q : ℝ) = seqApport (fun k ↦ (p k : ℝ)) c
        refine (seqApport_eq_iff_forall_floor_eq_of_lt_one hp hp_anti hq_Ico ⟨hc0, hclt⟩).mpr ?_
        intro e he
        set m := pairModulus p e
        rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
        · simp [hm0]
        · have hmR : (0 : ℝ) < m := by exact_mod_cast hm_pos
          have hle1 : ⌊(q : ℝ) * (m : ℝ)⌋ ≤ ⌊c * (m : ℝ)⌋ :=
            Int.floor_mono (mul_le_mul_of_nonneg_right hq_le_c hmR.le)
          set ℓZ := ⌊c * (m : ℝ)⌋
          have hℓ_nn : 0 ≤ ℓZ := Int.floor_nonneg.mpr (mul_nonneg hc0 hmR.le)
          have hℓ_lt : ℓZ < (m : ℤ) :=
            Int.floor_lt.mpr (by simpa using mul_lt_of_lt_one_left hmR hclt)
          set ℓ := ℓZ.toNat
          have hℓ_cast : (ℓ : ℤ) = ℓZ := Int.toNat_of_nonneg hℓ_nn
          have hℓ_lt_m : ℓ < m := by omega
          have hr_mem_set : ((ℓ : ℚ) / m) ∈ endpointSet m := by
            rw [endpointSet_def, Finset.mem_image]
            exact ⟨ℓ, Finset.mem_range.mpr hℓ_lt_m, rfl⟩
          have hr_union : ((ℓ : ℚ) / m) ∈ endpointUnion p :=
            mem_endpointUnion.mpr ⟨e, he, hr_mem_set⟩
          have hr_le_c : (((ℓ : ℚ) / m : ℚ) : ℝ) ≤ c := by
            rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_le_iff₀ hmR]
            have hfl_le : (ℓZ : ℝ) ≤ c * (m : ℝ) := Int.floor_le (c * (m : ℝ))
            rwa [← hℓ_cast, Int.cast_natCast] at hfl_le
          have hr_le_q : ((ℓ : ℚ) / m) ≤ q :=
            Finset.le_max' U_le ((ℓ : ℚ) / m) (Finset.mem_filter.mpr ⟨hr_union, hr_le_c⟩)
          have hr_le_qR : (((ℓ : ℚ) / m : ℚ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr_le_q
          rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_le_iff₀ hmR] at hr_le_qR
          have hle2 : ℓZ ≤ ⌊(q : ℝ) * (m : ℝ)⌋ := by
            rw [← hℓ_cast]
            exact Int.le_floor.mpr (by exact_mod_cast hr_le_qR)
          omega

/-- Finiteness of the set of stationary apportionment sequences over `c ∈ [0, 1]` for any positive
antitone integer vote vector `p`. -/
theorem seqApport_image_finite_antitone {n : ℕ} [NeZero n] {p : Fin n → ℕ} (hp : ∀ i, 0 < p i)
    (hp_anti : Antitone p) :
    Set.Finite ((fun c : ℝ ↦ seqApport (fun k ↦ (p k : ℝ)) c) '' Set.Icc 0 1) := by
  rw [← range_endpointRepresentative_eq_image hp hp_anti]
  exact Set.finite_range (endpointRepresentative p)

/-- Finiteness of the set of stationary apportionment sequences over `c ∈ [0, 1]` for any positive
strictly decreasing integer vote vector `p`. -/
theorem seqApport_image_finite {n : ℕ} [NeZero n] {p : Fin n → ℕ} (hp : ∀ i, 0 < p i)
    (hp_strict : StrictAnti p) :
    Set.Finite ((fun c : ℝ ↦ seqApport (fun k ↦ (p k : ℝ)) c) '' Set.Icc 0 1) :=
  seqApport_image_finite_antitone hp hp_strict.antitone

/-- For any positive antitone integer vote vector `p`, the number of distinct stationary
apportionment sequences over `c ∈ [0, 1]` equals `1 + (endpointUnion p).card`. -/
theorem ncard_seqApport_antitone_eq_one_add_card_endpointUnion {n : ℕ} [NeZero n] {p : Fin n → ℕ}
    (hp : ∀ i, 0 < p i) (hp_anti : Antitone p) :
    Set.ncard ((fun c : ℝ ↦ seqApport (fun k ↦ (p k : ℝ)) c) '' Set.Icc 0 1) =
      1 + (endpointUnion p).card := by
  rw [← range_endpointRepresentative_eq_image hp hp_anti,
    Set.ncard_range_of_injective (endpointRepresentative_injective hp hp_anti),
    Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe, add_comm]

/-- For positive strictly decreasing integer votes `p`, the number of distinct stationary
apportionment sequences over `c ∈ [0, 1]` equals `1 + (endpointUnion p).card`. -/
theorem ncard_seqApport_eq_one_add_card_endpointUnion {n : ℕ} [NeZero n] {p : Fin n → ℕ}
    (hp : ∀ i, 0 < p i) (hp_strict : StrictAnti p) :
    Set.ncard ((fun c : ℝ ↦ seqApport (fun k ↦ (p k : ℝ)) c) '' Set.Icc 0 1) =
      1 + (endpointUnion p).card :=
  ncard_seqApport_antitone_eq_one_add_card_endpointUnion hp hp_strict.antitone

/-- Inclusion-exclusion formula in intersection-cardinality powerset form for the number of
distinct stationary apportionment sequences over `c ∈ [0, 1]`. -/
theorem ncard_seqApport_eq_inclusion_exclusion_inf' {n : ℕ} [NeZero n] {p : Fin n → ℕ}
    (hp : ∀ i, 0 < p i) (hp_strict : StrictAnti p) :
    ((Set.ncard ((fun c : ℝ ↦ seqApport (fun k ↦ (p k : ℝ)) c) '' Set.Icc 0 1) : ℕ) : ℤ) =
      1 + ∑ t : (orderedPairs n).powerset.filter (·.Nonempty),
        (-1 : ℤ) ^ (t.1.card + 1) *
          (((t.1.inf' (Finset.mem_filter.1 t.2).2
            fun e ↦ endpointSet (pairModulus p e)).card : ℕ) : ℤ) := by
  rw [ncard_seqApport_eq_one_add_card_endpointUnion hp hp_strict, Nat.cast_add, Nat.cast_one,
    endpointUnion_def, Finset.inclusion_exclusion_card_biUnion]

/-- Inclusion-exclusion formula in greatest-common-divisor powerset form for the number of
distinct stationary apportionment sequences over `c ∈ [0, 1]`. -/
theorem ncard_seqApport_eq_inclusion_exclusion {n : ℕ} [NeZero n] {p : Fin n → ℕ}
    (hp : ∀ i, 0 < p i) (hp_strict : StrictAnti p) :
    ((Set.ncard ((fun c : ℝ ↦ seqApport (fun k ↦ (p k : ℝ)) c) '' Set.Icc 0 1) : ℕ) : ℤ) =
      1 + ∑ t ∈ (orderedPairs n).powerset.filter (·.Nonempty),
        (-1 : ℤ) ^ (t.card + 1) * ((t.gcd (pairModulus p) : ℕ) : ℤ) := by
  rw [ncard_seqApport_eq_inclusion_exclusion_inf' hp hp_strict]
  congr 1
  rw [← Finset.sum_attach ((orderedPairs n).powerset.filter (·.Nonempty))]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  obtain ⟨ht_sub, ht_ne⟩ := Finset.mem_filter.mp t.2
  rw [Finset.mem_powerset] at ht_sub
  have hmod_pos : ∀ e ∈ t.1, 0 < pairModulus p e := fun e he ↦
    pairModulus_pos hp_strict (ht_sub he)
  rw [inf'_endpointSet_eq ht_ne hmod_pos, card_endpointSet]

private lemma powerset_filter_nonempty_eq_biUnion_powersetCard {α : Type*} [DecidableEq α]
    (s : Finset α) :
    s.powerset.filter (·.Nonempty) = (Finset.Icc 1 s.card).biUnion s.powersetCard := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc,
    Finset.mem_powersetCard]
  constructor
  · rintro ⟨ht_sub, ht_ne⟩
    exact ⟨t.card, ⟨Finset.card_pos.mpr ht_ne, Finset.card_le_card ht_sub⟩, ht_sub, rfl⟩
  · rintro ⟨k, ⟨hk1, _⟩, ht_sub, rfl⟩
    exact ⟨ht_sub, Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one hk1)⟩

/-- Cardinality-grouped inclusion-exclusion formula in greatest-common-divisor form for the number
of distinct stationary apportionment sequences over `c ∈ [0, 1]`. -/
theorem ncard_seqApport_eq_sum_powersetCard {n : ℕ} [NeZero n] {p : Fin n → ℕ}
    (hp : ∀ i, 0 < p i) (hp_strict : StrictAnti p) :
    ((Set.ncard ((fun c : ℝ ↦ seqApport (fun k ↦ (p k : ℝ)) c) '' Set.Icc 0 1) : ℕ) : ℤ) =
      1 + ∑ k ∈ Finset.Icc 1 (Nat.choose n 2),
        (-1 : ℤ) ^ (k + 1) *
          ∑ t ∈ (orderedPairs n).powersetCard k, ((t.gcd (pairModulus p) : ℕ) : ℤ) := by
  rw [ncard_seqApport_eq_inclusion_exclusion hp hp_strict]
  congr 1
  rw [powerset_filter_nonempty_eq_biUnion_powersetCard, card_orderedPairs, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [(Finset.mem_powersetCard.mp ht).2]
  · intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ hne ?_
    rw [← (Finset.mem_powersetCard.mp ht₁).2, (Finset.mem_powersetCard.mp ht₂).2]

/-- Cardinality-grouped inclusion-exclusion formula in intersection-cardinality form for the
number of distinct stationary apportionment sequences over `c ∈ [0, 1]`. -/
theorem ncard_seqApport_eq_sum_powersetCard_inter {n : ℕ} [NeZero n] {p : Fin n → ℕ}
    (hp : ∀ i, 0 < p i) (hp_strict : StrictAnti p) :
    ((Set.ncard ((fun c : ℝ ↦ seqApport (fun k ↦ (p k : ℝ)) c) '' Set.Icc 0 1) : ℕ) : ℤ) =
      1 + ∑ k ∈ Finset.Icc 1 (Nat.choose n 2),
        (-1 : ℤ) ^ (k + 1) *
          ∑ t ∈ (orderedPairs n).powersetCard k,
            ((Set.ncard (⋂ e ∈ t, (endpointSet (pairModulus p e) : Set ℚ)) : ℕ) : ℤ) := by
  rw [ncard_seqApport_eq_sum_powersetCard hp hp_strict]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  obtain ⟨ht_sub, hcard⟩ := Finset.mem_powersetCard.mp ht
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have ht_ne : t.Nonempty := Finset.card_pos.mp (by omega)
  have hmod_pos : ∀ e ∈ t, 0 < pairModulus p e := fun e he ↦
    pairModulus_pos hp_strict (ht_sub he)
  have hset : (⋂ e ∈ t, (endpointSet (pairModulus p e) : Set ℚ)) =
      ((t.inf' ht_ne fun e ↦ endpointSet (pairModulus p e) : Finset ℚ) : Set ℚ) := by
    ext q
    simp only [Set.mem_iInter, Finset.mem_coe, Finset.mem_inf']
  rw [hset, Set.ncard_coe_finset, inf'_endpointSet_eq ht_ne hmod_pos, card_endpointSet]

/-! ### Tied Vote Totals and Reduction to Distinct-Vote Subsets -/

private lemma count_tie_invariant {n : ℕ} [NeZero n] {p : Fin n → ℝ} (hp : ∀ k, 0 < p k)
    {c : ℝ} (hc : 0 ≤ c) {i j : Fin n} (hij : i.1 + 1 = j.1) (hpij : p i = p j) :
    ∀ t : ℕ,
      seqApportCount p c t i = seqApportCount p c t j ∨
        (seqApportCount p c t i = seqApportCount p c t j + 1 ∧ seqApport p c t = j) := by
  have hij_lt : i < j := Fin.lt_def.mpr (by omega)
  have hij_ne : i ≠ j := hij_lt.ne
  intro t
  induction t with
  | zero =>
    left
    simp
  | succ t ih =>
    rcases ih with heq | ⟨hsucc, hwin_j⟩
    · by_cases hwin_i : seqApport p c t = i
      · right
        have hai : seqApportCount p c (t + 1) i = seqApportCount p c t i + 1 := by
          simp [seqApportCount_succ_apply, hwin_i]
        have haj : seqApportCount p c (t + 1) j = seqApportCount p c t j := by
          simp [seqApportCount_succ_apply, hwin_i, hij_ne.symm]
        refine ⟨by omega, ?_⟩
        rw [seqApport_def, stationaryWinner_eq_iff hc]
        intro k hkj
        rcases eq_or_ne k i with rfl | hki
        · by_cases hzero : (seqApportCount p c t k : ℝ) + c = 0
          · have h0j : (seqApportCount p c (t + 1) j : ℝ) + c = 0 := by
              rw [haj, ← heq]; exact hzero
            have h1i : (seqApportCount p c (t + 1) k : ℝ) + c ≠ 0 := by
              rw [hai]; push_cast; linarith
            exact stationaryBeats_of_zero_pos h0j h1i
          · have hpos0 : 0 < (seqApportCount p c (t + 1) j : ℝ) + c := by
              rw [haj, ← heq]
              exact lt_of_le_of_ne (by positivity) (Ne.symm hzero)
            have hpos1 : 0 < (seqApportCount p c (t + 1) k : ℝ) + c := by
              rw [hai]; positivity
            rw [stationaryBeats_iff_of_pos hpos0 hpos1, hai, haj, ← heq, ← hpij]
            left
            push_cast
            have hp_pos := hp k
            nlinarith
        · have hak : seqApportCount p c (t + 1) k = seqApportCount p c t k := by
            simp [seqApportCount_succ_apply, hwin_i, hki]
          have hbeat_i : stationaryBeats p c (seqApportCount p c t) i k := by
            have hw : stationaryWinner p c (seqApportCount p c t) = i := by
              rwa [← seqApport_def]
            exact (stationaryWinner_eq_iff hc).mp hw k hki
          have hlt_iff : j < k ↔ i < k := by
            simp only [Fin.lt_def]
            have hkv_ne : k.1 ≠ j.1 := fun h ↦ hkj (Fin.ext h)
            omega
          rw [stationaryBeats_def] at hbeat_i ⊢
          rw [haj, hak, ← heq, ← hpij, hlt_iff]
          exact hbeat_i
      · left
        have hnot_j : seqApport p c t ≠ j := by
          intro hwj
          rw [seqApport_def] at hwj
          have hbeat_ji : stationaryBeats p c (seqApportCount p c t) j i :=
            (stationaryWinner_eq_iff hc).mp hwj i hij_ne
          rw [stationaryBeats_def, ← heq, ← hpij] at hbeat_ji
          by_cases hz : (seqApportCount p c t i : ℝ) + c = 0
          · simp [hz, lt_asymm hij_lt] at hbeat_ji
          · simp [hz, lt_asymm hij_lt] at hbeat_ji
        have hai : seqApportCount p c (t + 1) i = seqApportCount p c t i := by
          rw [seqApportCount_succ_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm hwin_i]
        have haj : seqApportCount p c (t + 1) j = seqApportCount p c t j := by
          rw [seqApportCount_succ_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm hnot_j]
        rw [hai, haj, heq]
    · left
      have hai : seqApportCount p c (t + 1) i = seqApportCount p c t i := by
        simp [seqApportCount_succ_apply, hwin_j, hij_ne]
      have haj : seqApportCount p c (t + 1) j = seqApportCount p c t j + 1 := by
        simp [seqApportCount_succ_apply, hwin_j]
      omega

/-- When two adjacent party indices `i` and `j` (`i.1 + 1 = j.1`) have equal positive vote totals
`p i = p j`, every seat awarded to party `i` at step `t` is immediately followed at step `t + 1`
by a seat awarded to party `j`. -/
theorem seqApport_succ_of_eq_votes {n : ℕ} [NeZero n] {p : Fin n → ℝ} (hp : ∀ k, 0 < p k)
    {c : ℝ} (hc : 0 ≤ c) {i j : Fin n} (hij : i.1 + 1 = j.1) (hpij : p i = p j) {t : ℕ}
    (ht : seqApport p c t = i) :
    seqApport p c (t + 1) = j := by
  have hij_ne : i ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
  rcases count_tie_invariant hp hc hij hpij (t + 1) with heq | ⟨_, hwin⟩
  · exfalso
    rcases count_tie_invariant hp hc hij hpij t with heq_t | ⟨_, hwin_j⟩
    · have hai : seqApportCount p c (t + 1) i = seqApportCount p c t i + 1 := by
        simp [seqApportCount_succ_apply, ht]
      have haj : seqApportCount p c (t + 1) j = seqApportCount p c t j := by
        simp [seqApportCount_succ_apply, ht, hij_ne.symm]
      omega
    · exact hij_ne (ht.symm.trans hwin_j)
  · exact hwin

/-- Restricting an antitone vote vector `p : Fin n → ℕ` along the order embedding of a subset
`Nstar : Finset (Fin n)` on which `p` is injective yields a strictly decreasing vote vector. -/
theorem strictAnti_comp_orderEmbOfFin {n m : ℕ} {p : Fin n → ℕ} (hp_anti : Antitone p)
    {Nstar : Finset (Fin n)} (hinj : Set.InjOn p ↑Nstar) (hm : Nstar.card = m) :
    StrictAnti (p ∘ Nstar.orderEmbOfFin hm) := by
  intro a b hab
  dsimp only [Function.comp_apply]
  set emb := Nstar.orderEmbOfFin hm
  have hlt_emb : emb a < emb b := emb.strictMono hab
  have hle : p (emb b) ≤ p (emb a) := hp_anti hlt_emb.le
  refine lt_of_le_of_ne hle fun heq ↦ hlt_emb.ne ?_
  exact hinj (Finset.orderEmbOfFin_mem Nstar hm a)
    (Finset.orderEmbOfFin_mem Nstar hm b) heq.symm

/-- Restricting an antitone vote vector `p` to a subset `Nstar` containing a representative of
every vote value preserves `endpointUnion`. -/
theorem endpointUnion_eq_of_distinct_subset {n m : ℕ} {p : Fin n → ℕ} (hp_anti : Antitone p)
    {Nstar : Finset (Fin n)} (hinj : Set.InjOn p ↑Nstar)
    (hcover : ∀ i : Fin n, ∃ j ∈ Nstar, p j = p i) (hm : Nstar.card = m) :
    endpointUnion p = endpointUnion (p ∘ Nstar.orderEmbOfFin hm) := by
  set emb := Nstar.orderEmbOfFin hm
  set q : Fin m → ℕ := p ∘ emb
  have hq_strict : StrictAnti q := strictAnti_comp_orderEmbOfFin hp_anti hinj hm
  ext x
  simp only [mem_endpointUnion]
  constructor
  · rintro ⟨⟨i, j⟩, hij_mem, hx⟩
    rw [mem_orderedPairs] at hij_mem
    have hm_pos : 0 < pairModulus p (i, j) := by
      by_contra hm0
      rw [Nat.eq_zero_of_not_pos hm0, endpointSet_zero] at hx
      exact Finset.notMem_empty x hx
    have hp_lt : p j < p i := by
      rcases eq_or_lt_of_le (hp_anti hij_mem.le) with heq | hlt
      · rw [pairModulus_eq_zero_of_le heq.symm.le] at hm_pos
        exact absurd hm_pos (lt_irrefl 0)
      · exact hlt
    obtain ⟨i', hi'_mem, hpi'⟩ := hcover i
    obtain ⟨j', hj'_mem, hpj'⟩ := hcover j
    have hi'_range : i' ∈ Set.range emb := by
      rwa [Finset.range_orderEmbOfFin]
    have hj'_range : j' ∈ Set.range emb := by
      rwa [Finset.range_orderEmbOfFin]
    obtain ⟨a, rfl⟩ := hi'_range
    obtain ⟨b, rfl⟩ := hj'_range
    have hq_lt : q b < q a := by
      change p (emb b) < p (emb a)
      omega
    have hab : a < b := by
      by_contra hba
      exact (not_lt_of_ge (hq_strict.antitone (not_lt.mp hba))) hq_lt
    have hmod_eq : pairModulus q (a, b) = pairModulus p (i, j) := by
      simp only [pairModulus_apply, q, Function.comp_apply, hpi', hpj']
    exact ⟨(a, b), mem_orderedPairs.mpr hab, hmod_eq ▸ hx⟩
  · rintro ⟨⟨a, b⟩, hab_mem, hx⟩
    rw [mem_orderedPairs] at hab_mem
    have hlt_emb : emb a < emb b := emb.strictMono hab_mem
    have hmod_eq : pairModulus p (emb a, emb b) = pairModulus q (a, b) := by
      simp only [pairModulus_apply, q, Function.comp_apply]
    exact ⟨(emb a, emb b), mem_orderedPairs.mpr hlt_emb, hmod_eq ▸ hx⟩

/-- For any positive antitone integer vote vector `p` and any maximal subset `Nstar` of parties
with pairwise distinct vote totals (reindexed in strictly decreasing order as
`q = p ∘ Nstar.orderEmbOfFin hm`), the number of distinct `n`-party stationary apportionment
sequences equals the number of distinct `m`-party stationary apportionment sequences for `q`. -/
theorem ncard_seqApport_antitone_eq_distinct_subset {n m : ℕ} [NeZero n] [NeZero m]
    {p : Fin n → ℕ} (hp : ∀ i, 0 < p i) (hp_anti : Antitone p)
    {Nstar : Finset (Fin n)} (hinj : Set.InjOn p ↑Nstar)
    (hcover : ∀ i : Fin n, ∃ j ∈ Nstar, p j = p i) (hm : Nstar.card = m) :
    let q : Fin m → ℕ := p ∘ Nstar.orderEmbOfFin hm
    Set.ncard ((fun c : ℝ ↦ seqApport (fun k ↦ (p k : ℝ)) c) '' Set.Icc 0 1) =
      Set.ncard ((fun c : ℝ ↦ seqApport (fun k ↦ (q k : ℝ)) c) '' Set.Icc 0 1) ∧
    Set.ncard ((fun c : ℝ ↦ seqApport (fun k ↦ (p k : ℝ)) c) '' Set.Icc 0 1) =
      1 + (endpointUnion q).card := by
  intro q
  have hq_pos : ∀ r : Fin m, 0 < q r := fun r ↦ hp (Nstar.orderEmbOfFin hm r)
  have hq_strict : StrictAnti q := strictAnti_comp_orderEmbOfFin hp_anti hinj hm
  have hunion : endpointUnion p = endpointUnion q :=
    endpointUnion_eq_of_distinct_subset hp_anti hinj hcover hm
  have hcard_p : Set.ncard ((fun c : ℝ ↦ seqApport (fun k ↦ (p k : ℝ)) c) '' Set.Icc 0 1) =
      1 + (endpointUnion q).card := by
    rw [ncard_seqApport_antitone_eq_one_add_card_endpointUnion hp hp_anti, hunion]
  have hcard_q : Set.ncard ((fun c : ℝ ↦ seqApport (fun k ↦ (q k : ℝ)) c) '' Set.Icc 0 1) =
      1 + (endpointUnion q).card :=
    ncard_seqApport_eq_one_add_card_endpointUnion hq_pos hq_strict
  exact ⟨hcard_p.trans hcard_q.symm, hcard_p⟩

/-! ### Worked Multi-Party Counting Examples -/

/-- For the three-party vote vector `p = ![16, 11, 7]`, the pairwise moduli are `(5, 9, 4)`, the
endpoint union has cardinality `16`, and there are `17` distinct stationary apportionment
sequences over `c ∈ [0, 1]`. -/
theorem example_count_16_11_7 :
    let p : Fin 3 → ℕ := ![16, 11, 7]
    pairModulus p (0, 1) = 5 ∧
      pairModulus p (0, 2) = 9 ∧
      pairModulus p (1, 2) = 4 ∧
      (endpointUnion p).card = 16 ∧
      Set.ncard ((fun c : ℝ ↦ seqApport (fun k ↦ (p k : ℝ)) c) '' Set.Icc 0 1) = 17 := by
  intro p
  have hp_pos : ∀ i : Fin 3, 0 < p i := fun i ↦ by fin_cases i <;> decide
  have hp_strict : StrictAnti p := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [p]
  have hZ := ncard_seqApport_eq_inclusion_exclusion hp_pos hp_strict
  have hsum : (1 + ∑ t ∈ (orderedPairs 3).powerset.filter (·.Nonempty),
      (-1 : ℤ) ^ (t.card + 1) * ((t.gcd (pairModulus p) : ℕ) : ℤ)) = 17 := by decide
  have hncard :
      Set.ncard ((fun c : ℝ ↦ seqApport (fun k ↦ (p k : ℝ)) c) '' Set.Icc 0 1) = 17 := by
    omega
  have hcard : (endpointUnion p).card = 16 := by
    have := ncard_seqApport_eq_one_add_card_endpointUnion hp_pos hp_strict
    omega
  exact ⟨by decide, by decide, by decide, hcard, hncard⟩

/-- Subset-size greatest-common-divisor sums `(48, 72, 80, 60, 24, 4)` in the inclusion-exclusion
expansion for `p = ![25, 17, 13, 5]`. -/
theorem example_ie_terms_25_17_13_5 :
    let p : Fin 4 → ℕ := ![25, 17, 13, 5]
    (∑ t ∈ (orderedPairs 4).powersetCard 1, t.gcd (pairModulus p)) = 48 ∧
      (∑ t ∈ (orderedPairs 4).powersetCard 2, t.gcd (pairModulus p)) = 72 ∧
      (∑ t ∈ (orderedPairs 4).powersetCard 3, t.gcd (pairModulus p)) = 80 ∧
      (∑ t ∈ (orderedPairs 4).powersetCard 4, t.gcd (pairModulus p)) = 60 ∧
      (∑ t ∈ (orderedPairs 4).powersetCard 5, t.gcd (pairModulus p)) = 24 ∧
      (∑ t ∈ (orderedPairs 4).powersetCard 6, t.gcd (pairModulus p)) = 4 := by
  decide

/-- For `p = ![25, 17, 13, 5]`, the six pairwise moduli are `(8, 12, 4, 4, 12, 8)`, the endpoint
union has cardinality `16`, and there are `17` distinct stationary apportionment sequences over
`c ∈ [0, 1]`. -/
theorem example_count_25_17_13_5 :
    let p : Fin 4 → ℕ := ![25, 17, 13, 5]
    (pairModulus p (0, 1), pairModulus p (0, 2), pairModulus p (0, 3),
        pairModulus p (1, 2), pairModulus p (1, 3), pairModulus p (2, 3)) =
        (8, 12, 4, 4, 12, 8) ∧
      (endpointUnion p).card = 16 ∧
      Set.ncard ((fun c : ℝ ↦ seqApport (fun k ↦ (p k : ℝ)) c) '' Set.Icc 0 1) = 17 := by
  intro p
  have hp_pos : ∀ i : Fin 4, 0 < p i := fun i ↦ by fin_cases i <;> decide
  have hp_strict : StrictAnti p := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [p]
  have hZ := ncard_seqApport_eq_inclusion_exclusion hp_pos hp_strict
  have hsum : (1 + ∑ t ∈ (orderedPairs 4).powerset.filter (·.Nonempty),
      (-1 : ℤ) ^ (t.card + 1) * ((t.gcd (pairModulus p) : ℕ) : ℤ)) = 17 := by decide
  have hncard :
      Set.ncard ((fun c : ℝ ↦ seqApport (fun k ↦ (p k : ℝ)) c) '' Set.Icc 0 1) = 17 := by
    omega
  have hcard : (endpointUnion p).card = 16 := by
    have := ncard_seqApport_eq_one_add_card_endpointUnion hp_pos hp_strict
    omega
  exact ⟨by decide, hcard, hncard⟩

private lemma card_set16_le {α : Type*} [DecidableEq α]
    (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ a₁₆ : α) :
    ({a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂, a₁₃, a₁₄, a₁₅, a₁₆} : Finset α).card ≤
      16 := by
  repeat refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
  exact le_rfl

/-- Pairwise reduced moduli `(8, 12, 4, 4, 12, 8)` and explicit 16-element rational endpoint set
for the four-party vote vector `p = ![25, 17, 13, 5]`. -/
theorem example_moduli_25_17_13_5 :
    let p : Fin 4 → ℕ := ![25, 17, 13, 5]
    pairModulus p (0, 1) = 8 ∧
      pairModulus p (0, 2) = 12 ∧
      pairModulus p (0, 3) = 4 ∧
      pairModulus p (1, 2) = 4 ∧
      pairModulus p (1, 3) = 12 ∧
      pairModulus p (2, 3) = 8 ∧
      endpointUnion p =
        ({0, 1 / 12, 1 / 8, 2 / 12, 1 / 4, 4 / 12, 3 / 8, 5 / 12,
          2 / 4, 7 / 12, 5 / 8, 8 / 12, 3 / 4, 10 / 12, 7 / 8, 11 / 12} : Finset ℚ) := by
  intro p
  obtain ⟨_, hcard, _⟩ := example_count_25_17_13_5
  have hm01 : pairModulus p (0, 1) = 8 := by decide
  have hm02 : pairModulus p (0, 2) = 12 := by decide
  have hm03 : pairModulus p (0, 3) = 4 := by decide
  have hm12 : pairModulus p (1, 2) = 4 := by decide
  have hm13 : pairModulus p (1, 3) = 12 := by decide
  have hm23 : pairModulus p (2, 3) = 8 := by decide
  refine ⟨hm01, hm02, hm03, hm12, hm13, hm23, ?_⟩
  set S : Finset ℚ := {0, 1 / 12, 1 / 8, 2 / 12, 1 / 4, 4 / 12, 3 / 8, 5 / 12,
    2 / 4, 7 / 12, 5 / 8, 8 / 12, 3 / 4, 10 / 12, 7 / 8, 11 / 12}
  have hmemS : ∀ q : ℚ, q ∈ S ↔
      q = 0 ∨ q = 1 / 12 ∨ q = 1 / 8 ∨ q = 2 / 12 ∨ q = 1 / 4 ∨ q = 4 / 12 ∨ q = 3 / 8 ∨
        q = 5 / 12 ∨ q = 2 / 4 ∨ q = 7 / 12 ∨ q = 5 / 8 ∨ q = 8 / 12 ∨ q = 3 / 4 ∨
        q = 10 / 12 ∨ q = 7 / 8 ∨ q = 11 / 12 := fun q ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
  have hsub : endpointUnion p ⊆ S := by
    intro q hq
    obtain ⟨⟨i, j⟩, hij, hqe⟩ := mem_endpointUnion.mp hq
    have h12_8 : q ∈ endpointSet 12 ∨ q ∈ endpointSet 8 := by
      have hm4 : endpointSet 4 ⊆ endpointSet 12 :=
        (endpointSet_subset_iff (by decide) (by decide)).mpr (by decide)
      fin_cases i <;> fin_cases j <;> simp only [mem_orderedPairs] at hij <;> dsimp only at hqe
      · exact absurd hij (by decide)
      · right; exact hm01 ▸ hqe
      · left; exact hm02 ▸ hqe
      · left; exact hm4 (hm03 ▸ hqe)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · left; exact hm4 (hm12 ▸ hqe)
      · left; exact hm13 ▸ hqe
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · right; exact hm23 ▸ hqe
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
    rw [hmemS]
    rcases h12_8 with hq12 | hq8
    · rw [endpointSet_def, Finset.mem_image] at hq12
      obtain ⟨r, hr, rfl⟩ := hq12
      rw [Finset.mem_range] at hr
      have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
          r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
      rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num
    · rw [endpointSet_def, Finset.mem_image] at hq8
      obtain ⟨r, hr, rfl⟩ := hq8
      rw [Finset.mem_range] at hr
      have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
      rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num
  have hS_le : S.card ≤ 16 :=
    card_set16_le 0 (1 / 12) (1 / 8) (2 / 12) (1 / 4) (4 / 12) (3 / 8) (5 / 12)
      (2 / 4) (7 / 12) (5 / 8) (8 / 12) (3 / 4) (10 / 12) (7 / 8) (11 / 12)
  exact Finset.eq_of_subset_of_card_le hsub (hS_le.trans hcard.symm.le)

/-- For the four-party vote vector `p = ![27, 25, 17, 9]`, the endpoint union has cardinality `24`
and there are `25` distinct stationary apportionment sequences over `c ∈ [0, 1]`. -/
theorem example_count_27_25_17_9 :
    let p : Fin 4 → ℕ := ![27, 25, 17, 9]
    (endpointUnion p).card = 24 ∧
      Set.ncard ((fun c : ℝ ↦ seqApport (fun k ↦ (p k : ℝ)) c) '' Set.Icc 0 1) = 25 := by
  intro p
  have hp_pos : ∀ i : Fin 4, 0 < p i := fun i ↦ by fin_cases i <;> decide
  have hp_strict : StrictAnti p := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [p]
  have hZ := ncard_seqApport_eq_inclusion_exclusion hp_pos hp_strict
  have hsum : (1 + ∑ t ∈ (orderedPairs 4).powerset.filter (·.Nonempty),
      (-1 : ℤ) ^ (t.card + 1) * ((t.gcd (pairModulus p) : ℕ) : ℤ)) = 25 := by decide
  have hncard :
      Set.ncard ((fun c : ℝ ↦ seqApport (fun k ↦ (p k : ℝ)) c) '' Set.Icc 0 1) = 25 := by
    omega
  have hcard : (endpointUnion p).card = 24 := by
    have := ncard_seqApport_eq_one_add_card_endpointUnion hp_pos hp_strict
    omega
  exact ⟨hcard, hncard⟩

/-- Concrete instantiation of the tied-vote reduction on `p = ![16, 11, 11, 7]`: restricting to
the maximal distinct-vote subset `Nstar = {0, 1, 3}` recovers `q = ![16, 11, 7]` and yields `17`
distinct four-party stationary apportionment sequences. -/
theorem example_count_16_11_11_7 :
    let p : Fin 4 → ℕ := ![16, 11, 11, 7]
    let Nstar : Finset (Fin 4) := {0, 1, 3}
    ∃ hm : Nstar.card = 3,
      p ∘ Nstar.orderEmbOfFin hm = ![16, 11, 7] ∧
      Set.ncard ((fun c : ℝ ↦ seqApport (fun k ↦ (p k : ℝ)) c) '' Set.Icc 0 1) = 17 := by
  intro p Nstar
  have hm : Nstar.card = 3 := by decide
  set emb := Nstar.orderEmbOfFin hm
  have hm0 : emb 0 ∈ ({0, 1, 3} : Finset (Fin 4)) := Finset.orderEmbOfFin_mem Nstar hm 0
  have hm1 : emb 1 ∈ ({0, 1, 3} : Finset (Fin 4)) := Finset.orderEmbOfFin_mem Nstar hm 1
  have hm2 : emb 2 ∈ ({0, 1, 3} : Finset (Fin 4)) := Finset.orderEmbOfFin_mem Nstar hm 2
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm0 hm1 hm2
  have hv0 : (emb 0).1 = 0 ∨ (emb 0).1 = 1 ∨ (emb 0).1 = 3 := by
    rcases hm0 with h | h | h <;> simp [h]
  have hv1 : (emb 1).1 = 0 ∨ (emb 1).1 = 1 ∨ (emb 1).1 = 3 := by
    rcases hm1 with h | h | h <;> simp [h]
  have hv2 : (emb 2).1 = 0 ∨ (emb 2).1 = 1 ∨ (emb 2).1 = 3 := by
    rcases hm2 with h | h | h <;> simp [h]
  have hlt01 : (emb 0).1 < (emb 1).1 := emb.strictMono (by decide : (0 : Fin 3) < 1)
  have hlt12 : (emb 1).1 < (emb 2).1 := emb.strictMono (by decide : (1 : Fin 3) < 2)
  have he0 : emb 0 = 0 := Fin.ext (by omega)
  have he1 : emb 1 = 1 := Fin.ext (by omega)
  have he2 : emb 2 = 3 := Fin.ext (by omega)
  have hq_eq : p ∘ emb = ![16, 11, 7] := by
    ext r
    fin_cases r <;> simp [Function.comp_apply, he0, he1, he2, p]
  refine ⟨hm, hq_eq, ?_⟩
  have hp_pos : ∀ i : Fin 4, 0 < p i := fun i ↦ by fin_cases i <;> decide
  have hp_anti : Antitone p := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [p]
  have hinj : Set.InjOn p ↑Nstar := fun i hi j hj hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [p, Nstar]
  have hcover : ∀ i : Fin 4, ∃ j ∈ Nstar, p j = p i := fun i ↦ by
    fin_cases i
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
  have hred :=
    (ncard_seqApport_antitone_eq_distinct_subset hp_pos hp_anti hinj hcover hm).1
  rw [hred, hq_eq, example_count_16_11_7.2.2.2.2]

-- Suppress false-positive `defsWithUnderscore` triggered by the `arxiv_2512_20686` namespace.
attribute [nolint defsWithUnderscore] endpointSet orderedPairs pairModulus endpointUnion

end Papers.arxiv_2512_20686
