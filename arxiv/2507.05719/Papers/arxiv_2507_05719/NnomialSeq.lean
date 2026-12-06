module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bart Jacobs, "Discrete Boltzmann distributions via multisets and their coefficients",
arXiv:2507.05719 (2025), https://arxiv.org/abs/2507.05719. Original paper copyright (c) 2025
Bart Jacobs, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.NatAntidiagonal

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# $N$-nomial Coefficients via Sequences

This module formalizes $N$-nomial coefficients via finite sequences over `Fin N`,
their boundary values, step recurrences, concrete trinomial and quadrinomial examples,
the total-sum and Vandermonde identities, and a recursive computational formulation.

## Main declarations

* `Papers.arxiv_2507_05719.seqSum`: Sum of entries of a sequence `Fin K → Fin N`.
* `Papers.arxiv_2507_05719.seqsWithSum`: `Finset` of sequences in `Fin K → Fin N` with sum `i`.
* `Papers.arxiv_2507_05719.nnomial`: The $N$-nomial coefficient $C_N(K, i)$, defined as the
  cardinality of `seqsWithSum N K i`.
* `Papers.arxiv_2507_05719.nnomial_two_left`: Binary specialization $C_2(K, i) = \binom{K}{i}$.
* `Papers.arxiv_2507_05719.nnomial_succ`: Step recurrence for $C_N(K + 1, i)$.
* `Papers.arxiv_2507_05719.card_seqsWithSum_proj_eq`: Count of sequences with fixed sum and fixed
  coordinate value.
* `Papers.arxiv_2507_05719.sum_nnomial_eq_pow`: Total sum $\sum_{i=0}^{(N-1)K} C_N(K, i) = N^K$.
* `Papers.arxiv_2507_05719.nnomial_add_eq_sum_antidiagonal`,
  `Papers.arxiv_2507_05719.nnomial_add`: Vandermonde convolution identity for $N$-nomial
  coefficients.
* `Papers.arxiv_2507_05719.nnomialRec` and `Papers.arxiv_2507_05719.nnomialRec_eq_nnomial`:
  Recursive algorithm matching the Python `collect` formulation and proof of its correctness.

## Source correspondence

* Definition `NnomialDef`, equation `NnomialSeqEqn`: `Papers.arxiv_2507_05719.nnomial`.
* Boundary identities (Section `NomialSeqSec`): `Papers.arxiv_2507_05719.nnomial_zero_zero`,
  `Papers.arxiv_2507_05719.nnomial_one_left`, `Papers.arxiv_2507_05719.nnomial_two_left`,
  `Papers.arxiv_2507_05719.nnomial_one_mid`.
* Trinomial and quadrinomial examples (Section `NomialSeqSec`):
  `Papers.arxiv_2507_05719.nnomial_three_four_examples`,
  `Papers.arxiv_2507_05719.nnomial_four_three_examples`.
* Lemma `NnomialSeqLem` (`NnomialSeqLemSum`): `Papers.arxiv_2507_05719.sum_nnomial_eq_pow`.
* Lemma `NnomialSeqLem` (`NnomialSeqLemVDM`): `Papers.arxiv_2507_05719.nnomial_add`,
  `Papers.arxiv_2507_05719.nnomial_add_eq_sum_antidiagonal`.
* Remark `NnomialPythonRem`: `Papers.arxiv_2507_05719.nnomialRec`,
  `Papers.arxiv_2507_05719.nnomialRec_eq_nnomial`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_05719

/-! ### Sequences and their sums -/

/-- Sum of the entries of a sequence `v : Fin K → Fin N`. -/
def seqSum {N K : ℕ} (v : Fin K → Fin N) : ℕ :=
  ∑ k : Fin K, (v k).val

/-- Definitional unfolding of `seqSum`. -/
theorem seqSum_def {N K : ℕ} (v : Fin K → Fin N) :
    seqSum v = ∑ k : Fin K, (v k).val := by
  rfl

/-- The sum of an empty sequence is `0`. -/
@[simp]
theorem seqSum_zero_len {N : ℕ} (v : Fin 0 → Fin N) : seqSum v = 0 := by
  simp [seqSum_def]

/-- For `1 ≤ N`, the sum of any sequence `v : Fin K → Fin N` is at most `(N - 1) * K`. -/
theorem seqSum_le {N K : ℕ} (hN : 1 ≤ N) (v : Fin K → Fin N) :
    seqSum v ≤ (N - 1) * K := by
  rw [seqSum_def]
  calc
    ∑ k : Fin K, (v k).val ≤ ∑ _k : Fin K, (N - 1) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk := (v k).isLt
      omega
    _ = (N - 1) * K := by
      simp [mul_comm]

/-- Finite set of sequences `v : Fin K → Fin N` whose entries sum to `i`. -/
def seqsWithSum (N K i : ℕ) : Finset (Fin K → Fin N) :=
  Finset.univ.filter fun v ↦ seqSum v = i

/-- Membership characterization for `seqsWithSum`. -/
@[simp]
theorem mem_seqsWithSum_iff {N K i : ℕ} {v : Fin K → Fin N} :
    v ∈ seqsWithSum N K i ↔ seqSum v = i := by
  simp [seqsWithSum]

/-- For `1 ≤ N` and `(N - 1) * K < i`, no sequence in `Fin K → Fin N` has sum `i`. -/
theorem seqsWithSum_eq_empty_of_gt {N K i : ℕ} (hN : 1 ≤ N) (hi : (N - 1) * K < i) :
    seqsWithSum N K i = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  rw [mem_seqsWithSum_iff] at hv
  have hle := seqSum_le hN v
  omega

/-! ### Definition and basic properties of $N$-nomial coefficients -/

/-- The $N$-nomial coefficient $C_N(K, i)$, defined as the number of sequences
`v : Fin K → Fin N` with entry sum `i`. -/
def nnomial (N K i : ℕ) : ℕ :=
  (seqsWithSum N K i).card

/-- Definitional unfolding of `nnomial`. -/
theorem nnomial_def (N K i : ℕ) :
    nnomial N K i = (Finset.univ.filter fun v : Fin K → Fin N ↦ seqSum v = i).card := by
  rfl

/-- `nnomial N K i` equals the cardinality of `seqsWithSum N K i`. -/
theorem nnomial_eq_card_seqsWithSum (N K i : ℕ) :
    nnomial N K i = (seqsWithSum N K i).card := by
  rfl

/-- For `1 ≤ N` and `(N - 1) * K < i`, the $N$-nomial coefficient vanishes. -/
theorem nnomial_eq_zero_of_gt {N K i : ℕ} (hN : 1 ≤ N) (hi : (N - 1) * K < i) :
    nnomial N K i = 0 := by
  rw [nnomial_eq_card_seqsWithSum, seqsWithSum_eq_empty_of_gt hN hi, Finset.card_empty]

/-- For `1 ≤ N` and `i ≤ (N - 1) * K`, the $N$-nomial coefficient is strictly positive. -/
theorem nnomial_pos {N K i : ℕ} (hN : 1 ≤ N) (hi : i ≤ (N - 1) * K) :
    0 < nnomial N K i := by
  rw [nnomial_eq_card_seqsWithSum, Finset.card_pos]
  induction K generalizing i with
  | zero =>
    simp only [mul_zero, Nat.le_zero] at hi
    subst hi
    exact ⟨Fin.elim0, by simp [mem_seqsWithSum_iff]⟩
  | succ K ih =>
    let d : ℕ := min i (N - 1)
    have hd_lt : d < N := by omega
    have hi' : i - d ≤ (N - 1) * K := by
      have : (N - 1) * (K + 1) = (N - 1) * K + (N - 1) := by ring
      omega
    obtain ⟨v, hv⟩ := ih hi'
    rw [mem_seqsWithSum_iff] at hv
    refine ⟨Fin.cons ⟨d, hd_lt⟩ v, ?_⟩
    rw [mem_seqsWithSum_iff, seqSum_def, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← seqSum_def, hv]
    omega

/-- For `1 ≤ N` and `i ≤ (N - 1) * K`, the set `seqsWithSum N K i` is nonempty. -/
theorem seqsWithSum_nonempty {N K i : ℕ} (hN : 1 ≤ N) (hi : i ≤ (N - 1) * K) :
    (seqsWithSum N K i).Nonempty :=
  Finset.card_pos.mp (by rw [← nnomial_eq_card_seqsWithSum]; exact nnomial_pos hN hi)

/-! ### Boundary values -/

/-- For empty sequences (`K = 0`), `nnomial N 0 i` is `1` if `i = 0` and `0` otherwise. -/
@[simp]
theorem nnomial_zero_mid (N i : ℕ) : nnomial N 0 i = if i = 0 then 1 else 0 := by
  rw [nnomial_def]
  by_cases hi : i = 0
  · subst hi
    simp
  · simp [hi, Ne.symm hi]

/-- For every `N`, `nnomial N 0 0 = 1`. -/
theorem nnomial_zero_zero (N : ℕ) : nnomial N 0 0 = 1 := by
  simp

/-- For every `K`, `nnomial 1 K 0 = 1`. -/
theorem nnomial_one_left (K : ℕ) : nnomial 1 K 0 = 1 := by
  rw [nnomial_def]
  have hfilter :
      (Finset.univ.filter fun v : Fin K → Fin 1 ↦ seqSum v = 0) = Finset.univ := by
    rw [Finset.filter_eq_self]
    intro v _
    have hle := seqSum_le (N := 1) (by omega) v
    omega
  rw [hfilter, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, one_pow]

/-- For `K = 1`, `nnomial N 1 i` is `1` if `i < N` and `0` otherwise. -/
theorem nnomial_one_mid (N i : ℕ) : nnomial N 1 i = if i < N then 1 else 0 := by
  rw [nnomial_def]
  by_cases hi : i < N
  · simp only [hi, ↓reduceIte]
    have hcard :
        (Finset.univ.filter fun v : Fin 1 → Fin N ↦ seqSum v = i) =
          {fun _ ↦ ⟨i, hi⟩} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        seqSum_def, Fin.sum_univ_one]
      constructor
      · intro hv
        funext k
        rw [Fin.eq_zero k]
        exact Fin.ext hv
      · intro hv
        rw [hv]
    rw [hcard, Finset.card_singleton]
  · simp only [hi, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _
    rw [seqSum_def, Fin.sum_univ_one]
    exact ne_of_lt (lt_of_lt_of_le (v 0).isLt (Nat.le_of_not_lt hi))

/-- Binary $N$-nomial coefficients equal binomial coefficients: `nnomial 2 K i = K.choose i`. -/
theorem nnomial_two_left (K i : ℕ) : nnomial 2 K i = K.choose i := by
  have hcard : K.choose i = ((Finset.univ : Finset (Fin K)).powersetCard i).card := by
    simp
  rw [nnomial_def, hcard]
  refine Finset.card_bij (fun (v : Fin K → Fin 2) _ ↦ Finset.univ.filter fun k ↦ v k = 1)
    ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [← hv, seqSum_def]
    have hval : ∀ k : Fin K, (v k).val = if v k = 1 then 1 else 0 := by
      intro k
      rcases v k with ⟨val, hlt⟩
      interval_cases val <;> simp
    simp_rw [hval, Finset.sum_boole, Nat.cast_id]
  · intro v₁ _ v₂ _ h
    funext k
    have hk : v₁ k = 1 ↔ v₂ k = 1 := by
      have := Finset.ext_iff.mp h k
      simpa using this
    rcases h1 : v₁ k with ⟨a, ha⟩
    rcases h2 : v₂ k with ⟨b, hb⟩
    interval_cases a <;> interval_cases b <;> simp_all
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    refine ⟨fun k ↦ if k ∈ s then 1 else 0, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [seqSum_def]
      have hval : ∀ k : Fin K, ((if k ∈ s then (1 : Fin 2) else 0) : Fin 2).val =
          if k ∈ s then 1 else 0 := by
        intro k
        split_ifs <;> rfl
      simp_rw [hval, Finset.sum_boole, Nat.cast_id]
      simpa [Finset.filter_mem_eq_inter] using hs.2
    · ext k
      simp

/-! ### Step recurrences and coordinate projection counts -/

/-- Step recurrence summing over all entries `j : Fin N`. -/
theorem nnomial_succ_fin (N K i : ℕ) :
    nnomial N (K + 1) i = ∑ j : Fin N, if j.val ≤ i then nnomial N K (i - j.val) else 0 := by
  rw [nnomial_eq_card_seqsWithSum]
  have hpart :
      (seqsWithSum N (K + 1) i).card =
        ∑ j : Fin N, ((seqsWithSum N (K + 1) i).filter fun v ↦ v 0 = j).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext v
      simp
    · intro j₁ _ j₂ _ hne
      exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
        simp only [Finset.mem_filter] at hv₁ hv₂
        exact hne (hv₁.2.symm.trans hv₂.2)
  rw [hpart]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j.val ≤ i
  · simp only [hj, ↓reduceIte, nnomial_eq_card_seqsWithSum]
    refine Finset.card_bij (fun v _ ↦ Fin.tail v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, mem_seqsWithSum_iff] at hv
      rw [mem_seqsWithSum_iff, seqSum_def]
      have hsum := hv.1
      rw [seqSum_def, Fin.sum_univ_succ, hv.2] at hsum
      have : ∑ k : Fin K, (Fin.tail v k).val = ∑ k : Fin K, (v k.succ).val := rfl
      rw [this]
      omega
    · intro v₁ hv₁ v₂ hv₂ htail
      simp only [Finset.mem_filter] at hv₁ hv₂
      funext k
      refine Fin.cases ?_ ?_ k
      · exact hv₁.2.trans hv₂.2.symm
      · intro k'
        exact congrFun htail k'
    · intro w hw
      rw [mem_seqsWithSum_iff] at hw
      refine ⟨Fin.cons j w, ?_, by ext k; simp⟩
      simp only [Finset.mem_filter, mem_seqsWithSum_iff, Fin.cons_zero, and_true]
      rw [seqSum_def, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← seqSum_def, hw]
      omega
  · simp only [hj, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv h0
    rw [mem_seqsWithSum_iff, seqSum_def, Fin.sum_univ_succ, h0] at hv
    omega

/-- Step recurrence for `nnomial N (K + 1) i` over `j ∈ Finset.range (min N (i + 1))`. -/
theorem nnomial_succ (N K i : ℕ) :
    nnomial N (K + 1) i = ∑ j ∈ Finset.range (min N (i + 1)), nnomial N K (i - j) := by
  rw [nnomial_succ_fin,
    Fin.sum_univ_eq_sum_range (fun j ↦ if j ≤ i then nnomial N K (i - j) else 0)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
  omega

/-- Number of sequences `v : Fin K → Fin N` with sum `i` and fixed `k`-th coordinate `v k = j`. -/
theorem card_seqsWithSum_proj_eq (N K i : ℕ) (k : Fin K) (j : Fin N) :
    (Finset.univ.filter fun v : Fin K → Fin N ↦ seqSum v = i ∧ v k = j).card =
      if j.val ≤ i then nnomial N (K - 1) (i - j.val) else 0 := by
  cases K with
  | zero => exact Fin.elim0 k
  | succ K =>
    simp only [Nat.add_sub_cancel]
    by_cases hj : j.val ≤ i
    · simp only [hj, ↓reduceIte, nnomial_eq_card_seqsWithSum]
      refine Finset.card_bij (fun v _ ↦ fun m : Fin K ↦ v (k.succAbove m)) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rw [mem_seqsWithSum_iff, seqSum_def]
        have hsum := hv.1
        rw [seqSum_def, Fin.sum_univ_succAbove _ k, hv.2] at hsum
        omega
      · intro v₁ hv₁ v₂ hv₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
        funext m
        by_cases hm : m = k
        · subst hm
          exact hv₁.2.trans hv₂.2.symm
        · obtain ⟨m', rfl⟩ := Fin.exists_succAbove_eq hm
          exact congrFun h m'
      · intro w hw
        rw [mem_seqsWithSum_iff] at hw
        refine ⟨k.insertNth j w, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.insertNth_apply_same, and_true]
          rw [seqSum_def, Fin.sum_univ_succAbove _ k]
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          rw [← seqSum_def, hw]
          omega
        · funext m
          simp
    · simp only [hj, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _ hv
      have hsum := hv.1
      rw [seqSum_def, Fin.sum_univ_succAbove _ k, hv.2] at hsum
      omega

/-! ### Recursive computational formulation -/

/-- Recursive computation of the $N$-nomial coefficient $C_N(K, i)$, mirroring the
`collect(size, level)` recursion by splitting off one entry at a time. -/
@[expose] def nnomialRec (N : ℕ) : ℕ → ℕ → ℕ
  | 0, i => if i = 0 then 1 else 0
  | 1, i => if i < N then 1 else 0
  | K + 2, i => ∑ j ∈ Finset.range (min N (i + 1)), nnomialRec N (K + 1) (i - j)

/-- The recursive computation `nnomialRec N K i` equals `nnomial N K i`. -/
theorem nnomialRec_eq_nnomial (N K i : ℕ) : nnomialRec N K i = nnomial N K i := by
  induction K generalizing i with
  | zero =>
    simp [nnomialRec]
  | succ K ih =>
    cases K with
    | zero =>
      simp [nnomialRec, nnomial_one_mid]
    | succ K =>
      rw [nnomialRec, nnomial_succ]
      exact Finset.sum_congr rfl fun j _ ↦ ih (i - j)

/-! ### Concrete trinomial and quadrinomial examples -/

/-- Selected trinomial coefficients `C_3(4, i)` for `i = 0, 1, 2, 3, 4`. -/
theorem nnomial_three_four_examples :
    nnomial 3 4 0 = 1 ∧ nnomial 3 4 1 = 4 ∧ nnomial 3 4 2 = 10 ∧
      nnomial 3 4 3 = 16 ∧ nnomial 3 4 4 = 19 := by
  simp only [← nnomialRec_eq_nnomial]
  decide

/-- Selected quadrinomial coefficients `C_4(3, i)` for `i = 0, 1, 2, 3, 4`. -/
theorem nnomial_four_three_examples :
    nnomial 4 3 0 = 1 ∧ nnomial 4 3 1 = 3 ∧ nnomial 4 3 2 = 6 ∧
      nnomial 4 3 3 = 10 ∧ nnomial 4 3 4 = 12 := by
  simp only [← nnomialRec_eq_nnomial]
  decide

/-! ### Total sum and Vandermonde identities -/

/-- For `1 ≤ N`, the $N$-nomial coefficients `nnomial N K i` over `0 ≤ i ≤ (N - 1) * K`
sum to `N ^ K`. -/
theorem sum_nnomial_eq_pow {N K : ℕ} (hN : 1 ≤ N) :
    ∑ i ∈ Finset.range ((N - 1) * K + 1), nnomial N K i = N ^ K := by
  simp_rw [nnomial_eq_card_seqsWithSum]
  rw [← Finset.card_biUnion]
  · have hunion :
        (Finset.range ((N - 1) * K + 1)).biUnion (fun i ↦ seqsWithSum N K i) = Finset.univ := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_range, mem_seqsWithSum_iff, Finset.mem_univ,
        iff_true]
      exact ⟨seqSum v, Nat.lt_succ_of_le (seqSum_le hN v), rfl⟩
    rw [hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  · intro i₁ _ i₂ _ hne
    exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
      rw [mem_seqsWithSum_iff] at hv₁ hv₂
      exact hne (hv₁.symm.trans hv₂)

/-- Vandermonde convolution identity over `Finset.antidiagonal i`. -/
theorem nnomial_add_eq_sum_antidiagonal (N K₁ K₂ i : ℕ) :
    nnomial N (K₁ + K₂) i =
      ∑ p ∈ Finset.antidiagonal i, nnomial N K₁ p.1 * nnomial N K₂ p.2 := by
  simp_rw [nnomial_eq_card_seqsWithSum, ← Finset.card_product]
  rw [← Finset.card_biUnion]
  · refine Finset.card_bij
      (fun (v : Fin (K₁ + K₂) → Fin N) _ ↦
        (fun k : Fin K₁ ↦ v (Fin.castAdd K₂ k), fun k : Fin K₂ ↦ v (Fin.natAdd K₁ k)))
      ?_ ?_ ?_
    · intro v hv
      rw [mem_seqsWithSum_iff] at hv
      rw [Finset.mem_biUnion]
      refine ⟨(seqSum fun k : Fin K₁ ↦ v (Fin.castAdd K₂ k),
               seqSum fun k : Fin K₂ ↦ v (Fin.natAdd K₁ k)), ?_, ?_⟩
      · rw [Finset.mem_antidiagonal, ← hv]
        simp only [seqSum_def]
        exact (Fin.sum_univ_add fun k : Fin (K₁ + K₂) ↦ (v k).val).symm
      · simp [mem_seqsWithSum_iff]
    · intro v₁ _ v₂ _ h
      have h1 : ∀ k : Fin K₁, v₁ (Fin.castAdd K₂ k) = v₂ (Fin.castAdd K₂ k) :=
        fun k ↦ congrFun (Prod.mk.inj h).1 k
      have h2 : ∀ k : Fin K₂, v₁ (Fin.natAdd K₁ k) = v₂ (Fin.natAdd K₁ k) :=
        fun k ↦ congrFun (Prod.mk.inj h).2 k
      funext k
      exact Fin.addCases h1 h2 k
    · intro w hw
      rw [Finset.mem_biUnion] at hw
      obtain ⟨p, hp, hwp⟩ := hw
      rw [Finset.mem_antidiagonal] at hp
      rw [Finset.mem_product, mem_seqsWithSum_iff, mem_seqsWithSum_iff] at hwp
      refine ⟨Fin.append w.1 w.2, ?_, ?_⟩
      · rw [mem_seqsWithSum_iff, seqSum_def, Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right]
        rw [← seqSum_def, ← seqSum_def, hwp.1, hwp.2, hp]
      · exact Prod.ext
          (funext fun k ↦ Fin.append_left w.1 w.2 k)
          (funext fun k ↦ Fin.append_right w.1 w.2 k)
  · intro p₁ _ p₂ _ hne
    exact Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      rw [Finset.mem_product, mem_seqsWithSum_iff, mem_seqsWithSum_iff] at hw₁ hw₂
      exact hne (Prod.ext (hw₁.1.symm.trans hw₂.1) (hw₁.2.symm.trans hw₂.2))

/-- Vandermonde convolution identity restricted to the valid index box
`0 ≤ i₁ ≤ (N - 1) * K₁`, `0 ≤ i₂ ≤ (N - 1) * K₂`, `i₁ + i₂ = i`, for `1 ≤ N`
and `i ≤ (N - 1) * (K₁ + K₂)`. -/
theorem nnomial_add {N K₁ K₂ i : ℕ} (hN : 1 ≤ N) (hi : i ≤ (N - 1) * (K₁ + K₂)) :
    nnomial N (K₁ + K₂) i =
      ∑ p ∈ (Finset.range ((N - 1) * K₁ + 1) ×ˢ Finset.range ((N - 1) * K₂ + 1)).filter
          (fun p ↦ p.1 + p.2 = i),
        nnomial N K₁ p.1 * nnomial N K₂ p.2 := by
  rw [nnomial_add_eq_sum_antidiagonal]
  symm
  refine Finset.sum_subset_zero_on_sdiff ?_ ?_ fun _ _ ↦ rfl
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    rw [Finset.mem_antidiagonal]
    exact hp.2
  · intro p hp
    simp only [Finset.mem_sdiff, Finset.mem_antidiagonal, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range] at hp
    have hnot : ¬ (p.1 < (N - 1) * K₁ + 1 ∧ p.2 < (N - 1) * K₂ + 1) :=
      fun h ↦ hp.2 ⟨h, hp.1⟩
    by_cases h1 : (N - 1) * K₁ < p.1
    · rw [nnomial_eq_zero_of_gt hN h1, zero_mul]
    · have h2 : (N - 1) * K₂ < p.2 := by
        have hsum : p.1 + p.2 ≤ (N - 1) * K₁ + (N - 1) * K₂ := by
          rw [hp.1]
          simpa [Nat.mul_add] using hi
        omega
      rw [nnomial_eq_zero_of_gt hN h2, mul_zero]

end Papers.arxiv_2507_05719
