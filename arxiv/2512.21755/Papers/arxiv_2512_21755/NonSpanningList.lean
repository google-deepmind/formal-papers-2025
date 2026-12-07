module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Chandrakar, "On Shellability of
   3-Cut Complexes of Hexagonal Grid Graphs", arXiv:2512.21755 (v2),
   https://arxiv.org/abs/2512.21755. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21755.SpanningFacets

import Mathlib.Tactic.Ring

/-!
# Explicit Coordinate Enumeration of Non-Spanning Pairs in $H_{1 \times m \times n}$

This module formalizes the explicit coordinate slices $C_i$ ($1 \le i \le 2m + 2n + 2mn - 2$) and
the eight-regime coordinate list of non-spanning pairs from Section 4 of Himanshu Chandrakar,
"On Shellability of 3-Cut Complexes of Hexagonal Grid Graphs" (`arXiv:2512.21755v2`), proved under
standard Lean axioms. We establish the exact equivalence between the explicit coordinate list and
the structural family `hexNonSpanPairs`, deduce the empty-slice conditions, count the listed pairs,
and derive the explicit coordinate formulations of the non-spanning and spanning pair lemmas.

## Main declarations

* `Papers.arxiv_2512_21755.hexCandidatePairsCi`: candidate coordinate slice
  $C_i = \{(i, j) \mid j \in [i + 1, 2m + 2n + 2mn - 1]\}$.
* `Papers.arxiv_2512_21755.IsExplicitNonSpanCoordPair`: eight-regime explicit coordinate
  predicate for non-spanning pairs (incorporating the repaired top-row shift $i + m$ for
  $i > 2n + 2mn$).
* `Papers.arxiv_2512_21755.hexListedNonSpanPairsCi`,
  `Papers.arxiv_2512_21755.hexListedNonSpanPairs`: filtered per-slice and global finsets of
  explicitly listed non-spanning coordinate pairs.
* `Papers.arxiv_2512_21755.hexListedNonSpanPairsCi_eq_empty`: characterization of the index
  values $i$ whose slice $C_i$ contains no non-spanning pairs.
* `Papers.arxiv_2512_21755.mem_hexNonSpanPairs_iff_isExplicitNonSpanCoordPair`,
  `Papers.arxiv_2512_21755.mem_hexNonSpanPairs_iff_mem_hexListedNonSpanPairs`: exact equivalence
  between `hexNonSpanPairs` and the explicit coordinate list.
* `Papers.arxiv_2512_21755.card_hexListedNonSpanPairs`,
  `Papers.arxiv_2512_21755.not_isSpanningFacet_of_mem_hexListedNonSpanPairs`,
  `Papers.arxiv_2512_21755.exists_isSpanningFacet_of_notMem_hexListedNonSpanPairs`: exact count
  $\delta_{m,n} = 6mn + 2m + 2n - 4$ and spanning-facet classification on the explicit list.

## Source correspondence

* Section 4 (`arXiv:2512.21755v2`, lines 52–85, explicit slices $C_i$ and empty-$C_i$ remark):
  `hexCandidatePairsCi`, `IsExplicitNonSpanCoordPair`, `hexListedNonSpanPairsCi`,
  `hexListedNonSpanPairs`, `hexListedNonSpanPairsCi_eq_empty`.
* Section 4, Lemma 4.3 and
  Lemma 4.4:
  `mem_hexNonSpanPairs_iff_isExplicitNonSpanCoordPair`,
  `mem_hexNonSpanPairs_iff_mem_hexListedNonSpanPairs`,
  `card_hexListedNonSpanPairs`,
  `not_isSpanningFacet_of_mem_hexListedNonSpanPairs`,
  `exists_isSpanningFacet_of_notMem_hexListedNonSpanPairs`.

## Formalization Notes

* In Section 4 (`arXiv:2512.21755v2`), regime (8) prints $(i, i + m + 1)$ across the entire
  punctured interval, whereas for the top-row range $i > 2n + 2mn$ ($m \ge 2$) the non-spanning
  pair is $(i, i + m)$ (`IsExplicitNonSpanCoordPair`), and Lemma 4.3 prints $6mn + 2m + 2n - 6$ in
  place of $\delta_{m,n} = 6mn + 2m + 2n - 4$ (`card_hexListedNonSpanPairs`); concrete
  counterexamples are established in `Papers.arxiv_2512_21755.SpanningFacets`.
-/

public section

namespace Papers.arxiv_2512_21755

/-! ### Section 1: Candidate Slices $C_i$ and Explicit Non-Spanning Coordinate Regimes -/

/-- Candidate ordered coordinate slice
$C_i = \{(i, j) \mid j \in [i + 1, 2m + 2n + 2mn - 1]\}$. -/
def hexCandidatePairsCi (m n i : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc (i + 1) (hexVertexCount m n - 1)).image (fun j ↦ (i, j))

/-- Explicit formula for `hexCandidatePairsCi`. -/
theorem hexCandidatePairsCi_def (m n i : ℕ) :
    hexCandidatePairsCi m n i =
      (Finset.Icc (i + 1) (hexVertexCount m n - 1)).image (fun j ↦ (i, j)) := by
  rfl

/-- Membership characterization for `hexCandidatePairsCi`. -/
@[simp, grind =]
theorem mem_hexCandidatePairsCi_iff {m n i : ℕ} {p : ℕ × ℕ} :
    p ∈ hexCandidatePairsCi m n i ↔
      p.1 = i ∧ i + 1 ≤ p.2 ∧ p.2 ≤ hexVertexCount m n - 1 := by
  rcases p with ⟨x, y⟩
  simp only [hexCandidatePairsCi, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
  exact ⟨fun ⟨j, hj, hx, hy⟩ ↦ ⟨hx.symm, hy ▸ hj⟩, fun ⟨hx, hy⟩ ↦ ⟨y, hy, hx.symm, rfl⟩⟩

/-- Eight-regime explicit coordinate description of the non-spanning ordered pairs $(i, j)$ in
$[1, 2m + 2n + 2mn - 1]$ for the hexagonal grid graph $H_{1 \times m \times n}$. -/
def IsExplicitNonSpanCoordPair (m n i j : ℕ) : Prop :=
  ((1 ≤ i ∧ i ≤ m - 1) ∧
    (j = i + 1 ∨ j = i + m ∨ j = i + m + 1 ∨ j = i + (m + n + m * n))) ∨
  (i = m ∧ (j = i + m ∨ j = i + m + 1 ∨ j = i + (m + n + m * n))) ∨
  ((∃ k₁ ∈ Finset.Icc 1 (n - 1), k₁ * m + k₁ ≤ i ∧ i ≤ k₁ * m + k₁ + m - 1) ∧
    (j = i + 1 ∨ j = i + m + 1 ∨ j = i + m + 2 ∨ j = i + (m + 1) * n ∨
      j = i + (m + n + m * n) + 1)) ∨
  ((∃ k₂ ∈ Finset.Icc 2 n, i = k₂ * (m + 1) - 1) ∧
    (j = i + (m + 1) ∨ j = i + (m + 1) * n)) ∨
  ((n + m * n + 1 ≤ i ∧ i ≤ m + n + m * n - 1) ∧
    (j = i + 1 ∨ j = i + (m + 1) * n ∨ j = i + (m + n + m * n))) ∨
  (i = (m + 1) * n ∧ (j = i + 1 ∨ j = i + (m + 1) * n)) ∨
  (i = m + n + m * n ∧ j = i + (m + 1) * n) ∨
  ((m + n + m * n + 1 ≤ i ∧ i ≤ 2 * m + 2 * n + 2 * m * n - m - 1 ∧
      i ≠ 2 * n + 2 * m * n ∧
      ¬ (∃ t ∈ Finset.Icc 1 (n - 1), i = (m + n + m * n) + t * (m + 1))) ∧
    (if i < 2 * n + 2 * m * n then j = i + m + 1 else j = i + m))

/-- Explicit unfolding equivalence for `IsExplicitNonSpanCoordPair`. -/
theorem isExplicitNonSpanCoordPair_iff {m n i j : ℕ} :
    IsExplicitNonSpanCoordPair m n i j ↔
      ((1 ≤ i ∧ i ≤ m - 1) ∧
        (j = i + 1 ∨ j = i + m ∨ j = i + m + 1 ∨ j = i + (m + n + m * n))) ∨
      (i = m ∧ (j = i + m ∨ j = i + m + 1 ∨ j = i + (m + n + m * n))) ∨
      ((∃ k₁ ∈ Finset.Icc 1 (n - 1), k₁ * m + k₁ ≤ i ∧ i ≤ k₁ * m + k₁ + m - 1) ∧
        (j = i + 1 ∨ j = i + m + 1 ∨ j = i + m + 2 ∨ j = i + (m + 1) * n ∨
          j = i + (m + n + m * n) + 1)) ∨
      ((∃ k₂ ∈ Finset.Icc 2 n, i = k₂ * (m + 1) - 1) ∧
        (j = i + (m + 1) ∨ j = i + (m + 1) * n)) ∨
      ((n + m * n + 1 ≤ i ∧ i ≤ m + n + m * n - 1) ∧
        (j = i + 1 ∨ j = i + (m + 1) * n ∨ j = i + (m + n + m * n))) ∨
      (i = (m + 1) * n ∧ (j = i + 1 ∨ j = i + (m + 1) * n)) ∨
      (i = m + n + m * n ∧ j = i + (m + 1) * n) ∨
      ((m + n + m * n + 1 ≤ i ∧ i ≤ 2 * m + 2 * n + 2 * m * n - m - 1 ∧
          i ≠ 2 * n + 2 * m * n ∧
          ¬ (∃ t ∈ Finset.Icc 1 (n - 1), i = (m + n + m * n) + t * (m + 1))) ∧
        (if i < 2 * n + 2 * m * n then j = i + m + 1 else j = i + m)) := by
  rfl

/-- Decidable instance for `IsExplicitNonSpanCoordPair`. -/
instance instDecidableIsExplicitNonSpanCoordPair (m n i j : ℕ) :
    Decidable (IsExplicitNonSpanCoordPair m n i j) :=
  decidable_of_iff _ isExplicitNonSpanCoordPair_iff.symm

/-- Listed non-spanning coordinate pairs inside the $i$-th candidate slice $C_i$. -/
def hexListedNonSpanPairsCi (m n i : ℕ) : Finset (ℕ × ℕ) :=
  (hexCandidatePairsCi m n i).filter (fun p ↦ IsExplicitNonSpanCoordPair m n p.1 p.2)

/-- Explicit formula for `hexListedNonSpanPairsCi`. -/
theorem hexListedNonSpanPairsCi_def (m n i : ℕ) :
    hexListedNonSpanPairsCi m n i =
      (hexCandidatePairsCi m n i).filter (fun p ↦ IsExplicitNonSpanCoordPair m n p.1 p.2) := by
  rfl

/-- Membership characterization for `hexListedNonSpanPairsCi`. -/
@[simp, grind =]
theorem mem_hexListedNonSpanPairsCi_iff {m n i : ℕ} {p : ℕ × ℕ} :
    p ∈ hexListedNonSpanPairsCi m n i ↔
      (p.1 = i ∧ i + 1 ≤ p.2 ∧ p.2 ≤ hexVertexCount m n - 1) ∧
        IsExplicitNonSpanCoordPair m n p.1 p.2 := by
  rw [hexListedNonSpanPairsCi, Finset.mem_filter, mem_hexCandidatePairsCi_iff]

/-- Full explicitly listed finset of non-spanning coordinate pairs across all slices
$C_1, \dots, C_{2m + 2n + 2mn - 2}$. -/
def hexListedNonSpanPairs (m n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (hexVertexCount m n - 2)).biUnion (hexListedNonSpanPairsCi m n)

/-- Explicit formula for `hexListedNonSpanPairs`. -/
theorem hexListedNonSpanPairs_def (m n : ℕ) :
    hexListedNonSpanPairs m n =
      (Finset.Icc 1 (hexVertexCount m n - 2)).biUnion (hexListedNonSpanPairsCi m n) := by
  rfl

/-- Membership characterization for `hexListedNonSpanPairs`. -/
@[simp, grind =]
theorem mem_hexListedNonSpanPairs_iff {m n : ℕ} {p : ℕ × ℕ} :
    p ∈ hexListedNonSpanPairs m n ↔
      (1 ≤ p.1 ∧ p.1 ≤ hexVertexCount m n - 2) ∧
        (p.1 + 1 ≤ p.2 ∧ p.2 ≤ hexVertexCount m n - 1) ∧
        IsExplicitNonSpanCoordPair m n p.1 p.2 := by
  rw [hexListedNonSpanPairs, Finset.mem_biUnion]
  simp only [Finset.mem_Icc, mem_hexListedNonSpanPairsCi_iff]
  exact ⟨fun ⟨i, hi, ⟨hpi, hp2⟩, hexp⟩ ↦ ⟨hpi ▸ hi, hpi ▸ hp2, hexp⟩,
    fun ⟨hp1, hp2, hexp⟩ ↦ ⟨p.1, hp1, ⟨rfl, hp2⟩, hexp⟩⟩

/-! ### Section 2: Quantifier Elimination, Empty Slices $C_i$, and Coordinate Bounds -/

private lemma hexGrid_mul_identities {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    n * m = m * n ∧ (m + 1) * n = n + m * n ∧ 2 * m * n = 2 * (m * n) ∧
      m ≤ m * n ∧ n ≤ m * n :=
  ⟨Nat.mul_comm n m, by ring, Nat.mul_assoc 2 m n,
    Nat.le_mul_of_pos_right m hn, Nat.le_mul_of_pos_left n hm⟩

private lemma mem_hexE4Indices_iff_regime3 {m n i : ℕ} :
    i ∈ hexE4Indices m n ↔
      ∃ k₁ ∈ Finset.Icc 1 (n - 1), k₁ * m + k₁ ≤ i ∧ i ≤ k₁ * m + k₁ + m - 1 := by
  rw [mem_hexE4Indices_iff_exists_block]
  refine exists_congr fun k₁ ↦ and_congr_right fun _ ↦ ?_
  rw [show k₁ * (m + 1) = k₁ * m + k₁ by ring]

private lemma exists_regime4_iff {m n i : ℕ} (hm : 1 ≤ m) :
    (∃ k₂ ∈ Finset.Icc 2 n, i = k₂ * (m + 1) - 1) ↔
      (m + 1 ≤ i ∧ i ≤ (m + 1) * n - 1) ∧ i ∉ hexE4Indices m n := by
  have hnm : n * m = m * n := Nat.mul_comm n m
  have hmn1 : (m + 1) * n = n + m * n := by ring
  constructor
  · rintro ⟨k₂, hk₂, rfl⟩
    rw [Finset.mem_Icc] at hk₂
    have hlo : 2 * (m + 1) ≤ k₂ * (m + 1) := Nat.mul_le_mul_right (m + 1) hk₂.1
    have hhi : k₂ * (m + 1) ≤ (m + 1) * n :=
      Nat.mul_comm (m + 1) n ▸ Nat.mul_le_mul_right (m + 1) hk₂.2
    refine ⟨⟨by omega, by omega⟩, fun he4 ↦ ?_⟩
    rw [mem_hexE4Indices_iff] at he4
    by_cases hkn : k₂ = n
    · subst hkn; have := Nat.mul_comm k₂ (m + 1); omega
    · exact he4.2 k₂ hk₂.1 (by omega) rfl
  · rintro ⟨⟨hlo, hhi⟩, hne4⟩
    by_cases htop : i = (m + 1) * n - 1
    · have hn2 : 2 ≤ n := by
        by_contra hlt
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : n ≤ 1) with rfl | rfl <;>
          simp at * <;> omega
      exact ⟨n, Finset.mem_Icc.mpr ⟨hn2, le_rfl⟩, by rw [htop, Nat.mul_comm n (m + 1)]⟩
    · rw [mem_hexE4Indices_iff] at hne4
      have hnot_all : ¬ ∀ k, 2 ≤ k → k ≤ n - 1 → i ≠ k * (m + 1) - 1 := fun hall ↦
        hne4 ⟨⟨hlo, by omega⟩, hall⟩
      push Not at hnot_all
      rcases hnot_all with ⟨k₂, hk2, hkn1, hi_eq⟩
      exact ⟨k₂, Finset.mem_Icc.mpr ⟨hk2, by omega⟩, hi_eq⟩

private lemma regime8_iff {m n i j : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((m + n + m * n + 1 ≤ i ∧ i ≤ 2 * m + 2 * n + 2 * m * n - m - 1 ∧
        i ≠ 2 * n + 2 * m * n ∧
        ¬ (∃ t ∈ Finset.Icc 1 (n - 1), i = (m + n + m * n) + t * (m + 1))) ∧
      (if i < 2 * n + 2 * m * n then j = i + m + 1 else j = i + m)) ↔
      (n + n * m ≤ i ∧ i - (n + n * m) ∈ hexE4Indices m n ∧ j = i + m + 1) ∨
      (2 * n + 2 * m * n + 1 ≤ i ∧ i ≤ m + 2 * n + 2 * m * n - 1 ∧ j = i + m) := by
  obtain ⟨hnm, _, h2mn, hm_le_mn, hn_le_mn⟩ := hexGrid_mul_identities hm hn
  constructor
  · rintro ⟨⟨hlo, hhi, hne_mid, hno_t⟩, hj⟩
    split_ifs at hj with hlt
    · left
      have hn2 : 2 ≤ n := by
        by_contra h1
        have hn_eq : n = 1 := by omega
        subst hn_eq; simp only [Nat.mul_one] at hlo hlt; omega
      have hne_last : i ≠ 2 * n + 2 * m * n - 1 := fun heq ↦ hno_t ⟨n - 1,
        Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by
          have hexp : (n - 1) * (m + 1) + (m + 1) = n + m * n := by
            rw [← Nat.succ_mul, show Nat.succ (n - 1) = n by omega]; ring
          omega⟩
      refine ⟨by omega, mem_hexE4Indices_iff.mpr ⟨⟨by omega, by omega⟩, fun k hk2 hkn1 huk ↦ ?_⟩,
        hj⟩
      refine hno_t ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      have hexp : (k - 1) * (m + 1) + (m + 1) = k * (m + 1) := by
        rw [← Nat.succ_mul, show Nat.succ (k - 1) = k by omega]
      have := Nat.mul_le_mul hk2 (by omega : 2 ≤ m + 1)
      omega
    · exact Or.inr ⟨by omega, by omega, hj⟩
  · rintro (⟨hlo_u, he4, rfl⟩ | ⟨hlo, hhi, rfl⟩)
    · obtain ⟨_, hn2, hu_lo, hu_hi⟩ := bounds_of_mem_hexE4Indices he4
      have hlt : i < 2 * n + 2 * m * n := by omega
      refine ⟨⟨by omega, by omega, by omega, ?_⟩, by simp [hlt]⟩
      rintro ⟨t, ht, rfl⟩
      rw [Finset.mem_Icc] at ht
      by_cases htn : t = n - 1
      · subst htn
        have hexp : (n - 1) * (m + 1) + (m + 1) = n + m * n := by
          rw [← Nat.succ_mul, show Nat.succ (n - 1) = n by omega]; ring
        omega
      · refine (mem_hexE4Indices_iff.mp he4).2 (t + 1) (by omega) (by omega) ?_
        have hexp : (t + 1) * (m + 1) = t * (m + 1) + m + 1 := by ring
        omega
    · have hnot_lt : ¬ i < 2 * n + 2 * m * n := by omega
      refine ⟨⟨by omega, by omega, by omega, ?_⟩, by simp [hnot_lt]⟩
      rintro ⟨t, ht, rfl⟩
      rw [Finset.mem_Icc] at ht
      have htle : t * (m + 1) ≤ (n - 1) * (m + 1) := Nat.mul_le_mul_right (m + 1) ht.2
      have hexp : (n - 1) * (m + 1) + (m + 1) = n + m * n := by
        rw [← Nat.succ_mul, show Nat.succ (n - 1) = n by omega]; ring
      omega

/-- Every pair $(i, j)$ satisfying `IsExplicitNonSpanCoordPair m n i j` for $m, n \ge 1$ lies in
$1 \le i \le 2m + 2n + 2mn - 2$ and $i + 1 \le j \le 2m + 2n + 2mn - 1$. -/
theorem bounds_of_isExplicitNonSpanCoordPair {m n i j : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (h : IsExplicitNonSpanCoordPair m n i j) :
    (1 ≤ i ∧ i ≤ hexVertexCount m n - 2) ∧ i + 1 ≤ j ∧ j ≤ hexVertexCount m n - 1 := by
  rw [hexVertexCount_def]
  obtain ⟨hnm, hmn1, h2mn, hm_le_mn, hn_le_mn⟩ := hexGrid_mul_identities hm hn
  rcases isExplicitNonSpanCoordPair_iff.mp h with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · rcases h1 with ⟨⟨_, _⟩, rfl | rfl | rfl | rfl⟩ <;> omega
  · rcases h2 with ⟨rfl, rfl | rfl | rfl⟩ <;> omega
  · rcases h3 with ⟨hk, rfl | rfl | rfl | rfl | rfl⟩ <;>
      have := bounds_of_mem_hexE4Indices (mem_hexE4Indices_iff_regime3.mpr hk) <;> omega
  · rcases h4 with ⟨hk, rfl | rfl⟩ <;> have := (exists_regime4_iff hm).mp hk <;> omega
  · rcases h5 with ⟨⟨_, _⟩, rfl | rfl | rfl⟩ <;> omega
  · rcases h6 with ⟨rfl, rfl | rfl⟩ <;> omega
  · rcases h7 with ⟨rfl, rfl⟩; omega
  · rcases (regime8_iff hm hn).mp h8 with ⟨_, he4, rfl⟩ | ⟨_, _, rfl⟩
    · have := bounds_of_mem_hexE4Indices he4; omega
    · omega

/-- For $m, n \ge 1$, membership in `hexListedNonSpanPairs m n` is equivalent to
`IsExplicitNonSpanCoordPair m n p.1 p.2`. -/
theorem mem_hexListedNonSpanPairs_iff_isExplicitNonSpanCoordPair {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) {p : ℕ × ℕ} :
    p ∈ hexListedNonSpanPairs m n ↔ IsExplicitNonSpanCoordPair m n p.1 p.2 := by
  rw [mem_hexListedNonSpanPairs_iff]
  refine ⟨fun h ↦ h.2.2, fun hexp ↦ ?_⟩
  obtain ⟨hp1, hp2⟩ := bounds_of_isExplicitNonSpanCoordPair hm hn hexp
  exact ⟨hp1, hp2, hexp⟩

/-- For $m, n \ge 1$, the slice `hexListedNonSpanPairsCi m n i` is empty whenever
$i = 2n + 2mn$, $i = (m + n + mn) + t(m + 1)$ for some $t \in [1, n]$, or $m + 2n + 2mn \le i$. -/
theorem hexListedNonSpanPairsCi_eq_empty {m n i : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hi : i = 2 * n + 2 * m * n ∨
      (∃ t ∈ Finset.Icc 1 n, i = (m + n + m * n) + t * (m + 1)) ∨
      m + 2 * n + 2 * m * n ≤ i) :
    hexListedNonSpanPairsCi m n i = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rcases mem_hexListedNonSpanPairsCi_iff.mp hp with ⟨⟨hpi, _⟩, hexp⟩
  subst hpi
  obtain ⟨hnm, hmn1, h2mn, hm_le_mn, hn_le_mn⟩ := hexGrid_mul_identities hm hn
  have hi_gt_H : m + n + m * n < p.1 := by
    rcases hi with heq | ⟨t, ht, heq⟩ | hge <;> try omega
    rw [Finset.mem_Icc] at ht
    have : 1 * 2 ≤ t * (m + 1) := Nat.mul_le_mul ht.1 (by omega)
    omega
  rcases isExplicitNonSpanCoordPair_iff.mp hexp with
    ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | h8 <;> try omega
  · have := bounds_of_mem_hexE4Indices (mem_hexE4Indices_iff_regime3.mpr hk); omega
  · have := (exists_regime4_iff hm).mp hk; omega
  · rcases h8 with ⟨⟨_, hhi8, hne_mid, hno_t⟩, _⟩
    rcases hi with heq | ⟨t, ht, heq⟩ | hge
    · exact hne_mid heq
    · rw [Finset.mem_Icc] at ht
      by_cases htn : t = n
      · rw [htn] at heq; have : n * (m + 1) = n + m * n := by ring
        omega
      · exact hno_t ⟨t, Finset.mem_Icc.mpr ⟨ht.1, by omega⟩, heq⟩
    · omega

/-! ### Section 3: Exact Bridge Between `hexNonSpanPairs` and `IsExplicitNonSpanCoordPair` -/

private lemma mem_hexNonSpanPairs_iff_or {m n : ℕ} {P : Finset (HexVertex m n)} :
    P ∈ hexNonSpanPairs m n ↔
      P ∈ hexNonSpanPairsV1 m n ∨ P ∈ hexNonSpanPairsCross m n ∨
        P ∈ hexNonSpanPairsV2 m n := by
  rw [← or_assoc, ← Finset.mem_union, ← Finset.mem_union]; rfl

private lemma notMem_hexNonSpanPairsV1_of_mem_hexV2 {m n : ℕ} {P : Finset (HexVertex m n)}
    {v : HexVertex m n} (hvP : v ∈ P) (hv2 : v ∈ hexV2 m n) :
    P ∉ hexNonSpanPairsV1 m n := fun h ↦ by
  obtain ⟨w, hw2, hpow⟩ := Finset.mem_biUnion.mp h
  exact Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n)
    (neighborFinset_subset_hexV1 hw2 ((Finset.mem_powersetCard.mp hpow).1 hvP)) hv2

private lemma notMem_hexNonSpanPairsV2_of_mem_hexV1 {m n : ℕ} {P : Finset (HexVertex m n)}
    {v : HexVertex m n} (hvP : v ∈ P) (hv1 : v ∈ hexV1 m n) :
    P ∉ hexNonSpanPairsV2 m n := fun h ↦ by
  obtain ⟨u, hu_f, hP_f⟩ := Finset.mem_biUnion.mp h
  obtain ⟨hsub, _⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP_f).1
  exact Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hv1
    (neighborFinset_subset_hexV2 (Finset.mem_filter.mp hu_f).1 (hsub hvP))

private lemma hexNonSpanPairs_case_v1 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {a b : HexVertex m n} (hab : a < b) (hb1 : b ∈ hexV1 m n) :
    ({a, b} : Finset (HexVertex m n)) ∈ hexNonSpanPairs m n ↔
      IsExplicitNonSpanCoordPair m n a.1 b.1 := by
  have ha1 : a ∈ hexV1 m n := by rw [mem_hexV1_iff] at hb1 ⊢; have : a.1 < b.1 := hab; omega
  have hnot_cross : ({a, b} : Finset (HexVertex m n)) ∉ hexNonSpanPairsCross m n := fun hc ↦ by
    obtain ⟨x, hx1, hy_img⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨y, hy_f, heq⟩ := Finset.mem_image.mp hy_img
    have hy2 : y ∈ hexV2 m n := neighborFinset_subset_hexV2 hx1 (Finset.mem_filter.mp hy_f).1
    rcases Finset.mem_insert.mp (heq ▸ by simp : y ∈ ({a, b} : Finset _)) with rfl | hyb
    · exact Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) ha1 hy2
    · exact Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hb1
        (Finset.mem_singleton.mp hyb ▸ hy2)
  have hnot_v2 := notMem_hexNonSpanPairsV2_of_mem_hexV1 (P := {a, b}) (by simp) ha1
  have hv1_iff : ({a, b} : Finset (HexVertex m n)) ∈ hexNonSpanPairs m n ↔
      ∃ w₀ : ℕ, hexDirAdj m n a.1 w₀ ∧ hexDirAdj m n b.1 w₀ := by
    rw [mem_hexNonSpanPairs_iff_or]
    simp only [hnot_cross, hnot_v2, or_false]
    refine ⟨fun hv1 ↦ ?_, fun ⟨w₀, haw, hbw⟩ ↦ Finset.mem_biUnion.mpr ?_⟩
    · obtain ⟨w, hw2, hpow⟩ := Finset.mem_biUnion.mp hv1
      obtain ⟨hsub, _⟩ := Finset.mem_powersetCard.mp hpow
      exact ⟨w.1, (adj_iff_hexDirAdj_of_mem ha1 hw2).mp
          ((SimpleGraph.mem_neighborFinset _ _ _).mp (hsub (by simp))).symm,
        (adj_iff_hexDirAdj_of_mem hb1 hw2).mp
          ((SimpleGraph.mem_neighborFinset _ _ _).mp (hsub (by simp))).symm⟩
    · have hbd := bounds_of_hexDirAdj haw
      let w : HexVertex m n := mkHexVertex w₀ (by omega) hbd.2.2.2
      have hw2 : w ∈ hexV2 m n := mem_hexV2_iff.mpr hbd.2.2.1
      refine ⟨w, hw2, Finset.mem_powersetCard.mpr ⟨fun v hv ↦ ?_, Finset.card_pair hab.ne⟩⟩
      rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_insert.mp hv with rfl | hvb
      · exact ((adj_iff_hexDirAdj_of_mem ha1 hw2).mpr haw).symm
      · exact Finset.mem_singleton.mp hvb ▸ ((adj_iff_hexDirAdj_of_mem hb1 hw2).mpr hbw).symm
  rw [hv1_iff]
  have ha_lo : 1 ≤ a.1 := one_le_val a
  have hb_hi : b.1 ≤ m + n + m * n := by
    have := mem_hexV1_iff.mp hb1; rwa [hexHalfCount_def] at this
  have hab_lt : a.1 < b.1 := hab
  obtain ⟨hnm, hmn1, _, hm_le_mn, hn_le_mn⟩ := hexGrid_mul_identities hm hn
  have hdir_iff : (∃ w₀ : ℕ, hexDirAdj m n a.1 w₀ ∧ hexDirAdj m n b.1 w₀) ↔
      (((1 ≤ a.1 ∧ a.1 ≤ m - 1) ∨ a.1 ∈ hexE4Indices m n ∨
          ((m + 1) * n ≤ a.1 ∧ a.1 ≤ m + n + m * n - 1)) ∧ b.1 = a.1 + 1) ∨
      ((1 ≤ a.1 ∧ a.1 ≤ m) ∧ b.1 = a.1 + m) ∨
      ((1 ≤ a.1 ∧ a.1 ≤ (m + 1) * n - 1) ∧ b.1 = a.1 + m + 1) ∨
      (a.1 ∈ hexE4Indices m n ∧ b.1 = a.1 + m + 2) := by
    constructor
    · rintro ⟨w₀, ⟨ha_e, rfl⟩ | ⟨ha_e, rfl⟩ | ⟨ha_e, rfl⟩ | ⟨ha_e, rfl⟩, hb_d⟩
      · rw [mem_hexE1Indices_iff] at ha_e
        rcases hb_d with ⟨_, _⟩ | ⟨hb_e, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
        · omega
        · rw [mem_hexE2Indices_iff] at hb_e; omega
        · omega
        · omega
      · rcases hb_d with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · rw [mem_hexE3Indices_iff] at ha_e
        rcases hb_d with ⟨hb_e, _⟩ | ⟨hb_e, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
        · rw [mem_hexE1Indices_iff] at hb_e; omega
        · rw [mem_hexE2Indices_iff] at hb_e; omega
        · omega
        · omega
      · have := bounds_of_mem_hexE4Indices ha_e
        rcases hb_d with ⟨hb_e, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
        · rw [mem_hexE1Indices_iff] at hb_e; omega
        · exact Or.inr (Or.inr (Or.inr ⟨ha_e, by omega⟩))
        · exact Or.inl ⟨Or.inr (Or.inl ha_e), by omega⟩
        · omega
    · rintro (⟨⟨_, _⟩ | he4 | ⟨_, _⟩, heq⟩ | ⟨⟨_, _⟩, heq⟩ | ⟨⟨_, _⟩, heq⟩ | ⟨he4, heq⟩)
      · exact ⟨a.1 + (m + n + m * n + 1),
          Or.inr (Or.inr (Or.inl ⟨mem_hexE3Indices_iff.mpr ⟨by omega, by omega⟩, rfl⟩)),
          Or.inl ⟨mem_hexE1Indices_iff.mpr (Or.inl ⟨by omega, by omega⟩), by omega⟩⟩
      · have := bounds_of_mem_hexE4Indices he4
        exact ⟨a.1 + (m + n + m * n + 2), Or.inr (Or.inr (Or.inr ⟨he4, rfl⟩)),
          Or.inr (Or.inr (Or.inl ⟨mem_hexE3Indices_iff.mpr ⟨by omega, by omega⟩, by omega⟩))⟩
      · exact ⟨a.1 + (m + n + m * n + 1),
          Or.inr (Or.inr (Or.inl ⟨mem_hexE3Indices_iff.mpr ⟨by omega, by omega⟩, rfl⟩)),
          Or.inl ⟨mem_hexE1Indices_iff.mpr (Or.inr ⟨by omega, by omega⟩), by omega⟩⟩
      · exact ⟨a.1 + (m + n + m * n),
          Or.inl ⟨mem_hexE1Indices_iff.mpr (Or.inl ⟨by omega, by omega⟩), rfl⟩,
          Or.inr (Or.inl ⟨mem_hexE2Indices_iff.mpr ⟨by omega, by omega⟩, by omega⟩)⟩
      · exact ⟨a.1 + (m + n + m * n + 1),
          Or.inr (Or.inr (Or.inl ⟨mem_hexE3Indices_iff.mpr ⟨by omega, by omega⟩, rfl⟩)),
          Or.inr (Or.inl ⟨mem_hexE2Indices_iff.mpr ⟨by omega, by omega⟩, by omega⟩)⟩
      · have := bounds_of_mem_hexE4Indices he4
        exact ⟨a.1 + (m + n + m * n + 2), Or.inr (Or.inr (Or.inr ⟨he4, rfl⟩)),
          Or.inr (Or.inl ⟨mem_hexE2Indices_iff.mpr ⟨by omega, by omega⟩, by omega⟩)⟩
  rw [hdir_iff, isExplicitNonSpanCoordPair_iff, ← mem_hexE4Indices_iff_regime3,
    exists_regime4_iff hm]
  constructor
  · rintro (⟨⟨_, _⟩ | he4 | ⟨_, _⟩, heq⟩ | ⟨⟨_, _⟩, heq⟩ | ⟨⟨_, hle_mn⟩, heq⟩ | ⟨he4, heq⟩)
    · exact Or.inl ⟨⟨by omega, by omega⟩, Or.inl heq⟩
    · exact Or.inr (Or.inr (Or.inl ⟨he4, Or.inl heq⟩))
    · by_cases heq_mn : a.1 = (m + 1) * n
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨heq_mn, Or.inl heq⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, Or.inl heq⟩))))
    · by_cases heq_m : a.1 = m
      · exact Or.inr (Or.inl ⟨heq_m, Or.inl heq⟩)
      · exact Or.inl ⟨⟨by omega, by omega⟩, Or.inr (Or.inl heq)⟩
    · by_cases hle_m1 : a.1 ≤ m - 1
      · exact Or.inl ⟨⟨ha_lo, hle_m1⟩, Or.inr (Or.inr (Or.inl heq))⟩
      · by_cases heq_m : a.1 = m
        · exact Or.inr (Or.inl ⟨heq_m, Or.inr (Or.inl heq)⟩)
        · by_cases he4 : a.1 ∈ hexE4Indices m n
          · exact Or.inr (Or.inr (Or.inl ⟨he4, Or.inr (Or.inl heq)⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨⟨by omega, hle_mn⟩, he4⟩, Or.inl (by omega)⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨he4, Or.inr (Or.inr (Or.inl heq))⟩))
  · rintro (h1 | h2 | ⟨he4, hj3⟩ | ⟨⟨⟨_, _⟩, _⟩, hj4⟩ | h5 | h6 | h7 | h8) <;> try omega
    have := bounds_of_mem_hexE4Indices he4
    rcases hj3 with heq | heq | heq | heq | heq <;> try omega
    · exact Or.inl ⟨Or.inr (Or.inl he4), heq⟩
    · exact Or.inr (Or.inr (Or.inr ⟨he4, heq⟩))

private lemma hexNonSpanPairs_case_cross {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {a b : HexVertex m n} (ha1 : a ∈ hexV1 m n) (hb2 : b ∈ hexV2 m n) :
    ({a, b} : Finset (HexVertex m n)) ∈ hexNonSpanPairs m n ↔
      IsExplicitNonSpanCoordPair m n a.1 b.1 := by
  have hnot_v1 := notMem_hexNonSpanPairsV1_of_mem_hexV2 (P := {a, b}) (by simp) hb2
  have hnot_v2 := notMem_hexNonSpanPairsV2_of_mem_hexV1 (P := {a, b}) (by simp) ha1
  have hcross_iff : ({a, b} : Finset (HexVertex m n)) ∈ hexNonSpanPairs m n ↔
      hexDirAdj m n a.1 b.1 ∧ ∃ w₀ : ℕ, hexDirAdj m n a.1 w₀ ∧ b.1 < w₀ := by
    rw [mem_hexNonSpanPairs_iff_or]
    simp only [hnot_v1, hnot_v2, false_or, or_false]
    refine ⟨fun hc ↦ ?_, fun ⟨hab_d, w₀, haw_d, hbw_lt⟩ ↦ Finset.mem_biUnion.mpr ?_⟩
    · obtain ⟨x, hx1, hy_img⟩ := Finset.mem_biUnion.mp hc
      obtain ⟨y, hy_f, heq⟩ := Finset.mem_image.mp hy_img
      rcases Finset.mem_filter.mp hy_f with ⟨hy_N, w, hw_N, hyw⟩
      have hy2 : y ∈ hexV2 m n := neighborFinset_subset_hexV2 hx1 hy_N
      have hxa : x = a := by
        rcases Finset.mem_insert.mp (heq ▸ by simp : x ∈ ({a, b} : Finset _)) with rfl | hxb
        · rfl
        · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hx1
            (Finset.mem_singleton.mp hxb ▸ hb2))
      have hyb : y = b := by
        rcases Finset.mem_insert.mp (heq ▸ by simp : y ∈ ({a, b} : Finset _)) with rfl | hyb
        · exact False.elim (Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) ha1 hy2)
        · exact Finset.mem_singleton.mp hyb
      subst hxa hyb
      exact ⟨(adj_iff_hexDirAdj_of_mem hx1 hy2).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hy_N),
        w.1, (adj_iff_hexDirAdj_of_mem hx1 (neighborFinset_subset_hexV2 hx1 hw_N)).mp
          ((SimpleGraph.mem_neighborFinset _ _ _).mp hw_N), hyw⟩
    · have hbd := bounds_of_hexDirAdj haw_d
      let w : HexVertex m n := mkHexVertex w₀ (by omega) hbd.2.2.2
      exact ⟨a, ha1, Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr
        ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ((adj_iff_hexDirAdj_of_mem ha1 hb2).mpr hab_d),
          w, (SimpleGraph.mem_neighborFinset _ _ _).mpr
            ((adj_iff_hexDirAdj_of_mem ha1 (mem_hexV2_iff.mpr hbd.2.2.1)).mpr haw_d),
          hbw_lt⟩, rfl⟩⟩
  rw [hcross_iff]
  have ha_lo : 1 ≤ a.1 := one_le_val a
  have ha_hi : a.1 ≤ m + n + m * n := by
    have := mem_hexV1_iff.mp ha1; rwa [hexHalfCount_def] at this
  have hb_lo : m + n + m * n + 1 ≤ b.1 := by
    have := mem_hexV2_iff.mp hb2; rwa [hexHalfCount_def] at this
  obtain ⟨hnm, hmn1, _, hm_le_mn, hn_le_mn⟩ := hexGrid_mul_identities hm hn
  have hdir_iff : (hexDirAdj m n a.1 b.1 ∧ ∃ w₀ : ℕ, hexDirAdj m n a.1 w₀ ∧ b.1 < w₀) ↔
      (((1 ≤ a.1 ∧ a.1 ≤ m) ∨ (n + m * n + 1 ≤ a.1 ∧ a.1 ≤ m + n + m * n - 1)) ∧
        b.1 = a.1 + (m + n + m * n)) ∨
      ((m + 1 ≤ a.1 ∧ a.1 ≤ m + n + m * n) ∧ b.1 = a.1 + (m + 1) * n) ∨
      (a.1 ∈ hexE4Indices m n ∧ b.1 = a.1 + (m + n + m * n) + 1) := by
    constructor
    · rintro ⟨⟨ha_e, heq⟩ | ⟨ha_e, heq⟩ | ⟨ha_e, heq⟩ | ⟨ha_e, heq⟩, w₀, haw_d, hlt⟩
      · rw [mem_hexE1Indices_iff] at ha_e
        rcases haw_d with ⟨_, _⟩ | ⟨_, _⟩ | ⟨hw_e, _⟩ | ⟨hw_e, _⟩ <;> try omega
        · rw [mem_hexE3Indices_iff] at hw_e; omega
        · have := bounds_of_mem_hexE4Indices hw_e; omega
      · rw [mem_hexE2Indices_iff] at ha_e
        exact Or.inr (Or.inl ⟨⟨ha_e.1, by omega⟩, by omega⟩)
      · rcases haw_d with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨hw_e, _⟩ <;> try omega
        exact Or.inr (Or.inr ⟨hw_e, by omega⟩)
      · rcases haw_d with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rintro (⟨h1, heq⟩ | ⟨⟨hlo2, _⟩, heq⟩ | ⟨he4, heq⟩)
      · refine ⟨Or.inl ⟨mem_hexE1Indices_iff.mpr (by omega), heq⟩, a.1 + (m + n + m * n + 1),
          Or.inr (Or.inr (Or.inl ⟨mem_hexE3Indices_iff.mpr (by omega), rfl⟩)), by omega⟩
      · refine ⟨Or.inr (Or.inl ⟨mem_hexE2Indices_iff.mpr ⟨hlo2, by omega⟩, by omega⟩), ?_⟩
        by_cases htop : a.1 = m + n + m * n
        · exact ⟨a.1 + (m + n + m * n),
            Or.inl ⟨mem_hexE1Indices_iff.mpr (Or.inr ⟨by omega, by omega⟩), rfl⟩, by omega⟩
        · exact ⟨a.1 + (m + n + m * n + 1),
            Or.inr (Or.inr (Or.inl ⟨mem_hexE3Indices_iff.mpr ⟨by omega, by omega⟩, rfl⟩)),
            by omega⟩
      · have := bounds_of_mem_hexE4Indices he4
        exact ⟨Or.inr (Or.inr (Or.inl ⟨mem_hexE3Indices_iff.mpr ⟨by omega, by omega⟩, by omega⟩)),
          a.1 + (m + n + m * n + 2), Or.inr (Or.inr (Or.inr ⟨he4, rfl⟩)), by omega⟩
  rw [hdir_iff, isExplicitNonSpanCoordPair_iff, ← mem_hexE4Indices_iff_regime3,
    exists_regime4_iff hm]
  constructor
  · rintro (⟨⟨_, _⟩ | ⟨hlo5, hhi5⟩, heq⟩ | ⟨⟨hlo2, _⟩, heq⟩ | ⟨he4, heq⟩)
    · by_cases heq_m : a.1 = m
      · exact Or.inr (Or.inl ⟨heq_m, Or.inr (Or.inr heq)⟩)
      · exact Or.inl ⟨⟨ha_lo, by omega⟩, Or.inr (Or.inr (Or.inr heq))⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hlo5, hhi5⟩, Or.inr (Or.inr heq)⟩))))
    · by_cases hlt_mn : a.1 ≤ (m + 1) * n - 1
      · by_cases he4 : a.1 ∈ hexE4Indices m n
        · exact Or.inr (Or.inr (Or.inl ⟨he4, Or.inr (Or.inr (Or.inr (Or.inl heq)))⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨⟨hlo2, hlt_mn⟩, he4⟩, Or.inr heq⟩)))
      · by_cases heq_mn : a.1 = (m + 1) * n
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨heq_mn, Or.inr heq⟩)))))
        · by_cases heq_H : a.1 = m + n + m * n
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨heq_H, heq⟩))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩,
              Or.inr (Or.inl heq)⟩))))
    · exact Or.inr (Or.inr (Or.inl ⟨he4, Or.inr (Or.inr (Or.inr (Or.inr heq)))⟩))
  · rintro (h1 | h2 | ⟨he4, hj3⟩ | ⟨⟨⟨_, _⟩, _⟩, hj4⟩ | h5 | h6 | h7 | h8) <;> try omega
    have := bounds_of_mem_hexE4Indices he4
    rcases hj3 with heq | heq | heq | heq | heq <;> try omega
    exact Or.inr (Or.inr ⟨he4, heq⟩)

private lemma hexNonSpanPairs_case_v2 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {a b : HexVertex m n} (hab : a < b) (ha2 : a ∈ hexV2 m n) :
    ({a, b} : Finset (HexVertex m n)) ∈ hexNonSpanPairs m n ↔
      IsExplicitNonSpanCoordPair m n a.1 b.1 := by
  have hb2 : b ∈ hexV2 m n := by rw [mem_hexV2_iff] at ha2 ⊢; have : a.1 < b.1 := hab; omega
  have hnot_v1 := notMem_hexNonSpanPairsV1_of_mem_hexV2 (P := {a, b}) (by simp) ha2
  have hnot_cross : ({a, b} : Finset (HexVertex m n)) ∉ hexNonSpanPairsCross m n := fun hc ↦ by
    obtain ⟨x, hx1, hy_img⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hy_img
    rcases Finset.mem_insert.mp (heq ▸ by simp : x ∈ ({a, b} : Finset _)) with rfl | hxb
    · exact Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hx1 ha2
    · exact Finset.disjoint_left.mp (disjoint_hexV1_hexV2 m n) hx1
        (Finset.mem_singleton.mp hxb ▸ hb2)
  have ha_lo : m + n + m * n + 1 ≤ a.1 := by
    have := mem_hexV2_iff.mp ha2; rwa [hexHalfCount_def] at this
  have hab_lt : a.1 < b.1 := hab
  obtain ⟨hnm, hmn1, h2mn, hm_le_mn, hn_le_mn⟩ := hexGrid_mul_identities hm hn
  have mk_v2 : ∀ u₀ w₀ : ℕ, 1 ≤ u₀ → u₀ ≤ m + n + m * n →
      (u₀ ∈ hexE4Indices m n ∨ (1 + n + n * m ≤ u₀ ∧ u₀ ≤ m + n + n * m - 1)) →
      hexDirAdj m n u₀ a.1 → hexDirAdj m n u₀ b.1 → hexDirAdj m n u₀ w₀ → b.1 < w₀ →
      ({a, b} : Finset (HexVertex m n)) ∈ hexNonSpanPairsV2 m n := by
    intro u₀ w₀ hu_lo hu_hi hu_d3 hua_d hub_d huw_d hbw_lt
    let u : HexVertex m n := mkHexVertex u₀ hu_lo (by rw [hexVertexCount_def]; omega)
    have hu1 : u ∈ hexV1 m n := by
      rw [mem_hexV1_iff, hexHalfCount_def, val_mkHexVertex]; exact hu_hi
    have hu_deg : (hexGridGraph m n).degree u = 3 :=
      (degree_eq_three_iff_of_mem_hexV1 hn hu1).mpr hu_d3
    have hbw := bounds_of_hexDirAdj huw_d
    let w : HexVertex m n := mkHexVertex w₀ (by omega) hbw.2.2.2
    have hw_N : w ∈ (hexGridGraph m n).neighborFinset u :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((adj_iff_hexDirAdj_of_mem hu1 (mem_hexV2_iff.mpr hbw.2.2.1)).mpr huw_d)
    refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨hu1, hu_deg⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨fun v hv ↦ ?_, Finset.card_pair hab.ne⟩,
        fun v hv ↦ ⟨w, hw_N, ?_⟩⟩⟩
    · rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_insert.mp hv with rfl | hvb
      · exact (adj_iff_hexDirAdj_of_mem hu1 ha2).mpr hua_d
      · exact Finset.mem_singleton.mp hvb ▸ (adj_iff_hexDirAdj_of_mem hu1 hb2).mpr hub_d
    · rcases Finset.mem_insert.mp hv with rfl | hvb
      · rw [hexVertex_lt_iff, val_mkHexVertex]; omega
      · rw [Finset.mem_singleton.mp hvb, hexVertex_lt_iff, val_mkHexVertex]; exact hbw_lt
  have hv2_iff : ({a, b} : Finset (HexVertex m n)) ∈ hexNonSpanPairs m n ↔
      (n + n * m ≤ a.1 ∧ a.1 - (n + n * m) ∈ hexE4Indices m n ∧ b.1 = a.1 + m + 1) ∨
      (2 * n + 2 * m * n + 1 ≤ a.1 ∧ a.1 ≤ m + 2 * n + 2 * m * n - 1 ∧ b.1 = a.1 + m) := by
    rw [mem_hexNonSpanPairs_iff_or]
    simp only [hnot_v1, hnot_cross, false_or]
    constructor
    · intro hv2
      obtain ⟨u, hu_f, hP_f⟩ := Finset.mem_biUnion.mp hv2
      rcases Finset.mem_filter.mp hu_f with ⟨hu1, hu_deg⟩
      rcases Finset.mem_filter.mp hP_f with ⟨hpow, hlt⟩
      obtain ⟨hsub, _⟩ := Finset.mem_powersetCard.mp hpow
      have hua := (adj_iff_hexDirAdj_of_mem hu1 ha2).mp
        ((SimpleGraph.mem_neighborFinset _ _ _).mp (hsub (by simp)))
      have hub := (adj_iff_hexDirAdj_of_mem hu1 hb2).mp
        ((SimpleGraph.mem_neighborFinset _ _ _).mp (hsub (by simp)))
      obtain ⟨w, hw_N, hbw_lt⟩ := hlt b (by simp)
      have huw := (adj_iff_hexDirAdj_of_mem hu1 (neighborFinset_subset_hexV2 hu1 hw_N)).mp
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hw_N)
      have hbw_val : b.1 < w.1 := hbw_lt
      rcases (degree_eq_three_iff_of_mem_hexV1 hn hu1).mp hu_deg with hu_e4 | ⟨hu_lo, hu_hi⟩
      · left
        have hb4 := bounds_of_mem_hexE4Indices hu_e4
        have hne1 : u.1 ∉ hexE1Indices m n := fun he1 ↦ by
          rw [mem_hexE1Indices_iff] at he1; rcases he1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        have hub_eq : u.1 = a.1 - (n + n * m) ∧ b.1 = a.1 + m + 1 := by
          rcases hua with ⟨he1, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
            rcases hub with ⟨he1', _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
            rcases huw with ⟨he1'', _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
            first | exact (hne1 he1).elim | exact (hne1 he1').elim |
              exact (hne1 he1'').elim | exact ⟨by omega, by omega⟩
        exact ⟨by omega, hub_eq.1 ▸ hu_e4, hub_eq.2⟩
      · right
        have hne4 : u.1 ∉ hexE4Indices m n := fun h ↦ by
          have := bounds_of_mem_hexE4Indices h; omega
        have hub_eq : a.1 = u.1 + (n + n * m) ∧ b.1 = u.1 + (m + n + m * n) := by
          rcases hua with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨he4, _⟩ <;>
            rcases hub with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨he4', _⟩ <;>
            rcases huw with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨he4'', _⟩ <;>
            first | exact (hne4 he4).elim | exact (hne4 he4').elim |
              exact (hne4 he4'').elim | exact ⟨by omega, by omega⟩
        exact ⟨by omega, by omega, by omega⟩
    · rintro (⟨hlo_u, he4, hb_eq⟩ | ⟨hlo_a, hhi_a, hb_eq⟩)
      · obtain ⟨_, _, hu_lo, hu_hi⟩ := bounds_of_mem_hexE4Indices he4
        exact mk_v2 (a.1 - (n + n * m)) (a.1 - (n + n * m) + (m + n + m * n + 2))
          (by omega) (by omega) (Or.inl he4)
          (Or.inr (Or.inl ⟨mem_hexE2Indices_iff.mpr ⟨hu_lo, by omega⟩, by omega⟩))
          (Or.inr (Or.inr (Or.inl ⟨mem_hexE3Indices_iff.mpr ⟨by omega, by omega⟩, by omega⟩)))
          (Or.inr (Or.inr (Or.inr ⟨he4, rfl⟩))) (by omega)
      · exact mk_v2 (a.1 - (n + n * m)) (a.1 - (n + n * m) + (m + n + m * n + 1))
          (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩)
          (Or.inr (Or.inl ⟨mem_hexE2Indices_iff.mpr ⟨by omega, by omega⟩, by omega⟩))
          (Or.inl ⟨mem_hexE1Indices_iff.mpr (Or.inr ⟨by omega, by omega⟩), by omega⟩)
          (Or.inr (Or.inr (Or.inl ⟨mem_hexE3Indices_iff.mpr ⟨by omega, by omega⟩, rfl⟩)))
          (by omega)
  rw [hv2_iff, isExplicitNonSpanCoordPair_iff, regime8_iff hm hn]
  refine ⟨fun h8 ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h8)))))), ?_⟩
  rintro (⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | h8) <;>
    try omega
  · have := bounds_of_mem_hexE4Indices (mem_hexE4Indices_iff_regime3.mpr hk); omega
  · have := (exists_regime4_iff hm).mp hk; omega

/-- Exact bridge between the structural non-spanning pair family `hexNonSpanPairs m n` and the
explicit eight-regime coordinate predicate `IsExplicitNonSpanCoordPair m n a.1 b.1` for ordered
vertices `a < b` of $H_{1 \times m \times n}$ ($m, n \ge 1$). -/
theorem mem_hexNonSpanPairs_iff_isExplicitNonSpanCoordPair {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) {a b : HexVertex m n} (hab : a < b) :
    ({a, b} : Finset (HexVertex m n)) ∈ hexNonSpanPairs m n ↔
      IsExplicitNonSpanCoordPair m n a.1 b.1 := by
  rcases mem_hexV1_or_mem_hexV2 b with hb1 | hb2
  · exact hexNonSpanPairs_case_v1 hm hn hab hb1
  · rcases mem_hexV1_or_mem_hexV2 a with ha1 | ha2
    · exact hexNonSpanPairs_case_cross hm hn ha1 hb2
    · exact hexNonSpanPairs_case_v2 hm hn hab ha2

/-- Exact bridge between `hexNonSpanPairs m n` and the explicitly listed finset
`hexListedNonSpanPairs m n` for ordered vertices `a < b` of $H_{1 \times m \times n}$
($m, n \ge 1$). -/
theorem mem_hexNonSpanPairs_iff_mem_hexListedNonSpanPairs {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) {a b : HexVertex m n} (hab : a < b) :
    ({a, b} : Finset (HexVertex m n)) ∈ hexNonSpanPairs m n ↔
      (a.1, b.1) ∈ hexListedNonSpanPairs m n := by
  rw [mem_hexNonSpanPairs_iff_isExplicitNonSpanCoordPair hm hn hab,
    mem_hexListedNonSpanPairs_iff_isExplicitNonSpanCoordPair hm hn]

/-! ### Section 4: Cardinality and Spanning-Facet Consequences on the Explicit List -/

open PaperLib

private lemma pair_eq_iff_of_lt {α : Type*} [DecidableEq α] [LinearOrder α] {a₁ b₁ a₂ b₂ : α}
    (h1 : a₁ < b₁) (h2 : a₂ < b₂) (heq : ({a₁, b₁} : Finset α) = {a₂, b₂}) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha1_in : a₁ ∈ ({a₂, b₂} : Finset α) := heq ▸ by simp
  have hb1_in : b₁ ∈ ({a₂, b₂} : Finset α) := heq ▸ by simp
  have ha2_in : a₂ ∈ ({a₁, b₁} : Finset α) := heq.symm ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha1_in hb1_in ha2_in
  rcases ha1_in with rfl | rfl <;> rcases hb1_in with rfl | rfl
  · exact absurd rfl h1.ne
  · exact ⟨rfl, rfl⟩
  · exact absurd (lt_trans h2 h1) (lt_irrefl _)
  · rcases ha2_in with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact absurd h2 (not_lt_of_gt h1)

/-- For $m, n \ge 1$, the explicitly listed finset `hexListedNonSpanPairs m n` across all slices
$C_i$ has cardinality $\delta_{m,n} = 6mn + 2m + 2n - 4$. -/
theorem card_hexListedNonSpanPairs {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (hexListedNonSpanPairs m n).card = hexDelta m n := by
  rw [← card_hexNonSpanPairs hm hn]
  refine Finset.card_bij
    (fun p hp ↦
      have hb := mem_hexListedNonSpanPairs_iff.mp hp
      ({mkHexVertex p.1 hb.1.1 (by omega), mkHexVertex p.2 (by omega) (by omega)} :
        Finset (HexVertex m n)))
    ?_ ?_ ?_
  · intro p hp
    have hb := mem_hexListedNonSpanPairs_iff.mp hp
    have hlt : mkHexVertex (m := m) (n := n) p.1 hb.1.1 (by omega) <
        mkHexVertex p.2 (by omega) (by omega) := hexVertex_lt_iff.mpr hb.2.1.1
    exact (mem_hexNonSpanPairs_iff_mem_hexListedNonSpanPairs hm hn hlt).mpr hp
  · intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    have hb₁ := mem_hexListedNonSpanPairs_iff.mp hp₁
    have hb₂ := mem_hexListedNonSpanPairs_iff.mp hp₂
    have h1 : mkHexVertex (m := m) (n := n) p₁.1 hb₁.1.1 (by omega) <
        mkHexVertex p₁.2 (by omega) (by omega) := hexVertex_lt_iff.mpr hb₁.2.1.1
    have h2 : mkHexVertex (m := m) (n := n) p₂.1 hb₂.1.1 (by omega) <
        mkHexVertex p₂.2 (by omega) (by omega) := hexVertex_lt_iff.mpr hb₂.2.1.1
    obtain ⟨hea, heb⟩ := pair_eq_iff_of_lt h1 h2 heq
    exact Prod.ext (congrArg Subtype.val hea) (congrArg Subtype.val heb)
  · intro P hP
    obtain ⟨_, hP_card⟩ := Finset.mem_powersetCard.mp
      (hexNonSpanPairs_subset_hexAllPairs hm hn hP)
    obtain ⟨x, y, hxy_ne, rfl⟩ := Finset.card_eq_two.mp hP_card
    rcases lt_or_gt_of_ne hxy_ne with hlt | hgt
    · refine ⟨(x.1, y.1), (mem_hexNonSpanPairs_iff_mem_hexListedNonSpanPairs hm hn hlt).mp hP, ?_⟩
      dsimp only
      rw [Subtype.ext (val_mkHexVertex _ _ _), Subtype.ext (val_mkHexVertex _ _ _)]
    · have hP' : ({y, x} : Finset (HexVertex m n)) ∈ hexNonSpanPairs m n :=
        Finset.pair_comm x y ▸ hP
      refine ⟨(y.1, x.1), (mem_hexNonSpanPairs_iff_mem_hexListedNonSpanPairs hm hn hgt).mp hP', ?_⟩
      dsimp only
      rw [Finset.pair_comm x y, Subtype.ext (val_mkHexVertex _ _ _),
        Subtype.ext (val_mkHexVertex _ _ _)]

/-- Every coordinate pair $(a, b)$ belonging to `hexListedNonSpanPairs m n` produces a
non-spanning facet: if `hexShellingOrderComplements m n hm hn j = {a, b, z}`, then the $j$-th
facet of `hexShellingOrder m n hm hn` is not a spanning facet. -/
theorem not_isSpanningFacet_of_mem_hexListedNonSpanPairs {m n : ℕ} {hm : 1 ≤ m} {hn : 1 ≤ n}
    {a b : HexVertex m n} (hab_mem : (a.1, b.1) ∈ hexListedNonSpanPairs m n)
    {j : Fin (hexEta m n)}
    (hj : hexShellingOrderComplements m n hm hn j = {a, b, hexMaxVertex m n hm hn}) :
    ¬ PreAbstractSimplicialComplex.IsSpanningFacet (hexShellingOrder m n hm hn) j := by
  have hab : a < b := hexVertex_lt_iff.mpr (mem_hexListedNonSpanPairs_iff.mp hab_mem).2.1.1
  have hP : ({a, b} : Finset (HexVertex m n)) ∈ hexNonSpanPairs m n :=
    (mem_hexNonSpanPairs_iff_mem_hexListedNonSpanPairs hm hn hab).mpr hab_mem
  have hj' : hexShellingOrderComplements m n hm hn j =
      insert (hexMaxVertex m n hm hn) {a, b} := by
    rw [hj]; ext v; simp [or_comm, or_left_comm]
  exact not_isSpanningFacet_of_mem_hexNonSpanPairs hP hj'

/-- Every ordered vertex pair $a < b < z$ whose coordinates $(a, b)$ are not in
`hexListedNonSpanPairs m n` forms a first-block cut complement $\{a, b, z\}$ whose unique
realizing index $j$ in `hexShellingOrder m n hm hn` is a spanning facet. -/
theorem exists_isSpanningFacet_of_notMem_hexListedNonSpanPairs {m n : ℕ}
    {hm : 1 ≤ m} {hn : 1 ≤ n} {a b : HexVertex m n}
    (hab : a < b) (hbz : b < hexMaxVertex m n hm hn)
    (hnot : (a.1, b.1) ∉ hexListedNonSpanPairs m n) :
    ({a, b, hexMaxVertex m n hm hn} : Finset (HexVertex m n)) ∈
        hexFirstBlockComplements m n hm hn ∧
      (∃! j : Fin (hexEta m n),
        hexShellingOrderComplements m n hm hn j = {a, b, hexMaxVertex m n hm hn}) ∧
      ∀ j : Fin (hexEta m n),
        hexShellingOrderComplements m n hm hn j = {a, b, hexMaxVertex m n hm hn} →
        PreAbstractSimplicialComplex.IsSpanningFacet (hexShellingOrder m n hm hn) j := by
  have hset : ({a, b, hexMaxVertex m n hm hn} : Finset (HexVertex m n)) =
      insert (hexMaxVertex m n hm hn) {a, b} := by ext v; simp [or_comm, or_left_comm]
  have hall : ({a, b} : Finset (HexVertex m n)) ∈ hexAllPairs m n hm hn := by
    refine Finset.mem_powersetCard.mpr
      ⟨fun v hv ↦ Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, Finset.card_pair hab.ne⟩
    rcases Finset.mem_insert.mp hv with rfl | hvb
    · exact (hab.trans hbz).ne
    · exact Finset.mem_singleton.mp hvb ▸ hbz.ne
  have hnnon : ({a, b} : Finset (HexVertex m n)) ∉ hexNonSpanPairs m n := fun hP ↦
    hnot ((mem_hexNonSpanPairs_iff_mem_hexListedNonSpanPairs hm hn hab).mp hP)
  obtain ⟨hfirst, hspan⟩ :=
    exists_isSpanningFacet_of_mem_sdiff_hexNonSpanPairs (Finset.mem_sdiff.mpr ⟨hall, hnnon⟩)
  rw [← hset] at hfirst
  exact ⟨hfirst, existsUnique_hexShellingOrderComplements_eq (Finset.mem_filter.mp hfirst).1,
    fun j hj ↦ hspan j (hj.trans hset)⟩

end Papers.arxiv_2512_21755
