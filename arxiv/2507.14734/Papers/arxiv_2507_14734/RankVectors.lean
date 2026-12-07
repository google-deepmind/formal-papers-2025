module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnaswami Alladi, "Basis partitions and
   their signature", arXiv:2507.14734, https://arxiv.org/abs/2507.14734. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14734.BasisCore
public import TauCeti.Combinatorics.Young.HookLength.Basic
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Successive Rank Vectors, Gupta's Fiber Observation, and Diagonal Hook Bijection

Proves existence and uniqueness of the basis diagram for every successive rank vector,
Gupta's fiber cardinality identity for partitions sharing a successive rank vector, and
the diagonal hook-length bijection between primary partitions and Rogers–Ramanujan partitions.

## Main declarations

- `Papers.«arxiv-2507.14734».existsUnique_basisDiagram_of_rankVector`,
  `Papers.«arxiv-2507.14734».basisDiagramEquivRankVector`: bijection between basis diagrams
  of Durfee size $k$ and successive rank vectors in $\mathbb{Z}^k$.
- `Papers.«arxiv-2507.14734».gupta_rankVector_fiber_card`,
  `Papers.«arxiv-2507.14734».gupta_rankVector_fiber_card_odd`: fiber count for partitions
  sharing a successive rank vector.
- `Papers.«arxiv-2507.14734».primaryEquivRogersRamanujan`,
  `Papers.«arxiv-2507.14734».rowLens_primaryEquivRogersRamanujan_eq_hookLength`,
  `Papers.«arxiv-2507.14734».rrStrictCount_primaryEquivRogersRamanujan`,
  `Papers.«arxiv-2507.14734».rowLens_length_ofPartition`: diagonal hook-length
  bijection between primary partitions and Rogers–Ramanujan partitions.

## Source correspondence

Corresponds to Section 1 (Gupta's observation), Section 3 (Primary ↔ Rogers–Ramanujan
correspondence), and Section 4 (Steps 1–5) of K. Alladi, *Basis partitions and their signature*
(`arXiv:2507.14734v2`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_14734

open Finset

/-- Every row length in a Young diagram bounded by `d` lies in `[1, d]`. -/
theorem rowLens_mem_bounds {α : YoungDiagram} {d l : ℕ}
    (hd : α.rowLen 0 ≤ d) (hl : l ∈ α.rowLens) : 1 ≤ l ∧ l ≤ d := by
  refine ⟨YoungDiagram.pos_of_mem_rowLens α l hl, ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  rw [YoungDiagram.get_rowLens]
  exact (α.rowLen_anti 0 i (Nat.zero_le _)).trans hd

private theorem eq_of_count_eq {α β : YoungDiagram} {d : ℕ}
    (hα : α.rowLen 0 ≤ d) (hβ : β.rowLen 0 ≤ d)
    (h : ∀ l, 1 ≤ l → l ≤ d → α.rowLens.count l = β.rowLens.count l) : α = β := by
  have hL : rowLensOfMult d (fun l ↦ α.rowLens.count l) =
      rowLensOfMult d (fun l ↦ β.rowLens.count l) := by
    rw [rowLensOfMult_def, rowLensOfMult_def]
    apply List.flatMap_congr
    intro i hi
    rw [List.mem_reverse, List.mem_range] at hi
    rw [h (i + 1) (by omega) (by omega)]
  rw [← ofPartMult_count_eq_self hα, ← ofPartMult_count_eq_self hβ,
    ofPartMult_def, ofPartMult_def]
  simp only [hL]

/-- Two Young diagrams with equal Durfee square size and identical right-arm and bottom-leg
multiplicities are equal. -/
theorem eq_of_durfee_mult_eq {μ ν : YoungDiagram} (hd : μ.durfee = ν.durfee)
    (hR : ∀ l, 1 ≤ l → l ≤ μ.durfee → rightColMult μ l = rightColMult ν l)
    (hB : ∀ l, 1 ≤ l → l ≤ μ.durfee → bottomRowMult μ l = bottomRowMult ν l) : μ = ν := by
  have hRA : μ.durfeeRightArm = ν.durfeeRightArm := by
    apply eq_of_count_eq μ.durfeeRightArm_rowLen_zero_le
      (ν.durfeeRightArm_rowLen_zero_le.trans_eq hd.symm)
    intro l hl1 hl2
    simpa [rightColMult_def] using hR l hl1 hl2
  have hBL : μ.durfeeBottomLeg = ν.durfeeBottomLeg := by
    apply eq_of_count_eq μ.durfeeBottomLeg_rowLen_zero_le
      (ν.durfeeBottomLeg_rowLen_zero_le.trans_eq hd.symm)
    intro l hl1 hl2
    simpa [bottomRowMult_def] using hB l hl1 hl2
  rw [← YoungDiagram.ofDurfeeDecomp_durfee μ, ← YoungDiagram.ofDurfeeDecomp_durfee ν]
  simp only [hd, hRA, hBL]

/-- In a basis diagram, at least one of the right-arm and bottom-leg multiplicities vanishes
at every length `l`. -/
theorem basisChar_mult_zero {μ : YoungDiagram} (hμ : IsBasisDiagram μ) (l : ℕ) :
    rightColMult μ l = 0 ∨ bottomRowMult μ l = 0 := by
  have hchar := (basisChar_iff μ).mp ((isBasisDiagram_iff_basisChar μ).mp hμ)
  by_contra h
  push Not at h
  have h1 : l ∈ μ.durfeeRightArm.rowLens := by
    apply List.count_pos_iff.mp
    rw [← rightColMult_def]
    exact Nat.pos_of_ne_zero h.1
  have h2 : l ∈ μ.durfeeBottomLeg.rowLens := by
    apply List.count_pos_iff.mp
    rw [← bottomRowMult_def]
    exact Nat.pos_of_ne_zero h.2
  exact hchar l h1 h2

private theorem eq_bot_iff_colLen_zero (α : YoungDiagram) : α = ⊥ ↔ α.colLen 0 = 0 := by
  constructor
  · rintro rfl
    by_contra hne
    have h0 : (0, 0) ∈ (⊥ : YoungDiagram) :=
      YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne)
    exact YoungDiagram.notMem_bot (0, 0) h0
  · intro h
    ext c
    exact ⟨fun hc ↦ by
      have h0 : (0, 0) ∈ α := α.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hc
      rw [YoungDiagram.mem_iff_lt_colLen] at h0
      omega, fun hc ↦ False.elim (YoungDiagram.notMem_bot c hc)⟩

/-- The number of rows of `YoungDiagram.ofPartition p` equals `p.parts.card`. -/
theorem rowLens_length_ofPartition {n : ℕ} (p : Nat.Partition n) :
    (YoungDiagram.ofPartition p).rowLens.length = p.parts.card := by
  rw [YoungDiagram.length_rowLens, YoungDiagram.colLen_zero_ofPartition]

private theorem sum_fin_two_mul_int (k : ℕ) :
    2 * ∑ i : Fin k, (i.1 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

/-- Main-diagonal hook length expressed in terms of the Durfee square and arm/leg column lengths. -/
theorem diag_hookLength_eq (μ : YoungDiagram) {i : ℕ} (hi : i < μ.durfee) :
    YoungDiagram.hookLength μ (i, i) =
      2 * μ.durfee - 2 * i - 1 +
        (μ.durfeeRightArm.colLen i + μ.durfeeBottomLeg.colLen i) := by
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    rowLen_eq_durfee_add_rightArm_colLen μ hi,
    colLen_eq_durfee_add_bottomLeg_colLen μ hi]
  dsimp only
  omega

/-! ### Uniqueness and Existence of Basis Diagrams -/

/-- The diagram `basisOfRankVector r` is a basis diagram. -/
theorem isBasisDiagram_basisOfRankVector {k : ℕ} (r : Fin k → ℤ) :
    IsBasisDiagram (basisOfRankVector r) := by
  rw [isBasisDiagram_iff_basisChar, basisChar_iff]
  intro l hlR hlB
  have hbd := rowLens_mem_bounds
    ((basisOfRankVector r).durfeeRightArm_rowLen_zero_le.trans_eq (durfee_basisOfRankVector r))
    hlR
  have hRpos : 0 < rightColMult (basisOfRankVector r) l := by
    rw [rightColMult_def]
    exact List.count_pos_iff.mpr hlR
  have hBpos : 0 < bottomRowMult (basisOfRankVector r) l := by
    rw [bottomRowMult_def]
    exact List.count_pos_iff.mpr hlB
  rw [rightColMult_basisOfRankVector r hbd.1 hbd.2] at hRpos
  rw [bottomRowMult_basisOfRankVector r hbd.1 hbd.2] at hBpos
  omega

/-- For every integer vector `r : Fin k → ℤ`, there exists a unique basis diagram of Durfee
square size `k` whose successive rank vector is `r`. -/
theorem existsUnique_basisDiagram_of_rankVector {k : ℕ} (r : Fin k → ℤ) :
    ∃! μ : YoungDiagram, IsBasisDiagram μ ∧
      ∃ h : μ.durfee = k, ∀ i : Fin k, succRank μ (i.cast h.symm) = r i := by
  refine ⟨basisOfRankVector r,
    ⟨isBasisDiagram_basisOfRankVector r, durfee_basisOfRankVector r,
      succRank_basisOfRankVector r⟩, ?_⟩
  rintro ν ⟨hνb, hνd, hνr⟩
  have hsame : SameSuccRank (basisOfRankVector r) ν := by
    rw [sameSuccRank_iff]
    refine ⟨hνd.trans (durfee_basisOfRankVector r).symm, fun i ↦ ?_⟩
    have hi1 : i.cast (hνd.trans (durfee_basisOfRankVector r).symm).symm =
        (i.cast (durfee_basisOfRankVector r)).cast hνd.symm := rfl
    rw [hi1, hνr]
    have hi2 := succRank_basisOfRankVector r (i.cast (durfee_basisOfRankVector r))
    simpa using hi2.symm
  obtain ⟨hd, hdiff⟩ := sameSuccRank_iff_rankDiff_eq.mp hsame
  apply eq_of_durfee_mult_eq hd
  · intro l hl1 hl2
    have hdi := hdiff ⟨l - 1, by omega⟩
    rw [rankDiff_eq_mult_sub, rankDiff_eq_mult_sub] at hdi
    have hsub : l - 1 + 1 = l := by omega
    simp only [Fin.val_cast, hsub] at hdi
    have hdisj1 := basisChar_mult_zero hνb l
    have hdisj2 := basisChar_mult_zero (isBasisDiagram_basisOfRankVector r) l
    omega
  · intro l hl1 hl2
    have hdi := hdiff ⟨l - 1, by omega⟩
    rw [rankDiff_eq_mult_sub, rankDiff_eq_mult_sub] at hdi
    have hsub : l - 1 + 1 = l := by omega
    simp only [Fin.val_cast, hsub] at hdi
    have hdisj1 := basisChar_mult_zero hνb l
    have hdisj2 := basisChar_mult_zero (isBasisDiagram_basisOfRankVector r) l
    omega

/-- Bijection between basis diagrams of Durfee square size `k` and successive rank vectors
`Fin k → ℤ`. -/
def basisDiagramEquivRankVector (k : ℕ) :
    {μ : YoungDiagram // IsBasisDiagram μ ∧ μ.durfee = k} ≃ (Fin k → ℤ) where
  toFun μ i := succRank μ.1 (i.cast μ.2.2.symm)
  invFun r := ⟨basisOfRankVector r, isBasisDiagram_basisOfRankVector r,
    durfee_basisOfRankVector r⟩
  left_inv μ := by
    apply Subtype.ext
    exact (existsUnique_basisDiagram_of_rankVector
      (fun i : Fin k ↦ succRank μ.1 (i.cast μ.2.2.symm))).unique
      ⟨isBasisDiagram_basisOfRankVector _, durfee_basisOfRankVector _,
        succRank_basisOfRankVector _⟩
      ⟨μ.2.1, μ.2.2, fun _ ↦ rfl⟩
  right_inv r := by
    ext i
    exact succRank_basisOfRankVector r i

/-! ### Gupta's Observation on Rank-Vector Fibers -/

private theorem sameSuccRank_mult_decomp {μ ν : YoungDiagram} (hμ : IsBasisDiagram μ)
    (hsame : SameSuccRank μ ν) :
    ν.durfee = μ.durfee ∧
      ∀ l, 1 ≤ l → l ≤ μ.durfee →
        rightColMult μ l ≤ rightColMult ν l ∧
        bottomRowMult μ l ≤ bottomRowMult ν l ∧
        rightColMult ν l - rightColMult μ l = bottomRowMult ν l - bottomRowMult μ l := by
  obtain ⟨hd, hdiff⟩ := sameSuccRank_iff_rankDiff_eq.mp hsame
  refine ⟨hd, fun l hl1 hl2 ↦ ?_⟩
  have hdi := hdiff ⟨l - 1, by omega⟩
  rw [rankDiff_eq_mult_sub, rankDiff_eq_mult_sub] at hdi
  have hsub : l - 1 + 1 = l := by omega
  simp only [Fin.val_cast, hsub] at hdi
  have hdisj := basisChar_mult_zero hμ l
  omega

private theorem sameSuccRank_card_eq {μ ν : YoungDiagram} (hμ : IsBasisDiagram μ)
    (hsame : SameSuccRank μ ν) :
    ν.card = μ.card +
      2 * (ofPartMult μ.durfee fun l ↦ rightColMult ν l - rightColMult μ l).card := by
  obtain ⟨hd, hdecomp⟩ := sameSuccRank_mult_decomp hμ hsame
  rw [card_eq_durfee_sq_add_sum_mult ν, card_eq_durfee_sq_add_sum_mult μ, hd,
    card_eq_sum_mul_count (rowLen_zero_ofPartMult_le μ.durfee _)]
  have hsum :
      ∑ l ∈ Finset.Icc 1 μ.durfee, l * (rightColMult ν l + bottomRowMult ν l) =
        ∑ l ∈ Finset.Icc 1 μ.durfee, l * (rightColMult μ l + bottomRowMult μ l) +
          2 * ∑ l ∈ Finset.Icc 1 μ.durfee,
            l * (ofPartMult μ.durfee fun l ↦
              rightColMult ν l - rightColMult μ l).rowLens.count l := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    rw [count_rowLens_ofPartMult]
    simp only [hl.1, hl.2, and_self, ↓reduceIte]
    have hdec := hdecomp l hl.1 hl.2
    have hmul : rightColMult ν l + bottomRowMult ν l =
        (rightColMult μ l + bottomRowMult μ l) + 2 * (rightColMult ν l - rightColMult μ l) := by
      omega
    rw [hmul]
    ring
  omega

/-- No partition of `n` shares the successive rank vector of a basis diagram `μ` when
`n - μ.card` is odd. -/
theorem gupta_rankVector_fiber_card_odd {μ : YoungDiagram} (hμ : IsBasisDiagram μ)
    {n : ℕ} (hodd : Odd (n - μ.card)) :
    (Finset.univ.filter fun p : Nat.Partition n ↦
      SameSuccRank μ (YoungDiagram.ofPartition p)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hsame
  have hcard := sameSuccRank_card_eq hμ hsame
  rw [YoungDiagram.card_ofPartition] at hcard
  obtain ⟨k, hk⟩ := hodd
  omega

/-- For a basis diagram `μ` and `n ≥ μ.card` with `n - μ.card` even, the number of partitions
of `n` sharing the successive rank vector of `μ` equals the number of partitions of
`(n - μ.card) / 2` into at most `μ.durfee` parts. -/
theorem gupta_rankVector_fiber_card {μ : YoungDiagram} (hμ : IsBasisDiagram μ)
    {n : ℕ} (hn : μ.card ≤ n) (heven : Even (n - μ.card)) :
    (Finset.univ.filter fun p : Nat.Partition n ↦
      SameSuccRank μ (YoungDiagram.ofPartition p)).card =
      (Finset.univ.filter fun q : Nat.Partition ((n - μ.card) / 2) ↦
        q.parts.card ≤ μ.durfee).card := by
  have hαcard : ∀ p : Nat.Partition n, SameSuccRank μ (YoungDiagram.ofPartition p) →
      (ofPartMult μ.durfee fun l ↦
        rightColMult (YoungDiagram.ofPartition p) l - rightColMult μ l).card =
        (n - μ.card) / 2 := by
    intro p hsame
    have hcard := sameSuccRank_card_eq hμ hsame
    rw [YoungDiagram.card_ofPartition] at hcard
    omega
  refine Finset.card_bij
    (fun p hp ↦ ((ofPartMult μ.durfee fun l ↦
        rightColMult (YoungDiagram.ofPartition p) l - rightColMult μ l).toPartition
      (hαcard p (Finset.mem_filter.mp hp).2)).conjugate) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← YoungDiagram.colLen_zero_ofPartition, YoungDiagram.ofPartition_conjugate,
      YoungDiagram.ofPartition_toPartition, YoungDiagram.colLen_transpose]
    exact rowLen_zero_ofPartMult_le _ _
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (Finset.mem_filter.mp hp₁).2
    have h2 := (Finset.mem_filter.mp hp₂).2
    have hconj := congrArg Nat.Partition.conjugate heq
    rw [Nat.Partition.conjugate_conjugate, Nat.Partition.conjugate_conjugate] at hconj
    have hdiag := congrArg YoungDiagram.ofPartition hconj
    rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.ofPartition_toPartition] at hdiag
    obtain ⟨hd1, hdec1⟩ := sameSuccRank_mult_decomp hμ h1
    obtain ⟨hd2, hdec2⟩ := sameSuccRank_mult_decomp hμ h2
    apply YoungDiagram.ofPartition_injective
    apply eq_of_durfee_mult_eq (hd1.trans hd2.symm)
    · intro l hl1 hl2
      rw [hd1] at hl2
      have hcnt := congrArg (fun α : YoungDiagram ↦ α.rowLens.count l) hdiag
      rw [count_rowLens_ofPartMult, count_rowLens_ofPartMult] at hcnt
      simp only [hl1, hl2, and_self, ↓reduceIte] at hcnt
      have d1 := hdec1 l hl1 hl2
      have d2 := hdec2 l hl1 hl2
      omega
    · intro l hl1 hl2
      rw [hd1] at hl2
      have hcnt := congrArg (fun α : YoungDiagram ↦ α.rowLens.count l) hdiag
      rw [count_rowLens_ofPartMult, count_rowLens_ofPartMult] at hcnt
      simp only [hl1, hl2, and_self, ↓reduceIte] at hcnt
      have d1 := hdec1 l hl1 hl2
      have d2 := hdec2 l hl1 hl2
      omega
  · intro q hq
    rw [Finset.mem_filter] at hq
    let α := YoungDiagram.ofPartition q.conjugate
    have hαle : α.rowLen 0 ≤ μ.durfee := by
      dsimp only [α]
      rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose,
        YoungDiagram.colLen_zero_ofPartition]
      exact hq.2
    let m : ℕ → ℕ := fun l ↦ α.rowLens.count l
    let ν := YoungDiagram.ofDurfeeDecomp μ.durfee
      (ofPartMult μ.durfee fun l ↦ rightColMult μ l + m l)
      (ofPartMult μ.durfee fun l ↦ bottomRowMult μ l + m l)
      (rowLen_zero_ofPartMult_le _ _)
      (rowLen_zero_ofPartMult_le _ _)
    have hνd : ν.durfee = μ.durfee := YoungDiagram.durfee_ofDurfeeDecomp _ _ _ _ _
    have hνR : ∀ l, 1 ≤ l → l ≤ μ.durfee → rightColMult ν l = rightColMult μ l + m l := by
      intro l hl1 hl2
      dsimp only [ν]
      rw [rightColMult_def, YoungDiagram.durfeeRightArm_ofDurfeeDecomp,
        count_rowLens_ofPartMult]
      simp [hl1, hl2]
    have hνB : ∀ l, 1 ≤ l → l ≤ μ.durfee → bottomRowMult ν l = bottomRowMult μ l + m l := by
      intro l hl1 hl2
      dsimp only [ν]
      rw [bottomRowMult_def, YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp,
        count_rowLens_ofPartMult]
      simp [hl1, hl2]
    have hsame : SameSuccRank μ ν := by
      rw [sameSuccRank_iff_rankDiff_eq]
      refine ⟨hνd, fun i ↦ ?_⟩
      rw [rankDiff_eq_mult_sub, rankDiff_eq_mult_sub]
      simp only [Fin.val_cast]
      rw [hνR (i.1 + 1) (by omega) i.2, hνB (i.1 + 1) (by omega) i.2]
      omega
    have hνcard : ν.card = n := by
      rw [sameSuccRank_card_eq hμ hsame]
      have hαeq : (ofPartMult μ.durfee fun l ↦ rightColMult ν l - rightColMult μ l) = α := by
        apply eq_of_count_eq (rowLen_zero_ofPartMult_le _ _) hαle
        intro l hl1 hl2
        rw [count_rowLens_ofPartMult]
        simp only [hl1, hl2, and_self, ↓reduceIte, hνR l hl1 hl2, Nat.add_sub_cancel_left, m]
      rw [hαeq]
      have hcardα : α.card = (n - μ.card) / 2 := YoungDiagram.card_ofPartition q.conjugate
      obtain ⟨t, ht⟩ := heven
      omega
    refine ⟨ν.toPartition hνcard, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rwa [YoungDiagram.ofPartition_toPartition]⟩
    · have hαeq : (ofPartMult μ.durfee fun l ↦
          rightColMult (YoungDiagram.ofPartition (ν.toPartition hνcard)) l -
            rightColMult μ l) = α := by
        rw [YoungDiagram.ofPartition_toPartition]
        apply eq_of_count_eq (rowLen_zero_ofPartMult_le _ _) hαle
        intro l hl1 hl2
        rw [count_rowLens_ofPartMult]
        simp only [hl1, hl2, and_self, ↓reduceIte, hνR l hl1 hl2, Nat.add_sub_cancel_left, m]
      have hpart : (ofPartMult μ.durfee fun l ↦
          rightColMult (YoungDiagram.ofPartition (ν.toPartition hνcard)) l -
            rightColMult μ l).toPartition
          (hαcard (ν.toPartition hνcard) (by rwa [YoungDiagram.ofPartition_toPartition])) =
          q.conjugate := by
        apply YoungDiagram.ofPartition_injective
        rw [YoungDiagram.ofPartition_toPartition]
        exact hαeq
      rw [hpart, Nat.Partition.conjugate_conjugate]

/-! ### Primary Partitions and Diagonal Hook Bijection -/

/-- Every primary partition is a basis partition. -/
theorem isBasisPartition_of_isPrimary {n : ℕ} {p : Nat.Partition n} (hp : IsPrimary p) :
    IsBasisPartition p := by
  rw [isBasisPartition_iff, isBasisDiagram_iff_basisChar, basisChar_iff]
  rw [isPrimary_iff] at hp
  intro l _ hmem
  rw [hp] at hmem
  have hlen : (⊥ : YoungDiagram).rowLens.length = 0 := by
    rw [YoungDiagram.length_rowLens]
    exact (eq_bot_iff_colLen_zero ⊥).mp rfl
  rw [List.length_eq_zero_iff.mp hlen] at hmem
  exact List.not_mem_nil hmem

/-- A partition is primary if and only if its number of parts equals its Durfee square size. -/
theorem isPrimary_iff_rowLens_length_eq_durfee {n : ℕ} (p : Nat.Partition n) :
    IsPrimary p ↔ (YoungDiagram.ofPartition p).rowLens.length = p.durfee := by
  rw [isPrimary_iff, eq_bot_iff_colLen_zero, YoungDiagram.length_rowLens,
    ← Nat.Partition.durfee_ofPartition p]
  by_cases hd : (YoungDiagram.ofPartition p).durfee = 0
  · have hbot : YoungDiagram.ofPartition p = ⊥ := YoungDiagram.durfee_eq_zero_iff.mp hd
    have hb0 : (YoungDiagram.ofPartition p).durfeeBottomLeg = ⊥ := by
      rw [eq_bot_iff_colLen_zero]
      by_contra hne
      have hm : (0, 0) ∈ (YoungDiagram.ofPartition p).durfeeBottomLeg :=
        YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne)
      rw [YoungDiagram.mem_durfeeBottomLeg, hbot] at hm
      exact YoungDiagram.notMem_bot _ hm
    rw [hb0, hd, (eq_bot_iff_colLen_zero ⊥).mp rfl, (eq_bot_iff_colLen_zero _).mp hbot]
  · have hcol := colLen_eq_durfee_add_bottomLeg_colLen (YoungDiagram.ofPartition p)
      (Nat.pos_of_ne_zero hd)
    omega

/-- For a primary partition, `primaryStrictCount` equals the number of distinct column lengths
to the right of the Durfee square. -/
theorem primaryStrictCount_eq_rightColDistinct {n : ℕ} {p : Nat.Partition n} (hp : IsPrimary p) :
    primaryStrictCount p = (YoungDiagram.ofPartition p).durfeeRightArm.rowLens.toFinset.card := by
  rw [primaryStrictCount_def]
  have hlen : (YoungDiagram.ofPartition p).rowLens.length =
      (YoungDiagram.ofPartition p).durfee := by
    rw [Nat.Partition.durfee_ofPartition]
    exact (isPrimary_iff_rowLens_length_eq_durfee p).mp hp
  refine Finset.card_bij (fun i _ ↦ i.1 + 1) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi
    have hcond := hi.2
    have hi_lt : i.1 < (YoungDiagram.ofPartition p).durfee := by
      have := i.2; omega
    rw [List.mem_toFinset, ← List.count_pos_iff]
    have hsub := colLen_sub_colLen_succ (YoungDiagram.ofPartition p).durfeeRightArm i.1
    have hri := rowLen_eq_durfee_add_rightArm_colLen (YoungDiagram.ofPartition p) hi_lt
    split_ifs at hcond with h
    · have hi1_lt : i.1 + 1 < (YoungDiagram.ofPartition p).durfee := by omega
      have hri1 := rowLen_eq_durfee_add_rightArm_colLen (YoungDiagram.ofPartition p) hi1_lt
      rw [YoungDiagram.get_rowLens, YoungDiagram.get_rowLens] at hcond
      omega
    · have heq : i.1 + 1 = (YoungDiagram.ofPartition p).durfee := by
        have := i.2; omega
      have h0 : (YoungDiagram.ofPartition p).durfeeRightArm.colLen (i.1 + 1) = 0 := by
        rw [heq]
        exact colLen_eq_zero_of_rowLen_zero_le
          (YoungDiagram.ofPartition p).durfeeRightArm_rowLen_zero_le
      have hcond' : (YoungDiagram.ofPartition p).rowLens.length <
          (YoungDiagram.ofPartition p).rowLen i.1 := by
        simpa only [YoungDiagram.get_rowLens] using hcond
      omega
  · intro i₁ _ i₂ _ h
    exact Fin.ext (by omega)
  · intro l hl
    rw [List.mem_toFinset] at hl
    have hbd := rowLens_mem_bounds (YoungDiagram.ofPartition p).durfeeRightArm_rowLen_zero_le hl
    have hcnt : 0 < (YoungDiagram.ofPartition p).durfeeRightArm.rowLens.count l :=
      List.count_pos_iff.mpr hl
    refine ⟨⟨l - 1, by omega⟩, ?_, by dsimp only; omega⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hi_lt : l - 1 < (YoungDiagram.ofPartition p).durfee := by omega
    have hsub := colLen_sub_colLen_succ (YoungDiagram.ofPartition p).durfeeRightArm (l - 1)
    have hadd : l - 1 + 1 = l := by omega
    rw [hadd] at hsub
    have hri := rowLen_eq_durfee_add_rightArm_colLen (YoungDiagram.ofPartition p) hi_lt
    dsimp only
    split_ifs with h
    · have hi1_lt : l < (YoungDiagram.ofPartition p).durfee := by omega
      have hri1 := rowLen_eq_durfee_add_rightArm_colLen (YoungDiagram.ofPartition p) hi1_lt
      rw [YoungDiagram.get_rowLens, YoungDiagram.get_rowLens]
      simp only [hadd]
      omega
    · have heq : l = (YoungDiagram.ofPartition p).durfee := by omega
      have h0 : (YoungDiagram.ofPartition p).durfeeRightArm.colLen l = 0 := by
        rw [heq]
        exact colLen_eq_zero_of_rowLen_zero_le
          (YoungDiagram.ofPartition p).durfeeRightArm_rowLen_zero_le
      rw [YoungDiagram.get_rowLens, hlen]
      omega

private theorem primary_diag_hookLength {n k : ℕ} {p : Nat.Partition n}
    (hp : IsPrimary p) (hk : p.parts.card = k) {i : ℕ} (hi : i < k) :
    YoungDiagram.hookLength (YoungDiagram.ofPartition p) (i, i) =
      (YoungDiagram.ofPartition p).rowLen i + k - 2 * i - 1 := by
  have hd : (YoungDiagram.ofPartition p).durfee = k := by
    rw [Nat.Partition.durfee_ofPartition, ← (isPrimary_iff_rowLens_length_eq_durfee p).mp hp,
      rowLens_length_ofPartition, hk]
  have hi' : i < (YoungDiagram.ofPartition p).durfee := by omega
  have hB : (YoungDiagram.ofPartition p).durfeeBottomLeg.colLen i = 0 := by
    rw [(isPrimary_iff p).mp hp]
    by_contra hne
    have h0 : (0, i) ∈ (⊥ : YoungDiagram) :=
      YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne)
    exact YoungDiagram.notMem_bot (0, i) h0
  rw [diag_hookLength_eq (YoungDiagram.ofPartition p) hi', hB, add_zero,
    rowLen_eq_durfee_add_rightArm_colLen (YoungDiagram.ofPartition p) hi', hd]
  omega

private theorem primary_rowLen_ge {n k : ℕ} {p : Nat.Partition n}
    (hp : IsPrimary p) (hk : p.parts.card = k) {i : ℕ} (hi : i < k) :
    k ≤ (YoungDiagram.ofPartition p).rowLen i := by
  have hd : (YoungDiagram.ofPartition p).durfee = k := by
    rw [Nat.Partition.durfee_ofPartition, ← (isPrimary_iff_rowLens_length_eq_durfee p).mp hp,
      rowLens_length_ofPartition, hk]
  have hr := rowLen_eq_durfee_add_rightArm_colLen (YoungDiagram.ofPartition p) (i := i) (by omega)
  omega

private theorem primaryToRR_list_sorted {n k : ℕ} {p : Nat.Partition n}
    (hp : IsPrimary p) (hk : p.parts.card = k) :
    (List.ofFn fun i : Fin k ↦
      YoungDiagram.hookLength (YoungDiagram.ofPartition p) (i.1, i.1)).SortedGE := by
  rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_ofFn] at hi hj
  simp only [List.getElem_ofFn]
  rw [primary_diag_hookLength hp hk hi, primary_diag_hookLength hp hk hj]
  have hanti := (YoungDiagram.ofPartition p).rowLen_anti i j (le_of_lt hij)
  have hge := primary_rowLen_ge hp hk hj
  omega

private theorem primaryToRR_card {n k : ℕ} {p : Nat.Partition n}
    (hp : IsPrimary p) (hk : p.parts.card = k) :
    (YoungDiagram.ofRowLens
      (List.ofFn fun i : Fin k ↦
        YoungDiagram.hookLength (YoungDiagram.ofPartition p) (i.1, i.1))
      (primaryToRR_list_sorted hp hk)).card = n := by
  rw [← YoungDiagram.sum_rowLens_eq_card,
    YoungDiagram.rowLens_ofRowLens_eq_self (by
      intro x hx
      rw [List.mem_ofFn] at hx
      obtain ⟨i, rfl⟩ := hx
      exact YoungDiagram.hookLength_pos _ _)]
  rw [List.sum_ofFn]
  have hlen : (YoungDiagram.ofPartition p).rowLens.length = k := by
    rw [rowLens_length_ofPartition, hk]
  have hsum_rows : ∑ i : Fin k, (YoungDiagram.ofPartition p).rowLen i.1 = n := by
    have h1 : (YoungDiagram.ofPartition p).rowLens =
        List.ofFn fun i : Fin k ↦ (YoungDiagram.ofPartition p).rowLen i.1 := by
      apply List.ext_getElem
      · rw [hlen, List.length_ofFn]
      · intro i hi1 hi2
        rw [YoungDiagram.get_rowLens, List.getElem_ofFn]
    have h2 := YoungDiagram.sum_rowLens_eq_card (YoungDiagram.ofPartition p)
    rw [h1, List.sum_ofFn, YoungDiagram.card_ofPartition] at h2
    exact h2
  have hterm : ∀ i : Fin k,
      (YoungDiagram.hookLength (YoungDiagram.ofPartition p) (i.1, i.1) : ℤ) =
        ((YoungDiagram.ofPartition p).rowLen i.1 : ℤ) + (k : ℤ) - 2 * (i.1 : ℤ) - 1 := by
    intro i
    rw [primary_diag_hookLength hp hk i.2]
    have hge := primary_rowLen_ge hp hk i.2
    have hi := i.2
    omega
  have hz :
      (∑ i : Fin k, (YoungDiagram.hookLength (YoungDiagram.ofPartition p) (i.1, i.1) : ℤ)) =
        (n : ℤ) := by
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hri : ∑ i : Fin k, ((YoungDiagram.ofPartition p).rowLen i.1 : ℤ) = (n : ℤ) := by
      exact_mod_cast hsum_rows
    rw [hri, sum_fin_two_mul_int k]
    ring
  exact_mod_cast hz

private theorem rr_rowLen_lower_bound {n k : ℕ} {q : Nat.Partition n}
    (hq : IsRogersRamanujan q) (hk : q.parts.card = k) {i : ℕ} (hi : i < k) :
    2 * (k - 1 - i) + 1 ≤ (YoungDiagram.ofPartition q).rowLen i := by
  have hlen : (YoungDiagram.ofPartition q).rowLens.length = k := by
    rw [rowLens_length_ofPartition, hk]
  have hdiff := (isDiffAtLeast_iff 2 q).mp ((isRogersRamanujan_iff q).mp hq)
  have hstep : ∀ m : ℕ, (hm : m < k) →
      2 * m + 1 ≤ (YoungDiagram.ofPartition q).rowLen (k - 1 - m) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hmem : (YoungDiagram.ofPartition q).rowLens[k - 1]'(by omega) ∈
          (YoungDiagram.ofPartition q).rowLens := List.getElem_mem _
      have hpos := YoungDiagram.pos_of_mem_rowLens (YoungDiagram.ofPartition q) _ hmem
      rw [YoungDiagram.get_rowLens] at hpos
      simp only [Nat.mul_zero, zero_add, Nat.sub_zero]
      omega
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hlt : k - 1 - (m + 1) + 1 < (YoungDiagram.ofPartition q).rowLens.length := by omega
      have hd := hdiff (k - 1 - (m + 1)) hlt
      rw [YoungDiagram.get_rowLens, YoungDiagram.get_rowLens] at hd
      have heq : k - 1 - (m + 1) + 1 = k - 1 - m := by omega
      rw [heq] at hd
      omega
  have h := hstep (k - 1 - i) (by omega)
  have heq : k - 1 - (k - 1 - i) = i := by omega
  rwa [heq] at h

private theorem rrToPrimary_list_sorted {n k : ℕ} {q : Nat.Partition n}
    (hq : IsRogersRamanujan q) (hk : q.parts.card = k) :
    (List.ofFn fun i : Fin k ↦
      (YoungDiagram.ofPartition q).rowLen i.1 + 2 * i.1 + 1 - k).SortedGE := by
  have hlen : (YoungDiagram.ofPartition q).rowLens.length = k := by
    rw [rowLens_length_ofPartition, hk]
  have hdiff := (isDiffAtLeast_iff 2 q).mp ((isRogersRamanujan_iff q).mp hq)
  rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_ofFn] at hi hj
  simp only [List.getElem_ofFn]
  have hstep : ∀ d : ℕ, i + d < k →
      (YoungDiagram.ofPartition q).rowLen (i + d) + 2 * d ≤
        (YoungDiagram.ofPartition q).rowLen i := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hlt
      have h1 := ih (by omega)
      have h2 := hdiff (i + d) (by omega)
      rw [YoungDiagram.get_rowLens, YoungDiagram.get_rowLens] at h2
      have heq : i + d + 1 = i + (d + 1) := by omega
      rw [heq] at h2
      omega
  have hji := hstep (j - i) (by omega)
  have heq : i + (j - i) = j := by omega
  rw [heq] at hji
  have hlb := rr_rowLen_lower_bound hq hk hj
  omega

private theorem rrToPrimary_card {n k : ℕ} {q : Nat.Partition n}
    (hq : IsRogersRamanujan q) (hk : q.parts.card = k) :
    (YoungDiagram.ofRowLens
      (List.ofFn fun i : Fin k ↦
        (YoungDiagram.ofPartition q).rowLen i.1 + 2 * i.1 + 1 - k)
      (rrToPrimary_list_sorted hq hk)).card = n := by
  have hlen : (YoungDiagram.ofPartition q).rowLens.length = k := by
    rw [rowLens_length_ofPartition, hk]
  have hpos : ∀ x ∈ (List.ofFn fun i : Fin k ↦
      (YoungDiagram.ofPartition q).rowLen i.1 + 2 * i.1 + 1 - k), 0 < x := by
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    have hlb := rr_rowLen_lower_bound hq hk i.2
    have hi := i.2
    omega
  rw [← YoungDiagram.sum_rowLens_eq_card, YoungDiagram.rowLens_ofRowLens_eq_self hpos,
    List.sum_ofFn]
  have hsum_rows : ∑ i : Fin k, (YoungDiagram.ofPartition q).rowLen i.1 = n := by
    have h1 : (YoungDiagram.ofPartition q).rowLens =
        List.ofFn fun i : Fin k ↦ (YoungDiagram.ofPartition q).rowLen i.1 := by
      apply List.ext_getElem
      · rw [hlen, List.length_ofFn]
      · intro i hi1 hi2
        rw [YoungDiagram.get_rowLens, List.getElem_ofFn]
    have h2 := YoungDiagram.sum_rowLens_eq_card (YoungDiagram.ofPartition q)
    rw [h1, List.sum_ofFn, YoungDiagram.card_ofPartition] at h2
    exact h2
  have hterm : ∀ i : Fin k,
      (((YoungDiagram.ofPartition q).rowLen i.1 + 2 * i.1 + 1 - k : ℕ) : ℤ) =
        ((YoungDiagram.ofPartition q).rowLen i.1 : ℤ) + 2 * (i.1 : ℤ) + 1 - (k : ℤ) := by
    intro i
    have hlb := rr_rowLen_lower_bound hq hk i.2
    have hi := i.2
    omega
  have hz :
      (∑ i : Fin k, (((YoungDiagram.ofPartition q).rowLen i.1 + 2 * i.1 + 1 - k : ℕ) : ℤ)) =
        (n : ℤ) := by
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hri : ∑ i : Fin k, ((YoungDiagram.ofPartition q).rowLen i.1 : ℤ) = (n : ℤ) := by
      exact_mod_cast hsum_rows
    rw [hri, sum_fin_two_mul_int k]
    ring
  exact_mod_cast hz

private def primaryToRR (n k : ℕ)
    (p : {p : Nat.Partition n // IsPrimary p ∧ p.parts.card = k}) :
    {q : Nat.Partition n // IsRogersRamanujan q ∧ q.parts.card = k} :=
  let L := List.ofFn fun i : Fin k ↦
    YoungDiagram.hookLength (YoungDiagram.ofPartition p.1) (i.1, i.1)
  let ν := YoungDiagram.ofRowLens L (primaryToRR_list_sorted p.2.1 p.2.2)
  have hνL : ν.rowLens = L :=
    YoungDiagram.rowLens_ofRowLens_eq_self (by
      intro x hx
      rw [List.mem_ofFn] at hx
      obtain ⟨i, rfl⟩ := hx
      exact YoungDiagram.hookLength_pos _ _)
  let q := ν.toPartition (primaryToRR_card p.2.1 p.2.2)
  ⟨q, by
    have hqL : (YoungDiagram.ofPartition q).rowLens = L := by
      rw [YoungDiagram.ofPartition_toPartition]
      exact hνL
    refine ⟨?_, ?_⟩
    · rw [isRogersRamanujan_iff, isDiffAtLeast_iff]
      intro i hi
      rw [hqL] at hi
      simp only [L, List.length_ofFn] at hi
      have hget0 : (YoungDiagram.ofPartition q).rowLens[i]'(by rw [hqL]; simp [L]; omega) =
          YoungDiagram.hookLength (YoungDiagram.ofPartition p.1) (i, i) := by
        simp [hqL, L]
      have hget1 : (YoungDiagram.ofPartition q).rowLens[i + 1]'(by rw [hqL]; simp [L, hi]) =
          YoungDiagram.hookLength (YoungDiagram.ofPartition p.1) (i + 1, i + 1) := by
        simp [hqL, L]
      rw [hget0, hget1, primary_diag_hookLength p.2.1 p.2.2 (i := i) (by omega),
        primary_diag_hookLength p.2.1 p.2.2 (i := i + 1) hi]
      have hanti := (YoungDiagram.ofPartition p.1).rowLen_anti i (i + 1) (by omega)
      have hge := primary_rowLen_ge p.2.1 p.2.2 hi
      omega
    · rw [← rowLens_length_ofPartition, hqL]
      simp [L]⟩

private theorem rowLens_primaryToRR (n k : ℕ)
    (p : {p : Nat.Partition n // IsPrimary p ∧ p.parts.card = k}) :
    (YoungDiagram.ofPartition (primaryToRR n k p).1).rowLens =
      List.ofFn fun i : Fin k ↦
        YoungDiagram.hookLength (YoungDiagram.ofPartition p.1) (i.1, i.1) := by
  dsimp only [primaryToRR]
  rw [YoungDiagram.ofPartition_toPartition]
  exact YoungDiagram.rowLens_ofRowLens_eq_self (by
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact YoungDiagram.hookLength_pos _ _)

private def rrToPrimary (n k : ℕ)
    (q : {q : Nat.Partition n // IsRogersRamanujan q ∧ q.parts.card = k}) :
    {p : Nat.Partition n // IsPrimary p ∧ p.parts.card = k} :=
  let L := List.ofFn fun i : Fin k ↦
    (YoungDiagram.ofPartition q.1).rowLen i.1 + 2 * i.1 + 1 - k
  let μ := YoungDiagram.ofRowLens L (rrToPrimary_list_sorted q.2.1 q.2.2)
  have hμL : μ.rowLens = L :=
    YoungDiagram.rowLens_ofRowLens_eq_self (by
      intro x hx
      rw [List.mem_ofFn] at hx
      obtain ⟨i, rfl⟩ := hx
      have hlb := rr_rowLen_lower_bound q.2.1 q.2.2 i.2
      have hi := i.2
      omega)
  let p := μ.toPartition (rrToPrimary_card q.2.1 q.2.2)
  ⟨p, by
    have hpL : (YoungDiagram.ofPartition p).rowLens = L := by
      rw [YoungDiagram.ofPartition_toPartition]
      exact hμL
    have hlen : (YoungDiagram.ofPartition p).rowLens.length = k := by
      rw [hpL]
      simp [L]
    have hdur : p.durfee = k := by
      rw [Nat.Partition.durfee_def]
      apply le_antisymm
      · by_contra hgt
        push Not at hgt
        have hmem : (k, k) ∈ YoungDiagram.ofPartition p :=
          YoungDiagram.lt_durfee_iff.mp hgt
        have h0 : (k, 0) ∈ YoungDiagram.ofPartition p :=
          (YoungDiagram.ofPartition p).up_left_mem (le_refl _) (Nat.zero_le _) hmem
        rw [YoungDiagram.mem_iff_lt_colLen, ← YoungDiagram.length_rowLens] at h0
        omega
      · rw [YoungDiagram.le_durfee_iff_subset]
        intro i hi j hj
        rw [YoungDiagram.mem_iff_lt_rowLen]
        have hget : (YoungDiagram.ofPartition p).rowLen i =
            (YoungDiagram.ofPartition q.1).rowLen i + 2 * i + 1 - k := by
          have h1 : (YoungDiagram.ofPartition p).rowLens[i]'(by omega) =
              (YoungDiagram.ofPartition p).rowLen i := YoungDiagram.get_rowLens
          rw [← h1]
          simp [hpL, L]
        have hlb := rr_rowLen_lower_bound q.2.1 q.2.2 hi
        omega
    refine ⟨?_, ?_⟩
    · rw [isPrimary_iff_rowLens_length_eq_durfee, hlen, hdur]
    · rw [← rowLens_length_ofPartition, hlen]⟩

private theorem rowLens_rrToPrimary (n k : ℕ)
    (q : {q : Nat.Partition n // IsRogersRamanujan q ∧ q.parts.card = k}) :
    (YoungDiagram.ofPartition (rrToPrimary n k q).1).rowLens =
      List.ofFn fun i : Fin k ↦
        (YoungDiagram.ofPartition q.1).rowLen i.1 + 2 * i.1 + 1 - k := by
  dsimp only [rrToPrimary]
  rw [YoungDiagram.ofPartition_toPartition]
  exact YoungDiagram.rowLens_ofRowLens_eq_self (by
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    have hlb := rr_rowLen_lower_bound q.2.1 q.2.2 i.2
    have hi := i.2
    omega)

private theorem eq_of_rowLens_eq {μ ν : YoungDiagram} (h : μ.rowLens = ν.rowLens) : μ = ν := by
  rw [← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := μ),
    ← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := ν)]
  simp only [h]

/-- Diagonal hook-length bijection between primary partitions of `n` into `k` parts and
Rogers–Ramanujan partitions of `n` into `k` parts. -/
def primaryEquivRogersRamanujan (n k : ℕ) :
    {p : Nat.Partition n // IsPrimary p ∧ p.parts.card = k} ≃
      {q : Nat.Partition n // IsRogersRamanujan q ∧ q.parts.card = k} where
  toFun := primaryToRR n k
  invFun := rrToPrimary n k
  left_inv p := by
    apply Subtype.ext
    apply YoungDiagram.ofPartition_injective
    apply eq_of_rowLens_eq
    rw [rowLens_rrToPrimary]
    apply List.ext_getElem
    · rw [List.length_ofFn, rowLens_length_ofPartition, p.2.2]
    · intro i hi1 hi2
      simp only [List.length_ofFn] at hi1
      simp only [List.getElem_ofFn, YoungDiagram.get_rowLens]
      have hget : (YoungDiagram.ofPartition (primaryToRR n k p).1).rowLen i =
          YoungDiagram.hookLength (YoungDiagram.ofPartition p.1) (i, i) := by
        have hlen : i < (YoungDiagram.ofPartition (primaryToRR n k p).1).rowLens.length := by
          rw [rowLens_primaryToRR, List.length_ofFn]; exact hi1
        have h1 : (YoungDiagram.ofPartition (primaryToRR n k p).1).rowLens[i]'(hlen) =
            (YoungDiagram.ofPartition (primaryToRR n k p).1).rowLen i :=
          YoungDiagram.get_rowLens
        rw [← h1]
        simp only [rowLens_primaryToRR, List.getElem_ofFn]
      rw [hget, primary_diag_hookLength p.2.1 p.2.2 hi1]
      have hge := primary_rowLen_ge p.2.1 p.2.2 hi1
      omega
  right_inv q := by
    apply Subtype.ext
    apply YoungDiagram.ofPartition_injective
    apply eq_of_rowLens_eq
    rw [rowLens_primaryToRR]
    apply List.ext_getElem
    · rw [List.length_ofFn, rowLens_length_ofPartition, q.2.2]
    · intro i hi1 hi2
      simp only [List.length_ofFn] at hi1
      simp only [List.getElem_ofFn, YoungDiagram.get_rowLens]
      rw [primary_diag_hookLength (rrToPrimary n k q).2.1 (rrToPrimary n k q).2.2 hi1]
      have hget : (YoungDiagram.ofPartition (rrToPrimary n k q).1).rowLen i =
          (YoungDiagram.ofPartition q.1).rowLen i + 2 * i + 1 - k := by
        have hlen : i < (YoungDiagram.ofPartition (rrToPrimary n k q).1).rowLens.length := by
          rw [rowLens_rrToPrimary, List.length_ofFn]; exact hi1
        have h1 : (YoungDiagram.ofPartition (rrToPrimary n k q).1).rowLens[i]'(hlen) =
            (YoungDiagram.ofPartition (rrToPrimary n k q).1).rowLen i :=
          YoungDiagram.get_rowLens
        rw [← h1]
        simp only [rowLens_rrToPrimary, List.getElem_ofFn]
      rw [hget]
      have hlb := rr_rowLen_lower_bound q.2.1 q.2.2 hi1
      omega

/-- The parts of `primaryEquivRogersRamanujan n k p` are precisely the main-diagonal hook
lengths `YoungDiagram.hookLength (YoungDiagram.ofPartition p.1) (i, i)` for `i < k`. -/
theorem rowLens_primaryEquivRogersRamanujan_eq_hookLength (n k : ℕ)
    (p : {p : Nat.Partition n // IsPrimary p ∧ p.parts.card = k}) :
    (YoungDiagram.ofPartition (primaryEquivRogersRamanujan n k p).1).rowLens =
      List.ofFn fun i : Fin k ↦
        YoungDiagram.hookLength (YoungDiagram.ofPartition p.1) (i.1, i.1) :=
  rowLens_primaryToRR n k p

/-- The diagonal hook bijection preserves the strict-inequality parameter (`rrStrictCount` on
Rogers–Ramanujan partitions equals `primaryStrictCount` on primary partitions). -/
theorem rrStrictCount_primaryEquivRogersRamanujan (n k : ℕ)
    (p : {p : Nat.Partition n // IsPrimary p ∧ p.parts.card = k}) :
    rrStrictCount (primaryEquivRogersRamanujan n k p).1 = primaryStrictCount p.1 := by
  rw [rrStrictCount_def, primaryStrictCount_def]
  set q := (primaryEquivRogersRamanujan n k p).1
  have hqL : (YoungDiagram.ofPartition q).rowLens =
      List.ofFn fun i : Fin k ↦
        YoungDiagram.hookLength (YoungDiagram.ofPartition p.1) (i.1, i.1) :=
    rowLens_primaryEquivRogersRamanujan_eq_hookLength n k p
  have hqlen : (YoungDiagram.ofPartition q).rowLens.length = k := by
    rw [hqL, List.length_ofFn]
  have hplen : (YoungDiagram.ofPartition p.1).rowLens.length = k := by
    rw [rowLens_length_ofPartition, p.2.2]
  refine Finset.card_bij (fun i _ ↦ Fin.cast (hqlen.trans hplen.symm) i) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hcond := hi.2
    have hi_lt : i.1 < k := by
      have := i.2; omega
    have hgei := primary_rowLen_ge p.2.1 p.2.2 hi_lt
    have hqi : (YoungDiagram.ofPartition q).rowLens[i.1] =
        (YoungDiagram.ofPartition p.1).rowLen i.1 + k - 2 * i.1 - 1 := by
      simp only [hqL, List.getElem_ofFn]
      exact primary_diag_hookLength p.2.1 p.2.2 hi_lt
    split_ifs at hcond with h1
    · have h2 : (Fin.cast (hqlen.trans hplen.symm) i).1 + 1 <
          (YoungDiagram.ofPartition p.1).rowLens.length := by
        simp only [Fin.val_cast]; omega
      simp only [h2, ↓reduceDIte]
      simp only [Fin.val_cast, YoungDiagram.get_rowLens]
      have hi1_lt : i.1 + 1 < k := by omega
      have hqi1 : (YoungDiagram.ofPartition q).rowLens[i.1 + 1]'(h1) =
          (YoungDiagram.ofPartition p.1).rowLen (i.1 + 1) + k - 2 * (i.1 + 1) - 1 := by
        simp only [hqL, List.getElem_ofFn]
        exact primary_diag_hookLength p.2.1 p.2.2 hi1_lt
      have hgei1 := primary_rowLen_ge p.2.1 p.2.2 hi1_lt
      rw [hqi, hqi1] at hcond
      omega
    · have h2 : ¬ ((Fin.cast (hqlen.trans hplen.symm) i).1 + 1 <
          (YoungDiagram.ofPartition p.1).rowLens.length) := by
        simp only [Fin.val_cast]; omega
      simp only [h2, ↓reduceDIte]
      simp only [Fin.val_cast, YoungDiagram.get_rowLens, hplen]
      have hik : i.1 + 1 = k := by omega
      rw [hqi] at hcond
      omega
  · intro i₁ _ i₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j hj
    rw [Finset.mem_filter] at hj
    have hcond := hj.2
    have hj_lt : j.1 < k := by
      have := j.2; omega
    refine ⟨Fin.cast (hplen.trans hqlen.symm) j, ?_, by ext; simp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hgej := primary_rowLen_ge p.2.1 p.2.2 hj_lt
    have hqj : (YoungDiagram.ofPartition q).rowLens[(Fin.cast (hplen.trans hqlen.symm) j).1] =
        (YoungDiagram.ofPartition p.1).rowLen j.1 + k - 2 * j.1 - 1 := by
      simp only [hqL, List.getElem_ofFn, Fin.val_cast]
      exact primary_diag_hookLength p.2.1 p.2.2 hj_lt
    split_ifs at hcond with h1
    · have h2 : (Fin.cast (hplen.trans hqlen.symm) j).1 + 1 <
          (YoungDiagram.ofPartition q).rowLens.length := by
        simp only [Fin.val_cast]; omega
      simp only [h2, ↓reduceDIte]
      have hj1_lt : j.1 + 1 < k := by omega
      have hqj1 :
          (YoungDiagram.ofPartition q).rowLens[(Fin.cast (hplen.trans hqlen.symm) j).1 + 1]'(h2) =
            (YoungDiagram.ofPartition p.1).rowLen (j.1 + 1) + k - 2 * (j.1 + 1) - 1 := by
        simp only [hqL, List.getElem_ofFn, Fin.val_cast]
        exact primary_diag_hookLength p.2.1 p.2.2 hj1_lt
      have hgej1 := primary_rowLen_ge p.2.1 p.2.2 hj1_lt
      rw [hqj, hqj1]
      rw [YoungDiagram.get_rowLens, YoungDiagram.get_rowLens] at hcond
      omega
    · have h2 : ¬ ((Fin.cast (hplen.trans hqlen.symm) j).1 + 1 <
          (YoungDiagram.ofPartition q).rowLens.length) := by
        simp only [Fin.val_cast]; omega
      simp only [h2, ↓reduceDIte, hqj]
      have hcond' : (YoungDiagram.ofPartition p.1).rowLens.length <
          (YoungDiagram.ofPartition p.1).rowLen j.1 := by
        simpa only [YoungDiagram.get_rowLens] using hcond
      have hjk : j.1 + 1 = k := by omega
      omega

end Papers.arxiv_2507_14734
