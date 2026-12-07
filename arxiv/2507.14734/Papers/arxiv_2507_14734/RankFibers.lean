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

public import Papers.arxiv_2507_14734.MinimalBasis
import Mathlib.Data.Finset.Powerset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Allowable Hooks Counterexample and Exact Rank-Fiber Enumeration in $P_{o,d}$

Formalizes the literal geometric allowable-hook rule from Section 9, exhibits a verified
counterexample at ${\bf r} = (2, 1)$ where the minimal basis partition $\mu = (6, 5)$ has zero
allowable hooks yet $(8, 6, 3)$ is a second basis partition in $P_{o,d}$ with the same successive
rank vector, and establishes the exact bijection between subsets of `rankChoiceSet k r` and basis
partitions in $P_{o,d}$ with successive rank vector `r`, proving fiber cardinality
$2^{|\mathrm{ones}(\mu)|}$.

## Main declarations

- `Papers.«arxiv-2507.14734».allowableHookCount`: number of hooks of a 2-modular graph satisfying
  the literal geometric neighbour condition from Section 9.
- `Papers.«arxiv-2507.14734».erratum_allowable_hooks_counterexample`: verified counterexample at
  `r = ![2, 1]` (`k = 2`).
- `Papers.«arxiv-2507.14734».rankChoiceSet`, `Papers.«arxiv-2507.14734».rankFiberEquiv`,
  `Papers.«arxiv-2507.14734».card_rankFiber`: exact $2^{|\mathrm{ones}(\mu)|}$ rank-fiber
  bijection and cardinality theorem.

## Source correspondence

Corresponds to the rank-fiber and allowable-hook discussion following Remark 1 in Section 9 of
K. Alladi, *Basis partitions and their signature* (`arXiv:2507.14734v2`).

## Formalization notes

At ${\bf r} = (2, 1)$, the minimal basis partition $\mu = (6, 5)$ has $0$ allowable hooks under
the printed geometric rule because position $(2, 1)$ has no node to its left, yet $(8, 6, 3)$ is a
second basis partition in $P_{o,d}$ with rank vector $(2, 1)$
(`erratum_allowable_hooks_counterexample`). Moving an odd corner $1$ from one end of the $j$-th
hook to the opposite end shifts $\delta_{j-1}$ by $-2 O_j$ (absorbable into the $(j-1)$-st hook's
even columns), so every odd rank $r_{j-1}$ (plus $r_{k-1} = 0$ when $k \ge 1$) contributes an
independent binary choice (`rankFiberEquiv`, `card_rankFiber`). See
`Papers/arxiv-2507.14734/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2507_14734

open Finset

/-! ### Allowable Hooks Counterexample and Exact Rank-Fiber Bijection -/

/-- Number of allowable hooks under the literal geometric rule: counts the Durfee corner `1` (if
present) plus hooks `1 ≤ j ≤ g.durfee` carrying a `1` at one end such that placing a new node at
the opposite end of the `j`-th hook has a `2` immediately to its left (for a bottom end) or
immediately above it (for a right end). -/
def allowableHookCount (g : TwoModGraph) : ℕ :=
  (if g.durfeeOne then 1 else 0) +
    ((Finset.Icc 1 g.durfee).filter fun j ↦
      (g.rightOdd j = true ∧
        (j = 1 ∨
          ((g.diagram.colLen (j - 1), j - 2) ∈ g.diagram ∧
            (g.diagram.colLen (j - 1), j - 2) ∉ g.ones))) ∨
      (g.bottomOdd j = true ∧
        (j = 1 ∨
          ((j - 2, g.diagram.rowLen (j - 1)) ∈ g.diagram ∧
            (j - 2, g.diagram.rowLen (j - 1)) ∉ g.ones)))).card

/-- Counterexample at rank vector `r = ![2, 1]` (`k = 2`): the minimal basis partition
`μ = minBasisOfRankVector 2 ![2, 1]` (representing `(6, 5)` of `11`) has `allowableHookCount μ = 0`,
yet there exists a distinct basis graph `g₂` (representing `(8, 6, 3)` of `17`) with the same
successive rank vector `![2, 1]`. -/
theorem erratum_allowable_hooks_counterexample :
    let μ := minBasisOfRankVector 2 ![2, 1]
    allowableHookCount μ = 0 ∧
      ∃ g₂ : TwoModGraph,
        g₂ ≠ μ ∧ g₂.IsBasis2Mod ∧ μ.SameSuccRank2Mod g₂ := by
  intro μ
  have hμd : μ.durfee = 2 := durfee_minBasisOfRankVector 2 ![2, 1]
  have ho2 : optOddSign 2 ![2, 1] 2 = 1 := by
    rw [optOddSign_step ![2, 1] (by omega) (le_refl 2)]
    have hkp1 : optOddSign 2 ![2, 1] 3 = 0 := optOddSign_gt ![2, 1] (by omega)
    simp [rExtend_def, hkp1]
  have ho1 : optOddSign 2 ![2, 1] 1 = 0 := by
    rw [optOddSign_step ![2, 1] (le_refl 1) (by omega)]
    simp [rExtend_def]
  have he2 : optEvenDiff 2 ![2, 1] 2 = 0 := by
    have h2 := two_mul_optEvenDiff (k := 2) ![2, 1] (j := 2) (by omega) (le_refl 2)
    have hkp1 : optOddSign 2 ![2, 1] 3 = 0 := optOddSign_gt ![2, 1] (by omega)
    have hr1 : rExtend ![2, 1] 1 = 1 := by simp [rExtend_def]
    have hr2 : rExtend ![2, 1] 2 = 0 := by simp [rExtend_def]
    rw [show (2 : ℕ) - 1 = 1 from rfl, hr1, hr2, ho2, hkp1] at h2
    linarith
  have he1 : optEvenDiff 2 ![2, 1] 1 = 0 := by
    have h2 := two_mul_optEvenDiff (k := 2) ![2, 1] (j := 1) (le_refl 1) (by omega)
    have hr0 : rExtend ![2, 1] 0 = 2 := by simp [rExtend_def]
    have hr1 : rExtend ![2, 1] 1 = 1 := by simp [rExtend_def]
    rw [show (1 : ℕ) - 1 = 0 from rfl, hr0, hr1, ho1, ho2] at h2
    linarith
  have hμ_d1 : μ.durfeeOne = false := by
    dsimp only [μ]
    rw [durfeeOne_minBasisOfRankVector, Bool.eq_false_iff, ne_eq, decide_eq_true_eq]
    rintro ⟨hk, h0⟩
    have hidx : (⟨2 - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin 2) = 1 := rfl
    rw [hidx] at h0
    norm_num at h0
  have hμ_ro1 : μ.rightOdd 1 = false := by
    dsimp only [μ]
    rw [rightOdd_minBasisOfRankVector ![2, 1] (le_refl 1) (by omega)]
    simp [ho1]
  have hμ_bo1 : μ.bottomOdd 1 = false := by
    dsimp only [μ]
    rw [bottomOdd_minBasisOfRankVector ![2, 1] (le_refl 1) (by omega)]
    simp [ho1]
  have hμ_ro2 : μ.rightOdd 2 = true := by
    dsimp only [μ]
    rw [rightOdd_minBasisOfRankVector ![2, 1] (by omega) (le_refl 2)]
    simp [ho2]
  have hμ_bo2 : μ.bottomOdd 2 = false := by
    dsimp only [μ]
    rw [bottomOdd_minBasisOfRankVector ![2, 1] (by omega) (le_refl 2)]
    simp [ho2]
  have hμ_col0 : μ.diagram.colLen 1 = 2 := by
    have hc := colLen_eq_durfee_add_bottomLeg_colLen μ.diagram (i := 1)
      (by rw [← TwoModGraph.durfee_def, hμd]; omega)
    have hs := colLen_sub_colLen_succ μ.diagram.durfeeBottomLeg 1
    have hz := colLen_eq_zero_of_rowLen_zero_le
      (μ.diagram.durfeeBottomLeg_rowLen_zero_le.trans_eq (μ.durfee_def.symm.trans hμd))
    have hB2 := μ.bottomRowMult_eq_even_add_odd 2
    have heB2 : μ.bottomEvenMult 2 = 0 := by
      dsimp only [μ]
      rw [bottomEvenMult_minBasisOfRankVector ![2, 1] (by omega) (le_refl 2)]
      simp [he2]
    rw [heB2, hμ_bo2] at hB2
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, bottomRowMult_def] at hB2
    simp only [Nat.reduceAdd] at hs
    rw [← TwoModGraph.durfee_def, hμd] at hc
    omega
  have hμ_col0_top : μ.diagram.colLen 0 = 2 := by
    have hc := colLen_eq_durfee_add_bottomLeg_colLen μ.diagram (i := 0)
      (by rw [← TwoModGraph.durfee_def, hμd]; omega)
    have hs1 := colLen_sub_colLen_succ μ.diagram.durfeeBottomLeg 0
    have hs2 := colLen_sub_colLen_succ μ.diagram.durfeeBottomLeg 1
    have hz := colLen_eq_zero_of_rowLen_zero_le
      (μ.diagram.durfeeBottomLeg_rowLen_zero_le.trans_eq (μ.durfee_def.symm.trans hμd))
    have hB1 := μ.bottomRowMult_eq_even_add_odd 1
    have hB2 := μ.bottomRowMult_eq_even_add_odd 2
    have heB1 : μ.bottomEvenMult 1 = 0 := by
      dsimp only [μ]
      rw [bottomEvenMult_minBasisOfRankVector ![2, 1] (le_refl 1) (by omega)]
      simp [he1]
    have heB2 : μ.bottomEvenMult 2 = 0 := by
      dsimp only [μ]
      rw [bottomEvenMult_minBasisOfRankVector ![2, 1] (by omega) (le_refl 2)]
      simp [he2]
    rw [heB1, hμ_bo1] at hB1
    rw [heB2, hμ_bo2] at hB2
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, bottomRowMult_def] at hB1 hB2
    simp only [Nat.reduceAdd] at hs1 hs2
    rw [← TwoModGraph.durfee_def, hμd] at hc
    omega
  have hallow0 : allowableHookCount μ = 0 := by
    unfold allowableHookCount
    rw [hμd, hμ_d1]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff, Finset.mem_Icc]
    intro j hj
    rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
    · simp [hμ_ro1, hμ_bo1]
    · simp only [hμ_ro2, hμ_bo2, true_and, false_and, or_false, Nat.reduceEqDiff, false_or,
        hμ_col0, YoungDiagram.mem_iff_lt_colLen, hμ_col0_top, lt_irrefl]
      decide
  refine ⟨hallow0, ?_⟩
  let g₂ := TwoModGraph.ofCoords 2 false
    (fun j ↦ if j = 1 ∨ j = 2 then 1 else 0)
    (fun _ ↦ 0)
    (fun _ ↦ false)
    (fun j ↦ decide (j = 2))
    (fun h ↦ Bool.noConfusion h)
  have hg₂d : g₂.durfee = 2 := TwoModGraph.durfee_ofCoords _ _ _ _ _ _ _
  refine ⟨g₂, ?_, ?_, (TwoModGraph.sameSuccRank2Mod_iff μ g₂).mpr ⟨hg₂d.trans hμd.symm, fun i ↦ ?_⟩⟩
  · intro heq
    have := congrArg (fun g ↦ g.rightOdd 2) heq
    dsimp only [g₂] at this
    rw [TwoModGraph.rightOdd_ofCoords _ _ _ _ _ _ _ (by omega) (le_refl 2), hμ_ro2] at this
    exact Bool.noConfusion this
  · rw [TwoModGraph.isBasis2Mod_iff_coords]
    intro j hj
    rw [hg₂d, Finset.mem_Icc] at hj
    dsimp only [g₂]
    rw [TwoModGraph.rightEvenMult_ofCoords _ _ _ _ _ _ _ hj.1 hj.2,
      TwoModGraph.bottomEvenMult_ofCoords _ _ _ _ _ _ _ hj.1 hj.2,
      TwoModGraph.rightOdd_ofCoords _ _ _ _ _ _ _ hj.1 hj.2]
    exact ⟨Or.inr rfl, Or.inl rfl⟩
  · have hi : i.1 < 2 := by rw [← hμd]; exact i.2
    have hμr := succRank2Mod_minBasisOfRankVector 2 ![2, 1] ⟨i.1, hi⟩
    have hc1 : (⟨i.1, hi⟩ : Fin 2).cast hμd.symm = i := Fin.ext rfl
    rw [hc1] at hμr
    rw [hμr, TwoModGraph.succRank2Mod_eq_coords]
    simp only [Fin.val_cast, hg₂d]
    rcases (show i.1 = 0 ∨ i.1 = 1 by omega) with hi0 | hi1
    · have hIcc : Finset.Icc (i.1 + 1) 2 = {1, 2} := by
        rw [hi0]; ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hIcc, Finset.sum_pair (by decide)]
      dsimp only [g₂]
      simp only [hi0, zero_add]
      rw [TwoModGraph.rightEvenMult_ofCoords _ _ _ _ _ _ _ (le_refl 1) (by omega),
        TwoModGraph.bottomEvenMult_ofCoords _ _ _ _ _ _ _ (le_refl 1) (by omega),
        TwoModGraph.rightOdd_ofCoords _ _ _ _ _ _ _ (le_refl 1) (by omega),
        TwoModGraph.bottomOdd_ofCoords _ _ _ _ _ _ _ (le_refl 1) (by omega),
        TwoModGraph.rightEvenMult_ofCoords _ _ _ _ _ _ _ (by omega) (le_refl 2),
        TwoModGraph.bottomEvenMult_ofCoords _ _ _ _ _ _ _ (by omega) (le_refl 2),
        TwoModGraph.rightOdd_ofCoords _ _ _ _ _ _ _ (by omega) (le_refl 2),
        TwoModGraph.bottomOdd_ofCoords _ _ _ _ _ _ _ (by omega) (le_refl 2)]
      simp
    · have hIcc : Finset.Icc (i.1 + 1) 2 = {2} := by rw [hi1]; exact Finset.Icc_self 2
      rw [hIcc, Finset.sum_singleton]
      dsimp only [g₂]
      simp only [hi1, Nat.reduceAdd]
      rw [TwoModGraph.rightEvenMult_ofCoords _ _ _ _ _ _ _ (by omega) (le_refl 2),
        TwoModGraph.bottomEvenMult_ofCoords _ _ _ _ _ _ _ (by omega) (le_refl 2),
        TwoModGraph.rightOdd_ofCoords _ _ _ _ _ _ _ (by omega) (le_refl 2),
        TwoModGraph.bottomOdd_ofCoords _ _ _ _ _ _ _ (by omega) (le_refl 2)]
      simp

/-- Set of independent binary degrees of freedom for basis graphs with rank vector `(k, r)`:
`0` is included when `0 < k ∧ r_{k-1} = 0`, and `j ∈ {1, ..., k}` is included when `r_{j-1}` is
odd. -/
def rankChoiceSet (k : ℕ) (r : Fin k → ℤ) : Finset ℕ :=
  (if ∃ hk : 0 < k, r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = 0 then {0} else ∅) ∪
    ((Finset.Icc 1 k).filter fun j ↦ rExtend r (j - 1) % 2 ≠ 0)

private theorem card_rankChoiceSet_eq_ones_card (k : ℕ) (r : Fin k → ℤ) :
    (rankChoiceSet k r).card = (minBasisOfRankVector k r).ones.card := by
  rw [(minBasisOfRankVector k r).ones_card_eq_coords, durfee_minBasisOfRankVector]
  unfold rankChoiceSet
  have hdisj : Disjoint
      (if ∃ hk : 0 < k, r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = 0 then ({0} : Finset ℕ) else ∅)
      ((Finset.Icc 1 k).filter fun j ↦ rExtend r (j - 1) % 2 ≠ 0) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter, Finset.mem_Icc] at hx2
    split_ifs at hx1 with h0
    · rw [Finset.mem_singleton] at hx1; omega
    · exact Finset.notMem_empty x hx1
  rw [Finset.card_union_of_disjoint hdisj]
  congr 1
  · rw [durfeeOne_minBasisOfRankVector]
    by_cases h0 : ∃ hk : 0 < k, r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = 0 <;> simp [h0]
  · rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [rightOdd_minBasisOfRankVector r hj.1 hj.2, bottomOdd_minBasisOfRankVector r hj.1 hj.2]
    have hstep := optOddSign_step r hj.1 hj.2
    dsimp only at hstep
    by_cases heven : rExtend r (j - 1) % 2 = 0
    · simp only [heven, ↓reduceIte] at hstep
      simp [heven, hj.1, hj.2, hstep]
    · simp only [heven, ↓reduceIte] at hstep
      split_ifs at hstep <;> simp [heven, hj.1, hj.2, hstep]

private def fiberOddSign (k : ℕ) (r : Fin k → ℤ) (S : Finset ℕ) (j : ℕ) : ℤ :=
  if 1 ≤ j ∧ j ≤ k ∧ rExtend r (j - 1) % 2 ≠ 0 then
    if j ∈ S then 1 else -1
  else 0

private def fiberEvenDiff (k : ℕ) (r : Fin k → ℤ) (S : Finset ℕ) (j : ℕ) : ℤ :=
  if 1 ≤ j ∧ j ≤ k then
    (rExtend r (j - 1) - rExtend r j - fiberOddSign k r S j - fiberOddSign k r S (j + 1)) / 2
  else 0

private theorem two_mul_fiberEvenDiff {k : ℕ} (r : Fin k → ℤ) (S : Finset ℕ)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ k) :
    2 * fiberEvenDiff k r S j =
      rExtend r (j - 1) - rExtend r j - fiberOddSign k r S j - fiberOddSign k r S (j + 1) := by
  unfold fiberEvenDiff
  simp only [hj1, hj2, and_self, ↓reduceIte]
  have hm1 : (fiberOddSign k r S j - rExtend r (j - 1)) % 2 = 0 := by
    unfold fiberOddSign
    by_cases hev : rExtend r (j - 1) % 2 = 0
    · simp only [ne_eq, hev, not_true_eq_false, and_false, ↓reduceIte]; omega
    · by_cases hm : j ∈ S <;>
        simp only [hj1, hj2, ne_eq, hev, not_false_eq_true, and_self, ↓reduceIte, hm] <;> omega
  have hm2 : (fiberOddSign k r S (j + 1) - rExtend r j) % 2 = 0 := by
    unfold fiberOddSign
    by_cases hlt : j < k
    · have hc : 1 ≤ j + 1 ∧ j + 1 ≤ k := ⟨by omega, by omega⟩
      have hsub : j + 1 - 1 = j := by omega
      rw [hsub]
      by_cases hev : rExtend r j % 2 = 0
      · simp only [ne_eq, hev, not_true_eq_false, and_false, ↓reduceIte]; omega
      · by_cases hm : j + 1 ∈ S <;>
          simp only [hc.1, hc.2, ne_eq, hev, not_false_eq_true, and_self, ↓reduceIte, hm] <;> omega
    · have hjk : j = k := by omega
      subst j
      simp [rExtend_def]
  omega

private def fiberGraph (k : ℕ) (r : Fin k → ℤ)
    (S : {S : Finset ℕ // S ∈ (rankChoiceSet k r).powerset}) : TwoModGraph :=
  TwoModGraph.ofCoords k
    (decide (0 ∈ S.1))
    (fun j ↦ if 1 ≤ j ∧ j ≤ k then Int.toNat (fiberEvenDiff k r S.1 j) else 0)
    (fun j ↦ if 1 ≤ j ∧ j ≤ k then Int.toNat (-fiberEvenDiff k r S.1 j) else 0)
    (fun j ↦ decide (1 ≤ j ∧ j ≤ k ∧ fiberOddSign k r S.1 j = 1))
    (fun j ↦ decide (1 ≤ j ∧ j ≤ k ∧ fiberOddSign k r S.1 j = -1))
    (by
      intro hd1
      simp only [decide_eq_true_eq] at hd1
      have h0mem : 0 ∈ rankChoiceSet k r := (Finset.mem_powerset.mp S.2) hd1
      unfold rankChoiceSet at h0mem
      rw [Finset.mem_union] at h0mem
      have hk_r0 : ∃ hk : 0 < k, r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = 0 := by
        rcases h0mem with hL | hR
        · by_contra hnot; simp [hnot] at hL
        · rw [Finset.mem_filter, Finset.mem_Icc] at hR; omega
      obtain ⟨hk, hr0⟩ := hk_r0
      have h1k : 1 ≤ k := by omega
      have hrExt_km1 : rExtend r (k - 1) = 0 := by simp [rExtend_def, hk, hr0]
      have hrExt_k : rExtend r k = 0 := by simp [rExtend_def]
      have ho_k : fiberOddSign k r S.1 k = 0 := by
        unfold fiberOddSign; simp [hrExt_km1]
      have ho_kp1 : fiberOddSign k r S.1 (k + 1) = 0 := by
        unfold fiberOddSign
        simp
      have he_k : fiberEvenDiff k r S.1 k = 0 := by
        have h2 := two_mul_fiberEvenDiff r S.1 h1k (le_refl k)
        omega
      refine ⟨hk, ?_, ?_, ?_, ?_⟩ <;> simp [h1k, he_k, ho_k])

private theorem durfee_fiberGraph {k : ℕ} (r : Fin k → ℤ)
    (S : {S : Finset ℕ // S ∈ (rankChoiceSet k r).powerset}) :
    (fiberGraph k r S).durfee = k :=
  TwoModGraph.durfee_ofCoords _ _ _ _ _ _ _

private theorem durfeeOne_fiberGraph {k : ℕ} (r : Fin k → ℤ)
    (S : {S : Finset ℕ // S ∈ (rankChoiceSet k r).powerset}) :
    (fiberGraph k r S).durfeeOne = decide (0 ∈ S.1) :=
  TwoModGraph.durfeeOne_ofCoords _ _ _ _ _ _ _

private theorem rightOdd_fiberGraph {k : ℕ} (r : Fin k → ℤ)
    (S : {S : Finset ℕ // S ∈ (rankChoiceSet k r).powerset}) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ k) :
    (fiberGraph k r S).rightOdd j = decide (1 ≤ j ∧ j ≤ k ∧ fiberOddSign k r S.1 j = 1) :=
  TwoModGraph.rightOdd_ofCoords _ _ _ _ _ _ _ hj1 hj2

private theorem bottomOdd_fiberGraph {k : ℕ} (r : Fin k → ℤ)
    (S : {S : Finset ℕ // S ∈ (rankChoiceSet k r).powerset}) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ k) :
    (fiberGraph k r S).bottomOdd j = decide (1 ≤ j ∧ j ≤ k ∧ fiberOddSign k r S.1 j = -1) :=
  TwoModGraph.bottomOdd_ofCoords _ _ _ _ _ _ _ hj1 hj2

/-- Exact bijection between the powerset of `rankChoiceSet k r` and the fiber of basis 2-modular
Ferrers graphs with successive rank vector `(k, r)`. -/
def rankFiberEquiv (k : ℕ) (r : Fin k → ℤ) :
    {S : Finset ℕ // S ∈ (rankChoiceSet k r).powerset} ≃
      {g : TwoModGraph //
        g.IsBasis2Mod ∧
          ∃ hd : g.durfee = k, ∀ i : Fin k, g.succRank2Mod (i.cast hd.symm) = r i} where
  toFun S :=
    ⟨fiberGraph k r S, by
      set g := fiberGraph k r S
      have hgd : g.durfee = k := TwoModGraph.durfee_ofCoords _ _ _ _ _ _ _
      refine ⟨?_, hgd, fun i ↦ ?_⟩
      · rw [TwoModGraph.isBasis2Mod_iff_coords]
        intro j hj
        rw [hgd, Finset.mem_Icc] at hj
        dsimp only [g, fiberGraph]
        rw [TwoModGraph.rightEvenMult_ofCoords _ _ _ _ _ _ _ hj.1 hj.2,
          TwoModGraph.bottomEvenMult_ofCoords _ _ _ _ _ _ _ hj.1 hj.2,
          TwoModGraph.rightOdd_ofCoords _ _ _ _ _ _ _ hj.1 hj.2,
          TwoModGraph.bottomOdd_ofCoords _ _ _ _ _ _ _ hj.1 hj.2]
        simp only [hj.1, hj.2, and_self, ↓reduceIte, true_and]
        refine ⟨by omega, ?_⟩
        by_cases h1 : fiberOddSign k r S.1 j = 1
        · right; simp [h1]
        · left; simp [h1]
      · rw [TwoModGraph.succRank2Mod_eq_coords]
        simp only [Fin.val_cast, hgd]
        have ho_diff : ∀ j ∈ Finset.Icc 1 k,
            ((if g.rightOdd j then (1 : ℤ) else 0) -
              (if g.bottomOdd j then (1 : ℤ) else 0)) = fiberOddSign k r S.1 j := by
          intro j hj
          rw [Finset.mem_Icc] at hj
          change ((if (fiberGraph k r S).rightOdd j then (1 : ℤ) else 0) -
            (if (fiberGraph k r S).bottomOdd j then (1 : ℤ) else 0)) = fiberOddSign k r S.1 j
          rw [rightOdd_fiberGraph r S hj.1 hj.2, bottomOdd_fiberGraph r S hj.1 hj.2]
          unfold fiberOddSign
          by_cases ho : rExtend r (j - 1) % 2 ≠ 0
          · by_cases hm : j ∈ S.1 <;> simp [hj.1, hj.2, ho, hm]
          · simp [hj.1, hj.2, ho]
        have he_diff : ∀ j ∈ Finset.Icc 1 k,
            ((g.rightEvenMult j : ℤ) - g.bottomEvenMult j) = fiberEvenDiff k r S.1 j := by
          intro j hj
          rw [Finset.mem_Icc] at hj
          dsimp only [g, fiberGraph]
          rw [TwoModGraph.rightEvenMult_ofCoords _ _ _ _ _ _ _ hj.1 hj.2,
            TwoModGraph.bottomEvenMult_ofCoords _ _ _ _ _ _ _ hj.1 hj.2]
          simp only [hj.1, hj.2, and_self, ↓reduceIte]
          omega
        have hterm : ∀ j ∈ Finset.Icc (i.1 + 1) k,
            (2 * ((g.rightEvenMult j : ℤ) - g.bottomEvenMult j) +
              2 * ((if g.rightOdd j then (1 : ℤ) else 0) -
                (if g.bottomOdd j then (1 : ℤ) else 0))) =
            (rExtend r (j - 1) + fiberOddSign k r S.1 j) -
              (rExtend r j + fiberOddSign k r S.1 (j + 1)) := by
          intro j hj
          rw [Finset.mem_Icc] at hj
          have hj_all : j ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, hj.2⟩
          rw [he_diff j hj_all, ho_diff j hj_all, two_mul_fiberEvenDiff r S.1 (by omega) hj.2]
          ring
        rw [Finset.sum_congr rfl hterm]
        have htel : ∀ m : ℕ, i.1 ≤ m → m ≤ k →
            (∑ j ∈ Finset.Icc (i.1 + 1) m,
              ((rExtend r (j - 1) + fiberOddSign k r S.1 j) -
                (rExtend r j + fiberOddSign k r S.1 (j + 1)))) =
            (rExtend r i.1 + fiberOddSign k r S.1 (i.1 + 1)) -
              (rExtend r m + fiberOddSign k r S.1 (m + 1)) := by
          intro m
          induction m with
          | zero =>
            intro him _
            have hi0 : i.1 = 0 := by omega
            rw [hi0]
            simp
          | succ m ih =>
            intro him hmk
            by_cases heq : i.1 = m + 1
            · rw [heq]; simp
            · have hIcc : Finset.Icc (i.1 + 1) (m + 1) =
                  insert (m + 1) (Finset.Icc (i.1 + 1) m) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hIcc, Finset.sum_insert (by simp), ih (by omega) (by omega)]
              simp only [Nat.add_sub_cancel]; ring
        rw [htel k (le_of_lt i.2) (le_refl k)]
        have hi_mem : i.1 + 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [ho_diff (i.1 + 1) hi_mem]
        have hrk : rExtend r k = 0 := by simp [rExtend_def]
        have hok : fiberOddSign k r S.1 (k + 1) = 0 := by
          unfold fiberOddSign
          simp
        have hri : rExtend r i.1 = r i := by simp [rExtend_def, i.2]
        rw [hrk, hok, hri]; ring⟩
  invFun g :=
    ⟨(if g.1.durfeeOne then {0} else ∅) ∪
      ((Finset.Icc 1 k).filter fun j ↦ g.1.rightOdd j = true), by
      rw [Finset.mem_powerset]
      intro x hx
      rw [Finset.mem_union] at hx
      obtain ⟨hbasis, hgd, hgr⟩ := g.2
      unfold rankChoiceSet
      rw [Finset.mem_union]
      rcases hx with hx0 | hxj
      · left
        cases hd1 : g.1.durfeeOne
        · simp [hd1] at hx0
        · simp only [hd1, ↓reduceIte, Finset.mem_singleton] at hx0
          subst hx0
          obtain ⟨hhk, heRk, heBk, hoRk, hoBk⟩ := g.1.durfeeOne_implies_last_zero hd1
          rw [hgd] at hhk heRk heBk hoRk hoBk
          have hr_last := hgr ⟨k - 1, Nat.sub_lt hhk Nat.one_pos⟩
          rw [TwoModGraph.succRank2Mod_eq_coords] at hr_last
          simp only [Fin.val_cast, hgd, Nat.sub_add_cancel hhk, Finset.Icc_self,
            Finset.sum_singleton, heRk, heBk, hoRk, hoBk, Bool.false_eq_true, ↓reduceIte] at hr_last
          have h0 : ∃ hk : 0 < k, r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = 0 :=
            ⟨hhk, by linarith⟩
          simp [h0]
      · right
        rw [Finset.mem_filter, Finset.mem_Icc] at hxj ⊢
        refine ⟨hxj.1, ?_⟩
        have hmod := graphOddSign_mod_two hgd hgr x hxj.1.1 (by omega)
        have hb := (g.1.isBasis2Mod_iff_coords).mp hbasis x
          (Finset.mem_Icc.mpr ⟨hxj.1.1, by omega⟩)
        have hbo : g.1.bottomOdd x = false := by
          rcases hb.2 with h0 | h0
          · rw [hxj.2] at h0; exact Bool.noConfusion h0
          · exact h0
        have hc : 1 ≤ x ∧ x ≤ g.1.durfee := ⟨hxj.1.1, by omega⟩
        simp only [graphOddSign_def, hc, and_self, ↓reduceIte, hxj.2, hbo,
          Bool.false_eq_true, sub_zero] at hmod
        omega⟩
  left_inv S := by
    apply Subtype.ext
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    have hsub := Finset.mem_powerset.mp S.2
    constructor
    · rintro (hx0 | ⟨⟨hx1, hx2⟩, hro⟩)
      · simp only [durfeeOne_fiberGraph, decide_eq_true_eq] at hx0
        by_cases h0 : 0 ∈ S.1
        · simp only [h0, ↓reduceIte, Finset.mem_singleton] at hx0
          rwa [hx0]
        · simp [h0] at hx0
      · dsimp only [fiberGraph] at hro
        rw [TwoModGraph.rightOdd_ofCoords _ _ _ _ _ _ _ hx1 hx2] at hro
        simp only [hx1, hx2, true_and, decide_eq_true_eq, fiberOddSign] at hro
        split_ifs at hro with hc hm <;> first | exact hm | omega
    · intro hxS
      have hxc := hsub hxS
      unfold rankChoiceSet at hxc
      rw [Finset.mem_union] at hxc
      rcases hxc with hx0 | hxj
      · left
        have hx_eq : x = 0 := by
          split_ifs at hx0 with h0
          · exact Finset.mem_singleton.mp hx0
          · exact False.elim (Finset.notMem_empty x hx0)
        subst hx_eq
        simp [durfeeOne_fiberGraph, hxS]
      · right
        rw [Finset.mem_filter, Finset.mem_Icc] at hxj
        refine ⟨hxj.1, ?_⟩
        dsimp only [fiberGraph]
        rw [TwoModGraph.rightOdd_ofCoords _ _ _ _ _ _ _ hxj.1.1 hxj.1.2]
        simp [hxj.1.1, hxj.1.2, fiberOddSign, hxj.2, hxS]
  right_inv g := by
    apply Subtype.ext
    obtain ⟨hbasis, hgd, hgr⟩ := g.2
    let Sg : Finset ℕ := (if g.1.durfeeOne then {0} else ∅) ∪
      ((Finset.Icc 1 k).filter fun j ↦ g.1.rightOdd j = true)
    have ho_eq : ∀ j ∈ Finset.Icc 1 k, fiberOddSign k r Sg j = graphOddSign g.1 j := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hb := (g.1.isBasis2Mod_iff_coords).mp hbasis j
        (Finset.mem_Icc.mpr ⟨hj.1, by omega⟩)
      have hmod := graphOddSign_mod_two hgd hgr j hj.1 (by omega)
      have hc : 1 ≤ j ∧ j ≤ g.1.durfee := ⟨hj.1, by omega⟩
      unfold fiberOddSign
      simp only [graphOddSign_def, hc, and_self, ↓reduceIte] at hmod ⊢
      by_cases hev : rExtend r (j - 1) % 2 = 0
      · simp only [ne_eq, hev, not_true_eq_false, and_false, ↓reduceIte]
        cases hro : g.1.rightOdd j <;> cases hbo : g.1.bottomOdd j
        · simp
        · simp only [hro, hbo, Bool.false_eq_true, ↓reduceIte, zero_sub] at hmod; omega
        · simp only [hro, hbo, Bool.false_eq_true, ↓reduceIte, sub_zero] at hmod; omega
        · rcases hb.2 with h0 | h0
          · rw [hro] at h0; exact Bool.noConfusion h0
          · rw [hbo] at h0; exact Bool.noConfusion h0
      · have hjSg : j ∈ Sg ↔ g.1.rightOdd j = true := by
          simp only [Sg, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
          have hnot0 : j ∉ (if g.1.durfeeOne then ({0} : Finset ℕ) else ∅) := by
            cases g.1.durfeeOne <;> simp only [↓reduceIte, Bool.false_eq_true,
              Finset.mem_singleton, Finset.notMem_empty, not_false_eq_true]
            omega
          simp [hnot0, hj.1, hj.2]
        cases hro : g.1.rightOdd j <;> cases hbo : g.1.bottomOdd j
        · simp only [hro, hbo, Bool.false_eq_true, ↓reduceIte, sub_self] at hmod; omega
        · simp [hjSg, hro, hj.2, hev]
        · simp [hjSg, hro, hj.2, hev]
        · rcases hb.2 with h0 | h0
          · rw [hro] at h0; exact Bool.noConfusion h0
          · rw [hbo] at h0; exact Bool.noConfusion h0
    have he_eq : ∀ j ∈ Finset.Icc 1 k,
        fiberEvenDiff k r Sg j = (g.1.rightEvenMult j : ℤ) - g.1.bottomEvenMult j := by
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have h1 := two_mul_fiberEvenDiff r Sg hj'.1 hj'.2
      have h2 := graph_evenDiff_eq hgd hgr hj'.1 hj'.2
      have ho1 := ho_eq j hj
      have ho2 : fiberOddSign k r Sg (j + 1) = graphOddSign g.1 (j + 1) := by
        by_cases hlt : j < k
        · exact ho_eq (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        · have hjk : j = k := by omega
          subst j
          unfold fiberOddSign
          simp [graphOddSign_def, hgd]
      linarith
    dsimp only
    apply TwoModGraph.ext_coords
    · exact (durfee_fiberGraph r _).trans hgd.symm
    · rw [durfeeOne_fiberGraph]
      have h0Sg : 0 ∈ Sg ↔ g.1.durfeeOne = true := by
        simp only [Sg, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        cases g.1.durfeeOne <;> simp
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact h0Sg
    · intro j hj
      rw [durfee_fiberGraph] at hj
      have hj' := Finset.mem_Icc.mp hj
      have hb := (g.1.isBasis2Mod_iff_coords).mp hbasis j
        (Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩)
      have he := he_eq j hj
      dsimp only [Sg] at he
      dsimp only [fiberGraph]
      rw [TwoModGraph.rightEvenMult_ofCoords _ _ _ _ _ _ _ hj'.1 hj'.2]
      simp only [hj'.1, hj'.2, and_self, ↓reduceIte, he]
      rcases hb.1 with h0 | h0 <;> omega
    · intro j hj
      rw [durfee_fiberGraph] at hj
      have hj' := Finset.mem_Icc.mp hj
      have hb := (g.1.isBasis2Mod_iff_coords).mp hbasis j
        (Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩)
      have he := he_eq j hj
      dsimp only [Sg] at he
      dsimp only [fiberGraph]
      rw [TwoModGraph.bottomEvenMult_ofCoords _ _ _ _ _ _ _ hj'.1 hj'.2]
      simp only [hj'.1, hj'.2, and_self, ↓reduceIte, he]
      rcases hb.1 with h0 | h0 <;> omega
    · intro j hj
      rw [durfee_fiberGraph] at hj
      have hj' := Finset.mem_Icc.mp hj
      have hb := (g.1.isBasis2Mod_iff_coords).mp hbasis j
        (Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩)
      have ho := ho_eq j hj
      have hc : 1 ≤ j ∧ j ≤ g.1.durfee := ⟨hj'.1, by omega⟩
      simp only [graphOddSign_def, hc, and_self, ↓reduceIte] at ho
      dsimp only [Sg] at ho
      dsimp only [fiberGraph]
      rw [TwoModGraph.rightOdd_ofCoords _ _ _ _ _ _ _ hj'.1 hj'.2]
      cases hro : g.1.rightOdd j <;> cases hbo : g.1.bottomOdd j
      · simp only [hro, hbo, Bool.false_eq_true, ↓reduceIte] at ho; simp [hj'.1, hj'.2, ho]
      · simp only [hro, hbo, Bool.false_eq_true, ↓reduceIte] at ho; simp [hj'.1, hj'.2, ho]
      · simp only [hro, hbo, Bool.false_eq_true, ↓reduceIte] at ho; simp [hj'.1, hj'.2, ho]
      · rcases hb.2 with h0 | h0
        · rw [hro] at h0; exact Bool.noConfusion h0
        · rw [hbo] at h0; exact Bool.noConfusion h0
    · intro j hj
      rw [durfee_fiberGraph] at hj
      have hj' := Finset.mem_Icc.mp hj
      have hb := (g.1.isBasis2Mod_iff_coords).mp hbasis j
        (Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩)
      have ho := ho_eq j hj
      have hc : 1 ≤ j ∧ j ≤ g.1.durfee := ⟨hj'.1, by omega⟩
      simp only [graphOddSign_def, hc, and_self, ↓reduceIte] at ho
      dsimp only [Sg] at ho
      dsimp only [fiberGraph]
      rw [TwoModGraph.bottomOdd_ofCoords _ _ _ _ _ _ _ hj'.1 hj'.2]
      cases hro : g.1.rightOdd j <;> cases hbo : g.1.bottomOdd j
      · simp only [hro, hbo, Bool.false_eq_true, ↓reduceIte] at ho; simp [hj'.1, hj'.2, ho]
      · simp only [hro, hbo, Bool.false_eq_true, ↓reduceIte] at ho; simp [hj'.1, hj'.2, ho]
      · simp only [hro, hbo, Bool.false_eq_true, ↓reduceIte] at ho; simp [hj'.1, hj'.2, ho]
      · rcases hb.2 with h0 | h0
        · rw [hro] at h0; exact Bool.noConfusion h0
        · rw [hbo] at h0; exact Bool.noConfusion h0

/-- Exact cardinality of the fiber of basis partitions in $P_{o,d}$ with successive rank vector
`r : Fin k → ℤ`: equals `2 ^ (minBasisOfRankVector k r).ones.card`. -/
theorem card_rankFiber (k : ℕ) (r : Fin k → ℤ) :
    Nat.card
      {g : TwoModGraph //
        g.IsBasis2Mod ∧
          ∃ hd : g.durfee = k, ∀ i : Fin k, g.succRank2Mod (i.cast hd.symm) = r i} =
      2 ^ (minBasisOfRankVector k r).ones.card := by
  rw [← Nat.card_congr (rankFiberEquiv k r), Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_powerset, card_rankChoiceSet_eq_ones_card]

end Papers.arxiv_2507_14734
