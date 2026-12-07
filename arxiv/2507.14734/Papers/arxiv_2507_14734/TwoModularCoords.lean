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

public import Papers.arxiv_2507_14734.TwoModularGraph
public import Papers.arxiv_2507_14734.RankVectors
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Durfee-Coordinate Decomposition and Reconstruction for 2-Modular Ferrers Graphs

Defines the canonical Durfee coordinates `(k, durfeeOne, rightEvenMult, bottomEvenMult,
rightOdd, bottomOdd)` of a `TwoModGraph`, proves coordinate characterizations of `IsBasis2Mod`,
`sig2Mod`, `lsig2Mod`, `ones.card`, `size`, `succRank2Mod`, and `rankDiff2Mod_eq`, and constructs
the inverse coordinate builder `TwoModGraph.ofCoords` together with coordinate extensionality
`TwoModGraph.ext_coords`.

## Main declarations

- `Papers.«arxiv-2507.14734».TwoModGraph.durfeeOne`, `rightOdd`, `bottomOdd`,
  `rightEvenMult`, `bottomEvenMult`: Durfee coordinates of a 2-modular Ferrers graph.
- `Papers.«arxiv-2507.14734».TwoModGraph.mem_ones_iff_coords`, `isBasis2Mod_iff_coords`,
  `size_add_durfeeOne_eq_coords`, `succRank2Mod_eq_coords`, `rankDiff2Mod_eq`: coordinate
  identities for corners, basis condition, size, and successive ranks.
- `Papers.«arxiv-2507.14734».TwoModGraph.ValidCoords`, `ofCoords`, `ext_coords`: reconstruction
  of a 2-modular Ferrers graph from valid Durfee coordinates and uniqueness by coordinates.

## Source correspondence

Supports Section 9 (`eq:9.1`–`eq:9.16`, `thm:9`–`thm:13`) of K. Alladi, *Basis partitions and
their signature* (`arXiv:2507.14734v2`).

## Formalization notes

None in this coordinate module; see `Papers/arxiv-2507.14734/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2507_14734

open Finset

namespace TwoModGraph

private theorem rowLen_durfeeRightArm_eq_colLen (μ : YoungDiagram) (c : ℕ) :
    μ.durfeeRightArm.rowLen c = μ.colLen (μ.durfee + c) := by
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    have hmem : (c, μ.colLen (μ.durfee + c)) ∈ μ.durfeeRightArm := by
      rw [YoungDiagram.mem_iff_lt_rowLen]; omega
    rw [YoungDiagram.mem_durfeeRightArm, YoungDiagram.mem_iff_lt_colLen] at hmem
    dsimp only at hmem; omega
  · by_contra hgt; push Not at hgt
    have hmem : (μ.durfeeRightArm.rowLen c, μ.durfee + c) ∈ μ := by
      rw [YoungDiagram.mem_iff_lt_colLen]; omega
    have hmem' : (c, μ.durfeeRightArm.rowLen c) ∈ μ.durfeeRightArm := by
      rw [YoungDiagram.mem_durfeeRightArm]; exact hmem
    rw [YoungDiagram.mem_iff_lt_rowLen] at hmem'
    omega

private theorem card_filter_range_getD_eq_count (M : List ℕ) (j : ℕ) :
    ((Finset.range M.length).filter fun idx ↦ M.getD idx 0 = j).card = M.count j := by
  rw [List.count_eq_length_filter]
  have hMmap : M = (List.range M.length).map fun idx ↦ M.getD idx 0 := by
    apply List.ext_getElem
    · simp
    · intro idx hidx _
      simp only [List.getElem_map, List.getElem_range]
      exact (List.getD_eq_getElem _ _ hidx).symm
  conv_rhs => rw [hMmap, List.filter_map, List.length_map]
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
  congr 1; ext idx; simp

/-- Whether the bottom-right corner `(k - 1, k - 1)` of the Durfee square holds entry `1`. -/
def durfeeOne (g : TwoModGraph) : Bool :=
  decide (0 < g.durfee ∧ (g.durfee - 1, g.durfee - 1) ∈ g.ones)

theorem durfeeOne_eq_true (g : TwoModGraph) :
    g.durfeeOne = true ↔ 0 < g.durfee ∧ (g.durfee - 1, g.durfee - 1) ∈ g.ones := by
  simp [durfeeOne]

theorem durfeeOne_conjugate (g : TwoModGraph) : g.conjugate.durfeeOne = g.durfeeOne := by
  rw [Bool.eq_iff_iff, durfeeOne_eq_true, durfeeOne_eq_true, durfee_conjugate, conjugate_ones]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨hk, ⟨d, hd, hdeq⟩⟩
    have : d = (g.durfee - 1, g.durfee - 1) := by simpa using congrArg Prod.swap hdeq
    exact ⟨hk, this ▸ hd⟩
  · rintro ⟨hk, h⟩
    exact ⟨hk, ⟨(g.durfee - 1, g.durfee - 1), h, rfl⟩⟩

/-- Whether an odd column of length `j` (size `2*j - 1`) occurs to the right of `D(g)`. -/
def rightOdd (g : TwoModGraph) (j : ℕ) : Bool :=
  decide (1 ≤ j ∧ j ≤ g.durfee ∧ g.durfee < g.diagram.rowLen (j - 1) ∧
    (j - 1, g.diagram.rowLen (j - 1) - 1) ∈ g.ones)

theorem rightOdd_eq_true (g : TwoModGraph) (j : ℕ) :
    g.rightOdd j = true ↔
      1 ≤ j ∧ j ≤ g.durfee ∧ g.durfee < g.diagram.rowLen (j - 1) ∧
        (j - 1, g.diagram.rowLen (j - 1) - 1) ∈ g.ones := by
  simp [rightOdd]

/-- Whether an odd row of length `j` (size `2*j - 1`) occurs below `D(g)`. -/
def bottomOdd (g : TwoModGraph) (j : ℕ) : Bool :=
  g.conjugate.rightOdd j

theorem bottomOdd_def (g : TwoModGraph) (j : ℕ) : g.bottomOdd j = g.conjugate.rightOdd j := by
  rfl

theorem bottomOdd_eq_true (g : TwoModGraph) (j : ℕ) :
    g.bottomOdd j = true ↔
      1 ≤ j ∧ j ≤ g.durfee ∧ g.durfee < g.diagram.colLen (j - 1) ∧
        (g.diagram.colLen (j - 1) - 1, j - 1) ∈ g.ones := by
  rw [bottomOdd, rightOdd_eq_true, durfee_conjugate, conjugate_diagram,
    YoungDiagram.rowLen_transpose, conjugate_ones]
  have hmem : (j - 1, g.diagram.colLen (j - 1) - 1) ∈ g.ones.image Prod.swap ↔
      (g.diagram.colLen (j - 1) - 1, j - 1) ∈ g.ones := by
    simp only [Finset.mem_image]
    exact ⟨fun ⟨d, hd, heq⟩ ↦ by
      have : d = (g.diagram.colLen (j - 1) - 1, j - 1) := by
        simpa using congrArg Prod.swap heq
      rwa [← this],
      fun h ↦ ⟨(g.diagram.colLen (j - 1) - 1, j - 1), h, rfl⟩⟩
  simp [hmem]

/-- Number of all-twos columns of length `j` (size `2*j`) to the right of `D(g)`. -/
def rightEvenMult (g : TwoModGraph) (j : ℕ) : ℕ :=
  rightColMult g.diagram j - if g.rightOdd j then 1 else 0

theorem rightEvenMult_def (g : TwoModGraph) (j : ℕ) :
    g.rightEvenMult j = rightColMult g.diagram j - if g.rightOdd j then 1 else 0 := by
  rfl

/-- Number of all-twos rows of length `j` (size `2*j`) below `D(g)`. -/
def bottomEvenMult (g : TwoModGraph) (j : ℕ) : ℕ :=
  bottomRowMult g.diagram j - if g.bottomOdd j then 1 else 0

theorem bottomEvenMult_def (g : TwoModGraph) (j : ℕ) :
    g.bottomEvenMult j = bottomRowMult g.diagram j - if g.bottomOdd j then 1 else 0 := by
  rfl

theorem rightColMult_pos_of_rightOdd (g : TwoModGraph) {j : ℕ} (h : g.rightOdd j = true) :
    0 < rightColMult g.diagram j := by
  rw [rightOdd_eq_true] at h
  obtain ⟨hj1, hjk, hgt, hone⟩ := h
  have hcor : YoungDiagram.IsCorner g.diagram (j - 1, g.diagram.rowLen (j - 1) - 1) :=
    (YoungDiagram.mem_corners).mp (g.ones_subset hone)
  have hcol : g.diagram.colLen (g.diagram.rowLen (j - 1) - 1) = j := by
    have := hcor.colLen_eq_fst_add_one; dsimp only at this; omega
  let t := g.diagram.rowLen (j - 1) - 1 - g.durfee
  have hrt : g.diagram.durfeeRightArm.rowLen t = j := by
    rw [rowLen_durfeeRightArm_eq_colLen]
    have heq : g.diagram.durfee + t = g.diagram.rowLen (j - 1) - 1 := by
      rw [← durfee_def]; omega
    rw [heq, hcol]
  have ht_lt : t < g.diagram.durfeeRightArm.rowLens.length := by
    rw [YoungDiagram.length_rowLens, ← YoungDiagram.mem_iff_lt_colLen,
      YoungDiagram.mem_iff_lt_rowLen, hrt]
    omega
  rw [rightColMult_def, List.count_pos_iff]
  have hget : g.diagram.durfeeRightArm.rowLens[t] = j := by
    rw [YoungDiagram.get_rowLens, hrt]
  rw [← hget]
  exact List.getElem_mem ht_lt

theorem bottomRowMult_pos_of_bottomOdd (g : TwoModGraph) {j : ℕ} (h : g.bottomOdd j = true) :
    0 < bottomRowMult g.diagram j := by
  have hc := rightColMult_pos_of_rightOdd g.conjugate h
  rwa [rightColMult_def, conjugate_diagram, YoungDiagram.durfeeRightArm_transpose,
    ← bottomRowMult_def] at hc

theorem rightColMult_eq_even_add_odd (g : TwoModGraph) (j : ℕ) :
    rightColMult g.diagram j = g.rightEvenMult j + if g.rightOdd j then 1 else 0 := by
  rw [rightEvenMult_def]
  cases h : g.rightOdd j
  · simp
  · have hpos := rightColMult_pos_of_rightOdd g h
    simp only [↓reduceIte]
    omega

theorem bottomRowMult_eq_even_add_odd (g : TwoModGraph) (j : ℕ) :
    bottomRowMult g.diagram j = g.bottomEvenMult j + if g.bottomOdd j then 1 else 0 := by
  rw [bottomEvenMult_def]
  cases h : g.bottomOdd j
  · simp
  · have hpos := bottomRowMult_pos_of_bottomOdd g h
    simp only [↓reduceIte]
    omega

theorem durfeeOne_implies_last_zero (g : TwoModGraph) (h : g.durfeeOne = true) :
    0 < g.durfee ∧ g.rightEvenMult g.durfee = 0 ∧ g.bottomEvenMult g.durfee = 0 ∧
      g.rightOdd g.durfee = false ∧ g.bottomOdd g.durfee = false := by
  rw [durfeeOne_eq_true] at h
  obtain ⟨hk, hone⟩ := h
  have hcor : YoungDiagram.IsCorner g.diagram (g.durfee - 1, g.durfee - 1) :=
    (YoungDiagram.mem_corners).mp (g.ones_subset hone)
  have hrl : g.diagram.rowLen (g.durfee - 1) = g.durfee := by
    have := hcor.rowLen_eq_snd_add_one; dsimp only at this; omega
  have hcl : g.diagram.colLen (g.durfee - 1) = g.durfee := by
    have := hcor.colLen_eq_fst_add_one; dsimp only at this; omega
  have hR0 : g.diagram.durfeeRightArm.colLen (g.durfee - 1) = 0 := by
    have := rowLen_eq_durfee_add_rightArm_colLen g.diagram (i := g.durfee - 1)
      (by rw [← durfee_def]; omega)
    rw [← durfee_def] at this
    omega
  have hB0 : g.diagram.durfeeBottomLeg.colLen (g.durfee - 1) = 0 := by
    have := colLen_eq_durfee_add_bottomLeg_colLen g.diagram (i := g.durfee - 1)
      (by rw [← durfee_def]; omega)
    rw [← durfee_def] at this
    omega
  have hmR0 : rightColMult g.diagram g.durfee = 0 := by
    have hsub := colLen_sub_colLen_succ g.diagram.durfeeRightArm (g.durfee - 1)
    have heq : g.durfee - 1 + 1 = g.durfee := by omega
    rw [heq, hR0] at hsub
    rw [rightColMult_def]
    omega
  have hmB0 : bottomRowMult g.diagram g.durfee = 0 := by
    have hsub := colLen_sub_colLen_succ g.diagram.durfeeBottomLeg (g.durfee - 1)
    have heq : g.durfee - 1 + 1 = g.durfee := by omega
    rw [heq, hB0] at hsub
    rw [bottomRowMult_def]
    omega
  have hrO : g.rightOdd g.durfee = false := by
    rw [Bool.eq_false_iff]; intro ht
    have := rightColMult_pos_of_rightOdd g ht; omega
  have hbO : g.bottomOdd g.durfee = false := by
    rw [Bool.eq_false_iff]; intro ht
    have := bottomRowMult_pos_of_bottomOdd g ht; omega
  refine ⟨hk, ?_, ?_, hrO, hbO⟩
  · rw [rightEvenMult_def, hmR0]; simp
  · rw [bottomEvenMult_def, hmB0]; simp

theorem mem_rightArmColSizes_iff (g : TwoModGraph) (s : ℕ) :
    s ∈ g.rightArmColSizes ↔
      ∃ j ∈ Finset.Icc 1 g.durfee,
        (s = 2 * j ∧ 0 < g.rightEvenMult j) ∨ (s = 2 * j - 1 ∧ g.rightOdd j = true) := by
  rw [rightArmColSizes_def, Finset.mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [Finset.mem_range] at hc
    set j := g.diagram.colLen (g.durfee + c) with hj_def
    have hj_eq : j = g.diagram.durfeeRightArm.rowLen c := by
      rw [hj_def, durfee_def, rowLen_durfeeRightArm_eq_colLen]
    have hj1 : 1 ≤ j := by
      rw [hj_eq, ← YoungDiagram.get_rowLens (h := hc)]
      exact YoungDiagram.pos_of_mem_rowLens _ _ (List.getElem_mem hc)
    have hjk : j ≤ g.durfee := by
      rw [hj_eq, durfee_def]
      exact (g.diagram.durfeeRightArm.rowLen_anti 0 c (Nat.zero_le _)).trans
        g.diagram.durfeeRightArm_rowLen_zero_le
    refine ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjk⟩, ?_⟩
    have hcs := g.colSize_add_one_indicator (g.durfee + c)
    rw [← hj_def] at hcs
    by_cases hone : (j - 1, g.durfee + c) ∈ g.ones
    · right
      simp only [hone, ↓reduceIte] at hcs
      have hcor : YoungDiagram.IsCorner g.diagram (j - 1, g.durfee + c) :=
        (YoungDiagram.mem_corners).mp (g.ones_subset hone)
      have hrl := hcor.rowLen_eq_snd_add_one
      dsimp only at hrl
      refine ⟨by omega, (g.rightOdd_eq_true j).mpr ⟨hj1, hjk, by omega, ?_⟩⟩
      simpa [hrl] using hone
    · left
      simp only [hone, ↓reduceIte, add_zero] at hcs
      refine ⟨by omega, ?_⟩
      have hmult := g.rightColMult_eq_even_add_odd j
      have hcnt_pos : 0 < rightColMult g.diagram j := by
        rw [rightColMult_def, List.count_pos_iff]
        have hget : g.diagram.durfeeRightArm.rowLens[c] = j := by
          rw [YoungDiagram.get_rowLens, hj_eq]
        rw [← hget]
        exact List.getElem_mem hc
      cases hro : g.rightOdd j
      · simp only [hro, Bool.false_eq_true, ↓reduceIte, add_zero] at hmult
        omega
      · rw [rightOdd_eq_true] at hro
        have hcor : YoungDiagram.IsCorner g.diagram (j - 1, g.diagram.rowLen (j - 1) - 1) :=
          (YoungDiagram.mem_corners).mp (g.ones_subset hro.2.2.2)
        have hc_lt : g.durfee + c < g.diagram.rowLen (j - 1) - 1 := by
          have hmem_c : (j - 1, g.durfee + c) ∈ g.diagram := by
            rw [YoungDiagram.mem_iff_lt_colLen, ← hj_def]; omega
          rw [YoungDiagram.mem_iff_lt_rowLen] at hmem_c
          have hne : g.durfee + c ≠ g.diagram.rowLen (j - 1) - 1 := fun heq ↦
            hone (heq ▸ hro.2.2.2)
          omega
        set c' := g.diagram.rowLen (j - 1) - 1 - g.durfee
        have hne_cc' : c ≠ c' := by omega
        have hc'_len : g.diagram.durfeeRightArm.rowLen c' = j := by
          rw [rowLen_durfeeRightArm_eq_colLen]
          have heq' : g.diagram.durfee + c' = g.diagram.rowLen (j - 1) - 1 := by
            rw [← durfee_def]; omega
          rw [heq']
          have := hcor.colLen_eq_fst_add_one; dsimp only at this; omega
        have hc'_lt : c' < g.diagram.durfeeRightArm.rowLens.length := by
          rw [YoungDiagram.length_rowLens, ← YoungDiagram.mem_iff_lt_colLen,
            YoungDiagram.mem_iff_lt_rowLen, hc'_len]
          omega
        have htwo : 2 ≤ rightColMult g.diagram j := by
          rw [rightColMult_def, ← card_filter_range_getD_eq_count]
          set M := g.diagram.durfeeRightArm.rowLens
          have hcard2 : ({c, c'} : Finset ℕ).card ≤
              ((Finset.range M.length).filter fun idx ↦ M.getD idx 0 = j).card := by
            refine Finset.card_le_card fun idx hidx ↦ ?_
            simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
            simp only [Finset.mem_filter, Finset.mem_range]
            rcases hidx with rfl | rfl
            · exact ⟨hc, by rw [List.getD_eq_getElem _ _ hc, YoungDiagram.get_rowLens, hj_eq]⟩
            · exact ⟨hc'_lt, by
                rw [List.getD_eq_getElem _ _ hc'_lt, YoungDiagram.get_rowLens, hc'_len]⟩
          have hp2 : ({c, c'} : Finset ℕ).card = 2 := Finset.card_pair hne_cc'
          omega
        have hro_true : g.rightOdd j = true := (g.rightOdd_eq_true j).mpr hro
        simp only [hro_true, ↓reduceIte] at hmult
        omega
  · rintro ⟨j, hj, ⟨rfl, hmpos⟩ | ⟨rfl, hro⟩⟩
    · rw [Finset.mem_Icc] at hj
      have hmult := g.rightColMult_eq_even_add_odd j
      have hcnt_pos : 0 < rightColMult g.diagram j := by omega
      have hex : ∃ c < g.diagram.durfeeRightArm.rowLens.length,
          g.diagram.durfeeRightArm.rowLen c = j ∧ (j - 1, g.durfee + c) ∉ g.ones := by
        set M := g.diagram.durfeeRightArm.rowLens
        cases hro : g.rightOdd j
        · have hmem : j ∈ M := List.count_pos_iff.mp (by rwa [← rightColMult_def])
          obtain ⟨c, hc, hget⟩ := List.getElem_of_mem hmem
          have hrc : g.diagram.durfeeRightArm.rowLen c = j := by
            rwa [← YoungDiagram.get_rowLens (h := hc)]
          refine ⟨c, hc, hrc, fun hone ↦ ?_⟩
          have hcor := (YoungDiagram.mem_corners).mp (g.ones_subset hone)
          have hrl := hcor.rowLen_eq_snd_add_one; dsimp only at hrl
          have htrue : g.rightOdd j = true :=
            (g.rightOdd_eq_true j).mpr ⟨hj.1, hj.2, by omega, by simpa [hrl] using hone⟩
          rw [hro] at htrue; exact Bool.noConfusion htrue
        · have htwo : 2 ≤ M.count j := by
            rw [← rightColMult_def, hmult]
            simp only [hro, ↓reduceIte]; omega
          have hflt : 2 ≤ ((Finset.range M.length).filter fun idx ↦ M.getD idx 0 = j).card := by
            rwa [card_filter_range_getD_eq_count]
          obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.mp
            (by omega : 1 < ((Finset.range M.length).filter fun idx ↦ M.getD idx 0 = j).card)
          rw [Finset.mem_filter, Finset.mem_range] at hc₁ hc₂
          have hr₁ : g.diagram.durfeeRightArm.rowLen c₁ = j := by
            rw [← YoungDiagram.get_rowLens (h := hc₁.1), ← List.getD_eq_getElem _ _ hc₁.1]
            exact hc₁.2
          have hr₂ : g.diagram.durfeeRightArm.rowLen c₂ = j := by
            rw [← YoungDiagram.get_rowLens (h := hc₂.1), ← List.getD_eq_getElem _ _ hc₂.1]
            exact hc₂.2
          by_cases h1 : (j - 1, g.durfee + c₁) ∈ g.ones
          · refine ⟨c₂, hc₂.1, hr₂, fun h2 ↦ hne ?_⟩
            have hc1 := (YoungDiagram.mem_corners).mp (g.ones_subset h1)
            have hc2 := (YoungDiagram.mem_corners).mp (g.ones_subset h2)
            have := congrArg Prod.snd (hc1.eq_of_fst_eq hc2 rfl)
            dsimp only at this; omega
          · exact ⟨c₁, hc₁.1, hr₁, h1⟩
      obtain ⟨c, hc, hrc, hnot⟩ := hex
      refine ⟨c, Finset.mem_range.mpr hc, ?_⟩
      have hcol : g.diagram.colLen (g.durfee + c) = j := by
        rw [durfee_def, ← rowLen_durfeeRightArm_eq_colLen, hrc]
      have hcs := g.colSize_add_one_indicator (g.durfee + c)
      rw [hcol] at hcs
      simp only [hnot, ↓reduceIte, add_zero] at hcs
      exact hcs
    · rw [Finset.mem_Icc] at hj
      rw [rightOdd_eq_true] at hro
      set c := g.diagram.rowLen (j - 1) - 1 - g.durfee
      have heq_c : g.durfee + c = g.diagram.rowLen (j - 1) - 1 := by omega
      have hcor := (YoungDiagram.mem_corners).mp (g.ones_subset hro.2.2.2)
      have hcol : g.diagram.colLen (g.durfee + c) = j := by
        rw [heq_c]
        have := hcor.colLen_eq_fst_add_one; dsimp only at this; omega
      have hc_lt : c < g.diagram.durfeeRightArm.rowLens.length := by
        rw [YoungDiagram.length_rowLens, ← YoungDiagram.mem_iff_lt_colLen,
          YoungDiagram.mem_durfeeRightArm]
        dsimp only
        rw [← durfee_def, heq_c]
        exact g.diagram.up_left_mem (Nat.zero_le _) (le_refl _) hcor.mem
      refine ⟨c, Finset.mem_range.mpr hc_lt, ?_⟩
      have hone : (j - 1, g.durfee + c) ∈ g.ones := by
        rw [heq_c]
        exact hro.2.2.2
      have hcs := g.colSize_add_one_indicator (g.durfee + c)
      rw [hcol] at hcs
      simp only [hone, ↓reduceIte] at hcs
      omega

theorem mem_bottomLegRowSizes_iff (g : TwoModGraph) (s : ℕ) :
    s ∈ g.bottomLegRowSizes ↔
      ∃ j ∈ Finset.Icc 1 g.durfee,
        (s = 2 * j ∧ 0 < g.bottomEvenMult j) ∨ (s = 2 * j - 1 ∧ g.bottomOdd j = true) := by
  have h := mem_rightArmColSizes_iff g.conjugate s
  have hset : g.conjugate.rightArmColSizes = g.bottomLegRowSizes := by
    rw [rightArmColSizes_def, bottomLegRowSizes_def, conjugate_diagram,
      YoungDiagram.durfeeRightArm_transpose, durfee_conjugate]
    congr 1; ext r; exact colSize_conjugate g _
  rw [hset, durfee_conjugate] at h
  have hev : ∀ j, g.conjugate.rightEvenMult j = g.bottomEvenMult j := fun j ↦ by
    rw [rightEvenMult_def, bottomEvenMult_def, rightColMult_def, bottomRowMult_def,
      conjugate_diagram, YoungDiagram.durfeeRightArm_transpose, bottomOdd]
  simpa only [hev, bottomOdd] using h

/-- Coordinate criterion for basis partitions in $P_{o,d}$ (`IsBasis2Mod`). -/
theorem isBasis2Mod_iff_coords (g : TwoModGraph) :
    g.IsBasis2Mod ↔
      ∀ j ∈ Finset.Icc 1 g.durfee,
        (g.rightEvenMult j = 0 ∨ g.bottomEvenMult j = 0) ∧
          (g.rightOdd j = false ∨ g.bottomOdd j = false) := by
  rw [isBasis2Mod_iff, Finset.disjoint_left]
  constructor
  · intro hdisj j hj
    refine ⟨?_, ?_⟩
    · by_contra h; push Not at h
      have h1 : 2 * j ∈ g.rightArmColSizes :=
        (g.mem_rightArmColSizes_iff _).mpr ⟨j, hj, Or.inl ⟨rfl, Nat.pos_of_ne_zero h.1⟩⟩
      have h2 : 2 * j ∈ g.bottomLegRowSizes :=
        (g.mem_bottomLegRowSizes_iff _).mpr ⟨j, hj, Or.inl ⟨rfl, Nat.pos_of_ne_zero h.2⟩⟩
      exact hdisj h1 h2
    · by_contra h; push Not at h
      have h1 : 2 * j - 1 ∈ g.rightArmColSizes :=
        (g.mem_rightArmColSizes_iff _).mpr
          ⟨j, hj, Or.inr ⟨rfl, Bool.eq_true_of_not_eq_false h.1⟩⟩
      have h2 : 2 * j - 1 ∈ g.bottomLegRowSizes :=
        (g.mem_bottomLegRowSizes_iff _).mpr
          ⟨j, hj, Or.inr ⟨rfl, Bool.eq_true_of_not_eq_false h.2⟩⟩
      exact hdisj h1 h2
  · intro h s hsR hsB
    obtain ⟨j₁, hj₁, hR⟩ := (g.mem_rightArmColSizes_iff s).mp hsR
    obtain ⟨j₂, hj₂, hB⟩ := (g.mem_bottomLegRowSizes_iff s).mp hsB
    rw [Finset.mem_Icc] at hj₁ hj₂
    rcases hR with ⟨rfl, hRpos⟩ | ⟨rfl, hRo⟩ <;> rcases hB with ⟨heq, hBpos⟩ | ⟨heq, hBo⟩
    · have hj : j₁ = j₂ := by omega
      subst hj
      rcases (h j₁ (Finset.mem_Icc.mpr hj₁)).1 with h0 | h0 <;> omega
    · omega
    · omega
    · have hj : j₁ = j₂ := by omega
      subst hj
      rcases (h j₁ (Finset.mem_Icc.mpr hj₁)).2 with h0 | h0
      · rw [hRo] at h0; exact Bool.noConfusion h0
      · rw [hBo] at h0; exact Bool.noConfusion h0

theorem sig2Mod_eq_coords (g : TwoModGraph) :
    g.sig2Mod =
      ((Finset.Icc 1 g.durfee).filter fun j ↦ 0 < g.bottomEvenMult j).card +
      ((Finset.Icc 1 g.durfee).filter fun j ↦ g.bottomOdd j = true).card := by
  rw [sig2Mod_def]
  let E := ((Finset.Icc 1 g.durfee).filter fun j ↦ 0 < g.bottomEvenMult j).image (fun j ↦ 2 * j)
  let O := ((Finset.Icc 1 g.durfee).filter fun j ↦ g.bottomOdd j = true).image
    (fun j ↦ 2 * j - 1)
  have hunion : g.bottomLegRowSizes = E ∪ O := by
    ext s
    rw [g.mem_bottomLegRowSizes_iff, Finset.mem_union]
    simp only [E, O, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨j, hj, ⟨rfl, hp⟩ | ⟨rfl, ho⟩⟩
      · exact Or.inl ⟨j, ⟨hj, hp⟩, rfl⟩
      · exact Or.inr ⟨j, ⟨hj, ho⟩, rfl⟩
    · rintro (⟨j, ⟨hj, hp⟩, rfl⟩ | ⟨j, ⟨hj, ho⟩, rfl⟩)
      · exact ⟨j, hj, Or.inl ⟨rfl, hp⟩⟩
      · exact ⟨j, hj, Or.inr ⟨rfl, ho⟩⟩
  have hdisj : Disjoint E O := by
    rw [Finset.disjoint_left]
    intro s hsE hsO
    simp only [E, O, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hsE hsO
    obtain ⟨j₁, ⟨⟨_, _⟩, _⟩, rfl⟩ := hsE
    obtain ⟨j₂, ⟨⟨hj₂, _⟩, _⟩, heq⟩ := hsO
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hE : E.card = ((Finset.Icc 1 g.durfee).filter fun j ↦ 0 < g.bottomEvenMult j).card :=
    Finset.card_image_of_injective _ (fun a b h ↦ by omega)
  have hO : O.card = ((Finset.Icc 1 g.durfee).filter fun j ↦ g.bottomOdd j = true).card := by
    refine Finset.card_image_of_injOn fun a ha b hb h ↦ ?_
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at ha hb
    omega
  rw [hE, hO]

theorem lsig2Mod_eq_coords (g : TwoModGraph) :
    g.lsig2Mod =
      ((Finset.Icc 1 g.durfee).filter fun j ↦
        0 < g.bottomEvenMult j ∨ g.bottomOdd j = true).card := by
  rw [lsig2Mod_def, bottomDistinctCount_def]
  congr 1
  ext j
  rw [List.mem_toFinset, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro hj
    have hj1 : 1 ≤ j := YoungDiagram.pos_of_mem_rowLens _ j hj
    have hjk : j ≤ g.durfee := by
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hj
      rw [YoungDiagram.get_rowLens, durfee_def]
      exact (g.diagram.durfeeBottomLeg.rowLen_anti 0 idx (Nat.zero_le _)).trans
        g.diagram.durfeeBottomLeg_rowLen_zero_le
    have hpos : 0 < bottomRowMult g.diagram j := by
      rw [bottomRowMult_def]; exact List.count_pos_iff.mpr hj
    have hmult := g.bottomRowMult_eq_even_add_odd j
    refine ⟨⟨hj1, hjk⟩, ?_⟩
    cases hbo : g.bottomOdd j
    · left; simp only [hbo, Bool.false_eq_true, ↓reduceIte, add_zero] at hmult; omega
    · exact Or.inr rfl
  · rintro ⟨⟨_, _⟩, h⟩
    have hmult := g.bottomRowMult_eq_even_add_odd j
    have hpos : 0 < bottomRowMult g.diagram j := by
      rcases h with hp | ho
      · omega
      · simp only [ho, ↓reduceIte] at hmult; omega
    rw [bottomRowMult_def] at hpos
    exact List.count_pos_iff.mp hpos

/-- Classification of `1`-entries of a `TwoModGraph` into the Durfee corner, right arm, and
bottom leg. -/
theorem mem_ones_iff_coords (g : TwoModGraph) (c : ℕ × ℕ) :
    c ∈ g.ones ↔
      (g.durfeeOne = true ∧ c = (g.durfee - 1, g.durfee - 1)) ∨
      (∃ j ∈ Finset.Icc 1 g.durfee, g.rightOdd j = true ∧
        c = (j - 1, g.diagram.rowLen (j - 1) - 1)) ∨
      (∃ j ∈ Finset.Icc 1 g.durfee, g.bottomOdd j = true ∧
        c = (g.diagram.colLen (j - 1) - 1, j - 1)) := by
  constructor
  · intro hc
    have hcor := (YoungDiagram.mem_corners).mp (g.ones_subset hc)
    have hnot_both : ¬ (g.durfee ≤ c.1 ∧ g.durfee ≤ c.2) := by
      rintro ⟨h1, h2⟩
      have hdd := g.diagram.up_left_mem h1 h2 hcor.mem
      have := (YoungDiagram.lt_durfee_iff).mpr hdd
      rw [← durfee_def] at this
      omega
    by_cases h1 : c.1 < g.durfee
    · by_cases h2 : c.2 < g.durfee
      · left
        have hc1 : c.1 = g.durfee - 1 := by
          by_contra hne
          have hsub := (YoungDiagram.le_durfee_iff_subset.mp (le_refl g.diagram.durfee))
            (c.1 + 1) (by rw [← durfee_def]; omega) c.2 (by rw [← durfee_def]; exact h2)
          exact hcor.below_notMem hsub
        have hc2 : c.2 = g.durfee - 1 := by
          by_contra hne
          have hsub := (YoungDiagram.le_durfee_iff_subset.mp (le_refl g.diagram.durfee))
            c.1 (by rw [← durfee_def]; exact h1) (c.2 + 1) (by rw [← durfee_def]; omega)
          exact hcor.right_notMem hsub
        have hceq : c = (g.durfee - 1, g.durfee - 1) := Prod.ext hc1 hc2
        exact ⟨(g.durfeeOne_eq_true).mpr ⟨by omega, hceq ▸ hc⟩, hceq⟩
      · right; left
        have hrl := hcor.rowLen_eq_snd_add_one
        have hceq : (c.1 + 1 - 1, g.diagram.rowLen (c.1 + 1 - 1) - 1) = c :=
          Prod.ext (Nat.add_sub_cancel _ 1) (by simp [hrl])
        refine ⟨c.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, hceq.symm⟩
        rw [rightOdd_eq_true, Nat.add_sub_cancel]
        have hone' : (c.1, g.diagram.rowLen c.1 - 1) ∈ g.ones := by
          rw [Nat.add_sub_cancel] at hceq
          rwa [hceq]
        exact ⟨by omega, by omega, by omega, hone'⟩
    · right; right
      have h2 : c.2 < g.durfee := by omega
      have hcl := hcor.colLen_eq_fst_add_one
      have hceq : (g.diagram.colLen (c.2 + 1 - 1) - 1, c.2 + 1 - 1) = c :=
        Prod.ext (by simp [hcl]) (Nat.add_sub_cancel _ 1)
      refine ⟨c.2 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, hceq.symm⟩
      rw [bottomOdd_eq_true, Nat.add_sub_cancel]
      have hone' : (g.diagram.colLen c.2 - 1, c.2) ∈ g.ones := by
        rw [Nat.add_sub_cancel] at hceq
        rwa [hceq]
      exact ⟨by omega, by omega, by omega, hone'⟩
  · rintro (⟨hd1, rfl⟩ | ⟨j, _, hro, rfl⟩ | ⟨j, _, hbo, rfl⟩)
    · exact ((g.durfeeOne_eq_true).mp hd1).2
    · exact ((g.rightOdd_eq_true j).mp hro).2.2.2
    · exact ((g.bottomOdd_eq_true j).mp hbo).2.2.2

theorem ones_card_eq_coords (g : TwoModGraph) :
    g.ones.card = (if g.durfeeOne then 1 else 0) +
      ∑ j ∈ Finset.Icc 1 g.durfee,
        ((if g.rightOdd j then 1 else 0) + (if g.bottomOdd j then 1 else 0)) := by
  let Dset : Finset (ℕ × ℕ) :=
    if g.durfeeOne then {(g.durfee - 1, g.durfee - 1)} else ∅
  let Rset : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 g.durfee).filter fun j ↦ g.rightOdd j = true).image
      fun j ↦ (j - 1, g.diagram.rowLen (j - 1) - 1)
  let Bset : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 g.durfee).filter fun j ↦ g.bottomOdd j = true).image
      fun j ↦ (g.diagram.colLen (j - 1) - 1, j - 1)
  have hpart : g.ones = Dset ∪ (Rset ∪ Bset) := by
    ext c
    rw [g.mem_ones_iff_coords, Finset.mem_union, Finset.mem_union]
    have hD : c ∈ Dset ↔ g.durfeeOne = true ∧ c = (g.durfee - 1, g.durfee - 1) := by
      cases hd : g.durfeeOne <;> simp [Dset, hd]
    have hR : c ∈ Rset ↔ ∃ j ∈ Finset.Icc 1 g.durfee, g.rightOdd j = true ∧
        c = (j - 1, g.diagram.rowLen (j - 1) - 1) := by
      simp only [Rset, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨j, ⟨hj, hr⟩, he⟩ ↦ ⟨j, hj, hr, he.symm⟩,
        fun ⟨j, hj, hr, he⟩ ↦ ⟨j, ⟨hj, hr⟩, he.symm⟩⟩
    have hB : c ∈ Bset ↔ ∃ j ∈ Finset.Icc 1 g.durfee, g.bottomOdd j = true ∧
        c = (g.diagram.colLen (j - 1) - 1, j - 1) := by
      simp only [Bset, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨j, ⟨hj, hb⟩, he⟩ ↦ ⟨j, hj, hb, he.symm⟩,
        fun ⟨j, hj, hb, he⟩ ↦ ⟨j, ⟨hj, hb⟩, he.symm⟩⟩
    rw [hD, hR, hB]
  have hdisjRB : Disjoint Rset Bset := by
    rw [Finset.disjoint_left]
    intro c hcR hcB
    simp only [Rset, Bset, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hcR hcB
    obtain ⟨j₁, ⟨⟨_, hj₁⟩, _⟩, rfl⟩ := hcR
    obtain ⟨j₂, ⟨⟨_, _⟩, hbo⟩, heq⟩ := hcB
    have hgtB := ((g.bottomOdd_eq_true j₂).mp hbo).2.2.1
    have hfst := congrArg Prod.fst heq; dsimp only at hfst; omega
  have hdisjD : Disjoint Dset (Rset ∪ Bset) := by
    rw [Finset.disjoint_left]
    intro c hcD hcRB
    cases hd1 : g.durfeeOne
    · simp [Dset, hd1] at hcD
    · simp only [Dset, hd1, ↓reduceIte, Finset.mem_singleton] at hcD
      subst hcD
      have hk : 0 < g.durfee := ((g.durfeeOne_eq_true).mp hd1).1
      rw [Finset.mem_union] at hcRB
      rcases hcRB with hcR | hcB
      · simp only [Rset, Finset.mem_image, Finset.mem_filter] at hcR
        obtain ⟨j, ⟨_, hro⟩, heq⟩ := hcR
        have hgt := ((g.rightOdd_eq_true j).mp hro).2.2.1
        have hsnd : g.diagram.rowLen (j - 1) - 1 = g.durfee - 1 := congrArg Prod.snd heq
        omega
      · simp only [Bset, Finset.mem_image, Finset.mem_filter] at hcB
        obtain ⟨j, ⟨_, hbo⟩, heq⟩ := hcB
        have hgt := ((g.bottomOdd_eq_true j).mp hbo).2.2.1
        have hfst : g.diagram.colLen (j - 1) - 1 = g.durfee - 1 := congrArg Prod.fst heq
        omega
  rw [hpart, Finset.card_union_of_disjoint hdisjD, Finset.card_union_of_disjoint hdisjRB]
  have hDc : Dset.card = if g.durfeeOne then 1 else 0 := by
    cases h : g.durfeeOne <;> simp [Dset, h]
  have hRc : Rset.card = ((Finset.Icc 1 g.durfee).filter fun j ↦ g.rightOdd j = true).card := by
    refine Finset.card_image_of_injOn fun a ha b hb h ↦ ?_
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at ha hb
    have hfst := congrArg Prod.fst h; dsimp only at hfst; omega
  have hBc : Bset.card = ((Finset.Icc 1 g.durfee).filter fun j ↦ g.bottomOdd j = true).card := by
    refine Finset.card_image_of_injOn fun a ha b hb h ↦ ?_
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at ha hb
    have hsnd := congrArg Prod.snd h; dsimp only at hsnd; omega
  rw [hDc, hRc, hBc, Finset.sum_add_distrib]
  simp [Finset.sum_boole]

/-- Exact size identity in terms of Durfee coordinates. -/
theorem size_add_durfeeOne_eq_coords (g : TwoModGraph) :
    g.size + (if g.durfeeOne then 1 else 0) =
      2 * g.durfee ^ 2 +
        ∑ j ∈ Finset.Icc 1 g.durfee,
          (2 * j * (g.rightEvenMult j + g.bottomEvenMult j) +
            (2 * j - 1) *
              ((if g.rightOdd j then 1 else 0) + (if g.bottomOdd j then 1 else 0))) := by
  have h1 := g.size_eq_two_mul_card_sub_ones
  have h2 := card_eq_durfee_sq_add_sum_mult g.diagram
  have h3 := g.ones_card_eq_coords
  rw [h2, mul_add, Finset.mul_sum, ← durfee_def] at h1
  have hterm : ∀ j ∈ Finset.Icc 1 g.durfee,
      2 * (j * (rightColMult g.diagram j + bottomRowMult g.diagram j)) =
        (2 * j * (g.rightEvenMult j + g.bottomEvenMult j) +
          (2 * j - 1) * ((if g.rightOdd j then 1 else 0) + (if g.bottomOdd j then 1 else 0))) +
        ((if g.rightOdd j then 1 else 0) + (if g.bottomOdd j then 1 else 0)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [g.rightColMult_eq_even_add_odd j, g.bottomRowMult_eq_even_add_odd j]
    have h2j : 2 * j - 1 + 1 = 2 * j := by omega
    let a := if g.rightOdd j then 1 else 0
    let b := if g.bottomOdd j then 1 else 0
    calc 2 * (j * (g.rightEvenMult j + a + (g.bottomEvenMult j + b)))
        = 2 * j * (g.rightEvenMult j + g.bottomEvenMult j) + 2 * j * (a + b) := by ring
      _ = 2 * j * (g.rightEvenMult j + g.bottomEvenMult j) + (2 * j - 1 + 1) * (a + b) := by
          rw [h2j]
      _ = (2 * j * (g.rightEvenMult j + g.bottomEvenMult j) + (2 * j - 1) * (a + b)) +
          (a + b) := by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib] at h1
  omega

private theorem row_one_indicator_eq (g : TwoModGraph) (i : ℕ) (hi : i < g.durfee) :
    (if (i, g.diagram.rowLen i - 1) ∈ g.ones then (1 : ℤ) else 0) =
      (if g.rightOdd (i + 1) then 1 else 0) +
      (if i + 1 = g.durfee ∧ g.durfeeOne = true then 1 else 0) := by
  have hrl := rowLen_eq_durfee_add_rightArm_colLen g.diagram (by rw [← durfee_def]; exact hi)
  rw [← durfee_def] at hrl
  by_cases hgt : g.durfee < g.diagram.rowLen i
  · have hd0 : ¬ (i + 1 = g.durfee ∧ g.durfeeOne = true) := by
      rintro ⟨heq, hd1⟩
      have hcor := (YoungDiagram.mem_corners).mp (g.ones_subset ((g.durfeeOne_eq_true).mp hd1).2)
      have hrlk := hcor.rowLen_eq_snd_add_one; dsimp only at hrlk
      have hi_eq : i = g.durfee - 1 := by omega
      rw [hi_eq] at hgt; omega
    simp only [hd0, ↓reduceIte, add_zero]
    have hiff : (i, g.diagram.rowLen i - 1) ∈ g.ones ↔ g.rightOdd (i + 1) = true := by
      rw [rightOdd_eq_true, Nat.add_sub_cancel]
      exact ⟨fun h ↦ ⟨by omega, hi, hgt, h⟩, fun h ↦ h.2.2.2⟩
    simp [hiff]
  · have hle : g.diagram.rowLen i = g.durfee := by omega
    have hro0 : g.rightOdd (i + 1) = false := by
      rw [Bool.eq_false_iff, ne_eq, rightOdd_eq_true, Nat.add_sub_cancel]
      rintro ⟨_, _, hgt', _⟩; omega
    simp only [hro0, Bool.false_eq_true, ↓reduceIte, zero_add, hle]
    have hiff : (i, g.durfee - 1) ∈ g.ones ↔ i + 1 = g.durfee ∧ g.durfeeOne = true := by
      rw [durfeeOne_eq_true]
      constructor
      · intro hone
        have hcor := (YoungDiagram.mem_corners).mp (g.ones_subset hone)
        have hi_eq : i + 1 = g.durfee := by
          by_contra hne
          have hsub := (YoungDiagram.le_durfee_iff_subset.mp (le_refl g.diagram.durfee))
            (i + 1) (by rw [← durfee_def]; omega) (g.durfee - 1)
            (by rw [← durfee_def]; omega)
          exact hcor.below_notMem hsub
        refine ⟨hi_eq, by omega, ?_⟩
        have h_eq : g.durfee - 1 = i := by omega
        simpa [h_eq] using hone
      · rintro ⟨hi_eq, _, hone⟩
        have h_eq : i = g.durfee - 1 := by omega
        simpa [h_eq] using hone
    simp [hiff]

/-- Exact successive rank formula in terms of Durfee coordinates. -/
theorem succRank2Mod_eq_coords (g : TwoModGraph) (i : Fin g.durfee) :
    g.succRank2Mod i =
      (∑ j ∈ Finset.Icc (i.1 + 1) g.durfee,
        (2 * ((g.rightEvenMult j : ℤ) - g.bottomEvenMult j) +
          2 * ((if g.rightOdd j then (1 : ℤ) else 0) -
            (if g.bottomOdd j then (1 : ℤ) else 0)))) -
      ((if g.rightOdd (i.1 + 1) then (1 : ℤ) else 0) -
        (if g.bottomOdd (i.1 + 1) then (1 : ℤ) else 0)) := by
  rw [succRank2Mod_def]
  have hr := g.rowSize_add_one_indicator i.1
  have hc := g.colSize_add_one_indicator i.1
  have hrl := rowLen_eq_durfee_add_rightArm_colLen g.diagram (by rw [← durfee_def]; exact i.2)
  have hcl := colLen_eq_durfee_add_bottomLeg_colLen g.diagram (by rw [← durfee_def]; exact i.2)
  rw [← durfee_def] at hrl hcl
  have hRc := colLen_eq_sum_count g.diagram.durfeeRightArm_rowLen_zero_le i.1
  have hBc := colLen_eq_sum_count g.diagram.durfeeBottomLeg_rowLen_zero_le i.1
  rw [← durfee_def] at hRc hBc
  have hindR := row_one_indicator_eq g i.1 i.2
  have hindB : (if (g.diagram.colLen i.1 - 1, i.1) ∈ g.ones then (1 : ℤ) else 0) =
      (if g.bottomOdd (i.1 + 1) then 1 else 0) +
      (if i.1 + 1 = g.durfee ∧ g.durfeeOne = true then 1 else 0) := by
    have hconj := row_one_indicator_eq g.conjugate i.1 (by rw [durfee_conjugate]; exact i.2)
    rw [conjugate_diagram, YoungDiagram.rowLen_transpose, conjugate_ones, durfee_conjugate,
      durfeeOne_conjugate] at hconj
    have hmem : (i.1, g.diagram.colLen i.1 - 1) ∈ g.ones.image Prod.swap ↔
        (g.diagram.colLen i.1 - 1, i.1) ∈ g.ones := by
      simp only [Finset.mem_image]
      exact ⟨fun ⟨d, hd, heq⟩ ↦ by
        have : d = (g.diagram.colLen i.1 - 1, i.1) := by simpa using congrArg Prod.swap heq
        rwa [← this],
        fun h ↦ ⟨(g.diagram.colLen i.1 - 1, i.1), h, rfl⟩⟩
    unfold bottomOdd
    simpa only [hmem] using hconj
  have hsum_eq : (2 * (g.diagram.durfeeRightArm.colLen i.1 : ℤ)) -
      (2 * (g.diagram.durfeeBottomLeg.colLen i.1 : ℤ)) =
      ∑ j ∈ Finset.Icc (i.1 + 1) g.durfee,
        (2 * ((g.rightEvenMult j : ℤ) - g.bottomEvenMult j) +
          2 * ((if g.rightOdd j then (1 : ℤ) else 0) -
            (if g.bottomOdd j then (1 : ℤ) else 0))) := by
    rw [hRc, hBc]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hR := g.rightColMult_eq_even_add_odd j
    have hB := g.bottomRowMult_eq_even_add_odd j
    rw [rightColMult_def] at hR
    rw [bottomRowMult_def] at hB
    rw [hR, hB]
    cases g.rightOdd j <;> cases g.bottomOdd j <;> simp <;> ring
  have hrZ : (g.rowSize i.1 : ℤ) +
      (if (i.1, g.diagram.rowLen i.1 - 1) ∈ g.ones then (1 : ℤ) else 0) =
      2 * (g.durfee : ℤ) + 2 * (g.diagram.durfeeRightArm.colLen i.1 : ℤ) := by
    have htmp := congrArg (Nat.cast (R := ℤ)) hr
    conv_rhs at htmp => rw [hrl]
    split_ifs at htmp ⊢ <;> push_cast at htmp ⊢ <;> linarith
  have hcZ : (g.colSize i.1 : ℤ) +
      (if (g.diagram.colLen i.1 - 1, i.1) ∈ g.ones then (1 : ℤ) else 0) =
      2 * (g.durfee : ℤ) + 2 * (g.diagram.durfeeBottomLeg.colLen i.1 : ℤ) := by
    have htmp := congrArg (Nat.cast (R := ℤ)) hc
    conv_rhs at htmp => rw [hcl]
    split_ifs at htmp ⊢ <;> push_cast at htmp ⊢ <;> linarith
  linarith

/-- Exact successive rank difference identity in $P_{o,d}$:
$r_i - r_{i+1} = 2 e_{i+1} + o_{i+1} + o_{i+2}$ (with $r_{k+1} = o_{k+1} = 0$). -/
theorem rankDiff2Mod_eq (g : TwoModGraph) (i : Fin g.durfee) :
    g.succRank2Mod i -
        (if h : i.1 + 1 < g.durfee then g.succRank2Mod ⟨i.1 + 1, h⟩ else 0) =
      2 * ((g.rightEvenMult (i.1 + 1) : ℤ) - g.bottomEvenMult (i.1 + 1)) +
        ((if g.rightOdd (i.1 + 1) then (1 : ℤ) else 0) -
          (if g.bottomOdd (i.1 + 1) then (1 : ℤ) else 0)) +
        if i.1 + 1 < g.durfee then
          ((if g.rightOdd (i.1 + 2) then (1 : ℤ) else 0) -
            (if g.bottomOdd (i.1 + 2) then (1 : ℤ) else 0))
        else 0 := by
  rw [succRank2Mod_eq_coords g i]
  have hIcc : Finset.Icc (i.1 + 1) g.durfee =
      insert (i.1 + 1) (Finset.Icc (i.1 + 2) g.durfee) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  by_cases h : i.1 + 1 < g.durfee
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    rw [succRank2Mod_eq_coords g ⟨i.1 + 1, h⟩]
    dsimp only
    ring
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    have hemp : Finset.Icc (i.1 + 2) g.durfee = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    ring

/-! ### Coordinate Extensionality and Reconstruction (`ofCoords`) -/

/-- Two 2-modular Ferrers graphs with the same Durfee coordinates are equal. -/
theorem ext_coords {g₁ g₂ : TwoModGraph} (hd : g₁.durfee = g₂.durfee)
    (hd1 : g₁.durfeeOne = g₂.durfeeOne)
    (heR : ∀ j ∈ Finset.Icc 1 g₁.durfee, g₁.rightEvenMult j = g₂.rightEvenMult j)
    (heB : ∀ j ∈ Finset.Icc 1 g₁.durfee, g₁.bottomEvenMult j = g₂.bottomEvenMult j)
    (hoR : ∀ j ∈ Finset.Icc 1 g₁.durfee, g₁.rightOdd j = g₂.rightOdd j)
    (hoB : ∀ j ∈ Finset.Icc 1 g₁.durfee, g₁.bottomOdd j = g₂.bottomOdd j) :
    g₁ = g₂ := by
  have hdiag : g₁.diagram = g₂.diagram := by
    apply eq_of_durfee_mult_eq (by rwa [durfee_def, durfee_def] at hd)
    · intro j hj1 hj2
      rw [← durfee_def] at hj2
      have hj : j ∈ Finset.Icc 1 g₁.durfee := Finset.mem_Icc.mpr ⟨hj1, hj2⟩
      rw [g₁.rightColMult_eq_even_add_odd j, g₂.rightColMult_eq_even_add_odd j,
        heR j hj, hoR j hj]
    · intro j hj1 hj2
      rw [← durfee_def] at hj2
      have hj : j ∈ Finset.Icc 1 g₁.durfee := Finset.mem_Icc.mpr ⟨hj1, hj2⟩
      rw [g₁.bottomRowMult_eq_even_add_odd j, g₂.bottomRowMult_eq_even_add_odd j,
        heB j hj, hoB j hj]
  apply TwoModGraph.ext hdiag
  ext c
  rw [g₁.mem_ones_iff_coords, g₂.mem_ones_iff_coords, ← hd, ← hd1, ← hdiag]
  constructor
  · rintro (h | ⟨j, hj, hr, hc⟩ | ⟨j, hj, hb, hc⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨j, hj, (hoR j hj) ▸ hr, hc⟩)
    · exact Or.inr (Or.inr ⟨j, hj, (hoB j hj) ▸ hb, hc⟩)
  · rintro (h | ⟨j, hj, hr, hc⟩ | ⟨j, hj, hb, hc⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨j, hj, (hoR j hj).symm ▸ hr, hc⟩)
    · exact Or.inr (Or.inr ⟨j, hj, (hoB j hj).symm ▸ hb, hc⟩)

/-- Validity condition on Durfee coordinates `(k, d1, eR, eB, oR, oB)`: if the Durfee corner
holds entry `1` (`d1 = true`), then `k > 0` and no right-arm column or bottom-leg row has full
length `k`. -/
abbrev ValidCoords (k : ℕ) (d1 : Bool) (eR eB : ℕ → ℕ) (oR oB : ℕ → Bool) : Prop :=
  d1 = true → 0 < k ∧ eR k = 0 ∧ eB k = 0 ∧ oR k = false ∧ oB k = false

/-- Underlying Young diagram of Durfee coordinates `(k, eR, eB, oR, oB)`. -/
def coordDiagram (k : ℕ) (eR eB : ℕ → ℕ) (oR oB : ℕ → Bool) : YoungDiagram :=
  YoungDiagram.ofDurfeeDecomp k
    (ofPartMult k fun j ↦ eR j + if oR j then 1 else 0)
    (ofPartMult k fun j ↦ eB j + if oB j then 1 else 0)
    (rowLen_zero_ofPartMult_le _ _)
    (rowLen_zero_ofPartMult_le _ _)

private theorem durfee_coordDiagram (k : ℕ) (eR eB : ℕ → ℕ) (oR oB : ℕ → Bool) :
    (coordDiagram k eR eB oR oB).durfee = k :=
  YoungDiagram.durfee_ofDurfeeDecomp _ _ _ _ _

private theorem rightColMult_coordDiagram (k : ℕ) (eR eB : ℕ → ℕ) (oR oB : ℕ → Bool)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ k) :
    rightColMult (coordDiagram k eR eB oR oB) j = eR j + if oR j then 1 else 0 := by
  dsimp only [coordDiagram]
  rw [rightColMult_def, YoungDiagram.durfeeRightArm_ofDurfeeDecomp, count_rowLens_ofPartMult]
  simp [hj1, hj2]

private theorem bottomRowMult_coordDiagram (k : ℕ) (eR eB : ℕ → ℕ) (oR oB : ℕ → Bool)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ k) :
    bottomRowMult (coordDiagram k eR eB oR oB) j = eB j + if oB j then 1 else 0 := by
  dsimp only [coordDiagram]
  rw [bottomRowMult_def, YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp, count_rowLens_ofPartMult]
  simp [hj1, hj2]

private theorem rowLen_gt_of_oR {k : ℕ} {eR eB : ℕ → ℕ} {oR oB : ℕ → Bool}
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ k) (ho : oR j = true) :
    k < (coordDiagram k eR eB oR oB).rowLen (j - 1) ∧
      ((j < k → (coordDiagram k eR eB oR oB).rowLen j <
          (coordDiagram k eR eB oR oB).rowLen (j - 1))) := by
  set μ := coordDiagram k eR eB oR oB
  have hd : μ.durfee = k := durfee_coordDiagram k eR eB oR oB
  have hrm := rightColMult_coordDiagram k eR eB oR oB hj1 hj2
  change rightColMult μ j = _ at hrm
  simp only [ho, ↓reduceIte] at hrm
  have hstep := colLen_sub_colLen_succ μ.durfeeRightArm (j - 1)
  have hsub : j - 1 + 1 = j := by omega
  rw [hsub, ← rightColMult_def] at hstep
  have hrl1 := rowLen_eq_durfee_add_rightArm_colLen μ (i := j - 1) (by omega)
  rw [hd] at hrl1
  refine ⟨by omega, fun hlt ↦ ?_⟩
  have hrl2 := rowLen_eq_durfee_add_rightArm_colLen μ (i := j) (by omega)
  rw [hd] at hrl2
  omega

private theorem colLen_gt_of_oB {k : ℕ} {eR eB : ℕ → ℕ} {oR oB : ℕ → Bool}
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ k) (ho : oB j = true) :
    k < (coordDiagram k eR eB oR oB).colLen (j - 1) ∧
      ((j < k → (coordDiagram k eR eB oR oB).colLen j <
          (coordDiagram k eR eB oR oB).colLen (j - 1))) := by
  set μ := coordDiagram k eR eB oR oB
  have hd : μ.durfee = k := durfee_coordDiagram k eR eB oR oB
  have hbm := bottomRowMult_coordDiagram k eR eB oR oB hj1 hj2
  change bottomRowMult μ j = _ at hbm
  simp only [ho, ↓reduceIte] at hbm
  have hstep := colLen_sub_colLen_succ μ.durfeeBottomLeg (j - 1)
  have hsub : j - 1 + 1 = j := by omega
  rw [hsub, ← bottomRowMult_def] at hstep
  have hcl1 := colLen_eq_durfee_add_bottomLeg_colLen μ (i := j - 1) (by omega)
  rw [hd] at hcl1
  refine ⟨by omega, fun hlt ↦ ?_⟩
  have hcl2 := colLen_eq_durfee_add_bottomLeg_colLen μ (i := j) (by omega)
  rw [hd] at hcl2
  omega

/-- Reconstruct a `TwoModGraph` from valid Durfee coordinates `(k, d1, eR, eB, oR, oB)`. -/
def ofCoords (k : ℕ) (d1 : Bool) (eR eB : ℕ → ℕ) (oR oB : ℕ → Bool)
    (hvalid : ValidCoords k d1 eR eB oR oB) : TwoModGraph where
  diagram := coordDiagram k eR eB oR oB
  ones :=
    let μ := coordDiagram k eR eB oR oB
    (if d1 then {(k - 1, k - 1)} else ∅) ∪
      (((Finset.Icc 1 k).filter fun j ↦ oR j = true).image
        fun j ↦ (j - 1, μ.rowLen (j - 1) - 1)) ∪
      (((Finset.Icc 1 k).filter fun j ↦ oB j = true).image
        fun j ↦ (μ.colLen (j - 1) - 1, j - 1))
  ones_subset := by
    set μ := coordDiagram k eR eB oR oB
    have hd : μ.durfee = k := durfee_coordDiagram k eR eB oR oB
    intro c hc
    rw [YoungDiagram.mem_corners, YoungDiagram.isCorner_def]
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hc
    rcases hc with (hcD | ⟨j, ⟨⟨hj1, hj2⟩, ho⟩, rfl⟩) | ⟨j, ⟨⟨hj1, hj2⟩, ho⟩, rfl⟩
    · cases hd1 : d1
      · simp [hd1] at hcD
      · simp only [hd1, ↓reduceIte, Finset.mem_singleton] at hcD
        subst hcD
        obtain ⟨hk, heRk, heBk, hoRk, hoBk⟩ := hvalid hd1
        have hrm := rightColMult_coordDiagram k eR eB oR oB (by omega) (le_refl k)
        have hbm := bottomRowMult_coordDiagram k eR eB oR oB (by omega) (le_refl k)
        simp only [heRk, hoRk, heBk, hoBk, Bool.false_eq_true, ↓reduceIte, add_zero] at hrm hbm
        have hrl : μ.rowLen (k - 1) = k := by
          have hr := rowLen_eq_durfee_add_rightArm_colLen μ (i := k - 1) (by omega)
          have hs := colLen_sub_colLen_succ μ.durfeeRightArm (k - 1)
          have hsub : k - 1 + 1 = k := by omega
          rw [hsub, ← rightColMult_def, hrm] at hs
          have hz := colLen_eq_zero_of_rowLen_zero_le (μ.durfeeRightArm_rowLen_zero_le.trans_eq hd)
          omega
        have hcl : μ.colLen (k - 1) = k := by
          have hc' := colLen_eq_durfee_add_bottomLeg_colLen μ (i := k - 1) (by omega)
          have hs := colLen_sub_colLen_succ μ.durfeeBottomLeg (k - 1)
          have hsub : k - 1 + 1 = k := by omega
          rw [hsub, ← bottomRowMult_def, hbm] at hs
          have hz := colLen_eq_zero_of_rowLen_zero_le (μ.durfeeBottomLeg_rowLen_zero_le.trans_eq hd)
          omega
        refine ⟨?_, ?_, ?_⟩
        · exact (YoungDiagram.le_durfee_iff_subset.mp (le_refl μ.durfee))
            (k - 1) (by omega) (k - 1) (by omega)
        · rw [YoungDiagram.mem_iff_lt_rowLen]; dsimp only; omega
        · rw [YoungDiagram.mem_iff_lt_colLen]; dsimp only; omega
    · obtain ⟨hgt, hstep⟩ := rowLen_gt_of_oR (eR := eR) (eB := eB) (oR := oR) (oB := oB) hj1 hj2 ho
      change k < μ.rowLen (j - 1) at hgt
      change j < k → μ.rowLen j < μ.rowLen (j - 1) at hstep
      refine ⟨?_, ?_, ?_⟩
      · rw [YoungDiagram.mem_iff_lt_rowLen]; omega
      · rw [YoungDiagram.mem_iff_lt_rowLen]; dsimp only; omega
      · dsimp only
        by_cases hlt : j < k
        · have hsub : j - 1 + 1 = j := by omega
          rw [hsub, YoungDiagram.mem_iff_lt_rowLen]
          have := hstep hlt
          omega
        · have hjk : j = k := by omega
          subst j
          have hsub : k - 1 + 1 = k := by omega
          rw [hsub]
          intro hmem
          have hkk : (k, k) ∈ μ := μ.up_left_mem (le_refl k) (by omega) hmem
          have hlt_d := YoungDiagram.lt_durfee_iff.mpr hkk
          omega
    · obtain ⟨hgt, hstep⟩ := colLen_gt_of_oB (eR := eR) (eB := eB) (oR := oR) (oB := oB) hj1 hj2 ho
      change k < μ.colLen (j - 1) at hgt
      change j < k → μ.colLen j < μ.colLen (j - 1) at hstep
      refine ⟨?_, ?_, ?_⟩
      · rw [YoungDiagram.mem_iff_lt_colLen]; omega
      · dsimp only
        by_cases hlt : j < k
        · have hsub : j - 1 + 1 = j := by omega
          rw [hsub, YoungDiagram.mem_iff_lt_colLen]
          have := hstep hlt
          omega
        · have hjk : j = k := by omega
          subst j
          have hsub : k - 1 + 1 = k := by omega
          rw [hsub]
          intro hmem
          have hkk : (k, k) ∈ μ := μ.up_left_mem (by omega) (le_refl k) hmem
          have hlt_d := YoungDiagram.lt_durfee_iff.mpr hkk
          omega
      · rw [YoungDiagram.mem_iff_lt_colLen]; dsimp only; omega

@[simp]
theorem durfee_ofCoords (k : ℕ) (d1 : Bool) (eR eB : ℕ → ℕ) (oR oB : ℕ → Bool)
    (hvalid : ValidCoords k d1 eR eB oR oB) :
    (ofCoords k d1 eR eB oR oB hvalid).durfee = k := by
  rw [durfee_def]
  exact durfee_coordDiagram k eR eB oR oB

@[simp]
theorem durfeeOne_ofCoords (k : ℕ) (d1 : Bool) (eR eB : ℕ → ℕ) (oR oB : ℕ → Bool)
    (hvalid : ValidCoords k d1 eR eB oR oB) :
    (ofCoords k d1 eR eB oR oB hvalid).durfeeOne = d1 := by
  rw [Bool.eq_iff_iff, durfeeOne_eq_true, durfee_ofCoords]
  dsimp only [ofCoords]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hk, (hcD | ⟨j, ⟨⟨hj1, hj2⟩, ho⟩, heq⟩) | ⟨j, ⟨⟨hj1, hj2⟩, ho⟩, heq⟩⟩
    · cases hd1 : d1
      · simp [hd1] at hcD
      · rfl
    · have hgt := (rowLen_gt_of_oR (eR := eR) (eB := eB) (oR := oR) (oB := oB) hj1 hj2 ho).1
      have hsnd := congrArg Prod.snd heq; dsimp only at hsnd; omega
    · have hgt := (colLen_gt_of_oB (eR := eR) (eB := eB) (oR := oR) (oB := oB) hj1 hj2 ho).1
      have hfst := congrArg Prod.fst heq; dsimp only at hfst; omega
  · intro hd1
    exact ⟨(hvalid hd1).1, Or.inl (Or.inl (by simp [hd1]))⟩

@[simp]
theorem rightOdd_ofCoords (k : ℕ) (d1 : Bool) (eR eB : ℕ → ℕ) (oR oB : ℕ → Bool)
    (hvalid : ValidCoords k d1 eR eB oR oB) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ k) :
    (ofCoords k d1 eR eB oR oB hvalid).rightOdd j = oR j := by
  rw [Bool.eq_iff_iff, rightOdd_eq_true, durfee_ofCoords]
  dsimp only [ofCoords]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨_, _, hgt, (hcD | ⟨j', ⟨⟨hj1', hj2'⟩, ho'⟩, heq⟩) | ⟨j', ⟨⟨hj1', hj2'⟩, ho'⟩, heq⟩⟩
    · cases hd1 : d1
      · simp [hd1] at hcD
      · simp only [hd1, ↓reduceIte, Finset.mem_singleton] at hcD
        have hsnd := congrArg Prod.snd hcD; dsimp only at hsnd; omega
    · have hfst := congrArg Prod.fst heq; dsimp only at hfst
      have hjj : j' = j := by omega
      rwa [← hjj]
    · have hgtB := (colLen_gt_of_oB (eR := eR) (eB := eB) (oR := oR) (oB := oB) hj1' hj2' ho').1
      have hfst := congrArg Prod.fst heq; dsimp only at hfst; omega
  · intro ho
    have hgt := (rowLen_gt_of_oR (eR := eR) (eB := eB) (oR := oR) (oB := oB) hj1 hj2 ho).1
    exact ⟨hj1, hj2, hgt, Or.inl (Or.inr ⟨j, ⟨⟨hj1, hj2⟩, ho⟩, rfl⟩)⟩

@[simp]
theorem bottomOdd_ofCoords (k : ℕ) (d1 : Bool) (eR eB : ℕ → ℕ) (oR oB : ℕ → Bool)
    (hvalid : ValidCoords k d1 eR eB oR oB) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ k) :
    (ofCoords k d1 eR eB oR oB hvalid).bottomOdd j = oB j := by
  rw [Bool.eq_iff_iff, bottomOdd_eq_true, durfee_ofCoords]
  dsimp only [ofCoords]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨_, _, hgt, (hcD | ⟨j', ⟨⟨hj1', hj2'⟩, ho'⟩, heq⟩) | ⟨j', ⟨⟨hj1', hj2'⟩, ho'⟩, heq⟩⟩
    · cases hd1 : d1
      · simp [hd1] at hcD
      · simp only [hd1, ↓reduceIte, Finset.mem_singleton] at hcD
        have hfst := congrArg Prod.fst hcD; dsimp only at hfst; omega
    · have hgtR := (rowLen_gt_of_oR (eR := eR) (eB := eB) (oR := oR) (oB := oB) hj1' hj2' ho').1
      have hsnd := congrArg Prod.snd heq; dsimp only at hsnd; omega
    · have hsnd := congrArg Prod.snd heq; dsimp only at hsnd
      have hjj : j' = j := by omega
      rwa [← hjj]
  · intro ho
    have hgt := (colLen_gt_of_oB (eR := eR) (eB := eB) (oR := oR) (oB := oB) hj1 hj2 ho).1
    exact ⟨hj1, hj2, hgt, Or.inr ⟨j, ⟨⟨hj1, hj2⟩, ho⟩, rfl⟩⟩

@[simp]
theorem rightEvenMult_ofCoords (k : ℕ) (d1 : Bool) (eR eB : ℕ → ℕ) (oR oB : ℕ → Bool)
    (hvalid : ValidCoords k d1 eR eB oR oB) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ k) :
    (ofCoords k d1 eR eB oR oB hvalid).rightEvenMult j = eR j := by
  rw [rightEvenMult_def, rightOdd_ofCoords k d1 eR eB oR oB hvalid hj1 hj2]
  dsimp only [ofCoords]
  rw [rightColMult_coordDiagram k eR eB oR oB hj1 hj2]
  omega

@[simp]
theorem bottomEvenMult_ofCoords (k : ℕ) (d1 : Bool) (eR eB : ℕ → ℕ) (oR oB : ℕ → Bool)
    (hvalid : ValidCoords k d1 eR eB oR oB) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ k) :
    (ofCoords k d1 eR eB oR oB hvalid).bottomEvenMult j = eB j := by
  rw [bottomEvenMult_def, bottomOdd_ofCoords k d1 eR eB oR oB hvalid hj1 hj2]
  dsimp only [ofCoords]
  rw [bottomRowMult_coordDiagram k eR eB oR oB hj1 hj2]
  omega

/-- Every `TwoModGraph` equals `ofCoords` applied to its own Durfee coordinates. -/
theorem ofCoords_self (g : TwoModGraph) :
    ofCoords g.durfee g.durfeeOne g.rightEvenMult g.bottomEvenMult g.rightOdd g.bottomOdd
      (g.durfeeOne_implies_last_zero) = g := by
  apply ext_coords
  · exact durfee_ofCoords _ _ _ _ _ _ _
  · exact durfeeOne_ofCoords _ _ _ _ _ _ _
  · intro j hj
    rw [durfee_ofCoords, Finset.mem_Icc] at hj
    exact rightEvenMult_ofCoords _ _ _ _ _ _ _ hj.1 hj.2
  · intro j hj
    rw [durfee_ofCoords, Finset.mem_Icc] at hj
    exact bottomEvenMult_ofCoords _ _ _ _ _ _ _ hj.1 hj.2
  · intro j hj
    rw [durfee_ofCoords, Finset.mem_Icc] at hj
    exact rightOdd_ofCoords _ _ _ _ _ _ _ hj.1 hj.2
  · intro j hj
    rw [durfee_ofCoords, Finset.mem_Icc] at hj
    exact bottomOdd_ofCoords _ _ _ _ _ _ _ hj.1 hj.2

end TwoModGraph

end Papers.arxiv_2507_14734
