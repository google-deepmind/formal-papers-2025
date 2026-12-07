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

public import Papers.arxiv_2507_14734.Defs
public import TauCeti.Combinatorics.Young.Corner
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith

/-!
# 2-Modular Ferrers Graphs and Partitions with Non-Repeating Odd Parts

Formalizes the set $P_{o,d}$ of partitions with non-repeating odd parts, their 2-modular Ferrers
graph representation (`TwoModGraph`), successive ranks, basis and minimal basis predicates in
$P_{o,d}$, signatures, $\ell$-signatures, special partitions, counting functions, and the canonical
bijection `twoModEquivOddDistinct` between `{g : TwoModGraph // g.size = n}` and
`{p : Nat.Partition n // IsOddDistinct p}`.

## Main declarations

- `Papers.«arxiv-2507.14734».IsOddDistinct`: the set $P_{o,d}$ of partitions with
  non-repeating odd parts.
- `Papers.«arxiv-2507.14734».TwoModGraph`: 2-modular Ferrers graph (a `YoungDiagram` with a
  chosen subset of corner cells carrying entry $1$ and all other cells carrying entry $2$).
- `Papers.«arxiv-2507.14734».TwoModGraph.rowSize`, `colSize`, `size`, `conjugate`, `durfee`,
  `succRank2Mod`, `IsMinBasis2Mod`, `IsBasis2Mod`, `minBasis2ModChar`, `sig2Mod`, `lsig2Mod`.
- `Papers.«arxiv-2507.14734».twoModOfOddDistinct`, `oddDistinctOfTwoMod`,
  `twoModEquivOddDistinct`: conversion and canonical bijection between $P_{o,d}$ and
  `TwoModGraph`.
- `Papers.«arxiv-2507.14734».IsSpecialPartition`, `specialGapCount`, `specialTrueBlockCount`,
  `basis2ModCount`, `basis2ModSigCount`, `basis2ModSigOddCount`, `basisEvenWeightPoly`,
  `basisOddWeightPoly`: special partitions and basis counting functions in $P_{o,d}$.

## Source correspondence

Corresponds to Section 9 (`eq:9.1`, `eq:9.8`, `eq:9.12`, `eq:9.13`) of K. Alladi,
*Basis partitions and their signature* (`arXiv:2507.14734v2`).

## Formalization notes

See `Papers/arxiv-2507.14734/README.md` (`## Formalization Notes`) for discrepancies in Section 9
(allowable hooks, Theorem 11 weight, and Theorem 13 at $n = 0$).
-/

public section

namespace Papers.arxiv_2507_14734

open Finset

/-- A partition `p : Nat.Partition n` belongs to $P_{o,d}$ when no odd part repeats. -/
def IsOddDistinct {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∀ x ∈ p.parts, Odd x → p.parts.count x ≤ 1

theorem isOddDistinct_iff {n : ℕ} (p : Nat.Partition n) :
    IsOddDistinct p ↔ ∀ x ∈ p.parts, Odd x → p.parts.count x ≤ 1 := by
  rfl

/-- Decidability of `IsOddDistinct`. -/
instance instDecidableIsOddDistinct {n : ℕ} (p : Nat.Partition n) :
    Decidable (IsOddDistinct p) := by
  refine decidable_of_iff (∀ x ∈ p.parts, x % 2 = 1 → p.parts.count x ≤ 1) ?_
  simp only [isOddDistinct_iff, Nat.odd_iff]

/-- A 2-modular Ferrers graph: a `YoungDiagram` in which every cell holds entry $2$ except a
chosen subset `ones` of corners holding entry $1$. -/
@[ext]
structure TwoModGraph where
  /-- The underlying Young diagram of nodes. -/
  diagram : YoungDiagram
  /-- Corner cells carrying entry $1$ (all other cells carry entry $2$). -/
  ones : Finset (ℕ × ℕ)
  /-- Every $1$-entry occurs at a corner of `diagram`. -/
  ones_subset : ones ⊆ diagram.corners

namespace TwoModGraph

/-- Decidable equality on `TwoModGraph`. -/
instance instDecidableEq : DecidableEq TwoModGraph := fun a b ↦
  decidable_of_iff (a.diagram.cells = b.diagram.cells ∧ a.ones = b.ones)
    ⟨fun ⟨h1, h2⟩ ↦ TwoModGraph.ext (by ext c; simp [h1]) h2,
      fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Entry ($1$ or $2$) at cell `c` inside `g.diagram`, and $0$ outside. -/
def entry (g : TwoModGraph) (c : ℕ × ℕ) : ℕ :=
  if c ∈ g.diagram then if c ∈ g.ones then 1 else 2 else 0

theorem entry_def (g : TwoModGraph) (c : ℕ × ℕ) :
    g.entry c = if c ∈ g.diagram then if c ∈ g.ones then 1 else 2 else 0 := by
  rfl

/-- Sum of entries in row `i` of `g` (size of row `i`). -/
def rowSize (g : TwoModGraph) (i : ℕ) : ℕ :=
  ∑ c ∈ g.diagram.row i, g.entry c

theorem rowSize_def (g : TwoModGraph) (i : ℕ) :
    g.rowSize i = ∑ c ∈ g.diagram.row i, g.entry c := by
  rfl

/-- Sum of entries in column `j` of `g` (size of column `j`). -/
def colSize (g : TwoModGraph) (j : ℕ) : ℕ :=
  ∑ c ∈ g.diagram.col j, g.entry c

theorem colSize_def (g : TwoModGraph) (j : ℕ) :
    g.colSize j = ∑ c ∈ g.diagram.col j, g.entry c := by
  rfl

/-- Total sum of all entries in `g` (the integer partitioned by `g`). -/
def size (g : TwoModGraph) : ℕ :=
  ∑ c ∈ g.diagram.cells, g.entry c

theorem size_def (g : TwoModGraph) :
    g.size = ∑ c ∈ g.diagram.cells, g.entry c := by
  rfl

/-- Durfee square size of `g`. -/
def durfee (g : TwoModGraph) : ℕ :=
  g.diagram.durfee

theorem durfee_def (g : TwoModGraph) : g.durfee = g.diagram.durfee := by
  rfl

/-- Conjugate (transposed) 2-modular Ferrers graph. -/
def conjugate (g : TwoModGraph) : TwoModGraph where
  diagram := g.diagram.transpose
  ones := g.ones.image Prod.swap
  ones_subset := by
    rw [YoungDiagram.corners_transpose]
    exact Finset.image_subset_image g.ones_subset

@[simp]
theorem conjugate_diagram (g : TwoModGraph) : g.conjugate.diagram = g.diagram.transpose := by
  rfl

@[simp]
theorem conjugate_ones (g : TwoModGraph) : g.conjugate.ones = g.ones.image Prod.swap := by
  rfl

@[simp]
theorem conjugate_conjugate (g : TwoModGraph) : g.conjugate.conjugate = g := by
  ext <;> simp [Finset.image_image]

@[simp]
theorem durfee_conjugate (g : TwoModGraph) : g.conjugate.durfee = g.durfee :=
  YoungDiagram.durfee_transpose g.diagram

theorem entry_conjugate (g : TwoModGraph) (c : ℕ × ℕ) :
    g.conjugate.entry c = g.entry c.swap := by
  simp only [entry_def, conjugate_diagram, YoungDiagram.mem_transpose, conjugate_ones]
  have hmem : c ∈ g.ones.image Prod.swap ↔ c.swap ∈ g.ones := by
    simp only [Finset.mem_image]
    exact ⟨fun ⟨d, hd, hdc⟩ ↦ by simpa [← hdc] using hd, fun h ↦ ⟨c.swap, h, Prod.swap_swap c⟩⟩
  simp [hmem]

theorem rowSize_conjugate (g : TwoModGraph) (i : ℕ) :
    g.conjugate.rowSize i = g.colSize i := by
  rw [rowSize_def, colSize_def]
  refine Finset.sum_bij (fun c _ ↦ c.swap) ?_ ?_ ?_ ?_
  · intro c hc
    rw [conjugate_diagram, YoungDiagram.mem_row_iff, YoungDiagram.mem_transpose] at hc
    rw [YoungDiagram.mem_col_iff]
    exact ⟨hc.1, hc.2⟩
  · intro c₁ _ c₂ _ h
    simpa using congrArg Prod.swap h
  · intro d hd
    rw [YoungDiagram.mem_col_iff] at hd
    refine ⟨d.swap, ?_, Prod.swap_swap d⟩
    rw [conjugate_diagram, YoungDiagram.mem_row_iff, YoungDiagram.mem_transpose, Prod.swap_swap]
    exact ⟨hd.1, hd.2⟩
  · intro c _
    exact entry_conjugate g c

theorem colSize_conjugate (g : TwoModGraph) (j : ℕ) :
    g.conjugate.colSize j = g.rowSize j := by
  simpa using (rowSize_conjugate g.conjugate j).symm

theorem size_conjugate (g : TwoModGraph) : g.conjugate.size = g.size := by
  rw [size_def, size_def]
  refine Finset.sum_bij (fun c _ ↦ c.swap) ?_ ?_ ?_ ?_
  · intro c hc
    rw [conjugate_diagram, YoungDiagram.mem_cells, YoungDiagram.mem_transpose] at hc
    exact (YoungDiagram.mem_cells _).mpr hc
  · intro c₁ _ c₂ _ h
    simpa using congrArg Prod.swap h
  · intro d hd
    refine ⟨d.swap, ?_, Prod.swap_swap d⟩
    rw [conjugate_diagram, YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_swap]
    exact (YoungDiagram.mem_cells _).mp hd
  · intro c _
    exact entry_conjugate g c

theorem ones_subset_cells (g : TwoModGraph) : g.ones ⊆ g.diagram.cells :=
  g.ones_subset.trans (YoungDiagram.corners_subset_cells g.diagram)

theorem size_eq_two_mul_card_sub_ones (g : TwoModGraph) :
    g.size + g.ones.card = 2 * g.diagram.card := by
  rw [size_def]
  have hsplit : ∀ c ∈ g.diagram.cells, g.entry c + (if c ∈ g.ones then 1 else 0) = 2 := by
    intro c hc
    have hcm : c ∈ g.diagram := (YoungDiagram.mem_cells _).mp hc
    rw [entry_def]
    simp only [hcm, ↓reduceIte]
    split_ifs <;> omega
  calc (∑ c ∈ g.diagram.cells, g.entry c) + g.ones.card
      = (∑ c ∈ g.diagram.cells, g.entry c) +
          ∑ c ∈ g.diagram.cells, (if c ∈ g.ones then 1 else 0) := by
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr g.ones_subset_cells]
        simp
    _ = ∑ c ∈ g.diagram.cells, (g.entry c + if c ∈ g.ones then 1 else 0) := by
        rw [Finset.sum_add_distrib]
    _ = ∑ _c ∈ g.diagram.cells, 2 := Finset.sum_congr rfl hsplit
    _ = 2 * g.diagram.card := by simp [mul_comm]

theorem rowSize_add_one_indicator (g : TwoModGraph) (i : ℕ) :
    g.rowSize i + (if (i, g.diagram.rowLen i - 1) ∈ g.ones then 1 else 0) =
      2 * g.diagram.rowLen i := by
  rw [rowSize_def]
  have hsum_ind : (∑ c ∈ g.diagram.row i, if c ∈ g.ones then 1 else 0) =
      if (i, g.diagram.rowLen i - 1) ∈ g.ones then 1 else 0 := by
    split_ifs with hmem
    · have hcor : YoungDiagram.IsCorner g.diagram (i, g.diagram.rowLen i - 1) :=
        (YoungDiagram.mem_corners).mp (g.ones_subset hmem)
      have hrow : (i, g.diagram.rowLen i - 1) ∈ g.diagram.row i :=
        (YoungDiagram.mem_row_iff).mpr ⟨hcor.mem, rfl⟩
      rw [Finset.sum_eq_single (i, g.diagram.rowLen i - 1)]
      · simp [hmem]
      · intro c hc hne
        have hnot : c ∉ g.ones := by
          intro h1
          have hc_cor : YoungDiagram.IsCorner g.diagram c :=
            (YoungDiagram.mem_corners).mp (g.ones_subset h1)
          have hfst : c.1 = i := ((YoungDiagram.mem_row_iff).mp hc).2
          exact hne (hc_cor.eq_of_fst_eq hcor hfst)
        simp [hnot]
      · intro habs; exact absurd hrow habs
    · apply Finset.sum_eq_zero
      intro c hc
      have hnot : c ∉ g.ones := by
        intro h1
        have hc_cor : YoungDiagram.IsCorner g.diagram c :=
          (YoungDiagram.mem_corners).mp (g.ones_subset h1)
        have hfst : c.1 = i := ((YoungDiagram.mem_row_iff).mp hc).2
        have hrl := hc_cor.rowLen_eq_snd_add_one
        rw [hfst] at hrl
        have hceq : c = (i, g.diagram.rowLen i - 1) := Prod.ext hfst (by omega)
        exact hmem (hceq ▸ h1)
      simp [hnot]
  rw [← hsum_ind, ← Finset.sum_add_distrib]
  have htwo : ∀ c ∈ g.diagram.row i, g.entry c + (if c ∈ g.ones then 1 else 0) = 2 := by
    intro c hc
    have hcm : c ∈ g.diagram := ((YoungDiagram.mem_row_iff).mp hc).1
    rw [entry_def]
    simp only [hcm, ↓reduceIte]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul,
    ← YoungDiagram.rowLen_eq_card, mul_comm]

theorem colSize_add_one_indicator (g : TwoModGraph) (j : ℕ) :
    g.colSize j + (if (g.diagram.colLen j - 1, j) ∈ g.ones then 1 else 0) =
      2 * g.diagram.colLen j := by
  have h := rowSize_add_one_indicator g.conjugate j
  rw [rowSize_conjugate, conjugate_diagram, YoungDiagram.rowLen_transpose, conjugate_ones] at h
  have hmem : (j, g.diagram.colLen j - 1) ∈ g.ones.image Prod.swap ↔
      (g.diagram.colLen j - 1, j) ∈ g.ones := by
    simp only [Finset.mem_image]
    exact ⟨fun ⟨d, hd, hdeq⟩ ↦ by
      have : d = (g.diagram.colLen j - 1, j) := by
        simpa using congrArg Prod.swap hdeq
      rwa [← this],
      fun h1 ↦ ⟨(g.diagram.colLen j - 1, j), h1, rfl⟩⟩
  simpa [hmem] using h

theorem rowSize_eq_zero_iff (g : TwoModGraph) (i : ℕ) :
    g.rowSize i = 0 ↔ g.diagram.rowLen i = 0 := by
  have h := rowSize_add_one_indicator g i
  split_ifs at h with h1
  · have hcor : YoungDiagram.IsCorner g.diagram (i, g.diagram.rowLen i - 1) :=
      (YoungDiagram.mem_corners).mp (g.ones_subset h1)
    have hpos : 0 < g.diagram.rowLen i := by
      have := hcor.mem
      rw [YoungDiagram.mem_iff_lt_rowLen] at this
      omega
    omega
  · omega

theorem rowSize_anti (g : TwoModGraph) {i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) :
    g.rowSize i₂ ≤ g.rowSize i₁ := by
  have h1 := rowSize_add_one_indicator g i₁
  have h2 := rowSize_add_one_indicator g i₂
  have hle : g.diagram.rowLen i₂ ≤ g.diagram.rowLen i₁ := g.diagram.rowLen_anti i₁ i₂ hi
  rcases eq_or_lt_of_le hi with rfl | hlt
  · exact le_refl _
  · by_cases hone : (i₁, g.diagram.rowLen i₁ - 1) ∈ g.ones
    · have hcor : YoungDiagram.IsCorner g.diagram (i₁, g.diagram.rowLen i₁ - 1) :=
        (YoungDiagram.mem_corners).mp (g.ones_subset hone)
      have hbelow := hcor.below_notMem
      have hlt_len : g.diagram.rowLen i₂ < g.diagram.rowLen i₁ := by
        by_contra hge
        push Not at hge
        have hmem2 : (i₂, g.diagram.rowLen i₁ - 1) ∈ g.diagram := by
          rw [YoungDiagram.mem_iff_lt_rowLen]
          have hpos : 0 < g.diagram.rowLen i₁ := by
            have := hcor.mem
            rw [YoungDiagram.mem_iff_lt_rowLen] at this
            omega
          omega
        exact hbelow (g.diagram.up_left_mem (by omega) (le_refl _) hmem2)
      simp only [hone, ↓reduceIte] at h1
      split_ifs at h2 <;> omega
    · simp only [hone, ↓reduceIte, add_zero] at h1
      split_ifs at h2 <;> omega

theorem rowSize_lt_of_odd (g : TwoModGraph) {i₁ i₂ : ℕ} (hi : i₁ < i₂)
    (hodd : Odd (g.rowSize i₁)) : g.rowSize i₂ < g.rowSize i₁ := by
  have h1 := rowSize_add_one_indicator g i₁
  have h2 := rowSize_add_one_indicator g i₂
  have hone : (i₁, g.diagram.rowLen i₁ - 1) ∈ g.ones := by
    by_contra hnot
    simp only [hnot, ↓reduceIte, add_zero] at h1
    obtain ⟨m, hm⟩ := hodd
    omega
  have hcor : YoungDiagram.IsCorner g.diagram (i₁, g.diagram.rowLen i₁ - 1) :=
    (YoungDiagram.mem_corners).mp (g.ones_subset hone)
  have hbelow := hcor.below_notMem
  have hlt_len : g.diagram.rowLen i₂ < g.diagram.rowLen i₁ := by
    by_contra hge
    push Not at hge
    have hpos : 0 < g.diagram.rowLen i₁ := by
      have := hcor.mem
      rw [YoungDiagram.mem_iff_lt_rowLen] at this
      omega
    have hmem2 : (i₂, g.diagram.rowLen i₁ - 1) ∈ g.diagram := by
      rw [YoungDiagram.mem_iff_lt_rowLen]
      omega
    exact hbelow (g.diagram.up_left_mem (by omega) (le_refl _) hmem2)
  simp only [hone, ↓reduceIte] at h1
  split_ifs at h2 <;> omega

theorem sum_rowSize_eq_size (g : TwoModGraph) :
    ∑ i ∈ Finset.range (g.diagram.colLen 0), g.rowSize i = g.size := by
  rw [size_def]
  simp only [rowSize_def]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext c
    simp only [Finset.mem_biUnion, Finset.mem_range, YoungDiagram.mem_row_iff,
      YoungDiagram.mem_cells]
    constructor
    · rintro ⟨_, _, hc, _⟩; exact hc
    · intro hc
      refine ⟨c.1, ?_, hc, rfl⟩
      rw [← YoungDiagram.mem_iff_lt_colLen]
      exact g.diagram.up_left_mem (le_refl _) (Nat.zero_le _) hc
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hci hcj
    rw [YoungDiagram.mem_row_iff] at hci hcj
    exact hij (hci.2.symm.trans hcj.2)

/-- Successive rank vector $r_j = \mathrm{rowSize}(j) - \mathrm{colSize}(j)$ of a 2-modular
Ferrers graph. -/
def succRank2Mod (g : TwoModGraph) (i : Fin g.durfee) : ℤ :=
  (g.rowSize i.1 : ℤ) - (g.colSize i.1 : ℤ)

theorem succRank2Mod_def (g : TwoModGraph) (i : Fin g.durfee) :
    g.succRank2Mod i = (g.rowSize i.1 : ℤ) - (g.colSize i.1 : ℤ) := by
  rfl

/-- Two 2-modular Ferrers graphs have the same successive rank vector. -/
def SameSuccRank2Mod (g h : TwoModGraph) : Prop :=
  ∃ hd : h.durfee = g.durfee,
    ∀ i : Fin g.durfee, h.succRank2Mod (i.cast hd.symm) = g.succRank2Mod i

theorem sameSuccRank2Mod_iff (g h : TwoModGraph) :
    SameSuccRank2Mod g h ↔
      ∃ hd : h.durfee = g.durfee,
        ∀ i : Fin g.durfee, h.succRank2Mod (i.cast hd.symm) = g.succRank2Mod i := by
  rfl

/-- Minimal basis partition in $P_{o,d}$: minimizes `size` among all 2-modular Ferrers graphs
with the same successive rank vector. -/
def IsMinBasis2Mod (g : TwoModGraph) : Prop :=
  ∀ h : TwoModGraph, SameSuccRank2Mod g h → g.size ≤ h.size

theorem isMinBasis2Mod_iff (g : TwoModGraph) :
    IsMinBasis2Mod g ↔ ∀ h : TwoModGraph, SameSuccRank2Mod g h → g.size ≤ h.size := by
  rfl

/-- Set of column sizes strictly to the right of the Durfee square of `g`. -/
def rightArmColSizes (g : TwoModGraph) : Finset ℕ :=
  (Finset.range g.diagram.durfeeRightArm.rowLens.length).image fun c ↦ g.colSize (g.durfee + c)

theorem rightArmColSizes_def (g : TwoModGraph) :
    g.rightArmColSizes =
      (Finset.range g.diagram.durfeeRightArm.rowLens.length).image
        fun c ↦ g.colSize (g.durfee + c) := by
  rfl

/-- Set of row sizes strictly below the Durfee square of `g`. -/
def bottomLegRowSizes (g : TwoModGraph) : Finset ℕ :=
  (Finset.range g.diagram.durfeeBottomLeg.rowLens.length).image fun r ↦ g.rowSize (g.durfee + r)

theorem bottomLegRowSizes_def (g : TwoModGraph) :
    g.bottomLegRowSizes =
      (Finset.range g.diagram.durfeeBottomLeg.rowLens.length).image
        fun r ↦ g.rowSize (g.durfee + r) := by
  rfl

/-- Basis partition in $P_{o,d}$: no row below the Durfee square equals in *size* any column
to the right of the Durfee square. -/
def IsBasis2Mod (g : TwoModGraph) : Prop :=
  Disjoint g.rightArmColSizes g.bottomLegRowSizes

theorem isBasis2Mod_iff (g : TwoModGraph) :
    IsBasis2Mod g ↔ Disjoint g.rightArmColSizes g.bottomLegRowSizes := by
  rfl

/-- Decidability of `IsBasis2Mod`. -/
instance instDecidableIsBasis2Mod (g : TwoModGraph) : Decidable (IsBasis2Mod g) :=
  decidable_of_iff (Disjoint g.rightArmColSizes g.bottomLegRowSizes) (isBasis2Mod_iff g).symm

/-- Structural characterization of minimal basis partitions in $P_{o,d}$: no row below $D(g)$
equals in *length* a column to the right of $D(g)$, and if the last successive rank is $0$ then
the bottom-right corner of $D(g)$ holds entry $1$. -/
def minBasis2ModChar (g : TwoModGraph) : Prop :=
  basisChar g.diagram ∧
    ∀ hk : 0 < g.durfee,
      g.succRank2Mod ⟨g.durfee - 1, by omega⟩ = 0 →
        (g.durfee - 1, g.durfee - 1) ∈ g.ones

theorem minBasis2ModChar_iff (g : TwoModGraph) :
    minBasis2ModChar g ↔
      basisChar g.diagram ∧
        ∀ hk : 0 < g.durfee,
          g.succRank2Mod ⟨g.durfee - 1, by omega⟩ = 0 →
            (g.durfee - 1, g.durfee - 1) ∈ g.ones := by
  rfl

/-- Decidability of `minBasis2ModChar`. -/
instance instDecidableMinBasis2ModChar (g : TwoModGraph) : Decidable (minBasis2ModChar g) :=
  decidable_of_iff
    (basisChar g.diagram ∧
      ∀ hk : 0 < g.durfee,
        g.succRank2Mod ⟨g.durfee - 1, by omega⟩ = 0 →
          (g.durfee - 1, g.durfee - 1) ∈ g.ones)
    (minBasis2ModChar_iff g).symm

/-- Signature $\psi(\beta)$ of a basis partition in $P_{o,d}$: number of distinct row sizes
below the Durfee square. -/
def sig2Mod (g : TwoModGraph) : ℕ :=
  g.bottomLegRowSizes.card

theorem sig2Mod_def (g : TwoModGraph) : g.sig2Mod = g.bottomLegRowSizes.card := by
  rfl

/-- $\ell$-signature $\lambda(\mu)$ of a 2-modular graph: number of distinct row *lengths*
below the Durfee square. -/
def lsig2Mod (g : TwoModGraph) : ℕ :=
  bottomDistinctCount g.diagram

theorem lsig2Mod_def (g : TwoModGraph) : g.lsig2Mod = bottomDistinctCount g.diagram := by
  rfl

/-- Primary partition in $P_{o,d}$: no nodes below the Durfee square. -/
def IsPrimary2Mod (g : TwoModGraph) : Prop :=
  g.diagram.durfeeBottomLeg = ⊥

theorem isPrimary2Mod_iff (g : TwoModGraph) :
    IsPrimary2Mod g ↔ g.diagram.durfeeBottomLeg = ⊥ := by
  rfl

/-- Decidability of `IsPrimary2Mod`. -/
instance instDecidableIsPrimary2Mod (g : TwoModGraph) : Decidable (IsPrimary2Mod g) := by
  refine decidable_of_iff (g.diagram.durfeeBottomLeg.cells = ∅) ?_
  rw [isPrimary2Mod_iff]
  constructor
  · intro h
    ext c
    simp [h]
  · intro h
    simp [h]

end TwoModGraph

theorem halfCeil_sortedGE {n : ℕ} (p : Nat.Partition n) :
    ((YoungDiagram.ofPartition p).rowLens.map fun x ↦ (x + 1) / 2).SortedGE := by
  have hs := List.sortedGE_iff_pairwise.mp (YoungDiagram.ofPartition p).rowLens_sorted
  rw [List.sortedGE_iff_pairwise, List.pairwise_map]
  exact hs.imp fun hab ↦ by omega

/-- Convert a partition `p ∈ P_{o,d}` (non-repeating odd parts) into its 2-modular Ferrers
graph. -/
def twoModOfOddDistinct {n : ℕ} (p : Nat.Partition n) (hp : IsOddDistinct p) : TwoModGraph where
  diagram :=
    YoungDiagram.ofRowLens ((YoungDiagram.ofPartition p).rowLens.map fun x ↦ (x + 1) / 2)
      (halfCeil_sortedGE p)
  ones :=
    let L := (YoungDiagram.ofPartition p).rowLens
    ((Finset.range L.length).filter fun i ↦ Odd (L.getD i 0)).image
      fun i ↦ (i, (L.getD i 0 + 1) / 2 - 1)
  ones_subset := by
    intro c hc
    rw [YoungDiagram.mem_corners, YoungDiagram.isCorner_def]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hc
    obtain ⟨i, ⟨hi, hodd⟩, rfl⟩ := hc
    set L := (YoungDiagram.ofPartition p).rowLens with hL_def
    have hget : L.getD i 0 = L[i] := List.getD_eq_getElem _ _ hi
    rw [hget] at hodd ⊢
    have hpos : 0 < L[i] := YoungDiagram.pos_of_mem_rowLens _ _ (List.getElem_mem hi)
    have hrl : (YoungDiagram.ofRowLens (L.map fun x ↦ (x + 1) / 2)
        (halfCeil_sortedGE p)).rowLen i = (L[i] + 1) / 2 := by
      have hi' : i < (L.map fun x ↦ (x + 1) / 2).length := by simpa
      simpa using YoungDiagram.rowLen_ofRowLens (w := L.map fun x ↦ (x + 1) / 2)
        (hw := halfCeil_sortedGE p) ⟨i, hi'⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [YoungDiagram.mem_iff_lt_rowLen, hrl]
      omega
    · rw [YoungDiagram.mem_iff_lt_rowLen, hrl]
      omega
    · rw [YoungDiagram.mem_ofRowLens]
      rintro ⟨hi1, hlt⟩
      simp only [List.length_map, List.getElem_map] at hi1 hlt
      have hi1' : i + 1 < L.length := by simpa [hL_def] using hi1
      have hlt' : (L[i] + 1) / 2 - 1 < (L[i + 1] + 1) / 2 := by simpa [hL_def] using hlt
      have hs := List.sortedGE_iff_pairwise.mp (YoungDiagram.ofPartition p).rowLens_sorted
      have hge : L[i + 1] ≤ L[i] := List.pairwise_iff_getElem.mp hs i (i + 1) hi hi1' (by omega)
      have hne : L[i + 1] ≠ L[i] := by
        intro heq
        set x := L[i] with hx_def
        have hLsort : L = p.parts.sort (· ≥ ·) :=
          hL_def.trans (YoungDiagram.rowLens_ofPartition_eq_sort_parts p)
        have hmem : x ∈ p.parts := by
          have h1 : x ∈ L := hx_def ▸ List.getElem_mem hi
          rw [hLsort] at h1
          exact (Multiset.mem_sort (· ≥ ·)).mp h1
        have hcnt_le : p.parts.count x ≤ 1 := hp x hmem hodd
        have hcnt_L : L.count x = p.parts.count x := by
          rw [hLsort, ← Multiset.coe_count]
          exact congrArg (fun m ↦ Multiset.count x m) (Multiset.sort_eq p.parts (· ≥ ·))
        have htwo : 2 ≤ L.count x := by
          rw [List.count_eq_length_filter]
          have hnodup : ({i, i + 1} : Finset ℕ).card ≤
              ((Finset.range L.length).filter fun j ↦ L.getD j 0 = x).card := by
            refine Finset.card_le_card ?_
            intro j hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            simp only [Finset.mem_filter, Finset.mem_range]
            rcases hj with rfl | rfl
            · exact ⟨hi, by rw [List.getD_eq_getElem _ _ hi]⟩
            · exact ⟨hi1', by rw [List.getD_eq_getElem _ _ hi1', heq]⟩
          have hcard : ({i, i + 1} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
          have hflt : ((Finset.range L.length).filter fun j ↦ L.getD j 0 = x).card =
              (L.filter (· == x)).length := by
            have hLmap : L = (List.range L.length).map fun j ↦ L.getD j 0 := by
              apply List.ext_getElem
              · simp
              · intro j hj _
                simp only [List.getElem_map, List.getElem_range]
                exact (List.getD_eq_getElem _ _ hj).symm
            conv_rhs => rw [hLmap, List.filter_map, List.length_map]
            rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
            congr 1
            ext j
            simp
          omega
        omega
      obtain ⟨m, hm⟩ := hodd
      omega

theorem twoModOfOddDistinct_diagram {n : ℕ} (p : Nat.Partition n) (hp : IsOddDistinct p) :
    (twoModOfOddDistinct p hp).diagram =
      YoungDiagram.ofRowLens ((YoungDiagram.ofPartition p).rowLens.map fun x ↦ (x + 1) / 2)
        (halfCeil_sortedGE p) := by
  rfl

theorem twoModOfOddDistinct_ones {n : ℕ} (p : Nat.Partition n) (hp : IsOddDistinct p) :
    (twoModOfOddDistinct p hp).ones =
      let L := (YoungDiagram.ofPartition p).rowLens
      ((Finset.range L.length).filter fun i ↦ Odd (L.getD i 0)).image
        fun i ↦ (i, (L.getD i 0 + 1) / 2 - 1) := by
  rfl

/-- Convert a 2-modular Ferrers graph `g` into its corresponding partition of `g.size`. -/
def oddDistinctOfTwoMod (g : TwoModGraph) : Nat.Partition g.size where
  parts := ((List.range (g.diagram.colLen 0)).map fun i ↦ g.rowSize i : Multiset ℕ)
  parts_pos := by
    intro x hx
    rw [Multiset.mem_coe, List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [List.mem_range] at hi
    have hpos : g.diagram.rowLen i ≠ 0 := by
      intro h0
      have hmem : (i, 0) ∈ g.diagram := (YoungDiagram.mem_iff_lt_colLen).mpr hi
      rw [YoungDiagram.mem_iff_lt_rowLen, h0] at hmem
      omega
    have hne : g.rowSize i ≠ 0 := mt (g.rowSize_eq_zero_iff i).mp hpos
    omega
  parts_sum := by
    rw [Multiset.sum_coe]
    have hsum : ((List.range (g.diagram.colLen 0)).map fun i ↦ g.rowSize i).sum =
        ∑ i ∈ Finset.range (g.diagram.colLen 0), g.rowSize i := rfl
    rw [hsum]
    exact g.sum_rowSize_eq_size

theorem oddDistinctOfTwoMod_parts (g : TwoModGraph) :
    (oddDistinctOfTwoMod g).parts =
      ((List.range (g.diagram.colLen 0)).map fun i ↦ g.rowSize i : Multiset ℕ) := by
  rfl

theorem isOddDistinct_oddDistinctOfTwoMod (g : TwoModGraph) :
    IsOddDistinct (oddDistinctOfTwoMod g) := by
  intro x _ hodd
  have hL : (oddDistinctOfTwoMod g).parts =
      ((List.range (g.diagram.colLen 0)).map fun i ↦ g.rowSize i : Multiset ℕ) := rfl
  rw [hL, Multiset.coe_count, List.count_eq_length_filter]
  have hflt : (((List.range (g.diagram.colLen 0)).map fun i ↦ g.rowSize i).filter
      (· == x)).length =
      ((Finset.range (g.diagram.colLen 0)).filter fun i ↦ g.rowSize i = x).card := by
    rw [List.filter_map, List.length_map,
      ← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
    congr 1
    ext i
    simp
  rw [hflt]
  refine Finset.card_le_one.mpr ?_
  intro i₁ hi₁ i₂ hi₂
  simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt_sz := g.rowSize_lt_of_odd hlt (hi₁.2.symm ▸ hodd)
    omega
  · have hlt_sz := g.rowSize_lt_of_odd hgt (hi₂.2.symm ▸ hodd)
    omega

/-- Special partitions $\Psi$: partitions whose parts differ by at least $4$, with strict
inequality $> 4$ whenever a part in the pair is odd. -/
def IsSpecialPartition {n : ℕ} (p : Nat.Partition n) : Prop :=
  let L := (YoungDiagram.ofPartition p).rowLens
  ∀ (i : ℕ) (h : i + 1 < L.length),
    L[i + 1] + 4 ≤ L[i] ∧ (Odd L[i] ∨ Odd L[i + 1] → L[i + 1] + 5 ≤ L[i])

theorem isSpecialPartition_iff {n : ℕ} (p : Nat.Partition n) :
    IsSpecialPartition p ↔
      ∀ (i : ℕ) (h : i + 1 < (YoungDiagram.ofPartition p).rowLens.length),
        (YoungDiagram.ofPartition p).rowLens[i + 1] + 4 ≤
          (YoungDiagram.ofPartition p).rowLens[i] ∧
        (Odd (YoungDiagram.ofPartition p).rowLens[i] ∨
            Odd (YoungDiagram.ofPartition p).rowLens[i + 1] →
          (YoungDiagram.ofPartition p).rowLens[i + 1] + 5 ≤
            (YoungDiagram.ofPartition p).rowLens[i]) := by
  rfl

/-- Decidability of `IsSpecialPartition`. -/
instance instDecidableIsSpecialPartition {n : ℕ} (p : Nat.Partition n) :
    Decidable (IsSpecialPartition p) := by
  refine decidable_of_iff
    (∀ i : Fin (YoungDiagram.ofPartition p).rowLens.length,
      (h : i.1 + 1 < (YoungDiagram.ofPartition p).rowLens.length) →
      (YoungDiagram.ofPartition p).rowLens[i.1 + 1] + 4 ≤
        (YoungDiagram.ofPartition p).rowLens[i.1] ∧
        ((YoungDiagram.ofPartition p).rowLens[i.1] % 2 = 1 ∨
            (YoungDiagram.ofPartition p).rowLens[i.1 + 1] % 2 = 1 →
          (YoungDiagram.ofPartition p).rowLens[i.1 + 1] + 5 ≤
            (YoungDiagram.ofPartition p).rowLens[i.1])) ?_
  simp only [isSpecialPartition_iff, Nat.odd_iff]
  exact ⟨fun H i h ↦ H ⟨i, by omega⟩ h, fun H i h ↦ H i.1 h⟩

/-- Literal printed gap count $\ell$: number of indices $i$ with $b_i - b_{i+1} > 4$ under the
convention $b_{k+1} = -2$. -/
def specialGapCount {n : ℕ} (p : Nat.Partition n) : ℕ :=
  let L := (YoungDiagram.ofPartition p).rowLens
  (Finset.univ.filter fun i : Fin L.length ↦
    if h : i.1 + 1 < L.length then L[i.1 + 1] + 4 < L[i.1] else 2 < L[i.1]).card

theorem specialGapCount_def {n : ℕ} (p : Nat.Partition n) :
    specialGapCount p =
      (Finset.univ.filter fun i : Fin (YoungDiagram.ofPartition p).rowLens.length ↦
        if h : i.1 + 1 < (YoungDiagram.ofPartition p).rowLens.length then
          (YoungDiagram.ofPartition p).rowLens[i.1 + 1] + 4 <
            (YoungDiagram.ofPartition p).rowLens[i.1]
        else 2 < (YoungDiagram.ofPartition p).rowLens[i.1]).card := by
  rfl

/-- Exact number $\ell^*(\tilde\pi)$ of distinct column sizes to the right of the Durfee square
in the primary $P_{o,d}$-partition corresponding to a special partition $\tilde\pi$:
counts odd parts $\ge 3$ plus gaps with $\lfloor b_i/2 \rfloor - \lceil b_{i+1}/2 \rceil \ge 3$
(with $b_{k+1} = -2$, i.e. $b_k \ge 4$ at the last index). -/
def specialTrueBlockCount {n : ℕ} (p : Nat.Partition n) : ℕ :=
  let L := (YoungDiagram.ofPartition p).rowLens
  (Finset.univ.filter fun i : Fin L.length ↦ L[i.1] % 2 = 1 ∧ 3 ≤ L[i.1]).card +
  (Finset.univ.filter fun i : Fin L.length ↦
    if h : i.1 + 1 < L.length then
      (L[i.1 + 1] + 1) / 2 + 3 ≤ L[i.1] / 2
    else 4 ≤ L[i.1]).card

theorem specialTrueBlockCount_def {n : ℕ} (p : Nat.Partition n) :
    specialTrueBlockCount p =
      (Finset.univ.filter fun i : Fin (YoungDiagram.ofPartition p).rowLens.length ↦
        (YoungDiagram.ofPartition p).rowLens[i.1] % 2 = 1 ∧
          3 ≤ (YoungDiagram.ofPartition p).rowLens[i.1]).card +
      (Finset.univ.filter fun i : Fin (YoungDiagram.ofPartition p).rowLens.length ↦
        if h : i.1 + 1 < (YoungDiagram.ofPartition p).rowLens.length then
          ((YoungDiagram.ofPartition p).rowLens[i.1 + 1] + 1) / 2 + 3 ≤
            (YoungDiagram.ofPartition p).rowLens[i.1] / 2
        else 4 ≤ (YoungDiagram.ofPartition p).rowLens[i.1]).card := by
  rfl

/-- Number of odd parts $\nu_o(p)$ of a partition `p`. -/
def oddPartCount {n : ℕ} (p : Nat.Partition n) : ℕ :=
  (p.parts.filter fun x ↦ x % 2 = 1).card

theorem oddPartCount_def {n : ℕ} (p : Nat.Partition n) :
    oddPartCount p = (p.parts.filter fun x ↦ x % 2 = 1).card := by
  rfl

/-- Number $b_{o,d}(n)$ of basis partitions of $n$ in $P_{o,d}$. -/
def basis2ModCount (n : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Nat.Partition n ↦
    ∃ hp : IsOddDistinct p, (twoModOfOddDistinct p hp).IsBasis2Mod).card

theorem basis2ModCount_def (n : ℕ) :
    basis2ModCount n =
      (Finset.univ.filter fun p : Nat.Partition n ↦
        ∃ hp : IsOddDistinct p, (twoModOfOddDistinct p hp).IsBasis2Mod).card := by
  rfl

/-- Number $b_{o,d}(n; j)$ of basis partitions of $n$ in $P_{o,d}$ with signature $j$. -/
def basis2ModSigCount (n j : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Nat.Partition n ↦
    ∃ hp : IsOddDistinct p,
      (twoModOfOddDistinct p hp).IsBasis2Mod ∧ (twoModOfOddDistinct p hp).sig2Mod = j).card

theorem basis2ModSigCount_def (n j : ℕ) :
    basis2ModSigCount n j =
      (Finset.univ.filter fun p : Nat.Partition n ↦
        ∃ hp : IsOddDistinct p,
          (twoModOfOddDistinct p hp).IsBasis2Mod ∧
            (twoModOfOddDistinct p hp).sig2Mod = j).card := by
  rfl

/-- Number $b_{o,d}(n; j, i)$ of basis partitions of $n$ in $P_{o,d}$ with signature $j$ and
$i$ odd parts. -/
def basis2ModSigOddCount (n j i : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Nat.Partition n ↦
    ∃ hp : IsOddDistinct p,
      (twoModOfOddDistinct p hp).IsBasis2Mod ∧
        (twoModOfOddDistinct p hp).sig2Mod = j ∧ oddPartCount p = i).card

theorem basis2ModSigOddCount_def (n j i : ℕ) :
    basis2ModSigOddCount n j i =
      (Finset.univ.filter fun p : Nat.Partition n ↦
        ∃ hp : IsOddDistinct p,
          (twoModOfOddDistinct p hp).IsBasis2Mod ∧
            (twoModOfOddDistinct p hp).sig2Mod = j ∧ oddPartCount p = i).card := by
  rfl

/-- Weighted sum $B_e(n, b)$ over basis partitions of $n$ in $P_{o,d}$ of even signature. -/
def basisEvenWeightPoly {R : Type*} [Semiring R] (n : ℕ) (b : R) : R :=
  ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦
    ∃ hp : IsOddDistinct p,
      (twoModOfOddDistinct p hp).IsBasis2Mod ∧ Even (twoModOfOddDistinct p hp).sig2Mod),
    b ^ oddPartCount p

theorem basisEvenWeightPoly_def {R : Type*} [Semiring R] (n : ℕ) (b : R) :
    basisEvenWeightPoly n b =
      ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦
        ∃ hp : IsOddDistinct p,
          (twoModOfOddDistinct p hp).IsBasis2Mod ∧ Even (twoModOfOddDistinct p hp).sig2Mod),
        b ^ oddPartCount p := by
  rfl

/-- Weighted sum $B_o(n, b)$ over basis partitions of $n$ in $P_{o,d}$ of odd signature. -/
def basisOddWeightPoly {R : Type*} [Semiring R] (n : ℕ) (b : R) : R :=
  ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦
    ∃ hp : IsOddDistinct p,
      (twoModOfOddDistinct p hp).IsBasis2Mod ∧ Odd (twoModOfOddDistinct p hp).sig2Mod),
    b ^ oddPartCount p

theorem basisOddWeightPoly_def {R : Type*} [Semiring R] (n : ℕ) (b : R) :
    basisOddWeightPoly n b =
      ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦
        ∃ hp : IsOddDistinct p,
          (twoModOfOddDistinct p hp).IsBasis2Mod ∧ Odd (twoModOfOddDistinct p hp).sig2Mod),
        b ^ oddPartCount p := by
  rfl

/-! ### Canonical Bijection Between `TwoModGraph` and $P_{o,d}$ -/

theorem rowSize_twoModOfOddDistinct {n : ℕ} (p : Nat.Partition n) (hp : IsOddDistinct p)
    (i : ℕ) : (twoModOfOddDistinct p hp).rowSize i = (YoungDiagram.ofPartition p).rowLen i := by
  have h1 := (twoModOfOddDistinct p hp).rowSize_add_one_indicator i
  set L := (YoungDiagram.ofPartition p).rowLens with hL_def
  have hrl_map : ∀ j, (twoModOfOddDistinct p hp).diagram.rowLen j =
      if h : j < L.length then (L[j] + 1) / 2 else 0 := by
    intro j
    rw [twoModOfOddDistinct_diagram]
    split_ifs with hj
    · have hj' : j < ((YoungDiagram.ofPartition p).rowLens.map fun x ↦ (x + 1) / 2).length := by
        simpa [← hL_def] using hj
      simpa [← hL_def] using YoungDiagram.rowLen_ofRowLens
        (w := (YoungDiagram.ofPartition p).rowLens.map fun x ↦ (x + 1) / 2)
        (hw := halfCeil_sortedGE p) ⟨j, hj'⟩
    · by_contra hne
      have hmem : (j, 0) ∈ YoungDiagram.ofRowLens
          ((YoungDiagram.ofPartition p).rowLens.map fun x ↦ (x + 1) / 2)
          (halfCeil_sortedGE p) := by
        rw [YoungDiagram.mem_iff_lt_rowLen]
        omega
      rw [YoungDiagram.mem_ofRowLens] at hmem
      simp only [List.length_map, ← hL_def] at hmem
      exact hj hmem.1
  have hrl_i := hrl_map i
  have hones_mem : (i, (twoModOfOddDistinct p hp).diagram.rowLen i - 1) ∈
      (twoModOfOddDistinct p hp).ones ↔
      ∃ h : i < L.length, Odd L[i] := by
    rw [twoModOfOddDistinct_ones, ← hL_def, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, heq⟩
      rw [Finset.mem_filter, Finset.mem_range] at hj
      have hij : j = i := congrArg Prod.fst heq
      subst hij
      have hj2 : Odd (L.getD j 0) := hj.2
      rw [List.getD_eq_getElem _ _ hj.1] at hj2
      exact ⟨hj.1, hj2⟩
    · rintro ⟨hi, hodd⟩
      refine ⟨i, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨hi, by rwa [List.getD_eq_getElem _ _ hi]⟩
      · ext
        · rfl
        · simp only [hrl_i, hi, ↓reduceDIte, List.getD_eq_getElem _ _ hi]
  by_cases hi : i < L.length
  · have hget : L[i] = (YoungDiagram.ofPartition p).rowLen i := YoungDiagram.get_rowLens
    rw [hrl_i, dite_eq_left_of_eq_true (eq_true hi)] at h1
    by_cases hodd : Odd L[i]
    · have hmem : (i, (twoModOfOddDistinct p hp).diagram.rowLen i - 1) ∈
          (twoModOfOddDistinct p hp).ones := hones_mem.mpr ⟨hi, hodd⟩
      rw [hrl_i, dite_eq_left_of_eq_true (eq_true hi)] at hmem
      simp only [hmem, ↓reduceIte] at h1
      obtain ⟨m, hm⟩ := hodd
      omega
    · have hnot : (i, (twoModOfOddDistinct p hp).diagram.rowLen i - 1) ∉
          (twoModOfOddDistinct p hp).ones := by
        intro hm
        exact hodd (hones_mem.mp hm).2
      rw [hrl_i, dite_eq_left_of_eq_true (eq_true hi)] at hnot
      simp only [hnot, ↓reduceIte, add_zero] at h1
      have heven : L[i] % 2 = 0 := by
        rw [Nat.odd_iff] at hodd
        omega
      omega
  · have h0 : (YoungDiagram.ofPartition p).rowLen i = 0 := by
      rw [hL_def, YoungDiagram.length_rowLens] at hi
      by_contra hne
      have hmem : (i, 0) ∈ YoungDiagram.ofPartition p := by
        rw [YoungDiagram.mem_iff_lt_rowLen]
        omega
      rw [YoungDiagram.mem_iff_lt_colLen] at hmem
      omega
    have h0' : (twoModOfOddDistinct p hp).diagram.rowLen i = 0 := by
      rw [hrl_i, dite_eq_right_of_eq_false (eq_false hi)]
    rw [h0, (twoModOfOddDistinct p hp).rowSize_eq_zero_iff]
    exact h0'

theorem colLen_zero_twoModOfOddDistinct {n : ℕ} (p : Nat.Partition n) (hp : IsOddDistinct p) :
    (twoModOfOddDistinct p hp).diagram.colLen 0 =
      (YoungDiagram.ofPartition p).rowLens.length := by
  rw [← YoungDiagram.length_rowLens]
  have hpos : ∀ x ∈ (YoungDiagram.ofPartition p).rowLens.map (fun x ↦ (x + 1) / 2), 0 < x := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hypos := YoungDiagram.pos_of_mem_rowLens _ _ hy
    omega
  have hdiag : (twoModOfOddDistinct p hp).diagram.rowLens =
      (YoungDiagram.ofPartition p).rowLens.map fun x ↦ (x + 1) / 2 := by
    rw [twoModOfOddDistinct_diagram]
    exact YoungDiagram.rowLens_ofRowLens_eq_self hpos
  rw [hdiag, List.length_map]

theorem size_twoModOfOddDistinct {n : ℕ} (p : Nat.Partition n) (hp : IsOddDistinct p) :
    (twoModOfOddDistinct p hp).size = n := by
  rw [← (twoModOfOddDistinct p hp).sum_rowSize_eq_size, colLen_zero_twoModOfOddDistinct]
  have h1 : ∑ i ∈ Finset.range (YoungDiagram.ofPartition p).rowLens.length,
      (twoModOfOddDistinct p hp).rowSize i =
      ∑ i ∈ Finset.range (YoungDiagram.ofPartition p).rowLens.length,
        (YoungDiagram.ofPartition p).rowLen i :=
    Finset.sum_congr rfl fun i _ ↦ rowSize_twoModOfOddDistinct p hp i
  rw [h1]
  have h2 : ∑ i ∈ Finset.range (YoungDiagram.ofPartition p).rowLens.length,
      (YoungDiagram.ofPartition p).rowLen i = (YoungDiagram.ofPartition p).rowLens.sum := by
    have hL : (YoungDiagram.ofPartition p).rowLens =
        (List.range (YoungDiagram.ofPartition p).rowLens.length).map
          fun i ↦ (YoungDiagram.ofPartition p).rowLen i := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        rw [List.getElem_map, List.getElem_range, YoungDiagram.get_rowLens]
    conv_rhs => rw [hL]
    rfl
  rw [h2, YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_ofPartition]

theorem oddPartCount_eq_ones_card {n : ℕ} (p : Nat.Partition n) (hp : IsOddDistinct p) :
    oddPartCount p = (twoModOfOddDistinct p hp).ones.card := by
  rw [oddPartCount_def, twoModOfOddDistinct_ones]
  set L := (YoungDiagram.ofPartition p).rowLens with hL_def
  rw [Finset.card_image_of_injective _ (fun a b h ↦ congrArg Prod.fst h)]
  have hLsort : (L : Multiset ℕ) = p.parts := by
    rw [hL_def, YoungDiagram.rowLens_ofPartition_eq_sort_parts]
    exact Multiset.sort_eq p.parts (· ≥ ·)
  rw [← hLsort, Multiset.filter_coe, Multiset.coe_card]
  have hLmap : L = (List.range L.length).map fun j ↦ L.getD j 0 := by
    apply List.ext_getElem
    · simp
    · intro j hj _
      simp only [List.getElem_map, List.getElem_range]
      exact (List.getD_eq_getElem _ _ hj).symm
  conv_lhs => rw [hLmap, List.filter_map, List.length_map]
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
  congr 1
  ext j
  simp [Nat.odd_iff]

theorem rowLens_ofPartition_oddDistinctOfTwoMod (g : TwoModGraph) :
    (YoungDiagram.ofPartition (oddDistinctOfTwoMod g)).rowLens =
      (List.range (g.diagram.colLen 0)).map fun i ↦ g.rowSize i := by
  rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, oddDistinctOfTwoMod_parts]
  have hsorted : ((List.range (g.diagram.colLen 0)).map fun i ↦ g.rowSize i).SortedGE := by
    rw [List.sortedGE_iff_pairwise, List.pairwise_map]
    exact (List.pairwise_lt_range).imp fun hab ↦ g.rowSize_anti (le_of_lt hab)
  have hperm : ((List.range (g.diagram.colLen 0)).map fun i ↦ g.rowSize i).Perm
      (((List.range (g.diagram.colLen 0)).map fun i ↦ g.rowSize i :
        Multiset ℕ).sort (· ≥ ·)) := by
    rw [← Multiset.coe_eq_coe]
    exact (Multiset.sort_eq _ (· ≥ ·)).symm
  exact hperm.symm.eq_of_pairwise (fun a _ b _ hab hba ↦ le_antisymm hba hab)
    (Multiset.pairwise_sort _ _) (List.sortedGE_iff_pairwise.mp hsorted)

theorem twoModOfOddDistinct_oddDistinctOfTwoMod (g : TwoModGraph) :
    twoModOfOddDistinct (oddDistinctOfTwoMod g) (isOddDistinct_oddDistinctOfTwoMod g) = g := by
  have hL := rowLens_ofPartition_oddDistinctOfTwoMod g
  have hhalf : ∀ i < g.diagram.colLen 0, (g.rowSize i + 1) / 2 = g.diagram.rowLen i := by
    intro i hi
    have h1 := g.rowSize_add_one_indicator i
    have hpos : 0 < g.diagram.rowLen i := by
      have hmem : (i, 0) ∈ g.diagram := (YoungDiagram.mem_iff_lt_colLen).mpr hi
      rw [YoungDiagram.mem_iff_lt_rowLen] at hmem
      omega
    split_ifs at h1 <;> omega
  have hmap_eq : ((YoungDiagram.ofPartition (oddDistinctOfTwoMod g)).rowLens.map
      fun x ↦ (x + 1) / 2) = g.diagram.rowLens := by
    rw [hL, List.map_map]
    apply List.ext_getElem
    · simp [YoungDiagram.length_rowLens]
    · intro i hi _
      simp only [List.getElem_map, Function.comp_apply, List.getElem_range]
      rw [YoungDiagram.get_rowLens]
      exact hhalf i (by simpa using hi)
  ext c
  · change c ∈ (twoModOfOddDistinct _ _).diagram ↔ c ∈ g.diagram
    rw [twoModOfOddDistinct_diagram, YoungDiagram.mem_ofRowLens]
    simp only [hmap_eq]
    rw [← YoungDiagram.mem_ofRowLens (hw := g.diagram.rowLens_sorted),
      YoungDiagram.ofRowLens_to_rowLens_eq_self]
  · rw [twoModOfOddDistinct_ones, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range] at hi
      have hi' : i < g.diagram.colLen 0 := by simpa [hL] using hi.1
      have hget : (YoungDiagram.ofPartition (oddDistinctOfTwoMod g)).rowLens.getD i 0 =
          g.rowSize i := by
        rw [List.getD_eq_getElem _ _ hi.1]
        simp [hL]
      rw [hget, hhalf i hi']
      rw [hget] at hi
      have h1 := g.rowSize_add_one_indicator i
      by_contra hnot
      simp only [hnot, ↓reduceIte, add_zero] at h1
      obtain ⟨m, hm⟩ := hi.2
      omega
    · intro hc
      have hcor : YoungDiagram.IsCorner g.diagram c :=
        (YoungDiagram.mem_corners).mp (g.ones_subset hc)
      have hi' : c.1 < g.diagram.colLen 0 := hcor.fst_lt_colLen_zero
      have hi : c.1 < (YoungDiagram.ofPartition (oddDistinctOfTwoMod g)).rowLens.length := by
        simpa [hL] using hi'
      have hget : (YoungDiagram.ofPartition (oddDistinctOfTwoMod g)).rowLens.getD c.1 0 =
          g.rowSize c.1 := by
        rw [List.getD_eq_getElem _ _ hi]
        simp [hL]
      have hrl := hcor.rowLen_eq_snd_add_one
      have h1 := g.rowSize_add_one_indicator c.1
      have hceq : (c.1, g.diagram.rowLen c.1 - 1) = c := Prod.ext rfl (by omega)
      rw [hceq] at h1
      simp only [hc, ↓reduceIte] at h1
      refine ⟨c.1, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨hi, by rw [hget]; exact ⟨g.diagram.rowLen c.1 - 1, by omega⟩⟩
      · rw [hget, hhalf c.1 hi']
        exact hceq

/-- Canonical bijection between 2-modular Ferrers graphs of size `n` and partitions of `n`
with non-repeating odd parts ($P_{o,d}$). -/
def twoModEquivOddDistinct (n : ℕ) :
    {g : TwoModGraph // g.size = n} ≃ {p : Nat.Partition n // IsOddDistinct p} where
  toFun := fun ⟨g, hg⟩ ↦
    ⟨hg ▸ oddDistinctOfTwoMod g, by cases hg; exact isOddDistinct_oddDistinctOfTwoMod g⟩
  invFun p := ⟨twoModOfOddDistinct p.1 p.2, size_twoModOfOddDistinct p.1 p.2⟩
  left_inv g := by
    rcases g with ⟨g, rfl⟩
    exact Subtype.ext (twoModOfOddDistinct_oddDistinctOfTwoMod g)
  right_inv p := by
    rcases p with ⟨p, hp⟩
    apply Subtype.ext
    apply Nat.Partition.ext
    have h1 : (twoModOfOddDistinct p hp).size = n := size_twoModOfOddDistinct p hp
    have hparts_eq : ∀ {m : ℕ} (hm : m = n) (q : Nat.Partition m),
        (hm ▸ q : Nat.Partition n).parts = q.parts := by
      rintro m rfl q; rfl
    rw [hparts_eq h1]
    rw [oddDistinctOfTwoMod_parts, colLen_zero_twoModOfOddDistinct]
    have hmap : ((List.range (YoungDiagram.ofPartition p).rowLens.length).map
        fun i ↦ (twoModOfOddDistinct p hp).rowSize i) =
        (YoungDiagram.ofPartition p).rowLens := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        rw [List.getElem_map, List.getElem_range, rowSize_twoModOfOddDistinct,
          YoungDiagram.get_rowLens]
    rw [hmap, YoungDiagram.rowLens_ofPartition_eq_sort_parts]
    exact Multiset.sort_eq p.parts (· ≥ ·)

@[simp]
theorem twoModEquivOddDistinct_symm_apply_val (n : ℕ)
    (p : {p : Nat.Partition n // IsOddDistinct p}) :
    ((twoModEquivOddDistinct n).symm p).1 = twoModOfOddDistinct p.1 p.2 := by
  rfl

end Papers.arxiv_2507_14734
