module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Kai
   Liang, "Solving Tiling Enumeration Problems by Tensor Network Contractions", arXiv:2503.17698
   (v4), https://arxiv.org/abs/2503.17698. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2503_17698.SymmetricTilings

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Folded Chessboard Contractions, Erratum 8, and Flip Quotients (Example 5.2, Parts 3–4)

This module completes the formalization of Section 5.2 Example 5.2 (lines 2031–2083) of
`arXiv:2503.17698v4` (`TilEnumbyTNC_prepv1.tex`):
1. **Even-width folding and Erratum 8** (lines 2031–2045): the symmetry-axis substitution
   `⟨αβ', aa', bb', βα'⟩ ↦ ⟨αβ', aa', bb', ♯⟩` (`β = α'`) maps both `⟨♯, ♯, ♯, 11⟩` (a horizontal
   domino straddling the vertical symmetry axis) and `⟨♯, ♯, ♯, ♯⟩` (two monominoes) to
   `⟨♯, ♯, ♯, ♯⟩`, giving multiplicity `2` in `lrFoldEvenAxisRepairedSet`. We prove the exact
   repaired contraction theorems (`regionWangSumPos_lrFoldEven_eq`, `helicoidFold_lrFoldEven_eq`)
   and disprove the unweighted 7-tile printed expression on line 2044 (`lrFoldEvenAxisPrintedSet`)
   with concrete counterexamples on `2 × 1` (`1 ≠ 2`) and `4 × 1` (`2 ≠ 3`).
2. **Odd-width folding** (lines 2047–2056): center-column horizontal tile folding
   `⟨α, a, b, β⟩ ↦ ⟨αβ, a, b, ♯⟩` (`lrFoldOddCenterRawFinset`, `lrFoldOddCenterFinset`) and exact
   contraction theorems (`regionWangSumPos_lrFoldOdd_eq`, `helicoidFold_lrFoldOdd_eq`).
3. **State-tensor complexity & transposed vertical folding** (lines 2066–2080): exact frontier
   cardinalities `\hat{θ} \hat{σ}^{l/2}` and `\hat{θ} σ \hat{σ}^{(l-1)/2}`, exponential state
   reduction when `\hat{σ} < σ^2`, position-dependent rectangular transpose invariance
   (`regionWangSumPos_rect_transpose`), and transposed frontier cardinality `\hat{σ} \hat{θ}^h`.
4. **Burnside / Pólya flip-equivalence enumeration** (lines 2082–2083): orbit counting for any
   finite involution (`two_mul_card_flipQuotient`, `card_flipQuotient_eq_div_two`) specialized to
   partial placements (`two_mul_flipPartialPlacementCount`) and `{I_1, I_2, I_3}` tilings
   (`two_mul_flipPolyominoTilingCountI123`).

## Main declarations

- `lrFoldEvenAxisRepairedSet`, `lrFoldEvenTileSets`, `regionWangSumPos_lrFoldEven_eq`,
  `helicoidFold_lrFoldEven_eq`: repaired even-width folded contraction for Example 5.2.
- `lrFoldEvenAxisPrintedFinset`, `lrFoldEvenPrintedTileSets`,
  `erratum_eight_printed_ne_lrSymCount_2x1`, `erratum_eight_printed_ne_lrSymCount_4x1`:
  Erratum 8 counterexamples on `2 × 1` and `4 × 1`.
- `lrFoldOddCenterRawFinset`, `lrFoldOddCenterFinset`, `lrFoldOddTileSets`,
  `regionWangSumPos_lrFoldOdd_eq`, `helicoidFold_lrFoldOdd_eq`: odd-width folded contraction.
- `card_lrFoldFrontier_even`, `card_lrFoldFrontier_odd`, `lrFold_state_exp_reduction`,
  `regionWangSumPos_rect_transpose`, `card_lrFoldTransposeFrontier`: state-tensor bounds and
  transposed vertical folding.
- `involutionSetoid`, `FlipQuotient`, `two_mul_card_flipQuotient`,
  `two_mul_flipPartialPlacementCount`, `two_mul_flipPolyominoTilingCountI123`: Burnside/Pólya
  flip-symmetry quotient enumeration.

## Source correspondence

* `TilEnumbyTNC_prepv1.tex` (`arXiv:2503.17698v4`): Section 5.2,
  Example 5.2 (lines 2031–2083).

## Formalization Notes

* **Erratum 8** (`TilEnumbyTNC_prepv1.tex`, line 2044): applying the rightmost-column substitution
  of lines 2036–2040 to the 10-tile sum of lines 2027–2028 sends both `⟨♯, ♯, ♯, 11⟩`
  (`β = α' = 1`) and `⟨♯, ♯, ♯, ♯⟩` (`β = α' = 0`) to `⟨♯, ♯, ♯, ♯⟩`, yielding coefficient `2`
  on the all-`♯` tile rather than the coefficient `1` printed on line 2044 (`1 ≠ 2` on `2 × 1`;
  `2 ≠ 3` on `4 × 1`).
-/

public section

namespace Papers.arxiv_2503_17698

open Combinatorics.Grid

/-! ### Part 1: Unfolding Primitives and Symmetric `i123Tiles` Wang Tilings -/

section UnfoldPrimitives

/-- Left-half `WangTile (Fin 3) (Fin 3)` component of a folded tile `w : WangTile FoldH FoldV`. -/
@[expose] def unfoldLeft (w : WangTile FoldH FoldV) : WangTile (Fin 3) (Fin 3) :=
  ⟨w.left.1.1, w.top.1.1, w.bottom.1.1, w.right.1.1⟩

/-- Right-half `WangTile (Fin 3) (Fin 3)` component of a folded tile `w : WangTile FoldH FoldV`. -/
@[expose] def unfoldRight (w : WangTile FoldH FoldV) : WangTile (Fin 3) (Fin 3) :=
  ⟨w.right.1.2, w.top.1.2, w.bottom.1.2, w.left.1.2⟩

@[simp] lemma foldWangTilePair_unfold (w : WangTile FoldH FoldV) :
    foldWangTilePair (unfoldLeft w) (unfoldRight w) = foldTileToPair w := by
  rcases w with ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩; rfl

private lemma swap_mem_lrSymPairsFinset
    {p : WangTile (Fin 3) (Fin 3) × WangTile (Fin 3) (Fin 3)}
    (hp : p ∈ lrSymPairsFinset) : (p.2, p.1) ∈ lrSymPairsFinset := by
  rw [lrSymPairsFinset_def, List.mem_toFinset] at hp ⊢
  have hall : lrSymPairsList.all (fun q ↦ decide ((q.2, q.1) ∈ lrSymPairsList)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp hall p hp)

private lemma unfold_mem_lrSymPairs_iff (w : WangTile FoldH FoldV) :
    (unfoldLeft w, unfoldRight w) ∈ lrSymPairsFinset ↔ w ∈ lrFoldIntFinset := by
  constructor
  · intro hp
    obtain ⟨t, ht, heq⟩ := lrSymPairs_mem_iff_lrFoldInt hp
    rw [foldWangTilePair_unfold] at heq
    exact foldTileToPair_injective heq ▸ ht
  · intro hw
    obtain ⟨p, hp, heq⟩ := lrFoldInt_mem_iff_lrSymPairs hw
    rw [← foldWangTilePair_unfold] at heq
    have hp' : p = (unfoldLeft w, unfoldRight w) := foldWangTilePair_injective heq
    exact hp' ▸ hp

private lemma lrSymPairsList_edges_mem
    {r : WangTile (Fin 3) (Fin 3) × WangTile (Fin 3) (Fin 3)} (hr : r ∈ lrSymPairsList) :
    (r.1.left, r.2.right) ∈ foldHFinset ∧ (r.1.top, r.2.top) ∈ foldVFinset ∧
      (r.1.bottom, r.2.bottom) ∈ foldVFinset ∧ (r.1.right, r.2.left) ∈ foldHFinset := by
  have hall : lrSymPairsList.all (fun q ↦
      decide ((q.1.left, q.2.right) ∈ foldHFinset ∧ (q.1.top, q.2.top) ∈ foldVFinset ∧
        (q.1.bottom, q.2.bottom) ∈ foldVFinset ∧ (q.1.right, q.2.left) ∈ foldHFinset)) =
      true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall r hr)

private def packSymPair
    (p : { q : WangTile (Fin 3) (Fin 3) × WangTile (Fin 3) (Fin 3) // q ∈ lrSymPairsFinset }) :
    WangTile FoldH FoldV :=
  let h := lrSymPairsList_edges_mem (List.mem_toFinset.mp p.2)
  ⟨⟨(p.1.1.left, p.1.2.right), h.1⟩, ⟨(p.1.1.top, p.1.2.top), h.2.1⟩,
   ⟨(p.1.1.bottom, p.1.2.bottom), h.2.2.1⟩, ⟨(p.1.1.right, p.1.2.left), h.2.2.2⟩⟩

@[simp] private lemma unfoldLeft_packSymPair
    (p : { q : WangTile (Fin 3) (Fin 3) × WangTile (Fin 3) (Fin 3) // q ∈ lrSymPairsFinset }) :
    unfoldLeft (packSymPair p) = p.1.1 := by
  rcases p with ⟨⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩, _⟩; rfl

@[simp] private lemma unfoldRight_packSymPair
    (p : { q : WangTile (Fin 3) (Fin 3) × WangTile (Fin 3) (Fin 3) // q ∈ lrSymPairsFinset }) :
    unfoldRight (packSymPair p) = p.1.2 := by
  rcases p with ⟨⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩, _⟩; rfl

private lemma packSymPair_mem_lrFoldIntFinset
    (p : { q : WangTile (Fin 3) (Fin 3) × WangTile (Fin 3) (Fin 3) // q ∈ lrSymPairsFinset }) :
    packSymPair p ∈ lrFoldIntFinset := by
  rw [← unfold_mem_lrSymPairs_iff, unfoldLeft_packSymPair, unfoldRight_packSymPair]
  exact p.2

/-- Subtype of valid `i123Tiles` Wang tilings on `rectRegion l h` whose mirror tile pairs all lie
in `lrSymPairsFinset`. -/
abbrev SymWangTiling (l h : ℕ) : Type :=
  { t : RegionWangTiling (Fin 3) (Fin 3) (rectRegion l h) 0 0 //
    (∀ u, t.tile u ∈ i123Tiles) ∧
      ∀ u, (t.tile u, t.tile (rectReflectCell l h u)) ∈ lrSymPairsFinset }

/-- Canonical `Fintype` instance on `SymWangTiling l h`. -/
noncomputable instance instFintypeSymWangTiling (l h : ℕ) : Fintype (SymWangTiling l h) := by
  classical exact Subtype.fintype _

/-- Bijection between `SymWangTiling l h` and left-right symmetric `{monoI1, dominoI2, straightI3}`
tilings of `rectRegion l h`. -/
noncomputable def symWangTilingEquivLRSymPolyomino (l h : ℕ) :
    SymWangTiling l h ≃
      { π : PolyominoTiling {monoI1, dominoI2, straightI3} (rectRegion l h) //
        IsLRSymmetricPartition l h π.1 } where
  toFun t :=
    let W := wangI123EquivPolyominoTiling (rectRegion l h)
    ⟨W ⟨t.1, t.2.1⟩, by
      rw [wangI123Equiv_fst, isLRSymmetricPartition_wangI123_iff t.1 t.2.1]
      exact t.2.2⟩
  invFun π :=
    let W := wangI123EquivPolyominoTiling (rectRegion l h)
    let wt := W.symm π.1
    ⟨wt.1, wt.2, (isLRSymmetricPartition_wangI123_iff wt.1 wt.2).mp <| by
      have hcomp : wangTilingFinpartition wt.1 = π.1.1 :=
        (wangI123Equiv_fst wt).symm.trans (congrArg (·.1) (W.right_inv π.1))
      rw [hcomp]; exact π.2⟩
  left_inv t := by
    let W := wangI123EquivPolyominoTiling (rectRegion l h)
    exact Subtype.ext (congrArg (·.1) (W.left_inv ⟨t.1, t.2.1⟩))
  right_inv π := by
    let W := wangI123EquivPolyominoTiling (rectRegion l h)
    exact Subtype.ext (W.right_inv π.1)

/-- Cardinality of `SymWangTiling l h` equals `lrSymPolyominoTilingCount` (and hence
`lrSymPartialPlacementCount {dominoI2, straightI3} l h`). -/
theorem card_symWangTiling_eq (l h : ℕ) :
    Fintype.card (SymWangTiling l h) =
      lrSymPolyominoTilingCount {monoI1, dominoI2, straightI3} l h := by
  classical
  let instR : Fintype { π : PolyominoTiling {monoI1, dominoI2, straightI3} (rectRegion l h) //
      IsLRSymmetricPartition l h π.1 } := Subtype.fintype _
  rw [lrSymPolyominoTilingCount_eq_card]
  exact @Fintype.card_congr _ _ (instFintypeSymWangTiling l h) instR
    (symWangTilingEquivLRSymPolyomino l h)

end UnfoldPrimitives

/-! ### Part 2: Even-Width Folding and Erratum 8 (Lines 2031–2045) -/

section EvenFolding

/-- Repaired `K`-Wang tile set for the rightmost column (`x = m`) of a folded even-width
`2(m + 1) × h` chessboard (lines 2036–2040): sums `⟨w.left, w.top, w.bottom, h0⟩` over all
`w ∈ lrFoldIntFinset` satisfying the symmetry-axis condition `w.right.1.1 = w.right.1.2`. -/
def lrFoldEvenAxisRepairedSet {K : Type*} [Semiring K] : WangTileSet FoldH FoldV K :=
  fun t ↦ ∑ w ∈ lrFoldIntFinset,
    if w.right.1.1 = w.right.1.2 ∧ ⟨w.left, w.top, w.bottom, h0⟩ = t then 1 else 0

lemma lrFoldEvenAxisRepairedSet_apply {K : Type*} [Semiring K] (t : WangTile FoldH FoldV) :
    lrFoldEvenAxisRepairedSet (K := K) t =
      ∑ w ∈ lrFoldIntFinset,
        if w.right.1.1 = w.right.1.2 ∧ ⟨w.left, w.top, w.bottom, h0⟩ = t then 1 else 0 := by
  rfl

/-- The all-`♯` tile `⟨h0, v0, v0, h0⟩` has weight `2` in `lrFoldEvenAxisRepairedSet` (from both
`⟨h0, v0, v0, h11⟩` and `⟨h0, v0, v0, h0⟩`), rather than `1`. -/
theorem lrFoldEvenAxisRepairedSet_all_sharp :
    lrFoldEvenAxisRepairedSet (K := ℕ) ⟨h0, v0, v0, h0⟩ = 2 := by
  rw [lrFoldEvenAxisRepairedSet_apply, lrFoldIntFinset_def]; decide

/-- Position-dependent `K`-Wang tile schedule on `rectRegion (m + 1) h` for even-width `2(m + 1)`
left-right symmetric tilings: `lrFoldIntSet` on columns `x < m`, and `lrFoldEvenAxisRepairedSet`
on the symmetry-axis column `x = m`. -/
noncomputable def lrFoldEvenTileSets {K : Type*} [Semiring K] (m h : ℕ) :
    rectRegion (m + 1) h → WangTileSet FoldH FoldV K :=
  fun p ↦ if p.1.1 = (m : ℤ) then lrFoldEvenAxisRepairedSet else wangSetIndicator lrFoldIntSet

/-- The unweighted 7-tile rightmost-column set printed on line 2044 of `TilEnumbyTNC_prepv1.tex`,
which assigns weight `1` instead of `2` to `⟨h0, v0, v0, h0⟩` (**Erratum 8**). -/
@[expose] def lrFoldEvenAxisPrintedFinset : Finset (WangTile FoldH FoldV) :=
  {⟨h12, v0, v0, h0⟩, ⟨h11, v0, v0, h0⟩, ⟨h0, v0, v22, h0⟩, ⟨h0, v22, v11, h0⟩,
   ⟨h0, v11, v0, h0⟩, ⟨h0, v0, v11, h0⟩, ⟨h0, v0, v0, h0⟩}

/-- Unweighted `Set` corresponding to `lrFoldEvenAxisPrintedFinset` (line 2044). -/
@[expose] def lrFoldEvenAxisPrintedSet : Set (WangTile FoldH FoldV) :=
  (lrFoldEvenAxisPrintedFinset : Set (WangTile FoldH FoldV))

/-- Position-dependent `K`-Wang tile schedule on `rectRegion (m + 1) h` using the printed line-2044
axis set `lrFoldEvenAxisPrintedSet`. -/
noncomputable def lrFoldEvenPrintedTileSets {K : Type*} [Semiring K] (m h : ℕ) :
    rectRegion (m + 1) h → WangTileSet FoldH FoldV K :=
  fun p ↦ if p.1.1 = (m : ℤ) then wangSetIndicator lrFoldEvenAxisPrintedSet
    else wangSetIndicator lrFoldIntSet

@[ext]
private structure EvenPreFold (m h : ℕ) where
  tile : rectRegion (m + 1) h → WangTile FoldH FoldV
  mem_int : ∀ p, tile p ∈ lrFoldIntFinset
  match_right : ∀ p q : rectRegion (m + 1) h, q.1 = (p.1.1 + 1, p.1.2) →
    (tile p).right = (tile q).left
  match_top : ∀ p q : rectRegion (m + 1) h, q.1 = (p.1.1, p.1.2 + 1) →
    (tile p).top = (tile q).bottom
  bdry_left : ∀ p : rectRegion (m + 1) h, (p.1.1 - 1, p.1.2) ∉ rectRegion (m + 1) h →
    (tile p).left = h0
  axis_eq : ∀ p : rectRegion (m + 1) h, p.1.1 = (m : ℤ) →
    (tile p).right.1.1 = (tile p).right.1.2
  bdry_top : ∀ p : rectRegion (m + 1) h, (p.1.1, p.1.2 + 1) ∉ rectRegion (m + 1) h →
    (tile p).top = v0
  bdry_bottom : ∀ p : rectRegion (m + 1) h, (p.1.1, p.1.2 - 1) ∉ rectRegion (m + 1) h →
    (tile p).bottom = v0

private noncomputable instance instFintypeEvenPreFold (m h : ℕ) : Fintype (EvenPreFold m h) := by
  classical
  let P (g : rectRegion (m + 1) h → WangTile FoldH FoldV) : Prop :=
    (∀ p, g p ∈ lrFoldIntFinset) ∧
    (∀ p q : rectRegion (m + 1) h, q.1 = (p.1.1 + 1, p.1.2) → (g p).right = (g q).left) ∧
    (∀ p q : rectRegion (m + 1) h, q.1 = (p.1.1, p.1.2 + 1) → (g p).top = (g q).bottom) ∧
    (∀ p : rectRegion (m + 1) h, (p.1.1 - 1, p.1.2) ∉ rectRegion (m + 1) h → (g p).left = h0) ∧
    (∀ p : rectRegion (m + 1) h, p.1.1 = (m : ℤ) → (g p).right.1.1 = (g p).right.1.2) ∧
    (∀ p : rectRegion (m + 1) h, (p.1.1, p.1.2 + 1) ∉ rectRegion (m + 1) h → (g p).top = v0) ∧
    (∀ p : rectRegion (m + 1) h, (p.1.1, p.1.2 - 1) ∉ rectRegion (m + 1) h → (g p).bottom = v0)
  exact Fintype.ofEquiv { g // P g }
    { toFun := fun ⟨g, h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨g, h1, h2, h3, h4, h5, h6, h7⟩
      invFun := fun s ↦ ⟨s.tile, s.mem_int, s.match_right, s.match_top, s.bdry_left,
        s.axis_eq, s.bdry_top, s.bdry_bottom⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun s ↦ by cases s; rfl }

private def evenLeftEmbed (m h : ℕ) (p : rectRegion (m + 1) h) :
    rectRegion (2 * (m + 1)) h :=
  ⟨p.1, by have hp := mem_rectRegion.mp p.2; exact mem_rectRegion.mpr (by omega)⟩

private def evenLeftProj (m h : ℕ) (u : rectRegion (2 * (m + 1)) h)
    (hu : u.1.1 < (m : ℤ) + 1) : rectRegion (m + 1) h :=
  ⟨u.1, by
    have hm := mem_rectRegion.mp u.2; exact mem_rectRegion.mpr ⟨⟨hm.1.1, hu⟩, hm.2⟩⟩

private def evenRightMirror (m h : ℕ) (u : rectRegion (2 * (m + 1)) h)
    (hu : ¬ u.1.1 < (m : ℤ) + 1) : rectRegion (m + 1) h :=
  ⟨(2 * (m : ℤ) + 1 - u.1.1, u.1.2), by
    have hm := mem_rectRegion.mp u.2; exact mem_rectRegion.mpr (by omega)⟩

private noncomputable def symWangEquivEvenPreFold (m h : ℕ) :
    SymWangTiling (2 * (m + 1)) h ≃ EvenPreFold m h where
  toFun t :=
    let g (p : rectRegion (m + 1) h) : WangTile FoldH FoldV :=
      let u := evenLeftEmbed m h p
      packSymPair ⟨(t.1.tile u, t.1.tile (rectReflectCell (2 * (m + 1)) h u)), t.2.2 u⟩
    { tile := g
      mem_int := fun p ↦ packSymPair_mem_lrFoldIntFinset _
      match_right := fun p q hq ↦ Subtype.ext <| Prod.ext
        (t.1.match_right (evenLeftEmbed m h p) (evenLeftEmbed m h q) hq)
        (t.1.match_right (rectReflectCell (2 * (m + 1)) h (evenLeftEmbed m h q))
          (rectReflectCell (2 * (m + 1)) h (evenLeftEmbed m h p))
          (Prod.ext (by simp [evenLeftEmbed, hq]; omega) (by simp [evenLeftEmbed, hq]))).symm
      match_top := fun p q hq ↦ Subtype.ext <| Prod.ext
        (t.1.match_top (evenLeftEmbed m h p) (evenLeftEmbed m h q) hq)
        (t.1.match_top (rectReflectCell (2 * (m + 1)) h (evenLeftEmbed m h p))
          (rectReflectCell (2 * (m + 1)) h (evenLeftEmbed m h q))
          (Prod.ext (by simp [evenLeftEmbed, hq]) (by simp [evenLeftEmbed, hq])))
      bdry_left := fun p hp ↦ Subtype.ext <| Prod.ext
        (t.1.bdry_left (evenLeftEmbed m h p) fun hm ↦ hp <| by
          have hp' := mem_rectRegion.mp p.2; have hm' := mem_rectRegion.mp hm
          exact mem_rectRegion.mpr (by dsimp [evenLeftEmbed] at hm'; omega))
        (t.1.bdry_right (rectReflectCell (2 * (m + 1)) h (evenLeftEmbed m h p)) fun hm ↦ hp <| by
          have hp' := mem_rectRegion.mp p.2; have hm' := mem_rectRegion.mp hm
          exact mem_rectRegion.mpr (by simp [evenLeftEmbed] at hm'; omega))
      axis_eq := fun p hp ↦ t.1.match_right (evenLeftEmbed m h p)
        (rectReflectCell (2 * (m + 1)) h (evenLeftEmbed m h p))
        (Prod.ext (by simp [evenLeftEmbed, hp]; omega) rfl)
      bdry_top := fun p hp ↦ Subtype.ext <| Prod.ext
        (t.1.bdry_top (evenLeftEmbed m h p) fun hm ↦ hp <| by
          have hp' := mem_rectRegion.mp p.2; have hm' := mem_rectRegion.mp hm
          exact mem_rectRegion.mpr (by dsimp [evenLeftEmbed] at hm'; omega))
        (t.1.bdry_top (rectReflectCell (2 * (m + 1)) h (evenLeftEmbed m h p)) fun hm ↦ hp <| by
          have hp' := mem_rectRegion.mp p.2; have hm' := mem_rectRegion.mp hm
          exact mem_rectRegion.mpr (by simp [evenLeftEmbed] at hm'; omega))
      bdry_bottom := fun p hp ↦ Subtype.ext <| Prod.ext
        (t.1.bdry_bottom (evenLeftEmbed m h p) fun hm ↦ hp <| by
          have hp' := mem_rectRegion.mp p.2; have hm' := mem_rectRegion.mp hm
          exact mem_rectRegion.mpr (by dsimp [evenLeftEmbed] at hm'; omega))
        (t.1.bdry_bottom (rectReflectCell (2 * (m + 1)) h (evenLeftEmbed m h p)) fun hm ↦ hp <| by
          have hp' := mem_rectRegion.mp p.2; have hm' := mem_rectRegion.mp hm
          exact mem_rectRegion.mpr (by simp [evenLeftEmbed] at hm'; omega)) }
  invFun g :=
    let f (u : rectRegion (2 * (m + 1)) h) : WangTile (Fin 3) (Fin 3) :=
      if hu : u.1.1 < (m : ℤ) + 1 then unfoldLeft (g.tile (evenLeftProj m h u hu))
      else unfoldRight (g.tile (evenRightMirror m h u hu))
    have hpair : ∀ u : rectRegion (2 * (m + 1)) h,
        (f u, f (rectReflectCell (2 * (m + 1)) h u)) ∈ lrSymPairsFinset := fun u ↦ by
      by_cases hu : u.1.1 < (m : ℤ) + 1
      · have hru : ¬ (rectReflectCell (2 * (m + 1)) h u).1.1 < (m : ℤ) + 1 := by
          simp only [rectReflectCell_apply]; omega
        have hp_eq : evenRightMirror m h (rectReflectCell (2 * (m + 1)) h u) hru =
            evenLeftProj m h u hu :=
          Subtype.ext (Prod.ext (by simp [evenRightMirror, evenLeftProj]; omega) rfl)
        dsimp only [f]; simp only [hu, hru, ↓reduceDIte, hp_eq]
        exact (unfold_mem_lrSymPairs_iff _).mpr (g.mem_int _)
      · have hru : (rectReflectCell (2 * (m + 1)) h u).1.1 < (m : ℤ) + 1 := by
          simp only [rectReflectCell_apply]; omega
        have hp_eq : evenLeftProj m h (rectReflectCell (2 * (m + 1)) h u) hru =
            evenRightMirror m h u hu :=
          Subtype.ext (Prod.ext (by simp [evenRightMirror, evenLeftProj]; omega) rfl)
        dsimp only [f]; simp only [hu, hru, ↓reduceDIte, hp_eq]
        exact swap_mem_lrSymPairsFinset ((unfold_mem_lrSymPairs_iff _).mpr (g.mem_int _))
    ⟨{ tile := f
       match_right := fun p q hq ↦ by
         have hp := mem_rectRegion.mp p.2; have hq' := mem_rectRegion.mp q.2
         dsimp only [f]
         by_cases hp1 : p.1.1 < (m : ℤ) + 1
         · by_cases hq1 : q.1.1 < (m : ℤ) + 1
           · simp only [hp1, hq1, ↓reduceDIte]
             exact congrArg (·.1.1)
               (g.match_right (evenLeftProj m h p hp1) (evenLeftProj m h q hq1) hq)
           · simp only [hp1, hq1, ↓reduceDIte]
             have hpm : p.1.1 = (m : ℤ) := by rw [hq] at hq1; dsimp at hq1; omega
             have hmir : evenRightMirror m h q hq1 = evenLeftProj m h p hp1 :=
               Subtype.ext (Prod.ext (by simp [evenRightMirror, evenLeftProj, hq, hpm]; omega)
                 (by simp [evenRightMirror, evenLeftProj, hq]))
             rw [hmir]; exact g.axis_eq (evenLeftProj m h p hp1) hpm
         · have hq1 : ¬ q.1.1 < (m : ℤ) + 1 := by rw [hq]; dsimp; omega
           simp only [hp1, hq1, ↓reduceDIte]
           exact (congrArg (·.1.2) (g.match_right (evenRightMirror m h q hq1)
             (evenRightMirror m h p hp1)
             (Prod.ext (by simp [evenRightMirror, hq]; omega)
               (by simp [evenRightMirror, hq])))).symm
       match_top := fun p q hq ↦ by
         dsimp only [f]
         by_cases hp1 : p.1.1 < (m : ℤ) + 1
         · have hq1 : q.1.1 < (m : ℤ) + 1 := by rw [hq]; exact hp1
           simp only [hp1, hq1, ↓reduceDIte]
           exact congrArg (·.1.1)
             (g.match_top (evenLeftProj m h p hp1) (evenLeftProj m h q hq1) hq)
         · have hq1 : ¬ q.1.1 < (m : ℤ) + 1 := by rw [hq]; exact hp1
           simp only [hp1, hq1, ↓reduceDIte]
           exact congrArg (·.1.2) (g.match_top (evenRightMirror m h p hp1)
             (evenRightMirror m h q hq1)
             (Prod.ext (by simp [evenRightMirror, hq]) (by simp [evenRightMirror, hq])))
       bdry_left := fun p hout ↦ by
         have hp := mem_rectRegion.mp p.2
         have hp0 : p.1.1 = 0 := by by_contra hne; exact hout (mem_rectRegion.mpr (by omega))
         have hp1 : p.1.1 < (m : ℤ) + 1 := by omega
         dsimp only [f]; simp only [hp1, ↓reduceDIte]
         exact congrArg (·.1.1) (g.bdry_left (evenLeftProj m h p hp1) fun hm ↦ by
           have hm' := mem_rectRegion.mp hm; dsimp [evenLeftProj] at hm'; omega)
       bdry_right := fun p hout ↦ by
         have hp := mem_rectRegion.mp p.2
         have hplast : p.1.1 = 2 * (m : ℤ) + 1 := by
           by_contra hne; exact hout (mem_rectRegion.mpr (by omega))
         have hp1 : ¬ p.1.1 < (m : ℤ) + 1 := by omega
         dsimp only [f]; simp only [hp1, ↓reduceDIte]
         exact congrArg (·.1.2) (g.bdry_left (evenRightMirror m h p hp1) fun hm ↦ by
           have hm' := mem_rectRegion.mp hm; dsimp [evenRightMirror] at hm'; omega)
       bdry_top := fun p hout ↦ by
         have hp := mem_rectRegion.mp p.2
         have hy : ¬ p.1.2 + 1 < (h : ℤ) :=
           fun hlt ↦ hout (mem_rectRegion.mpr ⟨hp.1, by omega, hlt⟩)
         dsimp only [f]; split_ifs with hp1
         · exact congrArg (·.1.1) (g.bdry_top (evenLeftProj m h p hp1) fun hm ↦
             hy (mem_rectRegion.mp hm).2.2)
         · exact congrArg (·.1.2) (g.bdry_top (evenRightMirror m h p hp1) fun hm ↦
             hy (mem_rectRegion.mp hm).2.2)
       bdry_bottom := fun p hout ↦ by
         have hp := mem_rectRegion.mp p.2
         have hy : ¬ 0 ≤ p.1.2 - 1 := fun hge ↦ hout (mem_rectRegion.mpr ⟨hp.1, hge, by omega⟩)
         dsimp only [f]; split_ifs with hp1
         · exact congrArg (·.1.1) (g.bdry_bottom (evenLeftProj m h p hp1) fun hm ↦
             hy (mem_rectRegion.mp hm).2.1)
         · exact congrArg (·.1.2) (g.bdry_bottom (evenRightMirror m h p hp1) fun hm ↦
             hy (mem_rectRegion.mp hm).2.1) },
     fun u ↦ (lrSymPairs_mem_i123Tiles (hpair u)).1, hpair⟩
  left_inv t := Subtype.ext <| RegionWangTiling.ext <| funext fun u ↦ by
    dsimp only
    by_cases hu : u.1.1 < (m : ℤ) + 1
    · simp only [hu, ↓reduceDIte, unfoldLeft_packSymPair]; rfl
    · simp only [hu, ↓reduceDIte, unfoldRight_packSymPair]
      exact congrArg t.1.tile (Subtype.ext (Prod.ext
        (by simp only [rectReflectCell_apply, evenLeftEmbed, evenRightMirror]; omega) rfl))
  right_inv g := EvenPreFold.ext <| funext fun p ↦ by
    have hp := mem_rectRegion.mp p.2
    have hp1 : (evenLeftEmbed m h p).1.1 < (m : ℤ) + 1 := hp.1.2
    have hr1 : ¬ (rectReflectCell (2 * (m + 1)) h (evenLeftEmbed m h p)).1.1 < (m : ℤ) + 1 := by
      simp only [rectReflectCell_apply, evenLeftEmbed]; omega
    have hl_eq : evenLeftProj m h (evenLeftEmbed m h p) hp1 = p := Subtype.ext rfl
    have hmir : evenRightMirror m h (rectReflectCell (2 * (m + 1)) h (evenLeftEmbed m h p)) hr1 =
        p := Subtype.ext (Prod.ext (by simp [evenRightMirror, evenLeftEmbed]; omega) rfl)
    apply foldTileToPair_injective
    rw [← foldWangTilePair_unfold, unfoldLeft_packSymPair, unfoldRight_packSymPair]
    dsimp only; simp only [hp1, hr1, ↓reduceDIte, hl_eq, hmir]
    exact foldWangTilePair_unfold (g.tile p)

private def evenCellFiber (m h : ℕ) (p : rectRegion (m + 1) h) (tw : WangTile FoldH FoldV) :
    Finset (WangTile FoldH FoldV) :=
  if p.1.1 = (m : ℤ) then
    lrFoldIntFinset.filter (fun w ↦ w.right.1.1 = w.right.1.2 ∧ ⟨w.left, w.top, w.bottom, h0⟩ = tw)
  else
    lrFoldIntFinset.filter (fun w ↦ w = tw)

private lemma mem_evenCellFiber_iff {m h : ℕ} {p : rectRegion (m + 1) h}
    {tw w : WangTile FoldH FoldV} :
    w ∈ evenCellFiber m h p tw ↔
      w ∈ lrFoldIntFinset ∧
        (if p.1.1 = (m : ℤ) then w.right.1.1 = w.right.1.2 ∧ ⟨w.left, w.top, w.bottom, h0⟩ = tw
         else w = tw) := by
  dsimp only [evenCellFiber]; split_ifs <;> simp

private lemma cast_card_evenCellFiber {K : Type*} [Semiring K] (m h : ℕ)
    (p : rectRegion (m + 1) h) (tw : WangTile FoldH FoldV) :
    ((evenCellFiber m h p tw).card : K) = lrFoldEvenTileSets (K := K) m h p tw := by
  classical
  dsimp only [evenCellFiber, lrFoldEvenTileSets]
  split_ifs with hpm
  · rw [lrFoldEvenAxisRepairedSet_apply, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs <;> simp
  · rw [lrFoldIntSet_def]
    by_cases hmem : tw ∈ lrFoldIntFinset
    · have hflt : lrFoldIntFinset.filter (fun w ↦ w = tw) = {tw} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨hw ▸ hmem, hw⟩⟩
      rw [hflt, Finset.card_singleton, Nat.cast_one,
        wangSetIndicator_of_mem (Finset.mem_coe.mpr hmem)]
    · have hflt : lrFoldIntFinset.filter (fun w ↦ w = tw) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hw hweq; exact hmem (hweq ▸ hw)
      rw [hflt, Finset.card_empty, Nat.cast_zero,
        wangSetIndicator_of_notMem (fun hc ↦ hmem (Finset.mem_coe.mp hc))]

private def evenEraseAxis {m h : ℕ} (g : EvenPreFold m h) :
    RegionWangTiling FoldH FoldV (rectRegion (m + 1) h) h0 v0 where
  tile p := if p.1.1 = (m : ℤ) then ⟨(g.tile p).left, (g.tile p).top, (g.tile p).bottom, h0⟩
    else g.tile p
  match_right p q hq := by
    have hq_mem := mem_rectRegion.mp q.2
    have hp_ne : p.1.1 ≠ (m : ℤ) := by rw [hq] at hq_mem; dsimp at hq_mem; omega
    simp only [hp_ne, ↓reduceIte]
    split_ifs <;> exact g.match_right p q hq
  match_top p q hq := by
    have hpqx : q.1.1 = p.1.1 := by rw [hq]
    by_cases hp_eq : p.1.1 = (m : ℤ)
    · have hq_eq : q.1.1 = (m : ℤ) := hpqx.trans hp_eq
      simp only [hp_eq, hq_eq, ↓reduceIte]; exact g.match_top p q hq
    · have hq_ne : q.1.1 ≠ (m : ℤ) := hpqx ▸ hp_eq
      simp only [hp_eq, hq_ne, ↓reduceIte]; exact g.match_top p q hq
  bdry_left p hout := by
    split_ifs <;> exact g.bdry_left p hout
  bdry_right p hout := by
    have hp_mem := mem_rectRegion.mp p.2
    have hp_eq : p.1.1 = (m : ℤ) := by
      by_contra hne; exact hout (mem_rectRegion.mpr (by omega))
    simp only [hp_eq, ↓reduceIte]
  bdry_top p hout := by
    split_ifs <;> exact g.bdry_top p hout
  bdry_bottom p hout := by
    split_ifs <;> exact g.bdry_bottom p hout

private def evenLiftFiber {m h : ℕ}
    (s : Σ t : RegionWangTiling FoldH FoldV (rectRegion (m + 1) h) h0 v0,
      ∀ p : rectRegion (m + 1) h,
        { w : WangTile FoldH FoldV // w ∈ evenCellFiber m h p (t.tile p) }) :
    EvenPreFold m h :=
  let hfib := fun p ↦ mem_evenCellFiber_iff.mp (s.2 p).2
  have hl : ∀ p, ((s.2 p).1).left = (s.1.tile p).left := fun p ↦ by
    have hf := (hfib p).2
    split_ifs at hf with hpm
    · have h := congrArg WangTile.left hf.2; exact h
    · exact congrArg WangTile.left hf
  have ht : ∀ p, ((s.2 p).1).top = (s.1.tile p).top := fun p ↦ by
    have hf := (hfib p).2
    split_ifs at hf with hpm
    · have h := congrArg WangTile.top hf.2; exact h
    · exact congrArg WangTile.top hf
  have hb : ∀ p, ((s.2 p).1).bottom = (s.1.tile p).bottom := fun p ↦ by
    have hf := (hfib p).2
    split_ifs at hf with hpm
    · have h := congrArg WangTile.bottom hf.2; exact h
    · exact congrArg WangTile.bottom hf
  have hr_lt : ∀ p : rectRegion (m + 1) h, p.1.1 ≠ (m : ℤ) →
      ((s.2 p).1).right = (s.1.tile p).right := fun p hne ↦ by
    have hf := (hfib p).2; simp only [hne, ↓reduceIte] at hf
    exact congrArg WangTile.right hf
  { tile := fun p ↦ (s.2 p).1
    mem_int := fun p ↦ (hfib p).1
    match_right := fun p q hq ↦ by
      have hq_mem := mem_rectRegion.mp q.2
      have hp_ne : p.1.1 ≠ (m : ℤ) := by rw [hq] at hq_mem; dsimp at hq_mem; omega
      rw [hr_lt p hp_ne, hl q]; exact s.1.match_right p q hq
    match_top := fun p q hq ↦ by rw [ht p, hb q]; exact s.1.match_top p q hq
    bdry_left := fun p hout ↦ (hl p).trans (s.1.bdry_left p hout)
    axis_eq := fun p hpm ↦ by
      have hf := (hfib p).2; simp only [hpm, ↓reduceIte] at hf; exact hf.1
    bdry_top := fun p hout ↦ (ht p).trans (s.1.bdry_top p hout)
    bdry_bottom := fun p hout ↦ (hb p).trans (s.1.bdry_bottom p hout) }

private lemma sigma_pi_subtype_ext {A B C : Type*} {P : A → B → C → Prop}
    {s₁ s₂ : Σ t : A, ∀ p : B, { w : C // P t p w }}
    (h₁ : s₁.1 = s₂.1) (h₂ : ∀ p, (s₁.2 p).1 = (s₂.2 p).1) : s₁ = s₂ := by
  rcases s₁ with ⟨t₁, f₁⟩; rcases s₂ with ⟨t₂, f₂⟩
  dsimp at h₁ h₂; subst h₁
  congr 1; funext p; exact Subtype.ext (h₂ p)

private noncomputable def evenPreFoldEquivSigma (m h : ℕ) :
    EvenPreFold m h ≃
      Σ t : RegionWangTiling FoldH FoldV (rectRegion (m + 1) h) h0 v0,
        ∀ p : rectRegion (m + 1) h,
          { w : WangTile FoldH FoldV // w ∈ evenCellFiber m h p (t.tile p) } where
  toFun g :=
    ⟨evenEraseAxis g, fun p ↦ ⟨g.tile p, mem_evenCellFiber_iff.mpr ⟨g.mem_int p, by
      dsimp only [evenEraseAxis]; split_ifs with hpm
      · exact ⟨g.axis_eq p hpm, rfl⟩
      · exact rfl⟩⟩⟩
  invFun := evenLiftFiber
  left_inv g := EvenPreFold.ext rfl
  right_inv := fun ⟨t, fib⟩ ↦
    sigma_pi_subtype_ext
      (RegionWangTiling.ext <| funext fun p ↦ by
        have hf := (mem_evenCellFiber_iff.mp (fib p).2).2
        dsimp only [evenEraseAxis, evenLiftFiber]
        split_ifs at hf ⊢ with hpm
        · exact hf.2
        · exact hf)
      fun _ ↦ rfl

/-- **Even-width folded chessboard enumeration theorem** (Section 5.2, Example 5.2, repaired):
the weighted Wang sum of `lrFoldEvenTileSets m h` over `rectRegion (m + 1) h` equals the exact
count of left-right symmetric `{dominoI2, straightI3}` partial placements on `2(m + 1) × h`. -/
theorem regionWangSumPos_lrFoldEven_eq {K : Type*} [CommSemiring K] (m h : ℕ) :
    regionWangSumPos (rectRegion (m + 1) h) h0 v0 (lrFoldEvenTileSets (K := K) m h) =
      (lrSymPartialPlacementCount {dominoI2, straightI3} (2 * (m + 1)) h : K) := by
  classical
  rw [lrSymPartialPlacementCount_eq_lrSymPolyominoTilingCount, ← card_symWangTiling_eq,
    @Fintype.card_congr _ _ (instFintypeSymWangTiling (2 * (m + 1)) h)
      (instFintypeEvenPreFold m h) (symWangEquivEvenPreFold m h),
    @Fintype.card_congr _ _ (instFintypeEvenPreFold m h) _ (evenPreFoldEquivSigma m h),
    Fintype.card_sigma, Nat.cast_sum, regionWangSumPos_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Fintype.card_pi, Nat.cast_prod, RegionWangTiling.weightPos_def]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [Fintype.card_coe, cast_card_evenCellFiber]

/-- **Even-width folded helicoid contraction theorem** (Section 5.2, Example 5.2, repaired):
contracting `rectHelicoidTileSetsPos m h h0 (lrFoldEvenTileSets m h)` evaluates to the exact count
of left-right symmetric `{dominoI2, straightI3}` partial placements on `2(m + 1) × h`. -/
theorem helicoidFold_lrFoldEven_eq {K : Type*} [CommSemiring K] (m h : ℕ) :
    helicoidFold (helicoidInitialState (l := m + 1) h0 v0)
        (rectHelicoidTileSetsPos m h h0 (lrFoldEvenTileSets (K := K) m h)) (h0, fun _ ↦ v0) =
      (lrSymPartialPlacementCount {dominoI2, straightI3} (2 * (m + 1)) h : K) := by
  rw [helicoidFold_rect_eq_regionWangSumPos, regionWangSumPos_lrFoldEven_eq]

private lemma singleton_rectRegion_1x1 : rectRegion 1 1 = {(0, 0)} := by
  ext ⟨x, y⟩; simp only [mem_rectRegion, Finset.mem_singleton, Prod.ext_iff]; omega

private lemma regionWangTiling_1x1_unique
    (t : RegionWangTiling FoldH FoldV (rectRegion 1 1) h0 v0) :
    t.tile ⟨(0, 0), by simp [mem_rectRegion]⟩ = ⟨h0, v0, v0, h0⟩ := by
  let p0 : rectRegion 1 1 := ⟨(0, 0), by simp [mem_rectRegion]⟩
  exact WangTile.ext
    (t.bdry_left p0 (by simp [p0, mem_rectRegion]))
    (t.bdry_top p0 (by simp [p0, mem_rectRegion]))
    (t.bdry_bottom p0 (by simp [p0, mem_rectRegion]))
    (t.bdry_right p0 (by simp [p0, mem_rectRegion]))

private def tiling1x1Sharp : RegionWangTiling FoldH FoldV (rectRegion 1 1) h0 v0 where
  tile _ := ⟨h0, v0, v0, h0⟩
  match_right p q hq := by
    have hp := mem_rectRegion.mp p.2; have hq' := mem_rectRegion.mp q.2
    have hqx : q.1.1 = p.1.1 + 1 := congrArg Prod.fst hq
    omega
  match_top p q hq := by
    have hp := mem_rectRegion.mp p.2; have hq' := mem_rectRegion.mp q.2
    have hqy : q.1.2 = p.1.2 + 1 := congrArg Prod.snd hq
    omega
  bdry_left _ _ := rfl
  bdry_right _ _ := rfl
  bdry_top _ _ := rfl
  bdry_bottom _ _ := rfl

private lemma regionWangSumPos_1x1_eq {K : Type*} [CommSemiring K]
    (Ts : rectRegion 1 1 → WangTileSet FoldH FoldV K) :
    regionWangSumPos (rectRegion 1 1) h0 v0 Ts =
      Ts ⟨(0, 0), by simp [mem_rectRegion]⟩ ⟨h0, v0, v0, h0⟩ := by
  rw [regionWangSumPos_def]
  let p0 : rectRegion 1 1 := ⟨(0, 0), by simp [mem_rectRegion]⟩
  have hall : ∀ t : RegionWangTiling FoldH FoldV (rectRegion 1 1) h0 v0, t = tiling1x1Sharp :=
    fun t ↦ RegionWangTiling.ext <| funext fun p ↦ by
      have hp : p = p0 := Subtype.ext <| Finset.mem_singleton.mp (singleton_rectRegion_1x1 ▸ p.2)
      rw [hp]; exact regionWangTiling_1x1_unique t
  rw [Finset.sum_eq_single tiling1x1Sharp (fun t _ hne ↦ absurd (hall t) hne)
    (fun habs ↦ absurd (Finset.mem_univ _) habs), RegionWangTiling.weightPos_def]
  have huniv : (Finset.univ : Finset (rectRegion 1 1)) = {p0} := Finset.ext fun p ↦ by
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Finset.mem_singleton.mp (singleton_rectRegion_1x1 ▸ p.2))
  rw [huniv, Finset.prod_singleton]; rfl

/-- Exact count of left-right symmetric `{dominoI2, straightI3}` partial placements on `2 × 1` is
`2` (the empty placement and the single horizontal domino). -/
theorem lrSymPartialPlacementCount_i23_2x1 :
    lrSymPartialPlacementCount {dominoI2, straightI3} 2 1 = 2 := by
  have h1 := (regionWangSumPos_lrFoldEven_eq (K := ℕ) 0 1).symm
  rw [Nat.cast_id] at h1; rw [h1, regionWangSumPos_1x1_eq]
  exact lrFoldEvenAxisRepairedSet_all_sharp

/-- The printed line-2044 rightmost-column tile set evaluates to `1` on `2 × 1` (`m = 0, h = 1`). -/
theorem regionWangSumPos_lrFoldEvenPrinted_2x1 :
    regionWangSumPos (rectRegion 1 1) h0 v0 (lrFoldEvenPrintedTileSets (K := ℕ) 0 1) = 1 := by
  rw [regionWangSumPos_1x1_eq]
  exact wangSetIndicator_of_mem (T := lrFoldEvenAxisPrintedSet) (Finset.mem_coe.mpr (by decide))

/-- **Erratum 8 counterexample 1 (`2 × 1` chessboard)**: the unweighted 7-tile printed expression
on line 2044 evaluates to `1`, strictly undercounting the `2` left-right symmetric partial
placements of `{dominoI2, straightI3}` on `2 × 1`. -/
theorem erratum_eight_printed_ne_lrSymCount_2x1 :
    regionWangSumPos (rectRegion 1 1) h0 v0 (lrFoldEvenPrintedTileSets (K := ℕ) 0 1) ≠
      lrSymPartialPlacementCount {dominoI2, straightI3} 2 1 := by
  rw [regionWangSumPos_lrFoldEvenPrinted_2x1, lrSymPartialPlacementCount_i23_2x1]
  decide

private def mkTiling2x1 (mid : FoldH) : RegionWangTiling FoldH FoldV (rectRegion 2 1) h0 v0 where
  tile p := if p.1.1 = 0 then ⟨h0, v0, v0, mid⟩ else ⟨mid, v0, v0, h0⟩
  match_right p q hq := by
    have hp := mem_rectRegion.mp p.2; have hq' := mem_rectRegion.mp q.2
    have hqx : q.1.1 = p.1.1 + 1 := congrArg Prod.fst hq
    have hx0 : p.1.1 = 0 := by omega
    have hq0 : q.1.1 ≠ 0 := by omega
    simp only [hx0, hq0, ↓reduceIte]
  match_top p q hq := by
    have hp := mem_rectRegion.mp p.2; have hq' := mem_rectRegion.mp q.2
    have hqy : q.1.2 = p.1.2 + 1 := congrArg Prod.snd hq
    omega
  bdry_left p hout := by
    have hp := mem_rectRegion.mp p.2
    have hx0 : p.1.1 = 0 := by by_contra hne; exact hout (mem_rectRegion.mpr (by omega))
    simp only [hx0, ↓reduceIte]
  bdry_right p hout := by
    have hp := mem_rectRegion.mp p.2
    have hx1 : p.1.1 = 1 := by by_contra hne; exact hout (mem_rectRegion.mpr (by omega))
    have hne0 : p.1.1 ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]
  bdry_top p _ := by split_ifs <;> rfl
  bdry_bottom p _ := by split_ifs <;> rfl

private def foldHEquivTiling2x1 :
    FoldH ≃ RegionWangTiling FoldH FoldV (rectRegion 2 1) h0 v0 where
  toFun := mkTiling2x1
  invFun t := (t.tile ⟨(0, 0), by simp [mem_rectRegion]⟩).right
  left_inv mid := rfl
  right_inv t := RegionWangTiling.ext <| funext fun p ↦ by
    let p0 : rectRegion 2 1 := ⟨(0, 0), by simp [mem_rectRegion]⟩
    let p1 : rectRegion 2 1 := ⟨(1, 0), by simp [mem_rectRegion]⟩
    have hp_mem := mem_rectRegion.mp p.2
    have hy0 : p.1.2 = 0 := by omega
    have hm01 : (t.tile p0).right = (t.tile p1).left := t.match_right p0 p1 rfl
    rcases (by omega : p.1.1 = 0 ∨ p.1.1 = 1) with hx | hx
    · have hp : p = p0 := Subtype.ext (Prod.ext hx hy0)
      rw [hp]
      change (if (0 : ℤ) = 0 then (⟨h0, v0, v0, (t.tile p0).right⟩ : WangTile FoldH FoldV)
        else ⟨(t.tile p0).right, v0, v0, h0⟩) = t.tile p0
      simp only [↓reduceIte]
      apply WangTile.ext
      · exact (t.bdry_left p0 (by simp [p0, mem_rectRegion])).symm
      · exact (t.bdry_top p0 (by simp [p0, mem_rectRegion])).symm
      · exact (t.bdry_bottom p0 (by simp [p0, mem_rectRegion])).symm
      · rfl
    · have hp : p = p1 := Subtype.ext (Prod.ext hx hy0)
      rw [hp]
      change (if (1 : ℤ) = 0 then (⟨h0, v0, v0, (t.tile p0).right⟩ : WangTile FoldH FoldV)
        else ⟨(t.tile p0).right, v0, v0, h0⟩) = t.tile p1
      simp only [show (1 : ℤ) ≠ 0 by decide, ↓reduceIte, hm01]
      apply WangTile.ext
      · rfl
      · exact (t.bdry_top p1 (by simp [p1, mem_rectRegion])).symm
      · exact (t.bdry_bottom p1 (by simp [p1, mem_rectRegion])).symm
      · exact (t.bdry_right p1 (by simp [p1, mem_rectRegion])).symm

private lemma univ_rectRegion_2x1 :
    (Finset.univ : Finset (rectRegion 2 1)) =
      {⟨(0, 0), by simp [mem_rectRegion]⟩, ⟨(1, 0), by simp [mem_rectRegion]⟩} := by
  ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hp := mem_rectRegion.mp p.2
  rcases (by omega : p.1.1 = 0 ∧ p.1.2 = 0 ∨ p.1.1 = 1 ∧ p.1.2 = 0) with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Or.inl (Subtype.ext (Prod.ext hx hy))
  · exact Or.inr (Subtype.ext (Prod.ext hx hy))

/-- Exact count of left-right symmetric `{dominoI2, straightI3}` partial placements on `4 × 1` is
`3` (empty placement, one central domino, or two outer dominoes). -/
theorem lrSymPartialPlacementCount_i23_4x1 :
    lrSymPartialPlacementCount {dominoI2, straightI3} 4 1 = 3 := by
  have h1 := (regionWangSumPos_lrFoldEven_eq (K := ℕ) 1 1).symm
  rw [Nat.cast_id] at h1; rw [h1, regionWangSumPos_def, ← foldHEquivTiling2x1.sum_comp]
  let p0 : rectRegion 2 1 := ⟨(0, 0), by simp [mem_rectRegion]⟩
  let p1 : rectRegion 2 1 := ⟨(1, 0), by simp [mem_rectRegion]⟩
  have hne01 : p0 ≠ p1 := fun h ↦ by have := congrArg (·.1.1) h; dsimp [p0, p1] at this; omega
  have hterm : ∀ mid : FoldH,
      RegionWangTiling.weightPos (K := ℕ) (foldHEquivTiling2x1 mid)
        (lrFoldEvenTileSets (K := ℕ) 1 1) =
        (if (⟨h0, v0, v0, mid⟩ : WangTile FoldH FoldV) ∈ lrFoldIntFinset then 1 else 0) *
          lrFoldEvenAxisRepairedSet (K := ℕ) ⟨mid, v0, v0, h0⟩ := fun mid ↦ by
    change RegionWangTiling.weightPos (K := ℕ) (mkTiling2x1 mid) _ = _
    rw [RegionWangTiling.weightPos_def, univ_rectRegion_2x1, Finset.prod_pair hne01]
    dsimp only [lrFoldEvenTileSets, mkTiling2x1, p0, p1]
    simp only [Nat.cast_one, show (0 : ℤ) ≠ 1 by decide, show (1 : ℤ) ≠ 0 by decide, ↓reduceIte,
      lrFoldIntSet_def]
    by_cases hm : (⟨h0, v0, v0, mid⟩ : WangTile FoldH FoldV) ∈ lrFoldIntFinset
    · simp only [hm, ↓reduceIte, wangSetIndicator_of_mem (Finset.mem_coe.mpr hm)]
    · simp only [hm, ↓reduceIte,
        wangSetIndicator_of_notMem (fun hc ↦ hm (Finset.mem_coe.mp hc))]
  simp_rw [hterm, lrFoldEvenAxisRepairedSet_apply, lrFoldIntFinset_def]; decide

/-- **Erratum 8 counterexample 2 (`4 × 1` chessboard)**: on `4 × 1` (`m = 1, h = 1`, exercising
both interior and symmetry-axis columns), the printed line-2044 expression evaluates to `2` instead
of the true count `3`. -/
theorem erratum_eight_printed_ne_lrSymCount_4x1 :
    regionWangSumPos (rectRegion 2 1) h0 v0 (lrFoldEvenPrintedTileSets (K := ℕ) 1 1) ≠
      lrSymPartialPlacementCount {dominoI2, straightI3} 4 1 := by
  have hrhs := lrSymPartialPlacementCount_i23_4x1
  have hlhs : regionWangSumPos (rectRegion 2 1) h0 v0 (lrFoldEvenPrintedTileSets (K := ℕ) 1 1) =
      2 := by
    rw [regionWangSumPos_def, ← foldHEquivTiling2x1.sum_comp]
    let p0 : rectRegion 2 1 := ⟨(0, 0), by simp [mem_rectRegion]⟩
    let p1 : rectRegion 2 1 := ⟨(1, 0), by simp [mem_rectRegion]⟩
    have hne01 : p0 ≠ p1 := fun h ↦ by have := congrArg (·.1.1) h; dsimp [p0, p1] at this; omega
    have hterm : ∀ mid : FoldH,
        RegionWangTiling.weightPos (K := ℕ) (foldHEquivTiling2x1 mid)
          (lrFoldEvenPrintedTileSets (K := ℕ) 1 1) =
          (if (⟨h0, v0, v0, mid⟩ : WangTile FoldH FoldV) ∈ lrFoldIntFinset then 1 else 0) *
            (if (⟨mid, v0, v0, h0⟩ : WangTile FoldH FoldV) ∈ lrFoldEvenAxisPrintedFinset then 1
              else 0) := fun mid ↦ by
      change RegionWangTiling.weightPos (K := ℕ) (mkTiling2x1 mid) _ = _
      rw [RegionWangTiling.weightPos_def, univ_rectRegion_2x1, Finset.prod_pair hne01]
      dsimp only [lrFoldEvenPrintedTileSets, mkTiling2x1, p0, p1]
      simp only [Nat.cast_one, show (0 : ℤ) ≠ 1 by decide, show (1 : ℤ) ≠ 0 by decide, ↓reduceIte,
        lrFoldIntSet_def, lrFoldEvenAxisPrintedSet]
      by_cases hm1 : (⟨h0, v0, v0, mid⟩ : WangTile FoldH FoldV) ∈ lrFoldIntFinset <;>
        by_cases hm2 : (⟨mid, v0, v0, h0⟩ : WangTile FoldH FoldV) ∈ lrFoldEvenAxisPrintedFinset
      · simp only [hm1, hm2, ↓reduceIte, wangSetIndicator_of_mem (Finset.mem_coe.mpr hm1),
          wangSetIndicator_of_mem (Finset.mem_coe.mpr hm2)]
      · simp only [hm1, hm2, ↓reduceIte, wangSetIndicator_of_mem (Finset.mem_coe.mpr hm1),
          wangSetIndicator_of_notMem (fun hc ↦ hm2 (Finset.mem_coe.mp hc))]
      · simp only [hm1, hm2, ↓reduceIte,
          wangSetIndicator_of_notMem (fun hc ↦ hm1 (Finset.mem_coe.mp hc)),
          wangSetIndicator_of_mem (Finset.mem_coe.mpr hm2)]
      · simp only [hm1, hm2, ↓reduceIte,
          wangSetIndicator_of_notMem (fun hc ↦ hm1 (Finset.mem_coe.mp hc)),
          wangSetIndicator_of_notMem (fun hc ↦ hm2 (Finset.mem_coe.mp hc))]
    simp_rw [hterm, lrFoldIntFinset_def]; decide
  rw [hlhs, hrhs]; decide

end EvenFolding

/-! ### Part 3: Odd-Width Folding (Lines 2047–2056) -/

section OddFolding

/-- The 6 horizontally folded self-symmetric center-column tiles in `WangTile FoldH (Fin 3)`
printed on line 2055 (`⟨α, a, b, β⟩ ↦ ⟨αβ, a, b, ♯⟩`). -/
@[expose] def lrFoldOddCenterRawFinset : Finset (WangTile FoldH (Fin 3)) :=
  {⟨h21, 0, 0, h0⟩, ⟨h0, 0, 2, h0⟩, ⟨h0, 2, 1, h0⟩,
   ⟨h0, 1, 0, h0⟩, ⟨h0, 0, 1, h0⟩, ⟨h0, 0, 0, h0⟩}

/-- List of the 6 center-column tiles transported along `fin3ToFoldV : Fin 3 ≃ FoldV`. -/
@[expose] def lrFoldOddCenterList : List (WangTile FoldH FoldV) :=
  [⟨h21, v0, v0, h0⟩, ⟨h0, v0, v22, h0⟩, ⟨h0, v22, v11, h0⟩,
   ⟨h0, v11, v0, h0⟩, ⟨h0, v0, v11, h0⟩, ⟨h0, v0, v0, h0⟩]

/-- The 6 center-column tiles transported along the diagonal alphabet identification
`fin3ToFoldV : Fin 3 ≃ FoldV` into `WangTile FoldH FoldV`. -/
@[expose] def lrFoldOddCenterFinset : Finset (WangTile FoldH FoldV) :=
  lrFoldOddCenterList.toFinset

lemma lrFoldOddCenterFinset_def : lrFoldOddCenterFinset = lrFoldOddCenterList.toFinset := rfl

/-- Exact correspondence between `lrFoldOddCenterRawFinset` (over vertical alphabet `Fin 3`) and
`lrFoldOddCenterFinset` (over `FoldV`) under `fin3ToFoldV`. -/
theorem lrFoldOddCenterRaw_image_eq :
    lrFoldOddCenterRawFinset.image
        (fun t ↦ (⟨t.left, fin3ToFoldV t.top, fin3ToFoldV t.bottom, t.right⟩ :
          WangTile FoldH FoldV)) =
      lrFoldOddCenterFinset := by decide

/-- Unweighted `Set` of the 6 odd-width center-column folded tiles. -/
@[expose] def lrFoldOddCenterSet : Set (WangTile FoldH FoldV) :=
  (lrFoldOddCenterFinset : Set (WangTile FoldH FoldV))

/-- Position-dependent `K`-Wang tile schedule on `rectRegion (m + 1) h` for odd-width `2m + 1`
left-right symmetric tilings: `lrFoldIntSet` on columns `x < m`, and `lrFoldOddCenterSet` on the
self-symmetric center column `x = m` (lines 2047–2056). -/
noncomputable def lrFoldOddTileSets {K : Type*} [Semiring K] (m h : ℕ) :
    rectRegion (m + 1) h → WangTileSet FoldH FoldV K :=
  fun p ↦ if p.1.1 = (m : ℤ) then wangSetIndicator lrFoldOddCenterSet
    else wangSetIndicator lrFoldIntSet

/-- Unfold a center-column tile `w : WangTile FoldH FoldV` to `WangTile (Fin 3) (Fin 3)` via
`⟨w.left.1.1, w.top.1.1, w.bottom.1.1, w.left.1.2⟩`. -/
@[expose] def unfoldCenter (w : WangTile FoldH FoldV) : WangTile (Fin 3) (Fin 3) :=
  ⟨w.left.1.1, w.top.1.1, w.bottom.1.1, w.left.1.2⟩

private lemma selfSym_lr_mem_foldHFinset {r : WangTile (Fin 3) (Fin 3)}
    (hr : (r, r) ∈ lrSymPairsList) : (r.left, r.right) ∈ foldHFinset := by
  have hall : lrSymPairsList.all (fun q ↦
      !decide (q.1 = q.2) || decide ((q.1.left, q.1.right) ∈ foldHFinset)) = true := by decide
  have hok := List.all_eq_true.mp hall (r, r) hr
  simp only [decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hok
  exact hok

private def packSelfSym
    (c : { t : WangTile (Fin 3) (Fin 3) // (t, t) ∈ lrSymPairsFinset }) :
    WangTile FoldH FoldV :=
  ⟨⟨(c.1.left, c.1.right), selfSym_lr_mem_foldHFinset (List.mem_toFinset.mp c.2)⟩,
   fin3ToFoldV c.1.top, fin3ToFoldV c.1.bottom, h0⟩

@[simp] private lemma unfoldCenter_packSelfSym
    (c : { t : WangTile (Fin 3) (Fin 3) // (t, t) ∈ lrSymPairsFinset }) :
    unfoldCenter (packSelfSym c) = c.1 := by
  rcases c with ⟨⟨_, _, _, _⟩, _⟩; rfl

private lemma packSelfSym_mem_lrFoldOddCenterFinset
    (c : { t : WangTile (Fin 3) (Fin 3) // (t, t) ∈ lrSymPairsFinset }) :
    packSelfSym c ∈ lrFoldOddCenterFinset := by
  rcases c with ⟨r, hr⟩
  have hlist : (r, r) ∈ lrSymPairsList := List.mem_toFinset.mp hr
  have hall2 : lrSymPairsList.all (fun q ↦
      !decide (q.1 = q.2) ||
      decide (lrFoldOddCenterList.any (fun w ↦
        decide (w.left.1 = (q.1.left, q.1.right) ∧ w.top.1 = (q.1.top, q.1.top) ∧
          w.bottom.1 = (q.1.bottom, q.1.bottom) ∧ w.right = h0)))) = true := by decide
  have hok := List.all_eq_true.mp hall2 (r, r) hlist
  simp only [decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq, List.any_eq_true] at hok
  obtain ⟨w, hw, hw_eq⟩ := hok
  have hpw : packSelfSym ⟨r, hr⟩ = w :=
    WangTile.ext (Subtype.ext hw_eq.1.symm) (Subtype.ext hw_eq.2.1.symm)
      (Subtype.ext hw_eq.2.2.1.symm) hw_eq.2.2.2.symm
  rw [hpw, lrFoldOddCenterFinset_def, List.mem_toFinset]
  exact hw

private lemma unfoldCenter_self_mem_lrSymPairs {w : WangTile FoldH FoldV}
    (hw : w ∈ lrFoldOddCenterFinset) :
    (unfoldCenter w, unfoldCenter w) ∈ lrSymPairsFinset := by
  rw [lrFoldOddCenterFinset_def, List.mem_toFinset] at hw
  rw [lrSymPairsFinset_def, List.mem_toFinset]
  have hall : lrFoldOddCenterList.all (fun t ↦
      decide ((unfoldCenter t, unfoldCenter t) ∈ lrSymPairsList)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall w hw)

private lemma packSelfSym_unfoldCenter {w : WangTile FoldH FoldV}
    (hw : w ∈ lrFoldOddCenterFinset) :
    packSelfSym ⟨unfoldCenter w, unfoldCenter_self_mem_lrSymPairs hw⟩ = w := by
  have hw' : w ∈ lrFoldOddCenterList := List.mem_toFinset.mp hw
  have hall : lrFoldOddCenterList.all (fun t ↦
      decide (t.left.1 = ((unfoldCenter t).left, (unfoldCenter t).right) ∧
        t.top = fin3ToFoldV (unfoldCenter t).top ∧
        t.bottom = fin3ToFoldV (unfoldCenter t).bottom ∧ t.right = h0)) = true := by decide
  have hok := of_decide_eq_true (List.all_eq_true.mp hall w hw')
  exact WangTile.ext (Subtype.ext hok.1.symm) hok.2.1.symm hok.2.2.1.symm hok.2.2.2.symm

private def oddLeftEmbed (m h : ℕ) (p : rectRegion (m + 1) h) :
    rectRegion (2 * m + 1) h :=
  ⟨p.1, by have hp := mem_rectRegion.mp p.2; exact mem_rectRegion.mpr (by omega)⟩

private def oddLeftProj (m h : ℕ) (u : rectRegion (2 * m + 1) h)
    (hu : u.1.1 ≤ (m : ℤ)) : rectRegion (m + 1) h :=
  ⟨u.1, by
    have hm := mem_rectRegion.mp u.2
    exact mem_rectRegion.mpr ⟨⟨hm.1.1, by omega⟩, hm.2⟩⟩

private def oddRightMirror (m h : ℕ) (u : rectRegion (2 * m + 1) h)
    (hu : (m : ℤ) < u.1.1) : rectRegion (m + 1) h :=
  ⟨(2 * (m : ℤ) - u.1.1, u.1.2), by
    have hm := mem_rectRegion.mp u.2; exact mem_rectRegion.mpr (by omega)⟩

/-- Exact bijection between `SymWangTiling (2 * m + 1) h` and folded `RegionWangTiling`s on
`rectRegion (m + 1) h` using `lrFoldIntFinset` on `x < m` and `lrFoldOddCenterFinset` on `x = m`. -/
noncomputable def symWangEquivOddFolded (m h : ℕ) :
    SymWangTiling (2 * m + 1) h ≃
      { t : RegionWangTiling FoldH FoldV (rectRegion (m + 1) h) h0 v0 //
        ∀ p : rectRegion (m + 1) h,
          if p.1.1 = (m : ℤ) then t.tile p ∈ lrFoldOddCenterFinset
          else t.tile p ∈ lrFoldIntFinset } where
  toFun t :=
    let g (p : rectRegion (m + 1) h) : WangTile FoldH FoldV :=
      let u := oddLeftEmbed m h p
      if hpm : p.1.1 = (m : ℤ) then
        packSelfSym ⟨t.1.tile u, by
          have href : rectReflectCell (2 * m + 1) h u = u :=
            Subtype.ext (Prod.ext (by
              change ((2 * m + 1 : ℕ) : ℤ) - 1 - p.1.1 = p.1.1; omega) rfl)
          simpa [href] using t.2.2 u⟩
      else
        packSymPair ⟨(t.1.tile u, t.1.tile (rectReflectCell (2 * m + 1) h u)), t.2.2 u⟩
    ⟨{ tile := g
       match_right := fun p q hq ↦ by
         have hq_mem := mem_rectRegion.mp q.2
         have hp_ne : p.1.1 ≠ (m : ℤ) := by
           have hqx : q.1.1 = p.1.1 + 1 := congrArg Prod.fst hq
           omega
         dsimp only [g]; simp only [hp_ne, ↓reduceDIte]
         by_cases hqm : q.1.1 = (m : ℤ)
         · simp only [hqm, ↓reduceDIte]
           exact Subtype.ext <| Prod.ext
             (t.1.match_right (oddLeftEmbed m h p) (oddLeftEmbed m h q) hq)
             (t.1.match_right (oddLeftEmbed m h q)
               (rectReflectCell (2 * m + 1) h (oddLeftEmbed m h p))
               (Prod.ext (by
                 have hqx : q.1.1 = p.1.1 + 1 := congrArg Prod.fst hq
                 simp only [rectReflectCell_apply, oddLeftEmbed]; omega)
                 (by simp [oddLeftEmbed, hq]))).symm
         · simp only [hqm, ↓reduceDIte]
           exact Subtype.ext <| Prod.ext
             (t.1.match_right (oddLeftEmbed m h p) (oddLeftEmbed m h q) hq)
             (t.1.match_right (rectReflectCell (2 * m + 1) h (oddLeftEmbed m h q))
               (rectReflectCell (2 * m + 1) h (oddLeftEmbed m h p))
               (Prod.ext (by
                 have hqx : q.1.1 = p.1.1 + 1 := congrArg Prod.fst hq
                 simp only [rectReflectCell_apply, oddLeftEmbed]; omega)
                 (by simp [oddLeftEmbed, hq]))).symm
       match_top := fun p q hq ↦ by
         have hqx : q.1.1 = p.1.1 := by rw [hq]
         dsimp only [g]
         by_cases hpm : p.1.1 = (m : ℤ)
         · have hqm : q.1.1 = (m : ℤ) := hqx.trans hpm
           simp only [hpm, hqm, ↓reduceDIte]
           have ht_eq := t.1.match_top (oddLeftEmbed m h p) (oddLeftEmbed m h q) hq
           exact Subtype.ext (Prod.ext ht_eq ht_eq)
         · have hqm : q.1.1 ≠ (m : ℤ) := hqx ▸ hpm
           simp only [hpm, hqm, ↓reduceDIte]
           exact Subtype.ext <| Prod.ext
             (t.1.match_top (oddLeftEmbed m h p) (oddLeftEmbed m h q) hq)
             (t.1.match_top (rectReflectCell (2 * m + 1) h (oddLeftEmbed m h p))
               (rectReflectCell (2 * m + 1) h (oddLeftEmbed m h q))
               (Prod.ext (by simp [oddLeftEmbed, hq]) (by simp [oddLeftEmbed, hq])))
       bdry_left := fun p hout ↦ by
         have hp := mem_rectRegion.mp p.2
         have hp0 : p.1.1 = 0 := by by_contra hne; exact hout (mem_rectRegion.mpr (by omega))
         dsimp only [g]; split_ifs with hpm
         · exact Subtype.ext <| Prod.ext
             (t.1.bdry_left (oddLeftEmbed m h p) fun hm ↦ by
               have hm' := mem_rectRegion.mp hm; dsimp [oddLeftEmbed] at hm'; omega)
             (t.1.bdry_right (oddLeftEmbed m h p) fun hm ↦ by
               have hm' := mem_rectRegion.mp hm; dsimp [oddLeftEmbed] at hm'; omega)
         · exact Subtype.ext <| Prod.ext
             (t.1.bdry_left (oddLeftEmbed m h p) fun hm ↦ by
               have hm' := mem_rectRegion.mp hm; dsimp [oddLeftEmbed] at hm'; omega)
             (t.1.bdry_right (rectReflectCell (2 * m + 1) h (oddLeftEmbed m h p)) fun hm ↦ by
               have hm' := mem_rectRegion.mp hm
               simp only [rectReflectCell_apply, oddLeftEmbed, hp0] at hm'; omega)
       bdry_right := fun p hout ↦ by
         have hp := mem_rectRegion.mp p.2
         have hpm : p.1.1 = (m : ℤ) := by by_contra hne; exact hout (mem_rectRegion.mpr (by omega))
         dsimp only [g]; simp only [hpm, ↓reduceDIte]; rfl
       bdry_top := fun p hout ↦ by
         have hp := mem_rectRegion.mp p.2
         have hy : ¬ p.1.2 + 1 < (h : ℤ) :=
           fun hlt ↦ hout (mem_rectRegion.mpr ⟨hp.1, by omega, hlt⟩)
         dsimp only [g]; split_ifs with hpm
         · have ht0 := t.1.bdry_top (oddLeftEmbed m h p) fun hm ↦
             hy (mem_rectRegion.mp hm).2.2
           exact Subtype.ext (Prod.ext ht0 ht0)
         · exact Subtype.ext <| Prod.ext
             (t.1.bdry_top (oddLeftEmbed m h p) fun hm ↦ hy (mem_rectRegion.mp hm).2.2)
             (t.1.bdry_top (rectReflectCell (2 * m + 1) h (oddLeftEmbed m h p)) fun hm ↦
               hy (mem_rectRegion.mp hm).2.2)
       bdry_bottom := fun p hout ↦ by
         have hp := mem_rectRegion.mp p.2
         have hy : ¬ 0 ≤ p.1.2 - 1 := fun hge ↦ hout (mem_rectRegion.mpr ⟨hp.1, hge, by omega⟩)
         dsimp only [g]; split_ifs with hpm
         · have hb0 := t.1.bdry_bottom (oddLeftEmbed m h p) fun hm ↦
             hy (mem_rectRegion.mp hm).2.1
           exact Subtype.ext (Prod.ext hb0 hb0)
         · exact Subtype.ext <| Prod.ext
             (t.1.bdry_bottom (oddLeftEmbed m h p) fun hm ↦ hy (mem_rectRegion.mp hm).2.1)
             (t.1.bdry_bottom (rectReflectCell (2 * m + 1) h (oddLeftEmbed m h p)) fun hm ↦
               hy (mem_rectRegion.mp hm).2.1) },
     fun p ↦ by
       dsimp only [g]; split_ifs with hpm
       · exact packSelfSym_mem_lrFoldOddCenterFinset _
       · exact packSymPair_mem_lrFoldIntFinset _⟩
  invFun s :=
    let f (u : rectRegion (2 * m + 1) h) : WangTile (Fin 3) (Fin 3) :=
      if hlt : u.1.1 < (m : ℤ) then
        unfoldLeft (s.1.tile (oddLeftProj m h u (le_of_lt hlt)))
      else if heq : u.1.1 = (m : ℤ) then
        unfoldCenter (s.1.tile (oddLeftProj m h u (le_of_eq heq)))
      else
        unfoldRight (s.1.tile (oddRightMirror m h u (by omega)))
    have hpair : ∀ u : rectRegion (2 * m + 1) h,
        (f u, f (rectReflectCell (2 * m + 1) h u)) ∈ lrSymPairsFinset := fun u ↦ by
      by_cases hlt : u.1.1 < (m : ℤ)
      · have hgt : (m : ℤ) < (rectReflectCell (2 * m + 1) h u).1.1 := by
          simp only [rectReflectCell_apply]; omega
        have hnl : ¬ (rectReflectCell (2 * m + 1) h u).1.1 < (m : ℤ) := by omega
        have hne : (rectReflectCell (2 * m + 1) h u).1.1 ≠ (m : ℤ) := by omega
        let pL := oddLeftProj m h u (le_of_lt hlt)
        have hmir : oddRightMirror m h (rectReflectCell (2 * m + 1) h u) hgt = pL :=
          Subtype.ext (Prod.ext
            (by change (2 : ℤ) * m - (((2 * m + 1 : ℕ) : ℤ) - 1 - u.1.1) = u.1.1; omega) rfl)
        dsimp only [f]; simp only [hlt, hnl, hne, ↓reduceDIte, hmir]
        have hp_mem := s.2 pL
        have hp_ne : pL.1.1 ≠ (m : ℤ) := by dsimp [pL, oddLeftProj]; omega
        simp only [hp_ne, ↓reduceIte] at hp_mem
        exact (unfold_mem_lrSymPairs_iff _).mpr hp_mem
      · by_cases heq : u.1.1 = (m : ℤ)
        · have href : rectReflectCell (2 * m + 1) h u = u :=
            Subtype.ext (Prod.ext (by simp [rectReflectCell_apply, heq]; omega) rfl)
          let pM := oddLeftProj m h u (le_of_eq heq)
          dsimp only [f]; simp only [href, heq, lt_irrefl, ↓reduceDIte]
          have hp_mem := s.2 pM
          have hp_eq : pM.1.1 = (m : ℤ) := heq
          simp only [hp_eq, ↓reduceIte] at hp_mem
          exact unfoldCenter_self_mem_lrSymPairs hp_mem
        · have hgt : (m : ℤ) < u.1.1 := by omega
          have hm_u := mem_rectRegion.mp u.2
          have hrlt : (rectReflectCell (2 * m + 1) h u).1.1 < (m : ℤ) := by
            simp only [rectReflectCell_apply]; omega
          let pR := oddRightMirror m h u hgt
          have hp_eq : oddLeftProj m h (rectReflectCell (2 * m + 1) h u) (le_of_lt hrlt) = pR :=
            Subtype.ext (Prod.ext
              (by change ((2 * m + 1 : ℕ) : ℤ) - 1 - u.1.1 = (2 : ℤ) * m - u.1.1; omega) rfl)
          dsimp only [f]; simp only [hlt, heq, hrlt, ↓reduceDIte, hp_eq]
          have hp_mem := s.2 pR
          have hp_ne : pR.1.1 ≠ (m : ℤ) := by dsimp [pR, oddRightMirror]; omega
          simp only [hp_ne, ↓reduceIte] at hp_mem
          exact swap_mem_lrSymPairsFinset ((unfold_mem_lrSymPairs_iff _).mpr hp_mem)
    ⟨{ tile := f
       match_right := fun p q hq ↦ by
         have hqx : q.1.1 = p.1.1 + 1 := congrArg Prod.fst hq
         have hqy : q.1.2 = p.1.2 := by rw [hq]
         dsimp only [f]
         by_cases hplt : p.1.1 < (m : ℤ)
         · by_cases hqlt : q.1.1 < (m : ℤ)
           · simp only [hplt, hqlt, ↓reduceDIte]
             exact congrArg (·.1.1)
               (s.1.match_right (oddLeftProj m h p (le_of_lt hplt))
                 (oddLeftProj m h q (le_of_lt hqlt)) hq)
           · have hqeq : q.1.1 = (m : ℤ) := by omega
             simp only [hplt, hqeq, lt_irrefl, ↓reduceDIte]
             exact congrArg (·.1.1)
               (s.1.match_right (oddLeftProj m h p (le_of_lt hplt))
                 (oddLeftProj m h q (le_of_eq hqeq)) hq)
         · by_cases hpeq : p.1.1 = (m : ℤ)
           · have hqgt : (m : ℤ) < q.1.1 := by omega
             have hqnl : ¬ q.1.1 < (m : ℤ) := by omega
             have hqne : q.1.1 ≠ (m : ℤ) := by omega
             simp only [hpeq, lt_irrefl, hqnl, hqne, ↓reduceDIte]
             let pM := oddLeftProj m h p (le_of_eq hpeq)
             let pL := oddRightMirror m h q hqgt
             have hstep : pM.1 = (pL.1.1 + 1, pL.1.2) :=
               Prod.ext (by dsimp [pM, pL, oddLeftProj, oddRightMirror]; omega)
                 (by dsimp [pM, pL, oddLeftProj, oddRightMirror]; omega)
             exact (congrArg (·.1.2) (s.1.match_right pL pM hstep)).symm
           · have hpgt : (m : ℤ) < p.1.1 := by omega
             have hqgt : (m : ℤ) < q.1.1 := by omega
             have hqnl : ¬ q.1.1 < (m : ℤ) := by omega
             have hqne : q.1.1 ≠ (m : ℤ) := by omega
             simp only [hplt, hpeq, hqnl, hqne, ↓reduceDIte]
             exact (congrArg (·.1.2) (s.1.match_right (oddRightMirror m h q hqgt)
               (oddRightMirror m h p hpgt)
               (Prod.ext (by dsimp [oddRightMirror]; omega)
                 (by dsimp [oddRightMirror]; omega)))).symm
       match_top := fun p q hq ↦ by
         have hqx : q.1.1 = p.1.1 := by rw [hq]
         dsimp only [f]
         by_cases hplt : p.1.1 < (m : ℤ)
         · have hqlt : q.1.1 < (m : ℤ) := hqx.trans_lt hplt
           simp only [hplt, hqlt, ↓reduceDIte]
           exact congrArg (·.1.1)
             (s.1.match_top (oddLeftProj m h p (le_of_lt hplt))
               (oddLeftProj m h q (le_of_lt hqlt)) hq)
         · by_cases hpeq : p.1.1 = (m : ℤ)
           · have hqeq : q.1.1 = (m : ℤ) := hqx.trans hpeq
             simp only [hpeq, hqeq, lt_irrefl, ↓reduceDIte]
             exact congrArg (·.1.1)
               (s.1.match_top (oddLeftProj m h p (le_of_eq hpeq))
                 (oddLeftProj m h q (le_of_eq hqeq)) hq)
           · have hqnl : ¬ q.1.1 < (m : ℤ) := hqx ▸ hplt
             have hqne : q.1.1 ≠ (m : ℤ) := hqx ▸ hpeq
             simp only [hplt, hpeq, hqnl, hqne, ↓reduceDIte]
             exact congrArg (·.1.2) (s.1.match_top (oddRightMirror m h p (by omega))
               (oddRightMirror m h q (by omega))
               (Prod.ext (by simp [oddRightMirror, hq]) (by simp [oddRightMirror, hq])))
       bdry_left := fun p hout ↦ by
         have hp := mem_rectRegion.mp p.2
         have hp0 : p.1.1 = 0 := by by_contra hne; exact hout (mem_rectRegion.mpr (by omega))
         dsimp only [f]
         by_cases hm0 : (0 : ℤ) < (m : ℤ)
         · have hplt : p.1.1 < (m : ℤ) := hp0 ▸ hm0
           simp only [hplt, ↓reduceDIte]
           exact congrArg (·.1.1)
             (s.1.bdry_left (oddLeftProj m h p (le_of_lt hplt)) fun hm ↦ by
               have hm' := mem_rectRegion.mp hm; dsimp [oddLeftProj] at hm'; omega)
         · have hmeq : p.1.1 = (m : ℤ) := by omega
           simp only [hmeq, lt_irrefl, ↓reduceDIte]
           exact congrArg (·.1.1)
             (s.1.bdry_left (oddLeftProj m h p (le_of_eq hmeq)) fun hm ↦ by
               have hm' := mem_rectRegion.mp hm; dsimp [oddLeftProj] at hm'; omega)
       bdry_right := fun p hout ↦ by
         have hp := mem_rectRegion.mp p.2
         have hplast : p.1.1 = 2 * (m : ℤ) := by
           by_contra hne; exact hout (mem_rectRegion.mpr (by omega))
         dsimp only [f]
         by_cases hm0 : (0 : ℤ) < (m : ℤ)
         · have hnl : ¬ p.1.1 < (m : ℤ) := by omega
           have hne : p.1.1 ≠ (m : ℤ) := by omega
           simp only [hnl, hne, ↓reduceDIte]
           exact congrArg (·.1.2) (s.1.bdry_left (oddRightMirror m h p (by omega)) fun hm ↦ by
             have hm' := mem_rectRegion.mp hm; dsimp [oddRightMirror] at hm'; omega)
         · have hmeq : p.1.1 = (m : ℤ) := by omega
           simp only [hmeq, lt_irrefl, ↓reduceDIte]
           exact congrArg (·.1.2)
             (s.1.bdry_left (oddLeftProj m h p (le_of_eq hmeq)) fun hm ↦ by
               have hm' := mem_rectRegion.mp hm; dsimp [oddLeftProj] at hm'; omega)
       bdry_top := fun p hout ↦ by
         have hp := mem_rectRegion.mp p.2
         have hy : ¬ p.1.2 + 1 < (h : ℤ) :=
           fun hlt ↦ hout (mem_rectRegion.mpr ⟨hp.1, by omega, hlt⟩)
         dsimp only [f]
         by_cases hplt : p.1.1 < (m : ℤ)
         · simp only [hplt, ↓reduceDIte]
           exact congrArg (·.1.1) (s.1.bdry_top (oddLeftProj m h p (le_of_lt hplt))
             fun hm ↦ hy (mem_rectRegion.mp hm).2.2)
         · by_cases hpeq : p.1.1 = (m : ℤ)
           · simp only [hpeq, lt_irrefl, ↓reduceDIte]
             exact congrArg (·.1.1) (s.1.bdry_top (oddLeftProj m h p (le_of_eq hpeq))
               fun hm ↦ hy (mem_rectRegion.mp hm).2.2)
           · simp only [hplt, hpeq, ↓reduceDIte]
             exact congrArg (·.1.2) (s.1.bdry_top (oddRightMirror m h p (by omega))
               fun hm ↦ hy (mem_rectRegion.mp hm).2.2)
       bdry_bottom := fun p hout ↦ by
         have hp := mem_rectRegion.mp p.2
         have hy : ¬ 0 ≤ p.1.2 - 1 := fun hge ↦ hout (mem_rectRegion.mpr ⟨hp.1, hge, by omega⟩)
         dsimp only [f]
         by_cases hplt : p.1.1 < (m : ℤ)
         · simp only [hplt, ↓reduceDIte]
           exact congrArg (·.1.1) (s.1.bdry_bottom (oddLeftProj m h p (le_of_lt hplt))
             fun hm ↦ hy (mem_rectRegion.mp hm).2.1)
         · by_cases hpeq : p.1.1 = (m : ℤ)
           · simp only [hpeq, lt_irrefl, ↓reduceDIte]
             exact congrArg (·.1.1) (s.1.bdry_bottom (oddLeftProj m h p (le_of_eq hpeq))
               fun hm ↦ hy (mem_rectRegion.mp hm).2.1)
           · simp only [hplt, hpeq, ↓reduceDIte]
             exact congrArg (·.1.2) (s.1.bdry_bottom (oddRightMirror m h p (by omega))
               fun hm ↦ hy (mem_rectRegion.mp hm).2.1) },
     fun u ↦ (lrSymPairs_mem_i123Tiles (hpair u)).1, hpair⟩
  left_inv t := Subtype.ext <| RegionWangTiling.ext <| funext fun u ↦ by
    dsimp only
    by_cases hlt : u.1.1 < (m : ℤ)
    · have hne : (oddLeftProj m h u (le_of_lt hlt)).1.1 ≠ (m : ℤ) := by
        dsimp [oddLeftProj]; omega
      simp only [hlt, hne, ↓reduceDIte, unfoldLeft_packSymPair]; rfl
    · by_cases heq : u.1.1 = (m : ℤ)
      · have heq' : (oddLeftProj m h u (le_of_eq heq)).1.1 = (m : ℤ) := heq
        simp only [heq, lt_irrefl, heq', ↓reduceDIte, unfoldCenter_packSelfSym]; rfl
      · have hgt : (m : ℤ) < u.1.1 := by omega
        have hm_u := mem_rectRegion.mp u.2
        have hne : (oddRightMirror m h u hgt).1.1 ≠ (m : ℤ) := by
          dsimp [oddRightMirror]; omega
        simp only [hlt, heq, hne, ↓reduceDIte, unfoldRight_packSymPair]
        exact congrArg t.1.tile (Subtype.ext (Prod.ext
          (by simp [rectReflectCell_apply, oddLeftEmbed, oddRightMirror]) rfl))
  right_inv s := Subtype.ext <| RegionWangTiling.ext <| funext fun p ↦ by
    have hp := mem_rectRegion.mp p.2
    dsimp only
    by_cases hpm : p.1.1 = (m : ℤ)
    · simp only [hpm, ↓reduceDIte]
      have heq : (oddLeftEmbed m h p).1.1 = (m : ℤ) := hpm
      have hp_mem := s.2 p; simp only [hpm, ↓reduceIte] at hp_mem
      have hproj : oddLeftProj m h (oddLeftEmbed m h p) (le_of_eq heq) = p := Subtype.ext rfl
      simp only [heq, lt_irrefl, ↓reduceDIte, hproj]
      exact packSelfSym_unfoldCenter hp_mem
    · simp only [hpm, ↓reduceDIte]
      have hlt : (oddLeftEmbed m h p).1.1 < (m : ℤ) := by dsimp [oddLeftEmbed]; omega
      have hrgt : (m : ℤ) < (rectReflectCell (2 * m + 1) h (oddLeftEmbed m h p)).1.1 := by
        simp only [rectReflectCell_apply, oddLeftEmbed]; omega
      have hrnl : ¬ (rectReflectCell (2 * m + 1) h (oddLeftEmbed m h p)).1.1 < (m : ℤ) := by omega
      have hrne : (rectReflectCell (2 * m + 1) h (oddLeftEmbed m h p)).1.1 ≠ (m : ℤ) := by omega
      have hproj : oddLeftProj m h (oddLeftEmbed m h p) (le_of_lt hlt) = p := Subtype.ext rfl
      have hmir : oddRightMirror m h (rectReflectCell (2 * m + 1) h (oddLeftEmbed m h p)) hrgt =
          p := Subtype.ext (Prod.ext (by simp [oddRightMirror, oddLeftEmbed]) rfl)
      apply foldTileToPair_injective
      rw [← foldWangTilePair_unfold, unfoldLeft_packSymPair, unfoldRight_packSymPair]
      simp only [hlt, hrnl, hrne, ↓reduceDIte, hproj, hmir]
      exact foldWangTilePair_unfold (s.1.tile p)

/-- **Odd-width folded chessboard enumeration theorem** (Section 5.2, Example 5.2, lines 2047–2056):
the weighted Wang sum of `lrFoldOddTileSets m h` over `rectRegion (m + 1) h` equals the exact count
of left-right symmetric `{dominoI2, straightI3}` partial placements on `(2m + 1) × h`. -/
theorem regionWangSumPos_lrFoldOdd_eq {K : Type*} [CommSemiring K] (m h : ℕ) :
    regionWangSumPos (rectRegion (m + 1) h) h0 v0 (lrFoldOddTileSets (K := K) m h) =
      (lrSymPartialPlacementCount {dominoI2, straightI3} (2 * m + 1) h : K) := by
  classical
  let P (t : RegionWangTiling FoldH FoldV (rectRegion (m + 1) h) h0 v0) : Prop :=
    ∀ p : rectRegion (m + 1) h,
      if p.1.1 = (m : ℤ) then t.tile p ∈ lrFoldOddCenterFinset else t.tile p ∈ lrFoldIntFinset
  let _ : DecidablePred P := Classical.decPred P
  let instSub : Fintype { t // P t } := Subtype.fintype P
  rw [lrSymPartialPlacementCount_eq_lrSymPolyominoTilingCount, ← card_symWangTiling_eq,
    @Fintype.card_congr _ _ (instFintypeSymWangTiling (2 * m + 1) h) instSub
      (symWangEquivOddFolded m h),
    regionWangSumPos_def]
  have hwt : ∀ t : RegionWangTiling FoldH FoldV (rectRegion (m + 1) h) h0 v0,
      t.weightPos (lrFoldOddTileSets (K := K) m h) = if P t then 1 else 0 := fun t ↦ by
    rw [RegionWangTiling.weightPos_def]
    by_cases hPt : P t
    · simp only [hPt, ↓reduceIte]; refine Finset.prod_eq_one fun p _ ↦ ?_
      have hp := hPt p; dsimp only [lrFoldOddTileSets, lrFoldOddCenterSet]
      split_ifs at hp ⊢
      · exact wangSetIndicator_of_mem (Finset.mem_coe.mpr hp)
      · rw [lrFoldIntSet_def]; exact wangSetIndicator_of_mem (Finset.mem_coe.mpr hp)
    · simp only [hPt, ↓reduceIte]; dsimp only [P] at hPt; push Not at hPt; obtain ⟨p, hp⟩ := hPt
      refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
      dsimp only [lrFoldOddTileSets, lrFoldOddCenterSet]
      split_ifs at hp ⊢
      · exact wangSetIndicator_of_notMem (fun hc ↦ hp (Finset.mem_coe.mp hc))
      · rw [lrFoldIntSet_def]; exact wangSetIndicator_of_notMem (fun hc ↦ hp (Finset.mem_coe.mp hc))
  simp_rw [hwt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  exact congrArg Nat.cast (Fintype.card_subtype P).symm

/-- **Odd-width folded helicoid contraction theorem** (Section 5.2, Example 5.2, lines 2047–2056):
contracting `rectHelicoidTileSetsPos m h h0 (lrFoldOddTileSets m h)` evaluates to the exact count
of left-right symmetric `{dominoI2, straightI3}` partial placements on `(2m + 1) × h`. -/
theorem helicoidFold_lrFoldOdd_eq {K : Type*} [CommSemiring K] (m h : ℕ) :
    helicoidFold (helicoidInitialState (l := m + 1) h0 v0)
        (rectHelicoidTileSetsPos m h h0 (lrFoldOddTileSets (K := K) m h)) (h0, fun _ ↦ v0) =
      (lrSymPartialPlacementCount {dominoI2, straightI3} (2 * m + 1) h : K) := by
  rw [helicoidFold_rect_eq_regionWangSumPos, regionWangSumPos_lrFoldOdd_eq]

end OddFolding

/-! ### Part 4: State-Tensor Reduction and Transposed Vertical Folding (Lines 2066–2080) -/

section ComplexityAndTranspose

/-- Even-width (`l = 2m`) folded frontier state-tensor cardinality `\hat{θ} \hat{σ}^m` (line 2069).
-/
theorem card_lrFoldFrontier_even (FoldΘ FoldS : Type*) [Fintype FoldΘ] [Fintype FoldS] (m : ℕ) :
    Fintype.card (FoldΘ × (Fin m → FoldS)) = Fintype.card FoldΘ * Fintype.card FoldS ^ m := by
  simp [Fintype.card_prod, Fintype.card_fin]

/-- Odd-width (`l = 2m + 1`) folded frontier state-tensor cardinality `\hat{θ} σ \hat{σ}^m`
(line 2070), carrying `m` folded vertical edges in `FoldS` and `1` center vertical edge in `S`. -/
theorem card_lrFoldFrontier_odd (FoldΘ FoldS S : Type*) [Fintype FoldΘ] [Fintype FoldS] [Fintype S]
    (m : ℕ) :
    Fintype.card (FoldΘ × (Fin m → FoldS) × S) =
      Fintype.card FoldΘ * Fintype.card S * Fintype.card FoldS ^ m := by
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
    Finset.card_univ]
  ring

/-- Exponential vertical-factor reduction when `\hat{σ} < σ^2` (line 2073): `\hat{σ}^m < σ^{2m}`. -/
theorem lrFold_state_exp_reduction {hatσ σ m : ℕ} (hσ : hatσ < σ ^ 2) (hm : 1 ≤ m) :
    hatσ ^ m < σ ^ (2 * m) :=
  pow_mul σ 2 m ▸ Nat.pow_lt_pow_left hσ (Nat.ne_of_gt hm)

/-- Concrete `{I_1, I_2, I_3}` even-width state-tensor reduction: for every `m ≥ 1` (`l = 2m ≥ 2`),
`4 * 3^m < 3 * 3^(2m)` (`\hat{θ} \hat{σ}^m < θ σ^{2m}`). -/
theorem lrFold_i123_even_state_lt {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card (FoldH × (Fin m → FoldV)) <
      Fintype.card (Fin 3 × (Fin (2 * m) → Fin 3)) := by
  rw [card_lrFoldFrontier_even, card_helicoidFrontier, card_foldH, card_foldV, Fintype.card_fin]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hle : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  have h1 : 4 * 3 ^ (1 + k) = 12 * 3 ^ k := by rw [pow_add, pow_one]; ring
  have h2 : 3 * 3 ^ (2 * (1 + k)) = 27 * (3 ^ k * 3 ^ k) := by
    rw [show 2 * (1 + k) = 2 + k + k by omega, pow_add, pow_add]; ring
  have h3 : 3 ^ k ≤ 3 ^ k * 3 ^ k := Nat.le_mul_of_pos_left _ hle
  omega

/-- Concrete `{I_1, I_2, I_3}` odd-width state-tensor reduction: for every `m ≥ 1`
(`l = 2m + 1 ≥ 3`), `4 * 3 * 3^m < 3 * 3^(2m + 1)` (`\hat{θ} σ \hat{σ}^m < θ σ^{2m+1}`). -/
theorem lrFold_i123_odd_state_lt {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card (FoldH × (Fin m → FoldV) × Fin 3) <
      Fintype.card (Fin 3 × (Fin (2 * m + 1) → Fin 3)) := by
  rw [card_lrFoldFrontier_odd, card_helicoidFrontier, card_foldH, card_foldV, Fintype.card_fin]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hle : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  have h1 : 4 * 3 * 3 ^ (1 + k) = 36 * 3 ^ k := by rw [pow_add, pow_one]; ring
  have h2 : 3 * 3 ^ (2 * (1 + k) + 1) = 81 * (3 ^ k * 3 ^ k) := by
    rw [show 2 * (1 + k) + 1 = 3 + k + k by omega, pow_add, pow_add]; ring
  have h3 : 3 ^ k ≤ 3 ^ k * 3 ^ k := Nat.le_mul_of_pos_left _ hle
  omega

/-- **Position-dependent rectangular transpose theorem** (lines 2075–2079): transposing a
position-dependent rectangular Wang tiling problem swaps `(l, h)` to `(h, l)` and `(Θ, S)` to
`(S, Θ)` while preserving `regionWangSumPos` identically. -/
theorem regionWangSumPos_rect_transpose {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (l h : ℕ) (sharpΘ : Θ) (sharpS : S) (Ts : rectRegion l h → WangTileSet Θ S K) :
    regionWangSumPos (rectRegion l h) sharpΘ sharpS Ts =
      regionWangSumPos (rectRegion h l) sharpS sharpΘ
        (fun q ↦ Ts ((rectTransposeCoord l h).symm q) ∘ WangTile.transpose) := by
  rw [regionWangSumPos_def, regionWangSumPos_def,
    ← (rectWangTilingTransposeEquiv Θ S l h sharpΘ sharpS).sum_comp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [RegionWangTiling.weightPos_def, RegionWangTiling.weightPos_def,
    ← (rectTransposeCoord l h).prod_comp]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  change Ts p (r.tile p) =
    Ts ((rectTransposeCoord l h).symm (rectTransposeCoord l h p))
      (WangTile.transpose (WangTile.transpose
        (r.tile ((rectTransposeCoord l h).symm (rectTransposeCoord l h p)))))
  rw [Equiv.symm_apply_apply, WangTile.transpose_transpose]

/-- Transposed folded frontier state-tensor cardinality `\hat{σ} \cdot \hat{θ}^h` (line 2078). -/
theorem card_lrFoldTransposeFrontier (FoldΘ FoldS : Type*) [Fintype FoldΘ] [Fintype FoldS]
    (h : ℕ) :
    Fintype.card (FoldS × (Fin h → FoldΘ)) = Fintype.card FoldS * Fintype.card FoldΘ ^ h := by
  simp [Fintype.card_prod, Fintype.card_fin]

/-- Concrete `{I_1, I_2, I_3}` transposed vertical-folding frontier cardinality `3 * 4^h`
(line 2078). -/
theorem card_lrFoldTransposeFrontier_i123 (h : ℕ) :
    Fintype.card (FoldV × (Fin h → FoldH)) = 3 * 4 ^ h := by
  rw [card_lrFoldTransposeFrontier, card_foldV, card_foldH]

end ComplexityAndTranspose

/-! ### Part 5: Burnside / Pólya Flip-Equivalence Enumeration (Lines 2082–2083) -/

section PolyaFlipQuotient

/-- Orbit equivalence relation generated by an involutive permutation `τ : α ≃ α`:
`x ≈ y` iff `y = x` or `y = τ x`. -/
def involutionSetoid {α : Type*} (τ : α ≃ α) (hτ : ∀ x, τ (τ x) = x) : Setoid α where
  r x y := y = x ∨ y = τ x
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by rintro x y (rfl | rfl) <;> [exact Or.inl rfl; exact Or.inr (hτ x).symm]
      trans := by
        rintro x y z (rfl | rfl) (rfl | rfl)
        exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (hτ x)] }

/-- Quotient of `α` identifying each element `x` with its flip image `τ x`. -/
abbrev FlipQuotient {α : Type*} (τ : α ≃ α) (hτ : ∀ x, τ (τ x) = x) : Type _ :=
  Quotient (involutionSetoid τ hτ)

/-- Decidable equivalence relation instance for `involutionSetoid` on decidable-equality types. -/
instance instDecidableRelInvolutionSetoid {α : Type*} [DecidableEq α] (τ : α ≃ α)
    (hτ : ∀ x, τ (τ x) = x) : DecidableRel (involutionSetoid τ hτ).r :=
  fun x y ↦ inferInstanceAs (Decidable (y = x ∨ y = τ x))

/-- **Burnside / Pólya orbit-counting formula for involutions** (line 2082):
twice the number of flip-equivalence classes equals the total count plus the number of
flip-symmetric fixed points. -/
theorem two_mul_card_flipQuotient {α : Type*} [Fintype α] [DecidableEq α]
    (τ : α ≃ α) (hτ : ∀ x, τ (τ x) = x) :
    2 * Fintype.card (FlipQuotient τ hτ) =
      Fintype.card α + Fintype.card { x : α // τ x = x } := by
  let S := involutionSetoid τ hτ
  let fib₁ (q : Quotient S) : Finset α := Finset.univ.filter (fun x ↦ Quotient.mk S x = q)
  let fib₂ (q : Quotient S) : Finset α :=
    Finset.univ.filter (fun x ↦ Quotient.mk S x = q ∧ τ x = x)
  have hsum₁ : Fintype.card α = ∑ q : Quotient S, (fib₁ q).card := by
    rw [← Finset.card_univ, ← Finset.card_biUnion (fun q₁ _ q₂ _ hne ↦
      Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
        hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2))]
    exact congrArg Finset.card (Finset.ext fun x ↦ by simp [fib₁])
  have hsum₂ : Fintype.card { x : α // τ x = x } = ∑ q : Quotient S, (fib₂ q).card := by
    rw [Fintype.card_subtype, ← Finset.card_biUnion (fun q₁ _ q₂ _ hne ↦
      Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
        hne ((Finset.mem_filter.mp hx₁).2.1.symm.trans (Finset.mem_filter.mp hx₂).2.1))]
    exact congrArg Finset.card (Finset.ext fun x ↦ by simp [fib₂])
  have horb : ∀ q : Quotient S, (fib₁ q).card + (fib₂ q).card = 2 := fun q ↦ by
    obtain ⟨x₀, rfl⟩ := Quotient.exists_rep q
    by_cases hfix : τ x₀ = x₀
    · have hf₁ : fib₁ (Quotient.mk S x₀) = {x₀} := Finset.ext fun x ↦ by
        simp only [fib₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Quotient.eq]; change (x₀ = x ∨ x₀ = τ x) ↔ x = x₀
        exact ⟨fun h ↦ h.elim Eq.symm fun hx ↦ hτ x ▸ hx ▸ hfix, fun h ↦ Or.inl h.symm⟩
      have hf₂ : fib₂ (Quotient.mk S x₀) = {x₀} := Finset.ext fun x ↦ by
        simp only [fib₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Quotient.eq]; change (x₀ = x ∨ x₀ = τ x) ∧ τ x = x ↔ x = x₀
        exact ⟨fun ⟨h, _⟩ ↦ h.elim Eq.symm fun hx ↦ hτ x ▸ hx ▸ hfix,
          fun h ↦ ⟨Or.inl h.symm, h ▸ hfix⟩⟩
      rw [hf₁, hf₂, Finset.card_singleton]
    · have hf₁ : fib₁ (Quotient.mk S x₀) = {x₀, τ x₀} := Finset.ext fun x ↦ by
        simp only [fib₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Quotient.eq]; change (x₀ = x ∨ x₀ = τ x) ↔ x = x₀ ∨ x = τ x₀
        exact ⟨fun h ↦ h.elim (Or.inl ∘ Eq.symm) fun hx ↦ Or.inr (hx ▸ (hτ x).symm),
          fun h ↦ h.elim (Or.inl ∘ Eq.symm) fun hx ↦ Or.inr (hx ▸ (hτ x₀).symm)⟩
      have hf₂ : fib₂ (Quotient.mk S x₀) = ∅ := Finset.ext fun x ↦ by
        simp only [fib₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and, Quotient.eq]; change (x₀ = x ∨ x₀ = τ x) → τ x ≠ x
        rintro (hx | hx) <;> [exact hx ▸ hfix; exact fun htx ↦ hfix (by rw [hx, hτ, htx])]
      rw [hf₁, hf₂, Finset.card_pair (Ne.symm hfix), Finset.card_empty]
  change 2 * Fintype.card (Quotient S) = _
  rw [hsum₁, hsum₂, ← Finset.sum_add_distrib]
  simp_rw [horb, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Explicit division form of the Burnside / Pólya flip-quotient cardinality formula. -/
theorem card_flipQuotient_eq_div_two {α : Type*} [Fintype α] [DecidableEq α]
    (τ : α ≃ α) (hτ : ∀ x, τ (τ x) = x) :
    Fintype.card (FlipQuotient τ hτ) =
      (Fintype.card α + Fintype.card { x : α // τ x = x }) / 2 := by
  rw [← two_mul_card_flipQuotient τ hτ, Nat.mul_div_right _ (by decide)]

/-- Number of partial placements of `M` in `rectRegion l h` up to left-right flip symmetry. -/
noncomputable def flipPartialPlacementCount (M : Set (Finset (ℤ × ℤ))) (l h : ℕ)
    (hClosed : ∀ Q ∈ M, ∀ P, RotCongruent Q P →
      ∃ Q' ∈ M, RotCongruent Q' (reflectXRect l P)) : ℕ := by
  classical
  exact Fintype.card
    (FlipQuotient (lrReflectPartialPlacement M l h hClosed)
      (fun S ↦ lrReflectPartialPlacement_involutive S))

/-- **Pólya flip-symmetry formula for partial placements** (Section 5.2, lines 2082–2083). -/
theorem two_mul_flipPartialPlacementCount (M : Set (Finset (ℤ × ℤ))) (l h : ℕ)
    (hClosed : ∀ Q ∈ M, ∀ P, RotCongruent Q P →
      ∃ Q' ∈ M, RotCongruent Q' (reflectXRect l P)) :
    2 * flipPartialPlacementCount M l h hClosed =
      Fintype.card (PartialPlacement M (rectRegion l h)) + lrSymPartialPlacementCount M l h := by
  classical
  unfold flipPartialPlacementCount
  rw [lrSymPartialPlacementCount_eq_card, two_mul_card_flipQuotient]
  refine congrArg (_ + ·) (@Fintype.card_congr _ _ _ _
    (Equiv.subtypeEquivRight fun S ↦ lrReflectPartialPlacement_eq_self_iff S))

/-- Number of `{monoI1, dominoI2, straightI3}` tilings of `rectRegion l h` up to left-right flip
symmetry (Example 5.2, line 2082). -/
noncomputable def flipPolyominoTilingCountI123 (l h : ℕ) : ℕ := by
  classical
  exact Fintype.card
    (FlipQuotient (lrReflectPolyominoTilingI123 l h)
      (lrReflectPolyominoTilingI123_involutive l h))

/-- **Pólya flip-symmetry formula for `{I_1, I_2, I_3}` tilings** (Example 5.2, lines 2082–2083):
twice the number of tilings modulo left-right reflection equals the unrestricted tiling count plus
the left-right symmetric tiling count. -/
theorem two_mul_flipPolyominoTilingCountI123 (l h : ℕ) :
    2 * flipPolyominoTilingCountI123 l h =
      polyominoTilingCount {monoI1, dominoI2, straightI3} (rectRegion l h) +
        lrSymPolyominoTilingCount {monoI1, dominoI2, straightI3} l h := by
  classical
  unfold flipPolyominoTilingCountI123
  rw [polyominoTilingCount_def, lrSymPolyominoTilingCount_eq_card, two_mul_card_flipQuotient]
  refine congrArg (_ + ·) (@Fintype.card_congr _ _ _ _
    (Equiv.subtypeEquivRight (lrReflectPolyominoTilingI123_eq_self_iff l h)))

end PolyaFlipQuotient

end Papers.arxiv_2503_17698
