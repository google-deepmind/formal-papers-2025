module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wayne Goddard, Sonwabile Mafunda, "A Note
   on Distance-Fall Colorings", arXiv:2508.21232v1, https://arxiv.org/abs/2508.21232v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2508_21232.Basic

/-!
# Distance-Fall Colorings Under Cartesian Graph Products

Formalization of the Cartesian product permanence results at the end of Section 2 of
Goddard and Mafunda, *A Note on Distance-Fall Colorings* (`arXiv:2508.21232`):

1. **Modular sum construction**: if `G` has a distance-`d` fall `k`-coloring `fG` and `H` has a
   proper `k`-coloring `fH`, then `(g, h) ↦ fG g + fH h` in `Fin k` (and more generally in any
   `AddCommGroup α`) is a distance-`d` fall `k`-coloring of `G □ H`, specializing at `d = 1` to
   the Kaul–Mitillos fall-coloring theorem (`Papers.arxiv_2508_21232.IsFallColoring.boxProdAdd`).
2. **Product pair construction**: if `G` has a distance-`dG` fall `kG`-coloring and `H` has a
   distance-`dH` fall `kH`-coloring, then `(g, h) ↦ (fG g, fH h)` gives a distance-`(dG + dH)`
   fall `(kG * kH)`-coloring of `G □ H`.
3. **Concrete Cartesian product witnesses**: `C_5 □ K_3` is distance-`2` fall `3`-colorable,
   `C_5 □ C_5` is distance-`4` fall `9`-colorable, and `K_2 □ K_2` is fall `2`-colorable.

## Main declarations

All declarations live in `namespace Papers.arxiv_2508_21232`:

- `Papers.arxiv_2508_21232.boxProdAdd`, `Papers.arxiv_2508_21232.boxProdAdd_apply`,
  `Papers.arxiv_2508_21232.IsDistFallColoring.boxProdAdd`,
  `Papers.arxiv_2508_21232.DistFallColorable.boxProd_of_colorable`,
  `Papers.arxiv_2508_21232.IsFallColoring.boxProdAdd`
- `Papers.arxiv_2508_21232.boxProdAddGroup`,
  `Papers.arxiv_2508_21232.boxProdAddGroup_apply`,
  `Papers.arxiv_2508_21232.IsDistFallColoring.boxProdAddGroup`
- `Papers.arxiv_2508_21232.boxProdPair`, `Papers.arxiv_2508_21232.boxProdPair_apply`,
  `Papers.arxiv_2508_21232.IsDistFallColoring.boxProdPair`,
  `Papers.arxiv_2508_21232.boxProdMul`, `Papers.arxiv_2508_21232.boxProdMul_apply`,
  `Papers.arxiv_2508_21232.IsDistFallColoring.boxProdMul`,
  `Papers.arxiv_2508_21232.DistFallColorable.boxProd`
- `Papers.arxiv_2508_21232.distFallColorable_two_three_cycleGraph_five_boxProd_top`,
  `Papers.arxiv_2508_21232.distFallColorable_four_nine_cycleGraph_five_boxProd`,
  `Papers.arxiv_2508_21232.distFallColorable_one_two_top_fin_two_boxProd`

## Source correspondence

Corresponds to the Cartesian product remarks at the end of Section 2 of
`A_Note_on_Distance-Fall_Colorings.tex` (`arXiv:2508.21232v1`).
-/

public section

namespace Papers.arxiv_2508_21232

open SimpleGraph

section BoxProdSum

variable {V W α : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Modular sum coloring `(g, h) ↦ fG g + fH h` of `G □ H` from `k`-colorings `fG` of `G` and
`fH` of `H`. -/
def boxProdAdd {k : ℕ} (fG : G.Coloring (Fin k)) (fH : H.Coloring (Fin k)) :
    (G □ H).Coloring (Fin k) :=
  Coloring.mk (fun x ↦ fG x.1 + fH x.2) fun {x y} hxy ↦ by
    rcases boxProd_adj.mp hxy with ⟨hG, heq⟩ | ⟨hH, heq⟩
    · rw [heq]
      exact fun h ↦ fG.valid hG (add_right_cancel h)
    · rw [heq]
      exact fun h ↦ fH.valid hH (add_left_cancel h)

/-- Definitional expansion of `boxProdAdd`. -/
@[simp, grind =]
lemma boxProdAdd_apply {k : ℕ} (fG : G.Coloring (Fin k)) (fH : H.Coloring (Fin k))
    (g : V) (h : W) : boxProdAdd fG fH (g, h) = fG g + fH h := by rfl

/-- If `fG` is a distance-`d` fall `k`-coloring of `G` and `fH` is any proper `k`-coloring of `H`,
then `boxProdAdd fG fH` is a distance-`d` fall `k`-coloring of `G □ H`. -/
theorem IsDistFallColoring.boxProdAdd {d k : ℕ} {fG : G.Coloring (Fin k)}
    (hfG : IsDistFallColoring G d fG) (fH : H.Coloring (Fin k)) :
    IsDistFallColoring (G □ H) d (boxProdAdd fG fH) := by
  rw [isDistFallColoring_iff] at hfG ⊢
  intro x a
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact a.elim0
  · let _ : NeZero k := ⟨hkpos.ne'⟩
    obtain ⟨g', hg', hdist⟩ := hfG x.1 (a - fH x.2)
    refine ⟨(g', x.2), ?_, ?_⟩
    · simp [hg']
    · simpa [edist_boxProd] using hdist

/-- If `G` is distance-`d` fall `k`-colorable and `H` is `k`-colorable, then `G □ H` is
distance-`d` fall `k`-colorable. -/
theorem DistFallColorable.boxProd_of_colorable {d k : ℕ} (hG : DistFallColorable G d k)
    (hH : H.Colorable k) : DistFallColorable (G □ H) d k := by
  obtain ⟨fG, hfG⟩ := distFallColorable_iff.mp hG
  obtain ⟨fH⟩ := hH
  exact distFallColorable_iff.mpr ⟨boxProdAdd fG fH, hfG.boxProdAdd fH⟩

/-- Kaul–Mitillos fall-coloring theorem for Cartesian products: if `fG` is a fall `k`-coloring of
`G` and `fH` is a proper `k`-coloring of `H`, then `boxProdAdd fG fH` is a fall `k`-coloring of
`G □ H`. -/
theorem IsFallColoring.boxProdAdd {k : ℕ} {fG : G.Coloring (Fin k)} (hfG : IsFallColoring G fG)
    (fH : H.Coloring (Fin k)) : IsFallColoring (G □ H) (boxProdAdd fG fH) :=
  (isDistFallColoring_one_iff_isFallColoring _ _).mp
    (((isDistFallColoring_one_iff_isFallColoring G fG).mpr hfG).boxProdAdd fH)

/-- Group-sum coloring `(g, h) ↦ fG g + fH h` of `G □ H` for any additive commutative group of
colors `α`. -/
def boxProdAddGroup [AddCommGroup α] (fG : G.Coloring α) (fH : H.Coloring α) :
    (G □ H).Coloring α :=
  Coloring.mk (fun x ↦ fG x.1 + fH x.2) fun {x y} hxy ↦ by
    rcases boxProd_adj.mp hxy with ⟨hG, heq⟩ | ⟨hH, heq⟩
    · rw [heq]
      exact fun h ↦ fG.valid hG (add_right_cancel h)
    · rw [heq]
      exact fun h ↦ fH.valid hH (add_left_cancel h)

/-- Definitional expansion of `boxProdAddGroup`. -/
@[simp, grind =]
lemma boxProdAddGroup_apply [AddCommGroup α] (fG : G.Coloring α) (fH : H.Coloring α)
    (g : V) (h : W) : boxProdAddGroup fG fH (g, h) = fG g + fH h := by rfl

/-- Distance-`d` fall permanence under `boxProdAddGroup` for any additive commutative group `α`. -/
theorem IsDistFallColoring.boxProdAddGroup [AddCommGroup α] {d : ℕ} {fG : G.Coloring α}
    (hfG : IsDistFallColoring G d fG) (fH : H.Coloring α) :
    IsDistFallColoring (G □ H) d (boxProdAddGroup fG fH) := by
  rw [isDistFallColoring_iff] at hfG ⊢
  intro x a
  obtain ⟨g', hg', hdist⟩ := hfG x.1 (a - fH x.2)
  refine ⟨(g', x.2), ?_, ?_⟩
  · simp [hg']
  · simpa [edist_boxProd] using hdist

end BoxProdSum

section BoxProdPair

variable {V W α β : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Product-palette coloring `(g, h) ↦ (fG g, fH h)` of `G □ H`. -/
def boxProdPair (fG : G.Coloring α) (fH : H.Coloring β) :
    (G □ H).Coloring (α × β) :=
  Coloring.mk (fun x ↦ (fG x.1, fH x.2)) fun {x y} hxy ↦ by
    rcases boxProd_adj.mp hxy with ⟨hG, _⟩ | ⟨hH, _⟩
    · exact fun h ↦ fG.valid hG (congrArg Prod.fst h)
    · exact fun h ↦ fH.valid hH (congrArg Prod.snd h)

/-- Definitional expansion of `boxProdPair`. -/
@[simp, grind =]
lemma boxProdPair_apply (fG : G.Coloring α) (fH : H.Coloring β) (g : V) (h : W) :
    boxProdPair fG fH (g, h) = (fG g, fH h) := by rfl

/-- If `fG` is distance-`dG` fall on `G` and `fH` is distance-`dH` fall on `H`, then
`boxProdPair fG fH` is distance-`(dG + dH)` fall on `G □ H`. -/
theorem IsDistFallColoring.boxProdPair {dG dH : ℕ} {fG : G.Coloring α} {fH : H.Coloring β}
    (hfG : IsDistFallColoring G dG fG) (hfH : IsDistFallColoring H dH fH) :
    IsDistFallColoring (G □ H) (dG + dH) (boxProdPair fG fH) := by
  rw [isDistFallColoring_iff] at hfG hfH ⊢
  intro x ⟨a, b⟩
  obtain ⟨g', hg', hdG⟩ := hfG x.1 a
  obtain ⟨h', hh', hdH⟩ := hfH x.2 b
  refine ⟨(g', h'), ?_, ?_⟩
  · simp [hg', hh']
  · rw [edist_boxProd, Nat.cast_add]
    exact add_le_add hdG hdH

/-- Reindexed `(kG * kH)`-coloring of `G □ H` induced by `fG : G.Coloring (Fin kG)` and
`fH : H.Coloring (Fin kH)`. -/
def boxProdMul {kG kH : ℕ} (fG : G.Coloring (Fin kG)) (fH : H.Coloring (Fin kH)) :
    (G □ H).Coloring (Fin (kG * kH)) :=
  (G □ H).recolorOfEquiv finProdFinEquiv (boxProdPair fG fH)

/-- Definitional expansion of `boxProdMul`. -/
@[simp, grind =]
lemma boxProdMul_apply {kG kH : ℕ} (fG : G.Coloring (Fin kG))
    (fH : H.Coloring (Fin kH)) (g : V) (h : W) :
    boxProdMul fG fH (g, h) = finProdFinEquiv (fG g, fH h) := by rfl

/-- If `fG` is distance-`dG` fall on `G` and `fH` is distance-`dH` fall on `H`, then
`boxProdMul fG fH` is a distance-`(dG + dH)` fall `(kG * kH)`-coloring of `G □ H`. -/
theorem IsDistFallColoring.boxProdMul {dG dH kG kH : ℕ} {fG : G.Coloring (Fin kG)}
    {fH : H.Coloring (Fin kH)} (hfG : IsDistFallColoring G dG fG)
    (hfH : IsDistFallColoring H dH fH) :
    IsDistFallColoring (G □ H) (dG + dH) (boxProdMul fG fH) :=
  (recolorOfEquiv_isDistFallColoring_iff finProdFinEquiv
    (arxiv_2508_21232.boxProdPair fG fH)).mpr (hfG.boxProdPair hfH)

/-- If `G` is distance-`dG` fall `kG`-colorable and `H` is distance-`dH` fall `kH`-colorable,
then `G □ H` is distance-`(dG + dH)` fall `(kG * kH)`-colorable. -/
theorem DistFallColorable.boxProd {dG dH kG kH : ℕ} (hG : DistFallColorable G dG kG)
    (hH : DistFallColorable H dH kH) :
    DistFallColorable (G □ H) (dG + dH) (kG * kH) := by
  obtain ⟨fG, hfG⟩ := distFallColorable_iff.mp hG
  obtain ⟨fH, hfH⟩ := distFallColorable_iff.mp hH
  exact distFallColorable_iff.mpr ⟨boxProdMul fG fH, hfG.boxProdMul hfH⟩

end BoxProdPair

/-! ### Concrete Cartesian Product Witnesses -/

section Witnesses

/-- Witness: `C_5 □ K_3` admits a distance-`2` fall `3`-coloring. -/
theorem distFallColorable_two_three_cycleGraph_five_boxProd_top :
    DistFallColorable (cycleGraph 5 □ (⊤ : SimpleGraph (Fin 3))) 2 3 :=
  distFallColorable_two_three_cycleGraph_five.boxProd_of_colorable
    ⟨Coloring.mk id fun h ↦ h⟩

/-- Witness: `C_5 □ C_5` admits a distance-`4` fall `9`-coloring. -/
theorem distFallColorable_four_nine_cycleGraph_five_boxProd :
    DistFallColorable (cycleGraph 5 □ cycleGraph 5) 4 9 :=
  distFallColorable_two_three_cycleGraph_five.boxProd distFallColorable_two_three_cycleGraph_five

/-- Witness: the `4`-cycle `K_2 □ K_2` admits a fall `2`-coloring. -/
theorem distFallColorable_one_two_top_fin_two_boxProd :
    DistFallColorable ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))) 1 2 :=
  (distFallColorable_one_two_of_isBipartite connected_top
    ⟨Coloring.mk id fun h ↦ h⟩).boxProd_of_colorable ⟨Coloring.mk id fun h ↦ h⟩

end Witnesses

end Papers.arxiv_2508_21232
