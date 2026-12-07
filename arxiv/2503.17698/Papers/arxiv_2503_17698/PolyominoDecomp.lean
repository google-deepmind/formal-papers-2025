module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Kai
   Liang, "Solving Tiling Enumeration Problems by Tensor Network Contractions", arXiv:2503.17698
   (v4), https://arxiv.org/abs/2503.17698. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2503_17698.RectWang
public import Papers.arxiv_2503_17698.PolyominoShapes

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Wang Decompositions of Polyomino Sets and General-Region Enumeration

This module formalizes non-boundary bond graphs `glueGraph`, connected-component partitions
`wangTilingFinpartition`, irreducible Wang tilings `IrreducibleWangTiling`, the partition-gluing
bijection `regionWangTilingEquivFinpartition`, weighted and unweighted Wang decompositions, and the
master general-region enumeration theorem under standard Lean axioms (`arXiv:2503.17698v4`,
Section 4).

## Main declarations

* `glueGraph`, `wangTilingFinpartition`, `restrictWangTilingPart`,
  `connected_glueGraph_restrictWangTilingPart`, `isPolyomino_of_mem_wangTilingFinpartition`.
* `IrreducibleWangTiling`, `irreducibleWangSum`, `regionWangTilingEquivFinpartition`,
  `regionWangSum_eq_sum_finpartition_prod`.
* `IsWeightedWangDecomposition`, `IsWangDecomposition`, `wangSetIndicator`,
  `IsWeightedWangDecomposition.regionWangSum_eq`, `IsWangDecomposition.regionWangSum_eq`,
  `helicoidFold_rect_eq_polyominoTilingCount`, `isWangDecomposition_of_normalized`,
  `isWeightedWangDecomposition_of_normalized`.

## Source correspondence

* `TilEnumbyTNC_prepv1.tex` (`arXiv:2503.17698v4`):
  Section 4 (lines 1013–1046 and 1210–1215).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_17698

open Combinatorics.Grid

/-! ### Bond Graph `glueGraph` and Connected-Component `Finpartition` -/

section GlueGraph

variable {Θ S : Type*} {R P : Finset (ℤ × ℤ)} {sharpΘ : Θ} {sharpS : S}

/-- Coincidence of the rectangular region definitions `rectCellsZ2` and `rectRegion`. -/
@[grind =] lemma rectCellsZ2_eq_rectRegion (l h : ℕ) : rectCellsZ2 l h = rectRegion l h := by
  rw [rectCellsZ2_def, rectRegion_def]

/-- Internal non-boundary bond graph on `R` induced by a valid Wang tiling `t`. -/
def glueGraph (t : RegionWangTiling Θ S R sharpΘ sharpS) : SimpleGraph R where
  Adj p q :=
    (q.1 = (p.1.1 + 1, p.1.2) ∧ (t.tile p).right ≠ sharpΘ) ∨
    (p.1 = (q.1.1 + 1, q.1.2) ∧ (t.tile q).right ≠ sharpΘ) ∨
    (q.1 = (p.1.1, p.1.2 + 1) ∧ (t.tile p).top ≠ sharpS) ∨
    (p.1 = (q.1.1, q.1.2 + 1) ∧ (t.tile q).top ≠ sharpS)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> tauto⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      [have := congrArg Prod.fst h; have := congrArg Prod.fst h;
       have := congrArg Prod.snd h; have := congrArg Prod.snd h] <;> dsimp at this <;> omega⟩

@[simp, grind =] lemma glueGraph_adj {t : RegionWangTiling Θ S R sharpΘ sharpS} {p q : R} :
    (glueGraph t).Adj p q ↔
      (q.1 = (p.1.1 + 1, p.1.2) ∧ (t.tile p).right ≠ sharpΘ) ∨
      (p.1 = (q.1.1 + 1, q.1.2) ∧ (t.tile q).right ≠ sharpΘ) ∨
      (q.1 = (p.1.1, p.1.2 + 1) ∧ (t.tile p).top ≠ sharpS) ∨
      (p.1 = (q.1.1, q.1.2 + 1) ∧ (t.tile q).top ≠ sharpS) := by rfl

/-- Characterization of `glueGraph` adjacency solely via the four edges of `t.tile p`. -/
lemma glueGraph_adj_iff_tile {t : RegionWangTiling Θ S R sharpΘ sharpS} {p q : R} :
    (glueGraph t).Adj p q ↔
      (q.1 = (p.1.1 + 1, p.1.2) ∧ (t.tile p).right ≠ sharpΘ) ∨
      (q.1 = (p.1.1 - 1, p.1.2) ∧ (t.tile p).left ≠ sharpΘ) ∨
      (q.1 = (p.1.1, p.1.2 + 1) ∧ (t.tile p).top ≠ sharpS) ∨
      (q.1 = (p.1.1, p.1.2 - 1) ∧ (t.tile p).bottom ≠ sharpS) := by
  rw [glueGraph_adj]
  have hL : p.1 = (q.1.1 + 1, q.1.2) ↔ q.1 = (p.1.1 - 1, p.1.2) := by simp [Prod.ext_iff]; omega
  have hB : p.1 = (q.1.1, q.1.2 + 1) ↔ q.1 = (p.1.1, p.1.2 - 1) := by simp [Prod.ext_iff]; omega
  exact or_congr Iff.rfl (or_congr ⟨fun ⟨h, hne⟩ ↦ ⟨hL.mp h, t.match_right q p h ▸ hne⟩,
      fun ⟨h, hne⟩ ↦ ⟨hL.mpr h, (t.match_right q p (hL.mpr h)).symm ▸ hne⟩⟩
    (or_congr Iff.rfl ⟨fun ⟨h, hne⟩ ↦ ⟨hB.mp h, t.match_top q p h ▸ hne⟩,
      fun ⟨h, hne⟩ ↦ ⟨hB.mpr h, (t.match_top q p (hB.mpr h)).symm ▸ hne⟩⟩))

/-- Every bond in `glueGraph t` is a unit-step lattice adjacency in `polyominoGraph R`. -/
lemma glueGraph_le_polyominoGraph (t : RegionWangTiling Θ S R sharpΘ sharpS) :
    glueGraph t ≤ polyominoGraph R := fun _ _ h ↦ by
  rw [polyominoGraph_adj, gridGraphZ2_adj]
  rcases glueGraph_adj.mp h with ⟨hq, _⟩ | ⟨hp, _⟩ | ⟨hq, _⟩ | ⟨hp, _⟩ <;>
    [rw [hq]; rw [hp]; rw [hq]; rw [hp]] <;> dsimp <;> omega

private noncomputable def compFinset (t : RegionWangTiling Θ S R sharpΘ sharpS)
    (C : (glueGraph t).ConnectedComponent) : Finset (ℤ × ℤ) := by
  classical
  exact (Finset.univ.filter fun u : R ↦ (glueGraph t).connectedComponentMk u = C).map
    (Function.Embedding.subtype (· ∈ R))

private lemma mem_compFinset {t : RegionWangTiling Θ S R sharpΘ sharpS}
    {C : (glueGraph t).ConnectedComponent} {x : ℤ × ℤ} :
    x ∈ compFinset t C ↔ ∃ hx : x ∈ R, (glueGraph t).connectedComponentMk ⟨x, hx⟩ = C := by
  classical
  simp only [compFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨_, ha, hC, hax⟩ ↦ hax ▸ ⟨ha, hC⟩, fun ⟨hx, hC⟩ ↦ ⟨x, hx, hC, rfl⟩⟩

/-- Partition of `R` into the vertex sets of the connected components of `glueGraph t`. -/
noncomputable def wangTilingFinpartition (t : RegionWangTiling Θ S R sharpΘ sharpS) :
    Finpartition R :=
  Finpartition.ofExistsUnique
    (Finset.univ.image fun u : R ↦ compFinset t ((glueGraph t).connectedComponentMk u))
    (fun _ hP _ hx ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hP; exact (mem_compFinset.mp hx).1)
    (fun a ha ↦ ⟨compFinset t ((glueGraph t).connectedComponentMk ⟨a, ha⟩),
      ⟨Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩, mem_compFinset.mpr ⟨ha, rfl⟩⟩,
      fun _ ⟨hP, haP⟩ ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hP; rw [(mem_compFinset.mp haP).2]⟩)
    (fun hemp ↦ by
      obtain ⟨u, _, h0⟩ := Finset.mem_image.mp hemp
      exact Finset.notMem_empty u.1 (h0 ▸ mem_compFinset.mpr ⟨u.2, rfl⟩))

lemma mem_parts_wangTilingFinpartition {t : RegionWangTiling Θ S R sharpΘ sharpS} :
    P ∈ (wangTilingFinpartition t).parts ↔ ∃ C : (glueGraph t).ConnectedComponent,
      ∀ x, x ∈ P ↔ ∃ hx : x ∈ R, (glueGraph t).connectedComponentMk ⟨x, hx⟩ = C := by
  change P ∈ Finset.univ.image (fun u : R ↦ compFinset t ((glueGraph t).connectedComponentMk u)) ↔ _
  rw [Finset.mem_image]
  exact ⟨fun ⟨u, _, h⟩ ↦ ⟨(glueGraph t).connectedComponentMk u, fun _ ↦ h ▸ mem_compFinset⟩,
    fun ⟨C, hC⟩ ↦ let ⟨u, hu⟩ := C.exists_rep
      ⟨u, Finset.mem_univ u, Finset.ext fun x ↦ mem_compFinset.trans (hu ▸ hC x).symm⟩⟩

private lemma mem_part_iff_reachable {t : RegionWangTiling Θ S R sharpΘ sharpS}
    (hP : P ∈ (wangTilingFinpartition t).parts) {u w : R} (hu : u.1 ∈ P) :
    w.1 ∈ P ↔ (glueGraph t).Reachable u w := by
  obtain ⟨C, hC⟩ := mem_parts_wangTilingFinpartition.mp hP; obtain ⟨_, rfl⟩ := (hC u.1).mp hu
  rw [hC w.1]; exact ⟨fun ⟨_, h⟩ ↦ SimpleGraph.ConnectedComponent.eq.mp h.symm,
    fun hr ↦ ⟨w.2, SimpleGraph.ConnectedComponent.eq.mpr hr.symm⟩⟩

/-- Restricting a region Wang tiling `t` on `R` to a `glueGraph`-closed subset `P ⊆ R`. -/
def restrictClosedWangTiling (t : RegionWangTiling Θ S R sharpΘ sharpS) (hsub : P ⊆ R)
    (hclosed : ∀ (u : P) (w : R), (glueGraph t).Adj ⟨u.1, hsub u.2⟩ w → w.1 ∈ P) :
    RegionWangTiling Θ S P sharpΘ sharpS where
  tile u := t.tile ⟨u.1, hsub u.2⟩
  match_right p q hq := t.match_right ⟨p.1, hsub p.2⟩ ⟨q.1, hsub q.2⟩ hq
  match_top p q hq := t.match_top ⟨p.1, hsub p.2⟩ ⟨q.1, hsub q.2⟩ hq
  bdry_left p hp := if hR : _ ∈ R then by_contradiction fun hn ↦
    hp (hclosed p ⟨_, hR⟩ (glueGraph_adj_iff_tile.mpr (Or.inr (Or.inl ⟨rfl, hn⟩))))
    else t.bdry_left ⟨p.1, hsub p.2⟩ hR
  bdry_right p hp := if hR : _ ∈ R then by_contradiction fun hn ↦
    hp (hclosed p ⟨_, hR⟩ (glueGraph_adj_iff_tile.mpr (Or.inl ⟨rfl, hn⟩)))
    else t.bdry_right ⟨p.1, hsub p.2⟩ hR
  bdry_top p hp := if hR : _ ∈ R then by_contradiction fun hn ↦
    hp (hclosed p ⟨_, hR⟩ (glueGraph_adj_iff_tile.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, hn⟩)))))
    else t.bdry_top ⟨p.1, hsub p.2⟩ hR
  bdry_bottom p hp := if hR : _ ∈ R then by_contradiction fun hn ↦
    hp (hclosed p ⟨_, hR⟩ (glueGraph_adj_iff_tile.mpr (Or.inr (Or.inr (Or.inr ⟨rfl, hn⟩)))))
    else t.bdry_bottom ⟨p.1, hsub p.2⟩ hR

/-- Restricting a region Wang tiling `t` to a part `P ∈ (wangTilingFinpartition t).parts`. -/
def restrictWangTilingPart (t : RegionWangTiling Θ S R sharpΘ sharpS)
    (hP : P ∈ (wangTilingFinpartition t).parts) : RegionWangTiling Θ S P sharpΘ sharpS :=
  restrictClosedWangTiling t ((wangTilingFinpartition t).le hP) fun u _ hadj ↦
    (mem_part_iff_reachable hP u.2).mpr hadj.reachable
@[simp, grind =] lemma restrictWangTilingPart_tile (t : RegionWangTiling Θ S R sharpΘ sharpS)
    (hP : P ∈ (wangTilingFinpartition t).parts) (u : P) :
    (restrictWangTilingPart t hP).tile u =
      t.tile ⟨u.1, (wangTilingFinpartition t).le hP u.2⟩ := by rfl

/-- The bond graph `glueGraph` of `restrictWangTilingPart t hP` is connected. -/
theorem connected_glueGraph_restrictWangTilingPart (t : RegionWangTiling Θ S R sharpΘ sharpS)
    (hP : P ∈ (wangTilingFinpartition t).parts) :
    (glueGraph (restrictWangTilingPart t hP)).Connected := by
  have hsub := (wangTilingFinpartition t).le hP
  obtain ⟨x₀, hx₀⟩ := (wangTilingFinpartition t).nonempty_of_mem_parts hP
  rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨⟨x₀, hx₀⟩, fun b ↦ ?_⟩
  obtain ⟨w⟩ := (mem_part_iff_reachable hP (u := ⟨x₀, hsub hx₀⟩) (w := ⟨b.1, hsub b.2⟩) hx₀).mp b.2
  have hwalk : ∀ {x y : R} (_ : (glueGraph t).Walk x y) (hx : x.1 ∈ P) (hy : y.1 ∈ P),
      (glueGraph (restrictWangTilingPart t hP)).Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
    intro x y p; induction p with
    | nil => intro _ _; exact SimpleGraph.Reachable.refl _
    | @cons x z _ hxz _ ih =>
      intro hx hy; have hz : z.1 ∈ P := (mem_part_iff_reachable hP hx).mpr hxz.reachable
      exact (show (glueGraph (restrictWangTilingPart t hP)).Adj ⟨x.1, hx⟩ ⟨z.1, hz⟩ from hxz)
        |>.reachable.trans (ih hz hy)
  exact hwalk w hx₀ b.2

/-- Every connected-component part `P ∈ (wangTilingFinpartition t).parts` is a polyomino. -/
theorem isPolyomino_of_mem_wangTilingFinpartition (t : RegionWangTiling Θ S R sharpΘ sharpS)
    (hP : P ∈ (wangTilingFinpartition t).parts) : IsPolyomino P :=
  ⟨(wangTilingFinpartition t).nonempty_of_mem_parts hP,
    (connected_glueGraph_restrictWangTilingPart t hP).mono (glueGraph_le_polyominoGraph _)⟩

end GlueGraph

/-! ### Irreducible Wang Tilings, Gluing Bijection, and Wang Decompositions -/

section IrreducibleAndDecomp

/-- An irreducible Wang tiling on a nonempty finite cell set `P`. -/
abbrev IrreducibleWangTiling (Θ S : Type*) (P : Finset (ℤ × ℤ)) (sharpΘ : Θ) (sharpS : S) :
    Type _ :=
  { t : RegionWangTiling Θ S P sharpΘ sharpS // P.Nonempty ∧ (glueGraph t).Connected }

variable {Θ S K : Type*} {R P : Finset (ℤ × ℤ)} {sharpΘ : Θ} {sharpS : S}

noncomputable instance instFintypeIrreducibleWangTiling [Fintype Θ] [Fintype S] :
    Fintype (IrreducibleWangTiling Θ S P sharpΘ sharpS) := by classical exact Subtype.fintype _

lemma IrreducibleWangTiling.isPolyomino (t : IrreducibleWangTiling Θ S P sharpΘ sharpS) :
    IsPolyomino P := ⟨t.2.1, t.2.2.mono (glueGraph_le_polyominoGraph t.1)⟩

/-- Multiplicative `K`-weight of an irreducible Wang tiling. -/
def IrreducibleWangTiling.weight [CommSemiring K]
    (t : IrreducibleWangTiling Θ S P sharpΘ sharpS) (T : WangTileSet Θ S K) : K := t.1.weight T
lemma IrreducibleWangTiling.weight_def [CommSemiring K]
    (t : IrreducibleWangTiling Θ S P sharpΘ sharpS) :
    t.weight = fun (T : WangTileSet Θ S K) ↦ t.1.weight T := by rfl
@[simp, grind =] lemma IrreducibleWangTiling.weight_apply [CommSemiring K]
    (t : IrreducibleWangTiling Θ S P sharpΘ sharpS) (T : WangTileSet Θ S K) :
    t.weight T = t.1.weight T := by rfl

/-- Total `K`-weighted sum over all irreducible Wang tilings of `P`. -/
noncomputable def irreducibleWangSum [Fintype Θ] [Fintype S] [CommSemiring K]
    (P : Finset (ℤ × ℤ)) (sharpΘ : Θ) (sharpS : S) (T : WangTileSet Θ S K) : K :=
  ∑ t : IrreducibleWangTiling Θ S P sharpΘ sharpS, t.1.weight T
lemma irreducibleWangSum_def [Fintype Θ] [Fintype S] [CommSemiring K]
    (P : Finset (ℤ × ℤ)) (sharpΘ : Θ) (sharpS : S) (T : WangTileSet Θ S K) :
    irreducibleWangSum P sharpΘ sharpS T =
      ∑ t : IrreducibleWangTiling Θ S P sharpΘ sharpS, t.1.weight T := by rfl

/-- If every cell of a nonempty `S₀ ⊆ P` has all `glueGraph` neighbors in `S₀`, then `P = S₀`. -/
lemma eq_of_closed_glueGraph {S₀ : Finset (ℤ × ℤ)}
    (t : IrreducibleWangTiling Θ S P sharpΘ sharpS) (hsub : S₀ ⊆ P) (hne : S₀.Nonempty)
    (hclosed : ∀ (u w : P), u.1 ∈ S₀ → (glueGraph t.1).Adj u w → w.1 ∈ S₀) : P = S₀ := by
  refine Finset.Subset.antisymm (fun x hx ↦ ?_) hsub
  obtain ⟨s₀, hs₀⟩ := hne; obtain ⟨p⟩ := t.2.2 ⟨s₀, hsub hs₀⟩ ⟨x, hx⟩
  have hwalk : ∀ {a b : P} (_ : (glueGraph t.1).Walk a b), a.1 ∈ S₀ → b.1 ∈ S₀ := by
    intro a b q; induction q with
    | nil => exact id
    | @cons a c _ hac _ ih => exact fun ha ↦ ih (hclosed a c ha hac)
  exact hwalk p hs₀

private def pullTranslate {Q : Finset (ℤ × ℤ)} (v : ℤ × ℤ) (hPQ : ∀ x, x + v ∈ Q ↔ x ∈ P)
    (t : RegionWangTiling Θ S Q sharpΘ sharpS) : RegionWangTiling Θ S P sharpΘ sharpS where
  tile u := t.tile ⟨u.1 + v, (hPQ u.1).mpr u.2⟩
  match_right _ _ hq := t.match_right _ _ (by simp [hq, Prod.ext_iff]; omega)
  match_top _ _ hq := t.match_top _ _ (by simp [hq, Prod.ext_iff]; omega)
  bdry_left _ hp := t.bdry_left _ fun hm ↦
    hp ((hPQ _).mp (by convert hm using 1; ext <;> simp; omega))
  bdry_right _ hp := t.bdry_right _ fun hm ↦
    hp ((hPQ _).mp (by convert hm using 1; ext <;> simp; omega))
  bdry_top _ hp := t.bdry_top _ fun hm ↦
    hp ((hPQ _).mp (by convert hm using 1; ext <;> simp; omega))
  bdry_bottom _ hp := t.bdry_bottom _ fun hm ↦
    hp ((hPQ _).mp (by convert hm using 1; ext <;> simp; omega))

/-- Membership under lattice translation `translateEquiv v`. -/
lemma mem_map_translate_iff {v x : ℤ × ℤ} :
    x + v ∈ P.map (translateEquiv v).toEmbedding ↔ x ∈ P := by
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, translateEquiv_apply]
  exact ⟨fun ⟨u, hu, huv⟩ ↦ add_right_cancel huv ▸ hu, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- Translating a finite lattice set by `(0, 0)` is the identity. -/
@[simp, grind =] lemma map_translate_zero (P : Finset (ℤ × ℤ)) :
    P.map (translateEquiv (0, 0)).toEmbedding = P := by
  have hz : (0, 0) = (0 : ℤ × ℤ) := rfl
  ext w; simp [hz]

/-- Any translate `P.map (translateEquiv v).toEmbedding = Q` is rotationally congruent to `P`. -/
lemma rotCongruent_of_map_translate {P Q : Finset (ℤ × ℤ)} {v : ℤ × ℤ}
    (h : P.map (translateEquiv v).toEmbedding = Q) : RotCongruent P Q :=
  ⟨0, v, by
    rw [← h]; ext w
    simp only [mem_rotTranslate, rotK_zero, Finset.mem_map, Equiv.toEmbedding_apply,
      translateEquiv_apply]⟩

private def translateCellEquiv (v : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    P ≃ (P.map (translateEquiv v).toEmbedding) where
  toFun u := ⟨u.1 + v, mem_map_translate_iff.mpr u.2⟩
  invFun w := ⟨w.1 - v, (mem_map_translate_iff (v := v)).mp ((sub_add_cancel w.1 v).symm ▸ w.2)⟩
  left_inv u := Subtype.ext (add_sub_cancel_right u.1 v)
  right_inv w := Subtype.ext (sub_add_cancel w.1 v)

/-- Translation bijection on `RegionWangTiling` along `v : ℤ × ℤ`. -/
def regionWangTilingTranslateEquiv (v : ℤ × ℤ) (P : Finset (ℤ × ℤ)) (sharpΘ : Θ) (sharpS : S) :
    RegionWangTiling Θ S (P.map (translateEquiv v).toEmbedding) sharpΘ sharpS ≃
      RegionWangTiling Θ S P sharpΘ sharpS where
  toFun := pullTranslate v fun _ ↦ mem_map_translate_iff
  invFun := pullTranslate (-v) fun x ↦ by
    have h := (mem_map_translate_iff (P := P) (v := v) (x := x + -v)).symm
    rwa [neg_add_cancel_right] at h
  left_inv t := RegionWangTiling.ext <| funext fun w ↦
    congrArg t.tile (Subtype.ext (by change w.1 + -v + v = w.1; abel))
  right_inv t := RegionWangTiling.ext <| funext fun u ↦
    congrArg t.tile (Subtype.ext (by change u.1 + v + -v = u.1; abel))

private def glueGraphTranslateIso (v : ℤ × ℤ) (P : Finset (ℤ × ℤ))
    (t : RegionWangTiling Θ S (P.map (translateEquiv v).toEmbedding) sharpΘ sharpS) :
    glueGraph (regionWangTilingTranslateEquiv v P sharpΘ sharpS t) ≃g glueGraph t where
  toEquiv := translateCellEquiv v P
  map_rel_iff' := by
    simp only [glueGraph_adj, regionWangTilingTranslateEquiv, pullTranslate, Equiv.coe_fn_mk,
      translateCellEquiv, Prod.ext_iff]; dsimp
    exact or_congr (and_congr (by omega) Iff.rfl) (or_congr (and_congr (by omega) Iff.rfl)
      (or_congr (and_congr (by omega) Iff.rfl) (and_congr (by omega) Iff.rfl)))

/-- Translation bijection on `IrreducibleWangTiling` along `v : ℤ × ℤ`. -/
def irreducibleWangTilingTranslateEquiv (v : ℤ × ℤ) (P : Finset (ℤ × ℤ))
    (sharpΘ : Θ) (sharpS : S) :
    IrreducibleWangTiling Θ S (P.map (translateEquiv v).toEmbedding) sharpΘ sharpS ≃
      IrreducibleWangTiling Θ S P sharpΘ sharpS where
  toFun t := ⟨regionWangTilingTranslateEquiv v P sharpΘ sharpS t.1, Finset.map_nonempty.mp t.2.1,
    (glueGraphTranslateIso v P t.1).connected_iff.mpr t.2.2⟩
  invFun t := ⟨(regionWangTilingTranslateEquiv v P sharpΘ sharpS).symm t.1, t.2.1.map, by
    have h := (glueGraphTranslateIso v P
      ((regionWangTilingTranslateEquiv v P sharpΘ sharpS).symm t.1)).connected_iff
    rw [Equiv.apply_symm_apply] at h; exact h.mp t.2.2⟩
  left_inv t := Subtype.ext (Equiv.symm_apply_apply _ t.1)
  right_inv t := Subtype.ext (Equiv.apply_symm_apply _ t.1)

@[simp] lemma irreducibleWangTilingTranslateEquiv_tile (v : ℤ × ℤ) (P : Finset (ℤ × ℤ))
    (sharpΘ : Θ) (sharpS : S)
    (t : IrreducibleWangTiling Θ S (P.map (translateEquiv v).toEmbedding) sharpΘ sharpS) (u : P) :
    ((irreducibleWangTilingTranslateEquiv v P sharpΘ sharpS t).1).tile u =
      t.1.tile ⟨u.1 + v, mem_map_translate_iff.mpr u.2⟩ := by rfl

@[simp] lemma irreducibleWangTilingTranslateEquiv_symm_tile (v : ℤ × ℤ) (P : Finset (ℤ × ℤ))
    (sharpΘ : Θ) (sharpS : S) (t : IrreducibleWangTiling Θ S P sharpΘ sharpS)
    (u : P.map (translateEquiv v).toEmbedding) :
    (((irreducibleWangTilingTranslateEquiv v P sharpΘ sharpS).symm t).1).tile u =
      t.1.tile ⟨u.1 + -v, (mem_map_translate_iff (v := v)).mp
        (by simpa [neg_add_cancel_right] using u.2)⟩ := by rfl

/-- Translation invariance of `irreducibleWangSum`. -/
@[simp, grind =] theorem irreducibleWangSum_translate [Fintype Θ] [Fintype S] [CommSemiring K]
    (v : ℤ × ℤ) (P : Finset (ℤ × ℤ)) (sharpΘ : Θ) (sharpS : S) (T : WangTileSet Θ S K) :
    irreducibleWangSum (P.map (translateEquiv v).toEmbedding) sharpΘ sharpS T =
      irreducibleWangSum P sharpΘ sharpS T := by
  rw [irreducibleWangSum_def, irreducibleWangSum_def,
    ← (irreducibleWangTilingTranslateEquiv v P sharpΘ sharpS).sum_comp]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [RegionWangTiling.weight_def, RegionWangTiling.weight_def,
    ← (translateCellEquiv v P).prod_comp]; rfl

/-- Normalization invariance of `irreducibleWangSum`. -/
@[simp, grind =] theorem irreducibleWangSum_normalizePoly [Fintype Θ] [Fintype S] [CommSemiring K]
    (P : Finset (ℤ × ℤ)) (sharpΘ : Θ) (sharpS : S) (T : WangTileSet Θ S K) :
    irreducibleWangSum (normalizePoly P) sharpΘ sharpS T =
      irreducibleWangSum P sharpΘ sharpS T := by
  by_cases hP : P.Nonempty
  · simp only [normalizePoly_def, hP, ↓reduceDIte, irreducibleWangSum_translate]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hP, normalizePoly_empty]

/-- The unique irreducible Wang tiling on `{u}`, assigning `⟨sharpΘ, sharpS, sharpS, sharpΘ⟩`. -/
def singletonIrreducibleWangTiling (sharpΘ : Θ) (sharpS : S) (u : ℤ × ℤ) :
    IrreducibleWangTiling Θ S {u} sharpΘ sharpS :=
  let t0 : RegionWangTiling Θ S {u} sharpΘ sharpS :=
    { tile := fun _ ↦ ⟨sharpΘ, sharpS, sharpS, sharpΘ⟩
      match_right := fun _ _ _ ↦ rfl, match_top := fun _ _ _ ↦ rfl
      bdry_left := fun _ _ ↦ rfl, bdry_right := fun _ _ ↦ rfl
      bdry_top := fun _ _ ↦ rfl, bdry_bottom := fun _ _ ↦ rfl }
  ⟨t0, Finset.singleton_nonempty u, (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    ⟨⟨u, Finset.mem_singleton_self u⟩, fun b ↦
      (Subtype.ext (Finset.mem_singleton.mp b.2) : b = ⟨u, Finset.mem_singleton_self u⟩) ▸
        SimpleGraph.Reachable.refl _⟩⟩

/-- Every singleton `{u}` has a unique `IrreducibleWangTiling`. -/
instance instUniqueIrreducibleWangTilingSingleton (sharpΘ : Θ) (sharpS : S) (u : ℤ × ℤ) :
    Unique (IrreducibleWangTiling Θ S {u} sharpΘ sharpS) where
  default := singletonIrreducibleWangTiling sharpΘ sharpS u
  uniq t := Subtype.ext <| RegionWangTiling.ext <| funext fun p ↦ by
    have hp : p.1 = u := Finset.mem_singleton.mp p.2
    ext <;> [exact t.1.bdry_left p (by simp [hp, Prod.ext_iff]);
      exact t.1.bdry_top p (by simp [hp, Prod.ext_iff]);
      exact t.1.bdry_bottom p (by simp [hp, Prod.ext_iff]);
      exact t.1.bdry_right p (by simp [hp, Prod.ext_iff])]

/-- On `{u}`, `irreducibleWangSum` equals the weight of `⟨sharpΘ, sharpS, sharpS, sharpΘ⟩`. -/
@[simp, grind =] theorem irreducibleWangSum_singleton [Fintype Θ] [Fintype S] [CommSemiring K]
    (u : ℤ × ℤ) (sharpΘ : Θ) (sharpS : S) (T : WangTileSet Θ S K) :
    irreducibleWangSum {u} sharpΘ sharpS T = T ⟨sharpΘ, sharpS, sharpS, sharpΘ⟩ := by
  rw [irreducibleWangSum_def, Fintype.sum_unique, RegionWangTiling.weight_def]
  have huniq : Unique ({u} : Finset (ℤ × ℤ)) :=
    ⟨⟨⟨u, Finset.mem_singleton_self u⟩⟩, fun p ↦ Subtype.ext (Finset.mem_singleton.mp p.2)⟩
  rw [Finset.univ_unique (α := ({u} : Finset (ℤ × ℤ))), Finset.prod_singleton]; rfl

/-- In any irreducible Wang tiling on `P` with `2 ≤ P.card`, no cell carries
`⟨sharpΘ, sharpS, sharpS, sharpΘ⟩`. -/
theorem IrreducibleWangTiling.tile_ne_sharp_of_two_le_card
    (t : IrreducibleWangTiling Θ S P sharpΘ sharpS) (hcard : 2 ≤ P.card) (u : P) :
    t.1.tile u ≠ ⟨sharpΘ, sharpS, sharpS, sharpΘ⟩ := by
  intro hu; have h1lt : 1 < Fintype.card P := by rw [Fintype.card_coe]; omega
  obtain ⟨v, hvu⟩ := Fintype.exists_ne_of_one_lt_card h1lt u
  have heq : P = {u.1} := eq_of_closed_glueGraph t (Finset.singleton_subset_iff.mpr u.2)
    (Finset.singleton_nonempty u.1) fun a _ ha hadj ↦ by
      have hau : a = u := Subtype.ext (Finset.mem_singleton.mp ha); subst hau
      rcases glueGraph_adj_iff_tile.mp hadj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
        exact False.elim (h (by simp [hu]))
  exact hvu (Subtype.ext (Finset.mem_singleton.mp (heq ▸ v.2)))

private lemma part_tile_congr {π : Finpartition R}
    (f : (P : π.parts) → IrreducibleWangTiling Θ S P.1 sharpΘ sharpS)
    {P Q : π.parts} (hPQ : P.1 = Q.1) (u : P.1) (v : Q.1) (huv : u.1 = v.1) :
    (f P).1.tile u = (f Q).1.tile v := by
  have hsub : P = Q := Subtype.ext hPQ; subst hsub; congr 1; exact Subtype.ext huv

private def glueIrreducible (π : Finpartition R)
    (f : (P : π.parts) → IrreducibleWangTiling Θ S P.1 sharpΘ sharpS) :
    RegionWangTiling Θ S R sharpΘ sharpS where
  tile p := (f ⟨π.part p.1, π.part_mem.mpr p.2⟩).1.tile ⟨p.1, π.mem_part p.2⟩
  match_right p q hq := by
    let P : π.parts := ⟨π.part p.1, π.part_mem.mpr p.2⟩
    let Q : π.parts := ⟨π.part q.1, π.part_mem.mpr q.2⟩
    by_cases hPQ : P.1 = Q.1
    · rw [part_tile_congr f (P := Q) (Q := P) hPQ.symm _ ⟨q.1, hPQ ▸ π.mem_part q.2⟩ rfl]
      exact (f P).1.match_right _ _ hq
    · rw [(f P).1.bdry_right _ fun hm ↦ hPQ (π.part_eq_of_mem P.2 (hq ▸ hm)).symm,
        (f Q).1.bdry_left _ fun hm ↦ hPQ (π.part_eq_of_mem Q.2
          ((show p.1 = (q.1.1 - 1, q.1.2) by rw [hq]; ext <;> [omega; rfl]) ▸ hm))]
  match_top p q hq := by
    let P : π.parts := ⟨π.part p.1, π.part_mem.mpr p.2⟩
    let Q : π.parts := ⟨π.part q.1, π.part_mem.mpr q.2⟩
    by_cases hPQ : P.1 = Q.1
    · rw [part_tile_congr f (P := Q) (Q := P) hPQ.symm _ ⟨q.1, hPQ ▸ π.mem_part q.2⟩ rfl]
      exact (f P).1.match_top _ _ hq
    · rw [(f P).1.bdry_top _ fun hm ↦ hPQ (π.part_eq_of_mem P.2 (hq ▸ hm)).symm,
        (f Q).1.bdry_bottom _ fun hm ↦ hPQ (π.part_eq_of_mem Q.2
          ((show p.1 = (q.1.1, q.1.2 - 1) by rw [hq]; ext <;> [rfl; omega]) ▸ hm))]
  bdry_left p hp := (f _).1.bdry_left _ fun hm ↦ hp (π.part_subset p.1 hm)
  bdry_right p hp := (f _).1.bdry_right _ fun hm ↦ hp (π.part_subset p.1 hm)
  bdry_top p hp := (f _).1.bdry_top _ fun hm ↦ hp (π.part_subset p.1 hm)
  bdry_bottom p hp := (f _).1.bdry_bottom _ fun hm ↦ hp (π.part_subset p.1 hm)

private lemma glueIrreducible_tile_of_mem (π : Finpartition R)
    (f : (P : π.parts) → IrreducibleWangTiling Θ S P.1 sharpΘ sharpS) (P : π.parts) (u : P.1) :
    (glueIrreducible π f).tile ⟨u.1, π.le P.2 u.2⟩ = (f P).1.tile u :=
  part_tile_congr f (P := ⟨π.part u.1, π.part_mem.mpr (π.le P.2 u.2)⟩) (Q := P)
    (π.part_eq_of_mem P.2 u.2) ⟨u.1, π.mem_part (π.le P.2 u.2)⟩ u rfl

private lemma reachable_glueIrreducible_iff (π : Finpartition R)
    (f : (P : π.parts) → IrreducibleWangTiling Θ S P.1 sharpΘ sharpS) (u w : R) :
    (glueGraph (glueIrreducible π f)).Reachable u w ↔ π.part u.1 = π.part w.1 := by
  constructor
  · rintro ⟨p⟩; induction p with
    | nil => rfl
    | @cons a b _ hab _ ih =>
      refine Eq.trans ?_ ih; by_contra hne
      let A : π.parts := ⟨π.part a.1, π.part_mem.mpr a.2⟩
      have hnb : b.1 ∉ A.1 := fun hm ↦ hne (π.part_eq_of_mem A.2 hm).symm
      have ht : (glueIrreducible π f).tile a = (f A).1.tile ⟨a.1, π.mem_part a.2⟩ := rfl
      rcases glueGraph_adj_iff_tile.mp hab with ⟨h, hn⟩ | ⟨h, hn⟩ | ⟨h, hn⟩ | ⟨h, hn⟩
      · exact hn (ht ▸ (f A).1.bdry_right _ (h ▸ hnb))
      · exact hn (ht ▸ (f A).1.bdry_left _ (h ▸ hnb))
      · exact hn (ht ▸ (f A).1.bdry_top _ (h ▸ hnb))
      · exact hn (ht ▸ (f A).1.bdry_bottom _ (h ▸ hnb))
  · intro hpart; let P : π.parts := ⟨π.part u.1, π.part_mem.mpr u.2⟩
    have hwP : w.1 ∈ P.1 := by change w.1 ∈ π.part u.1; rw [hpart]; exact π.mem_part w.2
    obtain ⟨p⟩ := (f P).2.2 ⟨u.1, π.mem_part u.2⟩ ⟨w.1, hwP⟩
    have hlift : ∀ {a b : P.1}, (glueGraph (f P).1).Walk a b →
        (glueGraph (glueIrreducible π f)).Reachable ⟨a.1, π.le P.2 a.2⟩ ⟨b.1, π.le P.2 b.2⟩ := by
      intro a b q; induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a c _ hac _ ih =>
        have hadj : (glueGraph (glueIrreducible π f)).Adj
            ⟨a.1, π.le P.2 a.2⟩ ⟨c.1, π.le P.2 c.2⟩ := by
          rw [glueGraph_adj_iff_tile, glueIrreducible_tile_of_mem π f P a]
          exact glueGraph_adj_iff_tile.mp hac
        exact hadj.reachable.trans ih
    exact hlift p

/-- Canonical bijection between valid Wang tilings of `R` and pairs `(π, f)` of a partition
`π : Finpartition R` with an `IrreducibleWangTiling` on each part of `π`. -/
noncomputable def regionWangTilingEquivFinpartition (R : Finset (ℤ × ℤ))
    (sharpΘ : Θ) (sharpS : S) :
    RegionWangTiling Θ S R sharpΘ sharpS ≃
      Σ (π : Finpartition R), ((P : π.parts) → IrreducibleWangTiling Θ S P.1 sharpΘ sharpS) where
  toFun t := ⟨wangTilingFinpartition t, fun P ↦
    ⟨restrictWangTilingPart t P.2, (wangTilingFinpartition t).nonempty_of_mem_parts P.2,
     connected_glueGraph_restrictWangTilingPart t P.2⟩⟩
  invFun s := glueIrreducible s.1 s.2
  left_inv _ := RegionWangTiling.ext <| funext fun _ ↦ rfl
  right_inv := fun ⟨π, f⟩ ↦ by
    have hcomp : ∀ u : R, ∀ x : ℤ × ℤ,
        (∃ hx : x ∈ R, (glueGraph (glueIrreducible π f)).connectedComponentMk ⟨x, hx⟩ =
          (glueGraph (glueIrreducible π f)).connectedComponentMk u) ↔ x ∈ π.part u.1 := fun u x ↦
      ⟨fun ⟨hx, hmk⟩ ↦ (reachable_glueIrreducible_iff π f u ⟨x, hx⟩).mp
          (SimpleGraph.ConnectedComponent.eq.mp hmk.symm) ▸ π.mem_part hx,
       fun hx ↦ ⟨π.part_subset u.1 hx, SimpleGraph.ConnectedComponent.eq.mpr
        ((reachable_glueIrreducible_iff π f u ⟨x, π.part_subset u.1 hx⟩).mpr
          (π.part_eq_of_mem (π.part_mem.mpr u.2) hx).symm).symm⟩⟩
    have hπ : wangTilingFinpartition (glueIrreducible π f) = π := by
      ext P; rw [mem_parts_wangTilingFinpartition]; constructor
      · rintro ⟨C, hC⟩; obtain ⟨u, rfl⟩ := C.exists_rep
        exact (Finset.ext fun x ↦ (hC x).trans (hcomp u x)) ▸ π.part_mem.mpr u.2
      · intro hP; obtain ⟨x, hxP⟩ := π.nonempty_of_mem_parts hP
        exact ⟨(glueGraph (glueIrreducible π f)).connectedComponentMk ⟨x, π.le hP hxP⟩,
          fun y ↦ (π.part_eq_of_mem hP hxP) ▸ (hcomp ⟨x, π.le hP hxP⟩ y).symm⟩
    have haux : ∀ (t : RegionWangTiling Θ S R sharpΘ sharpS), wangTilingFinpartition t = π →
        (∀ (P : π.parts) (u : P.1), t.tile ⟨u.1, π.le P.2 u.2⟩ = (f P).1.tile u) →
        (⟨wangTilingFinpartition t, fun P ↦
          ⟨restrictWangTilingPart t P.2, (wangTilingFinpartition t).nonempty_of_mem_parts P.2,
           connected_glueGraph_restrictWangTilingPart t P.2⟩⟩ :
          Σ (π₀ : Finpartition R),
            ((P : π₀.parts) → IrreducibleWangTiling Θ S P.1 sharpΘ sharpS)) = ⟨π, f⟩ := by
      intro t ht htile; subst ht; congr 1; funext P
      exact Subtype.ext (RegionWangTiling.ext (funext fun u ↦ htile P u))
    exact haux (glueIrreducible π f) hπ (glueIrreducible_tile_of_mem π f)

/-- Partition-product expansion of `regionWangSum` over `π : Finpartition R`. -/
theorem regionWangSum_eq_sum_finpartition_prod [Fintype Θ] [Fintype S] [CommSemiring K]
    (R : Finset (ℤ × ℤ)) (sharpΘ : Θ) (sharpS : S) (T : WangTileSet Θ S K) :
    regionWangSum R sharpΘ sharpS T =
      ∑ π : Finpartition R, ∏ P : π.parts, irreducibleWangSum P.1 sharpΘ sharpS T := by
  classical
  rw [regionWangSum_def, ← (regionWangTilingEquivFinpartition R sharpΘ sharpS).symm.sum_comp,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hw : ∀ f : (P : π.parts) → IrreducibleWangTiling Θ S P.1 sharpΘ sharpS,
      ((regionWangTilingEquivFinpartition R sharpΘ sharpS).symm ⟨π, f⟩).weight T =
        ∏ P : π.parts, (f P).1.weight T := fun f ↦ by
    change (glueIrreducible π f).weight T = _
    let g : ℤ × ℤ → K := fun x ↦ if hx : x ∈ R then T ((glueIrreducible π f).tile ⟨x, hx⟩) else 1
    have hR : (glueIrreducible π f).weight T = ∏ x ∈ R, g x := by
      rw [RegionWangTiling.weight_def, ← Finset.prod_coe_sort R]
      exact Finset.prod_congr rfl fun p _ ↦ by simp [g, p.2]
    have hbi : ∏ x ∈ R, g x = ∏ P ∈ π.parts, ∏ x ∈ P, g x := by
      conv_lhs => rw [← π.biUnion_parts]
      exact Finset.prod_biUnion fun A hA B hB hne ↦ π.disjoint hA hB hne
    rw [hR, hbi, ← Finset.prod_coe_sort π.parts]; refine Finset.prod_congr rfl fun P _ ↦ ?_
    rw [RegionWangTiling.weight_def, ← Finset.prod_coe_sort P.1]
    exact Finset.prod_congr rfl fun u _ ↦ by
      simp only [g, π.le P.2 u.2, ↓reduceDIte]
      exact congrArg T (glueIrreducible_tile_of_mem π f P u)
  simp_rw [hw, irreducibleWangSum_def]
  have hps := Finset.prod_univ_sum (ι := π.parts)
    (fun P : π.parts ↦ (Finset.univ : Finset (IrreducibleWangTiling Θ S P.1 sharpΘ sharpS)))
    (fun P tP ↦ tP.1.weight T)
  rw [Fintype.piFinset_univ] at hps; exact hps.symm

/-- A `K`-Wang tile set `T` is a weighted (`K`-)Wang decomposition of `M`. -/
def IsWeightedWangDecomposition [Fintype Θ] [Fintype S] [CommSemiring K]
    (sharpΘ : Θ) (sharpS : S) (T : WangTileSet Θ S K) (M : Set (Finset (ℤ × ℤ))) : Prop :=
  ∀ P : Finset (ℤ × ℤ), P.Nonempty →
    irreducibleWangSum P sharpΘ sharpS T =
      by classical exact if (∃ Q ∈ M, RotCongruent Q P) then 1 else 0

@[simp, grind =] lemma isWeightedWangDecomposition_iff [Fintype Θ] [Fintype S] [CommSemiring K]
    {T : WangTileSet Θ S K} {M : Set (Finset (ℤ × ℤ))} :
    IsWeightedWangDecomposition sharpΘ sharpS T M ↔
      ∀ P : Finset (ℤ × ℤ), P.Nonempty →
        irreducibleWangSum P sharpΘ sharpS T =
          by classical exact if (∃ Q ∈ M, RotCongruent Q P) then 1 else 0 := by rfl

lemma IsWeightedWangDecomposition.irreducibleWangSum_eq_one [Fintype Θ] [Fintype S]
    [CommSemiring K] {T : WangTileSet Θ S K} {M : Set (Finset (ℤ × ℤ))}
    (h : IsWeightedWangDecomposition sharpΘ sharpS T M) (hP : P.Nonempty)
    (hM : ∃ Q ∈ M, RotCongruent Q P) : irreducibleWangSum P sharpΘ sharpS T = 1 := by
  have h1 := h P hP; simp only [hM, ↓reduceIte] at h1; exact h1

lemma IsWeightedWangDecomposition.irreducibleWangSum_eq_zero [Fintype Θ] [Fintype S]
    [CommSemiring K] {T : WangTileSet Θ S K} {M : Set (Finset (ℤ × ℤ))}
    (h : IsWeightedWangDecomposition sharpΘ sharpS T M) (hP : P.Nonempty)
    (hM : ¬ ∃ Q ∈ M, RotCongruent Q P) : irreducibleWangSum P sharpΘ sharpS T = 0 := by
  have h1 := h P hP; simp only [hM, ↓reduceIte] at h1; exact h1

/-- An unweighted Wang tile set `T : Set (WangTile Θ S)` is a Wang decomposition of `M`. -/
def IsWangDecomposition (sharpΘ : Θ) (sharpS : S) (T : Set (WangTile Θ S))
    (M : Set (Finset (ℤ × ℤ))) : Prop :=
  ∀ P : Finset (ℤ × ℤ), P.Nonempty →
    ((∃ Q ∈ M, RotCongruent Q P) →
      ∃! t : IrreducibleWangTiling Θ S P sharpΘ sharpS, ∀ u : P, t.1.tile u ∈ T) ∧
    (¬ (∃ Q ∈ M, RotCongruent Q P) →
      ∀ t : IrreducibleWangTiling Θ S P sharpΘ sharpS, ¬ ∀ u : P, t.1.tile u ∈ T)
@[simp, grind =] lemma isWangDecomposition_iff {T : Set (WangTile Θ S)}
    {M : Set (Finset (ℤ × ℤ))} :
    IsWangDecomposition sharpΘ sharpS T M ↔
      ∀ P : Finset (ℤ × ℤ), P.Nonempty →
        ((∃ Q ∈ M, RotCongruent Q P) →
          ∃! t : IrreducibleWangTiling Θ S P sharpΘ sharpS, ∀ u : P, t.1.tile u ∈ T) ∧
        (¬ (∃ Q ∈ M, RotCongruent Q P) →
          ∀ t : IrreducibleWangTiling Θ S P sharpΘ sharpS, ¬ ∀ u : P, t.1.tile u ∈ T) := by rfl

/-- `{0, 1}`-indicator `K`-Wang tile set of an unweighted tile set `T : Set (WangTile Θ S)`. -/
noncomputable def wangSetIndicator [Zero K] [One K] (T : Set (WangTile Θ S)) :
    WangTileSet Θ S K := fun t ↦ by classical exact if t ∈ T then 1 else 0
lemma wangSetIndicator_def [Zero K] [One K] (T : Set (WangTile Θ S)) :
    wangSetIndicator (K := K) T = fun t ↦ by classical exact if t ∈ T then 1 else 0 := by rfl
@[simp, grind =] lemma wangSetIndicator_of_mem [Zero K] [One K] {T : Set (WangTile Θ S)}
    {t : WangTile Θ S} (h : t ∈ T) : wangSetIndicator (K := K) T t = 1 := by
  simp [wangSetIndicator, h]
@[simp, grind =] lemma wangSetIndicator_of_notMem [Zero K] [One K] {T : Set (WangTile Θ S)}
    {t : WangTile Θ S} (h : t ∉ T) : wangSetIndicator (K := K) T t = 0 := by
  simp [wangSetIndicator, h]

lemma weight_wangSetIndicator [CommSemiring K] (t : RegionWangTiling Θ S R sharpΘ sharpS)
    (T : Set (WangTile Θ S)) :
    t.weight (wangSetIndicator (K := K) T) =
      by classical exact if (∀ u : R, t.tile u ∈ T) then 1 else 0 := by
  classical
  rw [RegionWangTiling.weight_def]; split_ifs with hall
  · exact Finset.prod_eq_one fun u _ ↦ wangSetIndicator_of_mem (hall u)
  · push Not at hall; obtain ⟨u, hu⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ u) (wangSetIndicator_of_notMem hu)

/-- Every unweighted Wang decomposition induces a `K`-weighted Wang decomposition. -/
theorem IsWangDecomposition.isWeightedWangDecomposition [Fintype Θ] [Fintype S]
    {T : Set (WangTile Θ S)} {M : Set (Finset (ℤ × ℤ))} (h : IsWangDecomposition sharpΘ sharpS T M)
    (K : Type*) [CommSemiring K] :
    IsWeightedWangDecomposition sharpΘ sharpS (wangSetIndicator (K := K) T) M := by
  classical
  intro P hP; rw [irreducibleWangSum_def]; simp_rw [weight_wangSetIndicator]
  by_cases hM : ∃ Q ∈ M, RotCongruent Q P
  · obtain ⟨t₀, ht₀, huniq⟩ := (h P hP).1 hM; simp only [hM, ↓reduceIte]
    rw [Finset.sum_eq_single t₀ (fun t _ hne ↦ ite_eq_right_iff.mpr fun ht ↦
      False.elim (hne (huniq t ht))) (fun habs ↦ False.elim (habs (Finset.mem_univ t₀)))]
    simp [ht₀]
  · simp only [hM, ↓reduceIte]
    exact Finset.sum_eq_zero fun t _ ↦ ite_eq_right_iff.mpr fun ht ↦ False.elim ((h P hP).2 hM t ht)

/-- **Master Region Enumeration Theorem**: for any `K`-Wang decomposition `T` of `M` and finite
region `R`, `regionWangSum R sharpΘ sharpS T = (polyominoTilingCount M R : K)`. -/
theorem IsWeightedWangDecomposition.regionWangSum_eq [Fintype Θ] [Fintype S] [CommSemiring K]
    {T : WangTileSet Θ S K} {M : Set (Finset (ℤ × ℤ))}
    (h : IsWeightedWangDecomposition sharpΘ sharpS T M) (R : Finset (ℤ × ℤ)) :
    regionWangSum R sharpΘ sharpS T = (polyominoTilingCount M R : K) := by
  classical
  rw [regionWangSum_eq_sum_finpartition_prod]
  have hprod : ∀ π : Finpartition R,
      (∏ P : π.parts, irreducibleWangSum P.1 sharpΘ sharpS T) =
        if IsPolyominoTiling M R π then (1 : K) else 0 := fun π ↦ by
    split_ifs with hπ
    · exact Finset.prod_eq_one fun P _ ↦
        h.irreducibleWangSum_eq_one (π.nonempty_of_mem_parts P.2) (hπ P.1 P.2)
    · rw [isPolyominoTiling_iff] at hπ; push Not at hπ; obtain ⟨P, hP, hnM⟩ := hπ
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨P, hP⟩)
        (h.irreducibleWangSum_eq_zero (π.nonempty_of_mem_parts hP) fun ⟨Q, hQ, hc⟩ ↦ hnM Q hQ hc)
  simp_rw [hprod, Finset.sum_boole]; rw [polyominoTilingCount_def]
  exact congrArg Nat.cast (Fintype.card_subtype (IsPolyominoTiling M R)).symm

/-- Unweighted specialization of the master region enumeration theorem. -/
theorem IsWangDecomposition.regionWangSum_eq [Fintype Θ] [Fintype S] [CommSemiring K]
    {T : Set (WangTile Θ S)} {M : Set (Finset (ℤ × ℤ))}
    (h : IsWangDecomposition sharpΘ sharpS T M) (R : Finset (ℤ × ℤ)) :
    regionWangSum R sharpΘ sharpS (wangSetIndicator (K := K) T) =
      (polyominoTilingCount M R : K) := (h.isWeightedWangDecomposition K).regionWangSum_eq R

/-- **Helicoid Enumeration Corollary**: contracting `rectHelicoidTileSets` across
`rectRegion (l + 1) h` computes `(polyominoTilingCount M (rectRegion (l + 1) h) : K)`. -/
theorem helicoidFold_rect_eq_polyominoTilingCount [Fintype Θ] [Fintype S] [CommSemiring K]
    {T : WangTileSet Θ S K} {M : Set (Finset (ℤ × ℤ))}
    (h : IsWeightedWangDecomposition sharpΘ sharpS T M) (l h_ht : ℕ) :
    helicoidFold (helicoidInitialState (l := l + 1) sharpΘ sharpS)
        (rectHelicoidTileSets l h_ht sharpΘ T) (sharpΘ, fun _ ↦ sharpS) =
      (polyominoTilingCount M (rectRegion (l + 1) h_ht) : K) := by
  rw [helicoidFold_rect_eq_regionWangSum, h.regionWangSum_eq]

/-- Translation-invariance reduction: to prove `IsWangDecomposition sharpΘ sharpS T M`, it suffices
to verify unique irreducible tilings on normalized nonempty configurations `normalizePoly N = N`. -/
theorem isWangDecomposition_of_normalized {T : Set (WangTile Θ S)}
    {M : Set (Finset (ℤ × ℤ))}
    (h : ∀ N : Finset (ℤ × ℤ), N.Nonempty → normalizePoly N = N →
      ((∃ Q ∈ M, RotCongruent Q N) →
        ∃! t : IrreducibleWangTiling Θ S N sharpΘ sharpS, ∀ u : N, t.1.tile u ∈ T) ∧
      (¬ (∃ Q ∈ M, RotCongruent Q N) →
        ∀ t : IrreducibleWangTiling Θ S N sharpΘ sharpS, ¬ ∀ u : N, t.1.tile u ∈ T)) :
    IsWangDecomposition sharpΘ sharpS T M := fun P hP ↦ by
  let N := normalizePoly P
  obtain ⟨v, hv⟩ := exists_translate_eq_of_normalizePoly_eq (normalizePoly_idempotent P)
  change N.map (translateEquiv v).toEmbedding = P at hv; rw [← hv]
  have hMiff : (∃ Q ∈ M, RotCongruent Q (N.map (translateEquiv v).toEmbedding)) ↔
      ∃ Q ∈ M, RotCongruent Q N := by
    have hPN := rotCongruent_of_map_translate (P := N) (v := v) rfl
    exact ⟨fun ⟨Q, hQ, hc⟩ ↦ ⟨Q, hQ, rotCongruent_trans hc (rotCongruent_symm hPN)⟩,
      fun ⟨Q, hQ, hc⟩ ↦ ⟨Q, hQ, rotCongruent_trans hc hPN⟩⟩
  let e := irreducibleWangTilingTranslateEquiv v N sharpΘ sharpS
  have he : ∀ t : IrreducibleWangTiling Θ S (N.map (translateEquiv v).toEmbedding) sharpΘ sharpS,
      (∀ u, t.1.tile u ∈ T) ↔ ∀ u : N, (e t).1.tile u ∈ T := fun t ↦
    ⟨fun ht u ↦ ht _, fun ht u ↦ by
      have h1 : t.1.tile u = (e t).1.tile ⟨u.1 - v,
          (mem_map_translate_iff (v := v)).mp ((sub_add_cancel u.1 v).symm ▸ u.2)⟩ :=
        congrArg t.1.tile (Subtype.ext (sub_add_cancel u.1 v).symm)
      rw [h1]; exact ht _⟩
  obtain ⟨h1, h2⟩ := h N ((normalizePoly_nonempty_iff P).mpr hP) (normalizePoly_idempotent P)
  refine ⟨fun hM ↦ ?_, fun hnM t ht ↦ h2 (mt hMiff.mpr hnM) (e t) ((he t).mp ht)⟩
  obtain ⟨t₀, ht₀, huniq⟩ := h1 (hMiff.mp hM)
  exact ⟨e.symm t₀, (he (e.symm t₀)).mpr (by simpa using ht₀), fun t ht ↦
    e.injective (by simpa using huniq (e t) ((he t).mp ht))⟩

/-- Translation-invariance reduction: to prove `IsWeightedWangDecomposition sharpΘ sharpS T M`, it
suffices to check `irreducibleWangSum N sharpΘ sharpS T` on normalized nonempty `N`. -/
theorem isWeightedWangDecomposition_of_normalized [Fintype Θ] [Fintype S] [CommSemiring K]
    {T : WangTileSet Θ S K} {M : Set (Finset (ℤ × ℤ))}
    (h : ∀ N : Finset (ℤ × ℤ), N.Nonempty → normalizePoly N = N →
      irreducibleWangSum N sharpΘ sharpS T =
        by classical exact if (∃ Q ∈ M, RotCongruent Q N) then 1 else 0) :
    IsWeightedWangDecomposition sharpΘ sharpS T M := fun P hP ↦ by
  classical
  rw [← irreducibleWangSum_normalizePoly P sharpΘ sharpS T,
    h (normalizePoly P) ((normalizePoly_nonempty_iff P).mpr hP) (normalizePoly_idempotent P)]
  have hPN := rotCongruent_normalizePoly P
  have hiff : (∃ Q ∈ M, RotCongruent Q (normalizePoly P)) ↔ ∃ Q ∈ M, RotCongruent Q P :=
    ⟨fun ⟨Q, hQ, hc⟩ ↦ ⟨Q, hQ, rotCongruent_trans hc (rotCongruent_symm hPN)⟩,
      fun ⟨Q, hQ, hc⟩ ↦ ⟨Q, hQ, rotCongruent_trans hc hPN⟩⟩
  exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)

end IrreducibleAndDecomp

end Papers.arxiv_2503_17698
