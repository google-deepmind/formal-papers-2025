module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Kai
   Liang, "Solving Tiling Enumeration Problems by Tensor Network Contractions", arXiv:2503.17698
   (v4), https://arxiv.org/abs/2503.17698. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2503_17698.DecompClosures

import Mathlib.Algebra.BigOperators.Fin

/-!
# Restricted Tilings via Tensor Network Contractions (Example 5.1)

This module formalizes partial placements and Section 5.2 Example 5.1 (lines 1943–1977) of
`arXiv:2503.17698v4` (`TilEnumbyTNC_prepv1.tex`):
1. Placement-to-monomino-tiling bijection (`partialPlacementEquivMonoTiling`,
   `partialPlacementCount_eq_card_nonMono`).
2. Example 5.1: exact and modulo-`ν` counter tile sets (`countTileSet`, `countModTileSet`),
   continuous-counter helicoid contraction theorems (`helicoidFold_countTileSet_eq`,
   `helicoidFold_countModTileSet_eq`), frontier scaling (`card_helicoidCountFrontier`), and `{I_2,
   I_3}` partial placements (`helicoidFold_countTileSet_i123_eq_partialPlacementCount`).

## Source correspondence & errata

* `TilEnumbyTNC_prepv1.tex` (`arXiv:2503.17698v4`): Section 5.2
  (lines 1943–1977) and Example `ex:I2+I3` (lines 1138–1147).
* Line 1974 prints `(\mu - 1)\alpha` in place of `(\nu - 1)\alpha` for the modulo-`ν` wrap-around
  weight in `countModTileSet`.
-/

public section

namespace Papers.arxiv_2503_17698

open Combinatorics.Grid

/-! ### Part 1: Partial Placements and the Monomino-Filling Bijection -/

section PartialPlacements

/-- A partial placement of polyominoes from `M` inside a finite lattice region `R`: a finite
set of pairwise disjoint nonempty subsets of `R`, each rotationally congruent to some `Q ∈ M`. -/
def IsPartialPlacement (M : Set (Finset (ℤ × ℤ))) (R : Finset (ℤ × ℤ))
    (S : Finset (Finset (ℤ × ℤ))) : Prop :=
  (∀ P ∈ S, P ⊆ R) ∧ (∀ P ∈ S, P.Nonempty) ∧ (S : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id ∧
    ∀ P ∈ S, ∃ Q ∈ M, RotCongruent Q P

@[simp, grind =] lemma isPartialPlacement_iff {M : Set (Finset (ℤ × ℤ))} {R : Finset (ℤ × ℤ)}
    {S : Finset (Finset (ℤ × ℤ))} :
    IsPartialPlacement M R S ↔
      (∀ P ∈ S, P ⊆ R) ∧ (∀ P ∈ S, P.Nonempty) ∧
        (S : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id ∧ ∀ P ∈ S, ∃ Q ∈ M, RotCongruent Q P :=
  Iff.rfl

/-- Type of partial placements of `M` inside `R`. -/
abbrev PartialPlacement (M : Set (Finset (ℤ × ℤ))) (R : Finset (ℤ × ℤ)) : Type :=
  { S : Finset (Finset (ℤ × ℤ)) // IsPartialPlacement M R S }

/-- Canonical `Fintype` instance on `PartialPlacement M R`. -/
noncomputable instance instFintypePartialPlacement (M : Set (Finset (ℤ × ℤ)))
    (R : Finset (ℤ × ℤ)) : Fintype (PartialPlacement M R) := by
  classical
  refine Fintype.ofEquiv { S : R.powerset.powerset // IsPartialPlacement M R S.1 }
    { toFun := fun S ↦ ⟨S.1.1, S.2⟩
      invFun := fun S ↦ ⟨⟨S.1, Finset.mem_powerset.mpr fun P hP ↦
        Finset.mem_powerset.mpr ((isPartialPlacement_iff.mp S.2).1 P hP)⟩, S.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Exact number of `n`-piece partial placements of `M` inside `R`. -/
noncomputable def partialPlacementCount (M : Set (Finset (ℤ × ℤ))) (R : Finset (ℤ × ℤ))
    (n : ℕ) : ℕ := Fintype.card { S : PartialPlacement M R // S.1.card = n }

lemma partialPlacementCount_def (M : Set (Finset (ℤ × ℤ))) (R : Finset (ℤ × ℤ)) (n : ℕ) :
    partialPlacementCount M R n = Fintype.card { S : PartialPlacement M R // S.1.card = n } := by
  rfl

private lemma rotCongruent_monoI1_iff' {P : Finset (ℤ × ℤ)} :
    RotCongruent monoI1 P ↔ P.card = 1 :=
  ⟨fun h ↦ by rw [← h.card_eq, monoI1_def, card_iOmino], fun h ↦ by
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h; refine ⟨0, u, Finset.ext fun w ↦ ?_⟩
    have hm : monoI1 = {(0, 0)} := by ext ⟨x, y⟩; simp [monoI1_def, mem_iOmino]; omega
    simp [mem_rotTranslate, hm, Prod.ext_iff, eq_comm]⟩

private lemma card_ne_one_of_cong_mem {M : Set (Finset (ℤ × ℤ))}
    (hM : ∀ Q ∈ M, ¬ RotCongruent Q monoI1) {P : Finset (ℤ × ℤ)}
    (hP : ∃ Q ∈ M, RotCongruent Q P) : P.card ≠ 1 := fun hc1 ↦
  let ⟨Q, hQM, hQP⟩ := hP
  hM Q hQM (rotCongruent_trans hQP (rotCongruent_symm (rotCongruent_monoI1_iff'.mpr hc1)))

/-- Exact bijection between partial placements of `M` (containing no monomino) in `R` and
polyomino tilings of `R` by `insert monoI1 M`, obtained by filling uncovered cells with
singleton `{u}` monominoes. -/
noncomputable def partialPlacementEquivMonoTiling {M : Set (Finset (ℤ × ℤ))}
    {R : Finset (ℤ × ℤ)} (hM : ∀ Q ∈ M, ¬ RotCongruent Q monoI1) :
    PartialPlacement M R ≃ PolyominoTiling (insert monoI1 M) R := by
  classical
  refine
    { toFun := fun S ↦
        let fill := (R \ S.1.biUnion id).image (fun u : ℤ × ℤ ↦ ({u} : Finset (ℤ × ℤ)))
        ⟨⟨S.1 ∪ fill, Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hne ↦ by
            rcases Finset.mem_union.mp hA with hA | hA <;>
              rcases Finset.mem_union.mp hB with hB | hB
            · exact S.2.2.2.1 hA hB hne
            · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hB
              exact Finset.disjoint_singleton_right.mpr fun h ↦
                (Finset.mem_sdiff.mp hu).2 (Finset.mem_biUnion.mpr ⟨A, hA, h⟩)
            · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hA
              exact Finset.disjoint_singleton_left.mpr fun h ↦
                (Finset.mem_sdiff.mp hu).2 (Finset.mem_biUnion.mpr ⟨B, hB, h⟩)
            · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hA
              obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hB
              exact Finset.disjoint_singleton.mpr fun huv ↦ hne (congrArg _ huv),
          by ext x; simp only [fill, Finset.mem_sup, id_eq, Finset.mem_union, Finset.mem_image,
               Finset.mem_sdiff, Finset.mem_biUnion]
             refine ⟨?_, fun hxR ↦ ?_⟩
             · rintro ⟨P, hPS | ⟨u, ⟨huR, _⟩, rfl⟩, hxP⟩
               · exact S.2.1 P hPS hxP
               · exact (Finset.mem_singleton.mp hxP) ▸ huR
             · exact (em (∃ P ∈ S.1, x ∈ P)).elim
                 (fun ⟨P, hPS, hxP⟩ ↦ ⟨P, Or.inl hPS, hxP⟩)
                 (fun hn ↦ ⟨{x}, Or.inr ⟨x, ⟨hxR, hn⟩, rfl⟩, Finset.mem_singleton_self x⟩),
          fun hem ↦ (Finset.mem_union.mp hem).elim (fun hS ↦ (S.2.2.1 ∅ hS).ne_empty rfl)
            fun hF ↦ let ⟨u, _, hu⟩ := Finset.mem_image.mp hF; Finset.singleton_ne_empty u hu⟩,
          fun P hP ↦ (Finset.mem_union.mp hP).elim
            (fun hS ↦ let ⟨Q, hQM, hQP⟩ := S.2.2.2.2 P hS; ⟨Q, Set.mem_insert_of_mem _ hQM, hQP⟩)
            fun hF ↦ let ⟨u, _, hu⟩ := Finset.mem_image.mp hF
              ⟨monoI1, Set.mem_insert _ _,
                rotCongruent_monoI1_iff'.mpr (hu ▸ Finset.card_singleton u)⟩⟩
      invFun := fun π ↦
        ⟨π.1.parts.filter (·.card ≠ 1), fun _ hP ↦ π.1.le (Finset.mem_filter.mp hP).1,
          fun _ hP ↦ π.1.nonempty_of_mem_parts (Finset.mem_filter.mp hP).1,
          fun _ hA _ hB ↦ π.1.disjoint (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1,
          fun P hP ↦ by
            obtain ⟨hPπ, hPc1⟩ := Finset.mem_filter.mp hP; obtain ⟨Q, hQM, hQP⟩ := π.2 P hPπ
            exact (Set.mem_insert_iff.mp hQM).elim
              (fun h ↦ absurd (rotCongruent_monoI1_iff'.mp (h ▸ hQP)) hPc1) (⟨Q, ·, hQP⟩)⟩
      left_inv := fun S ↦ Subtype.ext <| Finset.ext fun P ↦ by
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
        exact ⟨fun ⟨h, hc⟩ ↦ h.elim id fun ⟨_, _, heq⟩ ↦ absurd (heq ▸ Finset.card_singleton _) hc,
          fun hPS ↦ ⟨Or.inl hPS, card_ne_one_of_cong_mem hM (S.2.2.2.2 P hPS)⟩⟩
      right_inv := fun π ↦ Subtype.ext <| Finpartition.ext <| Finset.ext fun P ↦ by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_sdiff,
          Finset.mem_biUnion, id_eq]; refine ⟨?_, fun hPπ ↦ ?_⟩
        · rintro (⟨hPπ, _⟩ | ⟨u, ⟨huR, huCov⟩, rfl⟩)
          · exact hPπ
          · obtain ⟨Q, hQπ, huQ⟩ := π.1.exists_mem huR
            obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp
              (by_contra fun hne ↦ huCov ⟨Q, ⟨hQπ, hne⟩, huQ⟩)
            rwa [Finset.mem_singleton.mp huQ]
        · by_cases hP1 : P.card = 1
          · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hP1
            refine Or.inr ⟨u, ⟨π.1.le hPπ (Finset.mem_singleton_self u), ?_⟩, rfl⟩
            rintro ⟨Q, ⟨hQπ, hQc1⟩, huQ⟩
            exact Finset.disjoint_left.mp (π.1.disjoint hQπ hPπ fun heq ↦
              hQc1 (heq ▸ Finset.card_singleton u)) huQ (Finset.mem_singleton_self u)
          · exact Or.inl ⟨hPπ, hP1⟩ }

/-- Under `partialPlacementEquivMonoTiling`, the number of non-monomino parts equals the piece
count of the partial placement. -/
theorem card_nonMono_parts_partialPlacementEquivMonoTiling {M : Set (Finset (ℤ × ℤ))}
    {R : Finset (ℤ × ℤ)} (hM : ∀ Q ∈ M, ¬ RotCongruent Q monoI1) (S : PartialPlacement M R) :
    ((partialPlacementEquivMonoTiling hM S).1.parts.filter fun P ↦ P.card ≠ 1).card =
      S.1.card :=
  congrArg Finset.card (congrArg Subtype.val ((partialPlacementEquivMonoTiling hM).left_inv S))

/-- Underlying finset of `(partialPlacementEquivMonoTiling hM).symm π`. -/
lemma partialPlacementEquivMonoTiling_symm_val {M : Set (Finset (ℤ × ℤ))}
    {R : Finset (ℤ × ℤ)} (hM : ∀ Q ∈ M, ¬ RotCongruent Q monoI1)
    (π : PolyominoTiling (insert monoI1 M) R) :
    ((partialPlacementEquivMonoTiling hM).symm π).1 = π.1.parts.filter (·.card ≠ 1) := by rfl

/-- Any part of `partialPlacementEquivMonoTiling hM S` is either in `S` or a singleton monomino. -/
lemma mem_partialPlacementEquivMonoTiling_parts {M : Set (Finset (ℤ × ℤ))}
    {R : Finset (ℤ × ℤ)} (hM : ∀ Q ∈ M, ¬ RotCongruent Q monoI1)
    (S : PartialPlacement M R) {P : Finset (ℤ × ℤ)} :
    P ∈ (partialPlacementEquivMonoTiling hM S).1.parts → P ∈ S.1 ∨ P.card = 1 := fun hP ↦ by
  by_cases hc : P.card = 1
  · exact Or.inr hc
  · refine Or.inl ?_
    have h1 : P ∈ (partialPlacementEquivMonoTiling hM S).1.parts.filter (·.card ≠ 1) :=
      Finset.mem_filter.mpr ⟨hP, hc⟩
    rw [← partialPlacementEquivMonoTiling_symm_val hM (partialPlacementEquivMonoTiling hM S),
      Equiv.symm_apply_apply (partialPlacementEquivMonoTiling hM) S] at h1
    exact h1

/-- Every polyomino in `S` is a part of `partialPlacementEquivMonoTiling hM S`. -/
lemma subset_partialPlacementEquivMonoTiling_parts {M : Set (Finset (ℤ × ℤ))}
    {R : Finset (ℤ × ℤ)} (hM : ∀ Q ∈ M, ¬ RotCongruent Q monoI1)
    (S : PartialPlacement M R) {P : Finset (ℤ × ℤ)} (hP : P ∈ S.1) :
    P ∈ (partialPlacementEquivMonoTiling hM S).1.parts := by
  have h1 : P ∈ ((partialPlacementEquivMonoTiling hM).symm
      (partialPlacementEquivMonoTiling hM S)).1 := by
    rw [Equiv.symm_apply_apply]; exact hP
  rw [partialPlacementEquivMonoTiling_symm_val] at h1
  exact (Finset.mem_filter.mp h1).1

/-- Exact bijection between `n`-piece partial placements of `M` in `R` and polyomino tilings of
`R` by `insert monoI1 M` having `n` non-monomino parts. -/
noncomputable def partialPlacementCardEquivMonoTiling {M : Set (Finset (ℤ × ℤ))}
    {R : Finset (ℤ × ℤ)} (hM : ∀ Q ∈ M, ¬ RotCongruent Q monoI1) (n : ℕ) :
    { S : PartialPlacement M R // S.1.card = n } ≃
      { π : PolyominoTiling (insert monoI1 M) R //
        (π.1.parts.filter fun P ↦ P.card ≠ 1).card = n } where
  toFun S := ⟨partialPlacementEquivMonoTiling hM S.1,
    (card_nonMono_parts_partialPlacementEquivMonoTiling hM S.1).trans S.2⟩
  invFun π := ⟨(partialPlacementEquivMonoTiling hM).symm π.1, π.2⟩
  left_inv S := Subtype.ext ((partialPlacementEquivMonoTiling hM).left_inv S.1)
  right_inv π := Subtype.ext ((partialPlacementEquivMonoTiling hM).right_inv π.1)

/-- Cardinality equality between `n`-piece partial placements of `M` in `R` and full tilings by
`insert monoI1 M` having `n` non-monomino parts. -/
theorem partialPlacementCount_eq_card_nonMono {M : Set (Finset (ℤ × ℤ))} {R : Finset (ℤ × ℤ)}
    (hM : ∀ Q ∈ M, ¬ RotCongruent Q monoI1) (n : ℕ) :
    partialPlacementCount M R n =
      Fintype.card { π : PolyominoTiling (insert monoI1 M) R //
        (π.1.parts.filter fun P ↦ P.card ≠ 1).card = n } := by
  classical rw [partialPlacementCount_def]
  exact Fintype.card_congr (partialPlacementCardEquivMonoTiling hM n)

end PartialPlacements

/-! ### Part 2: Example 5.1 — Tile-Count and Modulo-`ν` Helicoid Restrictions -/

section CountHelicoid

/-- Map a function across the left and right horizontal edge characters of a Wang tile. -/
def WangTile.mapLR {Θ₁ Θ₂ S : Type*} (f : Θ₁ → Θ₂) (t : WangTile Θ₁ S) : WangTile Θ₂ S :=
  ⟨f t.left, t.top, t.bottom, f t.right⟩

lemma WangTile.mapLR_def {Θ₁ Θ₂ S : Type*} (f : Θ₁ → Θ₂) (t : WangTile Θ₁ S) :
    t.mapLR f = ⟨f t.left, t.top, t.bottom, f t.right⟩ := by rfl
@[simp, grind =] lemma WangTile.mapLR_left {Θ₁ Θ₂ S : Type*} (f : Θ₁ → Θ₂)
    (t : WangTile Θ₁ S) : (t.mapLR f).left = f t.left := by rfl
@[simp, grind =] lemma WangTile.mapLR_top {Θ₁ Θ₂ S : Type*} (f : Θ₁ → Θ₂)
    (t : WangTile Θ₁ S) : (t.mapLR f).top = t.top := by rfl
@[simp, grind =] lemma WangTile.mapLR_bottom {Θ₁ Θ₂ S : Type*} (f : Θ₁ → Θ₂)
    (t : WangTile Θ₁ S) : (t.mapLR f).bottom = t.bottom := by rfl
@[simp, grind =] lemma WangTile.mapLR_right {Θ₁ Θ₂ S : Type*} (f : Θ₁ → Θ₂)
    (t : WangTile Θ₁ S) : (t.mapLR f).right = f t.right := by rfl

/-- Exact-count lifting of `T` onto `Fin ν × Θ`: root tiles increment `i ↦ i + 1`, non-root
tiles preserve `i`. -/
def countTileSet {Θ S K : Type*} [Zero K] (ν : ℕ) (isRoot : WangTile Θ S → Bool)
    (T : WangTileSet Θ S K) : WangTileSet (Fin ν × Θ) S K := fun t ↦
  let t₀ := t.mapLR Prod.snd
  if isRoot t₀ then if t.right.1.1 = t.left.1.1 + 1 then T t₀ else 0
  else if t.right.1 = t.left.1 then T t₀ else 0

lemma countTileSet_def {Θ S K : Type*} [Zero K] (ν : ℕ) (isRoot : WangTile Θ S → Bool)
    (T : WangTileSet Θ S K) : countTileSet ν isRoot T = fun t ↦
      let t₀ := t.mapLR Prod.snd
      if isRoot t₀ then if t.right.1.1 = t.left.1.1 + 1 then T t₀ else 0
      else if t.right.1 = t.left.1 then T t₀ else 0 := by rfl

@[simp, grind =] lemma countTileSet_apply {Θ S K : Type*} [Zero K] (ν : ℕ)
    (isRoot : WangTile Θ S → Bool) (T : WangTileSet Θ S K) (t : WangTile (Fin ν × Θ) S) :
    countTileSet ν isRoot T t =
      if isRoot (t.mapLR Prod.snd) then
        if t.right.1.1 = t.left.1.1 + 1 then T (t.mapLR Prod.snd) else 0
      else if t.right.1 = t.left.1 then T (t.mapLR Prod.snd) else 0 := by rfl

/-- Modulo-`ν` counter lifting of `T` onto `Fin ν × Θ`: root tiles increment `(i + 1) % ν`,
non-root tiles preserve `i`. -/
def countModTileSet {Θ S K : Type*} [Zero K] (ν : ℕ) (isRoot : WangTile Θ S → Bool)
    (T : WangTileSet Θ S K) : WangTileSet (Fin ν × Θ) S K := fun t ↦
  let t₀ := t.mapLR Prod.snd
  if isRoot t₀ then if t.right.1.1 = (t.left.1.1 + 1) % ν then T t₀ else 0
  else if t.right.1 = t.left.1 then T t₀ else 0

lemma countModTileSet_def {Θ S K : Type*} [Zero K] (ν : ℕ) (isRoot : WangTile Θ S → Bool)
    (T : WangTileSet Θ S K) : countModTileSet ν isRoot T = fun t ↦
      let t₀ := t.mapLR Prod.snd
      if isRoot t₀ then if t.right.1.1 = (t.left.1.1 + 1) % ν then T t₀ else 0
      else if t.right.1 = t.left.1 then T t₀ else 0 := by rfl

@[simp, grind =] lemma countModTileSet_apply {Θ S K : Type*} [Zero K] (ν : ℕ)
    (isRoot : WangTile Θ S → Bool) (T : WangTileSet Θ S K) (t : WangTile (Fin ν × Θ) S) :
    countModTileSet ν isRoot T t =
      if isRoot (t.mapLR Prod.snd) then
        if t.right.1.1 = (t.left.1.1 + 1) % ν then T (t.mapLR Prod.snd) else 0
      else if t.right.1 = t.left.1 then T (t.mapLR Prod.snd) else 0 := by rfl

/-- Column boundary filter for counter-augmented helicoids, enforcing `Θ = sharpΘ` on columns
`0` and `l` while letting the `Fin ν` counter flow continuously across row boundaries. -/
noncomputable def rectCountColumnFilter {ν : ℕ} {Θ S K : Type*} [Zero K] (l : ℕ) (sharpΘ : Θ)
    (c : ℕ) (T : WangTileSet (Fin ν × Θ) S K) : WangTileSet (Fin ν × Θ) S K := fun t ↦ by
  classical exact if (c = 0 → t.left.2 = sharpΘ) ∧ (c = l → t.right.2 = sharpΘ) then T t else 0

private lemma rectCountColumnFilter_of_valid {ν : ℕ} {Θ S K : Type*} [Zero K] {l : ℕ}
    {sharpΘ : Θ} {c : ℕ} {T : WangTileSet (Fin ν × Θ) S K} {t : WangTile (Fin ν × Θ) S}
    (hL : c = 0 → t.left.2 = sharpΘ) (hR : c = l → t.right.2 = sharpΘ) :
    rectCountColumnFilter l sharpΘ c T t = T t := by
  classical dsimp only [rectCountColumnFilter]; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hL, hR⟩ h

/-- Helicoid schedule for `rectRegion (l + 1) h` with counter-augmented horizontal edges. -/
noncomputable def rectCountHelicoidTileSets {ν : ℕ} {Θ S K : Type*} [Zero K] (l h : ℕ)
    (sharpΘ : Θ) (T : WangTileSet (Fin ν × Θ) S K) :
    Fin ((l + 1) * h) → WangTileSet (Fin ν × Θ) S K :=
  fun k ↦ rectCountColumnFilter l sharpΘ (k.1 % (l + 1)) T

lemma rectCountHelicoidTileSets_apply {ν : ℕ} {Θ S K : Type*} [Zero K] (l h : ℕ) (sharpΘ : Θ)
    (T : WangTileSet (Fin ν × Θ) S K) (k : Fin ((l + 1) * h)) :
    rectCountHelicoidTileSets l h sharpΘ T k =
      rectCountColumnFilter l sharpΘ (k.1 % (l + 1)) T := by rfl

/-- Total number of root tiles in a valid region Wang tiling `t`. -/
def rootCount {Θ S : Type*} {R : Finset (ℤ × ℤ)} {sharpΘ : Θ} {sharpS : S}
    (isRoot : WangTile Θ S → Bool) (t : RegionWangTiling Θ S R sharpΘ sharpS) : ℕ :=
  ∑ p : R, if isRoot (t.tile p) then 1 else 0

lemma rootCount_def {Θ S : Type*} {R : Finset (ℤ × ℤ)} {sharpΘ : Θ} {sharpS : S}
    (isRoot : WangTile Θ S → Bool) (t : RegionWangTiling Θ S R sharpΘ sharpS) :
    rootCount isRoot t = ∑ p : R, if isRoot (t.tile p) then 1 else 0 := by rfl

private def stepCounterSet {ν : ℕ} {Θ S K : Type*} [Zero K]
    (next : Bool → Fin ν → Option (Fin ν)) (isRoot : WangTile Θ S → Bool)
    (T : WangTileSet Θ S K) : WangTileSet (Fin ν × Θ) S K := fun t ↦
  if next (isRoot (t.mapLR Prod.snd)) t.left.1 = some t.right.1 then T (t.mapLR Prod.snd) else 0

private def evalCounterPrefix {ν : ℕ} {Θ S : Type*} {m : ℕ}
    (next : Bool → Fin ν → Option (Fin ν)) (isRoot : WangTile Θ S → Bool)
    (cells : Fin m → WangTile Θ S) (c₀ : Fin ν) : ℕ → Option (Fin ν)
  | 0 => some c₀
  | k + 1 => if h : k < m then
      (evalCounterPrefix next isRoot cells c₀ k).bind (next (isRoot (cells ⟨k, h⟩)))
    else none

private lemma evalCounterPrefix_isSome_mono {ν : ℕ} {Θ S : Type*} {m : ℕ}
    (next : Bool → Fin ν → Option (Fin ν)) (isRoot : WangTile Θ S → Bool)
    (cells : Fin m → WangTile Θ S) (c₀ : Fin ν) {a b : ℕ} (hab : a ≤ b)
    (hbi : (evalCounterPrefix next isRoot cells c₀ b).isSome) :
    (evalCounterPrefix next isRoot cells c₀ a).isSome := by
  induction hab with
  | refl => exact hbi
  | @step r _ ih =>
    apply ih; simp only [evalCounterPrefix] at hbi; split_ifs at hbi with hr
    · cases hprev : evalCounterPrefix next isRoot cells c₀ r <;> simp_all
    · simp at hbi

private lemma evalCounterPrefix_of_trace {ν : ℕ} {Θ S : Type*} {l m : ℕ}
    {next : Bool → Fin ν → Option (Fin ν)} {isRoot : WangTile Θ S → Bool}
    {c₀ c₁ : Fin ν} {sharpΘ : Θ} {sharpS : S}
    (s : HelicoidTiling (Fin ν × Θ) S l m ((c₀, sharpΘ), fun _ ↦ sharpS)
      ((c₁, sharpΘ), fun _ ↦ sharpS))
    (hstep : ∀ k : Fin m,
      next (isRoot ((s.cells k).mapLR Prod.snd)) (s.cells k).left.1 = some (s.cells k).right.1) :
    ∀ k ≤ m, evalCounterPrefix next isRoot (fun i ↦ (s.cells i).mapLR Prod.snd) c₀ k =
      some (if h : k < m then (s.cells ⟨k, h⟩).left.1 else c₁) := by
  intro k; induction k with
  | zero =>
    intro _; simp only [evalCounterPrefix, Option.some.injEq]; split_ifs with h0
    · exact congrArg Prod.fst (s.horiz_seam.cons_zero_eq ⟨0, h0⟩ rfl).symm
    · exact congrArg Prod.fst (s.horiz_seam.zero_eq (Nat.eq_zero_of_not_pos h0))
  | succ k ih =>
    intro hk; have hkm : k < m := Nat.lt_of_succ_le hk
    simp only [evalCounterPrefix, hkm, ↓reduceDIte, ih (Nat.le_of_succ_le hk),
      Option.bind_some, hstep ⟨k, hkm⟩, Option.some.injEq]
    split_ifs with h1
    · exact congrArg Prod.fst (s.horiz_seam.prod_eq_cons ⟨k, hkm⟩ ⟨k + 1, h1⟩ rfl)
    · exact congrArg Prod.fst (s.horiz_seam.prod_last_eq ⟨k, hkm⟩ (by dsimp; omega))

private noncomputable def helicoidMapLR {ν : ℕ} {Θ S : Type*} {l h : ℕ}
    {c₀ c₁ : Fin ν} {sharpΘ : Θ} {sharpS : S}
    (s : HelicoidTiling (Fin ν × Θ) S l ((l + 1) * h)
      ((c₀, sharpΘ), fun _ ↦ sharpS) ((c₁, sharpΘ), fun _ ↦ sharpS)) :
    HelicoidTiling Θ S l ((l + 1) * h) (sharpΘ, fun _ ↦ sharpS) (sharpΘ, fun _ ↦ sharpS) where
  cells k := (s.cells k).mapLR Prod.snd
  horiz_seam :=
    { zero_eq := fun h0 ↦ congrArg Prod.snd (s.horiz_seam.zero_eq h0)
      cons_zero_eq := fun k hk ↦ congrArg Prod.snd (s.horiz_seam.cons_zero_eq k hk)
      prod_eq_cons := fun k k' hk ↦ congrArg Prod.snd (s.horiz_seam.prod_eq_cons k k' hk)
      prod_last_eq := fun k hk ↦ congrArg Prod.snd (s.horiz_seam.prod_last_eq k hk) }
  vert_seam := s.vert_seam

private lemma helicoidFold_stepCounter_eq {Θ S K : Type*} [Fintype Θ] [Fintype S]
    [CommSemiring K] {l h ν : ℕ} {sharpΘ : Θ} {sharpS : S}
    (next : Bool → Fin ν → Option (Fin ν)) (isRoot : WangTile Θ S → Bool)
    (T : WangTileSet Θ S K) (c₀ c₁ : Fin ν) :
    helicoidFold (helicoidInitialState (l := l + 1) (c₀, sharpΘ) sharpS)
        (rectCountHelicoidTileSets l h sharpΘ (stepCounterSet next isRoot T))
        ((c₁, sharpΘ), fun _ ↦ sharpS) =
      ∑ t ∈ Finset.univ.filter (fun t : RegionWangTiling Θ S (rectRegion (l + 1) h) sharpΘ sharpS ↦
          evalCounterPrefix next isRoot (fun k ↦ t.tile (rectStepEquiv l h k))
            c₀ ((l + 1) * h) = some c₁), t.weight T := by
  classical
  rw [helicoidFold_initial_eq_sum_weight]
  let Ts := rectCountHelicoidTileSets l h sharpΘ (stepCounterSet next isRoot T)
  let validS (s : HelicoidTiling (Fin ν × Θ) S l ((l + 1) * h)
      ((c₀, sharpΘ), fun _ ↦ sharpS) ((c₁, sharpΘ), fun _ ↦ sharpS)) : Prop :=
    IsRectBoundaryValid sharpΘ (fun k ↦ (s.cells k).mapLR Prod.snd) ∧
      ∀ k : Fin ((l + 1) * h),
        next (isRoot ((s.cells k).mapLR Prod.snd)) (s.cells k).left.1 = some (s.cells k).right.1
  have hzero : ∀ s, ¬ validS s → s.weight Ts = 0 := fun s hn ↦ by
    dsimp only [validS] at hn; rw [not_and_or, isRectBoundaryValid_iff, not_and_or] at hn
    push Not at hn
    rcases hn with (⟨k, hk, hne⟩ | ⟨k, hk, hne⟩) | ⟨k, hk⟩ <;>
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_ <;>
      dsimp only [Ts, rectCountHelicoidTileSets, rectCountColumnFilter, stepCounterSet]
    · exact ite_eq_right_iff.mpr fun ⟨h1, _⟩ ↦ absurd (h1 hk) hne
    · exact ite_eq_right_iff.mpr fun ⟨_, h2⟩ ↦ absurd (h2 hk) hne
    · exact ite_eq_right_iff.mpr fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk
  have hfilt : (∑ s : HelicoidTiling (Fin ν × Θ) S l ((l + 1) * h)
      ((c₀, sharpΘ), fun _ ↦ sharpS) ((c₁, sharpΘ), fun _ ↦ sharpS), s.weight Ts) =
      ∑ s ∈ Finset.univ.filter validS, s.weight Ts :=
    (Finset.sum_filter_of_ne fun s _ hne ↦ by_contra fun hn ↦ hne (hzero s hn)).symm
  have hsub : (∑ s ∈ Finset.univ.filter validS, s.weight Ts) =
      ∑ s : { s // validS s }, s.1.weight Ts :=
    Finset.sum_subtype (Finset.univ.filter validS) (fun _ ↦ by simp) (fun s ↦ s.weight Ts)
  rw [hfilt, hsub]
  let H := rectTilingEquivHelicoid Θ S l h sharpΘ sharpS
  let toBase (s : { s // validS s }) := (⟨helicoidMapLR s.1, s.2.1⟩ :
    { hel : HelicoidTiling Θ S l ((l + 1) * h) (sharpΘ, fun _ ↦ sharpS) (sharpΘ, fun _ ↦ sharpS) //
      IsRectBoundaryValid sharpΘ hel.cells })
  let predT (t : RegionWangTiling Θ S (rectRegion (l + 1) h) sharpΘ sharpS) : Prop :=
    evalCounterPrefix next isRoot (fun k ↦ t.tile (rectStepEquiv l h k))
      c₀ ((l + 1) * h) = some c₁
  let toRect (s : { s // validS s }) : { t // predT t } :=
    ⟨H.symm (toBase s), by
      have hc : (fun k ↦ (H.symm (toBase s)).tile (rectStepEquiv l h k)) =
          (fun k ↦ (s.1.cells k).mapLR Prod.snd) :=
        funext fun k ↦ congrArg (·.1.cells k) (H.apply_symm_apply (toBase s))
      dsimp only [predT]; rw [hc]
      exact (evalCounterPrefix_of_trace s.1 s.2.2 _ le_rfl).trans (by simp)⟩
  let ofRect (t : { t // predT t }) : { s // validS s } :=
    let base := (H t.1).1
    let cAt (k : ℕ) : Fin ν := (evalCounterPrefix next isRoot base.cells c₀ k).getD c₀
    have hc1 : cAt ((l + 1) * h) = c₁ := by
      have h1 : evalCounterPrefix next isRoot base.cells c₀ ((l + 1) * h) = some c₁ := t.2
      simp [cAt, h1]
    ⟨{ cells := fun k ↦ ⟨(cAt k.1, (base.cells k).left), (base.cells k).top,
         (base.cells k).bottom, (cAt (k.1 + 1), (base.cells k).right)⟩
       horiz_seam :=
         { zero_eq := fun h0 ↦ Prod.ext (by rw [← hc1, h0]; rfl) (base.horiz_seam.zero_eq h0)
           cons_zero_eq := fun k hk ↦ Prod.ext (by rw [hk]; rfl) (base.horiz_seam.cons_zero_eq k hk)
           prod_eq_cons := fun k k' hk ↦
             Prod.ext (by rw [hk]) (base.horiz_seam.prod_eq_cons k k' hk)
           prod_last_eq := fun k hk ↦
             Prod.ext (by rw [hk, hc1]) (base.horiz_seam.prod_last_eq k hk) }
       vert_seam := base.vert_seam }, (H t.1).2, fun k ↦ by
      have hs : ∀ {r}, r ≤ (l + 1) * h →
          (evalCounterPrefix next isRoot base.cells c₀ r).isSome := fun hr ↦
        evalCounterPrefix_isSome_mono next isRoot base.cells c₀ hr (by
          change (evalCounterPrefix next isRoot (fun i ↦ t.1.tile (rectStepEquiv l h i))
            c₀ ((l + 1) * h)).isSome; rw [t.2]; rfl)
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hs (Nat.le_of_lt k.2))
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hs k.2)
      have h1 : evalCounterPrefix next isRoot base.cells c₀ (k.1 + 1) =
          (evalCounterPrefix next isRoot base.cells c₀ k.1).bind
            (next (isRoot (base.cells ⟨k.1, k.2⟩))) := by simp [evalCounterPrefix, k.2]
      rw [ha, hb, Option.bind_some] at h1
      change next (isRoot (base.cells k)) (cAt k.1) = some (cAt (k.1 + 1))
      simp only [cAt, ha, hb, Option.getD_some]; exact h1.symm⟩
  let E : { s // validS s } ≃ { t // predT t } :=
    { toFun := toRect, invFun := ofRect
      left_inv := fun s ↦ Subtype.ext <| HelicoidTiling.ext <| funext fun k ↦ by
        have htr := evalCounterPrefix_of_trace s.1 s.2.2
        have hbase : (H (toRect s).1).1.cells = fun i ↦ (s.1.cells i).mapLR Prod.snd :=
          funext fun i ↦ congrArg (·.1.cells i) (H.apply_symm_apply (toBase s))
        have hlc : ((ofRect (toRect s)).1.cells k).left.1 = (s.1.cells k).left.1 := by
          dsimp only [ofRect]; rw [hbase, htr k.1 (Nat.le_of_lt k.2)]; simp [k.2]
        have hrc : ((ofRect (toRect s)).1.cells k).right.1 = (s.1.cells k).right.1 := by
          dsimp only [ofRect]; rw [hbase, htr (k.1 + 1) k.2]; dsimp only [Option.getD_some]
          split_ifs with hlt
          · exact congrArg Prod.fst (s.1.horiz_seam.prod_eq_cons k ⟨k.1 + 1, hlt⟩ rfl).symm
          · exact congrArg Prod.fst (s.1.horiz_seam.prod_last_eq k (by omega)).symm
        have hk := congrFun hbase k
        exact WangTile.ext (Prod.ext hlc (congrArg (WangTile.left (Θ := Θ) (S := S)) hk))
          (congrArg (WangTile.top (Θ := Θ) (S := S)) hk)
          (congrArg (WangTile.bottom (Θ := Θ) (S := S)) hk)
          (Prod.ext hrc (congrArg (WangTile.right (Θ := Θ) (S := S)) hk))
      right_inv := fun t ↦ Subtype.ext <| by
        have hto : toBase (ofRect t) = H t.1 := Subtype.ext <| HelicoidTiling.ext <|
          funext fun k ↦ by cases t.1.tile (rectStepEquiv l h k); rfl
        change H.symm (toBase (ofRect t)) = t.1; rw [hto, H.symm_apply_apply] }
  rw [← E.symm.sum_comp]
  conv_rhs => rw [Finset.sum_subtype (p := predT) (Finset.univ.filter predT) (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [RegionWangTiling.weight_def, HelicoidTiling.weight_def, ← (rectStepEquiv l h).prod_comp]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  let s := E.symm t; have hvalid := s.2
  have htile : (s.1.cells k).mapLR Prod.snd = t.1.tile (rectStepEquiv l h k) :=
    (congrArg (·.1.cells k) (H.apply_symm_apply (toBase s))).symm.trans
      (congrArg (·.1.tile (rectStepEquiv l h k)) (E.apply_symm_apply t))
  change rectCountHelicoidTileSets l h sharpΘ (stepCounterSet next isRoot T) k (s.1.cells k) = _
  rw [rectCountHelicoidTileSets_apply, rectCountColumnFilter_of_valid (hvalid.1.1 k) (hvalid.1.2 k)]
  simp only [stepCounterSet, htile]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd (htile ▸ hvalid.2 k) hn

private lemma rootCount_eq_sum_rectStep {Θ S : Type*} {l h : ℕ} {sharpΘ : Θ} {sharpS : S}
    (isRoot : WangTile Θ S → Bool) (t : RegionWangTiling Θ S (rectRegion (l + 1) h) sharpΘ sharpS) :
    rootCount isRoot t =
      ∑ k : Fin ((l + 1) * h), if isRoot (t.tile (rectStepEquiv l h k)) then 1 else 0 := by
  rw [rootCount_def, ← (rectStepEquiv l h).sum_comp]

private lemma countTileSet_eq_stepCounterSet {Θ S K : Type*} [Zero K] {ν : ℕ}
    (isRoot : WangTile Θ S → Bool) (T : WangTileSet Θ S K) :
    countTileSet ν isRoot T = stepCounterSet (fun b (i : Fin ν) ↦
      if b then (if h : i.1 + 1 < ν then some ⟨i.1 + 1, h⟩ else none) else some i) isRoot T := by
  funext t; simp only [countTileSet_apply, stepCounterSet]; cases isRoot (t.mapLR Prod.snd)
  · simp [Option.some.injEq, eq_comm]
  · simp only [↓reduceIte]
    by_cases hlt : t.left.1.1 + 1 < ν <;> by_cases heq : t.right.1.1 = t.left.1.1 + 1
    · simp [hlt, heq, Fin.ext_iff]
    · simp [hlt, heq, Fin.ext_iff, eq_comm]
    · exact absurd (heq ▸ t.right.1.2) hlt
    · simp [hlt, heq]

private lemma countModTileSet_eq_stepCounterSet {Θ S K : Type*} [Zero K] {ν : ℕ} (hν : 1 ≤ ν)
    (isRoot : WangTile Θ S → Bool) (T : WangTileSet Θ S K) :
    countModTileSet ν isRoot T = stepCounterSet (fun b (i : Fin ν) ↦
      if b then some ⟨(i.1 + 1) % ν, Nat.mod_lt _ hν⟩ else some i) isRoot T := by
  funext t; simp only [countModTileSet_apply, stepCounterSet]
  cases isRoot (t.mapLR Prod.snd) <;> simp [Fin.ext_iff, eq_comm]

private lemma evalCounterPrefix_exact {ν : ℕ} {Θ S : Type*} {m : ℕ} (hν : 1 ≤ ν)
    (isRoot : WangTile Θ S → Bool) (cells : Fin m → WangTile Θ S) (n : Fin ν) :
    evalCounterPrefix (fun b (i : Fin ν) ↦
        if b then (if h : i.1 + 1 < ν then some ⟨i.1 + 1, h⟩ else none) else some i)
        isRoot cells ⟨0, hν⟩ m = some n ↔
      (∑ k : Fin m, if isRoot (cells k) then 1 else 0) = n.1 := by
  let next : Bool → Fin ν → Option (Fin ν) := fun b i ↦
    if b then (if h : i.1 + 1 < ν then some ⟨i.1 + 1, h⟩ else none) else some i
  have haux : ∀ (r : ℕ) (hr : r ≤ m) (a : Fin ν),
      evalCounterPrefix next isRoot cells ⟨0, hν⟩ r = some a ↔
        a.1 = (∑ k : Fin r, if isRoot (cells ⟨k.1, Nat.lt_of_lt_of_le k.2 hr⟩) then 1 else 0) ∧
          (∑ k : Fin r, if isRoot (cells ⟨k.1, Nat.lt_of_lt_of_le k.2 hr⟩) then 1 else 0) < ν := by
    intro r; induction r with
    | zero =>
      intro _ a; simp only [evalCounterPrefix, Option.some.injEq, Fin.ext_iff,
        Finset.univ_eq_empty, Finset.sum_empty]
      exact ⟨fun h ↦ ⟨h.symm, hν⟩, fun ⟨h, _⟩ ↦ h.symm⟩
    | succ r ih =>
      intro hr a; have hrm : r < m := Nat.lt_of_succ_le hr
      simp only [evalCounterPrefix, hrm, ↓reduceDIte, Fin.sum_univ_castSucc, Fin.val_castSucc,
        Fin.val_last]
      cases hprev : evalCounterPrefix next isRoot cells ⟨0, hν⟩ r with
      | none =>
        simp only [Option.bind_none, reduceCtorEq, false_iff, not_and]; intro _ hlt
        have hlt_r : (∑ k : Fin r, if isRoot (cells ⟨k.1,
            Nat.lt_of_lt_of_le k.2 (Nat.le_of_succ_le hr)⟩) then 1 else 0) < ν := by omega
        have hs := (ih (Nat.le_of_succ_le hr) ⟨_, hlt_r⟩).mpr ⟨rfl, hlt_r⟩
        rw [hprev] at hs; cases hs
      | some b =>
        obtain ⟨hb_eq, hb_lt⟩ := (ih (Nat.le_of_succ_le hr) b).mp hprev; rw [Option.bind_some]
        by_cases hrt : isRoot (cells ⟨r, hrm⟩) = true
        · simp only [next, hrt, ↓reduceIte]; split_ifs <;>
            simp only [Option.some.injEq, Fin.ext_iff, false_iff, not_and] <;> omega
        · simp only [next, Bool.eq_false_iff.mpr hrt, Bool.false_eq_true, ↓reduceIte, add_zero,
            Option.some.injEq, Fin.ext_iff]
          exact ⟨fun h ↦ ⟨h.symm.trans hb_eq, hb_lt⟩, fun ⟨ha, _⟩ ↦ hb_eq.trans ha.symm⟩
  rw [haux m le_rfl n]; exact ⟨fun ⟨h1, _⟩ ↦ h1.symm, fun h1 ↦ ⟨h1.symm, h1 ▸ n.2⟩⟩

private lemma evalCounterPrefix_mod {ν : ℕ} {Θ S : Type*} {m : ℕ} (hν : 1 ≤ ν)
    (isRoot : WangTile Θ S → Bool) (cells : Fin m → WangTile Θ S) (r : Fin ν) :
    evalCounterPrefix
        (fun b (i : Fin ν) ↦ if b then some ⟨(i.1 + 1) % ν, Nat.mod_lt _ hν⟩ else some i)
        isRoot cells ⟨0, hν⟩ m = some r ↔
      (∑ k : Fin m, if isRoot (cells k) then 1 else 0) % ν = r.1 := by
  let next : Bool → Fin ν → Option (Fin ν) := fun b i ↦
    if b then some ⟨(i.1 + 1) % ν, Nat.mod_lt _ hν⟩ else some i
  have haux : ∀ (k : ℕ) (hk : k ≤ m), evalCounterPrefix next isRoot cells ⟨0, hν⟩ k =
      some ⟨(∑ i : Fin k, if isRoot (cells ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) then 1 else 0) % ν,
        Nat.mod_lt _ hν⟩ := fun k ↦ by
    induction k with
    | zero => intro _; simp [evalCounterPrefix, Nat.zero_mod]
    | succ k ih =>
      intro hk; have hkm : k < m := Nat.lt_of_succ_le hk
      simp only [evalCounterPrefix, hkm, ↓reduceDIte, ih (Nat.le_of_succ_le hk),
        Option.bind_some, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      by_cases hrt : isRoot (cells ⟨k, hkm⟩) = true <;> simp [next, hrt, Nat.mod_add_mod]
  rw [haux m le_rfl]; simp [Fin.ext_iff]

/-- **Exact-count helicoid restriction theorem** (Section 5.2, Example 5.1, lines 1959–1967):
contracting `rectCountHelicoidTileSets` with `countTileSet ν isRoot T` from initial state
`((0, sharpΘ), const sharpS)` evaluates at `((n, sharpΘ), const sharpS)` to the `T`-weighted
sum of all valid rectangular Wang tilings having exact root-tile count `n.1`. -/
theorem helicoidFold_countTileSet_eq {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (l h ν : ℕ) (hν : 1 ≤ ν) (sharpΘ : Θ) (sharpS : S) (isRoot : WangTile Θ S → Bool)
    (T : WangTileSet Θ S K) (n : Fin ν) :
    helicoidFold (helicoidInitialState (l := l + 1) (⟨0, hν⟩, sharpΘ) sharpS)
        (rectCountHelicoidTileSets l h sharpΘ (countTileSet ν isRoot T))
        ((n, sharpΘ), fun _ ↦ sharpS) =
      ∑ t ∈ Finset.univ.filter
        (fun t : RegionWangTiling Θ S (rectRegion (l + 1) h) sharpΘ sharpS ↦
          rootCount isRoot t = n.1), t.weight T := by
  rw [countTileSet_eq_stepCounterSet, helicoidFold_stepCounter_eq]
  refine Finset.sum_congr (Finset.ext fun t ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, rootCount_eq_sum_rectStep]
  exact evalCounterPrefix_exact hν isRoot (fun k ↦ t.tile (rectStepEquiv l h k)) n

/-- **Modulo-`ν` helicoid restriction theorem** (Section 5.2, Example 5.1, lines 1970–1977):
contracting `rectCountHelicoidTileSets` with `countModTileSet ν isRoot T` evaluates at
`((r, sharpΘ), const sharpS)` to the `T`-weighted sum of all valid rectangular Wang tilings
whose root-tile count is congruent to `r.1` modulo `ν`. -/
theorem helicoidFold_countModTileSet_eq {Θ S K : Type*} [Fintype Θ] [Fintype S] [CommSemiring K]
    (l h ν : ℕ) (hν : 1 ≤ ν) (sharpΘ : Θ) (sharpS : S) (isRoot : WangTile Θ S → Bool)
    (T : WangTileSet Θ S K) (r : Fin ν) :
    helicoidFold (helicoidInitialState (l := l + 1) (⟨0, hν⟩, sharpΘ) sharpS)
        (rectCountHelicoidTileSets l h sharpΘ (countModTileSet ν isRoot T))
        ((r, sharpΘ), fun _ ↦ sharpS) =
      ∑ t ∈ Finset.univ.filter
        (fun t : RegionWangTiling Θ S (rectRegion (l + 1) h) sharpΘ sharpS ↦
          rootCount isRoot t % ν = r.1), t.weight T := by
  rw [countModTileSet_eq_stepCounterSet hν, helicoidFold_stepCounter_eq]
  refine Finset.sum_congr (Finset.ext fun t ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, rootCount_eq_sum_rectStep]
  exact evalCounterPrefix_mod hν isRoot (fun k ↦ t.tile (rectStepEquiv l h k)) r

/-- Space complexity scaling (line 1968): augmenting the horizontal alphabet with a mod-`ν`
counter multiplies the helicoid frontier state cardinality by `ν`. -/
theorem card_helicoidCountFrontier (ν : ℕ) (Θ S : Type*) [Fintype Θ] [Fintype S] (l : ℕ) :
    Fintype.card ((Fin ν × Θ) × (Fin l → S)) = ν * (Fintype.card Θ * Fintype.card S ^ l) := by
  simp [Fintype.card_prod, Fintype.card_fin, mul_assoc]

end CountHelicoid

/-! ### Part 2b: Wang Decomposition of `{I_2, I_3}` and `{I_1, I_2, I_3}` (Example 5.1 Link) -/

section I123Decomp

/-- The 8-tile Wang decomposition of `{dominoI2, straightI3}` (`ex:I2+I3`, lines 1143–1146). -/
def i23Finset : Finset (WangTile (Fin 3) (Fin 3)) :=
  {⟨0, 0, 2, 0⟩, ⟨0, 0, 0, 2⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩,
   ⟨0, 2, 1, 0⟩, ⟨2, 0, 0, 1⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩}

lemma i23Finset_def :
    i23Finset =
      {⟨0, 0, 2, 0⟩, ⟨0, 0, 0, 2⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩,
       ⟨0, 2, 1, 0⟩, ⟨2, 0, 0, 1⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩} := by rfl

/-- Unweighted tile set for `{dominoI2, straightI3}` over `Fin 3 × Fin 3` (`0 = ♯`). -/
def i23Tiles : Set (WangTile (Fin 3) (Fin 3)) := (i23Finset : Set _)
lemma i23Tiles_def : i23Tiles = (i23Finset : Set (WangTile (Fin 3) (Fin 3))) := by rfl

/-- Unweighted tile set for `{monoI1, dominoI2, straightI3}` (Proposition 4.2). -/
def i123Tiles : Set (WangTile (Fin 3) (Fin 3)) := insert ⟨0, 0, 0, 0⟩ i23Tiles
lemma i123Tiles_def : i123Tiles = insert ⟨0, 0, 0, 0⟩ i23Tiles := by rfl

/-- Root-tile predicate for `i123Tiles`: matches the 4 root tiles of `I_2` and `I_3`, excluding
the monomino `⟨0, 0, 0, 0⟩` and all branch tiles. -/
def isRootI123 (t : WangTile (Fin 3) (Fin 3)) : Bool :=
  decide (t.left = 0 ∧ t.top = 0 ∧ (t.bottom ≠ 0 ∨ t.right ≠ 0))
@[simp, grind =] lemma isRootI123_apply (t : WangTile (Fin 3) (Fin 3)) :
    isRootI123 t = decide (t.left = 0 ∧ t.top = 0 ∧ (t.bottom ≠ 0 ∨ t.right ≠ 0)) := by rfl

/-- Canonical horizontal domino `{(0, 0), (1, 0)}`. -/
def horizDomino : Finset (ℤ × ℤ) := {(0, 0), (1, 0)}
lemma horizDomino_def : horizDomino = {(0, 0), (1, 0)} := by rfl
@[simp] lemma mem_horizDomino {w : ℤ × ℤ} : w ∈ horizDomino ↔ w = (0, 0) ∨ w = (1, 0) := by
  simp [horizDomino]
@[simp] lemma card_horizDomino : horizDomino.card = 2 := by decide

/-- Canonical horizontal straight tromino `{(0, 0), (1, 0), (2, 0)}`. -/
def horizStraight : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (2, 0)}
lemma horizStraight_def : horizStraight = {(0, 0), (1, 0), (2, 0)} := by rfl
@[simp] lemma mem_horizStraight {w : ℤ × ℤ} :
    w ∈ horizStraight ↔ w = (0, 0) ∨ w = (1, 0) ∨ w = (2, 0) := by
  simp [horizStraight]
@[simp] lemma card_horizStraight : horizStraight.card = 3 := by decide

private lemma rotCongruent_i23_iff {P : Finset (ℤ × ℤ)} (hnorm : normalizePoly P = P) :
    (∃ Q ∈ ({dominoI2, straightI3} : Set (Finset (ℤ × ℤ))), RotCongruent Q P) ↔
      P = dominoI2 ∨ P = straightI3 ∨ P = horizDomino ∨ P = horizStraight := by
  have hd : rotOrientations dominoI2 = {dominoI2, horizDomino} := by
    rw [show dominoI2 = ([(0, 0), (0, 1)] : List (ℤ × ℤ)).toFinset by decide,
      ← toFinset_normOrientList]; decide
  have hs : rotOrientations straightI3 = {straightI3, horizStraight} := by
    rw [show straightI3 = ([(0, 0), (0, 1), (0, 2)] : List (ℤ × ℤ)).toFinset by decide,
      ← toFinset_normOrientList]; decide
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    rotCongruent_iff_mem_rotOrientations, hnorm, hd, hs, Finset.mem_insert, Finset.mem_singleton]
  tauto

private lemma min_coord_eq_zero_of_norm {P : Finset (ℤ × ℤ)} (hP : P.Nonempty)
    (hnorm : normalizePoly P = P) :
    (P.image Prod.fst).min' (hP.image Prod.fst) = 0 ∧
      (P.image Prod.snd).min' (hP.image Prod.snd) = 0 := by
  let mx := (P.image Prod.fst).min' (hP.image Prod.fst)
  let my := (P.image Prod.snd).min' (hP.image Prod.snd)
  obtain ⟨u₁, hu₁, _⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hP.image Prod.fst))
  obtain ⟨u₂, hu₂, _⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hP.image Prod.snd))
  have hm : ∀ u ∈ P, u + (-mx, -my) ∈ P := fun u hu ↦ by
    rw [← hnorm, normalizePoly_def, dite_eq_left_of_eq_true (eq_true hP)]
    exact Finset.mem_map.mpr ⟨u, hu, rfl⟩
  have hle1 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst (hm u₁ hu₁))
  have hle2 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.snd (hm u₂ hu₂))
  have hu₁' := hu₁; rw [← hnorm, normalizePoly_def, dite_eq_left_of_eq_true (eq_true hP)] at hu₁'
  obtain ⟨w₁, hw₁, hw₁eq⟩ := Finset.mem_map.mp hu₁'
  have hge1 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst hw₁)
  have hu₂' := hu₂; rw [← hnorm, normalizePoly_def, dite_eq_left_of_eq_true (eq_true hP)] at hu₂'
  obtain ⟨w₂, hw₂, hw₂eq⟩ := Finset.mem_map.mp hu₂'
  have hge2 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.snd hw₂)
  have hfw1 := congrArg Prod.fst hw₁eq; have hfw2 := congrArg Prod.snd hw₂eq
  dsimp at hfw1 hfw2 hle1 hle2; omega

private lemma glue_adj_v {P : Finset (ℤ × ℤ)} {t : RegionWangTiling (Fin 3) (Fin 3) P 0 0}
    {a b : P} (hb : b.1 = (a.1.1, a.1.2 + 1)) (hn : (t.tile a).top ≠ 0) :
    (glueGraph t).Adj a b := glueGraph_adj.mpr (Or.inr (Or.inr (Or.inl ⟨hb, hn⟩)))

private lemma glue_adj_h {P : Finset (ℤ × ℤ)} {t : RegionWangTiling (Fin 3) (Fin 3) P 0 0}
    {a b : P} (hb : b.1 = (a.1.1 + 1, a.1.2)) (hn : (t.tile a).right ≠ 0) :
    (glueGraph t).Adj a b := glueGraph_adj.mpr (Or.inl ⟨hb, hn⟩)

private def reindexIrred {P Q : Finset (ℤ × ℤ)} (h : P = Q)
    (t : IrreducibleWangTiling (Fin 3) (Fin 3) P 0 0) :
    IrreducibleWangTiling (Fin 3) (Fin 3) Q 0 0 := by subst h; exact t

private lemma reindexIrred_tile {P Q : Finset (ℤ × ℤ)} (h : P = Q)
    (t : IrreducibleWangTiling (Fin 3) (Fin 3) P 0 0) (u : Q) :
    (reindexIrred h t).1.tile u = t.1.tile ⟨u.1, h ▸ u.2⟩ := by subst h; rfl

private noncomputable def mkI23V2 : IrreducibleWangTiling (Fin 3) (Fin 3) dominoI2 0 0 :=
  let t0 : RegionWangTiling (Fin 3) (Fin 3) dominoI2 0 0 :=
    { tile := fun u ↦ if u.1.2 = 0 then ⟨0, 1, 0, 0⟩ else ⟨0, 0, 1, 0⟩
      match_right := by decide, match_top := by decide, bdry_left := by decide
      bdry_right := by decide, bdry_top := by decide, bdry_bottom := by decide }
  ⟨t0, isNOmino_dominoI2.isPolyomino.nonempty,
    (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨(0, 0), by decide⟩, fun b ↦ by
      have hb := b.2; simp only [dominoI2_def, mem_iOmino] at hb
      rcases (by omega : b.1.2 = 0 ∨ b.1.2 = 1) with hy | hy
      · rw [show b = ⟨(0, 0), by decide⟩ from Subtype.ext (Prod.ext hb.1 hy)]
      · rw [show b = ⟨(0, 1), by decide⟩ from Subtype.ext (Prod.ext hb.1 hy)]
        exact (glue_adj_v rfl (by decide)).reachable⟩⟩

private noncomputable def mkI23V3 : IrreducibleWangTiling (Fin 3) (Fin 3) straightI3 0 0 :=
  let t0 : RegionWangTiling (Fin 3) (Fin 3) straightI3 0 0 :=
    { tile := fun u ↦
        if u.1.2 = 0 then ⟨0, 1, 0, 0⟩ else if u.1.2 = 1 then ⟨0, 2, 1, 0⟩ else ⟨0, 0, 2, 0⟩
      match_right := by decide, match_top := by decide, bdry_left := by decide
      bdry_right := by decide, bdry_top := by decide, bdry_bottom := by decide }
  ⟨t0, isNOmino_straightI3.isPolyomino.nonempty,
    (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨(0, 0), by decide⟩, fun b ↦ by
      have hb := b.2; simp only [straightI3_def, mem_iOmino] at hb
      have h01 : (glueGraph t0).Adj ⟨(0, 0), by decide⟩ ⟨(0, 1), by decide⟩ :=
        glue_adj_v rfl (by decide)
      rcases (by omega : b.1.2 = 0 ∨ b.1.2 = 1 ∨ b.1.2 = 2) with hy | hy | hy
      · rw [show b = ⟨(0, 0), by decide⟩ from Subtype.ext (Prod.ext hb.1 hy)]
      · rw [show b = ⟨(0, 1), by decide⟩ from Subtype.ext (Prod.ext hb.1 hy)]; exact h01.reachable
      · rw [show b = ⟨(0, 2), by decide⟩ from Subtype.ext (Prod.ext hb.1 hy)]
        exact h01.reachable.trans (glue_adj_v rfl (by decide)).reachable⟩⟩

private noncomputable def mkI23H2 : IrreducibleWangTiling (Fin 3) (Fin 3) horizDomino 0 0 :=
  let t0 : RegionWangTiling (Fin 3) (Fin 3) horizDomino 0 0 :=
    { tile := fun u ↦ if u.1.1 = 0 then ⟨0, 0, 0, 1⟩ else ⟨1, 0, 0, 0⟩
      match_right := by decide, match_top := by decide, bdry_left := by decide
      bdry_right := by decide, bdry_top := by decide, bdry_bottom := by decide }
  ⟨t0, ⟨(0, 0), by decide⟩,
    (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨(0, 0), by decide⟩, fun b ↦ by
      have hb := b.2; simp only [horizDomino, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with h | h
      · rw [show b = ⟨(0, 0), by decide⟩ from Subtype.ext h]
      · rw [show b = ⟨(1, 0), by decide⟩ from Subtype.ext h]
        exact (glue_adj_h rfl (by decide)).reachable⟩⟩

private noncomputable def mkI23H3 : IrreducibleWangTiling (Fin 3) (Fin 3) horizStraight 0 0 :=
  let t0 : RegionWangTiling (Fin 3) (Fin 3) horizStraight 0 0 :=
    { tile := fun u ↦
        if u.1.1 = 0 then ⟨0, 0, 0, 2⟩ else if u.1.1 = 1 then ⟨2, 0, 0, 1⟩ else ⟨1, 0, 0, 0⟩
      match_right := by decide, match_top := by decide, bdry_left := by decide
      bdry_right := by decide, bdry_top := by decide, bdry_bottom := by decide }
  ⟨t0, ⟨(0, 0), by decide⟩,
    (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨(0, 0), by decide⟩, fun b ↦ by
      have hb := b.2; simp only [horizStraight, Finset.mem_insert, Finset.mem_singleton] at hb
      have h01 : (glueGraph t0).Adj ⟨(0, 0), by decide⟩ ⟨(1, 0), by decide⟩ :=
        glue_adj_h rfl (by decide)
      rcases hb with h | h | h
      · rw [show b = ⟨(0, 0), by decide⟩ from Subtype.ext h]
      · rw [show b = ⟨(1, 0), by decide⟩ from Subtype.ext h]; exact h01.reachable
      · rw [show b = ⟨(2, 0), by decide⟩ from Subtype.ext h]
        exact h01.reachable.trans (glue_adj_h rfl (by decide)).reachable⟩⟩

private lemma i23_vh : ∀ t ∈ i23Finset,
    (t.left = 0 ∧ t.right = 0) ∨ (t.top = 0 ∧ t.bottom = 0) := by decide
private lemma i23_v0 : ∀ t ∈ i23Finset, t.left = 0 → t.right = 0 → t.bottom = 0 →
    t = ⟨0, 1, 0, 0⟩ := by decide
private lemma i23_v1 : ∀ t ∈ i23Finset, t.left = 0 → t.right = 0 → t.bottom = 1 →
    t = ⟨0, 0, 1, 0⟩ ∨ t = ⟨0, 2, 1, 0⟩ := by decide
private lemma i23_v2 : ∀ t ∈ i23Finset, t.left = 0 → t.right = 0 → t.bottom = 2 →
    t = ⟨0, 0, 2, 0⟩ := by decide
private lemma i23_h0 : ∀ t ∈ i23Finset, t.top = 0 → t.bottom = 0 → t.left = 0 →
    t = ⟨0, 0, 0, 1⟩ ∨ t = ⟨0, 0, 0, 2⟩ := by decide
private lemma i23_h1 : ∀ t ∈ i23Finset, t.top = 0 → t.bottom = 0 → t.left = 1 →
    t = ⟨1, 0, 0, 0⟩ := by decide
private lemma i23_h2 : ∀ t ∈ i23Finset, t.top = 0 → t.bottom = 0 → t.left = 2 →
    t = ⟨2, 0, 0, 1⟩ := by decide

private lemma i23_vert_or_horiz {P : Finset (ℤ × ℤ)}
    (t : IrreducibleWangTiling (Fin 3) (Fin 3) P 0 0) (ht : ∀ u : P, t.1.tile u ∈ i23Tiles) :
    (∀ u : P, (t.1.tile u).left = 0 ∧ (t.1.tile u).right = 0) ∨
      (∀ u : P, (t.1.tile u).top = 0 ∧ (t.1.tile u).bottom = 0) := by
  have hm : ∀ {a b : WangTile (Fin 3) (Fin 3)}, a ∈ i23Finset → b ∈ i23Finset →
      (a.right = b.left ∧ a.right ≠ 0) ∨ (a.top = b.bottom ∧ a.top ≠ 0) →
      ((a.left = 0 ∧ a.right = 0) ↔ (b.left = 0 ∧ b.right = 0)) := fun ha hb h ↦ by
    rcases h with ⟨heq, hn⟩ | ⟨heq, hn⟩
    · exact iff_of_false (fun h ↦ hn h.2) (fun h ↦ hn (heq.trans h.1))
    · exact iff_of_true ((i23_vh _ ha).resolve_right fun h ↦ hn h.1)
        ((i23_vh _ hb).resolve_right fun h ↦ hn (heq.trans h.2))
  have hadj : ∀ {a b : P}, (glueGraph t.1).Adj a b →
      (((t.1.tile a).left = 0 ∧ (t.1.tile a).right = 0) ↔
       ((t.1.tile b).left = 0 ∧ (t.1.tile b).right = 0)) := fun {a b} hab ↦ by
    rcases glueGraph_adj.mp hab with ⟨h, hn⟩ | ⟨h, hn⟩ | ⟨h, hn⟩ | ⟨h, hn⟩
    · exact hm (ht a) (ht b) (Or.inl ⟨t.1.match_right a b h, hn⟩)
    · exact (hm (ht b) (ht a) (Or.inl ⟨t.1.match_right b a h, hn⟩)).symm
    · exact hm (ht a) (ht b) (Or.inr ⟨t.1.match_top a b h, hn⟩)
    · exact (hm (ht b) (ht a) (Or.inr ⟨t.1.match_top b a h, hn⟩)).symm
  obtain ⟨u₀, hu₀⟩ := t.2.1
  have hreach : ∀ a b : P, (glueGraph t.1).Reachable a b →
      (((t.1.tile a).left = 0 ∧ (t.1.tile a).right = 0) ↔
       ((t.1.tile b).left = 0 ∧ (t.1.tile b).right = 0)) := fun a b h ↦ by
    obtain ⟨p⟩ := h
    induction p with | nil => exact Iff.rfl | cons had _ ih => exact (hadj had).trans ih
  rcases i23_vh (t.1.tile ⟨u₀, hu₀⟩) (ht ⟨u₀, hu₀⟩) with h0 | h0
  · exact Or.inl fun u ↦ (hreach ⟨u₀, hu₀⟩ u (t.2.2 _ _)).mp h0
  · exact Or.inr fun u ↦ (i23_vh (t.1.tile u) (ht u)).resolve_left fun hu ↦ by
      have h1 := (hreach ⟨u₀, hu₀⟩ u (t.2.2 _ _)).mpr hu
      have hz : t.1.tile ⟨u₀, hu₀⟩ = ⟨0, 0, 0, 0⟩ := WangTile.ext h1.1 h0.1 h0.2 h1.2
      exact (by decide : (⟨0, 0, 0, 0⟩ : WangTile (Fin 3) (Fin 3)) ∉ i23Finset)
        (hz ▸ ht ⟨u₀, hu₀⟩)

private lemma closed_of_vert_adj {P S₀ : Finset (ℤ × ℤ)}
    (t : IrreducibleWangTiling (Fin 3) (Fin 3) P 0 0) (hsub : S₀ ⊆ P) (hne : S₀.Nonempty)
    (hv : ∀ a : P, (t.1.tile a).left = 0 ∧ (t.1.tile a).right = 0)
    (ht : ∀ a : P, a.1 ∈ S₀ → (t.1.tile a).top ≠ 0 → (a.1.1, a.1.2 + 1) ∈ S₀)
    (hb : ∀ a : P, a.1 ∈ S₀ → (t.1.tile a).bottom ≠ 0 → (a.1.1, a.1.2 - 1) ∈ S₀) :
    P = S₀ :=
  eq_of_closed_glueGraph t hsub hne fun a _ ha hadj ↦ by
    rcases glueGraph_adj_iff_tile.mp hadj with ⟨_, hn⟩ | ⟨_, hn⟩ | ⟨h, hn⟩ | ⟨h, hn⟩
    · exact absurd (hv a).2 hn
    · exact absurd (hv a).1 hn
    · exact h ▸ ht a ha hn
    · exact h ▸ hb a ha hn

private lemma closed_of_horiz_adj {P S₀ : Finset (ℤ × ℤ)}
    (t : IrreducibleWangTiling (Fin 3) (Fin 3) P 0 0) (hsub : S₀ ⊆ P) (hne : S₀.Nonempty)
    (hh : ∀ a : P, (t.1.tile a).top = 0 ∧ (t.1.tile a).bottom = 0)
    (hr : ∀ a : P, a.1 ∈ S₀ → (t.1.tile a).right ≠ 0 → (a.1.1 + 1, a.1.2) ∈ S₀)
    (hl : ∀ a : P, a.1 ∈ S₀ → (t.1.tile a).left ≠ 0 → (a.1.1 - 1, a.1.2) ∈ S₀) :
    P = S₀ :=
  eq_of_closed_glueGraph t hsub hne fun a _ ha hadj ↦ by
    rcases glueGraph_adj_iff_tile.mp hadj with ⟨h, hn⟩ | ⟨h, hn⟩ | ⟨_, hn⟩ | ⟨_, hn⟩
    · exact h ▸ hr a ha hn
    · exact h ▸ hl a ha hn
    · exact absurd (hh a).1 hn
    · exact absurd (hh a).2 hn

private lemma i23_classify_vert {P : Finset (ℤ × ℤ)} (hP : P.Nonempty)
    (hPnorm : normalizePoly P = P) (t : IrreducibleWangTiling (Fin 3) (Fin 3) P 0 0)
    (ht : ∀ u : P, t.1.tile u ∈ i23Tiles)
    (hv : ∀ u : P, (t.1.tile u).left = 0 ∧ (t.1.tile u).right = 0) :
    (P = dominoI2 ∧ ∀ u : P, t.1.tile u = if u.1.2 = 0 then ⟨0, 1, 0, 0⟩ else ⟨0, 0, 1, 0⟩) ∨
    (P = straightI3 ∧ ∀ u : P, t.1.tile u =
      if u.1.2 = 0 then ⟨0, 1, 0, 0⟩ else if u.1.2 = 1 then ⟨0, 2, 1, 0⟩ else ⟨0, 0, 2, 0⟩) := by
  obtain ⟨hmx0, hmy0⟩ := min_coord_eq_zero_of_norm hP hPnorm
  obtain ⟨u0, hu0, hu0x⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hP.image Prod.fst))
  obtain ⟨v0, hv0, hv0y⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hP.image Prod.snd))
  have hx_eq : ∀ a b : P, a.1.1 = b.1.1 := fun a b ↦ by
    obtain ⟨p⟩ := t.2.2 a b; induction p with | nil => rfl | cons h _ ih =>
      refine Eq.trans ?_ ih
      rcases glueGraph_adj.mp h with ⟨_, hn⟩ | ⟨_, hn⟩ | ⟨hb, _⟩ | ⟨hb, _⟩ <;>
        first | exact absurd (hv _).2 hn | rw [hb]
  have h00 : (0, 0) ∈ P := (Prod.ext ((hx_eq ⟨v0, hv0⟩ ⟨u0, hu0⟩).trans (hu0x.trans hmx0))
    (hv0y.trans hmy0) : v0 = (0, 0)) ▸ hv0
  let p0 : P := ⟨(0, 0), h00⟩
  have ht0 : t.1.tile p0 = ⟨0, 1, 0, 0⟩ := i23_v0 _ (ht p0) (hv p0).1 (hv p0).2
    (t.1.bdry_bottom p0 fun hm ↦ by
      have := Finset.min'_le (P.image Prod.snd) (-1) (Finset.mem_image.mpr ⟨_, hm, rfl⟩); omega)
  have h01 : (0, 1) ∈ P := by_contradiction fun hn ↦ by
    have h := (congrArg WangTile.top ht0).symm.trans (t.1.bdry_top p0 hn); revert h; decide
  let p1 : P := ⟨(0, 1), h01⟩
  rcases i23_v1 _ (ht p1) (hv p1).1 (hv p1).2
      ((t.1.match_top p0 p1 rfl).symm.trans (congrArg WangTile.top ht0)) with ht1 | ht1
  · have hPS₀ : P = dominoI2 := closed_of_vert_adj t
      (fun z hz ↦ by
        rw [dominoI2_def, mem_iOmino] at hz
        exact (by omega : z.2 = 0 ∨ z.2 = 1).elim
          (fun h ↦ (Prod.ext hz.1 h : z = (0, 0)) ▸ h00)
          (fun h ↦ (Prod.ext hz.1 h : z = (0, 1)) ▸ h01))
      ⟨(0, 0), by decide⟩ hv
      (fun a ha h ↦ by
        rw [dominoI2_def, mem_iOmino] at ha; by_cases hl : a.1.2 = 1
        · rw [show a = p1 from Subtype.ext (Prod.ext ha.1 hl), ht1] at h; exact absurd rfl h
        · rw [show a.1 = (0, 0) from Prod.ext ha.1 (by omega)]; decide)
      (fun a ha h ↦ by
        rw [dominoI2_def, mem_iOmino] at ha; by_cases h0 : a.1.2 = 0
        · rw [show a = p0 from Subtype.ext (Prod.ext ha.1 h0), ht0] at h; exact absurd rfl h
        · rw [show a.1 = (0, 1) from Prod.ext ha.1 (by omega)]; decide)
    refine Or.inl ⟨hPS₀, fun u ↦ ?_⟩
    have hu : u.1 ∈ dominoI2 := hPS₀ ▸ u.2; rw [dominoI2_def, mem_iOmino] at hu
    rcases (by omega : u.1.2 = 0 ∨ u.1.2 = 1) with h | h <;>
      [rw [show u = p0 from Subtype.ext (Prod.ext hu.1 h), ht0];
       rw [show u = p1 from Subtype.ext (Prod.ext hu.1 h), ht1]] <;> simp [p0, p1]
  · have h02 : (0, 2) ∈ P := by_contradiction fun hn ↦ by
      have h := (congrArg WangTile.top ht1).symm.trans (t.1.bdry_top p1 hn); revert h; decide
    let p2 : P := ⟨(0, 2), h02⟩
    have ht2 : t.1.tile p2 = ⟨0, 0, 2, 0⟩ := i23_v2 _ (ht p2) (hv p2).1 (hv p2).2
      ((t.1.match_top p1 p2 rfl).symm.trans (congrArg WangTile.top ht1))
    have hPS₀ : P = straightI3 := closed_of_vert_adj t
      (fun z hz ↦ by
        rw [straightI3_def, mem_iOmino] at hz
        rcases (by omega : z.2 = 0 ∨ z.2 = 1 ∨ z.2 = 2) with h | h | h <;>
          [exact (Prod.ext hz.1 h : z = (0, 0)) ▸ h00;
           exact (Prod.ext hz.1 h : z = (0, 1)) ▸ h01;
           exact (Prod.ext hz.1 h : z = (0, 2)) ▸ h02])
      ⟨(0, 0), by decide⟩ hv
      (fun a ha h ↦ by
        rw [straightI3_def, mem_iOmino] at ha; by_cases hl : a.1.2 = 2
        · rw [show a = p2 from Subtype.ext (Prod.ext ha.1 hl), ht2] at h; exact absurd rfl h
        · rw [straightI3_def, mem_iOmino]; omega)
      (fun a ha h ↦ by
        rw [straightI3_def, mem_iOmino] at ha; by_cases h0 : a.1.2 = 0
        · rw [show a = p0 from Subtype.ext (Prod.ext ha.1 h0), ht0] at h; exact absurd rfl h
        · rw [straightI3_def, mem_iOmino]; omega)
    refine Or.inr ⟨hPS₀, fun u ↦ ?_⟩
    have hu : u.1 ∈ straightI3 := hPS₀ ▸ u.2; rw [straightI3_def, mem_iOmino] at hu
    rcases (by omega : u.1.2 = 0 ∨ u.1.2 = 1 ∨ u.1.2 = 2) with h | h | h <;>
      [rw [show u = p0 from Subtype.ext (Prod.ext hu.1 h), ht0];
       rw [show u = p1 from Subtype.ext (Prod.ext hu.1 h), ht1];
       rw [show u = p2 from Subtype.ext (Prod.ext hu.1 h), ht2]] <;> simp [p0, p1, p2]

private lemma i23_classify_horiz {P : Finset (ℤ × ℤ)} (hP : P.Nonempty)
    (hPnorm : normalizePoly P = P) (t : IrreducibleWangTiling (Fin 3) (Fin 3) P 0 0)
    (ht : ∀ u : P, t.1.tile u ∈ i23Tiles)
    (hh : ∀ u : P, (t.1.tile u).top = 0 ∧ (t.1.tile u).bottom = 0) :
    (P = horizDomino ∧ ∀ u : P, t.1.tile u = if u.1.1 = 0 then ⟨0, 0, 0, 1⟩ else ⟨1, 0, 0, 0⟩) ∨
    (P = horizStraight ∧ ∀ u : P, t.1.tile u =
      if u.1.1 = 0 then ⟨0, 0, 0, 2⟩ else if u.1.1 = 1 then ⟨2, 0, 0, 1⟩ else ⟨1, 0, 0, 0⟩) := by
  obtain ⟨hmx0, hmy0⟩ := min_coord_eq_zero_of_norm hP hPnorm
  obtain ⟨u0, hu0, hu0x⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hP.image Prod.fst))
  obtain ⟨v0, hv0, hv0y⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hP.image Prod.snd))
  have hy_eq : ∀ a b : P, a.1.2 = b.1.2 := fun a b ↦ by
    obtain ⟨p⟩ := t.2.2 a b; induction p with | nil => rfl | cons h _ ih =>
      refine Eq.trans ?_ ih
      rcases glueGraph_adj.mp h with ⟨hb, _⟩ | ⟨hb, _⟩ | ⟨_, hn⟩ | ⟨_, hn⟩ <;>
        first | exact absurd (hh _).1 hn | rw [hb]
  have h00 : (0, 0) ∈ P := (Prod.ext (hu0x.trans hmx0)
    ((hy_eq ⟨u0, hu0⟩ ⟨v0, hv0⟩).trans (hv0y.trans hmy0)) : u0 = (0, 0)) ▸ hu0
  let p0 : P := ⟨(0, 0), h00⟩
  have hleft0 : (t.1.tile p0).left = 0 := t.1.bdry_left p0 fun hm ↦ by
    have := Finset.min'_le (P.image Prod.fst) (-1) (Finset.mem_image.mpr ⟨_, hm, rfl⟩); omega
  rcases i23_h0 _ (ht p0) (hh p0).1 (hh p0).2 hleft0 with ht0 | ht0
  · have h10 : (1, 0) ∈ P := by_contradiction fun hn ↦ by
      have h := (congrArg WangTile.right ht0).symm.trans (t.1.bdry_right p0 hn); revert h; decide
    let p1 : P := ⟨(1, 0), h10⟩
    have ht1 : t.1.tile p1 = ⟨1, 0, 0, 0⟩ := i23_h1 _ (ht p1) (hh p1).1 (hh p1).2
      ((t.1.match_right p0 p1 rfl).symm.trans (congrArg WangTile.right ht0))
    have hPS₀ : P = horizDomino := closed_of_horiz_adj t
      (fun z hz ↦ by
        simp only [horizDomino, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> [exact h00; exact h10])
      ⟨(0, 0), by decide⟩ hh
      (fun a ha h ↦ by
        simp only [horizDomino, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ha | ha
        · rw [ha]; decide
        · rw [show a = p1 from Subtype.ext ha, ht1] at h; exact absurd rfl h)
      (fun a ha h ↦ by
        simp only [horizDomino, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ha | ha
        · rw [show a = p0 from Subtype.ext ha, ht0] at h; exact absurd rfl h
        · rw [ha]; decide)
    refine Or.inl ⟨hPS₀, fun u ↦ ?_⟩
    have hu : u.1 ∈ horizDomino := hPS₀ ▸ u.2
    simp only [horizDomino, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with h | h <;>
      [rw [show u = p0 from Subtype.ext h, ht0]; rw [show u = p1 from Subtype.ext h, ht1]] <;>
      simp [p0, p1]
  · have h10 : (1, 0) ∈ P := by_contradiction fun hn ↦ by
      have h := (congrArg WangTile.right ht0).symm.trans (t.1.bdry_right p0 hn); revert h; decide
    let p1 : P := ⟨(1, 0), h10⟩
    have ht1 : t.1.tile p1 = ⟨2, 0, 0, 1⟩ := i23_h2 _ (ht p1) (hh p1).1 (hh p1).2
      ((t.1.match_right p0 p1 rfl).symm.trans (congrArg WangTile.right ht0))
    have h20 : (2, 0) ∈ P := by_contradiction fun hn ↦ by
      have h := (congrArg WangTile.right ht1).symm.trans (t.1.bdry_right p1 hn); revert h; decide
    let p2 : P := ⟨(2, 0), h20⟩
    have ht2 : t.1.tile p2 = ⟨1, 0, 0, 0⟩ := i23_h1 _ (ht p2) (hh p2).1 (hh p2).2
      ((t.1.match_right p1 p2 rfl).symm.trans (congrArg WangTile.right ht1))
    have hPS₀ : P = horizStraight := closed_of_horiz_adj t
      (fun z hz ↦ by
        simp only [horizStraight, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> [exact h00; exact h10; exact h20])
      ⟨(0, 0), by decide⟩ hh
      (fun a ha h ↦ by
        simp only [horizStraight, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ha | ha | ha
        · rw [ha]; decide
        · rw [ha]; decide
        · rw [show a = p2 from Subtype.ext ha, ht2] at h; exact absurd rfl h)
      (fun a ha h ↦ by
        simp only [horizStraight, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ha | ha | ha
        · rw [show a = p0 from Subtype.ext ha, ht0] at h; exact absurd rfl h
        · rw [ha]; decide
        · rw [ha]; decide)
    refine Or.inr ⟨hPS₀, fun u ↦ ?_⟩
    have hu : u.1 ∈ horizStraight := hPS₀ ▸ u.2
    simp only [horizStraight, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with h | h | h <;>
      [rw [show u = p0 from Subtype.ext h, ht0]; rw [show u = p1 from Subtype.ext h, ht1];
       rw [show u = p2 from Subtype.ext h, ht2]] <;> simp [p0, p1, p2]

private lemma i23_classify_norm {P : Finset (ℤ × ℤ)} (hP : P.Nonempty)
    (hPnorm : normalizePoly P = P) (t : IrreducibleWangTiling (Fin 3) (Fin 3) P 0 0)
    (ht : ∀ u : P, t.1.tile u ∈ i23Tiles) :
    (P = dominoI2 ∧ ∀ u : P, t.1.tile u = if u.1.2 = 0 then ⟨0, 1, 0, 0⟩ else ⟨0, 0, 1, 0⟩) ∨
    (P = straightI3 ∧ ∀ u : P, t.1.tile u =
      if u.1.2 = 0 then ⟨0, 1, 0, 0⟩ else if u.1.2 = 1 then ⟨0, 2, 1, 0⟩ else ⟨0, 0, 2, 0⟩) ∨
    (P = horizDomino ∧ ∀ u : P, t.1.tile u = if u.1.1 = 0 then ⟨0, 0, 0, 1⟩ else ⟨1, 0, 0, 0⟩) ∨
    (P = horizStraight ∧ ∀ u : P, t.1.tile u =
      if u.1.1 = 0 then ⟨0, 0, 0, 2⟩ else if u.1.1 = 1 then ⟨2, 0, 0, 1⟩ else ⟨1, 0, 0, 0⟩) := by
  rcases i23_vert_or_horiz t ht with hv | hh
  · exact (i23_classify_vert hP hPnorm t ht hv).elim Or.inl (Or.inr ∘ Or.inl)
  · exact (i23_classify_horiz hP hPnorm t ht hh).elim (Or.inr ∘ Or.inr ∘ Or.inl)
      (Or.inr ∘ Or.inr ∘ Or.inr)

private lemma mkI23V2_mem : ∀ u : dominoI2, mkI23V2.1.tile u ∈ i23Tiles := fun u ↦ by
  simp only [i23Tiles, Finset.mem_coe]; revert u; decide
private lemma mkI23V3_mem : ∀ u : straightI3, mkI23V3.1.tile u ∈ i23Tiles := fun u ↦ by
  simp only [i23Tiles, Finset.mem_coe]; revert u; decide
private lemma mkI23H2_mem : ∀ u : horizDomino, mkI23H2.1.tile u ∈ i23Tiles := fun u ↦ by
  simp only [i23Tiles, Finset.mem_coe]; revert u; decide
private lemma mkI23H3_mem : ∀ u : horizStraight, mkI23H3.1.tile u ∈ i23Tiles := fun u ↦ by
  simp only [i23Tiles, Finset.mem_coe]; revert u; decide

/-- `i23Tiles` is a valid unweighted Wang decomposition of `{dominoI2, straightI3}`
(Example `ex:I2+I3`, lines 1138–1146). -/
theorem isWangDecomposition_i23Tiles :
    IsWangDecomposition 0 0 i23Tiles {dominoI2, straightI3} := by
  refine isWangDecomposition_of_normalized fun P hP hPnorm ↦ ?_
  rw [rotCongruent_i23_iff hPnorm]; constructor
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨mkI23V2, mkI23V2_mem, fun t ht ↦ ?_⟩
      rcases i23_classify_norm hP hPnorm t ht with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        first | exact Subtype.ext (RegionWangTiling.ext (funext h)) | exact absurd h (by decide)
    · refine ⟨mkI23V3, mkI23V3_mem, fun t ht ↦ ?_⟩
      rcases i23_classify_norm hP hPnorm t ht with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        first | exact Subtype.ext (RegionWangTiling.ext (funext h)) | exact absurd h (by decide)
    · refine ⟨mkI23H2, mkI23H2_mem, fun t ht ↦ ?_⟩
      rcases i23_classify_norm hP hPnorm t ht with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;>
        first | exact Subtype.ext (RegionWangTiling.ext (funext h)) | exact absurd h (by decide)
    · refine ⟨mkI23H3, mkI23H3_mem, fun t ht ↦ ?_⟩
      rcases i23_classify_norm hP hPnorm t ht with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;>
        first | exact Subtype.ext (RegionWangTiling.ext (funext h)) | exact absurd h (by decide)
  · intro hn t ht
    rcases i23_classify_norm hP hPnorm t ht with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      exact hn (by tauto)

/-- `i123Tiles` is a valid unweighted Wang decomposition of `{monoI1, dominoI2, straightI3}`. -/
theorem isWangDecomposition_i123Tiles :
    IsWangDecomposition 0 0 i123Tiles {monoI1, dominoI2, straightI3} := by
  simpa [i123Tiles] using isWangDecomposition_i23Tiles.insert_monoI1

private lemma part_tile_congr' {R : Finset (ℤ × ℤ)} {π : Finpartition R}
    (f : (P : π.parts) → IrreducibleWangTiling (Fin 3) (Fin 3) P.1 0 0)
    {P Q : π.parts} (hPQ : P.1 = Q.1) (u : P.1) (v : Q.1) (huv : u.1 = v.1) :
    (f P).1.tile u = (f Q).1.tile v := by
  have hsub : P = Q := Subtype.ext hPQ; subst hsub; congr 1; exact Subtype.ext huv

private def glueI123 {R : Finset (ℤ × ℤ)} (π : Finpartition R)
    (f : (P : π.parts) → IrreducibleWangTiling (Fin 3) (Fin 3) P.1 0 0) :
    RegionWangTiling (Fin 3) (Fin 3) R 0 0 where
  tile p := (f ⟨π.part p.1, π.part_mem.mpr p.2⟩).1.tile ⟨p.1, π.mem_part p.2⟩
  match_right p q hq := by
    let P : π.parts := ⟨π.part p.1, π.part_mem.mpr p.2⟩
    let Q : π.parts := ⟨π.part q.1, π.part_mem.mpr q.2⟩
    by_cases hPQ : P.1 = Q.1
    · rw [part_tile_congr' f hPQ.symm _ ⟨q.1, hPQ ▸ π.mem_part q.2⟩ rfl]
      exact (f P).1.match_right _ _ hq
    · rw [(f P).1.bdry_right _ fun hm ↦ hPQ (π.part_eq_of_mem P.2 (hq ▸ hm)).symm,
        (f Q).1.bdry_left _ fun hm ↦ hPQ (π.part_eq_of_mem Q.2
          ((show p.1 = (q.1.1 - 1, q.1.2) by rw [hq]; ext <;> [omega; rfl]) ▸ hm))]
  match_top p q hq := by
    let P : π.parts := ⟨π.part p.1, π.part_mem.mpr p.2⟩
    let Q : π.parts := ⟨π.part q.1, π.part_mem.mpr q.2⟩
    by_cases hPQ : P.1 = Q.1
    · rw [part_tile_congr' f hPQ.symm _ ⟨q.1, hPQ ▸ π.mem_part q.2⟩ rfl]
      exact (f P).1.match_top _ _ hq
    · rw [(f P).1.bdry_top _ fun hm ↦ hPQ (π.part_eq_of_mem P.2 (hq ▸ hm)).symm,
        (f Q).1.bdry_bottom _ fun hm ↦ hPQ (π.part_eq_of_mem Q.2
          ((show p.1 = (q.1.1, q.1.2 - 1) by rw [hq]; ext <;> [rfl; omega]) ▸ hm))]
  bdry_left p hp := (f _).1.bdry_left _ fun hm ↦ hp (π.part_subset p.1 hm)
  bdry_right p hp := (f _).1.bdry_right _ fun hm ↦ hp (π.part_subset p.1 hm)
  bdry_top p hp := (f _).1.bdry_top _ fun hm ↦ hp (π.part_subset p.1 hm)
  bdry_bottom p hp := (f _).1.bdry_bottom _ fun hm ↦ hp (π.part_subset p.1 hm)

private lemma wangTilingFinpartition_glueI123 {R : Finset (ℤ × ℤ)} (π : Finpartition R)
    (f : (P : π.parts) → IrreducibleWangTiling (Fin 3) (Fin 3) P.1 0 0) :
    wangTilingFinpartition (glueI123 π f) = π := by
  have hreach : ∀ u w : R, (glueGraph (glueI123 π f)).Reachable u w ↔ π.part u.1 = π.part w.1 := by
    intro u w; constructor
    · rintro ⟨p⟩; induction p with
      | nil => rfl
      | @cons a b _ hab _ ih =>
        refine Eq.trans ?_ ih; by_contra hne
        let A : π.parts := ⟨π.part a.1, π.part_mem.mpr a.2⟩
        have hnb : b.1 ∉ A.1 := fun hm ↦ hne (π.part_eq_of_mem A.2 hm).symm
        rcases glueGraph_adj_iff_tile.mp hab with ⟨h, hn⟩ | ⟨h, hn⟩ | ⟨h, hn⟩ | ⟨h, hn⟩
        · exact hn ((f A).1.bdry_right _ (h ▸ hnb))
        · exact hn ((f A).1.bdry_left _ (h ▸ hnb))
        · exact hn ((f A).1.bdry_top _ (h ▸ hnb))
        · exact hn ((f A).1.bdry_bottom _ (h ▸ hnb))
    · intro hpart; let P : π.parts := ⟨π.part u.1, π.part_mem.mpr u.2⟩
      obtain ⟨p⟩ := (f P).2.2 ⟨u.1, π.mem_part u.2⟩
        ⟨w.1, by change w.1 ∈ π.part u.1; rw [hpart]; exact π.mem_part w.2⟩
      have hlift : ∀ {a b : P.1}, (glueGraph (f P).1).Walk a b →
          (glueGraph (glueI123 π f)).Reachable ⟨a.1, π.le P.2 a.2⟩ ⟨b.1, π.le P.2 b.2⟩ := by
        intro a b q; induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a c _ hac _ ih =>
          have hadj : (glueGraph (glueI123 π f)).Adj ⟨a.1, π.le P.2 a.2⟩ ⟨c.1, π.le P.2 c.2⟩ := by
            rw [glueGraph_adj_iff_tile, show (glueI123 π f).tile ⟨a.1, π.le P.2 a.2⟩ =
              (f P).1.tile a from part_tile_congr' f (π.part_eq_of_mem P.2 a.2) _ a rfl]
            exact glueGraph_adj_iff_tile.mp hac
          exact hadj.reachable.trans ih
      exact hlift p
  have hmk : ∀ u w : R, ((glueGraph (glueI123 π f)).connectedComponentMk u =
      (glueGraph (glueI123 π f)).connectedComponentMk w) ↔ π.part u.1 = π.part w.1 := fun u w ↦
    SimpleGraph.ConnectedComponent.eq.trans (hreach u w)
  ext P; rw [mem_parts_wangTilingFinpartition]; constructor
  · rintro ⟨C, hC⟩; obtain ⟨u, rfl⟩ := C.exists_rep
    have hP : P = π.part u.1 := Finset.ext fun x ↦ (hC x).trans ⟨fun ⟨hx, h⟩ ↦
      (hmk ⟨x, hx⟩ u).mp h ▸ π.mem_part hx, fun hx ↦ ⟨π.part_subset u.1 hx,
        (hmk ⟨x, π.part_subset u.1 hx⟩ u).mpr (π.part_eq_of_mem (π.part_mem.mpr u.2) hx)⟩⟩
    exact hP ▸ π.part_mem.mpr u.2
  · intro hP; obtain ⟨x, hxP⟩ := π.nonempty_of_mem_parts hP; let x₀ : R := ⟨x, π.le hP hxP⟩
    exact ⟨(glueGraph (glueI123 π f)).connectedComponentMk x₀, fun y ↦
      ⟨fun hy ↦ ⟨π.le hP hy, (hmk ⟨y, π.le hP hy⟩ x₀).mpr
          ((π.part_eq_of_mem hP hy).trans (π.part_eq_of_mem hP hxP).symm)⟩,
       fun ⟨hy, h⟩ ↦ π.part_eq_of_mem hP hxP ▸ (hmk ⟨y, hy⟩ x₀).mp h ▸ π.mem_part hy⟩⟩

/-- Canonical bijection between valid `i123Tiles`-tilings of `R` and polyomino tilings of `R`
by `{monoI1, dominoI2, straightI3}`. -/
noncomputable def wangI123EquivPolyominoTiling (R : Finset (ℤ × ℤ)) :
    { t : RegionWangTiling (Fin 3) (Fin 3) R 0 0 // ∀ u : R, t.tile u ∈ i123Tiles } ≃
      PolyominoTiling {monoI1, dominoI2, straightI3} R where
  toFun t := ⟨wangTilingFinpartition t.1, fun P hP ↦ by_contra fun hnM ↦
    (isWangDecomposition_iff.mp isWangDecomposition_i123Tiles P
      ((wangTilingFinpartition t.1).nonempty_of_mem_parts hP)).2 hnM
      ⟨restrictWangTilingPart t.1 hP, (wangTilingFinpartition t.1).nonempty_of_mem_parts hP,
       connected_glueGraph_restrictWangTilingPart t.1 hP⟩
      fun u ↦ (restrictWangTilingPart_tile t.1 hP u).symm ▸ t.2 _⟩
  invFun π :=
    let D := isWangDecomposition_iff.mp isWangDecomposition_i123Tiles
    ⟨glueI123 π.1 fun P ↦ (D P.1 (π.1.nonempty_of_mem_parts P.2)).1 (π.2 P.1 P.2) |>.choose,
     fun u ↦ (D (π.1.part u.1) (π.1.nonempty_of_mem_parts (π.1.part_mem.mpr u.2))).1
      (π.2 _ (π.1.part_mem.mpr u.2)) |>.choose_spec.1 _⟩
  left_inv t := Subtype.ext <| RegionWangTiling.ext <| funext fun u ↦ by
    let π := wangTilingFinpartition t.1; let P : π.parts := ⟨π.part u.1, π.part_mem.mpr u.2⟩
    let D := isWangDecomposition_iff.mp isWangDecomposition_i123Tiles
    let tirr : IrreducibleWangTiling (Fin 3) (Fin 3) P.1 0 0 :=
      ⟨restrictWangTilingPart t.1 P.2, π.nonempty_of_mem_parts P.2,
       connected_glueGraph_restrictWangTilingPart t.1 P.2⟩
    have htirr : ∀ w : P.1, tirr.1.tile w ∈ i123Tiles :=
      fun w ↦ (restrictWangTilingPart_tile t.1 P.2 w).symm ▸ t.2 _
    have hM : ∃ Q ∈ ({monoI1, dominoI2, straightI3} : Set (Finset (ℤ × ℤ))), RotCongruent Q P.1 :=
      by_contra fun hn ↦ (D P.1 (π.nonempty_of_mem_parts P.2)).2 hn tirr htirr
    have h1 := (congrArg (fun x : IrreducibleWangTiling (Fin 3) (Fin 3) P.1 0 0 ↦
      x.1.tile ⟨u.1, π.mem_part u.2⟩)
      (((D P.1 (π.nonempty_of_mem_parts P.2)).1 hM).choose_spec.2 tirr htirr)).symm
    exact h1.trans (restrictWangTilingPart_tile t.1 P.2 ⟨u.1, π.mem_part u.2⟩)
  right_inv π := by dsimp; exact Subtype.ext (wangTilingFinpartition_glueI123 π.1 _)

/-- Underlying `Finpartition` of `wangI123EquivPolyominoTiling R t`. -/
lemma wangI123Equiv_fst {R : Finset (ℤ × ℤ)}
    (t : { t : RegionWangTiling (Fin 3) (Fin 3) R 0 0 // ∀ u : R, t.tile u ∈ i123Tiles }) :
    (wangI123EquivPolyominoTiling R t).1 = wangTilingFinpartition t.1 := by rfl

/-- Classification of any irreducible `i123Tiles`-tiling into the 5 oriented `{I₁, I₂, I₃}`
shapes and their exact canonical tile assignments. -/
lemma i123_classify_part {P : Finset (ℤ × ℤ)} (hP : P.Nonempty)
    (t : IrreducibleWangTiling (Fin 3) (Fin 3) P 0 0) (ht : ∀ u : P, t.1.tile u ∈ i123Tiles) :
    (∃ u₀, P = {u₀} ∧ ∀ u : P, t.1.tile u = ⟨0, 0, 0, 0⟩) ∨
    (∃ v : ℤ × ℤ, P = dominoI2.map (translateEquiv v).toEmbedding ∧
      ∀ u : P, t.1.tile u = if u.1.2 = v.2 then ⟨0, 1, 0, 0⟩ else ⟨0, 0, 1, 0⟩) ∨
    (∃ v : ℤ × ℤ, P = straightI3.map (translateEquiv v).toEmbedding ∧
      ∀ u : P, t.1.tile u = if u.1.2 = v.2 then ⟨0, 1, 0, 0⟩
        else if u.1.2 = v.2 + 1 then ⟨0, 2, 1, 0⟩ else ⟨0, 0, 2, 0⟩) ∨
    (∃ v : ℤ × ℤ, P = horizDomino.map (translateEquiv v).toEmbedding ∧
      ∀ u : P, t.1.tile u = if u.1.1 = v.1 then ⟨0, 0, 0, 1⟩ else ⟨1, 0, 0, 0⟩) ∨
    (∃ v : ℤ × ℤ, P = horizStraight.map (translateEquiv v).toEmbedding ∧
      ∀ u : P, t.1.tile u = if u.1.1 = v.1 then ⟨0, 0, 0, 2⟩
        else if u.1.1 = v.1 + 1 then ⟨2, 0, 0, 1⟩ else ⟨1, 0, 0, 0⟩) := by
  by_cases hc1 : P.card = 1
  · obtain ⟨u₀, rfl⟩ := Finset.card_eq_one.mp hc1
    refine Or.inl ⟨u₀, rfl, fun u ↦ ?_⟩
    have hu : u.1 = u₀ := Finset.mem_singleton.mp u.2
    exact WangTile.ext (t.1.bdry_left u (by simp [hu, Prod.ext_iff]))
      (t.1.bdry_top u (by simp [hu, Prod.ext_iff]))
      (t.1.bdry_bottom u (by simp [hu, Prod.ext_iff]))
      (t.1.bdry_right u (by simp [hu, Prod.ext_iff]))
  · have hc2 : 2 ≤ P.card := by have := Finset.card_pos.mpr hP; omega
    have ht' : ∀ u : P, t.1.tile u ∈ i23Tiles := fun u ↦
      (Set.mem_insert_iff.mp (ht u)).resolve_left (t.tile_ne_sharp_of_two_le_card hc2 u)
    let N := normalizePoly P
    obtain ⟨v, hv⟩ := exists_translate_eq_of_normalizePoly_eq (normalizePoly_idempotent P)
    change N.map (translateEquiv v).toEmbedding = P at hv
    let tN := irreducibleWangTilingTranslateEquiv v N 0 0 (reindexIrred hv.symm t)
    have hback : ∀ u : P, t.1.tile u = tN.1.tile ⟨u.1 - v,
        (mem_map_translate_iff (v := v)).mp (by rw [sub_add_cancel, hv]; exact u.2)⟩ := fun u ↦ by
      rw [irreducibleWangTilingTranslateEquiv_tile, reindexIrred_tile]
      exact congrArg t.1.tile (Subtype.ext (sub_add_cancel u.1 v).symm)
    rcases i23_classify_norm ((normalizePoly_nonempty_iff P).mpr hP) (normalizePoly_idempotent P) tN
        (fun u ↦ by rw [irreducibleWangTilingTranslateEquiv_tile, reindexIrred_tile]; exact ht' _)
        with ⟨hN, htile⟩ | ⟨hN, htile⟩ | ⟨hN, htile⟩ | ⟨hN, htile⟩
    · refine Or.inr (Or.inl ⟨v, hN ▸ hv.symm, fun u ↦ (hback u).trans ?_⟩)
      rw [htile]; simp only [Prod.snd_sub, sub_eq_zero, eq_comm]
    · refine Or.inr (Or.inr (Or.inl ⟨v, hN ▸ hv.symm, fun u ↦ (hback u).trans ?_⟩))
      rw [htile]; simp only [Prod.snd_sub, show (u.1.2 - v.2 = 0) ↔ (u.1.2 = v.2) by omega,
        show (u.1.2 - v.2 = 1) ↔ (u.1.2 = v.2 + 1) by omega]
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hN ▸ hv.symm, fun u ↦ (hback u).trans ?_⟩)))
      rw [htile]; simp only [Prod.fst_sub, sub_eq_zero, eq_comm]
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hN ▸ hv.symm, fun u ↦ (hback u).trans ?_⟩)))
      rw [htile]; simp only [Prod.fst_sub, show (u.1.1 - v.1 = 0) ↔ (u.1.1 = v.1) by omega,
        show (u.1.1 - v.1 = 1) ↔ (u.1.1 = v.1 + 1) by omega]

private lemma rootCount_part_eq_ite {P : Finset (ℤ × ℤ)} (hP : P.Nonempty)
    (t : IrreducibleWangTiling (Fin 3) (Fin 3) P 0 0) (ht : ∀ u : P, t.1.tile u ∈ i123Tiles) :
    (∑ u : P, if isRootI123 (t.1.tile u) then 1 else 0) = if P.card ≠ 1 then 1 else 0 := by
  have sum_tr : ∀ (N : Finset (ℤ × ℤ)) {v : ℤ × ℤ} (hPeq : P = N.map (translateEquiv v).toEmbedding)
      (f : ℤ × ℤ → Bool),
      (∑ u : P, if f u.1 then 1 else 0) = ∑ x ∈ N, if f (x + v) then 1 else 0 := fun N v hPeq f ↦ by
    rw [Finset.sum_coe_sort P (fun x ↦ if f x then 1 else 0), hPeq, Finset.sum_map]; rfl
  rcases i123_classify_part hP t ht with ⟨u₀, rfl, htile⟩ | ⟨v, hPeq, htile⟩ |
    ⟨v, hPeq, htile⟩ | ⟨v, hPeq, htile⟩ | ⟨v, hPeq, htile⟩
  · simp [htile]
  · rw [Finset.sum_congr rfl fun u _ ↦ by rw [htile u],
      sum_tr _ hPeq (fun x ↦ isRootI123 (if x.2 = v.2 then ⟨0, 1, 0, 0⟩ else ⟨0, 0, 1, 0⟩))]
    simp only [Prod.snd_add, add_eq_right]; rw [hPeq, Finset.card_map, dominoI2_def, card_iOmino]
    decide
  · rw [Finset.sum_congr rfl fun u _ ↦ by rw [htile u], sum_tr _ hPeq (fun x ↦ isRootI123
      (if x.2 = v.2 then ⟨0, 1, 0, 0⟩ else if x.2 = v.2 + 1 then ⟨0, 2, 1, 0⟩ else ⟨0, 0, 2, 0⟩))]
    simp only [Prod.snd_add, add_eq_right, show ∀ a b : ℤ, (a + b = b + 1) ↔ a = 1 by intros; omega]
    rw [hPeq, Finset.card_map, straightI3_def, card_iOmino]; decide
  · rw [Finset.sum_congr rfl fun u _ ↦ by rw [htile u],
      sum_tr _ hPeq (fun x ↦ isRootI123 (if x.1 = v.1 then ⟨0, 0, 0, 1⟩ else ⟨1, 0, 0, 0⟩))]
    simp only [Prod.fst_add, add_eq_right]; rw [hPeq, Finset.card_map]; decide
  · rw [Finset.sum_congr rfl fun u _ ↦ by rw [htile u], sum_tr _ hPeq (fun x ↦ isRootI123
      (if x.1 = v.1 then ⟨0, 0, 0, 2⟩ else if x.1 = v.1 + 1 then ⟨2, 0, 0, 1⟩ else ⟨1, 0, 0, 0⟩))]
    simp only [Prod.fst_add, add_eq_right, show ∀ a b : ℤ, (a + b = b + 1) ↔ a = 1 by intros; omega]
    rw [hPeq, Finset.card_map]; decide

private lemma rootCount_i123_eq_card_nonMono {R : Finset (ℤ × ℤ)}
    (t : RegionWangTiling (Fin 3) (Fin 3) R 0 0) (ht : ∀ u : R, t.tile u ∈ i123Tiles) :
    rootCount isRootI123 t =
      ((wangTilingFinpartition t).parts.filter fun P ↦ P.card ≠ 1).card := by
  classical
  let π := wangTilingFinpartition t; rw [rootCount_def]
  let g : ℤ × ℤ → ℕ :=
    fun x ↦ if hx : x ∈ R then if isRootI123 (t.tile ⟨x, hx⟩) then 1 else 0 else 0
  have h1 : (∑ p : R, if isRootI123 (t.tile p) then 1 else 0) =
      ∑ P : π.parts, ∑ u : P.1, if isRootI123 (t.tile ⟨u.1, π.le P.2 u.2⟩) then 1 else 0 := by
    rw [show (∑ p : R, if isRootI123 (t.tile p) then 1 else 0) = ∑ x ∈ R, g x from by
      rw [← Finset.sum_coe_sort R]; exact Finset.sum_congr rfl fun p _ ↦ by simp [g, p.2]]
    conv_lhs => rw [← π.biUnion_parts]
    rw [Finset.sum_biUnion fun A hA B hB hne ↦ π.disjoint hA hB hne, ← Finset.sum_coe_sort π.parts]
    refine Finset.sum_congr rfl fun P _ ↦ ?_; dsimp only [id_eq]; rw [← Finset.sum_coe_sort P.1]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [g, π.le P.2 u.2]
  rw [h1]
  have hpart : ∀ P : π.parts,
      (∑ u : P.1, if isRootI123 (t.tile ⟨u.1, π.le P.2 u.2⟩) then 1 else 0) =
        if P.1.card ≠ 1 then 1 else 0 := fun P ↦ by
    let tirr : IrreducibleWangTiling (Fin 3) (Fin 3) P.1 0 0 :=
      ⟨restrictWangTilingPart t P.2, π.nonempty_of_mem_parts P.2,
       connected_glueGraph_restrictWangTilingPart t P.2⟩
    exact (Finset.sum_congr rfl fun u _ ↦ by
      rw [show tirr.1.tile u = (restrictWangTilingPart t P.2).tile u from rfl,
        restrictWangTilingPart_tile]).trans
      (rootCount_part_eq_ite (π.nonempty_of_mem_parts P.2) tirr fun u ↦ by
        rw [show tirr.1.tile u = (restrictWangTilingPart t P.2).tile u from rfl,
          restrictWangTilingPart_tile]; exact ht _)
  simp_rw [hpart, Finset.sum_coe_sort π.parts (fun P ↦ if P.card ≠ 1 then 1 else 0),
    Finset.sum_boole, Nat.cast_id]; rfl

/-- Neither `dominoI2` nor `straightI3` is rotationally congruent to the monomino `monoI1`. -/
lemma hnot_monoI1_i23 :
    ∀ Q ∈ ({dominoI2, straightI3} : Set (Finset (ℤ × ℤ))), ¬ RotCongruent Q monoI1 := by
  rintro Q (rfl | rfl) hc
  · have h := hc.card_eq; rw [isNOmino_dominoI2.card_eq, isNOmino_monoI1.card_eq] at h; omega
  · have h := hc.card_eq; rw [isNOmino_straightI3.card_eq, isNOmino_monoI1.card_eq] at h; omega

/-- **Example 5.1 exact placement count via helicoid counter** (lines 1948–1967):
contracting `countTileSet ν isRootI123 (wangSetIndicator i123Tiles)` computes the number of
`n.1`-piece partial placements of `{dominoI2, straightI3}` inside `rectRegion (l + 1) h`. -/
theorem helicoidFold_countTileSet_i123_eq_partialPlacementCount {K : Type*} [CommSemiring K]
    (l h ν : ℕ) (hν : 1 ≤ ν) (n : Fin ν) :
    helicoidFold (helicoidInitialState (l := l + 1) (⟨0, hν⟩, (0 : Fin 3)) (0 : Fin 3))
        (rectCountHelicoidTileSets l h 0
          (countTileSet ν isRootI123 (wangSetIndicator (K := K) i123Tiles)))
        ((n, 0), fun _ ↦ 0) =
      (partialPlacementCount {dominoI2, straightI3} (rectRegion (l + 1) h) n.1 : K) := by
  classical
  rw [helicoidFold_countTileSet_eq, partialPlacementCount_eq_card_nonMono hnot_monoI1_i23]
  have hwt : ∀ t : RegionWangTiling (Fin 3) (Fin 3) (rectRegion (l + 1) h) 0 0,
      t.weight (wangSetIndicator (K := K) i123Tiles) =
        if ∀ u, t.tile u ∈ i123Tiles then (1 : K) else 0 := fun t ↦ by
    rw [RegionWangTiling.weight_def]; split_ifs with hall
    · exact Finset.prod_eq_one fun u _ ↦ wangSetIndicator_of_mem (hall u)
    · push Not at hall; obtain ⟨u, hu⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ u) (wangSetIndicator_of_notMem hu)
  simp_rw [hwt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  apply congrArg (Nat.cast : ℕ → K)
  rw [Finset.filter_filter, ← Fintype.card_subtype]
  let W := wangI123EquivPolyominoTiling (rectRegion (l + 1) h)
  exact Fintype.card_congr
    { toFun := fun t ↦ ⟨W ⟨t.1, t.2.2⟩, (rootCount_i123_eq_card_nonMono t.1 t.2.2).symm.trans t.2.1⟩
      invFun := fun π ↦ ⟨(W.symm π.1).1, by
        have hcomp : wangTilingFinpartition (W.symm π.1).1 = π.1.1 :=
          (wangI123Equiv_fst (W.symm π.1)).symm.trans (congrArg (·.1) (W.right_inv π.1))
        rw [rootCount_i123_eq_card_nonMono (W.symm π.1).1 (W.symm π.1).2, hcomp]; exact π.2,
        (W.symm π.1).2⟩
      left_inv := fun ⟨t, _, h2⟩ ↦ Subtype.ext (congrArg (·.1) (W.left_inv ⟨t, h2⟩))
      right_inv := fun ⟨π, _⟩ ↦ Subtype.ext (W.right_inv π) }

end I123Decomp

end Papers.arxiv_2503_17698
