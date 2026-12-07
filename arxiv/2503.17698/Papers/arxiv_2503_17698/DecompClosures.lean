module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Kai
   Liang, "Solving Tiling Enumeration Problems by Tensor Network Contractions", arXiv:2503.17698
   (v4), https://arxiv.org/abs/2503.17698. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2503_17698.PolyominoDecomp

import Mathlib.Data.Fintype.Option

/-!
# Bounded-Area Wang Decomposition Existence and Closure Propositions

This module formalizes Subsection 4.2 of `arXiv:2503.17698` (`TilEnumbyTNC_prepv1.tex`):
1. Bounded-area polyomino families always admit a finite-alphabet Wang decomposition
   (`exists_isWangDecomposition_of_bounded_area`, Proposition 4.1, lines 1216–1221).
2. Unweighted and `K`-weighted Wang decomposition closure under inserting the monomino $I_1$
   (`IsWangDecomposition.insert_monoI1`, `IsWeightedWangDecomposition.insert_monoI1`,
   Proposition 4.2 `\label{pro:I1}`, lines 1274–1279).
3. Sharp repaired unweighted and `K`-weighted closure under inserting the square tetromino $O_4$
   (`isWangDecomposition_insert_squareO4`, `isWeightedWangDecomposition_insert_squareO4`,
   Proposition 4.3 `\label{pro:O4}`, lines 1324–1338) and the Erratum 4 counterexample
   (`isWangDecomposition_erratum4Tiles`, `not_isWangDecomposition_erratum4Tiles'`,
   `regionWangSum_erratum4Tiles'_ne_polyominoTilingCount`) under standard Lean axioms.

## Main declarations

* `exists_isWangDecomposition_of_bounded_area`: Proposition 4.1 existence theorem.
* `IsWangDecomposition.insert_monoI1`, `IsWeightedWangDecomposition.insert_monoI1`:
  Proposition 4.2.
* `isWangDecomposition_insert_squareO4`, `isWeightedWangDecomposition_insert_squareO4`: repaired
  Proposition 4.3.
* `erratum4Tiles`, `erratum4Tiles'`, `isWangDecomposition_erratum4Tiles`,
  `not_isWangDecomposition_erratum4Tiles'`,
  `regionWangSum_erratum4Tiles'_ne_polyominoTilingCount`: counterexample to un-repaired
  Proposition 4.3 when `top = 1` is non-unique.

## Source correspondence

* `TilEnumbyTNC_prepv1.tex` (`arXiv:2503.17698v4`):
  Subsection 4.2, lines 1216–1221, `\label{pro:I1}` (lines 1274–1279), and `\label{pro:O4}`
  (lines 1324–1338).

## Formalization Notes

* **Erratum 4 (`\label{pro:O4}`, lines 1324–1338 of `arXiv:2503.17698v4`)**: Proposition 4.3
  assumes only (1) $\mathcal{T}$ contains $\langle \sharp, 1, \sharp, \sharp \rangle$ with weight
  $1$ and (2) horizontal character $2'$ does not appear in $\mathcal{T}$. When $\mathcal{T}$ also
  contains another tile with top character $1$ (e.g., $\langle \sharp, 1, 2, \sharp \rangle$ in
  `erratum4Tiles`), adding $\langle \sharp, \sharp, 1, 2' \rangle$ and
  $\langle 2', \sharp, 1, \sharp \rangle$ yields an irreducible tiling on `rectRegion 2 3`,
  overcounting tilings (`not_isWangDecomposition_erratum4Tiles'`,
  `regionWangSum_erratum4Tiles'_ne_polyominoTilingCount`). Requiring uniqueness of `top = 1`
  (plus $O_4 \notin \mathcal{M}$) repairs the proposition (`isWangDecomposition_insert_squareO4`,
  `isWeightedWangDecomposition_insert_squareO4`).
-/

public section

namespace Papers.arxiv_2503_17698

open Combinatorics.Grid

/-! ### Bounded-Area Wang Decomposition Existence and Closure under $I_1$ and $O_4$ -/

section ExistenceAndClosures

private lemma coord_lt_card_of_min_zero {P : Finset (ℤ × ℤ)} (hP : IsPolyomino P)
    (f : ℤ × ℤ → ℤ) (hf : ∀ u v : ℤ × ℤ, gridGraphZ2.Adj u v → (f u - f v).natAbs ≤ 1)
    {a w : ℤ × ℤ} (ha : a ∈ P) (hfa : f a = 0) (hw : w ∈ P) (hfw : 0 ≤ f w) :
    f w < P.card := by
  have hwalk : ∀ {x y : P}, (polyominoGraph P).Walk x y → ∀ k : ℤ,
      f x.1 ≤ k → k ≤ f y.1 → k ∈ P.image f := by
    intro x y p; induction p with
    | @nil u => intro k h1 h2; exact Finset.mem_image.mpr ⟨u.1, u.2, by omega⟩
    | @cons u v _ huv _ ih =>
      intro k h1 h2; have := hf u.1 v.1 (polyominoGraph_adj.mp huv)
      by_cases hkv : f v.1 ≤ k
      · exact ih k hkv h2
      · exact Finset.mem_image.mpr ⟨u.1, u.2, by omega⟩
  have hsub : (Finset.range ((f w).toNat + 1)).map ⟨Int.ofNat, fun _ _ ↦ Int.ofNat.inj⟩ ⊆
      P.image f := fun k hk ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk; have := Finset.mem_range.mp hi
    obtain ⟨p⟩ := hP.connected ⟨a, ha⟩ ⟨w, hw⟩
    exact hwalk p i (by change f a ≤ (i : ℤ); omega) (by change (i : ℤ) ≤ f w; omega)
  have hle : (f w).toNat + 1 ≤ P.card := by
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    rwa [Finset.card_map, Finset.card_range] at h1
  omega

private lemma normalizePoly_subset_rectRegion {B : ℕ} {P : Finset (ℤ × ℤ)}
    (hP : IsPolyomino P) (hB : P.card ≤ B) : normalizePoly P ⊆ rectRegion B B := by
  have hN : IsPolyomino (normalizePoly P) :=
    (rotCongruent_normalizePoly P).isPolyomino_iff.mp hP
  have hNc : (normalizePoly P).card ≤ B := (card_normalizePoly P).trans_le hB
  have hne := hP.nonempty
  let mx := (P.image Prod.fst).min' (hne.image Prod.fst)
  let my := (P.image Prod.snd).min' (hne.image Prod.snd)
  have hbound : ∀ (f : ℤ × ℤ → ℤ) (hf : ∀ u v, gridGraphZ2.Adj u v → (f u - f v).natAbs ≤ 1)
      (hlin : ∀ u, f (u + (-mx, -my)) = f u - f (mx, my))
      (hmin : f (mx, my) = (P.image f).min' (hne.image f)) {w : ℤ × ℤ},
      w ∈ normalizePoly P → 0 ≤ f w ∧ f w < B := fun f hf hlin hmin {w} hw ↦ by
    have hwN := hw
    rw [normalizePoly_def, dite_eq_left_of_eq_true (eq_true hne)] at hw
    obtain ⟨u, huP, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨a, haP, haeq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image f))
    have haN : a + (-mx, -my) ∈ normalizePoly P := by
      rw [normalizePoly_def, dite_eq_left_of_eq_true (eq_true hne)]
      exact Finset.mem_map.mpr ⟨a, haP, rfl⟩
    have hle := Finset.min'_le (P.image f) (f u) (Finset.mem_image_of_mem f huP)
    have h0 : 0 ≤ f (u + (-mx, -my)) := by rw [hlin, hmin]; omega
    exact ⟨h0, lt_of_lt_of_le
      (coord_lt_card_of_min_zero hN f hf haN (by rw [hlin, hmin, haeq, sub_self]) hwN h0)
      (Int.ofNat_le.mpr hNc)⟩
  intro w hw
  have hx := hbound Prod.fst (fun _ _ h ↦ by rw [gridGraphZ2_adj] at h; omega)
    (fun _ ↦ by dsimp; omega) rfl hw
  have hy := hbound Prod.snd (fun _ _ h ↦ by rw [gridGraphZ2_adj] at h; omega)
    (fun _ ↦ by dsimp; omega) rfl hw
  exact mem_rectRegion.mpr ⟨hx, hy⟩

private lemma translate_unique_of_map_eq {P : Finset (ℤ × ℤ)} {v₁ v₂ : ℤ × ℤ} (hne : P.Nonempty)
    (hm : P.map (translateEquiv v₁).toEmbedding = P.map (translateEquiv v₂).toEmbedding) :
    v₁ = v₂ := by
  have hle : ∀ {a b : ℤ × ℤ},
      P.map (translateEquiv a).toEmbedding ⊆ P.map (translateEquiv b).toEmbedding →
      b.1 ≤ a.1 ∧ b.2 ≤ a.2 := fun {a b} hsub ↦ by
    obtain ⟨u₁, hu₁, hx⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image Prod.fst))
    obtain ⟨w₁, hw₁, hw₁eq⟩ := Finset.mem_map.mp (hsub (Finset.mem_map.mpr ⟨u₁, hu₁, rfl⟩))
    have hminx := Finset.min'_le (P.image Prod.fst) w₁.1 (Finset.mem_image_of_mem _ hw₁)
    obtain ⟨u₂, hu₂, hy⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image Prod.snd))
    obtain ⟨w₂, hw₂, hw₂eq⟩ := Finset.mem_map.mp (hsub (Finset.mem_map.mpr ⟨u₂, hu₂, rfl⟩))
    have hminy := Finset.min'_le (P.image Prod.snd) w₂.2 (Finset.mem_image_of_mem _ hw₂)
    simp only [Equiv.toEmbedding_apply, translateEquiv_apply, Prod.ext_iff] at hw₁eq hw₂eq
    dsimp at hw₁eq hw₂eq; omega
  have h1 := hle hm.subset; have h2 := hle hm.symm.subset
  exact Prod.ext (by omega) (by omega)

/-- Any bounded-area family `M` of polyominoes admits a finite-alphabet unweighted Wang
decomposition (`IsWangDecomposition`). -/
theorem exists_isWangDecomposition_of_bounded_area {M : Set (Finset (ℤ × ℤ))}
    (hpoly : ∀ Q ∈ M, IsPolyomino Q) (hB : ∃ B : ℕ, ∀ Q ∈ M, Q.card ≤ B) :
    ∃ (Θ S : Type) (_ : Fintype Θ) (_ : Fintype S) (sharpΘ : Θ) (sharpS : S)
      (T : Set (WangTile Θ S)), IsWangDecomposition sharpΘ sharpS T M := by
  classical
  obtain ⟨B, hB⟩ := hB
  let F : Finset (Finset (ℤ × ℤ)) := (rectRegion B B).powerset.filter fun P ↦
    P.Nonempty ∧ normalizePoly P = P ∧ ∃ Q ∈ M, RotCongruent Q P
  have hF_poly : ∀ P : F, IsPolyomino P.1 := fun P ↦ by
    obtain ⟨_, _, _, Q, hQM, hQP⟩ := Finset.mem_filter.mp P.2
    exact hQP.isPolyomino_iff.mp (hpoly Q hQM)
  have hF_sub : ∀ P : F, P.1 ⊆ rectRegion B B :=
    fun P ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp P.2).1
  let L := Option (F × rectRegion B B)
  let mkLbl (P : F) (w : ℤ × ℤ) (hw : w ∈ P.1) : L := some (P, ⟨w, hF_sub P hw⟩)
  let sepTile (P : F) (u : P.1) : WangTile L L :=
    { left := if h : (u.1.1 - 1, u.1.2) ∈ P.1 then mkLbl P _ h else none
      top := if (u.1.1, u.1.2 + 1) ∈ P.1 then mkLbl P u.1 u.2 else none
      bottom := if h : (u.1.1, u.1.2 - 1) ∈ P.1 then mkLbl P _ h else none
      right := if (u.1.1 + 1, u.1.2) ∈ P.1 then mkLbl P u.1 u.2 else none }
  let T : Set (WangTile L L) := Set.range fun x : (P : F) × P.1 ↦ sepTile x.1 x.2
  let mkBase (P₀ : F) : IrreducibleWangTiling L L P₀.1 none none :=
    let t0 : RegionWangTiling L L P₀.1 none none :=
      { tile := fun u ↦ sepTile P₀ u
        match_right := fun p q hq ↦ by
          have hpq : (p.1.1 + 1, p.1.2) ∈ P₀.1 := hq ▸ q.2
          have hqp : (q.1.1 - 1, q.1.2) ∈ P₀.1 := by
            convert p.2 using 1; rw [hq]; exact Prod.ext (by dsimp; omega) rfl
          simp only [sepTile, hpq, hqp, ↓reduceIte, ↓reduceDIte, mkLbl]
          exact congrArg (fun w : rectRegion B B ↦ some (P₀, w)) (Subtype.ext
            (Prod.ext (by have := congrArg Prod.fst hq; dsimp at this ⊢; omega)
              (congrArg Prod.snd hq).symm))
        match_top := fun p q hq ↦ by
          have hpq : (p.1.1, p.1.2 + 1) ∈ P₀.1 := hq ▸ q.2
          have hqp : (q.1.1, q.1.2 - 1) ∈ P₀.1 := by
            convert p.2 using 1; rw [hq]; exact Prod.ext rfl (by dsimp; omega)
          simp only [sepTile, hpq, hqp, ↓reduceIte, ↓reduceDIte, mkLbl]
          exact congrArg (fun w : rectRegion B B ↦ some (P₀, w)) (Subtype.ext
            (Prod.ext (congrArg Prod.fst hq).symm
              (by have := congrArg Prod.snd hq; dsimp at this ⊢; omega)))
        bdry_left := fun p hp ↦ by simp [sepTile, hp]
        bdry_right := fun p hp ↦ by simp [sepTile, hp]
        bdry_top := fun p hp ↦ by simp [sepTile, hp]
        bdry_bottom := fun p hp ↦ by simp [sepTile, hp] }
    ⟨t0, (hF_poly P₀).nonempty, (hF_poly P₀).connected.mono fun a b hab ↦ by
      rw [glueGraph_adj_iff_tile]
      rcases gridGraphZ2_adj_iff.mp (polyominoGraph_adj.mp hab) with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩
      · have h1 : b.1 = (a.1.1, a.1.2 - 1) := Prod.ext hx.symm (by dsimp; omega)
        exact Or.inr (Or.inr (Or.inr ⟨h1, by simp [t0, sepTile, h1 ▸ b.2, mkLbl]⟩))
      · have h1 : b.1 = (a.1.1, a.1.2 + 1) := Prod.ext hx.symm (by dsimp; omega)
        exact Or.inr (Or.inr (Or.inl ⟨h1, by simp [t0, sepTile, h1 ▸ b.2, mkLbl]⟩))
      · have h1 : b.1 = (a.1.1 - 1, a.1.2) := Prod.ext (by dsimp; omega) hy.symm
        exact Or.inr (Or.inl ⟨h1, by simp [t0, sepTile, h1 ▸ b.2, mkLbl]⟩)
      · have h1 : b.1 = (a.1.1 + 1, a.1.2) := Prod.ext (by dsimp; omega) hy.symm
        exact Or.inl ⟨h1, by simp [t0, sepTile, h1 ▸ b.2, mkLbl]⟩⟩
  have hclass : ∀ {C : Finset (ℤ × ℤ)} (t : IrreducibleWangTiling L L C none none),
      (∀ c : C, t.1.tile c ∈ T) → ∃ (P₀ : F) (v : ℤ × ℤ),
        P₀.1.map (translateEquiv v).toEmbedding = C ∧
        ∀ c : C, ∃ hu : c.1 - v ∈ P₀.1, t.1.tile c = sepTile P₀ ⟨c.1 - v, hu⟩ := by
    intro C t ht
    let lbl : C → (P : F) × P.1 := fun c ↦ (ht c).choose
    have hlbl : ∀ c : C, sepTile (lbl c).1 (lbl c).2 = t.1.tile c := fun c ↦ (ht c).choose_spec
    have hadj_inv : ∀ {a b : C}, (glueGraph t.1).Adj a b →
        (lbl a).1 = (lbl b).1 ∧ a.1 - (lbl a).2.1 = b.1 - (lbl b).2.1 := by
      have hpos : ∀ (a b : C), ((b.1 = (a.1.1 + 1, a.1.2) ∧ (t.1.tile a).right ≠ none) ∨
          (b.1 = (a.1.1, a.1.2 + 1) ∧ (t.1.tile a).top ≠ none)) →
          (lbl a).1 = (lbl b).1 ∧ a.1 - (lbl a).2.1 = b.1 - (lbl b).2.1 := by
        rintro a b (⟨hb, hne⟩ | ⟨hb, hne⟩)
        · have hmr := t.1.match_right a b hb; rw [← hlbl a] at hne hmr; rw [← hlbl b] at hmr
          have hR : ((lbl a).2.1.1 + 1, (lbl a).2.1.2) ∈ (lbl a).1.1 :=
            by_contradiction fun hc ↦ hne (by simp [sepTile, hc])
          simp only [sepTile, hR, ↓reduceIte, mkLbl] at hmr; split_ifs at hmr
          have hs := Option.some.inj hmr.symm
          have h2 := congrArg (fun p : F × rectRegion B B ↦ p.2.1) hs; dsimp at h2
          exact ⟨(congrArg Prod.fst hs).symm, by
            rw [hb, ← h2]; ext <;> simp only [Prod.fst_sub, Prod.snd_sub]; omega⟩
        · have hmt := t.1.match_top a b hb; rw [← hlbl a] at hne hmt; rw [← hlbl b] at hmt
          have hTo : ((lbl a).2.1.1, (lbl a).2.1.2 + 1) ∈ (lbl a).1.1 :=
            by_contradiction fun hc ↦ hne (by simp [sepTile, hc])
          simp only [sepTile, hTo, ↓reduceIte, mkLbl] at hmt; split_ifs at hmt
          have hs := Option.some.inj hmt.symm
          have h2 := congrArg (fun p : F × rectRegion B B ↦ p.2.1) hs; dsimp at h2
          exact ⟨(congrArg Prod.fst hs).symm, by
            rw [hb, ← h2]; ext <;> simp only [Prod.fst_sub, Prod.snd_sub]; omega⟩
      intro a b hadj; rcases glueGraph_adj.mp hadj with h1 | h2 | h3 | h4
      · exact hpos a b (Or.inl h1)
      · obtain ⟨e1, e2⟩ := hpos b a (Or.inl h2); exact ⟨e1.symm, e2.symm⟩
      · exact hpos a b (Or.inr h3)
      · obtain ⟨e1, e2⟩ := hpos b a (Or.inr h4); exact ⟨e1.symm, e2.symm⟩
    obtain ⟨x₀, hx₀⟩ := t.2.1; let c₀ : C := ⟨x₀, hx₀⟩
    let P₀ : F := (lbl c₀).1; let v : ℤ × ℤ := c₀.1 - (lbl c₀).2.1
    have hlbl_eq : ∀ c : C, ∃ hu : c.1 - v ∈ P₀.1,
        t.1.tile c = sepTile P₀ ⟨c.1 - v, hu⟩ := fun c ↦ by
      obtain ⟨p⟩ := t.2.2 c₀ c
      have hw : ∀ {a b : C}, (glueGraph t.1).Walk a b →
          (lbl a).1 = (lbl b).1 ∧ a.1 - (lbl a).2.1 = b.1 - (lbl b).2.1 := by
        intro a b q; induction q with
        | nil => exact ⟨rfl, rfl⟩
        | @cons a d _ had _ ih =>
          obtain ⟨e1, e2⟩ := hadj_inv had; exact ⟨e1.trans ih.1, e2.trans ih.2⟩
      obtain ⟨hP, hv⟩ := hw p; have hP := hP.symm; have hv := hv.symm
      have hueq : (lbl c).2.1 = c.1 - v := by dsimp only [v]; rw [← hv]; abel
      have hu : c.1 - v ∈ P₀.1 := by dsimp only [P₀]; rw [← hueq, ← hP]; exact (lbl c).2.2
      refine ⟨hu, (hlbl c).symm.trans ?_⟩
      cases hc : lbl c with | mk Pc uc =>
        have hP' : Pc = P₀ := by rw [hc] at hP; exact hP
        have hu' : uc.1 = c.1 - v := by rw [hc] at hueq; exact hueq
        subst hP'; exact congrArg (sepTile P₀) (Subtype.ext hu')
    have hsub1 : C ⊆ P₀.1.map (translateEquiv v).toEmbedding := fun x hx ↦
      Finset.mem_map.mpr ⟨x - v, (hlbl_eq ⟨x, hx⟩).1, sub_add_cancel x v⟩
    have hsub2 : P₀.1.map (translateEquiv v).toEmbedding ⊆ C := fun x hx ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨p⟩ := (hF_poly P₀).connected (lbl c₀).2 ⟨u, hu⟩
      have hw : ∀ {a b : P₀.1}, (polyominoGraph P₀.1).Walk a b → a.1 + v ∈ C → b.1 + v ∈ C := by
        intro a b q; induction q with
        | nil => exact id
        | @cons a d _ had _ ih =>
          intro haC; apply ih; let ca : C := ⟨a.1 + v, haC⟩
          have htile : t.1.tile ca = sepTile P₀ a := by
            rw [(hlbl_eq ca).2]; congr 1; exact Subtype.ext (add_sub_cancel_right a.1 v)
          by_contra hdC
          rcases gridGraphZ2_adj_iff.mp (polyominoGraph_adj.mp had) with
            ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩
          · have hb := t.1.bdry_bottom ca (by
              rw [show (ca.1.1, ca.1.2 - 1) = d.1 + v from
                Prod.ext (by dsimp [ca]; omega) (by dsimp [ca]; omega)]
              exact hdC)
            have hm : (a.1.1, a.1.2 - 1) ∈ P₀.1 := by
              rw [show (a.1.1, a.1.2 - 1) = d.1 from Prod.ext hx (by dsimp; omega)]
              exact d.2
            rw [htile] at hb; simp [sepTile, hm, mkLbl] at hb
          · have hb := t.1.bdry_top ca (by
              rw [show (ca.1.1, ca.1.2 + 1) = d.1 + v from
                Prod.ext (by dsimp [ca]; omega) (by dsimp [ca]; omega)]
              exact hdC)
            have hm : (a.1.1, a.1.2 + 1) ∈ P₀.1 := by
              rw [show (a.1.1, a.1.2 + 1) = d.1 from Prod.ext hx (by dsimp; omega)]
              exact d.2
            rw [htile] at hb; simp [sepTile, hm, mkLbl] at hb
          · have hb := t.1.bdry_left ca (by
              rw [show (ca.1.1 - 1, ca.1.2) = d.1 + v from
                Prod.ext (by dsimp [ca]; omega) (by dsimp [ca]; omega)]
              exact hdC)
            have hm : (a.1.1 - 1, a.1.2) ∈ P₀.1 := by
              rw [show (a.1.1 - 1, a.1.2) = d.1 from Prod.ext (by dsimp; omega) hy]
              exact d.2
            rw [htile] at hb; simp [sepTile, hm, mkLbl] at hb
          · have hb := t.1.bdry_right ca (by
              rw [show (ca.1.1 + 1, ca.1.2) = d.1 + v from
                Prod.ext (by dsimp [ca]; omega) (by dsimp [ca]; omega)]
              exact hdC)
            have hm : (a.1.1 + 1, a.1.2) ∈ P₀.1 := by
              rw [show (a.1.1 + 1, a.1.2) = d.1 from Prod.ext (by dsimp; omega) hy]
              exact d.2
            rw [htile] at hb; simp [sepTile, hm, mkLbl] at hb
      exact hw p (by change (lbl c₀).2.1 + v ∈ C; simp [v, c₀.2])
    exact ⟨P₀, v, Finset.Subset.antisymm hsub2 hsub1, hlbl_eq⟩
  refine ⟨L, L, inferInstance, inferInstance, none, none, T,
    isWangDecomposition_of_normalized fun P hP hPnorm ↦ ⟨fun ⟨Q, hQM, hQP⟩ ↦ ?_,
      fun hnM t ht ↦ ?_⟩⟩
  · have hPF : P ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (hPnorm ▸ normalizePoly_subset_rectRegion (hQP.isPolyomino_iff.mp (hpoly Q hQM))
        (hQP.card_eq.symm.trans_le (hB Q hQM))), hP, hPnorm, Q, hQM, hQP⟩
    let P₀ : F := ⟨P, hPF⟩
    refine ⟨mkBase P₀, fun c ↦ ⟨⟨P₀, c⟩, rfl⟩, fun t ht ↦ ?_⟩
    obtain ⟨P₁, v₁, hv₁, hteq⟩ := hclass t ht
    have hP1eq : P₁ = P₀ := Subtype.ext <| by
      rw [← (Finset.mem_filter.mp P₁.2).2.2.1, ← normalizePoly_translate v₁ P₁.1, hv₁, hPnorm]
    have hv1eq : v₁ = (0, 0) := translate_unique_of_map_eq (P := P₀.1) hP
      ((hP1eq ▸ hv₁).trans (map_translate_zero P₀.1).symm)
    subst hv1eq; apply Subtype.ext; apply RegionWangTiling.ext; funext c
    rw [(hteq c).2]; subst hP1eq
    change sepTile P₀ ⟨c.1 - (0, 0), _⟩ = sepTile P₀ c
    congr 1; exact Subtype.ext (sub_zero c.1)
  · obtain ⟨P₀, v, rfl, _⟩ := hclass t ht
    obtain ⟨_, _, _, Q, hQM, hQP₀⟩ := Finset.mem_filter.mp P₀.2
    exact hnM ⟨Q, hQM, rotCongruent_trans hQP₀ (rotCongruent_of_map_translate rfl)⟩

/-! #### Closure under the monomino $I_1$ -/

variable {Θ S K : Type*} {sharpΘ : Θ} {sharpS : S}

private lemma rotCongruent_monoI1_iff {P : Finset (ℤ × ℤ)} :
    RotCongruent monoI1 P ↔ P.card = 1 :=
  ⟨fun h ↦ by rw [← h.card_eq, monoI1_def, card_iOmino], fun h ↦ by
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h
    refine ⟨0, u, Finset.ext fun ⟨a, b⟩ ↦ ?_⟩
    simp only [mem_rotTranslate, rotK_zero, monoI1_def, mem_iOmino, Finset.mem_singleton,
      Prod.exists]
    exact ⟨fun ⟨x, y, ⟨hx0, hy0, hy1⟩, hxy⟩ ↦ by
        have hx := congrArg Prod.fst hxy; have hy := congrArg Prod.snd hxy
        dsimp at hx hy; exact Prod.ext (by omega) (by omega),
      fun hab ↦ ⟨0, 0, ⟨rfl, le_rfl, zero_lt_one⟩, by simp [hab]⟩⟩⟩

/-- Unweighted Wang decomposition closure under inserting the monomino $I_1$. -/
theorem IsWangDecomposition.insert_monoI1 {T : Set (WangTile Θ S)} {M : Set (Finset (ℤ × ℤ))}
    (h : IsWangDecomposition sharpΘ sharpS T M) :
    IsWangDecomposition sharpΘ sharpS (insert ⟨sharpΘ, sharpS, sharpS, sharpΘ⟩ T)
      (insert monoI1 M) := by
  rw [isWangDecomposition_iff]; intro P hP
  by_cases hc1 : P.card = 1
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc1
    have hM' : ∃ Q ∈ insert monoI1 M, RotCongruent Q {u} :=
      ⟨monoI1, Set.mem_insert _ _, rotCongruent_monoI1_iff.mpr (Finset.card_singleton u)⟩
    let t₀ : IrreducibleWangTiling Θ S {u} sharpΘ sharpS := default
    have htile : ∀ w : ({u} : Finset (ℤ × ℤ)),
        t₀.1.tile w = ⟨sharpΘ, sharpS, sharpS, sharpΘ⟩ := fun w ↦ by
      have hw : w.1 = u := Finset.mem_singleton.mp w.2
      ext <;> [exact t₀.1.bdry_left w (by simp [hw, Prod.ext_iff]);
        exact t₀.1.bdry_top w (by simp [hw, Prod.ext_iff]);
        exact t₀.1.bdry_bottom w (by simp [hw, Prod.ext_iff]);
        exact t₀.1.bdry_right w (by simp [hw, Prod.ext_iff])]
    exact ⟨fun _ ↦ ⟨t₀, fun w ↦ (htile w).symm ▸ Set.mem_insert _ _,
      fun t _ ↦ Subsingleton.elim t t₀⟩, fun hn ↦ False.elim (hn hM')⟩
  · have hc2 : 2 ≤ P.card := by have := Finset.card_pos.mpr hP; omega
    have hnot1 : ¬ RotCongruent monoI1 P := mt rotCongruent_monoI1_iff.mp hc1
    have hMiff : (∃ Q ∈ insert monoI1 M, RotCongruent Q P) ↔ ∃ Q ∈ M, RotCongruent Q P :=
      ⟨fun ⟨Q, hQ, hc⟩ ↦ (Set.mem_insert_iff.mp hQ).elim (fun e ↦ False.elim (hnot1 (e ▸ hc)))
        fun hQM ↦ ⟨Q, hQM, hc⟩, fun ⟨Q, hQ, hc⟩ ↦ ⟨Q, Set.mem_insert_of_mem _ hQ, hc⟩⟩
    have hTiff : ∀ t : IrreducibleWangTiling Θ S P sharpΘ sharpS,
        (∀ u : P, t.1.tile u ∈ insert ⟨sharpΘ, sharpS, sharpS, sharpΘ⟩ T) ↔
          ∀ u : P, t.1.tile u ∈ T := fun t ↦ forall_congr' fun u ↦
      ⟨fun hm ↦ (Set.mem_insert_iff.mp hm).resolve_left (t.tile_ne_sharp_of_two_le_card hc2 u),
       Set.mem_insert_of_mem _⟩
    rw [hMiff]; simp_rw [hTiff]; exact isWangDecomposition_iff.mp h P hP

/-- Point-indicator `K`-Wang tile set assigning weight `1` to `w` and `0` to all other tiles. -/
noncomputable def singleWangSet [Zero K] [One K] (w : WangTile Θ S) : WangTileSet Θ S K :=
  fun t ↦ by classical exact if t = w then 1 else 0
lemma singleWangSet_def [Zero K] [One K] (w : WangTile Θ S) :
    singleWangSet (K := K) w = fun t ↦ by classical exact if t = w then 1 else 0 := by rfl
@[simp, grind =] lemma singleWangSet_self [Zero K] [One K] (w : WangTile Θ S) :
    singleWangSet (K := K) w w = 1 := by simp [singleWangSet]
lemma singleWangSet_of_ne [Zero K] [One K] {w t : WangTile Θ S} (h : t ≠ w) :
    singleWangSet (K := K) w t = 0 := by simp [singleWangSet, h]

/-- Single-tile `K`-Wang set of `⟨sharpΘ, sharpS, sharpS, sharpΘ⟩`. -/
noncomputable abbrev monoWangSet [Zero K] [One K] (sharpΘ : Θ) (sharpS : S) :
    WangTileSet Θ S K := singleWangSet ⟨sharpΘ, sharpS, sharpS, sharpΘ⟩

/-- Weighted (`K`-)Wang decomposition closure under inserting the monomino $I_1$. -/
theorem IsWeightedWangDecomposition.insert_monoI1 [Fintype Θ] [Fintype S] [CommSemiring K]
    {T : WangTileSet Θ S K} {M : Set (Finset (ℤ × ℤ))}
    (h : IsWeightedWangDecomposition sharpΘ sharpS T M)
    (hnot : ∀ Q ∈ M, ¬ RotCongruent Q monoI1) :
    IsWeightedWangDecomposition sharpΘ sharpS (T + monoWangSet sharpΘ sharpS)
      (insert monoI1 M) := by
  classical
  rw [isWeightedWangDecomposition_iff]; intro P hP
  by_cases hc1 : P.card = 1
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc1
    have hM' : ∃ Q ∈ insert monoI1 M, RotCongruent Q {u} :=
      ⟨monoI1, Set.mem_insert _ _, rotCongruent_monoI1_iff.mpr (Finset.card_singleton u)⟩
    have hnM : ¬ ∃ Q ∈ M, RotCongruent Q {u} := fun ⟨Q, hQ, hc⟩ ↦ hnot Q hQ (rotCongruent_trans hc
      (rotCongruent_symm (rotCongruent_monoI1_iff.mpr (Finset.card_singleton u))))
    have h0 : T ⟨sharpΘ, sharpS, sharpS, sharpΘ⟩ = 0 := by
      rw [← irreducibleWangSum_singleton u sharpΘ sharpS T]
      exact h.irreducibleWangSum_eq_zero (Finset.singleton_nonempty u) hnM
    rw [irreducibleWangSum_singleton, Pi.add_apply, h0, monoWangSet, singleWangSet_self, zero_add]
    exact (ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hM')).symm
  · have hc2 : 2 ≤ P.card := by have := Finset.card_pos.mpr hP; omega
    have hnot1 : ¬ RotCongruent monoI1 P := mt rotCongruent_monoI1_iff.mp hc1
    have hMiff : (∃ Q ∈ insert monoI1 M, RotCongruent Q P) ↔ ∃ Q ∈ M, RotCongruent Q P :=
      ⟨fun ⟨Q, hQ, hc⟩ ↦ (Set.mem_insert_iff.mp hQ).elim (fun e ↦ False.elim (hnot1 (e ▸ hc)))
        fun hQM ↦ ⟨Q, hQM, hc⟩, fun ⟨Q, hQ, hc⟩ ↦ ⟨Q, Set.mem_insert_of_mem _ hQ, hc⟩⟩
    have hsum : irreducibleWangSum P sharpΘ sharpS (T + monoWangSet sharpΘ sharpS) =
        irreducibleWangSum P sharpΘ sharpS T := by
      rw [irreducibleWangSum_def, irreducibleWangSum_def]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.prod_congr rfl fun u _ ↦ ?_
      rw [Pi.add_apply, monoWangSet,
        singleWangSet_of_ne (t.tile_ne_sharp_of_two_le_card hc2 u), add_zero]
    rw [hsum, isWeightedWangDecomposition_iff.mp h P hP]
    exact ite_congr (propext hMiff.symm) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-! #### Repaired closure under the square tetromino $O_4$ -/

private lemma rotCongruent_squareO4_of_norm {P : Finset (ℤ × ℤ)} (hnorm : normalizePoly P = P) :
    RotCongruent squareO4 P ↔ P = squareO4 := by
  have hrot : rotOrientations squareO4 = {squareO4} := by
    rw [show squareO4 = ([(0, 0), (0, 1), (1, 0), (1, 1)] : List (ℤ × ℤ)).toFinset by decide,
      ← toFinset_normOrientList]; decide
  rw [rotCongruent_iff_mem_rotOrientations, hnorm, hrot, Finset.mem_singleton]

private def mkSquareO4Base (sharpΘ c₂' : Θ) (sharpS c₁ : S)
    (hc₁ : c₁ ≠ sharpS) (hc₂' : c₂' ≠ sharpΘ) :
    IrreducibleWangTiling Θ S squareO4 sharpΘ sharpS :=
  let f : (ℤ × ℤ) → WangTile Θ S := fun u ↦ if u.2 = 0 then ⟨sharpΘ, c₁, sharpS, sharpΘ⟩
    else if u.1 = 0 then ⟨sharpΘ, sharpS, c₁, c₂'⟩ else ⟨c₂', sharpS, c₁, sharpΘ⟩
  let t0 : RegionWangTiling Θ S squareO4 sharpΘ sharpS :=
    { tile := fun u ↦ f u.1
      match_right := fun p q hq ↦ by
        have hp := p.2; have hq2 := q.2; simp only [squareO4_def, Finset.mem_insert,
          Finset.mem_singleton] at hp hq2
        rcases hp with hp | hp | hp | hp <;> rcases hq2 with hq2 | hq2 | hq2 | hq2 <;>
          simp [hp, hq2, f] at hq ⊢
      match_top := fun p q hq ↦ by
        have hp := p.2; have hq2 := q.2; simp only [squareO4_def, Finset.mem_insert,
          Finset.mem_singleton] at hp hq2
        rcases hp with hp | hp | hp | hp <;> rcases hq2 with hq2 | hq2 | hq2 | hq2 <;>
          simp [hp, hq2, f] at hq ⊢
      bdry_left := fun p hp ↦ by
        have hp2 := p.2; simp only [squareO4_def, Finset.mem_insert, Finset.mem_singleton] at hp2
        rcases hp2 with h | h | h | h <;> simp [h, squareO4_def, f] at hp ⊢
      bdry_right := fun p hp ↦ by
        have hp2 := p.2; simp only [squareO4_def, Finset.mem_insert, Finset.mem_singleton] at hp2
        rcases hp2 with h | h | h | h <;> simp [h, squareO4_def, f] at hp ⊢
      bdry_top := fun p hp ↦ by
        have hp2 := p.2; simp only [squareO4_def, Finset.mem_insert, Finset.mem_singleton] at hp2
        rcases hp2 with h | h | h | h <;> simp [h, squareO4_def, f] at hp ⊢
      bdry_bottom := fun p hp ↦ by
        have hp2 := p.2; simp only [squareO4_def, Finset.mem_insert, Finset.mem_singleton] at hp2
        rcases hp2 with h | h | h | h <;> simp [h, squareO4_def, f] at hp ⊢ }
  ⟨t0, isNOmino_squareO4.isPolyomino.nonempty, by
    let p00 : squareO4 := ⟨(0, 0), by simp [squareO4_def]⟩
    let p01 : squareO4 := ⟨(0, 1), by simp [squareO4_def]⟩
    let p11 : squareO4 := ⟨(1, 1), by simp [squareO4_def]⟩
    let p10 : squareO4 := ⟨(1, 0), by simp [squareO4_def]⟩
    have h1 : (glueGraph t0).Adj p00 p01 :=
      glueGraph_adj.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [t0, p00, f, hc₁]⟩)))
    have h2 : (glueGraph t0).Adj p01 p11 :=
      glueGraph_adj.mpr (Or.inl ⟨rfl, by simp [t0, p01, f, hc₂']⟩)
    have h3 : (glueGraph t0).Adj p11 p10 :=
      glueGraph_adj.mpr (Or.inr (Or.inr (Or.inr ⟨rfl, by simp [t0, p10, f, hc₁]⟩)))
    rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨p00, fun b ↦ ?_⟩
    have hb := b.2; simp only [squareO4_def, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with hb | hb | hb | hb
    · rw [show b = p00 from Subtype.ext hb]
    · exact (Subtype.ext hb : b = p01) ▸ h1.reachable
    · exact (Subtype.ext hb : b = p10) ▸ h1.reachable.trans (h2.reachable.trans h3.reachable)
    · exact (Subtype.ext hb : b = p11) ▸ h1.reachable.trans h2.reachable⟩

private lemma classify_o4_irreducible {P : Finset (ℤ × ℤ)} {c₁ : S} {c₂' : Θ}
    (hc₁ : c₁ ≠ sharpS) (hc₂' : c₂' ≠ sharpΘ)
    (t : IrreducibleWangTiling Θ S P sharpΘ sharpS)
    (hA : ∀ u : P, (t.1.tile u).left = c₂' ∨ (t.1.tile u).right = c₂' →
      t.1.tile u = ⟨sharpΘ, sharpS, c₁, c₂'⟩ ∨ t.1.tile u = ⟨c₂', sharpS, c₁, sharpΘ⟩)
    (hB : ∀ u : P, (t.1.tile u).top = c₁ → t.1.tile u = ⟨sharpΘ, c₁, sharpS, sharpΘ⟩)
    (huse : ∃ u₀ : P, t.1.tile u₀ = ⟨sharpΘ, sharpS, c₁, c₂'⟩ ∨
      t.1.tile u₀ = ⟨c₂', sharpS, c₁, sharpΘ⟩) :
    ∃ v : ℤ × ℤ, squareO4.map (translateEquiv v).toEmbedding = P ∧
      ∀ u : P, t.1.tile u =
        if u.1.2 = v.2 then ⟨sharpΘ, c₁, sharpS, sharpΘ⟩
        else if u.1.1 = v.1 then ⟨sharpΘ, sharpS, c₁, c₂'⟩
        else ⟨c₂', sharpS, c₁, sharpΘ⟩ := by
  have hex_tl : ∃ u₀ : P, t.1.tile u₀ = ⟨sharpΘ, sharpS, c₁, c₂'⟩ := by
    obtain ⟨u₀, htl | htr⟩ := huse
    · exact ⟨u₀, htl⟩
    · have hm : (u₀.1.1 - 1, u₀.1.2) ∈ P := by_contradiction fun hn ↦
        hc₂' ((congrArg WangTile.left htr).symm.trans (t.1.bdry_left u₀ hn))
      let w : P := ⟨(u₀.1.1 - 1, u₀.1.2), hm⟩
      have hwr : (t.1.tile w).right = c₂' :=
        (t.1.match_right w u₀ (Prod.ext (by dsimp [w]; omega) rfl)).trans
          (congrArg WangTile.left htr)
      exact ⟨w, (hA w (Or.inr hwr)).resolve_right fun hwt ↦
        hc₂' (hwr.symm.trans (congrArg WangTile.right hwt))⟩
  obtain ⟨u₀, hu₀⟩ := hex_tl; let x := u₀.1.1; let y := u₀.1.2 - 1
  have hu₀_eq : u₀.1 = (x, y + 1) := Prod.ext rfl (by dsimp [y]; omega)
  have hm11 : (x + 1, y + 1) ∈ P := by_contradiction fun hn ↦
    hc₂' ((congrArg WangTile.right hu₀).symm.trans (t.1.bdry_right u₀ (hu₀_eq ▸ hn)))
  let u₁ : P := ⟨(x + 1, y + 1), hm11⟩
  have hu₁_l : (t.1.tile u₁).left = c₂' :=
    (t.1.match_right u₀ u₁ (by simp [u₁, hu₀_eq])).symm.trans (congrArg WangTile.right hu₀)
  have hu₁ : t.1.tile u₁ = ⟨c₂', sharpS, c₁, sharpΘ⟩ :=
    (hA u₁ (Or.inl hu₁_l)).resolve_left fun h ↦ hc₂' (hu₁_l.symm.trans (congrArg WangTile.left h))
  have hm00 : (x, y) ∈ P := by_contradiction fun hn ↦
    hc₁ ((congrArg WangTile.bottom hu₀).symm.trans
      (t.1.bdry_bottom u₀ (by rwa [show (u₀.1.1, u₀.1.2 - 1) = (x, y) from rfl])))
  let u₂ : P := ⟨(x, y), hm00⟩
  have hu₂ : t.1.tile u₂ = ⟨sharpΘ, c₁, sharpS, sharpΘ⟩ :=
    hB u₂ ((t.1.match_top u₂ u₀ (by simp [u₂, hu₀_eq])).trans (congrArg WangTile.bottom hu₀))
  have hm10 : (x + 1, y) ∈ P := by_contradiction fun hn ↦
    hc₁ ((congrArg WangTile.bottom hu₁).symm.trans
      (t.1.bdry_bottom u₁ (by rwa [show (u₁.1.1, u₁.1.2 - 1) = (x + 1, y) from
        Prod.ext rfl (by dsimp [u₁]; omega)])))
  let u₃ : P := ⟨(x + 1, y), hm10⟩
  have hu₃ : t.1.tile u₃ = ⟨sharpΘ, c₁, sharpS, sharpΘ⟩ :=
    hB u₃ ((t.1.match_top u₃ u₁ (by simp [u₃, u₁])).trans (congrArg WangTile.bottom hu₁))
  let S₀ : Finset (ℤ × ℤ) := {(x, y), (x, y + 1), (x + 1, y), (x + 1, y + 1)}
  have hsub : S₀ ⊆ P := fun z hz ↦ by
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl; exacts [hm00, hu₀_eq ▸ u₀.2, hm10, hm11]
  have hPS₀ : P = S₀ := eq_of_closed_glueGraph t hsub ⟨(x, y), by simp [S₀]⟩ fun a b ha hadj ↦ by
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with ha | ha | ha | ha
    · have : a = u₂ := Subtype.ext ha; subst this
      rcases glueGraph_adj_iff_tile.mp hadj with ⟨hb, h⟩ | ⟨hb, h⟩ | ⟨hb, h⟩ | ⟨hb, h⟩ <;>
        [exact False.elim (h (by simp [hu₂])); exact False.elim (h (by simp [hu₂]));
         exact Or.inr (Or.inl hb); exact False.elim (h (by simp [hu₂]))]
    · have : a = u₀ := Subtype.ext (ha.trans hu₀_eq.symm); subst this
      rcases glueGraph_adj_iff_tile.mp hadj with ⟨hb, h⟩ | ⟨hb, h⟩ | ⟨hb, h⟩ | ⟨hb, h⟩
      · exact Or.inr (Or.inr (Or.inr (by rw [hb, hu₀_eq])))
      · exact False.elim (h (by simp [hu₀]))
      · exact False.elim (h (by simp [hu₀]))
      · exact Or.inl (by rw [hb, hu₀_eq]; simp)
    · have : a = u₃ := Subtype.ext ha; subst this
      rcases glueGraph_adj_iff_tile.mp hadj with ⟨hb, h⟩ | ⟨hb, h⟩ | ⟨hb, h⟩ | ⟨hb, h⟩ <;>
        [exact False.elim (h (by simp [hu₃])); exact False.elim (h (by simp [hu₃]));
         exact Or.inr (Or.inr (Or.inr hb)); exact False.elim (h (by simp [hu₃]))]
    · have : a = u₁ := Subtype.ext ha; subst this
      rcases glueGraph_adj_iff_tile.mp hadj with ⟨hb, h⟩ | ⟨hb, h⟩ | ⟨hb, h⟩ | ⟨hb, h⟩
      · exact False.elim (h (by simp [hu₁]))
      · exact Or.inr (Or.inl (by rw [hb]; dsimp [u₁]; ext <;> [omega; rfl]))
      · exact False.elim (h (by simp [hu₁]))
      · exact Or.inr (Or.inr (Or.inl (by rw [hb]; simp [u₁])))
  refine ⟨(x, y), ?_, fun u ↦ ?_⟩
  · rw [hPS₀]; ext ⟨a, b⟩; simp [S₀, squareO4_def, Prod.ext_iff]; omega
  · have huS : u.1 ∈ S₀ := hPS₀ ▸ u.2
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at huS
    rcases huS with h | h | h | h
    · have : u = u₂ := Subtype.ext h; subst this; simp [u₂, hu₂]
    · have : u = u₀ := Subtype.ext (h.trans hu₀_eq.symm); subst this; simp [hu₀_eq, hu₀]
    · have : u = u₃ := Subtype.ext h; subst this; simp [u₃, hu₃]
    · have : u = u₁ := Subtype.ext h; subst this; simp [u₁, hu₁]

/-- Sharp repaired unweighted Wang decomposition closure under inserting $O_4$. -/
theorem isWangDecomposition_insert_squareO4
    {T : Set (WangTile Θ S)} {M : Set (Finset (ℤ × ℤ))} {c₁ : S} {c₂' : Θ}
    (h : IsWangDecomposition sharpΘ sharpS T M) (hc₁ : c₁ ≠ sharpS) (hc₂' : c₂' ≠ sharpΘ)
    (htop : ∀ t : WangTile Θ S, t.top = c₁ → (t ∈ T ↔ t = ⟨sharpΘ, c₁, sharpS, sharpΘ⟩))
    (hc₂'_abs : ∀ t ∈ T, t.left ≠ c₂' ∧ t.right ≠ c₂')
    (hnot : ∀ Q ∈ M, ¬ RotCongruent Q squareO4) :
    IsWangDecomposition sharpΘ sharpS
      (insert ⟨sharpΘ, sharpS, c₁, c₂'⟩ (insert ⟨c₂', sharpS, c₁, sharpΘ⟩ T))
      (insert squareO4 M) := by
  let t_tl : WangTile Θ S := ⟨sharpΘ, sharpS, c₁, c₂'⟩
  let t_tr : WangTile Θ S := ⟨c₂', sharpS, c₁, sharpΘ⟩
  let t_bot : WangTile Θ S := ⟨sharpΘ, c₁, sharpS, sharpΘ⟩
  let T' : Set (WangTile Θ S) := insert t_tl (insert t_tr T)
  have hbotT : t_bot ∈ T := (htop t_bot rfl).mpr rfl
  have hA_of : ∀ {P : Finset (ℤ × ℤ)} (t : IrreducibleWangTiling Θ S P sharpΘ sharpS),
      (∀ u : P, t.1.tile u ∈ T') →
      (∀ u : P, (t.1.tile u).left = c₂' ∨ (t.1.tile u).right = c₂' →
        t.1.tile u = t_tl ∨ t.1.tile u = t_tr) ∧
      (∀ u : P, (t.1.tile u).top = c₁ → t.1.tile u = t_bot) := fun t ht ↦
    ⟨fun u hc ↦ by
      rcases Set.mem_insert_iff.mp (ht u) with h1 | h23
      · exact Or.inl h1
      · rcases Set.mem_insert_iff.mp h23 with h2 | h3
        · exact Or.inr h2
        · exact False.elim (hc.elim (hc₂'_abs _ h3).1 (hc₂'_abs _ h3).2),
     fun u htu ↦ by
      rcases Set.mem_insert_iff.mp (ht u) with h1 | h23
      · exact False.elim (hc₁ (htu.symm.trans (congrArg WangTile.top h1)))
      · rcases Set.mem_insert_iff.mp h23 with h2 | h3
        · exact False.elim (hc₁ (htu.symm.trans (congrArg WangTile.top h2)))
        · exact (htop _ htu).mp h3⟩
  refine isWangDecomposition_of_normalized fun P hP hPnorm ↦ ?_
  by_cases hO4 : P = squareO4
  · subst hO4
    have hM' : ∃ Q ∈ insert squareO4 M, RotCongruent Q squareO4 :=
      ⟨squareO4, Set.mem_insert _ _, rotCongruent_refl _⟩
    have hnM : ¬ ∃ Q ∈ M, RotCongruent Q squareO4 := fun ⟨Q, hQ, hc⟩ ↦ hnot Q hQ hc
    let t₀ := mkSquareO4Base sharpΘ c₂' sharpS c₁ hc₁ hc₂'
    have ht₀T' : ∀ u : squareO4, t₀.1.tile u ∈ T' := fun u ↦ by
      dsimp only [t₀, mkSquareO4Base]; split_ifs
      exacts [Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hbotT),
        Set.mem_insert _ _, Set.mem_insert_of_mem _ (Set.mem_insert _ _)]
    refine ⟨fun _ ↦ ⟨t₀, ht₀T', fun t ht ↦ ?_⟩, fun hn ↦ False.elim (hn hM')⟩
    have huse : ∃ u₀ : squareO4, t.1.tile u₀ = t_tl ∨ t.1.tile u₀ = t_tr := by
      by_contra hnone; push Not at hnone
      refine (isWangDecomposition_iff.mp h squareO4 hP).2 hnM t fun u ↦ ?_
      rcases Set.mem_insert_iff.mp (ht u) with h1 | h23
      · exact False.elim ((hnone u).1 h1)
      · rcases Set.mem_insert_iff.mp h23 with h2 | h3
        · exact False.elim ((hnone u).2 h2)
        · exact h3
    obtain ⟨hA, hB⟩ := hA_of t ht
    obtain ⟨v', hv', htile⟩ := classify_o4_irreducible hc₁ hc₂' t hA hB huse
    have hv : v' = (0, 0) :=
      translate_unique_of_map_eq (P := squareO4) hP (hv'.trans (map_translate_zero _).symm)
    subst hv; apply Subtype.ext; apply RegionWangTiling.ext; funext u; exact htile u
  · have hnO4 : ¬ RotCongruent squareO4 P := mt (rotCongruent_squareO4_of_norm hPnorm).mp hO4
    have hMiff : (∃ Q ∈ insert squareO4 M, RotCongruent Q P) ↔ ∃ Q ∈ M, RotCongruent Q P :=
      ⟨fun ⟨Q, hQ, hc⟩ ↦ (Set.mem_insert_iff.mp hQ).elim (fun e ↦ False.elim (hnO4 (e ▸ hc)))
        fun hQM ↦ ⟨Q, hQM, hc⟩, fun ⟨Q, hQ, hc⟩ ↦ ⟨Q, Set.mem_insert_of_mem _ hQ, hc⟩⟩
    have hTiff : ∀ t : IrreducibleWangTiling Θ S P sharpΘ sharpS,
        (∀ u : P, t.1.tile u ∈ T') ↔ ∀ u : P, t.1.tile u ∈ T := fun t ↦
      ⟨fun ht ↦ by
        by_cases huse : ∃ u₀ : P, t.1.tile u₀ = t_tl ∨ t.1.tile u₀ = t_tr
        · obtain ⟨hA, hB⟩ := hA_of t ht
          obtain ⟨v, hv, _⟩ := classify_o4_irreducible hc₁ hc₂' t hA hB huse
          exact False.elim (hnO4 (rotCongruent_of_map_translate hv))
        · push Not at huse; intro u
          rcases Set.mem_insert_iff.mp (ht u) with h1 | h23
          · exact False.elim ((huse u).1 h1)
          · rcases Set.mem_insert_iff.mp h23 with h2 | h3
            · exact False.elim ((huse u).2 h2)
            · exact h3,
       fun ht u ↦ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (ht u))⟩
    rw [hMiff]
    refine ⟨fun hM ↦ ?_, fun hnM t ht ↦ (isWangDecomposition_iff.mp h P hP).2 hnM t
      ((hTiff t).mp ht)⟩
    obtain ⟨t₀, ht₀, huniq⟩ := (isWangDecomposition_iff.mp h P hP).1 hM
    exact ⟨t₀, (hTiff t₀).mpr ht₀, fun t ht ↦ huniq t ((hTiff t).mp ht)⟩

/-- Sharp repaired weighted (`K`-)Wang decomposition closure under inserting $O_4$. -/
theorem isWeightedWangDecomposition_insert_squareO4 [Fintype Θ] [Fintype S] [CommSemiring K]
    {T : WangTileSet Θ S K} {M : Set (Finset (ℤ × ℤ))} {c₁ : S} {c₂' : Θ}
    (h : IsWeightedWangDecomposition sharpΘ sharpS T M) (hc₁ : c₁ ≠ sharpS) (hc₂' : c₂' ≠ sharpΘ)
    (htop : ∀ t : WangTile Θ S, t.top = c₁ →
      T t = by classical exact if t = ⟨sharpΘ, c₁, sharpS, sharpΘ⟩ then 1 else 0)
    (hc₂'_abs : ∀ t : WangTile Θ S, (t.left = c₂' ∨ t.right = c₂') → T t = 0)
    (hnot : ∀ Q ∈ M, ¬ RotCongruent Q squareO4) :
    IsWeightedWangDecomposition sharpΘ sharpS
      (T + singleWangSet ⟨sharpΘ, sharpS, c₁, c₂'⟩ + singleWangSet ⟨c₂', sharpS, c₁, sharpΘ⟩)
      (insert squareO4 M) := by
  classical
  let t_tl : WangTile Θ S := ⟨sharpΘ, sharpS, c₁, c₂'⟩
  let t_tr : WangTile Θ S := ⟨c₂', sharpS, c₁, sharpΘ⟩
  let t_bot : WangTile Θ S := ⟨sharpΘ, c₁, sharpS, sharpΘ⟩
  let T' : WangTileSet Θ S K := T + singleWangSet t_tl + singleWangSet t_tr
  have htl_ne_tr : t_tl ≠ t_tr := fun e ↦ hc₂' (congrArg WangTile.left e).symm
  have hT'_tl : T' t_tl = 1 := by
    simp [T', Pi.add_apply, hc₂'_abs t_tl (Or.inr rfl), singleWangSet_of_ne htl_ne_tr]
  have hT'_tr : T' t_tr = 1 := by
    simp [T', Pi.add_apply, hc₂'_abs t_tr (Or.inl rfl), singleWangSet_of_ne htl_ne_tr.symm]
  have hT'_other : ∀ w : WangTile Θ S, w ≠ t_tl → w ≠ t_tr → T' w = T w := fun w h1 h2 ↦ by
    simp [T', Pi.add_apply, singleWangSet_of_ne h1, singleWangSet_of_ne h2]
  have hT'_bot : T' t_bot = 1 := by
    rw [hT'_other t_bot (fun e ↦ hc₁ (congrArg WangTile.top e))
      (fun e ↦ hc₁ (congrArg WangTile.top e)), htop t_bot rfl]
    exact ite_eq_left_iff.mpr fun hn ↦ False.elim (hn rfl)
  have hzero_bad : ∀ {P' : Finset (ℤ × ℤ)} (t : IrreducibleWangTiling Θ S P' sharpΘ sharpS),
      (∃ u₀ : P', t.1.tile u₀ = t_tl ∨ t.1.tile u₀ = t_tr) →
      ¬ (∃ v : ℤ × ℤ, squareO4.map (translateEquiv v).toEmbedding = P' ∧
        ∀ u : P', t.1.tile u =
          if u.1.2 = v.2 then t_bot else if u.1.1 = v.1 then t_tl else t_tr) →
      t.1.weight T' = 0 := fun {P'} t huse hbad ↦ by
    by_cases hA : ∀ u : P', (t.1.tile u).left = c₂' ∨ (t.1.tile u).right = c₂' →
        t.1.tile u = t_tl ∨ t.1.tile u = t_tr
    · by_cases hB : ∀ u : P', (t.1.tile u).top = c₁ → t.1.tile u = t_bot
      · exact False.elim (hbad (classify_o4_irreducible hc₁ hc₂' t hA hB huse))
      · push Not at hB; obtain ⟨u, htu, hne⟩ := hB
        refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
        rw [hT'_other _ (fun e ↦ hc₁ (htu.symm.trans (congrArg WangTile.top e)))
          (fun e ↦ hc₁ (htu.symm.trans (congrArg WangTile.top e))), htop _ htu,
          ite_eq_right_iff.mpr fun e ↦ False.elim (hne e)]
    · push Not at hA; obtain ⟨u, hc, h1, h2⟩ := hA
      exact Finset.prod_eq_zero (Finset.mem_univ u) ((hT'_other _ h1 h2).trans (hc₂'_abs _ hc))
  refine isWeightedWangDecomposition_of_normalized fun P hP hPnorm ↦ ?_
  let pred : IrreducibleWangTiling Θ S P sharpΘ sharpS → Prop :=
    fun t ↦ ∃ u₀ : P, t.1.tile u₀ = t_tl ∨ t.1.tile u₀ = t_tr
  have hsplit : irreducibleWangSum P sharpΘ sharpS T' =
      (∑ t ∈ Finset.univ.filter pred, t.1.weight T') +
      (∑ t ∈ Finset.univ.filter (fun t ↦ ¬ pred t), t.1.weight T') := by
    rw [irreducibleWangSum_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ pred]
  have hnot_pred : (∑ t ∈ Finset.univ.filter (fun t ↦ ¬ pred t), t.1.weight T') =
      irreducibleWangSum P sharpΘ sharpS T := by
    have heq : ∑ t ∈ Finset.univ.filter (fun t ↦ ¬ pred t), t.1.weight T' =
        ∑ t ∈ Finset.univ.filter (fun t ↦ ¬ pred t), t.1.weight T :=
      Finset.sum_congr rfl fun t ht ↦ Finset.prod_congr rfl fun u _ ↦ by
        have hn := (Finset.mem_filter.mp ht).2; dsimp [pred] at hn; push Not at hn
        exact hT'_other _ (hn u).1 (hn u).2
    have hpred0 : ∑ t ∈ Finset.univ.filter pred, t.1.weight T = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by
        obtain ⟨u₀, htl | htr⟩ := (Finset.mem_filter.mp ht).2
        · exact Finset.prod_eq_zero (Finset.mem_univ u₀) (htl ▸ hc₂'_abs t_tl (Or.inr rfl))
        · exact Finset.prod_eq_zero (Finset.mem_univ u₀) (htr ▸ hc₂'_abs t_tr (Or.inl rfl))
    rw [heq, irreducibleWangSum_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ pred,
      hpred0, zero_add]
  rw [hsplit, hnot_pred]
  by_cases hO4 : P = squareO4
  · subst hO4
    have hM' : ∃ Q ∈ insert squareO4 M, RotCongruent Q squareO4 :=
      ⟨squareO4, Set.mem_insert _ _, rotCongruent_refl _⟩
    have hnM : ¬ ∃ Q ∈ M, RotCongruent Q squareO4 := fun ⟨Q, hQ, hc⟩ ↦ hnot Q hQ hc
    let t₀ := mkSquareO4Base sharpΘ c₂' sharpS c₁ hc₁ hc₂'
    have ht₀_pred : t₀ ∈ Finset.univ.filter pred := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨(0, 1), by simp [squareO4_def]⟩,
       Or.inl (by dsimp only [t₀, mkSquareO4Base]; simp [t_tl])⟩
    have ht₀_w : t₀.1.weight T' = 1 := Finset.prod_eq_one fun u _ ↦ by
      dsimp only [t₀, mkSquareO4Base]; split_ifs
      exacts [hT'_bot, hT'_tl, hT'_tr]
    have hpred1 : ∑ t ∈ Finset.univ.filter pred, t.1.weight T' = 1 := by
      rw [Finset.sum_eq_single t₀ (fun t ht hne ↦ hzero_bad t (Finset.mem_filter.mp ht).2
        fun ⟨v', hv', htile⟩ ↦ hne <| by
          have hv : v' = (0, 0) :=
            translate_unique_of_map_eq (P := squareO4) hP (hv'.trans (map_translate_zero _).symm)
          subst hv; apply Subtype.ext; apply RegionWangTiling.ext; funext u; exact htile u)
        (fun habs ↦ False.elim (habs ht₀_pred))]
      exact ht₀_w
    rw [hpred1, h.irreducibleWangSum_eq_zero hP hnM, add_zero]
    exact (ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hM')).symm
  · have hnO4 : ¬ RotCongruent squareO4 P := mt (rotCongruent_squareO4_of_norm hPnorm).mp hO4
    have hMiff : (∃ Q ∈ insert squareO4 M, RotCongruent Q P) ↔ ∃ Q ∈ M, RotCongruent Q P :=
      ⟨fun ⟨Q, hQ, hc⟩ ↦ (Set.mem_insert_iff.mp hQ).elim (fun e ↦ False.elim (hnO4 (e ▸ hc)))
        fun hQM ↦ ⟨Q, hQM, hc⟩, fun ⟨Q, hQ, hc⟩ ↦ ⟨Q, Set.mem_insert_of_mem _ hQ, hc⟩⟩
    have hpred0 : ∑ t ∈ Finset.univ.filter pred, t.1.weight T' = 0 :=
      Finset.sum_eq_zero fun t ht ↦ hzero_bad t (Finset.mem_filter.mp ht).2 fun ⟨v, hv, _⟩ ↦
        hnO4 (rotCongruent_of_map_translate hv)
    rw [hpred0, zero_add, isWeightedWangDecomposition_iff.mp h P hP]
    exact ite_congr (propext hMiff.symm) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-! #### Counterexample to the un-repaired square-tetromino closure (Erratum 4) -/

/-- The 8-tile Wang decomposition of `{dominoI2, straightI3}` over `Fin 4` and `Fin 3`. -/
def erratum4Finset : Finset (WangTile (Fin 4) (Fin 3)) :=
  {⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 1, 2, 0⟩, ⟨0, 2, 0, 0⟩,
   ⟨0, 0, 0, 1⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 2⟩, ⟨2, 0, 0, 0⟩}

/-- Tile set of `erratum4Finset`. -/
def erratum4Tiles : Set (WangTile (Fin 4) (Fin 3)) := (erratum4Finset : Set _)

/-- Tile set obtained by adding the two $O_4$ top tiles without uniqueness of `top = 1`. -/
def erratum4Tiles' : Set (WangTile (Fin 4) (Fin 3)) :=
  insert ⟨0, 0, 1, 3⟩ (insert ⟨3, 0, 1, 0⟩ erratum4Tiles)

lemma erratum4_mem_top_one : (⟨0, 1, 0, 0⟩ : WangTile (Fin 4) (Fin 3)) ∈ erratum4Tiles := by
  simp [erratum4Tiles, erratum4Finset]

lemma erratum4_no_three : ∀ t ∈ erratum4Tiles, t.left ≠ 3 ∧ t.right ≠ 3 := fun t ht ↦ by
  simp only [erratum4Tiles, Finset.mem_coe, erratum4Finset, Finset.mem_insert,
    Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def horizDomino : Finset (ℤ × ℤ) := {(0, 0), (1, 0)}
private def horizStraight : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (2, 0)}

private lemma rotCongruent_erratum4_iff {P : Finset (ℤ × ℤ)} (hnorm : normalizePoly P = P) :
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

private lemma min_coord_eq_zero_of_normalizePoly {P : Finset (ℤ × ℤ)} (hP : P.Nonempty)
    (hnorm : normalizePoly P = P) :
    (P.image Prod.fst).min' (hP.image Prod.fst) = 0 ∧
      (P.image Prod.snd).min' (hP.image Prod.snd) = 0 := by
  let mx := (P.image Prod.fst).min' (hP.image Prod.fst)
  let my := (P.image Prod.snd).min' (hP.image Prod.snd)
  obtain ⟨u₁, hu₁, hx₁⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hP.image Prod.fst))
  obtain ⟨u₂, hu₂, hy₂⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hP.image Prod.snd))
  have hm1 : u₁ + (-mx, -my) ∈ P := by
    rw [← hnorm, normalizePoly_def, dite_eq_left_of_eq_true (eq_true hP)]
    exact Finset.mem_map.mpr ⟨u₁, hu₁, rfl⟩
  have hm2 : u₂ + (-mx, -my) ∈ P := by
    rw [← hnorm, normalizePoly_def, dite_eq_left_of_eq_true (eq_true hP)]
    exact Finset.mem_map.mpr ⟨u₂, hu₂, rfl⟩
  have hle1 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst hm1)
  have hle2 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.snd hm2)
  have hu₁' := hu₁; rw [← hnorm, normalizePoly_def, dite_eq_left_of_eq_true (eq_true hP)] at hu₁'
  obtain ⟨w₁, hw₁, hw₁eq⟩ := Finset.mem_map.mp hu₁'
  have hge1 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst hw₁)
  have hu₂' := hu₂; rw [← hnorm, normalizePoly_def, dite_eq_left_of_eq_true (eq_true hP)] at hu₂'
  obtain ⟨w₂, hw₂, hw₂eq⟩ := Finset.mem_map.mp hu₂'
  have hge2 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.snd hw₂)
  have hfw1 := congrArg Prod.fst hw₁eq; have hfw2 := congrArg Prod.snd hw₂eq
  dsimp at hfw1 hfw2 hle1 hle2; omega

private lemma erratum4_vert_or_horiz {P : Finset (ℤ × ℤ)}
    (t : IrreducibleWangTiling (Fin 4) (Fin 3) P 0 0) (ht : ∀ u : P, t.1.tile u ∈ erratum4Tiles) :
    (∀ u : P, (t.1.tile u).left = 0 ∧ (t.1.tile u).right = 0) ∨
      (∀ u : P, (t.1.tile u).top = 0 ∧ (t.1.tile u).bottom = 0) := by
  have hvh : ∀ u : P, ((t.1.tile u).left = 0 ∧ (t.1.tile u).right = 0) ∨
      ((t.1.tile u).top = 0 ∧ (t.1.tile u).bottom = 0) := fun u ↦ by
    have hu := ht u; simp only [erratum4Tiles, Finset.mem_coe, erratum4Finset,
      Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with h | h | h | h | h | h | h | h <;> simp [h]
  have hadj_vh : ∀ {a b : P}, (glueGraph t.1).Adj a b →
      (((t.1.tile a).left = 0 ∧ (t.1.tile a).right = 0) ↔
       ((t.1.tile b).left = 0 ∧ (t.1.tile b).right = 0)) := fun {a b} hab ↦ by
    have ha := ht a; have hb := ht b
    simp only [erratum4Tiles, Finset.mem_coe, erratum4Finset, Finset.mem_insert,
      Finset.mem_singleton] at ha hb
    rw [glueGraph_adj] at hab
    rcases hab with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · have hm := t.1.match_right a b h
      rcases ha with ha | ha | ha | ha | ha | ha | ha | ha <;>
        rcases hb with hb | hb | hb | hb | hb | hb | hb | hb <;> simp_all
    · have hm := t.1.match_right b a h
      rcases ha with ha | ha | ha | ha | ha | ha | ha | ha <;>
        rcases hb with hb | hb | hb | hb | hb | hb | hb | hb <;> simp_all
    · have hm := t.1.match_top a b h
      rcases ha with ha | ha | ha | ha | ha | ha | ha | ha <;>
        rcases hb with hb | hb | hb | hb | hb | hb | hb | hb <;> simp_all
    · have hm := t.1.match_top b a h
      rcases ha with ha | ha | ha | ha | ha | ha | ha | ha <;>
        rcases hb with hb | hb | hb | hb | hb | hb | hb | hb <;> simp_all
  obtain ⟨u₀, hu₀⟩ := t.2.1
  have hwalk : ∀ {a b : P}, (glueGraph t.1).Walk a b →
      (((t.1.tile a).left = 0 ∧ (t.1.tile a).right = 0) ↔
       ((t.1.tile b).left = 0 ∧ (t.1.tile b).right = 0)) := fun p ↦ by
    induction p with
    | nil => exact Iff.rfl
    | cons had _ ih => exact (hadj_vh had).trans ih
  have hreach : ∀ a b : P, (glueGraph t.1).Reachable a b →
      (((t.1.tile a).left = 0 ∧ (t.1.tile a).right = 0) ↔
       ((t.1.tile b).left = 0 ∧ (t.1.tile b).right = 0)) := fun a b ⟨p⟩ ↦ hwalk p
  rcases hvh ⟨u₀, hu₀⟩ with h0 | h0
  · exact Or.inl fun u ↦ (hreach ⟨u₀, hu₀⟩ u (t.2.2 _ _)).mp h0
  · exact Or.inr fun u ↦ (hvh u).resolve_left fun hu ↦ by
      have h1 := (hreach ⟨u₀, hu₀⟩ u (t.2.2 _ _)).mpr hu
      have hzero : t.1.tile ⟨u₀, hu₀⟩ = ⟨0, 0, 0, 0⟩ := WangTile.ext h1.1 h0.1 h0.2 h1.2
      have hu0 := ht ⟨u₀, hu₀⟩; rw [hzero] at hu0
      exact (by decide : (⟨0, 0, 0, 0⟩ : WangTile (Fin 4) (Fin 3)) ∉ erratum4Finset) hu0

private noncomputable def mkV2 : IrreducibleWangTiling (Fin 4) (Fin 3) dominoI2 0 0 :=
  let t0 : RegionWangTiling (Fin 4) (Fin 3) dominoI2 0 0 :=
    { tile := fun u ↦ if u.1.2 = 0 then ⟨0, 1, 0, 0⟩ else ⟨0, 0, 1, 0⟩
      match_right := by decide, match_top := by decide, bdry_left := by decide
      bdry_right := by decide, bdry_top := by decide, bdry_bottom := by decide }
  ⟨t0, isNOmino_dominoI2.isPolyomino.nonempty, by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    let p0 : dominoI2 := ⟨(0, 0), by decide⟩; let p1 : dominoI2 := ⟨(0, 1), by decide⟩
    have h01 : (glueGraph t0).Adj p0 p1 :=
      glueGraph_adj.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩)))
    refine ⟨p0, fun b ↦ ?_⟩
    have hb := b.2; simp only [dominoI2_def, iOmino_def, Finset.mem_image, Finset.mem_range] at hb
    obtain ⟨i, hi, hbi⟩ := hb
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [show b = p0 from Subtype.ext hbi.symm]
    · exact (Subtype.ext hbi.symm : b = p1) ▸ h01.reachable⟩

private noncomputable def mkV3 : IrreducibleWangTiling (Fin 4) (Fin 3) straightI3 0 0 :=
  let t0 : RegionWangTiling (Fin 4) (Fin 3) straightI3 0 0 :=
    { tile := fun u ↦
        if u.1.2 = 0 then ⟨0, 2, 0, 0⟩ else if u.1.2 = 1 then ⟨0, 1, 2, 0⟩ else ⟨0, 0, 1, 0⟩
      match_right := by decide, match_top := by decide, bdry_left := by decide
      bdry_right := by decide, bdry_top := by decide, bdry_bottom := by decide }
  ⟨t0, isNOmino_straightI3.isPolyomino.nonempty, by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    let p0 : straightI3 := ⟨(0, 0), by decide⟩; let p1 : straightI3 := ⟨(0, 1), by decide⟩
    let p2 : straightI3 := ⟨(0, 2), by decide⟩
    have h01 : (glueGraph t0).Adj p0 p1 :=
      glueGraph_adj.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩)))
    have h12 : (glueGraph t0).Adj p1 p2 :=
      glueGraph_adj.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩)))
    refine ⟨p0, fun b ↦ ?_⟩
    have hb := b.2
    simp only [straightI3_def, iOmino_def, Finset.mem_image, Finset.mem_range] at hb
    obtain ⟨i, hi, hbi⟩ := hb
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [show b = p0 from Subtype.ext hbi.symm]
    · exact (Subtype.ext hbi.symm : b = p1) ▸ h01.reachable
    · exact (Subtype.ext hbi.symm : b = p2) ▸ h01.reachable.trans h12.reachable⟩

private noncomputable def mkH2 : IrreducibleWangTiling (Fin 4) (Fin 3) horizDomino 0 0 :=
  let t0 : RegionWangTiling (Fin 4) (Fin 3) horizDomino 0 0 :=
    { tile := fun u ↦ if u.1.1 = 0 then ⟨0, 0, 0, 1⟩ else ⟨1, 0, 0, 0⟩
      match_right := by decide, match_top := by decide, bdry_left := by decide
      bdry_right := by decide, bdry_top := by decide, bdry_bottom := by decide }
  ⟨t0, ⟨(0, 0), by decide⟩, by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    let p0 : horizDomino := ⟨(0, 0), by decide⟩; let p1 : horizDomino := ⟨(1, 0), by decide⟩
    have h01 : (glueGraph t0).Adj p0 p1 := glueGraph_adj.mpr (Or.inl ⟨rfl, by decide⟩)
    refine ⟨p0, fun b ↦ ?_⟩
    have hb := b.2; simp only [horizDomino, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with hb | hb
    · rw [show b = p0 from Subtype.ext hb]
    · exact (Subtype.ext hb : b = p1) ▸ h01.reachable⟩

private noncomputable def mkH3 : IrreducibleWangTiling (Fin 4) (Fin 3) horizStraight 0 0 :=
  let t0 : RegionWangTiling (Fin 4) (Fin 3) horizStraight 0 0 :=
    { tile := fun u ↦
        if u.1.1 = 0 then ⟨0, 0, 0, 1⟩ else if u.1.1 = 1 then ⟨1, 0, 0, 2⟩ else ⟨2, 0, 0, 0⟩
      match_right := by decide, match_top := by decide, bdry_left := by decide
      bdry_right := by decide, bdry_top := by decide, bdry_bottom := by decide }
  ⟨t0, ⟨(0, 0), by decide⟩, by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    let p0 : horizStraight := ⟨(0, 0), by decide⟩; let p1 : horizStraight := ⟨(1, 0), by decide⟩
    let p2 : horizStraight := ⟨(2, 0), by decide⟩
    have h01 : (glueGraph t0).Adj p0 p1 := glueGraph_adj.mpr (Or.inl ⟨rfl, by decide⟩)
    have h12 : (glueGraph t0).Adj p1 p2 := glueGraph_adj.mpr (Or.inl ⟨rfl, by decide⟩)
    refine ⟨p0, fun b ↦ ?_⟩
    have hb := b.2; simp only [horizStraight, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with hb | hb | hb
    · rw [show b = p0 from Subtype.ext hb]
    · exact (Subtype.ext hb : b = p1) ▸ h01.reachable
    · exact (Subtype.ext hb : b = p2) ▸ h01.reachable.trans h12.reachable⟩

private lemma erratum4_classify_norm {P : Finset (ℤ × ℤ)} (hP : P.Nonempty)
    (hPnorm : normalizePoly P = P) (t : IrreducibleWangTiling (Fin 4) (Fin 3) P 0 0)
    (ht : ∀ u : P, t.1.tile u ∈ erratum4Tiles) :
    (P = dominoI2 ∧ ∀ u : P, t.1.tile u = if u.1.2 = 0 then ⟨0, 1, 0, 0⟩ else ⟨0, 0, 1, 0⟩) ∨
    (P = straightI3 ∧ ∀ u : P, t.1.tile u =
      if u.1.2 = 0 then ⟨0, 2, 0, 0⟩ else if u.1.2 = 1 then ⟨0, 1, 2, 0⟩ else ⟨0, 0, 1, 0⟩) ∨
    (P = horizDomino ∧ ∀ u : P, t.1.tile u = if u.1.1 = 0 then ⟨0, 0, 0, 1⟩ else ⟨1, 0, 0, 0⟩) ∨
    (P = horizStraight ∧ ∀ u : P, t.1.tile u =
      if u.1.1 = 0 then ⟨0, 0, 0, 1⟩ else if u.1.1 = 1 then ⟨1, 0, 0, 2⟩ else ⟨2, 0, 0, 0⟩) := by
  have hm_set : ∀ {u : P}, t.1.tile u ∈ erratum4Tiles →
      t.1.tile u = ⟨0, 1, 0, 0⟩ ∨ t.1.tile u = ⟨0, 0, 1, 0⟩ ∨ t.1.tile u = ⟨0, 1, 2, 0⟩ ∨
      t.1.tile u = ⟨0, 2, 0, 0⟩ ∨ t.1.tile u = ⟨0, 0, 0, 1⟩ ∨ t.1.tile u = ⟨1, 0, 0, 0⟩ ∨
      t.1.tile u = ⟨1, 0, 0, 2⟩ ∨ t.1.tile u = ⟨2, 0, 0, 0⟩ := fun h ↦ by
    simpa [erratum4Tiles, erratum4Finset] using h
  obtain ⟨hmx0, hmy0⟩ := min_coord_eq_zero_of_normalizePoly hP hPnorm
  rcases erratum4_vert_or_horiz t ht with hv | hh
  · have hadj_x : ∀ {a b : P}, (glueGraph t.1).Adj a b → a.1.1 = b.1.1 := fun {a b} hab ↦ by
      rcases glueGraph_adj.mp hab with ⟨_, hn⟩ | ⟨_, hn⟩ | ⟨hb, _⟩ | ⟨hb, _⟩
      · exact False.elim (hn (hv a).2)
      · exact False.elim (hn (hv b).2)
      · have h1 := congrArg Prod.fst hb; dsimp at h1; exact h1.symm
      · have h1 := congrArg Prod.fst hb; dsimp at h1; exact h1
    have hx_eq : ∀ a b : P, a.1.1 = b.1.1 := fun a b ↦ by
      obtain ⟨p⟩ := t.2.2 a b
      induction p with | nil => rfl | cons h _ ih => exact (hadj_x h).trans ih
    obtain ⟨u0, hu0, hu0x⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hP.image Prod.fst))
    have hu0x0 : u0.1 = 0 := by omega
    have hx0 : ∀ u : P, u.1.1 = 0 := fun u ↦ (hx_eq u ⟨u0, hu0⟩).trans hu0x0
    obtain ⟨v0, hv0, hv0y⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hP.image Prod.snd))
    have hv0y0 : v0.2 = 0 := by omega
    have hv0x0 : v0.1 = 0 := hx0 ⟨v0, hv0⟩
    have h00 : (0, 0) ∈ P := (Prod.ext hv0x0 hv0y0 : v0 = (0, 0)) ▸ hv0
    let p0 : P := ⟨(0, 0), h00⟩
    have hnb : ((0 : ℤ), (-1 : ℤ)) ∉ P := fun hm ↦ by
      have := Finset.min'_le (P.image Prod.snd) (-1) (Finset.mem_image.mpr ⟨_, hm, rfl⟩)
      omega
    have hbot0 : (t.1.tile p0).bottom = 0 := t.1.bdry_bottom p0 hnb
    have hp0_cases : t.1.tile p0 = ⟨0, 1, 0, 0⟩ ∨ t.1.tile p0 = ⟨0, 2, 0, 0⟩ := by
      have hlr := hv p0
      rcases hm_set (ht p0) with h | h | h | h | h | h | h | h <;> rw [h] at hbot0 hlr
      · exact Or.inl h
      · exact False.elim (by revert hbot0; decide)
      · exact False.elim (by revert hbot0; decide)
      · exact Or.inr h
      all_goals exact False.elim (by revert hlr; decide)
    rcases hp0_cases with ht0 | ht0
    · have h01 : (0, 1) ∈ P := by_contradiction fun hn ↦ by
        have htop0 := (congrArg WangTile.top ht0).symm.trans (t.1.bdry_top p0 hn)
        revert htop0; decide
      let p1 : P := ⟨(0, 1), h01⟩
      have hm01 : (t.1.tile p1).bottom = 1 :=
        (t.1.match_top p0 p1 rfl).symm.trans (congrArg WangTile.top ht0)
      have ht1 : t.1.tile p1 = ⟨0, 0, 1, 0⟩ := by
        have hlr := hv p1
        rcases hm_set (ht p1) with h | h | h | h | h | h | h | h <;> rw [h] at hm01 hlr
        · exact False.elim (by revert hm01; decide)
        · exact h
        · exact False.elim (by revert hm01; decide)
        · exact False.elim (by revert hm01; decide)
        all_goals exact False.elim (by revert hlr; decide)
      let S₀ : Finset (ℤ × ℤ) := {(0, 0), (0, 1)}
      have hsub : S₀ ⊆ P := fun z hz ↦ by
        simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exacts [h00, h01]
      have hPS₀ : P = S₀ := eq_of_closed_glueGraph t hsub ⟨(0, 0), by simp [S₀]⟩
          fun a b ha hadj ↦ by
        simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
        rcases ha with ha | ha
        · have : a = p0 := Subtype.ext ha; subst this
          rcases glueGraph_adj_iff_tile.mp hadj with ⟨hb, h⟩ | ⟨hb, h⟩ | ⟨hb, h⟩ | ⟨hb, h⟩ <;>
            [exact False.elim (h (by simp [ht0])); exact False.elim (h (by simp [ht0]));
             exact Or.inr (by simpa [p0] using hb); exact False.elim (h (by simp [ht0]))]
        · have : a = p1 := Subtype.ext ha; subst this
          rcases glueGraph_adj_iff_tile.mp hadj with ⟨hb, h⟩ | ⟨hb, h⟩ | ⟨hb, h⟩ | ⟨hb, h⟩ <;>
            [exact False.elim (h (by simp [ht1])); exact False.elim (h (by simp [ht1]));
             exact False.elim (h (by simp [ht1])); exact Or.inl (by simpa [p1] using hb)]
      have hP2 : P = dominoI2 := by
        rw [hPS₀]; ext ⟨a, b⟩; simp [S₀, dominoI2_def, mem_iOmino, Prod.ext_iff]; omega
      refine Or.inl ⟨hP2, fun u ↦ ?_⟩
      have huS : u.1 ∈ S₀ := hPS₀ ▸ u.2
      simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at huS
      rcases huS with h | h
      · have : u = p0 := Subtype.ext h; subst this; simp [p0, ht0]
      · have : u = p1 := Subtype.ext h; subst this; simp [p1, ht1]
    · have h01 : (0, 1) ∈ P := by_contradiction fun hn ↦ by
        have htop0 := (congrArg WangTile.top ht0).symm.trans (t.1.bdry_top p0 hn)
        revert htop0; decide
      let p1 : P := ⟨(0, 1), h01⟩
      have hm01 : (t.1.tile p1).bottom = 2 :=
        (t.1.match_top p0 p1 rfl).symm.trans (congrArg WangTile.top ht0)
      have ht1 : t.1.tile p1 = ⟨0, 1, 2, 0⟩ := by
        have hlr := hv p1
        rcases hm_set (ht p1) with h | h | h | h | h | h | h | h <;> rw [h] at hm01 hlr
        · exact False.elim (by revert hm01; decide)
        · exact False.elim (by revert hm01; decide)
        · exact h
        · exact False.elim (by revert hm01; decide)
        all_goals exact False.elim (by revert hlr; decide)
      have h02 : (0, 2) ∈ P := by_contradiction fun hn ↦ by
        have htop1 := (congrArg WangTile.top ht1).symm.trans (t.1.bdry_top p1 hn)
        revert htop1; decide
      let p2 : P := ⟨(0, 2), h02⟩
      have hm12 : (t.1.tile p2).bottom = 1 :=
        (t.1.match_top p1 p2 rfl).symm.trans (congrArg WangTile.top ht1)
      have ht2 : t.1.tile p2 = ⟨0, 0, 1, 0⟩ := by
        have hlr := hv p2
        rcases hm_set (ht p2) with h | h | h | h | h | h | h | h <;> rw [h] at hm12 hlr
        · exact False.elim (by revert hm12; decide)
        · exact h
        · exact False.elim (by revert hm12; decide)
        · exact False.elim (by revert hm12; decide)
        all_goals exact False.elim (by revert hlr; decide)
      let S₀ : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (0, 2)}
      have hsub : S₀ ⊆ P := fun z hz ↦ by
        simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl; exacts [h00, h01, h02]
      have hPS₀ : P = S₀ := eq_of_closed_glueGraph t hsub ⟨(0, 0), by simp [S₀]⟩
          fun a b ha hadj ↦ by
        simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
        rcases ha with ha | ha | ha
        · have : a = p0 := Subtype.ext ha; subst this
          rcases glueGraph_adj_iff_tile.mp hadj with ⟨hb, h⟩ | ⟨hb, h⟩ | ⟨hb, h⟩ | ⟨hb, h⟩ <;>
            [exact False.elim (h (by simp [ht0])); exact False.elim (h (by simp [ht0]));
             exact Or.inr (Or.inl (by simpa [p0] using hb)); exact False.elim (h (by simp [ht0]))]
        · have : a = p1 := Subtype.ext ha; subst this
          rcases glueGraph_adj_iff_tile.mp hadj with ⟨hb, h⟩ | ⟨hb, h⟩ | ⟨hb, h⟩ | ⟨hb, h⟩ <;>
            [exact False.elim (h (by simp [ht1])); exact False.elim (h (by simp [ht1]));
             exact Or.inr (Or.inr (by simpa [p1] using hb));
             exact Or.inl (by simpa [p1] using hb)]
        · have : a = p2 := Subtype.ext ha; subst this
          rcases glueGraph_adj_iff_tile.mp hadj with ⟨hb, h⟩ | ⟨hb, h⟩ | ⟨hb, h⟩ | ⟨hb, h⟩ <;>
            [exact False.elim (h (by simp [ht2])); exact False.elim (h (by simp [ht2]));
             exact False.elim (h (by simp [ht2])); exact Or.inr (Or.inl (by simpa [p2] using hb))]
      have hP3 : P = straightI3 := by
        rw [hPS₀]; ext ⟨a, b⟩; simp [S₀, straightI3_def, mem_iOmino, Prod.ext_iff]; omega
      refine Or.inr (Or.inl ⟨hP3, fun u ↦ ?_⟩)
      have huS : u.1 ∈ S₀ := hPS₀ ▸ u.2
      simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at huS
      rcases huS with h | h | h
      · have : u = p0 := Subtype.ext h; subst this; simp [p0, ht0]
      · have : u = p1 := Subtype.ext h; subst this; simp [p1, ht1]
      · have : u = p2 := Subtype.ext h; subst this; simp [p2, ht2]
  · let inv (u : P) : ℤ × ℤ := (u.1.1 - ((t.1.tile u).left.val : ℤ), u.1.2)
    have hadj : ∀ {a b : P}, (glueGraph t.1).Adj a b → inv a = inv b := by
      have hpos : ∀ (a b : P), b.1 = (a.1.1 + 1, a.1.2) → (t.1.tile a).right ≠ 0 →
          inv a = inv b := by
        intro a b hb hne; have hmr := t.1.match_right a b hb
        have hstep : ((t.1.tile a).right.val : ℤ) = ((t.1.tile a).left.val : ℤ) + 1 := by
          rcases hm_set (ht a) with h | h | h | h | h | h | h | h <;> rw [h] at hne ⊢ <;>
            first | decide | exact False.elim (by revert hne; decide)
        have hbx := congrArg Prod.fst hb; have hby := congrArg Prod.snd hb
        have hbt : ((t.1.tile a).right.val : ℤ) = ((t.1.tile b).left.val : ℤ) :=
          congrArg (fun x : Fin 4 ↦ (x.val : ℤ)) hmr
        exact Prod.ext (by dsimp [inv] at *; omega) hby.symm
      intro a b hab; rcases glueGraph_adj.mp hab with ⟨hb, hn⟩ | ⟨hb, hn⟩ | ⟨_, hn⟩ | ⟨_, hn⟩
      · exact hpos a b hb hn
      · exact (hpos b a hb hn).symm
      · exact False.elim (hn (hh a).1)
      · exact False.elim (hn (hh b).1)
    have hinv : ∀ a b : P, inv a = inv b := fun a b ↦ by
      obtain ⟨p⟩ := t.2.2 a b
      induction p with | nil => rfl | cons h _ ih => exact (hadj h).trans ih
    obtain ⟨u0, hu0, hu0x⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hP.image Prod.fst))
    have hu0x0 : u0.1 = 0 := by omega
    have hnb : (u0.1 - 1, u0.2) ∉ P := fun hm ↦ by
      have := Finset.min'_le (P.image Prod.fst) _ (Finset.mem_image_of_mem _ hm); omega
    have hleft0 : (t.1.tile ⟨u0, hu0⟩).left = 0 := t.1.bdry_left ⟨u0, hu0⟩ hnb
    have hcoord : ∀ u : P, u.1.2 = u0.2 ∧ u.1.1 = ((t.1.tile u).left.val : ℤ) := fun u ↦ by
      have h := hinv u ⟨u0, hu0⟩; dsimp [inv] at h; rw [hu0x0, hleft0] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact ⟨h2, by dsimp at h1; omega⟩
    have hu0y0 : u0.2 = 0 := by
      have hle := Finset.min'_le (P.image Prod.snd) u0.2 (Finset.mem_image_of_mem _ hu0)
      have hge := Finset.le_min' (P.image Prod.snd) (hP.image Prod.snd) u0.2 fun y hy ↦ by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy; exact (hcoord ⟨z, hz⟩).1.ge
      omega
    have h00 : (0, 0) ∈ P := by
      have hu0eq : u0 = (0, 0) := Prod.ext hu0x0 hu0y0; exact hu0eq ▸ hu0
    have hm1 : (1, 0) ∈ P := by_contradiction fun hn ↦ by
      have h0l : (t.1.tile ⟨(0, 0), h00⟩).left = 0 := Fin.ext (by
        have := (hcoord ⟨(0, 0), h00⟩).2; dsimp at this; omega)
      have h0r : (t.1.tile ⟨(0, 0), h00⟩).right = 1 := by
        have htb := hh ⟨(0, 0), h00⟩
        rcases hm_set (ht ⟨(0, 0), h00⟩) with h | h | h | h | h | h | h | h <;>
          rw [h] at h0l htb ⊢
        all_goals first | exact False.elim (by revert h0l; decide) |
          exact False.elim (by revert htb; decide)
      have hright0 := h0r.symm.trans (t.1.bdry_right ⟨(0, 0), h00⟩ hn); revert hright0; decide
    by_cases hm2 : (2, 0) ∈ P
    · have hP3 : P = horizStraight := Finset.Subset.antisymm (fun z hz ↦ by
        obtain ⟨hy, hx⟩ := hcoord ⟨z, hz⟩; dsimp at hy hx
        have hfin : ((t.1.tile ⟨z, hz⟩).left.val : ℤ) ≤ 2 := by
          rcases hm_set (ht ⟨z, hz⟩) with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
        simp only [horizStraight, Finset.mem_insert, Finset.mem_singleton]
        rcases (by omega : z.1 = 0 ∨ z.1 = 1 ∨ z.1 = 2) with h | h | h
        · exact Or.inl (Prod.ext h (by omega))
        · exact Or.inr (Or.inl (Prod.ext h (by omega)))
        · exact Or.inr (Or.inr (Prod.ext h (by omega)))) (fun z hz ↦ by
        simp only [horizStraight, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl; exacts [h00, hm1, hm2])
      refine Or.inr (Or.inr (Or.inr ⟨hP3, fun u ↦ ?_⟩))
      have hl : ((t.1.tile u).left.val : ℤ) = u.1.1 := (hcoord u).2.symm
      have hu : u.1 ∈ horizStraight := by rw [← hP3]; exact u.2
      simp only [horizStraight, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu | hu | hu <;> rw [hu] at hl ⊢
      · have htb := hh u; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        rcases hm_set (ht u) with h | h | h | h | h | h | h | h <;> rw [h] at hl htb ⊢
        all_goals first | exact False.elim (by revert hl; decide) |
          exact False.elim (by revert htb; decide)
      · have hmr := t.1.match_right u ⟨(2, 0), hm2⟩ (by rw [hu]; rfl)
        have h2l : (t.1.tile ⟨(2, 0), hm2⟩).left = 2 := Fin.ext (by
          have := (hcoord ⟨(2, 0), hm2⟩).2; dsimp at this; omega)
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (by revert h; decide),
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        rcases hm_set (ht u) with h | h | h | h | h | h | h | h <;> rw [h] at hl hmr ⊢
        all_goals first | exact False.elim (by revert hl; decide) |
          exact False.elim (by rw [h2l] at hmr; revert hmr; decide)
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (by revert h; decide),
          ite_eq_right_iff.mpr fun h ↦ False.elim (by revert h; decide)]
        rcases hm_set (ht u) with h | h | h | h | h | h | h | h <;> rw [h] at hl ⊢
        all_goals exact False.elim (by revert hl; decide)
    · have hP2 : P = horizDomino := Finset.Subset.antisymm (fun z hz ↦ by
        obtain ⟨hy, hx⟩ := hcoord ⟨z, hz⟩; dsimp at hy hx
        have hfin : ((t.1.tile ⟨z, hz⟩).left.val : ℤ) ≤ 2 := by
          rcases hm_set (ht ⟨z, hz⟩) with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
        have hne2 : z.1 ≠ 2 := fun h2 ↦ hm2 (by
          rw [← show z = (2, 0) from Prod.ext h2 (by omega)]; exact hz)
        simp only [horizDomino, Finset.mem_insert, Finset.mem_singleton]
        rcases (by omega : z.1 = 0 ∨ z.1 = 1) with h | h
        · exact Or.inl (Prod.ext h (by omega))
        · exact Or.inr (Prod.ext h (by omega))) (fun z hz ↦ by
        simp only [horizDomino, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exacts [h00, hm1])
      refine Or.inr (Or.inr (Or.inl ⟨hP2, fun u ↦ ?_⟩))
      have hl : ((t.1.tile u).left.val : ℤ) = u.1.1 := (hcoord u).2.symm
      have hu : u.1 ∈ horizDomino := by rw [← hP2]; exact u.2
      simp only [horizDomino, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu | hu <;> rw [hu] at hl ⊢
      · have htb := hh u; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        rcases hm_set (ht u) with h | h | h | h | h | h | h | h <;> rw [h] at hl htb ⊢
        all_goals first | exact False.elim (by revert hl; decide) |
          exact False.elim (by revert htb; decide)
      · have hright0 := t.1.bdry_right u (by rw [hu, hP2]; decide)
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (by revert h; decide)]
        rcases hm_set (ht u) with h | h | h | h | h | h | h | h <;> rw [h] at hl hright0 ⊢
        all_goals first | exact False.elim (by revert hl; decide) |
          exact False.elim (by revert hright0; decide)

/-- `erratum4Tiles` is an unweighted Wang decomposition of `{dominoI2, straightI3}`. -/
theorem isWangDecomposition_erratum4Tiles :
    IsWangDecomposition 0 0 erratum4Tiles {dominoI2, straightI3} := by
  refine isWangDecomposition_of_normalized fun P hP hPnorm ↦ ?_
  rw [rotCongruent_erratum4_iff hPnorm]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨mkV2, fun u ↦ by simp only [erratum4Tiles, Finset.mem_coe]; revert u; decide,
        fun t ht ↦ ?_⟩
      rcases erratum4_classify_norm hP hPnorm t ht with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact Subtype.ext (RegionWangTiling.ext (funext h))
      · exact False.elim ((by decide : dominoI2 ≠ straightI3) h)
      · exact False.elim ((by decide : dominoI2 ≠ horizDomino) h)
      · exact False.elim ((by decide : dominoI2 ≠ horizStraight) h)
    · refine ⟨mkV3, fun u ↦ by simp only [erratum4Tiles, Finset.mem_coe]; revert u; decide,
        fun t ht ↦ ?_⟩
      rcases erratum4_classify_norm hP hPnorm t ht with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact False.elim ((by decide : straightI3 ≠ dominoI2) h)
      · exact Subtype.ext (RegionWangTiling.ext (funext h))
      · exact False.elim ((by decide : straightI3 ≠ horizDomino) h)
      · exact False.elim ((by decide : straightI3 ≠ horizStraight) h)
    · refine ⟨mkH2, fun u ↦ by simp only [erratum4Tiles, Finset.mem_coe]; revert u; decide,
        fun t ht ↦ ?_⟩
      rcases erratum4_classify_norm hP hPnorm t ht with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · exact False.elim ((by decide : horizDomino ≠ dominoI2) h)
      · exact False.elim ((by decide : horizDomino ≠ straightI3) h)
      · exact Subtype.ext (RegionWangTiling.ext (funext h))
      · exact False.elim ((by decide : horizDomino ≠ horizStraight) h)
    · refine ⟨mkH3, fun u ↦ by simp only [erratum4Tiles, Finset.mem_coe]; revert u; decide,
        fun t ht ↦ ?_⟩
      rcases erratum4_classify_norm hP hPnorm t ht with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · exact False.elim ((by decide : horizStraight ≠ dominoI2) h)
      · exact False.elim ((by decide : horizStraight ≠ straightI3) h)
      · exact False.elim ((by decide : horizStraight ≠ horizDomino) h)
      · exact Subtype.ext (RegionWangTiling.ext (funext h))
  · intro hn t ht
    rcases erratum4_classify_norm hP hPnorm t ht with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hn (by tauto)

private def erratum4HexominoTiling : IrreducibleWangTiling (Fin 4) (Fin 3) (rectRegion 2 3) 0 0 :=
  let t0 : RegionWangTiling (Fin 4) (Fin 3) (rectRegion 2 3) 0 0 :=
    { tile := fun u ↦
        if u.1.2 = 0 then ⟨0, 2, 0, 0⟩
        else if u.1.2 = 1 then ⟨0, 1, 2, 0⟩
        else if u.1.1 = 0 then ⟨0, 0, 1, 3⟩ else ⟨3, 0, 1, 0⟩
      match_right := by decide, match_top := by decide, bdry_left := by decide
      bdry_right := by decide, bdry_top := by decide, bdry_bottom := by decide }
  ⟨t0, ⟨(0, 0), by decide⟩, by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    let p00 : rectRegion 2 3 := ⟨(0, 0), by decide⟩
    let p01 : rectRegion 2 3 := ⟨(0, 1), by decide⟩
    let p02 : rectRegion 2 3 := ⟨(0, 2), by decide⟩
    let p12 : rectRegion 2 3 := ⟨(1, 2), by decide⟩
    let p11 : rectRegion 2 3 := ⟨(1, 1), by decide⟩
    let p10 : rectRegion 2 3 := ⟨(1, 0), by decide⟩
    have a1 : (glueGraph t0).Adj p00 p01 :=
      glueGraph_adj.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩)))
    have a2 : (glueGraph t0).Adj p01 p02 :=
      glueGraph_adj.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩)))
    have a3 : (glueGraph t0).Adj p02 p12 := glueGraph_adj.mpr (Or.inl ⟨rfl, by decide⟩)
    have a4 : (glueGraph t0).Adj p12 p11 :=
      glueGraph_adj.mpr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩)))
    have a5 : (glueGraph t0).Adj p11 p10 :=
      glueGraph_adj.mpr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩)))
    refine ⟨p00, fun b ↦ ?_⟩
    obtain ⟨⟨hx0, hx2⟩, ⟨hy0, hy3⟩⟩ := mem_rectRegion.mp b.2
    rcases (by omega : b.1.1 = 0 ∨ b.1.1 = 1) with hx | hx <;>
      rcases (by omega : b.1.2 = 0 ∨ b.1.2 = 1 ∨ b.1.2 = 2) with hy | hy | hy
    · rw [show b = p00 from Subtype.ext (Prod.ext hx hy)]
    · exact (Subtype.ext (Prod.ext hx hy) : b = p01) ▸ a1.reachable
    · exact (Subtype.ext (Prod.ext hx hy) : b = p02) ▸ a1.reachable.trans a2.reachable
    · exact (Subtype.ext (Prod.ext hx hy) : b = p10) ▸
        a1.reachable.trans (a2.reachable.trans (a3.reachable.trans
          (a4.reachable.trans a5.reachable)))
    · exact (Subtype.ext (Prod.ext hx hy) : b = p11) ▸
        a1.reachable.trans (a2.reachable.trans (a3.reachable.trans a4.reachable))
    · exact (Subtype.ext (Prod.ext hx hy) : b = p12) ▸
        a1.reachable.trans (a2.reachable.trans a3.reachable)⟩

private lemma erratum4HexominoTiling_mem :
    ∀ u : rectRegion 2 3, erratum4HexominoTiling.1.tile u ∈ erratum4Tiles' := fun u ↦ by
  simp only [erratum4Tiles', Set.mem_insert_iff, erratum4Tiles, Finset.mem_coe]
  revert u; decide

private lemma not_rotCongruent_rectRegion_two_three :
    ¬ ∃ Q ∈ (insert squareO4 {dominoI2, straightI3} : Set (Finset (ℤ × ℤ))),
      RotCongruent Q (rectRegion 2 3) := by
  rintro ⟨Q, hQ, hc⟩
  have h6 : (rectRegion 2 3).card = 6 := by simp
  have hcard := hc.card_eq; rw [h6] at hcard
  rcases hQ with rfl | rfl | rfl
  · have : squareO4.card = 4 := isNOmino_squareO4.card_eq; omega
  · have : dominoI2.card = 2 := isNOmino_dominoI2.card_eq; omega
  · have : straightI3.card = 3 := isNOmino_straightI3.card_eq; omega

/-- `erratum4Tiles'` is NOT a Wang decomposition of `insert squareO4 {dominoI2, straightI3}`
(Erratum 4 disproof). -/
theorem not_isWangDecomposition_erratum4Tiles' :
    ¬ IsWangDecomposition 0 0 erratum4Tiles' (insert squareO4 {dominoI2, straightI3}) := fun h ↦
  (isWangDecomposition_iff.mp h (rectRegion 2 3) ⟨(0, 0), by decide⟩).2
    not_rotCongruent_rectRegion_two_three erratum4HexominoTiling erratum4HexominoTiling_mem

/-- On `rectRegion 2 3`, `erratum4Tiles'` strictly overcounts tilings by
`insert squareO4 {dominoI2, straightI3}` (Erratum 4 numerical discrepancy). -/
theorem regionWangSum_erratum4Tiles'_ne_polyominoTilingCount :
    regionWangSum (rectRegion 2 3) 0 0 (wangSetIndicator (K := ℕ) erratum4Tiles') ≠
      polyominoTilingCount (insert squareO4 {dominoI2, straightI3}) (rectCellsZ2 2 3) := by
  classical
  let M' : Set (Finset (ℤ × ℤ)) := insert squareO4 {dominoI2, straightI3}
  let R := rectRegion 2 3
  have hpos : ∀ {Q : Finset (ℤ × ℤ)} (t : IrreducibleWangTiling (Fin 4) (Fin 3) Q 0 0),
      (∀ u : Q, t.1.tile u ∈ erratum4Tiles') →
      0 < irreducibleWangSum Q 0 0 (wangSetIndicator (K := ℕ) erratum4Tiles') := by
    intro Q t ht
    rw [irreducibleWangSum_def]
    refine lt_of_lt_of_le ?_
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t))
    rw [weight_wangSetIndicator, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn ht)]
    exact Nat.zero_lt_one
  rw [rectCellsZ2_eq_rectRegion, regionWangSum_eq_sum_finpartition_prod]
  have hge : ∀ π : Finpartition R, (if IsPolyominoTiling M' R π then 1 else 0) ≤
      ∏ P : π.parts, irreducibleWangSum P.1 0 0 (wangSetIndicator (K := ℕ) erratum4Tiles') := by
    intro π; split_ifs with hπ
    · refine Nat.one_le_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun P _ ↦ ?_
      have hsub : ∀ Q : Finset (ℤ × ℤ), Q.Nonempty → (∃ X ∈ M', RotCongruent X Q) →
          ∃ t : IrreducibleWangTiling (Fin 4) (Fin 3) Q 0 0,
            ∀ u : Q, t.1.tile u ∈ erratum4Tiles' := by
        intro Q hQ ⟨X, hX, hc⟩; rcases hX with rfl | hX23
        · have hnormO4 : normalizePoly squareO4 = squareO4 :=
            (rotCongruent_squareO4_of_norm (normalizePoly_idempotent squareO4)).mp
              (rotCongruent_normalizePoly squareO4)
          have hnormQ : normalizePoly squareO4 = normalizePoly Q := hnormO4.trans
            ((rotCongruent_squareO4_of_norm (normalizePoly_idempotent Q)).mp
              (rotCongruent_trans hc (rotCongruent_normalizePoly Q))).symm
          obtain ⟨v, hv⟩ := exists_translate_eq_of_normalizePoly_eq hnormQ
          rw [← hv]
          refine ⟨(irreducibleWangTilingTranslateEquiv v squareO4 0 0).symm
            (mkSquareO4Base 0 3 0 1 (by decide) (by decide)), fun u ↦ ?_⟩
          rw [irreducibleWangTilingTranslateEquiv_symm_tile]
          dsimp only [mkSquareO4Base]; split_ifs
          · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ erratum4_mem_top_one)
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · obtain ⟨t₀, ht₀, _⟩ :=
            (isWangDecomposition_iff.mp isWangDecomposition_erratum4Tiles Q hQ).1 ⟨X, hX23, hc⟩
          exact ⟨t₀, fun u ↦ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (ht₀ u))⟩
      obtain ⟨t₀, ht₀⟩ := hsub P.1 (π.nonempty_of_mem_parts P.2) (hπ P.1 P.2)
      exact Nat.ne_of_gt (hpos t₀ ht₀)
    · exact Nat.zero_le _
  let π₀ : Finpartition R := Finpartition.indiscrete (by decide : R ≠ ⊥)
  have hnot_π₀ : ¬ IsPolyominoTiling M' R π₀ := fun h ↦
    not_rotCongruent_rectRegion_two_three (h R (Finset.mem_singleton_self R))
  have hpos_π₀ : 0 < ∏ P : π₀.parts,
      irreducibleWangSum P.1 0 0 (wangSetIndicator (K := ℕ) erratum4Tiles') := by
    refine Finset.prod_pos fun P _ ↦ ?_
    have hPR : P.1 = R := Finset.mem_singleton.mp P.2
    rw [hPR]
    exact hpos erratum4HexominoTiling erratum4HexominoTiling_mem
  have hlt : (∑ π : Finpartition R, if IsPolyominoTiling M' R π then 1 else 0) <
      ∑ π : Finpartition R,
        ∏ P : π.parts, irreducibleWangSum P.1 0 0 (wangSetIndicator (K := ℕ) erratum4Tiles') :=
    Finset.sum_lt_sum (fun π _ ↦ hge π)
      ⟨π₀, Finset.mem_univ π₀, by simp only [hnot_π₀, ↓reduceIte]; exact hpos_π₀⟩
  have hcount : (∑ π : Finpartition R, if IsPolyominoTiling M' R π then 1 else 0) =
      polyominoTilingCount M' R := by
    rw [Finset.sum_boole, Nat.cast_id, polyominoTilingCount_def]
    exact (Fintype.card_subtype (IsPolyominoTiling M' R)).symm
  rw [hcount] at hlt; exact ne_of_gt hlt

end ExistenceAndClosures

end Papers.arxiv_2503_17698
