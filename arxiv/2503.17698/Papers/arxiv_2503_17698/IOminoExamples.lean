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
import Mathlib.Tactic.Ring

/-!
# I-Shaped Polyomino Wang Decompositions, Growing Method, and Erratum 3

This module formalizes Section 4.1 (`arXiv:2503.17698v4`, lines 979–1209) under standard Lean
axioms:
1. **Example 4.1 (`iOminoSet`) and Erratum 3**:
   - The printed 5-tile set `iOminoPrinted5` (`lines 1007–1008`) actually decomposes
     `{monoI1, dominoI2}` rather than `iOminoSet`, failing on `straightI3` and giving
     `regionWangSum = 3 ≠ 4 = polyominoTilingCount iOminoSet (rectRegion 1 3)` on `1 × 3`.
   - The repaired 7-tile set `iOminoAllTiles` adds the two interior continuation tiles
     `⟨true, false, false, true⟩` and `⟨false, true, true, false⟩`, yielding a Wang decomposition
     of `iOminoSet`, the helicoid enumeration corollary, the `l = 1` column formula `2 ^ (h - 1)`
     for `1 ≤ h`, Table 1 entries for `(1, 1)`, `(1, 2)`, `(1, 3)`, `(2, 1)`, `(2, 2)`, `(2, 3)`,
     and the unsigned 32-bit overflow bound `u32_overflow_bound_iOminoAllTiles`
     (`3 * 1431655765 < 2 ^ 32 ≤ 3 * 1431655766`).
2. **General "tiles growing" method**: for any `N : ℕ` (`[NeZero N]`) and finite `S : Finset ℕ`
   with `∀ k ∈ S, 2 ≤ k ∧ k ≤ N`, `iOminoGrowingTiles N S` is a Wang decomposition of
   `{ P | ∃ k ∈ S, P = iOmino k }`, together with its `monoI1`-insertion closure.
3. **Examples `ex:I2+I3`, `ex:I2`, `ex:I3` and `i1i2i3Tiles`**: explicit instantiations matching
   the paper's tile sets verbatim.

## Source correspondence

* `TilEnumbyTNC_prepv1.tex` (`arXiv:2503.17698v4`):
  Subsection 4.1 (lines 979–1209), including Table `tab:I_enum`, Example `ex:I2+I3`,
  Example `ex:I2`, and Example `ex:I3`.

## Formalization Notes

* **Erratum 3 (Subsection 4.1, lines 1007–1008 of `arXiv:2503.17698v4`)**: the printed 5-tile set
  `iOminoPrinted5` omits the two interior continuation tiles `⟨1, ♯, ♯, 1⟩` and `⟨♯, 1, 1, ♯⟩`
  and therefore decomposes `{I₁, I₂}` rather than all I-shaped polyominoes (`I₃` cannot be
  formed, and on `rectRegion 1 3` the Wang sum is `3 ≠ 4`). Adding those two tiles produces the
  7-tile decomposition `iOminoAllTiles` of `iOminoSet`.
-/

public section

namespace Papers.arxiv_2503_17698

open Combinatorics.Grid

/-! ### Tile-set definitions and membership API -/

section TileSetDefs

/-- The printed 5-tile set on `Bool` (`false = ♯`, `true = 1`) from lines 1007–1008 of
`arXiv:2503.17698v4`. -/
def iOminoPrinted5 : Set (WangTile Bool Bool) :=
  {⟨false, false, false, false⟩, ⟨false, false, false, true⟩, ⟨true, false, false, false⟩,
   ⟨false, false, true, false⟩, ⟨false, true, false, false⟩}

lemma iOminoPrinted5_def :
    iOminoPrinted5 =
      {⟨false, false, false, false⟩, ⟨false, false, false, true⟩, ⟨true, false, false, false⟩,
       ⟨false, false, true, false⟩, ⟨false, true, false, false⟩} := by rfl

@[simp, grind =] lemma mem_iOminoPrinted5 {t : WangTile Bool Bool} :
    t ∈ iOminoPrinted5 ↔
      t = ⟨false, false, false, false⟩ ∨ t = ⟨false, false, false, true⟩ ∨
      t = ⟨true, false, false, false⟩ ∨ t = ⟨false, false, true, false⟩ ∨
      t = ⟨false, true, false, false⟩ := by rfl

/-- The repaired 7-tile set on `Bool` (`false = ♯`, `true = 1`) for all I-shaped polyominoes
`iOminoSet`, adding `⟨true, false, false, true⟩` and `⟨false, true, true, false⟩`. -/
def iOminoAllTiles : Set (WangTile Bool Bool) :=
  insert ⟨true, false, false, true⟩ (insert ⟨false, true, true, false⟩ iOminoPrinted5)

lemma iOminoAllTiles_def :
    iOminoAllTiles =
      insert ⟨true, false, false, true⟩ (insert ⟨false, true, true, false⟩ iOminoPrinted5) := by
  rfl

@[simp, grind =] lemma mem_iOminoAllTiles {t : WangTile Bool Bool} :
    t ∈ iOminoAllTiles ↔
      (t.left = false ∧ t.right = false) ∨ (t.top = false ∧ t.bottom = false) := by
  rcases t with ⟨l, tp, b, r⟩
  simp only [iOminoAllTiles_def, Set.mem_insert_iff, mem_iOminoPrinted5]
  cases l <;> cases tp <;> cases b <;> cases r <;> decide

/-- General "tiles growing" Wang tile set on `Fin N` (`0 = ♯`) for a finite subset `S` of
I-shaped polyomino lengths (lines 1173–1186). -/
def iOminoGrowingTiles (N : ℕ) [NeZero N] (S : Finset ℕ) : Set (WangTile (Fin N) (Fin N)) :=
  { t |
    (∃ k ∈ S, ∃ _ : 2 ≤ k ∧ k ≤ N, t = ⟨0, 0, 0, ⟨k - 1, by omega⟩⟩) ∨
    (∃ k ∈ S, ∃ _ : 2 ≤ k ∧ k ≤ N, t = ⟨0, 0, ⟨k - 1, by omega⟩, 0⟩) ∨
    (∃ i : ℕ, ∃ hi : 1 ≤ i ∧ i + 1 < N, t = ⟨⟨i + 1, hi.2⟩, 0, 0, ⟨i, by omega⟩⟩) ∨
    (∃ i : ℕ, ∃ hi : 1 ≤ i ∧ i + 1 < N, t = ⟨0, ⟨i + 1, hi.2⟩, ⟨i, by omega⟩, 0⟩) ∨
    (∃ _ : 2 ≤ N, t = ⟨⟨1, by omega⟩, 0, 0, 0⟩) ∨
    (∃ _ : 2 ≤ N, t = ⟨0, ⟨1, by omega⟩, 0, 0⟩) }

lemma iOminoGrowingTiles_def (N : ℕ) [NeZero N] (S : Finset ℕ) :
    iOminoGrowingTiles N S = { t |
      (∃ k ∈ S, ∃ _ : 2 ≤ k ∧ k ≤ N, t = ⟨0, 0, 0, ⟨k - 1, by omega⟩⟩) ∨
      (∃ k ∈ S, ∃ _ : 2 ≤ k ∧ k ≤ N, t = ⟨0, 0, ⟨k - 1, by omega⟩, 0⟩) ∨
      (∃ i : ℕ, ∃ hi : 1 ≤ i ∧ i + 1 < N, t = ⟨⟨i + 1, hi.2⟩, 0, 0, ⟨i, by omega⟩⟩) ∨
      (∃ i : ℕ, ∃ hi : 1 ≤ i ∧ i + 1 < N, t = ⟨0, ⟨i + 1, hi.2⟩, ⟨i, by omega⟩, 0⟩) ∨
      (∃ _ : 2 ≤ N, t = ⟨⟨1, by omega⟩, 0, 0, 0⟩) ∨
      (∃ _ : 2 ≤ N, t = ⟨0, ⟨1, by omega⟩, 0, 0⟩) } := by rfl

lemma mem_iOminoGrowingTiles {N : ℕ} [NeZero N] {S : Finset ℕ} {t : WangTile (Fin N) (Fin N)} :
    t ∈ iOminoGrowingTiles N S ↔
      (∃ k ∈ S, 2 ≤ k ∧ k ≤ N ∧
        t.left = 0 ∧ t.top = 0 ∧ t.bottom = 0 ∧ t.right.val = k - 1) ∨
      (∃ k ∈ S, 2 ≤ k ∧ k ≤ N ∧
        t.left = 0 ∧ t.top = 0 ∧ t.bottom.val = k - 1 ∧ t.right = 0) ∨
      (∃ i : ℕ, 1 ≤ i ∧ i + 1 < N ∧
        t.left.val = i + 1 ∧ t.top = 0 ∧ t.bottom = 0 ∧ t.right.val = i) ∨
      (∃ i : ℕ, 1 ≤ i ∧ i + 1 < N ∧
        t.left = 0 ∧ t.top.val = i + 1 ∧ t.bottom.val = i ∧ t.right = 0) ∨
      (2 ≤ N ∧ t.left.val = 1 ∧ t.top = 0 ∧ t.bottom = 0 ∧ t.right = 0) ∨
      (2 ≤ N ∧ t.left = 0 ∧ t.top.val = 1 ∧ t.bottom = 0 ∧ t.right = 0) := by
  rw [iOminoGrowingTiles_def, Set.mem_ofPred_eq]; rcases t with ⟨l, tp, b, r⟩
  simp only [WangTile.mk.injEq, Fin.ext_iff, Fin.val_zero, exists_prop, and_assoc]

/-- The 8-tile Wang tile set for `{I₂, I₃}` (Example `ex:I2+I3`, lines 1143–1147). -/
def i2i3Tiles : Set (WangTile (Fin 3) (Fin 3)) := iOminoGrowingTiles 3 {2, 3}
/-- The 4-tile Wang tile set for `{I₂}` (Example `ex:I2`, lines 1193–1196). -/
def i2Tiles : Set (WangTile (Fin 2) (Fin 2)) := iOminoGrowingTiles 2 {2}
/-- The 6-tile Wang tile set for `{I₃}` (Example `ex:I3`, lines 1204–1208). -/
def i3Tiles : Set (WangTile (Fin 3) (Fin 3)) := iOminoGrowingTiles 3 {3}
/-- The 9-tile Wang tile set for `{I₁, I₂, I₃}` obtained by inserting the monomino tile. -/
def i1i2i3Tiles : Set (WangTile (Fin 3) (Fin 3)) := insert ⟨0, 0, 0, 0⟩ i2i3Tiles

lemma i2i3Tiles_def : i2i3Tiles = iOminoGrowingTiles 3 {2, 3} := by rfl
lemma i2Tiles_def : i2Tiles = iOminoGrowingTiles 2 {2} := by rfl
lemma i3Tiles_def : i3Tiles = iOminoGrowingTiles 3 {3} := by rfl
lemma i1i2i3Tiles_def : i1i2i3Tiles = insert ⟨0, 0, 0, 0⟩ i2i3Tiles := by rfl

end TileSetDefs

/-! ### Shared geometry, anti-diagonal transpose duality, and vertical I-omino reduction -/

section SharedGeometry

private def horizIOmino (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range n).image fun i : ℕ ↦ ((i : ℤ), (0 : ℤ))

private lemma mem_horizIOmino {n : ℕ} {u : ℤ × ℤ} :
    u ∈ horizIOmino n ↔ 0 ≤ u.1 ∧ u.1 < n ∧ u.2 = 0 := by
  simp only [horizIOmino, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨i, hi, h⟩ ↦ h ▸ ⟨Int.natCast_nonneg i, Int.ofNat_lt.mpr hi, rfl⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨u.1.toNat, by omega, Prod.ext (by omega) h3.symm⟩⟩

private lemma zero_nat_mem_iOmino {n : ℕ} (y : ℕ) (hy : y < n) : (0, (y : ℤ)) ∈ iOmino n :=
  mem_iOmino.mpr ⟨rfl, Int.natCast_nonneg y, Int.ofNat_lt.mpr hy⟩

private lemma zero_zero_mem_iOmino {n : ℕ} (hn : 0 < n) : (0, 0) ∈ iOmino n :=
  zero_nat_mem_iOmino 0 hn

private lemma zero_one_mem_iOmino {n : ℕ} (hn : 2 ≤ n) : (0, 1) ∈ iOmino n :=
  zero_nat_mem_iOmino 1 (by omega)

private lemma monoI1_eq_singleton : monoI1 = ({(0, 0)} : Finset (ℤ × ℤ)) := by
  rw [monoI1_def]; ext ⟨x, y⟩; simp [mem_iOmino]; omega

private lemma min_coord_eq_zero_of_normalizePoly {P : Finset (ℤ × ℤ)} (hP : P.Nonempty)
    (hnorm : normalizePoly P = P) :
    (P.image Prod.fst).min' (hP.image Prod.fst) = 0 ∧
      (P.image Prod.snd).min' (hP.image Prod.snd) = 0 := by
  let mx := (P.image Prod.fst).min' (hP.image Prod.fst)
  let my := (P.image Prod.snd).min' (hP.image Prod.snd)
  obtain ⟨u₁, hu₁, _⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hP.image Prod.fst))
  obtain ⟨u₂, hu₂, _⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hP.image Prod.snd))
  have hnorm_mem : ∀ u ∈ P, u + (-mx, -my) ∈ P := fun u hu ↦ by
    rw [← hnorm, normalizePoly_def, dite_eq_left_of_eq_true (eq_true hP)]
    exact Finset.mem_map.mpr ⟨u, hu, rfl⟩
  have hle1 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst (hnorm_mem u₁ hu₁))
  have hle2 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.snd (hnorm_mem u₂ hu₂))
  have hpre : ∀ u ∈ P, ∃ w ∈ P, w + (-mx, -my) = u := fun u hu ↦ by
    rw [← hnorm, normalizePoly_def, dite_eq_left_of_eq_true (eq_true hP)] at hu
    exact Finset.mem_map.mp hu
  obtain ⟨w₁, hw₁, hw₁eq⟩ := hpre u₁ hu₁; obtain ⟨w₂, hw₂, hw₂eq⟩ := hpre u₂ hu₂
  have hge1 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst hw₁)
  have hge2 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.snd hw₂)
  have hfw1 := congrArg Prod.fst hw₁eq; have hfw2 := congrArg Prod.snd hw₂eq
  dsimp at hfw1 hfw2 hle1 hle2; omega

private lemma eq_monoI1_of_card_eq_one {P : Finset (ℤ × ℤ)} (hP : P.Nonempty)
    (hPnorm : normalizePoly P = P) (hc : P.card = 1) : P = monoI1 := by
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc
  obtain ⟨hx0, hy0⟩ := min_coord_eq_zero_of_normalizePoly hP hPnorm
  simp only [Finset.image_singleton, Finset.min'_singleton] at hx0 hy0
  have hu0 : u = (0, 0) := Prod.ext hx0 hy0
  rw [hu0, monoI1_eq_singleton]

private lemma singleton_tile_eq {Θ S : Type*} {sharpΘ : Θ} {sharpS : S}
    (t : IrreducibleWangTiling Θ S {(0, 0)} sharpΘ sharpS) (u : ({(0, 0)} : Finset (ℤ × ℤ))) :
    t.1.tile u = ⟨sharpΘ, sharpS, sharpS, sharpΘ⟩ := by
  have hu : u.1 = (0, 0) := Finset.mem_singleton.mp u.2
  ext <;> [exact t.1.bdry_left u (by simp [hu]); exact t.1.bdry_top u (by simp [hu]);
    exact t.1.bdry_bottom u (by simp [hu]); exact t.1.bdry_right u (by simp [hu])]

private lemma normalizePoly_eq_self_of_min_zero {P : Finset (ℤ × ℤ)} (h0 : (0, 0) ∈ P)
    (hnonneg : ∀ u ∈ P, 0 ≤ u.1 ∧ 0 ≤ u.2) : normalizePoly P = P := by
  have hne : P.Nonempty := ⟨(0, 0), h0⟩
  have hmx : (P.image Prod.fst).min' (hne.image Prod.fst) = 0 :=
    le_antisymm (Finset.min'_le _ 0 (Finset.mem_image.mpr ⟨(0, 0), h0, rfl⟩))
      (Finset.le_min' _ _ _ fun _ hx ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx; exact (hnonneg u hu).1)
  have hmy : (P.image Prod.snd).min' (hne.image Prod.snd) = 0 :=
    le_antisymm (Finset.min'_le _ 0 (Finset.mem_image.mpr ⟨(0, 0), h0, rfl⟩))
      (Finset.le_min' _ _ _ fun _ hy ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy; exact (hnonneg u hu).2)
  rw [normalizePoly_def]; simp only [hne, ↓reduceDIte, hmx, hmy]
  ext u; simp only [Finset.mem_map, Equiv.toEmbedding_apply, translateEquiv_apply]
  exact ⟨fun ⟨a, ha, h⟩ ↦ by
      rwa [← show a = u from Prod.ext (by have := congrArg Prod.fst h; dsimp at this; omega)
        (by have := congrArg Prod.snd h; dsimp at this; omega)],
    fun hu ↦ ⟨u, hu, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩⟩

private lemma rotCongruent_iOmino_of_norm {n : ℕ} (hn : 1 ≤ n) {P : Finset (ℤ × ℤ)}
    (hnorm : normalizePoly P = P) :
    RotCongruent (iOmino n) P ↔ P = iOmino n ∨ P = horizIOmino n := by
  have hnormI : normalizePoly (iOmino n) = iOmino n :=
    normalizePoly_eq_self_of_min_zero (zero_zero_mem_iOmino hn) fun u hu ↦ by
      have := mem_iOmino.mp hu; omega
  have hnormH : normalizePoly (horizIOmino n) = horizIOmino n :=
    normalizePoly_eq_self_of_min_zero (mem_horizIOmino.mpr ⟨le_rfl, by omega, rfl⟩) fun u hu ↦ by
      have := mem_horizIOmino.mp hu; omega
  have hk0 : (iOmino n).map (rotK 0).toEmbedding = iOmino n := by
    ext u; simp only [Finset.mem_map, Equiv.toEmbedding_apply, rotK_zero, exists_eq_right]
  have hk2 : (iOmino n).map (rotK 2).toEmbedding =
      (iOmino n).map (translateEquiv (0, -((n - 1 : ℕ) : ℤ))).toEmbedding := by
    ext ⟨x, y⟩; simp only [Finset.mem_map, Equiv.toEmbedding_apply, rotK_two, translateEquiv_apply,
      mem_iOmino, Prod.exists, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
    refine ⟨fun ⟨_, b, ⟨rfl, _⟩, hx, hy⟩ ↦ ?_, fun ⟨_, b, ⟨rfl, _⟩, hx, hy⟩ ↦ ?_⟩ <;>
      · dsimp at hx hy ⊢
        exact ⟨0, (n - 1 : ℕ) - b, ⟨rfl, by omega, by omega⟩, by omega, by omega⟩
  have hk3 : (iOmino n).map (rotK 3).toEmbedding = horizIOmino n := by
    ext ⟨x, y⟩; simp only [Finset.mem_map, Equiv.toEmbedding_apply, rotK_three, mem_iOmino,
      mem_horizIOmino, Prod.exists, Prod.ext_iff]
    exact ⟨fun ⟨_, b, ⟨rfl, _⟩, hx, hy⟩ ↦ by dsimp at hx hy; exact ⟨by omega, by omega, by omega⟩,
      fun ⟨hx0, hxn, hy0⟩ ↦ ⟨0, x, ⟨rfl, hx0, hxn⟩, rfl, by dsimp; omega⟩⟩
  have hk1 : (iOmino n).map (rotK 1).toEmbedding =
      (horizIOmino n).map (translateEquiv (-((n - 1 : ℕ) : ℤ), 0)).toEmbedding := by
    ext ⟨x, y⟩; simp only [Finset.mem_map, Equiv.toEmbedding_apply, rotK_one,
      translateEquiv_apply, mem_iOmino, mem_horizIOmino, Prod.exists, Prod.ext_iff,
      Prod.fst_add, Prod.snd_add]
    exact ⟨fun ⟨_, b, ⟨rfl, _⟩, hx, hy⟩ ↦
        ⟨(n - 1 : ℕ) - b, 0, ⟨by omega, by omega, rfl⟩, by omega, by omega⟩,
      fun ⟨w₁, w₂, ⟨hw0, hwn, hw2⟩, hx, hy⟩ ↦ by
        subst hw2
        exact ⟨0, (n - 1 : ℕ) - w₁, ⟨rfl, by omega, by omega⟩, by omega, by omega⟩⟩
  rw [rotCongruent_iff_mem_rotOrientations, hnorm, mem_rotOrientations]
  constructor
  · rintro ⟨k, rfl⟩
    have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    rcases hkc with rfl | rfl | rfl | rfl
    · exact Or.inl (by rw [hk0, hnormI])
    · exact Or.inr (by rw [hk1, normalizePoly_translate, hnormH])
    · exact Or.inl (by rw [hk2, normalizePoly_translate, hnormI])
    · exact Or.inr (by rw [hk3, hnormH])
  · rintro (rfl | rfl) <;> [exact ⟨0, by rw [hk0, hnormI]⟩; exact ⟨3, by rw [hk3, hnormH]⟩]

private def antiDiagEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun v := (-v.2, -v.1)
  invFun v := (-v.2, -v.1)
  left_inv _ := by ext <;> dsimp <;> omega
  right_inv _ := by ext <;> dsimp <;> omega

private def antiDiagPoly (P : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  P.map antiDiagEquiv.toEmbedding

private lemma mem_antiDiagPoly {P : Finset (ℤ × ℤ)} {w : ℤ × ℤ} :
    w ∈ antiDiagPoly P ↔ (-w.2, -w.1) ∈ P := by
  simp only [antiDiagPoly, Finset.mem_map, Equiv.toEmbedding_apply, antiDiagEquiv, Prod.ext_iff]
  exact ⟨fun ⟨u, hu, h1, h2⟩ ↦ by
      dsimp at h1 h2; rwa [← show u = (-w.2, -w.1) from Prod.ext (by omega) (by omega)],
    fun hw ↦ ⟨(-w.2, -w.1), hw, by dsimp; omega, by dsimp; omega⟩⟩

private lemma translate_iOmino_eq_antiDiagPoly_horizIOmino {n : ℕ} (hn : 1 ≤ n) :
    (iOmino n).map (translateEquiv (0, -((n - 1 : ℕ) : ℤ))).toEmbedding =
      antiDiagPoly (horizIOmino n) := by
  ext ⟨x, y⟩
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, translateEquiv_apply, mem_iOmino,
    mem_antiDiagPoly, mem_horizIOmino, Prod.exists, Prod.ext_iff]
  exact ⟨fun ⟨_, b, ⟨rfl, _⟩, hx, hy⟩ ↦ by dsimp at hx hy; omega,
    fun ⟨hx0, hxn, hy0⟩ ↦ ⟨0, ((n - 1 : ℕ) : ℤ) + y, ⟨rfl, by omega, by omega⟩,
      by dsimp; omega, by dsimp; omega⟩⟩

private lemma horizIOmino_of_antiDiag_translate {P : Finset (ℤ × ℤ)} (hP : P.Nonempty)
    (hPnorm : normalizePoly P = P) {n : ℕ} (hn : 1 ≤ n) {v : ℤ × ℤ}
    (h : (iOmino n).map (translateEquiv v).toEmbedding = antiDiagPoly P) :
    P = horizIOmino n := by
  have hmem : ∀ z : ℤ × ℤ, z ∈ P ↔ ∃ y : ℕ, y < n ∧ (-z.2, -z.1) = (v.1, (y : ℤ) + v.2) :=
    fun z ↦ by
      have hz : (-z.2, -z.1) ∈ antiDiagPoly P ↔ z ∈ P := by rw [mem_antiDiagPoly]; simp
      rw [← hz, ← h, Finset.mem_map]
      simp only [Equiv.toEmbedding_apply, translateEquiv_apply, mem_iOmino, Prod.exists,
        Prod.ext_iff]
      exact ⟨fun ⟨_, b, ⟨rfl, _⟩, h1, h2⟩ ↦ ⟨b.toNat, by omega, by dsimp at h1 h2; omega,
          by dsimp at h1 h2; omega⟩,
        fun ⟨y, hy, h1, h2⟩ ↦ ⟨0, y, ⟨rfl, by omega, by omega⟩, by dsimp at h1 h2 ⊢; omega,
          by dsimp at h1 h2 ⊢; omega⟩⟩
  obtain ⟨hmx0, _⟩ := min_coord_eq_zero_of_normalizePoly hP hPnorm
  obtain ⟨u₁, hu₁, hu₁x⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hP.image Prod.fst))
  obtain ⟨y₁, hy₁, hy₁eq⟩ := (hmem u₁).mp hu₁
  obtain ⟨u₀, hu₀, _⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hP.image Prod.snd))
  obtain ⟨y₀, _, hy₀⟩ := (hmem u₀).mp hu₀
  have hv1 : v.1 = 0 := by have := congrArg Prod.fst hy₀; dsimp at this; omega
  have hle_x : 0 ≤ -v.2 - ((n - 1 : ℕ) : ℤ) := by
    have hmin_x := Finset.min'_le (P.image Prod.fst) (-v.2 - ((n - 1 : ℕ) : ℤ))
      (Finset.mem_image.mpr ⟨(-v.2 - ((n - 1 : ℕ) : ℤ), 0), (hmem _).mpr
        ⟨n - 1, by omega, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩, rfl⟩)
    omega
  have hu₁eq := congrArg Prod.snd hy₁eq; dsimp at hu₁eq
  have hv2 : -v.2 = ((n - 1 : ℕ) : ℤ) := by omega
  ext ⟨x, y⟩; rw [hmem, mem_horizIOmino]; simp only [Prod.ext_iff]
  exact ⟨fun ⟨k, hk, h1, h2⟩ ↦ by omega,
    fun ⟨hx0, hxn, rfl⟩ ↦ ⟨(n - 1) - x.toNat, by omega, by omega, by omega⟩⟩

private def pullAntiDiag {Θ S : Type*} {P Q : Finset (ℤ × ℤ)} {sharpΘ : Θ} {sharpS : S}
    (hPQ : ∀ x : ℤ × ℤ, (-x.2, -x.1) ∈ P ↔ x ∈ Q)
    (r : RegionWangTiling Θ S P sharpΘ sharpS) : RegionWangTiling S Θ Q sharpS sharpΘ where
  tile q := WangTile.transpose (r.tile ⟨(-q.1.2, -q.1.1), (hPQ q.1).mpr q.2⟩)
  match_right p q hq := by
    simp only [WangTile.transpose_right, WangTile.transpose_left]
    have hq1 := congrArg Prod.fst hq; have hq2 := congrArg Prod.snd hq; dsimp at hq1 hq2
    exact (r.match_top _ _ (by ext <;> dsimp <;> omega)).symm
  match_top p q hq := by
    simp only [WangTile.transpose_top, WangTile.transpose_bottom]
    have hq1 := congrArg Prod.fst hq; have hq2 := congrArg Prod.snd hq; dsimp at hq1 hq2
    exact (r.match_right _ _ (by ext <;> dsimp <;> omega)).symm
  bdry_left q hq := r.bdry_top _ fun hm ↦ hq ((hPQ _).mp (by
    convert hm using 1; exact Prod.ext rfl (by dsimp; omega)))
  bdry_right q hq := r.bdry_bottom _ fun hm ↦ hq ((hPQ _).mp (by
    convert hm using 1; exact Prod.ext rfl (by dsimp; omega)))
  bdry_top q hq := r.bdry_left _ fun hm ↦ hq ((hPQ _).mp (by
    convert hm using 1; exact Prod.ext (by dsimp; omega) rfl))
  bdry_bottom q hq := r.bdry_right _ fun hm ↦ hq ((hPQ _).mp (by
    convert hm using 1; exact Prod.ext (by dsimp; omega) rfl))

private def regionWangTilingAntiDiagEquiv {Θ S : Type*} (P : Finset (ℤ × ℤ)) (sharpΘ : Θ)
    (sharpS : S) :
    RegionWangTiling Θ S P sharpΘ sharpS ≃
      RegionWangTiling S Θ (antiDiagPoly P) sharpS sharpΘ where
  toFun := pullAntiDiag fun _ ↦ mem_antiDiagPoly.symm
  invFun := pullAntiDiag fun _ ↦ by rw [mem_antiDiagPoly]; simp
  left_inv r := RegionWangTiling.ext <| funext fun p ↦ by
    dsimp [pullAntiDiag]; rw [WangTile.transpose_transpose]
    exact congrArg r.tile (Subtype.ext (by ext <;> dsimp <;> omega))
  right_inv r := RegionWangTiling.ext <| funext fun q ↦ by
    dsimp [pullAntiDiag]; rw [WangTile.transpose_transpose]
    exact congrArg r.tile (Subtype.ext (by ext <;> dsimp <;> omega))

private def antiDiagCellEquiv (P : Finset (ℤ × ℤ)) : P ≃ antiDiagPoly P where
  toFun u := ⟨(-u.1.2, -u.1.1), mem_antiDiagPoly.mpr (by simp)⟩
  invFun v := ⟨(-v.1.2, -v.1.1), mem_antiDiagPoly.mp v.2⟩
  left_inv u := Subtype.ext (by ext <;> dsimp <;> omega)
  right_inv v := Subtype.ext (by ext <;> dsimp <;> omega)

private def antiDiag_glueGraph_iso {Θ S : Type*} (P : Finset (ℤ × ℤ)) (sharpΘ : Θ) (sharpS : S)
    (r : RegionWangTiling Θ S P sharpΘ sharpS) :
    glueGraph r ≃g glueGraph (regionWangTilingAntiDiagEquiv P sharpΘ sharpS r) where
  toEquiv := antiDiagCellEquiv P
  map_rel_iff' {a b} := by
    rw [glueGraph_adj_iff_tile, glueGraph_adj_iff_tile]
    simp only [regionWangTilingAntiDiagEquiv, pullAntiDiag, Equiv.coe_fn_mk, antiDiagCellEquiv,
      WangTile.transpose_left, WangTile.transpose_right, WangTile.transpose_top,
      WangTile.transpose_bottom, Prod.ext_iff]
    dsimp
    have ha : ∀ h, (⟨(-(-a.1.1), -(-a.1.2)), h⟩ : P) = a := fun _ ↦
      Subtype.ext (Prod.ext (neg_neg _) (neg_neg _))
    rw [ha]
    constructor <;>
      · rintro (⟨⟨h1, h2⟩, hn⟩ | ⟨⟨h1, h2⟩, hn⟩ | ⟨⟨h1, h2⟩, hn⟩ | ⟨⟨h1, h2⟩, hn⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, hn⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, hn⟩))
        · exact Or.inr (Or.inl ⟨⟨by omega, by omega⟩, hn⟩)
        · exact Or.inl ⟨⟨by omega, by omega⟩, hn⟩

private def irreducibleWangTilingAntiDiagEquiv {Θ S : Type*} (P : Finset (ℤ × ℤ))
    (sharpΘ : Θ) (sharpS : S) :
    IrreducibleWangTiling Θ S P sharpΘ sharpS ≃
      IrreducibleWangTiling S Θ (antiDiagPoly P) sharpS sharpΘ where
  toFun t := ⟨regionWangTilingAntiDiagEquiv P sharpΘ sharpS t.1,
    let ⟨x, hx⟩ := t.2.1; ⟨(-x.2, -x.1), mem_antiDiagPoly.mpr (by simpa using hx)⟩,
    (antiDiag_glueGraph_iso P sharpΘ sharpS t.1).connected_iff.mp t.2.2⟩
  invFun t := ⟨(regionWangTilingAntiDiagEquiv P sharpΘ sharpS).symm t.1,
    let ⟨y, hy⟩ := t.2.1; ⟨(-y.2, -y.1), mem_antiDiagPoly.mp hy⟩, by
    have h := (antiDiag_glueGraph_iso P sharpΘ sharpS
      ((regionWangTilingAntiDiagEquiv P sharpΘ sharpS).symm t.1)).connected_iff
    rw [Equiv.apply_symm_apply] at h; exact h.mpr t.2.2⟩
  left_inv t := Subtype.ext (Equiv.symm_apply_apply _ t.1)
  right_inv t := Subtype.ext (Equiv.apply_symm_apply _ t.1)

private lemma irreducibleWangTilingAntiDiagEquiv_tile {Θ S : Type*} (P : Finset (ℤ × ℤ))
    (sharpΘ : Θ) (sharpS : S) (t : IrreducibleWangTiling Θ S P sharpΘ sharpS)
    (q : antiDiagPoly P) :
    (irreducibleWangTilingAntiDiagEquiv P sharpΘ sharpS t).1.tile q =
      WangTile.transpose (t.1.tile ⟨(-q.1.2, -q.1.1), mem_antiDiagPoly.mp q.2⟩) := rfl

private def horizToVertEquiv {Θ S : Type*} (n : ℕ) (hn : 1 ≤ n) (sharpΘ : Θ) (sharpS : S) :
    IrreducibleWangTiling Θ S (horizIOmino n) sharpΘ sharpS ≃
      IrreducibleWangTiling S Θ (iOmino n) sharpS sharpΘ :=
  (irreducibleWangTilingAntiDiagEquiv (horizIOmino n) sharpΘ sharpS).trans
    ((Equiv.cast (congrArg (fun Q ↦ IrreducibleWangTiling S Θ Q sharpS sharpΘ)
      (translate_iOmino_eq_antiDiagPoly_horizIOmino hn).symm)).trans
      (irreducibleWangTilingTranslateEquiv (0, -((n - 1 : ℕ) : ℤ)) (iOmino n) sharpS sharpΘ))

private lemma eq_rec_tiles_pred {Θ S : Type*} {sharpΘ : Θ} {sharpS : S} {P Q : Finset (ℤ × ℤ)}
    (h : P = Q) (Φ : WangTile Θ S → Prop) (s : IrreducibleWangTiling Θ S P sharpΘ sharpS) :
    (∀ u, Φ (s.1.tile u)) → ∀ u, Φ ((h ▸ s).1.tile u) := by subst h; exact id

private lemma cast_tiles_mem {Θ S : Type*} {sharpΘ : Θ} {sharpS : S} {P Q : Finset (ℤ × ℤ)}
    (h : P = Q) (T : Set (WangTile Θ S)) (s : IrreducibleWangTiling Θ S P sharpΘ sharpS) :
    (∀ u, s.1.tile u ∈ T) ↔
      ∀ u, (Equiv.cast (congrArg (fun R ↦ IrreducibleWangTiling Θ S R sharpΘ sharpS) h)
        s).1.tile u ∈ T := by subst h; rfl

private lemma horizToVertEquiv_tiles_mem {Θ : Type*} {n : ℕ} (hn : 1 ≤ n) {sharp : Θ}
    {T : Set (WangTile Θ Θ)} (hT : ∀ w, w ∈ T ↔ WangTile.transpose w ∈ T)
    (t : IrreducibleWangTiling Θ Θ (horizIOmino n) sharp sharp) :
    (∀ u, t.1.tile u ∈ T) ↔ ∀ u, (horizToVertEquiv n hn sharp sharp t).1.tile u ∈ T := by
  dsimp only [horizToVertEquiv, Equiv.trans_apply]
  have he3 : ∀ s, (∀ u, s.1.tile u ∈ T) ↔
      ∀ u, (irreducibleWangTilingTranslateEquiv (0, -((n - 1 : ℕ) : ℤ)) (iOmino n) sharp sharp
        s).1.tile u ∈ T := fun s ↦ by
    refine ⟨fun hs u ↦ ?_, fun hs u ↦ ?_⟩
    · rw [irreducibleWangTilingTranslateEquiv_tile]; exact hs _
    · obtain ⟨w, hw, hwu⟩ := Finset.mem_map.mp u.2
      have hw' := hs ⟨w, hw⟩; rw [irreducibleWangTilingTranslateEquiv_tile] at hw'
      convert hw' using 2; exact Subtype.ext hwu.symm
  have he1 : (∀ u, t.1.tile u ∈ T) ↔
      ∀ u, (irreducibleWangTilingAntiDiagEquiv (horizIOmino n) sharp sharp t).1.tile u ∈ T := by
    refine ⟨fun ht u ↦ ?_, fun ht u ↦ ?_⟩
    · rw [irreducibleWangTilingAntiDiagEquiv_tile]; exact (hT _).mp (ht _)
    · have h1 := ht ⟨(-u.1.2, -u.1.1), mem_antiDiagPoly.mpr (by simp)⟩
      rw [irreducibleWangTilingAntiDiagEquiv_tile, ← hT] at h1
      convert h1 using 2; exact Subtype.ext (by ext <;> dsimp <;> omega)
  exact he1.trans ((cast_tiles_mem (translate_iOmino_eq_antiDiagPoly_horizIOmino hn).symm T
    _).trans (he3 _))

private lemma existsUnique_horiz_of_vert {Θ : Type*} {sharp : Θ} {T : Set (WangTile Θ Θ)}
    (hT : ∀ w, w ∈ T ↔ WangTile.transpose w ∈ T) {n : ℕ} (hn : 1 ≤ n)
    (t0 : IrreducibleWangTiling Θ Θ (iOmino n) sharp sharp) (ht0 : ∀ u, t0.1.tile u ∈ T)
    (huniq : ∀ t : IrreducibleWangTiling Θ Θ (iOmino n) sharp sharp,
      (∀ u, t.1.tile u ∈ T) → t = t0) :
    ∃! t : IrreducibleWangTiling Θ Θ (horizIOmino n) sharp sharp, ∀ u, t.1.tile u ∈ T :=
  ⟨(horizToVertEquiv n hn sharp sharp).symm t0,
    (horizToVertEquiv_tiles_mem hn hT _).mpr (by rw [Equiv.apply_symm_apply]; exact ht0),
    fun t ht ↦ (Equiv.eq_symm_apply _).mpr
      (huniq _ ((horizToVertEquiv_tiles_mem hn hT t).mp ht))⟩

private lemma walk_ivp {V : Type*} {G : SimpleGraph V} (f : V → ℤ)
    (hf : ∀ {a b : V}, G.Adj a b → (f a - f b).natAbs ≤ 1) {a b : V} (p : G.Walk a b)
    (k : ℤ) (ha : f a ≤ k) (hb : k ≤ f b) : ∃ v : V, f v = k := by
  induction p with
  | @nil u => exact ⟨u, by omega⟩
  | @cons u v _ huv _ ih =>
    have hstep := hf huv
    by_cases hkv : f v ≤ k
    · exact ih hkv hb
    · exact ⟨u, by omega⟩

private lemma vert_or_horiz_of_dichotomy {Θ S : Type*} {sharpΘ : Θ} {sharpS : S}
    {P : Finset (ℤ × ℤ)} (t : IrreducibleWangTiling Θ S P sharpΘ sharpS)
    (hvh : ∀ u : P, ((t.1.tile u).left = sharpΘ ∧ (t.1.tile u).right = sharpΘ) ∨
      ((t.1.tile u).top = sharpS ∧ (t.1.tile u).bottom = sharpS))
    (hns : ∀ u : P, t.1.tile u ≠ ⟨sharpΘ, sharpS, sharpS, sharpΘ⟩) :
    (∀ u : P, (t.1.tile u).left = sharpΘ ∧ (t.1.tile u).right = sharpΘ) ∨
      (∀ u : P, (t.1.tile u).top = sharpS ∧ (t.1.tile u).bottom = sharpS) := by
  have hdir : ∀ {a b : P},
      ((b.1 = (a.1.1 + 1, a.1.2) ∧ (t.1.tile a).right ≠ sharpΘ) ∨
       (b.1 = (a.1.1, a.1.2 + 1) ∧ (t.1.tile a).top ≠ sharpS)) →
      (((t.1.tile a).left = sharpΘ ∧ (t.1.tile a).right = sharpΘ) ↔
       ((t.1.tile b).left = sharpΘ ∧ (t.1.tile b).right = sharpΘ)) := fun {a b} hab ↦ by
    have ha := hvh a; have hb := hvh b; have hna := hns a; have hnb := hns b
    rcases hab with ⟨h, hne⟩ | ⟨h, hne⟩
    · have hm := t.1.match_right a b h
      rcases ha with ⟨_, hra⟩ | ⟨hta, hba⟩ <;> rcases hb with ⟨hlb, _⟩ | ⟨htb, hbb⟩ <;>
        first
        | exact False.elim (hne hra)
        | exact False.elim (hne (hm.trans hlb))
        | exact iff_of_false (fun hc ↦ hna (WangTile.ext hc.1 hta hba hc.2))
            (fun hc ↦ hnb (WangTile.ext hc.1 htb hbb hc.2))
    · have hm := t.1.match_top a b h
      rcases ha with ⟨hla, hra⟩ | ⟨hta, _⟩ <;> rcases hb with ⟨hlb, hrb⟩ | ⟨_, hbb⟩ <;>
        first
        | exact iff_of_true ⟨hla, hra⟩ ⟨hlb, hrb⟩
        | exact False.elim (hne (hm.trans hbb))
        | exact False.elim (hne hta)
  have hadj : ∀ {a b : P}, (glueGraph t.1).Adj a b →
      (((t.1.tile a).left = sharpΘ ∧ (t.1.tile a).right = sharpΘ) ↔
       ((t.1.tile b).left = sharpΘ ∧ (t.1.tile b).right = sharpΘ)) := fun {a b} hab ↦ by
    rcases glueGraph_adj.mp hab with h | h | h | h <;>
      [exact hdir (Or.inl h); exact (hdir (Or.inl h)).symm;
       exact hdir (Or.inr h); exact (hdir (Or.inr h)).symm]
  obtain ⟨u₀, hu₀⟩ := t.2.1
  have hreach : ∀ a b : P, (glueGraph t.1).Reachable a b →
      (((t.1.tile a).left = sharpΘ ∧ (t.1.tile a).right = sharpΘ) ↔
       ((t.1.tile b).left = sharpΘ ∧ (t.1.tile b).right = sharpΘ)) := by
    intro a b ⟨p⟩; induction p with | nil => exact Iff.rfl | cons h _ ih => exact (hadj h).trans ih
  rcases hvh ⟨u₀, hu₀⟩ with h0 | h0
  · exact Or.inl fun u ↦ (hreach ⟨u₀, hu₀⟩ u (t.2.2 _ _)).mp h0
  · exact Or.inr fun u ↦ (hvh u).resolve_left fun hu ↦
      hns ⟨u₀, hu₀⟩ (WangTile.ext ((hreach ⟨u₀, hu₀⟩ u (t.2.2 _ _)).mpr hu).1 h0.1 h0.2
        ((hreach ⟨u₀, hu₀⟩ u (t.2.2 _ _)).mpr hu).2)

private lemma vert_normalized_eq_iOmino {Θ S : Type*} {sharpΘ : Θ} {sharpS : S}
    {P : Finset (ℤ × ℤ)} (hP : P.Nonempty) (hPnorm : normalizePoly P = P)
    (t : IrreducibleWangTiling Θ S P sharpΘ sharpS)
    (hv : ∀ u : P, (t.1.tile u).left = sharpΘ ∧ (t.1.tile u).right = sharpΘ) :
    P = iOmino P.card ∧
      ∀ (y : ℕ), y < P.card - 1 → ∀ (hyP : (0, (y : ℤ)) ∈ P),
        (t.1.tile ⟨(0, (y : ℤ)), hyP⟩).top ≠ sharpS := by
  have hadj_x : ∀ {a b : P}, (glueGraph t.1).Adj a b → a.1.1 = b.1.1 := fun {a b} hab ↦ by
    rcases glueGraph_adj.mp hab with ⟨_, hn⟩ | ⟨_, hn⟩ | ⟨hb, _⟩ | ⟨hb, _⟩
    · exact False.elim (hn (hv a).2)
    · exact False.elim (hn (hv b).2)
    · exact (congrArg Prod.fst hb).symm
    · rw [hb]
  have hx_eq : ∀ a b : P, a.1.1 = b.1.1 := fun a b ↦ by
    obtain ⟨p⟩ := t.2.2 a b
    induction p with | nil => rfl | cons h _ ih => exact (hadj_x h).trans ih
  obtain ⟨hmx0, hmy0⟩ := min_coord_eq_zero_of_normalizePoly hP hPnorm
  obtain ⟨u₀, hu₀, _⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hP.image Prod.fst))
  have hx0 : ∀ u : P, u.1.1 = 0 := fun u ↦ (hx_eq u ⟨u₀, hu₀⟩).trans (by dsimp; omega)
  obtain ⟨v₀, hv₀, _⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hP.image Prod.snd))
  have h00 : (0, 0) ∈ P := (Prod.ext (hx0 ⟨v₀, hv₀⟩) (by omega) : v₀ = (0, 0)) ▸ hv₀
  obtain ⟨w₀, hw₀, _⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hP.image Prod.snd))
  let ymax : ℤ := (P.image Prod.snd).max' (hP.image Prod.snd)
  have hymax0 : 0 ≤ ymax := Finset.le_max' _ 0 (Finset.mem_image.mpr ⟨(0, 0), h00, rfl⟩)
  have hymax_mem : (0, ymax) ∈ P :=
    (Prod.ext (hx0 ⟨w₀, hw₀⟩) (by dsimp [ymax]; omega) : w₀ = (0, ymax)) ▸ hw₀
  let n : ℕ := ymax.toNat + 1
  have hPi : P = iOmino n := by
    refine Finset.Subset.antisymm (fun z hz ↦ mem_iOmino.mpr ?_) (fun z hz ↦ ?_)
    · have hmin := Finset.min'_le (P.image Prod.snd) z.2 (Finset.mem_image_of_mem _ hz)
      have hmax := Finset.le_max' (P.image Prod.snd) z.2 (Finset.mem_image_of_mem _ hz)
      exact ⟨hx0 ⟨z, hz⟩, by omega, by dsimp [n]; omega⟩
    · obtain ⟨hz1, hy0, hyn⟩ := mem_iOmino.mp hz
      obtain ⟨p⟩ := t.2.2 ⟨(0, 0), h00⟩ ⟨(0, ymax), hymax_mem⟩
      obtain ⟨v, hv_eq⟩ := walk_ivp (fun u : P ↦ u.1.2) (fun {a b} hab ↦ by
        rcases glueGraph_adj.mp hab with ⟨_, hn⟩ | ⟨_, hn⟩ | ⟨hb, _⟩ | ⟨hb, _⟩
        · exact False.elim (hn (hv a).2)
        · exact False.elim (hn (hv b).2)
        · rw [hb]; dsimp; omega
        · rw [hb]; dsimp; omega) p z.2 hy0 (by dsimp [n] at hyn ⊢; omega)
      exact (Prod.ext ((hx0 v).trans hz1.symm) hv_eq : v.1 = z) ▸ v.2
  have hn_card : n = P.card := by rw [hPi, card_iOmino]
  refine ⟨hPi.trans (congrArg iOmino hn_card), fun y hy hyP htop ↦ ?_⟩
  let S₀ : Finset (ℤ × ℤ) := P.filter fun z : ℤ × ℤ ↦ z.2 ≤ (y : ℤ)
  have hPS₀ : P = S₀ := eq_of_closed_glueGraph t (Finset.filter_subset _ _)
      ⟨(0, 0), Finset.mem_filter.mpr ⟨h00, by omega⟩⟩ fun a b ha hadj ↦ by
    have hay : a.1.2 ≤ (y : ℤ) := (Finset.mem_filter.mp ha).2
    refine Finset.mem_filter.mpr ⟨b.2, ?_⟩
    rcases glueGraph_adj.mp hadj with ⟨_, hn⟩ | ⟨_, hn⟩ | ⟨hb, hne⟩ | ⟨hb, _⟩
    · exact False.elim (hn (hv a).2)
    · exact False.elim (hn (hv b).2)
    · have hby := congrArg Prod.snd hb; dsimp at hby
      by_cases hlt : a.1.2 < (y : ℤ); · omega
      · have haeq : a = ⟨(0, (y : ℤ)), hyP⟩ := Subtype.ext (Prod.ext (hx0 a) (by dsimp; omega))
        exact False.elim (hne (haeq ▸ htop))
    · have hay' := congrArg Prod.snd hb; dsimp at hay'; omega
  have hmem : (0, ((y + 1 : ℕ) : ℤ)) ∈ P := hPi ▸ zero_nat_mem_iOmino (y + 1) (by omega)
  rw [hPS₀, Finset.mem_filter] at hmem; dsimp at hmem; omega

private lemma horiz_of_antiDiag_vert {Θ : Type*} {sharp : Θ} {T : Set (WangTile Θ Θ)}
    (hT : ∀ w, w ∈ T ↔ WangTile.transpose w ∈ T) {R : ℕ → Prop}
    (hvert : ∀ (Q : Finset (ℤ × ℤ)) (_hQ : Q.Nonempty) (_hQnorm : normalizePoly Q = Q)
      (_hQc : 2 ≤ Q.card) (t : IrreducibleWangTiling Θ Θ Q sharp sharp), (∀ u, t.1.tile u ∈ T) →
      (∀ u, (t.1.tile u).left = sharp ∧ (t.1.tile u).right = sharp) →
      ∃ n : ℕ, R n ∧ 2 ≤ n ∧ Q = iOmino n)
    {P : Finset (ℤ × ℤ)} (hP : P.Nonempty) (hPnorm : normalizePoly P = P) (hPc : 2 ≤ P.card)
    (t : IrreducibleWangTiling Θ Θ P sharp sharp) (ht : ∀ u, t.1.tile u ∈ T)
    (hh : ∀ u, (t.1.tile u).top = sharp ∧ (t.1.tile u).bottom = sharp) :
    ∃ n : ℕ, R n ∧ 2 ≤ n ∧ P = horizIOmino n := by
  let Q₁ := antiDiagPoly P
  have hQ₁ : Q₁.Nonempty :=
    let ⟨x, hx⟩ := hP; ⟨(-x.2, -x.1), mem_antiDiagPoly.mpr (by simpa using hx)⟩
  let N₁ := normalizePoly Q₁
  have hN₁c : 2 ≤ N₁.card := by
    have : N₁.card = P.card := by rw [card_normalizePoly]; dsimp [Q₁, antiDiagPoly]; simp
    omega
  obtain ⟨v, hv_tr⟩ := exists_translate_eq_of_normalizePoly_eq (normalizePoly_idempotent Q₁)
  let t₁ := irreducibleWangTilingAntiDiagEquiv P sharp sharp t
  let t₂ := irreducibleWangTilingTranslateEquiv v N₁ sharp sharp (hv_tr.symm ▸ t₁)
  have ht₂ : ∀ u : N₁, t₂.1.tile u ∈ T := fun u ↦ by
    dsimp only [t₂]; rw [irreducibleWangTilingTranslateEquiv_tile]
    refine eq_rec_tiles_pred hv_tr.symm (· ∈ T) t₁ (fun w ↦ ?_) _
    rw [irreducibleWangTilingAntiDiagEquiv_tile]; exact (hT _).mp (ht _)
  have hv₂ : ∀ u : N₁, (t₂.1.tile u).left = sharp ∧ (t₂.1.tile u).right = sharp := fun u ↦ by
    dsimp only [t₂]; rw [irreducibleWangTilingTranslateEquiv_tile]
    refine eq_rec_tiles_pred hv_tr.symm (fun w ↦ w.left = sharp ∧ w.right = sharp) t₁
      (fun w ↦ ?_) _
    rw [irreducibleWangTilingAntiDiagEquiv_tile]; exact hh _
  obtain ⟨n, hRn, hn2, hN₁i⟩ := hvert N₁ ((normalizePoly_nonempty_iff Q₁).mpr hQ₁)
    (normalizePoly_idempotent Q₁) hN₁c t₂ ht₂ hv₂
  dsimp only [N₁] at hN₁i; rw [hN₁i] at hv_tr
  exact ⟨n, hRn, hn2, horizIOmino_of_antiDiag_translate hP hPnorm (by omega) hv_tr⟩

private def mkIOminoIrred {Θ S : Type*} {sharpΘ : Θ} {sharpS : S} {n : ℕ} (hn : 1 ≤ n)
    (t0 : RegionWangTiling Θ S (iOmino n) sharpΘ sharpS)
    (htop : ∀ (y : ℕ) (hy : y + 1 < n),
      (t0.tile ⟨(0, (y : ℤ)), zero_nat_mem_iOmino y (by omega)⟩).top ≠ sharpS) :
    IrreducibleWangTiling Θ S (iOmino n) sharpΘ sharpS :=
  ⟨t0, ⟨(0, 0), zero_zero_mem_iOmino hn⟩, by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    have hreach : ∀ y : ℕ, (hy : y < n) →
        (glueGraph t0).Reachable ⟨(0, 0), zero_zero_mem_iOmino hn⟩
          ⟨(0, (y : ℤ)), zero_nat_mem_iOmino y hy⟩ := fun y hy ↦ by
      induction y with
      | zero => exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        have hadj : (glueGraph t0).Adj ⟨(0, (k : ℤ)), zero_nat_mem_iOmino k (by omega)⟩
            ⟨(0, ((k + 1 : ℕ) : ℤ)), zero_nat_mem_iOmino (k + 1) hy⟩ :=
          glueGraph_adj.mpr (Or.inr (Or.inr (Or.inl ⟨Prod.ext rfl (by push_cast; rfl), htop k hy⟩)))
        exact (ih (by omega)).trans hadj.reachable
    refine ⟨⟨(0, 0), zero_zero_mem_iOmino hn⟩, fun b ↦ ?_⟩
    obtain ⟨hb1, _, _⟩ := mem_iOmino.mp b.2
    have heq : b = ⟨(0, (b.1.2.toNat : ℤ)), zero_nat_mem_iOmino b.1.2.toNat (by omega)⟩ :=
      Subtype.ext (Prod.ext hb1 (by dsimp; omega))
    rw [heq]; exact hreach b.1.2.toNat (by omega)⟩

end SharedGeometry

/-! ### Example 4.1 (`iOminoSet`), Erratum 3, Table 1, and Overflow Bound -/

section AllIOminoExample

private lemma iOminoAllTiles_transpose_iff (w : WangTile Bool Bool) :
    w ∈ iOminoAllTiles ↔ WangTile.transpose w ∈ iOminoAllTiles := by
  simp only [mem_iOminoAllTiles, WangTile.transpose_left, WangTile.transpose_right,
    WangTile.transpose_top, WangTile.transpose_bottom, or_comm]

private lemma iOminoPrinted5_transpose_iff (w : WangTile Bool Bool) :
    w ∈ iOminoPrinted5 ↔ WangTile.transpose w ∈ iOminoPrinted5 := by
  rcases w with ⟨l, tp, b, r⟩; simp only [mem_iOminoPrinted5]
  cases l <;> cases tp <;> cases b <;> cases r <;> decide

private def mkVertAllI (n : ℕ) (hn : 2 ≤ n) :
    IrreducibleWangTiling Bool Bool (iOmino n) false false :=
  let t0 : RegionWangTiling Bool Bool (iOmino n) false false :=
    { tile := fun u ↦ ⟨false, decide (u.1.2 + 1 < n), decide (0 < u.1.2), false⟩
      match_right := fun _ _ _ ↦ rfl
      match_top := fun p q hq ↦ by
        have hp := mem_iOmino.mp p.2; have hq' := mem_iOmino.mp q.2
        have hq2 := congrArg Prod.snd hq; dsimp at hq2 ⊢; simp only [decide_eq_decide]; omega
      bdry_left := fun _ _ ↦ rfl, bdry_right := fun _ _ ↦ rfl
      bdry_top := fun p hp ↦ by
        obtain ⟨h1, _, _⟩ := mem_iOmino.mp p.2
        simp [show ¬ p.1.2 + 1 < n from fun hlt ↦ hp (mem_iOmino.mpr ⟨h1, by omega, hlt⟩)]
      bdry_bottom := fun p hp ↦ by
        obtain ⟨h1, _, _⟩ := mem_iOmino.mp p.2
        simp [show ¬ 0 < p.1.2 from fun hlt ↦ hp (mem_iOmino.mpr ⟨h1, by omega, by omega⟩)] }
  mkIOminoIrred (by omega) t0 fun y hy ↦ by
    dsimp [t0]; rw [decide_eq_true (by omega : (y : ℤ) + 1 < n)]; decide

private lemma mkVertAllI_mem (n : ℕ) (hn : 2 ≤ n) (u : iOmino n) :
    (mkVertAllI n hn).1.tile u ∈ iOminoAllTiles :=
  mem_iOminoAllTiles.mpr (Or.inl ⟨rfl, rfl⟩)

private lemma vert_iOminoAllTiles_unique {P : Finset (ℤ × ℤ)} (hP : P.Nonempty)
    (hPnorm : normalizePoly P = P) (t : IrreducibleWangTiling Bool Bool P false false)
    (hcard : 2 ≤ P.card)
    (hv : ∀ u : P, (t.1.tile u).left = false ∧ (t.1.tile u).right = false) :
    ∃ (n : ℕ) (hn : 2 ≤ n) (hPi : P = iOmino n),
      ∀ u : P, t.1.tile u = (mkVertAllI n hn).1.tile ⟨u.1, hPi ▸ u.2⟩ := by
  obtain ⟨hPi, htop⟩ := vert_normalized_eq_iOmino hP hPnorm t hv
  have hmem : ∀ z : ℤ × ℤ, z ∈ P ↔ z ∈ iOmino P.card := fun z ↦ by nth_rw 1 [hPi]
  refine ⟨P.card, hcard, hPi, fun u ↦ ?_⟩
  obtain ⟨hx0, hy0, hyn⟩ := mem_iOmino.mp ((hmem u.1).mp u.2)
  have htop_u : (t.1.tile u).top = decide (u.1.2 + 1 < P.card) := by
    by_cases hlt : u.1.2 + 1 < P.card
    · have hu_mem : (0, (u.1.2.toNat : ℤ)) ∈ P :=
        (hmem _).mpr (zero_nat_mem_iOmino u.1.2.toNat (by omega))
      have hne := htop u.1.2.toNat (by omega) hu_mem
      have hueq : u = ⟨(0, (u.1.2.toNat : ℤ)), hu_mem⟩ :=
        Subtype.ext (Prod.ext hx0 (by dsimp; omega))
      rw [hueq, decide_eq_true (by dsimp; omega)]; exact Bool.eq_true_of_not_eq_false hne
    · have hbt := t.1.bdry_top u fun hm ↦ hlt (mem_iOmino.mp ((hmem _).mp hm)).2.2
      simp [hlt, hbt]
  have hbot_u : (t.1.tile u).bottom = decide (0 < u.1.2) := by
    by_cases hpos : 0 < u.1.2
    · have hp_mem : (0, ((u.1.2 - 1).toNat : ℤ)) ∈ P :=
        (hmem _).mpr (zero_nat_mem_iOmino (u.1.2 - 1).toNat (by omega))
      let prev : P := ⟨(0, ((u.1.2 - 1).toNat : ℤ)), hp_mem⟩
      have hmt := (t.1.match_top prev u (Prod.ext hx0 (by dsimp [prev]; omega))).symm
      have hprev_ne := htop (u.1.2 - 1).toNat (by omega) hp_mem
      rw [decide_eq_true hpos, hmt]; exact Bool.eq_true_of_not_eq_false hprev_ne
    · have hbb := t.1.bdry_bottom u fun hm ↦ by
        have := (mem_iOmino.mp ((hmem _).mp hm)).2.1; dsimp at this; omega
      simp [hpos, hbb]
  exact WangTile.ext (hv u).1 htop_u hbot_u (hv u).2

private lemma allI_unique_on_iOmino {n : ℕ} (hn : 2 ≤ n)
    (t : IrreducibleWangTiling Bool Bool (iOmino n) false false)
    (ht : ∀ u, t.1.tile u ∈ iOminoAllTiles) : t = mkVertAllI n hn := by
  have hP : (iOmino n).Nonempty := ⟨(0, 0), zero_zero_mem_iOmino (by omega)⟩
  have hPnorm : normalizePoly (iOmino n) = iOmino n :=
    normalizePoly_eq_self_of_min_zero (zero_zero_mem_iOmino (by omega)) fun u hu ↦ by
      have := mem_iOmino.mp hu; omega
  have hc2 : 2 ≤ (iOmino n).card := by simpa [card_iOmino] using hn
  rcases vert_or_horiz_of_dichotomy t (fun u ↦ mem_iOminoAllTiles.mp (ht u))
      (t.tile_ne_sharp_of_two_le_card hc2) with hv | hh
  · obtain ⟨m, hm, hPm, htile⟩ := vert_iOminoAllTiles_unique hP hPnorm t hc2 hv
    have hm_eq : m = n := Eq.symm (by simpa [card_iOmino] using congrArg Finset.card hPm)
    subst hm_eq; exact Subtype.ext (RegionWangTiling.ext (funext fun u ↦ htile u))
  · exfalso
    obtain ⟨m, _, _, hPm⟩ := horiz_of_antiDiag_vert iOminoAllTiles_transpose_iff
      (fun Q hQ hQn hQc t' _ hv' ↦
        let ⟨m, hm, hQm, _⟩ := vert_iOminoAllTiles_unique hQ hQn t' hQc hv'
        ⟨m, trivial, hm, hQm⟩) hP hPnorm hc2 t ht hh
    have h01 : (0, 1) ∈ iOmino n := zero_one_mem_iOmino (by omega)
    rw [hPm, mem_horizIOmino] at h01; omega

/-- **Repaired Example 4.1**: `iOminoAllTiles` is an unweighted Wang decomposition of
`iOminoSet`. -/
theorem isWangDecomposition_iOminoAllTiles :
    IsWangDecomposition false false iOminoAllTiles iOminoSet := by
  refine isWangDecomposition_of_normalized fun P hP hPnorm ↦ ?_
  have hMiff : (∃ Q ∈ iOminoSet, RotCongruent Q P) ↔
      P = monoI1 ∨ ∃ n ≥ 2, P = iOmino n ∨ P = horizIOmino n := by
    constructor
    · rintro ⟨Q, hQ, hc⟩
      obtain ⟨n, hn, rfl⟩ := mem_iOminoSet.mp hQ
      rcases (rotCongruent_iOmino_of_norm hn hPnorm).mp hc with rfl | rfl
      · rcases eq_or_ne n 1 with rfl | _
        · exact Or.inl rfl
        · exact Or.inr ⟨n, by omega, Or.inl rfl⟩
      · rcases eq_or_ne n 1 with rfl | _
        · exact Or.inl (by ext ⟨x, y⟩; simp [monoI1_def, mem_iOmino, mem_horizIOmino]; omega)
        · exact Or.inr ⟨n, by omega, Or.inr rfl⟩
    · rintro (rfl | ⟨n, hn, rfl | rfl⟩)
      · exact ⟨monoI1, mem_iOminoSet.mpr ⟨1, le_rfl, rfl⟩, rotCongruent_refl _⟩
      · exact ⟨iOmino n, mem_iOminoSet.mpr ⟨n, by omega, rfl⟩, rotCongruent_refl _⟩
      · exact ⟨iOmino n, mem_iOminoSet.mpr ⟨n, by omega, rfl⟩,
          (rotCongruent_iOmino_of_norm (by omega) hPnorm).mpr (Or.inr rfl)⟩
  rw [hMiff]
  constructor
  · rintro (rfl | ⟨n, hn, rfl | rfl⟩)
    · rw [monoI1_eq_singleton]
      exact ⟨singletonIrreducibleWangTiling false false (0, 0),
        fun u ↦ by rw [singleton_tile_eq]; exact mem_iOminoAllTiles.mpr (Or.inl ⟨rfl, rfl⟩),
        fun t _ ↦ Subsingleton.elim t _⟩
    · exact ⟨mkVertAllI n hn, mkVertAllI_mem n hn, allI_unique_on_iOmino hn⟩
    · exact existsUnique_horiz_of_vert iOminoAllTiles_transpose_iff (by omega)
        (mkVertAllI n hn) (mkVertAllI_mem n hn) (allI_unique_on_iOmino hn)
  · intro hn t ht
    by_cases hc1 : P.card = 1
    · exact hn (Or.inl (eq_monoI1_of_card_eq_one hP hPnorm hc1))
    · have hc2 : 2 ≤ P.card := by have := Finset.card_pos.mpr hP; omega
      rcases vert_or_horiz_of_dichotomy t (fun u ↦ mem_iOminoAllTiles.mp (ht u))
          (t.tile_ne_sharp_of_two_le_card hc2) with hv | hh
      · obtain ⟨n, hn2, rfl, _⟩ := vert_iOminoAllTiles_unique hP hPnorm t hc2 hv
        exact hn (Or.inr ⟨n, hn2, Or.inl rfl⟩)
      · obtain ⟨n, _, hn2, rfl⟩ := horiz_of_antiDiag_vert iOminoAllTiles_transpose_iff
          (fun Q hQ hQn hQc t' _ hv' ↦
            let ⟨n, hn2, hQm, _⟩ := vert_iOminoAllTiles_unique hQ hQn t' hQc hv'
            ⟨n, trivial, hn2, hQm⟩) hP hPnorm hc2 t ht hh
        exact hn (Or.inr ⟨n, hn2, Or.inr rfl⟩)

/-- **Helicoid Enumeration Corollary for `iOminoSet`**: contracting `iOminoAllTiles` across
`rectRegion (l + 1) h` yields `polyominoTilingCount iOminoSet (rectRegion (l + 1) h)`. -/
theorem helicoidFold_iOminoAllTiles_rect_eq {K : Type*} [CommSemiring K] (l h_ht : ℕ) :
    helicoidFold (helicoidInitialState (l := l + 1) (K := K) false false)
        (rectHelicoidTileSets l h_ht false (wangSetIndicator (K := K) iOminoAllTiles))
        (false, fun _ ↦ false) =
      (polyominoTilingCount iOminoSet (rectRegion (l + 1) h_ht) : K) :=
  helicoidFold_rect_eq_polyominoTilingCount
    (isWangDecomposition_iOminoAllTiles.isWeightedWangDecomposition K) l h_ht

/-- **Erratum 3 (positive decomposition)**: the paper's printed 5-tile set `iOminoPrinted5` is
actually a Wang decomposition of `{monoI1, dominoI2}`. -/
theorem isWangDecomposition_iOminoPrinted5 :
    IsWangDecomposition false false iOminoPrinted5 {monoI1, dominoI2} := by
  refine isWangDecomposition_of_normalized fun P hP hPnorm ↦ ?_
  have hsub : ∀ {t : WangTile Bool Bool}, t ∈ iOminoPrinted5 → t ∈ iOminoAllTiles :=
    fun ht ↦ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ht)
  have hMiff : (∃ Q ∈ ({monoI1, dominoI2} : Set (Finset (ℤ × ℤ))), RotCongruent Q P) ↔
      P = monoI1 ∨ P = dominoI2 ∨ P = horizIOmino 2 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
    rw [monoI1_def, dominoI2_def, rotCongruent_iOmino_of_norm le_rfl hPnorm,
      rotCongruent_iOmino_of_norm (by omega) hPnorm]
    refine ⟨?_, ?_⟩
    · rintro ((rfl | h) | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inl (h ▸ by ext ⟨x, y⟩; simp [mem_iOmino, mem_horizIOmino]; omega)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl) <;>
        [exact Or.inl (Or.inl rfl); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
  have hvert2 : ∀ u : dominoI2, (mkVertAllI 2 le_rfl).1.tile u ∈ iOminoPrinted5 := fun u ↦ by
    have hu := mem_iOmino.mp u.2; dsimp only [mkVertAllI, mkIOminoIrred]
    rcases (by omega : u.1.2 = 0 ∨ u.1.2 = 1) with hy | hy <;> simp [hy, mem_iOminoPrinted5]
  rw [hMiff]
  constructor
  · rintro (rfl | rfl | rfl)
    · rw [monoI1_eq_singleton]
      exact ⟨singletonIrreducibleWangTiling false false (0, 0),
        fun u ↦ by rw [singleton_tile_eq]; exact mem_iOminoPrinted5.mpr (Or.inl rfl),
        fun t _ ↦ Subsingleton.elim t _⟩
    · exact ⟨mkVertAllI 2 le_rfl, hvert2, fun t ht ↦
        allI_unique_on_iOmino le_rfl t fun w ↦ hsub (ht w)⟩
    · exact existsUnique_horiz_of_vert iOminoPrinted5_transpose_iff (by omega)
        (mkVertAllI 2 le_rfl) hvert2 fun t ht ↦ allI_unique_on_iOmino le_rfl t fun w ↦ hsub (ht w)
  · intro hn t ht
    by_cases hc1 : P.card = 1
    · exact hn (Or.inl (eq_monoI1_of_card_eq_one hP hPnorm hc1))
    · have hc2 : 2 ≤ P.card := by have := Finset.card_pos.mpr hP; omega
      have hfail_vert : ∀ {n : ℕ} (hn3 : 3 ≤ n)
          (t' : IrreducibleWangTiling Bool Bool (iOmino n) false false),
          (∀ u, t'.1.tile u ∈ iOminoPrinted5) → False := fun {n} hn3 t' ht' ↦ by
        have huniq := allI_unique_on_iOmino (by omega) t' fun w ↦ hsub (ht' w)
        have h01 := ht' ⟨(0, 1), zero_one_mem_iOmino (by omega)⟩
        rw [huniq] at h01; dsimp only [mkVertAllI, mkIOminoIrred] at h01
        have h1 : (0 : ℤ) < 1 := zero_lt_one; simp [h1, mem_iOminoPrinted5] at h01; omega
      rcases vert_or_horiz_of_dichotomy t (fun u ↦ mem_iOminoAllTiles.mp (hsub (ht u)))
          (t.tile_ne_sharp_of_two_le_card hc2) with hv | hh
      · obtain ⟨n, hn2, rfl, _⟩ := vert_iOminoAllTiles_unique hP hPnorm t hc2 hv
        by_cases hn3 : 3 ≤ n
        · exact hfail_vert hn3 t ht
        · have hn_eq : n = 2 := by omega
          subst hn_eq; exact hn (Or.inr (Or.inl rfl))
      · obtain ⟨n, _, hn2, rfl⟩ := horiz_of_antiDiag_vert iOminoAllTiles_transpose_iff
          (fun Q hQ hQn hQc t' _ hv' ↦
            let ⟨n, hn2, hQm, _⟩ := vert_iOminoAllTiles_unique hQ hQn t' hQc hv'
            ⟨n, trivial, hn2, hQm⟩) hP hPnorm hc2 t (fun w ↦ hsub (ht w)) hh
        by_cases hn3 : 3 ≤ n
        · exact hfail_vert hn3 (horizToVertEquiv n (by omega) false false t)
            ((horizToVertEquiv_tiles_mem (by omega) iOminoPrinted5_transpose_iff t).mp ht)
        · have hn_eq : n = 2 := by omega
          subst hn_eq; exact hn (Or.inr (Or.inr rfl))

/-- **Erratum 3 (disproof)**: `iOminoPrinted5` is NOT a Wang decomposition of `iOminoSet`,
failing on `straightI3`. -/
theorem not_isWangDecomposition_iOminoPrinted5_iOminoSet :
    ¬ IsWangDecomposition false false iOminoPrinted5 iOminoSet := fun h ↦ by
  obtain ⟨t, ht, _⟩ := (isWangDecomposition_iff.mp h straightI3
    ⟨(0, 0), by simp [straightI3_def, mem_iOmino]⟩).1
    ⟨straightI3, ⟨3, by omega, rfl⟩, rotCongruent_refl _⟩
  refine (isWangDecomposition_iff.mp isWangDecomposition_iOminoPrinted5 straightI3
    ⟨(0, 0), by simp [straightI3_def, mem_iOmino]⟩).2 (fun ⟨Q, hQ, hc⟩ ↦ ?_) t ht
  have h3 : straightI3.card = 3 := isNOmino_straightI3.card_eq
  have hcard := hc.card_eq; rw [h3] at hcard
  rcases hQ with rfl | rfl
  · have : monoI1.card = 1 := isNOmino_monoI1.card_eq; omega
  · have : dominoI2.card = 2 := isNOmino_dominoI2.card_eq; omega

/-! #### Width-1 column formula, Table 1 entries, `1 × 3` discrepancy, and 32-bit bound -/

private lemma rectLayerTileSets_zero_zero {Θ S K : Type*} [Zero K] (sharpΘ : Θ)
    (T : WangTileSet Θ S K) : rectLayerTileSets 0 sharpΘ T 0 = restrictLR sharpΘ T := by
  classical
  ext t; change rectColumnFilter 0 sharpΘ 0 T t = restrictLR sharpΘ T t
  rw [restrictLR_def]; split_ifs with h
  · exact rectColumnFilter_of_valid (fun _ ↦ h.1) (fun _ ↦ h.2)
  · by_cases hl : t.left = sharpΘ
    · exact rectColumnFilter_eq_zero_of_right_ne fun hr ↦ h ⟨hl, hr⟩
    · exact rectColumnFilter_eq_zero_of_left_ne hl

private lemma rectLayerTileSets_one_zero {Θ S K : Type*} [Zero K] (sharpΘ : Θ)
    (T : WangTileSet Θ S K) : rectLayerTileSets 1 sharpΘ T 0 = restrictLeft sharpΘ T := by
  classical
  ext t; change rectColumnFilter 1 sharpΘ 0 T t = restrictLeft sharpΘ T t
  by_cases hl : t.left = sharpΘ
  · rw [rectColumnFilter_of_valid (fun _ ↦ hl) (fun h ↦ by omega), restrictLeft_of_eq hl]
  · rw [rectColumnFilter_eq_zero_of_left_ne hl, restrictLeft_of_ne hl]

private lemma rectLayerTileSets_one_one {Θ S K : Type*} [Zero K] (sharpΘ : Θ)
    (T : WangTileSet Θ S K) : rectLayerTileSets 1 sharpΘ T 1 = restrictRight sharpΘ T := by
  classical
  ext t; change rectColumnFilter 1 sharpΘ 1 T t = restrictRight sharpΘ T t
  by_cases hr : t.right = sharpΘ
  · rw [rectColumnFilter_of_valid (fun h ↦ by omega) (fun _ ↦ hr), restrictRight_of_eq hr]
  · rw [rectColumnFilter_eq_zero_of_right_ne hr, restrictRight_of_ne hr]

private lemma rectLayerStep_iOminoAllTiles_width1 (W : HelicoidState Bool Bool 1 ℕ)
    (b : Bool) :
    rectLayerStep 0 false (wangSetIndicator (K := ℕ) iOminoAllTiles) W (false, fun _ ↦ b) =
      W (false, fun _ ↦ false) + W (false, fun _ ↦ true) := by
  change helicoidStep W
    (rectLayerTileSets 0 false (wangSetIndicator (K := ℕ) iOminoAllTiles) 0)
    (false, fun _ ↦ b) = _
  rw [helicoidStep_apply, Fintype.sum_bool, rectLayerTileSets_zero_zero]
  have hT : ∀ t : WangTile Bool Bool,
      restrictLR false (wangSetIndicator (K := ℕ) iOminoAllTiles) t =
        if t.left = false ∧ t.right = false then 1 else 0 := fun ⟨l, tp, b', r⟩ ↦ by
    rw [restrictLR_def]; cases l <;> cases tp <;> cases b' <;> cases r <;> simp
  have hcons : ∀ a : Bool, Fin.cons a (Fin.init (fun _ : Fin 1 ↦ b)) = fun _ : Fin 1 ↦ a :=
    fun a ↦ by ext i; fin_cases i; rfl
  simp [hT, hcons]; ring

private lemma iterated_rectLayerStep_iOminoAllTiles_width1 (k : ℕ) (b : Bool) :
    ((rectLayerStep 0 false (wangSetIndicator (K := ℕ) iOminoAllTiles))^[k + 1]
        (helicoidInitialState (l := 1) false false)) (false, fun _ ↦ b) = 2 ^ k := by
  induction k generalizing b with
  | zero =>
    rw [Function.iterate_one, rectLayerStep_iOminoAllTiles_width1, helicoidInitialState_self,
      helicoidInitialState_of_ne (by simp [funext_iff])]; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', rectLayerStep_iOminoAllTiles_width1, ih false, ih true]; ring

/-- **Table `tab:I_enum` column `l = 1` formula**: for `1 ≤ h`,
`polyominoTilingCount iOminoSet (rectRegion 1 h) = 2 ^ (h - 1)`. -/
theorem polyominoTilingCount_iOminoSet_one_left {h : ℕ} (hh : 1 ≤ h) :
    polyominoTilingCount iOminoSet (rectRegion 1 h) = 2 ^ (h - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
  have hsum : regionWangSum (rectRegion 1 (k + 1)) false false
      (wangSetIndicator (K := ℕ) iOminoAllTiles) =
      polyominoTilingCount iOminoSet (rectRegion 1 (k + 1)) := by
    simpa using isWangDecomposition_iOminoAllTiles.regionWangSum_eq (K := ℕ) (rectRegion 1 (k + 1))
  rw [← hsum, ← iterated_rectLayerStep_eq_regionWangSum 0 (k + 1),
    iterated_rectLayerStep_iOminoAllTiles_width1 k false, Nat.add_sub_cancel]

private lemma rectLayerStep_iOminoPrinted5_width1 (W : HelicoidState Bool Bool 1 ℕ) (b : Bool) :
    rectLayerStep 0 false (wangSetIndicator (K := ℕ) iOminoPrinted5) W (false, fun _ ↦ b) =
      if b then W (false, fun _ ↦ false)
      else W (false, fun _ ↦ false) + W (false, fun _ ↦ true) := by
  change helicoidStep W
    (rectLayerTileSets 0 false (wangSetIndicator (K := ℕ) iOminoPrinted5) 0)
    (false, fun _ ↦ b) = _
  rw [helicoidStep_apply, Fintype.sum_bool, rectLayerTileSets_zero_zero]
  have hT : ∀ t : WangTile Bool Bool,
      restrictLR false (wangSetIndicator (K := ℕ) iOminoPrinted5) t =
        if t.left = false ∧ t.right = false ∧ ¬(t.top = true ∧ t.bottom = true)
          then 1 else 0 := fun ⟨l, tp, b', r⟩ ↦ by
    rw [restrictLR_def]; cases l <;> cases tp <;> cases b' <;> cases r <;> simp
  have hcons : ∀ a : Bool, Fin.cons a (Fin.init (fun _ : Fin 1 ↦ b)) = fun _ : Fin 1 ↦ a :=
    fun a ↦ by ext i; fin_cases i; rfl
  simp [hT, hcons]; cases b <;> simp; ring

/-- On `rectRegion 1 3`, `iOminoPrinted5` evaluates to `3`. -/
theorem regionWangSum_iOminoPrinted5_1x3 :
    regionWangSum (rectRegion 1 3) false false (wangSetIndicator (K := ℕ) iOminoPrinted5) = 3 := by
  let step := rectLayerStep 0 false (wangSetIndicator (K := ℕ) iOminoPrinted5)
  let W₀ : HelicoidState Bool Bool 1 ℕ := helicoidInitialState false false
  have h0f : W₀ (false, fun _ ↦ false) = 1 := helicoidInitialState_self _ _
  have h0t : W₀ (false, fun _ ↦ true) = 0 := helicoidInitialState_of_ne (by simp [funext_iff])
  have hs := rectLayerStep_iOminoPrinted5_width1
  rw [← iterated_rectLayerStep_eq_regionWangSum 0 3]
  change (step (step (step W₀))) (false, fun _ ↦ false) = 3
  dsimp only [step]; simp [hs, h0f, h0t]

/-- On `rectRegion 1 3`, `polyominoTilingCount iOminoSet (rectRegion 1 3) = 4`. -/
theorem polyominoTilingCount_iOminoSet_1x3 :
    polyominoTilingCount iOminoSet (rectRegion 1 3) = 4 := by
  simpa using polyominoTilingCount_iOminoSet_one_left (h := 3) (by omega)

/-- **Erratum 3 numerical discrepancy**: on `rectRegion 1 3`, `iOminoPrinted5` returns `3 ≠ 4`. -/
theorem regionWangSum_iOminoPrinted5_1x3_ne_polyominoTilingCount :
    regionWangSum (rectRegion 1 3) false false (wangSetIndicator (K := ℕ) iOminoPrinted5) ≠
      polyominoTilingCount iOminoSet (rectRegion 1 3) := by
  rw [regionWangSum_iOminoPrinted5_1x3, polyominoTilingCount_iOminoSet_1x3]; decide

private lemma rectLayerStep_iOminoAllTiles_width2 (W : HelicoidState Bool Bool 2 ℕ)
    (b₀ b₁ : Bool) :
    rectLayerStep 1 false (wangSetIndicator (K := ℕ) iOminoAllTiles) W (false, ![b₀, b₁]) =
      (W (false, ![false, false]) + W (false, ![false, true]) +
        W (false, ![true, false]) + W (false, ![true, true])) +
      (if b₀ = false ∧ b₁ = false then W (false, ![false, false]) else 0) := by
  let T := wangSetIndicator (K := ℕ) iOminoAllTiles
  have hT : ∀ t : WangTile Bool Bool,
      T t = if (t.left = false ∧ t.right = false) ∨ (t.top = false ∧ t.bottom = false)
        then 1 else 0 := fun t ↦ by
    dsimp [T]; rw [wangSetIndicator_def]; simp [mem_iOminoAllTiles]
  change helicoidFold W (rectLayerTileSets 1 false T) (false, ![b₀, b₁]) = _
  rw [helicoidFold_succ, helicoidFold_succ, helicoidFold_zero]
  simp only [helicoidStep_apply, Fintype.sum_bool]
  have hlast1 : Fin.last 1 = (1 : Fin 2) := rfl
  have hinit_last : Fin.init (rectLayerTileSets 1 false T) (Fin.last 0) =
      rectLayerTileSets 1 false T 0 := rfl
  rw [hinit_last, hlast1, rectLayerTileSets_one_zero, rectLayerTileSets_one_one]
  have hcons' : ∀ (x y z : Bool),
      Fin.cons (α := fun _ ↦ Bool) x (Fin.init ![y, z]) = ![x, y] := fun x y z ↦ by
    ext i; fin_cases i <;> rfl
  have hlast_0 : (![b₀, b₁] : Fin 2 → Bool) 1 = b₁ := rfl
  simp only [hlast_0, hcons', restrictLeft_def, restrictRight_def, hT]
  cases b₀ <;> cases b₁ <;> simp <;> ring

private lemma rectLayerStep_iOminoAllTiles_width2_init (b₀ b₁ : Bool) :
    rectLayerStep 1 false (wangSetIndicator (K := ℕ) iOminoAllTiles)
        (helicoidInitialState (l := 2) false false) (false, ![b₀, b₁]) =
      if b₀ = false ∧ b₁ = false then 2 else 1 := by
  rw [rectLayerStep_iOminoAllTiles_width2]
  rw [show ((false : Bool), ![false, false]) = (false, fun _ : Fin 2 ↦ false) by
      ext i <;> [rfl; fin_cases i <;> rfl],
    helicoidInitialState_self, helicoidInitialState_of_ne (by simp [funext_iff]),
    helicoidInitialState_of_ne (by simp [funext_iff]),
    helicoidInitialState_of_ne (by simp [funext_iff])]
  cases b₀ <;> cases b₁ <;> rfl

/-- Small Table `tab:I_enum` entries `(1, 1) = 1`, `(1, 2) = 2`, `(1, 3) = 4`, `(2, 1) = 2`,
`(2, 2) = 7`, and `(2, 3) = 29` verified via helicoid tensor contraction. -/
theorem table_I_enum_small_entries :
    polyominoTilingCount iOminoSet (rectRegion 1 1) = 1 ∧
    polyominoTilingCount iOminoSet (rectRegion 1 2) = 2 ∧
    polyominoTilingCount iOminoSet (rectRegion 1 3) = 4 ∧
    polyominoTilingCount iOminoSet (rectRegion 2 1) = 2 ∧
    polyominoTilingCount iOminoSet (rectRegion 2 2) = 7 ∧
    polyominoTilingCount iOminoSet (rectRegion 2 3) = 29 := by
  let step := rectLayerStep 1 false (wangSetIndicator (K := ℕ) iOminoAllTiles)
  let W₀ : HelicoidState Bool Bool 2 ℕ := helicoidInitialState false false
  have hfun : (fun _ : Fin 2 ↦ false) = ![false, false] := by ext i; fin_cases i <;> rfl
  have h1 := rectLayerStep_iOminoAllTiles_width2_init
  have h2 : ∀ b₀ b₁ : Bool,
      step (step W₀) (false, ![b₀, b₁]) = if b₀ = false ∧ b₁ = false then 7 else 5 := fun b₀ b₁ ↦ by
    dsimp only [step]; rw [rectLayerStep_iOminoAllTiles_width2, h1 false false, h1 false true,
      h1 true false, h1 true true]
    cases b₀ <;> cases b₁ <;> rfl
  have h3 : step (step (step W₀)) (false, ![false, false]) = 29 := by
    dsimp only [step] at h2 ⊢
    rw [rectLayerStep_iOminoAllTiles_width2, h2 false false, h2 false true,
      h2 true false, h2 true true]; rfl
  have h2_eval : ∀ k : ℕ, polyominoTilingCount iOminoSet (rectRegion 2 k) =
      (step^[k] W₀) (false, ![false, false]) := fun k ↦ by
    have h := helicoidFold_iOminoAllTiles_rect_eq (K := ℕ) 1 k
    rw [Nat.cast_id, ← iterated_rectLayerStep_eq_helicoidFold] at h; rw [← h, hfun]
  exact ⟨by simpa using polyominoTilingCount_iOminoSet_one_left (h := 1) le_rfl,
    by simpa using polyominoTilingCount_iOminoSet_one_left (h := 2) (by omega),
    polyominoTilingCount_iOminoSet_1x3,
    by rw [h2_eval 1, Function.iterate_one]; exact h1 false false,
    by rw [h2_eval 2, Function.iterate_succ_apply', Function.iterate_one]; exact h2 false false,
    by rw [h2_eval 3, Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_one]; exact h3⟩

/-- **Unsigned 32-bit overflow bound (line 1051)**: at most 3 pre-step frontier configurations
contribute per step of `iOminoAllTiles`, and `1431655765 = (2^32 - 1) / 3` satisfies
`3 * 1431655765 < 2 ^ 32 ≤ 3 * 1431655766`. -/
theorem u32_overflow_bound_iOminoAllTiles :
    3 * 1431655765 < 2 ^ 32 ∧ 2 ^ 32 ≤ 3 * 1431655766 := by decide

/-- Single-step contraction bound justifying `u32_overflow_bound_iOminoAllTiles`: because
`⟨true, true, b, α₂⟩ ∉ iOminoAllTiles`, any `helicoidStep` with `iOminoAllTiles` sums at most
3 entries of `W`, keeping all updated entries strictly below `2 ^ 32` whenever `W ≤ 1431655765`. -/
theorem helicoidStep_iOminoAllTiles_lt_u32 {l : ℕ} (W : HelicoidState Bool Bool (l + 1) ℕ)
    (hW : ∀ s, W s ≤ 1431655765) (s : Bool × (Fin (l + 1) → Bool)) :
    helicoidStep W (wangSetIndicator (K := ℕ) iOminoAllTiles) s < 2 ^ 32 := by
  rcases s with ⟨α₂, w⟩; rw [helicoidStep_apply, Fintype.sum_bool]; simp only [Fintype.sum_bool]
  have h11 : wangSetIndicator (K := ℕ) iOminoAllTiles ⟨true, true, w (Fin.last l), α₂⟩ = 0 :=
    wangSetIndicator_of_notMem (by simp)
  have hle : ∀ st (t : WangTile Bool Bool),
      W st * wangSetIndicator (K := ℕ) iOminoAllTiles t ≤ 1431655765 := fun st t ↦ by
    have ht : wangSetIndicator (K := ℕ) iOminoAllTiles t ≤ 1 := by
      rw [wangSetIndicator_def]; dsimp only; split_ifs <;> omega
    exact (Nat.mul_le_mul_left (W st) ht).trans (by rw [mul_one]; exact hW st)
  have h00 := hle (false, Fin.cons false (Fin.init w)) ⟨false, false, w (Fin.last l), α₂⟩
  have h01 := hle (false, Fin.cons true (Fin.init w)) ⟨false, true, w (Fin.last l), α₂⟩
  have h10 := hle (true, Fin.cons false (Fin.init w)) ⟨true, false, w (Fin.last l), α₂⟩
  have hbound := u32_overflow_bound_iOminoAllTiles.1
  rw [h11, mul_zero, zero_add]; omega

end AllIOminoExample

/-! ### General "tiles growing" method (`iOminoGrowingTiles`) and Examples 4.2–4.4 -/

section GrowingMethod

private lemma iOminoGrowingTiles_transpose_iff {N : ℕ} [NeZero N] {S : Finset ℕ}
    (w : WangTile (Fin N) (Fin N)) :
    w ∈ iOminoGrowingTiles N S ↔ WangTile.transpose w ∈ iOminoGrowingTiles N S := by
  have symm_dir : ∀ t : WangTile (Fin N) (Fin N),
      t ∈ iOminoGrowingTiles N S → WangTile.transpose t ∈ iOminoGrowingTiles N S := fun t ht ↦ by
    rw [mem_iOminoGrowingTiles] at ht ⊢
    rcases ht with ⟨k, hkS, hk1, hk2, hl, htp, hb, hr⟩ |
      ⟨k, hkS, hk1, hk2, hl, htp, hb, hr⟩ | ⟨i, hi1, hi2, hl, htp, hb, hr⟩ |
      ⟨i, hi1, hi2, hl, htp, hb, hr⟩ | ⟨h2, hl, htp, hb, hr⟩ | ⟨h2, hl, htp, hb, hr⟩
    · exact Or.inr (Or.inl ⟨k, hkS, hk1, hk2, htp, hl, hr, hb⟩)
    · exact Or.inl ⟨k, hkS, hk1, hk2, htp, hl, hr, hb⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi1, hi2, htp, hl, hr, hb⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi1, hi2, htp, hl, hr, hb⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, htp, hl, hr, hb⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, htp, hl, hr, hb⟩))))
  exact ⟨symm_dir w, fun hw ↦ by
    have h := symm_dir (WangTile.transpose w) hw; rwa [WangTile.transpose_transpose] at h⟩

private def mkVertGrowing (N : ℕ) [NeZero N] (k : ℕ) (hk : 2 ≤ k ∧ k ≤ N) :
    IrreducibleWangTiling (Fin N) (Fin N) (iOmino k) 0 0 :=
  let t0 : RegionWangTiling (Fin N) (Fin N) (iOmino k) 0 0 :=
    { tile := fun u ↦
        have hu := mem_iOmino.mp u.2
        ⟨0, if h : u.1.2 + 1 < k then ⟨(u.1.2 + 1).toNat, by omega⟩ else 0,
          ⟨u.1.2.toNat, by omega⟩, 0⟩
      match_right := fun _ _ _ ↦ rfl
      match_top := fun p q hq ↦ by
        have hp := mem_iOmino.mp p.2; have hq' := mem_iOmino.mp q.2
        have hq2 := congrArg Prod.snd hq; dsimp at hq2 ⊢
        split_ifs with hlt <;> [exact Fin.ext (by dsimp; omega); omega]
      bdry_left := fun _ _ ↦ rfl, bdry_right := fun _ _ ↦ rfl
      bdry_top := fun p hp ↦ by
        obtain ⟨h1, _, _⟩ := mem_iOmino.mp p.2; dsimp
        split_ifs with hlt <;> [exact False.elim (hp (mem_iOmino.mpr ⟨h1, by omega, hlt⟩)); rfl]
      bdry_bottom := fun p hp ↦ by
        obtain ⟨h1, _, _⟩ := mem_iOmino.mp p.2
        have hy0 : p.1.2 = 0 := by by_contra; exact hp (mem_iOmino.mpr ⟨h1, by omega, by omega⟩)
        ext; dsimp; omega }
  mkIOminoIrred (by omega) t0 fun y hy ↦ by
    dsimp [t0]; split_ifs with hlt
    · intro h0; have := congrArg Fin.val h0; dsimp at this; omega
    · omega

private lemma mkVertGrowing_mem {N : ℕ} [NeZero N] {S : Finset ℕ} {k : ℕ} (hkS : k ∈ S)
    (hk : 2 ≤ k ∧ k ≤ N) (u : iOmino k) :
    (mkVertGrowing N k hk).1.tile u ∈ iOminoGrowingTiles N S := by
  have hu := mem_iOmino.mp u.2; rw [mem_iOminoGrowingTiles]
  dsimp [mkVertGrowing, mkIOminoIrred]
  split_ifs with hlt
  · by_cases hy0 : u.1.2 = 0
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl, ?_, ?_, rfl⟩))))
      · dsimp; omega
      · ext; dsimp; omega
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨u.1.2.toNat, by omega, by omega,
        rfl, ?_, rfl, rfl⟩)))
      dsimp; omega
  · exact Or.inr (Or.inl ⟨k, hkS, hk.1, hk.2, rfl, rfl, by omega, rfl⟩)

private lemma growing_tile_dichotomy {N : ℕ} [NeZero N] {S : Finset ℕ}
    {t : WangTile (Fin N) (Fin N)} (ht : t ∈ iOminoGrowingTiles N S) :
    (t.left = 0 ∧ t.right = 0 ∧ (t.top ≠ 0 ∨ t.bottom ≠ 0)) ∨
      (t.top = 0 ∧ t.bottom = 0 ∧ (t.left ≠ 0 ∨ t.right ≠ 0)) := by
  rcases mem_iOminoGrowingTiles.mp ht with
    ⟨_, _, _, _, hl, htp, hb, hr⟩ | ⟨_, _, _, _, hl, htp, hb, hr⟩ |
    ⟨_, _, _, hl, htp, hb, _⟩ | ⟨_, _, _, hl, htp, _, hr⟩ |
    ⟨_, hl, htp, hb, hr⟩ | ⟨_, hl, htp, hb, hr⟩
  · exact Or.inr ⟨htp, hb, Or.inr fun h ↦ by rw [h] at hr; simp at hr; omega⟩
  · exact Or.inl ⟨hl, hr, Or.inr fun h ↦ by rw [h] at hb; simp at hb; omega⟩
  · exact Or.inr ⟨htp, hb, Or.inl fun h ↦ by rw [h] at hl; simp at hl⟩
  · exact Or.inl ⟨hl, hr, Or.inl fun h ↦ by rw [h] at htp; simp at htp⟩
  · exact Or.inr ⟨htp, hb, Or.inl fun h ↦ by rw [h] at hl; simp at hl⟩
  · exact Or.inl ⟨hl, hr, Or.inl fun h ↦ by rw [h] at htp; simp at htp⟩

private lemma growing_vert_or_horiz {N : ℕ} [NeZero N] {S : Finset ℕ} {P : Finset (ℤ × ℤ)}
    (t : IrreducibleWangTiling (Fin N) (Fin N) P 0 0)
    (ht : ∀ u : P, t.1.tile u ∈ iOminoGrowingTiles N S) :
    (∀ u : P, (t.1.tile u).left = 0 ∧ (t.1.tile u).right = 0) ∨
      (∀ u : P, (t.1.tile u).top = 0 ∧ (t.1.tile u).bottom = 0) :=
  vert_or_horiz_of_dichotomy t
    (fun u ↦ (growing_tile_dichotomy (ht u)).elim (fun h ↦ Or.inl ⟨h.1, h.2.1⟩)
      (fun h ↦ Or.inr ⟨h.1, h.2.1⟩))
    (fun u h0 ↦ by
      rcases growing_tile_dichotomy (ht u) with ⟨_, _, h | h⟩ | ⟨_, _, h | h⟩ <;> simp [h0] at h)

private lemma vert_iOminoGrowingTiles_unique {N : ℕ} [NeZero N] {S : Finset ℕ}
    {P : Finset (ℤ × ℤ)} (hP : P.Nonempty) (hPnorm : normalizePoly P = P)
    (t : IrreducibleWangTiling (Fin N) (Fin N) P 0 0)
    (ht : ∀ u : P, t.1.tile u ∈ iOminoGrowingTiles N S)
    (hv : ∀ u : P, (t.1.tile u).left = 0 ∧ (t.1.tile u).right = 0) :
    ∃ k ∈ S, ∃ (hk : 2 ≤ k ∧ k ≤ N) (hPi : P = iOmino k),
      ∀ u : P, t.1.tile u = (mkVertGrowing N k hk).1.tile ⟨u.1, hPi ▸ u.2⟩ := by
  obtain ⟨hPi, htop⟩ := vert_normalized_eq_iOmino hP hPnorm t hv
  have hmem : ∀ z : ℤ × ℤ, z ∈ P ↔ z ∈ iOmino P.card := fun z ↦ by nth_rw 1 [hPi]
  have hcpos : 1 ≤ P.card := Finset.card_pos.mpr hP
  have hbot_val : ∀ y : ℕ, (hy : y < P.card) → (hyP : (0, (y : ℤ)) ∈ P) →
      (t.1.tile ⟨(0, (y : ℤ)), hyP⟩).bottom.val = y := by
    intro y hy hyP; induction y with
    | zero =>
      rw [t.1.bdry_bottom _ fun hm ↦ by
        have := (mem_iOmino.mp ((hmem _).mp hm)).2.1; dsimp at this; omega]
      rfl
    | succ m ih =>
      have hmP : (0, (m : ℤ)) ∈ P := (hmem _).mpr (zero_nat_mem_iOmino m (by omega))
      let pm : P := ⟨(0, (m : ℤ)), hmP⟩; let pm1 : P := ⟨(0, ((m + 1 : ℕ) : ℤ)), hyP⟩
      have hmt : (t.1.tile pm1).bottom = (t.1.tile pm).top :=
        (t.1.match_top pm pm1 (Prod.ext rfl (by dsimp [pm, pm1]))).symm
      have htop_ne : (t.1.tile pm).top ≠ 0 := htop m (by omega) hmP
      have htop_step : (t.1.tile pm).top.val = (t.1.tile pm).bottom.val + 1 := by
        rcases mem_iOminoGrowingTiles.mp (ht pm) with
          ⟨_, _, _, _, _, htp, _, _⟩ | ⟨_, _, _, _, _, htp, _, _⟩ |
          ⟨_, _, _, _, htp, _, _⟩ | ⟨i, _, _, _, htp, hb, _⟩ |
          ⟨_, _, htp, _, _⟩ | ⟨_, _, htp, hb, _⟩
        · exact False.elim (htop_ne htp)
        · exact False.elim (htop_ne htp)
        · exact False.elim (htop_ne htp)
        · omega
        · exact False.elim (htop_ne htp)
        · have hb0 : (t.1.tile pm).bottom.val = 0 := by rw [hb]; rfl
          omega
      change (t.1.tile pm1).bottom.val = m + 1; rw [hmt, htop_step, ih (by omega) hmP]
  have hptop : (0, ((P.card - 1 : ℕ) : ℤ)) ∈ P :=
    (hmem _).mpr (zero_nat_mem_iOmino (P.card - 1) (by omega))
  let ptop : P := ⟨(0, ((P.card - 1 : ℕ) : ℤ)), hptop⟩
  have htop0 : (t.1.tile ptop).top = 0 := t.1.bdry_top ptop fun hm ↦ by
    have := mem_iOmino.mp ((hmem _).mp hm); dsimp [ptop] at this; omega
  obtain ⟨k, hkS, hk1, hk2, hb⟩ :
      ∃ k ∈ S, 2 ≤ k ∧ k ≤ N ∧ (t.1.tile ptop).bottom.val = k - 1 := by
    rcases mem_iOminoGrowingTiles.mp (ht ptop) with
      ⟨_, _, _, _, _, _, _, hr⟩ | ⟨k, hkS, hk1, hk2, _, _, hb, _⟩ |
      ⟨_, _, _, hl, _, _, _⟩ | ⟨_, _, _, _, htp, _, _⟩ |
      ⟨_, hl, _, _, _⟩ | ⟨_, _, htp, _, _⟩
    · exact False.elim (by have := (hv ptop).2; rw [this] at hr; simp at hr; omega)
    · exact ⟨k, hkS, hk1, hk2, hb⟩
    · exact False.elim (by have := (hv ptop).1; rw [this] at hl; simp at hl)
    · exact False.elim (by rw [htop0] at htp; simp at htp)
    · exact False.elim (by have := (hv ptop).1; rw [this] at hl; simp at hl)
    · exact False.elim (by rw [htop0] at htp; simp at htp)
  have hbot_ptop : (t.1.tile ptop).bottom.val = P.card - 1 := hbot_val (P.card - 1) (by omega) hptop
  have hPk_set : P = iOmino k := hPi.trans (congrArg iOmino (by omega))
  have hmemk : ∀ z : ℤ × ℤ, z ∈ P ↔ z ∈ iOmino k := fun z ↦ by rw [hPk_set]
  refine ⟨k, hkS, ⟨hk1, hk2⟩, hPk_set, fun u ↦ ?_⟩
  obtain ⟨hx0, hy0, hyn⟩ := mem_iOmino.mp ((hmemk u.1).mp u.2)
  have hu_mem : (0, (u.1.2.toNat : ℤ)) ∈ P :=
    (hmemk _).mpr (zero_nat_mem_iOmino u.1.2.toNat (by omega))
  have hueq : u = ⟨(0, (u.1.2.toNat : ℤ)), hu_mem⟩ :=
    Subtype.ext (Prod.ext hx0 (by dsimp; omega))
  have hbu : (t.1.tile u).bottom.val = u.1.2.toNat :=
    hueq ▸ hbot_val u.1.2.toNat (by omega) hu_mem
  have htu : (t.1.tile u).top =
      if h : u.1.2 + 1 < k then ⟨(u.1.2 + 1).toNat, by omega⟩ else 0 := by
    split_ifs with hlt
    · have hn_mem : (0, ((u.1.2.toNat + 1 : ℕ) : ℤ)) ∈ P :=
        (hmemk _).mpr (zero_nat_mem_iOmino (u.1.2.toNat + 1) (by omega))
      let next : P := ⟨(0, ((u.1.2.toNat + 1 : ℕ) : ℤ)), hn_mem⟩
      have hmt := t.1.match_top u next (Prod.ext hx0.symm (by dsimp [next]; omega))
      exact Fin.ext (by rw [hmt, hbot_val (u.1.2.toNat + 1) (by omega) hn_mem]; dsimp; omega)
    · exact t.1.bdry_top u fun hm ↦ hlt (mem_iOmino.mp ((hmemk _).mp hm)).2.2
  exact WangTile.ext (hv u).1 htu
    (Fin.ext (by dsimp [mkVertGrowing, mkIOminoIrred]; exact hbu)) (hv u).2

private lemma growing_unique_on_iOmino {N : ℕ} [NeZero N] {S : Finset ℕ} {k : ℕ}
    (hk : 2 ≤ k ∧ k ≤ N) (t : IrreducibleWangTiling (Fin N) (Fin N) (iOmino k) 0 0)
    (ht : ∀ u, t.1.tile u ∈ iOminoGrowingTiles N S) : t = mkVertGrowing N k hk := by
  have hP : (iOmino k).Nonempty := ⟨(0, 0), zero_zero_mem_iOmino (by omega)⟩
  have hPnorm : normalizePoly (iOmino k) = iOmino k :=
    normalizePoly_eq_self_of_min_zero (zero_zero_mem_iOmino (by omega)) fun u hu ↦ by
      have := mem_iOmino.mp hu; omega
  have hc2 : 2 ≤ (iOmino k).card := by simpa [card_iOmino] using hk.1
  rcases growing_vert_or_horiz t ht with hv | hh
  · obtain ⟨m, _, hm, hPm, htile⟩ := vert_iOminoGrowingTiles_unique hP hPnorm t ht hv
    have hm_eq : m = k := Eq.symm (by simpa [card_iOmino] using congrArg Finset.card hPm)
    subst hm_eq; exact Subtype.ext (RegionWangTiling.ext (funext fun u ↦ htile u))
  · exfalso
    obtain ⟨m, _, _, hPm⟩ := horiz_of_antiDiag_vert iOminoGrowingTiles_transpose_iff
      (fun Q hQ hQn _ t' ht' hv' ↦
        let ⟨m, hmS, hm, hQm, _⟩ := vert_iOminoGrowingTiles_unique hQ hQn t' ht' hv'
        ⟨m, hmS, hm.1, hQm⟩) hP hPnorm hc2 t ht hh
    have h01 : (0, 1) ∈ iOmino k := zero_one_mem_iOmino (by omega)
    rw [hPm, mem_horizIOmino] at h01; omega

/-- **General "tiles growing" decomposition theorem (lines 1173–1186)**: for any `N : ℕ`
(`[NeZero N]`) and finite `S : Finset ℕ` with `∀ k ∈ S, 2 ≤ k ∧ k ≤ N`, `iOminoGrowingTiles N S`
is an unweighted Wang decomposition of `{ P | ∃ k ∈ S, P = iOmino k }`. -/
theorem isWangDecomposition_iOminoGrowingTiles {N : ℕ} [NeZero N] {S : Finset ℕ}
    (hS : ∀ k ∈ S, 2 ≤ k ∧ k ≤ N) :
    IsWangDecomposition (0 : Fin N) (0 : Fin N) (iOminoGrowingTiles N S)
      { P | ∃ k ∈ S, P = iOmino k } := by
  refine isWangDecomposition_of_normalized fun P hP hPnorm ↦ ?_
  have hMiff : (∃ Q ∈ ({ P | ∃ k ∈ S, P = iOmino k } : Set (Finset (ℤ × ℤ))), RotCongruent Q P) ↔
      ∃ k ∈ S, P = iOmino k ∨ P = horizIOmino k :=
    ⟨fun ⟨_, ⟨k, hkS, rfl⟩, hc⟩ ↦
        ⟨k, hkS, (rotCongruent_iOmino_of_norm (by have := (hS k hkS).1; omega) hPnorm).mp hc⟩,
      fun ⟨k, hkS, h⟩ ↦ ⟨iOmino k, ⟨k, hkS, rfl⟩, h.elim (fun h ↦ h ▸ rotCongruent_refl _)
        fun h ↦ (rotCongruent_iOmino_of_norm (by have := (hS k hkS).1; omega) hPnorm).mpr
          (Or.inr h)⟩⟩
  rw [hMiff]
  constructor
  · rintro ⟨k, hkS, rfl | rfl⟩
    · exact ⟨mkVertGrowing N k (hS k hkS), mkVertGrowing_mem hkS (hS k hkS),
        growing_unique_on_iOmino (hS k hkS)⟩
    · exact existsUnique_horiz_of_vert iOminoGrowingTiles_transpose_iff
        (by have := (hS k hkS).1; omega) (mkVertGrowing N k (hS k hkS))
        (mkVertGrowing_mem hkS (hS k hkS)) (growing_unique_on_iOmino (hS k hkS))
  · intro hn t ht
    rcases growing_vert_or_horiz t ht with hv | hh
    · obtain ⟨k, hkS, _, rfl, _⟩ := vert_iOminoGrowingTiles_unique hP hPnorm t ht hv
      exact hn ⟨k, hkS, Or.inl rfl⟩
    · have hc2 : 2 ≤ P.card := by
        by_contra hc1
        have hP0 := (eq_monoI1_of_card_eq_one hP hPnorm
          (by have := Finset.card_pos.mpr hP; omega)).trans monoI1_eq_singleton
        subst hP0
        have h0 := singleton_tile_eq t ⟨(0, 0), Finset.mem_singleton_self _⟩
        rcases growing_tile_dichotomy (ht ⟨(0, 0), Finset.mem_singleton_self _⟩) with
          ⟨_, _, h | h⟩ | ⟨_, _, h | h⟩ <;> simp [h0] at h
      obtain ⟨k, hkS, _, rfl⟩ := horiz_of_antiDiag_vert iOminoGrowingTiles_transpose_iff
        (fun Q hQ hQn _ t' ht' hv' ↦
          let ⟨m, hmS, hm, hQm, _⟩ := vert_iOminoGrowingTiles_unique hQ hQn t' ht' hv'
          ⟨m, hmS, hm.1, hQm⟩) hP hPnorm hc2 t ht hh
      exact hn ⟨k, hkS, Or.inr rfl⟩

/-- **`monoI1`-insertion variant of the growing method**: inserting `⟨0, 0, 0, 0⟩` into
`iOminoGrowingTiles N S` yields a Wang decomposition of
`insert monoI1 { P | ∃ k ∈ S, P = iOmino k }`. -/
theorem isWangDecomposition_insert_monoI1_iOminoGrowingTiles {N : ℕ} [NeZero N] {S : Finset ℕ}
    (hS : ∀ k ∈ S, 2 ≤ k ∧ k ≤ N) :
    IsWangDecomposition (0 : Fin N) (0 : Fin N)
      (insert ⟨0, 0, 0, 0⟩ (iOminoGrowingTiles N S))
      (insert monoI1 { P | ∃ k ∈ S, P = iOmino k }) :=
  (isWangDecomposition_iOminoGrowingTiles hS).insert_monoI1

/-- **Helicoid enumeration corollary for `iOminoGrowingTiles N S`**. -/
theorem helicoidFold_iOminoGrowingTiles_rect_eq {N : ℕ} [NeZero N] {S : Finset ℕ}
    (hS : ∀ k ∈ S, 2 ≤ k ∧ k ≤ N) {K : Type*} [CommSemiring K] (l h_ht : ℕ) :
    helicoidFold (helicoidInitialState (l := l + 1) (K := K) (0 : Fin N) (0 : Fin N))
        (rectHelicoidTileSets l h_ht (0 : Fin N)
          (wangSetIndicator (K := K) (iOminoGrowingTiles N S)))
        (0, fun _ ↦ 0) =
      (polyominoTilingCount { P | ∃ k ∈ S, P = iOmino k } (rectRegion (l + 1) h_ht) : K) :=
  helicoidFold_rect_eq_polyominoTilingCount
    ((isWangDecomposition_iOminoGrowingTiles hS).isWeightedWangDecomposition K) l h_ht

/-! #### Explicit examples `ex:I2+I3`, `ex:I2`, `ex:I3`, and `i1i2i3Tiles` -/

private lemma exists_one_le_lt_three (Φ : ℕ → Prop) :
    (∃ i : ℕ, 1 ≤ i ∧ i + 1 < 3 ∧ Φ i) ↔ Φ 1 :=
  ⟨fun ⟨i, hi1, hi2, hp⟩ ↦ (by omega : i = 1) ▸ hp, fun hp ↦ ⟨1, le_rfl, by omega, hp⟩⟩

/-- Explicit 8-tile list equality for `i2i3Tiles` (`σ = θ = 3`, lines 1143–1146). -/
theorem i2i3Tiles_eq :
    i2i3Tiles =
      ({⟨0, 0, 2, 0⟩, ⟨0, 0, 0, 2⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩,
        ⟨0, 2, 1, 0⟩, ⟨2, 0, 0, 1⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩} :
        Set (WangTile (Fin 3) (Fin 3))) := by
  ext t; rw [i2i3Tiles_def, mem_iOminoGrowingTiles]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_one_le_lt_three]
  rcases t with ⟨l, tp, b, r⟩
  fin_cases l <;> fin_cases tp <;> fin_cases b <;> fin_cases r <;> simp

/-- Explicit 4-tile list equality for `i2Tiles` (`σ = θ = 2`, line 1194). -/
theorem i2Tiles_eq :
    i2Tiles =
      ({⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩} :
        Set (WangTile (Fin 2) (Fin 2))) := by
  have h0 : ∀ Φ : ℕ → Prop, (∃ i : ℕ, 1 ≤ i ∧ i + 1 < 2 ∧ Φ i) ↔ False := fun _ ↦
    iff_false_intro fun ⟨i, hi1, hi2, _⟩ ↦ by omega
  ext t; rw [i2Tiles_def, mem_iOminoGrowingTiles]; simp only [Finset.mem_singleton, h0]
  rcases t with ⟨l, tp, b, r⟩
  fin_cases l <;> fin_cases tp <;> fin_cases b <;> fin_cases r <;> simp

/-- Explicit 6-tile list equality for `i3Tiles` (`σ = θ = 3`, lines 1205–1206). -/
theorem i3Tiles_eq :
    i3Tiles =
      ({⟨0, 0, 2, 0⟩, ⟨0, 0, 0, 2⟩, ⟨0, 2, 1, 0⟩, ⟨2, 0, 0, 1⟩,
        ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩} : Set (WangTile (Fin 3) (Fin 3))) := by
  ext t; rw [i3Tiles_def, mem_iOminoGrowingTiles]
  simp only [Finset.mem_singleton, exists_one_le_lt_three]
  rcases t with ⟨l, tp, b, r⟩
  fin_cases l <;> fin_cases tp <;> fin_cases b <;> fin_cases r <;> simp

/-- Explicit 9-tile list equality for `i1i2i3Tiles`. -/
theorem i1i2i3Tiles_eq :
    i1i2i3Tiles =
      ({⟨0, 0, 0, 0⟩, ⟨0, 0, 2, 0⟩, ⟨0, 0, 0, 2⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩,
        ⟨0, 2, 1, 0⟩, ⟨2, 0, 0, 1⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩} :
        Set (WangTile (Fin 3) (Fin 3))) := by
  rw [i1i2i3Tiles_def, i2i3Tiles_eq]

@[simp, grind =] lemma mem_i2i3Tiles {t : WangTile (Fin 3) (Fin 3)} :
    t ∈ i2i3Tiles ↔
      t = ⟨0, 0, 2, 0⟩ ∨ t = ⟨0, 0, 0, 2⟩ ∨ t = ⟨0, 0, 1, 0⟩ ∨ t = ⟨0, 0, 0, 1⟩ ∨
      t = ⟨0, 2, 1, 0⟩ ∨ t = ⟨2, 0, 0, 1⟩ ∨ t = ⟨0, 1, 0, 0⟩ ∨ t = ⟨1, 0, 0, 0⟩ :=
  by rw [i2i3Tiles_eq]; rfl

@[simp, grind =] lemma mem_i2Tiles {t : WangTile (Fin 2) (Fin 2)} :
    t ∈ i2Tiles ↔ t = ⟨0, 0, 1, 0⟩ ∨ t = ⟨0, 0, 0, 1⟩ ∨ t = ⟨0, 1, 0, 0⟩ ∨ t = ⟨1, 0, 0, 0⟩ :=
  by rw [i2Tiles_eq]; rfl

@[simp, grind =] lemma mem_i3Tiles {t : WangTile (Fin 3) (Fin 3)} :
    t ∈ i3Tiles ↔
      t = ⟨0, 0, 2, 0⟩ ∨ t = ⟨0, 0, 0, 2⟩ ∨ t = ⟨0, 2, 1, 0⟩ ∨ t = ⟨2, 0, 0, 1⟩ ∨
      t = ⟨0, 1, 0, 0⟩ ∨ t = ⟨1, 0, 0, 0⟩ := by rw [i3Tiles_eq]; rfl

@[simp, grind =] lemma mem_i1i2i3Tiles {t : WangTile (Fin 3) (Fin 3)} :
    t ∈ i1i2i3Tiles ↔
      t = ⟨0, 0, 0, 0⟩ ∨ t = ⟨0, 0, 2, 0⟩ ∨ t = ⟨0, 0, 0, 2⟩ ∨ t = ⟨0, 0, 1, 0⟩ ∨
      t = ⟨0, 0, 0, 1⟩ ∨ t = ⟨0, 2, 1, 0⟩ ∨ t = ⟨2, 0, 0, 1⟩ ∨ t = ⟨0, 1, 0, 0⟩ ∨
      t = ⟨1, 0, 0, 0⟩ := by rw [i1i2i3Tiles_eq]; rfl

/-- **Example `ex:I2+I3`**: `i2i3Tiles` is a Wang decomposition of `{dominoI2, straightI3}`. -/
theorem isWangDecomposition_i2i3Tiles :
    IsWangDecomposition (0 : Fin 3) (0 : Fin 3) i2i3Tiles {dominoI2, straightI3} := by
  rw [i2i3Tiles_def, show {dominoI2, straightI3} =
    ({ P | ∃ k ∈ ({2, 3} : Finset ℕ), P = iOmino k } : Set (Finset (ℤ × ℤ))) by
    ext P; simp [dominoI2_def, straightI3_def]]
  exact isWangDecomposition_iOminoGrowingTiles fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega

/-- **Example `ex:I2`**: `i2Tiles` is a Wang decomposition of `{dominoI2}`. -/
theorem isWangDecomposition_i2Tiles :
    IsWangDecomposition (0 : Fin 2) (0 : Fin 2) i2Tiles {dominoI2} := by
  rw [i2Tiles_def, show ({dominoI2} : Set (Finset (ℤ × ℤ))) =
    { P | ∃ k ∈ ({2} : Finset ℕ), P = iOmino k } by ext P; simp [dominoI2_def]]
  exact isWangDecomposition_iOminoGrowingTiles fun k hk ↦ by rw [Finset.mem_singleton] at hk; omega

/-- **Example `ex:I3`**: `i3Tiles` is a Wang decomposition of `{straightI3}`. -/
theorem isWangDecomposition_i3Tiles :
    IsWangDecomposition (0 : Fin 3) (0 : Fin 3) i3Tiles {straightI3} := by
  rw [i3Tiles_def, show ({straightI3} : Set (Finset (ℤ × ℤ))) =
    { P | ∃ k ∈ ({3} : Finset ℕ), P = iOmino k } by ext P; simp [straightI3_def]]
  exact isWangDecomposition_iOminoGrowingTiles fun k hk ↦ by rw [Finset.mem_singleton] at hk; omega

/-- **`{I₁, I₂, I₃}` decomposition** (`i1i2i3Tiles`, used by Section 5.2): inserting
`⟨0, 0, 0, 0⟩` into `i2i3Tiles` decomposes `{monoI1, dominoI2, straightI3}`. -/
theorem isWangDecomposition_i1i2i3Tiles :
    IsWangDecomposition (0 : Fin 3) (0 : Fin 3) i1i2i3Tiles {monoI1, dominoI2, straightI3} := by
  rw [i1i2i3Tiles_def]; exact isWangDecomposition_i2i3Tiles.insert_monoI1

/-- Helicoid enumeration corollary for `{dominoI2, straightI3}` (`ex:I2+I3`). -/
theorem helicoidFold_i2i3Tiles_rect_eq {K : Type*} [CommSemiring K] (l h_ht : ℕ) :
    helicoidFold (helicoidInitialState (l := l + 1) (K := K) (0 : Fin 3) (0 : Fin 3))
        (rectHelicoidTileSets l h_ht (0 : Fin 3) (wangSetIndicator (K := K) i2i3Tiles))
        (0, fun _ ↦ 0) =
      (polyominoTilingCount {dominoI2, straightI3} (rectRegion (l + 1) h_ht) : K) :=
  helicoidFold_rect_eq_polyominoTilingCount
    (isWangDecomposition_i2i3Tiles.isWeightedWangDecomposition K) l h_ht

/-- Helicoid enumeration corollary for `{dominoI2}` (`ex:I2`). -/
theorem helicoidFold_i2Tiles_rect_eq {K : Type*} [CommSemiring K] (l h_ht : ℕ) :
    helicoidFold (helicoidInitialState (l := l + 1) (K := K) (0 : Fin 2) (0 : Fin 2))
        (rectHelicoidTileSets l h_ht (0 : Fin 2) (wangSetIndicator (K := K) i2Tiles))
        (0, fun _ ↦ 0) =
      (polyominoTilingCount {dominoI2} (rectRegion (l + 1) h_ht) : K) :=
  helicoidFold_rect_eq_polyominoTilingCount
    (isWangDecomposition_i2Tiles.isWeightedWangDecomposition K) l h_ht

/-- Helicoid enumeration corollary for `{straightI3}` (`ex:I3`). -/
theorem helicoidFold_i3Tiles_rect_eq {K : Type*} [CommSemiring K] (l h_ht : ℕ) :
    helicoidFold (helicoidInitialState (l := l + 1) (K := K) (0 : Fin 3) (0 : Fin 3))
        (rectHelicoidTileSets l h_ht (0 : Fin 3) (wangSetIndicator (K := K) i3Tiles))
        (0, fun _ ↦ 0) =
      (polyominoTilingCount {straightI3} (rectRegion (l + 1) h_ht) : K) :=
  helicoidFold_rect_eq_polyominoTilingCount
    (isWangDecomposition_i3Tiles.isWeightedWangDecomposition K) l h_ht

/-- Helicoid enumeration corollary for `{monoI1, dominoI2, straightI3}` (`i1i2i3Tiles`). -/
theorem helicoidFold_i1i2i3Tiles_rect_eq {K : Type*} [CommSemiring K] (l h_ht : ℕ) :
    helicoidFold (helicoidInitialState (l := l + 1) (K := K) (0 : Fin 3) (0 : Fin 3))
        (rectHelicoidTileSets l h_ht (0 : Fin 3) (wangSetIndicator (K := K) i1i2i3Tiles))
        (0, fun _ ↦ 0) =
      (polyominoTilingCount {monoI1, dominoI2, straightI3} (rectRegion (l + 1) h_ht) : K) :=
  helicoidFold_rect_eq_polyominoTilingCount
    (isWangDecomposition_i1i2i3Tiles.isWeightedWangDecomposition K) l h_ht

end GrowingMethod

end Papers.arxiv_2503_17698
