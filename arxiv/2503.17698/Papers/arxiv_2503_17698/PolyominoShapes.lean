module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Kai
   Liang, "Solving Tiling Enumeration Problems by Tensor Network Contractions", arXiv:2503.17698
   (v4), https://arxiv.org/abs/2503.17698. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Grid.Polyomino
public import Mathlib.Order.Partition.Finpartition

/-!
# Polyomino Congruence, Tilings, Small Polyominoes, and Benchmarks

This module develops polyomino congruence under $90^\circ$-multiple rotations and translations,
polyomino tilings on finite lattice regions $R \subseteq \mathbb{Z} \times \mathbb{Z}$, the
computable list-normalization bridge, I-shaped polyominoes, the 5 small polyominoes
($I_1, I_2, I_3, L_3, O_4$), the exact rectangular $O_4$ tiling theorem, and concrete rectangular
tiling-count benchmarks, reusing `PaperLib.Combinatorics.Grid.Polyomino`.

## Main declarations

- **Isometries, normalization, and rotational congruence**: `rot90`, `rotK`, `translateEquiv`,
  `rotTranslate`, `RotCongruent`, `rotCongruent_equivalence`, `normalizePoly`, `rotOrientations`,
  `rotCongruent_iff_mem_rotOrientations`, `instDecidableRelRotCongruent`, `transposePoly`,
  `reflectXRect`, `rectCellsZ2`.
- **Polyomino tilings on finite regions**: `IsPolyominoTiling`, `PolyominoTiling`,
  `polyominoTilingCount`, `polyominoTilingCount_mono`, `polyominoTilingEquivTranspose`,
  `dvd_card_of_nonempty_polyominoTiling`, `polyominoTilingCount_eq_zero_of_not_dvd`.
- **I-shaped polyominoes and the small five**: `iOmino`, `iOminoSet`, `isNOmino_iOmino`,
  `card_rotOrientations_iOmino_one`, `card_rotOrientations_iOmino`, `monoI1`, `dominoI2`,
  `straightI3`, `rightL3`, `squareO4`, `smallFiveSubsets`, `card_smallFiveSubsets`,
  `polyominoTilingCount_squareO4_rect`.
- **Small area-divisibility obstructions and benchmarks**:
  `polyominoTilingCount_domino_squareO4_eq_zero`, `polyominoTilingCount_rightL3_eq_zero`,
  `polyominoTilingCount_trominoes_eq_zero`, `polyominoTilingCount_dominoI2_two_two`,
  `polyominoTilingCount_dominoI2_two_three`, `polyominoTilingCount_iOminoSet_two_two`,
  `polyominoTilingCount_rightL3_two_three`.

## Source correspondence

- `TilEnumbyTNC_prepv1.tex` (`arXiv:2503.17698`):
  Section 1 (lines 116–141), Subsection 2.1 (lines 223–239), Section 4 intro (line 977),
  Subsections 4.1–4.2 (lines 979–1046, 1077, 1253–1272, 1303–1304), and Subsection 5.3
  (lines 2113–2119).

## Formalization Notes

- When $l = 0$ or $h = 0$, `rectCellsZ2 l h = ∅` has the unique empty partition even if the other
  side is odd; `polyominoTilingCount_squareO4_rect` therefore states $1 \le l$ and $1 \le h$,
  matching the paper's positive chessboard convention.
-/

@[expose] public section

namespace Papers.arxiv_2503_17698

open Combinatorics.Grid

/-! ### Lattice rotations, translations, rectangular regions, and normalization -/

section LatticeIsometries

/-- Counterclockwise $90^\circ$ rotation $(x, y) \mapsto (-y, x)$ on $\mathbb{Z} \times \mathbb{Z}$,
matching `Combinatorics.Grid.gridRotate90Iso`. -/
def rot90 : ℤ × ℤ ≃ ℤ × ℤ := gridRotate90Iso.toEquiv
lemma rot90_def : rot90 = gridRotate90Iso.toEquiv := rfl
@[simp, grind =] lemma rot90_apply (v : ℤ × ℤ) : rot90 v = (-v.2, v.1) := rfl
@[simp, grind =] lemma rot90_symm_apply (v : ℤ × ℤ) : rot90.symm v = (v.2, -v.1) := rfl

/-- Counterclockwise rotation by $90k^\circ$ as an automorphism of `gridGraphZ2`. -/
def gridRotateKIso : Fin 4 → (gridGraphZ2 ≃g gridGraphZ2)
  | ⟨0, _⟩ => SimpleGraph.Iso.refl
  | ⟨1, _⟩ => gridRotate90Iso
  | ⟨2, _⟩ => gridRotate90Iso.trans gridRotate90Iso
  | ⟨3, _⟩ => gridRotate90Iso.symm

/-- Counterclockwise rotation by $90k^\circ$ for $k \in \mathrm{Fin}\,4$ on
$\mathbb{Z} \times \mathbb{Z}$. -/
def rotK (k : Fin 4) : ℤ × ℤ ≃ ℤ × ℤ := (gridRotateKIso k).toEquiv
lemma rotK_def (k : Fin 4) : rotK k = (gridRotateKIso k).toEquiv := rfl
@[simp, grind =] lemma rotK_zero (v : ℤ × ℤ) : rotK 0 v = v := rfl
@[simp, grind =] lemma rotK_one (v : ℤ × ℤ) : rotK 1 v = (-v.2, v.1) := rfl
@[simp, grind =] lemma rotK_two (v : ℤ × ℤ) : rotK 2 v = (-v.1, -v.2) := by
  change gridRotate90Iso (gridRotate90Iso v) = (-v.1, -v.2); simp
@[simp, grind =] lemma rotK_three (v : ℤ × ℤ) : rotK 3 v = (v.2, -v.1) := rfl

lemma rotK_add (k₁ k₂ : Fin 4) (v : ℤ × ℤ) : rotK (k₁ + k₂) v = rotK k₁ (rotK k₂ v) := by
  fin_cases k₁ <;> fin_cases k₂ <;> simp
lemma rotK_symm_apply (k : Fin 4) (v : ℤ × ℤ) : (rotK k).symm v = rotK (-k) v :=
  (rotK k).injective (by rw [Equiv.apply_symm_apply, ← rotK_add, add_neg_cancel, rotK_zero])
lemma rotK_symm (k : Fin 4) : (rotK k).symm = rotK (-k) := Equiv.ext (rotK_symm_apply k)
lemma rotK_map_add (k : Fin 4) (u v : ℤ × ℤ) : rotK k (u + v) = rotK k u + rotK k v := by
  fin_cases k <;> ext <;> simp <;> ring
lemma rotK_map_zero (k : Fin 4) : rotK k (0, 0) = (0, 0) := by fin_cases k <;> simp

/-- Translation $(x, y) \mapsto (x + v_1, y + v_2)$ on $\mathbb{Z} \times \mathbb{Z}$, matching
`Combinatorics.Grid.gridTranslateIso`. -/
def translateEquiv (v : ℤ × ℤ) : ℤ × ℤ ≃ ℤ × ℤ := (gridTranslateIso v).toEquiv
lemma translateEquiv_def (v : ℤ × ℤ) : translateEquiv v = (gridTranslateIso v).toEquiv := rfl
@[simp, grind =] lemma translateEquiv_apply (v u : ℤ × ℤ) : translateEquiv v u = u + v := rfl
@[simp, grind =] lemma translateEquiv_symm_apply (v u : ℤ × ℤ) :
    (translateEquiv v).symm u = u - v := rfl

/-- Rigid motion rotating $P \subseteq \mathbb{Z} \times \mathbb{Z}$ by $90k^\circ$ and translating
by $v$. -/
def rotTranslate (k : Fin 4) (v : ℤ × ℤ) (P : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (P.map (rotK k).toEmbedding).map (translateEquiv v).toEmbedding
lemma rotTranslate_def (k : Fin 4) (v : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    rotTranslate k v P = (P.map (rotK k).toEmbedding).map (translateEquiv v).toEmbedding := rfl

@[simp, grind =] lemma mem_rotTranslate {k : Fin 4} {v : ℤ × ℤ} {P : Finset (ℤ × ℤ)}
    {w : ℤ × ℤ} : w ∈ rotTranslate k v P ↔ ∃ u ∈ P, rotK k u + v = w := by
  simp only [rotTranslate_def, Finset.mem_map, Equiv.toEmbedding_apply, translateEquiv_apply]
  exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ ⟨u, hu, h⟩, fun ⟨u, hu, h⟩ ↦ ⟨rotK k u, ⟨u, hu, rfl⟩, h⟩⟩

@[simp, grind =] lemma card_rotTranslate (k : Fin 4) (v : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    (rotTranslate k v P).card = P.card := by simp [rotTranslate_def]
@[simp, grind =] lemma rotTranslate_empty (k : Fin 4) (v : ℤ × ℤ) :
    rotTranslate k v ∅ = ∅ := by simp [rotTranslate_def]

@[simp, grind =] lemma rotTranslate_zero_zero (P : Finset (ℤ × ℤ)) :
    rotTranslate 0 (0, 0) P = P := by
  ext w; simp only [mem_rotTranslate, rotK_zero]
  refine ⟨fun ⟨u, hu, h⟩ ↦ ?_, fun hw ↦ ⟨w, hw, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩⟩
  rwa [← show u = w from Prod.ext (by have := congrArg Prod.fst h; dsimp at this; omega)
    (by have := congrArg Prod.snd h; dsimp at this; omega)]

lemma rotTranslate_comp (k₁ k₂ : Fin 4) (v₁ v₂ : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    rotTranslate k₁ v₁ (rotTranslate k₂ v₂ P) =
      rotTranslate (k₁ + k₂) (rotK k₁ v₂ + v₁) P := by
  ext w; simp only [mem_rotTranslate]
  exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ ⟨u, hu, by rw [← h, rotK_add, rotK_map_add, add_assoc]⟩,
    fun ⟨u, hu, h⟩ ↦ ⟨rotK k₂ u + v₂, ⟨u, hu, rfl⟩, by
      rw [← h, rotK_add, rotK_map_add, add_assoc]⟩⟩

lemma isPolyomino_rotTranslate_iff (k : Fin 4) (v : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    IsPolyomino (rotTranslate k v P) ↔ IsPolyomino P := by
  rw [rotTranslate_def, translateEquiv_def, isPolyomino_map_iff, rotK_def, isPolyomino_map_iff]
lemma isNOmino_rotTranslate_iff (k : Fin 4) (v : ℤ × ℤ) (n : ℕ) (P : Finset (ℤ × ℤ)) :
    IsNOmino n (rotTranslate k v P) ↔ IsNOmino n P := by
  simp only [isNOmino_iff, isPolyomino_rotTranslate_iff, card_rotTranslate]

/-- One-sided rotational congruence on finite lattice configurations (rotations and translations,
without reflections). -/
def RotCongruent (P Q : Finset (ℤ × ℤ)) : Prop :=
  ∃ (k : Fin 4) (v : ℤ × ℤ), rotTranslate k v P = Q

lemma rotCongruent_iff {P Q : Finset (ℤ × ℤ)} :
    RotCongruent P Q ↔ ∃ (k : Fin 4) (v : ℤ × ℤ), rotTranslate k v P = Q := Iff.rfl
lemma rotCongruent_refl (P : Finset (ℤ × ℤ)) : RotCongruent P P :=
  ⟨0, (0, 0), rotTranslate_zero_zero P⟩

lemma rotCongruent_symm {P Q : Finset (ℤ × ℤ)} (h : RotCongruent P Q) : RotCongruent Q P := by
  rcases h with ⟨k, v, rfl⟩; refine ⟨-k, rotK (-k) (-v), ?_⟩
  rw [rotTranslate_comp, neg_add_cancel, ← rotK_map_add, add_neg_cancel]
  change rotTranslate 0 (rotK (-k) (0, 0)) P = P; rw [rotK_map_zero, rotTranslate_zero_zero]

lemma rotCongruent_trans {P Q R : Finset (ℤ × ℤ)} (h₁ : RotCongruent P Q)
    (h₂ : RotCongruent Q R) : RotCongruent P R := by
  rcases h₁ with ⟨k₁, v₁, rfl⟩; rcases h₂ with ⟨k₂, v₂, rfl⟩
  exact ⟨k₂ + k₁, rotK k₂ v₁ + v₂, (rotTranslate_comp k₂ k₁ v₂ v₁ P).symm⟩

/-- `RotCongruent` is an equivalence relation on finite lattice cell sets. -/
theorem rotCongruent_equivalence : Equivalence RotCongruent :=
  ⟨rotCongruent_refl, fun h ↦ rotCongruent_symm h, fun h₁ h₂ ↦ rotCongruent_trans h₁ h₂⟩

lemma RotCongruent.card_eq {P Q : Finset (ℤ × ℤ)} (h : RotCongruent P Q) : P.card = Q.card := by
  rcases h with ⟨k, v, rfl⟩; exact (card_rotTranslate k v P).symm
lemma RotCongruent.isPolyomino_iff {P Q : Finset (ℤ × ℤ)} (h : RotCongruent P Q) :
    IsPolyomino P ↔ IsPolyomino Q := by
  rcases h with ⟨k, v, rfl⟩; exact (isPolyomino_rotTranslate_iff k v P).symm
lemma RotCongruent.isNOmino_iff {P Q : Finset (ℤ × ℤ)} (h : RotCongruent P Q) (n : ℕ) :
    IsNOmino n P ↔ IsNOmino n Q := by
  rcases h with ⟨k, v, rfl⟩; exact (isNOmino_rotTranslate_iff k v n P).symm

/-- Canonical translation normalization shifting nonempty $P$ so its minimum $x$- and
$y$-coordinates are both $0$, and mapping $\emptyset \mapsto \emptyset$. -/
def normalizePoly (P : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  if hP : P.Nonempty then
    P.map (translateEquiv (-((P.image Prod.fst).min' (hP.image Prod.fst)),
      -((P.image Prod.snd).min' (hP.image Prod.snd)))).toEmbedding
  else ∅

lemma normalizePoly_def (P : Finset (ℤ × ℤ)) :
    normalizePoly P = if hP : P.Nonempty then
      P.map (translateEquiv (-((P.image Prod.fst).min' (hP.image Prod.fst)),
        -((P.image Prod.snd).min' (hP.image Prod.snd)))).toEmbedding else ∅ := rfl

@[simp, grind =] lemma normalizePoly_empty : normalizePoly ∅ = ∅ := by simp [normalizePoly_def]
@[simp, grind =] lemma card_normalizePoly (P : Finset (ℤ × ℤ)) :
    (normalizePoly P).card = P.card := by
  by_cases hP : P.Nonempty
  · simp [normalizePoly_def, hP]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hP, normalizePoly_empty]
lemma normalizePoly_nonempty_iff (P : Finset (ℤ × ℤ)) :
    (normalizePoly P).Nonempty ↔ P.Nonempty := by
  by_cases hP : P.Nonempty <;> simp [normalizePoly_def, hP]

private lemma min'_image_translate (f : ℤ × ℤ → ℤ) (hf : ∀ u v : ℤ × ℤ, f (u + v) = f u + f v)
    (v : ℤ × ℤ) {P : Finset (ℤ × ℤ)} (hP : P.Nonempty) :
    (((P.map (translateEquiv v).toEmbedding).image f).min' (hP.map.image f)) =
      (P.image f).min' (hP.image f) + f v := by
  apply le_antisymm
  · obtain ⟨u, huP, huf⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hP.image f))
    exact Finset.min'_le _ _ (Finset.mem_image.mpr
      ⟨u + v, Finset.mem_map.mpr ⟨u, huP, rfl⟩, by rw [hf, huf]⟩)
  · refine Finset.le_min' _ _ _ fun z hz ↦ ?_
    obtain ⟨_, hmem, rfl⟩ := Finset.mem_image.mp hz; obtain ⟨u, huP, rfl⟩ := Finset.mem_map.mp hmem
    have hle := Finset.min'_le (P.image f) (f u) (Finset.mem_image_of_mem f huP)
    simp only [Equiv.toEmbedding_apply, translateEquiv_apply, hf]; omega

lemma normalizePoly_translate (v : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    normalizePoly (P.map (translateEquiv v).toEmbedding) = normalizePoly P := by
  by_cases hP : P.Nonempty
  · have hmx := min'_image_translate Prod.fst (fun _ _ ↦ rfl) v hP
    have hmy := min'_image_translate Prod.snd (fun _ _ ↦ rfl) v hP
    ext w
    simp only [normalizePoly_def, hP, hP.map, ↓reduceDIte, Finset.mem_map, Equiv.toEmbedding_apply,
      translateEquiv_apply, hmx, hmy]
    exact ⟨fun ⟨_, ⟨u, huP, rfl⟩, h⟩ ↦ ⟨u, huP, by
        rw [← h]; exact Prod.ext (by dsimp; omega) (by dsimp; omega)⟩,
      fun ⟨u, huP, h⟩ ↦ ⟨u + v, ⟨u, huP, rfl⟩, by
        rw [← h]; exact Prod.ext (by dsimp; omega) (by dsimp; omega)⟩⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hP]; simp

lemma normalizePoly_rotTranslate (k : Fin 4) (v : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    normalizePoly (rotTranslate k v P) = normalizePoly (P.map (rotK k).toEmbedding) := by
  rw [rotTranslate_def, normalizePoly_translate]

lemma rotCongruent_normalizePoly (P : Finset (ℤ × ℤ)) : RotCongruent P (normalizePoly P) := by
  by_cases hP : P.Nonempty
  · refine ⟨0, (-((P.image Prod.fst).min' (hP.image Prod.fst)),
        -((P.image Prod.snd).min' (hP.image Prod.snd))), ?_⟩
    ext w; simp only [normalizePoly_def, hP, ↓reduceDIte, mem_rotTranslate, rotK_zero,
      Finset.mem_map, Equiv.toEmbedding_apply, translateEquiv_apply]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hP, normalizePoly_empty]; exact rotCongruent_refl ∅

lemma normalizePoly_idempotent (P : Finset (ℤ × ℤ)) :
    normalizePoly (normalizePoly P) = normalizePoly P := by
  by_cases hP : P.Nonempty
  · have h1 : normalizePoly P = P.map (translateEquiv
        (-((P.image Prod.fst).min' (hP.image Prod.fst)),
         -((P.image Prod.snd).min' (hP.image Prod.snd)))).toEmbedding := by
      simp [normalizePoly_def, hP]
    rw [h1, normalizePoly_translate, ← h1]
  · simp [normalizePoly_def, hP]

lemma exists_translate_eq_of_normalizePoly_eq {P Q : Finset (ℤ × ℤ)}
    (h : normalizePoly P = normalizePoly Q) :
    ∃ v : ℤ × ℤ, P.map (translateEquiv v).toEmbedding = Q := by
  by_cases hP : P.Nonempty
  · have hQ := (normalizePoly_nonempty_iff Q).mp (h ▸ (normalizePoly_nonempty_iff P).mpr hP)
    let mxP := (P.image Prod.fst).min' (hP.image Prod.fst)
    let myP := (P.image Prod.snd).min' (hP.image Prod.snd)
    let mxQ := (Q.image Prod.fst).min' (hQ.image Prod.fst)
    let myQ := (Q.image Prod.snd).min' (hQ.image Prod.snd)
    refine ⟨(mxQ - mxP, myQ - myP), Finset.ext fun w ↦ ?_⟩
    have hw := Finset.ext_iff.mp h (w.1 - mxQ, w.2 - myQ)
    simp only [normalizePoly_def, hP, hQ, ↓reduceDIte, Finset.mem_map, Equiv.toEmbedding_apply,
      translateEquiv_apply] at hw ⊢
    constructor
    · rintro ⟨u, huP, huw⟩
      have h1 := congrArg Prod.fst huw; have h2 := congrArg Prod.snd huw; dsimp at h1 h2
      obtain ⟨q, hqQ, hqw⟩ := hw.mp ⟨u, huP, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
      have hq1 := congrArg Prod.fst hqw; have hq2 := congrArg Prod.snd hqw; dsimp at hq1 hq2
      rwa [← show q = w from Prod.ext (by omega) (by omega)]
    · intro hwQ
      obtain ⟨p, hpP, hpw⟩ := hw.mpr ⟨w, hwQ, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
      have hp1 := congrArg Prod.fst hpw; have hp2 := congrArg Prod.snd hpw; dsimp at hp1 hp2
      exact ⟨p, hpP, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
  · have hP0 := Finset.not_nonempty_iff_eq_empty.mp hP
    have hQ0 : Q = ∅ := by
      by_contra hne
      have := (normalizePoly_nonempty_iff Q).mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      rw [← h, hP0, normalizePoly_empty] at this; exact Finset.not_nonempty_empty this
    subst hP0; subst hQ0; exact ⟨(0, 0), by simp⟩

/-- The finite set of all distinct normalized rotational orientations of $P \subseteq \mathbb{Z}
\times \mathbb{Z}$ under $\{0^\circ, 90^\circ, 180^\circ, 270^\circ\}$. -/
def rotOrientations (P : Finset (ℤ × ℤ)) : Finset (Finset (ℤ × ℤ)) :=
  Finset.univ.image fun k : Fin 4 ↦ normalizePoly (P.map (rotK k).toEmbedding)
lemma rotOrientations_def (P : Finset (ℤ × ℤ)) :
    rotOrientations P =
      Finset.univ.image fun k : Fin 4 ↦ normalizePoly (P.map (rotK k).toEmbedding) := rfl
@[simp, grind =] lemma mem_rotOrientations {P Q : Finset (ℤ × ℤ)} :
    Q ∈ rotOrientations P ↔ ∃ k : Fin 4, normalizePoly (P.map (rotK k).toEmbedding) = Q := by
  simp [rotOrientations_def]

/-- Two finite lattice cell sets $P, Q \subseteq \mathbb{Z} \times \mathbb{Z}$ are rotationally
congruent if and only if `normalizePoly Q ∈ rotOrientations P`. -/
theorem rotCongruent_iff_mem_rotOrientations {P Q : Finset (ℤ × ℤ)} :
    RotCongruent P Q ↔ normalizePoly Q ∈ rotOrientations P := by
  rw [rotCongruent_iff, mem_rotOrientations]
  exact ⟨fun ⟨k, v, h⟩ ↦ ⟨k, h ▸ (normalizePoly_rotTranslate k v P).symm⟩,
    fun ⟨k, hk⟩ ↦ let ⟨v, hv⟩ := exists_translate_eq_of_normalizePoly_eq hk; ⟨k, v, hv⟩⟩

/-- Decidability of rotational congruence `RotCongruent`. -/
instance instDecidableRelRotCongruent : DecidableRel RotCongruent :=
  fun P Q ↦ decidable_of_iff (normalizePoly Q ∈ rotOrientations P)
    rotCongruent_iff_mem_rotOrientations.symm

lemma card_rotOrientations_le_four (P : Finset (ℤ × ℤ)) : (rotOrientations P).card ≤ 4 := by
  rw [rotOrientations_def]; exact Finset.card_image_le.trans (by simp)

/-- Coordinate transposition $(x, y) \mapsto (y, x)$ on finite lattice configurations. -/
def transposePoly (P : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := P.map gridSwapIso.toEquiv.toEmbedding
lemma transposePoly_def (P : Finset (ℤ × ℤ)) :
    transposePoly P = P.map gridSwapIso.toEquiv.toEmbedding := rfl

@[simp, grind =] lemma mem_transposePoly {P : Finset (ℤ × ℤ)} {w : ℤ × ℤ} :
    w ∈ transposePoly P ↔ w.swap ∈ P := by
  simp only [transposePoly_def, Finset.mem_map, Equiv.toEmbedding_apply,
    RelIso.coe_fn_toEquiv, gridSwapIso_apply]
  exact ⟨fun ⟨u, hu, huw⟩ ↦ by rwa [← huw, Prod.swap_swap], fun hw ↦ ⟨w.swap, hw, Prod.swap_swap w⟩⟩

@[simp, grind =] lemma transposePoly_transposePoly (P : Finset (ℤ × ℤ)) :
    transposePoly (transposePoly P) = P := by ext w; simp
@[simp, grind =] lemma card_transposePoly (P : Finset (ℤ × ℤ)) :
    (transposePoly P).card = P.card := by simp [transposePoly_def]

private lemma rotK_swap (k : Fin 4) (u : ℤ × ℤ) : rotK (-k) u.swap = (rotK k u).swap := by
  fin_cases k
  · simp
  · change rotK 3 u.swap = (rotK 1 u).swap; simp
  · change rotK 2 u.swap = (rotK 2 u).swap; simp
  · change rotK 1 u.swap = (rotK 3 u).swap; simp

lemma transposePoly_rotTranslate (k : Fin 4) (v : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    transposePoly (rotTranslate k v P) = rotTranslate (-k) v.swap (transposePoly P) := by
  ext w; simp only [mem_transposePoly, mem_rotTranslate]
  constructor
  · rintro ⟨u, hu, huv⟩
    exact ⟨u.swap, by simpa using hu, by rw [rotK_swap, ← Prod.swap_add, huv, Prod.swap_swap]⟩
  · rintro ⟨u, hu, huv⟩
    refine ⟨u.swap, hu, ?_⟩
    have h1 := congrArg Prod.swap huv; rw [Prod.swap_add, Prod.swap_swap] at h1
    have h2 := congrArg Prod.swap (rotK_swap k u.swap); simp only [Prod.swap_swap] at h2
    rwa [h2] at h1

lemma rotCongruent_transposePoly_iff {P Q : Finset (ℤ × ℤ)} :
    RotCongruent (transposePoly P) (transposePoly Q) ↔ RotCongruent P Q :=
  ⟨fun ⟨k, v, h⟩ ↦ ⟨-k, v.swap, by
      have h' := congrArg transposePoly h
      rwa [transposePoly_transposePoly, transposePoly_rotTranslate, transposePoly_transposePoly]
        at h'⟩,
    fun ⟨k, v, h⟩ ↦ h ▸ ⟨-k, v.swap, (transposePoly_rotTranslate k v P).symm⟩⟩

/-- Horizontal reflection $(x, y) \mapsto (l - 1 - x, y)$ across a width-$l$ chessboard. -/
def reflectXRectEquiv (l : ℕ) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun u := ((l : ℤ) - 1 - u.1, u.2)
  invFun u := ((l : ℤ) - 1 - u.1, u.2)
  left_inv u := Prod.ext (by dsimp; omega) rfl
  right_inv u := Prod.ext (by dsimp; omega) rfl

@[simp, grind =] lemma reflectXRectEquiv_apply (l : ℕ) (u : ℤ × ℤ) :
    reflectXRectEquiv l u = ((l : ℤ) - 1 - u.1, u.2) := rfl

/-- Horizontal reflection of a finite lattice cell set across a width-$l$ chessboard. -/
def reflectXRect (l : ℕ) (P : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  P.map (reflectXRectEquiv l).toEmbedding
lemma reflectXRect_def (l : ℕ) (P : Finset (ℤ × ℤ)) :
    reflectXRect l P = P.map (reflectXRectEquiv l).toEmbedding := rfl

@[simp, grind =] lemma mem_reflectXRect {l : ℕ} {P : Finset (ℤ × ℤ)} {w : ℤ × ℤ} :
    w ∈ reflectXRect l P ↔ ((l : ℤ) - 1 - w.1, w.2) ∈ P := by
  simp only [reflectXRect_def, Finset.mem_map, Equiv.toEmbedding_apply, reflectXRectEquiv_apply]
  exact ⟨fun ⟨u, hu, huw⟩ ↦ by
      obtain ⟨h1, h2⟩ := Prod.mk.inj huw
      rwa [show ((l : ℤ) - 1 - w.1, w.2) = u from Prod.ext (by omega) h2.symm],
    fun hw ↦ ⟨((l : ℤ) - 1 - w.1, w.2), hw, Prod.ext (by dsimp; omega) rfl⟩⟩

@[simp, grind =] lemma reflectXRect_reflectXRect (l : ℕ) (P : Finset (ℤ × ℤ)) :
    reflectXRect l (reflectXRect l P) = P := by
  ext w; simp only [mem_reflectXRect]
  rw [show ((l : ℤ) - 1 - ((l : ℤ) - 1 - w.1), w.2) = w from Prod.ext (by omega) rfl]

/-- The $l \times h$ rectangular chessboard $\{0, \ldots, l - 1\} \times \{0, \ldots, h - 1\}$. -/
def rectCellsZ2 (l h : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico (0 : ℤ) (l : ℤ) ×ˢ Finset.Ico (0 : ℤ) (h : ℤ)
lemma rectCellsZ2_def (l h : ℕ) :
    rectCellsZ2 l h = Finset.Ico (0 : ℤ) (l : ℤ) ×ˢ Finset.Ico (0 : ℤ) (h : ℤ) := rfl
@[simp, grind =] lemma mem_rectCellsZ2 {l h : ℕ} {u : ℤ × ℤ} :
    u ∈ rectCellsZ2 l h ↔ 0 ≤ u.1 ∧ u.1 < l ∧ 0 ≤ u.2 ∧ u.2 < h := by
  simp only [rectCellsZ2_def, Finset.mem_product, Finset.mem_Ico, and_assoc]
@[simp, grind =] lemma card_rectCellsZ2 (l h : ℕ) : (rectCellsZ2 l h).card = l * h := by
  simp [rectCellsZ2_def]
@[simp, grind =] lemma transposePoly_rectCellsZ2 (l h : ℕ) :
    transposePoly (rectCellsZ2 l h) = rectCellsZ2 h l := by
  ext ⟨x, y⟩; simp [mem_transposePoly, mem_rectCellsZ2]; tauto
@[simp, grind =] lemma reflectXRect_rectCellsZ2 (l h : ℕ) :
    reflectXRect l (rectCellsZ2 l h) = rectCellsZ2 l h := by
  ext ⟨x, y⟩; simp only [mem_reflectXRect, mem_rectCellsZ2]; omega

end LatticeIsometries

/-! ### Computable list-based normalization bridge -/

section ComputableNorm

/-- Computable `k`-fold 90-degree counterclockwise rotation of a lattice cell `u : ℤ × ℤ`. -/
def rotKList (k : Fin 4) (u : ℤ × ℤ) : ℤ × ℤ :=
  match k.val with | 0 => u | 1 => (-u.2, u.1) | 2 => (-u.1, -u.2) | _ => (u.2, -u.1)
lemma rotKList_eq_rotK (k : Fin 4) (u : ℤ × ℤ) : rotKList k u = rotK k u := by
  fin_cases k <;> rfl

/-- Boolean lexicographic strict order on planar lattice coordinates `ℤ × ℤ`. -/
def lexLt (a b : ℤ × ℤ) : Bool := decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))

@[simp] lemma lexLt_iff {a b : ℤ × ℤ} :
    lexLt a b = true ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2) := by
  simp [lexLt]

/-- Insert `x : ℤ × ℤ` into a lexicographically sorted duplicate-free list. -/
def insertSorted (x : ℤ × ℤ) : List (ℤ × ℤ) → List (ℤ × ℤ)
  | [] => [x]
  | y :: ys =>
    if x = y then y :: ys else if lexLt x y then x :: y :: ys else y :: insertSorted x ys

/-- Sort and deduplicate a list of planar lattice coordinates lexicographically. -/
def sortDedup : List (ℤ × ℤ) → List (ℤ × ℤ)
  | [] => []
  | x :: xs => insertSorted x (sortDedup xs)

private lemma mem_insertSorted {x z : ℤ × ℤ} {L : List (ℤ × ℤ)} :
    z ∈ insertSorted x L ↔ z = x ∨ z ∈ L := by
  induction L with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    simp only [insertSorted]; split_ifs with hxy hlt
    · subst hxy; simp
    · simp
    · simp only [List.mem_cons, ih]; tauto

private lemma mem_sortDedup {z : ℤ × ℤ} {L : List (ℤ × ℤ)} : z ∈ sortDedup L ↔ z ∈ L := by
  induction L with | nil => simp [sortDedup] | cons _ _ ih => simp [sortDedup, mem_insertSorted, ih]

private lemma pairwise_insertSorted {x : ℤ × ℤ} {L : List (ℤ × ℤ)}
    (hL : L.Pairwise fun a b ↦ lexLt a b = true) :
    (insertSorted x L).Pairwise fun a b ↦ lexLt a b = true := by
  induction L with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hL; simp only [insertSorted]; split_ifs with hxy hlt
    · exact List.pairwise_cons.mpr ⟨hy, hys⟩
    · refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, List.pairwise_cons.mpr ⟨hy, hys⟩⟩
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact hlt
      · have hyz := hy z hzs; simp only [lexLt, decide_eq_true_eq] at hlt hyz ⊢; omega
    · refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ih hys⟩
      rcases mem_insertSorted.mp hz with hzx | hzs
      · subst hzx; simp only [lexLt, decide_eq_true_eq] at hlt ⊢
        have hne : z.1 ≠ y.1 ∨ z.2 ≠ y.2 := by
          by_contra hall; push Not at hall; exact hxy (Prod.ext hall.1 hall.2)
        omega
      · exact hy z hzs

private lemma pairwise_sortDedup (L : List (ℤ × ℤ)) :
    (sortDedup L).Pairwise fun a b ↦ lexLt a b = true := by
  induction L with | nil => simp [sortDedup] | cons _ _ ih => exact pairwise_insertSorted ih

/-- Computable normalization of a coordinate list to lexicographically sorted `(0, 0)`-shifted
form. -/
def normList : List (ℤ × ℤ) → List (ℤ × ℤ)
  | [] => []
  | u :: rest =>
    let mx := rest.foldl (fun a p ↦ min a p.1) u.1
    let my := rest.foldl (fun a p ↦ min a p.2) u.2
    sortDedup ((u :: rest).map fun p ↦ (p.1 - mx, p.2 - my))

private lemma foldl_min_le {α : Type*} (f : α → ℤ) (l : List α) (a : ℤ) :
    l.foldl (fun acc x ↦ min acc (f x)) a ≤ a ∧
      ∀ x ∈ l, l.foldl (fun acc y ↦ min acc (f y)) a ≤ f x := by
  induction l generalizing a with
  | nil => exact ⟨le_rfl, fun _ hx ↦ by cases hx⟩
  | cons y ys ih =>
    obtain ⟨h1, h2⟩ := ih (min a (f y)); simp only [List.foldl_cons]
    exact ⟨h1.trans (min_le_left _ _), fun x hx ↦ (List.mem_cons.mp hx).elim
      (fun h ↦ h ▸ h1.trans (min_le_right _ _)) (h2 x)⟩

private lemma foldl_min_attained {α : Type*} (f : α → ℤ) (l : List α) (a : ℤ) :
    (∃ p ∈ l, f p = l.foldl (fun acc q ↦ min acc (f q)) a) ∨
      l.foldl (fun acc q ↦ min acc (f q)) a = a := by
  induction l generalizing a with
  | nil => exact Or.inr rfl
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases ih (min a (f y)) with ⟨p, hp, hpeq⟩ | heq
    · exact Or.inl ⟨p, List.mem_cons_of_mem _ hp, hpeq⟩
    · exact (min_choice a (f y)).elim (fun hm ↦ Or.inr (heq.trans hm))
        (fun hm ↦ Or.inl ⟨y, List.mem_cons_self, (heq.trans hm).symm⟩)

private lemma min'_image_eq_foldl (f : ℤ × ℤ → ℤ) (u : ℤ × ℤ) (rest : List (ℤ × ℤ))
    (hne : (u :: rest).toFinset.Nonempty) :
    ((u :: rest).toFinset.image f).min' (hne.image f) =
      rest.foldl (fun a p ↦ min a (f p)) (f u) := by
  apply le_antisymm
  · rcases foldl_min_attained f rest (f u) with ⟨p, hp, hpeq⟩ | heq
    · exact Finset.min'_le _ _ (Finset.mem_image.mpr
        ⟨p, List.mem_toFinset.mpr (List.mem_cons_of_mem _ hp), hpeq⟩)
    · exact Finset.min'_le _ _ (Finset.mem_image.mpr
        ⟨u, List.mem_toFinset.mpr List.mem_cons_self, heq.symm⟩)
  · refine Finset.le_min' _ _ _ fun x hx ↦ ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact (List.mem_cons.mp (List.mem_toFinset.mp hp)).elim
      (fun h ↦ h ▸ (foldl_min_le f rest (f p)).1) ((foldl_min_le f rest (f u)).2 p)

lemma toFinset_normList (L : List (ℤ × ℤ)) :
    (normList L).toFinset = normalizePoly L.toFinset := by
  cases L with
  | nil => simp [normList]
  | cons u rest =>
    have hne : (u :: rest).toFinset.Nonempty := ⟨u, List.mem_toFinset.mpr List.mem_cons_self⟩
    ext w
    simp only [normList, List.mem_toFinset, mem_sortDedup, List.mem_map, normalizePoly_def, hne,
      ↓reduceDIte, Finset.mem_map, Equiv.toEmbedding_apply, translateEquiv_apply,
      min'_image_eq_foldl Prod.fst u rest hne, min'_image_eq_foldl Prod.snd u rest hne]
    exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨p, hp, by
        rw [← h]; exact Prod.ext (by dsimp; omega) (by dsimp; omega)⟩,
      fun ⟨p, hp, h⟩ ↦ ⟨p, hp, by
        rw [← h]; exact Prod.ext (by dsimp; omega) (by dsimp; omega)⟩⟩

/-- Fast duplicate-removal on lists preserving membership. -/
def dedupFast {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => let r := dedupFast xs; if x ∈ r then r else x :: r

@[simp] lemma mem_dedupFast {α : Type*} [DecidableEq α] {x : α} {L : List α} :
    x ∈ dedupFast L ↔ x ∈ L := by
  induction L with
  | nil => simp [dedupFast]
  | cons y ys ih =>
    simp only [dedupFast]; split_ifs with hy
    · exact ⟨fun hx ↦ List.mem_cons_of_mem _ (ih.mp hx),
        fun hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hy) ih.mpr⟩
    · simp [ih]

lemma nodup_dedupFast {α : Type*} [DecidableEq α] (L : List α) : (dedupFast L).Nodup := by
  induction L with
  | nil => simp [dedupFast]
  | cons y ys ih =>
    simp only [dedupFast]; split_ifs with hy <;> [exact ih; exact List.nodup_cons.mpr ⟨hy, ih⟩]

/-- Computable list of normalized rotational orientations of `L`. -/
def normOrientList (L : List (ℤ × ℤ)) : List (List (ℤ × ℤ)) :=
  dedupFast (([0, 1, 2, 3] : List (Fin 4)).map fun k ↦ normList (L.map (rotKList k)))

/-- Membership characterization for `normOrientList`. -/
lemma mem_normOrientList {L X : List (ℤ × ℤ)} :
    X ∈ normOrientList L ↔ ∃ k : Fin 4, normList (L.map (rotKList k)) = X := by
  simp only [normOrientList, mem_dedupFast, List.mem_map]
  exact ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, by fin_cases k <;> simp, hk⟩⟩

lemma normList_injective_toFinset {A B : List (ℤ × ℤ)}
    (h : (normList A).toFinset = (normList B).toFinset) : normList A = normList B := by
  have hpw : ∀ L, (normList L).Pairwise fun a b ↦ lexLt a b = true := fun L ↦ by
    cases L with | nil => simp [normList] | cons _ _ => exact pairwise_sortDedup _
  have hirr : ∀ a b, lexLt a b = true → lexLt b a = true → False := fun a b h1 h2 ↦ by
    simp only [lexLt, decide_eq_true_eq] at h1 h2; omega
  have huniq : ∀ {L₁ L₂ : List (ℤ × ℤ)},
      (L₁.Pairwise fun a b ↦ lexLt a b = true) → (L₂.Pairwise fun a b ↦ lexLt a b = true) →
      (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂ := by
    intro L₁; induction L₁ with
    | nil =>
      intro L₂ _ _ hiff; cases L₂ with
      | nil => rfl
      | cons b _ => exact False.elim (List.not_mem_nil ((hiff b).mpr List.mem_cons_self))
    | cons a as ih =>
      intro L₂ h1 h2 hiff; cases L₂ with
      | nil => exact False.elim (List.not_mem_nil ((hiff a).mp List.mem_cons_self))
      | cons b bs =>
        obtain ⟨ha, has⟩ := List.pairwise_cons.mp h1; obtain ⟨hb, hbs⟩ := List.pairwise_cons.mp h2
        have hab : a = b := by
          rcases List.mem_cons.mp ((hiff a).mp List.mem_cons_self) with rfl | h_bs
          · rfl
          · rcases List.mem_cons.mp ((hiff b).mpr List.mem_cons_self) with rfl | h_as
            · rfl
            · exact False.elim (hirr a b (ha b h_as) (hb a h_bs))
        subst hab; congr 1; refine ih has hbs fun x ↦ ?_
        by_cases hx : x = a
        · subst hx
          exact ⟨fun hm ↦ False.elim (hirr x x (ha x hm) (ha x hm)),
            fun hm ↦ False.elim (hirr x x (hb x hm) (hb x hm))⟩
        · have := hiff x; simp only [List.mem_cons, hx, false_or] at this; exact this
  exact huniq (hpw A) (hpw B) fun x ↦ by simpa [List.mem_toFinset] using Finset.ext_iff.mp h x

private lemma toFinset_map_rotKList (k : Fin 4) (L : List (ℤ × ℤ)) :
    (L.map (rotKList k)).toFinset = L.toFinset.map (rotK k).toEmbedding := by
  ext u; simp only [List.mem_toFinset, List.mem_map, Finset.mem_map, Equiv.toEmbedding_apply,
    rotKList_eq_rotK]

lemma toFinset_normOrientList (L : List (ℤ × ℤ)) :
    (normOrientList L).toFinset.image List.toFinset = rotOrientations L.toFinset := by
  ext Q
  simp only [Finset.mem_image, List.mem_toFinset, mem_normOrientList, mem_rotOrientations]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, by rw [toFinset_normList, toFinset_map_rotKList]⟩
  · rintro ⟨k, hk⟩
    exact ⟨normList (L.map (rotKList k)), ⟨k, rfl⟩,
      by rw [toFinset_normList, toFinset_map_rotKList, hk]⟩

lemma card_rotOrientations_eq_length_normOrientList (L : List (ℤ × ℤ)) :
    (rotOrientations L.toFinset).card = (normOrientList L).length := by
  rw [← toFinset_normOrientList L, Finset.card_image_of_injOn]
  · exact List.toFinset_card_of_nodup (nodup_dedupFast _)
  · intro A hA B hB hEq
    simp only [Finset.mem_coe, List.mem_toFinset, mem_normOrientList] at hA hB
    rcases hA with ⟨k₁, rfl⟩; rcases hB with ⟨k₂, rfl⟩
    exact normList_injective_toFinset hEq

lemma rotCongruent_toFinset_iff_normList (A B : List (ℤ × ℤ)) :
    RotCongruent A.toFinset B.toFinset ↔ normList B ∈ normOrientList A := by
  rw [rotCongruent_iff_mem_rotOrientations, ← toFinset_normOrientList A]
  simp only [Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨X, hX, hXeq⟩
    obtain ⟨k, rfl⟩ := mem_normOrientList.mp hX
    have hnorm : normList B = normList (A.map (rotKList k)) :=
      normList_injective_toFinset (by rw [toFinset_normList, ← hXeq])
    exact mem_normOrientList.mpr ⟨k, hnorm.symm⟩
  · intro hB; exact ⟨normList B, hB, toFinset_normList B⟩

lemma not_rotCongruent_of_not_mem_normOrientList {A B : List (ℤ × ℤ)}
    (h : normList B ∉ normOrientList A) : ¬ RotCongruent A.toFinset B.toFinset := by
  rwa [rotCongruent_toFinset_iff_normList]

end ComputableNorm

/-! ### Polyomino tilings on finite regions -/

section PolyominoTilings

/-- A finite partition `π : Finpartition R` of $R \subseteq \mathbb{Z} \times \mathbb{Z}$ is a
polyomino tiling by $M$ if every part of `π` is rotationally congruent to some $Q \in M$. -/
def IsPolyominoTiling (M : Set (Finset (ℤ × ℤ))) (R : Finset (ℤ × ℤ))
    (π : Finpartition R) : Prop :=
  ∀ P ∈ π.parts, ∃ Q ∈ M, RotCongruent Q P

@[simp, grind =] lemma isPolyominoTiling_iff {M : Set (Finset (ℤ × ℤ))} {R : Finset (ℤ × ℤ)}
    {π : Finpartition R} :
    IsPolyominoTiling M R π ↔ ∀ P ∈ π.parts, ∃ Q ∈ M, RotCongruent Q P := Iff.rfl

/-- The type of all polyomino tilings of $R \subseteq \mathbb{Z} \times \mathbb{Z}$ by $M$. -/
def PolyominoTiling (M : Set (Finset (ℤ × ℤ))) (R : Finset (ℤ × ℤ)) : Type :=
  { π : Finpartition R // IsPolyominoTiling M R π }
lemma polyominoTiling_def (M : Set (Finset (ℤ × ℤ))) (R : Finset (ℤ × ℤ)) :
    PolyominoTiling M R = { π : Finpartition R // IsPolyominoTiling M R π } := rfl

/-- Canonical `Fintype` instance on `PolyominoTiling M R`. -/
noncomputable instance instFintypePolyominoTiling (M : Set (Finset (ℤ × ℤ)))
    (R : Finset (ℤ × ℤ)) : Fintype (PolyominoTiling M R) := by
  classical
  exact inferInstanceAs (Fintype { π : Finpartition R // IsPolyominoTiling M R π })

/-- The exact number of polyomino tilings of $R$ by tile set $M$. -/
noncomputable def polyominoTilingCount (M : Set (Finset (ℤ × ℤ))) (R : Finset (ℤ × ℤ)) : ℕ :=
  Fintype.card (PolyominoTiling M R)
lemma polyominoTilingCount_def (M : Set (Finset (ℤ × ℤ))) (R : Finset (ℤ × ℤ)) :
    polyominoTilingCount M R = Fintype.card (PolyominoTiling M R) := rfl

/-- Enlarging the allowed tile set $M_1 \subseteq M_2$ cannot decrease the tiling count. -/
theorem polyominoTilingCount_mono {M₁ M₂ : Set (Finset (ℤ × ℤ))} (hM : M₁ ⊆ M₂)
    (R : Finset (ℤ × ℤ)) :
    polyominoTilingCount M₁ R ≤ polyominoTilingCount M₂ R := by
  let f : PolyominoTiling M₁ R → PolyominoTiling M₂ R :=
    fun t ↦ ⟨t.1, fun P hP ↦ let ⟨Q, hQ, hc⟩ := t.2 P hP; ⟨Q, hM hQ, hc⟩⟩
  exact Fintype.card_le_of_injective f fun t₁ t₂ h ↦ Subtype.ext (congrArg (fun x ↦ x.1) h)

/-- Order isomorphism on `Finset (ℤ × ℤ)` induced by `transposePoly`. -/
def transposeFinsetOrderIso : Finset (ℤ × ℤ) ≃o Finset (ℤ × ℤ) where
  toFun := transposePoly
  invFun := transposePoly
  left_inv := transposePoly_transposePoly
  right_inv := transposePoly_transposePoly
  map_rel_iff' {A B} :=
    ⟨fun h u hu ↦ by simpa using h (show u.swap ∈ transposePoly A by simpa using hu),
     fun h u hu ↦ mem_transposePoly.mpr (h (mem_transposePoly.mp hu))⟩

@[simp, grind =] lemma transposeFinsetOrderIso_apply (P : Finset (ℤ × ℤ)) :
    transposeFinsetOrderIso P = transposePoly P := rfl
@[simp, grind =] lemma transposeFinsetOrderIso_symm_apply (P : Finset (ℤ × ℤ)) :
    transposeFinsetOrderIso.symm P = transposePoly P := rfl

private lemma mem_parts_transpose_copy {l h : ℕ} (π : Finpartition (rectCellsZ2 l h))
    {P : Finset (ℤ × ℤ)} :
    P ∈ ((π.map transposeFinsetOrderIso).copy
      (transposeFinsetOrderIso_apply _ ▸ transposePoly_rectCellsZ2 l h)).parts ↔
      ∃ P₀ ∈ π.parts, transposePoly P₀ = P := by
  rw [Finpartition.copy_parts, Finpartition.parts_map, Finset.mem_map]; rfl

/-- Transposition bijection between polyomino tilings of `rectCellsZ2 l h` by $M$ and polyomino
tilings of `rectCellsZ2 h l` by `transposePoly '' M`. -/
def polyominoTilingEquivTranspose (M : Set (Finset (ℤ × ℤ))) (l h : ℕ) :
    PolyominoTiling M (rectCellsZ2 l h) ≃
      PolyominoTiling (transposePoly '' M) (rectCellsZ2 h l) where
  toFun t :=
    ⟨(t.1.map transposeFinsetOrderIso).copy
      (transposeFinsetOrderIso_apply _ ▸ transposePoly_rectCellsZ2 l h), fun P hP ↦ by
      obtain ⟨P₀, hP₀, rfl⟩ := (mem_parts_transpose_copy t.1).mp hP
      obtain ⟨Q, hQM, hQP₀⟩ := t.2 P₀ hP₀
      exact ⟨transposePoly Q, ⟨Q, hQM, rfl⟩, rotCongruent_transposePoly_iff.mpr hQP₀⟩⟩
  invFun t :=
    ⟨(t.1.map transposeFinsetOrderIso).copy
      (transposeFinsetOrderIso_apply _ ▸ transposePoly_rectCellsZ2 h l), fun P hP ↦ by
      obtain ⟨P₀, hP₀, rfl⟩ := (mem_parts_transpose_copy t.1).mp hP
      obtain ⟨_, ⟨Q, hQM, rfl⟩, hQP₀⟩ := t.2 P₀ hP₀
      exact ⟨Q, hQM, rotCongruent_transposePoly_iff.mp (by simpa using hQP₀)⟩⟩
  left_inv t := Subtype.ext (Finpartition.ext (Finset.ext fun P ↦ by
    rw [mem_parts_transpose_copy]
    exact ⟨fun ⟨P₁, hP₁, hEq⟩ ↦ by
        obtain ⟨P₀, hP₀, rfl⟩ := (mem_parts_transpose_copy t.1).mp hP₁; simpa [← hEq] using hP₀,
      fun hP ↦ ⟨transposePoly P, (mem_parts_transpose_copy t.1).mpr ⟨P, hP, rfl⟩,
        transposePoly_transposePoly P⟩⟩))
  right_inv t := Subtype.ext (Finpartition.ext (Finset.ext fun P ↦ by
    rw [mem_parts_transpose_copy]
    exact ⟨fun ⟨P₁, hP₁, hEq⟩ ↦ by
        obtain ⟨P₀, hP₀, rfl⟩ := (mem_parts_transpose_copy t.1).mp hP₁; simpa [← hEq] using hP₀,
      fun hP ↦ ⟨transposePoly P, (mem_parts_transpose_copy t.1).mpr ⟨P, hP, rfl⟩,
        transposePoly_transposePoly P⟩⟩))

/-- Transposition invariance of rectangular tiling counts. -/
theorem polyominoTilingCount_transpose (M : Set (Finset (ℤ × ℤ))) (l h : ℕ) :
    polyominoTilingCount M (rectCellsZ2 l h) =
      polyominoTilingCount (transposePoly '' M) (rectCellsZ2 h l) :=
  Fintype.card_congr (polyominoTilingEquivTranspose M l h)

/-- **Area-divisibility obstruction**: if every tile in $M$ has cardinality divisible by $d$ and
$R$ admits a polyomino tiling by $M$, then $d \mid |R|$. -/
theorem dvd_card_of_nonempty_polyominoTiling {M : Set (Finset (ℤ × ℤ))} {R : Finset (ℤ × ℤ)}
    {d : ℕ} (hd : ∀ Q ∈ M, d ∣ Q.card) (hne : Nonempty (PolyominoTiling M R)) :
    d ∣ R.card := by
  obtain ⟨⟨π, hπ⟩⟩ := hne; rw [← π.sum_card_parts]
  exact Finset.dvd_sum fun P hP ↦ let ⟨Q, hQM, hQP⟩ := hπ P hP; hQP.card_eq ▸ hd Q hQM

/-- If every tile in $M$ has cardinality divisible by $d$ and $d \nmid |R|$, then there are zero
polyomino tilings of $R$ by $M$. -/
theorem polyominoTilingCount_eq_zero_of_not_dvd {M : Set (Finset (ℤ × ℤ))} {R : Finset (ℤ × ℤ)}
    {d : ℕ} (hd : ∀ Q ∈ M, d ∣ Q.card) (hndvd : ¬ d ∣ R.card) :
    polyominoTilingCount M R = 0 := by
  rw [polyominoTilingCount_def, Fintype.card_eq_zero_iff]
  exact ⟨fun t ↦ hndvd (dvd_card_of_nonempty_polyominoTiling hd ⟨t⟩)⟩

private lemma polyominoTilingCount_eq_card_finset {M : Set (Finset (ℤ × ℤ))} {R : Finset (ℤ × ℤ)}
    (S : Finset (Finset (Finset (ℤ × ℤ))))
    (hS : ∀ parts : Finset (Finset (ℤ × ℤ)),
      parts ∈ S ↔ ∃ t : PolyominoTiling M R, t.1.parts = parts) :
    polyominoTilingCount M R = S.card := by
  classical
  let f : PolyominoTiling M R → S := fun t ↦ ⟨t.1.parts, (hS t.1.parts).mpr ⟨t, rfl⟩⟩
  have hbij : Function.Bijective f :=
    ⟨fun t₁ t₂ h ↦ Subtype.ext (Finpartition.ext (congrArg Subtype.val h)),
     fun s ↦ let ⟨t, ht⟩ := (hS s.1).mp s.2; ⟨t, Subtype.ext ht⟩⟩
  rw [polyominoTilingCount_def, ← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.ofBijective f hbij)

end PolyominoTilings

/-! ### I-shaped polyominoes and the five small polyominoes -/

section SmallPolyominoes

/-- The vertical $1 \times n$ I-shaped polyomino $\{(0, 0), (0, 1), \ldots, (0, n - 1)\}$. -/
def iOmino (n : ℕ) : Finset (ℤ × ℤ) := (Finset.range n).image fun i : ℕ ↦ ((0 : ℤ), (i : ℤ))
lemma iOmino_def (n : ℕ) : iOmino n = (Finset.range n).image fun i : ℕ ↦ ((0 : ℤ), (i : ℤ)) := rfl

@[simp, grind =] lemma mem_iOmino {n : ℕ} {u : ℤ × ℤ} :
    u ∈ iOmino n ↔ u.1 = 0 ∧ 0 ≤ u.2 ∧ u.2 < n := by
  simp only [iOmino_def, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨i, hi, h⟩ ↦ h ▸ ⟨rfl, Int.natCast_nonneg i, Int.ofNat_lt.mpr hi⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨u.2.toNat, by omega, Prod.ext h1.symm (by omega)⟩⟩

@[simp, grind =] lemma card_iOmino (n : ℕ) : (iOmino n).card = n := by
  rw [iOmino_def, Finset.card_image_of_injective _ fun a b h ↦ Int.ofNat.inj (congrArg Prod.snd h),
    Finset.card_range]

/-- Every `iOmino n` with $n \ge 1$ is an $n$-omino. -/
theorem isNOmino_iOmino {n : ℕ} (hn : 1 ≤ n) : IsNOmino n (iOmino n) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · rw [show iOmino 1 = {(0, 0)} by ext ⟨x, y⟩; simp [mem_iOmino]; omega]
      exact isNOmino_singleton (0, 0)
    · have hprev := ih (Nat.one_le_iff_ne_zero.mpr hk)
      rw [isNOmino_iff, card_iOmino, show iOmino (k + 1) = insert (0, (k : ℤ)) (iOmino k) by
        ext ⟨x, y⟩; simp only [mem_iOmino, Finset.mem_insert, Prod.mk.injEq]; omega]
      exact ⟨hprev.isPolyomino.insert_of_adj (w := (0, ((k - 1 : ℕ) : ℤ)))
        (by rw [mem_iOmino]; omega) (by rw [gridGraphZ2_adj]; omega), rfl⟩

/-- The infinite family of all I-shaped polyominoes $\{I_n \mid n \ge 1\}$. -/
def iOminoSet : Set (Finset (ℤ × ℤ)) := { P | ∃ n ≥ 1, P = iOmino n }
lemma iOminoSet_def : iOminoSet = { P | ∃ n ≥ 1, P = iOmino n } := rfl
@[simp, grind =] lemma mem_iOminoSet {P : Finset (ℤ × ℤ)} :
    P ∈ iOminoSet ↔ ∃ n ≥ 1, P = iOmino n := Iff.rfl

private lemma normalizePoly_eq_self_of_min_zero {P : Finset (ℤ × ℤ)} (h0 : (0, 0) ∈ P)
    (hnonneg : ∀ u ∈ P, 0 ≤ u.1 ∧ 0 ≤ u.2) : normalizePoly P = P := by
  have hne : P.Nonempty := ⟨(0, 0), h0⟩
  have hmx : (P.image Prod.fst).min' (hne.image Prod.fst) = 0 :=
    le_antisymm (Finset.min'_le _ 0 (Finset.mem_image.mpr ⟨(0, 0), h0, rfl⟩))
      (Finset.le_min' _ _ _ fun x hx ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx; exact (hnonneg u hu).1)
  have hmy : (P.image Prod.snd).min' (hne.image Prod.snd) = 0 :=
    le_antisymm (Finset.min'_le _ 0 (Finset.mem_image.mpr ⟨(0, 0), h0, rfl⟩))
      (Finset.le_min' _ _ _ fun y hy ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy; exact (hnonneg u hu).2)
  rw [normalizePoly_def]; simp only [hne, ↓reduceDIte, hmx, hmy]
  ext u; simp only [Finset.mem_map, Equiv.toEmbedding_apply, translateEquiv_apply]
  exact ⟨fun ⟨a, ha, h⟩ ↦ by
      rwa [← show a = u from Prod.ext (by have := congrArg Prod.fst h; dsimp at this; omega)
        (by have := congrArg Prod.snd h; dsimp at this; omega)],
    fun hu ↦ ⟨u, hu, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩⟩

/-- The monomino $I_1$ has $1$ rotational orientation ($\circlearrowleft_1$). -/
theorem card_rotOrientations_iOmino_one : (rotOrientations (iOmino 1)).card = 1 := by
  rw [show iOmino 1 = ([(0, 0)] : List (ℤ × ℤ)).toFinset by ext ⟨x, y⟩; simp [mem_iOmino]; omega,
    card_rotOrientations_eq_length_normOrientList]; decide

/-- Every I-shaped polyomino $I_n$ with $n \ge 2$ has $2$ rotational orientations
($\circlearrowleft_2$). -/
theorem card_rotOrientations_iOmino {n : ℕ} (hn : 2 ≤ n) :
    (rotOrientations (iOmino n)).card = 2 := by
  set H : Finset (ℤ × ℤ) := (Finset.range n).image fun i : ℕ ↦ ((i : ℤ), (0 : ℤ))
  have hnormI : normalizePoly (iOmino n) = iOmino n :=
    normalizePoly_eq_self_of_min_zero (by rw [mem_iOmino]; omega) fun u hu ↦ by
      have := mem_iOmino.mp hu; omega
  have hnormH : normalizePoly H = H :=
    normalizePoly_eq_self_of_min_zero
      (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩) fun u hu ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact ⟨Int.natCast_nonneg i, le_rfl⟩
  have hk0 : (iOmino n).map (rotK 0).toEmbedding = iOmino n := by
    ext u; simp only [Finset.mem_map, Equiv.toEmbedding_apply, rotK_zero]
    exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ha, fun hu ↦ ⟨u, hu, rfl⟩⟩
  have hk2 : (iOmino n).map (rotK 2).toEmbedding =
      (iOmino n).map (translateEquiv (0, -((n - 1 : ℕ) : ℤ))).toEmbedding := by
    ext ⟨x, y⟩; simp only [Finset.mem_map, Equiv.toEmbedding_apply, rotK_two, translateEquiv_apply,
      mem_iOmino, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨rfl, hb0, hbn⟩, hEq⟩
      have hx := congrArg Prod.fst hEq; have hy := congrArg Prod.snd hEq; dsimp at hx hy
      exact ⟨0, (n - 1 : ℕ) - b, ⟨rfl, by omega, by omega⟩,
        Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
    · rintro ⟨a, b, ⟨rfl, hb0, hbn⟩, hEq⟩
      have hx := congrArg Prod.fst hEq; have hy := congrArg Prod.snd hEq; dsimp at hx hy
      exact ⟨0, (n - 1 : ℕ) - b, ⟨rfl, by omega, by omega⟩,
        Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
  have hk3 : (iOmino n).map (rotK 3).toEmbedding = H := by
    ext ⟨x, y⟩; simp only [H, Finset.mem_map, Equiv.toEmbedding_apply, rotK_three, mem_iOmino,
      Finset.mem_image, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨rfl, hb0, hbn⟩, hEq⟩
      have hx := congrArg Prod.fst hEq; have hy := congrArg Prod.snd hEq; dsimp at hx hy
      exact ⟨b.toNat, by omega, Prod.ext (by omega) (by omega)⟩
    · rintro ⟨i, hi, hEq⟩
      have hx := congrArg Prod.fst hEq; have hy := congrArg Prod.snd hEq; dsimp at hx hy
      exact ⟨0, (i : ℤ), ⟨rfl, by omega, by omega⟩, Prod.ext hx (by dsimp; omega)⟩
  have hk1 : (iOmino n).map (rotK 1).toEmbedding =
      H.map (translateEquiv (-((n - 1 : ℕ) : ℤ), 0)).toEmbedding := by
    ext ⟨x, y⟩; simp only [H, Finset.mem_map, Equiv.toEmbedding_apply, rotK_one,
      translateEquiv_apply, mem_iOmino, Finset.mem_image, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨rfl, hb0, hbn⟩, hEq⟩
      have hx := congrArg Prod.fst hEq; have hy := congrArg Prod.snd hEq; dsimp at hx hy
      exact ⟨(n - 1 : ℕ) - b, 0, ⟨((n - 1 : ℕ) - b).toNat, by omega, Prod.ext (by omega) rfl⟩,
        Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
    · rintro ⟨w₁, w₂, ⟨i, hi, hwEq⟩, hEq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hwEq
      have hx := congrArg Prod.fst hEq; have hy := congrArg Prod.snd hEq; dsimp at hx hy
      exact ⟨0, (n - 1 : ℕ) - (i : ℤ), ⟨rfl, by omega, by omega⟩,
        Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
  have hset : rotOrientations (iOmino n) = {iOmino n, H} := by
    ext Q; simp only [mem_rotOrientations, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩; fin_cases k
      · exact Or.inl (by
          change normalizePoly ((iOmino n).map (rotK 0).toEmbedding) = _; rw [hk0, hnormI])
      · exact Or.inr (by
          change normalizePoly ((iOmino n).map (rotK 1).toEmbedding) = _
          rw [hk1, normalizePoly_translate, hnormH])
      · exact Or.inl (by
          change normalizePoly ((iOmino n).map (rotK 2).toEmbedding) = _
          rw [hk2, normalizePoly_translate, hnormI])
      · exact Or.inr (by
          change normalizePoly ((iOmino n).map (rotK 3).toEmbedding) = _; rw [hk3, hnormH])
    · rintro (rfl | rfl) <;> [exact ⟨0, by rw [hk0, hnormI]⟩; exact ⟨3, by rw [hk3, hnormH]⟩]
  have hne : iOmino n ≠ H := fun h ↦ by
    have hmem : ((1 : ℤ), (0 : ℤ)) ∈ H :=
      Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
    rw [← h, mem_iOmino] at hmem; omega
  rw [hset, Finset.card_pair hne]

/-- The monomino $I_1 = \{(0, 0)\}$. -/
def monoI1 : Finset (ℤ × ℤ) := iOmino 1
/-- The domino $I_2 = \{(0, 0), (0, 1)\}$. -/
def dominoI2 : Finset (ℤ × ℤ) := iOmino 2
/-- The straight tromino $I_3 = \{(0, 0), (0, 1), (0, 2)\}$. -/
def straightI3 : Finset (ℤ × ℤ) := iOmino 3
/-- The right (L-shaped) tromino $L_3 = \{(0, 0), (0, 1), (1, 0)\}$. -/
def rightL3 : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (1, 0)}
/-- The $2 \times 2$ square tetromino $O_4 = \{(0, 0), (0, 1), (1, 0), (1, 1)\}$. -/
def squareO4 : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (1, 0), (1, 1)}

lemma monoI1_def : monoI1 = iOmino 1 := rfl
lemma dominoI2_def : dominoI2 = iOmino 2 := rfl
lemma straightI3_def : straightI3 = iOmino 3 := rfl
lemma rightL3_def : rightL3 = {(0, 0), (0, 1), (1, 0)} := rfl
lemma squareO4_def : squareO4 = {(0, 0), (0, 1), (1, 0), (1, 1)} := rfl

private lemma monoI1_eq_toFinset : monoI1 = ([(0, 0)] : List (ℤ × ℤ)).toFinset := by
  ext ⟨x, y⟩; simp [monoI1_def, mem_iOmino]; omega
private lemma dominoI2_eq_toFinset : dominoI2 = ([(0, 0), (0, 1)] : List (ℤ × ℤ)).toFinset := by
  ext ⟨x, y⟩; simp [dominoI2_def, mem_iOmino]; omega
private lemma straightI3_eq_toFinset :
    straightI3 = ([(0, 0), (0, 1), (0, 2)] : List (ℤ × ℤ)).toFinset := by
  ext ⟨x, y⟩; simp [straightI3_def, mem_iOmino]; omega
private lemma rightL3_eq_toFinset :
    rightL3 = ([(0, 0), (0, 1), (1, 0)] : List (ℤ × ℤ)).toFinset := by decide
private lemma squareO4_eq_toFinset :
    squareO4 = ([(0, 0), (0, 1), (1, 0), (1, 1)] : List (ℤ × ℤ)).toFinset := by decide

/-- The five small polyominoes $\{I_1, I_2, I_3, L_3, O_4\}$ studied in Subsection 4.2. -/
def smallFiveFinset : Finset (Finset (ℤ × ℤ)) :=
  {monoI1, dominoI2, straightI3, rightL3, squareO4}

/-- All non-empty subsets of $\{I_1, I_2, I_3, L_3, O_4\}$. -/
def smallFiveSubsets : Finset (Finset (Finset (ℤ × ℤ))) := smallFiveFinset.powerset.erase ∅

/-- There are $2^5 - 1 = 31$ distinct non-empty subsets of $\{I_1, I_2, I_3, L_3, O_4\}$. -/
theorem card_smallFiveSubsets : smallFiveSubsets.card = 31 := by
  have h5 : smallFiveFinset.card = 5 := by
    rw [smallFiveFinset, monoI1_eq_toFinset, dominoI2_eq_toFinset, straightI3_eq_toFinset,
      rightL3_eq_toFinset, squareO4_eq_toFinset]; decide
  rw [smallFiveSubsets, Finset.card_erase_of_mem (Finset.empty_mem_powerset _),
    Finset.card_powerset, h5]; decide

lemma isNOmino_monoI1 : IsNOmino 1 monoI1 := isNOmino_iOmino (by omega)
lemma isNOmino_dominoI2 : IsNOmino 2 dominoI2 := isNOmino_iOmino (by omega)
lemma isNOmino_straightI3 : IsNOmino 3 straightI3 := isNOmino_iOmino (by omega)

/-- Chain adjacency checker for verifying `IsPolyomino L.toFinset` by `decide`. -/
def isChainList : List (ℤ × ℤ) → Bool
  | [] => false | [_] => true
  | u :: rest =>
    rest.any (fun w ↦ decide ((u.1 - w.1).natAbs + (u.2 - w.2).natAbs = 1)) && isChainList rest

lemma isPolyomino_toFinset_of_isChainList {L : List (ℤ × ℤ)} (h : isChainList L = true) :
    IsPolyomino L.toFinset := by
  induction L with
  | nil => simp [isChainList] at h
  | cons u rest ih =>
    cases rest with
    | nil => simpa using isPolyomino_singleton u
    | cons _ _ =>
      simp only [isChainList, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨w, hw, hadj⟩, hrest⟩ := h; rw [List.toFinset_cons]
      exact (ih hrest).insert_of_adj (List.mem_toFinset.mpr hw) (gridGraphZ2_adj.mpr hadj)

lemma isNOmino_toFinset_of_chain {n : ℕ} {L : List (ℤ × ℤ)}
    (hchain : isChainList L = true) (hnd : L.Nodup) (hlen : L.length = n) :
    IsNOmino n L.toFinset :=
  ⟨isPolyomino_toFinset_of_isChainList hchain, by rw [List.toFinset_card_of_nodup hnd, hlen]⟩

lemma isNOmino_rightL3 : IsNOmino 3 rightL3 := by
  rw [show rightL3 = ([(0, 1), (0, 0), (1, 0)] : List (ℤ × ℤ)).toFinset by decide]
  exact isNOmino_toFinset_of_chain (by decide) (by decide) rfl

lemma isNOmino_squareO4 : IsNOmino 4 squareO4 := by
  rw [show squareO4 = ([(0, 1), (0, 0), (1, 0), (1, 1)] : List (ℤ × ℤ)).toFinset by decide]
  exact isNOmino_toFinset_of_chain (by decide) (by decide) rfl

/-- Orientation counts of the five small polyominoes: $1, 2, 2, 4, 1$. -/
theorem card_rotOrientations_smallFive :
    (rotOrientations monoI1).card = 1 ∧ (rotOrientations dominoI2).card = 2 ∧
      (rotOrientations straightI3).card = 2 ∧ (rotOrientations rightL3).card = 4 ∧
      (rotOrientations squareO4).card = 1 := by
  rw [monoI1_eq_toFinset, dominoI2_eq_toFinset, straightI3_eq_toFinset,
    rightL3_eq_toFinset, squareO4_eq_toFinset]
  simp only [card_rotOrientations_eq_length_normOrientList]; decide

/-- The five small polyominoes are pairwise non-congruent under rotation and translation. -/
theorem pairwise_not_rotCongruent_smallFive :
    [monoI1, dominoI2, straightI3, rightL3, squareO4].Pairwise fun P Q ↦ ¬ RotCongruent P Q := by
  let raw : List (List (ℤ × ℤ)) :=
    [[(0, 0)], [(0, 0), (0, 1)], [(0, 0), (0, 1), (0, 2)],
     [(0, 0), (0, 1), (1, 0)], [(0, 0), (0, 1), (1, 0), (1, 1)]]
  have hraw : raw.Pairwise fun A B ↦ normList B ∉ normOrientList A := by decide
  rw [show [monoI1, dominoI2, straightI3, rightL3, squareO4] = raw.map List.toFinset by
    simp [raw, monoI1_eq_toFinset, dominoI2_eq_toFinset, straightI3_eq_toFinset,
      rightL3_eq_toFinset, squareO4_eq_toFinset], List.pairwise_map]
  exact hraw.imp fun h ↦ not_rotCongruent_of_not_mem_normOrientList h

private lemma rotCongruent_squareO4_iff {P : Finset (ℤ × ℤ)} :
    RotCongruent squareO4 P ↔
      ∃ x y : ℤ, P = {(x, y), (x, y + 1), (x + 1, y), (x + 1, y + 1)} := by
  constructor
  · rintro ⟨k, ⟨vx, vy⟩, rfl⟩; fin_cases k
    · exact ⟨vx, vy, by ext ⟨a, b⟩; simp [mem_rotTranslate, squareO4_def]; omega⟩
    · exact ⟨vx - 1, vy, by ext ⟨a, b⟩; simp [mem_rotTranslate, squareO4_def]; omega⟩
    · exact ⟨vx - 1, vy - 1, by ext ⟨a, b⟩; simp [mem_rotTranslate, squareO4_def]; omega⟩
    · exact ⟨vx, vy - 1, by ext ⟨a, b⟩; simp [mem_rotTranslate, squareO4_def]; omega⟩
  · rintro ⟨x, y, rfl⟩
    exact ⟨0, (x, y), by ext ⟨a, b⟩; simp [mem_rotTranslate, squareO4_def]; omega⟩

private def block2x2 (i j : ℕ) : Finset (ℤ × ℤ) :=
  {((2 * i : ℤ), (2 * j : ℤ)), ((2 * i : ℤ), (2 * j : ℤ) + 1),
    ((2 * i : ℤ) + 1, (2 * j : ℤ)), ((2 * i : ℤ) + 1, (2 * j : ℤ) + 1)}

private lemma mem_block2x2 {i j : ℕ} {u : ℤ × ℤ} :
    u ∈ block2x2 i j ↔ (u.1 = 2 * i ∨ u.1 = 2 * i + 1) ∧ (u.2 = 2 * j ∨ u.2 = 2 * j + 1) := by
  rcases u with ⟨x, y⟩; simp only [block2x2, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  tauto

private lemma squareO4_part_even_coords {l h : ℕ}
    (t : PolyominoTiling {squareO4} (rectCellsZ2 l h)) :
    ∀ x y : ℤ,
      ({(x, y), (x, y + 1), (x + 1, y), (x + 1, y + 1)} : Finset (ℤ × ℤ)) ∈ t.1.parts →
      0 ≤ x ∧ x % 2 = 0 ∧ 0 ≤ y ∧ y % 2 = 0 := by
  intro x y hmem; have h00 := mem_rectCellsZ2.mp (t.1.le hmem (by simp : (x, y) ∈ _))
  have haux : ∀ n : ℕ, ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → (x + y).toNat ≤ n →
      ({(x, y), (x, y + 1), (x + 1, y), (x + 1, y + 1)} : Finset (ℤ × ℤ)) ∈ t.1.parts →
      x % 2 = 0 ∧ y % 2 = 0 := by
    intro n; induction n with
    | zero => intro x y hx hy hsum _; omega
    | succ n ih =>
      intro x y hx hy hsum hP; have hP00 := mem_rectCellsZ2.mp (t.1.le hP (by simp : (x, y) ∈ _))
      have hstep : ∀ (dx dy : ℤ),
          (dx = 1 ∧ dy = 0 ∧ x % 2 ≠ 0) ∨ (dx = 0 ∧ dy = 1 ∧ y % 2 ≠ 0) → False := by
        rintro dx dy hcases
        obtain ⟨Q, hQparts, hQmem⟩ := t.1.exists_mem
          (show (x - dx, y - dy) ∈ rectCellsZ2 l h by rw [mem_rectCellsZ2]; omega)
        obtain ⟨_, hQeq, hQcong⟩ := t.2 Q hQparts; rw [Set.mem_singleton_iff] at hQeq; subst hQeq
        obtain ⟨a, b, rfl⟩ := rotCongruent_squareO4_iff.mp hQcong
        have hQa0 := mem_rectCellsZ2.mp (t.1.le hQparts (by simp : (a, b) ∈ _))
        have hne : ({(a, b), (a, b + 1), (a + 1, b), (a + 1, b + 1)} : Finset (ℤ × ℤ)) ≠
            {(x, y), (x, y + 1), (x + 1, y), (x + 1, y + 1)} := fun heq ↦ by
          rw [heq] at hQmem; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
            at hQmem; omega
        have hnotxy : (x, y) ∉ ({(a, b), (a, b + 1), (a + 1, b), (a + 1, b + 1)} :
            Finset (ℤ × ℤ)) := fun hc ↦ Finset.disjoint_left.mp (t.1.disjoint hQparts hP hne) hc
              (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hQmem hnotxy
        have hih := ih a b hQa0.1 hQa0.2.2.1 (by omega) hQparts; omega
      exact ⟨by by_contra hx'; exact hstep 1 0 (Or.inl ⟨rfl, rfl, hx'⟩),
        by by_contra hy'; exact hstep 0 1 (Or.inr ⟨rfl, rfl, hy'⟩)⟩
  obtain ⟨hx_e, hy_e⟩ := haux (x + y).toNat x y h00.1 h00.2.2.1 le_rfl hmem
  exact ⟨h00.1, hx_e, h00.2.2.1, hy_e⟩

/-- **Exact $O_4$ rectangular tiling formula** (Subsection 4.2, Example `ex:O4`): for $1 \le l$
and $1 \le h$, the number of tilings of an $l \times h$ rectangular chessboard by $O_4$ is $1$ if
both $l$ and $h$ are even, and $0$ otherwise. -/
theorem polyominoTilingCount_squareO4_rect {l h : ℕ} (hl : 1 ≤ l) (hh : 1 ≤ h) :
    polyominoTilingCount {squareO4} (rectCellsZ2 l h) =
      if Even l ∧ Even h then 1 else 0 := by
  by_cases hev : Even l ∧ Even h
  · simp only [hev, and_self, ↓reduceIte]; rcases hev with ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    let parts₀ := (Finset.range a ×ˢ Finset.range b).image fun p ↦ block2x2 p.1 p.2
    have hπ₀_indep : parts₀.SupIndep id := by
      rw [Finset.supIndep_iff_pairwiseDisjoint]; intro P hP Q hQ hne
      obtain ⟨⟨i₁, j₁⟩, _, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨⟨i₂, j₂⟩, _, rfl⟩ := Finset.mem_image.mp hQ
      refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
      change u ∈ block2x2 i₁ j₁ at hu₁; change u ∈ block2x2 i₂ j₂ at hu₂
      rw [mem_block2x2] at hu₁ hu₂
      have hi : i₁ = i₂ := by omega
      have hj : j₁ = j₂ := by omega
      subst hi; subst hj; rfl
    have hπ₀_sup : parts₀.sup id = rectCellsZ2 (a + a) (b + b) := by
      ext ⟨x, y⟩; simp only [Finset.mem_sup, id_eq, parts₀, Finset.mem_image, Finset.mem_product,
        Finset.mem_range, mem_rectCellsZ2, Prod.exists]
      exact ⟨fun ⟨_, ⟨i, j, ⟨hi, hj⟩, rfl⟩, hmem⟩ ↦ by rw [mem_block2x2] at hmem; omega,
        fun ⟨hx0, hxl, hy0, hyh⟩ ↦ ⟨block2x2 (x.toNat / 2) (y.toNat / 2),
          ⟨x.toNat / 2, y.toNat / 2, ⟨by omega, by omega⟩, rfl⟩, by rw [mem_block2x2]; omega⟩⟩
    have hπ₀_bot : (∅ : Finset (ℤ × ℤ)) ∉ parts₀ := fun hmem ↦ by
      obtain ⟨⟨i, j⟩, _, hEq⟩ := Finset.mem_image.mp hmem
      have : ((2 * i : ℤ), (2 * j : ℤ)) ∈ (∅ : Finset (ℤ × ℤ)) := by rw [← hEq]; simp [block2x2]
      simp at this
    let t₀ : PolyominoTiling {squareO4} (rectCellsZ2 (a + a) (b + b)) :=
      ⟨⟨parts₀, hπ₀_indep, hπ₀_sup, hπ₀_bot⟩, fun P hP ↦ by
        obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hP
        exact ⟨squareO4, Set.mem_singleton _, rotCongruent_squareO4_iff.mpr ⟨2 * i, 2 * j, rfl⟩⟩⟩
    rw [polyominoTilingCount_def, Fintype.card_eq_one_iff]
    refine ⟨t₀, fun t ↦ Subtype.ext (Finpartition.ext
      (Finset.ext fun P ↦ ⟨fun hP ↦ ?_, fun hP ↦ ?_⟩))⟩
    · obtain ⟨_, hQeq, hQcong⟩ := t.2 P hP; rw [Set.mem_singleton_iff] at hQeq; subst hQeq
      obtain ⟨x, y, rfl⟩ := rotCongruent_squareO4_iff.mp hQcong
      obtain ⟨hx0, hxe, hy0, hye⟩ := squareO4_part_even_coords t x y hP
      have h11 := mem_rectCellsZ2.mp (t.1.le hP (by simp : (x + 1, y + 1) ∈ _))
      refine Finset.mem_image.mpr ⟨(x.toNat / 2, y.toNat / 2),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩, ?_⟩
      dsimp only; rw [block2x2, show (2 * ((x.toNat / 2 : ℕ) : ℤ)) = x by omega,
        show (2 * ((y.toNat / 2 : ℕ) : ℤ)) = y by omega]
    · obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij; rw [Finset.mem_range] at hi hj
      obtain ⟨Q, hQparts, hQmem⟩ :=
        t.1.exists_mem (show ((2 * i : ℤ), (2 * j : ℤ)) ∈ rectCellsZ2 (a + a) (b + b) by
          rw [mem_rectCellsZ2]; omega)
      obtain ⟨_, hQeq, hQcong⟩ := t.2 Q hQparts; rw [Set.mem_singleton_iff] at hQeq; subst hQeq
      obtain ⟨x, y, rfl⟩ := rotCongruent_squareO4_iff.mp hQcong
      obtain ⟨hx0, hxe, hy0, hye⟩ := squareO4_part_even_coords t x y hQparts
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hQmem
      have hxy : x = 2 * i ∧ y = 2 * j := by omega
      rcases hxy with ⟨rfl, rfl⟩; exact hQparts
  · simp only [hev, ↓reduceIte, polyominoTilingCount_def, Fintype.card_eq_zero_iff]
    refine ⟨fun t ↦ hev ⟨?_, ?_⟩⟩
    · obtain ⟨Q, hQparts, hQmem⟩ :=
        t.1.exists_mem (show (((l - 1 : ℕ) : ℤ), (0 : ℤ)) ∈ rectCellsZ2 l h by
          rw [mem_rectCellsZ2]; omega)
      obtain ⟨_, hQeq, hQcong⟩ := t.2 Q hQparts; rw [Set.mem_singleton_iff] at hQeq; subst hQeq
      obtain ⟨x, y, rfl⟩ := rotCongruent_squareO4_iff.mp hQcong
      obtain ⟨hx0, hxe, _, _⟩ := squareO4_part_even_coords t x y hQparts
      have h10 := mem_rectCellsZ2.mp (t.1.le hQparts (by simp : (x + 1, y) ∈ _))
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hQmem
      exact Nat.even_iff.mpr (by omega)
    · obtain ⟨Q, hQparts, hQmem⟩ :=
        t.1.exists_mem (show ((0 : ℤ), ((h - 1 : ℕ) : ℤ)) ∈ rectCellsZ2 l h by
          rw [mem_rectCellsZ2]; omega)
      obtain ⟨_, hQeq, hQcong⟩ := t.2 Q hQparts; rw [Set.mem_singleton_iff] at hQeq; subst hQeq
      obtain ⟨x, y, rfl⟩ := rotCongruent_squareO4_iff.mp hQcong
      obtain ⟨_, _, hy0, hye⟩ := squareO4_part_even_coords t x y hQparts
      have h01 := mem_rectCellsZ2.mp (t.1.le hQparts (by simp : (x, y + 1) ∈ _))
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hQmem
      exact Nat.even_iff.mpr (by omega)

end SmallPolyominoes

/-! ### Small area-divisibility obstructions and concrete tiling-count benchmarks -/

section SmallBenchmarks

/-- Subsection 5.3 (line 2118): tiling an $l \times h$ chessboard with $\{I_2, O_4\}$ is
impossible whenever $2 \nmid lh$. -/
theorem polyominoTilingCount_domino_squareO4_eq_zero {l h : ℕ} (hndvd : ¬ 2 ∣ l * h) :
    polyominoTilingCount {dominoI2, squareO4} (rectCellsZ2 l h) = 0 := by
  refine polyominoTilingCount_eq_zero_of_not_dvd (d := 2) (fun Q hQ ↦ ?_)
    (by simpa [card_rectCellsZ2] using hndvd)
  rcases hQ with rfl | rfl
  · rw [isNOmino_dominoI2.card_eq]
  · rw [isNOmino_squareO4.card_eq]; decide

/-- Tiling an $l \times h$ chessboard with $\{L_3\}$ is impossible when $3 \nmid lh$. -/
theorem polyominoTilingCount_rightL3_eq_zero {l h : ℕ} (hndvd : ¬ 3 ∣ l * h) :
    polyominoTilingCount {rightL3} (rectCellsZ2 l h) = 0 := by
  refine polyominoTilingCount_eq_zero_of_not_dvd (d := 3) (fun Q hQ ↦ ?_)
    (by simpa [card_rectCellsZ2] using hndvd)
  rw [Set.mem_singleton_iff] at hQ; subst hQ; rw [isNOmino_rightL3.card_eq]

/-- Tiling an $l \times h$ chessboard with all trominoes $\{I_3, L_3\}$ is impossible when
$3 \nmid lh$. -/
theorem polyominoTilingCount_trominoes_eq_zero {l h : ℕ} (hndvd : ¬ 3 ∣ l * h) :
    polyominoTilingCount {straightI3, rightL3} (rectCellsZ2 l h) = 0 := by
  refine polyominoTilingCount_eq_zero_of_not_dvd (d := 3) (fun Q hQ ↦ ?_)
    (by simpa [card_rectCellsZ2] using hndvd)
  rcases hQ with rfl | rfl <;> [rw [isNOmino_straightI3.card_eq]; rw [isNOmino_rightL3.card_eq]]

private lemma exists_tiling_of_parts {M : Set (Finset (ℤ × ℤ))} {R : Finset (ℤ × ℤ)}
    (parts : Finset (Finset (ℤ × ℤ)))
    (hindep : parts.SupIndep id) (hsup : parts.sup id = R) (hbot : ∅ ∉ parts)
    (hvalid : ∀ P ∈ parts, ∃ Q ∈ M, RotCongruent Q P) :
    ∃ t : PolyominoTiling M R, t.1.parts = parts :=
  ⟨⟨⟨parts, hindep, hsup, hbot⟩, hvalid⟩, rfl⟩

private lemma polyominoTilingCount_eq_card_filter_powerset
    {M : Set (Finset (ℤ × ℤ))} {R : Finset (ℤ × ℤ)} (tiles : Finset (Finset (ℤ × ℤ)))
    (hbot : ∀ P ∈ tiles, P ≠ ∅) (hlegal : ∀ P ∈ tiles, ∃ Q ∈ M, RotCongruent Q P)
    (hcomplete : ∀ t : PolyominoTiling M R, ∀ P ∈ t.1.parts, P ∈ tiles) :
    polyominoTilingCount M R =
      (tiles.powerset.filter fun ps ↦ ps.SupIndep id ∧ ps.sup id = R).card := by
  refine polyominoTilingCount_eq_card_finset _ fun parts ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun ⟨hsub, hindep, hsup⟩ ↦
      exists_tiling_of_parts parts hindep hsup (fun hem ↦ hbot ∅ (hsub hem) rfl)
        fun P hP ↦ hlegal P (hsub hP),
    fun ⟨t, ht⟩ ↦ ht ▸ ⟨fun P hP ↦ hcomplete t P hP, t.1.supIndep, t.1.sup_parts⟩⟩

private lemma polyominoTilingCount_eq_card_filter_powersetCard
    {M : Set (Finset (ℤ × ℤ))} {R : Finset (ℤ × ℤ)} (k : ℕ) (tiles : Finset (Finset (ℤ × ℤ)))
    (hbot : ∀ P ∈ tiles, P ≠ ∅) (hlegal : ∀ P ∈ tiles, ∃ Q ∈ M, RotCongruent Q P)
    (hcomplete : ∀ t : PolyominoTiling M R, t.1.parts ⊆ tiles ∧ t.1.parts.card = k) :
    polyominoTilingCount M R =
      ((tiles.powersetCard k).filter fun ps ↦ ps.SupIndep id ∧ ps.sup id = R).card := by
  refine polyominoTilingCount_eq_card_finset _ fun parts ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨fun ⟨⟨hsub, _⟩, hindep, hsup⟩ ↦
      exists_tiling_of_parts parts hindep hsup (fun hem ↦ hbot ∅ (hsub hem) rfl)
        fun P hP ↦ hlegal P (hsub hP),
    fun ⟨t, ht⟩ ↦ ht ▸ ⟨hcomplete t, t.1.supIndep, t.1.sup_parts⟩⟩

private lemma card_parts_eq_of_uniform_tile {Q R : Finset (ℤ × ℤ)} {d k : ℕ}
    (hd : Q.card = d) (hR : R.card = d * k) (hd0 : 0 < d)
    (t : PolyominoTiling {Q} R) : t.1.parts.card = k := by
  have hsum := t.1.sum_card_parts
  have hall : ∀ A ∈ t.1.parts, A.card = d := fun A hA ↦ by
    obtain ⟨_, hAeq, hAcong⟩ := t.2 A hA
    rw [Set.mem_singleton_iff] at hAeq; subst hAeq; rw [← hAcong.card_eq, hd]
  rw [Finset.sum_congr rfl hall, Finset.sum_const, smul_eq_mul, hR] at hsum
  exact Nat.eq_of_mul_eq_mul_right hd0 (by rw [hsum, mul_comm])

private lemma rectCellsZ2_two_two_eq :
    rectCellsZ2 2 2 = ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)) := by
  ext ⟨x, y⟩; simp only [mem_rectCellsZ2, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq]; omega

private lemma rectCellsZ2_two_three_eq :
    rectCellsZ2 2 3 =
      ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)} : Finset (ℤ × ℤ)) := by
  ext ⟨x, y⟩; simp only [mem_rectCellsZ2, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq]; omega

private def legalPlacements (L R : List (ℤ × ℤ)) : List (List (ℤ × ℤ)) :=
  (R.sublistsLen L.length).filter fun sub ↦ decide (normList sub ∈ normOrientList L)

private lemma mem_legalPlacements_toFinset {L R : List (ℤ × ℤ)} (hndR : R.Nodup)
    (hcardL : L.toFinset.card = L.length) {P : Finset (ℤ × ℤ)}
    (hcong : RotCongruent L.toFinset P) (hsub : P ⊆ R.toFinset) :
    P ∈ (legalPlacements L R).toFinset.image List.toFinset := by
  have hPcard : P.card = L.length := by rw [← hcong.card_eq, hcardL]
  obtain ⟨sub, hsubR, hsubEq⟩ : ∃ sub : List (ℤ × ℤ), sub.Sublist R ∧ sub.toFinset = P := by
    classical
    refine ⟨R.filter (· ∈ P), List.filter_sublist, ?_⟩
    ext x; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun hx ↦ ⟨List.mem_toFinset.mp (hsub hx), hx⟩⟩
  have hsubLen : sub.length = L.length := by
    rw [← List.toFinset_card_of_nodup (hndR.sublist hsubR), hsubEq, hPcard]
  refine Finset.mem_image.mpr ⟨sub, List.mem_toFinset.mpr ?_, hsubEq⟩
  rw [legalPlacements, List.mem_filter, List.mem_sublistsLen]
  exact ⟨⟨hsubR, hsubLen⟩, decide_eq_true_eq.mpr (by
    rwa [← rotCongruent_toFinset_iff_normList, hsubEq])⟩

private lemma singleShape_rect_count {Q : Finset (ℤ × ℤ)} {L RList : List (ℤ × ℤ)} (k : ℕ)
    (hQ : Q = L.toFinset) (hndL : L.Nodup) (hndR : RList.Nodup)
    (hRlen : RList.length = L.length * k) (hLpos : 0 < L.length) :
    polyominoTilingCount {Q} RList.toFinset =
      ((((legalPlacements L RList).toFinset.image List.toFinset).powersetCard k).filter
        fun ps ↦ ps.SupIndep id ∧ ps.sup id = RList.toFinset).card := by
  subst hQ
  have hcardL : L.toFinset.card = L.length := List.toFinset_card_of_nodup hndL
  have hcardR : RList.toFinset.card = L.length * k := by
    rw [List.toFinset_card_of_nodup hndR, hRlen]
  refine polyominoTilingCount_eq_card_filter_powersetCard k _ ?_ ?_ ?_
  · intro P hP hem
    obtain ⟨sub, hsub, hEq⟩ := Finset.mem_image.mp hP; rw [hem] at hEq
    have hlen := (List.mem_sublistsLen.mp (List.mem_filter.mp (List.mem_toFinset.mp hsub)).1).2
    cases sub with
    | nil => simp only [List.length_nil] at hlen; omega
    | cons a _ =>
      have : a ∈ (∅ : Finset (ℤ × ℤ)) := by rw [← hEq]; simp
      simp at this
  · intro P hP
    obtain ⟨sub, hsub, rfl⟩ := Finset.mem_image.mp hP
    have hfilt := decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp hsub)).2
    exact ⟨L.toFinset, Set.mem_singleton _, (rotCongruent_toFinset_iff_normList L sub).mpr hfilt⟩
  · intro t
    refine ⟨fun P hP ↦ ?_, card_parts_eq_of_uniform_tile hcardL hcardR hLpos t⟩
    obtain ⟨_, hQeq, hQcong⟩ := t.2 P hP; rw [Set.mem_singleton_iff] at hQeq; subst hQeq
    exact mem_legalPlacements_toFinset hndR hcardL hQcong (t.1.le hP)

/-- There are $2$ domino tilings of the $2 \times 2$ chessboard. -/
theorem polyominoTilingCount_dominoI2_two_two :
    polyominoTilingCount {dominoI2} (rectCellsZ2 2 2) = 2 := by
  rw [show rectCellsZ2 2 2 = ([(0, 0), (0, 1), (1, 0), (1, 1)] : List (ℤ × ℤ)).toFinset by
      rw [rectCellsZ2_two_two_eq]; decide,
    singleShape_rect_count 2 dominoI2_eq_toFinset (by decide) (by decide) rfl (by decide)]
  decide

/-- There are $3$ domino tilings of the $2 \times 3$ chessboard. -/
theorem polyominoTilingCount_dominoI2_two_three :
    polyominoTilingCount {dominoI2} (rectCellsZ2 2 3) = 3 := by
  rw [show rectCellsZ2 2 3 =
      ([(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)] : List (ℤ × ℤ)).toFinset by
      rw [rectCellsZ2_two_three_eq]; decide,
    singleShape_rect_count 3 dominoI2_eq_toFinset (by decide) (by decide) rfl (by decide)]
  decide

/-- There are $2$ tilings of the $2 \times 3$ chessboard by right trominoes $L_3$. -/
theorem polyominoTilingCount_rightL3_two_three :
    polyominoTilingCount {rightL3} (rectCellsZ2 2 3) = 2 := by
  rw [show rectCellsZ2 2 3 =
      ([(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)] : List (ℤ × ℤ)).toFinset by
      rw [rectCellsZ2_two_three_eq]; decide,
    singleShape_rect_count 2 rightL3_eq_toFinset (by decide) (by decide) rfl (by decide)]
  decide

/-- Table 1 (line 1077): there are $7$ tilings of the $2 \times 2$ chessboard by `iOminoSet`. -/
theorem polyominoTilingCount_iOminoSet_two_two :
    polyominoTilingCount iOminoSet (rectCellsZ2 2 2) = 7 := by
  let RList : List (ℤ × ℤ) := [(0, 0), (0, 1), (1, 0), (1, 1)]
  have hR : rectCellsZ2 2 2 = RList.toFinset := by rw [rectCellsZ2_two_two_eq]; decide
  let tiles : Finset (Finset (ℤ × ℤ)) :=
    ((legalPlacements [(0, 0)] RList ++ legalPlacements [(0, 0), (0, 1)] RList).toFinset).image
      List.toFinset
  rw [hR, polyominoTilingCount_eq_card_filter_powerset tiles (by decide) ?_ ?_]
  · decide
  · intro P hP
    obtain ⟨sub, hsub, rfl⟩ := Finset.mem_image.mp hP
    rw [List.mem_toFinset, List.mem_append] at hsub
    rcases hsub with h1 | h2
    · have hf := decide_eq_true_eq.mp (List.mem_filter.mp h1).2
      refine ⟨iOmino 1, ⟨1, le_rfl, rfl⟩, ?_⟩
      rw [← monoI1_def, monoI1_eq_toFinset]
      exact (rotCongruent_toFinset_iff_normList _ sub).mpr hf
    · have hf := decide_eq_true_eq.mp (List.mem_filter.mp h2).2
      refine ⟨iOmino 2, ⟨2, by omega, rfl⟩, ?_⟩
      rw [← dominoI2_def, dominoI2_eq_toFinset]
      exact (rotCongruent_toFinset_iff_normList _ sub).mpr hf
  · intro t P hP
    obtain ⟨_, ⟨n, hn, rfl⟩, k, ⟨vx, vy⟩, rfl⟩ := t.2 P hP
    have hsubR : rotTranslate k (vx, vy) (iOmino n) ⊆ rectCellsZ2 2 2 := hR ▸ t.1.le hP
    have hlen : n ≤ 2 := by
      by_contra hgt
      have h0 := mem_rectCellsZ2.mp
        (hsubR (mem_rotTranslate.mpr ⟨(0, 0), by rw [mem_iOmino]; omega, rfl⟩))
      have h2 := mem_rectCellsZ2.mp
        (hsubR (mem_rotTranslate.mpr ⟨(0, 2), by rw [mem_iOmino]; omega, rfl⟩))
      fin_cases k <;> simp at h0 h2 <;> omega
    have hn12 : n = 1 ∨ n = 2 := by omega
    rcases hn12 with rfl | rfl
    · have hc : RotCongruent ([(0, 0)] : List (ℤ × ℤ)).toFinset
          (rotTranslate k (vx, vy) (iOmino 1)) := by
        rw [← monoI1_eq_toFinset, monoI1_def]; exact ⟨k, (vx, vy), rfl⟩
      obtain ⟨sub, hsub, hEq⟩ := Finset.mem_image.mp
        (mem_legalPlacements_toFinset (R := RList) (by decide) (by decide) hc (t.1.le hP))
      exact Finset.mem_image.mpr ⟨sub, List.mem_toFinset.mpr
        (List.mem_append_left _ (List.mem_toFinset.mp hsub)), hEq⟩
    · have hc : RotCongruent ([(0, 0), (0, 1)] : List (ℤ × ℤ)).toFinset
          (rotTranslate k (vx, vy) (iOmino 2)) := by
        rw [← dominoI2_eq_toFinset, dominoI2_def]; exact ⟨k, (vx, vy), rfl⟩
      obtain ⟨sub, hsub, hEq⟩ := Finset.mem_image.mp
        (mem_legalPlacements_toFinset (R := RList) (by decide) (by decide) hc (t.1.le hP))
      exact Finset.mem_image.mpr ⟨sub, List.mem_toFinset.mpr
        (List.mem_append_right _ (List.mem_toFinset.mp hsub)), hEq⟩

end SmallBenchmarks

end Papers.arxiv_2503_17698
