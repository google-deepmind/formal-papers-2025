module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, Natalya Ter-Saakov,
   Doron Zeilberger, "Cutting 4 by $n$ grids into two congruent pieces", arXiv:2510.16153 (v2),
   https://arxiv.org/abs/2510.16153. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.RectGrid
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Data.Matrix.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.Ring

/-!
# Grid Cuts, Planar Lattice Congruence, and Graham Matrices

This module develops the foundational definitions and structural equivalences for cutting
$m \times n$ rectangular grids into two connected, congruent pieces in Lean under standard Lean
axioms.

## Main declarations
- `Papers.arxiv_2510_16153.embedCells`, `Papers.arxiv_2510_16153.AreCongruentPieces`,
  `Papers.arxiv_2510_16153.IsLatticeRigidMotion`,
  `Papers.arxiv_2510_16153.gridGraphZ2_iso_classification`,
  `Papers.arxiv_2510_16153.isLatticeRigidMotion_iff_dihedral_translation`,
  `Papers.arxiv_2510_16153.areCongruentPieces_iff_latticeRigidMotion`: canonical embedding of
  finite grid subsets into $\mathbb{Z} \times \mathbb{Z}$, piece congruence via automorphisms of
  `Combinatorics.Grid.gridGraphZ2`, classification of planar lattice automorphisms and Euclidean
  rigid motions as the $8$-element dihedral group plus integer translations, and equivalence of
  graph-automorphism congruence with Euclidean lattice rigid motions.
- `Papers.arxiv_2510_16153.IsCongruentGridCut`, `Papers.arxiv_2510_16153.congruentGridCuts`,
  `Papers.arxiv_2510_16153.congruentCutCount`, `Papers.arxiv_2510_16153.rectFlipHIso`,
  `Papers.arxiv_2510_16153.rectFlipVIso`, `Papers.arxiv_2510_16153.rectRot180Iso`,
  `Papers.arxiv_2510_16153.mapCutIso`, `Papers.arxiv_2510_16153.rectSymSetoid`,
  `Papers.arxiv_2510_16153.rectSymCongruentCutCount`, `Papers.arxiv_2510_16153.gridAutSetoid`,
  `Papers.arxiv_2510_16153.gridAutCongruentCutCount`: unordered partitions of the $m \times n$
  grid into two connected congruent pieces, dihedral rectangle automorphisms, classification of
  grid graph automorphisms via Manhattan distance, and symmetry-reduced cut counts.
- `Papers.arxiv_2510_16153.zeroCells`, `Papers.arxiv_2510_16153.oneCells`,
  `Papers.arxiv_2510_16153.sameEntryGraph`, `Papers.arxiv_2510_16153.IsComplementSymmetric`,
  `Papers.arxiv_2510_16153.IsGrahamMatrix`,
  `Papers.arxiv_2510_16153.isGrahamMatrix_iff_two_components`,
  `Papers.arxiv_2510_16153.grahamMatrices`, `Papers.arxiv_2510_16153.grahamMatrixCount`,
  `Papers.arxiv_2510_16153.grahamMatrixBottomLeftZero`,
  `Papers.arxiv_2510_16153.IsStipulatedGrahamMatrix`,
  `Papers.arxiv_2510_16153.stipulatedGrahamMatrices`,
  `Papers.arxiv_2510_16153.stipulatedGrahamCount`: $\{0, 1\}$-valued Graham matrices, equivalence
  with having exactly two monochrome connected components, induced congruent grid cuts, and
  symmetry-breaking stipulations on $4 \times n$ matrices.
- `Papers.arxiv_2510_16153.paperExample4x6`,
  `Papers.arxiv_2510_16153.not_exists_literal_zero_index_rule_four_six`,
  `Papers.arxiv_2510_16153.horizTieMatrix1`, `Papers.arxiv_2510_16153.horizTieMatrix2`,
  `Papers.arxiv_2510_16153.vertTieMatrix1`, `Papers.arxiv_2510_16153.vertTieMatrix2`:
  benchmark $4 \times 6$ Graham matrix, zero-indexed complement off-by-one witness, and $4 \times 4$
  tie-breaking reflection pairs.

## Source correspondence
- `decoupage.tex` (`arXiv:2510.16153v2`): Introduction (lines 70–273, Definition 1 and
  displayed $4 \times 6$ example) and Section "The grammar" (lines 331–358, stipulations 1 and 2).

## Formalization notes
- `decoupage.tex` (`arXiv:2510.16153v2`, Definition 1, Eq. (1),
  line 268; repeated at line 335): under zero indexing $0 \le i < m$, $0 \le j < n$, the printed
  complement rule $M_{ij} = 1 - M_{(m-i)(n-j)}$ is out of bounds at $i = 0$ or $j = 0$ and
  contradictory at $(i, j) = (m/2, n/2)$ when $m, n$ are even
  (`not_exists_literal_zero_index_rule_four_six`); the intended $180^\circ$ rotational complement
  rule used in the paper's displayed $4 \times 6$ example (`paperExample4x6`) is
  $M_{ij} = 1 - M_{(m - 1 - i)(n - 1 - j)}$ (`IsComplementSymmetric`).
- `decoupage.tex` (`arXiv:2510.16153v2`, Section "The grammar",
  lines 331–358): at $n = 4$, baseline stipulations 1 and 2 permit reflected pairs representing
  the same symmetry class of grid cuts (`horizTieMatrix1`/`horizTieMatrix2` and
  `vertTieMatrix1`/`vertTieMatrix2`).
-/

public section

namespace Papers.arxiv_2510_16153

open Combinatorics.Grid
open scoped Finset Sym2

section LatticeCongruence

/-- Canonical inclusion of a finite set of cells of the $m \times n$ grid into the planar integer
lattice $\mathbb{Z} \times \mathbb{Z}$. -/
@[expose] def embedCells {m n : ℕ} (S : Finset (Fin m × Fin n)) : Finset (ℤ × ℤ) :=
  S.map (rectGridToZ2Embedding m n).toEmbedding

/-- Definitional unfolding of `embedCells`. -/
lemma embedCells_def {m n : ℕ} (S : Finset (Fin m × Fin n)) :
    embedCells S = S.map (rectGridToZ2Embedding m n).toEmbedding := rfl

/-- Membership characterization for `embedCells`. -/
@[simp, grind =] lemma mem_embedCells {m n : ℕ} {S : Finset (Fin m × Fin n)} {p : ℤ × ℤ} :
    p ∈ embedCells S ↔ ∃ u ∈ S, ((u.1 : ℤ), (u.2 : ℤ)) = p := by
  simp [embedCells_def]

/-- `embedCells` preserves cardinality. -/
@[simp, grind =] lemma card_embedCells {m n : ℕ} (S : Finset (Fin m × Fin n)) :
    #(embedCells S) = #S :=
  Finset.card_map _

/-- `embedCells` is injective on cell sets of $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
lemma embedCells_injective {m n : ℕ} :
    Function.Injective (embedCells (m := m) (n := n)) :=
  Finset.map_injective (rectGridToZ2Embedding m n).toEmbedding

/-- Two cell subsets $A, B \subseteq \mathrm{Fin}\,m \times \mathrm{Fin}\,n$ are congruent planar
grid pieces if some graph automorphism of $\mathbb{Z} \times \mathbb{Z}$ maps the embedded cell set
of $A$ onto that of $B$. -/
@[expose] def AreCongruentPieces {m n : ℕ} (A B : Finset (Fin m × Fin n)) : Prop :=
  ∃ e : gridGraphZ2 ≃g gridGraphZ2, (embedCells A).map e.toEquiv.toEmbedding = embedCells B

/-- Definitional unfolding of `AreCongruentPieces`. -/
lemma areCongruentPieces_def {m n : ℕ} (A B : Finset (Fin m × Fin n)) :
    AreCongruentPieces A B ↔
      ∃ e : gridGraphZ2 ≃g gridGraphZ2,
        (embedCells A).map e.toEquiv.toEmbedding = embedCells B := Iff.rfl

/-- Logical characterization of `AreCongruentPieces`. -/
@[simp, grind =] lemma areCongruentPieces_iff {m n : ℕ} {A B : Finset (Fin m × Fin n)} :
    AreCongruentPieces A B ↔
      ∃ e : gridGraphZ2 ≃g gridGraphZ2,
        (embedCells A).map e.toEquiv.toEmbedding = embedCells B := Iff.rfl

/-- Congruence of grid pieces is reflexive. -/
@[refl] lemma AreCongruentPieces.refl {m n : ℕ} (A : Finset (Fin m × Fin n)) :
    AreCongruentPieces A A :=
  ⟨RelIso.refl _, by ext p; simp only [Finset.mem_map_equiv]; rfl⟩

/-- Congruence of grid pieces is symmetric. -/
@[symm] lemma AreCongruentPieces.symm {m n : ℕ} {A B : Finset (Fin m × Fin n)}
    (h : AreCongruentPieces A B) : AreCongruentPieces B A := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, ?_⟩
  rw [← he, Finset.map_map]; convert Finset.map_refl
  exact Function.Embedding.ext fun p ↦ by simp

/-- Symmetry of `AreCongruentPieces` as an equivalence. -/
lemma areCongruentPieces_comm {m n : ℕ} {A B : Finset (Fin m × Fin n)} :
    AreCongruentPieces A B ↔ AreCongruentPieces B A :=
  ⟨AreCongruentPieces.symm, AreCongruentPieces.symm⟩

/-- Congruence of grid pieces is transitive. -/
@[trans] lemma AreCongruentPieces.trans {m n : ℕ} {A B C : Finset (Fin m × Fin n)}
    (hAB : AreCongruentPieces A B) (hBC : AreCongruentPieces B C) :
    AreCongruentPieces A C := by
  obtain ⟨e₁, he₁⟩ := hAB; obtain ⟨e₂, he₂⟩ := hBC
  exact ⟨e₁.trans e₂, by rw [← he₂, ← he₁, Finset.map_map]; congr 1⟩

/-- Congruent grid pieces have equal cardinality. -/
lemma card_eq_of_areCongruentPieces {m n : ℕ} {A B : Finset (Fin m × Fin n)}
    (h : AreCongruentPieces A B) : #A = #B := by
  obtain ⟨e, he⟩ := h
  simpa using congrArg Finset.card he

/-- A map $f : \mathbb{Z} \times \mathbb{Z} \to \mathbb{Z} \times \mathbb{Z}$ is a Euclidean
lattice rigid motion if it preserves squared Euclidean distances between all pairs of integer
lattice points. -/
@[expose] def IsLatticeRigidMotion (f : ℤ × ℤ → ℤ × ℤ) : Prop :=
  ∀ p q : ℤ × ℤ, (f p - f q).1 ^ 2 + (f p - f q).2 ^ 2 = (p - q).1 ^ 2 + (p - q).2 ^ 2

/-- Definitional unfolding of `IsLatticeRigidMotion`. -/
lemma isLatticeRigidMotion_def (f : ℤ × ℤ → ℤ × ℤ) :
    IsLatticeRigidMotion f ↔
      ∀ p q : ℤ × ℤ, (f p - f q).1 ^ 2 + (f p - f q).2 ^ 2 = (p - q).1 ^ 2 + (p - q).2 ^ 2 :=
  Iff.rfl

private lemma sq_add_sq_eq_one_iff {x y : ℤ} :
    x ^ 2 + y ^ 2 = 1 ↔
      ((x = 1 ∨ x = -1) ∧ y = 0) ∨ (x = 0 ∧ (y = 1 ∨ y = -1)) := by
  constructor
  · intro h
    have hx : -1 ≤ x ∧ x ≤ 1 := ⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg y]⟩
    have hy : -1 ≤ y ∧ y ≤ 1 := ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg x]⟩
    rcases (by omega : x = -1 ∨ x = 0 ∨ x = 1) with rfl | rfl | rfl <;>
      rcases (by omega : y = -1 ∨ y = 0 ∨ y = 1) with rfl | rfl | rfl <;> simp_all
  · rintro (⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩) <;> norm_num

private def signedScaleIso (s₁ s₂ : ℤ) : gridGraphZ2 ≃g gridGraphZ2 :=
  (if s₁ = 1 then RelIso.refl _ else gridReflectXIso).trans
    (if s₂ = 1 then RelIso.refl _ else gridReflectYIso)

private lemma signedScaleIso_apply {s₁ s₂ : ℤ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (p : ℤ × ℤ) : signedScaleIso s₁ s₂ p = (s₁ * p.1, s₂ * p.2) := by
  unfold signedScaleIso; rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp

private lemma common_adj_opposite_unique {x y : ℤ} {p : ℤ × ℤ}
    (h1 : gridGraphZ2.Adj (x + 1, y) p) (h2 : gridGraphZ2.Adj (x - 1, y) p) : p = (x, y) := by
  rw [gridGraphZ2_adj_iff] at h1 h2; ext <;> omega

private lemma common_adj_opposite_snd_unique {x y : ℤ} {p : ℤ × ℤ}
    (h1 : gridGraphZ2.Adj (x, y + 1) p) (h2 : gridGraphZ2.Adj (x, y - 1) p) : p = (x, y) := by
  rw [gridGraphZ2_adj_iff] at h1 h2; ext <;> omega

private lemma common_adj_diag {x y dx dy : ℤ} (hdx : dx = 1 ∨ dx = -1) (hdy : dy = 1 ∨ dy = -1)
    {p : ℤ × ℤ} (h1 : gridGraphZ2.Adj (x + dx, y) p) (h2 : gridGraphZ2.Adj (x, y + dy) p) :
    p = (x, y) ∨ p = (x + dx, y + dy) := by
  rw [gridGraphZ2_adj_iff] at h1 h2; simp only [Prod.ext_iff]
  rcases hdx with rfl | rfl <;> rcases hdy with rfl | rfl <;> omega

private def FixesStar (h : gridGraphZ2 ≃g gridGraphZ2) (p : ℤ × ℤ) : Prop :=
  h p = p ∧ h (p.1 + 1, p.2) = (p.1 + 1, p.2) ∧ h (p.1 - 1, p.2) = (p.1 - 1, p.2) ∧
    h (p.1, p.2 + 1) = (p.1, p.2 + 1) ∧ h (p.1, p.2 - 1) = (p.1, p.2 - 1)

private lemma fix_diag_of_fixes {h : gridGraphZ2 ≃g gridGraphZ2} {x y dx dy : ℤ}
    (hdx : dx = 1 ∨ dx = -1) (hdy : dy = 1 ∨ dy = -1) (h0 : h (x, y) = (x, y))
    (h1 : h (x + dx, y) = (x + dx, y)) (h2 : h (x, y + dy) = (x, y + dy)) :
    h (x + dx, y + dy) = (x + dx, y + dy) := by
  have hadj1 : gridGraphZ2.Adj (x + dx, y) (h (x + dx, y + dy)) := by
    rw [← h1, h.map_rel_iff, gridGraphZ2_adj]; rcases hdy with rfl | rfl <;> omega
  have hadj2 : gridGraphZ2.Adj (x, y + dy) (h (x + dx, y + dy)) := by
    rw [← h2, h.map_rel_iff, gridGraphZ2_adj]; rcases hdx with rfl | rfl <;> omega
  refine (common_adj_diag hdx hdy hadj1 hadj2).resolve_left fun heq ↦ ?_
  have := congrArg Prod.fst (h.injective (heq.trans h0.symm))
  rcases hdx with rfl | rfl <;> omega

private lemma grid_neighbors_cases (p w : ℤ × ℤ) (hadj : gridGraphZ2.Adj p w) :
    w = (p.1 + 1, p.2) ∨ w = (p.1 - 1, p.2) ∨ w = (p.1, p.2 + 1) ∨ w = (p.1, p.2 - 1) :=
  mem_gridNeighbors_iff.mp (mem_gridNeighbors.mpr hadj)

private lemma fix_fourth_neighbor {h : gridGraphZ2 ≃g gridGraphZ2} {p q₁ q₂ q₃ q₄ : ℤ × ℤ}
    (hp : h p = p)
    (hlist : ∀ w, gridGraphZ2.Adj p w → w = q₁ ∨ w = q₂ ∨ w = q₃ ∨ w = q₄)
    (hadj₄ : gridGraphZ2.Adj p q₄)
    (hne1 : q₄ ≠ q₁) (hne2 : q₄ ≠ q₂) (hne3 : q₄ ≠ q₃)
    (hq₁ : h q₁ = q₁) (hq₂ : h q₂ = q₂) (hq₃ : h q₃ = q₃) :
    h q₄ = q₄ := by
  have hadj' : gridGraphZ2.Adj p (h q₄) := by rw [← hp, h.map_rel_iff]; exact hadj₄
  rcases hlist (h q₄) hadj' with heq | heq | heq | heq
  · exact False.elim (hne1 (h.injective (heq.trans hq₁.symm)))
  · exact False.elim (hne2 (h.injective (heq.trans hq₂.symm)))
  · exact False.elim (hne3 (h.injective (heq.trans hq₃.symm)))
  · exact heq

private lemma fixesStar_step_right {h : gridGraphZ2 ≃g gridGraphZ2} {x y : ℤ}
    (hs : FixesStar h (x, y)) : FixesStar h (x + 1, y) := by
  rcases hs with ⟨h0, hr, _, hu, hd⟩
  have h_up := fix_diag_of_fixes (Or.inl rfl) (Or.inl rfl) h0 hr hu
  have h_dn : h (x + 1, y - 1) = (x + 1, y - 1) := by
    simpa [sub_eq_add_neg] using fix_diag_of_fixes (Or.inl rfl) (Or.inr rfl) h0 hr
      (by simpa [sub_eq_add_neg] using hd)
  have h_le : h (x + 1 - 1, y) = (x + 1 - 1, y) := by simpa using h0
  refine ⟨hr, ?_, h_le, h_up, h_dn⟩
  exact fix_fourth_neighbor hr
    (fun w hw ↦ by
      rcases grid_neighbors_cases (x + 1, y) w hw with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl)))
    (gridGraphZ2_adj_add_one_fst (x + 1) y)
    (by intro hc; have := congrArg Prod.fst hc; omega)
    (by intro hc; have := congrArg Prod.fst hc; omega)
    (by intro hc; have := congrArg Prod.fst hc; omega)
    h_le h_up h_dn

private lemma fixesStar_conj_reflectX {h : gridGraphZ2 ≃g gridGraphZ2} {x y : ℤ} :
    FixesStar (gridReflectXIso.trans (h.trans gridReflectXIso)) (-x, y) ↔ FixesStar h (x, y) := by
  have e1 : -(-x + 1) = x - 1 := by ring
  have e2 : -(-x - 1) = x + 1 := by ring
  simp only [FixesStar, RelIso.trans_apply, gridReflectXIso_apply, e1, e2, neg_neg, Prod.ext_iff,
    neg_eq_iff_eq_neg]
  tauto

private lemma fixesStar_step_left {h : gridGraphZ2 ≃g gridGraphZ2} {x y : ℤ}
    (hs : FixesStar h (x, y)) : FixesStar h (x - 1, y) := by
  rw [← fixesStar_conj_reflectX, neg_sub]
  have hstep := fixesStar_step_right (fixesStar_conj_reflectX.mpr hs)
  rwa [show -x + 1 = 1 - x by ring] at hstep

private lemma fixesStar_conj_swap {h : gridGraphZ2 ≃g gridGraphZ2} {x y : ℤ} :
    FixesStar (gridSwapIso.trans (h.trans gridSwapIso)) (y, x) ↔ FixesStar h (x, y) := by
  simp only [FixesStar, RelIso.trans_apply, gridSwapIso_apply, Prod.swap_prod_mk, Prod.ext_iff]
  tauto

private lemma fixesStar_origin {h : gridGraphZ2 ≃g gridGraphZ2}
    (h00 : h (0, 0) = (0, 0)) (h10 : h (1, 0) = (1, 0)) (h01 : h (0, 1) = (0, 1)) :
    FixesStar h (0, 0) := by
  have hadj_dn : gridGraphZ2.Adj (0, 0) (h (0, -1)) := by
    rw [← h00, h.map_rel_iff, gridGraphZ2_adj]; omega
  have h0m1 : h (0, -1) = (0, -1) := by
    rcases grid_neighbors_cases (0, 0) (h (0, -1)) hadj_dn with heq | heq | heq | heq
    · exfalso
      have heq' : h (0, -1) = (1, 0) := by simpa using heq
      have := congrArg Prod.snd (h.injective (heq'.trans h10.symm)); omega
    · exfalso
      have hm1 : h (0, -1) = (-1, 0) := by simpa using heq
      have hadj1 : gridGraphZ2.Adj (1, 0) (h (1, -1)) := by
        rw [← h10, h.map_rel_iff, gridGraphZ2_adj]; omega
      have hadj2 : gridGraphZ2.Adj (-1, 0) (h (1, -1)) := by
        rw [← hm1, h.map_rel_iff, gridGraphZ2_adj]; omega
      have hcoll := common_adj_opposite_unique (x := 0) (y := 0)
        (by simpa using hadj1) (by simpa using hadj2)
      have := congrArg Prod.fst (h.injective (hcoll.trans h00.symm)); omega
    · exfalso
      have heq' : h (0, -1) = (0, 1) := by simpa using heq
      have := congrArg Prod.snd (h.injective (heq'.trans h01.symm)); omega
    · simpa using heq
  have hm10 : h (-1, 0) = (-1, 0) :=
    fix_fourth_neighbor h00
      (fun w hw ↦ by
        rcases grid_neighbors_cases (0, 0) w hw with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl)))
      (by rw [gridGraphZ2_adj]; omega)
      (by decide) (by decide) (by decide) h10 h01 h0m1
  simpa [FixesStar] using ⟨h00, h10, hm10, h01, h0m1⟩

private lemma gridGraphZ2_iso_eq_id_of_fixes_basis (h : gridGraphZ2 ≃g gridGraphZ2)
    (h00 : h (0, 0) = (0, 0)) (h10 : h (1, 0) = (1, 0)) (h01 : h (0, 1) = (0, 1)) :
    ∀ p : ℤ × ℤ, h p = p := by
  have hline : ∀ (f : gridGraphZ2 ≃g gridGraphZ2) (y : ℤ), FixesStar f (0, y) →
      ∀ x : ℤ, FixesStar f (x, y) := by
    intro f y h0 x
    rcases Int.eq_nat_or_neg x with ⟨k, rfl | rfl⟩
    · induction k with
      | zero => exact h0
      | succ k ih => simpa [Nat.cast_add, Nat.cast_one] using fixesStar_step_right ih
    · induction k with
      | zero => simpa using h0
      | succ k ih =>
        have heq : (-(k : ℤ) - 1 : ℤ) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
        simpa [heq] using fixesStar_step_left ih
  intro ⟨x, y⟩
  have hx0 := hline h 0 (fixesStar_origin h00 h10 h01) x
  have hxy := hline (gridSwapIso.trans (h.trans gridSwapIso)) x (fixesStar_conj_swap.mpr hx0) y
  exact (fixesStar_conj_swap.mp hxy).1

/-- **Automorphism Classification for `gridGraphZ2`**: every graph automorphism of
`Combinatorics.Grid.gridGraphZ2` belongs to the $8$-element dihedral group generated by coordinate
reflections and swap, followed by an integer lattice translation. -/
theorem gridGraphZ2_iso_classification (e : gridGraphZ2 ≃g gridGraphZ2) :
    ∃ a b : ℤ, ∃ s₁ s₂ : ℤ, (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
      ((∀ p : ℤ × ℤ, e p = (s₁ * p.1 + a, s₂ * p.2 + b)) ∨
        (∀ p : ℤ × ℤ, e p = (s₁ * p.2 + a, s₂ * p.1 + b))) := by
  let a := (e (0, 0)).1; let b := (e (0, 0)).2
  let g : gridGraphZ2 ≃g gridGraphZ2 := e.trans (gridTranslateIso (-a, -b))
  have hg00 : g (0, 0) = (0, 0) := by ext <;> simp [g, a, b]
  have hadj10 : gridGraphZ2.Adj (0, 0) (g (1, 0)) := by
    rw [← hg00, g.map_rel_iff, gridGraphZ2_adj]; omega
  have hadj01 : gridGraphZ2.Adj (0, 0) (g (0, 1)) := by
    rw [← hg00, g.map_rel_iff, gridGraphZ2_adj]; omega
  have h11_1 : gridGraphZ2.Adj (g (1, 0)) (g (1, 1)) := by
    rw [g.map_rel_iff, gridGraphZ2_adj]; omega
  have h11_2 : gridGraphZ2.Adj (g (0, 1)) (g (1, 1)) := by
    rw [g.map_rel_iff, gridGraphZ2_adj]; omega
  have h11_ne : g (1, 1) ≠ (0, 0) := fun hc ↦ by
    have := congrArg Prod.fst (g.injective (hc.trans hg00.symm)); omega
  have h10_ne_01 : g (1, 0) ≠ g (0, 1) := fun hc ↦ by
    have := congrArg Prod.fst (g.injective hc); omega
  have hunit : ∀ q : ℤ × ℤ, gridGraphZ2.Adj (0, 0) q →
      (∃ s : ℤ, (s = 1 ∨ s = -1) ∧ q = (s, 0)) ∨ (∃ s : ℤ, (s = 1 ∨ s = -1) ∧ q = (0, s)) := by
    intro q hq; rcases grid_neighbors_cases (0, 0) q hq with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨1, Or.inl rfl, rfl⟩
    · exact Or.inl ⟨-1, Or.inr rfl, rfl⟩
    · exact Or.inr ⟨1, Or.inl rfl, rfl⟩
    · exact Or.inr ⟨-1, Or.inr rfl, rfl⟩
  rcases hunit (g (1, 0)) hadj10 with ⟨s₁, hs₁, hg10⟩ | ⟨s₂, hs₂, hg10⟩
  · rcases hunit (g (0, 1)) hadj01 with ⟨t, ht, hg01⟩ | ⟨s₂, hs₂, hg01⟩
    · exfalso; rcases hs₁ with rfl | rfl <;> rcases ht with rfl | rfl
      · exact h10_ne_01 (hg10.trans hg01.symm)
      · rw [hg10] at h11_1; rw [hg01] at h11_2
        exact h11_ne (common_adj_opposite_unique (x := 0) (y := 0)
          (by simpa using h11_1) (by simpa using h11_2))
      · rw [hg10] at h11_1; rw [hg01] at h11_2
        exact h11_ne (common_adj_opposite_unique (x := 0) (y := 0)
          (by simpa using h11_2) (by simpa using h11_1))
      · exact h10_ne_01 (hg10.trans hg01.symm)
    · refine ⟨a, b, s₁, s₂, hs₁, hs₂, Or.inl fun p ↦ ?_⟩
      let h : gridGraphZ2 ≃g gridGraphZ2 := g.trans (signedScaleIso s₁ s₂)
      have hsq1 : s₁ * s₁ = 1 := by rcases hs₁ with rfl | rfl <;> rfl
      have hsq2 : s₂ * s₂ = 1 := by rcases hs₂ with rfl | rfl <;> rfl
      have hid := gridGraphZ2_iso_eq_id_of_fixes_basis h
        (by simp [h, hg00, signedScaleIso_apply hs₁ hs₂])
        (by simp [h, hg10, signedScaleIso_apply hs₁ hs₂, hsq1])
        (by simp [h, hg01, signedScaleIso_apply hs₁ hs₂, hsq2]) p
      have hgp : g p = (s₁ * p.1, s₂ * p.2) := by
        simpa [h, signedScaleIso_apply hs₁ hs₂, ← mul_assoc, hsq1, hsq2] using
          congrArg (signedScaleIso s₁ s₂) hid
      have hep : e p - (a, b) = (s₁ * p.1, s₂ * p.2) := by simpa [g, sub_eq_add_neg] using hgp
      ext <;> [have := congrArg Prod.fst hep; have := congrArg Prod.snd hep] <;>
        simp only [Prod.fst_sub, Prod.snd_sub] at this <;> omega
  · rcases hunit (g (0, 1)) hadj01 with ⟨s₁, hs₁, hg01⟩ | ⟨t, ht, hg01⟩
    · refine ⟨a, b, s₁, s₂, hs₁, hs₂, Or.inr fun p ↦ ?_⟩
      let h : gridGraphZ2 ≃g gridGraphZ2 := (g.trans gridSwapIso).trans (signedScaleIso s₂ s₁)
      have hsq1 : s₁ * s₁ = 1 := by rcases hs₁ with rfl | rfl <;> rfl
      have hsq2 : s₂ * s₂ = 1 := by rcases hs₂ with rfl | rfl <;> rfl
      have hid := gridGraphZ2_iso_eq_id_of_fixes_basis h
        (by simp [h, hg00, signedScaleIso_apply hs₂ hs₁])
        (by simp [h, hg10, signedScaleIso_apply hs₂ hs₁, hsq2])
        (by simp [h, hg01, signedScaleIso_apply hs₂ hs₁, hsq1]) p
      have hgp : g p = (s₁ * p.2, s₂ * p.1) := by
        simpa [h, signedScaleIso_apply hs₂ hs₁, ← mul_assoc, hsq1, hsq2] using
          congrArg (fun q ↦ gridSwapIso (signedScaleIso s₂ s₁ q)) hid
      have hep : e p - (a, b) = (s₁ * p.2, s₂ * p.1) := by simpa [g, sub_eq_add_neg] using hgp
      ext <;> [have := congrArg Prod.fst hep; have := congrArg Prod.snd hep] <;>
        simp only [Prod.fst_sub, Prod.snd_sub] at this <;> omega
    · exfalso; rcases hs₂ with rfl | rfl <;> rcases ht with rfl | rfl
      · exact h10_ne_01 (hg10.trans hg01.symm)
      · rw [hg10] at h11_1; rw [hg01] at h11_2
        exact h11_ne (common_adj_opposite_snd_unique (x := 0) (y := 0)
          (by simpa using h11_1) (by simpa using h11_2))
      · rw [hg10] at h11_1; rw [hg01] at h11_2
        exact h11_ne (common_adj_opposite_snd_unique (x := 0) (y := 0)
          (by simpa using h11_2) (by simpa using h11_1))
      · exact h10_ne_01 (hg10.trans hg01.symm)

/-- **Classification of Euclidean Lattice Rigid Motions**: a map
$f : \mathbb{Z} \times \mathbb{Z} \to \mathbb{Z} \times \mathbb{Z}$ preserves squared Euclidean
distance if and only if it belongs to the $8$-element dihedral group of signed coordinate
permutations plus an integer translation. -/
theorem isLatticeRigidMotion_iff_dihedral_translation (f : ℤ × ℤ → ℤ × ℤ) :
    IsLatticeRigidMotion f ↔
      ∃ a b : ℤ, ∃ s₁ s₂ : ℤ, (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
        ((∀ p : ℤ × ℤ, f p = (s₁ * p.1 + a, s₂ * p.2 + b)) ∨
          (∀ p : ℤ × ℤ, f p = (s₁ * p.2 + a, s₂ * p.1 + b))) := by
  constructor
  · intro hf
    let a := (f (0, 0)).1; let b := (f (0, 0)).2
    let g : ℤ × ℤ → ℤ × ℤ := fun p ↦ f p - f (0, 0)
    have hnorm : ∀ p, (g p).1 ^ 2 + (g p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := fun p ↦ by
      simpa [g] using hf p (0, 0)
    have hdist : ∀ p q, (g p - g q).1 ^ 2 + (g p - g q).2 ^ 2 = (p - q).1 ^ 2 + (p - q).2 ^ 2 := by
      intro p q; rw [show g p - g q = f p - f q by simp [g]]; exact hf p q
    have hdot : ∀ p u, (g p).1 * (g u).1 + (g p).2 * (g u).2 = p.1 * u.1 + p.2 * u.2 := by
      intro p u; have h1 := hnorm p; have h2 := hnorm u; have h3 := hdist p u
      simp only [Prod.fst_sub, Prod.snd_sub] at h3; linarith
    have hu1 : (g (1, 0)).1 ^ 2 + (g (1, 0)).2 ^ 2 = 1 := by simpa using hnorm (1, 0)
    have hu2 : (g (0, 1)).1 ^ 2 + (g (0, 1)).2 ^ 2 = 1 := by simpa using hnorm (0, 1)
    have horth : (g (0, 1)).1 * (g (1, 0)).1 + (g (0, 1)).2 * (g (1, 0)).2 = 0 := by
      simpa using hdot (0, 1) (1, 0)
    rcases sq_add_sq_eq_one_iff.mp hu1 with ⟨hs₁, hy1⟩ | ⟨hx1, hs₂⟩
    · rcases sq_add_sq_eq_one_iff.mp hu2 with ⟨hs₂, hy2⟩ | ⟨hx2, hs₂⟩
      · exfalso; rw [hy1, hy2] at horth; rcases hs₁ with h1 | h1 <;> rcases hs₂ with h2 | h2 <;>
          rw [h1, h2] at horth <;> omega
      · refine ⟨a, b, (g (1, 0)).1, (g (0, 1)).2, hs₁, hs₂, Or.inl fun p ↦ ?_⟩
        have hd1 : (g p).1 * (g (1, 0)).1 = p.1 := by simpa [hy1] using hdot p (1, 0)
        have hd2 : (g p).2 * (g (0, 1)).2 = p.2 := by simpa [hx2] using hdot p (0, 1)
        have hgp1 : (g p).1 = (g (1, 0)).1 * p.1 := by
          rcases hs₁ with h1 | h1 <;> rw [h1] at hd1 ⊢ <;> omega
        have hgp2 : (g p).2 = (g (0, 1)).2 * p.2 := by
          rcases hs₂ with h2 | h2 <;> rw [h2] at hd2 ⊢ <;> omega
        ext <;> simp only [g, a, b, Prod.fst_sub, Prod.snd_sub] at hgp1 hgp2 ⊢ <;> omega
    · rcases sq_add_sq_eq_one_iff.mp hu2 with ⟨hs₁, hy2⟩ | ⟨hx2, ht⟩
      · refine ⟨a, b, (g (0, 1)).1, (g (1, 0)).2, hs₁, hs₂, Or.inr fun p ↦ ?_⟩
        have hd1 : (g p).2 * (g (1, 0)).2 = p.1 := by simpa [hx1] using hdot p (1, 0)
        have hd2 : (g p).1 * (g (0, 1)).1 = p.2 := by simpa [hy2] using hdot p (0, 1)
        have hgp2 : (g p).2 = (g (1, 0)).2 * p.1 := by
          rcases hs₂ with h2 | h2 <;> rw [h2] at hd1 ⊢ <;> omega
        have hgp1 : (g p).1 = (g (0, 1)).1 * p.2 := by
          rcases hs₁ with h1 | h1 <;> rw [h1] at hd2 ⊢ <;> omega
        ext <;> simp only [g, a, b, Prod.fst_sub, Prod.snd_sub] at hgp1 hgp2 ⊢ <;> omega
      · exfalso; rw [hx1, hx2] at horth; rcases hs₂ with h2 | h2 <;> rcases ht with h1 | h1 <;>
          rw [h1, h2] at horth <;> omega
  · rintro ⟨a, b, s₁, s₂, hs₁, hs₂, hf | hf⟩ p q <;>
      (rw [hf p, hf q]; simp only [Prod.fst_sub, Prod.snd_sub];
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> ring)

private lemma exists_gridGraphZ2_iso_of_latticeRigidMotion {f : ℤ × ℤ → ℤ × ℤ}
    (hf : IsLatticeRigidMotion f) :
    ∃ e : gridGraphZ2 ≃g gridGraphZ2, ∀ p : ℤ × ℤ, e p = f p := by
  obtain ⟨a, b, s₁, s₂, hs₁, hs₂, hform | hform⟩ :=
    (isLatticeRigidMotion_iff_dihedral_translation f).mp hf
  · refine ⟨(signedScaleIso s₁ s₂).trans (gridTranslateIso (a, b)), fun p ↦ ?_⟩
    rw [RelIso.trans_apply, gridTranslateIso_apply, signedScaleIso_apply hs₁ hs₂, hform p]; rfl
  · refine ⟨(gridSwapIso.trans (signedScaleIso s₁ s₂)).trans (gridTranslateIso (a, b)), fun p ↦ ?_⟩
    rw [RelIso.trans_apply, RelIso.trans_apply, gridTranslateIso_apply,
      signedScaleIso_apply hs₁ hs₂, gridSwapIso_apply, hform p]; rfl

/-- Graph-automorphism congruence of planar grid pieces is equivalent to congruence under a
Euclidean lattice rigid motion of $\mathbb{Z} \times \mathbb{Z}$. -/
theorem areCongruentPieces_iff_latticeRigidMotion {m n : ℕ}
    {A B : Finset (Fin m × Fin n)} :
    AreCongruentPieces A B ↔
      ∃ f : ℤ × ℤ → ℤ × ℤ, IsLatticeRigidMotion f ∧ (embedCells A).image f = embedCells B := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, (isLatticeRigidMotion_iff_dihedral_translation e).mpr
      (gridGraphZ2_iso_classification e), ?_⟩
    rw [← he, Finset.map_eq_image]; rfl
  · rintro ⟨f, hf, himg⟩
    obtain ⟨e, he⟩ := exists_gridGraphZ2_iso_of_latticeRigidMotion hf
    refine ⟨e, ?_⟩
    rw [Finset.map_eq_image]
    have hfun : (e.toEquiv.toEmbedding : ℤ × ℤ → ℤ × ℤ) = f := funext he
    rwa [hfun]

end LatticeCongruence

section CongruentGridCuts

/-- An unordered pair $P = \{A, B\}$ of cell subsets of $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$ is
a congruent grid cut if $A$ and $B$ partition the grid into two connected, congruent pieces. -/
@[expose] def IsCongruentGridCut (m n : ℕ) (P : Sym2 (Finset (Fin m × Fin n))) : Prop :=
  ∃ A B : Finset (Fin m × Fin n),
    P = s(A, B) ∧ Disjoint A B ∧ A ∪ B = Finset.univ ∧
      ((rectGridGraph m n).induce (A : Set (Fin m × Fin n))).Connected ∧
      ((rectGridGraph m n).induce (B : Set (Fin m × Fin n))).Connected ∧
      AreCongruentPieces A B

/-- Definitional unfolding of `IsCongruentGridCut`. -/
lemma isCongruentGridCut_def (m n : ℕ) (P : Sym2 (Finset (Fin m × Fin n))) :
    IsCongruentGridCut m n P ↔
      ∃ A B : Finset (Fin m × Fin n),
        P = s(A, B) ∧ Disjoint A B ∧ A ∪ B = Finset.univ ∧
          ((rectGridGraph m n).induce (A : Set (Fin m × Fin n))).Connected ∧
          ((rectGridGraph m n).induce (B : Set (Fin m × Fin n))).Connected ∧
          AreCongruentPieces A B := Iff.rfl

/-- Logical characterization of `IsCongruentGridCut` on an explicit unordered pair `s(A, B)`. -/
lemma isCongruentGridCut_pair_iff {m n : ℕ} {A B : Finset (Fin m × Fin n)} :
    IsCongruentGridCut m n s(A, B) ↔
      Disjoint A B ∧ A ∪ B = Finset.univ ∧
        ((rectGridGraph m n).induce (A : Set (Fin m × Fin n))).Connected ∧
        ((rectGridGraph m n).induce (B : Set (Fin m × Fin n))).Connected ∧
        AreCongruentPieces A B := by
  constructor
  · rintro ⟨A₁, B₁, heq, hdisj, huniv, hconnA, hconnB, hcong⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hdisj, huniv, hconnA, hconnB, hcong⟩
    · exact ⟨hdisj.symm, Finset.union_comm B A ▸ huniv, hconnB, hconnA, hcong.symm⟩
  · rintro ⟨hdisj, huniv, hconnA, hconnB, hcong⟩
    exact ⟨A, B, rfl, hdisj, huniv, hconnA, hconnB, hcong⟩

/-- The `Finset` of all unordered partitions of the $m \times n$ grid into two connected, congruent
pieces. -/
noncomputable def congruentGridCuts (m n : ℕ) : Finset (Sym2 (Finset (Fin m × Fin n))) := by
  classical
  exact Finset.univ.filter (IsCongruentGridCut m n)

/-- Membership in `congruentGridCuts` is equivalent to `IsCongruentGridCut`. -/
@[simp, grind =] lemma mem_congruentGridCuts {m n : ℕ} {P : Sym2 (Finset (Fin m × Fin n))} :
    P ∈ congruentGridCuts m n ↔ IsCongruentGridCut m n P := by
  unfold congruentGridCuts; classical simp

/-- The number of ways of cutting an $m \times n$ grid into two connected, congruent pieces (as
unordered partitions of the labeled grid). -/
noncomputable def congruentCutCount (m n : ℕ) : ℕ := #(congruentGridCuts m n)

/-- Definitional unfolding of `congruentCutCount`. -/
lemma congruentCutCount_def (m n : ℕ) : congruentCutCount m n = #(congruentGridCuts m n) := by rfl

/-- An $m \times 0$ grid has no congruent connected cuts because its cell set is empty. -/
@[simp, grind =] lemma congruentCutCount_zero_right (m : ℕ) : congruentCutCount m 0 = 0 := by
  rw [congruentCutCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hP; obtain ⟨_, _, _, _, _, hA, _, _⟩ := mem_congruentGridCuts.mp hP
  obtain ⟨⟨u, _⟩⟩ := hA.nonempty; exact Fin.elim0 u.2

/-- A $0 \times n$ grid has no congruent connected cuts because its cell set is empty. -/
@[simp, grind =] lemma congruentCutCount_zero_left (n : ℕ) : congruentCutCount 0 n = 0 := by
  rw [congruentCutCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hP; obtain ⟨_, _, _, _, _, hA, _, _⟩ := mem_congruentGridCuts.mp hP
  obtain ⟨⟨u, _⟩⟩ := hA.nonempty; exact Fin.elim0 u.1

/-- Horizontal reflection $(i, j) \mapsto (i, j.\mathrm{rev})$ of the $m \times n$ grid as a graph
automorphism of `Combinatorics.Grid.rectGridGraph`. -/
@[expose] def rectFlipHIso (m n : ℕ) : rectGridGraph m n ≃g rectGridGraph m n where
  toFun u := (u.1, u.2.rev)
  invFun u := (u.1, u.2.rev)
  left_inv u := by simp
  right_inv u := by simp
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, rectGridGraph_adj, rectGridDist_def, Fin.val_rev]
    have := u.2.isLt; have := v.2.isLt; omega

/-- Underlying map of `rectFlipHIso`. -/
lemma rectFlipHIso_def (m n : ℕ) :
    (rectFlipHIso m n : Fin m × Fin n → Fin m × Fin n) = fun u ↦ (u.1, u.2.rev) := rfl
/-- Coordinate action of `rectFlipHIso`. -/
@[simp, grind =] lemma rectFlipHIso_apply {m n : ℕ} (u : Fin m × Fin n) :
    rectFlipHIso m n u = (u.1, u.2.rev) := rfl
/-- Inverse coordinate action of `rectFlipHIso`. -/
@[simp, grind =] lemma rectFlipHIso_symm_apply {m n : ℕ} (u : Fin m × Fin n) :
    (rectFlipHIso m n).symm u = (u.1, u.2.rev) := rfl

/-- Vertical reflection $(i, j) \mapsto (i.\mathrm{rev}, j)$ of the $m \times n$ grid as a graph
automorphism of `Combinatorics.Grid.rectGridGraph`. -/
@[expose] def rectFlipVIso (m n : ℕ) : rectGridGraph m n ≃g rectGridGraph m n where
  toFun u := (u.1.rev, u.2)
  invFun u := (u.1.rev, u.2)
  left_inv u := by simp
  right_inv u := by simp
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, rectGridGraph_adj, rectGridDist_def, Fin.val_rev]
    have := u.1.isLt; have := v.1.isLt; omega

/-- Underlying map of `rectFlipVIso`. -/
lemma rectFlipVIso_def (m n : ℕ) :
    (rectFlipVIso m n : Fin m × Fin n → Fin m × Fin n) = fun u ↦ (u.1.rev, u.2) := rfl
/-- Coordinate action of `rectFlipVIso`. -/
@[simp, grind =] lemma rectFlipVIso_apply {m n : ℕ} (u : Fin m × Fin n) :
    rectFlipVIso m n u = (u.1.rev, u.2) := rfl
/-- Inverse coordinate action of `rectFlipVIso`. -/
@[simp, grind =] lemma rectFlipVIso_symm_apply {m n : ℕ} (u : Fin m × Fin n) :
    (rectFlipVIso m n).symm u = (u.1.rev, u.2) := rfl

/-- Central $180^\circ$ rotation $(i, j) \mapsto (i.\mathrm{rev}, j.\mathrm{rev})$ of the
$m \times n$ grid as a graph automorphism of `Combinatorics.Grid.rectGridGraph`. -/
@[expose] def rectRot180Iso (m n : ℕ) : rectGridGraph m n ≃g rectGridGraph m n where
  toFun u := (u.1.rev, u.2.rev)
  invFun u := (u.1.rev, u.2.rev)
  left_inv u := by simp
  right_inv u := by simp
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, rectGridGraph_adj, rectGridDist_def, Fin.val_rev]
    have := u.1.isLt; have := v.1.isLt; have := u.2.isLt; have := v.2.isLt; omega

/-- Underlying map of `rectRot180Iso`. -/
lemma rectRot180Iso_def (m n : ℕ) :
    (rectRot180Iso m n : Fin m × Fin n → Fin m × Fin n) = fun u ↦ (u.1.rev, u.2.rev) := rfl

/-- Coordinate action of `rectRot180Iso`. -/
@[simp, grind =] lemma rectRot180Iso_apply {m n : ℕ} (u : Fin m × Fin n) :
    rectRot180Iso m n u = (u.1.rev, u.2.rev) := rfl

/-- Inverse coordinate action of `rectRot180Iso`. -/
@[simp, grind =] lemma rectRot180Iso_symm_apply {m n : ℕ} (u : Fin m × Fin n) :
    (rectRot180Iso m n).symm u = (u.1.rev, u.2.rev) := rfl

private lemma rectFlipH_trans_self (m n : ℕ) :
    (rectFlipHIso m n).trans (rectFlipHIso m n) = RelIso.refl _ := RelIso.ext fun u ↦ by simp
private lemma rectFlipV_trans_self (m n : ℕ) :
    (rectFlipVIso m n).trans (rectFlipVIso m n) = RelIso.refl _ := RelIso.ext fun u ↦ by simp
private lemma rectRot180_trans_self (m n : ℕ) :
    (rectRot180Iso m n).trans (rectRot180Iso m n) = RelIso.refl _ := RelIso.ext fun u ↦ by simp
private lemma rectFlipH_trans_rectFlipV (m n : ℕ) :
    (rectFlipHIso m n).trans (rectFlipVIso m n) = rectRot180Iso m n := RelIso.ext fun u ↦ by simp
private lemma rectFlipV_trans_rectFlipH (m n : ℕ) :
    (rectFlipVIso m n).trans (rectFlipHIso m n) = rectRot180Iso m n := RelIso.ext fun u ↦ by simp
private lemma rectFlipH_trans_rectRot180 (m n : ℕ) :
    (rectFlipHIso m n).trans (rectRot180Iso m n) = rectFlipVIso m n := RelIso.ext fun u ↦ by simp
private lemma rectRot180_trans_rectFlipH (m n : ℕ) :
    (rectRot180Iso m n).trans (rectFlipHIso m n) = rectFlipVIso m n := RelIso.ext fun u ↦ by simp
private lemma rectFlipV_trans_rectRot180 (m n : ℕ) :
    (rectFlipVIso m n).trans (rectRot180Iso m n) = rectFlipHIso m n := RelIso.ext fun u ↦ by simp
private lemma rectRot180_trans_rectFlipV (m n : ℕ) :
    (rectRot180Iso m n).trans (rectFlipVIso m n) = rectFlipHIso m n := RelIso.ext fun u ↦ by simp

/-- Induced action of a grid automorphism $\sigma$ on unordered pairs of cell sets. -/
@[expose] def mapCutIso {m n : ℕ} (σ : rectGridGraph m n ≃g rectGridGraph m n)
    (P : Sym2 (Finset (Fin m × Fin n))) : Sym2 (Finset (Fin m × Fin n)) :=
  Sym2.map (fun S ↦ S.map σ.toEquiv.toEmbedding) P

/-- Definitional unfolding of `mapCutIso`. -/
lemma mapCutIso_def {m n : ℕ} (σ : rectGridGraph m n ≃g rectGridGraph m n)
    (P : Sym2 (Finset (Fin m × Fin n))) :
    mapCutIso σ P = Sym2.map (fun S ↦ S.map σ.toEquiv.toEmbedding) P := rfl

/-- Action of `mapCutIso` on an explicit unordered pair `s(A, B)`. -/
@[simp, grind =] lemma mapCutIso_mk {m n : ℕ} (σ : rectGridGraph m n ≃g rectGridGraph m n)
    (A B : Finset (Fin m × Fin n)) :
    mapCutIso σ s(A, B) = s(A.map σ.toEquiv.toEmbedding, B.map σ.toEquiv.toEmbedding) := rfl

/-- Identity automorphism acts trivially via `mapCutIso`. -/
@[simp, grind =] lemma mapCutIso_refl {m n : ℕ} (P : Sym2 (Finset (Fin m × Fin n))) :
    mapCutIso (RelIso.refl _) P = P := by
  induction P using Sym2.ind with
  | _ A B => simp only [mapCutIso_mk]; congr 1 <;> (ext u; simp only [Finset.mem_map_equiv]; rfl)

/-- Composition law for `mapCutIso` under `RelIso.trans`. -/
@[simp, grind =] lemma mapCutIso_trans {m n : ℕ} (σ₁ σ₂ : rectGridGraph m n ≃g rectGridGraph m n)
    (P : Sym2 (Finset (Fin m × Fin n))) :
    mapCutIso σ₂ (mapCutIso σ₁ P) = mapCutIso (σ₁.trans σ₂) P := by
  induction P using Sym2.ind with
  | _ A B => simp only [mapCutIso_mk]; congr 1 <;> (ext u; simp only [Finset.mem_map_equiv]; rfl)

/-- Inverse cancellation for `mapCutIso`. -/
@[grind =] lemma mapCutIso_symm_apply {m n : ℕ}
    (σ : rectGridGraph m n ≃g rectGridGraph m n) (P : Sym2 (Finset (Fin m × Fin n))) :
    mapCutIso σ.symm (mapCutIso σ P) = P := by
  rw [mapCutIso_trans, RelIso.self_trans_symm, mapCutIso_refl]

/-- Forward-after-inverse cancellation for `mapCutIso`. -/
@[grind =] lemma mapCutIso_apply_symm {m n : ℕ}
    (σ : rectGridGraph m n ≃g rectGridGraph m n) (P : Sym2 (Finset (Fin m × Fin n))) :
    mapCutIso σ (mapCutIso σ.symm P) = P := by
  rw [mapCutIso_trans, RelIso.symm_trans_self, mapCutIso_refl]

private lemma rectFlipHIso_lift {m n : ℕ} :
    ∃ e : gridGraphZ2 ≃g gridGraphZ2, ∀ u : Fin m × Fin n,
      e (rectGridToZ2Embedding m n u) = rectGridToZ2Embedding m n (rectFlipHIso m n u) := by
  refine ⟨gridReflectYIso.trans (gridTranslateIso (0, (n : ℤ) - 1)), fun u ↦ ?_⟩
  ext <;> simp only [RelIso.trans_apply, gridTranslateIso_apply, gridReflectYIso_apply,
    rectGridToZ2Embedding_apply, rectFlipHIso_apply, Prod.fst_add, Prod.snd_add, Fin.val_rev]
  · omega
  · have := u.2.isLt; omega

private lemma rectFlipVIso_lift {m n : ℕ} :
    ∃ e : gridGraphZ2 ≃g gridGraphZ2, ∀ u : Fin m × Fin n,
      e (rectGridToZ2Embedding m n u) = rectGridToZ2Embedding m n (rectFlipVIso m n u) := by
  refine ⟨gridReflectXIso.trans (gridTranslateIso ((m : ℤ) - 1, 0)), fun u ↦ ?_⟩
  ext <;> simp only [RelIso.trans_apply, gridTranslateIso_apply, gridReflectXIso_apply,
    rectGridToZ2Embedding_apply, rectFlipVIso_apply, Prod.fst_add, Prod.snd_add, Fin.val_rev]
  · have := u.1.isLt; omega
  · omega

/-- Central $180^\circ$ rotation `rectRot180Iso` lifts to central inversion plus translation on
`Combinatorics.Grid.gridGraphZ2`. -/
lemma rectRot180Iso_lift {m n : ℕ} :
    ∃ e : gridGraphZ2 ≃g gridGraphZ2, ∀ u : Fin m × Fin n,
      e (rectGridToZ2Embedding m n u) = rectGridToZ2Embedding m n (rectRot180Iso m n u) := by
  refine ⟨(gridReflectXIso.trans gridReflectYIso).trans
    (gridTranslateIso ((m : ℤ) - 1, (n : ℤ) - 1)), fun u ↦ ?_⟩
  ext <;> simp only [RelIso.trans_apply, gridTranslateIso_apply, gridReflectYIso_apply,
    gridReflectXIso_apply, rectGridToZ2Embedding_apply, rectRot180Iso_apply, Prod.fst_add,
    Prod.snd_add, Fin.val_rev]
  · have := u.1.isLt; omega
  · have := u.2.isLt; omega

private lemma rectGridDist_iso {m n : ℕ} (σ : rectGridGraph m n ≃g rectGridGraph m n)
    (u v : Fin m × Fin n) : rectGridDist (σ u) (σ v) = rectGridDist u v := by
  have hle : ∀ (f : rectGridGraph m n ≃g rectGridGraph m n) (x y : Fin m × Fin n),
      rectGridDist (f x) (f y) ≤ rectGridDist x y := by
    intro f x y
    obtain ⟨w, hw⟩ := (reachable_rectGridGraph x y).exists_walk_length_eq_dist
    rw [rectGridGraph_dist] at hw
    let fHom : rectGridGraph m n →g rectGridGraph m n := ⟨f, fun h ↦ f.map_rel_iff.mpr h⟩
    exact (rectGridDist_le_walk_length (w.map fHom)).trans_eq
      ((SimpleGraph.Walk.length_map _ _).trans hw)
  exact le_antisymm (hle σ u v) (by simpa using hle σ.symm (σ u) (σ v))

private lemma rect_aut_dichotomy {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (σ : rectGridGraph m n ≃g rectGridGraph m n) :
    (σ = RelIso.refl _ ∨ σ = rectFlipHIso m n ∨ σ = rectFlipVIso m n ∨ σ = rectRot180Iso m n) ∨
      ∃ hmn : m = n,
        let σ' : rectGridGraph m m ≃g rectGridGraph m m := hmn ▸ σ
        σ' = rectGridSwapIso m m ∨ σ' = (rectGridSwapIso m m).trans (rectFlipHIso m m) ∨
          σ' = (rectGridSwapIso m m).trans (rectFlipVIso m m) ∨
          σ' = (rectGridSwapIso m m).trans (rectRot180Iso m m) := by
  let o : Fin m × Fin n := (⟨0, hm⟩, ⟨0, hn⟩)
  let opp : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)
  have hd_opp : rectGridDist (σ o) (σ opp) = (m - 1) + (n - 1) := by
    rw [rectGridDist_iso, rectGridDist_def]; simp [o, opp]
  have hcorner : (((σ o).1 : ℕ) = 0 ∨ ((σ o).1 : ℕ) = m - 1) ∧
      (((σ o).2 : ℕ) = 0 ∨ ((σ o).2 : ℕ) = n - 1) := by
    rw [rectGridDist_def] at hd_opp
    have := (σ o).1.isLt; have := (σ opp).1.isLt; have := (σ o).2.isLt; have := (σ opp).2.isLt
    omega
  obtain ⟨ρ, hρ_mem, hτo⟩ : ∃ ρ : rectGridGraph m n ≃g rectGridGraph m n,
      (ρ = RelIso.refl _ ∨ ρ = rectFlipHIso m n ∨ ρ = rectFlipVIso m n ∨ ρ = rectRot180Iso m n) ∧
      (σ.trans ρ) o = o := by
    rcases hcorner with ⟨hr0 | hrm, hc0 | hcn⟩
    · exact ⟨RelIso.refl _, Or.inl rfl, Prod.ext (Fin.ext hr0) (Fin.ext hc0)⟩
    · refine ⟨rectFlipHIso m n, Or.inr (Or.inl rfl), Prod.ext (Fin.ext hr0) (Fin.ext ?_)⟩
      change ((σ o).2.rev : ℕ) = 0; rw [Fin.val_rev, hcn]; omega
    · refine ⟨rectFlipVIso m n, Or.inr (Or.inr (Or.inl rfl)), Prod.ext (Fin.ext ?_) (Fin.ext hc0)⟩
      change ((σ o).1.rev : ℕ) = 0; rw [Fin.val_rev, hrm]; omega
    · refine ⟨rectRot180Iso m n, Or.inr (Or.inr (Or.inr rfl)), Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
      · change ((σ o).1.rev : ℕ) = 0; rw [Fin.val_rev, hrm]; omega
      · change ((σ o).2.rev : ℕ) = 0; rw [Fin.val_rev, hcn]; omega
  have hρ_symm : ρ.symm = ρ := by
    rcases hρ_mem with rfl | rfl | rfl | rfl <;> exact RelIso.ext fun u ↦ by simp
  let τ : rectGridGraph m n ≃g rectGridGraph m n := σ.trans ρ
  have hτo' : τ o = o := hτo
  let c₁ : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨0, hn⟩)
  let c₂ : Fin m × Fin n := (⟨0, hm⟩, ⟨n - 1, by omega⟩)
  let z₁ := τ c₁
  let z₂ := τ c₂
  have hdc₁c₂ : rectGridDist z₁ z₂ = (m - 1) + (n - 1) := by
    change rectGridDist (τ c₁) (τ c₂) = _; rw [rectGridDist_iso, rectGridDist_def]; simp [c₁, c₂]
  have hdc₁o : rectGridDist o z₁ = m - 1 := by
    calc rectGridDist o z₁ = rectGridDist (τ o) (τ c₁) := by rw [hτo']
      _ = rectGridDist o c₁ := rectGridDist_iso τ o c₁
      _ = m - 1 := by rw [rectGridDist_def]; simp [o, c₁]
  have hc₁_cases : τ c₁ = c₁ ∨ (m = n ∧ (z₁.1 : ℕ) = 0 ∧ (z₁.2 : ℕ) = n - 1) := by
    rw [rectGridDist_def] at hdc₁c₂ hdc₁o; simp only [o] at hdc₁o
    have := z₁.1.isLt; have := z₂.1.isLt; have := z₁.2.isLt; have := z₂.2.isLt
    have hnum : ((z₁.1 : ℕ) = m - 1 ∧ (z₁.2 : ℕ) = 0) ∨
        (m = n ∧ (z₁.1 : ℕ) = 0 ∧ (z₁.2 : ℕ) = n - 1) := by omega
    exact hnum.elim (fun ⟨h1, h2⟩ ↦ Or.inl (Prod.ext (Fin.ext h1) (Fin.ext h2))) Or.inr
  have hid_of_c₁ : ∀ (f : rectGridGraph m n ≃g rectGridGraph m n),
      f o = o → f c₁ = c₁ → f = RelIso.refl _ := by
    intro f hfo hfc₁
    refine RelIso.ext fun u ↦ ?_
    change f u = u
    have h1 : rectGridDist o (f u) = rectGridDist o u := by
      calc rectGridDist o (f u) = rectGridDist (f o) (f u) := by rw [hfo]
        _ = rectGridDist o u := rectGridDist_iso f o u
    have h2 : rectGridDist c₁ (f u) = rectGridDist c₁ u := by
      calc rectGridDist c₁ (f u) = rectGridDist (f c₁) (f u) := by rw [hfc₁]
        _ = rectGridDist c₁ u := rectGridDist_iso f c₁ u
    rcases hfu : f u with ⟨vi, vj⟩; rcases u with ⟨ui, uj⟩
    rw [hfu, rectGridDist_def, rectGridDist_def] at h1 h2
    simp only [o, c₁] at h1 h2
    have := vi.isLt; have := vj.isLt; have := ui.isLt; have := uj.isLt
    rw [Prod.mk.injEq]
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  rcases hc₁_cases with hτc₁ | ⟨hmn, hc1_1, hc1_2⟩
  · left
    have hτ_eq := hid_of_c₁ τ hτo' hτc₁
    have hσ_eq : σ = ρ := (RelIso.ext fun u ↦ by
      have hu := congrArg (fun f : rectGridGraph m n ≃g rectGridGraph m n ↦ ρ.symm (f u)) hτ_eq
      simpa [τ] using hu).trans hρ_symm
    rwa [← hσ_eq] at hρ_mem
  · subst hmn; right; refine ⟨rfl, ?_⟩
    let τs : rectGridGraph m m ≃g rectGridGraph m m := τ.trans (rectGridSwapIso m m)
    have hτso : τs o = o := by change (τ o).swap = o; rw [hτo']; rfl
    have hτsc₁ : τs c₁ = c₁ := Prod.ext (Fin.ext hc1_2) (Fin.ext hc1_1)
    have hτs_eq := hid_of_c₁ τs hτso hτsc₁
    have hσ_eq : σ = (rectGridSwapIso m m).trans ρ := RelIso.ext fun u ↦ by
      have hu := congrArg (fun f : rectGridGraph m m ≃g rectGridGraph m m ↦
        ρ.symm (rectGridSwapIso m m (f u))) hτs_eq
      have hu' : σ u = ρ.symm (rectGridSwapIso m m u) := by simpa [τs, τ] using hu
      rw [hu', hρ_symm]; rfl
    rcases hρ_mem with rfl | rfl | rfl | rfl
    · exact Or.inl (hσ_eq.trans (RelIso.ext fun _ ↦ rfl))
    · exact Or.inr (Or.inl hσ_eq)
    · exact Or.inr (Or.inr (Or.inl hσ_eq))
    · exact Or.inr (Or.inr (Or.inr hσ_eq))

/-- For any non-square grid with $m, n \ge 1$ and $m \ne n$, every graph automorphism of
`Combinatorics.Grid.rectGridGraph` $m$ $n$ is one of the four rectangle dihedral symmetries. -/
theorem rectGridGraph_aut_classification_of_ne {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hne : m ≠ n)
    (σ : rectGridGraph m n ≃g rectGridGraph m n) :
    σ = RelIso.refl _ ∨ σ = rectFlipHIso m n ∨ σ = rectFlipVIso m n ∨ σ = rectRot180Iso m n :=
  (rect_aut_dichotomy hm hn σ).elim id fun ⟨hmn, _⟩ ↦ False.elim (hne hmn)

/-- Every graph automorphism of `Combinatorics.Grid.rectGridGraph` $m$ $n$ extends along
`Combinatorics.Grid.rectGridToZ2Embedding` to a planar lattice automorphism of
`Combinatorics.Grid.gridGraphZ2`. -/
theorem exists_gridGraphZ2_iso_of_rectGridGraph_iso {m n : ℕ}
    (σ : rectGridGraph m n ≃g rectGridGraph m n) :
    ∃ e : gridGraphZ2 ≃g gridGraphZ2, ∀ u : Fin m × Fin n,
      e (rectGridToZ2Embedding m n u) = rectGridToZ2Embedding m n (σ u) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨RelIso.refl _, fun u ↦ Fin.elim0 u.1⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨RelIso.refl _, fun u ↦ Fin.elim0 u.2⟩
  rcases rect_aut_dichotomy hm hn σ with (rfl | rfl | rfl | rfl) | ⟨rfl, hsq⟩
  · exact ⟨RelIso.refl _, fun _ ↦ rfl⟩
  · exact rectFlipHIso_lift
  · exact rectFlipVIso_lift
  · exact rectRot180Iso_lift
  · rcases hsq with rfl | rfl | rfl | rfl
    · exact ⟨gridSwapIso, fun u ↦ by simp⟩
    · obtain ⟨e, he⟩ := rectFlipHIso_lift (m := m) (n := m)
      exact ⟨gridSwapIso.trans e, fun u ↦ by simpa using he (rectGridSwapIso m m u)⟩
    · obtain ⟨e, he⟩ := rectFlipVIso_lift (m := m) (n := m)
      exact ⟨gridSwapIso.trans e, fun u ↦ by simpa using he (rectGridSwapIso m m u)⟩
    · obtain ⟨e, he⟩ := rectRot180Iso_lift (m := m) (n := m)
      exact ⟨gridSwapIso.trans e, fun u ↦ by simpa using he (rectGridSwapIso m m u)⟩

private def induceMapIso {m n : ℕ} (σ : rectGridGraph m n ≃g rectGridGraph m n)
    (S : Finset (Fin m × Fin n)) :
    (rectGridGraph m n).induce (S : Set (Fin m × Fin n)) ≃g
      (rectGridGraph m n).induce ((S.map σ.toEquiv.toEmbedding : Finset _) : Set _) where
  toFun u := ⟨σ u.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩
  invFun v := ⟨σ.symm v.1, by
    rcases Finset.mem_map.mp v.2 with ⟨u, hu, huv⟩
    have hu' : σ u = v.1 := huv
    simpa [← hu'] using hu⟩
  left_inv u := Subtype.ext (σ.symm_apply_apply u.1)
  right_inv v := Subtype.ext (σ.apply_symm_apply v.1)
  map_rel_iff' {u v} := by simp only [Equiv.coe_fn_mk, SimpleGraph.induce_adj, σ.map_rel_iff]

/-- Every automorphism of `Combinatorics.Grid.rectGridGraph` preserves `IsCongruentGridCut` via
`mapCutIso`. -/
theorem IsCongruentGridCut.mapCutIso {m n : ℕ} {P : Sym2 (Finset (Fin m × Fin n))}
    (hP : IsCongruentGridCut m n P) (σ : rectGridGraph m n ≃g rectGridGraph m n) :
    IsCongruentGridCut m n (Papers.arxiv_2510_16153.mapCutIso σ P) := by
  obtain ⟨A, B, rfl, hdisj, huniv, hconnA, hconnB, ⟨e, he⟩⟩ := hP
  obtain ⟨eσ, heσ⟩ := exists_gridGraphZ2_iso_of_rectGridGraph_iso σ
  rw [mapCutIso_mk, isCongruentGridCut_pair_iff]
  refine ⟨(Finset.disjoint_map _).mpr hdisj, ?_, (induceMapIso σ A).connected_iff.mp hconnA,
    (induceMapIso σ B).connected_iff.mp hconnB, ?_⟩
  · rw [← Finset.map_union, huniv]; ext u; simp
  · have hmap : ∀ S : Finset (Fin m × Fin n),
        embedCells (S.map σ.toEquiv.toEmbedding) = (embedCells S).map eσ.toEquiv.toEmbedding := by
      intro S; rw [embedCells_def, embedCells_def, Finset.map_map, Finset.map_map]
      congr 1; exact Function.Embedding.ext fun u ↦ (heσ u).symm
    refine ⟨(eσ.symm.trans e).trans eσ, ?_⟩
    rw [hmap A, hmap B, ← he, Finset.map_map, Finset.map_map]
    congr 1; exact Function.Embedding.ext fun p ↦ by simp

/-- `mapCutIso` preserves membership in `congruentGridCuts`. -/
@[grind =] lemma mapCutIso_mem_congruentGridCuts_iff {m n : ℕ}
    (σ : rectGridGraph m n ≃g rectGridGraph m n) {P : Sym2 (Finset (Fin m × Fin n))} :
    mapCutIso σ P ∈ congruentGridCuts m n ↔ P ∈ congruentGridCuts m n := by
  simp only [mem_congruentGridCuts]
  exact ⟨fun h ↦ mapCutIso_symm_apply σ P ▸ h.mapCutIso σ.symm, fun h ↦ h.mapCutIso σ⟩

/-- Equivalence of congruent grid cuts up to the $4$-element rectangle dihedral symmetry group
generated by horizontal reflection, vertical reflection, and $180^\circ$ rotation. -/
@[expose] def RectSymEquiv {m n : ℕ} (P Q : congruentGridCuts m n) : Prop :=
  Q.1 = P.1 ∨ Q.1 = mapCutIso (rectFlipHIso m n) P.1 ∨
    Q.1 = mapCutIso (rectFlipVIso m n) P.1 ∨ Q.1 = mapCutIso (rectRot180Iso m n) P.1

/-- Logical characterization of `RectSymEquiv`. -/
@[simp, grind =] lemma rectSymEquiv_iff {m n : ℕ} {P Q : congruentGridCuts m n} :
    RectSymEquiv P Q ↔
      Q.1 = P.1 ∨ Q.1 = mapCutIso (rectFlipHIso m n) P.1 ∨
        Q.1 = mapCutIso (rectFlipVIso m n) P.1 ∨ Q.1 = mapCutIso (rectRot180Iso m n) P.1 :=
  Iff.rfl

/-- Setoid on `congruentGridCuts` identifying cuts related by rectangle dihedral symmetries. -/
@[expose] def rectSymSetoid (m n : ℕ) : Setoid (congruentGridCuts m n) where
  r := RectSymEquiv
  iseqv :=
    { refl := fun P ↦ Or.inl rfl
      symm := by
        rintro P Q (h | h | h | h)
        · exact Or.inl h.symm
        · exact Or.inr (Or.inl (by rw [h, mapCutIso_trans, rectFlipH_trans_self, mapCutIso_refl]))
        · exact Or.inr (Or.inr (Or.inl
            (by rw [h, mapCutIso_trans, rectFlipV_trans_self, mapCutIso_refl])))
        · exact Or.inr (Or.inr (Or.inr
            (by rw [h, mapCutIso_trans, rectRot180_trans_self, mapCutIso_refl])))
      trans := by
        rintro P Q R (hPQ | hPQ | hPQ | hPQ) (hQR | hQR | hQR | hQR)
        all_goals
          rw [rectSymEquiv_iff, hQR, hPQ]
          simp only [mapCutIso_trans, rectFlipH_trans_self, rectFlipV_trans_self,
            rectRot180_trans_self, rectFlipH_trans_rectFlipV, rectFlipV_trans_rectFlipH,
            rectFlipH_trans_rectRot180, rectRot180_trans_rectFlipH, rectFlipV_trans_rectRot180,
            rectRot180_trans_rectFlipV, mapCutIso_refl]
          tauto }

/-- Number of congruent connected cuts of the $m \times n$ grid modulo the $4$-element rectangle
symmetry group (`rectSymSetoid`). -/
noncomputable def rectSymCongruentCutCount (m n : ℕ) : ℕ :=
  Nat.card (Quotient (rectSymSetoid m n))

/-- Definitional unfolding of `rectSymCongruentCutCount`. -/
lemma rectSymCongruentCutCount_def (m n : ℕ) :
    rectSymCongruentCutCount m n = Nat.card (Quotient (rectSymSetoid m n)) := by rfl

/-- Equivalence of congruent grid cuts up to the full graph automorphism group of
`Combinatorics.Grid.rectGridGraph` $m$ $n$. -/
@[expose] def GridAutEquiv {m n : ℕ} (P Q : congruentGridCuts m n) : Prop :=
  ∃ σ : rectGridGraph m n ≃g rectGridGraph m n, mapCutIso σ P.1 = Q.1

/-- Logical characterization of `GridAutEquiv`. -/
@[simp, grind =] lemma gridAutEquiv_iff {m n : ℕ} {P Q : congruentGridCuts m n} :
    GridAutEquiv P Q ↔
      ∃ σ : rectGridGraph m n ≃g rectGridGraph m n, mapCutIso σ P.1 = Q.1 := Iff.rfl

/-- Setoid on `congruentGridCuts` identifying cuts in the same orbit of the full grid automorphism
group. -/
@[expose] def gridAutSetoid (m n : ℕ) : Setoid (congruentGridCuts m n) where
  r := GridAutEquiv
  iseqv :=
    { refl := fun P ↦ ⟨RelIso.refl _, mapCutIso_refl P.1⟩
      symm := fun ⟨σ, hσ⟩ ↦ ⟨σ.symm, by rw [← hσ, mapCutIso_symm_apply]⟩
      trans := fun ⟨σ₁, hσ₁⟩ ⟨σ₂, hσ₂⟩ ↦ ⟨σ₁.trans σ₂, by rw [← mapCutIso_trans, hσ₁, hσ₂]⟩ }

/-- Number of congruent connected cuts of the $m \times n$ grid modulo the full graph automorphism
group of `Combinatorics.Grid.rectGridGraph` $m$ $n$. -/
noncomputable def gridAutCongruentCutCount (m n : ℕ) : ℕ :=
  Nat.card (Quotient (gridAutSetoid m n))

/-- Definitional unfolding of `gridAutCongruentCutCount`. -/
lemma gridAutCongruentCutCount_def (m n : ℕ) :
    gridAutCongruentCutCount m n = Nat.card (Quotient (gridAutSetoid m n)) := by rfl

end CongruentGridCuts

section GrahamMatrices

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨c, hc⟩
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- The `Finset` of grid cells $(i, j)$ at which the $\{0, 1\}$-matrix $M$ has entry $0$. -/
@[expose] def zeroCells {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun u ↦ M u.1 u.2 = 0

/-- Definitional unfolding of `zeroCells`. -/
lemma zeroCells_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    zeroCells M = Finset.univ.filter fun u ↦ M u.1 u.2 = 0 := rfl

/-- Membership characterization for `zeroCells`. -/
@[simp, grind =] lemma mem_zeroCells {m n : ℕ} {M : Matrix (Fin m) (Fin n) (Fin 2)}
    {u : Fin m × Fin n} : u ∈ zeroCells M ↔ M u.1 u.2 = 0 := by simp [zeroCells_def]

/-- The `Finset` of grid cells $(i, j)$ at which the $\{0, 1\}$-matrix $M$ has entry $1$. -/
@[expose] def oneCells {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun u ↦ M u.1 u.2 = 1

/-- Definitional unfolding of `oneCells`. -/
lemma oneCells_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    oneCells M = Finset.univ.filter fun u ↦ M u.1 u.2 = 1 := rfl

/-- Membership characterization for `oneCells`. -/
@[simp, grind =] lemma mem_oneCells {m n : ℕ} {M : Matrix (Fin m) (Fin n) (Fin 2)}
    {u : Fin m × Fin n} : u ∈ oneCells M ↔ M u.1 u.2 = 1 := by simp [oneCells_def]

/-- The zero-entry and one-entry cell sets of any $\{0, 1\}$-matrix are disjoint. -/
lemma disjoint_zeroCells_oneCells {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    Disjoint (zeroCells M) (oneCells M) :=
  Finset.disjoint_left.mpr fun _ h0 h1 ↦ by
    have : (0 : Fin 2) = 1 := (mem_zeroCells.mp h0).symm.trans (mem_oneCells.mp h1)
    omega

/-- Every grid cell belongs to either `zeroCells` or `oneCells`. -/
@[simp, grind =] lemma zeroCells_union_oneCells {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    zeroCells M ∪ oneCells M = Finset.univ := by
  ext u; simp only [Finset.mem_union, mem_zeroCells, mem_oneCells, Finset.mem_univ, iff_true]
  exact fin2_cases (M u.1 u.2)

/-- Monochrome grid adjacency graph on $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$, where two cells are
adjacent if and only if they are grid neighbors and carry equal entries of $M$. -/
@[expose] def sameEntryGraph {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    SimpleGraph (Fin m × Fin n) where
  Adj u v := (rectGridGraph m n).Adj u v ∧ M u.1 u.2 = M v.1 v.2
  symm := ⟨fun _ _ ⟨hadj, heq⟩ ↦ ⟨hadj.symm, heq.symm⟩⟩
  loopless := ⟨fun u ⟨hadj, _⟩ ↦ (rectGridGraph m n).loopless.irrefl u hadj⟩

/-- Definitional unfolding of `sameEntryGraph`. -/
lemma sameEntryGraph_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    sameEntryGraph M =
      { Adj := fun u v ↦ (rectGridGraph m n).Adj u v ∧ M u.1 u.2 = M v.1 v.2
        symm := ⟨fun _ _ ⟨hadj, heq⟩ ↦ ⟨hadj.symm, heq.symm⟩⟩
        loopless := ⟨fun u ⟨hadj, _⟩ ↦ (rectGridGraph m n).loopless.irrefl u hadj⟩ } := rfl

/-- Adjacency characterization for `sameEntryGraph`. -/
@[simp, grind =] lemma sameEntryGraph_adj {m n : ℕ} {M : Matrix (Fin m) (Fin n) (Fin 2)}
    {u v : Fin m × Fin n} :
    (sameEntryGraph M).Adj u v ↔ (rectGridGraph m n).Adj u v ∧ M u.1 u.2 = M v.1 v.2 := Iff.rfl

/-- Decidability of adjacency in `sameEntryGraph`. -/
instance instDecidableRelSameEntryGraphAdj {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    DecidableRel (sameEntryGraph M).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((rectGridGraph m n).Adj u v ∧ M u.1 u.2 = M v.1 v.2))

/-- A $\{0, 1\}$-matrix $M$ is $180^\circ$ complement-symmetric if opposing entries under central
rotation sum to $1$, i.e., $M_{i, j} = 1 - M_{m - 1 - i, n - 1 - j}$. -/
@[expose] def IsComplementSymmetric {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) : Prop :=
  ∀ i : Fin m, ∀ j : Fin n, M i j = 1 - M i.rev j.rev

/-- Definitional unfolding of `IsComplementSymmetric`. -/
lemma isComplementSymmetric_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    IsComplementSymmetric M ↔ ∀ i : Fin m, ∀ j : Fin n, M i j = 1 - M i.rev j.rev := Iff.rfl

/-- Decidability of `IsComplementSymmetric`. -/
instance instDecidableIsComplementSymmetric {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    Decidable (IsComplementSymmetric M) :=
  @Fintype.decidableForallFintype (Fin m) _
    (fun i ↦ @Fintype.decidableForallFintype (Fin n) _
      (fun j ↦ inferInstanceAs (Decidable (M i j = 1 - M i.rev j.rev))) _) _

/-- Under `IsComplementSymmetric`, central $180^\circ$ rotation maps `zeroCells` onto `oneCells`. -/
lemma IsComplementSymmetric.map_rectRot180Iso_zeroCells {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) (Fin 2)} (hcs : IsComplementSymmetric M) :
    (zeroCells M).map (rectRot180Iso m n).toEquiv.toEmbedding = oneCells M := by
  ext ⟨i, j⟩
  rw [Finset.mem_map_equiv]
  change (i.rev, j.rev) ∈ zeroCells M ↔ (i, j) ∈ oneCells M
  simp only [mem_zeroCells, mem_oneCells, hcs i j]
  rcases fin2_cases (M i.rev j.rev) with h | h <;> rw [h] <;> decide

/-- Under `IsComplementSymmetric`, connectedness of `oneCells` is equivalent to connectedness of
`zeroCells`. -/
lemma IsComplementSymmetric.connected_oneCells_iff {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) (Fin 2)} (hcs : IsComplementSymmetric M) :
    ((rectGridGraph m n).induce (oneCells M : Set (Fin m × Fin n))).Connected ↔
      ((rectGridGraph m n).induce (zeroCells M : Set (Fin m × Fin n))).Connected := by
  rw [← hcs.map_rectRot180Iso_zeroCells]
  exact (induceMapIso (rectRot180Iso m n) (zeroCells M)).symm.connected_iff

/-- An $m \times n$ $\{0, 1\}$-matrix $M$ is a *Graham matrix* if it is complement-symmetric under
$180^\circ$ rotation and both its $0$-cells and its $1$-cells induce connected grid subgraphs. -/
@[expose] def IsGrahamMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) : Prop :=
  IsComplementSymmetric M ∧
    ((rectGridGraph m n).induce (zeroCells M : Set (Fin m × Fin n))).Connected ∧
    ((rectGridGraph m n).induce (oneCells M : Set (Fin m × Fin n))).Connected

/-- Definitional unfolding of `IsGrahamMatrix`. -/
lemma isGrahamMatrix_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    IsGrahamMatrix M ↔
      IsComplementSymmetric M ∧
        ((rectGridGraph m n).induce (zeroCells M : Set (Fin m × Fin n))).Connected ∧
        ((rectGridGraph m n).induce (oneCells M : Set (Fin m × Fin n))).Connected := Iff.rfl

/-- Decidability of `IsGrahamMatrix`. -/
instance instDecidableIsGrahamMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    Decidable (IsGrahamMatrix M) :=
  inferInstanceAs (Decidable (IsComplementSymmetric M ∧
    ((rectGridGraph m n).induce (zeroCells M : Set (Fin m × Fin n))).Connected ∧
    ((rectGridGraph m n).induce (oneCells M : Set (Fin m × Fin n))).Connected))

private lemma sameEntryGraph_entry_eq_of_walk {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) (Fin 2)} {u v : Fin m × Fin n}
    (w : (sameEntryGraph M).Walk u v) : M u.1 u.2 = M v.1 v.2 := by
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact hadj.2.trans ih

private def sameEntryIncl {m n : ℕ} {M : Matrix (Fin m) (Fin n) (Fin 2)}
    {S : Finset (Fin m × Fin n)} {c : Fin 2} (hS : ∀ u, u ∈ S ↔ M u.1 u.2 = c) :
    (rectGridGraph m n).induce (S : Set (Fin m × Fin n)) →g sameEntryGraph M where
  toFun := Subtype.val
  map_rel' {x y} hadj := ⟨hadj, ((hS x.1).mp x.2).trans ((hS y.1).mp y.2).symm⟩

private lemma sameEntryGraph_reachable_induce {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) (Fin 2)} {S : Finset (Fin m × Fin n)} {c : Fin 2}
    (hS : ∀ u, u ∈ S ↔ M u.1 u.2 = c) {x y : Fin m × Fin n}
    (p : (sameEntryGraph M).Walk x y) (hx : x ∈ (S : Set _)) (hy : y ∈ (S : Set _)) :
    ((rectGridGraph m n).induce (S : Set _)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x z y hadj q ih =>
    have hz : z ∈ (S : Set _) := Finset.mem_coe.mpr
      ((hS z).mpr (hadj.2.symm.trans ((hS x).mp (Finset.mem_coe.mp hx))))
    have hadj' : ((rectGridGraph m n).induce (S : Set _)).Adj ⟨x, hx⟩ ⟨z, hz⟩ := hadj.1
    exact hadj'.reachable.trans (ih hz hy)

private lemma mem_oneCells_of_not_zero {m n : ℕ} {M : Matrix (Fin m) (Fin n) (Fin 2)}
    {u : Fin m × Fin n} (hu : M u.1 u.2 ≠ 0) : u ∈ oneCells M :=
  (fin2_cases (M u.1 u.2)).elim (fun h ↦ False.elim (hu h)) mem_oneCells.mpr

private def sameEntryComponentEquiv {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    ((rectGridGraph m n).induce (zeroCells M : Set (Fin m × Fin n))).ConnectedComponent ⊕
      ((rectGridGraph m n).induce (oneCells M : Set (Fin m × Fin n))).ConnectedComponent ≃
    (sameEntryGraph M).ConnectedComponent where
  toFun := Sum.elim
    (SimpleGraph.ConnectedComponent.map (sameEntryIncl fun _ ↦ mem_zeroCells))
    (SimpleGraph.ConnectedComponent.map (sameEntryIncl fun _ ↦ mem_oneCells))
  invFun := SimpleGraph.ConnectedComponent.lift
    (fun u ↦ if hu : M u.1 u.2 = 0 then
        Sum.inl (((rectGridGraph m n).induce (zeroCells M : Set _)).connectedComponentMk
          ⟨u, mem_zeroCells.mpr hu⟩)
      else
        Sum.inr (((rectGridGraph m n).induce (oneCells M : Set _)).connectedComponentMk
          ⟨u, mem_oneCells_of_not_zero hu⟩))
    (fun u v p _ ↦ by
      have heq := sameEntryGraph_entry_eq_of_walk p
      by_cases hu : M u.1 u.2 = 0
      · have hv : M v.1 v.2 = 0 := heq.symm.trans hu
        simp only [hu, hv, ↓reduceDIte, Sum.inl.injEq, SimpleGraph.ConnectedComponent.eq]
        exact sameEntryGraph_reachable_induce (fun _ ↦ mem_zeroCells) p
          (mem_zeroCells.mpr hu) (mem_zeroCells.mpr hv)
      · have hv : M v.1 v.2 ≠ 0 := fun hv0 ↦ hu (heq.trans hv0)
        simp only [hu, hv, ↓reduceDIte, Sum.inr.injEq, SimpleGraph.ConnectedComponent.eq]
        exact sameEntryGraph_reachable_induce (fun _ ↦ mem_oneCells) p
          (mem_oneCells_of_not_zero hu) (mem_oneCells_of_not_zero hv))
  left_inv x := by
    rcases x with c₀ | c₁
    · induction c₀ using SimpleGraph.ConnectedComponent.ind with
      | h u =>
        have hu : M u.1.1 u.1.2 = 0 := mem_zeroCells.mp u.2
        simp only [Sum.elim_inl, SimpleGraph.ConnectedComponent.map_mk,
          SimpleGraph.ConnectedComponent.lift_mk]
        change (if h : M u.1.1 u.1.2 = 0 then _ else _) = _
        simp [hu]; rfl
    · induction c₁ using SimpleGraph.ConnectedComponent.ind with
      | h u =>
        have hu : M u.1.1 u.1.2 ≠ 0 := by rw [mem_oneCells.mp u.2]; decide
        simp only [Sum.elim_inr, SimpleGraph.ConnectedComponent.map_mk,
          SimpleGraph.ConnectedComponent.lift_mk]
        change (if h : M u.1.1 u.1.2 = 0 then _ else _) = _
        simp [hu]; rfl
  right_inv c := by
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h u =>
      simp only [SimpleGraph.ConnectedComponent.lift_mk]
      by_cases hu : M u.1 u.2 = 0 <;> simp [hu] <;> rfl

private lemma connected_iff_card_connectedComponent_eq_one {V : Type*} [Finite V]
    (G : SimpleGraph V) : G.Connected ↔ Nat.card G.ConnectedComponent = 1 := by
  cases nonempty_fintype V
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff, G.connected_iff_exists_forall_reachable]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨G.connectedComponentMk v, fun c ↦
      c.ind fun w ↦ SimpleGraph.ConnectedComponent.eq.mpr (hv w).symm⟩,
    fun ⟨c, hc⟩ ↦ let ⟨v, hv⟩ := c.exists_rep
      ⟨v, fun w ↦ SimpleGraph.ConnectedComponent.eq.mp
        (hv.trans (hc (G.connectedComponentMk w)).symm)⟩⟩

/-- **Two-Component Characterization of Graham Matrices**: an $m \times n$ $\{0, 1\}$-matrix is a
Graham matrix if and only if it is complement-symmetric and its monochrome grid graph
`sameEntryGraph` has exactly two connected components. -/
theorem isGrahamMatrix_iff_two_components {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    IsGrahamMatrix M ↔
      IsComplementSymmetric M ∧ Nat.card (sameEntryGraph M).ConnectedComponent = 2 := by
  have hsum : Nat.card (sameEntryGraph M).ConnectedComponent =
      Nat.card ((rectGridGraph m n).induce (zeroCells M : Set _)).ConnectedComponent +
        Nat.card ((rectGridGraph m n).induce (oneCells M : Set _)).ConnectedComponent := by
    rw [← Nat.card_congr (sameEntryComponentEquiv M), Nat.card_sum]
  rw [isGrahamMatrix_def, hsum, connected_iff_card_connectedComponent_eq_one,
    connected_iff_card_connectedComponent_eq_one]
  refine ⟨fun ⟨hcs, h0, h1⟩ ↦ ⟨hcs, by omega⟩, fun ⟨hcs, h2⟩ ↦ ⟨hcs, ?_⟩⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : IsEmpty (Fin 0 × Fin n) := inferInstance; simp at h2
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (Fin m × Fin 0) := inferInstance; simp at h2
  let u₀ : Fin m × Fin n := (⟨0, hm⟩, ⟨0, hn⟩)
  have hne0 : Nonempty (zeroCells M : Set (Fin m × Fin n)) := by
    rcases fin2_cases (M u₀.1 u₀.2) with h0 | h1
    · exact ⟨⟨u₀, mem_zeroCells.mpr h0⟩⟩
    · have hrev : M u₀.1.rev u₀.2.rev = 0 := by
        have hcs0 := hcs u₀.1 u₀.2
        rcases fin2_cases (M u₀.1.rev u₀.2.rev) with hr | hr
        · exact hr
        · rw [h1, hr] at hcs0; exact False.elim ((by decide : (1 : Fin 2) ≠ 1 - 1) hcs0)
      exact ⟨⟨(u₀.1.rev, u₀.2.rev), mem_zeroCells.mpr hrev⟩⟩
  have hne1 : Nonempty (oneCells M : Set (Fin m × Fin n)) := by
    obtain ⟨⟨v, hv⟩⟩ := hne0
    exact ⟨⟨rectRot180Iso m n v,
      hcs.map_rectRot180Iso_zeroCells ▸ Finset.mem_map.mpr ⟨v, hv, rfl⟩⟩⟩
  have hpos0 : 0 < Nat.card ((rectGridGraph m n).induce (zeroCells M : Set _)).ConnectedComponent :=
    have : Nonempty ((rectGridGraph m n).induce (zeroCells M : Set _)).ConnectedComponent :=
      SimpleGraph.nonempty_connectedComponent_iff.mpr hne0
    Nat.card_pos
  have hpos1 : 0 < Nat.card ((rectGridGraph m n).induce (oneCells M : Set _)).ConnectedComponent :=
    have : Nonempty ((rectGridGraph m n).induce (oneCells M : Set _)).ConnectedComponent :=
      SimpleGraph.nonempty_connectedComponent_iff.mpr hne1
    Nat.card_pos
  omega

/-- Every Graham matrix induces a congruent connected grid cut $\{Z(M), O(M)\}$. -/
theorem IsGrahamMatrix.isCongruentGridCut {m n : ℕ} {M : Matrix (Fin m) (Fin n) (Fin 2)}
    (hM : IsGrahamMatrix M) : IsCongruentGridCut m n s(zeroCells M, oneCells M) := by
  obtain ⟨hcs, hconn0, hconn1⟩ := hM
  obtain ⟨e, he⟩ := rectRot180Iso_lift (m := m) (n := n)
  rw [isCongruentGridCut_pair_iff]
  refine ⟨disjoint_zeroCells_oneCells M, zeroCells_union_oneCells M, hconn0, hconn1, e, ?_⟩
  rw [← hcs.map_rectRot180Iso_zeroCells, embedCells_def, embedCells_def, Finset.map_map,
    Finset.map_map]
  congr 1; exact Function.Embedding.ext fun u ↦ he u

/-- Every Graham matrix defines an element of `congruentGridCuts`. -/
theorem IsGrahamMatrix.toCongruentGridCut {m n : ℕ} {M : Matrix (Fin m) (Fin n) (Fin 2)}
    (hM : IsGrahamMatrix M) : s(zeroCells M, oneCells M) ∈ congruentGridCuts m n :=
  mem_congruentGridCuts.mpr hM.isCongruentGridCut

/-- Computable `Finset` of all $m \times n$ Graham matrices. -/
@[expose] def grahamMatrices (m n : ℕ) : Finset (Matrix (Fin m) (Fin n) (Fin 2)) :=
  Finset.univ.filter IsGrahamMatrix
/-- Membership in `grahamMatrices` is equivalent to `IsGrahamMatrix`. -/
@[simp, grind =] lemma mem_grahamMatrices {m n : ℕ} {M : Matrix (Fin m) (Fin n) (Fin 2)} :
    M ∈ grahamMatrices m n ↔ IsGrahamMatrix M := by simp [grahamMatrices]
/-- Number of $m \times n$ Graham matrices. -/
@[expose] def grahamMatrixCount (m n : ℕ) : ℕ := #(grahamMatrices m n)
/-- Definitional unfolding of `grahamMatrixCount`. -/
lemma grahamMatrixCount_def (m n : ℕ) : grahamMatrixCount m n = #(grahamMatrices m n) := rfl

/-- Computable `Finset` of $4 \times n$ Graham matrices whose bottom-left corner entry is $0$
(when $n \ge 1$). -/
@[expose] def grahamMatrixBottomLeftZero (n : ℕ) : Finset (Matrix (Fin 4) (Fin n) (Fin 2)) :=
  (grahamMatrices 4 n).filter fun M ↦ ∀ j : Fin n, (j : ℕ) = 0 → M 3 j = 0
/-- Membership characterization for `grahamMatrixBottomLeftZero`. -/
@[simp, grind =] lemma mem_grahamMatrixBottomLeftZero {n : ℕ} {M : Matrix (Fin 4) (Fin n) (Fin 2)} :
    M ∈ grahamMatrixBottomLeftZero n ↔ IsGrahamMatrix M ∧ ∀ j : Fin n, (j : ℕ) = 0 → M 3 j = 0 := by
  simp [grahamMatrixBottomLeftZero]

/-- First symmetry-breaking stipulation on $4 \times n$ matrices: the strict left half of the bottom
row ($2 j < n$) consists entirely of $0$'s. -/
@[expose] def StipulationBottomLeftHalfZero {n : ℕ} (M : Matrix (Fin 4) (Fin n) (Fin 2)) : Prop :=
  ∀ j : Fin n, 2 * (j : ℕ) < n → M 3 j = 0
/-- Definitional unfolding of `StipulationBottomLeftHalfZero`. -/
lemma stipulationBottomLeftHalfZero_def {n : ℕ} (M : Matrix (Fin 4) (Fin n) (Fin 2)) :
    StipulationBottomLeftHalfZero M ↔ ∀ j : Fin n, 2 * (j : ℕ) < n → M 3 j = 0 := Iff.rfl
/-- Decidability of `StipulationBottomLeftHalfZero`. -/
instance instDecidableStipulationBottomLeftHalfZero {n : ℕ}
    (M : Matrix (Fin 4) (Fin n) (Fin 2)) : Decidable (StipulationBottomLeftHalfZero M) :=
  inferInstanceAs (Decidable (∀ j : Fin n, 2 * (j : ℕ) < n → M 3 j = 0))

/-- Second symmetry-breaking stipulation on $4 \times n$ matrices: the first column contains at
least as many $0$'s as $1$'s. -/
@[expose] def StipulationFirstColZeroMajority {n : ℕ} (M : Matrix (Fin 4) (Fin n) (Fin 2)) :
    Prop :=
  ∀ j : Fin n, (j : ℕ) = 0 →
    #(Finset.univ.filter fun i : Fin 4 ↦ M i j = 1) ≤
      #(Finset.univ.filter fun i : Fin 4 ↦ M i j = 0)
/-- Definitional unfolding of `StipulationFirstColZeroMajority`. -/
lemma stipulationFirstColZeroMajority_def {n : ℕ} (M : Matrix (Fin 4) (Fin n) (Fin 2)) :
    StipulationFirstColZeroMajority M ↔ ∀ j : Fin n, (j : ℕ) = 0 →
      #(Finset.univ.filter fun i : Fin 4 ↦ M i j = 1) ≤
        #(Finset.univ.filter fun i : Fin 4 ↦ M i j = 0) := Iff.rfl
/-- Decidability of `StipulationFirstColZeroMajority`. -/
instance instDecidableStipulationFirstColZeroMajority {n : ℕ}
    (M : Matrix (Fin 4) (Fin n) (Fin 2)) : Decidable (StipulationFirstColZeroMajority M) :=
  inferInstanceAs (Decidable (∀ j : Fin n, (j : ℕ) = 0 →
    #(Finset.univ.filter fun i : Fin 4 ↦ M i j = 1) ≤
      #(Finset.univ.filter fun i : Fin 4 ↦ M i j = 0)))

/-- A $4 \times n$ matrix is a *stipulated Graham matrix* if it is a Graham matrix satisfying both
symmetry-breaking stipulations (`StipulationBottomLeftHalfZero` and
`StipulationFirstColZeroMajority`). -/
@[expose] def IsStipulatedGrahamMatrix {n : ℕ} (M : Matrix (Fin 4) (Fin n) (Fin 2)) : Prop :=
  IsGrahamMatrix M ∧ StipulationBottomLeftHalfZero M ∧ StipulationFirstColZeroMajority M
/-- Definitional unfolding of `IsStipulatedGrahamMatrix`. -/
lemma isStipulatedGrahamMatrix_def {n : ℕ} (M : Matrix (Fin 4) (Fin n) (Fin 2)) :
    IsStipulatedGrahamMatrix M ↔
      IsGrahamMatrix M ∧ StipulationBottomLeftHalfZero M ∧ StipulationFirstColZeroMajority M :=
  Iff.rfl
/-- Decidability of `IsStipulatedGrahamMatrix`. -/
instance instDecidableIsStipulatedGrahamMatrix {n : ℕ}
    (M : Matrix (Fin 4) (Fin n) (Fin 2)) : Decidable (IsStipulatedGrahamMatrix M) :=
  inferInstanceAs (Decidable
    (IsGrahamMatrix M ∧ StipulationBottomLeftHalfZero M ∧ StipulationFirstColZeroMajority M))

/-- Computable `Finset` of all stipulated $4 \times n$ Graham matrices. -/
@[expose] def stipulatedGrahamMatrices (n : ℕ) : Finset (Matrix (Fin 4) (Fin n) (Fin 2)) :=
  Finset.univ.filter IsStipulatedGrahamMatrix
/-- Membership in `stipulatedGrahamMatrices` is equivalent to `IsStipulatedGrahamMatrix`. -/
@[simp, grind =] lemma mem_stipulatedGrahamMatrices {n : ℕ} {M : Matrix (Fin 4) (Fin n) (Fin 2)} :
    M ∈ stipulatedGrahamMatrices n ↔ IsStipulatedGrahamMatrix M := by
  simp [stipulatedGrahamMatrices]
/-- Number of stipulated $4 \times n$ Graham matrices. -/
@[expose] def stipulatedGrahamCount (n : ℕ) : ℕ := #(stipulatedGrahamMatrices n)
/-- Definitional unfolding of `stipulatedGrahamCount`. -/
lemma stipulatedGrahamCount_def (n : ℕ) :
    stipulatedGrahamCount n = #(stipulatedGrahamMatrices n) := rfl

end GrahamMatrices

section BenchmarkAndDiscrepancies

private def IsTreeList {V : Type*} (G : SimpleGraph V) : List V → List V → Prop
  | _, [] => True
  | seen, u :: rest => (∃ v ∈ seen, G.Adj u v) ∧ IsTreeList G (u :: seen) rest

private instance instDecidableIsTreeList {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    (seen rest : List V) → Decidable (IsTreeList G seen rest)
  | _, [] => isTrue trivial
  | seen, u :: rest =>
    have := instDecidableIsTreeList G (u :: seen) rest
    inferInstanceAs (Decidable ((∃ v ∈ seen, G.Adj u v) ∧ IsTreeList G (u :: seen) rest))

private lemma reachable_of_treeList {m n : ℕ} {S : Finset (Fin m × Fin n)}
    (r : Fin m × Fin n) (hr : r ∈ S) :
    ∀ (rest seen : List (Fin m × Fin n)),
      (∀ v ∈ seen, v ∈ S) → (∀ u ∈ rest, u ∈ S) →
      (∀ (v : Fin m × Fin n) (hv : v ∈ S), v ∈ seen →
        ((rectGridGraph m n).induce (S : Set _)).Reachable ⟨r, hr⟩ ⟨v, hv⟩) →
      IsTreeList (rectGridGraph m n) seen rest →
      ∀ (w : Fin m × Fin n) (hw : w ∈ S), w ∈ seen ∨ w ∈ rest →
        ((rectGridGraph m n).induce (S : Set _)).Reachable ⟨r, hr⟩ ⟨w, hw⟩
  | [], seen, _, _, hreach, _, w, hw, hmem =>
    hmem.elim (hreach w hw) fun h ↦ nomatch h
  | u :: rest, seen, hseen, hrest, hreach, ⟨⟨v, hv_seen, hadj⟩, htree⟩, w, hw, hmem => by
    have huS : u ∈ S := hrest u List.mem_cons_self
    have hadjS : ((rectGridGraph m n).induce (S : Set _)).Adj ⟨v, hseen v hv_seen⟩ ⟨u, huS⟩ :=
      hadj.symm
    have hru := (hreach v (hseen v hv_seen) hv_seen).trans hadjS.reachable
    refine reachable_of_treeList r hr rest (u :: seen)
      (fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ huS) (hseen x))
      (fun x hx ↦ hrest x (List.mem_cons_of_mem u hx))
      (fun x hx hx_mem ↦ (List.mem_cons.mp hx_mem).elim (fun e ↦ by subst e; exact hru)
        (hreach x hx))
      htree w hw ?_
    rcases hmem with hs | hr1
    · exact Or.inl (List.mem_cons_of_mem u hs)
    · exact (List.mem_cons.mp hr1).elim (fun e ↦ Or.inl (e ▸ List.mem_cons_self)) Or.inr

private lemma isGrahamMatrix_of_zeroTree {m n : ℕ} {M : Matrix (Fin m) (Fin n) (Fin 2)}
    (hcs : IsComplementSymmetric M) (r : Fin m × Fin n) (rest : List (Fin m × Fin n))
    (hr : r ∈ zeroCells M) (hrest : ∀ u ∈ rest, u ∈ zeroCells M)
    (hcov : ∀ u : Fin m × Fin n, u ∈ zeroCells M → u ∈ r :: rest)
    (htree : IsTreeList (rectGridGraph m n) [r] rest) : IsGrahamMatrix M := by
  have hconn0 : ((rectGridGraph m n).induce (zeroCells M : Set _)).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨r, hr⟩, fun ⟨w, hw⟩ ↦ reachable_of_treeList r hr rest [r]
      (fun v hv ↦ List.mem_singleton.mp hv ▸ hr) hrest
      (fun v _ hv_mem ↦ by cases List.mem_singleton.mp hv_mem; exact SimpleGraph.Reachable.refl _)
      htree w hw ((List.mem_cons.mp (hcov w hw)).elim
        (fun e ↦ Or.inl (e ▸ List.mem_singleton_self _)) Or.inr)⟩
  exact ⟨hcs, hconn0, hcs.connected_oneCells_iff.mpr hconn0⟩

/-- Displayed $4 \times 6$ Graham matrix example from the source paper, with rows
`[0,0,0,1,1,1]`, `[0,0,0,0,0,1]`, `[0,1,1,1,1,1]`, and `[0,0,0,1,1,1]`. -/
@[expose] def paperExample4x6 : Matrix (Fin 4) (Fin 6) (Fin 2) :=
  Matrix.of fun i j ↦ match (i : ℕ), (j : ℕ) with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 2, 0 | 3, 0 | 3, 1 | 3, 2 => 0
    | _, _ => 1

/-- The displayed $4 \times 6$ benchmark matrix `paperExample4x6` is a Graham matrix. -/
theorem isGrahamMatrix_paperExample4x6 : IsGrahamMatrix paperExample4x6 :=
  isGrahamMatrix_of_zeroTree (by decide) (0, 0)
    [(0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (2, 0), (3, 0), (3, 1), (3, 2)]
    (by decide) (by decide) (by decide) (by decide)

/-- Under zero indexing on a $4 \times 6$ matrix, the literal printed complement equation
$M_{i, j} = 1 - M_{4 - i, 6 - j}$ on interior positive indices $(i, j)$ has no solutions, since at
$(i, j) = (2, 3)$ it forces $M_{2, 3} = 1 - M_{2, 3}$. -/
theorem not_exists_literal_zero_index_rule_four_six :
    ¬ ∃ M : Matrix (Fin 4) (Fin 6) (Fin 2),
      ∀ (i : Fin 4) (j : Fin 6), (hi : 0 < (i : ℕ)) → (hj : 0 < (j : ℕ)) →
        M i j = 1 - M ⟨4 - (i : ℕ), by omega⟩ ⟨6 - (j : ℕ), by omega⟩ := by
  rintro ⟨M, hM⟩
  have h23 : M 2 3 = 1 - M 2 3 := hM 2 3 (by decide) (by decide)
  rcases fin2_cases (M 2 3) with h | h <;> rw [h] at h23 <;> revert h23 <;> decide

/-- First $4 \times 4$ stipulated Graham matrix in the horizontal-reflection tie pair: rows
`[1,1,1,1]`, `[1,0,1,1]`, `[0,0,1,0]`, `[0,0,0,0]`. -/
@[expose] def horizTieMatrix1 : Matrix (Fin 4) (Fin 4) (Fin 2) :=
  Matrix.of fun i j ↦ match (i : ℕ), (j : ℕ) with
    | 1, 1 | 2, 0 | 2, 1 | 2, 3 | 3, _ => 0
    | _, _ => 1

/-- Second $4 \times 4$ stipulated Graham matrix in the horizontal-reflection tie pair: rows
`[1,1,1,1]`, `[1,1,0,1]`, `[0,1,0,0]`, `[0,0,0,0]`. -/
@[expose] def horizTieMatrix2 : Matrix (Fin 4) (Fin 4) (Fin 2) :=
  Matrix.of fun i j ↦ match (i : ℕ), (j : ℕ) with
    | 1, 2 | 2, 0 | 2, 2 | 2, 3 | 3, _ => 0
    | _, _ => 1

/-- The horizontal-reflection tie matrices `horizTieMatrix1` and `horizTieMatrix2` are distinct. -/
theorem horizTieMatrix1_ne_horizTieMatrix2 : horizTieMatrix1 ≠ horizTieMatrix2 := fun h ↦
  (by decide : horizTieMatrix1 1 1 ≠ horizTieMatrix2 1 1) (congrArg (fun M ↦ M 1 1) h)

/-- `horizTieMatrix1` satisfies `IsStipulatedGrahamMatrix`. -/
theorem isStipulatedGrahamMatrix_horizTieMatrix1 : IsStipulatedGrahamMatrix horizTieMatrix1 :=
  ⟨isGrahamMatrix_of_zeroTree (by decide) (3, 0)
      [(3, 1), (3, 2), (3, 3), (2, 0), (2, 1), (2, 3), (1, 1)]
      (by decide) (by decide) (by decide) (by decide), by decide, by decide⟩

/-- `horizTieMatrix2` satisfies `IsStipulatedGrahamMatrix`. -/
theorem isStipulatedGrahamMatrix_horizTieMatrix2 : IsStipulatedGrahamMatrix horizTieMatrix2 :=
  ⟨isGrahamMatrix_of_zeroTree (by decide) (3, 0)
      [(3, 1), (3, 2), (3, 3), (2, 0), (2, 2), (2, 3), (1, 2)]
      (by decide) (by decide) (by decide) (by decide), by decide, by decide⟩

/-- Horizontal reflection `rectFlipHIso 4 4` maps the congruent cut of `horizTieMatrix1` to that of
`horizTieMatrix2`, showing both stipulated matrices represent the same `rectSymSetoid 4 4` class. -/
theorem mapCutIso_rectFlipHIso_horizTieMatrix1 :
    mapCutIso (rectFlipHIso 4 4) s(zeroCells horizTieMatrix1, oneCells horizTieMatrix1) =
      s(zeroCells horizTieMatrix2, oneCells horizTieMatrix2) := by
  rw [mapCutIso_mk]
  congr 1
  · ext u; rw [Finset.mem_map_equiv]
    change (u.1, u.2.rev) ∈ zeroCells horizTieMatrix1 ↔ u ∈ zeroCells horizTieMatrix2
    simp only [mem_zeroCells]; revert u; decide
  · ext u; rw [Finset.mem_map_equiv]
    change (u.1, u.2.rev) ∈ oneCells horizTieMatrix1 ↔ u ∈ oneCells horizTieMatrix2
    simp only [mem_oneCells]; revert u; decide

/-- First $4 \times 4$ stipulated Graham matrix in the vertical-reflection tie pair: rows
`[0,0,1,1]`, `[0,0,0,1]`, `[0,1,1,1]`, `[0,0,1,1]`. -/
@[expose] def vertTieMatrix1 : Matrix (Fin 4) (Fin 4) (Fin 2) :=
  Matrix.of fun i j ↦ match (i : ℕ), (j : ℕ) with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 3, 0 | 3, 1 => 0
    | _, _ => 1

/-- Second $4 \times 4$ stipulated Graham matrix in the vertical-reflection tie pair: rows
`[0,0,1,1]`, `[0,1,1,1]`, `[0,0,0,1]`, `[0,0,1,1]`. -/
@[expose] def vertTieMatrix2 : Matrix (Fin 4) (Fin 4) (Fin 2) :=
  Matrix.of fun i j ↦ match (i : ℕ), (j : ℕ) with
    | 0, 0 | 0, 1 | 1, 0 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 => 0
    | _, _ => 1

/-- The vertical-reflection tie matrices `vertTieMatrix1` and `vertTieMatrix2` are distinct. -/
theorem vertTieMatrix1_ne_vertTieMatrix2 : vertTieMatrix1 ≠ vertTieMatrix2 := fun h ↦
  (by decide : vertTieMatrix1 1 1 ≠ vertTieMatrix2 1 1) (congrArg (fun M ↦ M 1 1) h)

/-- `vertTieMatrix1` satisfies `IsStipulatedGrahamMatrix`. -/
theorem isStipulatedGrahamMatrix_vertTieMatrix1 : IsStipulatedGrahamMatrix vertTieMatrix1 :=
  ⟨isGrahamMatrix_of_zeroTree (by decide) (0, 0)
      [(0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (3, 0), (3, 1)]
      (by decide) (by decide) (by decide) (by decide), by decide, by decide⟩

/-- `vertTieMatrix2` satisfies `IsStipulatedGrahamMatrix`. -/
theorem isStipulatedGrahamMatrix_vertTieMatrix2 : IsStipulatedGrahamMatrix vertTieMatrix2 :=
  ⟨isGrahamMatrix_of_zeroTree (by decide) (0, 0)
      [(0, 1), (1, 0), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1)]
      (by decide) (by decide) (by decide) (by decide), by decide, by decide⟩

/-- Vertical reflection `rectFlipVIso 4 4` maps the congruent cut of `vertTieMatrix1` to that of
`vertTieMatrix2`, showing both stipulated matrices represent the same `rectSymSetoid 4 4` class. -/
theorem mapCutIso_rectFlipVIso_vertTieMatrix1 :
    mapCutIso (rectFlipVIso 4 4) s(zeroCells vertTieMatrix1, oneCells vertTieMatrix1) =
      s(zeroCells vertTieMatrix2, oneCells vertTieMatrix2) := by
  rw [mapCutIso_mk]
  congr 1
  · ext u; rw [Finset.mem_map_equiv]
    change (u.1.rev, u.2) ∈ zeroCells vertTieMatrix1 ↔ u ∈ zeroCells vertTieMatrix2
    simp only [mem_zeroCells]; revert u; decide
  · ext u; rw [Finset.mem_map_equiv]
    change (u.1.rev, u.2) ∈ oneCells vertTieMatrix1 ↔ u ∈ oneCells vertTieMatrix2
    simp only [mem_oneCells]; revert u; decide

end BenchmarkAndDiscrepancies

end Papers.arxiv_2510_16153
