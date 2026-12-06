module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas C. Hull, Marcus Michelen, Corrine
   Yap, "On random locally flat-foldable origami", arXiv:2502.04279,
   https://arxiv.org/abs/2502.04279. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.OrigamiFlatFold.TriangleLattice
public import Papers.arxiv_2502_04279.MiuraOriMixing
public import Papers.arxiv_2502_04279.SingleVertexMixing
public import Papers.arxiv_2502_04279.SquareTwistAndGrid

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Headline Polynomial-Mixing Theorem (`\label{thm:main-lff}`), 2D Square-Twist Family, & Conjecture

Synthesizes the headline polynomial-mixing theorem (`\label{thm:main-lff}`, `main.tex:168-170`),
constructs the infinite two-dimensional `(2m + 1) × (2n + 1)` square-twist tessellation family
instantiating `SquareTwistPattern` at arbitrarily large face counts, records the square-grid
complement-nonuniqueness witness (`main.tex:472` vs. `482-485`) and `1 × 1` base case, and bridges
the Section 6.1 triangle-lattice mixing conjecture (`main.tex:750-752`) from
`PaperLib.Combinatorics.OrigamiFlatFold.TriangleLattice`.

## Main declarations

- `Papers.arxiv_2502_04279.stampMultiFlip_not_unique_counterexample`,
  `Papers.arxiv_2502_04279.mixingTime_squareGrid_one_one`: antipodal complement non-uniqueness of
  face-flip subsets on `S_{m,n}` (`main.tex:472` vs. `482-485`) and exact `S_{1,1}` mixing time `0`.
- `Papers.arxiv_2502_04279.TwistRectFace`, `Papers.arxiv_2502_04279.TwistNonrectFace`,
  `Papers.arxiv_2502_04279.squareTwistGrid`,
  `Papers.arxiv_2502_04279.card_faces_squareTwistGrid`,
  `Papers.arxiv_2502_04279.mixingTime_squareTwistGrid_le`: infinite 2D `(2m + 1) × (2n + 1)`
  square-twist tessellation family (`\label{fig:sqtwist}`, `\label{sec:sqtwist}`).
- `Papers.arxiv_2502_04279.thm_main_lff` (`\label{thm:main-lff}`): unified polynomial-in-faces
  mixing bound across all four crease-pattern families for all `≥ 1` faces.
- `Papers.arxiv_2502_04279.TriangleLatticeMixingConjecture`,
  `Papers.arxiv_2502_04279.triangleLatticeMixingConjecture_iff_paper`: canonical Section 6.1
  conjecture on $T_{m,n}$ (`main.tex:750-752`).

## Source correspondence

- `\label{thm:main-lff}`: `thm_main_lff`
- `\label{sec:sqtwist}` (general 2D tessellation family): `squareTwistGrid`,
  `mixingTime_squareTwistGrid_le`
- `\label{thm:mixing-square-grid}` (complement non-uniqueness & `1 × 1` base case):
  `stampMultiFlip_not_unique_counterexample`, `mixingTime_squareGrid_one_one`
- `\label{sec:conclusion}` Conjecture (`main.tex:750-752`): `TriangleLatticeMixingConjecture`
-/

public section

namespace Papers.arxiv_2502_04279

open Finset Matrix OrigamiFlatFold ProbabilityTheory
open scoped BigOperators

/-! ### 1. Square-grid antipodal face-flip witness and `1 × 1` base case -/

/-- **Antipodal non-uniqueness of face-flip sets on `S_{m,n}`** (`main.tex:472` vs. `482-485`):
for all `1 ≤ m` and `1 ≤ n`, flipping the empty set of faces (`fun _ ↦ false`) and flipping all
faces (`fun _ ↦ true`) are distinct face subsets (`false ≠ true` at `(0, 0)`) that produce the
exact same MV assignment `σ` on `StampCrease m n` (since every interior crease separates two
adjacent grid faces and is flipped twice). -/
theorem stampMultiFlip_not_unique_counterexample {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ u₁ u₂ : Fin m × Fin n → Bool, u₁ ≠ u₂ ∧
      ∀ σ : MVAssignment (StampCrease m n), stampMultiFlip u₁ σ = stampMultiFlip u₂ σ := by
  refine ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ ?_, fun σ ↦ ?_⟩
  · have h0 := congrFun h (⟨0, hm⟩, ⟨0, hn⟩)
    simp at h0
  · ext e
    cases e with
    | horiz r c => simp [stampMultiFlip_horiz]
    | vert r c => simp [stampMultiFlip_vert]

/-- On the `1 × 1` square grid `S_{1,1}` (`0` interior creases, `1` valid configuration), the
`1 / 4`-mixing time of `faceFlipMatrix` equals `0`. -/
theorem mixingTime_squareGrid_one_one :
    (faceFlipMatrix (IsLocallyMaekawaGrid (m := 1) (n := 1))
      (stampFaceBoundary 1 1)).mixingTime
      (uniformDist (Subtype (IsLocallyMaekawaGrid (m := 1) (n := 1)))) (1 / 4) = 0 := by
  have hsub : Subsingleton (Subtype (IsLocallyMaekawaGrid (m := 1) (n := 1))) := ⟨fun a b ↦ by
    ext e; cases e with
    | horiz r _ => exact Fin.elim0 r
    | vert _ c => exact Fin.elim0 c⟩
  apply Nat.eq_zero_of_le_zero
  refine Matrix.mixingTime_le_of_le (Matrix.maxTvDist_le_of_forall (by norm_num) fun ν hν ↦ ?_)
  rw [pow_zero, Matrix.vecMul_one, tvDistVec_apply]
  have hzero : ∀ x : Subtype (IsLocallyMaekawaGrid (m := 1) (n := 1)),
      ν x - uniformDist (Subtype (IsLocallyMaekawaGrid (m := 1) (n := 1))) x = 0 := fun x ↦ by
    have : Unique (Subtype (IsLocallyMaekawaGrid (m := 1) (n := 1))) := uniqueOfSubsingleton x
    have h1 : ν x = 1 := by rw [← hν.sum_eq_one, Fintype.sum_subsingleton _ x]
    have h2 : uniformDist (Subtype (IsLocallyMaekawaGrid (m := 1) (n := 1))) x = 1 := by
      simp [uniformDist_apply, Fintype.card_unique]
    linarith
  simp_rw [hzero]
  norm_num

/-! ### 2. Infinite 2D `(2m + 1) × (2n + 1)` square-twist tessellation family -/

/-- Rectangular faces (`(i + j) % 2 = 0`) in the `(2m + 1) × (2n + 1)` square-twist grid. -/
abbrev TwistRectFace (m n : ℕ) : Type :=
  {p : Fin (2 * m + 1) × Fin (2 * n + 1) // (p.1.1 + p.2.1) % 2 = 0}

/-- Non-rectangular faces (`(i + j) % 2 = 1`) in the `(2m + 1) × (2n + 1)` square-twist grid. -/
abbrev TwistNonrectFace (m n : ℕ) : Type :=
  {p : Fin (2 * m + 1) × Fin (2 * n + 1) // (p.1.1 + p.2.1) % 2 = 1}

private def twistRectOf (m n : ℕ) : StampCrease (2 * m + 1) (2 * n + 1) → TwistRectFace m n
  | .horiz r c =>
      if h : (r.1 + c.1) % 2 = 0 then ⟨(⟨r.1, by omega⟩, c), h⟩
      else ⟨(⟨r.1 + 1, by omega⟩, c), by dsimp; omega⟩
  | .vert r c =>
      if h : (r.1 + c.1) % 2 = 0 then ⟨(r, ⟨c.1, by omega⟩), h⟩
      else ⟨(r, ⟨c.1 + 1, by omega⟩), by dsimp; omega⟩

private def twistNonrectOf (m n : ℕ) : StampCrease (2 * m + 1) (2 * n + 1) → TwistNonrectFace m n
  | .horiz r c =>
      if h : (r.1 + c.1) % 2 = 1 then ⟨(⟨r.1, by omega⟩, c), h⟩
      else ⟨(⟨r.1 + 1, by omega⟩, c), by dsimp; omega⟩
  | .vert r c =>
      if h : (r.1 + c.1) % 2 = 1 then ⟨(r, ⟨c.1, by omega⟩), h⟩
      else ⟨(r, ⟨c.1 + 1, by omega⟩), by dsimp; omega⟩

private def twistGridBoundary (m n : ℕ) :
    TwistRectFace m n ⊕ TwistNonrectFace m n → Finset (StampCrease (2 * m + 1) (2 * n + 1))
  | .inl g => stampFaceBoundary (2 * m + 1) (2 * n + 1) g.1
  | .inr f => stampFaceBoundary (2 * m + 1) (2 * n + 1) f.1

private lemma mem_twistGridBoundary_inl {m n : ℕ} (g : TwistRectFace m n)
    (e : StampCrease (2 * m + 1) (2 * n + 1)) :
    e ∈ twistGridBoundary m n (.inl g) ↔ twistRectOf m n e = g := by
  rcases g with ⟨⟨gi, gj⟩, hg⟩
  cases e with
  | horiz r c =>
    simp only [twistGridBoundary, mem_stampFaceBoundary_horiz, twistRectOf]
    split_ifs with h <;>
      simp only [Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff] <;>
      (dsimp only at hg ⊢; omega)
  | vert r c =>
    simp only [twistGridBoundary, mem_stampFaceBoundary_vert, twistRectOf]
    split_ifs with h <;>
      simp only [Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff] <;>
      (dsimp only at hg ⊢; omega)

private lemma mem_twistGridBoundary_inr {m n : ℕ} (f : TwistNonrectFace m n)
    (e : StampCrease (2 * m + 1) (2 * n + 1)) :
    e ∈ twistGridBoundary m n (.inr f) ↔ twistNonrectOf m n e = f := by
  rcases f with ⟨⟨fi, fj⟩, hf⟩
  cases e with
  | horiz r c =>
    simp only [twistGridBoundary, mem_stampFaceBoundary_horiz, twistNonrectOf]
    split_ifs with h <;>
      simp only [Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff] <;>
      (dsimp only at hf ⊢; omega)
  | vert r c =>
    simp only [twistGridBoundary, mem_stampFaceBoundary_vert, twistNonrectOf]
    split_ifs with h <;>
      simp only [Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff] <;>
      (dsimp only at hf ⊢; omega)

private def twistRawCrease {m n : ℕ} (v : Fin (2 * m) × Fin (2 * n)) :
    Fin 4 → StampCrease (2 * m + 1) (2 * n + 1)
  | ⟨0, _⟩ => .horiz ⟨v.1.1, by omega⟩ ⟨v.2.1, by omega⟩
  | ⟨1, _⟩ => .vert ⟨v.1.1, by omega⟩ ⟨v.2.1, by omega⟩
  | ⟨2, _⟩ => .horiz ⟨v.1.1, by omega⟩ ⟨v.2.1 + 1, by omega⟩
  | ⟨3, _⟩ => .vert ⟨v.1.1 + 1, by omega⟩ ⟨v.2.1, by omega⟩

private def twistShift (r c : ℕ) : Fin 4 :=
  if r % 2 = 0 then (if c % 2 = 0 then 0 else 1) else (if c % 2 = 0 then 3 else 2)

private def twistVertexCrease (m n : ℕ) (v : Fin (2 * m) × Fin (2 * n))
    (i : Fin (2 * 2)) : StampCrease (2 * m + 1) (2 * n + 1) :=
  twistRawCrease v (i + twistShift v.1.1 v.2.1)

private lemma twistVertexCrease_injective (m n : ℕ) (v : Fin (2 * m) × Fin (2 * n)) :
    Function.Injective (twistVertexCrease m n v) := by
  have hraw : Function.Injective (twistRawCrease v) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp only [twistRawCrease, StampCrease.horiz.injEq, StampCrease.vert.injEq, Fin.ext_iff,
        reduceCtorEq] at hab ⊢ <;> omega
  exact hraw.comp (add_left_injective (twistShift v.1.1 v.2.1))

private def twistBaseConfig (m n : ℕ) : MVAssignment (StampCrease (2 * m + 1) (2 * n + 1))
  | .horiz r _ => if r.1 % 2 = 0 then .mountain else .valley
  | .vert r c => if r.1 % 2 = c.1 % 2 then .valley else .mountain

private lemma twistCornerRel_raw {m n : ℕ} (v : Fin (2 * m) × Fin (2 * n)) :
    let R := fun a b ↦ ∃ w : Fin (2 * m) × Fin (2 * n),
      (a = twistVertexCrease m n w 1 ∧ b = twistVertexCrease m n w 2) ∨
      (a = twistVertexCrease m n w 2 ∧ b = twistVertexCrease m n w 1) ∨
      (a = twistVertexCrease m n w 3 ∧ b = twistVertexCrease m n w 0) ∨
      (a = twistVertexCrease m n w 0 ∧ b = twistVertexCrease m n w 3)
    if (v.1.1 + v.2.1) % 2 = 0 then
      R (twistRawCrease v 1) (twistRawCrease v 2) ∧ R (twistRawCrease v 3) (twistRawCrease v 0)
    else
      R (twistRawCrease v 0) (twistRawCrease v 1) ∧
        R (twistRawCrease v 2) (twistRawCrease v 3) := by
  intro R
  by_cases hr : v.1.1 % 2 = 0 <;> by_cases hc : v.2.1 % 2 = 0
  · have hsum : (v.1.1 + v.2.1) % 2 = 0 := by omega
    have hs : twistShift v.1.1 v.2.1 = 0 := by simp [twistShift, hr, hc]
    simp only [hsum, ↓reduceIte]
    exact ⟨⟨v, Or.inl ⟨by simp [twistVertexCrease, hs], by simp [twistVertexCrease, hs]⟩⟩,
      ⟨v, Or.inr (Or.inr (Or.inl ⟨by simp [twistVertexCrease, hs],
        by simp [twistVertexCrease, hs]⟩))⟩⟩
  · have hsum : (v.1.1 + v.2.1) % 2 ≠ 0 := by omega
    have hs : twistShift v.1.1 v.2.1 = 1 := by simp [twistShift, hr, hc]
    simp only [hsum, ↓reduceIte]
    exact ⟨⟨v, Or.inr (Or.inr (Or.inl ⟨by simp [twistVertexCrease, hs],
        by simp [twistVertexCrease, hs]⟩))⟩,
      ⟨v, Or.inl ⟨by simp [twistVertexCrease, hs], by simp [twistVertexCrease, hs]⟩⟩⟩
  · have hsum : (v.1.1 + v.2.1) % 2 ≠ 0 := by omega
    have hs : twistShift v.1.1 v.2.1 = 3 := by simp [twistShift, hr, hc]
    simp only [hsum, ↓reduceIte]
    exact ⟨⟨v, Or.inl ⟨by simp [twistVertexCrease, hs], by simp [twistVertexCrease, hs]⟩⟩,
      ⟨v, Or.inr (Or.inr (Or.inl ⟨by simp [twistVertexCrease, hs],
        by simp [twistVertexCrease, hs]⟩))⟩⟩
  · have hsum : (v.1.1 + v.2.1) % 2 = 0 := by omega
    have hs : twistShift v.1.1 v.2.1 = 2 := by simp [twistShift, hr, hc]
    simp only [hsum, ↓reduceIte]
    exact ⟨⟨v, Or.inr (Or.inr (Or.inl ⟨by simp [twistVertexCrease, hs],
        by simp [twistVertexCrease, hs]⟩))⟩,
      ⟨v, Or.inl ⟨by simp [twistVertexCrease, hs], by simp [twistVertexCrease, hs]⟩⟩⟩

private lemma twistCornerRel_symm {m n : ℕ}
    {a b : StampCrease (2 * m + 1) (2 * n + 1)}
    (h : ∃ w : Fin (2 * m) × Fin (2 * n),
      (a = twistVertexCrease m n w 1 ∧ b = twistVertexCrease m n w 2) ∨
      (a = twistVertexCrease m n w 2 ∧ b = twistVertexCrease m n w 1) ∨
      (a = twistVertexCrease m n w 3 ∧ b = twistVertexCrease m n w 0) ∨
      (a = twistVertexCrease m n w 0 ∧ b = twistVertexCrease m n w 3)) :
    ∃ w : Fin (2 * m) × Fin (2 * n),
      (b = twistVertexCrease m n w 1 ∧ a = twistVertexCrease m n w 2) ∨
      (b = twistVertexCrease m n w 2 ∧ a = twistVertexCrease m n w 1) ∨
      (b = twistVertexCrease m n w 3 ∧ a = twistVertexCrease m n w 0) ∨
      (b = twistVertexCrease m n w 0 ∧ a = twistVertexCrease m n w 3) := by
  rcases h with ⟨w, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact ⟨w, Or.inr (Or.inl ⟨h2, h1⟩)⟩
  · exact ⟨w, Or.inl ⟨h2, h1⟩⟩
  · exact ⟨w, Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))⟩
  · exact ⟨w, Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))⟩

/-- **General 2D `(2m + 1) × (2n + 1)` square-twist tessellation** (`\label{fig:sqtwist}`,
`\label{sec:sqtwist}`): for every `1 ≤ m` and `1 ≤ n`, constructs a `SquareTwistPattern` on
`StampCrease (2 * m + 1) (2 * n + 1)` with `4 * m * n` interior vertices and
`(2 * m + 1) * (2 * n + 1)` faces (`2 * m * n + m + n` flippable non-rectangular faces). -/
def squareTwistGrid (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    SquareTwistPattern (StampCrease (2 * m + 1) (2 * n + 1)) (Fin (2 * m) × Fin (2 * n))
      (TwistRectFace m n) (TwistNonrectFace m n) where
  vertexCrease := twistVertexCrease m n
  vertexCrease_injective := twistVertexCrease_injective m n
  boundary := twistGridBoundary m n
  rectOf := twistRectOf m n
  nonrectOf := twistNonrectOf m n
  mem_boundary_inl := mem_twistGridBoundary_inl
  mem_boundary_inr := mem_twistGridBoundary_inr
  boundary_inr_nonempty f := by
    rcases f with ⟨⟨i, j⟩, hf⟩
    by_cases hi : i.1 < 2 * m
    · refine ⟨.horiz ⟨i.1, hi⟩ j, ?_⟩
      simp [twistGridBoundary, mem_stampFaceBoundary_horiz]
    · refine ⟨.horiz ⟨i.1 - 1, by omega⟩ j, ?_⟩
      rw [twistGridBoundary, mem_stampFaceBoundary_horiz]
      exact Or.inr (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
  nonrectOf_45 v := by
    by_cases hr : v.1.1 % 2 = 0 <;> by_cases hc : v.2.1 % 2 = 0
    · have hs : twistShift v.1.1 v.2.1 = 0 := by simp [twistShift, hr, hc]
      have h1 : ¬ (v.1.1 + v.2.1) % 2 = 1 := by omega
      have h2 : (v.1.1 + (v.2.1 + 1)) % 2 = 1 := by omega
      simp [twistVertexCrease, hs, twistRawCrease, twistNonrectOf, h1, h2]
    · have hs : twistShift v.1.1 v.2.1 = 1 := by simp [twistShift, hr, hc]
      have h1 : ¬ (v.1.1 + (v.2.1 + 1)) % 2 = 1 := by omega
      have h2 : ¬ ((v.1.1 + 1) + v.2.1) % 2 = 1 := by omega
      simp [twistVertexCrease, hs, twistRawCrease, twistNonrectOf, h1, h2]
    · have hs : twistShift v.1.1 v.2.1 = 3 := by simp [twistShift, hr, hc]
      have h1 : (v.1.1 + v.2.1) % 2 = 1 := by omega
      simp [twistVertexCrease, hs, twistRawCrease, twistNonrectOf, h1]
    · have hs : twistShift v.1.1 v.2.1 = 2 := by simp [twistShift, hr, hc]
      have h1 : ((v.1.1 + 1) + v.2.1) % 2 = 1 := by omega
      have h2 : ¬ (v.1.1 + v.2.1) % 2 = 1 := by omega
      simp [twistVertexCrease, hs, twistRawCrease, twistNonrectOf, h1, h2]
  nonrectOf_135 v := by
    by_cases hr : v.1.1 % 2 = 0 <;> by_cases hc : v.2.1 % 2 = 0
    · have hs : twistShift v.1.1 v.2.1 = 0 := by simp [twistShift, hr, hc]
      have h1 : ((v.1.1 + 1) + v.2.1) % 2 = 1 := by omega
      have h2 : ¬ (v.1.1 + v.2.1) % 2 = 1 := by omega
      simp [twistVertexCrease, hs, twistRawCrease, twistNonrectOf, h1, h2]
    · have hs : twistShift v.1.1 v.2.1 = 1 := by simp [twistShift, hr, hc]
      have h1 : (v.1.1 + v.2.1) % 2 = 1 := by omega
      simp [twistVertexCrease, hs, twistRawCrease, twistNonrectOf, h1]
    · have hs : twistShift v.1.1 v.2.1 = 3 := by simp [twistShift, hr, hc]
      have h1 : ¬ (v.1.1 + (v.2.1 + 1)) % 2 = 1 := by omega
      have h2 : ¬ ((v.1.1 + 1) + v.2.1) % 2 = 1 := by omega
      simp [twistVertexCrease, hs, twistRawCrease, twistNonrectOf, h1, h2]
    · have hs : twistShift v.1.1 v.2.1 = 2 := by simp [twistShift, hr, hc]
      have h1 : ¬ (v.1.1 + v.2.1) % 2 = 1 := by omega
      have h2 : (v.1.1 + (v.2.1 + 1)) % 2 = 1 := by omega
      simp [twistVertexCrease, hs, twistRawCrease, twistNonrectOf, h1, h2]
  rect_splits_45 g := by
    rcases g with ⟨⟨i, j⟩, hg⟩
    let v : Fin (2 * m) × Fin (2 * n) := (⟨min i.1 (2 * m - 1), by omega⟩,
      ⟨min j.1 (2 * n - 1), by omega⟩)
    refine ⟨v, ?_⟩
    have hi_cases : i.1 = v.1.1 ∨ i.1 = v.1.1 + 1 := by dsimp [v]; omega
    have hj_cases : j.1 = v.2.1 ∨ j.1 = v.2.1 + 1 := by dsimp [v]; omega
    by_cases hr : v.1.1 % 2 = 0 <;> by_cases hc : v.2.1 % 2 = 0
    · have hs : twistShift v.1.1 v.2.1 = 0 := by simp [twistShift, hr, hc]
      simp only [twistVertexCrease, hs, Fin.add_zero, twistRawCrease, twistGridBoundary,
        mem_stampFaceBoundary_vert, mem_stampFaceBoundary_horiz, Prod.mk.injEq, Fin.ext_iff]
      dsimp only at hg ⊢; omega
    · have hs : twistShift v.1.1 v.2.1 = 1 := by simp [twistShift, hr, hc]
      have h1 : (1 + 1 : Fin 4) = 2 := rfl
      have h2 : (2 + 1 : Fin 4) = 3 := rfl
      simp only [twistVertexCrease, hs, h1, h2, twistRawCrease, twistGridBoundary,
        mem_stampFaceBoundary_vert, mem_stampFaceBoundary_horiz, Prod.mk.injEq, Fin.ext_iff]
      dsimp only at hg ⊢; omega
    · have hs : twistShift v.1.1 v.2.1 = 3 := by simp [twistShift, hr, hc]
      have h1 : (1 + 3 : Fin 4) = 0 := rfl
      have h2 : (2 + 3 : Fin 4) = 1 := rfl
      simp only [twistVertexCrease, hs, h1, h2, twistRawCrease, twistGridBoundary,
        mem_stampFaceBoundary_vert, mem_stampFaceBoundary_horiz, Prod.mk.injEq, Fin.ext_iff]
      dsimp only at hg ⊢; omega
    · have hs : twistShift v.1.1 v.2.1 = 2 := by simp [twistShift, hr, hc]
      have h1 : (1 + 2 : Fin 4) = 3 := rfl
      have h2 : (2 + 2 : Fin 4) = 0 := rfl
      simp only [twistVertexCrease, hs, h1, h2, twistRawCrease, twistGridBoundary,
        mem_stampFaceBoundary_vert, mem_stampFaceBoundary_horiz, Prod.mk.injEq, Fin.ext_iff]
      dsimp only at hg ⊢; omega
  face_corner_connected f e he e' he' := by
    rcases f with ⟨⟨i, j⟩, hf⟩
    dsimp only at hf
    let Rel := fun a b : StampCrease (2 * m + 1) (2 * n + 1) ↦
      ∃ w : Fin (2 * m) × Fin (2 * n),
        (a = twistVertexCrease m n w 1 ∧ b = twistVertexCrease m n w 2) ∨
        (a = twistVertexCrease m n w 2 ∧ b = twistVertexCrease m n w 1) ∨
        (a = twistVertexCrease m n w 3 ∧ b = twistVertexCrease m n w 0) ∨
        (a = twistVertexCrease m n w 0 ∧ b = twistVertexCrease m n w 3)
    have hsymm : ∀ {a b}, Relation.ReflTransGen Rel a b → Relation.ReflTransGen Rel b a := by
      intro a b h; induction h with
      | refl => exact .refl
      | tail _ hbc ih => exact (Relation.ReflTransGen.single (twistCornerRel_symm hbc)).trans ih
    -- Connect every boundary crease of `(i, j)` to a canonical vertical crease `v_hub`
    by_cases hj : j.1 < 2 * n
    · let hub : StampCrease (2 * m + 1) (2 * n + 1) := .vert i ⟨j.1, hj⟩
      have h_to_hub : ∀ x ∈ twistGridBoundary m n (.inr ⟨(i, j), hf⟩),
          Relation.ReflTransGen Rel x hub := by
        intro x hx
        cases x with
        | horiz r c =>
          simp only [twistGridBoundary, mem_stampFaceBoundary_horiz, Prod.mk.injEq,
            Fin.ext_iff] at hx
          rcases hx with ⟨hri, hcj⟩ | ⟨hri, hcj⟩
          · -- `i.1 = r.1` (`horiz i j` links to `vert i j` at vertex `(i, j)`)
            have hi : i.1 < 2 * m := by have := r.2; omega
            let w : Fin (2 * m) × Fin (2 * n) := (⟨i.1, hi⟩, ⟨j.1, hj⟩)
            have hw_odd : (w.1.1 + w.2.1) % 2 ≠ 0 := by dsimp [w]; omega
            have hrel := twistCornerRel_raw (m := m) (n := n) w
            simp only [hw_odd, ↓reduceIte] at hrel
            have hx_eq : StampCrease.horiz r c = twistRawCrease w 0 :=
              congrArg₂ StampCrease.horiz (Fin.ext hri.symm) (Fin.ext hcj.symm)
            rw [hx_eq]
            exact .single hrel.1
          · -- `i.1 = r.1 + 1` (`horiz (i-1) j` links to `vert i j` at vertex `(i-1, j)`)
            let w : Fin (2 * m) × Fin (2 * n) := (⟨r.1, r.2⟩, ⟨j.1, hj⟩)
            have hw_ev : (w.1.1 + w.2.1) % 2 = 0 := by dsimp [w]; omega
            have hrel := twistCornerRel_raw (m := m) (n := n) w
            simp only [hw_ev, ↓reduceIte] at hrel
            have hx_eq : StampCrease.horiz r c = twistRawCrease w 0 := by
              dsimp [twistRawCrease, w]
              congr 1; exact Fin.ext (by omega)
            have hhub_eq : hub = twistRawCrease w 3 := by
              dsimp [hub, twistRawCrease, w]
              congr 1; exact Fin.ext (by dsimp; omega)
            rw [hx_eq, hhub_eq]
            exact .single (twistCornerRel_symm hrel.2)
        | vert r c =>
          simp only [twistGridBoundary, mem_stampFaceBoundary_vert, Prod.mk.injEq,
            Fin.ext_iff] at hx
          rcases hx with ⟨hri, hcj⟩ | ⟨hri, hcj⟩
          · have hr_eq : r = i := Fin.ext hri.symm
            have hc_eq : c = ⟨j.1, hj⟩ := Fin.ext hcj.symm
            rw [hr_eq, hc_eq]
          · -- `j.1 = c.1 + 1`, so `0 < j`, link `vert i (j-1)` to `horiz` then to `vert i j`
            have hr_eq : r = i := Fin.ext hri.symm
            rw [hr_eq]
            by_cases hi : i.1 < 2 * m
            · let w₁ : Fin (2 * m) × Fin (2 * n) := (⟨i.1, hi⟩, ⟨c.1, c.2⟩)
              let w₂ : Fin (2 * m) × Fin (2 * n) := (⟨i.1, hi⟩, ⟨j.1, hj⟩)
              have hw₁_ev : (w₁.1.1 + w₁.2.1) % 2 = 0 := by dsimp [w₁]; omega
              have hw₂_odd : (w₂.1.1 + w₂.2.1) % 2 ≠ 0 := by dsimp [w₂]; omega
              have hr₁ := twistCornerRel_raw (m := m) (n := n) w₁
              have hr₂ := twistCornerRel_raw (m := m) (n := n) w₂
              simp only [hw₁_ev, ↓reduceIte] at hr₁
              simp only [hw₂_odd, ↓reduceIte] at hr₂
              have hmid : twistRawCrease w₁ 2 = twistRawCrease w₂ 0 := by
                dsimp [twistRawCrease, w₁, w₂]; congr 1; exact Fin.ext (by dsimp; omega)
              exact (Relation.ReflTransGen.single hr₁.1).trans
                (hmid ▸ Relation.ReflTransGen.single hr₂.1)
            · have hi_pos : 0 < i.1 := by omega
              let w₁ : Fin (2 * m) × Fin (2 * n) := (⟨i.1 - 1, by omega⟩, ⟨c.1, c.2⟩)
              let w₂ : Fin (2 * m) × Fin (2 * n) := (⟨i.1 - 1, by omega⟩, ⟨j.1, hj⟩)
              have hw₁_odd : (w₁.1.1 + w₁.2.1) % 2 ≠ 0 := by dsimp [w₁]; omega
              have hw₂_ev : (w₂.1.1 + w₂.2.1) % 2 = 0 := by dsimp [w₂]; omega
              have hr₁ := twistCornerRel_raw (m := m) (n := n) w₁
              have hr₂ := twistCornerRel_raw (m := m) (n := n) w₂
              simp only [hw₁_odd, ↓reduceIte] at hr₁
              simp only [hw₂_ev, ↓reduceIte] at hr₂
              have hx_eq : StampCrease.vert i c = twistRawCrease w₁ 3 := by
                dsimp [twistRawCrease, w₁]; congr 1; exact Fin.ext (by dsimp; omega)
              have hhub_eq : hub = twistRawCrease w₂ 3 := by
                dsimp [hub, twistRawCrease, w₂]; congr 1; exact Fin.ext (by dsimp; omega)
              have hmid : twistRawCrease w₁ 2 = twistRawCrease w₂ 0 := by
                dsimp [twistRawCrease, w₁, w₂]; congr 1; exact Fin.ext (by dsimp; omega)
              rw [hx_eq, hhub_eq]
              exact (Relation.ReflTransGen.single (twistCornerRel_symm hr₁.2)).trans
                (hmid ▸ Relation.ReflTransGen.single (twistCornerRel_symm hr₂.2))
      exact (h_to_hub e he).trans (hsymm (h_to_hub e' he'))
    · -- `j.1 = 2 * n`, so `i.1` is odd (`0 < i.1 < 2 * m`) and `0 < 2 * n`
      have hj_eq : j.1 = 2 * n := by omega
      have hi_lt : i.1 < 2 * m := by omega
      have hi_pos : 0 < i.1 := by omega
      let hub : StampCrease (2 * m + 1) (2 * n + 1) := .vert i ⟨2 * n - 1, by omega⟩
      have h_to_hub : ∀ x ∈ twistGridBoundary m n (.inr ⟨(i, j), hf⟩),
          Relation.ReflTransGen Rel x hub := by
        intro x hx
        cases x with
        | horiz r c =>
          simp only [twistGridBoundary, mem_stampFaceBoundary_horiz, Prod.mk.injEq,
            Fin.ext_iff] at hx
          rcases hx with ⟨hri, hcj⟩ | ⟨hri, hcj⟩
          · let w : Fin (2 * m) × Fin (2 * n) := (⟨i.1, hi_lt⟩, ⟨2 * n - 1, by omega⟩)
            have hw_ev : (w.1.1 + w.2.1) % 2 = 0 := by dsimp [w]; omega
            have hrel := twistCornerRel_raw (m := m) (n := n) w
            simp only [hw_ev, ↓reduceIte] at hrel
            have hx_eq : StampCrease.horiz r c = twistRawCrease w 2 := by
              dsimp [twistRawCrease, w]
              congr 1 <;> exact Fin.ext (by dsimp; omega)
            have hhub_eq : hub = twistRawCrease w 1 := rfl
            rw [hx_eq, hhub_eq]
            exact .single (twistCornerRel_symm hrel.1)
          · let w : Fin (2 * m) × Fin (2 * n) := (⟨r.1, r.2⟩, ⟨2 * n - 1, by omega⟩)
            have hw_odd : (w.1.1 + w.2.1) % 2 ≠ 0 := by dsimp [w]; omega
            have hrel := twistCornerRel_raw (m := m) (n := n) w
            simp only [hw_odd, ↓reduceIte] at hrel
            have hx_eq : StampCrease.horiz r c = twistRawCrease w 2 := by
              dsimp [twistRawCrease, w]
              congr 1; exact Fin.ext (by dsimp; omega)
            have hhub_eq : hub = twistRawCrease w 3 := by
              dsimp [hub, twistRawCrease, w]; congr 1; exact Fin.ext (by dsimp; omega)
            rw [hx_eq, hhub_eq]
            exact .single hrel.2
        | vert r c =>
          simp only [twistGridBoundary, mem_stampFaceBoundary_vert, Prod.mk.injEq,
            Fin.ext_iff] at hx
          rcases hx with ⟨_, hcj⟩ | ⟨hri, hcj⟩
          · have := c.2; omega
          · have hr_eq : r = i := Fin.ext hri.symm
            have hc_eq : c = ⟨2 * n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hr_eq, hc_eq]
      exact (h_to_hub e he).trans (hsymm (h_to_hub e' he'))
  baseConfig := twistBaseConfig m n
  baseConfig_valid v := by
    rw [isFoldableFlatVertex_squareTwistAngles_iff]
    by_cases hr : v.1.1 % 2 = 0 <;> by_cases hc : v.2.1 % 2 = 0
    · have hs : twistShift v.1.1 v.2.1 = 0 := by simp [twistShift, hr, hc]
      have hr1 : (v.1.1 + 1) % 2 = 1 := by omega
      simp [twistVertexCrease, hs, twistRawCrease, twistBaseConfig, hr, hc, hr1]
    · have hs : twistShift v.1.1 v.2.1 = 1 := by simp [twistShift, hr, hc]
      have h1 : (1 + 1 : Fin 4) = 2 := rfl
      have h2 : (2 + 1 : Fin 4) = 3 := rfl
      have h3 : (3 + 1 : Fin 4) = 0 := rfl
      have h4 : (0 + 1 : Fin 4) = 1 := rfl
      have hp2 : (v.1.1 + 1) % 2 = v.2.1 % 2 := by omega
      have hc' : 0 ≠ v.2.1 % 2 := Ne.symm hc
      simp [twistVertexCrease, hs, h1, h2, h3, h4, twistRawCrease, twistBaseConfig, hr, hc', hp2]
    · have hs : twistShift v.1.1 v.2.1 = 3 := by simp [twistShift, hr, hc]
      have h1 : (1 + 3 : Fin 4) = 0 := rfl
      have h2 : (2 + 3 : Fin 4) = 1 := rfl
      have h3 : (3 + 3 : Fin 4) = 2 := rfl
      have h4 : (0 + 3 : Fin 4) = 3 := rfl
      have hp1 : v.1.1 % 2 ≠ v.2.1 % 2 := by omega
      have hp2 : (v.1.1 + 1) % 2 = v.2.1 % 2 := by omega
      simp [twistVertexCrease, hs, h1, h2, h3, h4, twistRawCrease, twistBaseConfig, hr, hp1, hp2]
    · have hs : twistShift v.1.1 v.2.1 = 2 := by simp [twistShift, hr, hc]
      have h1 : (1 + 2 : Fin 4) = 3 := rfl
      have h2 : (2 + 2 : Fin 4) = 0 := rfl
      have h3 : (3 + 2 : Fin 4) = 1 := rfl
      have h4 : (0 + 2 : Fin 4) = 2 := rfl
      have hp1 : v.1.1 % 2 = v.2.1 % 2 := by omega
      have hr1 : (v.1.1 + 1) % 2 = 0 := by omega
      have hc1 : v.2.1 % 2 = 1 := by omega
      simp [twistVertexCrease, hs, h1, h2, h3, h4, twistRawCrease, twistBaseConfig, hp1, hr1, hc1]

/-- Exact face count `(2 * m + 1) * (2 * n + 1)` of `squareTwistGrid m n`. -/
theorem card_faces_squareTwistGrid (m n : ℕ) :
    Fintype.card (TwistRectFace m n ⊕ TwistNonrectFace m n) = (2 * m + 1) * (2 * n + 1) := by
  let e : TwistRectFace m n ⊕ TwistNonrectFace m n ≃ Fin (2 * m + 1) × Fin (2 * n + 1) :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun p ↦ if h : (p.1.1 + p.2.1) % 2 = 0 then .inl ⟨p, h⟩
        else .inr ⟨p, by omega⟩
      left_inv := by
        rintro (⟨p, hp⟩ | ⟨p, hp⟩)
        · simp [hp]
        · have : ¬ (p.1.1 + p.2.1) % 2 = 0 := by omega
          simp [this]
      right_inv := fun p ↦ by dsimp only; split_ifs <;> rfl }
  rw [Fintype.card_congr e]
  simp

/-- Mixing-time bound `O(N log N)` (`N = (2 * m + 1) * (2 * n + 1)`) for the general 2D
`squareTwistGrid m n` family (`1 ≤ m`, `1 ≤ n`). -/
theorem mixingTime_squareTwistGrid_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    let T := squareTwistGrid m n hm hn
    let N := (2 * m + 1) * (2 * n + 1)
    ((faceFlipMatrix T.IsValid T.boundary).mixingTime
      (uniformDist (Subtype T.IsValid)) (1 / 4) : ℝ) ≤
      5 * (N : ℝ) * Real.log N := by
  intro T N
  have hcard := card_faces_squareTwistGrid m n
  have h2 : 2 ≤ Fintype.card (TwistRectFace m n ⊕ TwistNonrectFace m n) := by
    rw [hcard]; nlinarith
  have hmix := mixingTime_squareTwist_le T h2
  rw [hcard] at hmix
  simpa [N] using hmix

/-! ### 3. Headline Theorem 1 (`\label{thm:main-lff}`) and Section 6.1 Conjecture -/

private lemma mixingTime_coordFlipLazyMatrix_one_le (d : ℕ) (hd : d ≤ 1) :
    (coordFlipLazyMatrix 1 d).mixingTime (uniformDist (Fin d → Bool)) (1 / 4) ≤ 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · have hsub : Subsingleton (Fin 0 → Bool) := inferInstance
    refine Matrix.mixingTime_le_of_le (Matrix.maxTvDist_le_of_forall (by norm_num) fun ν hν ↦ ?_)
    have hzero : ∀ x : Fin 0 → Bool, (ν ᵥ* coordFlipLazyMatrix 1 0 ^ 1) x -
        uniformDist (Fin 0 → Bool) x = 0 := fun x ↦ by
      have hprob :=
        (isStochasticMatrix_coordFlipLazyMatrix (by decide : 0 < 1)
          (Nat.zero_le 1)).vecMul_isProbDist hν
      have : Unique (Fin 0 → Bool) := uniqueOfSubsingleton x
      have h1 : (ν ᵥ* coordFlipLazyMatrix 1 0 ^ 1) x = 1 := by
        rw [pow_one, ← hprob.sum_eq_one, Fintype.sum_subsingleton _ x]
      have h2 : uniformDist (Fin 0 → Bool) x = 1 := by
        simp [uniformDist_apply, Fintype.card_unique]
      rw [pow_one] at h1 ⊢
      linarith
    rw [tvDistVec_apply]
    simp_rw [hzero]
    simp
  · have hd_eq : d = 1 := by omega
    subst hd_eq
    refine Matrix.mixingTime_le_of_le (Matrix.maxTvDist_le_of_forall (by norm_num) fun ν hν ↦ ?_)
    let b₀ : Fin 1 → Bool := fun _ ↦ false
    let b₁ : Fin 1 → Bool := fun _ ↦ true
    have hb_ne : b₀ ≠ b₁ := fun h ↦ by simpa [b₀, b₁] using congrFun h 0
    have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {b₀, b₁} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hx : x 0
      · exact Or.inl (funext fun i ↦ by fin_cases i; exact hx)
      · exact Or.inr (funext fun i ↦ by fin_cases i; exact hx)
    have hentry : ∀ x y : Fin 1 → Bool, coordFlipLazyMatrix 1 1 x y = 1 / 2 := by
      intro x y
      rw [coordFlipLazyMatrix_apply]
      have hcard : (Finset.univ.filter fun i : Fin 1 ↦ flipBoolAt i x = y).card =
          if x = y then 0 else 1 := by
        by_cases hxy : x = y
        · subst hxy
          rw [ite_eq_left rfl, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _; fin_cases i; intro h
          have h0 := congrFun h 0
          simp [flipBoolAt_apply] at h0
        · rw [ite_eq_right hxy]
          have hfl : flipBoolAt 0 x = y := by
            ext i
            rw [Subsingleton.elim i 0, flipBoolAt_apply, ite_eq_left rfl]
            cases hx : x 0 <;> cases hy : y 0
            · exact absurd (funext fun j ↦ by
                rw [Subsingleton.elim j 0]; exact hx.trans hy.symm) hxy
            · rfl
            · rfl
            · exact absurd (funext fun j ↦ by
                rw [Subsingleton.elim j 0]; exact hx.trans hy.symm) hxy
          have hf : (Finset.univ.filter fun i : Fin 1 ↦ flipBoolAt i x = y) = {0} := by
            ext i; fin_cases i; simp [hfl]
          rw [hf, Finset.card_singleton]
      rw [hcard]
      split_ifs <;> norm_num
    have hvec : ν ᵥ* coordFlipLazyMatrix 1 1 ^ 1 = uniformDist (Fin 1 → Bool) := by
      ext y
      have hs := hν.sum_eq_one
      rw [huniv, Finset.sum_pair hb_ne] at hs
      rw [pow_one, Matrix.vecMul, dotProduct, huniv, Finset.sum_pair hb_ne, hentry, hentry,
        uniformDist_apply]
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      linarith
    rw [hvec, tvDistVec_self]
    norm_num

/-- **Unified polynomial face-flip mixing (`\label{thm:main-lff}`)**: the lazy face-flip Markov
chains on locally flat-foldable MV assignments of the square twist, the square grid `S_{m,n}`, the
`m × n` Miura-ori, and the single-vertex crease pattern `C_{2n}` all mix in polynomial time with
respect to the number of faces (for every pattern with `≥ 1` faces). -/
theorem thm_main_lff.{u} :
    ∃ C > 0,
      (∀ {E V F_rect F_nonrect : Type u} [Fintype E] [DecidableEq E] [Fintype V]
          [Fintype F_rect] [Fintype F_nonrect]
          (T : SquareTwistPattern E V F_rect F_nonrect),
        1 ≤ Fintype.card (F_rect ⊕ F_nonrect) →
        ((faceFlipMatrix T.IsValid T.boundary).mixingTime
          (uniformDist (Subtype T.IsValid)) (1 / 4) : ℝ) ≤
          C * (Fintype.card (F_rect ⊕ F_nonrect) : ℝ) ^ 2) ∧
      (∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n →
        ((faceFlipMatrix (IsLocallyMaekawaGrid (m := m) (n := n))
          (stampFaceBoundary m n)).mixingTime
          (uniformDist (Subtype (IsLocallyMaekawaGrid (m := m) (n := n)))) (1 / 4) : ℝ) ≤
          C * ((m * n : ℕ) : ℝ) ^ 2) ∧
      (∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n →
        ((faceFlipMatrix (IsLocallyValidMiura m n) (miuraFaceBoundary m n)).mixingTime
          (uniformDist (Subtype (IsLocallyValidMiura m n))) (1 / 4) : ℝ) ≤
          C * ((m * n : ℕ) : ℝ) ^ 9) ∧
      (∀ {n : ℕ}, 1 ≤ n →
        ((faceFlipMatrix (C2nValid n) (c2nFaceBoundary n)).mixingTime
          (uniformDist (Subtype (C2nValid n))) (1 / 4) : ℝ) ≤
          C * ((2 * n : ℕ) : ℝ) ^ 6) := by
  classical
  obtain ⟨Cm, hCm, hmiura⟩ := miura_faceFlip_mixing
  obtain ⟨Cs, hCs, hsv⟩ := prop_single_vertex_MC
  let C : ℝ := max (max 5 Cm) Cs
  have hC5 : (5 : ℝ) ≤ C := (le_max_left 5 Cm).trans (le_max_left _ _)
  have hCCm : Cm ≤ C := (le_max_right 5 Cm).trans (le_max_left _ _)
  have hCCs : Cs ≤ C := le_max_right _ _
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) hC5
  refine ⟨C, hC_pos, ?_, ?_, ?_, ?_⟩
  · intro E V F_rect F_nonrect _ _ _ _ _ T hN1
    let N := Fintype.card (F_rect ⊕ F_nonrect)
    by_cases hN2 : 2 ≤ N
    · have hup := mixingTime_squareTwist_le T hN2
      have hlog : Real.log (N : ℝ) ≤ (N : ℝ) :=
        (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (by omega))).trans (by linarith)
      calc ((faceFlipMatrix T.IsValid T.boundary).mixingTime
              (uniformDist (Subtype T.IsValid)) (1 / 4) : ℝ)
          ≤ 5 * (N : ℝ) * Real.log (N : ℝ) := hup
        _ ≤ 5 * (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = 5 * (N : ℝ) ^ 2 := by ring
        _ ≤ C * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hC5 (sq_nonneg _)
    · have hN_eq : N = 1 := by omega
      have : Nonempty (F_rect ⊕ F_nonrect) := Fintype.card_pos_iff.mp (by omega)
      have hd_le : Fintype.card F_nonrect ≤ 1 := by
        have hs : N = Fintype.card F_rect + Fintype.card F_nonrect := Fintype.card_sum
        omega
      have hunif :
          uniformDist (Subtype T.IsValid) ∘ T.configEquivHypercube.symm =
            uniformDist (Fin (Fintype.card F_nonrect) → Bool) := by
        ext u
        simp [Function.comp_apply, uniformDist_apply, Fintype.card_congr T.configEquivHypercube]
      have heq := Matrix.mixingTime_eq_of_equiv T.configEquivHypercube
        T.coordFlipLazyMatrix_configEquivHypercube (uniformDist (Subtype T.IsValid)) (1 / 4)
      rw [hunif] at heq
      have hle1 : (faceFlipMatrix T.IsValid T.boundary).mixingTime
          (uniformDist (Subtype T.IsValid)) (1 / 4) ≤ 1 := by
        rw [← heq]
        change (coordFlipLazyMatrix N (Fintype.card F_nonrect)).mixingTime _ (1 / 4) ≤ 1
        rw [hN_eq]
        exact mixingTime_coordFlipLazyMatrix_one_le _ hd_le
      have hleR : ((faceFlipMatrix T.IsValid T.boundary).mixingTime
          (uniformDist (Subtype T.IsValid)) (1 / 4) : ℝ) ≤ 1 := by exact_mod_cast hle1
      change _ ≤ C * (N : ℝ) ^ 2
      rw [hN_eq]
      push_cast; linarith
  · intro m n hm hn
    by_cases hmn : 2 ≤ m * n
    · have hup := mixingTime_squareGrid_le hm hn hmn
      have hlog : Real.log ((m : ℝ) * (n : ℝ)) ≤ ((m * n : ℕ) : ℝ) := by
        rw [show (m : ℝ) * (n : ℝ) = ((m * n : ℕ) : ℝ) by push_cast; ring]
        exact (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (by omega))).trans (by linarith)
      calc ((faceFlipMatrix (IsLocallyMaekawaGrid (m := m) (n := n))
              (stampFaceBoundary m n)).mixingTime
              (uniformDist (Subtype (IsLocallyMaekawaGrid (m := m) (n := n)))) (1 / 4) : ℝ)
          ≤ 5 * ((m * n : ℕ) : ℝ) * Real.log ((m : ℝ) * (n : ℝ)) := hup
        _ ≤ 5 * ((m * n : ℕ) : ℝ) * ((m * n : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = 5 * ((m * n : ℕ) : ℝ) ^ 2 := by ring
        _ ≤ C * ((m * n : ℕ) : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hC5 (sq_nonneg _)
    · have hm1 : m = 1 := by nlinarith
      have hn1 : n = 1 := by nlinarith
      subst hm1 hn1
      rw [mixingTime_squareGrid_one_one, Nat.cast_zero]
      positivity
  · intro m n hm hn
    have hup := hmiura m n hm hn
    have hm1R : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm49 : (m : ℝ) ^ 4 ≤ (m : ℝ) ^ 9 := pow_le_pow_right₀ hm1R (by decide)
    calc ((faceFlipMatrix (IsLocallyValidMiura m n) (miuraFaceBoundary m n)).mixingTime
            (uniformDist (Subtype (IsLocallyValidMiura m n))) (1 / 4) : ℝ)
        ≤ Cm * (m : ℝ) ^ 4 * (n : ℝ) ^ 9 := hup
      _ ≤ C * (m : ℝ) ^ 9 * (n : ℝ) ^ 9 := by
          have h1 : Cm * (m : ℝ) ^ 4 ≤ C * (m : ℝ) ^ 9 :=
            (mul_le_mul_of_nonneg_right hCCm (by positivity)).trans
              (mul_le_mul_of_nonneg_left hm49 hC_pos.le)
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = C * ((m * n : ℕ) : ℝ) ^ 9 := by push_cast; ring
  · intro n hn
    by_cases hn2 : 2 ≤ n
    · have hup := hsv hn2
      have hlog : Real.log (n : ℝ) ≤ (n : ℝ) :=
        (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (by omega))).trans (by linarith)
      have hn_le : (n : ℝ) ^ 6 ≤ ((2 * n : ℕ) : ℝ) ^ 6 := by
        refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 6
        exact_mod_cast (by omega : n ≤ 2 * n)
      calc ((faceFlipMatrix (C2nValid n) (c2nFaceBoundary n)).mixingTime
              (uniformDist (Subtype (C2nValid n))) (1 / 4) : ℝ)
          ≤ Cs * (n : ℝ) ^ 5 * Real.log (n : ℝ) := hup
        _ ≤ Cs * (n : ℝ) ^ 5 * (n : ℝ) := mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = Cs * (n : ℝ) ^ 6 := by ring
        _ ≤ C * ((2 * n : ℕ) : ℝ) ^ 6 :=
            (mul_le_mul_of_nonneg_right hCCs (by positivity)).trans
              (mul_le_mul_of_nonneg_left hn_le hC_pos.le)
    · have hn1 : n = 1 := by omega
      subst hn1
      rw [singleVertex_mixingTime_one]
      push_cast; linarith

/-- **Section 6.1 Conjecture (`main.tex:750-752`)**: canonical paper-namespace alias for
`OrigamiFlatFold.TriangleLatticeMixingConjecture`, asserting $O(m n \log(m n))$ mixing of the
face-flip Markov chain on the $m \times n$ triangle-lattice crease pattern $T_{m,n}$. -/
abbrev TriangleLatticeMixingConjecture : Prop :=
  OrigamiFlatFold.TriangleLatticeMixingConjecture

/-- Logical characterization of `Papers.arxiv_2502_04279.TriangleLatticeMixingConjecture`. -/
theorem triangleLatticeMixingConjecture_iff_paper :
    TriangleLatticeMixingConjecture ↔
      ∃ C > 0, ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → 2 ≤ m * n →
        ((faceFlipMatrix (IsLocallyValidTriLattice m n) (triLatticeFaceBoundary m n)).mixingTime
          (uniformDist (Subtype (IsLocallyValidTriLattice m n))) (1 / 4) : ℝ) ≤
          C * ((m * n : ℕ) : ℝ) * Real.log (m * n) :=
  OrigamiFlatFold.triangleLatticeMixingConjecture_iff

end Papers.arxiv_2502_04279
