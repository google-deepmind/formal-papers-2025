module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franciszek Kobus, "Certain Representation
   of the Rationals With Bounded Partial Quotients", arXiv:2504.07970 (v4),
   https://arxiv.org/abs/2504.07970. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07970.InverseRepresentation
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractal Triangle Structure of `{1, 2}` Collatz Representations

This module formalizes the first part of Section 3 of *Collatz Representations With Bounded Partial
Quotients* (`arXiv:2504.07970v4`): finite and infinite `{1, 2}` sequences, the planar points
`pointRelated A = (C⁻¹[A, (2)], C⁻¹[A, (1)])` in `EuclideanSpace ℝ (Fin 2)`, the pictures `P_n`
and triangulated graphs `triangleGraph n`, injectivity and vertex incidence counts, Lemma 3.5
(`\label{statements}`), Hypotheses 1 and 2 (self-similar right triangles with scaling `2/3` and
`4/3`, and enclosure by `y = x`, `x = 1`, `y = -1`), Theorem 3.6 (`C⁻¹[A, 1ⁿ, (2)] → C⁻¹[A, (1)]`),
and Remark 3.7 (`C⁻¹[A, 2ⁿ, (1)] → -∞`).

## Main declarations

- `Papers.«arxiv-2504.07970».IsOneTwo`, `Papers.«arxiv-2504.07970».IsOneTwoList`,
  `Papers.«arxiv-2504.07970».IsOneTwoSeq`: membership in `{1, 2}` for entries, lists, and infinite
  sequences.
- `Papers.«arxiv-2504.07970».pointRelated`, `Papers.«arxiv-2504.07970».pointRelated_injective`:
  Definition 3.1 (`P(A) ∈ ℝ²`) and global injectivity on finite lists.
- `Papers.«arxiv-2504.07970».pictureGraph`, `Papers.«arxiv-2504.07970».triangleGraph`,
  `Papers.«arxiv-2504.07970».pictureSet`, `Papers.«arxiv-2504.07970».triangleSet`:
  the planar pictures `P_n` and exact incidence counts.
- `Papers.«arxiv-2504.07970».lemma_statements_one`,
  `Papers.«arxiv-2504.07970».lemma_statements_two`,
  `Papers.«arxiv-2504.07970».lemma_statements_three`: Lemma 3.5 (`\label{statements}`).
- `Papers.«arxiv-2504.07970».triangle_sim_one`, `Papers.«arxiv-2504.07970».triangle_sim_two`,
  `Papers.«arxiv-2504.07970».triangle_homothety`: Hypothesis 1 (triangle similarity with factors
  `2/3` and `4/3` and parallel corresponding sides).
- `Papers.«arxiv-2504.07970».triangleSet_bounds`, `Papers.«arxiv-2504.07970».pictureSet_bounds`:
  Hypothesis 2 (`x ≤ 1`, `y ≤ -1`, `y < x`).
- `Papers.«arxiv-2504.07970».tendsto_evPeriodicRat_append_replicate_one`: Theorem 3.6.
- `Papers.«arxiv-2504.07970».tendsto_evPeriodicRat_append_replicate_two_atBot`: Remark 3.7.

## Source correspondence

- `main.tex` Section 3:
  - Definition (line 146): `pointRelated`.
  - Construction & Figures 1–2 (lines 158–199, 210): `pictureGraph`, `triangleGraph`,
    `pictureSet`, `triangleSet`, neighbor-set incidence theorems.
  - Hypotheses 1–2 (lines 204–205): `triangle_sim_one`, `triangle_sim_two`, `triangleSet_bounds`.
  - Lemma `\label{statements}` (lines 212–219): `lemma_statements_one`, `lemma_statements_two`,
    `lemma_statements_three`.
  - Theorem (lines 222–225) & Remark (lines 227–231):
    `evPeriodicRat_append_replicate_one_sub`,
    `tendsto_evPeriodicRat_append_replicate_one`,
    `evPeriodicRat_append_replicate_two_sub`,
    `tendsto_evPeriodicRat_append_replicate_two_atBot`.

## Formalization notes

- Line 158 omits the hypotenuse segments `P(A, 1) -- P(A, 2)` appearing in Figures 1–2 and
  Hypothesis 1; line 210 claims every vertex of length `< n` has degree 4, whereas the root `[]`
  always has degree `2` (`triangleGraph_neighborSet_nil`, `triangleGraph_degree_nil_ne_four`).
- Line 225 omits the factor `2 ^ wordSum A` in the difference formula for
  `C⁻¹[A, 1ⁿ, (2)] - C⁻¹[A, (1)]`, giving `2/3` instead of `4/3` at `A = [1], n = 0`
  (`not_diff_formula_without_two_pow_wordSum`).
-/

public section

namespace Papers.arxiv_2504_07970

/-- Predicate asserting a positive integer equals `1` or `2`. -/
def IsOneTwo (c : ℕ+) : Prop :=
  c = 1 ∨ c = 2

/-- Characterization of `IsOneTwo`. -/
theorem isOneTwo_iff (c : ℕ+) : IsOneTwo c ↔ c = 1 ∨ c = 2 := by
  rfl

@[simp]
theorem isOneTwo_one : IsOneTwo 1 := by
  left; rfl

@[simp]
theorem isOneTwo_two : IsOneTwo 2 := by
  right; rfl

/-- Predicate asserting all entries of `A : List ℕ+` belong to `{1, 2}`. -/
def IsOneTwoList (A : List ℕ+) : Prop :=
  ∀ c ∈ A, IsOneTwo c

/-- Definitional unfolding of `IsOneTwoList`. -/
theorem isOneTwoList_def (A : List ℕ+) :
    IsOneTwoList A = (∀ c ∈ A, IsOneTwo c) := by
  rfl

@[simp]
theorem isOneTwoList_nil : IsOneTwoList [] := by
  intro c hc
  simp at hc

@[simp]
theorem isOneTwoList_cons {c : ℕ+} {A : List ℕ+} :
    IsOneTwoList (c :: A) ↔ IsOneTwo c ∧ IsOneTwoList A := by
  simp [isOneTwoList_def]

@[simp]
theorem isOneTwoList_append {A B : List ℕ+} :
    IsOneTwoList (A ++ B) ↔ IsOneTwoList A ∧ IsOneTwoList B := by
  simp only [isOneTwoList_def, List.mem_append]
  exact ⟨fun h ↦ ⟨fun c hc ↦ h c (Or.inl hc), fun c hc ↦ h c (Or.inr hc)⟩,
    fun ⟨hA, hB⟩ c hc ↦ hc.elim (hA c) (hB c)⟩

@[simp]
theorem isOneTwoList_replicate {n : ℕ} {c : ℕ+} (hc : IsOneTwo c) :
    IsOneTwoList (List.replicate n c) := by
  intro x hx
  rw [List.mem_replicate] at hx
  exact hx.2 ▸ hc

/-- Predicate asserting an infinite sequence `s : ℕ → ℕ+` takes values only in `{1, 2}`. -/
def IsOneTwoSeq (s : ℕ → ℕ+) : Prop :=
  ∀ k : ℕ, IsOneTwo (s k)

/-- Definitional unfolding of `IsOneTwoSeq`. -/
theorem isOneTwoSeq_def (s : ℕ → ℕ+) :
    IsOneTwoSeq s = (∀ k : ℕ, IsOneTwo (s k)) := by
  rfl

/-- Rational `x`-coordinate `C⁻¹[A, (2)]` of the point related to `A`. -/
def pointRelatedX (A : List ℕ+) : ℚ :=
  evPeriodicRat A [2]

/-- Rational `y`-coordinate `C⁻¹[A, (1)]` of the point related to `A`. -/
def pointRelatedY (A : List ℕ+) : ℚ :=
  evPeriodicRat A [1]

/-- Definitional unfolding of `pointRelatedX`. -/
theorem pointRelatedX_def (A : List ℕ+) : pointRelatedX A = evPeriodicRat A [2] := by
  rfl

/-- Definitional unfolding of `pointRelatedY`. -/
theorem pointRelatedY_def (A : List ℕ+) : pointRelatedY A = evPeriodicRat A [1] := by
  rfl

/-- Definition 3.1: the point `P(A) = (C⁻¹[A, (2)], C⁻¹[A, (1)])` in `EuclideanSpace ℝ (Fin 2)`
related to a finite sequence `A : List ℕ+`. -/
noncomputable def pointRelated (A : List ℕ+) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(pointRelatedX A : ℝ), (pointRelatedY A : ℝ)]

/-- Definitional unfolding of `pointRelated`. -/
theorem pointRelated_def (A : List ℕ+) :
    pointRelated A = !₂[(pointRelatedX A : ℝ), (pointRelatedY A : ℝ)] := by
  rfl

@[simp]
theorem pointRelated_apply_zero (A : List ℕ+) :
    pointRelated A 0 = (pointRelatedX A : ℝ) := by
  simp [pointRelated_def]

@[simp]
theorem pointRelated_apply_one (A : List ℕ+) :
    pointRelated A 1 = (pointRelatedY A : ℝ) := by
  simp [pointRelated_def]

/-- Exact value of `periodicRat [1] = -1`. -/
@[simp]
theorem periodicRat_singleton_one : periodicRat [1] = -1 := by
  rw [periodicRat_def, wordSum_def, invOffset_cons, invOffset_nil]
  norm_num

/-- Exact value of `periodicRat [2] = 1`. -/
@[simp]
theorem periodicRat_singleton_two : periodicRat [2] = 1 := by
  rw [periodicRat_def, wordSum_def, invOffset_cons, invOffset_nil]
  norm_num

@[simp]
theorem pointRelatedX_nil : pointRelatedX [] = 1 := by
  simp [pointRelatedX_def]

@[simp]
theorem pointRelatedY_nil : pointRelatedY [] = -1 := by
  simp [pointRelatedY_def]

/-- Appending `1` preserves `C⁻¹[A, (1)]`, i.e., `pointRelatedY (A ++ [1]) = pointRelatedY A`. -/
@[simp]
theorem pointRelatedY_append_one (A : List ℕ+) :
    pointRelatedY (A ++ [1]) = pointRelatedY A := by
  rw [pointRelatedY_def, pointRelatedY_def, evPeriodicRat_def, evPeriodicRat_def,
    invWord_append, invWord_cons, invWord_nil, periodicRat_singleton_one]
  congr 1
  rw [invStep_def]
  norm_num

/-- Appending `2` preserves `C⁻¹[A, (2)]`, i.e., `pointRelatedX (A ++ [2]) = pointRelatedX A`. -/
@[simp]
theorem pointRelatedX_append_two (A : List ℕ+) :
    pointRelatedX (A ++ [2]) = pointRelatedX A := by
  rw [pointRelatedX_def, pointRelatedX_def, evPeriodicRat_def, evPeriodicRat_def,
    invWord_append, invWord_cons, invWord_nil, periodicRat_singleton_two]
  congr 1
  rw [invStep_def]
  norm_num

/-- Global injectivity of `A ↦ pointRelated A` on all finite lists `A : List ℕ+`. -/
theorem pointRelated_injective : Function.Injective pointRelated := by
  intro A B hAB
  have hxR : (pointRelatedX A : ℝ) = (pointRelatedX B : ℝ) := by
    simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hAB
  have hyR : (pointRelatedY A : ℝ) = (pointRelatedY B : ℝ) := by
    simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hAB
  have hx : evPeriodicRat A [2] = evPeriodicRat B [2] := Rat.cast_inj.mp hxR
  have hy : evPeriodicRat A [1] = evPeriodicRat B [1] := Rat.cast_inj.mp hyR
  have hs2 : evPeriodicSeq A [2] (by decide) = evPeriodicSeq B [2] (by decide) := by
    rw [← collatzRep_evPeriodicRat A [2] (by decide),
      ← collatzRep_evPeriodicRat B [2] (by decide), hx]
  have hs1 : evPeriodicSeq A [1] (by decide) = evPeriodicSeq B [1] (by decide) := by
    rw [← collatzRep_evPeriodicRat A [1] (by decide),
      ← collatzRep_evPeriodicRat B [1] (by decide), hy]
  have hlen : A.length = B.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h2 := congrFun hs2 A.length
      have h1 := congrFun hs1 A.length
      rw [evPeriodicSeq_ge A [2] (by decide) (le_refl _),
        evPeriodicSeq_lt B [2] (by decide) hlt] at h2
      rw [evPeriodicSeq_ge A [1] (by decide) (le_refl _),
        evPeriodicSeq_lt B [1] (by decide) hlt] at h1
      simp only [Nat.sub_self, Nat.zero_mod, List.getElem_cons_zero] at h1 h2
      exact (by decide : (1 : ℕ+) ≠ (2 : ℕ+)) (h1.trans h2.symm)
    · have h2 := congrFun hs2 B.length
      have h1 := congrFun hs1 B.length
      rw [evPeriodicSeq_lt A [2] (by decide) hlt,
        evPeriodicSeq_ge B [2] (by decide) (le_refl _)] at h2
      rw [evPeriodicSeq_lt A [1] (by decide) hlt,
        evPeriodicSeq_ge B [1] (by decide) (le_refl _)] at h1
      simp only [Nat.sub_self, Nat.zero_mod, List.getElem_cons_zero] at h1 h2
      exact (by decide : (1 : ℕ+) ≠ (2 : ℕ+)) (h1.symm.trans h2)
  refine List.ext_getElem hlen fun i hi _ ↦ ?_
  have h1 := congrFun hs1 i
  rw [evPeriodicSeq_lt A [1] (by decide) hi,
    evPeriodicSeq_lt B [1] (by decide) (hlen ▸ hi)] at h1
  exact h1

/-- Vertex subtype of `{1, 2}` sequences of length `≤ n` for the planar picture `P_n`. -/
abbrev PictureVertex (n : ℕ) : Type :=
  {A : List ℕ+ // IsOneTwoList A ∧ A.length ≤ n}

/-- Adjacency relation for the parent-child tree `P_n` described in line 158 of the source. -/
def IsPictureAdj (n : ℕ) (u v : PictureVertex n) : Prop :=
  v.1 = u.1 ++ [1] ∨ v.1 = u.1 ++ [2] ∨ u.1 = v.1 ++ [1] ∨ u.1 = v.1 ++ [2]

/-- Parent-child tree graph `pictureGraph n` on `PictureVertex n`. -/
def pictureGraph (n : ℕ) : SimpleGraph (PictureVertex n) where
  Adj := IsPictureAdj n
  symm := ⟨fun {u v} h ↦ by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | h | h | h <;>
      · have hlen := congrArg List.length h
        simp only [List.length_append, List.length_singleton] at hlen
        omega⟩

/-- Adjacency relation for the triangulated picture `P_n` shown in Figures 1–2 and discussed in
line 210, adding the hypotenuse edges `P(A, 1) -- P(A, 2)`. -/
def IsTriangleAdj (n : ℕ) (u v : PictureVertex n) : Prop :=
  IsPictureAdj n u v ∨
    ∃ A : List ℕ+, (u.1 = A ++ [1] ∧ v.1 = A ++ [2]) ∨ (u.1 = A ++ [2] ∧ v.1 = A ++ [1])

/-- Triangulated graph `triangleGraph n` on `PictureVertex n`. -/
def triangleGraph (n : ℕ) : SimpleGraph (PictureVertex n) where
  Adj := IsTriangleAdj n
  symm := ⟨fun {u v} h ↦ by
    rcases h with h | ⟨A, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · exact Or.inl ((pictureGraph n).symm.symm u v h)
    · exact Or.inr ⟨A, Or.inr ⟨hv, hu⟩⟩
    · exact Or.inr ⟨A, Or.inl ⟨hv, hu⟩⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | ⟨A, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · exact (pictureGraph n).loopless.irrefl u h
    · exact (by decide : ([1] : List ℕ+) ≠ [2]) (List.append_cancel_left (hu.symm.trans hv))
    · exact (by decide : ([2] : List ℕ+) ≠ [1]) (List.append_cancel_left (hu.symm.trans hv))⟩

/-- Planar line-segment set `pictureSet n` of the parent-child tree `P_n`. -/
noncomputable def pictureSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ (u : PictureVertex n) (v : PictureVertex n) (_ : (pictureGraph n).Adj u v),
    segment ℝ (pointRelated u.1) (pointRelated v.1)

/-- Planar line-segment set `triangleSet n` of the triangulated picture `P_n` (Figures 1–2). -/
noncomputable def triangleSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ (u : PictureVertex n) (v : PictureVertex n) (_ : (triangleGraph n).Adj u v),
    segment ℝ (pointRelated u.1) (pointRelated v.1)

/-- Definitional unfolding of `pictureSet`. -/
theorem pictureSet_def (n : ℕ) :
    pictureSet n = ⋃ (u : PictureVertex n) (v : PictureVertex n) (_ : (pictureGraph n).Adj u v),
      segment ℝ (pointRelated u.1) (pointRelated v.1) := by
  rfl

/-- Definitional unfolding of `triangleSet`. -/
theorem triangleSet_def (n : ℕ) :
    triangleSet n = ⋃ (u : PictureVertex n) (v : PictureVertex n) (_ : (triangleGraph n).Adj u v),
      segment ℝ (pointRelated u.1) (pointRelated v.1) := by
  rfl

/-- Every point of `pictureSet n` lies in `triangleSet n`. -/
theorem pictureSet_subset_triangleSet (n : ℕ) : pictureSet n ⊆ triangleSet n := by
  intro p hp
  simp only [pictureSet, Set.mem_iUnion] at hp
  obtain ⟨u, v, huv, hpseg⟩ := hp
  simp only [triangleSet, Set.mem_iUnion]
  exact ⟨u, v, Or.inl huv, hpseg⟩

/-- Every `pointRelated A` with `IsOneTwoList A` belongs to `pictureSet (A.length + 1)` (and
hence to `triangleSet (A.length + 1)`). -/
theorem pointRelated_mem_pictureSet {A : List ℕ+} (hA : IsOneTwoList A) :
    pointRelated A ∈ pictureSet (A.length + 1) := by
  rw [pictureSet_def]
  simp only [Set.mem_iUnion]
  let u : PictureVertex (A.length + 1) := ⟨A, hA, Nat.le_succ _⟩
  let v : PictureVertex (A.length + 1) := ⟨A ++ [1], isOneTwoList_append.mpr
    ⟨hA, isOneTwoList_cons.mpr ⟨isOneTwo_one, isOneTwoList_nil⟩⟩, by simp⟩
  exact ⟨u, v, Or.inl rfl, left_mem_segment ℝ _ _⟩

private lemma append_singleton_inj {A B : List ℕ+} {x y : ℕ+} (h : A ++ [x] = B ++ [y]) :
    A = B ∧ x = y := by
  have hlen : A.length = B.length := by
    have h' := congrArg List.length h
    simp only [List.length_append, List.length_singleton] at h'
    omega
  obtain ⟨hAB, hxy⟩ := List.append_inj h hlen
  simp only [List.cons.injEq, and_true] at hxy
  exact ⟨hAB, hxy⟩

private lemma eq_append_one_or_two {A : List ℕ+} (hA : IsOneTwoList A) (hne : A ≠ []) :
    ∃ B : List ℕ+, ∃ c : ℕ+, IsOneTwoList B ∧ IsOneTwo c ∧ A = B ++ [c] := by
  refine ⟨A.dropLast, A.getLast hne, ?_, ?_, (List.dropLast_append_getLast hne).symm⟩
  · exact fun x hx ↦ hA x (List.dropLast_subset _ hx)
  · exact hA _ (List.getLast_mem hne)

/-- Incidence count at the root `[]` in `triangleGraph n` for `1 ≤ n`: `[]` has exactly `2`
neighbors (`[1]` and `[2]`), even though `[].length = 0 < n`. -/
theorem triangleGraph_neighborSet_nil {n : ℕ} (hn : 1 ≤ n) :
    let v₀ : PictureVertex n := ⟨[], isOneTwoList_nil, by simp⟩
    let v₁ : PictureVertex n := ⟨[1], by simp, by simp; omega⟩
    let v₂ : PictureVertex n := ⟨[2], by simp, by simp; omega⟩
    (triangleGraph n).neighborSet v₀ = {v₁, v₂} ∧
      ((triangleGraph n).neighborSet v₀).ncard = 2 := by
  intro v₀ v₁ v₂
  have hset : (triangleGraph n).neighborSet v₀ = {v₁, v₂} := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      rcases h with (h | h | h | h) | ⟨A, ⟨h0, _⟩ | ⟨h0, _⟩⟩
      · left; ext1; exact h
      · right; ext1; exact h
      · have hlen := congrArg List.length h; simp [v₀] at hlen
      · have hlen := congrArg List.length h; simp [v₀] at hlen
      · have hlen := congrArg List.length h0; simp [v₀] at hlen
      · have hlen := congrArg List.length h0; simp [v₀] at hlen
    · rintro (rfl | rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
  refine ⟨hset, ?_⟩
  rw [hset]
  exact Set.ncard_pair fun h ↦ (by decide : ([1] : List ℕ+) ≠ [2]) (congrArg Subtype.val h)

/-- Counterexample to the claim at line 210 of the source that every vertex obtained after `< n`
steps meets `4` line segments: at `n = 2`, the root `[]` has length `0 < 2` yet degree `2`. -/
theorem triangleGraph_degree_nil_ne_four :
    let v₀ : PictureVertex 2 := ⟨[], isOneTwoList_nil, by decide⟩
    ((triangleGraph 2).neighborSet v₀).ncard = 2 ∧
      ((triangleGraph 2).neighborSet v₀).ncard ≠ 4 := by
  have h := triangleGraph_neighborSet_nil (n := 2) (by decide)
  exact ⟨h.2, by omega⟩

/-- Incidence count for non-root interior vertices in `triangleGraph n`: any `v` with
`1 ≤ v.1.length` and `v.1.length < n` has exactly `4` neighbors (parent, sibling, and two
children). -/
theorem triangleGraph_neighborSet_inner {n : ℕ} (v : PictureVertex n)
    (hpos : 1 ≤ v.1.length) (hlt : v.1.length < n) :
    ((triangleGraph n).neighborSet v).ncard = 4 := by
  have hne : v.1 ≠ [] := List.ne_nil_of_length_pos hpos
  obtain ⟨B, c, hB, hc, hA⟩ := eq_append_one_or_two v.2.1 hne
  let c' : ℕ+ := if c = 1 then 2 else 1
  have hc' : IsOneTwo c' := by rcases hc with rfl | rfl <;> simp [c']
  have hlenv : v.1.length = B.length + 1 := by simp [hA]
  have hBlen : B.length ≤ n := by omega
  let vp : PictureVertex n := ⟨B, hB, hBlen⟩
  let vs : PictureVertex n := ⟨B ++ [c'], isOneTwoList_append.mpr
    ⟨hB, isOneTwoList_cons.mpr ⟨hc', isOneTwoList_nil⟩⟩, by simp; omega⟩
  let vc₁ : PictureVertex n := ⟨v.1 ++ [1], isOneTwoList_append.mpr ⟨v.2.1, by simp⟩,
    by simp; omega⟩
  let vc₂ : PictureVertex n := ⟨v.1 ++ [2], isOneTwoList_append.mpr ⟨v.2.1, by simp⟩,
    by simp; omega⟩
  have hset : (triangleGraph n).neighborSet v = {vp, vs, vc₁, vc₂} := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      rcases h with (h | h | h | h) | ⟨A, ⟨hv, hw⟩ | ⟨hv, hw⟩⟩
      · right; right; left; ext1; exact h
      · right; right; right; ext1; exact h
      · left; ext1; rw [hA] at h; exact (append_singleton_inj h).1.symm
      · left; ext1; rw [hA] at h; exact (append_singleton_inj h).1.symm
      · rw [hA] at hv
        obtain ⟨rfl, hc1⟩ := append_singleton_inj hv
        right; left; ext1; simp [vs, c', hc1, hw]
      · rw [hA] at hv
        obtain ⟨rfl, hc2⟩ := append_singleton_inj hv
        right; left; ext1; simp [vs, c', hc2, hw]
    · rintro (rfl | rfl | rfl | rfl)
      · rcases hc with rfl | rfl
        · exact Or.inl (Or.inr (Or.inr (Or.inl hA)))
        · exact Or.inl (Or.inr (Or.inr (Or.inr hA)))
      · rcases hc with rfl | rfl
        · exact Or.inr ⟨B, Or.inl ⟨hA, by simp [vs, c']⟩⟩
        · exact Or.inr ⟨B, Or.inr ⟨hA, by simp [vs, c']⟩⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
  rw [hset]
  have hlen_ne : ∀ (x y : PictureVertex n), x.1.length ≠ y.1.length → x ≠ y :=
    fun _ _ hne' heq ↦ hne' (congrArg (fun z : PictureVertex n ↦ z.1.length) heq)
  have hvp_l : vp.1.length = B.length := rfl
  have hvs_l : vs.1.length = B.length + 1 := by simp [vs]
  have hvc1_l : vc₁.1.length = B.length + 2 := by simp [vc₁, hlenv]
  have hvc2_l : vc₂.1.length = B.length + 2 := by simp [vc₂, hlenv]
  have hps : vp ≠ vs := hlen_ne vp vs (by omega)
  have hpc1 : vp ≠ vc₁ := hlen_ne vp vc₁ (by omega)
  have hpc2 : vp ≠ vc₂ := hlen_ne vp vc₂ (by omega)
  have hsc1 : vs ≠ vc₁ := hlen_ne vs vc₁ (by omega)
  have hsc2 : vs ≠ vc₂ := hlen_ne vs vc₂ (by omega)
  have hc12 : vc₁ ≠ vc₂ := fun h ↦
    (by decide : (1 : ℕ+) ≠ 2) (append_singleton_inj (congrArg Subtype.val h)).2
  rw [Set.ncard_insert_of_notMem (by simp [hps, hpc1, hpc2]) (Set.toFinite _),
    Set.ncard_insert_of_notMem (by simp [hsc1, hsc2]) (Set.toFinite _), Set.ncard_pair hc12]

/-- Incidence count for depth-`n` leaves in `triangleGraph n` (`1 ≤ n`): any vertex of length `n`
has exactly `2` neighbors (parent and sibling). -/
theorem triangleGraph_neighborSet_leaf {n : ℕ} (v : PictureVertex n)
    (hpos : 1 ≤ v.1.length) (heq : v.1.length = n) :
    ((triangleGraph n).neighborSet v).ncard = 2 := by
  have hne : v.1 ≠ [] := List.ne_nil_of_length_pos hpos
  obtain ⟨B, c, hB, hc, hA⟩ := eq_append_one_or_two v.2.1 hne
  let c' : ℕ+ := if c = 1 then 2 else 1
  have hc' : IsOneTwo c' := by rcases hc with rfl | rfl <;> simp [c']
  have hlenv : v.1.length = B.length + 1 := by simp [hA]
  have hBlen : B.length ≤ n := by omega
  let vp : PictureVertex n := ⟨B, hB, hBlen⟩
  let vs : PictureVertex n := ⟨B ++ [c'], isOneTwoList_append.mpr
    ⟨hB, isOneTwoList_cons.mpr ⟨hc', isOneTwoList_nil⟩⟩, by simp; omega⟩
  have hset : (triangleGraph n).neighborSet v = {vp, vs} := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      rcases h with (h | h | h | h) | ⟨A, ⟨hv, hw⟩ | ⟨hv, hw⟩⟩
      · have hlen := congrArg List.length h; have := w.2.2; simp at hlen; omega
      · have hlen := congrArg List.length h; have := w.2.2; simp at hlen; omega
      · left; ext1; rw [hA] at h; exact (append_singleton_inj h).1.symm
      · left; ext1; rw [hA] at h; exact (append_singleton_inj h).1.symm
      · rw [hA] at hv
        obtain ⟨rfl, hc1⟩ := append_singleton_inj hv
        right; ext1; simp [vs, c', hc1, hw]
      · rw [hA] at hv
        obtain ⟨rfl, hc2⟩ := append_singleton_inj hv
        right; ext1; simp [vs, c', hc2, hw]
    · rintro (rfl | rfl)
      · rcases hc with rfl | rfl
        · exact Or.inl (Or.inr (Or.inr (Or.inl hA)))
        · exact Or.inl (Or.inr (Or.inr (Or.inr hA)))
      · rcases hc with rfl | rfl
        · exact Or.inr ⟨B, Or.inl ⟨hA, by simp [vs, c']⟩⟩
        · exact Or.inr ⟨B, Or.inr ⟨hA, by simp [vs, c']⟩⟩
  rw [hset]
  exact Set.ncard_pair fun h ↦ by
    have hlen := congrArg (fun z : PictureVertex n ↦ z.1.length) h
    simp [vp, vs] at hlen

/-- Lemma 3.5 (1) (`\label{statements}`):
`C⁻¹[A, (1)] - C⁻¹[A, 2, (1)] = C⁻¹[A, (2)] - C⁻¹[A, 1, (2)]` for any `A : List ℕ+`. -/
theorem lemma_statements_one (A : List ℕ+) :
    evPeriodicRat A [1] - evPeriodicRat (A ++ [2]) [1] =
      evPeriodicRat A [2] - evPeriodicRat (A ++ [1]) [2] := by
  rw [evPeriodicRat_def, evPeriodicRat_def, evPeriodicRat_def, evPeriodicRat_def,
    invWord_append, invWord_append, invWord_sub_invWord, invWord_sub_invWord]
  congr 1
  simp only [invWord_cons, invWord_nil, periodicRat_singleton_one, periodicRat_singleton_two,
    invStep_def]
  norm_num

/-- Lemma 3.5 (2) (`\label{statements}`):
`C⁻¹[A, 2, (1)] - C⁻¹[A, 2, 2, (1)] = (4 / 3) * (C⁻¹[A, (1)] - C⁻¹[A, 2, (1)])`. -/
theorem lemma_statements_two (A : List ℕ+) :
    evPeriodicRat (A ++ [2]) [1] - evPeriodicRat (A ++ [2, 2]) [1] =
      (4 / 3 : ℚ) * (evPeriodicRat A [1] - evPeriodicRat (A ++ [2]) [1]) := by
  rw [evPeriodicRat_def, evPeriodicRat_def, evPeriodicRat_def, invWord_append, invWord_append,
    invWord_sub_invWord, invWord_sub_invWord, mul_left_comm]
  congr 1
  simp only [invWord_cons, invWord_nil, periodicRat_singleton_one, invStep_def]
  norm_num

/-- Lemma 3.5 (3) (`\label{statements}`):
`C⁻¹[A, 1, (2)] - C⁻¹[A, 1, 1, (2)] = (2 / 3) * (C⁻¹[A, (2)] - C⁻¹[A, 1, (2)])`. -/
theorem lemma_statements_three (A : List ℕ+) :
    evPeriodicRat (A ++ [1]) [2] - evPeriodicRat (A ++ [1, 1]) [2] =
      (2 / 3 : ℚ) * (evPeriodicRat A [2] - evPeriodicRat (A ++ [1]) [2]) := by
  rw [evPeriodicRat_def, evPeriodicRat_def, evPeriodicRat_def, invWord_append, invWord_append,
    invWord_sub_invWord, invWord_sub_invWord, mul_left_comm]
  congr 1
  simp only [invWord_cons, invWord_nil, periodicRat_singleton_two, invStep_def]
  norm_num

/-- Leg vector formula for a triangle at `A`: the horizontal leg `P(A) - P(A, 1)` equals
`(L(A), 0)` where `L(A) = (2/3) * (2 ^ wordSum A / 3 ^ A.length) > 0`. -/
theorem pointRelated_sub_append_one (A : List ℕ+) :
    pointRelated A - pointRelated (A ++ [1]) =
      !₂[(2 / 3 : ℝ) * ((2 : ℝ) ^ wordSum A / (3 : ℝ) ^ A.length), 0] := by
  ext i
  fin_cases i
  · change pointRelated A 0 - pointRelated (A ++ [1]) 0 =
      (2 / 3 : ℝ) * ((2 : ℝ) ^ wordSum A / (3 : ℝ) ^ A.length)
    rw [pointRelated_apply_zero, pointRelated_apply_zero, pointRelatedX_def, pointRelatedX_def,
      evPeriodicRat_def, evPeriodicRat_def, invWord_append, ← Rat.cast_sub, invWord_sub_invWord]
    have hdiff : periodicRat [2] - invWord [1] (periodicRat [2]) = (2 / 3 : ℚ) := by
      simp [invStep_def]; norm_num
    rw [hdiff]
    push_cast
    ring
  · change pointRelated A 1 - pointRelated (A ++ [1]) 1 = 0
    simp

/-- Leg vector formula for a triangle at `A`: the vertical leg `P(A) - P(A, 2)` equals
`(0, L(A))` where `L(A) = (2/3) * (2 ^ wordSum A / 3 ^ A.length) > 0`. -/
theorem pointRelated_sub_append_two (A : List ℕ+) :
    pointRelated A - pointRelated (A ++ [2]) =
      !₂[0, (2 / 3 : ℝ) * ((2 : ℝ) ^ wordSum A / (3 : ℝ) ^ A.length)] := by
  ext i
  fin_cases i
  · change pointRelated A 0 - pointRelated (A ++ [2]) 0 = 0
    simp
  · change pointRelated A 1 - pointRelated (A ++ [2]) 1 =
      (2 / 3 : ℝ) * ((2 : ℝ) ^ wordSum A / (3 : ℝ) ^ A.length)
    rw [pointRelated_apply_one, pointRelated_apply_one, pointRelatedY_def, pointRelatedY_def,
      evPeriodicRat_def, evPeriodicRat_def, invWord_append, ← Rat.cast_sub, invWord_sub_invWord]
    have hdiff : periodicRat [1] - invWord [2] (periodicRat [1]) = (2 / 3 : ℚ) := by
      simp [invStep_def]; norm_num
    rw [hdiff]
    push_cast
    ring

/-- Hypothesis 1 (left-adjacent triangle similarity, scaling factor `2 / 3`):
every side of the triangle at `A ++ [1]` equals `(2 / 3)` times the corresponding side of `A`. -/
theorem triangle_sim_one (A : List ℕ+) :
    pointRelated (A ++ [1]) - pointRelated (A ++ [1, 1]) =
        (2 / 3 : ℝ) • (pointRelated A - pointRelated (A ++ [1])) ∧
      pointRelated (A ++ [1]) - pointRelated (A ++ [1, 2]) =
        (2 / 3 : ℝ) • (pointRelated A - pointRelated (A ++ [2])) ∧
      pointRelated (A ++ [1, 1]) - pointRelated (A ++ [1, 2]) =
        (2 / 3 : ℝ) • (pointRelated (A ++ [1]) - pointRelated (A ++ [2])) := by
  have h1 : pointRelated (A ++ [1]) - pointRelated (A ++ [1, 1]) =
      (2 / 3 : ℝ) • (pointRelated A - pointRelated (A ++ [1])) := by
    rw [show (A ++ [1, 1] : List ℕ+) = (A ++ [1]) ++ [1] by simp,
      pointRelated_sub_append_one, pointRelated_sub_append_one]
    ext i
    fin_cases i
    · change (2 / 3 : ℝ) * ((2 : ℝ) ^ wordSum (A ++ [1]) / (3 : ℝ) ^ (A ++ [1]).length) =
        (2 / 3 : ℝ) * ((2 / 3 : ℝ) * ((2 : ℝ) ^ wordSum A / (3 : ℝ) ^ A.length))
      simp [wordSum_append, pow_succ]; ring
    · simp
  have h2 : pointRelated (A ++ [1]) - pointRelated (A ++ [1, 2]) =
      (2 / 3 : ℝ) • (pointRelated A - pointRelated (A ++ [2])) := by
    rw [show (A ++ [1, 2] : List ℕ+) = (A ++ [1]) ++ [2] by simp,
      pointRelated_sub_append_two, pointRelated_sub_append_two]
    ext i
    fin_cases i
    · simp
    · change (2 / 3 : ℝ) * ((2 : ℝ) ^ wordSum (A ++ [1]) / (3 : ℝ) ^ (A ++ [1]).length) =
        (2 / 3 : ℝ) * ((2 / 3 : ℝ) * ((2 : ℝ) ^ wordSum A / (3 : ℝ) ^ A.length))
      simp [wordSum_append, pow_succ]; ring
  refine ⟨h1, h2, ?_⟩
  calc pointRelated (A ++ [1, 1]) - pointRelated (A ++ [1, 2])
      = (pointRelated (A ++ [1]) - pointRelated (A ++ [1, 2])) -
          (pointRelated (A ++ [1]) - pointRelated (A ++ [1, 1])) := by abel
    _ = (2 / 3 : ℝ) • (pointRelated A - pointRelated (A ++ [2])) -
          (2 / 3 : ℝ) • (pointRelated A - pointRelated (A ++ [1])) := by rw [h1, h2]
    _ = (2 / 3 : ℝ) • (pointRelated (A ++ [1]) - pointRelated (A ++ [2])) := by
          rw [← smul_sub]; congr 1; abel

/-- Hypothesis 1 (bottom-adjacent triangle similarity, scaling factor `4 / 3`):
every side of the triangle at `A ++ [2]` equals `(4 / 3)` times the corresponding side of `A`. -/
theorem triangle_sim_two (A : List ℕ+) :
    pointRelated (A ++ [2]) - pointRelated (A ++ [2, 1]) =
        (4 / 3 : ℝ) • (pointRelated A - pointRelated (A ++ [1])) ∧
      pointRelated (A ++ [2]) - pointRelated (A ++ [2, 2]) =
        (4 / 3 : ℝ) • (pointRelated A - pointRelated (A ++ [2])) ∧
      pointRelated (A ++ [2, 1]) - pointRelated (A ++ [2, 2]) =
        (4 / 3 : ℝ) • (pointRelated (A ++ [1]) - pointRelated (A ++ [2])) := by
  have h1 : pointRelated (A ++ [2]) - pointRelated (A ++ [2, 1]) =
      (4 / 3 : ℝ) • (pointRelated A - pointRelated (A ++ [1])) := by
    rw [show (A ++ [2, 1] : List ℕ+) = (A ++ [2]) ++ [1] by simp,
      pointRelated_sub_append_one, pointRelated_sub_append_one]
    ext i
    fin_cases i
    · change (2 / 3 : ℝ) * ((2 : ℝ) ^ wordSum (A ++ [2]) / (3 : ℝ) ^ (A ++ [2]).length) =
        (4 / 3 : ℝ) * ((2 / 3 : ℝ) * ((2 : ℝ) ^ wordSum A / (3 : ℝ) ^ A.length))
      simp [wordSum_append, pow_succ]; ring
    · simp
  have h2 : pointRelated (A ++ [2]) - pointRelated (A ++ [2, 2]) =
      (4 / 3 : ℝ) • (pointRelated A - pointRelated (A ++ [2])) := by
    rw [show (A ++ [2, 2] : List ℕ+) = (A ++ [2]) ++ [2] by simp,
      pointRelated_sub_append_two, pointRelated_sub_append_two]
    ext i
    fin_cases i
    · simp
    · change (2 / 3 : ℝ) * ((2 : ℝ) ^ wordSum (A ++ [2]) / (3 : ℝ) ^ (A ++ [2]).length) =
        (4 / 3 : ℝ) * ((2 / 3 : ℝ) * ((2 : ℝ) ^ wordSum A / (3 : ℝ) ^ A.length))
      simp [wordSum_append, pow_succ]; ring
  refine ⟨h1, h2, ?_⟩
  calc pointRelated (A ++ [2, 1]) - pointRelated (A ++ [2, 2])
      = (pointRelated (A ++ [2]) - pointRelated (A ++ [2, 2])) -
          (pointRelated (A ++ [2]) - pointRelated (A ++ [2, 1])) := by abel
    _ = (4 / 3 : ℝ) • (pointRelated A - pointRelated (A ++ [2])) -
          (4 / 3 : ℝ) • (pointRelated A - pointRelated (A ++ [1])) := by rw [h1, h2]
    _ = (4 / 3 : ℝ) • (pointRelated (A ++ [1]) - pointRelated (A ++ [2])) := by
          rw [← smul_sub]; congr 1; abel

/-- General triangle similarity: any two triangles at `A` and `B` have positively proportional,
parallel corresponding sides with explicit scaling factor
`(2 ^ wordSum B / 3 ^ B.length) / (2 ^ wordSum A / 3 ^ A.length)`. -/
theorem triangle_homothety (A B : List ℕ+) :
    let r : ℝ := ((2 : ℝ) ^ wordSum B / (3 : ℝ) ^ B.length) /
      ((2 : ℝ) ^ wordSum A / (3 : ℝ) ^ A.length)
    pointRelated B - pointRelated (B ++ [1]) = r • (pointRelated A - pointRelated (A ++ [1])) ∧
      pointRelated B - pointRelated (B ++ [2]) =
        r • (pointRelated A - pointRelated (A ++ [2])) := by
  intro r
  have ha_ne : (2 : ℝ) ^ wordSum A / (3 : ℝ) ^ A.length ≠ 0 := by positivity
  rw [pointRelated_sub_append_one, pointRelated_sub_append_one,
    pointRelated_sub_append_two, pointRelated_sub_append_two]
  constructor <;> ext i <;> fin_cases i
  · change (2 / 3 : ℝ) * ((2 : ℝ) ^ wordSum B / (3 : ℝ) ^ B.length) =
      r * ((2 / 3 : ℝ) * ((2 : ℝ) ^ wordSum A / (3 : ℝ) ^ A.length))
    simp only [r]; field_simp [ha_ne]
  · change (0 : ℝ) = r * 0; simp
  · change (0 : ℝ) = r * 0; simp
  · change (2 / 3 : ℝ) * ((2 : ℝ) ^ wordSum B / (3 : ℝ) ^ B.length) =
      r * ((2 / 3 : ℝ) * ((2 : ℝ) ^ wordSum A / (3 : ℝ) ^ A.length))
    simp only [r]; field_simp [ha_ne]

/-- Every finite list `A` satisfies `pointRelatedY A < pointRelatedX A`. -/
theorem pointRelatedY_lt_pointRelatedX (A : List ℕ+) :
    pointRelatedY A < pointRelatedX A := by
  rw [pointRelatedY_def, pointRelatedX_def, ← sub_pos]
  simp only [evPeriodicRat_def, invWord_sub_invWord, periodicRat_singleton_two,
    periodicRat_singleton_one]
  positivity

/-- Every finite list `A` satisfies `pointRelatedY A ≤ -1`. -/
theorem pointRelatedY_le_neg_one (A : List ℕ+) :
    pointRelatedY A ≤ -1 := by
  rw [pointRelatedY_def, evPeriodicRat_def, periodicRat_singleton_one]
  induction A with
  | nil => simp
  | cons c A ih =>
    rw [invWord_cons, invStep_def]
    have hpow : (2 : ℚ) ≤ (2 : ℚ) ^ (c : ℕ) := by
      have hc : 1 ≤ (c : ℕ) := c.pos
      calc (2 : ℚ) = (2 : ℚ) ^ 1 := by norm_num
        _ ≤ (2 : ℚ) ^ (c : ℕ) := by gcongr; norm_num
    have hmul : (2 : ℚ) ^ (c : ℕ) * invWord A (-1) ≤ (2 : ℚ) * (-1) := by nlinarith
    linarith

/-- Every `{1, 2}` list `A` satisfies `pointRelatedX A ≤ 1`. -/
theorem pointRelatedX_le_one {A : List ℕ+} (hA : IsOneTwoList A) :
    pointRelatedX A ≤ 1 := by
  rw [pointRelatedX_def, evPeriodicRat_def, periodicRat_singleton_two]
  induction A with
  | nil => simp
  | cons c A ih =>
    rw [isOneTwoList_cons] at hA
    have ih' := ih hA.2
    rw [invWord_cons, invStep_def]
    rcases hA.1 with rfl | rfl
    · norm_num at *; linarith
    · norm_num at *; linarith

/-- Hypothesis 2: every point `p ∈ triangleSet n` (and in particular `p ∈ pictureSet n`) lies
inside the region `{x ≤ 1, y ≤ -1, y < x}` bounded by `L₁, L₂, L₃`. -/
theorem triangleSet_bounds {n : ℕ} {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ triangleSet n) :
    p 0 ≤ 1 ∧ p 1 ≤ -1 ∧ p 1 < p 0 := by
  simp only [triangleSet, Set.mem_iUnion] at hp
  obtain ⟨u, v, _, a, b, ha, hb, hab, rfl⟩ := hp
  have hu0 : pointRelated u.1 0 ≤ 1 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr (pointRelatedX_le_one u.2.1)
  have hv0 : pointRelated v.1 0 ≤ 1 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr (pointRelatedX_le_one v.2.1)
  have hu1 : pointRelated u.1 1 ≤ -1 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr (pointRelatedY_le_neg_one u.1)
  have hv1 : pointRelated v.1 1 ≤ -1 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr (pointRelatedY_le_neg_one v.1)
  have hu10 : pointRelated u.1 1 < pointRelated u.1 0 := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr (pointRelatedY_lt_pointRelatedX u.1)
  have hv10 : pointRelated v.1 1 < pointRelated v.1 0 := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr (pointRelatedY_lt_pointRelatedX v.1)
  refine ⟨?_, ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | hpa
    · have : 0 < b := by linarith
      nlinarith
    · nlinarith

/-- Hypothesis 2 specialized to `pictureSet n`: every point in `pictureSet n` satisfies
`x ≤ 1`, `y ≤ -1`, and `y < x`. -/
theorem pictureSet_bounds {n : ℕ} {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ pictureSet n) :
    p 0 ≤ 1 ∧ p 1 ≤ -1 ∧ p 1 < p 0 :=
  triangleSet_bounds (pictureSet_subset_triangleSet n hp)

/-- Exact formula for `C⁻¹[A, 1ⁿ, (2)] - C⁻¹[A, (1)]` correcting the missing `2 ^ wordSum A`
factor in line 225 of the source paper. -/
theorem evPeriodicRat_append_replicate_one_sub (A : List ℕ+) (n : ℕ) :
    evPeriodicRat (A ++ List.replicate n 1) [2] - evPeriodicRat A [1] =
      ((2 : ℚ) ^ wordSum A / (3 : ℚ) ^ A.length) * (2 : ℚ) * (2 / 3 : ℚ) ^ n := by
  have hrep1 : evPeriodicRat A [1] = evPeriodicRat (A ++ List.replicate n 1) [1] := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ', ← List.append_assoc, ih]
      exact (pointRelatedY_append_one (A ++ List.replicate n 1)).symm
  rw [hrep1, evPeriodicRat_def, evPeriodicRat_def, invWord_append, invWord_append,
    invWord_sub_invWord, invWord_sub_invWord, wordSum_replicate, List.length_replicate,
    periodicRat_singleton_two, periodicRat_singleton_one]
  simp only [PNat.val_ofNat, mul_one, div_pow]
  field_simp
  ring

/-- Counterexample to the source formula `2 / 3^m * (2/3)^n` at line 225: for `A = [1]` and
`n = 0`, the actual difference `C⁻¹[1, (2)] - C⁻¹[1, (1)]` is `4 / 3`, not `2 / 3`. -/
theorem not_diff_formula_without_two_pow_wordSum :
    evPeriodicRat ([1] ++ List.replicate 0 1) [2] - evPeriodicRat [1] [1] = 4 / 3 ∧
      evPeriodicRat ([1] ++ List.replicate 0 1) [2] - evPeriodicRat [1] [1] ≠
        (2 / (3 : ℚ) ^ ([1] : List ℕ+).length) * (2 / 3 : ℚ) ^ 0 := by
  rw [evPeriodicRat_append_replicate_one_sub]
  simp [wordSum_def]
  norm_num

/-- Theorem 3.6: `lim_{n → ∞} C⁻¹[A, 1ⁿ, (2)] = C⁻¹[A, (1)]` for every `A : List ℕ+`. -/
theorem tendsto_evPeriodicRat_append_replicate_one (A : List ℕ+) :
    Filter.Tendsto (fun n : ℕ ↦ (evPeriodicRat (A ++ List.replicate n 1) [2] : ℝ))
      Filter.atTop (nhds (evPeriodicRat A [1] : ℝ)) := by
  have hdiff :
      (fun n : ℕ ↦ (evPeriodicRat (A ++ List.replicate n 1) [2] : ℝ)) =
        fun n : ℕ ↦ (evPeriodicRat A [1] : ℝ) +
          (((2 : ℝ) ^ wordSum A / (3 : ℝ) ^ A.length) * 2) * (2 / 3 : ℝ) ^ n := by
    funext n
    have hq := evPeriodicRat_append_replicate_one_sub A n
    have hr := congrArg (fun x : ℚ ↦ (x : ℝ)) hq
    push_cast at hr
    linarith
  rw [hdiff]
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hzero : Filter.Tendsto
      (fun n : ℕ ↦ (((2 : ℝ) ^ wordSum A / (3 : ℝ) ^ A.length) * 2) * (2 / 3 : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := ((2 : ℝ) ^ wordSum A / (3 : ℝ) ^ A.length) * 2)).mul hpow
  simpa using (tendsto_const_nhds (x := (evPeriodicRat A [1] : ℝ))).add hzero

/-- Geometric form of Theorem 3.6: `P(A ++ 1ⁿ)` converges to `(C⁻¹[A, (1)], C⁻¹[A, (1)])` on
the diagonal `y = x`. -/
theorem tendsto_pointRelated_append_replicate_one (A : List ℕ+) :
    Filter.Tendsto (fun n : ℕ ↦ pointRelated (A ++ List.replicate n 1))
      Filter.atTop (nhds !₂[(evPeriodicRat A [1] : ℝ), (evPeriodicRat A [1] : ℝ)]) := by
  have hconst : ∀ n : ℕ, pointRelated (A ++ List.replicate n 1) 1 = (evPeriodicRat A [1] : ℝ) := by
    intro n
    induction n with
    | zero => simp [pointRelatedY_def]
    | succ n ih =>
      rw [List.replicate_succ', ← List.append_assoc, pointRelated_apply_one,
        pointRelatedY_append_one]
      simpa using ih
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hx := Metric.tendsto_nhds.mp (tendsto_evPeriodicRat_append_replicate_one A) ε hε
  filter_upwards [hx] with n hn
  have hvec : pointRelated (A ++ List.replicate n 1) -
      !₂[(evPeriodicRat A [1] : ℝ), (evPeriodicRat A [1] : ℝ)] =
      !₂[(evPeriodicRat (A ++ List.replicate n 1) [2] : ℝ) - (evPeriodicRat A [1] : ℝ), 0] := by
    ext i
    fin_cases i
    · change (pointRelatedX (A ++ List.replicate n 1) : ℝ) - (evPeriodicRat A [1] : ℝ) = _
      rfl
    · change pointRelated (A ++ List.replicate n 1) 1 - (evPeriodicRat A [1] : ℝ) = 0
      rw [hconst n, sub_self]
  rw [dist_eq_norm, hvec]
  have hsq : ‖!₂[(evPeriodicRat (A ++ List.replicate n 1) [2] : ℝ) -
      (evPeriodicRat A [1] : ℝ), (0 : ℝ)]‖ ^ 2 =
      |(evPeriodicRat (A ++ List.replicate n 1) [2] : ℝ) - (evPeriodicRat A [1] : ℝ)| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [sq_abs]
  have hnorm_eq : ‖!₂[(evPeriodicRat (A ++ List.replicate n 1) [2] : ℝ) -
      (evPeriodicRat A [1] : ℝ), (0 : ℝ)]‖ =
      |(evPeriodicRat (A ++ List.replicate n 1) [2] : ℝ) - (evPeriodicRat A [1] : ℝ)| := by
    have h1 := congrArg Real.sqrt hsq
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] using h1
  rw [hnorm_eq, ← Real.dist_eq]
  exact hn

/-- Exact formula for `C⁻¹[A, (2)] - C⁻¹[A, 2ⁿ, (1)]`. -/
theorem evPeriodicRat_append_replicate_two_sub (A : List ℕ+) (n : ℕ) :
    evPeriodicRat A [2] - evPeriodicRat (A ++ List.replicate n 2) [1] =
      ((2 : ℚ) ^ wordSum A / (3 : ℚ) ^ A.length) * (2 : ℚ) * (4 / 3 : ℚ) ^ n := by
  have hrep2 : evPeriodicRat A [2] = evPeriodicRat (A ++ List.replicate n 2) [2] := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ', ← List.append_assoc, ih]
      exact (pointRelatedX_append_two (A ++ List.replicate n 2)).symm
  rw [hrep2, evPeriodicRat_def, evPeriodicRat_def, invWord_append, invWord_append,
    invWord_sub_invWord, invWord_sub_invWord, wordSum_replicate, List.length_replicate,
    periodicRat_singleton_two, periodicRat_singleton_one]
  simp only [PNat.val_ofNat]
  have h2pow : (2 : ℚ) ^ (n * 2) = (4 : ℚ) ^ n := by
    rw [mul_comm, pow_mul]
    norm_num
  rw [h2pow]
  simp only [div_pow]
  field_simp
  ring

/-- Remark 3.7: `lim_{n → ∞} C⁻¹[A, 2ⁿ, (1)] = -∞` for every `A : List ℕ+`. -/
theorem tendsto_evPeriodicRat_append_replicate_two_atBot (A : List ℕ+) :
    Filter.Tendsto (fun n : ℕ ↦ (evPeriodicRat (A ++ List.replicate n 2) [1] : ℝ))
      Filter.atTop Filter.atBot := by
  have hdiff : ∀ n : ℕ, (evPeriodicRat (A ++ List.replicate n 2) [1] : ℝ) =
      (evPeriodicRat A [2] : ℝ) -
        (((2 : ℝ) ^ wordSum A / (3 : ℝ) ^ A.length) * 2) * (4 / 3 : ℝ) ^ n := by
    intro n
    have hr := congrArg (fun x : ℚ ↦ (x : ℝ)) (evPeriodicRat_append_replicate_two_sub A n)
    push_cast at hr
    linarith
  have hpos : 0 < ((2 : ℝ) ^ wordSum A / (3 : ℝ) ^ A.length) * 2 := by positivity
  have hmul : Filter.Tendsto
      (fun n : ℕ ↦ (((2 : ℝ) ^ wordSum A / (3 : ℝ) ^ A.length) * 2) * (4 / 3 : ℝ) ^ n)
      Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop hpos
  rw [Filter.tendsto_atBot]
  intro M
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hmul.eventually_ge_atTop ((evPeriodicRat A [2] : ℝ) - M))
  exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by rw [hdiff n]; linarith [hN n hn]⟩

/-- Negative form of Remark 3.7: `C⁻¹[A, 2ⁿ, (1)]` does not converge to `C⁻¹[A, (2)]`. -/
theorem not_tendsto_evPeriodicRat_append_replicate_two (A : List ℕ+) :
    ¬ Filter.Tendsto (fun n : ℕ ↦ (evPeriodicRat (A ++ List.replicate n 2) [1] : ℝ))
      Filter.atTop (nhds (evPeriodicRat A [2] : ℝ)) := by
  intro h
  have hbot := tendsto_evPeriodicRat_append_replicate_two_atBot A
  have hev_lt : ∀ᶠ n in Filter.atTop,
      (evPeriodicRat (A ++ List.replicate n 2) [1] : ℝ) < (evPeriodicRat A [2] : ℝ) - 1 :=
    hbot.eventually (Filter.eventually_lt_atBot ((evPeriodicRat A [2] : ℝ) - 1))
  have hev_gt : ∀ᶠ n in Filter.atTop,
      (evPeriodicRat A [2] : ℝ) - 1 < (evPeriodicRat (A ++ List.replicate n 2) [1] : ℝ) :=
    h.eventually (lt_mem_nhds (by linarith))
  obtain ⟨n, hn1, hn2⟩ := (hev_lt.and hev_gt).exists
  linarith

end Papers.arxiv_2504_07970
