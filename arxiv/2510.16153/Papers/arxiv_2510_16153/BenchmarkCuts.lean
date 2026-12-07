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

public import Papers.arxiv_2510_16153.CongruenceClassification

import Mathlib.Tactic.FinCases

/-!
# Benchmark $4 \times 6$ Congruent Grid Cuts (`decoupage.tex`, lines 140–204)

Defines and verifies all twelve displayed $4 \times 6$ stipulated Graham matrices from the
introduction of `decoupage.tex` under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2510_16153.paperExample4x6Cut1` .. `Papers.arxiv_2510_16153.paperExample4x6Cut12`:
  exact matrix definitions for the twelve displayed $4 \times 6$ cuts.
- `Papers.arxiv_2510_16153.isStipulatedGrahamMatrix_paperExample4x6_1` ..
  `Papers.arxiv_2510_16153.isStipulatedGrahamMatrix_paperExample4x6_12`: proofs that all
  twelve displayed cuts satisfy `IsStipulatedGrahamMatrix`.
- `Papers.arxiv_2510_16153.paperExample4x6_12_eq_flipV_paperExample4x6`: relation between the
  twelfth cut and `paperExample4x6`.
- `Papers.arxiv_2510_16153.paperExample4x6_list_nodup`: pairwise distinctness of all twelve
  benchmark cuts.

## Source correspondence
- `decoupage.tex`: Introduction (lines 140–204, twelve displayed
  $4 \times 6$ cuts; lines 234–264, matrix representation and Definition 1 of Graham matrices).
-/

public section

namespace Papers.arxiv_2510_16153

open Combinatorics.Grid
open scoped Finset Sym2

section Benchmark4x6Cuts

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
  | [], seen, _, _, hreach, _, w, hw, hmem => hmem.elim (hreach w hw) fun h ↦ nomatch h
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

private lemma stip4x6 {M : Matrix (Fin 4) (Fin 6) (Fin 2)}
    (hcs : IsComplementSymmetric M) (r : Fin 4 × Fin 6) (rest : List (Fin 4 × Fin 6))
    (hr : r ∈ zeroCells M) (hrest : ∀ u ∈ rest, u ∈ zeroCells M)
    (hcov : ∀ u : Fin 4 × Fin 6, u ∈ zeroCells M → u ∈ r :: rest)
    (htree : IsTreeList (rectGridGraph 4 6) [r] rest)
    (hs1 : StipulationBottomLeftHalfZero M) (hs2 : StipulationFirstColZeroMajority M) :
    IsStipulatedGrahamMatrix M := by
  have hconn0 : ((rectGridGraph 4 6).induce (zeroCells M : Set _)).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨r, hr⟩, fun ⟨w, hw⟩ ↦ reachable_of_treeList r hr rest [r]
      (fun v hv ↦ List.mem_singleton.mp hv ▸ hr) hrest
      (fun v _ hv ↦ by cases List.mem_singleton.mp hv; exact SimpleGraph.Reachable.refl _)
      htree w hw ((List.mem_cons.mp (hcov w hw)).elim
        (fun e ↦ Or.inl (e ▸ List.mem_singleton_self _)) Or.inr)⟩
  exact (isStipulatedGrahamMatrix_def M).mpr
    ⟨(isGrahamMatrix_def M).mpr ⟨hcs, hconn0, hcs.connected_oneCells_iff.mpr hconn0⟩, hs1, hs2⟩

/-- Displayed $4 \times 6$ stipulated Graham matrix #1 from the introduction (`decoupage.tex`,
lines 141–145). -/
@[expose] def paperExample4x6Cut1 : Matrix (Fin 4) (Fin 6) (Fin 2) := Matrix.of fun i j ↦
  match (i : ℕ), (j : ℕ) with
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 2, 0 | 3, _ => 0
  | _, _ => 1
/-- Entrywise evaluation of `paperExample4x6Cut1`. -/
@[simp, grind =] lemma paperExample4x6_1_apply (i : Fin 4) (j : Fin 6) :
    paperExample4x6Cut1 i j = match (i : ℕ), (j : ℕ) with
      | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 2, 0 | 3, _ => 0 | _, _ => 1 := rfl
/-- `paperExample4x6Cut1` satisfies `IsStipulatedGrahamMatrix`. -/
theorem isStipulatedGrahamMatrix_paperExample4x6_1 :
    IsStipulatedGrahamMatrix paperExample4x6Cut1 :=
  stip4x6 (by decide) (3, 0)
    [(3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (2, 0), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Displayed $4 \times 6$ stipulated Graham matrix #2 from the introduction (`decoupage.tex`,
lines 146–150). -/
@[expose] def paperExample4x6Cut2 : Matrix (Fin 4) (Fin 6) (Fin 2) := Matrix.of fun i j ↦
  match (i : ℕ), (j : ℕ) with
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 2, 0 | 2, 4 | 3, _ => 0
  | _, _ => 1
/-- Entrywise evaluation of `paperExample4x6Cut2`. -/
@[simp, grind =] lemma paperExample4x6_2_apply (i : Fin 4) (j : Fin 6) :
    paperExample4x6Cut2 i j = match (i : ℕ), (j : ℕ) with
      | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 2, 0 | 2, 4 | 3, _ => 0 | _, _ => 1 := rfl
/-- `paperExample4x6Cut2` satisfies `IsStipulatedGrahamMatrix`. -/
theorem isStipulatedGrahamMatrix_paperExample4x6_2 :
    IsStipulatedGrahamMatrix paperExample4x6Cut2 :=
  stip4x6 (by decide) (3, 0)
    [(3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (2, 0), (1, 0), (2, 4), (1, 4), (1, 3), (1, 2)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Displayed $4 \times 6$ stipulated Graham matrix #3 from the introduction (`decoupage.tex`,
lines 151–155). -/
@[expose] def paperExample4x6Cut3 : Matrix (Fin 4) (Fin 6) (Fin 2) := Matrix.of fun i j ↦
  match (i : ℕ), (j : ℕ) with
  | 1, 2 | 1, 3 | 1, 4 | 2, 0 | 2, 4 | 2, 5 | 3, _ => 0
  | _, _ => 1
/-- Entrywise evaluation of `paperExample4x6Cut3`. -/
@[simp, grind =] lemma paperExample4x6_3_apply (i : Fin 4) (j : Fin 6) :
    paperExample4x6Cut3 i j = match (i : ℕ), (j : ℕ) with
      | 1, 2 | 1, 3 | 1, 4 | 2, 0 | 2, 4 | 2, 5 | 3, _ => 0 | _, _ => 1 := rfl
/-- `paperExample4x6Cut3` satisfies `IsStipulatedGrahamMatrix`. -/
theorem isStipulatedGrahamMatrix_paperExample4x6_3 :
    IsStipulatedGrahamMatrix paperExample4x6Cut3 :=
  stip4x6 (by decide) (3, 0)
    [(3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (2, 0), (2, 4), (2, 5), (1, 4), (1, 3), (1, 2)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Displayed $4 \times 6$ stipulated Graham matrix #4 from the introduction (`decoupage.tex`,
lines 157–161). -/
@[expose] def paperExample4x6Cut4 : Matrix (Fin 4) (Fin 6) (Fin 2) := Matrix.of fun i j ↦
  match (i : ℕ), (j : ℕ) with
  | 1, 0 | 1, 1 | 1, 3 | 1, 4 | 2, 0 | 2, 3 | 3, _ => 0
  | _, _ => 1
/-- Entrywise evaluation of `paperExample4x6Cut4`. -/
@[simp, grind =] lemma paperExample4x6_4_apply (i : Fin 4) (j : Fin 6) :
    paperExample4x6Cut4 i j = match (i : ℕ), (j : ℕ) with
      | 1, 0 | 1, 1 | 1, 3 | 1, 4 | 2, 0 | 2, 3 | 3, _ => 0 | _, _ => 1 := rfl
/-- `paperExample4x6Cut4` satisfies `IsStipulatedGrahamMatrix`. -/
theorem isStipulatedGrahamMatrix_paperExample4x6_4 :
    IsStipulatedGrahamMatrix paperExample4x6Cut4 :=
  stip4x6 (by decide) (3, 0)
    [(3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (2, 0), (1, 0), (1, 1), (2, 3), (1, 3), (1, 4)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Displayed $4 \times 6$ stipulated Graham matrix #5 from the introduction (`decoupage.tex`,
lines 162–166). -/
@[expose] def paperExample4x6Cut5 : Matrix (Fin 4) (Fin 6) (Fin 2) := Matrix.of fun i j ↦
  match (i : ℕ), (j : ℕ) with
  | 1, 0 | 1, 3 | 1, 4 | 2, 0 | 2, 3 | 2, 4 | 3, _ => 0
  | _, _ => 1
/-- Entrywise evaluation of `paperExample4x6Cut5`. -/
@[simp, grind =] lemma paperExample4x6_5_apply (i : Fin 4) (j : Fin 6) :
    paperExample4x6Cut5 i j = match (i : ℕ), (j : ℕ) with
      | 1, 0 | 1, 3 | 1, 4 | 2, 0 | 2, 3 | 2, 4 | 3, _ => 0 | _, _ => 1 := rfl
/-- `paperExample4x6Cut5` satisfies `IsStipulatedGrahamMatrix`. -/
theorem isStipulatedGrahamMatrix_paperExample4x6_5 :
    IsStipulatedGrahamMatrix paperExample4x6Cut5 :=
  stip4x6 (by decide) (3, 0)
    [(3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (2, 0), (1, 0), (2, 3), (2, 4), (1, 3), (1, 4)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Displayed $4 \times 6$ stipulated Graham matrix #6 from the introduction (`decoupage.tex`,
lines 167–171). -/
@[expose] def paperExample4x6Cut6 : Matrix (Fin 4) (Fin 6) (Fin 2) := Matrix.of fun i j ↦
  match (i : ℕ), (j : ℕ) with
  | 1, 3 | 1, 4 | 2, 0 | 2, 3 | 2, 4 | 2, 5 | 3, _ => 0
  | _, _ => 1
/-- Entrywise evaluation of `paperExample4x6Cut6`. -/
@[simp, grind =] lemma paperExample4x6_6_apply (i : Fin 4) (j : Fin 6) :
    paperExample4x6Cut6 i j = match (i : ℕ), (j : ℕ) with
      | 1, 3 | 1, 4 | 2, 0 | 2, 3 | 2, 4 | 2, 5 | 3, _ => 0 | _, _ => 1 := rfl
/-- `paperExample4x6Cut6` satisfies `IsStipulatedGrahamMatrix`. -/
theorem isStipulatedGrahamMatrix_paperExample4x6_6 :
    IsStipulatedGrahamMatrix paperExample4x6Cut6 :=
  stip4x6 (by decide) (3, 0)
    [(3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (2, 0), (2, 3), (2, 4), (2, 5), (1, 3), (1, 4)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Displayed $4 \times 6$ stipulated Graham matrix #7 from the introduction (`decoupage.tex`,
lines 173–177). -/
@[expose] def paperExample4x6Cut7 : Matrix (Fin 4) (Fin 6) (Fin 2) := Matrix.of fun i j ↦
  match (i : ℕ), (j : ℕ) with
  | 1, 0 | 1, 2 | 1, 4 | 2, 0 | 2, 2 | 2, 4 | 3, _ => 0
  | _, _ => 1
/-- Entrywise evaluation of `paperExample4x6Cut7`. -/
@[simp, grind =] lemma paperExample4x6_7_apply (i : Fin 4) (j : Fin 6) :
    paperExample4x6Cut7 i j = match (i : ℕ), (j : ℕ) with
      | 1, 0 | 1, 2 | 1, 4 | 2, 0 | 2, 2 | 2, 4 | 3, _ => 0 | _, _ => 1 := rfl
/-- `paperExample4x6Cut7` satisfies `IsStipulatedGrahamMatrix`. -/
theorem isStipulatedGrahamMatrix_paperExample4x6_7 :
    IsStipulatedGrahamMatrix paperExample4x6Cut7 :=
  stip4x6 (by decide) (3, 0)
    [(3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (2, 0), (1, 0), (2, 2), (1, 2), (2, 4), (1, 4)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Displayed $4 \times 6$ stipulated Graham matrix #8 from the introduction (`decoupage.tex`,
lines 178–182). -/
@[expose] def paperExample4x6Cut8 : Matrix (Fin 4) (Fin 6) (Fin 2) := Matrix.of fun i j ↦
  match (i : ℕ), (j : ℕ) with
  | 1, 2 | 1, 4 | 2, 0 | 2, 2 | 2, 4 | 2, 5 | 3, _ => 0
  | _, _ => 1
/-- Entrywise evaluation of `paperExample4x6Cut8`. -/
@[simp, grind =] lemma paperExample4x6_8_apply (i : Fin 4) (j : Fin 6) :
    paperExample4x6Cut8 i j = match (i : ℕ), (j : ℕ) with
      | 1, 2 | 1, 4 | 2, 0 | 2, 2 | 2, 4 | 2, 5 | 3, _ => 0 | _, _ => 1 := rfl
/-- `paperExample4x6Cut8` satisfies `IsStipulatedGrahamMatrix`. -/
theorem isStipulatedGrahamMatrix_paperExample4x6_8 :
    IsStipulatedGrahamMatrix paperExample4x6Cut8 :=
  stip4x6 (by decide) (3, 0)
    [(3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (2, 0), (2, 2), (1, 2), (2, 4), (2, 5), (1, 4)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Displayed $4 \times 6$ stipulated Graham matrix #9 from the introduction (`decoupage.tex`,
lines 183–187). -/
@[expose] def paperExample4x6Cut9 : Matrix (Fin 4) (Fin 6) (Fin 2) := Matrix.of fun i j ↦
  match (i : ℕ), (j : ℕ) with
  | 1, 0 | 1, 4 | 2, 0 | 2, 2 | 2, 3 | 2, 4 | 3, _ => 0
  | _, _ => 1
/-- Entrywise evaluation of `paperExample4x6Cut9`. -/
@[simp, grind =] lemma paperExample4x6_9_apply (i : Fin 4) (j : Fin 6) :
    paperExample4x6Cut9 i j = match (i : ℕ), (j : ℕ) with
      | 1, 0 | 1, 4 | 2, 0 | 2, 2 | 2, 3 | 2, 4 | 3, _ => 0 | _, _ => 1 := rfl
/-- `paperExample4x6Cut9` satisfies `IsStipulatedGrahamMatrix`. -/
theorem isStipulatedGrahamMatrix_paperExample4x6_9 :
    IsStipulatedGrahamMatrix paperExample4x6Cut9 :=
  stip4x6 (by decide) (3, 0)
    [(3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (2, 0), (1, 0), (2, 2), (2, 3), (2, 4), (1, 4)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Displayed $4 \times 6$ stipulated Graham matrix #10 from the introduction (`decoupage.tex`,
lines 189–193). -/
@[expose] def paperExample4x6Cut10 : Matrix (Fin 4) (Fin 6) (Fin 2) := Matrix.of fun i j ↦
  match (i : ℕ), (j : ℕ) with
  | _, 0 | _, 1 | _, 2 => 0
  | _, _ => 1
/-- Entrywise evaluation of `paperExample4x6Cut10`. -/
@[simp, grind =] lemma paperExample4x6_10_apply (i : Fin 4) (j : Fin 6) :
    paperExample4x6Cut10 i j = match (i : ℕ), (j : ℕ) with
      | _, 0 | _, 1 | _, 2 => 0 | _, _ => 1 := rfl
/-- `paperExample4x6Cut10` satisfies `IsStipulatedGrahamMatrix`. -/
theorem isStipulatedGrahamMatrix_paperExample4x6_10 :
    IsStipulatedGrahamMatrix paperExample4x6Cut10 :=
  stip4x6 (by decide) (0, 0)
    [(0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Displayed $4 \times 6$ stipulated Graham matrix #11 from the introduction (`decoupage.tex`,
lines 194–198). -/
@[expose] def paperExample4x6Cut11 : Matrix (Fin 4) (Fin 6) (Fin 2) := Matrix.of fun i j ↦
  match (i : ℕ), (j : ℕ) with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 => 0
  | _, _ => 1
/-- Entrywise evaluation of `paperExample4x6Cut11`. -/
@[simp, grind =] lemma paperExample4x6_11_apply (i : Fin 4) (j : Fin 6) :
    paperExample4x6Cut11 i j = match (i : ℕ), (j : ℕ) with
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 => 0
      | _, _ => 1 := rfl
/-- `paperExample4x6Cut11` satisfies `IsStipulatedGrahamMatrix`. -/
theorem isStipulatedGrahamMatrix_paperExample4x6_11 :
    IsStipulatedGrahamMatrix paperExample4x6Cut11 :=
  stip4x6 (by decide) (0, 0)
    [(0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Displayed $4 \times 6$ stipulated Graham matrix #12 from the introduction (`decoupage.tex`,
lines 199–203). -/
@[expose] def paperExample4x6Cut12 : Matrix (Fin 4) (Fin 6) (Fin 2) := Matrix.of fun i j ↦
  match (i : ℕ), (j : ℕ) with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 3, 0 | 3, 1 | 3, 2 => 0
  | _, _ => 1
/-- Entrywise evaluation of `paperExample4x6Cut12`. -/
@[simp, grind =] lemma paperExample4x6_12_apply (i : Fin 4) (j : Fin 6) :
    paperExample4x6Cut12 i j = match (i : ℕ), (j : ℕ) with
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 3, 0 | 3, 1 | 3, 2 => 0
      | _, _ => 1 := rfl
/-- `paperExample4x6Cut12` satisfies `IsStipulatedGrahamMatrix`. -/
theorem isStipulatedGrahamMatrix_paperExample4x6_12 :
    IsStipulatedGrahamMatrix paperExample4x6Cut12 :=
  stip4x6 (by decide) (0, 0)
    [(0, 1), (0, 2), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The twelfth displayed $4 \times 6$ benchmark matrix is the vertical reflection of
`paperExample4x6`. -/
theorem paperExample4x6_12_eq_flipV_paperExample4x6 :
    paperExample4x6Cut12 = actMatrixIso (rectFlipVIso 4 6) paperExample4x6 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The twelve displayed $4 \times 6$ benchmark matrices are pairwise distinct. -/
theorem paperExample4x6_list_nodup :
    ([paperExample4x6Cut1, paperExample4x6Cut2, paperExample4x6Cut3, paperExample4x6Cut4,
      paperExample4x6Cut5, paperExample4x6Cut6, paperExample4x6Cut7, paperExample4x6Cut8,
      paperExample4x6Cut9, paperExample4x6Cut10, paperExample4x6Cut11,
      paperExample4x6Cut12] : List (Matrix (Fin 4) (Fin 6) (Fin 2))).Nodup :=
  List.Nodup.of_map (fun M ↦ (M 1 0, M 1 1, M 1 2, M 1 3, M 1 4)) (by decide)

end Benchmark4x6Cuts

end Papers.arxiv_2510_16153
