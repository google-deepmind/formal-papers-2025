/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nan An, "Expected First Return Times for
   Random Walks on Bounded Grids", arXiv:2505.00641, https://arxiv.org/abs/2505.00641. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00641.BoundedGrids

/-!
# Explicit Counterexample Witnesses for Errata in `arXiv:2505.00641v2`

This module provides machine-checked counterexample witnesses documenting the four mathematical
discrepancies recorded in `README.md#formalization-notes`:

1. **`main.tex` line 127 (cut-vertex disconnectivity of `Q`)**: `SimpleGraph.pathGraph 3` is
   connected, yet removing the middle cut vertex `o = 1` leaves `Q = 0` on `{0, 2}`, which is not
   irreducible (`pathGraph_three_connected_and_waitingRoomQ_not_isIrreducible`).
2. **`main.tex` lines 130–167 (non-strict substochastic spectral radius)**:
   `Matrix.completeConsensus (Fin 2)` has nonnegative entries and row sums `≤ 1` and is
   irreducible, yet its Perron root equals `1` rather than `< 1`
   (`completeConsensus_two_counterexample`).
3. **`main.tex` lines 228–264 (Theorem 2.6 missing initial-step term)**: on the `1 × 2` periodic
   grid (`![2]`) at `o = 0`, `expectedFirstReturnTime = 2`, whereas the unshifted formula
   `U o o + (s ᵥ* N^2) ⬝ᵥ s'` evaluates to `0 + 1 = 1`
   (`periodicGridWalk_one_two_unshifted_mismatch`).
4. **`main.tex` lines 284–286 (Section 3 Case (2) stay-still boundary formula)**: on the `1 × 2`
   stay-still grid (`![2]`) at boundary vertex `o = 0`, `expectedFirstReturnTime = 2`,
   disproving the paper's `1/4 + n₁ ⋯ n_d` and `1/2 + n₁ ⋯ n_d` boundary formulas
   (`stayStillGridWalk_one_two_boundary_witness`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2505_00641

/-- **Erratum 1 Witness (`main.tex` line 127)**: `SimpleGraph.pathGraph 3` is connected, yet
removing the middle vertex `1 : Fin 3` leaves a zero `2 × 2` submatrix `waitingRoomQ`, which is
not irreducible. -/
theorem pathGraph_three_connected_and_waitingRoomQ_not_isIrreducible :
    (SimpleGraph.pathGraph 3).Connected ∧
      ¬ (waitingRoomQ (Matrix.of (SimpleGraph.pathGraph 3).srwMatrix)
        (1 : Fin 3)).IsIrreducible := by
  refine ⟨⟨fun u v ↦ ?_⟩, fun hirr ↦ ?_⟩
  · have hto1 : ∀ w : Fin 3, (SimpleGraph.pathGraph 3).Reachable w 1 := fun w ↦ by
      fin_cases w
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact SimpleGraph.Reachable.refl 1
      · exact SimpleGraph.Adj.reachable (by decide)
    exact (hto1 u).trans (hto1 v).symm
  · let a : {x : Fin 3 // x ≠ 1} := ⟨0, by decide⟩
    let b : {x : Fin 3 // x ≠ 1} := ⟨2, by decide⟩
    have hreach := hirr.isStronglyConnected_supportDigraph a b
    rcases Relation.ReflTransGen.cases_head hreach with hab | ⟨c, hac, _⟩
    · exact absurd (congrArg Subtype.val hab) (by decide)
    · have hpos :
          0 < waitingRoomQ (Matrix.of (SimpleGraph.pathGraph 3).srwMatrix) (1 : Fin 3) a c := hac
      rw [waitingRoomQ_apply, Matrix.of_apply] at hpos
      have hnot_adj : ¬ (SimpleGraph.pathGraph 3).Adj a.1 c.1 := by
        rcases c with ⟨cv, hcv⟩
        fin_cases cv
        · have h00 : ¬ (SimpleGraph.pathGraph 3).Adj 0 0 := by decide
          exact h00
        · exact absurd rfl hcv
        · have h02 : ¬ (SimpleGraph.pathGraph 3).Adj 0 2 := by decide
          exact h02
      rw [(SimpleGraph.pathGraph 3).srwMatrix_of_not_adj hnot_adj] at hpos
      exact lt_irrefl 0 hpos

/-- **Erratum 2 Witness (`main.tex` lines 130–167)**: `Matrix.completeConsensus (Fin 2)` is
row-substochastic (`A i j ≥ 0` and row sums `≤ 1`) and irreducible, yet `Matrix.perronRoot A = 1`,
showing that the paper's spectral-radius lemma requires at least one row sum strictly `< 1`. -/
theorem completeConsensus_two_counterexample :
    (Matrix.completeConsensus (Fin 2)).IsRowSubstochastic ∧
      (Matrix.completeConsensus (Fin 2)).IsIrreducible ∧
      Matrix.perronRoot (Matrix.completeConsensus (Fin 2)) = 1 := by
  have hsto : Matrix.completeConsensus (Fin 2) ∈ Matrix.rowStochastic ℝ (Fin 2) :=
    Matrix.completeConsensus_mem_rowStochastic
  have hsub : (Matrix.completeConsensus (Fin 2)).IsRowSubstochastic :=
    Matrix.IsRowSubstochastic.of_mem_rowStochastic hsto
  have hirr : (Matrix.completeConsensus (Fin 2)).IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_transGen hsub.nonneg]
    intro i j
    refine Relation.TransGen.single ?_
    change 0 < Matrix.completeConsensus (Fin 2) i j
    rw [Matrix.completeConsensus_apply]
    norm_num
  exact ⟨hsub, hirr, Matrix.perronRoot_eq_one_of_mem_rowStochastic hsto⟩

/-- **Erratum 3 Witness (`main.tex` lines 228–264, Theorem 2.6)**: on the `1 × 2` periodic grid
(`![2]`) at `o = 0`, the true expected first return time is `2`, whereas the unshifted formula
`U o o + (s ᵥ* N^2) ⬝ᵥ s'` evaluates to `0 + 1 = 1` because it omits `(s ᵥ* N) ⬝ᵥ s' = 1`. -/
theorem periodicGridWalk_one_two_unshifted_mismatch :
    let o : GridBox (fun _ : Fin 1 ↦ 2) := fun _ ↦ 0
    let U := periodicGridWalk (fun _ : Fin 1 ↦ 2)
    let N := ((1 : Matrix {x : GridBox (fun _ : Fin 1 ↦ 2) // x ≠ o}
      {x : GridBox (fun _ : Fin 1 ↦ 2) // x ≠ o} ℝ) - waitingRoomQ U o)⁻¹
    expectedFirstReturnTime U o = 2 ∧
      U o o + (waitingRoomOutRow U o ᵥ* (N ^ 2)) ⬝ᵥ waitingRoomInCol U o = 1 := by
  intro o U N
  have heqU : U = coordStepMatrix (fun _ : Fin 1 ↦ 2) (fun _ ↦ periodicStep1D 2) :=
    Matrix.ext fun x y ↦ periodicGridWalk_apply (fun _ : Fin 1 ↦ 2) x y
  have hU : U ∈ Matrix.rowStochastic ℝ (GridBox (fun _ : Fin 1 ↦ 2)) :=
    periodicGridWalk_mem_rowStochastic (by omega) (fun _ : Fin 1 ↦ 2)
  have hρ : Matrix.perronRoot (waitingRoomQ U o) < 1 :=
    (perronRoot_waitingRoomQ_lt_one hU o fun x _ ↦ by
      rw [heqU]
      exact reflTransGen_coordStepMatrix_of_coord_reach (by omega) (fun _ : Fin 1 ↦ 2)
        (fun _ ↦ periodicStep1D 2) (fun _ a b ↦ periodicStep1D_reach 2 a b) x o).1
  have hE : expectedFirstReturnTime U o = 2 := by
    simpa [U] using expectedFirstReturnTime_periodicGridWalk (by omega) (fun _ : Fin 1 ↦ 2) o
  have hquad := expectedFirstReturnTime_eq_one_add_quad hU hρ
  dsimp only at hquad
  have hdiag : U o o = 0 := by
    have ho0 : o 0 = 0 := rfl
    have hempty :
        (Finset.univ.filter fun p : Fin 1 × Bool ↦
          Function.update o p.1 (periodicStep1D 2 (o p.1) p.2) = o) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p _ hp
      have h0 := congrFun hp 0
      rcases p with ⟨i, dir⟩
      fin_cases i
      simp only [Fin.zero_eta, Function.update_self, ho0] at h0
      cases dir
      · rw [periodicStep1D_false] at h0
        exact absurd h0 (by decide)
      · rw [periodicStep1D_true] at h0
        exact absurd h0 (by decide)
    rw [heqU, coordStepMatrix_apply, hempty]
    simp
  refine ⟨hE, ?_⟩
  linarith

/-- **Erratum 4 Witness (`main.tex` lines 284–286, Section 3 Case (2))**: on the `1 × 2`
stay-still grid (`![2]`) at boundary vertex `o = 0`, `expectedFirstReturnTime = 2`, refuting the
paper's `1/4 + n₁ ⋯ n_d` and `1/2 + n₁ ⋯ n_d` boundary expressions. -/
theorem stayStillGridWalk_one_two_boundary_witness :
    let o : GridBox (fun _ : Fin 1 ↦ 2) := fun _ ↦ 0
    expectedFirstReturnTime (stayStillGridWalk (fun _ : Fin 1 ↦ 2)) o = 2 ∧
      expectedFirstReturnTime (stayStillGridWalk (fun _ : Fin 1 ↦ 2)) o ≠ 1 / 4 + 2 ∧
      expectedFirstReturnTime (stayStillGridWalk (fun _ : Fin 1 ↦ 2)) o ≠ 1 / 2 + 2 := by
  intro o
  have hE : expectedFirstReturnTime (stayStillGridWalk (fun _ : Fin 1 ↦ 2)) o = 2 := by
    simpa using expectedFirstReturnTime_stayStillGridWalk (by omega) (fun _ : Fin 1 ↦ 2) o
  rw [hE]
  norm_num

end Papers.arxiv_2505_00641
