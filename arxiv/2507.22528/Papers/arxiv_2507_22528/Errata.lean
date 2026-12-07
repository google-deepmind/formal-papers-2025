module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Tuan Hiep, Khai-Hoan Nguyen-Dang,
   "Supersymmetric Schur polynomials have saturated Newton polytopes", arXiv:2507.22528v2,
   https://arxiv.org/abs/2507.22528. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22528.BereleRegevRS
public import Papers.arxiv_2507_22528.Examples
public import Papers.arxiv_2507_22528.SchurProductSNP

import PaperLib.Combinatorics.Young.RowLens
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import TauCeti.Combinatorics.Young.SkewTableau
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Skew

/-!
# Source Discrepancies and Counterexamples for `arXiv:2507.22528v2`

This module formalizes compiling counterexamples on canonical carriers (satisfying all standing
assumptions of `SuperSchur.tex`, `arXiv:2507.22528v2`, in
particular `k, ℓ ≥ 1`, hook membership `lam ∈ H(k, ℓ)`, and `k ≥ ℓ(λ)`) for every mathematical
discrepancy documented in `Papers/arxiv_2507_22528/README.md` (`## Formalization Notes`):

1. **`prop:hook-content` (L249, L265), `thm:support-hook` (L303), and L606–614 (`Newton = H`)**:
   - `satisfiesHook_not_joint_twoTwo`: on `diagTwoTwo = (2, 2)` over `(k, ℓ) = (2, 2)`, weight
     `(2, 0; 2, 0)` satisfies `SatisfiesHookInequalities`, violates
     `SatisfiesJointHookInequalities`, admits no `(2, 2)`-semistandard tableau, and lies outside
     `Supp(S_{(2,2)})`.
   - `mixedRSInsertion_twoTwo_shape_eq` and `mixedRSInsertion_uOne_rowLen_zero_eq`: genuine
     Berele–Regev mixed RS insertion (`[BR87, §2.5–2.7]`) on `w = t₁² u₁²` produces shape
     `(2, 1, 1) ≠ (2, 2)` (`rowLen 0 + rowLen 1 = 3 ≠ 2 = A_{≤ 1}` and `colLen 0 = 3 ≠ 2`), and
     on `w = u₁` produces `rowLen 0 = 1 ≠ 0 = A_{≤ 0}`, refuting the L265 shape-sum formulas.
   - `hookPolyhedron_inter_intPoints_ne_support_twoOneOne`: on `diagTwoOneOne = (2, 1, 1)` over
     `(k, ℓ) = (2, 1)`, `(0, 3, 1)` lies in `hookPolyhedron ∩ intPoints` yet outside
     `Supp(S_{(2,1,1)})` and outside `Newton(S_{(2,1,1)})`.
2. **`thm:HK` (L415–423, Hoffman–Kruskal converse without `0 ≤ x`)**:
   - `not_isTotallyUnimodular_hkCounterMatrix` paired with
     `integerHull_halfspacePolyhedron_hkCounterMatrix_eq` for `hkCounterMatrix = !![1, 2]`.
3. **`cor:support-schur` (L342–355), `Π(μ)` (L99–101), and `\eqref{eq:snp_schur}` (L104–108)**:
   - `radoCounter_satisfies_initial_not_mem_support`: on `diagOneOne = (1, 1)` with `k = 2`,
     weight `(0, 2)` satisfies all initial-segment inequalities yet lies outside `Supp(s_{(1,1)})`.
   - `paperPermutahedron_ne_newtonPolytope_diagOneOne`: `(0, 2)` lies in
     `paperPermutahedron 2 diagOneOne ∩ intPoints (Fin 2)` yet outside
     `Newton(s_{(1,1)})` and `exponentSupport(s_{(1,1)})`.
4. **`Remark 2.1` (L619–626, LP over `H` vs `Newton(S_λ)`)**:
   - `remarkTwoOne_hookPolyhedron_max_not_mem_support`: on `diagTwoOneOne` with objective
     `(0, 1, 0)`, every maximizer over `H` has value `3` and lies outside `Newton(S_{(2,1,1)})`
     and `Supp(S_{(2,1,1)})`.
5. **`Observation` (L213)**:
   - `row_lt_of_superYoungTableau_lt` (the valid `t`-letter row confinement) paired with
     `exampleTableauOne_zero_two_eq` (`u₁` at `(0, 2)`, refuting `u`-letter column confinement).
6. **`Eq. \eqref{SchurExpansion}` (L96)**:
   - `diagOneOne_partial_sum_le_diagTwo_not_le`: `(1, 1)` satisfies partial-sum dominance by `(2)`
     yet `¬ (diagOneOne ≤ diagTwo)`.
7. **Product polytopes `P_μ` (L109–125, `\eqref{eq:p_mu}`, `\eqref{eq:supp_prod}`,
   `\eqref{eq:supp_s_lambda}`, `\eqref{eq:newton_s_lambda}`)**:
   - `skew_transpose_not_partition_twoTwo`: for `lam = (2, 2), μ = (1)`, `(lam / μ)'` has row
     counts `(1, 2)` and is not a `YoungDiagram`.
   - `perm_box_zero_three_mem_paper_not_mem_support`: for `k = ℓ = 2, lam = (3), μ = ⊥`,
     `(0, 0, 0, 3)` satisfies the `L99–101` permutahedron box bounds for `P_⊥`, yet
     `s_⊥ * s_{(1,1,1)} = 0` and `(0, 0, 0, 3) ∉ Supp(S_{(3)})`.
   - `skew_perm_counter_twoOne_one`: for `k = ℓ = 2, lam = (2, 1), μ = (1)`, `(1, 0, 2, 0)` lies in
     `Supp(s_{(1)}(x) s_{(2,1)/(1)'}(y))` and `Supp(S_{(2,1)})`, whereas `(2, 0) ∉ Supp(s_{(1,1)})`
     and `(2, 0) ∉ basePolyhedron (schurCapacity 2 (1, 1))`.
8. **Literal universal negations and standing-hypothesis witness**:
   - `not_propHookContent_literal`, `not_thmSupportHook_literal`, `not_corSupportSchur_literal`,
     `not_thmHK_literal`, `not_eqSnpSchur_literal`, and
     `exists_hookPartition_and_tableau_witness`.

## Main declarations

* `satisfiesHook_not_joint_twoTwo`, `mixedRSInsertion_twoTwo_shape_eq`,
  `mixedRSInsertion_uOne_rowLen_zero_eq`, `hookPolyhedron_inter_intPoints_ne_support_twoOneOne`
* `hkCounterMatrix`, `not_isTotallyUnimodular_hkCounterMatrix`,
  `integerHull_halfspacePolyhedron_hkCounterMatrix_eq`
* `radoCounter_satisfies_initial_not_mem_support`,
  `paperPermutahedron_ne_newtonPolytope_diagOneOne`,
  `remarkTwoOne_hookPolyhedron_max_not_mem_support`
* `row_lt_of_superYoungTableau_lt`, `exampleTableauOne_zero_two_eq`,
  `diagOneOne_partial_sum_le_diagTwo_not_le`
* `diagThree`, `diagTwoOne`, `skew_transpose_not_partition_twoTwo`,
  `perm_box_zero_three_mem_paper_not_mem_support`, `skew_perm_counter_twoOne_one`
* `not_propHookContent_literal`, `not_thmSupportHook_literal`, `not_corSupportSchur_literal`,
  `not_thmHK_literal`, `not_eqSnpSchur_literal`, `exists_hookPartition_and_tableau_witness`
-/

public section

namespace Papers.arxiv_2507_22528

open Finset MvPolynomial Optimization TauCeti
open scoped Matrix

/-! ### Discrepancy 1: Hook inequalities vs joint hook inequalities -/

/-- **Discrepancy 1a (`prop:hook-content`, `thm:support-hook`)**: for `lam = (2, 2)` and `(k, ℓ) =
(2, 2)`, `(a, b) = ((2, 0), (2, 0))` satisfies `SatisfiesHookInequalities`, yet violates
`SatisfiesJointHookInequalities`, admits no `(2, 2)`-semistandard tableau, and does not lie in
`Supp(S_{(2,2)})`. -/
theorem satisfiesHook_not_joint_twoTwo :
    SatisfiesHookInequalities 2 2 diagTwoTwo ![2, 0] ![2, 0] ∧
      ¬ SatisfiesJointHookInequalities 2 2 diagTwoTwo ![2, 0] ![2, 0] ∧
      (¬ ∃ T : SuperYoungTableau 2 2 diagTwoTwo, tCount T = ![2, 0] ∧ uCount T = ![2, 0]) ∧
      Finsupp.equivFunOnFinite.symm (Sum.elim ![2, 0] ![2, 0]) ∉
        (superSchurPoly 2 2 ℤ diagTwoTwo).support := by
  obtain ⟨hr0, hr1, hc0, hc1, hcard⟩ := diagTwoTwo_stats
  have hhook : SatisfiesHookInequalities 2 2 diagTwoTwo ![2, 0] ![2, 0] := by
    rw [satisfiesHookInequalities_iff]
    refine ⟨fun r ↦ ?_, fun s ↦ ?_, ?_⟩
    · fin_cases r
      · rw [Finset.sum_range_one, hr0]; decide
      · dsimp only
        rw [Finset.sum_range_succ, Finset.sum_range_one, hr0, hr1]
        decide
    · fin_cases s
      · rw [Finset.sum_range_one, hc0]; decide
      · dsimp only
        rw [Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1]
        decide
    · simp [hcard, Fin.sum_univ_two]
  have hcap11 : hookCap diagTwoTwo 1 1 = 3 := by
    simp only [hookCap_def, cells_diagTwoTwo]
    decide
  have hnot : ¬ SatisfiesJointHookInequalities 2 2 diagTwoTwo ![2, 0] ![2, 0] := by
    intro hj
    have h11 := (satisfiesJointHookInequalities_iff.mp hj).1 {0} {0}
    simp [hcap11] at h11
  refine ⟨hhook, hnot, ?_, ?_⟩
  · rw [exists_superYoungTableau_iff_satisfiesJointHookInequalities isHookPartition_diagTwoTwo]
    exact hnot
  · rw [mem_support_superSchurPoly_iff_satisfiesJointHookInequalities isHookPartition_diagTwoTwo]
    simpa using hnot

private lemma rowLen_eq_of_cells_spec {lam : YoungDiagram} {r c : ℕ}
    (h1 : ∀ j < c, (r, j) ∈ lam.cells) (h2 : (r, c) ∉ lam.cells) :
    lam.rowLen r = c := by
  have hle : lam.rowLen r ≤ c := by
    by_contra hnot
    exact h2 ((YoungDiagram.mem_cells _).mpr (lam.mem_iff_lt_rowLen.mpr (lt_of_not_ge hnot)))
  have hge : c ≤ lam.rowLen r := by
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · exact Nat.zero_le _
    · have hlt := lam.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells _).mp (h1 (c - 1) (by omega)))
      omega
  exact le_antisymm hle hge

private lemma colLen_eq_of_cells_spec {lam : YoungDiagram} {r c : ℕ}
    (h1 : ∀ i < r, (i, c) ∈ lam.cells) (h2 : (r, c) ∉ lam.cells) :
    lam.colLen c = r := by
  have hle : lam.colLen c ≤ r := by
    by_contra hnot
    exact h2 ((YoungDiagram.mem_cells _).mpr (lam.mem_iff_lt_colLen.mpr (lt_of_not_ge hnot)))
  have hge : r ≤ lam.colLen c := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · exact Nat.zero_le _
    · have hlt := lam.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells _).mp (h1 (r - 1) (by omega)))
      omega
  exact le_antisymm hle hge

private lemma mixedStep_inl_of_none {k ℓ : ℕ} (st : MixedRSState k ℓ) (i : Fin k)
    (hnone : firstGt (fun j ↦ st.2.1 0 j) (st.1.1.rowLen 0) i.1 = none) :
    (mixedStep k ℓ st (Sum.inl i)).1.1.cells = insert (0, st.1.1.rowLen 0) st.1.1.cells ∧
      ⇑(mixedStep k ℓ st (Sum.inl i)).2.1 = updateCell (⇑st.2.1) 0 (st.1.1.rowLen 0) i.1 := by
  have hcorner : mixedStepCorner k ℓ st (Sum.inl i) = (0, st.1.1.rowLen 0) := by
    rw [mixedStepCorner_def, mixedStepGrid_inl, rowInsertGrid_of_none hnone]
  refine ⟨?_, ?_⟩
  · rw [cells_mixedStep, hcorner]
  · rw [mixedStep_entry, mixedStepGrid_inl, rowInsertGrid_of_none hnone]

private lemma mixedStep_inr_of_none {k ℓ : ℕ} (st : MixedRSState k ℓ) (j : Fin ℓ)
    (hnone : firstGt (fun i ↦ st.2.1 i 0) (st.1.1.colLen 0) (k + j.1) = none) :
    (mixedStep k ℓ st (Sum.inr j)).1.1.cells = insert (st.1.1.colLen 0, 0) st.1.1.cells ∧
      ⇑(mixedStep k ℓ st (Sum.inr j)).2.1 =
        updateCell (⇑st.2.1) (st.1.1.colLen 0) 0 (k + j.1) := by
  have hcorner : mixedStepCorner k ℓ st (Sum.inr j) = (st.1.1.colLen 0, 0) := by
    rw [mixedStepCorner_def, mixedStepGrid_inr, colInsertGrid_of_none hnone]
  refine ⟨?_, ?_⟩
  · rw [cells_mixedStep, hcorner]
  · rw [mixedStep_entry, mixedStepGrid_inr, colInsertGrid_of_none hnone]

/-- **Discrepancy 1b (Proof of `prop:hook-content`, L265)**: genuine Berele–Regev mixed insertion
(`[BR87, §2.5–2.7]`) on `w = t₁² u₁²` produces shape `(2, 1, 1) ≠ (2, 2)`, violating both L265
sum equations (`shape_0 + shape_1 = 3 ≠ 2 = A_{≤ 1}` and `shape'_0 = 3 ≠ 2 = B_{≤ 0}`). -/
theorem mixedRSInsertion_twoTwo_shape_eq :
    let w : List (Fin 2 ⊕ Fin 2) := [Sum.inl 0, Sum.inl 0, Sum.inr 0, Sum.inr 0]
    (mixedRSInsertion 2 2 w).1.1 = diagTwoOneOne ∧
      (mixedRSInsertion 2 2 w).1.1.rowLen 0 + (mixedRSInsertion 2 2 w).1.1.rowLen 1 = 3 ∧
      (mixedRSInsertion 2 2 w).1.1.colLen 0 = 3 ∧
      (mixedRSInsertion 2 2 w).1.1 ≠ diagTwoTwo := by
  intro w
  let st₀ := mixedRSState 2 2 []
  have h0_cells : st₀.1.1.cells = ∅ := by
    rw [show st₀ = mixedRSInit 2 2 from mixedRSState_nil 2 2, shape_mixedRSInit,
      YoungDiagram.cells_bot]
  have h0_grid : ∀ r c, st₀.2.1 r c = 0 := fun r c ↦
    st₀.2.1.zeros (by rw [show st₀ = mixedRSInit 2 2 from mixedRSState_nil 2 2,
      shape_mixedRSInit]; exact YoungDiagram.notMem_bot _)
  have hr0 : st₀.1.1.rowLen 0 = 0 := rowLen_eq_of_cells_spec
    (fun _ h ↦ absurd h (Nat.not_lt_zero _)) (by rw [h0_cells]; exact Finset.notMem_empty _)
  let st₁ := mixedStep 2 2 st₀ (Sum.inl 0)
  have hnone1 : firstGt (fun j ↦ st₀.2.1 0 j) (st₀.1.1.rowLen 0) 0 = none :=
    (firstGt_eq_none_iff _ _ _).mpr fun j hj ↦ by rw [hr0] at hj; omega
  obtain ⟨h1_cells_raw, h1_grid⟩ := mixedStep_inl_of_none st₀ (0 : Fin 2) hnone1
  have h1_cells : st₁.1.1.cells = {(0, 0)} := by
    rw [h1_cells_raw, hr0, h0_cells]; rfl
  have hr1 : st₁.1.1.rowLen 0 = 1 := rowLen_eq_of_cells_spec
    (fun j hj ↦ by interval_cases j; simp [h1_cells]) (by simp [h1_cells])
  let st₂ := mixedStep 2 2 st₁ (Sum.inl 0)
  have hnone2 : firstGt (fun j ↦ st₁.2.1 0 j) (st₁.1.1.rowLen 0) 0 = none :=
    (firstGt_eq_none_iff _ _ _).mpr fun j hj ↦ by
      rw [hr1] at hj; interval_cases j
      rw [h1_grid, updateCell_apply, hr0]; simp
  obtain ⟨h2_cells_raw, h2_grid⟩ := mixedStep_inl_of_none st₁ (0 : Fin 2) hnone2
  have h2_cells : st₂.1.1.cells = {(0, 0), (0, 1)} := by
    rw [h2_cells_raw, hr1, h1_cells]
    ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hc2 : st₂.1.1.colLen 0 = 1 := colLen_eq_of_cells_spec
    (fun i hi ↦ by interval_cases i; simp [h2_cells]) (by simp [h2_cells])
  let st₃ := mixedStep 2 2 st₂ (Sum.inr 0)
  have hnone3 : firstGt (fun i ↦ st₂.2.1 i 0) (st₂.1.1.colLen 0) (2 + (0 : Fin 2).1) = none :=
    (firstGt_eq_none_iff _ _ _).mpr fun i hi ↦ by
      rw [hc2] at hi; interval_cases i
      rw [h2_grid, updateCell_apply, hr1, h1_grid, updateCell_apply, hr0]
      simp
  obtain ⟨h3_cells_raw, h3_grid⟩ := mixedStep_inr_of_none st₂ (0 : Fin 2) hnone3
  have h3_cells : st₃.1.1.cells = {(0, 0), (0, 1), (1, 0)} := by
    rw [h3_cells_raw, hc2, h2_cells]
    ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hc3 : st₃.1.1.colLen 0 = 2 := colLen_eq_of_cells_spec
    (fun i hi ↦ by interval_cases i <;> simp [h3_cells]) (by simp [h3_cells])
  let st₄ := mixedStep 2 2 st₃ (Sum.inr 0)
  have hnone4 : firstGt (fun i ↦ st₃.2.1 i 0) (st₃.1.1.colLen 0) (2 + (0 : Fin 2).1) = none :=
    (firstGt_eq_none_iff _ _ _).mpr fun i hi ↦ by
      rw [hc3] at hi; interval_cases i
      · rw [h3_grid, updateCell_apply, hc2, h2_grid, updateCell_apply, hr1, h1_grid,
          updateCell_apply, hr0]
        simp
      · rw [h3_grid, updateCell_apply, hc2]
        simp
  obtain ⟨h4_cells_raw, _⟩ := mixedStep_inr_of_none st₃ (0 : Fin 2) hnone4
  have h4_cells : st₄.1.1.cells = {(0, 0), (0, 1), (1, 0), (2, 0)} := by
    rw [h4_cells_raw, hc3, h3_cells]
    ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hst4 : mixedRSState 2 2 w = st₄ := by
    change mixedRSState 2 2
      (((([] ++ [Sum.inl 0]) ++ [Sum.inl 0]) ++ [Sum.inr 0]) ++ [Sum.inr 0]) = st₄
    rw [mixedRSState_append_singleton, mixedRSState_append_singleton,
      mixedRSState_append_singleton, mixedRSState_append_singleton]
  have hshape : (mixedRSInsertion 2 2 w).1.1 = diagTwoOneOne := by
    apply YoungDiagram.ext
    change (mixedRSState 2 2 w).1.1.cells = diagTwoOneOne.cells
    rw [hst4, h4_cells, cells_diagTwoOneOne]
  refine ⟨hshape, ?_, ?_, ?_⟩
  · rw [hshape, diagTwoOneOne_stats.1, diagTwoOneOne_stats.2.1]
  · rw [hshape, diagTwoOneOne_stats.2.2.1]
  · intro heq
    have h := congrArg (fun d : YoungDiagram ↦ d.rowLen 1) (hshape.symm.trans heq)
    rw [diagTwoOneOne_stats.2.1, diagTwoTwo_stats.2.1] at h
    omega

/-- **Discrepancy 1b (Proof of `prop:hook-content`, L265 on `w = u₁`)**: even on the single odd
letter `w = u₁` (`a = (0, 0)`, `b = (1, 0)`), genuine Berele–Regev mixed insertion gives
`rowLen 0 = 1 ≠ 0 = A_{≤ 0}`. -/
theorem mixedRSInsertion_uOne_rowLen_zero_eq :
    (mixedRSInsertion 2 2 [Sum.inr 0]).1.1.rowLen 0 = 1 := by
  let st₀ := mixedRSState 2 2 []
  have h0_cells : st₀.1.1.cells = ∅ := by
    rw [show st₀ = mixedRSInit 2 2 from mixedRSState_nil 2 2, shape_mixedRSInit,
      YoungDiagram.cells_bot]
  have hc0 : st₀.1.1.colLen 0 = 0 := colLen_eq_of_cells_spec
    (fun _ h ↦ absurd h (Nat.not_lt_zero _)) (by rw [h0_cells]; exact Finset.notMem_empty _)
  have hnone : firstGt (fun i ↦ st₀.2.1 i 0) (st₀.1.1.colLen 0) (2 + (0 : Fin 2).1) = none :=
    (firstGt_eq_none_iff _ _ _).mpr fun i hi ↦ by rw [hc0] at hi; omega
  obtain ⟨h1_cells_raw, _⟩ := mixedStep_inr_of_none st₀ (0 : Fin 2) hnone
  have hst1 : mixedRSState 2 2 [Sum.inr 0] = mixedStep 2 2 st₀ (Sum.inr 0) := by
    change mixedRSState 2 2 ([] ++ [Sum.inr 0]) = _
    rw [mixedRSState_append_singleton]
  have hcells : (mixedRSInsertion 2 2 [Sum.inr 0]).1.1.cells = {(0, 0)} := by
    change (mixedRSState 2 2 [Sum.inr 0]).1.1.cells = {(0, 0)}
    rw [hst1, h1_cells_raw, hc0, h0_cells]; rfl
  exact rowLen_eq_of_cells_spec
    (fun j hj ↦ by interval_cases j; simp [hcells]) (by simp [hcells])

/-- **Discrepancy 1c (L606–614, `Conv(B_λ) = H`, `Newton(S_λ) = H`)**: on `diagTwoOneOne` with
`k = 2, ℓ = 1`, the integer point `(0, 3, 1)` belongs to `hookPolyhedron 2 1 diagTwoOneOne ∩
intPoints` yet lies outside `Supp(S_{(2,1,1)})` and outside `Newton(S_{(2,1,1)})`. -/
theorem hookPolyhedron_inter_intPoints_ne_support_twoOneOne :
    let uBad : Fin 2 ⊕ Fin 1 →₀ ℕ := Finsupp.equivFunOnFinite.symm (Sum.elim ![0, 3] ![1])
    exponentCast uBad ∈ hookPolyhedron 2 1 diagTwoOneOne ∩ intPoints (Fin 2 ⊕ Fin 1) ∧
      uBad ∉ (superSchurPoly 2 1 ℤ diagTwoOneOne).support ∧
      exponentCast uBad ∉ (superSchurPoly 2 1 ℤ diagTwoOneOne).newtonPolytope ∧
      (superSchurPoly 2 1 ℤ diagTwoOneOne).newtonPolytope ≠ hookPolyhedron 2 1 diagTwoOneOne := by
  intro uBad
  obtain ⟨hr0, hr1, hc0, hcard⟩ := diagTwoOneOne_stats
  have hhook : SatisfiesHookInequalities 2 1 diagTwoOneOne
      (fun i ↦ uBad (Sum.inl i)) (fun j ↦ uBad (Sum.inr j)) := by
    rw [satisfiesHookInequalities_iff]
    have hu : ∀ i : Fin 2, uBad (Sum.inl i) = ![0, 3] i := fun i ↦ by
      fin_cases i <;> simp [uBad]
    refine ⟨fun r ↦ ?_, fun s ↦ ?_, ?_⟩
    · simp_rw [hu]
      fin_cases r
      · rw [Finset.sum_range_one, hr0]; decide
      · dsimp only
        rw [Finset.sum_range_succ, Finset.sum_range_one, hr0, hr1]
        decide
    · fin_cases s
      simp [uBad, hc0]
    · simp [uBad, hcard, Fin.sum_univ_two]
  have hmemH : exponentCast uBad ∈
      hookPolyhedron 2 1 diagTwoOneOne ∩ intPoints (Fin 2 ⊕ Fin 1) := by
    rw [hookPolyhedron_inter_intPoints_eq]
    exact ⟨uBad, hhook, rfl⟩
  have hnot_supp : uBad ∉ (superSchurPoly 2 1 ℤ diagTwoOneOne).support := by
    rw [exampleTwoTwoOne_mem_support_iff]
    simp [uBad]
  have hnot_newt : exponentCast uBad ∉ (superSchurPoly 2 1 ℤ diagTwoOneOne).newtonPolytope := by
    intro hmemN
    have hsat := hasSaturatedNewtonPolytope_superSchurPoly 2 1 ℤ isHookPartition_diagTwoOneOne
    rw [hasSaturatedNewtonPolytope_iff] at hsat
    have hexp : exponentCast uBad ∈ (superSchurPoly 2 1 ℤ diagTwoOneOne).exponentSupport :=
      hsat ▸ ⟨hmemN, hmemH.2⟩
    obtain ⟨v, hv, hveq⟩ := MvPolynomial.mem_exponentSupport_iff.mp hexp
    have hveq' : v = uBad := by
      ext c
      have := congrFun hveq c
      simp only [exponentCast_apply] at this
      exact Nat.cast_injective this
    exact hnot_supp (hveq' ▸ hv)
  refine ⟨hmemH, hnot_supp, hnot_newt, fun heq ↦ hnot_newt (heq ▸ hmemH.1)⟩

/-! ### Discrepancy 2: Converse of Hoffman–Kruskal without `0 ≤ x` (`thm:HK`, L415–423) -/

/-- Counterexample matrix `M = !![1, 2]` to the converse of `thm:HK` (L415–423) without
nonnegativity `0 ≤ x`. -/
def hkCounterMatrix : Matrix (Fin 1) (Fin 2) ℤ := !![1, 2]

/-- **Discrepancy 2a (`thm:HK`, L415–423)**: `hkCounterMatrix = !![1, 2]` is not totally
unimodular. -/
theorem not_isTotallyUnimodular_hkCounterMatrix :
    ¬ hkCounterMatrix.IsTotallyUnimodular := by
  intro htu
  have hdet := (Matrix.isTotallyUnimodular_iff hkCounterMatrix).mp htu 1 (fun _ ↦ 0) (fun _ ↦ 1)
  have hval : (hkCounterMatrix.submatrix (fun _ : Fin 1 ↦ (0 : Fin 1))
      (fun _ : Fin 1 ↦ (1 : Fin 2))).det = 2 := by
    simp [hkCounterMatrix]
  rw [hval] at hdet
  rcases hdet with ⟨s, hs⟩
  cases s <;> norm_num at hs

/-- **Discrepancy 2b (`thm:HK`, L415–423)**: for every integer `b : Fin 1 → ℤ`, the halfspace
polyhedron `{x : Fin 2 → ℝ | hkCounterMatrix *ᵥ x ≤ b}` equals its integer hull. -/
theorem integerHull_halfspacePolyhedron_hkCounterMatrix_eq (b : Fin 1 → ℤ) :
    integerHull ((hkCounterMatrix.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
      (fun i ↦ (b i : ℝ))) =
      (hkCounterMatrix.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) := by
  let P : Set (Fin 2 → ℝ) :=
    (hkCounterMatrix.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))
  refine Set.Subset.antisymm
    (integerHull_subset_of_convex (Matrix.convex_halfspacePolyhedron _ _)) ?_
  let T : ℤ × ℤ → (Fin 2 → ℝ) := fun p ↦ ![((p.1 - 2 * p.2 : ℤ) : ℝ), (p.2 : ℝ)]
  have hT_mem : ∀ a c : ℤ, a ≤ b 0 → T (a, c) ∈ P ∩ intPoints (Fin 2) := by
    intro a c hac
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_halfspacePolyhedron_iff]
      intro i
      fin_cases i
      change ((hkCounterMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ T (a, c)) 0 ≤ (b 0 : ℝ)
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hkCounterMatrix, Matrix.map_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, T]
      push_cast
      have : (a : ℝ) ≤ (b 0 : ℝ) := Int.cast_le.mpr hac
      linarith
    · rw [mem_intPoints_iff]
      intro i
      fin_cases i
      · exact ⟨a - 2 * c, rfl⟩
      · exact ⟨c, rfl⟩
  have hseg_sub : ∀ a₁ c₁ a₂ c₂ : ℤ, a₁ ≤ b 0 → a₂ ≤ b 0 →
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        (1 - s) • T (a₁, c₁) + s • T (a₂, c₂) ∈ integerHull P := by
    intro a₁ c₁ a₂ c₂ ha₁ ha₂ s hs0 hs1
    rw [integerHull_def]
    exact segment_subset_convexHull (hT_mem a₁ c₁ ha₁) (hT_mem a₂ c₂ ha₂)
      ⟨1 - s, s, sub_nonneg.mpr hs1, hs0, sub_add_cancel 1 s, rfl⟩
  intro x hx
  rw [Matrix.mem_halfspacePolyhedron_iff] at hx
  have hx0 : x 0 + 2 * x 1 ≤ (b 0 : ℝ) := by
    have h := hx 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hkCounterMatrix, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    push_cast at h
    linarith
  let y₀ : ℝ := x 0 + 2 * x 1
  let k₀ : ℤ := ⌊y₀⌋
  let k₁ : ℤ := ⌊x 1⌋
  let t : ℝ := x 1 - (k₁ : ℝ)
  have ht0 : 0 ≤ t := sub_nonneg.mpr (Int.floor_le (x 1))
  have ht1 : t ≤ 1 := (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (x 1))).le
  by_cases hy : y₀ = (b 0 : ℝ)
  · have hx0_eq : x 0 = (b 0 : ℝ) - 2 * x 1 := by
      dsimp [y₀] at hy
      linarith
    have hcomb : x = (1 - t) • T (b 0, k₁) + t • T (b 0, k₁ + 1) := by
      ext i
      fin_cases i
      · simp only [T, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_one]
        dsimp [t]
        rw [hx0_eq]
        ring
      · simp only [T, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Int.cast_add, Int.cast_one]
        dsimp [t]
        ring
    rw [hcomb]
    exact hseg_sub (b 0) k₁ (b 0) (k₁ + 1) le_rfl le_rfl t ht0 ht1
  · have hy_lt : y₀ < (b 0 : ℝ) := lt_of_le_of_ne hx0 hy
    have hk₀_le : k₀ + 1 ≤ b 0 := Int.floor_lt.mpr hy_lt
    have hk₀_le' : k₀ ≤ b 0 := by omega
    let s : ℝ := y₀ - (k₀ : ℝ)
    have hs0 : 0 ≤ s := sub_nonneg.mpr (Int.floor_le y₀)
    have hs1 : s ≤ 1 := (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one y₀)).le
    let p₀ := (1 - t) • T (k₀, k₁) + t • T (k₀, k₁ + 1)
    let p₁ := (1 - t) • T (k₀ + 1, k₁) + t • T (k₀ + 1, k₁ + 1)
    have hp₀ : p₀ ∈ integerHull P := hseg_sub k₀ k₁ k₀ (k₁ + 1) hk₀_le' hk₀_le' t ht0 ht1
    have hp₁ : p₁ ∈ integerHull P := hseg_sub (k₀ + 1) k₁ (k₀ + 1) (k₁ + 1) hk₀_le hk₀_le t ht0 ht1
    have hcomb : x = (1 - s) • p₀ + s • p₁ := by
      ext i
      fin_cases i
      · simp only [p₀, p₁, T, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_one]
        dsimp [s, t, y₀]
        ring
      · simp only [p₀, p₁, T, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Int.cast_add, Int.cast_one]
        dsimp [s, t]
        ring
    rw [hcomb]
    exact (convex_convexHull ℝ (P ∩ intPoints (Fin 2))) hp₀ hp₁ (sub_nonneg.mpr hs1) hs0
      (sub_add_cancel 1 s)

/-! ### Discrepancies 3–6: Rado support, Remark 2.1 LP, Observation, and Schur partial sums -/

/-- **Discrepancy 3 (`cor:support-schur`, L342–355, and `Π(μ)`, L99–101)**: for `lam = (1, 1)` and
`k = 2 ≥ ℓ(lam)`, the weight `d = (0, 2)` satisfies all initial-segment inequalities
`∑_{i ≤ r} d_i ≤ ∑_{i ≤ r} lam_i` and `|d| = |lam|`, yet `d ∉ Supp(s_{(1, 1)}(x₁, x₂))`. -/
theorem radoCounter_satisfies_initial_not_mem_support :
    let d : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![0, 2]
    diagOneOne.colLen 0 ≤ 2 ∧
      (∀ r : Fin 2, ∑ i ∈ Finset.univ.filter (· ≤ r), d i ≤
        ∑ i ∈ Finset.range (r.1 + 1), diagOneOne.rowLen i) ∧
      (∑ i : Fin 2, d i = diagOneOne.card) ∧
      d ∉ (TauCeti.diagramSchurPoly 2 ℤ diagOneOne).support := by
  intro d
  obtain ⟨hr0, hr1, hc0, hcard⟩ := diagOneOne_stats
  have hcol : diagOneOne.colLen 0 ≤ 2 := by rw [hc0]
  have hd : ∀ i : Fin 2, d i = ![0, 2] i := fun i ↦ by fin_cases i <;> simp [d]
  refine ⟨hcol, fun r ↦ ?_, ?_, ?_⟩
  · simp_rw [hd]
    fin_cases r
    · rw [Finset.sum_range_one, hr0]; decide
    · dsimp only
      rw [Finset.sum_range_succ, Finset.sum_range_one, hr0, hr1]
      decide
  · simp [d, hcard, Fin.sum_univ_two]
  · rw [mem_support_diagramSchurPoly_iff_forall_subset hcol]
    intro h
    have h1 := h.1 {1}
    simp [d, hr0] at h1

/-- **Discrepancy 4 (`Remark 2.1`, L619–626)**: on `diagTwoOneOne` with `k = 2, ℓ = 1` and objective
`c = (0, 1, 0)`, optimizing over `H = hookPolyhedron 2 1 diagTwoOneOne` attains its maximum `3`
exclusively outside `Newton(S_{(2,1,1)})` (at `(0, 3, 1) ∉ Supp(S_{(2,1,1)})`), whereas every
exponent in `Supp(S_{(2,1,1)})` has `c ⬝ᵥ x ≤ 2`. -/
theorem remarkTwoOne_hookPolyhedron_max_not_mem_support :
    let c : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim ![0, 1] ![0]
    let xBad : Fin 2 ⊕ Fin 1 → ℝ :=
      exponentCast (Finsupp.equivFunOnFinite.symm (Sum.elim ![0, 3] ![1]))
    IsMaxOn (fun x ↦ c ⬝ᵥ x) (hookPolyhedron 2 1 diagTwoOneOne) xBad ∧
      c ⬝ᵥ xBad = 3 ∧
      (∀ u ∈ (superSchurPoly 2 1 ℤ diagTwoOneOne).support, c ⬝ᵥ exponentCast u ≤ 2) ∧
      (∀ x ∈ hookPolyhedron 2 1 diagTwoOneOne,
        IsMaxOn (fun y ↦ c ⬝ᵥ y) (hookPolyhedron 2 1 diagTwoOneOne) x →
          x ∉ (superSchurPoly 2 1 ℤ diagTwoOneOne).newtonPolytope) := by
  intro c xBad
  have hxBad_mem : xBad ∈ hookPolyhedron 2 1 diagTwoOneOne :=
    hookPolyhedron_inter_intPoints_ne_support_twoOneOne.1.1
  have hc_eval : ∀ x : Fin 2 ⊕ Fin 1 → ℝ, c ⬝ᵥ x = x (Sum.inl 1) := by
    intro x
    simp [c, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hxBad_val : c ⬝ᵥ xBad = 3 := by
    rw [hc_eval]
    simp [xBad]
  have hle_three : ∀ x ∈ hookPolyhedron 2 1 diagTwoOneOne, c ⬝ᵥ x ≤ 3 := by
    intro x hx
    rw [mem_hookPolyhedron_iff] at hx
    have hr1 := hx.1 (1 : Fin 2)
    have hnonneg0 := hx.2.2.2 (Sum.inl 0)
    obtain ⟨hr0_val, hr1_val, _, _⟩ := diagTwoOneOne_stats
    have hfilt : (Finset.univ.filter (fun i : Fin 2 ↦ i ≤ 1)) = Finset.univ := by
      ext i; fin_cases i <;> simp
    rw [hfilt, Fin.sum_univ_two, Fin.val_one,
      show (1 : ℕ) + 1 = 2 from rfl, Finset.sum_range_succ,
      Finset.sum_range_one, hr0_val, hr1_val] at hr1
    rw [hc_eval]
    push_cast at hr1
    linarith
  refine ⟨fun x hx ↦ ?_, hxBad_val, ?_, ?_⟩
  · change c ⬝ᵥ x ≤ c ⬝ᵥ xBad
    rw [hxBad_val]
    exact hle_three x hx
  · intro u hu
    rw [exampleTwoTwoOne_mem_support_iff] at hu
    rw [hc_eval, exponentCast_apply]
    rcases hu with h | h | h | h | h | h | h <;>
      · have hu1 := congrArg (fun t : ℕ × ℕ × ℕ ↦ t.2.1) h
        dsimp at hu1
        rw [hu1]
        norm_num
  · intro x _ hxMax hxNewt
    have hge : 3 ≤ c ⬝ᵥ x := hxBad_val ▸ hxMax hxBad_mem
    have hbound : c ⬝ᵥ x ≤ 2 := by
      have hxB := (newtonPolytope_superSchurPoly_eq_basePolyhedron 2 1 ℤ
        isHookPartition_diagTwoOneOne) ▸ hxNewt
      rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff] at hxB
      have hsing := hxB.1 {Sum.inl 1}
      have h10 := hookCap_diagTwoOneOne_values.2.1
      rw [jointHookCapacity_def] at hsing
      have hL : (({Sum.inl 1} : Finset (Fin 2 ⊕ Fin 1)).filter
          fun e : Fin 2 ⊕ Fin 1 ↦ e.isLeft).card = 1 := by decide
      have hR : (({Sum.inl 1} : Finset (Fin 2 ⊕ Fin 1)).filter
          fun e : Fin 2 ⊕ Fin 1 ↦ e.isRight).card = 0 := by decide
      rw [hL, hR, h10, Finset.sum_singleton] at hsing
      rw [hc_eval]
      exact_mod_cast hsing
    linarith

/-- **Valid `t`-half of `Observation` (L213)**: for any `T : SuperYoungTableau k ℓ lam`, `r ≤ k`,
and cell `(i, j) ∈ lam`, if `T i j < r` then `i < r`. -/
theorem row_lt_of_superYoungTableau_lt {k ℓ r : ℕ} {lam : YoungDiagram}
    (T : SuperYoungTableau k ℓ lam) (hr : r ≤ k) {i j : ℕ} (hc : (i, j) ∈ lam)
    (hlt : T i j < r) : i < r :=
  lt_of_le_of_lt (T.row_le_entry_of_lt hc (lt_of_lt_of_le hlt hr)) hlt

/-- **Discrepancy 5 (`Observation`, L213 `u`-half)**: in `exampleTableauOne` (`k = 3, ℓ = 2`), cell
`(0, 2)` holds `u₁ = 3` at column index `2`, refuting the claim that `u₁, ..., u_s` are confined
to the first `s` columns. -/
theorem exampleTableauOne_zero_two_eq :
    (0, 2) ∈ diagThreeThreeOne ∧ exampleTableauOne 0 2 = 3 + 0 ∧ ¬ ((2 : ℕ) < 1) :=
  ⟨mem_diagThreeThreeOne_iff.mpr (Or.inl ⟨rfl, by decide⟩), by simp, by decide⟩

/-- **Discrepancy 6 (`Eq. \eqref{SchurExpansion}`, L96)**: `diagOneOne = (1, 1)` and `diagTwo = (2)`
satisfy partial-sum dominance `∀ n, ∑_{i < n} μ_i ≤ ∑_{i < n} lam_i`, yet
`¬ (diagOneOne ≤ diagTwo)`. -/
theorem diagOneOne_partial_sum_le_diagTwo_not_le :
    (∀ n : ℕ, ∑ i ∈ Finset.range n, diagOneOne.rowLen i ≤
      ∑ i ∈ Finset.range n, diagTwo.rowLen i) ∧
      ¬ (diagOneOne ≤ diagTwo) := by
  refine ⟨fun n ↦ ?_, ?_⟩
  · have hsum_one : ∑ i ∈ Finset.range n, diagOneOne.rowLen i ≤ 2 := by
      have hcard := diagOneOne_stats.2.2.2
      have hcol := diagOneOne_stats.2.2.1
      have htot := YoungDiagram.card_eq_sum_range_rowLen diagOneOne hcol.le
      rw [hcard] at htot
      rcases le_or_gt n 2 with hn | hn
      · rw [htot]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono hn)
      · have hsplit := Finset.sum_range_add_sum_Ico (fun i ↦ diagOneOne.rowLen i) hn.le
        have hzero : ∑ i ∈ Finset.Ico 2 n, diagOneOne.rowLen i = 0 :=
          Finset.sum_eq_zero fun i hi ↦
            YoungDiagram.rowLen_eq_zero_of_colLen_le
              (hcol.le.trans (Finset.mem_Ico.mp hi).1)
        omega
    rcases n with _ | n
    · simp
    · have hsum_two : 2 ≤ ∑ i ∈ Finset.range (n + 1), diagTwo.rowLen i := by
        calc 2 = diagTwo.rowLen 0 := diagOne_diagTwo_stats.2.2.symm
          _ = ∑ i ∈ Finset.range 1, diagTwo.rowLen i := by simp
          _ ≤ ∑ i ∈ Finset.range (n + 1), diagTwo.rowLen i :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ (Nat.zero_le n)))
      exact hsum_one.trans hsum_two
  · intro hle
    have hmem2 := hle one_zero_mem_diagOneOne
    rw [mem_diagTwo_iff] at hmem2
    omega

/-! ### Discrepancy 7: Product polytopes `P_μ` (`L109–125`, `\eqref{eq:p_mu}`) -/

/-- The one-row Young diagram `(3)`. -/
def diagThree : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![3] (by decide)

/-- The Young diagram `(2, 1)`. -/
def diagTwoOne : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![2, 1] (by decide)

private lemma mem_diagThree_iff {i j : ℕ} : (i, j) ∈ diagThree ↔ i = 0 ∧ j < 3 := by
  rw [diagThree, YoungDiagram.mem_ofRowLensFin_iff]
  constructor
  · rintro ⟨hi, hj⟩
    interval_cases i
    exact ⟨rfl, by simpa using hj⟩
  · rintro ⟨rfl, hj⟩
    exact ⟨by decide, by simpa using hj⟩

private lemma cells_diagThree : diagThree.cells = {(0, 0), (0, 1), (0, 2)} := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, mem_diagThree_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

private lemma isHookPartition_diagThree : diagThree.IsHookPartition 2 2 := by
  rw [YoungDiagram.isHookPartition_iff, diagThree,
    YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by decide)]
  exact Nat.zero_le _

private lemma mem_diagTwoOne_iff {i j : ℕ} :
    (i, j) ∈ diagTwoOne ↔ (i = 0 ∧ j < 2) ∨ (i = 1 ∧ j < 1) := by
  rw [diagTwoOne, YoungDiagram.mem_ofRowLensFin_iff]
  constructor
  · rintro ⟨hi, hj⟩
    interval_cases i
    · exact Or.inl ⟨rfl, by simpa using hj⟩
    · exact Or.inr ⟨rfl, by simpa using hj⟩
  · rintro (⟨rfl, hj⟩ | ⟨rfl, hj⟩)
    · exact ⟨by decide, by simpa using hj⟩
    · exact ⟨by decide, by simpa using hj⟩

private lemma cells_diagTwoOne : diagTwoOne.cells = {(0, 0), (0, 1), (1, 0)} := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, mem_diagTwoOne_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

private lemma isHookPartition_diagTwoOne : diagTwoOne.IsHookPartition 2 2 := by
  rw [YoungDiagram.isHookPartition_iff, diagTwoOne,
    YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl]
  exact Nat.zero_le _

private lemma diagTwoOne_transpose_eq : diagTwoOne.transpose = diagTwoOne := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
    Prod.swap_prod_mk, mem_diagTwoOne_iff, mem_diagTwoOne_iff]
  omega

private lemma diagOne_transpose_eq : diagOne.transpose = diagOne := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
    Prod.swap_prod_mk, mem_diagOne_iff, mem_diagOne_iff]
  omega

/-- **Discrepancy 7a (`\eqref{eq:p_mu}`, L110–112)**: for `lam = (2, 2)` and `μ = (1)` (`μ ≤ lam`,
`lam ∈ H(2, 2)`), the conjugate skew difference `(lam / μ)'` has row counts `(1, 2)` (not
weakly decreasing) and does not form a `YoungDiagram`, so `\Pi((\lambda/\mu)')` is not a
partition permutahedron in general. -/
theorem skew_transpose_not_partition_twoTwo :
    diagTwoTwo.IsHookPartition 2 2 ∧
      diagOne ≤ diagTwoTwo ∧
      diagTwoTwo.transpose.rowLen 0 - diagOne.transpose.rowLen 0 <
        diagTwoTwo.transpose.rowLen 1 - diagOne.transpose.rowLen 1 ∧
      (¬ ∃ η : YoungDiagram,
        η.cells = diagTwoTwo.transpose.cells \ diagOne.transpose.cells) := by
  have hle : diagOne ≤ diagTwoTwo := by
    rintro ⟨i, j⟩ hc
    rw [mem_diagOne_iff] at hc
    rw [← YoungDiagram.mem_cells, cells_diagTwoTwo]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have hcol1_one : diagOne.colLen 1 = 0 := colLen_eq_of_cells_spec
    (fun _ h ↦ absurd h (Nat.not_lt_zero _))
    (by rw [YoungDiagram.mem_cells, mem_diagOne_iff]; decide)
  have hcol0_one : diagOne.colLen 0 = 1 := colLen_eq_of_cells_spec
    (fun i hi ↦ by interval_cases i; rw [YoungDiagram.mem_cells, mem_diagOne_iff]; decide)
    (by rw [YoungDiagram.mem_cells, mem_diagOne_iff]; decide)
  refine ⟨isHookPartition_diagTwoTwo, hle, ?_, ?_⟩
  · rw [YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose,
      YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose,
      diagTwoTwo_stats.2.2.1, diagTwoTwo_stats.2.2.2.1, hcol0_one, hcol1_one]
    decide
  · rintro ⟨η, hη⟩
    have hmem10 : (1, 0) ∈ diagTwoTwo.transpose.cells \ diagOne.transpose.cells := by
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · rw [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_prod_mk,
          ← YoungDiagram.mem_cells, cells_diagTwoTwo]
        decide
      · rw [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_prod_mk,
          mem_diagOne_iff]
        decide
    have hmem00 : (0, 0) ∈ η :=
      η.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.zero_le 1, le_rfl⟩)
        ((YoungDiagram.mem_cells _).mp (hη ▸ hmem10))
    have h00_sdiff : (0, 0) ∈ diagTwoTwo.transpose.cells \ diagOne.transpose.cells :=
      hη ▸ (YoungDiagram.mem_cells _).mpr hmem00
    have hnot : (0, 0) ∉ diagOne.transpose.cells := (Finset.mem_sdiff.mp h00_sdiff).2
    exact hnot ((YoungDiagram.mem_cells _).mpr (by
      rw [YoungDiagram.mem_transpose, Prod.swap_prod_mk, mem_diagOne_iff]; decide))

/-- **Discrepancy 7b (`\eqref{eq:supp_prod}`, `\eqref{eq:supp_s_lambda}`,
`\eqref{eq:newton_s_lambda}`, L113–125)**: even when `(lam / μ)'` is a partition — here
`k = 2, ℓ = 2`, `lam = (3) ∈ H(2, 2)`, `μ = ⊥`, so `(lam / μ)' = (1, 1, 1)` — the point
`(0, 0, 0, 3)` satisfies all `L99–101` initial-segment permutahedron bounds for
`P_⊥ = Π(⊥) × Π((1, 1, 1))`, yet `s_⊥(x) * s_{(1,1,1)}(y) = 0` and `(0, 0, 0, 3)` lies outside
`Supp(S_{(3)})` and `Newton(S_{(3)})`. -/
theorem perm_box_zero_three_mem_paper_not_mem_support :
    let a : Fin 2 → ℕ := ![0, 0]
    let b : Fin 2 → ℕ := ![0, 3]
    let w : Fin 2 ⊕ Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (Sum.elim a b)
    diagThree.IsHookPartition 2 2 ∧
      (⊥ : YoungDiagram) ≤ diagThree ∧
      (∀ r : Fin 2, r.1 + 1 < 2 →
        ∑ i ∈ Finset.univ.filter (· ≤ r), a i ≤
          ∑ i ∈ Finset.range (r.1 + 1), (⊥ : YoungDiagram).rowLen i) ∧
      (∑ i : Fin 2, a i = (⊥ : YoungDiagram).card) ∧
      (∀ s : Fin 2, s.1 + 1 < 2 →
        ∑ j ∈ Finset.univ.filter (· ≤ s), b j ≤
          ∑ j ∈ Finset.range (s.1 + 1), diagThree.transpose.rowLen j) ∧
      (∑ j : Fin 2, b j = diagThree.transpose.card) ∧
      MvPolynomial.rename Sum.inl (TauCeti.diagramSchurPoly 2 ℤ ⊥) *
        MvPolynomial.rename Sum.inr
          (TauCeti.skewSchurPoly 2 ℤ (⊥ : YoungDiagram).transpose diagThree.transpose) = 0 ∧
      w ∉ (MvPolynomial.rename Sum.inl (TauCeti.diagramSchurPoly 2 ℤ ⊥) *
        MvPolynomial.rename Sum.inr
          (TauCeti.skewSchurPoly 2 ℤ (⊥ : YoungDiagram).transpose
            diagThree.transpose)).support ∧
      w ∉ (superSchurPoly 2 2 ℤ diagThree).support ∧
      exponentCast w ∉ (superSchurPoly 2 2 ℤ diagThree).newtonPolytope := by
  intro a b w
  have hr0_t : diagThree.transpose.rowLen 0 = 1 := by
    rw [YoungDiagram.rowLen_transpose]
    exact colLen_eq_of_cells_spec
      (fun i hi ↦ by interval_cases i; rw [cells_diagThree]; decide)
      (by rw [cells_diagThree]; decide)
  have hcard_t : diagThree.transpose.card = 3 := by
    rw [YoungDiagram.card_transpose]
    change diagThree.cells.card = 3
    rw [cells_diagThree]; decide
  have hnot_bot_t : ∀ i j : ℕ, (i, j) ∉ (⊥ : YoungDiagram).transpose := fun i j h ↦
    YoungDiagram.notMem_bot _ (YoungDiagram.mem_transpose.mp h)
  have hempty : IsEmpty (TauCeti.BoundedSkewSSYT 2 (⊥ : YoungDiagram).transpose
      diagThree.transpose) := ⟨fun T ↦ by
    have h01 : T.1 0 0 < T.1 1 0 := T.1.col_strict (by decide : 0 < 1)
      (hnot_bot_t 0 0)
      (by rw [YoungDiagram.mem_transpose, Prod.swap_prod_mk, mem_diagThree_iff]; decide)
    have h12 : T.1 1 0 < T.1 2 0 := T.1.col_strict (by decide : 1 < 2)
      (hnot_bot_t 1 0)
      (by rw [YoungDiagram.mem_transpose, Prod.swap_prod_mk, mem_diagThree_iff]; decide)
    have hlt2 : T.1 2 0 < 2 := T.entry_lt (Finset.mem_sdiff.mpr ⟨by
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_prod_mk,
        mem_diagThree_iff]; decide,
      fun h ↦ hnot_bot_t 2 0 ((YoungDiagram.mem_cells _).mp h)⟩)
    omega⟩
  have hskew0 : TauCeti.skewSchurPoly 2 ℤ (⊥ : YoungDiagram).transpose diagThree.transpose = 0 := by
    rw [TauCeti.skewSchurPoly_eq_sum, Fintype.sum_empty]
  have hprod0 : MvPolynomial.rename Sum.inl (TauCeti.diagramSchurPoly 2 ℤ ⊥) *
      MvPolynomial.rename Sum.inr
        (TauCeti.skewSchurPoly 2 ℤ (⊥ : YoungDiagram).transpose diagThree.transpose) = 0 := by
    rw [hskew0, map_zero, mul_zero]
  have hcap02 : hookCap diagThree 0 2 = 2 := by
    simp only [hookCap_def, cells_diagThree]; decide
  have hnot_supp : w ∉ (superSchurPoly 2 2 ℤ diagThree).support := by
    rw [mem_support_superSchurPoly_iff_satisfiesJointHookInequalities isHookPartition_diagThree]
    intro hj
    have h02 := (satisfiesJointHookInequalities_iff.mp hj).1 ∅ {0, 1}
    have hsum : ∑ j ∈ ({0, 1} : Finset (Fin 2)), w (Sum.inr j) = 3 := by
      simp [w, b]
    simp [hcap02, hsum] at h02
  have hnot_newt : exponentCast w ∉ (superSchurPoly 2 2 ℤ diagThree).newtonPolytope := by
    intro hmemN
    have hsat := hasSaturatedNewtonPolytope_superSchurPoly 2 2 ℤ isHookPartition_diagThree
    rw [hasSaturatedNewtonPolytope_iff] at hsat
    have hInt : exponentCast w ∈ intPoints (Fin 2 ⊕ Fin 2) :=
      ⟨fun e ↦ (w e : ℤ), by ext e; simp⟩
    have hexp : exponentCast w ∈ (superSchurPoly 2 2 ℤ diagThree).exponentSupport :=
      hsat ▸ ⟨hmemN, hInt⟩
    obtain ⟨v, hv, hveq⟩ := MvPolynomial.mem_exponentSupport_iff.mp hexp
    have hveq' : v = w := by
      ext e
      have := congrFun hveq e
      simp only [exponentCast_apply] at this
      exact Nat.cast_injective this
    exact hnot_supp (hveq' ▸ hv)
  refine ⟨isHookPartition_diagThree, bot_le, fun r hr ↦ ?_, ?_, fun s hs ↦ ?_, hcard_t ▸ ?_,
    hprod0, ?_, hnot_supp, hnot_newt⟩
  · fin_cases r
    · simp [a]
    · simp at hr
  · simp [a, YoungDiagram.card]
  · fin_cases s
    · simp [b, Finset.sum_filter]
    · simp at hs
  · simp [b]
  · rw [hprod0]; simp

/-- **Discrepancy 7c (`\eqref{eq:p_mu}`, `\eqref{eq:supp_prod}`, L110–116)**: for `k = 2, ℓ = 2`,
`lam = (2, 1) ∈ H(2, 2)`, and `μ = (1) ≤ lam`, the skew diagram `(lam / μ)' = (2, 1)/(1)`
consists of two disconnected cells `(0, 1)` and `(1, 0)`. Thus `(1, 0, 2, 0)` belongs to
`Supp(s_{(1)}(x) * s_{(2,1)/(1)'}(y))` and `Supp(S_{(2,1)})`, whereas `(2, 0)` lies outside
`Supp(s_{(1,1)}(y))`, outside `basePolyhedron (schurCapacity 2 (1, 1))`, and violates the
initial-segment bound `b₀ ≤ 1` for `(1, 1)`. -/
theorem skew_perm_counter_twoOne_one :
    let w : Fin 2 ⊕ Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (Sum.elim ![1, 0] ![2, 0])
    let b : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![2, 0]
    diagTwoOne.IsHookPartition 2 2 ∧
      diagOne ≤ diagTwoOne ∧
      w ∈ (MvPolynomial.rename Sum.inl (TauCeti.diagramSchurPoly 2 ℤ diagOne) *
        MvPolynomial.rename Sum.inr
          (TauCeti.skewSchurPoly 2 ℤ diagOne.transpose diagTwoOne.transpose)).support ∧
      w ∈ (superSchurPoly 2 2 ℤ diagTwoOne).support ∧
      b ∉ (TauCeti.diagramSchurPoly 2 ℤ diagOneOne).support ∧
      (fun j : Fin 2 ↦ (b j : ℝ)) ∉
        basePolyhedron (fun J ↦ (schurCapacity 2 diagOneOne J : ℝ)) ∧
      ¬ (∑ j ∈ Finset.univ.filter (· ≤ (0 : Fin 2)), b j ≤
        ∑ j ∈ Finset.range 1, diagOneOne.rowLen j) := by
  intro w b
  have hle : diagOne ≤ diagTwoOne := fun c hc ↦ by
    rw [mem_diagOne_iff] at hc
    rw [mem_diagTwoOne_iff]
    exact Or.inl ⟨hc.1, hc.2.trans (by decide)⟩
  let Q₁ : TauCeti.BoundedSSYT 2 diagOne :=
    ⟨⟨fun _ _ ↦ 0, fun _ _ ↦ le_rfl,
      fun {i₁ i₂ j} hi hc ↦ by rw [mem_diagOne_iff] at hc; omega,
      fun _ ↦ rfl⟩,
     fun _ _ _ ↦ Nat.zero_lt_two⟩
  let Q₂ : TauCeti.BoundedSkewSSYT 2 diagOne.transpose diagTwoOne.transpose :=
    ⟨⟨fun _ _ ↦ 0, YoungDiagram.transpose_mono hle, fun _ _ _ ↦ le_rfl,
      fun {i₁ i₂ j} hi h1 h2 ↦ by
        rw [diagTwoOne_transpose_eq, mem_diagTwoOne_iff] at h2
        rw [diagOne_transpose_eq, mem_diagOne_iff] at h1
        rcases h2 with ⟨rfl, _⟩ | ⟨rfl, hj⟩
        · omega
        · have hj0 : j = 0 := by omega
          have hi0 : i₁ = 0 := by omega
          subst hj0 hi0
          exact absurd ⟨rfl, Nat.zero_lt_one⟩ h1,
      fun _ ↦ rfl, fun _ ↦ rfl⟩,
     fun _ _ _ ↦ Nat.zero_lt_two⟩
  have hw_eq : Finsupp.mapDomain Sum.inl Q₁.weight + Finsupp.mapDomain Sum.inr Q₂.weight = w := by
    have hQ1 : Q₁.weight = Finsupp.equivFunOnFinite.symm ![1, 0] := by
      ext i
      rw [TauCeti.BoundedSSYT.weight_apply, SemistandardYoungTableau.content_apply]
      have hcells : diagOne.cells = {(0, 0)} := by
        ext ⟨r, c⟩
        rw [YoungDiagram.mem_cells, mem_diagOne_iff]
        simp only [Finset.mem_singleton, Prod.mk.injEq]
        omega
      have hzero1 : ∀ r c : ℕ, Q₁.1 r c = 0 := fun _ _ ↦ rfl
      fin_cases i
      · simp [hcells, hzero1]
      · simp [hzero1]
    have hQ2 : Q₂.weight = Finsupp.equivFunOnFinite.symm ![2, 0] := by
      ext j
      rw [TauCeti.BoundedSkewSSYT.weight_apply, SkewSemistandardYoungTableau.content_apply]
      have hdiff : diagTwoOne.transpose.cells \ diagOne.transpose.cells = {(0, 1), (1, 0)} := by
        rw [diagTwoOne_transpose_eq, diagOne_transpose_eq, cells_diagTwoOne]
        ext ⟨r, c⟩
        have hc1 : diagOne.cells = {(0, 0)} := by
          ext ⟨r', c'⟩
          rw [YoungDiagram.mem_cells, mem_diagOne_iff]
          simp only [Finset.mem_singleton, Prod.mk.injEq]
          omega
        rw [hc1]
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        omega
      have hzero2 : ∀ r c : ℕ, Q₂.1 r c = 0 := fun _ _ ↦ rfl
      fin_cases j
      · simp [hdiff, hzero2]
      · simp [hzero2]
    ext (i | j)
    · have h0 : (Finsupp.mapDomain Sum.inr Q₂.weight) (Sum.inl i) = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ (by simp)
      simp only [Finsupp.add_apply, w, Finsupp.equivFunOnFinite_symm_apply_apply, Sum.elim_inl,
        Finsupp.mapDomain_apply_of_injective Sum.inl_injective, h0, add_zero, hQ1]
    · have h0 : (Finsupp.mapDomain Sum.inl Q₁.weight) (Sum.inr j) = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ (by simp)
      simp only [Finsupp.add_apply, w, Finsupp.equivFunOnFinite_symm_apply_apply, Sum.elim_inr,
        Finsupp.mapDomain_apply_of_injective Sum.inr_injective, h0, zero_add, hQ2]
  have hmem_prod : w ∈ (MvPolynomial.rename Sum.inl (TauCeti.diagramSchurPoly 2 ℤ diagOne) *
      MvPolynomial.rename Sum.inr
        (TauCeti.skewSchurPoly 2 ℤ diagOne.transpose diagTwoOne.transpose)).support := by
    rw [MvPolynomial.mem_support_iff, TauCeti.diagramSchurPoly_eq_sum,
      TauCeti.skewSchurPoly_eq_sum, map_sum, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial,
      one_mul, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    have hpos :
        0 < ∑ A : TauCeti.BoundedSSYT 2 diagOne,
          ∑ B : TauCeti.BoundedSkewSSYT 2 diagOne.transpose diagTwoOne.transpose,
            if Finsupp.mapDomain Sum.inl A.weight + Finsupp.mapDomain Sum.inr B.weight = w then
              (1 : ℤ) else 0 := by
      refine lt_of_lt_of_le (by decide : (0 : ℤ) < 1) ?_
      have hsingle := Finset.single_le_sum
        (f := fun B : TauCeti.BoundedSkewSSYT 2 diagOne.transpose diagTwoOne.transpose ↦
          if Finsupp.mapDomain Sum.inl Q₁.weight + Finsupp.mapDomain Sum.inr B.weight = w then
            (1 : ℤ) else 0)
        (fun _ _ ↦ by split_ifs <;> decide) (Finset.mem_univ Q₂)
      rw [ite_eq_left hw_eq] at hsingle
      exact hsingle.trans (Finset.single_le_sum
        (f := fun A : TauCeti.BoundedSSYT 2 diagOne ↦
          ∑ B : TauCeti.BoundedSkewSSYT 2 diagOne.transpose diagTwoOne.transpose,
            if Finsupp.mapDomain Sum.inl A.weight + Finsupp.mapDomain Sum.inr B.weight = w then
              (1 : ℤ) else 0)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> decide) (Finset.mem_univ Q₁))
    exact ne_of_gt hpos
  have hmem_super : w ∈ (superSchurPoly 2 2 ℤ diagTwoOne).support := by
    let entry : ℕ → ℕ → ℕ := fun i j ↦
      if (i, j) = (0, 0) then 0 else if (i, j) = (0, 1) ∨ (i, j) = (1, 0) then 2 else 0
    let T : SuperYoungTableau 2 2 diagTwoOne :=
      { entry := entry
        entry_lt' := fun {i j} hc ↦ by
          rw [mem_diagTwoOne_iff] at hc
          rcases hc with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;> interval_cases j <;> simp [entry]
        row_weak' := fun {i j₁ j₂} hj h2 ↦ by
          rw [mem_diagTwoOne_iff] at h2
          rcases h2 with ⟨rfl, hj2⟩ | ⟨rfl, hj2⟩ <;> interval_cases j₂ <;> interval_cases j₁;
            simp [entry]
        col_weak' := fun {i₁ i₂ j} hi h2 ↦ by
          rw [mem_diagTwoOne_iff] at h2
          rcases h2 with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
          · omega
          · interval_cases j; interval_cases i₁; simp [entry]
        row_strict_odd' := fun {i j₁ j₂} hj h2 hodd ↦ by
          rw [mem_diagTwoOne_iff] at h2
          rcases h2 with ⟨rfl, hj2⟩ | ⟨rfl, hj2⟩ <;> interval_cases j₂ <;> interval_cases j₁;
            simp_all [entry]
        col_strict_even' := fun {i₁ i₂ j} hi h2 heven ↦ by
          rw [mem_diagTwoOne_iff] at h2
          rcases h2 with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
          · omega
          · interval_cases j; interval_cases i₁; simp [entry]
        zeros' := fun {i j} hnot ↦ by
          rw [mem_diagTwoOne_iff] at hnot
          dsimp only [entry]
          split_ifs with h1 h2
          · simp only [Prod.mk.injEq] at h1; omega
          · rcases h2 with h2 | h2 <;> simp only [Prod.mk.injEq] at h2 <;> omega
          · rfl }
    rw [mem_support_superSchurPoly_iff]
    refine ⟨T, ?_⟩
    have hT_eq : ∀ r c : ℕ, T r c = entry r c := fun _ _ ↦ rfl
    ext (i | j)
    · rw [superWeight_inl, tCount_def, cells_diagTwoOne]
      fin_cases i <;>
        · simp only [w, hT_eq, entry, Sum.elim_inl, Finsupp.equivFunOnFinite_symm_apply_apply]
          decide
    · rw [superWeight_inr, uCount_def, cells_diagTwoOne]
      fin_cases j <;>
        · simp only [w, hT_eq, entry, Sum.elim_inr, Finsupp.equivFunOnFinite_symm_apply_apply]
          decide
  have hb_not_supp : b ∉ (TauCeti.diagramSchurPoly 2 ℤ diagOneOne).support := by
    rw [mem_support_diagramSchurPoly_iff_forall_subset diagOneOne_stats.2.2.1.le]
    intro h
    have h0 := h.1 {0}
    simp [b, diagOneOne_stats.1] at h0
  have hb_not_base : (fun j : Fin 2 ↦ (b j : ℝ)) ∉
      basePolyhedron (fun J ↦ (schurCapacity 2 diagOneOne J : ℝ)) := by
    intro hmem
    rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff] at hmem
    have h0 := hmem.1 {0}
    simp [b, schurCapacity_def, diagOneOne_stats.1] at h0
  refine ⟨isHookPartition_diagTwoOne, hle, hmem_prod, hmem_super, hb_not_supp, hb_not_base, ?_⟩
  have hfilt : (Finset.univ.filter (· ≤ (0 : Fin 2))) = {0} := by
    ext j; fin_cases j <;> simp
  rw [hfilt, Finset.sum_singleton, Finset.sum_range_one, diagOneOne_stats.1]
  simp [b]

/-! ### Discrepancy 8: Literal `\eqref{eq:snp_schur}` Refutation, Universal Negations,
  and Witness -/

/-- **Discrepancy 8a (`\eqref{eq:snp_schur}`, `SuperSchur.tex:97–108`)**: on `diagOneOne = (1, 1)`
with `k = 2 ≥ ℓ(lam)`, the vector `xBad = (0, 2)` lies in `paperPermutahedron 2 diagOneOne ∩
intPoints (Fin 2)` yet outside `Newton(s_{(1,1)})` and `exponentSupport(s_{(1,1)})`, refuting both
equalities of literal `\eqref{eq:snp_schur}`. -/
theorem paperPermutahedron_ne_newtonPolytope_diagOneOne :
    let xBad : Fin 2 → ℝ := ![0, 2]
    diagOneOne.colLen 0 ≤ 2 ∧
      xBad ∈ paperPermutahedron 2 diagOneOne ∩ intPoints (Fin 2) ∧
      xBad ∉ (TauCeti.diagramSchurPoly 2 ℤ diagOneOne).newtonPolytope ∧
      xBad ∉ (TauCeti.diagramSchurPoly 2 ℤ diagOneOne).exponentSupport ∧
      paperPermutahedron 2 diagOneOne ≠
        (TauCeti.diagramSchurPoly 2 ℤ diagOneOne).newtonPolytope ∧
      paperPermutahedron 2 diagOneOne ∩ intPoints (Fin 2) ≠
        (TauCeti.diagramSchurPoly 2 ℤ diagOneOne).exponentSupport := by
  intro xBad
  obtain ⟨hr0, _, hc0, hcard⟩ := diagOneOne_stats
  have hcol : diagOneOne.colLen 0 ≤ 2 := by rw [hc0]
  have hxBad_paper : xBad ∈ paperPermutahedron 2 diagOneOne := by
    rw [mem_paperPermutahedron_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [xBad], ?_, fun r hr ↦ ?_⟩
    · simp [xBad, hcard, Fin.sum_univ_two]
    · fin_cases r
      · simp [Finset.sum_filter, xBad, hr0]
      · simp at hr
  have hxBad_int : xBad ∈ intPoints (Fin 2) := by
    refine ⟨![0, 2], ?_⟩
    ext i
    fin_cases i <;> simp [xBad]
  have hxBad_not_newt : xBad ∉ (TauCeti.diagramSchurPoly 2 ℤ diagOneOne).newtonPolytope := by
    rw [newtonPolytope_diagramSchurPoly_eq_basePolyhedron 2 ℤ hcol]
    intro hmem
    rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff] at hmem
    have h1 := hmem.1 {1}
    simp [xBad, schurCapacity_def, hr0] at h1
  have hxBad_not_exp : xBad ∉ (TauCeti.diagramSchurPoly 2 ℤ diagOneOne).exponentSupport :=
    fun h ↦ hxBad_not_newt (subset_convexHull ℝ _ h)
  refine ⟨hcol, ⟨hxBad_paper, hxBad_int⟩, hxBad_not_newt, hxBad_not_exp, ?_, ?_⟩
  · intro heq
    exact hxBad_not_newt (heq ▸ hxBad_paper)
  · intro heq
    exact hxBad_not_exp (heq ▸ ⟨hxBad_paper, hxBad_int⟩)

/-- **Literal universal negation of `prop:hook-content` (`SuperSchur.tex:249–255`)** under all
standing paper hypotheses (`0 < k`, `0 < ℓ`, `lam.IsHookPartition k ℓ`). -/
theorem not_propHookContent_literal :
    ¬ ∀ (k ℓ : ℕ) (lam : YoungDiagram),
      0 < k → 0 < ℓ → lam.IsHookPartition k ℓ →
      ∀ (a : Fin k → ℕ) (b : Fin ℓ → ℕ),
        (∃ T : SuperYoungTableau k ℓ lam, tCount T = a ∧ uCount T = b) ↔
          SatisfiesHookInequalities k ℓ lam a b := by
  intro h
  have hiff :=
    h 2 2 diagTwoTwo (by decide) (by decide) isHookPartition_diagTwoTwo ![2, 0] ![2, 0]
  exact satisfiesHook_not_joint_twoTwo.2.2.1 (hiff.mpr satisfiesHook_not_joint_twoTwo.1)

/-- **Literal universal negation of `thm:support-hook` (`SuperSchur.tex:303–315`)** under all
standing paper hypotheses (`0 < k`, `0 < ℓ`, `lam.IsHookPartition k ℓ`). -/
theorem not_thmSupportHook_literal :
    ¬ ∀ (k ℓ : ℕ) (lam : YoungDiagram),
      0 < k → 0 < ℓ → lam.IsHookPartition k ℓ →
      ((superSchurPoly k ℓ ℤ lam).support : Set (Fin k ⊕ Fin ℓ →₀ ℕ)) =
        {u | SatisfiesHookInequalities k ℓ lam
          (fun i ↦ u (Sum.inl i)) (fun j ↦ u (Sum.inr j))} := by
  intro h
  have heq := h 2 2 diagTwoTwo (by decide) (by decide) isHookPartition_diagTwoTwo
  let u : Fin 2 ⊕ Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (Sum.elim ![2, 0] ![2, 0])
  have hu_rhs : u ∈ {u : Fin 2 ⊕ Fin 2 →₀ ℕ | SatisfiesHookInequalities 2 2 diagTwoTwo
      (fun i ↦ u (Sum.inl i)) (fun j ↦ u (Sum.inr j))} := by
    simpa [u] using satisfiesHook_not_joint_twoTwo.1
  have hu_supp : u ∈ (superSchurPoly 2 2 ℤ diagTwoTwo).support := by
    change u ∈ ((superSchurPoly 2 2 ℤ diagTwoTwo).support : Set (Fin 2 ⊕ Fin 2 →₀ ℕ))
    rw [heq]
    exact hu_rhs
  exact satisfiesHook_not_joint_twoTwo.2.2.2 hu_supp

/-- **Literal universal negation of `cor:support-schur` (`SuperSchur.tex:342–355`)** under all
standing paper hypotheses (`0 < k`, `lam.colLen 0 ≤ k`). -/
theorem not_corSupportSchur_literal :
    ¬ ∀ (k : ℕ) (lam : YoungDiagram),
      0 < k → lam.colLen 0 ≤ k →
      ((TauCeti.diagramSchurPoly k ℤ lam).support : Set (Fin k →₀ ℕ)) =
        {d : Fin k →₀ ℕ |
          (∀ r : Fin k, ∑ i ∈ Finset.univ.filter (· ≤ r), d i ≤
            ∑ i ∈ Finset.range (r.1 + 1), lam.rowLen i) ∧
          (∑ i : Fin k, d i = lam.card)} := by
  intro h
  obtain ⟨hcol, hpre, hsum, hnot⟩ := radoCounter_satisfies_initial_not_mem_support
  have heq := h 2 diagOneOne (by decide) hcol
  let d : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![0, 2]
  have hd_supp : d ∈ (TauCeti.diagramSchurPoly 2 ℤ diagOneOne).support := by
    change d ∈ ((TauCeti.diagramSchurPoly 2 ℤ diagOneOne).support : Set (Fin 2 →₀ ℕ))
    rw [heq]
    exact ⟨hpre, hsum⟩
  exact hnot hd_supp

/-- **Literal universal negation of `thm:HK` (`SuperSchur.tex:415–423`)** for nonempty integer
matrices `M : Matrix (Fin p) (Fin q) ℤ` (`0 < p`, `0 < q`). -/
theorem not_thmHK_literal :
    ¬ ∀ (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℤ),
      0 < p → 0 < q →
      (M.IsTotallyUnimodular ↔
        ∀ b : Fin p → ℤ,
          integerHull ((M.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))) =
            (M.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))) := by
  intro h
  have hiff := h 1 2 hkCounterMatrix (by decide) (by decide)
  exact not_isTotallyUnimodular_hkCounterMatrix
    (hiff.mpr integerHull_halfspacePolyhedron_hkCounterMatrix_eq)

/-- **Literal universal negation of `\eqref{eq:snp_schur}` (`SuperSchur.tex:97–108`)** under all
standing paper hypotheses (`0 < k`, `mu.colLen 0 ≤ k`). -/
theorem not_eqSnpSchur_literal :
    ¬ ∀ (k : ℕ) (mu : YoungDiagram),
      0 < k → mu.colLen 0 ≤ k →
      (TauCeti.diagramSchurPoly k ℤ mu).newtonPolytope = paperPermutahedron k mu ∧
        paperPermutahedron k mu ∩ intPoints (Fin k) =
          (TauCeti.diagramSchurPoly k ℤ mu).exponentSupport := by
  intro h
  obtain ⟨hcol, _, _, _, hne_newt, _⟩ := paperPermutahedron_ne_newtonPolytope_diagOneOne
  exact hne_newt (h 2 diagOneOne (by decide) hcol).1.symm

/-- Non-vacuity witness inhabiting all standing hypotheses (`0 < k`, `0 < ℓ`,
`lam.IsHookPartition k ℓ`) together with a genuine `(k, ℓ)`-semistandard tableau. -/
theorem exists_hookPartition_and_tableau_witness :
    ∃ (k ℓ : ℕ) (lam : YoungDiagram),
      0 < k ∧ 0 < ℓ ∧ lam.IsHookPartition k ℓ ∧ Nonempty (SuperYoungTableau k ℓ lam) :=
  ⟨3, 2, diagThreeThreeOne, by decide, by decide, isHookPartition_diagThreeThreeOne,
    ⟨exampleTableauOne⟩⟩

end Papers.arxiv_2507_22528
