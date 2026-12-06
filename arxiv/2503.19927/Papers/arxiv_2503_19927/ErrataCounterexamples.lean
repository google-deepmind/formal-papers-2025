module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contreras-Aso, Regino Criado,
   Miguel Romance, "Fully personalized PageRank and algebraic methods to distribute a random
   walker", arXiv:2503.19927 (v1), https://arxiv.org/abs/2503.19927v1, DOI:
   https://doi.org/10.1007/s40314-025-03336-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19927.NodeDependentControl
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.ExpanderMixing

/-!
# Counterexamples to Section 4.3 Statements in `arXiv:2503.19927v1`

Explicit finite-digraph counterexamples on genuine strongly connected digraphs (`Fin 2` and
unweighted loopless `Fin 3`) with positive edge weightings, row-normalized transition matrices, and
node-dependent damping factors `α i ∈ (0, 1)`, demonstrating four algebraic discrepancies in Section
4.3 of `content_PRcontrol.tex`
over canonical shared carriers (`TopologicalSpace.stdSimplexInterior`, `IsPreorder`, `Std.Total`,
`Order.RepresentsTotalPreorder`):

1. `Papers.arxiv_2503_19927.counterexample_ndr_normalization_factor`: in
   Eq. (18)–(19) (`content_PRcontrol.tex:523-529`), `wᵀ (I - A P)⁻¹ e` need not equal
   `wᵀ (I - A)⁻¹ e = ∑ i, w i / (1 - α i)` for non-constant `α`, so dividing by
   `∑ i, w i / (1 - α i)` fails to unit-normalize `π_NPR`.
2. `Papers.arxiv_2503_19927.counterexample_ndr_localization_interval`: in Lemma 10
   (`content_PRcontrol.tex:577-584`) and Theorem 11 (`content_PRcontrol.tex:615-620`), using the
   scalar multiple `[wᵀ (I - A)⁻¹ e]⁻¹ (I - A P)⁻¹` in place of the row-normalized resolvent
   `nprFundMatrix P α` yields an interval containing values outside `nprLocalization P α 0`.
3. `Papers.arxiv_2503_19927.counterexample_ndr_complete_control_necessity`: in Theorem 12
   (`content_PRcontrol.tex:670-686`), `(max_i α i) * (π₀ ᵥ* P) j < π₀ j` is sufficient
   (`exists_posSimplex_ndrPageRankVec_of_sup_lt`) but not necessary for realizing `π₀`.
4. `Papers.arxiv_2503_19927.counterexample_ndr_ranking_control_necessity`: in Theorem 13
   (`content_PRcontrol.tex:700-717`), on the unweighted loopless strongly connected 3-node star
   digraph `threeNodeStarDigraph` (`0 ↔ 1`, `0 ↔ 2`), `(max_k α k) * max_j ∑ i, P i j < 1` is
   sufficient (`npr_rankingControl_of_sup_mul_colSum_lt`) but not necessary for realizing every
   total preorder and every strict linear order.
-/

namespace Papers.arxiv_2503_19927

open Matrix Finset TopologicalSpace Order

public section

section Section43Counterexamples

private lemma adjMatrix_isPositiveWeighting {V : Type*} (D : Digraph V) :
    IsPositiveWeighting D (D.adjMatrix ℝ) :=
  isPositiveWeighting_iff.mpr
    ⟨fun _ _ hij ↦ by rw [Digraph.adjMatrix_apply_of_adj hij]; exact zero_lt_one,
     fun _ _ hnot ↦ Digraph.adjMatrix_apply_of_not_adj hnot⟩

private lemma two_simplex_mem {w : Fin 2 → ℝ} (hw0 : 0 < w 0) (hw1 : 0 < w 1)
    (hsum : w 0 + w 1 = 1) : w ∈ stdSimplexInterior (Fin 2) := by
  refine mem_stdSimplexInterior_iff.mpr ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact hw0
    · exact hw1
  · rw [Fin.sum_univ_two]
    exact hsum

/-- The directed 2-cycle `C_2` on `Fin 2`. -/
@[expose] def cycleTwoDigraph : Digraph (Fin 2) where
  Adj i j := j ≠ i

/-- Decidability of adjacency in `cycleTwoDigraph`. -/
instance instDecidableRelCycleTwoDigraph : DecidableRel cycleTwoDigraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (j ≠ i))

/-- `cycleTwoDigraph` is strongly connected. -/
theorem cycleTwoDigraph_isStronglyConnected : cycleTwoDigraph.IsStronglyConnected := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (by simp [cycleTwoDigraph])
  · exact Relation.ReflTransGen.single (by simp [cycleTwoDigraph])
  · exact Relation.ReflTransGen.refl

/-- `cycleTwoDigraph` has no dangling nodes. -/
theorem cycleTwoDigraph_hasNoDanglingNodes : HasNoDanglingNodes cycleTwoDigraph :=
  HasNoDanglingNodes.of_isStronglyConnected cycleTwoDigraph_isStronglyConnected

/-- `cycleTwoDigraph.adjMatrix ℝ` is a positive edge weighting on `cycleTwoDigraph`. -/
theorem cycleTwo_adjMatrix_isPositiveWeighting :
    IsPositiveWeighting cycleTwoDigraph (cycleTwoDigraph.adjMatrix ℝ) :=
  adjMatrix_isPositiveWeighting cycleTwoDigraph

/-- Transition matrix of `cycleTwoDigraph`, swapping nodes `0` and `1`. -/
noncomputable def cycleTwoTransition : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j ≠ i then 1 else 0

/-- Definitional expansion of `cycleTwoTransition`. -/
theorem cycleTwoTransition_def :
    cycleTwoTransition = Matrix.of fun i j : Fin 2 ↦ if j ≠ i then (1 : ℝ) else 0 := by
  simp [cycleTwoTransition]

/-- Entry formula for `cycleTwoTransition`. -/
@[simp] theorem cycleTwoTransition_apply (i j : Fin 2) :
    cycleTwoTransition i j = if j ≠ i then 1 else 0 := by
  simp [cycleTwoTransition]

/-- `cycleTwoTransition` equals `rowNormMatrix (cycleTwoDigraph.adjMatrix ℝ)`. -/
theorem cycleTwoTransition_eq_rowNorm :
    cycleTwoTransition = rowNormMatrix (cycleTwoDigraph.adjMatrix ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rowNormMatrix_apply, Digraph.adjMatrix_apply, cycleTwoDigraph, Fin.sum_univ_two]

/-- `cycleTwoTransition` is row-stochastic. -/
theorem cycleTwoTransition_mem_rowStochastic :
    cycleTwoTransition ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  rw [cycleTwoTransition_eq_rowNorm]
  exact cycleTwo_adjMatrix_isPositiveWeighting.rowNormMatrix_mem_rowStochastic_of_hasNoDanglingNodes
    cycleTwoDigraph_hasNoDanglingNodes

private lemma inv_one_sub_diag_cycleTwo (a b : ℝ) (hab : 1 - a * b ≠ 0) :
    (1 - Matrix.diagonal (![a, b] : Fin 2 → ℝ) * cycleTwoTransition)⁻¹ =
      Matrix.of fun i j : Fin 2 ↦
        (1 - a * b)⁻¹ * if i = j then 1 else if i = 0 then a else b := by
  let M_inv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ (1 - a * b)⁻¹ * if i = j then 1 else if i = 0 then a else b
  let Y : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      (if i = j then 1 else 0) - (![a, b] : Fin 2 → ℝ) i * cycleTwoTransition i j
  have hY_eq : 1 - Matrix.diagonal (![a, b] : Fin 2 → ℝ) * cycleTwoTransition = Y := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Y, Matrix.of_apply]
  rw [hY_eq]
  have hab' : 1 - b * a ≠ 0 := by rwa [mul_comm]
  have hmul : Y * M_inv = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [Y, M_inv, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hab, hab'] <;>
      ring
  exact Matrix.inv_eq_right_inv hmul

/-- `cycleTwoDigraph` is loopless. -/
theorem cycleTwoDigraph_loopless : ∀ i, ¬ cycleTwoDigraph.Adj i i := fun _ h ↦ h rfl

private lemma cycleTwo_standing_proof :
    cycleTwoDigraph.IsStronglyConnected ∧ (∀ i, ¬ cycleTwoDigraph.Adj i i) ∧
      HasNoDanglingNodes cycleTwoDigraph ∧
      IsPositiveWeighting cycleTwoDigraph (cycleTwoDigraph.adjMatrix ℝ) ∧
      cycleTwoTransition ∈ Matrix.rowStochastic ℝ (Fin 2) :=
  ⟨cycleTwoDigraph_isStronglyConnected, cycleTwoDigraph_loopless,
    cycleTwoDigraph_hasNoDanglingNodes, cycleTwo_adjMatrix_isPositiveWeighting,
    cycleTwoTransition_mem_rowStochastic⟩

/-- **Counterexample 1 (Eq. (18)–(19), `content_PRcontrol.tex:523-529`)**: on the
unweighted loopless strongly connected 2-cycle `cycleTwoDigraph` with row-normalized transition
matrix `P = rowNormMatrix (cycleTwoDigraph.adjMatrix ℝ)`, `α = (1/2, 1/4)`, and `w = (1/2, 1/2)`,
the paper's formula `γ_paper = ∑ i, w i / (1 - α i) = 5/3` differs from the true normalizing factor
`ndrNormFactor P α w = 11/7`, so scaling `wᵀ (I - A P)⁻¹` by `γ_paper⁻¹` fails unit
normalization. -/
theorem counterexample_ndr_normalization_factor :
    let P : Matrix (Fin 2) (Fin 2) ℝ := rowNormMatrix (cycleTwoDigraph.adjMatrix ℝ)
    let α : Fin 2 → ℝ := ![1 / 2, 1 / 4]
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let γ_paper : ℝ := ∑ i : Fin 2, w i / (1 - α i)
    cycleTwoDigraph.IsStronglyConnected ∧ (∀ i, ¬ cycleTwoDigraph.Adj i i) ∧
      HasNoDanglingNodes cycleTwoDigraph ∧
      IsPositiveWeighting cycleTwoDigraph (cycleTwoDigraph.adjMatrix ℝ) ∧
      P ∈ Matrix.rowStochastic ℝ (Fin 2) ∧ (∀ i, 0 < α i ∧ α i < 1) ∧
      w ∈ stdSimplexInterior (Fin 2) ∧ γ_paper = 5 / 3 ∧
      ndrNormFactor P α w = 11 / 7 ∧ γ_paper ≠ ndrNormFactor P α w ∧
      ∑ j : Fin 2, (γ_paper⁻¹ • unnormNdrPageRankVec P α w) j = 33 / 35 ∧
      ∑ j : Fin 2, (γ_paper⁻¹ • unnormNdrPageRankVec P α w) j ≠ 1 := by
  intro P α w γ_paper
  obtain ⟨hD, hloop, hdang, hW, hP⟩ := cycleTwo_standing_proof
  have hP_eq : P = cycleTwoTransition := cycleTwoTransition_eq_rowNorm.symm
  have hα : ∀ i, 0 < α i ∧ α i < 1 := fun i ↦ by fin_cases i <;> norm_num [α]
  have hw : w ∈ stdSimplexInterior (Fin 2) :=
    two_simplex_mem (by norm_num [w]) (by norm_num [w]) (by norm_num [w])
  have hγp : γ_paper = 5 / 3 := by
    simp [γ_paper, w, α, Fin.sum_univ_two]; norm_num
  have hinv := inv_one_sub_diag_cycleTwo (1 / 2) (1 / 4) (by norm_num)
  have hu0 : unnormNdrPageRankVec cycleTwoTransition α w 0 = 5 / 7 := by
    rw [unnormNdrPageRankVec_apply, Fin.sum_univ_two]
    change w 0 * (1 - Matrix.diagonal (![1 / 2, 1 / 4] : Fin 2 → ℝ) * cycleTwoTransition)⁻¹ 0 0 +
      w 1 * (1 - Matrix.diagonal (![1 / 2, 1 / 4] : Fin 2 → ℝ) * cycleTwoTransition)⁻¹ 1 0 = 5 / 7
    rw [hinv]
    simp [w]; norm_num
  have hu1 : unnormNdrPageRankVec cycleTwoTransition α w 1 = 6 / 7 := by
    rw [unnormNdrPageRankVec_apply, Fin.sum_univ_two]
    change w 0 * (1 - Matrix.diagonal (![1 / 2, 1 / 4] : Fin 2 → ℝ) * cycleTwoTransition)⁻¹ 0 1 +
      w 1 * (1 - Matrix.diagonal (![1 / 2, 1 / 4] : Fin 2 → ℝ) * cycleTwoTransition)⁻¹ 1 1 = 6 / 7
    rw [hinv]
    simp [w]; norm_num
  have hγ_true : ndrNormFactor cycleTwoTransition α w = 11 / 7 := by
    rw [ndrNormFactor_def, Fin.sum_univ_two, hu0, hu1]
    norm_num
  rw [hP_eq]
  refine ⟨hD, hloop, hdang, hW, hP, hα, hw, hγp, hγ_true, ?_, ?_, ?_⟩
  · rw [hγp, hγ_true]; norm_num
  · simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, hu0, hu1, hγp]; norm_num
  · simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, hu0, hu1, hγp]; norm_num

/-- **Counterexample 2 (Lemma 10 and Theorem 11, `content_PRcontrol.tex:577-620`)**: on the
unweighted loopless strongly connected 2-cycle `cycleTwoDigraph` with row-normalized transition
matrix `P = rowNormMatrix (cycleTwoDigraph.adjMatrix ℝ)`, `α = (1/2, 1/4)`, and `w = (1/2, 1/2)`,
the scalar-rescaled matrix `X_paper = (∑ i, w i / (1 - α i))⁻¹ • (I - A P)⁻¹` gives
`(X_paper 1 0, X_paper 0 0) = (6/35, 24/35)`, which contains
`13/70 ∉ nprLocalization P α 0 = Set.Ioo (1/5) (2/3)`. -/
theorem counterexample_ndr_localization_interval :
    let P : Matrix (Fin 2) (Fin 2) ℝ := rowNormMatrix (cycleTwoDigraph.adjMatrix ℝ)
    let α : Fin 2 → ℝ := ![1 / 2, 1 / 4]
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let X_paper : Matrix (Fin 2) (Fin 2) ℝ :=
      (∑ i : Fin 2, w i / (1 - α i))⁻¹ • (1 - Matrix.diagonal α * P)⁻¹
    cycleTwoDigraph.IsStronglyConnected ∧ (∀ i, ¬ cycleTwoDigraph.Adj i i) ∧
      HasNoDanglingNodes cycleTwoDigraph ∧
      IsPositiveWeighting cycleTwoDigraph (cycleTwoDigraph.adjMatrix ℝ) ∧
      P ∈ Matrix.rowStochastic ℝ (Fin 2) ∧ (∀ i, 0 < α i ∧ α i < 1) ∧
      w ∈ stdSimplexInterior (Fin 2) ∧ X_paper 1 0 = 6 / 35 ∧ X_paper 0 0 = 24 / 35 ∧
      (13 / 70 : ℝ) ∈ Set.Ioo (X_paper 1 0) (X_paper 0 0) ∧
      (13 / 70 : ℝ) ∉ nprLocalization P α 0 ∧
      Set.Ioo (X_paper 1 0) (X_paper 0 0) ≠ nprLocalization P α 0 := by
  intro P α w X_paper
  obtain ⟨hD, hloop, hdang, hW, hP⟩ := cycleTwo_standing_proof
  have hP_eq : P = cycleTwoTransition := cycleTwoTransition_eq_rowNorm.symm
  have hα : ∀ i, 0 < α i ∧ α i < 1 := fun i ↦ by fin_cases i <;> norm_num [α]
  have hw : w ∈ stdSimplexInterior (Fin 2) :=
    two_simplex_mem (by norm_num [w]) (by norm_num [w]) (by norm_num [w])
  have hinv := inv_one_sub_diag_cycleTwo (1 / 2) (1 / 4) (by norm_num)
  have hsum_w : ∑ i : Fin 2, w i / (1 - α i) = 5 / 3 := by
    simp [w, α, Fin.sum_univ_two]; norm_num
  have hX10 :
      ((∑ i : Fin 2, w i / (1 - α i))⁻¹ • (1 - Matrix.diagonal α * cycleTwoTransition)⁻¹) 1 0 =
        6 / 35 := by
    change (∑ i : Fin 2, w i / (1 - α i))⁻¹ *
      (1 - Matrix.diagonal (![1 / 2, 1 / 4] : Fin 2 → ℝ) * cycleTwoTransition)⁻¹ 1 0 = 6 / 35
    rw [hsum_w, hinv]
    simp; norm_num
  have hX00 :
      ((∑ i : Fin 2, w i / (1 - α i))⁻¹ • (1 - Matrix.diagonal α * cycleTwoTransition)⁻¹) 0 0 =
        24 / 35 := by
    change (∑ i : Fin 2, w i / (1 - α i))⁻¹ *
      (1 - Matrix.diagonal (![1 / 2, 1 / 4] : Fin 2 → ℝ) * cycleTwoTransition)⁻¹ 0 0 = 24 / 35
    rw [hsum_w, hinv]
    simp; norm_num
  have hloc := nprLocalization_eq_Ioo cycleTwoTransition_mem_rowStochastic (α_vec := α)
    (fun i ↦ (hα i).1) (fun i ↦ (hα i).2) 0
  have hf00 : nprFundMatrix cycleTwoTransition α 0 0 = 2 / 3 := by
    rw [nprFundMatrix_apply, Fin.sum_univ_two]
    change (1 - Matrix.diagonal (![1 / 2, 1 / 4] : Fin 2 → ℝ) * cycleTwoTransition)⁻¹ 0 0 /
      ((1 - Matrix.diagonal (![1 / 2, 1 / 4] : Fin 2 → ℝ) * cycleTwoTransition)⁻¹ 0 0 +
        (1 - Matrix.diagonal (![1 / 2, 1 / 4] : Fin 2 → ℝ) * cycleTwoTransition)⁻¹ 0 1) = 2 / 3
    rw [hinv]
    simp; norm_num
  have hf10 : nprFundMatrix cycleTwoTransition α 1 0 = 1 / 5 := by
    rw [nprFundMatrix_apply, Fin.sum_univ_two]
    change (1 - Matrix.diagonal (![1 / 2, 1 / 4] : Fin 2 → ℝ) * cycleTwoTransition)⁻¹ 1 0 /
      ((1 - Matrix.diagonal (![1 / 2, 1 / 4] : Fin 2 → ℝ) * cycleTwoTransition)⁻¹ 1 0 +
        (1 - Matrix.diagonal (![1 / 2, 1 / 4] : Fin 2 → ℝ) * cycleTwoTransition)⁻¹ 1 1) = 1 / 5
    rw [hinv]
    simp; norm_num
  have hinf :
      (Finset.univ.inf' Finset.univ_nonempty fun j ↦ nprFundMatrix cycleTwoTransition α j 0) =
        1 / 5 := by
    refine le_antisymm
      ((Finset.inf'_le (fun j ↦ nprFundMatrix cycleTwoTransition α j 0)
        (Finset.mem_univ (1 : Fin 2))).trans_eq hf10)
      (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_)
    fin_cases j
    · simp only [Fin.zero_eta, hf00]; norm_num
    · simp only [Fin.mk_one, hf10, le_rfl]
  have hx_in : (13 / 70 : ℝ) ∈ Set.Ioo (6 / 35) (24 / 35) := by
    rw [Set.mem_Ioo]; norm_num
  have hx_not : (13 / 70 : ℝ) ∉ nprLocalization cycleTwoTransition α 0 := by
    rw [hloc, hinf, hf00, Set.mem_Ioo]
    norm_num
  dsimp only [X_paper]
  rw [hP_eq]
  refine ⟨hD, hloop, hdang, hW, hP, hα, hw, hX10, hX00, ?_, hx_not, ?_⟩
  · rwa [hX10, hX00]
  · intro heq
    rw [hX10, hX00] at heq
    exact hx_not (heq ▸ hx_in)

/-- **Counterexample 3 (Theorem 12, `content_PRcontrol.tex:670-686`)**: on the unweighted loopless
strongly connected 2-cycle `cycleTwoDigraph` with row-normalized transition matrix
`P = rowNormMatrix (cycleTwoDigraph.adjMatrix ℝ)`, `α = (3/4, 1/4)`, and target
`π₀ = (2/5, 3/5) ∈ stdSimplexInterior (Fin 2)`, `π₀` is realized by a positive personalization
vector `w ∈ stdSimplexInterior (Fin 2)` under `ndrPageRankVec`, even though
`(max_i α i) * (π₀ ᵥ* P) 0 < π₀ 0` fails (`9/20 > 2/5`), refuting the literal `iff` in
Theorem 12 (`content_PRcontrol.tex:670-672`). -/
theorem counterexample_ndr_complete_control_necessity :
    let P : Matrix (Fin 2) (Fin 2) ℝ := rowNormMatrix (cycleTwoDigraph.adjMatrix ℝ)
    let α : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let π₀ : Fin 2 → ℝ := ![2 / 5, 3 / 5]
    cycleTwoDigraph.IsStronglyConnected ∧ (∀ i, ¬ cycleTwoDigraph.Adj i i) ∧
      HasNoDanglingNodes cycleTwoDigraph ∧
      IsPositiveWeighting cycleTwoDigraph (cycleTwoDigraph.adjMatrix ℝ) ∧
      P ∈ Matrix.rowStochastic ℝ (Fin 2) ∧ (∀ i, 0 < α i ∧ α i < 1) ∧
      π₀ ∈ stdSimplexInterior (Fin 2) ∧
      (∃ w ∈ stdSimplexInterior (Fin 2), ndrPageRankVec P α w = π₀) ∧
      ¬ ((Finset.univ.sup' Finset.univ_nonempty α) * (π₀ ᵥ* P) 0 < π₀ 0) ∧
      ¬ (∀ j : Fin 2, (Finset.univ.sup' Finset.univ_nonempty α) * (π₀ ᵥ* P) j < π₀ j) ∧
      ¬ ((∃ w ∈ stdSimplexInterior (Fin 2), ndrPageRankVec P α w = π₀) ↔
        ∀ j : Fin 2, (Finset.univ.sup' Finset.univ_nonempty α) * (π₀ ᵥ* P) j < π₀ j) := by
  intro P α π₀
  obtain ⟨hD, hloop, hdang, hW, hP⟩ := cycleTwo_standing_proof
  have hP_eq : P = cycleTwoTransition := cycleTwoTransition_eq_rowNorm.symm
  have hπ₀ : π₀ ∈ stdSimplexInterior (Fin 2) :=
    two_simplex_mem (by norm_num [π₀]) (by norm_num [π₀]) (by norm_num [π₀])
  have hα : ∀ i, 0 < α i ∧ α i < 1 := fun i ↦ by fin_cases i <;> norm_num [α]
  have hex : ∃ w ∈ stdSimplexInterior (Fin 2), ndrPageRankVec cycleTwoTransition α w = π₀ := by
    refine (exists_posSimplex_ndrPageRankVec_iff cycleTwoTransition_mem_rowStochastic
      (fun i ↦ (hα i).1) (fun i ↦ (hα i).2) hπ₀).mpr fun j ↦ ?_
    fin_cases j <;> simp [π₀, α, Fin.sum_univ_two] <;> norm_num
  have hsup : Finset.univ.sup' Finset.univ_nonempty α = 3 / 4 := by
    refine le_antisymm
      (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by fin_cases i <;> simp [α]; norm_num)
      ((Finset.le_sup' α (Finset.mem_univ (0 : Fin 2))).trans_eq' (by simp [α]))
  have hnot0 : ¬ ((Finset.univ.sup' Finset.univ_nonempty α) *
      (π₀ ᵥ* cycleTwoTransition) 0 < π₀ 0) := by
    rw [hsup]
    simp [π₀, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    norm_num
  have hnotall : ¬ (∀ j : Fin 2,
      (Finset.univ.sup' Finset.univ_nonempty α) * (π₀ ᵥ* cycleTwoTransition) j < π₀ j) :=
    fun h ↦ hnot0 (h 0)
  rw [hP_eq]
  exact ⟨hD, hloop, hdang, hW, hP, hα, hπ₀, hex, hnot0, hnotall,
    fun hiff ↦ hnotall (hiff.mp hex)⟩

/-- The unweighted loopless 3-node bidirected star digraph on `Fin 3` with edges `0 ↔ 1` and
`0 ↔ 2`. -/
@[expose] def threeNodeStarDigraph : Digraph (Fin 3) where
  Adj i j := (i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0)

/-- Decidability of adjacency in `threeNodeStarDigraph`. -/
instance instDecidableRelThreeNodeStarDigraph : DecidableRel threeNodeStarDigraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable ((i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0)))

/-- `threeNodeStarDigraph` is strongly connected. -/
theorem threeNodeStarDigraph_isStronglyConnected : threeNodeStarDigraph.IsStronglyConnected := by
  intro i j
  have hi0 : Relation.ReflTransGen threeNodeStarDigraph.Adj i 0 := by
    fin_cases i
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (Or.inr ⟨by decide, rfl⟩)
    · exact Relation.ReflTransGen.single (Or.inr ⟨by decide, rfl⟩)
  have h0j : Relation.ReflTransGen threeNodeStarDigraph.Adj 0 j := by
    fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (Or.inl ⟨rfl, by decide⟩)
    · exact Relation.ReflTransGen.single (Or.inl ⟨rfl, by decide⟩)
  exact hi0.trans h0j

/-- `threeNodeStarDigraph` is loopless. -/
theorem threeNodeStarDigraph_loopless : ∀ i, ¬ threeNodeStarDigraph.Adj i i := by
  intro i h
  rcases h with ⟨h0, hne⟩ | ⟨hne, h0⟩ <;> exact hne h0

/-- **Counterexample 4 (Theorem 13, `content_PRcontrol.tex:700-717`)**: on the unweighted
loopless strongly connected 3-node digraph `threeNodeStarDigraph` (`0 ↔ 1`, `0 ↔ 2`) with
row-normalized transition matrix `P = rowNormMatrix (threeNodeStarDigraph.adjMatrix ℝ)` and
damping factors `α = (3/4, 1/4, 1/4)`, every total preorder and every strict ranking on `Fin 3` is
achievable under `ndrPageRankVec P α`, even though
`(max_k α k)⁻¹ = 4/3 < 2 = max_j (∑ i, P i j)`, refuting the literal `iff` in
Theorem 13 (`content_PRcontrol.tex:700-705`). -/
theorem counterexample_ndr_ranking_control_necessity :
    let P : Matrix (Fin 3) (Fin 3) ℝ := rowNormMatrix (threeNodeStarDigraph.adjMatrix ℝ)
    let α : Fin 3 → ℝ := ![3 / 4, 1 / 4, 1 / 4]
    threeNodeStarDigraph.IsStronglyConnected ∧
      (∀ i, ¬ threeNodeStarDigraph.Adj i i) ∧
      HasNoDanglingNodes threeNodeStarDigraph ∧
      IsPositiveWeighting threeNodeStarDigraph (threeNodeStarDigraph.adjMatrix ℝ) ∧
      P ∈ Matrix.rowStochastic ℝ (Fin 3) ∧
      (∀ i, 0 < α i ∧ α i < 1) ∧
      (∀ r : Fin 3 → Fin 3 → Prop, IsPreorder (Fin 3) r → Std.Total r →
        ∃ w ∈ stdSimplexInterior (Fin 3), RepresentsTotalPreorder r (ndrPageRankVec P α w)) ∧
      (∀ σ : Fin 3 ≃ Fin (Fintype.card (Fin 3)),
        ∃ w ∈ stdSimplexInterior (Fin 3), RealizesStrictOrder σ (ndrPageRankVec P α w)) ∧
      ¬ ((Finset.univ.sup' Finset.univ_nonempty α) * ∑ i : Fin 3, P i 0 < 1) ∧
      ¬ ((Finset.univ.sup' Finset.univ_nonempty fun j : Fin 3 ↦ ∑ i : Fin 3, P i j) <
        (Finset.univ.sup' Finset.univ_nonempty α)⁻¹) ∧
      ¬ ((∀ σ : Fin 3 ≃ Fin (Fintype.card (Fin 3)),
        ∃ w ∈ stdSimplexInterior (Fin 3), RealizesStrictOrder σ (ndrPageRankVec P α w)) ↔
        (Finset.univ.sup' Finset.univ_nonempty fun j : Fin 3 ↦ ∑ i : Fin 3, P i j) <
          (Finset.univ.sup' Finset.univ_nonempty α)⁻¹) := by
  intro P α
  have hD : threeNodeStarDigraph.IsStronglyConnected := threeNodeStarDigraph_isStronglyConnected
  have hloop : ∀ i, ¬ threeNodeStarDigraph.Adj i i := threeNodeStarDigraph_loopless
  have hdang : HasNoDanglingNodes threeNodeStarDigraph :=
    HasNoDanglingNodes.of_isStronglyConnected hD
  have hW : IsPositiveWeighting threeNodeStarDigraph (threeNodeStarDigraph.adjMatrix ℝ) :=
    adjMatrix_isPositiveWeighting threeNodeStarDigraph
  have hP : P ∈ Matrix.rowStochastic ℝ (Fin 3) :=
    hW.rowNormMatrix_mem_rowStochastic_of_hasNoDanglingNodes hdang
  have hα : ∀ i, 0 < α i ∧ α i < 1 := fun i ↦ by fin_cases i <;> norm_num [α]
  have hP_entry : ∀ i j : Fin 3,
      P i j = if i = 0 then (if j = 0 then 0 else 1 / 2) else if j = 0 then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [P, rowNormMatrix_apply, Digraph.adjMatrix_apply, threeNodeStarDigraph,
        Fin.sum_univ_three] <;>
      norm_num
  have hcol : ∀ j : Fin 3, ∑ i : Fin 3, α i * P i j < 1 := fun j ↦ by
    fin_cases j <;> simp [α, hP_entry, Fin.sum_univ_three] <;> norm_num
  have hsup : Finset.univ.sup' Finset.univ_nonempty α = 3 / 4 := by
    refine le_antisymm
      (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by fin_cases i <;> simp [α] <;> norm_num)
      ((Finset.le_sup' α (Finset.mem_univ (0 : Fin 3))).trans_eq' (by simp [α]))
  have hcol0 : ∑ i : Fin 3, P i 0 = 2 := by
    simp [hP_entry, Fin.sum_univ_three]; norm_num
  have hcolsup :
      (Finset.univ.sup' Finset.univ_nonempty fun j : Fin 3 ↦ ∑ i : Fin 3, P i j) = 2 := by
    refine le_antisymm
      (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ by
        fin_cases j <;> simp [hP_entry, Fin.sum_univ_three] <;> norm_num)
      ((Finset.le_sup' (fun j : Fin 3 ↦ ∑ i : Fin 3, P i j)
        (Finset.mem_univ (0 : Fin 3))).trans_eq' hcol0)
  have hpre : ∀ r : Fin 3 → Fin 3 → Prop, IsPreorder (Fin 3) r → Std.Total r →
      ∃ w ∈ stdSimplexInterior (Fin 3), RepresentsTotalPreorder r (ndrPageRankVec P α w) :=
    (npr_preorder_rankingControl_iff hP (fun i ↦ (hα i).1) (fun i ↦ (hα i).2)).mpr hcol
  have hstrict : ∀ σ : Fin 3 ≃ Fin (Fintype.card (Fin 3)),
      ∃ w ∈ stdSimplexInterior (Fin 3), RealizesStrictOrder σ (ndrPageRankVec P α w) :=
    (npr_strictOrder_rankingControl_iff hP (fun i ↦ (hα i).1) (fun i ↦ (hα i).2)).mpr hcol
  have hnot_prod : ¬ ((Finset.univ.sup' Finset.univ_nonempty α) * ∑ i : Fin 3, P i 0 < 1) := by
    rw [hsup, hcol0]; norm_num
  have hnot_sup : ¬ ((Finset.univ.sup' Finset.univ_nonempty fun j : Fin 3 ↦ ∑ i : Fin 3, P i j) <
      (Finset.univ.sup' Finset.univ_nonempty α)⁻¹) := by
    rw [hcolsup, hsup]; norm_num
  exact ⟨hD, hloop, hdang, hW, hP, hα, hpre, hstrict, hnot_prod, hnot_sup,
    fun hiff ↦ hnot_sup (hiff.mp hstrict)⟩

end Section43Counterexamples

end

end Papers.arxiv_2503_19927
