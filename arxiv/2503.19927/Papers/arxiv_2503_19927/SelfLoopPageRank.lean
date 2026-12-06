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

public import Papers.arxiv_2503_19927.PerronFrobenius
public import PaperLib.LinearAlgebra.Matrix.Substochastic
import Papers.arxiv_2503_19927.LaxSimpleEigenvalue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit

/-!
# Self-Loop Tuning for Classical and Matrix-Personalized PageRank

Formalization of Section 3.2 (self-loop PageRank increase and its matrix-personalization
extension) of `arXiv:2503.19927v1`, using `TopologicalSpace.stdSimplexSet` and
`TopologicalSpace.stdSimplexInterior`.

## Main declarations

- `Papers.arxiv_2503_19927.selfLoopWeightMatrix`, `_def`, `_apply`: edge weight matrix with a
  self-loop of weight `w` at `v₀` on top of unit edge weights.
- `Papers.arxiv_2503_19927.selfLoopTransitionMatrix`, `_def`, `_apply`: row-normalized
  transition matrix of `selfLoopWeightMatrix D v₀ w`.
- `Papers.arxiv_2503_19927.selfLoopInvParamMatrix`, `_def`, `_apply`: smooth reparametrization
  `t ↦ selfLoopTransitionMatrix D v₀ t⁻¹` extended across `t = 0`.
- `Papers.arxiv_2503_19927.selfLoop_transition_tendsto_eigenvector`: convergence of the
  stationary vector of `selfLoopTransitionMatrix D v₀ w` to `Pi.single v₀ 1` as `w → ∞`, via
  `lax_differentiable_simple_eigenvector`.
- `Papers.arxiv_2503_19927.existsUnique_stationary_selfLoop_googleMatrix`: unique positive
  stationary distribution of the self-loop Google matrix for `w > 0`, `α ∈ [0, 1]`, and
  `v ∈ stdSimplexInterior V`.
- `Papers.arxiv_2503_19927.selfLoop_pageRank_increase_of_mem_simplex`,
  `Papers.arxiv_2503_19927.selfLoop_pageRank_increase`, and
  `Papers.arxiv_2503_19927.selfLoop_mprPageRank_increase`: strict PageRank dominance of `v₀`
  for `w ≥ W₀` and `α ∈ [1 - 1 / w, 1]` under classical and matrix-personalized PageRank.

## Source correspondence

- `content_PRcontrol.tex` (`arXiv:2503.19927v1`), Section 3.2 (`content_PRcontrol.tex:233-315`):
  Theorem 5 (`content_PRcontrol.tex:246-248`) and the matrix-personalization remark referencing
  Eq. (6) (`content_PRcontrol.tex:150,314`).

## Formalization Notes

- `selfLoop_transition_tendsto_eigenvector`, `existsUnique_stationary_selfLoop_googleMatrix`,
  `selfLoop_pageRank_increase_of_mem_simplex`, `selfLoop_pageRank_increase`, and
  `selfLoop_mprPageRank_increase` include `[Nontrivial V]` (`|V| ≥ 2`), matching the
  `(N - 1) × (N - 1)` complementary submatrix `B` in the proof of Theorem 5
  (`content_PRcontrol.tex:294`) and ensuring positive out-degree under strong connectivity.
- `selfLoopWeightMatrix D v₀ w` formalizes the unweighted base digraph (`a_{1j}` and
  `k_1^{out}` in `content_PRcontrol.tex:257`) with self-loop weight `w` at `v₀`. See
  `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2503_19927

open Matrix Finset Filter Topology TopologicalSpace

public section

section SelfLoopPageRank

/-- Edge weight matrix obtained by adding a self-loop of weight `w` at `v₀` on top of unit
weights for all edges of `D`. -/
def selfLoopWeightMatrix {V : Type*} [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (v₀ : V) (w : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if i = v₀ ∧ j = v₀ then w else if D.Adj i j then 1 else 0

/-- Definitional formula for `selfLoopWeightMatrix`. -/
theorem selfLoopWeightMatrix_def {V : Type*} [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (v₀ : V) (w : ℝ) :
    selfLoopWeightMatrix D v₀ w =
      Matrix.of fun i j ↦ if i = v₀ ∧ j = v₀ then w else if D.Adj i j then 1 else 0 := by
  rfl

/-- Entry formula for `selfLoopWeightMatrix`. -/
@[simp] theorem selfLoopWeightMatrix_apply {V : Type*} [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (v₀ : V) (w : ℝ) (i j : V) :
    selfLoopWeightMatrix D v₀ w i j =
      if i = v₀ ∧ j = v₀ then w else if D.Adj i j then 1 else 0 := by
  simp [selfLoopWeightMatrix_def]

/-- Row-normalized transition matrix of `selfLoopWeightMatrix D v₀ w`. -/
noncomputable def selfLoopTransitionMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (v₀ : V) (w : ℝ) : Matrix V V ℝ :=
  rowNormMatrix (selfLoopWeightMatrix D v₀ w)

/-- Definitional formula for `selfLoopTransitionMatrix`. -/
theorem selfLoopTransitionMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (v₀ : V) (w : ℝ) :
    selfLoopTransitionMatrix D v₀ w = rowNormMatrix (selfLoopWeightMatrix D v₀ w) := by
  rfl

/-- Entry formula for `selfLoopTransitionMatrix`. -/
@[simp] theorem selfLoopTransitionMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (v₀ : V) (w : ℝ) (i j : V) :
    selfLoopTransitionMatrix D v₀ w i j =
      selfLoopWeightMatrix D v₀ w i j / ∑ k, selfLoopWeightMatrix D v₀ w i k := by
  rw [selfLoopTransitionMatrix_def, rowNormMatrix_apply]

/-- Smooth reparametrization `t ↦ selfLoopTransitionMatrix D v₀ t⁻¹` extended across `t = 0`. -/
noncomputable def selfLoopInvParamMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (v₀ : V) (t : ℝ) : Matrix V V ℝ :=
  let d₀ : ℝ := ∑ k ∈ Finset.univ.erase v₀, if D.Adj v₀ k then (1 : ℝ) else 0
  Matrix.of fun i j ↦
    if i = v₀ then
      if j = v₀ then (1 + t * d₀)⁻¹
      else (t * if D.Adj v₀ j then (1 : ℝ) else 0) * (1 + t * d₀)⁻¹
    else
      (if D.Adj i j then (1 : ℝ) else 0) /
        ((Finset.univ.filter fun k ↦ D.Adj i k).card : ℝ)

/-- Definitional formula for `selfLoopInvParamMatrix`. -/
theorem selfLoopInvParamMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (v₀ : V) (t : ℝ) :
    selfLoopInvParamMatrix D v₀ t =
      let d₀ : ℝ := ∑ k ∈ Finset.univ.erase v₀, if D.Adj v₀ k then (1 : ℝ) else 0
      Matrix.of fun i j ↦
        if i = v₀ then
          if j = v₀ then (1 + t * d₀)⁻¹
          else (t * if D.Adj v₀ j then (1 : ℝ) else 0) * (1 + t * d₀)⁻¹
        else
          (if D.Adj i j then (1 : ℝ) else 0) /
            ((Finset.univ.filter fun k ↦ D.Adj i k).card : ℝ) := by
  rfl

/-- Entry formula for `selfLoopInvParamMatrix`. -/
@[simp] theorem selfLoopInvParamMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (v₀ : V) (t : ℝ) (i j : V) :
    selfLoopInvParamMatrix D v₀ t i j =
      let d₀ : ℝ := ∑ k ∈ Finset.univ.erase v₀, if D.Adj v₀ k then (1 : ℝ) else 0
      if i = v₀ then
        if j = v₀ then (1 + t * d₀)⁻¹
        else (t * if D.Adj v₀ j then (1 : ℝ) else 0) * (1 + t * d₀)⁻¹
      else
        (if D.Adj i j then (1 : ℝ) else 0) /
          ((Finset.univ.filter fun k ↦ D.Adj i k).card : ℝ) := by
  simp [selfLoopInvParamMatrix_def]

private lemma sum_ite_adj_eq_card {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (i : V) :
    ∑ k : V, (if D.Adj i k then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun k : V ↦ D.Adj i k).card : ℝ) := by
  simp [Finset.sum_boole]

private lemma eval_charpoly_one_eq_det {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) :
    A.charpoly.eval 1 = ((1 : Matrix V V ℝ) - A).det := by
  have hcm : (Polynomial.evalRingHom (1 : ℝ)).mapMatrix A.charmatrix =
      (1 : Matrix V V ℝ) - A := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom,
    RingHom.map_det (Polynomial.evalRingHom (1 : ℝ)) A.charmatrix, hcm]

private lemma outDeg_pos_of_isStronglyConnected {V : Type*} [Fintype V] [Nontrivial V]
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsStronglyConnected) (i : V) :
    0 < (Finset.univ.filter fun k : V ↦ D.Adj i k).card := by
  classical
  obtain ⟨j₀, hj₀⟩ := exists_ne i
  have hne : ({i} : Set V).Nonempty := ⟨i, rfl⟩
  have hnu : ({i} : Set V) ≠ Set.univ := by
    intro huniv
    have hj : j₀ ∈ ({i} : Set V) := huniv ▸ Set.mem_univ j₀
    exact hj₀ hj
  obtain ⟨u, hu, v, _, hadj⟩ := hD.exists_adj_mem_notMem hne hnu
  have hui : u = i := hu
  subst hui
  exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hadj⟩⟩

private lemma selfLoopWeightMatrix_nonneg {V : Type*} [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (v₀ : V) {w : ℝ} (hw : 0 ≤ w) (i j : V) :
    0 ≤ selfLoopWeightMatrix D v₀ w i j := by
  simp only [selfLoopWeightMatrix_apply]
  split_ifs <;> linarith

private lemma selfLoopWeightMatrix_rowSum_pos {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsStronglyConnected) (v₀ : V)
    {w : ℝ} (hw : 0 < w) (i : V) :
    0 < ∑ k : V, selfLoopWeightMatrix D v₀ w i k := by
  by_cases hiv : i = v₀
  · rw [hiv]
    exact Finset.sum_pos' (fun k _ ↦ selfLoopWeightMatrix_nonneg D v₀ hw.le v₀ k)
      ⟨v₀, Finset.mem_univ v₀, by simp [selfLoopWeightMatrix_apply, hw]⟩
  · simp only [selfLoopWeightMatrix_apply, hiv, false_and, ↓reduceIte, sum_ite_adj_eq_card]
    exact Nat.cast_pos.mpr (outDeg_pos_of_isStronglyConnected hD i)

private lemma selfLoopTransitionMatrix_mem_rowStochastic {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsStronglyConnected) (v₀ : V)
    {w : ℝ} (hw : 0 < w) :
    selfLoopTransitionMatrix D v₀ w ∈ Matrix.rowStochastic ℝ V :=
  rowNormMatrix_mem_rowStochastic (selfLoopWeightMatrix_nonneg D v₀ hw.le)
    (selfLoopWeightMatrix_rowSum_pos hD v₀ hw)

private lemma selfLoopTransitionMatrix_isIrreducible {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsStronglyConnected) (v₀ : V)
    {w : ℝ} (hw : 0 < w) :
    (selfLoopTransitionMatrix D v₀ w).IsIrreducible := by
  have hnonneg : ∀ i j, 0 ≤ selfLoopTransitionMatrix D v₀ w i j :=
    (selfLoopTransitionMatrix_mem_rowStochastic hD v₀ hw).1
  rw [Matrix.isIrreducible_iff_isStronglyConnected_supportDigraph hnonneg]
  intro i j
  induction hD i j using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head x y hadj _ ih =>
    refine Relation.ReflTransGen.head ?_ ih
    rw [Matrix.supportDigraph_adj, selfLoopTransitionMatrix_apply]
    refine div_pos ?_ (selfLoopWeightMatrix_rowSum_pos hD v₀ hw x)
    simp only [selfLoopWeightMatrix_apply, hadj, ↓reduceIte]
    split_ifs <;> [exact hw; exact zero_lt_one]

private lemma selfLoopInvParamMatrix_eq_transition {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (v₀ : V) {t : ℝ} (ht : 0 < t) :
    selfLoopInvParamMatrix D v₀ t = selfLoopTransitionMatrix D v₀ t⁻¹ := by
  let d₀ : ℝ := ∑ k ∈ Finset.univ.erase v₀, if D.Adj v₀ k then (1 : ℝ) else 0
  have hd₀ : 0 ≤ d₀ := Finset.sum_nonneg fun k _ ↦ by split_ifs <;> norm_num
  have hrow_v₀ : ∑ k : V, selfLoopWeightMatrix D v₀ t⁻¹ v₀ k = t⁻¹ + d₀ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)]
    simp only [selfLoopWeightMatrix_apply, d₀]
    exact congrArg _ (Finset.sum_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk])
  have hdenom_ne : 1 + t * d₀ ≠ 0 := by nlinarith
  have hsum_ne : t⁻¹ + d₀ ≠ 0 := (add_pos_of_pos_of_nonneg (inv_pos.mpr ht) hd₀).ne'
  ext i j
  simp only [selfLoopInvParamMatrix_apply, selfLoopTransitionMatrix_apply]
  by_cases hiv : i = v₀
  · rw [hiv, hrow_v₀]
    simp only [↓reduceIte, selfLoopWeightMatrix_apply]
    by_cases hjv : j = v₀ <;>
      · simp only [hjv, ↓reduceIte, and_self, and_false]
        dsimp only [d₀] at hdenom_ne hsum_ne ⊢
        field_simp [ht.ne', hdenom_ne, hsum_ne]
  · simp only [hiv, ↓reduceIte, selfLoopWeightMatrix_apply, false_and, sum_ite_adj_eq_card]

private lemma selfLoopLimit_mem_rowStochastic {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsStronglyConnected) (v₀ : V) :
    selfLoopInvParamMatrix D v₀ 0 ∈ Matrix.rowStochastic ℝ V := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp only [selfLoopInvParamMatrix_apply]
    by_cases hiv : i = v₀
    · rw [hiv]; by_cases hjv : j = v₀ <;> simp [hjv]
    · simp only [hiv, ↓reduceIte]
      exact div_nonneg (by split_ifs <;> norm_num) (Nat.cast_nonneg _)
  · simp only [selfLoopInvParamMatrix_apply]
    by_cases hiv : i = v₀
    · rw [hiv, Finset.sum_eq_single v₀ (fun j _ hj ↦ by simp [hj])
        (fun h ↦ (h (Finset.mem_univ v₀)).elim)]
      simp
    · simp only [hiv, ↓reduceIte, ← Finset.sum_div, sum_ite_adj_eq_card]
      exact div_self (Nat.cast_pos.mpr (outDeg_pos_of_isStronglyConnected hD i)).ne'

private lemma selfLoopLimit_submatrix_perronRoot_lt_one {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsStronglyConnected) (v₀ : V) :
    Matrix.perronRoot
        (Matrix.submatrixClass (selfLoopInvParamMatrix D v₀ 0) {j : V | j ≠ v₀}) < 1 := by
  let P₀ := selfLoopInvParamMatrix D v₀ 0
  have hsub : P₀.IsRowSubstochastic :=
    Matrix.IsRowSubstochastic.of_mem_rowStochastic (selfLoopLimit_mem_rowStochastic hD v₀)
  refine Matrix.perronRoot_submatrixClass_lt_one_of_forall_reaches_compl hsub {j : V | j ≠ v₀} ?_
  intro i _
  refine ⟨v₀, by simp, ?_⟩
  have hwalk : ∀ x : V, Relation.ReflTransGen D.Adj x v₀ →
      Relation.ReflTransGen P₀.supportDigraph.Adj x v₀ := by
    intro x hx
    induction hx using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head a b hadj _ ih =>
      by_cases hav : a = v₀
      · subst hav; exact Relation.ReflTransGen.refl
      · refine Relation.ReflTransGen.head ?_ ih
        rw [Matrix.supportDigraph_adj]
        simp only [P₀, selfLoopInvParamMatrix_apply, hav, ↓reduceIte, hadj]
        exact div_pos zero_lt_one (Nat.cast_pos.mpr (outDeg_pos_of_isStronglyConnected hD a))
  exact hwalk i (hD i v₀)

private lemma sum_eq_add_sum_subtype_ne {V : Type*} [Fintype V] [DecidableEq V] (v₀ : V)
    (f : V → ℝ) :
    ∑ i : V, f i = f v₀ + ∑ b : {j : V | j ≠ v₀}, f b.1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ v₀)]
  congr 1
  refine Finset.sum_bij (fun i hi ↦ ⟨i, Finset.ne_of_mem_erase hi⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
    (fun b _ ↦ ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl)

private lemma charpoly_selfLoopLimit_eq {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (v₀ : V) :
    (selfLoopInvParamMatrix D v₀ 0).charpoly =
      (Polynomial.X - 1) *
        (Matrix.submatrixClass (selfLoopInvParamMatrix D v₀ 0) {j : V | j ≠ v₀}).charpoly := by
  let P₀ := selfLoopInvParamMatrix D v₀ 0
  let S := {j : V | j ≠ v₀}
  let f : Unit ⊕ S ≃ V :=
    { toFun := fun x ↦ match x with | Sum.inl () => v₀ | Sum.inr s => s.1
      invFun := fun x ↦ if hx : x = v₀ then Sum.inl () else Sum.inr ⟨x, hx⟩
      left_inv := fun x ↦ by
        cases x with
        | inl u => cases u; simp
        | inr s => have hs : s.1 ≠ v₀ := s.2; simp [hs]
      right_inv := fun x ↦ by by_cases hx : x = v₀ <;> simp [hx] }
  rw [Matrix.charpoly, ← Matrix.det_submatrix_equiv_self f P₀.charmatrix]
  have hblock : P₀.charmatrix.submatrix f f =
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ Polynomial.X - 1) 0
        (Matrix.of fun (i : S) (_ : Unit) ↦ -Polynomial.C (P₀ i.1 v₀))
        (Matrix.submatrixClass P₀ S).charmatrix := by
    refine Matrix.ext fun i j ↦ ?_
    rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j
    · simp [f, P₀, selfLoopInvParamMatrix_apply]
    · have hj : v₀ ≠ j.1 := j.2.symm
      have hj' : (j : V) ≠ v₀ := j.2
      simp [f, P₀, selfLoopInvParamMatrix_apply, hj, hj']
    · have hi : i.1 ≠ v₀ := i.2; simp [f, hi]
    · by_cases hij : i = j
      · simp [f, hij]
      · have hij' : (i : V) ≠ (j : V) := fun h ↦ hij (Subtype.ext h); simp [f, hij', hij]
  rw [hblock, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique]
  rfl

private lemma differentiableAt_selfLoopInvParamMatrix_transpose_zero {V : Type*} [Fintype V]
    [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (v₀ : V) :
    DifferentiableAt ℝ (fun t ↦ (selfLoopInvParamMatrix D v₀ t)ᵀ) 0 := by
  let d₀ : ℝ := ∑ k ∈ Finset.univ.erase v₀, if D.Adj v₀ k then (1 : ℝ) else 0
  refine differentiableAt_pi.mpr fun j ↦ differentiableAt_pi.mpr fun i ↦ ?_
  simp only [Matrix.transpose_apply, selfLoopInvParamMatrix_apply]
  by_cases hiv : i = v₀
  · rw [hiv]
    have hdenom : DifferentiableAt ℝ (fun t : ℝ ↦ (1 + t * d₀)⁻¹) 0 :=
      ((differentiableAt_const 1).add (differentiableAt_id.mul (differentiableAt_const d₀))).inv
        (by norm_num)
    by_cases hjv : j = v₀
    · rw [hjv]; simp only [↓reduceIte]; exact hdenom
    · simp only [hjv, ↓reduceIte]
      exact (differentiableAt_id.mul (differentiableAt_const _)).mul hdenom
  · simp only [hiv, ↓reduceIte]; exact differentiableAt_const _

private lemma selfLoopInvParamMatrix_transpose_eventually_isRoot_one {V : Type*} [Fintype V]
    [DecidableEq V] [Nontrivial V] {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsStronglyConnected) (v₀ : V) :
    ∀ᶠ t in nhds (0 : ℝ), ((selfLoopInvParamMatrix D v₀ t)ᵀ).charpoly.IsRoot 1 := by
  let d₀ : ℝ := ∑ k ∈ Finset.univ.erase v₀, if D.Adj v₀ k then (1 : ℝ) else 0
  have hd₀ : 0 ≤ d₀ := Finset.sum_nonneg fun k _ ↦ by split_ifs <;> norm_num
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (inv_pos.mpr (by linarith : 0 < 1 + d₀))] with t ht
  have hdenom_pos : 0 < 1 + t * d₀ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have h1 : |t * d₀| ≤ |t| * d₀ := by rw [abs_mul, abs_of_nonneg hd₀]
    have h2 : |t| * d₀ < 1 := by
      rcases eq_or_lt_of_le hd₀ with h0 | hpos
      · rw [← h0, mul_zero]; exact zero_lt_one
      · calc |t| * d₀ < (1 + d₀)⁻¹ * d₀ := mul_lt_mul_of_pos_right ht hpos
          _ < 1 := by rw [inv_mul_lt_iff₀ (by linarith)]; linarith
    linarith [neg_abs_le (t * d₀)]
  have hrow1 : selfLoopInvParamMatrix D v₀ t *ᵥ (fun _ ↦ (1 : ℝ)) =
      (1 : ℝ) • (fun _ ↦ (1 : ℝ)) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, selfLoopInvParamMatrix_apply, mul_one,
      Pi.smul_apply, smul_eq_mul]
    by_cases hiv : i = v₀
    · rw [hiv, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)]
      simp only [↓reduceIte]
      have hsum_erase : ∑ j ∈ Finset.univ.erase v₀,
          (if j = v₀ then (1 + t * d₀)⁻¹
            else (t * if D.Adj v₀ j then (1 : ℝ) else 0) * (1 + t * d₀)⁻¹) =
          (t * d₀) * (1 + t * d₀)⁻¹ := calc
        _ = ∑ j ∈ Finset.univ.erase v₀,
              t * (if D.Adj v₀ j then (1 : ℝ) else 0) * (1 + t * d₀)⁻¹ :=
            Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
        _ = (t * d₀) * (1 + t * d₀)⁻¹ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [hsum_erase]
      have h0 : 1 + t * d₀ ≠ 0 := hdenom_pos.ne'
      dsimp only [d₀] at h0 ⊢
      field_simp [h0]
    · simp only [hiv, ↓reduceIte, ← Finset.sum_div, sum_ite_adj_eq_card]
      exact div_self (Nat.cast_pos.mpr (outDeg_pos_of_isStronglyConnected hD i)).ne'
  rw [Polynomial.IsRoot, Matrix.charpoly_transpose, eval_charpoly_one_eq_det]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun _ ↦ 1, fun h0 ↦ ?_, ?_⟩
  · obtain ⟨v⟩ := (inferInstance : Nonempty V); exact one_ne_zero (congrFun h0 v)
  · ext i
    have hi := congrFun hrow1 i
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, sub_mul,
      ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Pi.smul_apply, Pi.zero_apply] at hi ⊢
    linarith

private lemma selfLoopInvParamMatrix_transpose_zero_rootMultiplicity_one {V : Type*} [Fintype V]
    [DecidableEq V] [Nontrivial V] {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsStronglyConnected) (v₀ : V) :
    ((selfLoopInvParamMatrix D v₀ 0)ᵀ).charpoly.rootMultiplicity 1 = 1 := by
  rw [Matrix.charpoly_transpose, charpoly_selfLoopLimit_eq D v₀]
  let Q := Matrix.submatrixClass (selfLoopInvParamMatrix D v₀ 0) {j : V | j ≠ v₀}
  have hQ_lt : Q.perronRoot < 1 := selfLoopLimit_submatrix_perronRoot_lt_one hD v₀
  have hQ_ne : ¬ Polynomial.IsRoot Q.charpoly 1 := fun hroot ↦ by
    have hunit := Matrix.isUnit_one_sub_of_perronRoot_lt_one hQ_lt
    have hdet0 : ((1 : Matrix {j : V | j ≠ v₀} {j : V | j ≠ v₀} ℝ) - Q).det = 0 :=
      (eval_charpoly_one_eq_det Q).symm.trans hroot
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero hdet0
  have hprod_ne : ((Polynomial.X - 1 : Polynomial ℝ) * Q.charpoly) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) (Matrix.charpoly_monic Q).ne_zero
  rw [Polynomial.rootMultiplicity_mul hprod_ne, ← Polynomial.C_1,
    Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_eq_zero hQ_ne]
  simp

private lemma selfLoopLimit_transpose_eigenvector_zero_off {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsStronglyConnected) (v₀ : V)
    {v : V → ℝ} (hv : (selfLoopInvParamMatrix D v₀ 0)ᵀ *ᵥ v = v) :
    ∀ j : V, j ≠ v₀ → v j = 0 := by
  let S := {j : V | j ≠ v₀}
  let Q := Matrix.submatrixClass (selfLoopInvParamMatrix D v₀ 0) S
  have hQ_lt : Q.perronRoot < 1 := selfLoopLimit_submatrix_perronRoot_lt_one hD v₀
  have hunit : IsUnit ((1 : Matrix S S ℝ) - Q)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_one_sub_of_perronRoot_lt_one hQ_lt)
  let u : S → ℝ := fun j ↦ v j.1
  have hu : ((1 : Matrix S S ℝ) - Q)ᵀ *ᵥ u = 0 := by
    ext j
    have hjv : j.1 ≠ v₀ := j.2
    have hj := congrFun hv j.1
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hj
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)] at hj
    have hv₀_zero : selfLoopInvParamMatrix D v₀ 0 v₀ j.1 = 0 := by
      simp [selfLoopInvParamMatrix_apply, hjv]
    rw [hv₀_zero, zero_mul, zero_add] at hj
    have hsplit : ∑ i ∈ Finset.univ.erase v₀,
        selfLoopInvParamMatrix D v₀ 0 i j.1 * v i = ∑ i : S, Q i j * v i.1 :=
      Finset.sum_bij (fun i hi ↦ (⟨i, Finset.ne_of_mem_erase hi⟩ : S))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
        (fun b _ ↦ ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl)
    rw [hsplit] at hj
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.one_apply, Pi.zero_apply, u, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith
  have hinv := congrArg (((1 : Matrix S S ℝ) - Q)ᵀ⁻¹ *ᵥ ·) hu
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
    Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  exact fun j hj ↦ congrFun hinv ⟨j, hj⟩

/-- As the self-loop weight `w → ∞`, the stationary distribution `π(w)` of
`selfLoopTransitionMatrix D v₀ w` converges to the unit point mass `Pi.single v₀ 1`
(proved via `lax_differentiable_simple_eigenvector`). -/
theorem selfLoop_transition_tendsto_eigenvector {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsStronglyConnected) (v₀ : V) :
    ∃ π : ℝ → (V → ℝ),
      (∀ w > 0, π w ∈ stdSimplexInterior V ∧ π w ᵥ* selfLoopTransitionMatrix D v₀ w = π w) ∧
      Tendsto π atTop (nhds (Pi.single v₀ (1 : ℝ))) := by
  classical
  have hstat : ∀ w > 0, ∃! p : V → ℝ,
      (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧ p ᵥ* selfLoopTransitionMatrix D v₀ w = p :=
    fun w hw ↦ Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic
      (selfLoopTransitionMatrix_mem_rowStochastic hD v₀ hw)
      (selfLoopTransitionMatrix_isIrreducible hD v₀ hw)
  let π : ℝ → (V → ℝ) := fun w ↦
    if hw : 0 < w then Classical.choose (hstat w hw) else Pi.single v₀ 1
  have hπ_prop : ∀ w > 0,
      π w ∈ stdSimplexInterior V ∧ π w ᵥ* selfLoopTransitionMatrix D v₀ w = π w := by
    intro w hw
    have hπw : π w = Classical.choose (hstat w hw) := by dsimp only [π]; simp [hw]
    rw [hπw]
    obtain ⟨⟨hpos, hsum, heig⟩, _⟩ := Classical.choose_spec (hstat w hw)
    exact ⟨mem_stdSimplexInterior_iff.mpr ⟨hpos, hsum⟩, heig⟩
  refine ⟨π, hπ_prop, ?_⟩
  let A : ℝ → Matrix V V ℝ := fun t ↦ (selfLoopInvParamMatrix D v₀ t)ᵀ
  obtain ⟨_, h, hh_diff, hh0_ne, hh_eig⟩ := lax_differentiable_simple_eigenvector
    (differentiableAt_selfLoopInvParamMatrix_transpose_zero D v₀) continuousAt_const
    (selfLoopInvParamMatrix_transpose_eventually_isRoot_one hD v₀)
    (selfLoopInvParamMatrix_transpose_zero_rootMultiplicity_one hD v₀)
  have hh0_eig : (selfLoopInvParamMatrix D v₀ 0)ᵀ *ᵥ h 0 = h 0 := by
    simpa [A] using hh_eig.self_of_nhds
  have hh0_zero_off := selfLoopLimit_transpose_eigenvector_zero_off hD v₀ hh0_eig
  have hh0_v₀_ne : h 0 v₀ ≠ 0 := fun hv₀ ↦ hh0_ne <| by
    ext j; by_cases hj : j = v₀ <;> [exact hj ▸ hv₀; exact hh0_zero_off j hj]
  have hh0_eq : h 0 = (h 0 v₀) • Pi.single v₀ (1 : ℝ) := by
    ext j; by_cases hj : j = v₀ <;> simp [hj, hh0_zero_off]
  have hsum_h0 : ∑ i : V, h 0 i = h 0 v₀ :=
    Finset.sum_eq_single v₀ (fun j _ hj ↦ hh0_zero_off j hj)
      (fun hmem ↦ (hmem (Finset.mem_univ v₀)).elim)
  have hinv_tendsto : Tendsto (fun w : ℝ ↦ w⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have hh_inv_tendsto : Tendsto (fun w : ℝ ↦ h w⁻¹) atTop (nhds (h 0)) :=
    hh_diff.continuousAt.tendsto.comp hinv_tendsto
  have hsum_tendsto : Tendsto (fun w : ℝ ↦ ∑ i : V, h w⁻¹ i) atTop (nhds (h 0 v₀)) := by
    rw [← hsum_h0]
    exact (by fun_prop : Continuous fun x : V → ℝ ↦ ∑ i : V, x i).continuousAt.tendsto.comp
      hh_inv_tendsto
  have hev_eq : ∀ᶠ w : ℝ in atTop, (∑ i : V, h w⁻¹ i)⁻¹ • h w⁻¹ = π w := by
    have hev_eig : ∀ᶠ w : ℝ in atTop, A w⁻¹ *ᵥ h w⁻¹ = (1 : ℝ) • h w⁻¹ :=
      hinv_tendsto.eventually hh_eig
    have hev_sum : ∀ᶠ w : ℝ in atTop, ∑ i : V, h w⁻¹ i ≠ 0 :=
      hsum_tendsto.eventually_ne hh0_v₀_ne
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev_eig, hev_sum] with w hw heig hsum_ne
    have hA_eq : A w⁻¹ = (selfLoopTransitionMatrix D v₀ w)ᵀ := by
      simp only [A, selfLoopInvParamMatrix_eq_transition D v₀ (inv_pos.mpr hw), inv_inv]
    rw [hA_eq, one_smul] at heig
    have hvec_eig : h w⁻¹ ᵥ* selfLoopTransitionMatrix D v₀ w = h w⁻¹ := by
      ext j
      simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm] using congrFun heig j
    obtain ⟨hπ_mem, hπ_eig⟩ := hπ_prop w hw
    obtain ⟨hπ_pos, hπ_sum⟩ := mem_stdSimplexInterior_iff.mp hπ_mem
    exact (Matrix.stationaryVec_eq_inv_sum_smul_of_vecMul_eq
      (selfLoopTransitionMatrix_isIrreducible hD v₀ hw) hπ_pos hπ_sum hπ_eig
      (fun hz ↦ hsum_ne (by simp [hz])) hvec_eig).2
  have hlim_scaled : Tendsto (fun w : ℝ ↦ (∑ i : V, h w⁻¹ i)⁻¹ • h w⁻¹) atTop
      (nhds ((h 0 v₀)⁻¹ • h 0)) :=
    (hsum_tendsto.inv₀ hh0_v₀_ne).smul hh_inv_tendsto
  have h1 : (h 0 v₀)⁻¹ • h 0 = Pi.single v₀ (1 : ℝ) := by
    have h2 : (h 0 v₀)⁻¹ • h 0 = (h 0 v₀)⁻¹ • ((h 0 v₀) • Pi.single v₀ (1 : ℝ)) :=
      congrArg ((h 0 v₀)⁻¹ • ·) hh0_eq
    rwa [smul_smul, inv_mul_cancel₀ hh0_v₀_ne, one_smul] at h2
  exact (h1 ▸ hlim_scaled).congr' hev_eq

/-- Unique existence of a positive unit-sum stationary distribution for the self-loop Google matrix
for every `w > 0`, `α ∈ [0, 1]`, and `v ∈ stdSimplexInterior V` (including the `α = 1` limit). -/
theorem existsUnique_stationary_selfLoop_googleMatrix {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsStronglyConnected) (v₀ : V)
    {w : ℝ} (hw : 0 < w) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {v : V → ℝ} (hv : v ∈ stdSimplexInterior V) :
    ∃! π : V → ℝ, π ∈ stdSimplexInterior V ∧
      π ᵥ* googleMatrix (selfLoopTransitionMatrix D v₀ w) α v = π := by
  have hP := selfLoopTransitionMatrix_mem_rowStochastic hD v₀ hw
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · have hmat : googleMatrix (selfLoopTransitionMatrix D v₀ w) 1 v =
        selfLoopTransitionMatrix D v₀ w := by
      ext i j; simp [googleMatrix_apply]
    rw [hmat]
    obtain ⟨π, ⟨hpos, hsum, hstat⟩, huniq⟩ :=
      Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hP
        (selfLoopTransitionMatrix_isIrreducible hD v₀ hw)
    exact ⟨π, ⟨mem_stdSimplexInterior_iff.mpr ⟨hpos, hsum⟩, hstat⟩, fun π' ⟨hmem', hstat'⟩ ↦
      huniq π' ⟨(mem_stdSimplexInterior_iff.mp hmem').1,
        (mem_stdSimplexInterior_iff.mp hmem').2, hstat'⟩⟩
  · refine ⟨pageRankVec (selfLoopTransitionMatrix D v₀ w) α v,
      ⟨pageRankVec_mem_stdSimplexInterior hP hα.1 hα1 hv,
        pageRankVec_vecMul_googleMatrix hP hα.1 hα1 (mem_stdSimplexInterior_iff.mp hv).2⟩,
      fun π' ⟨hmem', hstat'⟩ ↦
        pageRankVec_eq_of_vecMul_googleMatrix hP hα.1 hα1
          (mem_stdSimplexInterior_iff.mp hmem').2 hstat'⟩

private lemma selfLoopTransitionMatrix_offDiag_row_le {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (v₀ : V) {w : ℝ} (hw : 0 < w) {b : V} (hb : b ≠ v₀) :
    selfLoopTransitionMatrix D v₀ w v₀ b ≤ 1 / w := by
  have hP := (selfLoopInvParamMatrix_eq_transition D v₀ (inv_pos.mpr hw)).symm
  rw [inv_inv] at hP
  rw [hP]
  simp only [selfLoopInvParamMatrix_apply, ↓reduceIte, hb]
  let d₀ : ℝ := ∑ k ∈ Finset.univ.erase v₀, if D.Adj v₀ k then (1 : ℝ) else 0
  have hd₀ : 0 ≤ d₀ := Finset.sum_nonneg fun k _ ↦ by split_ifs <;> norm_num
  have hpos_d : 0 ≤ w⁻¹ * d₀ := mul_nonneg (inv_nonneg.mpr hw.le) hd₀
  have hinv_le : (1 + w⁻¹ * d₀)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hnum_le : w⁻¹ * (if D.Adj v₀ b then (1 : ℝ) else 0) ≤ 1 / w := by
    rw [one_div]; split_ifs <;> simp [inv_nonneg.mpr hw.le]
  calc (w⁻¹ * if D.Adj v₀ b then (1 : ℝ) else 0) * (1 + w⁻¹ * d₀)⁻¹
      ≤ (1 / w) * 1 :=
        mul_le_mul hnum_le hinv_le (inv_nonneg.mpr (by linarith)) (by positivity)
    _ = 1 / w := mul_one _

private lemma smul_pow_nonneg_and_le {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : ∀ i j, 0 ≤ Q i j) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (k : ℕ) (a b : S) :
    0 ≤ ((α • Q) ^ k) a b ∧ ((α • Q) ^ k) a b ≤ (Q ^ k) a b := by
  induction k generalizing a b with
  | zero => simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, pow_succ]
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    refine ⟨Finset.sum_nonneg fun c _ ↦ mul_nonneg (ih a c).1 (mul_nonneg hα0 (hQ c b)),
      Finset.sum_le_sum fun c _ ↦ ?_⟩
    calc ((α • Q) ^ k) a c * (α * Q c b)
        ≤ (Q ^ k) a c * (1 * Q c b) :=
          mul_le_mul (ih a c).2 (mul_le_mul_of_nonneg_right hα1 (hQ c b))
            (mul_nonneg hα0 (hQ c b)) (le_trans (ih a c).1 (ih a c).2)
      _ = (Q ^ k) a c * Q c b := by ring

private lemma exists_damped_neumann_right_inv {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : ∀ i j, 0 ≤ Q i j) (hQ_lt : Q.perronRoot < 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ M_inv : Matrix S S ℝ,
      (∀ a b, 0 ≤ M_inv a b ∧ M_inv a b ≤ (1 - Q)⁻¹ a b) ∧ (1 - α • Q) * M_inv = 1 := by
  let B : Matrix S S ℝ := α • Q
  have hsumQ := Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hQ_lt
  have hsumQ_ab : ∀ a b : S, HasSum (fun k : ℕ ↦ (Q ^ k) a b) ((1 - Q)⁻¹ a b) :=
    fun a b ↦ Pi.hasSum.mp (Pi.hasSum.mp hsumQ a) b
  let M_inv : Matrix S S ℝ := Matrix.of fun a b ↦ ∑' k : ℕ, (B ^ k) a b
  have hpow := smul_pow_nonneg_and_le hQ hα0 hα1
  have hsum_B : ∀ a b : S, HasSum (fun k : ℕ ↦ (B ^ k) a b) (M_inv a b) := fun a b ↦
    (Summable.of_nonneg_of_le (fun k ↦ (hpow k a b).1)
      (fun k ↦ (hpow k a b).2) (hsumQ_ab a b).summable).hasSum
  refine ⟨M_inv, fun a b ↦ ⟨tsum_nonneg fun k ↦ (hpow k a b).1, ?_⟩, ?_⟩
  · rw [← (hsumQ_ab a b).tsum_eq]
    exact Summable.tsum_le_tsum (fun k ↦ (hpow k a b).2)
      (hsum_B a b).summable (hsumQ_ab a b).summable
  · ext a b
    have hterm_sum : HasSum (fun k : ℕ ↦ ((1 - B) * B ^ k) a b) (((1 - B) * M_inv) a b) := by
      simp only [Matrix.mul_apply]
      exact hasSum_sum fun c _ ↦ (hsum_B c b).mul_left ((1 - B) a c)
    have htendsto : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ((1 - B) * B ^ k) a b)
        atTop (nhds ((1 : Matrix S S ℝ) a b)) := by
      have htele : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((1 - B) * B ^ k) a b =
          (1 : Matrix S S ℝ) a b - (B ^ N) a b := fun N ↦ by
        have hstep : ∀ k : ℕ, ((1 - B) * B ^ k) a b = (B ^ k) a b - (B ^ (k + 1)) a b := fun k ↦ by
          rw [show (1 - B) * B ^ k = B ^ k - B ^ (k + 1) by rw [sub_mul, one_mul, pow_succ'],
            Matrix.sub_apply]
        simp_rw [hstep]
        rw [Finset.sum_range_sub' (fun k ↦ (B ^ k) a b) N, pow_zero]
      simp_rw [htele]
      have hBN_lim : Tendsto (fun N : ℕ ↦ (B ^ N) a b) atTop (nhds 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (hsumQ_ab a b).summable.tendsto_atTop_zero
          (fun N ↦ (hpow N a b).1) (fun N ↦ (hpow N a b).2)
      simpa using tendsto_const_nhds.sub hBN_lim
    exact hterm_sum.unique ((Summable.hasSum_iff_tendsto_nat hterm_sum.summable).mpr htendsto)

/-- Self-loop PageRank increase over the closed simplex: on any strongly connected finite digraph
with at least two vertices, for `w ≥ W₀` and `α ∈ [1 - 1/w, 1]`, any positive stationary
distribution of `googleMatrix (selfLoopTransitionMatrix D v₀ w) α v` with `v ∈ stdSimplexSet V`
attains its strict maximum at `v₀`. -/
theorem selfLoop_pageRank_increase_of_mem_simplex {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsStronglyConnected) (v₀ : V) :
    ∃ W₀ : ℝ, 1 ≤ W₀ ∧ ∀ w ≥ W₀, ∀ α ∈ Set.Icc (1 - 1 / w) 1,
      ∀ v ∈ stdSimplexSet V, ∀ π ∈ stdSimplexInterior V,
        π ᵥ* googleMatrix (selfLoopTransitionMatrix D v₀ w) α v = π →
          ∀ j : V, j ≠ v₀ → π j < π v₀ := by
  classical
  let S := {j : V | j ≠ v₀}
  let P₀ := selfLoopInvParamMatrix D v₀ 0
  let Q := Matrix.submatrixClass P₀ S
  have hQ_nonneg : ∀ i j : S, 0 ≤ Q i j := fun i j ↦
    (selfLoopLimit_mem_rowStochastic hD v₀).1 i.1 j.1
  have hQ_lt : Q.perronRoot < 1 := selfLoopLimit_submatrix_perronRoot_lt_one hD v₀
  have hQ_inv_nonneg : ∀ i j : S, 0 ≤ (1 - Q)⁻¹ i j :=
    Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one hQ_nonneg hQ_lt
  let C : ℝ := ∑ a : S, ∑ b : S, (1 - Q)⁻¹ a b
  have hC_nonneg : 0 ≤ C :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hQ_inv_nonneg a b
  refine ⟨max 1 (4 * C + 1), le_max_left 1 _, fun w hw α hα v hv π hπ hstat j hjv ↦ ?_⟩
  obtain ⟨hv_nonneg, hv_sum⟩ := mem_stdSimplexSet_iff.mp hv
  obtain ⟨hπ_pos, hπ_sum⟩ := mem_stdSimplexInterior_iff.mp hπ
  have hw1 : 1 ≤ w := le_trans (le_max_left 1 _) hw
  have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one hw1
  have hα0 : 0 ≤ α := by
    have : 0 ≤ 1 - 1 / w := sub_nonneg.mpr (div_le_one_of_le₀ hw1 hw_pos.le)
    linarith [hα.1]
  have h1α_le : 1 - α ≤ 1 / w := by linarith [hα.1]
  let P := selfLoopTransitionMatrix D v₀ w
  have hQ_eq : ∀ a b : S, P a.1 b.1 = Q a b := fun a b ↦ by
    have hP_eq : P = selfLoopInvParamMatrix D v₀ w⁻¹ := by
      have h1 := selfLoopInvParamMatrix_eq_transition D v₀ (inv_pos.mpr hw_pos)
      simpa [P] using h1.symm
    have ha : a.1 ≠ v₀ := a.2
    rw [hP_eq]; simp [Q, Matrix.submatrixClass_apply, P₀, selfLoopInvParamMatrix_apply, ha]
  have hPv₀_nonneg : ∀ b : S, 0 ≤ P v₀ b.1 := fun b ↦
    (selfLoopTransitionMatrix_mem_rowStochastic hD v₀ hw_pos).1 v₀ b.1
  have hPv₀_le : ∀ b : S, P v₀ b.1 ≤ 1 / w := fun b ↦
    selfLoopTransitionMatrix_offDiag_row_le D v₀ hw_pos b.2
  obtain ⟨M_inv, hM_bounds, hright_inv⟩ :=
    exists_damped_neumann_right_inv hQ_nonneg hQ_lt hα0 hα.2
  let r : S → ℝ := fun b ↦ α * π v₀ * P v₀ b.1 + (1 - α) * v b.1
  have hπ_le_one : ∀ i : V, π i ≤ 1 := fun i ↦
    hπ_sum ▸ Finset.single_le_sum (fun k _ ↦ (hπ_pos k).le) (Finset.mem_univ i)
  have hv_le_one : ∀ i : V, v i ≤ 1 := fun i ↦
    hv_sum ▸ Finset.single_le_sum (fun k _ ↦ hv_nonneg k) (Finset.mem_univ i)
  have hr_le : ∀ b : S, r b ≤ 2 / w := fun b ↦ by
    have h1 : α * π v₀ * P v₀ b.1 ≤ 1 / w :=
      (mul_le_mul (mul_le_mul hα.2 (hπ_le_one v₀) (hπ_pos v₀).le zero_le_one)
        (hPv₀_le b) (hPv₀_nonneg b) (by norm_num)).trans_eq (by ring)
    have h2 : (1 - α) * v b.1 ≤ 1 / w :=
      (mul_le_mul h1α_le (hv_le_one b.1) (hv_nonneg b.1) (by positivity)).trans_eq (mul_one _)
    exact (add_le_add h1 h2).trans_eq (by ring)
  let πS : S → ℝ := fun a ↦ π a.1
  have hπS_eq : πS ᵥ* (1 - α • Q) = r := by
    ext b
    have hb := congrFun hstat b.1
    simp only [Matrix.vecMul, dotProduct, googleMatrix_apply, mul_add, Finset.sum_add_distrib,
      ← Finset.sum_mul, hπ_sum, one_mul] at hb
    rw [sum_eq_add_sum_subtype_ne v₀ (fun i ↦ π i * (α * P i b.1))] at hb
    have hsum_S : ∑ a : S, π a.1 * (α * P a.1 b.1) = ∑ a : S, πS a * (α • Q) a b :=
      Finset.sum_congr rfl fun a _ ↦ by simp [πS, hQ_eq a b]
    rw [hsum_S] at hb
    simp only [Matrix.vecMul, dotProduct, Matrix.sub_apply, Matrix.one_apply, mul_sub, mul_ite,
      mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      πS, r]
    linarith
  have hπS_sol : πS = r ᵥ* M_inv := by
    have h1 := congrArg (· ᵥ* M_inv) hπS_eq
    rwa [Matrix.vecMul_vecMul, hright_inv, Matrix.vecMul_one] at h1
  have hsum_πS_lt : ∑ b : S, π b.1 < 1 / 2 := by
    have hsum_le : ∑ b : S, π b.1 ≤ (2 / w) * C := calc
      ∑ b : S, π b.1 = ∑ b : S, (r ᵥ* M_inv) b := Finset.sum_congr rfl fun b _ ↦ congrFun hπS_sol b
      _ = ∑ b : S, ∑ a : S, r a * M_inv a b := by simp [Matrix.vecMul, dotProduct]
      _ ≤ ∑ b : S, ∑ a : S, (2 / w) * (1 - Q)⁻¹ a b :=
          Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun a _ ↦
            mul_le_mul (hr_le a) (hM_bounds a b).2 (hM_bounds a b).1 (by positivity)
      _ = (2 / w) * ∑ a : S, ∑ b : S, (1 - Q)⁻¹ a b := by
          rw [Finset.sum_comm]; simp only [← Finset.mul_sum]
      _ = (2 / w) * C := rfl
    have hw_gt : 4 * C < w := by linarith [le_trans (le_max_right 1 (4 * C + 1)) hw]
    have hprod_lt : (2 / w) * C < 1 / 2 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ hw_pos zero_lt_two]; linarith
    exact lt_of_le_of_lt hsum_le hprod_lt
  have hv₀_gt : 1 / 2 < π v₀ := by
    have htot := hπ_sum; rw [sum_eq_add_sum_subtype_ne v₀ π] at htot; linarith
  have hj_le : π j ≤ ∑ b : S, π b.1 :=
    Finset.single_le_sum (fun b _ ↦ (hπ_pos b.1).le) (Finset.mem_univ (⟨j, hjv⟩ : S))
  linarith

/-- Self-loop PageRank increase: on any strongly connected finite digraph with at least two
vertices, placing a sufficiently large self-loop weight `w ≥ W₀` on `v₀` ensures that for every
damping factor `α ∈ [1 - 1/w, 1]` and every positive personalization vector
`v ∈ stdSimplexInterior V`, the PageRank score of `v₀` strictly exceeds that of every other
vertex. -/
theorem selfLoop_pageRank_increase {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsStronglyConnected) (v₀ : V) :
    ∃ W₀ : ℝ, 1 ≤ W₀ ∧ ∀ w ≥ W₀, ∀ α ∈ Set.Icc (1 - 1 / w) 1,
      ∀ v ∈ stdSimplexInterior V, ∀ π ∈ stdSimplexInterior V,
        π ᵥ* googleMatrix (selfLoopTransitionMatrix D v₀ w) α v = π →
          ∀ j : V, j ≠ v₀ → π j < π v₀ := by
  obtain ⟨W₀, hW₀, h⟩ := selfLoop_pageRank_increase_of_mem_simplex hD v₀
  exact ⟨W₀, hW₀, fun w hw α hα v hv ↦ h w hw α hα v (stdSimplexInterior_subset_stdSimplexSet V hv)⟩

/-- Self-loop PageRank increase for matrix personalization PageRank: the self-loop dominance
bound remains valid for every row-stochastic personalization matrix `M`. -/
theorem selfLoop_mprPageRank_increase {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsStronglyConnected) (v₀ : V) :
    ∃ W₀ : ℝ, 1 ≤ W₀ ∧ ∀ w ≥ W₀, ∀ α ∈ Set.Icc (1 - 1 / w) 1,
      ∀ M ∈ Matrix.rowStochastic ℝ V, ∀ π ∈ stdSimplexInterior V,
        π ᵥ* mprGoogleMatrix (selfLoopTransitionMatrix D v₀ w) α M = π →
          ∀ j : V, j ≠ v₀ → π j < π v₀ := by
  obtain ⟨W₀, hW₀, h⟩ := selfLoop_pageRank_increase_of_mem_simplex hD v₀
  refine ⟨W₀, hW₀, fun w hw α hα M hM π hπ hstat ↦ ?_⟩
  obtain ⟨hπ_pos, hπ_sum⟩ := mem_stdSimplexInterior_iff.mp hπ
  have hv_mem : π ᵥ* M ∈ stdSimplexSet V := by
    refine mem_stdSimplexSet_iff.mpr ⟨fun j ↦ ?_, ?_⟩
    · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hπ_pos i).le (hM.1 i j)
    · simp only [Matrix.vecMul, dotProduct]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, Matrix.sum_row_of_mem_rowStochastic hM, mul_one]
      exact hπ_sum
  have hgoogle : π ᵥ* googleMatrix (selfLoopTransitionMatrix D v₀ w) α (π ᵥ* M) = π := by
    ext j
    have hj := congrFun hstat j
    simp only [Matrix.vecMul, dotProduct, googleMatrix_apply, mprGoogleMatrix_apply, mul_add,
      Finset.sum_add_distrib] at hj ⊢
    have hsum_mpr : ∑ x, π x * ((1 - α) * ∑ y, π y * M y j) = ∑ x, π x * ((1 - α) * M x j) := by
      rw [← Finset.sum_mul, hπ_sum, one_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    linarith [hsum_mpr]
  exact h w hw α hα (π ᵥ* M) hv_mem π hπ hgoogle

end SelfLoopPageRank

end

end Papers.arxiv_2503_19927
