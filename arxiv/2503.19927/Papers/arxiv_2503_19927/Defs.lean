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

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.Order.Monotone.DebreuRepresentation
public import PaperLib.Topology.Dimension.SimplexSlice

/-!
# Core Definitions and Resolvent API for PageRank Controllability

Foundational definitions and basic spectral/resolvent properties for eigenvector centrality,
classical PageRank, node-dependent restart PageRank, and matrix-personalized PageRank, built on
canonical shared carriers (`TopologicalSpace.stdSimplexSet`, `TopologicalSpace.stdSimplexInterior`,
`Matrix.rowStochastic`, `Digraph`, `Order.RepresentsTotalPreorder`).

## Main declarations

- `Papers.arxiv_2503_19927.IsPositiveWeighting` and
  `Papers.arxiv_2503_19927.HasNoDanglingNodes`: positive edge weightings and non-dangling
  digraph hypotheses bridging strongly connected digraphs to `Matrix.rowStochastic`.
- `Papers.arxiv_2503_19927.rowNormMatrix`: row-normalized transition matrix of a nonnegative
  weight matrix `W`.
- `Papers.arxiv_2503_19927.IsEigenvectorCentrality`: positive unit-sum Perron eigenvector
  predicate for `Wᵀ`.
- `Papers.arxiv_2503_19927.googleMatrix` and `Papers.arxiv_2503_19927.pageRankVec`: classical
  Google matrix and explicit Neumann/resolvent PageRank vector (Eq. (3) at
  `content_PRcontrol.tex:113`, Eq. (4) at `content_PRcontrol.tex:122`).
- `Papers.arxiv_2503_19927.ndrGoogleMatrix`,
  `Papers.arxiv_2503_19927.unnormNdrPageRankVec`,
  `Papers.arxiv_2503_19927.ndrNormFactor`, and
  `Papers.arxiv_2503_19927.ndrPageRankVec`: node-dependent restart Google matrix and normalized
  stationary PageRank vector (Eq. (5) at `content_PRcontrol.tex:135`).
- `Papers.arxiv_2503_19927.mprGoogleMatrix`: personalization-matrix Google matrix
  (Eq. (6) at `content_PRcontrol.tex:150`).
- `Papers.arxiv_2503_19927.RealizesStrictOrder`: strict linear ranking realization predicate
  (bridging to `Order.RepresentsTotalPreorder`).

## Source correspondence

- `content_PRcontrol.tex` (`arXiv:2503.19927v1`), Section 2, Eq. (2)–(6)
  (`content_PRcontrol.tex:92,113,122,135,150`), Section 4 standing non-dangling assumption
  (`content_PRcontrol.tex:329`), and Section 4.2.

## Formalization Notes

- `ndrNormFactor P α w := ∑ i, unnormNdrPageRankVec P α w i` uses the exact resolvent row-sum
  total mass rather than the scalar approximation in Eq. (19) (`content_PRcontrol.tex:527-529`).
  See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2503_19927

open Matrix Finset TopologicalSpace Order

public section

section GraphDefinitions

variable {V : Type*}

/-- A matrix `W : Matrix V V ℝ` is a positive edge weighting supported on `D : Digraph V`. -/
def IsPositiveWeighting (D : Digraph V) (W : Matrix V V ℝ) : Prop :=
  (∀ i j, D.Adj i j → 0 < W i j) ∧ (∀ i j, ¬ D.Adj i j → W i j = 0)

/-- Characterization of `IsPositiveWeighting`. -/
@[simp] theorem isPositiveWeighting_iff {D : Digraph V} {W : Matrix V V ℝ} :
    IsPositiveWeighting D W ↔
      (∀ i j, D.Adj i j → 0 < W i j) ∧ (∀ i j, ¬ D.Adj i j → W i j = 0) :=
  Iff.rfl

/-- Entrywise nonnegativity of a positive edge weighting. -/
theorem IsPositiveWeighting.nonneg {D : Digraph V} {W : Matrix V V ℝ}
    (hW : IsPositiveWeighting D W) (i j : V) : 0 ≤ W i j := by
  by_cases hadj : D.Adj i j
  · exact (hW.1 i j hadj).le
  · simp [hW.2 i j hadj]

/-- The support digraph of a positive edge weighting equals `D`. -/
theorem IsPositiveWeighting.supportDigraph_eq {D : Digraph V} {W : Matrix V V ℝ}
    (hW : IsPositiveWeighting D W) : W.supportDigraph = D := by
  ext i j
  simp only [Matrix.supportDigraph_adj]
  refine ⟨fun hpos ↦ ?_, fun hadj ↦ hW.1 i j hadj⟩
  by_contra hnot
  linarith [hW.2 i j hnot]

/-- A digraph `D` has no dangling nodes if every vertex has at least one out-neighbor. -/
def HasNoDanglingNodes (D : Digraph V) : Prop :=
  ∀ i : V, ∃ j : V, D.Adj i j

/-- Characterization of `HasNoDanglingNodes`. -/
@[simp] theorem hasNoDanglingNodes_iff {D : Digraph V} :
    HasNoDanglingNodes D ↔ ∀ i : V, ∃ j : V, D.Adj i j :=
  Iff.rfl

/-- Every strongly connected digraph on a nontrivial vertex set has no dangling nodes. -/
theorem HasNoDanglingNodes.of_isStronglyConnected [Nontrivial V] {D : Digraph V}
    (hD : D.IsStronglyConnected) : HasNoDanglingNodes D := by
  intro i
  obtain ⟨j, hj⟩ := exists_ne i
  cases Relation.ReflTransGen.cases_head (hD i j) with
  | inl heq => exact (hj heq.symm).elim
  | inr h =>
    obtain ⟨k, hadj, _⟩ := h
    exact ⟨k, hadj⟩

/-- Every row of a positive edge weighting on a non-dangling finite digraph has strictly positive
row sum. -/
theorem IsPositiveWeighting.rowSum_pos_of_hasNoDanglingNodes [Fintype V] {D : Digraph V}
    {W : Matrix V V ℝ} (hW : IsPositiveWeighting D W) (hdang : HasNoDanglingNodes D) (i : V) :
    0 < ∑ k, W i k := by
  obtain ⟨j, hj⟩ := hdang i
  exact Finset.sum_pos' (fun k _ ↦ hW.nonneg i k) ⟨j, Finset.mem_univ j, hW.1 i j hj⟩

/-- The classical Google matrix `G(α, v) = α • P + (1 - α) • (1 ⊗ v)`. -/
noncomputable def googleMatrix (P : Matrix V V ℝ) (α : ℝ) (v : V → ℝ) : Matrix V V ℝ :=
  α • P + (1 - α) • Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) v

/-- Entry formula for `googleMatrix`. -/
@[simp] theorem googleMatrix_apply (P : Matrix V V ℝ) (α : ℝ) (v : V → ℝ) (i j : V) :
    googleMatrix P α v i j = α * P i j + (1 - α) * v j := by
  simp [googleMatrix, Matrix.vecMulVec_apply]

end GraphDefinitions

section SimplicesAndGraphs

variable {V : Type*} [Fintype V]

/-- Any finite vertex type whose open probability simplex `stdSimplexInterior V` is inhabited is
nonempty. -/
theorem nonempty_of_mem_stdSimplexInterior {v : V → ℝ} (hv : v ∈ stdSimplexInterior V) :
    Nonempty V := by
  rw [mem_stdSimplexInterior_iff] at hv
  by_contra h
  have hempty : IsEmpty V := not_nonempty_iff.mp h
  have hsum : ∑ i : V, v i = 0 := by rw [Finset.univ_eq_empty, Finset.sum_empty]
  linarith [hv.2]

/-- Row-normalized transition matrix `P i j = W i j / ∑ k, W i k`. -/
noncomputable def rowNormMatrix (W : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ W i j / ∑ k, W i k

/-- Entry formula for `rowNormMatrix`. -/
@[simp] theorem rowNormMatrix_apply (W : Matrix V V ℝ) (i j : V) :
    rowNormMatrix W i j = W i j / ∑ k, W i k := by
  simp [rowNormMatrix]

/-- When `W` is entrywise nonnegative with strictly positive row sums, `rowNormMatrix W` is
row-stochastic. -/
theorem rowNormMatrix_mem_rowStochastic [DecidableEq V] {W : Matrix V V ℝ}
    (hnonneg : ∀ i j, 0 ≤ W i j) (hrow : ∀ i, 0 < ∑ k, W i k) :
    rowNormMatrix W ∈ Matrix.rowStochastic ℝ V := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ div_nonneg (hnonneg i j) (hrow i).le, fun i ↦ ?_⟩
  simp only [rowNormMatrix_apply, ← Finset.sum_div]
  exact div_self (hrow i).ne'

/-- For a positive edge weighting `W` of a non-dangling finite digraph `D`, `rowNormMatrix W` is
row-stochastic. -/
theorem IsPositiveWeighting.rowNormMatrix_mem_rowStochastic_of_hasNoDanglingNodes [DecidableEq V]
    {D : Digraph V} {W : Matrix V V ℝ} (hW : IsPositiveWeighting D W)
    (hdang : HasNoDanglingNodes D) :
    rowNormMatrix W ∈ Matrix.rowStochastic ℝ V :=
  rowNormMatrix_mem_rowStochastic hW.nonneg (hW.rowSum_pos_of_hasNoDanglingNodes hdang)

/-- Unit-sum positive eigenvector centrality `Wᵀ *ᵥ c = W.perronRoot • c`. -/
def IsEigenvectorCentrality (W : Matrix V V ℝ) (c : V → ℝ) : Prop :=
  c ∈ stdSimplexInterior V ∧ Wᵀ *ᵥ c = W.perronRoot • c

/-- Characterization of `IsEigenvectorCentrality`. -/
@[simp] theorem isEigenvectorCentrality_iff {W : Matrix V V ℝ} {c : V → ℝ} :
    IsEigenvectorCentrality W c ↔ c ∈ stdSimplexInterior V ∧ Wᵀ *ᵥ c = W.perronRoot • c :=
  Iff.rfl

end SimplicesAndGraphs

section StandardPageRank

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma isUnit_det_of_isUnit {A : Matrix V V ℝ} (hu : IsUnit A) : IsUnit A.det :=
  (Matrix.isUnit_iff_isUnit_det A).mp hu

/-- For `P ∈ rowStochastic ℝ V`, `α ∈ [0, 1]`, and `v ∈ stdSimplexSet V`, `googleMatrix P α v` is
row-stochastic. -/
theorem googleMatrix_mem_rowStochastic {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {v : V → ℝ} (hv : v ∈ stdSimplexSet V) :
    googleMatrix P α v ∈ Matrix.rowStochastic ℝ V := by
  rw [mem_stdSimplexSet_iff] at hv
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [googleMatrix_apply]
    exact add_nonneg (mul_nonneg hα0 (hP.1 i j)) (mul_nonneg (sub_nonneg.mpr hα1) (hv.1 j))
  · simp only [googleMatrix_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      Matrix.sum_row_of_mem_rowStochastic hP i, hv.2]
    ring

/-- For `P ∈ rowStochastic ℝ V` and `α ∈ [0, 1)`, `perronRoot (α • P) < 1`. -/
theorem perronRoot_smul_lt_one_of_mem_rowStochastic {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (α • P).perronRoot < 1 := by
  cases isEmpty_or_nonempty V with
  | inl _ =>
    rw [Matrix.perronRoot_eq_zero_of_isEmpty]
    exact zero_lt_one
  | inr _ =>
    have hnonneg : ∀ i j, 0 ≤ (α • P) i j := fun i j ↦ mul_nonneg hα0 (hP.1 i j)
    have hpow : (α • P).perronRoot ^ 1 < 1 :=
      Matrix.perronRoot_lt_of_pow_rowSum_lt hnonneg Nat.one_pos fun i ↦ by
        simp only [pow_one, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
          Matrix.sum_row_of_mem_rowStochastic hP i, mul_one]
        exact hα1
    simpa [pow_one] using hpow

/-- For `P ∈ rowStochastic ℝ V` and `α ∈ [0, 1)`, `1 - α • P` is invertible. -/
theorem isUnit_one_sub_smul_rowStochastic {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IsUnit (1 - α • P) := by
  simpa only [one_smul] using Matrix.isUnit_smul_one_sub_of_perronRoot_lt
    (perronRoot_smul_lt_one_of_mem_rowStochastic hP hα0 hα1)

/-- For `P ∈ rowStochastic ℝ V` and `α ∈ [0, 1)`, `(1 - α • P)⁻¹` has nonnegative entries. -/
theorem inv_one_sub_smul_rowStochastic_nonneg {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (i j : V) :
    0 ≤ (1 - α • P)⁻¹ i j := by
  have h := Matrix.inv_smul_one_sub_nonneg_of_perronRoot_lt
    (fun r c ↦ mul_nonneg hα0 (hP.1 r c))
    (perronRoot_smul_lt_one_of_mem_rowStochastic hP hα0 hα1) i j
  rwa [one_smul] at h

/-- Each row of `(1 - α • P)⁻¹` sums to `(1 - α)⁻¹`. -/
theorem sum_row_inv_one_sub_smul_rowStochastic {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (i : V) :
    ∑ j, (1 - α • P)⁻¹ i j = (1 - α)⁻¹ := by
  have hu := isUnit_one_sub_smul_rowStochastic hP hα0 hα1
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.ne'
  have hmul : (1 - α • P) *ᵥ (fun _ ↦ (1 - α)⁻¹) = (fun _ ↦ (1 : ℝ)) := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, ← Finset.mul_sum,
      Matrix.sum_row_of_mem_rowStochastic hP r, mul_one]
    calc (1 - α)⁻¹ - α * (1 - α)⁻¹ = (1 - α) * (1 - α)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ h1α
  have hinv := congrArg ((1 - α • P)⁻¹ *ᵥ ·) hmul
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_of_isUnit hu),
    Matrix.one_mulVec] at hinv
  simpa [Matrix.mulVec, dotProduct] using (congrFun hinv i).symm

/-- Classical PageRank vector `πᵀ = (1 - α) vᵀ (1 - α P)⁻¹`. -/
noncomputable def pageRankVec (P : Matrix V V ℝ) (α : ℝ) (v : V → ℝ) : V → ℝ :=
  (1 - α) • (v ᵥ* (1 - α • P)⁻¹)

/-- Entry formula for `pageRankVec`. -/
theorem pageRankVec_apply (P : Matrix V V ℝ) (α : ℝ) (v : V → ℝ) (j : V) :
    pageRankVec P α v j = (1 - α) * ∑ i, v i * (1 - α • P)⁻¹ i j := by
  simp [pageRankVec, Matrix.vecMul, dotProduct]

/-- `pageRankVec P α v` satisfies the defining identity `πᵀ (1 - α P) = (1 - α) vᵀ`. -/
theorem pageRankVec_vecMul_one_sub {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (v : V → ℝ) :
    pageRankVec P α v ᵥ* (1 - α • P) = (1 - α) • v := by
  have hu := isUnit_one_sub_smul_rowStochastic hP hα0 hα1
  simp only [pageRankVec, Matrix.smul_vecMul, Matrix.vecMul_vecMul,
    Matrix.nonsing_inv_mul _ (isUnit_det_of_isUnit hu), Matrix.vecMul_one]

/-- `pageRankVec P α v` is a left eigenvector of `googleMatrix P α v` with eigenvalue `1`. -/
theorem pageRankVec_vecMul_googleMatrix {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {v : V → ℝ} (hv : ∑ i, v i = 1) :
    pageRankVec P α v ᵥ* googleMatrix P α v = pageRankVec P α v := by
  have hsub := pageRankVec_vecMul_one_sub hP hα0 hα1 v
  have hsum : ∑ i, pageRankVec P α v i = 1 := by
    simp only [pageRankVec_apply, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_row_inv_one_sub_smul_rowStochastic hP hα0 hα1,
      ← Finset.sum_mul, hv, one_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hα1.ne')]
  ext j
  have hsub_j := congrFun hsub j
  simp only [Matrix.vecMul, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply] at hsub_j
  simp only [Matrix.vecMul, dotProduct, googleMatrix_apply, mul_add]
  rw [Finset.sum_add_distrib]
  have h2 : ∑ i, pageRankVec P α v i * ((1 - α) * v j) = (1 - α) * v j := by
    rw [← Finset.sum_mul, hsum, one_mul]
  linarith

/-- Any vector `π` with `∑ i, π i = 1` and `π ᵥ* googleMatrix P α v = π` equals
`pageRankVec P α v`. -/
theorem pageRankVec_eq_of_vecMul_googleMatrix {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {v π : V → ℝ} (hπsum : ∑ i, π i = 1) (hπ : π ᵥ* googleMatrix P α v = π) :
    π = pageRankVec P α v := by
  have hu := isUnit_one_sub_smul_rowStochastic hP hα0 hα1
  have hsub : π ᵥ* (1 - α • P) = (1 - α) • v := by
    ext j
    have hj := congrFun hπ j
    simp only [Matrix.vecMul, dotProduct, googleMatrix_apply, mul_add, Finset.sum_add_distrib,
      ← Finset.sum_mul, hπsum, one_mul] at hj
    simp only [Matrix.vecMul, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply]
    linarith
  have hinv := congrArg (· ᵥ* (1 - α • P)⁻¹) hsub
  rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_det_of_isUnit hu),
    Matrix.vecMul_one] at hinv
  exact hinv.trans (by simp [pageRankVec, Matrix.smul_vecMul])

/-- For `v ∈ stdSimplexInterior V` and `α ∈ [0, 1)`,
`pageRankVec P α v ∈ stdSimplexInterior V`. -/
theorem pageRankVec_mem_stdSimplexInterior {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {v : V → ℝ} (hv : v ∈ stdSimplexInterior V) :
    pageRankVec P α v ∈ stdSimplexInterior V := by
  rw [mem_stdSimplexInterior_iff] at hv ⊢
  have hu := isUnit_one_sub_smul_rowStochastic hP hα0 hα1
  refine ⟨fun j ↦ ?_, ?_⟩
  · have h1α : 0 < 1 - α := sub_pos.mpr hα1
    rw [pageRankVec_apply]
    refine mul_pos h1α ?_
    have hdiag_pos : 0 < (1 - α • P)⁻¹ j j := by
      have hid := congrFun (congrFun (Matrix.mul_nonsing_inv (1 - α • P)
        (isUnit_det_of_isUnit hu)) j) j
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul, ↓reduceIte] at hid
      by_contra! hle
      have hnonneg := inv_one_sub_smul_rowStochastic_nonneg hP hα0 hα1 j j
      have hjj : (1 - α • P)⁻¹ j j = 0 := le_antisymm hle hnonneg
      have hsum_nonpos : ∑ k, ((if j = k then (1 : ℝ) else 0) - α * P j k) *
          (1 - α • P)⁻¹ k j ≤ 0 := by
        refine Finset.sum_nonpos fun k _ ↦ ?_
        by_cases hjk : j = k
        · subst hjk; simp [hjj]
        · simp only [hjk, ↓reduceIte, zero_sub, neg_mul, Left.neg_nonpos_iff]
          exact mul_nonneg (mul_nonneg hα0 (hP.1 j k))
            (inv_one_sub_smul_rowStochastic_nonneg hP hα0 hα1 k j)
      linarith
    exact Finset.sum_pos'
      (fun i _ ↦ mul_nonneg (hv.1 i).le (inv_one_sub_smul_rowStochastic_nonneg hP hα0 hα1 i j))
      ⟨j, Finset.mem_univ j, mul_pos (hv.1 j) hdiag_pos⟩
  · simp only [pageRankVec_apply, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_row_inv_one_sub_smul_rowStochastic hP hα0 hα1,
      ← Finset.sum_mul, hv.2, one_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hα1.ne')]

/-- Unique existence of the positive unit-sum stationary PageRank distribution for
`googleMatrix P α v` (Eq. (3), `content_PRcontrol.tex:113`). -/
theorem existsUnique_pageRankVec_vecMul_googleMatrix {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {v : V → ℝ} (hv : v ∈ stdSimplexInterior V) :
    ∃! π : V → ℝ, π ∈ stdSimplexInterior V ∧ π ᵥ* googleMatrix P α v = π := by
  refine ⟨pageRankVec P α v,
    ⟨pageRankVec_mem_stdSimplexInterior hP hα0 hα1 hv,
      pageRankVec_vecMul_googleMatrix hP hα0 hα1 (mem_stdSimplexInterior_iff.mp hv).2⟩,
    fun π' ⟨hmem', hstat'⟩ ↦
      pageRankVec_eq_of_vecMul_googleMatrix hP hα0 hα1
        (mem_stdSimplexInterior_iff.mp hmem').2 hstat'⟩

/-- Power-series expansion `pageRankVec P α v = ∑' k, ((1 - α) * α ^ k) • (v ᵥ* P ^ k)`
(Eq. (4), `content_PRcontrol.tex:122`). -/
theorem pageRankVec_hasSum {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (v : V → ℝ) :
    HasSum (fun k : ℕ ↦ ((1 - α) * α ^ k) • (v ᵥ* P ^ k)) (pageRankVec P α v) := by
  have hρ := perronRoot_smul_lt_one_of_mem_rowStochastic hP hα0 hα1
  have hsum := Matrix.hasSum_inv_pow_smul_pow_of_perronRoot_lt (by simpa using hρ)
  simp only [inv_one, one_pow, one_smul, smul_pow] at hsum
  have hsum_ij : ∀ i j, HasSum (fun k : ℕ ↦ α ^ k * (P ^ k) i j) ((1 - α • P)⁻¹ i j) := by
    intro i j
    have hij := Pi.hasSum.mp (Pi.hasSum.mp hsum i) j
    simpa only [Matrix.smul_apply, smul_eq_mul] using hij
  have hvec : HasSum (fun k : ℕ ↦ v ᵥ* ((α ^ k) • P ^ k)) (v ᵥ* (1 - α • P)⁻¹) := by
    rw [Pi.hasSum]
    intro j
    simp only [Matrix.vecMul, dotProduct, Matrix.smul_apply, smul_eq_mul]
    refine hasSum_sum fun i _ ↦ ?_
    simpa [mul_left_comm] using (hsum_ij i j).mul_left (v i)
  have hscaled := hvec.const_smul (1 - α)
  convert hscaled using 1
  · ext k j
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul_smul, mul_assoc]
  · rfl

end StandardPageRank

section NodeDependentPageRank

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The node-dependent restart Google matrix `A P + (I - A) (1 ⊗ w)`
(Eq. (5), `content_PRcontrol.tex:135`). -/
noncomputable def ndrGoogleMatrix (P : Matrix V V ℝ) (α : V → ℝ) (w : V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal α * P + (1 - Matrix.diagonal α) * Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) w

/-- Entry formula for `ndrGoogleMatrix`. -/
@[simp] theorem ndrGoogleMatrix_apply (P : Matrix V V ℝ) (α : V → ℝ) (w : V → ℝ) (i j : V) :
    ndrGoogleMatrix P α w i j = α i * P i j + (1 - α i) * w j := by
  simp only [ndrGoogleMatrix, Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_mul]
  ring

/-- Constant node-dependent damping recovers `googleMatrix`. -/
theorem ndrGoogleMatrix_const (P : Matrix V V ℝ) (α : ℝ) (w : V → ℝ) :
    ndrGoogleMatrix P (fun _ ↦ α) w = googleMatrix P α w := by
  ext i j
  simp [ndrGoogleMatrix_apply, googleMatrix_apply]

/-- For `P ∈ rowStochastic ℝ V`, `α i ∈ [0, 1]`, and `w ∈ stdSimplexSet V`, `ndrGoogleMatrix P α w`
is row-stochastic. -/
theorem ndrGoogleMatrix_mem_rowStochastic {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    {α : V → ℝ} (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∀ i, α i ≤ 1)
    {w : V → ℝ} (hw : w ∈ stdSimplexSet V) :
    ndrGoogleMatrix P α w ∈ Matrix.rowStochastic ℝ V := by
  rw [mem_stdSimplexSet_iff] at hw
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [ndrGoogleMatrix_apply]
    exact add_nonneg (mul_nonneg (hα0 i) (hP.1 i j)) (mul_nonneg (sub_nonneg.mpr (hα1 i)) (hw.1 j))
  · simp only [ndrGoogleMatrix_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      Matrix.sum_row_of_mem_rowStochastic hP i, hw.2]
    ring

/-- `1 - Matrix.diagonal α * P` is strictly row-diagonally dominant whenever `P` is
row-stochastic and `α i ∈ (0, 1)`. -/
theorem isStrictlyRowDiagDominant_one_sub_diagonal_mul {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α : V → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1) :
    (1 - Matrix.diagonal α * P).IsStrictlyRowDiagDominant := by
  rw [Matrix.isStrictlyRowDiagDominant_iff]
  intro i
  have hrow_i : ∑ k, P i k = 1 := Matrix.sum_row_of_mem_rowStochastic hP i
  have hpii_le : P i i ≤ 1 := Matrix.le_one_of_mem_rowStochastic hP
  have hdiag_pos : 0 < 1 - α i * P i i := by nlinarith [hα0 i, hα1 i]
  have hdiag_norm : ‖(1 - Matrix.diagonal α * P) i i‖ = 1 - α i * P i i := by
    simp [Real.norm_of_nonneg hdiag_pos.le]
  rw [hdiag_norm]
  simp only [Matrix.offDiagRowSum_def, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hoff_eq : ∑ j ∈ Finset.univ.erase i, ‖(if i = j then (1 : ℝ) else 0) - α i * P i j‖ =
      α i * ∑ j ∈ Finset.univ.erase i, P i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp only [hij, ↓reduceIte, zero_sub, norm_neg,
      Real.norm_of_nonneg (mul_nonneg (hα0 i).le (hP.1 i j))]
  rw [hoff_eq]
  have hsplit : ∑ j ∈ Finset.univ.erase i, P i j = 1 - P i i := by
    have := Finset.add_sum_erase Finset.univ (fun j ↦ P i j) (Finset.mem_univ i)
    linarith
  rw [hsplit]
  nlinarith [hα1 i]

/-- `1 - Matrix.diagonal α * P` is invertible. -/
theorem isUnit_one_sub_diagonal_mul {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α : V → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1) :
    IsUnit (1 - Matrix.diagonal α * P) :=
  (isStrictlyRowDiagDominant_one_sub_diagonal_mul hP hα0 hα1).isUnit

/-- `perronRoot (Matrix.diagonal α * P) < 1`. -/
theorem perronRoot_diagonal_mul_lt_one {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α : V → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1) :
    (Matrix.diagonal α * P).perronRoot < 1 := by
  cases isEmpty_or_nonempty V with
  | inl _ =>
    rw [Matrix.perronRoot_eq_zero_of_isEmpty]
    exact zero_lt_one
  | inr _ =>
    have hnonneg : ∀ i j, 0 ≤ (Matrix.diagonal α * P) i j := fun i j ↦ by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      exact mul_nonneg (hα0 i).le (hP.1 i j)
    have hpow : (Matrix.diagonal α * P).perronRoot ^ 1 < 1 :=
      Matrix.perronRoot_lt_of_pow_rowSum_lt hnonneg Nat.one_pos fun i ↦ by
        simp only [pow_one, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
          Matrix.sum_row_of_mem_rowStochastic hP i, mul_one]
        exact hα1 i
    simpa [pow_one] using hpow

/-- `(1 - Matrix.diagonal α * P)⁻¹` has nonnegative entries. -/
theorem inv_one_sub_diagonal_mul_nonneg {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α : V → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1)
    (i j : V) : 0 ≤ (1 - Matrix.diagonal α * P)⁻¹ i j := by
  have hnonneg : ∀ r c, 0 ≤ (Matrix.diagonal α * P) r c := fun r c ↦ by
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    exact mul_nonneg (hα0 r).le (hP.1 r c)
  simpa only [one_smul] using Matrix.inv_smul_one_sub_nonneg_of_perronRoot_lt hnonneg
    (perronRoot_diagonal_mul_lt_one hP hα0 hα1) i j

/-- Unnormalized node-dependent restart PageRank vector `wᵀ (1 - A P)⁻¹`. -/
noncomputable def unnormNdrPageRankVec (P : Matrix V V ℝ) (α : V → ℝ) (w : V → ℝ) : V → ℝ :=
  w ᵥ* (1 - Matrix.diagonal α * P)⁻¹

/-- Definitional expansion of `unnormNdrPageRankVec`. -/
theorem unnormNdrPageRankVec_def (P : Matrix V V ℝ) (α : V → ℝ) (w : V → ℝ) :
    unnormNdrPageRankVec P α w = w ᵥ* (1 - Matrix.diagonal α * P)⁻¹ := by
  simp [unnormNdrPageRankVec]

/-- Entry formula for `unnormNdrPageRankVec`. -/
@[simp] theorem unnormNdrPageRankVec_apply (P : Matrix V V ℝ) (α : V → ℝ) (w : V → ℝ) (j : V) :
    unnormNdrPageRankVec P α w j = ∑ i, w i * (1 - Matrix.diagonal α * P)⁻¹ i j := by
  simp [unnormNdrPageRankVec, Matrix.vecMul, dotProduct]

/-- Normalizing total mass `γ = ∑ i, (wᵀ (1 - A P)⁻¹)_i`. -/
noncomputable def ndrNormFactor (P : Matrix V V ℝ) (α : V → ℝ) (w : V → ℝ) : ℝ :=
  ∑ i, unnormNdrPageRankVec P α w i

/-- Definitional expansion of `ndrNormFactor`. -/
theorem ndrNormFactor_def (P : Matrix V V ℝ) (α : V → ℝ) (w : V → ℝ) :
    ndrNormFactor P α w = ∑ i, unnormNdrPageRankVec P α w i := by
  simp [ndrNormFactor]

/-- Normalized node-dependent restart PageRank vector `π_NPR(α, w)`
(Eq. (5), `content_PRcontrol.tex:135`). -/
noncomputable def ndrPageRankVec (P : Matrix V V ℝ) (α : V → ℝ) (w : V → ℝ) : V → ℝ :=
  (ndrNormFactor P α w)⁻¹ • unnormNdrPageRankVec P α w

/-- Definitional expansion of `ndrPageRankVec`. -/
theorem ndrPageRankVec_def (P : Matrix V V ℝ) (α : V → ℝ) (w : V → ℝ) :
    ndrPageRankVec P α w = (ndrNormFactor P α w)⁻¹ • unnormNdrPageRankVec P α w := by
  simp [ndrPageRankVec]

/-- Entry formula for `ndrPageRankVec`. -/
@[simp] theorem ndrPageRankVec_apply (P : Matrix V V ℝ) (α : V → ℝ) (w : V → ℝ) (j : V) :
    ndrPageRankVec P α w j =
      (ndrNormFactor P α w)⁻¹ * ∑ i, w i * (1 - Matrix.diagonal α * P)⁻¹ i j := by
  simp [ndrPageRankVec]

/-- Each diagonal entry of `(1 - Matrix.diagonal α * P)⁻¹` is strictly positive. -/
theorem diag_inv_one_sub_diagonal_mul_pos {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α : V → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1)
    (j : V) : 0 < (1 - Matrix.diagonal α * P)⁻¹ j j := by
  have hu := isUnit_one_sub_diagonal_mul hP hα0 hα1
  have hid := congrFun (congrFun (Matrix.mul_nonsing_inv (1 - Matrix.diagonal α * P)
    (isUnit_det_of_isUnit hu)) j) j
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hid
  by_contra! hle
  have hjj : (1 - Matrix.diagonal α * P)⁻¹ j j = 0 :=
    le_antisymm hle (inv_one_sub_diagonal_mul_nonneg hP hα0 hα1 j j)
  have hsum_nonpos : ∑ k, ((if j = k then (1 : ℝ) else 0) - α j * P j k) *
      (1 - Matrix.diagonal α * P)⁻¹ k j ≤ 0 := by
    refine Finset.sum_nonpos fun k _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk; simp [hjj]
    · simp only [hjk, ↓reduceIte, zero_sub, neg_mul, Left.neg_nonpos_iff]
      exact mul_nonneg (mul_nonneg (hα0 j).le (hP.1 j k))
        (inv_one_sub_diagonal_mul_nonneg hP hα0 hα1 k j)
  linarith

/-- For `w ∈ stdSimplexInterior V`, `ndrNormFactor P α w > 0`. -/
theorem ndrNormFactor_pos {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    {α : V → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1)
    {w : V → ℝ} (hw : w ∈ stdSimplexInterior V) : 0 < ndrNormFactor P α w := by
  obtain ⟨i₀⟩ := nonempty_of_mem_stdSimplexInterior hw
  rw [mem_stdSimplexInterior_iff] at hw
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · simp only [unnormNdrPageRankVec, Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hw.1 i).le (inv_one_sub_diagonal_mul_nonneg hP hα0 hα1 i j)
  · simp only [unnormNdrPageRankVec, Matrix.vecMul, dotProduct]
    exact Finset.sum_pos'
      (fun i _ ↦ mul_nonneg (hw.1 i).le (inv_one_sub_diagonal_mul_nonneg hP hα0 hα1 i i₀))
      ⟨i₀, Finset.mem_univ i₀,
        mul_pos (hw.1 i₀) (diag_inv_one_sub_diagonal_mul_pos hP hα0 hα1 i₀)⟩

/-- For `w ∈ stdSimplexInterior V`, `ndrPageRankVec P α w ∈ stdSimplexInterior V`. -/
theorem ndrPageRankVec_mem_stdSimplexInterior {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α : V → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1)
    {w : V → ℝ} (hw : w ∈ stdSimplexInterior V) :
    ndrPageRankVec P α w ∈ stdSimplexInterior V := by
  have hγ := ndrNormFactor_pos hP hα0 hα1 hw
  rw [mem_stdSimplexInterior_iff] at hw ⊢
  refine ⟨fun j ↦ mul_pos (inv_pos.mpr hγ) ?_, ?_⟩
  · simp only [unnormNdrPageRankVec, Matrix.vecMul, dotProduct]
    exact Finset.sum_pos'
      (fun i _ ↦ mul_nonneg (hw.1 i).le (inv_one_sub_diagonal_mul_nonneg hP hα0 hα1 i j))
      ⟨j, Finset.mem_univ j, mul_pos (hw.1 j) (diag_inv_one_sub_diagonal_mul_pos hP hα0 hα1 j)⟩
  · simp only [ndrPageRankVec, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hγ.ne'

private lemma diagonal_mul_apply (α : V → ℝ) (P : Matrix V V ℝ) (i j : V) :
    (Matrix.diagonal α * P) i j = α i * P i j := by
  simp [Matrix.mul_apply, Matrix.diagonal_apply]

/-- `ndrPageRankVec P α w` is a left eigenvector of `ndrGoogleMatrix P α w` with eigenvalue `1`. -/
theorem ndrPageRankVec_vecMul_ndrGoogleMatrix {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α : V → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1)
    {w : V → ℝ} (hw : w ∈ stdSimplexInterior V) :
    ndrPageRankVec P α w ᵥ* ndrGoogleMatrix P α w = ndrPageRankVec P α w := by
  have hu := isUnit_one_sub_diagonal_mul hP hα0 hα1
  have hw' := (mem_stdSimplexInterior_iff.mp hw).2
  have hsub : ndrPageRankVec P α w ᵥ* (1 - Matrix.diagonal α * P) =
      (ndrNormFactor P α w)⁻¹ • w := by
    simp only [ndrPageRankVec, unnormNdrPageRankVec, Matrix.smul_vecMul, Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul _ (isUnit_det_of_isUnit hu), Matrix.vecMul_one]
  have hdot : ∑ i, ndrPageRankVec P α w i * (1 - α i) = (ndrNormFactor P α w)⁻¹ := by
    have h1 := congrArg (· ⬝ᵥ (fun _ ↦ (1 : ℝ))) hsub
    simp only [dotProduct, Matrix.vecMul, Matrix.sub_apply, Matrix.one_apply, diagonal_mul_apply,
      Pi.smul_apply, smul_eq_mul, mul_one] at h1
    have hleft : ∑ j, ∑ i, ndrPageRankVec P α w i * ((if i = j then 1 else 0) - α i * P i j) =
        ∑ i, ndrPageRankVec P α w i * (1 - α i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        mul_one, ← Finset.mul_sum, Matrix.sum_row_of_mem_rowStochastic hP i]
    rw [hleft, ← Finset.mul_sum, hw', mul_one] at h1
    exact h1
  ext j
  have hsub_j := congrFun hsub j
  simp only [Matrix.vecMul, dotProduct, Matrix.sub_apply, Matrix.one_apply, diagonal_mul_apply,
    mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at hsub_j
  simp only [Matrix.vecMul, dotProduct, ndrGoogleMatrix_apply, mul_add]
  rw [Finset.sum_add_distrib]
  have h2 : ∑ i, ndrPageRankVec P α w i * ((1 - α i) * w j) = (ndrNormFactor P α w)⁻¹ * w j := by
    calc ∑ i, ndrPageRankVec P α w i * ((1 - α i) * w j)
        = (∑ i, ndrPageRankVec P α w i * (1 - α i)) * w j := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (ndrNormFactor P α w)⁻¹ * w j := by rw [hdot]
  linarith

/-- Any vector `π` with `∑ i, π i = 1` and `π ᵥ* ndrGoogleMatrix P α w = π` equals
`ndrPageRankVec P α w`. -/
theorem ndrPageRankVec_eq_of_vecMul_ndrGoogleMatrix {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α : V → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1)
    {w π : V → ℝ} (hπsum : ∑ i, π i = 1) (hπ : π ᵥ* ndrGoogleMatrix P α w = π) :
    π = ndrPageRankVec P α w := by
  have hu := isUnit_one_sub_diagonal_mul hP hα0 hα1
  set c := ∑ i, π i * (1 - α i)
  have hsub : π ᵥ* (1 - Matrix.diagonal α * P) = c • w := by
    ext j
    have hj := congrFun hπ j
    simp only [Matrix.vecMul, dotProduct, ndrGoogleMatrix_apply, mul_add,
      Finset.sum_add_distrib] at hj
    have h2 : ∑ i, π i * ((1 - α i) * w j) = c * w j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [Matrix.vecMul, dotProduct, Matrix.sub_apply, Matrix.one_apply, diagonal_mul_apply,
      mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    linarith
  have hinv := congrArg (· ᵥ* (1 - Matrix.diagonal α * P)⁻¹) hsub
  rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_det_of_isUnit hu), Matrix.vecMul_one,
    Matrix.smul_vecMul] at hinv
  have hsum_inv : 1 = c * ndrNormFactor P α w := by
    calc (1 : ℝ) = ∑ j, π j := hπsum.symm
      _ = ∑ j, (c • unnormNdrPageRankVec P α w) j := by simp [hinv, unnormNdrPageRankVec]
      _ = c * ndrNormFactor P α w := by
          simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ndrNormFactor]
  have hc : c = (ndrNormFactor P α w)⁻¹ := eq_inv_of_mul_eq_one_left hsum_inv.symm
  rw [hinv, hc]; rfl

/-- Unique existence of the positive unit-sum stationary distribution of `ndrGoogleMatrix P α w`
(Eq. (5), `content_PRcontrol.tex:135`). -/
theorem existsUnique_ndrPageRankVec_vecMul_ndrGoogleMatrix {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α : V → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1)
    {w : V → ℝ} (hw : w ∈ stdSimplexInterior V) :
    ∃! π : V → ℝ, π ∈ stdSimplexInterior V ∧ π ᵥ* ndrGoogleMatrix P α w = π :=
  ⟨ndrPageRankVec P α w,
    ⟨ndrPageRankVec_mem_stdSimplexInterior hP hα0 hα1 hw,
      ndrPageRankVec_vecMul_ndrGoogleMatrix hP hα0 hα1 hw⟩,
    fun _ ⟨hmem', hstat'⟩ ↦
      ndrPageRankVec_eq_of_vecMul_ndrGoogleMatrix hP hα0 hα1
        (mem_stdSimplexInterior_iff.mp hmem').2 hstat'⟩

/-- Constant node-dependent damping recovers `pageRankVec` when `w ∈ stdSimplexInterior V`. -/
theorem ndrPageRankVec_const {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {w : V → ℝ} (hw : w ∈ stdSimplexInterior V) :
    ndrPageRankVec P (fun _ ↦ α) w = pageRankVec P α w := by
  have hstat : pageRankVec P α w ᵥ* ndrGoogleMatrix P (fun _ ↦ α) w = pageRankVec P α w := by
    rw [ndrGoogleMatrix_const]
    exact pageRankVec_vecMul_googleMatrix hP hα0.le hα1 (mem_stdSimplexInterior_iff.mp hw).2
  exact (ndrPageRankVec_eq_of_vecMul_ndrGoogleMatrix hP (fun _ ↦ hα0) (fun _ ↦ hα1)
    (mem_stdSimplexInterior_iff.mp
      (pageRankVec_mem_stdSimplexInterior hP hα0.le hα1 hw)).2 hstat).symm

end NodeDependentPageRank

section MatrixPageRankAndRankings

/-- The personalization-matrix Google matrix `α • P + (1 - α) • M`
(Eq. (6), `content_PRcontrol.tex:150`). -/
noncomputable def mprGoogleMatrix {V : Type*} (P : Matrix V V ℝ) (α : ℝ)
    (M : Matrix V V ℝ) : Matrix V V ℝ :=
  α • P + (1 - α) • M

/-- Entry formula for `mprGoogleMatrix`. -/
@[simp] theorem mprGoogleMatrix_apply {V : Type*} (P : Matrix V V ℝ) (α : ℝ)
    (M : Matrix V V ℝ) (i j : V) :
    mprGoogleMatrix P α M i j = α * P i j + (1 - α) * M i j := by
  simp [mprGoogleMatrix]

/-- For row-stochastic `P, M` and `α ∈ [0, 1]`, `mprGoogleMatrix P α M` is row-stochastic. -/
theorem mprGoogleMatrix_mem_rowStochastic {V : Type*} [Fintype V] [DecidableEq V]
    {P M : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V) (hM : M ∈ Matrix.rowStochastic ℝ V)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    mprGoogleMatrix P α M ∈ Matrix.rowStochastic ℝ V := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ add_nonneg (mul_nonneg hα0 (hP.1 i j))
      (mul_nonneg (sub_nonneg.mpr hα1) (hM.1 i j)), fun i ↦ ?_⟩
  simp only [mprGoogleMatrix_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    Matrix.sum_row_of_mem_rowStochastic hP i, Matrix.sum_row_of_mem_rowStochastic hM i]
  ring

/-- A score vector `π : V → ℝ` realizes a strict ranking `σ : V ≃ Fin (Fintype.card V)` iff
`σ i < σ j ↔ π i < π j`. -/
def RealizesStrictOrder {V : Type*} [Fintype V] (σ : V ≃ Fin (Fintype.card V))
    (π : V → ℝ) : Prop :=
  ∀ i j, σ i < σ j ↔ π i < π j

/-- Characterization of `RealizesStrictOrder`. -/
@[simp] theorem realizesStrictOrder_iff {V : Type*} [Fintype V]
    {σ : V ≃ Fin (Fintype.card V)} {π : V → ℝ} :
    RealizesStrictOrder σ π ↔ ∀ i j, σ i < σ j ↔ π i < π j :=
  Iff.rfl

/-- Strict linear-order realization in terms of canonical `Order.RepresentsTotalPreorder`. -/
theorem realizesStrictOrder_iff_representsTotalPreorder {V : Type*} [Fintype V]
    {σ : V ≃ Fin (Fintype.card V)} {π : V → ℝ} :
    RealizesStrictOrder σ π ↔ RepresentsTotalPreorder (fun i j ↦ σ i ≤ σ j) π := by
  rw [realizesStrictOrder_iff, representsTotalPreorder_iff]
  constructor
  · intro h i j
    rw [← not_lt, ← not_lt]
    exact not_congr (h j i)
  · intro h i j
    rw [← not_le, ← not_le]
    exact not_congr (h j i)

end MatrixPageRankAndRankings

end

end Papers.arxiv_2503_19927
