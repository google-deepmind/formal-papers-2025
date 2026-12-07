module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sixtus Dakurah, "Topologically Invariant
   Permutation Test", arXiv:2511.06153 (v2), https://arxiv.org/abs/2511.06153v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06153.Defs
public import Papers.arxiv_2511_06153.SimplicialGraphHomology
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Combinatorial Hodge Laplacian, Eigenbasis, and Matrix Representations (`arXiv:2511.06153v2`)

Formalization of the simplicial Hodge Laplacian `L_k`, its self-adjointness, positivity,
orthonormal eigenbasis decomposition (`Eq. (8)`, `Eq. (11)`), matrix representations in terms of
simplicial boundary matrices `L_k = B_{k+1} B_{k+1}^T + B_k^T B_k` (`Eq. (9)`), and identification
with the graph Laplacian `L_0 = D - A` on `graphComplex G` from Section 2.2
(`draft.article.tex:174-200`) of Sixtus Dakurah, *Topologically Invariant Permutation Test*
(`arXiv:2511.06153v2`), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_06153.hodgeLaplacian_isSelfAdjoint`,
  `Papers.arxiv_2511_06153.hodgeLaplacian_isPositive`,
  `Papers.arxiv_2511_06153.hodgeLaplacian_zero_eq`,
  `Papers.arxiv_2511_06153.hodgeLaplacian_succ_of_isEmpty`,
  `Papers.arxiv_2511_06153.hodgeLaplacian_one_of_isEmpty`,
  `Papers.arxiv_2511_06153.exists_hodge_eigenbasis`: self-adjointness, positivity, boundary
  cases, and orthonormal spectral decomposition of the weighted simplicial Hodge Laplacian `L_k`.
- `Papers.arxiv_2511_06153.weightedBoundary_unit_inner_hilbertBasis`,
  `Papers.arxiv_2511_06153.hodgeLaplacian_zero_matrix_eq`,
  `Papers.arxiv_2511_06153.hodgeLaplacian_succ_matrix_eq`,
  `Papers.arxiv_2511_06153.hodgeLaplacian_one_graphComplex_matrix_eq`: matrix entries of the
  unit-weight boundary and Hodge Laplacian operators in the standard cell orthonormal basis
  `L_k = B_{k+1} B_{k+1}^T + B_k^T B_k`.
- `Papers.arxiv_2511_06153.boundaryMatrix_mul_transpose_graphComplex_eq_lapMatrix`,
  `Papers.arxiv_2511_06153.hodgeLaplacian_zero_graphComplex_matrix_eq_lapMatrix`: identification
  of `B_0 B_0^T` and `L_0` on `graphComplex G` with the graph Laplacian `G.lapMatrix ℝ = D - A`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_06153

open AbstractSimplicialComplex SimpleGraph
open scoped InnerProductSpace Matrix

/-! ### 1. Hodge Laplacian and Spectral Decomposition -/

section HodgeSpectrum

variable {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)] {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
  (hw : K.IsPositiveSimplicialWeight w)

/-- The `k`-th Hodge Laplacian `L_k = ∂_{k+1} ∂_{k+1}^* + ∂_k^* ∂_k` is self-adjoint on
`K.HilbertChain k`. -/
theorem hodgeLaplacian_isSelfAdjoint (k : ℕ) : IsSelfAdjoint (K.hodgeLaplacian hw k) :=
  K.isSelfAdjoint_hodgeLaplacian hw k

/-- The `k`-th Hodge Laplacian `L_k` is a positive operator on `K.HilbertChain k`. -/
theorem hodgeLaplacian_isPositive (k : ℕ) : (K.hodgeLaplacian hw k).IsPositive :=
  K.isPositive_hodgeLaplacian hw k

/-- In degree `0`, the Hodge Laplacian reduces to the up-Laplacian `∂_0 ∘ ∂_0^*`. -/
theorem hodgeLaplacian_zero_eq :
    K.hodgeLaplacian hw 0 =
      K.weightedBoundary hw 0 ∘L ContinuousLinearMap.adjoint (K.weightedBoundary hw 0) :=
  K.hodgeLaplacian_zero hw

/-- When `K` has no `(k + 2)`-cells, the `(k + 1)`-st Hodge Laplacian reduces to the
down-Laplacian `∂_k^* ∘ ∂_k`. -/
theorem hodgeLaplacian_succ_of_isEmpty (k : ℕ) [IsEmpty (K.RealizationCell (k + 2))] :
    K.hodgeLaplacian hw (k + 1) =
      ContinuousLinearMap.adjoint (K.weightedBoundary hw k) ∘L K.weightedBoundary hw k := by
  have hb : K.weightedBoundary hw (k + 1) = 0 := by
    ext x c
    have hx : x = 0 := by
      ext d
      exact IsEmpty.elim ‹_› d
    simp [hx]
  rw [K.hodgeLaplacian_succ hw k, hb, map_zero, ContinuousLinearMap.zero_comp, zero_add]

/-- On a 1-dimensional complex (no `2`-cells), the `1`-st Hodge Laplacian equals `∂_0^* ∘ ∂_0`. -/
theorem hodgeLaplacian_one_of_isEmpty [IsEmpty (K.RealizationCell 2)] :
    K.hodgeLaplacian hw 1 =
      ContinuousLinearMap.adjoint (K.weightedBoundary hw 0) ∘L K.weightedBoundary hw 0 :=
  hodgeLaplacian_succ_of_isEmpty K hw 0

/-- Existence of an orthonormal eigenbasis `{u_j}` of `K.HilbertChain k` for `K.hodgeLaplacian hw k`
with nonnegative real eigenvalues `λ_j ≥ 0`. -/
theorem exists_hodge_eigenbasis (k : ℕ) :
    ∃ (u : OrthonormalBasis (Fin (Module.finrank ℝ (K.HilbertChain k))) ℝ (K.HilbertChain k))
      (lam : Fin (Module.finrank ℝ (K.HilbertChain k)) → ℝ),
      (∀ j, 0 ≤ lam j) ∧ ∀ j, K.hodgeLaplacian hw k (u j) = lam j • u j := by
  let L := K.hodgeLaplacian hw k
  have hpos : (L : K.HilbertChain k →ₗ[ℝ] K.HilbertChain k).IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff L).mpr (K.isPositive_hodgeLaplacian hw k)
  refine ⟨hpos.isSymmetric.eigenvectorBasis rfl, hpos.isSymmetric.eigenvalues rfl, ?_, ?_⟩
  · intro j
    exact hpos.nonneg_eigenvalues rfl j
  · intro j
    exact hpos.isSymmetric.apply_eigenvectorBasis rfl j

end HodgeSpectrum

/-! ### 2. Matrix Representations `L_k = B_{k+1} B_{k+1}^T + B_k^T B_k` (`Eq. (9)`) -/

section MatrixEquivalence

variable {V : Type*} [LinearOrder V]

/-- In the standard cell orthonormal basis `{e_c}`, the matrix of the unit-weight simplicial
boundary operator `∂_k^{(1)}` coincides with the simplicial boundary matrix `B_k` (`Eq. (10)`). -/
theorem weightedBoundary_unit_inner_hilbertBasis (K : AbstractSimplicialComplex V)
    [Finite (TauCeti.SetLike.Face K)] (k : ℕ) (d : K.RealizationCell k)
    (c : K.RealizationCell (k + 1)) :
    ⟪K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k
        (K.hilbertBasis (k + 1) c), K.hilbertBasis k d⟫_ℝ =
      boundaryMatrix K k d c := by
  classical
  rw [K.inner_hilbertBasis_right,
    K.weightedBoundary_hilbertBasis K.isPositiveSimplicialWeight_unitSimplicialWeight k c,
    lp.coeFn_sum, Finset.sum_apply]
  by_cases hsub : d.1.1 ⊆ c.1.1
  · obtain ⟨j, rfl⟩ := exists_face_eq_of_subset K k d c hsub
    rw [boundaryMatrix_apply_face, Finset.sum_eq_single j]
    · simp [smul_eq_mul]
    · intro i _ hij
      have hne : c.face j ≠ c.face i := fun h ↦ hij (c.face_injective h.symm)
      simp [hne]
    · simp
  · rw [boundaryMatrix_apply_of_not_subset K k d c hsub, Finset.sum_eq_zero]
    intro j _
    have hne : d ≠ c.face j := fun h ↦ hsub (h ▸ c.face_val_subset j)
    simp [hne]

private theorem inner_hilbertChain_eq_sum (K : AbstractSimplicialComplex V) (m : ℕ)
    [Fintype (K.RealizationCell m)] (x y : K.HilbertChain m) :
    ⟪x, y⟫_ℝ = ∑ a : K.RealizationCell m, ⟪x, K.hilbertBasis m a⟫_ℝ * ⟪y,
      K.hilbertBasis m a⟫_ℝ := by
  rw [lp.inner_eq_tsum, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [K.inner_hilbertBasis_right m x a, K.inner_hilbertBasis_right m y a]
  exact mul_comm (y a) (x a)

private theorem upLaplacian_unit_inner_hilbertBasis (K : AbstractSimplicialComplex V)
    [Finite (TauCeti.SetLike.Face K)] (m : ℕ) [Fintype (K.RealizationCell (m + 1))]
    (d₁ d₂ : K.RealizationCell m) :
    ⟪(K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight m ∘L
        ContinuousLinearMap.adjoint
          (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight m))
        (K.hilbertBasis m d₂), K.hilbertBasis m d₁⟫_ℝ =
      (boundaryMatrix K m * (boundaryMatrix K m)ᵀ) d₁ d₂ := by
  let B := K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight m
  change ⟪B (ContinuousLinearMap.adjoint B (K.hilbertBasis m d₂)), K.hilbertBasis m d₁⟫_ℝ = _
  rw [← ContinuousLinearMap.adjoint_inner_right,
    inner_hilbertChain_eq_sum K (m + 1), Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h1 : ⟪K.hilbertBasis m d₁, B (K.hilbertBasis (m + 1) c)⟫_ℝ = boundaryMatrix K m d₁ c := by
    rw [real_inner_comm]
    exact weightedBoundary_unit_inner_hilbertBasis K m d₁ c
  have h2 : ⟪K.hilbertBasis m d₂, B (K.hilbertBasis (m + 1) c)⟫_ℝ = boundaryMatrix K m d₂ c := by
    rw [real_inner_comm]
    exact weightedBoundary_unit_inner_hilbertBasis K m d₂ c
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, h1, h2,
    Matrix.transpose_apply, mul_comm]

private theorem downLaplacian_unit_inner_hilbertBasis (K : AbstractSimplicialComplex V)
    [Finite (TauCeti.SetLike.Face K)] (k : ℕ) [Fintype (K.RealizationCell k)]
    (c₁ c₂ : K.RealizationCell (k + 1)) :
    ⟪(ContinuousLinearMap.adjoint
          (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k) ∘L
        K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k)
        (K.hilbertBasis (k + 1) c₂), K.hilbertBasis (k + 1) c₁⟫_ℝ =
      ((boundaryMatrix K k)ᵀ * boundaryMatrix K k) c₁ c₂ := by
  let B := K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k
  change ⟪ContinuousLinearMap.adjoint B (B (K.hilbertBasis (k + 1) c₂)),
    K.hilbertBasis (k + 1) c₁⟫_ℝ = _
  rw [ContinuousLinearMap.adjoint_inner_left,
    inner_hilbertChain_eq_sum K k, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [weightedBoundary_unit_inner_hilbertBasis, weightedBoundary_unit_inner_hilbertBasis,
    Matrix.transpose_apply, mul_comm]

/-- In degree `0`, the unit-weight Hodge Laplacian `L_0` has matrix `B_0 B_0^T` in the standard
vertex orthonormal basis (`Eq. (9)` for `k = 0`). -/
theorem hodgeLaplacian_zero_matrix_eq (K : AbstractSimplicialComplex V)
    [Finite (TauCeti.SetLike.Face K)] [Fintype (K.RealizationCell 1)]
    (d₁ d₂ : K.RealizationCell 0) :
    ⟪K.hodgeLaplacian K.isPositiveSimplicialWeight_unitSimplicialWeight 0 (K.hilbertBasis 0 d₂),
      K.hilbertBasis 0 d₁⟫_ℝ =
      (boundaryMatrix K 0 * (boundaryMatrix K 0)ᵀ) d₁ d₂ := by
  rw [K.hodgeLaplacian_zero]
  exact upLaplacian_unit_inner_hilbertBasis K 0 d₁ d₂

/-- In degree `k + 1`, the unit-weight Hodge Laplacian `L_{k+1}` has matrix
`B_{k+1} B_{k+1}^T + B_k^T B_k` in the standard `(k + 1)`-cell orthonormal basis (`Eq. (9)`). -/
theorem hodgeLaplacian_succ_matrix_eq (K : AbstractSimplicialComplex V)
    [Finite (TauCeti.SetLike.Face K)] (k : ℕ) [Fintype (K.RealizationCell k)]
    [Fintype (K.RealizationCell (k + 2))] (c₁ c₂ : K.RealizationCell (k + 1)) :
    ⟪K.hodgeLaplacian K.isPositiveSimplicialWeight_unitSimplicialWeight (k + 1)
        (K.hilbertBasis (k + 1) c₂), K.hilbertBasis (k + 1) c₁⟫_ℝ =
      (boundaryMatrix K (k + 1) * (boundaryMatrix K (k + 1))ᵀ +
        (boundaryMatrix K k)ᵀ * boundaryMatrix K k) c₁ c₂ := by
  rw [K.hodgeLaplacian_succ, add_apply, inner_add_left, Matrix.add_apply,
    upLaplacian_unit_inner_hilbertBasis, downLaplacian_unit_inner_hilbertBasis]

/-- On the 1-dimensional graph complex `graphComplex G` (which has no `2`-simplices), the `1`-st
unit-weight Hodge Laplacian `L_1` has matrix `B_0^T B_0` (`draft.article.tex:190`). -/
theorem hodgeLaplacian_one_graphComplex_matrix_eq {W : Type*} [Finite W] [LinearOrder W]
    (G : SimpleGraph W) [Fintype ((graphComplex G).RealizationCell 0)]
    (e₁ e₂ : (graphComplex G).RealizationCell 1) :
    ⟪(graphComplex G).hodgeLaplacian
        (graphComplex G).isPositiveSimplicialWeight_unitSimplicialWeight 1
        ((graphComplex G).hilbertBasis 1 e₂), (graphComplex G).hilbertBasis 1 e₁⟫_ℝ =
      ((boundaryMatrix (graphComplex G) 0)ᵀ * boundaryMatrix (graphComplex G) 0) e₁ e₂ := by
  have hfin : Finite (TauCeti.SetLike.Face (graphComplex G)) :=
    ((Set.toFinite _).subset fun _ _ ↦ Set.mem_univ _).to_subtype
  have hempty : IsEmpty ((graphComplex G).RealizationCell 2) :=
    isEmpty_realizationCell_of_two_le G le_rfl
  rw [hodgeLaplacian_one_of_isEmpty (graphComplex G)
    (graphComplex G).isPositiveSimplicialWeight_unitSimplicialWeight]
  exact downLaplacian_unit_inner_hilbertBasis (graphComplex G) 0 e₁ e₂

end MatrixEquivalence

/-! ### 3. Graph Laplacian Identification `L_0 = B_0 B_0^T = D - A` -/

section GraphLaplacian

variable {V : Type*} [LinearOrder V]

private theorem boundaryMatrix_zero_sq_eq_one_of_mem {G : SimpleGraph V} {u : V}
    {e : (graphComplex G).RealizationCell 1} (hu : u ∈ e.1.1) :
    boundaryMatrix (graphComplex G) 0 (RealizationCell.vertex (graphComplex G) u) e ^ 2 = 1 := by
  have hsub : (RealizationCell.vertex (graphComplex G) u).1.1 ⊆ e.1.1 := by
    rw [RealizationCell.vertex_val, Finset.singleton_subset_iff]
    exact hu
  rcases boundaryMatrix_eq_one_or_neg_one_of_subset (graphComplex G) 0 _ e hsub with h | h <;>
    rw [h] <;> norm_num

private theorem boundaryMatrix_zero_eq_zero_of_not_mem {G : SimpleGraph V} {u : V}
    {e : (graphComplex G).RealizationCell 1} (hu : u ∉ e.1.1) :
    boundaryMatrix (graphComplex G) 0 (RealizationCell.vertex (graphComplex G) u) e = 0 := by
  apply boundaryMatrix_apply_of_not_subset
  rw [RealizationCell.vertex_val, Finset.singleton_subset_iff]
  exact hu

private theorem boundaryMatrix_zero_prod_of_cell_eq_pair {G : SimpleGraph V} {u v : V}
    (huv : u ≠ v) (e : (graphComplex G).RealizationCell 1) (he : e.1.1 = {u, v}) :
    boundaryMatrix (graphComplex G) 0 (RealizationCell.vertex (graphComplex G) u) e *
      boundaryMatrix (graphComplex G) 0 (RealizationCell.vertex (graphComplex G) v) e = -1 := by
  have hsubu : (RealizationCell.vertex (graphComplex G) u).1.1 ⊆ e.1.1 := by
    rw [RealizationCell.vertex_val, he]; simp
  have hsubv : (RealizationCell.vertex (graphComplex G) v).1.1 ⊆ e.1.1 := by
    rw [RealizationCell.vertex_val, he]; simp
  obtain ⟨ju, hju⟩ := exists_face_eq_of_subset (graphComplex G) 0 _ e hsubu
  obtain ⟨jv, hjv⟩ := exists_face_eq_of_subset (graphComplex G) 0 _ e hsubv
  have hjne : ju ≠ jv := by
    intro h
    apply huv
    have hv : RealizationCell.vertex (graphComplex G) u =
        RealizationCell.vertex (graphComplex G) v := by
      rw [← hju, ← hjv, h]
    have hvu := congrArg (fun c : (graphComplex G).RealizationCell 0 ↦ c.vertexEmbedding 0) hv
    simpa [RealizationCell.vertexEmbedding_vertex] using hvu
  rw [← hju, ← hjv, boundaryMatrix_apply_face, boundaryMatrix_apply_face]
  fin_cases ju <;> fin_cases jv
  · exact absurd rfl hjne
  · norm_num
  · norm_num
  · exact absurd rfl hjne

private theorem card_cellOne_mem_eq_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype ((graphComplex G).RealizationCell 1)] (u : V) :
    ((Finset.univ.filter fun e : (graphComplex G).RealizationCell 1 ↦ u ∈ e.1.1).card : ℝ) =
      (G.degree u : ℝ) := by
  classical
  congr 1
  rw [← G.card_neighborFinset_eq_degree u]
  let mkEdge : ∀ w ∈ G.neighborFinset u, (graphComplex G).RealizationCell 1 := fun w hw ↦
    have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
    ⟨⟨{u, w}, (mem_graphComplex_iff G {u, w}).mpr (Or.inr ⟨u, w, hadj.ne, hadj, rfl⟩)⟩,
      Finset.card_pair hadj.ne⟩
  refine (Finset.card_bij mkEdge ?_ ?_ ?_).symm
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self u {w}⟩
  · intro w₁ hw₁ w₂ hw₂ h
    have hval : ({u, w₁} : Finset V) = {u, w₂} :=
      congrArg (fun c : (graphComplex G).RealizationCell 1 ↦ c.1.1) h
    have hw₁_mem : w₁ ∈ ({u, w₂} : Finset V) := hval ▸ Finset.mem_insert.mpr (Or.inr (by simp))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁_mem
    rcases hw₁_mem with hw₁u | hw₁w₂
    · exact absurd hw₁u ((G.mem_neighborFinset u w₁).mp hw₁).ne'
    · exact hw₁w₂
  · intro e he
    rw [Finset.mem_filter] at he
    rcases (mem_graphComplex_iff G e.1.1).mp e.1.2 with ⟨v, hv⟩ | ⟨a, b, _, hab, heab⟩
    · have hc := e.2; rw [hv, Finset.card_singleton] at hc; omega
    · have hu := he.2
      rw [heab, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hua | hub
      · subst hua
        refine ⟨b, (G.mem_neighborFinset u b).mpr hab, RealizationCell.ext ?_⟩
        exact heab.symm
      · subst hub
        refine ⟨a, (G.mem_neighborFinset u a).mpr hab.symm, RealizationCell.ext ?_⟩
        exact (Finset.pair_comm u a).trans heab.symm

/-- On `graphComplex G`, the matrix product `B_0 B_0^T` equals the combinatorial graph Laplacian
`G.lapMatrix ℝ = D - A`. -/
theorem boundaryMatrix_mul_transpose_graphComplex_eq_lapMatrix [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype ((graphComplex G).RealizationCell 1)] (u v : V) :
    (boundaryMatrix (graphComplex G) 0 * (boundaryMatrix (graphComplex G) 0)ᵀ)
      (RealizationCell.vertex (graphComplex G) u) (RealizationCell.vertex (graphComplex G) v) =
    G.lapMatrix ℝ u v := by
  classical
  rw [Matrix.mul_apply, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    SimpleGraph.adjMatrix_apply]
  rcases eq_or_ne u v with rfl | huv
  · rw [Matrix.diagonal_apply_eq]
    have hadj_self : ¬ G.Adj u u := G.loopless.irrefl u
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hadj_self h)), sub_zero]
    have hsum : ∑ e : (graphComplex G).RealizationCell 1,
        boundaryMatrix (graphComplex G) 0 (RealizationCell.vertex (graphComplex G) u) e *
          (boundaryMatrix (graphComplex G) 0)ᵀ e (RealizationCell.vertex (graphComplex G) u) =
        ∑ e : (graphComplex G).RealizationCell 1, if u ∈ e.1.1 then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Matrix.transpose_apply, ← sq]
      by_cases hu : u ∈ e.1.1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu h), boundaryMatrix_zero_sq_eq_one_of_mem hu]
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hu h)),
          boundaryMatrix_zero_eq_zero_of_not_mem hu, zero_pow two_ne_zero]
    rw [hsum, Finset.sum_boole, card_cellOne_mem_eq_degree G u]
  · rw [Matrix.diagonal_apply_ne _ huv, zero_sub]
    by_cases hadj : G.Adj u v
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hadj h)]
      let e₀ : (graphComplex G).RealizationCell 1 :=
        ⟨⟨{u, v}, (mem_graphComplex_iff G {u, v}).mpr (Or.inr ⟨u, v, huv, hadj, rfl⟩)⟩,
          Finset.card_pair huv⟩
      have he₀_val : e₀.1.1 = {u, v} := rfl
      rw [Finset.sum_eq_single e₀]
      · rw [Matrix.transpose_apply]
        exact boundaryMatrix_zero_prod_of_cell_eq_pair huv e₀ he₀_val
      · intro e _ hene
        rw [Matrix.transpose_apply]
        by_cases hu : u ∈ e.1.1
        · by_cases hv : v ∈ e.1.1
          · exfalso
            apply hene
            apply RealizationCell.ext
            rw [he₀_val]
            refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            · rw [e.2, Finset.card_pair huv]
          · rw [boundaryMatrix_zero_eq_zero_of_not_mem hv, mul_zero]
        · rw [boundaryMatrix_zero_eq_zero_of_not_mem hu, zero_mul]
      · simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hadj h)), neg_zero]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      rw [Matrix.transpose_apply]
      by_cases hu : u ∈ e.1.1
      · by_cases hv : v ∈ e.1.1
        · exfalso
          rcases (mem_graphComplex_iff G e.1.1).mp e.1.2 with ⟨w, hw⟩ | ⟨a, b, _, hab, heab⟩
          · have hc := e.2; rw [hw, Finset.card_singleton] at hc; omega
          · rw [heab, Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact huv rfl
            · exact hadj hab
            · exact hadj hab.symm
            · exact huv rfl
        · rw [boundaryMatrix_zero_eq_zero_of_not_mem hv, mul_zero]
      · rw [boundaryMatrix_zero_eq_zero_of_not_mem hu, zero_mul]

/-- The `0`-th unit-weight Hodge Laplacian `L_0` of `graphComplex G` in the standard vertex
orthonormal basis coincides entrywise with the graph Laplacian `G.lapMatrix ℝ = D - A`. -/
theorem hodgeLaplacian_zero_graphComplex_matrix_eq_lapMatrix [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) :
    ⟪(graphComplex G).hodgeLaplacian
        (graphComplex G).isPositiveSimplicialWeight_unitSimplicialWeight 0
        ((graphComplex G).hilbertBasis 0 (RealizationCell.vertex (graphComplex G) v)),
      (graphComplex G).hilbertBasis 0 (RealizationCell.vertex (graphComplex G) u)⟫_ℝ =
    G.lapMatrix ℝ u v := by
  have hfin : Finite (TauCeti.SetLike.Face (graphComplex G)) :=
    ((Set.toFinite _).subset fun _ _ ↦ Set.mem_univ _).to_subtype
  let := Fintype.ofFinite ((graphComplex G).RealizationCell 1)
  rw [hodgeLaplacian_zero_matrix_eq (graphComplex G)]
  exact boundaryMatrix_mul_transpose_graphComplex_eq_lapMatrix G u v

end GraphLaplacian

end Papers.arxiv_2511_06153
