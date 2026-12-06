module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Disha Shetty, Supriyo Dutta, Palak Chawla,
   Akshaya Jayashankar, Jordi Riu, Jan Nogué, K. Sugisaki, V. S. Prasannaa, "Do quantum linear
   solvers offer advantage for networks-based system of linear equations?", arXiv:2509.00913
   (v1), https://arxiv.org/abs/2509.00913. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.JordanWielandtSpectrum
public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.QuasiKernel
public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import PaperLib.Combinatorics.Optimization.IncidenceMatrix
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Papers.arxiv_2509_00913.ConditionAndSparsity

/-!
# Networks-Based Linear System Problems: Graph Laplacians and Directed Incidence Matrices

This module formalizes Section III, Section VI (`s = d_max + 1`), Section S.2, and the
zero-sum solvability condition of Section S.4 from Shetty et al., *"Do quantum linear solvers offer
advantage for networks-based system of linear equations?"* (`arXiv:2509.00913v1`).

## Main declarations

* `Papers.arxiv_2509_00913.simpleGraph_adjMatrix_apply`,
  `Papers.arxiv_2509_00913.simpleGraph_lapMatrix_eq_degMatrix_sub_adjMatrix`,
  `Papers.arxiv_2509_00913.rowNonzeros_lapMatrix_simpleGraph`,
  `Papers.arxiv_2509_00913.matrixSparsity_lapMatrix_simpleGraph_of_ne_bot`,
  `Papers.arxiv_2509_00913.matrixSparsity_lapMatrix_le_of_le`,
  `Papers.arxiv_2509_00913.matrixSparsity_laplacianMatrix_resistorNetwork`:
  degree/adjacency/Laplacian formulas, subgraph sparsity monotonicity,
  and $s(L(G)) = d_{\max}(G) + 1$ for simple and weighted networks.
* `Papers.arxiv_2509_00913.sum_eq_zero_of_lapMatrix_mulVec_eq`,
  `Papers.arxiv_2509_00913.mpEffectiveResistance_eq_sub_of_laplacianMatrix_mulVec`,
  `Papers.arxiv_2509_00913.finiteConditionNumber_lapMatrix_of_connected`:
  Laplacian system compatibility $\sum_i b_i = 0$, effective resistance as $u_s - u_t$, and the
  connected Laplacian condition number $\lambda_{\max}(G) / a(G)$.
* `Papers.arxiv_2509_00913.HasNoSourceOrSink`, `Papers.arxiv_2509_00913.DigraphArc`,
  `Papers.arxiv_2509_00913.digraphArcIncMatrix`,
  `Papers.arxiv_2509_00913.blockDilation_mulVec_elim_iff`,
  `Papers.arxiv_2509_00913.matrixSparsity_blockDilation_digraphArcIncMatrix`,
  `Papers.arxiv_2509_00913.finiteConditionNumber_blockDilation_eq_sqrt`:
  directed graph source/sink absence (`Digraph.IsSourceFree ∧ Digraph.IsSinkFree`), arc-indexed
  incidence matrix $B(\overrightarrow{G})$, Hermitian block dilation $H(B)$ of size $N' = N + M$,
  sparsity, and $\kappa(H(B)) = \sqrt{\kappa(L(G))}$.

## Source correspondence

* Section III (Definitions III.1–III.3, Equations (4)–(6)), Section VI (`s = d_max + 1`),
  Section S.2, and Section S.4 (`sum_i b_i = 0`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2509_00913

/-! ### 1. Simple and Weighted Graph Laplacians, Sparsity, and Condition Number -/

section GraphLaplacians

open ElectricalNetwork SimpleGraph

/-- Entrywise evaluation of `SimpleGraph.adjMatrix` (Definition S.2.7). -/
theorem simpleGraph_adjMatrix_apply {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    G.adjMatrix ℝ u v = if G.Adj u v then 1 else 0 := by
  simp [SimpleGraph.adjMatrix_apply]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Entrywise evaluation of `SimpleGraph.degMatrix` (Definition S.2.6). -/
theorem simpleGraph_degMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    G.degMatrix ℝ u v = if u = v then (G.degree u : ℝ) else 0 := by
  by_cases huv : u = v
  · subst huv
    simp [SimpleGraph.degMatrix]
  · simp [SimpleGraph.degMatrix, huv]

/-- Definitional expansion $L(G) = D(G) - Q(G)$ (Definition III.2). -/
theorem simpleGraph_lapMatrix_eq_degMatrix_sub_adjMatrix (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.lapMatrix ℝ = G.degMatrix ℝ - G.adjMatrix ℝ := rfl

/-- Exact number of nonzero entries in row `v` of `G.lapMatrix ℝ`: `0` when `v` is isolated, and
`G.degree v + 1` otherwise. -/
theorem rowNonzeros_lapMatrix_simpleGraph (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    rowNonzeros (G.lapMatrix ℝ) v = if G.degree v = 0 then 0 else G.degree v + 1 := by
  classical
  rw [rowNonzeros_def]
  split_ifs with hdeg
  · have hfilt : Finset.univ.filter (fun w : V ↦ (G.lapMatrix ℝ) v w ≠ 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w _
      rw [not_not]
      by_cases hvw : v = w
      · subst hvw
        simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hdeg]
      · have hnot : ¬ G.Adj v w := fun hadj ↦ by
          have hpos : 0 < G.degree v := Finset.card_pos.mpr
            ⟨w, (G.mem_neighborFinset v w).mpr hadj⟩
          omega
        simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hvw, hnot]
    simp [hfilt]
  · have hfilt :
        Finset.univ.filter (fun w : V ↦ (G.lapMatrix ℝ) v w ≠ 0) =
          insert v (G.neighborFinset v) := by
      ext w
      rw [Finset.mem_filter, Finset.mem_insert, G.mem_neighborFinset]
      simp only [Finset.mem_univ, true_and]
      by_cases hvw : v = w
      · subst hvw
        simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hdeg]
      · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hvw, Ne.symm hvw]
    rw [hfilt, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      G.card_neighborFinset_eq_degree]

/-- For any nonempty simple graph `G ≠ ⊥`, the sparsity of `G.lapMatrix ℝ` equals
$d_{\max}(G) + 1$ (Section VI, Definition II.2). -/
theorem matrixSparsity_lapMatrix_simpleGraph_of_ne_bot (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G ≠ ⊥) :
    matrixSparsity (G.lapMatrix ℝ) = (Finset.univ.sup fun v : V ↦ G.degree v) + 1 := by
  have hex : ∃ u v : V, G.Adj u v := by
    by_contra h
    push Not at h
    exact hG (SimpleGraph.ext
      (funext₂ fun u v ↦ propext ⟨fun hadj ↦ (h u v hadj).elim, False.elim⟩))
  obtain ⟨u₀, v₀, hadj₀⟩ := hex
  have hmax_pos : 0 < Finset.univ.sup (fun v : V ↦ G.degree v) := by
    have hdu : 0 < G.degree u₀ := Finset.card_pos.mpr ⟨v₀, (G.mem_neighborFinset _ _).mpr hadj₀⟩
    exact lt_of_lt_of_le hdu (Finset.le_sup (f := fun v : V ↦ G.degree v) (Finset.mem_univ u₀))
  rw [matrixSparsity_def]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup_le_iff]
    intro v _
    rw [rowNonzeros_lapMatrix_simpleGraph]
    split_ifs with h0
    · exact Nat.zero_le _
    · exact Nat.add_le_add_right
        (Finset.le_sup (f := fun v : V ↦ G.degree v) (Finset.mem_univ v)) 1
  · obtain ⟨v_max, -, hsup⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨u₀, Finset.mem_univ u₀⟩
      (fun v : V ↦ G.degree v)
    have hv_ne : G.degree v_max ≠ 0 := by
      rw [hsup] at hmax_pos
      exact hmax_pos.ne'
    have hrow :
        rowNonzeros (G.lapMatrix ℝ) v_max = (Finset.univ.sup fun v : V ↦ G.degree v) + 1 := by
      rw [rowNonzeros_lapMatrix_simpleGraph, ite_eq_right_iff.mpr fun h ↦ (hv_ne h).elim, hsup]
    rw [← hrow]
    exact Finset.le_sup (Finset.mem_univ v_max)

/-- The Laplacian matrix of the edgeless graph `⊥` has sparsity `0`. -/
theorem matrixSparsity_lapMatrix_bot :
    matrixSparsity ((⊥ : SimpleGraph V).lapMatrix ℝ) = 0 := by
  simp [SimpleGraph.lapMatrix_bot]

/-- Subgraph monotonicity (Definition S.2.5): if `H ≤ G`, then every row of `H.lapMatrix ℝ`
has at most as many nonzero entries as the corresponding row of `G.lapMatrix ℝ`. -/
theorem rowNonzeros_lapMatrix_le_of_le {H G : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableRel G.Adj] (hHG : H ≤ G) (v : V) :
    rowNonzeros (H.lapMatrix ℝ) v ≤ rowNonzeros (G.lapMatrix ℝ) v := by
  have hdeg : H.degree v ≤ G.degree v := SimpleGraph.degree_le_of_le (v := v) hHG
  by_cases hH0 : H.degree v = 0
  · simp [rowNonzeros_lapMatrix_simpleGraph, hH0]
  · by_cases hG0 : G.degree v = 0
    · exfalso
      exact hH0 (Nat.eq_zero_of_le_zero (hG0 ▸ hdeg))
    · simp [rowNonzeros_lapMatrix_simpleGraph, hH0, hG0, hdeg]

/-- Subgraph monotonicity (Definition S.2.5): if `H ≤ G`, then
`matrixSparsity (H.lapMatrix ℝ) ≤ matrixSparsity (G.lapMatrix ℝ)`. -/
theorem matrixSparsity_lapMatrix_le_of_le {H G : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableRel G.Adj] (hHG : H ≤ G) :
    matrixSparsity (H.lapMatrix ℝ) ≤ matrixSparsity (G.lapMatrix ℝ) := by
  rw [matrixSparsity_le_iff]
  intro v
  exact (rowNonzeros_lapMatrix_le_of_le hHG v).trans
    (rowNonzeros_le_matrixSparsity (G.lapMatrix ℝ) v)

/-- Exact row nonzero count of a weighted network Laplacian `N.laplacianMatrix` in terms of the
support-graph neighbor count `(N.supportGraph.neighborSet v).ncard`
(Definitions III.2, S.2.6, S.2.7). -/
theorem rowNonzeros_laplacianMatrix_resistorNetwork (N : ResistorNetwork V) (v : V) :
    rowNonzeros N.laplacianMatrix v =
      if (N.supportGraph.neighborSet v).ncard = 0 then 0
      else (N.supportGraph.neighborSet v).ncard + 1 := by
  classical
  have hncard : (N.supportGraph.neighborSet v).ncard = N.supportGraph.degree v := by
    rw [← N.supportGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
      N.supportGraph.coe_neighborFinset]
  rw [rowNonzeros_def, hncard]
  split_ifs with hdeg
  · have hno : ∀ w : V, N.conductance v w = 0 := fun w ↦ by
      by_contra hne
      have hpos : 0 < N.conductance v w :=
        lt_of_le_of_ne (N.conductance_nonneg v w) (Ne.symm hne)
      have hmem : w ∈ N.supportGraph.neighborFinset v :=
        (N.supportGraph.mem_neighborFinset v w).mpr hpos
      have hcard : 0 < N.supportGraph.degree v := Finset.card_pos.mpr ⟨w, hmem⟩
      omega
    have hfilt : Finset.univ.filter (fun w : V ↦ N.laplacianMatrix v w ≠ 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w _
      rw [not_not]
      by_cases hvw : v = w
      · subst hvw
        simp [hno]
      · simp [hvw, hno w]
    rw [hfilt, Finset.card_empty]
  · have hdeg_pos : 0 < N.supportGraph.degree v := Nat.pos_of_ne_zero hdeg
    have hdiag_pos : 0 < ∑ k : V, N.conductance v k := by
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hdeg_pos
      have hadj : 0 < N.conductance v w := (N.supportGraph.mem_neighborFinset v w).mp hw
      exact lt_of_lt_of_le hadj
        (Finset.single_le_sum (fun k _ ↦ N.conductance_nonneg v k) (Finset.mem_univ w))
    have hfilt :
        Finset.univ.filter (fun w : V ↦ N.laplacianMatrix v w ≠ 0) =
          insert v (N.supportGraph.neighborFinset v) := by
      ext w
      rw [Finset.mem_filter, Finset.mem_insert, N.supportGraph.mem_neighborFinset,
        N.supportGraph_adj]
      simp only [Finset.mem_univ, true_and]
      by_cases hvw : v = w
      · subst hvw
        simp [hdiag_pos.ne']
      · rw [ResistorNetwork.laplacianMatrix_apply_ne N hvw, neg_ne_zero]
        exact ⟨fun hne ↦ Or.inr (lt_of_le_of_ne (N.conductance_nonneg v w) hne.symm),
          fun h ↦ by
            rcases h with rfl | hlt
            · exact (hvw rfl).elim
            · exact hlt.ne'⟩
    rw [hfilt, Finset.card_insert_of_notMem (N.supportGraph.notMem_neighborFinset_self v),
      N.supportGraph.card_neighborFinset_eq_degree]

/-- Degree-form row nonzero count of `N.laplacianMatrix` when `N.supportGraph.Adj` has a
`DecidableRel` instance. -/
theorem rowNonzeros_laplacianMatrix_resistorNetwork_degree (N : ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (v : V) :
    rowNonzeros N.laplacianMatrix v =
      if N.supportGraph.degree v = 0 then 0 else N.supportGraph.degree v + 1 := by
  have hncard : (N.supportGraph.neighborSet v).ncard = N.supportGraph.degree v := by
    rw [← N.supportGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
      N.supportGraph.coe_neighborFinset]
  rw [rowNonzeros_laplacianMatrix_resistorNetwork, hncard]

/-- For a resistor network with at least one positive conductance (`N.supportGraph ≠ ⊥`), the
sparsity of `N.laplacianMatrix` equals `sup_v (N.supportGraph.neighborSet v).ncard + 1`. -/
theorem matrixSparsity_laplacianMatrix_resistorNetwork (N : ResistorNetwork V)
    (hN : N.supportGraph ≠ ⊥) :
    matrixSparsity N.laplacianMatrix =
      (Finset.univ.sup fun v : V ↦ (N.supportGraph.neighborSet v).ncard) + 1 := by
  classical
  have hncard : ∀ v : V, (N.supportGraph.neighborSet v).ncard = N.supportGraph.degree v :=
    fun v ↦ by
      rw [← N.supportGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
        N.supportGraph.coe_neighborFinset]
  simp_rw [hncard]
  have hex : ∃ u v : V, N.supportGraph.Adj u v := by
    by_contra h
    push Not at h
    exact hN (SimpleGraph.ext
      (funext₂ fun u v ↦ propext ⟨fun hadj ↦ (h u v hadj).elim, False.elim⟩))
  obtain ⟨u₀, v₀, hadj₀⟩ := hex
  have hmax_pos : 0 < Finset.univ.sup (fun v : V ↦ N.supportGraph.degree v) := by
    have hdu : 0 < N.supportGraph.degree u₀ :=
      Finset.card_pos.mpr ⟨v₀, (N.supportGraph.mem_neighborFinset _ _).mpr hadj₀⟩
    exact lt_of_lt_of_le hdu
      (Finset.le_sup (f := fun v : V ↦ N.supportGraph.degree v) (Finset.mem_univ u₀))
  rw [matrixSparsity_def]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup_le_iff]
    intro v _
    rw [rowNonzeros_laplacianMatrix_resistorNetwork_degree]
    split_ifs with h0
    · exact Nat.zero_le _
    · exact Nat.add_le_add_right
        (Finset.le_sup (f := fun v : V ↦ N.supportGraph.degree v) (Finset.mem_univ v)) 1
  · obtain ⟨v_max, -, hsup⟩ :=
      Finset.exists_mem_eq_sup Finset.univ ⟨u₀, Finset.mem_univ u₀⟩
        (fun v : V ↦ N.supportGraph.degree v)
    have hv_ne : N.supportGraph.degree v_max ≠ 0 := by
      rw [hsup] at hmax_pos
      exact hmax_pos.ne'
    have hrow :
        rowNonzeros N.laplacianMatrix v_max =
          (Finset.univ.sup fun v : V ↦ N.supportGraph.degree v) + 1 := by
      rw [rowNonzeros_laplacianMatrix_resistorNetwork_degree,
        ite_eq_right_iff.mpr fun h ↦ (hv_ne h).elim, hsup]
    rw [← hrow]
    exact Finset.le_sup (Finset.mem_univ v_max)

/-- Degree-form sparsity of `N.laplacianMatrix` when `N.supportGraph.Adj` is decidable. -/
theorem matrixSparsity_laplacianMatrix_resistorNetwork_degree (N : ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj] (hN : N.supportGraph ≠ ⊥) :
    matrixSparsity N.laplacianMatrix =
      (Finset.univ.sup fun v : V ↦ N.supportGraph.degree v) + 1 := by
  have hncard : ∀ v : V, (N.supportGraph.neighborSet v).ncard = N.supportGraph.degree v :=
    fun v ↦ by
      rw [← N.supportGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
        N.supportGraph.coe_neighborFinset]
  simpa [hncard] using matrixSparsity_laplacianMatrix_resistorNetwork N hN

/-- Any right-hand side `b` of a solvable simple-graph Laplacian system `G.lapMatrix ℝ *ᵥ x = b`
satisfies `∑ i, b i = 0` (Eq. (4), Section S.4). -/
theorem sum_eq_zero_of_lapMatrix_mulVec_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    {x b : V → ℝ} (h : G.lapMatrix ℝ *ᵥ x = b) : ∑ i : V, b i = 0 := by
  rw [← h]
  calc ∑ i : V, (G.lapMatrix ℝ *ᵥ x) i
      = (1 : V → ℝ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by simp [dotProduct]
    _ = ((1 : V → ℝ) ᵥ* G.lapMatrix ℝ) ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
    _ = ((G.lapMatrix ℝ)ᵀ *ᵥ (1 : V → ℝ)) ⬝ᵥ x := by rw [← Matrix.mulVec_transpose]
    _ = (G.lapMatrix ℝ *ᵥ (1 : V → ℝ)) ⬝ᵥ x := by rw [(G.isSymm_lapMatrix ℝ).eq]
    _ = 0 := by rw [G.lapMatrix_mulVec_one_eq_zero ℝ, zero_dotProduct]

/-- Zero is an eigenvalue of `N.laplacianMatrix` on any nonempty resistor network
(Eq. (4)). -/
theorem zero_mem_spectrum_resistorNetwork_laplacianMatrix [Nonempty V] (N : ResistorNetwork V) :
    (0 : ℝ) ∈ spectrum ℝ N.laplacianMatrix := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub,
    Matrix.isUnit_iff_isUnit_det, Matrix.det_neg, isUnit_iff_ne_zero, mul_ne_zero_iff,
    not_and_or, not_ne_iff, not_ne_iff]
  right
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun _ ↦ 1, fun h0 ↦ by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact one_ne_zero (congrFun h0 v), N.laplacianMatrix_mulVec_const 1⟩

/-- Any right-hand side `b` of a solvable weighted network Laplacian system
`N.laplacianMatrix *ᵥ x = b` satisfies `∑ i, b i = 0` (Section S.4). -/
theorem sum_eq_zero_of_resistorNetwork_laplacianMatrix_mulVec_eq (N : ResistorNetwork V)
    {x b : V → ℝ} (h : N.laplacianMatrix.mulVec x = b) : ∑ i : V, b i = 0 := by
  rw [← h]
  exact N.sum_laplacianMatrix_mulVec_eq_zero x

/-- For any resistor network `N` and any potential vector `u` solving Kirchhoff's equations
`N.laplacianMatrix.mulVec u = unitDemand s t`, the Moore–Penrose effective resistance equals the
potential drop `u s - u t` (Example 1). -/
theorem mpEffectiveResistance_eq_sub_of_laplacianMatrix_mulVec (N : ResistorNetwork V)
    {s t : V} {u : V → ℝ} (hu : N.laplacianMatrix.mulVec u = unitDemand s t) :
    N.mpEffectiveResistance s t = u s - u t := by
  rw [ResistorNetwork.mpEffectiveResistance_def, ← hu]
  have hL : N.laplacianMatrix.IsHermitian := N.isHermitian_laplacianMatrix
  have h1 :
      N.laplacianMatrix.mulVec u ⬝ᵥ
          N.laplacianMatrix.hermitianPseudoInverse.mulVec (N.laplacianMatrix.mulVec u) =
        u ⬝ᵥ N.laplacianMatrix.mulVec u := by
    calc (N.laplacianMatrix *ᵥ u) ⬝ᵥ
            (N.laplacianMatrix.hermitianPseudoInverse *ᵥ (N.laplacianMatrix *ᵥ u))
        = ((N.laplacianMatrix)ᵀ *ᵥ u) ⬝ᵥ
            (N.laplacianMatrix.hermitianPseudoInverse *ᵥ (N.laplacianMatrix *ᵥ u)) := by
            rw [N.laplacianMatrix_transpose]
      _ = (u ᵥ* N.laplacianMatrix) ⬝ᵥ
            (N.laplacianMatrix.hermitianPseudoInverse *ᵥ (N.laplacianMatrix *ᵥ u)) := by
            rw [Matrix.mulVec_transpose]
      _ = u ⬝ᵥ (N.laplacianMatrix *ᵥ
            (N.laplacianMatrix.hermitianPseudoInverse *ᵥ (N.laplacianMatrix *ᵥ u))) := by
            rw [← Matrix.dotProduct_mulVec]
      _ = u ⬝ᵥ ((N.laplacianMatrix * N.laplacianMatrix.hermitianPseudoInverse *
            N.laplacianMatrix) *ᵥ u) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = u ⬝ᵥ (N.laplacianMatrix *ᵥ u) := by
            rw [Matrix.mul_hermitianPseudoInverse_mul hL]
  rw [h1, hu]
  exact sum_mul_unitDemand u s t

/-- Characterization of `spectrum ℝ (G.lapMatrix ℝ)` via `SimpleGraph.ascLapEigenvalue`. -/
theorem mem_spectrum_lapMatrix_iff_exists_ascLapEigenvalue (G : SimpleGraph V)
    [DecidableRel G.Adj] (μ : ℝ) :
    μ ∈ spectrum ℝ (G.lapMatrix ℝ) ↔ ∃ i : Fin (Fintype.card V), G.ascLapEigenvalue i = μ := by
  rw [(G.isHermitian_lapMatrix ℝ).spectrum_real_eq_range_eigenvalues]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨(e.symm v).rev, ?_⟩
    rw [G.ascLapEigenvalue_apply, Fin.rev_rev, Matrix.IsHermitian.eigenvalues]
  · rintro ⟨i, rfl⟩
    refine ⟨e i.rev, ?_⟩
    rw [G.ascLapEigenvalue_apply, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]

/-- Exact formula for the finite condition number of any connected simple graph on at least two
vertices (`[Nontrivial V]`): $\kappa(L(G)) = \lambda_{\max}(G) / a(G)$. -/
theorem finiteConditionNumber_lapMatrix_of_connected [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) :
    finiteConditionNumber (G.lapMatrix ℝ) = G.maxLapEigenvalue / G.algebraicConnectivity := by
  let _ : Nonempty V := inferInstance
  have h1_lt : 1 < Fintype.card V := Fintype.one_lt_card
  have ha_pos : 0 < G.algebraicConnectivity :=
    (G.algebraicConnectivity_pos_iff_connected).mpr hG
  have ha_mem : G.algebraicConnectivity ∈ nonzeroAbsSpectrum (G.lapMatrix ℝ) := by
    refine ⟨G.algebraicConnectivity, ⟨?_, ha_pos.ne'⟩, abs_of_pos ha_pos⟩
    rw [mem_spectrum_lapMatrix_iff_exists_ascLapEigenvalue]
    exact ⟨⟨1, h1_lt⟩, G.ascLapEigenvalue_one_eq_algebraicConnectivity⟩
  have hM_pos : 0 < G.maxLapEigenvalue :=
    lt_of_lt_of_le ha_pos G.algebraicConnectivity_le_maxLapEigenvalue
  have hM_mem : G.maxLapEigenvalue ∈ nonzeroAbsSpectrum (G.lapMatrix ℝ) := by
    refine ⟨G.maxLapEigenvalue, ⟨?_, hM_pos.ne'⟩, abs_of_pos hM_pos⟩
    rw [mem_spectrum_lapMatrix_iff_exists_ascLapEigenvalue]
    exact ⟨⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩,
      G.ascLapEigenvalue_last_eq_maxLapEigenvalue⟩
  refine finiteConditionNumber_eq_div_of_bounds ha_mem hM_mem fun x hx ↦ ?_
  rcases hx with ⟨μ, ⟨hμ, hμ0⟩, rfl⟩
  rw [mem_spectrum_lapMatrix_iff_exists_ascLapEigenvalue] at hμ
  obtain ⟨i, rfl⟩ := hμ
  have hi_nn : 0 ≤ G.ascLapEigenvalue i := G.ascLapEigenvalue_nonneg i
  rw [abs_of_nonneg hi_nn]
  have hi_ne0 : i.val ≠ 0 := by
    intro h0
    have hzero : G.ascLapEigenvalue i = 0 := by
      have hi0 : i = ⟨0, Fintype.card_pos⟩ := Fin.ext h0
      rw [hi0, G.ascLapEigenvalue_zero]
    exact hμ0 hzero
  have hi1 : (⟨1, h1_lt⟩ : Fin (Fintype.card V)) ≤ i := by
    change 1 ≤ i.val
    omega
  have hi_last : i ≤ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    change i.val ≤ Fintype.card V - 1
    omega
  exact ⟨(G.ascLapEigenvalue_one_eq_algebraicConnectivity).symm ▸ G.ascLapEigenvalue_mono hi1,
    (G.ascLapEigenvalue_last_eq_maxLapEigenvalue).symm ▸ G.ascLapEigenvalue_mono hi_last⟩

end GraphLaplacians

/-! ### 2. Directed Graphs, Sources/Sinks, Incidence Matrices, and Hermitian Dilation -/

section DigraphIncidence

open Matrix

variable {V : Type*}

/-- A directed graph has no source and no sink vertices (`D.IsSourceFree ∧ D.IsSinkFree`,
`Section III`, `Section IV.B`: `main.tex:317, 762`). -/
@[expose, nolint defsWithUnderscore] def HasNoSourceOrSink (D : Digraph V) : Prop :=
  D.IsSourceFree ∧ D.IsSinkFree

theorem hasNoSourceOrSink_def (D : Digraph V) :
    HasNoSourceOrSink D = (D.IsSourceFree ∧ D.IsSinkFree) := rfl

theorem hasNoSourceOrSink_iff [Fintype V] (D : Digraph V) :
    HasNoSourceOrSink D ↔ ∀ v : V, 0 < D.inDegree v ∧ 0 < D.outDegree v := by
  rw [HasNoSourceOrSink, Digraph.isSourceFree_iff_forall_inDegree_pos,
    Digraph.isSinkFree_iff_forall_outDegree_pos, forall_and]

/-- Subtype of arcs `(u, v) : V × V` satisfying `D.Adj u v`. -/
@[nolint defsWithUnderscore] abbrev DigraphArc (D : Digraph V) : Type _ :=
  {e : V × V // D.Adj e.1 e.2}

/-- The number of arcs in `DigraphArc D` equals `D.arcCount`. -/
@[scoped simp]
theorem card_digraphArc [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    Fintype.card (DigraphArc D) = D.arcCount := by
  rw [Digraph.arcCount_eq_card_filter, Fintype.card_subtype]

/-- The $N \times M$ arc-indexed incidence matrix $B(\overrightarrow{G})$ (Definition III.3),
defined by restricting `Digraph.incMatrix R D` to the `M` arcs `DigraphArc D`. -/
@[expose, nolint defsWithUnderscore] def digraphArcIncMatrix (R : Type*) [Ring R] (D : Digraph V)
    [DecidableEq V] [DecidableRel D.Adj] :
    Matrix V (DigraphArc D) R :=
  Matrix.of fun w e ↦ D.incMatrix R w e.1

/-- Entrywise evaluation of `digraphArcIncMatrix` (Definition III.3). -/
@[simp]
theorem digraphArcIncMatrix_apply (R : Type*) [Ring R] (D : Digraph V) [DecidableEq V]
    [DecidableRel D.Adj] (w : V) (e : DigraphArc D) :
    digraphArcIncMatrix R D w e =
      if e.1.1 ≠ e.1.2 then (if w = e.1.2 then 1 else if w = e.1.1 then -1 else 0) else 0 := by
  simp [digraphArcIncMatrix, Digraph.incMatrix_apply, e.2]

/-- Entrywise evaluation of `digraphArcIncMatrix` for loopless digraphs: `+1` at terminal vertex,
`-1` at initial vertex, and `0` otherwise (Definition III.3). -/
theorem digraphArcIncMatrix_apply_of_isLoopless (R : Type*) [Ring R] {D : Digraph V}
    [DecidableEq V] [DecidableRel D.Adj] (hD : D.IsLoopless) (w : V) (e : DigraphArc D) :
    digraphArcIncMatrix R D w e =
      if w = e.1.2 then 1 else if w = e.1.1 then -1 else 0 := by
  simp [digraphArcIncMatrix_apply, hD.ne_of_adj e.2]

/-- Every column of `digraphArcIncMatrix R D` sums to `0` (`main.tex:349`). -/
theorem sum_digraphArcIncMatrix_col [Fintype V] (R : Type*) [Ring R] (D : Digraph V)
    [DecidableEq V] [DecidableRel D.Adj] (e : DigraphArc D) :
    ∑ w : V, digraphArcIncMatrix R D w e = 0 :=
  D.sum_incMatrix_col R e.1

/-- Gram product equality between `digraphArcIncMatrix` and `Digraph.incMatrix`. -/
theorem digraphArcIncMatrix_mul_transpose_eq_incMatrix [Fintype V] [DecidableEq V] (R : Type*)
    [CommRing R] (D : Digraph V) [DecidableRel D.Adj] :
    digraphArcIncMatrix R D * (digraphArcIncMatrix R D)ᵀ = D.incMatrix R * (D.incMatrix R)ᵀ := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, digraphArcIncMatrix, Matrix.of_apply]
  trans ∑ e ∈ Finset.univ.filter (fun p : V × V ↦ D.Adj p.1 p.2),
      D.incMatrix R u e * D.incMatrix R v e
  · refine Finset.sum_bij (fun j _ ↦ j.1) (fun j _ ↦ by simp [j.2])
      (fun j₁ _ j₂ _ h ↦ Subtype.ext h)
      (fun e he ↦ ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
      fun _ _ ↦ rfl
  · refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ hnot ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    simp [Digraph.incMatrix_apply, hnot]

/-- Oriented incidence factorization: for any orientation `D` of `G`,
$B(\overrightarrow{D}) B(\overrightarrow{D})^{\mathsf{T}} = L(G)$. -/
theorem isOrientationOf_digraphArcIncMatrix_mul_transpose [Fintype V] [DecidableEq V] (R : Type*)
    [CommRing R] {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj] [DecidableRel G.Adj]
    (hD : D.IsOrientationOf G) :
    digraphArcIncMatrix R D * (digraphArcIncMatrix R D)ᵀ = G.lapMatrix R := by
  rw [digraphArcIncMatrix_mul_transpose_eq_incMatrix,
    hD.incMatrix_mul_transpose_eq_lapMatrix R]

/-- The Hermitian block dilation `Matrix.blockDilation (digraphArcIncMatrix ℝ D)` has system size
$N' = N + M$ (Eq. (6)). -/
theorem systemSize_blockDilation_digraphArcIncMatrix [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] :
    systemSize (Matrix.blockDilation (digraphArcIncMatrix ℝ D)) = Fintype.card V + D.arcCount := by
  rw [systemSize_eq_card, Fintype.card_sum, card_digraphArc]

/-- Linear system equivalence (Eqs. (5) and (6)):
$\begin{pmatrix} 0 & B \\ B^{\mathsf{T}} & 0 \end{pmatrix} \begin{pmatrix} 0 \\ x \end{pmatrix}
= \begin{pmatrix} b \\ 0 \end{pmatrix}$ holds if and only if $B x = b$. -/
theorem blockDilation_mulVec_elim_iff {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]
    [StarRing R] [TrivialStar R] (B : Matrix m n R) (x : n → R) (b : m → R) :
    (Matrix.blockDilation B).mulVec (Sum.elim 0 x) = Sum.elim b 0 ↔ B.mulVec x = b := by
  have hB : Bᴴ = Bᵀ := by
    ext i j
    simp [Matrix.conjTranspose_apply, star_trivial]
  rw [Matrix.blockDilation_def, hB, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, Matrix.mulVec_zero,
    zero_add, add_zero]
  constructor
  · intro h
    ext i
    exact congrFun h (Sum.inl i)
  · intro h
    rw [h]

/-- Row nonzeros of `Matrix.blockDilation (digraphArcIncMatrix ℝ D)` on a vertex row `Sum.inl v`
equal `D.inDegree v + D.outDegree v` when `D` is oriented. -/
theorem rowNonzeros_blockDilation_digraphArcIncMatrix_inl [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOriented) (v : V) :
    rowNonzeros (Matrix.blockDilation (digraphArcIncMatrix ℝ D)) (Sum.inl v) =
      D.inDegree v + D.outDegree v := by
  classical
  rw [rowNonzeros_def]
  have hfilt :
      Finset.univ.filter (fun col : V ⊕ DigraphArc D ↦
          Matrix.blockDilation (digraphArcIncMatrix ℝ D) (Sum.inl v) col ≠ 0) =
        (Finset.univ.filter fun e : DigraphArc D ↦ e.1.2 = v).map
            ⟨@Sum.inr V (DigraphArc D), Sum.inr_injective⟩ ∪
          (Finset.univ.filter fun e : DigraphArc D ↦ e.1.1 = v).map
            ⟨@Sum.inr V (DigraphArc D), Sum.inr_injective⟩ := by
    ext (w | e)
    · simp [Matrix.blockDilation_apply_inl_inl]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inr.injEq, exists_eq_right,
        Matrix.blockDilation_apply_inl_inr]
      rw [digraphArcIncMatrix_apply_of_isLoopless ℝ hD.isLoopless]
      have hne : e.1.1 ≠ e.1.2 := hD.isLoopless.ne_of_adj e.2
      by_cases hv2 : v = e.1.2
      · subst hv2
        simp [eq_comm]
      · by_cases hv1 : v = e.1.1
        · subst hv1
          simp [hne, eq_comm]
        · simp [hv2, hv1, eq_comm]
  have hdisj :
      Disjoint
        ((Finset.univ.filter fun e : DigraphArc D ↦ e.1.2 = v).map
          ⟨@Sum.inr V (DigraphArc D), Sum.inr_injective⟩)
        ((Finset.univ.filter fun e : DigraphArc D ↦ e.1.1 = v).map
          ⟨@Sum.inr V (DigraphArc D), Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    rintro _ h1 h2
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at h1 h2
    obtain ⟨e₁, he₁, rfl⟩ := h1
    obtain ⟨e₂, he₂, hinj⟩ := h2
    have heq : e₂ = e₁ := Sum.inr_injective hinj
    rw [heq] at he₂
    exact hD.isLoopless.ne_of_adj e₁.2 (he₂.trans he₁.symm)
  rw [hfilt, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  congr 1
  · refine Finset.card_bij (fun e _ ↦ e.1.1) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact he ▸ e.2
    · intro e₁ he₁ e₂ he₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      exact Subtype.ext (Prod.ext heq (he₁.trans he₂.symm))
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact ⟨⟨(u, v), hu⟩, by simp, rfl⟩
  · refine Finset.card_bij (fun e _ ↦ e.1.2) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact he ▸ e.2
    · intro e₁ he₁ e₂ he₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      exact Subtype.ext (Prod.ext (he₁.trans he₂.symm) heq)
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨⟨(v, w), hw⟩, by simp, rfl⟩

/-- Every arc row `Sum.inr e` of `Matrix.blockDilation (digraphArcIncMatrix ℝ D)` for a loopless
digraph `D` has exactly `2` nonzero entries. -/
theorem rowNonzeros_blockDilation_digraphArcIncMatrix_inr [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsLoopless) (e : DigraphArc D) :
    rowNonzeros (Matrix.blockDilation (digraphArcIncMatrix ℝ D)) (Sum.inr e) = 2 := by
  classical
  rw [rowNonzeros_def]
  have hne : e.1.1 ≠ e.1.2 := hD.ne_of_adj e.2
  have hfilt :
      Finset.univ.filter (fun col : V ⊕ DigraphArc D ↦
          Matrix.blockDilation (digraphArcIncMatrix ℝ D) (Sum.inr e) col ≠ 0) =
        {Sum.inl e.1.1, Sum.inl e.1.2} := by
    ext (w | f)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Sum.inl.injEq, Matrix.blockDilation_apply_inr_inl, star_trivial]
      rw [digraphArcIncMatrix_apply_of_isLoopless ℝ hD]
      by_cases hw2 : w = e.1.2
      · simp [hw2]
      · by_cases hw1 : w = e.1.1 <;> simp [hw2, hw1, hne]
    · simp [Matrix.blockDilation_apply_inr_inr]
  rw [hfilt, Finset.card_pair (Sum.inl_injective.ne hne)]

/-- Matrix sparsity of `Matrix.blockDilation (digraphArcIncMatrix ℝ D)` for an oriented digraph
with at least one arc: `max (sup_v (inDegree v + outDegree v)) 2`. -/
theorem matrixSparsity_blockDilation_digraphArcIncMatrix [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOriented) (hne : D ≠ ⊥) :
    matrixSparsity (Matrix.blockDilation (digraphArcIncMatrix ℝ D)) =
      max (Finset.univ.sup fun v : V ↦ D.inDegree v + D.outDegree v) 2 := by
  obtain ⟨u, v, huv⟩ : ∃ u v : V, D.Adj u v := by
    by_contra h
    push Not at h
    exact hne (Digraph.ext (funext₂ fun u v ↦ propext ⟨fun huv ↦ (h u v huv).elim, False.elim⟩))
  rw [matrixSparsity_def]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup_le_iff]
    rintro (w | e) _
    · rw [rowNonzeros_blockDilation_digraphArcIncMatrix_inl hD w]
      exact le_trans
        (Finset.le_sup (f := fun v : V ↦ D.inDegree v + D.outDegree v) (Finset.mem_univ w))
        (le_max_left _ _)
    · rw [rowNonzeros_blockDilation_digraphArcIncMatrix_inr hD.isLoopless e]
      exact le_max_right _ _
  · rw [max_le_iff]
    refine ⟨?_, ?_⟩
    · rw [Finset.sup_le_iff]
      intro w _
      rw [← rowNonzeros_blockDilation_digraphArcIncMatrix_inl hD w]
      exact Finset.le_sup (Finset.mem_univ (Sum.inl w))
    · have harc : (Sum.inr ⟨(u, v), huv⟩ : V ⊕ DigraphArc D) ∈ Finset.univ := Finset.mem_univ _
      rw [← rowNonzeros_blockDilation_digraphArcIncMatrix_inr hD.isLoopless ⟨(u, v), huv⟩]
      exact Finset.le_sup (f := rowNonzeros (Matrix.blockDilation (digraphArcIncMatrix ℝ D))) harc

private lemma mem_spectrum_matrix_iff_exists_mulVec' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (μ : ℝ) :
    μ ∈ spectrum ℝ M ↔ ∃ v : ι → ℝ, v ≠ 0 ∧ M.mulVec v = μ • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    sub_eq_zero, eq_comm]

private lemma smul_sum_elim {m n R : Type*} [SMul R R] (μ : R) (u : m → R) (v : n → R) :
    μ • Sum.elim u v = Sum.elim (μ • u) (μ • v) := by
  funext x
  cases x <;> rfl

/-- Nonzero eigenvalues of `Matrix.blockDilation B` correspond to squares in
`spectrum ℝ (B * Bᵀ)`. -/
theorem mem_spectrum_blockDilation_iff_sq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (B : Matrix m n ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    μ ∈ spectrum ℝ (Matrix.blockDilation B) ↔ μ ^ 2 ∈ spectrum ℝ (B * Bᵀ) := by
  rw [mem_spectrum_matrix_iff_exists_mulVec', mem_spectrum_matrix_iff_exists_mulVec']
  have hB : Bᴴ = Bᵀ := by ext i j; simp [Matrix.conjTranspose_apply, star_trivial]
  constructor
  · rintro ⟨z, hz0, hz_eig⟩
    let u : m → ℝ := z ∘ Sum.inl
    let v : n → ℝ := z ∘ Sum.inr
    have hz_elim : Sum.elim u v = z := by ext (i | j) <;> rfl
    rw [← hz_elim, Matrix.blockDilation_def, hB, Matrix.fromBlocks_mulVec] at hz_eig
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, zero_add, add_zero,
      smul_sum_elim] at hz_eig
    have hu_eq : B.mulVec v = μ • u := funext fun i ↦ congrFun hz_eig (Sum.inl i)
    have hv_eq : Bᵀ.mulVec u = μ • v := funext fun j ↦ congrFun hz_eig (Sum.inr j)
    have hu0 : u ≠ 0 := by
      intro hu
      have hv_zero : Bᵀ.mulVec u = 0 := by rw [hu, Matrix.mulVec_zero]
      rw [hv_zero] at hv_eq
      have hv0 : v = 0 := funext fun j ↦ (smul_eq_zero.mp (congrFun hv_eq.symm j)).resolve_left hμ
      apply hz0
      rw [← hz_elim, hu, hv0]
      ext (i | j) <;> rfl
    refine ⟨u, hu0, ?_⟩
    rw [← Matrix.mulVec_mulVec, hv_eq, Matrix.mulVec_smul, hu_eq, smul_smul, sq]
  · rintro ⟨u, hu0, hu_eig⟩
    let v : n → ℝ := μ⁻¹ • Bᵀ.mulVec u
    let z : m ⊕ n → ℝ := Sum.elim u v
    have hz0 : z ≠ 0 := by
      intro h0
      apply hu0
      ext i
      exact congrFun h0 (Sum.inl i)
    refine ⟨z, hz0, ?_⟩
    rw [Matrix.blockDilation_def, hB, Matrix.fromBlocks_mulVec]
    simp only [z, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, zero_add, add_zero,
      smul_sum_elim]
    congr 1
    · rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hu_eig, smul_smul, sq, ← mul_assoc,
        inv_mul_cancel₀ hμ, one_mul]
    · simp only [v, smul_smul, mul_inv_cancel₀ hμ, one_smul]

private lemma posSemidef_mul_transpose {m n : Type*} [Finite m] [Fintype n] (B : Matrix m n ℝ) :
    (B * Bᵀ).PosSemidef := by
  let _ := Fintype.ofFinite m
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
  · rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((Bᵀ *ᵥ x) i)

/-- Exact square-root correspondence between `nonzeroAbsSpectrum (Matrix.blockDilation B)` and
`nonzeroAbsSpectrum (B * Bᵀ)`. -/
theorem nonzeroAbsSpectrum_blockDilation_eq_sqrt {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (B : Matrix m n ℝ) :
    nonzeroAbsSpectrum (Matrix.blockDilation B) =
      Real.sqrt '' nonzeroAbsSpectrum (B * Bᵀ) := by
  have hpsd := posSemidef_mul_transpose B
  ext x
  simp only [nonzeroAbsSpectrum_def, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨μ, ⟨hμ, hμ0⟩, rfl⟩
    have hμ2 : μ ^ 2 ∈ spectrum ℝ (B * Bᵀ) := (mem_spectrum_blockDilation_iff_sq B hμ0).mp hμ
    have hμ2_0 : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ0
    refine ⟨|μ ^ 2|, ⟨μ ^ 2, ⟨hμ2, hμ2_0⟩, rfl⟩, ?_⟩
    rw [abs_of_nonneg (sq_nonneg μ), Real.sqrt_sq_eq_abs]
  · rintro ⟨y, ⟨lam, ⟨hlam, hlam0⟩, rfl⟩, rfl⟩
    have hlam_nn : 0 ≤ lam := by
      rw [hpsd.isHermitian.spectrum_real_eq_range_eigenvalues] at hlam
      obtain ⟨i, rfl⟩ := hlam
      exact hpsd.eigenvalues_nonneg i
    have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nn (Ne.symm hlam0)
    have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
    refine ⟨Real.sqrt lam, ⟨(mem_spectrum_blockDilation_iff_sq B hsq_pos.ne').mpr ?_,
      hsq_pos.ne'⟩, ?_⟩
    · rwa [Real.sq_sqrt hlam_nn]
    · rw [abs_of_nonneg hlam_nn, abs_of_pos hsq_pos]

/-- Exact finite condition number identity for the Hermitian block dilation:
$\kappa(H(B)) = \sqrt{\kappa(B B^{\mathsf{T}})}$. -/
theorem finiteConditionNumber_blockDilation_eq_sqrt {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (B : Matrix m n ℝ) :
    finiteConditionNumber (Matrix.blockDilation B) =
      Real.sqrt (finiteConditionNumber (B * Bᵀ)) := by
  by_cases hne : (nonzeroAbsSpectrum (B * Bᵀ)).Nonempty
  · have hm_mem : minAbsNonzeroEigenvalue (B * Bᵀ) ∈ nonzeroAbsSpectrum (B * Bᵀ) :=
      (finite_nonzeroAbsSpectrum _).isClosed.csInf_mem hne (bddBelow_nonzeroAbsSpectrum _)
    have hM_mem : maxAbsEigenvalue (B * Bᵀ) ∈ nonzeroAbsSpectrum (B * Bᵀ) :=
      (finite_nonzeroAbsSpectrum _).isClosed.csSup_mem hne (bddAbove_nonzeroAbsSpectrum _)
    have hm_sqrt : Real.sqrt (minAbsNonzeroEigenvalue (B * Bᵀ)) ∈
        nonzeroAbsSpectrum (Matrix.blockDilation B) := by
      rw [nonzeroAbsSpectrum_blockDilation_eq_sqrt]
      exact ⟨_, hm_mem, rfl⟩
    have hM_sqrt : Real.sqrt (maxAbsEigenvalue (B * Bᵀ)) ∈
        nonzeroAbsSpectrum (Matrix.blockDilation B) := by
      rw [nonzeroAbsSpectrum_blockDilation_eq_sqrt]
      exact ⟨_, hM_mem, rfl⟩
    have hbounds : ∀ x ∈ nonzeroAbsSpectrum (Matrix.blockDilation B),
        Real.sqrt (minAbsNonzeroEigenvalue (B * Bᵀ)) ≤ x ∧
          x ≤ Real.sqrt (maxAbsEigenvalue (B * Bᵀ)) := by
      intro x hx
      rw [nonzeroAbsSpectrum_blockDilation_eq_sqrt] at hx
      rcases hx with ⟨y, hy, rfl⟩
      exact ⟨Real.sqrt_le_sqrt (csInf_le (bddBelow_nonzeroAbsSpectrum _) hy),
        Real.sqrt_le_sqrt (le_csSup (bddAbove_nonzeroAbsSpectrum _) hy)⟩
    rw [finiteConditionNumber_eq_div_of_bounds hm_sqrt hM_sqrt hbounds,
      ← Real.sqrt_div (pos_of_mem_nonzeroAbsSpectrum hM_mem).le, ← finiteConditionNumber_def]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hbd : nonzeroAbsSpectrum (Matrix.blockDilation B) = ∅ := by
      rw [nonzeroAbsSpectrum_blockDilation_eq_sqrt, hne, Set.image_empty]
    simp [finiteConditionNumber_def, maxAbsEigenvalue_def, minAbsNonzeroEigenvalue_def, hne, hbd]

/-- For any orientation `D` of an undirected simple graph `G`, the condition number of the
Hermitian block dilation of `digraphArcIncMatrix ℝ D` equals $\sqrt{\kappa(L(G))}$. -/
theorem isOrientationOf_finiteConditionNumber_blockDilation [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj] [DecidableRel G.Adj]
    (hD : D.IsOrientationOf G) :
    finiteConditionNumber (Matrix.blockDilation (digraphArcIncMatrix ℝ D)) =
      Real.sqrt (finiteConditionNumber (G.lapMatrix ℝ)) := by
  rw [finiteConditionNumber_blockDilation_eq_sqrt,
    isOrientationOf_digraphArcIncMatrix_mul_transpose ℝ hD]

end DigraphIncidence

end Papers.arxiv_2509_00913

end
