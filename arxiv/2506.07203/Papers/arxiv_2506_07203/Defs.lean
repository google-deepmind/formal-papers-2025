module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Woocheol Choi, Piljae Jang, "Adaptive
   Consensus with Exponential Decay", arXiv:2506.07203 (v1), https://arxiv.org/abs/2506.07203v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import PaperLib.Dynamics.Flow.Consensus.Basic
public import PaperLib.Optimization.Control.Riccati.ContinuousAlgebraic
public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Order

/-!
# Adaptive Consensus with Concurrent Learning and Quantized Communication: Foundations

This module formalizes the graph-theoretic, Riccati-theoretic, concurrent-learning, and
uniform-quantization foundations for uncertain linear multi-agent consensus in Lean with standard
axioms, corresponding to Woocheol Choi and Piljae Jang, *Adaptive Consensus with Exponential
Decay*, `arXiv:2506.07203v1`:

1. **Graph Laplacian identities and variational/spectral algebraic connectivity**:
   degree-sum and neighbor-cardinality formulas, Laplacian decomposition and pairwise action, and
   both characterizations of `SimpleGraph.algebraicConnectivity` as the Rayleigh-quotient minimum
   on $\mathbf{1}_n^\perp \setminus \{0\}$ and as the smallest positive Laplacian eigenvalue
   $\lambda_2(\mathcal{L})$ of a connected graph.
2. **Stacked multi-agent vectors, consensus error, and Kronecker quadratic inequalities**:
   stacking/unstacking equivalences between `Fin n → Fin d → ℝ` and `Fin n × Fin d → ℝ`, empirical
   agent mean `agentMean`, centered consensus error `consensusErr`, Kronecker Laplacian action and
   mean-shift invariance, positive semidefiniteness of $(2\alpha \mathcal{L}^2 - \mathcal{L})$ for
   $\alpha \ge 1 / (2 \alpha(\mathcal{L}))$ and of Kronecker products of positive semidefinite
   matrices, the positive rate `lyapunovStateRate`, Kronecker Rayleigh/Loewner inequalities, and
   pairwise configuration-diameter bounds via `Dynamics.configDiam`.
3. **Stabilizable CARE solutions, uncertain multi-agent dynamics, and concurrent learning**:
   existence and uniqueness of a positive-definite solution `areSolution` to
   $A^\top P + P A - P B B^\top P + I_p = 0$ under continuous-time stabilizability, feedback gain
   $K = -B^\top P$, open-loop and closed-loop state drifts together with their Kronecker vectorial
   identity, historical regressor stack `historyStack` and Gram matrix `historyGram`, equivalence
   of the full-row-rank concurrent-learning condition `IsConditionOne` with positive definiteness
   of each `historyGram`, uniform positive coercivity rate `conditionOneRate`, and the concurrent
   learning parameter update drift `concurrentUpdateDrift`.
4. **Uniform quantizer and quantized consensus protocol**:
   scalar and vector mid-tread uniform quantizers `uniformQuantizer` and `vecQuantizer` with step
   $\sigma > 0$, sharp scalar accuracy $|q_u(x) - x| \le \sigma / 2$ with attainment at
   $x = \sigma / 2$, Euclidean vector error bounds $\sqrt{d}\,(\sigma / 2)$ and $d\,(\sigma / 2)$,
   and the quantized control, state drift, and concurrent-learning parameter update drift.

## Main declarations

- **Graph Laplacian and algebraic connectivity**:
  `degMatrix_apply_eq_sum_adjMatrix`, `degMatrix_apply_eq_card_neighborFinset`,
  `lapMatrix_eq_degMatrix_sub_adjMatrix`, `lapMatrix_mulVec_ones`, `lapMatrix_mulVec_const`,
  `lapMatrix_mulVec_apply_sum_adjMatrix`, `isLeast_rayleigh_algebraicConnectivity`,
  `algebraicConnectivity_pos_of_connected`, `algebraicConnectivity_eq_ascLapEigenvalue_one`,
  `isLeast_pos_eigenvalue_algebraicConnectivity`.
- **Stacked multi-agent vectors and Kronecker spectral bounds**:
  `stackVec`, `unstackVec`, `dotProduct_stackVec`, `agentMean`, `consensusErr`,
  `stackConsensusErr`, `sum_consensusErr_eq_zero`, `kronecker_mulVec_stackVec`,
  `one_kronecker_mulVec_stackVec`, `kronecker_lapMatrix_mulVec_stackVec`,
  `kronecker_lapMatrix_mulVec_stackVec_const`, `dotProduct_kronecker_lapMatrix_consensusErr`,
  `dotProduct_kronecker_lapMatrix_sq_consensusErr`, `posSemidef_two_mul_smul_lapMatrix_sq_sub`,
  `posSemidef_kronecker`, `posSemidef_kronecker_lapMatrix_sq_sub_mul_feedback`,
  `lyapunovStateRate`, `lyapunovStateRate_pos`,
  `algebraicConnectivity_mul_consensusErr_le_lapMatrix_kronecker_one`,
  `dotProduct_lapMatrix_kronecker_le_trace_add_one`,
  `lyapunovStateRate_mul_lapMatrix_kronecker_le_one`,
  `lyapunovStateRate_mul_le_dissipation_quadForm`, `split_lapMatrix_kronecker_one_ge`,
  `posDefMinBound`, `posDefMinBound_pos`, `consensusErr_mul_le_lapMatrix_kronecker_posDef`,
  `exists_pos_consensusErr_le_lapMatrix_kronecker_posDef`,
  `norm_sq_toLp_sub_le_two_mul_consensusErr`, `configDiam_toLp_le_sqrt_consensusErr`,
  `configDiam_toLp_sq_le_consensusErr`.
- **CARE, adaptive control dynamics, and Concurrent Learning Condition 1**:
  `IsConsensusARE`, `isConsensusARE_iff_posDef_and_isContinuousARE`,
  `existsUnique_isConsensusARE_of_isContinuousStabilizable`,
  `isStabilizingCARE_of_isConsensusARE`, `areSolution`, `areSolution_spec`, `feedbackGain`,
  `openLoopDrift`, `IsOpenLoopDynamics`, `adaptiveControl`, `paramErr`, `closedLoopStateDrift`,
  `openLoopDrift_adaptiveControl_eq_closedLoopStateDrift`, `stackVec_closedLoopStateDrift`,
  `historyStack`, `historyGram`, `historyStack_mul_transpose_eq_historyGram`,
  `posSemidef_historyGram`, `IsConditionOne`, `isConditionOne_iff_posDef_historyGram`,
  `conditionOneRate`, `conditionOneRate_pos`, `conditionOneRate_mul_dotProduct_le`,
  `exists_pos_conditionOne_bound`, `concurrentUpdateDrift`,
  `sum_paramErr_dotProduct_eq_stackVec_dotProduct`.
- **Uniform quantizer and quantized consensus protocol**:
  `uniformQuantizer`, `quantizerErr`, `neg_div_two_lt_quantizerErr`, `quantizerErr_le`,
  `abs_uniformQuantizer_sub_le`, `abs_uniformQuantizer_sub_half`, `vecQuantizer`,
  `vecQuantizerErr`, `dotProduct_vecQuantizerErr_le`, `norm_toLp_vecQuantizer_sub_le_sqrt`,
  `norm_toLp_vecQuantizer_sub_le`, `quantizedControl`, `quantizedStateDrift`,
  `openLoopDrift_quantizedControl_eq_quantizedStateDrift`,
  `quantizedStateDrift_eq_closedLoopStateDrift_add_err`, `stackVec_quantizedStateDrift`,
  `quantizedUpdateDrift`.

## Source correspondence

Corresponds to `AdCL_v7.tex` (`arXiv:2506.07203v1`):
- Section 2.1 (`\label{section2}`, lines 160–175, Definition 2.1):
  `degMatrix_apply_eq_sum_adjMatrix`, `degMatrix_apply_eq_card_neighborFinset`,
  `lapMatrix_eq_degMatrix_sub_adjMatrix`, `lapMatrix_mulVec_ones`,
  `lapMatrix_mulVec_apply_sum_adjMatrix`, `isLeast_rayleigh_algebraicConnectivity`,
  `algebraicConnectivity_pos_of_connected`, `algebraicConnectivity_eq_ascLapEigenvalue_one`,
  `isLeast_pos_eigenvalue_algebraicConnectivity`.
- Section 2.2 (`\label{eq-2-1}`,
  Assumption 1, Condition 1, lines 176–242):
  `IsConsensusARE`, `existsUnique_isConsensusARE_of_isContinuousStabilizable`, `areSolution`,
  `feedbackGain`, `IsOpenLoopDynamics`, `adaptiveControl`, `paramErr`, `closedLoopStateDrift`,
  `stackVec_closedLoopStateDrift`, `historyStack`, `historyGram`, `IsConditionOne`,
  `isConditionOne_iff_posDef_historyGram`, `conditionOneRate`, `exists_pos_conditionOne_bound`,
  `concurrentUpdateDrift`.
- Section 2.3 (`\label{eq-2-3}`, lines 245–269):
  `uniformQuantizer`, `quantizerErr`, `abs_uniformQuantizer_sub_le`,
  `abs_uniformQuantizer_sub_half`, `vecQuantizer`, `vecQuantizerErr`,
  `norm_toLp_vecQuantizer_sub_le_sqrt`, `norm_toLp_vecQuantizer_sub_le`, `quantizedControl`,
  `quantizedStateDrift`, `quantizedUpdateDrift`.
- Sections 3–4 Kronecker quadratic & Lyapunov estimates (`\label{eq-3-6}`, lines 314–338 and
  452–465):
  `posSemidef_two_mul_smul_lapMatrix_sq_sub`, `posSemidef_kronecker`,
  `posSemidef_kronecker_lapMatrix_sq_sub_mul_feedback`, `lyapunovStateRate`,
  `lyapunovStateRate_mul_lapMatrix_kronecker_le_one`,
  `lyapunovStateRate_mul_le_dissipation_quadForm`, `split_lapMatrix_kronecker_one_ge`,
  `configDiam_toLp_sq_le_consensusErr`.

## Formalization notes

- In Condition 1 (line 222) and lines 316, 320, 376, 439, 450, the preprint writes indices
  $i \in \{1, \dots, m\}$ and upper limit $p$ (or mixed summation index $j$ with summand index
  $k$) for the $r$ stored historical regressor matrices of each agent $i \in \{1, \dots, n\}$;
  `historyStack` and `historyGram` index agents by `i : Fin n` and historical samples by
  `k : Fin r`, with `historyStack Φ tHist xHist i` of size $m \times (r \times q)$ so that
  $Z_i Z_i^\top = \sum_{k=1}^r \Phi_i^\top(t_{i,k}, x_{i,k}) \Phi_i(t_{i,k}, x_{i,k}) \in
  \mathbb{R}^{m \times m}$.
- In Section 3 (line 322), positive semidefiniteness of $2\alpha \mathcal{L}^2 - \mathcal{L}$
  uses the coupling-gain threshold $\alpha \ge 1 / (2 \alpha(\mathcal{L}))$, made explicit as a
  hypothesis on `posSemidef_two_mul_smul_lapMatrix_sq_sub` and
  `lyapunovStateRate_mul_le_dissipation_quadForm`.
-/

@[expose] public section

namespace Papers.arxiv_2506_07203

open PaperLib Set
open scoped Matrix Kronecker InnerProductSpace

section PrivateAlgebraHelpers

private lemma nontrivial_fin_of_two_le {n : ℕ} (hn : 2 ≤ n) : Nontrivial (Fin n) :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩

private lemma dotProduct_mulVec_symm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (x y : ι → ℝ) : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← hM.eq, Matrix.vecMul_transpose, dotProduct_comm, hM.eq]

private lemma transpose_mulVec_dotProduct {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M : Matrix ι₁ ι₂ ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) : Mᵀ *ᵥ x ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]

private lemma spectral_quadForm_expansion {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hH : S.IsHermitian) (y : Fin d → ℝ) :
    let q := hH.eigenvectorBasis
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 y
    (y ⬝ᵥ y = ∑ i : Fin d, (q.repr v i) ^ 2) ∧
      (y ⬝ᵥ (S *ᵥ y) = ∑ i : Fin d, hH.eigenvalues i * (q.repr v i) ^ 2) ∧
      (y ⬝ᵥ ((S ^ 2) *ᵥ y) = ∑ i : Fin d, (hH.eigenvalues i) ^ 2 * (q.repr v i) ^ 2) := by
  intro q v
  let Sv : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (S *ᵥ y)
  have hrepr : ∀ i : Fin d, q.repr Sv i = hH.eigenvalues i * q.repr v i := fun i ↦ by
    rw [q.repr_apply_apply, q.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, v, Sv]
    rw [dotProduct_comm, ← dotProduct_mulVec_symm hH.isSymm y ⇑(q i),
      hH.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul]
  have hnorm : y ⬝ᵥ y = ∑ i : Fin d, (q.repr v i) ^ 2 := by
    calc y ⬝ᵥ y = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [v, dotProduct, sq, Real.norm_eq_abs]
      _ = ‖q.repr v‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = ∑ i : Fin d, (q.repr v i) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  have hquad1 : y ⬝ᵥ (S *ᵥ y) = ∑ i : Fin d, hH.eigenvalues i * (q.repr v i) ^ 2 := by
    calc y ⬝ᵥ (S *ᵥ y)
        = ⟪v, Sv⟫_ℝ := by rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
      _ = ⟪q.repr v, q.repr Sv⟫_ℝ := (q.repr.inner_map_map v Sv).symm
      _ = ∑ i : Fin d, hH.eigenvalues i * (q.repr v i) ^ 2 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          simp only [dotProduct, hrepr]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hquad2 : y ⬝ᵥ ((S ^ 2) *ᵥ y) = ∑ i : Fin d, (hH.eigenvalues i) ^ 2 * (q.repr v i) ^ 2 := by
    have hS2 : y ⬝ᵥ ((S ^ 2) *ᵥ y) = (S *ᵥ y) ⬝ᵥ (S *ᵥ y) := by
      rw [sq, ← Matrix.mulVec_mulVec, dotProduct_mulVec_symm hH.isSymm y (S *ᵥ y)]
    calc y ⬝ᵥ ((S ^ 2) *ᵥ y)
        = ‖Sv‖ ^ 2 := by
          rw [hS2, EuclideanSpace.norm_sq_eq]; simp [Sv, dotProduct, sq, Real.norm_eq_abs]
      _ = ‖q.repr Sv‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = ∑ i : Fin d, (hH.eigenvalues i) ^ 2 * (q.repr v i) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Real.norm_eq_abs, sq_abs, hrepr]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact ⟨hnorm, hquad1, hquad2⟩

end PrivateAlgebraHelpers

/-! ### 1. Graph Laplacian Identities and Algebraic Connectivity -/

section GraphLaplacian

variable {n : ℕ}

/-- Diagonal degree-sum identity: `G.degMatrix ℝ i i = ∑ j, G.adjMatrix ℝ i j`. -/
theorem degMatrix_apply_eq_sum_adjMatrix (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) :
    G.degMatrix ℝ i i = ∑ j : Fin n, G.adjMatrix ℝ i j := by
  simp only [SimpleGraph.degMatrix, Matrix.diagonal_apply_eq, SimpleGraph.adjMatrix_apply]
  exact G.degree_eq_sum_if_adj i

/-- Diagonal neighbor-cardinality identity: `G.degMatrix ℝ i i = (G.neighborFinset i).card`. -/
theorem degMatrix_apply_eq_card_neighborFinset (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) :
    G.degMatrix ℝ i i = ((G.neighborFinset i).card : ℝ) := by
  simp [SimpleGraph.degMatrix, SimpleGraph.card_neighborFinset_eq_degree]

/-- Combinatorial Laplacian decomposition $\mathcal{L}(G) = \Delta(G) - \mathcal{A}(G)$. -/
theorem lapMatrix_eq_degMatrix_sub_adjMatrix (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.lapMatrix ℝ = G.degMatrix ℝ - G.adjMatrix ℝ := rfl

/-- The all-ones vector lies in the kernel of the combinatorial graph Laplacian. -/
theorem lapMatrix_mulVec_ones (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.lapMatrix ℝ *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = 0 :=
  G.lapMatrix_mulVec_one_eq_zero ℝ

/-- Every constant vector `fun _ ↦ c` lies in the kernel of `G.lapMatrix ℝ`. -/
theorem lapMatrix_mulVec_const (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ) :
    G.lapMatrix ℝ *ᵥ (fun _ : Fin n ↦ c) = 0 := by
  have h : (fun _ : Fin n ↦ c) = c • (1 : Fin n → ℝ) := by ext; simp
  rw [h, Matrix.mulVec_smul, G.lapMatrix_mulVec_one_eq_zero ℝ, smul_zero]

/-- Pairwise difference formula `(G.lapMatrix ℝ *ᵥ u) i = ∑ j, G.adjMatrix ℝ i j * (u i - u j)`. -/
theorem lapMatrix_mulVec_apply_sum_adjMatrix (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n → ℝ) (i : Fin n) :
    (G.lapMatrix ℝ *ᵥ u) i = ∑ j : Fin n, G.adjMatrix ℝ i j * (u i - u j) := by
  rw [G.lapMatrix_mulVec_apply' i u]
  have hflt : (∑ j ∈ G.neighborFinset i, (u i - u j)) =
      ∑ j : Fin n, if j ∈ G.neighborFinset i then u i - u j else 0 := by
    rw [← Finset.sum_filter, Finset.filter_univ_mem]
  rw [hflt]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.adjMatrix_apply]
  split_ifs <;> ring

/-- Variational Rayleigh-quotient characterization of `SimpleGraph.algebraicConnectivity` for
`2 ≤ n`. -/
theorem isLeast_rayleigh_algebraicConnectivity (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) :
    IsLeast { r : ℝ | ∃ x : Fin n → ℝ,
        x ⬝ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = 0 ∧ x ≠ 0 ∧
          r = (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) / (x ⬝ᵥ x) }
      G.algebraicConnectivity := by
  let _ : Nontrivial (Fin n) := nontrivial_fin_of_two_le hn
  refine ⟨?_, ?_⟩
  · obtain ⟨u, hu1, hu0, heig⟩ := SimpleGraph.exists_unit_eigenvector_algebraicConnectivity G
    have hu_dot : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using hu1
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_dot
    have hu_ones : u ⬝ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = 0 := by simpa [dotProduct] using hu0
    refine ⟨u, hu_ones, hu_ne, ?_⟩
    rw [heig, dotProduct_smul, smul_eq_mul, hu_dot, mul_one, div_one]
  · rintro r ⟨x, hx_ones, hx_ne, rfl⟩
    have hx0 : ∑ i : Fin n, x i = 0 := by simpa [dotProduct] using hx_ones
    have hx_pos : 0 < x ⬝ᵥ x := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx_ne
      have hsum : 0 < ∑ i : Fin n, x i ^ 2 :=
        Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
      simpa [dotProduct, sq] using hsum
    exact (le_div_iff₀ hx_pos).mpr (SimpleGraph.lapMatrix_rayleigh_sandwich G hx0).1

/-- For `2 ≤ n`, every connected graph on `Fin n` has strictly positive algebraic connectivity. -/
theorem algebraicConnectivity_pos_of_connected (G : SimpleGraph (Fin n)) (hn : 2 ≤ n)
    (hG : G.Connected) : 0 < G.algebraicConnectivity := by
  let _ : Nontrivial (Fin n) := nontrivial_fin_of_two_le hn
  exact (SimpleGraph.algebraicConnectivity_pos_iff_connected G).mpr hG

/-- For `2 ≤ n`, `G.algebraicConnectivity` equals `G.ascLapEigenvalue ⟨1, ...⟩`. -/
theorem algebraicConnectivity_eq_ascLapEigenvalue_one (G : SimpleGraph (Fin n)) (hn : 2 ≤ n) :
    G.algebraicConnectivity =
      G.ascLapEigenvalue ⟨1, by simp only [Fintype.card_fin]; omega⟩ := by
  let _ : Nontrivial (Fin n) := nontrivial_fin_of_two_le hn
  exact (SimpleGraph.ascLapEigenvalue_one_eq_algebraicConnectivity G).symm

/-- Spectral characterization of `SimpleGraph.algebraicConnectivity`: for `2 ≤ n` and connected
`G`, `G.algebraicConnectivity` is the smallest strictly positive eigenvalue of `G.lapMatrix ℝ`. -/
theorem isLeast_pos_eigenvalue_algebraicConnectivity (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 2 ≤ n) (hG : G.Connected) :
    IsLeast { μ : ℝ | 0 < μ ∧ ∃ x : Fin n → ℝ, x ≠ 0 ∧ G.lapMatrix ℝ *ᵥ x = μ • x }
      G.algebraicConnectivity := by
  let _ : Nontrivial (Fin n) := nontrivial_fin_of_two_le hn
  refine ⟨⟨algebraicConnectivity_pos_of_connected G hn hG, ?_⟩, ?_⟩
  · obtain ⟨u, hu1, _, heig⟩ := SimpleGraph.exists_unit_eigenvector_algebraicConnectivity G
    exact ⟨u, fun h0 ↦ by simp [h0] at hu1, heig⟩
  · rintro μ ⟨hμ_pos, x, hx_ne, heig⟩
    have hker : (fun _ : Fin n ↦ (1 : ℝ)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = 0 := by
      rw [dotProduct_mulVec_symm (G.isSymm_lapMatrix ℝ), lapMatrix_mulVec_ones, dotProduct_zero]
    rw [heig, dotProduct_smul, smul_eq_mul] at hker
    have hx_sum : ∑ i : Fin n, x i = 0 := by
      have h1 : (fun _ : Fin n ↦ (1 : ℝ)) ⬝ᵥ x = 0 :=
        (mul_eq_zero.mp hker).resolve_left hμ_pos.ne'
      simpa [dotProduct] using h1
    exact SimpleGraph.algebraicConnectivity_le_of_eigenvector G hx_ne hx_sum heig

end GraphLaplacian

/-! ### 2. Stacked Multi-Agent Vectors, Consensus Error, and Kronecker Quadratic Bounds -/

section StackedAndKronecker

variable {n p q d : ℕ}

/-- Stacks an `n`-agent family `x : Fin n → Fin d → ℝ` into `Fin n × Fin d → ℝ`. -/
def stackVec (x : Fin n → Fin d → ℝ) : Fin n × Fin d → ℝ := fun ij ↦ x ij.1 ij.2

theorem stackVec_def (x : Fin n → Fin d → ℝ) : stackVec x = fun ij ↦ x ij.1 ij.2 := rfl

@[simp, grind =] lemma stackVec_apply (x : Fin n → Fin d → ℝ) (ij : Fin n × Fin d) :
    stackVec x ij = x ij.1 ij.2 := rfl

/-- Unstacks a vector `y : Fin n × Fin d → ℝ` into `Fin n → Fin d → ℝ`. -/
def unstackVec (y : Fin n × Fin d → ℝ) : Fin n → Fin d → ℝ := fun i j ↦ y (i, j)

theorem unstackVec_def (y : Fin n × Fin d → ℝ) : unstackVec y = fun i j ↦ y (i, j) := rfl

@[simp, grind =] lemma unstackVec_apply (y : Fin n × Fin d → ℝ) (i : Fin n) (j : Fin d) :
    unstackVec y i j = y (i, j) := rfl

@[simp, grind =] lemma unstackVec_stackVec (x : Fin n → Fin d → ℝ) :
    unstackVec (stackVec x) = x := rfl

@[simp, grind =] lemma stackVec_unstackVec (y : Fin n × Fin d → ℝ) :
    stackVec (unstackVec y) = y := funext fun ⟨_, _⟩ ↦ rfl

@[simp] lemma stackVec_zero : stackVec (0 : Fin n → Fin d → ℝ) = 0 := rfl
@[simp] lemma stackVec_add (x y : Fin n → Fin d → ℝ) :
    stackVec (x + y) = stackVec x + stackVec y := rfl
@[simp] lemma stackVec_sub (x y : Fin n → Fin d → ℝ) :
    stackVec (x - y) = stackVec x - stackVec y := rfl
@[simp] lemma stackVec_neg (x : Fin n → Fin d → ℝ) : stackVec (-x) = -stackVec x := rfl
@[simp] lemma stackVec_smul (c : ℝ) (x : Fin n → Fin d → ℝ) :
    stackVec (c • x) = c • stackVec x := rfl

/-- The dot product of stacked multi-agent vectors equals the sum of per-agent dot products. -/
theorem dotProduct_stackVec (x y : Fin n → Fin d → ℝ) :
    stackVec x ⬝ᵥ stackVec y = ∑ i : Fin n, x i ⬝ᵥ y i := by
  simp only [dotProduct, stackVec_apply, ← Finset.univ_product_univ, Finset.sum_product]

/-- Squared Euclidean `L²` norm of `stackVec x` as a dot product. -/
theorem norm_sq_toLp_stackVec (x : Fin n → Fin d → ℝ) :
    ‖WithLp.toLp 2 (stackVec x)‖ ^ 2 = stackVec x ⬝ᵥ stackVec x := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq, Real.norm_eq_abs]

/-- Coordinatewise differentiability within a set `s` lifts from agent trajectories to
`stackVec`. -/
theorem hasDerivWithinAt_stackVec {x : ℝ → Fin n → Fin d → ℝ} {dx : Fin n → Fin d → ℝ}
    {s : Set ℝ} {t : ℝ} (hx : ∀ i : Fin n, HasDerivWithinAt (fun τ ↦ x τ i) (dx i) s t) :
    HasDerivWithinAt (fun τ ↦ stackVec (x τ)) (stackVec dx) s t :=
  hasDerivWithinAt_pi.mpr fun ⟨i, j⟩ ↦ hasDerivWithinAt_pi.mp (hx i) j

/-- Coordinatewise differentiability lifts from agent trajectories to `stackVec`. -/
theorem hasDerivAt_stackVec {x : ℝ → Fin n → Fin d → ℝ} {dx : Fin n → Fin d → ℝ} {t : ℝ}
    (hx : ∀ i : Fin n, HasDerivAt (fun τ ↦ x τ i) (dx i) t) :
    HasDerivAt (fun τ ↦ stackVec (x τ)) (stackVec dx) t :=
  hasDerivAt_pi.mpr fun ⟨i, j⟩ ↦ hasDerivAt_pi.mp (hx i) j

/-- Empirical mean vector $\bar{x} = \frac{1}{n} \sum_{i=1}^n x_i \in \mathbb{R}^d$. -/
noncomputable def agentMean (x : Fin n → Fin d → ℝ) : Fin d → ℝ :=
  fun l ↦ (∑ i : Fin n, x i l) / (n : ℝ)

theorem agentMean_def (x : Fin n → Fin d → ℝ) :
    agentMean x = fun l ↦ (∑ i : Fin n, x i l) / (n : ℝ) := rfl

@[simp, grind =] lemma agentMean_apply (x : Fin n → Fin d → ℝ) (l : Fin d) :
    agentMean x l = (∑ i : Fin n, x i l) / (n : ℝ) := rfl

/-- Per-agent consensus error $x_i - \bar{x}$ relative to `agentMean x`. -/
noncomputable def consensusErr (x : Fin n → Fin d → ℝ) : Fin n → Fin d → ℝ :=
  fun i ↦ x i - agentMean x

theorem consensusErr_def (x : Fin n → Fin d → ℝ) : consensusErr x = fun i ↦ x i - agentMean x :=
  rfl

@[simp, grind =] lemma consensusErr_apply (x : Fin n → Fin d → ℝ) (i : Fin n) :
    consensusErr x i = x i - agentMean x := rfl

/-- Stacked consensus error vector `stackVec (consensusErr x) : Fin n × Fin d → ℝ`. -/
noncomputable def stackConsensusErr (x : Fin n → Fin d → ℝ) : Fin n × Fin d → ℝ :=
  stackVec (consensusErr x)

@[simp, grind =] theorem stackConsensusErr_def (x : Fin n → Fin d → ℝ) :
    stackConsensusErr x = stackVec (consensusErr x) := rfl

theorem consensusErr_sub_consensusErr (x : Fin n → Fin d → ℝ) (i j : Fin n) :
    consensusErr x i - consensusErr x j = x i - x j := by
  simp [sub_sub_sub_cancel_right]

/-- For `0 < n`, each coordinate of `consensusErr x` sums to `0` across all agents. -/
theorem sum_consensusErr_eq_zero (hn : 0 < n) (x : Fin n → Fin d → ℝ) (l : Fin d) :
    ∑ i : Fin n, consensusErr x i l = 0 := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [consensusErr_apply, Pi.sub_apply, agentMean_apply, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hne,
    sub_self]

/-- Block-coordinate action of any Kronecker product `S ⊗ₖ M` on `stackVec x`. -/
theorem kronecker_mulVec_stackVec (S : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin p) (Fin d) ℝ)
    (x : Fin n → Fin d → ℝ) (i : Fin n) (l : Fin p) :
    ((S ⊗ₖ M) *ᵥ stackVec x) (i, l) = (M *ᵥ ∑ j : Fin n, S i j • x j) l := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, stackVec_apply,
    ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Action of `1 ⊗ₖ M` on `stackVec x` applies `M` independently to each agent vector. -/
theorem one_kronecker_mulVec_stackVec (M : Matrix (Fin p) (Fin d) ℝ) (x : Fin n → Fin d → ℝ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M) *ᵥ stackVec x = stackVec (fun i ↦ M *ᵥ x i) := by
  ext ⟨i, l⟩
  rw [kronecker_mulVec_stackVec, stackVec_apply]
  congr 1; ext k
  simp [Matrix.one_apply, Finset.sum_apply, ite_apply]

/-- Action of `G.lapMatrix ℝ ⊗ₖ M` on `stackVec x` in terms of neighbor state differences. -/
theorem kronecker_lapMatrix_mulVec_stackVec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (M : Matrix (Fin p) (Fin d) ℝ) (x : Fin n → Fin d → ℝ) (i : Fin n) (l : Fin p) :
    ((G.lapMatrix ℝ ⊗ₖ M) *ᵥ stackVec x) (i, l) =
      (M *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (x i - x j)) l := by
  rw [kronecker_mulVec_stackVec]
  congr 1; ext k
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  simpa only [Matrix.mulVec, dotProduct] using
    lapMatrix_mulVec_apply_sum_adjMatrix G (fun j ↦ x j k) i

/-- `G.lapMatrix ℝ ⊗ₖ M` annihilates every spatially constant stacked vector `fun _ ↦ c`. -/
@[simp]
theorem kronecker_lapMatrix_mulVec_stackVec_const (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (M : Matrix (Fin p) (Fin d) ℝ) (c : Fin d → ℝ) :
    (G.lapMatrix ℝ ⊗ₖ M) *ᵥ stackVec (fun _ : Fin n ↦ c) = 0 := by
  ext ⟨i, l⟩; rw [kronecker_lapMatrix_mulVec_stackVec]; simp

private lemma stackVec_const_dotProduct_kronecker_lapMatrix (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (M : Matrix (Fin p) (Fin d) ℝ) (c : Fin p → ℝ)
    (z : Fin n × Fin d → ℝ) :
    stackVec (fun _ : Fin n ↦ c) ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ M) *ᵥ z) = 0 := by
  rw [← transpose_mulVec_dotProduct, ← Matrix.kroneckerMap_transpose,
    (G.isSymm_lapMatrix ℝ).eq, kronecker_lapMatrix_mulVec_stackVec_const, zero_dotProduct]

/-- Mean-shift invariance of Kronecker Laplacian quadratic forms. -/
theorem dotProduct_kronecker_lapMatrix_consensusErr (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (M : Matrix (Fin p) (Fin p) ℝ) (x : Fin n → Fin p → ℝ) :
    stackVec x ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ M) *ᵥ stackVec x) =
      stackVec (consensusErr x) ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ M) *ᵥ stackVec (consensusErr x)) := by
  have hdecomp : stackVec x =
      stackVec (consensusErr x) + stackVec (fun _ : Fin n ↦ agentMean x) := by
    ext ⟨i, l⟩; simp [sub_add_cancel]
  rw [hdecomp, Matrix.mulVec_add, kronecker_lapMatrix_mulVec_stackVec_const, add_zero,
    add_dotProduct, stackVec_const_dotProduct_kronecker_lapMatrix, add_zero]

/-- Mean-shift invariance on the left for `(G.lapMatrix ℝ ^ 2) ⊗ₖ M`. -/
theorem dotProduct_kronecker_lapMatrix_sq_consensusErr (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (M : Matrix (Fin p) (Fin d) ℝ) (x : Fin n → Fin p → ℝ)
    (y : Fin n × Fin d → ℝ) :
    stackVec x ⬝ᵥ (((G.lapMatrix ℝ ^ 2) ⊗ₖ M) *ᵥ y) =
      stackVec (consensusErr x) ⬝ᵥ (((G.lapMatrix ℝ ^ 2) ⊗ₖ M) *ᵥ y) := by
  have hdecomp : stackVec x =
      stackVec (consensusErr x) + stackVec (fun _ : Fin n ↦ agentMean x) := by
    ext ⟨i, l⟩; simp [sub_add_cancel]
  have hsq : (G.lapMatrix ℝ ^ 2) ⊗ₖ M =
      (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) * (G.lapMatrix ℝ ⊗ₖ M) := by
    rw [sq, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hdecomp, add_dotProduct, hsq, ← Matrix.mulVec_mulVec,
    stackVec_const_dotProduct_kronecker_lapMatrix, add_zero]

/-- Spectral polynomial positivity: for `2 ≤ n`, connected `G`, and
`1 / (2 * G.algebraicConnectivity) ≤ α`, `(2 * α) • (G.lapMatrix ℝ ^ 2) - G.lapMatrix ℝ` is
positive semidefinite. -/
theorem posSemidef_two_mul_smul_lapMatrix_sq_sub (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) (hG : G.Connected) {α : ℝ} (hα : 1 / (2 * G.algebraicConnectivity) ≤ α) :
    ((2 * α) • (G.lapMatrix ℝ ^ 2) - G.lapMatrix ℝ).PosSemidef := by
  set L : Matrix (Fin n) (Fin n) ℝ := G.lapMatrix ℝ
  have hL_symm : L.IsSymm := G.isSymm_lapMatrix ℝ
  have hL2_symm : (L ^ 2).IsSymm := by rw [sq, Matrix.IsSymm, Matrix.transpose_mul, hL_symm.eq]
  have hS_symm : ((2 * α) • (L ^ 2) - L).IsSymm := (hL2_symm.smul (2 * α)).sub hL_symm
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hS_symm) fun y ↦ ?_
  simp only [star_trivial]
  let hH := G.isHermitian_lapMatrix ℝ
  let q := hH.eigenvectorBasis
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
  have ⟨_, hquad1, hquad2⟩ := spectral_quadForm_expansion hH y
  have hexp : y ⬝ᵥ (((2 * α) • (L ^ 2) - L) *ᵥ y) =
      ∑ i : Fin n, (2 * α * (hH.eigenvalues i) ^ 2 - hH.eigenvalues i) * (q.repr v i) ^ 2 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hquad1, hquad2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp]
  have ha_pos : 0 < G.algebraicConnectivity := algebraicConnectivity_pos_of_connected G hn hG
  have h2a : 1 ≤ 2 * G.algebraicConnectivity * α := by
    have h := (div_le_iff₀ (by positivity : 0 < 2 * G.algebraicConnectivity)).mp hα
    linarith
  have hα_nn : 0 ≤ α := le_trans (by positivity) hα
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (sq_nonneg _)
  let u : Fin n → ℝ := ⇑(q i)
  have hu1 : u ⬝ᵥ u = 1 := by
    have hnorm : ‖q i‖ ^ 2 = 1 := by rw [q.orthonormal.1 i, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    simpa [u, dotProduct, sq, Real.norm_eq_abs] using hnorm
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu1
  have heig_i : L *ᵥ u = hH.eigenvalues i • u := hH.mulVec_eigenvectorBasis i
  have hlam_nn : 0 ≤ hH.eigenvalues i := by
    have hpsd := (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg u
    simpa only [star_trivial, L, heig_i, dotProduct_smul, smul_eq_mul, hu1, mul_one] using hpsd
  rcases eq_or_lt_of_le hlam_nn with hzero | hpos
  · rw [← hzero]; ring_nf; exact le_rfl
  · have hge : G.algebraicConnectivity ≤ hH.eigenvalues i :=
      (isLeast_pos_eigenvalue_algebraicConnectivity G hn hG).2 ⟨hpos, u, hu_ne, heig_i⟩
    nlinarith

/-- The Kronecker product of two real positive-semidefinite matrices is positive semidefinite. -/
theorem posSemidef_kronecker {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {S : Matrix ι₁ ι₁ ℝ} {T : Matrix ι₂ ι₂ ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef) :
    (S ⊗ₖ T).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι₁
  let _ := Fintype.ofFinite ι₂
  exact hS.kronecker hT

private lemma posSemidef_symm_mul_mul_transpose_self {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.IsSymm) (B : Matrix (Fin p) (Fin q) ℝ) : (P * B * Bᵀ * P).PosSemidef := by
  have hfac : P * B * Bᵀ * P = (Bᵀ * P)ᴴ * (Bᵀ * P) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, hP.eq]
    simp only [Matrix.mul_assoc]
  rw [hfac]; exact Matrix.posSemidef_conjTranspose_mul_self (Bᵀ * P)

/-- Kronecker feedback dissipation positivity when `1 / (2 * G.algebraicConnectivity) ≤ α`. -/
theorem posSemidef_kronecker_lapMatrix_sq_sub_mul_feedback (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 2 ≤ n) (hG : G.Connected) {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.IsSymm) (B : Matrix (Fin p) (Fin q) ℝ) {α : ℝ}
    (hα : 1 / (2 * G.algebraicConnectivity) ≤ α) :
    (((2 * α) • (G.lapMatrix ℝ ^ 2) - G.lapMatrix ℝ) ⊗ₖ (P * B * Bᵀ * P)).PosSemidef :=
  posSemidef_kronecker (posSemidef_two_mul_smul_lapMatrix_sq_sub G hn hG hα)
    (posSemidef_symm_mul_mul_transpose_self hP B)

private lemma trace_nonneg_of_posSemidef {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosSemidef) :
    0 ≤ P.trace := by
  rw [Matrix.trace]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have h := hP.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))
  simpa [Matrix.diag, dotProduct, Matrix.mulVec_single, Pi.single_apply] using h

private lemma posSemidef_trace_add_one_smul_one_sub {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.PosSemidef) :
    ((P.trace + 1) • (1 : Matrix (Fin p) (Fin p) ℝ) - P).PosSemidef := by
  have hH := hP.isHermitian
  let q := hH.eigenvectorBasis
  have hlam_nn : ∀ i : Fin p, 0 ≤ hH.eigenvalues i := fun i ↦ by
    rw [hH.eigenvalues_eq]
    simpa only [RCLike.re_to_real, star_trivial] using hP.dotProduct_mulVec_nonneg ⇑(q i)
  have htr : P.trace = ∑ i : Fin p, hH.eigenvalues i := hH.trace_eq_sum_eigenvalues
  have hlam_le : ∀ i : Fin p, hH.eigenvalues i ≤ P.trace + 1 := fun i ↦ by
    have hle_sum : hH.eigenvalues i ≤ ∑ j : Fin p, hH.eigenvalues j :=
      Finset.single_le_sum (fun j _ ↦ hlam_nn j) (Finset.mem_univ i)
    linarith
  have hsymm : ((P.trace + 1) • (1 : Matrix (Fin p) (Fin p) ℝ) - P).IsSymm :=
    (Matrix.isSymm_one.smul (P.trace + 1)).sub hH.isSymm
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun y ↦ ?_
  simp only [star_trivial]
  let v : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 y
  have ⟨hnorm, hquad, _⟩ := spectral_quadForm_expansion hH y
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, hnorm, hquad, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_nonneg fun i _ ↦ by
    have hi := hlam_le i
    nlinarith [sq_nonneg (q.repr v i)]

/-- Positive state-dissipation rate constant
$\gamma = \frac{\alpha(\mathcal{L})}{(\lambda_{\max}(\mathcal{L}) + 1)(\mathrm{tr}(P) + 1)}$. -/
noncomputable def lyapunovStateRate (G : SimpleGraph (Fin n)) (P : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  G.algebraicConnectivity / ((G.maxLapEigenvalue + 1) * (P.trace + 1))

theorem lyapunovStateRate_def (G : SimpleGraph (Fin n)) (P : Matrix (Fin p) (Fin p) ℝ) :
    lyapunovStateRate G P =
      G.algebraicConnectivity / ((G.maxLapEigenvalue + 1) * (P.trace + 1)) := rfl

/-- Strict positivity of `lyapunovStateRate G P` for `2 ≤ n`, connected `G`, and `P.PosDef`. -/
theorem lyapunovStateRate_pos (G : SimpleGraph (Fin n)) (hn : 2 ≤ n) (hG : G.Connected)
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef) : 0 < lyapunovStateRate G P := by
  rw [lyapunovStateRate_def]
  have ha : 0 < G.algebraicConnectivity := algebraicConnectivity_pos_of_connected G hn hG
  have hmax : 0 ≤ G.maxLapEigenvalue := SimpleGraph.maxLapEigenvalue_nonneg G
  have htr : 0 ≤ P.trace := trace_nonneg_of_posSemidef hP.posSemidef
  positivity

private lemma dotProduct_lapMatrix_kronecker_one_eq_sum (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (y : Fin n → Fin p → ℝ) :
    stackVec y ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ stackVec y) =
      ∑ l : Fin p, (fun i ↦ y i l) ⬝ᵥ (G.lapMatrix ℝ *ᵥ fun i ↦ y i l) := by
  simp only [dotProduct, kronecker_mulVec_stackVec, stackVec_apply, Matrix.one_mulVec,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.univ_product_univ, Finset.sum_product]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ rfl

/-- Kronecker Rayleigh lower bound on `G.lapMatrix ℝ ⊗ₖ 1` via `consensusErr`. -/
theorem algebraicConnectivity_mul_consensusErr_le_lapMatrix_kronecker_one (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 0 < n) (x : Fin n → Fin p → ℝ) :
    G.algebraicConnectivity * (stackVec (consensusErr x) ⬝ᵥ stackVec (consensusErr x)) ≤
      stackVec x ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ stackVec x) := by
  rw [dotProduct_kronecker_lapMatrix_consensusErr, dotProduct_lapMatrix_kronecker_one_eq_sum]
  have hnorm : stackVec (consensusErr x) ⬝ᵥ stackVec (consensusErr x) =
      ∑ l : Fin p, (fun i ↦ consensusErr x i l) ⬝ᵥ (fun i ↦ consensusErr x i l) := by
    rw [dotProduct_stackVec]; simp only [dotProduct]; exact Finset.sum_comm
  rw [hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ ↦
    (SimpleGraph.lapMatrix_rayleigh_sandwich G (sum_consensusErr_eq_zero hn x l)).1

/-- Kronecker Loewner upper bound on `G.lapMatrix ℝ ⊗ₖ P` by `(P.trace + 1)` times `L ⊗ₖ 1`. -/
theorem dotProduct_lapMatrix_kronecker_le_trace_add_one (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosSemidef)
    (x : Fin n → Fin p → ℝ) :
    stackVec x ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ stackVec x) ≤
      (P.trace + 1) *
        (stackVec x ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ stackVec x)) := by
  have hpsd := posSemidef_kronecker (G.posSemidef_lapMatrix ℝ)
    (posSemidef_trace_add_one_smul_one_sub hP)
  have hkr : G.lapMatrix ℝ ⊗ₖ ((P.trace + 1) • (1 : Matrix (Fin p) (Fin p) ℝ) - P) =
      (P.trace + 1) • (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) -
        (G.lapMatrix ℝ ⊗ₖ P) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hnn := hpsd.dotProduct_mulVec_nonneg (stackVec x)
  rw [star_trivial, hkr, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at hnn
  exact hnn

/-- Rate comparison `lyapunovStateRate G P * xᵀ(L ⊗ P)x ≤ xᵀ(L ⊗ 1)x` for `2 ≤ n` and `P.PosDef`.
-/
theorem lyapunovStateRate_mul_lapMatrix_kronecker_le_one (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 2 ≤ n) {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (x : Fin n → Fin p → ℝ) :
    lyapunovStateRate G P * (stackVec x ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ stackVec x)) ≤
      stackVec x ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ stackVec x) := by
  let _ : Nontrivial (Fin n) := nontrivial_fin_of_two_le hn
  have ha_le : G.algebraicConnectivity ≤ G.maxLapEigenvalue + 1 :=
    (SimpleGraph.algebraicConnectivity_le_maxLapEigenvalue G).trans (by linarith)
  have hmax_pos : 0 < G.maxLapEigenvalue + 1 := by linarith [SimpleGraph.maxLapEigenvalue_nonneg G]
  have htr_pos : 0 < P.trace + 1 := by linarith [trace_nonneg_of_posSemidef hP.posSemidef]
  have hLP_nn : 0 ≤ stackVec x ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ stackVec x) := by
    simpa only [star_trivial] using
      (posSemidef_kronecker (G.posSemidef_lapMatrix ℝ) hP.posSemidef).dotProduct_mulVec_nonneg
        (stackVec x)
  have hrate_le : lyapunovStateRate G P ≤ 1 / (P.trace + 1) := by
    rw [lyapunovStateRate_def, div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right ((div_le_one hmax_pos).mpr ha_le) htr_pos.le
  have hupper := dotProduct_lapMatrix_kronecker_le_trace_add_one G hP.posSemidef x
  calc lyapunovStateRate G P * (stackVec x ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ stackVec x))
      ≤ (1 / (P.trace + 1)) * (stackVec x ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ stackVec x)) :=
        mul_le_mul_of_nonneg_right hrate_le hLP_nn
    _ ≤ (1 / (P.trace + 1)) * ((P.trace + 1) *
          (stackVec x ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ stackVec x))) :=
        mul_le_mul_of_nonneg_left hupper (by positivity)
    _ = stackVec x ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ stackVec x) := by
        field_simp [htr_pos.ne']

/-- Full-dissipation Kronecker quadratic lower bound when `1 / (2 * G.algebraicConnectivity) ≤ α`.
-/
theorem lyapunovStateRate_mul_le_dissipation_quadForm (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 2 ≤ n) (hG : G.Connected) {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.PosDef) (B : Matrix (Fin p) (Fin q) ℝ) {α : ℝ}
    (hα : 1 / (2 * G.algebraicConnectivity) ≤ α) (x : Fin n → Fin p → ℝ) :
    lyapunovStateRate G P * (stackVec x ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ stackVec x)) ≤
      stackVec x ⬝ᵥ
        (((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
            (((2 * α) • (G.lapMatrix ℝ ^ 2) - G.lapMatrix ℝ) ⊗ₖ (P * B * Bᵀ * P))) *ᵥ
          stackVec x) := by
  rw [Matrix.add_mulVec, dotProduct_add]
  have h1 := lyapunovStateRate_mul_lapMatrix_kronecker_le_one G hn hP x
  have h2 : 0 ≤ stackVec x ⬝ᵥ
      ((((2 * α) • (G.lapMatrix ℝ ^ 2) - G.lapMatrix ℝ) ⊗ₖ (P * B * Bᵀ * P)) *ᵥ stackVec x) := by
    simpa only [star_trivial] using
      (posSemidef_kronecker_lapMatrix_sq_sub_mul_feedback G hn hG hP.isHermitian.isSymm B
        hα).dotProduct_mulVec_nonneg (stackVec x)
  linarith

/-- Split Kronecker Laplacian lower bound combining half of the `L ⊗ₖ P` rate bound with half of
the consensus-error Rayleigh bound. -/
theorem split_lapMatrix_kronecker_one_ge (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef) (x : Fin n → Fin p → ℝ) :
    (lyapunovStateRate G P / 2) * (stackVec x ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ stackVec x)) +
        (G.algebraicConnectivity / 2) *
          (stackVec (consensusErr x) ⬝ᵥ stackVec (consensusErr x)) ≤
      stackVec x ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ stackVec x) := by
  have h1 := lyapunovStateRate_mul_lapMatrix_kronecker_le_one G hn hP x
  have h2 := algebraicConnectivity_mul_consensusErr_le_lapMatrix_kronecker_one G (by omega) x
  linarith

/-- Strictly positive quadratic lower-bound constant for `P.PosDef` on `Fin p → ℝ`, equal to the
smallest eigenvalue of `P` when `0 < p` and `1` when `p = 0`. -/
noncomputable def posDefMinBound {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef) : ℝ :=
  if hp : 0 < p then
    hP.isHermitian.eigenvalues₀ ⟨Fintype.card (Fin p) - 1,
      Nat.sub_lt (by simpa using hp) Nat.one_pos⟩
  else 1

theorem posDefMinBound_def {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef) :
    posDefMinBound hP =
      if hp : 0 < p then
        hP.isHermitian.eigenvalues₀ ⟨Fintype.card (Fin p) - 1,
          Nat.sub_lt (by simpa using hp) Nat.one_pos⟩
      else 1 := rfl

/-- `posDefMinBound hP` is strictly positive for all `p : ℕ` (including `p = 0`). -/
theorem posDefMinBound_pos {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef) :
    0 < posDefMinBound hP := by
  rw [posDefMinBound_def]; split_ifs with hp
  · let hH := hP.isHermitian
    let idx : Fin (Fintype.card (Fin p)) :=
      ⟨Fintype.card (Fin p) - 1, Nat.sub_lt (by simpa using hp) Nat.one_pos⟩
    let i : Fin p := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))) idx
    have heq : hH.eigenvalues₀ idx = hH.eigenvalues i := by simp [Matrix.IsHermitian.eigenvalues, i]
    rw [heq]
    let u : Fin p → ℝ := ⇑(hH.eigenvectorBasis i)
    have hu1 : u ⬝ᵥ u = 1 := by
      have hnorm : ‖hH.eigenvectorBasis i‖ ^ 2 = 1 := by
        rw [hH.eigenvectorBasis.orthonormal.1 i, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [u, dotProduct, sq, Real.norm_eq_abs] using hnorm
    have hpos := hP.dotProduct_mulVec_pos (x := u) (fun h0 ↦ by simp [h0] at hu1)
    simpa only [star_trivial, u, hH.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul,
      hu1, mul_one] using hpos
  · exact zero_lt_one

/-- Quadratic coercivity `posDefMinBound hP * (y ⬝ᵥ y) ≤ y ⬝ᵥ (P *ᵥ y)`. -/
theorem posDefMinBound_mul_dotProduct_le {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (y : Fin p → ℝ) : posDefMinBound hP * (y ⬝ᵥ y) ≤ y ⬝ᵥ (P *ᵥ y) := by
  rw [posDefMinBound_def]; split_ifs with hp
  · let hH := hP.isHermitian
    have ⟨hnorm, hquad, _⟩ := spectral_quadForm_expansion hH y
    rw [hquad, hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [Matrix.IsHermitian.eigenvalues]
    exact hH.eigenvalues₀_antitone (by simp only [Fin.le_def]; omega)
  · have hp0 : p = 0 := Nat.eq_zero_of_not_pos hp; subst hp0; simp [dotProduct]

private lemma posSemidef_sub_posDefMinBound {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef) :
    (P - posDefMinBound hP • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef := by
  have hsymm : (P - posDefMinBound hP • (1 : Matrix (Fin p) (Fin p) ℝ)).IsSymm :=
    hP.isHermitian.isSymm.sub (Matrix.isSymm_one.smul (posDefMinBound hP))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun y ↦ ?_
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
  exact posDefMinBound_mul_dotProduct_le hP y

/-- Quantitative lower bound on `G.lapMatrix ℝ ⊗ₖ P` via `consensusErr`. -/
theorem consensusErr_mul_le_lapMatrix_kronecker_posDef (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 0 < n) {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (x : Fin n → Fin p → ℝ) :
    (G.algebraicConnectivity * posDefMinBound hP) *
        (stackVec (consensusErr x) ⬝ᵥ stackVec (consensusErr x)) ≤
      stackVec x ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ stackVec x) := by
  have hpsd := posSemidef_kronecker (G.posSemidef_lapMatrix ℝ) (posSemidef_sub_posDefMinBound hP)
  have hkr : G.lapMatrix ℝ ⊗ₖ (P - posDefMinBound hP • (1 : Matrix (Fin p) (Fin p) ℝ)) =
      (G.lapMatrix ℝ ⊗ₖ P) -
        posDefMinBound hP • (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hlo : posDefMinBound hP *
      (stackVec x ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ stackVec x)) ≤
      stackVec x ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ stackVec x) := by
    have hnn := hpsd.dotProduct_mulVec_nonneg (stackVec x)
    rw [star_trivial, hkr, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg] at hnn
    exact hnn
  linarith [mul_le_mul_of_nonneg_left
    (algebraicConnectivity_mul_consensusErr_le_lapMatrix_kronecker_one G hn x)
    (posDefMinBound_pos hP).le]

/-- Existential coercivity bound on `G.lapMatrix ℝ ⊗ₖ P` over `consensusErr`, valid for all `p : ℕ`
(including `p = 0`) when `2 ≤ n`, `G` is connected, and `P` is positive definite. -/
theorem exists_pos_consensusErr_le_lapMatrix_kronecker_posDef (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 2 ≤ n) (hG : G.Connected) {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin n → Fin p → ℝ,
      c * (stackVec (consensusErr x) ⬝ᵥ stackVec (consensusErr x)) ≤
        stackVec x ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ stackVec x) :=
  ⟨G.algebraicConnectivity * posDefMinBound hP,
    mul_pos (algebraicConnectivity_pos_of_connected G hn hG) (posDefMinBound_pos hP),
    consensusErr_mul_le_lapMatrix_kronecker_posDef G (by omega) hP⟩

/-- Pairwise squared Euclidean distance bound `‖x i - x j‖₂² ≤ 2 * ‖consensusErr x‖₂²`. -/
theorem norm_sq_toLp_sub_le_two_mul_consensusErr (x : Fin n → Fin p → ℝ) (i j : Fin n) :
    ‖WithLp.toLp 2 (x i) - WithLp.toLp 2 (x j)‖ ^ 2 ≤
      2 * (stackVec (consensusErr x) ⬝ᵥ stackVec (consensusErr x)) := by
  have hnn : ∀ k : Fin n, 0 ≤ consensusErr x k ⬝ᵥ consensusErr x k := fun k ↦
    Finset.sum_nonneg fun l _ ↦ by simpa only [sq] using sq_nonneg (consensusErr x k l)
  by_cases hij : i = j
  · subst hij
    rw [sub_self, norm_zero, sq, mul_zero, dotProduct_stackVec]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ hnn k)
  · have hlhs : ‖WithLp.toLp 2 (x i) - WithLp.toLp 2 (x j)‖ ^ 2 =
        ∑ l : Fin p, (consensusErr x i l - consensusErr x j l) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, consensusErr_apply, Pi.sub_apply]
      ring
    have hpair : ∑ l : Fin p, (consensusErr x i l - consensusErr x j l) ^ 2 ≤
        2 * (consensusErr x i ⬝ᵥ consensusErr x i + consensusErr x j ⬝ᵥ consensusErr x j) := by
      simp only [dotProduct, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ ↦ by
        nlinarith [sq_nonneg (consensusErr x i l + consensusErr x j l)]
    have hsub_sum : consensusErr x i ⬝ᵥ consensusErr x i + consensusErr x j ⬝ᵥ consensusErr x j ≤
        stackVec (consensusErr x) ⬝ᵥ stackVec (consensusErr x) := by
      have hpair_eq :=
        (Finset.sum_pair (f := fun k : Fin n ↦ consensusErr x k ⬝ᵥ consensusErr x k) hij).symm
      rw [hpair_eq, dotProduct_stackVec]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ hnn k
    linarith

/-- Pointwise bound on `Dynamics.configDiam` in terms of `stackVec (consensusErr (x t))`. -/
theorem configDiam_toLp_le_sqrt_consensusErr [NeZero n] (x : ℝ → Fin n → Fin p → ℝ) (t : ℝ) :
    Dynamics.configDiam (fun i s ↦ WithLp.toLp 2 (x s i)) t ≤
      Real.sqrt (2 * (stackVec (consensusErr (x t)) ⬝ᵥ stackVec (consensusErr (x t)))) := by
  rw [Dynamics.configDiam_le_iff]; intro i j
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (norm_sq_toLp_sub_le_two_mul_consensusErr (x t) i j)

/-- Squared `Dynamics.configDiam` bound in terms of `stackVec (consensusErr (x t))`. -/
theorem configDiam_toLp_sq_le_consensusErr [NeZero n] (x : ℝ → Fin n → Fin p → ℝ) (t : ℝ) :
    (Dynamics.configDiam (fun i s ↦ WithLp.toLp 2 (x s i)) t) ^ 2 ≤
      2 * (stackVec (consensusErr (x t)) ⬝ᵥ stackVec (consensusErr (x t))) := by
  have hle := configDiam_toLp_le_sqrt_consensusErr x t
  have hnn : 0 ≤ 2 * (stackVec (consensusErr (x t)) ⬝ᵥ stackVec (consensusErr (x t))) := by
    rw [dotProduct_stackVec]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun l _ ↦ by simpa only [sq] using sq_nonneg (consensusErr (x t) i l))
  calc (Dynamics.configDiam (fun i s ↦ WithLp.toLp 2 (x s i)) t) ^ 2
      ≤ (Real.sqrt (2 * (stackVec (consensusErr (x t)) ⬝ᵥ stackVec (consensusErr (x t))))) ^ 2 :=
        pow_le_pow_left₀ (Dynamics.configDiam_nonneg _ t) hle 2
    _ = 2 * (stackVec (consensusErr (x t)) ⬝ᵥ stackVec (consensusErr (x t))) := Real.sq_sqrt hnn

end StackedAndKronecker

/-! ### 3. Stabilizable CARE, Uncertain Multi-Agent Dynamics, and Concurrent Learning -/

section CAREAndGain

variable {p q : ℕ}

/-- Positive-definite continuous-time algebraic Riccati equation
$A^\top P + P A - P B B^\top P + I_p = 0$. -/
def IsConsensusARE (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ)
    (P : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  P.PosDef ∧ Aᵀ * P + P * A - P * B * Bᵀ * P + 1 = 0

theorem isConsensusARE_def (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ)
    (P : Matrix (Fin p) (Fin p) ℝ) :
    IsConsensusARE A B P = (P.PosDef ∧ Aᵀ * P + P * A - P * B * Bᵀ * P + 1 = 0) := rfl

@[simp, grind =] lemma isConsensusARE_iff {A : Matrix (Fin p) (Fin p) ℝ}
    {B : Matrix (Fin p) (Fin q) ℝ} {P : Matrix (Fin p) (Fin p) ℝ} :
    IsConsensusARE A B P ↔ P.PosDef ∧ Aᵀ * P + P * A - P * B * Bᵀ * P + 1 = 0 := Iff.rfl

/-- `IsConsensusARE A B P` is equivalent to `P.PosDef ∧ Matrix.IsContinuousARE A B 1 1 P`. -/
theorem isConsensusARE_iff_posDef_and_isContinuousARE {A : Matrix (Fin p) (Fin p) ℝ}
    {B : Matrix (Fin p) (Fin q) ℝ} {P : Matrix (Fin p) (Fin p) ℝ} :
    IsConsensusARE A B P ↔ P.PosDef ∧ Matrix.IsContinuousARE A B 1 1 P := by
  rw [isConsensusARE_iff, Matrix.isContinuousARE_iff, Matrix.careResidual_def, inv_one,
    Matrix.mul_one]
  exact ⟨fun ⟨hP, hEq⟩ ↦ ⟨hP, hP.isHermitian.isSymm, hEq⟩, fun ⟨hP, _, hEq⟩ ↦ ⟨hP, hEq⟩⟩

private lemma isObservable_one (A : Matrix (Fin p) (Fin p) ℝ) :
    A.IsObservable (1 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [Matrix.isObservable_iff_forall_eq_zero]; intro x hx; simpa using hx 0

/-- Under continuous-time stabilizability of `(A, B)`, there exists a unique matrix `P` solving
`IsConsensusARE A B P`. -/
theorem existsUnique_isConsensusARE_of_isContinuousStabilizable {A : Matrix (Fin p) (Fin p) ℝ}
    {B : Matrix (Fin p) (Fin q) ℝ} (hAB : A.IsContinuousStabilizable B) :
    ∃! P : Matrix (Fin p) (Fin p) ℝ, IsConsensusARE A B P := by
  have hcare := (Matrix.existsUnique_posDef_isContinuousARE_of_isObservable
    (R := (1 : Matrix (Fin q) (Fin q) ℝ)) Matrix.PosDef.one hAB (isObservable_one A)).1
  simpa only [Matrix.transpose_one, Matrix.one_mul,
    ← isConsensusARE_iff_posDef_and_isContinuousARE] using hcare

/-- Every solution `P` of `IsConsensusARE A B P` is a stabilizing CARE solution. -/
theorem isStabilizingCARE_of_isConsensusARE {A : Matrix (Fin p) (Fin p) ℝ}
    {B : Matrix (Fin p) (Fin q) ℝ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : IsConsensusARE A B P) :
    Matrix.IsStabilizingCARE A B 1 1 P := by
  obtain ⟨hP_pos, hcare⟩ := isConsensusARE_iff_posDef_and_isContinuousARE.mp hP
  have h1 : (1 : Matrix (Fin p) (Fin p) ℝ)ᵀ * 1 = (1 : Matrix (Fin p) (Fin p) ℝ) := by simp
  refine ⟨hcare, Matrix.isHurwitzStable_careClosedLoop_of_posSemidef_residual_nonpos
    (C := (1 : Matrix (Fin p) (Fin p) ℝ)) Matrix.PosDef.one hP_pos.posSemidef ?_
    (isObservable_one A).isContinuousDetectable⟩
  rw [h1, hcare.2, neg_zero]; exact Matrix.PosSemidef.zero

/-- The unique positive-definite CARE solution `P` for a continuously stabilizable pair `(A, B)`. -/
noncomputable def areSolution {A : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin q) ℝ}
    (hAB : A.IsContinuousStabilizable B) : Matrix (Fin p) (Fin p) ℝ :=
  (existsUnique_isConsensusARE_of_isContinuousStabilizable hAB).exists.choose

theorem areSolution_def {A : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin q) ℝ}
    (hAB : A.IsContinuousStabilizable B) :
    areSolution hAB =
      (existsUnique_isConsensusARE_of_isContinuousStabilizable hAB).exists.choose := rfl

/-- `areSolution hAB` satisfies `IsConsensusARE A B (areSolution hAB)`. -/
theorem areSolution_spec {A : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin q) ℝ}
    (hAB : A.IsContinuousStabilizable B) : IsConsensusARE A B (areSolution hAB) :=
  (existsUnique_isConsensusARE_of_isContinuousStabilizable hAB).exists.choose_spec

/-- Uniqueness of `areSolution hAB` among all solutions of `IsConsensusARE A B`. -/
theorem eq_areSolution_of_isConsensusARE {A : Matrix (Fin p) (Fin p) ℝ}
    {B : Matrix (Fin p) (Fin q) ℝ} (hAB : A.IsContinuousStabilizable B)
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : IsConsensusARE A B P) : P = areSolution hAB :=
  (existsUnique_isConsensusARE_of_isContinuousStabilizable hAB).unique hP (areSolution_spec hAB)

/-- Consensus state-feedback gain matrix $K = -B^\top P \in \mathbb{R}^{q \times p}$. -/
def feedbackGain (B : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin q) (Fin p) ℝ := -Bᵀ * P

theorem feedbackGain_def (B : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ) :
    feedbackGain B P = -Bᵀ * P := rfl

@[simp, grind =] lemma feedbackGain_apply (B : Matrix (Fin p) (Fin q) ℝ)
    (P : Matrix (Fin p) (Fin p) ℝ) (i : Fin q) (j : Fin p) :
    feedbackGain B P i j = (-Bᵀ * P) i j := rfl

/-- Identification of `feedbackGain B P` with `-Matrix.careGain B 1 P`. -/
theorem feedbackGain_eq_neg_careGain (B : Matrix (Fin p) (Fin q) ℝ)
    (P : Matrix (Fin p) (Fin p) ℝ) : feedbackGain B P = -Matrix.careGain B 1 P := by
  simp [feedbackGain_def, Matrix.careGain_def]

/-- Symmetric feedback identity $K^\top B^\top P + P B K = -2 P B B^\top P$ when `P.IsSymm`. -/
theorem feedbackGain_transpose_mul_add_mul_feedbackGain (B : Matrix (Fin p) (Fin q) ℝ)
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.IsSymm) :
    (feedbackGain B P)ᵀ * Bᵀ * P + P * B * feedbackGain B P =
      -((2 : ℝ) • (P * B * Bᵀ * P)) := by
  rw [feedbackGain_def, Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_transpose,
    hP.eq, two_smul]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]; abel

end CAREAndGain

section OpenLoopAndParamErr

variable {n p q m : ℕ}

/-- Parameter estimation error $\tilde{\theta}_i = \hat{\theta}_i - \theta_i \in \mathbb{R}^m$. -/
def paramErr (θHat θ : Fin n → Fin m → ℝ) : Fin n → Fin m → ℝ := fun i ↦ θHat i - θ i

theorem paramErr_def (θHat θ : Fin n → Fin m → ℝ) : paramErr θHat θ = fun i ↦ θHat i - θ i := rfl

@[simp, grind =] lemma paramErr_apply (θHat θ : Fin n → Fin m → ℝ) (i : Fin n) :
    paramErr θHat θ i = θHat i - θ i := rfl

/-- Open-loop drift $A x_i + B (u_i + \Phi_i(t, x_i) \theta_i)$ of agent `i`. -/
def openLoopDrift (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ)
    (Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ)
    (θ : Fin n → Fin m → ℝ) (t : ℝ) (x : Fin n → Fin p → ℝ) (u : Fin n → Fin q → ℝ)
    (i : Fin n) : Fin p → ℝ :=
  A *ᵥ x i + B *ᵥ (u i + Φ i t (x i) *ᵥ θ i)

theorem openLoopDrift_def (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ)
    (Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ)
    (θ : Fin n → Fin m → ℝ) (t : ℝ) (x : Fin n → Fin p → ℝ) (u : Fin n → Fin q → ℝ) :
    openLoopDrift A B Φ θ t x u = fun i ↦ A *ᵥ x i + B *ᵥ (u i + Φ i t (x i) *ᵥ θ i) := rfl

@[simp, grind =] lemma openLoopDrift_apply (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin q) ℝ) (Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ)
    (θ : Fin n → Fin m → ℝ) (t : ℝ) (x : Fin n → Fin p → ℝ) (u : Fin n → Fin q → ℝ) (i : Fin n) :
    openLoopDrift A B Φ θ t x u i = A *ᵥ x i + B *ᵥ (u i + Φ i t (x i) *ᵥ θ i) := rfl

/-- Uncertain linear multi-agent open-loop dynamics on `[t₀, ∞)`. -/
def IsOpenLoopDynamics (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ)
    (Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ)
    (θ : Fin n → Fin m → ℝ) (t₀ : ℝ) (x : ℝ → Fin n → Fin p → ℝ)
    (u : ℝ → Fin n → Fin q → ℝ) : Prop :=
  ∀ i : Fin n, ∀ t ≥ t₀,
    HasDerivWithinAt (fun s ↦ x s i)
      (A *ᵥ x t i + B *ᵥ (u t i + Φ i t (x t i) *ᵥ θ i)) (Set.Ici t₀) t

theorem isOpenLoopDynamics_def (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ)
    (Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ)
    (θ : Fin n → Fin m → ℝ) (t₀ : ℝ) (x : ℝ → Fin n → Fin p → ℝ)
    (u : ℝ → Fin n → Fin q → ℝ) :
    IsOpenLoopDynamics A B Φ θ t₀ x u =
      ∀ i : Fin n, ∀ t ≥ t₀,
        HasDerivWithinAt (fun s ↦ x s i)
          (A *ᵥ x t i + B *ᵥ (u t i + Φ i t (x t i) *ᵥ θ i)) (Set.Ici t₀) t := rfl

@[simp, grind =] lemma isOpenLoopDynamics_iff {A : Matrix (Fin p) (Fin p) ℝ}
    {B : Matrix (Fin p) (Fin q) ℝ} {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
    {θ : Fin n → Fin m → ℝ} {t₀ : ℝ} {x : ℝ → Fin n → Fin p → ℝ} {u : ℝ → Fin n → Fin q → ℝ} :
    IsOpenLoopDynamics A B Φ θ t₀ x u ↔
      ∀ i : Fin n, ∀ t ≥ t₀,
        HasDerivWithinAt (fun s ↦ x s i)
          (A *ᵥ x t i + B *ᵥ (u t i + Φ i t (x t i) *ᵥ θ i)) (Set.Ici t₀) t := Iff.rfl

end OpenLoopAndParamErr

section AdaptiveProtocol

variable {n p q m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
  (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ)
  (α : ℝ) (Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ) (θ : Fin n → Fin m → ℝ)
  (x : Fin n → Fin p → ℝ) (t : ℝ) (θHat : Fin n → Fin m → ℝ)

/-- Adaptive consensus control law
$u_i = \alpha K \sum_j a_{ij}(x_i - x_j) - \Phi_i(t, x_i) \hat{\theta}_i$. -/
def adaptiveControl (i : Fin n) : Fin q → ℝ :=
  α • (feedbackGain B P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (x i - x j)) - Φ i t (x i) *ᵥ θHat i

theorem adaptiveControl_def :
    adaptiveControl G B P α Φ x t θHat = fun i ↦
      α • (feedbackGain B P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (x i - x j)) -
        Φ i t (x i) *ᵥ θHat i := rfl

@[simp, grind =] lemma adaptiveControl_apply (i : Fin n) :
    adaptiveControl G B P α Φ x t θHat i =
      α • (feedbackGain B P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (x i - x j)) -
        Φ i t (x i) *ᵥ θHat i := rfl

/-- Closed-loop state drift under `adaptiveControl`. -/
def closedLoopStateDrift (i : Fin n) : Fin p → ℝ :=
  A *ᵥ x i + B *ᵥ (α • (feedbackGain B P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (x i - x j)) -
    Φ i t (x i) *ᵥ paramErr θHat θ i)

theorem closedLoopStateDrift_def :
    closedLoopStateDrift G A B P α Φ θ x t θHat = fun i ↦
      A *ᵥ x i + B *ᵥ (α • (feedbackGain B P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (x i - x j)) -
        Φ i t (x i) *ᵥ paramErr θHat θ i) := rfl

@[simp, grind =] lemma closedLoopStateDrift_apply (i : Fin n) :
    closedLoopStateDrift G A B P α Φ θ x t θHat i =
      A *ᵥ x i + B *ᵥ (α • (feedbackGain B P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (x i - x j)) -
        Φ i t (x i) *ᵥ paramErr θHat θ i) := rfl

/-- Substituting `adaptiveControl` into `openLoopDrift` yields `closedLoopStateDrift`. -/
theorem openLoopDrift_adaptiveControl_eq_closedLoopStateDrift (i : Fin n) :
    openLoopDrift A B Φ θ t x (adaptiveControl G B P α Φ x t θHat) i =
      closedLoopStateDrift G A B P α Φ θ x t θHat i := by
  rw [openLoopDrift_apply, adaptiveControl_apply, closedLoopStateDrift_apply, paramErr_apply]
  congr 2; rw [Matrix.mulVec_sub]; abel

/-- Kronecker vectorial representation of `closedLoopStateDrift`. -/
theorem stackVec_closedLoopStateDrift :
    stackVec (closedLoopStateDrift G A B P α Φ θ x t θHat) =
      ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ A) *ᵥ stackVec x +
        α • ((G.lapMatrix ℝ ⊗ₖ (B * feedbackGain B P)) *ᵥ stackVec x) -
        stackVec (fun i ↦ (B * Φ i t (x i)) *ᵥ (θHat i - θ i)) := by
  ext ⟨i, l⟩
  rw [one_kronecker_mulVec_stackVec]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, stackVec_apply, closedLoopStateDrift_apply,
    paramErr_apply, kronecker_lapMatrix_mulVec_stackVec, Matrix.mulVec_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_smul]
  ring

end AdaptiveProtocol

section ConcurrentHistory

variable {n p q m r : ℕ}

section ExplicitHistoryVars

variable (Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ)
  (tHist : Fin n → Fin r → ℝ) (xHist : Fin n → Fin r → Fin p → ℝ)

/-- Stacked historical regressor matrix $Z_i \in \mathbb{R}^{m \times (r \times q)}$ of agent `i`.
-/
def historyStack (i : Fin n) : Matrix (Fin m) (Fin r × Fin q) ℝ :=
  fun l kj ↦ Φ i (tHist i kj.1) (xHist i kj.1) kj.2 l

theorem historyStack_def (i : Fin n) :
    historyStack Φ tHist xHist i = fun l kj ↦ Φ i (tHist i kj.1) (xHist i kj.1) kj.2 l := rfl

@[simp, grind =] lemma historyStack_apply (i : Fin n) (l : Fin m) (kj : Fin r × Fin q) :
    historyStack Φ tHist xHist i l kj = Φ i (tHist i kj.1) (xHist i kj.1) kj.2 l := rfl

/-- Historical information Gram matrix $\sum_{k=1}^r \Phi_i(t_{i,k}, x_{i,k})^\top
\Phi_i(t_{i,k}, x_{i,k}) \in \mathbb{R}^{m \times m}$ for agent `i`. -/
def historyGram (i : Fin n) : Matrix (Fin m) (Fin m) ℝ :=
  ∑ k : Fin r, (Φ i (tHist i k) (xHist i k))ᵀ * Φ i (tHist i k) (xHist i k)

theorem historyGram_def (i : Fin n) :
    historyGram Φ tHist xHist i =
      ∑ k : Fin r, (Φ i (tHist i k) (xHist i k))ᵀ * Φ i (tHist i k) (xHist i k) := rfl

/-- Gram factorization $Z_i Z_i^\top = \mathrm{historyGram}_i$. -/
theorem historyStack_mul_transpose_eq_historyGram (i : Fin n) :
    historyStack Φ tHist xHist i * (historyStack Φ tHist xHist i)ᵀ =
      historyGram Φ tHist xHist i := by
  ext l₁ l₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, historyStack_apply, historyGram_def,
    Matrix.sum_apply, ← Finset.univ_product_univ, Finset.sum_product]

/-- Every historical Gram matrix `historyGram Φ tHist xHist i` is positive semidefinite. -/
theorem posSemidef_historyGram (i : Fin n) : (historyGram Φ tHist xHist i).PosSemidef := by
  rw [← historyStack_mul_transpose_eq_historyGram]
  have hfac : historyStack Φ tHist xHist i * (historyStack Φ tHist xHist i)ᵀ =
      (historyStack Φ tHist xHist i)ᵀᴴ * (historyStack Φ tHist xHist i)ᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  rw [hfac]; exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Concurrent-learning full-row-rank condition: `∀ i, (historyStack Φ tHist xHist i).rank = m`. -/
def IsConditionOne : Prop := ∀ i : Fin n, (historyStack Φ tHist xHist i).rank = m

theorem isConditionOne_def :
    IsConditionOne Φ tHist xHist = ∀ i : Fin n, (historyStack Φ tHist xHist i).rank = m := rfl

end ExplicitHistoryVars

private lemma rank_eq_iff_posDef_mul_transpose {ι : Type*} [Fintype ι] (Z : Matrix (Fin m) ι ℝ) :
    Z.rank = m ↔ (Z * Zᵀ).PosDef := by
  classical
  let A : Matrix ι (Fin m) ℝ := Zᵀ
  have hZA : Z * Zᵀ = Aᵀ * A := by simp [A]
  have hrank : Z.rank = Module.finrank ℝ (LinearMap.range A.mulVecLin) := by
    rw [← Matrix.rank_transpose Z]; rfl
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hdim : Module.finrank ℝ (Fin m → ℝ) = m := by simp
  rw [hrank, hZA]
  constructor
  · intro hrm
    have hker0 : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 0 := by omega
    have hker_bot : LinearMap.ker A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hker0
    have hsymm : (Aᵀ * A).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun w hw ↦ ?_
    simp only [star_trivial]
    have hAw_ne : A *ᵥ w ≠ 0 := fun h0 ↦
      hw ((Submodule.mem_bot ℝ).mp (hker_bot ▸ LinearMap.mem_ker.mpr h0))
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hAw_ne
    have hquad : w ⬝ᵥ ((Aᵀ * A) *ᵥ w) = ∑ k : ι, (A *ᵥ w) k ^ 2 := by
      rw [← Matrix.mulVec_mulVec, dotProduct_comm, transpose_mulVec_dotProduct]
      simp [dotProduct, sq]
    rw [hquad]
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨k₀, Finset.mem_univ k₀, sq_pos_of_ne_zero hk₀⟩
  · intro hPD
    have hker_bot : LinearMap.ker A.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro w hw
      have hAw : A *ᵥ w = 0 := LinearMap.mem_ker.mp hw
      by_contra hw_ne
      have hpos := hPD.dotProduct_mulVec_pos hw_ne
      rw [star_trivial, ← Matrix.mulVec_mulVec, hAw, Matrix.mulVec_zero, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    have hker0 : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 0 :=
      Submodule.finrank_eq_zero.mpr hker_bot
    omega

section ImplicitHistoryVars

variable {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
  {tHist : Fin n → Fin r → ℝ} {xHist : Fin n → Fin r → Fin p → ℝ}

@[simp, grind =] lemma isConditionOne_iff :
    IsConditionOne Φ tHist xHist ↔ ∀ i : Fin n, (historyStack Φ tHist xHist i).rank = m := Iff.rfl

/-- `IsConditionOne` holds iff every `historyGram Φ tHist xHist i` is positive definite. -/
theorem isConditionOne_iff_posDef_historyGram :
    IsConditionOne Φ tHist xHist ↔ ∀ i : Fin n, (historyGram Φ tHist xHist i).PosDef := by
  rw [isConditionOne_iff]; refine forall_congr' fun i ↦ ?_
  rw [← historyStack_mul_transpose_eq_historyGram]
  exact rank_eq_iff_posDef_mul_transpose (historyStack Φ tHist xHist i)

/-- Canonical uniform positive coercivity constant $q = \min_i q_i > 0$ under `IsConditionOne`. -/
noncomputable def conditionOneRate (hn : 0 < n) (hCond : IsConditionOne Φ tHist xHist) : ℝ :=
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  Finset.univ.inf' Finset.univ_nonempty fun i : Fin n ↦
    posDefMinBound (isConditionOne_iff_posDef_historyGram.mp hCond i)

theorem conditionOneRate_def (hn : 0 < n) (hCond : IsConditionOne Φ tHist xHist) :
    conditionOneRate hn hCond =
      let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      Finset.univ.inf' Finset.univ_nonempty fun i : Fin n ↦
        posDefMinBound (isConditionOne_iff_posDef_historyGram.mp hCond i) := rfl

/-- Strict positivity of `conditionOneRate hn hCond` for all `m : ℕ` (including `m = 0`). -/
theorem conditionOneRate_pos (hn : 0 < n) (hCond : IsConditionOne Φ tHist xHist) :
    0 < conditionOneRate hn hCond := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [conditionOneRate_def, Finset.lt_inf'_iff]; exact fun _ _ ↦ posDefMinBound_pos _

/-- Uniform quadratic lower bound on `historyGram` under `IsConditionOne`. -/
theorem conditionOneRate_mul_dotProduct_le (hn : 0 < n) (hCond : IsConditionOne Φ tHist xHist)
    (i : Fin n) (w : Fin m → ℝ) :
    conditionOneRate hn hCond * (w ⬝ᵥ w) ≤ w ⬝ᵥ (historyGram Φ tHist xHist i *ᵥ w) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hle : conditionOneRate hn hCond ≤
      posDefMinBound (isConditionOne_iff_posDef_historyGram.mp hCond i) := by
    rw [conditionOneRate_def]; exact Finset.inf'_le _ (Finset.mem_univ i)
  have hnn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun l _ ↦ by simpa only [sq] using sq_nonneg (w l)
  exact (mul_le_mul_of_nonneg_right hle hnn).trans
    (posDefMinBound_mul_dotProduct_le (isConditionOne_iff_posDef_historyGram.mp hCond i) w)

/-- Existential uniform positive coercivity bound under `IsConditionOne` for `0 < n`. -/
theorem exists_pos_conditionOne_bound (hn : 0 < n) (hCond : IsConditionOne Φ tHist xHist) :
    ∃ q : ℝ, 0 < q ∧ ∀ (i : Fin n) (w : Fin m → ℝ),
      q * (w ⬝ᵥ w) ≤ w ⬝ᵥ (historyGram Φ tHist xHist i *ᵥ w) :=
  ⟨conditionOneRate hn hCond, conditionOneRate_pos hn hCond,
    conditionOneRate_mul_dotProduct_le hn hCond⟩

end ImplicitHistoryVars

end ConcurrentHistory

section ConcurrentUpdate

variable {n p q m r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
  (B : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ)
  (Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ)
  (tHist : Fin n → Fin r → ℝ) (xHist : Fin n → Fin r → Fin p → ℝ)
  (θ : Fin n → Fin m → ℝ) (x : Fin n → Fin p → ℝ) (t : ℝ) (θHat : Fin n → Fin m → ℝ)

/-- Concurrent-learning parameter adaptation drift. -/
def concurrentUpdateDrift (i : Fin n) : Fin m → ℝ :=
  (Φ i t (x i))ᵀ *ᵥ (Bᵀ *ᵥ (P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (x i - x j))) -
    historyGram Φ tHist xHist i *ᵥ (θHat i - θ i)

theorem concurrentUpdateDrift_def :
    concurrentUpdateDrift G B P Φ tHist xHist θ x t θHat = fun i ↦
      (Φ i t (x i))ᵀ *ᵥ (Bᵀ *ᵥ (P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (x i - x j))) -
        historyGram Φ tHist xHist i *ᵥ (θHat i - θ i) := rfl

@[simp, grind =] lemma concurrentUpdateDrift_apply (i : Fin n) :
    concurrentUpdateDrift G B P Φ tHist xHist θ x t θHat i =
      (Φ i t (x i))ᵀ *ᵥ (Bᵀ *ᵥ (P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (x i - x j))) -
        historyGram Φ tHist xHist i *ᵥ (θHat i - θ i) := rfl

/-- Cross-term pairing identity matching the state-uncertainty coupling in the Lyapunov derivative
to the gradient term in `concurrentUpdateDrift`. -/
theorem sum_paramErr_dotProduct_eq_stackVec_dotProduct :
    (∑ i : Fin n, (θHat i - θ i) ⬝ᵥ
        ((Φ i t (x i))ᵀ *ᵥ (Bᵀ *ᵥ (P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (x i - x j))))) =
      stackVec (fun i ↦ (B * Φ i t (x i)) *ᵥ (θHat i - θ i)) ⬝ᵥ
        ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ stackVec x) := by
  have hunstack : (G.lapMatrix ℝ ⊗ₖ P) *ᵥ stackVec x =
      stackVec (fun i ↦ P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (x i - x j)) := by
    ext ⟨i, l⟩; exact kronecker_lapMatrix_mulVec_stackVec G P x i l
  rw [hunstack, dotProduct_stackVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, dotProduct_comm (θHat i - θ i),
    transpose_mulVec_dotProduct, dotProduct_comm]

end ConcurrentUpdate

/-! ### 4. Uniform Quantizer and Quantized Consensus Control/Update Laws -/

section UniformQuantizer

variable {d : ℕ}

/-- Scalar mid-tread uniform quantizer $q_u(x) = \lfloor x / \sigma + 1 / 2 \rfloor \sigma$. -/
noncomputable def uniformQuantizer (σ x : ℝ) : ℝ := (⌊x / σ + 1 / 2⌋ : ℝ) * σ

theorem uniformQuantizer_def (σ x : ℝ) : uniformQuantizer σ x = (⌊x / σ + 1 / 2⌋ : ℝ) * σ := rfl

/-- Scalar quantization error $\Delta_u(x) = q_u(x) - x$. -/
noncomputable def quantizerErr (σ x : ℝ) : ℝ := uniformQuantizer σ x - x

theorem quantizerErr_def (σ x : ℝ) : quantizerErr σ x = uniformQuantizer σ x - x := rfl

@[simp] lemma uniformQuantizer_zero (σ : ℝ) : uniformQuantizer σ 0 = 0 := by
  have hfl : (⌊(1 / 2 : ℝ)⌋ : ℤ) = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [uniformQuantizer_def, zero_div, zero_add, hfl, Int.cast_zero, zero_mul]

/-- Strict lower accuracy bound $-\sigma / 2 < q_u(x) - x$ for $\sigma > 0$. -/
theorem neg_div_two_lt_quantizerErr {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    -σ / 2 < quantizerErr σ x := by
  rw [quantizerErr_def, uniformQuantizer_def]
  have hlt : x / σ - 1 / 2 < (⌊x / σ + 1 / 2⌋ : ℝ) := by
    linarith [Int.lt_floor_add_one (x / σ + 1 / 2)]
  have hmul := mul_lt_mul_of_pos_right hlt hσ
  have hdiv : (x / σ - 1 / 2) * σ = x - σ / 2 := by rw [sub_mul, div_mul_cancel₀ x hσ.ne']; ring
  linarith

/-- Upper accuracy bound $q_u(x) - x \le \sigma / 2$ for $\sigma > 0$. -/
theorem quantizerErr_le {σ : ℝ} (hσ : 0 < σ) (x : ℝ) : quantizerErr σ x ≤ σ / 2 := by
  rw [quantizerErr_def, uniformQuantizer_def]
  have hmul := mul_le_mul_of_nonneg_right (Int.floor_le (x / σ + 1 / 2)) hσ.le
  have hdiv : (x / σ + 1 / 2) * σ = x + σ / 2 := by rw [add_mul, div_mul_cancel₀ x hσ.ne']; ring
  linarith

/-- Uniform scalar quantization error bound $|q_u(x) - x| \le \sigma / 2$ for $\sigma > 0$. -/
theorem abs_uniformQuantizer_sub_le {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    |uniformQuantizer σ x - x| ≤ σ / 2 := by
  rw [← quantizerErr_def]
  refine abs_le.mpr ⟨?_, quantizerErr_le hσ x⟩
  linarith [neg_div_two_lt_quantizerErr hσ x]

/-- Sharpness of the scalar quantization bound: $|q_u(\sigma / 2) - \sigma / 2| = \sigma / 2$. -/
theorem abs_uniformQuantizer_sub_half {σ : ℝ} (hσ : 0 < σ) :
    |uniformQuantizer σ (σ / 2) - σ / 2| = σ / 2 := by
  rw [uniformQuantizer_def]
  have h1 : (σ / 2) / σ + 1 / 2 = 1 := by field_simp [hσ.ne']; ring
  rw [h1, Int.floor_one, Int.cast_one, one_mul, show σ - σ / 2 = σ / 2 by ring,
    abs_of_pos (half_pos hσ)]

/-- Coordinatewise uniform quantizer on `Fin d → ℝ`. -/
noncomputable def vecQuantizer (σ : ℝ) (v : Fin d → ℝ) : Fin d → ℝ :=
  fun l ↦ uniformQuantizer σ (v l)

theorem vecQuantizer_def (σ : ℝ) (v : Fin d → ℝ) :
    vecQuantizer σ v = fun l ↦ uniformQuantizer σ (v l) := rfl

@[simp, grind =] lemma vecQuantizer_apply (σ : ℝ) (v : Fin d → ℝ) (l : Fin d) :
    vecQuantizer σ v l = uniformQuantizer σ (v l) := rfl

/-- Coordinatewise quantization error vector $\Delta_u(v) = q_u(v) - v$ on `Fin d → ℝ`. -/
noncomputable def vecQuantizerErr (σ : ℝ) (v : Fin d → ℝ) : Fin d → ℝ :=
  fun l ↦ quantizerErr σ (v l)

theorem vecQuantizerErr_def (σ : ℝ) (v : Fin d → ℝ) :
    vecQuantizerErr σ v = fun l ↦ quantizerErr σ (v l) := rfl

@[simp, grind =] lemma vecQuantizerErr_apply (σ : ℝ) (v : Fin d → ℝ) (l : Fin d) :
    vecQuantizerErr σ v l = quantizerErr σ (v l) := rfl

theorem vecQuantizerErr_eq_sub (σ : ℝ) (v : Fin d → ℝ) :
    vecQuantizerErr σ v = vecQuantizer σ v - v := rfl

/-- Squared Euclidean norm bound `vecQuantizerErr σ v ⬝ᵥ vecQuantizerErr σ v ≤ d * (σ / 2) ^ 2`. -/
theorem dotProduct_vecQuantizerErr_le {σ : ℝ} (hσ : 0 < σ) (v : Fin d → ℝ) :
    vecQuantizerErr σ v ⬝ᵥ vecQuantizerErr σ v ≤ (d : ℝ) * (σ / 2) ^ 2 := by
  simp only [dotProduct, vecQuantizerErr_apply, ← sq]
  calc ∑ l : Fin d, (quantizerErr σ (v l)) ^ 2
      ≤ ∑ _l : Fin d, (σ / 2) ^ 2 := Finset.sum_le_sum fun l _ ↦ by
        rw [← sq_abs (quantizerErr σ (v l)), quantizerErr_def]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_uniformQuantizer_sub_le hσ (v l)) 2
    _ = (d : ℝ) * (σ / 2) ^ 2 := by simp

/-- Sharp Euclidean `L²` norm bound `‖q_u(v) - v‖₂ ≤ √d * (σ / 2)` for `0 < σ`. -/
theorem norm_toLp_vecQuantizer_sub_le_sqrt {σ : ℝ} (hσ : 0 < σ) (v : Fin d → ℝ) :
    ‖WithLp.toLp 2 (vecQuantizer σ v - v)‖ ≤ Real.sqrt d * (σ / 2) := by
  have hsq : ‖WithLp.toLp 2 (vecQuantizer σ v - v)‖ ^ 2 ≤ (Real.sqrt d * (σ / 2)) ^ 2 := by
    have hnorm : ‖WithLp.toLp 2 (vecQuantizer σ v - v)‖ ^ 2 =
        vecQuantizerErr σ v ⬝ᵥ vecQuantizerErr σ v := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq, Real.norm_eq_abs, quantizerErr_def]
    rw [hnorm, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    exact dotProduct_vecQuantizerErr_le hσ v
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt d * (σ / 2))]
  exact Real.sqrt_le_sqrt hsq

/-- Linear-in-dimension Euclidean `L²` norm bound `‖q_u(v) - v‖₂ ≤ d * (σ / 2)` for `0 < σ`. -/
theorem norm_toLp_vecQuantizer_sub_le {σ : ℝ} (hσ : 0 < σ) (v : Fin d → ℝ) :
    ‖WithLp.toLp 2 (vecQuantizer σ v - v)‖ ≤ (d : ℝ) * (σ / 2) := by
  have hsqrt_le : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have h1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
      conv_rhs => rw [← Real.sqrt_sq (Nat.cast_nonneg d)]
      exact Real.sqrt_le_sqrt (by nlinarith)
  exact (norm_toLp_vecQuantizer_sub_le_sqrt hσ v).trans
    (mul_le_mul_of_nonneg_right hsqrt_le (by positivity))

end UniformQuantizer

section QuantizedProtocol

variable {n p q m r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
  (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ)
  (α σ : ℝ) (Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ)
  (tHist : Fin n → Fin r → ℝ) (xHist : Fin n → Fin r → Fin p → ℝ)
  (θ : Fin n → Fin m → ℝ) (x : Fin n → Fin p → ℝ) (t : ℝ) (θHat : Fin n → Fin m → ℝ)

/-- Quantized adaptive consensus control law. -/
noncomputable def quantizedControl (i : Fin n) : Fin q → ℝ :=
  α • (feedbackGain B P *ᵥ
      ∑ j : Fin n, G.adjMatrix ℝ i j • (vecQuantizer σ (x i) - vecQuantizer σ (x j))) -
    Φ i t (x i) *ᵥ θHat i

theorem quantizedControl_def :
    quantizedControl G B P α σ Φ x t θHat = fun i ↦
      α • (feedbackGain B P *ᵥ
          ∑ j : Fin n, G.adjMatrix ℝ i j • (vecQuantizer σ (x i) - vecQuantizer σ (x j))) -
        Φ i t (x i) *ᵥ θHat i := rfl

@[simp, grind =] lemma quantizedControl_apply (i : Fin n) :
    quantizedControl G B P α σ Φ x t θHat i =
      α • (feedbackGain B P *ᵥ
          ∑ j : Fin n, G.adjMatrix ℝ i j • (vecQuantizer σ (x i) - vecQuantizer σ (x j))) -
        Φ i t (x i) *ᵥ θHat i := rfl

/-- Closed-loop state drift under `quantizedControl`. -/
noncomputable def quantizedStateDrift (i : Fin n) : Fin p → ℝ :=
  A *ᵥ x i + B *ᵥ (α • (feedbackGain B P *ᵥ
      ∑ j : Fin n, G.adjMatrix ℝ i j • (vecQuantizer σ (x i) - vecQuantizer σ (x j))) -
    Φ i t (x i) *ᵥ paramErr θHat θ i)

theorem quantizedStateDrift_def :
    quantizedStateDrift G A B P α σ Φ θ x t θHat = fun i ↦
      A *ᵥ x i + B *ᵥ (α • (feedbackGain B P *ᵥ
          ∑ j : Fin n, G.adjMatrix ℝ i j • (vecQuantizer σ (x i) - vecQuantizer σ (x j))) -
        Φ i t (x i) *ᵥ paramErr θHat θ i) := rfl

@[simp, grind =] lemma quantizedStateDrift_apply (i : Fin n) :
    quantizedStateDrift G A B P α σ Φ θ x t θHat i =
      A *ᵥ x i + B *ᵥ (α • (feedbackGain B P *ᵥ
          ∑ j : Fin n, G.adjMatrix ℝ i j • (vecQuantizer σ (x i) - vecQuantizer σ (x j))) -
        Φ i t (x i) *ᵥ paramErr θHat θ i) := rfl

/-- Substituting `quantizedControl` into `openLoopDrift` yields `quantizedStateDrift`. -/
theorem openLoopDrift_quantizedControl_eq_quantizedStateDrift (i : Fin n) :
    openLoopDrift A B Φ θ t x (quantizedControl G B P α σ Φ x t θHat) i =
      quantizedStateDrift G A B P α σ Φ θ x t θHat i := by
  rw [openLoopDrift_apply, quantizedControl_apply, quantizedStateDrift_apply, paramErr_apply]
  congr 2; rw [Matrix.mulVec_sub]; abel

/-- Decomposition of `quantizedStateDrift` into `closedLoopStateDrift` plus quantization error. -/
theorem quantizedStateDrift_eq_closedLoopStateDrift_add_err (i : Fin n) :
    quantizedStateDrift G A B P α σ Φ θ x t θHat i =
      closedLoopStateDrift G A B P α Φ θ x t θHat i +
        B *ᵥ (α • (feedbackGain B P *ᵥ
          ∑ j : Fin n, G.adjMatrix ℝ i j •
            (vecQuantizerErr σ (x i) - vecQuantizerErr σ (x j)))) := by
  rw [quantizedStateDrift_apply, closedLoopStateDrift_apply]
  have hsum : (∑ j : Fin n, G.adjMatrix ℝ i j • (vecQuantizer σ (x i) - vecQuantizer σ (x j))) =
      (∑ j : Fin n, G.adjMatrix ℝ i j • (x i - x j)) +
        ∑ j : Fin n, G.adjMatrix ℝ i j • (vecQuantizerErr σ (x i) - vecQuantizerErr σ (x j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_add]; congr 1; ext l
    simp only [Pi.sub_apply, Pi.add_apply, vecQuantizer_apply, vecQuantizerErr_apply,
      quantizerErr_def]
    ring
  rw [hsum, Matrix.mulVec_add, smul_add, add_sub_right_comm, Matrix.mulVec_add]; abel

/-- Kronecker vectorial representation of `quantizedStateDrift`. -/
theorem stackVec_quantizedStateDrift :
    stackVec (quantizedStateDrift G A B P α σ Φ θ x t θHat) =
      ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ A) *ᵥ stackVec x +
        α • ((G.lapMatrix ℝ ⊗ₖ (B * feedbackGain B P)) *ᵥ stackVec x) +
        α • ((G.lapMatrix ℝ ⊗ₖ (B * feedbackGain B P)) *ᵥ
          stackVec (fun i ↦ vecQuantizerErr σ (x i))) -
        stackVec (fun i ↦ (B * Φ i t (x i)) *ᵥ (θHat i - θ i)) := by
  ext ⟨i, l⟩
  have hdec := congr_fun
    (quantizedStateDrift_eq_closedLoopStateDrift_add_err G A B P α σ Φ θ x t θHat i) l
  have hcl := congr_fun (stackVec_closedLoopStateDrift G A B P α Φ θ x t θHat) (i, l)
  simp only [stackVec_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at hdec hcl ⊢
  rw [hdec, hcl]
  simp only [kronecker_lapMatrix_mulVec_stackVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- Quantized concurrent-learning parameter adaptation drift. -/
noncomputable def quantizedUpdateDrift (i : Fin n) : Fin m → ℝ :=
  (Φ i t (x i))ᵀ *ᵥ (Bᵀ *ᵥ (P *ᵥ
      ∑ j : Fin n, G.adjMatrix ℝ i j • (vecQuantizer σ (x i) - vecQuantizer σ (x j)))) -
    historyGram Φ tHist xHist i *ᵥ (θHat i - θ i)

theorem quantizedUpdateDrift_def :
    quantizedUpdateDrift G B P σ Φ tHist xHist θ x t θHat = fun i ↦
      (Φ i t (x i))ᵀ *ᵥ (Bᵀ *ᵥ (P *ᵥ
          ∑ j : Fin n, G.adjMatrix ℝ i j • (vecQuantizer σ (x i) - vecQuantizer σ (x j)))) -
        historyGram Φ tHist xHist i *ᵥ (θHat i - θ i) := rfl

@[simp, grind =] lemma quantizedUpdateDrift_apply (i : Fin n) :
    quantizedUpdateDrift G B P σ Φ tHist xHist θ x t θHat i =
      (Φ i t (x i))ᵀ *ᵥ (Bᵀ *ᵥ (P *ᵥ
          ∑ j : Fin n, G.adjMatrix ℝ i j • (vecQuantizer σ (x i) - vecQuantizer σ (x j)))) -
        historyGram Φ tHist xHist i *ᵥ (θHat i - θ i) := rfl

end QuantizedProtocol

end Papers.arxiv_2506_07203
