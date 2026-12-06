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

public import PaperLib.Combinatorics.SpectralGraph.WeightedLaplacian.AlgebraicConnectivity
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2506_07203.Defs
public import Papers.arxiv_2506_07203.ExponentialConsensus
public import Papers.arxiv_2506_07203.QuantizedDecay

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

/-!
# Five-Agent Simulation Benchmark, Weighted Laplacian, and CARE Verification

This module formalizes the Section 5 five-agent unstable numerical benchmark (`p = 4`, `q = 2`,
`n = 5`) under standard Lean axioms for Woocheol Choi and Piljae Jang, *Adaptive Consensus with
Exponential Decay*, `arXiv:2506.07203v1`:

1. **Five-agent communication graph and weighted Laplacian (`SimpleGraph.WeightedGraph`)**:
   Formalizes the five-agent undirected communication graph `simGraph`, establishes
   `5 / 8 ≤ simGraph.algebraicConnectivity` so the simulation coupling gain
   `simAlpha = 8019 / 10000` satisfies `1 / (2 * simGraph.algebraicConnectivity) ≤ simAlpha`,
   constructs the canonical weighted graph `simWeightedGraph : SimpleGraph.WeightedGraph (Fin 5)`
   whose Laplacian equals `simWeightedLap` (`simWeightedGraph_laplacian`), and proves the exact
   weighted algebraic connectivity bound `565 / 1000 ≤ simWeightedGraph.algebraicConnectivity` via
   an explicit sum-of-squares certificate.
2. **Open-loop instability, Kalman controllability, and CARE matrix verification**:
   Proves `simA.det = -3609 / 5000 < 0` (hence `¬ simA.IsHurwitzStable`), Kalman controllability
   `simA.IsControllable simB`, continuous-time stabilizability
   `simA.IsContinuousStabilizable simB`, and constructs the exact unique positive-definite CARE
   solution `simP = areSolution isContinuousStabilizable_simA_simB`. Also formalizes the literal
   and symmetrized printed Section 5 matrices `simPrintedP` and `simPrintedPSymm`, proving that
   neither solves the CARE (`not_isConsensusARE_simPrintedP`,
   `not_isConsensusARE_simPrintedPSymm`).
3. **Concurrent Learning Condition 1 and end-to-end exponential consensus instantiations**:
   Proves Condition 1 on both the unclamped and saturated bounded nonlinear regressors `simPhiRaw`
   and `simPhiBounded`, and instantiates both main theorems end-to-end on the five-agent benchmark
   (`sim_adaptive_consensus_exp_decay` and `sim_quantized_adaptive_consensus_exp_decay`).

## Main declarations

- **Communication graph and weighted Laplacian**:
  `simAdjRel`, `simGraph`, `simGraph_connected`, `algebraicConnectivity_simGraph_ge`, `simAlpha`,
  `simAlpha_pos`, `one_div_two_mul_algebraicConnectivity_le_simAlpha`, `simWeightedLap`,
  `isSymm_simWeightedLap`, `simWeightedLap_mulVec_ones`, `simWeightedLap_neg_iff_adj`, `simWeight`,
  `simWeightedGraph`, `simWeightedGraph_graph`, `simWeightedGraph_laplacian`,
  `algebraicConnectivity_simWeightedGraph_ge`.
- **Open-loop dynamics and CARE**:
  `simA`, `simB`, `simA_det`, `not_isHurwitzStable_simA`, `isControllable_simA_simB`,
  `isContinuousStabilizable_simA_simB`, `simP`, `isConsensusARE_simP`, `simPrintedP`,
  `simPrintedPSymm`, `not_isConsensusARE_simPrintedP`, `not_isConsensusARE_simPrintedPSymm`.
- **Benchmark parameters, regressors, and end-to-end theorems**:
  `simGamma`, `simGamma_pos`, `simBeta`, `simTheta`, `simX0`, `simThetaHat0`, `simTHist`,
  `simXHist`, `simPhiRaw`, `simPhiBounded`, `simPhiBounded_eq_simPhiRaw`, `continuous_simPhiRaw`,
  `continuous_simPhiBounded`, `range_simPhiBounded_subset_matrix_Icc`,
  `isBounded_range_simPhiBounded`, `isConditionOne_simPhiRaw`, `isConditionOne_simPhiBounded`,
  `sim_adaptive_consensus_exp_decay`, `sim_quantized_adaptive_consensus_exp_decay`.

## Source correspondence

Corresponds to `AdCL_v7.tex` (`arXiv:2506.07203v1`), Section 5
(`\label{section5}`, lines 494–714).

## Formalization notes

- In Section 5, line 555 writes `q = 4` as a typographical slip for `p = 4` (with `q = 2` and
  `m = 1` matching `B ∈ ℝ^{4 × 2}` on line 504 and `Φ_d ∈ ℝ^2` on lines 557–561).
- Lines 547–553 print an asymmetric numerical matrix `simPrintedP` (`P_{4,1} = 1.27656` versus
  `P_{1,4} = 1.2765`), and neither `simPrintedP` nor its symmetrization `simPrintedPSymm` satisfies
  $A^\top P + P A - P B B^\top P + I_4 = 0$ (`not_isConsensusARE_simPrintedP`,
  `not_isConsensusARE_simPrintedPSymm`). Accordingly, `simP` is defined as the exact unique
  positive-definite CARE solution `areSolution isContinuousStabilizable_simA_simB`.
-/

@[expose] public section

namespace Papers.arxiv_2506_07203

open Filter Metric PaperLib Set
open scoped Matrix Topology Matrix.Norms.Elementwise

section PrivateHelpers

private lemma posDef_fin_one {M : Matrix (Fin 1) (Fin 1) ℝ} (h0 : 0 < M 0 0) : M.PosDef := by
  have hsymm : M.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i; fin_cases j; rfl
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext <| Fin.forall_fin_one.mpr h)
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton]
  calc x 0 * (M 0 0 * x 0) = M 0 0 * x 0 ^ 2 := by ring
    _ > 0 := mul_pos h0 (sq_pos_of_ne_zero hx0)

private lemma det_fin_four {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
        M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
        M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
        M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
        M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_one_mul,
    Fin.succAbove_zero, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  have h3val : ((3 : Fin 4) : ℕ) = 3 := rfl
  have hs10 : Fin.succAbove (1 : Fin 4) 0 = 0 := rfl
  have hs11 : Fin.succAbove (1 : Fin 4) 1 = 2 := rfl
  have hs12 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
  have hs20 : Fin.succAbove (2 : Fin 4) 0 = 0 := rfl
  have hs21 : Fin.succAbove (2 : Fin 4) 1 = 1 := rfl
  have hs22 : Fin.succAbove (2 : Fin 4) 2 = 3 := rfl
  have hs30 : Fin.succAbove (3 : Fin 4) 0 = 0 := rfl
  have hs31 : Fin.succAbove (3 : Fin 4) 1 = 1 := rfl
  have hs32 : Fin.succAbove (3 : Fin 4) 2 = 2 := rfl
  have hs02 : ((2 : Fin 3).succ : Fin 4) = 3 := rfl
  rw [h3val, hs10, hs11, hs12, hs20, hs21, hs22, hs30, hs31, hs32, hs02]; ring

end PrivateHelpers

/-! ## Five-Agent Unstable Benchmark System (`p = 4`, `q = 2`, `n = 5`) -/

section SimulationBenchmark

/-- Symmetric undirected adjacency relation on `Fin 5` with edges `{0, 1}`, `{0, 3}`, `{0, 4}`,
`{2, 3}`, and `{3, 4}`. -/
def simAdjRel (i j : Fin 5) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
  (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
  (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3)

theorem simAdjRel_def (i j : Fin 5) :
    simAdjRel i j =
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
       (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
       (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3)) := rfl

instance instDecidableRelSimAdjRel : DecidableRel simAdjRel := fun i j ↦ by
  rw [simAdjRel_def]; exact inferInstance

/-- Five-agent undirected communication graph `simGraph : SimpleGraph (Fin 5)`. -/
def simGraph : SimpleGraph (Fin 5) := SimpleGraph.fromRel simAdjRel

theorem simGraph_def : simGraph = SimpleGraph.fromRel simAdjRel := rfl

instance instDecidableRelSimGraphAdj : DecidableRel simGraph.Adj := fun i j ↦ by
  rw [simGraph_def]
  exact decidable_of_iff (i ≠ j ∧ (simAdjRel i j ∨ simAdjRel j i))
    (@SimpleGraph.fromRel_adj (Fin 5) simAdjRel i j).symm

@[simp, grind =]
lemma simGraph_adj_iff (i j : Fin 5) : simGraph.Adj i j ↔ simAdjRel i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- `simGraph` is connected. -/
theorem simGraph_connected : simGraph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun j ↦ ?_⟩
  fin_cases j
  · exact SimpleGraph.Reachable.refl 0
  · exact (by decide : simGraph.Adj 0 1).reachable
  · exact ((by decide : simGraph.Adj 0 3).reachable).trans
      ((by decide : simGraph.Adj 3 2).reachable)
  · exact (by decide : simGraph.Adj 0 3).reachable
  · exact (by decide : simGraph.Adj 0 4).reachable

private lemma simGraph_quadForm_eq (x : Fin 5 → ℝ) :
    x ⬝ᵥ (simGraph.lapMatrix ℝ *ᵥ x) =
      (x 0 - x 1) ^ 2 + (x 0 - x 3) ^ 2 + (x 0 - x 4) ^ 2 +
        (x 2 - x 3) ^ 2 + (x 3 - x 4) ^ 2 := by
  simp only [dotProduct, lapMatrix_mulVec_apply_sum_adjMatrix, SimpleGraph.adjMatrix_apply,
    Fin.sum_univ_five, simGraph_adj_iff, sub_self, mul_zero]
  simp only [(by decide : simAdjRel 0 1), (by decide : ¬ simAdjRel 0 2),
    (by decide : simAdjRel 0 3), (by decide : simAdjRel 0 4), (by decide : simAdjRel 1 0),
    (by decide : ¬ simAdjRel 1 2), (by decide : ¬ simAdjRel 1 3), (by decide : ¬ simAdjRel 1 4),
    (by decide : ¬ simAdjRel 2 0), (by decide : ¬ simAdjRel 2 1), (by decide : simAdjRel 2 3),
    (by decide : ¬ simAdjRel 2 4), (by decide : simAdjRel 3 0), (by decide : ¬ simAdjRel 3 1),
    (by decide : simAdjRel 3 2), (by decide : simAdjRel 3 4), (by decide : simAdjRel 4 0),
    (by decide : ¬ simAdjRel 4 1), (by decide : ¬ simAdjRel 4 2), (by decide : simAdjRel 4 3),
    ↓reduceIte]
  ring

/-- Rational Rayleigh lower bound `5 / 8 ≤ simGraph.algebraicConnectivity`. -/
theorem algebraicConnectivity_simGraph_ge : 5 / 8 ≤ simGraph.algebraicConnectivity := by
  have hleast := isLeast_rayleigh_algebraicConnectivity simGraph (by decide : 2 ≤ 5)
  obtain ⟨x, hx_ones, hx_ne, h_eq⟩ := hleast.1
  rw [h_eq]
  have hx_sum : x 0 + x 1 + x 2 + x 3 + x 4 = 0 := by
    simpa [dotProduct, Fin.sum_univ_five, add_assoc] using hx_ones
  have hx_pos : 0 < x ⬝ᵥ x := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx_ne
    have hsum : 0 < ∑ i : Fin 5, x i ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    simpa [dotProduct, sq] using hsum
  rw [le_div_iff₀ hx_pos, simGraph_quadForm_eq]
  have hdot : x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_five, sq, add_assoc]
  rw [hdot]
  have hp02 : (x 0 - x 2) ^ 2 ≤ 2 * (x 0 - x 3) ^ 2 + 2 * (x 2 - x 3) ^ 2 := by
    nlinarith [sq_nonneg ((x 0 - x 3) - (x 3 - x 2))]
  have hp13 : (x 1 - x 3) ^ 2 ≤ 2 * (x 0 - x 1) ^ 2 + 2 * (x 0 - x 3) ^ 2 := by
    nlinarith [sq_nonneg ((x 1 - x 0) - (x 0 - x 3))]
  have hp14 : (x 1 - x 4) ^ 2 ≤ 2 * (x 0 - x 1) ^ 2 + 2 * (x 0 - x 4) ^ 2 := by
    nlinarith [sq_nonneg ((x 1 - x 0) - (x 0 - x 4))]
  have hp24 : (x 2 - x 4) ^ 2 ≤ 2 * (x 2 - x 3) ^ 2 + 2 * (x 3 - x 4) ^ 2 := by
    nlinarith [sq_nonneg ((x 2 - x 3) - (x 3 - x 4))]
  have hp12 : (x 1 - x 2) ^ 2 ≤
      3 * (x 0 - x 1) ^ 2 + 3 * (x 0 - x 3) ^ 2 + 3 * (x 2 - x 3) ^ 2 := by
    nlinarith [sq_nonneg ((x 1 - x 0) - (x 0 - x 3)),
      sq_nonneg ((x 1 - x 0) - (x 3 - x 2)),
      sq_nonneg ((x 0 - x 3) - (x 3 - x 2))]
  have hid : 5 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) -
      (x 0 + x 1 + x 2 + x 3 + x 4) ^ 2 =
      (x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 0 - x 3) ^ 2 + (x 0 - x 4) ^ 2 +
        (x 1 - x 2) ^ 2 + (x 1 - x 3) ^ 2 + (x 1 - x 4) ^ 2 +
        (x 2 - x 3) ^ 2 + (x 2 - x 4) ^ 2 + (x 3 - x 4) ^ 2 := by ring
  have hsum_sq : (x 0 + x 1 + x 2 + x 3 + x 4) ^ 2 = 0 := by rw [hx_sum]; ring
  nlinarith [sq_nonneg (x 0 - x 4), sq_nonneg (x 3 - x 4)]

/-- Simulation coupling gain `simAlpha = 8019 / 10000` (`0.8019`). -/
noncomputable def simAlpha : ℝ := 8019 / 10000

theorem simAlpha_def : simAlpha = 8019 / 10000 := rfl

/-- Strict positivity `0 < simAlpha`. -/
theorem simAlpha_pos : 0 < simAlpha := by rw [simAlpha_def]; norm_num

/-- `simAlpha = 8019 / 10000` satisfies the Lyapunov coupling threshold
`1 / (2 * simGraph.algebraicConnectivity) ≤ simAlpha`. -/
theorem one_div_two_mul_algebraicConnectivity_le_simAlpha :
    1 / (2 * simGraph.algebraicConnectivity) ≤ simAlpha := by
  have hle : 1 / (2 * simGraph.algebraicConnectivity) ≤ 1 / (5 / 4 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [algebraicConnectivity_simGraph_ge])
  rw [simAlpha_def]; linarith

/-- Exact `5 × 5` weighted Laplacian matrix of the five-agent simulation network. -/
noncomputable def simWeightedLap : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2168 / 1000  | 0, 1 => -1037 / 1000 | 0, 2 => 0
    | 0, 3 => -865 / 1000  | 0, 4 => -266 / 1000
    | 1, 0 => -1037 / 1000 | 1, 1 => 1037 / 1000  | 1, 2 => 0
    | 1, 3 => 0            | 1, 4 => 0
    | 2, 0 => 0            | 2, 1 => 0            | 2, 2 => 1651 / 1000
    | 2, 3 => -1651 / 1000 | 2, 4 => 0
    | 3, 0 => -865 / 1000  | 3, 1 => 0            | 3, 2 => -1651 / 1000
    | 3, 3 => 2863 / 1000  | 3, 4 => -347 / 1000
    | 4, 0 => -266 / 1000  | 4, 1 => 0            | 4, 2 => 0
    | 4, 3 => -347 / 1000  | 4, 4 => 613 / 1000

/-- `simWeightedLap` is symmetric. -/
theorem isSymm_simWeightedLap : simWeightedLap.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [simWeightedLap]

/-- The all-ones vector lies in the kernel of `simWeightedLap`. -/
theorem simWeightedLap_mulVec_ones : simWeightedLap *ᵥ (1 : Fin 5 → ℝ) = 0 := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, simWeightedLap] <;>
    norm_num

/-- Off-diagonal entries of `simWeightedLap` are strictly negative if and only if the corresponding
agents are adjacent in `simGraph`. -/
theorem simWeightedLap_neg_iff_adj (i j : Fin 5) (hij : i ≠ j) :
    simWeightedLap i j < 0 ↔ simGraph.Adj i j := by
  fin_cases i <;> fin_cases j <;> simp_all [simWeightedLap, simGraph_adj_iff, simAdjRel] <;>
    norm_num

/-- Symmetric edge weights matching the off-diagonal entries of `simWeightedLap`. -/
noncomputable def simWeight (i j : Fin 5) : ℝ :=
  match i, j with
  | 0, 1 | 1, 0 => 1037 / 1000
  | 0, 3 | 3, 0 => 865 / 1000
  | 0, 4 | 4, 0 => 266 / 1000
  | 2, 3 | 3, 2 => 1651 / 1000
  | 3, 4 | 4, 3 => 347 / 1000
  | _, _ => 0

/-- Canonical `SimpleGraph.WeightedGraph (Fin 5)` carrier underlying `simWeightedLap`. -/
noncomputable def simWeightedGraph : SimpleGraph.WeightedGraph (Fin 5) where
  graph := simGraph
  weight := simWeight
  weight_symm := by intro u v; fin_cases u <;> fin_cases v <;> rfl
  weight_pos_of_adj := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [simGraph_adj_iff, simAdjRel, simWeight]
  weight_eq_zero_of_not_adj := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [simGraph_adj_iff, simAdjRel, simWeight]

/-- The underlying simple graph of `simWeightedGraph` is `simGraph`. -/
theorem simWeightedGraph_graph : simWeightedGraph.graph = simGraph := rfl

/-- The weighted Laplacian of `simWeightedGraph` equals `simWeightedLap`. -/
theorem simWeightedGraph_laplacian : simWeightedGraph.laplacian = simWeightedLap := by
  ext i j
  have h1 : simWeightedGraph.laplacian i j = (simWeightedGraph.laplacian *ᵥ Pi.single j 1) i := by
    simp
  rw [h1, SimpleGraph.WeightedGraph.laplacian_mulVec_apply_univ]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_five, simWeightedGraph, simWeight, simWeightedLap] <;> norm_num

/-- Rational Rayleigh lower bound `565 / 1000 ≤ simWeightedGraph.algebraicConnectivity`, proved
via an explicit sum-of-squares certificate on the orthogonal complement of the all-ones vector. -/
theorem algebraicConnectivity_simWeightedGraph_ge :
    565 / 1000 ≤ simWeightedGraph.algebraicConnectivity := by
  obtain ⟨x, hx_sum, hx_ne, hx_eq⟩ := simWeightedGraph.algebraicConnectivity_attained (by decide)
  rw [← hx_eq]
  have hx_pos : 0 < x ⬝ᵥ x := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx_ne
    have hsum : 0 < ∑ i : Fin 5, x i ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    simpa [dotProduct, sq] using hsum
  rw [le_div_iff₀ hx_pos, simWeightedGraph_laplacian]
  have hsum0 : x 0 + x 1 + x 2 + x 3 + x 4 = 0 := by
    simpa [Fin.sum_univ_five, add_assoc] using hx_sum
  have hdot : x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_five, sq, add_assoc]
  have hquad : 1000 * (x ⬝ᵥ (simWeightedLap *ᵥ x)) =
      1037 * (x 0 - x 1) ^ 2 + 865 * (x 0 - x 3) ^ 2 + 266 * (x 0 - x 4) ^ 2 +
        1651 * (x 2 - x 3) ^ 2 + 347 * (x 3 - x 4) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_five, simWeightedLap]
    ring
  set e01 : ℝ := x 0 - x 1
  set e03 : ℝ := x 0 - x 3
  set e04 : ℝ := x 0 - x 4
  set e23 : ℝ := x 2 - x 3
  set e34 : ℝ := x 3 - x 4
  have hsos :
      1000 * (x ⬝ᵥ (simWeightedLap *ᵥ x)) - 565 * (x ⬝ᵥ x) =
        113 / 3 * (e04 + 3 * e01) ^ 2 + 113 * (e23 - e34) ^ 2 +
        113 / 3 * (e03 + 3 * e23) ^ 2 + 113 * (e03 + e01) ^ 2 +
        113 * (e01 + e03 - e23) ^ 2 + 339 / 4 * (e03 + 8 / 3 * e23) ^ 2 +
        20 * e01 ^ 2 + 775 / 12 * e03 ^ 2 + 7 / 3 * e04 ^ 2 +
        94 / 3 * e23 ^ 2 + 8 * e34 ^ 2 -
        113 * (x 0 + x 1 + x 2 + x 3 + x 4) ^ 2 := by
    rw [hquad, hdot]; dsimp only [e01, e03, e04, e23, e34]; ring
  have hzero : 113 * (x 0 + x 1 + x 2 + x 3 + x 4) ^ 2 = 0 := by rw [hsum0]; ring
  have hnn : 0 ≤ 1000 * (x ⬝ᵥ (simWeightedLap *ᵥ x)) - 565 * (x ⬝ᵥ x) := by
    rw [hsos, hzero, sub_zero]; positivity
  linarith

/-- Exact `4 × 4` open-loop state transition matrix `simA`. -/
noncomputable def simA : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -4 / 5  | 0, 1 => 3 / 10  | 0, 2 => 1 / 5  | 0, 3 => 11 / 10
    | 1, 0 => 2 / 5   | 1, 1 => -1 / 2  | 1, 2 => 6 / 5  | 1, 3 => 3 / 5
    | 2, 0 => 7 / 10  | 2, 1 => 9 / 10  | 2, 2 => 1 / 5  | 2, 3 => 1 / 2
    | 3, 0 => 13 / 10 | 3, 1 => 11 / 10 | 3, 2 => 2 / 5  | 3, 3 => -1 / 10

/-- Exact `4 × 2` open-loop control input matrix `simB`. -/
noncomputable def simB : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 6 / 5   | 0, 1 => 7 / 10
    | 1, 0 => 3 / 5   | 1, 1 => 13 / 10
    | 2, 0 => 11 / 10 | 2, 1 => 7 / 5
    | 3, 0 => 9 / 10  | 3, 1 => 6 / 5

/-- Exact determinant `simA.det = -3609 / 5000`. -/
theorem simA_det : simA.det = -3609 / 5000 := by
  rw [det_fin_four]; simp only [simA, Matrix.of_apply]; norm_num

/-- Open-loop Hurwitz instability of `simA`: because `Fintype.card (Fin 4) = 4` is even while
`simA.det = -3609 / 5000 < 0`, `simA` has at least one unstable eigenvalue
(`¬ simA.IsHurwitzStable`). -/
theorem not_isHurwitzStable_simA : ¬ simA.IsHurwitzStable := by
  intro hH
  have hpos : 0 < simA.det := hH.det_pos_of_even (by decide : Even (Fintype.card (Fin 4)))
  rw [simA_det] at hpos; norm_num at hpos

private noncomputable def simKalmanCols : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match j with
    | 0 => simB i 0
    | 1 => simB i 1
    | 2 => (simA *ᵥ fun k ↦ simB k 0) i
    | 3 => (simA *ᵥ fun k ↦ simB k 1) i

private lemma simKalmanCols_det : simKalmanCols.det = -9551 / 500000 := by
  rw [det_fin_four]
  simp only [simKalmanCols, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, simA,
    simB]
  norm_num

private lemma simKalmanCols_col_mem_reachable (j : Fin 4) :
    (fun i : Fin 4 ↦ simKalmanCols i j) ∈ Matrix.reachableSubmodule simA simB := by
  rw [Matrix.mem_reachableSubmodule_iff_exists_control]
  fin_cases j
  · exact ⟨1, fun _ ↦ Pi.single 0 1, by
      ext i; simp [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero, simKalmanCols,
        Matrix.mulVec, dotProduct]⟩
  · exact ⟨1, fun _ ↦ Pi.single 1 1, by
      ext i; simp [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero, simKalmanCols,
        Matrix.mulVec, dotProduct]⟩
  · exact ⟨2, fun k ↦ if k = 0 then Pi.single 0 1 else 0, by
      ext i; simp [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero, simKalmanCols,
        Matrix.mulVec, dotProduct]⟩
  · exact ⟨2, fun k ↦ if k = 0 then Pi.single 1 1 else 0, by
      ext i; simp [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero, simKalmanCols,
        Matrix.mulVec, dotProduct]⟩

/-- The benchmark pair `(simA, simB)` is Kalman controllable. -/
theorem isControllable_simA_simB : simA.IsControllable simB := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro v
  have hunit : IsUnit simKalmanCols.det :=
    isUnit_iff_ne_zero.mpr (by rw [simKalmanCols_det]; norm_num)
  let w : Fin 4 → ℝ := simKalmanCols⁻¹ *ᵥ v
  have hw_eq : simKalmanCols *ᵥ w = v := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv simKalmanCols hunit, Matrix.one_mulVec]
  have hlin : ∑ j : Fin 4, w j • (fun i : Fin 4 ↦ simKalmanCols i j) = simKalmanCols *ᵥ w := by
    ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [← hw_eq, ← hlin]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ (w j) (simKalmanCols_col_mem_reachable j)

/-- The benchmark pair `(simA, simB)` is continuously stabilizable. -/
theorem isContinuousStabilizable_simA_simB : simA.IsContinuousStabilizable simB :=
  isControllable_simA_simB.isContinuousStabilizable

/-- Exact unique positive-definite CARE solution `simP` for `(simA, simB)`. -/
noncomputable def simP : Matrix (Fin 4) (Fin 4) ℝ :=
  areSolution isContinuousStabilizable_simA_simB

theorem simP_def : simP = areSolution isContinuousStabilizable_simA_simB := rfl

/-- `simP` solves `IsConsensusARE simA simB simP`. -/
theorem isConsensusARE_simP : IsConsensusARE simA simB simP :=
  areSolution_spec isContinuousStabilizable_simA_simB

/-- Literal `4 × 4` numerical matrix printed for the CARE solution in Section 5, including the
asymmetric entry `(3, 0) ↦ 1.27656` versus `(0, 3) ↦ 1.2765`. -/
noncomputable def simPrintedP : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 28917 / 10000  | 0, 1 => -3741 / 10000 | 0, 2 => -18010 / 10000
    | 0, 3 => 12765 / 10000
    | 1, 0 => -3741 / 10000  | 1, 1 => 5278 / 10000  | 1, 2 => 3487 / 10000
    | 1, 3 => -738 / 10000
    | 2, 0 => -18010 / 10000 | 2, 1 => 3487 / 10000  | 2, 2 => 21217 / 10000
    | 2, 3 => -10746 / 10000
    | 3, 0 => 127656 / 100000 | 3, 1 => -738 / 10000 | 3, 2 => -10746 / 10000
    | 3, 3 => 11882 / 10000

/-- Symmetrized version of `simPrintedP` replacing entry `(3, 0)` with `12765 / 10000`. -/
noncomputable def simPrintedPSymm : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 28917 / 10000  | 0, 1 => -3741 / 10000 | 0, 2 => -18010 / 10000
    | 0, 3 => 12765 / 10000
    | 1, 0 => -3741 / 10000  | 1, 1 => 5278 / 10000  | 1, 2 => 3487 / 10000
    | 1, 3 => -738 / 10000
    | 2, 0 => -18010 / 10000 | 2, 1 => 3487 / 10000  | 2, 2 => 21217 / 10000
    | 2, 3 => -10746 / 10000
    | 3, 0 => 12765 / 10000  | 3, 1 => -738 / 10000  | 3, 2 => -10746 / 10000
    | 3, 3 => 11882 / 10000

/-- The literal printed matrix `simPrintedP` fails `IsConsensusARE simA simB simPrintedP`
(already failing symmetry at entries `(3, 0)` and `(0, 3)`). -/
theorem not_isConsensusARE_simPrintedP : ¬ IsConsensusARE simA simB simPrintedP := by
  intro h
  have hsymm : simPrintedP.IsSymm := Matrix.isHermitian_iff_isSymm.mp h.posDef.isHermitian
  have h30 : simPrintedP 3 0 = simPrintedP 0 3 := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsymm.eq 0) 3
  simp only [simPrintedP, Matrix.of_apply] at h30
  norm_num at h30

/-- Even after symmetrizing entry `(3, 0)`, `simPrintedPSymm` does not solve
`IsConsensusARE simA simB simPrintedPSymm` (its `(0, 0)` CARE residual is nonzero). -/
theorem not_isConsensusARE_simPrintedPSymm : ¬ IsConsensusARE simA simB simPrintedPSymm := by
  intro h
  rw [isConsensusARE_iff] at h
  have h00 := congr_fun (congr_fun h.2 0) 0
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.one_apply_eq, Matrix.zero_apply, Fin.sum_univ_four, Fin.sum_univ_two, simA, simB,
    simPrintedPSymm, Matrix.of_apply] at h00
  norm_num at h00

/-- Constant uncertainty offsets `γ = (0.4157, 0.4017, 0.0302, 0.1996, 0.2634)`. -/
noncomputable def simGamma : Fin 5 → ℝ
  | 0 => 4157 / 10000 | 1 => 4017 / 10000 | 2 => 302 / 10000
  | 3 => 1996 / 10000 | 4 => 2634 / 10000

/-- Every entry `simGamma d` (`d : Fin 5`) is strictly positive. -/
theorem simGamma_pos (d : Fin 5) : 0 < simGamma d := by
  fin_cases d <;> simp only [simGamma] <;> norm_num

/-- Nonlinear regressor coefficients `β = (0.3437, 0.5474, 0.5233, 0.2433, 0.3597)`. -/
noncomputable def simBeta : Fin 5 → ℝ
  | 0 => 3437 / 10000 | 1 => 5474 / 10000 | 2 => 5233 / 10000
  | 3 => 2433 / 10000 | 4 => 3597 / 10000

/-- Reference parameter vector `θ = (3, 6, 1.5, 5.5, 0.5)`. -/
noncomputable def simTheta : Fin 5 → Fin 1 → ℝ := fun d _ ↦ match d with
  | 0 => 3 | 1 => 6 | 2 => 3 / 2 | 3 => 11 / 2 | 4 => 1 / 2

/-- Initial agent states `x_d(0) ∈ ℝ^4` for `d ∈ Fin 5`. -/
noncomputable def simX0 : Fin 5 → Fin 4 → ℝ := fun d j ↦ match d, j with
  | 0, 0 => -49 / 8 | 0, 1 => 35 / 8  | 0, 2 => 79 / 8  | 0, 3 => -65 / 8
  | 1, 0 => 1       | 1, 1 => -17 / 2 | 1, 2 => -5 / 2  | 1, 3 => 10
  | 2, 0 => -5      | 2, 1 => 15 / 2  | 2, 2 => -7 / 2  | 2, 3 => 1
  | 3, 0 => 81 / 8  | 3, 1 => -31 / 8 | 3, 2 => -23 / 8 | 3, 3 => -27 / 8
  | 4, 0 => 9 / 8   | 4, 1 => 1 / 8   | 4, 2 => -7 / 8  | 4, 3 => -3 / 8

/-- Initial parameter estimates `θHat(0) = (1, 1, 3, 2, 5)`. -/
def simThetaHat0 : Fin 5 → Fin 1 → ℝ := fun d _ ↦ match d with
  | 0 => 1 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 5

/-- Zero historical sample times for the five-agent benchmark. -/
def simTHist : Fin 5 → Fin 1 → ℝ := 0

theorem simTHist_def : simTHist = 0 := rfl

@[simp, grind =] lemma simTHist_apply (d : Fin 5) (k : Fin 1) : simTHist d k = 0 := rfl

/-- Zero historical state samples for the five-agent benchmark. -/
def simXHist : Fin 5 → Fin 1 → Fin 4 → ℝ := 0

theorem simXHist_def : simXHist = 0 := rfl

@[simp, grind =] lemma simXHist_apply (d : Fin 5) (k : Fin 1) : simXHist d k = 0 := rfl

/-- Unclamped benchmark regressor
`Φ_d(t, x) = (γ_d + β_d exp(-(d + 1)) x₀, γ_d + β_d exp(-(d + 1)) x₁)ᵀ`. -/
noncomputable def simPhiRaw (d : Fin 5) (_t : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun k _ ↦
    simGamma d + simBeta d * Real.exp (-((d : ℝ) + 1)) * x (Fin.castLE (by decide) k)

theorem simPhiRaw_def (d : Fin 5) (t : ℝ) (x : Fin 4 → ℝ) :
    simPhiRaw d t x = Matrix.of fun k _ ↦
      simGamma d + simBeta d * Real.exp (-((d : ℝ) + 1)) * x (Fin.castLE (by decide) k) := rfl

@[simp, grind =]
lemma simPhiRaw_apply_zero (d : Fin 5) (t : ℝ) (x : Fin 4 → ℝ) (l : Fin 1) :
    simPhiRaw d t x 0 l = simGamma d + simBeta d * Real.exp (-((d : ℝ) + 1)) * x 0 := rfl

@[simp, grind =]
lemma simPhiRaw_apply_one (d : Fin 5) (t : ℝ) (x : Fin 4 → ℝ) (l : Fin 1) :
    simPhiRaw d t x 1 l = simGamma d + simBeta d * Real.exp (-((d : ℝ) + 1)) * x 1 := rfl

/-- Saturated bounded continuous regressor clamping `x 0` and `x 1` to `[-R, R]`. -/
noncomputable def simPhiBounded (R : ℝ) (d : Fin 5) (_t : ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun k _ ↦
    simGamma d +
      simBeta d * Real.exp (-((d : ℝ) + 1)) *
        max (-R) (min R (x (Fin.castLE (by decide) k)))

theorem simPhiBounded_def (R : ℝ) (d : Fin 5) (t : ℝ) (x : Fin 4 → ℝ) :
    simPhiBounded R d t x = Matrix.of fun k _ ↦
      simGamma d +
        simBeta d * Real.exp (-((d : ℝ) + 1)) *
          max (-R) (min R (x (Fin.castLE (by decide) k))) := rfl

@[simp, grind =]
lemma simPhiBounded_apply_zero (R : ℝ) (d : Fin 5) (t : ℝ) (x : Fin 4 → ℝ) (l : Fin 1) :
    simPhiBounded R d t x 0 l =
      simGamma d + simBeta d * Real.exp (-((d : ℝ) + 1)) * max (-R) (min R (x 0)) := rfl

@[simp, grind =]
lemma simPhiBounded_apply_one (R : ℝ) (d : Fin 5) (t : ℝ) (x : Fin 4 → ℝ) (l : Fin 1) :
    simPhiBounded R d t x 1 l =
      simGamma d + simBeta d * Real.exp (-((d : ℝ) + 1)) * max (-R) (min R (x 1)) := rfl

/-- On the saturation box `|x 0| ≤ R ∧ |x 1| ≤ R`, `simPhiBounded R d t x` coincides identically
with `simPhiRaw d t x`. -/
theorem simPhiBounded_eq_simPhiRaw {R : ℝ} (d : Fin 5) (t : ℝ) {x : Fin 4 → ℝ}
    (hx0 : |x 0| ≤ R) (hx1 : |x 1| ≤ R) :
    simPhiBounded R d t x = simPhiRaw d t x := by
  obtain ⟨h0l, h0u⟩ := abs_le.mp hx0
  obtain ⟨h1l, h1u⟩ := abs_le.mp hx1
  ext k l; revert k l
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_one.mpr ?_, Fin.forall_fin_one.mpr ?_⟩
  · rw [simPhiBounded_apply_zero, simPhiRaw_apply_zero, min_eq_right h0u, max_eq_right h0l]
  · rw [simPhiBounded_apply_one, simPhiRaw_apply_one, min_eq_right h1u, max_eq_right h1l]

/-- Joint continuity of `Function.uncurry (simPhiRaw d)`. -/
theorem continuous_simPhiRaw (d : Fin 5) : Continuous (Function.uncurry (simPhiRaw d)) := by
  refine continuous_matrix fun k _ ↦ ?_
  simp only [Function.uncurry, simPhiRaw, Matrix.of_apply]
  exact continuous_const.add (continuous_const.mul
    ((continuous_apply (Fin.castLE (by decide) k)).comp continuous_snd))

/-- Joint continuity of `Function.uncurry (simPhiBounded R d)`. -/
theorem continuous_simPhiBounded (R : ℝ) (d : Fin 5) :
    Continuous (Function.uncurry (simPhiBounded R d)) := by
  refine continuous_matrix fun k _ ↦ ?_
  simp only [Function.uncurry, simPhiBounded, Matrix.of_apply]
  exact continuous_const.add (continuous_const.mul
    (continuous_const.max (continuous_const.min
      ((continuous_apply (Fin.castLE (by decide) k)).comp continuous_snd))))

/-- Every value of `simPhiBounded R d` lies in a compact entrywise box `[-B, B].matrix`. -/
theorem range_simPhiBounded_subset_matrix_Icc (R : ℝ) (d : Fin 5) :
    ∃ B : ℝ, 0 ≤ B ∧
      Set.range (Function.uncurry (simPhiBounded R d)) ⊆ (Set.Icc (-B) B).matrix := by
  set B : ℝ := |simGamma d| + |simBeta d| * Real.exp (-((d : ℝ) + 1)) * |R|
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  rintro _ ⟨⟨_, x⟩, rfl⟩
  rw [Set.mem_matrix]
  intro k _
  simp only [Function.uncurry, simPhiBounded, Matrix.of_apply, Set.mem_Icc, ← abs_le]
  set u : ℝ := max (-R) (min R (x (Fin.castLE (by decide) k)))
  have hu_le : |u| ≤ |R| := abs_le.mpr
    ⟨(neg_le_neg (le_abs_self R)).trans (le_max_left (-R) _),
      max_le (neg_le_abs R) ((min_le_left R _).trans (le_abs_self R))⟩
  calc |simGamma d + simBeta d * Real.exp (-((d : ℝ) + 1)) * u|
      ≤ |simGamma d| + |simBeta d * Real.exp (-((d : ℝ) + 1)) * u| := abs_add_le _ _
    _ = |simGamma d| + |simBeta d| * Real.exp (-((d : ℝ) + 1)) * |u| := by
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ B := add_le_add_right (mul_le_mul_of_nonneg_left hu_le (by positivity)) _

/-- Global boundedness of `Set.range (Function.uncurry (simPhiBounded R d))` for every `R : ℝ` and
agent `d : Fin 5`. -/
theorem isBounded_range_simPhiBounded (R : ℝ) (d : Fin 5) :
    Bornology.IsBounded (Set.range (Function.uncurry (simPhiBounded R d))) := by
  obtain ⟨_, _, hsub⟩ := range_simPhiBounded_subset_matrix_Icc R d
  exact isCompact_Icc.matrix.isBounded.subset hsub

/-- `simPhiRaw` satisfies Concurrent Learning Condition 1 at `(simTHist, simXHist) = (0, 0)`. -/
theorem isConditionOne_simPhiRaw : IsConditionOne simPhiRaw simTHist simXHist := by
  rw [isConditionOne_iff_posDef_historyGram]
  intro d; refine posDef_fin_one ?_; rw [historyGram_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_two, simTHist_apply, simXHist_apply, Pi.zero_apply,
    simPhiRaw_apply_zero, simPhiRaw_apply_one, mul_zero, add_zero]
  have hg := simGamma_pos d; positivity

/-- For every `0 ≤ R`, `simPhiBounded R` satisfies Concurrent Learning Condition 1 at
`(simTHist, simXHist) = (0, 0)`. -/
theorem isConditionOne_simPhiBounded {R : ℝ} (hR : 0 ≤ R) :
    IsConditionOne (simPhiBounded R) simTHist simXHist := by
  rw [isConditionOne_iff_posDef_historyGram]
  intro d
  have heq : historyGram (simPhiBounded R) simTHist simXHist d =
      historyGram simPhiRaw simTHist simXHist d := by
    rw [historyGram_def, historyGram_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [simPhiBounded_eq_simPhiRaw d _ (by simp [hR]) (by simp [hR])]
  rw [heq]; exact isConditionOne_iff_posDef_historyGram.mp isConditionOne_simPhiRaw d

/-- **End-to-end unquantized exponential adaptive consensus on the five-agent benchmark.**
On the five-agent undirected graph `simGraph` with open-loop unstable `4 × 4` dynamics
`(simA, simB)`, CARE solution `simP`, simulation coupling gain `simAlpha = 8019 / 10000`, and
saturated nonlinear regressor `simPhiBounded R` (`0 ≤ R`), a global classical trajectory `(x, θHat)`
starting at `(simX0, simThetaHat0)` exists on `[0, ∞)` and converges exponentially fast both to
state consensus and to the true parameter vector `simTheta` (and every classical trajectory of the
unclamped regressor `simPhiRaw` likewise converges exponentially at a strictly positive rate). -/
theorem sim_adaptive_consensus_exp_decay {R : ℝ} (hR : 0 ≤ R) :
    (∃ (x : ℝ → Fin 5 → Fin 4 → ℝ) (θHat : ℝ → Fin 5 → Fin 1 → ℝ),
      x 0 = simX0 ∧ θHat 0 = simThetaHat0 ∧ Continuous x ∧ Continuous θHat ∧
      IsAdaptiveConsensusTrajectory simGraph simA simB simP simAlpha (simPhiBounded R)
        simTHist simXHist simTheta 0 x θHat ∧
      Dynamics.ConvergesToConsensus (fun i s ↦ WithLp.toLp 2 (x s i)) ∧
      (∀ i : Fin 5, Tendsto (fun t ↦ θHat t i) atTop (𝓝 (simTheta i)))) ∧
    (∀ (x : ℝ → Fin 5 → Fin 4 → ℝ) (θHat : ℝ → Fin 5 → Fin 1 → ℝ),
      IsAdaptiveConsensusTrajectory simGraph simA simB simP simAlpha simPhiRaw
        simTHist simXHist simTheta 0 x θHat →
      0 < adaptiveDecayRate simGraph simP (by decide) isConditionOne_simPhiRaw ∧
        Dynamics.ConvergesToConsensus (fun i s ↦ WithLp.toLp 2 (x s i)) ∧
        (∀ i : Fin 5, Tendsto (fun t ↦ θHat t i) atTop (𝓝 (simTheta i)))) := by
  refine ⟨?_, fun x θHat htraj ↦ ?_⟩
  · obtain ⟨x, θHat, hx0, hθ0, hcx, hcθ, htraj⟩ := exists_adaptiveConsensusTrajectory
      simGraph simA simB simP simAlpha (simPhiBounded R) simTHist simXHist simTheta
      (continuous_simPhiBounded R) (isBounded_range_simPhiBounded R) 0 simX0 simThetaHat0
    have hdec := adaptive_consensus_exp_decay (by decide : 2 ≤ 5) simGraph_connected
      isConsensusARE_simP (isConditionOne_simPhiBounded hR)
      one_div_two_mul_algebraicConnectivity_le_simAlpha htraj
    exact ⟨x, θHat, hx0, hθ0, hcx, hcθ, htraj, hdec.2.2.2.2.2.1, hdec.2.2.2.2.2.2⟩
  · have hdec := adaptive_consensus_exp_decay (by decide : 2 ≤ 5) simGraph_connected
      isConsensusARE_simP isConditionOne_simPhiRaw
      one_div_two_mul_algebraicConnectivity_le_simAlpha htraj
    exact ⟨hdec.1, hdec.2.2.2.2.2.1, hdec.2.2.2.2.2.2⟩

/-- **End-to-end quantized exponential practical consensus on the five-agent benchmark.**
On the five-agent benchmark `(simGraph, simA, simB, simP, simAlpha)` with `simPhiBounded R`
(`0 ≤ R`), there exists `C ≥ 0` independent of `σ` such that for every quantization step `0 < σ`
(including `σ = 5`, `σ = 10`, and `σ = 15`), there exists a global Krasovskii trajectory `(x, θHat)`
starting at `(simX0, simThetaHat0)` on `[0, ∞)` whose configuration diameter and parameter
estimation errors decay exponentially up to an `O(σ)` practical error bound. -/
theorem sim_quantized_adaptive_consensus_exp_decay {R : ℝ} (hR : 0 ≤ R) :
    let hCond := isConditionOne_simPhiBounded hR
    let μ := quantizedDecayRate simGraph simP (by decide) hCond
    0 < μ ∧ ∃ C ≥ (0 : ℝ), ∀ {σ : ℝ}, 0 < σ →
      ∃ (x : ℝ → Fin 5 → Fin 4 → ℝ) (θHat : ℝ → Fin 5 → Fin 1 → ℝ),
        x 0 = simX0 ∧ θHat 0 = simThetaHat0 ∧
        IsQuantizedConsensusKrasovskiiSol simGraph simA simB simP simAlpha σ (simPhiBounded R)
          simTHist simXHist simTheta 0 x θHat ∧
        ∀ t ≥ (0 : ℝ),
          Dynamics.configDiam (fun i s ↦ WithLp.toLp 2 (x s i)) t ≤
            Real.sqrt (2 / (simGraph.algebraicConnectivity *
                posDefMinBound isConsensusARE_simP.posDef)) *
              (Real.exp (-(μ / 2) * t) *
                Real.sqrt (quantizedConsensusLyapunov simGraph simP simTheta simX0 simThetaHat0) +
                Real.sqrt C * σ) ∧
          ∀ i : Fin 5,
            ‖WithLp.toLp 2 (paramErr (θHat t) simTheta i)‖ ≤
              Real.exp (-(μ / 2) * t) *
                Real.sqrt (quantizedConsensusLyapunov simGraph simP simTheta simX0 simThetaHat0) +
                Real.sqrt C * σ := by
  intro hCond μ
  have hμ : 0 < μ := quantizedDecayRate_pos simGraph (by decide : 2 ≤ 5) simGraph_connected
    isConsensusARE_simP.posDef (by decide : 0 < 5) hCond
  obtain ⟨C, hC_nn, hexp⟩ := quantized_adaptive_consensus_exp_decay simGraph (by decide : 2 ≤ 5)
    simGraph_connected isConsensusARE_simP one_div_two_mul_algebraicConnectivity_le_simAlpha
    (continuous_simPhiBounded R) (isBounded_range_simPhiBounded R) hCond
  refine ⟨hμ, C, hC_nn, fun {σ} hσ ↦ ?_⟩
  obtain ⟨x, θHat, hx0, hθ0, hSol⟩ := exists_quantizedConsensusKrasovskiiSol
    simGraph simA simB simP simAlpha hσ (continuous_simPhiBounded R)
    (isBounded_range_simPhiBounded R) simTHist simXHist simTheta 0 simX0 simThetaHat0
  refine ⟨x, θHat, hx0, hθ0, hSol, fun t ht ↦ ?_⟩
  have hbound := hexp hσ simTheta 0 x θHat hSol t ht
  rw [sub_zero, hx0, hθ0] at hbound
  exact ⟨hbound.2.1, hbound.2.2⟩

end SimulationBenchmark

end Papers.arxiv_2506_07203
