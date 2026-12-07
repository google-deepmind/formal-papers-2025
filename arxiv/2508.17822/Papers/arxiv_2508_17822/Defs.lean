module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Rubin, Sahil Loomba, Nick S.
   Jones, "Limits of message passing for node classification: How class-bottlenecks restrict
   signal-to-noise ratio", arXiv:2508.17822 (v1), https://arxiv.org/abs/2508.17822. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.NormalizedAdjacency
import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Data.Fintype.Card
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ConditionalExpectation

/-!
# Core Definitions for MPNN Signal-to-Noise Ratio, Bottlenecks, and SBMs

This module defines the shared mathematical objects and basic API lemmas for the formalization of
Rubin, Loomba, and Jones, *Limits of message passing for node classification: How
class-bottlenecks restrict signal-to-noise ratio* (`arXiv:2508.17822v1`):

1. **Graph homophily, connectivity, and local bottlenecking scores**:
   - `kroneckerDelta`, `edgeHomophily`, `nodeHomophily`, `weightedHomophily`,
     `higherOrderHomophily`, `selfConnectivity`, `higherOrderSelfConn`, `totalConnectivity`,
     `higherOrderTotalConn` (`eq:edge_node_homophily`, `eq:def_weighted_homophily`,
     `eq:p_order_connectivity`).
   - `classBottleneckScore`, `selfBottleneckScore`, `totalBottleneckScore`
     (`eq:p_order_local_homophily`).
2. **MPNNs, SGC, ReLU GCN, Jacobians, and sensitivities on arbitrary-width Euclidean spaces**:
   - `MPNNModel`, `mpnnStep`, `mpnnEval`, `nodewiseMap`, `sgcEval`, `reluVec`, `reluGcnStep`,
     `reluGcnMPNN` (`eq:mpnn`, `eq:sgc`).
   - `nodeMapPartial`, `nodeBlockJacobian`, `signalSensitivity`, `noiseSensitivity`,
     `globalSensitivity`, and node averages `avgSignalSensitivity`, `avgNoiseSensitivity`,
     `avgGlobalSensitivity` (`eq:signal_sensitivity`, `eq:noise_and_global_sensitivity`).
3. **Feature decomposition, covariance structure, and SNR**:
   - `FeatureModel`, `FeatureModel.featureMat`, `linearizedNodeMap`, `signalNoiseRatio`
     (`eq:featuredecomp`, `eq:total_covariance`, `eq:snr_def`), plus independence-derived
     conditional expectation and conditional variance lemmas.
4. **Stochastic block models and confusion matrices**:
   - `confusionMatrix`, `sbmDegreeVec`, `sbmDegreeDiag`, `sbmMeanDegree`,
     `normalizedBlockMatrix`, `plantedPartitionB`, `sbmEdgeProb` (`eq:confusion_mat_def`,
     `eq:planted_B`).

## Main declarations

- `Papers.arxiv_2508_17822.kroneckerDelta`, `edgeHomophily`, `nodeHomophily`,
  `weightedHomophily`, `higherOrderHomophily`, `higherOrderSelfConn`, `higherOrderTotalConn`,
  `classBottleneckScore`, `selfBottleneckScore`, `totalBottleneckScore`.
- `Papers.arxiv_2508_17822.MPNNModel`, `mpnnStep`, `mpnnEval`, `nodewiseMap`, `sgcEval`,
  `reluVec`, `reluGcnStep`, `reluGcnMPNN`, `nodeMapPartial`, `nodeBlockJacobian`,
  `signalSensitivity`, `noiseSensitivity`, `globalSensitivity`, `avgSignalSensitivity`,
  `avgNoiseSensitivity`, `avgGlobalSensitivity`.
- `Papers.arxiv_2508_17822.FeatureModel`, `FeatureModel.featureMat`, `linearizedNodeMap`,
  `signalNoiseRatio`.
- `Papers.arxiv_2508_17822.confusionMatrix`, `sbmDegreeVec`, `sbmDegreeDiag`, `sbmPiMat`,
  `sbmPiInvMat`, `sbmMeanDegree`, `normalizedBlockMatrix`, `plantedPartitionB`, `sbmEdgeProb`.

## Source correspondence

`main.tex` (`Problem setup`, `Results`, `Methods`):
- `eq:edge_node_homophily`: `edgeHomophily`, `nodeHomophily`.
- `eq:def_weighted_homophily`, `eq:p_order_connectivity`: `weightedHomophily`,
  `higherOrderHomophily`, `higherOrderSelfConn`, `higherOrderTotalConn`.
- `eq:p_order_local_homophily`: `classBottleneckScore`, `selfBottleneckScore`,
  `totalBottleneckScore`.
- `eq:mpnn`, `eq:sgc`: `MPNNModel`, `mpnnEval`, `sgcEval`, `reluGcnMPNN`.
- `eq:featuredecomp`, `eq:total_covariance`, `eq:snr_def`: `FeatureModel`, `signalNoiseRatio`.
- `eq:signal_sensitivity`, `eq:noise_and_global_sensitivity`: `signalSensitivity`,
  `noiseSensitivity`, `globalSensitivity`.
- `eq:confusion_mat_def`, `eq:planted_B`: `confusionMatrix`, `plantedPartitionB`,
  `normalizedBlockMatrix`.

## Formalization notes

None in definitions; see `README.md` (`## Formalization Notes`) for statement notes.
-/

public section

open Filter MeasureTheory Matrix ProbabilityTheory SimpleGraph
open scoped BigOperators NNReal unitInterval

namespace Papers.arxiv_2508_17822

/-! ### 1. Homophily, Connectivity, and Bottlenecking Scores -/

/-- Kronecker delta indicator returning `1 : ℝ` when `a = b` and `0` otherwise. -/
def kroneckerDelta {α : Type*} [DecidableEq α] (a b : α) : ℝ :=
  if a = b then 1 else 0

theorem kroneckerDelta_def {α : Type*} [DecidableEq α] (a b : α) :
    kroneckerDelta a b = if a = b then 1 else 0 := by
  unfold kroneckerDelta
  rfl

@[simp]
theorem kroneckerDelta_apply_eq {α : Type*} [DecidableEq α] (a : α) :
    kroneckerDelta a a = 1 := by
  simp [kroneckerDelta_def]

@[simp]
theorem kroneckerDelta_apply_ne {α : Type*} [DecidableEq α] {a b : α} (h : a ≠ b) :
    kroneckerDelta a b = 0 := by
  simp [kroneckerDelta_def, h]

theorem kroneckerDelta_comm {α : Type*} [DecidableEq α] (a b : α) :
    kroneckerDelta a b = kroneckerDelta b a := by
  simp only [kroneckerDelta_def, eq_comm]

theorem kroneckerDelta_nonneg {α : Type*} [DecidableEq α] (a b : α) :
    0 ≤ kroneckerDelta a b := by
  rw [kroneckerDelta_def]
  split_ifs <;> norm_num

/-- Edge homophily of a finite simple graph `G` with node labels `y`, normalized by the ordered
adjacent-pair count `∑ i, G.degree i`. Returns `0` when `G` has no edges. -/
noncomputable def edgeHomophily {V κ : Type*} [Fintype V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (y : V → κ) : ℝ :=
  (∑ i : V, (G.degree i : ℝ))⁻¹ *
    ∑ i : V, ∑ j : V, if G.Adj i j then kroneckerDelta (y i) (y j) else 0

theorem edgeHomophily_def {V κ : Type*} [Fintype V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (y : V → κ) :
    edgeHomophily G y =
      (∑ i : V, (G.degree i : ℝ))⁻¹ *
        ∑ i : V, ∑ j : V, if G.Adj i j then kroneckerDelta (y i) (y j) else 0 := by
  unfold edgeHomophily
  rfl

/-- Node homophily of a finite simple graph `G` with node labels `y`, averaging per-node same-class
neighbor fractions (with `0 / 0 = 0` at isolated vertices). -/
noncomputable def nodeHomophily {V κ : Type*} [Fintype V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (y : V → κ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ *
    ∑ i : V, (G.degree i : ℝ)⁻¹ * ∑ j : V, if G.Adj i j then kroneckerDelta (y i) (y j) else 0

theorem nodeHomophily_def {V κ : Type*} [Fintype V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (y : V → κ) :
    nodeHomophily G y =
      (Fintype.card V : ℝ)⁻¹ *
        ∑ i : V, (G.degree i : ℝ)⁻¹ *
          ∑ j : V, if G.Adj i j then kroneckerDelta (y i) (y j) else 0 := by
  unfold nodeHomophily
  rfl

/-- Weighted homophily `h(S) := (1 / |V|) ∑_{i, j} S_{ij} δ_{y_i, y_j}` for a shift matrix
`S : Matrix V V ℝ`. -/
noncomputable def weightedHomophily {V κ : Type*} [Fintype V] [DecidableEq κ]
    (S : Matrix V V ℝ) (y : V → κ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ j : V, S i j * kroneckerDelta (y i) (y j)

theorem weightedHomophily_def {V κ : Type*} [Fintype V] [DecidableEq κ]
    (S : Matrix V V ℝ) (y : V → κ) :
    weightedHomophily S y =
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ j : V, S i j * kroneckerDelta (y i) (y j) := by
  unfold weightedHomophily
  rfl

/-- Node homophily agrees with weighted homophily applied to the random-walk normalized adjacency
matrix `G.normWalkMatrix`. -/
theorem nodeHomophily_eq_weightedHomophily {V κ : Type*} [Fintype V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (y : V → κ) :
    nodeHomophily G y = weightedHomophily G.normWalkMatrix y := by
  rw [nodeHomophily_def, weightedHomophily_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [SimpleGraph.normWalkMatrix_apply]
  split_ifs <;> ring

/-- Higher-order (`r`-order) homophily `h(Ahat ^ r)` for a graph shift operator `Ahat`. -/
noncomputable def higherOrderHomophily {V κ : Type*} [Fintype V] [DecidableEq V] [DecidableEq κ]
    (Ahat : Matrix V V ℝ) (r : ℕ) (y : V → κ) : ℝ :=
  weightedHomophily (Ahat ^ r) y

theorem higherOrderHomophily_def {V κ : Type*} [Fintype V] [DecidableEq V] [DecidableEq κ]
    (Ahat : Matrix V V ℝ) (r : ℕ) (y : V → κ) :
    higherOrderHomophily Ahat r y = weightedHomophily (Ahat ^ r) y := by
  unfold higherOrderHomophily
  rfl

/-- Matrix self-connectivity `η(S) := (1 / |V|) ∑_i S_{ii}`. -/
noncomputable def selfConnectivity {V : Type*} [Fintype V] (S : Matrix V V ℝ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, S i i

theorem selfConnectivity_def {V : Type*} [Fintype V] (S : Matrix V V ℝ) :
    selfConnectivity S = (Fintype.card V : ℝ)⁻¹ * ∑ i : V, S i i := by
  unfold selfConnectivity
  rfl

/-- Higher-order self-connectivity `η(Ahat ^ r) := (1 / |V|) ∑_i (Ahat ^ r)_{ii}`. -/
noncomputable def higherOrderSelfConn {V : Type*} [Fintype V] [DecidableEq V]
    (Ahat : Matrix V V ℝ) (r : ℕ) : ℝ :=
  selfConnectivity (Ahat ^ r)

theorem higherOrderSelfConn_def {V : Type*} [Fintype V] [DecidableEq V]
    (Ahat : Matrix V V ℝ) (r : ℕ) :
    higherOrderSelfConn Ahat r = selfConnectivity (Ahat ^ r) := by
  unfold higherOrderSelfConn
  rfl

/-- Matrix total connectivity `τ(S) := (1 / |V|) ∑_{i, j} S_{ij}`. -/
noncomputable def totalConnectivity {V : Type*} [Fintype V] (S : Matrix V V ℝ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ j : V, S i j

theorem totalConnectivity_def {V : Type*} [Fintype V] (S : Matrix V V ℝ) :
    totalConnectivity S = (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ j : V, S i j := by
  unfold totalConnectivity
  rfl

/-- Higher-order total connectivity `τ(Ahat ^ r) := (1 / |V|) ∑_{i, j} (Ahat ^ r)_{ij}`. -/
noncomputable def higherOrderTotalConn {V : Type*} [Fintype V] [DecidableEq V]
    (Ahat : Matrix V V ℝ) (r : ℕ) : ℝ :=
  totalConnectivity (Ahat ^ r)

theorem higherOrderTotalConn_def {V : Type*} [Fintype V] [DecidableEq V]
    (Ahat : Matrix V V ℝ) (r : ℕ) :
    higherOrderTotalConn Ahat r = totalConnectivity (Ahat ^ r) := by
  unfold higherOrderTotalConn
  rfl

/-- Local class-bottlenecking score `h_i^{r,s}(Ahat) := ∑_{j, k} (Ahat^r)_{ij} (Ahat^s)_{ik}
δ_{y_j, y_k}`. -/
noncomputable def classBottleneckScore {V κ : Type*} [Fintype V] [DecidableEq V] [DecidableEq κ]
    (Ahat : Matrix V V ℝ) (r s : ℕ) (y : V → κ) (i : V) : ℝ :=
  ∑ j : V, ∑ k : V, (Ahat ^ r) i j * (Ahat ^ s) i k * kroneckerDelta (y j) (y k)

theorem classBottleneckScore_def {V κ : Type*} [Fintype V] [DecidableEq V] [DecidableEq κ]
    (Ahat : Matrix V V ℝ) (r s : ℕ) (y : V → κ) (i : V) :
    classBottleneckScore Ahat r s y i =
      ∑ j : V, ∑ k : V, (Ahat ^ r) i j * (Ahat ^ s) i k * kroneckerDelta (y j) (y k) := by
  unfold classBottleneckScore
  rfl

/-- Local self-bottlenecking score `η_i^{r,s}(Ahat) := ∑_j (Ahat^r)_{ij} (Ahat^s)_{ij}`. -/
noncomputable def selfBottleneckScore {V : Type*} [Fintype V] [DecidableEq V]
    (Ahat : Matrix V V ℝ) (r s : ℕ) (i : V) : ℝ :=
  ∑ j : V, (Ahat ^ r) i j * (Ahat ^ s) i j

theorem selfBottleneckScore_def {V : Type*} [Fintype V] [DecidableEq V]
    (Ahat : Matrix V V ℝ) (r s : ℕ) (i : V) :
    selfBottleneckScore Ahat r s i = ∑ j : V, (Ahat ^ r) i j * (Ahat ^ s) i j := by
  unfold selfBottleneckScore
  rfl

/-- Local total-bottlenecking score `τ_i^{r,s}(Ahat) := ∑_{j, k} (Ahat^r)_{ij} (Ahat^s)_{ik}`. -/
noncomputable def totalBottleneckScore {V : Type*} [Fintype V] [DecidableEq V]
    (Ahat : Matrix V V ℝ) (r s : ℕ) (i : V) : ℝ :=
  ∑ j : V, ∑ k : V, (Ahat ^ r) i j * (Ahat ^ s) i k

theorem totalBottleneckScore_def {V : Type*} [Fintype V] [DecidableEq V]
    (Ahat : Matrix V V ℝ) (r s : ℕ) (i : V) :
    totalBottleneckScore Ahat r s i =
      ∑ j : V, ∑ k : V, (Ahat ^ r) i j * (Ahat ^ s) i k := by
  unfold totalBottleneckScore
  rfl

/-! ### 2. Message Passing Neural Networks, SGC, and Sensitivities -/

/-- Message passing neural network layers on a finite vertex type `V` with arbitrary per-layer
feature widths `dims r` (`EuclideanSpace ℝ (Fin (dims r))`) and message widths `msgDims r`
(`EuclideanSpace ℝ (Fin (msgDims r))`), using 1-based layer update/message functions
`updateFun (r + 1)` and `msgFun (r + 1)` for `r = 0, ..., L - 1`. -/
structure MPNNModel (V : Type*) (dims msgDims : ℕ → ℕ) where
  /-- Graph shift operator `Ahat : Matrix V V ℝ`. -/
  shift : Matrix V V ℝ
  /-- Layer update transformation `U_r(h_i^{(r-1)}, m_i^{(r)})`. -/
  updateFun :
    ∀ r : ℕ, EuclideanSpace ℝ (Fin (dims (r - 1))) → EuclideanSpace ℝ (Fin (msgDims r)) →
      EuclideanSpace ℝ (Fin (dims r))
  /-- Layer message transformation `M_r(h_i^{(r-1)}, h_j^{(r-1)})`. -/
  msgFun :
    ∀ r : ℕ, EuclideanSpace ℝ (Fin (dims (r - 1))) → EuclideanSpace ℝ (Fin (dims (r - 1))) →
      EuclideanSpace ℝ (Fin (msgDims r))

/-- One layer of message passing: `H_i^{(r+1)} = U_{r+1}(H_i^{(r)}, ∑_j Ahat_{ij}
M_{r+1}(H_i^{(r)}, H_j^{(r)}))`. -/
def mpnnStep {V : Type*} [Fintype V] {dims msgDims : ℕ → ℕ}
    (M : MPNNModel V dims msgDims) (r : ℕ)
    (H : V → EuclideanSpace ℝ (Fin (dims r))) : V → EuclideanSpace ℝ (Fin (dims (r + 1))) :=
  fun i ↦ M.updateFun (r + 1) (H i) (∑ j : V, M.shift i j • M.msgFun (r + 1) (H i) (H j))

@[simp]
theorem mpnnStep_apply {V : Type*} [Fintype V] {dims msgDims : ℕ → ℕ}
    (M : MPNNModel V dims msgDims) (r : ℕ)
    (H : V → EuclideanSpace ℝ (Fin (dims r))) (i : V) :
    mpnnStep M r H i =
      M.updateFun (r + 1) (H i)
        (∑ j : V, M.shift i j • M.msgFun (r + 1) (H i) (H j)) := by
  unfold mpnnStep
  exact (rfl :
    M.updateFun (r + 1) (H i) (∑ j : V, M.shift i j • M.msgFun (r + 1) (H i) (H j)) = _)

/-- Forward evaluation `H^{(ℓ)}` of an MPNN `M` on input node features
`X : V → EuclideanSpace ℝ (Fin (dims 0))`. -/
def mpnnEval {V : Type*} [Fintype V] {dims msgDims : ℕ → ℕ}
    (M : MPNNModel V dims msgDims) (ℓ : ℕ)
    (X : V → EuclideanSpace ℝ (Fin (dims 0))) : V → EuclideanSpace ℝ (Fin (dims ℓ)) :=
  @Nat.rec (fun k ↦ V → EuclideanSpace ℝ (Fin (dims k))) X (fun r acc ↦ mpnnStep M r acc) ℓ

@[simp]
theorem mpnnEval_zero {V : Type*} [Fintype V] {dims msgDims : ℕ → ℕ}
    (M : MPNNModel V dims msgDims) (X : V → EuclideanSpace ℝ (Fin (dims 0))) :
    mpnnEval M 0 X = X := by
  unfold mpnnEval
  exact (rfl : @Nat.rec (fun k ↦ V → EuclideanSpace ℝ (Fin (dims k)))
    X (fun r acc ↦ mpnnStep M r acc) 0 = X)

@[simp]
theorem mpnnEval_succ {V : Type*} [Fintype V] {dims msgDims : ℕ → ℕ}
    (M : MPNNModel V dims msgDims) (ℓ : ℕ) (X : V → EuclideanSpace ℝ (Fin (dims 0))) :
    mpnnEval M (ℓ + 1) X = mpnnStep M ℓ (mpnnEval M ℓ X) := by
  unfold mpnnEval
  exact (rfl : mpnnStep M ℓ (mpnnEval M ℓ X) = _)

/-- Non-relational feedforward neural network (FNN) evaluation applying a single map `f`
node-by-node independently of graph edges. -/
def nodewiseMap {V : Type*} {dIn dOut : ℕ}
    (f : EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin dOut))
    (X : V → EuclideanSpace ℝ (Fin dIn)) (i : V) : EuclideanSpace ℝ (Fin dOut) :=
  f (X i)

@[simp]
theorem nodewiseMap_apply {V : Type*} {dIn dOut : ℕ}
    (f : EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin dOut))
    (X : V → EuclideanSpace ℝ (Fin dIn)) (i : V) :
    nodewiseMap f X i = f (X i) := by
  unfold nodewiseMap
  rfl

/-- An `ℓ`-layer Simple Graph Convolution (SGC) `H^{(ℓ)} = Ahat^ℓ X W`. -/
noncomputable def sgcEval {V : Type*} [Fintype V] [DecidableEq V] {dIn dOut : ℕ}
    (Ahat : Matrix V V ℝ) (W : Matrix (Fin dIn) (Fin dOut) ℝ) (ℓ : ℕ)
    (X : V → EuclideanSpace ℝ (Fin dIn)) : V → EuclideanSpace ℝ (Fin dOut) :=
  fun i ↦ WithLp.toLp 2 fun p ↦ ∑ j : V, (Ahat ^ ℓ) i j * ∑ q : Fin dIn, X j q * W q p

@[simp]
theorem sgcEval_apply {V : Type*} [Fintype V] [DecidableEq V] {dIn dOut : ℕ}
    (Ahat : Matrix V V ℝ) (W : Matrix (Fin dIn) (Fin dOut) ℝ) (ℓ : ℕ)
    (X : V → EuclideanSpace ℝ (Fin dIn)) (i : V) (p : Fin dOut) :
    sgcEval Ahat W ℓ X i p = ∑ j : V, (Ahat ^ ℓ) i j * ∑ q : Fin dIn, X j q * W q p := by
  unfold sgcEval
  rfl

/-- Coordinatewise ReLU activation on `EuclideanSpace ℝ (Fin d)`. -/
def reluVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ max 0 (v i)

@[simp]
theorem reluVec_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    reluVec v i = max 0 (v i) := by
  unfold reluVec
  rfl

/-- Single-step ReLU GCN layer update `ReLU(Ahat H W + b)` with layer bias vector `b`. -/
def reluGcnStep {V : Type*} [Fintype V] {dIn dOut : ℕ}
    (Ahat : Matrix V V ℝ) (W : Matrix (Fin dIn) (Fin dOut) ℝ) (b : EuclideanSpace ℝ (Fin dOut))
    (H : V → EuclideanSpace ℝ (Fin dIn)) : V → EuclideanSpace ℝ (Fin dOut) :=
  fun i ↦ reluVec (WithLp.toLp 2 fun p ↦
    (∑ j : V, Ahat i j * ∑ q : Fin dIn, H j q * W q p) + b p)

@[simp]
theorem reluGcnStep_apply {V : Type*} [Fintype V] {dIn dOut : ℕ}
    (Ahat : Matrix V V ℝ) (W : Matrix (Fin dIn) (Fin dOut) ℝ) (b : EuclideanSpace ℝ (Fin dOut))
    (H : V → EuclideanSpace ℝ (Fin dIn)) (i : V) (p : Fin dOut) :
    reluGcnStep Ahat W b H i p =
      max 0 ((∑ j : V, Ahat i j * ∑ q : Fin dIn, H j q * W q p) + b p) := by
  unfold reluGcnStep
  simp

/-- ReLU GCN with arbitrary layer widths `dims : ℕ → ℕ`, viewed as an `MPNNModel` with
`U_r(h, m) = ReLU(m W_r + b_r)` and `M_r(h, h') = h'`
(setting `b = 0` recovers the bias-free ReLU GCN). -/
def reluGcnMPNN {V : Type*} {dims : ℕ → ℕ}
    (Ahat : Matrix V V ℝ) (W : ∀ r : ℕ, Matrix (Fin (dims (r - 1))) (Fin (dims r)) ℝ)
    (b : ∀ r : ℕ, EuclideanSpace ℝ (Fin (dims r))) :
    MPNNModel V dims (fun r ↦ dims (r - 1)) where
  shift := Ahat
  updateFun r _ m := reluVec (WithLp.toLp 2 fun p ↦
    (∑ q : Fin (dims (r - 1)), m q * W r q p) + b r p)
  msgFun _ _ h' := h'

@[simp]
theorem reluGcnMPNN_shift {V : Type*} {dims : ℕ → ℕ}
    (Ahat : Matrix V V ℝ) (W : ∀ r : ℕ, Matrix (Fin (dims (r - 1))) (Fin (dims r)) ℝ)
    (b : ∀ r : ℕ, EuclideanSpace ℝ (Fin (dims r))) :
    (reluGcnMPNN Ahat W b).shift = Ahat := by
  unfold reluGcnMPNN
  rfl

@[simp]
theorem reluGcnMPNN_updateFun {V : Type*} {dims : ℕ → ℕ}
    (Ahat : Matrix V V ℝ) (W : ∀ r : ℕ, Matrix (Fin (dims (r - 1))) (Fin (dims r)) ℝ)
    (b : ∀ r : ℕ, EuclideanSpace ℝ (Fin (dims r))) (r : ℕ)
    (h m : EuclideanSpace ℝ (Fin (dims (r - 1)))) :
    (reluGcnMPNN Ahat W b).updateFun r h m =
      reluVec (WithLp.toLp 2 fun p ↦ (∑ q : Fin (dims (r - 1)), m q * W r q p) + b r p) := by
  unfold reluGcnMPNN
  rfl

@[simp]
theorem reluGcnMPNN_msgFun {V : Type*} {dims : ℕ → ℕ}
    (Ahat : Matrix V V ℝ) (W : ∀ r : ℕ, Matrix (Fin (dims (r - 1))) (Fin (dims r)) ℝ)
    (b : ∀ r : ℕ, EuclideanSpace ℝ (Fin (dims r))) (r : ℕ)
    (h h' : EuclideanSpace ℝ (Fin (dims (r - 1)))) :
    (reluGcnMPNN Ahat W b).msgFun r h h' = h' := by
  unfold reluGcnMPNN
  rfl

theorem mpnnStep_reluGcnMPNN {V : Type*} [Fintype V] {dims : ℕ → ℕ}
    (Ahat : Matrix V V ℝ) (W : ∀ r : ℕ, Matrix (Fin (dims (r - 1))) (Fin (dims r)) ℝ)
    (b : ∀ r : ℕ, EuclideanSpace ℝ (Fin (dims r))) (r : ℕ)
    (H : V → EuclideanSpace ℝ (Fin (dims r))) :
    mpnnStep (reluGcnMPNN Ahat W b) r H = reluGcnStep Ahat (W (r + 1)) (b (r + 1)) H := by
  ext i p
  unfold mpnnStep reluGcnMPNN
  simp only [reluVec_apply, reluGcnStep_apply]
  congr 2
  have hsum : (∑ j : V, Ahat i j • H j) =
      WithLp.toLp 2 fun q ↦ ∑ j : V, Ahat i j * H j q := by
    ext q
    rw [show (∑ j : V, Ahat i j • H j) q = EuclideanSpace.proj q (∑ j : V, Ahat i j • H j)
      from rfl, map_sum]
    simp
  rw [hsum]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Partial derivative `∂(H_i p) / ∂(X_j q)` of a node map `H : (V → EuclideanSpace ℝ (Fin dIn))
→ (V → EuclideanSpace ℝ (Fin dOut))` evaluated at `X = 0` via `fderiv`. -/
noncomputable def nodeMapPartial {V : Type*} [DecidableEq V] {dIn dOut : ℕ}
    (H : (V → EuclideanSpace ℝ (Fin dIn)) → (V → EuclideanSpace ℝ (Fin dOut)))
    (i j : V) (p : Fin dOut) (q : Fin dIn) : ℝ :=
  fderiv ℝ (fun X : V → EuclideanSpace ℝ (Fin dIn) ↦ H X i p) 0
    (Pi.single j (EuclideanSpace.single q (1 : ℝ)))

theorem nodeMapPartial_def {V : Type*} [DecidableEq V] {dIn dOut : ℕ}
    (H : (V → EuclideanSpace ℝ (Fin dIn)) → (V → EuclideanSpace ℝ (Fin dOut)))
    (i j : V) (p : Fin dOut) (q : Fin dIn) :
    nodeMapPartial H i j p q =
      fderiv ℝ (fun X : V → EuclideanSpace ℝ (Fin dIn) ↦ H X i p) 0
        (Pi.single j (EuclideanSpace.single q (1 : ℝ))) := by
  unfold nodeMapPartial
  rfl

/-- Node-level Jacobian block `[∇ H_i]_{j} : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ
(Fin dOut)` at `X = 0`. -/
noncomputable def nodeBlockJacobian {V : Type*} [DecidableEq V] {dIn dOut : ℕ}
    (H : (V → EuclideanSpace ℝ (Fin dIn)) → (V → EuclideanSpace ℝ (Fin dOut)))
    (i j : V) : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin dOut) :=
  (fderiv ℝ (fun X : V → EuclideanSpace ℝ (Fin dIn) ↦ H X i) 0).comp
    (ContinuousLinearMap.single ℝ (fun _ : V ↦ EuclideanSpace ℝ (Fin dIn)) j)

theorem nodeBlockJacobian_def {V : Type*} [DecidableEq V] {dIn dOut : ℕ}
    (H : (V → EuclideanSpace ℝ (Fin dIn)) → (V → EuclideanSpace ℝ (Fin dOut)))
    (i j : V) :
    nodeBlockJacobian H i j =
      (fderiv ℝ (fun X : V → EuclideanSpace ℝ (Fin dIn) ↦ H X i) 0).comp
        (ContinuousLinearMap.single ℝ (fun _ : V ↦ EuclideanSpace ℝ (Fin dIn)) j) := by
  unfold nodeBlockJacobian
  rfl

/-- Relating `nodeMapPartial H i j p q` to the block Jacobian `nodeBlockJacobian H i j` when `H · i`
is differentiable at `0`. -/
theorem nodeMapPartial_eq_proj_nodeBlockJacobian {V : Type*} [Finite V] [DecidableEq V]
    {dIn dOut : ℕ}
    {H : (V → EuclideanSpace ℝ (Fin dIn)) → (V → EuclideanSpace ℝ (Fin dOut))}
    {i : V} (hdiff : DifferentiableAt ℝ (fun X ↦ H X i) 0)
    (j : V) (p : Fin dOut) (q : Fin dIn) :
    nodeMapPartial H i j p q =
      nodeBlockJacobian H i j (EuclideanSpace.single q (1 : ℝ)) p := by
  let _ : Fintype V := Fintype.ofFinite V
  let L : EuclideanSpace ℝ (Fin dOut) →L[ℝ] ℝ := EuclideanSpace.proj p
  have hcomp :
      HasFDerivAt (fun X : V → EuclideanSpace ℝ (Fin dIn) ↦ H X i p)
        (L.comp (fderiv ℝ (fun X ↦ H X i) 0)) 0 := by
    simpa [Function.comp_def, L] using L.hasFDerivAt.comp 0 hdiff.hasFDerivAt
  rw [nodeMapPartial_def, hcomp.fderiv, nodeBlockJacobian_def]
  rfl

/-- Induced Euclidean 2-norm bound `|∂(H_i p)/∂(X_j q)| ≤ ‖[∇ H_i]_j‖₂`. -/
theorem abs_nodeMapPartial_le_norm_nodeBlockJacobian {V : Type*} [Finite V] [DecidableEq V]
    {dIn dOut : ℕ}
    {H : (V → EuclideanSpace ℝ (Fin dIn)) → (V → EuclideanSpace ℝ (Fin dOut))}
    {i : V} (hdiff : DifferentiableAt ℝ (fun X ↦ H X i) 0)
    (j : V) (p : Fin dOut) (q : Fin dIn) :
    |nodeMapPartial H i j p q| ≤ ‖nodeBlockJacobian H i j‖ := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [nodeMapPartial_eq_proj_nodeBlockJacobian hdiff j p q]
  have hcoord : |nodeBlockJacobian H i j (EuclideanSpace.single q (1 : ℝ)) p| ≤
      ‖nodeBlockJacobian H i j (EuclideanSpace.single q (1 : ℝ))‖ := by
    simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le (nodeBlockJacobian H i j (EuclideanSpace.single q (1 : ℝ))) p
  have hunit : ‖EuclideanSpace.single q (1 : ℝ)‖ ≤ 1 := by
    simp [PiLp.norm_single]
  exact hcoord.trans ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hunit))

/-- Signal sensitivity `S_{i,p,q,r}` of output feature `(i, p)` with respect to input dimensions
`(q, r)` under class partition `y : V → κ`. -/
noncomputable def signalSensitivity {V κ : Type*} [Fintype V] [DecidableEq V] [DecidableEq κ]
    {dIn dOut : ℕ}
    (H : (V → EuclideanSpace ℝ (Fin dIn)) → (V → EuclideanSpace ℝ (Fin dOut))) (y : V → κ)
    (i : V) (p : Fin dOut) (q r : Fin dIn) : ℝ :=
  ∑ j : V, ∑ k : V,
    nodeMapPartial H i j p q * nodeMapPartial H i k p r * kroneckerDelta (y j) (y k)

theorem signalSensitivity_def {V κ : Type*} [Fintype V] [DecidableEq V] [DecidableEq κ]
    {dIn dOut : ℕ}
    (H : (V → EuclideanSpace ℝ (Fin dIn)) → (V → EuclideanSpace ℝ (Fin dOut))) (y : V → κ)
    (i : V) (p : Fin dOut) (q r : Fin dIn) :
    signalSensitivity H y i p q r =
      ∑ j : V, ∑ k : V,
        nodeMapPartial H i j p q * nodeMapPartial H i k p r * kroneckerDelta (y j) (y k) := by
  unfold signalSensitivity
  rfl

/-- Noise sensitivity `N_{i,p,q,r} := ∑_j ∂H_{ip}/∂X_{jq} ∂H_{ip}/∂X_{jr}`. -/
noncomputable def noiseSensitivity {V : Type*} [Fintype V] [DecidableEq V] {dIn dOut : ℕ}
    (H : (V → EuclideanSpace ℝ (Fin dIn)) → (V → EuclideanSpace ℝ (Fin dOut)))
    (i : V) (p : Fin dOut) (q r : Fin dIn) : ℝ :=
  ∑ j : V, nodeMapPartial H i j p q * nodeMapPartial H i j p r

theorem noiseSensitivity_def {V : Type*} [Fintype V] [DecidableEq V] {dIn dOut : ℕ}
    (H : (V → EuclideanSpace ℝ (Fin dIn)) → (V → EuclideanSpace ℝ (Fin dOut)))
    (i : V) (p : Fin dOut) (q r : Fin dIn) :
    noiseSensitivity H i p q r =
      ∑ j : V, nodeMapPartial H i j p q * nodeMapPartial H i j p r := by
  unfold noiseSensitivity
  rfl

/-- Global sensitivity `T_{i,p,q,r} := ∑_{j,k} ∂H_{ip}/∂X_{jq} ∂H_{ip}/∂X_{kr}`. -/
noncomputable def globalSensitivity {V : Type*} [Fintype V] [DecidableEq V] {dIn dOut : ℕ}
    (H : (V → EuclideanSpace ℝ (Fin dIn)) → (V → EuclideanSpace ℝ (Fin dOut)))
    (i : V) (p : Fin dOut) (q r : Fin dIn) : ℝ :=
  ∑ j : V, ∑ k : V, nodeMapPartial H i j p q * nodeMapPartial H i k p r

theorem globalSensitivity_def {V : Type*} [Fintype V] [DecidableEq V] {dIn dOut : ℕ}
    (H : (V → EuclideanSpace ℝ (Fin dIn)) → (V → EuclideanSpace ℝ (Fin dOut)))
    (i : V) (p : Fin dOut) (q r : Fin dIn) :
    globalSensitivity H i p q r =
      ∑ j : V, ∑ k : V, nodeMapPartial H i j p q * nodeMapPartial H i k p r := by
  unfold globalSensitivity
  rfl

/-- Node-averaged signal sensitivity `S̄_{p,q,r} = |V|⁻¹ ∑_i S_{i,p,q,r}`. -/
noncomputable def avgSignalSensitivity {V κ : Type*} [Fintype V] [DecidableEq V] [DecidableEq κ]
    {dIn dOut : ℕ}
    (H : (V → EuclideanSpace ℝ (Fin dIn)) → (V → EuclideanSpace ℝ (Fin dOut))) (y : V → κ)
    (p : Fin dOut) (q r : Fin dIn) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, signalSensitivity H y i p q r

/-- Node-averaged noise sensitivity `N̄_{p,q,r} = |V|⁻¹ ∑_i N_{i,p,q,r}`. -/
noncomputable def avgNoiseSensitivity {V : Type*} [Fintype V] [DecidableEq V] {dIn dOut : ℕ}
    (H : (V → EuclideanSpace ℝ (Fin dIn)) → (V → EuclideanSpace ℝ (Fin dOut)))
    (p : Fin dOut) (q r : Fin dIn) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, noiseSensitivity H i p q r

/-- Node-averaged global sensitivity `T̄_{p,q,r} = |V|⁻¹ ∑_i T_{i,p,q,r}`. -/
noncomputable def avgGlobalSensitivity {V : Type*} [Fintype V] [DecidableEq V] {dIn dOut : ℕ}
    (H : (V → EuclideanSpace ℝ (Fin dIn)) → (V → EuclideanSpace ℝ (Fin dOut)))
    (p : Fin dOut) (q r : Fin dIn) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, globalSensitivity H i p q r

theorem avgSignalSensitivity_def {V κ : Type*} [Fintype V] [DecidableEq V] [DecidableEq κ]
    {dIn dOut : ℕ}
    (H : (V → EuclideanSpace ℝ (Fin dIn)) → (V → EuclideanSpace ℝ (Fin dOut))) (y : V → κ)
    (p : Fin dOut) (q r : Fin dIn) :
    avgSignalSensitivity H y p q r =
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V, signalSensitivity H y i p q r := by
  unfold avgSignalSensitivity
  rfl

theorem avgNoiseSensitivity_def {V : Type*} [Fintype V] [DecidableEq V] {dIn dOut : ℕ}
    (H : (V → EuclideanSpace ℝ (Fin dIn)) → (V → EuclideanSpace ℝ (Fin dOut)))
    (p : Fin dOut) (q r : Fin dIn) :
    avgNoiseSensitivity H p q r =
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V, noiseSensitivity H i p q r := by
  unfold avgNoiseSensitivity
  rfl

theorem avgGlobalSensitivity_def {V : Type*} [Fintype V] [DecidableEq V] {dIn dOut : ℕ}
    (H : (V → EuclideanSpace ℝ (Fin dIn)) → (V → EuclideanSpace ℝ (Fin dOut)))
    (p : Fin dOut) (q r : Fin dIn) :
    avgGlobalSensitivity H p q r =
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V, globalSensitivity H i p q r := by
  unfold avgGlobalSensitivity
  rfl

/-! ### 3. Feature Decomposition, Covariances, and Signal-to-Noise Ratio -/

/-- Feature decomposition `X_j = μ_{y_j} + γ + ε_j` on a probability space `(Ω, P)` with
independent signal and noise sub-σ-algebras `mSignal, mNoise ≤ mΩ`, class signal covariance `Σ`,
global shift covariance `Φ`, and node noise covariance `Ψ`. Conditional expectation and variance
identities given `mSignal` are derived directly from `indep_signal_noise`. -/
structure FeatureModel {Ω : Type*} (mΩ : MeasurableSpace Ω) (P : Measure Ω)
    (V κ : Type*) (dIn : ℕ) where
  /-- Sub-σ-algebra generated by the class signal vectors `{μ_c}`. -/
  mSignal : MeasurableSpace Ω
  /-- `mSignal` is a sub-σ-algebra of `mΩ`. -/
  mSignal_le : mSignal ≤ mΩ
  /-- Sub-σ-algebra generated by the global shift `γ` and node noises `{ε_j}`. -/
  mNoise : MeasurableSpace Ω
  /-- `mNoise` is a sub-σ-algebra of `mΩ`. -/
  mNoise_le : mNoise ≤ mΩ
  /-- Independence between class signals and noise/global-shift components. -/
  indep_signal_noise : Indep mSignal mNoise P
  /-- Class signal vectors `μ_c(ω) : EuclideanSpace ℝ (Fin dIn)`. -/
  mu : κ → Ω → EuclideanSpace ℝ (Fin dIn)
  /-- Global shift vector `γ(ω) : EuclideanSpace ℝ (Fin dIn)`. -/
  gamma : Ω → EuclideanSpace ℝ (Fin dIn)
  /-- Node-level noise vectors `ε_j(ω) : EuclideanSpace ℝ (Fin dIn)`. -/
  eps : V → Ω → EuclideanSpace ℝ (Fin dIn)
  /-- Class signal covariance matrix `Σ`. -/
  sigmaCov : Matrix (Fin dIn) (Fin dIn) ℝ
  /-- Global shift covariance matrix `Φ`. -/
  phiCov : Matrix (Fin dIn) (Fin dIn) ℝ
  /-- Node-level noise covariance matrix `Ψ`. -/
  psiCov : Matrix (Fin dIn) (Fin dIn) ℝ
  /-- Every `μ c · q` is `mSignal`-measurable and `L²(P)`. -/
  mu_measurable : ∀ c q, Measurable[mSignal] (fun ω ↦ mu c ω q)
  mu_memLp : ∀ c q, MemLp (fun ω ↦ mu c ω q) 2 P
  /-- `γ · q` and `ε j · q` are `mNoise`-measurable and `L²(P)`. -/
  gamma_measurable : ∀ q, Measurable[mNoise] (fun ω ↦ gamma ω q)
  gamma_memLp : ∀ q, MemLp (fun ω ↦ gamma ω q) 2 P
  eps_measurable : ∀ j q, Measurable[mNoise] (fun ω ↦ eps j ω q)
  eps_memLp : ∀ j q, MemLp (fun ω ↦ eps j ω q) 2 P
  /-- Zero-mean assumptions for global shift and node noise. -/
  gamma_mean_zero : ∀ q, ∫ ω, gamma ω q ∂P = 0
  eps_mean_zero : ∀ j q, ∫ ω, eps j ω q ∂P = 0
  /-- Within-class and between-class signal covariances. -/
  cov_mu_eq : ∀ c q r,
    cov[fun ω ↦ mu c ω q, fun ω ↦ mu c ω r; P] = sigmaCov q r
  cov_mu_ne : ∀ {c₁ c₂}, c₁ ≠ c₂ → ∀ q r,
    cov[fun ω ↦ mu c₁ ω q, fun ω ↦ mu c₂ ω r; P] = 0
  /-- Global shift and node-noise covariances. -/
  cov_gamma : ∀ q r, cov[fun ω ↦ gamma ω q, fun ω ↦ gamma ω r; P] = phiCov q r
  cov_eps_eq : ∀ j q r,
    cov[fun ω ↦ eps j ω q, fun ω ↦ eps j ω r; P] = psiCov q r
  cov_eps_ne : ∀ {j k}, j ≠ k → ∀ q r,
    cov[fun ω ↦ eps j ω q, fun ω ↦ eps k ω r; P] = 0
  /-- Uncorrelatedness of global shift `γ` and node-level noise `ε_j`. -/
  cov_gamma_eps : ∀ j q r, cov[fun ω ↦ gamma ω q, fun ω ↦ eps j ω r; P] = 0

/-- Feature matrix `X_j(ω) = μ_{y_j}(ω) + γ(ω) + ε_j(ω)` generated by a `FeatureModel`. -/
def FeatureModel.featureMat {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {V κ : Type*} {dIn : ℕ} (F : FeatureModel mΩ P V κ dIn) (y : V → κ) (ω : Ω) :
    V → EuclideanSpace ℝ (Fin dIn) :=
  fun j ↦ F.mu (y j) ω + F.gamma ω + F.eps j ω

@[simp]
theorem FeatureModel.featureMat_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {V κ : Type*} {dIn : ℕ} (F : FeatureModel mΩ P V κ dIn) (y : V → κ) (ω : Ω)
    (j : V) (q : Fin dIn) :
    F.featureMat y ω j q = F.mu (y j) ω q + F.gamma ω q + F.eps j ω q := by
  unfold FeatureModel.featureMat
  exact (rfl : (F.mu (y j) ω + F.gamma ω + F.eps j ω) q = _)

/-- Conditional expectation of `γ · q` given `mSignal` vanishes almost surely. -/
theorem FeatureModel.gamma_condExp_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {V κ : Type*} {dIn : ℕ} (F : FeatureModel mΩ P V κ dIn)
    (q : Fin dIn) :
    P[fun ω ↦ F.gamma ω q | F.mSignal] =ᵐ[P] 0 := by
  have h := condExp_indep_eq F.mNoise_le F.mSignal_le (F.gamma_measurable q).stronglyMeasurable
    F.indep_signal_noise.symm
  filter_upwards [h] with ω hω
  rw [hω, F.gamma_mean_zero q]
  rfl

/-- Conditional expectation of `ε_j · q` given `mSignal` vanishes almost surely. -/
theorem FeatureModel.eps_condExp_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {V κ : Type*} {dIn : ℕ} (F : FeatureModel mΩ P V κ dIn)
    (j : V) (q : Fin dIn) :
    P[fun ω ↦ F.eps j ω q | F.mSignal] =ᵐ[P] 0 := by
  have h := condExp_indep_eq F.mNoise_le F.mSignal_le (F.eps_measurable j q).stronglyMeasurable
    F.indep_signal_noise.symm
  filter_upwards [h] with ω hω
  rw [hω, F.eps_mean_zero j q]
  rfl

/-- By the law of total variance and independence between `mSignal` and `mNoise`, the expected
conditional variance of any linear combination of `γ + ε_j` equals its unconditional variance. -/
theorem FeatureModel.integral_condVar_linear_noise {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {V κ : Type*} [Fintype V] {dIn : ℕ}
    (F : FeatureModel mΩ P V κ dIn) (w : V → Fin dIn → ℝ) :
    (∫ ω, (Var[fun ω ↦ ∑ j : V, ∑ q : Fin dIn, w j q * (F.gamma ω q + F.eps j ω q);
        P | F.mSignal]) ω ∂P) =
      Var[fun ω ↦ ∑ j : V, ∑ q : Fin dIn, w j q * (F.gamma ω q + F.eps j ω q); P] := by
  let Z : Ω → ℝ := fun ω ↦ ∑ j : V, ∑ q : Fin dIn, w j q * (F.gamma ω q + F.eps j ω q)
  have hmeas : Measurable[F.mNoise] Z := by
    refine Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun q _ ↦ ?_
    exact ((F.gamma_measurable q).add (F.eps_measurable j q)).const_mul _
  have hmem : MemLp Z 2 P := by
    refine memLp_finsetSum _ fun j _ ↦ memLp_finsetSum _ fun q _ ↦ ?_
    exact ((F.gamma_memLp q).add (F.eps_memLp j q)).const_mul _
  have hmean : ∫ ω, Z ω ∂P = 0 := by
    have hq_int : ∀ j q, Integrable (fun ω ↦ w j q * (F.gamma ω q + F.eps j ω q)) P := fun j q ↦
      (((F.gamma_memLp q).integrable one_le_two).add
        ((F.eps_memLp j q).integrable one_le_two)).const_mul _
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun q _ ↦ hq_int j q]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_finsetSum _ fun q _ ↦ hq_int j q]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [integral_const_mul, integral_add ((F.gamma_memLp q).integrable one_le_two)
      ((F.eps_memLp j q).integrable one_le_two), F.gamma_mean_zero q, F.eps_mean_zero j q,
      add_zero, mul_zero]
  have hce : P[Z | F.mSignal] =ᵐ[P] 0 := by
    have h := condExp_indep_eq F.mNoise_le F.mSignal_le hmeas.stronglyMeasurable
      F.indep_signal_noise.symm
    filter_upwards [h] with ω hω
    rw [hω, hmean]
    rfl
  have hvar0 : Var[P[Z | F.mSignal]; P] = 0 := by
    rw [variance_congr hce, variance_zero]
  have htot := integral_condVar_add_variance_condExp F.mSignal_le hmem
  rw [hvar0, add_zero] at htot
  exact htot

/-- First-order Taylor linearization of a differentiable node map `H` around `X = 0`. -/
noncomputable def linearizedNodeMap {V : Type*} [Fintype V] [DecidableEq V] {dIn dOut : ℕ}
    (H : (V → EuclideanSpace ℝ (Fin dIn)) → (V → EuclideanSpace ℝ (Fin dOut))) :
    (V → EuclideanSpace ℝ (Fin dIn)) → (V → EuclideanSpace ℝ (Fin dOut)) :=
  fun X i ↦ WithLp.toLp 2 fun p ↦
    H 0 i p + ∑ j : V, ∑ q : Fin dIn, nodeMapPartial H i j p q * X j q

@[simp]
theorem linearizedNodeMap_apply {V : Type*} [Fintype V] [DecidableEq V] {dIn dOut : ℕ}
    (H : (V → EuclideanSpace ℝ (Fin dIn)) → (V → EuclideanSpace ℝ (Fin dOut)))
    (X : V → EuclideanSpace ℝ (Fin dIn)) (i : V) (p : Fin dOut) :
    linearizedNodeMap H X i p =
      H 0 i p + ∑ j : V, ∑ q : Fin dIn, nodeMapPartial H i j p q * X j q := by
  unfold linearizedNodeMap
  rfl

/-- Signal-to-noise ratio `SNR(Z) := Var(E[Z | mSignal]) / E[Var(Z | mSignal)]` of a scalar random
variable `Z : Ω → ℝ` conditioned on the class signal σ-algebra `mSignal`. -/
noncomputable def signalNoiseRatio {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (mSignal : MeasurableSpace Ω) (Z : Ω → ℝ) : ℝ :=
  Var[P[Z | mSignal]; P] / ∫ ω, (Var[Z; P | mSignal]) ω ∂P

theorem signalNoiseRatio_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (mSignal : MeasurableSpace Ω) (Z : Ω → ℝ) :
    signalNoiseRatio P mSignal Z =
      Var[P[Z | mSignal]; P] / ∫ ω, (Var[Z; P | mSignal]) ω ∂P := by
  unfold signalNoiseRatio
  rfl

/-! ### 4. Stochastic Block Models and Confusion Matrices -/

/-- Confusion matrix `C_{uv} := (1 / |V|) ∑_i δ_{yHat_i, u} δ_{y_i, v}` relating generating or
predicted labels `yHat` (row `u`) to true labels `y` (column `v`). -/
noncomputable def confusionMatrix {V κ : Type*} [Fintype V] [DecidableEq κ]
    (y yHat : V → κ) : Matrix κ κ ℝ :=
  Matrix.of fun u v ↦
    (Fintype.card V : ℝ)⁻¹ * ∑ i : V, kroneckerDelta (yHat i) u * kroneckerDelta (y i) v

theorem confusionMatrix_apply {V κ : Type*} [Fintype V] [DecidableEq κ]
    (y yHat : V → κ) (u v : κ) :
    confusionMatrix y yHat u v =
      (Fintype.card V : ℝ)⁻¹ *
        ∑ i : V, kroneckerDelta (yHat i) u * kroneckerDelta (y i) v := by
  unfold confusionMatrix
  rfl

/-- Expected class-wise degree vector `d = B *ᵥ π`. -/
def sbmDegreeVec {κ : Type*} [Fintype κ] (B : Matrix κ κ ℝ) (π : κ → ℝ) : κ → ℝ :=
  B *ᵥ π

theorem sbmDegreeVec_apply {κ : Type*} [Fintype κ] (B : Matrix κ κ ℝ) (π : κ → ℝ) (u : κ) :
    sbmDegreeVec B π u = ∑ v : κ, B u v * π v := by
  unfold sbmDegreeVec
  rfl

/-- Diagonal matrix `D = diag(B π)` of expected class-wise degrees. -/
def sbmDegreeDiag {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (π : κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.diagonal (sbmDegreeVec B π)

theorem sbmDegreeDiag_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (π : κ → ℝ) :
    sbmDegreeDiag B π = Matrix.diagonal (sbmDegreeVec B π) := by
  unfold sbmDegreeDiag
  rfl

@[simp]
theorem sbmDegreeDiag_apply_self {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (π : κ → ℝ) (u : κ) :
    sbmDegreeDiag B π u u = sbmDegreeVec B π u := by
  simp [sbmDegreeDiag_def]

@[simp]
theorem sbmDegreeDiag_apply_of_ne {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (π : κ → ℝ) {u v : κ} (h : u ≠ v) :
    sbmDegreeDiag B π u v = 0 := by
  simp [sbmDegreeDiag_def, h]

/-- Diagonal matrix `Π = diag(π)` of expected class proportions. -/
def sbmPiMat {κ : Type*} [DecidableEq κ] (π : κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.diagonal π

theorem sbmPiMat_def {κ : Type*} [DecidableEq κ] (π : κ → ℝ) :
    sbmPiMat π = Matrix.diagonal π := by
  unfold sbmPiMat
  rfl

@[simp]
theorem sbmPiMat_apply_self {κ : Type*} [DecidableEq κ] (π : κ → ℝ) (u : κ) :
    sbmPiMat π u u = π u := by
  simp [sbmPiMat_def]

@[simp]
theorem sbmPiMat_apply_of_ne {κ : Type*} [DecidableEq κ] (π : κ → ℝ) {u v : κ} (h : u ≠ v) :
    sbmPiMat π u v = 0 := by
  simp [sbmPiMat_def, h]

/-- Diagonal matrix `Π¹/² = diag(√π_u)`. -/
noncomputable def sbmPiSqrtMat {κ : Type*} [DecidableEq κ] (π : κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.diagonal fun u ↦ Real.sqrt (π u)

theorem sbmPiSqrtMat_def {κ : Type*} [DecidableEq κ] (π : κ → ℝ) :
    sbmPiSqrtMat π = Matrix.diagonal fun u ↦ Real.sqrt (π u) := by
  unfold sbmPiSqrtMat
  rfl

@[simp]
theorem sbmPiSqrtMat_apply_self {κ : Type*} [DecidableEq κ] (π : κ → ℝ) (u : κ) :
    sbmPiSqrtMat π u u = Real.sqrt (π u) := by
  simp [sbmPiSqrtMat_def]

@[simp]
theorem sbmPiSqrtMat_apply_of_ne {κ : Type*} [DecidableEq κ] (π : κ → ℝ) {u v : κ} (h : u ≠ v) :
    sbmPiSqrtMat π u v = 0 := by
  simp [sbmPiSqrtMat_def, h]

/-- Diagonal matrix `Π⁻¹/² = diag((√π_u)⁻¹)`. -/
noncomputable def sbmPiInvSqrtMat {κ : Type*} [DecidableEq κ] (π : κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.diagonal fun u ↦ (Real.sqrt (π u))⁻¹

theorem sbmPiInvSqrtMat_def {κ : Type*} [DecidableEq κ] (π : κ → ℝ) :
    sbmPiInvSqrtMat π = Matrix.diagonal fun u ↦ (Real.sqrt (π u))⁻¹ := by
  unfold sbmPiInvSqrtMat
  rfl

@[simp]
theorem sbmPiInvSqrtMat_apply_self {κ : Type*} [DecidableEq κ] (π : κ → ℝ) (u : κ) :
    sbmPiInvSqrtMat π u u = (Real.sqrt (π u))⁻¹ := by
  simp [sbmPiInvSqrtMat_def]

@[simp]
theorem sbmPiInvSqrtMat_apply_of_ne {κ : Type*} [DecidableEq κ] (π : κ → ℝ) {u v : κ}
    (h : u ≠ v) :
    sbmPiInvSqrtMat π u v = 0 := by
  simp [sbmPiInvSqrtMat_def, h]

/-- Diagonal matrix `Π⁻¹ = diag(π_u⁻¹)`. -/
noncomputable def sbmPiInvMat {κ : Type*} [DecidableEq κ] (π : κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.diagonal fun u ↦ (π u)⁻¹

theorem sbmPiInvMat_def {κ : Type*} [DecidableEq κ] (π : κ → ℝ) :
    sbmPiInvMat π = Matrix.diagonal fun u ↦ (π u)⁻¹ := by
  unfold sbmPiInvMat
  rfl

@[simp]
theorem sbmPiInvMat_apply_self {κ : Type*} [DecidableEq κ] (π : κ → ℝ) (u : κ) :
    sbmPiInvMat π u u = (π u)⁻¹ := by
  simp [sbmPiInvMat_def]

@[simp]
theorem sbmPiInvMat_apply_of_ne {κ : Type*} [DecidableEq κ] (π : κ → ℝ) {u v : κ} (h : u ≠ v) :
    sbmPiInvMat π u v = 0 := by
  simp [sbmPiInvMat_def, h]

/-- Diagonal matrix `D⁻¹/² = diag((√d_u)⁻¹)`. -/
noncomputable def sbmDegInvSqrtMat {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (π : κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.diagonal fun u ↦ (Real.sqrt (sbmDegreeVec B π u))⁻¹

theorem sbmDegInvSqrtMat_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (π : κ → ℝ) :
    sbmDegInvSqrtMat B π = Matrix.diagonal fun u ↦ (Real.sqrt (sbmDegreeVec B π u))⁻¹ := by
  unfold sbmDegInvSqrtMat
  rfl

@[simp]
theorem sbmDegInvSqrtMat_apply_self {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (π : κ → ℝ) (u : κ) :
    sbmDegInvSqrtMat B π u u = (Real.sqrt (sbmDegreeVec B π u))⁻¹ := by
  simp [sbmDegInvSqrtMat_def]

@[simp]
theorem sbmDegInvSqrtMat_apply_of_ne {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (π : κ → ℝ) {u v : κ} (h : u ≠ v) :
    sbmDegInvSqrtMat B π u v = 0 := by
  simp [sbmDegInvSqrtMat_def, h]

/-- Diagonal matrix `D⁻¹ = diag(d_u⁻¹)`. -/
noncomputable def sbmDegInvMat {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (π : κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.diagonal fun u ↦ (sbmDegreeVec B π u)⁻¹

theorem sbmDegInvMat_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (π : κ → ℝ) :
    sbmDegInvMat B π = Matrix.diagonal fun u ↦ (sbmDegreeVec B π u)⁻¹ := by
  unfold sbmDegInvMat
  rfl

@[simp]
theorem sbmDegInvMat_apply_self {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (π : κ → ℝ) (u : κ) :
    sbmDegInvMat B π u u = (sbmDegreeVec B π u)⁻¹ := by
  simp [sbmDegInvMat_def]

@[simp]
theorem sbmDegInvMat_apply_of_ne {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (π : κ → ℝ) {u v : κ} (h : u ≠ v) :
    sbmDegInvMat B π u v = 0 := by
  simp [sbmDegInvMat_def, h]

/-- Overall mean degree `⟨d⟩ = ∑_u π_u (B π)_u = Tr(Π D)`. -/
def sbmMeanDegree {κ : Type*} [Fintype κ] (B : Matrix κ κ ℝ) (π : κ → ℝ) : ℝ :=
  ∑ u : κ, π u * sbmDegreeVec B π u

theorem sbmMeanDegree_def {κ : Type*} [Fintype κ] (B : Matrix κ κ ℝ) (π : κ → ℝ) :
    sbmMeanDegree B π = ∑ u : κ, π u * sbmDegreeVec B π u := by
  unfold sbmMeanDegree
  rfl

/-- Normalized SBM block matrix `Bhat := D⁻¹/² Π¹/² B Π¹/² D⁻¹/²`, entry `(u, v)` given by
`√(π_u / d_u) * B_{uv} * √(π_v / d_v)` (using totalized `0⁻¹ = 0` when `d_u = 0`). -/
noncomputable def normalizedBlockMatrix {κ : Type*} [Fintype κ]
    (B : Matrix κ κ ℝ) (π : κ → ℝ) : Matrix κ κ ℝ :=
  let d := sbmDegreeVec B π
  Matrix.of fun u v ↦
    (Real.sqrt (d u))⁻¹ * Real.sqrt (π u) * B u v * Real.sqrt (π v) * (Real.sqrt (d v))⁻¹

theorem normalizedBlockMatrix_apply {κ : Type*} [Fintype κ]
    (B : Matrix κ κ ℝ) (π : κ → ℝ) (u v : κ) :
    normalizedBlockMatrix B π u v =
      (Real.sqrt (sbmDegreeVec B π u))⁻¹ * Real.sqrt (π u) * B u v *
        Real.sqrt (π v) * (Real.sqrt (sbmDegreeVec B π v))⁻¹ := by
  unfold normalizedBlockMatrix
  rfl

/-- Matrix-product factorization `normalizedBlockMatrix B π = D⁻¹/² * Π¹/² * B * Π¹/² * D⁻¹/²`. -/
theorem normalizedBlockMatrix_eq_mul {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (π : κ → ℝ) :
    normalizedBlockMatrix B π =
      sbmDegInvSqrtMat B π * sbmPiSqrtMat π * B * sbmPiSqrtMat π * sbmDegInvSqrtMat B π := by
  ext u v
  rw [normalizedBlockMatrix_apply, sbmDegInvSqrtMat_def, sbmPiSqrtMat_def, Matrix.mul_diagonal,
    Matrix.mul_diagonal, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.diagonal_mul]
  ring

/-- Planted-partition SBM block matrix of size `k`, expected mean degree `d`, and edge homophily
`h`: diagonal entries `k d h`, off-diagonal entries `k d (1 - h) / (k - 1)`. -/
noncomputable def plantedPartitionB (k : ℕ) (d h : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun u v ↦
    if u = v then (k : ℝ) * d * h else (k : ℝ) * d * ((1 - h) / ((k : ℝ) - 1))

theorem plantedPartitionB_apply_eq {k : ℕ} (d h : ℝ) (u : Fin k) :
    plantedPartitionB k d h u u = (k : ℝ) * d * h := by
  unfold plantedPartitionB
  simp

theorem plantedPartitionB_apply_ne {k : ℕ} (d h : ℝ) {u v : Fin k} (hne : u ≠ v) :
    plantedPartitionB k d h u v = (k : ℝ) * d * ((1 - h) / ((k : ℝ) - 1)) := by
  unfold plantedPartitionB
  simp [hne]

/-- Induced `Sym2 V → unitInterval` edge-probability function for a sparse SBM on `V` with
generating labels `yHat : V → κ`, symmetric block matrix `B`, and graph size scale `n`. -/
noncomputable def sbmEdgeProb {V κ : Type*} (B : Matrix κ κ ℝ) (hB : B.IsSymm)
    (yHat : V → κ) (n : ℕ) : Sym2 V → unitInterval :=
  Sym2.lift ⟨fun i j ↦ Set.projIcc 0 1 zero_le_one (B (yHat i) (yHat j) / (n : ℝ)),
    fun i j ↦ by simp only [hB.apply (yHat j) (yHat i)]⟩

@[simp]
theorem sbmEdgeProb_apply {V κ : Type*} (B : Matrix κ κ ℝ) (hB : B.IsSymm)
    (yHat : V → κ) (n : ℕ) (i j : V) :
    sbmEdgeProb B hB yHat n s(i, j) =
      Set.projIcc 0 1 zero_le_one (B (yHat i) (yHat j) / (n : ℝ)) := by
  unfold sbmEdgeProb
  rfl

end Papers.arxiv_2508_17822
