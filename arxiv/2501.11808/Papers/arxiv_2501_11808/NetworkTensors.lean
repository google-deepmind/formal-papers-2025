module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian D. Rodríguez-Camargo, Andrés F.
   Urquijo-Rodríguez, Eduardo Mojica-Nava, "Distributed Saddle-Point Dynamics in Multilayer
   Networks", arXiv:2501.11808, https://arxiv.org/abs/2501.11808. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Basis

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Tensor Representation and Diffusion Dynamics on Single-Layer and Multilayer Networks

This module formalizes the covariant/contravariant canonical tensor representation of single-layer
and multilayer networks, their combinatorial Laplacian tensors, strength/multistrength tensor
identities, positive semidefiniteness and kernel/range characterizations on connected undirected
multilayer networks, and continuous-time matrix-exponential diffusion dynamics.

## Main declarations

* `Papers.arxiv_2501_11808.singleAdjacencyTensor`,
  `Papers.arxiv_2501_11808.singleStrengthTensor`,
  `Papers.arxiv_2501_11808.singleDegreeTensor`, `Papers.arxiv_2501_11808.singleLaplacianTensor`,
  `Papers.arxiv_2501_11808.singleDiffusionSol`.
* `Papers.arxiv_2501_11808.NodeLayer`, `Papers.arxiv_2501_11808.Tensor2`,
  `Papers.arxiv_2501_11808.Tensor4`, `Papers.arxiv_2501_11808.MultilayerNetwork`,
  `Papers.arxiv_2501_11808.MultilayerNetwork.IsUndirected`,
  `Papers.arxiv_2501_11808.MultilayerNetwork.IsConnected`.
* `Papers.arxiv_2501_11808.multilayerAdjacencyTensor`,
  `Papers.arxiv_2501_11808.multistrengthTensor`,
  `Papers.arxiv_2501_11808.multidegreeBasisTensor`,
  `Papers.arxiv_2501_11808.multilayerLaplacian`,
  `Papers.arxiv_2501_11808.multilayerDiffusionSol`.
* `Papers.arxiv_2501_11808.quadForm_multilayerLaplacian_eq`,
  `Papers.arxiv_2501_11808.multilayerLaplacian_mulVec_eq_zero_iff`,
  `Papers.arxiv_2501_11808.exists_multilayerLaplacian_mulVec_eq_of_dot_allOnes_eq_zero`.

## Source correspondence

* Source preprint: `arXiv:2501.11808` (`mainMultiplex.tex`).
* Equations `(7)`–`(8)`, `(12)`–`(16)` and Appendix A (`mainMultiplex.tex:574-608`): single-layer
  adjacency, strength, degree, and combinatorial Laplacian tensors (`singleAdjacencyTensor`,
  `singleStrengthTensor_eq_singleDegreeTensor`, `singleLaplacianTensor`,
  `hasDerivAt_singleDiffusionSol`).
* Equations `(9)`–`(11)`, `(17)`–`(20)` and Appendix A.1 (`mainMultiplex.tex:610-642`):
  heterogeneous multilayer networks (`NodeLayer`, `MultilayerNetwork`), rank-4 adjacency and
  multistrength tensors (`multistrengthTensor_eq_multidegreeBasisTensor`), combinatorial Laplacian
  tensor (`multilayerLaplacian`), and covariant diffusion dynamics
  (`hasDerivAt_multilayerDiffusionSol`).

## Formalization Notes

* Because `singleLaplacianTensor` and `multilayerLaplacian` have zero column sums, the paper's
  contravariant tensor contractions $L^\alpha_\beta x_\alpha$ and
  $\mathcal{L}^{\alpha\tilde{\mu}}_{\beta\tilde{\nu}} X_{\alpha\tilde{\mu}}$ in Eqs. `(13)`, `(15)`,
  `(19)`, `(20)` correspond to `(singleLaplacianTensor w)ᵀ *ᵥ x` and
  `(multilayerLaplacian net)ᵀ *ᵥ X`, preserving constant equilibria for arbitrary (possibly
  asymmetric) weights; on symmetric networks ($w_{ij}(\tilde{h}\tilde{k}) =
  w_{ji}(\tilde{k}\tilde{h})$), $L^\mathsf{T} = L$ and row-sum/column-sum multidegrees in
  Appendix A.1 coincide (`multistrengthTensor_eq_multidegreeBasisTensor`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2501_11808

/-! ### 1. Single-Layer Network Tensors and Diffusion -/

section SingleLayer

/-- Canonical rank-2 basis tensor $E^\alpha_\beta(ij) = e^\alpha(i) e_\beta(j)$ in
$\mathbb{R}^{V \times V}$. -/
@[nolint defsWithUnderscore]
def singleBasisTensor {V : Type*} [DecidableEq V] (i j : V) : Matrix V V ℝ :=
  Matrix.single i j 1

/-- Entry evaluation of `singleBasisTensor`. -/
@[simp, grind =]
theorem singleBasisTensor_apply {V : Type*} [DecidableEq V] (i j α β : V) :
    singleBasisTensor i j α β = if i = α ∧ j = β then 1 else 0 :=
  Matrix.single_apply i j (1 : ℝ) α β

/-- All-ones covector $u_\alpha = 1$ on a vertex set `V`. -/
@[expose, nolint defsWithUnderscore]
def singleAllOnes (V : Type*) : V → ℝ := fun _ ↦ 1

/-- Evaluation of `singleAllOnes`. -/
@[simp, grind =]
theorem singleAllOnes_apply {V : Type*} (α : V) : singleAllOnes V α = 1 := rfl

/-- Single-layer adjacency tensor $W^\alpha_\beta = \sum_{i,j} w_{ij} E^\alpha_\beta(ij)$. -/
@[nolint defsWithUnderscore]
def singleAdjacencyTensor {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ) :
    Matrix V V ℝ :=
  ∑ i : V, ∑ j : V, w i j • singleBasisTensor i j

/-- Entry evaluation of `singleAdjacencyTensor`: $W^\alpha_\beta = w_{\alpha\beta}$. -/
@[simp, grind =]
theorem singleAdjacencyTensor_apply {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (α β : V) :
    singleAdjacencyTensor w α β = w α β := by
  simp only [singleAdjacencyTensor, Matrix.sum_apply, Matrix.smul_apply, singleBasisTensor_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single α]
  · rw [Finset.sum_eq_single β]
    · simp
    · intro j _ hj; simp only [true_and, ite_eq_right_iff]; intro h; exact absurd h hj
    · intro h; exact absurd (Finset.mem_univ β) h
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ by
      simp only [ite_eq_right_iff]; intro h; exact absurd h.1 hi
  · intro h; exact absurd (Finset.mem_univ α) h

/-- Single-layer strength tensor
$\Delta^\alpha_\beta = W^\eta_\gamma u_\eta e^\gamma(\beta) \delta^\alpha_\beta$. -/
@[nolint defsWithUnderscore]
def singleStrengthTensor {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ) :
    Matrix V V ℝ :=
  Matrix.diagonal fun β ↦ ∑ η : V, singleAdjacencyTensor w η β * singleAllOnes V η

/-- Entry evaluation of `singleStrengthTensor`. -/
@[simp, grind =]
theorem singleStrengthTensor_apply {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (α β : V) :
    singleStrengthTensor w α β = if α = β then ∑ k : V, w k α else 0 := by
  by_cases h : α = β
  · subst h; simp [singleStrengthTensor]
  · simp [singleStrengthTensor, h]

/-- Componentwise degree-matrix expansion $\sum_{i,j} d_{ij} e^\alpha(i) e_\beta(j)$ with
$d_{ij} = \left(\sum_k w_{ki}\right)\delta_{ij}$. -/
@[nolint defsWithUnderscore]
def singleDegreeTensor {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ) :
    Matrix V V ℝ :=
  ∑ i : V, ∑ j : V, (if i = j then ∑ k : V, w k i else 0) • singleBasisTensor i j

/-- Equivalence between the tensor-contraction definition `singleStrengthTensor` and the explicit
componentwise degree expansion `singleDegreeTensor`. -/
theorem singleStrengthTensor_eq_singleDegreeTensor {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) :
    singleStrengthTensor w = singleDegreeTensor w := by
  ext α β
  rw [singleStrengthTensor_apply]
  simp only [singleDegreeTensor, Matrix.sum_apply, Matrix.smul_apply, singleBasisTensor_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  symm
  rw [Finset.sum_eq_single α]
  · rw [Finset.sum_eq_single β]
    · by_cases h : α = β <;> simp [h]
    · intro j _ hj; simp only [true_and, ite_eq_right_iff]; intro h; exact absurd h hj
    · intro h; exact absurd (Finset.mem_univ β) h
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ by
      simp only [ite_eq_right_iff]; intro h; exact absurd h.1 hi
  · intro h; exact absurd (Finset.mem_univ α) h

/-- Single-layer combinatorial Laplacian tensor
$L^\alpha_\beta = \Delta^\alpha_\beta - W^\alpha_\beta$. -/
@[nolint defsWithUnderscore]
def singleLaplacianTensor {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ) :
    Matrix V V ℝ :=
  singleStrengthTensor w - singleAdjacencyTensor w

/-- Entry evaluation of `singleLaplacianTensor`. -/
@[simp, grind =]
theorem singleLaplacianTensor_apply {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (α β : V) :
    singleLaplacianTensor w α β = (if α = β then ∑ k : V, w k α else 0) - w α β := by
  simp [singleLaplacianTensor]

/-- On a simple graph `G` with zero diagonal weights and zero weights on non-edges,
`singleLaplacianTensor w` coincides with `G.weightedLapMatrix w`. -/
theorem singleLaplacianTensor_eq_weightedLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → V → ℝ)
    (hdiag : ∀ i, w i i = 0) (hsupp : ∀ i j, i ≠ j → ¬G.Adj i j → w i j = 0) :
    singleLaplacianTensor w = G.weightedLapMatrix w := by
  classical
  ext α β
  rw [singleLaplacianTensor_apply]
  by_cases h : α = β
  · subst h
    simp only [SimpleGraph.weightedLapMatrix_apply_same, ite_true, hdiag, sub_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k = α
    · subst hk; simp [hdiag]
    · by_cases hadj : G.Adj k α
      · simp [hadj]
      · simp [hadj, hsupp k α hk hadj]
  · rw [SimpleGraph.weightedLapMatrix_apply_of_ne G w h,
      ite_eq_right_iff.mpr (fun heq ↦ absurd heq h), zero_sub]
    by_cases hadj : G.Adj α β
    · simp [hadj]
    · simp [hadj, hsupp α β h hadj]

section SingleDiffusion

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra

/-- The transpose `(singleLaplacianTensor w)ᵀ` annihilates `singleAllOnes V` for arbitrary
(possibly asymmetric) weights, reflecting the zero-column-sum property of
`singleLaplacianTensor w`. -/
theorem singleLaplacianTensor_transpose_mulVec_allOnes {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) :
    (singleLaplacianTensor w)ᵀ *ᵥ singleAllOnes V = 0 := by
  ext β
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, singleLaplacianTensor_apply,
    singleAllOnes_apply, mul_one, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, sub_self, Pi.zero_apply]

/-- Componentwise expansion of `-D ((singleLaplacianTensor w)ᵀ *ᵥ x)` matching Eq. `(12)` of
`mainMultiplex.tex`: $D \bigl(\sum_\alpha w_{\alpha\beta} x_\alpha -
(\sum_\alpha w_{\alpha\beta}) x_\beta\bigr)$. -/
theorem singleLaplacianTensor_transpose_smul_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (D : ℝ) (w : V → V → ℝ) (x : V → ℝ) (β : V) :
    ((-D) • ((singleLaplacianTensor w)ᵀ *ᵥ x)) β =
      D * (∑ α : V, w α β * x α - (∑ α : V, w α β) * x β) := by
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    singleLaplacianTensor_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Closed-form matrix-exponential trajectory
$x_\beta(t) = x_\alpha(0) \exp(-D L^\alpha_\beta t) = (\exp(-D L^\mathsf{T} t) x(0))_\beta$
for the single-layer covariant diffusion equation
$\dot{x}_\beta(t) = -D L^\alpha_\beta x_\alpha(t)$. -/
@[nolint defsWithUnderscore]
noncomputable def singleDiffusionSol {V : Type*} [Fintype V] [DecidableEq V]
    (D : ℝ) (w : V → V → ℝ) (x₀ : V → ℝ) (t : ℝ) : V → ℝ :=
  NormedSpace.exp ((-D * t) • (singleLaplacianTensor w)ᵀ) *ᵥ x₀

/-- Initial condition `singleDiffusionSol D w x₀ 0 = x₀`. -/
@[simp]
theorem singleDiffusionSol_zero {V : Type*} [Fintype V] [DecidableEq V]
    (D : ℝ) (w : V → V → ℝ) (x₀ : V → ℝ) :
    singleDiffusionSol D w x₀ 0 = x₀ := by
  simp [singleDiffusionSol]

/-- `singleDiffusionSol D w x₀` solves the single-layer covariant diffusion ODE
$\dot{x}_\beta(t) = -D L^\alpha_\beta x_\alpha(t) = -D (L^\mathsf{T} x(t))_\beta$
at every `t : ℝ`. -/
theorem hasDerivAt_singleDiffusionSol {V : Type*} [Fintype V] [DecidableEq V]
    (D : ℝ) (w : V → V → ℝ) (x₀ : V → ℝ) (t : ℝ) :
    HasDerivAt (singleDiffusionSol D w x₀)
      ((-D) • ((singleLaplacianTensor w)ᵀ *ᵥ singleDiffusionSol D w x₀ t)) t := by
  let L := (singleLaplacianTensor w)ᵀ
  have h1 : HasDerivAt (fun u : ℝ ↦ -D * u) (-D) t := by
    simpa using HasDerivAt.const_mul (-D) (hasDerivAt_id t)
  have h2 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-D * u) • L))
      ((-D) • (L * NormedSpace.exp ((-D * t) • L))) t :=
    HasDerivAt.scomp t (hasDerivAt_exp_smul_const' L (-D * t)) h1
  let fLin : Matrix V V ℝ →L[ℝ] (V → ℝ) :=
    ((Matrix.mulVecBilin ℝ ℝ).flip x₀).toContinuousLinearMap
  have h3 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-D * u) • L) *ᵥ x₀)
      (((-D) • (L * NormedSpace.exp ((-D * t) • L))) *ᵥ x₀) t :=
    fLin.hasFDerivAt.comp_hasDerivAt t h2
  convert h3 using 1
  · rfl
  · rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    rfl

end SingleDiffusion

end SingleLayer

/-! ### 2. Multilayer Network Carriers, Rank-4 Tensors, and Laplacian Properties -/

section Multilayer

/-- Active node-layer pair $(i, \tilde{h})$ in a multilayer network where layer `h : L` has vertex
set `V h`. -/
@[nolint defsWithUnderscore]
abbrev NodeLayer {L : Type*} (V : L → Type*) := Σ h : L, V h

/-- Rank-2 state/multiplier tensor field $Y_{\alpha\tilde{\mu}}$ on `NodeLayer V`. -/
@[nolint defsWithUnderscore]
abbrev Tensor2 {L : Type*} (V : L → Type*) := NodeLayer V → ℝ

/-- Rank-4 mixed tensor field $T^{\alpha\tilde{\mu}}_{\beta\tilde{\nu}}$ on `NodeLayer V`. -/
@[nolint defsWithUnderscore]
abbrev Tensor4 {L : Type*} (V : L → Type*) := Matrix (NodeLayer V) (NodeLayer V) ℝ

/-- Weighted multilayer network with layer index type `L`, layer-dependent vertex sets `V h`,
and intralayer/interlayer edge intensities `weight (h, i) (k, j) = w_{ij}(hk)`. -/
@[ext]
structure MultilayerNetwork (L : Type*) (V : L → Type*) where
  /-- Edge weight $w_{ij}(\tilde{h}\tilde{k})$ from node `i` in layer `h` to node `j` in layer
  `k`. -/
  weight : NodeLayer V → NodeLayer V → ℝ

attribute [nolint defsWithUnderscore] MultilayerNetwork.weight

namespace MultilayerNetwork

variable {L : Type*} {V : L → Type*}

/-- A multilayer network is undirected if its weights are symmetric, nonnegative, and zero on
self-loops. -/
@[expose, nolint defsWithUnderscore]
def IsUndirected (net : MultilayerNetwork L V) : Prop :=
  (∀ a b : NodeLayer V, net.weight a b = net.weight b a) ∧
  (∀ a b : NodeLayer V, 0 ≤ net.weight a b) ∧
  (∀ a : NodeLayer V, net.weight a a = 0)

/-- Underlying undirected simple graph on `NodeLayer V` whose edges are pairs with strictly
positive weight. -/
@[expose, nolint defsWithUnderscore]
def toSimpleGraph (net : MultilayerNetwork L V) : SimpleGraph (NodeLayer V) where
  Adj a b := a ≠ b ∧ (0 < net.weight a b ∨ 0 < net.weight b a)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization on `net.toSimpleGraph` when `net.weight` is symmetric. -/
theorem toSimpleGraph_adj_iff_of_symm {net : MultilayerNetwork L V}
    (hsymm : ∀ a b, net.weight a b = net.weight b a) (a b : NodeLayer V) :
    net.toSimpleGraph.Adj a b ↔ a ≠ b ∧ 0 < net.weight a b := by
  simp [toSimpleGraph, hsymm a b]

/-- A multilayer network is connected if `NodeLayer V` is nonempty and its underlying simple
graph is connected. -/
@[expose, nolint defsWithUnderscore]
def IsConnected (net : MultilayerNetwork L V) : Prop :=
  Nonempty (NodeLayer V) ∧ net.toSimpleGraph.Connected

end MultilayerNetwork

section MultilayerInner

variable {L : Type*} {V : L → Type*} [Fintype L] [∀ h, Fintype (V h)]

/-- Standard Euclidean inner product $\langle X, Y \rangle = \sum_{a} X_a Y_a$ on rank-2
multilayer tensors. -/
@[expose, nolint defsWithUnderscore]
def dot2 (X Y : Tensor2 V) : ℝ :=
  ∑ a : NodeLayer V, X a * Y a

/-- Definitional expansion of `dot2`. -/
theorem dot2_def (X Y : Tensor2 V) : dot2 X Y = ∑ a : NodeLayer V, X a * Y a := rfl

/-- Symmetry of `dot2`. -/
theorem dot2_comm (X Y : Tensor2 V) : dot2 X Y = dot2 Y X :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Linearity of `dot2` in the left argument. -/
theorem dot2_add_left (X Y Z : Tensor2 V) : dot2 (X + Y) Z = dot2 X Z + dot2 Y Z := by
  simp [dot2, add_mul, Finset.sum_add_distrib]

/-- Linearity of `dot2` in the right argument. -/
theorem dot2_add_right (X Y Z : Tensor2 V) : dot2 X (Y + Z) = dot2 X Y + dot2 X Z := by
  simp [dot2, mul_add, Finset.sum_add_distrib]

/-- Scalar extraction in the left argument of `dot2`. -/
theorem dot2_smul_left (c : ℝ) (X Y : Tensor2 V) : dot2 (c • X) Y = c * dot2 X Y := by
  simp [dot2, mul_assoc, Finset.mul_sum]

/-- Scalar extraction in the right argument of `dot2`. -/
theorem dot2_smul_right (c : ℝ) (X Y : Tensor2 V) : dot2 X (c • Y) = c * dot2 X Y := by
  simp [dot2, mul_left_comm, Finset.mul_sum]

/-- Self-inner product `dot2 X X` is nonnegative. -/
theorem dot2_self_nonneg (X : Tensor2 V) : 0 ≤ dot2 X X :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- `dot2 X X = 0` iff `X = 0`. -/
theorem dot2_self_eq_zero_iff (X : Tensor2 V) : dot2 X X = 0 ↔ X = 0 := by
  rw [dot2, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ mul_self_nonneg _)]
  constructor
  · intro h; ext a; exact mul_self_eq_zero.mp (h a (Finset.mem_univ a))
  · intro h a _; simp [h]

/-- Multidegree $k_{i\tilde{h}} = \sum_{\tilde{k}, j} w_{ij}(\tilde{h}\tilde{k})$ of node-layer
pair `a`. -/
@[expose, nolint defsWithUnderscore]
def multidegree (net : MultilayerNetwork L V) (a : NodeLayer V) : ℝ :=
  ∑ b : NodeLayer V, net.weight a b

/-- Definitional expansion of `multidegree`. -/
theorem multidegree_def (net : MultilayerNetwork L V) (a : NodeLayer V) :
    multidegree net a = ∑ b : NodeLayer V, net.weight a b := rfl

end MultilayerInner

section MultilayerTensors

/-- Canonical rank-2 basis tensor $e_\alpha(i) e_{\tilde{\mu}}(\tilde{h})$ on `NodeLayer V`. -/
@[nolint defsWithUnderscore]
def basis2 {L : Type*} {V : L → Type*} [DecidableEq L] [∀ h, DecidableEq (V h)]
    (a : NodeLayer V) : Tensor2 V :=
  Pi.single a 1

/-- Canonical rank-4 basis tensor
$\mathcal{E}^{\alpha\tilde{\mu}}_{\beta\tilde{\nu}}(ij\tilde{h}\tilde{k}) =
e^\alpha(i)e_\beta(j)e^{\tilde{\mu}}(\tilde{h})e_{\tilde{\nu}}(\tilde{k})$. -/
@[nolint defsWithUnderscore]
def basis4 {L : Type*} {V : L → Type*} [DecidableEq L] [∀ h, DecidableEq (V h)]
    (a b : NodeLayer V) : Tensor4 V :=
  Matrix.single a b 1

/-- Entry evaluation of `basis4`. -/
@[simp, grind =]
theorem basis4_apply {L : Type*} {V : L → Type*} [DecidableEq L] [∀ h, DecidableEq (V h)]
    (a b c d : NodeLayer V) :
    basis4 a b c d = if a = c ∧ b = d then 1 else 0 :=
  Matrix.single_apply a b (1 : ℝ) c d

/-- All-ones rank-2 tensor $U_{\alpha\tilde{\mu}} = 1$. -/
@[expose, nolint defsWithUnderscore]
def allOnes2 {L : Type*} (V : L → Type*) : Tensor2 V := fun _ ↦ 1

/-- Evaluation of `allOnes2`. -/
@[simp, grind =]
theorem allOnes2_apply {L : Type*} {V : L → Type*} (a : NodeLayer V) : allOnes2 V a = 1 := rfl

/-- Rank-4 multilayer adjacency tensor
$M^{\alpha\tilde{\mu}}_{\beta\tilde{\nu}} = \sum_{a,b} w(a, b) \mathcal{E}(a, b)$. -/
@[nolint defsWithUnderscore]
def multilayerAdjacencyTensor {L : Type*} {V : L → Type*} [Fintype L] [DecidableEq L]
    [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)] (net : MultilayerNetwork L V) : Tensor4 V :=
  ∑ a : NodeLayer V, ∑ b : NodeLayer V, net.weight a b • basis4 a b

/-- Entry evaluation of `multilayerAdjacencyTensor`. -/
@[simp, grind =]
theorem multilayerAdjacencyTensor_apply {L : Type*} {V : L → Type*} [Fintype L] [DecidableEq L]
    [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]
    (net : MultilayerNetwork L V) (a b : NodeLayer V) :
    multilayerAdjacencyTensor net a b = net.weight a b := by
  simp only [multilayerAdjacencyTensor, Matrix.sum_apply, Matrix.smul_apply, basis4_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj; simp only [true_and, ite_eq_right_iff]; intro h; exact absurd h hj
    · intro h; exact absurd (Finset.mem_univ b) h
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ by
      simp only [ite_eq_right_iff]; intro h; exact absurd h.1 hi
  · intro h; exact absurd (Finset.mem_univ a) h

/-- Multistrength tensor
$\Delta^{\alpha\tilde{\mu}}_{\beta\tilde{\nu}} =
M^{\eta\tilde{\epsilon}}_{\rho\tilde{\sigma}} U_{\eta\tilde{\epsilon}}
E^{\rho\tilde{\sigma}}(\beta\tilde{\nu}) \delta^{\alpha\tilde{\mu}}_{\beta\tilde{\nu}}$. -/
@[nolint defsWithUnderscore]
def multistrengthTensor {L : Type*} {V : L → Type*} [Fintype L] [DecidableEq L]
    [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)] (net : MultilayerNetwork L V) : Tensor4 V :=
  Matrix.diagonal fun b ↦ ∑ a : NodeLayer V, multilayerAdjacencyTensor net a b * allOnes2 V a

/-- Entry evaluation of `multistrengthTensor`. -/
@[simp, grind =]
theorem multistrengthTensor_apply {L : Type*} {V : L → Type*} [Fintype L] [DecidableEq L]
    [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]
    (net : MultilayerNetwork L V) (a b : NodeLayer V) :
    multistrengthTensor net a b = if a = b then ∑ c : NodeLayer V, net.weight c a else 0 := by
  by_cases h : a = b
  · subst h; simp [multistrengthTensor]
  · simp [multistrengthTensor, h]

/-- Componentwise multidegree expansion
$\sum_{a, b} d_{ab} \mathcal{E}(a, b)$ where $d_{ab} = k_a \delta_{ab}$. -/
@[nolint defsWithUnderscore]
def multidegreeBasisTensor {L : Type*} {V : L → Type*} [Fintype L] [DecidableEq L]
    [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)] (net : MultilayerNetwork L V) : Tensor4 V :=
  ∑ a : NodeLayer V, ∑ b : NodeLayer V,
    (if a = b then multidegree net a else 0) • basis4 a b

/-- Equivalence between `multistrengthTensor` and `multidegreeBasisTensor` for symmetric
multilayer networks. -/
theorem multistrengthTensor_eq_multidegreeBasisTensor {L : Type*} {V : L → Type*}
    [Fintype L] [DecidableEq L] [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]
    (net : MultilayerNetwork L V)
    (hsymm : ∀ a b : NodeLayer V, net.weight a b = net.weight b a) :
    multistrengthTensor net = multidegreeBasisTensor net := by
  ext a b
  rw [multistrengthTensor_apply]
  simp only [multidegreeBasisTensor, multidegree, Matrix.sum_apply, Matrix.smul_apply,
    basis4_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  symm
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · by_cases h : a = b
      · subst h
        simp only [ite_true]
        exact Finset.sum_congr rfl fun c _ ↦ hsymm a c
      · simp [h]
    · intro j _ hj; simp only [true_and, ite_eq_right_iff]; intro h; exact absurd h hj
    · intro h; exact absurd (Finset.mem_univ b) h
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ by
      simp only [ite_eq_right_iff]; intro h; exact absurd h.1 hi
  · intro h; exact absurd (Finset.mem_univ a) h

/-- Multilayer combinatorial Laplacian tensor
$\mathcal{L}^{\alpha\tilde{\mu}}_{\beta\tilde{\nu}} =
\Delta^{\alpha\tilde{\mu}}_{\beta\tilde{\nu}} - M^{\alpha\tilde{\mu}}_{\beta\tilde{\nu}}$. -/
@[nolint defsWithUnderscore]
def multilayerLaplacian {L : Type*} {V : L → Type*} [Fintype L] [DecidableEq L]
    [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)] (net : MultilayerNetwork L V) : Tensor4 V :=
  multistrengthTensor net - multilayerAdjacencyTensor net

/-- Entry evaluation of `multilayerLaplacian`. -/
@[simp, grind =]
theorem multilayerLaplacian_apply {L : Type*} {V : L → Type*} [Fintype L] [DecidableEq L]
    [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]
    (net : MultilayerNetwork L V) (a b : NodeLayer V) :
    multilayerLaplacian net a b =
      (if a = b then ∑ c : NodeLayer V, net.weight c a else 0) - net.weight a b := by
  simp [multilayerLaplacian]

/-- On an undirected multilayer network, `multilayerLaplacian net` coincides with
`net.toSimpleGraph.weightedLapMatrix net.weight`. -/
theorem multilayerLaplacian_eq_weightedLapMatrix {L : Type*} {V : L → Type*}
    [Fintype L] [DecidableEq L] [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]
    {net : MultilayerNetwork L V} (hundir : net.IsUndirected) :
    multilayerLaplacian net = net.toSimpleGraph.weightedLapMatrix net.weight := by
  classical
  rcases hundir with ⟨hsymm, hnonneg, hdiag⟩
  ext a b
  rw [multilayerLaplacian_apply]
  by_cases h : a = b
  · subst h
    simp only [SimpleGraph.weightedLapMatrix_apply_same, ite_true, hdiag, sub_zero]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [net.toSimpleGraph_adj_iff_of_symm hsymm]
    by_cases hc : c = a
    · subst hc; simp [hdiag]
    · by_cases hpos : 0 < net.weight c a
      · simp [hc, hpos]
      · have hzero : net.weight c a = 0 := le_antisymm (not_lt.mp hpos) (hnonneg c a)
        simp [hc, hzero]
  · rw [SimpleGraph.weightedLapMatrix_apply_of_ne net.toSimpleGraph net.weight h,
      ite_eq_right_iff.mpr (fun heq ↦ absurd heq h), zero_sub]
    by_cases hadj : net.toSimpleGraph.Adj a b
    · simp [hadj]
    · have hw0 : net.weight a b = 0 := by
        rw [net.toSimpleGraph_adj_iff_of_symm hsymm] at hadj
        have hle : net.weight a b ≤ 0 := by
          by_contra hgt
          exact hadj ⟨h, not_le.mp hgt⟩
        exact le_antisymm hle (hnonneg a b)
      simp [hadj, hw0]

/-- Symmetry of `multilayerLaplacian net` when `net.weight` is symmetric. -/
theorem isSymm_multilayerLaplacian {L : Type*} {V : L → Type*}
    [Fintype L] [DecidableEq L] [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]
    {net : MultilayerNetwork L V}
    (hsymm : ∀ a b : NodeLayer V, net.weight a b = net.weight b a) :
    (multilayerLaplacian net).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply, multilayerLaplacian_apply, multilayerLaplacian_apply]
  by_cases h : a = b
  · subst h; rfl
  · simp [h, Ne.symm h, hsymm b a]

/-- Column sum of `multilayerLaplacian net` vanishes for every index `b`. -/
theorem sum_col_multilayerLaplacian_eq_zero {L : Type*} {V : L → Type*}
    [Fintype L] [DecidableEq L] [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]
    (net : MultilayerNetwork L V) (b : NodeLayer V) :
    ∑ a : NodeLayer V, multilayerLaplacian net a b = 0 := by
  simp only [multilayerLaplacian_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, sub_self]

/-- Row sum of `multilayerLaplacian net` vanishes for symmetric weights. -/
theorem sum_row_multilayerLaplacian_eq_zero {L : Type*} {V : L → Type*}
    [Fintype L] [DecidableEq L] [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]
    {net : MultilayerNetwork L V}
    (hsymm : ∀ a b : NodeLayer V, net.weight a b = net.weight b a) (a : NodeLayer V) :
    ∑ b : NodeLayer V, multilayerLaplacian net a b = 0 := by
  have h := sum_col_multilayerLaplacian_eq_zero net a
  refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans h
  exact (isSymm_multilayerLaplacian hsymm).apply b a

/-- Consensus vector `allOnes2 V` lies in the kernel of `multilayerLaplacian net` for symmetric
weights: $\mathcal{L} U = 0$. -/
theorem multilayerLaplacian_mulVec_allOnes {L : Type*} {V : L → Type*}
    [Fintype L] [DecidableEq L] [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]
    {net : MultilayerNetwork L V}
    (hsymm : ∀ a b : NodeLayer V, net.weight a b = net.weight b a) :
    multilayerLaplacian net *ᵥ allOnes2 V = 0 := by
  ext a
  simp only [Matrix.mulVec, dotProduct, allOnes2_apply, mul_one, Pi.zero_apply]
  exact sum_row_multilayerLaplacian_eq_zero hsymm a

/-- Adjointness of `multilayerLaplacian net` under `dot2` when `net.weight` is symmetric. -/
theorem dot2_multilayerLaplacian_mulVec {L : Type*} {V : L → Type*}
    [Fintype L] [DecidableEq L] [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]
    {net : MultilayerNetwork L V}
    (hsymm : ∀ a b : NodeLayer V, net.weight a b = net.weight b a) (X Y : Tensor2 V) :
    dot2 X (multilayerLaplacian net *ᵥ Y) = dot2 (multilayerLaplacian net *ᵥ X) Y := by
  simp only [dot2, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hsym := (isSymm_multilayerLaplacian hsymm).apply b a
  rw [hsym]
  ring

/-- Every vector in the image of `multilayerLaplacian net` is orthogonal to `allOnes2 V`. -/
theorem dot2_allOnes_multilayerLaplacian_mulVec {L : Type*} {V : L → Type*}
    [Fintype L] [DecidableEq L] [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]
    {net : MultilayerNetwork L V}
    (hsymm : ∀ a b : NodeLayer V, net.weight a b = net.weight b a) (X : Tensor2 V) :
    dot2 (allOnes2 V) (multilayerLaplacian net *ᵥ X) = 0 := by
  rw [dot2_multilayerLaplacian_mulVec hsymm, multilayerLaplacian_mulVec_allOnes hsymm]
  simp [dot2]

/-- Sum-of-squares quadratic form identity for `multilayerLaplacian net` on symmetric networks:
$\langle Y, \mathcal{L} Y \rangle = \frac{1}{2} \sum_{a,b} w(a, b) (Y_a - Y_b)^2$. -/
theorem quadForm_multilayerLaplacian_eq {L : Type*} {V : L → Type*}
    [Fintype L] [DecidableEq L] [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]
    {net : MultilayerNetwork L V}
    (hsymm : ∀ a b : NodeLayer V, net.weight a b = net.weight b a) (Y : Tensor2 V) :
    dot2 Y (multilayerLaplacian net *ᵥ Y) =
      (1 / 2 : ℝ) * ∑ a : NodeLayer V, ∑ b : NodeLayer V,
        net.weight a b * (Y a - Y b) ^ 2 := by
  have h1 : dot2 Y (multilayerLaplacian net *ᵥ Y) =
      ∑ a : NodeLayer V, ∑ b : NodeLayer V, net.weight b a * (Y a ^ 2 - Y a * Y b) := by
    simp only [dot2, Matrix.mulVec, dotProduct, multilayerLaplacian_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsplit : ∑ b : NodeLayer V,
        Y a * (((if a = b then ∑ c : NodeLayer V, net.weight c a else 0) - net.weight a b) * Y b) =
        (∑ b : NodeLayer V,
          Y a * ((if a = b then ∑ c : NodeLayer V, net.weight c a else 0) * Y b)) -
        (∑ b : NodeLayer V, Y a * (net.weight a b * Y b)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hsplit]
    have hdiag : (∑ b : NodeLayer V,
        Y a * ((if a = b then ∑ c : NodeLayer V, net.weight c a else 0) * Y b)) =
        ∑ b : NodeLayer V, Y a ^ 2 * net.weight b a := by
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
      · intro b _ hb
        have hab : a ≠ b := Ne.symm hb
        simp [hab]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hdiag, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hsymm a b]
    ring
  have h2 : dot2 Y (multilayerLaplacian net *ᵥ Y) =
      ∑ a : NodeLayer V, ∑ b : NodeLayer V, net.weight a b * (Y b ^ 2 - Y b * Y a) := by
    rw [h1, Finset.sum_comm]
  linarith [show (∑ a : NodeLayer V, ∑ b : NodeLayer V, net.weight b a * (Y a ^ 2 - Y a * Y b)) +
      (∑ a : NodeLayer V, ∑ b : NodeLayer V, net.weight a b * (Y b ^ 2 - Y b * Y a)) =
      ∑ a : NodeLayer V, ∑ b : NodeLayer V, net.weight a b * (Y a - Y b) ^ 2 by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hsymm b a]
    ring]

/-- Positive semidefiniteness of `multilayerLaplacian net`: $\langle Y, \mathcal{L} Y \rangle \ge 0$
when `net.IsUndirected`. -/
theorem quadForm_multilayerLaplacian_nonneg {L : Type*} {V : L → Type*}
    [Fintype L] [DecidableEq L] [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]
    {net : MultilayerNetwork L V} (hundir : net.IsUndirected) (Y : Tensor2 V) :
    0 ≤ dot2 Y (multilayerLaplacian net *ᵥ Y) := by
  rw [quadForm_multilayerLaplacian_eq hundir.1]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ?_)
  exact mul_nonneg (hundir.2.1 a b) (sq_nonneg _)

/-- Zero quadratic form characterization: on an undirected multilayer network,
$\langle Y, \mathcal{L} Y \rangle = 0$ iff $Y_a = Y_b$ across every positive-weight edge. -/
theorem quadForm_multilayerLaplacian_eq_zero_iff_adj {L : Type*} {V : L → Type*}
    [Fintype L] [DecidableEq L] [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]
    {net : MultilayerNetwork L V} (hundir : net.IsUndirected) (Y : Tensor2 V) :
    dot2 Y (multilayerLaplacian net *ᵥ Y) = 0 ↔
      ∀ a b : NodeLayer V, net.toSimpleGraph.Adj a b → Y a = Y b := by
  rw [quadForm_multilayerLaplacian_eq hundir.1]
  have hnonneg : ∀ a ∈ (Finset.univ : Finset (NodeLayer V)),
      0 ≤ ∑ b : NodeLayer V, net.weight a b * (Y a - Y b) ^ 2 := fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ mul_nonneg (hundir.2.1 a b) (sq_nonneg _)
  rw [mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  constructor
  · intro h a b hadj
    have ha := h a (Finset.mem_univ a)
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun c _ ↦ mul_nonneg (hundir.2.1 a c) (sq_nonneg _))] at ha
    have hab := ha b (Finset.mem_univ b)
    rw [net.toSimpleGraph_adj_iff_of_symm hundir.1] at hadj
    rcases mul_eq_zero.mp hab with hw0 | hsq0
    · exact absurd hw0 hadj.2.ne'
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · intro h a _
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hab : a = b
    · subst hab; simp
    · by_cases hpos : 0 < net.weight a b
      · have hadj : net.toSimpleGraph.Adj a b :=
          (net.toSimpleGraph_adj_iff_of_symm hundir.1 a b).mpr ⟨hab, hpos⟩
        simp [h a b hadj]
      · have hw0 : net.weight a b = 0 := le_antisymm (not_lt.mp hpos) (hundir.2.1 a b)
        simp [hw0]

/-- Kernel characterization on connected undirected multilayer networks:
$\langle Y, \mathcal{L} Y \rangle = 0 \iff \exists c \in \mathbb{R},\ Y = c U$. -/
theorem quadForm_multilayerLaplacian_eq_zero_iff {L : Type*} {V : L → Type*}
    [Fintype L] [DecidableEq L] [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]
    {net : MultilayerNetwork L V}
    (hundir : net.IsUndirected) (hconn : net.IsConnected) (Y : Tensor2 V) :
    dot2 Y (multilayerLaplacian net *ᵥ Y) = 0 ↔ ∃ c : ℝ, Y = c • allOnes2 V := by
  rw [quadForm_multilayerLaplacian_eq_zero_iff_adj hundir]
  constructor
  · intro hadj
    obtain ⟨a₀⟩ := hconn.1
    refine ⟨Y a₀, funext fun a ↦ ?_⟩
    obtain ⟨p⟩ := hconn.2 a a₀
    induction p with
    | nil => simp
    | @cons u v w huv _ ih =>
      simp only [Pi.smul_apply, allOnes2_apply, smul_eq_mul, mul_one] at ih ⊢
      exact (hadj u v huv).trans ih
  · rintro ⟨c, rfl⟩ a b _
    simp

/-- Kernel of `multilayerLaplacian net`: $\mathcal{L} Y = 0 \iff \exists c \in \mathbb{R},\ Y = c U$
on a connected undirected multilayer network. -/
theorem multilayerLaplacian_mulVec_eq_zero_iff {L : Type*} {V : L → Type*}
    [Fintype L] [DecidableEq L] [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]
    {net : MultilayerNetwork L V}
    (hundir : net.IsUndirected) (hconn : net.IsConnected) (Y : Tensor2 V) :
    multilayerLaplacian net *ᵥ Y = 0 ↔ ∃ c : ℝ, Y = c • allOnes2 V := by
  constructor
  · intro hLY
    apply (quadForm_multilayerLaplacian_eq_zero_iff hundir hconn Y).mp
    simp [dot2, hLY]
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, multilayerLaplacian_mulVec_allOnes hundir.1, smul_zero]

/-- Fredholm range characterization of `multilayerLaplacian net`: on a connected undirected
multilayer network, a rank-2 tensor `g` lies in the range of `multilayerLaplacian net` iff
$\langle g, U \rangle = 0$. -/
theorem exists_multilayerLaplacian_mulVec_eq_of_dot_allOnes_eq_zero {L : Type*} {V : L → Type*}
    [Fintype L] [DecidableEq L] [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]
    {net : MultilayerNetwork L V}
    (hundir : net.IsUndirected) (hconn : net.IsConnected) {g : Tensor2 V}
    (hg : dot2 g (allOnes2 V) = 0) :
    ∃ Λ : Tensor2 V, multilayerLaplacian net *ᵥ Λ = g := by
  classical
  let e : EuclideanSpace ℝ (NodeLayer V) ≃ₗ[ℝ] Tensor2 V :=
    WithLp.linearEquiv 2 ℝ (Tensor2 V)
  let T : EuclideanSpace ℝ (NodeLayer V) →ₗ[ℝ] EuclideanSpace ℝ (NodeLayer V) :=
    e.symm.toLinearMap.comp ((Matrix.toLin' (multilayerLaplacian net)).comp e.toLinearMap)
  have hT_adj : ∀ x y : EuclideanSpace ℝ (NodeLayer V), inner ℝ (T x) y = inner ℝ x (T y) := by
    intro x y
    simp only [T, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, e,
      WithLp.coe_linearEquiv, Matrix.toLin'_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change y.ofLp ⬝ᵥ (multilayerLaplacian net *ᵥ x.ofLp) =
      (multilayerLaplacian net *ᵥ y.ofLp) ⬝ᵥ x.ofLp
    have h1 : y.ofLp ⬝ᵥ (multilayerLaplacian net *ᵥ x.ofLp) =
        dot2 y.ofLp (multilayerLaplacian net *ᵥ x.ofLp) := by
      simp [dot2, dotProduct]
    have h2 : (multilayerLaplacian net *ᵥ y.ofLp) ⬝ᵥ x.ofLp =
        dot2 (multilayerLaplacian net *ᵥ y.ofLp) x.ofLp := by
      simp [dot2, dotProduct]
    rw [h1, h2, dot2_multilayerLaplacian_mulVec hundir.1]
  have hT_ker : ∀ x : EuclideanSpace ℝ (NodeLayer V),
      x ∈ LinearMap.ker T → inner ℝ x (e.symm g) = 0 := by
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hLx : multilayerLaplacian net *ᵥ x.ofLp = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (NodeLayer V) ↦ v.ofLp) hx
      simpa [T, e] using this
    obtain ⟨c, hc⟩ := (multilayerLaplacian_mulVec_eq_zero_iff hundir hconn x.ofLp).mp hLx
    simp only [e, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hof : (e.symm g).ofLp = g := rfl
    rw [hof, hc]
    have hdot : dotProduct g (c • allOnes2 V) = c * dot2 g (allOnes2 V) := by
      simp only [dot2, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hdot, hg, mul_zero]
  have hrange : LinearMap.range T = (LinearMap.ker T)ᗮ := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x, rfl⟩ y hy
      rw [inner_eq_zero_symm, hT_adj x y, LinearMap.mem_ker.mp hy, inner_zero_right]
    · have h1 := LinearMap.finrank_range_add_finrank_ker T
      have h2 := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker T)
      omega
  have hmem : e.symm g ∈ LinearMap.range T := by
    rw [hrange]
    exact fun x hx ↦ hT_ker x hx
  rcases hmem with ⟨x, hx⟩
  refine ⟨x.ofLp, ?_⟩
  have := congrArg (fun v : EuclideanSpace ℝ (NodeLayer V) ↦ v.ofLp) hx
  simpa [T, e] using this

section MultilayerDiffusion

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra

/-- The transpose `(multilayerLaplacian net)ᵀ` annihilates `allOnes2 V` for arbitrary
(possibly asymmetric) weights: $\mathcal{L}^\mathsf{T} U = 0$. -/
theorem multilayerLaplacian_transpose_mulVec_allOnes {L : Type*} {V : L → Type*}
    [Fintype L] [DecidableEq L] [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]
    (net : MultilayerNetwork L V) :
    (multilayerLaplacian net)ᵀ *ᵥ allOnes2 V = 0 := by
  ext b
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, allOnes2_apply, mul_one,
    Pi.zero_apply]
  exact sum_col_multilayerLaplacian_eq_zero net b

/-- Componentwise expansion of `-((multilayerLaplacian net)ᵀ *ᵥ X)` matching Eq. `(17)` of
`mainMultiplex.tex`:
$\sum_a w(a, b) X_a - \bigl(\sum_a w(a, b)\bigr) X_b$. -/
theorem multilayerLaplacian_transpose_neg_mulVec_apply {L : Type*} {V : L → Type*}
    [Fintype L] [DecidableEq L] [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]
    (net : MultilayerNetwork L V) (X : Tensor2 V) (b : NodeLayer V) :
    (-((multilayerLaplacian net)ᵀ *ᵥ X)) b =
      ∑ a : NodeLayer V, net.weight a b * X a -
        (∑ a : NodeLayer V, net.weight a b) * X b := by
  simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    multilayerLaplacian_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Closed-form matrix-exponential solution
$X_{\beta\tilde{\nu}}(t) =
X_{\alpha\tilde{\mu}}(0) \exp(-\mathcal{L}^{\alpha\tilde{\mu}}_{\beta\tilde{\nu}} t) =
(\exp(-\mathcal{L}^\mathsf{T} t) X(0))_{\beta\tilde{\nu}}$
of the multilayer covariant diffusion equation
$\dot{X}_{\beta\tilde{\nu}}(t) =
-\mathcal{L}^{\alpha\tilde{\mu}}_{\beta\tilde{\nu}} X_{\alpha\tilde{\mu}}(t)$. -/
@[nolint defsWithUnderscore]
noncomputable def multilayerDiffusionSol {L : Type*} {V : L → Type*}
    [Fintype L] [DecidableEq L] [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]
    (net : MultilayerNetwork L V) (X₀ : Tensor2 V) (t : ℝ) : Tensor2 V :=
  NormedSpace.exp ((-t) • (multilayerLaplacian net)ᵀ) *ᵥ X₀

/-- Initial condition `multilayerDiffusionSol net X₀ 0 = X₀`. -/
@[simp]
theorem multilayerDiffusionSol_zero {L : Type*} {V : L → Type*}
    [Fintype L] [DecidableEq L] [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]
    (net : MultilayerNetwork L V) (X₀ : Tensor2 V) :
    multilayerDiffusionSol net X₀ 0 = X₀ := by
  simp [multilayerDiffusionSol]

/-- `multilayerDiffusionSol net X₀` solves the multilayer covariant diffusion ODE
$\dot{X}_{\beta\tilde{\nu}}(t) =
-\mathcal{L}^{\alpha\tilde{\mu}}_{\beta\tilde{\nu}} X_{\alpha\tilde{\mu}}(t) =
-(\mathcal{L}^\mathsf{T} X(t))_{\beta\tilde{\nu}}$ at every `t : ℝ`. -/
theorem hasDerivAt_multilayerDiffusionSol {L : Type*} {V : L → Type*}
    [Fintype L] [DecidableEq L] [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]
    (net : MultilayerNetwork L V) (X₀ : Tensor2 V) (t : ℝ) :
    HasDerivAt (multilayerDiffusionSol net X₀)
      (-((multilayerLaplacian net)ᵀ *ᵥ multilayerDiffusionSol net X₀ t)) t := by
  let L := (multilayerLaplacian net)ᵀ
  have h1 : HasDerivAt (fun u : ℝ ↦ -u) (-1 : ℝ) t := (hasDerivAt_id t).neg
  have h2 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • L))
      ((-1 : ℝ) • (L * NormedSpace.exp ((-t) • L))) t :=
    HasDerivAt.scomp t (hasDerivAt_exp_smul_const' L (-t)) h1
  let fLin : Tensor4 V →L[ℝ] Tensor2 V :=
    ((Matrix.mulVecBilin ℝ ℝ).flip X₀).toContinuousLinearMap
  have h3 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • L) *ᵥ X₀)
      (((-1 : ℝ) • (L * NormedSpace.exp ((-t) • L))) *ᵥ X₀) t :=
    fLin.hasFDerivAt.comp_hasDerivAt t h2
  convert h3 using 1
  · rfl
  · rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, neg_one_smul]
    rfl

end MultilayerDiffusion

end MultilayerTensors

end Multilayer

end Papers.arxiv_2501_11808
