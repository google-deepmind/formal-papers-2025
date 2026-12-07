module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zichong Ou, Dandan Wang, Zixuan Liu, and
Jie Lu, "Distributed Nonconvex Optimization with Double Privacy Protection and Exact
Convergence", arXiv:2511.02283 (v1), https://arxiv.org/abs/2511.02283. Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Problem Formulation, Consensus Laplacians, and Adjacency

Distributed nonconvex optimization problem formulation, stacked network Euclidean geometry, local
and stacked gradient smoothness, consensus subspace and orthogonal projections, consensus
Laplacians and Moore–Penrose pseudoinverses, Rayleigh quotient spectral bounds on the disagreement
subspace, Polyak–Łojasiewicz condition, and function-family $\delta$-adjacency from Zichong Ou,
Dandan Wang, Zixuan Liu, and Jie Lu, *Distributed Nonconvex Optimization with Double Privacy
Protection and Exact Convergence* (`arXiv:2511.02283v1`).

## Main declarations

- **Stacked network space**: `nodeSlice`, `stackVec`, `replicateVec`, `ext_nodeSlice`,
  `inner_eq_sum_nodeSlice`, `norm_sq_eq_sum_nodeSlice`, `norm_replicateVec_sq`.
- **Objectives, smoothness, and lower bound**: `globalObjective`, `optValue`, `stackedObjective`,
  `stackedObjective_replicateVec`, `IsSmoothLocalObjectives`,
  `isSmoothLocalObjectives_iff_lipschitz`, `maxSmoothness`, `le_maxSmoothness`,
  `maxSmoothness_nonneg`, `gradient_stackedObjective`, `nodeSlice_gradient_stackedObjective`,
  `gradient_globalObjective`, `hasLipschitzGrad_stackedObjective`, `IsLowerBoundedGlobal`,
  `optValue_le_globalObjective`, `globalObjective_sub_optValue_nonneg`.
- **Consensus projections, Laplacians, pseudoinverse, and spectral bounds**: `consensusAvg`,
  `consensusSubspace`, `mem_consensusSubspace_iff_eq_replicateVec`,
  `mem_orthogonal_consensusSubspace_iff`, `projJ`, `projK`, `projJ_isSymm`, `projK_isSymm`,
  `projJ_mul_projJ`, `projK_mul_projK`, `projJ_mul_projK`, `projK_mul_projJ`,
  `projJ_toEuclideanLin_apply`, `projK_toEuclideanLin_eq_sub`, `projK_toEuclideanLin_eq_zero_iff`,
  `norm_projJ_le`, `norm_projK_le`, `norm_projJ_gradient_stackedObjective_sq`,
  `norm_projJ_gradient_stackedObjective_replicateVec_sq`, `quadFormNormSq`, `quadFormNormSq_projK`,
  `quadFormNormSq_projK_eq_norm_sub_sq`, `IsConsensusLaplacian`, `isConsensusLaplacian_projK`,
  `IsConsensusLaplacian.sqrt_toEuclideanLin_eq_zero_iff`,
  `IsConsensusLaplacian.sInf_stackedObjective_sqrt_eq_optValue`, `isConsensusLaplacian_kronecker`,
  `pinvQ`, `IsConsensusLaplacian.pinvQ_isSymm`, `IsConsensusLaplacian.pinvQ_posSemidef`,
  `IsConsensusLaplacian.pinvQ_mul_self`, `IsConsensusLaplacian.mul_pinvQ_self`, `lambdaMaxL`,
  `lambdaMinPosL`, `kappaL`, `IsConsensusLaplacian.lambdaMinPosL_pos`,
  `IsConsensusLaplacian.lambdaMinPosL_le_lambdaMaxL`, `IsConsensusLaplacian.lambdaMaxL_pos`,
  `IsConsensusLaplacian.one_le_kappaL`,
  `IsConsensusLaplacian.lambdaMinPosL_mul_norm_projK_sq_le_quadFormNormSq`,
  `IsConsensusLaplacian.quadFormNormSq_le_lambdaMaxL_mul_norm_projK_sq`,
  `IsConsensusLaplacian.norm_toEuclideanLin_le_lambdaMaxL_mul_norm_projK`,
  `IsConsensusLaplacian.inv_lambdaMaxL_mul_norm_projK_sq_le_quadFormNormSq_pinvQ`,
  `IsConsensusLaplacian.quadFormNormSq_pinvQ_le_inv_lambdaMinPosL_mul_norm_projK_sq`,
  `IsConsensusLaplacian.norm_pinvQ_toEuclideanLin_le_inv_lambdaMinPosL_mul_norm_projK`.
- **Polyak–Łojasiewicz and $\delta$-adjacency**: `IsPolyakLojasiewicz`, `gradDiscrepancy`,
  `forall_norm_gradient_sub_le_iff_gradDiscrepancy_le`, `IsNodeDeltaAdjacent`, `IsDeltaAdjacent`,
  `norm_gradient_sub_le_of_norm_le_half`, `isNodeDeltaAdjacent_of_norm_gradient_le_half`.

## Source correspondence

From `single-column_SupplementaryMaterial.tex`
(`arXiv:2511.02283v1`), proved under standard Lean axioms:
- Problem (1) (`single-column_SupplementaryMaterial.tex:118`): `globalObjective`, `optValue`.
- Assumption 1 and Eq. (3) (`single-column_SupplementaryMaterial.tex:196, 229`):
  `IsSmoothLocalObjectives`, `isSmoothLocalObjectives_iff_lipschitz`, `maxSmoothness`,
  `hasLipschitzGrad_stackedObjective`.
- Assumption 2 (`single-column_SupplementaryMaterial.tex:202`): `IsLowerBoundedGlobal`,
  `optValue_le_globalObjective`.
- Problem (2) (`single-column_SupplementaryMaterial.tex:215`) and Assumption 3
  (`single-column_SupplementaryMaterial.tex:222`): `stackedObjective`, `consensusSubspace`,
  `IsConsensusLaplacian`, `IsConsensusLaplacian.sqrt_toEuclideanLin_eq_zero_iff`,
  `IsConsensusLaplacian.sInf_stackedObjective_sqrt_eq_optValue`, `isConsensusLaplacian_kronecker`.
- Definition 1 and Eq. (4) (`single-column_SupplementaryMaterial.tex:237-242`):
  `gradDiscrepancy`, `IsNodeDeltaAdjacent`, `IsDeltaAdjacent`,
  `forall_norm_gradient_sub_le_iff_gradDiscrepancy_le`,
  `isNodeDeltaAdjacent_of_norm_gradient_le_half`.
- Section IV notation (`single-column_SupplementaryMaterial.tex:407-414`): `consensusAvg`,
  `projJ`, `projK`, `quadFormNormSq`, `pinvQ`, `lambdaMaxL`, `lambdaMinPosL`, `kappaL`, and their
  algebraic and spectral lemmas.
- Assumption 4 and Eq. (32) (`single-column_SupplementaryMaterial.tex:508-513`):
  `IsPolyakLojasiewicz`.

## Formalization Notes

- In Equation (3), the displayed formula writes
  `\|\nabla \tilde{f}(\mathbf{x}) - \tilde{f}(\mathbf{y})\| \le \bar{M}\|\mathbf{x} - \mathbf{y}\|`,
  omitting `\nabla` before `\tilde{f}(\mathbf{y})`. As stated in the preceding phrase
  ("$\tilde{f}$ is $\bar{M}$-smooth"), the intended inequality is gradient Lipschitz continuity
  `‖gradient (stackedObjective f) x - gradient (stackedObjective f) y‖ ≤ maxSmoothness M * ‖x - y‖`,
  formalized in `hasLipschitzGrad_stackedObjective`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_02283

open InnerProductSpace Set
open scoped Kronecker Matrix MatrixOrder RealInnerProductSpace

/-! ### 1. Stacked Network Space and Node Slices -/

section StackedSpace

variable {N d : ℕ}

private lemma euclidean_sum_apply {ι κ : Type*} (s : Finset ι) (u : ι → EuclideanSpace ℝ κ)
    (t : κ) : (∑ i ∈ s, u i) t = ∑ i ∈ s, u i t := by
  change (WithLp.linearEquiv 2 ℝ (κ → ℝ) (∑ i ∈ s, u i)) t = _
  rw [map_sum, Finset.sum_apply]; rfl

/-- Local slice $x_i \in \mathbb{R}^d$ of a stacked network vector $\mathbf{x} \in \mathbb{R}^{N d}$
at node $i$. -/
@[expose] def nodeSlice (x : EuclideanSpace ℝ (Fin N × Fin d)) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun t ↦ x (i, t)

theorem nodeSlice_def (x : EuclideanSpace ℝ (Fin N × Fin d)) (i : Fin N) :
    nodeSlice x i = WithLp.toLp 2 fun t ↦ x (i, t) := by rfl
@[simp, grind =] theorem nodeSlice_apply (x : EuclideanSpace ℝ (Fin N × Fin d)) (i : Fin N)
    (t : Fin d) : nodeSlice x i t = x (i, t) := by rfl

/-- Stack an $N$-tuple of local vectors $v_i \in \mathbb{R}^d$ into $\mathbf{v} \in
\mathbb{R}^{N d}$. -/
def stackVec (v : Fin N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin N × Fin d) :=
  WithLp.toLp 2 fun p ↦ v p.1 p.2

theorem stackVec_def (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    stackVec v = WithLp.toLp 2 fun p ↦ v p.1 p.2 := by rfl
@[simp, grind =] theorem stackVec_apply (v : Fin N → EuclideanSpace ℝ (Fin d))
    (p : Fin N × Fin d) : stackVec v p = v p.1 p.2 := by rfl

/-- Replicate a vector $x \in \mathbb{R}^d$ across all $N$ nodes as $\mathbf{1}_N \otimes x \in
\mathbb{R}^{N d}$. -/
def replicateVec (N : ℕ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin N × Fin d) := stackVec fun _ ↦ x

theorem replicateVec_def (N : ℕ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    replicateVec N x = stackVec fun _ ↦ x := by rfl
@[simp, grind =] theorem replicateVec_apply (N : ℕ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (p : Fin N × Fin d) : replicateVec N x p = x p.2 := by rfl

section SliceAlgebra

variable (c : ℝ) (x y : EuclideanSpace ℝ (Fin N × Fin d)) (u v : Fin N → EuclideanSpace ℝ (Fin d))
  (z w : EuclideanSpace ℝ (Fin d)) (i : Fin N)

@[simp, grind =] theorem nodeSlice_stackVec : nodeSlice (stackVec v) i = v i := by ext; rfl
@[simp, grind =] theorem stackVec_nodeSlice : stackVec (nodeSlice x) = x := by ext ⟨_, _⟩; rfl
@[simp, grind =] theorem nodeSlice_replicateVec : nodeSlice (replicateVec N z) i = z := by ext; rfl

/-- Extensionality of stacked network vectors across all node slices. -/
theorem ext_nodeSlice {x₁ x₂ : EuclideanSpace ℝ (Fin N × Fin d)}
    (h : ∀ j : Fin N, nodeSlice x₁ j = nodeSlice x₂ j) : x₁ = x₂ := by
  ext ⟨j, t⟩; exact congrArg (fun q ↦ q t) (h j)

@[simp, grind =] theorem nodeSlice_add : nodeSlice (x + y) i = nodeSlice x i + nodeSlice y i := by
  ext; rfl
@[simp, grind =] theorem nodeSlice_sub : nodeSlice (x - y) i = nodeSlice x i - nodeSlice y i := by
  ext; rfl
@[simp, grind =] theorem nodeSlice_smul : nodeSlice (c • x) i = c • nodeSlice x i := by ext; rfl
@[simp, grind =] theorem nodeSlice_zero :
    nodeSlice (0 : EuclideanSpace ℝ (Fin N × Fin d)) i = 0 := by ext; rfl
@[simp, grind =] theorem nodeSlice_neg : nodeSlice (-x) i = -nodeSlice x i := by ext; rfl
@[simp, grind =] theorem nodeSlice_sum {ι : Type*} (s : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin N × Fin d)) :
    nodeSlice (∑ a ∈ s, g a) i = ∑ a ∈ s, nodeSlice (g a) i := by
  ext t; rw [nodeSlice_apply, euclidean_sum_apply, euclidean_sum_apply]; rfl

@[simp, grind =] theorem stackVec_add : stackVec (u + v) = stackVec u + stackVec v := by
  ext ⟨_, _⟩; rfl
@[simp, grind =] theorem stackVec_sub : stackVec (u - v) = stackVec u - stackVec v := by
  ext ⟨_, _⟩; rfl
@[simp, grind =] theorem stackVec_smul : stackVec (c • v) = c • stackVec v := by ext ⟨_, _⟩; rfl
@[simp, grind =] theorem stackVec_zero :
    stackVec (0 : Fin N → EuclideanSpace ℝ (Fin d)) = 0 := by ext ⟨_, _⟩; rfl
@[simp, grind =] theorem stackVec_neg : stackVec (-v) = -stackVec v := by ext ⟨_, _⟩; rfl

@[simp, grind =] theorem replicateVec_add (N : ℕ) :
    replicateVec N (z + w) = replicateVec N z + replicateVec N w := by ext ⟨_, _⟩; rfl
@[simp, grind =] theorem replicateVec_sub (N : ℕ) :
    replicateVec N (z - w) = replicateVec N z - replicateVec N w := by ext ⟨_, _⟩; rfl
@[simp, grind =] theorem replicateVec_smul (N : ℕ) :
    replicateVec N (c • z) = c • replicateVec N z := by ext ⟨_, _⟩; rfl
@[simp, grind =] theorem replicateVec_zero (N d : ℕ) :
    replicateVec N (0 : EuclideanSpace ℝ (Fin d)) = 0 := by ext ⟨_, _⟩; rfl
@[simp, grind =] theorem replicateVec_neg (N : ℕ) :
    replicateVec N (-z) = -replicateVec N z := by ext ⟨_, _⟩; rfl

/-- The Euclidean inner product on $\mathbb{R}^{N d}$ equals the sum of node-slice inner products.
-/
theorem inner_eq_sum_nodeSlice : ⟪x, y⟫ = ∑ j : Fin N, ⟪nodeSlice x j, nodeSlice y j⟫ := by
  simp only [PiLp.inner_apply, nodeSlice_apply]; exact Fintype.sum_prod_type _

/-- The squared norm on $\mathbb{R}^{N d}$ equals the sum of squared node-slice norms. -/
theorem norm_sq_eq_sum_nodeSlice : ‖x‖ ^ 2 = ∑ j : Fin N, ‖nodeSlice x j‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq]; exact inner_eq_sum_nodeSlice x x

/-- Squared norm of a replicated vector: $\|\mathbf{1}_N \otimes z\|^2 = N \|z\|^2$. -/
@[simp, grind =] theorem norm_replicateVec_sq (N : ℕ) :
    ‖replicateVec N z‖ ^ 2 = (N : ℝ) * ‖z‖ ^ 2 := by rw [norm_sq_eq_sum_nodeSlice]; simp

end SliceAlgebra

private def nodeSliceCLM (i : Fin N) :
    EuclideanSpace ℝ (Fin N × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ nodeSlice x i
      map_add' := fun x y ↦ nodeSlice_add x y i
      map_smul' := fun c x ↦ nodeSlice_smul c x i }

private lemma nodeSliceCLM_apply (i : Fin N) (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    nodeSliceCLM i x = nodeSlice x i := rfl

end StackedSpace

/-! ### 2. Global and Stacked Objectives, Smoothness, and Lower Boundedness -/

section Objectives

variable {N d : ℕ}

/-- Global sum-utility objective $f(x) = \sum_{i=1}^N f_i(x)$ over $\mathbb{R}^d$. -/
def globalObjective (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ i : Fin N, f i x

theorem globalObjective_def (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    globalObjective f = fun x ↦ ∑ i : Fin N, f i x := by rfl
@[simp, grind =] theorem globalObjective_apply (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : globalObjective f x = ∑ i : Fin N, f i x := by rfl

/-- Optimal objective value $f^* = \inf_{x \in \mathbb{R}^d} f(x)$ of the global objective. -/
def optValue (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := sInf (range (globalObjective f))

theorem optValue_def (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    optValue f = sInf (range (globalObjective f)) := by rfl

/-- Stacked separable network objective $\tilde{f}(\mathbf{x}) = \sum_{i=1}^N f_i(x_i)$ over
$\mathbb{R}^{N d}$. -/
def stackedObjective (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin N × Fin d)) : ℝ := ∑ i : Fin N, f i (nodeSlice x i)

theorem stackedObjective_def (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    stackedObjective f = fun x ↦ ∑ i : Fin N, f i (nodeSlice x i) := by rfl
@[simp, grind =] theorem stackedObjective_apply (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    stackedObjective f x = ∑ i : Fin N, f i (nodeSlice x i) := by rfl
@[grind =] theorem stackedObjective_stackVec (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    stackedObjective f (stackVec v) = ∑ i : Fin N, f i (v i) := by simp

/-- Evaluating $\tilde{f}$ on $\mathbf{1}_N \otimes x$ recovers the global objective $f(x)$. -/
@[grind =] theorem stackedObjective_replicateVec (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    stackedObjective f (replicateVec N x) = globalObjective f x := by simp

/-- Smoothness of local objectives: each $f_i : \mathbb{R}^d \to \mathbb{R}$ is differentiable
with $M_i$-Lipschitz gradient ($M_i \ge 0$). -/
@[expose] def IsSmoothLocalObjectives (M : Fin N → ℝ)
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ i : Fin N, TauCeti.HasLipschitzGrad (M i) (f i) (gradient (f i))

theorem isSmoothLocalObjectives_def (M : Fin N → ℝ) (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSmoothLocalObjectives M f =
      ∀ i : Fin N, TauCeti.HasLipschitzGrad (M i) (f i) (gradient (f i)) := by rfl

section SmoothProps

variable {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}

@[simp, grind =] theorem isSmoothLocalObjectives_iff :
    IsSmoothLocalObjectives M f ↔
      ∀ i : Fin N, TauCeti.HasLipschitzGrad (M i) (f i) (gradient (f i)) := Iff.rfl

/-- Characterization of `IsSmoothLocalObjectives` via $0 \le M_i$, differentiability of $f_i$, and
$M_i$-Lipschitz continuity of $\nabla f_i$. -/
theorem isSmoothLocalObjectives_iff_lipschitz :
    IsSmoothLocalObjectives M f ↔
      ∀ i : Fin N, 0 ≤ M i ∧ Differentiable ℝ (f i) ∧
        ∀ x y : EuclideanSpace ℝ (Fin d), ‖gradient (f i) x - gradient (f i) y‖ ≤ M i * ‖x - y‖ :=
  forall_congr' fun _ ↦ PaperLib.Optimization.hasLipschitzGrad_gradient_iff

namespace IsSmoothLocalObjectives

/-- Each local smoothness constant $M_i$ is nonnegative. -/
theorem nonneg (hf : IsSmoothLocalObjectives M f) (i : Fin N) : 0 ≤ M i := (hf i).nonneg
/-- Each local objective $f_i$ is everywhere Fréchet differentiable. -/
theorem differentiable (hf : IsSmoothLocalObjectives M f) (i : Fin N) : Differentiable ℝ (f i) :=
  PaperLib.Optimization.HasLipschitzGrad.differentiable (hf i)
/-- Each local gradient $\nabla f_i$ is $M_i$-Lipschitz. -/
theorem lipschitz (hf : IsSmoothLocalObjectives M f) (i : Fin N) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (f i) x - gradient (f i) y‖ ≤ M i * ‖x - y‖ := (hf i).lipschitz x y

end IsSmoothLocalObjectives

end SmoothProps

/-- Maximum smoothness constant $\bar{M} = \max_{i} M_i$ across a nonempty $N$-node network. -/
def maxSmoothness [NeZero N] (M : Fin N → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty M

theorem maxSmoothness_def [NeZero N] (M : Fin N → ℝ) :
    maxSmoothness M = Finset.univ.sup' Finset.univ_nonempty M := by rfl

/-- Every node's smoothness constant $M_i$ is bounded above by $\bar{M}$. -/
theorem le_maxSmoothness [NeZero N] (M : Fin N → ℝ) (i : Fin N) : M i ≤ maxSmoothness M :=
  Finset.le_sup' M (Finset.mem_univ i)

/-- Under local smoothness, the network maximum smoothness constant $\bar{M}$ is nonnegative. -/
theorem maxSmoothness_nonneg [NeZero N] {M : Fin N → ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f) :
    0 ≤ maxSmoothness M := (hf.nonneg 0).trans (le_maxSmoothness M 0)

private lemma hasGradientAt_comp_nodeSlice (g : EuclideanSpace ℝ (Fin d) → ℝ)
    {x : EuclideanSpace ℝ (Fin N × Fin d)} (i : Fin N)
    (hg : DifferentiableAt ℝ g (nodeSlice x i)) :
    HasGradientAt (fun y ↦ g (nodeSlice y i))
      (stackVec (Pi.single i (gradient g (nodeSlice x i)))) x := by
  classical
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasGradientAt_iff_hasFDerivAt.mp hg.hasGradientAt).comp x
    (nodeSliceCLM i).hasFDerivAt).congr_fderiv ?_
  ext v; simp only [ContinuousLinearMap.comp_apply, toDual_apply_apply, nodeSliceCLM_apply]
  rw [inner_eq_sum_nodeSlice, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

section ObjectiveGradients

variable {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Differentiability of $\tilde{f}$ when every local objective is differentiable at its slice. -/
theorem differentiableAt_stackedObjective {x : EuclideanSpace ℝ (Fin N × Fin d)}
    (hd : ∀ i : Fin N, DifferentiableAt ℝ (f i) (nodeSlice x i)) :
    DifferentiableAt ℝ (stackedObjective f) x := by
  rw [stackedObjective_def]
  exact DifferentiableAt.fun_sum fun i _ ↦
    (hasGradientAt_comp_nodeSlice (f i) i (hd i)).differentiableAt

/-- Global differentiability of $\tilde{f}$ from differentiability of all local objectives. -/
theorem differentiable_stackedObjective (hd : ∀ i : Fin N, Differentiable ℝ (f i)) :
    Differentiable ℝ (stackedObjective f) :=
  fun x ↦ differentiableAt_stackedObjective fun i ↦ hd i (nodeSlice x i)

/-- The gradient of $\tilde{f}(\mathbf{x}) = \sum_{i=1}^N f_i(x_i)$ is the stacked vector of local
gradients $(\nabla f_1(x_1), \dots, \nabla f_N(x_N))$. -/
theorem gradient_stackedObjective {x : EuclideanSpace ℝ (Fin N × Fin d)}
    (hd : ∀ i : Fin N, DifferentiableAt ℝ (f i) (nodeSlice x i)) :
    gradient (stackedObjective f) x = stackVec fun i ↦ gradient (f i) (nodeSlice x i) := by
  classical
  have hsum : ∀ i, gradient (fun y ↦ f i (nodeSlice y i)) x =
      stackVec (Pi.single i (gradient (f i) (nodeSlice x i))) :=
    fun i ↦ (hasGradientAt_comp_nodeSlice (f i) i (hd i)).gradient
  have hd' : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin N × Fin d) ↦ f i (nodeSlice y i)) x :=
    fun i _ ↦ (hasGradientAt_comp_nodeSlice (f i) i (hd i)).differentiableAt
  rw [stackedObjective_def,
    PaperLib.Optimization.gradient_sum Finset.univ
      (fun i y ↦ f i (nodeSlice y i)) hd']
  refine ext_nodeSlice fun j ↦ ?_
  rw [nodeSlice_sum, nodeSlice_stackVec, Finset.sum_eq_single j]
  · rw [hsum j, nodeSlice_stackVec, Pi.single_eq_same]
  · intro i _ hij; rw [hsum i, nodeSlice_stackVec, Pi.single_eq_of_ne hij.symm]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Node slice of the stacked objective gradient: $(\nabla \tilde{f}(\mathbf{x}))_i =
\nabla f_i(x_i)$. -/
theorem nodeSlice_gradient_stackedObjective {x : EuclideanSpace ℝ (Fin N × Fin d)}
    (hd : ∀ j : Fin N, DifferentiableAt ℝ (f j) (nodeSlice x j)) (i : Fin N) :
    nodeSlice (gradient (stackedObjective f) x) i = gradient (f i) (nodeSlice x i) := by
  rw [gradient_stackedObjective hd, nodeSlice_stackVec]

/-- Gradient of the global objective: $\nabla f(x) = \sum_{i=1}^N \nabla f_i(x)$. -/
theorem gradient_globalObjective {x : EuclideanSpace ℝ (Fin d)}
    (hd : ∀ i : Fin N, DifferentiableAt ℝ (f i) x) :
    gradient (globalObjective f) x = ∑ i : Fin N, gradient (f i) x := by
  rw [globalObjective_def]
  exact PaperLib.Optimization.gradient_sum Finset.univ f fun i _ ↦ hd i

/-- If each $f_i$ is $M_i$-smooth on a nonempty $N$-node network, then $\tilde{f}$ is
$\bar{M}$-smooth with $\bar{M} = \max_i M_i$. -/
theorem hasLipschitzGrad_stackedObjective [NeZero N] {M : Fin N → ℝ}
    (hf : IsSmoothLocalObjectives M f) :
    TauCeti.HasLipschitzGrad (maxSmoothness M) (stackedObjective f)
      (gradient (stackedObjective f)) := by
  rw [PaperLib.Optimization.hasLipschitzGrad_gradient_iff]
  have hMbar : 0 ≤ maxSmoothness M := maxSmoothness_nonneg hf
  refine ⟨hMbar, differentiable_stackedObjective hf.differentiable, fun x y ↦ ?_⟩
  have hx : ∀ j, DifferentiableAt ℝ (f j) (nodeSlice x j) := fun j ↦ hf.differentiable j _
  have hy : ∀ j, DifferentiableAt ℝ (f j) (nodeSlice y j) := fun j ↦ hf.differentiable j _
  refine nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hMbar (norm_nonneg _)) ?_
  rw [← sq, ← sq]
  calc ‖gradient (stackedObjective f) x - gradient (stackedObjective f) y‖ ^ 2
      = ∑ i, ‖nodeSlice (gradient (stackedObjective f) x - gradient (stackedObjective f) y) i‖ ^ 2
          := norm_sq_eq_sum_nodeSlice _
    _ = ∑ i, ‖gradient (f i) (nodeSlice x i) - gradient (f i) (nodeSlice y i)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [nodeSlice_sub, nodeSlice_gradient_stackedObjective hx i,
          nodeSlice_gradient_stackedObjective hy i]
    _ ≤ ∑ i, (maxSmoothness M * ‖nodeSlice (x - y) i‖) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        rw [nodeSlice_sub]
        exact (hf.lipschitz i _ _).trans
          (mul_le_mul_of_nonneg_right (le_maxSmoothness M i) (norm_nonneg _))
    _ = (maxSmoothness M * ‖x - y‖) ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum, ← norm_sq_eq_sum_nodeSlice]

end ObjectiveGradients

/-- Global objective lower boundedness: $f(x)$ is bounded below over $x \in \mathbb{R}^d$. -/
@[expose] def IsLowerBoundedGlobal (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  BddBelow (range (globalObjective f))

theorem isLowerBoundedGlobal_def (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLowerBoundedGlobal f = BddBelow (range (globalObjective f)) := by rfl
@[simp, grind =] theorem isLowerBoundedGlobal_iff {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsLowerBoundedGlobal f ↔ BddBelow (range (globalObjective f)) := Iff.rfl

/-- Under lower boundedness, $f^* \le f(x)$ for every $x \in \mathbb{R}^d$. -/
theorem optValue_le_globalObjective {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hbdd : IsLowerBoundedGlobal f) (x : EuclideanSpace ℝ (Fin d)) :
    optValue f ≤ globalObjective f x := csInf_le hbdd (mem_range_self x)

/-- Under lower boundedness, the suboptimality gap $f(x) - f^*$ is nonnegative everywhere. -/
theorem globalObjective_sub_optValue_nonneg {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hbdd : IsLowerBoundedGlobal f) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ globalObjective f x - optValue f := sub_nonneg.mpr (optValue_le_globalObjective hbdd x)

end Objectives

/-! ### 3. Consensus Subspace, Projections, Laplacians, Pseudoinverse, and Spectral Bounds -/

section Consensus

variable {N d : ℕ}

private lemma isHermitian_iff_isSymm_real {ι : Type*} {A : Matrix ι ι ℝ} :
    A.IsHermitian ↔ A.IsSymm := by
  rw [Matrix.IsHermitian, Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Node-wise consensus average $\bar{x} = \frac{1}{N} \sum_{i=1}^N x_i \in \mathbb{R}^d$. -/
def consensusAvg (x : EuclideanSpace ℝ (Fin N × Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, nodeSlice x i

theorem consensusAvg_def (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    consensusAvg x = (N : ℝ)⁻¹ • ∑ i : Fin N, nodeSlice x i := by rfl
@[simp, grind =] theorem consensusAvg_add (x y : EuclideanSpace ℝ (Fin N × Fin d)) :
    consensusAvg (x + y) = consensusAvg x + consensusAvg y := by
  simp [consensusAvg_def, Finset.sum_add_distrib, smul_add]
@[simp, grind =] theorem consensusAvg_sub (x y : EuclideanSpace ℝ (Fin N × Fin d)) :
    consensusAvg (x - y) = consensusAvg x - consensusAvg y := by
  simp [consensusAvg_def, Finset.sum_sub_distrib, smul_sub]
@[simp, grind =] theorem consensusAvg_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    consensusAvg (c • x) = c • consensusAvg x := by
  rw [consensusAvg_def, consensusAvg_def]; simp_rw [nodeSlice_smul, ← Finset.smul_sum, smul_comm c]
@[simp, grind =] theorem consensusAvg_zero (N d : ℕ) :
    consensusAvg (0 : EuclideanSpace ℝ (Fin N × Fin d)) = 0 := by simp [consensusAvg_def]
@[simp, grind =] theorem consensusAvg_neg (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    consensusAvg (-x) = -consensusAvg x := by simp [consensusAvg_def]
@[simp, grind =] theorem consensusAvg_replicateVec [NeZero N] (x : EuclideanSpace ℝ (Fin d)) :
    consensusAvg (replicateVec N x) = x := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [consensusAvg_def]
  simp only [nodeSlice_replicateVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN, one_smul]

/-- Consensus subspace $\mathcal{S} = \{\mathbf{x} \in \mathbb{R}^{N d} \mid x_1 = \dots = x_N\}$.
-/
def consensusSubspace (N d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin N × Fin d)) where
  carrier := {x | ∀ i j : Fin N, nodeSlice x i = nodeSlice x j}
  add_mem' hx hy i j := by simp [hx i j, hy i j]
  zero_mem' _ _ := by simp
  smul_mem' _ _ hx i j := by simp [hx i j]

@[simp, grind =] theorem mem_consensusSubspace_iff {x : EuclideanSpace ℝ (Fin N × Fin d)} :
    x ∈ consensusSubspace N d ↔ ∀ i j : Fin N, nodeSlice x i = nodeSlice x j := Iff.rfl
/-- Every replicated vector $\mathbf{1}_N \otimes y$ belongs to $\mathcal{S}$. -/
theorem replicateVec_mem_consensusSubspace (N : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    replicateVec N y ∈ consensusSubspace N d := by simp

/-- On a nonempty network, $\mathbf{x} \in \mathcal{S}$ iff $\mathbf{x} = \mathbf{1}_N \otimes
\bar{x}$. -/
theorem mem_consensusSubspace_iff_eq_replicateVec [NeZero N]
    {x : EuclideanSpace ℝ (Fin N × Fin d)} :
    x ∈ consensusSubspace N d ↔ x = replicateVec N (consensusAvg x) := by
  refine ⟨fun hx ↦ ext_nodeSlice fun i ↦ ?_, fun hx ↦ hx ▸ replicateVec_mem_consensusSubspace N _⟩
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum : ∑ j : Fin N, nodeSlice x j = ∑ _j : Fin N, nodeSlice x i :=
    Finset.sum_congr rfl fun j _ ↦ hx j i
  rw [nodeSlice_replicateVec, consensusAvg_def, hsum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN, one_smul]

/-- Orthogonal complement characterization: $\mathcal{S}^\perp = \{\mathbf{x} \mid \sum_{i=1}^N x_i
= 0\}$. -/
theorem mem_orthogonal_consensusSubspace_iff {x : EuclideanSpace ℝ (Fin N × Fin d)} :
    x ∈ (consensusSubspace N d)ᗮ ↔ ∑ i : Fin N, nodeSlice x i = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun hx ↦ ?_, fun hsum u hu ↦ ?_⟩
  · have h0 := hx (replicateVec N (∑ i, nodeSlice x i)) (replicateVec_mem_consensusSubspace N _)
    rw [inner_eq_sum_nodeSlice] at h0
    simpa only [nodeSlice_replicateVec, ← inner_sum, real_inner_self_eq_norm_sq, sq_eq_zero_iff,
      norm_eq_zero] using h0
  · by_cases hN : N = 0
    · subst hN; rw [inner_eq_sum_nodeSlice]; simp
    · have : NeZero N := ⟨hN⟩
      rw [mem_consensusSubspace_iff_eq_replicateVec.mp hu, inner_eq_sum_nodeSlice]
      simp [← inner_sum, hsum]

/-- Consensus averaging matrix $\mathbf{J} = (\frac{1}{N} \mathbf{1}_N \mathbf{1}_N^\top) \otimes
\mathbf{I}_d$. -/
def projJ (N d : ℕ) : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ :=
  ((N : ℝ)⁻¹ • Matrix.of (fun _ _ : Fin N ↦ (1 : ℝ))) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)

theorem projJ_def (N d : ℕ) :
    projJ N d =
      ((N : ℝ)⁻¹ • Matrix.of (fun _ _ : Fin N ↦ (1 : ℝ))) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rfl

/-- Disagreement projection matrix $\mathbf{K} = \mathbf{I}_{N d} - \mathbf{J}$. -/
def projK (N d : ℕ) : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ := 1 - projJ N d

theorem projK_def (N d : ℕ) : projK N d = 1 - projJ N d := by rfl
theorem projJ_apply (N d : ℕ) (p q : Fin N × Fin d) :
    projJ N d p q = if p.2 = q.2 then (N : ℝ)⁻¹ else 0 := by
  rcases p with ⟨i, t⟩; rcases q with ⟨j, s⟩; simp [projJ_def, Matrix.one_apply]

/-- Symmetry of $\mathbf{J}$. -/
theorem projJ_isSymm (N d : ℕ) : (projJ N d).IsSymm := by ext p q; simp [projJ_apply, eq_comm]
/-- Symmetry of $\mathbf{K}$. -/
theorem projK_isSymm (N d : ℕ) : (projK N d).IsSymm :=
  projK_def N d ▸ Matrix.isSymm_one.sub (projJ_isSymm N d)
theorem projJ_isHermitian (N d : ℕ) : (projJ N d).IsHermitian :=
  isHermitian_iff_isSymm_real.mpr (projJ_isSymm N d)
theorem projK_isHermitian (N d : ℕ) : (projK N d).IsHermitian :=
  isHermitian_iff_isSymm_real.mpr (projK_isSymm N d)

/-- Idempotency of $\mathbf{J}$: $\mathbf{J}^2 = \mathbf{J}$. -/
@[simp, grind =] theorem projJ_mul_projJ (N d : ℕ) [NeZero N] :
    projJ N d * projJ N d = projJ N d := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [projJ_def, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  congr 1; ext i j; simp [Matrix.mul_apply, ← mul_assoc, mul_inv_cancel₀ hN]

/-- Idempotency of $\mathbf{K}$: $\mathbf{K}^2 = \mathbf{K}$. -/
@[simp, grind =] theorem projK_mul_projK (N d : ℕ) [NeZero N] :
    projK N d * projK N d = projK N d := by
  rw [projK_def, mul_sub, sub_mul, sub_mul, one_mul, mul_one, one_mul, projJ_mul_projJ, sub_self,
    sub_zero]

/-- Orthogonality $\mathbf{J} \mathbf{K} = 0$. -/
@[simp, grind =] theorem projJ_mul_projK (N d : ℕ) [NeZero N] : projJ N d * projK N d = 0 := by
  rw [projK_def, mul_sub, mul_one, projJ_mul_projJ, sub_self]

/-- Orthogonality $\mathbf{K} \mathbf{J} = 0$. -/
@[simp, grind =] theorem projK_mul_projJ (N d : ℕ) [NeZero N] : projK N d * projJ N d = 0 := by
  rw [projK_def, sub_mul, one_mul, projJ_mul_projJ, sub_self]

/-- Positive semidefiniteness of $\mathbf{J}$. -/
theorem projJ_posSemidef (N d : ℕ) [NeZero N] : (projJ N d).PosSemidef := by
  have hsq : (projJ N d)ᴴ * projJ N d = projJ N d := by
    rw [(projJ_isHermitian N d).eq, projJ_mul_projJ]
  exact hsq ▸ Matrix.posSemidef_conjTranspose_mul_self (projJ N d)

/-- Positive semidefiniteness of $\mathbf{K}$. -/
theorem projK_posSemidef (N d : ℕ) [NeZero N] : (projK N d).PosSemidef := by
  have hsq : (projK N d)ᴴ * projK N d = projK N d := by
    rw [(projK_isHermitian N d).eq, projK_mul_projK]
  exact hsq ▸ Matrix.posSemidef_conjTranspose_mul_self (projK N d)

section ProjAction

variable (x y : EuclideanSpace ℝ (Fin N × Fin d))

/-- Action of $\mathbf{J}$: $\mathbf{J}\mathbf{x} = \mathbf{1}_N \otimes \bar{x}$. -/
theorem projJ_toEuclideanLin_apply :
    (projJ N d).toEuclideanLin x = replicateVec N (consensusAvg x) := by
  ext ⟨i, t⟩
  rw [replicateVec_apply, consensusAvg_def, PiLp.smul_apply, smul_eq_mul, euclidean_sum_apply]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, projJ_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
    nodeSlice_apply]

/-- Action of $\mathbf{K}$: $\mathbf{K}\mathbf{x} = \mathbf{x} - \mathbf{J}\mathbf{x}$. -/
theorem projK_toEuclideanLin_eq_sub :
    (projK N d).toEuclideanLin x = x - (projJ N d).toEuclideanLin x := by simp [projK_def]

/-- Null space characterization: $\mathbf{K}\mathbf{x} = 0 \iff \mathbf{x} \in \mathcal{S}$. -/
@[simp, grind =] theorem projK_toEuclideanLin_eq_zero_iff [NeZero N]
    {z : EuclideanSpace ℝ (Fin N × Fin d)} :
    (projK N d).toEuclideanLin z = 0 ↔ z ∈ consensusSubspace N d := by
  rw [projK_toEuclideanLin_eq_sub, sub_eq_zero, projJ_toEuclideanLin_apply,
    mem_consensusSubspace_iff_eq_replicateVec]

/-- The Euclidean kernel of $\mathbf{K}$ is $\mathcal{S}$. -/
theorem ker_projK_toEuclideanLin (N d : ℕ) [NeZero N] :
    LinearMap.ker (projK N d).toEuclideanLin = consensusSubspace N d := by
  ext z; exact projK_toEuclideanLin_eq_zero_iff

/-- Fixed-point characterization: $\mathbf{K}\mathbf{z} = \mathbf{z} \iff \mathbf{z} \in
\mathcal{S}^\perp$. -/
theorem projK_toEuclideanLin_eq_self_iff [NeZero N] {z : EuclideanSpace ℝ (Fin N × Fin d)} :
    (projK N d).toEuclideanLin z = z ↔ z ∈ (consensusSubspace N d)ᗮ := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [projK_toEuclideanLin_eq_sub, sub_eq_self, projJ_toEuclideanLin_apply,
    mem_orthogonal_consensusSubspace_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [consensusAvg_def, h]⟩
  have h0 : consensusAvg z = 0 := by simpa using congrArg (fun v ↦ nodeSlice v 0) h
  simpa [consensusAvg_def, inv_eq_zero, hN] using h0

/-- Orthogonality $\langle \mathbf{J}\mathbf{x}, \mathbf{K}\mathbf{y} \rangle = 0$. -/
theorem inner_projJ_projK [NeZero N] :
    ⟪(projJ N d).toEuclideanLin x, (projK N d).toEuclideanLin y⟫ = 0 := by
  have hsymm : (projJ N d).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (projJ_isHermitian N d)
  rw [hsymm x _, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, projJ_mul_projK]; simp

/-- Pythagorean decomposition $\|\mathbf{x}\|^2 = \|\mathbf{J}\mathbf{x}\|^2 +
\|\mathbf{K}\mathbf{x}\|^2$. -/
theorem norm_sq_eq_projJ_add_projK [NeZero N] :
    ‖x‖ ^ 2 = ‖(projJ N d).toEuclideanLin x‖ ^ 2 + ‖(projK N d).toEuclideanLin x‖ ^ 2 := by
  have hdecomp : x = (projJ N d).toEuclideanLin x + (projK N d).toEuclideanLin x := by
    rw [projK_toEuclideanLin_eq_sub, add_sub_cancel]
  conv_lhs => rw [hdecomp]
  rw [norm_add_sq_real, inner_projJ_projK, mul_zero, add_zero]

/-- Nonexpansiveness of $\mathbf{J}$: $\|\mathbf{J}\mathbf{x}\| \le \|\mathbf{x}\|$. -/
theorem norm_projJ_le [NeZero N] : ‖(projJ N d).toEuclideanLin x‖ ≤ ‖x‖ := by
  refine nonneg_le_nonneg_of_sq_le_sq (norm_nonneg x) ?_
  rw [← sq, ← sq]; linarith [norm_sq_eq_projJ_add_projK x, sq_nonneg ‖(projK N d).toEuclideanLin x‖]

/-- Nonexpansiveness of $\mathbf{K}$: $\|\mathbf{K}\mathbf{x}\| \le \|\mathbf{x}\|$. -/
theorem norm_projK_le [NeZero N] : ‖(projK N d).toEuclideanLin x‖ ≤ ‖x‖ := by
  refine nonneg_le_nonneg_of_sq_le_sq (norm_nonneg x) ?_
  rw [← sq, ← sq]; linarith [norm_sq_eq_projJ_add_projK x, sq_nonneg ‖(projJ N d).toEuclideanLin x‖]

/-- $\|\mathbf{J}\mathbf{x}\|^2 = \frac{1}{N} \|\sum_{i=1}^N x_i\|^2$. -/
theorem norm_projJ_sq [NeZero N] :
    ‖(projJ N d).toEuclideanLin x‖ ^ 2 = (N : ℝ)⁻¹ * ‖∑ i : Fin N, nodeSlice x i‖ ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [projJ_toEuclideanLin_apply, norm_replicateVec_sq, consensusAvg_def, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)), mul_pow, inv_pow]
  field_simp [hN]

end ProjAction

/-- $\|\mathbf{J} \nabla \tilde{f}(\mathbf{x})\|^2 = \frac{1}{N} \|\sum_{i=1}^N
\nabla f_i(x_i)\|^2$. -/
theorem norm_projJ_gradient_stackedObjective_sq [NeZero N]
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin N × Fin d)}
    (hd : ∀ i : Fin N, DifferentiableAt ℝ (f i) (nodeSlice x i)) :
    ‖(projJ N d).toEuclideanLin (gradient (stackedObjective f) x)‖ ^ 2 =
      (N : ℝ)⁻¹ * ‖∑ i : Fin N, gradient (f i) (nodeSlice x i)‖ ^ 2 := by
  rw [norm_projJ_sq]; congr 3
  exact Finset.sum_congr rfl fun i _ ↦ nodeSlice_gradient_stackedObjective hd i

/-- $\|\mathbf{J} \nabla \tilde{f}(\mathbf{1}_N \otimes y)\|^2 = \frac{1}{N} \|\nabla f(y)\|^2$. -/
theorem norm_projJ_gradient_stackedObjective_replicateVec_sq [NeZero N]
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hd : ∀ i : Fin N, DifferentiableAt ℝ (f i) y) :
    ‖(projJ N d).toEuclideanLin (gradient (stackedObjective f) (replicateVec N y))‖ ^ 2 =
      (N : ℝ)⁻¹ * ‖gradient (globalObjective f) y‖ ^ 2 := by
  have hd_rep : ∀ i : Fin N, DifferentiableAt ℝ (f i) (nodeSlice (replicateVec N y) i) := by
    simpa using hd
  rw [norm_projJ_gradient_stackedObjective_sq hd_rep, gradient_globalObjective hd]; simp

/-- Quadratic form $\|\mathbf{x}\|_{\mathbf{A}}^2 = \langle \mathbf{x}, \mathbf{A}\mathbf{x}
\rangle$. -/
@[expose] def quadFormNormSq (A : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin N × Fin d)) : ℝ := ⟪x, A.toEuclideanLin x⟫

theorem quadFormNormSq_def (A : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    quadFormNormSq A x = ⟪x, A.toEuclideanLin x⟫ := by rfl

section QuadFormProps

variable (A B : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (x : EuclideanSpace ℝ (Fin N × Fin d))

@[simp, grind =] theorem quadFormNormSq_zero_left :
    quadFormNormSq (0 : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) x = 0 := by
  simp [quadFormNormSq_def]
@[simp, grind =] theorem quadFormNormSq_zero_right : quadFormNormSq A 0 = 0 := by
  simp [quadFormNormSq_def]
@[simp, grind =] theorem quadFormNormSq_one :
    quadFormNormSq (1 : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) x = ‖x‖ ^ 2 := by
  simp [quadFormNormSq_def]
theorem quadFormNormSq_add_left :
    quadFormNormSq (A + B) x = quadFormNormSq A x + quadFormNormSq B x := by
  simp [quadFormNormSq_def, inner_add_right]
theorem quadFormNormSq_sub_left :
    quadFormNormSq (A - B) x = quadFormNormSq A x - quadFormNormSq B x := by
  simp [quadFormNormSq_def, inner_sub_right]
theorem quadFormNormSq_smul_left (c : ℝ) : quadFormNormSq (c • A) x = c * quadFormNormSq A x := by
  simp [quadFormNormSq_def, real_inner_smul_right]

end QuadFormProps

/-- For symmetric $\mathbf{A}$, $\|\mathbf{x}\|_{\mathbf{A}^2}^2 = \|\mathbf{A}\mathbf{x}\|^2$. -/
theorem quadFormNormSq_mul_self_of_isSymm {M : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ}
    (hM : M.IsSymm) (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    quadFormNormSq (M * M) x = ‖M.toEuclideanLin x‖ ^ 2 := by
  have hsymm : M.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_iff_isSymm_real.mpr hM)
  rw [quadFormNormSq_def, Matrix.toLpLin_mul_same, LinearMap.comp_apply, ← hsymm x _,
    real_inner_self_eq_norm_sq]

/-- For positive-semidefinite $\mathbf{A}$, $\|\mathbf{x}\|_{\mathbf{A}}^2 \ge 0$. -/
theorem quadFormNormSq_nonneg {M : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hM : M.PosSemidef)
    (x : EuclideanSpace ℝ (Fin N × Fin d)) : 0 ≤ quadFormNormSq M x := by
  rw [quadFormNormSq_def, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
  simpa using hM.dotProduct_mulVec_nonneg x.ofLp

/-- For positive-semidefinite $\mathbf{A}$, $\|\mathbf{x}\|_{\mathbf{A}}^2 = 0 \iff
\mathbf{A}\mathbf{x} = 0$. -/
theorem quadFormNormSq_eq_zero_iff {M : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ}
    (hM : M.PosSemidef) {z : EuclideanSpace ℝ (Fin N × Fin d)} :
    quadFormNormSq M z = 0 ↔ M.toEuclideanLin z = 0 := by
  rw [quadFormNormSq_def, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct,
    Matrix.toLpLin_apply, ← WithLp.ofLp_eq_zero]
  simpa using hM.dotProduct_mulVec_zero_iff (x := z.ofLp)

/-- Disagreement seminorm identity: $\|\mathbf{x}\|_{\mathbf{K}}^2 = \|\mathbf{K}\mathbf{x}\|^2$. -/
@[simp, grind =] theorem quadFormNormSq_projK [NeZero N] (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    quadFormNormSq (projK N d) x = ‖(projK N d).toEuclideanLin x‖ ^ 2 := by
  rw [← quadFormNormSq_mul_self_of_isSymm (projK_isSymm N d) x, projK_mul_projK]

/-- Consensus-error seminorm identity: $\|\mathbf{x}\|_{\mathbf{K}}^2 =
\|\mathbf{x} - \mathbf{J}\mathbf{x}\|^2$. -/
theorem quadFormNormSq_projK_eq_norm_sub_sq [NeZero N] (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    quadFormNormSq (projK N d) x = ‖x - (projJ N d).toEuclideanLin x‖ ^ 2 := by
  rw [quadFormNormSq_projK, projK_toEuclideanLin_eq_sub]

/-- Consensus Laplacian property: $\mathbf{L} \in \mathbb{S}^{N d}$ is positive semidefinite and
has Euclidean null space equal to $\mathcal{S}$. -/
@[expose] def IsConsensusLaplacian (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) : Prop :=
  L.PosSemidef ∧ LinearMap.ker L.toEuclideanLin = consensusSubspace N d

theorem isConsensusLaplacian_def (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) :
    IsConsensusLaplacian L =
      (L.PosSemidef ∧ LinearMap.ker L.toEuclideanLin = consensusSubspace N d) := by rfl
@[grind =] theorem isConsensusLaplacian_iff
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} :
    IsConsensusLaplacian L ↔
      L.PosSemidef ∧ LinearMap.ker L.toEuclideanLin = consensusSubspace N d := Iff.rfl

/-- Canonical non-vacuity witness: on any nonempty network, $\mathbf{K}$ is a consensus Laplacian.
-/
theorem isConsensusLaplacian_projK (N d : ℕ) [NeZero N] : IsConsensusLaplacian (projK N d) :=
  ⟨projK_posSemidef N d, ker_projK_toEuclideanLin N d⟩

namespace IsConsensusLaplacian

variable {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ}

theorem posSemidef (hL : IsConsensusLaplacian L) : L.PosSemidef := hL.1
theorem ker_eq (hL : IsConsensusLaplacian L) :
    LinearMap.ker L.toEuclideanLin = consensusSubspace N d := hL.2
theorem isHermitian (hL : IsConsensusLaplacian L) : L.IsHermitian := hL.1.isHermitian
/-- Every consensus Laplacian $\mathbf{L}$ is symmetric. -/
theorem isSymm (hL : IsConsensusLaplacian L) : L.IsSymm :=
  isHermitian_iff_isSymm_real.mp hL.isHermitian
theorem isSymmetric_toEuclideanLin (hL : IsConsensusLaplacian L) :
    L.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hL.isHermitian
theorem toEuclideanLin_eq_zero_iff (hL : IsConsensusLaplacian L)
    {x : EuclideanSpace ℝ (Fin N × Fin d)} :
    L.toEuclideanLin x = 0 ↔ x ∈ consensusSubspace N d := by rw [← hL.ker_eq, LinearMap.mem_ker]

/-- Annihilation $\mathbf{L}\mathbf{J} = 0$. -/
@[simp, grind =] theorem mul_projJ (hL : IsConsensusLaplacian L) :
    L * projJ N d = 0 := by
  apply Matrix.toEuclideanLin.injective; refine LinearMap.ext fun x ↦ ?_
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, map_zero, LinearMap.zero_apply,
    projJ_toEuclideanLin_apply]
  exact hL.toEuclideanLin_eq_zero_iff.mpr (replicateVec_mem_consensusSubspace N _)

/-- Annihilation $\mathbf{J}\mathbf{L} = 0$. -/
@[simp, grind =] theorem projJ_mul (hL : IsConsensusLaplacian L) :
    projJ N d * L = 0 := by
  rw [← Matrix.transpose_inj, Matrix.transpose_mul, hL.isSymm.eq, (projJ_isSymm N d).eq,
    hL.mul_projJ, Matrix.transpose_zero]

/-- Absorption $\mathbf{L}\mathbf{K} = \mathbf{L}$. -/
@[simp, grind =] theorem mul_projK (hL : IsConsensusLaplacian L) :
    L * projK N d = L := by rw [projK_def, mul_sub, mul_one, hL.mul_projJ, sub_zero]

/-- Absorption $\mathbf{K}\mathbf{L} = \mathbf{L}$. -/
@[simp, grind =] theorem projK_mul (hL : IsConsensusLaplacian L) :
    projK N d * L = L := by rw [projK_def, sub_mul, one_mul, hL.projJ_mul, sub_zero]

/-- The square root $\mathbf{L}^{1/2}$ (`CFC.sqrt L`) has null space $\mathcal{S}$. -/
theorem sqrt_toEuclideanLin_eq_zero_iff (hL : IsConsensusLaplacian L)
    {x : EuclideanSpace ℝ (Fin N × Fin d)} :
    (CFC.sqrt L).toEuclideanLin x = 0 ↔ x ∈ consensusSubspace N d := by
  have hsqrt_psd : (CFC.sqrt L).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg L)
  have hsqrt_symm : (CFC.sqrt L).IsSymm := isHermitian_iff_isSymm_real.mp hsqrt_psd.isHermitian
  have hnorm : ‖(CFC.sqrt L).toEuclideanLin x‖ ^ 2 = quadFormNormSq L x := by
    rw [← quadFormNormSq_mul_self_of_isSymm hsqrt_symm x,
      CFC.sqrt_mul_sqrt_self L hL.posSemidef.nonneg]
  rw [← norm_eq_zero, ← sq_eq_zero_iff, hnorm, quadFormNormSq_eq_zero_iff hL.posSemidef,
    hL.toEuclideanLin_eq_zero_iff]

/-- Image of $\{\mathbf{x} \mid \mathbf{L}^{1/2}\mathbf{x} = 0\}$ under $\tilde{f}$ equals the
range of $f$. -/
theorem stackedObjective_image_sqrt_ker_eq_range [NeZero N] (hL : IsConsensusLaplacian L)
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    stackedObjective f '' {x | (CFC.sqrt L).toEuclideanLin x = 0} = range (globalObjective f) := by
  ext r
  simp only [mem_image, Set.mem_ofPred_eq, hL.sqrt_toEuclideanLin_eq_zero_iff,
    mem_consensusSubspace_iff_eq_replicateVec, mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨consensusAvg x, ?_⟩; conv_rhs => rw [hx, stackedObjective_replicateVec]
  · rintro ⟨y, rfl⟩; exact ⟨replicateVec N y, by simp, stackedObjective_replicateVec f y⟩

/-- Equivalence of optimal values: $\inf \{\tilde{f}(\mathbf{x}) \mid \mathbf{L}^{1/2}\mathbf{x} =
0\} = f^*$. -/
theorem sInf_stackedObjective_sqrt_eq_optValue [NeZero N] (hL : IsConsensusLaplacian L)
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    sInf (stackedObjective f '' {x | (CFC.sqrt L).toEuclideanLin x = 0}) = optValue f := by
  rw [hL.stackedObjective_image_sqrt_ker_eq_range f, optValue_def]

end IsConsensusLaplacian

/-- Kronecker Laplacian construction: if $\mathbf{P} \succeq 0$ has null space
$\mathrm{span}\{\mathbf{1}_N\}$, then $\mathbf{P} \otimes \mathbf{I}_d$ is a consensus Laplacian. -/
theorem isConsensusLaplacian_kronecker {P : Matrix (Fin N) (Fin N) ℝ} (hP_psd : P.PosSemidef)
    (hP_ker : LinearMap.ker P.toEuclideanLin =
      Submodule.span ℝ {WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ))}) :
    IsConsensusLaplacian (P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  refine ⟨hP_psd.kronecker Matrix.PosSemidef.one, ?_⟩
  ext x; rw [LinearMap.mem_ker, mem_consensusSubspace_iff]
  have hmul : ∀ (i : Fin N) (t : Fin d),
      ((P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin x) (i, t) =
        (P.toEuclideanLin (WithLp.toLp 2 fun j ↦ x (j, t))) i := fun i t ↦ by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.one_apply, mul_ite, mul_one, mul_zero]
  refine ⟨fun hx i j ↦ ?_, fun hx ↦ ?_⟩
  · ext t
    have ht : P.toEuclideanLin (WithLp.toLp 2 fun k ↦ x (k, t)) = 0 := by
      ext k; rw [← hmul k t, hx]; rfl
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hP_ker ▸ LinearMap.mem_ker.mpr ht)
    have hi := congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u i) hc
    have hj := congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u j) hc
    simp only [PiLp.smul_apply, smul_eq_mul, mul_one] at hi hj; simp [← hi, ← hj]
  · ext ⟨i, t⟩; rw [hmul i t]
    suffices hker : (WithLp.toLp 2 fun k ↦ x (k, t)) ∈ LinearMap.ker P.toEuclideanLin by
      rw [LinearMap.mem_ker.mp hker]; rfl
    rw [hP_ker, Submodule.mem_span_singleton]
    by_cases hN : N = 0
    · subst hN; exact ⟨0, by ext k; exact Fin.elim0 k⟩
    · refine ⟨x (⟨0, Nat.pos_of_ne_zero hN⟩, t), ?_⟩
      ext k; simpa using congrArg (fun u ↦ u t) (hx ⟨0, Nat.pos_of_ne_zero hN⟩ k)

/-- Moore–Penrose pseudoinverse matrix $\mathbf{Q} = \mathbf{L}^\dagger$. -/
def pinvQ (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) :
    Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ :=
  Matrix.toEuclideanLin.symm L.toEuclideanLin.moorePenroseInverse

theorem pinvQ_def (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) :
    pinvQ L = Matrix.toEuclideanLin.symm L.toEuclideanLin.moorePenroseInverse := by rfl
@[simp, grind =] theorem pinvQ_toEuclideanLin (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) :
    (pinvQ L).toEuclideanLin = L.toEuclideanLin.moorePenroseInverse :=
  Matrix.toEuclideanLin.apply_symm_apply _

/-- Largest Rayleigh quotient $\bar{\lambda}_{\mathbf{L}}$ of $\mathbf{L}$ on the unit sphere of
$\{\mathbf{x} \mid \mathbf{K}\mathbf{x} = \mathbf{x}\}$. -/
def lambdaMaxL (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin N × Fin d),
    (projK N d).toEuclideanLin x = x ∧ ‖x‖ = 1 ∧ r = ⟪x, L.toEuclideanLin x⟫}

theorem lambdaMaxL_def (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) :
    lambdaMaxL L = sSup {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin N × Fin d),
      (projK N d).toEuclideanLin x = x ∧ ‖x‖ = 1 ∧ r = ⟪x, L.toEuclideanLin x⟫} := by rfl

/-- Smallest positive Rayleigh quotient $\underline{\lambda}_{\mathbf{L}}$ of $\mathbf{L}$ on the
unit sphere of $\{\mathbf{x} \mid \mathbf{K}\mathbf{x} = \mathbf{x}\}$. -/
def lambdaMinPosL (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin N × Fin d),
    (projK N d).toEuclideanLin x = x ∧ ‖x‖ = 1 ∧ r = ⟪x, L.toEuclideanLin x⟫}

theorem lambdaMinPosL_def (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) :
    lambdaMinPosL L = sInf {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin N × Fin d),
      (projK N d).toEuclideanLin x = x ∧ ‖x‖ = 1 ∧ r = ⟪x, L.toEuclideanLin x⟫} := by rfl

/-- Condition number $\kappa_{\mathbf{L}} = \bar{\lambda}_{\mathbf{L}} /
\underline{\lambda}_{\mathbf{L}}$ on the disagreement subspace. -/
def kappaL (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) : ℝ := lambdaMaxL L / lambdaMinPosL L

theorem kappaL_def (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) :
    kappaL L = lambdaMaxL L / lambdaMinPosL L := by rfl

section SpectralMachinery

variable {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ}

private abbrev eigIdx (N d : ℕ) : Type := Fin (Fintype.card (Fin N × Fin d))

private def eigBasis (hL : IsConsensusLaplacian L) :
    OrthonormalBasis (eigIdx N d) ℝ (EuclideanSpace ℝ (Fin N × Fin d)) :=
  hL.isSymmetric_toEuclideanLin.eigenvectorBasis finrank_euclideanSpace
private def eigVal (hL : IsConsensusLaplacian L) : eigIdx N d → ℝ :=
  hL.isSymmetric_toEuclideanLin.eigenvalues finrank_euclideanSpace
private lemma apply_eigBasis (hL : IsConsensusLaplacian L) (k : eigIdx N d) :
    L.toEuclideanLin (eigBasis hL k) = eigVal hL k • eigBasis hL k := by simp [eigBasis, eigVal]
private lemma eigVal_nonneg (hL : IsConsensusLaplacian L) (k : eigIdx N d) : 0 ≤ eigVal hL k := by
  have hnn := quadFormNormSq_nonneg hL.posSemidef (eigBasis hL k)
  rwa [quadFormNormSq_def, apply_eigBasis, real_inner_smul_right, real_inner_self_eq_norm_sq,
    (eigBasis hL).orthonormal.1 k, one_pow, mul_one] at hnn
private lemma eigVal_pos_of_ne_zero (hL : IsConsensusLaplacian L) {k : eigIdx N d}
    (hk : eigVal hL k ≠ 0) : 0 < eigVal hL k := lt_of_le_of_ne (eigVal_nonneg hL k) hk.symm
private lemma eigBasis_mem_consensus_iff (hL : IsConsensusLaplacian L) (k : eigIdx N d) :
    eigBasis hL k ∈ consensusSubspace N d ↔ eigVal hL k = 0 := by
  rw [← hL.toEuclideanLin_eq_zero_iff, apply_eigBasis,
    smul_eq_zero_iff_left ((eigBasis hL).orthonormal.ne_zero k)]
private lemma projK_eigBasis_of_eq_zero [NeZero N] (hL : IsConsensusLaplacian L) {k : eigIdx N d}
    (hk : eigVal hL k = 0) : (projK N d).toEuclideanLin (eigBasis hL k) = 0 :=
  projK_toEuclideanLin_eq_zero_iff.mpr ((eigBasis_mem_consensus_iff hL k).mpr hk)
private lemma projK_eigBasis_of_ne_zero [NeZero N] (hL : IsConsensusLaplacian L) {k : eigIdx N d}
    (hk : eigVal hL k ≠ 0) : (projK N d).toEuclideanLin (eigBasis hL k) = eigBasis hL k := by
  rw [projK_toEuclideanLin_eq_self_iff, Submodule.mem_orthogonal]; intro u hu
  have htu : L.toEuclideanLin u = 0 := hL.toEuclideanLin_eq_zero_iff.mpr hu
  have h0 : eigVal hL k * ⟪u, eigBasis hL k⟫ = 0 := by
    rw [← real_inner_smul_right, ← apply_eigBasis, ← hL.isSymmetric_toEuclideanLin u _, htu,
      inner_zero_left]
  exact (mul_eq_zero.mp h0).resolve_left hk

private def spectralPinvLin (hL : IsConsensusLaplacian L) :
    EuclideanSpace ℝ (Fin N × Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin N × Fin d) where
  toFun x := ∑ k : eigIdx N d, ((eigVal hL k)⁻¹ * ⟪eigBasis hL k, x⟫) • eigBasis hL k
  map_add' x y := by simp [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [real_inner_smul_right, mul_left_comm, smul_smul, Finset.smul_sum]

private lemma spectralPinvLin_eigBasis (hL : IsConsensusLaplacian L) (j : eigIdx N d) :
    spectralPinvLin hL (eigBasis hL j) = (eigVal hL j)⁻¹ • eigBasis hL j := by
  classical
  change ∑ k : eigIdx N d, ((eigVal hL k)⁻¹ * ⟪eigBasis hL k, eigBasis hL j⟫) • eigBasis hL k = _
  rw [Finset.sum_eq_single j]
  · rw [real_inner_self_eq_norm_sq, (eigBasis hL).orthonormal.1 j, one_pow, mul_one]
  · intro k _ hkj; rw [(eigBasis hL).orthonormal.2 hkj, mul_zero, zero_smul]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private lemma isSymmetric_spectralPinvLin (hL : IsConsensusLaplacian L) :
    (spectralPinvLin hL).IsSymmetric := fun x y ↦ by
  change ⟪∑ k : eigIdx N d, ((eigVal hL k)⁻¹ * ⟪eigBasis hL k, x⟫) • eigBasis hL k, y⟫ =
    ⟪x, ∑ k : eigIdx N d, ((eigVal hL k)⁻¹ * ⟪eigBasis hL k, y⟫) • eigBasis hL k⟫
  rw [sum_inner, inner_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm x (eigBasis hL k)]; ring

private lemma comp_spectralPinvLin_eq_projK [NeZero N] (hL : IsConsensusLaplacian L) :
    L.toEuclideanLin ∘ₗ spectralPinvLin hL = (projK N d).toEuclideanLin := by
  refine (eigBasis hL).toBasis.ext fun k ↦ ?_
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, spectralPinvLin_eigBasis,
    map_smul, apply_eigBasis, smul_smul]
  rcases eq_or_ne (eigVal hL k) 0 with hk | hk
  · rw [projK_eigBasis_of_eq_zero hL hk, hk, inv_zero, zero_mul, zero_smul]
  · rw [projK_eigBasis_of_ne_zero hL hk, inv_mul_cancel₀ hk, one_smul]

private lemma spectralPinvLin_comp_eq_projK [NeZero N] (hL : IsConsensusLaplacian L) :
    spectralPinvLin hL ∘ₗ L.toEuclideanLin = (projK N d).toEuclideanLin := by
  refine (eigBasis hL).toBasis.ext fun k ↦ ?_
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, apply_eigBasis, map_smul,
    spectralPinvLin_eigBasis, smul_smul]
  rcases eq_or_ne (eigVal hL k) 0 with hk | hk
  · rw [projK_eigBasis_of_eq_zero hL hk, hk, inv_zero, mul_zero, zero_smul]
  · rw [projK_eigBasis_of_ne_zero hL hk, mul_inv_cancel₀ hk, one_smul]

private lemma moorePenroseInverse_eq_spectralPinvLin [NeZero N] (hL : IsConsensusLaplacian L) :
    L.toEuclideanLin.moorePenroseInverse = spectralPinvLin hL := by
  refine ((LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse L.toEuclideanLin).mp ?_).symm
  refine ⟨?_, ?_, comp_spectralPinvLin_eq_projK hL ▸
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (projK_isHermitian N d),
    spectralPinvLin_comp_eq_projK hL ▸
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (projK_isHermitian N d)⟩
  · rw [← LinearMap.comp_assoc, comp_spectralPinvLin_eq_projK hL, ← Matrix.toLpLin_mul_same,
      hL.projK_mul]
  · refine (eigBasis hL).toBasis.ext fun k ↦ ?_
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, spectralPinvLin_eigBasis,
      map_smul, apply_eigBasis, smul_smul]
    rcases eq_or_ne (eigVal hL k) 0 with hk | hk
    · simp [hk]
    · rw [inv_mul_cancel₀ hk, one_mul]

private def posEigFinset (hL : IsConsensusLaplacian L) : Finset (eigIdx N d) :=
  @Finset.filter (eigIdx N d) (fun k ↦ eigVal hL k ≠ 0) (Classical.decPred _) Finset.univ
private lemma mem_posEigFinset_iff (hL : IsConsensusLaplacian L) (k : eigIdx N d) :
    k ∈ posEigFinset hL ↔ eigVal hL k ≠ 0 := by simp [posEigFinset]

private lemma norm_sq_eq_sum_eigBasis (hL : IsConsensusLaplacian L)
    (x : EuclideanSpace ℝ (Fin N × Fin d)) : ‖x‖ ^ 2 = ∑ k, ⟪eigBasis hL k, x⟫ ^ 2 := by
  rw [← (eigBasis hL).repr.norm_map x, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(eigBasis hL).repr_apply_apply, Real.norm_eq_abs, sq_abs]

private lemma diag_inner_eq_sum_posEig (hL : IsConsensusLaplacian L)
    {T : EuclideanSpace ℝ (Fin N × Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin N × Fin d)}
    {w : eigIdx N d → ℝ} (hw : ∀ k, T (eigBasis hL k) = w k • eigBasis hL k)
    (hw0 : ∀ k, eigVal hL k = 0 → w k = 0) (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    ⟪x, T x⟫ = ∑ k ∈ posEigFinset hL, w k * ⟪eigBasis hL k, x⟫ ^ 2 := by
  conv_lhs => rw [← (eigBasis hL).sum_repr' x]
  rw [map_sum, inner_sum]
  have huniv : ∑ k, ⟪∑ i, ⟪eigBasis hL i, x⟫ • eigBasis hL i,
      T (⟪eigBasis hL k, x⟫ • eigBasis hL k)⟫ = ∑ k, w k * ⟪eigBasis hL k, x⟫ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(eigBasis hL).sum_repr' x, map_smul, hw k, smul_smul, real_inner_smul_right,
      real_inner_comm x (eigBasis hL k)]; ring
  rw [huniv]
  refine (Finset.sum_subset (Finset.subset_univ (posEigFinset hL)) fun k _ hk ↦ ?_).symm
  rw [hw0 k (not_not.mp ((mem_posEigFinset_iff hL k).not.mp hk)), zero_mul]

private lemma diag_norm_sq_eq_sum_posEig (hL : IsConsensusLaplacian L)
    {T : EuclideanSpace ℝ (Fin N × Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin N × Fin d)}
    {w : eigIdx N d → ℝ} (hTsymm : T.IsSymmetric)
    (hw : ∀ k, T (eigBasis hL k) = w k • eigBasis hL k)
    (hw0 : ∀ k, eigVal hL k = 0 → w k = 0) (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    ‖T x‖ ^ 2 = ∑ k ∈ posEigFinset hL, w k ^ 2 * ⟪eigBasis hL k, x⟫ ^ 2 := by
  rw [norm_sq_eq_sum_eigBasis hL (T x)]
  have huniv : ∑ k, ⟪eigBasis hL k, T x⟫ ^ 2 = ∑ k, w k ^ 2 * ⟪eigBasis hL k, x⟫ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hTsymm (eigBasis hL k) x, hw k, real_inner_smul_left, mul_pow]
  rw [huniv]
  refine (Finset.sum_subset (Finset.subset_univ (posEigFinset hL)) fun k _ hk ↦ ?_).symm
  rw [hw0 k (not_not.mp ((mem_posEigFinset_iff hL k).not.mp hk)), zero_pow (by decide), zero_mul]

private lemma norm_projK_sq_eq_sum_posEig [NeZero N] (hL : IsConsensusLaplacian L)
    (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    ‖(projK N d).toEuclideanLin x‖ ^ 2 = ∑ k ∈ posEigFinset hL, ⟪eigBasis hL k, x⟫ ^ 2 := by
  classical
  have h := diag_norm_sq_eq_sum_posEig hL
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (projK_isHermitian N d))
    (w := fun k ↦ if eigVal hL k = 0 then 0 else 1)
    (fun k ↦ by
      rcases eq_or_ne (eigVal hL k) 0 with hk | hk
      · simp [hk, projK_eigBasis_of_eq_zero hL hk]
      · simp [hk, projK_eigBasis_of_ne_zero hL hk])
    (fun k hk ↦ by simp [hk]) x
  rw [h]; exact Finset.sum_congr rfl fun k hk ↦ by simp [(mem_posEigFinset_iff hL k).mp hk]

private lemma quadFormNormSq_eq_sum_posEig (hL : IsConsensusLaplacian L)
    (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    quadFormNormSq L x = ∑ k ∈ posEigFinset hL, eigVal hL k * ⟪eigBasis hL k, x⟫ ^ 2 :=
  diag_inner_eq_sum_posEig hL (apply_eigBasis hL) (fun _ hk ↦ hk) x

private lemma norm_toEuclideanLin_sq_eq_sum_posEig (hL : IsConsensusLaplacian L)
    (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    ‖L.toEuclideanLin x‖ ^ 2 = ∑ k ∈ posEigFinset hL, eigVal hL k ^ 2 * ⟪eigBasis hL k, x⟫ ^ 2 :=
  diag_norm_sq_eq_sum_posEig hL hL.isSymmetric_toEuclideanLin (apply_eigBasis hL) (fun _ hk ↦ hk) x

private lemma quadFormNormSq_pinvQ_eq_sum_posEig [NeZero N] (hL : IsConsensusLaplacian L)
    (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    quadFormNormSq (pinvQ L) x =
      ∑ k ∈ posEigFinset hL, (eigVal hL k)⁻¹ * ⟪eigBasis hL k, x⟫ ^ 2 := by
  rw [quadFormNormSq_def, pinvQ_toEuclideanLin, moorePenroseInverse_eq_spectralPinvLin hL]
  exact diag_inner_eq_sum_posEig hL (spectralPinvLin_eigBasis hL) (fun _ hk ↦ by simp [hk]) x

private lemma norm_pinvQ_toEuclideanLin_sq_eq_sum_posEig [NeZero N] (hL : IsConsensusLaplacian L)
    (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    ‖(pinvQ L).toEuclideanLin x‖ ^ 2 =
      ∑ k ∈ posEigFinset hL, ((eigVal hL k)⁻¹) ^ 2 * ⟪eigBasis hL k, x⟫ ^ 2 := by
  rw [pinvQ_toEuclideanLin, moorePenroseInverse_eq_spectralPinvLin hL]
  exact diag_norm_sq_eq_sum_posEig hL (isSymmetric_spectralPinvLin hL)
    (spectralPinvLin_eigBasis hL) (fun _ hk ↦ by simp [hk]) x

private lemma posEigFinset_nonempty (hN : 2 ≤ N) (hd : 0 < d) (hL : IsConsensusLaplacian L) :
    (posEigFinset hL).Nonempty := by
  have : NeZero N := ⟨by omega⟩
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  let t₀ : Fin d := ⟨0, hd⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let u : EuclideanSpace ℝ (Fin d) := PiLp.single 2 t₀ (1 : ℝ)
  let v : EuclideanSpace ℝ (Fin N × Fin d) := stackVec (Pi.single i₀ u - Pi.single i₁ u)
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h1 : nodeSlice v i₀ t₀ = 0 := by simp [hv0]
    have h2 : nodeSlice v i₀ t₀ = 1 := by simp [v, u, hi₀₁]
    linarith
  have hv_orth : v ∈ (consensusSubspace N d)ᗮ := by
    rw [mem_orthogonal_consensusSubspace_iff]
    simp_rw [v, nodeSlice_stackVec, Pi.sub_apply, Finset.sum_sub_distrib]; simp
  have hKv : (projK N d).toEuclideanLin v = v := projK_toEuclideanLin_eq_self_iff.mpr hv_orth
  have hpos : 0 < ∑ k ∈ posEigFinset hL, ⟪eigBasis hL k, v⟫ ^ 2 := by
    rw [← norm_projK_sq_eq_sum_posEig hL v, hKv]; exact sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hpos; exact lt_irrefl 0 hpos

private lemma eigVal_mem_rayleighSet [NeZero N] (hL : IsConsensusLaplacian L)
    {k : eigIdx N d} (hk : k ∈ posEigFinset hL) :
    eigVal hL k ∈ {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin N × Fin d),
      (projK N d).toEuclideanLin x = x ∧ ‖x‖ = 1 ∧ r = ⟪x, L.toEuclideanLin x⟫} :=
  ⟨eigBasis hL k, projK_eigBasis_of_ne_zero hL ((mem_posEigFinset_iff hL k).mp hk),
    (eigBasis hL).orthonormal.1 k, by
      rw [apply_eigBasis, real_inner_smul_right, real_inner_self_eq_norm_sq,
        (eigBasis hL).orthonormal.1 k, one_pow, mul_one]⟩

private lemma lambdaMinPosL_eq_inf' (hN : 2 ≤ N) (hd : 0 < d) (hL : IsConsensusLaplacian L) :
    lambdaMinPosL L = (posEigFinset hL).inf' (posEigFinset_nonempty hN hd hL) (eigVal hL) := by
  have : NeZero N := ⟨by omega⟩
  set S := posEigFinset hL; have hS : S.Nonempty := posEigFinset_nonempty hN hd hL
  set m := S.inf' hS (eigVal hL)
  obtain ⟨k₀, hk₀, hmk₀⟩ := S.exists_mem_eq_inf' hS (eigVal hL)
  have hm_mem := hmk₀ ▸ eigVal_mem_rayleighSet hL hk₀
  have hlb : ∀ r ∈ {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin N × Fin d),
      (projK N d).toEuclideanLin x = x ∧ ‖x‖ = 1 ∧ r = ⟪x, L.toEuclideanLin x⟫}, m ≤ r := by
    rintro r ⟨x, hKx, hx1, rfl⟩
    have hsum1 : ∑ k ∈ S, ⟪eigBasis hL k, x⟫ ^ 2 = 1 := by
      rw [← norm_projK_sq_eq_sum_posEig hL x, hKx, hx1, one_pow]
    calc m = ∑ k ∈ S, m * ⟪eigBasis hL k, x⟫ ^ 2 := by rw [← Finset.mul_sum, hsum1, mul_one]
      _ ≤ ∑ k ∈ S, eigVal hL k * ⟪eigBasis hL k, x⟫ ^ 2 :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (S.inf'_le _ hk) (sq_nonneg _)
      _ = ⟪x, L.toEuclideanLin x⟫ := (quadFormNormSq_eq_sum_posEig hL x).symm
  rw [lambdaMinPosL_def]; exact le_antisymm (csInf_le ⟨m, hlb⟩ hm_mem) (le_csInf ⟨m, hm_mem⟩ hlb)

private lemma lambdaMaxL_eq_sup' (hN : 2 ≤ N) (hd : 0 < d) (hL : IsConsensusLaplacian L) :
    lambdaMaxL L = (posEigFinset hL).sup' (posEigFinset_nonempty hN hd hL) (eigVal hL) := by
  have : NeZero N := ⟨by omega⟩
  set S := posEigFinset hL; have hS : S.Nonempty := posEigFinset_nonempty hN hd hL
  set M := S.sup' hS (eigVal hL)
  obtain ⟨k₀, hk₀, hMk₀⟩ := S.exists_mem_eq_sup' hS (eigVal hL)
  have hM_mem := hMk₀ ▸ eigVal_mem_rayleighSet hL hk₀
  have hub : ∀ r ∈ {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin N × Fin d),
      (projK N d).toEuclideanLin x = x ∧ ‖x‖ = 1 ∧ r = ⟪x, L.toEuclideanLin x⟫}, r ≤ M := by
    rintro r ⟨x, hKx, hx1, rfl⟩
    have hsum1 : ∑ k ∈ S, ⟪eigBasis hL k, x⟫ ^ 2 = 1 := by
      rw [← norm_projK_sq_eq_sum_posEig hL x, hKx, hx1, one_pow]
    calc ⟪x, L.toEuclideanLin x⟫
        = ∑ k ∈ S, eigVal hL k * ⟪eigBasis hL k, x⟫ ^ 2 := quadFormNormSq_eq_sum_posEig hL x
      _ ≤ ∑ k ∈ S, M * ⟪eigBasis hL k, x⟫ ^ 2 :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (S.le_sup' _ hk) (sq_nonneg _)
      _ = M := by rw [← Finset.mul_sum, hsum1, mul_one]
  rw [lambdaMaxL_def]; exact le_antisymm (csSup_le ⟨M, hM_mem⟩ hub) (le_csSup ⟨M, hub⟩ hM_mem)

end SpectralMachinery

namespace IsConsensusLaplacian

variable {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ}

/-- Symmetry of $\mathbf{Q} = \mathbf{L}^\dagger$. -/
theorem pinvQ_isSymm [NeZero N] (hL : IsConsensusLaplacian L) : (pinvQ L).IsSymm := by
  have hsymm : (pinvQ L).toEuclideanLin.IsSymmetric := by
    rw [pinvQ_toEuclideanLin, moorePenroseInverse_eq_spectralPinvLin hL]
    exact isSymmetric_spectralPinvLin hL
  exact isHermitian_iff_isSymm_real.mp (Matrix.isSymmetric_toEuclideanLin_iff.mp hsymm)

/-- Positive semidefiniteness of $\mathbf{Q} = \mathbf{L}^\dagger$. -/
theorem pinvQ_posSemidef [NeZero N] (hL : IsConsensusLaplacian L) : (pinvQ L).PosSemidef := by
  have hherm : (pinvQ L).IsHermitian := isHermitian_iff_isSymm_real.mpr hL.pinvQ_isSymm
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
  let x : EuclideanSpace ℝ (Fin N × Fin d) := WithLp.toLp 2 v
  have hinner : star v ⬝ᵥ ((pinvQ L) *ᵥ v) = quadFormNormSq (pinvQ L) x := by
    rw [quadFormNormSq_def, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]; rfl
  rw [hinner, quadFormNormSq_pinvQ_eq_sum_posEig hL x]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (inv_nonneg.mpr (eigVal_nonneg hL k)) (sq_nonneg _)

/-- Left pseudoinverse identity $\mathbf{Q}\mathbf{L} = \mathbf{K}$. -/
@[simp, grind =] theorem pinvQ_mul_self [NeZero N] (hL : IsConsensusLaplacian L) :
    pinvQ L * L = projK N d := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, pinvQ_toEuclideanLin, moorePenroseInverse_eq_spectralPinvLin hL,
    spectralPinvLin_comp_eq_projK hL]

/-- Right pseudoinverse identity $\mathbf{L}\mathbf{Q} = \mathbf{K}$. -/
@[simp, grind =] theorem mul_pinvQ_self [NeZero N] (hL : IsConsensusLaplacian L) :
    L * pinvQ L = projK N d := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, pinvQ_toEuclideanLin, moorePenroseInverse_eq_spectralPinvLin hL,
    comp_spectralPinvLin_eq_projK hL]

/-- Absorption $\mathbf{Q}\mathbf{K} = \mathbf{Q}$. -/
@[simp, grind =] theorem pinvQ_mul_projK [NeZero N] (hL : IsConsensusLaplacian L) :
    pinvQ L * projK N d = pinvQ L := by
  rw [← hL.mul_pinvQ_self, ← mul_assoc]; apply Matrix.toEuclideanLin.injective
  simp only [Matrix.toLpLin_mul_same, pinvQ_toEuclideanLin]
  exact L.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self'

/-- Absorption $\mathbf{K}\mathbf{Q} = \mathbf{Q}$. -/
@[simp, grind =] theorem projK_mul_pinvQ [NeZero N] (hL : IsConsensusLaplacian L) :
    projK N d * pinvQ L = pinvQ L := by
  rw [← hL.pinvQ_mul_self]; apply Matrix.toEuclideanLin.injective
  simp only [Matrix.toLpLin_mul_same, pinvQ_toEuclideanLin]
  exact L.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self'

/-- Annihilation $\mathbf{Q}\mathbf{J} = 0$. -/
@[simp, grind =] theorem pinvQ_mul_projJ [NeZero N] (hL : IsConsensusLaplacian L) :
    pinvQ L * projJ N d = 0 := by rw [← hL.pinvQ_mul_projK, mul_assoc, projK_mul_projJ, mul_zero]

/-- Annihilation $\mathbf{J}\mathbf{Q} = 0$. -/
@[simp, grind =] theorem projJ_mul_pinvQ [NeZero N] (hL : IsConsensusLaplacian L) :
    projJ N d * pinvQ L = 0 := by rw [← hL.projK_mul_pinvQ, ← mul_assoc, projJ_mul_projK, zero_mul]

/-- For $N \ge 2$ and $d > 0$, $\underline{\lambda}_{\mathbf{L}} > 0$. -/
theorem lambdaMinPosL_pos (hN : 2 ≤ N) (hd : 0 < d) (hL : IsConsensusLaplacian L) :
    0 < lambdaMinPosL L := by
  rw [lambdaMinPosL_eq_inf' hN hd hL]
  obtain ⟨k, hk, hmk⟩ :=
    (posEigFinset hL).exists_mem_eq_inf' (posEigFinset_nonempty hN hd hL) (eigVal hL)
  exact hmk ▸ eigVal_pos_of_ne_zero hL ((mem_posEigFinset_iff hL k).mp hk)

/-- $\underline{\lambda}_{\mathbf{L}} \le \bar{\lambda}_{\mathbf{L}}$ for $N \ge 2$ and $d > 0$. -/
theorem lambdaMinPosL_le_lambdaMaxL (hN : 2 ≤ N) (hd : 0 < d) (hL : IsConsensusLaplacian L) :
    lambdaMinPosL L ≤ lambdaMaxL L := by
  rw [lambdaMinPosL_eq_inf' hN hd hL, lambdaMaxL_eq_sup' hN hd hL]
  obtain ⟨k, hk⟩ := posEigFinset_nonempty hN hd hL
  exact ((posEigFinset hL).inf'_le _ hk).trans ((posEigFinset hL).le_sup' _ hk)

/-- $\bar{\lambda}_{\mathbf{L}} > 0$ for $N \ge 2$ and $d > 0$. -/
theorem lambdaMaxL_pos (hN : 2 ≤ N) (hd : 0 < d) (hL : IsConsensusLaplacian L) :
    0 < lambdaMaxL L := (hL.lambdaMinPosL_pos hN hd).trans_le (hL.lambdaMinPosL_le_lambdaMaxL hN hd)

/-- Condition number lower bound $\kappa_{\mathbf{L}} \ge 1$. -/
theorem one_le_kappaL (hN : 2 ≤ N) (hd : 0 < d) (hL : IsConsensusLaplacian L) :
    1 ≤ kappaL L :=
  (one_le_div (hL.lambdaMinPosL_pos hN hd)).mpr (hL.lambdaMinPosL_le_lambdaMaxL hN hd)

/-- Lower Rayleigh bound $\underline{\lambda}_{\mathbf{L}} \|\mathbf{K}\mathbf{x}\|^2 \le
\|\mathbf{x}\|_{\mathbf{L}}^2$. -/
theorem lambdaMinPosL_mul_norm_projK_sq_le_quadFormNormSq (hN : 2 ≤ N) (hd : 0 < d)
    (hL : IsConsensusLaplacian L) (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    lambdaMinPosL L * ‖(projK N d).toEuclideanLin x‖ ^ 2 ≤ quadFormNormSq L x := by
  have : NeZero N := ⟨by omega⟩
  rw [norm_projK_sq_eq_sum_posEig hL x, quadFormNormSq_eq_sum_posEig hL x, Finset.mul_sum,
    lambdaMinPosL_eq_inf' hN hd hL]
  exact Finset.sum_le_sum fun k hk ↦
    mul_le_mul_of_nonneg_right ((posEigFinset hL).inf'_le _ hk) (sq_nonneg _)

/-- Upper Rayleigh bound $\|\mathbf{x}\|_{\mathbf{L}}^2 \le \bar{\lambda}_{\mathbf{L}}
\|\mathbf{K}\mathbf{x}\|^2$. -/
theorem quadFormNormSq_le_lambdaMaxL_mul_norm_projK_sq (hN : 2 ≤ N) (hd : 0 < d)
    (hL : IsConsensusLaplacian L) (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    quadFormNormSq L x ≤ lambdaMaxL L * ‖(projK N d).toEuclideanLin x‖ ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  rw [norm_projK_sq_eq_sum_posEig hL x, quadFormNormSq_eq_sum_posEig hL x, Finset.mul_sum,
    lambdaMaxL_eq_sup' hN hd hL]
  exact Finset.sum_le_sum fun k hk ↦
    mul_le_mul_of_nonneg_right ((posEigFinset hL).le_sup' _ hk) (sq_nonneg _)

/-- Operator-norm bound $\|\mathbf{L}\mathbf{x}\| \le \bar{\lambda}_{\mathbf{L}}
\|\mathbf{K}\mathbf{x}\|$. -/
theorem norm_toEuclideanLin_le_lambdaMaxL_mul_norm_projK (hN : 2 ≤ N) (hd : 0 < d)
    (hL : IsConsensusLaplacian L) (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    ‖L.toEuclideanLin x‖ ≤ lambdaMaxL L * ‖(projK N d).toEuclideanLin x‖ := by
  have : NeZero N := ⟨by omega⟩
  refine nonneg_le_nonneg_of_sq_le_sq
    (mul_nonneg (hL.lambdaMaxL_pos hN hd).le (norm_nonneg _)) ?_
  rw [← sq, ← sq, mul_pow, norm_projK_sq_eq_sum_posEig hL x,
    norm_toEuclideanLin_sq_eq_sum_posEig hL x, Finset.mul_sum, lambdaMaxL_eq_sup' hN hd hL]
  exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (eigVal_nonneg hL k) ((posEigFinset hL).le_sup' _ hk) 2) (sq_nonneg _)

/-- Lower Rayleigh bound for $\mathbf{Q}$: $\bar{\lambda}_{\mathbf{L}}^{-1}
\|\mathbf{K}\mathbf{x}\|^2 \le \|\mathbf{x}\|_{\mathbf{Q}}^2$. -/
theorem inv_lambdaMaxL_mul_norm_projK_sq_le_quadFormNormSq_pinvQ (hN : 2 ≤ N) (hd : 0 < d)
    (hL : IsConsensusLaplacian L) (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    (lambdaMaxL L)⁻¹ * ‖(projK N d).toEuclideanLin x‖ ^ 2 ≤ quadFormNormSq (pinvQ L) x := by
  have : NeZero N := ⟨by omega⟩
  rw [norm_projK_sq_eq_sum_posEig hL x, quadFormNormSq_pinvQ_eq_sum_posEig hL x, Finset.mul_sum,
    lambdaMaxL_eq_sup' hN hd hL]
  exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
    (inv_anti₀ (eigVal_pos_of_ne_zero hL ((mem_posEigFinset_iff hL k).mp hk))
      ((posEigFinset hL).le_sup' _ hk)) (sq_nonneg _)

/-- Upper Rayleigh bound for $\mathbf{Q}$: $\|\mathbf{x}\|_{\mathbf{Q}}^2 \le
\underline{\lambda}_{\mathbf{L}}^{-1} \|\mathbf{K}\mathbf{x}\|^2$. -/
theorem quadFormNormSq_pinvQ_le_inv_lambdaMinPosL_mul_norm_projK_sq (hN : 2 ≤ N) (hd : 0 < d)
    (hL : IsConsensusLaplacian L) (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    quadFormNormSq (pinvQ L) x ≤ (lambdaMinPosL L)⁻¹ * ‖(projK N d).toEuclideanLin x‖ ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  have hmpos : 0 < (posEigFinset hL).inf' (posEigFinset_nonempty hN hd hL) (eigVal hL) := by
    rw [← lambdaMinPosL_eq_inf' hN hd hL]; exact hL.lambdaMinPosL_pos hN hd
  rw [norm_projK_sq_eq_sum_posEig hL x, quadFormNormSq_pinvQ_eq_sum_posEig hL x, Finset.mul_sum,
    lambdaMinPosL_eq_inf' hN hd hL]
  exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
    (inv_anti₀ hmpos ((posEigFinset hL).inf'_le _ hk)) (sq_nonneg _)

/-- Operator-norm bound $\|\mathbf{Q}\mathbf{x}\| \le \underline{\lambda}_{\mathbf{L}}^{-1}
\|\mathbf{K}\mathbf{x}\|$. -/
theorem norm_pinvQ_toEuclideanLin_le_inv_lambdaMinPosL_mul_norm_projK (hN : 2 ≤ N) (hd : 0 < d)
    (hL : IsConsensusLaplacian L) (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    ‖(pinvQ L).toEuclideanLin x‖ ≤ (lambdaMinPosL L)⁻¹ * ‖(projK N d).toEuclideanLin x‖ := by
  have : NeZero N := ⟨by omega⟩
  have hmin_pos : 0 < lambdaMinPosL L := hL.lambdaMinPosL_pos hN hd
  refine nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (inv_nonneg.mpr hmin_pos.le) (norm_nonneg _)) ?_
  have hmpos : 0 < (posEigFinset hL).inf' (posEigFinset_nonempty hN hd hL) (eigVal hL) := by
    rwa [← lambdaMinPosL_eq_inf' hN hd hL]
  rw [← sq, ← sq, mul_pow, norm_projK_sq_eq_sum_posEig hL x,
    norm_pinvQ_toEuclideanLin_sq_eq_sum_posEig hL x, Finset.mul_sum,
    lambdaMinPosL_eq_inf' hN hd hL]
  exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (inv_nonneg.mpr (eigVal_nonneg hL k))
      (inv_anti₀ hmpos ((posEigFinset hL).inf'_le _ hk)) 2) (sq_nonneg _)

end IsConsensusLaplacian

end Consensus

/-! ### 4. Polyak–Łojasiewicz Condition and Function-Family $\delta$-Adjacency -/

section PLAndAdjacency

variable {N d : ℕ}

/-- Global Polyak–Łojasiewicz condition with parameter $\nu > 0$:
$2 \nu (f(x) - f^*) \le \|\nabla f(x)\|^2$ for all $x \in \mathbb{R}^d$. -/
@[expose] def IsPolyakLojasiewicz (ν : ℝ) (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < ν ∧ ∀ x : EuclideanSpace ℝ (Fin d),
    2 * ν * (globalObjective f x - optValue f) ≤ ‖gradient (globalObjective f) x‖ ^ 2

theorem isPolyakLojasiewicz_def (ν : ℝ) (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPolyakLojasiewicz ν f =
      (0 < ν ∧ ∀ x : EuclideanSpace ℝ (Fin d),
        2 * ν * (globalObjective f x - optValue f) ≤ ‖gradient (globalObjective f) x‖ ^ 2) := by
  rfl
@[grind =] theorem isPolyakLojasiewicz_iff {ν : ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsPolyakLojasiewicz ν f ↔
      0 < ν ∧ ∀ x : EuclideanSpace ℝ (Fin d),
        2 * ν * (globalObjective f x - optValue f) ≤ ‖gradient (globalObjective f) x‖ ^ 2 :=
  Iff.rfl

namespace IsPolyakLojasiewicz

theorem pos {ν : ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hPL : IsPolyakLojasiewicz ν f) : 0 < ν := hPL.1
theorem two_mul_sub_le_norm_grad_sq {ν : ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hPL : IsPolyakLojasiewicz ν f) (x : EuclideanSpace ℝ (Fin d)) :
    2 * ν * (globalObjective f x - optValue f) ≤ ‖gradient (globalObjective f) x‖ ^ 2 := hPL.2 x
theorem sub_optValue_le_norm_grad_sq {ν : ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hPL : IsPolyakLojasiewicz ν f) (x : EuclideanSpace ℝ (Fin d)) :
    globalObjective f x - optValue f ≤ (2 * ν)⁻¹ * ‖gradient (globalObjective f) x‖ ^ 2 := by
  have h2ν : 0 < 2 * ν := mul_pos two_pos hPL.pos
  have hmul := mul_le_mul_of_nonneg_left (hPL.two_mul_sub_le_norm_grad_sq x) (inv_nonneg.mpr h2ν.le)
  rwa [← mul_assoc, inv_mul_cancel₀ h2ν.ne', one_mul] at hmul

end IsPolyakLojasiewicz

/-- Gradient discrepancy $\mathrm{Dis}(g_1, g_2) = \sup_{x \in \mathbb{R}^d}
\|\nabla g_1(x) - \nabla g_2(x)\|$. -/
def gradDiscrepancy (g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sSup (range fun x ↦ ‖gradient g₁ x - gradient g₂ x‖)

theorem gradDiscrepancy_def (g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ) :
    gradDiscrepancy g₁ g₂ = sSup (range fun x ↦ ‖gradient g₁ x - gradient g₂ x‖) := by rfl
@[simp, grind =] theorem gradDiscrepancy_self (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    gradDiscrepancy g g = 0 := by
  have hrange : (range fun x : EuclideanSpace ℝ (Fin d) ↦ ‖gradient g x - gradient g x‖) = {0} := by
    ext r; simp
  rw [gradDiscrepancy_def, hrange, csSup_singleton]
theorem gradDiscrepancy_comm (g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ) :
    gradDiscrepancy g₁ g₂ = gradDiscrepancy g₂ g₁ := by
  simp only [gradDiscrepancy_def, norm_sub_rev]

/-- Uniform gradient-difference bound iff bounded range and $\mathrm{Dis}(g_1, g_2) \le \delta$. -/
theorem forall_norm_gradient_sub_le_iff_gradDiscrepancy_le
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} :
    (∀ x : EuclideanSpace ℝ (Fin d), ‖gradient g₁ x - gradient g₂ x‖ ≤ δ) ↔
      BddAbove (range fun x ↦ ‖gradient g₁ x - gradient g₂ x‖) ∧ gradDiscrepancy g₁ g₂ ≤ δ := by
  refine ⟨fun h ↦ ⟨⟨δ, by rintro _ ⟨x, rfl⟩; exact h x⟩, ?_⟩, fun ⟨hbdd, hle⟩ x ↦ ?_⟩
  · rw [gradDiscrepancy_def]; exact csSup_le (range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact h x)
  · exact (le_csSup hbdd (mem_range_self x)).trans hle

/-- Node-specific $\delta$-adjacency at node $i_0$: $\delta > 0$, all local objectives are
differentiable, $F_1(i) = F_2(i)$ for $i \ne i_0$, and $\|\nabla F_1(i_0)(x) -
\nabla F_2(i_0)(x)\| \le \delta$ for all $x \in \mathbb{R}^d$. -/
@[expose] def IsNodeDeltaAdjacent (δ : ℝ) (i₀ : Fin N)
    (F₁ F₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < δ ∧ (∀ i : Fin N, i ≠ i₀ → F₁ i = F₂ i) ∧
    (∀ i : Fin N, Differentiable ℝ (F₁ i) ∧ Differentiable ℝ (F₂ i)) ∧
    ∀ x : EuclideanSpace ℝ (Fin d), ‖gradient (F₁ i₀) x - gradient (F₂ i₀) x‖ ≤ δ

theorem isNodeDeltaAdjacent_def (δ : ℝ) (i₀ : Fin N)
    (F₁ F₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsNodeDeltaAdjacent δ i₀ F₁ F₂ =
      (0 < δ ∧ (∀ i : Fin N, i ≠ i₀ → F₁ i = F₂ i) ∧
        (∀ i : Fin N, Differentiable ℝ (F₁ i) ∧ Differentiable ℝ (F₂ i)) ∧
        ∀ x : EuclideanSpace ℝ (Fin d), ‖gradient (F₁ i₀) x - gradient (F₂ i₀) x‖ ≤ δ) := by rfl

section AdjacencyProps

variable {δ : ℝ} {i₀ : Fin N} {F₁ F₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}

@[grind =] theorem isNodeDeltaAdjacent_iff :
    IsNodeDeltaAdjacent δ i₀ F₁ F₂ ↔
      0 < δ ∧ (∀ i : Fin N, i ≠ i₀ → F₁ i = F₂ i) ∧
        (∀ i : Fin N, Differentiable ℝ (F₁ i) ∧ Differentiable ℝ (F₂ i)) ∧
        ∀ x : EuclideanSpace ℝ (Fin d), ‖gradient (F₁ i₀) x - gradient (F₂ i₀) x‖ ≤ δ := Iff.rfl

/-- Characterization of `IsNodeDeltaAdjacent` using `gradDiscrepancy`. -/
theorem isNodeDeltaAdjacent_iff_gradDiscrepancy :
    IsNodeDeltaAdjacent δ i₀ F₁ F₂ ↔
      0 < δ ∧ (∀ i : Fin N, i ≠ i₀ → F₁ i = F₂ i) ∧
        (∀ i : Fin N, Differentiable ℝ (F₁ i) ∧ Differentiable ℝ (F₂ i)) ∧
        BddAbove (range fun x ↦ ‖gradient (F₁ i₀) x - gradient (F₂ i₀) x‖) ∧
        gradDiscrepancy (F₁ i₀) (F₂ i₀) ≤ δ := by
  rw [isNodeDeltaAdjacent_iff, forall_norm_gradient_sub_le_iff_gradDiscrepancy_le]

/-- Symmetry of node-specific $\delta$-adjacency. -/
theorem IsNodeDeltaAdjacent.symm (h : IsNodeDeltaAdjacent δ i₀ F₁ F₂) :
    IsNodeDeltaAdjacent δ i₀ F₂ F₁ :=
  ⟨h.1, fun i hi ↦ (h.2.1 i hi).symm, fun i ↦ (h.2.2.1 i).symm,
    fun x ↦ norm_sub_rev (gradient (F₂ i₀) x) (gradient (F₁ i₀) x) ▸ h.2.2.2 x⟩

/-- Two node-$i_0$ adjacent objective families differ in global objective solely at node $i_0$. -/
theorem IsNodeDeltaAdjacent.globalObjective_sub_eq (h : IsNodeDeltaAdjacent δ i₀ F₁ F₂)
    (x : EuclideanSpace ℝ (Fin d)) :
    globalObjective F₁ x - globalObjective F₂ x = F₁ i₀ x - F₂ i₀ x := by
  classical
  rw [globalObjective_apply, globalObjective_apply, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i₀]
  · intro i _ hi; rw [h.2.1 i hi, sub_self]
  · intro hi₀; exact False.elim (hi₀ (Finset.mem_univ i₀))

/-- Bounded-gradient sufficiency for `IsNodeDeltaAdjacent`. -/
theorem isNodeDeltaAdjacent_of_norm_gradient_le_half (hδ : 0 < δ)
    (heq : ∀ i : Fin N, i ≠ i₀ → F₁ i = F₂ i)
    (hdiff : ∀ i : Fin N, Differentiable ℝ (F₁ i) ∧ Differentiable ℝ (F₂ i))
    (hb₁ : ∀ x : EuclideanSpace ℝ (Fin d), ‖gradient (F₁ i₀) x‖ ≤ δ / 2)
    (hb₂ : ∀ x : EuclideanSpace ℝ (Fin d), ‖gradient (F₂ i₀) x‖ ≤ δ / 2) :
    IsNodeDeltaAdjacent δ i₀ F₁ F₂ :=
  ⟨hδ, heq, hdiff, fun x ↦ by
    linarith [norm_sub_le (gradient (F₁ i₀) x) (gradient (F₂ i₀) x), hb₁ x, hb₂ x]⟩

end AdjacencyProps

/-- Bounded gradients of radius $\delta / 2$ imply gradient difference at most $\delta$. -/
theorem norm_gradient_sub_le_of_norm_le_half {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hg₁ : ‖gradient g₁ x‖ ≤ δ / 2) (hg₂ : ‖gradient g₂ x‖ ≤ δ / 2) :
    ‖gradient g₁ x - gradient g₂ x‖ ≤ δ := by
  linarith [norm_sub_le (gradient g₁ x) (gradient g₂ x)]

/-- Function-family $\delta$-adjacency: there exists a node $i_0$ at which $F_1$ and $F_2$ are
$\delta$-adjacent. -/
@[expose] def IsDeltaAdjacent (δ : ℝ) (F₁ F₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ i₀ : Fin N, IsNodeDeltaAdjacent δ i₀ F₁ F₂

theorem isDeltaAdjacent_def (δ : ℝ) (F₁ F₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsDeltaAdjacent δ F₁ F₂ = ∃ i₀ : Fin N, IsNodeDeltaAdjacent δ i₀ F₁ F₂ := by rfl
@[simp, grind =] theorem isDeltaAdjacent_iff {δ : ℝ}
    {F₁ F₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsDeltaAdjacent δ F₁ F₂ ↔ ∃ i₀ : Fin N, IsNodeDeltaAdjacent δ i₀ F₁ F₂ := Iff.rfl

/-- Symmetry of $\delta$-adjacency. -/
theorem IsDeltaAdjacent.symm {δ : ℝ} {F₁ F₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsDeltaAdjacent δ F₁ F₂) : IsDeltaAdjacent δ F₂ F₁ :=
  let ⟨i₀, hi₀⟩ := h; ⟨i₀, hi₀.symm⟩

end PLAndAdjacency

end Papers.arxiv_2511_02283

end
