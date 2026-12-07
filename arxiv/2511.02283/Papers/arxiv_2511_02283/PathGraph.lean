module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zichong Ou, Dandan Wang, Zixuan Liu, and
Jie Lu, "Distributed Nonconvex Optimization with Double Privacy Protection and Exact
Convergence", arXiv:2511.02283 (v1), https://arxiv.org/abs/2511.02283. Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2511_02283.Defs

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Calculus.Gradient

/-!
# Connected Path-Graph Laplacian and Benchmark Smooth Nonconvex Objectives

Concrete multi-agent network Laplacian and smooth objective families on `EuclideanSpace ℝ (Fin d)`
and `EuclideanSpace ℝ (Fin 3 × Fin d)` instantiating the standing network, smoothness, lower
boundedness, Polyak–Łojasiewicz, and $\delta$-adjacency assumptions of Zichong Ou, Dandan Wang,
Zixuan Liu, and Jie Lu, *Distributed Nonconvex Optimization with Double Privacy Protection and
Exact Convergence* (`arXiv:2511.02283v1`):

1. **Connected $3$-node path-graph Laplacian**: `pathLaplacian3` and its Kronecker lift
   `pathMatrixL3`, orthogonal disagreement eigenmodes `antisymMode3` (eigenvalue $1$) and
   `secondMode3` (eigenvalue $3$), orthogonal decomposition of $\mathbf{K}\mathbf{x}$ on
   $\mathcal{S}^\perp$, and exact spectral constants $\underline{\lambda}_{\mathbf{L}} = 1$,
   $\bar{\lambda}_{\mathbf{L}} = 3$, and $\kappa_{\mathbf{L}} = 3$.
2. **Shifted quadratic family**: `shiftedQuadObjectives`, a $1$-smooth lower-bounded $3$-node
   family with $f^* = \|a\|^2$, global Polyak–Łojasiewicz constant $\nu = 3$, and nonzero
   disagreement gradient $\nabla \tilde{f}(0) = -\mathrm{antisymMode3}(a)$ at the origin.
3. **Nonconvex local objectives with Polyak–Łojasiewicz global sum**: `nonconvexSumPLObjectives`,
   whose local objectives $f_0$ and $f_2$ are genuinely nonconvex for $d > 0$ while the global sum
   $f(x) = \frac{1}{2}\|x\|^2$ is smooth, bounded below with $f^* = 0$, and satisfies the
   Polyak–Łojasiewicz condition with $\nu = 1 / 2$.
4. **Smooth bounded-gradient $\delta$-adjacent sinusoidal perturbation**: `sinBump` and
   `perturbNodeSin`, preserving local smoothness and global lower boundedness while realizing
   node-specific $\delta$-adjacency with exact gradient difference $\delta e$ at the origin.

## Main declarations

- **Connected $3$-node path-graph Laplacian**: `pathLaplacian3`, `pathLaplacian3_posSemidef`,
  `ker_pathLaplacian3_toEuclideanLin`, `pathMatrixL3`, `isConsensusLaplacian_pathMatrixL3`,
  `antisymMode3`, `secondMode3`, `norm_antisymMode3_sq`, `norm_secondMode3_sq`,
  `projJ_antisymMode3`, `projK_antisymMode3`, `projJ_secondMode3`, `projK_secondMode3`,
  `pathMatrixL3_toEuclideanLin_antisymMode3`, `pathMatrixL3_toEuclideanLin_secondMode3`,
  `pinvQ_pathMatrixL3_antisymMode3`, `pinvQ_pathMatrixL3_secondMode3`,
  `inner_antisymMode3_secondMode3`, `projK_three_toEuclideanLin_eq_antisymMode3_add_secondMode3`,
  `norm_projK_three_sq_eq_antisymMode3_add_secondMode3`, `quadFormNormSq_pathMatrixL3_eq`,
  `lambdaMinPosL_pathMatrixL3`, `lambdaMaxL_pathMatrixL3`, `kappaL_pathMatrixL3`.
- **Shifted quadratic family**: `shiftedQuadObjectives`, `gradient_shiftedQuadObjectives_zero`,
  `gradient_shiftedQuadObjectives_one`, `gradient_shiftedQuadObjectives_two`,
  `gradient_stackedObjective_shiftedQuadObjectives_zero`,
  `isSmoothLocalObjectives_shiftedQuadObjectives`, `maxSmoothness_const`,
  `maxSmoothness_shiftedQuadObjectives`, `globalObjective_shiftedQuadObjectives`,
  `isLowerBoundedGlobal_shiftedQuadObjectives`, `optValue_shiftedQuadObjectives`,
  `isPolyakLojasiewicz_shiftedQuadObjectives`.
- **Nonconvex local family with P-Ł global sum**: `nonconvexSumPLObjectives`,
  `nonconvexSumPLSmoothness`, `gradient_nonconvexSumPLObjectives_zero`,
  `gradient_nonconvexSumPLObjectives_one`, `gradient_nonconvexSumPLObjectives_two`,
  `gradient_stackedObjective_nonconvexSumPL_antisymMode3`,
  `not_convexOn_nonconvexSumPLObjectives_zero`, `not_convexOn_nonconvexSumPLObjectives_two`,
  `isSmoothLocalObjectives_nonconvexSumPL`, `maxSmoothness_nonconvexSumPLSmoothness`,
  `globalObjective_nonconvexSumPL`, `isLowerBoundedGlobal_nonconvexSumPL`,
  `optValue_nonconvexSumPL`, `isPolyakLojasiewicz_nonconvexSumPL`.
- **Smooth $\delta$-adjacent sinusoidal perturbation**: `sinBump`, `gradient_sinBump`,
  `gradient_sinBump_zero`, `norm_gradient_sinBump_zero`, `hasLipschitzGrad_sinBump`,
  `abs_sinBump_le`, `norm_gradient_sinBump_le`, `perturbNodeSin`,
  `isNodeDeltaAdjacent_perturbNodeSin`, `isDeltaAdjacent_perturbNodeSin`,
  `isSmoothLocalObjectives_perturbNodeSin`, `isLowerBoundedGlobal_perturbNodeSin`,
  `gradient_perturbNodeSin_zero_sub`, `gradDiscrepancy_perturbNodeSin_same`.

## Source correspondence

From `single-column_SupplementaryMaterial.tex`
(`arXiv:2511.02283v1`), proved under standard Lean axioms:
- Section II-A, Assumptions 1–3 and Section IV spectral parameters
  (`\underline{\lambda}_{\mathbf{L}}`,
  `{\bar{\lambda}}_{\mathbf{L}}`, `\kappa_{\mathbf{L}}`): `pathLaplacian3`, `pathMatrixL3`,
  `isConsensusLaplacian_pathMatrixL3`, `lambdaMinPosL_pathMatrixL3`, `lambdaMaxL_pathMatrixL3`,
  `kappaL_pathMatrixL3`.
- Section II-B, Definition 1 and Eq. (4) (`single-column_SupplementaryMaterial.tex:237-242`):
  `sinBump`, `perturbNodeSin`, `isNodeDeltaAdjacent_perturbNodeSin`,
  `isDeltaAdjacent_perturbNodeSin`, `gradDiscrepancy_perturbNodeSin_same`.
- Section IV-B, Assumption 4 and Eq. (32) (`single-column_SupplementaryMaterial.tex:508-513`):
  `shiftedQuadObjectives`, `isPolyakLojasiewicz_shiftedQuadObjectives`, `nonconvexSumPLObjectives`,
  `not_convexOn_nonconvexSumPLObjectives_zero`, `isPolyakLojasiewicz_nonconvexSumPL`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_02283

open InnerProductSpace Set
open scoped Kronecker Matrix RealInnerProductSpace

/-! ### 1. Connected 3-Node Path Graph Laplacian and Eigenmode Decomposition -/

section PathGraph

/-- Graph Laplacian of the connected $3$-node undirected path $0 - 1 - 2$:
$$\begin{pmatrix} 1 & -1 & 0 \\ -1 & 2 & -1 \\ 0 & -1 & 1 \end{pmatrix}.$$ -/
def pathLaplacian3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨0, _⟩, ⟨1, _⟩ => -1
    | ⟨0, _⟩, ⟨2, _⟩ => 0
    | ⟨1, _⟩, ⟨0, _⟩ => -1
    | ⟨1, _⟩, ⟨1, _⟩ => 2
    | ⟨1, _⟩, ⟨2, _⟩ => -1
    | ⟨2, _⟩, ⟨0, _⟩ => 0
    | ⟨2, _⟩, ⟨1, _⟩ => -1
    | ⟨2, _⟩, ⟨2, _⟩ => 1

theorem pathLaplacian3_def :
    pathLaplacian3 = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1
      | ⟨0, _⟩, ⟨1, _⟩ => -1
      | ⟨0, _⟩, ⟨2, _⟩ => 0
      | ⟨1, _⟩, ⟨0, _⟩ => -1
      | ⟨1, _⟩, ⟨1, _⟩ => 2
      | ⟨1, _⟩, ⟨2, _⟩ => -1
      | ⟨2, _⟩, ⟨0, _⟩ => 0
      | ⟨2, _⟩, ⟨1, _⟩ => -1
      | ⟨2, _⟩, ⟨2, _⟩ => 1 := by rfl

@[simp, grind =] theorem pathLaplacian3_zero_zero : pathLaplacian3 0 0 = 1 := by rfl
@[simp, grind =] theorem pathLaplacian3_zero_one : pathLaplacian3 0 1 = -1 := by rfl
@[simp, grind =] theorem pathLaplacian3_zero_two : pathLaplacian3 0 2 = 0 := by rfl
@[simp, grind =] theorem pathLaplacian3_one_zero : pathLaplacian3 1 0 = -1 := by rfl
@[simp, grind =] theorem pathLaplacian3_one_one : pathLaplacian3 1 1 = 2 := by rfl
@[simp, grind =] theorem pathLaplacian3_one_two : pathLaplacian3 1 2 = -1 := by rfl
@[simp, grind =] theorem pathLaplacian3_two_zero : pathLaplacian3 2 0 = 0 := by rfl
@[simp, grind =] theorem pathLaplacian3_two_one : pathLaplacian3 2 1 = -1 := by rfl
@[simp, grind =] theorem pathLaplacian3_two_two : pathLaplacian3 2 2 = 1 := by rfl

/-- Symmetry of the $3$-node path Laplacian. -/
theorem pathLaplacian3_isSymm : pathLaplacian3.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Hermitianness of the real symmetric $3$-node path Laplacian. -/
theorem pathLaplacian3_isHermitian : pathLaplacian3.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact pathLaplacian3_isSymm

/-- Edge-difference sum-of-squares identity $v^\top L_{\mathrm{path},3} v = (v_0 - v_1)^2 +
(v_1 - v_2)^2$. -/
theorem dotProduct_mulVec_pathLaplacian3 (v : Fin 3 → ℝ) :
    star v ⬝ᵥ (pathLaplacian3 *ᵥ v) = (v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial,
    pathLaplacian3_zero_zero, pathLaplacian3_zero_one, pathLaplacian3_zero_two,
    pathLaplacian3_one_zero, pathLaplacian3_one_one, pathLaplacian3_one_two,
    pathLaplacian3_two_zero, pathLaplacian3_two_one, pathLaplacian3_two_two]
  ring

/-- Positive semidefiniteness of the $3$-node path Laplacian. -/
theorem pathLaplacian3_posSemidef : pathLaplacian3.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg pathLaplacian3_isHermitian fun v ↦ by
    rw [dotProduct_mulVec_pathLaplacian3]; positivity

/-- The Euclidean kernel of `pathLaplacian3` is spanned by the all-ones vector $\mathbf{1}_3$. -/
theorem ker_pathLaplacian3_toEuclideanLin :
    LinearMap.ker pathLaplacian3.toEuclideanLin =
      Submodule.span ℝ {WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ))} := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  refine ⟨fun hx ↦ ⟨x 0, ?_⟩, ?_⟩
  · have h0 : (pathLaplacian3.toEuclideanLin x) 0 = 0 := by rw [hx]; rfl
    have h2 : (pathLaplacian3.toEuclideanLin x) 2 = 0 := by rw [hx]; rfl
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      pathLaplacian3_zero_zero, pathLaplacian3_zero_one, pathLaplacian3_zero_two,
      pathLaplacian3_two_zero, pathLaplacian3_two_one, pathLaplacian3_two_two] at h0 h2
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.smul_apply, smul_eq_mul,
        mul_one] <;>
      linarith
  · rintro ⟨c, rfl⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        PiLp.smul_apply, WithLp.ofLp_toLp, smul_eq_mul, mul_one, PiLp.zero_apply,
        pathLaplacian3_zero_zero, pathLaplacian3_zero_one, pathLaplacian3_zero_two]
      ring
    · simp only [Fin.mk_one, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        PiLp.smul_apply, WithLp.ofLp_toLp, smul_eq_mul, mul_one, PiLp.zero_apply,
        pathLaplacian3_one_zero, pathLaplacian3_one_one, pathLaplacian3_one_two]
      ring
    · simp only [Fin.reduceFinMk, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, PiLp.smul_apply, WithLp.ofLp_toLp, smul_eq_mul, mul_one,
        PiLp.zero_apply, pathLaplacian3_two_zero, pathLaplacian3_two_one, pathLaplacian3_two_two]
      ring

/-- Stacked $3$-node path-graph consensus Laplacian $\mathbf{L} = L_{\mathrm{path},3} \otimes
\mathbf{I}_d$ on $\mathbb{R}^{3 d}$. -/
def pathMatrixL3 (d : ℕ) : Matrix (Fin 3 × Fin d) (Fin 3 × Fin d) ℝ :=
  pathLaplacian3 ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)

theorem pathMatrixL3_def (d : ℕ) :
    pathMatrixL3 d = pathLaplacian3 ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

/-- For every ambient dimension $d$, `pathMatrixL3 d` is a consensus Laplacian. -/
theorem isConsensusLaplacian_pathMatrixL3 (d : ℕ) : IsConsensusLaplacian (pathMatrixL3 d) := by
  rw [pathMatrixL3_def]
  exact isConsensusLaplacian_kronecker pathLaplacian3_posSemidef ker_pathLaplacian3_toEuclideanLin

section Modes

variable {d : ℕ}

private lemma pathMatrixL3_toEuclideanLin_apply (x : EuclideanSpace ℝ (Fin 3 × Fin d))
    (i : Fin 3) (t : Fin d) :
    ((pathMatrixL3 d).toEuclideanLin x) (i, t) =
      ∑ j : Fin 3, pathLaplacian3 i j * x (j, t) := by
  simp [pathMatrixL3_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite, mul_one, mul_zero]

@[simp, grind =] theorem nodeSlice_pathMatrixL3_zero (x : EuclideanSpace ℝ (Fin 3 × Fin d)) :
    nodeSlice ((pathMatrixL3 d).toEuclideanLin x) 0 = nodeSlice x 0 - nodeSlice x 1 := by
  ext t
  rw [nodeSlice_apply, pathMatrixL3_toEuclideanLin_apply, Fin.sum_univ_three]
  simp only [pathLaplacian3_zero_zero, pathLaplacian3_zero_one, pathLaplacian3_zero_two,
    PiLp.sub_apply, nodeSlice_apply]
  ring

@[simp, grind =] theorem nodeSlice_pathMatrixL3_one (x : EuclideanSpace ℝ (Fin 3 × Fin d)) :
    nodeSlice ((pathMatrixL3 d).toEuclideanLin x) 1 =
      (2 : ℝ) • nodeSlice x 1 - nodeSlice x 0 - nodeSlice x 2 := by
  ext t
  rw [nodeSlice_apply, pathMatrixL3_toEuclideanLin_apply, Fin.sum_univ_three]
  simp only [pathLaplacian3_one_zero, pathLaplacian3_one_one, pathLaplacian3_one_two,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, nodeSlice_apply]
  ring

@[simp, grind =] theorem nodeSlice_pathMatrixL3_two (x : EuclideanSpace ℝ (Fin 3 × Fin d)) :
    nodeSlice ((pathMatrixL3 d).toEuclideanLin x) 2 = nodeSlice x 2 - nodeSlice x 1 := by
  ext t
  rw [nodeSlice_apply, pathMatrixL3_toEuclideanLin_apply, Fin.sum_univ_three]
  simp only [pathLaplacian3_two_zero, pathLaplacian3_two_one, pathLaplacian3_two_two,
    PiLp.sub_apply, nodeSlice_apply]
  ring

/-- Antisymmetric disagreement eigenmode $(u, 0, -u) \in \mathbb{R}^{3 d}$ of `pathMatrixL3 d`
corresponding to eigenvalue $1$. -/
def antisymMode3 (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin 3 × Fin d) :=
  stackVec fun i : Fin 3 ↦
    match i with
    | ⟨0, _⟩ => u
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => -u

theorem antisymMode3_def (u : EuclideanSpace ℝ (Fin d)) :
    antisymMode3 u = stackVec fun i : Fin 3 ↦
      match i with
      | ⟨0, _⟩ => u
      | ⟨1, _⟩ => 0
      | ⟨2, _⟩ => -u := by rfl

@[simp, grind =] theorem nodeSlice_antisymMode3_zero (u : EuclideanSpace ℝ (Fin d)) :
    nodeSlice (antisymMode3 u) 0 = u := by simp [antisymMode3_def]

@[simp, grind =] theorem nodeSlice_antisymMode3_one (u : EuclideanSpace ℝ (Fin d)) :
    nodeSlice (antisymMode3 u) 1 = 0 := by simp [antisymMode3_def]

@[simp, grind =] theorem nodeSlice_antisymMode3_two (u : EuclideanSpace ℝ (Fin d)) :
    nodeSlice (antisymMode3 u) 2 = -u := by simp [antisymMode3_def]

@[simp, grind =] theorem antisymMode3_zero :
    antisymMode3 (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  refine ext_nodeSlice fun i ↦ ?_
  fin_cases i <;> simp

@[simp, grind =] theorem antisymMode3_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    antisymMode3 (c • u) = c • antisymMode3 u := by
  refine ext_nodeSlice fun i ↦ ?_
  fin_cases i <;> simp

@[simp, grind =] theorem antisymMode3_neg (u : EuclideanSpace ℝ (Fin d)) :
    antisymMode3 (-u) = -antisymMode3 u := by
  refine ext_nodeSlice fun i ↦ ?_
  fin_cases i <;> simp

@[simp, grind =] theorem antisymMode3_add (u v : EuclideanSpace ℝ (Fin d)) :
    antisymMode3 (u + v) = antisymMode3 u + antisymMode3 v := by
  refine ext_nodeSlice fun i ↦ ?_
  fin_cases i <;> simp [neg_add_rev, add_comm]

/-- Second orthogonal disagreement eigenmode $(u, -2 u, u) \in \mathbb{R}^{3 d}$ of `pathMatrixL3 d`
corresponding to eigenvalue $3$. -/
def secondMode3 (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin 3 × Fin d) :=
  stackVec fun i : Fin 3 ↦
    match i with
    | ⟨0, _⟩ => u
    | ⟨1, _⟩ => -((2 : ℝ) • u)
    | ⟨2, _⟩ => u

theorem secondMode3_def (u : EuclideanSpace ℝ (Fin d)) :
    secondMode3 u = stackVec fun i : Fin 3 ↦
      match i with
      | ⟨0, _⟩ => u
      | ⟨1, _⟩ => -((2 : ℝ) • u)
      | ⟨2, _⟩ => u := by rfl

@[simp, grind =] theorem nodeSlice_secondMode3_zero (u : EuclideanSpace ℝ (Fin d)) :
    nodeSlice (secondMode3 u) 0 = u := by simp [secondMode3_def]

@[simp, grind =] theorem nodeSlice_secondMode3_one (u : EuclideanSpace ℝ (Fin d)) :
    nodeSlice (secondMode3 u) 1 = -((2 : ℝ) • u) := by simp [secondMode3_def]

@[simp, grind =] theorem nodeSlice_secondMode3_two (u : EuclideanSpace ℝ (Fin d)) :
    nodeSlice (secondMode3 u) 2 = u := by simp [secondMode3_def]

@[simp, grind =] theorem secondMode3_zero :
    secondMode3 (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  refine ext_nodeSlice fun i ↦ ?_
  fin_cases i <;> simp

@[simp, grind =] theorem secondMode3_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    secondMode3 (c • u) = c • secondMode3 u := by
  refine ext_nodeSlice fun i ↦ ?_
  fin_cases i <;> simp [smul_comm c (2 : ℝ)]

/-- Squared norm of the antisymmetric eigenmode: $\|(u, 0, -u)\|^2 = 2 \|u\|^2$. -/
@[simp, grind =] theorem norm_antisymMode3_sq (u : EuclideanSpace ℝ (Fin d)) :
    ‖antisymMode3 u‖ ^ 2 = 2 * ‖u‖ ^ 2 := by
  rw [norm_sq_eq_sum_nodeSlice, Fin.sum_univ_three]
  simp only [nodeSlice_antisymMode3_zero, nodeSlice_antisymMode3_one, nodeSlice_antisymMode3_two,
    norm_zero, norm_neg]
  ring

/-- Squared norm of the second eigenmode: $\|(u, -2 u, u)\|^2 = 6 \|u\|^2$. -/
@[simp, grind =] theorem norm_secondMode3_sq (u : EuclideanSpace ℝ (Fin d)) :
    ‖secondMode3 u‖ ^ 2 = 6 * ‖u‖ ^ 2 := by
  rw [norm_sq_eq_sum_nodeSlice, Fin.sum_univ_three]
  simp only [nodeSlice_secondMode3_zero, nodeSlice_secondMode3_one, nodeSlice_secondMode3_two,
    norm_neg, norm_smul, Real.norm_ofNat]
  ring

/-- Every `antisymMode3 u` belongs to the disagreement subspace $\mathcal{S}^\perp$. -/
theorem antisymMode3_mem_orthogonal_consensusSubspace (u : EuclideanSpace ℝ (Fin d)) :
    antisymMode3 u ∈ (consensusSubspace 3 d)ᗮ := by
  rw [mem_orthogonal_consensusSubspace_iff, Fin.sum_univ_three]
  simp

/-- Every `secondMode3 u` belongs to the disagreement subspace $\mathcal{S}^\perp$. -/
theorem secondMode3_mem_orthogonal_consensusSubspace (u : EuclideanSpace ℝ (Fin d)) :
    secondMode3 u ∈ (consensusSubspace 3 d)ᗮ := by
  rw [mem_orthogonal_consensusSubspace_iff, Fin.sum_univ_three]
  simp only [nodeSlice_secondMode3_zero, nodeSlice_secondMode3_one, nodeSlice_secondMode3_two]
  module

/-- Disagreement projection fixes `antisymMode3 u`: $\mathbf{K}(u, 0, -u) = (u, 0, -u)$. -/
@[simp, grind =] theorem projK_antisymMode3 (u : EuclideanSpace ℝ (Fin d)) :
    (projK 3 d).toEuclideanLin (antisymMode3 u) = antisymMode3 u :=
  projK_toEuclideanLin_eq_self_iff.mpr (antisymMode3_mem_orthogonal_consensusSubspace u)

/-- Consensus projection annihilates `antisymMode3 u`: $\mathbf{J}(u, 0, -u) = 0$. -/
@[simp, grind =] theorem projJ_antisymMode3 (u : EuclideanSpace ℝ (Fin d)) :
    (projJ 3 d).toEuclideanLin (antisymMode3 u) = 0 := by
  have h := projK_toEuclideanLin_eq_sub (N := 3) (d := d) (antisymMode3 u)
  rw [projK_antisymMode3] at h
  exact sub_eq_self.mp h.symm

/-- Disagreement projection fixes `secondMode3 u`: $\mathbf{K}(u, -2 u, u) = (u, -2 u, u)$. -/
@[simp, grind =] theorem projK_secondMode3 (u : EuclideanSpace ℝ (Fin d)) :
    (projK 3 d).toEuclideanLin (secondMode3 u) = secondMode3 u :=
  projK_toEuclideanLin_eq_self_iff.mpr (secondMode3_mem_orthogonal_consensusSubspace u)

/-- Consensus projection annihilates `secondMode3 u`: $\mathbf{J}(u, -2 u, u) = 0$. -/
@[simp, grind =] theorem projJ_secondMode3 (u : EuclideanSpace ℝ (Fin d)) :
    (projJ 3 d).toEuclideanLin (secondMode3 u) = 0 := by
  have h := projK_toEuclideanLin_eq_sub (N := 3) (d := d) (secondMode3 u)
  rw [projK_secondMode3] at h
  exact sub_eq_self.mp h.symm

/-- Eigenvalue-$1$ action of `pathMatrixL3 d` on `antisymMode3 u`. -/
@[simp, grind =] theorem pathMatrixL3_toEuclideanLin_antisymMode3 (u : EuclideanSpace ℝ (Fin d)) :
    (pathMatrixL3 d).toEuclideanLin (antisymMode3 u) = antisymMode3 u := by
  refine ext_nodeSlice fun i ↦ ?_
  fin_cases i <;> simp

/-- Eigenvalue-$3$ action of `pathMatrixL3 d` on `secondMode3 u`. -/
@[simp, grind =] theorem pathMatrixL3_toEuclideanLin_secondMode3 (u : EuclideanSpace ℝ (Fin d)) :
    (pathMatrixL3 d).toEuclideanLin (secondMode3 u) = (3 : ℝ) • secondMode3 u := by
  refine ext_nodeSlice fun i ↦ ?_
  fin_cases i <;> simp <;> module

/-- Moore–Penrose pseudoinverse action on `antisymMode3 u`: $\mathbf{Q}(u, 0, -u) = (u, 0, -u)$. -/
@[grind =] theorem pinvQ_pathMatrixL3_antisymMode3 (u : EuclideanSpace ℝ (Fin d)) :
    (pinvQ (pathMatrixL3 d)).toEuclideanLin (antisymMode3 u) = antisymMode3 u := by
  have hQL := congrArg (fun M ↦ M.toEuclideanLin (antisymMode3 u))
    (isConsensusLaplacian_pathMatrixL3 d).pinvQ_mul_self
  simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    pathMatrixL3_toEuclideanLin_antisymMode3, projK_antisymMode3] using hQL

/-- Moore–Penrose pseudoinverse action on `secondMode3 u`: $\mathbf{Q}(u, -2 u, u) =
\frac{1}{3}(u, -2 u, u)$. -/
@[grind =] theorem pinvQ_pathMatrixL3_secondMode3 (u : EuclideanSpace ℝ (Fin d)) :
    (pinvQ (pathMatrixL3 d)).toEuclideanLin (secondMode3 u) = (3⁻¹ : ℝ) • secondMode3 u := by
  have hQL := congrArg (fun M ↦ M.toEuclideanLin (secondMode3 u))
    (isConsensusLaplacian_pathMatrixL3 d).pinvQ_mul_self
  simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    pathMatrixL3_toEuclideanLin_secondMode3, map_smul, projK_secondMode3] at hQL
  have hsmul := congrArg (fun z ↦ (3⁻¹ : ℝ) • z) hQL
  simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (3 : ℝ) ≠ 0), one_smul] using hsmul

/-- Mutual orthogonality $\langle \mathrm{antisymMode3}(u), \mathrm{secondMode3}(v) \rangle = 0$
for all $u, v \in \mathbb{R}^d$. -/
@[simp, grind =] theorem inner_antisymMode3_secondMode3 (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪antisymMode3 u, secondMode3 v⟫ = 0 := by
  rw [inner_eq_sum_nodeSlice, Fin.sum_univ_three]
  simp only [nodeSlice_antisymMode3_zero, nodeSlice_antisymMode3_one, nodeSlice_antisymMode3_two,
    nodeSlice_secondMode3_zero, nodeSlice_secondMode3_one, nodeSlice_secondMode3_two,
    inner_zero_left, inner_neg_left]
  ring

@[simp, grind =] theorem inner_secondMode3_antisymMode3 (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪secondMode3 u, antisymMode3 v⟫ = 0 := by
  rw [real_inner_comm, inner_antisymMode3_secondMode3]

/-- Orthogonal decomposition of $\mathbf{K}\mathbf{x}$ into the two eigenspaces of `pathMatrixL3 d`
on $\mathcal{S}^\perp$. -/
theorem projK_three_toEuclideanLin_eq_antisymMode3_add_secondMode3
    (x : EuclideanSpace ℝ (Fin 3 × Fin d)) :
    (projK 3 d).toEuclideanLin x =
      antisymMode3 ((2⁻¹ : ℝ) • (nodeSlice x 0 - nodeSlice x 2)) +
        secondMode3 ((6⁻¹ : ℝ) • (nodeSlice x 0 - (2 : ℝ) • nodeSlice x 1 + nodeSlice x 2)) := by
  rw [projK_toEuclideanLin_eq_sub, projJ_toEuclideanLin_apply]
  refine ext_nodeSlice fun i ↦ ?_
  fin_cases i <;>
    (ext t; rw [consensusAvg_def, Fin.sum_univ_three];
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, nodeSlice_sub, nodeSlice_add,
        nodeSlice_replicateVec, nodeSlice_antisymMode3_zero, nodeSlice_antisymMode3_one,
        nodeSlice_antisymMode3_two, nodeSlice_secondMode3_zero, nodeSlice_secondMode3_one,
        nodeSlice_secondMode3_two, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
        PiLp.zero_apply, smul_eq_mul, Nat.cast_ofNat];
      ring)

/-- Pythagorean norm identity for $\mathbf{K}\mathbf{x}$ along the two disagreement eigenmodes. -/
theorem norm_projK_three_sq_eq_antisymMode3_add_secondMode3
    (x : EuclideanSpace ℝ (Fin 3 × Fin d)) :
    ‖(projK 3 d).toEuclideanLin x‖ ^ 2 =
      ‖antisymMode3 ((2⁻¹ : ℝ) • (nodeSlice x 0 - nodeSlice x 2))‖ ^ 2 +
        ‖secondMode3
          ((6⁻¹ : ℝ) • (nodeSlice x 0 - (2 : ℝ) • nodeSlice x 1 + nodeSlice x 2))‖ ^ 2 := by
  rw [projK_three_toEuclideanLin_eq_antisymMode3_add_secondMode3, norm_add_sq_real,
    inner_antisymMode3_secondMode3, mul_zero, add_zero]

/-- Exact quadratic-form decomposition $\|\mathbf{x}\|_{\mathbf{L}}^2 =
\|\mathrm{antisymMode3}(u_1)\|^2 + 3 \|\mathrm{secondMode3}(u_2)\|^2$ for `pathMatrixL3 d`. -/
theorem quadFormNormSq_pathMatrixL3_eq (x : EuclideanSpace ℝ (Fin 3 × Fin d)) :
    quadFormNormSq (pathMatrixL3 d) x =
      ‖antisymMode3 ((2⁻¹ : ℝ) • (nodeSlice x 0 - nodeSlice x 2))‖ ^ 2 +
        3 * ‖secondMode3
          ((6⁻¹ : ℝ) • (nodeSlice x 0 - (2 : ℝ) • nodeSlice x 1 + nodeSlice x 2))‖ ^ 2 := by
  have hL := isConsensusLaplacian_pathMatrixL3 d
  have hsymmK : (projK 3 d).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (projK_isHermitian 3 d)
  have hKeq : quadFormNormSq (pathMatrixL3 d) x =
      ⟪(projK 3 d).toEuclideanLin x,
        (pathMatrixL3 d).toEuclideanLin ((projK 3 d).toEuclideanLin x)⟫ := by
    rw [quadFormNormSq_def]
    conv_lhs => rw [← hL.projK_mul, ← hL.mul_projK]
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      LinearMap.comp_apply, ← hsymmK x _]
  rw [hKeq, projK_three_toEuclideanLin_eq_antisymMode3_add_secondMode3, map_add,
    pathMatrixL3_toEuclideanLin_antisymMode3, pathMatrixL3_toEuclideanLin_secondMode3,
    inner_add_left, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_antisymMode3_secondMode3, inner_secondMode3_antisymMode3, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  ring

private lemma one_mem_rayleigh_pathMatrixL3 (hd : 0 < d) :
    (1 : ℝ) ∈ {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin 3 × Fin d),
      (projK 3 d).toEuclideanLin x = x ∧ ‖x‖ = 1 ∧
        r = ⟪x, (pathMatrixL3 d).toEuclideanLin x⟫} := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let v : EuclideanSpace ℝ (Fin 3 × Fin d) := (Real.sqrt 2)⁻¹ • antisymMode3 e₀
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num), norm_antisymMode3_sq, he₀]
    norm_num
  have hv_norm : ‖v‖ = 1 := by
    nlinarith [norm_nonneg v]
  refine ⟨v, by simp [v], hv_norm, ?_⟩
  simp only [v, map_smul, pathMatrixL3_toEuclideanLin_antisymMode3, real_inner_self_eq_norm_sq]
  exact hv_sq.symm

private lemma three_mem_rayleigh_pathMatrixL3 (hd : 0 < d) :
    (3 : ℝ) ∈ {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin 3 × Fin d),
      (projK 3 d).toEuclideanLin x = x ∧ ‖x‖ = 1 ∧
        r = ⟪x, (pathMatrixL3 d).toEuclideanLin x⟫} := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let v : EuclideanSpace ℝ (Fin 3 × Fin d) := (Real.sqrt 6)⁻¹ • secondMode3 e₀
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 6)), mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num), norm_secondMode3_sq, he₀]
    norm_num
  have hv_norm : ‖v‖ = 1 := by
    nlinarith [norm_nonneg v]
  refine ⟨v, by simp [v], hv_norm, ?_⟩
  calc (3 : ℝ) = 3 * ‖v‖ ^ 2 := by rw [hv_sq, mul_one]
    _ = ⟪v, (pathMatrixL3 d).toEuclideanLin v⟫ := by
        simp only [v, map_smul, pathMatrixL3_toEuclideanLin_secondMode3]
        rw [smul_comm (Real.sqrt 6)⁻¹ (3 : ℝ), real_inner_smul_right, real_inner_self_eq_norm_sq]

private lemma rayleigh_bounds_pathMatrixL3 {r : ℝ}
    (hr : r ∈ {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin 3 × Fin d),
      (projK 3 d).toEuclideanLin x = x ∧ ‖x‖ = 1 ∧
        r = ⟪x, (pathMatrixL3 d).toEuclideanLin x⟫}) :
    1 ≤ r ∧ r ≤ 3 := by
  rcases hr with ⟨x, hKx, hx1, rfl⟩
  have hKsq : ‖(projK 3 d).toEuclideanLin x‖ ^ 2 = 1 := by rw [hKx, hx1, one_pow]
  rw [norm_projK_three_sq_eq_antisymMode3_add_secondMode3] at hKsq
  have hQ := quadFormNormSq_pathMatrixL3_eq x
  rw [quadFormNormSq_def] at hQ
  set a := ‖antisymMode3 ((2⁻¹ : ℝ) • (nodeSlice x 0 - nodeSlice x 2))‖ ^ 2
  set b := ‖secondMode3 ((6⁻¹ : ℝ) • (nodeSlice x 0 - (2 : ℝ) • nodeSlice x 1 + nodeSlice x 2))‖ ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := sq_nonneg _
  exact ⟨by linarith, by linarith⟩

/-- Smallest positive disagreement eigenvalue $\underline{\lambda}_{\mathbf{L}} = 1$ of
`pathMatrixL3 d` for $d > 0$. -/
theorem lambdaMinPosL_pathMatrixL3 (hd : 0 < d) : lambdaMinPosL (pathMatrixL3 d) = 1 := by
  rw [lambdaMinPosL_def]
  have h1 := one_mem_rayleigh_pathMatrixL3 hd
  have hlb : ∀ r ∈ {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin 3 × Fin d),
      (projK 3 d).toEuclideanLin x = x ∧ ‖x‖ = 1 ∧
        r = ⟪x, (pathMatrixL3 d).toEuclideanLin x⟫}, 1 ≤ r :=
    fun _ hr ↦ (rayleigh_bounds_pathMatrixL3 hr).1
  exact le_antisymm (csInf_le ⟨1, hlb⟩ h1) (le_csInf ⟨1, h1⟩ hlb)

/-- Largest disagreement eigenvalue $\bar{\lambda}_{\mathbf{L}} = 3$ of `pathMatrixL3 d` for
$d > 0$. -/
theorem lambdaMaxL_pathMatrixL3 (hd : 0 < d) : lambdaMaxL (pathMatrixL3 d) = 3 := by
  rw [lambdaMaxL_def]
  have h3 := three_mem_rayleigh_pathMatrixL3 hd
  have hub : ∀ r ∈ {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin 3 × Fin d),
      (projK 3 d).toEuclideanLin x = x ∧ ‖x‖ = 1 ∧
        r = ⟪x, (pathMatrixL3 d).toEuclideanLin x⟫}, r ≤ 3 :=
    fun _ hr ↦ (rayleigh_bounds_pathMatrixL3 hr).2
  exact le_antisymm (csSup_le ⟨3, h3⟩ hub) (le_csSup ⟨3, hub⟩ h3)

/-- Exact condition number $\kappa_{\mathbf{L}} = 3$ of `pathMatrixL3 d` on $\mathcal{S}^\perp$ for
$d > 0$. -/
theorem kappaL_pathMatrixL3 (hd : 0 < d) : kappaL (pathMatrixL3 d) = 3 := by
  rw [kappaL_def, lambdaMaxL_pathMatrixL3 hd, lambdaMinPosL_pathMatrixL3 hd, div_one]

end Modes

end PathGraph

/-! ### 2. Shifted Quadratic Family -/

section QuadraticHelpers

private lemma hasGradientAt_const_mul_norm_sub_sq {d : ℕ} (c : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y ↦ c * ‖y - x₀‖ ^ 2) ((2 * c) • (x - x₀)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hg := hasGradientAt_iff_hasFDerivAt.mp (TauCeti.hasGradientAt_norm_sq_sub x₀ x)
  refine (hg.const_mul c).congr_fderiv ?_
  ext v
  simp only [toDual_apply_apply, smul_apply, smul_eq_mul, real_inner_smul_left]
  ring

private lemma hasGradientAt_const_mul_norm_sq {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y ↦ c * ‖y‖ ^ 2) ((2 * c) • x) x := by
  simpa only [sub_zero] using hasGradientAt_const_mul_norm_sub_sq c 0 x

private lemma hasLipschitzGrad_const_mul_norm_sub_sq {d : ℕ} {c M : ℝ} (hM : M = |2 * c|)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasLipschitzGrad M (fun y : EuclideanSpace ℝ (Fin d) ↦ c * ‖y - x₀‖ ^ 2)
      (gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ c * ‖y - x₀‖ ^ 2)) := by
  subst hM
  rw [PaperLib.Optimization.hasLipschitzGrad_gradient_iff]
  refine ⟨abs_nonneg _, fun x ↦ (hasGradientAt_const_mul_norm_sub_sq c x₀ x).differentiableAt,
    fun x y ↦ ?_⟩
  rw [(hasGradientAt_const_mul_norm_sub_sq c x₀ x).gradient,
    (hasGradientAt_const_mul_norm_sub_sq c x₀ y).gradient, ← smul_sub, sub_sub_sub_cancel_right,
    norm_smul, Real.norm_eq_abs]

private lemma hasLipschitzGrad_const_mul_norm_sq {d : ℕ} {c M : ℝ} (hM : M = |2 * c|) :
    TauCeti.HasLipschitzGrad M (fun y : EuclideanSpace ℝ (Fin d) ↦ c * ‖y‖ ^ 2)
      (gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ c * ‖y‖ ^ 2)) := by
  simpa only [sub_zero] using
    hasLipschitzGrad_const_mul_norm_sub_sq hM (0 : EuclideanSpace ℝ (Fin d))

end QuadraticHelpers

section ShiftedQuadratic

variable {d : ℕ}

/-- Constant local smoothness vector $(c, \dots, c)$ has network maximum smoothness $c$. -/
theorem maxSmoothness_const {N : ℕ} [NeZero N] (c : ℝ) :
    maxSmoothness (fun _ : Fin N ↦ c) = c := by
  rw [maxSmoothness_def, Finset.sup'_const]

/-- Network maximum smoothness $\bar{M} = 1$ for $(1, 1, 1) : \mathrm{Fin}\,3 \to \mathbb{R}$. -/
@[simp, grind =] theorem maxSmoothness_shiftedQuadObjectives :
    maxSmoothness (fun _ : Fin 3 ↦ (1 : ℝ)) = 1 :=
  maxSmoothness_const 1

/-- Shifted quadratic $3$-node objective family on $\mathbb{R}^d$ parameterized by $a \in
\mathbb{R}^d$: $f_0(x) = \frac{1}{2}\|x - a\|^2$, $f_1(x) = \frac{1}{2}\|x\|^2$, and
$f_2(x) = \frac{1}{2}\|x + a\|^2$. -/
def shiftedQuadObjectives (a : EuclideanSpace ℝ (Fin d)) :
    Fin 3 → EuclideanSpace ℝ (Fin d) → ℝ :=
  fun i x ↦
    match i with
    | ⟨0, _⟩ => (1 / 2 : ℝ) * ‖x - a‖ ^ 2
    | ⟨1, _⟩ => (1 / 2 : ℝ) * ‖x‖ ^ 2
    | ⟨2, _⟩ => (1 / 2 : ℝ) * ‖x + a‖ ^ 2

theorem shiftedQuadObjectives_def (a : EuclideanSpace ℝ (Fin d)) :
    shiftedQuadObjectives a = fun i x ↦
      match i with
      | ⟨0, _⟩ => (1 / 2 : ℝ) * ‖x - a‖ ^ 2
      | ⟨1, _⟩ => (1 / 2 : ℝ) * ‖x‖ ^ 2
      | ⟨2, _⟩ => (1 / 2 : ℝ) * ‖x + a‖ ^ 2 := by rfl

@[simp, grind =] theorem shiftedQuadObjectives_zero_apply (a x : EuclideanSpace ℝ (Fin d)) :
    shiftedQuadObjectives a 0 x = (1 / 2 : ℝ) * ‖x - a‖ ^ 2 := by rfl

@[simp, grind =] theorem shiftedQuadObjectives_one_apply (a x : EuclideanSpace ℝ (Fin d)) :
    shiftedQuadObjectives a 1 x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl

@[simp, grind =] theorem shiftedQuadObjectives_two_apply (a x : EuclideanSpace ℝ (Fin d)) :
    shiftedQuadObjectives a 2 x = (1 / 2 : ℝ) * ‖x + a‖ ^ 2 := by rfl

/-- Local gradient of node $0$ in `shiftedQuadObjectives a`: $\nabla f_0(x) = x - a$. -/
@[simp, grind =] theorem gradient_shiftedQuadObjectives_zero (a x : EuclideanSpace ℝ (Fin d)) :
    gradient (shiftedQuadObjectives a 0) x = x - a := by
  have heq : shiftedQuadObjectives a 0 = fun y ↦ (1 / 2 : ℝ) * ‖y - a‖ ^ 2 := by rfl
  rw [heq]
  have h := (hasGradientAt_const_mul_norm_sub_sq (1 / 2 : ℝ) a x).gradient
  norm_num at h
  exact h

/-- Local gradient of node $1$ in `shiftedQuadObjectives a`: $\nabla f_1(x) = x$. -/
@[simp, grind =] theorem gradient_shiftedQuadObjectives_one (a x : EuclideanSpace ℝ (Fin d)) :
    gradient (shiftedQuadObjectives a 1) x = x := by
  have heq : shiftedQuadObjectives a 1 = fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by rfl
  rw [heq]
  have h := (hasGradientAt_const_mul_norm_sq (1 / 2 : ℝ) x).gradient
  norm_num at h
  exact h

/-- Local gradient of node $2$ in `shiftedQuadObjectives a`: $\nabla f_2(x) = x + a$. -/
@[simp, grind =] theorem gradient_shiftedQuadObjectives_two (a x : EuclideanSpace ℝ (Fin d)) :
    gradient (shiftedQuadObjectives a 2) x = x + a := by
  have heq : shiftedQuadObjectives a 2 = fun y ↦ (1 / 2 : ℝ) * ‖y - (-a)‖ ^ 2 := by
    ext y; simp [sub_neg_eq_add]
  rw [heq, (hasGradientAt_const_mul_norm_sub_sq (1 / 2 : ℝ) (-a) x).gradient]
  norm_num [sub_neg_eq_add]

/-- Every local objective of `shiftedQuadObjectives a` is $1$-smooth. -/
theorem isSmoothLocalObjectives_shiftedQuadObjectives (a : EuclideanSpace ℝ (Fin d)) :
    IsSmoothLocalObjectives (fun _ : Fin 3 ↦ (1 : ℝ)) (shiftedQuadObjectives a) := by
  rw [isSmoothLocalObjectives_iff]
  intro i
  fin_cases i
  · have heq : shiftedQuadObjectives a ⟨0, by decide⟩ =
        fun y ↦ (1 / 2 : ℝ) * ‖y - a‖ ^ 2 := by rfl
    rw [heq]
    exact hasLipschitzGrad_const_mul_norm_sub_sq (by norm_num) a
  · have heq : shiftedQuadObjectives a ⟨1, by decide⟩ =
        fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by rfl
    rw [heq]
    exact hasLipschitzGrad_const_mul_norm_sq (by norm_num)
  · have heq : shiftedQuadObjectives a ⟨2, by decide⟩ =
        fun y ↦ (1 / 2 : ℝ) * ‖y - (-a)‖ ^ 2 := by
      ext y; simp [Fin.reduceFinMk, sub_neg_eq_add]
    rw [heq]
    exact hasLipschitzGrad_const_mul_norm_sub_sq (by norm_num) (-a)

/-- Differentiability of every local objective in `shiftedQuadObjectives a`. -/
theorem differentiable_shiftedQuadObjectives (a : EuclideanSpace ℝ (Fin d)) (i : Fin 3) :
    Differentiable ℝ (shiftedQuadObjectives a i) :=
  (isSmoothLocalObjectives_shiftedQuadObjectives a).differentiable i

/-- At $\mathbf{x} = 0$, the stacked gradient of `shiftedQuadObjectives a` equals
$-\mathrm{antisymMode3}(a) = (-a, 0, a)$. -/
@[simp, grind =] theorem gradient_stackedObjective_shiftedQuadObjectives_zero
    (a : EuclideanSpace ℝ (Fin d)) :
    gradient (stackedObjective (shiftedQuadObjectives a)) 0 = -antisymMode3 a := by
  rw [gradient_stackedObjective (fun i ↦ differentiable_shiftedQuadObjectives a i _)]
  refine ext_nodeSlice fun i ↦ ?_
  fin_cases i <;> simp

/-- Global objective of `shiftedQuadObjectives a`: $f(x) = \frac{3}{2}\|x\|^2 + \|a\|^2$. -/
@[grind =] theorem globalObjective_shiftedQuadObjectives (a x : EuclideanSpace ℝ (Fin d)) :
    globalObjective (shiftedQuadObjectives a) x = (3 / 2 : ℝ) * ‖x‖ ^ 2 + ‖a‖ ^ 2 := by
  rw [globalObjective_apply, Fin.sum_univ_three]
  simp only [shiftedQuadObjectives_zero_apply, shiftedQuadObjectives_one_apply,
    shiftedQuadObjectives_two_apply, norm_sub_sq_real, norm_add_sq_real]
  ring

/-- Global gradient of `shiftedQuadObjectives a`: $\nabla f(x) = 3 x$. -/
@[simp, grind =] theorem gradient_globalObjective_shiftedQuadObjectives
    (a x : EuclideanSpace ℝ (Fin d)) :
    gradient (globalObjective (shiftedQuadObjectives a)) x = (3 : ℝ) • x := by
  rw [gradient_globalObjective (fun i ↦ differentiable_shiftedQuadObjectives a i x),
    Fin.sum_univ_three, gradient_shiftedQuadObjectives_zero, gradient_shiftedQuadObjectives_one,
    gradient_shiftedQuadObjectives_two]
  module

/-- Global lower boundedness of `shiftedQuadObjectives a`. -/
theorem isLowerBoundedGlobal_shiftedQuadObjectives (a : EuclideanSpace ℝ (Fin d)) :
    IsLowerBoundedGlobal (shiftedQuadObjectives a) := by
  rw [isLowerBoundedGlobal_iff]
  refine ⟨‖a‖ ^ 2, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [globalObjective_shiftedQuadObjectives]
  linarith [sq_nonneg ‖x‖]

/-- Optimal global objective value $f^* = \|a\|^2$ of `shiftedQuadObjectives a`. -/
@[simp, grind =] theorem optValue_shiftedQuadObjectives (a : EuclideanSpace ℝ (Fin d)) :
    optValue (shiftedQuadObjectives a) = ‖a‖ ^ 2 := by
  rw [optValue_def]
  have hmem : ‖a‖ ^ 2 ∈ range (globalObjective (shiftedQuadObjectives a)) :=
    ⟨0, by rw [globalObjective_shiftedQuadObjectives]; simp⟩
  have hlb : ∀ r ∈ range (globalObjective (shiftedQuadObjectives a)), ‖a‖ ^ 2 ≤ r := by
    rintro _ ⟨x, rfl⟩
    rw [globalObjective_shiftedQuadObjectives]
    linarith [sq_nonneg ‖x‖]
  exact le_antisymm (csInf_le ⟨‖a‖ ^ 2, hlb⟩ hmem) (le_csInf ⟨‖a‖ ^ 2, hmem⟩ hlb)

/-- Global Polyak–Łojasiewicz property of `shiftedQuadObjectives a` with constant $\nu = 3$. -/
theorem isPolyakLojasiewicz_shiftedQuadObjectives (a : EuclideanSpace ℝ (Fin d)) :
    IsPolyakLojasiewicz 3 (shiftedQuadObjectives a) := by
  rw [isPolyakLojasiewicz_iff]
  refine ⟨by norm_num, fun x ↦ ?_⟩
  rw [globalObjective_shiftedQuadObjectives, optValue_shiftedQuadObjectives,
    gradient_globalObjective_shiftedQuadObjectives, norm_smul, Real.norm_ofNat]
  linarith [sq_nonneg ‖x‖]

end ShiftedQuadratic

/-! ### 3. Genuinely Nonconvex Local Objectives with Polyak–Łojasiewicz Global Sum -/

section NonconvexSumPL

/-- Smooth $3$-node objective family on $\mathbb{R}^d$ with genuinely nonconvex local components
$f_0(x) = -\frac{1}{4}\|x\|^2$, $f_1(x) = \|x\|^2$, $f_2(x) = -\frac{1}{4}\|x\|^2$ whose global
sum $f(x) = \frac{1}{2}\|x\|^2$ satisfies the Polyak–Łojasiewicz condition. -/
def nonconvexSumPLObjectives (d : ℕ) : Fin 3 → EuclideanSpace ℝ (Fin d) → ℝ :=
  fun i x ↦
    match i with
    | ⟨0, _⟩ => -(1 / 4 : ℝ) * ‖x‖ ^ 2
    | ⟨1, _⟩ => ‖x‖ ^ 2
    | ⟨2, _⟩ => -(1 / 4 : ℝ) * ‖x‖ ^ 2

theorem nonconvexSumPLObjectives_def (d : ℕ) :
    nonconvexSumPLObjectives d = fun i x ↦
      match i with
      | ⟨0, _⟩ => -(1 / 4 : ℝ) * ‖x‖ ^ 2
      | ⟨1, _⟩ => ‖x‖ ^ 2
      | ⟨2, _⟩ => -(1 / 4 : ℝ) * ‖x‖ ^ 2 := by rfl

@[simp, grind =] theorem nonconvexSumPLObjectives_zero_apply (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    nonconvexSumPLObjectives d 0 x = -(1 / 4 : ℝ) * ‖x‖ ^ 2 := by rfl

@[simp, grind =] theorem nonconvexSumPLObjectives_one_apply (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    nonconvexSumPLObjectives d 1 x = ‖x‖ ^ 2 := by rfl

@[simp, grind =] theorem nonconvexSumPLObjectives_two_apply (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    nonconvexSumPLObjectives d 2 x = -(1 / 4 : ℝ) * ‖x‖ ^ 2 := by rfl

/-- Local smoothness constants $(1/2, 2, 1/2)$ for `nonconvexSumPLObjectives`. -/
def nonconvexSumPLSmoothness : Fin 3 → ℝ :=
  fun i ↦
    match i with
    | ⟨0, _⟩ => 1 / 2
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 1 / 2

theorem nonconvexSumPLSmoothness_def :
    nonconvexSumPLSmoothness = fun i ↦
      match i with
      | ⟨0, _⟩ => 1 / 2
      | ⟨1, _⟩ => 2
      | ⟨2, _⟩ => 1 / 2 := by rfl

@[simp, grind =] theorem nonconvexSumPLSmoothness_zero :
    nonconvexSumPLSmoothness 0 = 1 / 2 := by rfl
@[simp, grind =] theorem nonconvexSumPLSmoothness_one :
    nonconvexSumPLSmoothness 1 = 2 := by rfl
@[simp, grind =] theorem nonconvexSumPLSmoothness_two :
    nonconvexSumPLSmoothness 2 = 1 / 2 := by rfl

/-- Local gradient of node $0$ in `nonconvexSumPLObjectives d`: $\nabla f_0(x) = -\frac{1}{2} x$. -/
@[simp, grind =] theorem gradient_nonconvexSumPLObjectives_zero (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (nonconvexSumPLObjectives d 0) x = -((1 / 2 : ℝ) • x) := by
  have heq : nonconvexSumPLObjectives d 0 = fun y ↦ -(1 / 4 : ℝ) * ‖y‖ ^ 2 := by rfl
  rw [heq, (hasGradientAt_const_mul_norm_sq (-(1 / 4 : ℝ)) x).gradient]
  norm_num [neg_smul]

/-- Local gradient of node $1$ in `nonconvexSumPLObjectives d`: $\nabla f_1(x) = 2 x$. -/
@[simp, grind =] theorem gradient_nonconvexSumPLObjectives_one (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (nonconvexSumPLObjectives d 1) x = (2 : ℝ) • x := by
  have heq : nonconvexSumPLObjectives d 1 = fun y ↦ (1 : ℝ) * ‖y‖ ^ 2 := by ext y; simp
  rw [heq, (hasGradientAt_const_mul_norm_sq (1 : ℝ) x).gradient]
  norm_num

/-- Local gradient of node $2$ in `nonconvexSumPLObjectives d`: $\nabla f_2(x) = -\frac{1}{2} x$. -/
@[simp, grind =] theorem gradient_nonconvexSumPLObjectives_two (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (nonconvexSumPLObjectives d 2) x = -((1 / 2 : ℝ) • x) :=
  gradient_nonconvexSumPLObjectives_zero d x

/-- Local smoothness of `nonconvexSumPLObjectives d` with constants $(1/2, 2, 1/2)$. -/
theorem isSmoothLocalObjectives_nonconvexSumPL (d : ℕ) :
    IsSmoothLocalObjectives nonconvexSumPLSmoothness (nonconvexSumPLObjectives d) := by
  rw [isSmoothLocalObjectives_iff]
  intro i
  fin_cases i
  · dsimp only
    simp only [Fin.zero_eta, nonconvexSumPLSmoothness_zero]
    have heq : nonconvexSumPLObjectives d 0 = fun y ↦ -(1 / 4 : ℝ) * ‖y‖ ^ 2 := by rfl
    rw [heq]
    exact hasLipschitzGrad_const_mul_norm_sq (c := -(1 / 4 : ℝ)) (by norm_num)
  · dsimp only
    simp only [Fin.mk_one, nonconvexSumPLSmoothness_one]
    have heq : nonconvexSumPLObjectives d 1 = fun y ↦ (1 : ℝ) * ‖y‖ ^ 2 := by ext y; simp
    rw [heq]
    exact hasLipschitzGrad_const_mul_norm_sq (c := (1 : ℝ)) (by norm_num)
  · dsimp only
    simp only [Fin.reduceFinMk, nonconvexSumPLSmoothness_two]
    have heq : nonconvexSumPLObjectives d 2 = fun y ↦ -(1 / 4 : ℝ) * ‖y‖ ^ 2 := by rfl
    rw [heq]
    exact hasLipschitzGrad_const_mul_norm_sq (c := -(1 / 4 : ℝ)) (by norm_num)

/-- Differentiability of every local objective in `nonconvexSumPLObjectives d`. -/
theorem differentiable_nonconvexSumPLObjectives (d : ℕ) (i : Fin 3) :
    Differentiable ℝ (nonconvexSumPLObjectives d i) :=
  (isSmoothLocalObjectives_nonconvexSumPL d).differentiable i

/-- Network maximum smoothness $\bar{M} = 2$ for `nonconvexSumPLSmoothness`. -/
@[simp, grind =] theorem maxSmoothness_nonconvexSumPLSmoothness :
    maxSmoothness nonconvexSumPLSmoothness = 2 := by
  refine le_antisymm ?_ (le_maxSmoothness nonconvexSumPLSmoothness 1)
  rw [maxSmoothness_def]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  fin_cases i <;> norm_num

/-- Stacked gradient action on `antisymMode3 u`: $\nabla \tilde{f}(u, 0, -u) =
-\frac{1}{2}(u, 0, -u)$. -/
@[simp, grind =] theorem gradient_stackedObjective_nonconvexSumPL_antisymMode3 {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d)) :
    gradient (stackedObjective (nonconvexSumPLObjectives d)) (antisymMode3 u) =
      -((1 / 2 : ℝ) • antisymMode3 u) := by
  rw [gradient_stackedObjective (fun i ↦ differentiable_nonconvexSumPLObjectives d i _)]
  refine ext_nodeSlice fun i ↦ ?_
  fin_cases i <;> simp

/-- For $d > 0$, node $0$'s local objective $f_0(x) = -\frac{1}{4}\|x\|^2$ is genuinely nonconvex
on $\mathbb{R}^d$. -/
theorem not_convexOn_nonconvexSumPLObjectives_zero {d : ℕ} (hd : 0 < d) :
    ¬ ConvexOn ℝ univ (nonconvexSumPLObjectives d 0) := by
  intro hconv
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hmid := hconv.2 (mem_univ e₀) (mem_univ (-e₀))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hzero : (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • (-e₀) = 0 := by module
  rw [hzero] at hmid
  simp only [nonconvexSumPLObjectives_zero_apply, norm_zero, norm_neg, he₀, smul_eq_mul] at hmid
  norm_num at hmid

/-- For $d > 0$, node $2$'s local objective $f_2(x) = -\frac{1}{4}\|x\|^2$ is genuinely nonconvex
on $\mathbb{R}^d$. -/
theorem not_convexOn_nonconvexSumPLObjectives_two {d : ℕ} (hd : 0 < d) :
    ¬ ConvexOn ℝ univ (nonconvexSumPLObjectives d 2) :=
  not_convexOn_nonconvexSumPLObjectives_zero hd

/-- Global objective of `nonconvexSumPLObjectives d`: $f(x) = \frac{1}{2}\|x\|^2$. -/
@[grind =] theorem globalObjective_nonconvexSumPL (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    globalObjective (nonconvexSumPLObjectives d) x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  rw [globalObjective_apply, Fin.sum_univ_three]
  simp only [nonconvexSumPLObjectives_zero_apply, nonconvexSumPLObjectives_one_apply,
    nonconvexSumPLObjectives_two_apply]
  ring

/-- Global gradient of `nonconvexSumPLObjectives d`: $\nabla f(x) = x$. -/
@[simp, grind =] theorem gradient_globalObjective_nonconvexSumPL (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (globalObjective (nonconvexSumPLObjectives d)) x = x := by
  rw [gradient_globalObjective (fun i ↦ differentiable_nonconvexSumPLObjectives d i x),
    Fin.sum_univ_three, gradient_nonconvexSumPLObjectives_zero,
    gradient_nonconvexSumPLObjectives_one, gradient_nonconvexSumPLObjectives_two]
  module

/-- Global lower boundedness of `nonconvexSumPLObjectives d`. -/
theorem isLowerBoundedGlobal_nonconvexSumPL (d : ℕ) :
    IsLowerBoundedGlobal (nonconvexSumPLObjectives d) := by
  rw [isLowerBoundedGlobal_iff]
  refine ⟨0, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [globalObjective_nonconvexSumPL]
  positivity

/-- Optimal global objective value $f^* = 0$ of `nonconvexSumPLObjectives d`. -/
@[simp, grind =] theorem optValue_nonconvexSumPL (d : ℕ) :
    optValue (nonconvexSumPLObjectives d) = 0 := by
  rw [optValue_def]
  have hmem : (0 : ℝ) ∈ range (globalObjective (nonconvexSumPLObjectives d)) :=
    ⟨0, by rw [globalObjective_nonconvexSumPL]; simp⟩
  have hlb : ∀ r ∈ range (globalObjective (nonconvexSumPLObjectives d)), 0 ≤ r := by
    rintro _ ⟨x, rfl⟩
    rw [globalObjective_nonconvexSumPL]
    positivity
  exact le_antisymm (csInf_le ⟨0, hlb⟩ hmem) (le_csInf ⟨0, hmem⟩ hlb)

/-- Global Polyak–Łojasiewicz property of `nonconvexSumPLObjectives d` with constant $\nu = 1/2$. -/
theorem isPolyakLojasiewicz_nonconvexSumPL (d : ℕ) :
    IsPolyakLojasiewicz (1 / 2) (nonconvexSumPLObjectives d) := by
  rw [isPolyakLojasiewicz_iff]
  refine ⟨by norm_num, fun x ↦ ?_⟩
  rw [globalObjective_nonconvexSumPL, optValue_nonconvexSumPL,
    gradient_globalObjective_nonconvexSumPL]
  linarith [sq_nonneg ‖x‖]

end NonconvexSumPL

/-! ### 4. Smooth Bounded-Gradient $\delta$-Adjacent Sinusoidal Perturbation -/

section SinPerturbation

variable {N d : ℕ}

/-- Smooth bounded sinusoidal perturbation $x \mapsto \delta \sin \langle e, x \rangle$ on
$\mathbb{R}^d$ along direction $e$. -/
def sinBump (δ : ℝ) (e x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  δ * Real.sin ⟪e, x⟫

theorem sinBump_def (δ : ℝ) (e : EuclideanSpace ℝ (Fin d)) :
    sinBump δ e = fun x ↦ δ * Real.sin ⟪e, x⟫ := by rfl

@[simp, grind =] theorem sinBump_apply (δ : ℝ) (e x : EuclideanSpace ℝ (Fin d)) :
    sinBump δ e x = δ * Real.sin ⟪e, x⟫ := by rfl

/-- At $x = 0$, $\mathrm{sinBump}\,\delta\,e(0) = 0$. -/
@[grind =] theorem sinBump_zero (δ : ℝ) (e : EuclideanSpace ℝ (Fin d)) :
    sinBump δ e 0 = 0 := by simp

/-- Exact `HasGradientAt` witness for `sinBump δ e` at every $x \in \mathbb{R}^d$. -/
theorem hasGradientAt_sinBump (δ : ℝ) (e x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (sinBump δ e) ((δ * Real.cos ⟪e, x⟫) • e) x := by
  have hinner : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪e, y⟫) e x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (innerSL ℝ e).hasFDerivAt.congr_fderiv (by ext v; simp)
  have hsin : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sin ⟪e, y⟫)
      (Real.cos ⟪e, x⟫ • e) x :=
    (Real.hasDerivAt_sin ⟪e, x⟫).comp_hasGradientAt hinner
  rw [hasGradientAt_iff_hasFDerivAt] at hsin ⊢
  refine (hsin.const_mul δ).congr_fderiv ?_
  ext v
  simp only [toDual_apply_apply, smul_apply, smul_eq_mul, real_inner_smul_left]
  ring

/-- Global differentiability of `sinBump δ e`. -/
theorem differentiable_sinBump (δ : ℝ) (e : EuclideanSpace ℝ (Fin d)) :
    Differentiable ℝ (sinBump δ e) :=
  fun x ↦ (hasGradientAt_sinBump δ e x).differentiableAt

/-- Gradient formula $\nabla (\mathrm{sinBump}\,\delta\,e)(x) = (\delta \cos \langle e, x \rangle)
e$. -/
@[simp, grind =] theorem gradient_sinBump (δ : ℝ) (e x : EuclideanSpace ℝ (Fin d)) :
    gradient (sinBump δ e) x = (δ * Real.cos ⟪e, x⟫) • e :=
  (hasGradientAt_sinBump δ e x).gradient

/-- At $x = 0$, $\nabla (\mathrm{sinBump}\,\delta\,e)(0) = \delta e$. -/
@[grind =] theorem gradient_sinBump_zero (δ : ℝ) (e : EuclideanSpace ℝ (Fin d)) :
    gradient (sinBump δ e) 0 = δ • e := by simp

/-- For $\delta \ge 0$ and unit vector $\|e\| = 1$, $\|\nabla (\mathrm{sinBump}\,\delta\,e)(0)\| =
\delta$. -/
theorem norm_gradient_sinBump_zero {δ : ℝ} {e : EuclideanSpace ℝ (Fin d)} (hδ : 0 ≤ δ)
    (he : ‖e‖ = 1) : ‖gradient (sinBump δ e) 0‖ = δ := by
  rw [gradient_sinBump_zero, norm_smul, Real.norm_of_nonneg hδ, he, mul_one]

/-- Uniform amplitude bound $|\mathrm{sinBump}\,\delta\,e(x)| \le \delta$ for $\delta \ge 0$. -/
theorem abs_sinBump_le {δ : ℝ} (hδ : 0 ≤ δ) (e x : EuclideanSpace ℝ (Fin d)) :
    |sinBump δ e x| ≤ δ := by
  rw [sinBump_apply, abs_mul, abs_of_nonneg hδ]
  exact mul_le_of_le_one_right hδ (Real.abs_sin_le_one _)

/-- Uniform gradient norm bound $\|\nabla (\mathrm{sinBump}\,\delta\,e)(x)\| \le \delta$ for
$\delta \ge 0$ and $\|e\| = 1$. -/
theorem norm_gradient_sinBump_le {δ : ℝ} {e : EuclideanSpace ℝ (Fin d)} (hδ : 0 ≤ δ)
    (he : ‖e‖ = 1) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (sinBump δ e) x‖ ≤ δ := by
  rw [gradient_sinBump, norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg hδ]
  exact mul_le_of_le_one_right hδ (Real.abs_cos_le_one _)

/-- For $\delta \ge 0$ and $\|e\| = 1$, `sinBump δ e` is $\delta$-smooth (`HasLipschitzGrad δ`). -/
theorem hasLipschitzGrad_sinBump {δ : ℝ} {e : EuclideanSpace ℝ (Fin d)} (hδ : 0 ≤ δ)
    (he : ‖e‖ = 1) :
    TauCeti.HasLipschitzGrad δ (sinBump δ e) (gradient (sinBump δ e)) := by
  rw [PaperLib.Optimization.hasLipschitzGrad_gradient_iff]
  refine ⟨hδ, differentiable_sinBump δ e, fun x y ↦ ?_⟩
  rw [gradient_sinBump, gradient_sinBump, ← sub_smul, ← mul_sub, norm_smul, he, mul_one,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg hδ]
  have hcos : |Real.cos ⟪e, x⟫ - Real.cos ⟪e, y⟫| ≤ |⟪e, x - y⟫| := by
    simpa only [inner_sub_right] using Real.abs_cos_sub_cos_le ⟪e, x⟫ ⟪e, y⟫
  have hcs : |⟪e, x - y⟫| ≤ ‖x - y‖ := by
    simpa only [he, one_mul] using abs_real_inner_le_norm e (x - y)
  exact mul_le_mul_of_nonneg_left (hcos.trans hcs) hδ

/-- Single-node sinusoidal perturbation of a local objective family $F$ at node $i_0$ by
`sinBump δ e`. -/
def perturbNodeSin (δ : ℝ) (e : EuclideanSpace ℝ (Fin d)) (i₀ : Fin N)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : Fin N → EuclideanSpace ℝ (Fin d) → ℝ :=
  Function.update F i₀ fun x ↦ F i₀ x + sinBump δ e x

theorem perturbNodeSin_def (δ : ℝ) (e : EuclideanSpace ℝ (Fin d)) (i₀ : Fin N)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    perturbNodeSin δ e i₀ F = Function.update F i₀ fun x ↦ F i₀ x + sinBump δ e x := by rfl

@[simp, grind =] theorem perturbNodeSin_same (δ : ℝ) (e : EuclideanSpace ℝ (Fin d)) (i₀ : Fin N)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    perturbNodeSin δ e i₀ F i₀ = fun x ↦ F i₀ x + sinBump δ e x := by
  rw [perturbNodeSin_def, Function.update_self]

theorem perturbNodeSin_of_ne (δ : ℝ) (e : EuclideanSpace ℝ (Fin d)) {i₀ i : Fin N}
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (hi : i ≠ i₀) :
    perturbNodeSin δ e i₀ F i = F i := by
  rw [perturbNodeSin_def, Function.update_of_ne hi]

/-- Global objective under `perturbNodeSin`: $f_{\mathrm{pert}}(x) = f(x) +
\mathrm{sinBump}\,\delta\,e(x)$. -/
@[grind =] theorem globalObjective_perturbNodeSin (δ : ℝ) (e : EuclideanSpace ℝ (Fin d))
    (i₀ : Fin N) (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    globalObjective (perturbNodeSin δ e i₀ F) x = globalObjective F x + sinBump δ e x := by
  have hdiff : ∑ i : Fin N, (perturbNodeSin δ e i₀ F i x - F i x) = sinBump δ e x := by
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi; rw [perturbNodeSin_of_ne δ e F hi, sub_self]
    · intro hi₀; exact False.elim (hi₀ (Finset.mem_univ i₀))
  rw [globalObjective_apply, globalObjective_apply]
  rw [Finset.sum_sub_distrib] at hdiff
  linarith

/-- Perturbed local gradient at node $i_0$: $\nabla \tilde{F}_{i_0}(x) = \nabla F_{i_0}(x) +
(\delta \cos \langle e, x \rangle) e$. -/
theorem gradient_perturbNodeSin_same {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (δ : ℝ) (e : EuclideanSpace ℝ (Fin d)) (i₀ : Fin N) {x : EuclideanSpace ℝ (Fin d)}
    (hF : DifferentiableAt ℝ (F i₀) x) :
    gradient (perturbNodeSin δ e i₀ F i₀) x =
      gradient (F i₀) x + (δ * Real.cos ⟪e, x⟫) • e := by
  have heq : perturbNodeSin δ e i₀ F i₀ = F i₀ + sinBump δ e := perturbNodeSin_same δ e i₀ F
  rw [heq, TauCeti.gradient_add hF (differentiable_sinBump δ e x), gradient_sinBump]

/-- At $x = 0$, the local gradient shift at node $i_0$ is exactly $\delta e$. -/
theorem gradient_perturbNodeSin_zero_sub {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (δ : ℝ) (e : EuclideanSpace ℝ (Fin d)) (i₀ : Fin N) (hF : DifferentiableAt ℝ (F i₀) 0) :
    gradient (perturbNodeSin δ e i₀ F i₀) 0 - gradient (F i₀) 0 = δ • e := by
  rw [gradient_perturbNodeSin_same δ e i₀ hF]
  simp

/-- Exact gradient discrepancy $\mathrm{Dis}(F_{i_0}, (\mathrm{perturbNodeSin}\,\delta\,e\,i_0\,F)
_{i_0}) = \delta$ for $\delta \ge 0$ and $\|e\| = 1$. -/
theorem gradDiscrepancy_perturbNodeSin_same {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {δ : ℝ} {e : EuclideanSpace ℝ (Fin d)} (i₀ : Fin N) (hF : Differentiable ℝ (F i₀))
    (hδ : 0 ≤ δ) (he : ‖e‖ = 1) :
    gradDiscrepancy (F i₀) (perturbNodeSin δ e i₀ F i₀) = δ := by
  rw [gradDiscrepancy_def]
  have hmem : δ ∈ range fun x ↦ ‖gradient (F i₀) x - gradient (perturbNodeSin δ e i₀ F i₀) x‖ := by
    refine ⟨0, ?_⟩
    dsimp only
    rw [norm_sub_rev, gradient_perturbNodeSin_zero_sub δ e i₀ (hF 0), norm_smul,
      Real.norm_of_nonneg hδ, he, mul_one]
  have hub : ∀ r ∈ range fun x ↦ ‖gradient (F i₀) x - gradient (perturbNodeSin δ e i₀ F i₀) x‖,
      r ≤ δ := by
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [norm_sub_rev, gradient_perturbNodeSin_same δ e i₀ (hF x), add_sub_cancel_left,
      ← gradient_sinBump]
    exact norm_gradient_sinBump_le hδ he x
  exact le_antisymm (csSup_le ⟨δ, hmem⟩ hub) (le_csSup ⟨δ, hub⟩ hmem)

/-- Node-specific $\delta$-adjacency of $F$ and `perturbNodeSin δ e i₀ F` for differentiable local
objectives when $\delta > 0$ and $\|e\| = 1$. -/
theorem isNodeDeltaAdjacent_perturbNodeSin_of_differentiable
    {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    (i₀ : Fin N) (hF : ∀ i : Fin N, Differentiable ℝ (F i)) (hδ : 0 < δ) (he : ‖e‖ = 1) :
    IsNodeDeltaAdjacent δ i₀ F (perturbNodeSin δ e i₀ F) := by
  rw [isNodeDeltaAdjacent_iff]
  refine ⟨hδ, fun i hi ↦ (perturbNodeSin_of_ne δ e F hi).symm, fun i ↦ ⟨hF i, ?_⟩, fun x ↦ ?_⟩
  · by_cases hi : i = i₀
    · subst hi; rw [perturbNodeSin_same]; exact (hF i).add (differentiable_sinBump δ e)
    · rw [perturbNodeSin_of_ne δ e F hi]; exact hF i
  · rw [norm_sub_rev, gradient_perturbNodeSin_same δ e i₀ (hF i₀ x), add_sub_cancel_left,
      ← gradient_sinBump]
    exact norm_gradient_sinBump_le hδ.le he x

/-- Node-specific $\delta$-adjacency of $F$ and `perturbNodeSin δ e i₀ F` for any smooth family
$F$ when $\delta > 0$ and $\|e\| = 1$. -/
theorem isNodeDeltaAdjacent_perturbNodeSin {M : Fin N → ℝ}
    {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    (i₀ : Fin N) (hF : IsSmoothLocalObjectives M F) (hδ : 0 < δ) (he : ‖e‖ = 1) :
    IsNodeDeltaAdjacent δ i₀ F (perturbNodeSin δ e i₀ F) :=
  isNodeDeltaAdjacent_perturbNodeSin_of_differentiable i₀ hF.differentiable hδ he

/-- Function-family $\delta$-adjacency of $F$ and `perturbNodeSin δ e i₀ F` for any smooth family
$F$ when $\delta > 0$ and $\|e\| = 1$. -/
theorem isDeltaAdjacent_perturbNodeSin {M : Fin N → ℝ}
    {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    (i₀ : Fin N) (hF : IsSmoothLocalObjectives M F) (hδ : 0 < δ) (he : ‖e‖ = 1) :
    IsDeltaAdjacent δ F (perturbNodeSin δ e i₀ F) :=
  isDeltaAdjacent_iff.mpr ⟨i₀, isNodeDeltaAdjacent_perturbNodeSin i₀ hF hδ he⟩

/-- Preserved local smoothness of `perturbNodeSin δ e i₀ F` with updated smoothness vector
`Function.update M i₀ (M i₀ + δ)` when $\delta \ge 0$ and $\|e\| = 1$. -/
theorem isSmoothLocalObjectives_perturbNodeSin {M : Fin N → ℝ}
    {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    (i₀ : Fin N) (hF : IsSmoothLocalObjectives M F) (hδ : 0 ≤ δ) (he : ‖e‖ = 1) :
    IsSmoothLocalObjectives (Function.update M i₀ (M i₀ + δ)) (perturbNodeSin δ e i₀ F) := by
  rw [isSmoothLocalObjectives_iff_lipschitz]
  intro i
  by_cases hi : i = i₀
  · subst hi
    rw [Function.update_self]
    refine ⟨add_nonneg (hF.nonneg i) hδ, ?_, fun x y ↦ ?_⟩
    · rw [perturbNodeSin_same]
      exact (hF.differentiable i).add (differentiable_sinBump δ e)
    · have hsin := hasLipschitzGrad_sinBump hδ he
      rw [gradient_perturbNodeSin_same δ e i (hF.differentiable i x),
        gradient_perturbNodeSin_same δ e i (hF.differentiable i y),
        ← gradient_sinBump, ← gradient_sinBump, add_sub_add_comm]
      calc ‖(gradient (F i) x - gradient (F i) y) +
              (gradient (sinBump δ e) x - gradient (sinBump δ e) y)‖
          ≤ ‖gradient (F i) x - gradient (F i) y‖ +
              ‖gradient (sinBump δ e) x - gradient (sinBump δ e) y‖ := norm_add_le _ _
        _ ≤ M i * ‖x - y‖ + δ * ‖x - y‖ :=
            add_le_add (hF.lipschitz i x y) (hsin.lipschitz x y)
        _ = (M i + δ) * ‖x - y‖ := (add_mul (M i) δ ‖x - y‖).symm
  · rw [Function.update_of_ne hi, perturbNodeSin_of_ne δ e F hi]
    exact ⟨hF.nonneg i, hF.differentiable i, hF.lipschitz i⟩

/-- Preserved global lower boundedness of `perturbNodeSin δ e i₀ F` when $\delta \ge 0$. -/
theorem isLowerBoundedGlobal_perturbNodeSin {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {δ : ℝ} (e : EuclideanSpace ℝ (Fin d)) (i₀ : Fin N) (hF : IsLowerBoundedGlobal F)
    (hδ : 0 ≤ δ) :
    IsLowerBoundedGlobal (perturbNodeSin δ e i₀ F) := by
  rw [isLowerBoundedGlobal_iff]
  refine ⟨optValue F - δ, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [globalObjective_perturbNodeSin]
  have h1 : optValue F ≤ globalObjective F x := optValue_le_globalObjective hF x
  have h2 : -δ ≤ sinBump δ e x := neg_le_of_abs_le (abs_sinBump_le hδ e x)
  linarith

end SinPerturbation

end Papers.arxiv_2511_02283

end
