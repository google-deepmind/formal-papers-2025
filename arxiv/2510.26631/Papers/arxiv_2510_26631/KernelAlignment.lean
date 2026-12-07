module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail S. Arbatskiy, Maksim V. Kukushkin,
   Dmitriy E. Balandin, Alexey V. Churov, "Natural methods of unsupervised topological
   alignment", arXiv:2510.26631v2, https://arxiv.org/abs/2510.26631v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Matrix.Frobenius
public import Papers.arxiv_2510_26631.ReproducingKernel
import PaperLib.Analysis.PositiveDefinite.AnalyticClosure

/-!
# Kernel-Based Manifold Alignment and the MMD-MA Objective

This module formalizes Subsection 3.2.2 (Kernel based mapping) of *Natural methods of unsupervised
topological alignment* (`arXiv:2510.26631v2`) under standard Lean axioms: finite-sample kernel Gram
matrices, RKHS coordinate functionals and latent-space embeddings, Gram product and Frobenius
orthonormality-penalty identities (together with a counterexample to the swapped inner-product slot
order in complex weight matrices), Gaussian RBF cross-similarity matrices, the MMD-like alignment
discrepancy `\mathfrak{G}`, Frobenius distortion `\mathrm{dis}`, the combined MMD-MA objective and
its global minimizers, and the induced four-dataset coupling over complex input domains.

## Main declarations

- `Papers.arxiv_2510_26631.sampleGramMatrix`,
  `Papers.arxiv_2510_26631.kernelCoordFunctional`,
  `Papers.arxiv_2510_26631.kernelEmbeddingMap`: finite-sample kernel Gram matrix, coordinate
  functionals `z^{(s)}_l`, and manifold embedding map `F^{(s)}`.
- `Papers.arxiv_2510_26631.mul_sampleGramMatrix_apply`,
  `Papers.arxiv_2510_26631.mul_sampleGramMatrix_mul_conjTranspose_apply`,
  `Papers.arxiv_2510_26631.swapped_hInner_mul_sampleGramMatrix_counterexample`,
  `Papers.arxiv_2510_26631.kernelPenalty`,
  `Papers.arxiv_2510_26631.kernelPenalty_eq_zero_iff_orthonormal`: matrix identities, slot-order
  counterexample, Frobenius penalty, and coordinate orthonormality equivalence.
- `Papers.arxiv_2510_26631.gaussianRBF`, `Papers.arxiv_2510_26631.rbfCrossMatrix`,
  `Papers.arxiv_2510_26631.mmdAlignmentFunctional`,
  `Papers.arxiv_2510_26631.kernelDistortion`, `Papers.arxiv_2510_26631.mmdMaObjective`,
  `Papers.arxiv_2510_26631.exists_posDef_mmdMaObjective_eq_zero_and_mem_argminOn`:
  Gaussian RBF discrepancy `\mathfrak{G}`, distortion `\mathrm{dis}`, penalty `\mathrm{pen}`, and
  the MMD-MA optimization problem with nonnegativity and minimizer witnesses.
- `Papers.arxiv_2510_26631.kernelEmbeddingReMap`,
  `Papers.arxiv_2510_26631.kernelEmbeddingImMap`,
  `Papers.arxiv_2510_26631.fourModalityEmbeddings`,
  `Papers.arxiv_2510_26631.fourModalityEmbeddings_witness`: four-dataset coupling induced on
  complex domains and concrete complex-domain witness.

## Source correspondence

- Subsection 3.2.2 (Kernel based mapping, lines 978–1083 of `Aligh-arXive.tex`):
  - Gram matrix and `\eqref{12y}` (lines 986–1006): `sampleGramMatrix`,
    `posSemidef_sampleGramMatrix`, `kernelCoordFunctional`, `kernelEmbeddingMap`,
    `kernelEmbeddingMap_eq_kernelCoordFunctional`.
  - `\eqref{13y}` and first part of `\eqref{15y}` (lines 1014, 1028):
    `mul_sampleGramMatrix_apply`, `mul_sampleGramMatrix_apply_eq_kernelCoordFunctional`.
  - Repaired `\eqref{14y}`, second part of `\eqref{15y}`, and penalty (lines 1018–1028,
    1061–1067): `mul_sampleGramMatrix_mul_conjTranspose_apply`,
    `mul_sampleGramMatrix_mul_conjTranspose_apply_inner`,
    `swapped_hInner_mul_sampleGramMatrix_counterexample`, `kernelPenalty`, `kernelPenalty_sq`,
    `kernelPenalty_sq_swapped`, `kernelPenalty_eq_zero_iff_orthonormal`.
  - Gaussian RBF, `\mathfrak{G}`, `\mathrm{dis}`, and MMD-MA objective (lines 1030–1076):
    `gaussianRBF`, `gaussianRBF_self_ne_zero`, `gaussianRBF_le_one_of_pos`, `rbfCrossMatrix`,
    `mmdAlignmentFunctional`, `mmdAlignmentFunctional_symm`,
    `mmdAlignmentFunctional_eq_zero_of_embedding_eq`, `mmdAlignmentFunctional_nonneg`,
    `kernelDistortion`, `sampleGramMatrix_mul_conjTranspose_mul_mul_sampleGramMatrix_apply`,
    `kernelDistortion_eq_zero_iff`, `mmdMaObjective`, `mmdMaObjective_nonneg`,
    `mmdMaObjective_eq_zero_iff`, `mem_argminOn_mmdMaObjective_iff`,
    `mem_argminOn_mmdMaObjective_iff_eq_zero`, `exists_mmdMaObjective_eq_zero_and_mem_argminOn`,
    `exists_posDef_mmdMaObjective_eq_zero_and_mem_argminOn`.
  - Complex-domain four-dataset coupling (lines 1078–1082): `complexOfReal`, `complexOfImag`,
    `realPartVec`, `imagPartVec`, `kernelEmbeddingReMap`, `kernelEmbeddingImMap`,
    `fourModalityEmbeddings`, `kernelEmbeddingMap_eq_complexOfReal_add_complexOfImag`,
    `fourModalityEmbeddings_witness`.

## Formalization Notes

- Equations `(14y)` (lines 1021–1025), `(15y)` (line 1028), and the display on line 1065 of
  `Aligh-arXive.tex` (`arXiv:2510.26631v2`) write
  `(A K A^*)_{qj} = (z_j, z_q)_{\mathfrak{H}}` and
  `(I_p - A^{(s)} K^{(s)} A^{(s)*})_{qj} = \delta_{qj} - (z^{(s)}_j, z^{(s)}_q)_{\mathfrak{H}_s}`
  under the convention `(f, g)_{\mathfrak{H}}` linear in the first slot and conjugate-linear in
  the second slot (lines 945, 968). Expanding `(A K A^*)_{qj}` gives
  `\sum_{m,k} \alpha_{qm} \overline{\alpha_{jk}} \gamma(x_m, x_k) = (z_q, z_j)_{\mathfrak{H}}`,
  which differs by complex conjugation from `(z_j, z_q)_{\mathfrak{H}}` when entries are non-real
  (`swapped_hInner_mul_sampleGramMatrix_counterexample`). The Frobenius penalty identity
  `kernelPenalty_sq_swapped` and coordinate-orthonormality characterization
  `kernelPenalty_eq_zero_iff_orthonormal` remain valid because the squared Frobenius norm sums over
  all index pairs `(q, j)`.
-/

public section

open PaperLib
open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2510_26631

/-! ### Subsection 3.2.2: Kernel-Based Mapping, Gram Identities, and Counterexample -/

/-- Sample kernel Gram matrix `K^{(s)}_{qj} = γ(x_q, x_j)`. -/
def sampleGramMatrix {𝔛 : Type*} {n : ℕ} (γ : Matrix 𝔛 𝔛 ℂ) (x : Fin n → 𝔛) :
    Matrix (Fin n) (Fin n) ℂ := Matrix.of fun q j ↦ γ (x q) (x j)

/-- Definitional unfolding of `sampleGramMatrix`. -/
theorem sampleGramMatrix_def {𝔛 : Type*} {n : ℕ} (γ : Matrix 𝔛 𝔛 ℂ) (x : Fin n → 𝔛) :
    sampleGramMatrix γ x = Matrix.of fun q j ↦ γ (x q) (x j) := by rfl

/-- Entry evaluation of `sampleGramMatrix`. -/
@[simp, grind =]
theorem sampleGramMatrix_apply {𝔛 : Type*} {n : ℕ} (γ : Matrix 𝔛 𝔛 ℂ) (x : Fin n → 𝔛)
    (q j : Fin n) : sampleGramMatrix γ x q j = γ (x q) (x j) := by rfl

/-- Positive semidefiniteness of `sampleGramMatrix γ x` whenever `γ` is positive semidefinite. -/
theorem posSemidef_sampleGramMatrix {𝔛 : Type*} {n : ℕ} {γ : Matrix 𝔛 𝔛 ℂ} (hγ : γ.PosSemidef)
    (x : Fin n → 𝔛) : (sampleGramMatrix γ x).PosSemidef := by
  have heq : sampleGramMatrix γ x = γ.submatrix x x := by
    ext q j; rw [sampleGramMatrix_apply, Matrix.submatrix_apply]
  rw [heq]; exact hγ.submatrix x

/-- Coordinate functional `z^{(s)}_l = ∑_j A_{lj} K_{x_j}` in `MooreAronszajnSpace hγ`. -/
noncomputable def kernelCoordFunctional {𝔛 : Type*} {n p : ℕ} {γ : Matrix 𝔛 𝔛 ℂ}
    (hγ : γ.PosSemidef) (x : Fin n → 𝔛) (A : Matrix (Fin p) (Fin n) ℂ) (l : Fin p) :
    MooreAronszajnSpace hγ := ∑ j : Fin n, A l j • kernelSection hγ (x j)

/-- Definitional unfolding of `kernelCoordFunctional`. -/
theorem kernelCoordFunctional_def {𝔛 : Type*} {n p : ℕ} {γ : Matrix 𝔛 𝔛 ℂ}
    (hγ : γ.PosSemidef) (x : Fin n → 𝔛) (A : Matrix (Fin p) (Fin n) ℂ) (l : Fin p) :
    kernelCoordFunctional hγ x A l = ∑ j : Fin n, A l j • kernelSection hγ (x j) := by rfl

/-- Pointwise evaluation of `kernelCoordFunctional`: `z_l(u) = ∑_j A_{lj} γ(x_j, u)`. -/
@[simp, grind =]
theorem kernelCoordFunctional_apply {𝔛 : Type*} {n p : ℕ} {γ : Matrix 𝔛 𝔛 ℂ}
    (hγ : γ.PosSemidef) (x : Fin n → 𝔛) (A : Matrix (Fin p) (Fin n) ℂ) (l : Fin p) (u : 𝔛) :
    kernelCoordFunctional hγ x A l u = ∑ j : Fin n, A l j * γ (x j) u := by
  have heval : (kernelCoordFunctional hγ x A l) u =
      RKHS.eval (MooreAronszajnSpace hγ) u (kernelCoordFunctional hγ x A l) :=
    (RKHS.eval_apply u _).symm
  rw [heval, kernelCoordFunctional_def, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul, RKHS.eval_apply, kernelSection_apply, smul_eq_mul]

/-- Kernel-based latent embedding map `F(u) = (z_1(u), ..., z_p(u))^T ∈ ℂ^p`. -/
noncomputable def kernelEmbeddingMap {𝔛 : Type*} {n p : ℕ} (γ : Matrix 𝔛 𝔛 ℂ) (x : Fin n → 𝔛)
    (A : Matrix (Fin p) (Fin n) ℂ) (u : 𝔛) : EuclideanSpace ℂ (Fin p) :=
  WithLp.toLp 2 (fun l ↦ ∑ j : Fin n, A l j * γ (x j) u)

/-- Definitional unfolding of `kernelEmbeddingMap`. -/
theorem kernelEmbeddingMap_def {𝔛 : Type*} {n p : ℕ} (γ : Matrix 𝔛 𝔛 ℂ) (x : Fin n → 𝔛)
    (A : Matrix (Fin p) (Fin n) ℂ) (u : 𝔛) : kernelEmbeddingMap γ x A u =
      WithLp.toLp 2 (fun l ↦ ∑ j : Fin n, A l j * γ (x j) u) := by rfl

/-- Coordinate evaluation of `kernelEmbeddingMap`. -/
@[simp, grind =]
theorem kernelEmbeddingMap_apply {𝔛 : Type*} {n p : ℕ} (γ : Matrix 𝔛 𝔛 ℂ) (x : Fin n → 𝔛)
    (A : Matrix (Fin p) (Fin n) ℂ) (u : 𝔛) (l : Fin p) :
    kernelEmbeddingMap γ x A u l = ∑ j : Fin n, A l j * γ (x j) u := by rfl

/-- Compatibility between `kernelEmbeddingMap` and `kernelCoordFunctional` for positive
semidefinite kernels. -/
theorem kernelEmbeddingMap_eq_kernelCoordFunctional {𝔛 : Type*} {n p : ℕ} {γ : Matrix 𝔛 𝔛 ℂ}
    (hγ : γ.PosSemidef) (x : Fin n → 𝔛) (A : Matrix (Fin p) (Fin n) ℂ) (u : 𝔛) (l : Fin p) :
    kernelEmbeddingMap γ x A u l = kernelCoordFunctional hγ x A l u := by
  rw [kernelEmbeddingMap_apply, kernelCoordFunctional_apply]

/-- Matrix evaluation identity: `(A * K)_{qj} = F(x_j)_q`. -/
theorem mul_sampleGramMatrix_apply {𝔛 : Type*} {n p : ℕ} (γ : Matrix 𝔛 𝔛 ℂ) (x : Fin n → 𝔛)
    (A : Matrix (Fin p) (Fin n) ℂ) (q : Fin p) (j : Fin n) :
    (A * sampleGramMatrix γ x) q j = kernelEmbeddingMap γ x A (x j) q := by
  rw [Matrix.mul_apply, kernelEmbeddingMap_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [sampleGramMatrix_apply]

/-- Matrix evaluation identity in terms of RKHS coordinate functionals:
`(A * K)_{qj} = z_q(x_j)`. -/
theorem mul_sampleGramMatrix_apply_eq_kernelCoordFunctional {𝔛 : Type*} {n p : ℕ}
    {γ : Matrix 𝔛 𝔛 ℂ} (hγ : γ.PosSemidef) (x : Fin n → 𝔛) (A : Matrix (Fin p) (Fin n) ℂ)
    (q : Fin p) (j : Fin n) :
    (A * sampleGramMatrix γ x) q j = kernelCoordFunctional hγ x A q (x j) := by
  rw [mul_sampleGramMatrix_apply, kernelEmbeddingMap_eq_kernelCoordFunctional]

/-- Gram identity for `A * K * A^*`: `(A * K * A^*)_{qj} = (z_q, z_j)_{\mathfrak{H}}` under the
first-slot-linear inner product `hInner`. -/
theorem mul_sampleGramMatrix_mul_conjTranspose_apply {𝔛 : Type*} {n p : ℕ} {γ : Matrix 𝔛 𝔛 ℂ}
    (hγ : γ.PosSemidef) (x : Fin n → 𝔛) (A : Matrix (Fin p) (Fin n) ℂ) (q j : Fin p) :
    (A * sampleGramMatrix γ x * Aᴴ) q j =
      hInner (kernelCoordFunctional hγ x A q) (kernelCoordFunctional hγ x A j) := by
  rw [Matrix.mul_apply]
  simp_rw [mul_sampleGramMatrix_apply_eq_kernelCoordFunctional hγ, Matrix.conjTranspose_apply,
    kernelCoordFunctional_apply, Finset.sum_mul]
  rw [Finset.sum_comm, kernelCoordFunctional_def, kernelCoordFunctional_def,
    hInner_sum_kernelSection]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← starRingEnd_apply]; ring

/-- Equivalent Mathlib inner-product form `(A * K * A^*)_{qj} = ⟪z_j, z_q⟫_ℂ`. -/
theorem mul_sampleGramMatrix_mul_conjTranspose_apply_inner {𝔛 : Type*} {n p : ℕ}
    {γ : Matrix 𝔛 𝔛 ℂ} (hγ : γ.PosSemidef) (x : Fin n → 𝔛) (A : Matrix (Fin p) (Fin n) ℂ)
    (q j : Fin p) : (A * sampleGramMatrix γ x * Aᴴ) q j =
      ⟪kernelCoordFunctional hγ x A j, kernelCoordFunctional hγ x A q⟫_ℂ := by
  rw [mul_sampleGramMatrix_mul_conjTranspose_apply, hInner_eq_inner]

/-- Counterexample showing that swapping the arguments of `(z_q, z_j)_{\mathfrak{H}}` to
`(z_j, z_q)_{\mathfrak{H}}` fails for complex weight matrices `A` when `A * K * A^*` has
non-real off-diagonal entries. -/
theorem swapped_hInner_mul_sampleGramMatrix_counterexample :
    let γ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let hγ : γ.PosSemidef := Matrix.PosSemidef.one
    let x : Fin 1 → Fin 1 := id
    let A : Matrix (Fin 2) (Fin 1) ℂ :=
      Matrix.of fun q : Fin 2 ↦ Function.const (Fin 1) (if q = 0 then (1 : ℂ) else Complex.I)
    γ.PosDef ∧
      (A * sampleGramMatrix γ x * Aᴴ) 0 1 = -Complex.I ∧
      hInner (kernelCoordFunctional hγ x A 1) (kernelCoordFunctional hγ x A 0) = Complex.I ∧
      (A * sampleGramMatrix γ x * Aᴴ) 0 1 ≠
        hInner (kernelCoordFunctional hγ x A 1) (kernelCoordFunctional hγ x A 0) := by
  intro γ hγ x A
  have hγ0 : γ 0 0 = 1 := rfl
  have h1 : (A * sampleGramMatrix γ x * Aᴴ) 0 1 = -Complex.I := by
    rw [mul_sampleGramMatrix_mul_conjTranspose_apply hγ, kernelCoordFunctional_def,
      kernelCoordFunctional_def, hInner_sum_kernelSection]
    simp [A, x, hγ0]
  have h2 :
      hInner (kernelCoordFunctional hγ x A 1) (kernelCoordFunctional hγ x A 0) = Complex.I := by
    rw [kernelCoordFunctional_def, kernelCoordFunctional_def, hInner_sum_kernelSection]
    simp [A, x, hγ0]
  refine ⟨Matrix.PosDef.one, h1, h2, ?_⟩
  rw [h1, h2]; intro hEq; have him := congrArg Complex.im hEq; simp at him; norm_num at him

section FrobeniusPenalty

open scoped Matrix.Norms.Frobenius

/-- Penalty functional `\mathrm{pen}(A) = ‖I_p - A K A^*‖_F` measuring deviation of the
coordinate functionals `z_l` from an orthonormal family. -/
noncomputable def kernelPenalty {𝔛 : Type*} {n p : ℕ} (γ : Matrix 𝔛 𝔛 ℂ) (x : Fin n → 𝔛)
    (A : Matrix (Fin p) (Fin n) ℂ) : ℝ :=
  ‖(1 : Matrix (Fin p) (Fin p) ℂ) - A * sampleGramMatrix γ x * Aᴴ‖

/-- Definitional unfolding of `kernelPenalty`. -/
theorem kernelPenalty_def {𝔛 : Type*} {n p : ℕ} (γ : Matrix 𝔛 𝔛 ℂ) (x : Fin n → 𝔛)
    (A : Matrix (Fin p) (Fin n) ℂ) :
    kernelPenalty γ x A = ‖(1 : Matrix (Fin p) (Fin p) ℂ) - A * sampleGramMatrix γ x * Aᴴ‖ := by
  rfl

/-- Nonnegativity of `kernelPenalty`. -/
theorem kernelPenalty_nonneg {𝔛 : Type*} {n p : ℕ} (γ : Matrix 𝔛 𝔛 ℂ) (x : Fin n → 𝔛)
    (A : Matrix (Fin p) (Fin n) ℂ) : 0 ≤ kernelPenalty γ x A := by
  rw [kernelPenalty_def]; exact norm_nonneg _

/-- Vanishing of `kernelPenalty` when `A K A^* = 1`. -/
theorem kernelPenalty_eq_zero_of_mul_eq_one {𝔛 : Type*} {n p : ℕ} {γ : Matrix 𝔛 𝔛 ℂ}
    {x : Fin n → 𝔛} {A : Matrix (Fin p) (Fin n) ℂ} (h : A * sampleGramMatrix γ x * Aᴴ = 1) :
    kernelPenalty γ x A = 0 := by rw [kernelPenalty_def, h, sub_self, norm_zero]

/-- Entry formula for `I_p - A * K * A^*` in terms of `hInner`. -/
theorem one_sub_mul_sampleGramMatrix_mul_conjTranspose_apply {𝔛 : Type*} {n p : ℕ}
    {γ : Matrix 𝔛 𝔛 ℂ} (hγ : γ.PosSemidef) (x : Fin n → 𝔛) (A : Matrix (Fin p) (Fin n) ℂ)
    (q j : Fin p) : ((1 : Matrix (Fin p) (Fin p) ℂ) - A * sampleGramMatrix γ x * Aᴴ) q j =
      (if q = j then (1 : ℂ) else 0) -
        hInner (kernelCoordFunctional hγ x A q) (kernelCoordFunctional hγ x A j) := by
  rw [Matrix.sub_apply, Matrix.one_apply, mul_sampleGramMatrix_mul_conjTranspose_apply hγ]

/-- Squared Frobenius penalty formula in terms of `(z_q, z_j)_{\mathfrak{H}}`. -/
theorem kernelPenalty_sq {𝔛 : Type*} {n p : ℕ} {γ : Matrix 𝔛 𝔛 ℂ} (hγ : γ.PosSemidef)
    (x : Fin n → 𝔛) (A : Matrix (Fin p) (Fin n) ℂ) : kernelPenalty γ x A ^ 2 =
      ∑ q : Fin p, ∑ j : Fin p, ‖(if q = j then (1 : ℂ) else 0) -
        hInner (kernelCoordFunctional hγ x A q) (kernelCoordFunctional hγ x A j)‖ ^ 2 := by
  rw [kernelPenalty_def, Matrix.frobenius_norm_sq_eq_sum_normSq]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.normSq_eq_norm_sq, one_sub_mul_sampleGramMatrix_mul_conjTranspose_apply hγ]

/-- Swapped-slot invariance of the squared Frobenius penalty: summing over all pairs `(q, j)`
makes `‖δ_{qj} - (z_q, z_j)‖^2` equal to `‖δ_{qj} - (z_j, z_q)‖^2`. -/
theorem kernelPenalty_sq_swapped {𝔛 : Type*} {n p : ℕ} {γ : Matrix 𝔛 𝔛 ℂ} (hγ : γ.PosSemidef)
    (x : Fin n → 𝔛) (A : Matrix (Fin p) (Fin n) ℂ) : kernelPenalty γ x A ^ 2 =
      ∑ q : Fin p, ∑ j : Fin p, ‖(if q = j then (1 : ℂ) else 0) -
        hInner (kernelCoordFunctional hγ x A j) (kernelCoordFunctional hγ x A q)‖ ^ 2 := by
  rw [kernelPenalty_sq hγ, Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp only [eq_comm]

/-- Vanishing of the Frobenius penalty characterizes orthonormality of the coordinate functionals
`z_l` in `MooreAronszajnSpace hγ`. -/
theorem kernelPenalty_eq_zero_iff_orthonormal {𝔛 : Type*} {n p : ℕ} {γ : Matrix 𝔛 𝔛 ℂ}
    (hγ : γ.PosSemidef) (x : Fin n → 𝔛) (A : Matrix (Fin p) (Fin n) ℂ) :
    kernelPenalty γ x A = 0 ↔ Orthonormal ℂ (kernelCoordFunctional hγ x A) := by
  rw [← sq_eq_zero_iff, kernelPenalty_sq hγ, orthonormal_iff_ite,
    Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _]
  constructor
  · intro h q j
    have hq := h j (Finset.mem_univ j)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sq_nonneg _] at hq
    have hjq := hq q (Finset.mem_univ q)
    rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hjq
    rw [← hInner_eq_inner, ← hjq]; simp only [eq_comm]
  · intro h q _
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _]
    intro j _; rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, hInner_eq_inner, h j q]
    simp only [eq_comm]

end FrobeniusPenalty

/-! ### Subsection 3.2.2: Gaussian RBF, MMD Alignment, Distortion, and MMD-MA Objective -/

/-- Gaussian radial basis function `G(u, v) = \exp(-t^{-1} ‖u - v‖_{ℂ^p}^2)`. -/
noncomputable def gaussianRBF {p : ℕ} (t : ℝ) (u v : EuclideanSpace ℂ (Fin p)) : ℝ :=
  Real.exp (-t⁻¹ * ‖u - v‖ ^ 2)

/-- Definitional unfolding of `gaussianRBF`. -/
theorem gaussianRBF_def {p : ℕ} (t : ℝ) (u v : EuclideanSpace ℂ (Fin p)) :
    gaussianRBF t u v = Real.exp (-t⁻¹ * ‖u - v‖ ^ 2) := by rfl

/-- Strict positivity of `gaussianRBF`. -/
theorem gaussianRBF_pos {p : ℕ} (t : ℝ) (u v : EuclideanSpace ℂ (Fin p)) :
    0 < gaussianRBF t u v := by rw [gaussianRBF_def]; exact Real.exp_pos _

/-- Nonnegativity of `gaussianRBF`. -/
theorem gaussianRBF_nonneg {p : ℕ} (t : ℝ) (u v : EuclideanSpace ℂ (Fin p)) :
    0 ≤ gaussianRBF t u v := (gaussianRBF_pos t u v).le

/-- Symmetry of `gaussianRBF`. -/
theorem gaussianRBF_symm {p : ℕ} (t : ℝ) (u v : EuclideanSpace ℂ (Fin p)) :
    gaussianRBF t u v = gaussianRBF t v u := by
  rw [gaussianRBF_def, gaussianRBF_def, norm_sub_rev]

/-- Diagonal value `G(u, u) = 1` of the Gaussian RBF. -/
@[simp]
theorem gaussianRBF_self {p : ℕ} (t : ℝ) (u : EuclideanSpace ℂ (Fin p)) :
    gaussianRBF t u u = 1 := by
  rw [gaussianRBF_def, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero]

/-- Confirmation that `gaussianRBF` is not a metric: `G(u, u) = 1 ≠ 0`. -/
theorem gaussianRBF_self_ne_zero {p : ℕ} (t : ℝ) (u : EuclideanSpace ℂ (Fin p)) :
    gaussianRBF t u u ≠ 0 := by rw [gaussianRBF_self]; exact one_ne_zero

/-- Upper bound `G(u, v) ≤ 1` for positive bandwidth `0 < t`. -/
theorem gaussianRBF_le_one_of_pos {p : ℕ} {t : ℝ} (ht : 0 < t)
    (u v : EuclideanSpace ℂ (Fin p)) : gaussianRBF t u v ≤ 1 := by
  rw [gaussianRBF_def, Real.exp_le_one_iff, neg_mul, neg_nonpos]
  exact mul_nonneg (inv_pos.mpr ht).le (sq_nonneg _)

/-- Cross-similarity RBF matrix `G^{(s,k)}_{qj} = G(F^{(s)}(x^{(s)}_q), F^{(k)}(x^{(k)}_j))`. -/
noncomputable def rbfCrossMatrix {𝔛₁ 𝔛₂ : Type*} {n₁ n₂ p : ℕ} (t : ℝ)
    (γ₁ : Matrix 𝔛₁ 𝔛₁ ℂ) (x₁ : Fin n₁ → 𝔛₁) (A₁ : Matrix (Fin p) (Fin n₁) ℂ)
    (γ₂ : Matrix 𝔛₂ 𝔛₂ ℂ) (x₂ : Fin n₂ → 𝔛₂) (A₂ : Matrix (Fin p) (Fin n₂) ℂ) :
    Matrix (Fin n₁) (Fin n₂) ℝ := Matrix.of fun q j ↦
  gaussianRBF t (kernelEmbeddingMap γ₁ x₁ A₁ (x₁ q)) (kernelEmbeddingMap γ₂ x₂ A₂ (x₂ j))

/-- Definitional unfolding of `rbfCrossMatrix`. -/
theorem rbfCrossMatrix_def {𝔛₁ 𝔛₂ : Type*} {n₁ n₂ p : ℕ} (t : ℝ)
    (γ₁ : Matrix 𝔛₁ 𝔛₁ ℂ) (x₁ : Fin n₁ → 𝔛₁) (A₁ : Matrix (Fin p) (Fin n₁) ℂ)
    (γ₂ : Matrix 𝔛₂ 𝔛₂ ℂ) (x₂ : Fin n₂ → 𝔛₂) (A₂ : Matrix (Fin p) (Fin n₂) ℂ) :
    rbfCrossMatrix t γ₁ x₁ A₁ γ₂ x₂ A₂ = Matrix.of fun q j ↦
      gaussianRBF t (kernelEmbeddingMap γ₁ x₁ A₁ (x₁ q))
        (kernelEmbeddingMap γ₂ x₂ A₂ (x₂ j)) := by rfl

/-- Entry evaluation of `rbfCrossMatrix`. -/
@[simp, grind =]
theorem rbfCrossMatrix_apply {𝔛₁ 𝔛₂ : Type*} {n₁ n₂ p : ℕ} (t : ℝ)
    (γ₁ : Matrix 𝔛₁ 𝔛₁ ℂ) (x₁ : Fin n₁ → 𝔛₁) (A₁ : Matrix (Fin p) (Fin n₁) ℂ)
    (γ₂ : Matrix 𝔛₂ 𝔛₂ ℂ) (x₂ : Fin n₂ → 𝔛₂) (A₂ : Matrix (Fin p) (Fin n₂) ℂ)
    (q : Fin n₁) (j : Fin n₂) : rbfCrossMatrix t γ₁ x₁ A₁ γ₂ x₂ A₂ q j =
      gaussianRBF t (kernelEmbeddingMap γ₁ x₁ A₁ (x₁ q))
        (kernelEmbeddingMap γ₂ x₂ A₂ (x₂ j)) := by rfl

/-- Transpose symmetry of `rbfCrossMatrix`. -/
theorem rbfCrossMatrix_transpose {𝔛₁ 𝔛₂ : Type*} {n₁ n₂ p : ℕ} (t : ℝ)
    (γ₁ : Matrix 𝔛₁ 𝔛₁ ℂ) (x₁ : Fin n₁ → 𝔛₁) (A₁ : Matrix (Fin p) (Fin n₁) ℂ)
    (γ₂ : Matrix 𝔛₂ 𝔛₂ ℂ) (x₂ : Fin n₂ → 𝔛₂) (A₂ : Matrix (Fin p) (Fin n₂) ℂ) :
    (rbfCrossMatrix t γ₁ x₁ A₁ γ₂ x₂ A₂)ᵀ = rbfCrossMatrix t γ₂ x₂ A₂ γ₁ x₁ A₁ := by
  ext j q
  rw [Matrix.transpose_apply, rbfCrossMatrix_apply, rbfCrossMatrix_apply, gaussianRBF_symm]

/-- MMD-like alignment discrepancy `\mathfrak{G}(A^{(1)}, A^{(2)})` comparing within-modality
and cross-modality Gaussian RBF similarities. -/
noncomputable def mmdAlignmentFunctional {𝔛₁ 𝔛₂ : Type*} {n₁ n₂ p : ℕ}
    (t : ℝ) (γ₁ : Matrix 𝔛₁ 𝔛₁ ℂ) (x₁ : Fin n₁ → 𝔛₁) (A₁ : Matrix (Fin p) (Fin n₁) ℂ)
    (γ₂ : Matrix 𝔛₂ 𝔛₂ ℂ) (x₂ : Fin n₂ → 𝔛₂) (A₂ : Matrix (Fin p) (Fin n₂) ℂ) : ℝ :=
  ((n₁ : ℝ) ^ 2)⁻¹ * (∑ i : Fin n₁, ∑ j : Fin n₁, rbfCrossMatrix t γ₁ x₁ A₁ γ₁ x₁ A₁ i j) -
    2 / ((n₁ : ℝ) * (n₂ : ℝ)) *
      (∑ i : Fin n₁, ∑ j : Fin n₂, rbfCrossMatrix t γ₁ x₁ A₁ γ₂ x₂ A₂ i j) +
    ((n₂ : ℝ) ^ 2)⁻¹ * (∑ i : Fin n₂, ∑ j : Fin n₂, rbfCrossMatrix t γ₂ x₂ A₂ γ₂ x₂ A₂ i j)

/-- Definitional unfolding of `mmdAlignmentFunctional`. -/
theorem mmdAlignmentFunctional_def {𝔛₁ 𝔛₂ : Type*} {n₁ n₂ p : ℕ}
    (t : ℝ) (γ₁ : Matrix 𝔛₁ 𝔛₁ ℂ) (x₁ : Fin n₁ → 𝔛₁) (A₁ : Matrix (Fin p) (Fin n₁) ℂ)
    (γ₂ : Matrix 𝔛₂ 𝔛₂ ℂ) (x₂ : Fin n₂ → 𝔛₂) (A₂ : Matrix (Fin p) (Fin n₂) ℂ) :
    mmdAlignmentFunctional t γ₁ x₁ A₁ γ₂ x₂ A₂ = ((n₁ : ℝ) ^ 2)⁻¹ *
        (∑ i : Fin n₁, ∑ j : Fin n₁, rbfCrossMatrix t γ₁ x₁ A₁ γ₁ x₁ A₁ i j) -
      2 / ((n₁ : ℝ) * (n₂ : ℝ)) *
        (∑ i : Fin n₁, ∑ j : Fin n₂, rbfCrossMatrix t γ₁ x₁ A₁ γ₂ x₂ A₂ i j) +
      ((n₂ : ℝ) ^ 2)⁻¹ *
        (∑ i : Fin n₂, ∑ j : Fin n₂, rbfCrossMatrix t γ₂ x₂ A₂ γ₂ x₂ A₂ i j) := by rfl

/-- Symmetry of the MMD-like alignment functional `\mathfrak{G}(A^{(1)}, A^{(2)})`. -/
theorem mmdAlignmentFunctional_symm {𝔛₁ 𝔛₂ : Type*} {n₁ n₂ p : ℕ}
    (t : ℝ) (γ₁ : Matrix 𝔛₁ 𝔛₁ ℂ) (x₁ : Fin n₁ → 𝔛₁) (A₁ : Matrix (Fin p) (Fin n₁) ℂ)
    (γ₂ : Matrix 𝔛₂ 𝔛₂ ℂ) (x₂ : Fin n₂ → 𝔛₂) (A₂ : Matrix (Fin p) (Fin n₂) ℂ) :
    mmdAlignmentFunctional t γ₁ x₁ A₁ γ₂ x₂ A₂ = mmdAlignmentFunctional t γ₂ x₂ A₂ γ₁ x₁ A₁ := by
  rw [mmdAlignmentFunctional_def, mmdAlignmentFunctional_def]
  have hcross :
      (∑ i : Fin n₁, ∑ j : Fin n₂, rbfCrossMatrix t γ₁ x₁ A₁ γ₂ x₂ A₂ i j) =
        ∑ j : Fin n₂, ∑ i : Fin n₁, rbfCrossMatrix t γ₂ x₂ A₂ γ₁ x₁ A₁ j i := by
    simp_rw [rbfCrossMatrix_apply]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ gaussianRBF_symm _ _ _
  rw [hcross, mul_comm (n₁ : ℝ) (n₂ : ℝ)]; ring

/-- Exact vanishing of `\mathfrak{G}(A^{(1)}, A^{(2)})` when sample sizes agree and embedded sample
points coincide. -/
theorem mmdAlignmentFunctional_eq_zero_of_embedding_eq {𝔛₁ 𝔛₂ : Type*} {n₁ n₂ p : ℕ}
    (hn : n₁ = n₂) (t : ℝ)
    (γ₁ : Matrix 𝔛₁ 𝔛₁ ℂ) (x₁ : Fin n₁ → 𝔛₁) (A₁ : Matrix (Fin p) (Fin n₁) ℂ)
    (γ₂ : Matrix 𝔛₂ 𝔛₂ ℂ) (x₂ : Fin n₂ → 𝔛₂) (A₂ : Matrix (Fin p) (Fin n₂) ℂ)
    (hF : ∀ i : Fin n₁,
      kernelEmbeddingMap γ₁ x₁ A₁ (x₁ i) = kernelEmbeddingMap γ₂ x₂ A₂ (x₂ (Fin.cast hn i))) :
    mmdAlignmentFunctional t γ₁ x₁ A₁ γ₂ x₂ A₂ = 0 := by
  subst hn; rw [mmdAlignmentFunctional_def]
  have h12 :
      (∑ i : Fin n₁, ∑ j : Fin n₁, rbfCrossMatrix t γ₁ x₁ A₁ γ₂ x₂ A₂ i j) =
        ∑ i : Fin n₁, ∑ j : Fin n₁, rbfCrossMatrix t γ₁ x₁ A₁ γ₁ x₁ A₁ i j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [rbfCrossMatrix_apply, rbfCrossMatrix_apply, hF j]; rfl
  have h22 :
      (∑ i : Fin n₁, ∑ j : Fin n₁, rbfCrossMatrix t γ₂ x₂ A₂ γ₂ x₂ A₂ i j) =
        ∑ i : Fin n₁, ∑ j : Fin n₁, rbfCrossMatrix t γ₁ x₁ A₁ γ₁ x₁ A₁ i j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [rbfCrossMatrix_apply, rbfCrossMatrix_apply, hF i, hF j]; rfl
  rw [h12, h22]; ring

private noncomputable def complexVecToRealProd {p : ℕ} (u : EuclideanSpace ℂ (Fin p)) :
    EuclideanSpace ℝ (Fin p × Fin 2) :=
  WithLp.toLp 2 fun k : Fin p × Fin 2 ↦ if k.2 = 0 then (u k.1).re else (u k.1).im

private lemma norm_sq_complexVecToRealProd_sub {p : ℕ} (u v : EuclideanSpace ℂ (Fin p)) :
    ‖complexVecToRealProd u - complexVecToRealProd v‖ ^ 2 = ‖u - v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [complexVecToRealProd, Real.norm_eq_abs, sq_abs]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [PiLp.sub_apply, Complex.sub_re, Complex.sub_im, sq]; norm_num

private lemma posSemidef_gaussianRBF {p : ℕ} {t : ℝ} (ht : 0 < t) :
    Matrix.PosSemidef (fun u v : EuclideanSpace ℂ (Fin p) ↦ gaussianRBF t u v) := by
  let φ : EuclideanSpace ℂ (Fin p) → EuclideanSpace ℝ (Fin p × Fin 2) := complexVecToRealProd
  have hgram : Matrix.PosSemidef (Matrix.gram ℝ φ) := TauCeti.posSemidef_gram ℝ φ
  have hscaled : Matrix.PosSemidef fun u v ↦ (2 * t⁻¹) * ⟪φ u, φ v⟫_ℝ := by
    have heq : (fun u v ↦ (2 * t⁻¹) * ⟪φ u, φ v⟫_ℝ) = (2 * t⁻¹) • Matrix.gram ℝ φ := by
      ext u v; rw [Matrix.smul_apply, Matrix.gram_apply, smul_eq_mul]
    rw [heq]; exact hgram.smul (mul_nonneg two_pos.le (inv_pos.mpr ht).le)
  have hexp : Matrix.PosSemidef fun u v ↦ Real.exp ((2 * t⁻¹) * ⟪φ u, φ v⟫_ℝ) :=
    hscaled.real_exp
  let w : EuclideanSpace ℂ (Fin p) → ℝ := fun u ↦ Real.exp (-t⁻¹ * ‖φ u‖ ^ 2)
  have hfactor (u v : EuclideanSpace ℂ (Fin p)) :
      gaussianRBF t u v = w u * Real.exp ((2 * t⁻¹) * ⟪φ u, φ v⟫_ℝ) * w v := by
    rw [gaussianRBF_def, ← norm_sq_complexVecToRealProd_sub u v, norm_sub_sq_real]
    change Real.exp (-t⁻¹ * (‖φ u‖ ^ 2 - 2 * ⟪φ u, φ v⟫_ℝ + ‖φ v‖ ^ 2)) =
      Real.exp (-t⁻¹ * ‖φ u‖ ^ 2) * Real.exp (2 * t⁻¹ * ⟪φ u, φ v⟫_ℝ) *
        Real.exp (-t⁻¹ * ‖φ v‖ ^ 2)
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  refine TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mpr
    ⟨fun u v ↦ (star_trivial _).trans (gaussianRBF_symm t u v), fun {ι} _ z x ↦ ?_⟩
  let x' : ι → ℝ := fun i ↦ x i * w (z i)
  have hsum :
      (∑ i : ι, ∑ j : ι, star (x i) * gaussianRBF t (z i) (z j) * x j) = star x' ⬝ᵥ
        ((Matrix.of fun u v ↦ Real.exp ((2 * t⁻¹) * ⟪φ u, φ v⟫_ℝ)).submatrix z z *ᵥ x') := by
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Matrix.of_apply, Pi.star_apply,
      star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hfactor]; dsimp only [x']; ring
  rw [hsum]; exact (hexp.submatrix z).dotProduct_mulVec_nonneg x'

private lemma sum_const_mul_mul_const {α β : Type*} [Fintype α] [Fintype β] (c₁ c₂ : ℝ)
    (f : α → β → ℝ) :
    (∑ i : α, c₁ * ∑ j : β, f i j * c₂) = c₁ * c₂ * ∑ i : α, ∑ j : β, f i j := by
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [← Finset.sum_mul]; ring

/-- Nonnegativity of the MMD-like alignment functional `\mathfrak{G}(A^{(1)}, A^{(2)})` for
positive bandwidth `0 < t`. -/
theorem mmdAlignmentFunctional_nonneg {𝔛₁ 𝔛₂ : Type*} {n₁ n₂ p : ℕ}
    {t : ℝ} (ht : 0 < t) (γ₁ : Matrix 𝔛₁ 𝔛₁ ℂ) (x₁ : Fin n₁ → 𝔛₁) (A₁ : Matrix (Fin p) (Fin n₁) ℂ)
    (γ₂ : Matrix 𝔛₂ 𝔛₂ ℂ) (x₂ : Fin n₂ → 𝔛₂) (A₂ : Matrix (Fin p) (Fin n₂) ℂ) :
    0 ≤ mmdAlignmentFunctional t γ₁ x₁ A₁ γ₂ x₂ A₂ := by
  let z : Fin n₁ ⊕ Fin n₂ → EuclideanSpace ℂ (Fin p) :=
    Sum.elim (fun i ↦ kernelEmbeddingMap γ₁ x₁ A₁ (x₁ i))
      (fun j ↦ kernelEmbeddingMap γ₂ x₂ A₂ (x₂ j))
  let w : Fin n₁ ⊕ Fin n₂ → ℝ := Sum.elim (fun _ ↦ (n₁ : ℝ)⁻¹) (fun _ ↦ -((n₂ : ℝ)⁻¹))
  have hpsd := ((posSemidef_gaussianRBF (p := p) ht).submatrix z).dotProduct_mulVec_nonneg w
  have hquad : star w ⬝ᵥ ((Matrix.of fun a b ↦ gaussianRBF t (z a) (z b)) *ᵥ w) =
      mmdAlignmentFunctional t γ₁ x₁ A₁ γ₂ x₂ A₂ := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, z, w, mul_neg, neg_mul,
      Finset.sum_neg_distrib]
    have h11 := sum_const_mul_mul_const (n₁ : ℝ)⁻¹ (n₁ : ℝ)⁻¹
      fun i j : Fin n₁ ↦ rbfCrossMatrix t γ₁ x₁ A₁ γ₁ x₁ A₁ i j
    have h12 := sum_const_mul_mul_const (n₁ : ℝ)⁻¹ (n₂ : ℝ)⁻¹
      fun i : Fin n₁ ↦ fun j : Fin n₂ ↦ rbfCrossMatrix t γ₁ x₁ A₁ γ₂ x₂ A₂ i j
    have h21 :
        (∑ i : Fin n₂, (n₂ : ℝ)⁻¹ * ∑ j : Fin n₁,
            gaussianRBF t (kernelEmbeddingMap γ₂ x₂ A₂ (x₂ i))
              (kernelEmbeddingMap γ₁ x₁ A₁ (x₁ j)) * (n₁ : ℝ)⁻¹) = (n₁ : ℝ)⁻¹ * (n₂ : ℝ)⁻¹ *
            ∑ i : Fin n₁, ∑ j : Fin n₂, rbfCrossMatrix t γ₁ x₁ A₁ γ₂ x₂ A₂ i j := by
      have hs : (∑ i : Fin n₂, (n₂ : ℝ)⁻¹ * ∑ j : Fin n₁,
            gaussianRBF t (kernelEmbeddingMap γ₂ x₂ A₂ (x₂ i))
              (kernelEmbeddingMap γ₁ x₁ A₁ (x₁ j)) * (n₁ : ℝ)⁻¹) = (n₂ : ℝ)⁻¹ * (n₁ : ℝ)⁻¹ *
            ∑ i : Fin n₂, ∑ j : Fin n₁, rbfCrossMatrix t γ₁ x₁ A₁ γ₂ x₂ A₂ j i := by
        simpa [rbfCrossMatrix_apply, gaussianRBF_symm] using
          sum_const_mul_mul_const (n₂ : ℝ)⁻¹ (n₁ : ℝ)⁻¹
            fun i : Fin n₂ ↦ fun j : Fin n₁ ↦ rbfCrossMatrix t γ₁ x₁ A₁ γ₂ x₂ A₂ j i
      rw [hs, mul_comm (n₂ : ℝ)⁻¹ (n₁ : ℝ)⁻¹, Finset.sum_comm]
    have h22 := sum_const_mul_mul_const (n₂ : ℝ)⁻¹ (n₂ : ℝ)⁻¹
      fun i j : Fin n₂ ↦ rbfCrossMatrix t γ₂ x₂ A₂ γ₂ x₂ A₂ i j
    simp only [rbfCrossMatrix_apply] at h11 h12 h22
    simp_rw [mul_add, mul_neg]
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [h11, h12, h21, h22, mmdAlignmentFunctional_def]
    simp_rw [rbfCrossMatrix_apply]
    have hsq₁ : (n₁ : ℝ)⁻¹ * (n₁ : ℝ)⁻¹ = ((n₁ : ℝ) ^ 2)⁻¹ := by rw [← mul_inv, sq]
    have hsq₂ : (n₂ : ℝ)⁻¹ * (n₂ : ℝ)⁻¹ = ((n₂ : ℝ) ^ 2)⁻¹ := by rw [← mul_inv, sq]
    have hmul : (n₁ : ℝ)⁻¹ * (n₂ : ℝ)⁻¹ = ((n₁ : ℝ) * (n₂ : ℝ))⁻¹ := (mul_inv _ _).symm
    rw [hsq₁, hsq₂, hmul, div_eq_mul_inv]; ring
  simpa only [Matrix.submatrix_apply, Matrix.of_apply] using hpsd.trans_eq hquad

section DistortionAndObjective

open scoped Matrix.Norms.Frobenius

/-- Distortion term `\mathrm{dis}(A) = ‖K - K A^* A K‖_F` measuring how far the embedded inner
product matrix departs from the input sample kernel matrix `K`. -/
noncomputable def kernelDistortion {𝔛 : Type*} {n p : ℕ} (γ : Matrix 𝔛 𝔛 ℂ) (x : Fin n → 𝔛)
    (A : Matrix (Fin p) (Fin n) ℂ) : ℝ :=
  ‖sampleGramMatrix γ x - sampleGramMatrix γ x * Aᴴ * A * sampleGramMatrix γ x‖

/-- Definitional unfolding of `kernelDistortion`. -/
theorem kernelDistortion_def {𝔛 : Type*} {n p : ℕ} (γ : Matrix 𝔛 𝔛 ℂ) (x : Fin n → 𝔛)
    (A : Matrix (Fin p) (Fin n) ℂ) : kernelDistortion γ x A =
      ‖sampleGramMatrix γ x - sampleGramMatrix γ x * Aᴴ * A * sampleGramMatrix γ x‖ := by rfl

/-- Nonnegativity of `kernelDistortion`. -/
theorem kernelDistortion_nonneg {𝔛 : Type*} {n p : ℕ} (γ : Matrix 𝔛 𝔛 ℂ) (x : Fin n → 𝔛)
    (A : Matrix (Fin p) (Fin n) ℂ) : 0 ≤ kernelDistortion γ x A := by
  rw [kernelDistortion_def]; exact norm_nonneg _

/-- Vanishing of `kernelDistortion` when `K A^* A K = K`. -/
theorem kernelDistortion_eq_zero_of_eq {𝔛 : Type*} {n p : ℕ} {γ : Matrix 𝔛 𝔛 ℂ}
    {x : Fin n → 𝔛} {A : Matrix (Fin p) (Fin n) ℂ}
    (h : sampleGramMatrix γ x * Aᴴ * A * sampleGramMatrix γ x = sampleGramMatrix γ x) :
    kernelDistortion γ x A = 0 := by rw [kernelDistortion_def, h, sub_self, norm_zero]

/-- Inner-product identity for the mapped Gram matrix: when `γ` is positive semidefinite,
`(K A^* A K)_{ij} = (F(x_j), F(x_i))_{ℂ^p} = ⟪F(x_i), F(x_j)⟫_ℂ`. -/
theorem sampleGramMatrix_mul_conjTranspose_mul_mul_sampleGramMatrix_apply {𝔛 : Type*} {n p : ℕ}
    {γ : Matrix 𝔛 𝔛 ℂ} (hγ : γ.PosSemidef) (x : Fin n → 𝔛) (A : Matrix (Fin p) (Fin n) ℂ)
    (i j : Fin n) : (sampleGramMatrix γ x * Aᴴ * A * sampleGramMatrix γ x) i j =
      cInner (kernelEmbeddingMap γ x A (x j)) (kernelEmbeddingMap γ x A (x i)) := by
  have hK : (sampleGramMatrix γ x).IsHermitian := (posSemidef_sampleGramMatrix hγ x).isHermitian
  have hprod : sampleGramMatrix γ x * Aᴴ * A * sampleGramMatrix γ x =
      (A * sampleGramMatrix γ x)ᴴ * (A * sampleGramMatrix γ x) := by
    rw [Matrix.conjTranspose_mul, hK.eq, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hprod, Matrix.mul_apply, cInner_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.conjTranspose_apply, starRingEnd_apply, mul_sampleGramMatrix_apply,
    mul_sampleGramMatrix_apply, mul_comm]

/-- Mathlib inner-product form `(K A^* A K)_{ij} = ⟪F(x_i), F(x_j)⟫_ℂ`. -/
theorem sampleGramMatrix_mul_conjTranspose_mul_mul_sampleGramMatrix_apply_inner {𝔛 : Type*}
    {n p : ℕ} {γ : Matrix 𝔛 𝔛 ℂ} (hγ : γ.PosSemidef) (x : Fin n → 𝔛)
    (A : Matrix (Fin p) (Fin n) ℂ) (i j : Fin n) :
    (sampleGramMatrix γ x * Aᴴ * A * sampleGramMatrix γ x) i j =
      ⟪kernelEmbeddingMap γ x A (x i), kernelEmbeddingMap γ x A (x j)⟫_ℂ := by
  rw [sampleGramMatrix_mul_conjTranspose_mul_mul_sampleGramMatrix_apply hγ, cInner_eq_inner]

/-- Squared Frobenius distortion formula comparing `γ(x_i, x_j)` against `⟪F(x_i), F(x_j)⟫_ℂ`. -/
theorem kernelDistortion_sq {𝔛 : Type*} {n p : ℕ} {γ : Matrix 𝔛 𝔛 ℂ} (hγ : γ.PosSemidef)
    (x : Fin n → 𝔛) (A : Matrix (Fin p) (Fin n) ℂ) : kernelDistortion γ x A ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, ‖γ (x i) (x j) -
        cInner (kernelEmbeddingMap γ x A (x j)) (kernelEmbeddingMap γ x A (x i))‖ ^ 2 := by
  rw [kernelDistortion_def, Matrix.frobenius_norm_sq_eq_sum_normSq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.normSq_eq_norm_sq, Matrix.sub_apply, sampleGramMatrix_apply,
    sampleGramMatrix_mul_conjTranspose_mul_mul_sampleGramMatrix_apply hγ]

/-- Vanishing of distortion characterizes exact preservation of pairwise kernel values by embedded
inner products. -/
theorem kernelDistortion_eq_zero_iff {𝔛 : Type*} {n p : ℕ} {γ : Matrix 𝔛 𝔛 ℂ}
    (hγ : γ.PosSemidef) (x : Fin n → 𝔛) (A : Matrix (Fin p) (Fin n) ℂ) :
    kernelDistortion γ x A = 0 ↔ ∀ i j : Fin n, γ (x i) (x j) =
      cInner (kernelEmbeddingMap γ x A (x j)) (kernelEmbeddingMap γ x A (x i)) := by
  rw [← sq_eq_zero_iff, kernelDistortion_sq hγ,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _]
  constructor
  · intro h i j
    have hi := h i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sq_nonneg _] at hi
    have hij := hi j (Finset.mem_univ j)
    rwa [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hij
  · intro h i _
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _]
    intro j _; rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]; exact h i j

end DistortionAndObjective

/-- Full MMD-MA objective function combining alignment discrepancy `\mathfrak{G}`, distortion
`\mathrm{dis}`, and orthonormality penalty `\mathrm{pen}` for two datasets. -/
noncomputable def mmdMaObjective {𝔛₁ 𝔛₂ : Type*} {n₁ n₂ p : ℕ}
    (t lam₁ lam₂ : ℝ) (γ₁ : Matrix 𝔛₁ 𝔛₁ ℂ) (x₁ : Fin n₁ → 𝔛₁) (γ₂ : Matrix 𝔛₂ 𝔛₂ ℂ)
    (x₂ : Fin n₂ → 𝔛₂) (A₁ : Matrix (Fin p) (Fin n₁) ℂ) (A₂ : Matrix (Fin p) (Fin n₂) ℂ) : ℝ :=
  mmdAlignmentFunctional t γ₁ x₁ A₁ γ₂ x₂ A₂ +
    (lam₁ * kernelDistortion γ₁ x₁ A₁ + lam₂ * kernelPenalty γ₁ x₁ A₁) +
    (lam₁ * kernelDistortion γ₂ x₂ A₂ + lam₂ * kernelPenalty γ₂ x₂ A₂)

/-- Definitional unfolding of `mmdMaObjective`. -/
theorem mmdMaObjective_def {𝔛₁ 𝔛₂ : Type*} {n₁ n₂ p : ℕ}
    (t lam₁ lam₂ : ℝ) (γ₁ : Matrix 𝔛₁ 𝔛₁ ℂ) (x₁ : Fin n₁ → 𝔛₁) (γ₂ : Matrix 𝔛₂ 𝔛₂ ℂ)
    (x₂ : Fin n₂ → 𝔛₂) (A₁ : Matrix (Fin p) (Fin n₁) ℂ) (A₂ : Matrix (Fin p) (Fin n₂) ℂ) :
    mmdMaObjective t lam₁ lam₂ γ₁ x₁ γ₂ x₂ A₁ A₂ = mmdAlignmentFunctional t γ₁ x₁ A₁ γ₂ x₂ A₂ +
      (lam₁ * kernelDistortion γ₁ x₁ A₁ + lam₂ * kernelPenalty γ₁ x₁ A₁) +
      (lam₁ * kernelDistortion γ₂ x₂ A₂ + lam₂ * kernelPenalty γ₂ x₂ A₂) := by rfl

/-- Nonnegativity of `mmdMaObjective` whenever `0 < t`, `0 ≤ lam₁`, and `0 ≤ lam₂`. -/
theorem mmdMaObjective_nonneg {𝔛₁ 𝔛₂ : Type*} {n₁ n₂ p : ℕ}
    {t lam₁ lam₂ : ℝ} (ht : 0 < t) (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (γ₁ : Matrix 𝔛₁ 𝔛₁ ℂ) (x₁ : Fin n₁ → 𝔛₁) (γ₂ : Matrix 𝔛₂ 𝔛₂ ℂ) (x₂ : Fin n₂ → 𝔛₂)
    (A₁ : Matrix (Fin p) (Fin n₁) ℂ) (A₂ : Matrix (Fin p) (Fin n₂) ℂ) :
    0 ≤ mmdMaObjective t lam₁ lam₂ γ₁ x₁ γ₂ x₂ A₁ A₂ := by
  rw [mmdMaObjective_def]
  have hmmd := mmdAlignmentFunctional_nonneg ht γ₁ x₁ A₁ γ₂ x₂ A₂
  have hd₁ := mul_nonneg hlam₁ (kernelDistortion_nonneg γ₁ x₁ A₁)
  have hp₁ := mul_nonneg hlam₂ (kernelPenalty_nonneg γ₁ x₁ A₁)
  have hd₂ := mul_nonneg hlam₁ (kernelDistortion_nonneg γ₂ x₂ A₂)
  have hp₂ := mul_nonneg hlam₂ (kernelPenalty_nonneg γ₂ x₂ A₂)
  linarith

/-- Vanishing of `mmdMaObjective` when `0 < t`, `0 < lam₁`, and `0 < lam₂` characterizes
simultaneous vanishing of `\mathfrak{G}`, distortion, and penalty for both datasets. -/
theorem mmdMaObjective_eq_zero_iff {𝔛₁ 𝔛₂ : Type*} {n₁ n₂ p : ℕ}
    {t lam₁ lam₂ : ℝ} (ht : 0 < t) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (γ₁ : Matrix 𝔛₁ 𝔛₁ ℂ) (x₁ : Fin n₁ → 𝔛₁) (γ₂ : Matrix 𝔛₂ 𝔛₂ ℂ) (x₂ : Fin n₂ → 𝔛₂)
    (A₁ : Matrix (Fin p) (Fin n₁) ℂ) (A₂ : Matrix (Fin p) (Fin n₂) ℂ) :
    mmdMaObjective t lam₁ lam₂ γ₁ x₁ γ₂ x₂ A₁ A₂ = 0 ↔
      mmdAlignmentFunctional t γ₁ x₁ A₁ γ₂ x₂ A₂ = 0 ∧
        kernelDistortion γ₁ x₁ A₁ = 0 ∧ kernelPenalty γ₁ x₁ A₁ = 0 ∧
        kernelDistortion γ₂ x₂ A₂ = 0 ∧ kernelPenalty γ₂ x₂ A₂ = 0 := by
  constructor
  · intro h
    rw [mmdMaObjective_def] at h
    have hmmd := mmdAlignmentFunctional_nonneg ht γ₁ x₁ A₁ γ₂ x₂ A₂
    have hd₁ := mul_nonneg hlam₁.le (kernelDistortion_nonneg γ₁ x₁ A₁)
    have hp₁ := mul_nonneg hlam₂.le (kernelPenalty_nonneg γ₁ x₁ A₁)
    have hd₂ := mul_nonneg hlam₁.le (kernelDistortion_nonneg γ₂ x₂ A₂)
    have hp₂ := mul_nonneg hlam₂.le (kernelPenalty_nonneg γ₂ x₂ A₂)
    refine ⟨by linarith, (mul_eq_zero.mp (by linarith)).resolve_left hlam₁.ne',
      (mul_eq_zero.mp (by linarith)).resolve_left hlam₂.ne',
      (mul_eq_zero.mp (by linarith)).resolve_left hlam₁.ne',
      (mul_eq_zero.mp (by linarith)).resolve_left hlam₂.ne'⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    rw [mmdMaObjective_def, h0, h1, h2, h3, h4]; ring

/-- Characterization of global minimizers `(A₁, A₂)` in `Optimization.argminOn Set.univ` of
`mmdMaObjective`. -/
theorem mem_argminOn_mmdMaObjective_iff {𝔛₁ 𝔛₂ : Type*} {n₁ n₂ p : ℕ}
    (t lam₁ lam₂ : ℝ) (γ₁ : Matrix 𝔛₁ 𝔛₁ ℂ) (x₁ : Fin n₁ → 𝔛₁) (γ₂ : Matrix 𝔛₂ 𝔛₂ ℂ)
    (x₂ : Fin n₂ → 𝔛₂) (A₁ : Matrix (Fin p) (Fin n₁) ℂ) (A₂ : Matrix (Fin p) (Fin n₂) ℂ) :
    (A₁, A₂) ∈ Optimization.argminOn Set.univ
        (fun P : Matrix (Fin p) (Fin n₁) ℂ × Matrix (Fin p) (Fin n₂) ℂ ↦
          mmdMaObjective t lam₁ lam₂ γ₁ x₁ γ₂ x₂ P.1 P.2) ↔
      ∀ B₁ : Matrix (Fin p) (Fin n₁) ℂ, ∀ B₂ : Matrix (Fin p) (Fin n₂) ℂ,
        mmdMaObjective t lam₁ lam₂ γ₁ x₁ γ₂ x₂ A₁ A₂ ≤
          mmdMaObjective t lam₁ lam₂ γ₁ x₁ γ₂ x₂ B₁ B₂ := by
  rw [Optimization.mem_argminOn_iff]
  simp only [Set.mem_univ, true_and, true_implies, Prod.forall]

/-- When `0 < t`, `0 ≤ lam₁`, `0 ≤ lam₂` and zero objective value is attained at some pair, a pair
`(A₁, A₂)` lies in `Optimization.argminOn Set.univ` if and only if
`mmdMaObjective ... A₁ A₂ = 0`. -/
theorem mem_argminOn_mmdMaObjective_iff_eq_zero {𝔛₁ 𝔛₂ : Type*} {n₁ n₂ p : ℕ}
    {t lam₁ lam₂ : ℝ} (ht : 0 < t) (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (γ₁ : Matrix 𝔛₁ 𝔛₁ ℂ) (x₁ : Fin n₁ → 𝔛₁) (γ₂ : Matrix 𝔛₂ 𝔛₂ ℂ) (x₂ : Fin n₂ → 𝔛₂)
    (hex0 : ∃ (B₁ : Matrix (Fin p) (Fin n₁) ℂ) (B₂ : Matrix (Fin p) (Fin n₂) ℂ),
      mmdMaObjective t lam₁ lam₂ γ₁ x₁ γ₂ x₂ B₁ B₂ = 0)
    (A₁ : Matrix (Fin p) (Fin n₁) ℂ) (A₂ : Matrix (Fin p) (Fin n₂) ℂ) :
    (A₁, A₂) ∈ Optimization.argminOn Set.univ
        (fun P : Matrix (Fin p) (Fin n₁) ℂ × Matrix (Fin p) (Fin n₂) ℂ ↦
          mmdMaObjective t lam₁ lam₂ γ₁ x₁ γ₂ x₂ P.1 P.2) ↔
      mmdMaObjective t lam₁ lam₂ γ₁ x₁ γ₂ x₂ A₁ A₂ = 0 := by
  have hleast :
      IsLeast ((fun P : Matrix (Fin p) (Fin n₁) ℂ × Matrix (Fin p) (Fin n₂) ℂ ↦
          mmdMaObjective t lam₁ lam₂ γ₁ x₁ γ₂ x₂ P.1 P.2) '' Set.univ) 0 := by
    refine ⟨?_, ?_⟩
    · rcases hex0 with ⟨B₁, B₂, hB⟩; exact ⟨(B₁, B₂), Set.mem_univ _, hB⟩
    · rintro y ⟨⟨B₁, B₂⟩, _, rfl⟩; exact mmdMaObjective_nonneg ht hlam₁ hlam₂ γ₁ x₁ γ₂ x₂ B₁ B₂
  simpa using mem_argminOn_iff_eq_of_isLeast hleast (A₁, A₂)

/-- Exact `mmdMaObjective = 0` achievability and global minimizer witness on heterogeneous aligned
two-point datasets (`𝔛₁ = Fin 2`, `𝔛₂ = Fin 2 → ℝ`) with orthonormal kernel sections and positive
Gaussian bandwidth `0 < t`. -/
theorem exists_mmdMaObjective_eq_zero_and_mem_argminOn {t lam₁ lam₂ : ℝ}
    (ht : 0 < t) (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) :
    let γ₁ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let x₁ : Fin 2 → Fin 2 := id
    let γ₂ : Matrix (Fin 2 → ℝ) (Fin 2 → ℝ) ℂ :=
      Matrix.of fun u v ↦ ((∑ k : Fin 2, u k * v k : ℝ) : ℂ)
    let x₂ : Fin 2 → (Fin 2 → ℝ) := fun i ↦ Pi.single i 1
    ∃ A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ, mmdMaObjective t lam₁ lam₂ γ₁ x₁ γ₂ x₂ A₁ A₂ = 0 ∧
      (A₁, A₂) ∈ Optimization.argminOn Set.univ
          (fun P : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ ↦
            mmdMaObjective t lam₁ lam₂ γ₁ x₁ γ₂ x₂ P.1 P.2) := by
  intro γ₁ x₁ γ₂ x₂; let I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1; refine ⟨I₂, I₂, ?_⟩
  have hK₁ : sampleGramMatrix γ₁ x₁ = 1 := by ext i j; rw [sampleGramMatrix_apply]; rfl
  have hK₂ : sampleGramMatrix γ₂ x₂ = 1 := by
    ext i j; rw [sampleGramMatrix_apply]
    change (Matrix.of fun u v : Fin 2 → ℝ ↦ ((∑ k : Fin 2, u k * v k : ℝ) : ℂ)) (x₂ i) (x₂ j) =
      I₂ i j
    rw [Matrix.of_apply]; fin_cases i <;> fin_cases j <;> simp [I₂, x₂, Fin.sum_univ_two]
  have hF :
      ∀ i : Fin 2, kernelEmbeddingMap γ₁ x₁ I₂ (x₁ i) = kernelEmbeddingMap γ₂ x₂ I₂ (x₂ i) :=
    fun i ↦ by ext l; rw [← mul_sampleGramMatrix_apply, ← mul_sampleGramMatrix_apply, hK₁, hK₂]
  have hmmd0 := mmdAlignmentFunctional_eq_zero_of_embedding_eq rfl t γ₁ x₁ I₂ γ₂ x₂ I₂ hF
  have hdis₁ : kernelDistortion γ₁ x₁ I₂ = 0 := kernelDistortion_eq_zero_of_eq (by simp [I₂, hK₁])
  have hdis₂ : kernelDistortion γ₂ x₂ I₂ = 0 := kernelDistortion_eq_zero_of_eq (by simp [I₂, hK₂])
  have hpen₁ : kernelPenalty γ₁ x₁ I₂ = 0 :=
    kernelPenalty_eq_zero_of_mul_eq_one (by simp [I₂, hK₁])
  have hpen₂ : kernelPenalty γ₂ x₂ I₂ = 0 :=
    kernelPenalty_eq_zero_of_mul_eq_one (by simp [I₂, hK₂])
  have hobj0 : mmdMaObjective t lam₁ lam₂ γ₁ x₁ γ₂ x₂ I₂ I₂ = 0 := by
    rw [mmdMaObjective_def, hmmd0, hdis₁, hdis₂, hpen₁, hpen₂]; ring
  refine ⟨hobj0, ?_⟩
  rw [mem_argminOn_mmdMaObjective_iff_eq_zero ht hlam₁ hlam₂ γ₁ x₁ γ₂ x₂ ⟨I₂, I₂, hobj0⟩]
  exact hobj0

private lemma posDef_nonDiagonalWitnessKernel :
    Matrix.PosDef (![![2, 1 + Complex.I], ![1 - Complex.I, 2]] : Matrix (Fin 2) (Fin 2) ℂ) := by
  let K : Matrix (Fin 2) (Fin 2) ℂ := ![![2, 1 + Complex.I], ![1 - Complex.I, 2]]
  have hHerm : Matrix.IsHermitian K := by
    ext i j
    rw [Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> simp [K, sub_eq_add_neg]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hsum : star x ⬝ᵥ (K *ᵥ x) =
      ((‖x 0‖ ^ 2 + ‖x 0 + (1 + Complex.I) * x 1‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, K]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    apply Complex.ext <;> simp <;> ring
  rw [hsum, Complex.pos_iff, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  by_cases hx0 : x 0 = 0
  · have hx1 : x 1 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i <;> simp [hx0, h])
    have h1I : (1 + Complex.I : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h
      norm_num at this
    have hpos : 0 < ‖x 0 + (1 + Complex.I) * x 1‖ ^ 2 := by
      rw [hx0, zero_add, norm_mul]
      exact sq_pos_of_pos (mul_pos (norm_pos_iff.mpr h1I) (norm_pos_iff.mpr hx1))
    linarith [sq_nonneg ‖x 0‖]
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hx0)) (sq_nonneg _)

/-- Exact `mmdMaObjective = 0` achievability and global minimizer witness on non-diagonal,
non-real Hermitian positive definite kernels `γ₁ = γ₂ = ![![2, 1 + i], ![1 - i, 2]]` over
`Fin 2` with `0 < t`, `0 ≤ lam₁`, and `0 ≤ lam₂`. -/
theorem exists_posDef_mmdMaObjective_eq_zero_and_mem_argminOn {t lam₁ lam₂ : ℝ}
    (ht : 0 < t) (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) :
    let γ₁ : Matrix (Fin 2) (Fin 2) ℂ := ![![2, 1 + Complex.I], ![1 - Complex.I, 2]]
    let γ₂ : Matrix (Fin 2) (Fin 2) ℂ := ![![2, 1 + Complex.I], ![1 - Complex.I, 2]]
    Matrix.PosDef γ₁ ∧ Matrix.PosDef γ₂ ∧ ¬ Matrix.IsDiag γ₁ ∧
      ∃ A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ, mmdMaObjective t lam₁ lam₂ γ₁ id γ₂ id A₁ A₂ = 0 ∧
        (A₁, A₂) ∈ Optimization.argminOn Set.univ
          (fun P : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ ↦
            mmdMaObjective t lam₁ lam₂ γ₁ id γ₂ id P.1 P.2) := by
  intro γ₁ γ₂
  have hγ₁ : Matrix.PosDef γ₁ := posDef_nonDiagonalWitnessKernel
  have hγ₂ : Matrix.PosDef γ₂ := posDef_nonDiagonalWitnessKernel
  have hNotDiag : ¬ Matrix.IsDiag γ₁ := by
    intro hdiag
    have h01 : γ₁ 0 1 = 0 := hdiag (by decide : (0 : Fin 2) ≠ 1)
    have hre := congrArg Complex.re h01
    norm_num [γ₁] at hre
  refine ⟨hγ₁, hγ₂, hNotDiag, ?_⟩
  let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hs_conj : starRingEnd ℂ s = s := Complex.conj_ofReal _
  have hs2 : s ^ 2 = 2 := by
    dsimp only [s]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  let A : Matrix (Fin 2) (Fin 2) ℂ := ![![1, -(1 + Complex.I) / 2], ![0, s⁻¹]]
  have hAK :
      A * γ₁ = Matrix.of ![![1, 0], ![(1 - Complex.I) / s, s]] := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
    fin_cases i <;> fin_cases j
    · simp [A, γ₁]; ring_nf; rw [Complex.I_sq]; norm_num
    · simp [A, γ₁]
    · simp [A, γ₁]; ring
    · suffices s⁻¹ * 2 = s by simpa [A, γ₁]
      rw [← hs2, sq, ← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul]
  have hAKA : A * γ₁ * Aᴴ = 1 := by
    rw [hAK]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j
    · simp [A]
    · simp [A]
    · simp [A]; field_simp [hs_ne]; rw [hs2]; ring
    · suffices s * s⁻¹ = 1 by simpa [A, hs_conj]
      exact mul_inv_cancel₀ hs_ne
  have hKAH :
      γ₁ * Aᴴ = Matrix.of ![![1, (1 + Complex.I) / s], ![0, s]] := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
    simp only [Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j
    · simp [A, γ₁]; ring_nf; rw [Complex.I_sq]; norm_num
    · simp [A, γ₁, hs_conj]; field_simp [hs_ne]
    · simp [A, γ₁]; ring
    · suffices 2 * s⁻¹ = s by simpa [A, γ₁, hs_conj]
      rw [← hs2, sq, mul_assoc, mul_inv_cancel₀ hs_ne, mul_one]
  have hKAAK : γ₁ * Aᴴ * A * γ₁ = γ₁ := by
    rw [Matrix.mul_assoc (γ₁ * Aᴴ) A γ₁, hKAH, hAK]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.of_apply]
    fin_cases i <;> fin_cases j
    · suffices 1 + (1 + Complex.I) / s * ((1 - Complex.I) / s) = 2 by simpa [γ₁]
      field_simp [hs_ne]; ring_nf; rw [Complex.I_sq, hs2]; norm_num
    · suffices (1 + Complex.I) / s * s = 1 + Complex.I by simpa [γ₁]
      field_simp [hs_ne]
    · suffices s * ((1 - Complex.I) / s) = 1 - Complex.I by simpa [γ₁]
      field_simp [hs_ne]
    · suffices s * s = 2 by simpa [γ₁]
      rw [← sq, hs2]
  have hGram₁ : sampleGramMatrix γ₁ id = γ₁ := by ext i j; rfl
  have hdis₁ : kernelDistortion γ₁ id A = 0 :=
    kernelDistortion_eq_zero_of_eq (by rw [hGram₁, hKAAK])
  have hpen₁ : kernelPenalty γ₁ id A = 0 :=
    kernelPenalty_eq_zero_of_mul_eq_one (by rw [hGram₁, hAKA])
  have hmmd0 : mmdAlignmentFunctional t γ₁ id A γ₂ id A = 0 :=
    mmdAlignmentFunctional_eq_zero_of_embedding_eq rfl t γ₁ id A γ₂ id A fun _ ↦ rfl
  have hobj0 : mmdMaObjective t lam₁ lam₂ γ₁ id γ₂ id A A = 0 := by
    rw [mmdMaObjective_def, hmmd0, hdis₁, hpen₁]; ring
  refine ⟨A, A, hobj0, ?_⟩
  rw [mem_argminOn_mmdMaObjective_iff_eq_zero ht hlam₁ hlam₂ γ₁ id γ₂ id ⟨A, A, hobj0⟩]
  exact hobj0

/-! ### Subsection 3.2.2: Complex-Domain Four-Modality Coupling -/

/-- Canonical real-part inclusion `EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)`. -/
noncomputable def complexOfReal {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun k ↦ (u k : ℂ))

/-- Definitional unfolding of `complexOfReal`. -/
theorem complexOfReal_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    complexOfReal u = WithLp.toLp 2 (fun k ↦ (u k : ℂ)) := by rfl

/-- Coordinate evaluation of `complexOfReal`. -/
@[simp, grind =]
theorem complexOfReal_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    complexOfReal u k = (u k : ℂ) := by rfl

/-- Canonical imaginary-part inclusion `EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)`. -/
noncomputable def complexOfImag {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun k ↦ Complex.I * (v k : ℂ))

/-- Definitional unfolding of `complexOfImag`. -/
theorem complexOfImag_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    complexOfImag v = WithLp.toLp 2 (fun k ↦ Complex.I * (v k : ℂ)) := by rfl

/-- Coordinate evaluation of `complexOfImag`. -/
@[simp, grind =]
theorem complexOfImag_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    complexOfImag v k = Complex.I * (v k : ℂ) := by rfl

/-- Coordinatewise real part projection `EuclideanSpace ℂ (Fin d) → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def realPartVec {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k ↦ (z k).re)

/-- Definitional unfolding of `realPartVec`. -/
theorem realPartVec_def {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) :
    realPartVec z = WithLp.toLp 2 (fun k ↦ (z k).re) := by rfl

/-- Coordinate evaluation of `realPartVec`. -/
@[simp, grind =]
theorem realPartVec_apply {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) (k : Fin d) :
    realPartVec z k = (z k).re := by rfl

/-- Coordinatewise imaginary projection `EuclideanSpace ℂ (Fin d) → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def imagPartVec {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k ↦ (z k).im)

/-- Definitional unfolding of `imagPartVec`. -/
theorem imagPartVec_def {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) :
    imagPartVec z = WithLp.toLp 2 (fun k ↦ (z k).im) := by rfl

/-- Coordinate evaluation of `imagPartVec`. -/
@[simp, grind =]
theorem imagPartVec_apply {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) (k : Fin d) :
    imagPartVec z k = (z k).im := by rfl

/-- Cartesian reconstruction `z = complexOfReal (realPartVec z) + complexOfImag (imagPartVec z)` in
`EuclideanSpace ℂ (Fin d)`. -/
theorem complexVec_eq_complexOfReal_add_complexOfImag {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) :
    z = complexOfReal (realPartVec z) + complexOfImag (imagPartVec z) := by
  ext k
  rw [PiLp.add_apply, complexOfReal_apply, complexOfImag_apply, realPartVec_apply,
    imagPartVec_apply, mul_comm Complex.I _]
  exact (Complex.re_add_im (z k)).symm

/-- Induced real-domain embedding `\mathrm{Re}\,\mathfrak{X}_s \to \mathbb{R}^p`. -/
noncomputable def kernelEmbeddingReMap {d n p : ℕ}
    (γ : Matrix (EuclideanSpace ℂ (Fin d)) (EuclideanSpace ℂ (Fin d)) ℂ)
    (x : Fin n → EuclideanSpace ℂ (Fin d)) (A : Matrix (Fin p) (Fin n) ℂ)
    (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin p) :=
  realPartVec (kernelEmbeddingMap γ x A (complexOfReal u))

/-- Definitional unfolding of `kernelEmbeddingReMap`. -/
theorem kernelEmbeddingReMap_def {d n p : ℕ}
    (γ : Matrix (EuclideanSpace ℂ (Fin d)) (EuclideanSpace ℂ (Fin d)) ℂ)
    (x : Fin n → EuclideanSpace ℂ (Fin d)) (A : Matrix (Fin p) (Fin n) ℂ)
    (u : EuclideanSpace ℝ (Fin d)) : kernelEmbeddingReMap γ x A u =
      realPartVec (kernelEmbeddingMap γ x A (complexOfReal u)) := by rfl

/-- Coordinate evaluation of `kernelEmbeddingReMap`. -/
@[simp, grind =]
theorem kernelEmbeddingReMap_apply {d n p : ℕ}
    (γ : Matrix (EuclideanSpace ℂ (Fin d)) (EuclideanSpace ℂ (Fin d)) ℂ)
    (x : Fin n → EuclideanSpace ℂ (Fin d)) (A : Matrix (Fin p) (Fin n) ℂ)
    (u : EuclideanSpace ℝ (Fin d)) (l : Fin p) :
    kernelEmbeddingReMap γ x A u l = (kernelEmbeddingMap γ x A (complexOfReal u) l).re := by rfl

/-- Induced imaginary-domain embedding `\mathrm{Im}\,\mathfrak{X}_s \to \mathbb{R}^p`. -/
noncomputable def kernelEmbeddingImMap {d n p : ℕ}
    (γ : Matrix (EuclideanSpace ℂ (Fin d)) (EuclideanSpace ℂ (Fin d)) ℂ)
    (x : Fin n → EuclideanSpace ℂ (Fin d)) (A : Matrix (Fin p) (Fin n) ℂ)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin p) :=
  imagPartVec (kernelEmbeddingMap γ x A (complexOfImag v))

/-- Definitional unfolding of `kernelEmbeddingImMap`. -/
theorem kernelEmbeddingImMap_def {d n p : ℕ}
    (γ : Matrix (EuclideanSpace ℂ (Fin d)) (EuclideanSpace ℂ (Fin d)) ℂ)
    (x : Fin n → EuclideanSpace ℂ (Fin d)) (A : Matrix (Fin p) (Fin n) ℂ)
    (v : EuclideanSpace ℝ (Fin d)) : kernelEmbeddingImMap γ x A v =
      imagPartVec (kernelEmbeddingMap γ x A (complexOfImag v)) := by rfl

/-- Coordinate evaluation of `kernelEmbeddingImMap`. -/
@[simp, grind =]
theorem kernelEmbeddingImMap_apply {d n p : ℕ}
    (γ : Matrix (EuclideanSpace ℂ (Fin d)) (EuclideanSpace ℂ (Fin d)) ℂ)
    (x : Fin n → EuclideanSpace ℂ (Fin d)) (A : Matrix (Fin p) (Fin n) ℂ)
    (v : EuclideanSpace ℝ (Fin d)) (l : Fin p) :
    kernelEmbeddingImMap γ x A v l = (kernelEmbeddingMap γ x A (complexOfImag v) l).im := by rfl

/-- Exact coordinatewise complex reconstruction
`F(z)_l = \mathrm{Re}(F(z)_l) + i\,\mathrm{Im}(F(z)_l)` for any complex-domain kernel embedding
`kernelEmbeddingMap γ x A`. -/
theorem kernelEmbeddingMap_apply_eq_re_add_I_mul_im {d n p : ℕ}
    (γ : Matrix (EuclideanSpace ℂ (Fin d)) (EuclideanSpace ℂ (Fin d)) ℂ)
    (x : Fin n → EuclideanSpace ℂ (Fin d)) (A : Matrix (Fin p) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin d)) (l : Fin p) :
    kernelEmbeddingMap γ x A z l = (realPartVec (kernelEmbeddingMap γ x A z) l : ℂ) +
      Complex.I * (imagPartVec (kernelEmbeddingMap γ x A z) l : ℂ) := by
  rw [realPartVec_apply, imagPartVec_apply, mul_comm Complex.I _]
  exact (Complex.re_add_im (kernelEmbeddingMap γ x A z l)).symm

/-- Vector-valued complex reconstruction of `kernelEmbeddingMap γ x A z` from its real and
imaginary projections into `EuclideanSpace ℝ (Fin p)`. -/
theorem kernelEmbeddingMap_eq_complexOfReal_add_complexOfImag {d n p : ℕ}
    (γ : Matrix (EuclideanSpace ℂ (Fin d)) (EuclideanSpace ℂ (Fin d)) ℂ)
    (x : Fin n → EuclideanSpace ℂ (Fin d)) (A : Matrix (Fin p) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin d)) : kernelEmbeddingMap γ x A z =
      complexOfReal (realPartVec (kernelEmbeddingMap γ x A z)) +
        complexOfImag (imagPartVec (kernelEmbeddingMap γ x A z)) :=
  complexVec_eq_complexOfReal_add_complexOfImag (kernelEmbeddingMap γ x A z)

/-- The four coupled real-valued component embeddings induced by two complex-domain kernel maps
`(γ₁, x₁, A₁)` and `(γ₂, x₂, A₂)` on `ℂ^{d₁}` and `ℂ^{d₂}`. -/
noncomputable def fourModalityEmbeddings {d₁ d₂ n₁ n₂ p : ℕ}
    (γ₁ : Matrix (EuclideanSpace ℂ (Fin d₁)) (EuclideanSpace ℂ (Fin d₁)) ℂ)
    (x₁ : Fin n₁ → EuclideanSpace ℂ (Fin d₁)) (A₁ : Matrix (Fin p) (Fin n₁) ℂ)
    (γ₂ : Matrix (EuclideanSpace ℂ (Fin d₂)) (EuclideanSpace ℂ (Fin d₂)) ℂ)
    (x₂ : Fin n₂ → EuclideanSpace ℂ (Fin d₂)) (A₂ : Matrix (Fin p) (Fin n₂) ℂ) :
    (EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin p)) ×
      (EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin p)) ×
      (EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin p)) ×
      (EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin p)) :=
  (kernelEmbeddingReMap γ₁ x₁ A₁, kernelEmbeddingImMap γ₁ x₁ A₁,
    kernelEmbeddingReMap γ₂ x₂ A₂, kernelEmbeddingImMap γ₂ x₂ A₂)

/-- Definitional unfolding of `fourModalityEmbeddings`. -/
theorem fourModalityEmbeddings_def {d₁ d₂ n₁ n₂ p : ℕ}
    (γ₁ : Matrix (EuclideanSpace ℂ (Fin d₁)) (EuclideanSpace ℂ (Fin d₁)) ℂ)
    (x₁ : Fin n₁ → EuclideanSpace ℂ (Fin d₁)) (A₁ : Matrix (Fin p) (Fin n₁) ℂ)
    (γ₂ : Matrix (EuclideanSpace ℂ (Fin d₂)) (EuclideanSpace ℂ (Fin d₂)) ℂ)
    (x₂ : Fin n₂ → EuclideanSpace ℂ (Fin d₂)) (A₂ : Matrix (Fin p) (Fin n₂) ℂ) :
    fourModalityEmbeddings γ₁ x₁ A₁ γ₂ x₂ A₂ =
      (kernelEmbeddingReMap γ₁ x₁ A₁, kernelEmbeddingImMap γ₁ x₁ A₁,
        kernelEmbeddingReMap γ₂ x₂ A₂, kernelEmbeddingImMap γ₂ x₂ A₂) := by rfl

/-- Concrete non-degenerate witness on `EuclideanSpace ℂ (Fin 2)` for `fourModalityEmbeddings`
and `kernelEmbeddingMap_eq_complexOfReal_add_complexOfImag` evaluated on a non-real complex
vector with positive semidefinite complex inner-product kernels and non-real weight matrix. -/
theorem fourModalityEmbeddings_witness :
    let γ₁ : Matrix (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) ℂ :=
      Matrix.of fun u v ↦ ⟪u, v⟫_ℂ
    let x₁ : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun i ↦ WithLp.toLp 2 (Pi.single i (1 : ℂ))
    let A₁ : Matrix (Fin 2) (Fin 2) ℂ := ![![1, Complex.I], ![-Complex.I, 1]]
    let γ₂ : Matrix (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) ℂ := γ₁
    let x₂ : Fin 2 → EuclideanSpace ℂ (Fin 2) := x₁
    let A₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let z : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1 + Complex.I, 2 - Complex.I]
    let emb := fourModalityEmbeddings γ₁ x₁ A₁ γ₂ x₂ A₂
    Matrix.PosSemidef γ₁ ∧
      z ≠ complexOfReal (realPartVec z) ∧
      kernelEmbeddingMap γ₁ x₁ A₁ z =
        complexOfReal (realPartVec (kernelEmbeddingMap γ₁ x₁ A₁ z)) +
          complexOfImag (imagPartVec (kernelEmbeddingMap γ₁ x₁ A₁ z)) ∧
      kernelEmbeddingMap γ₁ x₁ A₁ z =
        WithLp.toLp 2 ![2 + 3 * Complex.I, 3 - 2 * Complex.I] ∧
      emb.1 (realPartVec z) = WithLp.toLp 2 ![1, 2] ∧
      emb.2.1 (imagPartVec z) = WithLp.toLp 2 ![1, -1] ∧
      emb.2.2.1 (realPartVec z) = WithLp.toLp 2 ![1, 2] ∧
      emb.2.2.2 (imagPartVec z) = WithLp.toLp 2 ![1, -1] := by
  intro γ₁ x₁ A₁ γ₂ x₂ A₂ z emb
  have hγ₁ : Matrix.PosSemidef γ₁ := by
    refine ⟨?_, fun y ↦ ?_⟩
    · ext u v
      rw [Matrix.conjTranspose_apply]
      change star ⟪v, u⟫_ℂ = ⟪u, v⟫_ℂ
      rw [← starRingEnd_apply, inner_conj_symm]
    · let S : EuclideanSpace ℂ (Fin 2) := ∑ u ∈ y.support, y u • u
      have hS : (y.sum fun u yu ↦ y.sum fun v yv ↦ star yu * γ₁ u v * yv) =
          ((‖S‖ ^ 2 : ℝ) : ℂ) := by
        calc (y.sum fun u yu ↦ y.sum fun v yv ↦ star yu * γ₁ u v * yv)
            = ∑ u ∈ y.support, ∑ v ∈ y.support, ⟪y u • u, y v • v⟫_ℂ := by
                rw [Finsupp.sum]
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [Finsupp.sum]
                refine Finset.sum_congr rfl fun v _ ↦ ?_
                rw [inner_smul_left, inner_smul_right, starRingEnd_apply]
                change star (y u) * ⟪u, v⟫_ℂ * y v = star (y u) * (y v * ⟪u, v⟫_ℂ)
                ring
          _ = ⟪S, S⟫_ℂ := by simp only [S, sum_inner, inner_sum]; rw [Finset.sum_comm]
          _ = ((‖S‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
      rw [hS]
      exact Complex.zero_le_real.mpr (sq_nonneg _)
  have hz_nonreal : z ≠ complexOfReal (realPartVec z) := by
    intro hEq
    have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) hEq
    have him := congrArg Complex.im h0
    simp [z] at him
  have hgram_eval (w : EuclideanSpace ℂ (Fin 2)) :
      γ₁ (x₁ 0) w = w 0 ∧ γ₁ (x₁ 1) w = w 1 := by
    constructor <;>
    · change ⟪x₁ _, w⟫_ℂ = _
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [x₁]
  have hF₁z :
      kernelEmbeddingMap γ₁ x₁ A₁ z =
        WithLp.toLp 2 ![2 + 3 * Complex.I, 3 - 2 * Complex.I] := by
    ext l
    rw [kernelEmbeddingMap_apply, Fin.sum_univ_two, (hgram_eval z).1, (hgram_eval z).2]
    fin_cases l <;> simp [A₁, z] <;> ring_nf <;> rw [Complex.I_sq] <;> ring
  have hemb1 : emb.1 (realPartVec z) = WithLp.toLp 2 ![1, 2] := by
    ext l
    change (kernelEmbeddingMap γ₁ x₁ A₁ (complexOfReal (realPartVec z)) l).re = _
    rw [kernelEmbeddingMap_apply, Fin.sum_univ_two,
      (hgram_eval (complexOfReal (realPartVec z))).1,
      (hgram_eval (complexOfReal (realPartVec z))).2]
    fin_cases l <;> simp [A₁, z]
  have hemb21 : emb.2.1 (imagPartVec z) = WithLp.toLp 2 ![1, -1] := by
    ext l
    change (kernelEmbeddingMap γ₁ x₁ A₁ (complexOfImag (imagPartVec z)) l).im = _
    rw [kernelEmbeddingMap_apply, Fin.sum_univ_two,
      (hgram_eval (complexOfImag (imagPartVec z))).1,
      (hgram_eval (complexOfImag (imagPartVec z))).2]
    fin_cases l <;> simp [A₁, z]
  have hemb221 : emb.2.2.1 (realPartVec z) = WithLp.toLp 2 ![1, 2] := by
    ext l
    change (kernelEmbeddingMap γ₂ x₂ A₂ (complexOfReal (realPartVec z)) l).re = _
    dsimp only [γ₂, x₂]
    rw [kernelEmbeddingMap_apply, Fin.sum_univ_two,
      (hgram_eval (complexOfReal (realPartVec z))).1,
      (hgram_eval (complexOfReal (realPartVec z))).2]
    fin_cases l <;> simp [A₂, z]
  have hemb222 : emb.2.2.2 (imagPartVec z) = WithLp.toLp 2 ![1, -1] := by
    ext l
    change (kernelEmbeddingMap γ₂ x₂ A₂ (complexOfImag (imagPartVec z)) l).im = _
    dsimp only [γ₂, x₂]
    rw [kernelEmbeddingMap_apply, Fin.sum_univ_two,
      (hgram_eval (complexOfImag (imagPartVec z))).1,
      (hgram_eval (complexOfImag (imagPartVec z))).2]
    fin_cases l <;> simp [A₂, z]
  exact ⟨hγ₁, hz_nonreal, kernelEmbeddingMap_eq_complexOfReal_add_complexOfImag γ₁ x₁ A₁ z,
    hF₁z, hemb1, hemb21, hemb221, hemb222⟩

end Papers.arxiv_2510_26631
