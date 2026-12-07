module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Wei, Alec Dektor, Chungen Shen,
   Zaiwen Wen, Chao Yang, "Numerical Optimization for Tensor Disentanglement", arXiv:2508.19409,
   https://arxiv.org/abs/2508.19409v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19409.TensorOperators
public import Papers.arxiv_2508_19409.SpectralObjectives
public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.HoffmanWielandt

/-!
# Tensor Disentanglement: Unconstrained Parameterization and Euclidean Gradient

This module formalizes Section 3 (*Unconstrained optimization*, lines 222–347) of Wei, Dektor,
Shen, Wen, and Yang (`arXiv:2508.19409v1`, *Numerical Optimization for Tensor Disentanglement*).

Given the spectral disentangling cost $f(Q) = \sum_{i=1}^m \phi(\sigma_i(\mathbf{A}(QX)))$
on $O(lr)$, we formalize:
1. The skew-symmetric matrix parameterization $B(s)$ from strictly lower-triangular coordinates
   $s \in \mathbb{R}^{n(n-1)/2}$, orthogonality $e^B \in O(n)$ for $B^\top = -B$, the unconstrained
   objective $g(s) = f(e^{B(s)})$, and its chain-rule Fréchet derivative at $s = 0$ where
   $D(\exp)_0 = \mathrm{id}$.
2. Theorem 3.1: the closed-form
   Euclidean gradient $\nabla_Q f(Q) = \mathbf{A}^{-1}(U \phi'(\Sigma) V^\top) X^\top$, the cyclic
   trace / Frobenius inner-product identity (Equation 3.6), the Fréchet differentiability of $f$
   at any $Q$ where $\mathbf{A}(QX)$ has simple strictly positive singular values, and Riesz
   uniqueness of $\nabla_Q f(Q)$.
3. Algorithm 1: the three-step Euclidean gradient evaluation
   procedure and its equivalence with `euclideanGrad`.

## Main declarations

* `Papers.arxiv_2508_19409.IsSkewSymmetric`,
  `Papers.arxiv_2508_19409.skewMatrixEquivLowerTri`,
  `Papers.arxiv_2508_19409.finrank_skewSymmetric`: skew-symmetric matrices and their
  $n(n-1)/2$-dimensional strictly lower-triangular parameterization.
* `Papers.arxiv_2508_19409.exp_mem_orthogonalGroup_of_skew`,
  `Papers.arxiv_2508_19409.unconstrainedDisentangleCost`,
  `Papers.arxiv_2508_19409.hasFDerivAt_matrix_exp_zero`,
  `Papers.arxiv_2508_19409.hasFDerivAt_unconstrainedDisentangleCost_zero`: matrix exponential
  orthogonality and unconstrained objective derivative at $s = 0$.
* `Papers.arxiv_2508_19409.euclideanGrad`,
  `Papers.arxiv_2508_19409.euclideanGradCLM`,
  `Papers.arxiv_2508_19409.cyclic_trace_euclideanGrad`,
  `Papers.arxiv_2508_19409.hasFDerivAt_spectralDisentangleCost`,
  `Papers.arxiv_2508_19409.euclideanGrad_unique`: Theorem 3.1, Equation (3.6), Fréchet
  derivative of `spectralDisentangleCost`, and gradient uniqueness.
* `Papers.arxiv_2508_19409.euclideanGradAlg`,
  `Papers.arxiv_2508_19409.euclideanGradAlg_eq_euclideanGrad`: Algorithm 1 and its agreement
  with `euclideanGrad`.

## Source correspondence

* Section 3, lines 227–238 and 262: `IsSkewSymmetric`, `skewMatrixEquivLowerTri`,
  `finrank_skewSymmetric`, `exp_mem_orthogonalGroup_of_skew`, `unconstrainedDisentangleCost`,
  `hasFDerivAt_matrix_exp_zero`, `hasFDerivAt_unconstrainedDisentangleCost_zero`.
* Section 3, Theorem 3.1 (`\label{thm:euclidean_grad}`, lines 269–309): `euclideanGrad`,
  `euclideanGradCLM`,
  `cyclic_trace_euclideanGrad`, `hasFDerivAt_spectralDisentangleCost`,
  `hasFDerivAt_spectralDisentangleCost_apply`, `euclideanGrad_unique`.
* Section 3, Algorithm 1 (`\label{alg:Euclidean_grad}`, lines 314–327): `euclideanGradAlg`,
  `euclideanGradAlg_eq_euclideanGrad`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_19409

open scoped Matrix Kronecker InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Skew-Symmetric Matrix Parameterization and Matrix Exponential -/

section SkewParam

/-- Predicate asserting that a real square matrix `B` is skew-symmetric ($B^\top = -B$). -/
@[expose] def IsSkewSymmetric {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Bᵀ = -B

/-- Definitional expansion of `IsSkewSymmetric`. -/
theorem isSkewSymmetric_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    IsSkewSymmetric B ↔ Bᵀ = -B := Iff.rfl

/-- Entrywise characterization of `IsSkewSymmetric`. -/
theorem isSkewSymmetric_iff_entries {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    IsSkewSymmetric B ↔ ∀ i j : Fin n, B j i = -B i j := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ Matrix.ext fun i j ↦ ?_⟩
  · simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun h i) j
  · simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h i j

/-- Diagonal entries of a skew-symmetric real matrix vanish. -/
theorem IsSkewSymmetric.diag_eq_zero {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsSkewSymmetric B) (i : Fin n) : B i i = 0 := by
  have h := (isSkewSymmetric_iff_entries B).mp hB i i
  linarith

/-- The trace of a skew-symmetric real matrix vanishes. -/
theorem IsSkewSymmetric.trace_eq_zero {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsSkewSymmetric B) : B.trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, hB.diag_eq_zero, Finset.sum_const_zero]

/-- Submodule of skew-symmetric real matrices indexed by a finite type `α`. -/
@[expose] def skewSymmetricSubmoduleOf (α : Type*) :
    Submodule ℝ (Matrix α α ℝ) where
  carrier := {B | Bᵀ = -B}
  zero_mem' := by simp [Matrix.transpose_zero]
  add_mem' {a b} ha hb := by
    change aᵀ = -a at ha
    change bᵀ = -b at hb
    change (a + b)ᵀ = -(a + b)
    rw [Matrix.transpose_add, ha, hb, neg_add]
  smul_mem' c {a} ha := by
    change aᵀ = -a at ha
    change (c • a)ᵀ = -(c • a)
    rw [Matrix.transpose_smul, ha, smul_neg]

/-- Submodule of `n × n` real skew-symmetric matrices. -/
@[expose] def skewSymmetricSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  skewSymmetricSubmoduleOf (Fin n)

/-- Skew-symmetric matrix $B(s)$ reconstructed from strictly lower-triangular coordinates on a
linearly ordered index type `α`. -/
@[expose] def skewMatrixOfLowerTriOf {α : Type*} [LinearOrder α]
    (s : {p : α × α // p.2 < p.1} → ℝ) : Matrix α α ℝ :=
  Matrix.of fun i j ↦
    if hij : j < i then s ⟨(i, j), hij⟩
    else if hji : i < j then -s ⟨(j, i), hji⟩
    else 0

/-- Skew-symmetric matrix $B(s)$ reconstructed from strictly lower-triangular coordinates
`s : {p : Fin n × Fin n // p.2 < p.1} → ℝ`, with $B(s)_{ij} = s_{ij}$ for $j < i$,
$B(s)_{ij} = -s_{ji}$ for $i < j$, and $B(s)_{ii} = 0$. -/
@[expose] def skewMatrixOfLowerTri {n : ℕ}
    (s : {p : Fin n × Fin n // p.2 < p.1} → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  skewMatrixOfLowerTriOf s

/-- Definitional matrix-constructor formula for `skewMatrixOfLowerTri`. -/
theorem skewMatrixOfLowerTri_def {n : ℕ}
    (s : {p : Fin n × Fin n // p.2 < p.1} → ℝ) :
    skewMatrixOfLowerTri s = Matrix.of fun i j ↦
      if hij : j < i then s ⟨(i, j), hij⟩
      else if hji : i < j then -s ⟨(j, i), hji⟩
      else 0 := rfl

@[simp, grind =] theorem skewMatrixOfLowerTriOf_apply_of_gt {α : Type*} [LinearOrder α]
    (s : {p : α × α // p.2 < p.1} → ℝ) {i j : α} (hij : j < i) :
    skewMatrixOfLowerTriOf s i j = s ⟨(i, j), hij⟩ := by
  simp [skewMatrixOfLowerTriOf, hij]

@[simp, grind =] theorem skewMatrixOfLowerTriOf_apply_of_lt {α : Type*} [LinearOrder α]
    (s : {p : α × α // p.2 < p.1} → ℝ) {i j : α} (hji : i < j) :
    skewMatrixOfLowerTriOf s i j = -s ⟨(j, i), hji⟩ := by
  simp [skewMatrixOfLowerTriOf, hji, not_lt_of_gt hji]

@[simp, grind =] theorem skewMatrixOfLowerTriOf_apply_self {α : Type*} [LinearOrder α]
    (s : {p : α × α // p.2 < p.1} → ℝ) (i : α) :
    skewMatrixOfLowerTriOf s i i = 0 := by
  simp [skewMatrixOfLowerTriOf]

@[simp, grind =] theorem skewMatrixOfLowerTri_apply_of_gt {n : ℕ}
    (s : {p : Fin n × Fin n // p.2 < p.1} → ℝ) {i j : Fin n} (hij : j < i) :
    skewMatrixOfLowerTri s i j = s ⟨(i, j), hij⟩ :=
  skewMatrixOfLowerTriOf_apply_of_gt s hij

@[simp, grind =] theorem skewMatrixOfLowerTri_apply_of_lt {n : ℕ}
    (s : {p : Fin n × Fin n // p.2 < p.1} → ℝ) {i j : Fin n} (hji : i < j) :
    skewMatrixOfLowerTri s i j = -s ⟨(j, i), hji⟩ :=
  skewMatrixOfLowerTriOf_apply_of_lt s hji

@[simp, grind =] theorem skewMatrixOfLowerTri_apply_self {n : ℕ}
    (s : {p : Fin n × Fin n // p.2 < p.1} → ℝ) (i : Fin n) :
    skewMatrixOfLowerTri s i i = 0 :=
  skewMatrixOfLowerTriOf_apply_self s i

/-- Transpose skew-symmetry of `skewMatrixOfLowerTriOf s`. -/
theorem skewMatrixOfLowerTriOf_transpose_eq_neg {α : Type*} [LinearOrder α]
    (s : {p : α × α // p.2 < p.1} → ℝ) :
    (skewMatrixOfLowerTriOf s)ᵀ = -skewMatrixOfLowerTriOf s := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply]
  rcases lt_trichotomy j i with hij | rfl | hji
  · rw [skewMatrixOfLowerTriOf_apply_of_lt s hij, skewMatrixOfLowerTriOf_apply_of_gt s hij]
  · rw [skewMatrixOfLowerTriOf_apply_self, neg_zero]
  · rw [skewMatrixOfLowerTriOf_apply_of_gt s hji, skewMatrixOfLowerTriOf_apply_of_lt s hji, neg_neg]

/-- Every matrix `skewMatrixOfLowerTri s` is skew-symmetric. -/
theorem isSkewSymmetric_skewMatrixOfLowerTri {n : ℕ}
    (s : {p : Fin n × Fin n // p.2 < p.1} → ℝ) :
    IsSkewSymmetric (skewMatrixOfLowerTri s) :=
  skewMatrixOfLowerTriOf_transpose_eq_neg s

/-- Additivity of `skewMatrixOfLowerTriOf`. -/
theorem skewMatrixOfLowerTriOf_add {α : Type*} [LinearOrder α]
    (s₁ s₂ : {p : α × α // p.2 < p.1} → ℝ) :
    skewMatrixOfLowerTriOf (s₁ + s₂) = skewMatrixOfLowerTriOf s₁ + skewMatrixOfLowerTriOf s₂ := by
  ext i j
  rcases lt_trichotomy j i with hij | rfl | hji
  · simp [skewMatrixOfLowerTriOf_apply_of_gt, hij]
  · simp
  · simp [skewMatrixOfLowerTriOf_apply_of_lt, hji]; ring

/-- Scalar homogeneity of `skewMatrixOfLowerTriOf`. -/
theorem skewMatrixOfLowerTriOf_smul {α : Type*} [LinearOrder α] (c : ℝ)
    (s : {p : α × α // p.2 < p.1} → ℝ) :
    skewMatrixOfLowerTriOf (c • s) = c • skewMatrixOfLowerTriOf s := by
  ext i j
  rcases lt_trichotomy j i with hij | rfl | hji
  · simp [skewMatrixOfLowerTriOf_apply_of_gt, hij]
  · simp
  · simp [skewMatrixOfLowerTriOf_apply_of_lt, hji]

/-- Linear equivalence $s \mapsto B(s)$ identifying strictly lower-triangular coordinate vectors
`{p : α × α // p.2 < p.1} → ℝ` with `skewSymmetricSubmoduleOf α`. -/
@[expose] def skewMatrixEquivLowerTriOf (α : Type*) [LinearOrder α] :
    ({p : α × α // p.2 < p.1} → ℝ) ≃ₗ[ℝ] skewSymmetricSubmoduleOf α where
  toFun s := ⟨skewMatrixOfLowerTriOf s, by
    change (skewMatrixOfLowerTriOf s)ᵀ = -skewMatrixOfLowerTriOf s
    exact skewMatrixOfLowerTriOf_transpose_eq_neg s⟩
  invFun B p := B.1 p.1.1 p.1.2
  left_inv s := funext fun p ↦ skewMatrixOfLowerTriOf_apply_of_gt s p.2
  right_inv B := by
    apply Subtype.ext
    ext i j
    change skewMatrixOfLowerTriOf (fun p ↦ (B : Matrix α α ℝ) p.1.1 p.1.2) i j =
      (B : Matrix α α ℝ) i j
    have hB : ∀ a b : α, (B : Matrix α α ℝ) b a = -(B : Matrix α α ℝ) a b := fun a b ↦ by
      have hB' : (B : Matrix α α ℝ)ᵀ = -(B : Matrix α α ℝ) := B.2
      simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hB' a) b
    rcases lt_trichotomy j i with hij | rfl | hji
    · exact skewMatrixOfLowerTriOf_apply_of_gt _ hij
    · rw [skewMatrixOfLowerTriOf_apply_self]
      have hd := hB j j
      linarith
    · rw [skewMatrixOfLowerTriOf_apply_of_lt _ hji]
      have h := hB j i
      linarith
  map_add' s₁ s₂ := Subtype.ext (skewMatrixOfLowerTriOf_add s₁ s₂)
  map_smul' c s := Subtype.ext (skewMatrixOfLowerTriOf_smul c s)

@[simp, grind =] theorem skewMatrixEquivLowerTriOf_apply {α : Type*}
    [LinearOrder α] (s : {p : α × α // p.2 < p.1} → ℝ) :
    (skewMatrixEquivLowerTriOf α s : Matrix α α ℝ) = skewMatrixOfLowerTriOf s := rfl

@[simp, grind =] theorem skewMatrixEquivLowerTriOf_symm_apply {α : Type*}
    [LinearOrder α] (B : skewSymmetricSubmoduleOf α)
    (p : {p : α × α // p.2 < p.1}) :
    (skewMatrixEquivLowerTriOf α).symm B p = B.1 p.1.1 p.1.2 := rfl

/-- Linear equivalence $s \mapsto B(s)$ identifying strictly lower-triangular coordinate vectors
`{p : Fin n × Fin n // p.2 < p.1} → ℝ` with `skewSymmetricSubmodule n`. -/
@[expose] def skewMatrixEquivLowerTri (n : ℕ) :
    ({p : Fin n × Fin n // p.2 < p.1} → ℝ) ≃ₗ[ℝ] skewSymmetricSubmodule n :=
  skewMatrixEquivLowerTriOf (Fin n)

@[simp, grind =] theorem skewMatrixEquivLowerTri_apply {n : ℕ}
    (s : {p : Fin n × Fin n // p.2 < p.1} → ℝ) :
    (skewMatrixEquivLowerTri n s : Matrix (Fin n) (Fin n) ℝ) = skewMatrixOfLowerTri s := rfl

@[simp, grind =] theorem skewMatrixEquivLowerTri_symm_apply {n : ℕ}
    (B : skewSymmetricSubmodule n) (p : {p : Fin n × Fin n // p.2 < p.1}) :
    (skewMatrixEquivLowerTri n).symm B p = B.1 p.1.1 p.1.2 := rfl

private def strictLowerTriEquivSigma (n : ℕ) :
    {p : Fin n × Fin n // p.2 < p.1} ≃ Σ i : Fin n, Fin i.1 where
  toFun p := ⟨p.1.1, ⟨p.1.2.1, p.2⟩⟩
  invFun q := ⟨(q.1, ⟨q.2.1, lt_trans q.2.2 q.1.2⟩), q.2.2⟩
  left_inv p := by ext <;> rfl
  right_inv q := by rcases q with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

/-- Cardinality of strictly lower-triangular matrix positions in `Fin n × Fin n`. -/
theorem card_strictLowerTri (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.2 < p.1} = n * (n - 1) / 2 := by
  rw [Fintype.card_congr (strictLowerTriEquivSigma n), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i) n, Finset.sum_range_id]

/-- The real vector space of `n × n` skew-symmetric matrices has dimension $n(n-1)/2$. -/
theorem finrank_skewSymmetric (n : ℕ) :
    Module.finrank ℝ (skewSymmetricSubmodule n) = n * (n - 1) / 2 := by
  rw [← (skewMatrixEquivLowerTri n).finrank_eq, Module.finrank_pi, card_strictLowerTri]

/-- **Orthogonality of matrix exponential of a skew-symmetric matrix**: if $B^\top = -B$, then
$e^B \in O(n)$. -/
theorem exp_mem_orthogonalGroup_of_skew {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : Bᵀ = -B) :
    NormedSpace.exp B ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, ← Matrix.exp_transpose, hB]
  have h := NormedSpace.exp_add_of_commute (x := B) (y := -B) (Commute.refl B).neg_right
  rw [add_neg_cancel, NormedSpace.exp_zero] at h
  exact h.symm

/-- Bundled orthogonal matrix $e^{B(s)} \in O(n)$ parameterized by strictly lower-triangular
coordinates $s$. -/
@[expose] noncomputable def expSkewOrthogonal (n : ℕ)
    (s : {p : Fin n × Fin n // p.2 < p.1} → ℝ) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨NormedSpace.exp (skewMatrixEquivLowerTri n s).1,
    exp_mem_orthogonalGroup_of_skew (skewMatrixEquivLowerTri n s).2⟩

/-- Unconstrained spectral disentangling objective $g(s) = f(e^{B(s)})$
(Equation 3.1 of `arXiv:2508.19409v1`), with $B(s) \in \mathrm{Skew}(lr)$ parameterized by
strictly lower-triangular coordinates $s \in \mathbb{R}^{lr(lr-1)/2}$. -/
@[expose] noncomputable def unconstrainedDisentangleCost {l r b c : ℕ} (φ : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (s : {p : Fin (l * r) × Fin (l * r) // p.2 < p.1} → ℝ) : ℝ :=
  spectralDisentangleCost φ X
    (NormedSpace.exp
      (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
        (skewMatrixEquivLowerTri (l * r) s).1))

/-- Definitional expansion of `unconstrainedDisentangleCost`. -/
theorem unconstrainedDisentangleCost_def {l r b c : ℕ} (φ : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (s : {p : Fin (l * r) × Fin (l * r) // p.2 < p.1} → ℝ) :
    unconstrainedDisentangleCost φ X s =
      spectralDisentangleCost φ X
        (NormedSpace.exp
          (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
            (skewMatrixEquivLowerTri (l * r) s).1)) := rfl

/-- The Fréchet derivative of the real matrix exponential $\exp : \mathbb{R}^{n \times n} \to
\mathbb{R}^{n \times n}$ at $0$ is the identity operator (`line 262`). -/
theorem hasFDerivAt_matrix_exp_zero (n : ℕ) :
    HasFDerivAt (NormedSpace.exp : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
      (ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ)) 0 :=
  hasFDerivAt_exp_zero (𝔸 := Matrix (Fin n) (Fin n) ℝ)

/-- Continuous linear embedding $s \mapsto B(s)$ on a finite linearly ordered index type `α`. -/
@[expose] noncomputable def skewLowerTriCLMOf (α : Type*) [Fintype α]
    [LinearOrder α] :
    ({p : α × α // p.2 < p.1} → ℝ) →L[ℝ] Matrix α α ℝ :=
  (Submodule.subtypeL (skewSymmetricSubmoduleOf α)).comp
    (skewMatrixEquivLowerTriOf α).toLinearMap.toContinuousLinearMap

/-- Continuous linear embedding $s \mapsto B(s)$ from strictly lower-triangular coordinates into
$\mathbb{R}^{n \times n}$. -/
@[expose] noncomputable def skewLowerTriCLM (n : ℕ) :
    ({p : Fin n × Fin n // p.2 < p.1} → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  skewLowerTriCLMOf (Fin n)

@[simp, grind =] theorem skewLowerTriCLMOf_apply (α : Type*) [Fintype α]
    [LinearOrder α] (s : {p : α × α // p.2 < p.1} → ℝ) :
    skewLowerTriCLMOf α s = (skewMatrixEquivLowerTriOf α s).1 := rfl

@[simp, grind =] theorem skewLowerTriCLM_apply (n : ℕ)
    (s : {p : Fin n × Fin n // p.2 < p.1} → ℝ) :
    skewLowerTriCLM n s = (skewMatrixEquivLowerTri n s).1 := rfl

/-- Continuous linear embedding $s \mapsto B(s) \in \mathbb{R}^{(l \times r) \times (l \times r)}$
from strictly lower-triangular coordinates of size $lr \times lr$. -/
@[expose] noncomputable def skewLowerTriProdCLM (l r : ℕ) :
    ({p : Fin (l * r) × Fin (l * r) // p.2 < p.1} → ℝ) →L[ℝ]
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ where
  toFun s :=
    Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
      (skewMatrixEquivLowerTri (l * r) s).1
  map_add' s₁ s₂ := by
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  map_smul' c s := by
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  cont := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, skewMatrixEquivLowerTri_apply,
      skewMatrixOfLowerTri_def, Matrix.of_apply]
    split_ifs <;> fun_prop

@[simp, grind =] theorem skewLowerTriProdCLM_apply (l r : ℕ)
    (s : {p : Fin (l * r) × Fin (l * r) // p.2 < p.1} → ℝ) :
    skewLowerTriProdCLM l r s =
      Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
        (skewMatrixEquivLowerTri (l * r) s).1 := rfl

/-- At $s = 0$, the directional derivative of $s \mapsto e^{B(s)}$ along $\Delta$ is $B(\Delta)$. -/
theorem hasFDerivAt_expSkewLowerTriOf_zero (α : Type*) [Fintype α] [DecidableEq α]
    [LinearOrder α] :
    HasFDerivAt (fun s : {p : α × α // p.2 < p.1} → ℝ ↦
        NormedSpace.exp (skewMatrixEquivLowerTriOf α s).1)
      (skewLowerTriCLMOf α) 0 := by
  have hlin : HasFDerivAt (skewLowerTriCLMOf α) (skewLowerTriCLMOf α) 0 :=
    (skewLowerTriCLMOf α).hasFDerivAt
  have h0 : skewLowerTriCLMOf α 0 = 0 := map_zero _
  have hexp0 : HasFDerivAt (NormedSpace.exp : Matrix α α ℝ → Matrix α α ℝ)
      (ContinuousLinearMap.id ℝ (Matrix α α ℝ)) (skewLowerTriCLMOf α 0) := by
    rw [h0]; exact hasFDerivAt_exp_zero (𝔸 := Matrix α α ℝ)
  have hcomp := hexp0.comp (0 : {p : α × α // p.2 < p.1} → ℝ) hlin
  exact hcomp.congr_fderiv (ContinuousLinearMap.id_comp _)

/-- At $s = 0$, the directional derivative of $s \mapsto e^{B(s)}$ along $\Delta$ is $B(\Delta)$. -/
theorem hasFDerivAt_expSkewLowerTri_zero (n : ℕ) :
    HasFDerivAt (fun s : {p : Fin n × Fin n // p.2 < p.1} → ℝ ↦
        NormedSpace.exp (skewMatrixEquivLowerTri n s).1)
      (skewLowerTriCLM n) 0 :=
  hasFDerivAt_expSkewLowerTriOf_zero (Fin n)

/-- Chain-rule Fréchet derivative of $g(s) = f(e^{B(s)})$ at $s = 0$ (Equation 3.2):
$Dg(0)[\Delta] = Df(I)[B(\Delta)]$. -/
theorem hasFDerivAt_unconstrainedDisentangleCost_zero {l r b c : ℕ} {φ : ℝ → ℝ}
    {X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ}
    {f' : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →L[ℝ] ℝ}
    (hf' : HasFDerivAt (spectralDisentangleCost φ X) f' 1) :
    HasFDerivAt (unconstrainedDisentangleCost φ X)
      (f'.comp (skewLowerTriProdCLM l r)) 0 := by
  have hlin : HasFDerivAt (skewLowerTriProdCLM l r) (skewLowerTriProdCLM l r) 0 :=
    (skewLowerTriProdCLM l r).hasFDerivAt
  have h0B : skewLowerTriProdCLM l r 0 = 0 := map_zero _
  have hexp0 :
      HasFDerivAt
        (NormedSpace.exp :
          Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ → Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
        (ContinuousLinearMap.id ℝ (Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ))
        (skewLowerTriProdCLM l r 0) := by
    rw [h0B]
    exact hasFDerivAt_exp_zero (𝔸 := Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
  have hexp_comp :=
    (hexp0.comp (0 : {p : Fin (l * r) × Fin (l * r) // p.2 < p.1} → ℝ) hlin).congr_fderiv
      (ContinuousLinearMap.id_comp _)
  have h1 :
      NormedSpace.exp
          (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
            (skewMatrixEquivLowerTri (l * r) 0).1) = 1 := by
    rw [← skewLowerTriProdCLM_apply, h0B, NormedSpace.exp_zero]
  rw [← h1] at hf'
  exact hf'.comp (0 : {p : Fin (l * r) × Fin (l * r) // p.2 < p.1} → ℝ) hexp_comp

end SkewParam

/-! ### 2. Differentiability of Simple Positive Singular Values -/

section SingularValueDiff

private lemma orthogonalGroup_mul_transpose {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : Uᵀ * U = 1) : U * Uᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff _ _).mp ((Matrix.mem_orthogonalGroup_iff' _ _).mpr hU)

private lemma det_sq_eq_one_of_transpose_mul_self {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : Uᵀ * U = 1) : U.det * U.det = 1 := by
  have hdet := congrArg Matrix.det hU
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
  exact hdet

private lemma adjugate_conj_of_transpose_mul_self {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : Uᵀ * U = 1) (M : Matrix (Fin m) (Fin m) ℝ) :
    (U * M * Uᵀ).adjugate = U * M.adjugate * Uᵀ := by
  have hU' : U * Uᵀ = 1 := orthogonalGroup_mul_transpose hU
  have hdet : U.det * U.det = 1 := det_sq_eq_one_of_transpose_mul_self hU
  have hadjU : U.adjugate = U.det • Uᵀ := by
    calc
      U.adjugate = U.adjugate * (U * Uᵀ) := by rw [hU', Matrix.mul_one]
      _ = (U.adjugate * U) * Uᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = (U.det • (1 : Matrix (Fin m) (Fin m) ℝ)) * Uᵀ := by rw [Matrix.adjugate_mul]
      _ = U.det • Uᵀ := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hadjUt : Uᵀ.adjugate = U.det • U := by
    rw [← Matrix.adjugate_transpose, hadjU, Matrix.transpose_smul, Matrix.transpose_transpose]
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hadjUt, hadjU,
    Matrix.mul_smul M.adjugate, Matrix.mul_smul (U.det • U), Matrix.smul_mul, smul_smul, hdet,
    one_smul, Matrix.mul_assoc]

private lemma compactSVD_left_orthogonal_gram {m n : ℕ} (hmn : m ≤ n)
    {D : Matrix.CompactSVD m n (min m n)} {Y : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsCompactSVD Y) :
    let e : Fin m ≃ Fin (min m n) := finCongr (min_eq_left hmn).symm
    let U₀ : Matrix (Fin m) (Fin m) ℝ := D.U.submatrix id e
    U₀ᵀ * U₀ = 1 ∧ U₀ * U₀ᵀ = 1 ∧
      U₀ᵀ * (Y * Yᵀ) * U₀ = Matrix.diagonal (fun k : Fin m ↦ D.s (e k) ^ 2) := by
  intro e U₀
  have hUgram : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1
  have hU₀ : U₀ᵀ * U₀ = 1 := by
    ext a b
    have hab := congrFun (congrFun hUgram (e a)) (e b)
    simpa only [U₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, e.injective.eq_iff] using hab
  refine ⟨hU₀, orthogonalGroup_mul_transpose hU₀, ?_⟩
  ext a b
  have hvec : (Y * Yᵀ) *ᵥ (fun i ↦ D.U i (e b)) = (D.s (e b) ^ 2) • (fun i ↦ D.U i (e b)) :=
    hD.mul_transpose_mulVec_col_U (e b)
  have hdot := hD.dotProduct_col_U (e a) (e b)
  have hmul : (U₀ᵀ * (Y * Yᵀ) * U₀) a b =
      dotProduct (fun i ↦ D.U i (e a)) ((Y * Yᵀ) *ᵥ (fun i ↦ D.U i (e b))) := by
    simp only [U₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j i ↦ (D.U i (e a) * ∑ j_1, Y i j_1 * Y j j_1) * D.U j (e b))).trans ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  rw [hmul, hvec, dotProduct_smul, smul_eq_mul, hdot, Matrix.diagonal_apply]
  simp only [e.injective.eq_iff]
  split_ifs with h
  · subst h; ring
  · ring

private lemma det_smul_sub_mul_transpose_eq_zero_iff {m n : ℕ} (hmn : m ≤ n)
    (Y : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) :
    (μ • (1 : Matrix (Fin m) (Fin m) ℝ) - Y * Yᵀ).det = 0 ↔
      ∃ k : Fin (min m n), μ = ((Matrix.toEuclideanLin Y).singularValues k) ^ 2 := by
  let D := Matrix.canonicalThinSVD Y
  have hD : D.IsOrderedThinSVD Y := Matrix.isOrderedThinSVD_canonicalThinSVD Y
  let e : Fin m ≃ Fin (min m n) := finCongr (min_eq_left hmn).symm
  let U₀ : Matrix (Fin m) (Fin m) ℝ := D.U.submatrix id e
  obtain ⟨hU₀, _, hgram⟩ := compactSVD_left_orthogonal_gram hmn hD.1
  have hconj : U₀ᵀ * (μ • (1 : Matrix (Fin m) (Fin m) ℝ) - Y * Yᵀ) * U₀ =
      Matrix.diagonal (fun j : Fin m ↦ μ - D.s (e j) ^ 2) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hU₀, hgram]
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs <;> ring
  have hdet_eq : (μ • (1 : Matrix (Fin m) (Fin m) ℝ) - Y * Yᵀ).det =
      ∏ j : Fin m, (μ - D.s (e j) ^ 2) := by
    have hd := congrArg Matrix.det hconj
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at hd
    have h1 : U₀.det * (μ • (1 : Matrix (Fin m) (Fin m) ℝ) - Y * Yᵀ).det * U₀.det =
        (U₀.det * U₀.det) * (μ • (1 : Matrix (Fin m) (Fin m) ℝ) - Y * Yᵀ).det := by ring
    rw [h1, det_sq_eq_one_of_transpose_mul_self hU₀, one_mul] at hd
    exact hd
  rw [hdet_eq, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, sub_eq_zero]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨e j, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨e.symm k, ?_⟩⟩
  · rw [hj, hD.singularValues_eq (e j)]
  · rw [hk, e.apply_symm_apply, hD.singularValues_eq k]

private lemma adjugate_diagonal_single_zero {m : ℕ} (d : Fin m → ℝ) (i₀ : Fin m)
    (h0 : d i₀ = 0) :
    (Matrix.diagonal d).adjugate =
      Matrix.diagonal (fun k ↦ if k = i₀ then ∏ j ∈ Finset.univ.erase i₀, d j else 0) := by
  rw [Matrix.adjugate_diagonal]
  congr 1
  ext k
  split_ifs with hk
  · subst hk; rfl
  · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hk, Finset.mem_univ i₀⟩) h0

private noncomputable def matrixEntryCLM (m n : ℕ) (a : Fin m) (k : Fin n) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ where
  toFun Y := Y a k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply k).comp (continuous_apply a)

@[simp] private lemma matrixEntryCLM_apply (m n : ℕ) (a : Fin m) (k : Fin n)
    (Y : Matrix (Fin m) (Fin n) ℝ) :
    matrixEntryCLM m n a k Y = Y a k := rfl

private noncomputable def gramFDerivCLM {m n : ℕ} (Y₀ : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ where
  toFun H := H * Y₀ᵀ + Y₀ * Hᵀ
  map_add' H₁ H₂ := by rw [Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add]; abel
  map_smul' c H := by
    rw [Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul, smul_add, RingHom.id_apply]
  cont := by
    refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    fun_prop

@[simp] private lemma gramFDerivCLM_apply {m n : ℕ} (Y₀ H : Matrix (Fin m) (Fin n) ℝ) :
    gramFDerivCLM Y₀ H = H * Y₀ᵀ + Y₀ * Hᵀ := rfl

private lemma hasFDerivAt_mul_transpose_self {m n : ℕ} (Y₀ : Matrix (Fin m) (Fin n) ℝ) :
    HasFDerivAt (fun Y : Matrix (Fin m) (Fin n) ℝ ↦ Y * Yᵀ) (gramFDerivCLM Y₀) Y₀ := by
  have hpi : HasFDerivAt
      (fun Y : Matrix (Fin m) (Fin n) ℝ ↦ (fun a : Fin m ↦ fun b : Fin m ↦ (Y * Yᵀ) a b :
        Fin m → Fin m → ℝ))
      (ContinuousLinearMap.pi fun a : Fin m ↦ ContinuousLinearMap.pi fun b : Fin m ↦
        ∑ k : Fin n, (Y₀ a k • matrixEntryCLM m n b k + Y₀ b k • matrixEntryCLM m n a k))
      Y₀ := by
    refine hasFDerivAt_pi.mpr fun a ↦ hasFDerivAt_pi.mpr fun b ↦ ?_
    have hsum := HasFDerivAt.sum (u := Finset.univ) fun (k : Fin n) _ ↦
      ((matrixEntryCLM m n a k).hasFDerivAt (x := Y₀)).mul
        ((matrixEntryCLM m n b k).hasFDerivAt (x := Y₀))
    exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Y ↦ by
      simp [Finset.sum_apply, Matrix.mul_apply, Matrix.transpose_apply])
  refine hpi.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun H ↦ Matrix.ext fun a b ↦ ?_
  simp only [ContinuousLinearMap.pi_apply, FunLike.coe_sum, Finset.sum_apply,
    add_apply, smul_apply, matrixEntryCLM_apply, smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only
  rw [Matrix.transpose_apply]
  ring

private noncomputable def charPolyGramFDeriv {m n : ℕ} (Y₀ : Matrix (Fin m) (Fin n) ℝ)
    (lam₀ : ℝ) : Matrix (Fin m) (Fin n) ℝ × ℝ →L[ℝ] ℝ :=
  let A₀ := lam₀ • (1 : Matrix (Fin m) (Fin m) ℝ) - Y₀ * Y₀ᵀ
  let dA : Matrix (Fin m) (Fin n) ℝ × ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    (ContinuousLinearMap.snd ℝ (Matrix (Fin m) (Fin n) ℝ) ℝ).smulRight 1 -
      (gramFDerivCLM Y₀).comp (ContinuousLinearMap.fst ℝ (Matrix (Fin m) (Fin n) ℝ) ℝ)
  ⟨Matrix.traceLinearMap (Fin m) ℝ ℝ, continuous_id.matrix_trace⟩ ∘L
    (LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ A₀.adjugate) ∘L dA)

private lemma charPolyGramFDeriv_apply {m n : ℕ} (Y₀ : Matrix (Fin m) (Fin n) ℝ) (lam₀ : ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) :
    charPolyGramFDeriv Y₀ lam₀ (H, δ) =
      ((lam₀ • (1 : Matrix (Fin m) (Fin m) ℝ) - Y₀ * Y₀ᵀ).adjugate *
        (δ • (1 : Matrix (Fin m) (Fin m) ℝ) - (H * Y₀ᵀ + Y₀ * Hᵀ))).trace := rfl

section
open scoped Matrix.Norms.Operator in
private def LinftyMatrix (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

open scoped Matrix.Norms.Operator in
private noncomputable instance instNormedAddCommGroupLinftyMatrix (m : ℕ) :
    NormedAddCommGroup (LinftyMatrix m) :=
  Matrix.linftyOpNormedAddCommGroup

open scoped Matrix.Norms.Operator in
private noncomputable instance instNormedSpaceLinftyMatrix (m : ℕ) :
    NormedSpace ℝ (LinftyMatrix m) :=
  Matrix.linftyOpNormedSpace

private noncomputable def toLinftyMatrixCLM (m : ℕ) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] LinftyMatrix m where
  toFun A := A
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := LinearMap.continuous_of_finiteDimensional
    (LinearMap.id : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ)

open scoped Matrix.Norms.Operator in
private lemma hasStrictFDerivAt_det_linfty {m : ℕ} (A₀ : LinftyMatrix m) :
    HasStrictFDerivAt (Matrix.det : LinftyMatrix m → ℝ)
      (fderiv ℝ (Matrix.det : LinftyMatrix m → ℝ) A₀) A₀ :=
  (Matrix.contDiff_det (𝕜 := ℝ) (n := Fin m) (r := 1)).hasStrictFDerivAt one_ne_zero
end

private lemma hasStrictFDerivAt_charPolyGram {m n : ℕ} (Y₀ : Matrix (Fin m) (Fin n) ℝ)
    (lam₀ : ℝ) :
    HasStrictFDerivAt
      (fun p : Matrix (Fin m) (Fin n) ℝ × ℝ ↦
        (p.2 • (1 : Matrix (Fin m) (Fin m) ℝ) - p.1 * p.1ᵀ).det)
      (charPolyGramFDeriv Y₀ lam₀) (Y₀, lam₀) := by
  let g : Matrix (Fin m) (Fin n) ℝ × ℝ → Matrix (Fin m) (Fin m) ℝ :=
    fun p ↦ p.2 • (1 : Matrix (Fin m) (Fin m) ℝ) - p.1 * p.1ᵀ
  let dA : Matrix (Fin m) (Fin n) ℝ × ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    (ContinuousLinearMap.snd ℝ (Matrix (Fin m) (Fin n) ℝ) ℝ).smulRight 1 -
      (gramFDerivCLM Y₀).comp (ContinuousLinearMap.fst ℝ (Matrix (Fin m) (Fin n) ℝ) ℝ)
  have hg_cont : ContDiff ℝ 1
      (fun p : Matrix (Fin m) (Fin n) ℝ × ℝ ↦ fun a : Fin m ↦ fun b : Fin m ↦ g p a b) := by
    rw [contDiff_pi]; intro a; rw [contDiff_pi]; intro b
    simp only [g, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      smul_eq_mul]
    refine (contDiff_snd.mul contDiff_const).sub (ContDiff.sum fun j _ ↦ ?_)
    exact ((matrixEntryCLM m n a j).contDiff.comp contDiff_fst).mul
      ((matrixEntryCLM m n b j).contDiff.comp contDiff_fst)
  have hg_fderiv : HasFDerivAt g dA (Y₀, lam₀) := by
    have h1 : HasFDerivAt (fun p : Matrix (Fin m) (Fin n) ℝ × ℝ ↦
        p.2 • (1 : Matrix (Fin m) (Fin m) ℝ))
        ((ContinuousLinearMap.snd ℝ (Matrix (Fin m) (Fin n) ℝ) ℝ).smulRight 1) (Y₀, lam₀) :=
      (ContinuousLinearMap.snd ℝ (Matrix (Fin m) (Fin n) ℝ) ℝ).hasFDerivAt.smul_const 1
    have h2 : HasFDerivAt ((fun Y : Matrix (Fin m) (Fin n) ℝ ↦ Y * Yᵀ) ∘
          ContinuousLinearMap.fst ℝ (Matrix (Fin m) (Fin n) ℝ) ℝ)
        ((gramFDerivCLM Y₀).comp (ContinuousLinearMap.fst ℝ (Matrix (Fin m) (Fin n) ℝ) ℝ))
        (Y₀, lam₀) :=
      (hasFDerivAt_mul_transpose_self Y₀).comp (Y₀, lam₀)
        (ContinuousLinearMap.fst ℝ (Matrix (Fin m) (Fin n) ℝ) ℝ).hasFDerivAt
    exact h1.sub h2
  have hg_strict : HasStrictFDerivAt g dA (Y₀, lam₀) :=
    hg_cont.contDiffAt.hasStrictFDerivAt hg_fderiv one_ne_zero
  have hcomp := (hasStrictFDerivAt_det_linfty (toLinftyMatrixCLM m (g (Y₀, lam₀)))).comp
    (Y₀, lam₀) ((toLinftyMatrixCLM m).hasStrictFDerivAt.comp (Y₀, lam₀) hg_strict)
  refine hcomp.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun p ↦ ?_
  rcases p with ⟨H, δ⟩
  change fderiv ℝ (Matrix.det : LinftyMatrix m → ℝ) (g (Y₀, lam₀)) (dA (H, δ)) =
    charPolyGramFDeriv Y₀ lam₀ (H, δ)
  rw [Matrix.fderiv_det_apply_adjugate]
  rfl

private noncomputable def singularValueSqFDerivCLM {m n : ℕ}
    (D : Matrix.CompactSVD m n (min m n)) (i : Fin (min m n)) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ where
  toFun H := 2 * D.s i * (D.Uᵀ * H * D.V) i i
  map_add' H₁ H₂ := by rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]; ring
  map_smul' c H := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  cont := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    fun_prop

@[simp] private lemma singularValueSqFDerivCLM_apply {m n : ℕ}
    (D : Matrix.CompactSVD m n (min m n)) (i : Fin (min m n))
    (H : Matrix (Fin m) (Fin n) ℝ) :
    singularValueSqFDerivCLM D i H = 2 * D.s i * (D.Uᵀ * H * D.V) i i := rfl

private noncomputable def singularValueFDerivCLM {m n : ℕ}
    (D : Matrix.CompactSVD m n (min m n)) (i : Fin (min m n)) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ where
  toFun H := (D.Uᵀ * H * D.V) i i
  map_add' H₁ H₂ := by rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
  map_smul' c H := by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply]; rfl
  cont := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    fun_prop

@[simp] private lemma singularValueFDerivCLM_apply {m n : ℕ}
    (D : Matrix.CompactSVD m n (min m n)) (i : Fin (min m n))
    (H : Matrix (Fin m) (Fin n) ℝ) :
    singularValueFDerivCLM D i H = (D.Uᵀ * H * D.V) i i := rfl

private lemma adjugate_gram_trace_formulas {m n : ℕ} (hmn : m ≤ n)
    {D : Matrix.CompactSVD m n (min m n)} {Y₀ : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsOrderedThinSVD Y₀) (hstrict : StrictAnti D.s) (hpos : ∀ j, 0 < D.s j)
    (i : Fin (min m n)) :
    let e : Fin m ≃ Fin (min m n) := finCongr (min_eq_left hmn).symm
    let i₀ : Fin m := e.symm i
    let U₀ : Matrix (Fin m) (Fin m) ℝ := D.U.submatrix id e
    let A₀ : Matrix (Fin m) (Fin m) ℝ := (D.s i ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) - Y₀ * Y₀ᵀ
    let c : ℝ := ∏ j ∈ Finset.univ.erase i₀, (D.s i ^ 2 - D.s (e j) ^ 2)
    c ≠ 0 ∧ A₀.adjugate.trace = c ∧
      ∀ M : Matrix (Fin m) (Fin m) ℝ, (A₀.adjugate * M).trace = c * (U₀ᵀ * M * U₀) i₀ i₀ := by
  intro e i₀ U₀ A₀ c
  have hei₀ : e i₀ = i := e.apply_symm_apply i
  obtain ⟨hU₀, hU₀t, hgram⟩ := compactSVD_left_orthogonal_gram hmn hD.1
  let d : Fin m → ℝ := fun k ↦ D.s i ^ 2 - D.s (e k) ^ 2
  have hd_i₀ : d i₀ = 0 := by simp [d, hei₀]
  have hd_ne : ∀ k ≠ i₀, d k ≠ 0 := by
    intro k hk hzero
    have heq_sq : D.s (e k) ^ 2 = D.s i ^ 2 := by linarith [show d k = 0 from hzero]
    have heq : D.s (e k) = D.s i :=
      (sq_eq_sq₀ (le_of_lt (hpos (e k))) (le_of_lt (hpos i))).mp heq_sq
    exact hk (e.injective (hei₀ ▸ hstrict.injective heq))
  have hc_ne : c ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ hd_ne j (Finset.ne_of_mem_erase hj)
  have hA₀_conj : U₀ᵀ * A₀ * U₀ = Matrix.diagonal d := by
    dsimp only [A₀]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hU₀, hgram]
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs <;> simp [d, e]
  have hA₀_eq : A₀ = U₀ * Matrix.diagonal d * U₀ᵀ := by
    calc
      A₀ = (U₀ * U₀ᵀ) * A₀ * (U₀ * U₀ᵀ) := by rw [hU₀t, Matrix.one_mul, Matrix.mul_one]
      _ = U₀ * (U₀ᵀ * A₀ * U₀) * U₀ᵀ := by simp only [Matrix.mul_assoc]
      _ = U₀ * Matrix.diagonal d * U₀ᵀ := by rw [hA₀_conj]
  have hadj_A₀ : A₀.adjugate =
      U₀ * Matrix.diagonal (fun k ↦ if k = i₀ then c else 0) * U₀ᵀ := by
    rw [hA₀_eq, adjugate_conj_of_transpose_mul_self hU₀, adjugate_diagonal_single_zero d i₀ hd_i₀]
  have hadj_trace_mul : ∀ M : Matrix (Fin m) (Fin m) ℝ,
      (A₀.adjugate * M).trace = c * (U₀ᵀ * M * U₀) i₀ i₀ := by
    intro M
    let DiagC := Matrix.diagonal (fun k : Fin m ↦ if k = i₀ then c else 0)
    have htr : (A₀.adjugate * M).trace = (DiagC * (U₀ᵀ * M * U₀)).trace := by
      calc
        (A₀.adjugate * M).trace = ((U₀ * DiagC * U₀ᵀ) * M).trace := by rw [hadj_A₀]
        _ = (U₀ * (DiagC * (U₀ᵀ * M))).trace := by simp only [Matrix.mul_assoc]
        _ = ((DiagC * (U₀ᵀ * M)) * U₀).trace := Matrix.trace_mul_comm U₀ _
        _ = (DiagC * (U₀ᵀ * M * U₀)).trace := by simp only [Matrix.mul_assoc]
    rw [htr, Matrix.trace]
    simp only [Matrix.diag_apply, DiagC, Matrix.diagonal_mul, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have htrace_A₀ : A₀.adjugate.trace = c := by
    have h1 := hadj_trace_mul 1
    rw [Matrix.mul_one, Matrix.mul_one, hU₀, Matrix.one_apply_eq, mul_one] at h1
    exact h1
  exact ⟨hc_ne, htrace_A₀, hadj_trace_mul⟩

private lemma gram_quad_form_diag {m n : ℕ} (hmn : m ≤ n)
    {D : Matrix.CompactSVD m n (min m n)} {Y₀ : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsCompactSVD Y₀) (i : Fin (min m n)) (H : Matrix (Fin m) (Fin n) ℝ) :
    let e : Fin m ≃ Fin (min m n) := finCongr (min_eq_left hmn).symm
    let U₀ : Matrix (Fin m) (Fin m) ℝ := D.U.submatrix id e
    (U₀ᵀ * (H * Y₀ᵀ + Y₀ * Hᵀ) * U₀) (e.symm i) (e.symm i) =
      2 * D.s i * (D.Uᵀ * H * D.V) i i := by
  intro e U₀
  have hei₀ : e (e.symm i) = i := e.apply_symm_apply i
  have hv : Y₀ᵀ *ᵥ (fun r ↦ D.U r i) = D.s i • (fun j ↦ D.V j i) :=
    hD.transpose_mulVec_col_U i
  have hY₀U : ∀ j : Fin n, (Y₀ᵀ * U₀) j (e.symm i) = D.s i * D.V j i := by
    intro j
    have hj := congrFun hv j
    simpa only [U₀, hei₀, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.mulVec,
      dotProduct, Pi.smul_apply, smul_eq_mul] using hj
  have ht1 : (U₀ᵀ * (H * Y₀ᵀ) * U₀) (e.symm i) (e.symm i) = D.s i * (D.Uᵀ * H * D.V) i i := by
    have hassoc : U₀ᵀ * (H * Y₀ᵀ) * U₀ = U₀ᵀ * (H * (Y₀ᵀ * U₀)) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.mul_apply]
    simp only [U₀, hei₀, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Matrix.mul_apply,
      hY₀U, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have ht2 : (U₀ᵀ * (Y₀ * Hᵀ) * U₀) (e.symm i) (e.symm i) = D.s i * (D.Uᵀ * H * D.V) i i := by
    have hUtY₀ : ∀ j : Fin n, (U₀ᵀ * Y₀) (e.symm i) j = D.s i * D.V j i := by
      intro j
      have htr : (U₀ᵀ * Y₀) (e.symm i) j = (Y₀ᵀ * U₀) j (e.symm i) := by
        simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
          (Matrix.transpose_apply (U₀ᵀ * Y₀) j (e.symm i)).symm
      rw [htr]
      exact hY₀U j
    have hassoc : U₀ᵀ * (Y₀ * Hᵀ) * U₀ = (U₀ᵀ * Y₀) * (Hᵀ * U₀) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.mul_apply]
    simp only [U₀, hei₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      hUtY₀, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, ht1, ht2]
  ring

private lemma hasFDerivAt_sq_singularValues_of_le {m n : ℕ} (hmn : m ≤ n)
    {D : Matrix.CompactSVD m n (min m n)} {Y₀ : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsOrderedThinSVD Y₀) (hstrict : StrictAnti D.s) (hpos : ∀ j, 0 < D.s j)
    (i : Fin (min m n)) :
    HasFDerivAt
      (fun Y : Matrix (Fin m) (Fin n) ℝ ↦ ((Matrix.toEuclideanLin Y).singularValues i) ^ 2)
      (singularValueSqFDerivCLM D i) Y₀ := by
  let e : Fin m ≃ Fin (min m n) := finCongr (min_eq_left hmn).symm
  let i₀ : Fin m := e.symm i
  have hei₀ : e i₀ = i := e.apply_symm_apply i
  let lam₀ : ℝ := D.s i ^ 2
  let U₀ : Matrix (Fin m) (Fin m) ℝ := D.U.submatrix id e
  let c : ℝ := ∏ j ∈ Finset.univ.erase i₀, (lam₀ - D.s (e j) ^ 2)
  obtain ⟨hc_ne, htrace_A₀, hadj_trace_mul⟩ := adjugate_gram_trace_formulas hmn hD hstrict hpos i
  let df := charPolyGramFDeriv Y₀ lam₀
  have hdf_strict := hasStrictFDerivAt_charPolyGram Y₀ lam₀
  have hL_eval : ∀ δ : ℝ,
      (df ∘L ContinuousLinearMap.inr ℝ (Matrix (Fin m) (Fin n) ℝ) ℝ) δ = c * δ := by
    intro δ
    have hsub : δ • (1 : Matrix (Fin m) (Fin m) ℝ) -
        ((0 : Matrix (Fin m) (Fin n) ℝ) * Y₀ᵀ + Y₀ * (0 : Matrix (Fin m) (Fin n) ℝ)ᵀ) =
        δ • (1 : Matrix (Fin m) (Fin m) ℝ) := by simp
    simp only [df, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      charPolyGramFDeriv_apply, hsub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul]
    rw [htrace_A₀]
    ring
  have hinv_inr : (df ∘L ContinuousLinearMap.inr ℝ (Matrix (Fin m) (Fin n) ℝ) ℝ).IsInvertible := by
    let L : ℝ →L[ℝ] ℝ := df ∘L ContinuousLinearMap.inr ℝ (Matrix (Fin m) (Fin n) ℝ) ℝ
    let Linv : ℝ →L[ℝ] ℝ := c⁻¹ • ContinuousLinearMap.id ℝ ℝ
    refine ⟨{ toLinearEquiv := LinearEquiv.ofLinearMap L.toLinearMap Linv.toLinearMap
                (LinearMap.ext fun y ↦ by
                  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Linv, smul_apply,
                    ContinuousLinearMap.id_apply, smul_eq_mul, LinearMap.id_coe, id_eq]
                  rw [hL_eval]
                  exact mul_inv_cancel_left₀ hc_ne y)
                (LinearMap.ext fun δ ↦ by
                  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Linv, smul_apply,
                    ContinuousLinearMap.id_apply, smul_eq_mul, LinearMap.id_coe, id_eq]
                  rw [hL_eval]
                  exact inv_mul_cancel_left₀ hc_ne δ)
              continuous_toFun := L.continuous
              continuous_invFun := Linv.continuous }, rfl⟩
  have hF₀ : (lam₀ • (1 : Matrix (Fin m) (Fin m) ℝ) - Y₀ * Y₀ᵀ).det = 0 := by
    rw [det_smul_sub_mul_transpose_eq_zero_iff hmn]
    exact ⟨i, by rw [← hD.singularValues_eq i]⟩
  obtain ⟨g, hg_fderiv, hg_tendsto, hev_det⟩ :
      ∃ g : Matrix (Fin m) (Fin n) ℝ → ℝ,
        HasFDerivAt g
          (-(df ∘L ContinuousLinearMap.inr ℝ (Matrix (Fin m) (Fin n) ℝ) ℝ).inverse ∘L
            (df ∘L ContinuousLinearMap.inl ℝ (Matrix (Fin m) (Fin n) ℝ) ℝ)) Y₀ ∧
        Filter.Tendsto g (nhds Y₀) (nhds lam₀) ∧
        ∀ᶠ Y in nhds Y₀, ((g Y) • (1 : Matrix (Fin m) (Fin m) ℝ) - Y * Yᵀ).det = 0 :=
    ⟨hdf_strict.implicitFunctionOfProdDomain hinv_inr,
      (hdf_strict.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv_inr).hasFDerivAt,
      hdf_strict.tendsto_implicitFunctionOfProdDomain hinv_inr,
      (hdf_strict.eventually_apply_implicitFunctionOfProdDomain hinv_inr).mono fun Y hY ↦
        hY.trans hF₀⟩
  let ε : ℝ := (1 / 2) *
    (Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ fun k : Fin m ↦
      if k = i₀ then lam₀ else |D.s (e k) ^ 2 - lam₀|)
  have hε_pos : 0 < ε := by
    have hinf_pos : 0 < Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ fun k : Fin m ↦
        if k = i₀ then lam₀ else |D.s (e k) ^ 2 - lam₀| := by
      refine (Finset.lt_inf'_iff _).mpr fun k _ ↦ ?_
      split_ifs with hk
      · exact sq_pos_of_pos (hpos i)
      · refine abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hk (e.injective (hei₀ ▸ hstrict.injective ?_)))
        exact (sq_eq_sq₀ (le_of_lt (hpos (e k))) (le_of_lt (hpos i))).mp h
    dsimp only [ε]
    linarith
  have hcont_sv : ∀ k : Fin m, Continuous fun Y : Matrix (Fin m) (Fin n) ℝ ↦
      ((Matrix.toEuclideanLin Y).singularValues (e k)) ^ 2 := by
    intro k
    have hcard : (e k : ℕ) < min (Fintype.card (Fin n)) (Fintype.card (Fin m)) := by
      simpa only [Fintype.card_fin, min_comm] using (e k).2
    let idx : Fin (min (Fintype.card (Fin n)) (Fintype.card (Fin m))) := ⟨(e k : ℕ), hcard⟩
    have hlip : LipschitzWith 1 (fun Y : Matrix (Fin m) (Fin n) ℝ ↦
        (Matrix.toEuclideanLin Y).singularValues (e k)) := by
      refine LipschitzWith.of_dist_le_mul fun A B ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      have hle := Finset.single_le_sum
        (f := fun j : Fin (min (Fintype.card (Fin n)) (Fintype.card (Fin m))) ↦
          ((Matrix.toEuclideanLin A).singularValues j -
            (Matrix.toEuclideanLin B).singularValues j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ idx)
      have hsq := hle.trans
        (Matrix.sum_sq_singularValues_toEuclideanLin_sub_le_frobenius_norm_sub_sq A B)
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg _))
    exact hlip.continuous.pow 2
  have hev_sv : ∀ᶠ Y in nhds Y₀, ∀ k : Fin m,
      |((Matrix.toEuclideanLin Y).singularValues (e k)) ^ 2 - D.s (e k) ^ 2| < ε := by
    rw [Filter.eventually_all]
    intro k
    have hlim : Filter.Tendsto (fun Y : Matrix (Fin m) (Fin n) ℝ ↦
        ((Matrix.toEuclideanLin Y).singularValues (e k)) ^ 2)
        (nhds Y₀) (nhds (D.s (e k) ^ 2)) := by
      have h0 : ((Matrix.toEuclideanLin Y₀).singularValues (e k)) ^ 2 = D.s (e k) ^ 2 := by
        rw [hD.singularValues_eq (e k)]
      exact h0 ▸ (hcont_sv k).continuousAt.tendsto
    exact (Metric.tendsto_nhds.mp hlim ε hε_pos).mono fun Y hY ↦ by
      simpa only [Real.dist_eq] using hY
  have hev_g_lim : ∀ᶠ Y in nhds Y₀, |g Y - lam₀| < ε :=
    (Metric.tendsto_nhds.mp hg_tendsto ε hε_pos).mono fun Y hY ↦ by
      simpa only [Real.dist_eq] using hY
  have hev_eq : g =ᶠ[nhds Y₀]
      fun Y : Matrix (Fin m) (Fin n) ℝ ↦ ((Matrix.toEuclideanLin Y).singularValues i) ^ 2 := by
    filter_upwards [hev_sv, hev_g_lim, hev_det] with Y hY_sv hY_g hY_det
    obtain ⟨k_min, hk_min⟩ := (det_smul_sub_mul_transpose_eq_zero_iff hmn Y (g Y)).mp hY_det
    let k : Fin m := e.symm k_min
    have hk_eq : g Y = ((Matrix.toEuclideanLin Y).singularValues (e k)) ^ 2 := by
      simpa only [k, e.apply_symm_apply] using hk_min
    have hki₀ : k = i₀ := by
      by_contra hne
      have hgap_le : 2 * ε ≤ |D.s (e k) ^ 2 - lam₀| := by
        have hle := Finset.inf'_le (fun j : Fin m ↦ if j = i₀ then lam₀ else |D.s (e j) ^ 2 - lam₀|)
          (Finset.mem_univ k)
        simp only [hne, ↓reduceIte] at hle
        linarith [show ε = (1 / 2) * (Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ fun j : Fin m ↦
          if j = i₀ then lam₀ else |D.s (e j) ^ 2 - lam₀|) from rfl]
      have htri : |D.s (e k) ^ 2 - lam₀| ≤
          |((Matrix.toEuclideanLin Y).singularValues (e k)) ^ 2 - D.s (e k) ^ 2| +
            |g Y - lam₀| := by
        rw [hk_eq]
        have hsub : D.s (e k) ^ 2 - lam₀ =
            (((Matrix.toEuclideanLin Y).singularValues (e k)) ^ 2 - lam₀) -
              (((Matrix.toEuclideanLin Y).singularValues (e k)) ^ 2 - D.s (e k) ^ 2) := by ring
        have h1 := abs_sub (((Matrix.toEuclideanLin Y).singularValues (e k)) ^ 2 - lam₀)
          (((Matrix.toEuclideanLin Y).singularValues (e k)) ^ 2 - D.s (e k) ^ 2)
        have h2 : |D.s (e k) ^ 2 - lam₀| ≤
            |((Matrix.toEuclideanLin Y).singularValues (e k)) ^ 2 - lam₀| +
              |((Matrix.toEuclideanLin Y).singularValues (e k)) ^ 2 - D.s (e k) ^ 2| := by
          rwa [← hsub] at h1
        linarith
      linarith [hY_sv k]
    simpa only [hki₀, hei₀] using hk_eq
  refine (hg_fderiv.congr_of_eventuallyEq hev_eq.symm).congr_fderiv ?_
  ext H
  have hinv_spec : ∀ y : ℝ,
      (df ∘L ContinuousLinearMap.inr ℝ (Matrix (Fin m) (Fin n) ℝ) ℝ)
        ((df ∘L ContinuousLinearMap.inr ℝ (Matrix (Fin m) (Fin n) ℝ) ℝ).inverse y) = y := by
    intro y
    let L : ℝ →L[ℝ] ℝ := df ∘L ContinuousLinearMap.inr ℝ (Matrix (Fin m) (Fin n) ℝ) ℝ
    change L (L.inverse y) = y
    have hdef : L.inverse = (hinv_inr.choose.symm : ℝ →L[ℝ] ℝ) := dite_eq_left hinv_inr
    rw [hdef]
    have hL_eq : (hinv_inr.choose : ℝ →L[ℝ] ℝ) = L := hinv_inr.choose_spec
    rw [← hL_eq]
    exact hinv_inr.choose.apply_symm_apply y
  have hinl_eval : (df ∘L ContinuousLinearMap.inl ℝ (Matrix (Fin m) (Fin n) ℝ) ℝ) H =
      -(c * (U₀ᵀ * (H * Y₀ᵀ + Y₀ * Hᵀ) * U₀) i₀ i₀) := by
    have hsub : (0 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) - (H * Y₀ᵀ + Y₀ * Hᵀ) =
        -(H * Y₀ᵀ + Y₀ * Hᵀ) := by simp
    simp only [df, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      charPolyGramFDeriv_apply, hsub, Matrix.mul_neg, Matrix.trace_neg]
    rw [hadj_trace_mul]
  have hinv_val :
      (df ∘L ContinuousLinearMap.inr ℝ (Matrix (Fin m) (Fin n) ℝ) ℝ).inverse
        ((df ∘L ContinuousLinearMap.inl ℝ (Matrix (Fin m) (Fin n) ℝ) ℝ) H) =
      -((U₀ᵀ * (H * Y₀ᵀ + Y₀ * Hᵀ) * U₀) i₀ i₀) := by
    apply mul_left_cancel₀ hc_ne
    rw [← hL_eval, hinv_spec, hinl_eval]
    ring
  simp only [neg_apply]
  change -(df ∘L ContinuousLinearMap.inr ℝ (Matrix (Fin m) (Fin n) ℝ) ℝ).inverse
      ((df ∘L ContinuousLinearMap.inl ℝ (Matrix (Fin m) (Fin n) ℝ) ℝ) H) =
    singularValueSqFDerivCLM D i H
  rw [hinv_val, neg_neg, singularValueSqFDerivCLM_apply]
  exact gram_quad_form_diag hmn hD.1 i H

private lemma hasFDerivAt_singularValues_of_le {m n : ℕ} (hmn : m ≤ n)
    {D : Matrix.CompactSVD m n (min m n)} {Y₀ : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsOrderedThinSVD Y₀) (hstrict : StrictAnti D.s) (hpos : ∀ j, 0 < D.s j)
    (i : Fin (min m n)) :
    HasFDerivAt
      (fun Y : Matrix (Fin m) (Fin n) ℝ ↦ (Matrix.toEuclideanLin Y).singularValues i)
      (singularValueFDerivCLM D i) Y₀ := by
  have hsq := hasFDerivAt_sq_singularValues_of_le hmn hD hstrict hpos i
  have hval : ((Matrix.toEuclideanLin Y₀).singularValues i) ^ 2 = D.s i ^ 2 := by
    rw [hD.singularValues_eq i]
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (D.s i ^ 2))) (D.s i ^ 2) :=
    Real.hasDerivAt_sqrt (sq_pos_of_pos (hpos i)).ne'
  have hcomp := (hval ▸ hsqrt).comp_hasFDerivAt Y₀ hsq
  have hcomp' := hcomp.congr_of_eventuallyEq
    (f₁ := fun Y : Matrix (Fin m) (Fin n) ℝ ↦ (Matrix.toEuclideanLin Y).singularValues i)
    (Filter.Eventually.of_forall fun Y ↦ by
      simpa only [Function.comp_apply] using
        (Real.sqrt_sq (LinearMap.singularValues_nonneg (Matrix.toEuclideanLin Y) i)).symm)
  refine hcomp'.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun H ↦ ?_
  have hsqrt_val : Real.sqrt (((Matrix.toEuclideanLin Y₀).singularValues i) ^ 2) = D.s i := by
    rw [hval, Real.sqrt_sq (le_of_lt (hpos i))]
  have hsi_ne : D.s i ≠ 0 := (hpos i).ne'
  change (1 / (2 * Real.sqrt (((Matrix.toEuclideanLin Y₀).singularValues i) ^ 2))) *
      (singularValueSqFDerivCLM D i H) = singularValueFDerivCLM D i H
  rw [hsqrt_val, singularValueSqFDerivCLM_apply, singularValueFDerivCLM_apply]
  field_simp [hsi_ne]

private noncomputable def transposeCLM (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin m) ℝ where
  toFun := Matrix.transpose
  map_add' := Matrix.transpose_add
  map_smul' c A := Matrix.transpose_smul c A
  cont := by
    refine continuous_pi fun j ↦ continuous_pi fun i ↦ ?_
    simp only [Matrix.transpose_apply]
    fun_prop

private lemma hasFDerivAt_singularValues_of_strictAnti_pos {m n : ℕ}
    {D : Matrix.CompactSVD m n (min m n)} {Y₀ : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsOrderedThinSVD Y₀) (hstrict : StrictAnti D.s) (hpos : ∀ j, 0 < D.s j)
    (i : Fin (min m n)) :
    HasFDerivAt
      (fun Y : Matrix (Fin m) (Fin n) ℝ ↦ (Matrix.toEuclideanLin Y).singularValues i)
      (singularValueFDerivCLM D i) Y₀ := by
  rcases le_total m n with hmn | hnm
  · exact hasFDerivAt_singularValues_of_le hmn hD hstrict hpos i
  · let D' := D.transpose.castRank (min_comm m n)
    have hD' : D'.IsOrderedThinSVD Y₀ᵀ := hD.transpose
    have hstrict' : StrictAnti D'.s := fun a b hab ↦ hstrict (show
      (Fin.cast (min_comm m n).symm a : Fin (min m n)) < Fin.cast (min_comm m n).symm b from hab)
    have hpos' : ∀ j, 0 < D'.s j := fun j ↦ hpos _
    let i' : Fin (min n m) := Fin.cast (min_comm m n) i
    have htr_fderiv : HasFDerivAt (transposeCLM m n) (transposeCLM m n) Y₀ :=
      (transposeCLM m n).hasFDerivAt
    have hcomp := (hasFDerivAt_singularValues_of_le hnm hD' hstrict' hpos' i').comp Y₀ htr_fderiv
    have hcomp' := hcomp.congr_of_eventuallyEq
      (f₁ := fun Y : Matrix (Fin m) (Fin n) ℝ ↦ (Matrix.toEuclideanLin Y).singularValues i)
      (Filter.Eventually.of_forall fun Y ↦ by
        have hadj : (Matrix.toEuclideanLin Yᵀ).singularValues =
            (Matrix.toEuclideanLin Y).singularValues := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
        simp only [Function.comp_apply, hadj]
        rfl)
    refine hcomp'.congr_fderiv ?_
    ext H
    have hcast_i : Fin.cast (min_comm m n).symm i' = i := Fin.ext rfl
    change (singularValueFDerivCLM D' i') Hᵀ = singularValueFDerivCLM D i H
    simp only [singularValueFDerivCLM_apply, D', Matrix.CompactSVD.castRank_U,
      Matrix.CompactSVD.castRank_V, Matrix.CompactSVD.transpose_U, Matrix.CompactSVD.transpose_V,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, hcast_i,
      Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))
      (t := (Finset.univ : Finset (Fin n)))]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    ring

end SingularValueDiff

/-! ### 3. Theorem 3.1: Euclidean Gradient Formula and Cyclic Trace Identity -/

section EuclideanGradient

/-- Closed-form Euclidean gradient $\nabla_Q f(Q) = \mathbf{A}^{-1}(U \phi'(\Sigma) V^\top) X^\top$
(Equation 3.4 of `arXiv:2508.19409v1`) evaluated at a compact SVD factorization `D` of
$\mathbf{A}(QX)$. -/
@[expose] noncomputable def euclideanGrad {l r b c : ℕ} (φ' : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b))) :
    Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ :=
  (disentangleMap l r b c).symm
    (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
      (D.U * Matrix.diagonal (fun i ↦ φ' (D.s i)) * D.Vᵀ)) * Xᵀ

/-- Definitional formula for `euclideanGrad` (Equation 3.4). -/
theorem euclideanGrad_def {l r b c : ℕ} (φ' : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b))) :
    euclideanGrad φ' X D =
      (disentangleMap l r b c).symm
        (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
          (D.U * Matrix.diagonal (fun i ↦ φ' (D.s i)) * D.Vᵀ)) * Xᵀ := rfl

private lemma trace_transpose_mul_reindex_symm {m n m' n' : Type*}
    [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (em : m ≃ m') (en : n ≃ n') (M : Matrix m' n' ℝ) (W : Matrix m n ℝ) :
    (Mᵀ * Matrix.reindex em en W).trace = ((Matrix.reindex em.symm en.symm M)ᵀ * W).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  refine Fintype.sum_equiv en.symm _ _ fun j ↦ ?_
  refine Fintype.sum_equiv em.symm _ _ fun i ↦ ?_
  simp

/-- **Cyclic trace / Frobenius inner product identity (Equation 3.6)**:
for any SVD candidate `D`, derivative profile `φ'`, flattened tensor `X`, and direction
`E : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ`,
$\mathrm{tr}(\phi'(\Sigma) U^\top \mathbf{A}(EX) V) = \langle \nabla_Q f(Q), E \rangle$. -/
theorem cyclic_trace_euclideanGrad {l r b c : ℕ} (φ' : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b)))
    (E : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    ∑ i : Fin (min (l * c) (r * b)),
        φ' (D.s i) *
          (D.Uᵀ * Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (E * X)) *
            D.V) i i =
      ⟪euclideanGrad φ' X D, E⟫_ℝ := by
  let W : Matrix (Fin (l * c)) (Fin (r * b)) ℝ :=
    Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (E * X))
  let Φ : Matrix (Fin (min (l * c) (r * b))) (Fin (min (l * c) (r * b))) ℝ :=
    Matrix.diagonal (fun i ↦ φ' (D.s i))
  let M : Matrix (Fin (l * c)) (Fin (r * b)) ℝ := D.U * Φ * D.Vᵀ
  let M' : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ :=
    Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm M
  have hstep1 : ∑ i : Fin (min (l * c) (r * b)), φ' (D.s i) * (D.Uᵀ * W * D.V) i i =
      (Φ * (D.Uᵀ * W * D.V)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Φ, Matrix.diagonal_mul]
  have hstep2 : (Φ * (D.Uᵀ * W * D.V)).trace = (Mᵀ * W).trace := by
    have hMt : Mᵀ = D.V * Φ * D.Uᵀ := by
      simp only [M, Φ, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
    calc
      (Φ * (D.Uᵀ * W * D.V)).trace = ((Φ * (D.Uᵀ * W)) * D.V).trace := by
        simp only [Matrix.mul_assoc]
      _ = (D.V * (Φ * (D.Uᵀ * W))).trace := Matrix.trace_mul_comm _ D.V
      _ = ((D.V * Φ * D.Uᵀ) * W).trace := by simp only [Matrix.mul_assoc]
      _ = (Mᵀ * W).trace := by rw [hMt]
  have hstep3 : (Mᵀ * W).trace = (M'ᵀ * disentangleMap l r b c (E * X)).trace :=
    trace_transpose_mul_reindex_symm finProdFinEquiv finProdFinEquiv M
      (disentangleMap l r b c (E * X))
  have hstep4 : (M'ᵀ * disentangleMap l r b c (E * X)).trace =
      (((disentangleMap l r b c).symm M')ᵀ * (E * X)).trace :=
    trace_transpose_mul_disentangleMap M' (E * X)
  have hstep5 : (((disentangleMap l r b c).symm M')ᵀ * (E * X)).trace =
      ⟪((disentangleMap l r b c).symm M') * Xᵀ, E⟫_ℝ := by
    let ZT := ((disentangleMap l r b c).symm M')ᵀ
    calc
      (ZT * (E * X)).trace = ((ZT * E) * X).trace :=
        congrArg Matrix.trace (Matrix.mul_assoc _ _ _).symm
      _ = (X * (ZT * E)).trace := Matrix.trace_mul_comm _ X
      _ = ((X * ZT) * E).trace := congrArg Matrix.trace (Matrix.mul_assoc _ _ _).symm
      _ = (((disentangleMap l r b c).symm M' * Xᵀ)ᵀ * E).trace := by
        congr 1
        simp only [ZT, Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = ⟪((disentangleMap l r b c).symm M') * Xᵀ, E⟫_ℝ := by
        rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
          Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hstep1, hstep2, hstep3, hstep4, hstep5, euclideanGrad_def]

/-- Continuous linear functional $E \mapsto \langle \nabla_Q f(Q), E \rangle$ on
$\mathbb{R}^{lr \times lr}$ representing the Fréchet derivative $Df(Q)$ under the Frobenius inner
product. -/
@[expose] noncomputable def euclideanGradCLM {l r b c : ℕ} (φ' : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b))) :
    Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →L[ℝ] ℝ where
  toFun E := ⟪euclideanGrad φ' X D, E⟫_ℝ
  map_add' E₁ E₂ := inner_add_right _ _ _
  map_smul' k E := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_smul, Matrix.trace_smul,
      RingHom.id_apply]
  cont := continuous_const.inner continuous_id

@[simp, grind =] theorem euclideanGradCLM_apply {l r b c : ℕ} (φ' : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b)))
    (E : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    euclideanGradCLM φ' X D E = ⟪euclideanGrad φ' X D, E⟫_ℝ := rfl

private noncomputable def disentangleLeftMulCLM (l r b c : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) :
    Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →L[ℝ] Matrix (Fin (l * c)) (Fin (r * b)) ℝ where
  toFun E := Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (E * X))
  map_add' E₁ E₂ := by rw [Matrix.add_mul, map_add]; rfl
  map_smul' k E := by rw [Matrix.smul_mul, map_smul, RingHom.id_apply]; rfl
  cont := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hentry : (fun E : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ ↦
        Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (E * X)) i j) =
        fun E ↦ (E * X)
          ((finProdFinEquiv.symm i).1, (finProdFinEquiv.symm j).1)
          ((finProdFinEquiv.symm j).2, (finProdFinEquiv.symm i).2) := by
      ext E
      rfl
    rw [hentry]
    simp only [Matrix.mul_apply]
    fun_prop

@[simp] private lemma disentangleLeftMulCLM_apply {l r b c : ℕ}
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (E : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    disentangleLeftMulCLM l r b c X E =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (E * X)) := rfl

/-- **Theorem 3.1**:
When $\mathbf{A}(QX) = U \Sigma V^\top$ has strictly decreasing positive singular values
$\sigma_1 > \dots > \sigma_m > 0$ and $\phi$ is differentiable at each $\sigma_i$, the spectral
disentangling objective $f(Q) = \sum_{i=1}^m \phi(\sigma_i(\mathbf{A}(QX)))$ is Fréchet
differentiable at $Q$ with gradient $\nabla_Q f(Q) = \mathbf{A}^{-1}(U \phi'(\Sigma) V^\top) X^\top$
represented via `euclideanGradCLM` ($E \mapsto \langle \nabla_Q f(Q), E \rangle$). -/
theorem hasFDerivAt_spectralDisentangleCost {l r b c : ℕ} {φ φ' : ℝ → ℝ}
    {X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ}
    {Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    {D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b))}
    (hD : D.IsOrderedThinSVD
      (Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (Q * X))))
    (hstrict : StrictAnti D.s) (hpos : ∀ i, 0 < D.s i)
    (hφ : ∀ i, HasDerivAt φ (φ' (D.s i)) (D.s i)) :
    HasFDerivAt (spectralDisentangleCost φ X) (euclideanGradCLM φ' X D) Q := by
  let Y₀ := Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (Q * X))
  have hterm : ∀ i : Fin (min (l * c) (r * b)),
      HasFDerivAt
        (fun Y : Matrix (Fin (l * c)) (Fin (r * b)) ℝ ↦
          φ ((Matrix.toEuclideanLin Y).singularValues i))
        (φ' (D.s i) • singularValueFDerivCLM D i) Y₀ := by
    intro i
    have hsi : (Matrix.toEuclideanLin Y₀).singularValues i = D.s i := (hD.singularValues_eq i).symm
    have hφi : HasDerivAt φ (φ' ((Matrix.toEuclideanLin Y₀).singularValues i))
        ((Matrix.toEuclideanLin Y₀).singularValues i) := by
      rw [hsi]; exact hφ i
    have hcomp := hφi.comp_hasFDerivAt Y₀
      (hasFDerivAt_singularValues_of_strictAnti_pos hD hstrict hpos i)
    exact hcomp.congr_fderiv (by rw [hsi]; rfl)
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i
  have hcomp := hsum.comp Q (disentangleLeftMulCLM l r b c X).hasFDerivAt
  have hcomp' := hcomp.congr_of_eventuallyEq (f₁ := spectralDisentangleCost φ X)
    (Filter.Eventually.of_forall fun Q' ↦ by
      simp only [spectralDisentangleCost_def, Function.comp_apply, Finset.sum_apply,
        disentangleLeftMulCLM_apply, singularValues_toEuclideanLin_reindex]
      exact (Fin.sum_univ_eq_sum_range
        (fun j ↦ φ ((Matrix.toEuclideanLin (disentangleMap l r b c (Q' * X))).singularValues j))
        (min (l * c) (r * b))).symm)
  refine hcomp'.congr_fderiv ?_
  ext E
  change ((∑ i : Fin (min (l * c) (r * b)),
      φ' (D.s i) • singularValueFDerivCLM D i) (disentangleLeftMulCLM l r b c X E)) =
    euclideanGradCLM φ' X D E
  simp only [sum_apply, smul_apply, singularValueFDerivCLM_apply, disentangleLeftMulCLM_apply,
    euclideanGradCLM_apply, smul_eq_mul]
  exact cyclic_trace_euclideanGrad φ' X D E

open scoped Matrix.Norms.Frobenius in
/-- Directional derivative form of Theorem 3.1:
$Df(Q)[E] = \langle \nabla_Q f(Q), E \rangle$ for every direction
$E \in \mathbb{R}^{lr \times lr}$. -/
theorem hasFDerivAt_spectralDisentangleCost_apply {l r b c : ℕ} {φ φ' : ℝ → ℝ}
    {X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ}
    {Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    {D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b))}
    (hD : D.IsOrderedThinSVD
      (Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (Q * X))))
    (hstrict : StrictAnti D.s) (hpos : ∀ i, 0 < D.s i)
    (hφ : ∀ i, HasDerivAt φ (φ' (D.s i)) (D.s i))
    (E : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    fderiv ℝ (spectralDisentangleCost φ X) Q E = ⟪euclideanGrad φ' X D, E⟫_ℝ := by
  rw [(hasFDerivAt_spectralDisentangleCost hD hstrict hpos hφ).fderiv]
  rfl

open scoped Matrix.Norms.Frobenius in
/-- **Riesz uniqueness of the Euclidean gradient** (lines 308–309): $\nabla_Q f(Q)$ is the unique
matrix $G \in \mathbb{R}^{lr \times lr}$ satisfying $\langle G, E \rangle = \langle \nabla_Q f(Q),
E \rangle$ for all directions $E \in \mathbb{R}^{lr \times lr}$. -/
theorem euclideanGrad_unique {l r b c : ℕ} {φ' : ℝ → ℝ}
    {X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ}
    {D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b))}
    {G : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hG : ∀ E : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ, ⟪G, E⟫_ℝ = ⟪euclideanGrad φ' X D, E⟫_ℝ) :
    G = euclideanGrad φ' X D := by
  have hsub : ⟪G - euclideanGrad φ' X D, G - euclideanGrad φ' X D⟫_ℝ = 0 := by
    rw [inner_sub_left, hG, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hsub)

open scoped Matrix.Norms.Frobenius in
/-- Combined chain-rule directional derivative of the unconstrained cost $g(s) = f(e^{B(s)})$ at
$s = 0$ in direction $\Delta$ (Equations 3.2 and 3.4):
$Dg(0)[\Delta] = \langle \nabla_Q f(I), B(\Delta) \rangle$. -/
theorem hasFDerivAt_unconstrainedDisentangleCost_zero_apply {l r b c : ℕ} {φ φ' : ℝ → ℝ}
    {X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ}
    {D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b))}
    (hD : D.IsOrderedThinSVD
      (Matrix.reindex finProdFinEquiv finProdFinEquiv
        (disentangleMap l r b c ((1 : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) * X))))
    (hstrict : StrictAnti D.s) (hpos : ∀ i, 0 < D.s i)
    (hφ : ∀ i, HasDerivAt φ (φ' (D.s i)) (D.s i))
    (Δ : {p : Fin (l * r) × Fin (l * r) // p.2 < p.1} → ℝ) :
    fderiv ℝ (unconstrainedDisentangleCost φ X) 0 Δ =
      ⟪euclideanGrad φ' X D, skewLowerTriProdCLM l r Δ⟫_ℝ := by
  have h0 := hasFDerivAt_unconstrainedDisentangleCost_zero
    (hasFDerivAt_spectralDisentangleCost hD hstrict hpos hφ)
  rw [h0.fderiv]
  rfl

end EuclideanGradient

/-! ### 4. Algorithm 1: Euclidean Gradient Evaluation -/

section Algorithm1

/-- Algorithm 1 (`\label{alg:Euclidean_grad}` in `arXiv:2508.19409v1`, lines 314–327):
computes the Euclidean gradient $\nabla_Q f(Q)$ in three steps:
1. $Y = \mathbf{A}(QX)$,
2. $[U, \Sigma, V] = \mathrm{svd}(Y)$ via `Matrix.canonicalThinSVD`,
3. $\nabla_Q f(Q) = \mathbf{A}^{-1}(U \phi'(\Sigma) V^\top) X^\top$. -/
@[expose] noncomputable def euclideanGradAlg {l r b c : ℕ} (φ' : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ :=
  let Y := Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (Q * X))
  let D := Matrix.canonicalThinSVD Y
  (disentangleMap l r b c).symm
    (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
      (D.U * Matrix.diagonal (fun i ↦ φ' (D.s i)) * D.Vᵀ)) * Xᵀ

/-- Definitional three-step expansion of `euclideanGradAlg`. -/
theorem euclideanGradAlg_def {l r b c : ℕ} (φ' : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    euclideanGradAlg φ' X Q =
      let Y := Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (Q * X))
      let D := Matrix.canonicalThinSVD Y
      (disentangleMap l r b c).symm
        (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
          (D.U * Matrix.diagonal (fun i ↦ φ' (D.s i)) * D.Vᵀ)) * Xᵀ := rfl

/-- Algorithm 1 agrees identically with `euclideanGrad` evaluated at `Matrix.canonicalThinSVD`
of $\mathbf{A}(QX)$. -/
theorem euclideanGradAlg_eq_euclideanGrad {l r b c : ℕ} (φ' : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    euclideanGradAlg φ' X Q =
      euclideanGrad φ' X
        (Matrix.canonicalThinSVD
          (Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (Q * X)))) :=
  rfl

/-- Correctness of Algorithm 1: when $\mathbf{A}(QX)$ has strictly decreasing positive singular
values and $\phi$ is differentiable at each singular value, `euclideanGradAlg φ' X Q` represents
the Fréchet derivative of `spectralDisentangleCost φ X` at $Q$. -/
theorem hasFDerivAt_spectralDisentangleCost_euclideanGradAlg {l r b c : ℕ} {φ φ' : ℝ → ℝ}
    {X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ}
    {Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hstrict : StrictAnti
      (Matrix.canonicalThinSVD
        (Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (Q * X)))).s)
    (hpos : ∀ i, 0 <
      (Matrix.canonicalThinSVD
        (Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (Q * X)))).s i)
    (hφ : ∀ i, HasDerivAt φ
      (φ' ((Matrix.canonicalThinSVD
        (Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (Q * X)))).s i))
      ((Matrix.canonicalThinSVD
        (Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (Q * X)))).s i)) :
    HasFDerivAt (spectralDisentangleCost φ X)
      (euclideanGradCLM φ' X
        (Matrix.canonicalThinSVD
          (Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (Q * X))))) Q :=
  hasFDerivAt_spectralDisentangleCost (Matrix.isOrderedThinSVD_canonicalThinSVD _)
    hstrict hpos hφ

end Algorithm1

end Papers.arxiv_2508_19409
