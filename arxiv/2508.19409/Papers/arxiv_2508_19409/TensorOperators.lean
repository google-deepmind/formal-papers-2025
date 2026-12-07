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

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.SingularValues

/-!
# Tensor Disentanglement: Reshaping, Mode Permutation, and Gauge Invariance

This module formalizes Section 1 (*Introduction*, gauge transformations of contracted tensor bonds)
and the tensor operator definitions of Section 2 (*Problem Formulation and Notation*) of Wei,
Dektor, Shen, Wen, and Yang (`arXiv:2508.19409v1`, *Numerical Optimization for Tensor
Disentanglement*).

Given a four-way real tensor $\mathcal{X} \in \mathbb{R}^{l \times r \times b \times c}$ modeled on
`Fin l → Fin r → Fin b → Fin c → ℝ`, we define the flattening linear equivalence $\mathbf{M}$,
the `[1, 4, 2, 3]` mode permutation $\mathbf{P}$, and the disentangle map
$\mathbf{A} = \mathbf{M} \circ \mathbf{P} \circ \mathbf{M}^{-1} :
\mathbb{R}^{lr \times bc} \simeq \mathbb{R}^{lc \times rb}$, proving Frobenius isometricity,
adjointness, bond gauge invariance under $Q \in O(lr)$, and singular-value invariance under local
Kronecker factors $Q_l \otimes Q_r \in O(l) \times O(r)$.

## Main declarations

* `Papers.arxiv_2508_19409.tensorFlatten`: flattening equivalence $\mathbf{M}$.
* `Papers.arxiv_2508_19409.tensorPermute`: `[1, 4, 2, 3]` mode permutation $\mathbf{P}$.
* `Papers.arxiv_2508_19409.disentangleMap`: disentangle linear equivalence $\mathbf{A}$.
* `Papers.arxiv_2508_19409.disentangleLinearIsometryEquiv`: bundled Frobenius isometry
  $\mathbf{A} : \mathbb{R}^{lr \times bc} \simeq_{\ell_2} \mathbb{R}^{lc \times rb}$.
* `Papers.arxiv_2508_19409.gauge_transpose_mul_mul` and
  `Papers.arxiv_2508_19409.gauge_mul_mul_transpose`: bond gauge invariance under $Q \in O(lr)$.
* `Papers.arxiv_2508_19409.disentangleMap_kronecker_mul` and
  `Papers.arxiv_2508_19409.singularValues_disentangleMap_kronecker_mul`: local Kronecker
  equivariance and singular-value invariance.

## Source correspondence

* Section 1 (`\label{sec:intro}`, lines 126–128, Figure 1): `gauge_transpose_mul_mul`,
  `gauge_mul_mul_transpose`.
* Section 2 (lines 153–165, Figure 3): `tensorFlatten`, `tensorPermute`, `disentangleMap`,
  `disentangleMap_eq_comp`, `disentangleMap_symm_eq_comp`, `disentangleLinearIsometryEquiv`.
* Section 6.1 (lines 695–700): `kronecker_mem_orthogonalGroup`, `disentangleMap_kronecker_mul`,
  `singularValues_disentangleMap_kronecker_mul`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Equation (2.5) in
`SpectralObjectives.lean`.
-/

public section

namespace Papers.arxiv_2508_19409

open scoped Matrix Kronecker InnerProductSpace

/-! ### 1. Tensor Reshaping, Mode Permutation, and the Disentangle Isometry -/

section TensorOperators

/-- Linear equivalence $\mathbf{M} : \mathbb{R}^{l \times r \times b \times c} \to
\mathbb{R}^{lr \times bc}$ flattening a 4-way tensor, with $\mathbf{M}^{-1}$ given by `.symm`. -/
@[expose] def tensorFlatten (l r b c : ℕ) :
    (Fin l → Fin r → Fin b → Fin c → ℝ) ≃ₗ[ℝ] Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ where
  toFun 𝒳 := Matrix.of fun p q ↦ 𝒳 p.1 p.2 q.1 q.2
  invFun X il ir ib ic := X (il, ir) (ib, ic)
  left_inv _ := rfl
  right_inv X := by ext ⟨il, ir⟩ ⟨ib, ic⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional matrix-constructor formula for `tensorFlatten`. -/
theorem tensorFlatten_def (l r b c : ℕ) (𝒳 : Fin l → Fin r → Fin b → Fin c → ℝ) :
    tensorFlatten l r b c 𝒳 = Matrix.of fun p q ↦ 𝒳 p.1 p.2 q.1 q.2 := rfl

@[simp, grind =] theorem tensorFlatten_apply {l r b c : ℕ} (𝒳 : Fin l → Fin r → Fin b → Fin c → ℝ)
    (il : Fin l) (ir : Fin r) (ib : Fin b) (ic : Fin c) :
    tensorFlatten l r b c 𝒳 (il, ir) (ib, ic) = 𝒳 il ir ib ic := rfl

/-- Pair-indexed evaluation of `tensorFlatten`. -/
theorem tensorFlatten_prod_apply {l r b c : ℕ} (𝒳 : Fin l → Fin r → Fin b → Fin c → ℝ)
    (p : Fin l × Fin r) (q : Fin b × Fin c) :
    tensorFlatten l r b c 𝒳 p q = 𝒳 p.1 p.2 q.1 q.2 := rfl

@[simp, grind =] theorem tensorFlatten_symm_apply {l r b c : ℕ}
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (il : Fin l) (ir : Fin r) (ib : Fin b) (ic : Fin c) :
    (tensorFlatten l r b c).symm X il ir ib ic = X (il, ir) (ib, ic) := rfl

/-- Linear equivalence $\mathbf{P} : \mathbb{R}^{l \times r \times b \times c} \to
\mathbb{R}^{l \times c \times r \times b}$ permuting tensor modes in order `[1, 4, 2, 3]`. -/
@[expose] def tensorPermute (l r b c : ℕ) :
    (Fin l → Fin r → Fin b → Fin c → ℝ) ≃ₗ[ℝ] (Fin l → Fin c → Fin r → Fin b → ℝ) where
  toFun 𝒳 il ic ir ib := 𝒳 il ir ib ic
  invFun 𝒴 il ir ib ic := 𝒴 il ic ir ib
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional coordinate formula for `tensorPermute`. -/
theorem tensorPermute_def (l r b c : ℕ) (𝒳 : Fin l → Fin r → Fin b → Fin c → ℝ) :
    tensorPermute l r b c 𝒳 = fun il ic ir ib ↦ 𝒳 il ir ib ic := rfl

@[simp, grind =] theorem tensorPermute_apply {l r b c : ℕ} (𝒳 : Fin l → Fin r → Fin b → Fin c → ℝ)
    (il : Fin l) (ic : Fin c) (ir : Fin r) (ib : Fin b) :
    tensorPermute l r b c 𝒳 il ic ir ib = 𝒳 il ir ib ic := rfl

@[simp, grind =] theorem tensorPermute_symm_apply {l r b c : ℕ}
    (𝒴 : Fin l → Fin c → Fin r → Fin b → ℝ) (il : Fin l) (ir : Fin r) (ib : Fin b) (ic : Fin c) :
    (tensorPermute l r b c).symm 𝒴 il ir ib ic = 𝒴 il ic ir ib := rfl

/-- Applying $\mathbf{P}^{-1}$ after $\mathbf{P}$ recovers the original 4-way tensor. -/
theorem tensorPermute_symm_apply_apply (l r b c : ℕ) (𝒳 : Fin l → Fin r → Fin b → Fin c → ℝ) :
    (tensorPermute l r b c).symm (tensorPermute l r b c 𝒳) = 𝒳 :=
  (tensorPermute l r b c).symm_apply_apply 𝒳

/-- Disentangle linear equivalence $\mathbf{A} = \mathbf{M} \circ \mathbf{P} \circ \mathbf{M}^{-1} :
\mathbb{R}^{lr \times bc} \to \mathbb{R}^{lc \times rb}$, with inverse `.symm`. -/
@[expose] def disentangleMap (l r b c : ℕ) :
    Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ ≃ₗ[ℝ] Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ :=
  ((tensorFlatten l r b c).symm.trans (tensorPermute l r b c)).trans (tensorFlatten l c r b)

/-- Definitional composition formula for `disentangleMap`. -/
theorem disentangleMap_def (l r b c : ℕ) :
    disentangleMap l r b c = ((tensorFlatten l r b c).symm.trans (tensorPermute l r b c)).trans
      (tensorFlatten l c r b) := rfl

/-- Exact factorization $\mathbf{A}(X) = \mathbf{M}(\mathbf{P}(\mathbf{M}^{-1}(X)))$. -/
theorem disentangleMap_eq_comp (l r b c : ℕ) (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) :
    disentangleMap l r b c X =
      tensorFlatten l c r b (tensorPermute l r b c ((tensorFlatten l r b c).symm X)) := rfl

/-- Exact inverse factorization
$\mathbf{A}^{-1}(Y) = \mathbf{M}(\mathbf{P}^{-1}(\mathbf{M}^{-1}(Y)))$. -/
theorem disentangleMap_symm_eq_comp (l r b c : ℕ) (Y : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ) :
    (disentangleMap l r b c).symm Y =
      tensorFlatten l r b c ((tensorPermute l r b c).symm ((tensorFlatten l c r b).symm Y)) := rfl

@[simp, grind =] theorem disentangleMap_apply {l r b c : ℕ}
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (il : Fin l) (ic : Fin c) (ir : Fin r) (ib : Fin b) :
    disentangleMap l r b c X (il, ic) (ir, ib) = X (il, ir) (ib, ic) := rfl

@[simp, grind =] theorem disentangleMap_symm_apply {l r b c : ℕ}
    (Y : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ)
    (il : Fin l) (ir : Fin r) (ib : Fin b) (ic : Fin c) :
    (disentangleMap l r b c).symm Y (il, ir) (ib, ic) = Y (il, ic) (ir, ib) := rfl

section FrobeniusIsometry

open scoped Matrix.Norms.Frobenius

private def disentangleIndexEquiv (l r b c : ℕ) :
    (Fin l × Fin c) × (Fin r × Fin b) ≃ (Fin l × Fin r) × (Fin b × Fin c) where
  toFun p := ((p.1.1, p.2.1), (p.2.2, p.1.2))
  invFun q := ((q.1.1, q.2.2), (q.1.2, q.2.1))
  left_inv p := by rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
  right_inv q := by rcases q with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

section
variable {l r b c : ℕ}

/-- `disentangleMap` preserves the Frobenius inner product ($\mathbf{A}$ is unitary). -/
theorem inner_disentangleMap (X₁ X₂ : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) :
    ⟪disentangleMap l r b c X₁, disentangleMap l r b c X₂⟫_ℝ = ⟪X₁, X₂⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
    ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (disentangleIndexEquiv l r b c) _ _ fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

/-- `(disentangleMap l r b c).symm` preserves the Frobenius inner product. -/
theorem inner_disentangleMap_symm (Y₁ Y₂ : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ) :
    ⟪(disentangleMap l r b c).symm Y₁, (disentangleMap l r b c).symm Y₂⟫_ℝ = ⟪Y₁, Y₂⟫_ℝ := by
  rw [← inner_disentangleMap ((disentangleMap l r b c).symm Y₁) ((disentangleMap l r b c).symm Y₂),
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- `disentangleMap` preserves the Frobenius norm. -/
@[simp, grind =] theorem norm_disentangleMap (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) :
    ‖disentangleMap l r b c X‖ = ‖X‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_disentangleMap]

/-- `(disentangleMap l r b c).symm` preserves the Frobenius norm. -/
@[simp, grind =] theorem norm_disentangleMap_symm (Y : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ) :
    ‖(disentangleMap l r b c).symm Y‖ = ‖Y‖ := by
  conv_rhs => rw [← (disentangleMap l r b c).apply_symm_apply Y]
  exact (norm_disentangleMap _).symm

/-- Left Frobenius adjointness $\langle \mathbf{A}(X), Y \rangle = \langle X, \mathbf{A}^{-1}(Y)
\rangle$. -/
theorem inner_disentangleMap_left (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Y : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ) :
    ⟪disentangleMap l r b c X, Y⟫_ℝ = ⟪X, (disentangleMap l r b c).symm Y⟫_ℝ := by
  conv_lhs => rw [← (disentangleMap l r b c).apply_symm_apply Y]
  exact inner_disentangleMap X ((disentangleMap l r b c).symm Y)

/-- Right Frobenius adjointness $\langle Y, \mathbf{A}(X) \rangle = \langle \mathbf{A}^{-1}(Y), X
\rangle$. -/
theorem inner_disentangleMap_right (Y : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) :
    ⟪Y, disentangleMap l r b c X⟫_ℝ = ⟪(disentangleMap l r b c).symm Y, X⟫_ℝ := by
  rw [real_inner_comm, inner_disentangleMap_left, real_inner_comm]

/-- Trace-pairing adjointness $\mathrm{tr}(Y^\top \mathbf{A}(X)) =
\mathrm{tr}(\mathbf{A}^{-1}(Y)^\top X)$. -/
theorem trace_transpose_mul_disentangleMap (Y : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) :
    (Yᵀ * disentangleMap l r b c X).trace = (((disentangleMap l r b c).symm Y)ᵀ * X).trace := by
  simpa only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial] using inner_disentangleMap_right Y X

end

/-- Bundled Frobenius linear isometric equivalence $\mathbf{A} :
\mathbb{R}^{lr \times bc} \simeq_{\ell_2} \mathbb{R}^{lc \times rb}$. -/
@[expose] def disentangleLinearIsometryEquiv (l r b c : ℕ) :
    Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ ≃ₗᵢ[ℝ] Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ where
  toLinearEquiv := disentangleMap l r b c
  norm_map' := norm_disentangleMap

/-- Definitional expansion of `disentangleLinearIsometryEquiv`. -/
theorem disentangleLinearIsometryEquiv_def (l r b c : ℕ) :
    (disentangleLinearIsometryEquiv l r b c).toLinearEquiv = disentangleMap l r b c := rfl

@[simp, grind =] theorem disentangleLinearIsometryEquiv_apply {l r b c : ℕ}
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) :
    disentangleLinearIsometryEquiv l r b c X = disentangleMap l r b c X := rfl

@[simp, grind =] theorem disentangleLinearIsometryEquiv_symm_apply {l r b c : ℕ}
    (Y : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ) :
    (disentangleLinearIsometryEquiv l r b c).symm Y = (disentangleMap l r b c).symm Y := rfl

end FrobeniusIsometry

end TensorOperators

/-! ### 2. Bond Gauge Invariance and Local Kronecker Equivariance -/

section GaugeAndKronecker

private lemma mem_unitaryGroup_iff_mem_orthogonalGroup_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} : U ∈ Matrix.unitaryGroup ι ℝ ↔ U ∈ Matrix.orthogonalGroup ι ℝ := Iff.rfl

/-- Gauge invariance of a shared row-contracted tensor bond: $(QX)^\top (QY) = X^\top Y$ for
$Q \in O(lr)$. -/
theorem gauge_transpose_mul_mul {l r : ℕ} {κ₁ κ₂ : Type*}
    (Q : Matrix.orthogonalGroup (Fin l × Fin r) ℝ)
    (X : Matrix (Fin l × Fin r) κ₁ ℝ) (Y : Matrix (Fin l × Fin r) κ₂ ℝ) :
    ((Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) * X)ᵀ *
      ((Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) * Y) = Xᵀ * Y := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)ᵀ,
    (Matrix.mem_orthogonalGroup_iff' _ _).mp Q.2, Matrix.one_mul]

/-- Gauge invariance of a contracted bond with $Q$ and $Q^\top$ inserted on adjacent tensors:
$(Z Q)(Q^\top X) = Z X$ for $Q \in O(lr)$. -/
theorem gauge_mul_mul_transpose {l r : ℕ} {κ₁ κ₂ : Type*}
    (Q : Matrix.orthogonalGroup (Fin l × Fin r) ℝ)
    (Z : Matrix κ₁ (Fin l × Fin r) ℝ) (X : Matrix (Fin l × Fin r) κ₂ ℝ) :
    (Z * (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)) *
      ((Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)ᵀ * X) = Z * X := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ),
    (Matrix.mem_orthogonalGroup_iff _ _).mp Q.2, Matrix.one_mul]

/-- The Kronecker product of two real orthogonal matrices is orthogonal. -/
theorem kronecker_mem_orthogonalGroup {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {Q₁ : Matrix m m ℝ} {Q₂ : Matrix n n ℝ}
    (h₁ : Q₁ ∈ Matrix.orthogonalGroup m ℝ) (h₂ : Q₂ ∈ Matrix.orthogonalGroup n ℝ) :
    Q₁ ⊗ₖ Q₂ ∈ Matrix.orthogonalGroup (m × n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have htr : (Q₁ ⊗ₖ Q₂)ᵀ = Q₁ᵀ ⊗ₖ Q₂ᵀ := rfl
  rw [htr, ← Matrix.mul_kronecker_mul, (Matrix.mem_orthogonalGroup_iff _ _).mp h₁,
    (Matrix.mem_orthogonalGroup_iff _ _).mp h₂, Matrix.one_kronecker_one]

section
variable {l r b c : ℕ}

/-- **Kronecker equivariance of `disentangleMap`**: $(Q_l \otimes Q_r) X$ maps under $\mathbf{A}$
to $(Q_l \otimes I_c) \mathbf{A}(X) (Q_r \otimes I_b)^\top$. -/
theorem disentangleMap_kronecker_mul (Q_l : Matrix (Fin l) (Fin l) ℝ)
    (Q_r : Matrix (Fin r) (Fin r) ℝ) (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) :
    disentangleMap l r b c ((Q_l ⊗ₖ Q_r) * X) =
      (Q_l ⊗ₖ (1 : Matrix (Fin c) (Fin c) ℝ)) * disentangleMap l r b c X *
        (Q_r ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℝ))ᵀ := by
  ext ⟨il, ic⟩ ⟨ir, ib⟩
  rw [disentangleMap_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have hleft (jr : Fin r) (jb : Fin b) :
      ((Q_l ⊗ₖ (1 : Matrix (Fin c) (Fin c) ℝ)) * disentangleMap l r b c X) (il, ic) (jr, jb) =
        ∑ jl : Fin l, Q_l il jl * X (jl, jr) (jb, ic) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun jl _ ↦ ?_
    rw [Finset.sum_eq_single ic (fun jc _ hjc ↦ by simp [Ne.symm hjc])
      (fun h ↦ False.elim (h (Finset.mem_univ ic)))]; simp
  rw [Matrix.mul_apply, Fintype.sum_prod_type]; simp_rw [hleft]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun jr _ ↦ ?_
  rw [Finset.sum_eq_single ib (fun jb _ hjb ↦ by simp [Matrix.transpose_apply, Ne.symm hjb])
    (fun h ↦ False.elim (h (Finset.mem_univ ib)))]
  simp only [Matrix.transpose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Inverse Kronecker equivariance for `(disentangleMap l r b c).symm`. -/
theorem disentangleMap_symm_kronecker_mul (Q_l : Matrix (Fin l) (Fin l) ℝ)
    (Q_r : Matrix (Fin r) (Fin r) ℝ) (Y : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ) :
    (disentangleMap l r b c).symm
        ((Q_l ⊗ₖ (1 : Matrix (Fin c) (Fin c) ℝ)) * Y *
          (Q_r ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℝ))ᵀ) =
      (Q_l ⊗ₖ Q_r) * (disentangleMap l r b c).symm Y := by
  apply (disentangleMap l r b c).injective
  rw [LinearEquiv.apply_symm_apply, disentangleMap_kronecker_mul, LinearEquiv.apply_symm_apply]

/-- Local orthogonal Kronecker factors $Q_l \otimes Q_r \in O(l) \times O(r)$ preserve every
singular value of $\mathbf{A}(X)$. -/
theorem singularValues_disentangleMap_kronecker_mul
    {Q_l : Matrix (Fin l) (Fin l) ℝ} {Q_r : Matrix (Fin r) (Fin r) ℝ}
    (hQl : Q_l ∈ Matrix.orthogonalGroup (Fin l) ℝ) (hQr : Q_r ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) :
    (Matrix.toEuclideanLin (disentangleMap l r b c ((Q_l ⊗ₖ Q_r) * X))).singularValues =
      (Matrix.toEuclideanLin (disentangleMap l r b c X)).singularValues := by
  have hU : Q_l ⊗ₖ (1 : Matrix (Fin c) (Fin c) ℝ) ∈ Matrix.unitaryGroup (Fin l × Fin c) ℝ :=
    mem_unitaryGroup_iff_mem_orthogonalGroup_real.mpr
      (kronecker_mem_orthogonalGroup hQl (one_mem _))
  have hV0 : Q_r ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℝ) ∈ Matrix.orthogonalGroup (Fin r × Fin b) ℝ :=
    kronecker_mem_orthogonalGroup hQr (one_mem _)
  have hV : (Q_r ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℝ))ᵀ ∈ Matrix.unitaryGroup (Fin r × Fin b) ℝ := by
    rw [mem_unitaryGroup_iff_mem_orthogonalGroup_real, Matrix.mem_orthogonalGroup_iff,
      Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' _ _).mp hV0
  rw [disentangleMap_kronecker_mul]
  exact (Matrix.singularValues_toEuclideanLin_mul_unitary _ ⟨_, hV⟩).trans
    (Matrix.singularValues_toEuclideanLin_unitary_mul _ ⟨_, hU⟩)

end

end GaugeAndKronecker

end Papers.arxiv_2508_19409
