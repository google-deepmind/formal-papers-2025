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
public import Papers.arxiv_2508_19409.UnconstrainedGrad
public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Tensor Disentanglement: Riemannian Gradient, Hessian, RCG, and Trust-Region Newton

This module formalizes Section 4 (*Riemannian optimization*, Equations (4.1)–(4.17) and
Algorithms 2–4) of Wei, Dektor, Shen, Wen, and Yang (`arXiv:2508.19409v1`, *Numerical
Optimization for Tensor Disentanglement*).

## Main declarations

* **Tangent space $T_Q O(n)$ and orthogonal projector $\mathrm{Proj}_Q$ (Equations (4.1)–(4.2))**:
  `Papers.arxiv_2508_19409.orthogonalTangentSubmoduleOf`,
  `Papers.arxiv_2508_19409.orthogonalTangentSubmodule`,
  `Papers.arxiv_2508_19409.orthogonalTangentEquivSkew`,
  `Papers.arxiv_2508_19409.finrank_orthogonalTangentSubmodule`,
  `Papers.arxiv_2508_19409.orthogonalTangentProjOf`,
  `Papers.arxiv_2508_19409.orthogonalTangentProj`,
  `Papers.arxiv_2508_19409.orthogonalTangentProjOf_mem`,
  `Papers.arxiv_2508_19409.orthogonalTangentProjOf_eq_self_of_mem`,
  `Papers.arxiv_2508_19409.inner_orthogonalTangentProjOf_left`,
  `Papers.arxiv_2508_19409.hasFDerivAt_orthogonalTangentProjOf_comp`.
* **Riemannian gradient $\mathrm{grad}\,f(Q)$ (Equation (4.3), Section 4.1)**:
  `Papers.arxiv_2508_19409.riemannianGrad`, `Papers.arxiv_2508_19409.riemannianGradAlg`,
  `Papers.arxiv_2508_19409.riemannianGrad_mem_tangentSubmodule`,
  `Papers.arxiv_2508_19409.inner_riemannianGrad_eq_euclideanGrad`,
  `Papers.arxiv_2508_19409.inner_riemannianGrad_eq_fderiv`,
  `Papers.arxiv_2508_19409.riemannianGrad_unique`.
* **SVD differentials and Riemannian Hessian $\mathrm{Hess}\,f(Q)[E]$ (Equations (4.4)–(4.10),
  Algorithm 2, Section 4.2)**: `Papers.arxiv_2508_19409.svdDiffCoeffMatrix`,
  `Papers.arxiv_2508_19409.svdDiffU`, `Papers.arxiv_2508_19409.svdDiffPhiPrime`,
  `Papers.arxiv_2508_19409.svdDiffV`,
  `Papers.arxiv_2508_19409.svdDiffU_orthonormal_tangent`,
  `Papers.arxiv_2508_19409.svdDiffV_orthonormal_tangent`,
  `Papers.arxiv_2508_19409.euclideanGradDiff`, `Papers.arxiv_2508_19409.riemannianGradDiff`,
  `Papers.arxiv_2508_19409.riemannianHess`, `Papers.arxiv_2508_19409.riemannianHessAlg`,
  `Papers.arxiv_2508_19409.riemannianHessAlg_eq_riemannianHess`,
  `Papers.arxiv_2508_19409.riemannianHess_mem_tangentSubmodule`,
  `Papers.arxiv_2508_19409.riemannianHess_symm`.
* **Riemannian Conjugate Gradient (Algorithm 3) and Trust-Region Newton (Algorithm 4)
  (Equations (4.11)–(4.17), Section 4.3)**: `Papers.arxiv_2508_19409.OrthogonalRetraction`,
  `Papers.arxiv_2508_19409.expOrthogonalRetraction`,
  `Papers.arxiv_2508_19409.OrthogonalTransport`,
  `Papers.arxiv_2508_19409.projOrthogonalTransport`,
  `Papers.arxiv_2508_19409.leftInvariantOrthogonalTransport`,
  `Papers.arxiv_2508_19409.RCGState`, `Papers.arxiv_2508_19409.rcgStep`,
  `Papers.arxiv_2508_19409.rcgRun`, `Papers.arxiv_2508_19409.rcgRun_mem_orthogonalGroup`,
  `Papers.arxiv_2508_19409.IsNewtonDirection`, `Papers.arxiv_2508_19409.riemannianQuadModel`,
  `Papers.arxiv_2508_19409.regularizedHessian`,
  `Papers.arxiv_2508_19409.inner_grad_newtonDirection_lt_zero`,
  `Papers.arxiv_2508_19409.isMinOn_riemannianQuadModel_of_newton`,
  `Papers.arxiv_2508_19409.RTRNState`, `Papers.arxiv_2508_19409.rtrnStep`,
  `Papers.arxiv_2508_19409.rtrnRun`, `Papers.arxiv_2508_19409.rtrnRun_mem_orthogonalGroup`.

## Source correspondence

* Section 4, Equations (4.1)–(4.2) (`\label{eq:tangent_space}`, lines 350–358):
  `orthogonalTangentSubmoduleOf`,
  `orthogonalTangentSubmodule`, `orthogonalTangentProjOf`, `orthogonalTangentProj`, and their
  tangent-projection and self-adjointness properties.
* Section 4.1, Equation (4.3) (`\label{eq:riemannian_grad}`,
  lines 361–373): `riemannianGrad`, `riemannianGradAlg`,
  `inner_riemannianGrad_eq_euclideanGrad`, `inner_riemannianGrad_eq_fderiv`,
  `riemannianGrad_unique`.
* Section 4.2, Equations (4.4)–(4.10) & Algorithm 2 (`\label{eq:differential_of_Rgrad}`, lines
  375–442): `svdDiffCoeffMatrix`, `svdDiffU`,
  `svdDiffPhiPrime`, `svdDiffV`, `euclideanGradDiff`, `riemannianGradDiff`, `riemannianHess`,
  `riemannianHessAlg`, `hasFDerivAt_orthogonalTangentProjOf_comp`, `riemannianHess_symm`.
* Section 4.3, Equations (4.11)–(4.17) & Algorithms 3–4 (`\label{alg:rcg}`, lines 464–580):
  `OrthogonalRetraction`, `OrthogonalTransport`,
  `rcgRun`, `IsNewtonDirection`, `riemannianQuadModel`, `regularizedHessian`, `rtrnRun`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_19409

open scoped Matrix Kronecker InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Tangent Space $T_Q O(n)$ and Orthogonal Projector $\mathrm{Proj}_Q$ -/

section TangentSpaceAndProjector

/-- Tangent space $T_Q O(\alpha) = \{Q \Omega : \Omega^\top = -\Omega\}$ of the orthogonal group
at $Q$ (Equation (4.1)). -/
@[expose] def orthogonalTangentSubmoduleOf (α : Type*) [Fintype α] [DecidableEq α]
    (Q : Matrix α α ℝ) : Submodule ℝ (Matrix α α ℝ) where
  carrier := {E | ∃ Ω : Matrix α α ℝ, Ωᵀ = -Ω ∧ E = Q * Ω}
  zero_mem' := ⟨0, by simp [Matrix.transpose_zero], by simp⟩
  add_mem' := by
    rintro _ _ ⟨Ω₁, h₁, rfl⟩ ⟨Ω₂, h₂, rfl⟩
    refine ⟨Ω₁ + Ω₂, ?_, by rw [Matrix.mul_add]⟩
    simp [Matrix.transpose_add, h₁, h₂, add_comm]
  smul_mem' := by
    rintro c _ ⟨Ω, hΩ, rfl⟩
    exact ⟨c • Ω, by simp [Matrix.transpose_smul, hΩ], by rw [Matrix.mul_smul]⟩

/-- Tangent space $T_Q O(n)$ of the $n \times n$ orthogonal group at $Q$ (Equation (4.1)). -/
@[expose] def orthogonalTangentSubmodule (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  orthogonalTangentSubmoduleOf (Fin n) Q

/-- Membership characterization of `orthogonalTangentSubmoduleOf`. -/
theorem mem_orthogonalTangentSubmoduleOf_iff {α : Type*} [Fintype α] [DecidableEq α]
    {Q E : Matrix α α ℝ} :
    E ∈ orthogonalTangentSubmoduleOf α Q ↔ ∃ Ω : Matrix α α ℝ, Ωᵀ = -Ω ∧ E = Q * Ω :=
  Iff.rfl

/-- Skew-symmetry characterization of $T_Q O(\alpha)$ at $Q \in O(\alpha)$:
$E \in T_Q O(\alpha) \iff (Q^\top E)^\top = -Q^\top E$. -/
theorem mem_orthogonalTangentSubmoduleOf_iff_skew {α : Type*} [Fintype α] [DecidableEq α]
    {Q : Matrix α α ℝ} (hQ : Q ∈ Matrix.orthogonalGroup α ℝ) (E : Matrix α α ℝ) :
    E ∈ orthogonalTangentSubmoduleOf α Q ↔ (Qᵀ * E)ᵀ = -(Qᵀ * E) := by
  have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
  refine ⟨?_, fun hskew ↦ ?_⟩
  · rintro ⟨Ω, hΩ, rfl⟩
    have hmul : Qᵀ * (Q * Ω) = Ω := by rw [← Matrix.mul_assoc, hQtQ, Matrix.one_mul]
    rw [hmul, hΩ]
  · refine ⟨Qᵀ * E, hskew, ?_⟩
    rw [← Matrix.mul_assoc, hQQ, Matrix.one_mul]

/-- Linear isomorphism $\Omega \mapsto Q \Omega$ from $\mathrm{Skew}(\alpha)$ onto
$T_Q O(\alpha)$ for $Q \in O(\alpha)$. -/
@[expose] def orthogonalTangentEquivSkewOf {α : Type*} [Fintype α] [DecidableEq α]
    {Q : Matrix α α ℝ} (hQ : Q ∈ Matrix.orthogonalGroup α ℝ) :
    skewSymmetricSubmoduleOf α ≃ₗ[ℝ] orthogonalTangentSubmoduleOf α Q where
  toFun Ω := ⟨Q * Ω.1, ⟨Ω.1, Ω.2, rfl⟩⟩
  invFun E := ⟨Qᵀ * E.1, (mem_orthogonalTangentSubmoduleOf_iff_skew hQ E.1).mp E.2⟩
  left_inv Ω := by
    ext; dsimp
    rw [← Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ, Matrix.one_mul]
  right_inv E := by
    ext; dsimp
    rw [← Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff _ _).mp hQ, Matrix.one_mul]
  map_add' Ω₁ Ω₂ := Subtype.ext (Matrix.mul_add Q Ω₁.1 Ω₂.1)
  map_smul' c Ω := Subtype.ext (Matrix.mul_smul Q c Ω.1)

/-- Linear isomorphism $\Omega \mapsto Q \Omega$ from $\mathrm{Skew}(n)$ onto $T_Q O(n)$. -/
@[expose] def orthogonalTangentEquivSkew {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    skewSymmetricSubmodule n ≃ₗ[ℝ] orthogonalTangentSubmodule n Q :=
  orthogonalTangentEquivSkewOf hQ

/-- Real dimension $\dim_{\mathbb{R}} T_Q O(n) = n(n-1)/2$ for every $Q \in O(n)$. -/
theorem finrank_orthogonalTangentSubmodule {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Module.finrank ℝ (orthogonalTangentSubmodule n Q) = n * (n - 1) / 2 := by
  rw [← (orthogonalTangentEquivSkew hQ).finrank_eq, finrank_skewSymmetric]

/-- Orthogonal projector $\mathrm{Proj}_Q(Z) = \frac{1}{2}(Z - Q Z^\top Q)$ onto $T_Q O(\alpha)$
(Equation (4.2)). -/
@[expose] noncomputable def orthogonalTangentProjOf (α : Type*) [Fintype α]
    (Q Z : Matrix α α ℝ) : Matrix α α ℝ :=
  (1 / 2 : ℝ) • (Z - Q * Zᵀ * Q)

/-- Orthogonal projector $\mathrm{Proj}_Q(Z) = \frac{1}{2}(Z - Q Z^\top Q)$ on
$\mathbb{R}^{n \times n}$ (Equation (4.2)). -/
@[expose] noncomputable def orthogonalTangentProj (n : ℕ)
    (Q Z : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  orthogonalTangentProjOf (Fin n) Q Z

/-- Definitional formula for `orthogonalTangentProjOf` (Equation (4.2)). -/
theorem orthogonalTangentProjOf_def (α : Type*) [Fintype α]
    (Q Z : Matrix α α ℝ) :
    orthogonalTangentProjOf α Q Z = (1 / 2 : ℝ) • (Z - Q * Zᵀ * Q) := rfl

/-- Linearity of `orthogonalTangentProjOf α Q` in its second argument. -/
theorem orthogonalTangentProjOf_add (α : Type*) [Fintype α]
    (Q Z₁ Z₂ : Matrix α α ℝ) :
    orthogonalTangentProjOf α Q (Z₁ + Z₂) =
      orthogonalTangentProjOf α Q Z₁ + orthogonalTangentProjOf α Q Z₂ := by
  simp only [orthogonalTangentProjOf_def, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
  rw [← smul_add]
  congr 1
  abel

/-- Scalar homogeneity of `orthogonalTangentProjOf α Q` in its second argument. -/
theorem orthogonalTangentProjOf_smul (α : Type*) [Fintype α]
    (Q : Matrix α α ℝ) (c : ℝ) (Z : Matrix α α ℝ) :
    orthogonalTangentProjOf α Q (c • Z) = c • orthogonalTangentProjOf α Q Z := by
  simp only [orthogonalTangentProjOf_def, Matrix.transpose_smul, Matrix.mul_smul,
    Matrix.smul_mul, ← smul_sub, smul_smul, mul_comm]

/-- Continuous linear map $Z \mapsto \mathrm{Proj}_Q(Z)$ on $\mathbb{R}^{\alpha \times \alpha}$. -/
@[expose] noncomputable def orthogonalTangentProjCLMOf (α : Type*) [Fintype α]
    (Q : Matrix α α ℝ) : Matrix α α ℝ →L[ℝ] Matrix α α ℝ where
  toFun Z := orthogonalTangentProjOf α Q Z
  map_add' := orthogonalTangentProjOf_add α Q
  map_smul' := orthogonalTangentProjOf_smul α Q
  cont := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [orthogonalTangentProjOf_def, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
    fun_prop

/-- For $Q \in O(\alpha)$ and any $Z$, $\mathrm{Proj}_Q(Z)$ lies in $T_Q O(\alpha)$. -/
theorem orthogonalTangentProjOf_mem {α : Type*} [Fintype α] [DecidableEq α]
    {Q : Matrix α α ℝ} (hQ : Q ∈ Matrix.orthogonalGroup α ℝ) (Z : Matrix α α ℝ) :
    orthogonalTangentProjOf α Q Z ∈ orthogonalTangentSubmoduleOf α Q := by
  have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ
  refine ⟨(1 / 2 : ℝ) • (Qᵀ * Z - Zᵀ * Q), ?_, ?_⟩
  · simp only [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_transpose, ← smul_neg, neg_sub]
  · simp only [orthogonalTangentProjOf_def, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc,
      hQQ, Matrix.one_mul]

/-- $\mathrm{Proj}_Q$ fixes every tangent vector $E \in T_Q O(\alpha)$ when $Q \in O(\alpha)$. -/
theorem orthogonalTangentProjOf_eq_self_of_mem {α : Type*} [Fintype α] [DecidableEq α]
    {Q : Matrix α α ℝ} (hQ : Q ∈ Matrix.orthogonalGroup α ℝ)
    {E : Matrix α α ℝ} (hE : E ∈ orthogonalTangentSubmoduleOf α Q) :
    orthogonalTangentProjOf α Q E = E := by
  rcases hE with ⟨Ω, hΩ, rfl⟩
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
  have hterm : Q * (Q * Ω)ᵀ * Q = -(Q * Ω) := by
    calc
      Q * (Q * Ω)ᵀ * Q = Q * (Ωᵀ * Qᵀ) * Q := by rw [Matrix.transpose_mul]
      _ = Q * Ωᵀ * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
      _ = Q * (-Ω) := by rw [hQtQ, Matrix.mul_one, hΩ]
      _ = -(Q * Ω) := Matrix.mul_neg Q Ω
  rw [orthogonalTangentProjOf_def, hterm, sub_neg_eq_add, ← two_smul ℝ (Q * Ω), smul_smul]
  norm_num

/-- Idempotence $\mathrm{Proj}_Q(\mathrm{Proj}_Q(Z)) = \mathrm{Proj}_Q(Z)$ for $Q \in O(\alpha)$. -/
theorem orthogonalTangentProjOf_idem {α : Type*} [Fintype α] [DecidableEq α]
    {Q : Matrix α α ℝ} (hQ : Q ∈ Matrix.orthogonalGroup α ℝ) (Z : Matrix α α ℝ) :
    orthogonalTangentProjOf α Q (orthogonalTangentProjOf α Q Z) =
      orthogonalTangentProjOf α Q Z :=
  orthogonalTangentProjOf_eq_self_of_mem hQ (orthogonalTangentProjOf_mem hQ Z)

/-- Symmetry (self-adjointness) of $\mathrm{Proj}_Q$ under the Frobenius inner product:
$\langle \mathrm{Proj}_Q(Z_1), Z_2 \rangle = \langle Z_1, \mathrm{Proj}_Q(Z_2) \rangle$. -/
theorem inner_orthogonalTangentProjOf_left {α : Type*} [Fintype α]
    (Q Z₁ Z₂ : Matrix α α ℝ) :
    ⟪orthogonalTangentProjOf α Q Z₁, Z₂⟫_ℝ = ⟪Z₁, orthogonalTangentProjOf α Q Z₂⟫_ℝ := by
  have htr : ((Q * Z₁ᵀ * Q)ᵀ * Z₂).trace = (Z₁ᵀ * (Q * Z₂ᵀ * Q)).trace := by
    calc
      ((Q * Z₁ᵀ * Q)ᵀ * Z₂).trace
          = (Qᵀ * Z₁ * Qᵀ * Z₂).trace := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = ((Qᵀ * Z₁) * (Qᵀ * Z₂)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Qᵀ * Z₂) * (Qᵀ * Z₁)).trace := Matrix.trace_mul_comm _ _
      _ = (Qᵀ * (Z₂ * Qᵀ * Z₁)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Z₂ * Qᵀ * Z₁) * Qᵀ).trace := Matrix.trace_mul_comm Qᵀ _
      _ = (((Z₂ * Qᵀ * Z₁) * Qᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (Q * (Z₁ᵀ * Q * Z₂ᵀ)).trace := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = ((Z₁ᵀ * Q * Z₂ᵀ) * Q).trace := Matrix.trace_mul_comm Q _
      _ = (Z₁ᵀ * (Q * Z₂ᵀ * Q)).trace := by simp only [Matrix.mul_assoc]
  rw [orthogonalTangentProjOf_def, orthogonalTangentProjOf_def,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_smul, Matrix.smul_mul, mul_smul_comm,
    Matrix.trace_smul, Matrix.trace_smul,
    Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, htr]

/-- Orthogonal projection inner-product identity: for $Q \in O(\alpha)$ and
$E \in T_Q O(\alpha)$, $\langle \mathrm{Proj}_Q(Z), E \rangle = \langle Z, E \rangle$. -/
theorem inner_orthogonalTangentProjOf_eq_of_mem {α : Type*} [Fintype α] [DecidableEq α]
    {Q : Matrix α α ℝ} (hQ : Q ∈ Matrix.orthogonalGroup α ℝ)
    {E : Matrix α α ℝ} (hE : E ∈ orthogonalTangentSubmoduleOf α Q) (Z : Matrix α α ℝ) :
    ⟪orthogonalTangentProjOf α Q Z, E⟫_ℝ = ⟪Z, E⟫_ℝ := by
  rw [inner_orthogonalTangentProjOf_left, orthogonalTangentProjOf_eq_self_of_mem hQ hE]

/-- Directional differential of $Q \mapsto \mathrm{Proj}_Q(G(Q))$ in direction $E$
(Equations (4.5)–(4.6)):
$D(\mathrm{Proj}_Q(G(Q)))[E] = \frac{1}{2}(DG(Q)[E] - (E G(Q)^\top Q + Q (DG(Q)[E])^\top Q +
Q G(Q)^\top E))$. -/
@[expose] noncomputable def projDiffOf (α : Type*) [Fintype α]
    (Q G dG E : Matrix α α ℝ) : Matrix α α ℝ :=
  (1 / 2 : ℝ) • (dG - (E * Gᵀ * Q + Q * dGᵀ * Q + Q * Gᵀ * E))

/-- Definitional expansion of `projDiffOf` (Equations (4.5)–(4.6)). -/
theorem projDiffOf_def (α : Type*) [Fintype α]
    (Q G dG E : Matrix α α ℝ) :
    projDiffOf α Q G dG E = (1 / 2 : ℝ) • (dG - (E * Gᵀ * Q + Q * dGᵀ * Q + Q * Gᵀ * E)) := rfl

/-- Continuous linear map $E \mapsto \mathrm{projDiffOf}\,\alpha\,Q\,G\,(dG\,E)\,E$ representing the
Fréchet derivative of $Q' \mapsto \mathrm{Proj}_{Q'}(G(Q'))$ at $Q$. -/
@[expose] noncomputable def projDiffCLMOf (α : Type*) [Fintype α]
    (Q G : Matrix α α ℝ) (dG : Matrix α α ℝ →L[ℝ] Matrix α α ℝ) :
    Matrix α α ℝ →L[ℝ] Matrix α α ℝ where
  toFun E := projDiffOf α Q G (dG E) E
  map_add' E₁ E₂ := by
    simp only [projDiffOf_def, map_add, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    rw [← smul_add]
    congr 1
    abel
  map_smul' c E := by
    simp only [projDiffOf_def, map_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      RingHom.id_apply, ← smul_add, ← smul_sub, smul_smul, mul_comm]
  cont := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hdG : Continuous dG := dG.continuous
    simp only [projDiffOf_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
    fun_prop

/-- **Chain-rule Fréchet derivative of $Q \mapsto \mathrm{Proj}_Q(G(Q))$ (Equations (4.5)–(4.6))**:
if $G$ has Fréchet derivative `dG` at $Q$, then $Q' \mapsto \mathrm{Proj}_{Q'}(G(Q'))$ has
Fréchet derivative $E \mapsto \mathrm{projDiff}(Q, G(Q), dG(E), E)$ at $Q$. -/
theorem hasFDerivAt_orthogonalTangentProjOf_comp {α : Type*} [Fintype α]
    {G : Matrix α α ℝ → Matrix α α ℝ} {dG : Matrix α α ℝ →L[ℝ] Matrix α α ℝ}
    {Q : Matrix α α ℝ} (hG : HasFDerivAt G dG Q) :
    HasFDerivAt (fun Q' ↦ orthogonalTangentProjOf α Q' (G Q')) (projDiffCLMOf α Q (G Q) dG) Q := by
  let entryCLM (a b : α) : Matrix α α ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ M a b
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply b).comp (continuous_apply a) }
  have hQ_entry (a b : α) : HasFDerivAt (fun Q' : Matrix α α ℝ ↦ Q' a b) (entryCLM a b) Q :=
    (entryCLM a b).hasFDerivAt
  have hG_entry (a b : α) :
      HasFDerivAt (fun Q' : Matrix α α ℝ ↦ G Q' a b) ((entryCLM a b).comp dG) Q :=
    (entryCLM a b).hasFDerivAt.comp Q hG
  have hpi : HasFDerivAt
      (fun Q' : Matrix α α ℝ ↦ (fun i : α ↦ fun j : α ↦ orthogonalTangentProjOf α Q' (G Q') i j :
        α → α → ℝ))
      (ContinuousLinearMap.pi fun i : α ↦ ContinuousLinearMap.pi fun j : α ↦
        (1 / 2 : ℝ) • (((entryCLM i j).comp dG) -
          ∑ a : α, ∑ b : α,
            ((G Q b a * Q b j) • entryCLM i a +
              (Q i a * Q b j) • ((entryCLM b a).comp dG) +
              (Q i a * G Q b a) • entryCLM b j))) Q := by
    refine hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ ?_
    have hentry : (fun Q' : Matrix α α ℝ ↦ orthogonalTangentProjOf α Q' (G Q') i j) =
        fun Q' ↦ (1 / 2 : ℝ) * (G Q' i j -
          ∑ a : α, ∑ b : α, Q' i a * G Q' b a * Q' b j) := by
      ext Q'
      simp only [orthogonalTangentProjOf_def, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hentry]
    have hsum : HasFDerivAt
        (fun Q' : Matrix α α ℝ ↦ ∑ a : α, ∑ b : α, Q' i a * G Q' b a * Q' b j)
        (∑ a : α, ∑ b : α,
          ((G Q b a * Q b j) • entryCLM i a +
            (Q i a * Q b j) • ((entryCLM b a).comp dG) +
            (Q i a * G Q b a) • entryCLM b j)) Q := by
      have ha : HasFDerivAt
          (∑ a : α, fun Q' : Matrix α α ℝ ↦ ∑ b : α, Q' i a * G Q' b a * Q' b j)
          (∑ a : α, ∑ b : α,
            ((G Q b a * Q b j) • entryCLM i a +
              (Q i a * Q b j) • ((entryCLM b a).comp dG) +
              (Q i a * G Q b a) • entryCLM b j)) Q := by
        refine HasFDerivAt.sum fun a _ ↦ ?_
        have hb : HasFDerivAt
            (∑ b : α, fun Q' : Matrix α α ℝ ↦ Q' i a * G Q' b a * Q' b j)
            (∑ b : α,
              ((G Q b a * Q b j) • entryCLM i a +
                (Q i a * Q b j) • ((entryCLM b a).comp dG) +
                (Q i a * G Q b a) • entryCLM b j)) Q := by
          refine HasFDerivAt.sum fun b _ ↦ ?_
          have hprod := ((hQ_entry i a).mul (hG_entry b a)).mul (hQ_entry b j)
          refine hprod.congr_fderiv ?_
          ext E
          simp only [Pi.mul_apply, add_apply, smul_apply, smul_eq_mul]
          change (Q i a * G Q b a) * E b j + Q b j * (Q i a * dG E b a + G Q b a * E i a) =
            (G Q b a * Q b j) * E i a + (Q i a * Q b j) * dG E b a + (Q i a * G Q b a) * E b j
          ring
        exact hb.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ by simp only [Finset.sum_apply])
      exact ha.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp only [Finset.sum_apply])
    exact ((hG_entry i j).sub hsum).const_mul (1 / 2 : ℝ)
  refine hpi.congr_fderiv ?_
  ext E i j
  simp only [projDiffCLMOf, projDiffOf_def, ContinuousLinearMap.pi_apply, smul_apply,
    sub_apply, FunLike.coe_sum, Finset.sum_apply, add_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul]
  change 1 / 2 * (dG E i j - ∑ a, ∑ b,
      (G Q b a * Q b j * E i a + Q i a * Q b j * dG E b a + Q i a * G Q b a * E b j)) =
    1 / 2 * (dG E i j - (∑ b, (∑ a, E i a * G Q b a) * Q b j +
      ∑ b, (∑ a, Q i a * dG E b a) * Q b j + ∑ b, (∑ a, Q i a * G Q b a) * E b j))
  refine congrArg (fun x ↦ 1 / 2 * (dG E i j - x)) ?_
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b ↦
    G Q b a * Q b j * E i a + Q i a * Q b j * dG E b a + Q i a * G Q b a * E b j)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

end TangentSpaceAndProjector

/-! ### 2. Riemannian Gradient $\mathrm{grad}\,f(Q)$ (Section 4.1, Equation (4.3)) -/

section RiemannianGradient

/-- **Riemannian gradient** $\mathrm{grad}\,f(Q) = \mathrm{Proj}_Q(\nabla_Q f(Q)) \in T_Q O(lr)$
(Equation (4.3)). -/
@[expose] noncomputable def riemannianGrad {l r b c : ℕ} (φ' : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b)))
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ :=
  orthogonalTangentProjOf (Fin l × Fin r) Q (euclideanGrad φ' X D)

/-- Definitional formula for `riemannianGrad` (Equation (4.3)). -/
theorem riemannianGrad_def {l r b c : ℕ} (φ' : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b)))
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    riemannianGrad φ' X D Q =
      orthogonalTangentProjOf (Fin l × Fin r) Q (euclideanGrad φ' X D) := rfl

/-- Algorithmic evaluation of $\mathrm{grad}\,f(Q) = \mathrm{Proj}_Q(\nabla_Q f(Q))$ using
`euclideanGradAlg` (Algorithm 1 followed by Equation (4.3)). -/
@[expose] noncomputable def riemannianGradAlg {l r b c : ℕ} (φ' : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ :=
  orthogonalTangentProjOf (Fin l × Fin r) Q (euclideanGradAlg φ' X Q)

/-- `riemannianGradAlg` agrees with `riemannianGrad` at `Matrix.canonicalThinSVD` of
$\mathbf{A}(QX)$. -/
theorem riemannianGradAlg_eq_riemannianGrad {l r b c : ℕ} (φ' : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    riemannianGradAlg φ' X Q =
      riemannianGrad φ' X
        (Matrix.canonicalThinSVD
          (Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (Q * X)))) Q :=
  rfl

/-- For every $Q \in O(lr)$, `riemannianGrad φ' X D Q` lies in the tangent space $T_Q O(lr)$. -/
theorem riemannianGrad_mem_tangentSubmodule {l r b c : ℕ} (φ' : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b)))
    {Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ) :
    riemannianGrad φ' X D Q ∈ orthogonalTangentSubmoduleOf (Fin l × Fin r) Q :=
  orthogonalTangentProjOf_mem hQ _

/-- For $Q \in O(lr)$ and every tangent vector $E \in T_Q O(lr)$,
$\langle \mathrm{grad}\,f(Q), E \rangle = \langle \nabla_Q f(Q), E \rangle$. -/
theorem inner_riemannianGrad_eq_euclideanGrad {l r b c : ℕ} (φ' : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b)))
    {Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ)
    {E : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hE : E ∈ orthogonalTangentSubmoduleOf (Fin l × Fin r) Q) :
    ⟪riemannianGrad φ' X D Q, E⟫_ℝ = ⟪euclideanGrad φ' X D, E⟫_ℝ :=
  inner_orthogonalTangentProjOf_eq_of_mem hQ hE _

/-- **Directional derivative identity for the Riemannian gradient** (Section 4.1):
for $Q \in O(lr)$ and $E \in T_Q O(lr)$, $Df(Q)[E] = \langle \mathrm{grad}\,f(Q), E \rangle$. -/
theorem inner_riemannianGrad_eq_fderiv {l r b c : ℕ} {φ φ' : ℝ → ℝ}
    {X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ}
    {Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ)
    {D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b))}
    (hD : D.IsOrderedThinSVD
      (Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (Q * X))))
    (hstrict : StrictAnti D.s) (hpos : ∀ i, 0 < D.s i)
    (hφ : ∀ i, HasDerivAt φ (φ' (D.s i)) (D.s i))
    {E : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hE : E ∈ orthogonalTangentSubmoduleOf (Fin l × Fin r) Q) :
    fderiv ℝ (spectralDisentangleCost φ X) Q E = ⟪riemannianGrad φ' X D Q, E⟫_ℝ := by
  rw [hasFDerivAt_spectralDisentangleCost_apply hD hstrict hpos hφ E,
    inner_riemannianGrad_eq_euclideanGrad φ' X D hQ hE]

/-- **Riemannian Riesz uniqueness**: $\mathrm{grad}\,f(Q)$ is the unique tangent vector
$G \in T_Q O(lr)$ satisfying $\langle G, E \rangle = \langle \nabla_Q f(Q), E \rangle$ for all
$E \in T_Q O(lr)$. -/
theorem riemannianGrad_unique {l r b c : ℕ} (φ' : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b)))
    {Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ)
    {G : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hG_mem : G ∈ orthogonalTangentSubmoduleOf (Fin l × Fin r) Q)
    (hG_inner : ∀ E ∈ orthogonalTangentSubmoduleOf (Fin l × Fin r) Q,
      ⟪G, E⟫_ℝ = ⟪euclideanGrad φ' X D, E⟫_ℝ) :
    G = riemannianGrad φ' X D Q := by
  have hdiff_mem : G - riemannianGrad φ' X D Q ∈ orthogonalTangentSubmoduleOf (Fin l × Fin r) Q :=
    Submodule.sub_mem _ hG_mem (riemannianGrad_mem_tangentSubmodule φ' X D hQ)
  have hsub : ⟪G - riemannianGrad φ' X D Q, G - riemannianGrad φ' X D Q⟫_ℝ = 0 := by
    rw [inner_sub_left, hG_inner _ hdiff_mem,
      inner_riemannianGrad_eq_euclideanGrad φ' X D hQ hdiff_mem, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hsub)

end RiemannianGradient

/-! ### 3. SVD Differentials and Riemannian Hessian $\mathrm{Hess}\,f(Q)[E]$ (Section 4.2) -/

section RiemannianHessian

/-- Entrywise Hadamard product $(A \odot B)_{ij} = A_{ij} B_{ij}$. -/
@[expose] def hadamardProd {m n : Type*} (A B : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ A i j * B i j

@[simp, grind =] theorem hadamardProd_apply {m n : Type*} (A B : Matrix m n ℝ) (i : m) (j : n) :
    hadamardProd A B i j = A i j * B i j := rfl

private lemma hadamardProd_transpose_skew_of_skew_symm {r : ℕ}
    {F S : Matrix (Fin r) (Fin r) ℝ} (hF : Fᵀ = -F) (hS : Sᵀ = S) :
    (hadamardProd F S)ᵀ = -hadamardProd F S := by
  ext i j
  have hFji : F j i = -F i j := by
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hF i) j
  have hSji : S j i = S i j := by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun hS i) j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, hadamardProd_apply, hFji, hSji]
  ring

/-- Cauchy-like singular-value difference matrix $F_{ij} = 1 / (\sigma_j^2 - \sigma_i^2)$ for
$i \ne j$ and $F_{ii} = 0$ (Equation (4.9)). -/
@[expose] noncomputable def svdDiffCoeffMatrix {r : ℕ} (s : Fin r → ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ if i ≠ j then 1 / (s j ^ 2 - s i ^ 2) else 0

/-- Definitional formula for `svdDiffCoeffMatrix` (Equation (4.9)). -/
theorem svdDiffCoeffMatrix_def {r : ℕ} (s : Fin r → ℝ) :
    svdDiffCoeffMatrix s = Matrix.of fun i j ↦ if i ≠ j then 1 / (s j ^ 2 - s i ^ 2) else 0 :=
  rfl

/-- `svdDiffCoeffMatrix s` is skew-symmetric ($F^\top = -F$). -/
theorem svdDiffCoeffMatrix_transpose {r : ℕ} (s : Fin r → ℝ) :
    (svdDiffCoeffMatrix s)ᵀ = -svdDiffCoeffMatrix s := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, svdDiffCoeffMatrix_def, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ne_eq, not_false_eq_true, ↓reduceIte]
    have hsub : s i ^ 2 - s j ^ 2 = -(s j ^ 2 - s i ^ 2) := by ring
    rw [hsub, div_neg]

/-- Directional differential $DU[E]$ of the left singular vectors along $E$
(Equation (4.8), line 401). -/
@[expose] noncomputable def svdDiffU {l r b c : ℕ}
    (D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b)))
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (E : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    Matrix (Fin (l * c)) (Fin (min (l * c) (r * b))) ℝ :=
  let W := Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (E * X))
  let sigmaMat := Matrix.diagonal D.s
  let sigmaInv := Matrix.diagonal fun i ↦ (D.s i)⁻¹
  let F := svdDiffCoeffMatrix D.s
  D.U * hadamardProd F (D.Uᵀ * W * D.V * sigmaMat + sigmaMat * D.Vᵀ * Wᵀ * D.U) +
    (1 - D.U * D.Uᵀ) * W * D.V * sigmaInv

/-- Definitional expansion of `svdDiffU`. -/
theorem svdDiffU_def {l r b c : ℕ}
    (D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b)))
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (E : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    svdDiffU D X E =
      let W := Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (E * X))
      let sigmaMat := Matrix.diagonal D.s
      let sigmaInv := Matrix.diagonal fun i ↦ (D.s i)⁻¹
      let F := svdDiffCoeffMatrix D.s
      D.U * hadamardProd F (D.Uᵀ * W * D.V * sigmaMat + sigmaMat * D.Vᵀ * Wᵀ * D.U) +
        (1 - D.U * D.Uᵀ) * W * D.V * sigmaInv := rfl

/-- Directional differential
$D\phi'(\Sigma)[E] = \phi''(\Sigma) \mathrm{diag}(U^\top \mathbf{A}(EX) V)$ along $E$
(Equation (4.8), line 402). -/
@[expose] noncomputable def svdDiffPhiPrime {l r b c : ℕ} (φ'' : ℝ → ℝ)
    (D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b)))
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (E : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    Matrix (Fin (min (l * c) (r * b))) (Fin (min (l * c) (r * b))) ℝ :=
  let W := Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (E * X))
  Matrix.diagonal (fun i ↦ φ'' (D.s i)) * Matrix.diagonal (fun i ↦ (D.Uᵀ * W * D.V) i i)

/-- Diagonal entry expansion of `svdDiffPhiPrime`. -/
theorem svdDiffPhiPrime_eq_diagonal {l r b c : ℕ} (φ'' : ℝ → ℝ)
    (D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b)))
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (E : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    svdDiffPhiPrime φ'' D X E =
      Matrix.diagonal fun i ↦
        φ'' (D.s i) *
          (D.Uᵀ * Matrix.reindex finProdFinEquiv finProdFinEquiv
            (disentangleMap l r b c (E * X)) * D.V) i i := by
  simp only [svdDiffPhiPrime, Matrix.diagonal_mul_diagonal]

/-- Directional differential $DV[E]$ of the right singular vectors along $E$
(Equation (4.8), line 403). -/
@[expose] noncomputable def svdDiffV {l r b c : ℕ}
    (D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b)))
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (E : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    Matrix (Fin (r * b)) (Fin (min (l * c) (r * b))) ℝ :=
  let W := Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (E * X))
  let sigmaMat := Matrix.diagonal D.s
  let sigmaInv := Matrix.diagonal fun i ↦ (D.s i)⁻¹
  let F := svdDiffCoeffMatrix D.s
  D.V * hadamardProd F (sigmaMat * D.Uᵀ * W * D.V + D.Vᵀ * Wᵀ * D.U * sigmaMat) +
    (1 - D.V * D.Vᵀ) * Wᵀ * D.U * sigmaInv

/-- Definitional expansion of `svdDiffV`. -/
theorem svdDiffV_def {l r b c : ℕ}
    (D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b)))
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (E : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    svdDiffV D X E =
      let W := Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (E * X))
      let sigmaMat := Matrix.diagonal D.s
      let sigmaInv := Matrix.diagonal fun i ↦ (D.s i)⁻¹
      let F := svdDiffCoeffMatrix D.s
      D.V * hadamardProd F (sigmaMat * D.Uᵀ * W * D.V + D.Vᵀ * Wᵀ * D.U * sigmaMat) +
        (1 - D.V * D.Vᵀ) * Wᵀ * D.U * sigmaInv := rfl

/-- Infinitesimal left-orthonormality $U^\top DU[E] + DU[E]^\top U = 0$ whenever $U^\top U = I$. -/
theorem svdDiffU_orthonormal_tangent {l r b c : ℕ}
    {D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b))}
    (hU : D.Uᵀ * D.U = 1)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (E : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    D.Uᵀ * svdDiffU D X E + (svdDiffU D X E)ᵀ * D.U = 0 := by
  obtain ⟨W, hW⟩ : ∃ M, M =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (E * X)) := ⟨_, rfl⟩
  let sigmaMat := Matrix.diagonal D.s
  let S := D.Uᵀ * W * D.V * sigmaMat + sigmaMat * D.Vᵀ * Wᵀ * D.U
  let H := hadamardProd (svdDiffCoeffMatrix D.s) S
  have hS : Sᵀ = S := by
    dsimp only [S]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      show sigmaMatᵀ = sigmaMat from Matrix.diagonal_transpose D.s, Matrix.mul_assoc]
    rw [add_comm]
  have hH : Hᵀ = -H :=
    hadamardProd_transpose_skew_of_skew_symm (svdDiffCoeffMatrix_transpose D.s) hS
  have horth : D.Uᵀ * (1 - D.U * D.Uᵀ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hU, Matrix.one_mul, sub_self]
  have hUt_dU : D.Uᵀ * svdDiffU D X E = H := by
    have hdef : svdDiffU D X E =
        D.U * H + (1 - D.U * D.Uᵀ) * W * D.V * Matrix.diagonal fun i ↦ (D.s i)⁻¹ := by
      rw [svdDiffU_def, ← hW]
    rw [hdef, Matrix.mul_add, ← Matrix.mul_assoc D.Uᵀ, hU, Matrix.one_mul,
      ← Matrix.mul_assoc D.Uᵀ, ← Matrix.mul_assoc D.Uᵀ, ← Matrix.mul_assoc D.Uᵀ, horth,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, add_zero]
  have hdUt_U : (svdDiffU D X E)ᵀ * D.U = -H := by
    calc
      (svdDiffU D X E)ᵀ * D.U = (D.Uᵀ * svdDiffU D X E)ᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = Hᵀ := by rw [hUt_dU]
      _ = -H := hH
  rw [hUt_dU, hdUt_U, add_neg_cancel]

/-- Infinitesimal right-orthonormality $V^\top DV[E] + DV[E]^\top V = 0$ whenever $V^\top V = I$. -/
theorem svdDiffV_orthonormal_tangent {l r b c : ℕ}
    {D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b))}
    (hV : D.Vᵀ * D.V = 1)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (E : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    D.Vᵀ * svdDiffV D X E + (svdDiffV D X E)ᵀ * D.V = 0 := by
  obtain ⟨W, hW⟩ : ∃ M, M =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (E * X)) := ⟨_, rfl⟩
  let sigmaMat := Matrix.diagonal D.s
  let S := sigmaMat * D.Uᵀ * W * D.V + D.Vᵀ * Wᵀ * D.U * sigmaMat
  let H := hadamardProd (svdDiffCoeffMatrix D.s) S
  have hS : Sᵀ = S := by
    dsimp only [S]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      show sigmaMatᵀ = sigmaMat from Matrix.diagonal_transpose D.s, Matrix.mul_assoc]
    rw [add_comm]
  have hH : Hᵀ = -H :=
    hadamardProd_transpose_skew_of_skew_symm (svdDiffCoeffMatrix_transpose D.s) hS
  have horth : D.Vᵀ * (1 - D.V * D.Vᵀ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hV, Matrix.one_mul, sub_self]
  have hVt_dV : D.Vᵀ * svdDiffV D X E = H := by
    have hdef : svdDiffV D X E =
        D.V * H + (1 - D.V * D.Vᵀ) * Wᵀ * D.U * Matrix.diagonal fun i ↦ (D.s i)⁻¹ := by
      rw [svdDiffV_def, ← hW]
    rw [hdef, Matrix.mul_add, ← Matrix.mul_assoc D.Vᵀ, hV, Matrix.one_mul,
      ← Matrix.mul_assoc D.Vᵀ, ← Matrix.mul_assoc D.Vᵀ, ← Matrix.mul_assoc D.Vᵀ, horth,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, add_zero]
  have hdVt_V : (svdDiffV D X E)ᵀ * D.V = -H := by
    calc
      (svdDiffV D X E)ᵀ * D.V = (D.Vᵀ * svdDiffV D X E)ᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = Hᵀ := by rw [hVt_dV]
      _ = -H := hH
  rw [hVt_dV, hdVt_V, add_neg_cancel]

/-- Directional differential $D\nabla_Q f(Q)[E]$ of the Euclidean gradient in direction $E$
(Equation (4.7)). -/
@[expose] noncomputable def euclideanGradDiff {l r b c : ℕ} (φ' φ'' : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b)))
    (E : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ :=
  let Φ' := Matrix.diagonal fun i ↦ φ' (D.s i)
  (disentangleMap l r b c).symm
    (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
      (svdDiffU D X E * Φ' * D.Vᵀ + D.U * svdDiffPhiPrime φ'' D X E * D.Vᵀ +
        D.U * Φ' * (svdDiffV D X E)ᵀ)) * Xᵀ

/-- Directional differential $D\,\mathrm{grad}\,f(Q)[E]$ of the Riemannian gradient in direction $E$
(Equations (4.5)–(4.6)). -/
@[expose] noncomputable def riemannianGradDiff {l r b c : ℕ} (φ' φ'' : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b)))
    (Q E : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ :=
  projDiffOf (Fin l × Fin r) Q (euclideanGrad φ' X D) (euclideanGradDiff φ' φ'' X D E) E

/-- **Riemannian Hessian-vector product** $\mathrm{Hess}\,f(Q)[E] =
\mathrm{Proj}_Q(D\,\mathrm{grad}\,f(Q)[E])$ (Equation (4.10)). -/
@[expose] noncomputable def riemannianHess {l r b c : ℕ} (φ' φ'' : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b)))
    (Q E : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ :=
  orthogonalTangentProjOf (Fin l × Fin r) Q (riemannianGradDiff φ' φ'' X D Q E)

/-- Definitional formula for `riemannianHess` (Equation (4.10)). -/
theorem riemannianHess_def {l r b c : ℕ} (φ' φ'' : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b)))
    (Q E : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    riemannianHess φ' φ'' X D Q E =
      orthogonalTangentProjOf (Fin l × Fin r) Q (riemannianGradDiff φ' φ'' X D Q E) := rfl

/-- **Algorithm 2 (`\label{alg:Riemannian_hess}` in `arXiv:2508.19409v1`, lines 422–442)**:
nine-step evaluation of $\mathrm{Hess}\,f(Q)[E]$ via `Matrix.canonicalThinSVD`
of $\mathbf{A}(QX)$. -/
@[expose] noncomputable def riemannianHessAlg {l r b c : ℕ} (φ' φ'' : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q E : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ :=
  let Y := Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (Q * X))
  let D := Matrix.canonicalThinSVD Y
  let gradEuc := euclideanGrad φ' X D
  let _gradRiem := orthogonalTangentProjOf (Fin l × Fin r) Q gradEuc
  let dGradEuc := euclideanGradDiff φ' φ'' X D E
  let dGradRiem := projDiffOf (Fin l × Fin r) Q gradEuc dGradEuc E
  orthogonalTangentProjOf (Fin l × Fin r) Q dGradRiem

/-- Algorithm 2 agrees identically with `riemannianHess` at `Matrix.canonicalThinSVD`. -/
theorem riemannianHessAlg_eq_riemannianHess {l r b c : ℕ} (φ' φ'' : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q E : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    riemannianHessAlg φ' φ'' X Q E = riemannianHess φ' φ'' X (Matrix.canonicalThinSVD
      (Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (Q * X)))) Q E := rfl

/-- For every $Q \in O(lr)$ and direction $E$, `riemannianHess φ' φ'' X D Q E ∈ T_Q O(lr)`. -/
theorem riemannianHess_mem_tangentSubmodule {l r b c : ℕ} (φ' φ'' : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b)))
    {Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ)
    (E : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    riemannianHess φ' φ'' X D Q E ∈ orthogonalTangentSubmoduleOf (Fin l × Fin r) Q :=
  orthogonalTangentProjOf_mem hQ _

private lemma inner_euclideanGradDiff_eq_trace {l r b c : ℕ} (φ' φ'' : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b)))
    (E₁ E₂ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    ⟪euclideanGradDiff φ' φ'' X D E₁, E₂⟫_ℝ =
      let Φ' := Matrix.diagonal fun i ↦ φ' (D.s i)
      let M₁ := svdDiffU D X E₁ * Φ' * D.Vᵀ + D.U * svdDiffPhiPrime φ'' D X E₁ * D.Vᵀ +
        D.U * Φ' * (svdDiffV D X E₁)ᵀ
      let W₂ := Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (E₂ * X))
      (M₁ᵀ * W₂).trace := by
  dsimp only
  let Φ' := Matrix.diagonal fun i ↦ φ' (D.s i)
  let M₁ := svdDiffU D X E₁ * Φ' * D.Vᵀ + D.U * svdDiffPhiPrime φ'' D X E₁ * D.Vᵀ +
    D.U * Φ' * (svdDiffV D X E₁)ᵀ
  let M₁' := Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm M₁
  let W₂ := Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (E₂ * X))
  have h1 : ⟪(disentangleMap l r b c).symm M₁' * Xᵀ, E₂⟫_ℝ =
      (((disentangleMap l r b c).symm M₁')ᵀ * (E₂ * X)).trace := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    calc
      (((disentangleMap l r b c).symm M₁' * Xᵀ)ᵀ * E₂).trace
          = ((X * ((disentangleMap l r b c).symm M₁')ᵀ) * E₂).trace := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (X * (((disentangleMap l r b c).symm M₁')ᵀ * E₂)).trace :=
              congrArg Matrix.trace (Matrix.mul_assoc _ _ _)
      _ = ((((disentangleMap l r b c).symm M₁')ᵀ * E₂) * X).trace := Matrix.trace_mul_comm X _
      _ = (((disentangleMap l r b c).symm M₁')ᵀ * (E₂ * X)).trace :=
              congrArg Matrix.trace (Matrix.mul_assoc _ _ _)
  have h2 : (((disentangleMap l r b c).symm M₁')ᵀ * (E₂ * X)).trace =
      (M₁'ᵀ * disentangleMap l r b c (E₂ * X)).trace :=
    (trace_transpose_mul_disentangleMap M₁' (E₂ * X)).symm
  have h3 : (M₁'ᵀ * disentangleMap l r b c (E₂ * X)).trace = (M₁ᵀ * W₂).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      M₁', W₂, Matrix.reindex_apply, Matrix.submatrix_apply]
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun j ↦ ?_
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun i ↦ ?_
    simp
  rw [euclideanGradDiff, h1, h2, h3]

private lemma inner_euclideanGradDiff_symm {l r b c : ℕ} (φ' φ'' : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b)))
    (E₁ E₂ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    ⟪euclideanGradDiff φ' φ'' X D E₁, E₂⟫_ℝ = ⟪euclideanGradDiff φ' φ'' X D E₂, E₁⟫_ℝ := by
  let Φ' := Matrix.diagonal fun i ↦ φ' (D.s i)
  let sigmaMat := Matrix.diagonal D.s
  let sigmaInv := Matrix.diagonal fun i ↦ (D.s i)⁻¹
  let F := svdDiffCoeffMatrix D.s
  let W (E : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :=
    Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (E * X))
  let W₁ := W E₁
  let W₂ := W E₂
  let A := D.Uᵀ * W₁ * D.V
  let B := D.Uᵀ * W₂ * D.V
  have hform (E₁' E₂' : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
      ⟪euclideanGradDiff φ' φ'' X D E₁', E₂'⟫_ℝ =
        let A' := D.Uᵀ * W E₁' * D.V
        let B' := D.Uᵀ * W E₂' * D.V
        let c₁ := fun i j : Fin (min (l * c) (r * b)) ↦
          F i j * (φ' (D.s j) * D.s j - φ' (D.s i) * D.s i)
        let c₂ := fun i j : Fin (min (l * c) (r * b)) ↦
          F i j * (φ' (D.s j) * D.s i - φ' (D.s i) * D.s j)
        (∑ i, ∑ j, c₁ i j * A' i j * B' i j) +
          (∑ i, ∑ j, c₂ i j * A' j i * B' i j) +
          (∑ i, φ'' (D.s i) * A' i i * B' i i) +
          ((1 - D.U * D.Uᵀ) * W E₁' * D.V * (sigmaInv * Φ') * D.Vᵀ * (W E₂')ᵀ).trace +
          (D.U * (Φ' * sigmaInv) * D.Uᵀ * W E₁' * (1 - D.V * D.Vᵀ) * (W E₂')ᵀ).trace := by
    rw [inner_euclideanGradDiff_eq_trace]
    dsimp only
    obtain ⟨W₁', hW₁'⟩ : ∃ M, M = W E₁' := ⟨_, rfl⟩
    obtain ⟨W₂', hW₂'⟩ : ∃ M, M = W E₂' := ⟨_, rfl⟩
    let A' := D.Uᵀ * W₁' * D.V
    let B' := D.Uᵀ * W₂' * D.V
    let HU := hadamardProd F (A' * sigmaMat + sigmaMat * A'ᵀ)
    let HV := hadamardProd F (sigmaMat * A' + A'ᵀ * sigmaMat)
    have hHU_eq :
        hadamardProd F (D.Uᵀ * W₁' * D.V * sigmaMat + sigmaMat * D.Vᵀ * W₁'ᵀ * D.U) = HU := by
      dsimp only [HU, A']
      congr 1
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hHV_eq :
        hadamardProd F (sigmaMat * D.Uᵀ * W₁' * D.V + D.Vᵀ * W₁'ᵀ * D.U * sigmaMat) = HV := by
      dsimp only [HV, A']
      congr 1
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have ht_mid : ((D.U * svdDiffPhiPrime φ'' D X E₁' * D.Vᵀ)ᵀ * W₂').trace =
        ∑ i, φ'' (D.s i) * A' i i * B' i i := by
      rw [svdDiffPhiPrime_eq_diagonal]
      have hW₁_expr : Matrix.reindex finProdFinEquiv finProdFinEquiv
          (disentangleMap l r b c (E₁' * X)) = W₁' := hW₁'.symm
      have hA'_eq : (D.Uᵀ * Matrix.reindex finProdFinEquiv finProdFinEquiv
          (disentangleMap l r b c (E₁' * X)) * D.V) = A' := by
        rw [hW₁_expr]
      rw [hA'_eq]
      let Dφ'' := Matrix.diagonal fun i ↦ φ'' (D.s i) * A' i i
      have hDφ'' : Dφ''ᵀ = Dφ'' := Matrix.diagonal_transpose _
      have hcyc : ((D.U * Dφ'' * D.Vᵀ)ᵀ * W₂').trace = (Dφ'' * B').trace := by
        calc
          ((D.U * Dφ'' * D.Vᵀ)ᵀ * W₂').trace
              = (D.V * (Dφ'' * (D.Uᵀ * W₂'))).trace := by
                  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hDφ'',
                    Matrix.mul_assoc]
          _ = ((Dφ'' * (D.Uᵀ * W₂')) * D.V).trace := Matrix.trace_mul_comm D.V _
          _ = (Dφ'' * B').trace := by dsimp only [B']; simp only [Matrix.mul_assoc]
      rw [hcyc, Matrix.trace]
      simp only [Matrix.diag_apply, Dφ'', Matrix.diagonal_mul, mul_assoc]
    have ht_U2 :
        (((1 - D.U * D.Uᵀ) * W₁' * D.V * sigmaInv * Φ' * D.Vᵀ)ᵀ * W₂').trace =
          ((1 - D.U * D.Uᵀ) * W₁' * D.V * (sigmaInv * Φ') * D.Vᵀ * W₂'ᵀ).trace := by
      rw [← Matrix.trace_transpose]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm W₂'ᵀ _]
      simp only [Matrix.mul_assoc]
    have ht_V2 :
        ((D.U * Φ' * ((1 - D.V * D.Vᵀ) * W₁'ᵀ * D.U * sigmaInv)ᵀ)ᵀ * W₂').trace =
          (D.U * (Φ' * sigmaInv) * D.Uᵀ * W₁' * (1 - D.V * D.Vᵀ) * W₂'ᵀ).trace := by
      have hΦt : Φ'ᵀ = Φ' := Matrix.diagonal_transpose _
      have hst : sigmaInvᵀ = sigmaInv := Matrix.diagonal_transpose _
      rw [← Matrix.trace_transpose]
      simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_transpose, hΦt, hst, Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm W₂'ᵀ _]
      simp only [Matrix.mul_assoc]
    have ht_had :
        ((D.U * HU * Φ' * D.Vᵀ)ᵀ * W₂').trace +
          ((D.U * Φ' * (D.V * HV)ᵀ)ᵀ * W₂').trace =
          (∑ i, ∑ j, (F i j * (φ' (D.s j) * D.s j - φ' (D.s i) * D.s i)) * A' i j * B' i j) +
            (∑ i, ∑ j, (F i j * (φ' (D.s j) * D.s i - φ' (D.s i) * D.s j)) * A' j i * B' i j) := by
      have hΦt : Φ'ᵀ = Φ' := Matrix.diagonal_transpose _
      have h1 : ((D.U * HU * Φ' * D.Vᵀ)ᵀ * W₂').trace = (Φ' * HUᵀ * B').trace := by
        calc
          ((D.U * HU * Φ' * D.Vᵀ)ᵀ * W₂').trace
              = (D.V * (Φ' * HUᵀ * (D.Uᵀ * W₂'))).trace := by
                  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hΦt,
                    Matrix.mul_assoc]
          _ = ((Φ' * HUᵀ * (D.Uᵀ * W₂')) * D.V).trace := Matrix.trace_mul_comm D.V _
          _ = (Φ' * HUᵀ * B').trace := by dsimp only [B']; simp only [Matrix.mul_assoc]
      have h2 : ((D.U * Φ' * (D.V * HV)ᵀ)ᵀ * W₂').trace = (HV * Φ' * B').trace := by
        calc
          ((D.U * Φ' * (D.V * HV)ᵀ)ᵀ * W₂').trace
              = (D.V * (HV * Φ' * (D.Uᵀ * W₂'))).trace := by
                  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hΦt,
                    Matrix.mul_assoc]
          _ = ((HV * Φ' * (D.Uᵀ * W₂')) * D.V).trace := Matrix.trace_mul_comm D.V _
          _ = (HV * Φ' * B').trace := by dsimp only [B']; simp only [Matrix.mul_assoc]
      have h1_sum : (Φ' * HUᵀ * B').trace = ∑ i, ∑ j, φ' (D.s j) * HU i j * B' i j := by
        rw [Matrix.trace]; dsimp only [Φ']
        simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [Finset.sum_comm]
      have h2_sum : (HV * Φ' * B').trace = ∑ i, ∑ j, HV j i * φ' (D.s i) * B' i j := by
        rw [Matrix.trace]; dsimp only [Φ']
        simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [Finset.sum_comm]
      rw [h1, h2, h1_sum, h2_sum, ← Finset.sum_add_distrib
          (f := fun i ↦ ∑ j, (F i j * (φ' (D.s j) * D.s j - φ' (D.s i) * D.s i)) * A' i j * B' i j),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib
          (f := fun j ↦ (F i j * (φ' (D.s j) * D.s j - φ' (D.s i) * D.s i)) * A' i j * B' i j),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hFji : F j i = -F i j := by
        simpa only [Matrix.transpose_apply, Matrix.neg_apply] using
          congrFun (congrFun (svdDiffCoeffMatrix_transpose D.s) i) j
      simp only [HU, HV, hadamardProd_apply, Matrix.add_apply, Matrix.mul_diagonal,
        Matrix.diagonal_mul, Matrix.transpose_apply, sigmaMat, hFji]
      ring
    have hW₁_expr : Matrix.reindex finProdFinEquiv finProdFinEquiv
        (disentangleMap l r b c (E₁' * X)) = W₁' := hW₁'.symm
    have hW₂_expr : Matrix.reindex finProdFinEquiv finProdFinEquiv
        (disentangleMap l r b c (E₂' * X)) = W₂' := hW₂'.symm
    have hUdef : svdDiffU D X E₁' = D.U * HU + (1 - D.U * D.Uᵀ) * W₁' * D.V * sigmaInv := by
      rw [svdDiffU_def]; dsimp only; rw [hW₁_expr, hHU_eq]
    have hVdef : svdDiffV D X E₁' = D.V * HV + (1 - D.V * D.Vᵀ) * W₁'ᵀ * D.U * sigmaInv := by
      rw [svdDiffV_def]; dsimp only; rw [hW₁_expr, hHV_eq]
    dsimp only [Φ', A', B'] at ht_had
    rw [hUdef, hVdef, ← hW₁', ← hW₂', hW₂_expr]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add, Matrix.trace_add]
    rw [ht_mid, ht_U2, ht_V2, ← ht_had]
    ring
  rw [hform E₁ E₂, hform E₂ E₁]
  dsimp only [W₁, W₂, A, B]
  let c₁ := fun i j : Fin (min (l * c) (r * b)) ↦ F i j * (φ' (D.s j) * D.s j - φ' (D.s i) * D.s i)
  let c₂ := fun i j : Fin (min (l * c) (r * b)) ↦ F i j * (φ' (D.s j) * D.s i - φ' (D.s i) * D.s j)
  have hc₁_symm : ∀ i j, c₁ j i = c₁ i j := fun i j ↦ by
    have hFji : F j i = -F i j := by
      simpa only [Matrix.transpose_apply, Matrix.neg_apply] using
        congrFun (congrFun (svdDiffCoeffMatrix_transpose D.s) i) j
    dsimp only [c₁]; rw [hFji]; ring
  have hc₂_symm : ∀ i j, c₂ j i = c₂ i j := fun i j ↦ by
    have hFji : F j i = -F i j := by
      simpa only [Matrix.transpose_apply, Matrix.neg_apply] using
        congrFun (congrFun (svdDiffCoeffMatrix_transpose D.s) i) j
    dsimp only [c₂]; rw [hFji]; ring
  have hs1 : ∑ i, ∑ j, c₁ i j * A i j * B i j = ∑ i, ∑ j, c₁ i j * B i j * A i j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hs2 : ∑ i, ∑ j, c₂ i j * A j i * B i j = ∑ i, ∑ j, c₂ i j * B j i * A i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hc₂_symm]; ring
  have hs3 : ∑ i, φ'' (D.s i) * A i i * B i i = ∑ i, φ'' (D.s i) * B i i * A i i :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  have hdiag_comm : sigmaInv * Φ' = Φ' * sigmaInv := by
    dsimp only [sigmaInv, Φ']
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact mul_comm _ _
  have hΦt : Φ'ᵀ = Φ' := Matrix.diagonal_transpose _
  have hSinvt : sigmaInvᵀ = sigmaInv := Matrix.diagonal_transpose _
  have hs4 :
      ((1 - D.U * D.Uᵀ) * W₁ * D.V * (sigmaInv * Φ') * D.Vᵀ * W₂ᵀ).trace =
        ((1 - D.U * D.Uᵀ) * W₂ * D.V * (sigmaInv * Φ') * D.Vᵀ * W₁ᵀ).trace := by
    have hP : (1 - D.U * D.Uᵀ)ᵀ = 1 - D.U * D.Uᵀ := by
      simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    calc
      ((1 - D.U * D.Uᵀ) * W₁ * D.V * (sigmaInv * Φ') * D.Vᵀ * W₂ᵀ).trace
          = ((((1 - D.U * D.Uᵀ) * W₁ * D.V * (sigmaInv * Φ') * D.Vᵀ * W₂ᵀ)ᵀ)).trace :=
              (Matrix.trace_transpose _).symm
      _ = (W₂ * D.V * (sigmaInv * Φ') * D.Vᵀ * W₁ᵀ * (1 - D.U * D.Uᵀ)).trace := by
              simp only [Matrix.transpose_mul, hP, hΦt, hSinvt, Matrix.transpose_transpose,
                Matrix.mul_assoc]
              rw [← Matrix.mul_assoc Φ' sigmaInv, ← hdiag_comm]; simp only [Matrix.mul_assoc]
      _ = ((1 - D.U * D.Uᵀ) * (W₂ * D.V * (sigmaInv * Φ') * D.Vᵀ * W₁ᵀ)).trace :=
              Matrix.trace_mul_comm _ (1 - D.U * D.Uᵀ)
      _ = ((1 - D.U * D.Uᵀ) * W₂ * D.V * (sigmaInv * Φ') * D.Vᵀ * W₁ᵀ).trace := by
              simp only [Matrix.mul_assoc]
  have hs5 :
      (D.U * (Φ' * sigmaInv) * D.Uᵀ * W₁ * (1 - D.V * D.Vᵀ) * W₂ᵀ).trace =
        (D.U * (Φ' * sigmaInv) * D.Uᵀ * W₂ * (1 - D.V * D.Vᵀ) * W₁ᵀ).trace := by
    have hP : (1 - D.V * D.Vᵀ)ᵀ = 1 - D.V * D.Vᵀ := by
      simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    calc
      (D.U * (Φ' * sigmaInv) * D.Uᵀ * W₁ * (1 - D.V * D.Vᵀ) * W₂ᵀ).trace
          = ((((D.U * (Φ' * sigmaInv) * D.Uᵀ * W₁ * (1 - D.V * D.Vᵀ) * W₂ᵀ)ᵀ)).trace) :=
              (Matrix.trace_transpose _).symm
      _ = (W₂ * (1 - D.V * D.Vᵀ) * W₁ᵀ * (D.U * (Φ' * sigmaInv) * D.Uᵀ)).trace := by
              simp only [Matrix.transpose_mul, hP, hΦt, hSinvt, Matrix.transpose_transpose,
                Matrix.mul_assoc]
              rw [← Matrix.mul_assoc sigmaInv Φ', hdiag_comm]; simp only [Matrix.mul_assoc]
      _ = ((D.U * (Φ' * sigmaInv) * D.Uᵀ) * (W₂ * (1 - D.V * D.Vᵀ) * W₁ᵀ)).trace :=
              Matrix.trace_mul_comm _ (D.U * (Φ' * sigmaInv) * D.Uᵀ)
      _ = (D.U * (Φ' * sigmaInv) * D.Uᵀ * W₂ * (1 - D.V * D.Vᵀ) * W₁ᵀ).trace := by
              simp only [Matrix.mul_assoc]
  rw [hs1, hs2, hs3, hs4, hs5]

/-- **Symmetry of the Riemannian Hessian on $T_Q O(lr)$ (Section 4.2, line 377)**:
for every $Q \in O(lr)$ and $E_1, E_2 \in T_Q O(lr)$,
$\langle \mathrm{Hess}\,f(Q)[E_1], E_2 \rangle = \langle E_1, \mathrm{Hess}\,f(Q)[E_2] \rangle$. -/
theorem riemannianHess_symm {l r b c : ℕ} (φ' φ'' : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (D : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b)))
    {Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ)
    {E₁ E₂ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hE₁ : E₁ ∈ orthogonalTangentSubmoduleOf (Fin l × Fin r) Q)
    (hE₂ : E₂ ∈ orthogonalTangentSubmoduleOf (Fin l × Fin r) Q) :
    ⟪riemannianHess φ' φ'' X D Q E₁, E₂⟫_ℝ = ⟪E₁, riemannianHess φ' φ'' X D Q E₂⟫_ℝ := by
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
  obtain ⟨Ω₁, hΩ₁, rfl⟩ := hE₁
  obtain ⟨Ω₂, hΩ₂, rfl⟩ := hE₂
  have hmem₁ : Q * Ω₁ ∈ orthogonalTangentSubmoduleOf (Fin l × Fin r) Q := ⟨Ω₁, hΩ₁, rfl⟩
  have hmem₂ : Q * Ω₂ ∈ orthogonalTangentSubmoduleOf (Fin l × Fin r) Q := ⟨Ω₂, hΩ₂, rfl⟩
  let G := euclideanGrad φ' X D
  have hhalf (E_a E_b : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
      (hEb : E_b ∈ orthogonalTangentSubmoduleOf (Fin l × Fin r) Q)
      (Ωa Ωb : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
      (hΩa : Ωaᵀ = -Ωa) (hEa_eq : E_a = Q * Ωa) (hEb_eq : E_b = Q * Ωb) :
      ⟪riemannianHess φ' φ'' X D Q E_a, E_b⟫_ℝ =
        ⟪euclideanGradDiff φ' φ'' X D E_a, E_b⟫_ℝ +
          (1 / 2 : ℝ) * ((Qᵀ * G) * (Ωa * Ωb + Ωb * Ωa)).trace := by
    rw [riemannianHess_def, inner_orthogonalTangentProjOf_eq_of_mem hQ hEb]
    let dG := euclideanGradDiff φ' φ'' X D E_a
    have hproj_dG :
        (1 / 2 : ℝ) * ((dGᵀ * E_b).trace - ((Q * dGᵀ * Q)ᵀ * E_b).trace) = (dGᵀ * E_b).trace := by
      have h1 := inner_orthogonalTangentProjOf_eq_of_mem hQ hEb dG
      simp only [orthogonalTangentProjOf_def, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
        Matrix.transpose_sub, Matrix.smul_mul, Matrix.sub_mul, Matrix.trace_smul,
        Matrix.trace_sub, smul_eq_mul] at h1
      exact h1
    have ht1 : ⟪E_a * Gᵀ * Q, E_b⟫_ℝ = -((Qᵀ * G) * (Ωa * Ωb)).trace := by
      rw [hEa_eq, hEb_eq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      calc ((Q * Ωa * Gᵀ * Q)ᵀ * (Q * Ωb)).trace
          = (Qᵀ * G * Ωaᵀ * (Qᵀ * Q) * Ωb).trace := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = ((Qᵀ * G) * ((-Ωa) * Ωb)).trace := by
              rw [hQtQ, Matrix.mul_one, hΩa]; simp only [Matrix.mul_assoc]
        _ = -((Qᵀ * G) * (Ωa * Ωb)).trace := by
              rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg]
    have ht2 : ⟪Q * Gᵀ * E_a, E_b⟫_ℝ = -((Qᵀ * G) * (Ωb * Ωa)).trace := by
      rw [hEa_eq, hEb_eq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      calc ((Q * Gᵀ * (Q * Ωa))ᵀ * (Q * Ωb)).trace
          = (Ωaᵀ * (Qᵀ * G * (Qᵀ * Q) * Ωb)).trace := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = ((-Ωa) * (Qᵀ * G * Ωb)).trace := by rw [hQtQ, Matrix.mul_one, hΩa]
        _ = ((Qᵀ * G * Ωb) * (-Ωa)).trace := Matrix.trace_mul_comm (-Ωa) _
        _ = -((Qᵀ * G) * (Ωb * Ωa)).trace := by
              rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_assoc]
    change ⟪projDiffOf (Fin l × Fin r) Q G dG E_a, E_b⟫_ℝ = _
    simp only [projDiffOf_def, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
      Matrix.transpose_sub, Matrix.transpose_add, Matrix.smul_mul, Matrix.sub_mul,
      Matrix.add_mul, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add, smul_eq_mul]
    simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial] at ht1 ht2 ⊢
    have htr_add : ((Qᵀ * G) * (Ωa * Ωb + Ωb * Ωa)).trace =
        ((Qᵀ * G) * (Ωa * Ωb)).trace + ((Qᵀ * G) * (Ωb * Ωa)).trace := by
      rw [Matrix.mul_add, Matrix.trace_add]
    linarith [hproj_dG, ht1, ht2, htr_add]
  rw [hhalf (Q * Ω₁) (Q * Ω₂) hmem₂ Ω₁ Ω₂ hΩ₁ rfl rfl, real_inner_comm (y := Q * Ω₁),
    hhalf (Q * Ω₂) (Q * Ω₁) hmem₁ Ω₂ Ω₁ hΩ₂ rfl rfl,
    inner_euclideanGradDiff_symm φ' φ'' X D (Q * Ω₁) (Q * Ω₂), add_comm (Ω₂ * Ω₁)]

end RiemannianHessian

/-! ### 4. Riemannian Conjugate Gradient (Algorithm 3) and Trust-Region Newton (Algorithm 4) -/

section RCGAndRTRN

/-- Retraction operator $\mathcal{R}_Q : T_Q O(\alpha) \to O(\alpha)$ on the orthogonal group
(Section 4.3, Equation (4.11)). -/
structure OrthogonalRetraction (α : Type*) [Fintype α] [DecidableEq α] where
  /-- Retraction map $(Q, \xi) \mapsto \mathcal{R}_Q(\xi)$. -/
  retract : Matrix α α ℝ → Matrix α α ℝ → Matrix α α ℝ
  /-- Zero tangent step retracts to the basepoint $Q$. -/
  retract_zero : ∀ Q ∈ Matrix.orthogonalGroup α ℝ, retract Q 0 = Q
  /-- Tangent steps at $Q \in O(\alpha)$ retract onto $O(\alpha)$. -/
  retract_mem : ∀ Q ∈ Matrix.orthogonalGroup α ℝ,
    ∀ ξ ∈ orthogonalTangentSubmoduleOf α Q, retract Q ξ ∈ Matrix.orthogonalGroup α ℝ

private lemma exp_mem_orthogonalGroup_of_skew_general {α : Type*} [Fintype α] [DecidableEq α]
    {B : Matrix α α ℝ} (hB : Bᵀ = -B) : NormedSpace.exp B ∈ Matrix.orthogonalGroup α ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, ← Matrix.exp_transpose, hB]
  have h := NormedSpace.exp_add_of_commute (x := B) (y := -B) (Commute.refl B).neg_right
  rw [add_neg_cancel, NormedSpace.exp_zero] at h; exact h.symm

/-- Exponential retraction $\mathcal{R}_{\exp}(Q, \xi) = Q \exp(Q^\top \xi)$ on $O(\alpha)$. -/
@[expose] noncomputable def expOrthogonalRetraction (α : Type*) [Fintype α] [DecidableEq α] :
    OrthogonalRetraction α where
  retract Q ξ := Q * NormedSpace.exp (Qᵀ * ξ)
  retract_zero Q _ := by simp [NormedSpace.exp_zero]
  retract_mem Q hQ ξ hξ := by
    have hskew : (Qᵀ * ξ)ᵀ = -(Qᵀ * ξ) := (mem_orthogonalTangentSubmoduleOf_iff_skew hQ ξ).mp hξ
    have hexp : NormedSpace.exp (Qᵀ * ξ) ∈ Matrix.orthogonalGroup α ℝ :=
      exp_mem_orthogonalGroup_of_skew_general hskew
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (NormedSpace.exp (Qᵀ * ξ)),
      (Matrix.mem_orthogonalGroup_iff _ _).mp hexp, Matrix.one_mul,
      (Matrix.mem_orthogonalGroup_iff _ _).mp hQ]

/-- Vector / parallel transport
$\mathcal{T}_{Q_1 \to Q_2} : T_{Q_1} O(\alpha) \to T_{Q_2} O(\alpha)$
(Section 4.3, Equation (4.12)). -/
structure OrthogonalTransport (α : Type*) [Fintype α] [DecidableEq α] where
  /-- Linear transport map $\mathcal{T}_{Q_1 \to Q_2}$. -/
  transport : Matrix α α ℝ → Matrix α α ℝ → Matrix α α ℝ →ₗ[ℝ] Matrix α α ℝ
  /-- Transport maps $T_{Q_1} O(\alpha)$ into $T_{Q_2} O(\alpha)$. -/
  transport_mem : ∀ Q₁ ∈ Matrix.orthogonalGroup α ℝ, ∀ Q₂ ∈ Matrix.orthogonalGroup α ℝ,
    ∀ ξ ∈ orthogonalTangentSubmoduleOf α Q₁, transport Q₁ Q₂ ξ ∈ orthogonalTangentSubmoduleOf α Q₂

/-- Orthogonal-projection vector transport $\mathcal{T}^{\mathrm{proj}}_{Q_1 \to Q_2}(\xi) =
\mathrm{Proj}_{Q_2}(\xi)$ on $O(\alpha)$. -/
@[expose] noncomputable def projOrthogonalTransport (α : Type*) [Fintype α] [DecidableEq α] :
    OrthogonalTransport α where
  transport _ Q₂ := (orthogonalTangentProjCLMOf α Q₂).toLinearMap
  transport_mem _ _ _Q₂ hQ₂ ξ _ := orthogonalTangentProjOf_mem hQ₂ ξ

/-- Left-invariant Lie-algebra parallel transport
$\mathcal{T}^{\mathrm{left}}_{Q_1 \to Q_2}(\xi) = Q_2 (Q_1^\top \xi)$ on $O(\alpha)$. -/
@[expose] def leftInvariantOrthogonalTransport (α : Type*) [Fintype α] [DecidableEq α] :
    OrthogonalTransport α where
  transport Q₁ Q₂ :=
    { toFun := fun ξ ↦ Q₂ * (Q₁ᵀ * ξ)
      map_add' := fun ξ₁ ξ₂ ↦ by rw [Matrix.mul_add, Matrix.mul_add]
      map_smul' := fun c ξ ↦ by rw [Matrix.mul_smul, Matrix.mul_smul, RingHom.id_apply] }
  transport_mem Q₁ hQ₁ Q₂ _ ξ hξ :=
    ⟨Q₁ᵀ * ξ, (mem_orthogonalTangentSubmoduleOf_iff_skew hQ₁ ξ).mp hξ, rfl⟩

/-- Fletcher–Reeves conjugate parameter
$\beta^{\mathrm{FR}} = \langle G_{\mathrm{new}}, G_{\mathrm{new}} \rangle /
\langle G_{\mathrm{old}}, G_{\mathrm{old}} \rangle$ (Section 4.3, line 475). -/
@[expose] noncomputable def betaFletcherReeves {α : Type*} [Fintype α]
    (gOld gNew : Matrix α α ℝ) : ℝ := ⟪gNew, gNew⟫_ℝ / ⟪gOld, gOld⟫_ℝ

/-- Polak–Ribi\`ere–Polyak conjugate parameter $\beta^{\mathrm{PRP}}$ (Section 4.3, line 475). -/
@[expose] noncomputable def betaPolakRibierePolyak {α : Type*} [Fintype α]
    (gOld gNew gOldTransported : Matrix α α ℝ) : ℝ :=
  ⟪gNew, gNew - gOldTransported⟫_ℝ / ⟪gOld, gOld⟫_ℝ

/-- Hestenes–Stiefel conjugate parameter $\beta^{\mathrm{HS}}$ (Section 4.3, line 475). -/
@[expose] noncomputable def betaHestenesStiefel {α : Type*} [Fintype α]
    (gNew gOldTransported dirTransported : Matrix α α ℝ) : ℝ :=
  ⟪gNew, gNew - gOldTransported⟫_ℝ / ⟪dirTransported, gNew - gOldTransported⟫_ℝ

/-- Iteration state of the Riemannian conjugate gradient method (Algorithm 3). -/
@[ext]
structure RCGState (l r : ℕ) where
  /-- Current orthogonal matrix $Q^{(j)} \in O(lr)$. -/
  Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ
  /-- Current conjugate search direction $\Gamma^{(j)} \in T_{Q^{(j)}} O(lr)$. -/
  Γ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ
  /-- Current iteration counter $j$. -/
  j : ℕ
  /-- Convergence flag (`‖grad f(Q)‖ ≤ ε`). -/
  converged : Bool

/-- Initial state of Algorithm 3 (`\label{alg:rcg}`, lines 1–3):
$j = 0$, $\Gamma^{(0)} = -\mathrm{grad}\,f(Q^{(0)})$ (or initial tangent gradient direction),
and $\mathrm{converged} = \mathrm{false}$. -/
@[expose] def rcgInit {l r : ℕ}
    (gradFn : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (Q₀ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) : RCGState l r :=
  { Q := Q₀, Γ := -gradFn Q₀, j := 0, converged := false }

/-- Single step of Algorithm 3 (`\label{alg:rcg}`, lines 4–15; Equations (4.11)–(4.12)). -/
@[expose] noncomputable def rcgStep {l r : ℕ}
    (retr : OrthogonalRetraction (Fin l × Fin r))
    (transp : OrthogonalTransport (Fin l × Fin r))
    (gradFn : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (stepSize : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ → ℝ)
    (betaRule : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ → ℝ)
    (ε : ℝ) (s : RCGState l r) : RCGState l r :=
  if s.converged then
    s
  else
    let t := stepSize s.Q s.Γ
    let Qnext := retr.retract s.Q (t • s.Γ)
    let Gprev := gradFn s.Q
    let Gnext := gradFn Qnext
    if ‖Gnext‖ ≤ ε then
      { Q := Qnext, Γ := s.Γ, j := s.j + 1, converged := true }
    else
      let β := betaRule s.Q Qnext Gprev Gnext
      let Γnext := -Gnext + β • transp.transport s.Q Qnext s.Γ
      { Q := Qnext, Γ := Γnext, j := s.j + 1, converged := false }

/-- Execute Algorithm 3 for up to `maxiter` iterations. -/
@[expose] noncomputable def rcgRun {l r : ℕ}
    (retr : OrthogonalRetraction (Fin l × Fin r))
    (transp : OrthogonalTransport (Fin l × Fin r))
    (gradFn : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (stepSize : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ → ℝ)
    (betaRule : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ → ℝ)
    (ε : ℝ) (Q₀ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) (maxiter : ℕ) : RCGState l r :=
  (rcgStep retr transp gradFn stepSize betaRule ε)^[maxiter] (rcgInit gradFn Q₀)

/-- **Manifold feasibility of Algorithm 3**: if $Q^{(0)} \in O(lr)$ and
`gradFn Q ∈ T_Q O(lr)` for all $Q \in O(lr)$, then every RCG iterate satisfies $Q \in O(lr)$. -/
theorem rcgRun_mem_orthogonalGroup {l r : ℕ}
    (retr : OrthogonalRetraction (Fin l × Fin r))
    (transp : OrthogonalTransport (Fin l × Fin r))
    (gradFn : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (hgrad : ∀ Q ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ,
      gradFn Q ∈ orthogonalTangentSubmoduleOf (Fin l × Fin r) Q)
    (stepSize : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ → ℝ)
    (betaRule : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ → ℝ)
    (ε : ℝ) {Q₀ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ) (maxiter : ℕ) :
    (rcgRun retr transp gradFn stepSize betaRule ε Q₀ maxiter).Q ∈
      Matrix.orthogonalGroup (Fin l × Fin r) ℝ := by
  suffices h : ∀ n : ℕ,
      let s := (rcgStep retr transp gradFn stepSize betaRule ε)^[n] (rcgInit gradFn Q₀)
      s.Q ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ ∧
        (s.converged = false → s.Γ ∈ orthogonalTangentSubmoduleOf (Fin l × Fin r) s.Q) from
    (h maxiter).1
  intro n
  induction n with
  | zero =>
    exact ⟨hQ₀, fun _ ↦ Submodule.neg_mem _ (hgrad Q₀ hQ₀)⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    set s := (rcgStep retr transp gradFn stepSize betaRule ε)^[n] (rcgInit gradFn Q₀)
    dsimp only [rcgStep] at ih ⊢
    rcases ih with ⟨hQ, hΓ⟩
    split_ifs with hconv hstop
    · exact ⟨hQ, fun h ↦ absurd hconv (by simp [h])⟩
    · have hfalse : s.converged = false := Bool.eq_false_iff.mpr hconv
      have hQnext : retr.retract s.Q (stepSize s.Q s.Γ • s.Γ) ∈
          Matrix.orthogonalGroup (Fin l × Fin r) ℝ :=
        retr.retract_mem s.Q hQ _ (Submodule.smul_mem _ _ (hΓ hfalse))
      exact ⟨hQnext, fun h ↦ absurd h (by decide)⟩
    · have hfalse : s.converged = false := Bool.eq_false_iff.mpr hconv
      have hQnext : retr.retract s.Q (stepSize s.Q s.Γ • s.Γ) ∈
          Matrix.orthogonalGroup (Fin l × Fin r) ℝ :=
        retr.retract_mem s.Q hQ _ (Submodule.smul_mem _ _ (hΓ hfalse))
      refine ⟨hQnext, fun _ ↦ Submodule.add_mem _ (Submodule.neg_mem _ (hgrad _ hQnext)) ?_⟩
      exact Submodule.smul_mem _ _ (transp.transport_mem s.Q hQ _ hQnext s.Γ (hΓ hfalse))

/-- Newton correction equation $\mathrm{Hess}\,f(Q)[\Gamma] = -\mathrm{grad}\,f(Q)$ on
$T_Q O(lr)$ (Equation (4.13)). -/
@[expose] def IsNewtonDirection {l r : ℕ}
    (H : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (gradQ Γ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) : Prop :=
  Γ ∈ orthogonalTangentSubmoduleOf (Fin l × Fin r) Q ∧ H Γ = -gradQ

/-- Local quadratic model $m_Q(E) = f(Q) + \langle \mathrm{grad}\,f(Q), E \rangle +
\frac{1}{2} \langle \mathrm{Hess}\,f(Q)[E], E \rangle$ on $T_Q O(lr)$
(Equation (4.14)). -/
@[expose] noncomputable def riemannianQuadModel {l r : ℕ} (fQ : ℝ)
    (gradQ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (H : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (E : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) : ℝ :=
  fQ + ⟪gradQ, E⟫_ℝ + (1 / 2 : ℝ) * ⟪H E, E⟫_ℝ

/-- Regularized Hessian operator $E \mapsto \mathrm{Hess}\,f(Q)[E] + \eta E$
(Equation (4.15)). -/
@[expose] def regularizedHessian {l r : ℕ}
    (H : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (η : ℝ) (E : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ :=
  H E + η • E

/-- **Newton descent guarantee (Section 4.3, line 514)**: if $H$ is linear and positive definite
on $T_Q O(lr)$, $\Gamma$ satisfies the Newton equation $H[\Gamma] = -\mathrm{grad}\,f(Q)$, and
$\mathrm{grad}\,f(Q) \ne 0$, then $\langle \mathrm{grad}\,f(Q), \Gamma \rangle < 0$. -/
theorem inner_grad_newtonDirection_lt_zero {l r : ℕ}
    {H : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →ₗ[ℝ]
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    {Q gradQ Γ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hpd : ∀ E ∈ orthogonalTangentSubmoduleOf (Fin l × Fin r) Q, E ≠ 0 → 0 < ⟪H E, E⟫_ℝ)
    (hnewt : IsNewtonDirection H gradQ Γ Q) (hgrad : gradQ ≠ 0) :
    ⟪gradQ, Γ⟫_ℝ < 0 := by
  have hΓ_ne : Γ ≠ 0 := by
    intro h0
    have h2 := hnewt.2
    rw [h0, map_zero] at h2
    exact hgrad (neg_eq_zero.mp h2.symm)
  have hpos := hpd Γ hnewt.1 hΓ_ne
  have heq : ⟪gradQ, Γ⟫_ℝ = -⟪H Γ, Γ⟫_ℝ := by
    rw [hnewt.2, inner_neg_left, neg_neg]
  linarith

/-- **Quadratic-model global optimality of the Newton step (Section 4.3, line 514)**:
if $H$ is linear, symmetric, and positive semidefinite on $T_Q O(lr)$ and $\Gamma$ satisfies
$H[\Gamma] = -\mathrm{grad}\,f(Q)$, then $\Gamma$ minimizes $m_Q$ over all $E \in T_Q O(lr)$. -/
theorem isMinOn_riemannianQuadModel_of_newton {l r : ℕ} (fQ : ℝ)
    {H : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →ₗ[ℝ]
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    {Q gradQ Γ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hsymm : ∀ E₁ ∈ orthogonalTangentSubmoduleOf (Fin l × Fin r) Q,
      ∀ E₂ ∈ orthogonalTangentSubmoduleOf (Fin l × Fin r) Q,
      ⟪H E₁, E₂⟫_ℝ = ⟪E₁, H E₂⟫_ℝ)
    (hpsd : ∀ E ∈ orthogonalTangentSubmoduleOf (Fin l × Fin r) Q, 0 ≤ ⟪H E, E⟫_ℝ)
    (hnewt : IsNewtonDirection H gradQ Γ Q) :
    IsMinOn (riemannianQuadModel fQ gradQ H)
      (orthogonalTangentSubmoduleOf (Fin l × Fin r) Q : Set _) Γ := by
  intro E hE
  change riemannianQuadModel fQ gradQ H Γ ≤ riemannianQuadModel fQ gradQ H E
  let δ := E - Γ
  have hδ : δ ∈ orthogonalTangentSubmoduleOf (Fin l × Fin r) Q :=
    Submodule.sub_mem _ hE hnewt.1
  have hE_eq : E = Γ + δ := (add_sub_cancel Γ E).symm
  have hquad : ⟪H E, E⟫_ℝ = ⟪H Γ, Γ⟫_ℝ + 2 * ⟪H Γ, δ⟫_ℝ + ⟪H δ, δ⟫_ℝ := by
    rw [hE_eq, map_add, inner_add_left, inner_add_right, inner_add_right,
      hsymm δ hδ Γ hnewt.1, real_inner_comm δ (H Γ)]
    ring
  have hlin : ⟪gradQ, E⟫_ℝ = ⟪gradQ, Γ⟫_ℝ - ⟪H Γ, δ⟫_ℝ := by
    have h1 : ⟪gradQ, δ⟫_ℝ = -⟪H Γ, δ⟫_ℝ := by
      rw [← neg_neg gradQ, ← hnewt.2, inner_neg_left]
    rw [hE_eq, inner_add_right, h1]
    ring
  have hdiff : riemannianQuadModel fQ gradQ H E - riemannianQuadModel fQ gradQ H Γ =
      (1 / 2 : ℝ) * ⟪H δ, δ⟫_ℝ := by
    simp only [riemannianQuadModel, hquad, hlin]
    ring
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ⟪H δ, δ⟫_ℝ :=
    mul_nonneg (by norm_num) (hpsd δ hδ)
  linarith

/-- Iteration state of the Riemannian trust-region Newton method
(Algorithm 4). -/
@[ext]
structure RTRNState (l r : ℕ) where
  /-- Current orthogonal matrix $Q^{(j)} \in O(lr)$. -/
  Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ
  /-- Current trust-region radius $\Delta$. -/
  Δ : ℝ
  /-- Current iteration counter $j$. -/
  j : ℕ
  /-- Convergence flag (`‖grad f(Q)‖ ≤ ε`). -/
  converged : Bool

/-- Initial state of Algorithm 4 (`\label{alg:rtr-Newton}`, lines 1–3):
$j = 0$, $\Delta = \Delta_0$, $\mathrm{converged} = \mathrm{false}$. -/
@[expose] def rtrnInit {l r : ℕ}
    (Q₀ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) (Δ₀ : ℝ) : RTRNState l r :=
  { Q := Q₀, Δ := Δ₀, j := 0, converged := false }

/-- Single step of Algorithm 4 (`\label{alg:rtr-Newton}`, lines 4–14; Equations (4.14)–(4.17)). -/
@[expose] noncomputable def rtrnStep {l r : ℕ}
    (retr : OrthogonalRetraction (Fin l × Fin r))
    (costFn : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ → ℝ)
    (gradFn : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (hessFn : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (trSubSolver : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ → ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (Δ_max r_min ε : ℝ) (s : RTRNState l r) : RTRNState l r :=
  if s.converged then
    s
  else
    let Eopt := trSubSolver s.Q s.Δ
    let Qtrial := retr.retract s.Q Eopt
    let fCur := costFn s.Q
    let gradCur := gradFn s.Q
    let HCur := hessFn s.Q
    let m0 := riemannianQuadModel fCur gradCur HCur 0
    let mE := riemannianQuadModel fCur gradCur HCur Eopt
    let ratio := (costFn Qtrial - fCur) / (mE - m0)
    let Qnext := if r_min < ratio then Qtrial else s.Q
    let Δnext :=
      if ratio < 1 / 4 then s.Δ / 4
      else if 3 / 4 < ratio ∧ ‖Eopt‖ = s.Δ then min (2 * s.Δ) Δ_max
      else s.Δ
    let conv := decide (‖gradFn Qnext‖ ≤ ε)
    { Q := Qnext, Δ := Δnext, j := s.j + 1, converged := conv }

/-- Execute Algorithm 4 for up to `maxiter` iterations. -/
@[expose] noncomputable def rtrnRun {l r : ℕ}
    (retr : OrthogonalRetraction (Fin l × Fin r))
    (costFn : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ → ℝ)
    (gradFn : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (hessFn : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (trSubSolver : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ → ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (Δ_max r_min ε : ℝ)
    (Q₀ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) (Δ₀ : ℝ) (maxiter : ℕ) : RTRNState l r :=
  (rtrnStep retr costFn gradFn hessFn trSubSolver Δ_max r_min ε)^[maxiter] (rtrnInit Q₀ Δ₀)

/-- **Manifold feasibility and radius-invariant theorem for Algorithm 4**: if $Q^{(0)} \in
O(lr)$, $0 < \Delta_0 \le \Delta_{\max}$, and the
trust-region subproblem solver returns tangent steps $E_{\mathrm{opt}} \in T_Q O(lr)$, then every
RTRN iterate satisfies $Q^{(j)} \in O(lr)$ and $0 < \Delta^{(j)} \le \Delta_{\max}$. -/
theorem rtrnRun_mem_orthogonalGroup {l r : ℕ}
    (retr : OrthogonalRetraction (Fin l × Fin r))
    (costFn : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ → ℝ)
    (gradFn : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (hessFn : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (trSubSolver : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ → ℝ →
      Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (hsub : ∀ Q ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ, ∀ Δ : ℝ,
      trSubSolver Q Δ ∈ orthogonalTangentSubmoduleOf (Fin l × Fin r) Q)
    {Δ_max Δ₀ : ℝ} (hΔ₀_pos : 0 < Δ₀) (hΔ₀_le : Δ₀ ≤ Δ_max)
    (r_min ε : ℝ) {Q₀ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ) (maxiter : ℕ) :
    let s := rtrnRun retr costFn gradFn hessFn trSubSolver Δ_max r_min ε Q₀ Δ₀ maxiter
    s.Q ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ ∧ 0 < s.Δ ∧ s.Δ ≤ Δ_max := by
  suffices h : ∀ n : ℕ,
      let s := (rtrnStep retr costFn gradFn hessFn trSubSolver Δ_max r_min ε)^[n]
        (rtrnInit Q₀ Δ₀)
      s.Q ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ ∧ 0 < s.Δ ∧ s.Δ ≤ Δ_max from
    h maxiter
  intro n
  induction n with
  | zero => exact ⟨hQ₀, hΔ₀_pos, hΔ₀_le⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    set s := (rtrnStep retr costFn gradFn hessFn trSubSolver Δ_max r_min ε)^[n]
      (rtrnInit Q₀ Δ₀)
    dsimp only [rtrnStep] at ih ⊢
    rcases ih with ⟨hQ, hΔ_pos, hΔ_le⟩
    split_ifs with hconv
    · exact ⟨hQ, hΔ_pos, hΔ_le⟩
    all_goals
      have hQtrial : retr.retract s.Q (trSubSolver s.Q s.Δ) ∈
          Matrix.orthogonalGroup (Fin l × Fin r) ℝ :=
        retr.retract_mem s.Q hQ _ (hsub s.Q hQ s.Δ)
      first
      | exact ⟨hQtrial, by linarith, by linarith⟩
      | exact ⟨hQtrial, lt_min (by linarith) (lt_of_lt_of_le hΔ_pos hΔ_le), min_le_right _ _⟩
      | exact ⟨hQ, by linarith, by linarith⟩
      | exact ⟨hQ, lt_min (by linarith) (lt_of_lt_of_le hΔ_pos hΔ_le), min_le_right _ _⟩

end RCGAndRTRN

end Papers.arxiv_2508_19409
