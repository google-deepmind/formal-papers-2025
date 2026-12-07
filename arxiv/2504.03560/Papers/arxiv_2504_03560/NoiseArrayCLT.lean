module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu Aolaritei, Bart P. G. Van Parys,
   Henry Lam, Michael I. Jordan, "Stochastic Optimization with Optimal Importance Sampling",
   arXiv:2504.03560, https://arxiv.org/abs/2504.03560. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03560.AdaptiveSamplingLaw
public import Papers.arxiv_2504_03560.MartingaleArrayCLT
public import Papers.arxiv_2504_03560.SubspaceProjectionBounds
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Gaussian.Affine
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Joint Noise Martingale Array CLT and Regularity Assumptions (`arXiv:2504.03560`)

Block-diagonal matrix and subspace Moore–Penrose calculus, Gaussian marginalization, quadratic
regularity (`AssumptionRegIII`), the coupled NDA noise martingale-difference sequence
`coupledNoise`, conditional Lindeberg and predictable covariance convergence (`AssumptionRegIV`),
decoupled conditional-variance equivalence (Remark 5.8), and the multivariate gradient-error CLT
(Lemma D.2) for *Stochastic Optimization with Optimal Importance Sampling* (`arXiv:2504.03560v3`),
under standard Lean axioms.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal Matrix MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2504_03560
attribute [local simp] activeMatrix_apply toEuclideanLin_activeMatrix_apply activeRhs_apply
  inactiveMatrix_apply inactiveRhs_apply mem_polyhedron_iff mem_activeFinset_iff
  mem_inactiveFinset_iff mem_activeNullspace_iff activeProjector_comp_self
  activeProjector_apply_idem activeProjector_comp_adjoint_activeMatrix
  toEuclideanLin_activeProjectorMatrix expectedObj_apply stochGrad_apply hessianLin_apply
  toEuclideanLin_hessianMatrix rmSAIter_zero rmSAIter_succ prSAIter_zero prSAIter_succ
  ndaAvg_apply ndaProxObj_apply ndaStep_univ ndaIter_zero ndaIter_succ projHessian_apply
  toEuclideanLin_projHessianPseudoInvMatrix rnISStochGrad_apply paramISStochGrad_apply
  expTiltCgf_apply expTiltRatio_apply expTiltMeasure_apply_eq nqeObj_apply isVarLoss_apply
  isVarObj_apply isVarStochGrad_apply ofLp_jointVec jointFst_apply jointSnd_apply
  jointFst_jointVec jointSnd_jointVec jointVec_jointFst_jointSnd jointVec_zero jointVec_add
  jointVec_neg jointVec_sub jointVec_smul inner_jointVec norm_jointVec_sq jointEquiv_apply
  jointEquiv_symm_apply mem_jointSet_iff jointVec_mem_jointSet_iff coupledGSeq_apply
  coupledHSeq_apply coupledNDATheta_zero coupledNDAMu_zero coupledNDATheta_succ
  coupledNDAMu_succ assumptionGenericCLTI_iff assumptionGenericCLTII_iff
  subspaceRestrictEquiv_apply pjPhi_zero pjPhi_succ

local notation:1024 "EucV " n:1024 => EuclideanSpace ℝ (Fin n)
local notation:1024 "Mat " m:1024 n:1024 => Matrix (Fin m) (Fin n) ℝ
local notation:1024 "toLin " M:1024 => Matrix.toEuclideanLin M
local notation "MP" => LinearMap.moorePenroseInverse
local notation "covM" => TauCeti.covMatrix

variable {p s r q m : ℕ}

/-! ### 1. Block-Diagonal Matrices, Joint Active Nullspace, and Gaussian Marginalization -/

/-- Block-diagonal real matrix `diag(M₁, M₂)` on `Fin (s + m)`. -/
noncomputable def blockDiagMatrix (M₁ : Mat s s) (M₂ : Mat m m) : Mat (s + m) (s + m) :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₁ 0 0 M₂)

theorem blockDiagMatrix_def (M₁ : Mat s s) (M₂ : Mat m m) : blockDiagMatrix M₁ M₂ =
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₁ 0 0 M₂) := by rfl

theorem blockDiagMatrix_apply (M₁ : Mat s s) (M₂ : Mat m m) (i j : Fin (s + m)) :
    blockDiagMatrix M₁ M₂ i j =
      Matrix.fromBlocks M₁ 0 0 M₂ (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := by rfl

@[local simp] theorem blockDiagMatrix_castAdd_castAdd (M₁ : Mat s s) (M₂ : Mat m m)
    (i j : Fin s) : blockDiagMatrix M₁ M₂ (Fin.castAdd m i) (Fin.castAdd m j) = M₁ i j := by
  simp [blockDiagMatrix_apply, ← finSumFinEquiv_apply_left]

@[local simp] theorem blockDiagMatrix_natAdd_natAdd (M₁ : Mat s s) (M₂ : Mat m m)
    (i j : Fin m) : blockDiagMatrix M₁ M₂ (Fin.natAdd s i) (Fin.natAdd s j) = M₂ i j := by
  simp [blockDiagMatrix_apply, ← finSumFinEquiv_apply_right]

@[local simp] theorem blockDiagMatrix_castAdd_natAdd (M₁ : Mat s s) (M₂ : Mat m m)
    (i : Fin s) (j : Fin m) :
    blockDiagMatrix M₁ M₂ (Fin.castAdd m i) (Fin.natAdd s j) = 0 := by
  simp [blockDiagMatrix_apply, ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]

@[local simp] theorem blockDiagMatrix_natAdd_castAdd (M₁ : Mat s s) (M₂ : Mat m m)
    (i : Fin m) (j : Fin s) :
    blockDiagMatrix M₁ M₂ (Fin.natAdd s i) (Fin.castAdd m j) = 0 := by
  simp [blockDiagMatrix_apply, ← finSumFinEquiv_apply_right, ← finSumFinEquiv_apply_left]

private lemma dotProduct_mulVec_eq_inner {d : ℕ} (M : Mat d d) (x : EucV d) :
    x.ofLp ⬝ᵥ M *ᵥ x.ofLp = ⟪x, toLin M x⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, mul_comm]

theorem blockDiagMatrix_toEuclideanLin (M₁ : Mat s s) (M₂ : Mat m m) (u : EucV s)
    (v : EucV m) :
    toLin (blockDiagMatrix M₁ M₂) (jointVec u v) = jointVec (toLin M₁ u) (toLin M₂ v) := by
  ext k; simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  refine Fin.addCases (m := s) (n := m) (motive := fun k ↦
      (∑ x, blockDiagMatrix M₁ M₂ k x * (jointVec u v).ofLp x) =
        (jointVec (toLin M₁ u) (toLin M₂ v)) k) (fun i ↦ ?_) (fun i ↦ ?_) k
  · rw [Fin.sum_univ_add]; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.append_left]
  · rw [Fin.sum_univ_add]
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.append_right]

theorem dotProduct_mulVec_blockDiagMatrix (M₁ : Mat s s) (M₂ : Mat m m) (u : EucV s)
    (v : EucV m) :
    (jointVec u v).ofLp ⬝ᵥ blockDiagMatrix M₁ M₂ *ᵥ (jointVec u v).ofLp =
      u.ofLp ⬝ᵥ M₁ *ᵥ u.ofLp + v.ofLp ⬝ᵥ M₂ *ᵥ v.ofLp := by
  rw [dotProduct_mulVec_eq_inner, blockDiagMatrix_toEuclideanLin, inner_jointVec,
    ← dotProduct_mulVec_eq_inner, ← dotProduct_mulVec_eq_inner]

theorem blockDiagMatrix_mul (A₁ B₁ : Mat s s) (A₂ B₂ : Mat m m) :
    blockDiagMatrix A₁ A₂ * blockDiagMatrix B₁ B₂ = blockDiagMatrix (A₁ * B₁) (A₂ * B₂) := by
  simp [blockDiagMatrix_def, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply]

theorem blockDiagMatrix_transpose (M₁ : Mat s s) (M₂ : Mat m m) :
    (blockDiagMatrix M₁ M₂).transpose = blockDiagMatrix M₁.transpose M₂.transpose := by
  simp [blockDiagMatrix_def, Matrix.fromBlocks_transpose]

theorem blockDiagMatrix_isSymm (M₁ : Mat s s) (M₂ : Mat m m) :
    (blockDiagMatrix M₁ M₂).IsSymm ↔ M₁.IsSymm ∧ M₂.IsSymm := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · ext i j
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun h (Fin.castAdd m i)) (Fin.castAdd m j)
  · ext i j
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun h (Fin.natAdd s i)) (Fin.natAdd s j)
  · rw [Matrix.IsSymm, blockDiagMatrix_transpose, h₁, h₂]

theorem blockDiagMatrix_posSemidef (M₁ : Mat s s) (M₂ : Mat m m) :
    (blockDiagMatrix M₁ M₂).PosSemidef ↔ M₁.PosSemidef ∧ M₂.PosSemidef := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · simpa [show (blockDiagMatrix M₁ M₂).submatrix (Fin.castAdd m) (Fin.castAdd m) = M₁ by
      ext i j; simp] using h.submatrix (Fin.castAdd m)
  · simpa [show (blockDiagMatrix M₁ M₂).submatrix (Fin.natAdd s) (Fin.natAdd s) = M₂ by
      ext i j; simp] using h.submatrix (Fin.natAdd s)
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr ((blockDiagMatrix_isSymm M₁ M₂).mpr
      ⟨Matrix.isHermitian_iff_isSymm.mp h₁.isHermitian,
        Matrix.isHermitian_iff_isSymm.mp h₂.isHermitian⟩), fun x ↦ ?_⟩
    have hw : (jointVec (jointFst (WithLp.toLp 2 x)) (jointSnd (WithLp.toLp 2 x))).ofLp = x := by
      rw [jointVec_jointFst_jointSnd]
    rw [← hw, star_trivial, dotProduct_mulVec_blockDiagMatrix]
    exact add_nonneg (h₁.dotProduct_mulVec_nonneg _) (h₂.dotProduct_mulVec_nonneg _)

/-- Joint active-constraint nullspace `𝒯_θ × 𝒯_μ` inside `EuclideanSpace ℝ (Fin (s + m))`. -/
noncomputable def jointActiveNullspace (A : Mat p s) (b : Fin p → ℝ) (C : Mat q m)
    (d : Fin q → ℝ) (θStar : EucV s) (μStar : EucV m) : Submodule ℝ (EucV (s + m)) where
  carrier := {w | jointFst w ∈ activeNullspace A b θStar ∧ jointSnd w ∈ activeNullspace C d μStar}
  zero_mem' := ⟨
    by rw [show jointFst (0 : EucV (s + m)) = 0 by ext; simp]; exact Submodule.zero_mem _,
    by rw [show jointSnd (0 : EucV (s + m)) = 0 by ext; simp]; exact Submodule.zero_mem _⟩
  add_mem' {x y} hx hy := ⟨
    by rw [show jointFst (x + y) = jointFst x + jointFst y by ext; simp]
       exact Submodule.add_mem _ hx.1 hy.1,
    by rw [show jointSnd (x + y) = jointSnd x + jointSnd y by ext; simp]
       exact Submodule.add_mem _ hx.2 hy.2⟩
  smul_mem' c {x} hx := ⟨
    by rw [show jointFst (c • x) = c • jointFst x by ext; simp]
       exact Submodule.smul_mem _ c hx.1,
    by rw [show jointSnd (c • x) = c • jointSnd x by ext; simp]
       exact Submodule.smul_mem _ c hx.2⟩

theorem jointActiveNullspace_def (A : Mat p s) (b : Fin p → ℝ) (C : Mat q m) (d : Fin q → ℝ)
    (θStar : EucV s) (μStar : EucV m) :
    (jointActiveNullspace A b C d θStar μStar : Set (EucV (s + m))) =
      {w | jointFst w ∈ activeNullspace A b θStar ∧ jointSnd w ∈ activeNullspace C d μStar} := by
  rfl

@[local simp] theorem mem_jointActiveNullspace_iff {A : Mat p s} {b : Fin p → ℝ}
    {C : Mat q m} {d : Fin q → ℝ} {θStar : EucV s} {μStar : EucV m} {w : EucV (s + m)} :
    w ∈ jointActiveNullspace A b C d θStar μStar ↔
      jointFst w ∈ activeNullspace A b θStar ∧ jointSnd w ∈ activeNullspace C d μStar := by rfl

theorem jointVec_mem_jointActiveNullspace_iff {A : Mat p s} {b : Fin p → ℝ} {C : Mat q m}
    {d : Fin q → ℝ} {θStar : EucV s} {μStar : EucV m} {u : EucV s} {v : EucV m} :
    jointVec u v ∈ jointActiveNullspace A b C d θStar μStar ↔
      u ∈ activeNullspace A b θStar ∧ v ∈ activeNullspace C d μStar := by simp

theorem jointActiveNullspace_starProjection (A : Mat p s) (b : Fin p → ℝ) (C : Mat q m)
    (d : Fin q → ℝ) (θStar : EucV s) (μStar : EucV m) (u : EucV s) (v : EucV m) :
    (jointActiveNullspace A b C d θStar μStar).starProjection (jointVec u v) =
      jointVec (activeProjector A b θStar u) (activeProjector C d μStar v) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (K := jointActiveNullspace A b C d θStar μStar)
      (jointVec_mem_jointActiveNullspace_iff.mpr
        ⟨activeProjector_mem_activeNullspace .., activeProjector_mem_activeNullspace ..⟩)
      fun w hw ↦ ?_
  rw [← jointVec_jointFst_jointSnd w, ← jointVec_sub, inner_jointVec,
    activeProjector_eq_starProjection, activeProjector_eq_starProjection,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
    Submodule.starProjection_inner_eq_zero u (jointFst w) hw.1,
    Submodule.starProjection_inner_eq_zero v (jointSnd w) hw.2, add_zero]

private noncomputable def blockDiagLin (T₁ : EucV s →ₗ[ℝ] EucV s) (T₂ : EucV m →ₗ[ℝ] EucV m) :
    EucV (s + m) →ₗ[ℝ] EucV (s + m) where
  toFun z := jointVec (T₁ (jointFst z)) (T₂ (jointSnd z))
  map_add' x y := by
    rw [show jointFst (x + y) = jointFst x + jointFst y by ext; simp,
      show jointSnd (x + y) = jointSnd x + jointSnd y by ext; simp,
      map_add, map_add, jointVec_add]
  map_smul' c x := by
    rw [show jointFst (c • x) = c • jointFst x by ext; simp,
      show jointSnd (c • x) = c • jointSnd x by ext; simp, map_smul, map_smul, jointVec_smul]; rfl

private lemma blockDiagLin_comp (T₁ R₁ : EucV s →ₗ[ℝ] EucV s) (T₂ R₂ : EucV m →ₗ[ℝ] EucV m) :
    (blockDiagLin T₁ T₂).comp (blockDiagLin R₁ R₂) = blockDiagLin (T₁ ∘ₗ R₁) (T₂ ∘ₗ R₂) := by
  ext z; simp [blockDiagLin]

private lemma blockDiagLin_isSymmetric {T₁ : EucV s →ₗ[ℝ] EucV s} {T₂ : EucV m →ₗ[ℝ] EucV m}
    (h₁ : T₁.IsSymmetric) (h₂ : T₂.IsSymmetric) : (blockDiagLin T₁ T₂).IsSymmetric := by
  intro x y
  calc ⟪blockDiagLin T₁ T₂ x, y⟫
    _ = ⟪jointVec (T₁ (jointFst x)) (T₂ (jointSnd x)), jointVec (jointFst y) (jointSnd y)⟫ := by
        rw [jointVec_jointFst_jointSnd y]; rfl
    _ = ⟪T₁ (jointFst x), jointFst y⟫ + ⟪T₂ (jointSnd x), jointSnd y⟫ := inner_jointVec ..
    _ = ⟪jointFst x, T₁ (jointFst y)⟫ + ⟪jointSnd x, T₂ (jointSnd y)⟫ := by rw [h₁, h₂]
    _ = ⟪jointVec (jointFst x) (jointSnd x), jointVec (T₁ (jointFst y)) (T₂ (jointSnd y))⟫ :=
        (inner_jointVec ..).symm
    _ = ⟪x, blockDiagLin T₁ T₂ y⟫ := by rw [jointVec_jointFst_jointSnd x]; rfl

private lemma moorePenroseInverse_blockDiagLin (T₁ : EucV s →ₗ[ℝ] EucV s)
    (T₂ : EucV m →ₗ[ℝ] EucV m) : MP (blockDiagLin T₁ T₂) = blockDiagLin (MP T₁) (MP T₂) := by
  symm; rw [← LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse]
  have h1 := T₁.isMoorePenroseInverse_moorePenroseInverse
  have h2 := T₂.isMoorePenroseInverse_moorePenroseInverse
  refine ⟨by rw [blockDiagLin_comp, blockDiagLin_comp, h1.comp_comp_self, h2.comp_comp_self],
    by rw [blockDiagLin_comp, blockDiagLin_comp, h1.comp_comp_self', h2.comp_comp_self'],
    by rw [blockDiagLin_comp]
       exact blockDiagLin_isSymmetric h1.isSymmetric_comp h2.isSymmetric_comp,
    by rw [blockDiagLin_comp]
       exact blockDiagLin_isSymmetric h1.isSymmetric_comp' h2.isSymmetric_comp'⟩

/-- Block-diagonal decomposition of the joint projected Hessian Moore–Penrose pseudoinverse. -/
theorem projHessianPseudoInv_blockDiag (A : Mat p s) (b : Fin p → ℝ) (C : Mat q m)
    (d : Fin q → ℝ) (ℙ₀ : Measure (EucV r)) (f : EucV s → ℝ) (G : EucV s → EucV r → EucV s)
    (ℓ : EucV r → EucV m → ℝ) (θStar : EucV s) (μStar : EucV m) :
    Matrix.toEuclideanLin.symm
      ((jointActiveNullspace A b C d θStar μStar).starProjection.toLinearMap
        ∘ₗ (blockDiagMatrix (hessianMatrix f θStar)
          (hessianMatrix (isVarObj A b ℙ₀ G ℓ θStar) μStar)).toEuclideanLin
        ∘ₗ (jointActiveNullspace A b C d θStar μStar).starProjection.toLinearMap
      ).moorePenroseInverse =
      blockDiagMatrix (projHessianPseudoInvMatrix A b f θStar)
        (projHessianPseudoInvMatrix C d (isVarObj A b ℙ₀ G ℓ θStar) μStar) := by
  let Q₁ := projHessian A b f θStar; let Q₂ := projHessian C d (isVarObj A b ℙ₀ G ℓ θStar) μStar
  have hQ_eq : (jointActiveNullspace A b C d θStar μStar).starProjection.toLinearMap ∘ₗ
      (blockDiagMatrix (hessianMatrix f θStar)
        (hessianMatrix (isVarObj A b ℙ₀ G ℓ θStar) μStar)).toEuclideanLin ∘ₗ
      (jointActiveNullspace A b C d θStar μStar).starProjection.toLinearMap =
      blockDiagLin Q₁ Q₂ := by
    ext z : 1; rw [← jointVec_jointFst_jointSnd z]
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      jointActiveNullspace_starProjection,
      blockDiagMatrix_toEuclideanLin, jointFst_jointVec, jointSnd_jointVec,
      toEuclideanLin_hessianMatrix, blockDiagLin, Q₁, Q₂, projHessian_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin.apply_symm_apply, hQ_eq, moorePenroseInverse_blockDiagLin]
  ext z : 1
  rw [← jointVec_jointFst_jointSnd z, blockDiagMatrix_toEuclideanLin,
    toEuclideanLin_projHessianPseudoInvMatrix, toEuclideanLin_projHessianPseudoInvMatrix]
  simp [blockDiagLin, Q₁, Q₂]

/-- Marginalization of a block-diagonal multivariate Gaussian onto the first component. -/
theorem map_jointFst_multivariateGaussian_blockDiag {S₁ : Mat s s} {S₂ : Mat m m}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    (ProbabilityTheory.multivariateGaussian (0 : EucV (s + m)) (blockDiagMatrix S₁ S₂)).map
        (jointFst (s := s) (m := m)) =
      ProbabilityTheory.multivariateGaussian (0 : EucV s) S₁ := by
  have hS : (blockDiagMatrix S₁ S₂).PosSemidef :=
    (blockDiagMatrix_posSemidef S₁ S₂).mpr ⟨hS₁, hS₂⟩
  have h0 : (WithLp.toLp 2 fun _ : Fin s ↦ (0 : ℝ)) = 0 := by ext i; simp
  have hsub : (blockDiagMatrix S₁ S₂).submatrix (Fin.castAdd m) (Fin.castAdd m) = S₁ := by
    ext i j; simp
  simpa [jointFst_def, h0, hsub] using
    TauCeti.Probability.map_comp_multivariateGaussian (0 : EucV (s + m)) hS (Fin.castAdd m)

/-! ### 2. Quadratic Local Regularity (`AssumptionRegIII`) -/

/-- Local quadratic Taylor expansion of gradients and restricted strong convexity on the joint
active nullspace (`arXiv:2504.03560`, Assumption Reg. III). -/
structure AssumptionRegIII (A : Mat p s) (b : Fin p → ℝ) (C : Mat q m) (d : Fin q → ℝ)
    (ℙ₀ : Measure (EucV r)) (f : EucV s → ℝ) (G : EucV s → EucV r → EucV s)
    (ℓ : EucV r → EucV m → ℝ) (θStar : EucV s) (μStar : EucV m) : Prop where
  /-- Second-order Taylor remainder bound for `∇f` on `polyhedron A b` near `θStar`. -/
  taylor_theta : ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ θ ∈ polyhedron A b, ‖θ - θStar‖ ≤ ε →
    ‖gradient f θ - gradient f θStar - hessianLin f θStar (θ - θStar)‖ ≤ c * ‖θ - θStar‖ ^ 2
  /-- Second-order Taylor remainder bound for `∇_μ v(θStar, ·)` on `polyhedron C d` near
  `μStar`. -/
  taylor_mu : ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ μ ∈ polyhedron C d, ‖μ - μStar‖ ≤ ε →
    ‖gradient (isVarObj A b ℙ₀ G ℓ θStar) μ - gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar -
        hessianLin (isVarObj A b ℙ₀ G ℓ θStar) μStar (μ - μStar)‖ ≤
      c * ‖μ - μStar‖ ^ 2
  /-- Restricted strong convexity of `∇²f(θStar)` and `∇²_μ v(θStar, μStar)` on active
  nullspaces. -/
  restricted_strong_convex : ∃ ρ : ℝ, 0 < ρ ∧
    (∀ x ∈ activeNullspace A b θStar, ρ * ‖x‖ ^ 2 ≤ ⟪x, hessianLin f θStar x⟫) ∧
    (∀ y ∈ activeNullspace C d μStar,
      ρ * ‖y‖ ^ 2 ≤ ⟪y, hessianLin (isVarObj A b ℙ₀ G ℓ θStar) μStar y⟫)

theorem assumptionRegIII_iff {A : Mat p s} {b : Fin p → ℝ} {C : Mat q m} {d : Fin q → ℝ}
    {ℙ₀ : Measure (EucV r)} {f : EucV s → ℝ} {G : EucV s → EucV r → EucV s}
    {ℓ : EucV r → EucV m → ℝ} {θStar : EucV s} {μStar : EucV m} :
    AssumptionRegIII A b C d ℙ₀ f G ℓ θStar μStar ↔
      (∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ θ ∈ polyhedron A b, ‖θ - θStar‖ ≤ ε →
        ‖gradient f θ - gradient f θStar - hessianLin f θStar (θ - θStar)‖ ≤
          c * ‖θ - θStar‖ ^ 2) ∧
      (∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ μ ∈ polyhedron C d, ‖μ - μStar‖ ≤ ε →
        ‖gradient (isVarObj A b ℙ₀ G ℓ θStar) μ - gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar -
          hessianLin (isVarObj A b ℙ₀ G ℓ θStar) μStar (μ - μStar)‖ ≤ c * ‖μ - μStar‖ ^ 2) ∧
      (∃ ρ : ℝ, 0 < ρ ∧
        (∀ x ∈ activeNullspace A b θStar, ρ * ‖x‖ ^ 2 ≤ ⟪x, hessianLin f θStar x⟫) ∧
        (∀ y ∈ activeNullspace C d μStar,
          ρ * ‖y‖ ^ 2 ≤ ⟪y, hessianLin (isVarObj A b ℙ₀ G ℓ θStar) μStar y⟫)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-! ### 3. Coupled Noise Martingale Difference Sequence and `AssumptionRegIV` -/

section NoiseDefs
variable {Ω : Type*} (A : Mat p s) (b : Fin p → ℝ) (C : Mat q m) (d : Fin q → ℝ)
  (ℙ₀ : Measure (EucV r)) (f : EucV s → ℝ) (G : EucV s → EucV r → EucV s)
  (ℓ : EucV r → EucV m → ℝ) (α_seq : ℕ → ℝ) (X_IS X_nom : ℕ → Ω → EucV r)
  (θ₀ : EucV s) (μ₀ : EucV m)

/-- Martingale difference noise `ξ_k^G = G_k - ∇f(θ_k)` in the optimization block. -/
noncomputable def coupledNoiseG (k : ℕ) (ω : Ω) : EucV s :=
  coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω -
    gradient f (coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω)

theorem coupledNoiseG_def : coupledNoiseG A b C d f G ℓ α_seq X_IS X_nom θ₀ μ₀ = fun k ω ↦
    coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω -
      gradient f (coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) := by rfl

@[local simp] theorem coupledNoiseG_apply (k : ℕ) (ω : Ω) :
    coupledNoiseG A b C d f G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω =
      coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω -
        gradient f (coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) := by rfl

/-- Martingale difference noise `ξ_k^H = H_k - ∇_μ v(θ_k, μ_k)` in the IS block. -/
noncomputable def coupledNoiseH (k : ℕ) (ω : Ω) : EucV m :=
  coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω -
    gradient (isVarObj A b ℙ₀ G ℓ (coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω))
      (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω)

theorem coupledNoiseH_def : coupledNoiseH A b C d ℙ₀ G ℓ α_seq X_IS X_nom θ₀ μ₀ = fun k ω ↦
    coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω -
      gradient (isVarObj A b ℙ₀ G ℓ (coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω))
        (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) := by rfl

@[local simp] theorem coupledNoiseH_apply (k : ℕ) (ω : Ω) :
    coupledNoiseH A b C d ℙ₀ G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω =
      coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω -
        gradient (isVarObj A b ℙ₀ G ℓ (coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω))
          (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) := by rfl

/-- Joint martingale difference noise `ξ_k = (ξ_k^G, ξ_k^H)` in `EucV (s + m)`. -/
noncomputable def coupledNoise (k : ℕ) (ω : Ω) : EucV (s + m) :=
  jointVec (coupledNoiseG A b C d f G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω)
    (coupledNoiseH A b C d ℙ₀ G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω)

theorem coupledNoise_def : coupledNoise A b C d ℙ₀ f G ℓ α_seq X_IS X_nom θ₀ μ₀ = fun k ω ↦
    jointVec (coupledNoiseG A b C d f G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω)
      (coupledNoiseH A b C d ℙ₀ G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) := by rfl

@[local simp] theorem coupledNoise_apply (k : ℕ) (ω : Ω) :
    coupledNoise A b C d ℙ₀ f G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω =
      jointVec (coupledNoiseG A b C d f G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω)
        (coupledNoiseH A b C d ℙ₀ G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) := by rfl

theorem jointFst_coupledNoise (k : ℕ) (ω : Ω) :
    jointFst (coupledNoise A b C d ℙ₀ f G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) =
      coupledNoiseG A b C d f G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω := by
  simp only [coupledNoise_apply, jointFst_jointVec]

theorem jointSnd_coupledNoise (k : ℕ) (ω : Ω) :
    jointSnd (coupledNoise A b C d ℙ₀ f G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) =
      coupledNoiseH A b C d ℙ₀ G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω := by
  simp only [coupledNoise_apply, jointSnd_jointVec]
end NoiseDefs
attribute [local simp] coupledNoiseG_apply coupledNoiseH_apply coupledNoise_apply

/-- Limiting block-diagonal covariance matrix `Σ* = diag(Cov_{ℙ_{μ*}}(G_{μ*}), Cov_{ℙ₀}(H))`. -/
noncomputable def sigmaStarMatrix (A : Mat p s) (b : Fin p → ℝ) (ℙ₀ : Measure (EucV r))
    (ℙ_IS : EucV m → Measure (EucV r)) (G : EucV s → EucV r → EucV s)
    (ℓ : EucV r → EucV m → ℝ) (θStar : EucV s) (μStar : EucV m) : Mat (s + m) (s + m) :=
  blockDiagMatrix (covM ((ℙ_IS μStar).map (paramISStochGrad G ℓ μStar θStar)))
    (covM (ℙ₀.map (isVarStochGrad A b G ℓ θStar μStar)))

theorem sigmaStarMatrix_def (A : Mat p s) (b : Fin p → ℝ) (ℙ₀ : Measure (EucV r))
    (ℙ_IS : EucV m → Measure (EucV r)) (G : EucV s → EucV r → EucV s)
    (ℓ : EucV r → EucV m → ℝ) (θStar : EucV s) (μStar : EucV m) :
    sigmaStarMatrix A b ℙ₀ ℙ_IS G ℓ θStar μStar = blockDiagMatrix
      (covM ((ℙ_IS μStar).map (paramISStochGrad G ℓ μStar θStar)))
      (covM (ℙ₀.map (isVarStochGrad A b G ℓ θStar μStar))) := by rfl

theorem sigmaStarMatrix_apply (A : Mat p s) (b : Fin p → ℝ) (ℙ₀ : Measure (EucV r))
    (ℙ_IS : EucV m → Measure (EucV r)) (G : EucV s → EucV r → EucV s)
    (ℓ : EucV r → EucV m → ℝ) (θStar : EucV s) (μStar : EucV m) (i j : Fin (s + m)) :
    sigmaStarMatrix A b ℙ₀ ℙ_IS G ℓ θStar μStar i j = blockDiagMatrix
      (covM ((ℙ_IS μStar).map (paramISStochGrad G ℓ μStar θStar)))
      (covM (ℙ₀.map (isVarStochGrad A b G ℓ θStar μStar))) i j := by rfl

theorem sigmaStarMatrix_posSemidef {C : Mat q m} {d : Fin q → ℝ} {U_ℳ : Set (EucV m)}
    {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀] {ℙ_IS : EucV m → Measure (EucV r)}
    {A : Mat p s} {b : Fin p → ℝ} {G : EucV s → EucV r → EucV s} {ℓ : EucV r → EucV m → ℝ}
    {θStar : EucV s} {μStar : EucV m} {G_M H_M : ℝ}
    (hF : IsParametricISFamily (polyhedron C d) ℙ₀ ℙ_IS ℓ)
    (hIS : AssumptionIS A b C d U_ℳ ℙ₀ G ℓ θStar μStar G_M H_M)
    (hθStar : θStar ∈ polyhedron A b)
    (hG_meas : Measurable (Function.uncurry G)) (hℓ_meas : Measurable (Function.uncurry ℓ)) :
    (sigmaStarMatrix A b ℙ₀ ℙ_IS G ℓ θStar μStar).PosSemidef := by
  have := hF.isProb μStar hIS.mem_polyhedron
  have := Measure.haveLebesgueDecomposition_of_sigmaFinite ℙ₀ (ℙ_IS μStar)
  have hG_lp : MemLp (paramISStochGrad G ℓ μStar θStar) 2 (ℙ_IS μStar) := by
    rw [memLp_two_iff_integrable_sq_norm (by
      rw [paramISStochGrad_def]
      exact ((hF.measurable_ℓ μStar hIS.mem_polyhedron).smul
        (hG_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)]
    refine ((integrable_rnDeriv_smul_iff (hF.absCont μStar hIS.mem_polyhedron)).mpr
      (hIS.integrable_G_sq θStar hθStar μStar
        (hIS.polyhedron_subset_domain hIS.mem_polyhedron))).congr ?_
    filter_upwards [hF.rnDeriv_ae_eq μStar hIS.mem_polyhedron] with x hx
    rw [smul_eq_mul, hx, paramISStochGrad_apply, norm_smul,
      Real.norm_of_nonneg (hF.nonneg_ℓ x μStar)]; ring
  have hH_lp : MemLp (isVarStochGrad A b G ℓ θStar μStar) 2 ℙ₀ := by
    rw [memLp_two_iff_integrable_sq_norm (by
      rw [show isVarStochGrad A b G ℓ θStar μStar =
          fun x ↦ domISVarStochGrad A b U_ℳ G ℓ ((θStar, μStar), x) from
        funext fun x ↦ (domISVarStochGrad_eq_of_mem
          (hIS.polyhedron_subset_domain hIS.mem_polyhedron) x).symm]
      exact ((measurable_domISVarStochGrad A b hIS.isOpen_domain hG_meas hℓ_meas
        hIS.isClass.differentiableAt).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable),
      show (fun x ↦ ‖isVarStochGrad A b G ℓ θStar μStar x‖ ^ 2) = fun x ↦
        ‖activeProjector A b θStar (G θStar x)‖ ^ 4 * ‖gradient (ℓ x ·) μStar‖ ^ 2 by
      ext x; rw [isVarStochGrad_apply, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]; ring]
    exact hIS.integrable_H_sq θStar hθStar μStar hIS.mem_polyhedron
  rw [sigmaStarMatrix_def, blockDiagMatrix_posSemidef]
  exact ⟨posSemidef_covMatrix_map hG_lp, posSemidef_covMatrix_map hH_lp⟩

private lemma condExp_finset_sum {Ω ι : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup ι] [NormedSpace ℝ ι] [CompleteSpace ι] {κ : Type*} (s : Finset κ)
    {f : κ → Ω → ι} (hf : ∀ i ∈ s, Integrable (f i) P) :
    P[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[P] fun ω ↦ ∑ i ∈ s, (P[f i | m]) ω := by
  classical induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; change P[(0 : Ω → ι) | m] =ᵐ[P] 0; rw [condExp_zero]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [show (fun ω ↦ f i ω + ∑ x ∈ s, f x ω) = f i + fun ω ↦ ∑ x ∈ s, f x ω from rfl]
    filter_upwards [condExp_add (hf i (Finset.mem_insert_self i s))
        (integrable_finsetSum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) m,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)] with ω ha hih
    rw [ha, Pi.add_apply, hih]

private lemma condExp_norm_sub_sq_ae_le {Ω : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] (hm : m ≤ m₀) {d : ℕ} {Y mY : Ω → EucV d} (hY : MemLp Y 2 P)
    (hmY_sm : StronglyMeasurable[m] mY) (hmY_lp : MemLp mY 2 P) (hce : P[Y | m] =ᵐ[P] mY) :
    P[fun ω ↦ ‖Y ω - mY ω‖ ^ 2 | m] ≤ᵐ[P] P[fun ω ↦ ‖Y ω‖ ^ 2 | m] := by
  have hcp {Z : Ω → EucV d} (hZ : MemLp Z 2 P) (i : Fin d) : MemLp (fun ω ↦ Z ω i) 2 P :=
    hZ.of_le_mul (c := 1) ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
      hZ.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ by
        simpa using PiLp.norm_apply_le (Z ω) i)
  have hcoord (i : Fin d) : P[fun ω ↦ mY ω i * Y ω i | m] =ᵐ[P] fun ω ↦ mY ω i ^ 2 := by
    have hpull := condExp_mul_of_stronglyMeasurable_left (m := m)
      ((EuclideanSpace.proj i).continuous.comp_stronglyMeasurable hmY_sm)
      ((hcp hmY_lp i).integrable_mul (hcp hY i)) ((hcp hY i).integrable one_le_two)
    have hce_i : P[fun ω ↦ Y ω i | m] =ᵐ[P] fun ω ↦ mY ω i :=
      ((EuclideanSpace.proj i).comp_condExp_comm (m := m) (hY.integrable one_le_two)).symm.trans
        (hce.mono fun ω hω ↦ congr_arg (fun z : EucV d ↦ z i) hω)
    filter_upwards [hpull, hce_i] with ω hp hci
    change (P[fun ω' ↦ mY ω' i * Y ω' i | m]) ω = mY ω i * (P[fun ω' ↦ Y ω' i | m]) ω at hp
    rw [hp, hci, sq]
  have hfun : (fun ω ↦ ⟪mY ω, Y ω⟫) = fun ω ↦ ∑ i : Fin d, mY ω i * Y ω i := by
    ext ω; simp [PiLp.inner_apply, mul_comm]
  have hinner_int : Integrable (fun ω ↦ ⟪mY ω, Y ω⟫) P := hfun ▸ integrable_finsetSum Finset.univ
    fun i _ ↦ (hcp hmY_lp i).integrable_mul (hcp hY i)
  have hmY_sq_self : P[fun ω ↦ ‖mY ω‖ ^ 2 | m] = fun ω ↦ ‖mY ω‖ ^ 2 :=
    condExp_of_stronglyMeasurable hm (hmY_sm.norm.pow 2) hmY_lp.norm.integrable_sq
  rw [show (fun ω ↦ ‖Y ω - mY ω‖ ^ 2) =
      ((fun ω ↦ ‖Y ω‖ ^ 2) - (2 : ℝ) • fun ω ↦ ⟪mY ω, Y ω⟫) + fun ω ↦ ‖mY ω‖ ^ 2 by
    ext ω; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [norm_sub_sq_real, real_inner_comm]]
  have hsum_ce : P[fun ω ↦ ⟪mY ω, Y ω⟫ | m] =ᵐ[P]
      fun ω ↦ ∑ i ∈ Finset.univ, P[fun ω' ↦ (mY ω').ofLp i * (Y ω').ofLp i | m] ω := by
    rw [hfun]
    exact condExp_finset_sum (m := m) (f := fun i ω ↦ (mY ω).ofLp i * (Y ω).ofLp i)
      Finset.univ fun i _ ↦ (hcp hmY_lp i).integrable_mul (hcp hY i)
  filter_upwards [condExp_add (hY.norm.integrable_sq.sub (hinner_int.smul (2 : ℝ)))
      hmY_lp.norm.integrable_sq m,
    condExp_sub hY.norm.integrable_sq (hinner_int.smul (2 : ℝ)) m,
    condExp_smul (μ := P) (2 : ℝ) (fun ω ↦ ⟪mY ω, Y ω⟫) m,
    hsum_ce, eventually_all.mpr hcoord] with ω ha hs hsm hsum hi
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at ha hs hsm
  rw [ha, hs, hsm, hsum, Finset.sum_congr rfl fun i _ ↦ hi i, congr_fun hmY_sq_self ω,
    ← EuclideanSpace.real_norm_sq_eq]; simp only [smul_eq_mul]; linarith [sq_nonneg ‖mY ω‖]

private lemma condExp_sub_ae_zero {Ω E : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hm : m ≤ m₀) {X Y : Ω → E} (hX : Integrable X P) (hY_sm : StronglyMeasurable[m] Y)
    (hY_int : Integrable Y P) (hce : P[X | m] =ᵐ[P] Y) : P[X - Y | m] =ᵐ[P] 0 := by
  filter_upwards [condExp_sub hX hY_int m, hce] with ω hs h1
  simp only [Pi.sub_apply, Pi.zero_apply] at hs h1 ⊢
  rw [hs, h1, condExp_of_stronglyMeasurable hm hY_sm hY_int, sub_self]

/-- Conditional Lindeberg and predictable covariance convergence assumptions for the coupled noise
array (`arXiv:2504.03560`, Assumption Reg. IV). -/
structure AssumptionRegIV {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (P : Measure Ω) (A : Mat p s) (b : Fin p → ℝ) (C : Mat q m) (d : Fin q → ℝ)
    (ℙ₀ : Measure (EucV r)) (ℙ_IS : EucV m → Measure (EucV r)) (f : EucV s → ℝ)
    (G : EucV s → EucV r → EucV s) (ℓ : EucV r → EucV m → ℝ) (α_seq : ℕ → ℝ)
    (X_IS X_nom : ℕ → Ω → EucV r) (θ₀ : EucV s) (μ₀ : EucV m)
    (θStar : EucV s) (μStar : EucV m) : Prop where
  /-- Conditional Lindeberg condition along every direction `t : EucV (s + m)`. -/
  cond_lindeberg : ∀ t : EucV (s + m), ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
    Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      (P[fun ω' ↦ ⟪t, coupledNoise A b C d ℙ₀ f G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω'⟫ ^ 2 *
        Set.indicator {ω'' | ε * √(n : ℝ) <
          |⟪t, coupledNoise A b C d ℙ₀ f G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω''⟫|} 1 ω' | ℱ k]) ω})
      atTop (𝓝 0)
  /-- Convergence in probability of the average predictable quadratic variation to `tᵀ Σ* t`. -/
  cond_var_limit : ∀ t : EucV (s + m), ∀ δ : ℝ, 0 < δ →
    Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤ |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      (P[fun ω' ↦ ⟪t, coupledNoise A b C d ℙ₀ f G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω'⟫ ^ 2 | ℱ k]) ω -
        (t.ofLp ⬝ᵥ (sigmaStarMatrix A b ℙ₀ ℙ_IS G ℓ θStar μStar) *ᵥ t.ofLp)|})
      atTop (𝓝 0)

theorem assumptionRegIV_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} {A : Mat p s} {b : Fin p → ℝ} {C : Mat q m} {d : Fin q → ℝ}
    {ℙ₀ : Measure (EucV r)} {ℙ_IS : EucV m → Measure (EucV r)} {f : EucV s → ℝ}
    {G : EucV s → EucV r → EucV s} {ℓ : EucV r → EucV m → ℝ} {α_seq : ℕ → ℝ}
    {X_IS X_nom : ℕ → Ω → EucV r} {θ₀ : EucV s} {μ₀ : EucV m}
    {θStar : EucV s} {μStar : EucV m} :
    AssumptionRegIV ℱ P A b C d ℙ₀ ℙ_IS f G ℓ α_seq X_IS X_nom θ₀ μ₀ θStar μStar ↔
      (∀ t : EucV (s + m), ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
        Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          (P[fun ω' ↦ ⟪t, coupledNoise A b C d ℙ₀ f G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω'⟫ ^ 2 *
            Set.indicator {ω'' | ε * √(n : ℝ) <
              |⟪t, coupledNoise A b C d ℙ₀ f G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω''⟫|} 1 ω' |
            ℱ k]) ω}) atTop (𝓝 0)) ∧
      (∀ t : EucV (s + m), ∀ δ : ℝ, 0 < δ →
        Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤ |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          (P[fun ω' ↦ ⟪t, coupledNoise A b C d ℙ₀ f G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω'⟫ ^ 2 |
            ℱ k]) ω -
            (t.ofLp ⬝ᵥ (sigmaStarMatrix A b ℙ₀ ℙ_IS G ℓ θStar μStar) *ᵥ t.ofLp)|})
          atTop (𝓝 0)) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

section CoupledNoise
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P] {A : Mat p s} {b : Fin p → ℝ} {C : Mat q m} {d : Fin q → ℝ}
  {U_ℳ : Set (EucV m)} {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀]
  {ℙ_IS : EucV m → Measure (EucV r)} {f : EucV s → ℝ} {G : EucV s → EucV r → EucV s}
  {ℓ : EucV r → EucV m → ℝ} {θStar : EucV s} {μStar : EucV m} {G_M H_M : ℝ}
  {α_seq : ℕ → ℝ} {X_IS X_nom : ℕ → Ω → EucV r} {θ₀ : EucV s} {μ₀ : EucV m}
  (hF : IsParametricISFamily (polyhedron C d) ℙ₀ ℙ_IS ℓ)
  (hIS : AssumptionIS A b C d U_ℳ ℙ₀ G ℓ θStar μStar G_M H_M)
  (hG_meas : Measurable (Function.uncurry G)) (hℓ_meas : Measurable (Function.uncurry ℓ))
  (hmean : ∀ θ ∈ polyhedron A b, ∫ x, G θ x ∂ℙ₀ = gradient f θ)
  (hθ₀ : θ₀ ∈ polyhedron A b) (hμ₀ : μ₀ ∈ polyhedron C d)
  (hAdapt : IsAdaptiveISSampling ℱ P ℙ₀ ℙ_IS
    (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀) X_IS X_nom)
include hF hIS hG_meas hℓ_meas hmean hθ₀ hμ₀ hAdapt

private lemma coupledNoise_setup :
    let ξG := coupledNoiseG A b C d f G ℓ α_seq X_IS X_nom θ₀ μ₀
    let ξH := coupledNoiseH A b C d ℙ₀ G ℓ α_seq X_IS X_nom θ₀ μ₀
    (∀ k, StronglyMeasurable[ℱ (k + 1)] (ξG k)) ∧
    (∀ k, StronglyMeasurable[ℱ (k + 1)] (ξH k)) ∧
    (∀ k, MemLp (ξG k) 2 P) ∧ (∀ k, MemLp (ξH k) 2 P) ∧
    (∀ k, P[ξG k | ℱ k] =ᵐ[P] 0) ∧ (∀ k, P[ξH k | ℱ k] =ᵐ[P] 0) ∧
    (∀ k, P[fun ω ↦ ‖ξG k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ G_M ^ 2) ∧
    (∀ k, P[fun ω ↦ ‖ξH k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ H_M ^ 2) := by
  dsimp only
  set G_seq := coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  set H_seq := coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  set θ_seq := coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  set μ_seq := coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  set mG : ℕ → Ω → EucV s := fun k ω ↦ gradient f (θ_seq k ω)
  set mH : ℕ → Ω → EucV m := fun k ω ↦ gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω)
  have hsm := fun k ↦ stronglyMeasurable_coupledNDA ℱ A b C d hIS.isOpen_domain
    hIS.polyhedron_subset_domain hG_meas hℓ_meas hIS.isClass.differentiableAt α_seq
    hAdapt.stronglyMeasurable_X_IS hAdapt.stronglyMeasurable_X_nom θ₀ hμ₀ k
  have hmG_sm (k : ℕ) : StronglyMeasurable[ℱ k] (mG k) :=
    ((TauCeti.measurable_gradient f).comp (hsm k).1.measurable).stronglyMeasurable
  have hcG := fun k ↦ condExp_coupledGSeq hF hIS hG_meas hℓ_meas hmean hθ₀ hμ₀ hAdapt k
  have hcG2 := fun k ↦
    condExp_norm_coupledGSeq_sq_le hF hIS hG_meas hℓ_meas hmean hθ₀ hμ₀ hAdapt k
  have hcH := fun k ↦ condExp_coupledHSeq hF hIS hG_meas hℓ_meas hθ₀ hμ₀ hAdapt k
  have hcH2 := fun k ↦ condExp_norm_coupledHSeq_sq_le hF hIS hG_meas hℓ_meas hθ₀ hμ₀ hAdapt k
  have hG_lp (k : ℕ) : MemLp (G_seq k) 2 P := (memLp_two_iff_integrable_sq_norm
    ((hsm k).2.2.1.mono (ℱ.le (k + 1))).aestronglyMeasurable).mpr (hcG2 k).1
  have hH_lp (k : ℕ) : MemLp (H_seq k) 2 P := (memLp_two_iff_integrable_sq_norm
    ((hsm k).2.2.2.mono (ℱ.le (k + 1))).aestronglyMeasurable).mpr (hcH2 k).1
  have hmG_lp (k : ℕ) : MemLp (mG k) 2 P := ((hG_lp k).condExp one_le_two).ae_eq (hcG k).2
  have hmH_lp (k : ℕ) : MemLp (mH k) 2 P := ((hH_lp k).condExp one_le_two).ae_eq (hcH k).2.2
  refine ⟨fun k ↦ (hsm k).2.2.1.sub ((hmG_sm k).mono (ℱ.mono k.le_succ)),
    fun k ↦ (hsm k).2.2.2.sub ((hcH k).2.1.mono (ℱ.mono k.le_succ)),
    fun k ↦ (hG_lp k).sub (hmG_lp k), fun k ↦ (hH_lp k).sub (hmH_lp k),
    fun k ↦ (show coupledNoiseG A b C d f G ℓ α_seq X_IS X_nom θ₀ μ₀ k = G_seq k - mG k from
      funext fun _ ↦ coupledNoiseG_apply ..) ▸ condExp_sub_ae_zero (ℱ.le k) (hcG k).1 (hmG_sm k)
        ((hmG_lp k).integrable one_le_two) (hcG k).2,
    fun k ↦ (show coupledNoiseH A b C d ℙ₀ G ℓ α_seq X_IS X_nom θ₀ μ₀ k = H_seq k - mH k from
      funext fun _ ↦ coupledNoiseH_apply ..) ▸ condExp_sub_ae_zero (ℱ.le k) (hcH k).1 (hcH k).2.1
        ((hmH_lp k).integrable one_le_two) (hcH k).2.2,
    fun k ↦ (condExp_norm_sub_sq_ae_le (ℱ.le k) (hG_lp k) (hmG_sm k) (hmG_lp k) (hcG k).2).trans
      (hcG2 k).2,
    fun k ↦ (condExp_norm_sub_sq_ae_le (ℱ.le k) (hH_lp k) (hcH k).2.1 (hmH_lp k)
      (hcH k).2.2).trans (hcH2 k).2⟩

/-- The joint coupled-NDA noise process `coupledNoise` is an `L²` martingale difference sequence
with uniformly bounded predictable conditional second moments `≤ 2 * (G_M ^ 2 + H_M ^ 2)`. -/
theorem isMartingaleDifference_and_memLp_coupledNoise :
    let ξ := coupledNoise A b C d ℙ₀ f G ℓ α_seq X_IS X_nom θ₀ μ₀
    MeasureTheory.IsMartingaleDifference ξ ℱ P ∧ (∀ k, MemLp (ξ k) 2 P) ∧
      ∀ k, P[fun ω ↦ ‖ξ k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ 2 * (G_M ^ 2 + H_M ^ 2) := by
  dsimp only
  obtain ⟨hξG_sm, hξH_sm, hξG_lp, hξH_lp, hξG_ce, hξH_ce, hξG_b, hξH_b⟩ :=
    coupledNoise_setup hF hIS hG_meas hℓ_meas hmean hθ₀ hμ₀ hAdapt
  set ξG := coupledNoiseG A b C d f G ℓ α_seq X_IS X_nom θ₀ μ₀
  set ξH := coupledNoiseH A b C d ℙ₀ G ℓ α_seq X_IS X_nom θ₀ μ₀
  set ξ := coupledNoise A b C d ℙ₀ f G ℓ α_seq X_IS X_nom θ₀ μ₀
  have hξ_sm (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (ξ k) :=
    continuous_jointVec.comp_stronglyMeasurable ((hξG_sm k).prodMk (hξH_sm k))
  have hξ_lp (k : ℕ) : MemLp (ξ k) 2 P := by
    rw [memLp_two_iff_integrable_sq_norm ((hξ_sm k).mono (ℱ.le (k + 1))).aestronglyMeasurable]
    dsimp only [ξ]; simp_rw [coupledNoise_apply, norm_jointVec_sq]
    exact (hξG_lp k).norm.integrable_sq.add (hξH_lp k).norm.integrable_sq
  have hξ_ce (k : ℕ) : P[ξ k | ℱ k] =ᵐ[P] 0 := by
    let L₁ : EucV s →L[ℝ] EucV (s + m) := ⟨⟨⟨(jointVec · 0), fun _ _ ↦ by
      rw [← jointVec_add, add_zero]⟩, fun _ _ ↦ by rw [← jointVec_smul, smul_zero]; rfl⟩,
      continuous_jointVec.comp (continuous_id.prodMk continuous_const)⟩
    let L₂ : EucV m →L[ℝ] EucV (s + m) := ⟨⟨⟨jointVec 0, fun _ _ ↦ by
      rw [← jointVec_add, add_zero]⟩, fun _ _ ↦ by rw [← jointVec_smul, smul_zero]; rfl⟩,
      continuous_jointVec.comp (continuous_const.prodMk continuous_id)⟩
    rw [show ξ k = (fun ω ↦ L₁ (ξG k ω)) + (fun ω ↦ L₂ (ξH k ω)) by
      ext ω i; dsimp only [ξ, ξG, ξH, L₁, L₂]; simp [coupledNoise_apply, ← jointVec_add]]
    filter_upwards [condExp_add (L₁.integrable_comp ((hξG_lp k).integrable one_le_two))
        (L₂.integrable_comp ((hξH_lp k).integrable one_le_two)) (ℱ k),
      L₁.comp_condExp_comm (m := ℱ k) ((hξG_lp k).integrable one_le_two),
      L₂.comp_condExp_comm (m := ℱ k) ((hξH_lp k).integrable one_le_two),
      hξG_ce k, hξH_ce k] with ω ha hc1 hc2 hz1 hz2
    change (P[(fun ω' ↦ L₁ (ξG k ω')) + (fun ω' ↦ L₂ (ξH k ω')) | ℱ k]) ω = 0
    change L₁ ((P[ξG k | ℱ k]) ω) = (P[fun ω' ↦ L₁ (ξG k ω') | ℱ k]) ω at hc1
    change L₂ ((P[ξH k | ℱ k]) ω) = (P[fun ω' ↦ L₂ (ξH k ω') | ℱ k]) ω at hc2
    simp only [Pi.add_apply, Pi.zero_apply] at ha hz1 hz2
    rw [ha, ← hc1, ← hc2, hz1, hz2, map_zero, map_zero, add_zero]
  refine ⟨isMartingaleDifference_iff.mpr ⟨hξ_sm, fun k ↦ (hξ_lp k).integrable one_le_two, hξ_ce⟩,
    hξ_lp, fun k ↦ ?_⟩
  dsimp only [ξ]; simp_rw [coupledNoise_apply, norm_jointVec_sq]
  filter_upwards [condExp_add (hξG_lp k).norm.integrable_sq (hξH_lp k).norm.integrable_sq (ℱ k),
    hξG_b k, hξH_b k] with ω ha hb1 hb2
  change (P[(fun ω' ↦ ‖ξG k ω'‖ ^ 2) + (fun ω' ↦ ‖ξH k ω'‖ ^ 2) | ℱ k]) ω ≤
    2 * (G_M ^ 2 + H_M ^ 2)
  rw [ha, Pi.add_apply]; linarith [sq_nonneg G_M, sq_nonneg H_M]

/-! ### 4. Decoupled Conditional Variance Equivalence (Remark 5.8) -/

/-- **Remark 5.8**: the joint conditional-variance convergence in `AssumptionRegIV` holds if and
only if the `θ`-block and `μ`-block conditional-variance limits hold separately, since the
conditional cross-covariance vanishes `P`-almost everywhere. -/
theorem assumptionRegIV_condVar_iff_decoupled :
    (∀ t : EucV (s + m), ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤ |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        (P[fun ω' ↦ ⟪t, coupledNoise A b C d ℙ₀ f G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω'⟫ ^ 2 |
          ℱ k]) ω -
          (t.ofLp ⬝ᵥ (sigmaStarMatrix A b ℙ₀ ℙ_IS G ℓ θStar μStar) *ᵥ t.ofLp)|})
        atTop (𝓝 0)) ↔
      (∀ t₁ : EucV s, ∀ δ : ℝ, 0 < δ →
        Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤ |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          (P[fun ω' ↦ ⟪t₁, coupledNoiseG A b C d f G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω'⟫ ^ 2 |
            ℱ k]) ω -
            (t₁.ofLp ⬝ᵥ covM ((ℙ_IS μStar).map (paramISStochGrad G ℓ μStar θStar)) *ᵥ t₁.ofLp)|})
          atTop (𝓝 0)) ∧
      (∀ t₂ : EucV m, ∀ δ : ℝ, 0 < δ →
        Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤ |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          (P[fun ω' ↦ ⟪t₂, coupledNoiseH A b C d ℙ₀ G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω'⟫ ^ 2 |
            ℱ k]) ω -
            (t₂.ofLp ⬝ᵥ covM (ℙ₀.map (isVarStochGrad A b G ℓ θStar μStar)) *ᵥ t₂.ofLp)|})
          atTop (𝓝 0)) := by
  set ξG := coupledNoiseG A b C d f G ℓ α_seq X_IS X_nom θ₀ μ₀
  set ξH := coupledNoiseH A b C d ℙ₀ G ℓ α_seq X_IS X_nom θ₀ μ₀
  set ξ := coupledNoise A b C d ℙ₀ f G ℓ α_seq X_IS X_nom θ₀ μ₀
  set S₁ := covM ((ℙ_IS μStar).map (paramISStochGrad G ℓ μStar θStar))
  set S₂ := covM (ℙ₀.map (isVarStochGrad A b G ℓ θStar μStar))
  set SigmaStar := sigmaStarMatrix A b ℙ₀ ℙ_IS G ℓ θStar μStar
  refine ⟨fun h ↦ ⟨fun t₁ δ hδ ↦ ?_, fun t₂ δ hδ ↦ ?_⟩, fun ⟨h₁, h₂⟩ t δ hδ ↦ ?_⟩
  · have h_eq (k : ℕ) : (fun ω' ↦ ⟪jointVec t₁ 0, ξ k ω'⟫ ^ 2) = fun ω' ↦ ⟪t₁, ξG k ω'⟫ ^ 2 :=
      funext fun ω' ↦ by
        dsimp only [ξ, ξG]; rw [coupledNoise_apply, inner_jointVec, inner_zero_left, add_zero]
    have hq : (jointVec t₁ 0).ofLp ⬝ᵥ SigmaStar *ᵥ (jointVec t₁ 0).ofLp =
        t₁.ofLp ⬝ᵥ S₁ *ᵥ t₁.ofLp := by
      dsimp only [SigmaStar, S₁]
      rw [sigmaStarMatrix_def, dotProduct_mulVec_blockDiagMatrix]; simp
    simpa only [h_eq, hq] using h (jointVec t₁ 0) δ hδ
  · have h_eq (k : ℕ) : (fun ω' ↦ ⟪jointVec 0 t₂, ξ k ω'⟫ ^ 2) = fun ω' ↦ ⟪t₂, ξH k ω'⟫ ^ 2 :=
      funext fun ω' ↦ by
        dsimp only [ξ, ξH]; rw [coupledNoise_apply, inner_jointVec, inner_zero_left, zero_add]
    have hq : (jointVec 0 t₂).ofLp ⬝ᵥ SigmaStar *ᵥ (jointVec 0 t₂).ofLp =
        t₂.ofLp ⬝ᵥ S₂ *ᵥ t₂.ofLp := by
      dsimp only [SigmaStar, S₂]
      rw [sigmaStarMatrix_def, dotProduct_mulVec_blockDiagMatrix]; simp
    simpa only [h_eq, hq] using h (jointVec 0 t₂) δ hδ
  · obtain ⟨_, _, hξG_lp, hξH_lp, _⟩ :=
      coupledNoise_setup hF hIS hG_meas hℓ_meas hmean hθ₀ hμ₀ hAdapt
    set t₁ := jointFst t; set t₂ := jointSnd t
    have hsplit (k : ℕ) : P[fun ω' ↦ ⟪t, ξ k ω'⟫ ^ 2 | ℱ k] =ᵐ[P]
        P[fun ω' ↦ ⟪t₁, ξG k ω'⟫ ^ 2 | ℱ k] + P[fun ω' ↦ ⟪t₂, ξH k ω'⟫ ^ 2 | ℱ k] := by
      have hsq₁ : Integrable (fun ω' ↦ ⟪t₁, ξG k ω'⟫ ^ 2) P := by
        simpa only [Function.comp_apply, innerSL_apply_apply, Real.norm_eq_abs, sq_abs] using
          ((innerSL ℝ t₁).comp_memLp' (hξG_lp k)).norm.integrable_sq
      have hsq₂ : Integrable (fun ω' ↦ ⟪t₂, ξH k ω'⟫ ^ 2) P := by
        simpa only [Function.comp_apply, innerSL_apply_apply, Real.norm_eq_abs, sq_abs] using
          ((innerSL ℝ t₂).comp_memLp' (hξH_lp k)).norm.integrable_sq
      have hcross :=
        condExp_cross_coupledNoise_eq_zero hF hIS hG_meas hℓ_meas hmean hθ₀ hμ₀ hAdapt k t₁ t₂
      change Integrable (fun ω' ↦ ⟪t₁, ξG k ω'⟫ * ⟪t₂, ξH k ω'⟫) P ∧
        P[fun ω' ↦ ⟪t₁, ξG k ω'⟫ * ⟪t₂, ξH k ω'⟫ | ℱ k] =ᵐ[P] 0 at hcross
      rw [show (fun ω' ↦ ⟪t, ξ k ω'⟫ ^ 2) =
          ((fun ω' ↦ ⟪t₁, ξG k ω'⟫ ^ 2) + (2 : ℝ) • fun ω' ↦ ⟪t₁, ξG k ω'⟫ * ⟪t₂, ξH k ω'⟫) +
            fun ω' ↦ ⟪t₂, ξH k ω'⟫ ^ 2 by
        ext ω'; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [← jointVec_jointFst_jointSnd t, show jointFst t = t₁ from rfl,
          show jointSnd t = t₂ from rfl, show ξ k ω' = jointVec (ξG k ω') (ξH k ω') from
            coupledNoise_apply .., inner_jointVec]; ring]
      filter_upwards [condExp_add (hsq₁.add (hcross.1.smul (2 : ℝ))) hsq₂ (ℱ k),
        condExp_add hsq₁ (hcross.1.smul (2 : ℝ)) (ℱ k),
        condExp_smul (μ := P) (2 : ℝ) (fun ω' ↦ ⟪t₁, ξG k ω'⟫ * ⟪t₂, ξH k ω'⟫) (ℱ k),
        hcross.2] with ω ha₁ ha₂ hsm hc
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at ha₁ ha₂ hsm hc ⊢
      rw [ha₁, ha₂, hsm, hc, smul_zero, add_zero]
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ (ENNReal.toReal_mono
      (measure_ne_top P _) (measure_mono_ae ?_)).trans (measureReal_union_le _ _)) (by
        simpa only [add_zero] using
          (h₁ t₁ (δ / 2) (half_pos hδ)).add (h₂ t₂ (δ / 2) (half_pos hδ)))
    filter_upwards [(ae_ball_iff (Finset.range n).countable_toSet).mpr fun k _ ↦ hsplit k]
      with ω hω hset
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hset ⊢
    have hquad : t.ofLp ⬝ᵥ SigmaStar *ᵥ t.ofLp =
        t₁.ofLp ⬝ᵥ S₁ *ᵥ t₁.ofLp + t₂.ofLp ⬝ᵥ S₂ *ᵥ t₂.ofLp := by
      dsimp only [SigmaStar]
      rw [← jointVec_jointFst_jointSnd t, sigmaStarMatrix_def, dotProduct_mulVec_blockDiagMatrix]
    have hsum_split : ∑ k ∈ Finset.range n, (P[fun ω' ↦ ⟪t, ξ k ω'⟫ ^ 2 | ℱ k]) ω =
        ∑ k ∈ Finset.range n, (P[fun ω' ↦ ⟪t₁, ξG k ω'⟫ ^ 2 | ℱ k]) ω +
        ∑ k ∈ Finset.range n, (P[fun ω' ↦ ⟪t₂, ξH k ω'⟫ ^ 2 | ℱ k]) ω := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k hk ↦ by simpa only [Pi.add_apply] using hω k hk
    let a := (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (P[fun ω' ↦ ⟪t₁, ξG k ω'⟫ ^ 2 | ℱ k]) ω
    let b := (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (P[fun ω' ↦ ⟪t₂, ξH k ω'⟫ ^ 2 | ℱ k]) ω
    let c₁ := t₁.ofLp ⬝ᵥ S₁ *ᵥ t₁.ofLp; let c₂ := t₂.ofLp ⬝ᵥ S₂ *ᵥ t₂.ofLp
    rw [hsum_split, hquad, mul_add] at hset
    have htri : |(a + b) - (c₁ + c₂)| ≤ |a - c₁| + |b - c₂| := by
      rw [show (a + b) - (c₁ + c₂) = (a - c₁) + (b - c₂) by ring]; exact abs_add_le _ _
    by_contra hnot; push Not at hnot; linarith [hset, htri]

/-! ### 5. Multivariate Martingale Array CLT for Gradient Errors (Lemma D.2) -/

/-- **Lemma D.2** (`arXiv:2504.03560`): under `IsParametricISFamily`, `AssumptionIS`,
`IsAdaptiveISSampling`, and `AssumptionRegIV`, the scaled noise sum
`(√n)⁻¹ • ∑_{k < n} coupledNoise k` converges in distribution to `N(0, Σ*)`. -/
theorem lemma_CLT_gradient_error
    (hRegIV : AssumptionRegIV ℱ P A b C d ℙ₀ ℙ_IS f G ℓ α_seq X_IS X_nom θ₀ μ₀ θStar μStar) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ •
        ∑ k ∈ Finset.range n, coupledNoise A b C d ℙ₀ f G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω)
      atTop id (fun _ ↦ P)
      (ProbabilityTheory.multivariateGaussian 0
        (sigmaStarMatrix A b ℙ₀ ℙ_IS G ℓ θStar μStar)) := by
  set ξ := coupledNoise A b C d ℙ₀ f G ℓ α_seq X_IS X_nom θ₀ μ₀
  set SigmaStar := sigmaStarMatrix A b ℙ₀ ℙ_IS G ℓ θStar μStar
  obtain ⟨hMD, hLp, _⟩ :=
    isMartingaleDifference_and_memLp_coupledNoise hF hIS hG_meas hℓ_meas hmean hθ₀ hμ₀ hAdapt
  have hSigma_nn (t : EucV (s + m)) : 0 ≤ t.ofLp ⬝ᵥ SigmaStar *ᵥ t.ofLp := by
    by_contra hlt; push Not at hlt
    let δ := -(t.ofLp ⬝ᵥ SigmaStar *ᵥ t.ofLp) / 2
    have hk (k : ℕ) : 0 ≤ᵐ[P] P[fun ω' ↦ ⟪t, ξ k ω'⟫ ^ 2 | ℱ k] :=
      condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hconst (n : ℕ) : P.real {ω | δ ≤ |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        (P[fun ω' ↦ ⟪t, ξ k ω'⟫ ^ 2 | ℱ k]) ω - (t.ofLp ⬝ᵥ SigmaStar *ᵥ t.ofLp)|} = 1 := by
      have hae : ∀ᵐ ω ∂P, δ ≤ |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          (P[fun ω' ↦ ⟪t, ξ k ω'⟫ ^ 2 | ℱ k]) ω - (t.ofLp ⬝ᵥ SigmaStar *ᵥ t.ofLp)| := by
        filter_upwards [(ae_ball_iff (Finset.range n).countable_toSet).mpr fun k _ ↦ hk k]
          with ω hω
        have hV := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg hω)
        exact le_trans (by dsimp only [δ]; linarith) (le_abs_self _)
      rw [measureReal_def, le_antisymm prob_le_one (measure_univ.symm.trans_le
        (measure_mono_ae (hae.mono fun _ h _ ↦ h))), ENNReal.toReal_one]
    exact one_ne_zero (tendsto_const_nhds_iff.mp ((hRegIV.cond_var_limit t δ (by
      dsimp only [δ]; linarith)).congr hconst))
  have hSigma_pos : SigmaStar.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by dsimp only [SigmaStar]
        rw [Matrix.isHermitian_iff_isSymm, sigmaStarMatrix_def, blockDiagMatrix_isSymm]
        exact ⟨Matrix.isHermitian_iff_isSymm.mp (TauCeti.isHermitian_covMatrix _),
          Matrix.isHermitian_iff_isSymm.mp (TauCeti.isHermitian_covMatrix _)⟩,
      fun x ↦ by simpa only [star_trivial] using hSigma_nn (WithLp.toLp 2 x)⟩
  have hX_aem (n : ℕ) : AEMeasurable (fun ω ↦ (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, ξ k ω) P :=
    ((Finset.stronglyMeasurable_fun_sum (Finset.range n) fun k _ ↦
      (hMD.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).const_smul
      (√(n : ℝ))⁻¹).aestronglyMeasurable.aemeasurable
  rw [ProbabilityTheory.tendstoInDistribution_multivariateGaussian_iff hSigma_pos hX_aem
    (ProbabilityTheory.HasLaw.id (μ := ProbabilityTheory.multivariateGaussian 0 SigmaStar))]
  intro t
  let Y (n j : ℕ) (ω : Ω) : ℝ := (√(n : ℝ))⁻¹ * ⟪t, ξ j ω⟫
  let ℱ_arr : ℕ → Filtration ℕ mΩ := fun _ ↦ ℱ; let k_arr : ℕ → ℕ := fun n ↦ n
  have hY : ProbabilityTheory.IsMartingaleDiffArray Y ℱ_arr k_arr (fun _ ↦ P) := by
    refine ProbabilityTheory.isMartingaleDiffArray_iff.mpr fun n j _ ↦ ⟨
      (continuous_const.mul (innerSL ℝ t).continuous).comp_stronglyMeasurable
        (hMD.stronglyMeasurable_succ j), ((innerSL ℝ t).comp_memLp' (hLp j)).const_mul _,
      (((innerSL ℝ t).comp_memLp' (hLp j)).const_mul _).integrable one_le_two, ?_⟩
    filter_upwards [condExp_smul (μ := P) (√(n : ℝ))⁻¹ (fun ω ↦ ⟪t, ξ j ω⟫) (ℱ j),
      (innerSL ℝ t).comp_condExp_comm (m := ℱ j) (hMD.integrable j),
      hMD.condExp_ae_eq_zero j] with ω hsm_ce hc hz
    change (P[(√(n : ℝ))⁻¹ • fun ω' ↦ ⟪t, ξ j ω'⟫ | ℱ j]) ω = 0
    change ⟪t, (P[ξ j | ℱ j]) ω⟫ = (P[fun ω' ↦ ⟪t, ξ j ω'⟫ | ℱ j]) ω at hc
    rw [hsm_ce, Pi.smul_apply, smul_eq_mul, ← hc, hz, Pi.zero_apply, inner_zero_right, mul_zero]
  have hL : ProbabilityTheory.IsCondLindebergArray Y ℱ_arr k_arr (fun _ ↦ P) := by
    refine ProbabilityTheory.isCondLindebergArray_iff.mpr fun ε hε δ hδ ↦
      (hRegIV.cond_lindeberg t ε hε δ hδ).congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn; · simp [k_arr]
    have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
    have hterm (j : ℕ) : (n : ℝ)⁻¹ • P[fun ω' ↦ ⟪t, ξ j ω'⟫ ^ 2 *
          Set.indicator {ω'' | ε * √(n : ℝ) < |⟪t, ξ j ω''⟫|} 1 ω' | ℱ j] =ᵐ[P]
        P[fun ω' ↦ Y n j ω' ^ 2 * Set.indicator {ω'' | ε < |Y n j ω''|} 1 ω' | ℱ j] := by
      rw [show (fun ω' ↦ Y n j ω' ^ 2 * Set.indicator {ω'' | ε < |Y n j ω''|} 1 ω') =
          (n : ℝ)⁻¹ • fun ω' ↦ ⟪t, ξ j ω'⟫ ^ 2 *
            Set.indicator {ω'' | ε * √(n : ℝ) < |⟪t, ξ j ω''⟫|} 1 ω' by
        ext ω'
        have h1 : Y n j ω' ^ 2 = (n : ℝ)⁻¹ * ⟪t, ξ j ω'⟫ ^ 2 := by
          dsimp only [Y]; rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        have hind : {ω'' | ε < |Y n j ω''|} = {ω'' | ε * √(n : ℝ) < |⟪t, ξ j ω''⟫|} :=
          Set.ext fun ω'' ↦ by
            dsimp only [Y, Set.mem_ofPred_eq]
            rw [abs_mul, abs_of_pos (inv_pos.mpr hsq_pos), inv_mul_eq_div, lt_div_iff₀ hsq_pos]
        simp only [Pi.smul_apply, smul_eq_mul, h1, mul_assoc, hind]]
      exact (condExp_smul (n : ℝ)⁻¹ _ (ℱ j)).symm
    refine measureReal_congr ?_
    filter_upwards [(ae_ball_iff (Finset.range n).countable_toSet).mpr fun j _ ↦ hterm j]
      with ω hω
    rw [show (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (P[fun ω' ↦ ⟪t, ξ j ω'⟫ ^ 2 *
          Set.indicator {ω'' | ε * √(n : ℝ) < |⟪t, ξ j ω''⟫|} 1 ω' | ℱ j]) ω =
        ∑ j ∈ Finset.range (k_arr n), (P[fun ω' ↦ Y n j ω' ^ 2 *
          Set.indicator {ω'' | ε < |Y n j ω''|} 1 ω' | ℱ_arr n j]) ω by
      dsimp only [ℱ_arr, k_arr]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by
        simpa only [Pi.smul_apply, smul_eq_mul] using hω j hj]
  let ηSq : ℝ≥0 := ⟨t.ofLp ⬝ᵥ SigmaStar *ᵥ t.ofLp, hSigma_pos.dotProduct_mulVec_nonneg t.ofLp⟩
  have hV : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P.real
      {ω | δ ≤ |ProbabilityTheory.rowPredictableQuadVar Y ℱ_arr k_arr (fun _ ↦ P) n ω -
        (ηSq : ℝ)|}) atTop (𝓝 0) := fun δ hδ ↦
    (hRegIV.cond_var_limit t δ hδ).congr' <| by
      filter_upwards [eventually_ge_atTop 1] with n _
      have hterm (j : ℕ) : P[fun ω' ↦ Y n j ω' ^ 2 | ℱ j] =ᵐ[P]
          (n : ℝ)⁻¹ • P[fun ω' ↦ ⟪t, ξ j ω'⟫ ^ 2 | ℱ j] := by
        rw [show (fun ω' ↦ Y n j ω' ^ 2) = (n : ℝ)⁻¹ • fun ω' ↦ ⟪t, ξ j ω'⟫ ^ 2 by
          ext ω'; simp only [Pi.smul_apply, smul_eq_mul, Y, mul_pow, inv_pow,
            Real.sq_sqrt (Nat.cast_nonneg n)]]
        exact condExp_smul (n : ℝ)⁻¹ _ (ℱ j)
      refine measureReal_congr ?_
      filter_upwards [(ae_ball_iff (Finset.range n).countable_toSet).mpr fun j _ ↦ hterm j]
        with ω hω
      rw [show ProbabilityTheory.rowPredictableQuadVar Y ℱ_arr k_arr (fun _ ↦ P) n ω =
          (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (P[fun ω' ↦ ⟪t, ξ j ω'⟫ ^ 2 | ℱ j]) ω by
        rw [ProbabilityTheory.rowPredictableQuadVar_def, Finset.mul_sum]
        dsimp only [ℱ_arr, k_arr]
        exact Finset.sum_congr rfl fun j hj ↦ by
          simpa only [Pi.smul_apply, smul_eq_mul] using hω j hj]; rfl
  have hclt := (martingale_array_clt_deterministic hY hL hV
    (ProbabilityTheory.HasLaw.id (μ := ProbabilityTheory.gaussianReal 0 ηSq))).1
  rw [inner_zero_left t]
  refine hclt.congr (fun n ↦ EventuallyEq.of_eq (funext fun ω ↦ ?_)) (EventuallyEq.of_eq rfl)
  rw [inner_smul_left, sum_inner, conj_trivial, Finset.mul_sum]
  simp only [Y, real_inner_comm]; rfl
end CoupledNoise

end Papers.arxiv_2504_03560
