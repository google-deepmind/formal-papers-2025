module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Willem van Beek, Victorita Dolean, Ben
   Moseley, "Local Feature Filtering for Scalable and Well-Conditioned Domain-Decomposed Random
   Feature Methods", arXiv:2506.17626 (v2), https://arxiv.org/abs/2506.17626. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17626.ProblemSetup
public import Papers.arxiv_2506_17626.ConditionBound

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.EuclideanLin

/-! # QR-Based Filtered RFM Preconditioner and Least-Squares Solver
Formalization of §§3.1–3.3 of van Beek, Dolean, and Moseley ("Local Feature Filtering for Scalable
and Well-Conditioned Domain-Decomposed Random Feature Methods", `arXiv:2506.17626v2`) under
standard Lean axioms: local `σ`-RRQR filtering and truncation bounds, variable-width filtered
column restrictions and right preconditioner `S⁻¹`, Proposition 3.1 (`M̂ S⁻¹ = Q`) and sparsity
preservation, preconditioned least-squares equivalence and zero-extension optimality, bridge to
`overlapBlockMatrix`, and a concrete rank-deficient overlapping `3 × 4` non-vacuity witness. -/

public section

namespace Papers.arxiv_2506_17626

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Local `σ`-RRQR Filtering -/

section LocalRRQRFiltering
variable {m K r : ℕ}
/-- Retained local subdomain matrix keeping the leading `r` permuted columns of `P * Π`. -/
noncomputable def rrqrRetainedMatrix (hr : r ≤ K) (P : Matrix (Fin m) (Fin K) ℝ)
    (π : Equiv.Perm (Fin K)) : Matrix (Fin m) (Fin r) ℝ :=
  (P * π.permMatrix ℝ).submatrix id (rrqrSplitEquiv hr ∘ Sum.inl)
theorem rrqrRetainedMatrix_def (hr : r ≤ K) (P : Matrix (Fin m) (Fin K) ℝ)
    (π : Equiv.Perm (Fin K)) : rrqrRetainedMatrix hr P π =
      (P * π.permMatrix ℝ).submatrix id (rrqrSplitEquiv hr ∘ Sum.inl) := by rfl
@[simp, grind =] theorem rrqrRetainedMatrix_apply (hr : r ≤ K) (P : Matrix (Fin m) (Fin K) ℝ)
    (π : Equiv.Perm (Fin K)) (i : Fin m) (c : Fin r) :
    rrqrRetainedMatrix hr P π i c = (P * π.permMatrix ℝ) i (rrqrSplitEquiv hr (Sum.inl c)) := by rfl
/-- Explicit column-index formula for `rrqrRetainedMatrix` in terms of `π.symm`. -/
theorem rrqrRetainedMatrix_apply_perm (hr : r ≤ K) (P : Matrix (Fin m) (Fin K) ℝ)
    (π : Equiv.Perm (Fin K)) (i : Fin m) (c : Fin r) :
    rrqrRetainedMatrix hr P π i c = P i (π.symm (rrqrSplitEquiv hr (Sum.inl c))) := by
  rw [rrqrRetainedMatrix_apply]
  change (P i ᵥ* π.permMatrix ℝ) (rrqrSplitEquiv hr (Sum.inl c)) = _
  rw [Matrix.vecMul_permMatrix, Function.comp_apply]
/-- Retained local orthogonal factor `Q.submatrix id (rrqrSplitEquiv hr ∘ Sum.inl)`. -/
def rrqrRetainedQ (hr : r ≤ K) (Q : Matrix (Fin m) (Fin K) ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  Q.submatrix id (rrqrSplitEquiv hr ∘ Sum.inl)
theorem rrqrRetainedQ_def (hr : r ≤ K) (Q : Matrix (Fin m) (Fin K) ℝ) :
    rrqrRetainedQ hr Q = Q.submatrix id (rrqrSplitEquiv hr ∘ Sum.inl) := by rfl
@[simp, grind =] theorem rrqrRetainedQ_apply (hr : r ≤ K) (Q : Matrix (Fin m) (Fin K) ℝ)
    (i : Fin m) (c : Fin r) : rrqrRetainedQ hr Q i c = Q i (rrqrSplitEquiv hr (Sum.inl c)) := by rfl
/-- Full-width rank-`r` truncated RRQR approximation `Q * [R₁₁  R₁₂; 0  0]`. -/
noncomputable def rrqrTruncatedApprox (hr : r ≤ K) (Q : Matrix (Fin m) (Fin K) ℝ)
    (R₁₁ : Matrix (Fin r) (Fin r) ℝ) (R₁₂ : Matrix (Fin r) (Fin (K - r)) ℝ) :
    Matrix (Fin m) (Fin K) ℝ := Q * rrqrUpperBlock hr R₁₁ R₁₂ 0
theorem rrqrTruncatedApprox_def (hr : r ≤ K) (Q : Matrix (Fin m) (Fin K) ℝ)
    (R₁₁ : Matrix (Fin r) (Fin r) ℝ) (R₁₂ : Matrix (Fin r) (Fin (K - r)) ℝ) :
    rrqrTruncatedApprox hr Q R₁₁ R₁₂ = Q * rrqrUpperBlock hr R₁₁ R₁₂ 0 := by rfl
/-- Retaining the leading `r` columns of a unitary-column matrix preserves `IsUnitaryCols`. -/
theorem IsUnitaryCols.rrqrRetainedQ (hr : r ≤ K) {Q : Matrix (Fin m) (Fin K) ℝ}
    (hQ : Q.IsUnitaryCols) : (rrqrRetainedQ hr Q).IsUnitaryCols := by
  have hQtQ : Qᵀ * Q = 1 := by
    rwa [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] at hQ
  rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]; ext a b
  simpa [Matrix.mul_apply, Matrix.one_apply, (rrqrSplitEquiv hr).apply_eq_iff_eq] using
    congrFun (congrFun hQtQ (rrqrSplitEquiv hr (Sum.inl a))) (rrqrSplitEquiv hr (Sum.inl b))
private lemma norm_toEuclideanLin_mul_of_isUnitaryCols {p : ℕ} {Q : Matrix (Fin m) (Fin K) ℝ}
    (hQ : Q.IsUnitaryCols) (B : Matrix (Fin K) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    ‖(Q * B).toEuclideanLin v‖ = ‖B.toEuclideanLin v‖ := by
  have hinner {q : ℕ} (C : Matrix (Fin q) (Fin p) ℝ) :
      ⟪C.toEuclideanLin v, C.toEuclideanLin v⟫_ℝ = ⟪v, (Cᴴ * C).toEuclideanLin v⟫_ℝ := by
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one]
      using C.inner_toEuclideanLin_toEuclideanLin 1 v
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner, hinner,
    hQ.conjTranspose_mul_self_mul B]
private lemma norm_rrqrUpperBlock_zero_toEuclideanLin (hr : r ≤ K)
    (R₂₂ : Matrix (Fin (K - r)) (Fin (K - r)) ℝ) (v : EuclideanSpace ℝ (Fin K)) :
    let v₂ : EuclideanSpace ℝ (Fin (K - r)) :=
      WithLp.toLp 2 fun d ↦ v.ofLp (rrqrSplitEquiv hr (Sum.inr d))
    ‖(rrqrUpperBlock hr (0 : Matrix (Fin r) (Fin r) ℝ) 0 R₂₂).toEuclideanLin v‖ =
      ‖R₂₂.toEuclideanLin v₂‖ ∧ ‖v₂‖ ≤ ‖v‖ := by
  intro v₂; let B := rrqrUpperBlock hr (0 : Matrix (Fin r) (Fin r) ℝ) 0 R₂₂
  have hinl (a : Fin r) : (B *ᵥ v.ofLp) (rrqrSplitEquiv hr (Sum.inl a)) = 0 := by
    rw [Matrix.mulVec, dotProduct, ← (rrqrSplitEquiv hr).sum_comp, Fintype.sum_sum_type]
    simp [B, rrqrUpperBlock_def]
  have hinr (b : Fin (K - r)) :
      (B *ᵥ v.ofLp) (rrqrSplitEquiv hr (Sum.inr b)) = (R₂₂ *ᵥ v₂.ofLp) b := by
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
      ← (rrqrSplitEquiv hr).sum_comp, Fintype.sum_sum_type]; simp [B, rrqrUpperBlock_def, v₂]
  refine ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_,
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_⟩
  · rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← (rrqrSplitEquiv hr).sum_comp, Fintype.sum_sum_type]
    change (∑ a : Fin r, ‖(B *ᵥ v.ofLp) (rrqrSplitEquiv hr (Sum.inl a))‖ ^ 2) +
      (∑ b : Fin (K - r), ‖(B *ᵥ v.ofLp) (rrqrSplitEquiv hr (Sum.inr b))‖ ^ 2) = _
    simp [hinl, hinr]
  · rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← (rrqrSplitEquiv hr).sum_comp, Fintype.sum_sum_type]
    have h0 : 0 ≤ ∑ a : Fin r, ‖v.ofLp (rrqrSplitEquiv hr (Sum.inl a))‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact le_add_of_nonneg_left h0
section GivenRRQR
variable {hr : r ≤ K} {P : Matrix (Fin m) (Fin K) ℝ} {σ : ℝ} {π : Equiv.Perm (Fin K)}
  {Q : Matrix (Fin m) (Fin K) ℝ} {R₁₁ : Matrix (Fin r) (Fin r) ℝ}
  {R₁₂ : Matrix (Fin r) (Fin (K - r)) ℝ} {R₂₂ : Matrix (Fin (K - r)) (Fin (K - r)) ℝ}
/-- Under `IsSigmaRRQR`, the retained local matrix factors as `M̂_j = Q̂_j * R₁₁`. -/
theorem rrqrRetainedMatrix_eq_mul (h : IsSigmaRRQR hr P σ π Q R₁₁ R₁₂ R₂₂) :
    rrqrRetainedMatrix hr P π = rrqrRetainedQ hr Q * R₁₁ := by
  have hEq := ((isSigmaRRQR_iff _ _ _ _ _ _ _ _).mp h).2.2.2.2.2; ext i c
  rw [rrqrRetainedMatrix_apply, hEq, Matrix.mul_apply, Matrix.mul_apply,
    ← (rrqrSplitEquiv hr).sum_comp, Fintype.sum_sum_type]
  have hright : ∑ b : Fin (K - r), Q i (rrqrSplitEquiv hr (Sum.inr b)) *
      rrqrUpperBlock hr R₁₁ R₁₂ R₂₂ (rrqrSplitEquiv hr (Sum.inr b))
        (rrqrSplitEquiv hr (Sum.inl c)) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ by simp [rrqrUpperBlock_def]
  rw [hright, add_zero]; exact Finset.sum_congr rfl fun a _ ↦ by simp [rrqrUpperBlock_def]
/-- Under `IsSigmaRRQR`, the retained factor `rrqrRetainedQ hr Q` has orthonormal columns. -/
theorem rrqrRetainedQ_isUnitaryCols (h : IsSigmaRRQR hr P σ π Q R₁₁ R₁₂ R₂₂) :
    (rrqrRetainedQ hr Q).IsUnitaryCols :=
  IsUnitaryCols.rrqrRetainedQ hr ((isSigmaRRQR_iff _ _ _ _ _ _ _ _).mp h).1
/-- Spectral `ℓ₂` operator-norm truncation bound: discarding `R₂₂` perturbs `P * Π` by `≤ σ`. -/
theorem rrqr_truncation_l2_opNorm_le (h : IsSigmaRRQR hr P σ π Q R₁₁ R₁₂ R₂₂) :
    ‖P * π.permMatrix ℝ - rrqrTruncatedApprox hr Q R₁₁ R₁₂‖ ≤ σ := by
  obtain ⟨hQ, _, _, _, hR₂₂, hEq⟩ := (isSigmaRRQR_iff _ _ _ _ _ _ _ _).mp h
  have hDiff : P * π.permMatrix ℝ - rrqrTruncatedApprox hr Q R₁₁ R₁₂ =
      Q * rrqrUpperBlock hr 0 0 R₂₂ := by
    rw [hEq, rrqrTruncatedApprox_def, ← Matrix.mul_sub]; refine congrArg (Q * ·) ?_
    ext a b; simp only [rrqrUpperBlock_def, Matrix.sub_apply, Matrix.submatrix_apply]
    rcases (rrqrSplitEquiv hr).symm a with i | i <;>
      rcases (rrqrSplitEquiv hr).symm b with j | j <;> simp
  rw [hDiff, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg R₂₂).trans hR₂₂) fun v ↦ ?_
  change ‖(Q * rrqrUpperBlock hr 0 0 R₂₂).toEuclideanLin v‖ ≤ σ * ‖v‖
  rw [norm_toEuclideanLin_mul_of_isUnitaryCols hQ]
  obtain ⟨hEqNorm, hv₂⟩ := norm_rrqrUpperBlock_zero_toEuclideanLin hr R₂₂ v; rw [hEqNorm]
  calc ‖R₂₂.toEuclideanLin _‖
      ≤ ‖R₂₂‖ * ‖WithLp.toLp 2 fun d ↦ v.ofLp (rrqrSplitEquiv hr (Sum.inr d))‖ :=
        R₂₂.l2_opNorm_mulVec _
    _ ≤ σ * ‖v‖ := mul_le_mul hR₂₂ hv₂ (norm_nonneg _) ((norm_nonneg R₂₂).trans hR₂₂)
end GivenRRQR
/-- Relative RRQR threshold `σ_rel * |R₁₁ 0 0|` scaled by the leading diagonal entry of `R₁₁`. -/
def relativeRRQRThreshold (σ_rel : ℝ) (R₁₁ : Matrix (Fin r) (Fin r) ℝ) (hr : 0 < r) : ℝ :=
  σ_rel * |R₁₁ ⟨0, hr⟩ ⟨0, hr⟩|
theorem relativeRRQRThreshold_def (σ_rel : ℝ) (R₁₁ : Matrix (Fin r) (Fin r) ℝ) (hr : 0 < r) :
    relativeRRQRThreshold σ_rel R₁₁ hr = σ_rel * |R₁₁ ⟨0, hr⟩ ⟨0, hr⟩| := by rfl
/-- Strict positivity of `relativeRRQRThreshold` for invertible upper-triangular `R₁₁`. -/
theorem relativeRRQRThreshold_pos {σ_rel : ℝ} {R₁₁ : Matrix (Fin r) (Fin r) ℝ} (hr : 0 < r)
    (hσ : 0 < σ_rel) (hTri : R₁₁.IsUpperTriangular) (hUnit : IsUnit R₁₁) :
    0 < relativeRRQRThreshold σ_rel R₁₁ hr := by
  rw [relativeRRQRThreshold_def]
  have hdet : R₁₁.det ≠ 0 := (R₁₁.isUnit_iff_isUnit_det.mp hUnit).ne_zero
  exact mul_pos hσ (abs_pos.mpr ((hTri.det_ne_zero_iff.mp hdet) ⟨0, hr⟩))
end LocalRRQRFiltering

/-! ### 2. Variable-Width Filtered Column Restrictions and Preconditioner Assembly -/

section PreconditionerAssembly
section ColRestrict
variable {J : ℕ} (r : Fin J → ℕ)
/-- Variable-width column-block selection matrix `Ŵ_j` onto subdomain `j`'s retained block. -/
def filteredColRestrict (j : Fin J) : Matrix (Fin (r j)) (Σ i : Fin J, Fin (r i)) ℝ :=
  Matrix.of fun c ic ↦ if h : ic.1 = j then (if h ▸ ic.2 = c then 1 else 0) else 0
theorem filteredColRestrict_def (j : Fin J) : filteredColRestrict r j =
    Matrix.of fun c ic ↦ if h : ic.1 = j then (if h ▸ ic.2 = c then 1 else 0) else 0 := by rfl
@[simp, grind =] theorem filteredColRestrict_apply_same (j : Fin J) (c c' : Fin (r j)) :
    filteredColRestrict r j c ⟨j, c'⟩ = if c' = c then 1 else 0 := by simp [filteredColRestrict_def]
@[simp, grind =] theorem filteredColRestrict_apply_ne {j i : Fin J} (h : i ≠ j) (c : Fin (r j))
    (c' : Fin (r i)) : filteredColRestrict r j c ⟨i, c'⟩ = 0 := by simp [filteredColRestrict_def, h]
@[simp, grind =] theorem filteredColRestrict_mul_transpose_self (j : Fin J) :
    filteredColRestrict r j * (filteredColRestrict r j)ᵀ = 1 := by
  ext c₁ c₂; rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single j]
  · simp [Matrix.one_apply, eq_comm]
  · exact fun i _ hij ↦ Finset.sum_eq_zero fun c _ ↦ by simp [hij]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm
theorem filteredColRestrict_mul_transpose_of_ne {j i : Fin J} (h : j ≠ i) :
    filteredColRestrict r j * (filteredColRestrict r i)ᵀ = 0 := by
  ext c₁ c₂; rw [Matrix.mul_apply, Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hkj : k = j <;> simp_all
/-- Orthogonality of filtered column-block selection matrices: `Ŵ_j * Ŵ_iᵀ = δ_{j,i} I_{r_j}`. -/
theorem filteredColRestrict_mul_transpose (j i : Fin J) :
    filteredColRestrict r j * (filteredColRestrict r i)ᵀ = if h : j = i then h ▸ 1 else 0 := by
  by_cases h : j = i
  · subst h; simp
  · simp [h, filteredColRestrict_mul_transpose_of_ne r h]
/-- Partition of the filtered identity: `∑ j, Ŵ_jᵀ * Ŵ_j = I`. -/
theorem sum_transpose_mul_filteredColRestrict :
    ∑ j : Fin J, (filteredColRestrict r j)ᵀ * filteredColRestrict r j = 1 := by
  ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩; rw [Matrix.sum_apply, Finset.sum_eq_single i₁]
  · by_cases hi : i₂ = i₁
    · subst hi; simp [Matrix.mul_apply, Matrix.one_apply]
    · simp [Matrix.mul_apply, hi, Ne.symm hi]
  · exact fun j _ hj ↦ by simp [Matrix.mul_apply, hj.symm]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm
@[simp, grind =] theorem filteredColRestrict_mulVec (j : Fin J)
    (y : (Σ i : Fin J, Fin (r i)) → ℝ) (c : Fin (r j)) :
    (filteredColRestrict r j *ᵥ y) c = y ⟨j, c⟩ := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single j]
  · simp
  · exact fun i _ hij ↦ Finset.sum_eq_zero fun c' _ ↦ by simp [hij]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm
@[simp, grind =] theorem filteredColRestrict_transpose_mulVec_same (j : Fin J)
    (u : Fin (r j) → ℝ) (c : Fin (r j)) : ((filteredColRestrict r j)ᵀ *ᵥ u) ⟨j, c⟩ = u c := by
  simp [Matrix.mulVec, dotProduct]
@[simp, grind =] theorem filteredColRestrict_transpose_mulVec_ne {j i : Fin J} (h : i ≠ j)
    (u : Fin (r j) → ℝ) (c : Fin (r i)) : ((filteredColRestrict r j)ᵀ *ᵥ u) ⟨i, c⟩ = 0 := by
  simp [Matrix.mulVec, dotProduct, h]
private lemma mul_filteredColRestrict_mul_sum {α : Type*} (A : ∀ j : Fin J, Matrix α (Fin (r j)) ℝ)
    (B : ∀ j : Fin J, Matrix (Fin (r j)) (Fin (r j)) ℝ) (j : Fin J) :
    (A j * filteredColRestrict r j) *
      (∑ i : Fin J, (filteredColRestrict r i)ᵀ * B i * filteredColRestrict r i) =
    A j * B j * filteredColRestrict r j := by
  rw [Matrix.mul_sum, Finset.sum_eq_single j]
  · calc A j * filteredColRestrict r j *
          ((filteredColRestrict r j)ᵀ * B j * filteredColRestrict r j)
        = A j * (filteredColRestrict r j * (filteredColRestrict r j)ᵀ) * B j *
            filteredColRestrict r j := by simp only [Matrix.mul_assoc]
      _ = A j * B j * filteredColRestrict r j := by simp
  · intro i _ hij
    calc A j * filteredColRestrict r j *
          ((filteredColRestrict r i)ᵀ * B i * filteredColRestrict r i)
        = A j * (filteredColRestrict r j * (filteredColRestrict r i)ᵀ) * B i *
            filteredColRestrict r i := by simp only [Matrix.mul_assoc]
      _ = 0 := by simp [filteredColRestrict_mul_transpose_of_ne r (Ne.symm hij)]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm
/-- Block-diagonal filtered right preconditioner `S = ∑ j, Ŵ_jᵀ * R̂_j * Ŵ_j`. -/
def filteredPrecond (Rhat : ∀ j : Fin J, Matrix (Fin (r j)) (Fin (r j)) ℝ) :
    Matrix (Σ j : Fin J, Fin (r j)) (Σ j : Fin J, Fin (r j)) ℝ :=
  ∑ j : Fin J, (filteredColRestrict r j)ᵀ * Rhat j * filteredColRestrict r j
theorem filteredPrecond_def (Rhat : ∀ j : Fin J, Matrix (Fin (r j)) (Fin (r j)) ℝ) :
    filteredPrecond r Rhat =
      ∑ j : Fin J, (filteredColRestrict r j)ᵀ * Rhat j * filteredColRestrict r j := by rfl
/-- Block-diagonal filtered right preconditioner inverse `S⁻¹ = ∑ j, Ŵ_jᵀ * R̂_j⁻¹ * Ŵ_j`. -/
noncomputable def filteredPrecondInv (Rhat : ∀ j : Fin J, Matrix (Fin (r j)) (Fin (r j)) ℝ) :
    Matrix (Σ j : Fin J, Fin (r j)) (Σ j : Fin J, Fin (r j)) ℝ :=
  ∑ j : Fin J, (filteredColRestrict r j)ᵀ * (Rhat j)⁻¹ * filteredColRestrict r j
theorem filteredPrecondInv_def (Rhat : ∀ j : Fin J, Matrix (Fin (r j)) (Fin (r j)) ℝ) :
    filteredPrecondInv r Rhat =
      ∑ j : Fin J, (filteredColRestrict r j)ᵀ * (Rhat j)⁻¹ * filteredColRestrict r j := by rfl
/-- Right-inverse identity `S * S⁻¹ = 1` when all local triangular factors `Rhat j` are units. -/
theorem filteredPrecond_mul_inv {Rhat : ∀ j : Fin J, Matrix (Fin (r j)) (Fin (r j)) ℝ}
    (hUnit : ∀ j : Fin J, IsUnit (Rhat j)) :
    filteredPrecond r Rhat * filteredPrecondInv r Rhat = 1 := by
  rw [filteredPrecond_def, filteredPrecondInv_def, Matrix.sum_mul]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (sum_transpose_mul_filteredColRestrict r)
  rw [mul_filteredColRestrict_mul_sum r (fun i ↦ (filteredColRestrict r i)ᵀ * Rhat i)
    (fun i ↦ (Rhat i)⁻¹) j, Matrix.mul_assoc (filteredColRestrict r j)ᵀ,
    Matrix.mul_nonsing_inv _ ((Rhat j).isUnit_iff_isUnit_det.mp (hUnit j)), Matrix.mul_one]
/-- Left-inverse identity `S⁻¹ * S = 1` when all local triangular factors `Rhat j` are units. -/
theorem filteredPrecondInv_mul_self {Rhat : ∀ j : Fin J, Matrix (Fin (r j)) (Fin (r j)) ℝ}
    (hUnit : ∀ j : Fin J, IsUnit (Rhat j)) :
    filteredPrecondInv r Rhat * filteredPrecond r Rhat = 1 := by
  rw [filteredPrecondInv_def, filteredPrecond_def, Matrix.sum_mul]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (sum_transpose_mul_filteredColRestrict r)
  rw [mul_filteredColRestrict_mul_sum r (fun i ↦ (filteredColRestrict r i)ᵀ * (Rhat i)⁻¹)
    Rhat j, Matrix.mul_assoc (filteredColRestrict r j)ᵀ,
    Matrix.nonsing_inv_mul _ ((Rhat j).isUnit_iff_isUnit_det.mp (hUnit j)), Matrix.mul_one]
theorem isUnit_filteredPrecond {Rhat : ∀ j : Fin J, Matrix (Fin (r j)) (Fin (r j)) ℝ}
    (hUnit : ∀ j : Fin J, IsUnit (Rhat j)) : IsUnit (filteredPrecond r Rhat) :=
  isUnit_iff_exists_inv.mpr ⟨_, filteredPrecond_mul_inv r hUnit⟩
theorem isUnit_filteredPrecondInv {Rhat : ∀ j : Fin J, Matrix (Fin (r j)) (Fin (r j)) ℝ}
    (hUnit : ∀ j : Fin J, IsUnit (Rhat j)) : IsUnit (filteredPrecondInv r Rhat) :=
  isUnit_iff_exists_inv.mpr ⟨_, filteredPrecondInv_mul_self r hUnit⟩
/-- Nonsingular matrix inverse of `filteredPrecond r Rhat` equals `filteredPrecondInv r Rhat`. -/
theorem filteredPrecond_inv_eq {Rhat : ∀ j : Fin J, Matrix (Fin (r j)) (Fin (r j)) ℝ}
    (hUnit : ∀ j : Fin J, IsUnit (Rhat j)) :
    (filteredPrecond r Rhat)⁻¹ = filteredPrecondInv r Rhat :=
  Matrix.inv_eq_right_inv (filteredPrecond_mul_inv r hUnit)
/-- Applying `filteredPrecondInv` decouples into subdomain solves `(Rhat j)⁻¹ *ᵥ y_j`. -/
theorem filteredPrecondInv_mulVec_apply (Rhat : ∀ j : Fin J, Matrix (Fin (r j)) (Fin (r j)) ℝ)
    (y : (Σ j : Fin J, Fin (r j)) → ℝ) (j : Fin J) (c : Fin (r j)) :
    (filteredPrecondInv r Rhat *ᵥ y) ⟨j, c⟩ = ((Rhat j)⁻¹ *ᵥ fun c' ↦ y ⟨j, c'⟩) c := by
  rw [filteredPrecondInv_def, Matrix.sum_mulVec, Finset.sum_apply, Finset.sum_eq_single j]
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simp [show (filteredColRestrict r j *ᵥ y) = fun c' ↦ y ⟨j, c'⟩ from
      funext fun c' ↦ filteredColRestrict_mulVec r j y c']
  · intro i _ hij; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact filteredColRestrict_transpose_mulVec_ne r (Ne.symm hij) _ c
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm
end ColRestrict
/-- Explicit upper-triangular back-substitution formula for `a = R⁻¹ *ᵥ y`. -/
theorem upperTriangular_inv_mulVec_apply {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hTri : R.IsUpperTriangular) (hUnit : IsUnit R) (y : Fin n → ℝ) (c : Fin n) :
    let a := R⁻¹ *ᵥ y
    R c c ≠ 0 ∧ a c = (y c - ∑ k ∈ Finset.univ.filter (c < ·), R c k * a k) / R c c := by
  intro a
  have hRcc : R c c ≠ 0 := (hTri.det_ne_zero_iff.mp (R.isUnit_iff_isUnit_det.mp hUnit).ne_zero) c
  have hy : y c = ∑ k : Fin n, R c k * a k := by
    have hRa : R *ᵥ a = y := by
      rw [show a = R⁻¹ *ᵥ y from rfl, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (R.isUnit_iff_isUnit_det.mp hUnit), Matrix.one_mulVec]
    simpa [Matrix.mulVec, dotProduct] using (congrFun hRa c).symm
  have hsplit : (∑ k : Fin n, R c k * a k) =
      R c c * a c + ∑ k ∈ Finset.univ.filter (c < ·), R c k * a k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
    refine congrArg (R c c * a c + ·) (Finset.sum_subset ?_ ?_).symm
    · exact fun k hk ↦ Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hk).2.ne', Finset.mem_univ k⟩
    · intro k hk hnot; rw [hTri ?_, zero_mul]
      rcases lt_trichotomy k c with hlt | rfl | hgt
      · exact hlt
      · exact absurd rfl (Finset.mem_erase.mp hk).1
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt⟩) hnot
  exact ⟨hRcc, (eq_div_iff hRcc).mpr (by linarith)⟩
/-- Blockwise back-substitution recurrence for `filteredPrecondInv r Rhat *ᵥ y` on subdomain `j`. -/
theorem filteredPrecondInv_backSubstitution {J : ℕ} (r : Fin J → ℕ)
    {Rhat : ∀ j : Fin J, Matrix (Fin (r j)) (Fin (r j)) ℝ} (j : Fin J)
    (hTri : (Rhat j).IsUpperTriangular) (hUnit : IsUnit (Rhat j))
    (y : (Σ i : Fin J, Fin (r i)) → ℝ) (c : Fin (r j)) :
    let y_j : Fin (r j) → ℝ := fun c' ↦ y ⟨j, c'⟩; let ahat_j := (Rhat j)⁻¹ *ᵥ y_j
    Rhat j c c ≠ 0 ∧ (filteredPrecondInv r Rhat *ᵥ y) ⟨j, c⟩ = ahat_j c ∧
      ahat_j c =
        (y_j c - ∑ k ∈ Finset.univ.filter (c < ·), Rhat j c k * ahat_j k) / Rhat j c c := by
  intro y_j ahat_j; obtain ⟨hRcc, hback⟩ := upperTriangular_inv_mulVec_apply hTri hUnit y_j c
  exact ⟨hRcc, filteredPrecondInv_mulVec_apply r Rhat y j c, hback⟩
section GlobalAssembly
variable {J : ℕ} {r : Fin J → ℕ} {row : Type*} {row_loc : Fin J → Type*}
  [∀ j, Fintype (row_loc j)] (V : ∀ j : Fin J, Matrix (row_loc j) row ℝ)
  (Qhat : ∀ j : Fin J, Matrix (row_loc j) (Fin (r j)) ℝ)
  (Rhat : ∀ j : Fin J, Matrix (Fin (r j)) (Fin (r j)) ℝ)
/-- Assembled global filtered matrix `M̂ = ∑ j, V_jᵀ * (Q̂_j * R̂_j) * Ŵ_j`. -/
def globalFilteredMatrix : Matrix row (Σ j : Fin J, Fin (r j)) ℝ :=
  ∑ j : Fin J, (V j)ᵀ * (Qhat j * Rhat j) * filteredColRestrict r j
theorem globalFilteredMatrix_def : globalFilteredMatrix V Qhat Rhat =
    ∑ j : Fin J, (V j)ᵀ * (Qhat j * Rhat j) * filteredColRestrict r j := by rfl
/-- Right-preconditioned global orthogonal matrix `Q = ∑ j, V_jᵀ * Q̂_j * Ŵ_j`. -/
def globalPreconditionedMatrix : Matrix row (Σ j : Fin J, Fin (r j)) ℝ :=
  ∑ j : Fin J, (V j)ᵀ * Qhat j * filteredColRestrict r j
theorem globalPreconditionedMatrix_def : globalPreconditionedMatrix V Qhat =
    ∑ j : Fin J, (V j)ᵀ * Qhat j * filteredColRestrict r j := by rfl
/-- Right-multiplying `globalFilteredMatrix` by `filteredPrecondInv` cancels all local
upper-triangular factors `Rhat j`, yielding `globalPreconditionedMatrix`. -/
theorem globalFilteredMatrix_mul_precondInv (hUnit : ∀ j : Fin J, IsUnit (Rhat j)) :
    globalFilteredMatrix V Qhat Rhat * filteredPrecondInv r Rhat =
      globalPreconditionedMatrix V Qhat := by
  rw [globalFilteredMatrix_def, filteredPrecondInv_def, globalPreconditionedMatrix_def,
    Matrix.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_filteredColRestrict_mul_sum r (fun i ↦ (V i)ᵀ * (Qhat i * Rhat i)) (fun i ↦ (Rhat i)⁻¹) j]
  simp only [Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Rhat j).isUnit_iff_isUnit_det.mp (hUnit j)), Matrix.mul_one]
end GlobalAssembly
/-- Sparsity preservation of `globalPreconditionedMatrix`: column block `j` vanishes outside
`I j`. -/
theorem globalPreconditionedMatrix_eq_zero_of_notMem {J : ℕ} {r : Fin J → ℕ} {row : Type*}
    [DecidableEq row] (I : Fin J → Finset row) (Qhat : ∀ j : Fin J, Matrix (I j) (Fin (r j)) ℝ)
    {j : Fin J} {r₀ : row} (hr₀ : r₀ ∉ I j) (c : Fin (r j)) :
    globalPreconditionedMatrix (fun i ↦ rowSubsetRestrict (I i)) Qhat r₀ ⟨j, c⟩ = 0 := by
  rw [globalPreconditionedMatrix_def, Matrix.sum_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single c]
    · simp only [filteredColRestrict_apply_same, ↓reduceIte, mul_one, Matrix.mul_apply,
        Matrix.transpose_apply, rowSubsetRestrict_apply]
      exact Finset.sum_eq_zero fun x _ ↦ by simp [show x.1 ≠ r₀ from fun h ↦ hr₀ (h ▸ x.2)]
    · exact fun c' _ hc' ↦ by simp [hc'.symm]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  · exact fun i _ hij ↦ by simp [Matrix.mul_apply, Ne.symm hij]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm
/-- Sparsity preservation of `globalFilteredMatrix`: column block `j` vanishes outside `I j`. -/
theorem globalFilteredMatrix_eq_zero_of_notMem {J : ℕ} {r : Fin J → ℕ} {row : Type*}
    [DecidableEq row] (I : Fin J → Finset row) (Qhat : ∀ j : Fin J, Matrix (I j) (Fin (r j)) ℝ)
    (Rhat : ∀ j : Fin J, Matrix (Fin (r j)) (Fin (r j)) ℝ) {j : Fin J} {r₀ : row} (hr₀ : r₀ ∉ I j)
    (c : Fin (r j)) :
    globalFilteredMatrix (fun i ↦ rowSubsetRestrict (I i)) Qhat Rhat r₀ ⟨j, c⟩ = 0 :=
  globalPreconditionedMatrix_eq_zero_of_notMem I (fun i ↦ Qhat i * Rhat i) hr₀ c
end PreconditionerAssembly

/-! ### 3. Preconditioned Least-Squares Solver and Zero-Padding Extension -/

section LeastSquaresAndZeroExtension
/-- Action of `(Mhat * filteredPrecondInv r Rhat)` on `EuclideanSpace`. -/
theorem toEuclideanLin_mul_filteredPrecondInv {J : ℕ} {r : Fin J → ℕ} {row : Type*}
    (Mhat : Matrix row (Σ j : Fin J, Fin (r j)) ℝ)
    (Rhat : ∀ j : Fin J, Matrix (Fin (r j)) (Fin (r j)) ℝ)
    (y : EuclideanSpace ℝ (Σ j : Fin J, Fin (r j))) :
    (Mhat * filteredPrecondInv r Rhat).toEuclideanLin y =
      Mhat.toEuclideanLin ((filteredPrecondInv r Rhat).toEuclideanLin y) :=
  WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec y.ofLp Mhat (filteredPrecondInv r Rhat)).symm
/-- Equivalence between `min_y ‖M̂ S⁻¹ y - h‖` and `min_{â} ‖M̂ â - h‖` via `â = S⁻¹ y`. -/
theorem isLeastSquaresSol_preconditioned_iff {J : ℕ} {r : Fin J → ℕ} {row : Type*} [Fintype row]
    (Mhat : Matrix row (Σ j : Fin J, Fin (r j)) ℝ)
    (Rhat : ∀ j : Fin J, Matrix (Fin (r j)) (Fin (r j)) ℝ) (hUnit : ∀ j : Fin J, IsUnit (Rhat j))
    (h : EuclideanSpace ℝ row) (y : EuclideanSpace ℝ (Σ j : Fin J, Fin (r j))) :
    (Mhat * filteredPrecondInv r Rhat).IsLeastSquaresSol h y ↔
      Mhat.IsLeastSquaresSol h ((filteredPrecondInv r Rhat).toEuclideanLin y) := by
  rw [Matrix.isLeastSquaresSol_iff, Matrix.isLeastSquaresSol_iff]
  refine ⟨fun hy w ↦ ?_, fun ha z ↦ ?_⟩
  · let z := (filteredPrecond r Rhat).toEuclideanLin w
    have hz : (filteredPrecondInv r Rhat).toEuclideanLin z = w := by
      apply WithLp.ofLp_injective 2
      change filteredPrecondInv r Rhat *ᵥ (filteredPrecond r Rhat *ᵥ w.ofLp) = w.ofLp
      rw [Matrix.mulVec_mulVec, filteredPrecondInv_mul_self r hUnit, Matrix.one_mulVec]
    have hle := hy z
    rwa [toEuclideanLin_mul_filteredPrecondInv, toEuclideanLin_mul_filteredPrecondInv, hz] at hle
  · rw [toEuclideanLin_mul_filteredPrecondInv, toEuclideanLin_mul_filteredPrecondInv]; exact ha _
/-- Preconditioned least-squares equivalence specialized to `globalPreconditionedMatrix`. -/
theorem isLeastSquaresSol_globalPreconditionedMatrix_iff {J : ℕ} {r : Fin J → ℕ} {row : Type*}
    [Fintype row] {row_loc : Fin J → Type*} [∀ j, Fintype (row_loc j)]
    (V : ∀ j : Fin J, Matrix (row_loc j) row ℝ)
    (Qhat : ∀ j : Fin J, Matrix (row_loc j) (Fin (r j)) ℝ)
    (Rhat : ∀ j : Fin J, Matrix (Fin (r j)) (Fin (r j)) ℝ) (hUnit : ∀ j : Fin J, IsUnit (Rhat j))
    (h : EuclideanSpace ℝ row) (y : EuclideanSpace ℝ (Σ j : Fin J, Fin (r j))) :
    (globalPreconditionedMatrix V Qhat).IsLeastSquaresSol h y ↔
      (globalFilteredMatrix V Qhat Rhat).IsLeastSquaresSol h
        ((filteredPrecondInv r Rhat).toEuclideanLin y) := by
  rw [← globalFilteredMatrix_mul_precondInv V Qhat Rhat hUnit]
  exact isLeastSquaresSol_preconditioned_iff (globalFilteredMatrix V Qhat Rhat) Rhat hUnit h y
/-- Local zero-extension from retained dominant columns `Fin r₀` back to `Fin K` along `π₀`. -/
def localZeroExtend {r₀ K : ℕ} (hr₀ : r₀ ≤ K) (π₀ : Equiv.Perm (Fin K)) (u : Fin r₀ → ℝ) :
    Fin K → ℝ :=
  fun k ↦ match (rrqrSplitEquiv hr₀).symm (π₀ k) with | Sum.inl c => u c | Sum.inr _ => 0
theorem localZeroExtend_def {r₀ K : ℕ} (hr₀ : r₀ ≤ K) (π₀ : Equiv.Perm (Fin K)) (u : Fin r₀ → ℝ) :
    localZeroExtend hr₀ π₀ u =
      fun k ↦ match (rrqrSplitEquiv hr₀).symm (π₀ k) with | Sum.inl c => u c | Sum.inr _ => 0 := by
  rfl
@[simp, grind =] theorem localZeroExtend_dominant {r₀ K : ℕ} (hr₀ : r₀ ≤ K)
    (π₀ : Equiv.Perm (Fin K)) (u : Fin r₀ → ℝ) (c : Fin r₀) :
    localZeroExtend hr₀ π₀ u (π₀.symm (rrqrSplitEquiv hr₀ (Sum.inl c))) = u c := by
  simp [localZeroExtend_def]
@[simp, grind =] theorem localZeroExtend_discarded {r₀ K : ℕ} (hr₀ : r₀ ≤ K)
    (π₀ : Equiv.Perm (Fin K)) (u : Fin r₀ → ℝ) (d : Fin (K - r₀)) :
    localZeroExtend hr₀ π₀ u (π₀.symm (rrqrSplitEquiv hr₀ (Sum.inr d))) = 0 := by
  simp [localZeroExtend_def]
section ZeroExtendGlobal
variable {J K : ℕ} {r : Fin J → ℕ} (hr : ∀ j : Fin J, r j ≤ K) (π : Fin J → Equiv.Perm (Fin K))
/-- Global zero-padding extension from `(Σ j : Fin J, Fin (r j))` to `Fin (J * K)`. -/
def zeroExtendFiltered (ahat : (Σ j : Fin J, Fin (r j)) → ℝ) : Fin (J * K) → ℝ :=
  fun ℓ ↦ let jk := (globalNeuronEquiv J K).symm ℓ
    localZeroExtend (hr jk.1) (π jk.1) (fun c ↦ ahat ⟨jk.1, c⟩) jk.2
theorem zeroExtendFiltered_def (ahat : (Σ j : Fin J, Fin (r j)) → ℝ) :
    zeroExtendFiltered hr π ahat = fun ℓ ↦ let jk := (globalNeuronEquiv J K).symm ℓ
      localZeroExtend (hr jk.1) (π jk.1) (fun c ↦ ahat ⟨jk.1, c⟩) jk.2 := by rfl
@[simp, grind =] theorem zeroExtendFiltered_apply_equiv (ahat : (Σ j : Fin J, Fin (r j)) → ℝ)
    (j : Fin J) (k : Fin K) : zeroExtendFiltered hr π ahat (globalNeuronEquiv J K (j, k)) =
      localZeroExtend (hr j) (π j) (fun c ↦ ahat ⟨j, c⟩) k := by
  rw [zeroExtendFiltered_def]; dsimp only; rw [(globalNeuronEquiv J K).symm_apply_apply]
theorem zeroExtendFiltered_dominant (ahat : (Σ j : Fin J, Fin (r j)) → ℝ) (j : Fin J)
    (c : Fin (r j)) : zeroExtendFiltered hr π ahat
      (globalNeuronEquiv J K (j, (π j).symm (rrqrSplitEquiv (hr j) (Sum.inl c)))) = ahat ⟨j, c⟩ :=
  by simp
theorem zeroExtendFiltered_discarded (ahat : (Σ j : Fin J, Fin (r j)) → ℝ) (j : Fin J)
    (d : Fin (K - r j)) : zeroExtendFiltered hr π ahat
      (globalNeuronEquiv J K (j, (π j).symm (rrqrSplitEquiv (hr j) (Sum.inr d)))) = 0 := by simp
/-- `EuclideanSpace` zero-padding embedding from `(Σ j : Fin J, Fin (r j))` to `Fin (J * K)`. -/
noncomputable def zeroExtendFilteredLp (ahat : EuclideanSpace ℝ (Σ j : Fin J, Fin (r j))) :
    EuclideanSpace ℝ (Fin (J * K)) := WithLp.toLp 2 (zeroExtendFiltered hr π ahat.ofLp)
theorem zeroExtendFilteredLp_def (ahat : EuclideanSpace ℝ (Σ j : Fin J, Fin (r j))) :
    zeroExtendFilteredLp hr π ahat = WithLp.toLp 2 (zeroExtendFiltered hr π ahat.ofLp) := by rfl
@[simp, grind =] theorem zeroExtendFilteredLp_apply
    (ahat : EuclideanSpace ℝ (Σ j : Fin J, Fin (r j))) (ℓ : Fin (J * K)) :
    (zeroExtendFilteredLp hr π ahat).ofLp ℓ = zeroExtendFiltered hr π ahat.ofLp ℓ := by rfl
end ZeroExtendGlobal
/-- Multiplying `P` by `localZeroExtend hr₀ π₀ u` equals `rrqrRetainedMatrix hr₀ P π₀ *ᵥ u`. -/
theorem mulVec_localZeroExtend {m K r₀ : ℕ} (hr₀ : r₀ ≤ K) (P : Matrix (Fin m) (Fin K) ℝ)
    (π₀ : Equiv.Perm (Fin K)) (u : Fin r₀ → ℝ) :
    P *ᵥ localZeroExtend hr₀ π₀ u = rrqrRetainedMatrix hr₀ P π₀ *ᵥ u := by
  ext i; rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
    ← ((rrqrSplitEquiv hr₀).trans π₀.symm).sum_comp, Fintype.sum_sum_type]
  simp only [Equiv.trans_apply, localZeroExtend_dominant, localZeroExtend_discarded, mul_zero,
    Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [rrqrRetainedMatrix_apply_perm]
private lemma rowSubsetRestrict_transpose_mul_eq_reindexed {row : Type*} [DecidableEq row]
    {I_j : Finset row} {m_j p : ℕ} (e : I_j ≃ Fin m_j) (B : Matrix I_j (Fin p) ℝ) :
    (rowSubsetRestrict I_j)ᵀ * B =
      ((rowSubsetRestrict I_j).submatrix e.symm id)ᵀ * B.submatrix e.symm id := by
  ext r₀ c; rw [Matrix.mul_apply, Matrix.mul_apply, ← e.symm.sum_comp]; rfl
private lemma colBlockRestrict_mulVec_apply {J K : ℕ} (j : Fin J) (v : Fin (J * K) → ℝ)
    (k : Fin K) : (colBlockRestrict J K j *ᵥ v) k = v (globalNeuronEquiv J K (j, k)) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (globalNeuronEquiv J K (j, k))]
  · simp
  · exact fun ℓ _ hℓ ↦ by simp [hℓ]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm
section DomainDecompFiltered
variable {row : Type*} [Fintype row] [DecidableEq row] {J K : ℕ}
  {I : Fin J → Finset row} {M : Matrix row (Fin (J * K)) ℝ}
  {m r : Fin J → ℕ} (e_row : ∀ j : Fin J, I j ≃ Fin (m j)) (hr : ∀ j : Fin J, r j ≤ K)
  {σ : Fin J → ℝ} {π : Fin J → Equiv.Perm (Fin K)} {Q : ∀ j : Fin J, Matrix (Fin (m j)) (Fin K) ℝ}
  {R₁₁ : ∀ j : Fin J, Matrix (Fin (r j)) (Fin (r j)) ℝ}
  {R₁₂ : ∀ j : Fin J, Matrix (Fin (r j)) (Fin (K - r j)) ℝ}
  {R₂₂ : ∀ j : Fin J, Matrix (Fin (K - r j)) (Fin (K - r j)) ℝ}
/-- Under domain decomposition and local `σ`-RRQR factorizations, multiplying `M` by
`zeroExtendFiltered hr π ahat` equals `globalFilteredMatrix *ᵥ ahat`. -/
theorem mulVec_zeroExtendFiltered_eq
    (hDecomp : M = ∑ j : Fin J,
      (rowSubsetRestrict (I j))ᵀ * localSubdomainMatrix I M j * colBlockRestrict J K j)
    (hRRQR : ∀ j : Fin J, IsSigmaRRQR (hr j)
      ((localSubdomainMatrix I M j).submatrix (e_row j).symm id)
      (σ j) (π j) (Q j) (R₁₁ j) (R₁₂ j) (R₂₂ j)) (ahat : (Σ j : Fin J, Fin (r j)) → ℝ) :
    let V_row := fun j : Fin J ↦ (rowSubsetRestrict (I j)).submatrix (e_row j).symm id
    M *ᵥ zeroExtendFiltered hr π ahat =
      globalFilteredMatrix V_row (fun j ↦ rrqrRetainedQ (hr j) (Q j)) R₁₁ *ᵥ ahat := by
  intro V_row; rw [hDecomp, globalFilteredMatrix_def, Matrix.sum_mulVec, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rowSubsetRestrict_transpose_mul_eq_reindexed (e_row j) (localSubdomainMatrix I M j),
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  refine congrArg ((V_row j)ᵀ *ᵥ ·) ?_
  have hcol : colBlockRestrict J K j *ᵥ zeroExtendFiltered hr π ahat =
      localZeroExtend (hr j) (π j) (fun c ↦ ahat ⟨j, c⟩) :=
    funext fun k ↦ by rw [colBlockRestrict_mulVec_apply, zeroExtendFiltered_apply_equiv]
  have hfcol : filteredColRestrict r j *ᵥ ahat = fun c ↦ ahat ⟨j, c⟩ :=
    funext fun c ↦ filteredColRestrict_mulVec r j ahat c
  rw [hcol, mulVec_localZeroExtend, rrqrRetainedMatrix_eq_mul (hRRQR j), hfcol]
/-- Exact global-to-preconditioned residual identity on `EuclideanSpace` for `â = S⁻¹ y`. -/
theorem norm_toEuclideanLin_zeroExtendFilteredLp_sub_eq
    (hDecomp : M = ∑ j : Fin J,
      (rowSubsetRestrict (I j))ᵀ * localSubdomainMatrix I M j * colBlockRestrict J K j)
    (hRRQR : ∀ j : Fin J, IsSigmaRRQR (hr j)
      ((localSubdomainMatrix I M j).submatrix (e_row j).symm id)
      (σ j) (π j) (Q j) (R₁₁ j) (R₁₂ j) (R₂₂ j))
    (h : EuclideanSpace ℝ row) (y : EuclideanSpace ℝ (Σ j : Fin J, Fin (r j))) :
    let V_row := fun j : Fin J ↦ (rowSubsetRestrict (I j)).submatrix (e_row j).symm id
    let ahat := (filteredPrecondInv r R₁₁).toEuclideanLin y
    ‖M.toEuclideanLin (zeroExtendFilteredLp hr π ahat) - h‖ =
      ‖(globalPreconditionedMatrix V_row (fun j ↦ rrqrRetainedQ (hr j) (Q j))).toEuclideanLin y -
        h‖ := by
  intro V_row ahat
  have hUnit : ∀ j : Fin J, IsUnit (R₁₁ j) :=
    fun j ↦ ((isSigmaRRQR_iff _ _ _ _ _ _ _ _).mp (hRRQR j)).2.2.1
  refine congrArg (‖· - h‖) (WithLp.ofLp_injective 2 ?_)
  change M *ᵥ zeroExtendFiltered hr π (filteredPrecondInv r R₁₁ *ᵥ y.ofLp) =
    globalPreconditionedMatrix V_row (fun j ↦ rrqrRetainedQ (hr j) (Q j)) *ᵥ y.ofLp
  rw [mulVec_zeroExtendFiltered_eq e_row hr hDecomp hRRQR, Matrix.mulVec_mulVec,
    globalFilteredMatrix_mul_precondInv V_row _ R₁₁ hUnit]
/-- Exact unfiltered global least-squares optimality when all trailing blocks vanish
(`R₂₂ j = 0`). -/
theorem isLeastSquaresSol_zeroExtendFilteredLp_of_r22_eq_zero
    (hDecomp : M = ∑ j : Fin J,
      (rowSubsetRestrict (I j))ᵀ * localSubdomainMatrix I M j * colBlockRestrict J K j)
    (hRRQR : ∀ j : Fin J, IsSigmaRRQR (hr j)
      ((localSubdomainMatrix I M j).submatrix (e_row j).symm id)
      (σ j) (π j) (Q j) (R₁₁ j) (R₁₂ j) (R₂₂ j))
    (hZero : ∀ j : Fin J, R₂₂ j = 0) (h : EuclideanSpace ℝ row)
    {y : EuclideanSpace ℝ (Σ j : Fin J, Fin (r j))}
    (hy : (globalPreconditionedMatrix
      (fun j : Fin J ↦ (rowSubsetRestrict (I j)).submatrix (e_row j).symm id)
      (fun j ↦ rrqrRetainedQ (hr j) (Q j))).IsLeastSquaresSol h y) :
    M.IsLeastSquaresSol h
      (zeroExtendFilteredLp hr π ((filteredPrecondInv r R₁₁).toEuclideanLin y)) := by
  let V_row := fun j : Fin J ↦ (rowSubsetRestrict (I j)).submatrix (e_row j).symm id
  let Q_glob := globalPreconditionedMatrix V_row (fun j ↦ rrqrRetainedQ (hr j) (Q j))
  rw [Matrix.isLeastSquaresSol_iff] at hy ⊢; intro b
  rw [norm_toEuclideanLin_zeroExtendFilteredLp_sub_eq e_row hr hDecomp hRRQR h y]
  let b_loc : ∀ j : Fin J, Fin K → ℝ := fun j ↦ colBlockRestrict J K j *ᵥ b.ofLp
  let w : ∀ j : Fin J, Fin K → ℝ := fun j t ↦ b_loc j ((π j).symm t)
  let z_loc : ∀ j : Fin J, Fin (r j) → ℝ := fun j ↦
    R₁₁ j *ᵥ (fun c ↦ w j (rrqrSplitEquiv (hr j) (Sum.inl c))) +
      R₁₂ j *ᵥ (fun d ↦ w j (rrqrSplitEquiv (hr j) (Sum.inr d)))
  let z : EuclideanSpace ℝ (Σ j : Fin J, Fin (r j)) := WithLp.toLp 2 fun jc ↦ z_loc jc.1 jc.2
  have hcolspace : M.toEuclideanLin b = Q_glob.toEuclideanLin z := by
    apply WithLp.ofLp_injective 2; change M *ᵥ b.ofLp = Q_glob *ᵥ z.ofLp; dsimp only [Q_glob]
    rw [hDecomp, globalPreconditionedMatrix_def, Matrix.sum_mulVec, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let P_j := (localSubdomainMatrix I M j).submatrix (e_row j).symm id
    rw [rowSubsetRestrict_transpose_mul_eq_reindexed (e_row j) (localSubdomainMatrix I M j),
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    refine congrArg ((V_row j)ᵀ *ᵥ ·) ?_
    have hPb : P_j *ᵥ b_loc j = (P_j * (π j).permMatrix ℝ) *ᵥ w j := by
      ext s; rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← (π j).symm.sum_comp]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      change _ = (P_j s ᵥ* (π j).permMatrix ℝ) t * w j t
      rw [Matrix.vecMul_permMatrix, Function.comp_apply]
    rw [hPb, ((isSigmaRRQR_iff _ _ _ _ _ _ _ _).mp (hRRQR j)).2.2.2.2.2, hZero j,
      ← Matrix.mulVec_mulVec]
    have hR : rrqrUpperBlock (hr j) (R₁₁ j) (R₁₂ j) 0 *ᵥ w j = fun t ↦
        match (rrqrSplitEquiv (hr j)).symm t with | Sum.inl c => z_loc j c | Sum.inr _ => 0 := by
      ext t
      rw [Matrix.mulVec, dotProduct, ← (rrqrSplitEquiv (hr j)).sum_comp, Fintype.sum_sum_type]
      rcases ht : (rrqrSplitEquiv (hr j)).symm t with c | d
      · rw [(rrqrSplitEquiv (hr j)).symm_apply_eq.mp ht]
        simp [rrqrUpperBlock_def, z_loc, Matrix.mulVec, dotProduct]
      · rw [(rrqrSplitEquiv (hr j)).symm_apply_eq.mp ht]; simp [rrqrUpperBlock_def]
    rw [hR, show filteredColRestrict r j *ᵥ z.ofLp = z_loc j from
      funext fun c ↦ filteredColRestrict_mulVec r j z.ofLp c]; ext s
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
      ← (rrqrSplitEquiv (hr j)).sum_comp, Fintype.sum_sum_type]; simp
  rw [hcolspace]; exact hy z
end DomainDecompFiltered
end LeastSquaresAndZeroExtension

/-! ### 4. Bridge to `overlapBlockMatrix` and Concrete Non-Vacuity Witness -/

section OverlapBridgeAndWitness
/-- Canonical equivalence between `Fin J × Fin K_filt` and `Σ _ : Fin J, Fin K_filt`. -/
def uniformSigmaEquiv (J K_filt : ℕ) : Fin J × Fin K_filt ≃ Σ _ : Fin J, Fin K_filt :=
  ⟨fun jc ↦ ⟨jc.1, jc.2⟩, fun ic ↦ (ic.1, ic.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem uniformSigmaEquiv_apply (J K_filt : ℕ) (jc : Fin J × Fin K_filt) :
    uniformSigmaEquiv J K_filt jc = ⟨jc.1, jc.2⟩ := by rfl
@[simp, grind =] theorem uniformSigmaEquiv_symm_apply (J K_filt : ℕ)
    (ic : Σ _ : Fin J, Fin K_filt) : (uniformSigmaEquiv J K_filt).symm ic = (ic.1, ic.2) := by rfl
/-- Reindexing `globalPreconditionedMatrix V Qhat` along `uniformSigmaEquiv` under uniform
retained rank yields `overlapBlockMatrix`. -/
theorem globalPreconditionedMatrix_submatrix_uniformSigmaEquiv {J K_filt N : ℕ}
    {row_loc : Fin J → Type*} [∀ j, Fintype (row_loc j)]
    (V : ∀ j : Fin J, Matrix (row_loc j) (Fin N) ℝ)
    (Qhat : ∀ j : Fin J, Matrix (row_loc j) (Fin K_filt) ℝ) :
    (globalPreconditionedMatrix V Qhat).submatrix id (uniformSigmaEquiv J K_filt) =
      overlapBlockMatrix (fun j ↦ (V j)ᵀ * Qhat j) := by
  ext n ⟨j, c⟩; rw [Matrix.submatrix_apply, id_eq, uniformSigmaEquiv_apply,
    globalPreconditionedMatrix_def, Matrix.sum_apply, Finset.sum_eq_single j,
    overlapBlockMatrix_apply]
  · simp [Matrix.mul_apply]
  · exact fun i _ hij ↦ by simp [Matrix.mul_apply, Ne.symm hij]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm
/-- Orthonormal column lift: `V_j * V_jᵀ = 1` and `Qhat_j.IsUnitaryCols` imply
`(V_jᵀ * Qhat_j).IsUnitaryCols`. -/
theorem isUnitaryCols_transpose_mul_of_mul_transpose_eq_one {row row_loc : Type*} [Fintype row]
    [Fintype row_loc] [DecidableEq row_loc] {K_filt : ℕ} (V_j : Matrix row_loc row ℝ)
    (Qhat_j : Matrix row_loc (Fin K_filt) ℝ) (hV : V_j * V_jᵀ = 1) (hQ : Qhat_j.IsUnitaryCols) :
    (V_jᵀ * Qhat_j).IsUnitaryCols := by
  have hQtQ : Qhat_jᵀ * Qhat_j = 1 := by
    rwa [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] at hQ
  rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
  calc (V_jᵀ * Qhat_j)ᵀ * (V_jᵀ * Qhat_j)
      = Qhat_jᵀ * (V_j * V_jᵀ) * Qhat_j := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = 1 := by rw [hV, Matrix.mul_one, hQtQ]
/-- Reindexing `rowSubsetRestrict I_j` along `e : I_j ≃ Fin m_j` preserves `V_j * V_jᵀ = 1`. -/
theorem rowSubsetRestrict_submatrix_mul_transpose {row : Type*} [Fintype row] [DecidableEq row]
    {I_j : Finset row} {m_j : ℕ} (e : I_j ≃ Fin m_j) :
    let V_j := (rowSubsetRestrict I_j).submatrix e.symm id; V_j * V_jᵀ = 1 := by
  intro V_j; ext s₁ s₂
  have h := congrFun (congrFun (rowSubsetRestrict_mul_transpose I_j) (e.symm s₁)) (e.symm s₂)
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [V_j, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.transpose_apply,
    Matrix.one_apply, ← e.symm.apply_eq_iff_eq]; exact h
/-- Disjoint subdomain row sets have orthogonal row-restriction matrices. -/
theorem rowSubsetRestrict_mul_transpose_of_disjoint {row : Type*} [Fintype row] [DecidableEq row]
    {J : ℕ} (I : Fin J → Finset row) {i j : Fin J} (hDisj : Disjoint (I i) (I j)) :
    rowSubsetRestrict (I i) * (rowSubsetRestrict (I j))ᵀ = 0 := by
  ext r_i r_j; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun r₀ _ ↦ ?_
  by_cases h1 : r_i.1 = r₀
  · simp [rowSubsetRestrict_apply, h1, show r_j.1 ≠ r₀ from fun h2 ↦
      Finset.disjoint_left.mp hDisj r_i.2 (h1.trans h2.symm ▸ r_j.2)]
  · simp [rowSubsetRestrict_apply, h1]
/-- Lifted local matrices supported on disjoint subdomain row sets are mutually orthogonal. -/
theorem liftedQ_transpose_mul_eq_zero_of_disjoint {J N : ℕ} {r : Fin J → ℕ}
    (I : Fin J → Finset (Fin N)) (Qhat : ∀ j : Fin J, Matrix (I j) (Fin (r j)) ℝ)
    {i j : Fin J} (hDisj : Disjoint (I i) (I j)) :
    ((rowSubsetRestrict (I i))ᵀ * Qhat i)ᵀ * ((rowSubsetRestrict (I j))ᵀ * Qhat j) = 0 := by
  calc ((rowSubsetRestrict (I i))ᵀ * Qhat i)ᵀ * ((rowSubsetRestrict (I j))ᵀ * Qhat j)
      = (Qhat i)ᵀ * (rowSubsetRestrict (I i) * (rowSubsetRestrict (I j))ᵀ) * Qhat j := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = 0 := by simp [rowSubsetRestrict_mul_transpose_of_disjoint I hDisj]
/-- Explicit entry formula for `localSubdomainMatrix I M j`. -/
@[simp, grind =] theorem localSubdomainMatrix_apply {row : Type*} [Fintype row] [DecidableEq row]
    {J K : ℕ} (I : Fin J → Finset row) (M : Matrix row (Fin (J * K)) ℝ)
    (j : Fin J) (x : I j) (k : Fin K) :
    localSubdomainMatrix I M j x k = M x.1 (globalNeuronEquiv J K (j, k)) := by
  rw [localSubdomainMatrix_def, Matrix.mul_apply,
    Finset.sum_eq_single (globalNeuronEquiv J K (j, k))]
  · simp only [Matrix.transpose_apply, colBlockRestrict_apply, ↓reduceIte, mul_one]
    rw [Matrix.mul_apply, Finset.sum_eq_single x.1]
    · simp
    · exact fun r₀ _ hr₀ ↦ by simp [Ne.symm hr₀]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  · exact fun ℓ _ hℓ ↦ by simp [hℓ]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm
/-- Two-element finset reindexing `{a, b} ≃ Fin 2` for `a ≠ b`. -/
def finsetPairEquiv {α : Type*} [DecidableEq α] (a b : α) (hab : a ≠ b) :
    ({a, b} : Finset α) ≃ Fin 2 where
  toFun x := if x.1 = a then 0 else 1
  invFun s := if s = 0 then ⟨a, by simp⟩ else ⟨b, by simp⟩
  left_inv := by
    rintro ⟨x, hx⟩; rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [hab.symm]
  right_inv := by intro s; fin_cases s <;> simp [hab.symm]
@[simp, grind =] theorem finsetPairEquiv_symm_zero {α : Type*} [DecidableEq α] (a b : α)
    (hab : a ≠ b) : (finsetPairEquiv a b hab).symm 0 = ⟨a, by simp⟩ := by rfl
@[simp, grind =] theorem finsetPairEquiv_symm_one {α : Type*} [DecidableEq α] (a b : α)
    (hab : a ≠ b) : (finsetPairEquiv a b hab).symm 1 = ⟨b, by simp⟩ := by rfl
private lemma globalNeuronEquiv_two_two (j k : Fin 2) :
    globalNeuronEquiv 2 2 (j, k) = ⟨2 * j.1 + k.1, by omega⟩ :=
  Fin.ext (globalNeuronEquiv_val 2 2 j k)
private lemma rrqrSplitEquiv_one_two_inl {h : 1 ≤ 2} :
    rrqrSplitEquiv h (Sum.inl 0) = 0 := Fin.ext (rrqrSplitEquiv_inl_val h 0)
private lemma rrqrSplitEquiv_one_two_inr {h : 1 ≤ 2} :
    rrqrSplitEquiv h (Sum.inr 0) = 1 := Fin.ext (rrqrSplitEquiv_inr_val h 0)
private lemma rrqrSplitEquiv_one_two_symm_zero {h : 1 ≤ 2} :
    (rrqrSplitEquiv h).symm 0 = Sum.inl 0 :=
  ((rrqrSplitEquiv h).symm_apply_eq).mpr rrqrSplitEquiv_one_two_inl.symm
private lemma rrqrSplitEquiv_one_two_symm_one {h : 1 ≤ 2} :
    (rrqrSplitEquiv h).symm 1 = Sum.inr 0 :=
  ((rrqrSplitEquiv h).symm_apply_eq).mpr rrqrSplitEquiv_one_two_inr.symm
/-- Concrete non-vacuity witness at `J = 2`, `N = 3`, `K = 2`, `K_filt = 1` instantiating an
explicit rank-deficient `3 × 4` overlapping domain-decomposed matrix `M` (`I 0 = {0, 1}`,
`I 1 = {1, 2}`), explicit rational `IsSigmaRRQR` factorizations, `globalFilteredMatrix`,
`filteredPrecondInv`, preconditioner cancellation, least-squares optimality, and condition bound
`≤ 7`. -/
theorem rrqr_preconditioner_nonvacuity_witness :
    let M : Matrix (Fin 3) (Fin (2 * 2)) ℝ := !![(6 : ℝ), 3, 0, 0; 8, 4, 6, 3; 0, 0, 8, 4]
    let I : Fin 2 → Finset (Fin 3) := fun j ↦ if j = 0 then {0, 1} else {1, 2}
    let hr : ∀ _ : Fin 2, 1 ≤ 2 := fun _ ↦ (by decide); let π : Fin 2 → Equiv.Perm (Fin 2) := 1
    let e_row : ∀ j : Fin 2, I j ≃ Fin 2 := fun j ↦ match j with
      | ⟨0, _⟩ => finsetPairEquiv 0 1 (by decide) | ⟨1, _⟩ => finsetPairEquiv 1 2 (by decide)
    let V_row : Fin 2 → Matrix (Fin 2) (Fin 3) ℝ :=
      fun j ↦ (rowSubsetRestrict (I j)).submatrix (e_row j).symm id
    let Q_loc : Matrix (Fin 2) (Fin 2) ℝ := !![(3 / 5 : ℝ), -4 / 5; 4 / 5, 3 / 5]
    let R₁₁ : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![(10 : ℝ)]
    let R₁₂ : Fin 2 → Matrix (Fin 1) (Fin (2 - 1)) ℝ := fun _ ↦ !![(5 : ℝ)]
    let R₂₂ : Fin 2 → Matrix (Fin (2 - 1)) (Fin (2 - 1)) ℝ := fun _ ↦ 0
    let Qhat : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun j ↦ rrqrRetainedQ (hr j) Q_loc
    let Mhat := globalFilteredMatrix V_row Qhat R₁₁; let Sinv := filteredPrecondInv (fun _ ↦ 1) R₁₁
    let Qglob := globalPreconditionedMatrix V_row Qhat
    let y : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1) := WithLp.toLp 2 fun _ ↦ 5
    let h : EuclideanSpace ℝ (Fin 3) := Qglob.toEuclideanLin y
    M.rank < 4 ∧ (M = ∑ j : Fin 2,
      (rowSubsetRestrict (I j))ᵀ * localSubdomainMatrix I M j * colBlockRestrict 2 2 j) ∧
    (∀ j : Fin 2, IsSigmaRRQR (hr j) ((localSubdomainMatrix I M j).submatrix (e_row j).symm id)
        0 (π j) Q_loc (R₁₁ j) (R₁₂ j) (R₂₂ j)) ∧ Mhat * Sinv = Qglob ∧
    (Qglob.IsLeastSquaresSol h y ↔ Mhat.IsLeastSquaresSol h (Sinv.toEuclideanLin y)) ∧
    M.IsLeastSquaresSol h (zeroExtendFilteredLp hr π (Sinv.toEuclideanLin y)) ∧
    Qglob.submatrix id (uniformSigmaEquiv 2 1) =
      overlapBlockMatrix (fun j ↦ (V_row j)ᵀ * Qhat j) ∧
    (overlapBlockMatrix (fun j ↦ (V_row j)ᵀ * Qhat j)).rank = 2 ∧
    (overlapBlockMatrix (fun j ↦ (V_row j)ᵀ * Qhat j)).rankCondNumber ≤ 7 := by
  intro M I hr π e_row V_row Q_loc R₁₁ R₁₂ R₂₂ Qhat Mhat Sinv Qglob y h
  have hSupp : ∀ (j : Fin 2) (r₀ : Fin 3) (k : Fin 2),
      r₀ ∉ I j → M r₀ (globalNeuronEquiv 2 2 (j, k)) = 0 := by
    intro j r₀ k hr₀; rw [globalNeuronEquiv_two_two]
    fin_cases j <;> fin_cases r₀ <;> fin_cases k <;> first | exact absurd (by decide) hr₀ | rfl
  have hDecomp := domainDecomp_eq I M hSupp
  have hQ_orth : Q_loc.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]; ext a b
    fin_cases a <;> fin_cases b <;> simp [Q_loc, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hUnit : ∀ j : Fin 2, IsUnit (R₁₁ j) := fun _ ↦
    (Matrix.isUnit_iff_isUnit_det _).mpr (by simp [R₁₁])
  have hRRQR : ∀ j : Fin 2, IsSigmaRRQR (hr j)
      ((localSubdomainMatrix I M j).submatrix (e_row j).symm id)
      0 (π j) Q_loc (R₁₁ j) (R₁₂ j) (R₂₂ j) := by
    intro j; rw [isSigmaRRQR_iff]
    refine ⟨hQ_orth, fun a b hab ↦ by fin_cases a; fin_cases b; simp at hab, hUnit j,
      fun _ _ _ ↦ rfl, by simp [R₂₂], ?_⟩
    let es := (rrqrSplitEquiv (hr j)).symm
    have hz0 : es 0 = Sum.inl 0 := rrqrSplitEquiv_one_two_symm_zero
    have hz1 : es 1 = Sum.inr 0 := rrqrSplitEquiv_one_two_symm_one
    have hRblock : rrqrUpperBlock (hr j) (R₁₁ j) (R₁₂ j) (R₂₂ j) = !![(10 : ℝ), 5; 0, 0] := by
      ext a b; rw [rrqrUpperBlock_def, Matrix.submatrix_apply]; dsimp only [R₁₁, R₁₂, R₂₂]
      fin_cases a <;> fin_cases b
      · change Matrix.fromBlocks !![10] !![5] 0 0 (es 0) (es 0) = _; rw [hz0]; simp
      · change Matrix.fromBlocks !![10] !![5] 0 0 (es 0) (es 1) = _; rw [hz0, hz1]; simp
      · change Matrix.fromBlocks !![10] !![5] 0 0 (es 1) (es 0) = _; rw [hz1, hz0]; simp
      · change Matrix.fromBlocks !![10] !![5] 0 0 (es 1) (es 1) = _; rw [hz1]; simp
    ext s k
    have hp : (((localSubdomainMatrix I M j).submatrix (e_row j).symm id) *
        (π j).permMatrix ℝ) s k = M ((e_row j).symm s).1 (globalNeuronEquiv 2 2 (j, k)) := by
      change (((localSubdomainMatrix I M j).submatrix (e_row j).symm id) s ᵥ*
        (π j).permMatrix ℝ) k = _
      rw [Matrix.vecMul_permMatrix, Function.comp_apply]; simp [π]; rfl
    rw [hp, globalNeuronEquiv_two_two, hRblock]
    (fin_cases j <;> fin_cases s <;> fin_cases k <;>
      (dsimp only [I, e_row, M, Q_loc]; simp [Matrix.mul_apply, Fin.sum_univ_two])) <;> norm_num
  have hLS_M : M.IsLeastSquaresSol h (zeroExtendFilteredLp hr π (Sinv.toEuclideanLin y)) :=
    isLeastSquaresSol_zeroExtendFilteredLp_of_r22_eq_zero e_row hr hDecomp hRRQR (fun _ ↦ rfl) h
      (Matrix.isLeastSquaresSol_of_toEuclideanLin_eq rfl)
  have hLiftedOrtho : ∀ j : Fin 2, ((V_row j)ᵀ * Qhat j).IsUnitaryCols := fun j ↦
    isUnitaryCols_transpose_mul_of_mul_transpose_eq_one (V_row j) (Qhat j)
      (rowSubsetRestrict_submatrix_mul_transpose (e_row j))
      (IsUnitaryCols.rrqrRetainedQ (hr j) hQ_orth)
  have hNonAdj : ∀ i j : Fin 2, 1 < ((i : ℤ) - j).natAbs →
      ((V_row i)ᵀ * Qhat i)ᵀ * ((V_row j)ᵀ * Qhat j) = 0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij
  have hQhat : Qhat = fun _ ↦ !![(3 / 5 : ℝ); 4 / 5] := by
    funext j; ext i c; fin_cases c
    change Q_loc i (rrqrSplitEquiv (hr j) (Sum.inl 0)) = !![(3 / 5 : ℝ); 4 / 5] i 0
    rw [rrqrSplitEquiv_one_two_inl]; fin_cases i <;> simp [Q_loc]
  have hAdjEq :
      adjInteraction (fun j ↦ (V_row j)ᵀ * Qhat j) ⟨0, by decide⟩ = !![(12 / 25 : ℝ)] := by
    ext a b; fin_cases a; fin_cases b; rw [hQhat, adjInteraction_apply]
    dsimp only [I, V_row, e_row]; simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
    norm_num
  have hAdjNorm : ∀ j : Fin (2 - 1),
      ‖adjInteraction (fun i ↦ (V_row i)ᵀ * Qhat i) j‖ ≤ 12 / 25 := by
    intro j; fin_cases j; rw [hAdjEq, Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    change ‖(!![(12 / 25 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin v‖ ≤ (12 / 25) * ‖v‖
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, mul_pow, sq_abs]
  obtain ⟨_, hRankQ, hCondQ⟩ := overlapBlockMatrix_condBound (fun j ↦ (V_row j)ᵀ * Qhat j)
    (by decide) (by decide) hLiftedOrtho hNonAdj (by norm_num) hAdjNorm (by norm_num)
  refine ⟨lt_of_le_of_lt M.rank_le_card_height (by decide), hDecomp, hRRQR,
    globalFilteredMatrix_mul_precondInv V_row Qhat R₁₁ hUnit,
    isLeastSquaresSol_globalPreconditionedMatrix_iff V_row Qhat R₁₁ hUnit h y, hLS_M,
    globalPreconditionedMatrix_submatrix_uniformSigmaEquiv V_row Qhat, hRankQ, hCondQ.trans_eq ?_⟩
  rw [show (1 + 2 * (12 / 25 : ℝ)) / (1 - 2 * (12 / 25)) = 7 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
end OverlapBridgeAndWitness

end Papers.arxiv_2506_17626
