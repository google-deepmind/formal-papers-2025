module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gian Paolo Leonardi and Giacomo Vianello, "Stability of axial free-boundary hyperplanes in
circular cones", arXiv:2502.21205v3, https://arxiv.org/abs/2502.21205 (DOI:
https://doi.org/10.1007/s00526-025-03145-9). Original paper copyright (c) 2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
# Flow Jacobian Determinant and Remainder Decomposition (`arXiv:2502.21205v3`)

Linear-algebraic computation of the squared Jacobian determinant for the axial-cone deformation
flow in `EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 2))` and its algebraic
remainder decomposition.

## Main declarations

* `Papers.arxiv_2502_21205.det_gram_flowColumns`: exact determinant formula for the Gram matrix
  of the flow partial-derivative columns.
* `Papers.arxiv_2502_21205.normDet_sq_eq_of_columns`: exact formula for `L.normDet ^ 2` of a
  linear map `L : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 2))` with flow
  columns.
* `Papers.arxiv_2502_21205.clm_normDet_sq_eq_of_columns`: continuous linear map counterpart of
  `Papers.arxiv_2502_21205.normDet_sq_eq_of_columns`.
* `Papers.arxiv_2502_21205.jacobianRemainderExpr`,
  `Papers.arxiv_2502_21205.jacobianRemainderExpr_def`:
  higher-order remainder expression appearing in the expansion of the squared Jacobian.
* `Papers.arxiv_2502_21205.jacobian_sq_decomp_eq`: algebraic identity splitting the squared
  Jacobian into `1 + 2 * α' (Fin.last d) + ∑ j, β' j ^ 2` plus
  `Papers.arxiv_2502_21205.jacobianRemainderExpr`.
* `Papers.arxiv_2502_21205.normDet_sq_eq_one_add_two_alpha_add_sum_sq_add_remainder`: combined
  formula for `L.normDet ^ 2` on a linear map with flow columns.
* `Papers.arxiv_2502_21205.clm_normDet_sq_eq_one_add_two_alpha_add_sum_sq_add_remainder`:
  continuous linear map counterpart of
  `Papers.arxiv_2502_21205.normDet_sq_eq_one_add_two_alpha_add_sum_sq_add_remainder`.

## Source correspondence

* `ArXiv_resub_14_09_25.tex`:
  * Section 3, Lemma 3.2 and Eqs. (3.5), (3.8) (`ArXiv_resub_14_09_25.tex:357, 376, 425`):
    `Papers.arxiv_2502_21205.det_gram_flowColumns`,
    `Papers.arxiv_2502_21205.normDet_sq_eq_of_columns`,
    `Papers.arxiv_2502_21205.clm_normDet_sq_eq_of_columns`.
  * Section 3, proof of Lemma 3.1 (`ArXiv_resub_14_09_25.tex:399–416`):
    `Papers.arxiv_2502_21205.jacobianRemainderExpr`,
    `Papers.arxiv_2502_21205.jacobianRemainderExpr_def`,
    `Papers.arxiv_2502_21205.jacobian_sq_decomp_eq`,
    `Papers.arxiv_2502_21205.normDet_sq_eq_one_add_two_alpha_add_sum_sq_add_remainder`,
    `Papers.arxiv_2502_21205.clm_normDet_sq_eq_one_add_two_alpha_add_sum_sq_add_remainder`.

## Formalization Notes

None.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2502_21205

private def flowBasisEquiv (d : ℕ) : (Fin 2 ⊕ Unit) ⊕ Fin d ≃ Fin 2 ⊕ Fin (d + 1) where
  toFun
    | Sum.inl (Sum.inl c) => Sum.inl c
    | Sum.inl (Sum.inr ()) => Sum.inr (Fin.last d)
    | Sum.inr i => Sum.inr i.castSucc
  invFun
    | Sum.inl c => Sum.inl (Sum.inl c)
    | Sum.inr j => Fin.lastCases (Sum.inl (Sum.inr ())) Sum.inr j
  left_inv
    | Sum.inl (Sum.inl _) => rfl
    | Sum.inl (Sum.inr ()) => by simp
    | Sum.inr _ => by simp
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr j => by
      cases j using Fin.lastCases <;> simp

private def threeEquivSumUnit : Fin 3 ≃ Fin 2 ⊕ Unit where
  toFun
    | 0 => Sum.inl 0
    | 1 => Sum.inl 1
    | 2 => Sum.inr ()
  invFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inr () => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv
    | Sum.inl c => by fin_cases c <;> rfl
    | Sum.inr () => rfl

private def flowColMatrix {d : ℕ} (α' β' : Fin (d + 1) → ℝ) :
    Matrix (Fin (d + 1)) (Fin 2) ℝ :=
  Matrix.of fun j c ↦ if c = 0 then α' j + (if j = Fin.last d then 1 else 0) else β' j

private def flowBaseDiag {d : ℕ} : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.diagonal fun j ↦ if j = Fin.last d then 0 else 1

private lemma inner_single_one_single_one {m : ℕ} (r s : Fin m) :
    ⟪EuclideanSpace.single r (1 : ℝ), EuclideanSpace.single s (1 : ℝ)⟫ =
      if r = s then (1 : ℝ) else 0 := by
  rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul, PiLp.single_apply]

private lemma gram_flowColumns_eq {d : ℕ} (α' β' : Fin (d + 1) → ℝ)
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 2)))
    (hv : ∀ j : Fin (d + 1),
      v j = EuclideanSpace.single j.castSucc 1 +
        α' j • EuclideanSpace.single (Fin.last d).castSucc 1 +
        β' j • EuclideanSpace.single (Fin.last (d + 1)) 1) :
    Matrix.gram ℝ v = flowBaseDiag + flowColMatrix α' β' * (flowColMatrix α' β')ᵀ := by
  ext j k
  rw [Matrix.gram_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [hv, flowBaseDiag, flowColMatrix, Matrix.diagonal_apply, Matrix.transpose_apply,
    Matrix.of_apply, Fin.isValue]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_single_one_single_one]
  have hcast_eq : (j.castSucc = k.castSucc) ↔ (j = k) := Fin.castSucc_inj
  have hcast_last_j : (j.castSucc = (Fin.last d).castSucc) ↔ (j = Fin.last d) := Fin.castSucc_inj
  have hcast_last_k : ((Fin.last d).castSucc = k.castSucc) ↔ (k = Fin.last d) := by
    rw [eq_comm, Fin.castSucc_inj]
  have hne_last_j : j.castSucc ≠ Fin.last (d + 1) := Fin.castSucc_ne_last j
  have hne_last_k : Fin.last (d + 1) ≠ k.castSucc := (Fin.castSucc_ne_last k).symm
  have hne_last_dl : (Fin.last d).castSucc ≠ Fin.last (d + 1) := Fin.castSucc_ne_last (Fin.last d)
  have hne_last_dr : Fin.last (d + 1) ≠ (Fin.last d).castSucc := hne_last_dl.symm
  simp only [hcast_eq, hcast_last_j, hcast_last_k, hne_last_j, hne_last_k, hne_last_dl,
    hne_last_dr, ↓reduceIte, mul_zero, add_zero, zero_add]
  by_cases hj : j = Fin.last d <;> by_cases hk : k = Fin.last d <;>
    by_cases hjk : j = k <;> simp_all [eq_comm] <;> ring

/-- Exact determinant formula for the Gram matrix of the flow partial-derivative columns. -/
theorem det_gram_flowColumns {d : ℕ} (α' β' : Fin (d + 1) → ℝ)
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 2)))
    (hv : ∀ j : Fin (d + 1),
      v j = EuclideanSpace.single j.castSucc 1 +
        α' j • EuclideanSpace.single (Fin.last d).castSucc 1 +
        β' j • EuclideanSpace.single (Fin.last (d + 1)) 1) :
    (Matrix.gram ℝ v).det =
      (1 + α' (Fin.last d)) ^ 2 * (1 + ∑ i : Fin d, β' i.castSucc ^ 2) +
        β' (Fin.last d) ^ 2 * (1 + ∑ i : Fin d, α' i.castSucc ^ 2) -
        2 * (1 + α' (Fin.last d)) * β' (Fin.last d) *
          ∑ i : Fin d, α' i.castSucc * β' i.castSucc := by
  let U : Matrix (Fin (d + 1)) (Fin 2) ℝ := flowColMatrix α' β'
  let M : Matrix (Fin 2 ⊕ Fin (d + 1)) (Fin 2 ⊕ Fin (d + 1)) ℝ :=
    Matrix.fromBlocks 1 Uᵀ (-U) flowBaseDiag
  have hG : (Matrix.gram ℝ v).det = M.det := by
    rw [gram_flowColumns_eq α' β' v hv]
    change (flowBaseDiag + U * Uᵀ).det = (Matrix.fromBlocks 1 Uᵀ (-U) flowBaseDiag).det
    rw [Matrix.det_fromBlocks_one₁₁, Matrix.neg_mul, sub_neg_eq_add]
  let A₂ : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ :=
    Matrix.fromBlocks 1 (Matrix.of fun c _ ↦ U (Fin.last d) c)
      (Matrix.of fun _ c ↦ -U (Fin.last d) c) 0
  let B₂ : Matrix (Fin 2 ⊕ Unit) (Fin d) ℝ :=
    Matrix.of fun p i ↦ Sum.elim (fun c ↦ U i.castSucc c) (fun _ ↦ 0) p
  let C₂ : Matrix (Fin d) (Fin 2 ⊕ Unit) ℝ :=
    Matrix.of fun i q ↦ Sum.elim (fun c ↦ -U i.castSucc c) (fun _ ↦ 0) q
  have hsub : M.submatrix (flowBasisEquiv d) (flowBasisEquiv d) = Matrix.fromBlocks A₂ B₂ C₂ 1 := by
    ext p q
    rcases p with (c₁ | ⟨⟩) | i₁ <;> rcases q with (c₂ | ⟨⟩) | i₂
    · simp [M, A₂, flowBasisEquiv]
    · simp [M, A₂, flowBasisEquiv]
    · simp [M, B₂, flowBasisEquiv]
    · simp [M, A₂, flowBasisEquiv]
    · simp [M, A₂, flowBasisEquiv, flowBaseDiag]
    · simp [M, B₂, flowBasisEquiv, flowBaseDiag, (Fin.castSucc_ne_last i₂).symm]
    · simp [M, C₂, flowBasisEquiv]
    · simp [M, C₂, flowBasisEquiv, flowBaseDiag, Fin.castSucc_ne_last i₁]
    · by_cases hi : i₁ = i₂
      · subst hi
        simp [M, flowBasisEquiv, flowBaseDiag, Fin.castSucc_ne_last]
      · have hne : i₁.castSucc ≠ i₂.castSucc := mt Fin.castSucc_inj.mp hi
        simp [M, flowBasisEquiv, flowBaseDiag, hi, hne]
  have hM : M.det = (A₂ - B₂ * C₂).det := by
    rw [← Matrix.det_submatrix_equiv_self (flowBasisEquiv d) M, hsub, Matrix.det_fromBlocks_one₂₂]
  rw [hG, hM, ← Matrix.det_submatrix_equiv_self threeEquivSumUnit (A₂ - B₂ * C₂),
    Matrix.det_fin_three]
  have hmul : ∀ (f g : Fin d → ℝ),
      ∑ i : Fin d, f i * -g i = -(∑ i : Fin d, f i * g i) := fun f g ↦ by
    simp [mul_neg, Finset.sum_neg_distrib]
  have hcomm : ∑ i : Fin d, β' i.castSucc * α' i.castSucc =
      ∑ i : Fin d, α' i.castSucc * β' i.castSucc :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_apply, A₂, B₂, C₂, U,
    flowColMatrix, threeEquivSumUnit, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.one_apply, Matrix.zero_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.castSucc_ne_last, add_zero, zero_mul, mul_zero,
    Finset.sum_const_zero, sub_zero]
  simp only [hmul, hcomm, ← sq, sub_neg_eq_add]
  ring

/-- Exact formula for `L.normDet ^ 2` when `L` maps the standard basis vectors of
`EuclideanSpace ℝ (Fin (d + 1))` to the flow partial-derivative columns in
`EuclideanSpace ℝ (Fin (d + 2))`. -/
theorem normDet_sq_eq_of_columns {d : ℕ} (α' β' : Fin (d + 1) → ℝ)
    (L : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 2)))
    (hL : ∀ j : Fin (d + 1),
      L (EuclideanSpace.single j 1) = EuclideanSpace.single j.castSucc 1 +
        α' j • EuclideanSpace.single (Fin.last d).castSucc 1 +
        β' j • EuclideanSpace.single (Fin.last (d + 1)) 1) :
    L.normDet ^ 2 =
      (1 + α' (Fin.last d)) ^ 2 * (1 + ∑ i : Fin d, β' i.castSucc ^ 2) +
        β' (Fin.last d) ^ 2 * (1 + ∑ i : Fin d, α' i.castSucc ^ 2) -
        2 * (1 + α' (Fin.last d)) * β' (Fin.last d) *
          ∑ i : Fin d, α' i.castSucc * β' i.castSucc := by
  have hgram := L.normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin (d + 1)) ℝ)
  simp only [RCLike.ofReal_real_eq_id, id_eq, EuclideanSpace.basisFun_apply] at hgram
  rw [hgram]
  exact det_gram_flowColumns α' β' (fun j ↦ L (EuclideanSpace.single j 1)) hL

/-- Continuous linear map counterpart of `Papers.arxiv_2502_21205.normDet_sq_eq_of_columns`. -/
theorem clm_normDet_sq_eq_of_columns {d : ℕ} (α' β' : Fin (d + 1) → ℝ)
    (L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 2)))
    (hL : ∀ j : Fin (d + 1),
      L (EuclideanSpace.single j 1) = EuclideanSpace.single j.castSucc 1 +
        α' j • EuclideanSpace.single (Fin.last d).castSucc 1 +
        β' j • EuclideanSpace.single (Fin.last (d + 1)) 1) :
    L.normDet ^ 2 =
      (1 + α' (Fin.last d)) ^ 2 * (1 + ∑ i : Fin d, β' i.castSucc ^ 2) +
        β' (Fin.last d) ^ 2 * (1 + ∑ i : Fin d, α' i.castSucc ^ 2) -
        2 * (1 + α' (Fin.last d)) * β' (Fin.last d) *
          ∑ i : Fin d, α' i.castSucc * β' i.castSucc :=
  normDet_sq_eq_of_columns α' β' L.toLinearMap hL

/-- Higher-order algebraic remainder term in the expansion of the squared flow Jacobian. -/
def jacobianRemainderExpr {d : ℕ} (α' β' : Fin (d + 1) → ℝ) : ℝ :=
  α' (Fin.last d) ^ 2 * (1 + ∑ i : Fin d, β' i.castSucc ^ 2) +
    2 * α' (Fin.last d) * ∑ i : Fin d, β' i.castSucc ^ 2 +
    β' (Fin.last d) ^ 2 * ∑ i : Fin d, α' i.castSucc ^ 2 -
    2 * (1 + α' (Fin.last d)) * β' (Fin.last d) *
      ∑ i : Fin d, α' i.castSucc * β' i.castSucc

/-- Defining equation for `Papers.arxiv_2502_21205.jacobianRemainderExpr`. -/
theorem jacobianRemainderExpr_def {d : ℕ} (α' β' : Fin (d + 1) → ℝ) :
    jacobianRemainderExpr α' β' =
      α' (Fin.last d) ^ 2 * (1 + ∑ i : Fin d, β' i.castSucc ^ 2) +
        2 * α' (Fin.last d) * ∑ i : Fin d, β' i.castSucc ^ 2 +
        β' (Fin.last d) ^ 2 * ∑ i : Fin d, α' i.castSucc ^ 2 -
        2 * (1 + α' (Fin.last d)) * β' (Fin.last d) *
          ∑ i : Fin d, α' i.castSucc * β' i.castSucc := by
  rw [jacobianRemainderExpr]

/-- Algebraic decomposition of the squared flow Jacobian into its leading quadratic terms plus
`Papers.arxiv_2502_21205.jacobianRemainderExpr`. -/
theorem jacobian_sq_decomp_eq {d : ℕ} (α' β' : Fin (d + 1) → ℝ) :
    (1 + α' (Fin.last d)) ^ 2 * (1 + ∑ i : Fin d, β' i.castSucc ^ 2) +
      β' (Fin.last d) ^ 2 * (1 + ∑ i : Fin d, α' i.castSucc ^ 2) -
      2 * (1 + α' (Fin.last d)) * β' (Fin.last d) *
        ∑ i : Fin d, α' i.castSucc * β' i.castSucc =
      1 + 2 * α' (Fin.last d) + ∑ j : Fin (d + 1), β' j ^ 2 +
        jacobianRemainderExpr α' β' := by
  rw [jacobianRemainderExpr_def, Fin.sum_univ_castSucc]
  ring

/-- Expansion of `L.normDet ^ 2` into `1 + 2 * α' (Fin.last d) + ∑ j, β' j ^ 2` plus
`Papers.arxiv_2502_21205.jacobianRemainderExpr` for a linear map `L` with flow columns. -/
theorem normDet_sq_eq_one_add_two_alpha_add_sum_sq_add_remainder
    {d : ℕ} (α' β' : Fin (d + 1) → ℝ)
    (L : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 2)))
    (hL : ∀ j : Fin (d + 1),
      L (EuclideanSpace.single j 1) = EuclideanSpace.single j.castSucc 1 +
        α' j • EuclideanSpace.single (Fin.last d).castSucc 1 +
        β' j • EuclideanSpace.single (Fin.last (d + 1)) 1) :
    L.normDet ^ 2 =
      1 + 2 * α' (Fin.last d) + ∑ j : Fin (d + 1), β' j ^ 2 +
        jacobianRemainderExpr α' β' := by
  rw [normDet_sq_eq_of_columns α' β' L hL, jacobian_sq_decomp_eq]

/-- Continuous linear map counterpart of
`Papers.arxiv_2502_21205.normDet_sq_eq_one_add_two_alpha_add_sum_sq_add_remainder`. -/
theorem clm_normDet_sq_eq_one_add_two_alpha_add_sum_sq_add_remainder
    {d : ℕ} (α' β' : Fin (d + 1) → ℝ)
    (L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 2)))
    (hL : ∀ j : Fin (d + 1),
      L (EuclideanSpace.single j 1) = EuclideanSpace.single j.castSucc 1 +
        α' j • EuclideanSpace.single (Fin.last d).castSucc 1 +
        β' j • EuclideanSpace.single (Fin.last (d + 1)) 1) :
    L.normDet ^ 2 =
      1 + 2 * α' (Fin.last d) + ∑ j : Fin (d + 1), β' j ^ 2 +
        jacobianRemainderExpr α' β' :=
  normDet_sq_eq_one_add_two_alpha_add_sum_sq_add_remainder α' β' L.toLinearMap hL

end Papers.arxiv_2502_21205
