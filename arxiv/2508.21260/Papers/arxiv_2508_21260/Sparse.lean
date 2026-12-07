module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tara Mina, Lindsey Marinello, John
   Christian, "Remarks on stochastic cloning and delayed-state filtering", arXiv:2508.21260
   (v2), https://arxiv.org/abs/2508.21260v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21260.Defs

/-!
# Sparse Prior-State Filter Simplifications

Formalization of Section 8 of `arXiv:2508.21260v2`, using standard Lean axioms.

## Main declarations

- Section 1 (`SparseProjection`): canonical selection matrix `sparseProj` ($\Pi = [I_\ell \ \ 0]$),
  orthonormality `sparseProj_mul_transpose`, and `mul_sparseProj_iff_zero_right`.
- Sections 2–5 (`SparseSC`, `SparseFwdDSKF`, `SparseBwdDSKF`, `SparseEquivalences`): sparse-prior
  filter operators, positivity (`sparseScAugPredCov_posSemidef`, `sparseScInnovCov_posDef`,
  `sparseBwdInnovCov_posDef`), and equivalences with full-state and cross-formulation filters.

## Source correspondence

- `sections/8_fewerClonedStates.tex` (Eqs. (62)–(83)): sparse-prior projection and equivalence.

## Formalization Notes

- `sections/8_fewerClonedStates.tex:39` writes $\Pi P_j^+$ for `sparseColCov`; formalized as
  $P_j^+ \Pi^\top \in \mathbb{R}^{n \times \ell}$ to match Eq. (64) block dimensions.
- `sections/8_fewerClonedStates.tex:68` writes "rows" in characterizing $H_{j,k} = H_{j,k}^{(\ell)}
  \Pi$; proved in `mul_sparseProj_iff_zero_right` for vanishing last $n - \ell$ columns (with
  row counterexamples `exists_mul_sparseProj_nonzero_last_row` and
  `exists_zero_last_row_not_mul_sparseProj`).
-/

public section

namespace Papers.arxiv_2508_21260

open Matrix ProbabilityTheory

/-! ### 1. Canonical Prior-State Projection Matrix -/

section SparseProjection

/-- Canonical projection matrix $\Pi = [I_\ell \ \ 0_{\ell \times (n - \ell)}]$ extracting the
first $\ell$ coordinates of an $n$-dimensional vector. -/
def sparseProj (ℓ n : ℕ) (hℓn : ℓ ≤ n) : Matrix (Fin ℓ) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if Fin.castLE hℓn i = j then 1 else 0
lemma sparseProj_def (ℓ n : ℕ) (hℓn : ℓ ≤ n) :
    sparseProj ℓ n hℓn = Matrix.of fun i j ↦ if Fin.castLE hℓn i = j then 1 else 0 := by rfl
@[simp, grind =] lemma sparseProj_apply (ℓ n : ℕ) (hℓn : ℓ ≤ n) (i : Fin ℓ) (j : Fin n) :
    sparseProj ℓ n hℓn i j = if Fin.castLE hℓn i = j then 1 else 0 := by rfl
lemma sparseProj_apply_nat (ℓ n : ℕ) (hℓn : ℓ ≤ n) (i : Fin ℓ) (j : Fin n) :
    sparseProj ℓ n hℓn i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := by
  simp [sparseProj_apply, Fin.ext_iff]

/-- Orthonormality of the rows of `sparseProj`: $\Pi \Pi^\top = I_\ell$. -/
theorem sparseProj_mul_transpose (ℓ n : ℕ) (hℓn : ℓ ≤ n) :
    sparseProj ℓ n hℓn * (sparseProj ℓ n hℓn)ᵀ = 1 := by
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sparseProj_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fin.castLE_inj, Matrix.one_apply]

@[simp] lemma mul_transpose_sparseProj_apply {nz : Type*} (ℓ n : ℕ) (hℓn : ℓ ≤ n)
    (H : Matrix nz (Fin n) ℝ) (i : nz) (k : Fin ℓ) :
    (H * (sparseProj ℓ n hℓn)ᵀ) i k = H i (Fin.castLE hℓn k) := by
  simp [Matrix.mul_apply, sparseProj_apply, eq_comm]

@[simp] lemma sparseProj_mulVec_apply (ℓ n : ℕ) (hℓn : ℓ ≤ n) (x : Fin n → ℝ) (k : Fin ℓ) :
    (sparseProj ℓ n hℓn *ᵥ x) k = x (Fin.castLE hℓn k) := by
  simp [Matrix.mulVec, dotProduct, sparseProj_apply]

/-- A prior measurement matrix `Hprev` factors through `sparseProj ℓ n hℓn` on the right iff
its last `n - ℓ` columns vanish identically. -/
theorem mul_sparseProj_iff_zero_right {nz : Type*} (ℓ n : ℕ) (hℓn : ℓ ≤ n)
    (Hprev : Matrix nz (Fin n) ℝ) :
    (∃ HprevRed : Matrix nz (Fin ℓ) ℝ, Hprev = HprevRed * sparseProj ℓ n hℓn) ↔
      ∀ (i : nz) (j : Fin n), ℓ ≤ (j : ℕ) → Hprev i j = 0 := by
  constructor
  · rintro ⟨HprevRed, rfl⟩ i j hj
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk : Fin.castLE hℓn k ≠ j := fun h ↦ by
      have hval : (k : ℕ) = (j : ℕ) := congrArg Fin.val h
      omega
    simp [sparseProj_apply, hk]
  · intro hzero
    refine ⟨Hprev * (sparseProj ℓ n hℓn)ᵀ, ?_⟩
    ext i j
    by_cases hj : (j : ℕ) < ℓ
    · have hsum : ((Hprev * (sparseProj ℓ n hℓn)ᵀ) * sparseProj ℓ n hℓn) i j =
          ∑ k : Fin ℓ, Hprev i (Fin.castLE hℓn k) * if k = ⟨j, hj⟩ then 1 else 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_transpose_sparseProj_apply, sparseProj_apply]
        congr 1; simp [Fin.ext_iff]
      simp [hsum, Finset.sum_ite_eq']
    · have hge : ℓ ≤ (j : ℕ) := Nat.le_of_not_lt hj
      rw [hzero i j hge, Matrix.mul_apply]; symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk : Fin.castLE hℓn k ≠ j := fun h ↦ by
        have hval : (k : ℕ) = (j : ℕ) := congrArg Fin.val h
        omega
      simp [sparseProj_apply, hk]

/-- Canonical witness factorization when the last `n - ℓ` columns of `Hprev` vanish. -/
theorem eq_mul_transpose_mul_sparseProj_of_zero_right {nz : Type*} (ℓ n : ℕ) (hℓn : ℓ ≤ n)
    (Hprev : Matrix nz (Fin n) ℝ)
    (hzero : ∀ (i : nz) (j : Fin n), ℓ ≤ (j : ℕ) → Hprev i j = 0) :
    Hprev = (Hprev * (sparseProj ℓ n hℓn)ᵀ) * sparseProj ℓ n hℓn := by
  rcases (mul_sparseProj_iff_zero_right ℓ n hℓn Hprev).mpr hzero with ⟨Hred, hH⟩
  rw [hH, Matrix.mul_assoc Hred, sparseProj_mul_transpose, Matrix.mul_one]

/-- Counterexample to the literal row wording in Section 8.2: a matrix factoring through
`sparseProj 1 2` can have a nonzero last row. -/
theorem exists_mul_sparseProj_nonzero_last_row :
    ∃ (HprevRed : Matrix (Fin 2) (Fin 1) ℝ) (Hprev : Matrix (Fin 2) (Fin 2) ℝ),
      Hprev = HprevRed * sparseProj 1 2 (by decide) ∧ Hprev 1 0 ≠ 0 := by
  refine ⟨Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ),
    Matrix.of fun (_ : Fin 2) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0, ?_, by simp⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, -sparseProj_apply, sparseProj_apply_nat]

/-- Counterexample to the converse of the literal row wording in Section 8.2: vanishing last row
does not imply right-factorization through `sparseProj 1 2`. -/
theorem exists_zero_last_row_not_mul_sparseProj :
    ∃ (Hprev : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ j : Fin 2, Hprev 1 j = 0) ∧
        ¬ ∃ HprevRed : Matrix (Fin 2) (Fin 1) ℝ, Hprev = HprevRed * sparseProj 1 2 (by decide) := by
  refine ⟨Matrix.of fun (i _ : Fin 2) ↦ if i = 0 then (1 : ℝ) else 0,
    fun j ↦ by fin_cases j <;> simp, ?_⟩
  rw [mul_sparseProj_iff_zero_right]; push Not; exact ⟨0, 1, by decide, by simp⟩

end SparseProjection

/-! ### 2. Sparse-Prior Stochastic Cloning Operators -/

section SparseSC
variable {nx nl nz : Type*}

/-- Reduced prior-state covariance $P_j^{(\ell)} = \Pi P_j^+ \Pi^\top$. -/
def sparsePriorCov [Fintype nx] (proj : Matrix nl nx ℝ) (Pprev : Matrix nx nx ℝ) :
    Matrix nl nl ℝ := proj * Pprev * projᵀ
lemma sparsePriorCov_def [Fintype nx] (proj : Matrix nl nx ℝ) (Pprev : Matrix nx nx ℝ) :
    sparsePriorCov proj Pprev = proj * Pprev * projᵀ := by rfl
@[simp, grind =] lemma sparsePriorCov_apply [Fintype nx] (proj : Matrix nl nx ℝ)
    (Pprev : Matrix nx nx ℝ) (i j : nl) :
    sparsePriorCov proj Pprev i j = (proj * Pprev * projᵀ) i j := by rfl

/-- Reduced prior cross-covariance columns $P_j^{(:,\ell)} = P_j^+ \Pi^\top \in \mathbb{R}^{n
\times \ell}$ (transposed order from `sections/8_fewerClonedStates.tex:39` so block dimensions
match). -/
def sparseColCov [Fintype nx] (proj : Matrix nl nx ℝ) (Pprev : Matrix nx nx ℝ) :
    Matrix nx nl ℝ := Pprev * projᵀ
lemma sparseColCov_def [Fintype nx] (proj : Matrix nl nx ℝ) (Pprev : Matrix nx nx ℝ) :
    sparseColCov proj Pprev = Pprev * projᵀ := by rfl
@[simp, grind =] lemma sparseColCov_apply [Fintype nx] (proj : Matrix nl nx ℝ)
    (Pprev : Matrix nx nx ℝ) (i : nx) (j : nl) :
    sparseColCov proj Pprev i j = (Pprev * projᵀ) i j := by rfl

/-- Reduced augmented predicted state concatenating the $\ell$-vector prior estimate and the
$n$-vector current predicted state. -/
def sparseScAugPredState (xPriorRed : nl → ℝ) (xhatPred : nx → ℝ) : nl ⊕ nx → ℝ :=
  Sum.elim xPriorRed xhatPred
lemma sparseScAugPredState_def (xPriorRed : nl → ℝ) (xhatPred : nx → ℝ) :
    sparseScAugPredState xPriorRed xhatPred = Sum.elim xPriorRed xhatPred := by rfl
@[simp, grind =] lemma sparseScAugPredState_apply (xPriorRed : nl → ℝ) (xhatPred : nx → ℝ)
    (i : nl ⊕ nx) : sparseScAugPredState xPriorRed xhatPred i = Sum.elim xPriorRed xhatPred i := by
  rfl
lemma sparseScAugPredState_inl (xPriorRed : nl → ℝ) (xhatPred : nx → ℝ) (i : nl) :
    sparseScAugPredState xPriorRed xhatPred (Sum.inl i) = xPriorRed i := by rfl
lemma sparseScAugPredState_inr (xPriorRed : nl → ℝ) (xhatPred : nx → ℝ) (i : nx) :
    sparseScAugPredState xPriorRed xhatPred (Sum.inr i) = xhatPred i := by rfl

/-- Reduced $(\ell + n) \times (\ell + n)$ augmented predicted covariance block matrix. -/
def sparseScAugPredCov [Fintype nx] (Φ : Matrix nx nx ℝ) (proj : Matrix nl nx ℝ)
    (Pprev Ppred : Matrix nx nx ℝ) : Matrix (nl ⊕ nx) (nl ⊕ nx) ℝ :=
  Matrix.fromBlocks (sparsePriorCov proj Pprev) ((sparseColCov proj Pprev)ᵀ * Φᵀ)
    (Φ * sparseColCov proj Pprev) Ppred
lemma sparseScAugPredCov_def [Fintype nx] (Φ : Matrix nx nx ℝ) (proj : Matrix nl nx ℝ)
    (Pprev Ppred : Matrix nx nx ℝ) : sparseScAugPredCov Φ proj Pprev Ppred =
      Matrix.fromBlocks (sparsePriorCov proj Pprev) ((sparseColCov proj Pprev)ᵀ * Φᵀ)
        (Φ * sparseColCov proj Pprev) Ppred := by rfl
@[simp, grind =] lemma sparseScAugPredCov_apply [Fintype nx] (Φ : Matrix nx nx ℝ)
    (proj : Matrix nl nx ℝ) (Pprev Ppred : Matrix nx nx ℝ) (i j : nl ⊕ nx) :
    sparseScAugPredCov Φ proj Pprev Ppred i j =
      Matrix.fromBlocks (sparsePriorCov proj Pprev) ((sparseColCov proj Pprev)ᵀ * Φᵀ)
        (Φ * sparseColCov proj Pprev) Ppred i j := by rfl

/-- Reduced augmented measurement matrix $\bar{H}_{a,k} = [H_{j,k}^{(\ell)} \ \ H_{k,k}] \in
\mathbb{R}^{m \times (\ell + n)}$. -/
def sparseScAugMeasMat (HprevRed : Matrix nz nl ℝ) (Hcur : Matrix nz nx ℝ) :
    Matrix nz (nl ⊕ nx) ℝ := Matrix.fromCols HprevRed Hcur
lemma sparseScAugMeasMat_def (HprevRed : Matrix nz nl ℝ) (Hcur : Matrix nz nx ℝ) :
    sparseScAugMeasMat HprevRed Hcur = Matrix.fromCols HprevRed Hcur := by rfl
@[simp, grind =] lemma sparseScAugMeasMat_apply (HprevRed : Matrix nz nl ℝ) (Hcur : Matrix nz nx ℝ)
    (i : nz) (j : nl ⊕ nx) :
    sparseScAugMeasMat HprevRed Hcur i j = Matrix.fromCols HprevRed Hcur i j := by rfl

/-- Reduced extraction projection $U^{(\ell)} = [0_{n \times \ell} \ \ I_n]$. -/
def sparseScExtractProj (nl nx : Type*) [DecidableEq nx] : Matrix nx (nl ⊕ nx) ℝ :=
  Matrix.fromCols 0 1
lemma sparseScExtractProj_def (nl nx : Type*) [DecidableEq nx] :
    sparseScExtractProj nl nx = Matrix.fromCols 0 1 := by rfl
@[simp, grind =] lemma sparseScExtractProj_apply (nl nx : Type*) [DecidableEq nx] (i : nx)
    (j : nl ⊕ nx) :
    sparseScExtractProj nl nx i j = Matrix.fromCols (0 : Matrix nx nl ℝ) 1 i j := by rfl

/-- Sparse-prior stochastic cloning innovation $y - \bar{H}_{a,k} \hat{\bar{x}}_{a,k}^-$. -/
def sparseScInnov [Fintype nl] [Fintype nx] (HprevRed : Matrix nz nl ℝ) (Hcur : Matrix nz nx ℝ)
    (y : nz → ℝ) (xPriorRed : nl → ℝ) (xhatPred : nx → ℝ) : nz → ℝ :=
  y - sparseScAugMeasMat HprevRed Hcur *ᵥ sparseScAugPredState xPriorRed xhatPred
lemma sparseScInnov_def [Fintype nl] [Fintype nx] (HprevRed : Matrix nz nl ℝ)
    (Hcur : Matrix nz nx ℝ) (y : nz → ℝ) (xPriorRed : nl → ℝ) (xhatPred : nx → ℝ) :
    sparseScInnov HprevRed Hcur y xPriorRed xhatPred =
      y - sparseScAugMeasMat HprevRed Hcur *ᵥ sparseScAugPredState xPriorRed xhatPred := by rfl
@[simp, grind =] lemma sparseScInnov_apply [Fintype nl] [Fintype nx] (HprevRed : Matrix nz nl ℝ)
    (Hcur : Matrix nz nx ℝ) (y : nz → ℝ) (xPriorRed : nl → ℝ) (xhatPred : nx → ℝ) (i : nz) :
    sparseScInnov HprevRed Hcur y xPriorRed xhatPred i =
      (y - sparseScAugMeasMat HprevRed Hcur *ᵥ sparseScAugPredState xPriorRed xhatPred) i := by rfl

section SparseSCGain
variable [Fintype nl] [Fintype nx]
  (HprevRed : Matrix nz nl ℝ) (Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
  (Φ : Matrix nx nx ℝ) (proj : Matrix nl nx ℝ) (Pprev Ppred : Matrix nx nx ℝ)

/-- Sparse-prior SC innovation covariance $\Upsilon_k$. -/
def sparseScInnovCov : Matrix nz nz ℝ :=
  kalmanInnovCov (sparseScAugMeasMat HprevRed Hcur) R (sparseScAugPredCov Φ proj Pprev Ppred)
lemma sparseScInnovCov_def : sparseScInnovCov HprevRed Hcur R Φ proj Pprev Ppred =
    kalmanInnovCov (sparseScAugMeasMat HprevRed Hcur) R
      (sparseScAugPredCov Φ proj Pprev Ppred) := by rfl
@[simp, grind =] lemma sparseScInnovCov_apply (i j : nz) :
    sparseScInnovCov HprevRed Hcur R Φ proj Pprev Ppred i j =
      kalmanInnovCov (sparseScAugMeasMat HprevRed Hcur) R
        (sparseScAugPredCov Φ proj Pprev Ppred) i j := by rfl

section SparseSCWithInv
variable [Fintype nz] [DecidableEq nz]

/-- Full $(\ell + n) \times m$ sparse-prior SC Kalman gain. -/
noncomputable def sparseScAugGain : Matrix (nl ⊕ nx) nz ℝ :=
  kalmanFilterGain (sparseScAugMeasMat HprevRed Hcur) R (sparseScAugPredCov Φ proj Pprev Ppred)
lemma sparseScAugGain_def : sparseScAugGain HprevRed Hcur R Φ proj Pprev Ppred =
    kalmanFilterGain (sparseScAugMeasMat HprevRed Hcur) R
      (sparseScAugPredCov Φ proj Pprev Ppred) := by rfl
@[simp, grind =] lemma sparseScAugGain_apply (i : nl ⊕ nx) (j : nz) :
    sparseScAugGain HprevRed Hcur R Φ proj Pprev Ppred i j =
      kalmanFilterGain (sparseScAugMeasMat HprevRed Hcur) R
        (sparseScAugPredCov Φ proj Pprev Ppred) i j := by rfl

section SparseSCSub
variable [DecidableEq nx]

/-- Current-state $n \times m$ submatrix of the sparse-prior SC Kalman gain. -/
noncomputable def sparseScSubGain : Matrix nx nz ℝ :=
  sparseScExtractProj nl nx * sparseScAugGain HprevRed Hcur R Φ proj Pprev Ppred
lemma sparseScSubGain_def : sparseScSubGain HprevRed Hcur R Φ proj Pprev Ppred =
    sparseScExtractProj nl nx * sparseScAugGain HprevRed Hcur R Φ proj Pprev Ppred := by rfl
@[simp, grind =] lemma sparseScSubGain_apply (i : nx) (j : nz) :
    sparseScSubGain HprevRed Hcur R Φ proj Pprev Ppred i j =
      (sparseScExtractProj nl nx * sparseScAugGain HprevRed Hcur R Φ proj Pprev Ppred) i j := by rfl

/-- `sparseScSubGain` extracts the lower row block `.toRows₂` of `sparseScAugGain`. -/
lemma sparseScSubGain_eq_toRows₂ :
    sparseScSubGain HprevRed Hcur R Φ proj Pprev Ppred =
      (sparseScAugGain HprevRed Hcur R Φ proj Pprev Ppred).toRows₂ := by
  rw [sparseScSubGain_def, sparseScExtractProj_def]
  conv_lhs => rw [← Matrix.fromRows_toRows (sparseScAugGain HprevRed Hcur R Φ proj Pprev Ppred)]
  rw [Matrix.fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add]

/-- Block-column formula matching Eq. (69) of `arXiv:2508.21260v2` for `sparseScSubGain`. -/
lemma sparseScSubGain_eq_fromCols :
    sparseScSubGain HprevRed Hcur R Φ proj Pprev Ppred =
      (Matrix.fromCols (Φ * sparseColCov proj Pprev) Ppred *
          (sparseScAugMeasMat HprevRed Hcur)ᵀ) *
        (sparseScInnovCov HprevRed Hcur R Φ proj Pprev Ppred)⁻¹ := by
  rw [sparseScSubGain_def, sparseScAugGain_def, kalmanFilterGain_eq_mul_inv_kalmanInnovCov,
    ← sparseScInnovCov_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sparseScExtractProj_def,
    sparseScAugPredCov_def, Matrix.fromCols_mul_fromBlocks]
  simp only [Matrix.zero_mul, Matrix.one_mul, zero_add]

/-- Sparse-prior SC state update. -/
noncomputable def sparseScStateUpdate (y : nz → ℝ) (xPriorRed : nl → ℝ) (xhatPred : nx → ℝ) :
    nx → ℝ :=
  xhatPred + sparseScSubGain HprevRed Hcur R Φ proj Pprev Ppred *ᵥ
    sparseScInnov HprevRed Hcur y xPriorRed xhatPred
lemma sparseScStateUpdate_def (y : nz → ℝ) (xPriorRed : nl → ℝ) (xhatPred : nx → ℝ) :
    sparseScStateUpdate HprevRed Hcur R Φ proj Pprev Ppred y xPriorRed xhatPred =
      xhatPred + sparseScSubGain HprevRed Hcur R Φ proj Pprev Ppred *ᵥ
        sparseScInnov HprevRed Hcur y xPriorRed xhatPred := by rfl
@[simp, grind =] lemma sparseScStateUpdate_apply (y : nz → ℝ) (xPriorRed : nl → ℝ)
    (xhatPred : nx → ℝ) (i : nx) :
    sparseScStateUpdate HprevRed Hcur R Φ proj Pprev Ppred y xPriorRed xhatPred i =
      (xhatPred + sparseScSubGain HprevRed Hcur R Φ proj Pprev Ppred *ᵥ
        sparseScInnov HprevRed Hcur y xPriorRed xhatPred) i := by rfl

/-- Sparse-prior SC Joseph covariance update. -/
noncomputable def sparseScSubCovUpdate : Matrix nx nx ℝ :=
  let U := sparseScExtractProj nl nx
  let Haug := sparseScAugMeasMat HprevRed Hcur
  let K := sparseScSubGain HprevRed Hcur R Φ proj Pprev Ppred
  (U - K * Haug) * sparseScAugPredCov Φ proj Pprev Ppred * (U - K * Haug)ᵀ + K * R * Kᵀ
lemma sparseScSubCovUpdate_def :
    sparseScSubCovUpdate HprevRed Hcur R Φ proj Pprev Ppred =
      (sparseScExtractProj nl nx -
          sparseScSubGain HprevRed Hcur R Φ proj Pprev Ppred * sparseScAugMeasMat HprevRed Hcur) *
        sparseScAugPredCov Φ proj Pprev Ppred *
        (sparseScExtractProj nl nx -
          sparseScSubGain HprevRed Hcur R Φ proj Pprev Ppred * sparseScAugMeasMat HprevRed Hcur)ᵀ +
        sparseScSubGain HprevRed Hcur R Φ proj Pprev Ppred * R *
          (sparseScSubGain HprevRed Hcur R Φ proj Pprev Ppred)ᵀ := by rfl
@[simp, grind =] lemma sparseScSubCovUpdate_apply (i j : nx) :
    sparseScSubCovUpdate HprevRed Hcur R Φ proj Pprev Ppred i j =
      ((sparseScExtractProj nl nx -
          sparseScSubGain HprevRed Hcur R Φ proj Pprev Ppred * sparseScAugMeasMat HprevRed Hcur) *
        sparseScAugPredCov Φ proj Pprev Ppred *
        (sparseScExtractProj nl nx -
          sparseScSubGain HprevRed Hcur R Φ proj Pprev Ppred * sparseScAugMeasMat HprevRed Hcur)ᵀ +
        sparseScSubGain HprevRed Hcur R Φ proj Pprev Ppred * R *
          (sparseScSubGain HprevRed Hcur R Φ proj Pprev Ppred)ᵀ) i j := by rfl
end SparseSCSub
end SparseSCWithInv
end SparseSCGain
end SparseSC

/-! ### 3. Sparse-Prior Forward-Time DSKF Operators -/

section SparseFwdDSKF
variable {nx nl nu nz : Type*} [Fintype nx] [Fintype nl]

/-- Sparse-prior forward-time DSKF innovation. -/
def sparseFwdInnov [Fintype nu] (HprevRed : Matrix nz nl ℝ) (Hcur : Matrix nz nx ℝ)
    (Φ : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (u : nu → ℝ) (y : nz → ℝ)
    (xPriorRed : nl → ℝ) (xhatPrev : nx → ℝ) : nz → ℝ :=
  y - HprevRed *ᵥ xPriorRed - Hcur *ᵥ predState Φ B u xhatPrev
lemma sparseFwdInnov_def [Fintype nu] (HprevRed : Matrix nz nl ℝ) (Hcur : Matrix nz nx ℝ)
    (Φ : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (u : nu → ℝ) (y : nz → ℝ)
    (xPriorRed : nl → ℝ) (xhatPrev : nx → ℝ) :
    sparseFwdInnov HprevRed Hcur Φ B u y xPriorRed xhatPrev =
      y - HprevRed *ᵥ xPriorRed - Hcur *ᵥ predState Φ B u xhatPrev := by rfl
@[simp, grind =] lemma sparseFwdInnov_apply [Fintype nu] (HprevRed : Matrix nz nl ℝ)
    (Hcur : Matrix nz nx ℝ) (Φ : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (u : nu → ℝ)
    (y : nz → ℝ) (xPriorRed : nl → ℝ) (xhatPrev : nx → ℝ) (i : nz) :
    sparseFwdInnov HprevRed Hcur Φ B u y xPriorRed xhatPrev i =
      (y - HprevRed *ᵥ xPriorRed - Hcur *ᵥ predState Φ B u xhatPrev) i := by rfl

/-- Sparse-prior forward-time DSKF cross-covariance factor $\mathcal{M}_k$. -/
def sparseFwdM (HprevRed : Matrix nz nl ℝ) (Hcur : Matrix nz nx ℝ) (Φ : Matrix nx nx ℝ)
    (proj : Matrix nl nx ℝ) (Pprev Ppred : Matrix nx nx ℝ) : Matrix nz nx ℝ :=
  Hcur * Ppred + HprevRed * (sparseColCov proj Pprev)ᵀ * Φᵀ
lemma sparseFwdM_def (HprevRed : Matrix nz nl ℝ) (Hcur : Matrix nz nx ℝ) (Φ : Matrix nx nx ℝ)
    (proj : Matrix nl nx ℝ) (Pprev Ppred : Matrix nx nx ℝ) :
    sparseFwdM HprevRed Hcur Φ proj Pprev Ppred =
      Hcur * Ppred + HprevRed * (sparseColCov proj Pprev)ᵀ * Φᵀ := by rfl
@[simp, grind =] lemma sparseFwdM_apply (HprevRed : Matrix nz nl ℝ) (Hcur : Matrix nz nx ℝ)
    (Φ : Matrix nx nx ℝ) (proj : Matrix nl nx ℝ) (Pprev Ppred : Matrix nx nx ℝ) (i : nz) (j : nx) :
    sparseFwdM HprevRed Hcur Φ proj Pprev Ppred i j =
      (Hcur * Ppred + HprevRed * (sparseColCov proj Pprev)ᵀ * Φᵀ) i j := by rfl

section SparseFwdShared
variable (HprevRed : Matrix nz nl ℝ) (Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
  (Φ : Matrix nx nx ℝ) (proj : Matrix nl nx ℝ) (Pprev Ppred : Matrix nx nx ℝ)

/-- Sparse-prior forward-time DSKF innovation matrix $\mathcal{L}_k$. -/
def sparseFwdL : Matrix nz nz ℝ :=
  Hcur * Ppred * Hcurᵀ + HprevRed * sparsePriorCov proj Pprev * HprevRedᵀ +
    HprevRed * (sparseColCov proj Pprev)ᵀ * Φᵀ * Hcurᵀ +
    Hcur * Φ * sparseColCov proj Pprev * HprevRedᵀ + R
lemma sparseFwdL_def : sparseFwdL HprevRed Hcur R Φ proj Pprev Ppred =
    Hcur * Ppred * Hcurᵀ + HprevRed * sparsePriorCov proj Pprev * HprevRedᵀ +
      HprevRed * (sparseColCov proj Pprev)ᵀ * Φᵀ * Hcurᵀ +
      Hcur * Φ * sparseColCov proj Pprev * HprevRedᵀ + R := by rfl
@[simp, grind =] lemma sparseFwdL_apply (i j : nz) :
    sparseFwdL HprevRed Hcur R Φ proj Pprev Ppred i j =
      (Hcur * Ppred * Hcurᵀ + HprevRed * sparsePriorCov proj Pprev * HprevRedᵀ +
        HprevRed * (sparseColCov proj Pprev)ᵀ * Φᵀ * Hcurᵀ +
        Hcur * Φ * sparseColCov proj Pprev * HprevRedᵀ + R) i j := by rfl

section SparseFwdWithInv
variable [Fintype nz] [DecidableEq nz]

/-- Sparse-prior forward-time DSKF Kalman gain. -/
noncomputable def sparseFwdGain : Matrix nx nz ℝ :=
  (sparseFwdM HprevRed Hcur Φ proj Pprev Ppred)ᵀ *
    (sparseFwdL HprevRed Hcur R Φ proj Pprev Ppred)⁻¹
lemma sparseFwdGain_def : sparseFwdGain HprevRed Hcur R Φ proj Pprev Ppred =
    (sparseFwdM HprevRed Hcur Φ proj Pprev Ppred)ᵀ *
      (sparseFwdL HprevRed Hcur R Φ proj Pprev Ppred)⁻¹ := by rfl
@[simp, grind =] lemma sparseFwdGain_apply (i : nx) (j : nz) :
    sparseFwdGain HprevRed Hcur R Φ proj Pprev Ppred i j =
      ((sparseFwdM HprevRed Hcur Φ proj Pprev Ppred)ᵀ *
        (sparseFwdL HprevRed Hcur R Φ proj Pprev Ppred)⁻¹) i j := by rfl

/-- Sparse-prior forward-time DSKF state update. -/
noncomputable def sparseFwdStateUpdate [Fintype nu] (B : Matrix nx nu ℝ) (u : nu → ℝ)
    (y : nz → ℝ) (xPriorRed : nl → ℝ) (xhatPrev : nx → ℝ) : nx → ℝ :=
  predState Φ B u xhatPrev + sparseFwdGain HprevRed Hcur R Φ proj Pprev Ppred *ᵥ
    sparseFwdInnov HprevRed Hcur Φ B u y xPriorRed xhatPrev
lemma sparseFwdStateUpdate_def [Fintype nu] (B : Matrix nx nu ℝ) (u : nu → ℝ) (y : nz → ℝ)
    (xPriorRed : nl → ℝ) (xhatPrev : nx → ℝ) :
    sparseFwdStateUpdate HprevRed Hcur R Φ proj Pprev Ppred B u y xPriorRed xhatPrev =
      predState Φ B u xhatPrev + sparseFwdGain HprevRed Hcur R Φ proj Pprev Ppred *ᵥ
        sparseFwdInnov HprevRed Hcur Φ B u y xPriorRed xhatPrev := by rfl
@[simp, grind =] lemma sparseFwdStateUpdate_apply [Fintype nu] (B : Matrix nx nu ℝ)
    (u : nu → ℝ) (y : nz → ℝ) (xPriorRed : nl → ℝ) (xhatPrev : nx → ℝ) (i : nx) :
    sparseFwdStateUpdate HprevRed Hcur R Φ proj Pprev Ppred B u y xPriorRed xhatPrev i =
      (predState Φ B u xhatPrev + sparseFwdGain HprevRed Hcur R Φ proj Pprev Ppred *ᵥ
        sparseFwdInnov HprevRed Hcur Φ B u y xPriorRed xhatPrev) i := by rfl

/-- Sparse-prior forward-time DSKF covariance update. -/
noncomputable def sparseFwdCovUpdate : Matrix nx nx ℝ :=
  Ppred - sparseFwdGain HprevRed Hcur R Φ proj Pprev Ppred *
    sparseFwdM HprevRed Hcur Φ proj Pprev Ppred
lemma sparseFwdCovUpdate_def : sparseFwdCovUpdate HprevRed Hcur R Φ proj Pprev Ppred =
    Ppred - sparseFwdGain HprevRed Hcur R Φ proj Pprev Ppred *
      sparseFwdM HprevRed Hcur Φ proj Pprev Ppred := by rfl
@[simp, grind =] lemma sparseFwdCovUpdate_apply (i j : nx) :
    sparseFwdCovUpdate HprevRed Hcur R Φ proj Pprev Ppred i j =
      (Ppred - sparseFwdGain HprevRed Hcur R Φ proj Pprev Ppred *
        sparseFwdM HprevRed Hcur Φ proj Pprev Ppred) i j := by rfl
end SparseFwdWithInv
end SparseFwdShared
end SparseFwdDSKF

/-! ### 4. Sparse-Prior Backward-Time DSKF Operators -/

section SparseBwdDSKF
variable {nx nl nu nz : Type*} [Fintype nx]

/-- First $\ell$ rows of the inverse state transition matrix $\Phi_{j,k}^{(\ell)} = \Pi
\Phi_{j,k}$. -/
def sparseBwdPhiInv (proj : Matrix nl nx ℝ) (Φinv : Matrix nx nx ℝ) : Matrix nl nx ℝ :=
  proj * Φinv
lemma sparseBwdPhiInv_def (proj : Matrix nl nx ℝ) (Φinv : Matrix nx nx ℝ) :
    sparseBwdPhiInv proj Φinv = proj * Φinv := by rfl
@[simp, grind =] lemma sparseBwdPhiInv_apply (proj : Matrix nl nx ℝ) (Φinv : Matrix nx nx ℝ)
    (i : nl) (j : nx) : sparseBwdPhiInv proj Φinv i j = (proj * Φinv) i j := by rfl

section SparseBwdWithNl
variable [Fintype nl]

/-- Sparse-prior backward DSKF pulled-back matrix $\mathcal{J}_k = H_{j,k}^{(\ell)}
\Phi_{j,k}^{(\ell)}$. -/
def sparseBwdJ (HprevRed : Matrix nz nl ℝ) (proj : Matrix nl nx ℝ) (Φinv : Matrix nx nx ℝ) :
    Matrix nz nx ℝ := HprevRed * sparseBwdPhiInv proj Φinv
lemma sparseBwdJ_def (HprevRed : Matrix nz nl ℝ) (proj : Matrix nl nx ℝ) (Φinv : Matrix nx nx ℝ) :
    sparseBwdJ HprevRed proj Φinv = HprevRed * sparseBwdPhiInv proj Φinv := by rfl
@[simp, grind =] lemma sparseBwdJ_apply (HprevRed : Matrix nz nl ℝ) (proj : Matrix nl nx ℝ)
    (Φinv : Matrix nx nx ℝ) (i : nz) (j : nx) :
    sparseBwdJ HprevRed proj Φinv i j = (HprevRed * sparseBwdPhiInv proj Φinv) i j := by rfl

/-- Sparse-prior backward DSKF effective measurement matrix $\mathcal{H}_k = \mathcal{J}_k +
H_{k,k}$. -/
def sparseBwdH (HprevRed : Matrix nz nl ℝ) (Hcur : Matrix nz nx ℝ) (proj : Matrix nl nx ℝ)
    (Φinv : Matrix nx nx ℝ) : Matrix nz nx ℝ := sparseBwdJ HprevRed proj Φinv + Hcur
lemma sparseBwdH_def (HprevRed : Matrix nz nl ℝ) (Hcur : Matrix nz nx ℝ) (proj : Matrix nl nx ℝ)
    (Φinv : Matrix nx nx ℝ) :
    sparseBwdH HprevRed Hcur proj Φinv = sparseBwdJ HprevRed proj Φinv + Hcur := by rfl
@[simp, grind =] lemma sparseBwdH_apply (HprevRed : Matrix nz nl ℝ) (Hcur : Matrix nz nx ℝ)
    (proj : Matrix nl nx ℝ) (Φinv : Matrix nx nx ℝ) (i : nz) (j : nx) :
    sparseBwdH HprevRed Hcur proj Φinv i j = (sparseBwdJ HprevRed proj Φinv + Hcur) i j := by rfl

/-- Sparse-prior backward DSKF cross-covariance factor $\mathcal{N}_k = \mathcal{J}_k S_k$. -/
def sparseBwdN (HprevRed : Matrix nz nl ℝ) (proj : Matrix nl nx ℝ) (Φinv S : Matrix nx nx ℝ) :
    Matrix nz nx ℝ := sparseBwdJ HprevRed proj Φinv * S
lemma sparseBwdN_def (HprevRed : Matrix nz nl ℝ) (proj : Matrix nl nx ℝ)
    (Φinv S : Matrix nx nx ℝ) :
    sparseBwdN HprevRed proj Φinv S = sparseBwdJ HprevRed proj Φinv * S := by rfl
@[simp, grind =] lemma sparseBwdN_apply (HprevRed : Matrix nz nl ℝ) (proj : Matrix nl nx ℝ)
    (Φinv S : Matrix nx nx ℝ) (i : nz) (j : nx) :
    sparseBwdN HprevRed proj Φinv S i j = (sparseBwdJ HprevRed proj Φinv * S) i j := by rfl

/-- Sparse-prior backward DSKF effective noise covariance $\mathcal{R}_k = \mathcal{J}_k S_k
\mathcal{J}_k^\top + R_k$. -/
def sparseBwdR (HprevRed : Matrix nz nl ℝ) (R : Matrix nz nz ℝ) (proj : Matrix nl nx ℝ)
    (Φinv S : Matrix nx nx ℝ) : Matrix nz nz ℝ :=
  sparseBwdJ HprevRed proj Φinv * S * (sparseBwdJ HprevRed proj Φinv)ᵀ + R
lemma sparseBwdR_def (HprevRed : Matrix nz nl ℝ) (R : Matrix nz nz ℝ) (proj : Matrix nl nx ℝ)
    (Φinv S : Matrix nx nx ℝ) : sparseBwdR HprevRed R proj Φinv S =
      sparseBwdJ HprevRed proj Φinv * S * (sparseBwdJ HprevRed proj Φinv)ᵀ + R := by rfl
@[simp, grind =] lemma sparseBwdR_apply (HprevRed : Matrix nz nl ℝ) (R : Matrix nz nz ℝ)
    (proj : Matrix nl nx ℝ) (Φinv S : Matrix nx nx ℝ) (i j : nz) :
    sparseBwdR HprevRed R proj Φinv S i j =
      (sparseBwdJ HprevRed proj Φinv * S * (sparseBwdJ HprevRed proj Φinv)ᵀ + R) i j := by rfl

/-- Sparse-prior backward DSKF innovation. -/
def sparseBwdInnov [Fintype nu] (HprevRed : Matrix nz nl ℝ) (Hcur : Matrix nz nx ℝ)
    (proj : Matrix nl nx ℝ) (Φinv : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (u : nu → ℝ)
    (y : nz → ℝ) (xhatPred : nx → ℝ) : nz → ℝ :=
  y - sparseBwdH HprevRed Hcur proj Φinv *ᵥ xhatPred +
    sparseBwdJ HprevRed proj Φinv *ᵥ (B *ᵥ u)
lemma sparseBwdInnov_def [Fintype nu] (HprevRed : Matrix nz nl ℝ) (Hcur : Matrix nz nx ℝ)
    (proj : Matrix nl nx ℝ) (Φinv : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (u : nu → ℝ)
    (y : nz → ℝ) (xhatPred : nx → ℝ) :
    sparseBwdInnov HprevRed Hcur proj Φinv B u y xhatPred =
      y - sparseBwdH HprevRed Hcur proj Φinv *ᵥ xhatPred +
        sparseBwdJ HprevRed proj Φinv *ᵥ (B *ᵥ u) := by rfl
@[simp, grind =] lemma sparseBwdInnov_apply [Fintype nu] (HprevRed : Matrix nz nl ℝ)
    (Hcur : Matrix nz nx ℝ) (proj : Matrix nl nx ℝ) (Φinv : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (u : nu → ℝ) (y : nz → ℝ) (xhatPred : nx → ℝ) (i : nz) :
    sparseBwdInnov HprevRed Hcur proj Φinv B u y xhatPred i =
      (y - sparseBwdH HprevRed Hcur proj Φinv *ᵥ xhatPred +
        sparseBwdJ HprevRed proj Φinv *ᵥ (B *ᵥ u)) i := by rfl

section SparseBwdShared
variable (HprevRed : Matrix nz nl ℝ) (Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
  (proj : Matrix nl nx ℝ) (Φinv S Ppred : Matrix nx nx ℝ)

/-- Sparse-prior backward DSKF innovation covariance. -/
def sparseBwdInnovCov : Matrix nz nz ℝ :=
  let H := sparseBwdH HprevRed Hcur proj Φinv
  let N := sparseBwdN HprevRed proj Φinv S
  H * Ppred * Hᵀ - N * Hᵀ - H * Nᵀ + sparseBwdR HprevRed R proj Φinv S
lemma sparseBwdInnovCov_def : sparseBwdInnovCov HprevRed Hcur R proj Φinv S Ppred =
    sparseBwdH HprevRed Hcur proj Φinv * Ppred * (sparseBwdH HprevRed Hcur proj Φinv)ᵀ -
      sparseBwdN HprevRed proj Φinv S * (sparseBwdH HprevRed Hcur proj Φinv)ᵀ -
      sparseBwdH HprevRed Hcur proj Φinv * (sparseBwdN HprevRed proj Φinv S)ᵀ +
      sparseBwdR HprevRed R proj Φinv S := by rfl
@[simp, grind =] lemma sparseBwdInnovCov_apply (i j : nz) :
    sparseBwdInnovCov HprevRed Hcur R proj Φinv S Ppred i j =
      (sparseBwdH HprevRed Hcur proj Φinv * Ppred * (sparseBwdH HprevRed Hcur proj Φinv)ᵀ -
        sparseBwdN HprevRed proj Φinv S * (sparseBwdH HprevRed Hcur proj Φinv)ᵀ -
        sparseBwdH HprevRed Hcur proj Φinv * (sparseBwdN HprevRed proj Φinv S)ᵀ +
        sparseBwdR HprevRed R proj Φinv S) i j := by rfl

section SparseBwdWithInv
variable [Fintype nz] [DecidableEq nz]

/-- Sparse-prior backward DSKF Kalman gain. -/
noncomputable def sparseBwdGain : Matrix nx nz ℝ :=
  (Ppred * (sparseBwdH HprevRed Hcur proj Φinv)ᵀ - (sparseBwdN HprevRed proj Φinv S)ᵀ) *
    (sparseBwdInnovCov HprevRed Hcur R proj Φinv S Ppred)⁻¹
lemma sparseBwdGain_def : sparseBwdGain HprevRed Hcur R proj Φinv S Ppred =
    (Ppred * (sparseBwdH HprevRed Hcur proj Φinv)ᵀ - (sparseBwdN HprevRed proj Φinv S)ᵀ) *
      (sparseBwdInnovCov HprevRed Hcur R proj Φinv S Ppred)⁻¹ := by rfl
@[simp, grind =] lemma sparseBwdGain_apply (i : nx) (j : nz) :
    sparseBwdGain HprevRed Hcur R proj Φinv S Ppred i j =
      ((Ppred * (sparseBwdH HprevRed Hcur proj Φinv)ᵀ - (sparseBwdN HprevRed proj Φinv S)ᵀ) *
        (sparseBwdInnovCov HprevRed Hcur R proj Φinv S Ppred)⁻¹) i j := by rfl

/-- Sparse-prior backward DSKF state update. -/
noncomputable def sparseBwdStateUpdate [Fintype nu] (B : Matrix nx nu ℝ) (u : nu → ℝ)
    (y : nz → ℝ) (xhatPred : nx → ℝ) : nx → ℝ :=
  xhatPred + sparseBwdGain HprevRed Hcur R proj Φinv S Ppred *ᵥ
    sparseBwdInnov HprevRed Hcur proj Φinv B u y xhatPred
lemma sparseBwdStateUpdate_def [Fintype nu] (B : Matrix nx nu ℝ) (u : nu → ℝ) (y : nz → ℝ)
    (xhatPred : nx → ℝ) :
    sparseBwdStateUpdate HprevRed Hcur R proj Φinv S Ppred B u y xhatPred =
      xhatPred + sparseBwdGain HprevRed Hcur R proj Φinv S Ppred *ᵥ
        sparseBwdInnov HprevRed Hcur proj Φinv B u y xhatPred := by rfl
@[simp, grind =] lemma sparseBwdStateUpdate_apply [Fintype nu] (B : Matrix nx nu ℝ)
    (u : nu → ℝ) (y : nz → ℝ) (xhatPred : nx → ℝ) (i : nx) :
    sparseBwdStateUpdate HprevRed Hcur R proj Φinv S Ppred B u y xhatPred i =
      (xhatPred + sparseBwdGain HprevRed Hcur R proj Φinv S Ppred *ᵥ
        sparseBwdInnov HprevRed Hcur proj Φinv B u y xhatPred) i := by rfl

/-- Sparse-prior backward DSKF Joseph covariance update. -/
noncomputable def sparseBwdCovUpdate [DecidableEq nx] : Matrix nx nx ℝ :=
  let H := sparseBwdH HprevRed Hcur proj Φinv
  let N := sparseBwdN HprevRed proj Φinv S
  let K := sparseBwdGain HprevRed Hcur R proj Φinv S Ppred
  (1 - K * H) * Ppred * (1 - K * H)ᵀ + (1 - K * H) * Nᵀ * Kᵀ +
    K * N * (1 - K * H)ᵀ + K * sparseBwdR HprevRed R proj Φinv S * Kᵀ
lemma sparseBwdCovUpdate_def [DecidableEq nx] :
    sparseBwdCovUpdate HprevRed Hcur R proj Φinv S Ppred =
      (1 - sparseBwdGain HprevRed Hcur R proj Φinv S Ppred * sparseBwdH HprevRed Hcur proj Φinv) *
          Ppred *
          (1 - sparseBwdGain HprevRed Hcur R proj Φinv S Ppred *
            sparseBwdH HprevRed Hcur proj Φinv)ᵀ +
        (1 - sparseBwdGain HprevRed Hcur R proj Φinv S Ppred *
            sparseBwdH HprevRed Hcur proj Φinv) *
          (sparseBwdN HprevRed proj Φinv S)ᵀ *
          (sparseBwdGain HprevRed Hcur R proj Φinv S Ppred)ᵀ +
        sparseBwdGain HprevRed Hcur R proj Φinv S Ppred * sparseBwdN HprevRed proj Φinv S *
          (1 - sparseBwdGain HprevRed Hcur R proj Φinv S Ppred *
            sparseBwdH HprevRed Hcur proj Φinv)ᵀ +
        sparseBwdGain HprevRed Hcur R proj Φinv S Ppred * sparseBwdR HprevRed R proj Φinv S *
          (sparseBwdGain HprevRed Hcur R proj Φinv S Ppred)ᵀ := by rfl
@[simp, grind =] lemma sparseBwdCovUpdate_apply [DecidableEq nx] (i j : nx) :
    sparseBwdCovUpdate HprevRed Hcur R proj Φinv S Ppred i j =
      (((1 : Matrix nx nx ℝ) -
          sparseBwdGain HprevRed Hcur R proj Φinv S Ppred * sparseBwdH HprevRed Hcur proj Φinv) *
          Ppred *
          ((1 : Matrix nx nx ℝ) -
            sparseBwdGain HprevRed Hcur R proj Φinv S Ppred *
              sparseBwdH HprevRed Hcur proj Φinv)ᵀ +
        ((1 : Matrix nx nx ℝ) -
          sparseBwdGain HprevRed Hcur R proj Φinv S Ppred * sparseBwdH HprevRed Hcur proj Φinv) *
          (sparseBwdN HprevRed proj Φinv S)ᵀ *
          (sparseBwdGain HprevRed Hcur R proj Φinv S Ppred)ᵀ +
        sparseBwdGain HprevRed Hcur R proj Φinv S Ppred * sparseBwdN HprevRed proj Φinv S *
          ((1 : Matrix nx nx ℝ) -
            sparseBwdGain HprevRed Hcur R proj Φinv S Ppred *
              sparseBwdH HprevRed Hcur proj Φinv)ᵀ +
        sparseBwdGain HprevRed Hcur R proj Φinv S Ppred * sparseBwdR HprevRed R proj Φinv S *
          (sparseBwdGain HprevRed Hcur R proj Φinv S Ppred)ᵀ) i j := by rfl
end SparseBwdWithInv
end SparseBwdShared
end SparseBwdWithNl
end SparseBwdDSKF

/-! ### 5. Positivity and Equivalence Theorems for Sparse-Prior Filters -/

section SparseEquivalences
variable {nx nl nu nz : Type*} [Fintype nx]

private lemma sparseScAugPredCov_eq_sum [DecidableEq nx] (Φ : Matrix nx nx ℝ)
    (proj : Matrix nl nx ℝ) {S Pprev : Matrix nx nx ℝ} (hPprev : Pprev.IsSymm) :
    sparseScAugPredCov Φ proj Pprev (predCov Φ S Pprev) =
      Matrix.fromRows proj Φ * Pprev * (Matrix.fromRows proj Φ)ᵀ +
        Matrix.fromRows (0 : Matrix nl nx ℝ) 1 * S *
          (Matrix.fromRows (0 : Matrix nl nx ℝ) 1)ᵀ := by
  have h1 : Matrix.fromRows proj Φ * Pprev * (Matrix.fromRows proj Φ)ᵀ =
      Matrix.fromBlocks (proj * Pprev * projᵀ) (proj * Pprev * Φᵀ) (Φ * Pprev * projᵀ)
        (Φ * Pprev * Φᵀ) := by
    rw [Matrix.transpose_fromRows, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
  have h2 : Matrix.fromRows (0 : Matrix nl nx ℝ) 1 * S *
      (Matrix.fromRows (0 : Matrix nl nx ℝ) 1)ᵀ = Matrix.fromBlocks 0 0 0 S := by
    rw [Matrix.transpose_fromRows, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]; simp
  rw [h1, h2, Matrix.fromBlocks_add, sparseScAugPredCov_def, predCov_def, sparsePriorCov_def,
    sparseColCov_def, Matrix.transpose_mul, Matrix.transpose_transpose, hPprev.eq]
  simp [Matrix.mul_assoc]

/-- Positive semidefiniteness of `sparseScAugPredCov Φ proj Pprev (predCov Φ S Pprev)`. -/
theorem sparseScAugPredCov_posSemidef [Finite nl] (Φ : Matrix nx nx ℝ) (proj : Matrix nl nx ℝ)
    {S Pprev : Matrix nx nx ℝ} (hPprev : Pprev.PosSemidef) (hS : S.PosSemidef) :
    (sparseScAugPredCov Φ proj Pprev (predCov Φ S Pprev)).PosSemidef := by
  classical
  rw [sparseScAugPredCov_eq_sum Φ proj hPprev.isHermitian.isSymm]
  exact (hPprev.mul_mul_conjTranspose_same _).add (hS.mul_mul_conjTranspose_same _)

/-- Positive definiteness of `sparseScInnovCov` at `predCov Φ S Pprev`. -/
theorem sparseScInnovCov_posDef [Fintype nl] [Finite nz] (HprevRed : Matrix nz nl ℝ)
    (Hcur : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} (Φ : Matrix nx nx ℝ) (proj : Matrix nl nx ℝ)
    {S Pprev : Matrix nx nx ℝ} (hPprev : Pprev.PosSemidef) (hS : S.PosSemidef) (hR : R.PosDef) :
    (sparseScInnovCov HprevRed Hcur R Φ proj Pprev (predCov Φ S Pprev)).PosDef := by
  rw [sparseScInnovCov_def]
  exact posDef_kalmanInnovCov _ (sparseScAugPredCov_posSemidef Φ proj hPprev hS) hR

private lemma sparseScAugPredCov_isSymm (Φ : Matrix nx nx ℝ) (proj : Matrix nl nx ℝ)
    {Pprev Ppred : Matrix nx nx ℝ} (hPprev : Pprev.IsSymm) (hPpred : Ppred.IsSymm) :
    (sparseScAugPredCov Φ proj Pprev Ppred).IsSymm := by
  rw [sparseScAugPredCov_def, Matrix.IsSymm, Matrix.fromBlocks_transpose, sparsePriorCov_def,
    sparseColCov_def]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hPprev.eq, hPpred.eq,
    Matrix.mul_assoc]

private lemma lift_mul_scAugPredCov_mul_transpose [DecidableEq nx] (Φ : Matrix nx nx ℝ)
    (proj : Matrix nl nx ℝ) {Pprev : Matrix nx nx ℝ} (hPprev : Pprev.IsSymm)
    (Ppred : Matrix nx nx ℝ) :
    Matrix.fromBlocks proj (0 : Matrix nl nx ℝ) 0 1 * scAugPredCov Φ Pprev Ppred *
        (Matrix.fromBlocks proj (0 : Matrix nl nx ℝ) 0 1)ᵀ =
      sparseScAugPredCov Φ proj Pprev Ppred := by
  rw [scAugPredCov_def, sparseScAugPredCov_def, sparsePriorCov_def, sparseColCov_def,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.transpose_mul, Matrix.transpose_transpose, hPprev.eq]
  simp [Matrix.mul_assoc]

section WithFintypeNl
variable [Fintype nl]

private lemma sparseScAugMeasMat_mul_lift [DecidableEq nx] (HprevRed : Matrix nz nl ℝ)
    (Hcur : Matrix nz nx ℝ) (proj : Matrix nl nx ℝ) :
    sparseScAugMeasMat HprevRed Hcur * Matrix.fromBlocks proj (0 : Matrix nl nx ℝ) 0 1 =
      scAugMeasMat (HprevRed * proj) Hcur := by
  rw [sparseScAugMeasMat_def, scAugMeasMat_def, Matrix.fromCols_mul_fromBlocks]; simp

private lemma sparseScExtractProj_mul_lift [DecidableEq nx] (proj : Matrix nl nx ℝ) :
    sparseScExtractProj nl nx * Matrix.fromBlocks proj (0 : Matrix nl nx ℝ) 0 1 =
      scExtractProj nx := by
  rw [sparseScExtractProj_def, scExtractProj_def, Matrix.fromCols_mul_fromBlocks]; simp

section WithFactor
variable (Hprev : Matrix nz nx ℝ) (HprevRed : Matrix nz nl ℝ) (Hcur : Matrix nz nx ℝ)
  (R : Matrix nz nz ℝ) (Φ : Matrix nx nx ℝ) (proj : Matrix nl nx ℝ)
  (hH : Hprev = HprevRed * proj)
include hH

/-- Equivalence of sparse-prior and full SC innovations. -/
theorem sparseScInnov_eq_scInnov (y : nz → ℝ) (xhatPrev xhatPred : nx → ℝ) :
    sparseScInnov HprevRed Hcur y (proj *ᵥ xhatPrev) xhatPred =
      scInnov Hprev Hcur y xhatPrev xhatPred := by
  rw [sparseScInnov_def, scInnov_def, sparseScAugMeasMat_def, scAugMeasMat_def,
    sparseScAugPredState_def, scAugPredState_def, Matrix.fromCols_mulVec_sumElim,
    Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_mulVec, ← hH]

/-- Equivalence of `sparseFwdInnov` and `fwdInnov`. -/
theorem sparseFwdInnov_eq_fwdInnov [Fintype nu] (B : Matrix nx nu ℝ) (u : nu → ℝ) (y : nz → ℝ)
    (xhatPrev : nx → ℝ) :
    sparseFwdInnov HprevRed Hcur Φ B u y (proj *ᵥ xhatPrev) xhatPrev =
      fwdInnov Hprev Hcur Φ B u y xhatPrev := by
  rw [sparseFwdInnov_def, fwdInnov_def, predState_def, Matrix.mulVec_mulVec, ← hH,
    Matrix.mulVec_add, Matrix.add_mulVec, Matrix.mulVec_mulVec]; abel

section WithSymm
variable {Pprev : Matrix nx nx ℝ} (hPprev : Pprev.IsSymm)
include hPprev

/-- Equivalence of sparse-prior and full SC innovation covariances. -/
theorem sparseScInnovCov_eq_scInnovCov (Ppred : Matrix nx nx ℝ) :
    sparseScInnovCov HprevRed Hcur R Φ proj Pprev Ppred =
      scInnovCov Hprev Hcur R Φ Pprev Ppred := by
  classical
  have hHaug : sparseScAugMeasMat HprevRed Hcur * Matrix.fromBlocks proj (0 : Matrix nl nx ℝ) 0 1 =
      scAugMeasMat Hprev Hcur := by rw [sparseScAugMeasMat_mul_lift, ← hH]
  rw [sparseScInnovCov_def, scInnovCov_def, kalmanInnovCov_def, kalmanInnovCov_def,
    ← lift_mul_scAugPredCov_mul_transpose Φ proj hPprev Ppred, ← hHaug]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Relation between full augmented sparse-prior and standard SC Kalman gains. -/
theorem sparseScAugGain_eq_mul_scAugGain [Fintype nz] [DecidableEq nz] [DecidableEq nx]
    (Ppred : Matrix nx nx ℝ) :
    sparseScAugGain HprevRed Hcur R Φ proj Pprev Ppred =
      Matrix.fromBlocks proj (0 : Matrix nl nx ℝ) 0 1 * scAugGain Hprev Hcur R Φ Pprev Ppred := by
  have hHt : (Matrix.fromBlocks proj (0 : Matrix nl nx ℝ) 0 1)ᵀ *
      (sparseScAugMeasMat HprevRed Hcur)ᵀ = (scAugMeasMat Hprev Hcur)ᵀ := by
    rw [← Matrix.transpose_mul, sparseScAugMeasMat_mul_lift, ← hH]
  rw [sparseScAugGain_def, scAugGain_def, kalmanFilterGain_eq_mul_inv_kalmanInnovCov,
    kalmanFilterGain_eq_mul_inv_kalmanInnovCov, ← sparseScInnovCov_def, ← scInnovCov_def,
    sparseScInnovCov_eq_scInnovCov Hprev HprevRed Hcur R Φ proj hH hPprev Ppred,
    ← lift_mul_scAugPredCov_mul_transpose Φ proj hPprev Ppred,
    Matrix.mul_assoc (Matrix.fromBlocks proj (0 : Matrix nl nx ℝ) 0 1 *
      scAugPredCov Φ Pprev Ppred), hHt]
  simp only [Matrix.mul_assoc]

/-- Equivalence of sparse-prior and full SC current-state Kalman gains. -/
theorem sparseScSubGain_eq_scSubGain [Fintype nz] [DecidableEq nz] [DecidableEq nx]
    (Ppred : Matrix nx nx ℝ) :
    sparseScSubGain HprevRed Hcur R Φ proj Pprev Ppred =
      scSubGain Hprev Hcur R Φ Pprev Ppred := by
  rw [sparseScSubGain_def, scSubGain_def,
    sparseScAugGain_eq_mul_scAugGain Hprev HprevRed Hcur R Φ proj hH hPprev Ppred,
    ← Matrix.mul_assoc, sparseScExtractProj_mul_lift]

/-- Equivalence of sparse-prior and full SC state updates. -/
theorem sparseScStateUpdate_eq_scStateUpdate [Fintype nz] [DecidableEq nz] [DecidableEq nx]
    (Ppred : Matrix nx nx ℝ) (y : nz → ℝ) (xhatPrev xhatPred : nx → ℝ) :
    sparseScStateUpdate HprevRed Hcur R Φ proj Pprev Ppred y (proj *ᵥ xhatPrev) xhatPred =
      scStateUpdate Hprev Hcur R Φ Pprev Ppred y xhatPrev xhatPred := by
  rw [sparseScStateUpdate_def, scStateUpdate_def,
    sparseScSubGain_eq_scSubGain Hprev HprevRed Hcur R Φ proj hH hPprev Ppred,
    sparseScInnov_eq_scInnov Hprev HprevRed Hcur proj hH y xhatPrev xhatPred]

/-- Equivalence of sparse-prior and full SC posterior covariance updates. -/
theorem sparseScSubCovUpdate_eq_scSubCovUpdate [Fintype nz] [DecidableEq nz] [DecidableEq nx]
    (Ppred : Matrix nx nx ℝ) :
    sparseScSubCovUpdate HprevRed Hcur R Φ proj Pprev Ppred =
      scSubCovUpdate Hprev Hcur R Φ Pprev Ppred := by
  let T : Matrix (nl ⊕ nx) (nx ⊕ nx) ℝ := Matrix.fromBlocks proj 0 0 1
  have hL : (sparseScExtractProj nl nx -
      scSubGain Hprev Hcur R Φ Pprev Ppred * sparseScAugMeasMat HprevRed Hcur) * T =
      scExtractProj nx - scSubGain Hprev Hcur R Φ Pprev Ppred * scAugMeasMat Hprev Hcur := by
    dsimp [T]
    rw [Matrix.sub_mul, sparseScExtractProj_mul_lift, Matrix.mul_assoc,
      sparseScAugMeasMat_mul_lift, ← hH]
  have hR : Tᵀ * (sparseScExtractProj nl nx -
      scSubGain Hprev Hcur R Φ Pprev Ppred * sparseScAugMeasMat HprevRed Hcur)ᵀ =
      (scExtractProj nx - scSubGain Hprev Hcur R Φ Pprev Ppred * scAugMeasMat Hprev Hcur)ᵀ := by
    rw [← Matrix.transpose_mul, hL]
  rw [sparseScSubCovUpdate_def, scSubCovUpdate_def,
    sparseScSubGain_eq_scSubGain Hprev HprevRed Hcur R Φ proj hH hPprev Ppred,
    ← lift_mul_scAugPredCov_mul_transpose Φ proj hPprev Ppred]
  have hassoc : (sparseScExtractProj nl nx -
      scSubGain Hprev Hcur R Φ Pprev Ppred * sparseScAugMeasMat HprevRed Hcur) *
      (T * scAugPredCov Φ Pprev Ppred * Tᵀ) *
      (sparseScExtractProj nl nx -
        scSubGain Hprev Hcur R Φ Pprev Ppred * sparseScAugMeasMat HprevRed Hcur)ᵀ =
      ((sparseScExtractProj nl nx -
          scSubGain Hprev Hcur R Φ Pprev Ppred * sparseScAugMeasMat HprevRed Hcur) * T) *
        scAugPredCov Φ Pprev Ppred *
        (Tᵀ * (sparseScExtractProj nl nx -
          scSubGain Hprev Hcur R Φ Pprev Ppred * sparseScAugMeasMat HprevRed Hcur)ᵀ) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hL, hR]

/-- Equivalence of `sparseFwdM` and `fwdM`. -/
theorem sparseFwdM_eq_fwdM (Ppred : Matrix nx nx ℝ) :
    sparseFwdM HprevRed Hcur Φ proj Pprev Ppred = fwdM Hprev Hcur Φ Pprev Ppred := by
  rw [sparseFwdM_def, fwdM_def, sparseColCov_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    hPprev.eq, hH]; simp only [Matrix.mul_assoc]

/-- Equivalence of `sparseFwdL` and `fwdL`. -/
theorem sparseFwdL_eq_fwdL (Ppred : Matrix nx nx ℝ) :
    sparseFwdL HprevRed Hcur R Φ proj Pprev Ppred = fwdL Hprev Hcur R Φ Pprev Ppred := by
  rw [sparseFwdL_def, fwdL_def, sparsePriorCov_def, sparseColCov_def, Matrix.transpose_mul,
    Matrix.transpose_transpose, hPprev.eq, hH]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Equivalence of `sparseFwdGain` and `fwdGain`. -/
theorem sparseFwdGain_eq_fwdGain [Fintype nz] [DecidableEq nz] (Ppred : Matrix nx nx ℝ) :
    sparseFwdGain HprevRed Hcur R Φ proj Pprev Ppred = fwdGain Hprev Hcur R Φ Pprev Ppred := by
  rw [sparseFwdGain_def, fwdGain_def,
    sparseFwdM_eq_fwdM Hprev HprevRed Hcur Φ proj hH hPprev Ppred,
    sparseFwdL_eq_fwdL Hprev HprevRed Hcur R Φ proj hH hPprev Ppred]

/-- Equivalence of `sparseFwdStateUpdate` and `fwdStateUpdate`. -/
theorem sparseFwdStateUpdate_eq_fwdStateUpdate [Fintype nz] [DecidableEq nz] [Fintype nu]
    (Ppred : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (u : nu → ℝ) (y : nz → ℝ)
    (xhatPrev : nx → ℝ) :
    sparseFwdStateUpdate HprevRed Hcur R Φ proj Pprev Ppred B u y (proj *ᵥ xhatPrev) xhatPrev =
      fwdStateUpdate Hprev Hcur R Φ Pprev Ppred B u y xhatPrev := by
  rw [sparseFwdStateUpdate_def, fwdStateUpdate_def,
    sparseFwdGain_eq_fwdGain Hprev HprevRed Hcur R Φ proj hH hPprev Ppred,
    sparseFwdInnov_eq_fwdInnov Hprev HprevRed Hcur Φ proj hH B u y xhatPrev]

/-- Equivalence of `sparseFwdCovUpdate` and `fwdCovUpdate`. -/
theorem sparseFwdCovUpdate_eq_fwdCovUpdate [Fintype nz] [DecidableEq nz]
    (Ppred : Matrix nx nx ℝ) :
    sparseFwdCovUpdate HprevRed Hcur R Φ proj Pprev Ppred =
      fwdCovUpdate Hprev Hcur R Φ Pprev Ppred := by
  rw [sparseFwdCovUpdate_def, fwdCovUpdate_def,
    sparseFwdGain_eq_fwdGain Hprev HprevRed Hcur R Φ proj hH hPprev Ppred,
    sparseFwdM_eq_fwdM Hprev HprevRed Hcur Φ proj hH hPprev Ppred]

end WithSymm

/-- Equivalence of `sparseBwdJ` and `bwdJ`. -/
theorem sparseBwdJ_eq_bwdJ (Φinv : Matrix nx nx ℝ) :
    sparseBwdJ HprevRed proj Φinv = bwdJ Hprev Φinv := by
  rw [sparseBwdJ_def, sparseBwdPhiInv_def, bwdJ_def, ← Matrix.mul_assoc, ← hH]

/-- Equivalence of `sparseBwdH` and `bwdH`. -/
theorem sparseBwdH_eq_bwdH (Φinv : Matrix nx nx ℝ) :
    sparseBwdH HprevRed Hcur proj Φinv = bwdH Hprev Hcur Φinv := by
  rw [sparseBwdH_def, bwdH_def, sparseBwdJ_eq_bwdJ Hprev HprevRed proj hH Φinv]

/-- Equivalence of `sparseBwdN` and `bwdN`. -/
theorem sparseBwdN_eq_bwdN (Φinv S : Matrix nx nx ℝ) :
    sparseBwdN HprevRed proj Φinv S = bwdN Hprev Φinv S := by
  rw [sparseBwdN_def, bwdN_def, sparseBwdJ_eq_bwdJ Hprev HprevRed proj hH Φinv]

/-- Equivalence of `sparseBwdR` and `bwdR`. -/
theorem sparseBwdR_eq_bwdR (Φinv S : Matrix nx nx ℝ) :
    sparseBwdR HprevRed R proj Φinv S = bwdR Hprev R Φinv S := by
  rw [sparseBwdR_def, bwdR_def, sparseBwdJ_eq_bwdJ Hprev HprevRed proj hH Φinv]

/-- Equivalence of `sparseBwdInnov` and `bwdInnov`. -/
theorem sparseBwdInnov_eq_bwdInnov [Fintype nu] (Φinv : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (u : nu → ℝ) (y : nz → ℝ) (xhatPred : nx → ℝ) :
    sparseBwdInnov HprevRed Hcur proj Φinv B u y xhatPred =
      bwdInnov Hprev Hcur Φinv B u y xhatPred := by
  rw [sparseBwdInnov_def, bwdInnov_def, sparseBwdH_eq_bwdH Hprev HprevRed Hcur proj hH Φinv,
    sparseBwdJ_eq_bwdJ Hprev HprevRed proj hH Φinv]

/-- Equivalence of `sparseBwdInnovCov` and `bwdInnovCov`. -/
theorem sparseBwdInnovCov_eq_bwdInnovCov (Φinv S Ppred : Matrix nx nx ℝ) :
    sparseBwdInnovCov HprevRed Hcur R proj Φinv S Ppred =
      bwdInnovCov Hprev Hcur R Φinv S Ppred := by
  rw [sparseBwdInnovCov_def, bwdInnovCov_def,
    sparseBwdH_eq_bwdH Hprev HprevRed Hcur proj hH Φinv,
    sparseBwdN_eq_bwdN Hprev HprevRed proj hH Φinv S,
    sparseBwdR_eq_bwdR Hprev HprevRed R proj hH Φinv S]

/-- Equivalence of `sparseBwdGain` and `bwdGain`. -/
theorem sparseBwdGain_eq_bwdGain [Fintype nz] [DecidableEq nz] (Φinv S Ppred : Matrix nx nx ℝ) :
    sparseBwdGain HprevRed Hcur R proj Φinv S Ppred = bwdGain Hprev Hcur R Φinv S Ppred := by
  rw [sparseBwdGain_def, bwdGain_def, sparseBwdH_eq_bwdH Hprev HprevRed Hcur proj hH Φinv,
    sparseBwdN_eq_bwdN Hprev HprevRed proj hH Φinv S,
    sparseBwdInnovCov_eq_bwdInnovCov Hprev HprevRed Hcur R proj hH Φinv S Ppred]

/-- Equivalence of `sparseBwdStateUpdate` and `bwdStateUpdate`. -/
theorem sparseBwdStateUpdate_eq_bwdStateUpdate [Fintype nz] [DecidableEq nz] [Fintype nu]
    (Φinv S Ppred : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (u : nu → ℝ) (y : nz → ℝ)
    (xhatPred : nx → ℝ) :
    sparseBwdStateUpdate HprevRed Hcur R proj Φinv S Ppred B u y xhatPred =
      bwdStateUpdate Hprev Hcur R Φinv S Ppred B u y xhatPred := by
  rw [sparseBwdStateUpdate_def, bwdStateUpdate_def,
    sparseBwdGain_eq_bwdGain Hprev HprevRed Hcur R proj hH Φinv S Ppred,
    sparseBwdInnov_eq_bwdInnov Hprev HprevRed Hcur proj hH Φinv B u y xhatPred]

/-- Equivalence of `sparseBwdCovUpdate` and `bwdCovUpdate`. -/
theorem sparseBwdCovUpdate_eq_bwdCovUpdate [Fintype nz] [DecidableEq nz] [DecidableEq nx]
    (Φinv S Ppred : Matrix nx nx ℝ) :
    sparseBwdCovUpdate HprevRed Hcur R proj Φinv S Ppred =
      bwdCovUpdate Hprev Hcur R Φinv S Ppred := by
  rw [sparseBwdCovUpdate_def, bwdCovUpdate_def, bwdCovLoss_def,
    sparseBwdGain_eq_bwdGain Hprev HprevRed Hcur R proj hH Φinv S Ppred,
    sparseBwdH_eq_bwdH Hprev HprevRed Hcur proj hH Φinv,
    sparseBwdN_eq_bwdN Hprev HprevRed proj hH Φinv S,
    sparseBwdR_eq_bwdR Hprev HprevRed R proj hH Φinv S]

end WithFactor

section DirectEquivalences
variable (HprevRed : Matrix nz nl ℝ) (Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
  (Φ : Matrix nx nx ℝ) (proj : Matrix nl nx ℝ)

/-- Direct equivalence of `sparseFwdInnov` and `sparseScInnov`. -/
theorem sparseFwdInnov_eq_sparseScInnov [Fintype nu] (B : Matrix nx nu ℝ) (u : nu → ℝ)
    (y : nz → ℝ) (xPriorRed : nl → ℝ) (xhatPrev : nx → ℝ) :
    sparseFwdInnov HprevRed Hcur Φ B u y xPriorRed xhatPrev =
      sparseScInnov HprevRed Hcur y xPriorRed (predState Φ B u xhatPrev) := by
  rw [sparseFwdInnov_def, sparseScInnov_def, sparseScAugMeasMat_def, sparseScAugPredState_def,
    Matrix.fromCols_mulVec_sumElim]; abel

/-- Direct equivalence of `sparseBwdInnov` and `sparseScInnov` under `Φinv * Φ = 1`. -/
theorem sparseBwdInnov_eq_sparseScInnov [DecidableEq nx] [Fintype nu] (Φinv : Matrix nx nx ℝ)
    (hΦ : Φinv * Φ = 1) (B : Matrix nx nu ℝ) (u : nu → ℝ) (y : nz → ℝ) (xhatPrev : nx → ℝ) :
    sparseBwdInnov HprevRed Hcur proj Φinv B u y (predState Φ B u xhatPrev) =
      sparseScInnov HprevRed Hcur y (proj *ᵥ xhatPrev) (predState Φ B u xhatPrev) := by
  rw [sparseBwdInnov_def, sparseBwdH_def, sparseBwdJ_def, sparseBwdPhiInv_def, predState_def,
    sparseScInnov_def, sparseScAugMeasMat_def, sparseScAugPredState_def,
    Matrix.fromCols_mulVec_sumElim, Matrix.add_mulVec, Matrix.mulVec_add]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hΦ, Matrix.mul_one]; abel

/-- Direct equivalence of `sparseBwdInnov` and `sparseFwdInnov` under `Φinv * Φ = 1`. -/
theorem sparseBwdInnov_eq_sparseFwdInnov [DecidableEq nx] [Fintype nu] (Φinv : Matrix nx nx ℝ)
    (hΦ : Φinv * Φ = 1) (B : Matrix nx nu ℝ) (u : nu → ℝ) (y : nz → ℝ) (xhatPrev : nx → ℝ) :
    sparseBwdInnov HprevRed Hcur proj Φinv B u y (predState Φ B u xhatPrev) =
      sparseFwdInnov HprevRed Hcur Φ B u y (proj *ᵥ xhatPrev) xhatPrev :=
  (sparseBwdInnov_eq_sparseScInnov HprevRed Hcur Φ proj Φinv hΦ B u y xhatPrev).trans
    (sparseFwdInnov_eq_sparseScInnov HprevRed Hcur Φ B u y (proj *ᵥ xhatPrev) xhatPrev).symm

/-- Direct unconditional equality `sparseFwdL = sparseScInnovCov`. -/
theorem sparseFwdL_eq_sparseScInnovCov (Pprev Ppred : Matrix nx nx ℝ) :
    sparseFwdL HprevRed Hcur R Φ proj Pprev Ppred =
      sparseScInnovCov HprevRed Hcur R Φ proj Pprev Ppred := by
  rw [sparseFwdL_def, sparseScInnovCov_def, kalmanInnovCov_def, sparseScAugMeasMat_def,
    sparseScAugPredCov_def, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
    Matrix.fromCols_mul_fromRows]
  simp only [Matrix.add_mul, Matrix.mul_assoc]; abel

/-- Direct equivalence of `sparseBwdInnovCov` and `sparseFwdL` at `predCov Φ S Pprev`. -/
theorem sparseBwdInnovCov_eq_sparseFwdL [DecidableEq nx] (Φinv : Matrix nx nx ℝ)
    (hΦ : Φinv * Φ = 1) {S Pprev : Matrix nx nx ℝ} (hPprev : Pprev.IsSymm) (hS : S.IsSymm) :
    sparseBwdInnovCov HprevRed Hcur R proj Φinv S (predCov Φ S Pprev) =
      sparseFwdL HprevRed Hcur R Φ proj Pprev (predCov Φ S Pprev) := by
  have hJΦ : sparseBwdJ HprevRed proj Φinv * Φ = HprevRed * proj := by
    rw [sparseBwdJ_def, sparseBwdPhiInv_def, Matrix.mul_assoc, Matrix.mul_assoc, hΦ, Matrix.mul_one]
  have hJt : Φᵀ * (sparseBwdJ HprevRed proj Φinv)ᵀ = projᵀ * HprevRedᵀ := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hJΦ
  have hJΦ' (M : Matrix nx nz ℝ) :
      sparseBwdJ HprevRed proj Φinv * (Φ * M) = HprevRed * (proj * M) := by
    rw [← Matrix.mul_assoc, hJΦ, Matrix.mul_assoc]
  rw [sparseBwdInnovCov_def, sparseBwdH_def, sparseBwdN_def, sparseBwdR_def, predCov_def,
    sparseFwdL_def, sparsePriorCov_def, sparseColCov_def]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, hS.eq, hPprev.eq, Matrix.mul_assoc, hJt, hJΦ']
  abel

/-- Positive definiteness of `sparseBwdInnovCov` at `predCov Φ S Pprev`. -/
theorem sparseBwdInnovCov_posDef [DecidableEq nx] [Finite nz] (Φinv : Matrix nx nx ℝ)
    (hΦ : Φinv * Φ = 1) {S Pprev : Matrix nx nx ℝ} (hPprev : Pprev.PosSemidef)
    (hS : S.PosSemidef) (hR : R.PosDef) :
    (sparseBwdInnovCov HprevRed Hcur R proj Φinv S (predCov Φ S Pprev)).PosDef := by
  rw [sparseBwdInnovCov_eq_sparseFwdL HprevRed Hcur R Φ proj Φinv hΦ hPprev.isHermitian.isSymm
      hS.isHermitian.isSymm, sparseFwdL_eq_sparseScInnovCov]
  exact sparseScInnovCov_posDef HprevRed Hcur Φ proj hPprev hS hR

/-- Direct equivalence of `sparseFwdGain` and `sparseScSubGain` when `Ppred` is symmetric. -/
theorem sparseFwdGain_eq_sparseScSubGain [Fintype nz] [DecidableEq nz] [DecidableEq nx]
    (Pprev : Matrix nx nx ℝ) {Ppred : Matrix nx nx ℝ} (hPpred : Ppred.IsSymm) :
    sparseFwdGain HprevRed Hcur R Φ proj Pprev Ppred =
      sparseScSubGain HprevRed Hcur R Φ proj Pprev Ppred := by
  rw [sparseFwdGain_def, sparseScSubGain_eq_fromCols, sparseFwdL_eq_sparseScInnovCov,
    sparseFwdM_def, sparseScAugMeasMat_def, Matrix.transpose_fromCols,
    Matrix.fromCols_mul_fromRows, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, hPpred.eq, Matrix.mul_assoc, add_comm]

/-- Direct equivalence of `sparseBwdGain` and `sparseFwdGain` at `predCov Φ S Pprev`. -/
theorem sparseBwdGain_eq_sparseFwdGain [Fintype nz] [DecidableEq nz] [DecidableEq nx]
    (Φinv : Matrix nx nx ℝ) (hΦ : Φinv * Φ = 1) {S Pprev : Matrix nx nx ℝ}
    (hPprev : Pprev.IsSymm) (hS : S.IsSymm) :
    sparseBwdGain HprevRed Hcur R proj Φinv S (predCov Φ S Pprev) =
      sparseFwdGain HprevRed Hcur R Φ proj Pprev (predCov Φ S Pprev) := by
  have hJΦ : sparseBwdJ HprevRed proj Φinv * Φ = HprevRed * proj := by
    rw [sparseBwdJ_def, sparseBwdPhiInv_def, Matrix.mul_assoc, Matrix.mul_assoc, hΦ, Matrix.mul_one]
  have hJt : Φᵀ * (sparseBwdJ HprevRed proj Φinv)ᵀ = projᵀ * HprevRedᵀ := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hJΦ
  rw [sparseBwdGain_def, sparseFwdGain_def,
    sparseBwdInnovCov_eq_sparseFwdL HprevRed Hcur R Φ proj Φinv hΦ hPprev hS]
  congr 1
  rw [sparseBwdH_def, sparseBwdN_def, sparseFwdM_def, sparseColCov_def, predCov_def]
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq,
    hPprev.eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hJt]
  abel

/-- Direct equivalence of `sparseFwdStateUpdate` and `sparseScStateUpdate`. -/
theorem sparseFwdStateUpdate_eq_sparseScStateUpdate [Fintype nz] [DecidableEq nz] [DecidableEq nx]
    [Fintype nu] (Pprev : Matrix nx nx ℝ) {Ppred : Matrix nx nx ℝ} (hPpred : Ppred.IsSymm)
    (B : Matrix nx nu ℝ) (u : nu → ℝ) (y : nz → ℝ) (xPriorRed : nl → ℝ) (xhatPrev : nx → ℝ) :
    sparseFwdStateUpdate HprevRed Hcur R Φ proj Pprev Ppred B u y xPriorRed xhatPrev =
      sparseScStateUpdate HprevRed Hcur R Φ proj Pprev Ppred y xPriorRed
        (predState Φ B u xhatPrev) := by
  rw [sparseFwdStateUpdate_def, sparseScStateUpdate_def,
    sparseFwdGain_eq_sparseScSubGain HprevRed Hcur R Φ proj Pprev hPpred,
    sparseFwdInnov_eq_sparseScInnov]

/-- Direct equivalence of `sparseBwdStateUpdate` and `sparseFwdStateUpdate`. -/
theorem sparseBwdStateUpdate_eq_sparseFwdStateUpdate [Fintype nz] [DecidableEq nz] [DecidableEq nx]
    [Fintype nu] (Φinv : Matrix nx nx ℝ) (hΦ : Φinv * Φ = 1) {S Pprev : Matrix nx nx ℝ}
    (hPprev : Pprev.IsSymm) (hS : S.IsSymm) (B : Matrix nx nu ℝ) (u : nu → ℝ) (y : nz → ℝ)
    (xhatPrev : nx → ℝ) :
    sparseBwdStateUpdate HprevRed Hcur R proj Φinv S (predCov Φ S Pprev) B u y
        (predState Φ B u xhatPrev) =
      sparseFwdStateUpdate HprevRed Hcur R Φ proj Pprev (predCov Φ S Pprev) B u y
        (proj *ᵥ xhatPrev) xhatPrev := by
  rw [sparseBwdStateUpdate_def, sparseFwdStateUpdate_def,
    sparseBwdGain_eq_sparseFwdGain HprevRed Hcur R Φ proj Φinv hΦ hPprev hS,
    sparseBwdInnov_eq_sparseFwdInnov HprevRed Hcur Φ proj Φinv hΦ B u y xhatPrev]

/-- Direct equivalence of `sparseScSubCovUpdate` and `sparseFwdCovUpdate` under symmetry and
invertibility of `sparseFwdL`. -/
theorem sparseScSubCovUpdate_eq_sparseFwdCovUpdate [Fintype nz] [DecidableEq nz] [DecidableEq nx]
    {Pprev Ppred : Matrix nx nx ℝ} (hPprev : Pprev.IsSymm) (hPpred : Ppred.IsSymm)
    (hLu : IsUnit (sparseFwdL HprevRed Hcur R Φ proj Pprev Ppred)) :
    sparseScSubCovUpdate HprevRed Hcur R Φ proj Pprev Ppred =
      sparseFwdCovUpdate HprevRed Hcur R Φ proj Pprev Ppred := by
  set U := sparseScExtractProj nl nx
  set H := sparseScAugMeasMat HprevRed Hcur
  set Pa := sparseScAugPredCov Φ proj Pprev Ppred
  set M := sparseFwdM HprevRed Hcur Φ proj Pprev Ppred
  set L := sparseFwdL HprevRed Hcur R Φ proj Pprev Ppred
  set K := sparseFwdGain HprevRed Hcur R Φ proj Pprev Ppred
  have hK : sparseScSubGain HprevRed Hcur R Φ proj Pprev Ppred = K :=
    (sparseFwdGain_eq_sparseScSubGain HprevRed Hcur R Φ proj Pprev hPpred).symm
  have hUPU : U * Pa * Uᵀ = Ppred := by
    dsimp only [U, Pa]
    rw [sparseScExtractProj_def, sparseScAugPredCov_def, Matrix.transpose_fromCols,
      Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]; simp
  have hUPH : U * Pa * Hᵀ = Mᵀ := by
    dsimp only [U, Pa, H, M]
    rw [sparseScExtractProj_def, sparseScAugPredCov_def, sparseScAugMeasMat_def, sparseFwdM_def,
      Matrix.transpose_fromCols, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
    simp only [Matrix.zero_mul, Matrix.one_mul, zero_add, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_transpose, hPpred.eq, Matrix.mul_assoc]; abel
  have hHPU : H * Pa * Uᵀ = M := by
    have hPa : Pa.IsSymm := sparseScAugPredCov_isSymm Φ proj hPprev hPpred
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose, hPa.eq, Matrix.mul_assoc] using
      congrArg Matrix.transpose hUPH
  have hHPH : H * Pa * Hᵀ + R = L := by
    dsimp only [H, Pa, L]
    rw [sparseFwdL_eq_sparseScInnovCov, sparseScInnovCov_def, kalmanInnovCov_def]
  have hKL : K * L = Mᵀ := by
    have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det _).mp hLu
    dsimp only [K, L]
    rw [sparseFwdGain_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  rw [sparseScSubCovUpdate_def, hK, sparseFwdCovUpdate_def]
  change (U - K * H) * Pa * (U - K * H)ᵀ + K * R * Kᵀ = Ppred - K * M
  calc
    (U - K * H) * Pa * (U - K * H)ᵀ + K * R * Kᵀ =
        U * Pa * Uᵀ - K * (H * Pa * Uᵀ) - U * Pa * Hᵀ * Kᵀ + K * (H * Pa * Hᵀ + R) * Kᵀ := by
      rw [Matrix.transpose_sub, Matrix.transpose_mul]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      abel
    _ = Ppred - K * M - Mᵀ * Kᵀ + K * L * Kᵀ := by rw [hUPU, hHPU, hUPH, hHPH]
    _ = Ppred - K * M := by rw [hKL]; abel

/-- Direct equivalence of `sparseScSubCovUpdate` and `sparseFwdCovUpdate` at `predCov Φ S Pprev`
under PSD/PD assumptions. -/
theorem sparseScSubCovUpdate_eq_sparseFwdCovUpdate_of_posDef [Fintype nz] [DecidableEq nz]
    [DecidableEq nx] {S Pprev : Matrix nx nx ℝ} (hPprev : Pprev.PosSemidef) (hS : S.PosSemidef)
    (hR : R.PosDef) :
    sparseScSubCovUpdate HprevRed Hcur R Φ proj Pprev (predCov Φ S Pprev) =
      sparseFwdCovUpdate HprevRed Hcur R Φ proj Pprev (predCov Φ S Pprev) := by
  have hPprevS : Pprev.IsSymm := hPprev.isHermitian.isSymm
  have hPpredS : (predCov Φ S Pprev).IsSymm := by
    rw [predCov_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hPprevS.eq, hS.isHermitian.isSymm.eq,
      Matrix.mul_assoc]
  have hLu : IsUnit (sparseFwdL HprevRed Hcur R Φ proj Pprev (predCov Φ S Pprev)) := by
    rw [sparseFwdL_eq_sparseScInnovCov]
    exact (sparseScInnovCov_posDef HprevRed Hcur Φ proj hPprev hS hR).isUnit
  exact sparseScSubCovUpdate_eq_sparseFwdCovUpdate HprevRed Hcur R Φ proj hPprevS hPpredS hLu

/-- Direct equivalence of `sparseBwdCovUpdate` and `sparseFwdCovUpdate` at `predCov Φ S Pprev`. -/
theorem sparseBwdCovUpdate_eq_sparseFwdCovUpdate [Fintype nz] [DecidableEq nz] [DecidableEq nx]
    (Φinv : Matrix nx nx ℝ) (hΦ : Φinv * Φ = 1) {S Pprev : Matrix nx nx ℝ}
    (hPprev : Pprev.IsSymm) (hS : S.IsSymm)
    (hLu : IsUnit (sparseBwdInnovCov HprevRed Hcur R proj Φinv S (predCov Φ S Pprev))) :
    sparseBwdCovUpdate HprevRed Hcur R proj Φinv S (predCov Φ S Pprev) =
      sparseFwdCovUpdate HprevRed Hcur R Φ proj Pprev (predCov Φ S Pprev) := by
  set Ppred := predCov Φ S Pprev
  set H := sparseBwdH HprevRed Hcur proj Φinv
  set N := sparseBwdN HprevRed proj Φinv S
  set Rb := sparseBwdR HprevRed R proj Φinv S
  set Ups := sparseBwdInnovCov HprevRed Hcur R proj Φinv S Ppred
  set K := sparseBwdGain HprevRed Hcur R proj Φinv S Ppred
  have hK : K = sparseFwdGain HprevRed Hcur R Φ proj Pprev Ppred :=
    sparseBwdGain_eq_sparseFwdGain HprevRed Hcur R Φ proj Φinv hΦ hPprev hS
  have hKUps : K * Ups = Ppred * Hᵀ - Nᵀ := by
    have hdet : IsUnit Ups.det := (Matrix.isUnit_iff_isUnit_det _).mp hLu
    dsimp only [K, Ups]
    rw [sparseBwdGain_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  have hJΦ : sparseBwdJ HprevRed proj Φinv * Φ = HprevRed * proj := by
    rw [sparseBwdJ_def, sparseBwdPhiInv_def, Matrix.mul_assoc, Matrix.mul_assoc, hΦ, Matrix.mul_one]
  have hHP : H * Ppred - N = sparseFwdM HprevRed Hcur Φ proj Pprev Ppred := by
    dsimp only [H, Ppred, N]
    rw [sparseBwdH_def, sparseBwdN_def, sparseFwdM_def, sparseColCov_def, predCov_def,
      Matrix.transpose_mul, Matrix.transpose_transpose, hPprev.eq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (sparseBwdJ HprevRed proj Φinv) Φ, hJΦ]
    simp only [Matrix.mul_assoc]; abel
  rw [sparseBwdCovUpdate_def, sparseFwdCovUpdate_def, ← hK, ← hHP]
  change (1 - K * H) * Ppred * (1 - K * H)ᵀ + (1 - K * H) * Nᵀ * Kᵀ + K * N * (1 - K * H)ᵀ +
      K * Rb * Kᵀ = Ppred - K * (H * Ppred - N)
  have hUps : Ups = H * Ppred * Hᵀ - N * Hᵀ - H * Nᵀ + Rb := by
    dsimp only [Ups]; rw [sparseBwdInnovCov_def]
  calc
    (1 - K * H) * Ppred * (1 - K * H)ᵀ + (1 - K * H) * Nᵀ * Kᵀ + K * N * (1 - K * H)ᵀ +
        K * Rb * Kᵀ =
        Ppred - (Ppred * Hᵀ - Nᵀ) * Kᵀ - K * (H * Ppred - N) + K * Ups * Kᵀ := by
      rw [hUps, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_assoc]; abel
    _ = Ppred - K * (H * Ppred - N) := by rw [hKUps]; abel

/-- Direct equivalence of `sparseBwdCovUpdate` and `sparseFwdCovUpdate` at `predCov Φ S Pprev`
under PSD/PD assumptions. -/
theorem sparseBwdCovUpdate_eq_sparseFwdCovUpdate_of_posDef [Fintype nz] [DecidableEq nz]
    [DecidableEq nx] (Φinv : Matrix nx nx ℝ) (hΦ : Φinv * Φ = 1) {S Pprev : Matrix nx nx ℝ}
    (hPprev : Pprev.PosSemidef) (hS : S.PosSemidef) (hR : R.PosDef) :
    sparseBwdCovUpdate HprevRed Hcur R proj Φinv S (predCov Φ S Pprev) =
      sparseFwdCovUpdate HprevRed Hcur R Φ proj Pprev (predCov Φ S Pprev) :=
  sparseBwdCovUpdate_eq_sparseFwdCovUpdate HprevRed Hcur R Φ proj Φinv hΦ
    hPprev.isHermitian.isSymm hS.isHermitian.isSymm
    (sparseBwdInnovCov_posDef HprevRed Hcur R Φ proj Φinv hΦ hPprev hS hR).isUnit

end DirectEquivalences
end WithFintypeNl
end SparseEquivalences

end Papers.arxiv_2508_21260
