module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hangjun Cho, Fabio V. G. Amaral, Andrei A.
   Klishin, Cassio M. Oishi, Steven L. Brunton, "From STLS to Projection-based Dictionary
   Selection in Sparse Regression for System Identification", arXiv:2512.14404 (v1),
   https://arxiv.org/abs/2512.14404. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14404.ScoresAndGramSchmidt

/-!
# Alignment of ESR and GBSR with STLS

Formalizes the projected Gram matrix and Rayleigh-quotient lower bound, the repaired support
recovery result for Exhaustive Stepwise Regressor (Proposition 3), the repaired support recovery
and alignment theorem for Greedy Backward Stepwise Regressor (Theorem 1 and its remark without
Eq. (4.3)), the orthonormal specialization (Remark after Proposition 3), and an explicit
non-orthogonal joint witness from Section 4.3 of `arXiv:2512.14404v1`.

## Main declarations

* `projectedGram`, `projectedGram_def`, `isSymm_projectedGram`, `projDiff_decomp_of_add_err`,
  `norm_projDiff_le_of_compl`, `norm_sq_orth_subDict_eq_dotProduct_projectedGram`,
  `rayleighQuotient_projectedGram_nonneg`, `norm_orth_subDict_eq_sqrt_rayleigh`,
  `norm_subvec_ge_sqrt_card_mul`, `norm_projDiff_ge_rayleigh`:
  projected Gram matrix and Rayleigh quotient calculus.
* `isEsrRemovalSet_compl_of_rayleigh_le`, `esr_recovers_stls_support_unique`,
  `esr_recovers_stls_support_of_fullProj`: repaired Proposition 3 and uniqueness of the
  ESR sub-dictionary `D_{n-k} = S⁰`.
* `gbsr_removes_compl_support`, `gbsr_aligns_with_esr`: repaired Remark without Eq. (4.3) and
  repaired Theorem 1 aligning GBSR with ESR and STLS.
* `orthonormal_projectedGram_eq_one`, `exists_isGbsrRun`, `exists_nonorthogonal_alignment_witness`:
  orthonormal specialization, general GBSR run existence, and a joint non-orthogonal noisy witness.

## Source correspondence

* Section 4.3 (Proposition 3, Eq. (4.3), lines 689–705; proof lines 1270–1310):
  `projectedGram`, `norm_projDiff_le_of_compl`, `norm_projDiff_ge_rayleigh`,
  `isEsrRemovalSet_compl_of_rayleigh_le`, `esr_recovers_stls_support_unique`,
  `esr_recovers_stls_support_of_fullProj`, `orthonormal_projectedGram_eq_one`.
* Section 4.3 (Theorem 1, Eq. (4.4), lines 708–718; proof lines 1313–1354):
  `gbsr_removes_compl_support`, `gbsr_aligns_with_esr`.

## Formalization notes

See `README.md#formalization-notes` for the square-root multiplicity factor (`√ℓ` vs `ℓ`) in
Equation (4.3) of Proposition 3 and the index/step-count repair (`2(n - k) - 1` vs `2k - 1`,
`J^{n-k-1} = S⁰` vs `J^{k-1} = A_{n-k}`) in Theorem 1 (Equation (4.4)).
-/

public section

noncomputable section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2512_14404

section ProjectedGramAndRayleigh

/-- Projected Gram matrix `G = D_{T ∩ S⁰}ᵀ (I - P_{D_{[n] \ T}}) D_{T ∩ S⁰}` appearing in
Proposition 3 (Eq. (4.3)). -/
def projectedGram {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (T S₀ : Finset n) : Matrix ↥(T ∩ S₀) ↥(T ∩ S₀) ℝ :=
  (subDict D (T ∩ S₀))ᵀ * Matrix.orthComplementProjMatrix (subDict D (Finset.univ \ T)) *
    subDict D (T ∩ S₀)

/-- Definitional equation for `projectedGram`. -/
theorem projectedGram_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (T S₀ : Finset n) :
    projectedGram D T S₀ =
      (subDict D (T ∩ S₀))ᵀ * Matrix.orthComplementProjMatrix (subDict D (Finset.univ \ T)) *
        subDict D (T ∩ S₀) := by rfl

/-- The projected Gram matrix `projectedGram D T S₀` is symmetric. -/
theorem isSymm_projectedGram {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (T S₀ : Finset n) :
    (projectedGram D T S₀).IsSymm := by
  rw [projectedGram_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (Matrix.isSymm_orthComplementProjMatrix _).eq, Matrix.mul_assoc]

private theorem toEuclideanLin_toLp_eq_sum {m n : Type*} [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (c : n → ℝ) :
    D.toEuclideanLin (WithLp.toLp 2 c) = ∑ i : n, c i • colVec D i := by
  ext r
  rw [toEuclideanLin_toLp, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
  have hmap := map_sum (WithLp.linearEquiv 2 ℝ (m → ℝ)) (fun i ↦ c i • colVec D i) Finset.univ
  have hvec : (∑ i : n, c i • colVec D i).ofLp r = ∑ i : n, c i * D r i := by
    calc (∑ i : n, c i • colVec D i).ofLp r
        = (WithLp.linearEquiv 2 ℝ (m → ℝ)) (∑ i : n, c i • colVec D i) r := rfl
      _ = (∑ i : n, (WithLp.linearEquiv 2 ℝ (m → ℝ)) (c i • colVec D i)) r :=
          congr_fun hmap r
      _ = ∑ i : n, c i * D r i := by simp [WithLp.linearEquiv]
  rw [hvec]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private theorem toLp_subDict_mulVec_eq_sum {m n : Type*} (D : Matrix m n ℝ) (S : Finset n)
    (x : ↥S → ℝ) :
    WithLp.toLp 2 (subDict D S *ᵥ x) = ∑ i : ↥S, x i • colVec D i.1 := by
  ext r
  rw [PiLp.toLp_apply, Matrix.mulVec, dotProduct]
  have hmap := map_sum (WithLp.linearEquiv 2 ℝ (m → ℝ)) (fun i : ↥S ↦ x i • colVec D i.1)
    Finset.univ
  have hvec : (∑ i : ↥S, x i • colVec D i.1).ofLp r = ∑ i : ↥S, x i * D r i.1 := by
    calc (∑ i : ↥S, x i • colVec D i.1).ofLp r
        = (WithLp.linearEquiv 2 ℝ (m → ℝ)) (∑ i : ↥S, x i • colVec D i.1) r := rfl
      _ = (∑ i : ↥S, (WithLp.linearEquiv 2 ℝ (m → ℝ)) (x i • colVec D i.1)) r :=
          congr_fun hmap r
      _ = ∑ i : ↥S, x i * D r i.1 := by simp [WithLp.linearEquiv]
  rw [hvec]
  simp only [subDict_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma starProjection_eq_zero_of_mem_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Submodule ℝ E} [K.HasOrthogonalProjection] {v : E}
    (hv : v ∈ Kᗮ) :
    K.starProjection v = 0 := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero K.zero_mem
  intro w hw
  rw [sub_zero]
  exact (Submodule.mem_orthogonal' K v).mp hv w hw

/-- Contraction bound `‖(fullProj D - dictProj D S) v‖ ≤ ‖v‖`. -/
theorem norm_projDiff_le {m n : Type*} [Fintype m] [Fintype n] (D : Matrix m n ℝ)
    (S : Finset n) (v : EuclideanSpace ℝ m) :
    ‖(fullProj D - dictProj D S) v‖ ≤ ‖v‖ := by
  rw [fullProj_def, dictProj_def,
    starProjection_sub_eq_inf_orthogonal (Matrix.colSubspace D)
      (Matrix.colSubspace (subDict D S)) (colSubspace_subDict_le D S)]
  exact (Matrix.colSubspace D ⊓ (Matrix.colSubspace (subDict D S))ᗮ).norm_starProjection_apply_le v

/-- Orthogonal residual norm bound `‖v - dictProj D S v‖ ≤ ‖v‖`. -/
theorem norm_sub_dictProj_le {m n : Type*} [Fintype m] (D : Matrix m n ℝ) (S : Finset n)
    (v : EuclideanSpace ℝ m) :
    ‖v - dictProj D S v‖ ≤ ‖v‖ := by
  rw [dictProj_def, ← (Matrix.colSubspace (subDict D S)).starProjection_orthogonal_val]
  exact (Matrix.colSubspace (subDict D S))ᗮ.norm_starProjection_apply_le v

/-- Monotonicity of projection residual distance: `S₁ ⊆ S₂` implies
`‖v - dictProj D S₂ v‖ ≤ ‖v - dictProj D S₁ v‖`. -/
theorem norm_sub_dictProj_antitone {m n : Type*} [Fintype m] {D : Matrix m n ℝ}
    {S₁ S₂ : Finset n} (hS : S₁ ⊆ S₂) (v : EuclideanSpace ℝ m) :
    ‖v - dictProj D S₂ v‖ ≤ ‖v - dictProj D S₁ v‖ := by
  have hpyth : ∀ S : Finset n, ‖v‖ ^ 2 = ‖dictProj D S v‖ ^ 2 + ‖v - dictProj D S v‖ ^ 2 := by
    intro S
    have hadd : v = dictProj D S v + (v - dictProj D S v) := by abel
    have horth : ⟪dictProj D S v, v - dictProj D S v⟫_ℝ = 0 := by
      rw [real_inner_comm, dictProj_def]
      exact (Matrix.colSubspace (subDict D S)).starProjection_inner_eq_zero v _
        (Submodule.starProjection_apply_mem _ _)
    conv_lhs => rw [hadd]
    rw [norm_add_sq_real, horth]
    ring
  have hmono := norm_sq_dictProj_eq_add_norm_sq_diff (D := D) hS v
  have h1 := hpyth S₁
  have h2 := hpyth S₂
  have hsq : ‖v - dictProj D S₂ v‖ ^ 2 ≤ ‖v - dictProj D S₁ v‖ ^ 2 := by
    linarith [sq_nonneg ‖(dictProj D S₂ - dictProj D S₁) v‖]
  nlinarith [norm_nonneg (v - dictProj D S₁ v), norm_nonneg (v - dictProj D S₂ v)]

/-- Residual projection decomposition for `y = D c + e`:
`(P_D - P_{D_{[n] \ T}}) y =`
`∑ i ∈ T, c i • (d_i - P_{D_{[n] \ T}} d_i) + (P_D - P_{D_{[n] \ T}}) e`. -/
theorem projDiff_decomp_of_add_err {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (c : n → ℝ) (e y : EuclideanSpace ℝ m)
    (hy : y = D.toEuclideanLin (WithLp.toLp 2 c) + e) (T : Finset n) :
    (fullProj D - dictProj D (Finset.univ \ T)) y =
      ∑ i ∈ T, c i • (colVec D i - dictProj D (Finset.univ \ T) (colVec D i)) +
        (fullProj D - dictProj D (Finset.univ \ T)) e := by
  rw [hy, map_add]
  congr 1
  have hDc_mem : D.toEuclideanLin (WithLp.toLp 2 c) ∈ Matrix.colSubspace D := by
    rw [toEuclideanLin_toLp, Matrix.mem_colSubspace_iff]
    exact ⟨c, rfl⟩
  have hfull : fullProj D (D.toEuclideanLin (WithLp.toLp 2 c)) =
      D.toEuclideanLin (WithLp.toLp 2 c) := by
    rw [fullProj_def, Submodule.starProjection_eq_self_iff]
    exact hDc_mem
  have hsplit : D.toEuclideanLin (WithLp.toLp 2 c) =
      (∑ i ∈ Finset.univ \ T, c i • colVec D i) + ∑ i ∈ T, c i • colVec D i := by
    rw [toEuclideanLin_toLp_eq_sum]
    exact (Finset.sum_sdiff (Finset.subset_univ T)).symm
  have hcompl_fix : ∀ i ∈ Finset.univ \ T,
      dictProj D (Finset.univ \ T) (colVec D i) = colVec D i := by
    intro i hi
    rw [dictProj_def, Submodule.starProjection_eq_self_iff, colSubspace_subDict_eq_span]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  have hproj : dictProj D (Finset.univ \ T) (D.toEuclideanLin (WithLp.toLp 2 c)) =
      (∑ i ∈ Finset.univ \ T, c i • colVec D i) +
        ∑ i ∈ T, c i • dictProj D (Finset.univ \ T) (colVec D i) := by
    rw [hsplit, map_add, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [map_smul, hcompl_fix i hi]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
  rw [sub_apply, hfull, hproj, hsplit]
  have hcancel : (∑ i ∈ Finset.univ \ T, c i • colVec D i) + (∑ i ∈ T, c i • colVec D i) -
      ((∑ i ∈ Finset.univ \ T, c i • colVec D i) +
        ∑ i ∈ T, c i • dictProj D (Finset.univ \ T) (colVec D i)) =
      (∑ i ∈ T, c i • colVec D i) - ∑ i ∈ T, c i • dictProj D (Finset.univ \ T) (colVec D i) := by
    abel
  rw [hcancel, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_sub]

/-- Upper bound (Appendix C.4 / Appendix C.5) on `‖(P_D - P_{D_{[n] \ R}}) y‖` when `|c_i| ≤ λ₂`
on `R`. -/
theorem norm_projDiff_le_of_compl {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {D : Matrix m n ℝ} (hnorm : ∀ i : n, ‖colVec D i‖ = 1)
    {c : n → ℝ} {e y : EuclideanSpace ℝ m}
    (hy : y = D.toEuclideanLin (WithLp.toLp 2 c) + e) {ε lam2 : ℝ} (he : ‖e‖ ≤ ε)
    {R : Finset n} (hc : ∀ i ∈ R, |c i| ≤ lam2) :
    ‖(fullProj D - dictProj D (Finset.univ \ R)) y‖ ≤ (R.card : ℝ) * lam2 + ε := by
  rw [projDiff_decomp_of_add_err D c e y hy R]
  have hsum : ‖∑ i ∈ R, c i • (colVec D i - dictProj D (Finset.univ \ R) (colVec D i))‖ ≤
      (R.card : ℝ) * lam2 := by
    calc ‖∑ i ∈ R, c i • (colVec D i - dictProj D (Finset.univ \ R) (colVec D i))‖
        ≤ ∑ i ∈ R, ‖c i • (colVec D i - dictProj D (Finset.univ \ R) (colVec D i))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i ∈ R, lam2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          have hcol : ‖colVec D i - dictProj D (Finset.univ \ R) (colVec D i)‖ ≤ 1 := by
            simpa only [hnorm i] using
              norm_sub_dictProj_le D (Finset.univ \ R) (colVec D i)
          calc |c i| * ‖colVec D i - dictProj D (Finset.univ \ R) (colVec D i)‖
              ≤ |c i| * 1 := mul_le_mul_of_nonneg_left hcol (abs_nonneg _)
            _ = |c i| := mul_one _
            _ ≤ lam2 := hc i hi
      _ = (R.card : ℝ) * lam2 := by simp [nsmul_eq_mul]
  have herr : ‖(fullProj D - dictProj D (Finset.univ \ R)) e‖ ≤ ε :=
    (norm_projDiff_le D (Finset.univ \ R) e).trans he
  exact (norm_add_le _ _).trans (add_le_add hsum herr)

/-- Quadratic form identity for the projected Gram matrix `projectedGram D T S₀`:
`‖(I - P_{D_{[n] \ T}}) D_{T ∩ S₀} x‖₂² = xᵀ (projectedGram D T S₀) x`. -/
theorem norm_sq_orth_subDict_eq_dotProduct_projectedGram {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (T S₀ : Finset n) (x : ↥(T ∩ S₀) → ℝ) :
    ‖(WithLp.toLp 2 (subDict D (T ∩ S₀) *ᵥ x)) -
        dictProj D (Finset.univ \ T) (WithLp.toLp 2 (subDict D (T ∩ S₀) *ᵥ x))‖ ^ 2 =
      x ⬝ᵥ (projectedGram D T S₀ *ᵥ x) := by
  let H := subDict D (Finset.univ \ T)
  let A := subDict D (T ∩ S₀)
  let P := Matrix.orthComplementProjMatrix H
  have hproj : (WithLp.toLp 2 (A *ᵥ x)) - dictProj D (Finset.univ \ T) (WithLp.toLp 2 (A *ᵥ x)) =
      WithLp.toLp 2 (P *ᵥ (A *ᵥ x)) := by
    rw [dictProj_def, Matrix.starProjection_colSubspace_eq H (A *ᵥ x)]
    ext r
    change (A *ᵥ x) r - (Matrix.orthColProjMatrix H *ᵥ (A *ᵥ x)) r = (P *ᵥ (A *ᵥ x)) r
    rw [Matrix.orthColProjMatrix_mulVec_eq, show P = Matrix.orthComplementProjMatrix H from rfl,
      Matrix.orthComplementProjMatrix_mulVec_eq]
    rfl
  rw [hproj, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  have hdot : (∑ i : m, (P *ᵥ (A *ᵥ x)) i ^ 2) = (P *ᵥ (A *ᵥ x)) ⬝ᵥ (P *ᵥ (A *ᵥ x)) := by
    simp [dotProduct, pow_two]
  rw [hdot]
  have hsymm : Pᵀ = P := (Matrix.isSymm_orthComplementProjMatrix H).eq
  have hidem : P * P = P := Matrix.orthComplementProjMatrix_mul_self H
  calc (P *ᵥ (A *ᵥ x)) ⬝ᵥ (P *ᵥ (A *ᵥ x))
      = (A *ᵥ x) ⬝ᵥ (Pᵀ *ᵥ (P *ᵥ (A *ᵥ x))) := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    _ = (A *ᵥ x) ⬝ᵥ (P *ᵥ (A *ᵥ x)) := by
          rw [hsymm, Matrix.mulVec_mulVec, hidem]
    _ = x ⬝ᵥ (Aᵀ *ᵥ (P *ᵥ (A *ᵥ x))) := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    _ = x ⬝ᵥ (projectedGram D T S₀ *ᵥ x) := by
          rw [projectedGram_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Nonnegativity of the Rayleigh quotient of `projectedGram D T S₀`. -/
theorem rayleighQuotient_projectedGram_nonneg {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (D : Matrix m n ℝ) (T S₀ : Finset n)
    (x : ↥(T ∩ S₀) → ℝ) :
    0 ≤ Matrix.rayleighQuotient (projectedGram D T S₀) x := by
  rw [Matrix.rayleighQuotient_def, ← norm_sq_orth_subDict_eq_dotProduct_projectedGram]
  exact div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))

/-- Exact Rayleigh-quotient factorization of `‖(I - P_{D_{[n] \ T}}) D_{T ∩ S₀} x‖₂` for `x ≠ 0`.
-/
theorem norm_orth_subDict_eq_sqrt_rayleigh {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (D : Matrix m n ℝ) (T S₀ : Finset n)
    {x : ↥(T ∩ S₀) → ℝ} (hx : x ≠ 0) :
    ‖(WithLp.toLp 2 (subDict D (T ∩ S₀) *ᵥ x)) -
        dictProj D (Finset.univ \ T) (WithLp.toLp 2 (subDict D (T ∩ S₀) *ᵥ x))‖ =
      Real.sqrt (Matrix.rayleighQuotient (projectedGram D T S₀) x) * ‖WithLp.toLp 2 x‖ := by
  have hden : x ⬝ᵥ x = ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    simp [dotProduct, pow_two]
  have hne : x ⬝ᵥ x ≠ 0 := by
    rw [hden]
    refine pow_ne_zero 2 (norm_ne_zero_iff.mpr fun h ↦ hx ?_)
    exact congrArg WithLp.ofLp h
  have hsq : ‖(WithLp.toLp 2 (subDict D (T ∩ S₀) *ᵥ x)) -
      dictProj D (Finset.univ \ T) (WithLp.toLp 2 (subDict D (T ∩ S₀) *ᵥ x))‖ ^ 2 =
      (Real.sqrt (Matrix.rayleighQuotient (projectedGram D T S₀) x) * ‖WithLp.toLp 2 x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (rayleighQuotient_projectedGram_nonneg D T S₀ x),
      Matrix.rayleighQuotient_def, ← hden, div_mul_cancel₀ _ hne,
      norm_sq_orth_subDict_eq_dotProduct_projectedGram]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

/-- Lower bound on the restricted coefficient vector norm `‖c_{T ∩ S⁰}‖₂ ≥ √|T ∩ S⁰| λ₁`. -/
theorem norm_subvec_ge_sqrt_card_mul {n : Type*} [DecidableEq n]
    {T S₀ : Finset n} {c : n → ℝ} {lam1 : ℝ} (hlam1 : 0 ≤ lam1)
    (hc : ∀ i ∈ T ∩ S₀, lam1 ≤ |c i|) :
    Real.sqrt ((T ∩ S₀).card : ℝ) * lam1 ≤ ‖WithLp.toLp 2 (fun i : ↥(T ∩ S₀) ↦ c i.1)‖ := by
  have hsq : (Real.sqrt ((T ∩ S₀).card : ℝ) * lam1) ^ 2 ≤
      ‖WithLp.toLp 2 (fun i : ↥(T ∩ S₀) ↦ c i.1)‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    have hcard : ((T ∩ S₀).card : ℝ) * lam1 ^ 2 = ∑ _i : ↥(T ∩ S₀), lam1 ^ 2 := by
      simp [nsmul_eq_mul]
    rw [hcard]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : lam1 ≤ |c i.1| := hc i.1 i.2
    rw [← sq_abs (c i.1)]
    nlinarith [hlam1, abs_nonneg (c i.1)]
  nlinarith [mul_nonneg (Real.sqrt_nonneg ((T ∩ S₀).card : ℝ)) hlam1,
    norm_nonneg (WithLp.toLp 2 (fun i : ↥(T ∩ S₀) ↦ c i.1))]

/-- Repaired Rayleigh-quotient lower bound (Appendix C.4) on `‖(P_D - P_{D_{[n] \ T}}) y‖₂`
with the sharp `√|T ∩ S⁰|` multiplicity factor. -/
theorem norm_projDiff_ge_rayleigh {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    {D : Matrix m n ℝ} (hnorm : ∀ i : n, ‖colVec D i‖ = 1)
    {c : n → ℝ} {e y : EuclideanSpace ℝ m}
    (hy : y = D.toEuclideanLin (WithLp.toLp 2 c) + e) {ε lam1 lam2 : ℝ}
    (he : ‖e‖ ≤ ε) (hlam1 : 0 < lam1)
    {S₀ T : Finset n} (hc_ge : ∀ i ∈ S₀, lam1 ≤ |c i|) (hc_le : ∀ i ∉ S₀, |c i| ≤ lam2)
    (hne : (T ∩ S₀).Nonempty) :
    Real.sqrt ((T ∩ S₀).card : ℝ) *
        Real.sqrt (Matrix.rayleighQuotient (projectedGram D T S₀) (fun i : ↥(T ∩ S₀) ↦ c i.1)) *
        lam1 - ((T \ S₀).card : ℝ) * lam2 - ε ≤
      ‖(fullProj D - dictProj D (Finset.univ \ T)) y‖ := by
  let x : ↥(T ∩ S₀) → ℝ := fun i ↦ c i.1
  let f : n → EuclideanSpace ℝ m := fun i ↦
    c i • (colVec D i - dictProj D (Finset.univ \ T) (colVec D i))
  let u : EuclideanSpace ℝ m :=
    (WithLp.toLp 2 (subDict D (T ∩ S₀) *ᵥ x)) -
      dictProj D (Finset.univ \ T) (WithLp.toLp 2 (subDict D (T ∩ S₀) *ᵥ x))
  let v : EuclideanSpace ℝ m := ∑ i ∈ T \ S₀, f i
  let w : EuclideanSpace ℝ m := (fullProj D - dictProj D (Finset.univ \ T)) e
  have hu_eq : ∑ i ∈ T ∩ S₀, f i = u := by
    have hsum1 : ∑ i ∈ T ∩ S₀, c i • colVec D i = WithLp.toLp 2 (subDict D (T ∩ S₀) *ᵥ x) := by
      rw [toLp_subDict_mulVec_eq_sum]
      exact (Finset.sum_coe_sort (T ∩ S₀) (fun i ↦ c i • colVec D i)).symm
    have hsum2 : ∑ i ∈ T ∩ S₀, c i • dictProj D (Finset.univ \ T) (colVec D i) =
        dictProj D (Finset.univ \ T) (WithLp.toLp 2 (subDict D (T ∩ S₀) *ᵥ x)) := by
      rw [← hsum1, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
    calc ∑ i ∈ T ∩ S₀, f i
        = ∑ i ∈ T ∩ S₀, (c i • colVec D i - c i • dictProj D (Finset.univ \ T) (colVec D i)) :=
          Finset.sum_congr rfl fun i _ ↦ smul_sub _ _ _
      _ = (∑ i ∈ T ∩ S₀, c i • colVec D i) -
            ∑ i ∈ T ∩ S₀, c i • dictProj D (Finset.univ \ T) (colVec D i) :=
          Finset.sum_sub_distrib (f := fun i ↦ c i • colVec D i)
            (g := fun i ↦ c i • dictProj D (Finset.univ \ T) (colVec D i))
      _ = u := by rw [hsum1, hsum2]
  have hsplitT : ∑ i ∈ T, f i = (∑ i ∈ T ∩ S₀, f i) + ∑ i ∈ T \ S₀, f i := by
    have h1 : T.filter (fun i ↦ i ∈ S₀) = T ∩ S₀ := by ext i; simp
    have h2 : T.filter (fun i ↦ ¬ i ∈ S₀) = T \ S₀ := by ext i; simp
    rw [← Finset.sum_filter_add_sum_filter_not T (fun i ↦ i ∈ S₀) f, h1, h2]
  have hdecomp : (fullProj D - dictProj D (Finset.univ \ T)) y = u + v + w := by
    rw [projDiff_decomp_of_add_err D c e y hy T, hsplitT, hu_eq]
  have hx_ne : x ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hne
    intro hx0
    have hci : c i₀ = 0 := congr_fun hx0 ⟨i₀, hi₀⟩
    have hpos := hlam1.trans_le (hc_ge i₀ (Finset.mem_inter.mp hi₀).2)
    rw [hci, abs_zero] at hpos
    exact lt_irrefl 0 hpos
  have hu_lb : Real.sqrt ((T ∩ S₀).card : ℝ) *
      Real.sqrt (Matrix.rayleighQuotient (projectedGram D T S₀) x) * lam1 ≤ ‖u‖ := by
    rw [norm_orth_subDict_eq_sqrt_rayleigh D T S₀ hx_ne]
    have hvec := norm_subvec_ge_sqrt_card_mul (T := T) (S₀ := S₀) (c := c) hlam1.le
      fun i hi ↦ hc_ge i (Finset.mem_inter.mp hi).2
    calc Real.sqrt ((T ∩ S₀).card : ℝ) *
          Real.sqrt (Matrix.rayleighQuotient (projectedGram D T S₀) x) * lam1
        = Real.sqrt (Matrix.rayleighQuotient (projectedGram D T S₀) x) *
            (Real.sqrt ((T ∩ S₀).card : ℝ) * lam1) := by ring
      _ ≤ Real.sqrt (Matrix.rayleighQuotient (projectedGram D T S₀) x) * ‖WithLp.toLp 2 x‖ :=
          mul_le_mul_of_nonneg_left hvec (Real.sqrt_nonneg _)
  have hv_ub : ‖v‖ ≤ ((T \ S₀).card : ℝ) * lam2 := by
    calc ‖v‖
        ≤ ∑ i ∈ T \ S₀, ‖f i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ T \ S₀, lam2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          dsimp [f]
          rw [norm_smul, Real.norm_eq_abs]
          have hcol : ‖colVec D i - dictProj D (Finset.univ \ T) (colVec D i)‖ ≤ 1 := by
            simpa only [hnorm i] using
              norm_sub_dictProj_le D (Finset.univ \ T) (colVec D i)
          calc |c i| * ‖colVec D i - dictProj D (Finset.univ \ T) (colVec D i)‖
              ≤ |c i| * 1 := mul_le_mul_of_nonneg_left hcol (abs_nonneg _)
            _ = |c i| := mul_one _
            _ ≤ lam2 := hc_le i (Finset.mem_sdiff.mp hi).2
      _ = ((T \ S₀).card : ℝ) * lam2 := by simp [nsmul_eq_mul]
  have hw_ub : ‖w‖ ≤ ε := (norm_projDiff_le D (Finset.univ \ T) e).trans he
  have htri : ‖u‖ ≤ ‖u + v + w‖ + ‖v‖ + ‖w‖ := by
    have h1 : u = (u + v + w) - (v + w) := by abel
    calc ‖u‖ = ‖(u + v + w) - (v + w)‖ := congrArg norm h1
      _ ≤ ‖u + v + w‖ + ‖v + w‖ := norm_sub_le _ _
      _ ≤ ‖u + v + w‖ + (‖v‖ + ‖w‖) := add_le_add le_rfl (norm_add_le v w)
      _ = ‖u + v + w‖ + ‖v‖ + ‖w‖ := by ring
  rw [hdecomp]
  linarith

end ProjectedGramAndRayleigh

section RepairedPropThree

private lemma two_mul_sub_card_cast {N k l : ℕ} (hk : k ≤ N) (hl : l ≤ N - k) :
    (2 * (N - k) - l : ℝ) = ((N - k : ℕ) : ℝ) + ((N - k - l : ℕ) : ℝ) := by
  have hNk : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub hk
  have hNkl : ((N - k - l : ℕ) : ℝ) = ((N - k : ℕ) : ℝ) - (l : ℝ) := Nat.cast_sub hl
  linarith

/-- Repaired Proposition 3 (non-strict Eq. (4.3)): under the signal/noise gap
condition with the sharp `√|T ∩ S⁰|` factor, `Finset.univ \ S⁰` is an ESR removal set of size
`n - k`. -/
theorem isEsrRemovalSet_compl_of_rayleigh_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    {D : Matrix m n ℝ} (hnorm : ∀ i : n, ‖colVec D i‖ = 1)
    {c : n → ℝ} {e y : EuclideanSpace ℝ m}
    (hy : y = D.toEuclideanLin (WithLp.toLp 2 c) + e) {ε lam1 lam2 : ℝ}
    (he : ‖e‖ ≤ ε) (hlam1 : 0 < lam1) (_hlam2 : 0 ≤ lam2) (_hε : 0 ≤ ε)
    {S₀ : Finset n} {k : ℕ} (hcard : S₀.card = k) (hk : k < Fintype.card n)
    (hc_ge : ∀ i, i ∈ S₀ ↔ lam1 ≤ |c i|) (hc_le : ∀ i, i ∉ S₀ → |c i| ≤ lam2)
    (hray : ∀ T : Finset n, T.card = Fintype.card n - k → 1 ≤ (T ∩ S₀).card →
      (2 * (Fintype.card n - k) - (T ∩ S₀).card : ℝ) * lam2 + 2 * ε ≤
        Real.sqrt ((T ∩ S₀).card : ℝ) *
          Real.sqrt (Matrix.rayleighQuotient (projectedGram D T S₀)
            (fun i : ↥(T ∩ S₀) ↦ c i.1)) * lam1) :
    IsEsrRemovalSet D y (Fintype.card n - k) (Finset.univ \ S₀) := by
  have hcomp_card : (Finset.univ \ S₀).card = Fintype.card n - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard]
  rw [isEsrRemovalSet_def]
  refine ⟨hcomp_card, fun T hT ↦ ?_⟩
  by_cases hdisj : (T ∩ S₀).card = 0
  · have hsub : T ⊆ Finset.univ \ S₀ := by
      intro i hi
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hiS ↦ ?_⟩
      have hpos : 0 < (T ∩ S₀).card := Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨hi, hiS⟩⟩
      omega
    have heq : T = Finset.univ \ S₀ :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcomp_card, hT])
    rw [heq]
  · have hpos_ell : 1 ≤ (T ∩ S₀).card := Nat.pos_of_ne_zero hdisj
    have hne : (T ∩ S₀).Nonempty := Finset.card_pos.mp (by omega)
    have hupper : ‖(fullProj D - dictProj D (Finset.univ \ (Finset.univ \ S₀))) y‖ ≤
        ((Fintype.card n - k : ℕ) : ℝ) * lam2 + ε := by
      have hub := norm_projDiff_le_of_compl hnorm hy he (R := Finset.univ \ S₀)
        (fun i hi ↦ hc_le i (Finset.mem_sdiff.mp hi).2)
      rwa [hcomp_card] at hub
    have hlower : Real.sqrt ((T ∩ S₀).card : ℝ) *
        Real.sqrt (Matrix.rayleighQuotient (projectedGram D T S₀) (fun i : ↥(T ∩ S₀) ↦ c i.1)) *
        lam1 - ((T \ S₀).card : ℝ) * lam2 - ε ≤
        ‖(fullProj D - dictProj D (Finset.univ \ T)) y‖ :=
      norm_projDiff_ge_rayleigh hnorm hy he hlam1 (fun i hi ↦ (hc_ge i).mp hi) hc_le hne
    have hdiff_card : (T \ S₀).card = Fintype.card n - k - (T ∩ S₀).card := by
      have hs := Finset.card_inter_add_card_sdiff T S₀
      omega
    have hell_le : (T ∩ S₀).card ≤ Fintype.card n - k := by
      calc (T ∩ S₀).card ≤ T.card := Finset.card_le_card Finset.inter_subset_left
        _ = Fintype.card n - k := hT
    have hrayT := hray T hT hpos_ell
    have hcast := two_mul_sub_card_cast hk.le hell_le
    rw [hdiff_card] at hlower
    rw [hcast, add_mul] at hrayT
    have hnorm_le : ‖(fullProj D - dictProj D (Finset.univ \ (Finset.univ \ S₀))) y‖ ≤
        ‖(fullProj D - dictProj D (Finset.univ \ T)) y‖ := by
      linarith [hrayT]
    rw [dictScore_def, dictScore_def]
    exact div_le_div_of_nonneg_right hnorm_le (norm_nonneg y)

/-- Repaired Proposition 3 (strict Eq. (4.3)): when the Rayleigh inequality is
strict, `Finset.univ \ S⁰` is the unique ESR removal set of size `n - k`, so
`esrRemovalSet` equals `Finset.univ \ S⁰` and `esrRetainedSet` equals `S⁰`. -/
theorem esr_recovers_stls_support_unique {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    {D : Matrix m n ℝ} (hnorm : ∀ i : n, ‖colVec D i‖ = 1)
    {c : n → ℝ} {e y : EuclideanSpace ℝ m}
    (hy : y = D.toEuclideanLin (WithLp.toLp 2 c) + e) {ε lam1 lam2 : ℝ}
    (he : ‖e‖ ≤ ε) (hlam1 : 0 < lam1) (hlam2 : 0 ≤ lam2) (hε : 0 ≤ ε)
    {S₀ : Finset n} {k : ℕ} (hcard : S₀.card = k) (hk : k < Fintype.card n)
    (hc_ge : ∀ i, i ∈ S₀ ↔ lam1 ≤ |c i|) (hc_le : ∀ i, i ∉ S₀ → |c i| ≤ lam2)
    (hray : ∀ T : Finset n, T.card = Fintype.card n - k → 1 ≤ (T ∩ S₀).card →
      (2 * (Fintype.card n - k) - (T ∩ S₀).card : ℝ) * lam2 + 2 * ε <
        Real.sqrt ((T ∩ S₀).card : ℝ) *
          Real.sqrt (Matrix.rayleighQuotient (projectedGram D T S₀)
            (fun i : ↥(T ∩ S₀) ↦ c i.1)) * lam1) :
    (∀ A : Finset n, IsEsrRemovalSet D y (Fintype.card n - k) A ↔ A = Finset.univ \ S₀) ∧
      esrRemovalSet D y (Nat.sub_le (Fintype.card n) k) = Finset.univ \ S₀ ∧
      esrRetainedSet D y (Nat.sub_le (Fintype.card n) k) = S₀ := by
  have hcomp_esr : IsEsrRemovalSet D y (Fintype.card n - k) (Finset.univ \ S₀) :=
    isEsrRemovalSet_compl_of_rayleigh_le hnorm hy he hlam1 hlam2 hε hcard hk hc_ge hc_le
      fun T hT hpos ↦ (hray T hT hpos).le
  have hcomp_card : (Finset.univ \ S₀).card = Fintype.card n - k :=
    ((isEsrRemovalSet_def D y (Fintype.card n - k) (Finset.univ \ S₀)).mp hcomp_esr).1
  have hiff : ∀ A : Finset n,
      IsEsrRemovalSet D y (Fintype.card n - k) A ↔ A = Finset.univ \ S₀ := by
    intro A
    refine ⟨fun hA ↦ ?_, fun hA ↦ hA ▸ hcomp_esr⟩
    rw [isEsrRemovalSet_def] at hA
    by_cases hdisj : (A ∩ S₀).card = 0
    · have hsub : A ⊆ Finset.univ \ S₀ := by
        intro i hi
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hiS ↦ ?_⟩
        have hpos : 0 < (A ∩ S₀).card := Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨hi, hiS⟩⟩
        omega
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hcomp_card, hA.1])
    · have hpos_ell : 1 ≤ (A ∩ S₀).card := Nat.pos_of_ne_zero hdisj
      have hne : (A ∩ S₀).Nonempty := Finset.card_pos.mp (by omega)
      have hupper : ‖(fullProj D - dictProj D (Finset.univ \ (Finset.univ \ S₀))) y‖ ≤
          ((Fintype.card n - k : ℕ) : ℝ) * lam2 + ε := by
        have hub := norm_projDiff_le_of_compl hnorm hy he (R := Finset.univ \ S₀)
          (fun i hi ↦ hc_le i (Finset.mem_sdiff.mp hi).2)
        rwa [hcomp_card] at hub
      have hlower : Real.sqrt ((A ∩ S₀).card : ℝ) *
          Real.sqrt (Matrix.rayleighQuotient (projectedGram D A S₀)
            (fun i : ↥(A ∩ S₀) ↦ c i.1)) *
          lam1 - ((A \ S₀).card : ℝ) * lam2 - ε ≤
          ‖(fullProj D - dictProj D (Finset.univ \ A)) y‖ :=
        norm_projDiff_ge_rayleigh hnorm hy he hlam1 (fun i hi ↦ (hc_ge i).mp hi) hc_le hne
      have hdiff_card : (A \ S₀).card = Fintype.card n - k - (A ∩ S₀).card := by
        have hs := Finset.card_inter_add_card_sdiff A S₀
        have hAc := hA.1
        omega
      have hell_le : (A ∩ S₀).card ≤ Fintype.card n - k := by
        calc (A ∩ S₀).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
          _ = Fintype.card n - k := hA.1
      have hrayA := hray A hA.1 hpos_ell
      have hcast := two_mul_sub_card_cast hk.le hell_le
      rw [hdiff_card] at hlower
      rw [hcast, add_mul] at hrayA
      have hlt_norm : ‖(fullProj D - dictProj D (Finset.univ \ (Finset.univ \ S₀))) y‖ <
          ‖(fullProj D - dictProj D (Finset.univ \ A)) y‖ := by
        linarith [hrayA]
      have hpos_norm : 0 < ‖(fullProj D - dictProj D (Finset.univ \ A)) y‖ :=
        lt_of_le_of_lt (norm_nonneg _) hlt_norm
      have hy_ne : y ≠ 0 := by
        intro hy0
        rw [hy0, map_zero, norm_zero] at hpos_norm
        exact lt_irrefl 0 hpos_norm
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
      have hlt_score : dictScore D (Finset.univ \ S₀) y < dictScore D A y := by
        rw [dictScore_def, dictScore_def]
        exact div_lt_div_of_pos_right hlt_norm hy_pos
      have hle_score := hA.2 (Finset.univ \ S₀) hcomp_card
      exact False.elim ((not_le_of_gt hlt_score) hle_score)
  have hrem : esrRemovalSet D y (Nat.sub_le (Fintype.card n) k) = Finset.univ \ S₀ :=
    (hiff _).mp (esrRemovalSet_spec D y (Nat.sub_le (Fintype.card n) k))
  have hret : esrRetainedSet D y (Nat.sub_le (Fintype.card n) k) = S₀ := by
    rw [esrRetainedSet_def, hrem, Finset.sdiff_sdiff_eq_self (Finset.subset_univ S₀)]
  exact ⟨hiff, hrem, hret⟩

/-- Corollary of `esr_recovers_stls_support_unique` under the exact decomposition hypotheses of
Condition (1) in Proposition 3: `P_D y = D c` and `y = P_D y + e`. -/
theorem esr_recovers_stls_support_of_fullProj {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    {D : Matrix m n ℝ} (hnorm : ∀ i : n, ‖colVec D i‖ = 1)
    {c : n → ℝ} {e y : EuclideanSpace ℝ m}
    (hy_proj : fullProj D y = D.toEuclideanLin (WithLp.toLp 2 c))
    (hy_err : y = fullProj D y + e) {ε lam1 lam2 : ℝ}
    (he : ‖e‖ ≤ ε) (hlam1 : 0 < lam1) (hlam2 : 0 ≤ lam2) (hε : 0 ≤ ε)
    {S₀ : Finset n} {k : ℕ} (hcard : S₀.card = k) (hk : k < Fintype.card n)
    (hc_ge : ∀ i, i ∈ S₀ ↔ lam1 ≤ |c i|) (hc_le : ∀ i, i ∉ S₀ → |c i| ≤ lam2)
    (hray : ∀ T : Finset n, T.card = Fintype.card n - k → 1 ≤ (T ∩ S₀).card →
      (2 * (Fintype.card n - k) - (T ∩ S₀).card : ℝ) * lam2 + 2 * ε <
        Real.sqrt ((T ∩ S₀).card : ℝ) *
          Real.sqrt (Matrix.rayleighQuotient (projectedGram D T S₀)
            (fun i : ↥(T ∩ S₀) ↦ c i.1)) * lam1) :
    (∀ A : Finset n, IsEsrRemovalSet D y (Fintype.card n - k) A ↔ A = Finset.univ \ S₀) ∧
      esrRemovalSet D y (Nat.sub_le (Fintype.card n) k) = Finset.univ \ S₀ ∧
      esrRetainedSet D y (Nat.sub_le (Fintype.card n) k) = S₀ := by
  have hy : y = D.toEuclideanLin (WithLp.toLp 2 c) + e := by rw [hy_err, hy_proj]
  exact esr_recovers_stls_support_unique hnorm hy he hlam1 hlam2 hε hcard hk hc_ge hc_le hray

end RepairedPropThree

section RepairedTheoremOne

private lemma gbsr_step_not_mem_support {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {D : Matrix m n ℝ} (hnorm : ∀ i : n, ‖colVec D i‖ = 1)
    {c : n → ℝ} {e y : EuclideanSpace ℝ m}
    (hy : y = D.toEuclideanLin (WithLp.toLp 2 c) + e) {ε lam1 lam2 ω : ℝ}
    (he : ‖e‖ ≤ ε) (hlam1 : 0 < lam1) (hlam2 : 0 ≤ lam2) (_hω : 0 < ω)
    {S₀ : Finset n} {k : ℕ} (hcard : S₀.card = k)
    (hc_ge : ∀ i, i ∈ S₀ → lam1 ≤ |c i|) (hc_le : ∀ i, i ∉ S₀ → |c i| ≤ lam2)
    (hcoh : ∀ i : n, ω < ‖colVec D i - dictProj D (Finset.univ \ {i}) (colVec D i)‖)
    (hgap : (2 * (Fintype.card n - k) - 1 : ℝ) * lam2 + 2 * ε ≤ lam1 * ω)
    {R : Finset n} {s : ℕ} (hs : s < Fintype.card n - k)
    (hR_card : R.card = s) (hR_sub : R ⊆ Finset.univ \ S₀)
    {j_s : n} (hj_not_mem : j_s ∉ R)
    (hj_min : ∀ ℓ ∉ R, dictScore D (R ∪ {j_s}) y ≤ dictScore D (R ∪ {ℓ}) y) :
    j_s ∉ S₀ := by
  intro hj_mem
  have hcomp_card : (Finset.univ \ S₀).card = Fintype.card n - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard]
  have hne_diff : ((Finset.univ \ S₀) \ R).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hle := Finset.card_le_card hemp
    omega
  obtain ⟨i₀, hi₀⟩ := hne_diff
  have hi₀_notS : i₀ ∉ S₀ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi₀).1).2
  have hi₀_notR : i₀ ∉ R := (Finset.mem_sdiff.mp hi₀).2
  have hRi₀_card : (R ∪ {i₀}).card = s + 1 := by
    rw [Finset.union_comm, ← Finset.insert_eq, Finset.card_insert_of_notMem hi₀_notR, hR_card]
  have hRi₀_ub : ‖(fullProj D - dictProj D (Finset.univ \ (R ∪ {i₀}))) y‖ ≤
      ((s + 1 : ℕ) : ℝ) * lam2 + ε := by
    have hub := norm_projDiff_le_of_compl hnorm hy he (R := R ∪ {i₀}) fun i hi ↦ by
      rcases Finset.mem_union.mp hi with hiR | hii₀
      · exact hc_le i (Finset.mem_sdiff.mp (hR_sub hiR)).2
      · rw [Finset.mem_singleton.mp hii₀]
        exact hc_le i₀ hi₀_notS
    rwa [hRi₀_card] at hub
  let T := R ∪ {j_s}
  let f : n → EuclideanSpace ℝ m := fun i ↦
    c i • (colVec D i - dictProj D (Finset.univ \ T) (colVec D i))
  have hT_decomp : (fullProj D - dictProj D (Finset.univ \ T)) y =
      f j_s + ∑ i ∈ R, f i + (fullProj D - dictProj D (Finset.univ \ T)) e := by
    rw [projDiff_decomp_of_add_err D c e y hy T]
    have hsumT : ∑ i ∈ T, f i = f j_s + ∑ i ∈ R, f i := by
      rw [show T = insert j_s R by dsimp [T]; rw [Finset.union_comm, ← Finset.insert_eq]]
      exact Finset.sum_insert hj_not_mem
    rw [hsumT]
  have hsub_compl : Finset.univ \ T ⊆ Finset.univ \ {j_s} := by
    refine Finset.sdiff_subset_sdiff Finset.Subset.rfl ?_
    exact Finset.subset_union_right
  have hanti : ω < ‖colVec D j_s - dictProj D (Finset.univ \ T) (colVec D j_s)‖ :=
    lt_of_lt_of_le (hcoh j_s) (norm_sub_dictProj_antitone hsub_compl (colVec D j_s))
  have hfj_lb : lam1 * ω < ‖f j_s‖ := by
    dsimp [f]
    rw [norm_smul, Real.norm_eq_abs]
    have hlt1 : lam1 * ω < lam1 * ‖colVec D j_s - dictProj D (Finset.univ \ T) (colVec D j_s)‖ :=
      mul_lt_mul_of_pos_left hanti hlam1
    have hle2 : lam1 * ‖colVec D j_s - dictProj D (Finset.univ \ T) (colVec D j_s)‖ ≤
        |c j_s| * ‖colVec D j_s - dictProj D (Finset.univ \ T) (colVec D j_s)‖ :=
      mul_le_mul_of_nonneg_right (hc_ge j_s hj_mem) (norm_nonneg _)
    exact lt_of_lt_of_le hlt1 hle2
  have hR_ub : ‖∑ i ∈ R, f i‖ ≤ (s : ℝ) * lam2 := by
    calc ‖∑ i ∈ R, f i‖
        ≤ ∑ i ∈ R, ‖f i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ R, lam2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          dsimp [f]
          rw [norm_smul, Real.norm_eq_abs]
          have hcol : ‖colVec D i - dictProj D (Finset.univ \ T) (colVec D i)‖ ≤ 1 := by
            simpa only [hnorm i] using norm_sub_dictProj_le D (Finset.univ \ T) (colVec D i)
          calc |c i| * ‖colVec D i - dictProj D (Finset.univ \ T) (colVec D i)‖
              ≤ |c i| * 1 := mul_le_mul_of_nonneg_left hcol (abs_nonneg _)
            _ = |c i| := mul_one _
            _ ≤ lam2 := hc_le i (Finset.mem_sdiff.mp (hR_sub hi)).2
      _ = (s : ℝ) * lam2 := by simp [hR_card, nsmul_eq_mul]
  have herr_ub : ‖(fullProj D - dictProj D (Finset.univ \ T)) e‖ ≤ ε :=
    (norm_projDiff_le D (Finset.univ \ T) e).trans he
  have htri : ‖f j_s‖ ≤ ‖f j_s + ∑ i ∈ R, f i + (fullProj D - dictProj D (Finset.univ \ T)) e‖ +
      ‖∑ i ∈ R, f i‖ + ‖(fullProj D - dictProj D (Finset.univ \ T)) e‖ := by
    have h1 : f j_s = (f j_s + ∑ i ∈ R, f i + (fullProj D - dictProj D (Finset.univ \ T)) e) -
        (∑ i ∈ R, f i + (fullProj D - dictProj D (Finset.univ \ T)) e) := by abel
    calc ‖f j_s‖
        = ‖(f j_s + ∑ i ∈ R, f i + (fullProj D - dictProj D (Finset.univ \ T)) e) -
            (∑ i ∈ R, f i + (fullProj D - dictProj D (Finset.univ \ T)) e)‖ := congrArg norm h1
      _ ≤ ‖f j_s + ∑ i ∈ R, f i + (fullProj D - dictProj D (Finset.univ \ T)) e‖ +
            ‖∑ i ∈ R, f i + (fullProj D - dictProj D (Finset.univ \ T)) e‖ := norm_sub_le _ _
      _ ≤ ‖f j_s + ∑ i ∈ R, f i + (fullProj D - dictProj D (Finset.univ \ T)) e‖ +
            (‖∑ i ∈ R, f i‖ + ‖(fullProj D - dictProj D (Finset.univ \ T)) e‖) :=
          add_le_add le_rfl (norm_add_le _ _)
      _ = ‖f j_s + ∑ i ∈ R, f i + (fullProj D - dictProj D (Finset.univ \ T)) e‖ +
            ‖∑ i ∈ R, f i‖ + ‖(fullProj D - dictProj D (Finset.univ \ T)) e‖ := by ring
  have hT_lb : lam1 * ω - (s : ℝ) * lam2 - ε <
      ‖(fullProj D - dictProj D (Finset.univ \ T)) y‖ := by
    rw [hT_decomp]
    linarith
  have hcoef : (2 * s + 1 : ℝ) * lam2 ≤ (2 * (Fintype.card n - k) - 1 : ℝ) * lam2 := by
    have hk_le : k ≤ Fintype.card n := by omega
    have hle_nat : 2 * s + 1 ≤ 2 * (Fintype.card n - k) - 1 := by omega
    have h1 : (2 * s + 1 : ℝ) ≤ ((2 * (Fintype.card n - k) - 1 : ℕ) : ℝ) := by
      exact_mod_cast hle_nat
    have hge1 : 1 ≤ 2 * (Fintype.card n - k) := by omega
    have h2 : ((2 * (Fintype.card n - k) - 1 : ℕ) : ℝ) = (2 * (Fintype.card n - k) - 1 : ℝ) := by
      rw [Nat.cast_sub hge1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub hk_le]
    rw [h2] at h1
    exact mul_le_mul_of_nonneg_right h1 hlam2
  have hlt_norm : ‖(fullProj D - dictProj D (Finset.univ \ (R ∪ {i₀}))) y‖ <
      ‖(fullProj D - dictProj D (Finset.univ \ T)) y‖ := by
    have hcast_s : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; rfl
    rw [hcast_s] at hRi₀_ub
    linarith
  have hpos_norm : 0 < ‖(fullProj D - dictProj D (Finset.univ \ T)) y‖ :=
    lt_of_le_of_lt (norm_nonneg _) hlt_norm
  have hy_ne : y ≠ 0 := by
    intro hy0
    rw [hy0, map_zero, norm_zero] at hpos_norm
    exact lt_irrefl 0 hpos_norm
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  have hlt_score : dictScore D (R ∪ {i₀}) y < dictScore D T y := by
    rw [dictScore_def, dictScore_def]
    exact div_lt_div_of_pos_right hlt_norm hy_pos
  exact (not_le_of_gt hlt_score) (hj_min i₀ hi₀_notR)

/-- Repaired Remark after Theorem 1 (without Eq. (4.3)): under the repaired
coherence gap (Eq. (4.4), `2(n - k) - 1` replacing `2k - 1`), any `n - k` steps of GBSR
exclusively remove `[n] \ S⁰` and terminate at `J^{n - k - 1} = S⁰`. -/
theorem gbsr_removes_compl_support {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {D : Matrix m n ℝ} (hnorm : ∀ i : n, ‖colVec D i‖ = 1)
    {c : n → ℝ} {e y : EuclideanSpace ℝ m}
    (hy : y = D.toEuclideanLin (WithLp.toLp 2 c) + e) {ε lam1 lam2 ω : ℝ}
    (he : ‖e‖ ≤ ε) (hlam1 : 0 < lam1) (hlam2 : 0 ≤ lam2) (_hε : 0 ≤ ε) (hω : 0 < ω)
    {S₀ : Finset n} {k : ℕ} (hcard : S₀.card = k) (hk : k < Fintype.card n)
    (hc_ge : ∀ i, i ∈ S₀ → lam1 ≤ |c i|) (hc_le : ∀ i, i ∉ S₀ → |c i| ≤ lam2)
    (hcoh : ∀ i : n, ω < ‖colVec D i - dictProj D (Finset.univ \ {i}) (colVec D i)‖)
    (hgap : (2 * (Fintype.card n - k) - 1 : ℝ) * lam2 + 2 * ε ≤ lam1 * ω)
    {j : ℕ → n} {J : ℕ → Finset n} (hrun : IsGbsrRun D y (Fintype.card n - k) j J) :
    (∀ r < Fintype.card n - k, j r ∉ S₀) ∧
      J (Fintype.card n - k - 1) = S₀ ∧
      (Finset.range (Fintype.card n - k)).image j = Finset.univ \ S₀ := by
  have hind : ∀ r, r < Fintype.card n - k →
      j r ∉ S₀ ∧
        J r = Finset.univ \ (Finset.range (r + 1)).image j ∧
        ((Finset.range (r + 1)).image j).card = r + 1 ∧
        (Finset.range (r + 1)).image j ⊆ Finset.univ \ S₀ := by
    intro r
    induction r with
    | zero =>
      intro hr
      have hj0 : j 0 ∉ S₀ :=
        gbsr_step_not_mem_support hnorm hy he hlam1 hlam2 hω hcard hc_ge hc_le hcoh hgap hr
          Finset.card_empty (Finset.empty_subset _) (Finset.notMem_empty _)
          fun ℓ _ ↦ by
            simpa only [Finset.empty_union, ← itemScore_def] using hrun.base_min ℓ
      have himg : (Finset.range 1).image j = {j 0} := by
        rw [Finset.range_one, Finset.image_singleton]
      refine ⟨hj0, ?_, ?_, ?_⟩
      · rw [hrun.base_set, himg]
      · rw [himg, Finset.card_singleton]
      · rw [himg, Finset.singleton_subset_iff]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj0⟩
    | succ r ih =>
      intro hr
      obtain ⟨_, hJr, hcard_r, hsub_r⟩ := ih (Nat.lt_of_succ_lt hr)
      set R := (Finset.range (r + 1)).image j
      have hR_eq : Finset.univ \ J r = R := by
        rw [hJr, Finset.sdiff_sdiff_eq_self (Finset.subset_univ R)]
      have hj_mem_Jr : j (r + 1) ∈ J r := hrun.step_mem r hr
      have hj_notR : j (r + 1) ∉ R := by
        intro hmem
        have hmem' : j (r + 1) ∈ Finset.univ \ J r := hR_eq ▸ hmem
        exact (Finset.mem_sdiff.mp hmem').2 hj_mem_Jr
      have hj_min : ∀ ℓ ∉ R, dictScore D (R ∪ {j (r + 1)}) y ≤ dictScore D (R ∪ {ℓ}) y := by
        intro ℓ hℓ
        have hℓ_Jr : ℓ ∈ J r := by
          by_contra hnot
          exact hℓ (hR_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ ℓ, hnot⟩)
        simpa only [hR_eq] using hrun.step_min r hr ℓ hℓ_Jr
      have hjs : j (r + 1) ∉ S₀ :=
        gbsr_step_not_mem_support hnorm hy he hlam1 hlam2 hω hcard hc_ge hc_le hcoh hgap hr
          hcard_r hsub_r hj_notR hj_min
      have himg_succ : (Finset.range (r + 2)).image j = R ∪ {j (r + 1)} := by
        rw [Finset.range_add_one, Finset.image_insert, Finset.insert_eq, Finset.union_comm]
      refine ⟨hjs, ?_, ?_, ?_⟩
      · rw [hrun.step_set r hr, hJr, himg_succ]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton, not_or]
      · rw [himg_succ, Finset.union_comm, ← Finset.insert_eq,
          Finset.card_insert_of_notMem hj_notR, hcard_r]
      · rw [himg_succ, Finset.union_subset_iff]
        refine ⟨hsub_r, ?_⟩
        rw [Finset.singleton_subset_iff]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjs⟩
  have hK_pos : 0 < Fintype.card n - k := Nat.sub_pos_of_lt hk
  have hlast_lt : Fintype.card n - k - 1 < Fintype.card n - k := Nat.sub_lt hK_pos Nat.one_pos
  have hlast_succ : Fintype.card n - k - 1 + 1 = Fintype.card n - k :=
    Nat.sub_add_cancel hK_pos
  obtain ⟨_, hJ_last, hcard_last, hsub_last⟩ := hind (Fintype.card n - k - 1) hlast_lt
  rw [hlast_succ] at hJ_last hcard_last hsub_last
  have hcomp_card : (Finset.univ \ S₀).card = Fintype.card n - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard]
  have himg_eq : (Finset.range (Fintype.card n - k)).image j = Finset.univ \ S₀ :=
    Finset.eq_of_subset_of_card_le hsub_last (by rw [hcomp_card, hcard_last])
  have hJ_eq : J (Fintype.card n - k - 1) = S₀ := by
    rw [hJ_last, himg_eq, Finset.sdiff_sdiff_eq_self (Finset.subset_univ S₀)]
  exact ⟨fun r hr ↦ (hind r hr).1, hJ_eq, himg_eq⟩

/-- Repaired Theorem 1: under the hypotheses of Proposition 3 (strict Eq. (4.3)) and the
coherence condition Eq. (4.4), GBSR and ESR produce the same retained and removed sub-dictionaries
`J^{n-k-1} = D_{n-k} = S⁰` and `[n] \ J^{n-k-1} = A_{n-k} = [n] \ S⁰`. -/
theorem gbsr_aligns_with_esr {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    {D : Matrix m n ℝ} (hnorm : ∀ i : n, ‖colVec D i‖ = 1)
    {c : n → ℝ} {e y : EuclideanSpace ℝ m}
    (hy : y = D.toEuclideanLin (WithLp.toLp 2 c) + e) {ε lam1 lam2 ω : ℝ}
    (he : ‖e‖ ≤ ε) (hlam1 : 0 < lam1) (hlam2 : 0 ≤ lam2) (hε : 0 ≤ ε) (hω : 0 < ω)
    {S₀ : Finset n} {k : ℕ} (hcard : S₀.card = k) (hk : k < Fintype.card n)
    (hc_ge : ∀ i, i ∈ S₀ ↔ lam1 ≤ |c i|) (hc_le : ∀ i, i ∉ S₀ → |c i| ≤ lam2)
    (hray : ∀ T : Finset n, T.card = Fintype.card n - k → 1 ≤ (T ∩ S₀).card →
      (2 * (Fintype.card n - k) - (T ∩ S₀).card : ℝ) * lam2 + 2 * ε <
        Real.sqrt ((T ∩ S₀).card : ℝ) *
          Real.sqrt (Matrix.rayleighQuotient (projectedGram D T S₀)
            (fun i : ↥(T ∩ S₀) ↦ c i.1)) * lam1)
    (hcoh : ∀ i : n, ω < ‖colVec D i - dictProj D (Finset.univ \ {i}) (colVec D i)‖)
    (hgap : (2 * (Fintype.card n - k) - 1 : ℝ) * lam2 + 2 * ε ≤ lam1 * ω)
    {j : ℕ → n} {J : ℕ → Finset n} (hrun : IsGbsrRun D y (Fintype.card n - k) j J) :
    J (Fintype.card n - k - 1) = esrRetainedSet D y (Nat.sub_le (Fintype.card n) k) ∧
      Finset.univ \ J (Fintype.card n - k - 1) =
        esrRemovalSet D y (Nat.sub_le (Fintype.card n) k) := by
  obtain ⟨_, hrem, hret⟩ :=
    esr_recovers_stls_support_unique hnorm hy he hlam1 hlam2 hε hcard hk hc_ge hc_le hray
  obtain ⟨_, hJ, _⟩ :=
    gbsr_removes_compl_support hnorm hy he hlam1 hlam2 hε hω hcard hk
      (fun i hi ↦ (hc_ge i).mp hi) hc_le hcoh hgap hrun
  refine ⟨?_, ?_⟩
  · rw [hJ, hret]
  · rw [hJ, hrem]

end RepairedTheoremOne

section OrthonormalAndWitness

/-- Remark after Proposition 3 (line 704): if the dictionary columns are orthonormal,
then `projectedGram D T S⁰ = 1` and `Matrix.rayleighQuotient (projectedGram D T S⁰) x = 1` for
every `x ≠ 0`. -/
theorem orthonormal_projectedGram_eq_one {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {D : Matrix m n ℝ} (hD : Orthonormal ℝ (colVec D))
    (T S₀ : Finset n) :
    projectedGram D T S₀ = 1 ∧
      ∀ x : ↥(T ∩ S₀) → ℝ, x ≠ 0 → Matrix.rayleighQuotient (projectedGram D T S₀) x = 1 := by
  let H := subDict D (Finset.univ \ T)
  let A := subDict D (T ∩ S₀)
  let P := Matrix.orthComplementProjMatrix H
  have hPA : P * A = A := by
    ext r b
    have hb_orth : colVec D b.1 ∈ (Matrix.colSubspace H)ᗮ := by
      rw [Submodule.mem_orthogonal']
      intro w hw
      rw [colSubspace_subDict_eq_span] at hw
      refine Submodule.span_induction
        (p := fun z _ ↦ ⟪colVec D b.1, z⟫_ℝ = 0)
        ?_ (inner_zero_right _)
        (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
        (fun a _ _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero]) hw
      rintro _ ⟨i, hi, rfl⟩
      have hne : b.1 ≠ i := by
        intro heq
        have hbT : b.1 ∈ T := (Finset.mem_inter.mp b.2).1
        rw [heq] at hbT
        exact (Finset.mem_sdiff.mp hi).2 hbT
      exact hD.inner_eq_zero hne
    have hproj_zero : (Matrix.colSubspace H).starProjection (colVec D b.1) = 0 :=
      starProjection_eq_zero_of_mem_orthogonal hb_orth
    have hcomp_eq : P *ᵥ (fun i ↦ D i b.1) = fun i ↦ D i b.1 := by
      have hstar := Matrix.starProjection_colSubspace_orthogonal_eq H (fun i ↦ D i b.1)
      have hcol_eq : WithLp.toLp 2 (fun i ↦ D i b.1) = colVec D b.1 := by rw [← colVec_def]
      rw [hcol_eq, Submodule.starProjection_orthogonal_val, hproj_zero, sub_zero,
        ← hcol_eq] at hstar
      exact congrArg WithLp.ofLp hstar.symm
    have hmul_col : (P * A) r b = (P *ᵥ (fun i ↦ D i b.1)) r := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, A, subDict_apply]
    rw [hmul_col, hcomp_eq]
    simp [A]
  have hgram : projectedGram D T S₀ = 1 := by
    rw [projectedGram_def, Matrix.mul_assoc, hPA]
    ext a b
    have hinner : (Aᵀ * A) a b = ⟪colVec D a.1, colVec D b.1⟫_ℝ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, A, subDict_apply,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, colVec_apply]
      exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [hinner]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.one_apply_eq, real_inner_self_eq_norm_sq, hD.1 a.1, one_pow]
    · have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
      rw [Matrix.one_apply_ne hab, hD.inner_eq_zero hne]
  refine ⟨hgram, fun x hx ↦ ?_⟩
  rw [hgram, Matrix.rayleighQuotient_def, Matrix.one_mulVec]
  have hden : x ⬝ᵥ x ≠ 0 := by
    intro h0
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg (x i))).mp h0
    exact hx (funext fun i ↦ mul_self_eq_zero.mp (hsum i (Finset.mem_univ i)))
  exact div_self hden

private noncomputable def gbsrBuild {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Nonempty n] (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m) : ℕ → (Finset n × n)
  | 0 =>
    let j0 := (Finset.exists_min_image Finset.univ (fun ℓ ↦ itemScore D ℓ y)
      Finset.univ_nonempty).choose
    (Finset.univ \ {j0}, j0)
  | r + 1 =>
    let prev := gbsrBuild D y r
    if h : prev.1.Nonempty then
      let jr := (Finset.exists_min_image prev.1
        (fun ℓ ↦ dictScore D ((Finset.univ \ prev.1) ∪ {ℓ}) y) h).choose
      (prev.1 \ {jr}, jr)
    else prev

/-- General existence of a valid GBSR run of length `K` whenever `1 ≤ K ≤ Fintype.card n`. -/
theorem exists_isGbsrRun {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m) {K : ℕ}
    (hK0 : 1 ≤ K) (hK : K ≤ Fintype.card n) :
    ∃ j : ℕ → n, ∃ J : ℕ → Finset n, IsGbsrRun D y K j J := by
  have : Nonempty n :=
    Fintype.card_pos_iff.mp ((lt_of_lt_of_le Nat.zero_lt_one hK0).trans_le hK)
  let J : ℕ → Finset n := fun r ↦ (gbsrBuild D y r).1
  let j : ℕ → n := fun r ↦ (gbsrBuild D y r).2
  have hcard : ∀ r, r < K → (J r).card = Fintype.card n - (r + 1) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [J, gbsrBuild]
      set j0 := (Finset.exists_min_image Finset.univ (fun ℓ ↦ itemScore D ℓ y)
        Finset.univ_nonempty).choose
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_singleton]
    | succ r ih =>
      intro hr
      have hprev_card := ih (Nat.lt_of_succ_lt hr)
      have hne : (J r).Nonempty := Finset.card_pos.mp (by omega)
      have hJsucc : J (r + 1) = J r \ {j (r + 1)} := by
        dsimp only [J, j, gbsrBuild]
        split_ifs with h
        · rfl
        · exact False.elim (h hne)
      have hj_mem : j (r + 1) ∈ J r := by
        dsimp only [j, gbsrBuild]
        split_ifs with h
        · exact (Finset.exists_min_image (J r)
            (fun ℓ ↦ dictScore D ((Finset.univ \ J r) ∪ {ℓ}) y) h).choose_spec.1
        · exact False.elim (h hne)
      rw [hJsucc, Finset.card_sdiff,
        Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hj_mem),
        Finset.card_singleton, hprev_card]
      omega
  refine ⟨j, J, ⟨hK, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro ℓ
    exact (Finset.exists_min_image Finset.univ (fun x ↦ itemScore D x y)
      Finset.univ_nonempty).choose_spec.2 ℓ (Finset.mem_univ ℓ)
  · rfl
  · intro r hr
    have hprev_card := hcard r (Nat.lt_of_succ_lt hr)
    have hne : (J r).Nonempty := Finset.card_pos.mp (by omega)
    dsimp only [j, gbsrBuild]
    split_ifs with h
    · exact (Finset.exists_min_image (J r)
        (fun ℓ ↦ dictScore D ((Finset.univ \ J r) ∪ {ℓ}) y) h).choose_spec.1
    · exact False.elim (h hne)
  · intro r hr ℓ hℓ
    have hprev_card := hcard r (Nat.lt_of_succ_lt hr)
    have hne : (J r).Nonempty := Finset.card_pos.mp (by omega)
    dsimp only [j, J, gbsrBuild]
    split_ifs with h
    · exact (Finset.exists_min_image (J r)
        (fun x ↦ dictScore D ((Finset.univ \ J r) ∪ {x}) y) h).choose_spec.2 ℓ hℓ
    · exact False.elim (h hne)
  · intro r hr
    have hprev_card := hcard r (Nat.lt_of_succ_lt hr)
    have hne : (J r).Nonempty := Finset.card_pos.mp (by omega)
    dsimp only [J, j, gbsrBuild]
    split_ifs with h
    · rfl
    · exact False.elim (h hne)

private def witnessD : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of ![![1, 3 / 5, 0], ![0, 4 / 5, 0], ![0, 0, 1], ![0, 0, 0]]

private def witnessC : Fin 3 → ℝ := ![10, 1 / 10, 1 / 10]

private def witnessE : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 0, 0, 1 / 10]

private def witnessS₀ : Finset (Fin 3) := {0}

private lemma witnessD_inner_01 : ⟪colVec witnessD 0, colVec witnessD 1⟫_ℝ = 3 / 5 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, colVec_apply, Fin.sum_univ_four,
    witnessD, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

private lemma witnessD_inner_02 : ⟪colVec witnessD 0, colVec witnessD 2⟫_ℝ = 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, colVec_apply, Fin.sum_univ_four,
    witnessD, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

private lemma witnessD_inner_12 : ⟪colVec witnessD 1, colVec witnessD 2⟫_ℝ = 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, colVec_apply, Fin.sum_univ_four,
    witnessD, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

private lemma witnessD_col_norm (i : Fin 3) : ‖colVec witnessD i‖ = 1 := by
  have hsq : ‖colVec witnessD i‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, colVec_apply, Fin.sum_univ_four]
    fin_cases i <;> simp [witnessD, Matrix.of_apply]
    norm_num
  nlinarith [norm_nonneg (colVec witnessD i)]

private lemma witnessD_dictProj_eq_zero_of_orth {S : Finset (Fin 3)} {i : Fin 3}
    (h : ∀ j ∈ S, ⟪colVec witnessD j, colVec witnessD i⟫_ℝ = 0) :
    dictProj witnessD S (colVec witnessD i) = 0 := by
  rw [dictProj_def]
  apply starProjection_eq_zero_of_mem_orthogonal
  rw [Submodule.mem_orthogonal']
  intro w hw
  rw [colSubspace_subDict_eq_span] at hw
  refine Submodule.span_induction
    (p := fun z _ ↦ ⟪colVec witnessD i, z⟫_ℝ = 0)
    ?_ (inner_zero_right _)
    (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
    (fun a _ _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero]) hw
  rintro _ ⟨j, hj, rfl⟩
  rw [real_inner_comm]
  exact h j hj

private lemma witnessD_dictProj_1_on_0 :
    dictProj witnessD {1} (colVec witnessD 0) = (3 / 5 : ℝ) • colVec witnessD 1 := by
  rw [dictProj_def]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [colSubspace_subDict_eq_span]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, Finset.mem_singleton_self 1, rfl⟩)
  · intro w hw
    rw [colSubspace_subDict_eq_span] at hw
    refine Submodule.span_induction
      (p := fun z _ ↦ ⟪colVec witnessD 0 - (3 / 5 : ℝ) • colVec witnessD 1, z⟫_ℝ = 0)
      ?_ (inner_zero_right _)
      (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun a _ _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero]) hw
    rintro _ ⟨j, hj, rfl⟩
    rw [Finset.mem_singleton.mp hj, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, witnessD_col_norm 1, one_pow, mul_one,
      witnessD_inner_01, sub_self]

private lemma witnessD_dictProj_12_on_0 :
    dictProj witnessD {1, 2} (colVec witnessD 0) = (3 / 5 : ℝ) • colVec witnessD 1 := by
  rw [dictProj_def]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [colSubspace_subDict_eq_span]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp, rfl⟩)
  · intro w hw
    rw [colSubspace_subDict_eq_span] at hw
    refine Submodule.span_induction
      (p := fun z _ ↦ ⟪colVec witnessD 0 - (3 / 5 : ℝ) • colVec witnessD 1, z⟫_ℝ = 0)
      ?_ (inner_zero_right _)
      (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun a _ _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero]) hw
    rintro _ ⟨j, hj, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        witnessD_col_norm 1, one_pow, mul_one, witnessD_inner_01, sub_self]
    · rw [inner_sub_left, real_inner_smul_left, witnessD_inner_02, witnessD_inner_12,
        mul_zero, sub_zero]

private lemma witnessD_dictProj_02_on_1 :
    dictProj witnessD {0, 2} (colVec witnessD 1) = (3 / 5 : ℝ) • colVec witnessD 0 := by
  rw [dictProj_def]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [colSubspace_subDict_eq_span]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp, rfl⟩)
  · intro w hw
    rw [colSubspace_subDict_eq_span] at hw
    refine Submodule.span_induction
      (p := fun z _ ↦ ⟪colVec witnessD 1 - (3 / 5 : ℝ) • colVec witnessD 0, z⟫_ℝ = 0)
      ?_ (inner_zero_right _)
      (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun a _ _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero]) hw
    rintro _ ⟨j, hj, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        witnessD_col_norm 0, one_pow, mul_one, real_inner_comm, witnessD_inner_01, sub_self]
    · rw [inner_sub_left, real_inner_smul_left, witnessD_inner_12, witnessD_inner_02,
        mul_zero, sub_zero]

/-- Joint non-vacuity witness on a genuinely non-orthogonal normalized dictionary `D ∈ ℝ^(4×3)`
with nonzero orthogonal noise `e ≠ 0`, simultaneously satisfying all hypotheses of
`esr_recovers_stls_support_of_fullProj`, `esr_recovers_stls_support_unique`,
`gbsr_removes_compl_support`, and `gbsr_aligns_with_esr`. -/
theorem exists_nonorthogonal_alignment_witness :
    ∃ (D : Matrix (Fin 4) (Fin 3) ℝ) (y e : EuclideanSpace ℝ (Fin 4))
      (c : Fin 3 → ℝ) (S₀ : Finset (Fin 3))
      (lam1 lam2 ε ω : ℝ) (j : ℕ → Fin 3) (J : ℕ → Finset (Fin 3)),
      (∀ i : Fin 3, ‖colVec D i‖ = 1) ∧
      ⟪colVec D 0, colVec D 1⟫_ℝ ≠ 0 ∧
      ¬ Orthonormal ℝ (colVec D) ∧
      e ≠ 0 ∧ ‖e‖ ≤ ε ∧
      fullProj D y = D.toEuclideanLin (WithLp.toLp 2 c) ∧
      y = fullProj D y + e ∧
      0 < lam1 ∧ 0 ≤ lam2 ∧ 0 ≤ ε ∧ 0 < ω ∧
      S₀.card = 1 ∧ (1 : ℕ) < Fintype.card (Fin 3) ∧
      (∀ i, i ∈ S₀ ↔ lam1 ≤ |c i|) ∧
      (∀ i, i ∉ S₀ → |c i| ≤ lam2) ∧
      (∀ T : Finset (Fin 3), T.card = Fintype.card (Fin 3) - 1 →
        1 ≤ (T ∩ S₀).card →
          (2 * (Fintype.card (Fin 3) - 1) - (T ∩ S₀).card : ℝ) * lam2 + 2 * ε <
            Real.sqrt ((T ∩ S₀).card : ℝ) *
              Real.sqrt (Matrix.rayleighQuotient (projectedGram D T S₀)
                (fun i : ↥(T ∩ S₀) ↦ c i.1)) * lam1) ∧
      (∀ i : Fin 3, ω < ‖colVec D i - dictProj D (Finset.univ \ {i}) (colVec D i)‖) ∧
      (2 * (Fintype.card (Fin 3) - 1) - 1 : ℝ) * lam2 + 2 * ε ≤ lam1 * ω ∧
      IsGbsrRun D y (Fintype.card (Fin 3) - 1) j J ∧
      esrRetainedSet D y (Nat.sub_le (Fintype.card (Fin 3)) 1) = S₀ ∧
      esrRemovalSet D y (Nat.sub_le (Fintype.card (Fin 3)) 1) = Finset.univ \ S₀ ∧
      J (Fintype.card (Fin 3) - 1 - 1) = S₀ ∧
      Finset.univ \ J (Fintype.card (Fin 3) - 1 - 1) = Finset.univ \ S₀ := by
  let y : EuclideanSpace ℝ (Fin 4) := witnessD.toEuclideanLin (WithLp.toLp 2 witnessC) + witnessE
  have hy : y = witnessD.toEuclideanLin (WithLp.toLp 2 witnessC) + witnessE := rfl
  have hinner01_ne : ⟪colVec witnessD 0, colVec witnessD 1⟫_ℝ ≠ 0 := by
    rw [witnessD_inner_01]
    norm_num
  have hnot_orth : ¬ Orthonormal ℝ (colVec witnessD) := by
    intro h
    exact hinner01_ne (h.inner_eq_zero (by decide))
  have he_ne : witnessE ≠ 0 := by
    intro h0
    have h3 : witnessE 3 = 0 := by rw [h0]; rfl
    simp [witnessE] at h3
  have he_norm : ‖witnessE‖ ≤ (1 / 10 : ℝ) := by
    have hsq : ‖witnessE‖ ^ 2 = (1 / 10 : ℝ) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_four, witnessE, PiLp.toLp_apply]
      norm_num
    nlinarith [norm_nonneg witnessE]
  have he_orth : witnessE ∈ (Matrix.colSubspace witnessD)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro w hw
    rw [Matrix.mem_colSubspace_iff] at hw
    rcases hw with ⟨x, rfl⟩
    simp [PiLp.inner_apply, witnessE, dotProduct,
      Fin.sum_univ_four, Fin.sum_univ_three, witnessD]
  have hfull_e : fullProj witnessD witnessE = 0 := by
    rw [fullProj_def]
    exact starProjection_eq_zero_of_mem_orthogonal he_orth
  have hfull_Dc : fullProj witnessD (WithLp.toLp 2 (witnessD *ᵥ witnessC)) =
      WithLp.toLp 2 (witnessD *ᵥ witnessC) := by
    rw [fullProj_def, Submodule.starProjection_eq_self_iff, Matrix.mem_colSubspace_iff]
    exact ⟨witnessC, rfl⟩
  have hy_proj : fullProj witnessD y = witnessD.toEuclideanLin (WithLp.toLp 2 witnessC) := by
    rw [hy, toEuclideanLin_toLp, map_add, hfull_Dc, hfull_e, add_zero]
  have hy_err : y = fullProj witnessD y + witnessE := by
    rw [hy_proj]
  have hc_ge : ∀ i : Fin 3, i ∈ witnessS₀ ↔ (10 : ℝ) ≤ |witnessC i| := by
    intro i
    fin_cases i <;> simp [witnessS₀, witnessC] <;> norm_num
  have hc_le : ∀ i : Fin 3, i ∉ witnessS₀ → |witnessC i| ≤ (1 / 10 : ℝ) := by
    intro i hi
    fin_cases i <;> simp [witnessS₀, witnessC] at hi ⊢
  have hray : ∀ T : Finset (Fin 3), T.card = Fintype.card (Fin 3) - 1 →
      1 ≤ (T ∩ witnessS₀).card →
        (2 * (Fintype.card (Fin 3) - 1) - (T ∩ witnessS₀).card : ℝ) * (1 / 10 : ℝ) +
            2 * (1 / 10 : ℝ) <
          Real.sqrt ((T ∩ witnessS₀).card : ℝ) *
            Real.sqrt (Matrix.rayleighQuotient (projectedGram witnessD T witnessS₀)
              (fun i : ↥(T ∩ witnessS₀) ↦ witnessC i.1)) * (10 : ℝ) := by
    intro T hTc hTint
    have hT_cases : T = {0, 1} ∨ T = {0, 2} := by
      revert T
      decide
    rcases hT_cases with rfl | rfl
    · have hcard_inter : ({0, 1} ∩ witnessS₀ : Finset (Fin 3)).card = 1 := by decide
      have hcompl : (Finset.univ \ ({0, 1} : Finset (Fin 3))) = {2} := by decide
      let x : ↥(({0, 1} : Finset (Fin 3)) ∩ witnessS₀) → ℝ := fun i ↦ witnessC i.1
      have hx_norm : ‖WithLp.toLp 2 x‖ = 10 := by
        have hsq : ‖WithLp.toLp 2 x‖ ^ 2 = 100 := by
          rw [PiLp.norm_sq_eq_of_L2]
          simp only [Real.norm_eq_abs, sq_abs]
          have huniv : (Finset.univ : Finset ↥(({0, 1} : Finset (Fin 3)) ∩ witnessS₀)) =
              {⟨0, by decide⟩} := by decide
          rw [huniv, Finset.sum_singleton]
          simp [x, witnessC]
          norm_num
        nlinarith [norm_nonneg (WithLp.toLp 2 x)]
      have hx_ne : x ≠ 0 := by
        intro h0
        have hval : x ⟨0, by decide⟩ = 0 := congr_fun h0 ⟨0, by decide⟩
        simp [x, witnessC] at hval
      have hAx : WithLp.toLp 2 (subDict witnessD ({0, 1} ∩ witnessS₀) *ᵥ x) =
          (10 : ℝ) • colVec witnessD 0 := by
        rw [toLp_subDict_mulVec_eq_sum]
        have huniv : (Finset.univ : Finset ↥(({0, 1} : Finset (Fin 3)) ∩ witnessS₀)) =
            {⟨0, by decide⟩} := by decide
        rw [huniv, Finset.sum_singleton]
        simp [x, witnessC]
      have hproj0 : dictProj witnessD (Finset.univ \ ({0, 1} : Finset (Fin 3)))
          ((10 : ℝ) • colVec witnessD 0) = 0 := by
        rw [hcompl, map_smul]
        have hz : dictProj witnessD {2} (colVec witnessD 0) = 0 :=
          witnessD_dictProj_eq_zero_of_orth fun j hj ↦ by
            rw [Finset.mem_singleton.mp hj, real_inner_comm]
            exact witnessD_inner_02
        rw [hz, smul_zero]
      have hR : Matrix.rayleighQuotient (projectedGram witnessD {0, 1} witnessS₀) x = 1 := by
        have hnorm := norm_orth_subDict_eq_sqrt_rayleigh witnessD {0, 1} witnessS₀ hx_ne
        rw [hAx, hproj0, sub_zero, norm_smul, Real.norm_eq_abs, witnessD_col_norm 0, mul_one,
          hx_norm] at hnorm
        norm_num at hnorm
        exact hnorm
      rw [hcard_inter, Nat.cast_one, Fintype.card_fin]
      have hRx : Matrix.rayleighQuotient (projectedGram witnessD {0, 1} witnessS₀)
          (fun i : ↥(({0, 1} : Finset (Fin 3)) ∩ witnessS₀) ↦ witnessC i.1) = 1 := hR
      rw [hRx]
      norm_num
    · have hcard_inter : ({0, 2} ∩ witnessS₀ : Finset (Fin 3)).card = 1 := by decide
      have hcompl : (Finset.univ \ ({0, 2} : Finset (Fin 3))) = {1} := by decide
      let x : ↥(({0, 2} : Finset (Fin 3)) ∩ witnessS₀) → ℝ := fun i ↦ witnessC i.1
      have hx_norm : ‖WithLp.toLp 2 x‖ = 10 := by
        have hsq : ‖WithLp.toLp 2 x‖ ^ 2 = 100 := by
          rw [PiLp.norm_sq_eq_of_L2]
          simp only [Real.norm_eq_abs, sq_abs]
          have huniv : (Finset.univ : Finset ↥(({0, 2} : Finset (Fin 3)) ∩ witnessS₀)) =
              {⟨0, by decide⟩} := by decide
          rw [huniv, Finset.sum_singleton]
          simp [x, witnessC]
          norm_num
        nlinarith [norm_nonneg (WithLp.toLp 2 x)]
      have hx_ne : x ≠ 0 := by
        intro h0
        have hval : x ⟨0, by decide⟩ = 0 := congr_fun h0 ⟨0, by decide⟩
        simp [x, witnessC] at hval
      have hAx : WithLp.toLp 2 (subDict witnessD ({0, 2} ∩ witnessS₀) *ᵥ x) =
          (10 : ℝ) • colVec witnessD 0 := by
        rw [toLp_subDict_mulVec_eq_sum]
        have huniv : (Finset.univ : Finset ↥(({0, 2} : Finset (Fin 3)) ∩ witnessS₀)) =
            {⟨0, by decide⟩} := by decide
        rw [huniv, Finset.sum_singleton]
        simp [x, witnessC]
      have hdiff_norm : ‖colVec witnessD 0 - dictProj witnessD {1} (colVec witnessD 0)‖ =
          4 / 5 := by
        rw [witnessD_dictProj_1_on_0]
        have hsq : ‖colVec witnessD 0 - (3 / 5 : ℝ) • colVec witnessD 1‖ ^ 2 =
            (4 / 5 : ℝ) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            colVec_apply, Fin.sum_univ_four, witnessD, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]
          norm_num
        nlinarith [norm_nonneg (colVec witnessD 0 - (3 / 5 : ℝ) • colVec witnessD 1)]
      have hR : Matrix.rayleighQuotient (projectedGram witnessD {0, 2} witnessS₀) x = 16 / 25 := by
        have hnorm := norm_orth_subDict_eq_sqrt_rayleigh witnessD {0, 2} witnessS₀ hx_ne
        rw [hAx, hcompl, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, hdiff_norm,
          hx_norm] at hnorm
        have hsqrt : Real.sqrt (Matrix.rayleighQuotient (projectedGram witnessD {0, 2} witnessS₀)
            x) = 4 / 5 := by
          linarith [show |(10 : ℝ)| = 10 by norm_num]
        have hsq := congrArg (· ^ 2) hsqrt
        rw [Real.sq_sqrt (rayleighQuotient_projectedGram_nonneg _ _ _ _)] at hsq
        linarith
      rw [hcard_inter, Nat.cast_one, Fintype.card_fin]
      have hRx : Matrix.rayleighQuotient (projectedGram witnessD {0, 2} witnessS₀)
          (fun i : ↥(({0, 2} : Finset (Fin 3)) ∩ witnessS₀) ↦ witnessC i.1) = 16 / 25 := hR
      rw [hRx, show (16 / 25 : ℝ) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
  have hcoh : ∀ i : Fin 3,
      (1 / 2 : ℝ) <
        ‖colVec witnessD i - dictProj witnessD (Finset.univ \ {i}) (colVec witnessD i)‖ := by
    intro i
    fin_cases i
    · dsimp
      have hcompl : (Finset.univ \ ({0} : Finset (Fin 3))) = {1, 2} := by decide
      rw [hcompl, witnessD_dictProj_12_on_0]
      have hsq : ‖colVec witnessD 0 - (3 / 5 : ℝ) • colVec witnessD 1‖ ^ 2 =
          (4 / 5 : ℝ) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          colVec_apply, Fin.sum_univ_four, witnessD, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        norm_num
      have hval : ‖colVec witnessD 0 - (3 / 5 : ℝ) • colVec witnessD 1‖ = 4 / 5 := by
        nlinarith [norm_nonneg (colVec witnessD 0 - (3 / 5 : ℝ) • colVec witnessD 1)]
      linarith
    · dsimp
      have hcompl : (Finset.univ \ ({1} : Finset (Fin 3))) = {0, 2} := by decide
      rw [hcompl, witnessD_dictProj_02_on_1]
      have hsq : ‖colVec witnessD 1 - (3 / 5 : ℝ) • colVec witnessD 0‖ ^ 2 =
          (4 / 5 : ℝ) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          colVec_apply, Fin.sum_univ_four, witnessD, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        norm_num
      have hval : ‖colVec witnessD 1 - (3 / 5 : ℝ) • colVec witnessD 0‖ = 4 / 5 := by
        nlinarith [norm_nonneg (colVec witnessD 1 - (3 / 5 : ℝ) • colVec witnessD 0)]
      linarith
    · dsimp
      have hcompl : (Finset.univ \ ({2} : Finset (Fin 3))) = {0, 1} := by decide
      have hz : dictProj witnessD {0, 1} (colVec witnessD 2) = 0 :=
        witnessD_dictProj_eq_zero_of_orth fun j hj ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · exact witnessD_inner_02
          · exact witnessD_inner_12
      rw [hcompl, hz, sub_zero, witnessD_col_norm 2]
      norm_num
  have hgap : (2 * (Fintype.card (Fin 3) - 1) - 1 : ℝ) * (1 / 10 : ℝ) + 2 * (1 / 10 : ℝ) ≤
      (10 : ℝ) * (1 / 2 : ℝ) := by
    simp only [Fintype.card_fin]
    norm_num
  have hgap' : (2 * (Fintype.card (Fin 3) - (1 : ℕ)) - 1 : ℝ) * (1 / 10 : ℝ) + 2 * (1 / 10 : ℝ) ≤
      (10 : ℝ) * (1 / 2 : ℝ) := by
    simpa only [Nat.cast_one] using hgap
  obtain ⟨j, J, hrun⟩ := exists_isGbsrRun witnessD y (K := Fintype.card (Fin 3) - 1)
    (by decide) (by decide)
  obtain ⟨_, hrem, hret⟩ := esr_recovers_stls_support_of_fullProj witnessD_col_norm hy_proj hy_err
    he_norm (by norm_num) (by norm_num) (by norm_num)
    (S₀ := witnessS₀) (k := 1) (by decide) (by decide) hc_ge hc_le
    fun T hTc hTint ↦ by simpa only [Nat.cast_one] using hray T hTc hTint
  obtain ⟨hJ, hJ_compl⟩ := gbsr_aligns_with_esr witnessD_col_norm hy he_norm
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (S₀ := witnessS₀) (k := 1) (by decide) (by decide) hc_ge hc_le
    (fun T hTc hTint ↦ by simpa only [Nat.cast_one] using hray T hTc hTint)
    hcoh hgap' hrun
  refine ⟨witnessD, y, witnessE, witnessC, witnessS₀, 10, 1 / 10, 1 / 10, 1 / 2, j, J,
    witnessD_col_norm, hinner01_ne, hnot_orth, he_ne, he_norm, hy_proj, hy_err,
    by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide,
    hc_ge, hc_le, hray, hcoh, hgap, hrun, hret, hrem, ?_, ?_⟩
  · exact hJ.trans hret
  · exact hJ_compl.trans hrem

end OrthonormalAndWitness

end Papers.arxiv_2512_14404

