module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Askin Altinoklu, Leila Musavian,
"Lorentzian-Constrained Holographic Beamforming Optimization in Multi-user Networks with
Dynamic Metasurface Antennas", arXiv:2505.08356 (v2), https://arxiv.org/abs/2505.08356
(DOI: 10.1109/TWC.2026.3651852; IEEE Trans. Wireless Communication., vol. 25,
pp. 10225-10240, 2026). Original paper copyright (c) 2025 Askin Altinoklu, Leila Musavian,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.LowRankTangent
public import Papers.arxiv_2505_08356.SdrOptimization

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Dominant Eigenpair Best Rank-1 Matrix Approximation

This module formalizes the dominant eigenvalue–eigenvector best rank-1 approximation (`[5447068]`)
used throughout Section III and Algorithm 1 (Steps 3, 6, and 10) of Altinoklu and Musavian
(2025) (`arXiv:2505.08356v2`) to extract beamforming vectors from Hermitian positive semidefinite
SDR matrices:

1. `Papers.arxiv_2505_08356.dominantEigenIndex`, `dominantEigenVal`, `dominantEigenUnitVec`,
   `dominantEigenVec`, and `dominantRankOneApprox`: dominant eigenpair extraction
   $\sqrt{\lambda_{\max}}\,\mathbf{u}_{\max}$ and rank-1 outer product $\mathbf{v}\mathbf{v}^H$.
2. `Papers.arxiv_2505_08356.dominantRankOneApprox_eq_self_of_rank_le_one`: exact recovery when
   $\mathrm{rank}(\mathbf{W}) \le 1$.
3. `Papers.arxiv_2505_08356.matrixFrobNorm_dominantRankOneApprox_sub_sq`,
   `matrixFrobNorm_dominantRankOneApprox_sub_le`, and
   `matrixFrobNorm_dominantRankOneApprox_sub_eq_bestRankApprox`: exact Frobenius residual in terms
   of non-dominant eigenvalues, direct Eckart–Young Frobenius optimality over all rank-`≤ 1`
   matrices, and exact identification with `Matrix.bestRankApprox 1 W`.

## Source correspondence

* Section III-A (`main.tex:237`), Section III-B (`main.tex:293`), Algorithm 1 Steps 3, 6, 10,
  and `[5447068]`:
  `Papers.arxiv_2505_08356.dominantEigenVec`,
  `Papers.arxiv_2505_08356.dominantRankOneApprox`,
  `Papers.arxiv_2505_08356.dominantRankOneApprox_eq_self_of_rank_le_one`,
  `Papers.arxiv_2505_08356.matrixFrobNorm_dominantRankOneApprox_sub_le`,
  `Papers.arxiv_2505_08356.matrixFrobNorm_dominantRankOneApprox_sub_eq_bestRankApprox`.
-/

public section

open scoped BigOperators Matrix ComplexOrder

namespace Papers.arxiv_2505_08356

/-! ### Unitary Invariance, Rank-1 Factorization, and Algebraic Frobenius Helpers -/

private lemma matrixFrobNorm_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    Matrix.matrixFrobNorm ((U : Matrix n n ℂ)ᴴ * A * (U : Matrix n n ℂ)) =
      Matrix.matrixFrobNorm A := by
  have hU_mul : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  refine (sq_eq_sq₀ (Matrix.matrixFrobNorm_nonneg _) (Matrix.matrixFrobNorm_nonneg _)).mp ?_
  rw [Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
    Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul]
  congr 1
  calc
    Matrix.trace (((U : Matrix n n ℂ)ᴴ * A * (U : Matrix n n ℂ))ᴴ *
        ((U : Matrix n n ℂ)ᴴ * A * (U : Matrix n n ℂ)))
        = Matrix.trace ((U : Matrix n n ℂ)ᴴ * Aᴴ *
            ((U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ) * A * (U : Matrix n n ℂ)) := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
    _ = Matrix.trace ((U : Matrix n n ℂ)ᴴ * (Aᴴ * A) * (U : Matrix n n ℂ)) := by
          rw [hU_mul, Matrix.mul_one, Matrix.mul_assoc ((U : Matrix n n ℂ)ᴴ) Aᴴ A]
    _ = Matrix.trace ((U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ * (Aᴴ * A)) := by
          rw [Matrix.trace_mul_cycle]
    _ = Matrix.trace (Aᴴ * A) := by rw [hU_mul, Matrix.one_mul]

private lemma exists_vecMulVec_of_rank_le_one {n : Type*} [Fintype n]
    {M : Matrix n n ℂ} (hrank : M.rank ≤ 1) :
    ∃ u v : n → ℂ, (u = 0 ∨ vecNormSq u = 1) ∧ M = Matrix.vecMulVec u v := by
  classical
  by_cases hM : M = 0
  · refine ⟨0, 0, Or.inl rfl, ?_⟩
    ext i j
    simp [hM, Matrix.vecMulVec_apply]
  · have hcol : ∃ j₀ : n, (fun i ↦ M i j₀) ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hM (Matrix.ext fun i j ↦ congrFun (hnone j) i)
    obtain ⟨j₀, hj₀⟩ := hcol
    let u₀ : n → ℂ := M *ᵥ Pi.single j₀ 1
    have hu₀_eq : u₀ = fun i ↦ M i j₀ := by
      ext i
      simp [u₀]
    have hu₀_ne : u₀ ≠ 0 := by rwa [hu₀_eq]
    have hnu₀_pos : 0 < vecNormSq u₀ := by
      refine lt_of_le_of_ne (vecNormSq_nonneg u₀) fun h0 ↦ hu₀_ne ?_
      ext i
      have hle : Complex.normSq (u₀ i) ≤ vecNormSq u₀ := by
        rw [vecNormSq_def]
        exact Finset.single_le_sum (fun p _ ↦ Complex.normSq_nonneg (u₀ p)) (Finset.mem_univ i)
      exact Complex.normSq_eq_zero.mp (le_antisymm (hle.trans_eq h0.symm) (Complex.normSq_nonneg _))
    let invNorm : ℝ := (Real.sqrt (vecNormSq u₀))⁻¹
    let u : n → ℂ := fun i ↦ (invNorm : ℂ) * u₀ i
    have hu_norm : vecNormSq u = 1 := by
      rw [vecNormSq_def]
      have hsum : (∑ i : n, Complex.normSq ((invNorm : ℂ) * u₀ i)) =
          invNorm ^ 2 * vecNormSq u₀ := by
        simp_rw [Complex.normSq_mul, Complex.normSq_ofReal, ← sq, ← Finset.mul_sum, vecNormSq_def]
      rw [hsum]
      have hsq : invNorm ^ 2 = (vecNormSq u₀)⁻¹ := by
        dsimp [invNorm]
        rw [inv_pow, Real.sq_sqrt hnu₀_pos.le]
      rw [hsq, inv_mul_cancel₀ hnu₀_pos.ne']
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      have : vecNormSq u = 0 := by simp [vecNormSq_def, h0]
      linarith
    have hu_rng : u ∈ LinearMap.range M.mulVecLin := by
      refine ⟨(invNorm : ℂ) • Pi.single j₀ 1, ?_⟩
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, u, u₀]
    have hspan_le : Submodule.span ℂ {u} ≤ LinearMap.range M.mulVecLin :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_rng)
    have hfin_span : Module.finrank ℂ (Submodule.span ℂ {u}) = 1 := finrank_span_singleton hu_ne
    have hfin_rng : Module.finrank ℂ (LinearMap.range M.mulVecLin) ≤ 1 := by
      simpa [Matrix.rank] using hrank
    have hfin_eq : Module.finrank ℂ (Submodule.span ℂ {u}) =
        Module.finrank ℂ (LinearMap.range M.mulVecLin) :=
      le_antisymm (Submodule.finrank_mono hspan_le) (hfin_rng.trans_eq hfin_span.symm)
    have hspan_eq : Submodule.span ℂ {u} = LinearMap.range M.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hspan_le hfin_eq
    let v : n → ℂ := fun j ↦ channelInner u (M *ᵥ Pi.single j 1)
    refine ⟨u, v, Or.inr hu_norm, ?_⟩
    ext i j
    have hmem : M *ᵥ Pi.single j 1 ∈ Submodule.span ℂ {u} := by
      rw [hspan_eq]
      exact ⟨Pi.single j 1, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hinner_uu : channelInner u u = 1 := by
      rw [channelInner_def]
      have hre : (∑ p : n, star (u p) * u p) = ((vecNormSq u : ℝ) : ℂ) := by
        rw [vecNormSq_def, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      rw [hre, hu_norm, Complex.ofReal_one]
    have hvj : v j = c := by
      dsimp [v]
      rw [← hc, channelInner_def]
      have hscale : (∑ p : n, star (u p) * (c • u) p) = c * channelInner u u := by
        rw [channelInner_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ by simp [smul_eq_mul]; ring
      rw [hscale, hinner_uu, mul_one]
    have hMij : M i j = (M *ᵥ Pi.single j 1) i := by simp
    rw [hMij, ← hc, Pi.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, hvj, mul_comm]

private lemma frob_sub_diagonal_sq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (d : n → ℝ) :
    Matrix.matrixFrobNorm (A - Matrix.diagonal (fun k ↦ (d k : ℂ))) ^ 2 =
      ∑ i : n, ∑ j : n,
        (Complex.normSq (A i j) -
          2 * (if i = j then d i * (A i i).re else 0) +
          (if i = j then d i ^ 2 else 0)) := by
  rw [Matrix.matrixFrobNorm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Matrix.sub_apply, Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero,
      Complex.normSq_apply]
    ring
  · simp

private lemma sum_frob_vecMulVec_sub_diagonal_ge {n : Type*} [Fintype n] [DecidableEq n]
    (u v : n → ℂ) (hu : vecNormSq u = 1) (d : n → ℝ) (k₀ : n)
    (hd_nonneg : ∀ k, 0 ≤ d k) (hd_max : ∀ k, d k ≤ d k₀) :
    (∑ k : n, d k ^ 2) - d k₀ ^ 2 ≤
      Matrix.matrixFrobNorm (Matrix.vecMulVec u v - Matrix.diagonal (fun k ↦ (d k : ℂ))) ^ 2 := by
  rw [frob_sub_diagonal_sq]
  have hterm :
      (∑ i : n, ∑ j : n,
          (Complex.normSq (Matrix.vecMulVec u v i j) -
            2 * (if i = j then d i * (Matrix.vecMulVec u v i i).re else 0) +
            (if i = j then d i ^ 2 else 0))) =
        (∑ i : n, Complex.normSq (v i - (d i : ℂ) * star (u i))) +
          ((∑ i : n, d i ^ 2) - ∑ i : n, d i ^ 2 * Complex.normSq (u i)) := by
    have h1 : (∑ i : n, ∑ j : n, Complex.normSq (Matrix.vecMulVec u v i j)) =
        ∑ i : n, Complex.normSq (v i) := by
      have hprod : (∑ i : n, ∑ j : n, Complex.normSq (u i * v j)) =
          (∑ i : n, Complex.normSq (u i)) * (∑ j : n, Complex.normSq (v j)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ Complex.normSq_mul (u i) (v j)
      calc
        (∑ i : n, ∑ j : n, Complex.normSq (Matrix.vecMulVec u v i j))
            = ∑ i : n, ∑ j : n, Complex.normSq (u i * v j) := rfl
        _ = (∑ i : n, Complex.normSq (u i)) * (∑ j : n, Complex.normSq (v j)) := hprod
        _ = 1 * (∑ j : n, Complex.normSq (v j)) := by rw [← vecNormSq_def, hu]
        _ = ∑ i : n, Complex.normSq (v i) := one_mul _
    have h2 : (∑ i : n, ∑ j : n,
          (2 * (if i = j then d i * (Matrix.vecMulVec u v i i).re else 0))) =
        ∑ i : n, 2 * (d i * (u i * v i).re) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [Matrix.vecMulVec_apply]
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have h3 : (∑ i : n, ∑ j : n, (if i = j then d i ^ 2 else 0)) = ∑ i : n, d i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3]
    have hcs : ∀ i : n, Complex.normSq (v i - (d i : ℂ) * star (u i)) =
        Complex.normSq (v i) - 2 * (d i * (u i * v i).re) +
          d i ^ 2 * Complex.normSq (u i) := fun i ↦ by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sub_im,
        Complex.mul_im, zero_mul, sub_zero, add_zero]
      ring
    simp_rw [hcs, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hterm]
  have hsq_nonneg : 0 ≤ ∑ i : n, Complex.normSq (v i - (d i : ℂ) * star (u i)) :=
    Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _
  have hle_max : ∑ i : n, d i ^ 2 * Complex.normSq (u i) ≤ d k₀ ^ 2 := by
    calc
      ∑ i : n, d i ^ 2 * Complex.normSq (u i)
          ≤ ∑ i : n, d k₀ ^ 2 * Complex.normSq (u i) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (hd_nonneg i) (hd_max i) 2) (Complex.normSq_nonneg _)
      _ = d k₀ ^ 2 * vecNormSq u := by rw [← Finset.mul_sum, vecNormSq_def]
      _ = d k₀ ^ 2 := by rw [hu, mul_one]
  linarith

/-! ### Dominant Eigenvalue–Eigenvector Pair Best Rank-1 Approximation (`[5447068]`) -/

/-- Index of a dominant (maximal) eigenvalue of a Hermitian PSD matrix `W`. -/
noncomputable def dominantEigenIndex {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.PosSemidef) : n :=
  (Finset.exists_max_image Finset.univ hW.1.eigenvalues Finset.univ_nonempty).choose

/-- Every eigenvalue of `W` is bounded above by the eigenvalue at `dominantEigenIndex hW`. -/
theorem eigenvalues_le_dominantEigenIndex {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.PosSemidef) (k : n) :
    hW.1.eigenvalues k ≤ hW.1.eigenvalues (dominantEigenIndex hW) :=
  (Finset.exists_max_image Finset.univ hW.1.eigenvalues Finset.univ_nonempty).choose_spec.2 k
    (Finset.mem_univ k)

/-- Dominant (maximum) eigenvalue $\lambda_{\max}(\mathbf{W})$ of a Hermitian PSD matrix `W`. -/
noncomputable def dominantEigenVal {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.PosSemidef) : ℝ :=
  hW.1.eigenvalues (dominantEigenIndex hW)

/-- Unfolding lemma for `dominantEigenVal`. -/
theorem dominantEigenVal_def {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.PosSemidef) :
    dominantEigenVal hW = hW.1.eigenvalues (dominantEigenIndex hW) := by rfl

/-- `dominantEigenVal hW` is nonnegative. -/
theorem dominantEigenVal_nonneg {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.PosSemidef) : 0 ≤ dominantEigenVal hW :=
  hW.eigenvalues_nonneg (dominantEigenIndex hW)

/-- Every eigenvalue of `W` is at most `dominantEigenVal hW`. -/
theorem eigenvalues_le_dominantEigenVal {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.PosSemidef) (k : n) :
    hW.1.eigenvalues k ≤ dominantEigenVal hW :=
  eigenvalues_le_dominantEigenIndex hW k

/-- Unit eigenvector $\mathbf{u}_{\max}$ associated with `dominantEigenIndex hW`. -/
noncomputable def dominantEigenUnitVec {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.PosSemidef) : n → ℂ :=
  fun i ↦ (hW.1.eigenvectorUnitary : Matrix n n ℂ) i (dominantEigenIndex hW)

/-- Unfolding lemma for `dominantEigenUnitVec`. -/
theorem dominantEigenUnitVec_def {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.PosSemidef) (i : n) :
    dominantEigenUnitVec hW i =
      (hW.1.eigenvectorUnitary : Matrix n n ℂ) i (dominantEigenIndex hW) := by rfl

/-- `dominantEigenUnitVec hW` has unit squared Euclidean norm `1`. -/
theorem vecNormSq_dominantEigenUnitVec {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.PosSemidef) : vecNormSq (dominantEigenUnitVec hW) = 1 := by
  have hunit : (hW.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
      (hW.1.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hW.1.eigenvectorUnitary.2
  have hdiag := congrFun (congrFun hunit (dominantEigenIndex hW)) (dominantEigenIndex hW)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
  have hre := congrArg Complex.re hdiag
  rw [Complex.re_sum, Complex.one_re] at hre
  rw [← hre, vecNormSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [dominantEigenUnitVec_def, Complex.normSq_apply, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Scaled dominant eigenvector $\sqrt{\lambda_{\max}}\,\mathbf{u}_{\max}$ extracting a rank-1
beamforming vector from a Hermitian PSD matrix `W` (`[5447068]`, Alg. 1 Steps 3, 6, 10). -/
noncomputable def dominantEigenVec {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.PosSemidef) : n → ℂ := by
  classical
  exact if h : Nonempty n then
    let _ : Nonempty n := h
    fun i ↦ ((Real.sqrt (dominantEigenVal hW) : ℝ) : ℂ) * dominantEigenUnitVec hW i
  else 0

/-- Unfolding lemma for `dominantEigenVec` on nonempty index types. -/
theorem dominantEigenVec_of_nonempty {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.PosSemidef) (i : n) :
    dominantEigenVec hW i =
      ((Real.sqrt (dominantEigenVal hW) : ℝ) : ℂ) * dominantEigenUnitVec hW i := by
  classical
  unfold dominantEigenVec
  split_ifs
  rfl

/-- Squared Euclidean norm of `dominantEigenVec hW` equals the dominant eigenvalue
`dominantEigenVal hW`. -/
theorem vecNormSq_dominantEigenVec {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.PosSemidef) :
    vecNormSq (dominantEigenVec hW) = dominantEigenVal hW := by
  rw [vecNormSq_def]
  have hsum : (∑ i : n, Complex.normSq (dominantEigenVec hW i)) =
      dominantEigenVal hW * vecNormSq (dominantEigenUnitVec hW) := by
    simp_rw [dominantEigenVec_of_nonempty hW, Complex.normSq_mul, Complex.normSq_ofReal,
      ← sq, Real.sq_sqrt (dominantEigenVal_nonneg hW), ← Finset.mul_sum, vecNormSq_def]
  rw [hsum, vecNormSq_dominantEigenUnitVec, mul_one]

/-- Rank-1 matrix approximation $\mathbf{v}\mathbf{v}^H$ formed by the dominant
eigenvalue–eigenvector pair of `W`. -/
noncomputable def dominantRankOneApprox {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.PosSemidef) : Matrix n n ℂ :=
  vecOuter (dominantEigenVec hW)

/-- Unfolding lemma for `dominantRankOneApprox`. -/
theorem dominantRankOneApprox_def {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.PosSemidef) :
    dominantRankOneApprox hW = vecOuter (dominantEigenVec hW) := by rfl

/-- `dominantRankOneApprox hW` is positive semidefinite. -/
theorem posSemidef_dominantRankOneApprox {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.PosSemidef) : (dominantRankOneApprox hW).PosSemidef :=
  posSemidef_vecOuter (dominantEigenVec hW)

/-- `dominantRankOneApprox hW` has rank at most `1`. -/
theorem rank_dominantRankOneApprox_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.PosSemidef) : (dominantRankOneApprox hW).rank ≤ 1 := by
  by_cases hv : dominantEigenVec hW = 0
  · simp [dominantRankOneApprox_def, hv]
  · exact (rank_vecOuter_eq_one hv).le

/-- The dominant eigenvector vanishes if and only if `W = 0`. -/
theorem dominantEigenVec_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.PosSemidef) : dominantEigenVec hW = 0 ↔ W = 0 := by
  by_cases hne : Nonempty n
  · constructor
    · intro hv0
      have hlam0 : dominantEigenVal hW = 0 := by
        have hv_norm : vecNormSq (dominantEigenVec hW) = 0 := by simp [vecNormSq_def, hv0]
        linarith [vecNormSq_dominantEigenVec hW]
      refine hW.1.eigenvalues_eq_zero_iff.mp (funext fun k ↦ ?_)
      exact le_antisymm ((eigenvalues_le_dominantEigenVal hW k).trans_eq hlam0)
        (hW.eigenvalues_nonneg k)
    · intro hW0
      have heig0 : hW.1.eigenvalues = 0 := hW.1.eigenvalues_eq_zero_iff.mpr hW0
      ext i
      rw [dominantEigenVec_of_nonempty hW, dominantEigenVal_def, heig0]
      simp
  · have : IsEmpty n := not_nonempty_iff.mp hne
    have hv0 : dominantEigenVec hW = 0 := Subsingleton.elim _ _
    have hW0 : W = 0 := Matrix.ext fun i _ ↦ isEmptyElim i
    simp [hv0, hW0]

/-- Whenever `W ≠ 0`, `dominantRankOneApprox hW` has exact rank `1`. -/
theorem rank_dominantRankOneApprox_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.PosSemidef) (hWne : W ≠ 0) :
    (dominantRankOneApprox hW).rank = 1 :=
  rank_vecOuter_eq_one (mt (dominantEigenVec_eq_zero_iff hW).mp hWne)

/-- **Exact rank-1 extraction**: whenever a Hermitian PSD matrix `W` already satisfies
`W.rank ≤ 1`, its dominant eigenvalue–eigenvector outer product reproduces `W` identically. -/
theorem dominantRankOneApprox_eq_self_of_rank_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.PosSemidef) (hrank : W.rank ≤ 1) :
    dominantRankOneApprox hW = W := by
  by_cases hW0 : W = 0
  · subst hW0
    rw [dominantRankOneApprox_def, (dominantEigenVec_eq_zero_iff hW).mpr rfl]
    simp
  · have hne : Nonempty n := by
      by_contra hempty
      have : IsEmpty n := not_nonempty_iff.mp hempty
      exact hW0 (Matrix.ext fun i _ ↦ isEmptyElim i)
    have hsub : Subsingleton {i : n // hW.1.eigenvalues i ≠ 0} :=
      Fintype.card_le_one_iff_subsingleton.mp (by rwa [← hW.1.rank_eq_card_non_zero_eigs])
    have heig_ne : hW.1.eigenvalues ≠ 0 := mt hW.1.eigenvalues_eq_zero_iff.mp hW0
    have hdom_ne : hW.1.eigenvalues (dominantEigenIndex hW) ≠ 0 := by
      intro h0
      apply heig_ne; ext k
      exact le_antisymm ((eigenvalues_le_dominantEigenIndex hW k).trans_eq h0)
        (hW.eigenvalues_nonneg k)
    have huniq : ∀ k : n, k ≠ dominantEigenIndex hW → hW.1.eigenvalues k = 0 := fun k hkne ↦ by
      by_contra hk
      exact hkne (congrArg Subtype.val
        (@Subsingleton.elim _ hsub ⟨k, hk⟩ ⟨dominantEigenIndex hW, hdom_ne⟩))
    have hsq : ((Real.sqrt (dominantEigenVal hW) : ℝ) : ℂ) *
        ((Real.sqrt (dominantEigenVal hW) : ℝ) : ℂ) = (dominantEigenVal hW : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (dominantEigenVal_nonneg hW)]
    ext i j
    rw [dominantRankOneApprox_def, vecOuter_apply, dominantEigenVec_of_nonempty hW,
      dominantEigenVec_of_nonempty hW, hW.1.apply_eq_sum_eigenvalues i j,
      Finset.sum_eq_single (dominantEigenIndex hW)]
    · simp only [star_mul', Complex.star_def, Complex.conj_ofReal, dominantEigenUnitVec_def]
      rw [← dominantEigenVal_def hW]
      have hmul : ∀ u v : ℂ,
          ((Real.sqrt (dominantEigenVal hW) : ℝ) : ℂ) * u *
              (((Real.sqrt (dominantEigenVal hW) : ℝ) : ℂ) * v) =
            (dominantEigenVal hW : ℂ) * u * v := fun u v ↦ by
        calc
          ((Real.sqrt (dominantEigenVal hW) : ℝ) : ℂ) * u *
              (((Real.sqrt (dominantEigenVal hW) : ℝ) : ℂ) * v)
              = (((Real.sqrt (dominantEigenVal hW) : ℝ) : ℂ) *
                  ((Real.sqrt (dominantEigenVal hW) : ℝ) : ℂ)) * u * v := by ring
          _ = (dominantEigenVal hW : ℂ) * u * v := congrArg (fun c ↦ c * u * v) hsq
      exact hmul _ _
    · intro k _ hkne; simp [huniq k hkne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ (dominantEigenIndex hW)))

private lemma unitary_conj_W_eq_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.PosSemidef) :
    (hW.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ * W * (hW.1.eigenvectorUnitary : Matrix n n ℂ) =
      Matrix.diagonal (fun k ↦ (hW.1.eigenvalues k : ℂ)) := by
  have h := hW.1.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply] at h
  simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using h

private lemma unitary_conj_dominantRankOneApprox_eq_diagonal {n : Type*} [Fintype n] [Nonempty n]
    [DecidableEq n] {W : Matrix n n ℂ} (hW : W.PosSemidef) :
    (hW.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ * dominantRankOneApprox hW *
        (hW.1.eigenvectorUnitary : Matrix n n ℂ) =
      Matrix.diagonal (fun k ↦ if k = dominantEigenIndex hW then
        (hW.1.eigenvalues (dominantEigenIndex hW) : ℂ) else 0) := by
  have hmul : (hW.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
      (hW.1.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hW.1.eigenvectorUnitary.2
  have hsq : ((Real.sqrt (dominantEigenVal hW) : ℝ) : ℂ) *
      ((Real.sqrt (dominantEigenVal hW) : ℝ) : ℂ) = (dominantEigenVal hW : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (dominantEigenVal_nonneg hW)]
  let D : Matrix n n ℂ := Matrix.diagonal fun k ↦ if k = dominantEigenIndex hW then
    (hW.1.eigenvalues (dominantEigenIndex hW) : ℂ) else 0
  have hfact : dominantRankOneApprox hW =
      (hW.1.eigenvectorUnitary : Matrix n n ℂ) * D *
        (hW.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
    ext i j
    rw [dominantRankOneApprox_def, vecOuter_apply, dominantEigenVec_of_nonempty hW,
      dominantEigenVec_of_nonempty hW]
    simp only [D, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      star_mul', Complex.star_def, Complex.conj_ofReal, dominantEigenUnitVec_def]
    rw [← dominantEigenVal_def hW]
    have hmul_c : ∀ u v : ℂ,
        ((Real.sqrt (dominantEigenVal hW) : ℝ) : ℂ) * u *
            (((Real.sqrt (dominantEigenVal hW) : ℝ) : ℂ) * v) =
          u * (dominantEigenVal hW : ℂ) * v := fun u v ↦ by
      calc
        ((Real.sqrt (dominantEigenVal hW) : ℝ) : ℂ) * u *
            (((Real.sqrt (dominantEigenVal hW) : ℝ) : ℂ) * v)
            = (((Real.sqrt (dominantEigenVal hW) : ℝ) : ℂ) *
                ((Real.sqrt (dominantEigenVal hW) : ℝ) : ℂ)) * u * v := by ring
        _ = (dominantEigenVal hW : ℂ) * u * v := congrArg (fun c ↦ c * u * v) hsq
        _ = u * (dominantEigenVal hW : ℂ) * v := by ring
    exact hmul_c _ _
  calc
    (hW.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ * dominantRankOneApprox hW *
        (hW.1.eigenvectorUnitary : Matrix n n ℂ)
        = (hW.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
            ((hW.1.eigenvectorUnitary : Matrix n n ℂ) * D *
              (hW.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ) *
            (hW.1.eigenvectorUnitary : Matrix n n ℂ) := by rw [hfact]
    _ = ((hW.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
            (hW.1.eigenvectorUnitary : Matrix n n ℂ)) * D *
          ((hW.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
            (hW.1.eigenvectorUnitary : Matrix n n ℂ)) := by
          simp only [Matrix.mul_assoc]
    _ = D := by rw [hmul, Matrix.one_mul, Matrix.mul_one]

/-- **Exact squared Frobenius error** of `dominantRankOneApprox hW` in terms of the non-dominant
eigenvalues of `W`. -/
theorem matrixFrobNorm_dominantRankOneApprox_sub_sq {n : Type*} [Fintype n] [Nonempty n]
    [DecidableEq n] {W : Matrix n n ℂ} (hW : W.PosSemidef) :
    Matrix.matrixFrobNorm (dominantRankOneApprox hW - W) ^ 2 =
      (∑ k : n, (hW.1.eigenvalues k) ^ 2) - (dominantEigenVal hW) ^ 2 := by
  let U : Matrix.unitaryGroup n ℂ := hW.1.eigenvectorUnitary
  rw [← matrixFrobNorm_unitary_conj U (dominantRankOneApprox hW - W), Matrix.mul_sub,
    Matrix.sub_mul, unitary_conj_dominantRankOneApprox_eq_diagonal hW,
    unitary_conj_W_eq_diagonal hW, Matrix.matrixFrobNorm_sq]
  have hrow : ∀ i : n, (∑ j : n,
      ‖(Matrix.diagonal (fun k ↦ if k = dominantEigenIndex hW then
          (hW.1.eigenvalues (dominantEigenIndex hW) : ℂ) else 0) -
        Matrix.diagonal (fun k ↦ (hW.1.eigenvalues k : ℂ))) i j‖ ^ 2) =
      ‖(Matrix.diagonal (fun k ↦ if k = dominantEigenIndex hW then
          (hW.1.eigenvalues (dominantEigenIndex hW) : ℂ) else 0) -
        Matrix.diagonal (fun k ↦ (hW.1.eigenvalues k : ℂ))) i i‖ ^ 2 := fun i ↦ by
    refine Finset.sum_eq_single i ?_ fun hi ↦ False.elim (hi (Finset.mem_univ i))
    intro j _ hji; simp [hji.symm]
  have hsub : (∑ i : n, ∑ j : n,
      ‖(Matrix.diagonal (fun k ↦ if k = dominantEigenIndex hW then
          (hW.1.eigenvalues (dominantEigenIndex hW) : ℂ) else 0) -
        Matrix.diagonal (fun k ↦ (hW.1.eigenvalues k : ℂ))) i j‖ ^ 2) =
      ∑ k ∈ Finset.univ.erase (dominantEigenIndex hW), (hW.1.eigenvalues k) ^ 2 := by
    simp_rw [hrow]
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, ↓reduceIte]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (dominantEigenIndex hW))]
    simp only [↓reduceIte, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkne : k ≠ dominantEigenIndex hW := Finset.ne_of_mem_erase hk
    simp [hkne, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hsub, ← Finset.add_sum_erase Finset.univ (fun k ↦ (hW.1.eigenvalues k) ^ 2)
    (Finset.mem_univ (dominantEigenIndex hW)), dominantEigenVal_def]
  ring

/-- **Direct Eckart–Young Frobenius best rank-1 optimality (`[5447068]`)**: for any Hermitian PSD
matrix `W : Matrix n n ℂ` and any matrix `X : Matrix n n ℂ` with `X.rank ≤ 1`,
`matrixFrobNorm (dominantRankOneApprox hW - W) ≤ matrixFrobNorm (X - W)`. -/
theorem matrixFrobNorm_dominantRankOneApprox_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.PosSemidef) {X : Matrix n n ℂ} (hX : X.rank ≤ 1) :
    Matrix.matrixFrobNorm (dominantRankOneApprox hW - W) ≤ Matrix.matrixFrobNorm (X - W) := by
  by_cases hne : Nonempty n
  · refine (sq_le_sq₀ (Matrix.matrixFrobNorm_nonneg _) (Matrix.matrixFrobNorm_nonneg _)).mp ?_
    rw [matrixFrobNorm_dominantRankOneApprox_sub_sq hW]
    let U : Matrix.unitaryGroup n ℂ := hW.1.eigenvectorUnitary
    let Y : Matrix n n ℂ := (U : Matrix n n ℂ)ᴴ * X * (U : Matrix n n ℂ)
    have hY_rank : Y.rank ≤ 1 :=
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans hX
    have hY_norm : Matrix.matrixFrobNorm (X - W) =
        Matrix.matrixFrobNorm (Y - Matrix.diagonal (fun k ↦ (hW.1.eigenvalues k : ℂ))) := by
      rw [← matrixFrobNorm_unitary_conj U (X - W), Matrix.mul_sub, Matrix.sub_mul,
        unitary_conj_W_eq_diagonal hW]
    rw [hY_norm]
    obtain ⟨u, v, hu, hY_eq⟩ := exists_vecMulVec_of_rank_le_one hY_rank
    rcases hu with rfl | hu1
    · have hY0 : Y = 0 := by rw [hY_eq]; ext i j; simp [Matrix.vecMulVec_apply]
      rw [hY0, zero_sub, Matrix.matrixFrobNorm_neg, Matrix.matrixFrobNorm_sq]
      have hdiag : (∑ i : n, ∑ j : n,
          ‖Matrix.diagonal (fun k ↦ (hW.1.eigenvalues k : ℂ)) i j‖ ^ 2) =
          ∑ k : n, (hW.1.eigenvalues k) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        · intro j _ hji; simp [hji.symm]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      rw [hdiag]
      exact sub_le_self _ (sq_nonneg _)
    · rw [hY_eq]
      exact sum_frob_vecMulVec_sub_diagonal_ge u v hu1 hW.1.eigenvalues (dominantEigenIndex hW)
        hW.eigenvalues_nonneg (eigenvalues_le_dominantEigenVal hW)
  · have : IsEmpty n := not_nonempty_iff.mp hne
    have h1 : dominantRankOneApprox hW - W = 0 := Matrix.ext fun i _ ↦ isEmptyElim i
    have h2 : X - W = 0 := Matrix.ext fun i _ ↦ isEmptyElim i
    rw [h1, h2]

/-- **Bridge to `PaperLib`'s `Matrix.bestRankApprox 1 W`**: the dominant eigenpair rank-1
approximation attains the exact same minimum Frobenius approximation error as
`Matrix.bestRankApprox 1 W`. -/
theorem matrixFrobNorm_dominantRankOneApprox_sub_eq_bestRankApprox {n : Type*} [Fintype n]
    [DecidableEq n] {W : Matrix n n ℂ} (hW : W.PosSemidef) :
    Matrix.matrixFrobNorm (dominantRankOneApprox hW - W) =
      Matrix.matrixFrobNorm (Matrix.bestRankApprox 1 W - W) :=
  le_antisymm
    (matrixFrobNorm_dominantRankOneApprox_sub_le hW (Matrix.rank_bestRankApprox_le 1 W))
    (Matrix.matrixFrobNorm_bestRankApprox_sub_le W (rank_dominantRankOneApprox_le_one hW))

end Papers.arxiv_2505_08356

end
