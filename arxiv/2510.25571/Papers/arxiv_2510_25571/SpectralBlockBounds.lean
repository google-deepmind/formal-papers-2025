module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phuc Tran, Nisheeth K. Vishnoi,
   "Perturbation Bounds for Low-Rank Inverse Approximations under Noise", arXiv:2510.25571 (v1),
   https://arxiv.org/abs/2510.25571v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25571.ContourBootstrapping

/-!
# Spectral Block Projectors and Vertical Spectral-Block Estimates (`arXiv:2510.25571v1`)

This module formalizes the spectral projector block machinery and vertical contour bounds from
Section 5 and Section 6.1 of Phuc Tran
and Nisheeth K. Vishnoi, *"Perturbation Bounds for Low-Rank Inverse Approximations under Noise"*
(`arXiv:2510.25571v1`), under standard Lean axioms:
1. Spectral projectors `specProj` and `specProjCompl` on `I_r ⊆ Fin n`, resolvent commutation,
   operator-norm bounds (`‖P E P‖ ≤ |I_r| x`), and entrywise first-order bounds.
2. **`vertFirstOrderM_decay_inner_le`**: unconditional spectral-block bound
   on the inner vertical integral `M_1`, yielding
   `4 * π * ((I_r.card : ℝ)^2 * x / λ_k^2) + 12 * π * ‖E‖ / (λ_k * σ_bound)`
   (plus its negative-edge and positive-definite specializations).
3. **`repaired_lemma_M3` (Lemma 5.4, see `README.md`, `## Formalization Notes`)**:
   sharp corrected vertical outer-edge bound with the `(1 + Real.log (T / (δ_{k - k_1} / 2)))`
   factor on the mixed-scale cross term via `integral_inv_sqrt_prod_three_le_log`.

## Main declarations

- `eigenbasis₀`, `eigenbasis₀_def`, `specProj`, `specProjCompl`: eigenbasis and spectral-block
  projectors.
- `norm_firstOrderIntegrand_specProj_le`: entrywise spectral-block integrand bound.
- `vertFirstOrderM_block_split_le`, `vertFirstOrderM_decay_inner_le`,
  `vertFirstOrderM_decay_neg_inner_le`, `vertFirstOrderM_posDef_decay_inner_le`: vertical inner
  block estimates.
- `repaired_lemma_M3` (Lemma 5.4, see `README.md`, `## Formalization Notes`): sharp
  outer vertical edge bound.

## Source correspondence

- `inverse-arxiv.tex`, lines 1005–1025 and 1060–1163.

## Formalization notes

- **Lemma 5.4 (see `README.md`, `## Formalization Notes`)**: the mixed-scale
  cross term on `Γ_3` requires a logarithmic factor `1 + log(T / (δ_{k - k_1} / 2))` when
  `δ_{k - k_1} ≪ a_1 ≪ σ_{n - r}`.
-/

public section

open Complex MeasureTheory Set intervalIntegral
open scoped ComplexOrder InnerProductSpace Interval Matrix MatrixOrder Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2510_25571

/-! ### 1. Eigenbasis, Spectral Block Projectors, and Entrywise Norm Bounds -/

section SpectralBlockProjectors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Orthonormal eigenbasis of a real symmetric matrix `A` indexed by `Fin (Fintype.card ι)` in
descending eigenvalue order matching `hA.eigenvalues₀`. -/
noncomputable def eigenbasis₀ {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    OrthonormalBasis (Fin (Fintype.card ι)) ℝ (EuclideanSpace ℝ ι) :=
  hA.eigenvectorBasis.reindex (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm

theorem eigenbasis₀_def {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    eigenbasis₀ hA = hA.eigenvectorBasis.reindex
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm := by rfl

@[simp]
theorem eigenbasis₀_apply {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (j : Fin (Fintype.card ι)) :
    eigenbasis₀ hA j =
      hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) j) := by
  simp [eigenbasis₀_def]

/-- Orthogonal projector onto the span of the eigenvectors indexed by `I : Finset (Fin n)`. -/
noncomputable def specProj {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Finset (Fin (Fintype.card ι))) : Matrix ι ι ℝ :=
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
    Matrix.diagonal (fun k : ι ↦ if e.symm k ∈ I then (1 : ℝ) else 0) *
    (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ

theorem specProj_def {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Finset (Fin (Fintype.card ι))) :
    specProj hA I = (hA.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal (fun k : ι ↦
      if (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm k ∈ I
      then (1 : ℝ) else 0) * (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by rfl

/-- Complementary orthogonal projector `1 - specProj hA I` onto `Iᶜ`. -/
noncomputable def specProjCompl {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Finset (Fin (Fintype.card ι))) : Matrix ι ι ℝ :=
  1 - specProj hA I

theorem specProjCompl_def {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Finset (Fin (Fintype.card ι))) : specProjCompl hA I = 1 - specProj hA I := by rfl

/-- Relates `hA.eigenvalues k` to `hA.eigenvalues₀` via `Fintype.equivOfCardEq`. -/
theorem eig_eq₀ {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (k : ι) :
    hA.eigenvalues k = hA.eigenvalues₀
      ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm k) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  simpa [e] using (congr_arg hA.eigenvalues (e.apply_symm_apply k).symm).trans
    (hA.eigenvalues_apply_equivOfCardEq (e.symm k))

private lemma eigGap_sub_eq {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {m : ℕ}
    (hm : m + 1 < Fintype.card ι) :
    eigGap hA m = hA.eigenvalues₀ ⟨m, Nat.lt_of_succ_lt hm⟩ - hA.eigenvalues₀ ⟨m + 1, hm⟩ :=
  eigGap_of_lt hA hm

private lemma lift_eig_dist {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {r' d : ℝ}
    (hd : ∀ j : Fin (Fintype.card ι), d ≤ |r' - hM.eigenvalues₀ j|) :
    ∀ i : ι, d ≤ |r' - hM.eigenvalues i| := fun i ↦ by
  rw [eig_eq₀ hM i]; exact hd _

private lemma card_filter_ge_perm (n r : ℕ) (hr : r ≤ n) (σ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter (fun i : Fin n ↦ n - r ≤ (σ i : ℕ))).card = r := by
  have h := Finset.card_bij (i := fun i _ ↦ (σ i : ℕ))
    (s := Finset.univ.filter fun i ↦ n - r ≤ (σ i : ℕ)) (t := Finset.Ico (n - r) n)
    (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, (σ i).isLt⟩)
    (fun _ _ _ _ h' ↦ σ.injective (Fin.ext h'))
    fun m hm ↦ ⟨σ.symm ⟨m, (Finset.mem_Ico.mp hm).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_Ico.mp hm).1⟩, by simp⟩
  rw [h, Nat.card_Ico]; omega

/-- Orthogonality relations `U * Uᵀ = 1` and `Uᵀ * U = 1` for the real eigenvector unitary `U`. -/
theorem real_eigenvectorUnitary_mul {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    let U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
    U * Uᵀ = 1 ∧ Uᵀ * U = 1 :=
  ⟨by simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary,
   by simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary⟩

/-- Complexified orthogonality relations `U * Uᴴ = 1` and `Uᴴ * U = 1` for `U.toComplex`. -/
theorem complex_eigenvectorUnitary_mul' {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    let U : Matrix ι ι ℂ := Matrix.toComplex (hA.eigenvectorUnitary : Matrix ι ι ℝ)
    U * Uᴴ = 1 ∧ Uᴴ * U = 1 := by
  obtain ⟨h1, h2⟩ := real_eigenvectorUnitary_mul hA
  exact ⟨by rw [← Matrix.toComplex_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.toComplex_mul, h1, Matrix.toComplex_one],
    by rw [← Matrix.toComplex_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.toComplex_mul, h2, Matrix.toComplex_one]⟩

/-- Spectral `ℓ₂`-operator norm invariance under conjugation by the eigenvector unitary. -/
theorem unitary_conj_norm_eq {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (M : Matrix ι ι ℂ) :
    ‖Matrix.toComplex (hA.eigenvectorUnitary : Matrix ι ι ℝ) * M *
      (Matrix.toComplex (hA.eigenvectorUnitary : Matrix ι ι ℝ))ᴴ‖ = ‖M‖ := by
  let Uu : Matrix.unitaryGroup ι ℂ := ⟨_, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    exact (complex_eigenvectorUnitary_mul' hA).2⟩
  change ‖(Uu : Matrix ι ι ℂ) * M * (star Uu : Matrix.unitaryGroup ι ℂ)‖ = ‖M‖
  rw [CStarRing.norm_mul_coe_unitary _ (star Uu), CStarRing.norm_coe_unitary_mul Uu]

theorem specProj_add_specProjCompl {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Finset (Fin (Fintype.card ι))) : specProj hA I + specProjCompl hA I = 1 := by
  rw [specProjCompl_def]; abel

theorem specProjCompl_eq_specProj_compl {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Finset (Fin (Fintype.card ι))) : specProjCompl hA I = specProj hA Iᶜ := by
  let U := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  have h1 : (1 : Matrix ι ι ℝ) = U * Matrix.diagonal (fun _ : ι ↦ (1 : ℝ)) * Uᵀ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, (real_eigenvectorUnitary_mul hA).1]
  rw [specProjCompl_def, specProj_def, specProj_def, h1, ← sub_mul, ← Matrix.mul_sub,
    Matrix.diagonal_sub]
  congr 2; ext k l
  by_cases hkl : k = l
  · subst hkl; simp only [Matrix.diagonal_apply_eq, Finset.mem_compl]; split_ifs <;> ring
  · simp [Matrix.diagonal_apply_ne _ hkl]

theorem isHermitian_specProj {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Finset (Fin (Fintype.card ι))) : (specProj hA I).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, specProj_def,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

theorem l2_opNorm_specProj_le_one {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Finset (Fin (Fintype.card ι))) : ‖specProj hA I‖ ≤ 1 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hdiag : (Matrix.diagonal (fun k : ι ↦ if e.symm k ∈ I then (1 : ℝ) else 0)).toComplex =
      Matrix.diagonal (fun k : ι ↦ if e.symm k ∈ I then (1 : ℂ) else 0) := by
    ext k l
    by_cases hkl : k = l
    · subst hkl; simp only [Matrix.toComplex_apply, Matrix.diagonal_apply_eq]
      split_ifs <;> simp
    · simp [Matrix.toComplex_apply, Matrix.diagonal_apply_ne _ hkl]
  rw [← Matrix.l2_opNorm_toComplex, specProj_def, Matrix.toComplex_mul, Matrix.toComplex_mul,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toComplex_conjTranspose,
    unitary_conj_norm_eq hA]
  change ‖Matrix.toComplex (Matrix.diagonal (fun k : ι ↦
    if e.symm k ∈ I then (1 : ℝ) else 0))‖ ≤ 1
  rw [hdiag, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro k; split_ifs <;> norm_num

theorem l2_opNorm_specProjCompl_le_one {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Finset (Fin (Fintype.card ι))) : ‖specProjCompl hA I‖ ≤ 1 := by
  rw [specProjCompl_eq_specProj_compl]; exact l2_opNorm_specProj_le_one hA Iᶜ

theorem toComplex_specProj {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Finset (Fin (Fintype.card ι))) :
    (specProj hA I).toComplex = Matrix.toComplex (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
      Matrix.diagonal (fun k : ι ↦ if (Fintype.equivOfCardEq
        (Fintype.card_fin (Fintype.card ι))).symm k ∈ I then (1 : ℂ) else 0) *
      (Matrix.toComplex (hA.eigenvectorUnitary : Matrix ι ι ℝ))ᴴ := by
  rw [specProj_def, Matrix.toComplex_mul, Matrix.toComplex_mul,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toComplex_conjTranspose]
  congr 2; ext k l
  by_cases hkl : k = l
  · subst hkl; simp only [Matrix.toComplex_apply, Matrix.diagonal_apply_eq]; split_ifs <;> simp
  · simp [Matrix.toComplex_apply, Matrix.diagonal_apply_ne _ hkl]

private lemma unitary_diag_mul_diag {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (d₁ d₂ : ι → ℂ) :
    let U := Matrix.toComplex (hA.eigenvectorUnitary : Matrix ι ι ℝ)
    (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ) =
      U * Matrix.diagonal (fun k ↦ d₁ k * d₂ k) * Uᴴ := by
  intro U
  calc _ = U * (Matrix.diagonal d₁ * (Uᴴ * U) * Matrix.diagonal d₂) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [(complex_eigenvectorUnitary_mul' hA).2, Matrix.mul_one,
        Matrix.diagonal_mul_diagonal]

theorem complexResolvent_mul_toComplex_specProj {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Finset (Fin (Fintype.card ι))) {z : ℂ} (hz : ∀ i : ι, z ≠ (hA.eigenvalues i : ℂ)) :
    complexResolvent A z * (specProj hA I).toComplex =
      Matrix.toComplex (hA.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal (fun k : ι ↦
        if (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm k ∈ I
        then (z - (hA.eigenvalues k : ℂ))⁻¹ else 0) *
      (Matrix.toComplex (hA.eigenvectorUnitary : Matrix ι ι ℝ))ᴴ := by
  rw [complexResolvent_eq_real_eigenvectorUnitary hA hz, toComplex_specProj hA I,
    unitary_diag_mul_diag hA]
  congr 2; ext k l
  by_cases hkl : k = l
  · subst hkl; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> simp
  · simp [Matrix.diagonal_apply_ne _ hkl]

theorem toComplex_specProj_mul_complexResolvent {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Finset (Fin (Fintype.card ι))) {z : ℂ} (hz : ∀ i : ι, z ≠ (hA.eigenvalues i : ℂ)) :
    (specProj hA I).toComplex * complexResolvent A z =
      complexResolvent A z * (specProj hA I).toComplex := by
  rw [complexResolvent_mul_toComplex_specProj hA I hz, toComplex_specProj hA I,
    complexResolvent_eq_real_eigenvectorUnitary hA hz, unitary_diag_mul_diag hA]
  congr 2; ext k l
  by_cases hkl : k = l
  · subst hkl; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> simp
  · simp [Matrix.diagonal_apply_ne _ hkl]

theorem toComplex_specProjCompl_mul_complexResolvent {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Finset (Fin (Fintype.card ι))) {z : ℂ} (hz : ∀ i : ι, z ≠ (hA.eigenvalues i : ℂ)) :
    (specProjCompl hA I).toComplex * complexResolvent A z =
      complexResolvent A z * (specProjCompl hA I).toComplex := by
  rw [specProjCompl_eq_specProj_compl, toComplex_specProj_mul_complexResolvent hA Iᶜ hz]

theorem norm_complexResolvent_mul_specProj_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Finset (Fin (Fintype.card ι))) {a t d : ℝ} (hd : 0 < d)
    (hz : ∀ i : ι, (a : ℂ) + (t : ℂ) * Complex.I ≠ (hA.eigenvalues i : ℂ))
    (hdist : ∀ i ∈ I, d ≤ |a - hA.eigenvalues₀ i|) :
    ‖complexResolvent A ((a : ℂ) + (t : ℂ) * Complex.I) * (specProj hA I).toComplex‖ ≤
      (Real.sqrt (d ^ 2 + t ^ 2))⁻¹ := by
  let z : ℂ := (a : ℂ) + (t : ℂ) * Complex.I
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  rw [complexResolvent_mul_toComplex_specProj hA I hz, unitary_conj_norm_eq hA,
    Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
  intro k; change ‖if e.symm k ∈ I then (z - (hA.eigenvalues k : ℂ))⁻¹ else 0‖ ≤ _
  by_cases hk : e.symm k ∈ I
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), norm_inv]
    refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) ?_
    have hsq := pow_le_pow_left₀ hd.le (hdist (e.symm k) hk) 2
    rw [Complex.norm_def, Complex.normSq_apply, eig_eq₀ hA k]
    simp only [z, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, sub_im, add_im, mul_im, zero_add, sub_zero]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_abs (a - hA.eigenvalues₀ (e.symm k)), hsq])
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), norm_zero]; positivity

theorem norm_complexResolvent_mul_specProjCompl_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Finset (Fin (Fintype.card ι))) {a t d : ℝ} (hd : 0 < d)
    (hz : ∀ i : ι, (a : ℂ) + (t : ℂ) * Complex.I ≠ (hA.eigenvalues i : ℂ))
    (hdist : ∀ j ∉ I, d ≤ |a - hA.eigenvalues₀ j|) :
    ‖complexResolvent A ((a : ℂ) + (t : ℂ) * Complex.I) * (specProjCompl hA I).toComplex‖ ≤
      (Real.sqrt (d ^ 2 + t ^ 2))⁻¹ := by
  rw [specProjCompl_eq_specProj_compl]
  exact norm_complexResolvent_mul_specProj_le hA Iᶜ hd hz fun j hj ↦
    hdist j (Finset.mem_compl.mp hj)

private lemma eigenbasis_inner_eq_entry {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (E : Matrix ι ι ℝ) (i j : Fin (Fintype.card ι)) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    let U := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
    ⟪eigenbasis₀ hA i, E.toEuclideanLin (eigenbasis₀ hA j)⟫_ℝ = (Uᵀ * E * U) (e i) (e j) := by
  intro e U; rw [PiLp.inner_apply, eigenbasis₀_apply, eigenbasis₀_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  simp_rw [show ∀ k l : ι, (hA.eigenvectorBasis l).ofLp k = U k l from
    fun k l ↦ (hA.eigenvectorUnitary_apply k l).symm]
  exact (Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]).trans (by rw [Matrix.mul_assoc]; rfl)

theorem l2_opNorm_specProj_mul_mul_specProj_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (E : Matrix ι ι ℝ) (I : Finset (Fin (Fintype.card ι))) :
    ‖specProj hA I * E * specProj hA I‖ ≤
      (I.card : ℝ) * interactionParam (eigenbasis₀ hA) E I := by
  let U := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let D : Matrix ι ι ℝ := Matrix.diagonal (fun k : ι ↦ if e.symm k ∈ I then (1 : ℝ) else 0)
  let M : Matrix ι ι ℝ := D * (Uᵀ * E * U) * D
  rw [show specProj hA I * E * specProj hA I = U * M * Uᵀ from by
    simp only [specProj_def, U, D, M, e, Matrix.mul_assoc],
    ← Matrix.l2_opNorm_toComplex, Matrix.toComplex_mul, Matrix.toComplex_mul,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toComplex_conjTranspose,
    unitary_conj_norm_eq hA, Matrix.l2_opNorm_toComplex, ← Matrix.l2_opNorm_toEuclideanCLM]
  set x := interactionParam (eigenbasis₀ hA) E I
  have hx0 : 0 ≤ x := interactionParam_nonneg _ _ _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, mul_pow]
  change ‖M.toEuclideanLin v‖ ^ 2 ≤ _
  rw [EuclideanSpace.norm_sq_eq, ← e.sum_comp]
  have hv_sub : ∑ j ∈ I, (v.ofLp (e j)) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← e.sum_comp]
    exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq
      (Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hM_e (i j : Fin (Fintype.card ι)) : M (e i) (e j) =
      if i ∈ I ∧ j ∈ I then (Uᵀ * E * U) (e i) (e j) else 0 := by
    simp only [M, D, Matrix.mul_diagonal, Matrix.diagonal_mul, e.symm_apply_apply]
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;> simp [hi, hj]
  have hrow (i : Fin (Fintype.card ι)) : ‖(M.toEuclideanLin v).ofLp (e i)‖ ^ 2 ≤
      if i ∈ I then x ^ 2 * ((I.card : ℝ) * ‖v‖ ^ 2) else 0 := by
    rw [Real.norm_eq_abs, sq_abs]
    change (∑ l : ι, M (e i) l * v.ofLp l) ^ 2 ≤ _
    rw [← e.sum_comp]
    by_cases hi : i ∈ I
    · simp only [hi, ↓reduceIte]
      have h1 : (∑ j, M (e i) (e j) * v.ofLp (e j)) =
          ∑ j ∈ I, (Uᵀ * E * U) (e i) (e j) * v.ofLp (e j) := by
        rw [← Finset.univ_inter I, ← Finset.sum_ite_mem]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [hM_e]; by_cases hj : j ∈ I <;> simp [hi, hj]
      have hE_sq : ∑ j ∈ I, (Uᵀ * E * U) (e i) (e j) ^ 2 ≤ (I.card : ℝ) * x ^ 2 := by
        calc _ ≤ ∑ _j ∈ I, x ^ 2 := Finset.sum_le_sum fun j hj ↦ by
                rw [← sq_abs ((Uᵀ * E * U) (e i) (e j)), ← eigenbasis_inner_eq_entry hA E i j]
                exact pow_le_pow_left₀ (abs_nonneg _) (abs_inner_le_interactionParam _ _ hi hj) 2
          _ = _ := by simp [nsmul_eq_mul]
      rw [h1]
      exact ((Finset.sum_mul_sq_le_sq_mul_sq I _ _).trans
        (mul_le_mul hE_sq hv_sub (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (by positivity))).trans_eq (by ring)
    · simp [hi, hM_e]
  calc ∑ i, ‖(M.toEuclideanLin v).ofLp (e i)‖ ^ 2
      ≤ ∑ i, if i ∈ I then x ^ 2 * ((I.card : ℝ) * ‖v‖ ^ 2) else 0 :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = _ := by rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring

theorem norm_firstOrderIntegrand_specProj_le {A E : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Finset (Fin (Fintype.card ι))) {z : ℂ} (hzA : ∀ i : ι, z ≠ (hA.eigenvalues i : ℂ)) :
    ‖firstOrderIntegrand A (specProj hA I * E * specProj hA I) z‖ ≤
      ∑ i ∈ I, ∑ j ∈ I, interactionParam (eigenbasis₀ hA) E I *
        (‖z‖ * ‖z - (hA.eigenvalues₀ i : ℂ)‖ * ‖z - (hA.eigenvalues₀ j : ℂ)‖)⁻¹ := by
  let U := Matrix.toComplex (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  let U_R := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let Ehat : Matrix ι ι ℝ := U_Rᵀ * E * U_R
  let d : ι → ℂ := fun k ↦ if e.symm k ∈ I then (z - (hA.eigenvalues k : ℂ))⁻¹ else 0
  obtain ⟨hU1, hU2⟩ := complex_eigenvectorUnitary_mul' hA
  have hE_eq : E.toComplex = U * Ehat.toComplex * Uᴴ := by
    have hEU : Ehat.toComplex = Uᴴ * E.toComplex * U := by
      simp only [Ehat, U, U_R, Matrix.toComplex_mul,
        ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toComplex_conjTranspose]
    rw [hEU, show U * (Uᴴ * E.toComplex * U) * Uᴴ = (U * Uᴴ) * E.toComplex * (U * Uᴴ) by
      simp only [Matrix.mul_assoc], hU1, Matrix.one_mul, Matrix.mul_one]
  have h1 : firstOrderIntegrand A (specProj hA I * E * specProj hA I) z =
      U * (z⁻¹ • (Matrix.diagonal d * Ehat.toComplex * Matrix.diagonal d)) * Uᴴ := by
    rw [firstOrderIntegrand_def, Matrix.toComplex_mul, Matrix.toComplex_mul,
      show complexResolvent A z * ((specProj hA I).toComplex * E.toComplex *
        (specProj hA I).toComplex) * complexResolvent A z =
      (complexResolvent A z * (specProj hA I).toComplex) * E.toComplex *
        ((specProj hA I).toComplex * complexResolvent A z) by simp only [Matrix.mul_assoc],
      toComplex_specProj_mul_complexResolvent hA I hzA,
      complexResolvent_mul_toComplex_specProj hA I hzA, hE_eq]
    change z⁻¹ • ((U * Matrix.diagonal d * Uᴴ) * (U * Ehat.toComplex * Uᴴ) *
        (U * Matrix.diagonal d * Uᴴ)) = _
    calc _ = z⁻¹ • (U * (Matrix.diagonal d * (Uᴴ * U) * Ehat.toComplex * (Uᴴ * U) *
            Matrix.diagonal d) * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU2, Matrix.mul_one, Matrix.mul_one, ← Matrix.smul_mul, ← Matrix.mul_smul]
  rw [h1, unitary_conj_norm_eq hA, norm_smul, norm_inv]
  have hmat : Matrix.diagonal d * Ehat.toComplex * Matrix.diagonal d =
      ∑ i ∈ I, ∑ j ∈ I, (d (e i) * (Ehat (e i) (e j) : ℂ) * d (e j)) •
        Matrix.single (e i) (e j) (1 : ℂ) := by
    ext k l
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.toComplex_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    have hrow : ∀ i, (∑ j ∈ I, d (e i) * (Ehat (e i) (e j) : ℂ) * d (e j) *
          (if e i = k ∧ e j = l then (1 : ℂ) else 0)) =
        if i = e.symm k then (if e.symm l ∈ I then d k * (Ehat k l : ℂ) * d l else 0) else 0 := by
      intro i; by_cases hi : i = e.symm k
      · subst hi; simp only [e.apply_symm_apply, ↓reduceIte, true_and]
        have h1' : ∀ j, d k * (Ehat k (e j) : ℂ) * d (e j) *
              (if e j = l then (1 : ℂ) else 0) =
            if j = e.symm l then d k * (Ehat k l : ℂ) * d l else 0 := fun j ↦ by
          by_cases hj : j = e.symm l
          · subst hj; simp [e.apply_symm_apply]
          · simp [hj, show e j ≠ l from fun h ↦ hj (e.eq_symm_apply.mpr h)]
        simp_rw [h1', Finset.sum_ite_eq']
      · simp [hi, show e i ≠ k from fun h ↦ hi (e.eq_symm_apply.mpr h)]
    simp_rw [hrow, Finset.sum_ite_eq']
    by_cases hk : e.symm k ∈ I <;> by_cases hl : e.symm l ∈ I <;> simp [d, hk, hl]
  rw [hmat]
  have hsing (i j : ι) : ‖Matrix.single i j (1 : ℂ)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖(Matrix.single i j (1 : ℂ)).toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq]
    have hent (k : ι) : ‖((Matrix.single i j (1 : ℂ)).toEuclideanLin v).ofLp k‖ ^ 2 =
        if k = i then ‖v.ofLp j‖ ^ 2 else 0 := by
      change ‖∑ l : ι, Matrix.single i j (1 : ℂ) k l * v.ofLp l‖ ^ 2 = _
      by_cases hki : k = i
      · subst hki; rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj.symm])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp
      · simp [hki, Ne.symm hki]
    simp_rw [hent, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le v j) 2
  calc _ ≤ ‖z‖⁻¹ * ∑ i ∈ I, ∑ j ∈ I, ‖(d (e i) * (Ehat (e i) (e j) : ℂ) * d (e j)) •
          Matrix.single (e i) (e j) (1 : ℂ)‖ :=
        mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)) (by positivity)
    _ = ∑ i ∈ I, ∑ j ∈ I, ‖z‖⁻¹ * ‖(d (e i) * (Ehat (e i) (e j) : ℂ) * d (e j)) •
          Matrix.single (e i) (e j) (1 : ℂ)‖ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ by
        have hdi : d (e i) = (z - (hA.eigenvalues₀ i : ℂ))⁻¹ := by
          simp only [d, e.symm_apply_apply, hi, ↓reduceIte]; rw [eig_eq₀ hA, e.symm_apply_apply]
        have hdj : d (e j) = (z - (hA.eigenvalues₀ j : ℂ))⁻¹ := by
          simp only [d, e.symm_apply_apply, hj, ↓reduceIte]; rw [eig_eq₀ hA, e.symm_apply_apply]
        have hEhat : ‖(Ehat (e i) (e j) : ℂ)‖ ≤ interactionParam (eigenbasis₀ hA) E I := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          change |((U_Rᵀ * E * U_R) (e i) (e j))| ≤ _
          rw [← eigenbasis_inner_eq_entry hA E i j]
          exact abs_inner_le_interactionParam _ _ hi hj
        have hx0 := interactionParam_nonneg (eigenbasis₀ hA) E I
        have hs := hsing (e i) (e j)
        rw [norm_smul, hdi, hdj, norm_mul, norm_mul, norm_inv, norm_inv]
        calc _ ≤ ‖z‖⁻¹ * (‖z - (hA.eigenvalues₀ i : ℂ)‖⁻¹ * interactionParam (eigenbasis₀ hA) E I *
                ‖z - (hA.eigenvalues₀ j : ℂ)‖⁻¹ * 1) := by gcongr
          _ = _ := by simp only [mul_one, mul_inv]; ring

end SpectralBlockProjectors

/-! ### 2. Vertical Spectral-Block Estimates (Lemma 5.3 and Repaired Lemma 5.4) -/

section VerticalBlockBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Additivity of `firstOrderIntegrand A · z` in the perturbation `E`. -/
theorem firstOrderIntegrand_add_E (A E₁ E₂ : Matrix ι ι ℝ) (z : ℂ) :
    firstOrderIntegrand A (E₁ + E₂) z =
      firstOrderIntegrand A E₁ z + firstOrderIntegrand A E₂ z := by
  simp only [firstOrderIntegrand_def, Matrix.toComplex_add, Matrix.mul_add, Matrix.add_mul,
    smul_add]

/-- Norm formula `‖(a : ℂ) + t * I‖ = √(|a|² + t²)` on a vertical line. -/
theorem norm_z_vert_eq (a t : ℝ) :
    ‖(a : ℂ) + (t : ℂ) * Complex.I‖ = Real.sqrt (|a| ^ 2 + t ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add, sq_abs]; ring_nf

/-- Lower bound `√(d² + t²) ≤ ‖(a + t * I) - λ‖` when `d ≤ |a - λ|`. -/
theorem norm_z_sub_eig_ge_vert (a t d lam : ℝ) (hd : 0 ≤ d) (hdist : d ≤ |a - lam|) :
    Real.sqrt (d ^ 2 + t ^ 2) ≤ ‖((a : ℂ) + (t : ℂ) * Complex.I) - (lam : ℂ)‖ := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, sub_im, add_im, mul_im, zero_add, sub_zero]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_abs (a - lam), pow_le_pow_left₀ hd hdist 2])

private lemma max_min_triple (u v : ℝ) : max u (max v v) * min u (min v v) = u * v := by
  rw [max_self, min_self]
  rcases le_total u v with h | h
  · rw [max_eq_right h, min_eq_left h, mul_comm]
  · rw [max_eq_left h, min_eq_right h]

private lemma norm_firstOrder_LR_vert_le {A E L R : Matrix ι ι ℝ} {a t dL dR : ℝ}
    (_hdL : 0 ≤ dL) (_hdR : 0 ≤ dR)
    (hR_comm : R.toComplex * complexResolvent A ((a : ℂ) + (t : ℂ) * Complex.I) =
      complexResolvent A ((a : ℂ) + (t : ℂ) * Complex.I) * R.toComplex)
    (hL : ‖complexResolvent A ((a : ℂ) + (t : ℂ) * Complex.I) * L.toComplex‖ ≤
      (Real.sqrt (dL ^ 2 + t ^ 2))⁻¹)
    (hR : ‖complexResolvent A ((a : ℂ) + (t : ℂ) * Complex.I) * R.toComplex‖ ≤
      (Real.sqrt (dR ^ 2 + t ^ 2))⁻¹) :
    ‖firstOrderIntegrand A (L * E * R) ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ‖E‖ *
      (Real.sqrt ((t ^ 2 + |a| ^ 2) * (t ^ 2 + dL ^ 2) * (t ^ 2 + dR ^ 2)))⁻¹ := by
  let z := (a : ℂ) + (t : ℂ) * Complex.I
  have heq : complexResolvent A z * (L * E * R).toComplex * complexResolvent A z =
      (complexResolvent A z * L.toComplex) * E.toComplex *
        (complexResolvent A z * R.toComplex) := by
    rw [Matrix.toComplex_mul, Matrix.toComplex_mul]
    calc _ = (complexResolvent A z * L.toComplex) * E.toComplex *
            (R.toComplex * complexResolvent A z) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hR_comm]
  have hsq : Real.sqrt (|a| ^ 2 + t ^ 2) * Real.sqrt (dL ^ 2 + t ^ 2) *
      Real.sqrt (dR ^ 2 + t ^ 2) =
      Real.sqrt ((t ^ 2 + |a| ^ 2) * (t ^ 2 + dL ^ 2) * (t ^ 2 + dR ^ 2)) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]; congr 1; ring
  rw [firstOrderIntegrand_def, norm_smul, norm_inv, heq, ← hsq]
  have h1 : ‖(complexResolvent A z * L.toComplex) * E.toComplex *
        (complexResolvent A z * R.toComplex)‖ ≤
      ‖complexResolvent A z * L.toComplex‖ * ‖E‖ * ‖complexResolvent A z * R.toComplex‖ := by
    rw [← Matrix.l2_opNorm_toComplex E]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  calc ‖z‖⁻¹ * _ ≤ ‖z‖⁻¹ * (‖complexResolvent A z * L.toComplex‖ * ‖E‖ *
          ‖complexResolvent A z * R.toComplex‖) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ (Real.sqrt (|a| ^ 2 + t ^ 2))⁻¹ *
          ((Real.sqrt (dL ^ 2 + t ^ 2))⁻¹ * ‖E‖ * (Real.sqrt (dR ^ 2 + t ^ 2))⁻¹) := by
        rw [← norm_z_vert_eq a t]; gcongr
    _ = _ := by simp only [mul_inv]; ring

/-- Vertical spectral-block estimate on the projected perturbation `P_I E P_I` in terms of
`interactionParam`. -/
theorem vertFirstOrderM_PEP_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (E : Matrix ι ι ℝ) (I : Finset (Fin (Fintype.card ι))) {a d_in T : ℝ}
    (ha : a ≠ 0) (hd_in : 0 < d_in) (hT : 0 ≤ T) (hoff : ∀ i : ι, a ≠ hA.eigenvalues i)
    (hin : ∀ i ∈ I, d_in ≤ |a - hA.eigenvalues₀ i|) :
    vertFirstOrderM A (specProj hA I * E * specProj hA I) a T ≤
      (I.card : ℝ) ^ 2 * interactionParam (eigenbasis₀ hA) E I * π / (|a| * d_in) := by
  set x := interactionParam (eigenbasis₀ hA) E I
  have hx0 : 0 ≤ x := interactionParam_nonneg _ _ _
  have ha_abs : 0 < |a| := abs_pos.mpr ha
  have hcont : Continuous fun t : ℝ ↦
      firstOrderIntegrand A (specProj hA I * E * specProj hA I)
        ((a : ℂ) + (t : ℂ) * Complex.I) := by
    have hR := (continuousOn_complexResolvent hA (S := {z : ℂ | z.re = a}) fun z hz ↦
      notMem_spectrum_toComplex_of_ne_eigenvalues hA fun i heq ↦
        hoff i (by have hre : z.re = a := hz; rw [heq, ofReal_re] at hre; exact hre.symm)
      ).comp_continuous (by fun_prop : Continuous fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * Complex.I)
      fun t ↦ by simp
    have hinv : Continuous fun t : ℝ ↦ ((a : ℂ) + (t : ℂ) * Complex.I)⁻¹ :=
      Continuous.inv₀ (f := fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * Complex.I)
        (by fun_prop) fun t h0 ↦ ha (by simpa using congr_arg Complex.re h0)
    simp only [firstOrderIntegrand_def]
    exact hinv.smul ((hR.mul continuous_const).mul hR)
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (I.card : ℝ) ^ 2 * x *
      (Real.sqrt ((t ^ 2 + |a| ^ 2) * (t ^ 2 + d_in ^ 2) * (t ^ 2 + d_in ^ 2)))⁻¹) volume (-T) T :=
    (continuous_const.mul (Continuous.inv₀ (Real.continuous_sqrt.comp (by fun_prop))
      fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')).intervalIntegrable (-T) T
  have hpt : ∀ t : ℝ, ‖firstOrderIntegrand A (specProj hA I * E * specProj hA I)
      ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (I.card : ℝ) ^ 2 * x *
      (Real.sqrt ((t ^ 2 + |a| ^ 2) * (t ^ 2 + d_in ^ 2) * (t ^ 2 + d_in ^ 2)))⁻¹ := fun t ↦ by
    let z : ℂ := (a : ℂ) + (t : ℂ) * Complex.I
    refine (norm_firstOrderIntegrand_specProj_le hA (E := E) I fun i heq ↦
      hoff i (by simpa [z] using congr_arg Complex.re heq)).trans ?_
    have hsq : Real.sqrt (|a| ^ 2 + t ^ 2) * Real.sqrt (d_in ^ 2 + t ^ 2) *
        Real.sqrt (d_in ^ 2 + t ^ 2) =
        Real.sqrt ((t ^ 2 + |a| ^ 2) * (t ^ 2 + d_in ^ 2) * (t ^ 2 + d_in ^ 2)) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]; congr 1; ring
    calc _ ≤ ∑ _i ∈ I, ∑ _j ∈ I, x * (Real.sqrt ((t ^ 2 + |a| ^ 2) * (t ^ 2 + d_in ^ 2) *
            (t ^ 2 + d_in ^ 2)))⁻¹ := Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ by
            have hsi := norm_z_sub_eig_ge_vert a t d_in (hA.eigenvalues₀ i) hd_in.le (hin i hi)
            have hsj := norm_z_sub_eig_ge_vert a t d_in (hA.eigenvalues₀ j) hd_in.le (hin j hj)
            rw [← hsq]; refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) hx0
            rw [← norm_z_vert_eq a t]; gcongr
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  rw [vertFirstOrderM_def, vertArcIntegral_def]
  calc _ ≤ ∫ t : ℝ in (-T)..T, (I.card : ℝ) ^ 2 * x *
          (Real.sqrt ((t ^ 2 + |a| ^ 2) * (t ^ 2 + d_in ^ 2) * (t ^ 2 + d_in ^ 2)))⁻¹ :=
        integral_mono_on (by linarith) (hcont.norm.intervalIntegrable (-T) T) hint2 fun t _ ↦ hpt t
    _ = (I.card : ℝ) ^ 2 * x * ∫ t : ℝ in (-T)..T,
          (Real.sqrt ((t ^ 2 + |a| ^ 2) * (t ^ 2 + d_in ^ 2) * (t ^ 2 + d_in ^ 2)))⁻¹ :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (I.card : ℝ) ^ 2 * x * (π / (|a| * d_in)) := by
        have h := integral_inv_sqrt_prod_three_le ha_abs hd_in hd_in hT
        rw [max_min_triple] at h; exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

private lemma vertFirstOrderM_split_three_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (E : Matrix ι ι ℝ) (I : Finset (Fin (Fintype.card ι))) {a d_in d_out T : ℝ}
    (ha : a ≠ 0) (hd_in : 0 < d_in) (hd_out : 0 < d_out) (hT : 0 ≤ T)
    (hin : ∀ i ∈ I, d_in ≤ |a - hA.eigenvalues₀ i|)
    (hout : ∀ j ∉ I, d_out ≤ |a - hA.eigenvalues₀ j|) :
    vertFirstOrderM A E a T ≤
      (I.card : ℝ) ^ 2 * interactionParam (eigenbasis₀ hA) E I * π / (|a| * d_in) +
      π * ‖E‖ / (|a| * d_out) +
      2 * ‖E‖ * ∫ t : ℝ in (-T)..T,
        (Real.sqrt ((t ^ 2 + |a| ^ 2) * (t ^ 2 + d_in ^ 2) * (t ^ 2 + d_out ^ 2)))⁻¹ := by
  have hoff : ∀ k : ι, a ≠ hA.eigenvalues k := fun k heq ↦ by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    rw [eig_eq₀ hA k] at heq
    by_cases hk : e.symm k ∈ I
    · have h := hin _ hk; rw [heq, sub_self, abs_zero] at h; linarith
    · have h := hout _ hk; rw [heq, sub_self, abs_zero] at h; linarith
  have ha_abs : 0 < |a| := abs_pos.mpr ha
  set P := specProj hA I; set Q := specProjCompl hA I
  have hPEP := vertFirstOrderM_PEP_le hA E I ha hd_in hT hoff hin
  have hzA : ∀ t : ℝ, ∀ i : ι, ((a : ℂ) + (t : ℂ) * Complex.I) ≠ (hA.eigenvalues i : ℂ) :=
    fun t i heq ↦ hoff i (by simpa using congr_arg Complex.re heq)
  have hR_cont : Continuous fun t : ℝ ↦
      complexResolvent A ((a : ℂ) + (t : ℂ) * Complex.I) :=
    (continuousOn_complexResolvent hA (S := {z : ℂ | z.re = a}) fun z hz ↦
      notMem_spectrum_toComplex_of_ne_eigenvalues hA fun i heq ↦
        hoff i (by have hre : z.re = a := hz; rw [heq, ofReal_re] at hre; exact hre.symm)
      ).comp_continuous (by fun_prop : Continuous fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * Complex.I)
      fun t ↦ by simp
  have hz_inv_cont : Continuous fun t : ℝ ↦ ((a : ℂ) + (t : ℂ) * Complex.I)⁻¹ :=
    Continuous.inv₀ (f := fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * Complex.I)
      (by fun_prop) fun t h0 ↦ ha (by simpa using congr_arg Complex.re h0)
  have hint : ∀ M : Matrix ι ι ℝ, IntervalIntegrable
      (fun t : ℝ ↦ ‖firstOrderIntegrand A M ((a : ℂ) + (t : ℂ) * Complex.I)‖) volume (-T) T :=
    fun M ↦ by
      simp only [firstOrderIntegrand_def]
      exact (hz_inv_cont.smul ((hR_cont.mul continuous_const).mul hR_cont)).norm.intervalIntegrable
        (-T) T
  have hint_t (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (c : ℝ) : IntervalIntegrable (fun t : ℝ ↦
      c * (Real.sqrt ((t ^ 2 + |a| ^ 2) * (t ^ 2 + u ^ 2) * (t ^ 2 + v ^ 2)))⁻¹) volume (-T) T :=
    (continuous_const.mul (Continuous.inv₀ (Real.continuous_sqrt.comp (by fun_prop))
      fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')).intervalIntegrable (-T) T
  have hQEQ : vertFirstOrderM A (Q * E * Q) a T ≤ π * ‖E‖ / (|a| * d_out) := by
    rw [vertFirstOrderM_def, vertArcIntegral_def]
    calc _ ≤ ∫ t : ℝ in (-T)..T, ‖E‖ *
            (Real.sqrt ((t ^ 2 + |a| ^ 2) * (t ^ 2 + d_out ^ 2) * (t ^ 2 + d_out ^ 2)))⁻¹ :=
          integral_mono_on (by linarith) (hint _) (hint_t d_out d_out hd_out hd_out ‖E‖) fun t _ ↦
            norm_firstOrder_LR_vert_le hd_out.le hd_out.le
              (toComplex_specProjCompl_mul_complexResolvent hA I (hzA t))
              (norm_complexResolvent_mul_specProjCompl_le hA I hd_out (hzA t) hout)
              (norm_complexResolvent_mul_specProjCompl_le hA I hd_out (hzA t) hout)
      _ = ‖E‖ * ∫ t : ℝ in (-T)..T,
            (Real.sqrt ((t ^ 2 + |a| ^ 2) * (t ^ 2 + d_out ^ 2) * (t ^ 2 + d_out ^ 2)))⁻¹ :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ ‖E‖ * (π / (|a| * d_out)) := by
          have h := integral_inv_sqrt_prod_three_le ha_abs hd_out hd_out hT
          rw [max_min_triple] at h; exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = _ := by ring
  have hsplit_int : vertFirstOrderM A E a T ≤
      vertFirstOrderM A (P * E * P) a T + vertFirstOrderM A (Q * E * Q) a T +
        ∫ t : ℝ in (-T)..T,
          (‖firstOrderIntegrand A (P * E * Q) ((a : ℂ) + (t : ℂ) * Complex.I)‖ +
            ‖firstOrderIntegrand A (Q * E * P) ((a : ℂ) + (t : ℂ) * Complex.I)‖) := by
    rw [vertFirstOrderM_def, vertFirstOrderM_def, vertFirstOrderM_def, vertArcIntegral_def,
      vertArcIntegral_def, vertArcIntegral_def, ← intervalIntegral.integral_add (hint _) (hint _),
      ← intervalIntegral.integral_add ((hint _).add (hint _)) ((hint _).add (hint _))]
    refine integral_mono_on (by linarith) (hint _) (((hint _).add (hint _)).add
      ((hint _).add (hint _))) fun t _ ↦ ?_
    have hEeq : E = P * E * P + Q * E * Q + (P * E * Q + Q * E * P) := by
      dsimp [Q]; rw [specProjCompl_def hA I]; noncomm_ring
    conv_lhs => rw [hEeq]
    simp only [firstOrderIntegrand_add_E]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
  have hcross : (∫ t : ℝ in (-T)..T,
        (‖firstOrderIntegrand A (P * E * Q) ((a : ℂ) + (t : ℂ) * Complex.I)‖ +
          ‖firstOrderIntegrand A (Q * E * P) ((a : ℂ) + (t : ℂ) * Complex.I)‖)) ≤
      2 * ‖E‖ * ∫ t : ℝ in (-T)..T,
        (Real.sqrt ((t ^ 2 + |a| ^ 2) * (t ^ 2 + d_in ^ 2) * (t ^ 2 + d_out ^ 2)))⁻¹ := by
    refine (integral_mono_on (by linarith) ((hint _).add (hint _))
      (hint_t d_in d_out hd_in hd_out (2 * ‖E‖)) fun t _ ↦ ?_).trans_eq
      (intervalIntegral.integral_const_mul _ _)
    have hb1 := norm_firstOrder_LR_vert_le (E := E) hd_in.le hd_out.le
      (toComplex_specProjCompl_mul_complexResolvent hA I (hzA t))
      (norm_complexResolvent_mul_specProj_le hA I hd_in (hzA t) hin)
      (norm_complexResolvent_mul_specProjCompl_le hA I hd_out (hzA t) hout)
    have hb2 := norm_firstOrder_LR_vert_le (E := E) hd_out.le hd_in.le
      (toComplex_specProj_mul_complexResolvent hA I (hzA t))
      (norm_complexResolvent_mul_specProjCompl_le hA I hd_out (hzA t) hout)
      (norm_complexResolvent_mul_specProj_le hA I hd_in (hzA t) hin)
    rw [show Real.sqrt ((t ^ 2 + |a| ^ 2) * (t ^ 2 + d_out ^ 2) * (t ^ 2 + d_in ^ 2)) =
        Real.sqrt ((t ^ 2 + |a| ^ 2) * (t ^ 2 + d_in ^ 2) * (t ^ 2 + d_out ^ 2)) from by
      congr 1; ring] at hb2
    linarith
  linarith

/-- General spectral-block decomposition of the vertical norm integral `vertFirstOrderM A E a T`,
bounding the inner `I × I` block by `interactionParam` and the complement/cross blocks via
`integral_inv_sqrt_prod_three_le`. -/
theorem vertFirstOrderM_block_split_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (E : Matrix ι ι ℝ) (I : Finset (Fin (Fintype.card ι))) {a d_in d_out T : ℝ}
    (ha : a ≠ 0) (hd_in : 0 < d_in) (hd_out : 0 < d_out) (hT : 0 ≤ T)
    (hin : ∀ i ∈ I, d_in ≤ |a - hA.eigenvalues₀ i|)
    (hout : ∀ j ∉ I, d_out ≤ |a - hA.eigenvalues₀ j|) :
    vertFirstOrderM A E a T ≤
      (I.card : ℝ) ^ 2 * interactionParam (eigenbasis₀ hA) E I * π / (|a| * d_in) +
      π * ‖E‖ / (|a| * d_out) +
      2 * (π * ‖E‖ / (max |a| (max d_in d_out) * min |a| (min d_in d_out))) := by
  have h1 := vertFirstOrderM_split_three_le hA E I ha hd_in hd_out hT hin hout
  have h2 := mul_le_mul_of_nonneg_left
    (integral_inv_sqrt_prod_three_le (abs_pos.mpr ha) hd_in hd_out hT)
    (by positivity : 0 ≤ 2 * ‖E‖)
  linarith [show 2 * ‖E‖ * (π / (max |a| (max d_in d_out) * min |a| (min d_in d_out))) =
      2 * (π * ‖E‖ / (max |a| (max d_in d_out) * min |a| (min d_in d_out))) from by ring]

/-- Helper: whenever `2 * |a| ≤ σ_bound` and `∀ j ∉ I_r, σ_bound ≤ |λ_j|`, every complement
eigenvalue is at distance at least `σ_bound / 2` from `a`. -/
theorem abs_half_sub_eigenvalues₀_ge {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I_r : Finset (Fin (Fintype.card ι))) {a σ_bound : ℝ}
    (ha : 2 * |a| ≤ σ_bound) (hout : ∀ j ∉ I_r, σ_bound ≤ |hA.eigenvalues₀ j|) :
    ∀ j ∉ I_r, σ_bound / 2 ≤ |a - hA.eigenvalues₀ j| := fun j hj ↦ by
  have h1 := hout j hj; have h2 := abs_sub_abs_le_abs_sub (hA.eigenvalues₀ j) a
  rw [abs_sub_comm] at h2; linarith

/-- Helper (positive outer edge): under `0 < λ_{k-k₁+1}`, `0 < σ_bound`,
`2 * λ_{k-k₁+1} ≤ σ_bound`, and `∀ j ∉ I_r, σ_bound ≤ |λ_j|`, every `j ∉ I_r` satisfies
`σ_bound / 4 ≤ |(λ_{k-k₁} + λ_{k-k₁+1}) / 2 - λ_j|`. -/
theorem abs_outerPos_sub_eigenvalues₀_ge {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I_r : Finset (Fin (Fintype.card ι))) {k k₁ : ℕ} (hk1_pos : 1 ≤ k₁) (hk1_lt : k₁ < k)
    (hk_le : k ≤ Fintype.card ι) (hpos : 0 < hA.eigenvalues₀ ⟨k - k₁, by omega⟩)
    {σ_bound : ℝ} (_hσ : 0 < σ_bound)
    (hdoub : 2 * hA.eigenvalues₀ ⟨k - k₁, by omega⟩ ≤ σ_bound)
    (hout : ∀ j ∉ I_r, σ_bound ≤ |hA.eigenvalues₀ j|) :
    ∀ j ∉ I_r, σ_bound / 4 ≤
      |((hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ +
        hA.eigenvalues₀ ⟨k - k₁, by omega⟩) / 2) - hA.eigenvalues₀ j| := fun j hj ↦ by
  set lamHi := hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩
  set lamLo := hA.eigenvalues₀ ⟨k - k₁, by omega⟩
  have hle_hi : lamLo ≤ lamHi := hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
  have hj_abs := hout j hj
  rcases lt_or_ge (hA.eigenvalues₀ j) 0 with hneg | hnn
  · rw [abs_of_neg hneg] at hj_abs; rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg hnn] at hj_abs
    by_cases hjk : k - k₁ ≤ (j : ℕ)
    · have := hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hjk : ⟨k - k₁, by omega⟩ ≤ j); linarith
    · have := hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega) : j ≤ ⟨k - k₁ - 1, by omega⟩)
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith

/-- Helper (negative outer edge): under `λ_{k+p-k₁} < 0`, `0 < σ_bound`,
`2 * |λ_{k+p-k₁}| ≤ σ_bound`, and `∀ j ∉ I_r, σ_bound ≤ |λ_j|`, every `j ∉ I_r` satisfies
`σ_bound / 4 ≤ |(λ_{k+p-k₁} + λ_{k+p-k₁+1}) / 2 - λ_j|`. -/
theorem abs_outerNeg_sub_eigenvalues₀_ge {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I_r : Finset (Fin (Fintype.card ι))) {k p k₁ : ℕ} (hk1_lt : k₁ < p)
    (hkpk1 : k + p - k₁ < Fintype.card ι) (hneg : hA.eigenvalues₀ ⟨k + p - k₁ - 1, by omega⟩ < 0)
    {σ_bound : ℝ} (_hσ : 0 < σ_bound)
    (hdoub : 2 * |hA.eigenvalues₀ ⟨k + p - k₁ - 1, by omega⟩| ≤ σ_bound)
    (hout : ∀ j ∉ I_r, σ_bound ≤ |hA.eigenvalues₀ j|) :
    ∀ j ∉ I_r, σ_bound / 4 ≤
      |((hA.eigenvalues₀ ⟨k + p - k₁ - 1, by omega⟩ +
        hA.eigenvalues₀ ⟨k + p - k₁, hkpk1⟩) / 2) - hA.eigenvalues₀ j| := fun j hj ↦ by
  set lamHi := hA.eigenvalues₀ ⟨k + p - k₁ - 1, by omega⟩
  set lamLo := hA.eigenvalues₀ ⟨k + p - k₁, hkpk1⟩
  have hle_lo : lamLo ≤ lamHi := hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
  have hdoub' : 2 * (-lamHi) ≤ σ_bound := by rwa [abs_of_neg hneg] at hdoub
  have hj_abs := hout j hj
  rcases le_or_gt 0 (hA.eigenvalues₀ j) with hnn | hj_neg
  · rw [abs_of_nonneg hnn] at hj_abs; rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_neg hj_neg] at hj_abs
    by_cases hjk : (j : ℕ) < k + p - k₁
    · have := hA.eigenvalues₀_antitone
        (Fin.mk_le_mk.mpr (by omega) : j ≤ ⟨k + p - k₁ - 1, by omega⟩); linarith
    · have := hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega) : ⟨k + p - k₁, hkpk1⟩ ≤ j)
      rw [abs_of_nonneg (by linarith)]; linarith

/-- **Lemma 5.3** (`inverse-arxiv.tex`, lines 1008–1010 & 1063–1146):
unconditional spectral-block bound on the inner vertical integral `M₁` at `a₀ = λ_k / 2`,
yielding `4π (|I_r|^2 x / λ_k^2) + 12π ‖E‖ / (λ_k σ_bound)`. -/
theorem vertFirstOrderM_decay_inner_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (E : Matrix ι ι ℝ) (I_r : Finset (Fin (Fintype.card ι)))
    {k : ℕ} (hk1 : 1 ≤ k) (hk_le : k ≤ Fintype.card ι)
    (hsplit : ∀ i : Fin (Fintype.card ι),
      ((i : ℕ) < k → 0 < hA.eigenvalues₀ i) ∧ (k ≤ (i : ℕ) → hA.eigenvalues₀ i < 0))
    {σ_bound T : ℝ} (hσ : 0 < σ_bound) (hT : 0 ≤ T)
    (hout : ∀ j ∉ I_r, σ_bound / 2 ≤ |hA.eigenvalues₀ ⟨k - 1, by omega⟩ / 2 - hA.eigenvalues₀ j|) :
    vertFirstOrderM A E (hA.eigenvalues₀ ⟨k - 1, by omega⟩ / 2) T ≤
      4 * π * ((I_r.card : ℝ) ^ 2 * interactionParam (eigenbasis₀ hA) E I_r /
        (hA.eigenvalues₀ ⟨k - 1, by omega⟩) ^ 2) +
      12 * π * ‖E‖ / (hA.eigenvalues₀ ⟨k - 1, by omega⟩ * σ_bound) := by
  set lamK := hA.eigenvalues₀ ⟨k - 1, by omega⟩
  have hlamK_pos : 0 < lamK := (hsplit ⟨k - 1, by omega⟩).1 (by simp; omega)
  set a₀ := lamK / 2
  have ha₀_pos : 0 < a₀ := by positivity
  have hin : ∀ i ∈ I_r, a₀ ≤ |a₀ - hA.eigenvalues₀ i| := fun i _ ↦ by
    rcases lt_or_ge (i : ℕ) k with hi | hi
    · have := hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega) : i ≤ ⟨k - 1, by omega⟩)
      rw [abs_sub_comm, abs_of_nonneg (by dsimp [a₀]; linarith)]; dsimp [a₀]; linarith
    · have := (hsplit i).2 hi
      rw [abs_of_nonneg (by dsimp [a₀]; linarith)]; dsimp [a₀]; linarith
  have hbase := vertFirstOrderM_block_split_le hA E I_r ha₀_pos.ne' ha₀_pos (by positivity) hT
    hin hout
  have hmax : max a₀ (max a₀ (σ_bound / 2)) * min a₀ (min a₀ (σ_bound / 2)) =
      a₀ * (σ_bound / 2) := by
    rcases le_total a₀ (σ_bound / 2) with h | h
    · rw [max_eq_right h, max_eq_right h, min_eq_left h, min_self, mul_comm]
    · rw [max_eq_left h, max_self, min_eq_right h, min_eq_right h]
  rw [abs_of_pos ha₀_pos, hmax] at hbase
  refine hbase.trans_eq ?_; dsimp only [a₀]; field_simp [hlamK_pos.ne', hσ.ne']; ring

/-- Negative inner vertical block bound (analogous to Lemma 5.3 on `b₀ = λ_{k+1}/2`). -/
theorem vertFirstOrderM_decay_neg_inner_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (E : Matrix ι ι ℝ) (I_r : Finset (Fin (Fintype.card ι)))
    {k : ℕ} (hk_lt : k < Fintype.card ι)
    (hsplit : ∀ i : Fin (Fintype.card ι),
      ((i : ℕ) < k → 0 < hA.eigenvalues₀ i) ∧ (k ≤ (i : ℕ) → hA.eigenvalues₀ i < 0))
    {σ_bound T : ℝ} (hσ : 0 < σ_bound) (hT : 0 ≤ T)
    (hout : ∀ j ∉ I_r, σ_bound / 2 ≤ |hA.eigenvalues₀ ⟨k, hk_lt⟩ / 2 - hA.eigenvalues₀ j|) :
    vertFirstOrderM A E (hA.eigenvalues₀ ⟨k, hk_lt⟩ / 2) T ≤
      4 * π * ((I_r.card : ℝ) ^ 2 * interactionParam (eigenbasis₀ hA) E I_r /
        |hA.eigenvalues₀ ⟨k, hk_lt⟩| ^ 2) +
      12 * π * ‖E‖ / (|hA.eigenvalues₀ ⟨k, hk_lt⟩| * σ_bound) := by
  set lamKp1 := hA.eigenvalues₀ ⟨k, hk_lt⟩
  have hlam_neg : lamKp1 < 0 := (hsplit ⟨k, hk_lt⟩).2 (by simp)
  set b₀ := lamKp1 / 2
  have hb₀_neg : b₀ < 0 := by dsimp [b₀]; linarith
  have hb₀_abs : |b₀| = |lamKp1| / 2 := by
    rw [abs_of_neg hb₀_neg, abs_of_neg hlam_neg]; dsimp [b₀]; ring
  have hin : ∀ i ∈ I_r, |b₀| ≤ |b₀ - hA.eigenvalues₀ i| := fun i _ ↦ by
    rcases lt_or_ge (i : ℕ) k with hi | hi
    · have := (hsplit i).1 hi
      rw [abs_of_neg hb₀_neg, abs_sub_comm, abs_of_nonneg (by linarith)]; dsimp [b₀]; linarith
    · have := hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hi : ⟨k, hk_lt⟩ ≤ i)
      rw [abs_of_neg hb₀_neg, abs_of_nonneg (by dsimp [b₀]; linarith)]; dsimp [b₀]; linarith
  have hbase := vertFirstOrderM_block_split_le hA E I_r hb₀_neg.ne (abs_pos.mpr hb₀_neg.ne)
    (by positivity) hT hin hout
  have hmax : max |b₀| (max |b₀| (σ_bound / 2)) * min |b₀| (min |b₀| (σ_bound / 2)) =
      |b₀| * (σ_bound / 2) := by
    rcases le_total |b₀| (σ_bound / 2) with h | h
    · rw [max_eq_right h, max_eq_right h, min_eq_left h, min_self, mul_comm]
    · rw [max_eq_left h, max_self, min_eq_right h, min_eq_right h]
  rw [hmax, hb₀_abs] at hbase
  refine hbase.trans_eq ?_; field_simp [(abs_pos.mpr hlam_neg.ne).ne', hσ.ne']; ring

/-- Positive-definite specialization of Lemma 5.3 on `I_r = {i | n - r ≤ i}`. -/
theorem vertFirstOrderM_posDef_decay_inner_le [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (E : Matrix ι ι ℝ) {p r : ℕ} (hp1 : 1 ≤ p) (hpr : p ≤ r) (hr_lt : r < Fintype.card ι)
    (hdoub : 2 * hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩ ≤
      hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - r - 1, by omega⟩)
    {T : ℝ} (hT : 0 ≤ T) :
    let n := Fintype.card ι
    let I_r : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ n - r ≤ (i : ℕ))
    vertFirstOrderM A E (hA.isHermitian.minEigenvalue / 2) T ≤
      4 * π * ((r : ℝ) ^ 2 * interactionParam (eigenbasis₀ hA.isHermitian) E I_r /
        hA.isHermitian.minEigenvalue ^ 2) +
      12 * π * ‖E‖ / (hA.isHermitian.minEigenvalue *
        hA.isHermitian.eigenvalues₀ ⟨n - r - 1, by omega⟩) := by
  intro n I_r; have hAh := hA.isHermitian
  have hmin_pos : 0 < hAh.minEigenvalue := hA.minEigenvalue_pos
  have hmin_eq : hAh.minEigenvalue = hAh.eigenvalues₀ ⟨n - 1, by omega⟩ :=
    hAh.minEigenvalue_eq_eigenvalues₀_last
  have hσ_pos : 0 < hAh.eigenvalues₀ ⟨n - r - 1, by omega⟩ :=
    hmin_pos.trans_le (hAh.minEigenvalue_le_eigenvalues₀ _)
  have hout_raw : ∀ j ∉ I_r, hAh.eigenvalues₀ ⟨n - r - 1, by omega⟩ ≤ |hAh.eigenvalues₀ j| :=
    fun j hj ↦ by
      have hj_lt : (j : ℕ) ≤ n - r - 1 := by
        have : ¬ (n - r ≤ (j : ℕ)) := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        omega
      rw [abs_of_pos (hmin_pos.trans_le (hAh.minEigenvalue_le_eigenvalues₀ j))]
      exact hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hj_lt : j ≤ ⟨n - r - 1, by omega⟩)
  have h2a : 2 * |hAh.eigenvalues₀ ⟨n - 1, by omega⟩ / 2| ≤
      hAh.eigenvalues₀ ⟨n - r - 1, by omega⟩ := by
    rw [← hmin_eq, abs_of_pos (div_pos hmin_pos zero_lt_two)]
    linarith [hAh.minEigenvalue_le_eigenvalues₀ ⟨n - p, by omega⟩]
  have hm1 := vertFirstOrderM_decay_inner_le hAh E I_r (by omega) le_rfl
    (fun i ↦ ⟨fun _ ↦ hmin_pos.trans_le (hAh.minEigenvalue_le_eigenvalues₀ i),
      fun hi ↦ absurd hi (by omega)⟩)
    hσ_pos hT (abs_half_sub_eigenvalues₀_ge hAh I_r h2a hout_raw)
  have hcard : I_r.card = r := by
    simpa [I_r] using card_filter_ge_perm n r hr_lt.le (Equiv.refl _)
  rwa [← hmin_eq, hcard] at hm1

/-- **Repaired Lemma 5.4** (`inverse-arxiv.tex`, lines 1011–1013; see
`README.md`, `## Formalization Notes`): for the positive outer vertical edge
`a₁ = (λ_{k-k₁} + λ_{k-k₁+1}) / 2` with `T ≥ δ_{k-k₁} / 2`, the mixed-scale cross terms satisfy
a sharp bound with the `(1 + log(T / (δ_{k-k₁} / 2)))` factor via
`integral_inv_sqrt_prod_three_le_log`. -/
theorem repaired_lemma_M3 {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (E : Matrix ι ι ℝ) (I_r : Finset (Fin (Fintype.card ι)))
    {k k₁ : ℕ} (hk1_pos : 1 ≤ k₁) (hk1_lt : k₁ < k) (hk_le : k ≤ Fintype.card ι)
    (hpos : 0 < hA.eigenvalues₀ ⟨k - k₁, by omega⟩)
    (hgap : 0 < eigGap hA (k - k₁ - 1))
    (σ_bound T : ℝ) (hσ : 0 < σ_bound) (hT : eigGap hA (k - k₁ - 1) / 2 ≤ T)
    (hout : ∀ j ∉ I_r, σ_bound / 4 ≤
      |((hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ +
        hA.eigenvalues₀ ⟨k - k₁, by omega⟩) / 2) - hA.eigenvalues₀ j|) :
    vertFirstOrderM A E
        ((hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ +
          hA.eigenvalues₀ ⟨k - k₁, by omega⟩) / 2) T ≤
      4 * π * ((I_r.card : ℝ) ^ 2 * interactionParam (eigenbasis₀ hA) E I_r /
        (hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ * eigGap hA (k - k₁ - 1))) +
      8 * π * ‖E‖ / (hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ * σ_bound) +
      64 * ‖E‖ / (hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ * σ_bound) *
        (1 + Real.log (T / (eigGap hA (k - k₁ - 1) / 2))) := by
  set lamHi := hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩
  set lamLo := hA.eigenvalues₀ ⟨k - k₁, by omega⟩
  set δ := eigGap hA (k - k₁ - 1); set a₁ := (lamHi + lamLo) / 2
  have hgap_eq : δ = lamHi - lamLo := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ k - k₁)] using
      eigGap_sub_eq hA (m := k - k₁ - 1) (by omega)
  have hlamHi : 0 < lamHi := by linarith
  have ha₁_pos : 0 < a₁ := by dsimp [a₁]; linarith
  have hin : ∀ i ∈ I_r, δ / 2 ≤ |a₁ - hA.eigenvalues₀ i| := fun i _ ↦ by
    rcases lt_or_ge (i : ℕ) (k - k₁) with hi | hi
    · have := hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega) : i ≤ ⟨k - k₁ - 1, by omega⟩)
      rw [abs_sub_comm, abs_of_nonneg (by dsimp [a₁]; linarith [hgap_eq])]; dsimp [a₁]; linarith
    · have := hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hi : ⟨k - k₁, by omega⟩ ≤ i)
      rw [abs_of_nonneg (by dsimp [a₁]; linarith [hgap_eq])]; dsimp [a₁]; linarith
  have hsplit := vertFirstOrderM_split_three_le hA E I_r ha₁_pos.ne' (by positivity)
    (by positivity) (T := T) (by linarith) hin hout
  rw [abs_of_pos ha₁_pos] at hsplit
  have hlog := integral_inv_sqrt_prod_three_le_log ha₁_pos (by positivity : 0 < δ / 2)
    (by positivity : 0 < σ_bound / 4) hT
  have hlog_nn : 0 ≤ 1 + Real.log (T / (δ / 2)) := by
    linarith [Real.log_nonneg ((one_le_div (by positivity)).mpr hT)]
  have hden1 : lamHi * δ / 4 ≤ a₁ * (δ / 2) := by dsimp only [a₁]; nlinarith [hpos, hgap]
  have hden2 : lamHi * σ_bound / 8 ≤ a₁ * (σ_bound / 4) := by dsimp only [a₁]; nlinarith [hpos, hσ]
  have h1 : (I_r.card : ℝ) ^ 2 * interactionParam (eigenbasis₀ hA) E I_r * π / (a₁ * (δ / 2)) ≤
      4 * π * ((I_r.card : ℝ) ^ 2 * interactionParam (eigenbasis₀ hA) E I_r / (lamHi * δ)) :=
    (div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg (sq_nonneg _) (interactionParam_nonneg _ _ _)) Real.pi_pos.le)
      (by positivity) hden1).trans_eq (by ring)
  have h2 : π * ‖E‖ / (a₁ * (σ_bound / 4)) ≤ 8 * π * ‖E‖ / (lamHi * σ_bound) :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hden2).trans_eq (by ring)
  have h3 : 2 * ‖E‖ * ∫ t : ℝ in (-T)..T,
        (Real.sqrt ((t ^ 2 + a₁ ^ 2) * (t ^ 2 + (δ / 2) ^ 2) * (t ^ 2 + (σ_bound / 4) ^ 2)))⁻¹ ≤
      64 * ‖E‖ / (lamHi * σ_bound) * (1 + Real.log (T / (δ / 2))) :=
    calc _ ≤ 2 * ‖E‖ * (4 / (a₁ * (σ_bound / 4)) * (1 + Real.log (T / (δ / 2)))) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ 2 * ‖E‖ * (4 / (lamHi * σ_bound / 8) * (1 + Real.log (T / (δ / 2)))) := by gcongr
      _ = _ := by ring
  linarith

end VerticalBlockBounds

end Papers.arxiv_2510_25571
