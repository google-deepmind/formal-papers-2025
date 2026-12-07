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

public import Papers.arxiv_2510_25571.PCGApplication
public import Papers.arxiv_2510_25571.SpectralDecayRefinement

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Full-Inverse Baseline, Appendix F Examples, and Non-Vacuity Witnesses (`arXiv:2510.25571v1`)

This module formalizes:
1. Diagonal spectral/SVD toolkit (`isHermitian_diagonal`, eigenvalue/singular-value sorting,
   and `truncatedSVD` characterization) and entrywise spectral-norm lower bound (`|M i j| ≤ ‖M‖`).
2. Classical general-matrix full-inverse perturbation bound (Eq. (1), lines
   375–378) under `‖A⁻¹‖ * ‖E‖ < 1`.
3. **Appendix F.1 (lines 1824–1867)**: exact closed form and
   asymptotic divergence `‖(Ã⁻¹)_1 - A_1⁻¹‖ / ‖Ã⁻¹ - A⁻¹‖ → ∞` when small eigengap reordering
   occurs.
4. **Appendix F.2 (lines 1868–1900)**: exact example where
   `‖Ã_1 - A_1‖ = 0` while `‖(Ã⁻¹)_1 - A_1⁻¹‖ = √n → ∞`.

## Source correspondence

- `inverse-arxiv.tex`, lines 375–378 (Eq. (1)),
  1820–1901 (Appendix F, Appendix F.1, Appendix F.2).
-/

public section

open Filter Topology
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2510_25571

/-! ### 1. Diagonal Spectral / SVD Toolkit and Entrywise Norm Bound -/

section DiagonalToolkit

/-- Any matrix entry `M i j` satisfies `|M i j| ≤ ‖M‖` in the spectral (`ℓ₂`-operator) norm. -/
theorem abs_entry_le_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (i j : ι) : |M i j| ≤ ‖M‖ := by
  let e := EuclideanSpace.basisFun ι ℝ
  have h1 : ‖e i‖ = 1 := e.orthonormal.1 i
  have h2 : ‖e j‖ = 1 := e.orthonormal.1 j
  have hinner : ⟪e i, M.toEuclideanLin (e j)⟫_ℝ = M i j := by
    change ⟪e i, (Matrix.toEuclideanCLM (𝕜 := ℝ) M) (e j)⟫_ℝ = M i j
    rw [Matrix.inner_toEuclideanCLM]
    simp [e, dotProduct, Matrix.mulVec]
  calc |M i j|
      = |⟪e i, M.toEuclideanLin (e j)⟫_ℝ| := by rw [hinner]
    _ ≤ ‖e i‖ * ‖M.toEuclideanLin (e j)‖ := abs_real_inner_le_norm _ _
    _ = ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M) (e j)‖ := by rw [h1, one_mul]; rfl
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖e j‖ :=
        (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm (e j)
    _ = ‖M‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, h2, mul_one]

/-- Every real diagonal matrix is symmetric (`IsHermitian`). -/
theorem isHermitian_diagonal {ι : Type*} [DecidableEq ι] (d : ι → ℝ) :
    (Matrix.diagonal d).IsHermitian :=
  Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ rfl

private lemma diagonal_toEuclideanLin_basisFun {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (i : ι) :
    (Matrix.diagonal d).toEuclideanLin (EuclideanSpace.basisFun ι ℝ i) =
      d i • EuclideanSpace.basisFun ι ℝ i := by
  apply WithLp.ofLp_injective 2
  ext j
  change ((Matrix.diagonal d) *ᵥ (EuclideanSpace.basisFun ι ℝ i).ofLp) j = _
  simp only [Matrix.mulVec_diagonal, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.basisFun_apply, PiLp.single_apply]
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- If `σ : Fin n ≃ ι` orders `d : ι → ℝ` antitonically, then `hD.eigenvalues₀ = d ∘ σ`. -/
theorem diagonal_eigenvalues₀_eq_of_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (σ : Fin (Fintype.card ι) ≃ ι) (hanti : Antitone (d ∘ σ)) :
    (isHermitian_diagonal d).eigenvalues₀ = d ∘ σ := by
  let D := Matrix.diagonal d
  let hD := isHermitian_diagonal d
  let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hD
  let w := (EuclideanSpace.basisFun ι ℝ).reindex σ.symm
  have hw : ∀ j : Fin (Fintype.card ι), D.toEuclideanLin (w j) = (d (σ j)) • w j := fun j ↦ by
    simpa [w] using diagonal_toEuclideanLin_basisFun d (σ j)
  exact hS.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace w hanti hw

/-- If `σ : Fin n ≃ ι` sorts `|d|` antitonically, then `(Matrix.diagonal d).singularValue k =`
`|d (σ k)|` for every `k : Fin n`. -/
theorem diagonal_singularValue_eq_of_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (σ : Fin (Fintype.card ι) ≃ ι)
    (hanti : Antitone (fun k : Fin (Fintype.card ι) ↦ |d (σ k)|))
    (k : Fin (Fintype.card ι)) :
    (Matrix.diagonal d).singularValue k = |d (σ k)| := by
  let D := Matrix.diagonal d
  let hD := isHermitian_diagonal d
  let w := (EuclideanSpace.basisFun ι ℝ).reindex σ.symm
  have hadj : LinearMap.adjoint D.toEuclideanLin = D.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hD.eq]
  have heig : ∀ j : Fin (Fintype.card ι),
      (LinearMap.adjoint D.toEuclideanLin ∘ₗ D.toEuclideanLin) (w j) =
        (|d (σ j)| ^ 2 : ℝ) • w j := fun j ↦ by
    have hw : D.toEuclideanLin (w j) = (d (σ j)) • w j := by
      simpa [w] using diagonal_toEuclideanLin_basisFun d (σ j)
    rw [LinearMap.comp_apply, hadj, hw, map_smul, hw, smul_smul, ← sq, sq_abs]
  have hanti2 : Antitone fun j : Fin (Fintype.card ι) ↦ |d (σ j)| ^ 2 := fun _ _ hij ↦
    pow_le_pow_left₀ (abs_nonneg _) (hanti hij) 2
  have hsq := D.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis w hanti2 heig k
  rw [Matrix.singularValue_def]
  exact (sq_eq_sq₀ (D.toEuclideanLin.singularValues_nonneg _) (abs_nonneg _)).mp hsq

/-- For a nonnegative diagonal matrix `D = Matrix.diagonal d` whose values sorted via `σ` are
strictly separated between `p - 1` and `p` by `tol` (`d (σ p) < tol ≤ d (σ i)` for `i < p`),
`D.truncatedSVD p = Matrix.diagonal (fun i ↦ if 0 < d i ∧ tol ≤ d i then d i else 0)`. -/
theorem diagonal_truncatedSVD_eq_of_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (σ : Fin (Fintype.card ι) ≃ ι)
    (hanti : Antitone (d ∘ σ)) {p : ℕ} (hp : p < Fintype.card ι) {tol : ℝ}
    (hlo : ∀ i : Fin (Fintype.card ι), (i : ℕ) < p → tol ≤ d (σ i))
    (hhi : d (σ ⟨p, hp⟩) < tol) :
    (Matrix.diagonal d).truncatedSVD p =
      Matrix.diagonal (fun i ↦ if 0 < d i ∧ tol ≤ d i then d i else 0) := by
  have hanti_abs : Antitone fun k : Fin (Fintype.card ι) ↦ |d (σ k)| := fun i j hij ↦ by
    dsimp only
    rw [abs_of_nonneg (hd (σ i)), abs_of_nonneg (hd (σ j))]
    exact hanti hij
  have hsv (k : Fin (Fintype.card ι)) :
      ((Matrix.diagonal d).toEuclideanLin).singularValues k = d (σ k) := by
    rw [← Matrix.singularValue_def, diagonal_singularValue_eq_of_perm d σ hanti_abs k,
      abs_of_nonneg (hd (σ k))]
  rw [← Matrix.truncSvdTol_eq_truncatedSVD (Matrix.diagonal d)
    (fun i hi ↦ by simpa [hsv ⟨i, hi.trans hp⟩] using hlo ⟨i, hi.trans hp⟩ hi)
    (by simpa [hsv ⟨p, hp⟩] using hhi)]
  exact Matrix.truncSvdTol_diagonal_ofReal hd tol

/-- Specialization of `diagonal_truncatedSVD_eq_of_perm` to `Fin n` and `Equiv.Perm (Fin n)`. -/
theorem diagonal_truncatedSVD_eq_of_finPerm {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (σ : Equiv.Perm (Fin n)) (hanti : Antitone (d ∘ σ)) {p : ℕ} (hp : p < n) {tol : ℝ}
    (hlo : ∀ i : Fin n, (i : ℕ) < p → tol ≤ d (σ i)) (hhi : d (σ ⟨p, hp⟩) < tol) :
    (Matrix.diagonal d).truncatedSVD p =
      Matrix.diagonal (fun i ↦ if 0 < d i ∧ tol ≤ d i then d i else 0) :=
  diagonal_truncatedSVD_eq_of_perm d hd ((finCongr (Fintype.card_fin n)).trans σ)
    (fun _ _ hij ↦ hanti (Fin.mk_le_mk.mpr hij)) (by simpa using hp)
    (fun i hi ↦ hlo (finCongr (Fintype.card_fin n) i) hi)
    (by simpa [finCongr] using hhi)

private lemma diagonal_inv_eq_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hd i]
  · simp [hij]

end DiagonalToolkit

/-! ### 2. Classical General-Matrix Full-Inverse Bound (Eq. (1)) -/

section FullInverseBound

/-- **Classical full-inverse perturbation bound (Eq. (1), lines 375–378)**:
for any invertible matrix `A : Matrix ι ι ℝ` and perturbation `E` with `‖A⁻¹‖ * ‖E‖ < 1`,
`A + E` is invertible and `‖(A + E)⁻¹ - A⁻¹‖ ≤ ‖A⁻¹‖ ^ 2 * ‖E‖ / (1 - ‖A⁻¹‖ * ‖E‖)`. -/
theorem full_inv_perturbation_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A E : Matrix ι ι ℝ} (hA : IsUnit A) (hsmall : ‖A⁻¹‖ * ‖E‖ < 1) :
    IsUnit (A + E) ∧ ‖(A + E)⁻¹ - A⁻¹‖ ≤ ‖A⁻¹‖ ^ 2 * ‖E‖ / (1 - ‖A⁻¹‖ * ‖E‖) := by
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hnorm_pos : 0 < ‖A⁻¹‖ := by
    rw [norm_pos_iff]
    intro h0
    have h1 : (A⁻¹ * A : Matrix ι ι ℝ) = 1 := Matrix.nonsing_inv_mul A hA_det
    rw [h0, Matrix.zero_mul] at h1
    let i₀ : ι := Classical.arbitrary ι
    have h10 := congr_fun (congr_fun h1 i₀) i₀
    simp at h10
  have hinj : Function.Injective (A + E).mulVec := by
    refine (LinearMap.ker_eq_bot (f := (A + E).mulVecLin)).mp
      (LinearMap.ker_eq_bot'.mpr fun x hx ↦ ?_)
    have hx' : (A + E) *ᵥ x = 0 := hx
    let v : EuclideanSpace ℝ ι := WithLp.toLp 2 x
    have hv_zero : (A + E).toEuclideanLin v = 0 := by
      apply WithLp.ofLp_injective 2
      exact hx'
    have hv_norm : ‖v‖ ≤ ‖A⁻¹‖ * ‖A.toEuclideanLin v‖ := by
      have hcomp : A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v := by
        apply WithLp.ofLp_injective 2
        change A⁻¹ *ᵥ (A *ᵥ x) = x
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA_det, Matrix.one_mulVec]
      conv_lhs => rw [← hcomp]
      change ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹) (A.toEuclideanLin v)‖ ≤ _
      exact (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹).le_opNorm _ |>.trans
        (by rw [Matrix.l2_opNorm_toEuclideanCLM])
    have hEv : A.toEuclideanLin v = -(E.toEuclideanLin v) := by
      rw [← sub_eq_zero, sub_neg_eq_add]
      apply WithLp.ofLp_injective 2
      change A *ᵥ x + E *ᵥ x = 0
      rw [← Matrix.add_mulVec]
      exact hx'
    have hAv_le : ‖A.toEuclideanLin v‖ ≤ ‖E‖ * ‖v‖ := by
      rw [hEv, norm_neg]
      change ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) E) v‖ ≤ _
      exact (Matrix.toEuclideanCLM (𝕜 := ℝ) E).le_opNorm v |>.trans
        (by rw [Matrix.l2_opNorm_toEuclideanCLM])
    have hv_le : ‖v‖ ≤ (‖A⁻¹‖ * ‖E‖) * ‖v‖ := by
      calc ‖v‖ ≤ ‖A⁻¹‖ * ‖A.toEuclideanLin v‖ := hv_norm
        _ ≤ ‖A⁻¹‖ * (‖E‖ * ‖v‖) := mul_le_mul_of_nonneg_left hAv_le (norm_nonneg _)
        _ = (‖A⁻¹‖ * ‖E‖) * ‖v‖ := by ring
    have hv0 : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
    have hv_eq0 : v = 0 := norm_eq_zero.mp hv0
    exact congrArg WithLp.ofLp hv_eq0
  have hAE : IsUnit (A + E) := Matrix.mulVec_injective_iff_isUnit.mp hinj
  refine ⟨hAE, ?_⟩
  have hid : (A + E)⁻¹ - A⁻¹ = -((A + E)⁻¹ * E * A⁻¹) := by
    rw [Matrix.inv_sub_inv_eq hA hAE]
    have hsub : A - (A + E) = -E := by abel
    rw [hsub, Matrix.mul_neg, Matrix.neg_mul]
  have hinv_le : ‖(A + E)⁻¹‖ ≤ ‖A⁻¹‖ + ‖(A + E)⁻¹‖ * (‖E‖ * ‖A⁻¹‖) := by
    calc ‖(A + E)⁻¹‖
        = ‖A⁻¹ + ((A + E)⁻¹ - A⁻¹)‖ := by rw [add_sub_cancel]
      _ ≤ ‖A⁻¹‖ + ‖(A + E)⁻¹ - A⁻¹‖ := norm_add_le _ _
      _ = ‖A⁻¹‖ + ‖-((A + E)⁻¹ * E * A⁻¹)‖ := by rw [hid]
      _ = ‖A⁻¹‖ + ‖(A + E)⁻¹ * E * A⁻¹‖ := by rw [norm_neg]
      _ ≤ ‖A⁻¹‖ + ‖(A + E)⁻¹ * E‖ * ‖A⁻¹‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ ‖A⁻¹‖ + (‖(A + E)⁻¹‖ * ‖E‖) * ‖A⁻¹‖ := by gcongr; exact norm_mul_le _ _
      _ = ‖A⁻¹‖ + ‖(A + E)⁻¹‖ * (‖E‖ * ‖A⁻¹‖) := by ring
  have hAE_inv_le : ‖(A + E)⁻¹‖ ≤ ‖A⁻¹‖ / (1 - ‖A⁻¹‖ * ‖E‖) := by
    rw [le_div_iff₀ (sub_pos.mpr hsmall)]
    linarith [hinv_le]
  calc ‖(A + E)⁻¹ - A⁻¹‖
      = ‖(A + E)⁻¹ * E * A⁻¹‖ := by rw [hid, norm_neg]
    _ ≤ ‖(A + E)⁻¹‖ * ‖E‖ * ‖A⁻¹‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (‖A⁻¹‖ / (1 - ‖A⁻¹‖ * ‖E‖)) * ‖E‖ * ‖A⁻¹‖ := by gcongr
    _ = ‖A⁻¹‖ ^ 2 * ‖E‖ / (1 - ‖A⁻¹‖ * ‖E‖) := by ring

end FullInverseBound

/-! ### 3. Appendix F.1 and F.2 Examples -/

section AppendixFExamples

/-- Diagonal entry vector for Appendix F.1:
`A = Diag[(4K+1)√n, 4K√n, n, ..., n]`. -/
noncomputable def swapMatA (n : ℕ) (K : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦
    if (i : ℕ) = 0 then (4 * K + 1) * Real.sqrt n
    else if (i : ℕ) = 1 then 4 * K * Real.sqrt n
    else (n : ℝ)

/-- Perturbation matrix for Appendix F.1:
`E = Diag[√n, 3√n, 0, ..., 0]`. -/
noncomputable def swapMatE (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦
    if (i : ℕ) = 0 then Real.sqrt n
    else if (i : ℕ) = 1 then 3 * Real.sqrt n
    else 0

private def swap01Perm (n : ℕ) (hn : 2 ≤ n) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩

/-- **Appendix F.1 (exact formula, lines 1824–1867)**:
for any `n ≥ 3` and `K ≥ 1` with `4 * K + 3 < √n`, `A = Diag[(4K+1)√n, 4K√n, n, ..., n]` and
`E = Diag[√n, 3√n, 0, ..., 0]` satisfy
`‖((A + E)⁻¹).truncatedSVD 1 - (A⁻¹).truncatedSVD 1‖ = 1 / (4 * K * √n)`,
`‖(A + E)⁻¹ - A⁻¹‖ = 3 / (4 * K * (4 * K + 3) * √n)`, and
`‖((A + E)⁻¹).truncatedSVD 1 - (A⁻¹).truncatedSVD 1‖ / ‖(A + E)⁻¹ - A⁻¹‖ = (4 * K + 3) / 3`. -/
theorem appendixF1_swapping_exact {n : ℕ} (hn : 3 ≤ n) {K : ℝ} (hK : 1 ≤ K)
    (hgap : 4 * K + 3 < Real.sqrt n) :
    let A := swapMatA n K
    let E := swapMatE n
    ‖((A + E)⁻¹).truncatedSVD 1 - (A⁻¹).truncatedSVD 1‖ = 1 / (4 * K * Real.sqrt n) ∧
    ‖(A + E)⁻¹ - A⁻¹‖ = 3 / (4 * K * (4 * K + 3) * Real.sqrt n) ∧
    ‖((A + E)⁻¹).truncatedSVD 1 - (A⁻¹).truncatedSVD 1‖ / ‖(A + E)⁻¹ - A⁻¹‖ =
      (4 * K + 3) / 3 := by
  intro A E
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsn_lt_n : 4 * K * Real.sqrt n < n := by
    calc 4 * K * Real.sqrt n < (4 * K + 3) * Real.sqrt n := by nlinarith
      _ < Real.sqrt n * Real.sqrt n := by nlinarith
      _ = n := Real.mul_self_sqrt hn_pos.le
  have h42_lt_n : (4 * K + 2) * Real.sqrt n < n := by
    calc (4 * K + 2) * Real.sqrt n < (4 * K + 3) * Real.sqrt n := by nlinarith
      _ < Real.sqrt n * Real.sqrt n := by nlinarith
      _ = n := Real.mul_self_sqrt hn_pos.le
  let dA : Fin n → ℝ := fun i ↦
    if (i : ℕ) = 0 then (4 * K + 1) * Real.sqrt n
    else if (i : ℕ) = 1 then 4 * K * Real.sqrt n else (n : ℝ)
  let dAE : Fin n → ℝ := fun i ↦
    if (i : ℕ) = 0 then (4 * K + 2) * Real.sqrt n
    else if (i : ℕ) = 1 then (4 * K + 3) * Real.sqrt n else (n : ℝ)
  have hA_eq : A = Matrix.diagonal dA := rfl
  have hAE_eq : A + E = Matrix.diagonal dAE := by
    ext i j
    simp only [A, E, swapMatA, swapMatE, dAE, Matrix.add_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; split_ifs <;> ring
    · simp [hij]
  let aInv : Fin n → ℝ := fun i ↦
    if (i : ℕ) = 0 then ((4 * K + 1) * Real.sqrt n)⁻¹
    else if (i : ℕ) = 1 then (4 * K * Real.sqrt n)⁻¹ else (n : ℝ)⁻¹
  let aeInv : Fin n → ℝ := fun i ↦
    if (i : ℕ) = 0 then ((4 * K + 2) * Real.sqrt n)⁻¹
    else if (i : ℕ) = 1 then ((4 * K + 3) * Real.sqrt n)⁻¹ else (n : ℝ)⁻¹
  have hAinv_eq : A⁻¹ = Matrix.diagonal aInv := by
    rw [hA_eq, diagonal_inv_eq_of_ne_zero dA (fun i ↦ by dsimp [dA]; split_ifs <;> positivity)]
    congr 1; ext i; dsimp [dA, aInv]; split_ifs <;> rfl
  have hAEinv_eq : (A + E)⁻¹ = Matrix.diagonal aeInv := by
    rw [hAE_eq, diagonal_inv_eq_of_ne_zero dAE (fun i ↦ by dsimp [dAE]; split_ifs <;> positivity)]
    congr 1; ext i; dsimp [dAE, aeInv]; split_ifs <;> rfl
  have haInv_nn : ∀ i, 0 ≤ aInv i := fun i ↦ by dsimp [aInv]; split_ifs <;> positivity
  have haeInv_nn : ∀ i, 0 ≤ aeInv i := fun i ↦ by dsimp [aeInv]; split_ifs <;> positivity
  let σ : Equiv.Perm (Fin n) := swap01Perm n (by omega)
  have hσ0 : σ ⟨0, by omega⟩ = ⟨1, by omega⟩ := Equiv.swap_apply_left _ _
  have hσ1 : σ ⟨1, by omega⟩ = ⟨0, by omega⟩ := Equiv.swap_apply_right _ _
  have hσ2 : ∀ i : Fin n, 2 ≤ (i : ℕ) → σ i = i := fun i hi ↦
    Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (show (i : ℕ) ≠ 0 by omega))
      (Fin.ne_of_val_ne (show (i : ℕ) ≠ 1 by omega))
  have ha_val : ∀ m : Fin n, aInv (σ m) =
      if (m : ℕ) = 0 then (4 * K * Real.sqrt n)⁻¹
      else if (m : ℕ) = 1 then ((4 * K + 1) * Real.sqrt n)⁻¹ else (n : ℝ)⁻¹ := fun m ↦ by
    split_ifs with hm0 hm1
    · have hm : m = ⟨0, by omega⟩ := Fin.ext hm0
      rw [hm, hσ0]; dsimp [aInv]
    · have hm : m = ⟨1, by omega⟩ := Fin.ext hm1
      rw [hm, hσ1]; dsimp [aInv]
    · rw [hσ2 m (by omega)]; dsimp [aInv]; simp [hm0, hm1]
  have hA01 : ((4 * K + 1) * Real.sqrt n)⁻¹ < (4 * K * Real.sqrt n)⁻¹ :=
    inv_strictAnti₀ (by positivity) (by nlinarith)
  have hA1n : (n : ℝ)⁻¹ < ((4 * K + 1) * Real.sqrt n)⁻¹ :=
    inv_strictAnti₀ (by positivity) (by nlinarith)
  have hAE01 : ((4 * K + 3) * Real.sqrt n)⁻¹ < ((4 * K + 2) * Real.sqrt n)⁻¹ :=
    inv_strictAnti₀ (by positivity) (by nlinarith)
  have hAE1n : (n : ℝ)⁻¹ < ((4 * K + 3) * Real.sqrt n)⁻¹ := by
    refine inv_strictAnti₀ (by positivity) ?_
    calc (4 * K + 3) * Real.sqrt n < Real.sqrt n * Real.sqrt n := by nlinarith
      _ = n := Real.mul_self_sqrt hn_pos.le
  have haInv_anti : Antitone (aInv ∘ σ) := fun i j hij ↦ by
    dsimp only [Function.comp_apply]
    rw [ha_val i, ha_val j]
    have : (i : ℕ) ≤ (j : ℕ) := hij
    split_ifs <;> first | omega | linarith [hA01, hA1n]
  have haeInv_anti : Antitone (aeInv ∘ Equiv.refl (Fin n)) := fun i j hij ↦ by
    have hij' : (i : ℕ) ≤ (j : ℕ) := hij
    change aeInv j ≤ aeInv i
    dsimp only [aeInv]
    rcases Nat.lt_trichotomy (i : ℕ) 1 with hi0 | hi1 | hi2 <;>
      rcases Nat.lt_trichotomy (j : ℕ) 1 with hj0 | hj1 | hj2
    · simp only [Nat.lt_one_iff.mp hi0, Nat.lt_one_iff.mp hj0, ↓reduceIte]; rfl
    · simp only [Nat.lt_one_iff.mp hi0, hj1, Nat.one_ne_zero, ↓reduceIte]; exact hAE01.le
    · simp only [Nat.lt_one_iff.mp hi0, show (j : ℕ) ≠ 0 by omega, show (j : ℕ) ≠ 1 by omega,
        ↓reduceIte]
      exact (hAE1n.trans hAE01).le
    · omega
    · simp only [hi1, hj1, Nat.one_ne_zero, ↓reduceIte]; rfl
    · simp only [hi1, show (j : ℕ) ≠ 0 by omega, show (j : ℕ) ≠ 1 by omega,
        Nat.one_ne_zero, ↓reduceIte]
      exact hAE1n.le
    · omega
    · omega
    · simp only [show (i : ℕ) ≠ 0 by omega, show (i : ℕ) ≠ 1 by omega,
        show (j : ℕ) ≠ 0 by omega, show (j : ℕ) ≠ 1 by omega, ↓reduceIte]; rfl
  let tolA : ℝ := (4 * K * Real.sqrt n)⁻¹ / 2 + ((4 * K + 1) * Real.sqrt n)⁻¹ / 2
  have hA1 : (A⁻¹).truncatedSVD 1 =
      Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) = 1 then (4 * K * Real.sqrt n)⁻¹ else 0) := by
    rw [hAinv_eq, diagonal_truncatedSVD_eq_of_finPerm aInv haInv_nn σ haInv_anti
      (by omega : 1 < n) (tol := tolA)]
    · congr 1; ext i; dsimp only [aInv]
      rcases Nat.lt_trichotomy (i : ℕ) 1 with hi0 | hi1 | hi2
      · have hi0' : (i : ℕ) = 0 := Nat.lt_one_iff.mp hi0
        have hfalse : ¬ (0 < ((4 * K + 1) * Real.sqrt n)⁻¹ ∧
            tolA ≤ ((4 * K + 1) * Real.sqrt n)⁻¹) := fun ⟨_, h⟩ ↦ by
          dsimp only [tolA] at h; linarith [hA01]
        simp only [hi0', Nat.zero_ne_one, hfalse, ↓reduceIte]
      · have htrue : 0 < (4 * K * Real.sqrt n)⁻¹ ∧ tolA ≤ (4 * K * Real.sqrt n)⁻¹ :=
          ⟨by positivity, by dsimp only [tolA]; linarith [hA01]⟩
        simp only [hi1, Nat.one_ne_zero, htrue, and_self, ↓reduceIte]
      · have hfalse : ¬ (0 < (n : ℝ)⁻¹ ∧ tolA ≤ (n : ℝ)⁻¹) := fun ⟨_, h⟩ ↦ by
          dsimp only [tolA] at h; linarith [hA01, hA1n]
        simp only [show (i : ℕ) ≠ 0 by omega, show (i : ℕ) ≠ 1 by omega, hfalse, ↓reduceIte]
    · intro i hi
      rw [ha_val i]
      simp only [Nat.lt_one_iff.mp hi, ↓reduceIte]
      dsimp only [tolA]; linarith [hA01]
    · rw [ha_val]; dsimp only [tolA]
      simp only [Nat.one_ne_zero, ↓reduceIte]
      linarith [hA01]
  let tolAE : ℝ := ((4 * K + 2) * Real.sqrt n)⁻¹ / 2 + ((4 * K + 3) * Real.sqrt n)⁻¹ / 2
  have hAE1 : ((A + E)⁻¹).truncatedSVD 1 =
      Matrix.diagonal (fun i : Fin n ↦
        if (i : ℕ) = 0 then ((4 * K + 2) * Real.sqrt n)⁻¹ else 0) := by
    rw [hAEinv_eq, diagonal_truncatedSVD_eq_of_finPerm aeInv haeInv_nn (Equiv.refl _) haeInv_anti
      (by omega : 1 < n) (tol := tolAE)]
    · congr 1; ext i; dsimp only [aeInv]
      rcases Nat.lt_trichotomy (i : ℕ) 1 with hi0 | hi1 | hi2
      · have hi0' : (i : ℕ) = 0 := Nat.lt_one_iff.mp hi0
        have htrue : 0 < ((4 * K + 2) * Real.sqrt n)⁻¹ ∧
            tolAE ≤ ((4 * K + 2) * Real.sqrt n)⁻¹ :=
          ⟨by positivity, by dsimp only [tolAE]; linarith [hAE01]⟩
        simp only [hi0', htrue, and_self, ↓reduceIte]
      · have hfalse : ¬ (0 < ((4 * K + 3) * Real.sqrt n)⁻¹ ∧
            tolAE ≤ ((4 * K + 3) * Real.sqrt n)⁻¹) := fun ⟨_, h⟩ ↦ by
          dsimp only [tolAE] at h; linarith [hAE01]
        simp only [hi1, Nat.one_ne_zero, hfalse, ↓reduceIte]
      · have hfalse : ¬ (0 < (n : ℝ)⁻¹ ∧ tolAE ≤ (n : ℝ)⁻¹) := fun ⟨_, h⟩ ↦ by
          dsimp only [tolAE] at h; linarith [hAE01, hAE1n]
        simp only [show (i : ℕ) ≠ 0 by omega, show (i : ℕ) ≠ 1 by omega, hfalse, ↓reduceIte]
    · intro i hi
      dsimp only [Equiv.refl_apply, aeInv, tolAE]
      simp only [Nat.lt_one_iff.mp hi, ↓reduceIte]
      linarith [hAE01]
    · dsimp only [Equiv.refl_apply, aeInv, tolAE]
      simp only [Nat.one_ne_zero, ↓reduceIte]
      linarith [hAE01]
  have hdiff1 : ((A + E)⁻¹).truncatedSVD 1 - (A⁻¹).truncatedSVD 1 =
      Matrix.diagonal (fun i : Fin n ↦
        if (i : ℕ) = 0 then ((4 * K + 2) * Real.sqrt n)⁻¹
        else if (i : ℕ) = 1 then -(4 * K * Real.sqrt n)⁻¹ else 0) := by
    rw [hAE1, hA1, Matrix.diagonal_sub]
    congr 1; ext i
    by_cases h0 : (i : ℕ) = 0 <;> by_cases h1 : (i : ℕ) = 1 <;>
      simp only [h0, h1, ↓reduceIte] <;> first | omega | simp
  have hnorm1 : ‖((A + E)⁻¹).truncatedSVD 1 - (A⁻¹).truncatedSVD 1‖ =
      1 / (4 * K * Real.sqrt n) := by
    rw [hdiff1, Matrix.l2_opNorm_diagonal]
    have hle : ∀ i : Fin n,
        ‖if (i : ℕ) = 0 then ((4 * K + 2) * Real.sqrt n)⁻¹
          else if (i : ℕ) = 1 then -(4 * K * Real.sqrt n)⁻¹ else 0‖ ≤
          1 / (4 * K * Real.sqrt n) := fun i ↦ by
      split_ifs
      · rw [Real.norm_of_nonneg (by positivity), one_div]
        exact inv_anti₀ (by positivity) (by nlinarith)
      · rw [norm_neg, Real.norm_of_nonneg (by positivity), one_div]
      · rw [norm_zero]; positivity
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr hle) ?_
    have h1 := norm_le_pi_norm (fun i : Fin n ↦
      if (i : ℕ) = 0 then ((4 * K + 2) * Real.sqrt n)⁻¹
      else if (i : ℕ) = 1 then -(4 * K * Real.sqrt n)⁻¹ else 0) ⟨1, by omega⟩
    dsimp only at h1
    simp only [Nat.one_ne_zero, ↓reduceIte, norm_neg] at h1
    rw [Real.norm_of_nonneg (by positivity)] at h1
    simpa only [one_div] using h1
  have hdiff_full : (A + E)⁻¹ - A⁻¹ =
      Matrix.diagonal (fun i : Fin n ↦
        if (i : ℕ) = 0 then -(((4 * K + 1) * (4 * K + 2) * Real.sqrt n)⁻¹)
        else if (i : ℕ) = 1 then -(3 / (4 * K * (4 * K + 3) * Real.sqrt n)) else 0) := by
    rw [hAEinv_eq, hAinv_eq, Matrix.diagonal_sub]
    congr 1; ext i; dsimp [aeInv, aInv]
    rcases Nat.lt_trichotomy (i : ℕ) 1 with hi0 | hi1 | hi2
    · simp only [Nat.lt_one_iff.mp hi0, ↓reduceIte]
      field_simp [hsn_pos.ne']; ring
    · simp only [hi1, Nat.one_ne_zero, ↓reduceIte]
      field_simp [hsn_pos.ne']; ring
    · simp [show (i : ℕ) ≠ 0 by omega, show (i : ℕ) ≠ 1 by omega]
  have hnorm_full : ‖(A + E)⁻¹ - A⁻¹‖ = 3 / (4 * K * (4 * K + 3) * Real.sqrt n) := by
    rw [hdiff_full, Matrix.l2_opNorm_diagonal]
    have hk_ineq : 4 * K * (4 * K + 3) ≤ 3 * ((4 * K + 1) * (4 * K + 2)) := by nlinarith
    have h01 : ((4 * K + 1) * (4 * K + 2) * Real.sqrt n)⁻¹ ≤
        3 / (4 * K * (4 * K + 3) * Real.sqrt n) := by
      rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hk_ineq, hsn_pos]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
      split_ifs
      · rw [norm_neg, Real.norm_of_nonneg (by positivity)]; exact h01
      · rw [norm_neg, Real.norm_of_nonneg (by positivity)]
      · rw [norm_zero]; positivity) ?_
    have h1 := norm_le_pi_norm (fun i : Fin n ↦
      if (i : ℕ) = 0 then -(((4 * K + 1) * (4 * K + 2) * Real.sqrt n)⁻¹)
      else if (i : ℕ) = 1 then -(3 / (4 * K * (4 * K + 3) * Real.sqrt n)) else 0) ⟨1, by omega⟩
    dsimp only at h1
    simp only [Nat.one_ne_zero, ↓reduceIte, norm_neg] at h1
    rw [Real.norm_of_nonneg (by positivity)] at h1
    exact h1
  refine ⟨hnorm1, hnorm_full, ?_⟩
  rw [hnorm1, hnorm_full]
  field_simp [hsn_pos.ne']

/-- **Appendix F.1 asymptotic divergence (lines 1830–1833 & 1863–1866)**:
choosing `K(n) = (n : ℝ) ^ ε` (`0 < ε < 1 / 2`), the ratio
`‖((Ã⁻¹)_1 - A_1⁻¹)‖ / ‖Ã⁻¹ - A⁻¹‖` tends to `+∞` as `n → ∞`. -/
theorem appendixF1_swapping_tendsto {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Tendsto (fun n : ℕ ↦
      let K : ℝ := (n : ℝ) ^ ε
      ‖((swapMatA n K + swapMatE n)⁻¹).truncatedSVD 1 - ((swapMatA n K)⁻¹).truncatedSVD 1‖ /
        ‖(swapMatA n K + swapMatE n)⁻¹ - (swapMatA n K)⁻¹‖)
      atTop atTop := by
  have h12 : (0 : ℝ) < 1 / 2 - ε := by linarith
  have ht_pow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 - ε)) atTop atTop :=
    (tendsto_rpow_atTop h12).comp tendsto_natCast_atTop_atTop
  have ht_K : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε0).comp tendsto_natCast_atTop_atTop
  have ht_rhs : Tendsto (fun n : ℕ ↦ (4 * (n : ℝ) ^ ε + 3) / 3) atTop atTop :=
    ((ht_K.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).atTop_add
      tendsto_const_nhds).atTop_div_const (by norm_num)
  have hev : ∀ᶠ n : ℕ in atTop,
      ‖((swapMatA n ((n : ℝ) ^ ε) + swapMatE n)⁻¹).truncatedSVD 1 -
          ((swapMatA n ((n : ℝ) ^ ε))⁻¹).truncatedSVD 1‖ /
        ‖(swapMatA n ((n : ℝ) ^ ε) + swapMatE n)⁻¹ - (swapMatA n ((n : ℝ) ^ ε))⁻¹‖ =
        (4 * (n : ℝ) ^ ε + 3) / 3 := by
    have hge3 : ∀ᶠ n : ℕ in atTop, 3 ≤ n := eventually_ge_atTop 3
    have hge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) ^ ε :=
      (eventually_ge_atTop 1).mono fun n hn ↦ Real.one_le_rpow (by exact_mod_cast hn) hε0.le
    have hgap : ∀ᶠ n : ℕ in atTop, (7 : ℝ) < (n : ℝ) ^ (1 / 2 - ε) :=
      ht_pow.eventually_gt_atTop 7
    filter_upwards [hge3, hge1, hgap] with n hn hK1 hpow
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hK_pos : 0 < (n : ℝ) ^ ε := by positivity
    have hsqrt_eq : Real.sqrt n = (n : ℝ) ^ (1 / 2 - ε) * (n : ℝ) ^ ε := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; ring_nf
    have h43 : 4 * (n : ℝ) ^ ε + 3 < Real.sqrt n := by
      rw [hsqrt_eq]
      nlinarith
    exact (appendixF1_swapping_exact hn hK1 h43).2.2
  exact ht_rhs.congr' (hev.mono fun _ h ↦ h.symm)

/-- Matrix `A = Diag[n, 1/(2√n), 1/√n, ..., 1/√n]` from Appendix F.2
(lines 1872–1900). -/
noncomputable def directFailMatA (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦
    if (i : ℕ) = 0 then (n : ℝ)
    else if (i : ℕ) = 1 then (2 * Real.sqrt n)⁻¹
    else (Real.sqrt n)⁻¹

/-- Noise matrix `E = Diag[0, 1/(2√n), 1/√n, ..., 1/√n]` from Appendix F.2. -/
noncomputable def directFailMatE (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦
    if (i : ℕ) = 0 then 0
    else if (i : ℕ) = 1 then (2 * Real.sqrt n)⁻¹
    else (Real.sqrt n)⁻¹

/-- **Appendix F.2 (lines 1868–1900)**:
for every `n ≥ 2`, `A = Diag[n, 1/(2√n), 1/√n, ...]` and `E = Diag[0, 1/(2√n), 1/√n, ...]`
satisfy `‖(A + E).truncatedSVD 1 - A.truncatedSVD 1‖ = 0` while
`‖((A + E)⁻¹).truncatedSVD 1 - (A⁻¹).truncatedSVD 1‖ = √n`. -/
theorem appendixF2_direct_vs_inverse_exact {n : ℕ} (hn : 2 ≤ n) :
    let A := directFailMatA n
    let E := directFailMatE n
    ‖(A + E).truncatedSVD 1 - A.truncatedSVD 1‖ = 0 ∧
    ‖((A + E)⁻¹).truncatedSVD 1 - (A⁻¹).truncatedSVD 1‖ = Real.sqrt n := by
  intro A E
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have h2sn_lt_n : 2 / Real.sqrt n < n := by
    have h2n : (2 : ℝ) < (n : ℝ) * Real.sqrt n := by
      have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have h2 : (1 : ℝ) < Real.sqrt n := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
      nlinarith
    exact (div_lt_iff₀ hsn_pos).mpr h2n
  have hsn_inv_lt : (Real.sqrt n)⁻¹ < n := by
    calc (Real.sqrt n)⁻¹ = 1 / Real.sqrt n := (one_div _).symm
      _ < 2 / Real.sqrt n := div_lt_div_of_pos_right (by norm_num) hsn_pos
      _ < n := h2sn_lt_n
  have hinv_half : (2 * Real.sqrt n)⁻¹ < (Real.sqrt n)⁻¹ :=
    inv_strictAnti₀ hsn_pos (by linarith)
  have hsn_lt_2div : (Real.sqrt n)⁻¹ < 2 / Real.sqrt n := by
    rw [← one_div]; exact div_lt_div_of_pos_right (by norm_num) hsn_pos
  let dA : Fin n → ℝ := fun i ↦
    if (i : ℕ) = 0 then (n : ℝ)
    else if (i : ℕ) = 1 then (2 * Real.sqrt n)⁻¹ else (Real.sqrt n)⁻¹
  let dAE : Fin n → ℝ := fun i ↦
    if (i : ℕ) = 0 then (n : ℝ)
    else if (i : ℕ) = 1 then (Real.sqrt n)⁻¹ else 2 / Real.sqrt n
  have hA_eq : A = Matrix.diagonal dA := rfl
  have hAE_eq : A + E = Matrix.diagonal dAE := by
    ext i j
    simp only [A, E, directFailMatA, directFailMatE, dAE, Matrix.add_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      split_ifs <;> · ring_nf
    · simp [hij]
  have hdA_nn : ∀ i, 0 ≤ dA i := fun i ↦ by dsimp [dA]; split_ifs <;> positivity
  have hdAE_nn : ∀ i, 0 ≤ dAE i := fun i ↦ by dsimp [dAE]; split_ifs <;> positivity
  let pA : Equiv.Perm (Fin n) := Equiv.swap ⟨1, by omega⟩ ⟨n - 1, by omega⟩
  have hpA0 : pA ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
      (Fin.ne_of_val_ne (by dsimp; omega))
  have hdA_val : ∀ m : Fin n, dA (pA m) =
      if (m : ℕ) = 0 then (n : ℝ)
      else if (m : ℕ) < n - 1 then (Real.sqrt n)⁻¹ else (2 * Real.sqrt n)⁻¹ := fun m ↦ by
    have hm_lt := m.isLt
    split_ifs with hm0 hmn
    · have hm : m = ⟨0, by omega⟩ := Fin.ext hm0
      rw [hm, hpA0]; dsimp [dA]
    · by_cases hm1 : (m : ℕ) = 1
      · have hm : m = ⟨1, by omega⟩ := Fin.ext hm1
        rw [hm]; dsimp [pA]; rw [Equiv.swap_apply_left]; dsimp [dA]
        simp [show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega]
      · have hne1 : m ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have hne2 : m ≠ ⟨n - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        dsimp [pA]; rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; dsimp [dA]
        simp [hm0, hm1]
    · have hm : m = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hm]; dsimp [pA]; rw [Equiv.swap_apply_right]; dsimp [dA]
  have hdAE_val : ∀ m : Fin n, dAE (pA m) =
      if (m : ℕ) = 0 then (n : ℝ)
      else if (m : ℕ) < n - 1 then 2 / Real.sqrt n else (Real.sqrt n)⁻¹ := fun m ↦ by
    have hm_lt := m.isLt
    split_ifs with hm0 hmn
    · have hm : m = ⟨0, by omega⟩ := Fin.ext hm0
      rw [hm, hpA0]; dsimp [dAE]
    · by_cases hm1 : (m : ℕ) = 1
      · have hm : m = ⟨1, by omega⟩ := Fin.ext hm1
        rw [hm]; dsimp [pA]; rw [Equiv.swap_apply_left]; dsimp [dAE]
        simp [show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega]
      · have hne1 : m ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have hne2 : m ≠ ⟨n - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        dsimp [pA]; rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; dsimp [dAE]
        simp [hm0, hm1]
    · have hm : m = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hm]; dsimp [pA]; rw [Equiv.swap_apply_right]; dsimp [dAE]
  have hantiA : Antitone (dA ∘ pA) := fun i j hij ↦ by
    dsimp only [Function.comp_apply]
    rw [hdA_val i, hdA_val j]
    have : (i : ℕ) ≤ (j : ℕ) := hij
    split_ifs <;> first | omega | linarith [hinv_half, hsn_inv_lt]
  have hantiAE : Antitone (dAE ∘ pA) := fun i j hij ↦ by
    dsimp only [Function.comp_apply]
    rw [hdAE_val i, hdAE_val j]
    have : (i : ℕ) ≤ (j : ℕ) := hij
    split_ifs <;> first | omega | linarith [hsn_lt_2div, h2sn_lt_n]
  let tol0 : ℝ := ((n : ℝ) + 2 / Real.sqrt n) / 2
  have hA1 : A.truncatedSVD 1 =
      Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) = 0 then (n : ℝ) else 0) := by
    rw [hA_eq, diagonal_truncatedSVD_eq_of_finPerm dA hdA_nn pA hantiA (by omega : 1 < n)
      (tol := tol0)]
    · congr 1; ext i; dsimp only [dA]
      rcases Nat.lt_trichotomy (i : ℕ) 1 with hi0 | hi1 | hi2
      · have hi0' : (i : ℕ) = 0 := Nat.lt_one_iff.mp hi0
        have htrue : 0 < (n : ℝ) ∧ tol0 ≤ (n : ℝ) :=
          ⟨hn_pos, by dsimp only [tol0]; linarith [h2sn_lt_n]⟩
        simp only [hi0', htrue, and_self, ↓reduceIte]
      · have hfalse : ¬ (0 < (2 * Real.sqrt n)⁻¹ ∧ tol0 ≤ (2 * Real.sqrt n)⁻¹) :=
          fun ⟨_, h⟩ ↦ by dsimp only [tol0] at h; linarith [hinv_half, hsn_lt_2div, h2sn_lt_n]
        simp only [hi1, Nat.one_ne_zero, hfalse, ↓reduceIte]
      · have hfalse : ¬ (0 < (Real.sqrt n)⁻¹ ∧ tol0 ≤ (Real.sqrt n)⁻¹) := fun ⟨_, h⟩ ↦ by
          dsimp only [tol0] at h; linarith [hsn_lt_2div, h2sn_lt_n]
        simp only [show (i : ℕ) ≠ 0 by omega, show (i : ℕ) ≠ 1 by omega, hfalse, ↓reduceIte]
    · intro i hi
      rw [hdA_val i]
      simp only [Nat.lt_one_iff.mp hi, ↓reduceIte]
      dsimp only [tol0]; linarith [h2sn_lt_n]
    · rw [hdA_val]; dsimp only [tol0]
      simp only [Nat.one_ne_zero, ↓reduceIte]
      split_ifs <;> linarith [hinv_half, hsn_lt_2div, h2sn_lt_n]
  have hAE1 : (A + E).truncatedSVD 1 =
      Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) = 0 then (n : ℝ) else 0) := by
    rw [hAE_eq, diagonal_truncatedSVD_eq_of_finPerm dAE hdAE_nn pA hantiAE (by omega : 1 < n)
      (tol := tol0)]
    · congr 1; ext i; dsimp only [dAE]
      rcases Nat.lt_trichotomy (i : ℕ) 1 with hi0 | hi1 | hi2
      · have hi0' : (i : ℕ) = 0 := Nat.lt_one_iff.mp hi0
        have htrue : 0 < (n : ℝ) ∧ tol0 ≤ (n : ℝ) :=
          ⟨hn_pos, by dsimp only [tol0]; linarith [h2sn_lt_n]⟩
        simp only [hi0', htrue, and_self, ↓reduceIte]
      · have hfalse : ¬ (0 < (Real.sqrt n)⁻¹ ∧ tol0 ≤ (Real.sqrt n)⁻¹) := fun ⟨_, h⟩ ↦ by
          dsimp only [tol0] at h; linarith [hsn_lt_2div, h2sn_lt_n]
        simp only [hi1, Nat.one_ne_zero, hfalse, ↓reduceIte]
      · have hfalse : ¬ (0 < 2 / Real.sqrt n ∧ tol0 ≤ 2 / Real.sqrt n) := fun ⟨_, h⟩ ↦ by
          dsimp only [tol0] at h; linarith [h2sn_lt_n]
        simp only [show (i : ℕ) ≠ 0 by omega, show (i : ℕ) ≠ 1 by omega, hfalse, ↓reduceIte]
    · intro i hi
      rw [hdAE_val i]
      simp only [Nat.lt_one_iff.mp hi, ↓reduceIte]
      dsimp only [tol0]; linarith [h2sn_lt_n]
    · rw [hdAE_val]; dsimp only [tol0]
      simp only [Nat.one_ne_zero, ↓reduceIte]
      split_ifs <;> linarith [hsn_lt_2div, h2sn_lt_n]
  have hnorm_direct : ‖(A + E).truncatedSVD 1 - A.truncatedSVD 1‖ = 0 := by
    rw [hAE1, hA1, sub_self, norm_zero]
  let aInv : Fin n → ℝ := fun i ↦
    if (i : ℕ) = 0 then (n : ℝ)⁻¹
    else if (i : ℕ) = 1 then 2 * Real.sqrt n else Real.sqrt n
  let aeInv : Fin n → ℝ := fun i ↦
    if (i : ℕ) = 0 then (n : ℝ)⁻¹
    else if (i : ℕ) = 1 then Real.sqrt n else Real.sqrt n / 2
  have hAinv_eq : A⁻¹ = Matrix.diagonal aInv := by
    rw [hA_eq, diagonal_inv_eq_of_ne_zero dA (fun i ↦ by dsimp [dA]; split_ifs <;> positivity)]
    congr 1; ext i; dsimp [dA, aInv]; split_ifs <;> simp
  have hAEinv_eq : (A + E)⁻¹ = Matrix.diagonal aeInv := by
    rw [hAE_eq, diagonal_inv_eq_of_ne_zero dAE (fun i ↦ by dsimp [dAE]; split_ifs <;> positivity)]
    congr 1; ext i; dsimp [dAE, aeInv]; split_ifs <;> simp
  have h1_lt_sn : (1 : ℝ) < Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (by omega : 1 < n))
  have hn_inv_le_half : (n : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hn)
  have hn_inv_lt_half_sn : (n : ℝ)⁻¹ < Real.sqrt n / 2 := by linarith
  have hn_inv_lt_sn : (n : ℝ)⁻¹ < Real.sqrt n := by linarith
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let il : Fin n := ⟨n - 1, by omega⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap i1 il * Equiv.swap i0 il
  have haInv_nn : ∀ i, 0 ≤ aInv i := fun i ↦ by dsimp [aInv]; split_ifs <;> positivity
  have haeInv_nn : ∀ i, 0 ≤ aeInv i := fun i ↦ by dsimp [aeInv]; split_ifs <;> positivity
  have hi01 : i0 ≠ i1 := Fin.ne_of_val_ne (by change 0 ≠ 1; omega)
  have hi0l : i0 ≠ il := Fin.ne_of_val_ne (by change 0 ≠ n - 1; omega)
  have hσ0 : σ i0 = i1 := by simp [σ]
  have hσlast : σ il = i0 := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    exact Equiv.swap_apply_of_ne_of_ne hi01 hi0l
  have hσmid : ∀ j : Fin n, 1 ≤ (j : ℕ) → (j : ℕ) < n - 1 → 2 ≤ (σ j : ℕ) := fun j hj1 hj2 ↦ by
    have hj0 : j ≠ i0 := Fin.ne_of_val_ne (by change (j : ℕ) ≠ 0; omega)
    have hjl : j ≠ il := Fin.ne_of_val_ne (by change (j : ℕ) ≠ n - 1; omega)
    have hinner : Equiv.swap i0 il j = j := Equiv.swap_apply_of_ne_of_ne hj0 hjl
    rw [Equiv.Perm.mul_apply, hinner]
    by_cases hj : (j : ℕ) = 1
    · rw [show j = i1 from Fin.ext hj, Equiv.swap_apply_left]; change 2 ≤ n - 1; omega
    · have hj1' : j ≠ i1 := Fin.ne_of_val_ne (by change (j : ℕ) ≠ 1; exact hj)
      rw [Equiv.swap_apply_of_ne_of_ne hj1' hjl]; omega
  have ha_val : ∀ m : Fin n, aInv (σ m) =
      if (m : ℕ) = 0 then 2 * Real.sqrt n
      else if (m : ℕ) < n - 1 then Real.sqrt n else (n : ℝ)⁻¹ := fun m ↦ by
    have hm_lt := m.isLt
    split_ifs with hm0 hmn
    · have hm : m = i0 := Fin.ext hm0
      rw [hm, hσ0]; simp [aInv, i1]
    · have h2 := hσmid m (by omega) hmn
      dsimp [aInv]; simp [show (σ m : ℕ) ≠ 0 by omega, show (σ m : ℕ) ≠ 1 by omega]
    · have hm : m = il := Fin.ext (by change (m : ℕ) = n - 1; omega)
      rw [hm, hσlast]; simp [aInv, i0]
  have hae_val : ∀ m : Fin n, aeInv (σ m) =
      if (m : ℕ) = 0 then Real.sqrt n
      else if (m : ℕ) < n - 1 then Real.sqrt n / 2 else (n : ℝ)⁻¹ := fun m ↦ by
    have hm_lt := m.isLt
    split_ifs with hm0 hmn
    · have hm : m = i0 := Fin.ext hm0
      rw [hm, hσ0]; simp [aeInv, i1]
    · have h2 := hσmid m (by omega) hmn
      dsimp [aeInv]; simp [show (σ m : ℕ) ≠ 0 by omega, show (σ m : ℕ) ≠ 1 by omega]
    · have hm : m = il := Fin.ext (by change (m : ℕ) = n - 1; omega)
      rw [hm, hσlast]; simp [aeInv, i0]
  have haInv_anti : Antitone (aInv ∘ σ) := fun i j hij ↦ by
    dsimp only [Function.comp_apply]
    rw [ha_val i, ha_val j]
    have : (i : ℕ) ≤ (j : ℕ) := hij
    split_ifs <;> first | omega | linarith [hsn_pos, hn_inv_lt_sn]
  have haeInv_anti : Antitone (aeInv ∘ σ) := fun i j hij ↦ by
    dsimp only [Function.comp_apply]
    rw [hae_val i, hae_val j]
    have : (i : ℕ) ≤ (j : ℕ) := hij
    split_ifs <;> first | omega | linarith [hsn_pos, hn_inv_lt_half_sn]
  let tolAinv : ℝ := (2 * Real.sqrt n + Real.sqrt n) / 2
  have hAinv_1 : (A⁻¹).truncatedSVD 1 =
      Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) = 1 then 2 * Real.sqrt n else 0) := by
    rw [hAinv_eq, diagonal_truncatedSVD_eq_of_finPerm aInv haInv_nn σ haInv_anti
      (by omega : 1 < n) (tol := tolAinv)]
    · congr 1; ext i; dsimp only [aInv]
      rcases Nat.lt_trichotomy (i : ℕ) 1 with hi0 | hi1 | hi2
      · have hi0' : (i : ℕ) = 0 := Nat.lt_one_iff.mp hi0
        have hfalse : ¬ (0 < (n : ℝ)⁻¹ ∧ tolAinv ≤ (n : ℝ)⁻¹) := fun ⟨_, h⟩ ↦ by
          dsimp only [tolAinv] at h; linarith [hsn_pos, hn_inv_lt_sn]
        simp only [hi0', Nat.zero_ne_one, hfalse, ↓reduceIte]
      · have htrue : 0 < 2 * Real.sqrt n ∧ tolAinv ≤ 2 * Real.sqrt n :=
          ⟨by positivity, by dsimp only [tolAinv]; linarith [hsn_pos]⟩
        simp only [hi1, Nat.one_ne_zero, htrue, and_self, ↓reduceIte]
      · have hfalse : ¬ (0 < Real.sqrt n ∧ tolAinv ≤ Real.sqrt n) := fun ⟨_, h⟩ ↦ by
          dsimp only [tolAinv] at h; linarith [hsn_pos]
        simp only [show (i : ℕ) ≠ 0 by omega, show (i : ℕ) ≠ 1 by omega, hfalse, ↓reduceIte]
    · intro i hi
      rw [ha_val i]
      simp only [Nat.lt_one_iff.mp hi, ↓reduceIte]
      dsimp only [tolAinv]; linarith [hsn_pos]
    · rw [ha_val]; dsimp only [tolAinv]
      simp only [Nat.one_ne_zero, ↓reduceIte]
      split_ifs <;> linarith [hsn_pos, hn_inv_lt_sn]
  let tolAEinv : ℝ := (Real.sqrt n + Real.sqrt n / 2) / 2
  have hAEinv_1 : ((A + E)⁻¹).truncatedSVD 1 =
      Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) = 1 then Real.sqrt n else 0) := by
    rw [hAEinv_eq, diagonal_truncatedSVD_eq_of_finPerm aeInv haeInv_nn σ haeInv_anti
      (by omega : 1 < n) (tol := tolAEinv)]
    · congr 1; ext i; dsimp only [aeInv]
      rcases Nat.lt_trichotomy (i : ℕ) 1 with hi0 | hi1 | hi2
      · have hi0' : (i : ℕ) = 0 := Nat.lt_one_iff.mp hi0
        have hfalse : ¬ (0 < (n : ℝ)⁻¹ ∧ tolAEinv ≤ (n : ℝ)⁻¹) := fun ⟨_, h⟩ ↦ by
          dsimp only [tolAEinv] at h; linarith [hsn_pos, hn_inv_lt_half_sn]
        simp only [hi0', Nat.zero_ne_one, hfalse, ↓reduceIte]
      · have htrue : 0 < Real.sqrt n ∧ tolAEinv ≤ Real.sqrt n :=
          ⟨hsn_pos, by dsimp only [tolAEinv]; linarith [hsn_pos]⟩
        simp only [hi1, Nat.one_ne_zero, htrue, and_self, ↓reduceIte]
      · have hfalse : ¬ (0 < Real.sqrt n / 2 ∧ tolAEinv ≤ Real.sqrt n / 2) := fun ⟨_, h⟩ ↦ by
          dsimp only [tolAEinv] at h; linarith [hsn_pos]
        simp only [show (i : ℕ) ≠ 0 by omega, show (i : ℕ) ≠ 1 by omega, hfalse, ↓reduceIte]
    · intro i hi
      rw [hae_val i]
      simp only [Nat.lt_one_iff.mp hi, ↓reduceIte]
      dsimp only [tolAEinv]; linarith [hsn_pos]
    · rw [hae_val]; dsimp only [tolAEinv]
      simp only [Nat.one_ne_zero, ↓reduceIte]
      split_ifs <;> linarith [hsn_pos, hn_inv_lt_half_sn]
  have hnorm_inv : ‖((A + E)⁻¹).truncatedSVD 1 - (A⁻¹).truncatedSVD 1‖ = Real.sqrt n := by
    have hdiff : ((A + E)⁻¹).truncatedSVD 1 - (A⁻¹).truncatedSVD 1 =
        Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) = 1 then -Real.sqrt n else 0) := by
      rw [hAEinv_1, hAinv_1, Matrix.diagonal_sub]
      congr 1; ext i; split_ifs with h1 <;> [ring; simp]
    rw [hdiff, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hsn_pos.le).mpr fun i ↦ by
      split_ifs <;> simp [abs_of_pos hsn_pos, hsn_pos.le]) ?_
    have h1 := norm_le_pi_norm
      (fun i : Fin n ↦ if (i : ℕ) = 1 then -Real.sqrt n else 0) ⟨1, by omega⟩
    dsimp only at h1
    simp only [↓reduceIte, norm_neg] at h1
    rw [Real.norm_of_nonneg hsn_pos.le] at h1
    exact h1
  exact ⟨hnorm_direct, hnorm_inv⟩

end AppendixFExamples

end Papers.arxiv_2510_25571
