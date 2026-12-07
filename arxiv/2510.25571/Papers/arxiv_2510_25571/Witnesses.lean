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

public import Papers.arxiv_2510_25571.Examples
public import Papers.arxiv_2510_25571.SymmetricPerturbation

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Non-Vacuity Witnesses and Indefinite Spectral-Gap Separation (`arXiv:2510.25571v1`)

This module provides:
1. Direct `5(...)` summary inequality of Theorem 2.1 from the introduction (`L404–413`).
2. Non-diagonal, non-commuting intended-domain joint non-vacuity witnesses (`n = 4, 6`) for every
   main theorem of the paper (Theorem 2.1, Remark 4.7, Theorem 4.1,
   Theorem 5.2, repaired Theorem 5.1, and repaired Corollary B.1).
3. Formalization of Remark (`inverse-arxiv.tex`, lines 789–791) exhibiting an `n`-parameterized
   indefinite symmetric matrix family where the eigenvalue gaps `δ_{k-k₁}` and `δ_{k+p-k₁}` are
   `Θ(√n)` while the singular-value gap `σ_{n-p} - σ_{n-p+1}` equals `Real.log n`.

## Main declarations

- `posDef_perturbation_bound_five`: introduction `5(...)` corollary of `posDef_perturbation_bound`.
- `witness_posDef_perturbation_bound`, `witness_psd_rankDeficient`,
  `witness_posDef_spectralDecay_perturbation_bound`, `witness_symm_and_spectralDecay`,
  `witness_pcg_convergence`: joint non-vacuity witnesses on non-diagonal, non-commuting matrices.
- `remark_indefinite_gap_separation`: eigenvalue-gap vs singular-value-gap separation (`L789–791`).

## Source correspondence

- `inverse-arxiv.tex`, lines 404–415, 509–517, 784–791,
  974–1000, and 1431–1448.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2510_25571

/-! ### 1. Introduction `5(...)` Corollary and Non-Diagonal Orthogonal Toolkit -/

section IntroAndOrthogonalToolkit

/-- **Introduction form of Theorem 2.1 (`inverse-arxiv.tex`, lines
404–413)**: under `4 * ‖E‖ ≤ min λ_n δ_{n-p}`,
`‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤ 5 * (‖E‖/λ_n² + ‖E‖/(λ_{n-p} δ_{n-p}))`. -/
theorem posDef_perturbation_bound_five {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A E : Matrix ι ι ℝ} (hA : A.PosDef) (hE : E.IsHermitian)
    {p : ℕ} (hp1 : 1 ≤ p) (hp_lt : p < Fintype.card ι)
    (hpert : 4 * ‖E‖ ≤ min hA.isHermitian.minEigenvalue
      (eigGap hA.isHermitian (Fintype.card ι - p - 1))) :
    ‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤
      5 * (‖E‖ / hA.isHermitian.minEigenvalue ^ 2 +
        ‖E‖ / (hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ *
          eigGap hA.isHermitian (Fintype.card ι - p - 1))) := by
  have h := posDef_perturbation_bound hA hE hp1 hp_lt hpert
  have hterm : 4 * ‖E‖ / hA.isHermitian.minEigenvalue ^ 2 ≤
      5 * ‖E‖ / hA.isHermitian.minEigenvalue ^ 2 :=
    div_le_div_of_nonneg_right (by linarith [norm_nonneg E]) (sq_nonneg _)
  have hrhs : 5 * (‖E‖ / hA.isHermitian.minEigenvalue ^ 2 +
      ‖E‖ / (hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ *
        eigGap hA.isHermitian (Fintype.card ι - p - 1))) =
      5 * ‖E‖ / hA.isHermitian.minEigenvalue ^ 2 +
      5 * ‖E‖ / (hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ *
        eigGap hA.isHermitian (Fintype.card ι - p - 1)) := by ring
  linarith

private noncomputable def ortho4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 / 2 else -(1 / 2)

private noncomputable def ortho6 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) < 4 ∧ (j : ℕ) < 4 then (if i = j then 1 / 2 else -(1 / 2))
    else if (i : ℕ) = 4 ∧ (j : ℕ) = 4 then 3 / 5
    else if (i : ℕ) = 4 ∧ (j : ℕ) = 5 then 4 / 5
    else if (i : ℕ) = 5 ∧ (j : ℕ) = 4 then 4 / 5
    else if (i : ℕ) = 5 ∧ (j : ℕ) = 5 then -(3 / 5)
    else 0

private lemma ortho4_isHermitian : ortho4.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [Matrix.transpose_apply, ortho4, Matrix.of_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

private lemma ortho4_transpose_mul_self : ortho4ᵀ * ortho4 = 1 := by
  have ht : ortho4ᵀ = ortho4 := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      ortho4_isHermitian
  rw [ht]
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply, ortho4, Matrix.of_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma ortho6_isHermitian : ortho6.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [Matrix.transpose_apply, ortho6, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma ortho6_transpose_mul_self : ortho6ᵀ * ortho6 = 1 := by
  have ht : ortho6ᵀ = ortho6 := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      ortho6_isHermitian
  rw [ht]
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply, ortho6, Matrix.of_apply, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma orthoConj_isHermitian {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) : (Q * Matrix.diagonal d * Qᵀ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

private lemma orthoConj_l2_opNorm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qᵀ * Q = 1) (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖Q * M * Qᵀ‖ = ‖M‖ := by
  have hQct : Q.toComplexᴴ = (Qᵀ).toComplex := by
    ext i j; simp [Matrix.conjTranspose_apply, Matrix.toComplex_apply]
  let Qu : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨Q.toComplex, by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hQct,
        ← Matrix.toComplex_mul, hQ, Matrix.toComplex_one]⟩
  rw [← Matrix.l2_opNorm_toComplex (Q * M * Qᵀ), ← Matrix.l2_opNorm_toComplex M,
    Matrix.toComplex_mul, Matrix.toComplex_mul, ← hQct]
  change ‖(Qu : Matrix (Fin n) (Fin n) ℂ) * M.toComplex *
      (star Qu : Matrix.unitaryGroup (Fin n) ℂ)‖ = ‖M.toComplex‖
  rw [CStarRing.norm_mul_coe_unitary _ (star Qu), CStarRing.norm_coe_unitary_mul Qu]

private noncomputable def orthoColBasis {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qᵀ * Q = 1) : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  let cols : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ WithLp.toLp 2 (fun i ↦ Q i j)
  have horth : Orthonormal ℝ cols := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    have hdot : ⟪cols j₁, cols j₂⟫_ℝ = (Qᵀ * Q) j₁ j₂ := by
      rw [PiLp.inner_apply]
      simp [cols, Matrix.mul_apply, mul_comm]
    rw [hdot, hQ, Matrix.one_apply, eq_comm]
  let b := basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent (by simp)
  b.toOrthonormalBasis (by rw [coe_basisOfLinearIndependentOfCardEqFinrank]; exact horth)

private lemma orthoColBasis_apply {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qᵀ * Q = 1) (j i : Fin n) : (orthoColBasis hQ j).ofLp i = Q i j := by
  dsimp only [orthoColBasis]
  rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

private lemma orthoConj_mul_eigenvector {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qᵀ * Q = 1) (d : Fin n → ℝ) (j : Fin n) :
    (Q * Matrix.diagonal d * Qᵀ).toEuclideanLin (orthoColBasis hQ j) =
      d j • orthoColBasis hQ j := by
  apply WithLp.ofLp_injective 2
  ext i
  have hmul : (Q * Matrix.diagonal d * Qᵀ) *ᵥ (orthoColBasis hQ j).ofLp =
      (Q * Matrix.diagonal d) *ᵥ (Qᵀ *ᵥ (orthoColBasis hQ j).ofLp) := by
    rw [← Matrix.mulVec_mulVec]
  have hcol : Qᵀ *ᵥ (orthoColBasis hQ j).ofLp = Pi.single j (1 : ℝ) := by
    ext k
    have hkj := (congr_fun (congr_fun hQ k) j).symm
    simp only [Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply] at hkj
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, orthoColBasis_apply,
      Pi.single_apply]
    rw [hkj]
  change ((Q * Matrix.diagonal d * Qᵀ) *ᵥ (orthoColBasis hQ j).ofLp) i =
    d j * (orthoColBasis hQ j).ofLp i
  rw [hmul, hcol, ← Matrix.mulVec_mulVec, Matrix.diagonal_mulVec_single, mul_one,
    Matrix.mulVec_single, orthoColBasis_apply, mul_comm]
  simp

private lemma orthoConj_eigenvalues₀_apply {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qᵀ * Q = 1) {d : Fin n → ℝ} (hanti : Antitone d)
    (i : Fin (Fintype.card (Fin n))) (j : Fin n) (hij : (i : ℕ) = (j : ℕ)) :
    (orthoConj_isHermitian Q d).eigenvalues₀ i = d j := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  have hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr (orthoConj_isHermitian Q d)
  have heq : (orthoConj_isHermitian Q d).eigenvalues₀ = d ∘ e :=
    hS.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace
      ((orthoColBasis hQ).reindex e.symm)
      (fun a b hab ↦ hanti (Fin.mk_le_mk.mpr hab))
      (fun k ↦ by
        rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
        exact orthoConj_mul_eigenvector hQ d (e k))
  have hi := congr_fun heq i
  rw [hi, Function.comp_apply]
  exact congr_arg d (Fin.ext (by simp [e, hij]))

private lemma orthoConj_singularValue_eq_of_perm {n : ℕ} [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) (d : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (hanti : Antitone (fun k : Fin n ↦ |d (σ k)|)) (k : Fin n) :
    (Q * Matrix.diagonal d * Qᵀ).singularValue (k : ℕ) = |d (σ k)| := by
  let A := Q * Matrix.diagonal d * Qᵀ
  have hA := orthoConj_isHermitian Q d
  let w := (orthoColBasis hQ).reindex σ.symm
  have hadj : LinearMap.adjoint A.toEuclideanLin = A.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]
  have heig : ∀ j : Fin n,
      (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) (w j) =
        (|d (σ j)| ^ 2 : ℝ) • w j := fun j ↦ by
    have hAw : A.toEuclideanLin (w j) = d (σ j) • w j := by
      simpa [A, w] using orthoConj_mul_eigenvector hQ d (σ j)
    rw [LinearMap.comp_apply, hadj, hAw, map_smul, hAw, smul_smul, ← sq, sq_abs]
  have hanti2 : Antitone fun j : Fin n ↦ |d (σ j)| ^ 2 :=
    fun _ _ hij ↦ pow_le_pow_left₀ (abs_nonneg _) (hanti hij) 2
  have hsq := A.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis w hanti2 heig k
  rw [Matrix.singularValue_def]
  exact (sq_eq_sq₀ (A.toEuclideanLin.singularValues_nonneg _) (abs_nonneg _)).mp hsq

private lemma orthoConj_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1)
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (Q * Matrix.diagonal d * Qᵀ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (orthoConj_isHermitian Q d) fun x hx ↦ ?_
  have hmul : star x ⬝ᵥ (Q * Matrix.diagonal d * Qᵀ) *ᵥ x =
      (Qᵀ *ᵥ x) ⬝ᵥ (Matrix.diagonal d *ᵥ (Qᵀ *ᵥ x)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, star_trivial,
      ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
  rw [hmul]
  simp only [Matrix.mulVec_diagonal, dotProduct]
  have hQx_ne : Qᵀ *ᵥ x ≠ 0 := by
    intro h0
    apply hx
    calc x = (Q * Qᵀ) *ᵥ x := by rw [mul_eq_one_comm.mpr hQ, Matrix.one_mulVec]
      _ = Q *ᵥ (Qᵀ *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hQx_ne
  have hle := Finset.single_le_sum (f := fun i : Fin n ↦ (Qᵀ *ᵥ x) i * (d i * (Qᵀ *ᵥ x) i))
    (fun i _ ↦ by nlinarith [hd i, mul_self_nonneg ((Qᵀ *ᵥ x) i)]) (Finset.mem_univ i₀)
  exact lt_of_lt_of_le (mul_pos (hd i₀) (mul_self_pos.mpr hi₀)) <| by
    calc d i₀ * ((Qᵀ *ᵥ x) i₀ * (Qᵀ *ᵥ x) i₀)
        = (Qᵀ *ᵥ x) i₀ * (d i₀ * (Qᵀ *ᵥ x) i₀) := by ring
      _ ≤ ∑ i : Fin n, (Qᵀ *ᵥ x) i * (d i * (Qᵀ *ᵥ x) i) := hle

private lemma orthoConj_posSemidef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (_hQ : Qᵀ * Q = 1)
    {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (Q * Matrix.diagonal d * Qᵀ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (orthoConj_isHermitian Q d) fun x ↦ ?_
  have hmul : star x ⬝ᵥ (Q * Matrix.diagonal d * Qᵀ) *ᵥ x =
      (Qᵀ *ᵥ x) ⬝ᵥ (Matrix.diagonal d *ᵥ (Qᵀ *ᵥ x)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, star_trivial,
      ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
  rw [hmul]
  simp only [Matrix.mulVec_diagonal, dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ by nlinarith [hd i, mul_self_nonneg ((Qᵀ *ᵥ x) i)]

private lemma orthoConj_isUnit {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1)
    {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    IsUnit (Q * Matrix.diagonal d * Qᵀ) := by
  have hQQ : Q * Qᵀ = 1 := mul_eq_one_comm.mpr hQ
  have hdetQ : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp ⟨⟨Q, Qᵀ, hQQ, hQ⟩, rfl⟩
  have hdetQt : IsUnit Qᵀ.det := (Matrix.isUnit_iff_isUnit_det Qᵀ).mp ⟨⟨Qᵀ, Q, hQ, hQQ⟩, rfl⟩
  have hdetD : IsUnit (Matrix.diagonal d).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun i _ ↦ hd i
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [Matrix.det_mul, Matrix.det_mul]; exact (hdetQ.mul hdetD).mul hdetQt)

private noncomputable def offDiag01 (n : ℕ) (c : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ ((i : ℕ) = 1 ∧ (j : ℕ) = 0) then c else 0

private lemma offDiag01_isHermitian (n : ℕ) (c : ℝ) : (offDiag01 n c).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [Matrix.transpose_apply, offDiag01, Matrix.of_apply]
  by_cases h1 : ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ ((i : ℕ) = 1 ∧ (j : ℕ) = 0)
  · have h2 : ((j : ℕ) = 0 ∧ (i : ℕ) = 1) ∨ ((j : ℕ) = 1 ∧ (i : ℕ) = 0) := by tauto
    simp [h1, h2]
  · have h2 : ¬ (((j : ℕ) = 0 ∧ (i : ℕ) = 1) ∨ ((j : ℕ) = 1 ∧ (i : ℕ) = 0)) := by tauto
    simp [h1, h2]

private lemma offDiag01_l2_opNorm {n : ℕ} (hn : 2 ≤ n) (c : ℝ) :
    ‖offDiag01 n c‖ = |c| := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c) fun v ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, sq_abs]
    change ‖(offDiag01 n c).toEuclideanLin v‖ ^ 2 ≤ c ^ 2 * ‖v‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := Fin.ne_of_val_ne (by change 0 ≠ 1; omega)
    have hterm : ∀ i : Fin n,
        ‖((offDiag01 n c).toEuclideanLin v).ofLp i‖ ^ 2 ≤
          if i = i0 then c ^ 2 * ‖v.ofLp i1‖ ^ 2
          else if i = i1 then c ^ 2 * ‖v.ofLp i0‖ ^ 2 else 0 := by
      intro i
      rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
      change (∑ j : Fin n, offDiag01 n c i j * v.ofLp j) ^ 2 ≤ _
      by_cases hi0 : i = i0
      · subst hi0
        have hsum : (∑ j : Fin n, offDiag01 n c i0 j * v.ofLp j) = c * v.ofLp i1 := by
          rw [Finset.sum_eq_single i1]
          · simp [offDiag01, i0, i1]
          · intro j _ hj
            have hj1 : (j : ℕ) ≠ 1 := fun h ↦ hj (Fin.ext h)
            simp [offDiag01, i0, hj1]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp [hsum, mul_pow]
      · by_cases hi1 : i = i1
        · subst hi1
          have hsum : (∑ j : Fin n, offDiag01 n c i1 j * v.ofLp j) = c * v.ofLp i0 := by
            rw [Finset.sum_eq_single i0]
            · simp [offDiag01, i0, i1]
            · intro j _ hj
              have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
              simp [offDiag01, i1, hj0]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          simp [hi0, hsum, mul_pow]
        · have hi0' : (i : ℕ) ≠ 0 := fun h ↦ hi0 (Fin.ext h)
          have hi1' : (i : ℕ) ≠ 1 := fun h ↦ hi1 (Fin.ext h)
          have h0 : (∑ j : Fin n, offDiag01 n c i j * v.ofLp j) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by simp [offDiag01, hi0', hi1']
          simp [hi0, hi1, h0]
    calc ∑ i : Fin n, ‖((offDiag01 n c).toEuclideanLin v).ofLp i‖ ^ 2
        ≤ ∑ i : Fin n, (if i = i0 then c ^ 2 * ‖v.ofLp i1‖ ^ 2
            else if i = i1 then c ^ 2 * ‖v.ofLp i0‖ ^ 2 else 0) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = c ^ 2 * ‖v.ofLp i1‖ ^ 2 + c ^ 2 * ‖v.ofLp i0‖ ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
          have h0 : ∑ x ∈ (Finset.univ.erase i0).erase i1,
              (if x = i0 then c ^ 2 * ‖v.ofLp i1‖ ^ 2
                else if x = i1 then c ^ 2 * ‖v.ofLp i0‖ ^ 2 else 0) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hne1 := Finset.ne_of_mem_erase hj
              have hne0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
              simp [hne0, hne1]
          simp only [↓reduceIte, h01.symm, h0, add_zero]
      _ ≤ c ^ 2 * (‖v.ofLp i0‖ ^ 2 + ‖v.ofLp i1‖ ^ 2) := by nlinarith [sq_nonneg c]
      _ ≤ c ^ 2 * ∑ i : Fin n, ‖v.ofLp i‖ ^ 2 := mul_le_mul_of_nonneg_left
          (Finset.add_le_sum (f := fun i : Fin n ↦ ‖v.ofLp i‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i0) (Finset.mem_univ i1) h01) (sq_nonneg c)
  · rw [Matrix.l2_opNorm_toEuclideanCLM]
    simpa [offDiag01] using abs_entry_le_l2_opNorm (offDiag01 n c) ⟨0, by omega⟩ ⟨1, by omega⟩

private lemma orthoConj_offDiag01_isHermitian {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    (Q * offDiag01 n c * Qᵀ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hE0 : (offDiag01 n c)ᵀ = offDiag01 n c := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      offDiag01_isHermitian n c
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hE0, Matrix.mul_assoc]

private lemma orthoConj_offDiag01_nocomm {n : ℕ} (hn : 2 ≤ n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qᵀ * Q = 1) (d : Fin n → ℝ) (hd01 : d ⟨0, by omega⟩ ≠ d ⟨1, by omega⟩)
    {c : ℝ} (hc : c ≠ 0) :
    (Q * Matrix.diagonal d * Qᵀ) * (Q * offDiag01 n c * Qᵀ) ≠
      (Q * offDiag01 n c * Qᵀ) * (Q * Matrix.diagonal d * Qᵀ) := by
  intro h
  let A := Q * Matrix.diagonal d * Qᵀ
  let E := Q * offDiag01 n c * Qᵀ
  have h01 : (Qᵀ * (A * E) * Q) ⟨0, by omega⟩ ⟨1, by omega⟩ =
      (Qᵀ * (E * A) * Q) ⟨0, by omega⟩ ⟨1, by omega⟩ := by rw [h]
  have hl : Qᵀ * (A * E) * Q = Matrix.diagonal d * offDiag01 n c := by
    dsimp only [A, E]
    calc Qᵀ * (Q * Matrix.diagonal d * Qᵀ * (Q * offDiag01 n c * Qᵀ)) * Q
        = (Qᵀ * Q) * Matrix.diagonal d * (Qᵀ * Q) * offDiag01 n c * (Qᵀ * Q) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d * offDiag01 n c := by
          rw [hQ, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
  have hr : Qᵀ * (E * A) * Q = offDiag01 n c * Matrix.diagonal d := by
    dsimp only [A, E]
    calc Qᵀ * (Q * offDiag01 n c * Qᵀ * (Q * Matrix.diagonal d * Qᵀ)) * Q
        = (Qᵀ * Q) * offDiag01 n c * (Qᵀ * Q) * Matrix.diagonal d * (Qᵀ * Q) := by
          simp only [Matrix.mul_assoc]
      _ = offDiag01 n c * Matrix.diagonal d := by
          rw [hQ, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
  rw [hl, hr] at h01
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, offDiag01, Matrix.of_apply,
    one_ne_zero, and_false, and_true, or_false, ↓reduceIte] at h01
  rw [mul_comm c (d ⟨1, by omega⟩)] at h01
  exact hd01 (mul_right_cancel₀ hc h01)

private noncomputable def wD4 : Fin 4 → ℝ := ![10, 6, 2, 1]

private noncomputable def wA4 : Matrix (Fin 4) (Fin 4) ℝ :=
  ortho4 * Matrix.diagonal wD4 * ortho4ᵀ

private noncomputable def wE4 (c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ortho4 * offDiag01 4 c * ortho4ᵀ

private noncomputable def wD4Rank3 : Fin 4 → ℝ := ![10, 6, 1, 0]

private noncomputable def wA4Rank3 : Matrix (Fin 4) (Fin 4) ℝ :=
  ortho4 * Matrix.diagonal wD4Rank3 * ortho4ᵀ

private noncomputable def wE4Rank3 : Matrix (Fin 4) (Fin 4) ℝ :=
  ortho4 * offDiag01 4 (1 / 4) * ortho4ᵀ

private noncomputable def wD6 : Fin 6 → ℝ := ![20, 10, 2, 1, -(3 / 2), -20]

private noncomputable def wA6 : Matrix (Fin 6) (Fin 6) ℝ :=
  ortho6 * Matrix.diagonal wD6 * ortho6ᵀ

private noncomputable def wE6 : Matrix (Fin 6) (Fin 6) ℝ :=
  ortho6 * offDiag01 6 (1 / 8) * ortho6ᵀ

private lemma ortho4_witness_setup {c : ℝ} (hc : 0 < c) :
    ∃ (hA : wA4.PosDef), (wE4 c).IsHermitian ∧
      (∀ (i : Fin (Fintype.card (Fin 4))) (j : Fin 4), (i : ℕ) = (j : ℕ) →
        hA.isHermitian.eigenvalues₀ i = wD4 j) ∧
      ‖wE4 c‖ = c ∧ wE4 c ≠ 0 ∧ wA4 * wE4 c ≠ wE4 c * wA4 ∧
      wA4 ≠ Matrix.diagonal (Matrix.diag wA4) := by
  have hd_pos : ∀ i, 0 < wD4 i := fun i ↦ by fin_cases i <;> norm_num [wD4]
  have hd_anti : Antitone wD4 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [wD4] <;> norm_num
  have hA : wA4.PosDef := orthoConj_posDef ortho4_transpose_mul_self hd_pos
  have hE : (wE4 c).IsHermitian := orthoConj_offDiag01_isHermitian ortho4 c
  have heig : ∀ (i : Fin (Fintype.card (Fin 4))) (j : Fin 4), (i : ℕ) = (j : ℕ) →
      hA.isHermitian.eigenvalues₀ i = wD4 j :=
    orthoConj_eigenvalues₀_apply ortho4_transpose_mul_self hd_anti
  have hnormE : ‖wE4 c‖ = c := by
    dsimp only [wE4]
    rw [orthoConj_l2_opNorm ortho4_transpose_mul_self, offDiag01_l2_opNorm (by decide),
      abs_of_pos hc]
  have hE_ne0 : wE4 c ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnormE; linarith
  have hAE : wA4 * wE4 c ≠ wE4 c * wA4 :=
    orthoConj_offDiag01_nocomm (by decide) ortho4_transpose_mul_self wD4 (by norm_num [wD4]) hc.ne'
  have hA_nondiag : wA4 ≠ Matrix.diagonal (Matrix.diag wA4) := by
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp only [wA4, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 4) ≠ 1),
      Matrix.mul_apply, ortho4, Matrix.of_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_four] at h01
    norm_num [wD4] at h01
  exact ⟨hA, hE, heig, hnormE, hE_ne0, hAE, hA_nondiag⟩

end IntroAndOrthogonalToolkit

/-! ### 2. Concrete Non-Diagonal Joint Non-Vacuity Witnesses (`n = 4, 6`) -/

section NonVacuityWitnesses

/-- Joint intended-domain non-vacuity witness for `posDef_perturbation_bound`: non-diagonal `4 ×
4` SPD matrix
`A = ortho4 * diag(10,6,2,1) * ortho4ᵀ`,
`p = 2`, and non-commuting symmetric `E = ortho4 * offDiag01 4 (1/4) * ortho4ᵀ` (`‖E‖ = 1/4`). -/
theorem witness_posDef_perturbation_bound :
    ∃ (A E : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.PosDef), E.IsHermitian ∧
      A ≠ Matrix.diagonal (Matrix.diag A) ∧
      A * E ≠ E * A ∧
      E ≠ 0 ∧
      4 * ‖E‖ ≤ min hA.isHermitian.minEigenvalue (eigGap hA.isHermitian 1) ∧
      ‖((A + E)⁻¹).truncatedSVD 2 - (A⁻¹).truncatedSVD 2‖ ≤
        4 * ‖E‖ / hA.isHermitian.minEigenvalue ^ 2 +
          5 * ‖E‖ / (hA.isHermitian.eigenvalues₀ 1 * eigGap hA.isHermitian 1) := by
  obtain ⟨hA, hE, heig, hnormE, hE_ne0, hAE_nocomm, hA_nondiag⟩ :=
    ortho4_witness_setup (c := 1 / 4) (by norm_num)
  have hpert : 4 * ‖wE4 (1 / 4)‖ ≤ min hA.isHermitian.minEigenvalue (eigGap hA.isHermitian 1) := by
    rw [hA.isHermitian.minEigenvalue_eq_eigenvalues₀_last, eigGap_of_lt _ (by decide),
      heig _ 3 (by simp), heig _ 1 (by decide), heig _ 2 (by decide), hnormE]
    norm_num [wD4]
  exact ⟨wA4, wE4 (1 / 4), hA, hE, hA_nondiag, hAE_nocomm, hE_ne0, hpert,
    posDef_perturbation_bound hA hE (p := 2) (by decide) (by decide) hpert⟩

/-- Joint intended-domain non-vacuity witness for Remark 4.7
(`psd_rankDeficient_contour_perturbation_bound` and `psd_rankDeficient_pinv_perturbation_bound`):
non-diagonal rank-3 `4 × 4` PSD matrix `A = ortho4 * diag(10, 6, 1, 0) * ortho4ᵀ`, `p = 2`, `r = 3`,
and non-diagonal symmetric `E` (`‖E‖ = 1/4`). -/
theorem witness_psd_rankDeficient :
    ∃ (A E : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.PosSemidef), E.IsHermitian ∧
      ¬ IsUnit A ∧ A.rank = 3 ∧ E ≠ 0 ∧
      0 < eigGap hA.isHermitian 0 ∧
      4 * ‖E‖ ≤ min (hA.isHermitian.eigenvalues₀ 2) (eigGap hA.isHermitian 0) ∧
      (let hAh := hA.isHermitian
       let x₀ := hAh.eigenvalues₀ 2 / 2
       let x₁ := hAh.eigenvalues₀ 1 + eigGap hAh 0 / 2
       ‖cfc (fun s : ℝ ↦ if x₀ < s ∧ s < x₁ then s⁻¹ else 0) (A + E) - A.pinv.truncatedSVD 2‖ ≤
         4 * ‖E‖ / (hAh.eigenvalues₀ 2) ^ 2 +
           5 * ‖E‖ / (hAh.eigenvalues₀ 0 * eigGap hAh 0)) := by
  have hd_nn : ∀ i, 0 ≤ wD4Rank3 i := fun i ↦ by fin_cases i <;> norm_num [wD4Rank3]
  have hd_anti : Antitone wD4Rank3 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [wD4Rank3]; norm_num
  have hA : wA4Rank3.PosSemidef := orthoConj_posSemidef ortho4_transpose_mul_self hd_nn
  have hE : wE4Rank3.IsHermitian := orthoConj_offDiag01_isHermitian ortho4 (1 / 4)
  have heig : ∀ (i : Fin (Fintype.card (Fin 4))) (j : Fin 4), (i : ℕ) = (j : ℕ) →
      hA.isHermitian.eigenvalues₀ i = wD4Rank3 j :=
    orthoConj_eigenvalues₀_apply ortho4_transpose_mul_self hd_anti
  have hrank : wA4Rank3.rank = 3 := by
    have hQQ : ortho4 * ortho4ᵀ = 1 := mul_eq_one_comm.mpr ortho4_transpose_mul_self
    have hdetQ : IsUnit ortho4.det :=
      (Matrix.isUnit_iff_isUnit_det ortho4).mp ⟨⟨ortho4, ortho4ᵀ, hQQ, ortho4_transpose_mul_self⟩,
        rfl⟩
    have hdetQt : IsUnit ortho4ᵀ.det :=
      (Matrix.isUnit_iff_isUnit_det ortho4ᵀ).mp ⟨⟨ortho4ᵀ, ortho4, ortho4_transpose_mul_self, hQQ⟩,
        rfl⟩
    dsimp only [wA4Rank3]
    rw [Matrix.rank_mul_eq_left_of_isUnit_det ortho4ᵀ _ hdetQt,
      Matrix.rank_mul_eq_right_of_isUnit_det ortho4 _ hdetQ, Matrix.rank_diagonal]
    exact (Fintype.card_congr (Equiv.subtypeEquivRight (q := fun i : Fin 4 ↦ (i : ℕ) < 3)
      fun i ↦ by fin_cases i <;> simp [wD4Rank3])).trans (by decide)
  have hnot_unit : ¬ IsUnit wA4Rank3 := fun hu ↦ by
    have hdet : IsUnit wA4Rank3.det := (Matrix.isUnit_iff_isUnit_det wA4Rank3).mp hu
    have hlt : wA4Rank3.rank = 4 := by
      calc wA4Rank3.rank = (1 * wA4Rank3).rank := by rw [Matrix.one_mul]
        _ = (1 : Matrix (Fin 4) (Fin 4) ℝ).rank :=
            Matrix.rank_mul_eq_left_of_isUnit_det wA4Rank3 1 hdet
        _ = 4 := by rw [← Matrix.diagonal_one, Matrix.rank_diagonal]; simp
    omega
  have hnormE : ‖wE4Rank3‖ = 1 / 4 := by
    dsimp only [wE4Rank3]
    rw [orthoConj_l2_opNorm ortho4_transpose_mul_self, offDiag01_l2_opNorm (by decide)]
    norm_num
  have hE_ne0 : wE4Rank3 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnormE; norm_num at hnormE
  have hgap : 0 < eigGap hA.isHermitian 0 := by
    rw [eigGap_of_lt _ (by decide), heig _ 0 (by decide), heig _ 1 (by decide)]
    norm_num [wD4Rank3]
  have hpert : 4 * ‖wE4Rank3‖ ≤ min (hA.isHermitian.eigenvalues₀ 2) (eigGap hA.isHermitian 0) := by
    rw [eigGap_of_lt _ (by decide), heig _ 2 (by decide), heig _ 0 (by decide),
      heig _ 1 (by decide), hnormE]
    norm_num [wD4Rank3]
  have hbound :
      (let hAh := hA.isHermitian
       let x₀ := hAh.eigenvalues₀ 2 / 2
       let x₁ := hAh.eigenvalues₀ 1 + eigGap hAh 0 / 2
       ‖cfc (fun s : ℝ ↦ if x₀ < s ∧ s < x₁ then s⁻¹ else 0)
             (wA4Rank3 + wE4Rank3) - wA4Rank3.pinv.truncatedSVD 2‖ ≤
         4 * ‖wE4Rank3‖ / (hAh.eigenvalues₀ 2) ^ 2 +
           5 * ‖wE4Rank3‖ / (hAh.eigenvalues₀ 0 * eigGap hAh 0)) := by
    have h0 := psd_rankDeficient_pinv_perturbation_bound hA hE hrank (p := 2) (r := 3)
      (by decide) (by decide) (by decide) hgap hpert
    have hi2 : ∀ pf, (⟨3 - 1, pf⟩ : Fin (Fintype.card (Fin 4))) = 2 :=
      fun _ ↦ Fin.ext (show (3 - 1 : ℕ) = ((2 : Fin (Fintype.card (Fin 4))) : ℕ) by simp)
    have hi1 : ∀ pf, (⟨3 - 2, pf⟩ : Fin (Fintype.card (Fin 4))) = 1 :=
      fun _ ↦ Fin.ext (show (3 - 2 : ℕ) = ((1 : Fin (Fintype.card (Fin 4))) : ℕ) by simp)
    have hi0 : ∀ pf, (⟨3 - 2 - 1, pf⟩ : Fin (Fintype.card (Fin 4))) = 0 :=
      fun _ ↦ Fin.ext (show (3 - 2 - 1 : ℕ) = ((0 : Fin (Fintype.card (Fin 4))) : ℕ) by simp)
    rw [hi2 _, hi1 _, hi0 _] at h0
    exact h0
  exact ⟨wA4Rank3, wE4Rank3, hA, hE, hnot_unit, hrank, hE_ne0, hgap, hpert, hbound⟩

/-- Joint intended-domain non-vacuity witness for `posDef_spectralDecay_perturbation_bound`:
non-diagonal `4 × 4` SPD matrix
`A = ortho4 * diag(10, 6, 2, 1) * ortho4ᵀ`,
`p = 1`, `r = 2` (`2 * λ_4 = 2 ≤ 6 = λ_2`), and non-commuting symmetric `E` (`‖E‖ = 1/8`). -/
theorem witness_posDef_spectralDecay_perturbation_bound :
    ∃ (A E : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.PosDef), E.IsHermitian ∧
      E ≠ 0 ∧ A * E ≠ E * A ∧
      2 * hA.isHermitian.eigenvalues₀ 3 ≤ hA.isHermitian.eigenvalues₀ 1 ∧
      4 * ‖E‖ ≤ min hA.isHermitian.minEigenvalue (eigGap hA.isHermitian 2) ∧
      (let I_r : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 ↦ 2 ≤ (i : ℕ))
       let x := interactionParam (eigenbasis₀ hA.isHermitian) E I_r
       ‖((A + E)⁻¹).truncatedSVD 1 - (A⁻¹).truncatedSVD 1‖ ≤
         17 * ‖E‖ / (hA.isHermitian.minEigenvalue * hA.isHermitian.eigenvalues₀ 1) +
         4 * (2 : ℝ) ^ 2 * x / hA.isHermitian.minEigenvalue ^ 2 +
         5 * (2 : ℝ) ^ 2 * x / (hA.isHermitian.eigenvalues₀ 2 * eigGap hA.isHermitian 2)) := by
  obtain ⟨hA, hE, heig, hnormE, hE_ne0, hAE_nocomm, _⟩ :=
    ortho4_witness_setup (c := 1 / 8) (by norm_num)
  have hdoub : 2 * hA.isHermitian.eigenvalues₀ 3 ≤ hA.isHermitian.eigenvalues₀ 1 := by
    rw [heig _ 3 (by decide), heig _ 1 (by decide)]; norm_num [wD4]
  have hpert : 4 * ‖wE4 (1 / 8)‖ ≤ min hA.isHermitian.minEigenvalue (eigGap hA.isHermitian 2) := by
    rw [hA.isHermitian.minEigenvalue_eq_eigenvalues₀_last, eigGap_of_lt _ (by decide),
      heig _ 3 (by simp), heig _ 2 (by decide), heig _ 3 (by decide), hnormE]
    norm_num [wD4]
  exact ⟨wA4, wE4 (1 / 8), hA, hE, hE_ne0, hAE_nocomm, hdoub, hpert,
    posDef_spectralDecay_perturbation_bound hA hE (p := 1) (r := 2) (by decide)
      (by decide) (by decide) hdoub hpert⟩

/-- Joint intended-domain non-vacuity witness for `symm_perturbation_bound` and repaired
`symm_spectral_decay_perturbation_bound`: non-diagonal `6 × 6` indefinite invertible symmetric
matrix
`A = ortho6 * diag(20, 10, 2, 1, -3/2, -20) * ortho6ᵀ` (`k = 4, p = 3, k₁ = 2, r = 4`),
and non-diagonal non-commuting symmetric `E` (`‖E‖ = 1/8`). -/
theorem witness_symm_and_spectralDecay :
    ∃ (A E : Matrix (Fin 6) (Fin 6) ℝ) (hA : A.IsHermitian), IsUnit A ∧ E.IsHermitian ∧
      E ≠ 0 ∧ A * E ≠ E * A ∧
      ‖((A + E)⁻¹).truncatedSVD 3 - (A⁻¹).truncatedSVD 3‖ ≤
        4 * ‖E‖ / (hA.eigenvalues₀ 3) ^ 2 +
        5 * ‖E‖ / (hA.eigenvalues₀ 1 * eigGap hA 1) +
        4 * ‖E‖ / |hA.eigenvalues₀ 4| ^ 2 +
        5 * ‖E‖ / (|hA.eigenvalues₀ 5| * eigGap hA 4) ∧
      ∃ I_r : Finset (Fin 6),
        I_r.card = 4 ∧
        (∀ i : Fin 6, 2 ≤ (i : ℕ) → (i : ℕ) < 5 → i ∈ I_r) ∧
        (∀ j ∉ I_r, A.singularValue 1 ≤ |hA.eigenvalues₀ j|) ∧
        let x := interactionParam (eigenbasis₀ hA) E I_r
        ‖((A + E)⁻¹).truncatedSVD 3 - (A⁻¹).truncatedSVD 3‖ ≤
          34 * ‖E‖ / (A.singularValue 5 * A.singularValue 1) +
          4 * (4 : ℝ) ^ 2 * x / (hA.eigenvalues₀ 3) ^ 2 +
          5 * (4 : ℝ) ^ 2 * x / (hA.eigenvalues₀ 1 * eigGap hA 1) +
          4 * (4 : ℝ) ^ 2 * x / |hA.eigenvalues₀ 4| ^ 2 +
          5 * (4 : ℝ) ^ 2 * x / (|hA.eigenvalues₀ 5| * eigGap hA 4) := by
  have hd_anti : Antitone wD6 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [wD6] <;> norm_num
  have hd_ne0 : ∀ i, wD6 i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [wD6]
  have hA : wA6.IsHermitian := orthoConj_isHermitian ortho6 wD6
  have hunit : IsUnit wA6 := orthoConj_isUnit ortho6_transpose_mul_self hd_ne0
  have hE : wE6.IsHermitian := orthoConj_offDiag01_isHermitian ortho6 (1 / 8)
  have heig : ∀ (i : Fin (Fintype.card (Fin 6))) (j : Fin 6), (i : ℕ) = (j : ℕ) →
      hA.eigenvalues₀ i = wD6 j :=
    orthoConj_eigenvalues₀_apply ortho6_transpose_mul_self hd_anti
  let σp : Equiv.Perm (Fin 6) :=
    Equiv.swap (2 : Fin 6) 3 * Equiv.swap (1 : Fin 6) 2 * Equiv.swap (1 : Fin 6) 5
  have hσ_val : ∀ k : Fin 6, σp k = (![0, 5, 1, 2, 4, 3] : Fin 6 → Fin 6) k := fun k ↦ by
    fin_cases k <;> decide
  let s : Fin 6 → ℝ := ![20, 20, 10, 2, 3 / 2, 1]
  have hs_eq : ∀ k : Fin 6, |wD6 (σp k)| = s k := fun k ↦ by
    rw [hσ_val k]
    fin_cases k <;> norm_num [wD6, s]
  have hanti_abs : Antitone fun k : Fin 6 ↦ |wD6 (σp k)| := fun i j hij ↦ by
    dsimp only; rw [hs_eq i, hs_eq j]
    fin_cases i <;> fin_cases j <;> simp_all [s] <;> norm_num
  have hsv : ∀ k : Fin 6, wA6.singularValue (k : ℕ) = |wD6 (σp k)| :=
    orthoConj_singularValue_eq_of_perm ortho6_transpose_mul_self wD6 σp hanti_abs
  have hsv1 : wA6.singularValue 1 = 20 := (hsv 1).trans ((hs_eq 1).trans (by norm_num [s]))
  have hsv2 : wA6.singularValue 2 = 10 := (hsv 2).trans ((hs_eq 2).trans (by norm_num [s]))
  have hsv3 : wA6.singularValue 3 = 2 := (hsv 3).trans ((hs_eq 3).trans (by norm_num [s]))
  have hsv5 : wA6.singularValue 5 = 1 := (hsv 5).trans ((hs_eq 5).trans (by norm_num [s]))
  have hnormE : ‖wE6‖ = 1 / 8 := by
    dsimp only [wE6]
    rw [orthoConj_l2_opNorm ortho6_transpose_mul_self, offDiag01_l2_opNorm (by decide)]
    norm_num
  have hE_ne0 : wE6 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnormE; norm_num at hnormE
  have hAE_nocomm : wA6 * wE6 ≠ wE6 * wA6 :=
    orthoConj_offDiag01_nocomm (by decide) ortho6_transpose_mul_self wD6 (by norm_num [wD6])
      (by norm_num)
  have hsign : ∀ i : Fin (Fintype.card (Fin 6)), (i : ℕ) < 4 ↔ 0 < hA.eigenvalues₀ i := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j : Fin 6, (i : ℕ) = (j : ℕ) :=
      ⟨⟨i, i.isLt.trans_eq (Fintype.card_fin 6)⟩, rfl⟩
    rw [heig i j hj, hj]
    fin_cases j <;> norm_num [wD6]
  have hwin : ∀ i : Fin (Fintype.card (Fin 6)),
      ((2 ≤ (i : ℕ) ∧ (i : ℕ) < 5) → |hA.eigenvalues₀ i| ≤ wA6.singularValue 3) ∧
      (((i : ℕ) < 2 ∨ 5 ≤ (i : ℕ)) → wA6.singularValue 2 ≤ |hA.eigenvalues₀ i|) := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j : Fin 6, (i : ℕ) = (j : ℕ) :=
      ⟨⟨i, i.isLt.trans_eq (Fintype.card_fin 6)⟩, rfl⟩
    rw [heig i j hj, hj, hsv3, hsv2]
    fin_cases j <;> refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> simp at h <;> norm_num [wD6]
  have hdoub : 2 * wA6.singularValue 3 ≤ wA6.singularValue 1 := by
    rw [hsv3, hsv1]; norm_num
  have hpert1 : 4 * ‖wE6‖ < min (eigGap hA 1) (min (eigGap hA 4) (wA6.singularValue 5)) := by
    rw [eigGap_of_lt _ (by decide), eigGap_of_lt _ (by decide), heig _ 1 (by decide),
      heig _ 2 (by decide), heig _ 4 (by decide), heig _ 5 (by decide), hsv5, hnormE]
    norm_num [wD6]
  have hpert2 : 2 * ‖wE6‖ < wA6.singularValue 2 - wA6.singularValue 3 := by
    rw [hsv2, hsv3, hnormE]; norm_num
  have hsymm :
      ‖((wA6 + wE6)⁻¹).truncatedSVD 3 - (wA6⁻¹).truncatedSVD 3‖ ≤
        4 * ‖wE6‖ / (hA.eigenvalues₀ 3) ^ 2 +
        5 * ‖wE6‖ / (hA.eigenvalues₀ 1 * eigGap hA 1) +
        4 * ‖wE6‖ / |hA.eigenvalues₀ 4| ^ 2 +
        5 * ‖wE6‖ / (|hA.eigenvalues₀ 5| * eigGap hA 4) := by
    have h0 := symm_perturbation_bound hA hunit hE (k := 4) (p := 3) (k₁ := 2) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hsign hwin hpert1 hpert2
    exact h0
  have hspec :
      ∃ I_r : Finset (Fin 6),
        I_r.card = 4 ∧
        (∀ i : Fin 6, 2 ≤ (i : ℕ) → (i : ℕ) < 5 → i ∈ I_r) ∧
        (∀ j ∉ I_r, wA6.singularValue 1 ≤ |hA.eigenvalues₀ j|) ∧
        let x := interactionParam (eigenbasis₀ hA) wE6 I_r
        ‖((wA6 + wE6)⁻¹).truncatedSVD 3 - (wA6⁻¹).truncatedSVD 3‖ ≤
          34 * ‖wE6‖ / (wA6.singularValue 5 * wA6.singularValue 1) +
          4 * (4 : ℝ) ^ 2 * x / (hA.eigenvalues₀ 3) ^ 2 +
          5 * (4 : ℝ) ^ 2 * x / (hA.eigenvalues₀ 1 * eigGap hA 1) +
          4 * (4 : ℝ) ^ 2 * x / |hA.eigenvalues₀ 4| ^ 2 +
          5 * (4 : ℝ) ^ 2 * x / (|hA.eigenvalues₀ 5| * eigGap hA 4) := by
    exact symm_spectral_decay_perturbation_bound hA hunit hE (k := 4) (p := 3) (k₁ := 2) (r := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hsign hwin hdoub hpert1 hpert2
  exact ⟨wA6, wE6, hA, hunit, hE, hE_ne0, hAE_nocomm, hsymm, hspec⟩

/-- Joint intended-domain non-vacuity witness for `pcg_energyNorm_convergence` and
`pcg_euclidean_convergence` (repaired Corollary B.1): non-diagonal `4 × 4` SPD
`A`, `p = 2`, non-commuting symmetric `E` (`‖E‖ = 1/4`), `τ = ‖A‖⁻¹ = 1/10`, `ε = 1/2`, `k = 20`. -/
theorem witness_pcg_convergence :
    ∃ (A E : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.PosDef), E.IsHermitian ∧
      ∃ (b x₀ : EuclideanSpace ℝ (Fin 4)),
      E ≠ 0 ∧ x₀ ≠ A⁻¹.toEuclideanLin b ∧
      4 * ‖E‖ ≤ min hA.isHermitian.minEigenvalue (eigGap hA.isHermitian 1) ∧
      (1 / 10 : ℝ) ≤ ‖A‖⁻¹ ∧
      A.energyNorm (A.pcgIterate (lowRankRegPrecond (A + E) 2 (1 / 10)) b x₀ 20 -
          A⁻¹.toEuclideanLin b) < (1 / 2 : ℝ) * A.energyNorm (x₀ - A⁻¹.toEuclideanLin b) ∧
      ‖A.pcgIterate (lowRankRegPrecond (A + E) 2 (1 / 10)) b x₀ 20 - A⁻¹.toEuclideanLin b‖ <
        (1 / 2 : ℝ) := by
  obtain ⟨hA, hE, heig, hnormE, hE_ne0, _, _⟩ :=
    ortho4_witness_setup (c := 1 / 4) (by norm_num)
  have hmin1 : hA.isHermitian.minEigenvalue = 1 := by
    rw [hA.isHermitian.minEigenvalue_eq_eigenvalues₀_last, heig _ 3 (by simp)]
    norm_num [wD4]
  have hnormA : ‖wA4‖ = 10 := by
    rw [hA.posSemidef.l2_opNorm_eq_maxEigenvalue, hA.isHermitian.maxEigenvalue_def,
      heig _ 0 (by decide)]
    norm_num [wD4]
  have hpert : 4 * ‖wE4 (1 / 4)‖ ≤ min hA.isHermitian.minEigenvalue (eigGap hA.isHermitian 1) := by
    rw [hmin1, eigGap_of_lt _ (by decide), heig _ 1 (by decide), heig _ 2 (by decide), hnormE]
    norm_num [wD4]
  have hτ_le : (1 / 10 : ℝ) ≤ ‖wA4‖⁻¹ := by rw [hnormA]; norm_num
  let b : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 (fun i : Fin 4 ↦ if i = 0 then (1 / 10 : ℝ) else 0)
  let x₀ : EuclideanSpace ℝ (Fin 4) := 0
  have hb_ne0 : b ≠ 0 := fun h0 ↦ by
    have := congr_fun (congrArg WithLp.ofLp h0) 0; norm_num [b] at this
  have hAinv_b : wA4.toEuclideanLin (wA4⁻¹.toEuclideanLin b) = b := by
    apply WithLp.ofLp_injective 2
    change wA4 *ᵥ (wA4⁻¹ *ᵥ b.ofLp) = b.ofLp
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv wA4 ((Matrix.isUnit_iff_isUnit_det wA4).mp hA.isUnit),
      Matrix.one_mulVec]
  have hx₀_ne : x₀ ≠ wA4⁻¹.toEuclideanLin b := fun h0 ↦ by
    rw [← h0, map_zero] at hAinv_b; exact hb_ne0 hAinv_b.symm
  have hK_val : (5 / 4 : ℝ) * (‖wA4‖ / ((1 / 10 : ℝ) * hA.isHermitian.minEigenvalue)) *
      (4 * ‖wE4 (1 / 4)‖ / hA.isHermitian.minEigenvalue ^ 2 +
        5 * ‖wE4 (1 / 4)‖ / (hA.isHermitian.eigenvalues₀ 1 * eigGap hA.isHermitian 1) +
        2 / ‖wA4‖) < 169 := by
    rw [hnormA, hnormE, hmin1, eigGap_of_lt _ (by decide),
      heig 1 1 (by decide), heig _ 1 (by decide), heig _ 2 (by decide)]
    norm_num [wD4]
  have hsqrtK : Real.sqrt ((5 / 4 : ℝ) * (‖wA4‖ / ((1 / 10 : ℝ) * hA.isHermitian.minEigenvalue)) *
      (4 * ‖wE4 (1 / 4)‖ / hA.isHermitian.minEigenvalue ^ 2 +
        5 * ‖wE4 (1 / 4)‖ / (hA.isHermitian.eigenvalues₀ 1 * eigGap hA.isHermitian 1) +
        2 / ‖wA4‖)) < 13 := by
    calc Real.sqrt _ < Real.sqrt (13 ^ 2) := Real.sqrt_lt_sqrt (by
          refine mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (norm_nonneg wA4)
            (mul_nonneg (by norm_num) hA.minEigenvalue_pos.le))) ?_
          have hg : 0 ≤ eigGap hA.isHermitian 1 := eigGap_nonneg _ _
          have hl1 : 0 ≤ hA.isHermitian.eigenvalues₀ 1 :=
            hA.minEigenvalue_pos.le.trans (hA.isHermitian.minEigenvalue_le_eigenvalues₀ _)
          positivity) (by linarith)
      _ = 13 := Real.sqrt_sq (by norm_num)
  have hlog4 : Real.log (2 / (1 / 2 : ℝ)) < 2 := by
    rw [show (2 / (1 / 2 : ℝ) : ℝ) = 4 by norm_num]
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, div_one, Nat.factorial_one, pow_zero, pow_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    have h4 : (4 : ℝ) < Real.exp 2 := by
      have : Nat.factorial 3 = 6 := by decide
      rw [this] at hsum; norm_num at hsum; linarith
    calc Real.log 4 < Real.log (Real.exp 2) := Real.log_lt_log (by norm_num) h4
      _ = 2 := Real.log_exp 2
  have hk_en : (Real.sqrt ((5 / 4 : ℝ) * (‖wA4‖ / ((1 / 10 : ℝ) * hA.isHermitian.minEigenvalue)) *
      (4 * ‖wE4 (1 / 4)‖ / hA.isHermitian.minEigenvalue ^ 2 +
        5 * ‖wE4 (1 / 4)‖ / (hA.isHermitian.eigenvalues₀ 1 * eigGap hA.isHermitian 1) +
        2 / ‖wA4‖)) / 2) * Real.log (2 / (1 / 2 : ℝ)) ≤ ((20 : ℕ) : ℝ) := by
    have hnn := Real.sqrt_nonneg ((5 / 4 : ℝ) *
      (‖wA4‖ / ((1 / 10 : ℝ) * hA.isHermitian.minEigenvalue)) *
      (4 * ‖wE4 (1 / 4)‖ / hA.isHermitian.minEigenvalue ^ 2 +
        5 * ‖wE4 (1 / 4)‖ / (hA.isHermitian.eigenvalues₀ 1 * eigGap hA.isHermitian 1) +
        2 / ‖wA4‖))
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2 / (1 / 2 : ℝ))]
  have hnorm_b : ‖b‖ = 1 / 10 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : (∑ i : Fin 4, ‖b.ofLp i‖ ^ 2) = (1 / 10 : ℝ) ^ 2 := by
      rw [Fin.sum_univ_four]; simp [b]
    rw [hsum, Real.sqrt_sq (by norm_num)]
  have he0_le : wA4.energyNorm (x₀ - wA4⁻¹.toEuclideanLin b) ≤ 1 / 10 := by
    have hAinv_norm : ‖wA4⁻¹‖ = 1 := by
      rw [hA.l2_opNorm_inv_eq_inv_minEigenvalue, hmin1, inv_one]
    have hx_diff : x₀ - wA4⁻¹.toEuclideanLin b = -(wA4⁻¹.toEuclideanLin b) := by simp [x₀]
    rw [hx_diff, Matrix.energyNorm_neg, Matrix.energyNorm_def, RCLike.re_to_real, hAinv_b]
    have hAb : ‖wA4⁻¹.toEuclideanLin b‖ ≤ 1 / 10 := by
      change ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) wA4⁻¹) b‖ ≤ 1 / 10
      calc ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) wA4⁻¹) b‖
          ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) wA4⁻¹‖ * ‖b‖ :=
            (Matrix.toEuclideanCLM (𝕜 := ℝ) wA4⁻¹).le_opNorm b
        _ = 1 / 10 := by rw [Matrix.l2_opNorm_toEuclideanCLM, hAinv_norm, one_mul, hnorm_b]
    calc Real.sqrt ⟪wA4⁻¹.toEuclideanLin b, b⟫_ℝ
        ≤ Real.sqrt (‖wA4⁻¹.toEuclideanLin b‖ * ‖b‖) := Real.sqrt_le_sqrt (real_inner_le_norm _ _)
      _ ≤ Real.sqrt ((1 / 10 : ℝ) * (1 / 10 : ℝ)) := by
          rw [hnorm_b]; exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hAb (by norm_num))
      _ = 1 / 10 := by rw [← sq]; exact Real.sqrt_sq (by norm_num)
  have hk_eucl : (Real.sqrt ((5 / 4 : ℝ) * (‖wA4‖ / ((1 / 10 : ℝ) * hA.isHermitian.minEigenvalue)) *
      (4 * ‖wE4 (1 / 4)‖ / hA.isHermitian.minEigenvalue ^ 2 +
        5 * ‖wE4 (1 / 4)‖ / (hA.isHermitian.eigenvalues₀ 1 * eigGap hA.isHermitian 1) +
        2 / ‖wA4‖)) / 2) *
      Real.log (2 * wA4.energyNorm (x₀ - wA4⁻¹.toEuclideanLin b) /
        ((1 / 2 : ℝ) * Real.sqrt hA.isHermitian.minEigenvalue)) ≤ ((20 : ℕ) : ℝ) := by
    have harg_le : 2 * wA4.energyNorm (x₀ - wA4⁻¹.toEuclideanLin b) /
        ((1 / 2 : ℝ) * Real.sqrt hA.isHermitian.minEigenvalue) ≤ 4 := by
      rw [hmin1, Real.sqrt_one, mul_one]; linarith
    have harg_pos : 0 < 2 * wA4.energyNorm (x₀ - wA4⁻¹.toEuclideanLin b) /
        ((1 / 2 : ℝ) * Real.sqrt hA.isHermitian.minEigenvalue) := by
      have : 0 < wA4.energyNorm (x₀ - wA4⁻¹.toEuclideanLin b) :=
        lt_of_le_of_ne (wA4.energyNorm_nonneg _) fun h0 ↦
          hx₀_ne (sub_eq_zero.mp ((wA4.energyNorm_eq_zero_iff hA).mp h0.symm))
      rw [hmin1, Real.sqrt_one, mul_one]; positivity
    have hlog_lt2 : Real.log (2 * wA4.energyNorm (x₀ - wA4⁻¹.toEuclideanLin b) /
        ((1 / 2 : ℝ) * Real.sqrt hA.isHermitian.minEigenvalue)) < 2 :=
      (Real.log_le_log harg_pos harg_le).trans_lt (by
        rw [show (4 : ℝ) = 2 / (1 / 2 : ℝ) by norm_num]; exact hlog4)
    have hnn := Real.sqrt_nonneg ((5 / 4 : ℝ) *
      (‖wA4‖ / ((1 / 10 : ℝ) * hA.isHermitian.minEigenvalue)) *
      (4 * ‖wE4 (1 / 4)‖ / hA.isHermitian.minEigenvalue ^ 2 +
        5 * ‖wE4 (1 / 4)‖ / (hA.isHermitian.eigenvalues₀ 1 * eigGap hA.isHermitian 1) +
        2 / ‖wA4‖))
    nlinarith
  have hen := (pcg_energyNorm_convergence hA hE (p := 2) (by decide) (by decide) hpert
    (by norm_num) hτ_le b x₀ (by norm_num) (by decide) hk_en).2 hx₀_ne
  have heuc := pcg_euclidean_convergence hA hE (p := 2) (by decide) (by decide) hpert
    (by norm_num) hτ_le b x₀ hx₀_ne (by norm_num) (by decide) hk_eucl
  exact ⟨wA4, wE4 (1 / 4), hA, hE, b, x₀, hE_ne0, hx₀_ne, hpert, hτ_le, hen, heuc⟩

end NonVacuityWitnesses

/-! ### 3. Indefinite Eigenvalue-Gap vs Singular-Value-Gap Separation (Remark, L789–791) -/

section RemarkGapSeparation

/-- **Remark (`inverse-arxiv.tex`, lines 789–791)**: concrete `6 × 6` parameterized indefinite
symmetric matrix family `A_n = Diag[3√n, 2√n, √n, -(√n - 1), -(2√n + log n), -(3√n + 1)]`
(`n ≥ 16`, `k = 3`, `p = 3`, `k₁ = 2`) illustrating that both outer eigenvalue gaps
`δ_{k-k₁} = √n` and `δ_{k+p-k₁} = √n + 1 + log n` are `Ω(√n)`, whereas the singular-value gap
`σ_{n-p} - σ_{n-p+1}` equals `log n`. -/
theorem remark_indefinite_gap_separation {n : ℕ} (hn : 16 ≤ n) :
    let sn := Real.sqrt n
    let ln := Real.log n
    let d : Fin 6 → ℝ := ![3 * sn, 2 * sn, sn, -(sn - 1), -(2 * sn + ln), -(3 * sn + 1)]
    let A := Matrix.diagonal d
    have hA : A.IsHermitian := isHermitian_diagonal d
    eigGap hA 0 = sn ∧
    eigGap hA 3 = sn + 1 + ln ∧
    A.singularValue 2 - A.singularValue 3 = ln := by
  intro sn ln d A hA
  have hsn_ge4 : 4 ≤ sn := by
    calc (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ sn := Real.sqrt_le_sqrt (by norm_num; exact_mod_cast hn)
  have hln_pos : 0 < ln := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hln_lt : ln < sn := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h1 : Real.log (Real.sqrt n) < Real.sqrt n / 2 := by
      have hlt : Real.sqrt n < Real.exp (Real.sqrt n / 2) := by
        have harg : (0 : ℝ) ≤ Real.sqrt n / 2 := by positivity
        have hsum := Real.sum_le_exp_of_nonneg harg 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial_zero, Nat.cast_one, div_one, Nat.factorial_one, pow_zero, pow_one,
          Nat.factorial_two, Nat.cast_ofNat] at hsum
        nlinarith [sq_nonneg (Real.sqrt n / 2 - 1)]
      exact (Real.log_lt_log (Real.sqrt_pos.mpr hn_pos) hlt).trans_eq (Real.log_exp _)
    have hlog_sq : ln = 2 * Real.log (Real.sqrt n) := by
      dsimp only [ln]
      have hlp := Real.log_pow (Real.sqrt n) 2
      rw [Real.sq_sqrt hn_pos.le] at hlp
      rw [hlp]; push_cast; rfl
    linarith
  have hd_anti : Antitone d := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [d] <;> linarith
  have heig : ∀ (i : Fin (Fintype.card (Fin 6))) (j : Fin 6), (i : ℕ) = (j : ℕ) →
      hA.eigenvalues₀ i = d j := by
    intro i j hij
    let e : Fin (Fintype.card (Fin 6)) ≃ Fin 6 := finCongr (Fintype.card_fin 6)
    have heq : hA.eigenvalues₀ = d ∘ e :=
      diagonal_eigenvalues₀_eq_of_perm d e fun a b hab ↦
        hd_anti (Fin.mk_le_mk.mpr (by simpa [e] using hab))
    have hi := congr_fun heq i
    rw [hi, Function.comp_apply]
    exact congr_arg d (Fin.ext (by simp [e, hij]))
  let σp : Equiv.Perm (Fin 6) :=
    Equiv.swap (2 : Fin 6) 4 *
      (Equiv.swap (1 : Fin 6) 3 * Equiv.swap (0 : Fin 6) 1 * Equiv.swap (0 : Fin 6) 5)
  have hσ_val : ∀ k : Fin 6, σp k = (![5, 0, 4, 1, 2, 3] : Fin 6 → Fin 6) k := by
    intro k; fin_cases k <;> decide
  let s : Fin 6 → ℝ := ![3 * sn + 1, 3 * sn, 2 * sn + ln, 2 * sn, sn, sn - 1]
  have hs_eq : ∀ k : Fin 6, |d (σp k)| = s k := fun k ↦ by
    rw [hσ_val k]
    fin_cases k
    · dsimp [d, s]; rw [abs_of_neg (by linarith)]; ring
    · dsimp [d, s]; exact abs_of_pos (by linarith)
    · dsimp [d, s]; rw [abs_of_neg (by linarith)]; ring
    · dsimp [d, s]; exact abs_of_pos (by linarith)
    · dsimp [d, s]; exact abs_of_pos (by linarith)
    · dsimp [d, s]; rw [abs_of_neg (by linarith)]; ring
  have hanti_abs : Antitone fun k : Fin 6 ↦ |d (σp k)| := fun i j hij ↦ by
    dsimp only; rw [hs_eq i, hs_eq j]
    fin_cases i <;> fin_cases j <;> simp_all [s] <;> linarith
  have hsv2 : A.singularValue 2 = 2 * sn + ln := by
    dsimp only [A]
    exact (diagonal_singularValue_eq_of_perm d σp hanti_abs 2).trans ((hs_eq 2).trans rfl)
  have hsv3 : A.singularValue 3 = 2 * sn := by
    dsimp only [A]
    exact (diagonal_singularValue_eq_of_perm d σp hanti_abs 3).trans ((hs_eq 3).trans rfl)
  have hd0 : d 0 = 3 * sn := rfl
  have hd1 : d 1 = 2 * sn := rfl
  have hd3 : d 3 = -(sn - 1) := rfl
  have hd4 : d 4 = -(2 * sn + ln) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [eigGap_of_lt _ (by decide), heig _ 0 (by decide), heig _ 1 (by decide), hd0, hd1]; ring
  · rw [eigGap_of_lt _ (by decide), heig _ 3 (by decide), heig _ 4 (by decide), hd3, hd4]; ring
  · rw [hsv2, hsv3]; ring

end RemarkGapSeparation

end Papers.arxiv_2510_25571
