module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barron Han, Danil Akhtiamov, Reza Ghane,
   Babak Hassibi, "Robust Mean Estimation With Auxiliary Samples", arXiv:2501.18095 (v2),
   https://arxiv.org/abs/2501.18095v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18095.ClosedFormBounds

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Positive-Semidefinite Covariance Norm Duality and Diagonal Shrinkage Bounds

Quadratic variance Gram matrices, Frobenius and Euclidean-operator positive-semidefinite covariance
norm duality inequalities with exact attainment witnesses, and coordinatewise diagonal shrinkage
projection lower bounds with equality characterizations under standard Lean axioms.

## Main declarations

- **Quadratic variance matrix & PSD covariance norm duality**:
  `quadVarMatrix`, `posSemidef_quadVarMatrix`, `posDef_quadVarMatrix`,
  `trace_transpose_mul_self_eq_sum_norm_sq`, `trace_le_sqrt_dim_mul_frobeniusNorm`,
  `trace_smul_one_eq_sqrt_dim_mul_frobeniusNorm`, `trace_mul_le_frobeniusNorm_mul`,
  `trace_mul_smul_self_eq_frobeniusNorm_mul`, `trace_mul_le_spectralNorm_mul_trace`,
  `exists_rankOne_posSemidef_trace_mul_eq_spectralNorm`, `trace_mul_le_trace_mul_spectralNorm`,
  `trace_le_dim_mul_spectralNorm`, `trace_mul_smul_one_eq_trace_mul_spectralNorm`.
- **Diagonal shrinkage lower bound**:
  `diagShrink`, `diagShrinkMean`, `diagShrink_mem_Icc`, `diagShrinkMean_mem_Icc`,
  `diagShrink_sq_le_norm_mulVec_sq`, `one_sub_diagShrink_sq_le_norm_sub_mulVec_sq`,
  `one_sub_diagShrinkMean_sq_le_spectralNorm_sub_one_sq`, `sum_sq_sub_mean_eq`,
  `quadVar_sum_diagShrink_ge`, `quadVar_sum_diagShrink_eq_iff`,
  `eq_smul_one_of_norm_col_and_sub_eq`.

## Source correspondence

- `template_isit25.tex` (`arXiv:2501.18095v2`):
  - `\label{sec:proof}`, `\label{eq: obj_s_i}`:
    PSD Hölder/covariance duality and diagonal shrinkage reduction.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped InnerProductSpace MatrixOrder

namespace Papers.arxiv_2501_18095

private abbrev frobNorm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm S

private abbrev specNorm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm S

private lemma norm_single_zero {d : ℕ} (hd : 0 < d) :
    ‖(EuclideanSpace.single ⟨0, hd⟩ 1 : EuclideanSpace ℝ (Fin d))‖ = 1 :=
  (PiLp.norm_single (p := 2) (β := fun _ : Fin d ↦ ℝ) ⟨0, hd⟩ (1 : ℝ)).trans norm_one

open scoped Matrix.Norms.L2Operator in
private lemma norm_toEuclideanLin_le_specNorm {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖K.toEuclideanLin x‖ ≤ specNorm K * ‖x‖ := by
  exact K.toEuclideanLin.toContinuousLinearMap.le_opNorm x |>.trans_eq
    (by rw [specNorm, Matrix.l2_opNorm_def]; rfl)


/-! ### 4. Quadratic Variance Matrix and PSD Covariance Norm Duality -/

/-- Homoscedastic variance Gram matrix `n⁻¹ • (Aᵀ * A) + N⁻¹ • ((1 - A)ᵀ * (1 - A))`. -/
def quadVarMatrix {d : ℕ} (n N : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (n : ℝ)⁻¹ • (Aᵀ * A) + (N : ℝ)⁻¹ • ((1 - A)ᵀ * (1 - A))

/-- Definitional expansion of `quadVarMatrix`. -/
theorem quadVarMatrix_def {d : ℕ} (n N : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) :
    quadVarMatrix n N A = (n : ℝ)⁻¹ • (Aᵀ * A) + (N : ℝ)⁻¹ • ((1 - A)ᵀ * (1 - A)) := rfl

section QuadVarAndNormDuality

private lemma posSemidef_transpose_mul_self {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    (Bᵀ * B).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self B

/-- `quadVarMatrix n N A` is positive semidefinite for all `n, N : ℕ` and `A`. -/
theorem posSemidef_quadVarMatrix {d : ℕ} (n N : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) :
    (quadVarMatrix n N A).PosSemidef :=
  ((posSemidef_transpose_mul_self A).smul (inv_nonneg.mpr (Nat.cast_nonneg n))).add
    ((posSemidef_transpose_mul_self (1 - A)).smul (inv_nonneg.mpr (Nat.cast_nonneg N)))

/-- For `0 < n` and `0 < N`, `quadVarMatrix n N A` is strictly positive definite for every `A`. -/
theorem posDef_quadVarMatrix {d : ℕ} {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (A : Matrix (Fin d) (Fin d) ℝ) : (quadVarMatrix n N A).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(posSemidef_quadVarMatrix n N A).isHermitian, fun x hx ↦ ?_⟩
  have hn' : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  have hN' : 0 < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  have hgram (B : Matrix (Fin d) (Fin d) ℝ) :
      star x ⬝ᵥ ((Bᵀ * B) *ᵥ x) = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hquad : star x ⬝ᵥ (quadVarMatrix n N A *ᵥ x) =
      (n : ℝ)⁻¹ * ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) +
        (N : ℝ)⁻¹ * (((1 - A) *ᵥ x) ⬝ᵥ ((1 - A) *ᵥ x)) := by
    rw [quadVarMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul, hgram A, hgram (1 - A), smul_eq_mul,
      smul_eq_mul]
  rw [hquad]
  have hnn (v : Fin d → ℝ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  have hpos_of_ne {v : Fin d → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  by_cases hAx : A *ᵥ x = 0
  · have h1Ax : (1 - A) *ᵥ x ≠ 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hAx, sub_zero]; exact hx
    exact add_pos_of_nonneg_of_pos (mul_nonneg hn'.le (hnn _)) (mul_pos hN' (hpos_of_ne h1Ax))
  · exact add_pos_of_pos_of_nonneg (mul_pos hn' (hpos_of_ne hAx)) (mul_nonneg hN'.le (hnn _))

private lemma frobNorm_one (d : ℕ) : frobNorm (1 : Matrix (Fin d) (Fin d) ℝ) = Real.sqrt d := by
  open scoped Matrix.Norms.Frobenius in
  change ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ = Real.sqrt d
  have hsq : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ^ 2 = (d : ℝ) := by
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.transpose_one,
      Matrix.one_mul, Matrix.trace_one, Fintype.card_fin]
  rw [← Real.sqrt_sq (norm_nonneg (1 : Matrix (Fin d) (Fin d) ℝ)), hsq]

private lemma specNorm_one {d : ℕ} (hd : 0 < d) :
    specNorm (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  open scoped Matrix.Norms.L2Operator in
  change ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ = 1
  refine le_antisymm Matrix.l2_opNorm_one_le ?_
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := norm_single_zero hd
  have h := (1 : Matrix (Fin d) (Fin d) ℝ).l2_opNorm_mulVec e₀
  have heq : ((EuclideanSpace.equiv (Fin d) ℝ).symm <|
      (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ e₀) = e₀ := by
    ext i; simp [Matrix.one_mulVec]
  rw [heq, he₀, mul_one] at h
  exact h

/-- The trace of `Bᵀ * B` equals the sum of squared Euclidean column norms
`∑ i, ‖B.toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2`. -/
theorem trace_transpose_mul_self_eq_sum_norm_sq {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    (Bᵀ * B).trace = ∑ i : Fin d, ‖B.toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2 := by
  have hcol (i : Fin d) :
      ‖B.toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2 = (Bᵀ * B) i i := by
    rw [EuclideanSpace.real_norm_sq_eq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (B.toEuclideanLin (EuclideanSpace.single i 1)) k = B k i := by
      simp [Matrix.toEuclideanLin, Matrix.mulVec_single]
    rw [hk, Matrix.transpose_apply, sq]
  simp only [Matrix.trace, Matrix.diag_apply, hcol]

/-- **Frobenius covariance duality**: for positive-semidefinite `M` and arbitrary `S₁`,
`(M * S₁).trace ≤ ‖M‖_F * ‖S₁‖_F`. -/
theorem trace_mul_le_frobeniusNorm_mul {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (S₁ : Matrix (Fin d) (Fin d) ℝ) :
    (M * S₁).trace ≤
      @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm M *
        @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm S₁ := by
  open scoped Matrix.Norms.Frobenius in
  have hinn : ⟪M, S₁⟫_ℝ = (M * S₁).trace := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hM.isHermitian.eq]
  rw [← hinn]
  exact real_inner_le_norm M S₁

/-- Equality in `trace_mul_le_frobeniusNorm_mul` at the aligned covariance `(t / ‖M‖_F) • M` for
`M.PosSemidef`, `M ≠ 0`, and `0 ≤ t`. -/
theorem trace_mul_smul_self_eq_frobeniusNorm_mul {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (hne : M ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    let mNorm :=
      @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm M
    let S₁ := (t / mNorm) • M
    S₁.PosSemidef ∧
      @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm S₁ = t ∧
      (M * S₁).trace = mNorm * t := by
  open scoped Matrix.Norms.Frobenius in
  change ((t / ‖M‖) • M).PosSemidef ∧ ‖(t / ‖M‖) • M‖ = t ∧ (M * ((t / ‖M‖) • M)).trace = ‖M‖ * t
  have hm_pos : 0 < ‖M‖ := norm_pos_iff.mpr hne
  have hMT : Mᵀ = M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  refine ⟨hM.smul (div_nonneg ht hm_pos.le), ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht hm_pos.le),
      div_mul_cancel₀ t hm_pos.ne']
  · have htr : (M * M).trace = ‖M‖ ^ 2 := by
      rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, hMT]
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, htr]
    field_simp [hm_pos.ne']

/-- **Frobenius trace bound**: `S₁.trace ≤ √d * ‖S₁‖_F`. -/
theorem trace_le_sqrt_dim_mul_frobeniusNorm {d : ℕ} (S₁ : Matrix (Fin d) (Fin d) ℝ) :
    S₁.trace ≤
      Real.sqrt d *
        @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm S₁ := by
  simpa only [Matrix.one_mul, frobNorm_one] using
    trace_mul_le_frobeniusNorm_mul Matrix.PosSemidef.one S₁

/-- Equality in `trace_le_sqrt_dim_mul_frobeniusNorm` at isotropic `(t / √d) • 1` (`0 < d`,
`0 ≤ t`). -/
theorem trace_smul_one_eq_sqrt_dim_mul_frobeniusNorm {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t) :
    let S₁ : Matrix (Fin d) (Fin d) ℝ := (t / Real.sqrt d) • 1
    S₁.PosSemidef ∧
      @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm S₁ = t ∧
      S₁.trace = Real.sqrt d * t := by
  open scoped Matrix.Norms.Frobenius in
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  refine ⟨Matrix.PosSemidef.one.smul (div_nonneg ht hsd.le), ?_, ?_⟩
  · change ‖(t / Real.sqrt d) • (1 : Matrix (Fin d) (Fin d) ℝ)‖ = t
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht hsd.le)]
    change t / Real.sqrt d * frobNorm (1 : Matrix (Fin d) (Fin d) ℝ) = t
    rw [frobNorm_one, div_mul_cancel₀ t hsd.ne']
  · rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, div_mul_eq_mul_div,
      div_eq_iff hsd.ne']
    conv_lhs => rw [← Real.mul_self_sqrt hd_pos.le]
    ring

/-- **Trace-to-spectral covariance duality**: for positive-semidefinite `M` and `S₁`,
`(M * S₁).trace ≤ ‖M‖_op * S₁.trace`. -/
theorem trace_mul_le_spectralNorm_mul_trace {d : ℕ} {M S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (hX : S₁.PosSemidef) :
    (M * S₁).trace ≤
      @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm M *
        S₁.trace := by
  open scoped Matrix.Norms.L2Operator in
  let R : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt M
  let L : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt S₁
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hRT : Rᵀ = R := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hR_psd.isHermitian.eq
  have hRR : R * R = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  have hLL : L * Lᵀ = S₁ := hX.sqrt_mul_transpose_sqrt
  have hnormR : ‖R‖ ^ 2 = ‖M‖ := by
    have hstar : star R * R = M := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hRT, hRR]
    rw [sq, ← CStarRing.norm_star_mul_self, hstar]
  have htr_prod : (M * S₁).trace = ((R * L)ᵀ * (R * L)).trace := by
    rw [Matrix.transpose_mul, hRT, ← hRR, ← hLL]
    calc (R * R * (L * Lᵀ)).trace = (R * (R * L * Lᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((R * L * Lᵀ) * R).trace := Matrix.trace_mul_comm _ _
      _ = (R * L * (Lᵀ * R)).trace := by simp only [Matrix.mul_assoc]
      _ = (Lᵀ * R * (R * L)).trace := Matrix.trace_mul_comm _ _
  have htr_X : S₁.trace = (Lᵀ * L).trace := by rw [Matrix.trace_mul_comm, hLL]
  change (M * S₁).trace ≤ ‖M‖ * S₁.trace
  rw [htr_prod, htr_X, trace_transpose_mul_self_eq_sum_norm_sq,
    trace_transpose_mul_self_eq_sum_norm_sq, ← hnormR, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hmul : (R * L).toEuclideanLin (EuclideanSpace.single i 1) =
      R.toEuclideanLin (L.toEuclideanLin (EuclideanSpace.single i 1)) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hmul, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_specNorm R _) 2

/-- Attainment of `trace_mul_le_spectralNorm_mul_trace` at a rank-one positive-semidefinite
covariance `t • vecMulVec u u` (`0 < d`, `0 ≤ t`, `M.PosSemidef`). -/
theorem exists_rankOne_posSemidef_trace_mul_eq_spectralNorm {d : ℕ} (hd : 0 < d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    ∃ u : EuclideanSpace ℝ (Fin d),
      ‖u‖ = 1 ∧
        let S₁ := t • Matrix.vecMulVec u.ofLp u.ofLp
        S₁.PosSemidef ∧ S₁.trace = t ∧
          (M * S₁).trace =
            @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm M *
              t := by
  open scoped Matrix.Norms.L2Operator in
  let R : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt M
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hRT : Rᵀ = R := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hR_psd.isHermitian.eq
  have hRR : R * R = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  have hnormR : ‖R‖ ^ 2 = ‖M‖ := by
    have hstar : star R * R = M := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hRT, hRR]
    rw [sq, ← CStarRing.norm_star_mul_self, hstar]
  obtain ⟨u, hu1, huR⟩ := exists_unit_norm_mulVec_eq_opNorm hd R
  refine ⟨u, hu1, ?_, ?_, ?_⟩
  · refine (Matrix.PosSemidef.smul ?_ ht)
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star u.ofLp
  · have htr1 : (Matrix.vecMulVec u.ofLp u.ofLp).trace = 1 := by
      have hsq : ∑ i : Fin d, (u i) ^ 2 = 1 := by
        rw [← EuclideanSpace.real_norm_sq_eq, hu1, one_pow]
      simpa only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, sq] using hsq
    rw [Matrix.trace_smul, htr1, smul_eq_mul, mul_one]
  · have htrM : (M * Matrix.vecMulVec u.ofLp u.ofLp).trace = ‖R.toEuclideanLin u‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, ← hRR]
      have hlhs : (R * R * Matrix.vecMulVec u.ofLp u.ofLp).trace =
          ∑ k : Fin d, (∑ i : Fin d, R k i * u i) ^ 2 := by
        calc (R * R * Matrix.vecMulVec u.ofLp u.ofLp).trace
            = ∑ i, ∑ j, (R * R) i j * (u j * u i) := by
                simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
                  Matrix.vecMulVec_apply]
          _ = ∑ i, ∑ j, ∑ k, (R k i * u i) * (R k j * u j) := by
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Matrix.mul_apply, Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                have hRik : R i k = R k i := congrFun (congrFun hRT.symm i) k
                rw [hRik]; ring
          _ = ∑ k, (∑ i, R k i * u i) ^ 2 := by
                rw [Finset.sum_comm]
                conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [sq, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hlhs]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    change (M * (t • Matrix.vecMulVec u.ofLp u.ofLp)).trace = ‖M‖ * t
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, htrM, huR]
    change t * ‖R‖ ^ 2 = ‖M‖ * t
    rw [hnormR, mul_comm]

/-- **Spectral-to-trace covariance duality**: for positive-semidefinite `M` and `S₁`,
`(M * S₁).trace ≤ M.trace * ‖S₁‖_op`. -/
theorem trace_mul_le_trace_mul_spectralNorm {d : ℕ} {M S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (hX : S₁.PosSemidef) :
    (M * S₁).trace ≤
      M.trace *
        @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm S₁ := by
  rw [Matrix.trace_mul_comm, mul_comm M.trace]
  exact trace_mul_le_spectralNorm_mul_trace hX hM

/-- **Spectral trace bound**: for positive-semidefinite `S₁`, `S₁.trace ≤ d * ‖S₁‖_op`. -/
theorem trace_le_dim_mul_spectralNorm {d : ℕ} {S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hX : S₁.PosSemidef) :
    S₁.trace ≤
      (d : ℝ) *
        @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm S₁ := by
  simpa only [Matrix.one_mul, Matrix.trace_one, Fintype.card_fin] using
    trace_mul_le_trace_mul_spectralNorm Matrix.PosSemidef.one hX

/-- Attainment of `trace_mul_le_trace_mul_spectralNorm` and `trace_le_dim_mul_spectralNorm` at
isotropic `t • 1` (`0 < d`, `0 ≤ t`). -/
theorem trace_mul_smul_one_eq_trace_mul_spectralNorm {d : ℕ} (hd : 0 < d)
    (M : Matrix (Fin d) (Fin d) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let S₁ : Matrix (Fin d) (Fin d) ℝ := t • 1
    S₁.PosSemidef ∧
      @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm S₁ = t ∧
      S₁.trace = (d : ℝ) * t ∧ (M * S₁).trace = M.trace * t := by
  open scoped Matrix.Norms.L2Operator in
  refine ⟨Matrix.PosSemidef.one.smul ht, ?_, ?_, ?_⟩
  · change ‖t • (1 : Matrix (Fin d) (Fin d) ℝ)‖ = t
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    change t * specNorm (1 : Matrix (Fin d) (Fin d) ℝ) = t
    rw [specNorm_one hd, mul_one]
  · rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
  · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, mul_comm]

end QuadVarAndNormDuality

/-! ### 5. Diagonal Shrinkage Projections and Master Matrix Lower Bound -/

/-- Coordinatewise clamped residual shrinkage `max (1 - ‖(1 - A) e_i‖) 0 ∈ [0, 1]`. -/
def diagShrink {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) : ℝ :=
  max (1 - ‖(1 - A).toEuclideanLin (EuclideanSpace.single i 1)‖) 0

/-- Definitional expansion of `diagShrink`. -/
theorem diagShrink_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    diagShrink A i = max (1 - ‖(1 - A).toEuclideanLin (EuclideanSpace.single i 1)‖) 0 := rfl

/-- Empirical coordinate average `d⁻¹ * ∑ i, diagShrink A i` of `diagShrink A`. -/
def diagShrinkMean {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (d : ℝ)⁻¹ * ∑ i : Fin d, diagShrink A i

/-- Definitional expansion of `diagShrinkMean`. -/
theorem diagShrinkMean_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    diagShrinkMean A = (d : ℝ)⁻¹ * ∑ i : Fin d, diagShrink A i := rfl

section MasterShrinkageBounds

/-- Each `diagShrink A i` lies in `Set.Icc 0 1`. -/
theorem diagShrink_mem_Icc {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    diagShrink A i ∈ Set.Icc 0 1 :=
  ⟨le_max_right _ _, max_le (sub_le_self 1 (norm_nonneg _)) zero_le_one⟩

/-- For `0 < d`, `diagShrinkMean A` lies in `Set.Icc 0 1`. -/
theorem diagShrinkMean_mem_Icc {d : ℕ} (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℝ) :
    diagShrinkMean A ∈ Set.Icc 0 1 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [diagShrinkMean_def]
  refine ⟨mul_nonneg (inv_nonneg.mpr hd'.le)
    (Finset.sum_nonneg fun i _ ↦ (diagShrink_mem_Icc A i).1), ?_⟩
  rw [inv_mul_le_iff₀ hd', mul_one]
  exact (Finset.sum_le_sum fun i _ ↦ (diagShrink_mem_Icc A i).2).trans_eq (by simp)

/-- Triangle-inequality lower bound `diagShrink A i ^ 2 ≤ ‖A e_i‖ ^ 2`. -/
theorem diagShrink_sq_le_norm_mulVec_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    diagShrink A i ^ 2 ≤ ‖A.toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2 := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 i
  have hsum : A.toEuclideanLin e + (1 - A).toEuclideanLin e = e := by
    simp only [map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply]; abel
  have h1 : 1 ≤ ‖A.toEuclideanLin e‖ + ‖(1 - A).toEuclideanLin e‖ := by
    calc (1 : ℝ) = ‖e‖ := he.symm
      _ = ‖A.toEuclideanLin e + (1 - A).toEuclideanLin e‖ := by rw [hsum]
      _ ≤ ‖A.toEuclideanLin e‖ + ‖(1 - A).toEuclideanLin e‖ := norm_add_le _ _
  exact pow_le_pow_left₀ (diagShrink_mem_Icc A i).1
    (by rw [diagShrink_def]; exact max_le (by linarith) (norm_nonneg _)) 2

/-- Clamping residual bound `(1 - diagShrink A i) ^ 2 ≤ ‖(1 - A) e_i‖ ^ 2`. -/
theorem one_sub_diagShrink_sq_le_norm_sub_mulVec_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin d) :
    (1 - diagShrink A i) ^ 2 ≤ ‖(1 - A).toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2 :=
  pow_le_pow_left₀ (sub_nonneg.mpr (diagShrink_mem_Icc A i).2)
    (by rw [diagShrink_def]
        linarith [le_max_left (1 - ‖(1 - A).toEuclideanLin (EuclideanSpace.single i 1)‖) 0]) 2

/-- Average residual operator-norm bound `(1 - diagShrinkMean A) ^ 2 ≤ ‖A - 1‖_op ^ 2` (`0 < d`). -/
theorem one_sub_diagShrinkMean_sq_le_spectralNorm_sub_one_sq {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    (1 - diagShrinkMean A) ^ 2 ≤
      (@Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm (A - 1)) ^
        2 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hnorm_sub : specNorm (1 - A) = specNorm (A - 1) := by
    open scoped Matrix.Norms.L2Operator in
    change ‖(1 : Matrix (Fin d) (Fin d) ℝ) - A‖ = ‖A - 1‖
    rw [← neg_sub A 1, norm_neg]
  have hcoord (i : Fin d) : 1 - diagShrink A i ≤ specNorm (A - 1) := by
    have he : ‖(EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin d))‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 i
    have h1 : 1 - diagShrink A i ≤ ‖(1 - A).toEuclideanLin (EuclideanSpace.single i 1)‖ := by
      rw [diagShrink_def]
      linarith [le_max_left (1 - ‖(1 - A).toEuclideanLin (EuclideanSpace.single i 1)‖) 0]
    have h2 : ‖(1 - A).toEuclideanLin (EuclideanSpace.single i 1)‖ ≤ specNorm (1 - A) := by
      simpa only [he, mul_one] using
        norm_toEuclideanLin_le_specNorm (1 - A) (EuclideanSpace.single i 1)
    exact h1.trans (h2.trans_eq hnorm_sub)
  have hsum : ∑ i : Fin d, (1 - diagShrink A i) = (d : ℝ) * (1 - diagShrinkMean A) := by
    rw [Finset.sum_sub_distrib, diagShrinkMean_def, mul_sub, mul_one,
      mul_inv_cancel_left₀ hd'.ne']; simp
  have hle : (d : ℝ) * (1 - diagShrinkMean A) ≤ (d : ℝ) * specNorm (A - 1) := by
    rw [← hsum]
    exact (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq (by simp)
  exact pow_le_pow_left₀ (sub_nonneg.mpr (diagShrinkMean_mem_Icc hd A).2)
    (le_of_mul_le_mul_left hle hd') 2

/-- Empirical variance identity `∑ i, f i ^ 2 - d * m ^ 2 = ∑ i, (f i - m) ^ 2` around the
coordinate mean `m = d⁻¹ * ∑ i, f i` (`0 < d`). -/
theorem sum_sq_sub_mean_eq {d : ℕ} (hd : 0 < d) (f : Fin d → ℝ) :
    let m := (d : ℝ)⁻¹ * ∑ i : Fin d, f i
    ∑ i : Fin d, f i ^ 2 - (d : ℝ) * m ^ 2 = ∑ i : Fin d, (f i - m) ^ 2 := by
  intro m
  have hd' : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have hsum : ∑ i : Fin d, f i = (d : ℝ) * m := by
    dsimp only [m]; rw [mul_inv_cancel_left₀ hd']
  have h1 : ∀ i : Fin d, (f i - m) ^ 2 = f i ^ 2 - 2 * m * f i + m ^ 2 := fun _ ↦ by ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
  simp; ring

/-- **Cauchy–Schwarz / Jensen variance lower bound** on `diagShrink A`: for `0 < d`,
`n⁻¹ * ∑ s_i² + N⁻¹ * ∑ (1 - s_i)² ≥ d * (n⁻¹ * s̄² + N⁻¹ * (1 - s̄)²)`. -/
theorem quadVar_sum_diagShrink_ge {d : ℕ} (hd : 0 < d) (n N : ℕ)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    (d : ℝ) * ((n : ℝ)⁻¹ * diagShrinkMean A ^ 2 + (N : ℝ)⁻¹ * (1 - diagShrinkMean A) ^ 2) ≤
      (n : ℝ)⁻¹ * (∑ i : Fin d, diagShrink A i ^ 2) +
        (N : ℝ)⁻¹ * (∑ i : Fin d, (1 - diagShrink A i) ^ 2) := by
  have hd' : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have hm1 : (d : ℝ)⁻¹ * (∑ i : Fin d, (1 - diagShrink A i)) = 1 - diagShrinkMean A := by
    rw [Finset.sum_sub_distrib, diagShrinkMean_def, mul_sub]; simp [inv_mul_cancel₀ hd']
  have hv1 := sum_sq_sub_mean_eq hd (diagShrink A)
  have hv2 := sum_sq_sub_mean_eq hd (fun i ↦ 1 - diagShrink A i)
  dsimp only at hv1 hv2
  rw [← diagShrinkMean_def] at hv1
  rw [hm1] at hv2
  have hdiff :
      (n : ℝ)⁻¹ * (∑ i : Fin d, diagShrink A i ^ 2) +
          (N : ℝ)⁻¹ * (∑ i : Fin d, (1 - diagShrink A i) ^ 2) -
        (d : ℝ) * ((n : ℝ)⁻¹ * diagShrinkMean A ^ 2 + (N : ℝ)⁻¹ * (1 - diagShrinkMean A) ^ 2) =
      (n : ℝ)⁻¹ * (∑ i : Fin d, (diagShrink A i - diagShrinkMean A) ^ 2) +
        (N : ℝ)⁻¹ * (∑ i : Fin d, (1 - diagShrink A i - (1 - diagShrinkMean A)) ^ 2) := by
    linear_combination (n : ℝ)⁻¹ * hv1 + (N : ℝ)⁻¹ * hv2
  have hrhs : 0 ≤ (n : ℝ)⁻¹ * (∑ i : Fin d, (diagShrink A i - diagShrinkMean A) ^ 2) +
      (N : ℝ)⁻¹ * (∑ i : Fin d, (1 - diagShrink A i - (1 - diagShrinkMean A)) ^ 2) :=
    add_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  linarith

/-- Equality characterization in `quadVar_sum_diagShrink_ge` for `0 < d`, `0 < n`, `0 < N`:
equality holds if and only if `∀ i, diagShrink A i = diagShrinkMean A`. -/
theorem quadVar_sum_diagShrink_eq_iff {d n N : ℕ} (hd : 0 < d) (hn : 0 < n) (hN : 0 < N)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    (n : ℝ)⁻¹ * (∑ i : Fin d, diagShrink A i ^ 2) +
        (N : ℝ)⁻¹ * (∑ i : Fin d, (1 - diagShrink A i) ^ 2) =
      (d : ℝ) * ((n : ℝ)⁻¹ * diagShrinkMean A ^ 2 + (N : ℝ)⁻¹ * (1 - diagShrinkMean A) ^ 2) ↔
      ∀ i : Fin d, diagShrink A i = diagShrinkMean A := by
  have hd' : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have hn' : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  have hN' : 0 < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  have hm1 : (d : ℝ)⁻¹ * (∑ i : Fin d, (1 - diagShrink A i)) = 1 - diagShrinkMean A := by
    rw [Finset.sum_sub_distrib, diagShrinkMean_def, mul_sub]; simp [inv_mul_cancel₀ hd']
  have hv1 := sum_sq_sub_mean_eq hd (diagShrink A)
  have hv2 := sum_sq_sub_mean_eq hd (fun i ↦ 1 - diagShrink A i)
  dsimp only at hv1 hv2
  rw [← diagShrinkMean_def] at hv1
  rw [hm1] at hv2
  have hsame : ∑ i : Fin d, (1 - diagShrink A i - (1 - diagShrinkMean A)) ^ 2 =
      ∑ i : Fin d, (diagShrink A i - diagShrinkMean A) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsame] at hv2
  have hdiff :
      (n : ℝ)⁻¹ * (∑ i : Fin d, diagShrink A i ^ 2) +
          (N : ℝ)⁻¹ * (∑ i : Fin d, (1 - diagShrink A i) ^ 2) -
        (d : ℝ) * ((n : ℝ)⁻¹ * diagShrinkMean A ^ 2 + (N : ℝ)⁻¹ * (1 - diagShrinkMean A) ^ 2) =
      ((n : ℝ)⁻¹ + (N : ℝ)⁻¹) * (∑ i : Fin d, (diagShrink A i - diagShrinkMean A) ^ 2) := by
    linear_combination (n : ℝ)⁻¹ * hv1 + (N : ℝ)⁻¹ * hv2
  constructor
  · intro heq
    have h0 : ((n : ℝ)⁻¹ + (N : ℝ)⁻¹) *
        (∑ i : Fin d, (diagShrink A i - diagShrinkMean A) ^ 2) = 0 := by linarith
    have hsum0 : ∑ i : Fin d, (diagShrink A i - diagShrinkMean A) ^ 2 = 0 :=
      (mul_eq_zero.mp h0).resolve_left (add_pos hn' hN').ne'
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0
    exact fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (hall i (Finset.mem_univ i)))
  · intro hall
    have hsum0 : ∑ i : Fin d, (diagShrink A i - diagShrinkMean A) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hall i, sub_self, zero_pow two_ne_zero]
    rw [hsum0, mul_zero] at hdiff
    linarith

/-- If every column `A e_i` has Euclidean norm `s` and every residual column `(1 - A) e_i` has
Euclidean norm `1 - s`, then `A = s • 1`. -/
theorem eq_smul_one_of_norm_col_and_sub_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {s : ℝ} (hA : ∀ i : Fin d, ‖A.toEuclideanLin (EuclideanSpace.single i 1)‖ = s)
    (h1A : ∀ i : Fin d, ‖(1 - A).toEuclideanLin (EuclideanSpace.single i 1)‖ = 1 - s) :
    A = s • 1 := by
  have hbasis : ∀ j : Fin d,
      A.toEuclideanLin (EuclideanSpace.single j 1) = s • EuclideanSpace.single j 1 := by
    intro j
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
    let v : EuclideanSpace ℝ (Fin d) := A.toEuclideanLin e
    have he : ‖e‖ ^ 2 = 1 := by rw [(EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 j, one_pow]
    have hv : ‖v‖ ^ 2 = s ^ 2 := by rw [hA j]
    have hsub_eq : e - v = (1 - A).toEuclideanLin e := by
      simp only [v, map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply]
    have hev : ‖e - v‖ ^ 2 = (1 - s) ^ 2 := by rw [hsub_eq, h1A j]
    have hexp1 := norm_sub_sq_real e v
    have hinn : ⟪e, v⟫_ℝ = s := by linarith
    have hexp2 := norm_sub_sq_real v (s • e)
    have hns : ‖s • e‖ ^ 2 = s ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he, mul_one]
    have hinns : ⟪v, s • e⟫_ℝ = s ^ 2 := by
      rw [inner_smul_right, real_inner_comm, hinn, sq]
    have hzero : ‖v - s • e‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  ext i j
  have hcol := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w i) (hbasis j)
  simpa [Matrix.toEuclideanLin, Matrix.mulVec_single, Matrix.one_apply] using hcol

end MasterShrinkageBounds


end Papers.arxiv_2501_18095
