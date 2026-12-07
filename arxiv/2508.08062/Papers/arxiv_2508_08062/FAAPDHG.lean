module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxin Zhou, Stefano Cipolla, Phan Tu
   Vuong, "Anderson Accelerated Primal-Dual Hybrid Gradient for solving LP", arXiv:2508.08062,
   https://arxiv.org/abs/2508.08062. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.NumericalAnalysis.LinearAlgebra.QRFiltering
public import Papers.arxiv_2508_08062.PDHGOperator

import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius

/-!
# Filtered Anderson Accelerated PDHG (FAA-PDHG)

Formalization of Section 4 of Zhou–Cipolla–Vuong, *"Anderson Accelerated
Primal-Dual Hybrid Gradient for solving LP"* (`arXiv:2508.08062`, dated 2026-07-10): Algorithms
3–6 (`INFORMS-IJOC-Template.tex:685–788`), Lemmas 5, 6, and 7
(`INFORMS-IJOC-Template.tex:792–830`), Theorem 3 (`INFORMS-IJOC-Template.tex:832–838`), and an
intended-domain non-vacuity witness on `witnessLPProblem`.

## Main declarations

- **Algorithms 4–6 & conditioning**: `reverseCols`, `reverseCols_eq_mul_permMatrix`,
  `angleFilterColsOrth`, `angleFilterColsOrth_eq_angleFilterCols`,
  `hasSineGap_angleFilterSubmatrix`, `pollock_rebholz_inv_entry_bounds`,
  `pollock_rebholz_inv_col_norm_sq_le`, `conditioning_after_length_filtering`.
- **Filtered QR operator & Algorithm 3**: `faaFilteredOperator`,
  `l2_opNorm_faaFilteredOperator_le`, `historyDiffMatrix`, `faaPDHGTrace`, `faaPDHGIter`,
  `faaPDHGCount`, `faaPDHGFallbackCount`, `faaPDHGResidual`, `faaPDHGMatrix`,
  `faaPDHG_eq_aaSafeguardSeq`.
- **Theorem 3**: `norm_pdhgResidual_sub_le`, `faaPDHG_matrix_norm_le`,
  `faaPDHG_infinite_aaSteps`, `faaPDHG_tendsto_fixedPoint`, `faaPDHG_tendsto_kkt`.
- **Non-vacuity witness**: `witnessLPProblem_step_cond`, `witnessLPProblem_fixedPoints_nonempty`,
  `witnessLPProblem_faaPDHG_converges`.

## Formalization Notes

In Algorithm 4 (`INFORMS-IJOC-Template.tex:747`), the loop `i = 2, ..., m` skips `f₁ ≠ 0`, which
`angleFilterColsOrth` restores across all columns `i = 0, ..., m - 1`. In Algorithm 5
(`INFORMS-IJOC-Template.tex:763–769`), the loop `k = m, ..., 1` keeps `m̄ = 1` even when `k = 1`
violates `(‖e₁‖²)(b₁) ≤ κ̄²`, in which case Lemma 7 (whose line 827 also writes `m` in place of
`m̄`) and Theorem 3 can fail; using `Matrix.lengthFilterPrefix` (allowing `m̄ = 0` when even
`k = 1` exceeds `κ̄²`) restores Lemma 7 and Theorem 3 unconditionally. In Lemma 5
(`INFORMS-IJOC-Template.tex:799`), the cosine condition `k = 1, ..., i` is restricted to `k < i`
via `Matrix.HasSineGap`. Convergence theorems also carry explicitly the standing assumptions
`P.IsBoxWellPosed`, `0 < τ`, `0 < σ`, `(Function.fixedPoints (P.pdhgOp τ σ)).Nonempty`, `0 < ε`,
`0 ≤ β`, `0 < c_s ≤ 1`, and `0 < κ̄`. See `Errata.lean` and `README.md#formalization-notes`.
-/

public section

open Filter Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2508_08062

/-! ### 1. Algorithms 4, 5, 6 and Pollock–Rebholz Conditioning Bounds -/

section FilteringAndConditioning

private lemma l2_opNorm_le_frobenius_norm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    (open scoped Matrix.Norms.L2Operator in ‖A‖) ≤
      (open scoped Matrix.Norms.Frobenius in ‖A‖) := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_def]; exact Matrix.opNorm_toEuclideanLin_le_frobenius_norm A

/-- Reverses the column order of `A : Matrix (Fin N) (Fin m) ℝ` so that the rightmost column
becomes column `0`. -/
def reverseCols {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℝ) : Matrix (Fin N) (Fin m) ℝ :=
  A.submatrix id Fin.rev

theorem reverseCols_def {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℝ) :
    reverseCols A = A.submatrix id Fin.rev := by rfl

@[simp] theorem reverseCols_apply {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℝ)
    (i : Fin N) (j : Fin m) : reverseCols A i j = A i j.rev := by rfl

@[simp] theorem reverseCols_col {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℝ) (j : Fin m) :
    (reverseCols A).col j = A.col j.rev := by rfl

@[simp] theorem reverseCols_reverseCols {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℝ) :
    reverseCols (reverseCols A) = A := by ext i j; simp [reverseCols_apply]

/-- Column reversal equals right-multiplication by `(Fin.revPerm (n := m)).permMatrix ℝ`. -/
theorem reverseCols_eq_mul_permMatrix {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℝ) :
    reverseCols A = A * (Fin.revPerm (n := m)).permMatrix ℝ := by
  ext i j
  change A i j.rev = (A.row i ᵥ* (Fin.revPerm (n := m)).permMatrix ℝ) j
  rw [Matrix.vecMul_permMatrix]; rfl

section AngleFilterDef
attribute [local instance 10] Classical.propDecidable

/-- Orthogonal-component angle filtering: retains the ordered list of nonzero column indices `i`
satisfying `c_s * ‖f_i‖₂ ≤ ‖qrOrthComponent F i‖₂`. -/
noncomputable def angleFilterColsOrth {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ) (c_s : ℝ) :
    List (Fin m) :=
  (List.finRange m).filter fun i ↦
    decide (F.col i ≠ 0 ∧ c_s * ‖WithLp.toLp 2 (F.col i)‖ ≤ ‖Matrix.qrOrthComponent F i‖)

theorem angleFilterColsOrth_def {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ) (c_s : ℝ) :
    angleFilterColsOrth F c_s = (List.finRange m).filter fun i ↦
      decide (F.col i ≠ 0 ∧ c_s * ‖WithLp.toLp 2 (F.col i)‖ ≤ ‖Matrix.qrOrthComponent F i‖) := by
  rfl

end AngleFilterDef

@[simp] theorem mem_angleFilterColsOrth_iff {N m : ℕ} {F : Matrix (Fin N) (Fin m) ℝ} {c_s : ℝ}
    {i : Fin m} :
    i ∈ angleFilterColsOrth F c_s ↔
      F.col i ≠ 0 ∧ c_s * ‖WithLp.toLp 2 (F.col i)‖ ≤ ‖Matrix.qrOrthComponent F i‖ := by
  classical
  rw [angleFilterColsOrth_def, List.mem_filter]; simp

/-- Indexing into `angleFilterColsOrth F c_s` is strictly increasing. -/
theorem angleFilterColsOrth_strictMono {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ) (c_s : ℝ) :
    StrictMono
      (fun k : Fin (angleFilterColsOrth F c_s).length ↦ (angleFilterColsOrth F c_s)[k]) := by
  classical
  have hpair : (angleFilterColsOrth F c_s).Pairwise (· < ·) := by
    rw [angleFilterColsOrth_def]
    refine List.Pairwise.filter _ ?_
    rw [List.pairwise_iff_getElem]
    intro i j _ _ hij; simpa [Fin.lt_def] using hij
  exact fun a b hab ↦ (List.pairwise_iff_getElem.mp hpair) a b a.isLt b.isLt hab

/-- Under a positive-diagonal thin QR factorization `F = Q * R`, orthogonal-component angle
filtering `angleFilterColsOrth F c_s` coincides verbatim with `Matrix.angleFilterCols F R c_s`. -/
theorem angleFilterColsOrth_eq_angleFilterCols {N m : ℕ} {F Q : Matrix (Fin N) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {c_s : ℝ} (hQ : Q.IsUnitaryCols) (hR : R.IsUpperTriangular)
    (hRpos : ∀ i, 0 < R i i) (hF : F = Q * R) :
    angleFilterColsOrth F c_s = Matrix.angleFilterCols F R c_s := by
  classical
  rw [angleFilterColsOrth_def, Matrix.angleFilterCols_def]
  refine List.filter_congr fun i _ ↦ ?_
  rw [Matrix.thin_qr_diag_eq_norm_qrOrthComponent hQ hR hRpos hF i, decide_eq_decide]

/-- For every `F : Matrix (Fin N) (Fin m) ℝ` (even rank-deficient or wide `m > N`) and
`0 < c_s ≤ 1`, the angle-filtered submatrix satisfies `Matrix.HasSineGap`. -/
theorem hasSineGap_angleFilterSubmatrix {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ) {c_s : ℝ}
    (hc_pos : 0 < c_s) (hc_le : c_s ≤ 1) :
    Matrix.HasSineGap
      (F.submatrix id
        (fun k : Fin (angleFilterColsOrth F c_s).length ↦ (angleFilterColsOrth F c_s)[k]))
      c_s :=
  ⟨hc_pos, hc_le, fun t ↦ (mem_angleFilterColsOrth_iff.mp (List.getElem_mem t.isLt)).1, fun t ↦
    (mem_angleFilterColsOrth_iff.mp (List.getElem_mem t.isLt)).2.trans
      (Matrix.norm_qrOrthComponent_le_submatrix F (angleFilterColsOrth_strictMono F c_s) t)⟩

/-- Entrywise upper bounds on `R⁻¹` for a positive-diagonal thin QR factorization `F = Q * R`
satisfying `Matrix.HasSineGap F c_s` (Pollock–Rebholz triangular inverse estimates). -/
theorem pollock_rebholz_inv_entry_bounds {N m : ℕ} {F Q : Matrix (Fin N) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {c_s : ℝ} (h : Matrix.HasSineGap F c_s)
    (hQ : Q.IsUnitaryCols) (hR : R.IsUpperTriangular) (hRpos : ∀ i, 0 < R i i)
    (hF : F = Q * R) :
    let c_t := Real.sqrt (1 - c_s ^ 2)
    (∀ i : Fin m, (i : ℕ) = 0 → R⁻¹ i i = 1 / ‖WithLp.toLp 2 (F.col i)‖) ∧
    (∀ i j : Fin m, (i : ℕ) = 0 → 1 ≤ (j : ℕ) →
      |R⁻¹ i j| ≤ c_t * (c_t + c_s) ^ ((j : ℕ) - 1) /
        (‖WithLp.toLp 2 (F.col i)‖ * c_s ^ (j : ℕ))) ∧
    (∀ i : Fin m, 1 ≤ (i : ℕ) →
      0 < R⁻¹ i i ∧ R⁻¹ i i ≤ 1 / (‖WithLp.toLp 2 (F.col i)‖ * c_s)) ∧
    (∀ i j : Fin m, 1 ≤ (i : ℕ) → i < j →
      |R⁻¹ i j| ≤ c_t * (c_t + c_s) ^ ((j : ℕ) - (i : ℕ) - 1) /
        (‖WithLp.toLp 2 (F.col i)‖ * c_s ^ ((j : ℕ) - (i : ℕ) + 1))) :=
  Matrix.abs_inv_upperTriangular_le_of_hasSineGap h hQ hR hRpos hF

/-- Columnwise squared Euclidean norm bound on `R⁻¹` in terms of
`b_j = Matrix.invUpperColBound F c_s j` under `Matrix.HasSineGap F c_s`. -/
theorem pollock_rebholz_inv_col_norm_sq_le {N m : ℕ} {F Q : Matrix (Fin N) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {c_s : ℝ} (h : Matrix.HasSineGap F c_s)
    (hQ : Q.IsUnitaryCols) (hR : R.IsUpperTriangular) (hRpos : ∀ i, 0 < R i i)
    (hF : F = Q * R) (j : Fin m) :
    ‖WithLp.toLp 2 (R⁻¹.col j)‖ ^ 2 ≤ Matrix.invUpperColBound F c_s j := by
  rw [EuclideanSpace.norm_sq_eq]
  simpa only [WithLp.ofLp_toLp, Matrix.col_apply, Real.norm_eq_abs, sq_abs] using
    Matrix.col_norm_sq_inv_upperTriangular_le h hQ hR hRpos hF j

/-- Length-filtering conditioning chain: using `m̄ = Matrix.lengthFilterPrefix E F c_s kappaBar`
(allowing `m̄ = 0` when even column `0` exceeds `kappaBar²`), any positive-diagonal thin QR
factorization `F̄ = Q * R` satisfies
`‖Ē‖₂² ‖R⁻¹‖₂² ≤ ‖Ē‖_F² ‖R⁻¹‖_F² = (∑ ‖ē_i‖²)(∑ ‖s_i‖²) ≤ (∑ ‖ē_i‖²)(∑ b_i) ≤ κ̄²`. -/
theorem conditioning_after_length_filtering {N m : ℕ} {E F : Matrix (Fin N) (Fin m) ℝ}
    {c_s kappaBar : ℝ} (hgap : Matrix.HasSineGap F c_s)
    {Q : Matrix (Fin N) (Fin (Matrix.lengthFilterPrefix E F c_s kappaBar)) ℝ}
    {R : Matrix (Fin (Matrix.lengthFilterPrefix E F c_s kappaBar))
      (Fin (Matrix.lengthFilterPrefix E F c_s kappaBar)) ℝ}
    (hQ : Q.IsUnitaryCols) (hR : R.IsUpperTriangular) (hRpos : ∀ i, 0 < R i i)
    (hFBar : F.submatrix id (Fin.castLE (Matrix.lengthFilterPrefix_le E F c_s kappaBar)) =
      Q * R) :
    let mBar := Matrix.lengthFilterPrefix E F c_s kappaBar
    let hmBar := Matrix.lengthFilterPrefix_le E F c_s kappaBar
    let EBar := E.submatrix id (Fin.castLE hmBar)
    let FBar := F.submatrix id (Fin.castLE hmBar)
    ((open scoped Matrix.Norms.L2Operator in ‖EBar‖ ^ 2 * ‖R⁻¹‖ ^ 2) ≤
      (open scoped Matrix.Norms.Frobenius in ‖EBar‖ ^ 2 * ‖R⁻¹‖ ^ 2)) ∧
    ((open scoped Matrix.Norms.Frobenius in ‖EBar‖ ^ 2 * ‖R⁻¹‖ ^ 2) =
      (∑ i : Fin mBar, ‖WithLp.toLp 2 (EBar.col i)‖ ^ 2) *
        (∑ i : Fin mBar, ‖WithLp.toLp 2 (R⁻¹.col i)‖ ^ 2)) ∧
    ((∑ i : Fin mBar, ‖WithLp.toLp 2 (EBar.col i)‖ ^ 2) *
        (∑ i : Fin mBar, ‖WithLp.toLp 2 (R⁻¹.col i)‖ ^ 2) ≤
      (∑ i : Fin mBar, ‖WithLp.toLp 2 (EBar.col i)‖ ^ 2) *
        (∑ i : Fin mBar, Matrix.invUpperColBound FBar c_s i)) ∧
    ((∑ i : Fin mBar, ‖WithLp.toLp 2 (EBar.col i)‖ ^ 2) *
        (∑ i : Fin mBar, Matrix.invUpperColBound FBar c_s i) ≤ kappaBar ^ 2) := by
  let hmBar := Matrix.lengthFilterPrefix_le E F c_s kappaBar
  let EBar := E.submatrix id (Fin.castLE hmBar)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine mul_le_mul
      (pow_le_pow_left₀ (open scoped Matrix.Norms.L2Operator in norm_nonneg EBar)
        (l2_opNorm_le_frobenius_norm EBar) 2)
      (pow_le_pow_left₀ (open scoped Matrix.Norms.L2Operator in norm_nonneg R⁻¹)
        (l2_opNorm_le_frobenius_norm R⁻¹) 2) (by positivity) (by positivity)
  · open scoped Matrix.Norms.Frobenius in
    rw [Matrix.frobenius_norm_sq_eq_sum_col_norm_sq EBar,
      Matrix.frobenius_norm_sq_eq_sum_col_norm_sq R⁻¹]; rfl
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
      pollock_rebholz_inv_col_norm_sq_le (hgap.castLE hmBar) hQ hR hRpos hFBar j)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · rw [show ∑ i : Fin (Matrix.lengthFilterPrefix E F c_s kappaBar),
        Matrix.invUpperColBound (F.submatrix id (Fin.castLE hmBar)) c_s i =
        ∑ i, Matrix.invUpperColBound F c_s (i.castLE hmBar) from
      Finset.sum_congr rfl fun i _ ↦ Matrix.invUpperColBound_castLE F hmBar c_s i]
    exact Matrix.lengthFilterPrefix_spec E F c_s kappaBar

end FilteringAndConditioning

/-! ### 2. Filtered QR Anderson Mixing Operator -/

section FilteredOperator

private lemma exists_thin_qr_reverseCols_of_hasSineGap {N m : ℕ} {G : Matrix (Fin N) (Fin m) ℝ}
    {c_s : ℝ} (hgap : Matrix.HasSineGap G c_s) :
    ∃ (Q : Matrix (Fin N) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ),
      Q.IsUnitaryCols ∧ R.IsUpperTriangular ∧ (∀ j : Fin m, 0 < R j j) ∧
        reverseCols G = Q * R := by
  let P := (Fin.revPerm (n := m)).permMatrix ℝ
  have hP_sq : P * P = 1 := by
    dsimp only [P]
    rw [← Matrix.permMatrix_mul,
      show (Fin.revPerm (n := m)) * Fin.revPerm = 1 from Equiv.ext fun j ↦ by simp,
      Matrix.permMatrix_one]
  have hP_det : IsUnit P.det :=
    (Matrix.isUnit_iff_isUnit_det P).mp ⟨⟨P, P, hP_sq, hP_sq⟩, rfl⟩
  have hrank : (reverseCols G).rank = m := by
    rw [reverseCols_eq_mul_permMatrix G, Matrix.rank_mul_eq_left_of_isUnit_det P G hP_det]
    exact hgap.rank_eq
  obtain ⟨Q, R, hQ, hR, -, hQR, hpos⟩ :=
    Matrix.exists_thin_qr_factorization hgap.le_height (reverseCols G)
  exact ⟨Q, R, hQ, hR, hpos hrank, hQR⟩

section FAAOpDef
attribute [local instance 10] Classical.propDecidable

/-- Filtered QR Anderson Acceleration mixing operator: reverses `(ΔU, ΔG)`, applies
orthogonal-component angle filtering and length filtering, reverses back to `(U₄, G₄)`, factors
`G₄ = Q_k * R_k` via positive-diagonal thin QR (always available for `0 < c_s ≤ 1`), and returns
`Optimization.qrAAOperator U₄ G₄ Q_k R_k Dhat β`. -/
noncomputable def faaFilteredOperator {N m : ℕ} (ΔU ΔG : Matrix (Fin N) (Fin m) ℝ)
    (Dhat : Matrix (Fin N) (Fin N) ℝ) (β c_s kappaBar : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  let idx := angleFilterColsOrth (reverseCols ΔG) c_s
  let f : Fin idx.length → Fin m := fun k ↦ idx[k]
  let U₂ := (reverseCols ΔU).submatrix id f
  let G₂ := (reverseCols ΔG).submatrix id f
  let mBar := Matrix.lengthFilterPrefix U₂ G₂ c_s kappaBar
  let hmBar := Matrix.lengthFilterPrefix_le U₂ G₂ c_s kappaBar
  let U₄ := reverseCols (U₂.submatrix id (Fin.castLE hmBar))
  let G₄ := reverseCols (G₂.submatrix id (Fin.castLE hmBar))
  if h : ∃ (Q : Matrix (Fin N) (Fin mBar) ℝ) (R : Matrix (Fin mBar) (Fin mBar) ℝ),
      Q.IsUnitaryCols ∧ R.IsUpperTriangular ∧ (∀ j : Fin mBar, 0 < R j j) ∧ G₄ = Q * R then
    Optimization.qrAAOperator U₄ G₄ (Classical.choose h)
      (Classical.choose (Classical.choose_spec h)) Dhat β
  else (-β) • Dhat

theorem faaFilteredOperator_def {N m : ℕ} (ΔU ΔG : Matrix (Fin N) (Fin m) ℝ)
    (Dhat : Matrix (Fin N) (Fin N) ℝ) (β c_s kappaBar : ℝ) :
    faaFilteredOperator ΔU ΔG Dhat β c_s kappaBar =
      let idx := angleFilterColsOrth (reverseCols ΔG) c_s
      let f : Fin idx.length → Fin m := fun k ↦ idx[k]
      let U₂ := (reverseCols ΔU).submatrix id f
      let G₂ := (reverseCols ΔG).submatrix id f
      let mBar := Matrix.lengthFilterPrefix U₂ G₂ c_s kappaBar
      let hmBar := Matrix.lengthFilterPrefix_le U₂ G₂ c_s kappaBar
      let U₄ := reverseCols (U₂.submatrix id (Fin.castLE hmBar))
      let G₄ := reverseCols (G₂.submatrix id (Fin.castLE hmBar))
      if h : ∃ (Q : Matrix (Fin N) (Fin mBar) ℝ) (R : Matrix (Fin mBar) (Fin mBar) ℝ),
          Q.IsUnitaryCols ∧ R.IsUpperTriangular ∧ (∀ j : Fin mBar, 0 < R j j) ∧ G₄ = Q * R then
        Optimization.qrAAOperator U₄ G₄ (Classical.choose h)
          (Classical.choose (Classical.choose_spec h)) Dhat β
      else (-β) • Dhat := by rfl

end FAAOpDef

/-- **Key single-step spectral norm bound for `faaFilteredOperator`**: whenever `0 < c_s ≤ 1`,
`0 < kappaBar`, `0 ≤ β`, `0 ≤ L`, and every residual difference column satisfies
`‖Δg_j‖₂ ≤ L * ‖Δu_j‖₂`, the filtered QR AA matrix satisfies
`‖H^k‖₂ ≤ β ‖Dhat‖₂ + κ̄ + L β ‖Dhat‖₂ κ̄`. -/
theorem l2_opNorm_faaFilteredOperator_le {N m : ℕ} (ΔU ΔG : Matrix (Fin N) (Fin m) ℝ)
    (Dhat : Matrix (Fin N) (Fin N) ℝ) {β c_s kappaBar L : ℝ}
    (hc_pos : 0 < c_s) (hc_le : c_s ≤ 1) (hkappa : 0 < kappaBar) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hcol : ∀ j : Fin m, ‖WithLp.toLp 2 (ΔG.col j)‖ ≤ L * ‖WithLp.toLp 2 (ΔU.col j)‖) :
    open scoped Matrix.Norms.L2Operator in
    ‖faaFilteredOperator ΔU ΔG Dhat β c_s kappaBar‖ ≤
      β * ‖Dhat‖ + kappaBar + L * β * ‖Dhat‖ * kappaBar := by
  classical
  let idx := angleFilterColsOrth (reverseCols ΔG) c_s
  let f : Fin idx.length → Fin m := fun k ↦ idx[k]
  let U₂ := (reverseCols ΔU).submatrix id f
  let G₂ := (reverseCols ΔG).submatrix id f
  let mBar := Matrix.lengthFilterPrefix U₂ G₂ c_s kappaBar
  let hmBar := Matrix.lengthFilterPrefix_le U₂ G₂ c_s kappaBar
  let U₃ := U₂.submatrix id (Fin.castLE hmBar)
  let G₃ := G₂.submatrix id (Fin.castLE hmBar)
  let U₄ := reverseCols U₃
  let G₄ := reverseCols G₃
  have hgap₂ : Matrix.HasSineGap G₂ c_s :=
    hasSineGap_angleFilterSubmatrix (reverseCols ΔG) hc_pos hc_le
  have hgap₃ : Matrix.HasSineGap G₃ c_s := hgap₂.castLE hmBar
  have hQR := exists_thin_qr_reverseCols_of_hasSineGap hgap₃
  have hOp : faaFilteredOperator ΔU ΔG Dhat β c_s kappaBar =
      Optimization.qrAAOperator U₄ G₄ (Classical.choose hQR)
        (Classical.choose (Classical.choose_spec hQR)) Dhat β := by
    rw [faaFilteredOperator_def]; dsimp only
    split_ifs with h
    · rfl
    · exact absurd hQR h
  set Q_k := Classical.choose hQR
  set R_k := Classical.choose (Classical.choose_spec hQR)
  obtain ⟨hQ_k, -, -, hG₄_qr⟩ := Classical.choose_spec (Classical.choose_spec hQR)
  obtain ⟨Q_t, R_t, hQ_t, hR_t, hR_t_pos, hG₃_qr⟩ := hgap₃.exists_thin_qr
  have hU₃R_t : open scoped Matrix.Norms.Frobenius in ‖U₃‖ * ‖R_t⁻¹‖ ≤ kappaBar :=
    (Matrix.frobenius_norm_mul_inv_upperTriangular_le_of_lengthFilter
      hkappa hgap₂ hQ_t hR_t hR_t_pos hG₃_qr).1
  obtain ⟨hRinv_eq, -, hU₄_frob_eq⟩ := Matrix.frobenius_norm_inv_upperTriangular_rev_eq U₃ G₃
    Q_t Q_k R_t R_k hQ_t hG₃_qr hQ_k ((reverseCols_eq_mul_permMatrix G₃).symm.trans hG₄_qr)
  have hU₄R_k : open scoped Matrix.Norms.Frobenius in ‖U₄‖ * ‖R_k⁻¹‖ ≤ kappaBar := by
    open scoped Matrix.Norms.Frobenius in
    rw [show U₄ = U₃ * (Fin.revPerm (n := mBar)).permMatrix ℝ from reverseCols_eq_mul_permMatrix U₃,
      hU₄_frob_eq, hRinv_eq]
    exact hU₃R_t
  have hG₄_le_U₄ : open scoped Matrix.Norms.Frobenius in ‖G₄‖ ≤ L * ‖U₄‖ := by
    open scoped Matrix.Norms.Frobenius in
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mp ?_
    rw [mul_pow, Matrix.frobenius_norm_sq_eq_sum_col_norm_sq G₄,
      Matrix.frobenius_norm_sq_eq_sum_col_norm_sq U₄, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj := hcol (f (j.rev.castLE hmBar)).rev
    rw [show (fun i : Fin N ↦ G₄ i j) = ΔG.col (f (j.rev.castLE hmBar)).rev from rfl,
      show (fun i : Fin N ↦ U₄ i j) = ΔU.col (f (j.rev.castLE hmBar)).rev from rfl, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hj 2
  have hG₄R_k : open scoped Matrix.Norms.Frobenius in ‖G₄‖ * ‖R_k⁻¹‖ ≤ L * kappaBar := by
    open scoped Matrix.Norms.Frobenius in
    calc ‖G₄‖ * ‖R_k⁻¹‖ ≤ (L * ‖U₄‖) * ‖R_k⁻¹‖ :=
          mul_le_mul_of_nonneg_right hG₄_le_U₄ (norm_nonneg _)
      _ = L * (‖U₄‖ * ‖R_k⁻¹‖) := by ring
      _ ≤ L * kappaBar := mul_le_mul_of_nonneg_left hU₄R_k hL
  open scoped Matrix.Norms.L2Operator in
  rw [hOp]
  have hqr := Optimization.l2_opNorm_qrAAOperator_le U₄ G₄ Q_k R_k Dhat β hQ_k
  rw [abs_of_nonneg hβ] at hqr
  have hU₄R_l2 : ‖U₄‖ * ‖R_k⁻¹‖ ≤ kappaBar :=
    (mul_le_mul (l2_opNorm_le_frobenius_norm U₄) (l2_opNorm_le_frobenius_norm R_k⁻¹)
      (norm_nonneg _) (open scoped Matrix.Norms.Frobenius in norm_nonneg U₄)).trans hU₄R_k
  have hG₄R_l2 : ‖G₄‖ * ‖R_k⁻¹‖ ≤ L * kappaBar :=
    (mul_le_mul (l2_opNorm_le_frobenius_norm G₄) (l2_opNorm_le_frobenius_norm R_k⁻¹)
      (norm_nonneg _) (open scoped Matrix.Norms.Frobenius in norm_nonneg G₄)).trans hG₄R_k
  have hterm3 : β * ‖Dhat‖ * ‖G₄‖ * ‖R_k⁻¹‖ ≤ L * β * ‖Dhat‖ * kappaBar := by
    calc β * ‖Dhat‖ * ‖G₄‖ * ‖R_k⁻¹‖ = (β * ‖Dhat‖) * (‖G₄‖ * ‖R_k⁻¹‖) := by ring
      _ ≤ (β * ‖Dhat‖) * (L * kappaBar) :=
          mul_le_mul_of_nonneg_left hG₄R_l2 (mul_nonneg hβ (norm_nonneg Dhat))
      _ = L * β * ‖Dhat‖ * kappaBar := by ring
  linarith

end FilteredOperator

/-! ### 3. Algorithm 3 State Machine and Theorem 3 -/

section AlgorithmAndConvergence

/-- History difference matrix `[seq(k - m_k + 1) - seq(k - m_k), ..., seq(k) - seq(k - 1)]` with
`m_k = min k m_A` columns ordered from oldest on the left to most recent on the right. -/
def historyDiffMatrix {N : ℕ} (seq : ℕ → EuclideanSpace ℝ (Fin N)) (k m_A : ℕ) :
    Matrix (Fin N) (Fin (min k m_A)) ℝ :=
  Matrix.of fun i j ↦ (seq (k - min k m_A + j.1 + 1) - seq (k - min k m_A + j.1)) i

theorem historyDiffMatrix_def {N : ℕ} (seq : ℕ → EuclideanSpace ℝ (Fin N)) (k m_A : ℕ) :
    historyDiffMatrix seq k m_A =
      Matrix.of fun i j ↦ (seq (k - min k m_A + j.1 + 1) - seq (k - min k m_A + j.1)) i := by rfl

@[simp] theorem historyDiffMatrix_apply {N : ℕ} (seq : ℕ → EuclideanSpace ℝ (Fin N)) (k m_A : ℕ)
    (i : Fin N) (j : Fin (min k m_A)) :
    historyDiffMatrix seq k m_A i j =
      (seq (k - min k m_A + j.1 + 1) - seq (k - min k m_A + j.1)) i := by rfl

private lemma historyDiffMatrix_congr {N : ℕ} {s₁ s₂ : ℕ → EuclideanSpace ℝ (Fin N)}
    {k m_A : ℕ} (h : ∀ t ≤ k, s₁ t = s₂ t) :
    historyDiffMatrix s₁ k m_A = historyDiffMatrix s₂ k m_A := by
  ext i j
  have hlt : k - min k m_A + j.1 + 1 ≤ k := by have := j.isLt; omega
  simp [historyDiffMatrix_apply, h _ hlt, h _ (by omega : k - min k m_A + j.1 ≤ k)]

section StateMachine

variable {m₁ m₂ n : ℕ} (P : LPBoxProblem m₁ m₂ n) (τ σ D ε : ℝ)
  (Dhat : Matrix (Fin (n + (m₁ + m₂))) (Fin (n + (m₁ + m₂))) ℝ) (β : ℝ) (m_A : ℕ)
  (c_s kappaBar : ℝ) (u₀ : PDState m₁ m₂ n)

/-- Recursive state trace `(hist, i_k, j_k)` for filtered Anderson Accelerated PDHG (FAA-PDHG),
recording the iterate history `hist 0, ..., hist k` together with the accepted AA step counter
`i_k` and fallback PDHG step counter `j_k`. -/
noncomputable def faaPDHGTrace : ℕ → (ℕ → PDState m₁ m₂ n) × ℕ × ℕ
  | 0 => (fun _ ↦ u₀, 0, 0)
  | k + 1 =>
    let st := faaPDHGTrace k
    let hist := st.1
    let iCnt := st.2.1
    let jCnt := st.2.2
    let u_k := hist k
    let T := P.pdhgOp τ σ
    if k = 0 then (fun s ↦ if s = 1 then T u_k else hist s, iCnt, jCnt)
    else
      let H_k := faaFilteredOperator (historyDiffMatrix hist k m_A)
        (historyDiffMatrix (fun s ↦ T (hist s) - hist s) k m_A) Dhat β c_s kappaBar
      let g_k := T u_k - u_k
      if ‖g_k‖ ≤ D * ‖T u₀ - u₀‖ * ((iCnt : ℝ) + 1) ^ (-(1 + ε)) then
        let u_next := P.pdProj (u_k - Matrix.toEuclideanCLM (𝕜 := ℝ) H_k g_k)
        (fun s ↦ if s = k + 1 then u_next else hist s, iCnt + 1, jCnt)
      else (fun s ↦ if s = k + 1 then T u_k else hist s, iCnt, jCnt + 1)

theorem faaPDHGTrace_zero :
    faaPDHGTrace P τ σ D ε Dhat β m_A c_s kappaBar u₀ 0 = (fun _ ↦ u₀, 0, 0) := by rfl

/-- Iterate `u^k` generated by filtered Anderson Accelerated PDHG. -/
noncomputable def faaPDHGIter (k : ℕ) : PDState m₁ m₂ n :=
  (faaPDHGTrace P τ σ D ε Dhat β m_A c_s kappaBar u₀ k).1 k

theorem faaPDHGIter_def (k : ℕ) :
    faaPDHGIter P τ σ D ε Dhat β m_A c_s kappaBar u₀ k =
      (faaPDHGTrace P τ σ D ε Dhat β m_A c_s kappaBar u₀ k).1 k := by rfl

/-- Accepted Anderson Acceleration step counter `i^k` of filtered AA-PDHG. -/
noncomputable def faaPDHGCount (k : ℕ) : ℕ :=
  (faaPDHGTrace P τ σ D ε Dhat β m_A c_s kappaBar u₀ k).2.1

theorem faaPDHGCount_def (k : ℕ) :
    faaPDHGCount P τ σ D ε Dhat β m_A c_s kappaBar u₀ k =
      (faaPDHGTrace P τ σ D ε Dhat β m_A c_s kappaBar u₀ k).2.1 := by rfl

/-- Fallback PDHG step counter `j^k` of filtered AA-PDHG. -/
noncomputable def faaPDHGFallbackCount (k : ℕ) : ℕ :=
  (faaPDHGTrace P τ σ D ε Dhat β m_A c_s kappaBar u₀ k).2.2

theorem faaPDHGFallbackCount_def (k : ℕ) :
    faaPDHGFallbackCount P τ σ D ε Dhat β m_A c_s kappaBar u₀ k =
      (faaPDHGTrace P τ σ D ε Dhat β m_A c_s kappaBar u₀ k).2.2 := by rfl

/-- Fixed-point residual `g^k = T u^k - u^k` along the FAA-PDHG trajectory. -/
noncomputable def faaPDHGResidual (k : ℕ) : PDState m₁ m₂ n :=
  P.pdhgOp τ σ (faaPDHGIter P τ σ D ε Dhat β m_A c_s kappaBar u₀ k) -
    faaPDHGIter P τ σ D ε Dhat β m_A c_s kappaBar u₀ k

theorem faaPDHGResidual_def (k : ℕ) :
    faaPDHGResidual P τ σ D ε Dhat β m_A c_s kappaBar u₀ k =
      P.pdhgOp τ σ (faaPDHGIter P τ σ D ε Dhat β m_A c_s kappaBar u₀ k) -
        faaPDHGIter P τ σ D ε Dhat β m_A c_s kappaBar u₀ k := by rfl

/-- Filtered QR Anderson mixing matrix `H^k` computed at iteration `k` of FAA-PDHG. -/
noncomputable def faaPDHGMatrix (k : ℕ) :
    Matrix (Fin (n + (m₁ + m₂))) (Fin (n + (m₁ + m₂))) ℝ :=
  faaFilteredOperator
    (historyDiffMatrix (faaPDHGIter P τ σ D ε Dhat β m_A c_s kappaBar u₀) k m_A)
    (historyDiffMatrix (faaPDHGResidual P τ σ D ε Dhat β m_A c_s kappaBar u₀) k m_A)
    Dhat β c_s kappaBar

theorem faaPDHGMatrix_def (k : ℕ) :
    faaPDHGMatrix P τ σ D ε Dhat β m_A c_s kappaBar u₀ k =
      faaFilteredOperator
        (historyDiffMatrix (faaPDHGIter P τ σ D ε Dhat β m_A c_s kappaBar u₀) k m_A)
        (historyDiffMatrix (faaPDHGResidual P τ σ D ε Dhat β m_A c_s kappaBar u₀) k m_A)
        Dhat β c_s kappaBar := by rfl

private lemma faaPDHGTrace_hist_eq :
    ∀ k s : ℕ, s ≤ k →
      (faaPDHGTrace P τ σ D ε Dhat β m_A c_s kappaBar u₀ k).1 s =
        faaPDHGIter P τ σ D ε Dhat β m_A c_s kappaBar u₀ s := by
  intro k; induction k with
  | zero => intro s hs; rw [Nat.eq_zero_of_le_zero hs]; rfl
  | succ k ih =>
    intro s hs; rcases Nat.eq_or_lt_of_le hs with rfl | hlt
    · rfl
    · have hne : s ≠ k + 1 := Nat.ne_of_lt hlt
      have hle : s ≤ k := Nat.le_of_lt_succ hlt
      rw [faaPDHGTrace]; dsimp only
      split_ifs with h0
      · simp [show s ≠ 1 by omega, ih s hle]
      · simp [hne, ih s hle]
      · simp [hne, ih s hle]

/-- Exact equivalence between the recursive FAA-PDHG state machine `faaPDHGTrace` and the general
safeguarded Anderson Acceleration recurrence `Optimization.aaSafeguardSeq`. -/
theorem faaPDHG_eq_aaSafeguardSeq (k : ℕ) :
    (faaPDHGIter P τ σ D ε Dhat β m_A c_s kappaBar u₀ k,
      faaPDHGCount P τ σ D ε Dhat β m_A c_s kappaBar u₀ k,
      faaPDHGFallbackCount P τ σ D ε Dhat β m_A c_s kappaBar u₀ k) =
    Optimization.aaSafeguardSeq (P.pdhgOp τ σ) P.pdProj
      (fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
        (faaPDHGMatrix P τ σ D ε Dhat β m_A c_s kappaBar u₀ r)) D ε u₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Optimization.aaSafeguardSeq_succ, ← ih, Optimization.aaSafeguardStep_def]
    simp only [faaPDHGIter_def, faaPDHGCount_def, faaPDHGFallbackCount_def]
    cases k with
    | zero => simp [faaPDHGTrace]
    | succ m =>
      set k := m + 1
      have hk0 : k ≠ 0 := Nat.succ_ne_zero m
      have hU_eq := historyDiffMatrix_congr (m_A := m_A)
        (faaPDHGTrace_hist_eq P τ σ D ε Dhat β m_A c_s kappaBar u₀ k)
      have hG_eq := historyDiffMatrix_congr (m_A := m_A) (k := k)
        (s₁ := fun s ↦ P.pdhgOp τ σ
          ((faaPDHGTrace P τ σ D ε Dhat β m_A c_s kappaBar u₀ k).1 s) -
          (faaPDHGTrace P τ σ D ε Dhat β m_A c_s kappaBar u₀ k).1 s)
        (s₂ := faaPDHGResidual P τ σ D ε Dhat β m_A c_s kappaBar u₀)
        fun s hs ↦ by
          rw [faaPDHGResidual_def,
            faaPDHGTrace_hist_eq P τ σ D ε Dhat β m_A c_s kappaBar u₀ k s hs]
      rw [faaPDHGTrace]; dsimp only
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0,
        ite_eq_right_iff.mpr fun h ↦ absurd h hk0, hU_eq, hG_eq]
      split_ifs <;> simp [faaPDHGMatrix_def]

@[simp] theorem faaPDHGIter_zero :
    faaPDHGIter P τ σ D ε Dhat β m_A c_s kappaBar u₀ 0 = u₀ := by rfl

@[simp] theorem faaPDHGIter_one :
    faaPDHGIter P τ σ D ε Dhat β m_A c_s kappaBar u₀ 1 = P.pdhgOp τ σ u₀ := by
  simpa using congrArg Prod.fst (faaPDHG_eq_aaSafeguardSeq P τ σ D ε Dhat β m_A c_s kappaBar u₀ 1)

end StateMachine

/-- Lipschitz bound for the PDHG fixed-point residual map `u ↦ T u - u`, with explicit
metric-equivalence constant `2 c₂ / c₁`. -/
theorem norm_pdhgResidual_sub_le {m₁ m₂ n : ℕ} (P : LPBoxProblem m₁ m₂ n)
    (hBox : P.IsBoxWellPosed) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : open scoped Matrix.Norms.L2Operator in σ * τ * ‖P.K‖ ^ 2 < 1)
    (u v : PDState m₁ m₂ n) :
    ‖(P.pdhgOp τ σ u - u) - (P.pdhgOp τ σ v - v)‖ ≤
      (2 * Real.sqrt (P.pdhgMetricUpperBound τ σ) /
        Real.sqrt (P.pdhgMetricLowerBound τ σ)) * ‖u - v‖ := by
  have hM := P.isMetricOperator_pdhgMetricOp hτ hσ hstep
  have hT := P.isMetricFirmlyNonexpansive_pdhgOp hBox hτ hσ hstep
  have hlow := MonotoneOperator.sqrt_lower_mul_norm_le_metricNorm hM
    ((P.pdhgOp τ σ u - u) - (P.pdhgOp τ σ v - v))
  have htri : MonotoneOperator.metricNorm (P.pdhgMetricOp τ σ)
      ((P.pdhgOp τ σ u - u) - (P.pdhgOp τ σ v - v)) ≤
      2 * MonotoneOperator.metricNorm (P.pdhgMetricOp τ σ) (u - v) := by
    rw [show (P.pdhgOp τ σ u - u) - (P.pdhgOp τ σ v - v) =
      (P.pdhgOp τ σ u - P.pdhgOp τ σ v) + -(u - v) by abel]
    have h1 := MonotoneOperator.metricNorm_add_le hM (P.pdhgOp τ σ u - P.pdhgOp τ σ v) (-(u - v))
    have h2 := hT.isMetricNonexpansive hM u v
    rw [MonotoneOperator.metricNorm_neg] at h1
    linarith
  have hup := MonotoneOperator.metricNorm_le_sqrt_upper_mul_norm hM (u - v)
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hM.pos_lower)]
  linarith

/-- Uniform spectral boundedness of the filtered QR Anderson mixing matrices: for every `k : ℕ`,
`‖H^k‖₂ ≤ β ‖Dhat‖₂ + κ̄ + (2 c₂ / c₁) β ‖Dhat‖₂ κ̄`. -/
theorem faaPDHG_matrix_norm_le {m₁ m₂ n : ℕ} (P : LPBoxProblem m₁ m₂ n)
    (hBox : P.IsBoxWellPosed) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : open scoped Matrix.Norms.L2Operator in σ * τ * ‖P.K‖ ^ 2 < 1)
    (D ε : ℝ) (Dhat : Matrix (Fin (n + (m₁ + m₂))) (Fin (n + (m₁ + m₂))) ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (m_A : ℕ) {c_s kappaBar : ℝ}
    (hc_pos : 0 < c_s) (hc_le : c_s ≤ 1) (hkappa : 0 < kappaBar)
    (u₀ : PDState m₁ m₂ n) (k : ℕ) :
    open scoped Matrix.Norms.L2Operator in
    ‖faaPDHGMatrix P τ σ D ε Dhat β m_A c_s kappaBar u₀ k‖ ≤
      β * ‖Dhat‖ + kappaBar +
        (2 * Real.sqrt (P.pdhgMetricUpperBound τ σ) /
          Real.sqrt (P.pdhgMetricLowerBound τ σ)) * β * ‖Dhat‖ * kappaBar := by
  rw [faaPDHGMatrix_def]
  refine l2_opNorm_faaFilteredOperator_le _ _ Dhat hc_pos hc_le hkappa hβ (by positivity) fun j ↦ ?_
  let u := faaPDHGIter P τ σ D ε Dhat β m_A c_s kappaBar u₀
  let t := k - min k m_A + j.1
  rw [show WithLp.toLp 2 ((historyDiffMatrix u k m_A).col j) = u (t + 1) - u t by ext i; rfl,
    show WithLp.toLp 2
      ((historyDiffMatrix (faaPDHGResidual P τ σ D ε Dhat β m_A c_s kappaBar u₀) k m_A).col j) =
      (P.pdhgOp τ σ (u (t + 1)) - u (t + 1)) - (P.pdhgOp τ σ (u t) - u t) by ext i; rfl]
  exact norm_pdhgResidual_sub_le P hBox hτ hσ hstep (u (t + 1)) (u t)

/-- FAA-PDHG executes infinitely many accepted Anderson Acceleration steps whenever `0 < D` and
`Fix(T)` is nonempty. -/
theorem faaPDHG_infinite_aaSteps {m₁ m₂ n : ℕ} (P : LPBoxProblem m₁ m₂ n)
    (hBox : P.IsBoxWellPosed) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : open scoped Matrix.Norms.L2Operator in σ * τ * ‖P.K‖ ^ 2 < 1)
    (hFix : (Function.fixedPoints (P.pdhgOp τ σ)).Nonempty)
    {D : ℝ} (hD : 0 < D) (ε : ℝ)
    (Dhat : Matrix (Fin (n + (m₁ + m₂))) (Fin (n + (m₁ + m₂))) ℝ) (β : ℝ) (m_A : ℕ)
    (c_s kappaBar : ℝ) (u₀ : PDState m₁ m₂ n) :
    {k : ℕ | 1 ≤ k ∧
      ‖faaPDHGResidual P τ σ D ε Dhat β m_A c_s kappaBar u₀ k‖ ≤
        D * ‖P.pdhgOp τ σ u₀ - u₀‖ *
          ((faaPDHGCount P τ σ D ε Dhat β m_A c_s kappaBar u₀ k : ℝ) + 1) ^
            (-(1 + ε))}.Infinite := by
  let H_op : ℕ → PDState m₁ m₂ n →L[ℝ] PDState m₁ m₂ n :=
    fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (faaPDHGMatrix P τ σ D ε Dhat β m_A c_s kappaBar u₀ r)
  have hinf := Optimization.infinite_aaSteps_of_aaSafeguardSeq
    (P.isMetricOperator_pdhgMetricOp hτ hσ hstep)
    (P.isMetricFirmlyNonexpansive_pdhgOp hBox hτ hσ hstep)
    hFix (P.pdProj_pdhgOp hBox τ σ) H_op hD ε u₀
  convert hinf using 1; ext k
  have h1 : faaPDHGIter P τ σ D ε Dhat β m_A c_s kappaBar u₀ k =
      Optimization.aaSafeguardIter (P.pdhgOp τ σ) P.pdProj H_op D ε u₀ k :=
    congrArg Prod.fst (faaPDHG_eq_aaSafeguardSeq P τ σ D ε Dhat β m_A c_s kappaBar u₀ k)
  have h2 : faaPDHGCount P τ σ D ε Dhat β m_A c_s kappaBar u₀ k =
      Optimization.aaSafeguardCount (P.pdhgOp τ σ) P.pdProj H_op D ε u₀ k :=
    congrArg (fun p ↦ p.2.1) (faaPDHG_eq_aaSafeguardSeq P τ σ D ε Dhat β m_A c_s kappaBar u₀ k)
  simp [faaPDHGResidual_def, h1, h2]

/-- Global strong convergence of FAA-PDHG to a fixed point: whenever `P.IsBoxWellPosed`, `0 < τ`,
`0 < σ`, `σ * τ * ‖P.K‖₂² < 1`, `Fix(T)` is nonempty, `0 < ε`, `0 ≤ β`, `0 < c_s ≤ 1`, and
`0 < kappaBar`, the FAA-PDHG iterates converge strongly to a fixed point `uStar ∈ Fix(T)`. -/
theorem faaPDHG_tendsto_fixedPoint {m₁ m₂ n : ℕ} (P : LPBoxProblem m₁ m₂ n)
    (hBox : P.IsBoxWellPosed) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : open scoped Matrix.Norms.L2Operator in σ * τ * ‖P.K‖ ^ 2 < 1)
    (hFix : (Function.fixedPoints (P.pdhgOp τ σ)).Nonempty)
    (D : ℝ) {ε : ℝ} (hε : 0 < ε)
    (Dhat : Matrix (Fin (n + (m₁ + m₂))) (Fin (n + (m₁ + m₂))) ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (m_A : ℕ) {c_s kappaBar : ℝ}
    (hc_pos : 0 < c_s) (hc_le : c_s ≤ 1) (hkappa : 0 < kappaBar)
    (u₀ : PDState m₁ m₂ n) :
    ∃ uStar ∈ Function.fixedPoints (P.pdhgOp τ σ),
      Tendsto (faaPDHGIter P τ σ D ε Dhat β m_A c_s kappaBar u₀) atTop (𝓝 uStar) := by
  let H_op : ℕ → PDState m₁ m₂ n →L[ℝ] PDState m₁ m₂ n :=
    fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (faaPDHGMatrix P τ σ D ε Dhat β m_A c_s kappaBar u₀ r)
  have hH_le : ∀ k : ℕ, ‖H_op k‖ ≤
      (open scoped Matrix.Norms.L2Operator in
        β * ‖Dhat‖ + kappaBar +
          (2 * Real.sqrt (P.pdhgMetricUpperBound τ σ) /
            Real.sqrt (P.pdhgMetricLowerBound τ σ)) * β * ‖Dhat‖ * kappaBar) := fun k ↦ by
    open scoped Matrix.Norms.L2Operator in
    rw [show ‖H_op k‖ = ‖faaPDHGMatrix P τ σ D ε Dhat β m_A c_s kappaBar u₀ k‖ from
      Matrix.l2_opNorm_toEuclideanCLM _]
    exact faaPDHG_matrix_norm_le P hBox hτ hσ hstep D ε Dhat hβ m_A hc_pos hc_le hkappa u₀ k
  obtain ⟨uStar, huStar_mem, huStar_lim⟩ :=
    Optimization.exists_mem_fixedPoints_tendsto_aaSafeguardIter
      (P.isMetricOperator_pdhgMetricOp hτ hσ hstep)
      (P.isMetricFirmlyNonexpansive_pdhgOp hBox hτ hσ hstep)
      P.lipschitzWith_one_pdProj (P.pdProj_pdhgOp hBox τ σ) (P.pdProj_idem hBox)
      hFix H_op D hε hH_le u₀
  have heq : faaPDHGIter P τ σ D ε Dhat β m_A c_s kappaBar u₀ =
      Optimization.aaSafeguardIter (P.pdhgOp τ σ) P.pdProj H_op D ε u₀ :=
    funext fun k ↦
      congrArg Prod.fst (faaPDHG_eq_aaSafeguardSeq P τ σ D ε Dhat β m_A c_s kappaBar u₀ k)
  exact ⟨uStar, huStar_mem, heq ▸ huStar_lim⟩

/-- KKT and primal–dual optimality of the FAA-PDHG limit: under the hypotheses of
`faaPDHG_tendsto_fixedPoint`, the FAA-PDHG iterate sequence converges to a primal–dual KKT optimal
point of `P`. -/
theorem faaPDHG_tendsto_kkt {m₁ m₂ n : ℕ} (P : LPBoxProblem m₁ m₂ n)
    (hBox : P.IsBoxWellPosed) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : open scoped Matrix.Norms.L2Operator in σ * τ * ‖P.K‖ ^ 2 < 1)
    (hFix : (Function.fixedPoints (P.pdhgOp τ σ)).Nonempty)
    (D : ℝ) {ε : ℝ} (hε : 0 < ε)
    (Dhat : Matrix (Fin (n + (m₁ + m₂))) (Fin (n + (m₁ + m₂))) ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (m_A : ℕ) {c_s kappaBar : ℝ}
    (hc_pos : 0 < c_s) (hc_le : c_s ≤ 1) (hkappa : 0 < kappaBar)
    (u₀ : PDState m₁ m₂ n) :
    ∃ (uStar : PDState m₁ m₂ n) (lamPlus lamMinus : Fin n → ℝ),
      P.IsKKTSolution (pdPrimal uStar) (pdDual uStar) lamPlus lamMinus ∧
        P.IsPrimalOptimal (pdPrimal uStar) ∧
        P.IsDualOptimal (pdDual uStar) lamPlus lamMinus ∧
        Tendsto (faaPDHGIter P τ σ D ε Dhat β m_A c_s kappaBar u₀) atTop (𝓝 uStar) := by
  obtain ⟨uStar, huStar_fix, huStar_lim⟩ :=
    faaPDHG_tendsto_fixedPoint P hBox hτ hσ hstep hFix D hε Dhat hβ m_A hc_pos hc_le hkappa u₀
  obtain ⟨lamPlus, lamMinus, hKKT⟩ :=
    (P.mem_fixedPoints_pdhgOp_iff_exists_isKKTSolution hBox hτ hσ).mp huStar_fix
  exact ⟨uStar, lamPlus, lamMinus, hKKT, hKKT.primalOptimal, hKKT.dualOptimal, huStar_lim⟩

end AlgorithmAndConvergence

/-! ### 4. Intended-Domain Non-Vacuity Witness on `witnessLPProblem` -/

section NonVacuityWitness

/-- Step-size condition on `witnessLPProblem` with `τ = σ = 1 / 4`: `‖K‖₂² ≤ ‖K‖_F² = 7`, so
`σ τ ‖K‖₂² ≤ 7 / 16 < 1`. -/
theorem witnessLPProblem_step_cond :
    open scoped Matrix.Norms.L2Operator in
    (1 / 4 : ℝ) * (1 / 4 : ℝ) * ‖witnessLPProblem.K‖ ^ 2 < 1 := by
  have hK_frob : open scoped Matrix.Norms.Frobenius in ‖witnessLPProblem.K‖ ^ 2 = 7 := by
    open scoped Matrix.Norms.Frobenius in
    rw [Matrix.frobenius_norm_sq_eq_sum_col_norm_sq, Fin.sum_univ_two]
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_one,
      LPBoxProblem.K_apply_inl, LPBoxProblem.K_apply_inr, Real.norm_eq_abs, sq_abs]
    rw [witnessLPProblem_G, witnessLPProblem_A, witnessLPProblem_G, witnessLPProblem_A]
    norm_num
  have hK_l2 : (open scoped Matrix.Norms.L2Operator in ‖witnessLPProblem.K‖ ^ 2) ≤ 7 :=
    hK_frob ▸ pow_le_pow_left₀
      (open scoped Matrix.Norms.L2Operator in norm_nonneg witnessLPProblem.K)
      (l2_opNorm_le_frobenius_norm witnessLPProblem.K) 2
  open scoped Matrix.Norms.L2Operator in nlinarith

/-- The PDHG operator of `witnessLPProblem` at `τ = σ = 1 / 4` has a nonempty fixed-point set,
witnessed by `pdPair witnessPrimalX witnessDualY`. -/
theorem witnessLPProblem_fixedPoints_nonempty :
    (Function.fixedPoints (witnessLPProblem.pdhgOp (1 / 4) (1 / 4))).Nonempty :=
  ⟨pdPair witnessPrimalX witnessDualY,
    (witnessLPProblem.mem_fixedPoints_pdhgOp_iff_exists_isKKTSolution
      witnessLPProblem_isBoxWellPosed (by norm_num) (by norm_num)).mpr
      ⟨witnessLamPlus, witnessLamMinus, by simpa using witnessLPProblem_isKKTSolution⟩⟩

/-- **Intended-domain non-vacuity witness for FAA-PDHG**: on `witnessLPProblem`
(`LPBoxProblem 1 1 2`) with `τ = σ = 1 / 4`, `D = 1`, `ε = 1`, `Dhat = 1`, `β = 1`, `m_A = 2`,
`c_s = 1 / 2`, `κ̄ = 4`, the feasible non-optimal initial state `u₀ = pdPair !₂[1, 0] 0` satisfies
`P u₀ = u₀`, `g⁰ = T u₀ - u₀ ≠ 0`, and its FAA-PDHG iterates converge strongly to a KKT optimal
fixed point `uStar`. -/
theorem witnessLPProblem_faaPDHG_converges :
    let u₀ : PDState 1 1 2 := pdPair !₂[1, 0] 0
    witnessLPProblem.pdProj u₀ = u₀ ∧
    witnessLPProblem.pdhgOp (1 / 4) (1 / 4) u₀ - u₀ ≠ 0 ∧
    ∃ (uStar : PDState 1 1 2) (lamPlus lamMinus : Fin 2 → ℝ),
      uStar ∈ Function.fixedPoints (witnessLPProblem.pdhgOp (1 / 4) (1 / 4)) ∧
      witnessLPProblem.IsKKTSolution (pdPrimal uStar) (pdDual uStar) lamPlus lamMinus ∧
      Tendsto (faaPDHGIter witnessLPProblem (1 / 4) (1 / 4) 1 1 1 1 2 (1 / 2) 4 u₀)
        atTop (𝓝 uStar) := by
  let u₀ : PDState 1 1 2 := pdPair !₂[1, 0] 0
  have hu₀_proj : witnessLPProblem.pdProj u₀ = u₀ := by
    rw [witnessLPProblem.pdProj_eq_self_iff witnessLPProblem_isBoxWellPosed]
    refine ⟨?_, by rw [pdDual_pdPair, LPBoxProblem.mem_dualCone_iff]; intro i; simp⟩
    rw [pdPrimal_pdPair, LPBoxProblem.mem_primalBox_iff]
    intro i; fin_cases i
    · rw [BoxProjection.mem_extendedScalarInterval_iff, witnessLPProblem_l, witnessLPProblem_u]
      change ((1 : ℝ) : EReal) ≤ ((1 : ℝ) : EReal) ∧ ((1 : ℝ) : EReal) ≤ ((4 : ℝ) : EReal)
      exact ⟨le_rfl, EReal.coe_le_coe_iff.mpr (by norm_num)⟩
    · rw [BoxProjection.mem_extendedScalarInterval_iff, witnessLPProblem_l, witnessLPProblem_u]
      change ((0 : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) ∧ ((0 : ℝ) : EReal) ≤ ⊤
      exact ⟨le_rfl, le_top⟩
  have hg₀_ne : witnessLPProblem.pdhgOp (1 / 4) (1 / 4) u₀ - u₀ ≠ 0 := by
    intro h0
    obtain ⟨lamPlus, lamMinus, hKKT⟩ :=
      (witnessLPProblem.mem_fixedPoints_pdhgOp_iff_exists_isKKTSolution
        witnessLPProblem_isBoxWellPosed (by norm_num) (by norm_num)).mp
        (Function.mem_fixedPoints_iff.mpr (sub_eq_zero.mp h0))
    have hA := congrFun hKKT.isPrimalFeasible.A_mulVec_eq 0
    simp [u₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hA
  obtain ⟨uStar, huStar_fix, huStar_lim⟩ :=
    faaPDHG_tendsto_fixedPoint witnessLPProblem witnessLPProblem_isBoxWellPosed
      (τ := 1 / 4) (σ := 1 / 4) (by norm_num) (by norm_num) witnessLPProblem_step_cond
      witnessLPProblem_fixedPoints_nonempty 1 (ε := 1) (by norm_num) 1 (β := 1) (by norm_num) 2
      (c_s := 1 / 2) (kappaBar := 4) (by norm_num) (by norm_num) (by norm_num) u₀
  obtain ⟨lamPlus, lamMinus, hKKT⟩ :=
    (witnessLPProblem.mem_fixedPoints_pdhgOp_iff_exists_isKKTSolution
      witnessLPProblem_isBoxWellPosed (by norm_num) (by norm_num)).mp huStar_fix
  exact ⟨hu₀_proj, hg₀_ne, uStar, lamPlus, lamMinus, huStar_fix, hKKT, huStar_lim⟩

end NonVacuityWitness

end Papers.arxiv_2508_08062

end
