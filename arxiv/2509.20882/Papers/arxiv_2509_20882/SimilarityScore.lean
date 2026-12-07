module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaze Tang, Tianren Peng, Shao-lun Huang,
   "On Theoretical Interpretations of Concept-Based In-Context Learning", arXiv:2509.20882 (v2),
   https://arxiv.org/abs/2509.20882v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20882.Spectrum

/-!
# Similarity Score Bounds for CB-ICL

This module formalizes Appendix B.1 of *On Theoretical Interpretations
of Concept-Based In-Context Learning* (`arXiv:2509.20882v2`) by Huaze Tang, Tianren Peng, and
Shao-lun Huang, proving the lower bound and equality characterization for the demonstration-query
similarity score `\lambda_1(\mathbf{F}(x_Q) \mathbf{F}_n^{-1}(x^n))` under bias padding:

1. Unit diagonal entries `gramF f x k₀ k₀ = 1` and `empGramF f xSeq k₀ k₀ = 1` under
   `HasBiasPadding f k₀`.
2. Lower bound `1 ≤ \lambda_1(\mathbf{F}(x_Q) \mathbf{F}_n^{-1}(x^n))` when
   `\mathbf{F}_n(x^n)` is positive definite and `HasBiasPadding f k₀` holds.
3. Exact Loewner-order characterization `\lambda_1(\mathbf{F}(x_Q) \mathbf{F}_n^{-1}(x^n)) = 1 ↔
   (\mathbf{F}_n(x^n) - \mathbf{F}(x_Q)).PosSemidef`, plus the sufficient conditions
   `\mathbf{F}_n(x^n) = \mathbf{F}(x_Q)`, constant demonstration inputs `∀ i, xSeq i = x_Q`, and
   single-demonstration (`n = 1`) equality `xSeq 0 = x_Q`.

## Main declarations

* `Papers.arxiv_2509_20882.gramF_bias_apply`,
  `Papers.arxiv_2509_20882.empGramF_bias_apply`.
* `Papers.arxiv_2509_20882.one_le_maxEigenvalue_gramF_mul_inv_empGramF`.
* `Papers.arxiv_2509_20882.maxEigenvalue_gramF_mul_inv_empGramF_eq_one_iff`,
  `Papers.arxiv_2509_20882.maxEigenvalue_gramF_mul_inv_empGramF_eq_one_of_empGramF_eq`,
  `Papers.arxiv_2509_20882.empGramF_eq_gramF_of_const`,
  `Papers.arxiv_2509_20882.maxEigenvalue_gramF_mul_inv_empGramF_eq_one_of_const`,
  `Papers.arxiv_2509_20882.maxEigenvalue_gramF_mul_inv_empGramF_eq_one_of_single_eq`.

## Source correspondence

* Appendix B.1 (`\label{sec:lb_lambda_1}`, `main.tex`,
  lines 1239–1322):
  - Theorem B.1 (`\label{thm:lambda_ge_1}`, lines 1240–1289):
    `one_le_maxEigenvalue_gramF_mul_inv_empGramF`.
  - Proposition B.2 (`\label{prop:when_eq}`, lines 1291–1322):
    `maxEigenvalue_gramF_mul_inv_empGramF_eq_one_iff`,
    `maxEigenvalue_gramF_mul_inv_empGramF_eq_one_of_empGramF_eq`,
    `maxEigenvalue_gramF_mul_inv_empGramF_eq_one_of_const`,
    `maxEigenvalue_gramF_mul_inv_empGramF_eq_one_of_single_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_20882

open Matrix BigOperators
open scoped MatrixOrder

/-! ### 1. Similarity score lower bound and equality characterization -/

section SimilarityScoreBounds

variable {X : Type*} {M K n : ℕ}

/-- Under `HasBiasPadding f k₀`, the `(k₀, k₀)` entry of `gramF f x` equals `1`. -/
theorem gramF_bias_apply [NeZero M] {f : X → Fin M → Fin K → ℝ} {k₀ : Fin K}
    (hBias : HasBiasPadding f k₀) (x : X) :
    gramF f x k₀ k₀ = 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  calc gramF f x k₀ k₀
      = ∑ y : Fin M, f x y k₀ * f x y k₀ := by
        simp [gramF_def, Matrix.mul_apply]
    _ = ∑ _y : Fin M, (M : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [hBias x y, div_mul_div_comm, one_mul, Real.mul_self_sqrt hM_pos.le, one_div]
    _ = 1 := by
        simp [hM_ne]

/-- Under `HasBiasPadding f k₀`, the `(k₀, k₀)` entry of `empGramF f xSeq` equals `1`. -/
theorem empGramF_bias_apply [NeZero M] [NeZero n] {f : X → Fin M → Fin K → ℝ} {k₀ : Fin K}
    (hBias : HasBiasPadding f k₀) (xSeq : Fin n → X) :
    empGramF f xSeq k₀ k₀ = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [empGramF_eq_sum_gramF]
  simp [Matrix.sum_apply, gramF_bias_apply hBias, hn_ne]

/-- Under positive definiteness of `\mathbf{F}_n(x^n)` and the bias-padding normalization
`f_{k_0}(x, y) = 1 / \sqrt{M}`, the largest eigenvalue of
`\mathbf{F}(x_Q) \mathbf{F}_n^{-1}(x^n)` is at least `1`. -/
theorem one_le_maxEigenvalue_gramF_mul_inv_empGramF [NeZero M] [NeZero n]
    (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) (x_Q : X) {k₀ : Fin K}
    (hPos : (empGramF f xSeq).PosDef) (hBias : HasBiasPadding f k₀) :
    1 ≤ maxEigenvalue (gramF f x_Q * (empGramF f xSeq)⁻¹) := by
  let G := empGramF f xSeq
  let F_Q := gramF f x_Q
  let R := CFC.sqrt G
  let S := CFC.sqrt G⁻¹
  have hG_psd : G.PosSemidef := hPos.posSemidef
  have hG_nn : 0 ≤ G := hG_psd.nonneg
  have hGinv_psd : G⁻¹.PosSemidef := hPos.inv.posSemidef
  have hR_herm : R.IsHermitian := (CFC.sqrt_nonneg G).posSemidef.isHermitian
  have hS_herm : S.IsHermitian := (CFC.sqrt_nonneg G⁻¹).posSemidef.isHermitian
  have hR_sq : R * R = G := by
    rw [← sq]
    exact CFC.sq_sqrt G
  have hS_eq : S = R⁻¹ := (hG_psd.inv_sqrt).symm
  have hR_det : IsUnit R.det := by
    have hdet : R.det * R.det = G.det := by rw [← det_mul, hR_sq]
    have hG_det : G.det ≠ 0 := hPos.det_pos.ne'
    refine isUnit_iff_ne_zero.mpr ?_
    intro h0
    apply hG_det
    rw [← hdet, h0, zero_mul]
  have hSR : S * R = 1 := by
    rw [hS_eq]
    exact Matrix.nonsing_inv_mul R hR_det
  let e : Fin K → ℝ := Pi.single k₀ 1
  let u : Fin K → ℝ := R *ᵥ e
  have hSu : S *ᵥ u = e := by
    dsimp [u]
    rw [mulVec_mulVec, hSR, one_mulVec]
  have he_FQ : e ⬝ᵥ (F_Q *ᵥ e) = 1 := by
    simpa [e, F_Q, Pi.single_apply] using gramF_bias_apply hBias x_Q
  have he_G : e ⬝ᵥ (G *ᵥ e) = 1 := by
    simpa [e, G, Pi.single_apply] using empGramF_bias_apply hBias xSeq
  have hu_norm : u ⬝ᵥ u = 1 := by
    have hRT : Rᵀ = R := hR_herm.eq
    calc u ⬝ᵥ u = (R *ᵥ e) ⬝ᵥ (R *ᵥ e) := rfl
      _ = (Rᵀ *ᵥ (R *ᵥ e)) ⬝ᵥ e := by rw [dotProduct_mulVec, mulVec_transpose]
      _ = e ⬝ᵥ (G *ᵥ e) := by rw [dotProduct_comm, hRT, mulVec_mulVec, hR_sq]
      _ = 1 := he_G
  have hu_quad : u ⬝ᵥ ((S * F_Q * S) *ᵥ u) = 1 := by
    have hST : Sᵀ = S := hS_herm.eq
    calc u ⬝ᵥ ((S * F_Q * S) *ᵥ u)
        = u ⬝ᵥ (S *ᵥ (F_Q *ᵥ (S *ᵥ u))) := by rw [← mulVec_mulVec, ← mulVec_mulVec]
      _ = (Sᵀ *ᵥ u) ⬝ᵥ (F_Q *ᵥ (S *ᵥ u)) := by rw [dotProduct_mulVec, mulVec_transpose]
      _ = e ⬝ᵥ (F_Q *ᵥ e) := by rw [hST, hSu]
      _ = 1 := he_FQ
  have hSym_herm : (S * F_Q * S).IsHermitian :=
    (posSemidef_mul_mul_self_of_isHermitian (posSemidef_gramF f x_Q) hS_herm).isHermitian
  have hRayleigh := dotProduct_mulVec_le_maxEigenvalue hSym_herm u
  rw [hu_quad, hu_norm, mul_one] at hRayleigh
  rw [maxEigenvalue_mul_eq_maxEigenvalue_sqrt_mul_mul_sqrt F_Q hGinv_psd]
  exact hRayleigh

/-- Under the assumptions of `one_le_maxEigenvalue_gramF_mul_inv_empGramF`, equality
`\lambda_1(\mathbf{F}(x_Q) \mathbf{F}_n^{-1}(x^n)) = 1` holds if and only if
`\mathbf{F}_n(x^n) - \mathbf{F}(x_Q)` is positive semidefinite. -/
theorem maxEigenvalue_gramF_mul_inv_empGramF_eq_one_iff [NeZero M] [NeZero n]
    (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) (x_Q : X) {k₀ : Fin K}
    (hPos : (empGramF f xSeq).PosDef) (hBias : HasBiasPadding f k₀) :
    maxEigenvalue (gramF f x_Q * (empGramF f xSeq)⁻¹) = 1 ↔
      (empGramF f xSeq - gramF f x_Q).PosSemidef := by
  have : Nonempty (Fin K) := ⟨k₀⟩
  let G := empGramF f xSeq
  let F_Q := gramF f x_Q
  let R := CFC.sqrt G
  let S := CFC.sqrt G⁻¹
  have hG_psd : G.PosSemidef := hPos.posSemidef
  have hG_nn : 0 ≤ G := hG_psd.nonneg
  have hGinv_psd : G⁻¹.PosSemidef := hPos.inv.posSemidef
  have hR_herm : R.IsHermitian := (CFC.sqrt_nonneg G).posSemidef.isHermitian
  have hS_herm : S.IsHermitian := (CFC.sqrt_nonneg G⁻¹).posSemidef.isHermitian
  have hRT : Rᵀ = R := hR_herm.eq
  have hST : Sᵀ = S := hS_herm.eq
  have hR_sq : R * R = G := by
    rw [← sq]
    exact CFC.sq_sqrt G
  have hS_eq : S = R⁻¹ := (hG_psd.inv_sqrt).symm
  have hR_det : IsUnit R.det := by
    have hdet : R.det * R.det = G.det := by rw [← det_mul, hR_sq]
    have hG_det : G.det ≠ 0 := hPos.det_pos.ne'
    refine isUnit_iff_ne_zero.mpr ?_
    intro h0
    apply hG_det
    rw [← hdet, h0, zero_mul]
  have hSR : S * R = 1 := by
    rw [hS_eq]
    exact Matrix.nonsing_inv_mul R hR_det
  have hRS : R * S = 1 := by
    rw [hS_eq]
    exact Matrix.mul_nonsing_inv R hR_det
  have hSym_herm : (S * F_Q * S).IsHermitian :=
    (posSemidef_mul_mul_self_of_isHermitian (posSemidef_gramF f x_Q) hS_herm).isHermitian
  have h_ge_one := one_le_maxEigenvalue_gramF_mul_inv_empGramF f xSeq x_Q hPos hBias
  have h_max_eq : maxEigenvalue (F_Q * G⁻¹) = maxEigenvalue (S * F_Q * S) :=
    maxEigenvalue_mul_eq_maxEigenvalue_sqrt_mul_mul_sqrt F_Q hGinv_psd
  have h_quad_S : ∀ v : Fin K → ℝ,
      v ⬝ᵥ ((S * F_Q * S) *ᵥ v) = (S *ᵥ v) ⬝ᵥ (F_Q *ᵥ (S *ᵥ v)) := by
    intro v
    calc v ⬝ᵥ ((S * F_Q * S) *ᵥ v)
        = v ⬝ᵥ (S *ᵥ (F_Q *ᵥ (S *ᵥ v))) := by rw [← mulVec_mulVec, ← mulVec_mulVec]
      _ = (Sᵀ *ᵥ v) ⬝ᵥ (F_Q *ᵥ (S *ᵥ v)) := by rw [dotProduct_mulVec, mulVec_transpose]
      _ = (S *ᵥ v) ⬝ᵥ (F_Q *ᵥ (S *ᵥ v)) := by rw [hST]
  have h_quad_R : ∀ w : Fin K → ℝ, (R *ᵥ w) ⬝ᵥ (R *ᵥ w) = w ⬝ᵥ (G *ᵥ w) := by
    intro w
    calc (R *ᵥ w) ⬝ᵥ (R *ᵥ w)
        = (Rᵀ *ᵥ (R *ᵥ w)) ⬝ᵥ w := by rw [dotProduct_mulVec, mulVec_transpose]
      _ = w ⬝ᵥ (G *ᵥ w) := by rw [dotProduct_comm, hRT, mulVec_mulVec, hR_sq]
  constructor
  · intro hEq
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      ((isHermitian_empGramF f xSeq).sub (isHermitian_gramF f x_Q)) fun w ↦ ?_
    change 0 ≤ w ⬝ᵥ ((G - F_Q) *ᵥ w)
    rw [sub_mulVec, dotProduct_sub, sub_nonneg]
    let v : Fin K → ℝ := R *ᵥ w
    have hSv : S *ᵥ v = w := by
      dsimp [v]
      rw [mulVec_mulVec, hSR, one_mulVec]
    have hRayleigh := dotProduct_mulVec_le_maxEigenvalue hSym_herm v
    rw [← h_max_eq, hEq, one_mul, h_quad_S v, hSv, h_quad_R w] at hRayleigh
    exact hRayleigh
  · intro hSub
    refine le_antisymm ?_ h_ge_one
    rw [h_max_eq]
    refine maxEigenvalue_le_of_dotProduct_mulVec_le hSym_herm fun v ↦ ?_
    rw [one_mul, h_quad_S v]
    let w : Fin K → ℝ := S *ᵥ v
    have hRw : R *ᵥ w = v := by
      dsimp [w]
      rw [mulVec_mulVec, hRS, one_mulVec]
    have h_nonneg : 0 ≤ w ⬝ᵥ ((G - F_Q) *ᵥ w) := hSub.dotProduct_mulVec_nonneg w
    rw [sub_mulVec, dotProduct_sub, sub_nonneg] at h_nonneg
    have h_vnorm : v ⬝ᵥ v = w ⬝ᵥ (G *ᵥ w) := by
      rw [← h_quad_R w, hRw]
    linarith

/-- Sufficient condition for `\lambda_1(\mathbf{F}(x_Q) \mathbf{F}_n^{-1}(x^n)) = 1`:
equality holds whenever `\mathbf{F}_n(x^n) = \mathbf{F}(x_Q)`. -/
theorem maxEigenvalue_gramF_mul_inv_empGramF_eq_one_of_empGramF_eq
    [NeZero M] [NeZero n]
    (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) (x_Q : X) {k₀ : Fin K}
    (hPos : (empGramF f xSeq).PosDef) (hBias : HasBiasPadding f k₀)
    (hEq : empGramF f xSeq = gramF f x_Q) :
    maxEigenvalue (gramF f x_Q * (empGramF f xSeq)⁻¹) = 1 := by
  rw [maxEigenvalue_gramF_mul_inv_empGramF_eq_one_iff f xSeq x_Q hPos hBias, hEq, sub_self]
  exact PosSemidef.zero

/-- If every demonstration input equals the query input (`∀ i, xSeq i = x_Q`), then
`\mathbf{F}_n(x^n) = \mathbf{F}(x_Q)`. -/
theorem empGramF_eq_gramF_of_const [NeZero n]
    (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) (x_Q : X)
    (hConst : ∀ i : Fin n, xSeq i = x_Q) :
    empGramF f xSeq = gramF f x_Q := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [empGramF_eq_sum_gramF]
  simp_rw [hConst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]
  exact inv_smul_smul₀ hn_ne (gramF f x_Q)

/-- Sufficient condition for `\lambda_1(\mathbf{F}(x_Q) \mathbf{F}_n^{-1}(x^n)) = 1`:
equality holds whenever every demonstration input equals `x_Q`. -/
theorem maxEigenvalue_gramF_mul_inv_empGramF_eq_one_of_const
    [NeZero M] [NeZero n]
    (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) (x_Q : X) {k₀ : Fin K}
    (hPos : (empGramF f xSeq).PosDef) (hBias : HasBiasPadding f k₀)
    (hConst : ∀ i : Fin n, xSeq i = x_Q) :
    maxEigenvalue (gramF f x_Q * (empGramF f xSeq)⁻¹) = 1 :=
  maxEigenvalue_gramF_mul_inv_empGramF_eq_one_of_empGramF_eq f xSeq x_Q hPos hBias
    (empGramF_eq_gramF_of_const f xSeq x_Q hConst)

/-- Single-demonstration (`n = 1`) equality condition:
`\lambda_1(\mathbf{F}(x_Q) \mathbf{F}_1^{-1}(x^1)) = 1` holds when `xSeq 0 = x_Q`. -/
theorem maxEigenvalue_gramF_mul_inv_empGramF_eq_one_of_single_eq
    [NeZero M] (f : X → Fin M → Fin K → ℝ) (xSeq : Fin 1 → X) (x_Q : X) {k₀ : Fin K}
    (hPos : (empGramF f xSeq).PosDef) (hBias : HasBiasPadding f k₀)
    (hx : xSeq 0 = x_Q) :
    maxEigenvalue (gramF f x_Q * (empGramF f xSeq)⁻¹) = 1 :=
  maxEigenvalue_gramF_mul_inv_empGramF_eq_one_of_const f xSeq x_Q hPos hBias
    (fun i ↦ by rw [Fin.eq_zero i, hx])

end SimilarityScoreBounds

end Papers.arxiv_2509_20882
