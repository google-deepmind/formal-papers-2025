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

import PaperLib.Analysis.Matrix.SchattenNorm
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Positive-Definite and Rank-Deficient PSD Inverse Perturbation Bounds (`arXiv:2510.25571v1`)

This module formalizes the classical perturbation bounds from Appendix A and Appendix G together
with the main spectrum-adaptive contour bootstrapping perturbation bound for symmetric positive
definite (and rank-deficient positive semidefinite) matrices under standard Lean axioms:
1. Classical Weyl eigenvalue and singular-value perturbation inequalities (Appendix G).
2. Classical Eckart–Young–Mirsky low-rank perturbation bound (Theorem G.1, Appendix G).
3. Full-rank inverse perturbation (`p = n`) and the Eckart–Young–Mirsky–Neumann (EYM–N) baseline
   bound (Theorem A.1, Appendix A, and Eq. (2)).
4. **Theorem 2.1**: main contour bootstrapping perturbation bound for
   `‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖` (`1 ≤ p < n`, covering both `δ_{n-p} = 0`
   and `0 < δ_{n-p}`), plus the full-rank specialization `p = n` and unified `1 ≤ p ≤ n` bound.
5. **Remark 4.7**: extension to rank-deficient PSD matrices `A` of rank `r`
   (`1 ≤ p ≤ r ≤ n`), identifying `A.pinv.truncatedSVD p` and the perturbed Riesz projection of
   `(A + E)†` onto `{λ̃_r, ..., λ̃_{r-p+1}}`, including the boundary case `p = r`.

## Main declarations

- `weyl_eigenvalues₀_inequality`, `weyl_singularValue_inequality`: Weyl perturbation bounds.
- `eckartYoungMirsky_perturbation_bound`: Theorem G.1.
- `posDef_perturbation_bound_fullRank`: full-rank (`p = n`) inverse perturbation bound.
- `eyn_posDef_perturbation_bound`: Theorem A.1 / Eq. (2).
- `posDef_perturbation_bound`, `posDef_perturbation_bound_of_le`: Theorem 2.1
  for `1 ≤ p < n` and unified `1 ≤ p ≤ n`.
- `isHermitian_pinv_eq_cfc_inv`, `psd_pinv_truncatedSVD_eq_cfc`,
  `psd_rankDeficient_contour_perturbation_bound`, `psd_rankDeficient_pinv_perturbation_bound`,
  `psd_rankDeficient_p_eq_r_contour_perturbation_bound`: Remark 4.7.

## Source correspondence

- `inverse-arxiv.tex`, lines 490–524, 593–775, 974–976,
  1349–1396, and 1906–1920.

## Formalization notes

None in this module.
-/

public section

open Complex MeasureTheory Set
open scoped ComplexOrder InnerProductSpace Interval Matrix MatrixOrder Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2510_25571

/-! ### 1. Classical Weyl and Eckart–Young–Mirsky Perturbation Bounds -/

section ClassicalBounds

/-- **Weyl's eigenvalue perturbation inequality** (`inverse-arxiv.tex`, Appendix G, lines
1914–1920): for real symmetric `A, E`, `|λ_i(A + E) - λ_i(A)| ≤ ‖E‖`. -/
theorem weyl_eigenvalues₀_inequality {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A E : Matrix ι ι ℝ} (hA : A.IsHermitian) (hE : E.IsHermitian)
    (i : Fin (Fintype.card ι)) :
    |(hA.add hE).eigenvalues₀ i - hA.eigenvalues₀ i| ≤ ‖E‖ := by
  simpa using (hA.add hE).abs_eigenvalues₀_sub_le_norm hA i

/-- **Weyl's singular-value perturbation inequality** (`inverse-arxiv.tex`, Appendix G, lines
1914–1920): for real matrices `A, E`, `|σ_k(A + E) - σ_k(A)| ≤ ‖E‖`. -/
theorem weyl_singularValue_inequality {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A E : Matrix m n ℝ) (k : ℕ) :
    |(A + E).singularValue k - A.singularValue k| ≤ ‖E‖ := by
  simpa [Matrix.spectralNorm_eq_l2OpNorm] using Matrix.abs_singularValue_sub_le (A + E) A k

/-- **Classical Eckart–Young–Mirsky perturbation bound** (Theorem G.1, `inverse-arxiv.tex`,
Appendix G, lines 1906–1912): for arbitrary `A, E : Matrix m n ℝ` and `p : ℕ`,
`‖(A + E).truncatedSVD p - A.truncatedSVD p‖ ≤ 2 * (A.singularValue p + ‖E‖)`. -/
theorem eckartYoungMirsky_perturbation_bound {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A E : Matrix m n ℝ) (p : ℕ) :
    ‖(A + E).truncatedSVD p - A.truncatedSVD p‖ ≤ 2 * (A.singularValue p + ‖E‖) := by
  have hsplit : (A + E).truncatedSVD p - A.truncatedSVD p =
      -((A + E) - (A + E).truncatedSVD p) + E + (A - A.truncatedSVD p) := by
    abel
  have htri : ‖(A + E).truncatedSVD p - A.truncatedSVD p‖ ≤
      ‖(A + E) - (A + E).truncatedSVD p‖ + ‖E‖ + ‖A - A.truncatedSVD p‖ := by
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact (norm_add_le _ _).trans (add_le_add (norm_neg _).le le_rfl)
  have h1 : ‖(A + E) - (A + E).truncatedSVD p‖ = (A + E).singularValue p := by
    rw [Matrix.l2_opNorm_sub_truncatedSVD, Matrix.singularValue_def]
  have h2 : ‖A - A.truncatedSVD p‖ = A.singularValue p := by
    rw [Matrix.l2_opNorm_sub_truncatedSVD, Matrix.singularValue_def]
  have hweyl : (A + E).singularValue p ≤ A.singularValue p + ‖E‖ := by
    linarith [(abs_le.mp (weyl_singularValue_inequality A E p)).2]
  linarith

end ClassicalBounds

/-! ### 2. Full-Rank Inverse Bound and Eckart–Young–Mirsky–Neumann Baseline -/

section EYNBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Full-rank specialization (`p = n`, `inverse-arxiv.tex`, line 523) and Neumann expansion inverse
perturbation bound: under `4 * ‖E‖ ≤ λ_min(A)`, truncation at `n` is exact and
`‖(A + E)⁻¹ - A⁻¹‖ ≤ 4 * ‖E‖ / (3 * λ_min(A)^2) ≤ 4 * ‖E‖ / λ_min(A)^2`. -/
theorem posDef_perturbation_bound_fullRank {A E : Matrix ι ι ℝ}
    (hA : A.PosDef) (hE : E.IsHermitian)
    (hpert : 4 * ‖E‖ ≤ hA.isHermitian.minEigenvalue) :
    ((A + E)⁻¹).truncatedSVD (Fintype.card ι) = (A + E)⁻¹ ∧
      (A⁻¹).truncatedSVD (Fintype.card ι) = A⁻¹ ∧
      ‖(A + E)⁻¹ - A⁻¹‖ ≤ 4 * ‖E‖ / (3 * hA.isHermitian.minEigenvalue ^ 2) ∧
      ‖(A + E)⁻¹ - A⁻¹‖ ≤ 4 * ‖E‖ / hA.isHermitian.minEigenvalue ^ 2 := by
  have hAB : ‖A - (A + E)‖ ≤ (1 / 4 : ℝ) * hA.isHermitian.minEigenvalue := by
    rw [sub_add_cancel_left, norm_neg]
    linarith
  have hinv := hA.l2_opNorm_inv_sub_inv_le (hA.isHermitian.add hE) (b := 1 / 4) (by norm_num) hAB
  rw [sub_add_cancel_left, norm_neg] at hinv
  have hlam_ne : hA.isHermitian.minEigenvalue ≠ 0 := hA.minEigenvalue_pos.ne'
  have hbound1 : ‖(A + E)⁻¹ - A⁻¹‖ ≤
      4 * ‖E‖ / (3 * hA.isHermitian.minEigenvalue ^ 2) := by
    refine hinv.trans_eq ?_
    field_simp [hlam_ne]
    ring
  have hbound2 : 4 * ‖E‖ / (3 * hA.isHermitian.minEigenvalue ^ 2) ≤
      4 * ‖E‖ / hA.isHermitian.minEigenvalue ^ 2 := by
    have hsq_pos : 0 < hA.isHermitian.minEigenvalue ^ 2 := sq_pos_of_pos hA.minEigenvalue_pos
    exact div_le_div_of_nonneg_left (by positivity) hsq_pos (by nlinarith)
  exact ⟨PaperLib.Matrix.truncatedSVD_of_card_right_le _ le_rfl,
    PaperLib.Matrix.truncatedSVD_of_card_right_le _ le_rfl, hbound1, hbound1.trans hbound2⟩

/-- **Theorem A.1 (Eckart–Young–Mirsky–Neumann bound)** (`inverse-arxiv.tex`,
Appendix A, lines 1349–1354, and Eq. (2), lines 490–494): for positive definite `A`,
symmetric `E`, `1 ≤ p < n`, and `4 * ‖E‖ ≤ λ_n`,
`‖((A + E)⁻¹)_p - A⁻¹_p‖ ≤ 2 * (‖(A + E)⁻¹ - A⁻¹‖ + λ_{n-p}⁻¹) ≤`
`8 * ‖E‖ / (3 * λ_n^2) + 2 / λ_{n-p}`. -/
theorem eyn_posDef_perturbation_bound {A E : Matrix ι ι ℝ}
    (hA : A.PosDef) (hE : E.IsHermitian)
    {p : ℕ} (hp1 : 1 ≤ p) (hp_lt : p < Fintype.card ι)
    (hpert : 4 * ‖E‖ ≤ hA.isHermitian.minEigenvalue) :
    ‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤
        2 * (‖(A + E)⁻¹ - A⁻¹‖ +
          (hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩)⁻¹) ∧
      ‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤
        8 * ‖E‖ / (3 * hA.isHermitian.minEigenvalue ^ 2) +
          2 / hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ := by
  have hEY := eckartYoungMirsky_perturbation_bound A⁻¹ ((A + E)⁻¹ - A⁻¹) p
  rw [add_sub_cancel] at hEY
  have hsing : A⁻¹.singularValue p =
      (hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩)⁻¹ := by
    let k : Fin (Fintype.card ι) := ⟨p, hp_lt⟩
    rw [Matrix.singularValue_def]
    change (Matrix.toEuclideanLin A⁻¹).singularValues k = _
    rw [Matrix.singularValues_toEuclideanLin_of_posSemidef hA.inv.posSemidef k,
      hA.eigenvalues₀_inv k, hA.isHermitian.eigenvaluesInc_def k]
    congr 2
  have h1 : ‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤
      2 * (‖(A + E)⁻¹ - A⁻¹‖ +
        (hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩)⁻¹) := by
    rw [hsing] at hEY
    linarith
  have hfull := (posDef_perturbation_bound_fullRank hA hE hpert).2.2.1
  have h2 : ‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤
      8 * ‖E‖ / (3 * hA.isHermitian.minEigenvalue ^ 2) +
        2 / hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ := by
    calc ‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖
        ≤ 2 * (‖(A + E)⁻¹ - A⁻¹‖ +
            (hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩)⁻¹) := h1
      _ ≤ 2 * (4 * ‖E‖ / (3 * hA.isHermitian.minEigenvalue ^ 2) +
            (hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩)⁻¹) := by
          gcongr
      _ = 8 * ‖E‖ / (3 * hA.isHermitian.minEigenvalue ^ 2) +
            2 / hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ := by
          ring
  exact ⟨h1, h2⟩

end EYNBound

/-! ### 3. Unified First-Order Contour Integral Bound & Cauchy Helpers -/

section ContourHelpers

private lemma posSemidef_eigenvalues₀_pos_of_rank_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {r : ℕ} (hrank : A.rank = r) :
    (∀ i : Fin (Fintype.card ι), (i : ℕ) < r → 0 < hA.isHermitian.eigenvalues₀ i) ∧
      (∀ i : Fin (Fintype.card ι), r ≤ (i : ℕ) → hA.isHermitian.eigenvalues₀ i = 0) := by
  have hbot : ∀ i : Fin (Fintype.card ι), r ≤ (i : ℕ) → hA.isHermitian.eigenvalues₀ i = 0 :=
    fun i hi ↦ hA.eigenvalues₀_eq_zero_of_rank_le hrank.le i hi
  refine ⟨fun i hi ↦ ?_, hbot⟩
  by_contra hnot
  have h0 : hA.isHermitian.eigenvalues₀ i = 0 :=
    le_antisymm (not_lt.mp hnot) (hA.eigenvalues₀_nonneg i)
  have hle_i : A.rank ≤ (i : ℕ) := by
    rw [hA.rank_le_iff_eigenvalues₀_eq_zero]
    intro j hj
    refine le_antisymm ?_ (hA.eigenvalues₀_nonneg j)
    exact (hA.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hj : i ≤ j)).trans_eq h0
  omega

private lemma contourF1_rankR_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (E : Matrix ι ι ℝ)
    {p r : ℕ} (hp1 : 1 ≤ p) (hpr : p < r) (hr_le : r ≤ Fintype.card ι)
    (htop : ∀ i : Fin (Fintype.card ι), (i : ℕ) < r → 0 < hA.isHermitian.eigenvalues₀ i)
    (hbot : ∀ i : Fin (Fintype.card ι), r ≤ (i : ℕ) → hA.isHermitian.eigenvalues₀ i = 0)
    (hgap_pos : 0 < eigGap hA.isHermitian (r - p - 1)) :
    let hAh := hA.isHermitian
    let x₀ := hAh.eigenvalues₀ ⟨r - 1, by omega⟩ / 2
    let x₁ := hAh.eigenvalues₀ ⟨r - p, by omega⟩ + eigGap hAh (r - p - 1) / 2
    let T := 2 * hAh.eigenvalues₀ ⟨0, by omega⟩
    2 * contourF1 A E x₀ x₁ T ≤
      4 * ‖E‖ / (hAh.eigenvalues₀ ⟨r - 1, by omega⟩) ^ 2 +
        5 * ‖E‖ / (hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ * eigGap hAh (r - p - 1)) := by
  intro hAh x₀ x₁ T
  have hAh' : A.IsHermitian := hAh
  have hlamr_pos : 0 < hAh.eigenvalues₀ ⟨r - 1, by omega⟩ := htop _ (by dsimp; omega)
  have hlamrp_pos : 0 < hAh.eigenvalues₀ ⟨r - p, by omega⟩ := htop _ (by dsimp; omega)
  have hlamrpm_pos : 0 < hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ := htop _ (by dsimp; omega)
  have hx₀_pos : 0 < x₀ := div_pos hlamr_pos zero_lt_two
  have hgap_eq : eigGap hAh (r - p - 1) =
      hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ - hAh.eigenvalues₀ ⟨r - p, by omega⟩ := by
    rw [eigGap_of_lt hAh (by omega)]
    congr 2; ext; dsimp; omega
  have hx₁_pos : 0 < x₁ := by dsimp [x₁]; linarith
  have hx₀_le_x₁ : x₀ ≤ x₁ := by
    have hle : hAh.eigenvalues₀ ⟨r - 1, by omega⟩ ≤ hAh.eigenvalues₀ ⟨r - p, by omega⟩ :=
      hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
    dsimp [x₀, x₁]; linarith
  have hlam0_ge : hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ ≤ hAh.eigenvalues₀ ⟨0, by omega⟩ :=
    hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
  have hT_pos : 0 < T := by dsimp [T]; linarith
  have hdist_x0 : ∀ i : ι, x₀ ≤ |x₀ - hAh.eigenvalues i| := by
    intro i
    obtain ⟨k, rfl⟩ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).surjective i
    rw [hAh'.eigenvalues_apply_equivOfCardEq]
    rcases lt_or_ge (k : ℕ) r with hk | hk
    · have hle : hAh.eigenvalues₀ ⟨r - 1, by omega⟩ ≤ hAh.eigenvalues₀ k :=
        hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
      rw [abs_sub_comm, abs_of_nonneg (by dsimp [x₀]; linarith)]
      dsimp [x₀]; linarith
    · rw [hbot k hk, sub_zero, abs_of_pos hx₀_pos]
  have hM1 : vertFirstOrderM A E x₀ T ≤
      4 * π * ‖E‖ / (hAh.eigenvalues₀ ⟨r - 1, by omega⟩) ^ 2 := by
    have hbase := vertFirstOrderM_le_of_dist_ge hAh' E hx₀_pos.ne' hx₀_pos hT_pos.le hdist_x0
    rw [abs_of_pos hx₀_pos] at hbase
    refine hbase.trans_eq ?_
    have hne : hAh.eigenvalues₀ ⟨r - 1, by omega⟩ ≠ 0 := hlamr_pos.ne'
    dsimp [x₀]; field_simp [hne]; ring
  have hdist_x1 : ∀ i : ι, eigGap hAh (r - p - 1) / 2 ≤ |x₁ - hAh.eigenvalues i| := by
    intro i
    obtain ⟨k, rfl⟩ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).surjective i
    rw [hAh'.eigenvalues_apply_equivOfCardEq]
    by_cases hk : (k : ℕ) ≤ r - p - 1
    · have hge : hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ ≤ hAh.eigenvalues₀ k :=
        hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hk : k ≤ ⟨r - p - 1, by omega⟩)
      rw [abs_sub_comm, abs_of_nonneg (by dsimp [x₁]; linarith [hgap_eq])]
      dsimp [x₁]; linarith [hgap_eq]
    · have hle : hAh.eigenvalues₀ k ≤ hAh.eigenvalues₀ ⟨r - p, by omega⟩ :=
        hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega) : ⟨r - p, by omega⟩ ≤ k)
      rw [abs_of_nonneg (by dsimp [x₁]; linarith)]
      dsimp [x₁]; linarith
  have hM3 : vertFirstOrderM A E x₁ T ≤
      4 * π * ‖E‖ / (hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ * eigGap hAh (r - p - 1)) := by
    have hbase := vertFirstOrderM_le_of_dist_ge hAh' E hx₁_pos.ne'
      (div_pos hgap_pos zero_lt_two) hT_pos.le hdist_x1
    rw [abs_of_pos hx₁_pos] at hbase
    refine hbase.trans ?_
    have hx1_gt : hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ / 2 ≤ x₁ := by
      dsimp [x₁]; linarith [hgap_eq, hlamrp_pos]
    have hden_pos : 0 < hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ * eigGap hAh (r - p - 1) :=
      mul_pos hlamrpm_pos hgap_pos
    have hprod_le : (hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ * eigGap hAh (r - p - 1)) / 4 ≤
        x₁ * (eigGap hAh (r - p - 1) / 2) := by
      calc (hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ * eigGap hAh (r - p - 1)) / 4
          = (hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ / 2) * (eigGap hAh (r - p - 1) / 2) := by ring
        _ ≤ x₁ * (eigGap hAh (r - p - 1) / 2) :=
            mul_le_mul_of_nonneg_right hx1_gt (by positivity)
    calc π * ‖E‖ / (x₁ * (eigGap hAh (r - p - 1) / 2))
        ≤ π * ‖E‖ / ((hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ * eigGap hAh (r - p - 1)) / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hprod_le
      _ = 4 * π * ‖E‖ / (hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ * eigGap hAh (r - p - 1)) := by
          ring
  have hlen : |x₁ - x₀| ≤ T := by
    have hx1_le : x₁ ≤ hAh.eigenvalues₀ ⟨0, by omega⟩ := by
      dsimp [x₁]; linarith [hgap_eq, hlam0_ge]
    rw [abs_of_nonneg (sub_nonneg.mpr hx₀_le_x₁)]
    dsimp [T]; linarith
  have hN := horizResolventN_le_inv_sq hAh' hT_pos hlen
  have hM2 : horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₀ x₁ T ≤ ‖E‖ / T ^ 2 := by
    calc horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₀ x₁ T
        ≤ ‖E‖ * horizResolventN A x₀ x₁ T := horizArcIntegral_firstOrder_le hAh' E x₀ x₁ hT_pos.ne'
      _ ≤ ‖E‖ * (1 / T ^ 2) := mul_le_mul_of_nonneg_left hN.1 (norm_nonneg E)
      _ = ‖E‖ / T ^ 2 := by ring
  have hM4 : horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₀ x₁ (-T) ≤ ‖E‖ / T ^ 2 := by
    calc horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₀ x₁ (-T)
        ≤ ‖E‖ * horizResolventN A x₀ x₁ (-T) :=
          horizArcIntegral_firstOrder_le hAh' E x₀ x₁ (neg_ne_zero.mpr hT_pos.ne')
      _ ≤ ‖E‖ * (1 / T ^ 2) := mul_le_mul_of_nonneg_left hN.2 (norm_nonneg E)
      _ = ‖E‖ / T ^ 2 := by ring
  have hhoriz_term :
      (2 * π)⁻¹ * (2 * (2 * (‖E‖ / T ^ 2))) ≤
        ‖E‖ / (hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ * eigGap hAh (r - p - 1)) := by
    have hgap_le : eigGap hAh (r - p - 1) ≤ hAh.eigenvalues₀ ⟨0, by omega⟩ := by
      linarith [hgap_eq, hlamrp_pos, hlam0_ge]
    have hden_pos : 0 < hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ * eigGap hAh (r - p - 1) :=
      mul_pos hlamrpm_pos hgap_pos
    have hden_le : hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ * eigGap hAh (r - p - 1) ≤
        2 * π * (T ^ 2 / 4) := by
      have hpi2 : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
      calc hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ * eigGap hAh (r - p - 1)
          ≤ hAh.eigenvalues₀ ⟨0, by omega⟩ ^ 2 := by
            nlinarith [mul_le_mul hlam0_ge hgap_le hgap_pos.le (by linarith)]
        _ = T ^ 2 / 4 := by dsimp [T]; ring
        _ ≤ 2 * π * (T ^ 2 / 4) := by nlinarith [sq_nonneg T]
    calc (2 * π)⁻¹ * (2 * (2 * (‖E‖ / T ^ 2)))
        = ‖E‖ / (2 * π * (T ^ 2 / 4)) := by ring
      _ ≤ ‖E‖ / (hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ * eigGap hAh (r - p - 1)) :=
          div_le_div_of_nonneg_left (norm_nonneg E) hden_pos hden_le
  have hpi_ne : π ≠ 0 := Real.pi_ne_zero
  rw [contourF1_def, rectArcIntegral_def, ← vertFirstOrderM_def, ← vertFirstOrderM_def]
  have hsum :
      vertFirstOrderM A E x₀ T +
        horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₀ x₁ T +
        vertFirstOrderM A E x₁ T +
        horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₀ x₁ (-T) ≤
      4 * π * ‖E‖ / (hAh.eigenvalues₀ ⟨r - 1, by omega⟩) ^ 2 +
        4 * π * ‖E‖ / (hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ * eigGap hAh (r - p - 1)) +
        2 * (‖E‖ / T ^ 2) := by
    linarith
  calc 2 * ((2 * π)⁻¹ *
        (vertFirstOrderM A E x₀ T +
          horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₀ x₁ T +
          vertFirstOrderM A E x₁ T +
          horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₀ x₁ (-T)))
      ≤ 2 * ((2 * π)⁻¹ *
          (4 * π * ‖E‖ / (hAh.eigenvalues₀ ⟨r - 1, by omega⟩) ^ 2 +
            4 * π * ‖E‖ / (hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ * eigGap hAh (r - p - 1)) +
            2 * (‖E‖ / T ^ 2))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) zero_le_two
    _ = 4 * ‖E‖ / (hAh.eigenvalues₀ ⟨r - 1, by omega⟩) ^ 2 +
          4 * ‖E‖ / (hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ * eigGap hAh (r - p - 1)) +
          (2 * π)⁻¹ * (2 * (2 * (‖E‖ / T ^ 2))) := by
        field_simp [hpi_ne]
    _ ≤ 4 * ‖E‖ / (hAh.eigenvalues₀ ⟨r - 1, by omega⟩) ^ 2 +
          4 * ‖E‖ / (hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ * eigGap hAh (r - p - 1)) +
          ‖E‖ / (hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ * eigGap hAh (r - p - 1)) := by
        linarith [hhoriz_term]
    _ = 4 * ‖E‖ / (hAh.eigenvalues₀ ⟨r - 1, by omega⟩) ^ 2 +
          5 * ‖E‖ / (hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ * eigGap hAh (r - p - 1)) := by ring

private lemma scalar_rectContourIntegral_inv_mul_inv_sub' {x₀ x₁ T lam : ℝ}
    (hx : x₀ < x₁) (hT : 0 < T) (h0 : ¬ (x₀ ≤ 0 ∧ 0 ≤ x₁))
    (hlam₀ : lam ≠ x₀) (hlam₁ : lam ≠ x₁) :
    rectContourIntegral (fun z : ℂ ↦ z⁻¹ * (z - (lam : ℂ))⁻¹) x₀ x₁ T =
      if x₀ < lam ∧ lam < x₁ then ((lam : ℂ)⁻¹) else 0 := by
  by_cases hlam : lam = 0
  · subst hlam
    have h0_not : ¬ (x₀ < 0 ∧ 0 < x₁) := fun h ↦ h0 ⟨h.1.le, h.2.le⟩
    simp only [ofReal_zero, sub_zero, h0_not, ↓reduceIte]
    let z₀ : ℂ := (x₀ : ℂ) + (-T : ℝ) * Complex.I
    let z₁ : ℂ := (x₁ : ℂ) + (T : ℂ) * Complex.I
    have hzre0 : z₀.re = x₀ := by simp [z₀]
    have hzim0 : z₀.im = -T := by simp [z₀]
    have hzre1 : z₁.re = x₁ := by simp [z₁]
    have hzim1 : z₁.im = T := by simp [z₁]
    have hz_ne0 : ∀ z ∈ ([[z₀.re, z₁.re]] ×ℂ [[z₀.im, z₁.im]]), z ≠ 0 := by
      intro z hz hzeq
      rw [hzeq, mem_reProdIm, hzre0, hzre1, uIcc_of_le hx.le] at hz
      exact h0 (by simpa using hz.1)
    have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ z⁻¹ * z⁻¹)
        ([[z₀.re, z₁.re]] ×ℂ [[z₀.im, z₁.im]]) :=
      (differentiableOn_id.inv hz_ne0).mul (differentiableOn_id.inv hz_ne0)
    have hsub_front : frontier (Complex.Rectangle z₀ z₁) ⊆
        ([[z₀.re, z₁.re]] ×ℂ [[z₀.im, z₁.im]]) := by
      intro z hz
      rw [mem_frontier_rect_iff hx.le hT.le] at hz
      rw [mem_reProdIm, hzre0, hzre1, hzim0, hzim1,
        uIcc_of_le hx.le, uIcc_of_le (by linarith : -T ≤ T)]
      rcases hz with ⟨hx_in, hy_eq⟩ | ⟨hx_eq, hy_in⟩
      · refine ⟨hx_in, ?_⟩
        rcases hy_eq with hy_eq | hy_eq <;> rw [hy_eq] <;> exact ⟨by linarith, by linarith⟩
      · refine ⟨?_, hy_in⟩
        rcases hx_eq with hx_eq | hx_eq <;> rw [hx_eq] <;> exact ⟨by linarith, by linarith⟩
    have hcont : ContinuousOn (fun z : ℂ ↦ z⁻¹ * z⁻¹) (frontier (Complex.Rectangle z₀ z₁)) :=
      hdiff.continuousOn.mono hsub_front
    have hcg := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (fun z : ℂ ↦ z⁻¹ * z⁻¹) z₀ z₁ hdiff
    rw [hzre0, hzre1, hzim0, hzim1] at hcg
    rw [rectContourIntegral_eq_edges hcont]
    change ((2 * (π : ℂ) * Complex.I)⁻¹) •
      ((∫ x : ℝ in x₀..x₁, ((x : ℂ) + (-T : ℝ) * Complex.I)⁻¹ *
          ((x : ℂ) + (-T : ℝ) * Complex.I)⁻¹) -
        (∫ x : ℝ in x₀..x₁, ((x : ℂ) + (T : ℂ) * Complex.I)⁻¹ *
          ((x : ℂ) + (T : ℂ) * Complex.I)⁻¹) +
        Complex.I • (∫ y : ℝ in (-T)..T, ((x₁ : ℂ) + (y : ℂ) * Complex.I)⁻¹ *
          ((x₁ : ℂ) + (y : ℂ) * Complex.I)⁻¹) -
        Complex.I • (∫ y : ℝ in (-T)..T, ((x₀ : ℂ) + (y : ℂ) * Complex.I)⁻¹ *
          ((x₀ : ℂ) + (y : ℂ) * Complex.I)⁻¹)) = 0
    have hcg' :
        (∫ x : ℝ in x₀..x₁, ((x : ℂ) + (-T : ℝ) * Complex.I)⁻¹ *
            ((x : ℂ) + (-T : ℝ) * Complex.I)⁻¹) -
          (∫ x : ℝ in x₀..x₁, ((x : ℂ) + (T : ℂ) * Complex.I)⁻¹ *
            ((x : ℂ) + (T : ℂ) * Complex.I)⁻¹) +
          Complex.I • (∫ y : ℝ in (-T)..T, ((x₁ : ℂ) + (y : ℂ) * Complex.I)⁻¹ *
            ((x₁ : ℂ) + (y : ℂ) * Complex.I)⁻¹) -
          Complex.I • (∫ y : ℝ in (-T)..T, ((x₀ : ℂ) + (y : ℂ) * Complex.I)⁻¹ *
            ((x₀ : ℂ) + (y : ℂ) * Complex.I)⁻¹) = 0 := by
      simpa only [ofReal_neg] using hcg
    rw [hcg', smul_zero]
  · exact scalar_rectContourIntegral_inv_mul_inv_sub hx hT h0 hlam hlam₀ hlam₁

private lemma matrix_rectContourIntegral_resolvent_eq_cfc' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {x₀ x₁ T : ℝ} (hx : x₀ < x₁) (hT : 0 < T)
    (h0 : ¬ (x₀ ≤ 0 ∧ 0 ≤ x₁)) (heig_x0 : ∀ i : ι, hA.eigenvalues i ≠ x₀)
    (heig_x1 : ∀ i : ι, hA.eigenvalues i ≠ x₁) :
    rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent A z) x₀ x₁ T =
      (cfc (fun s : ℝ ↦ if x₀ < s ∧ s < x₁ then s⁻¹ else 0) A).toComplex := by
  let z₀ : ℂ := (x₀ : ℂ) + (-T : ℝ) * Complex.I
  let z₁ : ℂ := (x₁ : ℂ) + (T : ℂ) * Complex.I
  let S := frontier (Complex.Rectangle z₀ z₁)
  have h0_ne_x0 : (0 : ℝ) ≠ x₀ := fun h ↦ h0 ⟨h ▸ le_rfl, h ▸ hx.le⟩
  have h0_ne_x1 : (0 : ℝ) ≠ x₁ := fun h ↦ h0 ⟨h ▸ hx.le, h ▸ le_rfl⟩
  have hz_ne0 : ∀ z ∈ S, z ≠ 0 := by
    intro z hz hzeq
    rw [hzeq, mem_frontier_rect_iff hx.le hT.le] at hz
    rcases hz with ⟨_, h1 | h1⟩ | ⟨h1 | h1, _⟩
    · simp only [zero_im] at h1; linarith
    · simp only [zero_im] at h1; linarith
    · simp only [zero_re] at h1; exact h0_ne_x0 h1
    · simp only [zero_re] at h1; exact h0_ne_x1 h1
  have hz_ne_eig : ∀ z ∈ S, ∀ i : ι, z ≠ (hA.eigenvalues i : ℂ) := by
    intro z hz i hzeq
    rw [hzeq, mem_frontier_rect_iff hx.le hT.le] at hz
    rcases hz with ⟨_, h1 | h1⟩ | ⟨h1 | h1, _⟩
    · simp only [ofReal_im] at h1; linarith
    · simp only [ofReal_im] at h1; linarith
    · simp only [ofReal_re] at h1; exact heig_x0 i h1
    · simp only [ofReal_re] at h1; exact heig_x1 i h1
  let U : Matrix ι ι ℂ := Matrix.toComplex (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  let diagCLM : (ι → ℂ) →L[ℂ] Matrix ι ι ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun d ↦ U * Matrix.diagonal d * Uᴴ
        map_add' := fun d₁ d₂ ↦ by
          have hadd : Matrix.diagonal (d₁ + d₂) = Matrix.diagonal d₁ + Matrix.diagonal d₂ := by
            ext i j; by_cases hij : i = j <;> simp [hij]
          rw [hadd, Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c d ↦ by
          simp only [RingHom.id_apply]
          have hsmul : Matrix.diagonal (c • d) = c • Matrix.diagonal d := by
            ext i j; by_cases hij : i = j <;> simp [hij]
          rw [hsmul, Matrix.mul_smul, Matrix.smul_mul] }
  let g : ℂ → ι → ℂ := fun z i ↦ z⁻¹ * (z - (hA.eigenvalues i : ℂ))⁻¹
  have hg_cont : ContinuousOn g S :=
    continuousOn_pi.mpr fun i ↦ (ContinuousOn.inv₀ continuousOn_id hz_ne0).mul
      (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
        fun z hz ↦ sub_ne_zero.mpr (hz_ne_eig z hz i))
  have hcongr : rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent A z) x₀ x₁ T =
      rectContourIntegral (fun z : ℂ ↦ diagCLM (g z)) x₀ x₁ T := by
    rw [rectContourIntegral_def, rectContourIntegral_def]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hz : Complex.rectBoundary z₀ z₁ t ∈ S := Complex.rectBoundary_mem_frontier t
    congr 1
    rw [complexResolvent_eq_real_eigenvectorUnitary hA (hz_ne_eig _ hz)]
    change (Complex.rectBoundary z₀ z₁ t)⁻¹ •
        (U * Matrix.diagonal (fun i ↦ (Complex.rectBoundary z₀ z₁ t - (hA.eigenvalues i : ℂ))⁻¹) *
          Uᴴ) =
      U * Matrix.diagonal (g (Complex.rectBoundary z₀ z₁ t)) * Uᴴ
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [g, hij]
  have hcfc_toComplex :
      (cfc (fun s : ℝ ↦ if x₀ < s ∧ s < x₁ then s⁻¹ else 0) A).toComplex =
        U * Matrix.diagonal (fun i ↦
          ((if x₀ < hA.eigenvalues i ∧ hA.eigenvalues i < x₁
            then (hA.eigenvalues i)⁻¹ else 0 : ℝ) : ℂ)) * Uᴴ := by
    rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      Matrix.toComplex_mul, Matrix.toComplex_mul]
    change U * (Matrix.diagonal (RCLike.ofReal ∘ _ ∘ hA.eigenvalues)).toComplex *
        ((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ).toComplex = _
    rw [Matrix.toComplex_conjTranspose]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hcongr, ← map_rectContourIntegral diagCLM hg_cont, hcfc_toComplex]
  change U * Matrix.diagonal (rectContourIntegral g x₀ x₁ T) * Uᴴ = _
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    have hproj := map_rectContourIntegral (ContinuousLinearMap.proj (R := ℂ) i) hg_cont
    change (rectContourIntegral g x₀ x₁ T) i =
        rectContourIntegral (fun z ↦ g z i) x₀ x₁ T at hproj
    rw [hproj, scalar_rectContourIntegral_inv_mul_inv_sub' hx hT h0 (heig_x0 i) (heig_x1 i)]
    split_ifs <;> simp
  · simp [hij]

private lemma ne_eigenvalues_on_frontier_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {x₀ x₁ T : ℝ} (hx : x₀ ≤ x₁) (hT : 0 < T)
    (hx0 : ∀ i : ι, hA.eigenvalues i ≠ x₀) (hx1 : ∀ i : ι, hA.eigenvalues i ≠ x₁) :
    ∀ z ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((x₁ : ℂ) + (T : ℂ) * Complex.I)), ∀ i : ι, z ≠ (hA.eigenvalues i : ℂ) := by
  intro z hz i hzeq
  rw [hzeq, mem_frontier_rect_iff hx hT.le] at hz
  rcases hz with ⟨_, h1 | h1⟩ | ⟨h1 | h1, _⟩
  · simp only [ofReal_im] at h1; linarith
  · simp only [ofReal_im] at h1; linarith
  · simp only [ofReal_re] at h1; exact hx0 i h1
  · simp only [ofReal_re] at h1; exact hx1 i h1

end ContourHelpers

/-! ### 4. Main Positive-Definite Contour Perturbation Theorem (Theorem 2.1) -/

section MainPosDefTheorem

/-- **Theorem 2.1 (Main perturbation bound for positive definite matrices)**
(`inverse-arxiv.tex`, lines 509–517): for real symmetric PD `A`, symmetric `E`, `1 ≤ p < n`, and
`4 * ‖E‖ ≤ min λ_n δ_{n-p}` (covering both `δ_{n-p} = 0` and `0 < δ_{n-p}`),
`‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤`
`4 * ‖E‖ / λ_n^2 + 5 * ‖E‖ / (λ_{n-p} * δ_{n-p})`. -/
theorem posDef_perturbation_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A E : Matrix ι ι ℝ} (hA : A.PosDef) (hE : E.IsHermitian)
    {p : ℕ} (hp1 : 1 ≤ p) (hp_lt : p < Fintype.card ι)
    (hpert : 4 * ‖E‖ ≤ min hA.isHermitian.minEigenvalue
      (eigGap hA.isHermitian (Fintype.card ι - p - 1))) :
    ‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤
      4 * ‖E‖ / hA.isHermitian.minEigenvalue ^ 2 +
        5 * ‖E‖ / (hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ *
          eigGap hA.isHermitian (Fintype.card ι - p - 1)) := by
  rcases (eigGap_nonneg hA.isHermitian (Fintype.card ι - p - 1)).eq_or_lt with hgap0 | hgap_pos
  · have hE_le0 : 4 * ‖E‖ ≤ 0 := by
      have := min_le_right hA.isHermitian.minEigenvalue
        (eigGap hA.isHermitian (Fintype.card ι - p - 1))
      linarith
    have hnorm0 : ‖E‖ = 0 := le_antisymm (by linarith) (norm_nonneg E)
    have hE0 : E = 0 := norm_eq_zero.mp hnorm0
    rw [hE0, add_zero, sub_self, norm_zero]
    simp
  · set hAh := hA.isHermitian
    set x₀ := hAh.minEigenvalue / 2
    set x₁ := hAh.eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩ +
      eigGap hAh (Fintype.card ι - p - 1) / 2
    set T := 2 * hAh.maxEigenvalue
    have hAh' : A.IsHermitian := hAh
    have hmin_pos : 0 < hAh.minEigenvalue := hA.minEigenvalue_pos
    have hx₀_pos : 0 < x₀ := div_pos hmin_pos zero_lt_two
    have hgap_eq : eigGap hAh (Fintype.card ι - p - 1) =
        hAh.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ -
          hAh.eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩ := by
      rw [eigGap_of_lt hAh (by omega)]
      congr 2; ext; dsimp; omega
    have hx : x₀ < x₁ := by
      have hle := hAh.minEigenvalue_le_eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩
      dsimp [x₀, x₁]; linarith
    have hT_pos : 0 < T := by
      have hle := hAh.minEigenvalue_le_maxEigenvalue
      dsimp [T]; linarith
    have hET : ‖E‖ ≤ T := by
      have h1 : 4 * ‖E‖ ≤ hAh.minEigenvalue :=
        hpert.trans (min_le_left _ _)
      have h2 := hAh.minEigenvalue_le_maxEigenvalue
      dsimp [T]; linarith
    have hAB : ‖A - (A + E)‖ ≤ (1 / 4 : ℝ) * hAh.minEigenvalue := by
      rw [sub_add_cancel_left, norm_neg]
      linarith [hpert.trans (min_le_left _ _)]
    have hAE_pd : (A + E).PosDef :=
      hA.posDef_of_l2_opNorm_sub_le (hAh'.add hE) (b := 1 / 4) (by norm_num) hAB
    have hAE : (A + E).IsHermitian := hAE_pd.isHermitian
    have hloA : x₀ < hAh.minEigenvalue := by dsimp [x₀]; linarith
    have hsep1A : hAh.eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩ < x₁ := by
      dsimp [x₁]; linarith
    have hsep2A : x₁ < hAh.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ := by
      dsimp [x₁]; linarith [hgap_eq]
    have hloAE : x₀ < hAE.minEigenvalue := by
      have hmin_le := hA.one_sub_mul_minEigenvalue_le (hAh'.add hE) hAB
      dsimp [x₀]; linarith
    have hE_le_gap : 4 * ‖E‖ ≤ eigGap hAh (Fintype.card ι - p - 1) :=
      hpert.trans (min_le_right _ _)
    have hsep1AE : hAE.eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩ < x₁ := by
      have hw := weyl_eigenvalues₀_inequality hAh' hE ⟨Fintype.card ι - p, by omega⟩
      have hw1 : hAE.eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩ ≤
          hAh.eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩ + ‖E‖ := by
        linarith [(abs_le.mp hw).2]
      dsimp [x₁]; linarith
    have hsep2AE : x₁ < hAE.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ := by
      have hw := weyl_eigenvalues₀_inequality hAh' hE ⟨Fintype.card ι - p - 1, by omega⟩
      have hw2 : hAh.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ - ‖E‖ ≤
          hAE.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ := by
        linarith [(abs_le.mp hw).1]
      dsimp [x₁]; linarith [hgap_eq]
    have hrepA := posDef_truncatedSVD_inv_eq_rectContourIntegral hA hx₀_pos hx hT_pos hp1 hp_lt
      hloA hsep1A hsep2A
    have hrepAE := posDef_truncatedSVD_inv_eq_rectContourIntegral hAE_pd hx₀_pos hx hT_pos hp1 hp_lt
      hloAE hsep1AE hsep2AE
    have h0_not : ¬ (x₀ ≤ 0 ∧ 0 ≤ x₁) := fun h ↦ absurd (hx₀_pos.trans_le h.1) (lt_irrefl 0)
    have hne_bd : ∀ {M : Matrix ι ι ℝ} (hM : M.IsHermitian),
        x₀ < hM.minEigenvalue →
        hM.eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩ < x₁ →
        x₁ < hM.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ →
        (∀ i : ι, hM.eigenvalues i ≠ x₀) ∧ (∀ i : ι, hM.eigenvalues i ≠ x₁) := by
      intro M hM h1 h2 h3
      refine ⟨fun i ↦ (h1.trans_le (hM.minEigenvalue_le_eigenvalues i)).ne', fun i heq ↦ ?_⟩
      obtain ⟨k, rfl⟩ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).surjective i
      rw [hM.eigenvalues_apply_equivOfCardEq] at heq
      by_cases hk : (k : ℕ) ≤ Fintype.card ι - p - 1
      · have hge := hM.eigenvalues₀_antitone
          (Fin.mk_le_mk.mpr hk : k ≤ ⟨Fintype.card ι - p - 1, by omega⟩)
        linarith
      · have hle := hM.eigenvalues₀_antitone
          (Fin.mk_le_mk.mpr (by omega) : ⟨Fintype.card ι - p, by omega⟩ ≤ k)
        linarith
    have hbdA := hne_bd hAh' hloA hsep1A hsep2A
    have hbdAE := hne_bd hAE hloAE hsep1AE hsep2AE
    have hF := norm_sub_le_contourF_of_rectContourIntegral hAh' hAE hx hT_pos h0_not
      (ne_eigenvalues_on_frontier_of_ne hAh' hx.le hT_pos hbdA.1 hbdA.2)
      (ne_eigenvalues_on_frontier_of_ne hAE hx.le hT_pos hbdAE.1 hbdAE.2)
      hrepA hrepAE
    have hboot := contourF_le_two_mul_contourF1 hA hE hp1 hp_lt hT_pos hET hgap_pos hpert
    have htop : ∀ i : Fin (Fintype.card ι),
        (i : ℕ) < Fintype.card ι → 0 < hAh.eigenvalues₀ i := fun i _ ↦
      hmin_pos.trans_le (hAh.minEigenvalue_le_eigenvalues₀ i)
    have hbot : ∀ i : Fin (Fintype.card ι),
        Fintype.card ι ≤ (i : ℕ) → hAh.eigenvalues₀ i = 0 := fun i hi ↦
      False.elim (by omega)
    have hf1 := contourF1_rankR_bound hA.posSemidef E hp1 hp_lt le_rfl htop hbot hgap_pos
    dsimp only at hf1
    rw [← hAh.minEigenvalue_eq_eigenvalues₀_last, ← hAh.maxEigenvalue_def] at hf1
    exact hF.trans (hboot.trans hf1)

/-- **Theorem 2.1 (Unified PD perturbation bound for `1 ≤ p ≤ n`)**
(`inverse-arxiv.tex`, lines 509–524): combines `posDef_perturbation_bound_fullRank` (`p = n`) and
`posDef_perturbation_bound` (`1 ≤ p < n`) for all `1 ≤ p ≤ Fintype.card ι`. -/
theorem posDef_perturbation_bound_of_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A E : Matrix ι ι ℝ} (hA : A.PosDef) (hE : E.IsHermitian)
    {p : ℕ} (hp1 : 1 ≤ p) (hp_le : p ≤ Fintype.card ι)
    (hpert : if p = Fintype.card ι then 4 * ‖E‖ ≤ hA.isHermitian.minEigenvalue
      else 4 * ‖E‖ ≤ min hA.isHermitian.minEigenvalue
        (eigGap hA.isHermitian (Fintype.card ι - p - 1))) :
    ‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤
      4 * ‖E‖ / hA.isHermitian.minEigenvalue ^ 2 +
        if hp : p = Fintype.card ι then 0
        else 5 * ‖E‖ / (hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ *
          eigGap hA.isHermitian (Fintype.card ι - p - 1)) := by
  by_cases hp : p = Fintype.card ι
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h] at hpert
    have h0 : (if hp' : p = Fintype.card ι then (0 : ℝ) else
        5 * ‖E‖ / (hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ *
          eigGap hA.isHermitian (Fintype.card ι - p - 1))) = 0 :=
      dite_eq_left_iff.mpr fun h ↦ absurd hp h
    rw [h0, add_zero]
    have hfull := posDef_perturbation_bound_fullRank hA hE hpert
    rw [hp, hfull.1, hfull.2.1]
    exact hfull.2.2.2
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp] at hpert
    have h1 : (if hp' : p = Fintype.card ι then (0 : ℝ) else
        5 * ‖E‖ / (hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ *
          eigGap hA.isHermitian (Fintype.card ι - p - 1))) =
        5 * ‖E‖ / (hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ *
          eigGap hA.isHermitian (Fintype.card ι - p - 1)) :=
      dite_eq_right_iff.mpr fun h ↦ absurd h hp
    rw [h1]
    exact posDef_perturbation_bound hA hE hp1 (lt_of_le_of_ne hp_le hp) hpert

end MainPosDefTheorem

/-! ### 5. Extension to Rank-Deficient PSD Matrices -/

section RankDeficientPSD

/-- For any real symmetric matrix `A`, the Moore–Penrose pseudoinverse `A.pinv` equals
`cfc (fun s : ℝ ↦ s⁻¹) A` (with `0⁻¹ = 0`). -/
theorem isHermitian_pinv_eq_cfc_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    A.pinv = cfc (fun s : ℝ ↦ s⁻¹) A := by
  let U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU2 : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hA_eq : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  have hG_eq : cfc (fun s : ℝ ↦ s⁻¹) A =
      U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹) * Uᵀ := by
    have hcfc := hA.cfc_eq (fun s : ℝ ↦ s⁻¹)
    simpa [U, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose, Function.comp_def] using hcfc
  let G := cfc (fun s : ℝ ↦ s⁻¹) A
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  have hAG : A * G =
      U * Matrix.diagonal (fun i ↦ hA.eigenvalues i * (hA.eigenvalues i)⁻¹) * Uᵀ := by
    calc A * G
        = (U * Matrix.diagonal hA.eigenvalues * Uᵀ) *
            (U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹) * Uᵀ) := by
          dsimp only [G]; rw [hG_eq]
          conv_lhs => arg 1; rw [hA_eq]
      _ = U * (Matrix.diagonal hA.eigenvalues * (Uᵀ * U) *
            Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ hA.eigenvalues i * (hA.eigenvalues i)⁻¹) * Uᵀ := by
          rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  have hGA : G * A =
      U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹ * hA.eigenvalues i) * Uᵀ := by
    calc G * A
        = (U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹) * Uᵀ) *
            (U * Matrix.diagonal hA.eigenvalues * Uᵀ) := by
          dsimp only [G]; rw [hG_eq]
          conv_lhs => arg 2; rw [hA_eq]
      _ = U * (Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹) * (Uᵀ * U) *
            Matrix.diagonal hA.eigenvalues) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹ * hA.eigenvalues i) * Uᵀ := by
          rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc A * G * A
        = (U * Matrix.diagonal (fun i ↦ hA.eigenvalues i * (hA.eigenvalues i)⁻¹) * Uᵀ) *
            (U * Matrix.diagonal hA.eigenvalues * Uᵀ) := by
          conv_lhs => rw [hAG]; arg 2; rw [hA_eq]
      _ = U * (Matrix.diagonal (fun i ↦ hA.eigenvalues i * (hA.eigenvalues i)⁻¹) * (Uᵀ * U) *
            Matrix.diagonal hA.eigenvalues) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
          rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp only [Matrix.diagonal_apply_eq]
            by_cases h0 : hA.eigenvalues i = 0 <;> simp [h0]
          · simp [hij]
      _ = A := hA_eq.symm
  · calc G * A * G
        = (U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹ * hA.eigenvalues i) * Uᵀ) *
            (U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹) * Uᵀ) := by
          conv_lhs => rw [hGA]; arg 2; dsimp only [G]; rw [hG_eq]
      _ = U * (Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹ * hA.eigenvalues i) * (Uᵀ * U) *
            Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹) * Uᵀ := by
          rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp only [Matrix.diagonal_apply_eq]
            by_cases h0 : hA.eigenvalues i = 0 <;> simp [h0]
          · simp [hij]
      _ = G := hG_eq.symm
  · rw [hAG]
    have hU_herm : Uᵀ = Uᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial U).symm
    have hD_herm :
        (Matrix.diagonal (fun i ↦ hA.eigenvalues i * (hA.eigenvalues i)⁻¹)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.diagonal_transpose]
    rw [hU_herm]
    exact Matrix.isHermitian_mul_mul_conjTranspose U hD_herm
  · rw [hGA]
    have hU_herm : Uᵀ = Uᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial U).symm
    have hD_herm :
        (Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹ * hA.eigenvalues i)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.diagonal_transpose]
    rw [hU_herm]
    exact Matrix.isHermitian_mul_mul_conjTranspose U hD_herm

/-- Identification of `A.pinv.truncatedSVD p` with the spectral Riesz projection
`cfc (fun s : ℝ ↦ if x₀ < s ∧ s < x₁ then s⁻¹ else 0) A` for a PSD matrix `A` of rank `r` when
`1 ≤ p < r ≤ n` and `0 < δ_{r-p}` (`inverse-arxiv.tex`, Remark 4.7, lines
974–976). -/
theorem psd_pinv_truncatedSVD_eq_cfc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {p r : ℕ}
    (hrank : A.rank = r) (hp1 : 1 ≤ p) (hpr : p < r) (hr_le : r ≤ Fintype.card ι)
    (hgap_pos : 0 < eigGap hA.isHermitian (r - p - 1)) :
    let hAh := hA.isHermitian
    let x₀ := hAh.eigenvalues₀ ⟨r - 1, by omega⟩ / 2
    let x₁ := hAh.eigenvalues₀ ⟨r - p, by omega⟩ + eigGap hAh (r - p - 1) / 2
    A.pinv.truncatedSVD p = cfc (fun s : ℝ ↦ if x₀ < s ∧ s < x₁ then s⁻¹ else 0) A := by
  intro hAh x₀ x₁
  have hAh' : A.IsHermitian := hAh
  obtain ⟨htop, hbot⟩ := posSemidef_eigenvalues₀_pos_of_rank_eq hA hrank
  have hlamr_pos : 0 < hAh.eigenvalues₀ ⟨r - 1, by omega⟩ := htop _ (by dsimp; omega)
  have hgap_eq : eigGap hAh (r - p - 1) =
      hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ - hAh.eigenvalues₀ ⟨r - p, by omega⟩ := by
    rw [eigGap_of_lt hAh (by omega)]
    congr 2; ext; dsimp; omega
  have hx₀_pos : 0 < x₀ := div_pos hlamr_pos zero_lt_two
  have hx₁_pos : 0 < x₁ := by
    have hle : hAh.eigenvalues₀ ⟨r - 1, by omega⟩ ≤ hAh.eigenvalues₀ ⟨r - p, by omega⟩ :=
      hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
    dsimp [x₁]; linarith
  have hsep1 : hAh.eigenvalues₀ ⟨r - p, by omega⟩ < x₁ := by dsimp [x₁]; linarith
  have hsep2 : x₁ < hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ := by
    dsimp [x₁]; linarith [hgap_eq]
  have hPinv_eq : A.pinv = cfc (fun s : ℝ ↦ s⁻¹) A := isHermitian_pinv_eq_cfc_inv hAh'
  have hPinv_psd : A.pinv.PosSemidef := by
    rw [hPinv_eq]
    refine Matrix.posSemidef_cfc_of_nonneg fun s hs ↦ ?_
    obtain ⟨i, rfl⟩ := hAh'.spectrum_real_eq_range_eigenvalues ▸ hs
    exact inv_nonneg.mpr (hA.eigenvalues_nonneg i)
  let swapFun : Fin (Fintype.card ι) → Fin (Fintype.card ι) := fun k ↦
    if hk : (k : ℕ) < r then ⟨r - 1 - k, by omega⟩ else k
  have hswap_inv : Function.Involutive swapFun := fun k ↦ by
    dsimp only [swapFun]
    by_cases hk : (k : ℕ) < r
    · simp only [hk, ↓reduceDIte]
      have hlt : r - 1 - (k : ℕ) < r := by omega
      simp only [hlt, ↓reduceDIte]
      ext; dsimp; omega
    · simp only [hk, ↓reduceDIte]
  let σ : Equiv.Perm (Fin (Fintype.card ι)) := hswap_inv.toPerm
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hAh'
  let b := hT.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := ι))
  let w := b.reindex σ
  let μ : Fin (Fintype.card ι) → ℝ := fun k ↦
    if hk : (k : ℕ) < r then (hAh.eigenvalues₀ ⟨r - 1 - k, by omega⟩)⁻¹ else 0
  have hμ_anti : Antitone μ := fun k₁ k₂ hk ↦ by
    dsimp only [μ]
    by_cases h₂ : (k₂ : ℕ) < r
    · have h₁ : (k₁ : ℕ) < r := lt_of_le_of_lt hk h₂
      simp only [h₁, h₂, ↓reduceDIte]
      have hle : r - 1 - (k₂ : ℕ) ≤ r - 1 - (k₁ : ℕ) := by omega
      exact inv_anti₀ (htop _ (by dsimp; omega))
        (hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hle))
    · simp only [h₂, ↓reduceDIte]
      split_ifs
      · exact inv_nonneg.mpr (hA.eigenvalues₀_nonneg _)
      · exact le_rfl
  have hw : ∀ k : Fin (Fintype.card ι),
      A.pinv.toEuclideanLin (w k) = (μ k : ℝ) • w k := by
    intro k
    have hσk : σ.symm k = swapFun k := by simp [σ, hswap_inv.toPerm_symm]
    have hbk : A.toEuclideanLin (w k) = (hAh.eigenvalues₀ (swapFun k)) • w k := by
      rw [show w k = b (σ.symm k) from b.reindex_apply σ k, hσk]
      simpa only [Matrix.IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id, id_eq] using
        hT.apply_eigenvectorBasis finrank_euclideanSpace (swapFun k)
    rw [hPinv_eq, hAh'.toEuclideanLin_cfc_apply_of_apply_eq_smul (fun s : ℝ ↦ s⁻¹)
      (μ := hAh.eigenvalues₀ (swapFun k)) (by simpa [RCLike.ofReal_real_eq_id] using hbk)]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    congr 1
    dsimp only [μ, swapFun]
    by_cases hk : (k : ℕ) < r
    · simp [hk]
    · simp only [hk, ↓reduceDIte]
      rw [hbot k (not_lt.mp hk), inv_zero]
  have heig_pinv : ∀ k : Fin (Fintype.card ι),
      hPinv_psd.isHermitian.eigenvalues₀ k = μ k := by
    have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hPinv_psd.isHermitian)
      finrank_euclideanSpace w hμ_anti (fun k ↦ by simpa using hw k)
    intro k
    simpa [Matrix.IsHermitian.eigenvalues₀] using congrFun heq k
  have htol_eq : A.pinv.truncSvdTol x₁⁻¹ = A.pinv.truncatedSVD p := by
    refine Matrix.truncSvdTol_eq_truncatedSVD A.pinv ?_ ?_
    · intro j hj
      have hj_lt : j < Fintype.card ι := by omega
      change (Matrix.toEuclideanLin A.pinv).singularValues (⟨j, hj_lt⟩ : Fin (Fintype.card ι)) ≥
        x₁⁻¹
      rw [Matrix.singularValues_toEuclideanLin_of_posSemidef hPinv_psd ⟨j, hj_lt⟩,
        heig_pinv ⟨j, hj_lt⟩]
      dsimp only [μ]
      have hj_r : j < r := by omega
      simp only [hj_r, ↓reduceDIte]
      have hle_eig : hAh.eigenvalues₀ ⟨r - 1 - j, by omega⟩ ≤
          hAh.eigenvalues₀ ⟨r - p, by omega⟩ :=
        hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
      exact (inv_strictAnti₀ (htop _ (by dsimp; omega)) (hle_eig.trans_lt hsep1)).le
    · have hp_lt : p < Fintype.card ι := by omega
      change (Matrix.toEuclideanLin A.pinv).singularValues (⟨p, hp_lt⟩ : Fin (Fintype.card ι)) <
        x₁⁻¹
      rw [Matrix.singularValues_toEuclideanLin_of_posSemidef hPinv_psd ⟨p, hp_lt⟩,
        heig_pinv ⟨p, hp_lt⟩]
      dsimp only [μ]
      simp only [hpr, ↓reduceDIte]
      have hidx : (⟨r - 1 - p, by omega⟩ : Fin (Fintype.card ι)) = ⟨r - p - 1, by omega⟩ := by
        ext; dsimp; omega
      rw [hidx]
      exact inv_strictAnti₀ hx₁_pos hsep2
  let U : Matrix ι ι ℝ := (hAh.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU_orth : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hAh.eigenvectorUnitary
  have hpinv_svd : A.pinv = U * Matrix.diagonal (fun i ↦ (hAh.eigenvalues i)⁻¹) * Uᴴ := by
    rw [hPinv_eq, hAh.cfc_eq]
    simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id]
    rfl
  have htol_svd := Matrix.truncSvdTol_eq_of_svd (A := A.pinv) (U := U) (V := U)
    (σ := fun i ↦ (hAh.eigenvalues i)⁻¹) hpinv_svd hU_orth hU_orth
    (fun i ↦ inv_nonneg.mpr (hA.eigenvalues_nonneg i)) x₁⁻¹
  rw [← htol_eq, htol_svd, hAh.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
    obtain ⟨k, rfl⟩ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).surjective i
    rw [hAh.eigenvalues_apply_equivOfCardEq]
    rcases lt_or_ge (k : ℕ) r with hk | hk
    · have hk_pos : 0 < hAh.eigenvalues₀ k := htop k hk
      have hinv_pos : 0 < (hAh.eigenvalues₀ k)⁻¹ := inv_pos.mpr hk_pos
      have hge_x0 : x₀ < hAh.eigenvalues₀ k := by
        have hle := hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega) : k ≤ ⟨r - 1, by omega⟩)
        dsimp [x₀]; linarith
      have hne_x1 : hAh.eigenvalues₀ k ≠ x₁ := by
        by_cases hk1 : (k : ℕ) ≤ r - p - 1
        · have hge := hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hk1 : k ≤ ⟨r - p - 1, by omega⟩)
          linarith
        · have hle := hAh.eigenvalues₀_antitone
            (Fin.mk_le_mk.mpr (by omega) : ⟨r - p, by omega⟩ ≤ k)
          linarith
      have hiff : (0 < (hAh.eigenvalues₀ k)⁻¹ ∧ x₁⁻¹ ≤ (hAh.eigenvalues₀ k)⁻¹) ↔
          (x₀ < hAh.eigenvalues₀ k ∧ hAh.eigenvalues₀ k < x₁) := by
        rw [inv_le_inv₀ hx₁_pos hk_pos]
        exact ⟨fun ⟨_, hle⟩ ↦ ⟨hge_x0, lt_of_le_of_ne hle hne_x1⟩,
          fun ⟨_, hlt⟩ ↦ ⟨hinv_pos, hlt.le⟩⟩
      simp only [hiff]
    · rw [hbot k hk, inv_zero]
      have hnot2 : ¬ (x₀ < 0 ∧ 0 < x₁) := fun h ↦ absurd (hx₀_pos.trans h.1) (lt_irrefl 0)
      simp [hnot2]
  · simp [hij]

/-- **Remark 4.7 (Rank-Deficient PSD Contour Perturbation Bound)**
(`inverse-arxiv.tex`, lines 974–976): for a symmetric PSD matrix `A` of rank `r` (`1 ≤ p < r ≤ n`),
symmetric perturbation `E`, and `4 * ‖E‖ ≤ min λ_r δ_{r-p}`, the Riesz spectral projections
`cfc (fun s ↦ if x₀ < s ∧ s < x₁ then s⁻¹ else 0) A` and
`cfc (fun s ↦ if x₀ < s ∧ s < x₁ then s⁻¹ else 0) (A + E)` satisfy
`‖cfc f (A + E) - cfc f A‖ ≤ 4 * ‖E‖ / λ_r^2 + 5 * ‖E‖ / (λ_{r-p} * δ_{r-p})`,
and whenever `0 < δ_{r-p}`, `cfc f A = A.pinv.truncatedSVD p`,
`cfc f (A + E)` is the restriction of `(A + E).pinv` onto `[x₀, x₁]`, and the eigenvalues of
`A + E` inside `(x₀, x₁)` are precisely `λ̃_{r-p}, ..., λ̃_{r-1}`
(1-indexed `λ̃_{r-p+1}, ..., λ̃_r`). -/
theorem psd_rankDeficient_contour_perturbation_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A E : Matrix ι ι ℝ} (hA : A.PosSemidef) (hE : E.IsHermitian) {p r : ℕ}
    (hrank : A.rank = r) (hp1 : 1 ≤ p) (hpr : p < r) (hr_le : r ≤ Fintype.card ι)
    (hpert : 4 * ‖E‖ ≤ min (hA.isHermitian.eigenvalues₀ ⟨r - 1, by omega⟩)
      (eigGap hA.isHermitian (r - p - 1))) :
    let hAh := hA.isHermitian
    let x₀ := hAh.eigenvalues₀ ⟨r - 1, by omega⟩ / 2
    let x₁ := hAh.eigenvalues₀ ⟨r - p, by omega⟩ + eigGap hAh (r - p - 1) / 2
    let f : ℝ → ℝ := fun s ↦ if x₀ < s ∧ s < x₁ then s⁻¹ else 0
    ‖cfc f (A + E) - cfc f A‖ ≤
        4 * ‖E‖ / (hAh.eigenvalues₀ ⟨r - 1, by omega⟩) ^ 2 +
          5 * ‖E‖ / (hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ *
            eigGap hAh (r - p - 1)) ∧
      (0 < eigGap hAh (r - p - 1) →
        cfc f A = A.pinv.truncatedSVD p ∧
        cfc f (A + E) =
          (A + E).pinv * cfc (fun s : ℝ ↦ if x₀ < s ∧ s < x₁ then (1 : ℝ) else 0) (A + E) ∧
        ∀ k : Fin (Fintype.card ι),
          (x₀ < (hAh.add hE).eigenvalues₀ k ∧ (hAh.add hE).eigenvalues₀ k < x₁) ↔
            (r - p ≤ (k : ℕ) ∧ (k : ℕ) < r)) := by
  intro hAh x₀ x₁ f
  have hAh' : A.IsHermitian := hAh
  have hAE : (A + E).IsHermitian := hAh'.add hE
  rcases (eigGap_nonneg hAh (r - p - 1)).eq_or_lt with hgap0 | hgap_pos
  · have hE_le0 : 4 * ‖E‖ ≤ 0 := by
      have := min_le_right (hAh.eigenvalues₀ ⟨r - 1, by omega⟩) (eigGap hAh (r - p - 1))
      linarith
    have hnorm0 : ‖E‖ = 0 := le_antisymm (by linarith) (norm_nonneg E)
    have hE0 : E = 0 := norm_eq_zero.mp hnorm0
    refine ⟨?_, fun hgap ↦ absurd hgap (by linarith)⟩
    rw [hE0, add_zero, sub_self, norm_zero]
    simp
  · obtain ⟨htop, hbot⟩ := posSemidef_eigenvalues₀_pos_of_rank_eq hA hrank
    have hlamr_pos : 0 < hAh.eigenvalues₀ ⟨r - 1, by omega⟩ := htop _ (by dsimp; omega)
    have hgap_eq : eigGap hAh (r - p - 1) =
        hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ - hAh.eigenvalues₀ ⟨r - p, by omega⟩ := by
      rw [eigGap_of_lt hAh (by omega)]
      congr 2; ext; dsimp; omega
    have hx₀_pos : 0 < x₀ := div_pos hlamr_pos zero_lt_two
    have hx : x₀ < x₁ := by
      have hle := hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega) :
        ⟨r - p, by omega⟩ ≤ ⟨r - 1, by omega⟩)
      dsimp [x₀, x₁]; linarith
    have hlam0_ge : hAh.eigenvalues₀ ⟨r - 1, by omega⟩ ≤ hAh.eigenvalues₀ ⟨0, by omega⟩ :=
      hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
    set T := 2 * hAh.eigenvalues₀ ⟨0, by omega⟩
    have hT_pos : 0 < T := by dsimp [T]; linarith
    have h0_not : ¬ (x₀ ≤ 0 ∧ 0 ≤ x₁) := fun h ↦ absurd (hx₀_pos.trans_le h.1) (lt_irrefl 0)
    let δmin := min (hAh.eigenvalues₀ ⟨r - 1, by omega⟩) (eigGap hAh (r - p - 1))
    have hδmin_pos : 0 < δmin := lt_min hlamr_pos hgap_pos
    have hET : ‖E‖ ≤ T := by
      have h1 := hpert.trans (min_le_left _ _)
      dsimp [T]; linarith
    have hAE_mem : ∀ k : Fin (Fintype.card ι),
        (x₀ < hAE.eigenvalues₀ k ∧ hAE.eigenvalues₀ k < x₁) ↔
          (r - p ≤ (k : ℕ) ∧ (k : ℕ) < r) := by
      intro k
      have hw := weyl_eigenvalues₀_inequality hAh' hE k
      have hlo_k : hAh.eigenvalues₀ k - ‖E‖ ≤ hAE.eigenvalues₀ k := by linarith [(abs_le.mp hw).1]
      have hhi_k : hAE.eigenvalues₀ k ≤ hAh.eigenvalues₀ k + ‖E‖ := by linarith [(abs_le.mp hw).2]
      have hE_lam : 4 * ‖E‖ ≤ hAh.eigenvalues₀ ⟨r - 1, by omega⟩ :=
        hpert.trans (min_le_left _ _)
      have hE_gap : 4 * ‖E‖ ≤ eigGap hAh (r - p - 1) := hpert.trans (min_le_right _ _)
      constructor
      · intro ⟨hk_lo, hk_hi⟩
        refine ⟨?_, ?_⟩
        · by_contra! hlt
          have hge := hAh.eigenvalues₀_antitone
            (Fin.mk_le_mk.mpr (by omega) : k ≤ ⟨r - p - 1, by omega⟩)
          dsimp [x₁] at hk_hi; linarith [hgap_eq]
        · by_contra! hge
          rw [hbot k hge, zero_add] at hhi_k
          dsimp [x₀] at hk_lo; linarith
      · intro ⟨hk1, hk2⟩
        have hge_r : hAh.eigenvalues₀ ⟨r - 1, by omega⟩ ≤ hAh.eigenvalues₀ k :=
          hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega) : k ≤ ⟨r - 1, by omega⟩)
        have hle_rp : hAh.eigenvalues₀ k ≤ hAh.eigenvalues₀ ⟨r - p, by omega⟩ :=
          hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hk1 : ⟨r - p, by omega⟩ ≤ k)
        exact ⟨by dsimp [x₀]; linarith, by dsimp [x₁]; linarith⟩
    have hdistA : ∀ z ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
        ((x₁ : ℂ) + (T : ℂ) * Complex.I)),
        ∀ i : ι, min T (δmin / 2) ≤ ‖z - (hAh.eigenvalues i : ℂ)‖ := by
      intro z hz i
      rw [mem_frontier_rect_iff hx.le hT_pos.le] at hz
      rcases hz with ⟨_, h1 | h1⟩ | ⟨h1 | h1, _⟩
      · have him : |z.im| = T := by rw [h1, abs_neg, abs_of_pos hT_pos]
        calc min T (δmin / 2) ≤ T := min_le_left _ _
          _ = |(z - (hAh.eigenvalues i : ℂ)).im| := by simp [him]
          _ ≤ ‖z - (hAh.eigenvalues i : ℂ)‖ := Complex.abs_im_le_norm _
      · have him : |z.im| = T := by rw [h1, abs_of_pos hT_pos]
        calc min T (δmin / 2) ≤ T := min_le_left _ _
          _ = |(z - (hAh.eigenvalues i : ℂ)).im| := by simp [him]
          _ ≤ ‖z - (hAh.eigenvalues i : ℂ)‖ := Complex.abs_im_le_norm _
      · obtain ⟨k, rfl⟩ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).surjective i
        have hre : δmin / 2 ≤ |(z - (hAh.eigenvalues
            (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) k) : ℂ)).re| := by
          simp only [sub_re, h1, ofReal_re, hAh'.eigenvalues_apply_equivOfCardEq]
          have hmin1 : δmin ≤ hAh.eigenvalues₀ ⟨r - 1, by omega⟩ := min_le_left _ _
          rcases lt_or_ge (k : ℕ) r with hk | hk
          · have hge := hAh.eigenvalues₀_antitone
              (Fin.mk_le_mk.mpr (by omega) : k ≤ ⟨r - 1, by omega⟩)
            rw [abs_sub_comm, abs_of_nonneg (by dsimp [x₀]; linarith)]
            dsimp [x₀]; linarith
          · rw [hbot k hk, sub_zero, abs_of_pos hx₀_pos]
            dsimp [x₀]; linarith
        exact (min_le_right _ _).trans (hre.trans (Complex.abs_re_le_norm _))
      · obtain ⟨k, rfl⟩ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).surjective i
        have hre : δmin / 2 ≤ |(z - (hAh.eigenvalues
            (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) k) : ℂ)).re| := by
          simp only [sub_re, h1, ofReal_re, hAh'.eigenvalues_apply_equivOfCardEq]
          have hmin2 : δmin ≤ eigGap hAh (r - p - 1) := min_le_right _ _
          by_cases hk : (k : ℕ) ≤ r - p - 1
          · have hge := hAh.eigenvalues₀_antitone
              (Fin.mk_le_mk.mpr hk : k ≤ ⟨r - p - 1, by omega⟩)
            rw [abs_sub_comm, abs_of_nonneg (by dsimp [x₁]; linarith [hgap_eq])]
            dsimp [x₁]; linarith [hgap_eq]
          · have hle := hAh.eigenvalues₀_antitone
              (Fin.mk_le_mk.mpr (by omega) : ⟨r - p, by omega⟩ ≤ k)
            rw [abs_of_nonneg (by dsimp [x₁]; linarith)]
            dsimp [x₁]; linarith
        exact (min_le_right _ _).trans (hre.trans (Complex.abs_re_le_norm _))
    have hdistAE : ∀ z ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
        ((x₁ : ℂ) + (T : ℂ) * Complex.I)),
        ∀ i : ι, min T (δmin / 4) ≤ ‖z - (hAE.eigenvalues i : ℂ)‖ := by
      intro z hz i
      rw [mem_frontier_rect_iff hx.le hT_pos.le] at hz
      rcases hz with ⟨_, h1 | h1⟩ | ⟨h1 | h1, _⟩
      · have him : |z.im| = T := by rw [h1, abs_neg, abs_of_pos hT_pos]
        calc min T (δmin / 4) ≤ T := min_le_left _ _
          _ = |(z - (hAE.eigenvalues i : ℂ)).im| := by simp [him]
          _ ≤ ‖z - (hAE.eigenvalues i : ℂ)‖ := Complex.abs_im_le_norm _
      · have him : |z.im| = T := by rw [h1, abs_of_pos hT_pos]
        calc min T (δmin / 4) ≤ T := min_le_left _ _
          _ = |(z - (hAE.eigenvalues i : ℂ)).im| := by simp [him]
          _ ≤ ‖z - (hAE.eigenvalues i : ℂ)‖ := Complex.abs_im_le_norm _
      · obtain ⟨k, rfl⟩ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).surjective i
        have hw := weyl_eigenvalues₀_inequality hAh' hE k
        have hre : δmin / 4 ≤ |(z - (hAE.eigenvalues
            (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) k) : ℂ)).re| := by
          simp only [sub_re, h1, ofReal_re, hAE.eigenvalues_apply_equivOfCardEq]
          have hmin1 : δmin ≤ hAh.eigenvalues₀ ⟨r - 1, by omega⟩ := min_le_left _ _
          rcases lt_or_ge (k : ℕ) r with hk | hk
          · have hge := hAh.eigenvalues₀_antitone
              (Fin.mk_le_mk.mpr (by omega) : k ≤ ⟨r - 1, by omega⟩)
            have hlo_k : hAh.eigenvalues₀ k - ‖E‖ ≤ hAE.eigenvalues₀ k := by
              linarith [(abs_le.mp hw).1]
            rw [abs_sub_comm, abs_of_nonneg (by dsimp [x₀]; linarith [hpert])]
            dsimp [x₀]; linarith [hpert]
          · have hhi_k : hAE.eigenvalues₀ k ≤ hAh.eigenvalues₀ k + ‖E‖ := by
              linarith [(abs_le.mp hw).2]
            rw [hbot k hk, zero_add] at hhi_k
            rw [abs_of_nonneg (by dsimp [x₀]; linarith [hpert])]
            dsimp [x₀]; linarith [hpert]
        exact (min_le_right _ _).trans (hre.trans (Complex.abs_re_le_norm _))
      · obtain ⟨k, rfl⟩ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).surjective i
        have hw := weyl_eigenvalues₀_inequality hAh' hE k
        have hre : δmin / 4 ≤ |(z - (hAE.eigenvalues
            (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) k) : ℂ)).re| := by
          simp only [sub_re, h1, ofReal_re, hAE.eigenvalues_apply_equivOfCardEq]
          have hmin2 : δmin ≤ eigGap hAh (r - p - 1) := min_le_right _ _
          by_cases hk : (k : ℕ) ≤ r - p - 1
          · have hge := hAh.eigenvalues₀_antitone
              (Fin.mk_le_mk.mpr hk : k ≤ ⟨r - p - 1, by omega⟩)
            have hlo_k : hAh.eigenvalues₀ k - ‖E‖ ≤ hAE.eigenvalues₀ k := by
              linarith [(abs_le.mp hw).1]
            rw [abs_sub_comm, abs_of_nonneg (by dsimp [x₁]; linarith [hgap_eq, hpert])]
            dsimp [x₁]; linarith [hgap_eq, hpert]
          · have hle := hAh.eigenvalues₀_antitone
              (Fin.mk_le_mk.mpr (by omega) : ⟨r - p, by omega⟩ ≤ k)
            have hhi_k : hAE.eigenvalues₀ k ≤ hAh.eigenvalues₀ k + ‖E‖ := by
              linarith [(abs_le.mp hw).2]
            rw [abs_of_nonneg (by dsimp [x₁]; linarith [hpert])]
            dsimp [x₁]; linarith [hpert]
        exact (min_le_right _ _).trans (hre.trans (Complex.abs_re_le_norm _))
    have hposA : 0 < min T (δmin / 2) := lt_min hT_pos (by positivity)
    have hposAE : 0 < min T (δmin / 4) := lt_min hT_pos (by positivity)
    have hneA : ∀ z ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
        ((x₁ : ℂ) + (T : ℂ) * Complex.I)), ∀ i : ι, z ≠ (hAh.eigenvalues i : ℂ) :=
      fun z hz i heq ↦ by
        have h := hdistA z hz i; rw [heq, sub_self, norm_zero] at h; linarith
    have hneAE : ∀ z ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
        ((x₁ : ℂ) + (T : ℂ) * Complex.I)), ∀ i : ι, z ≠ (hAE.eigenvalues i : ℂ) :=
      fun z hz i heq ↦ by
        have h := hdistAE z hz i; rw [heq, sub_self, norm_zero] at h; linarith
    have heigA_bd : (∀ i : ι, hAh.eigenvalues i ≠ x₀) ∧ (∀ i : ι, hAh.eigenvalues i ≠ x₁) := by
      refine ⟨fun i heq ↦ ?_, fun i heq ↦ ?_⟩
      · exact hneA ((x₀ : ℂ) + (0 : ℂ) * Complex.I) (by
          rw [mem_frontier_rect_iff hx.le hT_pos.le]
          exact Or.inr ⟨Or.inl (by simp), ⟨by simp; linarith, by simp; linarith⟩⟩) i
            (by simp [heq])
      · exact hneA ((x₁ : ℂ) + (0 : ℂ) * Complex.I) (by
          rw [mem_frontier_rect_iff hx.le hT_pos.le]
          exact Or.inr ⟨Or.inr (by simp), ⟨by simp; linarith, by simp; linarith⟩⟩) i
            (by simp [heq])
    have heigAE_bd : (∀ i : ι, hAE.eigenvalues i ≠ x₀) ∧ (∀ i : ι, hAE.eigenvalues i ≠ x₁) := by
      refine ⟨fun i heq ↦ ?_, fun i heq ↦ ?_⟩
      · exact hneAE ((x₀ : ℂ) + (0 : ℂ) * Complex.I) (by
          rw [mem_frontier_rect_iff hx.le hT_pos.le]
          exact Or.inr ⟨Or.inl (by simp), ⟨by simp; linarith, by simp; linarith⟩⟩) i
            (by simp [heq])
      · exact hneAE ((x₁ : ℂ) + (0 : ℂ) * Complex.I) (by
          rw [mem_frontier_rect_iff hx.le hT_pos.le]
          exact Or.inr ⟨Or.inr (by simp), ⟨by simp; linarith, by simp; linarith⟩⟩) i
            (by simp [heq])
    have hrepA : (cfc f A).toComplex =
        rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent A z) x₀ x₁ T :=
      (matrix_rectContourIntegral_resolvent_eq_cfc' hAh' hx hT_pos h0_not
        heigA_bd.1 heigA_bd.2).symm
    have hrepAE : (cfc f (A + E)).toComplex =
        rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent (A + E) z) x₀ x₁ T :=
      (matrix_rectContourIntegral_resolvent_eq_cfc' hAE hx hT_pos h0_not
        heigAE_bd.1 heigAE_bd.2).symm
    have hF := norm_sub_le_contourF_of_rectContourIntegral hAh' hAE hx hT_pos h0_not
      hneA hneAE hrepA hrepAE
    have hboot : contourF A (A + E) x₀ x₁ T ≤ 2 * contourF1 A E x₀ x₁ T := by
      refine contourF_le_two_mul_contourF1_of_resolvent_le hAh' hE hx.le hT_pos h0_not
        hneA hneAE fun z hz ↦ ?_
      have hres := norm_complexResolvent_le_of_dist_ge hAE hposAE (hdistAE z hz)
      have hE_le_min : ‖E‖ ≤ min T (δmin / 4) := le_min hET (by linarith [hpert])
      calc ‖E‖ * ‖complexResolvent (A + E) z‖
          ≤ min T (δmin / 4) * (min T (δmin / 4))⁻¹ :=
            mul_le_mul hE_le_min hres (norm_nonneg _) hposAE.le
        _ = 1 := mul_inv_cancel₀ hposAE.ne'
    have hf1 := contourF1_rankR_bound hA E hp1 hpr hr_le htop hbot hgap_pos
    have hbound : ‖cfc f (A + E) - cfc f A‖ ≤
        4 * ‖E‖ / (hAh.eigenvalues₀ ⟨r - 1, by omega⟩) ^ 2 +
          5 * ‖E‖ / (hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ * eigGap hAh (r - p - 1)) :=
      hF.trans (hboot.trans hf1)
    have hpinvA : cfc f A = A.pinv.truncatedSVD p :=
      (psd_pinv_truncatedSVD_eq_cfc hA hrank hp1 hpr hr_le hgap_pos).symm
    have hprojAE : cfc f (A + E) =
        (A + E).pinv * cfc (fun s : ℝ ↦ if x₀ < s ∧ s < x₁ then (1 : ℝ) else 0) (A + E) := by
      rw [isHermitian_pinv_eq_cfc_inv hAE,
        ← cfc_mul _ _ (A + E) ((A + E).finite_real_spectrum.continuousOn _)
          ((A + E).finite_real_spectrum.continuousOn _)]
      refine cfc_congr fun s _ ↦ ?_
      dsimp only [f]
      split_ifs <;> simp
    exact ⟨hbound, fun _ ↦ ⟨hpinvA, hprojAE, hAE_mem⟩⟩

/-- Direct truncated-pseudoinverse perturbation corollary of
`psd_rankDeficient_contour_perturbation_bound` under positive eigengap `0 < δ_{r-p}`
(`inverse-arxiv.tex`, Remark 4.7, lines 974–976). -/
theorem psd_rankDeficient_pinv_perturbation_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A E : Matrix ι ι ℝ} (hA : A.PosSemidef) (hE : E.IsHermitian) {p r : ℕ}
    (hrank : A.rank = r) (hp1 : 1 ≤ p) (hpr : p < r) (hr_le : r ≤ Fintype.card ι)
    (hgap_pos : 0 < eigGap hA.isHermitian (r - p - 1))
    (hpert : 4 * ‖E‖ ≤ min (hA.isHermitian.eigenvalues₀ ⟨r - 1, by omega⟩)
      (eigGap hA.isHermitian (r - p - 1))) :
    let hAh := hA.isHermitian
    let x₀ := hAh.eigenvalues₀ ⟨r - 1, by omega⟩ / 2
    let x₁ := hAh.eigenvalues₀ ⟨r - p, by omega⟩ + eigGap hAh (r - p - 1) / 2
    ‖cfc (fun s : ℝ ↦ if x₀ < s ∧ s < x₁ then s⁻¹ else 0) (A + E) - A.pinv.truncatedSVD p‖ ≤
      4 * ‖E‖ / (hAh.eigenvalues₀ ⟨r - 1, by omega⟩) ^ 2 +
        5 * ‖E‖ / (hAh.eigenvalues₀ ⟨r - p - 1, by omega⟩ * eigGap hAh (r - p - 1)) := by
  have h := psd_rankDeficient_contour_perturbation_bound hA hE hrank hp1 hpr hr_le hpert
  rw [← (h.2 hgap_pos).1]
  exact h.1

private lemma contourF1_rankR_eq_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (E : Matrix ι ι ℝ)
    {r : ℕ} (hr1 : 1 ≤ r) (hr_le : r ≤ Fintype.card ι)
    (hlamr_pos : 0 < hA.eigenvalues₀ ⟨r - 1, by omega⟩)
    (hlamr_le : hA.eigenvalues₀ ⟨r - 1, by omega⟩ ≤ hA.eigenvalues₀ ⟨0, by omega⟩)
    (hdist_x0 : ∀ i : ι, hA.eigenvalues₀ ⟨r - 1, by omega⟩ / 2 ≤
      |hA.eigenvalues₀ ⟨r - 1, by omega⟩ / 2 - hA.eigenvalues i|)
    (hdist_x1 : ∀ i : ι, hA.eigenvalues₀ ⟨0, by omega⟩ ≤
      |2 * hA.eigenvalues₀ ⟨0, by omega⟩ - hA.eigenvalues i|) :
    let x₀ := hA.eigenvalues₀ ⟨r - 1, by omega⟩ / 2
    let x₁ := 2 * hA.eigenvalues₀ ⟨0, by omega⟩
    let T := 2 * hA.eigenvalues₀ ⟨0, by omega⟩
    2 * contourF1 A E x₀ x₁ T ≤
      4 * ‖E‖ / (hA.eigenvalues₀ ⟨r - 1, by omega⟩) ^ 2 +
        ‖E‖ / (hA.eigenvalues₀ ⟨0, by omega⟩) ^ 2 := by
  intro x₀ x₁ T
  have hlam1_pos : 0 < hA.eigenvalues₀ ⟨0, by omega⟩ := hlamr_pos.trans_le hlamr_le
  have hx₀_pos : 0 < x₀ := div_pos hlamr_pos zero_lt_two
  have hx₁_pos : 0 < x₁ := by dsimp [x₁]; linarith
  have hT_pos : 0 < T := by dsimp [T]; linarith
  have hM1 : vertFirstOrderM A E x₀ T ≤
      4 * π * ‖E‖ / (hA.eigenvalues₀ ⟨r - 1, by omega⟩) ^ 2 := by
    have hbase := vertFirstOrderM_le_of_dist_ge hA E hx₀_pos.ne' hx₀_pos hT_pos.le hdist_x0
    rw [abs_of_pos hx₀_pos] at hbase
    exact hbase.trans_eq (by dsimp [x₀]; field_simp [hlamr_pos.ne']; ring)
  have hM3 : vertFirstOrderM A E x₁ T ≤
      π * ‖E‖ / (2 * (hA.eigenvalues₀ ⟨0, by omega⟩) ^ 2) := by
    have hbase := vertFirstOrderM_le_of_dist_ge hA E hx₁_pos.ne' hlam1_pos hT_pos.le hdist_x1
    rw [abs_of_pos hx₁_pos] at hbase
    exact hbase.trans_eq (by dsimp [x₁]; field_simp [hlam1_pos.ne'])
  have hlen : |x₁ - x₀| ≤ T := by
    rw [abs_of_nonneg (by dsimp [x₀, x₁]; linarith)]
    dsimp [x₀, x₁, T]; linarith
  have hN := horizResolventN_le_inv_sq hA hT_pos hlen
  have hM2 : horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₀ x₁ T ≤ ‖E‖ / T ^ 2 :=
    ((horizArcIntegral_firstOrder_le hA E x₀ x₁ hT_pos.ne').trans
      (mul_le_mul_of_nonneg_left hN.1 (norm_nonneg E))).trans_eq (by ring)
  have hM4 : horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₀ x₁ (-T) ≤ ‖E‖ / T ^ 2 :=
    ((horizArcIntegral_firstOrder_le hA E x₀ x₁ (neg_ne_zero.mpr hT_pos.ne')).trans
      (mul_le_mul_of_nonneg_left hN.2 (norm_nonneg E))).trans_eq (by ring)
  have hpi_ne : π ≠ 0 := Real.pi_ne_zero
  rw [contourF1_def, rectArcIntegral_def, ← vertFirstOrderM_def, ← vertFirstOrderM_def]
  have hsum :
      vertFirstOrderM A E x₀ T +
        horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₀ x₁ T +
        vertFirstOrderM A E x₁ T +
        horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₀ x₁ (-T) ≤
      4 * π * ‖E‖ / (hA.eigenvalues₀ ⟨r - 1, by omega⟩) ^ 2 +
        π * ‖E‖ / (2 * (hA.eigenvalues₀ ⟨0, by omega⟩) ^ 2) +
        2 * (‖E‖ / T ^ 2) := by
    linarith
  have hfirst :
      2 * ((2 * π)⁻¹ * (4 * π * ‖E‖ / (hA.eigenvalues₀ ⟨r - 1, by omega⟩) ^ 2)) =
        4 * ‖E‖ / (hA.eigenvalues₀ ⟨r - 1, by omega⟩) ^ 2 := by
    field_simp [hpi_ne, hlamr_pos.ne']
  have hlast :
      2 * ((2 * π)⁻¹ * (π * ‖E‖ / (2 * (hA.eigenvalues₀ ⟨0, by omega⟩) ^ 2))) =
        (1 / 2 : ℝ) * (‖E‖ / (hA.eigenvalues₀ ⟨0, by omega⟩) ^ 2) := by
    field_simp [hpi_ne, hlam1_pos.ne']
  have hhoriz :
      2 * ((2 * π)⁻¹ * (2 * (‖E‖ / T ^ 2))) =
        (2 * π)⁻¹ * (‖E‖ / (hA.eigenvalues₀ ⟨0, by omega⟩) ^ 2) := by
    dsimp [T]; field_simp [hpi_ne, hlam1_pos.ne']
  have hcoef : (1 / 2 : ℝ) + (2 * π)⁻¹ ≤ 1 := by
    have h2pi : (2 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2pi
    linarith
  calc 2 * ((2 * π)⁻¹ *
        (vertFirstOrderM A E x₀ T +
          horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₀ x₁ T +
          vertFirstOrderM A E x₁ T +
          horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₀ x₁ (-T)))
      ≤ 2 * ((2 * π)⁻¹ *
          (4 * π * ‖E‖ / (hA.eigenvalues₀ ⟨r - 1, by omega⟩) ^ 2 +
            π * ‖E‖ / (2 * (hA.eigenvalues₀ ⟨0, by omega⟩) ^ 2) +
            2 * (‖E‖ / T ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) zero_le_two
    _ = 4 * ‖E‖ / (hA.eigenvalues₀ ⟨r - 1, by omega⟩) ^ 2 +
          ((1 / 2 : ℝ) + (2 * π)⁻¹) * (‖E‖ / (hA.eigenvalues₀ ⟨0, by omega⟩) ^ 2) := by
        linarith [hfirst, hlast, hhoriz]
    _ ≤ 4 * ‖E‖ / (hA.eigenvalues₀ ⟨r - 1, by omega⟩) ^ 2 +
          1 * (‖E‖ / (hA.eigenvalues₀ ⟨0, by omega⟩) ^ 2) := by
        have hnn : 0 ≤ ‖E‖ / (hA.eigenvalues₀ ⟨0, by omega⟩) ^ 2 := by positivity
        linarith [mul_le_mul_of_nonneg_right hcoef hnn]
    _ = 4 * ‖E‖ / (hA.eigenvalues₀ ⟨r - 1, by omega⟩) ^ 2 +
          ‖E‖ / (hA.eigenvalues₀ ⟨0, by omega⟩) ^ 2 := by ring

/-- **Remark 4.7 (Boundary case `p = r` for Rank-Deficient PSD Matrices)**
(`inverse-arxiv.tex`, Remark 4.7, lines 974–976): for a symmetric PSD matrix `A` of
rank `r` (`1 ≤ r ≤ n`), symmetric perturbation `E`, and `4 * ‖E‖ ≤ λ_r`, on `[λ_r / 2, 2 * λ_1]`
with `f(s) = s⁻¹` inside `(λ_r / 2, 2 * λ_1)` and `0` outside:
`‖cfc f (A + E) - cfc f A‖ ≤ 4 * ‖E‖ / λ_r^2 + ‖E‖ / λ_1^2`,
`cfc f A = A.pinv.truncatedSVD r = A.pinv`,
`cfc f (A + E)` is `(A + E).pinv` restricted to `(λ_r / 2, 2 * λ_1)`, and the eigenvalues of
`A + E` in `(λ_r / 2, 2 * λ_1)` are precisely `λ̃_0, ..., λ̃_{r-1}`
(1-indexed `λ̃_1, ..., λ̃_r`). -/
theorem psd_rankDeficient_p_eq_r_contour_perturbation_bound {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A E : Matrix ι ι ℝ} (hA : A.PosSemidef) (hE : E.IsHermitian)
    {r : ℕ} (hrank : A.rank = r) (hr1 : 1 ≤ r) (hr_le : r ≤ Fintype.card ι)
    (hpert : 4 * ‖E‖ ≤ hA.isHermitian.eigenvalues₀ ⟨r - 1, by omega⟩) :
    let hAh := hA.isHermitian
    let x₀ := hAh.eigenvalues₀ ⟨r - 1, by omega⟩ / 2
    let x₁ := 2 * hAh.eigenvalues₀ ⟨0, by omega⟩
    let f : ℝ → ℝ := fun s ↦ if x₀ < s ∧ s < x₁ then s⁻¹ else 0
    ‖cfc f (A + E) - cfc f A‖ ≤
        4 * ‖E‖ / (hAh.eigenvalues₀ ⟨r - 1, by omega⟩) ^ 2 +
          ‖E‖ / (hAh.eigenvalues₀ ⟨0, by omega⟩) ^ 2 ∧
      cfc f A = A.pinv.truncatedSVD r ∧
      cfc f A = A.pinv ∧
      cfc f (A + E) =
        (A + E).pinv * cfc (fun s : ℝ ↦ if x₀ < s ∧ s < x₁ then (1 : ℝ) else 0) (A + E) ∧
      ∀ k : Fin (Fintype.card ι),
        (x₀ < (hAh.add hE).eigenvalues₀ k ∧ (hAh.add hE).eigenvalues₀ k < x₁) ↔
          (k : ℕ) < r := by
  intro hAh x₀ x₁ f
  have hAh' : A.IsHermitian := hAh
  have hAE : (A + E).IsHermitian := hAh'.add hE
  obtain ⟨htop, hbot⟩ := posSemidef_eigenvalues₀_pos_of_rank_eq hA hrank
  have hlamr_pos : 0 < hAh.eigenvalues₀ ⟨r - 1, by omega⟩ := htop _ (by dsimp; omega)
  have hlamr_le : hAh.eigenvalues₀ ⟨r - 1, by omega⟩ ≤ hAh.eigenvalues₀ ⟨0, by omega⟩ :=
    hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
  have hx₀_pos : 0 < x₀ := div_pos hlamr_pos zero_lt_two
  have hx : x₀ < x₁ := by dsimp [x₀, x₁]; linarith
  set T := 2 * hAh.eigenvalues₀ ⟨0, by omega⟩
  have hT_pos : 0 < T := by dsimp [T]; linarith
  have h0_not : ¬ (x₀ ≤ 0 ∧ 0 ≤ x₁) := fun h ↦ absurd (hx₀_pos.trans_le h.1) (lt_irrefl 0)
  have hAE_mem : ∀ k : Fin (Fintype.card ι),
      (x₀ < hAE.eigenvalues₀ k ∧ hAE.eigenvalues₀ k < x₁) ↔ (k : ℕ) < r := by
    intro k
    have hw := weyl_eigenvalues₀_inequality hAh' hE k
    have hlo_k : hAh.eigenvalues₀ k - ‖E‖ ≤ hAE.eigenvalues₀ k := by linarith [(abs_le.mp hw).1]
    have hhi_k : hAE.eigenvalues₀ k ≤ hAh.eigenvalues₀ k + ‖E‖ := by linarith [(abs_le.mp hw).2]
    constructor
    · intro ⟨hk_lo, _⟩
      by_contra! hge
      rw [hbot k hge, zero_add] at hhi_k
      dsimp [x₀] at hk_lo; linarith
    · intro hk
      have hge_r := hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega) : k ≤ ⟨r - 1, by omega⟩)
      have hle_1 := hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega) : ⟨0, by omega⟩ ≤ k)
      exact ⟨by dsimp [x₀]; linarith, by dsimp [x₁]; linarith⟩
  have hdist_x0 : ∀ i : ι, x₀ ≤ |x₀ - hAh.eigenvalues i| := by
    intro i
    obtain ⟨k, rfl⟩ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).surjective i
    rw [hAh'.eigenvalues_apply_equivOfCardEq]
    rcases lt_or_ge (k : ℕ) r with hk | hk
    · have hle := hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega) : k ≤ ⟨r - 1, by omega⟩)
      rw [abs_sub_comm, abs_of_nonneg (by dsimp [x₀]; linarith)]
      dsimp [x₀]; linarith
    · rw [hbot k hk, sub_zero, abs_of_pos hx₀_pos]
  have hdist_x1 : ∀ i : ι, hAh.eigenvalues₀ ⟨0, by omega⟩ ≤ |x₁ - hAh.eigenvalues i| := by
    intro i
    obtain ⟨k, rfl⟩ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).surjective i
    rw [hAh'.eigenvalues_apply_equivOfCardEq]
    have hle := hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega) : ⟨0, by omega⟩ ≤ k)
    rw [abs_of_nonneg (by dsimp [x₁]; linarith)]
    dsimp [x₁]; linarith
  have hdistA : ∀ z ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((x₁ : ℂ) + (T : ℂ) * Complex.I)),
      ∀ i : ι, hAh.eigenvalues₀ ⟨r - 1, by omega⟩ / 2 ≤ ‖z - (hAh.eigenvalues i : ℂ)‖ := by
    intro z hz i
    rw [mem_frontier_rect_iff hx.le hT_pos.le] at hz
    rcases hz with ⟨_, h1⟩ | ⟨h1 | h1, _⟩
    · have him : |z.im| = T := by rcases h1 with h1 | h1 <;> simp [h1, abs_of_pos hT_pos]
      calc hAh.eigenvalues₀ ⟨r - 1, by omega⟩ / 2 ≤ T := by dsimp [T]; linarith
        _ = |(z - (hAh.eigenvalues i : ℂ)).im| := by simp [him]
        _ ≤ ‖z - (hAh.eigenvalues i : ℂ)‖ := Complex.abs_im_le_norm _
    · calc hAh.eigenvalues₀ ⟨r - 1, by omega⟩ / 2 ≤ |x₀ - hAh.eigenvalues i| := hdist_x0 i
        _ = |(z - (hAh.eigenvalues i : ℂ)).re| := by simp [h1]
        _ ≤ ‖z - (hAh.eigenvalues i : ℂ)‖ := Complex.abs_re_le_norm _
    · calc hAh.eigenvalues₀ ⟨r - 1, by omega⟩ / 2 ≤ hAh.eigenvalues₀ ⟨0, by omega⟩ := by linarith
        _ ≤ |x₁ - hAh.eigenvalues i| := hdist_x1 i
        _ = |(z - (hAh.eigenvalues i : ℂ)).re| := by simp [h1]
        _ ≤ ‖z - (hAh.eigenvalues i : ℂ)‖ := Complex.abs_re_le_norm _
  have hdistAE : ∀ z ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((x₁ : ℂ) + (T : ℂ) * Complex.I)),
      ∀ i : ι, hAh.eigenvalues₀ ⟨r - 1, by omega⟩ / 4 ≤ ‖z - (hAE.eigenvalues i : ℂ)‖ := by
    intro z hz i
    rw [mem_frontier_rect_iff hx.le hT_pos.le] at hz
    rcases hz with ⟨_, h1⟩ | ⟨h1 | h1, _⟩
    · have him : |z.im| = T := by rcases h1 with h1 | h1 <;> simp [h1, abs_of_pos hT_pos]
      calc hAh.eigenvalues₀ ⟨r - 1, by omega⟩ / 4 ≤ T := by dsimp [T]; linarith
        _ = |(z - (hAE.eigenvalues i : ℂ)).im| := by simp [him]
        _ ≤ ‖z - (hAE.eigenvalues i : ℂ)‖ := Complex.abs_im_le_norm _
    · obtain ⟨k, rfl⟩ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).surjective i
      have hw := weyl_eigenvalues₀_inequality hAh' hE k
      have hre : hAh.eigenvalues₀ ⟨r - 1, by omega⟩ / 4 ≤
          |(z - (hAE.eigenvalues
            (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) k) : ℂ)).re| := by
        simp only [sub_re, h1, ofReal_re, hAE.eigenvalues_apply_equivOfCardEq]
        rcases lt_or_ge (k : ℕ) r with hk | hk
        · have hge := hAh.eigenvalues₀_antitone
            (Fin.mk_le_mk.mpr (by omega) : k ≤ ⟨r - 1, by omega⟩)
          have hlo_k : hAh.eigenvalues₀ k - ‖E‖ ≤ hAE.eigenvalues₀ k := by
            linarith [(abs_le.mp hw).1]
          rw [abs_sub_comm, abs_of_nonneg (by dsimp [x₀]; linarith)]
          dsimp [x₀]; linarith
        · have hhi_k : hAE.eigenvalues₀ k ≤ hAh.eigenvalues₀ k + ‖E‖ := by
            linarith [(abs_le.mp hw).2]
          rw [hbot k hk, zero_add] at hhi_k
          rw [abs_of_nonneg (by dsimp [x₀]; linarith)]
          dsimp [x₀]; linarith
      exact hre.trans (Complex.abs_re_le_norm _)
    · obtain ⟨k, rfl⟩ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).surjective i
      have hw := weyl_eigenvalues₀_inequality hAh' hE k
      have hre : hAh.eigenvalues₀ ⟨r - 1, by omega⟩ / 4 ≤
          |(z - (hAE.eigenvalues
            (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) k) : ℂ)).re| := by
        simp only [sub_re, h1, ofReal_re, hAE.eigenvalues_apply_equivOfCardEq]
        have hle := hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega) : ⟨0, by omega⟩ ≤ k)
        have hhi_k : hAE.eigenvalues₀ k ≤ hAh.eigenvalues₀ k + ‖E‖ := by linarith [(abs_le.mp hw).2]
        rw [abs_of_nonneg (by dsimp [x₁]; linarith)]
        dsimp [x₁]; linarith
      exact hre.trans (Complex.abs_re_le_norm _)
  have hposAE : 0 < hAh.eigenvalues₀ ⟨r - 1, by omega⟩ / 4 := by positivity
  have hneA : ∀ z ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((x₁ : ℂ) + (T : ℂ) * Complex.I)), ∀ i : ι, z ≠ (hAh.eigenvalues i : ℂ) :=
    fun z hz i heq ↦ by
      have h := hdistA z hz i; rw [heq, sub_self, norm_zero] at h; linarith
  have hneAE : ∀ z ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((x₁ : ℂ) + (T : ℂ) * Complex.I)), ∀ i : ι, z ≠ (hAE.eigenvalues i : ℂ) :=
    fun z hz i heq ↦ by
      have h := hdistAE z hz i; rw [heq, sub_self, norm_zero] at h; linarith
  have hpt0 : (x₀ : ℂ) ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((x₁ : ℂ) + (T : ℂ) * Complex.I)) := by
    rw [mem_frontier_rect_iff hx.le hT_pos.le]
    exact Or.inr ⟨Or.inl (by simp), ⟨by simp; linarith, by simp; linarith⟩⟩
  have hpt1 : (x₁ : ℂ) ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((x₁ : ℂ) + (T : ℂ) * Complex.I)) := by
    rw [mem_frontier_rect_iff hx.le hT_pos.le]
    exact Or.inr ⟨Or.inr (by simp), ⟨by simp; linarith, by simp; linarith⟩⟩
  have heigA_bd : (∀ i : ι, hAh.eigenvalues i ≠ x₀) ∧ (∀ i : ι, hAh.eigenvalues i ≠ x₁) :=
    ⟨fun i heq ↦ hneA _ hpt0 i (by simp [heq]), fun i heq ↦ hneA _ hpt1 i (by simp [heq])⟩
  have heigAE_bd : (∀ i : ι, hAE.eigenvalues i ≠ x₀) ∧ (∀ i : ι, hAE.eigenvalues i ≠ x₁) :=
    ⟨fun i heq ↦ hneAE _ hpt0 i (by simp [heq]), fun i heq ↦ hneAE _ hpt1 i (by simp [heq])⟩
  have hrepA : (cfc f A).toComplex =
      rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent A z) x₀ x₁ T :=
    (matrix_rectContourIntegral_resolvent_eq_cfc' hAh' hx hT_pos h0_not
      heigA_bd.1 heigA_bd.2).symm
  have hrepAE : (cfc f (A + E)).toComplex =
      rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent (A + E) z) x₀ x₁ T :=
    (matrix_rectContourIntegral_resolvent_eq_cfc' hAE hx hT_pos h0_not
      heigAE_bd.1 heigAE_bd.2).symm
  have hF := norm_sub_le_contourF_of_rectContourIntegral hAh' hAE hx hT_pos h0_not
    hneA hneAE hrepA hrepAE
  have hboot : contourF A (A + E) x₀ x₁ T ≤ 2 * contourF1 A E x₀ x₁ T := by
    refine contourF_le_two_mul_contourF1_of_resolvent_le hAh' hE hx.le hT_pos h0_not
      hneA hneAE fun z hz ↦ ?_
    have hres := norm_complexResolvent_le_of_dist_ge hAE hposAE (hdistAE z hz)
    have hE_le : ‖E‖ ≤ hAh.eigenvalues₀ ⟨r - 1, by omega⟩ / 4 := by linarith
    calc ‖E‖ * ‖complexResolvent (A + E) z‖
        ≤ (hAh.eigenvalues₀ ⟨r - 1, by omega⟩ / 4) *
            (hAh.eigenvalues₀ ⟨r - 1, by omega⟩ / 4)⁻¹ :=
          mul_le_mul hE_le hres (norm_nonneg _) hposAE.le
      _ = 1 := mul_inv_cancel₀ hposAE.ne'
  have hf1 := contourF1_rankR_eq_bound hAh' E hr1 hr_le hlamr_pos hlamr_le hdist_x0 hdist_x1
  have hbound : ‖cfc f (A + E) - cfc f A‖ ≤
      4 * ‖E‖ / (hAh.eigenvalues₀ ⟨r - 1, by omega⟩) ^ 2 +
        ‖E‖ / (hAh.eigenvalues₀ ⟨0, by omega⟩) ^ 2 :=
    hF.trans (hboot.trans hf1)
  have hcfc_pinv : cfc f A = A.pinv := by
    rw [isHermitian_pinv_eq_cfc_inv hAh']
    refine cfc_congr fun s hs ↦ ?_
    obtain ⟨i, rfl⟩ := hAh'.spectrum_real_eq_range_eigenvalues ▸ hs
    obtain ⟨k, rfl⟩ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).surjective i
    rw [hAh'.eigenvalues_apply_equivOfCardEq]
    rcases lt_or_ge (k : ℕ) r with hk | hk
    · have hge := hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega) : k ≤ ⟨r - 1, by omega⟩)
      have hle := hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega) : ⟨0, by omega⟩ ≤ k)
      have hmem : x₀ < hAh.eigenvalues₀ k ∧ hAh.eigenvalues₀ k < x₁ :=
        ⟨by dsimp [x₀]; linarith, by dsimp [x₁]; linarith⟩
      dsimp only [f]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hmem h
    · rw [hbot k hk, inv_zero]
      have hnot0 : ¬ (x₀ < 0 ∧ 0 < x₁) := fun h ↦ absurd (hx₀_pos.trans h.1) (lt_irrefl 0)
      dsimp only [f]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot0
  have hcfc_trunc : cfc f A = A.pinv.truncatedSVD r := by
    rw [hcfc_pinv]
    exact (PaperLib.Matrix.truncatedSVD_eq_self_of_rank_le
      ((Matrix.rank_pinv A).trans hrank).le).symm
  have hprojAE : cfc f (A + E) =
      (A + E).pinv * cfc (fun s : ℝ ↦ if x₀ < s ∧ s < x₁ then (1 : ℝ) else 0) (A + E) := by
    rw [isHermitian_pinv_eq_cfc_inv hAE,
      ← cfc_mul _ _ (A + E) ((A + E).finite_real_spectrum.continuousOn _)
        ((A + E).finite_real_spectrum.continuousOn _)]
    refine cfc_congr fun s _ ↦ ?_
    dsimp only [f]
    split_ifs <;> simp
  exact ⟨hbound, hcfc_trunc, hcfc_pinv, hprojAE, hAE_mem⟩

end RankDeficientPSD

end Papers.arxiv_2510_25571
