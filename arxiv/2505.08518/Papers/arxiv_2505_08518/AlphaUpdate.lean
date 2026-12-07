module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanhao Zhang, Zhihan Zhu, Yong Xia,
   "SPP-SBL: Space-Power Prior Sparse Bayesian Learning for Block Sparse Recovery",
   arXiv:2505.08518 (v2), https://arxiv.org/abs/2505.08518, DOI:
   https://doi.org/10.1109/TSP.2026.3671631. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08518.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Space-Power Prior SBL: Precision-Parameter M-Step and Boundary Mechanism

Exact partial differentiation of the EM surrogate objective `qAlphaBeta` with respect to each
precision parameter `α_i`, componentwise coupling bounds yielding the stationary-point interval,
properties of the closed-form analytical precision update `alphaUpdate` including reduction to
classical SBL, and monotonicity results formalizing the adaptive boundary overestimation mechanism.

All results are proved under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2505_08518.alphaPartialDeriv`: first-order partial derivative formula for
  `qAlphaBeta` with respect to `α_i`.
* `Papers.arxiv_2505_08518.hasDerivAt_qAlphaBeta_alpha`,
  `Papers.arxiv_2505_08518.deriv_qAlphaBeta_alpha`: exact differentiability and derivative of
  `qAlphaBeta` along coordinate `α_i`.
* `Papers.arxiv_2505_08518.xi_le_inv_alpha`,
  `Papers.arxiv_2505_08518.xi_lt_inv_alpha`,
  `Papers.arxiv_2505_08518.rightCoupling_mul_rightNeighbor_xi_lt_inv_alpha`,
  `Papers.arxiv_2505_08518.rightCoupling_mul_rightNeighbor_xi_le_inv_alpha`,
  `Papers.arxiv_2505_08518.leftCoupling_mul_leftNeighbor_xi_lt_inv_alpha`,
  `Papers.arxiv_2505_08518.leftCoupling_mul_leftNeighbor_xi_le_inv_alpha`:
  componentwise coupling-term bounds.
* `Papers.arxiv_2505_08518.alpha_stationary_lhs_bounds`,
  `Papers.arxiv_2505_08518.alpha_stationary_mem_Icc`,
  `Papers.arxiv_2505_08518.alpha_stationary_mem_Icc_of_deriv_eq_zero`,
  `Papers.arxiv_2505_08518.exists_alpha_stationary_mem_Icc_witness`:
  stationary-point interval bounds for first-order critical points of `qAlphaBeta` and
  an explicit `n = 2` joint non-vacuity witness.
* `Papers.arxiv_2505_08518.alphaUpdate_pos`,
  `Papers.arxiv_2505_08518.eta_zero`,
  `Papers.arxiv_2505_08518.alphaUpdate_zero_eq_classical_SBL`,
  `Papers.arxiv_2505_08518.alphaUpdate_eq_upper_bound`,
  `Papers.arxiv_2505_08518.alpha_stationary_le_alphaUpdate`:
  positivity, classical SBL reduction, and upper-endpoint characterization of `alphaUpdate`.
* `Papers.arxiv_2505_08518.eta_mono_beta`,
  `Papers.arxiv_2505_08518.alphaUpdate_anti_beta`,
  `Papers.arxiv_2505_08518.alphaUpdate_strict_increase_at_left_boundary`,
  `Papers.arxiv_2505_08518.alphaUpdate_strict_increase_at_right_boundary`,
  `Papers.arxiv_2505_08518.alphaUpdate_strict_increase_at_two_sided_boundary`,
  `Papers.arxiv_2505_08518.eta_eq_self_of_boundary_couplings_zero`,
  `Papers.arxiv_2505_08518.alphaUpdate_eq_classical_SBL_of_boundary_couplings_zero`:
  monotonicity and decoupled-precision recovery explaining boundary overestimation resolution.

## Source correspondence
* `SPP_SBL.tex` (`arXiv:2505.08518v2`):
  Section IV (Update $\boldsymbol{\alpha}$, L550–586, eqs. `\eqref{update_eta}`, `\eqref{big}`,
  `\eqref{update_alpha}`), Section V.A (Boundary Overestimation, L733–751, Fig. 3 `\ref{bound}`).
-/

public section

namespace Papers.arxiv_2505_08518

/-! ### Exact Partial Derivative of `qAlphaBeta` with Respect to `α_i` -/

/-- Closed-form partial derivative of `qAlphaBeta` with respect to coordinate `α_i`. -/
noncomputable def alphaPartialDeriv {n : ℕ} (a b : ℝ) (s : Fin n → ℝ)
    (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  (a - 1) / α i - b +
    (1 / 2 : ℝ) * (xi α β i + rightCoupling β i * rightNeighbor (xi α β) i +
      leftCoupling β i * leftNeighbor (xi α β) i) -
    (1 / 2 : ℝ) * eta s β i

theorem alphaPartialDeriv_def {n : ℕ} (a b : ℝ) (s : Fin n → ℝ)
    (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) (i : Fin n) :
    alphaPartialDeriv a b s α β i =
      (a - 1) / α i - b +
        (1 / 2 : ℝ) * (xi α β i + rightCoupling β i * rightNeighbor (xi α β) i +
          leftCoupling β i * leftNeighbor (xi α β) i) -
        (1 / 2 : ℝ) * eta s β i := by rfl

private theorem update_pos {n : ℕ} {α : Fin n → ℝ} (hα : ∀ k, 0 < α k)
    (i : Fin n) {t : ℝ} (ht : 0 < t) :
    ∀ k, 0 < Function.update α i t k := by
  intro k
  by_cases hk : k = i
  · subst hk; rw [Function.update_self]; exact ht
  · rw [Function.update_of_ne hk]; exact hα k

private theorem hasDerivAt_update_coord {n : ℕ} (α : Fin n → ℝ) (i k : Fin n) (t : ℝ) :
    HasDerivAt (fun x ↦ Function.update α i x k) (if k = i then (1 : ℝ) else 0) t := by
  by_cases hk : k = i
  · subst hk
    simp only [Function.update_self, ↓reduceIte]
    exact hasDerivAt_id t
  · simp only [Function.update_of_ne hk, hk, ↓reduceIte]
    exact hasDerivAt_const t (α k)

private theorem hasDerivAt_sppPrecision_update {n : ℕ} (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ)
    (i k : Fin n) (t : ℝ) :
    HasDerivAt (fun x ↦ sppPrecision (Function.update α i x) β k)
      (couplingMatrixSPP β k i) t := by
  have hfun : (fun x ↦ sppPrecision (Function.update α i x) β k) =
      fun x ↦ ∑ j : Fin n, couplingMatrixSPP β k j * Function.update α i x j := by
    ext x
    rw [← couplingMatrixSPP_mulVec β (Function.update α i x) k, Matrix.mulVec, dotProduct]
  rw [hfun]
  have hsum : HasDerivAt
      (fun x ↦ ∑ j : Fin n, couplingMatrixSPP β k j * Function.update α i x j)
      (∑ j : Fin n, couplingMatrixSPP β k j * (if j = i then (1 : ℝ) else 0)) t :=
    HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_update_coord α i j t).const_mul (couplingMatrixSPP β k j)
  have hval : (∑ j : Fin n, couplingMatrixSPP β k j * (if j = i then (1 : ℝ) else 0)) =
      couplingMatrixSPP β k i := by
    simp
  rwa [hval] at hsum

private theorem hasDerivAt_alpha_log_linear {n : ℕ} (a b : ℝ) (α : Fin n → ℝ)
    (i k : Fin n) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun x ↦ (a - 1) * Real.log (Function.update α i x k) - b * Function.update α i x k)
      (if k = i then (a - 1) / t - b else 0) t := by
  by_cases hk : k = i
  · subst hk
    simp only [Function.update_self, ↓reduceIte]
    have hlog : HasDerivAt (fun x ↦ (a - 1) * Real.log x) ((a - 1) * t⁻¹) t :=
      (Real.hasDerivAt_log ht.ne').const_mul (a - 1)
    have hlin : HasDerivAt (fun x ↦ b * x) (b * 1) t :=
      (hasDerivAt_id t).const_mul b
    convert hlog.sub hlin using 1
    ring
  · simp only [Function.update_of_ne hk, hk, ↓reduceIte]
    exact hasDerivAt_const t ((a - 1) * Real.log (α k) - b * α k)

private theorem couplingMatrixSPP_symm_entry {n : ℕ} (β : Fin (n - 1) → ℝ) (i k : Fin n) :
    couplingMatrixSPP β k i = couplingMatrixSPP β i k := by
  have h := couplingMatrixSPP_isSymm β
  exact congr_fun (congr_fun h i) k

private theorem sum_couplingMatrixSPP_mul_eq_sppPrecision {n : ℕ}
    (β : Fin (n - 1) → ℝ) (v : Fin n → ℝ) (i : Fin n) :
    ∑ k : Fin n, couplingMatrixSPP β k i * v k = sppPrecision v β i := by
  rw [← couplingMatrixSPP_mulVec β v i, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [couplingMatrixSPP_symm_entry]

/-- Exact coordinatewise partial derivative of `qAlphaBeta` with respect to `α_i` at `t > 0`. -/
theorem hasDerivAt_qAlphaBeta_alpha {n : ℕ} (a b c d : ℝ) (s : Fin n → ℝ)
    {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ} (i : Fin n)
    (hα : ∀ k, 0 < α k) (hβ : ∀ j, 0 ≤ β j) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x ↦ qAlphaBeta a b c d s (Function.update α i x) β)
      (alphaPartialDeriv a b s (Function.update α i t) β i) t := by
  have hα' : ∀ k, 0 < Function.update α i t k := update_pos hα i ht
  simp_rw [qAlphaBeta_def]
  have hterm : ∀ k : Fin n, HasDerivAt
      (fun x ↦ (a - 1) * Real.log (Function.update α i x k) -
          b * Function.update α i x k -
          (1 / 2 : ℝ) * sppPrecision (Function.update α i x) β k * s k +
          (1 / 2 : ℝ) * Real.log (sppPrecision (Function.update α i x) β k))
      ((if k = i then (a - 1) / t - b else 0) -
          (1 / 2 : ℝ) * couplingMatrixSPP β k i * s k +
          (1 / 2 : ℝ) * (couplingMatrixSPP β k i * xi (Function.update α i t) β k)) t := by
    intro k
    have h1 := hasDerivAt_alpha_log_linear a b α i k ht
    have hprec := hasDerivAt_sppPrecision_update α β i k t
    have h2 : HasDerivAt
        (fun x ↦ (1 / 2 : ℝ) * sppPrecision (Function.update α i x) β k * s k)
        ((1 / 2 : ℝ) * couplingMatrixSPP β k i * s k) t :=
      (hprec.const_mul (1 / 2 : ℝ)).mul_const (s k)
    have hpos : sppPrecision (Function.update α i t) β k ≠ 0 :=
      (sppPrecision_pos hα' hβ k).ne'
    have h3 : HasDerivAt
        (fun x ↦ (1 / 2 : ℝ) * Real.log (sppPrecision (Function.update α i x) β k))
        ((1 / 2 : ℝ) * (couplingMatrixSPP β k i * xi (Function.update α i t) β k)) t := by
      have hlog := (hprec.log hpos).const_mul (1 / 2 : ℝ)
      convert hlog using 1
      simp only [xi_def, div_eq_mul_inv]
    exact (h1.sub h2).add h3
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k).add
    (hasDerivAt_const t (∑ j : Fin (n - 1), ((c - 1) * Real.log (β j) - d * β j)))
  convert hsum using 1
  rw [add_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs1 : (∑ k : Fin n, if k = i then (a - 1) / t - b else 0) = (a - 1) / t - b := by
    simp
  have hs2 : (∑ k : Fin n, (1 / 2 : ℝ) * couplingMatrixSPP β k i * s k) =
      (1 / 2 : ℝ) * eta s β i := by
    have hrw : (∑ k : Fin n, (1 / 2 : ℝ) * couplingMatrixSPP β k i * s k) =
        (1 / 2 : ℝ) * ∑ k : Fin n, couplingMatrixSPP β k i * s k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrw, sum_couplingMatrixSPP_mul_eq_sppPrecision, sppPrecision_def, eta_def]
    ring
  have hs3 : (∑ k : Fin n, (1 / 2 : ℝ) *
        (couplingMatrixSPP β k i * xi (Function.update α i t) β k)) =
      (1 / 2 : ℝ) * (xi (Function.update α i t) β i +
        rightCoupling β i * rightNeighbor (xi (Function.update α i t) β) i +
        leftCoupling β i * leftNeighbor (xi (Function.update α i t) β) i) := by
    rw [← Finset.mul_sum, sum_couplingMatrixSPP_mul_eq_sppPrecision, sppPrecision_def]
    ring
  rw [hs1, hs2, hs3, alphaPartialDeriv_def, Function.update_self]
  ring

/-- The derivative of `qAlphaBeta` along coordinate `α_i` at `α i` equals `alphaPartialDeriv`. -/
theorem deriv_qAlphaBeta_alpha {n : ℕ} (a b c d : ℝ) (s : Fin n → ℝ)
    {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ} (i : Fin n)
    (hα : ∀ k, 0 < α k) (hβ : ∀ j, 0 ≤ β j) :
    deriv (fun x ↦ qAlphaBeta a b c d s (Function.update α i x) β) (α i) =
      alphaPartialDeriv a b s α β i := by
  have h := hasDerivAt_qAlphaBeta_alpha a b c d s i hα hβ (hα i)
  rw [Function.update_eq_self] at h
  exact h.deriv

/-! ### Componentwise Coupling-Term Bounds and Stationary-Point Interval -/

/-- Upper bound `ξ_i ≤ α_i⁻¹` from nonnegativity of the neighbor coupling terms. -/
theorem xi_le_inv_alpha {n : ℕ} {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ}
    (hα : ∀ k, 0 < α k) (hβ : ∀ j, 0 ≤ β j) (i : Fin n) :
    xi α β i ≤ (α i)⁻¹ := by
  rw [xi_def]
  have hle : α i ≤ sppPrecision α β i := by
    rw [sppPrecision_def]
    have h1 := mul_nonneg (leftCoupling_nonneg hβ i) (leftNeighbor_nonneg (fun k ↦ (hα k).le) i)
    have h2 := mul_nonneg (rightCoupling_nonneg hβ i) (rightNeighbor_nonneg (fun k ↦ (hα k).le) i)
    linarith
  exact inv_anti₀ (hα i) hle

/-- Strict bound `ξ_i < α_i⁻¹` whenever at least one neighbor coupling contribution is positive. -/
theorem xi_lt_inv_alpha {n : ℕ} {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ}
    (hα : ∀ k, 0 < α k) (i : Fin n)
    (hcoup : 0 < leftCoupling β i * leftNeighbor α i + rightCoupling β i * rightNeighbor α i) :
    xi α β i < (α i)⁻¹ := by
  rw [xi_def]
  have hlt : α i < sppPrecision α β i := by
    rw [sppPrecision_def]
    linarith
  exact inv_strictAnti₀ (hα i) hlt

/-- Strict upper bound `β_i ξ_{i+1} < α_i⁻¹` on the right-neighbor reciprocal precision term. -/
theorem rightCoupling_mul_rightNeighbor_xi_lt_inv_alpha {n : ℕ} {α : Fin n → ℝ}
    {β : Fin (n - 1) → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ j, 0 ≤ β j) (i : Fin n) :
    rightCoupling β i * rightNeighbor (xi α β) i < (α i)⁻¹ := by
  by_cases hi : i.val + 1 < n
  · let i1 : Fin n := ⟨i.val + 1, hi⟩
    rw [rightCoupling_of_lt β i hi, rightNeighbor_of_lt (xi α β) i hi, xi_def]
    have hD : 0 < sppPrecision α β i1 := sppPrecision_pos hα hβ i1
    have hlt : β ⟨i.val, by omega⟩ * α i < sppPrecision α β i1 := by
      rw [sppPrecision_def]
      have hpos1 : 0 < α i1 := hα i1
      have hleft_c : leftCoupling β i1 = β ⟨i.val, by omega⟩ :=
        leftCoupling_of_pos β i1 (by dsimp [i1]; omega)
      have hleft_n : leftNeighbor α i1 = α i :=
        leftNeighbor_of_pos α i1 (by dsimp [i1]; omega)
      have hright_nonneg : 0 ≤ rightCoupling β i1 * rightNeighbor α i1 :=
        mul_nonneg (rightCoupling_nonneg hβ i1) (rightNeighbor_nonneg (fun k ↦ (hα k).le) i1)
      rw [hleft_c, hleft_n]
      linarith
    have hmul : β ⟨i.val, by omega⟩ * (sppPrecision α β i1)⁻¹ < (α i)⁻¹ := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hD, inv_mul_eq_div, lt_div_iff₀ (hα i)]
      exact hlt
    exact hmul
  · have hlast : i.val + 1 = n := by omega
    rw [rightCoupling_last β i hlast, zero_mul]
    exact inv_pos.mpr (hα i)

/-- Upper bound `β_i ξ_{i+1} ≤ α_i⁻¹` on the right-neighbor reciprocal precision term. -/
theorem rightCoupling_mul_rightNeighbor_xi_le_inv_alpha {n : ℕ} {α : Fin n → ℝ}
    {β : Fin (n - 1) → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ j, 0 ≤ β j) (i : Fin n) :
    rightCoupling β i * rightNeighbor (xi α β) i ≤ (α i)⁻¹ :=
  (rightCoupling_mul_rightNeighbor_xi_lt_inv_alpha hα hβ i).le

/-- Strict upper bound `β_{i-1} ξ_{i-1} < α_i⁻¹` on the left-neighbor reciprocal precision term. -/
theorem leftCoupling_mul_leftNeighbor_xi_lt_inv_alpha {n : ℕ} {α : Fin n → ℝ}
    {β : Fin (n - 1) → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ j, 0 ≤ β j) (i : Fin n) :
    leftCoupling β i * leftNeighbor (xi α β) i < (α i)⁻¹ := by
  by_cases hi : 0 < i.val
  · let i0 : Fin n := ⟨i.val - 1, by omega⟩
    rw [leftCoupling_of_pos β i hi, leftNeighbor_of_pos (xi α β) i hi, xi_def]
    have hD : 0 < sppPrecision α β i0 := sppPrecision_pos hα hβ i0
    have hlt : β ⟨i.val - 1, by omega⟩ * α i < sppPrecision α β i0 := by
      rw [sppPrecision_def]
      have hpos0 : 0 < α i0 := hα i0
      have hright_c : rightCoupling β i0 = β ⟨i.val - 1, by omega⟩ := by
        rw [rightCoupling_of_lt β i0 (by dsimp [i0]; omega)]
      have hright_n : rightNeighbor α i0 = α i := by
        rw [rightNeighbor_of_lt α i0 (by dsimp [i0]; omega)]
        congr 1
        ext
        dsimp [i0]
        omega
      have hleft_nonneg : 0 ≤ leftCoupling β i0 * leftNeighbor α i0 :=
        mul_nonneg (leftCoupling_nonneg hβ i0) (leftNeighbor_nonneg (fun k ↦ (hα k).le) i0)
      rw [hright_c, hright_n]
      linarith
    have hmul : β ⟨i.val - 1, by omega⟩ * (sppPrecision α β i0)⁻¹ < (α i)⁻¹ := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hD, inv_mul_eq_div, lt_div_iff₀ (hα i)]
      exact hlt
    exact hmul
  · have hlc : leftCoupling β i = 0 := by
      rw [leftCoupling_def]
      simp [hi]
    rw [hlc, zero_mul]
    exact inv_pos.mpr (hα i)

/-- Upper bound `β_{i-1} ξ_{i-1} ≤ α_i⁻¹` on the left-neighbor reciprocal precision term. -/
theorem leftCoupling_mul_leftNeighbor_xi_le_inv_alpha {n : ℕ} {α : Fin n → ℝ}
    {β : Fin (n - 1) → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ j, 0 ≤ β j) (i : Fin n) :
    leftCoupling β i * leftNeighbor (xi α β) i ≤ (α i)⁻¹ :=
  (leftCoupling_mul_leftNeighbor_xi_lt_inv_alpha hα hβ i).le

/-- Lower and upper bounds on the left-hand side of the first-order stationarity identity. -/
theorem alpha_stationary_lhs_bounds {n : ℕ} (a : ℝ) {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ}
    (hα : ∀ k, 0 < α k) (hβ : ∀ j, 0 ≤ β j) (i : Fin n) :
    (a - 1) / α i ≤
      (a - 1) / α i +
        (1 / 2 : ℝ) * (xi α β i + rightCoupling β i * rightNeighbor (xi α β) i +
          leftCoupling β i * leftNeighbor (xi α β) i) ∧
    (a - 1) / α i +
      (1 / 2 : ℝ) * (xi α β i + rightCoupling β i * rightNeighbor (xi α β) i +
        leftCoupling β i * leftNeighbor (xi α β) i) ≤
      (a + 1 / 2) / α i := by
  have hxi_pos : 0 < xi α β i := xi_pos hα hβ i
  have hxi_nonneg : ∀ k, 0 ≤ xi α β k := fun k ↦ (xi_pos hα hβ k).le
  have hright_nonneg : 0 ≤ rightCoupling β i * rightNeighbor (xi α β) i :=
    mul_nonneg (rightCoupling_nonneg hβ i) (rightNeighbor_nonneg hxi_nonneg i)
  have hleft_nonneg : 0 ≤ leftCoupling β i * leftNeighbor (xi α β) i :=
    mul_nonneg (leftCoupling_nonneg hβ i) (leftNeighbor_nonneg hxi_nonneg i)
  have h1 := xi_le_inv_alpha hα hβ i
  have h2 := rightCoupling_mul_rightNeighbor_xi_le_inv_alpha hα hβ i
  have h3 := leftCoupling_mul_leftNeighbor_xi_le_inv_alpha hα hβ i
  constructor
  · linarith
  · have hsum : (a - 1) / α i + (1 / 2 : ℝ) * ((α i)⁻¹ + (α i)⁻¹ + (α i)⁻¹) =
        (a + 1 / 2) / α i := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    linarith

/-- Equivalence between vanishing `alphaPartialDeriv` and the balanced stationarity equation. -/
theorem alphaPartialDeriv_eq_zero_iff {n : ℕ} (a b : ℝ) (s α : Fin n → ℝ)
    (β : Fin (n - 1) → ℝ) (i : Fin n) :
    alphaPartialDeriv a b s α β i = 0 ↔
      (a - 1) / α i +
        (1 / 2 : ℝ) * (xi α β i + rightCoupling β i * rightNeighbor (xi α β) i +
          leftCoupling β i * leftNeighbor (xi α β) i) =
      b + (1 / 2 : ℝ) * eta s β i := by
  rw [alphaPartialDeriv_def]
  constructor <;> intro h <;> linarith

/-- Stationary-point interval theorem: every positive solution of `alphaPartialDeriv = 0`
lies in the closed interval `[(a - 1)/(b + (1/2) η_i), (a + 1/2)/(b + (1/2) η_i)]`. -/
theorem alpha_stationary_mem_Icc {n : ℕ} (a b : ℝ) {s α : Fin n → ℝ} {β : Fin (n - 1) → ℝ}
    (i : Fin n) (hα : ∀ k, 0 < α k) (hβ : ∀ j, 0 ≤ β j) (hs : ∀ k, 0 ≤ s k) (hb : 0 < b)
    (hstat : alphaPartialDeriv a b s α β i = 0) :
    α i ∈ Set.Icc ((a - 1) / (b + (1 / 2 : ℝ) * eta s β i))
      ((a + 1 / 2) / (b + (1 / 2 : ℝ) * eta s β i)) := by
  have heq := (alphaPartialDeriv_eq_zero_iff a b s α β i).mp hstat
  obtain ⟨hlb, hub⟩ := alpha_stationary_lhs_bounds a hα hβ i
  rw [heq] at hlb hub
  have hden : 0 < b + (1 / 2 : ℝ) * eta s β i := by
    have heta := eta_nonneg hs hβ i
    linarith
  have hαi : 0 < α i := hα i
  constructor
  · rw [div_le_iff₀ hden]
    have hmul := (div_le_iff₀ hαi).mp hlb
    linarith
  · rw [le_div_iff₀ hden]
    have hmul := (le_div_iff₀ hαi).mp hub
    linarith

/-- Stationary-point interval corollary directly in terms of the coordinate derivative of
`qAlphaBeta`. -/
theorem alpha_stationary_mem_Icc_of_deriv_eq_zero {n : ℕ} (a b c d : ℝ)
    {s α : Fin n → ℝ} {β : Fin (n - 1) → ℝ} (i : Fin n)
    (hα : ∀ k, 0 < α k) (hβ : ∀ j, 0 ≤ β j) (hs : ∀ k, 0 ≤ s k) (hb : 0 < b)
    (hderiv : deriv (fun x ↦ qAlphaBeta a b c d s (Function.update α i x) β) (α i) = 0) :
    α i ∈ Set.Icc ((a - 1) / (b + (1 / 2 : ℝ) * eta s β i))
      ((a + 1 / 2) / (b + (1 / 2 : ℝ) * eta s β i)) := by
  rw [deriv_qAlphaBeta_alpha a b c d s i hα hβ] at hderiv
  exact alpha_stationary_mem_Icc a b i hα hβ hs hb hderiv

/-- Explicit `n = 2` joint non-vacuity witness for `alpha_stationary_mem_Icc` and
`alpha_stationary_mem_Icc_of_deriv_eq_zero`: with `a = 2 > 1`, `b = 1 > 0`, `c = 2`, `d = 1`,
`s = ![1/2, 1/2] > 0`, `α = ![1, 1] > 0`, and `β = ![1] > 0`, every coordinate `i : Fin 2`
satisfies `alphaPartialDeriv = 0`, `deriv = 0`, and stationary-interval membership. -/
theorem exists_alpha_stationary_mem_Icc_witness :
    ∃ (a b c d : ℝ) (s α : Fin 2 → ℝ) (β : Fin 1 → ℝ),
      1 < a ∧ 0 < b ∧ (∀ k, 0 < s k) ∧ (∀ k, 0 < α k) ∧ (∀ j, 0 < β j) ∧
      (∀ i : Fin 2, alphaPartialDeriv a b s α β i = 0) ∧
      (∀ i : Fin 2,
        deriv (fun x ↦ qAlphaBeta a b c d s (Function.update α i x) β) (α i) = 0) ∧
      (∀ i : Fin 2,
        α i ∈ Set.Icc ((a - 1) / (b + (1 / 2 : ℝ) * eta s β i))
          ((a + 1 / 2) / (b + (1 / 2 : ℝ) * eta s β i))) := by
  let s : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let α : Fin 2 → ℝ := ![1, 1]
  let β : Fin 1 → ℝ := ![1]
  have hα_pos : ∀ k : Fin 2, 0 < α k := fun k ↦ by fin_cases k <;> norm_num [α]
  have hβ_pos : ∀ j : Fin 1, 0 < β j := fun j ↦ by fin_cases j; norm_num [β]
  have hs_pos : ∀ k : Fin 2, 0 < s k := fun k ↦ by fin_cases k <;> norm_num [s]
  have hβ_nn : ∀ j : Fin 1, 0 ≤ β j := fun j ↦ (hβ_pos j).le
  have hs_nn : ∀ k : Fin 2, 0 ≤ s k := fun k ↦ (hs_pos k).le
  have hstat : ∀ i : Fin 2, alphaPartialDeriv 2 1 s α β i = 0 := by
    intro i
    fin_cases i <;>
      simp [alphaPartialDeriv_def, xi_def, eta_def, sppPrecision_def,
        leftCoupling_def, rightCoupling_def, leftNeighbor_def, rightNeighbor_def, s, α, β] <;>
      norm_num
  have hderiv : ∀ i : Fin 2,
      deriv (fun x ↦ qAlphaBeta 2 1 2 1 s (Function.update α i x) β) (α i) = 0 := by
    intro i
    rw [deriv_qAlphaBeta_alpha 2 1 2 1 s i hα_pos hβ_nn]
    exact hstat i
  refine ⟨2, 1, 2, 1, s, α, β, by norm_num, by norm_num, hs_pos, hα_pos, hβ_pos, hstat, hderiv,
    fun i ↦ alpha_stationary_mem_Icc_of_deriv_eq_zero 2 1 2 1 i hα_pos hβ_nn hs_nn (by norm_num)
      (hderiv i)⟩

/-! ### Analytical Precision Update and Classical SBL Reduction -/

/-- The closed-form analytical precision update is strictly positive for `a + 1/2 > 0`, `b > 0`,
nonnegative second moments `s`, and nonnegative couplings `β`. -/
theorem alphaUpdate_pos {n : ℕ} {a b : ℝ} {s : Fin n → ℝ} {β : Fin (n - 1) → ℝ}
    (ha : 0 < a + 1 / 2) (hb : 0 < b) (hs : ∀ k, 0 ≤ s k) (hβ : ∀ j, 0 ≤ β j) (i : Fin n) :
    0 < alphaUpdate a b s β i := by
  rw [alphaUpdate_def]
  have hden : 0 < b + (1 / 2 : ℝ) * eta s β i := by
    have heta := eta_nonneg hs hβ i
    linarith
  exact div_pos ha hden

/-- At zero coupling `β = 0`, the neighbor-weighted moment `η_i` collapses to `s_i`. -/
theorem eta_zero {n : ℕ} (s : Fin n → ℝ) (i : Fin n) :
    eta s (0 : Fin (n - 1) → ℝ) i = s i := by
  rw [eta_def]
  have hlc : leftCoupling (0 : Fin (n - 1) → ℝ) i = 0 := by
    rw [leftCoupling_def]
    simp
  have hrc : rightCoupling (0 : Fin (n - 1) → ℝ) i = 0 := by
    rw [rightCoupling_def]
    simp
  rw [hlc, hrc]
  ring

/-- At zero coupling `β = 0`, `alphaUpdate` recovers the classical SBL precision update. -/
theorem alphaUpdate_zero_eq_classical_SBL {n : ℕ} (a b : ℝ) (s : Fin n → ℝ) (i : Fin n) :
    alphaUpdate a b s (0 : Fin (n - 1) → ℝ) i = (a + 1 / 2) / (b + (1 / 2) * s i) := by
  rw [alphaUpdate_def, eta_zero]

/-- The analytical update `alphaUpdate` equals the upper endpoint of the stationary interval. -/
theorem alphaUpdate_eq_upper_bound {n : ℕ} (a b : ℝ) (s : Fin n → ℝ)
    (β : Fin (n - 1) → ℝ) (i : Fin n) :
    alphaUpdate a b s β i = (a + 1 / 2) / (b + (1 / 2 : ℝ) * eta s β i) :=
  alphaUpdate_def a b s β i

/-- Every positive stationary point `α_i` of `qAlphaBeta` is bounded above by `alphaUpdate`. -/
theorem alpha_stationary_le_alphaUpdate {n : ℕ} (a b : ℝ) {s α : Fin n → ℝ}
    {β : Fin (n - 1) → ℝ} (i : Fin n) (hα : ∀ k, 0 < α k) (hβ : ∀ j, 0 ≤ β j)
    (hs : ∀ k, 0 ≤ s k) (hb : 0 < b) (hstat : alphaPartialDeriv a b s α β i = 0) :
    α i ≤ alphaUpdate a b s β i := by
  rw [alphaUpdate_eq_upper_bound]
  exact (alpha_stationary_mem_Icc a b i hα hβ hs hb hstat).2

/-! ### Adaptive Boundary Overestimation Monotonicity Mechanism -/

private theorem leftCoupling_mono {n : ℕ} {β₁ β₂ : Fin (n - 1) → ℝ}
    (hβ : ∀ j, β₁ j ≤ β₂ j) (i : Fin n) :
    leftCoupling β₁ i ≤ leftCoupling β₂ i := by
  rw [leftCoupling_def, leftCoupling_def]
  split_ifs with h
  · exact hβ _
  · exact le_rfl

private theorem rightCoupling_mono {n : ℕ} {β₁ β₂ : Fin (n - 1) → ℝ}
    (hβ : ∀ j, β₁ j ≤ β₂ j) (i : Fin n) :
    rightCoupling β₁ i ≤ rightCoupling β₂ i := by
  rw [rightCoupling_def, rightCoupling_def]
  split_ifs with h
  · exact hβ _
  · exact le_rfl

/-- Increasing coupling weights monotonically increases `η_i` for nonnegative second moments `s`. -/
theorem eta_mono_beta {n : ℕ} {s : Fin n → ℝ} {β₁ β₂ : Fin (n - 1) → ℝ}
    (hs : ∀ k, 0 ≤ s k) (hβ : ∀ j, β₁ j ≤ β₂ j) (i : Fin n) :
    eta s β₁ i ≤ eta s β₂ i := by
  rw [eta_def, eta_def]
  have hr := mul_le_mul_of_nonneg_right (rightCoupling_mono hβ i) (rightNeighbor_nonneg hs i)
  have hl := mul_le_mul_of_nonneg_right (leftCoupling_mono hβ i) (leftNeighbor_nonneg hs i)
  linarith

/-- Increasing coupling weights monotonically decreases the updated precision `alphaUpdate`,
equivalently increasing prior variance `α_i⁻¹` (the boundary overestimation mechanism). -/
theorem alphaUpdate_anti_beta {n : ℕ} {a b : ℝ} {s : Fin n → ℝ}
    {β₁ β₂ : Fin (n - 1) → ℝ} (ha : 0 < a + 1 / 2) (hb : 0 < b)
    (hs : ∀ k, 0 ≤ s k) (hβ₁ : ∀ j, 0 ≤ β₁ j) (hβ : ∀ j, β₁ j ≤ β₂ j) (i : Fin n) :
    alphaUpdate a b s β₂ i ≤ alphaUpdate a b s β₁ i := by
  rw [alphaUpdate_def, alphaUpdate_def]
  have hden1 : 0 < b + (1 / 2 : ℝ) * eta s β₁ i := by
    have heta := eta_nonneg hs hβ₁ i
    linarith
  have hden_le : b + (1 / 2 : ℝ) * eta s β₁ i ≤ b + (1 / 2 : ℝ) * eta s β₂ i := by
    have hmono := eta_mono_beta hs hβ i
    linarith
  exact div_le_div_of_nonneg_left ha.le hden1 hden_le

private theorem update_nonneg {m : ℕ} {β : Fin m → ℝ} (hβ : ∀ j, 0 ≤ β j)
    (j₀ : Fin m) {v : ℝ} (hv : 0 ≤ v) : ∀ j, 0 ≤ Function.update β j₀ v j := by
  intro j
  by_cases hj : j = j₀
  · subst hj; rw [Function.update_self]; exact hv
  · rw [Function.update_of_ne hj]; exact hβ j

private theorem alphaUpdate_lt_of_eta_lt {n : ℕ} {a b : ℝ} {s : Fin n → ℝ}
    {β₁ β₂ : Fin (n - 1) → ℝ} (ha : 0 < a + 1 / 2) (hb : 0 < b) (hs : ∀ k, 0 ≤ s k)
    (hβ₁ : ∀ j, 0 ≤ β₁ j) (i : Fin n) (heta : eta s β₁ i < eta s β₂ i) :
    alphaUpdate a b s β₂ i < alphaUpdate a b s β₁ i := by
  rw [alphaUpdate_def, alphaUpdate_def]
  have hden₁ : 0 < b + (1 / 2 : ℝ) * eta s β₁ i := by have := eta_nonneg hs hβ₁ i; linarith
  exact div_lt_div_of_pos_left ha hden₁ (by linarith)

/-- At a left block boundary where `s_{i-1} > 0`, shrinking the left edge coupling `β_{i-1}`
strictly increases the precision update `alphaUpdate` at `i`, suppressing boundary leakage. -/
theorem alphaUpdate_strict_increase_at_left_boundary {n : ℕ} {a b : ℝ} {s : Fin n → ℝ}
    {β : Fin (n - 1) → ℝ} {β_small : ℝ} (i : Fin n) (hi : 0 < i.val)
    (ha : 0 < a + 1 / 2) (hb : 0 < b) (hs : ∀ k, 0 ≤ s k)
    (hs_left : 0 < s ⟨i.val - 1, by omega⟩) (hβ : ∀ j, 0 ≤ β j)
    (hβ_small_nonneg : 0 ≤ β_small)
    (hβ_lt : β_small < β ⟨i.val - 1, by omega⟩) :
    alphaUpdate a b s β i <
      alphaUpdate a b s (Function.update β ⟨i.val - 1, by omega⟩ β_small) i := by
  set jL : Fin (n - 1) := ⟨i.val - 1, by omega⟩
  set β' : Fin (n - 1) → ℝ := Function.update β jL β_small
  apply alphaUpdate_lt_of_eta_lt ha hb hs (update_nonneg hβ jL hβ_small_nonneg) i
  have hright_eq : rightCoupling β' i = rightCoupling β i := by
    rw [rightCoupling_def, rightCoupling_def]
    split_ifs with hr
    · have hne : (⟨i.val, by omega⟩ : Fin (n - 1)) ≠ jL := by
        intro h; have := congrArg Fin.val h; dsimp [jL] at this; omega
      exact Function.update_of_ne hne β_small β
    · rfl
  rw [eta_def, eta_def, hright_eq, leftCoupling_of_pos β' i hi, leftCoupling_of_pos β i hi,
    leftNeighbor_of_pos s i hi]
  have hself : β' jL = β_small := Function.update_self jL β_small β
  rw [hself]
  have hmul := mul_lt_mul_of_pos_right hβ_lt hs_left
  linarith

/-- At a right block boundary where `s_{i+1} > 0`, shrinking the right edge coupling `β_i`
strictly increases the precision update `alphaUpdate` at `i`, suppressing boundary leakage. -/
theorem alphaUpdate_strict_increase_at_right_boundary {n : ℕ} {a b : ℝ} {s : Fin n → ℝ}
    {β : Fin (n - 1) → ℝ} {β_small : ℝ} (i : Fin n) (hi : i.val + 1 < n)
    (ha : 0 < a + 1 / 2) (hb : 0 < b) (hs : ∀ k, 0 ≤ s k)
    (hs_right : 0 < s ⟨i.val + 1, hi⟩) (hβ : ∀ j, 0 ≤ β j)
    (hβ_small_nonneg : 0 ≤ β_small)
    (hβ_lt : β_small < β ⟨i.val, by omega⟩) :
    alphaUpdate a b s β i <
      alphaUpdate a b s (Function.update β ⟨i.val, by omega⟩ β_small) i := by
  set jR : Fin (n - 1) := ⟨i.val, by omega⟩
  set β' : Fin (n - 1) → ℝ := Function.update β jR β_small
  apply alphaUpdate_lt_of_eta_lt ha hb hs (update_nonneg hβ jR hβ_small_nonneg) i
  have hleft_eq : leftCoupling β' i = leftCoupling β i := by
    rw [leftCoupling_def, leftCoupling_def]
    split_ifs with hl
    · have hne : (⟨i.val - 1, by omega⟩ : Fin (n - 1)) ≠ jR := by
        intro h; have := congrArg Fin.val h; dsimp [jR] at this; omega
      exact Function.update_of_ne hne β_small β
    · rfl
  rw [eta_def, eta_def, hleft_eq, rightCoupling_of_lt β' i hi, rightCoupling_of_lt β i hi,
    rightNeighbor_of_lt s i hi]
  have hself : β' jR = β_small := Function.update_self jR β_small β
  rw [hself]
  have hmul := mul_lt_mul_of_pos_right hβ_lt hs_right
  linarith

/-- At a two-sided block boundary where both `s_{i-1} > 0` and `s_{i+1} > 0`, shrinking both
adjacent couplings `β_{i-1}` and `β_i` strictly increases `alphaUpdate` at `i`. -/
theorem alphaUpdate_strict_increase_at_two_sided_boundary {n : ℕ} {a b : ℝ} {s : Fin n → ℝ}
    {β : Fin (n - 1) → ℝ} {β_left β_right : ℝ} (i : Fin n)
    (hl : 0 < i.val) (hr : i.val + 1 < n)
    (ha : 0 < a + 1 / 2) (hb : 0 < b) (hs : ∀ k, 0 ≤ s k)
    (hs_left : 0 < s ⟨i.val - 1, by omega⟩) (hs_right : 0 < s ⟨i.val + 1, hr⟩)
    (hβ : ∀ j, 0 ≤ β j) (hβ_left_nonneg : 0 ≤ β_left) (hβ_right_nonneg : 0 ≤ β_right)
    (hβ_left_lt : β_left < β ⟨i.val - 1, by omega⟩)
    (hβ_right_lt : β_right < β ⟨i.val, by omega⟩) :
    alphaUpdate a b s β i <
      alphaUpdate a b s
        (Function.update (Function.update β ⟨i.val - 1, by omega⟩ β_left)
          ⟨i.val, by omega⟩ β_right) i := by
  set β1 := Function.update β ⟨i.val - 1, by omega⟩ β_left
  have h1 := alphaUpdate_strict_increase_at_left_boundary i hl ha hb hs hs_left hβ
    hβ_left_nonneg hβ_left_lt
  have hne : (⟨i.val, by omega⟩ : Fin (n - 1)) ≠ ⟨i.val - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hβ1_right : β1 ⟨i.val, by omega⟩ = β ⟨i.val, by omega⟩ :=
    Function.update_of_ne hne β_left β
  have h2 := alphaUpdate_strict_increase_at_right_boundary (β := β1) i hr ha hb hs hs_right
    (update_nonneg hβ ⟨i.val - 1, by omega⟩ hβ_left_nonneg) hβ_right_nonneg (by rwa [hβ1_right])
  exact lt_trans h1 h2

/-- When both couplings incident to coordinate `i` vanish, `η_i` collapses locally to `s_i`
regardless of the coupling weights elsewhere in the signal. -/
theorem eta_eq_self_of_boundary_couplings_zero {n : ℕ} (s : Fin n → ℝ)
    (β : Fin (n - 1) → ℝ) (i : Fin n)
    (hleft : leftCoupling β i = 0) (hright : rightCoupling β i = 0) :
    eta s β i = s i := by
  rw [eta_def, hleft, hright]
  ring

/-- When both couplings incident to a boundary coordinate `i` vanish, `alphaUpdate` locally
recovers the decoupled classical SBL precision `(a + 1/2) / (b + (1/2) s_i)`. -/
theorem alphaUpdate_eq_classical_SBL_of_boundary_couplings_zero {n : ℕ}
    (a b : ℝ) (s : Fin n → ℝ) (β : Fin (n - 1) → ℝ) (i : Fin n)
    (hleft : leftCoupling β i = 0) (hright : rightCoupling β i = 0) :
    alphaUpdate a b s β i = (a + 1 / 2) / (b + (1 / 2) * s i) := by
  rw [alphaUpdate_def, eta_eq_self_of_boundary_couplings_zero s β i hleft hright]

end Papers.arxiv_2505_08518
