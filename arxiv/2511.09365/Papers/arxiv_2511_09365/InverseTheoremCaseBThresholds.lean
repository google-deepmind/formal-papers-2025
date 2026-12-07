module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, Mehtaab Sawhney, "Bounds for
   monochromatic solutions to $\{x+y,xy\}$", arXiv:2511.09365, https://arxiv.org/abs/2511.09365v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09365.InverseTheoremCaseBAux

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity

/-!
# Case B Parameter Thresholds for the Inverse Theorem

This module proves the unified parameter-hierarchy thresholds (`caseB_u_threshold`,
`caseB_thresholds`) used across the Case `\label{eq304b}` reduction (Section 5.2, lines 681–732
of Green and Sawhney, `arXiv:2511.09365v2`), under standard Lean axioms.

## Main declarations

* `caseB_u_threshold`: double-exponential parameter hierarchy lemma for `u = (log log N)^(1/10)`.
* `caseB_thresholds`: unified parameter threshold estimates for Steps 1–11 of the Case
  `\label{eq304b}` reduction.

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`), Section 5.2
(`\label{subsec41}`, lines 544–548, and lines 681–732): `caseB_thresholds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_09365

open Finset

/-! ### 4. Parameter Thresholds for Case `\label{eq304b}` -/

/-- Exponential-over-polynomial threshold in `u = (log log N)^(1/10)` for `0 < δ ≤ δ_u`. -/
theorem caseB_u_threshold (A_u : ℝ) (hAu : 0 < A_u) (M_u : ℕ) :
    ∃ δ_u > 0, ∀ {δ : ℝ} {N : ℕ}, 0 < δ → δ ≤ δ_u →
      1 / δ ≤ Real.log (Real.log (N : ℝ)) →
      100 ≤ (Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ) ∧
        ∀ (c0 : ℝ) (m : ℕ), 0 ≤ c0 → c0 ≤ A_u → m ≤ M_u →
          c0 * ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ)) ^ m ≤
            Real.exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ)) := by
  let U₀ : ℝ := max 100 (A_u * (((M_u + 1).factorial : ℕ) : ℝ))
  let δ_u : ℝ := (U₀ ^ 10)⁻¹
  have hU0_pos : 0 < U₀ := by dsimp [U₀]; positivity
  refine ⟨δ_u, by dsimp [δ_u]; positivity, fun {δ N} hδ0 hδ hLLN ↦ ?_⟩
  let u : ℝ := (Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ)
  have hu_geU0 : U₀ ≤ u := by
    have hU0_10 : U₀ ^ (10 : ℝ) ≤ 1 / δ := by
      rw [le_one_div (by positivity) hδ0]
      calc δ ≤ δ_u := hδ
        _ = (U₀ ^ (10 : ℕ))⁻¹ := rfl
        _ = 1 / U₀ ^ (10 : ℝ) := by rw [← Real.rpow_natCast, one_div]; norm_num
    have h1 : U₀ ≤ (1 / δ) ^ (1 / 10 : ℝ) := by
      have h2 := Real.rpow_le_rpow (by positivity) hU0_10 (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rwa [← Real.rpow_mul hU0_pos.le, show (10 : ℝ) * (1 / 10 : ℝ) = 1 by norm_num,
        Real.rpow_one] at h2
    exact h1.trans (Real.rpow_le_rpow (by positivity) hLLN (by norm_num))
  refine ⟨(le_max_left _ _ : (100 : ℝ) ≤ U₀).trans hu_geU0, fun c0 m hc0 hcA hmM ↦ ?_⟩
  have hm_fac : ((m + 1).factorial : ℝ) ≤ ((M_u + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hge : c0 * (((m + 1).factorial : ℕ) : ℝ) ≤ u :=
    ((mul_le_mul hcA hm_fac (by positivity) (by positivity)).trans (le_max_right _ _)).trans hu_geU0
  exact exp_poly_le_exp_of_ge
    (by linarith [le_max_left 100 (A_u * (((M_u + 1).factorial : ℕ) : ℝ))]) hge

private lemma caseB_logQ_bound (C_per B_per : ℝ) (hC_per : 0 < C_per) (hB_per : 1 ≤ B_per)
    (C₂ : ℕ) (hC₂ : 1 ≤ C₂) :
    ∃ δ_logQ > 0, ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 1000 → δ ≤ δ_logQ →
      3 ≤ ⌊δ ^ (-(C₂ : ℝ))⌋₊ ∧
        C_per * (Real.log (⌊δ ^ (-(C₂ : ℝ))⌋₊ : ℝ)) ^ B_per ≤ δ ^ (-(1 / 100 : ℝ)) := by
  let B_nat : ℕ := ⌈B_per⌉₊
  let m_logQ : ℕ := 200 * C₂ * B_nat
  have hB_nat_pos : 1 ≤ B_nat := Nat.ceil_pos.mpr (by linarith)
  have hm_logQ_pos : 1 ≤ m_logQ := by dsimp [m_logQ]; exact Nat.mul_pos (by omega) hB_nat_pos
  let K_logQ : ℝ := C_per * (m_logQ : ℝ) ^ B_nat
  let δ_logQ : ℝ := (K_logQ + 1) ^ (-200 : ℝ)
  have hK_pos : 0 < K_logQ + 1 := by dsimp [K_logQ]; positivity
  refine ⟨δ_logQ, by dsimp [δ_logQ]; positivity, fun {δ} hδ0 hδ1000 hδ_logQ ↦ ?_⟩
  let Q : ℕ := ⌊δ ^ (-(C₂ : ℝ))⌋₊
  have hQ_ge3 : 3 ≤ Q := Nat.le_floor <| by
    have h1 : (3 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
    have h2 := Real.rpow_le_rpow (by norm_num) h1 (Nat.cast_nonneg C₂)
    have h2' : (3 : ℝ) ≤ (3 : ℝ) ^ (C₂ : ℝ) := by
      rw [Real.rpow_natCast]; exact le_self_pow₀ (by norm_num) (by omega)
    rw [one_div, Real.inv_rpow hδ0.le, ← Real.rpow_neg hδ0.le] at h2
    simpa using h2'.trans h2
  refine ⟨hQ_ge3, ?_⟩
  have hlogQ_ge1 : 1 ≤ Real.log (Q : ℝ) := by
    have h3 : Real.exp 1 ≤ (Q : ℝ) :=
      (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]).trans (by exact_mod_cast hQ_ge3)
    simpa using Real.log_le_log (Real.exp_pos 1) h3
  have hlogQ_B : (Real.log (Q : ℝ)) ^ B_per ≤ (Real.log (Q : ℝ)) ^ B_nat := by
    rw [← Real.rpow_natCast (Real.log (Q : ℝ)) B_nat]
    exact Real.rpow_le_rpow_of_exponent_le hlogQ_ge1 (Nat.le_ceil B_per)
  have hlogQ_rpow := log_le_mul_rpow_inv (by exact_mod_cast (by omega : 1 ≤ Q) : (1 : ℝ) ≤ Q)
    hm_logQ_pos
  have hQ_rpow : (Q : ℝ) ^ ((m_logQ : ℝ)⁻¹) ≤ (1 / δ) ^ ((C₂ : ℝ) / (m_logQ : ℝ)) := by
    have hQ1 : (Q : ℝ) ≤ (1 / δ) ^ (C₂ : ℝ) := (Nat.floor_le (by positivity)).trans_eq
      (by rw [Real.rpow_neg hδ0.le, ← Real.inv_rpow hδ0.le, one_div])
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hQ1 (by positivity)).trans_eq
      (by rw [← Real.rpow_mul (by positivity), ← div_eq_mul_inv])
  have hpow_B : (Real.log (Q : ℝ)) ^ B_nat ≤ (m_logQ : ℝ) ^ B_nat * (1 / δ) ^ (1 / 200 : ℝ) := by
    calc (Real.log (Q : ℝ)) ^ B_nat
        ≤ ((m_logQ : ℝ) * (Q : ℝ) ^ ((m_logQ : ℝ)⁻¹)) ^ B_nat :=
          pow_le_pow_left₀ (by linarith) hlogQ_rpow B_nat
      _ = (m_logQ : ℝ) ^ B_nat * ((Q : ℝ) ^ ((m_logQ : ℝ)⁻¹)) ^ B_nat := mul_pow _ _ _
      _ ≤ (m_logQ : ℝ) ^ B_nat * ((1 / δ) ^ ((C₂ : ℝ) / (m_logQ : ℝ))) ^ B_nat := by gcongr
      _ = (m_logQ : ℝ) ^ B_nat * (1 / δ) ^ (1 / 200 : ℝ) := by
          congr 1; rw [← Real.rpow_natCast _ B_nat, ← Real.rpow_mul (by positivity)]; congr 1
          have hm_eq : (m_logQ : ℝ) = 200 * (C₂ : ℝ) * (B_nat : ℝ) := by
            dsimp [m_logQ]; push_cast; ring
          rw [hm_eq]
          field_simp [Nat.cast_ne_zero.mpr (by omega : C₂ ≠ 0),
            Nat.cast_ne_zero.mpr (by omega : B_nat ≠ 0)]
  have hK_le : K_logQ ≤ (1 / δ) ^ (1 / 200 : ℝ) := by
    have hinv_le : (K_logQ + 1) ^ (200 : ℝ) ≤ 1 / δ := by
      rw [le_one_div (by positivity) hδ0]
      exact hδ_logQ.trans_eq (by dsimp [δ_logQ]; rw [Real.rpow_neg hK_pos.le, one_div])
    have h2 := Real.rpow_le_rpow (by positivity) hinv_le (by norm_num : (0 : ℝ) ≤ 1 / 200)
    rw [← Real.rpow_mul hK_pos.le, show (200 : ℝ) * (1 / 200 : ℝ) = 1 by norm_num,
      Real.rpow_one] at h2
    linarith
  have hprod_delta :
      (1 / δ) ^ (1 / 200 : ℝ) * (1 / δ) ^ (1 / 200 : ℝ) = δ ^ (-(1 / 100 : ℝ)) := by
    rw [← Real.rpow_add (by positivity), one_div, Real.inv_rpow hδ0.le, Real.rpow_neg hδ0.le]
    norm_num
  calc C_per * (Real.log (Q : ℝ)) ^ B_per
      ≤ C_per * (Real.log (Q : ℝ)) ^ B_nat := by gcongr
    _ ≤ C_per * ((m_logQ : ℝ) ^ B_nat * (1 / δ) ^ (1 / 200 : ℝ)) := by gcongr
    _ = K_logQ * (1 / δ) ^ (1 / 200 : ℝ) := by dsimp [K_logQ]; ring
    _ ≤ (1 / δ) ^ (1 / 200 : ℝ) * (1 / δ) ^ (1 / 200 : ℝ) := by gcongr
    _ = δ ^ (-(1 / 100 : ℝ)) := hprod_delta

private lemma caseB_quarter_threshold :
    ∃ δ_q > 0, δ_q ≤ 1 / 1000 ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ δ_q → δ ^ (1 / 100 : ℝ) ≤ 1 / 4 := by
  refine ⟨(1 / 4 : ℝ) ^ 100, by positivity,
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 5 ≤ 100)).trans (by norm_num),
    fun {δ} hδ0 hδ ↦ ?_⟩
  have h1 := Real.rpow_le_rpow hδ0.le hδ (by norm_num : (0 : ℝ) ≤ 1 / 100)
  have h2 : ((1 / 4 : ℝ) ^ 100) ^ (1 / 100 : ℝ) = 1 / 4 := by
    rw [← Real.rpow_natCast _ 100, ← Real.rpow_mul (by norm_num),
      show ((100 : ℕ) : ℝ) * (1 / 100 : ℝ) = 1 by norm_num, Real.rpow_one]
  linarith

private lemma rpow_cancel_expu {δ c K a b u : ℝ} (hδ0 : 0 < δ) (hc : 0 < c) (hK : 0 ≤ K)
    (hprod : (K / c) * δ ^ (-(a + b)) ≤ Real.exp u) :
    δ ^ (-a) * (K * (Real.exp u)⁻¹) ≤ c * δ ^ b := by
  by_cases hK0 : K = 0
  · subst hK0; simp only [zero_mul, mul_zero]; exact mul_nonneg hc.le (Real.rpow_nonneg hδ0.le _)
  have hK_pos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
  have hinv : (Real.exp u)⁻¹ ≤ ((K / c) * δ ^ (-(a + b)))⁻¹ := inv_anti₀ (by positivity) hprod
  calc δ ^ (-a) * (K * (Real.exp u)⁻¹)
      ≤ δ ^ (-a) * (K * ((K / c) * δ ^ (-(a + b)))⁻¹) := by gcongr
    _ = c * (δ ^ (-a) * (δ ^ (-(a + b)))⁻¹) := by field_simp [hK_pos.ne', hc.ne']
    _ = c * δ ^ b := by
        congr 1; rw [← Real.rpow_neg hδ0.le, neg_neg, ← Real.rpow_add hδ0]; congr 1; ring

private lemma delta_rpow_neg_le_u {δ u : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ_pow : ∀ m : ℕ, δ ^ (-(m : ℝ)) ≤ u ^ (10 * m)) {r : ℝ} {m : ℕ} (hr : r ≤ (m : ℝ)) :
    δ ^ (-r) ≤ u ^ (10 * m) :=
  (Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (by linarith)).trans (hδ_pow m)

private lemma delta_rpow_96_le {δ c : ℝ} (hδ0 : 0 < δ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hδc : δ ≤ c ^ 2) : δ ^ (96 / 100 : ℝ) ≤ c := by
  have h1 : δ ^ (96 / 100 : ℝ) ≤ δ ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hδ0 (hδc.trans (pow_le_one₀ hc0 hc1)) (by norm_num)
  have h2 : δ ^ (1 / 2 : ℝ) ≤ (c ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hδ0.le hδc (by norm_num)
  have h3 : (c ^ 2) ^ (1 / 2 : ℝ) = c := by
    rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc0]; norm_num
  linarith only [h1, h2, h3]

private lemma exp_four_rpow_prod_le {s x₁ x₂ x₃ x₄ : ℝ}
    (h₁ : x₁ ≤ Real.exp s) (h₂ : x₂ ≤ Real.exp s)
    (h₃ : x₃ ≤ Real.exp s) (h₄ : x₄ ≤ Real.exp s)
    (_hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃) (hx₄ : 0 ≤ x₄) :
    x₁ * x₂ * x₃ * x₄ ≤ Real.exp (4 * s) := by
  have hexp4 : Real.exp s ^ 4 = Real.exp (4 * s) := by rw [← Real.exp_nat_mul]; norm_num
  have h12 := mul_le_mul h₁ h₂ hx₂ (Real.exp_pos _).le
  have h34 := mul_le_mul h₃ h₄ hx₄ (Real.exp_pos _).le
  have h1234 := mul_le_mul h12 h34 (mul_nonneg hx₃ hx₄) (by positivity)
  calc x₁ * x₂ * x₃ * x₄ = x₁ * x₂ * (x₃ * x₄) := by ring
    _ ≤ (Real.exp s * Real.exp s) * (Real.exp s * Real.exp s) := h1234
    _ = Real.exp s ^ 4 := by ring
    _ = Real.exp (4 * s) := hexp4

private lemma caseB_prod_log_rpow_le {δ L_N u m P C c a b A_u : ℝ} {M_u m_u : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hL_N : 0 < L_N) (hLN1 : 1 ≤ L_N ^ (1 / 4 : ℝ))
    (hP1 : 1 ≤ P) (hP_exp : P ≤ Real.exp (m * L_N ^ (1 / 4 : ℝ)))
    (hC : 0 ≤ C) (hc : 0 < c) (hab : a + b ≤ (m_u : ℝ)) (h10m : 10 * m_u ≤ M_u)
    (hcoeff : (m + 1) * C / c ≤ A_u)
    (hdiv : (m + 1) * C * L_N ^ (1 / 4 : ℝ) / L_N ≤ (m + 1) * C * (Real.exp u)⁻¹)
    (hδ_u : ∀ n : ℕ, δ ^ (-(n : ℝ)) ≤ u ^ (10 * n))
    (hu_exp : ∀ (c0 : ℝ) (n : ℕ), 0 ≤ c0 → c0 ≤ A_u → n ≤ M_u → c0 * u ^ n ≤ Real.exp u) :
    δ ^ (-a) * (C * (1 + Real.log P) / L_N) ≤ c * δ ^ b := by
  have hm0 : 0 ≤ m := by
    have h0 : 0 ≤ Real.log P := Real.log_nonneg hP1
    have h1 : Real.log P ≤ m * L_N ^ (1 / 4 : ℝ) :=
      (Real.log_le_log (by linarith) hP_exp).trans_eq (Real.log_exp _)
    have hLN4 : 0 < L_N ^ (1 / 4 : ℝ) := by positivity
    nlinarith
  have hlog : 1 + Real.log P ≤ (m + 1) * L_N ^ (1 / 4 : ℝ) := by
    have h1 := (Real.log_le_log (by linarith) hP_exp).trans_eq (Real.log_exp _)
    linarith
  have hfrac : C * (1 + Real.log P) / L_N ≤ (m + 1) * C * (Real.exp u)⁻¹ := by
    calc C * (1 + Real.log P) / L_N = C * ((1 + Real.log P) / L_N) := mul_div_assoc _ _ _
      _ ≤ C * ((m + 1) * L_N ^ (1 / 4 : ℝ) / L_N) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog hL_N.le) hC
      _ = (m + 1) * C * L_N ^ (1 / 4 : ℝ) / L_N := by ring
      _ ≤ (m + 1) * C * (Real.exp u)⁻¹ := hdiv
  have hexp : ((m + 1) * C / c) * δ ^ (-(a + b)) ≤ Real.exp u :=
    (mul_le_mul_of_nonneg_left (delta_rpow_neg_le_u hδ0 hδ1 hδ_u hab) (by positivity)).trans
      (hu_exp _ (10 * m_u) (by positivity) hcoeff h10m)
  exact (mul_le_mul_of_nonneg_left hfrac (Real.rpow_nonneg hδ0.le _)).trans
    (rpow_cancel_expu hδ0 hc (by positivity) hexp)

private lemma caseB_hierarchy_core {δ A_u LL_N L_N u : ℝ} {M_u N : ℕ} {P₁ P₂ P'₁ P'₂ X : ℝ}
    (hLLN_eq : LL_N = Real.log L_N) (hLN_eq : L_N = Real.log (N : ℝ))
    (hu_eq : u = LL_N ^ (1 / 10 : ℝ))
    (hδ0 : 0 < δ) (hLLN : 1 / δ ≤ LL_N)
    (hP'₁ : Real.exp (Real.exp u) ≤ P'₁) (h12 : P'₁ < P'₂)
    (hP2 : P₂ < Real.exp (L_N ^ (1 / 4 : ℝ))) (hP1_p2 : P'₂ ^ 10 ≤ P₁)
    (hXlo : P₁ ≤ X) (hXhi : X ≤ P₂) (hAu10 : 10 ≤ A_u) (hMu1 : 1 ≤ M_u)
    (hu_ge100 : 100 ≤ u)
    (hu_exp : ∀ (c0 : ℝ) (m : ℕ), 0 ≤ c0 → c0 ≤ A_u → m ≤ M_u → c0 * u ^ m ≤ Real.exp u) :
    3 ≤ N ∧ 1 < L_N ∧ Real.exp (Real.exp 1) ≤ P'₁ ∧ 16 ≤ P'₁ ∧ 16 ≤ P₁ ∧ 4 ≤ X ∧
      P'₁ ≤ P₁ ^ (1 / 10 : ℝ) ∧ P'₂ ≤ P₁ ^ (1 / 10 : ℝ) ∧
      P'₂ ^ 2 ≤ P₁ ^ (1 / 5 : ℝ) ∧ P'₂ ^ 4 ≤ P₁ ∧
      Real.exp u ≤ P'₁ ^ (1 / 10 : ℝ) ∧ Real.exp u ≤ P'₁ ∧
      Real.exp u ≤ P₁ ^ (1 / 100 : ℝ) ∧ Real.exp u ≤ P₁ ^ (1 / 4 : ℝ) ∧
      P₁ ≤ Real.exp (L_N ^ (1 / 4 : ℝ)) ∧ P'₂ ^ 2 ≤ Real.exp (L_N ^ (1 / 4 : ℝ)) ∧
      Real.exp u ≤ L_N ^ (3 / 4 : ℝ) ∧
      (∀ {c : ℝ}, 0 ≤ c → c * L_N ^ (1 / 4 : ℝ) / L_N ≤ c * (Real.exp u)⁻¹) ∧
      (∀ m : ℕ, δ ^ (-(m : ℝ)) ≤ u ^ (10 * m)) ∧
      (1 / 2 : ℝ) * P₁ ^ (1 / 2 : ℝ) ≤ (⌊P₁ ^ (1 / 2 : ℝ)⌋₊ : ℝ) ∧
      1 ≤ ⌊P₁ ^ (1 / 2 : ℝ)⌋₊ ∧
      (⌊P₁ ^ (1 / 2 : ℝ)⌋₊ : ℝ) ≤ Real.exp (L_N ^ (1 / 4 : ℝ)) := by
  have hLL_pos : 0 < LL_N := lt_of_lt_of_le (one_div_pos.mpr hδ0) hLLN
  have hu10 : u ^ 10 = LL_N := by
    rw [hu_eq, ← Real.rpow_natCast, ← Real.rpow_mul hLL_pos.le]; norm_num
  have hLL_ge2 : 2 ≤ LL_N := by
    have hpow : (2 : ℝ) ≤ u ^ 10 := (by norm_num : (2 : ℝ) ≤ 100).trans
      (hu_ge100.trans (le_self_pow₀ (by linarith) (by omega)))
    linarith only [hpow, hu10]
  obtain ⟨hN3, hlogN_gt1⟩ := real_log_log_nat_ge_two (by rwa [← hLN_eq, ← hLLN_eq])
  have hL_N_pos : 0 < L_N := by rw [hLN_eq]; exact lt_trans zero_lt_one hlogN_gt1
  have hLL_exp : Real.exp LL_N = L_N := hLLN_eq ▸ Real.exp_log hL_N_pos
  have hP'₁_ee : Real.exp (Real.exp 1) ≤ P'₁ :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by linarith only [hu_ge100]))).trans hP'₁
  have hP'₁_16 : 16 ≤ P'₁ := by
    have h3 : (20 : ℝ) ≤ Real.exp 3 := by
      rw [show Real.exp 3 = Real.exp 1 ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
      nlinarith only [pow_le_pow_left₀ (by norm_num)
        (by linarith only [Real.exp_one_gt_d9] : (2.718 : ℝ) ≤ Real.exp 1) 3]
    have h20 := h3.trans (Real.exp_le_exp.mpr (by linarith only [hu_ge100]))
    exact (by linarith only [h20, Real.add_one_le_exp (Real.exp u)] :
      (16 : ℝ) ≤ Real.exp (Real.exp u)).trans hP'₁
  have hP'₂_16 : 16 < P'₂ := hP'₁_16.trans_lt h12
  have hP₁_16 : 16 ≤ P₁ :=
    (hP'₂_16.le.trans (le_self_pow₀ (by linarith only [hP'₂_16]) (by omega))).trans hP1_p2
  have hP₁_pos : 0 < P₁ := by linarith only [hP₁_16]
  have hP'₂_le_P₁_10 : P'₂ ≤ P₁ ^ (1 / 10 : ℝ) := by
    have h2 := Real.rpow_le_rpow (by positivity) hP1_p2 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rwa [← Real.rpow_natCast P'₂ 10, ← Real.rpow_mul (by linarith only [hP'₂_16]),
      show ((10 : ℕ) : ℝ) * (1 / 10 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
  have hP'₁_le_P₁_10 : P'₁ ≤ P₁ ^ (1 / 10 : ℝ) := h12.le.trans hP'₂_le_P₁_10
  have hP'₂_sq_le : P'₂ ^ 2 ≤ P₁ ^ (1 / 5 : ℝ) :=
    (pow_le_pow_left₀ (by linarith only [hP'₂_16]) hP'₂_le_P₁_10 2).trans_eq
      (by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hP₁_pos.le]; norm_num)
  have hP'₂_p4_le : P'₂ ^ 4 ≤ P₁ :=
    (pow_le_pow_right₀ (by linarith only [hP'₂_16]) (by omega : 4 ≤ 10)).trans hP1_p2
  have hexpu_P'₁ : Real.exp u ≤ P'₁ ^ (1 / 10 : ℝ) := by
    have h10u := hu_exp 10 1 (by norm_num) hAu10 hMu1
    rw [pow_one] at h10u
    have hpow_eq :
        Real.exp ((1 / 10 : ℝ) * Real.exp u) = (Real.exp (Real.exp u)) ^ (1 / 10 : ℝ) := by
      symm; rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
    calc Real.exp u ≤ Real.exp ((1 / 10 : ℝ) * Real.exp u) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.exp u)) ^ (1 / 10 : ℝ) := hpow_eq
      _ ≤ P'₁ ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le hP'₁ (by norm_num)
  have hexpu_le_P'₁ : Real.exp u ≤ P'₁ :=
    (Real.exp_le_exp.mpr (by linarith only [Real.add_one_le_exp u] : u ≤ Real.exp u)).trans hP'₁
  have hexpu_P₁_100 : Real.exp u ≤ P₁ ^ (1 / 100 : ℝ) :=
    calc Real.exp u ≤ P'₁ ^ (1 / 10 : ℝ) := hexpu_P'₁
      _ ≤ (P₁ ^ (1 / 10 : ℝ)) ^ (1 / 10 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hP'₁_le_P₁_10 (by norm_num)
      _ = P₁ ^ (1 / 100 : ℝ) := by rw [← Real.rpow_mul hP₁_pos.le]; norm_num
  have hexpu_P₁_14 : Real.exp u ≤ P₁ ^ (1 / 4 : ℝ) :=
    hexpu_P₁_100.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hP₁_16]) (by norm_num))
  have hP₁_exp : P₁ ≤ Real.exp (L_N ^ (1 / 4 : ℝ)) := hXlo.trans (hXhi.trans hP2.le)
  have hP'₂_sq_exp : P'₂ ^ 2 ≤ Real.exp (L_N ^ (1 / 4 : ℝ)) :=
    ((pow_le_pow_right₀ (by linarith only [hP'₂_16]) (by omega : 2 ≤ 10)).trans hP1_p2).trans
      hP₁_exp
  have hLN_34_ge_expu : Real.exp u ≤ L_N ^ (3 / 4 : ℝ) := by
    have h9 : (2 : ℝ) ≤ u ^ 9 := (by linarith only [hu_ge100] : (2 : ℝ) ≤ u).trans
      (le_self_pow₀ (by linarith only [hu_ge100]) (by omega))
    have hmul : u * 2 ≤ u * u ^ 9 := mul_le_mul_of_nonneg_left h9 (by linarith only [hu_ge100])
    have hu_le : u ≤ (3 / 4 : ℝ) * u ^ 10 := by
      have : u ^ 10 = u * u ^ 9 := by ring
      linarith only [hu_ge100, hmul, this]
    have hpow_eq : Real.exp ((3 / 4 : ℝ) * u ^ 10) = (Real.exp LL_N) ^ (3 / 4 : ℝ) := by
      rw [hu10]; symm; rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
    exact (Real.exp_le_exp.mpr hu_le).trans (hpow_eq ▸ by rw [hLL_exp])
  have hLN_div_expu : ∀ {c : ℝ}, 0 ≤ c → c * L_N ^ (1 / 4 : ℝ) / L_N ≤ c * (Real.exp u)⁻¹ :=
    fun {c} hc ↦ by
      have hdiv_eq : c * L_N ^ (1 / 4 : ℝ) / L_N = c * (L_N ^ (3 / 4 : ℝ))⁻¹ := by
        rw [show c * L_N ^ (1 / 4 : ℝ) / L_N = c * (L_N ^ (1 / 4 : ℝ) / L_N) by ring]
        conv_lhs => rhs; rhs; rw [← Real.rpow_one L_N]
        rw [← Real.rpow_sub hL_N_pos, show (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) by norm_num,
          Real.rpow_neg hL_N_pos.le]
      rw [hdiv_eq]; gcongr
  have hδ_pow_u : ∀ m : ℕ, δ ^ (-(m : ℝ)) ≤ u ^ (10 * m) := fun m ↦ by
    have heq : δ ^ (-(m : ℝ)) = (1 / δ) ^ m := by
      rw [← Real.rpow_natCast (1 / δ) m, one_div, Real.inv_rpow hδ0.le, Real.rpow_neg hδ0.le]
    calc δ ^ (-(m : ℝ)) = (1 / δ) ^ m := heq
      _ ≤ (u ^ 10) ^ m := pow_le_pow_left₀ (by positivity) (hu10 ▸ hLLN) m
      _ = u ^ (10 * m) := by rw [← pow_mul]
  have h4_le_P12 : (4 : ℝ) ≤ P₁ ^ (1 / 2 : ℝ) := by
    have hsq : (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    exact hsq ▸ Real.rpow_le_rpow (by norm_num) hP₁_16 (by norm_num)
  have hT_half : (1 / 2 : ℝ) * P₁ ^ (1 / 2 : ℝ) ≤ (⌊P₁ ^ (1 / 2 : ℝ)⌋₊ : ℝ) := by
    linarith only [h4_le_P12, sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one (P₁ ^ (1 / 2 : ℝ)))]
  have hT_exp : (⌊P₁ ^ (1 / 2 : ℝ)⌋₊ : ℝ) ≤ Real.exp (L_N ^ (1 / 4 : ℝ)) :=
    ((Nat.floor_le (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hP₁_16])
        (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one P₁))).trans hP₁_exp
  exact ⟨hN3, hLN_eq ▸ hlogN_gt1, hP'₁_ee, hP'₁_16, hP₁_16, by linarith only [hP₁_16, hXlo],
    hP'₁_le_P₁_10, hP'₂_le_P₁_10, hP'₂_sq_le, hP'₂_p4_le, hexpu_P'₁, hexpu_le_P'₁, hexpu_P₁_100,
    hexpu_P₁_14, hP₁_exp, hP'₂_sq_exp, hLN_34_ge_expu, hLN_div_expu, hδ_pow_u, hT_half,
    Nat.le_floor (by linarith only [h4_le_P12]), hT_exp⟩

private lemma caseB_dioph_M_lt {L₂ A_u : ℝ} {M_u k : ℕ} {P'₁ P'₂ P₁ P₂ X u LL_N L_N : ℝ}
    (hk : 1 ≤ k) (hk_LL : (k : ℝ) ≤ LL_N) (hlogN_gt1 : 1 < L_N)
    (hLL_exp : Real.exp LL_N = L_N) (hu10 : u ^ 10 = LL_N) (hu100 : 100 ≤ u)
    (hP'₁ : Real.exp (Real.exp u) ≤ P'₁) (hP'₁_16 : 16 ≤ P'₁)
    (h21 : P'₂ < P₁) (hXlo : P₁ ≤ X) (hXhi : X ≤ P₂) (hP2 : P₂ < Real.exp (L_N ^ (1 / 4 : ℝ)))
    (hL₂ : 0 ≤ L₂) (hA : 2 * L₂ + 1 ≤ A_u) (hM : 20 ≤ M_u)
    (hu_exp : ∀ (c0 : ℝ) (m : ℕ), 0 ≤ c0 → c0 ≤ A_u → m ≤ M_u → c0 * u ^ m ≤ Real.exp u)
    (M : Fin k → ℕ) (hM_bd : ∀ r, P'₁ ≤ (M r : ℝ) ∧ (M r : ℝ) < P'₂) (i : Fin k) :
    ((k : ℝ) ^ k * ∏ r, Real.log (M r : ℝ)) ^ L₂ < (M i : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_pow : (k : ℝ) ^ k ≤ Real.exp ((k : ℝ) * LL_N) :=
    (pow_le_pow_left₀ hk_pos.le
      (hk_LL.trans (by linarith [Real.add_one_le_exp LL_N] : LL_N ≤ Real.exp LL_N)) k).trans_eq
      (by rw [← Real.exp_nat_mul])
  have hlogM : ∀ r, 0 ≤ Real.log (M r : ℝ) ∧ Real.log (M r : ℝ) ≤ Real.exp LL_N := fun r ↦ by
    have hMr1 : (1 : ℝ) ≤ (M r : ℝ) :=
      (by linarith only [hP'₁_16] : (1 : ℝ) ≤ P'₁).trans (hM_bd r).1
    have hMr_exp : (M r : ℝ) ≤ Real.exp L_N :=
      (hM_bd r).2.le.trans ((h21.le.trans (hXlo.trans (hXhi.trans hP2.le))).trans
        (Real.exp_le_exp.mpr ((Real.rpow_le_rpow_of_exponent_le hlogN_gt1.le
          (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one L_N))))
    exact ⟨Real.log_nonneg hMr1, ((Real.log_le_log (by linarith only [hMr1]) hMr_exp).trans_eq
      (Real.log_exp L_N)).trans_eq hLL_exp.symm⟩
  have hprod_log : ∏ r : Fin k, Real.log (M r : ℝ) ≤ Real.exp ((k : ℝ) * LL_N) :=
    (Finset.prod_le_prod₀ (fun r _ ↦ (hlogM r).1) (fun r _ ↦ (hlogM r).2)).trans_eq
      (by rw [Finset.prod_const, Finset.card_fin, ← Real.exp_nat_mul])
  have hkLL : (k : ℝ) * LL_N ≤ u ^ 20 := by
    have hk_u : (k : ℝ) ≤ u ^ 10 := hu10 ▸ hk_LL
    rw [← hu10]; nlinarith only [hk_u, show 0 < u ^ 10 by positivity, hu100]
  have hbase_le : (k : ℝ) ^ k * ∏ r : Fin k, Real.log (M r : ℝ) ≤ Real.exp (2 * u ^ 20) :=
    (mul_le_mul hk_pow hprod_log (Finset.prod_nonneg fun r _ ↦ (hlogM r).1)
      (Real.exp_pos _).le).trans
      (by rw [← Real.exp_add, show (k : ℝ) * LL_N + (k : ℝ) * LL_N = 2 * ((k : ℝ) * LL_N) by ring]
          exact Real.exp_le_exp.mpr (by linarith only [hkLL]))
  have hbase_pos : 0 < (k : ℝ) ^ k * ∏ r : Fin k, Real.log (M r : ℝ) :=
    mul_pos (pow_pos hk_pos k)
      (Finset.prod_pos fun r _ ↦ Real.log_pos (by linarith only [hP'₁_16, (hM_bd r).1]))
  have hexp_lt : 2 * L₂ * u ^ 20 < Real.exp u := by
    have h1 := hu_exp (2 * L₂ + 1) 20 (by positivity) hA hM
    nlinarith only [show 0 < u ^ 20 by positivity, h1]
  calc ((k : ℝ) ^ k * ∏ r : Fin k, Real.log (M r : ℝ)) ^ L₂
      ≤ (Real.exp (2 * u ^ 20)) ^ L₂ := Real.rpow_le_rpow hbase_pos.le hbase_le hL₂
    _ = Real.exp (2 * L₂ * u ^ 20) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring
    _ < Real.exp (Real.exp u) := Real.exp_lt_exp.mpr hexp_lt
    _ ≤ P'₁ := hP'₁
    _ ≤ (M i : ℝ) := (hM_bd i).1

private lemma caseB_step9_Y1_props {δ L₂ A_u L_N u P₁ P'₁ P'₂ Y₁ : ℝ}
    {M_u M_L k T_step H_mid : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hL_N : 0 < L_N) (hP'₁_16 : 16 ≤ P'₁)
    (hP₁_16 : 16 ≤ P₁) (h12 : P'₁ < P'₂) (hP1_p2 : P'₂ ^ 10 ≤ P₁)
    (hP₁_exp : P₁ ≤ Real.exp (L_N ^ (1 / 4 : ℝ))) (hexpu_le_P'₁ : Real.exp u ≤ P'₁)
    (hexpu_P₁_14 : Real.exp u ≤ P₁ ^ (1 / 4 : ℝ)) (hu_ge100 : 100 ≤ u)
    (hAu : 3 ≤ A_u) (hMu : 10 * M_L ≤ M_u) (hML_ge : 850 * L₂ ≤ (M_L : ℝ))
    (hT_ge1 : 1 ≤ T_step) (hT_half : (1 / 2 : ℝ) * P₁ ^ (1 / 2 : ℝ) ≤ (T_step : ℝ))
    (hT_exp : (T_step : ℝ) ≤ Real.exp (L_N ^ (1 / 4 : ℝ)))
    (hHmid_le : (H_mid : ℝ) ≤ P₁ ^ (1 / 4 : ℝ))
    (hrpow_8 : ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) ≤ δ ^ (-(136 * L₂)))
    (hrpow_50_inv : δ ^ (850 * L₂) ≤ ((δ ^ 6 / 2) / (k : ℝ)) ^ (50 * L₂))
    (hδ_pow_u : ∀ m : ℕ, δ ^ (-(m : ℝ)) ≤ u ^ (10 * m))
    (hu_exp : ∀ (c0 : ℝ) (m : ℕ), 0 ≤ c0 → c0 ≤ A_u → m ≤ M_u → c0 * u ^ m ≤ Real.exp u)
    (hLN_div_expu : ∀ {c : ℝ}, 0 ≤ c → c * L_N ^ (1 / 4 : ℝ) / L_N ≤ c * (Real.exp u)⁻¹)
    (hY₁_lo : P'₁ ≤ Y₁) (hY₁_hi : Y₁ ≤ P'₂ ^ 2) :
    ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) ≤ Y₁ ^ 2 ∧
    ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) ≤ (T_step : ℝ) ∧
    Real.log ((T_step : ℝ) * Y₁ ^ 2) / L_N ≤ ((δ ^ 6 / 2) / (k : ℝ)) ^ (50 * L₂) ∧
    (H_mid : ℝ) ≤ ((δ ^ 6 / 2) / (k : ℝ)) ^ (50 * L₂) * ((T_step : ℝ) * Y₁ ^ 2) := by
  have hP₁_pos : 0 < P₁ := by linarith only [hP₁_16]
  have hY₁_16 : 16 ≤ Y₁ := hP'₁_16.trans hY₁_lo
  have hY₁_exp : Y₁ ≤ Real.exp (L_N ^ (1 / 4 : ℝ)) :=
    (hY₁_hi.trans ((pow_le_pow_right₀ (by linarith only [hP'₁_16, h12])
      (by omega : 2 ≤ 10)).trans hP1_p2)).trans hP₁_exp
  have hrpow_8_ML : ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) ≤ u ^ (10 * M_L) :=
    hrpow_8.trans (delta_rpow_neg_le_u hδ0 hδ1.le hδ_pow_u (by linarith only [hML_ge]))
  have hML_exp : 3 * u ^ (10 * M_L) ≤ Real.exp u := hu_exp 3 (10 * M_L) (by norm_num) hAu hMu
  have huML_nn : 0 ≤ u ^ (10 * M_L) := by positivity
  have h1 : ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) ≤ Y₁ ^ 2 :=
    hrpow_8_ML.trans ((by linarith only [hML_exp, huML_nn] : u ^ (10 * M_L) ≤ Real.exp u).trans
      (hexpu_le_P'₁.trans (hY₁_lo.trans (by nlinarith only [hY₁_16]))))
  have h2 : ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) ≤ (T_step : ℝ) := by
    have hP14_12 : P₁ ^ (1 / 4 : ℝ) ≤ P₁ ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hP₁_16]) (by norm_num)
    calc ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) ≤ u ^ (10 * M_L) := hrpow_8_ML
      _ ≤ (1 / 2 : ℝ) * Real.exp u := by linarith only [hML_exp, huML_nn]
      _ ≤ (1 / 2 : ℝ) * P₁ ^ (1 / 4 : ℝ) := by gcongr
      _ ≤ (1 / 2 : ℝ) * P₁ ^ (1 / 2 : ℝ) := by gcongr
      _ ≤ (T_step : ℝ) := hT_half
  have hTY_ge1 : 1 ≤ (T_step : ℝ) * Y₁ ^ 2 :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hT_ge1) (by nlinarith only [hY₁_16])
  have hTY_exp : (T_step : ℝ) * Y₁ ^ 2 ≤ Real.exp (3 * L_N ^ (1 / 4 : ℝ)) := by
    have hexp3 : Real.exp (L_N ^ (1 / 4 : ℝ)) *
        (Real.exp (L_N ^ (1 / 4 : ℝ)) * Real.exp (L_N ^ (1 / 4 : ℝ))) =
        Real.exp (3 * L_N ^ (1 / 4 : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [← hexp3, sq]
    exact mul_le_mul hT_exp (mul_le_mul hY₁_exp hY₁_exp (by positivity) (Real.exp_pos _).le)
      (by positivity) (Real.exp_pos _).le
  have h2exp_rpow : 3 * (Real.exp u)⁻¹ ≤ ((δ ^ 6 / 2) / (k : ℝ)) ^ (50 * L₂) := by
    have h1_δ : δ ^ (-(850 * L₂)) ≤ u ^ (10 * M_L) :=
      delta_rpow_neg_le_u hδ0 hδ1.le hδ_pow_u hML_ge
    have heq : δ ^ (850 * L₂) = (δ ^ (-(850 * L₂)))⁻¹ := by rw [Real.rpow_neg hδ0.le, inv_inv]
    have hne : u ^ (10 * M_L) ≠ 0 := (pow_pos (by linarith only [hu_ge100]) _).ne'
    calc 3 * (Real.exp u)⁻¹ ≤ 3 * (3 * u ^ (10 * M_L))⁻¹ := by gcongr
      _ = (u ^ (10 * M_L))⁻¹ := by field_simp [hne]
      _ ≤ (δ ^ (-(850 * L₂)))⁻¹ := inv_anti₀ (by positivity) h1_δ
      _ = δ ^ (850 * L₂) := heq.symm
      _ ≤ ((δ ^ 6 / 2) / (k : ℝ)) ^ (50 * L₂) := hrpow_50_inv
  have h3 : Real.log ((T_step : ℝ) * Y₁ ^ 2) / L_N ≤ ((δ ^ 6 / 2) / (k : ℝ)) ^ (50 * L₂) :=
    ((div_le_div_of_nonneg_right ((Real.log_le_log (by linarith only [hTY_ge1]) hTY_exp).trans_eq
      (Real.log_exp _)) hL_N.le).trans (hLN_div_expu (by norm_num))).trans h2exp_rpow
  have h4 : (H_mid : ℝ) ≤ ((δ ^ 6 / 2) / (k : ℝ)) ^ (50 * L₂) * ((T_step : ℝ) * Y₁ ^ 2) := by
    have hP12_eq : P₁ ^ (1 / 2 : ℝ) = P₁ ^ (1 / 4 : ℝ) * P₁ ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hP₁_pos]; norm_num
    have hTY_ge : (1 / 2 : ℝ) * Real.exp u * (H_mid : ℝ) ≤ (T_step : ℝ) * Y₁ ^ 2 := by
      have hYsq1 : (1 : ℝ) ≤ Y₁ ^ 2 := by nlinarith only [hY₁_16]
      calc (1 / 2 : ℝ) * Real.exp u * (H_mid : ℝ)
          ≤ (1 / 2 : ℝ) * P₁ ^ (1 / 4 : ℝ) * P₁ ^ (1 / 4 : ℝ) := by gcongr
        _ = (1 / 2 : ℝ) * P₁ ^ (1 / 2 : ℝ) := by rw [mul_assoc, ← hP12_eq]
        _ ≤ (T_step : ℝ) * 1 := by rw [mul_one]; exact hT_half
        _ ≤ (T_step : ℝ) * Y₁ ^ 2 := by gcongr
    have h2e : 2 * (Real.exp u)⁻¹ ≤ ((δ ^ 6 / 2) / (k : ℝ)) ^ (50 * L₂) :=
      (by gcongr; norm_num : 2 * (Real.exp u)⁻¹ ≤ 3 * (Real.exp u)⁻¹).trans h2exp_rpow
    calc (H_mid : ℝ) = (2 * (Real.exp u)⁻¹) * ((1 / 2 : ℝ) * Real.exp u * (H_mid : ℝ)) := by
          field_simp [(Real.exp_pos u).ne']
      _ ≤ ((δ ^ 6 / 2) / (k : ℝ)) ^ (50 * L₂) * ((T_step : ℝ) * Y₁ ^ 2) :=
          mul_le_mul h2e hTY_ge (by positivity) (by positivity)
  exact ⟨h1, h2, h3, h4⟩

private lemma caseB_step11_q_bound {δ C_u1 L₂ A_u L_N u P₁ P'₁ : ℝ}
    {M_u M_E C₂ C_q C_out N lam H Q H_mid M_out q : ℕ}
    (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hC_u1 : 0 < C_u1)
    (hLN_eq : L_N = Real.log (N : ℝ)) (hlogN_gt1 : 1 < L_N)
    (hP'₁ : Real.exp (Real.exp u) ≤ P'₁) (hP'₁_10 : P'₁ ≤ P₁ ^ (1 / 10 : ℝ))
    (hP₁_16 : 16 ≤ P₁) (hP₁_exp : P₁ ≤ Real.exp (L_N ^ (1 / 4 : ℝ)))
    (hexpu_P₁_100 : Real.exp u ≤ P₁ ^ (1 / 100 : ℝ))
    (hLN_34_ge_expu : Real.exp u ≤ L_N ^ (3 / 4 : ℝ))
    (hLN_div_expu : ∀ {c : ℝ}, 0 ≤ c → c * L_N ^ (1 / 4 : ℝ) / L_N ≤ c * (Real.exp u)⁻¹)
    (hu_ge100 : 100 ≤ u) (hAu : 24 * C_u1 ≤ A_u ∧ 100 ≤ A_u)
    (hMu : 10 * M_E ≤ M_u ∧ 20 * C_out ≤ M_u) (hME_ge : 8 + 986 * L₂ ≤ (M_E : ℝ))
    (hlam1 : 1 ≤ lam) (hlamX : (lam : ℝ) ≤ Real.exp (L_N ^ (1 / 4 : ℝ)))
    (hH_le : (H : ℝ) ≤ P₁ ^ (1 / 8 : ℝ)) (hQ_le : (Q : ℝ) ≤ δ ^ (-(C₂ : ℝ)))
    (hQfac_exp : (Q.factorial : ℝ) ≤ Real.exp (L_N ^ (1 / 4 : ℝ)))
    (hHmid_ge_half : (1 / 2 : ℝ) * P₁ ^ (1 / 4 : ℝ) ≤ (H_mid : ℝ))
    (hHmid_ge1 : 1 ≤ H_mid) (hHmid_le : (H_mid : ℝ) ≤ P₁ ^ (1 / 4 : ℝ))
    (hCout_eq : C_out = max C₂ C_q + 1) (hMout_eq : M_out = ⌊δ ^ (-(C_out : ℝ))⌋₊)
    (hδ_pow_u : ∀ m : ℕ, δ ^ (-(m : ℝ)) ≤ u ^ (10 * m))
    (hu_exp : ∀ (c0 : ℝ) (m : ℕ), 0 ≤ c0 → c0 ≤ A_u → m ≤ M_u → c0 * u ^ m ≤ Real.exp u)
    (hq1 : 1 ≤ q) (hq_Cq : (q : ℝ) ≤ δ ^ (-(C_q : ℝ)))
    (hq_exp : (q : ℝ) ≤ Real.exp (L_N ^ (1 / 4 : ℝ))) :
    Q + q ≤ M_out ∧
    (H : ℝ) * ((lam * M_out.factorial : ℕ) : ℝ) <
      (H_mid : ℝ) * ((lam * (Q.factorial * q) : ℕ) : ℝ) ∧
    ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ) < (N : ℝ) / 2 ∧
    Real.sqrt (C_u1 * (Real.log ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ) / L_N +
        ((H * (lam * M_out.factorial) : ℕ) : ℝ) /
          ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ))) ≤
      (1 / 2 : ℝ) * δ ^ (4 + 493 * L₂) := by
  have hL_N_pos : 0 < L_N := by linarith only [hlogN_gt1]
  have hP₁_pos : 0 < P₁ := by linarith only [hP₁_16]
  have hδ1 : δ ≤ 1 := by linarith only [hδ4]
  have hQ_max : (Q : ℝ) ≤ δ ^ (-(max C₂ C_q : ℝ)) :=
    hQ_le.trans (Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1
      (by have : C₂ ≤ max C₂ C_q := le_max_left _ _
          exact_mod_cast (by omega : -(max C₂ C_q : ℤ) ≤ -(C₂ : ℤ))))
  have hq_max : (q : ℝ) ≤ δ ^ (-(max C₂ C_q : ℝ)) :=
    hq_Cq.trans (Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1
      (by have : C_q ≤ max C₂ C_q := le_max_right _ _
          exact_mod_cast (by omega : -(max C₂ C_q : ℤ) ≤ -(C_q : ℤ))))
  have h2_le_inv : (2 : ℝ) ≤ δ ^ (-1 : ℝ) := by
    rw [Real.rpow_neg hδ0.le, Real.rpow_one]
    exact (by norm_num : (2 : ℝ) ≤ (1 / 4 : ℝ)⁻¹).trans (inv_anti₀ hδ0 hδ4)
  have hQq_le_Mout : Q + q ≤ M_out := hMout_eq ▸ Nat.le_floor (by
    calc ((Q + q : ℕ) : ℝ) = (Q : ℝ) + (q : ℝ) := by push_cast; ring
      _ ≤ 2 * δ ^ (-(max C₂ C_q : ℝ)) := by linarith only [hQ_max, hq_max]
      _ ≤ δ ^ (-1 : ℝ) * δ ^ (-(max C₂ C_q : ℝ)) := by gcongr
      _ = δ ^ (-(C_out : ℝ)) := by
          rw [← Real.rpow_add hδ0]; congr 1; rw [hCout_eq]; push_cast; ring)
  have hV_le_P1 : (M_out.factorial : ℝ) ≤ P₁ ^ (1 / 1000 : ℝ) := by
    have hMout_sq : (M_out : ℝ) ^ 2 ≤ u ^ (20 * C_out) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (((hMout_eq ▸ Nat.floor_le (by positivity))).trans (hδ_pow_u C_out)) 2).trans_eq
        (by rw [← pow_mul]; ring_nf)
    have h100u := hu_exp 100 (20 * C_out) (by norm_num) hAu.2 hMu.2
    have hpow_eq :
        Real.exp ((1 / 100 : ℝ) * Real.exp u) = (Real.exp (Real.exp u)) ^ (1 / 100 : ℝ) := by
      symm; rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
    calc (M_out.factorial : ℝ) ≤ Real.exp ((M_out : ℝ) ^ 2) := factorial_le_exp_sq M_out
      _ ≤ Real.exp ((1 / 100 : ℝ) * Real.exp u) :=
          Real.exp_le_exp.mpr (by linarith only [hMout_sq, h100u])
      _ = (Real.exp (Real.exp u)) ^ (1 / 100 : ℝ) := hpow_eq
      _ ≤ P'₁ ^ (1 / 100 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le hP'₁ (by norm_num)
      _ ≤ (P₁ ^ (1 / 10 : ℝ)) ^ (1 / 100 : ℝ) :=
          Real.rpow_le_rpow ((Real.exp_pos _).le.trans hP'₁) hP'₁_10 (by norm_num)
      _ = P₁ ^ (1 / 1000 : ℝ) := by rw [← Real.rpow_mul hP₁_pos.le]; norm_num
  have hexpu_124 : Real.exp u ≤ P₁ ^ (124 / 1000 : ℝ) :=
    hexpu_P₁_100.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hP₁_16]) (by norm_num))
  have hHV_div : ((H * (lam * M_out.factorial) : ℕ) : ℝ) /
      ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ) ≤ 2 * (Real.exp u)⁻¹ := by
    have hlam_pos : (0 : ℝ) < lam := Nat.cast_pos.mpr hlam1
    have hden_ge : (1 / 2 : ℝ) * P₁ ^ (1 / 4 : ℝ) * (lam : ℝ) ≤
        ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ) := by
      push_cast
      calc (1 / 2 : ℝ) * P₁ ^ (1 / 4 : ℝ) * (lam : ℝ)
          = ((1 / 2 : ℝ) * P₁ ^ (1 / 4 : ℝ)) * ((lam : ℝ) * (1 * 1)) := by ring
        _ ≤ (H_mid : ℝ) * ((lam : ℝ) * ((Q.factorial : ℝ) * (q : ℝ))) := by
            gcongr
            · exact_mod_cast Nat.factorial_pos Q
            · exact_mod_cast hq1
    have hnum_le : ((H * (lam * M_out.factorial) : ℕ) : ℝ) ≤ P₁ ^ (126 / 1000 : ℝ) * (lam : ℝ) := by
      have hadd : P₁ ^ (1 / 8 : ℝ) * P₁ ^ (1 / 1000 : ℝ) = P₁ ^ (126 / 1000 : ℝ) := by
        rw [← Real.rpow_add hP₁_pos]; norm_num
      push_cast
      calc (H : ℝ) * ((lam : ℝ) * (M_out.factorial : ℝ)) =
            (H : ℝ) * (M_out.factorial : ℝ) * (lam : ℝ) := by ring
        _ ≤ P₁ ^ (1 / 8 : ℝ) * P₁ ^ (1 / 1000 : ℝ) * (lam : ℝ) := by gcongr
        _ = P₁ ^ (126 / 1000 : ℝ) * (lam : ℝ) := by rw [hadd]
    have hsub : P₁ ^ (126 / 1000 : ℝ) / ((1 / 2 : ℝ) * P₁ ^ (1 / 4 : ℝ)) =
        2 * P₁ ^ (-(124 / 1000 : ℝ)) := by
      rw [show P₁ ^ (126 / 1000 : ℝ) / ((1 / 2 : ℝ) * P₁ ^ (1 / 4 : ℝ)) =
          2 * (P₁ ^ (126 / 1000 : ℝ) / P₁ ^ (1 / 4 : ℝ)) by ring, ← Real.rpow_sub hP₁_pos]
      norm_num
    calc ((H * (lam * M_out.factorial) : ℕ) : ℝ) /
          ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ)
        ≤ (P₁ ^ (126 / 1000 : ℝ) * (lam : ℝ)) / ((1 / 2 : ℝ) * P₁ ^ (1 / 4 : ℝ) * (lam : ℝ)) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = 2 * P₁ ^ (-(124 / 1000 : ℝ)) := by rw [← hsub]; field_simp [hlam_pos.ne']
      _ ≤ 2 * (Real.exp u)⁻¹ := by rw [Real.rpow_neg hP₁_pos.le]; gcongr
  have hHV_lt : (H : ℝ) * ((lam * M_out.factorial : ℕ) : ℝ) <
      (H_mid : ℝ) * ((lam * (Q.factorial * q) : ℕ) : ℝ) := by
    have hexpu_gt2 : 2 < Real.exp u := by linarith only [hu_ge100, Real.add_one_le_exp u]
    have hden_pos : (0 : ℝ) < ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ) := by
      exact_mod_cast
        Nat.mul_pos hHmid_ge1 (Nat.mul_pos hlam1 (Nat.mul_pos (Nat.factorial_pos Q) hq1))
    have hlt1 : ((H * (lam * M_out.factorial) : ℕ) : ℝ) /
        ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ) < 1 :=
      hHV_div.trans_lt (by calc 2 * (Real.exp u)⁻¹ < 2 * 2⁻¹ := by gcongr
        _ = 1 := by norm_num)
    have hlt2 := (div_lt_one hden_pos).mp hlt1
    push_cast at hlt2 ⊢; exact hlt2
  have hHmid_exp : (H_mid : ℝ) ≤ Real.exp (L_N ^ (1 / 4 : ℝ)) :=
    (hHmid_le.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hP₁_16])
      (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one P₁))).trans hP₁_exp
  have hprod_ge1 : (1 : ℝ) ≤ ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hHmid_ge1 (Nat.mul_pos hlam1 (Nat.mul_pos (Nat.factorial_pos Q) hq1))
  have hprod_le_exp :
      ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ) ≤ Real.exp (4 * L_N ^ (1 / 4 : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, ← mul_assoc, ← mul_assoc]
    exact exp_four_rpow_prod_le hHmid_exp hlamX hQfac_exp hq_exp (by positivity) (by positivity)
      (by positivity) (by positivity)
  have hN_half : ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ) < (N : ℝ) / 2 := by
    have hLN4_ge2 : 2 ≤ L_N ^ (1 / 4 : ℝ) := by
      have h16_LN : (16 : ℝ) ≤ L_N :=
        (by linarith only [hu_ge100, Real.add_one_le_exp u] : (16 : ℝ) ≤ Real.exp u).trans
          (hLN_34_ge_expu.trans ((Real.rpow_le_rpow_of_exponent_le hlogN_gt1.le
            (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one L_N)))
      exact (by rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] :
        (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ)) ▸ Real.rpow_le_rpow (by norm_num) h16_LN (by norm_num)
    have h34 : 8 ≤ L_N ^ (3 / 4 : ℝ) :=
      (by norm_num : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ)) ▸ (Real.rpow_le_rpow (by norm_num) hLN4_ge2
        (by norm_num)).trans_eq (by rw [← Real.rpow_mul hL_N_pos.le]; norm_num)
    have hmul : 8 * L_N ^ (1 / 4 : ℝ) ≤ L_N :=
      (mul_le_mul_of_nonneg_right h34 (by positivity)).trans_eq
        (by rw [← Real.rpow_add hL_N_pos]; norm_num)
    have h2_exp : Real.exp (4 * L_N ^ (1 / 4 : ℝ) + 1) ≤ (N : ℝ) := by
      calc Real.exp (4 * L_N ^ (1 / 4 : ℝ) + 1) ≤ Real.exp L_N :=
            Real.exp_le_exp.mpr (by linarith only [hLN4_ge2, hmul])
        _ = (N : ℝ) := by
            refine hLN_eq ▸ Real.exp_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun hN0 ↦ ?_))
            rw [hN0, Nat.cast_zero, Real.log_zero] at hLN_eq; linarith only [hLN_eq, hlogN_gt1]
    have h2_lt : (2 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    rw [Real.exp_add] at h2_exp
    nlinarith only [hprod_le_exp, h2_exp, h2_lt, Real.exp_pos (4 * L_N ^ (1 / 4 : ℝ))]
  have hsqrt_bd : Real.sqrt (C_u1 * (Real.log ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ) / L_N +
      ((H * (lam * M_out.factorial) : ℕ) : ℝ) /
        ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ))) ≤ (1 / 2 : ℝ) * δ ^ (4 + 493 * L₂) := by
    have hlog_div : Real.log ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ) / L_N ≤
        4 * (Real.exp u)⁻¹ :=
      (div_le_div_of_nonneg_right ((Real.log_le_log (by linarith only [hprod_ge1])
        hprod_le_exp).trans_eq (Real.log_exp _)) hL_N_pos.le).trans (hLN_div_expu (by norm_num))
    have h24_le : 24 * C_u1 * δ ^ (-(8 + 986 * L₂)) ≤ Real.exp u :=
      (mul_le_mul_of_nonneg_left
        ((delta_rpow_neg_le_u hδ0 hδ1 hδ_pow_u hME_ge)) (by positivity)).trans
        (hu_exp (24 * C_u1) (10 * M_E) (by positivity) hAu.1 hMu.1)
    have hsq_bd : C_u1 * (Real.log ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ) / L_N +
          ((H * (lam * M_out.factorial) : ℕ) : ℝ) /
            ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ)) ≤
        ((1 / 2 : ℝ) * δ ^ (4 + 493 * L₂)) ^ 2 := by
      have hpow_sq : ((1 / 2 : ℝ) * δ ^ (4 + 493 * L₂)) ^ 2 = (1 / 4 : ℝ) * δ ^ (8 + 986 * L₂) := by
        rw [mul_pow, ← Real.rpow_natCast (δ ^ (4 + 493 * L₂)) 2, ← Real.rpow_mul hδ0.le]
        norm_num; congr 2; ring
      rw [hpow_sq]
      calc C_u1 * (Real.log ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ) / L_N +
              ((H * (lam * M_out.factorial) : ℕ) : ℝ) /
                ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ))
          ≤ C_u1 * (4 * (Real.exp u)⁻¹ + 2 * (Real.exp u)⁻¹) := by gcongr
        _ = 6 * C_u1 * (Real.exp u)⁻¹ := by ring
        _ ≤ 6 * C_u1 * (24 * C_u1 * δ ^ (-(8 + 986 * L₂)))⁻¹ := by gcongr
        _ = (1 / 4 : ℝ) * (δ ^ (-(8 + 986 * L₂)))⁻¹ := by field_simp [hC_u1.ne']; ring
        _ = (1 / 4 : ℝ) * δ ^ (8 + 986 * L₂) := by rw [Real.rpow_neg hδ0.le, inv_inv]
    exact (Real.sqrt_le_sqrt hsq_bd).trans_eq (Real.sqrt_sq (by positivity))
  exact ⟨hQq_le_Mout, hHV_lt, hN_half, hsqrt_bd⟩

private lemma caseB_thresholds_steps1to6
    {C_per B_per C_sup c_b C_sh C_frob C_res C_u1 L₂ A_u δ L_N u P₁ P₂ P'₁ P'₂ X : ℝ}
    {C₂ M_u N lam Q T_step X' : ℕ}
    (hC_per : 0 < C_per) (hC_sup : 0 < C_sup) (hc_b : 0 < c_b)
    (hC_sh : 0 < C_sh) (hC_frob : 0 < C_frob) (hC_res : 0 < C_res) (hC_u1 : 0 < C_u1)
    (hL₂ : 1 ≤ L₂) (hLN_eq : L_N = Real.log (N : ℝ)) (hlogN_gt1 : 1 < L_N)
    (hLN1 : 1 ≤ L_N ^ (1 / 4 : ℝ)) (hδ0 : 0 < δ) (hδ_1000 : δ ≤ 1 / 1000)
    (hP'₁_ee : Real.exp (Real.exp 1) ≤ P'₁) (h12 : P'₁ < P'₂)
    (hP₁_16 : 16 ≤ P₁) (hXlo : P₁ ≤ X) (hXhi : X ≤ P₂)
    (hP2 : P₂ < Real.exp (L_N ^ (1 / 4 : ℝ))) (hP'₂_sq : P'₂ ^ 2 ≤ P₁ ^ (1 / 5 : ℝ))
    (hP'₂_sq_exp : P'₂ ^ 2 ≤ Real.exp (L_N ^ (1 / 4 : ℝ)))
    (hexpu_P₁_14 : Real.exp u ≤ P₁ ^ (1 / 4 : ℝ)) (_hP₁_exp : P₁ ≤ Real.exp (L_N ^ (1 / 4 : ℝ)))
    (hLN_div_expu : ∀ {c : ℝ}, 0 ≤ c → c * L_N ^ (1 / 4 : ℝ) / L_N ≤ c * (Real.exp u)⁻¹)
    (hδ_pow_u : ∀ m : ℕ, δ ^ (-(m : ℝ)) ≤ u ^ (10 * m))
    (hu_exp : ∀ (c0 : ℝ) (m : ℕ), 0 ≤ c0 → c0 ≤ A_u → m ≤ M_u → c0 * u ^ m ≤ Real.exp u)
    (hMu_20 : 20 * C₂ + 20 ≤ M_u) (hMu_50 : 50 ≤ M_u)
    (hAu_bnd : ∀ {x y : ℝ}, 0 ≤ x → x ≤ C_sup + C_per + C_sh + C_frob + C_res + C_u1 + L₂ + 1 →
      0 ≤ y → y ≤ c_b⁻¹ + 1 → 100 * x * y ≤ A_u)
    (hlam1 : 1 ≤ lam) (hlamX : (lam : ℝ) ≤ Real.exp (L_N ^ (1 / 4 : ℝ)))
    (hQ_sq_le_u : (Q : ℝ) ^ 2 ≤ u ^ (20 * C₂))
    (hQfac_P₁ : (Q.factorial : ℝ) ≤ P₁ ^ (1 / 100 : ℝ))
    (hQ_exp : (Q.factorial : ℝ) ≤ Real.exp (L_N ^ (1 / 4 : ℝ)))
    (hT_ge1 : 1 ≤ T_step) (hT_le : (T_step : ℝ) ≤ P₁ ^ (1 / 2 : ℝ))
    (hT_exp : (T_step : ℝ) ≤ Real.exp (L_N ^ (1 / 4 : ℝ)))
    (hX'1 : 1 ≤ X') (hX'_ge : (1 / 2 : ℝ) * P₁ ^ (98 / 100 : ℝ) ≤ (X' : ℝ))
    (hX'_le : (X' : ℝ) ≤ δ ^ 5 * X / (Q.factorial : ℝ))
    (hper_le : C_per * (Real.log (Q : ℝ)) ^ B_per ≤ δ ^ (-(1 / 100 : ℝ))) :
    (C_sup * (Q : ℝ) ^ 2) *
        (2 * ((Q.factorial : ℝ) * P'₂ ^ 2 * (T_step : ℝ)) / ((dyadicInterval X).card : ℝ)) ≤
      (c_b / 4) * δ ^ 2 ∧
    δ ^ (-(1 / 100 : ℝ)) *
        (C_sh * (1 + Real.log (((Q.factorial * lam : ℕ) : ℝ) * P'₂ ^ 2 * (T_step : ℝ))) /
          Real.log (N : ℝ)) ≤ (c_b / 4) * δ ^ 2 ∧
    4 * δ ^ 5 * (C_per * (Real.log (Q : ℝ)) ^ B_per) ≤ (1 / 4 : ℝ) * δ ^ (403 / 100 : ℝ) ∧
    δ ^ (-(1 / 100 : ℝ)) * (C_frob * ((1 + Real.log (P'₂ ^ 2) +
        Real.log (((lam * Q.factorial : ℕ) : ℝ) * P'₂ ^ 2 * (X' : ℝ))) /
          Real.log (N : ℝ) + P'₂ ^ 2 / (X' : ℝ))) ≤ (1 / 8 : ℝ) * δ ^ (403 / 100 : ℝ) ∧
    δ ^ (-(1 / 100 : ℝ)) * (C_sh * (1 + Real.log ((lam : ℝ) * (2 * X) * P'₂ ^ 2)) /
        Real.log (N : ℝ)) ≤ (1 / 8 : ℝ) * δ ^ (403 / 100 : ℝ) ∧
    4 * δ ^ (5 : ℕ) ≤ (1 / 2 : ℝ) * δ ^ (404 / 100 : ℝ) := by
  have hδ1 : δ ≤ 1 := hδ_1000.trans (by norm_num)
  have hL_N_pos : 0 < L_N := by linarith only [hlogN_gt1]
  have hP₁_pos : 0 < P₁ := by linarith only [hP₁_16]
  have hX_ge4 : 4 ≤ X := by linarith only [hP₁_16, hXlo]
  have hX_pos : 0 < X := by linarith only [hX_ge4]
  have hP2_ge1 : (1 : ℝ) ≤ P'₂ := (Real.one_le_exp (Real.exp_pos 1).le).trans (hP'₁_ee.trans h12.le)
  have hP'₂_sq_ge1 : (1 : ℝ) ≤ P'₂ ^ 2 := one_le_pow₀ hP2_ge1
  have hQ1 : (1 : ℝ) ≤ Q.factorial := by exact_mod_cast Nat.factorial_pos Q
  have hl1 : (1 : ℝ) ≤ lam := by exact_mod_cast hlam1
  have hT1 : (1 : ℝ) ≤ T_step := by exact_mod_cast hT_ge1
  have hX1 : (1 : ℝ) ≤ X' := by exact_mod_cast hX'1
  have h5_bd : (C_sup * (Q : ℝ) ^ 2) *
      (2 * ((Q.factorial : ℝ) * P'₂ ^ 2 * (T_step : ℝ)) / ((dyadicInterval X).card : ℝ)) ≤
      (c_b / 4) * δ ^ 2 := by
    have hcard_ge : P₁ / 2 ≤ ((dyadicInterval X).card : ℝ) :=
      (by linarith only [hXlo] : P₁ / 2 ≤ X / 2).trans (card_dyadicInterval_ge_half hX_ge4)
    have hprod_le : (Q.factorial : ℝ) * P'₂ ^ 2 * (T_step : ℝ) ≤ P₁ ^ (71 / 100 : ℝ) :=
      (mul_le_mul (mul_le_mul hQfac_P₁ hP'₂_sq (by positivity) (by positivity))
        hT_le (by positivity) (by positivity)).trans_eq
        (by rw [← Real.rpow_add hP₁_pos, ← Real.rpow_add hP₁_pos]; norm_num)
    have hfrac_le : 2 * ((Q.factorial : ℝ) * P'₂ ^ 2 * (T_step : ℝ)) /
        ((dyadicInterval X).card : ℝ) ≤ 4 * P₁ ^ (-(1 / 4 : ℝ)) := by
      have h1 := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hprod_le zero_le_two)
        (by linarith only [hP₁_16] : 0 < P₁ / 2) hcard_ge
      have h2 : 2 * P₁ ^ (71 / 100 : ℝ) / (P₁ / 2) = 4 * P₁ ^ (-(29 / 100 : ℝ)) := by
        rw [show 2 * P₁ ^ (71 / 100 : ℝ) / (P₁ / 2) = 4 * (P₁ ^ (71 / 100 : ℝ) / P₁) by ring]
        conv_lhs => rhs; rhs; rw [← Real.rpow_one P₁]
        rw [← Real.rpow_sub hP₁_pos]; norm_num
      have h3 := Real.rpow_le_rpow_of_exponent_le (by linarith only [hP₁_16])
        (by norm_num : -(29 / 100 : ℝ) ≤ -(1 / 4))
      linarith only [h1, h2, h3]
    have hcoeff : 16 * C_sup * c_b⁻¹ ≤ A_u :=
      (by nlinarith only [hC_sup, inv_pos.mpr hc_b] :
          16 * C_sup * c_b⁻¹ ≤ 100 * C_sup * c_b⁻¹).trans
        (hAu_bnd hC_sup.le (by linarith only [hC_per, hC_sh, hC_frob, hC_res, hC_u1, hL₂])
          (inv_pos.mpr hc_b).le (by linarith))
    have hC_exp : 16 * C_sup * c_b⁻¹ * (Q : ℝ) ^ 2 * δ ^ (-2 : ℝ) ≤ P₁ ^ (1 / 4 : ℝ) := by
      have hδ2 := delta_rpow_neg_le_u hδ0 hδ1 hδ_pow_u (r := 2) (m := 2) (by norm_num)
      have hu20_nn : 0 ≤ u ^ (20 * C₂) := by linarith only [hQ_sq_le_u, sq_nonneg (Q : ℝ)]
      calc 16 * C_sup * c_b⁻¹ * (Q : ℝ) ^ 2 * δ ^ (-2 : ℝ)
          ≤ (16 * C_sup * c_b⁻¹) * (u ^ (20 * C₂) * u ^ 20) := by
            rw [mul_assoc (16 * C_sup * c_b⁻¹)]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul hQ_sq_le_u hδ2 (Real.rpow_nonneg hδ0.le _) hu20_nn) (by positivity)
        _ = (16 * C_sup * c_b⁻¹) * u ^ (20 * C₂ + 20) := by rw [← pow_add]
        _ ≤ Real.exp u := hu_exp _ (20 * C₂ + 20) (by positivity) hcoeff hMu_20
        _ ≤ P₁ ^ (1 / 4 : ℝ) := hexpu_P₁_14
    have hP14_pos : 0 < P₁ ^ (1 / 4 : ℝ) := by positivity
    calc (C_sup * (Q : ℝ) ^ 2) *
          (2 * ((Q.factorial : ℝ) * P'₂ ^ 2 * (T_step : ℝ)) / ((dyadicInterval X).card : ℝ))
        ≤ (C_sup * (Q : ℝ) ^ 2) * (4 * (P₁ ^ (1 / 4 : ℝ))⁻¹) := by
          rw [← Real.rpow_neg hP₁_pos.le]; gcongr
      _ = (c_b / 4) * δ ^ 2 *
            ((16 * C_sup * c_b⁻¹ * (Q : ℝ) ^ 2 * δ ^ (-2 : ℝ)) * (P₁ ^ (1 / 4 : ℝ))⁻¹) := by
          rw [← show (δ ^ (-2 : ℝ))⁻¹ = δ ^ (2 : ℕ) by
            rw [Real.rpow_neg hδ0.le, inv_inv, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast]]
          field_simp [hc_b.ne', hδ0.ne', hP14_pos.ne']; ring
      _ ≤ (c_b / 4) * δ ^ 2 * 1 := by gcongr; rwa [← div_eq_mul_inv, div_le_one hP14_pos]
      _ = (c_b / 4) * δ ^ 2 := mul_one _
  have h6_bd : δ ^ (-(1 / 100 : ℝ)) * (C_sh * (1 + Real.log (((Q.factorial * lam : ℕ) : ℝ) *
      P'₂ ^ 2 * (T_step : ℝ))) / Real.log (N : ℝ)) ≤ (c_b / 4) * δ ^ 2 := by
    rw [← hLN_eq]
    have hprod_ge1 : (1 : ℝ) ≤ ((Q.factorial * lam : ℕ) : ℝ) * P'₂ ^ 2 * (T_step : ℝ) := by
      rw [Nat.cast_mul]; exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hQ1 hl1) hP'₂_sq_ge1) hT1
    have hprod_le : ((Q.factorial * lam : ℕ) : ℝ) * P'₂ ^ 2 * (T_step : ℝ) ≤
        Real.exp (4 * L_N ^ (1 / 4 : ℝ)) := by
      rw [Nat.cast_mul]
      exact exp_four_rpow_prod_le hQ_exp hlamX hP'₂_sq_exp hT_exp (by positivity) (by positivity)
        (by positivity) (by positivity)
    have hcoeff : (4 + 1) * C_sh / (c_b / 4) ≤ A_u := by
      rw [show (4 + 1 : ℝ) * C_sh / (c_b / 4) = 20 * C_sh * c_b⁻¹ by field_simp [hc_b.ne']; ring]
      exact (by nlinarith only [hC_sh, inv_pos.mpr hc_b] :
          20 * C_sh * c_b⁻¹ ≤ 100 * C_sh * c_b⁻¹).trans
        (hAu_bnd hC_sh.le (by linarith only [hC_sup, hC_per, hC_frob, hC_res, hC_u1, hL₂])
          (inv_pos.mpr hc_b).le (by linarith))
    have h := caseB_prod_log_rpow_le hδ0 hδ1 hL_N_pos hLN1 hprod_ge1 hprod_le hC_sh.le
      (by positivity) (by norm_num : (1 / 100 : ℝ) + 2 ≤ ((3 : ℕ) : ℝ))
      ((by omega : 10 * 3 ≤ 50).trans hMu_50) hcoeff
      (hLN_div_expu (by positivity)) hδ_pow_u hu_exp
    rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  have h7_bd : 4 * δ ^ 5 * (C_per * (Real.log (Q : ℝ)) ^ B_per) ≤
      (1 / 4 : ℝ) * δ ^ (403 / 100 : ℝ) := by
    have h1 := delta_rpow_96_le hδ0 (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num)
      (hδ_1000.trans (by norm_num))
    have hpow : δ ^ (5 : ℝ) * δ ^ (-(1 / 100 : ℝ)) = δ ^ (96 / 100 : ℝ) * δ ^ (403 / 100 : ℝ) := by
      rw [← Real.rpow_add hδ0, ← Real.rpow_add hδ0]; congr 1; norm_num
    calc 4 * δ ^ 5 * (C_per * (Real.log (Q : ℝ)) ^ B_per)
        ≤ 4 * δ ^ (5 : ℝ) * δ ^ (-(1 / 100 : ℝ)) := by
          rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; gcongr
      _ = 4 * δ ^ (96 / 100 : ℝ) * δ ^ (403 / 100 : ℝ) := by rw [mul_assoc, hpow]; ring
      _ ≤ 4 * (1 / 16 : ℝ) * δ ^ (403 / 100 : ℝ) := by gcongr
      _ = (1 / 4 : ℝ) * δ ^ (403 / 100 : ℝ) := by ring
  have h8_bd : δ ^ (-(1 / 100 : ℝ)) * (C_frob * ((1 + Real.log (P'₂ ^ 2) +
      Real.log (((lam * Q.factorial : ℕ) : ℝ) * P'₂ ^ 2 * (X' : ℝ))) /
        Real.log (N : ℝ) + P'₂ ^ 2 / (X' : ℝ))) ≤ (1 / 8 : ℝ) * δ ^ (403 / 100 : ℝ) := by
    rw [← hLN_eq]
    have hX'_exp : (X' : ℝ) ≤ Real.exp (L_N ^ (1 / 4 : ℝ)) :=
      (hX'_le.trans (by
        rw [div_le_iff₀ (by positivity)]
        have hδ1p : δ ^ 5 ≤ 1 := pow_le_one₀ hδ0.le hδ1
        nlinarith only [hQ1, hδ1p, hX_pos])).trans (hXhi.trans hP2.le)
    have hlog1 : Real.log (P'₂ ^ 2) ≤ L_N ^ (1 / 4 : ℝ) :=
      (Real.log_le_log (by positivity) hP'₂_sq_exp).trans_eq (Real.log_exp _)
    have hprod_ge1 : (1 : ℝ) ≤ ((lam * Q.factorial : ℕ) : ℝ) * P'₂ ^ 2 * (X' : ℝ) := by
      rw [Nat.cast_mul]; exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hl1 hQ1) hP'₂_sq_ge1) hX1
    have hprod_le : ((lam * Q.factorial : ℕ) : ℝ) * P'₂ ^ 2 * (X' : ℝ) ≤
        Real.exp (4 * L_N ^ (1 / 4 : ℝ)) := by
      rw [Nat.cast_mul]
      exact exp_four_rpow_prod_le hlamX hQ_exp hP'₂_sq_exp hX'_exp (by positivity) (by positivity)
        (by positivity) (by positivity)
    have hlog2 :=
      (Real.log_le_log (by linarith only [hprod_ge1]) hprod_le).trans_eq (Real.log_exp _)
    have hterm1 : (1 + Real.log (P'₂ ^ 2) +
        Real.log (((lam * Q.factorial : ℕ) : ℝ) * P'₂ ^ 2 * (X' : ℝ))) / L_N ≤ 6 * (Real.exp u)⁻¹ :=
      (div_le_div_of_nonneg_right (by linarith only [hLN1, hlog1, hlog2]) hL_N_pos.le).trans
        (hLN_div_expu (by norm_num))
    have hterm2 : P'₂ ^ 2 / (X' : ℝ) ≤ 2 * (Real.exp u)⁻¹ := by
      have h1 := div_le_div₀ (by positivity) hP'₂_sq (by positivity) hX'_ge
      have h2 : P₁ ^ (1 / 5 : ℝ) / ((1 / 2 : ℝ) * P₁ ^ (98 / 100 : ℝ)) =
          2 * P₁ ^ (-(78 / 100 : ℝ)) := by
        rw [show P₁ ^ (1 / 5 : ℝ) / ((1 / 2 : ℝ) * P₁ ^ (98 / 100 : ℝ)) =
            2 * (P₁ ^ (1 / 5 : ℝ) / P₁ ^ (98 / 100 : ℝ)) by ring, ← Real.rpow_sub hP₁_pos]; norm_num
      have h3 := Real.rpow_le_rpow_of_exponent_le (by linarith only [hP₁_16])
        (by norm_num : -(78 / 100 : ℝ) ≤ -(1 / 4))
      have h4 : P₁ ^ (-(1 / 4 : ℝ)) ≤ (Real.exp u)⁻¹ := by
        rw [Real.rpow_neg hP₁_pos.le]; exact inv_anti₀ (Real.exp_pos u) hexpu_P₁_14
      linarith only [h1, h2, h3, h4]
    have hcoeff : 64 * C_frob ≤ A_u :=
      (by linarith only [hC_frob] : 64 * C_frob ≤ 100 * C_frob * 1).trans
        (hAu_bnd hC_frob.le (by linarith only [hC_sup, hC_per, hC_sh, hC_res, hC_u1, hL₂])
          zero_le_one (by linarith only [inv_pos.mpr hc_b]))
    have hprod_exp :
        (8 * C_frob / (1 / 8 : ℝ)) * δ ^ (-(1 / 100 + 403 / 100 : ℝ)) ≤ Real.exp u := by
      have hδ404 := delta_rpow_neg_le_u hδ0 hδ1 hδ_pow_u (r := 1 / 100 + 403 / 100) (m := 5)
        (by norm_num)
      rw [show (8 * C_frob / (1 / 8 : ℝ)) = 64 * C_frob by ring]
      exact (mul_le_mul_of_nonneg_left hδ404 (by positivity)).trans
        (hu_exp (64 * C_frob) 50 (by positivity) hcoeff hMu_50)
    have h_inner : C_frob * ((1 + Real.log (P'₂ ^ 2) +
        Real.log (((lam * Q.factorial : ℕ) : ℝ) * P'₂ ^ 2 * (X' : ℝ))) / L_N +
        P'₂ ^ 2 / (X' : ℝ)) ≤ (8 * C_frob) * (Real.exp u)⁻¹ := by
      have hsum : (1 + Real.log (P'₂ ^ 2) +
          Real.log (((lam * Q.factorial : ℕ) : ℝ) * P'₂ ^ 2 * (X' : ℝ))) / L_N +
          P'₂ ^ 2 / (X' : ℝ) ≤ 8 * (Real.exp u)⁻¹ := by linarith only [hterm1, hterm2]
      exact (mul_le_mul_of_nonneg_left hsum hC_frob.le).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left h_inner (by positivity)).trans
      (rpow_cancel_expu hδ0 (by norm_num : (0 : ℝ) < 1 / 8) (by positivity) hprod_exp)
  have h9_bd : δ ^ (-(1 / 100 : ℝ)) * (C_sh * (1 + Real.log ((lam : ℝ) * (2 * X) * P'₂ ^ 2)) /
      Real.log (N : ℝ)) ≤ (1 / 8 : ℝ) * δ ^ (403 / 100 : ℝ) := by
    rw [← hLN_eq]
    have h2X_exp : 2 * X ≤ Real.exp (1 + L_N ^ (1 / 4 : ℝ)) := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      rw [Real.exp_add]; exact (mul_le_mul he2 hXhi hX_pos.le (Real.exp_pos 1).le).trans (by gcongr)
    have hprod_le : (lam : ℝ) * (2 * X) * P'₂ ^ 2 ≤ Real.exp (4 * L_N ^ (1 / 4 : ℝ)) :=
      ((mul_le_mul (mul_le_mul hlamX h2X_exp (by positivity) (Real.exp_pos _).le) hP'₂_sq_exp
        (by positivity) (by positivity)).trans_eq
          (by rw [← Real.exp_add, ← Real.exp_add])).trans
        (Real.exp_le_exp.mpr (by linarith only [hLN1]))
    have hprod_ge1 : (1 : ℝ) ≤ (lam : ℝ) * (2 * X) * P'₂ ^ 2 :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hl1 (by linarith only [hX_ge4])) hP'₂_sq_ge1
    have hcoeff : (4 + 1) * C_sh / (1 / 8 : ℝ) ≤ A_u := by
      rw [show (4 + 1 : ℝ) * C_sh / (1 / 8 : ℝ) = 40 * C_sh by ring]
      exact (by linarith only [hC_sh] : 40 * C_sh ≤ 100 * C_sh * 1).trans
        (hAu_bnd hC_sh.le (by linarith only [hC_sup, hC_per, hC_frob, hC_res, hC_u1, hL₂])
          zero_le_one (by linarith only [inv_pos.mpr hc_b]))
    exact caseB_prod_log_rpow_le hδ0 hδ1 hL_N_pos hLN1 hprod_ge1 hprod_le hC_sh.le (by norm_num)
      (by norm_num : (1 / 100 : ℝ) + 403 / 100 ≤ ((5 : ℕ) : ℝ)) hMu_50 hcoeff
      (hLN_div_expu (by positivity)) hδ_pow_u hu_exp
  have h11_bd : 4 * δ ^ (5 : ℕ) ≤ (1 / 2 : ℝ) * δ ^ (404 / 100 : ℝ) := by
    have h96 := delta_rpow_96_le hδ0 (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)
      (hδ_1000.trans (by norm_num))
    have hpow : δ ^ (5 : ℝ) = δ ^ (96 / 100 : ℝ) * δ ^ (404 / 100 : ℝ) := by
      rw [← Real.rpow_add hδ0]; congr 1; norm_num
    calc 4 * δ ^ (5 : ℕ) = 4 * δ ^ (5 : ℝ) := by
          rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ = 4 * δ ^ (96 / 100 : ℝ) * δ ^ (404 / 100 : ℝ) := by rw [hpow]; ring
      _ ≤ 4 * (1 / 8 : ℝ) * δ ^ (404 / 100 : ℝ) := by gcongr
      _ = (1 / 2 : ℝ) * δ ^ (404 / 100 : ℝ) := by ring
  exact ⟨h5_bd, h6_bd, h7_bd, h8_bd, h9_bd, h11_bd⟩

private lemma caseB_thresholds_steps7to11
    {C_per C_sup C_sh C_frob C_res C_u1 c_b L₂ A_u δ LL_N L_N u P₁ P₂ P'₁ P'₂ X δ_ic : ℝ}
    {C₂ C_q C_out M_L M_E M_u N k lam H Q T_step H_mid M_out : ℕ}
    (hC_per : 0 < C_per) (hC_sup : 0 < C_sup) (hC_sh : 0 < C_sh) (hC_frob : 0 < C_frob)
    (hC_res : 0 < C_res) (hC_u1 : 0 < C_u1) (hc_b : 0 < c_b) (hL₂ : 1 ≤ L₂)
    (hLN_eq : L_N = Real.log (N : ℝ))
    (hlogN_gt1 : 1 < L_N) (hLL_exp : Real.exp LL_N = L_N) (hu10_eq : u ^ 10 = LL_N)
    (hLN1 : 1 ≤ L_N ^ (1 / 4 : ℝ))
    (hδ0 : 0 < δ) (hδ_1000 : δ ≤ 1 / 1000) (hδ_ic_le : δ ≤ δ_ic)
    (hk : 1 ≤ k) (hk_LL : (k : ℝ) ≤ LL_N) (hk_δ : (k : ℝ) ≤ δ ^ (-10 : ℤ))
    (hP'₁ : Real.exp (Real.exp u) ≤ P'₁) (hP'₁_ee : Real.exp (Real.exp 1) ≤ P'₁)
    (hP'₁_16 : 16 ≤ P'₁) (hP'₁_10 : P'₁ ≤ P₁ ^ (1 / 10 : ℝ))
    (h12 : P'₁ < P'₂) (h21 : P'₂ < P₁) (hP₁_16 : 16 ≤ P₁) (hP1_p2 : P'₂ ^ 10 ≤ P₁)
    (hP₁_exp : P₁ ≤ Real.exp (L_N ^ (1 / 4 : ℝ))) (hXlo : P₁ ≤ X) (hXhi : X ≤ P₂)
    (hP2 : P₂ < Real.exp (L_N ^ (1 / 4 : ℝ))) (hP'₂_p4 : P'₂ ^ 4 ≤ P₁)
    (hexpu_le_P'₁ : Real.exp u ≤ P'₁) (hexpu_P₁_100 : Real.exp u ≤ P₁ ^ (1 / 100 : ℝ))
    (hexpu_P₁_14 : Real.exp u ≤ P₁ ^ (1 / 4 : ℝ)) (hLN_34_ge_expu : Real.exp u ≤ L_N ^ (3 / 4 : ℝ))
    (hLN_div_expu : ∀ {c : ℝ}, 0 ≤ c → c * L_N ^ (1 / 4 : ℝ) / L_N ≤ c * (Real.exp u)⁻¹)
    (hu_ge100 : 100 ≤ u) (hδ_pow_u : ∀ m : ℕ, δ ^ (-(m : ℝ)) ≤ u ^ (10 * m))
    (hu_exp : ∀ (c0 : ℝ) (m : ℕ), 0 ≤ c0 → c0 ≤ A_u → m ≤ M_u → c0 * u ^ m ≤ Real.exp u)
    (hAu_ge100 : 100 ≤ A_u)
    (hAu_bnd : ∀ {x y : ℝ}, 0 ≤ x → x ≤ C_sup + C_per + C_sh + C_frob + C_res + C_u1 + L₂ + 1 →
      0 ≤ y → y ≤ c_b⁻¹ + 1 → 100 * x * y ≤ A_u)
    (hMu_50 : 50 ≤ M_u) (hMu_ML : 10 * M_L ≤ M_u)
    (hMu_ME : 10 * M_E ≤ M_u) (hMu_Cout : 20 * C_out ≤ M_u)
    (hCq_ge : 136 * L₂ ≤ (C_q : ℝ)) (hCout_eq : C_out = max C₂ C_q + 1)
    (hMout_eq : M_out = ⌊δ ^ (-(C_out : ℝ))⌋₊)
    (hML_ge : 850 * L₂ ≤ (M_L : ℝ)) (hME_ge : 8 + 986 * L₂ ≤ (M_E : ℝ))
    (hlam1 : 1 ≤ lam) (hlamX : (lam : ℝ) ≤ Real.exp (L_N ^ (1 / 4 : ℝ)))
    (hH_le : (H : ℝ) ≤ P₁ ^ (1 / 8 : ℝ)) (hQ_le : (Q : ℝ) ≤ δ ^ (-(C₂ : ℝ)))
    (hQ_exp : (Q.factorial : ℝ) ≤ Real.exp (L_N ^ (1 / 4 : ℝ)))
    (hT_ge1 : 1 ≤ T_step) (hT_half : (1 / 2 : ℝ) * P₁ ^ (1 / 2 : ℝ) ≤ (T_step : ℝ))
    (hT_le : (T_step : ℝ) ≤ P₁ ^ (1 / 2 : ℝ)) (hT_exp : (T_step : ℝ) ≤ Real.exp (L_N ^ (1 / 4 : ℝ)))
    (hHmid_ge_half : (1 / 2 : ℝ) * P₁ ^ (1 / 4 : ℝ) ≤ (H_mid : ℝ))
    (hHmid_ge1 : 1 ≤ H_mid) (hHmid_le : (H_mid : ℝ) ≤ P₁ ^ (1 / 4 : ℝ)) :
    (64 : ℝ) * (k : ℝ) ^ 2 ≤ P'₁ ∧ 16 ≤ (k : ℝ) * δ ^ (-(41 / 10 : ℝ)) ∧
    C_sh * (1 + Real.log (((lam * (T_step + 1) * Q.factorial : ℕ) : ℝ) * P'₂ ^ 4)) /
        Real.log (N : ℝ) ≤ δ ^ 5 ∧
    δ ^ 6 / 2 ≤ δ_ic ∧
    C_res * (1 + Real.log (((lam * Q.factorial : ℕ) : ℝ))) / Real.log (N : ℝ) ≤ δ ^ 5 / 2 ∧
    (∀ M : Fin k → ℕ, (∀ r, P'₁ ≤ (M r : ℝ) ∧ (M r : ℝ) < P'₂) →
      ∀ i, ((k : ℝ) ^ k * ∏ r, Real.log (M r : ℝ)) ^ L₂ < (M i : ℝ)) ∧
    (∀ Y₁ : ℝ, P'₁ ≤ Y₁ → Y₁ ≤ P'₂ ^ 2 →
      ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) ≤ Y₁ ^ 2 ∧
      ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) ≤ (T_step : ℝ) ∧
      Real.log ((T_step : ℝ) * Y₁ ^ 2) / Real.log (N : ℝ) ≤
        ((δ ^ 6 / 2) / (k : ℝ)) ^ (50 * L₂) ∧
      (H_mid : ℝ) ≤ ((δ ^ 6 / 2) / (k : ℝ)) ^ (50 * L₂) * ((T_step : ℝ) * Y₁ ^ 2)) ∧
    ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) ≤ δ ^ (-(136 * L₂)) ∧
    δ ^ (850 * L₂) ≤ ((δ ^ 6 / 2) / (k : ℝ)) ^ (50 * L₂) ∧
    C_res * (1 + Real.log (((lam * Q.factorial : ℕ) : ℝ))) / Real.log (N : ℝ) ≤
      (1 / 2 : ℝ) * δ ^ (7 + 986 * L₂) ∧
    (∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) →
      Q + q ≤ M_out ∧
      (H : ℝ) * ((lam * M_out.factorial : ℕ) : ℝ) <
        (H_mid : ℝ) * ((lam * (Q.factorial * q) : ℕ) : ℝ) ∧
      ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ) < (N : ℝ) / 2 ∧
      Real.sqrt (C_u1 * (Real.log ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ) /
            Real.log (N : ℝ) +
          ((H * (lam * M_out.factorial) : ℕ) : ℝ) /
            ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ))) ≤
        (1 / 2 : ℝ) * δ ^ (4 + 493 * L₂)) := by
  have hδ1 : δ ≤ 1 := hδ_1000.trans (by norm_num)
  have hL_N_pos : 0 < L_N := by linarith only [hlogN_gt1]
  have hP₁_pos : 0 < P₁ := by linarith only [hP₁_16]
  have hP2_ge1 : (1 : ℝ) ≤ P'₂ := (Real.one_le_exp (Real.exp_pos 1).le).trans (hP'₁_ee.trans h12.le)
  have hQ1 : (1 : ℝ) ≤ Q.factorial := by exact_mod_cast Nat.factorial_pos Q
  have hl1 : (1 : ℝ) ≤ lam := by exact_mod_cast hlam1
  have h64k2 : (64 : ℝ) * (k : ℝ) ^ 2 ≤ P'₁ := by
    have hk2_u : (k : ℝ) ^ 2 ≤ u ^ 20 := by
      have hk_u : (k : ℝ) ≤ u ^ 10 := hk_LL.trans_eq hu10_eq.symm
      exact (pow_le_pow_left₀ (Nat.cast_nonneg k) hk_u 2).trans_eq (by rw [← pow_mul])
    exact (mul_le_mul_of_nonneg_left hk2_u (by norm_num)).trans
      ((hu_exp 64 20 (by norm_num) (by linarith only [hAu_ge100])
        ((by omega : 20 ≤ 50).trans hMu_50)).trans hexpu_le_P'₁)
  have hkδ16 : (16 : ℝ) ≤ (k : ℝ) * δ ^ (-(41 / 10 : ℝ)) := by
    have h1 : (4 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ0).mpr (by linarith only [hδ_1000])
    have h2 : (16 : ℝ) ≤ (1 / δ) ^ (41 / 10 : ℝ) :=
      ((by norm_num : (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ)) ▸
        Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ 2)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [h1]) (by norm_num))
    rw [one_div, Real.inv_rpow hδ0.le, ← Real.rpow_neg hδ0.le] at h2
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith only [hk_ge1, h2]
  have hswap_bd :
      C_sh * (1 + Real.log (((lam * (T_step + 1) * Q.factorial : ℕ) : ℝ) * P'₂ ^ 4)) /
        Real.log (N : ℝ) ≤ δ ^ 5 := by
    rw [← hLN_eq]
    have hT1_ge1 : (1 : ℝ) ≤ (T_step + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ T_step + 1)
    have hP24_ge1 : (1 : ℝ) ≤ P'₂ ^ 4 := one_le_pow₀ hP2_ge1
    have hprod_ge1 : (1 : ℝ) ≤ ((lam * (T_step + 1) * Q.factorial : ℕ) : ℝ) * P'₂ ^ 4 := by
      rw [Nat.cast_mul, Nat.cast_mul]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hl1 hT1_ge1) hQ1) hP24_ge1
    have hT1_exp : ((T_step + 1 : ℕ) : ℝ) ≤ Real.exp (1 + L_N ^ (1 / 4 : ℝ)) := by
      have hT1_le : ((T_step + 1 : ℕ) : ℝ) ≤ 2 * P₁ := by
        have h2 : P₁ ^ (1 / 2 : ℝ) ≤ P₁ :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith only [hP₁_16])
            (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one P₁)
        push_cast; linarith only [hT_le, h2, hP₁_16]
      rw [Real.exp_add]
      exact hT1_le.trans (mul_le_mul (by linarith only [Real.exp_one_gt_d9]) hP₁_exp hP₁_pos.le
        (Real.exp_pos 1).le)
    have hprod_le : ((lam * (T_step + 1) * Q.factorial : ℕ) : ℝ) * P'₂ ^ 4 ≤
        Real.exp (5 * L_N ^ (1 / 4 : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      exact ((mul_le_mul (mul_le_mul (mul_le_mul hlamX hT1_exp (by positivity) (Real.exp_pos _).le)
        hQ_exp (by positivity) (by positivity)) (hP'₂_p4.trans hP₁_exp) (by positivity)
        (by positivity)).trans_eq
          (by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add])).trans
        (Real.exp_le_exp.mpr (by linarith only [hLN1]))
    have hcoeff : (5 + 1) * C_sh / 1 ≤ A_u := by
      rw [div_one, show (5 + 1 : ℝ) = 6 by norm_num]
      exact (by linarith only [hC_sh] : 6 * C_sh ≤ 100 * C_sh * 1).trans
        (hAu_bnd hC_sh.le (by linarith only [hC_sup, hC_per, hC_frob, hC_res, hC_u1, hL₂])
          zero_le_one (by linarith only [inv_pos.mpr hc_b]))
    have h := caseB_prod_log_rpow_le hδ0 hδ1 hL_N_pos hLN1 hprod_ge1 hprod_le hC_sh.le
      one_pos (by norm_num : (0 : ℝ) + 5 ≤ ((5 : ℕ) : ℝ)) hMu_50 hcoeff
      (hLN_div_expu (by positivity)) hδ_pow_u hu_exp
    simpa using h
  have hres_bd : ∀ {E : ℕ}, E ≤ M_u → 10 * E ≤ M_u →
      C_res * (1 + Real.log (((lam * Q.factorial : ℕ) : ℝ))) / Real.log (N : ℝ) ≤
        (1 / 2 : ℝ) * δ ^ (E : ℝ) := fun {E} _ h10E ↦ by
    rw [← hLN_eq]
    have hprod_ge1 : (1 : ℝ) ≤ ((lam * Q.factorial : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; exact one_le_mul_of_one_le_of_one_le hl1 hQ1
    have hprod_le : ((lam * Q.factorial : ℕ) : ℝ) ≤ Real.exp (2 * L_N ^ (1 / 4 : ℝ)) := by
      rw [Nat.cast_mul]
      exact (mul_le_mul hlamX hQ_exp (by positivity) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; congr 1; ring)
    have hcoeff : (2 + 1) * C_res / (1 / 2 : ℝ) ≤ A_u := by
      rw [show (2 + 1 : ℝ) * C_res / (1 / 2 : ℝ) = 6 * C_res by ring]
      exact (by linarith only [hC_res] : 6 * C_res ≤ 100 * C_res * 1).trans
        (hAu_bnd hC_res.le (by linarith only [hC_sup, hC_per, hC_sh, hC_frob, hC_u1, hL₂])
          zero_le_one (by linarith only [inv_pos.mpr hc_b]))
    have h := caseB_prod_log_rpow_le hδ0 hδ1 hL_N_pos hLN1 hprod_ge1 hprod_le hC_res.le
      (by norm_num) (by simp : (0 : ℝ) + (E : ℝ) ≤ (E : ℝ)) h10E hcoeff
      (hLN_div_expu (by positivity)) hδ_pow_u hu_exp
    simpa using h
  have hres5_bd :
      C_res * (1 + Real.log (((lam * Q.factorial : ℕ) : ℝ))) / Real.log (N : ℝ) ≤ δ ^ 5 / 2 := by
    have h := hres_bd (E := 5) (by omega) hMu_50
    simpa [div_eq_mul_inv, mul_comm] using h
  have hresE_bd : C_res * (1 + Real.log (((lam * Q.factorial : ℕ) : ℝ))) / Real.log (N : ℝ) ≤
      (1 / 2 : ℝ) * δ ^ (7 + 986 * L₂) := by
    have h := hres_bd (E := M_E) (by omega) hMu_ME
    have hME_7 : 7 + 986 * L₂ ≤ (M_E : ℝ) := by linarith only [hME_ge]
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 hME_7) (by norm_num))
  have hδ6_ic : δ ^ 6 / 2 ≤ δ_ic :=
    (div_le_self (by positivity) (by norm_num)).trans <|
      ((pow_le_pow_of_le_one hδ0.le hδ1 (by omega : 1 ≤ 6)).trans_eq (pow_one δ)).trans hδ_ic_le
  have hAu_L2 : 2 * L₂ + 1 ≤ A_u :=
    (by linarith only [hL₂] : 2 * L₂ + 1 ≤ 100 * L₂ * 1).trans
      (hAu_bnd (by positivity) (by linarith only [hC_sup, hC_per, hC_sh, hC_frob, hC_res, hC_u1])
        zero_le_one (by linarith only [inv_pos.mpr hc_b]))
  have hM_dioph : ∀ M : Fin k → ℕ, (∀ r, P'₁ ≤ (M r : ℝ) ∧ (M r : ℝ) < P'₂) →
      ∀ i, ((k : ℝ) ^ k * ∏ r, Real.log (M r : ℝ)) ^ L₂ < (M i : ℝ) :=
    caseB_dioph_M_lt hk hk_LL hlogN_gt1 hLL_exp hu10_eq hu_ge100 hP'₁ hP'₁_16 h21 hXlo hXhi hP2
      (by positivity) hAu_L2 (by omega) hu_exp
  have hratio_le : (k : ℝ) / (δ ^ 6 / 2) ≤ δ ^ (-17 : ℝ) := by
    have h2_le : (2 : ℝ) ≤ δ ^ (-1 : ℝ) := by
      rw [Real.rpow_neg hδ0.le, Real.rpow_one]
      exact (by norm_num : (2 : ℝ) ≤ (1 / 1000 : ℝ)⁻¹).trans (inv_anti₀ hδ0 hδ_1000)
    have hk_r : (k : ℝ) ≤ δ ^ (-10 : ℝ) := by
      rw [show (-10 : ℝ) = ((-10 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; exact hk_δ
    have h6_eq : (δ ^ 6)⁻¹ = δ ^ (-6 : ℝ) := by
      rw [Real.rpow_neg hδ0.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc (k : ℝ) / (δ ^ 6 / 2) = 2 * (k : ℝ) * (δ ^ 6)⁻¹ := by ring
      _ ≤ δ ^ (-1 : ℝ) * δ ^ (-10 : ℝ) * δ ^ (-6 : ℝ) := by rw [h6_eq]; gcongr
      _ = δ ^ (-17 : ℝ) := by rw [← Real.rpow_add hδ0, ← Real.rpow_add hδ0]; congr 1; norm_num
  have hratio_pos : 0 < (k : ℝ) / (δ ^ 6 / 2) := by positivity
  have hrpow_8 : ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) ≤ δ ^ (-(136 * L₂)) :=
    (Real.rpow_le_rpow hratio_pos.le hratio_le (by positivity)).trans_eq
      (by rw [← Real.rpow_mul hδ0.le]; congr 1; ring)
  have hrpow_8_Cq : ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) ≤ δ ^ (-(C_q : ℝ)) :=
    hrpow_8.trans (Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (by linarith only [hCq_ge]))
  have hrpow_50 : ((k : ℝ) / (δ ^ 6 / 2)) ^ (50 * L₂) ≤ δ ^ (-(850 * L₂)) :=
    (Real.rpow_le_rpow hratio_pos.le hratio_le (by positivity)).trans_eq
      (by rw [← Real.rpow_mul hδ0.le]; congr 1; ring)
  have hrpow_50_inv : δ ^ (850 * L₂) ≤ ((δ ^ 6 / 2) / (k : ℝ)) ^ (50 * L₂) := by
    rw [show ((δ ^ 6 / 2) / (k : ℝ)) ^ (50 * L₂) = (((k : ℝ) / (δ ^ 6 / 2)) ^ (50 * L₂))⁻¹ by
      rw [← Real.inv_rpow hratio_pos.le, inv_div],
      show δ ^ (850 * L₂) = (δ ^ (-(850 * L₂)))⁻¹ by rw [Real.rpow_neg hδ0.le, inv_inv]]
    exact inv_anti₀ (by positivity) hrpow_50
  have hY₁_props : ∀ Y₁ : ℝ, P'₁ ≤ Y₁ → Y₁ ≤ P'₂ ^ 2 →
      ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) ≤ Y₁ ^ 2 ∧
      ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) ≤ (T_step : ℝ) ∧
      Real.log ((T_step : ℝ) * Y₁ ^ 2) / Real.log (N : ℝ) ≤
        ((δ ^ 6 / 2) / (k : ℝ)) ^ (50 * L₂) ∧
      (H_mid : ℝ) ≤ ((δ ^ 6 / 2) / (k : ℝ)) ^ (50 * L₂) * ((T_step : ℝ) * Y₁ ^ 2) :=
    fun Y₁ hY₁_lo hY₁_hi ↦ by
      rw [← hLN_eq]
      exact caseB_step9_Y1_props hδ0 (by linarith only [hδ_1000]) hL_N_pos hP'₁_16 hP₁_16 h12
        hP1_p2 hP₁_exp hexpu_le_P'₁ hexpu_P₁_14 hu_ge100 (by linarith only [hAu_ge100]) hMu_ML
        hML_ge hT_ge1 hT_half hT_exp hHmid_le hrpow_8 hrpow_50_inv hδ_pow_u hu_exp hLN_div_expu
        hY₁_lo hY₁_hi
  have hq_step11 : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) →
      Q + q ≤ M_out ∧
      (H : ℝ) * ((lam * M_out.factorial : ℕ) : ℝ) <
        (H_mid : ℝ) * ((lam * (Q.factorial * q) : ℕ) : ℝ) ∧
      ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ) < (N : ℝ) / 2 ∧
      Real.sqrt (C_u1 * (Real.log ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ) /
            Real.log (N : ℝ) +
          ((H * (lam * M_out.factorial) : ℕ) : ℝ) /
            ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ))) ≤
        (1 / 2 : ℝ) * δ ^ (4 + 493 * L₂) := fun q hq1 hq_le ↦ by
    rw [← hLN_eq]
    have hML_exp : 3 * u ^ (10 * M_L) ≤ Real.exp u :=
      hu_exp 3 (10 * M_L) (by norm_num) (by linarith only [hAu_ge100]) hMu_ML
    have hq_exp : (q : ℝ) ≤ Real.exp (L_N ^ (1 / 4 : ℝ)) :=
      (hq_le.trans (hrpow_8.trans (delta_rpow_neg_le_u hδ0 hδ1 hδ_pow_u
        (by linarith only [hML_ge, hL₂])))).trans
        ((by linarith only [hML_exp, show (0 : ℝ) ≤ u ^ (10 * M_L) by positivity] :
          u ^ (10 * M_L) ≤ Real.exp u).trans
          (hexpu_le_P'₁.trans ((hP'₁_10.trans ((Real.rpow_le_rpow_of_exponent_le
            (by linarith only [hP₁_16]) (by norm_num : (1 / 10 : ℝ) ≤ 1)).trans_eq
            (Real.rpow_one P₁))).trans hP₁_exp)))
    have hAu_Cu1 : 24 * C_u1 ≤ A_u :=
      (by linarith only [hC_u1] : 24 * C_u1 ≤ 100 * C_u1 * 1).trans
        (hAu_bnd hC_u1.le (by linarith only [hC_sup, hC_per, hC_sh, hC_frob, hC_res, hL₂])
          zero_le_one (by linarith only [inv_pos.mpr hc_b]))
    exact caseB_step11_q_bound hδ0 (by linarith only [hδ_1000]) hC_u1 hLN_eq hlogN_gt1 hP'₁
      hP'₁_10 hP₁_16 hP₁_exp hexpu_P₁_100 hLN_34_ge_expu hLN_div_expu hu_ge100
      ⟨hAu_Cu1, hAu_ge100⟩
      ⟨hMu_ME, hMu_Cout⟩ hME_ge hlam1 hlamX hH_le hQ_le hQ_exp hHmid_ge_half hHmid_ge1 hHmid_le
      hCout_eq hMout_eq hδ_pow_u hu_exp hq1 (hq_le.trans hrpow_8_Cq) hq_exp
  exact ⟨h64k2, hkδ16, hswap_bd, hδ6_ic, hres5_bd, hM_dioph, hY₁_props, hrpow_8, hrpow_50_inv,
    hresE_bd, hq_step11⟩

private lemma caseB_thresholds_core
    {C_per B_per C_sup c_b C_sh C_frob δ_cop L₂ C_res C_u1 δ_ic A_u δ_q δ_logQ δ_cb δ_u δ₀ : ℝ}
    {C₂ C_q C_out M_L M_E M_u : ℕ}
    (hC_per : 0 < C_per) (hC_sup : 0 < C_sup) (hc_b : 0 < c_b) (hC_sh : 0 < C_sh)
    (hC_frob : 0 < C_frob) (hL₂ : 1 ≤ L₂) (hC_res : 0 < C_res) (hC_u1 : 0 < C_u1)
    (hCq_eq : C_q = ⌈136 * L₂⌉₊ + 1) (hCout_eq : C_out = max C₂ C_q + 1)
    (hML_eq : M_L = ⌈850 * L₂⌉₊) (hME_eq : M_E = 8 + ⌈986 * L₂⌉₊)
    (hAu_eq : A_u = 100 * (C_sup + C_per + C_sh + C_frob + C_res + C_u1 + L₂ + 1) * (c_b⁻¹ + 1))
    (hMu_20 : 20 * C₂ + 20 ≤ M_u) (hMu_50 : 50 ≤ M_u) (hMu_ML : 10 * M_L ≤ M_u)
    (hMu_ME : 10 * M_E ≤ M_u) (hMu_Cout : 20 * C_out ≤ M_u)
    (hδ_q_1000 : δ_q ≤ 1 / 1000) (hδ_cb_eq : δ_cb = ((c_b / 2) ^ 2) ^ (100 : ℝ))
    (hδ₀_le : δ₀ ≤ min (min (min δ_q δ_cop) δ_ic) (min (min δ_logQ δ_cb) δ_u))
    (hu_main : ∀ {δ : ℝ} {N : ℕ}, 0 < δ → δ ≤ δ_u → 1 / δ ≤ Real.log (Real.log (N : ℝ)) →
      100 ≤ (Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ) ∧
        ∀ (c0 : ℝ) (m : ℕ), 0 ≤ c0 → c0 ≤ A_u → m ≤ M_u →
          c0 * ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ)) ^ m ≤
            Real.exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ)))
    (hlogQ_main : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 1000 → δ ≤ δ_logQ →
      3 ≤ ⌊δ ^ (-(C₂ : ℝ))⌋₊ ∧
        C_per * (Real.log (⌊δ ^ (-(C₂ : ℝ))⌋₊ : ℝ)) ^ B_per ≤ δ ^ (-(1 / 100 : ℝ)))
    (hquarter_main : ∀ {δ : ℝ}, 0 < δ → δ ≤ δ_q → δ ^ (1 / 100 : ℝ) ≤ 1 / 4) :
    ∀ {δ : ℝ} {N k lam H Q T_step X' H_mid M_out : ℕ} {P₁ P₂ P'₁ P'₂ X L_N LL_N u : ℝ},
      0 < δ → δ ≤ δ₀ → 1 ≤ k → (k : ℝ) ≤ Real.log (Real.log (N : ℝ)) →
      1 / δ ≤ Real.log (Real.log (N : ℝ)) → (k : ℝ) ≤ δ ^ (-10 : ℤ) →
      Real.exp (Real.exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ))) ≤ P'₁ →
      P'₁ < P'₂ → P'₂ < P₁ → P₁ < P₂ → P₂ < Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) →
      P'₂ ^ 10 ≤ P₁ → 1 ≤ lam → (lam : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) →
      P₁ ≤ X → X ≤ P₂ → 1 ≤ H → (H : ℝ) ≤ P₁ ^ (1 / 8 : ℝ) →
      L_N = Real.log (N : ℝ) → LL_N = Real.log L_N → u = LL_N ^ (1 / 10 : ℝ) →
      Q = ⌊δ ^ (-(C₂ : ℝ))⌋₊ → T_step = ⌊P₁ ^ (1 / 2 : ℝ)⌋₊ →
      X' = ⌊δ ^ 5 * X / (Q.factorial : ℝ)⌋₊ → H_mid = ⌊P₁ ^ (1 / 4 : ℝ)⌋₊ →
      M_out = ⌊δ ^ (-(C_out : ℝ))⌋₊ →
      3 ≤ N ∧ 1 < Real.log (N : ℝ) ∧ Real.exp (Real.exp 1) ≤ P'₁ ∧ 16 ≤ P'₁ ∧ 16 ≤ P₁ ∧
        4 ≤ X ∧ 2 ≤ Q ∧ 1 ≤ T_step ∧ 1 ≤ X' ∧ 1 ≤ H_mid ∧ 1 ≤ M_out ∧
        (Q.factorial : ℝ) < P'₁ ∧ (Q.factorial : ℝ) * (X' : ℝ) ≤ δ ^ 5 * X ∧
        (C_sup * (Q : ℝ) ^ 2) *
            (2 * ((Q.factorial : ℝ) * P'₂ ^ 2 * (T_step : ℝ)) /
              ((dyadicInterval X).card : ℝ)) ≤ (c_b / 4) * δ ^ 2 ∧
        δ ^ (-(1 / 100 : ℝ)) *
            (C_sh * (1 + Real.log (((Q.factorial * lam : ℕ) : ℝ) * P'₂ ^ 2 * (T_step : ℝ))) /
              Real.log (N : ℝ)) ≤ (c_b / 4) * δ ^ 2 ∧
        C_per * (Real.log (Q : ℝ)) ^ B_per ≤ δ ^ (-(1 / 100 : ℝ)) ∧
        δ ^ (1 / 100 : ℝ) ≤ (c_b / 2) ^ 2 ∧ δ ^ (1 / 100 : ℝ) ≤ 1 / 4 ∧ δ ≤ δ_cop ∧
        4 * δ ^ 5 * (C_per * (Real.log (Q : ℝ)) ^ B_per) ≤ (1 / 4 : ℝ) * δ ^ (403 / 100 : ℝ) ∧
        δ ^ (-(1 / 100 : ℝ)) * (C_frob * ((1 + Real.log (P'₂ ^ 2) +
            Real.log (((lam * Q.factorial : ℕ) : ℝ) * P'₂ ^ 2 * (X' : ℝ))) /
              Real.log (N : ℝ) + P'₂ ^ 2 / (X' : ℝ))) ≤ (1 / 8 : ℝ) * δ ^ (403 / 100 : ℝ) ∧
        δ ^ (-(1 / 100 : ℝ)) * (C_sh * (1 + Real.log ((lam : ℝ) * (2 * X) * P'₂ ^ 2)) /
            Real.log (N : ℝ)) ≤ (1 / 8 : ℝ) * δ ^ (403 / 100 : ℝ) ∧
        4 * δ ^ (5 : ℕ) ≤ (1 / 2 : ℝ) * δ ^ (404 / 100 : ℝ) ∧
        (64 : ℝ) * (k : ℝ) ^ 2 ≤ P'₁ ∧ 16 ≤ (k : ℝ) * δ ^ (-(41 / 10 : ℝ)) ∧
        C_sh * (1 + Real.log (((lam * (T_step + 1) * Q.factorial : ℕ) : ℝ) * P'₂ ^ 4)) /
            Real.log (N : ℝ) ≤ δ ^ 5 ∧
        δ ^ 6 / 2 ≤ δ_ic ∧
        C_res * (1 + Real.log (((lam * Q.factorial : ℕ) : ℝ))) / Real.log (N : ℝ) ≤ δ ^ 5 / 2 ∧
        (∀ M : Fin k → ℕ, (∀ r, P'₁ ≤ (M r : ℝ) ∧ (M r : ℝ) < P'₂) →
          ∀ i, ((k : ℝ) ^ k * ∏ r, Real.log (M r : ℝ)) ^ L₂ < (M i : ℝ)) ∧
        (∀ Y₁ : ℝ, P'₁ ≤ Y₁ → Y₁ ≤ P'₂ ^ 2 →
          ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) ≤ Y₁ ^ 2 ∧
          ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) ≤ (T_step : ℝ) ∧
          Real.log ((T_step : ℝ) * Y₁ ^ 2) / Real.log (N : ℝ) ≤
            ((δ ^ 6 / 2) / (k : ℝ)) ^ (50 * L₂) ∧
          (H_mid : ℝ) ≤ ((δ ^ 6 / 2) / (k : ℝ)) ^ (50 * L₂) * ((T_step : ℝ) * Y₁ ^ 2)) ∧
        ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) ≤ δ ^ (-(136 * L₂)) ∧
        δ ^ (850 * L₂) ≤ ((δ ^ 6 / 2) / (k : ℝ)) ^ (50 * L₂) ∧
        C_res * (1 + Real.log (((lam * Q.factorial : ℕ) : ℝ))) / Real.log (N : ℝ) ≤
          (1 / 2 : ℝ) * δ ^ (7 + 986 * L₂) ∧
        (∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) →
          Q + q ≤ M_out ∧
          (H : ℝ) * ((lam * M_out.factorial : ℕ) : ℝ) <
            (H_mid : ℝ) * ((lam * (Q.factorial * q) : ℕ) : ℝ) ∧
          ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ) < (N : ℝ) / 2 ∧
          Real.sqrt (C_u1 * (Real.log ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ) /
                Real.log (N : ℝ) +
              ((H * (lam * M_out.factorial) : ℕ) : ℝ) /
                ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ))) ≤
            (1 / 2 : ℝ) * δ ^ (4 + 493 * L₂)) := by
  intro δ N k lam H Q T_step X' H_mid M_out P₁ P₂ P'₁ P'₂ X L_N LL_N u
    hδ0 hδ hk hk_LL hLLN hk_δ hP'₁ h12 h21 _ hP2 hP1_p2 hlam1 hlamX hXlo hXhi _ hH_le
    hLN_eq hLLN_eq hu_eq hQ_eq hT_eq hX'_eq hHmid_eq hMout_eq
  have hLLN' : 1 / δ ≤ LL_N := by rwa [hLLN_eq, hLN_eq]
  have hk_LL' : (k : ℝ) ≤ LL_N := by rwa [hLLN_eq, hLN_eq]
  have hP'₁' : Real.exp (Real.exp u) ≤ P'₁ := by rwa [hu_eq, hLLN_eq, hLN_eq]
  have hP2' : P₂ < Real.exp (L_N ^ (1 / 4 : ℝ)) := by rwa [hLN_eq]
  have hlamX' : (lam : ℝ) ≤ Real.exp (L_N ^ (1 / 4 : ℝ)) := by rwa [hLN_eq]
  have hδ' := hδ.trans hδ₀_le
  have hδ_q_le : δ ≤ δ_q := hδ'.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))
  have hδ_1000 : δ ≤ 1 / 1000 := hδ_q_le.trans hδ_q_1000
  have hδ1 : δ ≤ 1 := hδ_1000.trans (by norm_num)
  have hδ_cop_le : δ ≤ δ_cop := hδ'.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))
  have hδ_ic_le : δ ≤ δ_ic := hδ'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_logQ : δ ≤ δ_logQ := hδ'.trans ((min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))
  have hδ_cb : δ ≤ δ_cb := hδ'.trans ((min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))
  obtain ⟨hu_ge100, hu_exp⟩ := hu_main hδ0 (hδ'.trans ((min_le_right _ _).trans (min_le_right _ _)))
    hLLN
  rw [← hLN_eq, ← hLLN_eq, ← hu_eq] at hu_ge100 hu_exp
  obtain ⟨hQ_ge3, hper_le⟩ := hlogQ_main hδ0 hδ_1000 hδ_logQ
  rw [← hQ_eq] at hQ_ge3 hper_le
  have hδ100_q : δ ^ (1 / 100 : ℝ) ≤ 1 / 4 := hquarter_main hδ0 hδ_q_le
  have hδ100_cb : δ ^ (1 / 100 : ℝ) ≤ (c_b / 2) ^ 2 := by
    have h1 := Real.rpow_le_rpow hδ0.le hδ_cb (by norm_num : (0 : ℝ) ≤ 1 / 100)
    rw [hδ_cb_eq] at h1
    rwa [← Real.rpow_mul (by positivity), show (100 : ℝ) * (1 / 100 : ℝ) = 1 by norm_num,
      Real.rpow_one] at h1
  have hAu_ge100 : 100 ≤ A_u := by
    rw [hAu_eq]
    nlinarith only [(by linarith only [hC_sup, hC_per, hC_sh, hC_frob, hC_res, hC_u1, hL₂] :
      (1 : ℝ) ≤ C_sup + C_per + C_sh + C_frob + C_res + C_u1 + L₂ + 1),
      (by linarith only [inv_pos.mpr hc_b] : (1 : ℝ) ≤ c_b⁻¹ + 1)]
  obtain ⟨hN3, hlogN_gt1, hP'₁_ee, hP'₁_16, hP₁_16, hX_ge4, hP'₁_10, _, hP'₂_sq, hP'₂_p4,
    _, hexpu_le_P'₁, hexpu_P₁_100, hexpu_P₁_14, hP₁_exp, hP'₂_sq_exp, hLN_34_ge_expu,
    hLN_div_expu, hδ_pow_u, hT_half, hT_ge1, hT_exp⟩ :=
    caseB_hierarchy_core hLLN_eq hLN_eq hu_eq hδ0 hLLN' hP'₁' h12 hP2' hP1_p2 hXlo hXhi
      (by linarith only [hAu_ge100]) (by omega) hu_ge100 hu_exp
  rw [← hT_eq] at hT_half hT_ge1 hT_exp
  have hL_N_pos : 0 < L_N := by linarith only [hlogN_gt1]
  have hP₁_pos : 0 < P₁ := by linarith only [hP₁_16]
  have hLN1 : (1 : ℝ) ≤ L_N ^ (1 / 4 : ℝ) := Real.one_le_rpow hlogN_gt1.le (by norm_num)
  have hAu_bnd : ∀ {x y : ℝ}, 0 ≤ x → x ≤ C_sup + C_per + C_sh + C_frob + C_res + C_u1 + L₂ + 1 →
      0 ≤ y → y ≤ c_b⁻¹ + 1 → 100 * x * y ≤ A_u := fun {x y} hx hxb hy hyb ↦ by
    rw [hAu_eq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hxb (by norm_num)) hyb hy
      (mul_nonneg (by norm_num) (hx.trans hxb))
  have hQ_sq_le_u : (Q : ℝ) ^ 2 ≤ u ^ (20 * C₂) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg Q)
      ((hQ_eq ▸ Nat.floor_le (by positivity)).trans (hδ_pow_u C₂)) 2).trans_eq
      (by rw [← pow_mul]; ring_nf)
  have hQfac_le : (Q.factorial : ℝ) ≤ P'₁ ^ (1 / 10 : ℝ) := by
    have h10Q2 := hu_exp 10 (20 * C₂) (by norm_num) (by linarith only [hAu_ge100]) (by omega)
    have hpow_eq :
        Real.exp ((1 / 10 : ℝ) * Real.exp u) = (Real.exp (Real.exp u)) ^ (1 / 10 : ℝ) := by
      symm; rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
    calc (Q.factorial : ℝ) ≤ Real.exp ((Q : ℝ) ^ 2) := factorial_le_exp_sq Q
      _ ≤ Real.exp ((1 / 10 : ℝ) * Real.exp u) :=
          Real.exp_le_exp.mpr (by linarith only [hQ_sq_le_u, h10Q2])
      _ = (Real.exp (Real.exp u)) ^ (1 / 10 : ℝ) := hpow_eq
      _ ≤ P'₁ ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le hP'₁' (by norm_num)
  have hQfac_lt : (Q.factorial : ℝ) < P'₁ :=
    hQfac_le.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by linarith only [hP'₁_16])
      (by norm_num : (1 / 10 : ℝ) < 1) |>.trans_eq (Real.rpow_one P'₁))
  have hQfac_P₁ : (Q.factorial : ℝ) ≤ P₁ ^ (1 / 100 : ℝ) :=
    (hQfac_le.trans (Real.rpow_le_rpow (by positivity) hP'₁_10 (by norm_num))).trans_eq
      (by rw [← Real.rpow_mul hP₁_pos.le]; norm_num)
  have hQ_exp : (Q.factorial : ℝ) ≤ Real.exp (L_N ^ (1 / 4 : ℝ)) :=
    (hQfac_P₁.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hP₁_16])
      (by norm_num : (1 / 100 : ℝ) ≤ 1)).trans_eq (Real.rpow_one P₁))).trans hP₁_exp
  have hX'_ge : (1 / 2 : ℝ) * P₁ ^ (98 / 100 : ℝ) ≤ (X' : ℝ) ∧ 1 ≤ X' := by
    have hδ5 : δ ^ (-5 : ℝ) ≤ P₁ ^ (1 / 100 : ℝ) := by
      have hu50 : u ^ 50 ≤ Real.exp u := by
        simpa only [one_mul] using
          hu_exp 1 50 (by norm_num) (by linarith only [hAu_ge100]) hMu_50
      exact (delta_rpow_neg_le_u hδ0 hδ1 hδ_pow_u (m := 5) (by norm_num)).trans
        (hu50.trans hexpu_P₁_100)
    have hprod_le : δ ^ (-5 : ℝ) * (Q.factorial : ℝ) ≤ P₁ ^ (2 / 100 : ℝ) :=
      (mul_le_mul hδ5 hQfac_P₁ (by positivity) (by positivity)).trans_eq
        (by rw [← Real.rpow_add hP₁_pos]; norm_num)
    have hratio_ge : P₁ ^ (98 / 100 : ℝ) ≤ δ ^ 5 * X / (Q.factorial : ℝ) := by
      have hfac_pos : (0 : ℝ) < Q.factorial := Nat.cast_pos.mpr (Nat.factorial_pos Q)
      rw [show δ ^ 5 * X / (Q.factorial : ℝ) = X / (δ ^ (-5 : ℝ) * (Q.factorial : ℝ)) by
        rw [Real.rpow_neg hδ0.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp [hδ0.ne', hfac_pos.ne'], le_div_iff₀ (by positivity)]
      calc P₁ ^ (98 / 100 : ℝ) * (δ ^ (-5 : ℝ) * (Q.factorial : ℝ))
          ≤ P₁ ^ (98 / 100 : ℝ) * P₁ ^ (2 / 100 : ℝ) := by gcongr
        _ = P₁ := by rw [← Real.rpow_add hP₁_pos]; norm_num
        _ ≤ X := hXlo
    have hP98_ge2 : (2 : ℝ) ≤ P₁ ^ (98 / 100 : ℝ) :=
      (by norm_num : (2 : ℝ) ≤ 4).trans <|
        ((by rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
          show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] :
          (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ)) ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by norm_num : (1 / 2 : ℝ) ≤ 98 / 100)).trans
          (Real.rpow_le_rpow (by norm_num) hP₁_16 (by norm_num))
    exact ⟨by linarith only [hP98_ge2, hratio_ge,
      sub_lt_iff_lt_add.mpr (hX'_eq ▸ Nat.lt_floor_add_one (δ ^ 5 * X / (Q.factorial : ℝ)))],
      hX'_eq ▸ Nat.le_floor (by linarith only [hP98_ge2, hratio_ge])⟩
  have hQfac_X'_le : (Q.factorial : ℝ) * (X' : ℝ) ≤ δ ^ 5 * X := by
    have hfl : (X' : ℝ) ≤ δ ^ 5 * X / (Q.factorial : ℝ) := hX'_eq ▸ Nat.floor_le (by positivity)
    exact (mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg _)).trans_eq
      (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_pos Q).ne'))
  have hHmid_ge_half : (1 / 2 : ℝ) * P₁ ^ (1 / 4 : ℝ) ≤ (H_mid : ℝ) ∧ 1 ≤ H_mid := by
    have h2 : (2 : ℝ) ≤ P₁ ^ (1 / 4 : ℝ) :=
      (by rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] :
        (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ)) ▸ Real.rpow_le_rpow (by norm_num) hP₁_16 (by norm_num)
    exact ⟨by linarith only [h2,
      sub_lt_iff_lt_add.mpr (hHmid_eq ▸ Nat.lt_floor_add_one (P₁ ^ (1 / 4 : ℝ)))],
      hHmid_eq ▸ Nat.le_floor (by linarith only [h2])⟩
  have hMout_ge1 : 1 ≤ M_out := hMout_eq ▸ Nat.floor_pos.mpr (by
    rw [Real.rpow_neg hδ0.le, ← Real.inv_rpow hδ0.le]
    exact Real.one_le_rpow ((one_le_inv₀ hδ0).mpr hδ1) (Nat.cast_nonneg _))
  have hu10_eq : u ^ 10 = LL_N := by
    rw [hu_eq, ← Real.rpow_natCast, ← Real.rpow_mul (hLLN_eq ▸ Real.log_pos hlogN_gt1).le]
    norm_num
  have hCq_ge : 136 * L₂ ≤ (C_q : ℝ) := by
    have h1 : 136 * L₂ ≤ (⌈136 * L₂⌉₊ : ℝ) := Nat.le_ceil _
    rw [hCq_eq]; push_cast; linarith only [h1]
  have hML_ge : 850 * L₂ ≤ (M_L : ℝ) := hML_eq ▸ Nat.le_ceil _
  have hME_ge : 8 + 986 * L₂ ≤ (M_E : ℝ) := by
    have h1 : 986 * L₂ ≤ (⌈986 * L₂⌉₊ : ℝ) := Nat.le_ceil _
    rw [hME_eq]; push_cast; linarith only [h1]
  obtain ⟨h5_bd, h6_bd, h7_bd, h8_bd, h9_bd, h11_bd⟩ :=
    caseB_thresholds_steps1to6 hC_per hC_sup hc_b hC_sh hC_frob hC_res hC_u1 hL₂ hLN_eq hlogN_gt1
      hLN1 hδ0 hδ_1000 hP'₁_ee h12 hP₁_16 hXlo hXhi hP2' hP'₂_sq hP'₂_sq_exp hexpu_P₁_14 hP₁_exp
      hLN_div_expu hδ_pow_u hu_exp hMu_20 hMu_50 hAu_bnd hlam1 hlamX' hQ_sq_le_u hQfac_P₁
      hQ_exp hT_ge1 (hT_eq ▸ Nat.floor_le (by positivity)) hT_exp hX'_ge.2 hX'_ge.1
      (hX'_eq ▸ Nat.floor_le (by positivity)) hper_le
  obtain ⟨h64k2, hkδ16, hswap_bd, hδ6_ic, hres5_bd, hM_dioph, hY₁_props, hrpow_8, hrpow_50_inv,
      hresE_bd, hq_step11⟩ :=
    caseB_thresholds_steps7to11 hC_per hC_sup hC_sh hC_frob hC_res hC_u1 hc_b hL₂ hLN_eq
      hlogN_gt1 (hLLN_eq ▸ Real.exp_log hL_N_pos) hu10_eq hLN1 hδ0 hδ_1000 hδ_ic_le hk hk_LL' hk_δ
      hP'₁' hP'₁_ee hP'₁_16 hP'₁_10 h12 h21 hP₁_16 hP1_p2 hP₁_exp hXlo hXhi hP2' hP'₂_p4
      hexpu_le_P'₁ hexpu_P₁_100 hexpu_P₁_14 hLN_34_ge_expu hLN_div_expu hu_ge100 hδ_pow_u hu_exp
      hAu_ge100 hAu_bnd hMu_50 hMu_ML hMu_ME hMu_Cout hCq_ge hCout_eq hMout_eq hML_ge hME_ge
      hlam1 hlamX' hH_le (hQ_eq ▸ Nat.floor_le (by positivity)) hQ_exp hT_ge1 hT_half
      (hT_eq ▸ Nat.floor_le (by positivity)) hT_exp hHmid_ge_half.1 hHmid_ge_half.2
      (hHmid_eq ▸ Nat.floor_le (by positivity))
  exact ⟨hN3, hLN_eq ▸ hlogN_gt1, hP'₁_ee, hP'₁_16, hP₁_16, hX_ge4, by omega, hT_ge1, hX'_ge.2,
    hHmid_ge_half.2, hMout_ge1, hQfac_lt, hQfac_X'_le, h5_bd, h6_bd, hper_le, hδ100_cb, hδ100_q,
    hδ_cop_le, h7_bd, h8_bd, h9_bd, h11_bd, h64k2, hkδ16, hswap_bd, hδ6_ic, hres5_bd, hM_dioph,
    hY₁_props, hrpow_8, hrpow_50_inv, hresE_bd, hq_step11⟩

/-- Unified parameter hierarchy threshold for all steps of the Case `\label{eq304b}` reduction. -/
theorem caseB_thresholds (C_per B_per C_sup c_b : ℝ)
    (hC_per : 0 < C_per) (hB_per : 1 ≤ B_per) (hC_sup : 0 < C_sup) (hc_b : 0 < c_b)
    (C₂ : ℕ) (hC₂ : 1 ≤ C₂) (C_sh C_frob δ_cop L₂ C_res C_u1 δ_ic : ℝ)
    (hC_sh : 0 < C_sh) (hC_frob : 0 < C_frob) (hδ_cop : 0 < δ_cop)
    (hL₂ : 1 ≤ L₂) (hC_res : 0 < C_res) (hC_u1 : 0 < C_u1) (hδ_ic : 0 < δ_ic) :
    ∃ C_out : ℕ, 1 ≤ C_out ∧ ∃ δ₀ > 0, δ₀ < 1 / 2 ∧
      ∀ {δ : ℝ} {N k lam H : ℕ} {P₁ P₂ P'₁ P'₂ X : ℝ},
        0 < δ → δ ≤ δ₀ → 1 ≤ k → (k : ℝ) ≤ Real.log (Real.log (N : ℝ)) →
        1 / δ ≤ Real.log (Real.log (N : ℝ)) → (k : ℝ) ≤ δ ^ (-10 : ℤ) →
        Real.exp (Real.exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ))) ≤ P'₁ →
        P'₁ < P'₂ → P'₂ < P₁ → P₁ < P₂ → P₂ < Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) →
        P'₂ ^ 10 ≤ P₁ → 1 ≤ lam → (lam : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) →
        P₁ ≤ X → X ≤ P₂ → 1 ≤ H → (H : ℝ) ≤ P₁ ^ (1 / 8 : ℝ) →
        let Q : ℕ := ⌊δ ^ (-(C₂ : ℝ))⌋₊
        let T_step : ℕ := ⌊P₁ ^ (1 / 2 : ℝ)⌋₊
        let X' : ℕ := ⌊δ ^ 5 * X / (Q.factorial : ℝ)⌋₊
        let H_mid : ℕ := ⌊P₁ ^ (1 / 4 : ℝ)⌋₊
        let M_out : ℕ := ⌊δ ^ (-(C_out : ℝ))⌋₊
        3 ≤ N ∧ 1 < Real.log (N : ℝ) ∧ Real.exp (Real.exp 1) ≤ P'₁ ∧ 16 ≤ P'₁ ∧ 16 ≤ P₁ ∧
          4 ≤ X ∧ 2 ≤ Q ∧ 1 ≤ T_step ∧ 1 ≤ X' ∧ 1 ≤ H_mid ∧ 1 ≤ M_out ∧
          (Q.factorial : ℝ) < P'₁ ∧ (Q.factorial : ℝ) * (X' : ℝ) ≤ δ ^ 5 * X ∧
          (C_sup * (Q : ℝ) ^ 2) *
              (2 * ((Q.factorial : ℝ) * P'₂ ^ 2 * (T_step : ℝ)) /
                ((dyadicInterval X).card : ℝ)) ≤ (c_b / 4) * δ ^ 2 ∧
          δ ^ (-(1 / 100 : ℝ)) *
              (C_sh * (1 + Real.log (((Q.factorial * lam : ℕ) : ℝ) * P'₂ ^ 2 * (T_step : ℝ))) /
                Real.log (N : ℝ)) ≤ (c_b / 4) * δ ^ 2 ∧
          C_per * (Real.log (Q : ℝ)) ^ B_per ≤ δ ^ (-(1 / 100 : ℝ)) ∧
          δ ^ (1 / 100 : ℝ) ≤ (c_b / 2) ^ 2 ∧ δ ^ (1 / 100 : ℝ) ≤ 1 / 4 ∧ δ ≤ δ_cop ∧
          4 * δ ^ 5 * (C_per * (Real.log (Q : ℝ)) ^ B_per) ≤ (1 / 4 : ℝ) * δ ^ (403 / 100 : ℝ) ∧
          δ ^ (-(1 / 100 : ℝ)) * (C_frob * ((1 + Real.log (P'₂ ^ 2) +
              Real.log (((lam * Q.factorial : ℕ) : ℝ) * P'₂ ^ 2 * (X' : ℝ))) /
                Real.log (N : ℝ) + P'₂ ^ 2 / (X' : ℝ))) ≤ (1 / 8 : ℝ) * δ ^ (403 / 100 : ℝ) ∧
          δ ^ (-(1 / 100 : ℝ)) * (C_sh * (1 + Real.log ((lam : ℝ) * (2 * X) * P'₂ ^ 2)) /
              Real.log (N : ℝ)) ≤ (1 / 8 : ℝ) * δ ^ (403 / 100 : ℝ) ∧
          4 * δ ^ (5 : ℕ) ≤ (1 / 2 : ℝ) * δ ^ (404 / 100 : ℝ) ∧
          (64 : ℝ) * (k : ℝ) ^ 2 ≤ P'₁ ∧ 16 ≤ (k : ℝ) * δ ^ (-(41 / 10 : ℝ)) ∧
          C_sh * (1 + Real.log (((lam * (T_step + 1) * Q.factorial : ℕ) : ℝ) * P'₂ ^ 4)) /
              Real.log (N : ℝ) ≤ δ ^ 5 ∧
          δ ^ 6 / 2 ≤ δ_ic ∧
          C_res * (1 + Real.log (((lam * Q.factorial : ℕ) : ℝ))) / Real.log (N : ℝ) ≤ δ ^ 5 / 2 ∧
          (∀ M : Fin k → ℕ, (∀ r, P'₁ ≤ (M r : ℝ) ∧ (M r : ℝ) < P'₂) →
            ∀ i, ((k : ℝ) ^ k * ∏ r, Real.log (M r : ℝ)) ^ L₂ < (M i : ℝ)) ∧
          (∀ Y₁ : ℝ, P'₁ ≤ Y₁ → Y₁ ≤ P'₂ ^ 2 →
            ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) ≤ Y₁ ^ 2 ∧
            ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) ≤ (T_step : ℝ) ∧
            Real.log ((T_step : ℝ) * Y₁ ^ 2) / Real.log (N : ℝ) ≤
              ((δ ^ 6 / 2) / (k : ℝ)) ^ (50 * L₂) ∧
            (H_mid : ℝ) ≤ ((δ ^ 6 / 2) / (k : ℝ)) ^ (50 * L₂) * ((T_step : ℝ) * Y₁ ^ 2)) ∧
          ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) ≤ δ ^ (-(136 * L₂)) ∧
          δ ^ (850 * L₂) ≤ ((δ ^ 6 / 2) / (k : ℝ)) ^ (50 * L₂) ∧
          C_res * (1 + Real.log (((lam * Q.factorial : ℕ) : ℝ))) / Real.log (N : ℝ) ≤
            (1 / 2 : ℝ) * δ ^ (7 + 986 * L₂) ∧
          (∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) →
            Q + q ≤ M_out ∧
            (H : ℝ) * ((lam * M_out.factorial : ℕ) : ℝ) <
              (H_mid : ℝ) * ((lam * (Q.factorial * q) : ℕ) : ℝ) ∧
            ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ) < (N : ℝ) / 2 ∧
            Real.sqrt (C_u1 * (Real.log ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ) /
                  Real.log (N : ℝ) +
                ((H * (lam * M_out.factorial) : ℕ) : ℝ) /
                  ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ))) ≤
              (1 / 2 : ℝ) * δ ^ (4 + 493 * L₂)) := by
  let C_q : ℕ := ⌈136 * L₂⌉₊ + 1
  let C_out : ℕ := max C₂ C_q + 1
  let M_L : ℕ := ⌈850 * L₂⌉₊
  let M_E : ℕ := 8 + ⌈986 * L₂⌉₊
  let A_u : ℝ := 100 * (C_sup + C_per + C_sh + C_frob + C_res + C_u1 + L₂ + 1) * (c_b⁻¹ + 1)
  let M_u : ℕ := max (max (20 * C₂ + 20) (max 50 (10 * M_L))) (max (10 * M_E) (20 * C_out))
  obtain ⟨δ_u, _, hu_main⟩ := caseB_u_threshold A_u (by dsimp [A_u]; positivity) M_u
  obtain ⟨δ_logQ, _, hlogQ_main⟩ := caseB_logQ_bound C_per B_per hC_per hB_per C₂ hC₂
  obtain ⟨δ_q, _, hδ_q_1000, hquarter_main⟩ := caseB_quarter_threshold
  let δ_cb : ℝ := ((c_b / 2) ^ 2) ^ (100 : ℝ)
  let δ₀ : ℝ := min (min (min δ_q δ_cop) δ_ic) (min (min δ_logQ δ_cb) δ_u)
  refine ⟨C_out, by omega, δ₀, by dsimp [δ₀, δ_cb]; positivity,
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt
      ((min_le_left _ _).trans_lt (hδ_q_1000.trans_lt (by norm_num)))), ?_⟩
  intro δ N k lam H P₁ P₂ P'₁ P'₂ X hδ0 hδ hk hk_LL hLLN hk_δ hP'₁ h12 h21 hP₁P₂ hP2
    hP1_p2 hlam1 hlamX hXlo hXhi hH1 hH_le Q T_step X' H_mid M_out
  exact caseB_thresholds_core hC_per hC_sup hc_b hC_sh hC_frob hL₂ hC_res hC_u1 rfl rfl rfl rfl
    rfl (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))
    hδ_q_1000 rfl le_rfl (fun {δ N} h0 h1 h2 ↦ hu_main h0 h1 h2)
    (fun {δ} h0 h1 h2 ↦ hlogQ_main h0 h1 h2) (fun {δ} h0 h1 ↦ hquarter_main h0 h1)
    hδ0 hδ hk hk_LL hLLN hk_δ hP'₁ h12 h21 hP₁P₂ hP2 hP1_p2 hlam1 hlamX hXlo hXhi hH1 hH_le
    rfl rfl rfl rfl rfl rfl rfl rfl

end Papers.arxiv_2511_09365
