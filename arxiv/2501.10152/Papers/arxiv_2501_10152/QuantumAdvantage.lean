module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, Joonwoo Bae, "Quantum Advantage in Locally Differentially Private Hypothesis Testing",
   arXiv:2501.10152 (v1), https://arxiv.org/abs/2501.10152. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10152.AsymptoticAdvantage

/-!
# Main Quantum Advantage Theorem for Locally Differentially Private Hypothesis Testing

Finite-`ε` and finite-`η` strict quantum advantage over optimal classical locally differentially
private (LDP) mechanisms in both symmetric and asymmetric hypothesis testing, corresponding to
Theorem 1 of Nam, Park, Lee, and Bae (`arXiv:2501.10152v4`).

## Main declarations

- `Papers.arxiv_2501_10152.quantum_advantage_symm_and_asymm`:
  when `v = 4` or `v = 9`, there exist `ε₀ > 0` and `η₀ < 1` such that for all `ε ∈ (0, ε₀]` and
  `η ∈ [η₀, 1]`, both `S^η_C(v, ε) < S^η_Q(v, ε)` and `A^η_C(v, ε) < A^η_Q(v, ε)`.
- `Papers.arxiv_2501_10152.quantum_advantage_symm_one`:
  when `η = 1` and `3 ≤ v ≤ 9`, there exists `ε₁ > 0` such that for all `ε ∈ (0, ε₁]`,
  `S^1_C(v, ε) < S^1_Q(v, ε)`.
- `Papers.arxiv_2501_10152.quantum_advantage_main`:
  combined statement of Theorem 1.

## Source correspondence

- `draft.tex`, Section `\label{sec:main}`, Theorem `\label{thm:main}`
  (`arXiv:2501.10152v4`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2501_10152

section MainTheorem

private lemma exp_bounds_small {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    Real.exp ε ≤ 100 / 99 ∧
      Real.exp (ε / 2) ≤ 200 / 199 ∧
      199 / 200 ≤ Real.exp (-(ε / 2)) ∧
      Real.sinh (ε / 2) ≤ 1 / 199 ∧
      (399 / 400) * (Real.exp (ε / 2) - 1) ≤ Real.sinh (ε / 2) ∧
      Real.exp ε - 1 = 2 * Real.sinh (ε / 2) * Real.exp (ε / 2) := by
  have h1 : Real.exp ε ≤ 100 / 99 := by
    have hneg : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
    rw [Real.exp_neg] at hneg
    have hinv : Real.exp ε ≤ (1 - ε)⁻¹ := by
      have := inv_anti₀ (by linarith : 0 < 1 - ε) hneg
      rwa [inv_inv] at this
    have hbound : (1 - ε)⁻¹ ≤ 100 / 99 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 99 / 100) (by linarith : 99 / 100 ≤ 1 - ε)
      linarith
    exact hinv.trans hbound
  have h2 : Real.exp (ε / 2) ≤ 200 / 199 := by
    have hneg : 1 - ε / 2 ≤ Real.exp (-(ε / 2)) := by
      linarith [Real.add_one_le_exp (-(ε / 2))]
    rw [Real.exp_neg] at hneg
    have hinv : Real.exp (ε / 2) ≤ (1 - ε / 2)⁻¹ := by
      have := inv_anti₀ (by linarith : 0 < 1 - ε / 2) hneg
      rwa [inv_inv] at this
    have hbound : (1 - ε / 2)⁻¹ ≤ 200 / 199 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 199 / 200) (by linarith : 199 / 200 ≤ 1 - ε / 2)
      linarith
    exact hinv.trans hbound
  have h3 : 199 / 200 ≤ Real.exp (-(ε / 2)) := by
    linarith [Real.add_one_le_exp (-(ε / 2))]
  have h4 : Real.sinh (ε / 2) ≤ 1 / 199 := by
    have hsum : 2 ≤ Real.exp (ε / 2) + Real.exp (-(ε / 2)) := by
      linarith [Real.add_one_le_exp (ε / 2), Real.add_one_le_exp (-(ε / 2))]
    rw [Real.sinh_eq]
    linarith
  have h5 : (399 / 400) * (Real.exp (ε / 2) - 1) ≤ Real.sinh (ε / 2) := by
    have hprod : Real.exp (ε / 2) * Real.exp (-(ε / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hfac : 2 * Real.sinh (ε / 2) =
        (Real.exp (ε / 2) - 1) * (1 + Real.exp (-(ε / 2))) := by
      rw [Real.sinh_eq]; linarith
    have he_nn : 0 ≤ Real.exp (ε / 2) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
    nlinarith
  have h6 : Real.exp ε - 1 = 2 * Real.sinh (ε / 2) * Real.exp (ε / 2) := by
    have hprod : Real.exp (ε / 2) * Real.exp (-(ε / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsq : Real.exp (ε / 2) * Real.exp (ε / 2) = Real.exp ε := by
      rw [← Real.exp_add, add_halves]
    rw [Real.sinh_eq]; linarith
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private lemma one_sub_depolarizedOverlapG_sic_lb {d : ℕ} (hd : 2 ≤ d) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (d : ℝ) ^ 2 * δ ^ 2 / (2 * ((d : ℝ) + 1) * (2 + ((d : ℝ) - 2) * δ)) ≤
      1 - depolarizedOverlapG (1 / ((d : ℝ) + 1)) d (1 - δ) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have ha : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  have hb : 0 ≤ 1 + ((d : ℝ) - 1) * δ := by
    have : 0 ≤ ((d : ℝ) - 1) * δ := mul_nonneg (by linarith) hδ0
    linarith
  set rad := Real.sqrt ((1 - δ) * (1 + ((d : ℝ) - 1) * δ))
  have hrad_nn : 0 ≤ rad := Real.sqrt_nonneg _
  have hrad_sq : rad ^ 2 = (1 - δ) * (1 + ((d : ℝ) - 1) * δ) := Real.sq_sqrt (mul_nonneg ha hb)
  have ham : 2 * rad ≤ 2 + ((d : ℝ) - 2) * δ := by
    dsimp only [rad]
    rw [Real.sqrt_mul ha]
    have hsqa : Real.sqrt (1 - δ) ^ 2 = 1 - δ := Real.sq_sqrt ha
    have hsqb : Real.sqrt (1 + ((d : ℝ) - 1) * δ) ^ 2 = 1 + ((d : ℝ) - 1) * δ := Real.sq_sqrt hb
    nlinarith [sq_nonneg (Real.sqrt (1 - δ) - Real.sqrt (1 + ((d : ℝ) - 1) * δ))]
  have hden_pos : 0 < 2 + ((d : ℝ) - 2) * δ + 2 * rad := by nlinarith
  have hden_le : 2 + ((d : ℝ) - 2) * δ + 2 * rad ≤ 2 * (2 + ((d : ℝ) - 2) * δ) := by linarith
  have hlin_pos : 0 < 2 + ((d : ℝ) - 2) * δ := by nlinarith
  have hprod_id : (1 - δ) * ((d : ℝ) - ((d : ℝ) - 1) * (1 - δ)) =
      (1 - δ) * (1 + ((d : ℝ) - 1) * δ) := by ring
  have h1_sub : 1 - depolarizedOverlapG (1 / ((d : ℝ) + 1)) d (1 - δ) =
      (d : ℝ) ^ 2 * δ ^ 2 / (((d : ℝ) + 1) * (2 + ((d : ℝ) - 2) * δ + 2 * rad)) := by
    rw [depolarizedOverlapG_def, hprod_id]
    change 1 - (1 / ((d : ℝ) + 1) + (1 - 1 / ((d : ℝ) + 1)) / (d : ℝ) *
      (((d : ℝ) - 2) * (1 - δ) + 2 * rad)) = _
    have hrat : (2 + ((d : ℝ) - 2) * δ - 2 * rad) * (2 + ((d : ℝ) - 2) * δ + 2 * rad) =
        (d : ℝ) ^ 2 * δ ^ 2 := by
      calc (2 + ((d : ℝ) - 2) * δ - 2 * rad) * (2 + ((d : ℝ) - 2) * δ + 2 * rad)
          = (2 + ((d : ℝ) - 2) * δ) ^ 2 - 4 * rad ^ 2 := by ring
        _ = (2 + ((d : ℝ) - 2) * δ) ^ 2 - 4 * ((1 - δ) * (1 + ((d : ℝ) - 1) * δ)) := by
            rw [hrad_sq]
        _ = (d : ℝ) ^ 2 * δ ^ 2 := by ring
    field_simp [hd_pos.ne', hd1_pos.ne', hden_pos.ne']
    nlinarith
  rw [h1_sub]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  nlinarith

private lemma sic_delta_bounds {d : ℕ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    let δ₀ := 1 - minDepolarizingParam d (1 / ((d : ℝ) + 1)) ε
    let k := Real.sqrt (1 - 1 / ((d : ℝ) + 1))
    0 < δ₀ ∧ δ₀ ≤ 2 / 199 ∧
      2 * Real.sinh (ε / 2) / ((d : ℝ) * k + 2 / 199) ≤ δ₀ ∧
      k < (if d = 2 then 82 / 100 else 87 / 100) := by
  intro δ₀ k
  have hd_lo : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hd_hi : (d : ℝ) ≤ 3 := by exact_mod_cast hd3
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  set c := 1 / ((d : ℝ) + 1)
  have hc_lt1 : c < 1 := by dsimp only [c]; rw [div_lt_one hd1_pos]; linarith
  have hk_sq : k ^ 2 = (d : ℝ) / ((d : ℝ) + 1) := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hc_lt1.le)]
    dsimp only [c]; field_simp [hd1_pos.ne']; ring
  have hk_gt_half : 1 / 2 < k := by
    have hsq : (1 / 2 : ℝ) ^ 2 < k ^ 2 := by
      rw [hk_sq, lt_div_iff₀ hd1_pos]; nlinarith
    nlinarith [Real.sqrt_nonneg (1 - c)]
  have hk_lt_one : k < 1 := by
    have hsq : k ^ 2 < 1 := by rw [hk_sq, div_lt_one hd1_pos]; linarith
    nlinarith [Real.sqrt_nonneg (1 - c)]
  have hk_ub : k < (if d = 2 then 82 / 100 else 87 / 100) := by
    rcases (by omega : d = 2 ∨ d = 3) with rfl | rfl
    · simp only [↓reduceIte]
      have hsq : k ^ 2 < (82 / 100 : ℝ) ^ 2 := by rw [hk_sq]; norm_num
      nlinarith [Real.sqrt_nonneg (1 - c)]
    · have hne : (3 : ℕ) ≠ 2 := by decide
      simp only [hne, ↓reduceIte]
      have hsq : k ^ 2 < (87 / 100 : ℝ) ^ 2 := by rw [hk_sq]; norm_num
      nlinarith [Real.sqrt_nonneg (1 - c)]
  have hs_pos : 0 < Real.sinh (ε / 2) := by
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -(ε / 2) < ε / 2)]
  have hs_ub : Real.sinh (ε / 2) ≤ 1 / 199 := (exp_bounds_small hε0 hε1).2.2.2.1
  set s := Real.sinh (ε / 2)
  set R := Real.sqrt (s ^ 2 + k ^ 2)
  have hR_sq : R ^ 2 = s ^ 2 + k ^ 2 := Real.sq_sqrt (by positivity)
  have hk_le_R : k ≤ R := by
    calc k = Real.sqrt (k ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ R := Real.sqrt_le_sqrt (by linarith [sq_nonneg s])
  have hs_le_R : s ≤ R := by
    calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs_pos.le).symm
      _ ≤ R := Real.sqrt_le_sqrt (by linarith [sq_nonneg k])
  have hR_le : R ≤ k + s := by
    have hsq : R ^ 2 ≤ (k + s) ^ 2 := by rw [hR_sq]; nlinarith
    nlinarith [Real.sqrt_nonneg (s ^ 2 + k ^ 2)]
  have hD_pos : 0 < (d : ℝ) * R - ((d : ℝ) - 2) * s := by nlinarith
  have hD_ge : 1 < (d : ℝ) * R - ((d : ℝ) - 2) * s := by nlinarith
  have hD_le : (d : ℝ) * R - ((d : ℝ) - 2) * s ≤ (d : ℝ) * k + 2 / 199 := by nlinarith
  have hδ_eq : δ₀ = 2 * s / ((d : ℝ) * R - ((d : ℝ) - 2) * s) := by
    have hmin_eq : minDepolarizingParam d c ε =
        (d : ℝ) * (R - s) / ((d : ℝ) * R - ((d : ℝ) - 2) * s) := by
      rw [minDepolarizingParam_def, qldpRootMinus_def]
      have hsqrt_rad : Real.sqrt (1 + (1 - c) / s ^ 2) = R / s := by
        have heq : 1 + (1 - c) / s ^ 2 = (s ^ 2 + k ^ 2) / s ^ 2 := by
          rw [Real.sq_sqrt (sub_nonneg.mpr hc_lt1.le)]; field_simp [hs_pos.ne']
        rw [heq, Real.sqrt_div (by positivity), Real.sqrt_sq hs_pos.le]
      change (d : ℝ) * ((1 - Real.sqrt (1 + (1 - c) / s ^ 2)) / 2) /
        ((d : ℝ) * ((1 - Real.sqrt (1 + (1 - c) / s ^ 2)) / 2) - 1) = _
      rw [hsqrt_rad]
      have hden_ne : (d : ℝ) * ((1 - R / s) / 2) - 1 ≠ 0 := by
        have : (d : ℝ) * ((1 - R / s) / 2) - 1 =
            -((d : ℝ) * R - ((d : ℝ) - 2) * s) / (2 * s) := by
          field_simp [hs_pos.ne']; ring
        rw [this]; exact div_ne_zero (neg_ne_zero.mpr hD_pos.ne') (by positivity)
      rw [div_eq_div_iff hden_ne hD_pos.ne']
      field_simp [hs_pos.ne']
      ring
    dsimp only [δ₀]; rw [hmin_eq, one_sub_div hD_pos.ne']; congr 1; ring
  refine ⟨?_, ?_, ?_, hk_ub⟩
  · rw [hδ_eq]; positivity
  · rw [hδ_eq, div_le_div_iff₀ hD_pos (by norm_num)]; nlinarith
  · rw [hδ_eq]
    exact div_le_div_of_nonneg_left (by positivity) hD_pos hD_le

private lemma symm_gap_pure_real {d v η δ k e_half : ℝ}
    (hk0 : 0 ≤ k) (he_pos : 0 < e_half) (hδ0 : 0 < δ) (hδ_ub : δ ≤ 2 / 199)
    (hδ_lb : η * (2 * ((399 / 400) * e_half) / (d * k + 2 / 199)) ≤ δ)
    (hcase : (d = 2 ∧ 3 ≤ v ∧ v ≤ 4 ∧ 19 / 20 ≤ η ∧ η ≤ 1 ∧ k < 82 / 100) ∨
      (d = 3 ∧ v = 9 ∧ 19 / 20 ≤ η ∧ η ≤ 1 ∧ k < 87 / 100) ∨
      (d = 3 ∧ 5 ≤ v ∧ v ≤ 9 ∧ η = 1 ∧ k < 87 / 100)) :
    ((v + η ^ 2 - 1) / (4 * (v - 1))) * e_half ^ 2 <
      d ^ 2 * δ ^ 2 / (2 * (d + 1) * (2 + (d - 2) * δ)) := by
  have hd_ge2 : 2 ≤ d := by
    rcases hcase with h | h | h <;> linarith [h.1]
  have hη_ge : 19 / 20 ≤ η := by
    rcases hcase with h | h | h
    · exact h.2.2.2.1
    · exact h.2.2.1
    · linarith [h.2.2.2.1]
  have hdk_pos : 0 < d * k + 2 / 199 := by positivity
  have hden_pos : 0 < 2 * (d + 1) * (2 + (d - 2) * δ) := by
    have : 0 ≤ (d - 2) * δ := mul_nonneg (by linarith) hδ0.le
    positivity
  have hden_ub : 2 * (d + 1) * (2 + (d - 2) * δ) ≤
      2 * (d + 1) * (2 + (d - 2) * (2 / 199)) := by
    refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ 2) (by positivity)
    exact mul_le_mul_of_nonneg_left hδ_ub (by linarith)
  set c₀ : ℝ := η * (2 * (399 / 400))
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hδ_lb' : c₀ * e_half / (d * k + 2 / 199) ≤ δ := by
    convert hδ_lb using 1; dsimp only [c₀]; ring
  have hsq_lb : (c₀ * e_half / (d * k + 2 / 199)) ^ 2 ≤ δ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hδ_lb' 2
  have hsq_eq : (c₀ * e_half / (d * k + 2 / 199)) ^ 2 =
      c₀ ^ 2 * e_half ^ 2 / (d * k + 2 / 199) ^ 2 := by
    rw [div_pow, mul_pow]
  have hquot_lb : d ^ 2 * (c₀ ^ 2 * e_half ^ 2 / (d * k + 2 / 199) ^ 2) /
      (2 * (d + 1) * (2 + (d - 2) * (2 / 199))) ≤
      d ^ 2 * δ ^ 2 / (2 * (d + 1) * (2 + (d - 2) * δ)) := by
    refine div_le_div₀ (by positivity) ?_ hden_pos hden_ub
    exact mul_le_mul_of_nonneg_left (hsq_eq ▸ hsq_lb) (sq_nonneg d)
  have hquot_eq : d ^ 2 * (c₀ ^ 2 * e_half ^ 2 / (d * k + 2 / 199) ^ 2) /
      (2 * (d + 1) * (2 + (d - 2) * (2 / 199))) =
      (d ^ 2 * c₀ ^ 2 / ((2 * (d + 1) * (2 + (d - 2) * (2 / 199))) * (d * k + 2 / 199) ^ 2)) *
        e_half ^ 2 := by
    rw [mul_div_assoc', div_div, mul_comm ((d * k + 2 / 199) ^ 2), div_mul_eq_mul_div]
    congr 1; ring
  have he2_pos : 0 < e_half ^ 2 := sq_pos_of_pos he_pos
  rcases hcase with ⟨rfl, hv3, hv4, hη0, hη1, hk⟩ | ⟨rfl, rfl, hη0, hη1, hk⟩ |
      ⟨rfl, hv5, hv9, rfl, hk⟩
  · have hv_frac : (v + η ^ 2 - 1) / (4 * (v - 1)) ≤ 3 / 8 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    have hdk : 2 * k + 2 / 199 < 166 / 100 := by linarith
    have hdk_sq : (2 * k + 2 / 199) ^ 2 < (166 / 100) ^ 2 :=
      pow_lt_pow_left₀ hdk (by positivity) two_ne_zero
    have hD_prod : (2 * ((2 : ℝ) + 1) * (2 + (2 - 2) * (2 / 199))) *
        (2 * k + 2 / 199) ^ 2 < 34 := by linarith
    have hc₀_sq : ((19 / 20 : ℝ) * (2 * (399 / 400))) ^ 2 ≤ c₀ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hη0 (by norm_num)) 2
    have hcoeff_gt : (3 / 8 : ℝ) <
        (2 : ℝ) ^ 2 * c₀ ^ 2 /
          ((2 * (2 + 1) * (2 + (2 - 2) * (2 / 199))) * (2 * k + 2 / 199) ^ 2) := by
      calc (3 / 8 : ℝ) < (2 : ℝ) ^ 2 * ((19 / 20) * (2 * (399 / 400))) ^ 2 / 34 := by norm_num
        _ ≤ (2 : ℝ) ^ 2 * c₀ ^ 2 /
              ((2 * (2 + 1) * (2 + (2 - 2) * (2 / 199))) * (2 * k + 2 / 199) ^ 2) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hc₀_sq (by norm_num))
              (by positivity) hD_prod.le
    calc ((v + η ^ 2 - 1) / (4 * (v - 1))) * e_half ^ 2
        ≤ (3 / 8) * e_half ^ 2 := mul_le_mul_of_nonneg_right hv_frac he2_pos.le
      _ < ((2 : ℝ) ^ 2 * c₀ ^ 2 /
            ((2 * (2 + 1) * (2 + (2 - 2) * (2 / 199))) * (2 * k + 2 / 199) ^ 2)) *
            e_half ^ 2 := mul_lt_mul_of_pos_right hcoeff_gt he2_pos
      _ ≤ (2 : ℝ) ^ 2 * δ ^ 2 / (2 * (2 + 1) * (2 + (2 - 2) * δ)) := by
            rw [← hquot_eq]; exact hquot_lb
  · have hv_frac : ((9 : ℝ) + η ^ 2 - 1) / (4 * (9 - 1)) ≤ 9 / 32 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith
    have hdk : 3 * k + 2 / 199 < 263 / 100 := by linarith
    have hdk_sq : (3 * k + 2 / 199) ^ 2 < (263 / 100) ^ 2 :=
      pow_lt_pow_left₀ hdk (by positivity) two_ne_zero
    have hD_prod : (2 * ((3 : ℝ) + 1) * (2 + (3 - 2) * (2 / 199))) *
        (3 * k + 2 / 199) ^ 2 < 112 := by linarith
    have hc₀_sq : ((19 / 20 : ℝ) * (2 * (399 / 400))) ^ 2 ≤ c₀ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hη0 (by norm_num)) 2
    have hcoeff_gt : (9 / 32 : ℝ) <
        (3 : ℝ) ^ 2 * c₀ ^ 2 /
          ((2 * (3 + 1) * (2 + (3 - 2) * (2 / 199))) * (3 * k + 2 / 199) ^ 2) := by
      calc (9 / 32 : ℝ) < (3 : ℝ) ^ 2 * ((19 / 20) * (2 * (399 / 400))) ^ 2 / 112 := by norm_num
        _ ≤ (3 : ℝ) ^ 2 * c₀ ^ 2 /
              ((2 * (3 + 1) * (2 + (3 - 2) * (2 / 199))) * (3 * k + 2 / 199) ^ 2) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hc₀_sq (by norm_num))
              (by positivity) hD_prod.le
    calc (((9 : ℝ) + η ^ 2 - 1) / (4 * (9 - 1))) * e_half ^ 2
        ≤ (9 / 32) * e_half ^ 2 := mul_le_mul_of_nonneg_right hv_frac he2_pos.le
      _ < ((3 : ℝ) ^ 2 * c₀ ^ 2 /
            ((2 * (3 + 1) * (2 + (3 - 2) * (2 / 199))) * (3 * k + 2 / 199) ^ 2)) *
            e_half ^ 2 := mul_lt_mul_of_pos_right hcoeff_gt he2_pos
      _ ≤ (3 : ℝ) ^ 2 * δ ^ 2 / (2 * (3 + 1) * (2 + (3 - 2) * δ)) := by
            rw [← hquot_eq]; exact hquot_lb
  · have hv_frac : (v + (1 : ℝ) ^ 2 - 1) / (4 * (v - 1)) ≤ 5 / 16 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hdk : 3 * k + 2 / 199 < 263 / 100 := by linarith
    have hdk_sq : (3 * k + 2 / 199) ^ 2 < (263 / 100) ^ 2 :=
      pow_lt_pow_left₀ hdk (by positivity) two_ne_zero
    have hD_prod : (2 * ((3 : ℝ) + 1) * (2 + (3 - 2) * (2 / 199))) *
        (3 * k + 2 / 199) ^ 2 < 112 := by linarith
    have hc₀_val : c₀ = 1 * (2 * (399 / 400)) := rfl
    have hcoeff_gt : (5 / 16 : ℝ) <
        (3 : ℝ) ^ 2 * c₀ ^ 2 /
          ((2 * (3 + 1) * (2 + (3 - 2) * (2 / 199))) * (3 * k + 2 / 199) ^ 2) := by
      rw [hc₀_val]
      calc (5 / 16 : ℝ) < (3 : ℝ) ^ 2 * (1 * (2 * (399 / 400))) ^ 2 / 112 := by norm_num
        _ ≤ (3 : ℝ) ^ 2 * (1 * (2 * (399 / 400))) ^ 2 /
              ((2 * (3 + 1) * (2 + (3 - 2) * (2 / 199))) * (3 * k + 2 / 199) ^ 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hD_prod.le
    calc ((v + (1 : ℝ) ^ 2 - 1) / (4 * (v - 1))) * e_half ^ 2
        ≤ (5 / 16) * e_half ^ 2 := mul_le_mul_of_nonneg_right hv_frac he2_pos.le
      _ < ((3 : ℝ) ^ 2 * c₀ ^ 2 /
            ((2 * (3 + 1) * (2 + (3 - 2) * (2 / 199))) * (3 * k + 2 / 199) ^ 2)) *
            e_half ^ 2 := mul_lt_mul_of_pos_right hcoeff_gt he2_pos
      _ ≤ (3 : ℝ) ^ 2 * δ ^ 2 / (2 * (3 + 1) * (2 + (3 - 2) * δ)) := by
            rw [← hquot_eq]; exact hquot_lb

private lemma asymm_gap_pure_real {d η s δ k : ℝ}
    (hk0 : 0 ≤ k) (hη_pos : 0 < η) (hs_pos : 0 < s) (hδ0 : 0 < δ)
    (hδ_lb : η * (2 * s / (d * k + 2 / 199)) ≤ δ)
    (h1M_le : 1 + (d - 1) * δ ≤ 203 / 199)
    (hcase : (d = 2 ∧ k < 82 / 100) ∨ (d = 3 ∧ k < 87 / 100)) :
    (25 / 49) * η ^ 2 * s ^ 2 < ((d - 1) * δ ^ 2) / (2 * (1 + (d - 1) * δ)) := by
  have hd_ge2 : 2 ≤ d := by rcases hcase with h | h <;> linarith [h.1]
  have hdk_pos : 0 < d * k + 2 / 199 := by positivity
  have h1M_pos : 0 < 1 + (d - 1) * δ := by
    have : 0 ≤ (d - 1) * δ := mul_nonneg (by linarith) hδ0.le
    linarith
  have hsq_lb : (η * (2 * s / (d * k + 2 / 199))) ^ 2 ≤ δ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hδ_lb 2
  have hsq_eq : (η * (2 * s / (d * k + 2 / 199))) ^ 2 =
      4 * η ^ 2 * s ^ 2 / (d * k + 2 / 199) ^ 2 := by
    rw [mul_pow, div_pow]; ring
  have hlb : 2 * (d - 1) * η ^ 2 * s ^ 2 / ((203 / 199) * (d * k + 2 / 199) ^ 2) ≤
      ((d - 1) * δ ^ 2) / (2 * (1 + (d - 1) * δ)) := by
    have hnum_le : 2 * (d - 1) * η ^ 2 * s ^ 2 / (d * k + 2 / 199) ^ 2 ≤
        ((d - 1) * δ ^ 2) / 2 := by
      have hid : 2 * (d - 1) * η ^ 2 * s ^ 2 / (d * k + 2 / 199) ^ 2 =
          ((d - 1) / 2) * (4 * η ^ 2 * s ^ 2 / (d * k + 2 / 199) ^ 2) := by ring
      rw [hid, ← hsq_eq]
      calc ((d - 1) / 2) * (η * (2 * s / (d * k + 2 / 199))) ^ 2
          ≤ ((d - 1) / 2) * δ ^ 2 := mul_le_mul_of_nonneg_left hsq_lb (by linarith)
        _ = ((d - 1) * δ ^ 2) / 2 := by ring
    calc 2 * (d - 1) * η ^ 2 * s ^ 2 / ((203 / 199) * (d * k + 2 / 199) ^ 2)
        = (2 * (d - 1) * η ^ 2 * s ^ 2 / (d * k + 2 / 199) ^ 2) / (203 / 199) := by
          rw [div_div, mul_comm (203 / 199 : ℝ)]
      _ ≤ (((d - 1) * δ ^ 2) / 2) / (1 + (d - 1) * δ) := by
          have hrhs_nn : 0 ≤ ((d - 1) * δ ^ 2) / 2 := by
            have hd1 : 0 ≤ d - 1 := by linarith
            positivity
          exact div_le_div₀ hrhs_nn hnum_le h1M_pos h1M_le
      _ = ((d - 1) * δ ^ 2) / (2 * (1 + (d - 1) * δ)) := by rw [div_div]
  have hηs : 0 < η ^ 2 * s ^ 2 := mul_pos (sq_pos_of_pos hη_pos) (sq_pos_of_pos hs_pos)
  rcases hcase with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
  · have hdk : 2 * k + 2 / 199 < 166 / 100 := by linarith
    have hdk_sq : (2 * k + 2 / 199) ^ 2 < (166 / 100) ^ 2 :=
      pow_lt_pow_left₀ hdk (by positivity) two_ne_zero
    have hD_prod : (203 / 199 : ℝ) * (2 * k + 2 / 199) ^ 2 < 3 := by linarith
    have hcoeff : (25 / 49 : ℝ) <
        2 * ((2 : ℝ) - 1) / ((203 / 199) * (2 * k + 2 / 199) ^ 2) := by
      calc (25 / 49 : ℝ) < 2 * ((2 : ℝ) - 1) / 3 := by norm_num
        _ ≤ 2 * ((2 : ℝ) - 1) / ((203 / 199) * (2 * k + 2 / 199) ^ 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hD_prod.le
    calc (25 / 49 : ℝ) * η ^ 2 * s ^ 2
        = (25 / 49) * (η ^ 2 * s ^ 2) := by ring
      _ < (2 * ((2 : ℝ) - 1) / ((203 / 199) * (2 * k + 2 / 199) ^ 2)) * (η ^ 2 * s ^ 2) :=
          mul_lt_mul_of_pos_right hcoeff hηs
      _ = 2 * ((2 : ℝ) - 1) * η ^ 2 * s ^ 2 / ((203 / 199) * (2 * k + 2 / 199) ^ 2) := by ring
      _ ≤ (((2 : ℝ) - 1) * δ ^ 2) / (2 * (1 + (2 - 1) * δ)) := hlb
  · have hdk : 3 * k + 2 / 199 < 263 / 100 := by linarith
    have hdk_sq : (3 * k + 2 / 199) ^ 2 < (263 / 100) ^ 2 :=
      pow_lt_pow_left₀ hdk (by positivity) two_ne_zero
    have hD_prod : (203 / 199 : ℝ) * (3 * k + 2 / 199) ^ 2 < 71 / 10 := by linarith
    have hcoeff : (25 / 49 : ℝ) <
        2 * ((3 : ℝ) - 1) / ((203 / 199) * (3 * k + 2 / 199) ^ 2) := by
      calc (25 / 49 : ℝ) < 2 * ((3 : ℝ) - 1) / (71 / 10) := by norm_num
        _ ≤ 2 * ((3 : ℝ) - 1) / ((203 / 199) * (3 * k + 2 / 199) ^ 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hD_prod.le
    calc (25 / 49 : ℝ) * η ^ 2 * s ^ 2
        = (25 / 49) * (η ^ 2 * s ^ 2) := by ring
      _ < (2 * ((3 : ℝ) - 1) / ((203 / 199) * (3 * k + 2 / 199) ^ 2)) * (η ^ 2 * s ^ 2) :=
          mul_lt_mul_of_pos_right hcoeff hηs
      _ = 2 * ((3 : ℝ) - 1) * η ^ 2 * s ^ 2 / ((203 / 199) * (3 * k + 2 / 199) ^ 2) := by ring
      _ ≤ (((3 : ℝ) - 1) * δ ^ 2) / (2 * (1 + (3 - 1) * δ)) := hlb

private lemma sup'_ksTerm_le_quarter {v : ℕ} (hv : 1 ≤ v) {ε : ℝ} (hε0 : 0 < ε) :
    (Finset.range (v + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos v)⟩
      (fun j ↦ ksTerm v j ε) ≤ (v : ℝ) / 4 := by
  let hs : (Finset.range (v + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos v)⟩
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  refine Finset.sup'_le hs _ fun j hj ↦ ?_
  have hj_le : j ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [ksTerm_def]
  have hden_ge : (v : ℝ) ≤ (j : ℝ) * Real.exp ε + ((v : ℝ) - j) := by
    nlinarith [Real.one_le_exp hε0.le, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hnum_le : (j : ℝ) * ((v : ℝ) - j) ≤ (v : ℝ) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((j : ℝ) - (v : ℝ) / 2)]
  rw [div_le_div_iff₀ (hv_pos.trans_le hden_ge) (by norm_num)]
  nlinarith

private lemma quantum_advantage_sq_aux {d : ℕ} (hd : d = 2 ∨ d = 3) {ε η : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) (hη0 : 19 / 20 ≤ η) (hη1 : η ≤ 1)
    {ψ : Fin (d ^ 2) → EuclideanSpace ℂ (Fin d)} (hψ : IsSICStates d ψ) :
    classicalSymmPUT (d ^ 2) η ε < quantumSymmPUT (d ^ 2) η ε ∧
      classicalAsymmPUT (d ^ 2) η ε < quantumAsymmPUT (d ^ 2) η ε := by
  have hd2 : 2 ≤ d := by omega
  have hd3 : d ≤ 3 := by omega
  have hv : 2 ≤ d ^ 2 := by nlinarith
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hd3_cast : (d : ℝ) ≤ 3 := by exact_mod_cast hd3
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hη_pos : 0 < η := by linarith
  have hq_qldp : IsQLDP ε (proposedQLDPMech ψ ε) :=
    isQLDP_proposedQLDPMech hv hd2 hε0 hψ.isSICSubset
  have hexp := exp_bounds_small hε0 hε1
  have hδb := sic_delta_bounds hd2 hd3 hε0 hε1
  set δ₀ := 1 - minDepolarizingParam d (1 / ((d : ℝ) + 1)) ε
  set k := Real.sqrt (1 - 1 / ((d : ℝ) + 1))
  set δ := η * δ₀
  have h1c_nn : 0 ≤ 1 - 1 / ((d : ℝ) + 1) := by
    rw [sub_nonneg, div_le_one hd1_pos]; linarith
  have hk_nn : 0 ≤ k := Real.sqrt_nonneg _
  have hδ0_pos : 0 < δ₀ := hδb.1
  have hδ0_le : δ₀ ≤ 2 / 199 := hδb.2.1
  have hδ_pos : 0 < δ := mul_pos hη_pos hδ0_pos
  have hδ_le : δ ≤ 2 / 199 := by nlinarith
  have hδ_le1 : δ ≤ 1 := by linarith
  have hμη_eq : 1 - η + minDepolarizingParam d (1 / ((d : ℝ) + 1)) ε * η = 1 - δ := by
    dsimp only [δ, δ₀]; ring
  have hs_pos : 0 < Real.sinh (ε / 2) := by
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -(ε / 2) < ε / 2)]
  have he_half_pos : 0 < Real.exp (ε / 2) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (half_pos hε0))
  have hδ_lb : η * (2 * ((399 / 400) * (Real.exp (ε / 2) - 1)) /
      ((d : ℝ) * k + 2 / 199)) ≤ δ := by
    dsimp only [δ]
    refine mul_le_mul_of_nonneg_left ?_ hη_pos.le
    calc 2 * ((399 / 400 : ℝ) * (Real.exp (ε / 2) - 1)) / ((d : ℝ) * k + 2 / 199)
        ≤ 2 * Real.sinh (ε / 2) / ((d : ℝ) * k + 2 / 199) :=
          div_le_div_of_nonneg_right (by linarith [hexp.2.2.2.2.1]) (by positivity)
      _ ≤ δ₀ := hδb.2.2.1
  refine ⟨?_, ?_⟩
  · have hC_ub := classicalSymmPUT_le_upperBound (v := d ^ 2) hv hη_pos hη1 hε0
    have hQ_lb := quantumSymmUtility_le_PUT hv hd2 hη_pos.le hη1 hε0.le hq_qldp
    suffices hstrict : classicalSymmUpperBound (d ^ 2) η ε <
        quantumSymmUtility (d ^ 2) η (proposedQLDPMech ψ ε) by
      exact hC_ub.trans_lt (hstrict.trans_le hQ_lb)
    rw [quantumSymmUtility_proposedQLDPMech_sq hd2 hε0 hη_pos hη1 hψ, hμη_eq,
      classicalSymmUpperBound_eq_ksTerm hv η ε]
    have hG_pos : 0 < depolarizedOverlapG (1 / ((d : ℝ) + 1)) d (1 - δ) := by
      rw [depolarizedOverlapG_def]
      have hd2_nn : 0 ≤ (d : ℝ) - 2 := by linarith
      have hrad_nn : 0 ≤ (1 - δ) * ((d : ℝ) - ((d : ℝ) - 1) * (1 - δ)) :=
        mul_nonneg (by linarith) (by nlinarith)
      have := Real.sqrt_nonneg ((1 - δ) * ((d : ℝ) - ((d : ℝ) - 1) * (1 - δ)))
      positivity
    refine neg_lt_neg (Real.log_lt_log hG_pos ?_)
    have hGQ_lb : (d : ℝ) ^ 2 * δ ^ 2 / (2 * ((d : ℝ) + 1) * (2 + ((d : ℝ) - 2) * δ)) ≤
        1 - depolarizedOverlapG (1 / ((d : ℝ) + 1)) d (1 - δ) :=
      one_sub_depolarizedOverlapG_sic_lb hd2 hδ_pos.le hδ_le1
    set v_nat := d ^ 2
    have hv_cast : (v_nat : ℝ) = (d : ℝ) ^ 2 := by simp [v_nat]
    have hv_pos : (0 : ℝ) < v_nat := by rw [hv_cast]; positivity
    have hv1_pos : (0 : ℝ) < (v_nat : ℝ) - 1 := by rw [hv_cast]; nlinarith
    have hsup_le := sup'_ksTerm_le_quarter (v := v_nat) (by omega) hε0
    have hGC_ub : (((v_nat : ℝ) + η ^ 2 - 1) * (Real.exp (ε / 2) - 1) ^ 2 /
        ((v_nat : ℝ) * ((v_nat : ℝ) - 1))) *
        (Finset.range (v_nat + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos v_nat)⟩
          (fun j ↦ ksTerm v_nat j ε) ≤
        (((d : ℝ) ^ 2 + η ^ 2 - 1) / (4 * ((d : ℝ) ^ 2 - 1))) * (Real.exp (ε / 2) - 1) ^ 2 := by
      have hpref_nn : 0 ≤ ((v_nat : ℝ) + η ^ 2 - 1) * (Real.exp (ε / 2) - 1) ^ 2 /
          ((v_nat : ℝ) * ((v_nat : ℝ) - 1)) := by
        have : 0 ≤ (v_nat : ℝ) + η ^ 2 - 1 := by nlinarith [sq_nonneg η]
        positivity
      calc (((v_nat : ℝ) + η ^ 2 - 1) * (Real.exp (ε / 2) - 1) ^ 2 /
            ((v_nat : ℝ) * ((v_nat : ℝ) - 1))) *
            (Finset.range (v_nat + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos v_nat)⟩
              (fun j ↦ ksTerm v_nat j ε)
          ≤ (((v_nat : ℝ) + η ^ 2 - 1) * (Real.exp (ε / 2) - 1) ^ 2 /
              ((v_nat : ℝ) * ((v_nat : ℝ) - 1))) * ((v_nat : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left hsup_le hpref_nn
        _ = (((d : ℝ) ^ 2 + η ^ 2 - 1) / (4 * ((d : ℝ) ^ 2 - 1))) *
              (Real.exp (ε / 2) - 1) ^ 2 := by
            rw [hv_cast]; field_simp [hv_pos.ne', hv1_pos.ne']
    have hcomp : (((d : ℝ) ^ 2 + η ^ 2 - 1) / (4 * ((d : ℝ) ^ 2 - 1))) *
        (Real.exp (ε / 2) - 1) ^ 2 <
        (d : ℝ) ^ 2 * δ ^ 2 / (2 * ((d : ℝ) + 1) * (2 + ((d : ℝ) - 2) * δ)) := by
      have hk_bound := hδb.2.2.2
      rcases hd with rfl | rfl
      · simp only [↓reduceIte, Nat.cast_ofNat] at hk_bound ⊢
        exact symm_gap_pure_real hk_nn he_half_pos hδ_pos hδ_le hδ_lb
          (Or.inl ⟨rfl, by norm_num, by norm_num, hη0, hη1, hk_bound⟩)
      · have hne : (3 : ℕ) ≠ 2 := by decide
        simp only [hne, ↓reduceIte, Nat.cast_ofNat] at hk_bound ⊢
        exact symm_gap_pure_real hk_nn he_half_pos hδ_pos hδ_le hδ_lb
          (Or.inr (Or.inl ⟨rfl, by norm_num, hη0, hη1, hk_bound⟩))
    linarith
  · have hC_eq := classicalAsymmPUT_eq_formula hv hη_pos hη1 hε0
    have hQ_lb := quantumAsymmUtility_le_PUT (by omega : 1 ≤ d ^ 2) hd2 hη_pos.le hη1 hε0.le hq_qldp
    suffices hstrict : classicalAsymmFormula (d ^ 2) η ε <
        quantumAsymmUtility (d ^ 2) η (proposedQLDPMech ψ ε) by
      rw [hC_eq]; exact hstrict.trans_le hQ_lb
    set u := Real.exp ε - 1
    have hu_pos : 0 < u := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε0)
    have hu_le : u ≤ 1 / 99 := by dsimp only [u]; linarith [hexp.1]
    have hu_lt1 : u < 1 := by linarith
    have hC_ub : classicalAsymmFormula (d ^ 2) η ε ≤ (25 / 49) * η ^ 2 * Real.sinh (ε / 2) ^ 2 := by
      rw [classicalAsymmFormula_def]
      let hs : (Finset.range (d ^ 2 + 1)).Nonempty :=
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos (d ^ 2))⟩
      refine Finset.sup'_le hs _ fun j hj ↦ ?_
      have hj_le : j ≤ d ^ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hub := (cputNum_div_bounds hv hj_le hη_pos hη1 hε0 hu_lt1).2
      set v_nat := d ^ 2
      have hv_cast : (v_nat : ℝ) = (d : ℝ) ^ 2 := by simp [v_nat]
      have hv_pos : (0 : ℝ) < v_nat := by rw [hv_cast]; positivity
      have hden_ge : (v_nat : ℝ) ≤ (v_nat : ℝ) + (j : ℝ) * u :=
        le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hu_pos.le)
      have hnum_le : (j : ℝ) * ((v_nat : ℝ) - j) ≤ (v_nat : ℝ) ^ 2 / 4 := by
        have hsq : 0 ≤ ((j : ℝ) - (v_nat : ℝ) / 2) ^ 2 := sq_nonneg _
        linarith
      have h2 : (v_nat : ℝ) ^ 2 ≤ ((v_nat : ℝ) + (j : ℝ) * u) ^ 2 :=
        pow_le_pow_left₀ hv_pos.le hden_ge 2
      have hfrac_le : η ^ 2 * (j : ℝ) * ((v_nat : ℝ) - j) * u ^ 2 /
          ((v_nat : ℝ) + (j : ℝ) * u) ^ 2 ≤ η ^ 2 * u ^ 2 / 4 := by
        have hstep1 : η ^ 2 * (j : ℝ) * ((v_nat : ℝ) - j) * u ^ 2 ≤
            η ^ 2 * ((v_nat : ℝ) ^ 2 / 4) * u ^ 2 := by
          have := mul_le_mul_of_nonneg_right hnum_le (mul_nonneg (sq_nonneg η) (sq_nonneg u))
          linarith
        calc η ^ 2 * (j : ℝ) * ((v_nat : ℝ) - j) * u ^ 2 /
              ((v_nat : ℝ) + (j : ℝ) * u) ^ 2
            ≤ (η ^ 2 * ((v_nat : ℝ) ^ 2 / 4) * u ^ 2) / (v_nat : ℝ) ^ 2 :=
              div_le_div₀ (by positivity) hstep1 (sq_pos_of_pos hv_pos) h2
          _ = η ^ 2 * u ^ 2 / 4 := by field_simp [hv_pos.ne']
      have hu_sq : u ^ 2 ≤ 4 * Real.sinh (ε / 2) ^ 2 * (100 / 99) := by
        have hrel : Real.exp ε - 1 = 2 * Real.sinh (ε / 2) * Real.exp (ε / 2) := hexp.2.2.2.2.2
        have hsq : u ^ 2 = 4 * Real.sinh (ε / 2) ^ 2 * Real.exp ε := by
          change (Real.exp ε - 1) ^ 2 = _
          rw [hrel]
          calc (2 * Real.sinh (ε / 2) * Real.exp (ε / 2)) ^ 2
              = 4 * Real.sinh (ε / 2) ^ 2 * (Real.exp (ε / 2) * Real.exp (ε / 2)) := by ring
            _ = 4 * Real.sinh (ε / 2) ^ 2 * Real.exp ε := by rw [← Real.exp_add, add_halves]
        rw [hsq]
        exact mul_le_mul_of_nonneg_left hexp.1 (by positivity)
      have h1u_ge : 98 / 99 ≤ 1 - u := by linarith
      refine hub.trans ?_
      calc (η ^ 2 * (j : ℝ) * ((v_nat : ℝ) - j) * u ^ 2 /
              ((v_nat : ℝ) + (j : ℝ) * u) ^ 2) / (2 * (1 - u))
          ≤ (η ^ 2 * u ^ 2 / 4) / (2 * (98 / 99)) :=
            div_le_div₀ (by positivity) hfrac_le (by norm_num) (by linarith)
        _ ≤ (η ^ 2 * (4 * Real.sinh (ε / 2) ^ 2 * (100 / 99)) / 4) / (2 * (98 / 99)) :=
            div_le_div_of_nonneg_right
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu_sq (sq_nonneg η))
                (by norm_num)) (by norm_num)
        _ = (100 / 196 : ℝ) * η ^ 2 * Real.sinh (ε / 2) ^ 2 := by ring
        _ ≤ (25 / 49) * η ^ 2 * Real.sinh (ε / 2) ^ 2 := by
            have hconst : (100 / 196 : ℝ) ≤ 25 / 49 := by norm_num
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hconst (sq_nonneg η)) (sq_nonneg _)
    have hQ_lb_val :
      ((d : ℝ) - 1) * δ ^ 2 / (2 * (1 + ((d : ℝ) - 1) * δ)) ≤
      quantumAsymmUtility (d ^ 2) η (proposedQLDPMech ψ ε) := by
      rw [quantumAsymmUtility_proposedQLDPMech_sq hd2 hε0 hη_pos hη1 hψ, hμη_eq]
      have h1 : 1 - (1 - δ) + (1 - δ) / (d : ℝ) = (1 + ((d : ℝ) - 1) * δ) / d := by
        field_simp [hd_pos.ne']; ring
      have hd1_nn : 0 ≤ (d : ℝ) - 1 := by linarith
      have hd1_le2 : (d : ℝ) - 1 ≤ 2 := by linarith
      have ha_pos : 0 < 1 + ((d : ℝ) - 1) * δ := by
        have := mul_nonneg hd1_nn hδ_pos.le; linarith
      have hb_pos : 0 < 1 - δ := by linarith
      have hutil_kl : Real.log d + (1 - (1 - δ) + (1 - δ) / (d : ℝ)) *
            Real.log (1 - (1 - δ) + (1 - δ) / (d : ℝ)) +
          ((d : ℝ) - 1) * (((1 - δ) / (d : ℝ)) * Real.log ((1 - δ) / (d : ℝ))) =
          (1 / (d : ℝ)) * klAux (((d : ℝ) - 1) * δ) +
            (((d : ℝ) - 1) / d) * klAux (-δ) := by
        simp_rw [klAux_def]
        rw [h1, Real.log_div ha_pos.ne' hd_pos.ne', Real.log_div hb_pos.ne' hd_pos.ne']
        have hsub : 1 + -δ = 1 - δ := by ring
        rw [hsub]
        field_simp [hd_pos.ne']; ring
      rw [hutil_kl]
      set M := ((d : ℝ) - 1) * δ
      have hM0 : 0 ≤ M := mul_nonneg hd1_nn hδ_pos.le
      have hM_le : M ≤ 4 / 199 := by
        calc ((d : ℝ) - 1) * δ ≤ 2 * (2 / 199) :=
              mul_le_mul hd1_le2 hδ_le hδ_pos.le (by norm_num)
          _ = 4 / 199 := by norm_num
      have hM1 : M < 1 := by linarith
      have hnegδ_ge : -M ≤ -δ := by
        have hδ_le_M : δ ≤ ((d : ℝ) - 1) * δ := le_mul_of_one_le_left hδ_pos.le (by linarith)
        dsimp only [M]; linarith
      have hs1 := klAux_sandwiches (x := M) hM0 hM1 (by linarith) le_rfl
      have hs2 := klAux_sandwiches (x := -δ) hM0 hM1 hnegδ_ge (by linarith)
      have h1M_pos : 0 < 1 + M := by linarith
      have hsum : (1 / (d : ℝ)) * (M ^ 2 / (2 * (1 + M))) +
          (((d : ℝ) - 1) / d) * ((-δ) ^ 2 / (2 * (1 + M))) =
          ((d : ℝ) - 1) * δ ^ 2 / (2 * (1 + M)) := by
        dsimp only [M]; field_simp [hd_pos.ne', h1M_pos.ne']; ring
      rw [← hsum]
      exact add_le_add (mul_le_mul_of_nonneg_left hs1.1 (by positivity))
        (mul_le_mul_of_nonneg_left hs2.1 (div_nonneg hd1_nn hd_pos.le))
    have h1M_le : 1 + ((d : ℝ) - 1) * δ ≤ 203 / 199 := by
      have hd1_le2 : (d : ℝ) - 1 ≤ 2 := by linarith
      have hprod := mul_le_mul hd1_le2 hδ_le hδ_pos.le (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have hδ_lb_asym : η * (2 * Real.sinh (ε / 2) / ((d : ℝ) * k + 2 / 199)) ≤ δ :=
      mul_le_mul_of_nonneg_left hδb.2.2.1 hη_pos.le
    have hcomp : (25 / 49 : ℝ) * η ^ 2 * Real.sinh (ε / 2) ^ 2 <
        ((d : ℝ) - 1) * δ ^ 2 / (2 * (1 + ((d : ℝ) - 1) * δ)) := by
      have hk_bound := hδb.2.2.2
      rcases hd with rfl | rfl
      · simp only [↓reduceIte, Nat.cast_ofNat] at hk_bound h1M_le hδ_lb_asym ⊢
        exact asymm_gap_pure_real hk_nn hη_pos hs_pos hδ_pos hδ_lb_asym h1M_le
          (Or.inl ⟨rfl, hk_bound⟩)
      · have hne : (3 : ℕ) ≠ 2 := by decide
        simp only [hne, ↓reduceIte, Nat.cast_ofNat] at hk_bound h1M_le hδ_lb_asym ⊢
        exact asymm_gap_pure_real hk_nn hη_pos hs_pos hδ_pos hδ_lb_asym h1M_le
          (Or.inr ⟨rfl, hk_bound⟩)
    linarith

/-- Part 1 of Theorem 1: when `v = 4` or `v = 9`, there exist `ε₀ > 0` and `η₀ < 1` such that for
all `ε ∈ (0, ε₀]` and `η ∈ [η₀, 1]`, `S^η_C(v, ε) < S^η_Q(v, ε)` and
`A^η_C(v, ε) < A^η_Q(v, ε)`. -/
theorem quantum_advantage_symm_and_asymm {v : ℕ} (hv : v = 4 ∨ v = 9) :
    ∃ ε₀ > 0, ∃ η₀ < 1, ∀ ε ∈ Ioc 0 ε₀, ∀ η ∈ Icc η₀ 1,
      classicalSymmPUT v η ε < quantumSymmPUT v η ε ∧
        classicalAsymmPUT v η ε < quantumAsymmPUT v η ε := by
  refine ⟨1 / 100, by norm_num, 19 / 20, by norm_num, fun ε hε η hη ↦ ?_⟩
  rcases hv with rfl | rfl
  · exact quantum_advantage_sq_aux (Or.inl rfl) hε.1 hε.2 hη.1 hη.2 isSICStates_tetrahedralSIC
  · exact quantum_advantage_sq_aux (Or.inr rfl) hε.1 hε.2 hη.1 hη.2 isSICStates_hesseSIC

/-- Part 2 of Theorem 1: when `η = 1` and `3 ≤ v ≤ 9`, there exists `ε₁ > 0` such that for all
`ε ∈ (0, ε₁]`, `S^1_C(v, ε) < S^1_Q(v, ε)`. -/
theorem quantum_advantage_symm_one {v : ℕ} (hv3 : 3 ≤ v) (hv9 : v ≤ 9) :
    ∃ ε₁ > 0, ∀ ε ∈ Ioc 0 ε₁,
      classicalSymmPUT v 1 ε < quantumSymmPUT v 1 ε := by
  refine ⟨1 / 100, by norm_num, fun ε hε ↦ ?_⟩
  obtain ⟨hε0, hε1⟩ := hε
  let d := Nat.ceil (Real.sqrt v)
  have hd2 : 2 ≤ d := two_le_ceil_sqrt (by omega)
  have hd3 : d ≤ 3 := by
    rw [Nat.ceil_le]
    have hv_hi : (v : ℝ) ≤ 9 := by exact_mod_cast hv9
    have hsqrt9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact (Real.sqrt_le_sqrt hv_hi).trans_eq hsqrt9
  obtain ⟨ψ, hψ⟩ := exists_sicSubset_of_le_nine (by omega) hv9
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hv1_pos : (0 : ℝ) < (v : ℝ) - 1 := by
    have : (3 : ℝ) ≤ v := by exact_mod_cast hv3
    linarith
  have hq_qldp : IsQLDP ε (proposedQLDPMech ψ ε) := isQLDP_proposedQLDPMech (by omega) hd2 hε0 hψ
  have hC_ub := classicalSymmPUT_le_upperBound (v := v) (by omega) zero_lt_one le_rfl hε0
  have hQ_lb := quantumSymmUtility_le_PUT (by omega) hd2 zero_le_one le_rfl hε0.le hq_qldp
  suffices hstrict : classicalSymmUpperBound v 1 ε <
      quantumSymmUtility v 1 (proposedQLDPMech ψ ε) by
    exact hC_ub.trans_lt (hstrict.trans_le hQ_lb)
  rw [quantumSymmUtility_proposedQLDPMech_one (by omega) hd2 hε0 hψ,
    classicalSymmUpperBound_eq_ksTerm (by omega) 1 ε]
  have hexp := exp_bounds_small hε0 hε1
  have hδb := sic_delta_bounds hd2 hd3 hε0 hε1
  set δ := 1 - minDepolarizingParam d (1 / ((d : ℝ) + 1)) ε
  set k := Real.sqrt (1 - 1 / ((d : ℝ) + 1))
  have h1c_nn : 0 ≤ 1 - 1 / ((d : ℝ) + 1) := by
    rw [sub_nonneg, div_le_one hd1_pos]; linarith
  have hk_nn : 0 ≤ k := Real.sqrt_nonneg _
  have hδ_pos : 0 < δ := hδb.1
  have hδ_le : δ ≤ 2 / 199 := hδb.2.1
  have hδ_le1 : δ ≤ 1 := by linarith
  have hmin_eq : minDepolarizingParam d (1 / ((d : ℝ) + 1)) ε = 1 - δ := by
    dsimp only [δ]; ring
  rw [hmin_eq]
  have hG_pos : 0 < depolarizedOverlapG (1 / ((d : ℝ) + 1)) d (1 - δ) := by
    rw [depolarizedOverlapG_def]
    have hd2_nn : 0 ≤ (d : ℝ) - 2 := by linarith
    have hrad_nn : 0 ≤ (1 - δ) * ((d : ℝ) - ((d : ℝ) - 1) * (1 - δ)) :=
      mul_nonneg (by linarith) (by nlinarith)
    have := Real.sqrt_nonneg ((1 - δ) * ((d : ℝ) - ((d : ℝ) - 1) * (1 - δ)))
    positivity
  refine neg_lt_neg (Real.log_lt_log hG_pos ?_)
  have hGQ_lb : (d : ℝ) ^ 2 * δ ^ 2 / (2 * ((d : ℝ) + 1) * (2 + ((d : ℝ) - 2) * δ)) ≤
      1 - depolarizedOverlapG (1 / ((d : ℝ) + 1)) d (1 - δ) :=
    one_sub_depolarizedOverlapG_sic_lb hd2 hδ_pos.le hδ_le1
  have hsup_le := sup'_ksTerm_le_quarter (v := v) (by omega) hε0
  have hGC_ub : (((v : ℝ) + (1 : ℝ) ^ 2 - 1) * (Real.exp (ε / 2) - 1) ^ 2 /
      ((v : ℝ) * ((v : ℝ) - 1))) *
      (Finset.range (v + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos v)⟩
        (fun j ↦ ksTerm v j ε) ≤
      (((v : ℝ) + (1 : ℝ) ^ 2 - 1) / (4 * ((v : ℝ) - 1))) * (Real.exp (ε / 2) - 1) ^ 2 := by
    have hpref_nn : 0 ≤ ((v : ℝ) + (1 : ℝ) ^ 2 - 1) * (Real.exp (ε / 2) - 1) ^ 2 /
        ((v : ℝ) * ((v : ℝ) - 1)) := by
      have : (v : ℝ) + (1 : ℝ) ^ 2 - 1 = v := by ring
      rw [this]; positivity
    calc (((v : ℝ) + (1 : ℝ) ^ 2 - 1) * (Real.exp (ε / 2) - 1) ^ 2 /
          ((v : ℝ) * ((v : ℝ) - 1))) *
          (Finset.range (v + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos v)⟩
            (fun j ↦ ksTerm v j ε)
        ≤ (((v : ℝ) + (1 : ℝ) ^ 2 - 1) * (Real.exp (ε / 2) - 1) ^ 2 /
            ((v : ℝ) * ((v : ℝ) - 1))) * ((v : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left hsup_le hpref_nn
      _ = (((v : ℝ) + (1 : ℝ) ^ 2 - 1) / (4 * ((v : ℝ) - 1))) * (Real.exp (ε / 2) - 1) ^ 2 := by
          field_simp [hv_pos.ne', hv1_pos.ne']
  have he_half_pos : 0 < Real.exp (ε / 2) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (half_pos hε0))
  have hδ_lb : 1 * (2 * ((399 / 400) * (Real.exp (ε / 2) - 1)) / ((d : ℝ) * k + 2 / 199)) ≤ δ := by
    rw [one_mul]
    calc 2 * ((399 / 400 : ℝ) * (Real.exp (ε / 2) - 1)) / ((d : ℝ) * k + 2 / 199)
        ≤ 2 * Real.sinh (ε / 2) / ((d : ℝ) * k + 2 / 199) :=
          div_le_div_of_nonneg_right (by linarith [hexp.2.2.2.2.1]) (by positivity)
      _ ≤ δ := hδb.2.2.1
  have hk_bound := hδb.2.2.2
  have hcomp : (((v : ℝ) + (1 : ℝ) ^ 2 - 1) / (4 * ((v : ℝ) - 1))) * (Real.exp (ε / 2) - 1) ^ 2 <
      (d : ℝ) ^ 2 * δ ^ 2 / (2 * ((d : ℝ) + 1) * (2 + ((d : ℝ) - 2) * δ)) := by
    rcases (by omega : d = 2 ∨ d = 3) with hd_eq | hd_eq
    · have hv_le4 : v ≤ 4 := by
        by_contra hgt
        have hsqrt4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hlt : 2 < Real.sqrt v := by
          rw [← hsqrt4]
          exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (by omega : 4 < v))
        have : 3 ≤ d := Nat.succ_le_of_lt (Nat.lt_ceil.mpr hlt)
        omega
      have hv3_r : (3 : ℝ) ≤ v := by exact_mod_cast hv3
      have hv4_r : (v : ℝ) ≤ 4 := by exact_mod_cast hv_le4
      rw [hd_eq] at hk_bound hδ_lb ⊢
      simp only [↓reduceIte, Nat.cast_ofNat] at hk_bound hδ_lb ⊢
      exact symm_gap_pure_real hk_nn he_half_pos hδ_pos hδ_le hδ_lb
        (Or.inl ⟨rfl, hv3_r, hv4_r, by norm_num, le_rfl, hk_bound⟩)
    · have hv_ge5 : 5 ≤ v := by
        by_contra hlt
        have hsqrt4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hle : Real.sqrt v ≤ 2 :=
          (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : v ≤ 4))).trans_eq hsqrt4
        have : d ≤ 2 := Nat.ceil_le.mpr hle
        omega
      have hv5_r : (5 : ℝ) ≤ v := by exact_mod_cast hv_ge5
      have hv9_r : (v : ℝ) ≤ 9 := by exact_mod_cast hv9
      have hne : (3 : ℕ) ≠ 2 := by decide
      rw [hd_eq] at hk_bound hδ_lb ⊢
      simp only [hne, ↓reduceIte, Nat.cast_ofNat] at hk_bound hδ_lb ⊢
      exact symm_gap_pure_real hk_nn he_half_pos hδ_pos hδ_le hδ_lb
        (Or.inr (Or.inr ⟨rfl, hv5_r, hv9_r, rfl, hk_bound⟩))
  linarith

/-- Theorem 1 (Main Quantum Advantage Theorem):
1. If `v = 4` or `v = 9`, there exist `ε₀ > 0` and `η₀ < 1` such that for all `ε ∈ (0, ε₀]` and
   `η ∈ [η₀, 1]`, `S^η_C(v, ε) < S^η_Q(v, ε)` and `A^η_C(v, ε) < A^η_Q(v, ε)`.
2. If `η = 1` and `3 ≤ v ≤ 9`, there exists `ε₁ > 0` such that for all `ε ∈ (0, ε₁]`,
   `S^1_C(v, ε) < S^1_Q(v, ε)`. -/
theorem quantum_advantage_main (v : ℕ) :
    ((v = 4 ∨ v = 9) →
      ∃ ε₀ > 0, ∃ η₀ < 1, ∀ ε ∈ Ioc 0 ε₀, ∀ η ∈ Icc η₀ 1,
        classicalSymmPUT v η ε < quantumSymmPUT v η ε ∧
          classicalAsymmPUT v η ε < quantumAsymmPUT v η ε) ∧
    (3 ≤ v → v ≤ 9 →
      ∃ ε₁ > 0, ∀ ε ∈ Ioc 0 ε₁,
        classicalSymmPUT v 1 ε < quantumSymmPUT v 1 ε) :=
  ⟨fun hv ↦ quantum_advantage_symm_and_asymm hv,
    fun hv3 hv9 ↦ quantum_advantage_symm_one hv3 hv9⟩

end MainTheorem

end Papers.arxiv_2501_10152
