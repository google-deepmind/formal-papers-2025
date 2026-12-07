module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González del Pino, Manuel Jesús
   Castro Díaz, Jorge Macías Sánchez, "Asymptotically well-balanced geostrophic reconstruction
   finite volumes numerical schemes for the 2D rotating NLSWE in spherical coordinates",
   arXiv:2510.16002 (v1), https://arxiv.org/abs/2510.16002. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16002.FiniteVolumeScheme

import Mathlib.Tactic

/-!
# Second- and Third-Order Uniform Non-Sonic Perturbation Bounds

This module establishes uniform Lipschitz and perturbation stability bounds for the second- and
third-order semidiscrete finite-volume operators `semidiscreteRHSOrder2` and
`semidiscreteRHSOrder3` over compact non-pole latitude intervals $\sigma \in [\sigma_{\min},
\sigma_{\max}]$ and bounded subcritical flows $h_\sigma \ge h_{\min} > 0$:

- `fluctuation1D_sub_bound_Icc`: uniform Lipschitz bound for `fluctuation1D`.
- `fluctuation2D_sub_bound_Icc`: uniform Lipschitz bound for `fluctuation2D`.
- `nonSonic_of_small_momentum`: non-sonic acoustic gap $\delta_0$ for small momenta.
- `semidiscreteRHSOrder3_perturbation_bound`: uniform edge/volume perturbation estimate for
  `semidiscreteRHSOrder3`.
- `semidiscreteRHSOrder2_perturbation_bound`: uniform edge/volume perturbation estimate for
  `semidiscreteRHSOrder2`.

## Source correspondence

- `review1_ex_article.tex`: Sections 3 (`SM1`) and 4.2.4 (Remark 2).

## Formalization Notes

None (all results here are proved under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2510_16002

open scoped Matrix

/-! ### 1. Uniform Non-Sonic `semidiscreteRHSOrder3` Perturbation Bounds -/

private lemma div_sqrt_eq_sqrt_mul_div' (x a : ℝ) (ha : 0 < a) :
    x / Real.sqrt a = Real.sqrt a * (x / a) := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  rw [div_eq_iff hsa.ne', mul_assoc, mul_comm (x / a), ← mul_assoc, Real.mul_self_sqrt ha.le,
    mul_div_cancel₀ _ ha.ne']

private lemma abs_roeU_le' (a b x y hMin M : ℝ) (hh : 0 < hMin)
    (ha : hMin ≤ a) (hb : hMin ≤ b) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |(x / Real.sqrt a + y / Real.sqrt b) / (Real.sqrt a + Real.sqrt b)| ≤ M / hMin := by
  have hap : 0 < a := lt_of_lt_of_le hh ha; have hbp : 0 < b := lt_of_lt_of_le hh hb
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr hap
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hbp
  have hden : 0 < Real.sqrt a + Real.sqrt b := by positivity
  have hxa : |x / a| ≤ M / hMin := by
    rw [abs_div, abs_of_pos hap]; exact div_le_div₀ (le_trans (abs_nonneg x) hx) hx hh ha
  have hyb : |y / b| ≤ M / hMin := by
    rw [abs_div, abs_of_pos hbp]; exact div_le_div₀ (le_trans (abs_nonneg y) hy) hy hh hb
  rw [div_sqrt_eq_sqrt_mul_div' x a hap, div_sqrt_eq_sqrt_mul_div' y b hbp,
    abs_div, abs_of_pos hden, div_le_iff₀ hden]
  calc |Real.sqrt a * (x / a) + Real.sqrt b * (y / b)|
      ≤ Real.sqrt a * |x / a| + Real.sqrt b * |y / b| := by
        exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_pos hsa, abs_of_pos hsb])
    _ ≤ Real.sqrt a * (M / hMin) + Real.sqrt b * (M / hMin) := by gcongr
    _ = (M / hMin) * (Real.sqrt a + Real.sqrt b) := by ring

private lemma matrix_pow_entry_bound' (A : Matrix (Fin 3) (Fin 3) ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hA : ∀ i j, |A i j| ≤ B) (k : ℕ) (i j : Fin 3) : |(A ^ k) i j| ≤ (3 * B) ^ k := by
  induction k generalizing i j with
  | zero => by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    calc |∑ m : Fin 3, (A ^ k) i m * A m j|
        ≤ ∑ m : Fin 3, |(A ^ k) i m * A m j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m : Fin 3, (3 * B) ^ k * B := Finset.sum_le_sum fun m _ ↦ by
          rw [abs_mul]; exact mul_le_mul (ih i m) (hA m j) (abs_nonneg _) (by positivity)
      _ = (3 * B) ^ (k + 1) := by simp; ring

private lemma roePressurePreimage_bound' (a u2 c δ₀ : ℝ)
    (hδ₀ : 0 < δ₀) (ha : δ₀ ≤ |a|) (i : Fin 3) :
    |(![c / a, 0, u2 * c / a] : Fin 3 → ℝ) i| ≤ (|c| / δ₀) * (1 + |u2|) := by
  have hca : |c / a| ≤ |c| / δ₀ := by rw [abs_div]; exact div_le_div₀ (abs_nonneg c) le_rfl hδ₀ ha
  fin_cases i
  · dsimp
    exact hca.trans (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg u2]))
  · dsimp; simp only [abs_zero]; positivity
  · dsimp; rw [show u2 * c / a = (c / a) * u2 by ring, abs_mul]
    calc |c / a| * |u2| ≤ (|c| / δ₀) * |u2| := mul_le_mul_of_nonneg_right hca (abs_nonneg u2)
      _ ≤ (|c| / δ₀) * (1 + |u2|) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma div_sub_div_bound' (u v a b K hMin : ℝ) (hh : 0 < hMin)
    (ha : hMin ≤ a) (hb : hMin ≤ b) (hv : |v| ≤ K) :
    |u / a - v / b| ≤ (1 / hMin) * |u - v| + (K / hMin ^ 2) * |a - b| := by
  have hap : 0 < a := lt_of_lt_of_le hh ha; have hbp : 0 < b := lt_of_lt_of_le hh hb
  have hK : 0 ≤ K := le_trans (abs_nonneg v) hv
  rw [show u / a - v / b = (u - v) / a + v * (b - a) / (a * b) by field_simp; ring]
  have h1 : |(u - v) / a| ≤ (1 / hMin) * |u - v| := by
    rw [abs_div, abs_of_pos hap]
    exact (div_le_div₀ (abs_nonneg _) le_rfl hh ha).trans (by ring_nf; rfl)
  have h2 : |v * (b - a) / (a * b)| ≤ (K / hMin ^ 2) * |a - b| := by
    rw [abs_div, abs_of_pos (mul_pos hap hbp), abs_mul, abs_sub_comm b a]
    calc |v| * |a - b| / (a * b) ≤ K * |a - b| / (hMin * hMin) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hv (abs_nonneg _))
            (by positivity) (mul_le_mul ha hb hh.le (by positivity))
      _ = (K / hMin ^ 2) * |a - b| := by ring
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma flux1D_sub_norm_le' (UL UR : Fin 3 → ℝ) (hMin M : ℝ)
    (hh : 0 < hMin) (hL0 : hMin ≤ UL 0) (hR0 : hMin ≤ UR 0)
    (hLM : ‖UL‖ ≤ M) (hRM : ‖UR‖ ≤ M) :
    ‖flux1D UR - flux1D UL‖ ≤ (1 + 2 * M / hMin + M ^ 2 / hMin ^ 2) * ‖UR - UL‖ := by
  have hM : 0 ≤ M := le_trans (norm_nonneg UL) hLM
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
  have hL1 : |UL 1| ≤ M := (norm_le_pi_norm UL 1).trans hLM
  have hR1 : |UR 1| ≤ M := (norm_le_pi_norm UR 1).trans hRM
  have hR2 : |UR 2| ≤ M := (norm_le_pi_norm UR 2).trans hRM
  have hL2 : |UL 2| ≤ M := (norm_le_pi_norm UL 2).trans hLM
  have hd0 : |UR 0 - UL 0| ≤ ‖UR - UL‖ := norm_le_pi_norm (UR - UL) 0
  have hd1 : |UR 1 - UL 1| ≤ ‖UR - UL‖ := norm_le_pi_norm (UR - UL) 1
  have hd2 : |UR 2 - UL 2| ≤ ‖UR - UL‖ := norm_le_pi_norm (UR - UL) 2
  have hcomb (u : ℝ) (hu : u ≤ 2 * M * ‖UR - UL‖) :
      (1 / hMin) * u + (M ^ 2 / hMin ^ 2) * |UR 0 - UL 0| ≤
        (1 + 2 * M / hMin + M ^ 2 / hMin ^ 2) * ‖UR - UL‖ := by
    calc (1 / hMin) * u + (M ^ 2 / hMin ^ 2) * |UR 0 - UL 0|
        ≤ (1 / hMin) * (2 * M * ‖UR - UL‖) + (M ^ 2 / hMin ^ 2) * ‖UR - UL‖ := by gcongr
      _ = (2 * M / hMin + M ^ 2 / hMin ^ 2) * ‖UR - UL‖ := by ring
      _ ≤ (1 + 2 * M / hMin + M ^ 2 / hMin ^ 2) * ‖UR - UL‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  intro i; rw [Pi.sub_apply]; fin_cases i
  · simp only [Fin.isValue, Fin.mk_zero, flux1D_zero]
    have hnn : 0 ≤ ‖UR - UL‖ := norm_nonneg _
    have hp1 : 0 ≤ (2 * M / hMin + M ^ 2 / hMin ^ 2) * ‖UR - UL‖ := by positivity
    exact hd1.trans (by rw [add_mul, add_mul, one_mul]; linarith)
  · simp only [Fin.isValue, Fin.mk_one, flux1D_one]
    have hb := div_sub_div_bound' (UR 1 ^ 2) (UL 1 ^ 2) (UR 0) (UL 0) (M ^ 2) hMin hh hR0 hL0
      (by rw [abs_sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hL1 2)
    have hnum : |UR 1 ^ 2 - UL 1 ^ 2| ≤ 2 * M * ‖UR - UL‖ := by
      rw [show UR 1 ^ 2 - UL 1 ^ 2 = (UR 1 + UL 1) * (UR 1 - UL 1) by ring, abs_mul]
      calc |UR 1 + UL 1| * |UR 1 - UL 1| ≤ (2 * M) * ‖UR - UL‖ :=
            mul_le_mul ((abs_add_le _ _).trans (by linarith)) hd1 (abs_nonneg _) (by positivity)
        _ = 2 * M * ‖UR - UL‖ := by ring
    exact hb.trans (hcomb _ hnum)
  · change |flux1D UR 2 - flux1D UL 2| ≤ (1 + 2 * M / hMin + M ^ 2 / hMin ^ 2) * ‖UR - UL‖
    rw [flux1D_two, flux1D_two]
    have hb := div_sub_div_bound' (UR 1 * UR 2) (UL 1 * UL 2) (UR 0) (UL 0) (M ^ 2) hMin hh hR0 hL0
      (by rw [abs_mul]; nlinarith [abs_nonneg (UL 1), abs_nonneg (UL 2)])
    have hnum : |UR 1 * UR 2 - UL 1 * UL 2| ≤ 2 * M * ‖UR - UL‖ := by
      rw [show UR 1 * UR 2 - UL 1 * UL 2 = (UR 1 - UL 1) * UR 2 + UL 1 * (UR 2 - UL 2) by ring]
      calc |(UR 1 - UL 1) * UR 2 + UL 1 * (UR 2 - UL 2)|
          ≤ |UR 1 - UL 1| * |UR 2| + |UL 1| * |UR 2 - UL 2| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ ‖UR - UL‖ * M + M * ‖UR - UL‖ := by gcongr
        _ = 2 * M * ‖UR - UL‖ := by ring
    exact hb.trans (hcomb _ hnum)

private lemma rotMatrix_norm_le' (ν : Fin 2 → ℝ) (hν : ν 0 ^ 2 + ν 1 ^ 2 = 1) (v : Fin 3 → ℝ) :
    ‖rotMatrix ν *ᵥ v‖ ≤ 2 * ‖v‖ := by
  have hν0 : |ν 0| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (ν 1)]
  have hν1 : |ν 1| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (ν 0)]
  have hpair (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * v 1 + b * v 2| ≤ 2 * ‖v‖ := by
    calc |a * v 1 + b * v 2| ≤ |a| * |v 1| + |b| * |v 2| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ 1 * ‖v‖ + 1 * ‖v‖ := by gcongr <;> [exact norm_le_pi_norm v 1; exact norm_le_pi_norm v 2]
      _ = 2 * ‖v‖ := by ring
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i; fin_cases i <;> dsimp
  · rw [rotMatrix_mulVec_zero]; exact (norm_le_pi_norm v 0).trans (by linarith [norm_nonneg v])
  · rw [rotMatrix_mulVec_one]; exact hpair (ν 0) (ν 1) hν0 hν1
  · rw [rotMatrix_mulVec_two]; exact hpair (-ν 1) (ν 0) (by rwa [abs_neg]) hν0

/-- Uniform Lipschitz bound for `fluctuation1D` across all $\sigma \ge \sigma_{\min} > 0$. -/
theorem fluctuation1D_sub_bound_Icc (g : ℝ) (P : Polynomial ℝ) (σMin hMin M δ₀ : ℝ)
    (hσMin : 0 < σMin) (hh : 0 < hMin) (hδ₀ : 0 < δ₀) :
    ∃ L ≥ 0, ∀ (σ : ℝ) (UL UR : Fin 3 → ℝ) (ησL ησR : ℝ),
      σMin ≤ σ → hMin ≤ UL 0 → hMin ≤ UR 0 → ‖UL‖ ≤ M → ‖UR‖ ≤ M →
      δ₀ ≤ |g * (UL 0 + UR 0) / (2 * σ) - roeU1 UL UR ^ 2| →
      ‖fluctuation1D g P σ UL ησL UR ησR‖ ≤ L * (‖UR - UL‖ + |ησR - ησL|) := by
  by_cases hM : M < 0
  · refine ⟨0, le_rfl, fun _ UL _ _ _ _ _ hUL _ _ ↦ ?_⟩; exfalso; linarith [norm_nonneg UL]
  push Not at hM
  let BJ : ℝ := 1 + |g| * M / σMin + (M / hMin) ^ 2 + 2 * (M / hMin)
  let BQ : ℝ := ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * (3 * BJ) ^ j
  let CF : ℝ := 1 + 2 * M / hMin + M ^ 2 / hMin ^ 2
  let L : ℝ := (1 / 2) * CF + (3 / 2) * BQ +
    (1 / 2) * (|g| * M / σMin) * (1 + 3 * BQ * (1 / δ₀) * (1 + M / hMin))
  refine ⟨L, by positivity, fun σ UL UR ησL ησR hσ hUL0 hUR0 hULM hURM hSub ↦ ?_⟩
  have hσ_pos : 0 < σ := lt_of_lt_of_le hσMin hσ
  have hBJ : 0 ≤ BJ := by positivity
  have hBQ : 0 ≤ BQ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hu1 : |roeU1 UL UR| ≤ M / hMin :=
    abs_roeU_le' (UL 0) (UR 0) (UL 1) (UR 1) hMin M hh hUL0 hUR0
      ((norm_le_pi_norm UL 1).trans hULM) ((norm_le_pi_norm UR 1).trans hURM)
  have hu2 : |roeU2 UL UR| ≤ M / hMin :=
    abs_roeU_le' (UL 0) (UR 0) (UL 2) (UR 2) hMin M hh hUL0 hUR0
      ((norm_le_pi_norm UL 2).trans hULM) ((norm_le_pi_norm UR 2).trans hURM)
  have hhHalf : |g * (UL 0 + UR 0) / (2 * σ)| ≤ |g| * M / σMin := by
    have h2σ : 0 < 2 * σ := by positivity
    rw [show g * (UL 0 + UR 0) / (2 * σ) = g * ((UL 0 + UR 0) / (2 * σ)) by ring,
      abs_mul, abs_div, abs_of_pos h2σ]
    have havg : |UL 0 + UR 0| / (2 * σ) ≤ M / σMin := by
      calc |UL 0 + UR 0| / (2 * σ) ≤ (2 * M) / (2 * σMin) :=
            div_le_div₀ (by positivity) ((abs_add_le _ _).trans ((add_le_add
              (by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm UL 0).trans hULM)
              (by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm UR 0).trans hURM)).trans_eq
              (two_mul M).symm)) (by positivity) (by linarith)
        _ = M / σMin := by ring
    exact (mul_le_mul_of_nonneg_left havg (abs_nonneg g)).trans_eq (by ring)
  set JF := roeMatrix1D g σ UL UR
  have hJF : ∀ i j : Fin 3, |JF i j| ≤ BJ := by
    have hu1sq : roeU1 UL UR ^ 2 ≤ (M / hMin) ^ 2 := by
      rw [← sq_abs (roeU1 UL UR)]; exact pow_le_pow_left₀ (abs_nonneg _) hu1 2
    have hnn1 : 0 ≤ |g| * M / σMin := by positivity
    have hnn2 : 0 ≤ (M / hMin) ^ 2 := by positivity
    have hnn3 : 0 ≤ 2 * (M / hMin) := by positivity
    have h10 : |g * (UL 0 + UR 0) / (2 * σ) - roeU1 UL UR ^ 2| ≤ BJ :=
      (abs_sub _ _).trans (by rw [abs_sq]; dsimp [BJ]; linarith [hhHalf, hu1sq])
    have h11 : |2 * roeU1 UL UR| ≤ BJ := by
      rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]; dsimp [BJ]; linarith [hu1]
    have h20 : |-(roeU1 UL UR * roeU2 UL UR)| ≤ BJ := by
      rw [abs_neg, abs_mul]
      exact (mul_le_mul hu1 hu2 (abs_nonneg _) (by positivity)).trans
        (by rw [← pow_two]; dsimp [BJ]; linarith)
    intro i j; fin_cases i <;> fin_cases j <;> dsimp [JF] <;>
      simp only [Fin.isValue, roeMatrix1D_def, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_zero, abs_one]
    · dsimp [BJ]; linarith
    · dsimp [BJ]; linarith
    · dsimp [BJ]; linarith
    · exact h10
    · exact h11
    · dsimp [BJ]; linarith
    · exact h20
    · exact hu2.trans (by dsimp [BJ]; linarith)
    · exact hu1.trans (by dsimp [BJ]; linarith)
  set Q := evalMatrixPoly P JF
  have hQ : ∀ i j : Fin 3, |Q i j| ≤ BQ := fun i j ↦ by
    rw [show Q = evalMatrixPoly P JF from rfl, evalMatrixPoly_eq_sum]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        (matrix_pow_entry_bound' JF BJ hBJ hJF k i j) (abs_nonneg _))
  have hF : ‖flux1D UR - flux1D UL‖ ≤ CF * ‖UR - UL‖ :=
    flux1D_sub_norm_le' UL UR hMin M hh hUL0 hUR0 hULM hURM
  set Tp := (ησR - ησL) • pressure1D (g * (UL 0 + UR 0) / (2 * σ))
  set Pre := roePressurePreimage g σ UL UR ησL ησR
  have hInv : ∀ i : Fin 3,
      |Pre i| ≤ (|ησR - ησL| * (|g| * M / σMin) / δ₀) * (1 + M / hMin) := fun i ↦ by
    have hbnd := roePressurePreimage_bound'
      (g * (UL 0 + UR 0) / (2 * σ) - roeU1 UL UR ^ 2) (roeU2 UL UR)
      ((ησR - ησL) * (g * (UL 0 + UR 0) / (2 * σ))) δ₀ hδ₀ hSub i
    have hc : |(ησR - ησL) * (g * (UL 0 + UR 0) / (2 * σ))| ≤ |ησR - ησL| * (|g| * M / σMin) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hhHalf (abs_nonneg _)
    exact hbnd.trans (by gcongr)
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (by positivity))]
  intro i; rw [fluctuation1D_def]
  change |(1 / 2 : ℝ) * ((flux1D UR - flux1D UL) i + Tp i) -
    (1 / 2 : ℝ) * (Q *ᵥ (UR - UL + Pre)) i| ≤ L * (‖UR - UL‖ + |ησR - ησL|)
  have hTp_i : |Tp i| ≤ (|g| * M / σMin) * |ησR - ησL| := by
    fin_cases i <;> dsimp [Tp]
    · rw [mul_zero, abs_zero]; positivity
    · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hhHalf (abs_nonneg _)
    · rw [mul_zero, abs_zero]; positivity
  have hArg : ∀ j : Fin 3,
      |(UR - UL + Pre) j| ≤ ‖UR - UL‖ + (|ησR - ησL| * (|g| * M / σMin) / δ₀) * (1 + M / hMin) :=
    fun j ↦ (abs_add_le _ _).trans (add_le_add (norm_le_pi_norm (UR - UL) j) (hInv j))
  have hQArg : |(Q *ᵥ (UR - UL + Pre)) i| ≤
      3 * BQ * (‖UR - UL‖ + (|ησR - ησL| * (|g| * M / σMin) / δ₀) * (1 + M / hMin)) := by
    rw [Matrix.mulVec, dotProduct]
    calc |∑ j : Fin 3, Q i j * (UR - UL + Pre) j|
        ≤ ∑ j : Fin 3, |Q i j| * |(UR - UL + Pre) j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (by simp_rw [abs_mul]; rfl)
      _ ≤ ∑ _j : Fin 3, BQ *
            (‖UR - UL‖ + (|ησR - ησL| * (|g| * M / σMin) / δ₀) * (1 + M / hMin)) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul (hQ i j) (hArg j) (abs_nonneg _) hBQ
      _ = 3 * BQ * (‖UR - UL‖ + (|ησR - ησL| * (|g| * M / σMin) / δ₀) * (1 + M / hMin)) := by
          simp; ring
  have hF_i : |(flux1D UR - flux1D UL) i| ≤ CF * ‖UR - UL‖ :=
    (norm_le_pi_norm (flux1D UR - flux1D UL) i).trans hF
  have hCF : 0 ≤ CF := by positivity
  have h1 : ‖UR - UL‖ ≤ ‖UR - UL‖ + |ησR - ησL| := by linarith [abs_nonneg (ησR - ησL)]
  have h2 : |ησR - ησL| ≤ ‖UR - UL‖ + |ησR - ησL| := by linarith [norm_nonneg (UR - UL)]
  calc |(1 / 2 : ℝ) * ((flux1D UR - flux1D UL) i + Tp i) -
        (1 / 2 : ℝ) * (Q *ᵥ (UR - UL + Pre)) i|
      ≤ (1 / 2 : ℝ) * (|(flux1D UR - flux1D UL) i| + |Tp i|) +
        (1 / 2 : ℝ) * |(Q *ᵥ (UR - UL + Pre)) i| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
          gcongr; exact abs_add_le _ _
    _ ≤ (1 / 2 : ℝ) * (CF * ‖UR - UL‖ + (|g| * M / σMin) * |ησR - ησL|) +
        (1 / 2 : ℝ) * (3 * BQ *
          (‖UR - UL‖ + (|ησR - ησL| * (|g| * M / σMin) / δ₀) * (1 + M / hMin))) := by gcongr
    _ ≤ (1 / 2 : ℝ) * (CF * (‖UR - UL‖ + |ησR - ησL|) +
          (|g| * M / σMin) * (‖UR - UL‖ + |ησR - ησL|)) +
        (1 / 2 : ℝ) * (3 * BQ * ((‖UR - UL‖ + |ησR - ησL|) +
          ((‖UR - UL‖ + |ησR - ησL|) * (|g| * M / σMin) / δ₀) * (1 + M / hMin))) := by gcongr
    _ = L * (‖UR - UL‖ + |ησR - ησL|) := by dsimp [L]; ring

/-- Uniform Lipschitz bound for `fluctuation2D` across all $\sigma \ge \sigma_{\min} > 0$. -/
theorem fluctuation2D_sub_bound_Icc (g : ℝ) (P : Polynomial ℝ) (n : ℝ × ℝ) (σMin hMin M δ₀ : ℝ)
    (hσMin : 0 < σMin) (hh : 0 < hMin) (hδ₀ : 0 < δ₀) (hn : n.1 ≠ 0 ∨ n.2 ≠ 0) :
    ∃ L ≥ 0, ∀ (σ : ℝ) (wL wR : Fin 3 → ℝ) (ησL ησR : ℝ),
      σMin ≤ σ → hMin ≤ wL 0 → hMin ≤ wR 0 → ‖wL‖ ≤ M → ‖wR‖ ≤ M →
      δ₀ ≤ |g * (wL 0 + wR 0) / (2 * σ) -
        roeU1 (rotMatrix (unitNormalNu n.1 n.2 σ) *ᵥ wL)
          (rotMatrix (unitNormalNu n.1 n.2 σ) *ᵥ wR) ^ 2| →
      ‖fluctuation2D g P n σ wL ησL wR ησR‖ ≤ L * (‖wR - wL‖ + |ησR - ησL|) := by
  obtain ⟨L1, hL1, hbnd⟩ := fluctuation1D_sub_bound_Icc g P σMin hMin (2 * M) δ₀ hσMin hh hδ₀
  refine ⟨2 * (2 * L1), by positivity, fun σ wL wR ησL ησR hσ hwL0 hwR0 hwLM hwRM hSub ↦ ?_⟩
  have hσ_pos : 0 < σ := lt_of_lt_of_le hσMin hσ
  set ν := unitNormalNu n.1 n.2 σ
  have hνsq : ν 0 ^ 2 + ν 1 ^ 2 = 1 := unitNormalNu_norm_sq hσ_pos.ne' hn
  have hνTsq : (![ν 0, -ν 1] : Fin 2 → ℝ) 0 ^ 2 + (![ν 0, -ν 1] : Fin 2 → ℝ) 1 ^ 2 = 1 := by
    simpa using hνsq
  have hL0' : hMin ≤ (rotMatrix ν *ᵥ wL) 0 := by rw [rotMatrix_mulVec_zero]; exact hwL0
  have hR0' : hMin ≤ (rotMatrix ν *ᵥ wR) 0 := by rw [rotMatrix_mulVec_zero]; exact hwR0
  have hSub' : δ₀ ≤ |g * ((rotMatrix ν *ᵥ wL) 0 + (rotMatrix ν *ᵥ wR) 0) / (2 * σ) -
      roeU1 (rotMatrix ν *ᵥ wL) (rotMatrix ν *ᵥ wR) ^ 2| := by
    rw [rotMatrix_mulVec_zero, rotMatrix_mulVec_zero]; exact hSub
  have h1 := hbnd σ (rotMatrix ν *ᵥ wL) (rotMatrix ν *ᵥ wR) ησL ησR hσ hL0' hR0'
    ((rotMatrix_norm_le' ν hνsq wL).trans (by gcongr))
    ((rotMatrix_norm_le' ν hνsq wR).trans (by gcongr)) hSub'
  rw [fluctuation2D_eq_transpose g P n σ hσ_pos.ne' hn, rotMatrix_transpose]
  calc ‖rotMatrix ![ν 0, -ν 1] *ᵥ
        fluctuation1D g P σ (rotMatrix ν *ᵥ wL) ησL (rotMatrix ν *ᵥ wR) ησR‖
      ≤ 2 * ‖fluctuation1D g P σ (rotMatrix ν *ᵥ wL) ησL (rotMatrix ν *ᵥ wR) ησR‖ :=
        rotMatrix_norm_le' ![ν 0, -ν 1] hνTsq _
    _ ≤ 2 * (L1 * (‖rotMatrix ν *ᵥ wR - rotMatrix ν *ᵥ wL‖ + |ησR - ησL|)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ 2 * (2 * L1) * (‖wR - wL‖ + |ησR - ησL|) := by
        have hdiff : ‖rotMatrix ν *ᵥ wR - rotMatrix ν *ᵥ wL‖ ≤ 2 * ‖wR - wL‖ := by
          rw [← Matrix.mulVec_sub]; exact rotMatrix_norm_le' ν hνsq (wR - wL)
        nlinarith [abs_nonneg (ησR - ησL)]

private lemma normalFlux_sub_norm_le (n : ℝ × ℝ) (σMin σMax hMin M : ℝ)
    (hσMin : 0 < σMin) (hσMax : σMin ≤ σMax) (hh : 0 < hMin) (hM : 0 ≤ M) :
    ∃ Ln ≥ 0, ∀ (σ : ℝ) (wA wB : Fin 3 → ℝ),
      σ ∈ Set.Icc σMin σMax → hMin ≤ wA 0 → hMin ≤ wB 0 → ‖wA‖ ≤ M → ‖wB‖ ≤ M →
      ‖normalFlux n.1 n.2 (augState4 wA σ) - normalFlux n.1 n.2 (augState4 wB σ)‖ ≤
        Ln * ‖wA - wB‖ := by
  have hσMax_pos : 0 < σMax := hσMin.trans_le hσMax
  let Cσ : ℝ := (1 / (hMin * σMin)) * (2 * M) + (M ^ 2 / (hMin * σMin) ^ 2) * σMax
  let C1 : ℝ := (1 / hMin) * (2 * M) + (M ^ 2 / hMin ^ 2)
  let Ln : ℝ := max (|n.1| / σMin + |n.2|) (|n.1| * Cσ + |n.2| * C1)
  refine ⟨Ln, by positivity, fun σ wA wB hσ hA0 hB0 hAM hBM ↦ ?_⟩
  have hσ_pos : 0 < σ := lt_of_lt_of_le hσMin hσ.1
  have hA1 : |wA 1| ≤ M := (norm_le_pi_norm wA 1).trans hAM
  have hB1 : |wB 1| ≤ M := (norm_le_pi_norm wB 1).trans hBM
  have hA2 : |wA 2| ≤ M := (norm_le_pi_norm wA 2).trans hAM
  have hB2 : |wB 2| ≤ M := (norm_le_pi_norm wB 2).trans hBM
  have hd0 : |wA 0 - wB 0| ≤ ‖wA - wB‖ := norm_le_pi_norm (wA - wB) 0
  have hd1 : |wA 1 - wB 1| ≤ ‖wA - wB‖ := norm_le_pi_norm (wA - wB) 1
  have hd2 : |wA 2 - wB 2| ≤ ‖wA - wB‖ := norm_le_pi_norm (wA - wB) 2
  have hA0_nn : 0 ≤ wA 0 := hh.le.trans hA0
  have hB0_nn : 0 ≤ wB 0 := hh.le.trans hB0
  have hA0σ : hMin * σMin ≤ wA 0 * σ :=
    mul_le_mul hA0 hσ.1 hσMin.le hA0_nn
  have hB0σ : hMin * σMin ≤ wB 0 * σ :=
    mul_le_mul hB0 hσ.1 hσMin.le hB0_nn
  have hdσ : |wA 0 * σ - wB 0 * σ| ≤ σMax * ‖wA - wB‖ := by
    rw [show wA 0 * σ - wB 0 * σ = σ * (wA 0 - wB 0) by ring, abs_mul, abs_of_pos hσ_pos]
    exact mul_le_mul hσ.2 hd0 (abs_nonneg _) hσMax_pos.le
  have hsq1 : |wA 1 ^ 2 - wB 1 ^ 2| ≤ 2 * M * ‖wA - wB‖ := by
    rw [show wA 1 ^ 2 - wB 1 ^ 2 = (wA 1 + wB 1) * (wA 1 - wB 1) by ring, abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) hd1 (abs_nonneg _) (by positivity)
  have hsq2 : |wA 2 ^ 2 - wB 2 ^ 2| ≤ 2 * M * ‖wA - wB‖ := by
    rw [show wA 2 ^ 2 - wB 2 ^ 2 = (wA 2 + wB 2) * (wA 2 - wB 2) by ring, abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) hd2 (abs_nonneg _) (by positivity)
  have hpr : |wA 1 * wA 2 - wB 1 * wB 2| ≤ 2 * M * ‖wA - wB‖ := by
    rw [show wA 1 * wA 2 - wB 1 * wB 2 = (wA 1 - wB 1) * wA 2 + wB 1 * (wA 2 - wB 2) by ring]
    calc _ ≤ |wA 1 - wB 1| * |wA 2| + |wB 1| * |wA 2 - wB 2| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ ‖wA - wB‖ * M + M * ‖wA - wB‖ := by gcongr
      _ = 2 * M * ‖wA - wB‖ := by ring
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
  intro i; rw [Pi.sub_apply]
  fin_cases i
  · simp only [Fin.isValue, Fin.mk_zero, normalFlux_zero, augState4_one, augState4_two,
      augState4_three]
    rw [show (n.1 * (wA 1 / σ) + n.2 * wA 2) - (n.1 * (wB 1 / σ) + n.2 * wB 2) =
      n.1 * ((wA 1 - wB 1) / σ) + n.2 * (wA 2 - wB 2) by ring]
    have h1 : |n.1 * ((wA 1 - wB 1) / σ)| ≤ (|n.1| / σMin) * ‖wA - wB‖ := by
      rw [abs_mul, abs_div, abs_of_pos hσ_pos, mul_div_assoc']
      calc |n.1| * |wA 1 - wB 1| / σ ≤ |n.1| * ‖wA - wB‖ / σMin :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hd1 (abs_nonneg _)) hσMin hσ.1
        _ = (|n.1| / σMin) * ‖wA - wB‖ := by ring
    have h2 : |n.2 * (wA 2 - wB 2)| ≤ |n.2| * ‖wA - wB‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hd2 (abs_nonneg _)
    calc _ ≤ |n.1 * ((wA 1 - wB 1) / σ)| + |n.2 * (wA 2 - wB 2)| := abs_add_le _ _
      _ ≤ (|n.1| / σMin + |n.2|) * ‖wA - wB‖ := by linarith
      _ ≤ Ln * ‖wA - wB‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · simp only [Fin.isValue, Fin.mk_one, normalFlux_one, augState4_zero, augState4_one,
      augState4_two, augState4_three]
    rw [show (n.1 * (wA 1 ^ 2 / (wA 0 * σ)) + n.2 * (wA 1 * wA 2 / wA 0)) -
        (n.1 * (wB 1 ^ 2 / (wB 0 * σ)) + n.2 * (wB 1 * wB 2 / wB 0)) =
      n.1 * (wA 1 ^ 2 / (wA 0 * σ) - wB 1 ^ 2 / (wB 0 * σ)) +
        n.2 * (wA 1 * wA 2 / wA 0 - wB 1 * wB 2 / wB 0) by ring]
    have qb1 := div_sub_div_bound' (wA 1 ^ 2) (wB 1 ^ 2) (wA 0 * σ) (wB 0 * σ) (M ^ 2)
      (hMin * σMin) (mul_pos hh hσMin) hA0σ hB0σ
      (by rw [abs_sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hB1 2)
    have qb2 := div_sub_div_bound' (wA 1 * wA 2) (wB 1 * wB 2) (wA 0) (wB 0) (M ^ 2)
      hMin hh hA0 hB0 (by rw [abs_mul]; nlinarith [abs_nonneg (wB 1), abs_nonneg (wB 2)])
    have hb1 : |wA 1 ^ 2 / (wA 0 * σ) - wB 1 ^ 2 / (wB 0 * σ)| ≤ Cσ * ‖wA - wB‖ := by
      calc _ ≤ (1 / (hMin * σMin)) * (2 * M * ‖wA - wB‖) +
            (M ^ 2 / (hMin * σMin) ^ 2) * (σMax * ‖wA - wB‖) := qb1.trans (by gcongr)
        _ = Cσ * ‖wA - wB‖ := by dsimp only [Cσ]; ring
    have hb2 : |wA 1 * wA 2 / wA 0 - wB 1 * wB 2 / wB 0| ≤ C1 * ‖wA - wB‖ := by
      calc _ ≤ (1 / hMin) * (2 * M * ‖wA - wB‖) + (M ^ 2 / hMin ^ 2) * ‖wA - wB‖ :=
            qb2.trans (by gcongr)
        _ = C1 * ‖wA - wB‖ := by dsimp only [C1]; ring
    calc _ ≤ |n.1| * |wA 1 ^ 2 / (wA 0 * σ) - wB 1 ^ 2 / (wB 0 * σ)| +
          |n.2| * |wA 1 * wA 2 / wA 0 - wB 1 * wB 2 / wB 0| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ (|n.1| * Cσ + |n.2| * C1) * ‖wA - wB‖ := by nlinarith [abs_nonneg n.1, abs_nonneg n.2]
      _ ≤ Ln * ‖wA - wB‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · rw [Real.norm_eq_abs]
    change |normalFlux n.1 n.2 (augState4 wA σ) 2 - normalFlux n.1 n.2 (augState4 wB σ) 2| ≤
      Ln * ‖wA - wB‖
    rw [normalFlux_two, normalFlux_two, augState4_zero, augState4_zero, augState4_one,
      augState4_one, augState4_two, augState4_two, augState4_three, augState4_three]
    rw [show (n.1 * (wA 1 * wA 2 / (wA 0 * σ)) + n.2 * (wA 2 ^ 2 / wA 0)) -
        (n.1 * (wB 1 * wB 2 / (wB 0 * σ)) + n.2 * (wB 2 ^ 2 / wB 0)) =
      n.1 * (wA 1 * wA 2 / (wA 0 * σ) - wB 1 * wB 2 / (wB 0 * σ)) +
        n.2 * (wA 2 ^ 2 / wA 0 - wB 2 ^ 2 / wB 0) by ring]
    have qb1 := div_sub_div_bound' (wA 1 * wA 2) (wB 1 * wB 2) (wA 0 * σ) (wB 0 * σ) (M ^ 2)
      (hMin * σMin) (mul_pos hh hσMin) hA0σ hB0σ
      (by rw [abs_mul]; nlinarith [abs_nonneg (wB 1), abs_nonneg (wB 2)])
    have qb2 := div_sub_div_bound' (wA 2 ^ 2) (wB 2 ^ 2) (wA 0) (wB 0) (M ^ 2)
      hMin hh hA0 hB0 (by rw [abs_sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hB2 2)
    have hb1 : |wA 1 * wA 2 / (wA 0 * σ) - wB 1 * wB 2 / (wB 0 * σ)| ≤ Cσ * ‖wA - wB‖ := by
      calc _ ≤ (1 / (hMin * σMin)) * (2 * M * ‖wA - wB‖) +
            (M ^ 2 / (hMin * σMin) ^ 2) * (σMax * ‖wA - wB‖) := qb1.trans (by gcongr)
        _ = Cσ * ‖wA - wB‖ := by dsimp only [Cσ]; ring
    have hb2 : |wA 2 ^ 2 / wA 0 - wB 2 ^ 2 / wB 0| ≤ C1 * ‖wA - wB‖ := by
      calc _ ≤ (1 / hMin) * (2 * M * ‖wA - wB‖) + (M ^ 2 / hMin ^ 2) * ‖wA - wB‖ :=
            qb2.trans (by gcongr)
        _ = C1 * ‖wA - wB‖ := by dsimp only [C1]; ring
    calc _ ≤ |n.1| * |wA 1 * wA 2 / (wA 0 * σ) - wB 1 * wB 2 / (wB 0 * σ)| +
          |n.2| * |wA 2 ^ 2 / wA 0 - wB 2 ^ 2 / wB 0| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ (|n.1| * Cσ + |n.2| * C1) * ‖wA - wB‖ := by nlinarith [abs_nonneg n.1, abs_nonneg n.2]
      _ ≤ Ln * ‖wA - wB‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

private lemma semidiscreteVolumeIntegrand_sub_norm_le (P : SphericalParams)
    (σMin σMax hMin M Mσ : ℝ)
    (hσMin : 0 < σMin) (hσMax : σMin ≤ σMax) (hh : 0 < hMin) (hM : 0 ≤ M) (hMσ : 0 ≤ Mσ) :
    ∃ Lv ≥ 0, ∀ (σ dσ : ℝ) (wA wB : Fin 3 → ℝ) (pA pB dpθA dpθB dpφA dpφB : ℝ),
      σ ∈ Set.Icc σMin σMax → |dσ| ≤ Mσ →
      hMin ≤ wA 0 → hMin ≤ wB 0 → ‖wA‖ ≤ M → ‖wB‖ ≤ M →
      |pA| ≤ M → |pB| ≤ M → |dpθA| ≤ M → |dpθB| ≤ M → |dpφA| ≤ M → |dpφB| ≤ M →
      ‖semidiscreteVolumeIntegrand P (fun _ ↦ σ) (fun _ ↦ dσ) (fun _ ↦ wA) (fun _ ↦ pA)
          (fun _ ↦ dpθA) (fun _ ↦ dpφA) (0, 0) -
        semidiscreteVolumeIntegrand P (fun _ ↦ σ) (fun _ ↦ dσ) (fun _ ↦ wB) (fun _ ↦ pB)
          (fun _ ↦ dpθB) (fun _ ↦ dpφB) (0, 0)‖ ≤
        Lv * (‖wA - wB‖ + |pA - pB| + |dpθA - dpθB| + |dpφA - dpφB|) := by
  have hσMax_pos : 0 < σMax := hσMin.trans_le hσMax
  let Cσ : ℝ := (1 / (hMin * σMin)) * (2 * M) + (M ^ 2 / (hMin * σMin) ^ 2) * σMax
  let Lv1 : ℝ := (|P.g| / σMin ^ 2) * M + Mσ * Cσ + Mσ * (2 * |P.Ω| * |P.R|)
  let Lv2 : ℝ := (|P.g| / σMin) * M + Mσ * Cσ + Mσ * (2 * |P.Ω| * |P.R|) +
    Mσ * (|P.g| / σMin ^ 2) * M
  let Lv : ℝ := max Lv1 Lv2
  have hLv1_nn : 0 ≤ Lv1 := by positivity
  have hLv_nn : 0 ≤ Lv := hLv1_nn.trans (le_max_left _ _)
  refine ⟨Lv, hLv_nn, fun σ dσ wA wB pA pB dpθA dpθB dpφA dpφB hσ hdσ hA0 hB0
      hAM hBM hpA hpB hθA hθB hφA hφB ↦ ?_⟩
  have hσ_pos : 0 < σ := lt_of_lt_of_le hσMin hσ.1
  have hA0_le : |wA 0| ≤ M := (norm_le_pi_norm wA 0).trans hAM
  have hB0_le : |wB 0| ≤ M := (norm_le_pi_norm wB 0).trans hBM
  have hA1 : |wA 1| ≤ M := (norm_le_pi_norm wA 1).trans hAM
  have hB1 : |wB 1| ≤ M := (norm_le_pi_norm wB 1).trans hBM
  have hA2 : |wA 2| ≤ M := (norm_le_pi_norm wA 2).trans hAM
  have hB2 : |wB 2| ≤ M := (norm_le_pi_norm wB 2).trans hBM
  have hd0 : |wA 0 - wB 0| ≤ ‖wA - wB‖ := norm_le_pi_norm (wA - wB) 0
  have hd1 : |wA 1 - wB 1| ≤ ‖wA - wB‖ := norm_le_pi_norm (wA - wB) 1
  have hd2 : |wA 2 - wB 2| ≤ ‖wA - wB‖ := norm_le_pi_norm (wA - wB) 2
  have hA0_nn : 0 ≤ wA 0 := hh.le.trans hA0
  have hB0_nn : 0 ≤ wB 0 := hh.le.trans hB0
  have hA0σ : hMin * σMin ≤ wA 0 * σ := mul_le_mul hA0 hσ.1 hσMin.le hA0_nn
  have hB0σ : hMin * σMin ≤ wB 0 * σ := mul_le_mul hB0 hσ.1 hσMin.le hB0_nn
  have hdσ_w : |wA 0 * σ - wB 0 * σ| ≤ σMax * ‖wA - wB‖ := by
    rw [show wA 0 * σ - wB 0 * σ = σ * (wA 0 - wB 0) by ring, abs_mul, abs_of_pos hσ_pos]
    exact mul_le_mul hσ.2 hd0 (abs_nonneg _) hσMax_pos.le
  have hpr : |wA 1 * wA 2 - wB 1 * wB 2| ≤ 2 * M * ‖wA - wB‖ := by
    rw [show wA 1 * wA 2 - wB 1 * wB 2 = (wA 1 - wB 1) * wA 2 + wB 1 * (wA 2 - wB 2) by ring]
    calc _ ≤ |wA 1 - wB 1| * |wA 2| + |wB 1| * |wA 2 - wB 2| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ ‖wA - wB‖ * M + M * ‖wA - wB‖ := by gcongr
      _ = 2 * M * ‖wA - wB‖ := by ring
  have hsq1 : |wA 1 ^ 2 - wB 1 ^ 2| ≤ 2 * M * ‖wA - wB‖ := by
    rw [show wA 1 ^ 2 - wB 1 ^ 2 = (wA 1 + wB 1) * (wA 1 - wB 1) by ring, abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) hd1 (abs_nonneg _) (by positivity)
  have hE : 0 ≤ ‖wA - wB‖ + |pA - pB| + |dpθA - dpθB| + |dpφA - dpφB| := by positivity
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hLv_nn hE)]
  intro i; rw [Pi.sub_apply, semidiscreteVolumeIntegrand_def, semidiscreteVolumeIntegrand_def]
  fin_cases i
  · simp only [Fin.isValue, Fin.mk_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      dimPressureTheta_zero, dimPressurePhi_zero, sourcePhi1_zero, dimSourcePhi2_zero,
      mul_zero, add_zero, sub_self, norm_zero]
    exact mul_nonneg hLv_nn hE
  · simp only [Fin.isValue, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      dimPressureTheta_one, dimPressurePhi_one, sourcePhi1_one, dimSourcePhi2_one,
      augState4_zero, augState4_one, augState4_two, augState4_three, mul_zero, add_zero]
    rw [show (dpθA * (P.g * wA 0 / σ ^ 2) +
          dσ * (wA 1 * wA 2 / (wA 0 * σ) + 2 * P.Ω * wA 2 * P.R)) -
        (dpθB * (P.g * wB 0 / σ ^ 2) + dσ * (wB 1 * wB 2 / (wB 0 * σ) + 2 * P.Ω * wB 2 * P.R)) =
      (P.g / σ ^ 2) * ((dpθA - dpθB) * wA 0 + dpθB * (wA 0 - wB 0)) +
        dσ * (wA 1 * wA 2 / (wA 0 * σ) - wB 1 * wB 2 / (wB 0 * σ)) +
        dσ * (2 * P.Ω * P.R) * (wA 2 - wB 2) by ring]
    have ht1 : |(P.g / σ ^ 2) * ((dpθA - dpθB) * wA 0 + dpθB * (wA 0 - wB 0))| ≤
        (|P.g| / σMin ^ 2) * M * (|dpθA - dpθB| + ‖wA - wB‖) := by
      rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hσ_pos)]
      have hg : |P.g| / σ ^ 2 ≤ |P.g| / σMin ^ 2 :=
        div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hσMin)
          (pow_le_pow_left₀ hσMin.le hσ.1 2)
      have hm : |(dpθA - dpθB) * wA 0 + dpθB * (wA 0 - wB 0)| ≤
          M * (|dpθA - dpθB| + ‖wA - wB‖) := by
        calc _ ≤ |dpθA - dpθB| * |wA 0| + |dpθB| * |wA 0 - wB 0| :=
              (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
          _ ≤ |dpθA - dpθB| * M + M * ‖wA - wB‖ := by gcongr
          _ = M * (|dpθA - dpθB| + ‖wA - wB‖) := by ring
      calc _ ≤ (|P.g| / σMin ^ 2) * (M * (|dpθA - dpθB| + ‖wA - wB‖)) :=
            mul_le_mul hg hm (abs_nonneg _) (by positivity)
        _ = (|P.g| / σMin ^ 2) * M * (|dpθA - dpθB| + ‖wA - wB‖) := by ring
    have qb := div_sub_div_bound' (wA 1 * wA 2) (wB 1 * wB 2) (wA 0 * σ) (wB 0 * σ) (M ^ 2)
      (hMin * σMin) (mul_pos hh hσMin) hA0σ hB0σ
      (by rw [abs_mul]; nlinarith [abs_nonneg (wB 1), abs_nonneg (wB 2)])
    have ht2 : |dσ * (wA 1 * wA 2 / (wA 0 * σ) - wB 1 * wB 2 / (wB 0 * σ))| ≤
        Mσ * Cσ * ‖wA - wB‖ := by
      rw [abs_mul]
      have hq : |wA 1 * wA 2 / (wA 0 * σ) - wB 1 * wB 2 / (wB 0 * σ)| ≤ Cσ * ‖wA - wB‖ := by
        calc _ ≤ (1 / (hMin * σMin)) * (2 * M * ‖wA - wB‖) +
              (M ^ 2 / (hMin * σMin) ^ 2) * (σMax * ‖wA - wB‖) := qb.trans (by gcongr)
          _ = Cσ * ‖wA - wB‖ := by dsimp only [Cσ]; ring
      exact (mul_le_mul hdσ hq (abs_nonneg _) hMσ).trans_eq (by ring)
    have ht3 : |dσ * (2 * P.Ω * P.R) * (wA 2 - wB 2)| ≤ Mσ * (2 * |P.Ω| * |P.R|) * ‖wA - wB‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      exact mul_le_mul (by gcongr) hd2 (abs_nonneg _) (by positivity)
    have ha := abs_add_le ((P.g / σ ^ 2) * ((dpθA - dpθB) * wA 0 + dpθB * (wA 0 - wB 0)) +
      dσ * (wA 1 * wA 2 / (wA 0 * σ) - wB 1 * wB 2 / (wB 0 * σ)))
      (dσ * (2 * P.Ω * P.R) * (wA 2 - wB 2))
    have hb := abs_add_le ((P.g / σ ^ 2) * ((dpθA - dpθB) * wA 0 + dpθB * (wA 0 - wB 0)))
      (dσ * (wA 1 * wA 2 / (wA 0 * σ) - wB 1 * wB 2 / (wB 0 * σ)))
    have h1_le : |dpθA - dpθB| + ‖wA - wB‖ ≤
        ‖wA - wB‖ + |pA - pB| + |dpθA - dpθB| + |dpφA - dpφB| := by
      linarith [abs_nonneg (pA - pB), abs_nonneg (dpφA - dpφB)]
    have h2_le : ‖wA - wB‖ ≤ ‖wA - wB‖ + |pA - pB| + |dpθA - dpθB| + |dpφA - dpφB| := by
      linarith [abs_nonneg (pA - pB), abs_nonneg (dpθA - dpθB), abs_nonneg (dpφA - dpφB)]
    rw [Real.norm_eq_abs]
    calc _ ≤ (|P.g| / σMin ^ 2) * M * (‖wA - wB‖ + |pA - pB| + |dpθA - dpθB| + |dpφA - dpφB|) +
          Mσ * Cσ * (‖wA - wB‖ + |pA - pB| + |dpθA - dpθB| + |dpφA - dpφB|) +
          Mσ * (2 * |P.Ω| * |P.R|) * (‖wA - wB‖ + |pA - pB| + |dpθA - dpθB| + |dpφA - dpφB|) := by
          have := mul_le_mul_of_nonneg_left h1_le (by positivity : 0 ≤ |P.g| / σMin ^ 2 * M)
          have := mul_le_mul_of_nonneg_left h2_le (by positivity : 0 ≤ Mσ * Cσ)
          have := mul_le_mul_of_nonneg_left h2_le (by positivity : 0 ≤ Mσ * (2 * |P.Ω| * |P.R|))
          linarith
      _ = Lv1 * (‖wA - wB‖ + |pA - pB| + |dpθA - dpθB| + |dpφA - dpφB|) := by dsimp only [Lv1]; ring
      _ ≤ Lv * _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hE
  · rw [Real.norm_eq_abs]
    change |dpθA * dimPressureTheta P.g (augState4 wA σ) 2 +
          dpφA * dimPressurePhi P.g (augState4 wA σ) 2 +
          dσ * (sourcePhi1 P.R P.Ω (augState4 wA σ) 2 + dimSourcePhi2 P.g (wA 0) pA σ 2) -
        (dpθB * dimPressureTheta P.g (augState4 wB σ) 2 +
          dpφB * dimPressurePhi P.g (augState4 wB σ) 2 +
          dσ * (sourcePhi1 P.R P.Ω (augState4 wB σ) 2 + dimSourcePhi2 P.g (wB 0) pB σ 2))| ≤
      Lv * (‖wA - wB‖ + |pA - pB| + |dpθA - dpθB| + |dpφA - dpφB|)
    simp only [dimPressureTheta_two, dimPressurePhi_two, sourcePhi1_two, dimSourcePhi2_two,
      augState4_zero, augState4_one, augState4_three, mul_zero, zero_add]
    rw [show (dpφA * (P.g * wA 0 / σ) + dσ * (-(wA 1 ^ 2) / (wA 0 * σ) - 2 * P.Ω * wA 1 * P.R +
          -(P.g * wA 0 * pA) / σ ^ 2)) -
        (dpφB * (P.g * wB 0 / σ) + dσ * (-(wB 1 ^ 2) / (wB 0 * σ) - 2 * P.Ω * wB 1 * P.R +
          -(P.g * wB 0 * pB) / σ ^ 2)) =
      (P.g / σ) * ((dpφA - dpφB) * wA 0 + dpφB * (wA 0 - wB 0)) -
        dσ * (wA 1 ^ 2 / (wA 0 * σ) - wB 1 ^ 2 / (wB 0 * σ)) -
        dσ * (2 * P.Ω * P.R) * (wA 1 - wB 1) -
        dσ * (P.g / σ ^ 2) * ((wA 0 - wB 0) * pA + wB 0 * (pA - pB)) by ring]
    have ht1 : |(P.g / σ) * ((dpφA - dpφB) * wA 0 + dpφB * (wA 0 - wB 0))| ≤
        (|P.g| / σMin) * M * (|dpφA - dpφB| + ‖wA - wB‖) := by
      rw [abs_mul, abs_div, abs_of_pos hσ_pos]
      have hg : |P.g| / σ ≤ |P.g| / σMin :=
        div_le_div_of_nonneg_left (abs_nonneg _) hσMin hσ.1
      have hm : |(dpφA - dpφB) * wA 0 + dpφB * (wA 0 - wB 0)| ≤
          M * (|dpφA - dpφB| + ‖wA - wB‖) := by
        calc _ ≤ |dpφA - dpφB| * |wA 0| + |dpφB| * |wA 0 - wB 0| :=
              (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
          _ ≤ |dpφA - dpφB| * M + M * ‖wA - wB‖ := by gcongr
          _ = M * (|dpφA - dpφB| + ‖wA - wB‖) := by ring
      calc _ ≤ (|P.g| / σMin) * (M * (|dpφA - dpφB| + ‖wA - wB‖)) :=
            mul_le_mul hg hm (abs_nonneg _) (by positivity)
        _ = (|P.g| / σMin) * M * (|dpφA - dpφB| + ‖wA - wB‖) := by ring
    have qb := div_sub_div_bound' (wA 1 ^ 2) (wB 1 ^ 2) (wA 0 * σ) (wB 0 * σ) (M ^ 2)
      (hMin * σMin) (mul_pos hh hσMin) hA0σ hB0σ
      (by rw [abs_sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hB1 2)
    have ht2 : |dσ * (wA 1 ^ 2 / (wA 0 * σ) - wB 1 ^ 2 / (wB 0 * σ))| ≤ Mσ * Cσ * ‖wA - wB‖ := by
      rw [abs_mul]
      have hq : |wA 1 ^ 2 / (wA 0 * σ) - wB 1 ^ 2 / (wB 0 * σ)| ≤ Cσ * ‖wA - wB‖ := by
        calc _ ≤ (1 / (hMin * σMin)) * (2 * M * ‖wA - wB‖) +
              (M ^ 2 / (hMin * σMin) ^ 2) * (σMax * ‖wA - wB‖) := qb.trans (by gcongr)
          _ = Cσ * ‖wA - wB‖ := by dsimp only [Cσ]; ring
      exact (mul_le_mul hdσ hq (abs_nonneg _) hMσ).trans_eq (by ring)
    have ht3 : |dσ * (2 * P.Ω * P.R) * (wA 1 - wB 1)| ≤ Mσ * (2 * |P.Ω| * |P.R|) * ‖wA - wB‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      exact mul_le_mul (by gcongr) hd1 (abs_nonneg _) (by positivity)
    have ht4 : |dσ * (P.g / σ ^ 2) * ((wA 0 - wB 0) * pA + wB 0 * (pA - pB))| ≤
        Mσ * (|P.g| / σMin ^ 2) * M * (‖wA - wB‖ + |pA - pB|) := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hσ_pos)]
      have hg : |P.g| / σ ^ 2 ≤ |P.g| / σMin ^ 2 :=
        div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hσMin)
          (pow_le_pow_left₀ hσMin.le hσ.1 2)
      have hm : |(wA 0 - wB 0) * pA + wB 0 * (pA - pB)| ≤ M * (‖wA - wB‖ + |pA - pB|) := by
        calc _ ≤ |wA 0 - wB 0| * |pA| + |wB 0| * |pA - pB| :=
              (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
          _ ≤ ‖wA - wB‖ * M + M * |pA - pB| := by gcongr
          _ = M * (‖wA - wB‖ + |pA - pB|) := by ring
      calc _ ≤ (Mσ * (|P.g| / σMin ^ 2)) * (M * (‖wA - wB‖ + |pA - pB|)) :=
            mul_le_mul (mul_le_mul hdσ hg (by positivity) hMσ) hm (abs_nonneg _) (by positivity)
        _ = Mσ * (|P.g| / σMin ^ 2) * M * (‖wA - wB‖ + |pA - pB|) := by ring
    have ha := abs_sub ((P.g / σ) * ((dpφA - dpφB) * wA 0 + dpφB * (wA 0 - wB 0)) -
      dσ * (wA 1 ^ 2 / (wA 0 * σ) - wB 1 ^ 2 / (wB 0 * σ)) -
      dσ * (2 * P.Ω * P.R) * (wA 1 - wB 1))
      (dσ * (P.g / σ ^ 2) * ((wA 0 - wB 0) * pA + wB 0 * (pA - pB)))
    have hb := abs_sub ((P.g / σ) * ((dpφA - dpφB) * wA 0 + dpφB * (wA 0 - wB 0)) -
      dσ * (wA 1 ^ 2 / (wA 0 * σ) - wB 1 ^ 2 / (wB 0 * σ)))
      (dσ * (2 * P.Ω * P.R) * (wA 1 - wB 1))
    have hc := abs_sub ((P.g / σ) * ((dpφA - dpφB) * wA 0 + dpφB * (wA 0 - wB 0)))
      (dσ * (wA 1 ^ 2 / (wA 0 * σ) - wB 1 ^ 2 / (wB 0 * σ)))
    have hE1 : |dpφA - dpφB| + ‖wA - wB‖ ≤
        ‖wA - wB‖ + |pA - pB| + |dpθA - dpθB| + |dpφA - dpφB| := by
      linarith [abs_nonneg (pA - pB), abs_nonneg (dpθA - dpθB)]
    have hE2 : ‖wA - wB‖ ≤ ‖wA - wB‖ + |pA - pB| + |dpθA - dpθB| + |dpφA - dpφB| := by
      linarith [abs_nonneg (pA - pB), abs_nonneg (dpθA - dpθB), abs_nonneg (dpφA - dpφB)]
    have hE3 : ‖wA - wB‖ + |pA - pB| ≤
        ‖wA - wB‖ + |pA - pB| + |dpθA - dpθB| + |dpφA - dpφB| := by
      linarith [abs_nonneg (dpθA - dpθB), abs_nonneg (dpφA - dpφB)]
    calc _ ≤ (|P.g| / σMin) * M * (‖wA - wB‖ + |pA - pB| + |dpθA - dpθB| + |dpφA - dpφB|) +
          Mσ * Cσ * (‖wA - wB‖ + |pA - pB| + |dpθA - dpθB| + |dpφA - dpφB|) +
          Mσ * (2 * |P.Ω| * |P.R|) * (‖wA - wB‖ + |pA - pB| + |dpθA - dpθB| + |dpφA - dpφB|) +
          Mσ * (|P.g| / σMin ^ 2) * M *
            (‖wA - wB‖ + |pA - pB| + |dpθA - dpθB| + |dpφA - dpφB|) := by
          have := mul_le_mul_of_nonneg_left hE1 (by positivity : 0 ≤ |P.g| / σMin * M)
          have := mul_le_mul_of_nonneg_left hE2 (by positivity : 0 ≤ Mσ * Cσ)
          have := mul_le_mul_of_nonneg_left hE2 (by positivity : 0 ≤ Mσ * (2 * |P.Ω| * |P.R|))
          have := mul_le_mul_of_nonneg_left hE3 (by positivity : 0 ≤ Mσ * (|P.g| / σMin ^ 2) * M)
          linarith
      _ = Lv2 * (‖wA - wB‖ + |pA - pB| + |dpθA - dpθB| + |dpφA - dpφB|) := by dsimp only [Lv2]; ring
      _ ≤ Lv * _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hE

/-- Helper to establish the uniform non-sonic gap $\delta_0$ whenever water depth is bounded below
by `hMin` and momenta are sufficiently small relative to `hMin` and `σMax`. -/
theorem nonSonic_of_small_momentum (g σMin σMax σ hMin δ₀ mMom : ℝ) (n : ℝ × ℝ)
    (wL wR : Fin 3 → ℝ) (hσ : σ ∈ Set.Icc σMin σMax) (hσMin : 0 < σMin) (hg : 0 < g)
    (hh : 0 < hMin) (hL0 : hMin ≤ wL 0) (hR0 : hMin ≤ wR 0)
    (hL1 : |wL 1| ≤ mMom) (hL2 : |wL 2| ≤ mMom) (hR1 : |wR 1| ≤ mMom) (hR2 : |wR 2| ≤ mMom)
    (hν : n.1 ≠ 0 ∨ n.2 ≠ 0) (hgap : (2 * mMom / hMin) ^ 2 + δ₀ ≤ g * hMin / σMax) :
    δ₀ ≤ |g * (wL 0 + wR 0) / (2 * σ) -
      roeU1 (rotMatrix (unitNormalNu n.1 n.2 σ) *ᵥ wL)
        (rotMatrix (unitNormalNu n.1 n.2 σ) *ᵥ wR) ^ 2| := by
  have hσ_pos : 0 < σ := lt_of_lt_of_le hσMin hσ.1
  set ν := unitNormalNu n.1 n.2 σ
  have hνsq := unitNormalNu_norm_sq hσ_pos.ne' hν
  have hν0 : |ν 0| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (ν 1)]
  have hν1 : |ν 1| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (ν 0)]
  have hU1L : |(rotMatrix ν *ᵥ wL) 1| ≤ 2 * mMom := by
    rw [rotMatrix_mulVec_one]
    calc _ ≤ |ν 0| * |wL 1| + |ν 1| * |wL 2| := (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ 1 * mMom + 1 * mMom := by gcongr
      _ = 2 * mMom := by ring
  have hU1R : |(rotMatrix ν *ᵥ wR) 1| ≤ 2 * mMom := by
    rw [rotMatrix_mulVec_one]
    calc _ ≤ |ν 0| * |wR 1| + |ν 1| * |wR 2| := (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ 1 * mMom + 1 * mMom := by gcongr
      _ = 2 * mMom := by ring
  have hmMom : 0 ≤ 2 * mMom := (abs_nonneg _).trans hU1L
  have hroe : |roeU1 (rotMatrix ν *ᵥ wL) (rotMatrix ν *ᵥ wR)| ≤ 2 * mMom / hMin := by
    apply abs_roeU_le' _ _ _ _ hMin (2 * mMom) hh
    · rw [rotMatrix_mulVec_zero]; exact hL0
    · rw [rotMatrix_mulVec_zero]; exact hR0
    · exact hU1L
    · exact hU1R
  have hsq : roeU1 (rotMatrix ν *ᵥ wL) (rotMatrix ν *ᵥ wR) ^ 2 ≤ (2 * mMom / hMin) ^ 2 := by
    rw [← sq_abs (roeU1 _ _)]; exact pow_le_pow_left₀ (abs_nonneg _) hroe 2
  have hhMin_le : g * hMin / σMax ≤ g * (wL 0 + wR 0) / (2 * σ) := by
    have hnum : g * hMin ≤ g * ((wL 0 + wR 0) / 2) := by
      exact mul_le_mul_of_nonneg_left (by linarith) hg.le
    calc g * hMin / σMax ≤ g * hMin / σ :=
          div_le_div_of_nonneg_left (by positivity) hσ_pos hσ.2
      _ ≤ g * ((wL 0 + wR 0) / 2) / σ := div_le_div_of_nonneg_right hnum hσ_pos.le
      _ = g * (wL 0 + wR 0) / (2 * σ) := by ring
  exact (by linarith : δ₀ ≤ g * (wL 0 + wR 0) / (2 * σ) - roeU1 _ _ ^ 2).trans (le_abs_self _)

/-- Master perturbation bound comparing a numerical `semidiscreteRHSOrder3` evaluation against a
consistent analytic reference state `(fun _ ↦ wStar, fun _ ↦ ησStar, PcellB, pB, dpθB, dpφB)`
uniformly for non-sonic states away from the poles ($\sigma \in [\sigma_{\min}, \sigma_{\max}]$,
$h_\sigma \ge h_{\min} > 0$). -/
theorem semidiscreteRHSOrder3_perturbation_bound (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (σMin σMax hMin M δ₀ Mσ : ℝ)
    (hσMin : 0 < σMin) (hσMax : σMin ≤ σMax) (hh : 0 < hMin) (hδ₀ : 0 < δ₀)
    (hM : 0 ≤ M) (hMσ : 0 ≤ Mσ) :
    ∃ Cedge Cvol : ℝ, 0 ≤ Cedge ∧ 0 ≤ Cvol ∧
      ∀ (c : CartesianCell2D) (σ dσdφ : ℝ × ℝ → ℝ)
        (wMinusA wPlusA : NeighborDir → ℝ × ℝ → Fin 3 → ℝ)
        (ησMinusA ησPlusA : NeighborDir → ℝ × ℝ → ℝ)
        (wStar : ℝ × ℝ → Fin 3 → ℝ) (ησStar : ℝ × ℝ → ℝ)
        (PcellA : ℝ × ℝ → Fin 3 → ℝ) (pA dpθA dpφA : ℝ × ℝ → ℝ)
        (PcellB : ℝ × ℝ → Fin 3 → ℝ) (pB dpθB dpφB : ℝ × ℝ → ℝ)
        (eEdge eVol eGrad : ℝ),
        0 ≤ eEdge → 0 ≤ eVol → 0 ≤ eGrad →
        (∀ (dir : NeighborDir) (l : Fin 2),
          let γ := edgeQuadPoint c dir gauss2Rule1D l
          σ γ ∈ Set.Icc σMin σMax ∧
          hMin ≤ wMinusA dir γ 0 ∧ hMin ≤ wPlusA dir γ 0 ∧ hMin ≤ wStar γ 0 ∧
          ‖wMinusA dir γ‖ ≤ M ∧ ‖wPlusA dir γ‖ ≤ M ∧ ‖wStar γ‖ ≤ M ∧
          δ₀ ≤ |P.g * (wMinusA dir γ 0 + wPlusA dir γ 0) / (2 * σ γ) -
            roeU1 (rotMatrix (unitNormalNu (edgeNormal dir).1 (edgeNormal dir).2 (σ γ)) *ᵥ
                wMinusA dir γ)
              (rotMatrix (unitNormalNu (edgeNormal dir).1 (edgeNormal dir).2 (σ γ)) *ᵥ
                wPlusA dir γ) ^ 2| ∧
          ‖wMinusA dir γ - wStar γ‖ ≤ eEdge ∧ ‖wPlusA dir γ - wStar γ‖ ≤ eEdge ∧
          |ησMinusA dir γ - ησStar γ| ≤ eEdge ∧ |ησPlusA dir γ - ησStar γ| ≤ eEdge) →
        (∀ q : Fin 4,
          let x := cellQuadPoint c gauss2x2CellRule q
          σ x ∈ Set.Icc σMin σMax ∧ |dσdφ x| ≤ Mσ ∧
          hMin ≤ PcellA x 0 ∧ hMin ≤ PcellB x 0 ∧
          ‖PcellA x‖ ≤ M ∧ ‖PcellB x‖ ≤ M ∧
          |pA x| ≤ M ∧ |pB x| ≤ M ∧ |dpθA x| ≤ M ∧ |dpθB x| ≤ M ∧
          |dpφA x| ≤ M ∧ |dpφB x| ≤ M ∧
          ‖PcellA x - PcellB x‖ ≤ eVol ∧ |pA x - pB x| ≤ eVol ∧
          |dpθA x - dpθB x| ≤ eGrad ∧ |dpφA x - dpφB x| ≤ eGrad) →
        ‖semidiscreteRHSOrder3 P Pvisc c σ dσdφ wMinusA wPlusA ησMinusA ησPlusA
            PcellA pA dpθA dpφA -
          semidiscreteRHSOrder3 P Pvisc c σ dσdφ (fun _ ↦ wStar) (fun _ ↦ wStar)
            (fun _ ↦ ησStar) (fun _ ↦ ησStar) PcellB pB dpθB dpφB‖ ≤
          Cedge * (eEdge / min c.dθ c.dφ) + Cvol * (eVol + eGrad) := by
  obtain ⟨Lnθ, hLnθ, hnfθ⟩ := normalFlux_sub_norm_le (1, 0) σMin σMax hMin M hσMin hσMax hh hM
  obtain ⟨Lnθ', hLnθ', hnfθ'⟩ := normalFlux_sub_norm_le (-1, 0) σMin σMax hMin M hσMin hσMax hh hM
  obtain ⟨Lnφ, hLnφ, hnfφ⟩ := normalFlux_sub_norm_le (0, 1) σMin σMax hMin M hσMin hσMax hh hM
  obtain ⟨Lnφ', hLnφ', hnfφ'⟩ := normalFlux_sub_norm_le (0, -1) σMin σMax hMin M hσMin hσMax hh hM
  obtain ⟨Lfθ, hLfθ, hflθ⟩ :=
    fluctuation2D_sub_bound_Icc P.g Pvisc (1, 0) σMin hMin M δ₀ hσMin hh hδ₀ (Or.inl one_ne_zero)
  obtain ⟨Lfθ', hLfθ', hflθ'⟩ :=
    fluctuation2D_sub_bound_Icc P.g Pvisc (-1, 0) σMin hMin M δ₀ hσMin hh hδ₀
      (Or.inl (neg_ne_zero.mpr one_ne_zero))
  obtain ⟨Lfφ, hLfφ, hflφ⟩ :=
    fluctuation2D_sub_bound_Icc P.g Pvisc (0, 1) σMin hMin M δ₀ hσMin hh hδ₀ (Or.inr one_ne_zero)
  obtain ⟨Lfφ', hLfφ', hflφ'⟩ :=
    fluctuation2D_sub_bound_Icc P.g Pvisc (0, -1) σMin hMin M δ₀ hσMin hh hδ₀
      (Or.inr (neg_ne_zero.mpr one_ne_zero))
  obtain ⟨Lv, hLv, hvol⟩ :=
    semidiscreteVolumeIntegrand_sub_norm_le P σMin σMax hMin M Mσ hσMin hσMax hh hM hMσ
  let LnMax := max (max Lnθ Lnθ') (max Lnφ Lnφ')
  let LfMax := max (max Lfθ Lfθ') (max Lfφ Lfφ')
  let δMax := max (1 / σMin) 1
  let Cedge := (4 / P.R) * (LnMax + 4 * δMax * LfMax)
  let Cvol := (2 / P.R) * Lv
  refine ⟨Cedge, Cvol, by have := P.hR; positivity, by have := P.hR; positivity, ?_⟩
  intro c σ dσdφ wMinusA wPlusA ησMinusA ησPlusA wStar ησStar PcellA pA dpθA dpφA
    PcellB pB dpθB dpφB eEdge eVol eGrad heEdge heVol heGrad hedge hcell
  have hR_pos : 0 < P.R := P.hR
  have hmin_pos : 0 < min c.dθ c.dφ := lt_min c.hdθ c.hdφ
  have harea_pos : 0 < cellArea c := cellArea_pos c
  have hedge_pt (dir : NeighborDir) (l : Fin 2) :
      let γ := edgeQuadPoint c dir gauss2Rule1D l
      ‖semidiscreteEdgeIntegrand P.g Pvisc σ wMinusA wPlusA ησMinusA ησPlusA dir γ -
        semidiscreteEdgeIntegrand P.g Pvisc σ (fun _ ↦ wStar) (fun _ ↦ wStar)
          (fun _ ↦ ησStar) (fun _ ↦ ησStar) dir γ‖ ≤
        (LnMax + 4 * δMax * LfMax) * eEdge := by
    intro γ
    obtain ⟨hσ, hM0, hP0, hS0, hMM, hPM, hSM, hns, hdwM, hdwP, hdηM, hdηP⟩ := hedge dir l
    rw [semidiscreteEdgeIntegrand_def, semidiscreteEdgeIntegrand_def,
      numericalFlux2D_consistent, numericalFlux2D_def, add_sub_right_comm]
    have hnf_sub : ‖normalFlux (edgeNormal dir).1 (edgeNormal dir).2
          (augState4 (wMinusA dir γ) (σ γ)) -
        normalFlux (edgeNormal dir).1 (edgeNormal dir).2 (augState4 (wStar γ) (σ γ))‖ ≤
        LnMax * eEdge := by
      have hLn : ‖normalFlux (edgeNormal dir).1 (edgeNormal dir).2
            (augState4 (wMinusA dir γ) (σ γ)) -
          normalFlux (edgeNormal dir).1 (edgeNormal dir).2 (augState4 (wStar γ) (σ γ))‖ ≤
          LnMax * ‖wMinusA dir γ - wStar γ‖ := by
        cases dir
        · exact (hnfφ (σ γ) _ (wStar γ) hσ hM0 hS0 hMM hSM).trans
            (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _))
              (norm_nonneg _))
        · exact (hnfθ' (σ γ) _ (wStar γ) hσ hM0 hS0 hMM hSM).trans
            (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _))
              (norm_nonneg _))
        · exact (hnfθ (σ γ) _ (wStar γ) hσ hM0 hS0 hMM hSM).trans
            (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _))
              (norm_nonneg _))
        · exact (hnfφ' (σ γ) _ (wStar γ) hσ hM0 hS0 hMM hSM).trans
            (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _))
              (norm_nonneg _))
      exact hLn.trans (mul_le_mul_of_nonneg_left hdwM (by positivity))
    have hfl_sub : ‖fluctuation2D P.g Pvisc (edgeNormal dir) (σ γ) (wMinusA dir γ) (ησMinusA dir γ)
          (wPlusA dir γ) (ησPlusA dir γ)‖ ≤ 4 * LfMax * eEdge := by
      have hdw : ‖wPlusA dir γ - wMinusA dir γ‖ ≤ 2 * eEdge := by
        rw [show wPlusA dir γ - wMinusA dir γ = (wPlusA dir γ - wStar γ) - (wMinusA dir γ - wStar γ)
          from by abel]
        exact (norm_sub_le _ _).trans (by linarith)
      have hdη : |ησPlusA dir γ - ησMinusA dir γ| ≤ 2 * eEdge := by
        rw [show ησPlusA dir γ - ησMinusA dir γ =
          (ησPlusA dir γ - ησStar γ) - (ησMinusA dir γ - ησStar γ) by ring]
        exact (abs_sub _ _).trans (by linarith)
      have hL : ‖fluctuation2D P.g Pvisc (edgeNormal dir) (σ γ) (wMinusA dir γ) (ησMinusA dir γ)
          (wPlusA dir γ) (ησPlusA dir γ)‖ ≤
          LfMax * (‖wPlusA dir γ - wMinusA dir γ‖ + |ησPlusA dir γ - ησMinusA dir γ|) := by
        cases dir
        · exact (hflφ (σ γ) _ _ _ _ hσ.1 hM0 hP0 hMM hPM hns).trans
            (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _))
              (by positivity))
        · exact (hflθ' (σ γ) _ _ _ _ hσ.1 hM0 hP0 hMM hPM hns).trans
            (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _))
              (by positivity))
        · exact (hflθ (σ γ) _ _ _ _ hσ.1 hM0 hP0 hMM hPM hns).trans
            (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _))
              (by positivity))
        · exact (hflφ' (σ γ) _ _ _ _ hσ.1 hM0 hP0 hMM hPM hns).trans
            (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _))
              (by positivity))
      calc _ ≤ LfMax * (2 * eEdge + 2 * eEdge) :=
            hL.trans (mul_le_mul_of_nonneg_left (add_le_add hdw hdη) (by positivity))
        _ = 4 * LfMax * eEdge := by ring
    have hδ_le : |normalDelta (edgeNormal dir).1 (edgeNormal dir).2 (σ γ)| ≤ δMax := by
      have hσ_pos : 0 < σ γ := lt_of_lt_of_le hσMin hσ.1
      rw [normalDelta_def, abs_of_nonneg (Real.sqrt_nonneg _)]
      cases dir
      · simp only [edgeNormal_north, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_add, one_pow, Real.sqrt_one]; exact le_max_right _ _
      · simp only [edgeNormal_west, neg_div, one_div, even_two, Even.neg_pow, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        rw [Real.sqrt_sq (inv_nonneg.mpr hσ_pos.le)]
        exact (inv_anti₀ hσMin hσ.1).trans (by rw [← one_div]; exact le_max_left _ _)
      · simp only [edgeNormal_east, one_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero]
        rw [Real.sqrt_sq (inv_nonneg.mpr hσ_pos.le)]
        exact (inv_anti₀ hσMin hσ.1).trans (by rw [← one_div]; exact le_max_left _ _)
      · simp only [edgeNormal_south, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_add, even_two, Even.neg_pow, one_pow, Real.sqrt_one]
        exact le_max_right _ _
    have hsm : ‖normalDelta (edgeNormal dir).1 (edgeNormal dir).2 (σ γ) •
        fluctuation2D P.g Pvisc (edgeNormal dir) (σ γ) (wMinusA dir γ) (ησMinusA dir γ)
          (wPlusA dir γ) (ησPlusA dir γ)‖ ≤ 4 * δMax * LfMax * eEdge := by
      rw [norm_smul, Real.norm_eq_abs]
      calc _ ≤ δMax * (4 * LfMax * eEdge) := mul_le_mul hδ_le hfl_sub (norm_nonneg _)
            (by positivity)
        _ = 4 * δMax * LfMax * eEdge := by ring
    exact (norm_add_le _ _).trans (by linarith)
  have hedge_sum : ‖∑ dir : NeighborDir, edgeLength c dir •
        (unitRuleApplyOn gauss2Rule1D c dir
            (semidiscreteEdgeIntegrand P.g Pvisc σ wMinusA wPlusA ησMinusA ησPlusA dir) -
          unitRuleApplyOn gauss2Rule1D c dir
            (semidiscreteEdgeIntegrand P.g Pvisc σ (fun _ ↦ wStar) (fun _ ↦ wStar)
              (fun _ ↦ ησStar) (fun _ ↦ ησStar) dir))‖ ≤
      4 * max c.dθ c.dφ * ((LnMax + 4 * δMax * LfMax) * eEdge) := by
    refine (norm_sum_le _ _).trans ?_
    have hdir (dir : NeighborDir) : ‖edgeLength c dir •
        (unitRuleApplyOn gauss2Rule1D c dir
            (semidiscreteEdgeIntegrand P.g Pvisc σ wMinusA wPlusA ησMinusA ησPlusA dir) -
          unitRuleApplyOn gauss2Rule1D c dir
            (semidiscreteEdgeIntegrand P.g Pvisc σ (fun _ ↦ wStar) (fun _ ↦ wStar)
              (fun _ ↦ ησStar) (fun _ ↦ ησStar) dir))‖ ≤
        max c.dθ c.dφ * ((LnMax + 4 * δMax * LfMax) * eEdge) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (edgeLength_pos c dir),
        unitRuleApplyOn_eq_sum, unitRuleApplyOn_eq_sum, ← Finset.sum_sub_distrib]
      have hlen : edgeLength c dir ≤ max c.dθ c.dφ := by
        cases dir
        · rw [edgeLength_north]; exact le_max_left _ _
        · rw [edgeLength_west]; exact le_max_right _ _
        · rw [edgeLength_east]; exact le_max_right _ _
        · rw [edgeLength_south]; exact le_max_left _ _
      have hq : ‖∑ l : Fin 2, ((1 / 2 : ℝ) •
            semidiscreteEdgeIntegrand P.g Pvisc σ wMinusA wPlusA ησMinusA ησPlusA dir
              (edgeQuadPoint c dir gauss2Rule1D l) -
          (1 / 2 : ℝ) •
            semidiscreteEdgeIntegrand P.g Pvisc σ (fun _ ↦ wStar) (fun _ ↦ wStar)
              (fun _ ↦ ησStar) (fun _ ↦ ησStar) dir
              (edgeQuadPoint c dir gauss2Rule1D l))‖ ≤ (LnMax + 4 * δMax * LfMax) * eEdge := by
        calc _ ≤ ∑ l : Fin 2, (1 / 2 : ℝ) * ((LnMax + 4 * δMax * LfMax) * eEdge) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ by
                rw [← smul_sub, norm_smul, Real.norm_eq_abs,
                  abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
                exact mul_le_mul_of_nonneg_left (hedge_pt dir l) (by norm_num))
          _ = (LnMax + 4 * δMax * LfMax) * eEdge := by simp
      have hqm : ‖∑ l : Fin 2, (gauss2Rule1D.weights l •
            semidiscreteEdgeIntegrand P.g Pvisc σ wMinusA wPlusA ησMinusA ησPlusA dir
              (edgeQuadPoint c dir gauss2Rule1D l) -
          gauss2Rule1D.weights l •
            semidiscreteEdgeIntegrand P.g Pvisc σ (fun _ ↦ wStar) (fun _ ↦ wStar)
              (fun _ ↦ ησStar) (fun _ ↦ ησStar) dir
              (edgeQuadPoint c dir gauss2Rule1D l))‖ ≤ (LnMax + 4 * δMax * LfMax) * eEdge := by
        simpa only [gauss2Rule1D_weights] using hq
      exact mul_le_mul hlen hqm (norm_nonneg _) (c.hdθ.le.trans (le_max_left _ _))
    rw [sum_neighborDir]
    linarith [hdir .north, hdir .west, hdir .east, hdir .south]
  have hvol_diff : ‖cellArea c • (gauss2x2CellRule.applyOn c
        (semidiscreteVolumeIntegrand P σ dσdφ PcellA pA dpθA dpφA) -
      gauss2x2CellRule.applyOn c
        (semidiscreteVolumeIntegrand P σ dσdφ PcellB pB dpθB dpφB))‖ ≤
      cellArea c * (Lv * (2 * eVol + 2 * eGrad)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos harea_pos, CellQuadRule.applyOn_def,
      CellQuadRule.applyOn_def, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left ?_ harea_pos.le
    calc _ ≤ ∑ _q : Fin 4, (1 / 4 : ℝ) * (Lv * (2 * eVol + 2 * eGrad)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ by
            obtain ⟨hσ, hdσ, hA0, hB0, hAM, hBM, hpA, hpB, hθA, hθB, hφA, hφB,
              hPe, hpe, hθe, hφe⟩ := hcell q
            rw [gauss2x2CellRule_weights, ← smul_sub, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have hvq := hvol (σ _) (dσdφ _) (PcellA _) (PcellB _) (pA _) (pB _) (dpθA _) (dpθB _)
              (dpφA _) (dpφB _) hσ hdσ hA0 hB0 hAM hBM hpA hpB hθA hθB hφA hφB
            exact hvq.trans (mul_le_mul_of_nonneg_left (by linarith) hLv))
      _ = Lv * (2 * eVol + 2 * eGrad) := by simp
  have hRHS_sub : semidiscreteRHSOrder3 P Pvisc c σ dσdφ wMinusA wPlusA ησMinusA ησPlusA
        PcellA pA dpθA dpφA -
      semidiscreteRHSOrder3 P Pvisc c σ dσdφ (fun _ ↦ wStar) (fun _ ↦ wStar)
        (fun _ ↦ ησStar) (fun _ ↦ ησStar) PcellB pB dpθB dpφB =
      -(1 / (P.R * cellArea c)) •
        ((∑ dir : NeighborDir, edgeLength c dir •
            (unitRuleApplyOn gauss2Rule1D c dir
                (semidiscreteEdgeIntegrand P.g Pvisc σ wMinusA wPlusA ησMinusA ησPlusA dir) -
              unitRuleApplyOn gauss2Rule1D c dir
                (semidiscreteEdgeIntegrand P.g Pvisc σ (fun _ ↦ wStar) (fun _ ↦ wStar)
                  (fun _ ↦ ησStar) (fun _ ↦ ησStar) dir))) +
          cellArea c • (gauss2x2CellRule.applyOn c
              (semidiscreteVolumeIntegrand P σ dσdφ PcellA pA dpθA dpφA) -
            gauss2x2CellRule.applyOn c
              (semidiscreteVolumeIntegrand P σ dσdφ PcellB pB dpθB dpφB))) := by
    rw [semidiscreteRHSOrder3_def, semidiscreteRHS_def, semidiscreteRHSOrder3_def,
      semidiscreteRHS_def, ← smul_sub, add_sub_add_comm, ← Finset.sum_sub_distrib, ← smul_sub]
    congr 2
    refine Finset.sum_congr rfl fun dir _ ↦ ?_
    rw [← smul_sub]
  have hmax_div : max c.dθ c.dφ / cellArea c = 1 / min c.dθ c.dφ := by
    rw [cellArea_def]
    rcases le_total c.dθ c.dφ with h | h
    · rw [max_eq_right h, min_eq_left h]; field_simp [c.hdφ.ne']
    · rw [max_eq_left h, min_eq_right h]; field_simp [c.hdθ.ne']
  rw [hRHS_sub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  calc 1 / (P.R * cellArea c) * ‖_‖
      ≤ 1 / (P.R * cellArea c) * (4 * max c.dθ c.dφ * ((LnMax + 4 * δMax * LfMax) * eEdge) +
          cellArea c * (Lv * (2 * eVol + 2 * eGrad))) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hedge_sum hvol_diff))
          (by positivity)
    _ = (4 / P.R) * (LnMax + 4 * δMax * LfMax) * (eEdge * (max c.dθ c.dφ / cellArea c)) +
        (2 / P.R) * Lv * (eVol + eGrad) := by
        field_simp [hR_pos.ne', harea_pos.ne']
    _ = Cedge * (eEdge / min c.dθ c.dφ) + Cvol * (eVol + eGrad) := by
        rw [hmax_div, mul_one_div]

/-- Master perturbation bound comparing a numerical `semidiscreteRHSOrder2` evaluation against a
consistent analytic reference state `(fun _ ↦ wStar, fun _ ↦ ησStar, PcellB, pB, dpθB, dpφB)`
uniformly for non-sonic states away from the poles ($\sigma \in [\sigma_{\min}, \sigma_{\max}]$,
$h_\sigma \ge h_{\min} > 0$). -/
theorem semidiscreteRHSOrder2_perturbation_bound (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (σMin σMax hMin M δ₀ Mσ : ℝ)
    (hσMin : 0 < σMin) (hσMax : σMin ≤ σMax) (hh : 0 < hMin) (hδ₀ : 0 < δ₀)
    (hM : 0 ≤ M) (hMσ : 0 ≤ Mσ) :
    ∃ Cedge Cvol : ℝ, 0 ≤ Cedge ∧ 0 ≤ Cvol ∧
      ∀ (c : CartesianCell2D) (σ dσdφ : ℝ × ℝ → ℝ)
        (wMinusA wPlusA : NeighborDir → ℝ × ℝ → Fin 3 → ℝ)
        (ησMinusA ησPlusA : NeighborDir → ℝ × ℝ → ℝ)
        (wStar : ℝ × ℝ → Fin 3 → ℝ) (ησStar : ℝ × ℝ → ℝ)
        (PcellA : ℝ × ℝ → Fin 3 → ℝ) (pA dpθA dpφA : ℝ × ℝ → ℝ)
        (PcellB : ℝ × ℝ → Fin 3 → ℝ) (pB dpθB dpφB : ℝ × ℝ → ℝ)
        (eEdge eVol eGrad : ℝ),
        0 ≤ eEdge → 0 ≤ eVol → 0 ≤ eGrad →
        (∀ dir : NeighborDir,
          let γ := edgeMidpoint c dir
          σ γ ∈ Set.Icc σMin σMax ∧
          hMin ≤ wMinusA dir γ 0 ∧ hMin ≤ wPlusA dir γ 0 ∧ hMin ≤ wStar γ 0 ∧
          ‖wMinusA dir γ‖ ≤ M ∧ ‖wPlusA dir γ‖ ≤ M ∧ ‖wStar γ‖ ≤ M ∧
          δ₀ ≤ |P.g * (wMinusA dir γ 0 + wPlusA dir γ 0) / (2 * σ γ) -
            roeU1 (rotMatrix (unitNormalNu (edgeNormal dir).1 (edgeNormal dir).2 (σ γ)) *ᵥ
                wMinusA dir γ)
              (rotMatrix (unitNormalNu (edgeNormal dir).1 (edgeNormal dir).2 (σ γ)) *ᵥ
                wPlusA dir γ) ^ 2| ∧
          ‖wMinusA dir γ - wStar γ‖ ≤ eEdge ∧ ‖wPlusA dir γ - wStar γ‖ ≤ eEdge ∧
          |ησMinusA dir γ - ησStar γ| ≤ eEdge ∧ |ησPlusA dir γ - ησStar γ| ≤ eEdge) →
        (let x := (c.θc, c.φc);
          σ x ∈ Set.Icc σMin σMax ∧ |dσdφ x| ≤ Mσ ∧
          hMin ≤ PcellA x 0 ∧ hMin ≤ PcellB x 0 ∧
          ‖PcellA x‖ ≤ M ∧ ‖PcellB x‖ ≤ M ∧
          |pA x| ≤ M ∧ |pB x| ≤ M ∧ |dpθA x| ≤ M ∧ |dpθB x| ≤ M ∧
          |dpφA x| ≤ M ∧ |dpφB x| ≤ M ∧
          ‖PcellA x - PcellB x‖ ≤ eVol ∧ |pA x - pB x| ≤ eVol ∧
          |dpθA x - dpθB x| ≤ eGrad ∧ |dpφA x - dpφB x| ≤ eGrad) →
        ‖semidiscreteRHSOrder2 P Pvisc c σ dσdφ wMinusA wPlusA ησMinusA ησPlusA
            PcellA pA dpθA dpφA -
          semidiscreteRHSOrder2 P Pvisc c σ dσdφ (fun _ ↦ wStar) (fun _ ↦ wStar)
            (fun _ ↦ ησStar) (fun _ ↦ ησStar) PcellB pB dpθB dpφB‖ ≤
          Cedge * (eEdge / min c.dθ c.dφ) + Cvol * (eVol + eGrad) := by
  obtain ⟨Lnθ, hLnθ, hnfθ⟩ := normalFlux_sub_norm_le (1, 0) σMin σMax hMin M hσMin hσMax hh hM
  obtain ⟨Lnθ', hLnθ', hnfθ'⟩ := normalFlux_sub_norm_le (-1, 0) σMin σMax hMin M hσMin hσMax hh hM
  obtain ⟨Lnφ, hLnφ, hnfφ⟩ := normalFlux_sub_norm_le (0, 1) σMin σMax hMin M hσMin hσMax hh hM
  obtain ⟨Lnφ', hLnφ', hnfφ'⟩ := normalFlux_sub_norm_le (0, -1) σMin σMax hMin M hσMin hσMax hh hM
  obtain ⟨Lfθ, hLfθ, hflθ⟩ :=
    fluctuation2D_sub_bound_Icc P.g Pvisc (1, 0) σMin hMin M δ₀ hσMin hh hδ₀ (Or.inl one_ne_zero)
  obtain ⟨Lfθ', hLfθ', hflθ'⟩ :=
    fluctuation2D_sub_bound_Icc P.g Pvisc (-1, 0) σMin hMin M δ₀ hσMin hh hδ₀
      (Or.inl (neg_ne_zero.mpr one_ne_zero))
  obtain ⟨Lfφ, hLfφ, hflφ⟩ :=
    fluctuation2D_sub_bound_Icc P.g Pvisc (0, 1) σMin hMin M δ₀ hσMin hh hδ₀ (Or.inr one_ne_zero)
  obtain ⟨Lfφ', hLfφ', hflφ'⟩ :=
    fluctuation2D_sub_bound_Icc P.g Pvisc (0, -1) σMin hMin M δ₀ hσMin hh hδ₀
      (Or.inr (neg_ne_zero.mpr one_ne_zero))
  obtain ⟨Lv, hLv, hvol⟩ :=
    semidiscreteVolumeIntegrand_sub_norm_le P σMin σMax hMin M Mσ hσMin hσMax hh hM hMσ
  let LnMax := max (max Lnθ Lnθ') (max Lnφ Lnφ')
  let LfMax := max (max Lfθ Lfθ') (max Lfφ Lfφ')
  let δMax := max (1 / σMin) 1
  let Cedge := (4 / P.R) * (LnMax + 4 * δMax * LfMax)
  let Cvol := (2 / P.R) * Lv
  refine ⟨Cedge, Cvol, by have := P.hR; positivity, by have := P.hR; positivity, ?_⟩
  intro c σ dσdφ wMinusA wPlusA ησMinusA ησPlusA wStar ησStar PcellA pA dpθA dpφA
    PcellB pB dpθB dpφB eEdge eVol eGrad heEdge heVol heGrad hedge hcell
  have hR_pos : 0 < P.R := P.hR
  have hmin_pos : 0 < min c.dθ c.dφ := lt_min c.hdθ c.hdφ
  have harea_pos : 0 < cellArea c := cellArea_pos c
  have hedge_pt (dir : NeighborDir) :
      let γ := edgeMidpoint c dir
      ‖semidiscreteEdgeIntegrand P.g Pvisc σ wMinusA wPlusA ησMinusA ησPlusA dir γ -
        semidiscreteEdgeIntegrand P.g Pvisc σ (fun _ ↦ wStar) (fun _ ↦ wStar)
          (fun _ ↦ ησStar) (fun _ ↦ ησStar) dir γ‖ ≤
        (LnMax + 4 * δMax * LfMax) * eEdge := by
    intro γ
    obtain ⟨hσ, hM0, hP0, hS0, hMM, hPM, hSM, hns, hdwM, hdwP, hdηM, hdηP⟩ := hedge dir
    rw [semidiscreteEdgeIntegrand_def, semidiscreteEdgeIntegrand_def,
      numericalFlux2D_consistent, numericalFlux2D_def, add_sub_right_comm]
    have hnf_sub : ‖normalFlux (edgeNormal dir).1 (edgeNormal dir).2
          (augState4 (wMinusA dir γ) (σ γ)) -
        normalFlux (edgeNormal dir).1 (edgeNormal dir).2 (augState4 (wStar γ) (σ γ))‖ ≤
        LnMax * eEdge := by
      have hLn : ‖normalFlux (edgeNormal dir).1 (edgeNormal dir).2
            (augState4 (wMinusA dir γ) (σ γ)) -
          normalFlux (edgeNormal dir).1 (edgeNormal dir).2 (augState4 (wStar γ) (σ γ))‖ ≤
          LnMax * ‖wMinusA dir γ - wStar γ‖ := by
        cases dir
        · exact (hnfφ (σ γ) _ (wStar γ) hσ hM0 hS0 hMM hSM).trans
            (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _))
              (norm_nonneg _))
        · exact (hnfθ' (σ γ) _ (wStar γ) hσ hM0 hS0 hMM hSM).trans
            (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _))
              (norm_nonneg _))
        · exact (hnfθ (σ γ) _ (wStar γ) hσ hM0 hS0 hMM hSM).trans
            (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _))
              (norm_nonneg _))
        · exact (hnfφ' (σ γ) _ (wStar γ) hσ hM0 hS0 hMM hSM).trans
            (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _))
              (norm_nonneg _))
      exact hLn.trans (mul_le_mul_of_nonneg_left hdwM (by positivity))
    have hfl_sub : ‖fluctuation2D P.g Pvisc (edgeNormal dir) (σ γ) (wMinusA dir γ) (ησMinusA dir γ)
          (wPlusA dir γ) (ησPlusA dir γ)‖ ≤ 4 * LfMax * eEdge := by
      have hdw : ‖wPlusA dir γ - wMinusA dir γ‖ ≤ 2 * eEdge := by
        rw [show wPlusA dir γ - wMinusA dir γ = (wPlusA dir γ - wStar γ) - (wMinusA dir γ - wStar γ)
          from by abel]
        exact (norm_sub_le _ _).trans (by linarith)
      have hdη : |ησPlusA dir γ - ησMinusA dir γ| ≤ 2 * eEdge := by
        rw [show ησPlusA dir γ - ησMinusA dir γ =
          (ησPlusA dir γ - ησStar γ) - (ησMinusA dir γ - ησStar γ) by ring]
        exact (abs_sub _ _).trans (by linarith)
      have hL : ‖fluctuation2D P.g Pvisc (edgeNormal dir) (σ γ) (wMinusA dir γ) (ησMinusA dir γ)
          (wPlusA dir γ) (ησPlusA dir γ)‖ ≤
          LfMax * (‖wPlusA dir γ - wMinusA dir γ‖ + |ησPlusA dir γ - ησMinusA dir γ|) := by
        cases dir
        · exact (hflφ (σ γ) _ _ _ _ hσ.1 hM0 hP0 hMM hPM hns).trans
            (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _))
              (by positivity))
        · exact (hflθ' (σ γ) _ _ _ _ hσ.1 hM0 hP0 hMM hPM hns).trans
            (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _))
              (by positivity))
        · exact (hflθ (σ γ) _ _ _ _ hσ.1 hM0 hP0 hMM hPM hns).trans
            (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _))
              (by positivity))
        · exact (hflφ' (σ γ) _ _ _ _ hσ.1 hM0 hP0 hMM hPM hns).trans
            (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _))
              (by positivity))
      calc _ ≤ LfMax * (2 * eEdge + 2 * eEdge) :=
            hL.trans (mul_le_mul_of_nonneg_left (add_le_add hdw hdη) (by positivity))
        _ = 4 * LfMax * eEdge := by ring
    have hδ_le : |normalDelta (edgeNormal dir).1 (edgeNormal dir).2 (σ γ)| ≤ δMax := by
      have hσ_pos : 0 < σ γ := lt_of_lt_of_le hσMin hσ.1
      rw [normalDelta_def, abs_of_nonneg (Real.sqrt_nonneg _)]
      cases dir
      · simp only [edgeNormal_north, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_add, one_pow, Real.sqrt_one]; exact le_max_right _ _
      · simp only [edgeNormal_west, neg_div, one_div, even_two, Even.neg_pow, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        rw [Real.sqrt_sq (inv_nonneg.mpr hσ_pos.le)]
        exact (inv_anti₀ hσMin hσ.1).trans (by rw [← one_div]; exact le_max_left _ _)
      · simp only [edgeNormal_east, one_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero]
        rw [Real.sqrt_sq (inv_nonneg.mpr hσ_pos.le)]
        exact (inv_anti₀ hσMin hσ.1).trans (by rw [← one_div]; exact le_max_left _ _)
      · simp only [edgeNormal_south, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_add, even_two, Even.neg_pow, one_pow, Real.sqrt_one]
        exact le_max_right _ _
    have hsm : ‖normalDelta (edgeNormal dir).1 (edgeNormal dir).2 (σ γ) •
        fluctuation2D P.g Pvisc (edgeNormal dir) (σ γ) (wMinusA dir γ) (ησMinusA dir γ)
          (wPlusA dir γ) (ησPlusA dir γ)‖ ≤ 4 * δMax * LfMax * eEdge := by
      rw [norm_smul, Real.norm_eq_abs]
      calc _ ≤ δMax * (4 * LfMax * eEdge) := mul_le_mul hδ_le hfl_sub (norm_nonneg _)
            (by positivity)
        _ = 4 * δMax * LfMax * eEdge := by ring
    exact (norm_add_le _ _).trans (by linarith)
  have hedge_sum : ‖∑ dir : NeighborDir, edgeLength c dir •
        (unitRuleApplyOn midpointRule1D c dir
            (semidiscreteEdgeIntegrand P.g Pvisc σ wMinusA wPlusA ησMinusA ησPlusA dir) -
          unitRuleApplyOn midpointRule1D c dir
            (semidiscreteEdgeIntegrand P.g Pvisc σ (fun _ ↦ wStar) (fun _ ↦ wStar)
              (fun _ ↦ ησStar) (fun _ ↦ ησStar) dir))‖ ≤
      4 * max c.dθ c.dφ * ((LnMax + 4 * δMax * LfMax) * eEdge) := by
    refine (norm_sum_le _ _).trans ?_
    have hdir (dir : NeighborDir) : ‖edgeLength c dir •
        (unitRuleApplyOn midpointRule1D c dir
            (semidiscreteEdgeIntegrand P.g Pvisc σ wMinusA wPlusA ησMinusA ησPlusA dir) -
          unitRuleApplyOn midpointRule1D c dir
            (semidiscreteEdgeIntegrand P.g Pvisc σ (fun _ ↦ wStar) (fun _ ↦ wStar)
              (fun _ ↦ ησStar) (fun _ ↦ ησStar) dir))‖ ≤
        max c.dθ c.dφ * ((LnMax + 4 * δMax * LfMax) * eEdge) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (edgeLength_pos c dir),
        unitRuleApplyOn_eq_sum, unitRuleApplyOn_eq_sum, Fin.sum_univ_one, Fin.sum_univ_one,
        midpointRule1D_weights, edgeQuadPoint_midpoint, one_smul, one_smul]
      have hlen : edgeLength c dir ≤ max c.dθ c.dφ := by
        cases dir
        · rw [edgeLength_north]; exact le_max_left _ _
        · rw [edgeLength_west]; exact le_max_right _ _
        · rw [edgeLength_east]; exact le_max_right _ _
        · rw [edgeLength_south]; exact le_max_left _ _
      exact mul_le_mul hlen (hedge_pt dir) (norm_nonneg _) (c.hdθ.le.trans (le_max_left _ _))
    rw [sum_neighborDir]
    linarith [hdir .north, hdir .west, hdir .east, hdir .south]
  have hvol_diff : ‖cellArea c • (midpointCellRule.applyOn c
        (semidiscreteVolumeIntegrand P σ dσdφ PcellA pA dpθA dpφA) -
      midpointCellRule.applyOn c
        (semidiscreteVolumeIntegrand P σ dσdφ PcellB pB dpθB dpφB))‖ ≤
      cellArea c * (Lv * (2 * eVol + 2 * eGrad)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos harea_pos, CellQuadRule.applyOn_def,
      CellQuadRule.applyOn_def, Fin.sum_univ_one, Fin.sum_univ_one, midpointCellRule_weights,
      cellQuadPoint_midpoint, one_smul, one_smul]
    refine mul_le_mul_of_nonneg_left ?_ harea_pos.le
    obtain ⟨hσ, hdσ, hA0, hB0, hAM, hBM, hpA, hpB, hθA, hθB, hφA, hφB,
      hPe, hpe, hθe, hφe⟩ := hcell
    have hvq := hvol (σ (c.θc, c.φc)) (dσdφ (c.θc, c.φc)) (PcellA (c.θc, c.φc))
      (PcellB (c.θc, c.φc)) (pA (c.θc, c.φc)) (pB (c.θc, c.φc)) (dpθA (c.θc, c.φc))
      (dpθB (c.θc, c.φc)) (dpφA (c.θc, c.φc)) (dpφB (c.θc, c.φc)) hσ hdσ hA0 hB0 hAM hBM
      hpA hpB hθA hθB hφA hφB
    exact hvq.trans (mul_le_mul_of_nonneg_left (by linarith) hLv)
  have hRHS_sub : semidiscreteRHSOrder2 P Pvisc c σ dσdφ wMinusA wPlusA ησMinusA ησPlusA
        PcellA pA dpθA dpφA -
      semidiscreteRHSOrder2 P Pvisc c σ dσdφ (fun _ ↦ wStar) (fun _ ↦ wStar)
        (fun _ ↦ ησStar) (fun _ ↦ ησStar) PcellB pB dpθB dpφB =
      -(1 / (P.R * cellArea c)) •
        ((∑ dir : NeighborDir, edgeLength c dir •
            (unitRuleApplyOn midpointRule1D c dir
                (semidiscreteEdgeIntegrand P.g Pvisc σ wMinusA wPlusA ησMinusA ησPlusA dir) -
              unitRuleApplyOn midpointRule1D c dir
                (semidiscreteEdgeIntegrand P.g Pvisc σ (fun _ ↦ wStar) (fun _ ↦ wStar)
                  (fun _ ↦ ησStar) (fun _ ↦ ησStar) dir))) +
          cellArea c • (midpointCellRule.applyOn c
              (semidiscreteVolumeIntegrand P σ dσdφ PcellA pA dpθA dpφA) -
            midpointCellRule.applyOn c
              (semidiscreteVolumeIntegrand P σ dσdφ PcellB pB dpθB dpφB))) := by
    rw [semidiscreteRHSOrder2_def, semidiscreteRHS_def, semidiscreteRHSOrder2_def,
      semidiscreteRHS_def, ← smul_sub, add_sub_add_comm, ← Finset.sum_sub_distrib, ← smul_sub]
    congr 2
    refine Finset.sum_congr rfl fun dir _ ↦ ?_
    rw [← smul_sub]
  have hmax_div : max c.dθ c.dφ / cellArea c = 1 / min c.dθ c.dφ := by
    rw [cellArea_def]
    rcases le_total c.dθ c.dφ with h | h
    · rw [max_eq_right h, min_eq_left h]; field_simp [c.hdφ.ne']
    · rw [max_eq_left h, min_eq_right h]; field_simp [c.hdθ.ne']
  rw [hRHS_sub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  calc 1 / (P.R * cellArea c) * ‖_‖
      ≤ 1 / (P.R * cellArea c) * (4 * max c.dθ c.dφ * ((LnMax + 4 * δMax * LfMax) * eEdge) +
          cellArea c * (Lv * (2 * eVol + 2 * eGrad))) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hedge_sum hvol_diff))
          (by positivity)
    _ = (4 / P.R) * (LnMax + 4 * δMax * LfMax) * (eEdge * (max c.dθ c.dφ / cellArea c)) +
        (2 / P.R) * Lv * (eVol + eGrad) := by
        field_simp [hR_pos.ne', harea_pos.ne']
    _ = Cedge * (eEdge / min c.dθ c.dφ) + Cvol * (eVol + eGrad) := by
        rw [hmax_div, mul_one_div]

end Papers.arxiv_2510_16002
