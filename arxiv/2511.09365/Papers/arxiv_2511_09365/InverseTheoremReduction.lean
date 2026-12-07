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

public import Papers.arxiv_2511_09365.InverseTheoremReductionAux

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Reduction Steps for the Inverse Theorem (Dichotomy and Subdyadic Localization)

This module formalizes the remaining reduction steps in Section 5.2 of Green and Sawhney
(`arXiv:2511.09365v2`, lines 585–616) under standard Lean axioms, passing from the dyadic prime
slice output of `key_assump_to_dyadic_X` to the dichotomy `\label{eq304a}` vs `\label{eq304b}`
and then localizing `\label{eq304a}` to `\label{eq306e}`.

## Main declarations

* `dyadic_X_to_eq304a_or_eq304b`: introduces $\tilde{\Lambda}$ and $\Lambda_{\mathrm{per}}$,
  replaces $[p'_1, p'_2] \mid n$ by $p'_1 p'_2 \mid n$ via `coprimality_lem`, applies
  `logAvg_dilate`, and splits into `\label{eq304a}` or `\label{eq304b}` (`lines 585–602`).
* `eq304a_to_eq306e`: localizes $p'_1, p'_2$ to subdyadic blocks `almostPrimeSubblock` and
  localizes $n \in [N]$ to a uniform average on a subinterval $[a_I, b_I)$ (`lines 605–616`).

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`), Section 5.2:
* Lines 585–602: `dyadic_X_to_eq304a_or_eq304b`.
* Lines 605–616: `eq304a_to_eq306e`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_09365

open Finset

/-! ### 4. Step 2: Majorant Passage, Coprimality, Dilation, and Dichotomy -/

/-- Step 2 of Section 5.2 (lines 585–602): passes from the prime slice $I_p \subseteq [X, 2X)$
to the uniform majorant average with $\tilde{\Lambda}$, expands the square,
replaces $[p'_1, p'_2] \mid n$ by $p'_1 p'_2 \mid n$, applies
logarithmic dilation invariance, and splits via the triangle inequality into
`\label{eq304a}` or `\label{eq304b}`. -/
theorem dyadic_X_to_eq304a_or_eq304b {c_maj C_avg : ℝ} (hc_maj : 0 < c_maj) (hC_avg : 0 < C_avg) :
    ∃ (c_304 δ₀ : ℝ), 0 < c_304 ∧ 0 < δ₀ ∧ δ₀ < 1 / 2 ∧
      ∀ {δ : ℝ} {N k lam : ℕ} {P₁ P₂ P'₁ P'₂ : ℝ} {a b : Fin k → ℕ} {f₁ : ℤ → ℂ}
        {X : ℝ} {I_p : Finset ℕ} {tildeLam lamPer : ℤ → ℝ},
        0 < δ → δ ≤ δ₀ → 1 ≤ k →
        (k : ℝ) ≤ Real.log (Real.log (N : ℝ)) →
        1 / δ ≤ Real.log (Real.log (N : ℝ)) →
        (k : ℝ) ≤ δ ^ (-10 : ℤ) →
        Real.exp (Real.exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ))) ≤ P'₁ →
        P'₁ < P'₂ → P'₂ < P₁ → P₁ < P₂ →
        P₂ < Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) →
        P'₂ ^ 10 ≤ P₁ →
        1 ≤ lam → (lam : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) →
        (∀ ℓ, P'₁ ≤ (a ℓ : ℝ) ∧ (b ℓ : ℝ) < P'₂) →
        (∀ ℓ, (k : ℝ) * δ ^ (-(41 / 10 : ℝ)) ≤
          Real.log (Real.log (b ℓ : ℝ)) - Real.log (Real.log (a ℓ : ℝ))) →
        Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (Set.Icc (a ℓ₁) (b ℓ₁)) (Set.Icc (a ℓ₂) (b ℓ₂))) →
        IsOneBounded f₁ →
        P₁ ≤ X → X ≤ P₂ →
        I_p ⊆ ((Finset.Ico ⌈P₁⌉₊ ⌈P₂⌉₊).filter Nat.Prime) ∩ dyadicInterval X →
        I_p.Nonempty →
        (1 / 64 : ℝ) / Real.log X ≤ ∑ p ∈ I_p, ((p : ℝ)⁻¹) →
        δ ^ 2 / 2 ≤ (logAvg I_p (fun p ↦ logAvg (intervalIcc N) (fun n ↦
          ((‖logAvg (almostPrimeSet a b) (fun p' ↦
            if p' ∣ n then (p' : ℂ) * f₁ (((n / p' : ℕ) : ℤ) + (lam : ℤ) * (p : ℤ) * (p' : ℤ))
            else 0)‖ ^ 2 : ℝ) : ℂ)))).re →
        (∀ n : ℤ, 0 ≤ tildeLam n) →
        (∀ p ∈ dyadicInterval X, p.Prime → c_maj * Real.log X ≤ tildeLam (p : ℤ)) →
        (unifAvg (dyadicInterval X) (fun x ↦ (tildeLam (x : ℤ) : ℂ))).re ≤ C_avg →
        c_304 * δ ^ 2 ≤ ‖unifAvg (dyadicInterval X) (fun x ↦
          ((tildeLam (x : ℤ) - lamPer (x : ℤ) : ℝ) : ℂ) * logAvg (intervalIcc N) (fun n ↦
            logAvg (almostPrimeSet a b) (fun p₁ ↦ logAvg (almostPrimeSet a b) (fun p₂ ↦
              f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
                starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))))‖ ∨
        c_304 * δ ^ 2 ≤ ‖unifAvg (dyadicInterval X) (fun x ↦
          (lamPer (x : ℤ) : ℂ) * logAvg (intervalIcc N) (fun n ↦
            logAvg (almostPrimeSet a b) (fun p₁ ↦ logAvg (almostPrimeSet a b) (fun p₂ ↦
              f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
                starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))))‖ := by
  obtain ⟨δ_cop, _, hcop_lem⟩ := coprimality_lem
  obtain ⟨C_dil, hC_dil_pos, hdil⟩ := logAvg_dilate
  obtain ⟨K_err, hK_pos, hK_eq⟩ :
      ∃ K : ℝ, 0 < K ∧ K = 2 * C_avg + 2 * C_avg * C_dil * (56 : ℝ) ^ (14 : ℕ) :=
    ⟨_, by positivity, rfl⟩
  let δ₀ : ℝ :=
    min (min ((1 / 10 : ℝ) ^ (20 : ℕ)) δ_cop) (min (1 / 4 : ℝ) (c_maj / (512 * K_err + 1)))
  refine ⟨c_maj / 1024, δ₀, by positivity, by positivity,
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num), ?_⟩
  intro δ N k lam P₁ P₂ P'₁ P'₂ a b f₁ X I_p tildeLam lamPer hδ0 hδ_le hk hk_log hδ_log hk_δ
    hP'₁_exp hP'₁₂ hP'₂P₁ _hP₁₂ hP₂_exp _ _ _ hab_range hab_log hdisj hf₁ hPX hXP₂ hI_sub
    _hI_ne hI_inv hI_ge htilde_nn htilde_maj htilde_avg
  have hδ_20 : δ ≤ (1 / 10 : ℝ) ^ (20 : ℕ) :=
    hδ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_cop : δ ≤ δ_cop := hδ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_4 : δ ≤ 1 / 4 := hδ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_K : δ ≤ c_maj / (512 * K_err + 1) :=
    hδ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have herr_bd : K_err * δ ^ (4 : ℕ) ≤ (c_maj / 512) * δ ^ 2 := by
    have hδ_sq : δ ^ 2 ≤ δ := by nlinarith only [hδ0, hδ_4]
    have hKδ : K_err * δ ≤ c_maj / 512 := (mul_le_mul_of_nonneg_left hδ_K hK_pos.le).trans (by
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith only [hK_pos]) (by norm_num)]
      nlinarith only [hc_maj])
    calc K_err * δ ^ (4 : ℕ) = (K_err * δ ^ 2) * δ ^ 2 := by ring
      _ ≤ (K_err * δ) * δ ^ 2 := by gcongr
      _ ≤ (c_maj / 512) * δ ^ 2 := by gcongr
  obtain ⟨_, hN16, hlogN1, hP'₁_ee, ha_props, hp'_bds⟩ := inv_thm_param_bounds hδ0 hδ_20 hk hk_log
    hδ_log hP'₁_exp hP'₂P₁ (hPX.trans hXP₂) hP₂_exp hab_range hab_log
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  obtain ⟨_, hcop_bd⟩ := hcop_lem hδ0 hδ_cop hk hdisj (fun ℓ ↦ (ha_props ℓ).2.2) hab_log
  have hcop_δ4 : coprimeDefect (almostPrimeSet a b) ≤ δ ^ (4 : ℕ) :=
    hcop_bd.trans ((Real.rpow_le_rpow_of_exponent_ge hδ0 (by linarith only [hδ_4])
      (by norm_num : (4 : ℝ) ≤ 81 / 20)).trans_eq (Real.rpow_natCast _ _))
  have hX2 : 2 ≤ X := by
    have h1 := Real.add_one_le_exp (1 : ℝ)
    have h2 := Real.add_one_le_exp (Real.exp 1)
    linarith only [h1, h2, hP'₁_ee, hP'₁₂, hP'₂P₁, hPX]
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith only [hX2])
  obtain ⟨hdy_card1, _, hdy_card_hi⟩ := card_dyadicInterval_bounds_local hX2
  let mcP' := almostPrimeSet a b
  have hmcP'_pos : ∀ p' ∈ mcP', 1 ≤ p' := fun p' hp' ↦ (hp'_bds p' hp').1
  let inner : ℤ → ℕ → ℂ := fun x n ↦ logAvg mcP' (fun p' ↦
    if p' ∣ n then (p' : ℂ) * f₁ (((n / p' : ℕ) : ℤ) + (lam : ℤ) * x * (p' : ℤ)) else 0)
  let Φ_sq : ℤ → ℝ := fun x ↦ (logAvg (intervalIcc N) (fun n ↦ ((‖inner x n‖ ^ 2 : ℝ) : ℂ))).re
  have hΦ_nn : ∀ x : ℤ, 0 ≤ Φ_sq x := fun _ ↦
    logAvg_ofReal_re_nonneg (intervalIcc N) _ fun _ _ ↦ sq_nonneg _
  have havg_tilde : (c_maj / 256) * δ ^ 2 ≤
      (unifAvg (dyadicInterval X) (fun x ↦ ((tildeLam (x : ℤ) * Φ_sq (x : ℤ) : ℝ) : ℂ))).re := by
    have hI_ge' : δ ^ 2 / 2 ≤ (logAvg I_p (fun p ↦ (Φ_sq (p : ℤ) : ℂ))).re := by
      refine hI_ge.trans_eq (congrArg Complex.re (congrArg (logAvg I_p) (funext fun p ↦ ?_)))
      dsimp only [Φ_sq, inner]; rw [logAvg_ofReal, Complex.ofReal_re]
    rw [unifAvg_ofReal_re_eq]; rw [logAvg_ofReal_re_eq] at hI_ge'
    have hcard_pos : (0 : ℝ) < (dyadicInterval X).card := Nat.cast_pos.mpr (by omega)
    have hterm : ∀ p ∈ I_p, Φ_sq (p : ℤ) / (p : ℝ) ≤
        (X * c_maj * Real.log X)⁻¹ * (tildeLam (p : ℤ) * Φ_sq (p : ℤ)) := fun p hp ↦ by
      have hp_int := Finset.mem_inter.mp (hI_sub hp)
      have hp_maj := htilde_maj p hp_int.2 (Finset.mem_filter.mp hp_int.1).2
      calc Φ_sq (p : ℤ) / (p : ℝ)
          ≤ Φ_sq (p : ℤ) / X := div_le_div_of_nonneg_left (hΦ_nn _) (by linarith only [hX2])
              (mem_dyadicInterval.mp hp_int.2).1
        _ = (1 * Φ_sq (p : ℤ)) / X := by ring
        _ ≤ ((tildeLam (p : ℤ) / (c_maj * Real.log X)) * Φ_sq (p : ℤ)) / X := by
            have hdiv1 : 1 ≤ tildeLam (p : ℤ) / (c_maj * Real.log X) :=
              (one_le_div (mul_pos hc_maj hlogX_pos)).mpr hp_maj
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hdiv1 (hΦ_nn _)) (by linarith only [hX2])
        _ = (X * c_maj * Real.log X)⁻¹ * (tildeLam (p : ℤ) * Φ_sq (p : ℤ)) := by ring
    have hsum_I : ∑ p ∈ I_p, tildeLam (p : ℤ) * Φ_sq (p : ℤ) ≤
        ∑ x ∈ dyadicInterval X, tildeLam (x : ℤ) * Φ_sq (x : ℤ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (hI_sub.trans Finset.inter_subset_right)
        (fun x _ _ ↦ mul_nonneg (htilde_nn _) (hΦ_nn _))
    have hnum_le : ∑ p ∈ I_p, Φ_sq (p : ℤ) / (p : ℝ) ≤
        (X * c_maj * Real.log X)⁻¹ * ∑ x ∈ dyadicInterval X, tildeLam (x : ℤ) * Φ_sq (x : ℤ) := by
      calc ∑ p ∈ I_p, Φ_sq (p : ℤ) / (p : ℝ)
          ≤ ∑ p ∈ I_p, (X * c_maj * Real.log X)⁻¹ * (tildeLam (p : ℤ) * Φ_sq (p : ℤ)) :=
            Finset.sum_le_sum hterm
        _ = (X * c_maj * Real.log X)⁻¹ * ∑ p ∈ I_p, tildeLam (p : ℤ) * Φ_sq (p : ℤ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ _ := by gcongr
    have hcoeff : ((X * c_maj * Real.log X)⁻¹) / ((1 / 64 : ℝ) / Real.log X) ≤
        (128 / c_maj) * ((dyadicInterval X).card : ℝ)⁻¹ := by
      have hrew : ((X * c_maj * Real.log X)⁻¹) / ((1 / 64 : ℝ) / Real.log X) =
          (64 / c_maj) * X⁻¹ := by
        have hX0 : X ≠ 0 := by linarith only [hX2]
        field_simp [hX0, hc_maj.ne', hlogX_pos.ne']
      rw [hrew, show (128 / c_maj) * ((dyadicInterval X).card : ℝ)⁻¹ =
          (64 / c_maj) * (2 * ((dyadicInterval X).card : ℝ)⁻¹) by ring]
      gcongr; rw [le_mul_inv_iff₀ hcard_pos, inv_mul_le_iff₀ (by linarith only [hX2])]
      linarith only [hdy_card_hi]
    have hsum_nn : 0 ≤ ∑ x ∈ dyadicInterval X, tildeLam (x : ℤ) * Φ_sq (x : ℤ) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (htilde_nn _) (hΦ_nn _)
    have h3 := (div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦
      div_nonneg (hΦ_nn _) (Nat.cast_nonneg _)) (div_pos (by norm_num) hlogX_pos) hI_inv).trans
      (div_le_div_of_nonneg_right hnum_le (div_pos (by norm_num) hlogX_pos).le)
    have h4 : ((X * c_maj * Real.log X)⁻¹ *
          ∑ x ∈ dyadicInterval X, tildeLam (x : ℤ) * Φ_sq (x : ℤ)) / ((1 / 64 : ℝ) / Real.log X) ≤
        (128 / c_maj) * (((dyadicInterval X).card : ℝ)⁻¹ *
          ∑ x ∈ dyadicInterval X, tildeLam (x : ℤ) * Φ_sq (x : ℤ)) := by
      let S_x : ℝ := ∑ x ∈ dyadicInterval X, tildeLam (x : ℤ) * Φ_sq (x : ℤ)
      change ((X * c_maj * Real.log X)⁻¹ * S_x) / ((1 / 64 : ℝ) / Real.log X) ≤
        (128 / c_maj) * (((dyadicInterval X).card : ℝ)⁻¹ * S_x)
      have hS_nn : 0 ≤ S_x := hsum_nn
      calc ((X * c_maj * Real.log X)⁻¹ * S_x) / ((1 / 64 : ℝ) / Real.log X)
          = (((X * c_maj * Real.log X)⁻¹) / ((1 / 64 : ℝ) / Real.log X)) * S_x := by ring
        _ ≤ ((128 / c_maj) * ((dyadicInterval X).card : ℝ)⁻¹) * S_x := by gcongr
        _ = (128 / c_maj) * (((dyadicInterval X).card : ℝ)⁻¹ * S_x) := by ring
    have h5 := mul_le_mul_of_nonneg_left (hI_ge'.trans (h3.trans h4))
      (show (0 : ℝ) ≤ c_maj / 128 by positivity)
    calc (c_maj / 256) * δ ^ 2 = (c_maj / 128) * (δ ^ 2 / 2) := by ring
      _ ≤ (c_maj / 128) * ((128 / c_maj) * _) := h5
      _ = _ := by field_simp [hc_maj.ne']
  let B₁ : ℕ → ℂ := fun x ↦ logAvg (intervalIcc N) (fun n ↦ logAvg mcP' (fun p₁ ↦ logAvg mcP'
    (fun p₂ ↦ if Nat.lcm p₁ p₂ ∣ n then ((p₁ * p₂ : ℕ) : ℂ) *
      (f₁ (((n / p₁ : ℕ) : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
        starRingEnd ℂ (f₁ (((n / p₂ : ℕ) : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))) else 0)))
  let B₂ : ℕ → ℂ := fun x ↦ logAvg (intervalIcc N) (fun n ↦ logAvg mcP' (fun p₁ ↦ logAvg mcP'
    (fun p₂ ↦ if p₁ * p₂ ∣ n then ((p₁ * p₂ : ℕ) : ℂ) *
      (f₁ (((n / p₁ : ℕ) : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
        starRingEnd ℂ (f₁ (((n / p₂ : ℕ) : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))) else 0)))
  let E : ℕ → ℂ := fun x ↦ logAvg (intervalIcc N) (fun n ↦ logAvg mcP' (fun p₁ ↦ logAvg mcP'
    (fun p₂ ↦ f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
      starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ))))))
  have hB₁_eq : ∀ x : ℕ, ((Φ_sq (x : ℤ) : ℝ) : ℂ) = B₁ x := fun x ↦ by
    have hlogR : ((Φ_sq (x : ℤ) : ℝ) : ℂ) =
        logAvg (intervalIcc N) (fun n ↦ ((‖inner (x : ℤ) n‖ ^ 2 : ℝ) : ℂ)) := by
      dsimp only [Φ_sq]; rw [logAvg_ofReal, Complex.ofReal_re]
    rw [hlogR]; refine congrArg (logAvg (intervalIcc N)) (funext fun n ↦ ?_)
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    dsimp only [inner]; rw [star_logAvg, logAvg_mul_logAvg]
    refine congrArg (logAvg mcP') (funext fun p₁ ↦ congrArg (logAvg mcP') (funext fun p₂ ↦ ?_))
    by_cases h1 : p₁ ∣ n <;> by_cases h2 : p₂ ∣ n
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.lcm_dvd h1 h2) h)]
      simp only [map_mul, Complex.conj_natCast, Nat.cast_mul]; ring
    · have hlcm : ¬ Nat.lcm p₁ p₂ ∣ n := fun h ↦ h2 ((Nat.dvd_lcm_right p₁ p₂).trans h)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hlcm), map_zero, mul_zero]
    · have hlcm : ¬ Nat.lcm p₁ p₂ ∣ n := fun h ↦ h1 ((Nat.dvd_lcm_left p₁ p₂).trans h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hlcm), zero_mul]
    · have hlcm : ¬ Nat.lcm p₁ p₂ ∣ n := fun h ↦ h1 ((Nat.dvd_lcm_left p₁ p₂).trans h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hlcm), zero_mul]
  have hB₁_B₂ : ∀ x : ℕ, ‖B₁ x - B₂ x‖ ≤ 2 * δ ^ (4 : ℕ) := fun x ↦ by
    have hsub : B₁ x - B₂ x = logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
        logAvg (intervalIcc N) (fun n ↦
          (if Nat.lcm p₁ p₂ ∣ n then ((p₁ * p₂ : ℕ) : ℂ) *
            (f₁ (((n / p₁ : ℕ) : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
              starRingEnd ℂ (f₁ (((n / p₂ : ℕ) : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))) else 0) -
          (if p₁ * p₂ ∣ n then ((p₁ * p₂ : ℕ) : ℂ) *
            (f₁ (((n / p₁ : ℕ) : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
              starRingEnd ℂ (f₁ (((n / p₂ : ℕ) : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ))))
            else 0)))) := by
      dsimp only [B₁, B₂]
      rw [logAvg_comm_three (intervalIcc N) mcP' mcP',
        logAvg_comm_three (intervalIcc N) mcP' mcP', ← logAvg_sub]
      refine congrArg (logAvg mcP') (funext fun p₁ ↦ ?_)
      rw [← logAvg_sub]; refine congrArg (logAvg mcP') (funext fun p₂ ↦ (logAvg_sub _ _ _).symm)
    let M : ℕ → ℕ → ℕ → ℝ := fun p₁ p₂ n ↦ ((p₁ * p₂ : ℕ) : ℝ) *
      |(if Nat.lcm p₁ p₂ ∣ n then (1 : ℝ) else 0) - (if p₁ * p₂ ∣ n then (1 : ℝ) else 0)|
    have hpt : ∀ p₁ p₂ n, ‖(if Nat.lcm p₁ p₂ ∣ n then ((p₁ * p₂ : ℕ) : ℂ) *
          (f₁ (((n / p₁ : ℕ) : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
            starRingEnd ℂ (f₁ (((n / p₂ : ℕ) : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))) else 0) -
        (if p₁ * p₂ ∣ n then ((p₁ * p₂ : ℕ) : ℂ) *
          (f₁ (((n / p₁ : ℕ) : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
            starRingEnd ℂ (f₁ (((n / p₂ : ℕ) : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))) else 0)‖ ≤
        M p₁ p₂ n := fun p₁ p₂ n ↦ by
      let F : ℂ := f₁ (((n / p₁ : ℕ) : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
        starRingEnd ℂ (f₁ (((n / p₂ : ℕ) : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))
      have hF1 : ‖F‖ ≤ 1 := by
        dsimp only [F]; rw [norm_mul, Complex.norm_conj]
        exact (mul_le_mul (hf₁ _) (hf₁ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have hrew : (if Nat.lcm p₁ p₂ ∣ n then ((p₁ * p₂ : ℕ) : ℂ) * F else 0) -
          (if p₁ * p₂ ∣ n then ((p₁ * p₂ : ℕ) : ℂ) * F else 0) = ((p₁ * p₂ : ℕ) : ℂ) *
            (((if Nat.lcm p₁ p₂ ∣ n then (1 : ℝ) else 0) -
              (if p₁ * p₂ ∣ n then (1 : ℝ) else 0) : ℝ) : ℂ) * F := by
        by_cases h1 : Nat.lcm p₁ p₂ ∣ n <;> by_cases h2 : p₁ * p₂ ∣ n <;> simp [h1, h2]
      rw [hrew, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        mul_assoc]
      calc ((p₁ * p₂ : ℕ) : ℝ) * (|_ - _| * ‖F‖) ≤ ((p₁ * p₂ : ℕ) : ℝ) * (|_ - _| * 1) := by gcongr
        _ = M p₁ p₂ n := by dsimp only [M]; ring
    have hnbd := norm_logAvg_double_re_le mcP' hmcP'_pos (r := fun p₁ p₂ ↦ (logAvg (intervalIcc N)
        (fun n ↦ (M p₁ p₂ n : ℂ))).re) fun p₁ _ p₂ _ ↦
      norm_logAvg_le_re (intervalIcc N) (fun _ hn ↦ (mem_intervalIcc.mp hn).1) fun n _ ↦ hpt p₁ p₂ n
    have hMrew : (logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
        ((logAvg (intervalIcc N) (fun n ↦ (M p₁ p₂ n : ℂ))).re : ℂ)))).re =
        (logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
          logAvg (intervalIcc N) (fun n ↦ (M p₁ p₂ n : ℂ))))).re := by
      congr 1; refine congrArg (logAvg mcP') (funext fun p₁ ↦ congrArg (logAvg mcP')
        (funext fun p₂ ↦ by rw [logAvg_ofReal, Complex.ofReal_re]))
    rw [hsub]; rw [hMrew] at hnbd
    exact hnbd.trans ((logAvg_lcm_sub_mul_dvd_le hN1 hmcP'_pos).trans (by gcongr))
  have hB₂_E : ∀ x : ℕ, ‖B₂ x - E x‖ ≤ 2 * C_dil * (56 : ℝ) ^ (14 : ℕ) * δ ^ (4 : ℕ) := fun x ↦ by
    have hsub : B₂ x - E x = logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
        logAvg (intervalIcc N) (fun n ↦ if p₁ * p₂ ∣ n then ((p₁ * p₂ : ℕ) : ℂ) *
          (f₁ (((n / p₁ : ℕ) : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
            starRingEnd ℂ (f₁ (((n / p₂ : ℕ) : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))) else 0) -
        logAvg (intervalIcc N) (fun n ↦
          f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
            starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))) := by
      dsimp only [B₂, E]
      rw [logAvg_comm_three (intervalIcc N) mcP' mcP',
        logAvg_comm_three (intervalIcc N) mcP' mcP', ← logAvg_sub]
      refine congrArg (logAvg mcP') (funext fun p₁ ↦ (logAvg_sub _ _ _).symm)
    rw [hsub]
    refine norm_logAvg_le mcP' hmcP'_pos _ (by positivity) fun p₁ hp₁ ↦
      norm_logAvg_le mcP' hmcP'_pos _ (by positivity) fun p₂ hp₂ ↦ ?_
    let Fx : ℤ → ℂ := fun m ↦ f₁ (m * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
      starRingEnd ℂ (f₁ (m * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))
    have hFx : IsOneBounded Fx := fun m ↦ by
      dsimp only [Fx]; rw [norm_mul, Complex.norm_conj]
      exact (mul_le_mul (hf₁ _) (hf₁ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hp1 := hmcP'_pos p₁ hp₁; have hp2 := hmcP'_pos p₂ hp₂
    have hrew : logAvg (intervalIcc N) (fun n ↦ if p₁ * p₂ ∣ n then ((p₁ * p₂ : ℕ) : ℂ) *
          (f₁ (((n / p₁ : ℕ) : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
            starRingEnd ℂ (f₁ (((n / p₂ : ℕ) : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))) else 0) =
        logAvg (intervalIcc N) (fun n ↦ if p₁ * p₂ ∣ n then ((p₁ * p₂ : ℕ) : ℂ) *
          Fx ((n / (p₁ * p₂) : ℕ) : ℤ) else 0) := by
      refine congrArg (logAvg (intervalIcc N)) (funext fun n ↦ ?_)
      by_cases hdvd : p₁ * p₂ ∣ n
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h)]
        have hq := Nat.mul_div_cancel' hdvd
        have hdiv1 : n / p₁ = (n / (p₁ * p₂)) * p₂ := by
          calc n / p₁ = (p₁ * (p₂ * (n / (p₁ * p₂)))) / p₁ := by rw [← mul_assoc, hq]
            _ = (n / (p₁ * p₂)) * p₂ := by rw [Nat.mul_div_right _ hp1, mul_comm]
        have hdiv2 : n / p₂ = (n / (p₁ * p₂)) * p₁ := by
          calc n / p₂ = (p₂ * (p₁ * (n / (p₁ * p₂)))) / p₂ := by
                  rw [← mul_assoc, mul_comm p₂ p₁, hq]
            _ = (n / (p₁ * p₂)) * p₁ := by rw [Nat.mul_div_right _ hp2, mul_comm]
        dsimp only [Fx]; rw [hdiv1, hdiv2]; push_cast; rfl
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd)]
    have hdil_bd := hdil hN2 (Nat.mul_pos hp1 hp2) hFx
    rw [logAvg_sub, norm_sub_rev, ← hrew] at hdil_bd
    have hlogq : Real.log ((p₁ * p₂ : ℕ) : ℝ) ≤ 2 * (k : ℝ) * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (by omega))
        (Nat.cast_ne_zero.mpr (by omega))]
      linarith only [(hp'_bds p₁ hp₁).2, (hp'_bds p₂ hp₂).2]
    have hdl := dilate_log_bound (c := 2) hδ0 (by norm_num) hlogN1 hδ_log hk_δ hlogq
    calc ‖logAvg (intervalIcc N) _ - logAvg (intervalIcc N) (fun n ↦ Fx (n : ℤ))‖
        ≤ C_dil * Real.log ((p₁ * p₂ : ℕ) : ℝ) / Real.log (N : ℝ) := hdil_bd
      _ = C_dil * (Real.log ((p₁ * p₂ : ℕ) : ℝ) / Real.log (N : ℝ)) := by ring
      _ ≤ C_dil * (2 * (56 : ℝ) ^ (14 : ℕ) * δ ^ (4 : ℕ)) := by gcongr
      _ = 2 * C_dil * (56 : ℝ) ^ (14 : ℕ) * δ ^ (4 : ℕ) := by ring
  have havg_E_ge : (c_maj / 512) * δ ^ 2 ≤
      ‖unifAvg (dyadicInterval X) (fun x ↦ (tildeLam (x : ℤ) : ℂ) * E x)‖ := by
    have havg_B₁ : (c_maj / 256) * δ ^ 2 ≤
        ‖unifAvg (dyadicInterval X) (fun x ↦ (tildeLam (x : ℤ) : ℂ) * B₁ x)‖ := by
      have heq : unifAvg (dyadicInterval X) (fun x ↦ (tildeLam (x : ℤ) : ℂ) * B₁ x) =
          unifAvg (dyadicInterval X) (fun x ↦ ((tildeLam (x : ℤ) * Φ_sq (x : ℤ) : ℝ) : ℂ)) := by
        refine congrArg (unifAvg (dyadicInterval X)) (funext fun x ↦ ?_)
        rw [← hB₁_eq x]; push_cast; rfl
      rw [heq]; exact havg_tilde.trans (Complex.re_le_norm _)
    have hdiff_le : ‖unifAvg (dyadicInterval X) (fun x ↦ (tildeLam (x : ℤ) : ℂ) * B₁ x) -
        unifAvg (dyadicInterval X) (fun x ↦ (tildeLam (x : ℤ) : ℂ) * E x)‖ ≤
        (c_maj / 512) * δ ^ 2 := by
      have hsub : unifAvg (dyadicInterval X) (fun x ↦ (tildeLam (x : ℤ) : ℂ) * B₁ x) -
          unifAvg (dyadicInterval X) (fun x ↦ (tildeLam (x : ℤ) : ℂ) * E x) =
          unifAvg (dyadicInterval X) (fun x ↦ (tildeLam (x : ℤ) : ℂ) * (B₁ x - E x)) := by
        rw [unifAvg_def, unifAvg_def, unifAvg_def, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hsub]
      have h1 : ‖unifAvg (dyadicInterval X) (fun x ↦ (tildeLam (x : ℤ) : ℂ) * (B₁ x - E x))‖ ≤
          (unifAvg (dyadicInterval X) (fun x ↦
            ((tildeLam (x : ℤ) * ((2 + 2 * C_dil * (56 : ℝ) ^ (14 : ℕ)) * δ ^ (4 : ℕ)) : ℝ) :
              ℂ))).re := by
        refine norm_unifAvg_le_re (dyadicInterval X) fun x _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (htilde_nn _)]
        have htri := (norm_sub_le_norm_sub_add_norm_sub (B₁ x) (B₂ x) (E x)).trans
          (add_le_add (hB₁_B₂ x) (hB₂_E x))
        have htri' : ‖B₁ x - E x‖ ≤ (2 + 2 * C_dil * (56 : ℝ) ^ (14 : ℕ)) * δ ^ (4 : ℕ) := by
          linarith only [htri]
        gcongr; exact htilde_nn _
      have h2 : (unifAvg (dyadicInterval X) (fun x ↦
            ((tildeLam (x : ℤ) * ((2 + 2 * C_dil * (56 : ℝ) ^ (14 : ℕ)) * δ ^ (4 : ℕ)) : ℝ) :
              ℂ))).re = (unifAvg (dyadicInterval X) (fun x ↦ (tildeLam (x : ℤ) : ℂ))).re *
            ((2 + 2 * C_dil * (56 : ℝ) ^ (14 : ℕ)) * δ ^ (4 : ℕ)) := by
        simp only [unifAvg_ofReal_re_eq, ← Finset.sum_mul]; ring
      rw [h2] at h1
      have h3 : (unifAvg (dyadicInterval X) (fun x ↦ (tildeLam (x : ℤ) : ℂ))).re *
            ((2 + 2 * C_dil * (56 : ℝ) ^ (14 : ℕ)) * δ ^ (4 : ℕ)) ≤ K_err * δ ^ (4 : ℕ) :=
        (mul_le_mul_of_nonneg_right htilde_avg (by positivity)).trans_eq (by rw [hK_eq]; ring)
      exact h1.trans (h3.trans herr_bd)
    linarith only [havg_B₁, hdiff_le, norm_le_norm_add_norm_sub'
      (unifAvg (dyadicInterval X) (fun x ↦ (tildeLam (x : ℤ) : ℂ) * B₁ x))
      (unifAvg (dyadicInterval X) (fun x ↦ (tildeLam (x : ℤ) : ℂ) * E x))]
  have hsplit : unifAvg (dyadicInterval X) (fun x ↦ (tildeLam (x : ℤ) : ℂ) * E x) =
      unifAvg (dyadicInterval X) (fun x ↦ ((tildeLam (x : ℤ) - lamPer (x : ℤ) : ℝ) : ℂ) * E x) +
      unifAvg (dyadicInterval X) (fun x ↦ (lamPer (x : ℤ) : ℂ) * E x) := by
    rw [← unifAvg_add]; refine congrArg (unifAvg (dyadicInterval X)) (funext fun x ↦ ?_)
    push_cast; ring
  have htri := havg_E_ge.trans (hsplit ▸ norm_add_le _ _)
  by_contra! hboth
  linarith only [htri, hboth.1, hboth.2]

/-! ### 5. Step 3: Subdyadic Foliation and Interval Localization (`eq304a_to_eq306e`) -/

/-- Step 3 of Section 5.2 (lines 605–616): localizes `\label{eq304a}` to subdyadic almost-prime
blocks `almostPrimeSubblock a b j₁` and `almostPrimeSubblock a b j₂`, truncates small $n \le N'
= \lfloor \exp((\log N)^{3/4}) \rfloor$, partitions
$(N', N]$ into intervals of length $\ge \exp((\log N)^{1/2})$, and replaces the logarithmic
average over $n \in [a_I, b_I)$ by a uniform average. -/
theorem eq304a_to_eq306e {c_304 C_diff B_diff : ℝ} (hc_304 : 0 < c_304) (hC_diff : 0 < C_diff)
    (hB_diff : 1 ≤ B_diff) {C₂ : ℕ} (hC₂ : 1 ≤ C₂) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧
      ∀ {δ : ℝ} {N k lam : ℕ} {P₁ P₂ P'₁ P'₂ : ℝ} {a b : Fin k → ℕ} {f₁ : ℤ → ℂ}
        {X : ℝ} {ψ : ℤ → ℝ},
        0 < δ → δ ≤ δ₀ → 1 ≤ k →
        (k : ℝ) ≤ Real.log (Real.log (N : ℝ)) →
        1 / δ ≤ Real.log (Real.log (N : ℝ)) →
        (k : ℝ) ≤ δ ^ (-10 : ℤ) →
        Real.exp (Real.exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ))) ≤ P'₁ →
        P'₁ < P'₂ → P'₂ < P₁ → P₁ < P₂ →
        P₂ < Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) →
        P'₂ ^ 10 ≤ P₁ →
        1 ≤ lam → (lam : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) →
        (∀ ℓ, P'₁ ≤ (a ℓ : ℝ) ∧ (b ℓ : ℝ) < P'₂) →
        (∀ ℓ, (k : ℝ) * δ ^ (-(41 / 10 : ℝ)) ≤
          Real.log (Real.log (b ℓ : ℝ)) - Real.log (Real.log (a ℓ : ℝ))) →
        Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (Set.Icc (a ℓ₁) (b ℓ₁)) (Set.Icc (a ℓ₂) (b ℓ₂))) →
        IsOneBounded f₁ →
        P₁ ≤ X → X ≤ P₂ →
        (unifAvg (dyadicInterval X) (fun x ↦ ((|ψ (x : ℤ)| : ℝ) : ℂ))).re ≤
          C_diff * (Real.log (⌊δ ^ (-(C₂ : ℝ))⌋₊ : ℝ)) ^ B_diff →
        c_304 * δ ^ 2 ≤ ‖unifAvg (dyadicInterval X) (fun x ↦
          (ψ (x : ℤ) : ℂ) * logAvg (intervalIcc N) (fun n ↦
            logAvg (almostPrimeSet a b) (fun p₁ ↦ logAvg (almostPrimeSet a b) (fun p₂ ↦
              f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
                starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))))‖ →
        ∃ (j₁ j₂ : Fin k → ℕ) (a_I b_I : ℕ),
          (∀ ℓ, j₁ ℓ < subdyadicSteps k (a ℓ) (b ℓ)) ∧
          (∀ ℓ, j₂ ℓ < subdyadicSteps k (a ℓ) (b ℓ)) ∧
          (almostPrimeSubblock a b j₁).Nonempty ∧
          (almostPrimeSubblock a b j₂).Nonempty ∧
          (almostPrimeSubblock a b j₁ ⊆
            dyadicInterval (∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j₁ ℓ) : ℝ))) ∧
          (almostPrimeSubblock a b j₂ ⊆
            dyadicInterval (∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j₂ ℓ) : ℝ))) ∧
          Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint
            (Set.Ico (subdyadicPoint k (a ℓ₁) (b ℓ₁) (j₁ ℓ₁) : ℝ)
              ((1 + subdyadicEta k (a ℓ₁) (b ℓ₁) (j₁ ℓ₁)) *
                (subdyadicPoint k (a ℓ₁) (b ℓ₁) (j₁ ℓ₁) : ℝ)))
            (Set.Ico (subdyadicPoint k (a ℓ₂) (b ℓ₂) (j₁ ℓ₂) : ℝ)
              ((1 + subdyadicEta k (a ℓ₂) (b ℓ₂) (j₁ ℓ₂)) *
                (subdyadicPoint k (a ℓ₂) (b ℓ₂) (j₁ ℓ₂) : ℝ)))) ∧
          Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint
            (Set.Ico (subdyadicPoint k (a ℓ₁) (b ℓ₁) (j₂ ℓ₁) : ℝ)
              ((1 + subdyadicEta k (a ℓ₁) (b ℓ₁) (j₂ ℓ₁)) *
                (subdyadicPoint k (a ℓ₁) (b ℓ₁) (j₂ ℓ₁) : ℝ)))
            (Set.Ico (subdyadicPoint k (a ℓ₂) (b ℓ₂) (j₂ ℓ₂) : ℝ)
              ((1 + subdyadicEta k (a ℓ₂) (b ℓ₂) (j₂ ℓ₂)) *
                (subdyadicPoint k (a ℓ₂) (b ℓ₂) (j₂ ℓ₂) : ℝ)))) ∧
          1 ≤ a_I ∧ a_I < b_I ∧ b_I ≤ N + 1 ∧
          Real.exp ((Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) ≤ ((b_I - a_I : ℕ) : ℝ) ∧
          (c_304 / 16) * δ ^ 2 ≤ (unifAvg (almostPrimeSubblock a b j₁) (fun p₁ ↦
            unifAvg (almostPrimeSubblock a b j₂) (fun p₂ ↦
              (‖unifAvg (dyadicInterval X) (fun x ↦ (ψ (x : ℤ) : ℂ) *
                unifAvg (Finset.Ico a_I b_I) (fun n ↦
                  f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
                    starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) +
                      (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ : ℂ)))).re := by
  obtain ⟨δ_cop, _, hcop_lem⟩ := coprimality_lem
  let mB : ℕ := ⌈B_diff⌉₊
  let nExp : ℕ := mB + 4
  have hmB1 : 1 ≤ mB := Nat.ceil_pos.mpr (by linarith only [hB_diff])
  obtain ⟨K₃, hK₃_pos, hK₃_eq⟩ : ∃ K : ℝ, 0 < K ∧
      K = 4 * C_diff * (C₂ : ℝ) ^ mB * (4 * (nExp : ℝ)) ^ nExp := ⟨_, by positivity, rfl⟩
  let δ₀ : ℝ :=
    min (min ((1 / 10 : ℝ) ^ (20 : ℕ)) δ_cop) (min (1 / 4 : ℝ) ((c_304 / 16) / (K₃ + 1)))
  refine ⟨δ₀, by positivity,
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num), ?_⟩
  intro δ N k lam P₁ P₂ P'₁ P'₂ a b f₁ X ψ hδ0 hδ_le hk hk_log hδ_log _hk_δ
    hP'₁_exp _hP'₁₂ hP'₂P₁ _hP₁₂ hP₂_exp _ _ _ hab_range hab_log hdisj hf₁ hPX hXP₂ hψ_avg h304a
  have hδ_20 : δ ≤ (1 / 10 : ℝ) ^ (20 : ℕ) :=
    hδ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_cop : δ ≤ δ_cop := hδ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_4 : δ ≤ 1 / 4 := hδ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_K : δ ≤ (c_304 / 16) / (K₃ + 1) :=
    hδ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hloglogN, hN16, hu1, _, ha_props, hp'_bds⟩ := inv_thm_param_bounds hδ0 hδ_20 hk hk_log
    hδ_log hP'₁_exp hP'₂P₁ (hPX.trans hXP₂) hP₂_exp hab_range hab_log
  obtain ⟨halmost_ne, _⟩ := hcop_lem hδ0 hδ_cop hk hdisj (fun ℓ ↦ (ha_props ℓ).2.2) hab_log
  let mcP' := almostPrimeSet a b
  have hmcP'_pos : ∀ p' ∈ mcP', 1 ≤ p' := fun p' hp' ↦ (hp'_bds p' hp').1
  let G : ℕ → ℕ → ℕ → ℕ → ℂ := fun x n p₁ p₂ ↦
    f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
      starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))
  have hG1 : ∀ x n p₁ p₂, ‖G x n p₁ p₂‖ ≤ 1 := fun _ _ _ _ ↦ by
    dsimp only [G]; rw [norm_mul, Complex.norm_conj]
    exact (mul_le_mul (hf₁ _) (hf₁ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  let Φ₁ : ℕ → ℕ → ℝ := fun p₁ p₂ ↦ ‖unifAvg (dyadicInterval X) (fun x ↦
    (ψ (x : ℤ) : ℂ) * logAvg (intervalIcc N) (fun n ↦ G x n p₁ p₂))‖
  have hcomm_304a : unifAvg (dyadicInterval X) (fun x ↦ (ψ (x : ℤ) : ℂ) *
      logAvg (intervalIcc N) (fun n ↦ logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦ G x n p₁ p₂)))) =
      logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦ unifAvg (dyadicInterval X) (fun x ↦
        (ψ (x : ℤ) : ℂ) * logAvg (intervalIcc N) (fun n ↦ G x n p₁ p₂)))) := by
    have h1 : unifAvg (dyadicInterval X) (fun x ↦ (ψ (x : ℤ) : ℂ) *
        logAvg (intervalIcc N) (fun n ↦
          logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦ G x n p₁ p₂)))) =
        unifAvg (dyadicInterval X) (fun x ↦ logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
          (ψ (x : ℤ) : ℂ) * logAvg (intervalIcc N) (fun n ↦ G x n p₁ p₂)))) := by
      refine congrArg (unifAvg (dyadicInterval X)) (funext fun x ↦ ?_)
      rw [logAvg_comm_three, ← logAvg_const_mul]
      exact congrArg (logAvg mcP') (funext fun p₁ ↦ (logAvg_const_mul _ _ _).symm)
    rw [h1, ← logAvg_unifAvg_comm]
    exact congrArg (logAvg mcP') (funext fun p₁ ↦ (logAvg_unifAvg_comm _ _ _).symm)
  have hΦ₁_log : c_304 * δ ^ 2 ≤
      (logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦ (Φ₁ p₁ p₂ : ℂ)))).re := by
    rw [hcomm_304a] at h304a
    exact h304a.trans (norm_logAvg_double_re_le mcP' hmcP'_pos fun _ _ _ _ ↦ le_rfl)
  obtain ⟨j₁, j₂, hj₁_lt, hj₂_lt, hj₁_ne, hj₂_ne, hj₁_dy, hj₂_dy, hj₁_disj, hj₂_disj, hsub_ge⟩ :=
    exists_subdyadic_almostPrime_pair hk (fun ℓ ↦ (ha_props ℓ).1) (fun ℓ ↦ (ha_props ℓ).2.1)
      hdisj halmost_ne (Φ := Φ₁) (fun _ _ ↦ norm_nonneg _)
  let P₁' := almostPrimeSubblock a b j₁
  let P₂' := almostPrimeSubblock a b j₂
  have hP₁₂_ge : (c_304 / 4) * δ ^ 2 ≤
      (unifAvg P₁' (fun p₁ ↦ unifAvg P₂' (fun p₂ ↦ (Φ₁ p₁ p₂ : ℂ)))).re := by
    calc (c_304 / 4) * δ ^ 2 = (1 / 4 : ℝ) * (c_304 * δ ^ 2) := by ring
      _ ≤ (1 / 4 : ℝ) * (logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦ (Φ₁ p₁ p₂ : ℂ)))).re := by
          gcongr
      _ ≤ _ := hsub_ge
  let u : ℝ := Real.log (N : ℝ)
  have hu_pos : 0 < u := by linarith only [hu1]
  have hu_ge_exp : Real.exp ((10 : ℝ) ^ (20 : ℕ)) ≤ u :=
    (Real.exp_le_exp.mpr hloglogN).trans_eq (Real.exp_log hu_pos)
  have hu_65 : (65536 : ℝ) ≤ u := by
    have h1 := Real.add_one_le_exp ((10 : ℝ) ^ (20 : ℕ))
    linarith only [h1, hu_ge_exp, show (65536 : ℝ) ≤ (10 : ℝ) ^ (20 : ℕ) + 1 by norm_num]
  have hu14 : 16 ≤ u ^ (1 / 4 : ℝ) := by
    calc (16 : ℝ) = ((16 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ u ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith only [hu_65]) (by norm_num)
  have hQ_err : C_diff * (Real.log (⌊δ ^ (-(C₂ : ℝ))⌋₊ : ℝ)) ^ B_diff *
      (4 * u ^ (-(1 / 4 : ℝ))) ≤ (c_304 / 16) * δ ^ 2 := by
    let Q : ℕ := ⌊δ ^ (-(C₂ : ℝ))⌋₊
    have hQ_ge4 : (4 : ℝ) ≤ δ ^ (-(C₂ : ℝ)) := by
      have h1 : δ ^ (C₂ : ℝ) ≤ δ ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hδ0 (by linarith only [hδ_4]) (by exact_mod_cast hC₂)
      rw [Real.rpow_one] at h1
      rw [Real.rpow_neg hδ0.le]
      exact (show (4 : ℝ) ≤ δ⁻¹ by rw [le_inv_comm₀ (by norm_num) hδ0]; linarith only [hδ_4]).trans
        (inv_anti₀ (Real.rpow_pos_of_pos hδ0 _) h1)
    have hQ4 : 4 ≤ Q := Nat.le_floor hQ_ge4
    have hlogQ1 : 1 ≤ Real.log (Q : ℝ) := by
      have h1 : Real.exp 1 ≤ (Q : ℝ) := by
        have := Real.exp_one_lt_d9
        have : (4 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ4
        linarith only [‹Real.exp 1 < 2.7182818286›, this]
      have h2 := Real.log_le_log (Real.exp_pos 1) h1
      rwa [Real.log_exp] at h2
    have hlogQ_le : Real.log (Q : ℝ) ≤ (C₂ : ℝ) / δ := by
      have h1 : Real.log (Q : ℝ) ≤ Real.log (δ ^ (-(C₂ : ℝ))) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) (Nat.floor_le (by positivity))
      rw [Real.log_rpow hδ0, show -(C₂ : ℝ) * Real.log δ = (C₂ : ℝ) * Real.log δ⁻¹ by
        rw [Real.log_inv]; ring] at h1
      have h2 := (Real.log_le_sub_one_of_pos (inv_pos.mpr hδ0)).trans (by linarith : δ⁻¹ - 1 ≤ δ⁻¹)
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans_eq (by ring))
    have hlogQ_pow : (Real.log (Q : ℝ)) ^ B_diff ≤ (C₂ : ℝ) ^ mB * δ ^ (-(mB : ℤ)) := by
      calc (Real.log (Q : ℝ)) ^ B_diff
          ≤ (Real.log (Q : ℝ)) ^ (mB : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlogQ1 (Nat.le_ceil _)
        _ = (Real.log (Q : ℝ)) ^ mB := Real.rpow_natCast _ _
        _ ≤ ((C₂ : ℝ) / δ) ^ mB := pow_le_pow_left₀ (by linarith only [hlogQ1]) hlogQ_le _
        _ = (C₂ : ℝ) ^ mB * δ ^ (-(mB : ℤ)) := by
            rw [div_pow, div_eq_mul_inv, ← zpow_natCast δ mB, ← zpow_neg]
    have hu_inv := log_div_log_le_of_exp_le (M := (N : ℝ)) (n := nExp) hδ0 (by omega) hu_pos hδ_log
    have hδ_pow : δ ^ (-(mB : ℤ)) * δ ^ nExp = δ ^ (4 : ℕ) := by
      rw [← zpow_natCast δ nExp, ← zpow_natCast δ 4, ← zpow_add₀ hδ0.ne']
      congr 1; dsimp [nExp]; omega
    have hKδ : K₃ * δ ^ (4 : ℕ) ≤ (c_304 / 16) * δ ^ 2 := by
      have hδ_sq : δ ^ 2 ≤ δ := by nlinarith only [hδ0, hδ_4]
      have hK1 : K₃ * δ ≤ c_304 / 16 := (mul_le_mul_of_nonneg_left hδ_K hK₃_pos.le).trans (by
        rw [mul_div_assoc', div_le_div_iff₀ (by linarith only [hK₃_pos]) (by norm_num)]
        nlinarith only [hc_304])
      calc K₃ * δ ^ (4 : ℕ) = (K₃ * δ ^ 2) * δ ^ 2 := by ring
        _ ≤ (K₃ * δ) * δ ^ 2 := by gcongr
        _ ≤ (c_304 / 16) * δ ^ 2 := by gcongr
    calc C_diff * (Real.log (Q : ℝ)) ^ B_diff * (4 * u ^ (-(1 / 4 : ℝ)))
        ≤ C_diff * ((C₂ : ℝ) ^ mB * δ ^ (-(mB : ℤ))) *
            (4 * ((4 * (nExp : ℝ)) ^ nExp * δ ^ nExp)) := by
          gcongr
      _ = 4 * C_diff * (C₂ : ℝ) ^ mB * (4 * (nExp : ℝ)) ^ nExp * (δ ^ (-(mB : ℤ)) * δ ^ nExp) := by
          ring
      _ = K₃ * δ ^ (4 : ℕ) := by rw [hK₃_eq, hδ_pow]
      _ ≤ (c_304 / 16) * δ ^ 2 := hKδ
  let N' : ℕ := ⌊Real.exp (u ^ (3 / 4 : ℝ))⌋₊
  let L : ℕ := ⌈Real.exp (u ^ (1 / 2 : ℝ))⌉₊
  have hN'1 : 1 ≤ N' := Nat.floor_pos.mpr (Real.one_le_exp (by positivity))
  have hL1 : 1 ≤ L := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hu34_le : u ^ (3 / 4 : ℝ) ≤ u / 16 := by
    have h1 : u ^ (3 / 4 : ℝ) * u ^ (1 / 4 : ℝ) = u := by
      rw [← Real.rpow_add hu_pos]; norm_num
    have h2 : 16 * u ^ (3 / 4 : ℝ) ≤ u ^ (3 / 4 : ℝ) * u ^ (1 / 4 : ℝ) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hu14 (by positivity)
    linarith only [h1, h2]
  have h4exp_le_N : 4 * Real.exp (u ^ (3 / 4 : ℝ)) ≤ (N : ℝ) := by
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    have hlog_tot : Real.log (4 * Real.exp (u ^ (3 / 4 : ℝ))) ≤ u := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      linarith only [hlog4, hu34_le, hu_65]
    exact (Real.exp_log (by positivity)).symm.trans_le
      ((Real.exp_le_exp.mpr hlog_tot).trans_eq
        (Real.exp_log (by exact_mod_cast (by omega : 0 < N))))
  have hN'L_le : N' + L ≤ N := by
    have h1 : (N' : ℝ) ≤ Real.exp (u ^ (3 / 4 : ℝ)) := Nat.floor_le (Real.exp_pos _).le
    have h2 : (L : ℝ) ≤ Real.exp (u ^ (1 / 2 : ℝ)) + 1 :=
      (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
    have h3 : Real.exp (u ^ (1 / 2 : ℝ)) ≤ Real.exp (u ^ (3 / 4 : ℝ)) :=
      Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num))
    have h4 : (1 : ℝ) ≤ Real.exp (u ^ (3 / 4 : ℝ)) := Real.one_le_exp (by positivity)
    exact_mod_cast (by linarith only [h1, h2, h3, h4, h4exp_le_N] : (N' : ℝ) + (L : ℝ) ≤ (N : ℝ))
  have hN'N : N' < N := by omega
  let I_tail := Finset.Ico (N' + 1) (N + 1)
  have htail_bd : ∀ x p₁ p₂, ‖logAvg (intervalIcc N) (fun n ↦ G x n p₁ p₂) -
      logAvg I_tail (fun n ↦ G x n p₁ p₂)‖ ≤ 4 * u ^ (-(1 / 4 : ℝ)) := fun x p₁ p₂ ↦ by
    have h1 := norm_logAvg_Icc_sub_tail_le hN'N (fun n _ ↦ hG1 x n p₁ p₂)
    have hH_N' : harmonicSum (N' : ℝ) ≤ 2 * u ^ (3 / 4 : ℝ) := by
      have ha := harmonicSum_le_one_add_log (by exact_mod_cast hN'1 : (1 : ℝ) ≤ N')
      have hb : Real.log (N' : ℝ) ≤ u ^ (3 / 4 : ℝ) := by
        have := Real.log_le_log (by exact_mod_cast hN'1) (Nat.floor_le (Real.exp_pos _).le)
        rwa [Real.log_exp] at this
      have hc : 1 ≤ u ^ (3 / 4 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
      linarith only [ha, hb, hc]
    have hH_N : u ≤ harmonicSum (N : ℝ) := log_le_harmonicSum (by exact_mod_cast (by omega : 1 ≤ N))
    have hdiv : u ^ (3 / 4 : ℝ) / u = u ^ (-(1 / 4 : ℝ)) := by
      rw [show u ^ (3 / 4 : ℝ) / u = u ^ (3 / 4 : ℝ) / u ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_sub hu_pos]
      norm_num
    calc ‖logAvg (intervalIcc N) _ - logAvg I_tail _‖
        ≤ 2 * harmonicSum (N' : ℝ) / harmonicSum (N : ℝ) := h1
      _ ≤ 2 * (2 * u ^ (3 / 4 : ℝ)) / u := div_le_div₀ (by positivity) (by gcongr) hu_pos hH_N
      _ = 4 * (u ^ (3 / 4 : ℝ) / u) := by ring
      _ = 4 * u ^ (-(1 / 4 : ℝ)) := by rw [hdiv]
  let Φ₂ : ℕ → ℕ → ℝ := fun p₁ p₂ ↦ ‖unifAvg (dyadicInterval X) (fun x ↦
    (ψ (x : ℤ) : ℂ) * logAvg I_tail (fun n ↦ G x n p₁ p₂))‖
  have hΦ₂_ge : (3 * c_304 / 16) * δ ^ 2 ≤
      (unifAvg P₁' (fun p₁ ↦ unifAvg P₂' (fun p₂ ↦ (Φ₂ p₁ p₂ : ℂ)))).re := by
    have hsub := unifAvg_double_ofReal_sub_le hj₁_ne hj₂_ne fun p₁ p₂ ↦
      (unifAvg_diff_norm_le hψ_avg (by positivity) fun x _ ↦ htail_bd x p₁ p₂).trans hQ_err
    linarith only [hP₁₂_ge, hsub]
  obtain ⟨q, t, hq1, _, _, hstep, hU, hD⟩ :=
    exists_Ico_len_partition hL1 (by omega : L ≤ (N + 1) - (N' + 1))
  let w : ℕ → ℝ := fun r ↦ ∑ n ∈ Finset.Ico (t r) (t (r + 1)), ((n : ℝ)⁻¹)
  let W : ℝ := ∑ r ∈ Finset.range q, w r
  have hw_pos : ∀ r ∈ Finset.range q, 0 < w r := fun r hr ↦ by
    have hs := hstep r (Finset.mem_range.mp hr)
    exact Finset.sum_pos (fun n hn ↦ by
      have h1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
      positivity) ⟨t r, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  let Ψ_log : ℕ → ℕ → ℕ → ℝ := fun r p₁ p₂ ↦ ‖unifAvg (dyadicInterval X) (fun x ↦
    (ψ (x : ℤ) : ℂ) * logAvg (Finset.Ico (t r) (t (r + 1))) (fun n ↦ G x n p₁ p₂))‖
  have hΦ₂_split : ∀ p₁ p₂, Φ₂ p₁ p₂ ≤ (∑ r ∈ Finset.range q, w r * Ψ_log r p₁ p₂) / W :=
    fun p₁ p₂ ↦ by
      have hbi : unifAvg (dyadicInterval X) (fun x ↦
          (ψ (x : ℤ) : ℂ) * logAvg I_tail (fun n ↦ G x n p₁ p₂)) = ((W : ℂ)⁻¹) *
          ∑ r ∈ Finset.range q, (w r : ℂ) * unifAvg (dyadicInterval X) (fun x ↦
            (ψ (x : ℤ) : ℂ) * logAvg (Finset.Ico (t r) (t (r + 1))) (fun n ↦ G x n p₁ p₂)) := by
        have hrew : ∀ x : ℕ, (ψ (x : ℤ) : ℂ) * logAvg I_tail (fun n ↦ G x n p₁ p₂) =
            ((W : ℂ)⁻¹) * ∑ r ∈ Finset.range q, (w r : ℂ) * ((ψ (x : ℤ) : ℂ) *
              logAvg (Finset.Ico (t r) (t (r + 1))) (fun n ↦ G x n p₁ p₂)) := fun x ↦ by
          have hb := logAvg_biUnion_eq (Finset.range q) (fun r ↦ Finset.Ico (t r) (t (r + 1)))
            hD (fun r hr ↦ ⟨t r, Finset.mem_Ico.mpr ⟨le_rfl, by
              have := (hstep r (Finset.mem_range.mp hr)).2.2.1; omega⟩⟩)
            (fun r hr n hn ↦ by
              have := (hstep r (Finset.mem_range.mp hr)).1
              have := (Finset.mem_Ico.mp hn).1; omega) (fun n ↦ G x n p₁ p₂)
          rw [← hU] at hb
          change logAvg I_tail (fun n ↦ G x n p₁ p₂) = ((W : ℂ)⁻¹) * ∑ r ∈ Finset.range q,
            (w r : ℂ) * logAvg (Finset.Ico (t r) (t (r + 1))) (fun n ↦ G x n p₁ p₂) at hb
          rw [hb, mul_left_comm (ψ (x : ℤ) : ℂ) ((W : ℂ)⁻¹)]
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
        have hcongr : unifAvg (dyadicInterval X) (fun x ↦
            (ψ (x : ℤ) : ℂ) * logAvg I_tail (fun n ↦ G x n p₁ p₂)) =
            unifAvg (dyadicInterval X) (fun x ↦ ((W : ℂ)⁻¹) * ∑ r ∈ Finset.range q,
              (w r : ℂ) * ((ψ (x : ℤ) : ℂ) *
                logAvg (Finset.Ico (t r) (t (r + 1))) (fun n ↦ G x n p₁ p₂))) :=
          congrArg (unifAvg (dyadicInterval X)) (funext hrew)
        rw [hcongr, unifAvg_const_mul, unifAvg_sum]
        congr 1; refine Finset.sum_congr rfl fun r _ ↦ unifAvg_const_mul _ _ _
      have hW_pos : 0 < W := Finset.sum_pos hw_pos ⟨0, Finset.mem_range.mpr hq1⟩
      calc Φ₂ p₁ p₂ = ‖((W : ℂ)⁻¹)‖ * ‖∑ r ∈ Finset.range q, (w r : ℂ) *
              unifAvg (dyadicInterval X) (fun x ↦ (ψ (x : ℤ) : ℂ) *
                logAvg (Finset.Ico (t r) (t (r + 1))) (fun n ↦ G x n p₁ p₂))‖ := by
            dsimp only [Φ₂]; rw [hbi, norm_mul]
        _ ≤ W⁻¹ * ∑ r ∈ Finset.range q, ‖(w r : ℂ) * unifAvg (dyadicInterval X) (fun x ↦
              (ψ (x : ℤ) : ℂ) * logAvg (Finset.Ico (t r) (t (r + 1))) (fun n ↦ G x n p₁ p₂))‖ := by
            rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hW_pos.le]
            exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = (∑ r ∈ Finset.range q, w r * Ψ_log r p₁ p₂) / W := by
            rw [inv_mul_eq_div]; congr 1; refine Finset.sum_congr rfl fun r hr ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_pos r hr).le]
  have havg_split : (3 * c_304 / 16) * δ ^ 2 ≤ (∑ r ∈ Finset.range q, w r *
      (unifAvg P₁' (fun p₁ ↦ unifAvg P₂' (fun p₂ ↦ (Ψ_log r p₁ p₂ : ℂ)))).re) / W := by
    have h1 : (unifAvg P₁' (fun p₁ ↦ unifAvg P₂' (fun p₂ ↦ (Φ₂ p₁ p₂ : ℂ)))).re ≤
        (unifAvg P₁' (fun p₁ ↦ unifAvg P₂' (fun p₂ ↦
          (((∑ r ∈ Finset.range q, w r * Ψ_log r p₁ p₂) / W : ℝ) : ℂ)))).re := by
      simp only [unifAvg_ofReal, Complex.ofReal_re]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p₁ _ ↦
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p₂ _ ↦ hΦ₂_split p₁ p₂)
          (by positivity)) (by positivity)
    have heq : (unifAvg P₁' (fun p₁ ↦ unifAvg P₂' (fun p₂ ↦
        (((∑ r ∈ Finset.range q, w r * Ψ_log r p₁ p₂) / W : ℝ) : ℂ)))).re =
        (∑ r ∈ Finset.range q, w r *
          (unifAvg P₁' (fun p₁ ↦ unifAvg P₂' (fun p₂ ↦ (Ψ_log r p₁ p₂ : ℂ)))).re) / W := by
      simp only [unifAvg_ofReal, Complex.ofReal_re]
      simp_rw [Finset.sum_div, Finset.mul_sum]
      calc ∑ p₁ ∈ P₁', ∑ p₂ ∈ P₂', ∑ r ∈ Finset.range q,
              (P₁'.card : ℝ)⁻¹ * ((P₂'.card : ℝ)⁻¹ * (w r * Ψ_log r p₁ p₂ / W))
          = ∑ p₁ ∈ P₁', ∑ r ∈ Finset.range q, ∑ p₂ ∈ P₂',
              (P₁'.card : ℝ)⁻¹ * ((P₂'.card : ℝ)⁻¹ * (w r * Ψ_log r p₁ p₂ / W)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ r ∈ Finset.range q, ∑ p₁ ∈ P₁', ∑ p₂ ∈ P₂',
              (P₁'.card : ℝ)⁻¹ * ((P₂'.card : ℝ)⁻¹ * (w r * Ψ_log r p₁ p₂ / W)) :=
            Finset.sum_comm
        _ = ∑ r ∈ Finset.range q, (∑ p₁ ∈ P₁', ∑ p₂ ∈ P₂',
              w r * ((P₁'.card : ℝ)⁻¹ * ((P₂'.card : ℝ)⁻¹ * Ψ_log r p₁ p₂))) / W := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun p₂ _ ↦ by ring
    exact hΦ₂_ge.trans (h1.trans_eq heq)
  obtain ⟨r₀, hr₀_mem, hr₀_ge⟩ := exists_mem_ge_weighted (Finset.range q)
    ⟨0, Finset.mem_range.mpr hq1⟩ hw_pos havg_split
  have hr₀_step := hstep r₀ (Finset.mem_range.mp hr₀_mem)
  let a_I := t r₀
  let b_I := t (r₀ + 1)
  have haI_ge1 : 1 ≤ a_I := by omega
  have hab_lt : a_I < b_I := by omega
  have hbI_le : b_I ≤ N + 1 := hr₀_step.2.1
  have hlen_ge : Real.exp (u ^ (1 / 2 : ℝ)) ≤ ((b_I - a_I : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hr₀_step.2.2.1)
  have hratio_bd : ((b_I - a_I : ℕ) : ℝ) / (a_I : ℝ) ≤ 4 * u ^ (-(1 / 4 : ℝ)) := by
    have hnum : ((b_I - a_I : ℕ) : ℝ) ≤ 4 * Real.exp (u ^ (1 / 2 : ℝ)) := by
      have h1 : ((b_I - a_I : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hr₀_step.2.2.2.le
      have h2 : (L : ℝ) ≤ Real.exp (u ^ (1 / 2 : ℝ)) + 1 :=
        (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
      have h3 : 1 ≤ Real.exp (u ^ (1 / 2 : ℝ)) := Real.one_le_exp (by positivity)
      linarith only [h1, h2, h3]
    have hden : Real.exp (u ^ (3 / 4 : ℝ)) ≤ (a_I : ℝ) := by
      have h1 : Real.exp (u ^ (3 / 4 : ℝ)) ≤ (N' + 1 : ℝ) :=
        (Nat.lt_floor_add_one _).le
      exact h1.trans (by exact_mod_cast hr₀_step.1)
    have hexp_diff : u ^ (1 / 2 : ℝ) - u ^ (3 / 4 : ℝ) ≤ -(1 / 4 : ℝ) * Real.log u := by
      have h34 : u ^ (1 / 2 : ℝ) * u ^ (1 / 4 : ℝ) = u ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hu_pos]; norm_num
      have hge15 : 15 * u ^ (1 / 2 : ℝ) ≤ u ^ (3 / 4 : ℝ) - u ^ (1 / 2 : ℝ) := by
        have h1 : 16 * u ^ (1 / 2 : ℝ) ≤ u ^ (1 / 2 : ℝ) * u ^ (1 / 4 : ℝ) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hu14 (by positivity)
        linarith only [h1, h34]
      have h24 : u ^ (1 / 4 : ℝ) ≤ u ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
      have hlog_u := log_le_nat_mul_rpow_inv hu_pos (by omega : 1 ≤ 4)
      norm_num at hlog_u
      have hu12_nn : 0 ≤ u ^ (1 / 2 : ℝ) := by positivity
      linarith only [hge15, h24, hlog_u, hu12_nn]
    calc ((b_I - a_I : ℕ) : ℝ) / (a_I : ℝ)
        ≤ (4 * Real.exp (u ^ (1 / 2 : ℝ))) / Real.exp (u ^ (3 / 4 : ℝ)) :=
          div_le_div₀ (by positivity) hnum (Real.exp_pos _) hden
      _ = 4 * Real.exp (u ^ (1 / 2 : ℝ) - u ^ (3 / 4 : ℝ)) := by
          rw [Real.exp_sub]; ring
      _ ≤ 4 * Real.exp (-(1 / 4 : ℝ) * Real.log u) := by gcongr
      _ = 4 * u ^ (-(1 / 4 : ℝ)) := by rw [Real.rpow_def_of_pos hu_pos]; ring_nf
  have hIco_bd : ∀ x p₁ p₂, ‖logAvg (Finset.Ico a_I b_I) (fun n ↦ G x n p₁ p₂) -
      unifAvg (Finset.Ico a_I b_I) (fun n ↦ G x n p₁ p₂)‖ ≤ 4 * u ^ (-(1 / 4 : ℝ)) :=
    fun x p₁ p₂ ↦ (norm_logAvg_Ico_sub_unifAvg_Ico_le haI_ge1 hab_lt
      (fun n _ ↦ hG1 x n p₁ p₂)).trans hratio_bd
  have hfin : (c_304 / 16) * δ ^ 2 ≤ (unifAvg P₁' (fun p₁ ↦ unifAvg P₂' (fun p₂ ↦
      (‖unifAvg (dyadicInterval X) (fun x ↦ (ψ (x : ℤ) : ℂ) *
        unifAvg (Finset.Ico a_I b_I) (fun n ↦ G x n p₁ p₂))‖ : ℂ)))).re := by
    have hsub := unifAvg_double_ofReal_sub_le hj₁_ne hj₂_ne fun p₁ p₂ ↦
      (unifAvg_diff_norm_le hψ_avg (by positivity) fun x _ ↦ hIco_bd x p₁ p₂).trans hQ_err
    have h8 : (c_304 / 16) * δ ^ 2 ≤ (3 * c_304 / 16) * δ ^ 2 - (c_304 / 16) * δ ^ 2 := by
      nlinarith only [hc_304, sq_nonneg δ]
    exact h8.trans ((sub_le_sub_right hr₀_ge _).trans hsub)
  exact ⟨j₁, j₂, a_I, b_I, hj₁_lt, hj₂_lt, hj₁_ne, hj₂_ne, hj₁_dy, hj₂_dy, hj₁_disj, hj₂_disj,
    haI_ge1, hab_lt, hbI_le, hlen_ge, hfin⟩

end Papers.arxiv_2511_09365
