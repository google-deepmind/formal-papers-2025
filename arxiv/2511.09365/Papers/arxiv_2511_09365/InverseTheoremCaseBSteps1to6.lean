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

public import Papers.arxiv_2511_09365.InverseTheoremCaseBThresholds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

/-!
# Case B Steps 1–6: Reduction to the Unweighted Quadratic Difference Average

This module formalizes Steps 1–6 of the Case `\label{eq304b}` reduction in Section 5.2 of
Green and Sawhney (`arXiv:2511.09365v2`, lines 681–707), passing from `\label{eq304b}` to the
unweighted quadratic difference average `\label{eq339}` (and removing the coprimality cutoff),
under standard Lean axioms.

## Main declarations

* `caseB_step1_shift`: shifts $n$ and $h$ by $Q!$ using periodicity of $\Lambda_{\mathrm{per}}$
  to introduce the $t \in [P_1^{1/2}]$ average.
* `caseB_step2_cs`: applies Cauchy--Schwarz over $h, p_1', p_2', n$ weighted by
  $|\Lambda_{\mathrm{per}}(h)|$ to square the $t$-average.
* `caseB_step3to6_frob`: inserts the coprimality cutoff, averages over $h' \in [X']$, applies
  `frobenius_coin`, removes the $\lambda h p_1'$ shift, decouples
  $|\Lambda_{\mathrm{per}}(h)|$, and removes the coprimality cutoff.

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`), Section 5.2
(lines 681–707): `caseB_step1_shift`, `caseB_step2_cs`, `caseB_step3to6_frob`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_09365

open Finset

/-! ### Steps 1–6: Reduction to the Unweighted Quadratic Difference Average -/

/-- Step 1 of Case `\label{eq304b}`: shifts $n$ and $h$ by multiples of $Q!$ using periodicity
of $\Lambda_{\mathrm{per}}$ to introduce the $t \in [T_{\mathrm{step}}]$ average. -/
theorem caseB_step1_shift
    {C_per B_per C_sup c_b δ : ℝ} {N k lam : ℕ} {P'₁ P'₂ X : ℝ}
    {a b : Fin k → ℕ} {lamPer : ℤ → ℝ} {f₁ : ℤ → ℂ} {Q T_step : ℕ}
    (hC_sup : 0 < C_sup) (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    (hk : 1 ≤ k) (hN2 : 2 ≤ N) (hlam1 : 1 ≤ lam)
    (hP'₁ : Real.exp (Real.exp 1) ≤ P'₁) (hP'₂ : ∀ ℓ, (b ℓ : ℝ) < P'₂)
    (ha_lo : ∀ ℓ, P'₁ ≤ (a ℓ : ℝ))
    (hloglog : ∀ ℓ, (k : ℝ) * δ ^ (-(41 / 10 : ℝ)) ≤
      Real.log (Real.log (b ℓ : ℝ)) - Real.log (Real.log (a ℓ : ℝ)))
    (hdisj : Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (Set.Icc (a ℓ₁) (b ℓ₁)) (Set.Icc (a ℓ₂) (b ℓ₂))))
    (hX4 : 4 ≤ X) (hQ2 : 2 ≤ Q) (hT1 : 1 ≤ T_step)
    (hper : Function.Periodic lamPer (Q.factorial : ℤ))
    (hlam_dyad : (unifAvg (dyadicInterval X) (fun x ↦ ((|lamPer (x : ℤ)| : ℝ) : ℂ))).re ≤
      C_per * (Real.log (Q : ℝ)) ^ B_per)
    (hCper_le : C_per * (Real.log (Q : ℝ)) ^ B_per ≤ δ ^ (-(1 / 100 : ℝ)))
    (hlam_sup : ∀ n : ℤ, |lamPer n| ≤ C_sup * (Q : ℝ) ^ 2)
    (hf₁ : IsOneBounded f₁) (C_sh : ℝ) (hC_sh : 0 < C_sh)
    (hlog_shift : ∀ {N : ℕ}, 2 ≤ N → ∀ {f : ℤ → ℂ}, IsOneBounded f → ∀ {h : ℤ}, h ≠ 0 →
      ‖logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)) -
          logAvg (intervalIcc N) (fun n ↦ f ((n : ℤ) + h))‖ ≤
        C_sh * (1 + Real.log (h.natAbs : ℝ)) / Real.log (N : ℝ))
    (herr_ord : (C_sup * (Q : ℝ) ^ 2) *
        (2 * ((Q.factorial : ℝ) * P'₂ ^ 2 * (T_step : ℝ)) / ((dyadicInterval X).card : ℝ)) ≤
      (c_b / 4) * δ ^ 2)
    (herr_log : δ ^ (-(1 / 100 : ℝ)) *
        (C_sh * (1 + Real.log (((Q.factorial * lam : ℕ) : ℝ) * P'₂ ^ 2 * (T_step : ℝ))) /
          Real.log (N : ℝ)) ≤
      (c_b / 4) * δ ^ 2)
    (hcaseB : c_b * δ ^ 2 ≤
      ‖unifAvg (dyadicInterval X) (fun x ↦ (lamPer (x : ℤ) : ℂ) *
        logAvg (intervalIcc N) (fun n ↦ logAvg (almostPrimeSet a b) (fun p₁ ↦
          logAvg (almostPrimeSet a b) (fun p₂ ↦
            f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
              starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))))‖) :
    (c_b / 2) * δ ^ 2 ≤
      ‖unifAvg (dyadicInterval X) (fun h ↦ (lamPer (h : ℤ) : ℂ) *
        logAvg (almostPrimeSet a b) (fun p₁ ↦ logAvg (almostPrimeSet a b) (fun p₂ ↦
          logAvg (intervalIcc N) (fun n ↦ unifAvg (intervalIcc T_step) (fun t ↦
            f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (h : ℤ) * (p₁ : ℤ) +
                (lam : ℤ) * (t : ℤ) * (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)) *
              starRingEnd ℂ
                (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (h : ℤ) * (p₂ : ℤ))))))))‖ := by
  let mcP' := almostPrimeSet a b
  have hprod_b : ∏ ℓ : Fin k, (b ℓ : ℝ) < P'₂ ^ 2 :=
    prod_b_lt_sq_of_disjoint_loglog hk hδ0 hδ hdisj (fun ℓ ↦ hP'₁.trans (ha_lo ℓ)) hP'₂ hloglog
  have hP'₁_ge1 : 1 ≤ P'₁ :=
    (show (1 : ℝ) ≤ Real.exp (Real.exp 1) by
      exact (Real.one_le_exp (Real.exp_pos 1).le)).trans hP'₁
  have hmcP'_pos : ∀ p ∈ mcP', 1 ≤ p := fun p hp ↦ by
    have hlo := (almostPrimeSet_mem_bounds hk ha_lo hprod_b hP'₁_ge1 hp).1
    exact_mod_cast (by linarith only [hP'₁_ge1, hlo] : (1 : ℝ) ≤ (p : ℝ))
  let E₀ : ℂ := unifAvg (dyadicInterval X) (fun x ↦ (lamPer (x : ℤ) : ℂ) *
    logAvg (intervalIcc N) (fun n ↦ logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
      f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
        starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))))
  let E₁ : ℂ := unifAvg (dyadicInterval X) (fun h ↦ (lamPer (h : ℤ) : ℂ) *
    logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦ logAvg (intervalIcc N) (fun n ↦
      unifAvg (intervalIcc T_step) (fun t ↦
        f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (h : ℤ) * (p₁ : ℤ) +
            (lam : ℤ) * (t : ℤ) * (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)) *
          starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (h : ℤ) * (p₂ : ℤ))))))))
  have hE₀_rew : E₀ = logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
      unifAvg (dyadicInterval X) (fun x ↦ (lamPer (x : ℤ) : ℂ) *
        logAvg (intervalIcc N) (fun n ↦
          f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
            starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ))))))) := by
    dsimp [E₀]
    have hin : (fun x : ℕ ↦ (lamPer (x : ℤ) : ℂ) *
          logAvg (intervalIcc N) (fun n ↦ logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
            f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
              starRingEnd ℂ
                (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ))))))) =
        fun x : ℕ ↦ logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦ (lamPer (x : ℤ) : ℂ) *
          logAvg (intervalIcc N) (fun n ↦
            f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
              starRingEnd ℂ
                (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))) :=
      funext fun x ↦ logAvg_triple_const_mul (intervalIcc N) mcP' mcP' (lamPer (x : ℤ) : ℂ) _
    rw [hin, logAvg_unifAvg_triple_comm]
  have hE₁_rew : E₁ = logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
      unifAvg (intervalIcc T_step) (fun t ↦ unifAvg (dyadicInterval X) (fun h ↦
        (lamPer (h : ℤ) : ℂ) * logAvg (intervalIcc N) (fun n ↦
          f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (h : ℤ) * (p₁ : ℤ) +
              (lam : ℤ) * (t : ℤ) * (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)) *
            starRingEnd ℂ
              (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (h : ℤ) * (p₂ : ℤ)))))))) := by
    dsimp [E₁]
    have hin : (fun h : ℕ ↦ (lamPer (h : ℤ) : ℂ) *
          logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦ logAvg (intervalIcc N) (fun n ↦
            unifAvg (intervalIcc T_step) (fun t ↦
              f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (h : ℤ) * (p₁ : ℤ) +
                  (lam : ℤ) * (t : ℤ) * (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)) *
                starRingEnd ℂ
                  (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (h : ℤ) * (p₂ : ℤ)))))))) =
        fun h : ℕ ↦ logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
          unifAvg (intervalIcc T_step) (fun t ↦ (lamPer (h : ℤ) : ℂ) *
            logAvg (intervalIcc N) (fun n ↦
              f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (h : ℤ) * (p₁ : ℤ) +
                  (lam : ℤ) * (t : ℤ) * (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)) *
                starRingEnd ℂ
                  (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (h : ℤ) * (p₂ : ℤ))))))) := by
      ext h
      rw [logAvg_double_const_mul]
      refine congrArg (logAvg mcP') (funext fun p₁ ↦ congrArg (logAvg mcP') (funext fun p₂ ↦ ?_))
      rw [logAvg_unifAvg_comm, unifAvg_def, unifAvg_def, ← mul_assoc,
        mul_comm ((lamPer (h : ℤ) : ℂ)), mul_assoc, Finset.mul_sum]
    rw [hin, logAvg_unifAvg_triple_comm]
    refine congrArg (logAvg mcP') (funext fun p₁ ↦ congrArg (logAvg mcP') (funext fun p₂ ↦ ?_))
    exact unifAvg_comm (dyadicInterval X) (intervalIcc T_step) _
  have hinner_bd : ∀ p₁ ∈ mcP', ∀ p₂ ∈ mcP', ∀ t ∈ intervalIcc T_step,
      ‖unifAvg (dyadicInterval X) (fun x ↦ (lamPer (x : ℤ) : ℂ) *
          logAvg (intervalIcc N) (fun n ↦
            f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
              starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ))))) -
        unifAvg (dyadicInterval X) (fun h ↦ (lamPer (h : ℤ) : ℂ) *
          logAvg (intervalIcc N) (fun n ↦
            f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (h : ℤ) * (p₁ : ℤ) +
                (lam : ℤ) * (t : ℤ) * (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)) *
              starRingEnd ℂ
                (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (h : ℤ) * (p₂ : ℤ)))))‖ ≤
      (c_b / 4) * δ ^ 2 + (c_b / 4) * δ ^ 2 := by
    intro p₁ hp₁ p₂ hp₂ t ht
    have hp1_bd := almostPrimeSet_mem_bounds hk ha_lo hprod_b hP'₁_ge1 hp₁
    have hp2_bd := almostPrimeSet_mem_bounds hk ha_lo hprod_b hP'₁_ge1 hp₂
    have ht_mem := mem_intervalIcc.mp ht
    let Φ : ℤ → ℂ := fun x ↦ (lamPer x : ℂ) * logAvg (intervalIcc N) (fun n ↦
      f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * x * (p₁ : ℤ)) *
        starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * x * (p₂ : ℤ))))
    let M_sup : ℝ := C_sup * (Q : ℝ) ^ 2
    have hM_sup_pos : 0 < M_sup := by
      have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
      dsimp [M_sup]; positivity
    have hΦ_bd : IsOneBounded (fun x ↦ ((M_sup⁻¹ : ℝ) : ℂ) * Φ x) := fun x ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hM_sup_pos).le]
      have h1 : ‖Φ x‖ ≤ M_sup := by
        dsimp [Φ]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hlog1 : ‖logAvg (intervalIcc N) (fun n ↦
            f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * x * (p₁ : ℤ)) *
              starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * x * (p₂ : ℤ))))‖ ≤ 1 := by
          refine norm_logAvg_le _ (fun _ hn ↦ (mem_intervalIcc.mp hn).1) _ zero_le_one fun _ _ ↦ ?_
          exact norm_mul_conj_le_one (hf₁ _) (hf₁ _)
        calc |lamPer x| * ‖logAvg _ _‖ ≤ M_sup * 1 :=
              mul_le_mul (hlam_sup x) hlog1 (norm_nonneg _) hM_sup_pos.le
          _ = M_sup := mul_one _
      calc M_sup⁻¹ * ‖Φ x‖ ≤ M_sup⁻¹ * M_sup :=
            mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hM_sup_pos).le
        _ = 1 := inv_mul_cancel₀ hM_sup_pos.ne'
    have hord := ord_avg_shift_dyadic (by linarith only [hX4]) hΦ_bd
      ((Q.factorial * p₁ * t : ℕ) : ℤ)
    have hord_scaled :
        ‖unifAvg (dyadicInterval X) (fun x ↦ Φ (x : ℤ)) -
            unifAvg (dyadicInterval X) (fun x ↦ Φ ((x : ℤ) + ((Q.factorial * p₁ * t : ℕ) : ℤ)))‖ ≤
          (c_b / 4) * δ ^ 2 := by
      have hrew : unifAvg (dyadicInterval X) (fun x ↦ Φ (x : ℤ)) -
            unifAvg (dyadicInterval X) (fun x ↦ Φ ((x : ℤ) + ((Q.factorial * p₁ * t : ℕ) : ℤ))) =
          (M_sup : ℂ) *
            (unifAvg (dyadicInterval X) (fun x ↦ ((M_sup⁻¹ : ℝ) : ℂ) * Φ (x : ℤ)) -
              unifAvg (dyadicInterval X) (fun x ↦
                ((M_sup⁻¹ : ℝ) : ℂ) * Φ ((x : ℤ) + ((Q.factorial * p₁ * t : ℕ) : ℤ)))) := by
        simp only [unifAvg_def, ← mul_sub, ← Finset.mul_sum, ← Finset.sum_sub_distrib]
        rw [mul_left_comm (M_sup : ℂ), ← mul_assoc (M_sup : ℂ), ← Complex.ofReal_mul,
          mul_inv_cancel₀ hM_sup_pos.ne', Complex.ofReal_one, one_mul]
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM_sup_pos.le]
      have hmul_le : M_sup * (2 * ((((Q.factorial * p₁ * t : ℕ) : ℤ).natAbs : ℝ)) /
            ((dyadicInterval X).card : ℝ)) ≤ (c_b / 4) * δ ^ 2 := by
        have hnat : ((((Q.factorial * p₁ * t : ℕ) : ℤ).natAbs : ℝ)) ≤
            (Q.factorial : ℝ) * P'₂ ^ 2 * (T_step : ℝ) := by
          rw [Int.natAbs_natCast, Nat.cast_mul, Nat.cast_mul]
          have ht_le : (t : ℝ) ≤ (T_step : ℝ) := by exact_mod_cast ht_mem.2
          gcongr; exact hp1_bd.2.1.le
        exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by gcongr)
          (Nat.cast_nonneg _)) hM_sup_pos.le).trans herr_ord
      exact (mul_le_mul_of_nonneg_left hord hM_sup_pos.le).trans hmul_le
    let S_mid := unifAvg (dyadicInterval X) (fun x ↦ Φ ((x : ℤ) + ((Q.factorial * p₁ * t : ℕ) : ℤ)))
    have hmid_eq : S_mid = unifAvg (dyadicInterval X) (fun x ↦ (lamPer (x : ℤ) : ℂ) *
        logAvg (intervalIcc N) (fun n ↦
          f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * ((x : ℤ) + (Q.factorial : ℤ) * (p₁ : ℤ) * (t : ℤ)) *
              (p₁ : ℤ)) *
            starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) +
              (lam : ℤ) * ((x : ℤ) + (Q.factorial : ℤ) * (p₁ : ℤ) * (t : ℤ)) * (p₂ : ℤ))))) := by
      dsimp [S_mid, Φ]
      refine congrArg (unifAvg (dyadicInterval X)) (funext fun x ↦ ?_)
      have hper' : lamPer ((x : ℤ) + (Q.factorial : ℤ) * (p₁ : ℤ) * (t : ℤ)) =
          lamPer (x : ℤ) := by
        rw [show (x : ℤ) + (Q.factorial : ℤ) * (p₁ : ℤ) * (t : ℤ) =
            (x : ℤ) + ((p₁ * t : ℕ) : ℤ) * (Q.factorial : ℤ) by push_cast; ring]
        exact periodic_add_nat_mul hper (x : ℤ) (p₁ * t)
      rw [hper']
    have hlog_err : ‖S_mid - unifAvg (dyadicInterval X) (fun h ↦ (lamPer (h : ℤ) : ℂ) *
          logAvg (intervalIcc N) (fun n ↦
            f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (h : ℤ) * (p₁ : ℤ) +
                (lam : ℤ) * (t : ℤ) * (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)) *
              starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (h : ℤ) * (p₂ : ℤ)))))‖ ≤
        (c_b / 4) * δ ^ 2 := by
      rw [hmid_eq, unifAvg_def, unifAvg_def, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul,
        norm_inv, Complex.norm_natCast]
      have hpt : ∀ x ∈ dyadicInterval X,
          ‖(lamPer (x : ℤ) : ℂ) * logAvg (intervalIcc N) (fun n ↦
              f₁ ((n : ℤ) * (p₂ : ℤ) +
                  (lam : ℤ) * ((x : ℤ) + (Q.factorial : ℤ) * (p₁ : ℤ) * (t : ℤ)) * (p₁ : ℤ)) *
                starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) +
                  (lam : ℤ) * ((x : ℤ) + (Q.factorial : ℤ) * (p₁ : ℤ) * (t : ℤ)) * (p₂ : ℤ)))) -
            (lamPer (x : ℤ) : ℂ) * logAvg (intervalIcc N) (fun n ↦
              f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ) +
                  (lam : ℤ) * (t : ℤ) * (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)) *
                starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ))))‖ ≤
            |lamPer (x : ℤ)| * (C_sh * (1 + Real.log (((Q.factorial * lam : ℕ) : ℝ) * P'₂ ^ 2 *
              (T_step : ℝ))) / Real.log (N : ℝ)) := by
        intro x _
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        let g : ℤ → ℂ := fun m ↦
          f₁ (m * (p₂ : ℤ) +
              (lam : ℤ) * ((x : ℤ) + (Q.factorial : ℤ) * (p₁ : ℤ) * (t : ℤ)) * (p₁ : ℤ)) *
            starRingEnd ℂ (f₁ (m * (p₁ : ℤ) +
              (lam : ℤ) * ((x : ℤ) + (Q.factorial : ℤ) * (p₁ : ℤ) * (t : ℤ)) * (p₂ : ℤ)))
        have hg : IsOneBounded g := fun m ↦ by
          dsimp [g]; exact norm_mul_conj_le_one (hf₁ _) (hf₁ _)
        let sh : ℤ := -((Q.factorial * lam * p₂ * t : ℕ) : ℤ)
        have hsh_ne : sh ≠ 0 := by
          have hp2_pos : 1 ≤ p₂ := hmcP'_pos p₂ hp₂
          have hpos : 0 < Q.factorial * lam * p₂ * t :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos Q) hlam1) hp2_pos) ht_mem.1
          dsimp [sh]; exact Int.neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hpos.ne')
        have hsh_eq : (fun n : ℕ ↦ g ((n : ℤ) + sh)) = fun n : ℕ ↦
            f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ) +
                (lam : ℤ) * (t : ℤ) * (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)) *
              starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ))) := by
          ext n; dsimp [g, sh]
          refine congrArg₂ (· * starRingEnd ℂ ·) (congrArg f₁ (by ring)) (congrArg f₁ (by ring))
        rw [← hsh_eq]
        have hs := hlog_shift hN2 hg hsh_ne
        have hnat_le : (sh.natAbs : ℝ) ≤
            ((Q.factorial * lam : ℕ) : ℝ) * P'₂ ^ 2 * (T_step : ℝ) := by
          have hsh_abs : sh.natAbs = Q.factorial * lam * p₂ * t := by
            change (-((Q.factorial * lam * p₂ * t : ℕ) : ℤ)).natAbs = _
            rw [Int.natAbs_neg, Int.natAbs_natCast]
          have hcast : (sh.natAbs : ℝ) =
              ((Q.factorial * lam : ℕ) : ℝ) * (p₂ : ℝ) * (t : ℝ) := by
            rw [hsh_abs, Nat.cast_mul, Nat.cast_mul]
          rw [hcast]
          have ht_le : (t : ℝ) ≤ (T_step : ℝ) := by exact_mod_cast ht_mem.2
          gcongr; exact hp2_bd.2.1.le
        have hsh_pos : 0 < (sh.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hsh_ne)
        have hlog_N_pos : 0 < Real.log (N : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < N))
        exact hs.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.log_le_log hsh_pos hnat_le))
            hC_sh.le) hlog_N_pos.le)
      calc ((dyadicInterval X).card : ℝ)⁻¹ * ‖∑ x ∈ dyadicInterval X, _‖
          ≤ ((dyadicInterval X).card : ℝ)⁻¹ * ∑ x ∈ dyadicInterval X, _ := by
            gcongr; exact (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
        _ = (unifAvg (dyadicInterval X) (fun x ↦ ((|lamPer (x : ℤ)| : ℝ) : ℂ))).re *
              (C_sh * (1 + Real.log (((Q.factorial * lam : ℕ) : ℝ) * P'₂ ^ 2 * (T_step : ℝ))) /
                Real.log (N : ℝ)) := by
            rw [← Finset.sum_mul, unifAvg_ofReal, Complex.ofReal_re]; ring
        _ ≤ δ ^ (-(1 / 100 : ℝ)) *
              (C_sh * (1 + Real.log (((Q.factorial * lam : ℕ) : ℝ) * P'₂ ^ 2 * (T_step : ℝ))) /
                Real.log (N : ℝ)) := by
            gcongr
            · have hprod1 : (1 : ℝ) ≤ ((Q.factorial * lam : ℕ) : ℝ) * P'₂ ^ 2 * (T_step : ℝ) := by
                have h1 : (1 : ℝ) ≤ Q.factorial := by exact_mod_cast Nat.factorial_pos Q
                have h2 : (1 : ℝ) ≤ lam := by exact_mod_cast hlam1
                have h3 : (1 : ℝ) ≤ P'₂ ^ 2 := by linarith only [hP'₁_ge1, hp1_bd.1, hp1_bd.2.1]
                have h4 : (1 : ℝ) ≤ T_step := by exact_mod_cast hT1
                rw [Nat.cast_mul]
                calc (1 : ℝ) = 1 * 1 * 1 * 1 := by norm_num
                  _ ≤ (Q.factorial : ℝ) * (lam : ℝ) * P'₂ ^ 2 * (T_step : ℝ) := by gcongr
              have := Real.log_nonneg hprod1
              have := Real.log_pos (by exact_mod_cast (by omega : 1 < N) : (1 : ℝ) < N)
              positivity
            · exact hlam_dyad.trans hCper_le
        _ ≤ (c_b / 4) * δ ^ 2 := herr_log
    exact (norm_sub_le_norm_sub_add_norm_sub _ S_mid _).trans (add_le_add hord_scaled hlog_err)
  have hcb_nn : 0 ≤ (c_b / 4) * δ ^ 2 := by
    have hM_nn : 0 ≤ C_sup * (Q : ℝ) ^ 2 *
        (2 * ((Q.factorial : ℝ) * P'₂ ^ 2 * (T_step : ℝ)) / ((dyadicInterval X).card : ℝ)) := by
      positivity
    exact hM_nn.trans herr_ord
  have hdiff : ‖E₀ - E₁‖ ≤ (c_b / 4) * δ ^ 2 + (c_b / 4) * δ ^ 2 := by
    rw [hE₀_rew, hE₁_rew, ← logAvg_sub]
    refine norm_logAvg_le mcP' hmcP'_pos _ (add_nonneg hcb_nn hcb_nn) fun p₁ hp₁ ↦ ?_
    rw [← logAvg_sub]
    refine norm_logAvg_le mcP' hmcP'_pos _ (add_nonneg hcb_nn hcb_nn) fun p₂ hp₂ ↦ ?_
    have hTne : (intervalIcc T_step).Nonempty := intervalIcc_nonempty_iff.mpr hT1
    have hconst :
        unifAvg (dyadicInterval X) (fun x ↦ (lamPer (x : ℤ) : ℂ) *
          logAvg (intervalIcc N) (fun n ↦
            f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
              starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ))))) =
        unifAvg (intervalIcc T_step) (fun _ ↦
          unifAvg (dyadicInterval X) (fun x ↦ (lamPer (x : ℤ) : ℂ) *
            logAvg (intervalIcc N) (fun n ↦
              f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
                starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))) :=
      (unifAvg_const_eq hTne _).symm
    rw [hconst, unifAvg_def (intervalIcc T_step), unifAvg_def (intervalIcc T_step), ← mul_sub,
      ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast, card_intervalIcc,
      ← div_eq_inv_mul]
    have hTpos : (0 : ℝ) < T_step := Nat.cast_pos.mpr hT1
    rw [div_le_iff₀ hTpos]
    calc ‖∑ t ∈ intervalIcc T_step, _‖
        ≤ ∑ t ∈ intervalIcc T_step, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ _t ∈ intervalIcc T_step, ((c_b / 4) * δ ^ 2 + (c_b / 4) * δ ^ 2) :=
          Finset.sum_le_sum fun t ht ↦ hinner_bd p₁ hp₁ p₂ hp₂ t ht
      _ = ((c_b / 4) * δ ^ 2 + (c_b / 4) * δ ^ 2) * (T_step : ℝ) := by
          rw [Finset.sum_const, card_intervalIcc, nsmul_eq_mul, mul_comm]
  have hnorm_E₁ : ‖E₀‖ - ‖E₁‖ ≤ ‖E₀ - E₁‖ := norm_sub_norm_le E₀ E₁
  dsimp [E₀, E₁] at hcaseB hnorm_E₁ hdiff
  linarith only [hcaseB, hnorm_E₁, hdiff]

/-- Step 2 of Case `\label{eq304b}`: applies the triangle inequality and Cauchy--Schwarz over
$h, p'_1, p'_2, n$ weighted by $|\Lambda_{\mathrm{per}}(h)|$ to square the $t$-average. -/
theorem caseB_step2_cs
    {C_per B_per c_b δ : ℝ} {N k lam : ℕ} {P'₁ P'₂ X : ℝ}
    {a b : Fin k → ℕ} {lamPer : ℤ → ℝ} {f₁ : ℤ → ℂ} {Q T_step : ℕ}
    (hc_b : 0 < c_b) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (hk : 1 ≤ k) (hN2 : 2 ≤ N)
    (hP'₁ : Real.exp (Real.exp 1) ≤ P'₁) (hP'₂ : ∀ ℓ, (b ℓ : ℝ) < P'₂)
    (ha_lo : ∀ ℓ, P'₁ ≤ (a ℓ : ℝ))
    (hloglog : ∀ ℓ, (k : ℝ) * δ ^ (-(41 / 10 : ℝ)) ≤
      Real.log (Real.log (b ℓ : ℝ)) - Real.log (Real.log (a ℓ : ℝ)))
    (hdisj : Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (Set.Icc (a ℓ₁) (b ℓ₁)) (Set.Icc (a ℓ₂) (b ℓ₂))))
    (hlam_dyad : (unifAvg (dyadicInterval X) (fun x ↦ ((|lamPer (x : ℤ)| : ℝ) : ℂ))).re ≤
      C_per * (Real.log (Q : ℝ)) ^ B_per)
    (hCper_le : C_per * (Real.log (Q : ℝ)) ^ B_per ≤ δ ^ (-(1 / 100 : ℝ)))
    (hδ100_cb : δ ^ (1 / 100 : ℝ) ≤ (c_b / 2) ^ 2)
    (hδ100_q : δ ^ (1 / 100 : ℝ) ≤ 1 / 4)
    (hf₁ : IsOneBounded f₁)
    (hstep1 : (c_b / 2) * δ ^ 2 ≤
      ‖unifAvg (dyadicInterval X) (fun h ↦ (lamPer (h : ℤ) : ℂ) *
        logAvg (almostPrimeSet a b) (fun p₁ ↦ logAvg (almostPrimeSet a b) (fun p₂ ↦
          logAvg (intervalIcc N) (fun n ↦ unifAvg (intervalIcc T_step) (fun t ↦
            f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (h : ℤ) * (p₁ : ℤ) +
                (lam : ℤ) * (t : ℤ) * (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)) *
              starRingEnd ℂ
                (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (h : ℤ) * (p₂ : ℤ))))))))‖) :
    4 * δ ^ (403 / 100 : ℝ) ≤
      (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ) *
        logAvg (almostPrimeSet a b) (fun p₁ ↦ logAvg (almostPrimeSet a b) (fun p₂ ↦
          logAvg (intervalIcc N) (fun n ↦ unifAvg (intervalIcc T_step ×ˢ intervalIcc T_step)
            (fun t ↦
              f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (h : ℤ) * (p₁ : ℤ) +
                  (lam : ℤ) * (t.1 : ℤ) * (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)) *
                starRingEnd ℂ
                  (f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (h : ℤ) * (p₁ : ℤ) +
                    (lam : ℤ) * (t.2 : ℤ) * (Q.factorial : ℤ) *
                      ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2))))))))).re := by
  let mcP' := almostPrimeSet a b
  have hprod_b : ∏ ℓ : Fin k, (b ℓ : ℝ) < P'₂ ^ 2 :=
    prod_b_lt_sq_of_disjoint_loglog hk hδ0 hδ hdisj (fun ℓ ↦ hP'₁.trans (ha_lo ℓ)) hP'₂ hloglog
  have hP'₁_ge1 : 1 ≤ P'₁ :=
    (Real.one_le_exp (Real.exp_pos 1).le).trans hP'₁
  have hmcP'_pos : ∀ p ∈ mcP', 1 ≤ p := fun p hp ↦ by
    have hlo := (almostPrimeSet_mem_bounds hk ha_lo hprod_b hP'₁_ge1 hp).1
    exact_mod_cast (by linarith only [hP'₁_ge1, hlo] : (1 : ℝ) ≤ (p : ℝ))
  have hIccN_pos : ∀ n ∈ intervalIcc N, 1 ≤ n := fun _ hn ↦ (mem_intervalIcc.mp hn).1
  let A : ℕ → ℕ → ℕ → ℕ → ℝ := fun h p₁ p₂ n ↦
    ‖unifAvg (intervalIcc T_step) (fun t ↦
      f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (h : ℤ) * (p₁ : ℤ) +
        (lam : ℤ) * (t : ℤ) * (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)))‖
  let M : ℕ → ℝ := fun h ↦
    (logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
      logAvg (intervalIcc N) (fun n ↦ (A h p₁ p₂ n : ℂ))))).re
  have hM_nn : ∀ h, 0 ≤ M h := fun h ↦ by
    have hrew : logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
          logAvg (intervalIcc N) (fun n ↦ (A h p₁ p₂ n : ℂ)))) =
        logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
          ((logAvg (intervalIcc N) (fun n ↦ (A h p₁ p₂ n : ℂ))).re : ℂ))) :=
      congrArg (logAvg mcP') (funext fun p₁ ↦ congrArg (logAvg mcP') (funext fun p₂ ↦ by
        rw [logAvg_ofReal, Complex.ofReal_re]))
    dsimp [M]; rw [hrew]
    exact logAvg_double_re_nonneg mcP' _ fun p₁ p₂ ↦
      logAvg_ofReal_re_nonneg (intervalIcc N) _ fun _ _ ↦ norm_nonneg _
  have htri1 : (c_b / 2) * δ ^ 2 ≤
      (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| * M h : ℝ) : ℂ))).re := by
    refine hstep1.trans ((norm_unifAvg_le_unifAvg_ofReal
        (g := fun h : ℕ ↦ |lamPer (h : ℤ)| * M h) fun h _ ↦ ?_).trans_eq rfl)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 : ‖logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦ logAvg (intervalIcc N) (fun n ↦
        unifAvg (intervalIcc T_step) (fun t ↦
          f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (h : ℤ) * (p₁ : ℤ) +
              (lam : ℤ) * (t : ℤ) * (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)) *
            starRingEnd ℂ
              (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (h : ℤ) * (p₂ : ℤ)))))))‖ ≤
        (logAvg mcP' (fun p₁ ↦ ((logAvg mcP' (fun p₂ ↦ ((logAvg (intervalIcc N) (fun n ↦
          (A h p₁ p₂ n : ℂ))).re : ℂ))).re : ℂ))).re := by
      refine norm_logAvg_le_logAvg_ofReal hmcP'_pos fun p₁ _ ↦ ?_
      refine norm_logAvg_le_logAvg_ofReal hmcP'_pos fun p₂ _ ↦ ?_
      refine norm_logAvg_le_logAvg_ofReal hIccN_pos fun n _ ↦ ?_
      have hfac : unifAvg (intervalIcc T_step) (fun t ↦
            f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (h : ℤ) * (p₁ : ℤ) +
                (lam : ℤ) * (t : ℤ) * (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)) *
              starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (h : ℤ) * (p₂ : ℤ)))) =
          unifAvg (intervalIcc T_step) (fun t ↦
            f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (h : ℤ) * (p₁ : ℤ) +
              (lam : ℤ) * (t : ℤ) * (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2))) *
            starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (h : ℤ) * (p₂ : ℤ))) := by
        rw [unifAvg_def, unifAvg_def, ← Finset.sum_mul]; ring
      rw [hfac, norm_mul, RCLike.norm_conj]
      exact mul_le_of_le_one_right (norm_nonneg _) (hf₁ _)
    refine h1.trans_eq ?_
    dsimp [M]
    refine congrArg Complex.re (congrArg (logAvg mcP') (funext fun p₁ ↦ ?_))
    have h2 : (fun p₂ ↦ ((logAvg (intervalIcc N) (fun n ↦ (A h p₁ p₂ n : ℂ))).re : ℂ)) =
        fun p₂ ↦ logAvg (intervalIcc N) (fun n ↦ (A h p₁ p₂ n : ℂ)) :=
      funext fun p₂ ↦ by rw [logAvg_ofReal, Complex.ofReal_re]
    rw [h2]
    exact (logAvg_double_ofReal_eq_re mcP' (intervalIcc N) (A h p₁)).symm
  have hmcP'_ne : mcP'.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : (unifAvg (dyadicInterval X)
        (fun h ↦ ((|lamPer (h : ℤ)| * M h : ℝ) : ℂ))).re = 0 := by
      have : ∀ h, M h = 0 := fun h ↦ by dsimp [M]; simp [hemp]
      simp [this, unifAvg_def]
    rw [hzero] at htri1
    have hc_pos : 0 < (c_b / 2) * δ ^ 2 := by positivity
    linarith only [htri1, hc_pos]
  have hNne : (intervalIcc N).Nonempty := intervalIcc_nonempty_iff.mpr (by omega)
  have hdyad_ne : (dyadicInterval X).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, unifAvg_empty, Complex.zero_re] at htri1
    have hcb : 0 < (c_b / 2) * δ ^ 2 := by positivity
    linarith only [htri1, hcb]
  have hcs_h :
      ((c_b / 2) * δ ^ 2) ^ 2 ≤
        (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ))).re *
          (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| * M h ^ 2 : ℝ) : ℂ))).re := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (dyadicInterval X)
      (fun h ↦ Real.sqrt |lamPer (h : ℤ)|)
      (fun h ↦ Real.sqrt |lamPer (h : ℤ)| * M h)
    have hL : (∑ h ∈ dyadicInterval X, Real.sqrt |lamPer (h : ℤ)| *
          (Real.sqrt |lamPer (h : ℤ)| * M h)) =
        ∑ h ∈ dyadicInterval X, |lamPer (h : ℤ)| * M h := by
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    have hR1 : (∑ h ∈ dyadicInterval X, (Real.sqrt |lamPer (h : ℤ)|) ^ 2) =
        ∑ h ∈ dyadicInterval X, |lamPer (h : ℤ)| :=
      Finset.sum_congr rfl fun h _ ↦ Real.sq_sqrt (abs_nonneg _)
    have hR2 : (∑ h ∈ dyadicInterval X, (Real.sqrt |lamPer (h : ℤ)| * M h) ^ 2) =
        ∑ h ∈ dyadicInterval X, |lamPer (h : ℤ)| * M h ^ 2 :=
      Finset.sum_congr rfl fun h _ ↦ by rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
    rw [hL, hR1, hR2] at hcs
    have hcard_pos : (0 : ℝ) < (dyadicInterval X).card := Nat.cast_pos.mpr hdyad_ne.card_pos
    rw [unifAvg_ofReal, unifAvg_ofReal, Complex.ofReal_re, Complex.ofReal_re]
    rw [unifAvg_ofReal, Complex.ofReal_re] at htri1
    have hsq1 : ((c_b / 2) * δ ^ 2) ^ 2 ≤
        (((dyadicInterval X).card : ℝ)⁻¹ * ∑ h ∈ dyadicInterval X, |lamPer (h : ℤ)| * M h) ^ 2 :=
      pow_le_pow_left₀ (by positivity) htri1 2
    calc ((c_b / 2) * δ ^ 2) ^ 2
        ≤ (((dyadicInterval X).card : ℝ)⁻¹ * ∑ h ∈ dyadicInterval X, |lamPer (h : ℤ)| * M h) ^ 2 :=
          hsq1
      _ = (((dyadicInterval X).card : ℝ)⁻¹) ^ 2 *
            (∑ h ∈ dyadicInterval X, |lamPer (h : ℤ)| * M h) ^ 2 := mul_pow _ _ _
      _ ≤ (((dyadicInterval X).card : ℝ)⁻¹) ^ 2 *
            ((∑ h ∈ dyadicInterval X, |lamPer (h : ℤ)|) *
              (∑ h ∈ dyadicInterval X, |lamPer (h : ℤ)| * M h ^ 2)) := by gcongr
      _ = (((dyadicInterval X).card : ℝ)⁻¹ * ∑ h ∈ dyadicInterval X, |lamPer (h : ℤ)|) *
            (((dyadicInterval X).card : ℝ)⁻¹ *
              ∑ h ∈ dyadicInterval X, |lamPer (h : ℤ)| * M h ^ 2) := by
          ring
  have hM_sq_le : ∀ h : ℕ, M h ^ 2 ≤
      (logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
        logAvg (intervalIcc N) (fun n ↦ ((A h p₁ p₂ n ^ 2 : ℝ) : ℂ))))).re := fun h ↦ by
    let M₁ : ℕ → ℝ := fun p₁ ↦
      (logAvg mcP' (fun p₂ ↦ logAvg (intervalIcc N) (fun n ↦ (A h p₁ p₂ n : ℂ)))).re
    let M₂ : ℕ → ℕ → ℝ := fun p₁ p₂ ↦
      (logAvg (intervalIcc N) (fun n ↦ (A h p₁ p₂ n : ℂ))).re
    have hM_eq : M h = (logAvg mcP' (fun p₁ ↦ (M₁ p₁ : ℂ))).re := by
      dsimp [M, M₁]
      refine congrArg Complex.re (congrArg (logAvg mcP') (funext fun p₁ ↦ ?_))
      exact logAvg_double_ofReal_eq_re mcP' (intervalIcc N) (A h p₁)
    have h1 : M h ^ 2 ≤ (logAvg mcP' (fun p₁ ↦ ((M₁ p₁ ^ 2 : ℝ) : ℂ))).re := by
      rw [hM_eq]; exact logAvg_ofReal_sq_le hmcP'_ne hmcP'_pos M₁
    have h2 : ∀ p₁, M₁ p₁ ^ 2 ≤
        (logAvg mcP' (fun p₂ ↦ ((M₂ p₁ p₂ ^ 2 : ℝ) : ℂ))).re := fun p₁ ↦ by
      have hM1_eq : M₁ p₁ = (logAvg mcP' (fun p₂ ↦ (M₂ p₁ p₂ : ℂ))).re := by
        dsimp [M₁, M₂]
        refine congrArg Complex.re (congrArg (logAvg mcP') (funext fun p₂ ↦ ?_))
        rw [logAvg_ofReal, Complex.ofReal_re]
      rw [hM1_eq]; exact logAvg_ofReal_sq_le hmcP'_ne hmcP'_pos (M₂ p₁)
    have h3 : ∀ p₁ p₂, M₂ p₁ p₂ ^ 2 ≤
        (logAvg (intervalIcc N) (fun n ↦ ((A h p₁ p₂ n ^ 2 : ℝ) : ℂ))).re := fun p₁ p₂ ↦
      logAvg_ofReal_sq_le hNne hIccN_pos (A h p₁ p₂)
    have h23 : ∀ p₁, (logAvg mcP' (fun p₂ ↦ ((M₂ p₁ p₂ ^ 2 : ℝ) : ℂ))).re ≤
        (logAvg mcP' (fun p₂ ↦
          logAvg (intervalIcc N) (fun n ↦ ((A h p₁ p₂ n ^ 2 : ℝ) : ℂ)))).re := fun p₁ ↦ by
      have hrew : logAvg mcP' (fun p₂ ↦
            logAvg (intervalIcc N) (fun n ↦ ((A h p₁ p₂ n ^ 2 : ℝ) : ℂ))) =
          logAvg mcP' (fun p₂ ↦
            (((logAvg (intervalIcc N) (fun n ↦ ((A h p₁ p₂ n ^ 2 : ℝ) : ℂ))).re : ℝ) : ℂ)) :=
        congrArg (logAvg mcP') (funext fun p₂ ↦ by rw [logAvg_ofReal, Complex.ofReal_re])
      rw [hrew, logAvg_ofReal, logAvg_ofReal, Complex.ofReal_re, Complex.ofReal_re]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p₂ _ ↦
        div_le_div_of_nonneg_right (h3 p₁ p₂) (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ by positivity)
    calc M h ^ 2 ≤ (logAvg mcP' (fun p₁ ↦ ((M₁ p₁ ^ 2 : ℝ) : ℂ))).re := h1
      _ ≤ (logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
            logAvg (intervalIcc N) (fun n ↦ ((A h p₁ p₂ n ^ 2 : ℝ) : ℂ))))).re := by
          have hrew : logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
                logAvg (intervalIcc N) (fun n ↦ ((A h p₁ p₂ n ^ 2 : ℝ) : ℂ)))) =
              logAvg mcP' (fun p₁ ↦ (((logAvg mcP' (fun p₂ ↦
                logAvg (intervalIcc N) (fun n ↦
                  ((A h p₁ p₂ n ^ 2 : ℝ) : ℂ)))).re : ℝ) : ℂ)) := by
            refine congrArg (logAvg mcP') (funext fun p₁ ↦ ?_)
            have hin : logAvg mcP' (fun p₂ ↦
                  logAvg (intervalIcc N) (fun n ↦ ((A h p₁ p₂ n ^ 2 : ℝ) : ℂ))) =
                logAvg mcP' (fun p₂ ↦ (((logAvg (intervalIcc N) (fun n ↦
                  ((A h p₁ p₂ n ^ 2 : ℝ) : ℂ))).re : ℝ) : ℂ)) :=
              congrArg (logAvg mcP') (funext fun p₂ ↦ by rw [logAvg_ofReal, Complex.ofReal_re])
            rw [hin, logAvg_ofReal, Complex.ofReal_re]
          rw [hrew, logAvg_ofReal, logAvg_ofReal, Complex.ofReal_re, Complex.ofReal_re]
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p₁ _ ↦
            div_le_div_of_nonneg_right ((h2 p₁).trans (h23 p₁)) (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hRHS_rew :
      (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ) *
        logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
          logAvg (intervalIcc N) (fun n ↦ ((A h p₁ p₂ n ^ 2 : ℝ) : ℂ)))))).re =
      (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ) *
        logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
          logAvg (intervalIcc N) (fun n ↦ unifAvg (intervalIcc T_step ×ˢ intervalIcc T_step)
            (fun t ↦
              f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (h : ℤ) * (p₁ : ℤ) +
                  (lam : ℤ) * (t.1 : ℤ) * (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)) *
                starRingEnd ℂ
                  (f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (h : ℤ) * (p₁ : ℤ) +
                    (lam : ℤ) * (t.2 : ℤ) * (Q.factorial : ℤ) *
                      ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2))))))))).re := by
    refine congrArg Complex.re (congrArg (unifAvg (dyadicInterval X)) (funext fun h ↦
      congrArg _ (congrArg (logAvg mcP') (funext fun p₁ ↦
        congrArg (logAvg mcP') (funext fun p₂ ↦
          congrArg (logAvg (intervalIcc N)) (funext fun n ↦ ?_))))))
    exact unifAvg_sq_eq_prod (intervalIcc T_step) (fun t ↦ f₁ ((n : ℤ) * (p₂ : ℤ) +
      (lam : ℤ) * (h : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (t : ℤ) * (Q.factorial : ℤ) *
        ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)))
  have hRHS_mono :
      (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| * M h ^ 2 : ℝ) : ℂ))).re ≤
        (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ) *
          logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
            logAvg (intervalIcc N) (fun n ↦ ((A h p₁ p₂ n ^ 2 : ℝ) : ℂ)))))).re := by
    have hre2 : (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ) *
          logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
            logAvg (intervalIcc N) (fun n ↦ ((A h p₁ p₂ n ^ 2 : ℝ) : ℂ)))))).re =
        ((dyadicInterval X).card : ℝ)⁻¹ * ∑ h ∈ dyadicInterval X, |lamPer (h : ℤ)| *
          (logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
            logAvg (intervalIcc N) (fun n ↦ ((A h p₁ p₂ n ^ 2 : ℝ) : ℂ))))).re := by
      have hcast : (fun h : ℕ ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ) *
            logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
              logAvg (intervalIcc N) (fun n ↦ ((A h p₁ p₂ n ^ 2 : ℝ) : ℂ))))) =
          fun h : ℕ ↦ ((|lamPer (h : ℤ)| *
            (logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
              logAvg (intervalIcc N) (fun n ↦ ((A h p₁ p₂ n ^ 2 : ℝ) : ℂ))))).re : ℝ) : ℂ) := by
        ext h
        have h1 : logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
              logAvg (intervalIcc N) (fun n ↦ ((A h p₁ p₂ n ^ 2 : ℝ) : ℂ)))) =
            (((logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
              logAvg (intervalIcc N) (fun n ↦
                ((A h p₁ p₂ n ^ 2 : ℝ) : ℂ))))).re : ℝ) : ℂ) :=
          logAvg_double_eq_ofReal_re mcP' mcP' fun p₁ p₂ ↦ by rw [logAvg_ofReal, Complex.ofReal_re]
        conv_lhs => rw [h1, ← Complex.ofReal_mul]
      rw [hcast, unifAvg_ofReal, Complex.ofReal_re]
    rw [unifAvg_ofReal, Complex.ofReal_re, hre2]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ ↦
      mul_le_mul_of_nonneg_left (hM_sq_le h) (abs_nonneg _)) (by positivity)
  have hlam_pos : 0 < (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ))).re := by
    by_contra! hle
    have hnn : 0 ≤ (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ))).re := by
      rw [unifAvg_ofReal, Complex.ofReal_re]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have h0 : (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ))).re = 0 :=
      le_antisymm hle hnn
    rw [h0, zero_mul] at hcs_h
    have hc_pos : 0 < ((c_b / 2) * δ ^ 2) ^ 2 := by
      have hcb_pos : 0 < (c_b / 2) ^ 2 := lt_of_lt_of_le (by positivity) hδ100_cb
      have hcb_sq : ((c_b / 2) * δ ^ 2) ^ 2 = (c_b / 2) ^ 2 * δ ^ 4 := by ring
      rw [hcb_sq]; positivity
    linarith only [hcs_h, hc_pos]
  have hlam_le : (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ))).re ≤
      δ ^ (-(1 / 100 : ℝ)) := hlam_dyad.trans hCper_le
  have h403 : 4 * δ ^ (403 / 100 : ℝ) ≤
      (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| * M h ^ 2 : ℝ) : ℂ))).re := by
    have h402 : δ ^ (402 / 100 : ℝ) ≤ ((c_b / 2) * δ ^ 2) ^ 2 / δ ^ (-(1 / 100 : ℝ)) := by
      have hmul : δ ^ (402 / 100 : ℝ) = δ ^ (1 / 100 : ℝ) * δ ^ 4 / δ ^ (-(1 / 100 : ℝ)) := by
        rw [Real.rpow_neg hδ0.le, div_inv_eq_mul, ← Real.rpow_natCast δ 4,
          ← Real.rpow_add hδ0, ← Real.rpow_add hδ0]
        congr 1; norm_num
      rw [hmul, show ((c_b / 2) * δ ^ 2) ^ 2 = (c_b / 2) ^ 2 * δ ^ 4 by ring]
      gcongr
    have h403_402 : 4 * δ ^ (403 / 100 : ℝ) ≤ δ ^ (402 / 100 : ℝ) := by
      have hpow : δ ^ (403 / 100 : ℝ) = δ ^ (1 / 100 : ℝ) * δ ^ (402 / 100 : ℝ) := by
        rw [← Real.rpow_add hδ0]; congr 1; norm_num
      rw [hpow]
      nlinarith only [hδ100_q, show (0 : ℝ) ≤ δ ^ (402 / 100 : ℝ) by positivity]
    have hdiv_cs :
        ((c_b / 2) * δ ^ 2) ^ 2 / δ ^ (-(1 / 100 : ℝ)) ≤
          (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| * M h ^ 2 : ℝ) : ℂ))).re := by
      rw [div_le_iff₀ (by positivity), mul_comm _ (δ ^ (-(1 / 100 : ℝ)))]
      calc ((c_b / 2) * δ ^ 2) ^ 2
          ≤ (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ))).re *
              (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| * M h ^ 2 : ℝ) : ℂ))).re :=
            hcs_h
        _ ≤ δ ^ (-(1 / 100 : ℝ)) *
              (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| * M h ^ 2 : ℝ) : ℂ))).re := by
            gcongr
            rw [unifAvg_ofReal, Complex.ofReal_re]
            exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
              mul_nonneg (abs_nonneg _) (sq_nonneg _))
    exact h403_402.trans (h402.trans hdiv_cs)
  exact h403.trans (hRHS_mono.trans_eq hRHS_rew)

/-- Steps 3–6 of Case `\label{eq304b}`: restricts to coprime pairs, averages over $h' \in [X']$,
applies `frobenius_coin`, removes the $\lambda h p'_1$ shift, decouples
$|\Lambda_{\mathrm{per}}(h)|$, and removes the coprimality cutoff. -/
theorem caseB_step3to6_frob
    {C_per B_per δ : ℝ} {N k lam : ℕ} {P'₁ P'₂ X : ℝ}
    {a b : Fin k → ℕ} {lamPer : ℤ → ℝ} {f₁ : ℤ → ℂ} {Q T_step X' : ℕ}
    (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (hk : 1 ≤ k) (hN2 : 2 ≤ N)
    (hlam1 : 1 ≤ lam) (hP'₁_ee : Real.exp (Real.exp 1) ≤ P'₁)
    (ha_lo : ∀ ℓ, P'₁ ≤ (a ℓ : ℝ)) (hP'₂ : ∀ ℓ, (b ℓ : ℝ) < P'₂)
    (hloglog : ∀ ℓ, (k : ℝ) * δ ^ (-(41 / 10 : ℝ)) ≤
      Real.log (Real.log (b ℓ : ℝ)) - Real.log (Real.log (a ℓ : ℝ)))
    (hdisj : Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (Set.Icc (a ℓ₁) (b ℓ₁)) (Set.Icc (a ℓ₂) (b ℓ₂))))
    (hlam_prime : ∀ p : ℕ, p.Prime → p ∣ lam → (p : ℝ) < P'₁)
    (hX4 : 4 ≤ X) (hQ1 : 1 ≤ Q.factorial) (_hT1 : 1 ≤ T_step) (hX'1 : 1 ≤ X')
    (hQfac_lt : (Q.factorial : ℝ) < P'₁)
    (hper : Function.Periodic lamPer (Q.factorial : ℤ))
    (hlam_block : ∀ a₀ : ℤ,
      (unifAvg (Finset.Ico a₀ (a₀ + (Q.factorial : ℤ))) (fun x ↦ ((|lamPer x| : ℝ) : ℂ))).re ≤
        C_per * (Real.log (Q : ℝ)) ^ B_per)
    (hlam_dyad : (unifAvg (dyadicInterval X) (fun x ↦ ((|lamPer (x : ℤ)| : ℝ) : ℂ))).re ≤
      C_per * (Real.log (Q : ℝ)) ^ B_per)
    (hCper_le : C_per * (Real.log (Q : ℝ)) ^ B_per ≤ δ ^ (-(1 / 100 : ℝ)))
    (hδ100_q : δ ^ (1 / 100 : ℝ) ≤ 1 / 4)
    (hcop_defect : (almostPrimeSet a b).Nonempty ∧
      coprimeDefect (almostPrimeSet a b) ≤ δ ^ (81 / 20 : ℝ))
    (hX'_le : (Q.factorial : ℝ) * (X' : ℝ) ≤ δ ^ 5 * X)
    (herr_per : 4 * δ ^ 5 * (C_per * (Real.log (Q : ℝ)) ^ B_per) ≤
      (1 / 4 : ℝ) * δ ^ (403 / 100 : ℝ))
    (C_frob C_sh : ℝ) (hC_frob : 0 < C_frob) (hC_sh : 0 < C_sh)
    (hfrob : ∀ {N q b H : ℕ}, 2 ≤ N → 1 ≤ q → 1 ≤ b → 1 ≤ H → Nat.Coprime q b →
      ∀ {f : ℤ → ℂ}, IsOneBounded f →
        ‖logAvg (intervalIcc N) (fun n ↦
            unifAvg (intervalIcc H) (fun h ↦ f ((q : ℤ) * n + (b : ℤ) * h))) -
            logAvg (intervalIcc N) (fun n ↦ f (n : ℤ))‖ ≤
          C_frob * ((1 + Real.log (q : ℝ) + Real.log ((b * H : ℕ) : ℝ)) / Real.log (N : ℝ) +
            (q : ℝ) / H))
    (hlog_shift : ∀ {N : ℕ}, 2 ≤ N → ∀ {f : ℤ → ℂ}, IsOneBounded f → ∀ {h : ℤ}, h ≠ 0 →
      ‖logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)) -
          logAvg (intervalIcc N) (fun n ↦ f ((n : ℤ) + h))‖ ≤
        C_sh * (1 + Real.log (h.natAbs : ℝ)) / Real.log (N : ℝ))
    (herr_frob : δ ^ (-(1 / 100 : ℝ)) * (C_frob * ((1 + Real.log (P'₂ ^ 2) +
        Real.log (((lam * Q.factorial : ℕ) : ℝ) * P'₂ ^ 2 * (X' : ℝ))) /
          Real.log (N : ℝ) + P'₂ ^ 2 / (X' : ℝ))) ≤ (1 / 8 : ℝ) * δ ^ (403 / 100 : ℝ))
    (herr_sh2 : δ ^ (-(1 / 100 : ℝ)) * (C_sh * (1 + Real.log ((lam : ℝ) * (2 * X) * P'₂ ^ 2)) /
        Real.log (N : ℝ)) ≤ (1 / 8 : ℝ) * δ ^ (403 / 100 : ℝ))
    (h4δ5 : 4 * δ ^ (5 : ℕ) ≤ (1 / 2 : ℝ) * δ ^ (404 / 100 : ℝ))
    (hf₁ : IsOneBounded f₁)
    (hstep2 : 4 * δ ^ (403 / 100 : ℝ) ≤
      (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ) *
        logAvg (almostPrimeSet a b) (fun p₁ ↦ logAvg (almostPrimeSet a b) (fun p₂ ↦
          logAvg (intervalIcc N) (fun n ↦ unifAvg (intervalIcc T_step ×ˢ intervalIcc T_step)
            (fun t ↦
              f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (h : ℤ) * (p₁ : ℤ) +
                  (lam : ℤ) * (t.1 : ℤ) * (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)) *
                starRingEnd ℂ
                  (f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (h : ℤ) * (p₁ : ℤ) +
                    (lam : ℤ) * (t.2 : ℤ) * (Q.factorial : ℤ) *
                      ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2))))))))).re) :
    8 * δ ^ (5 : ℕ) ≤
      (logAvg (almostPrimeSet a b) (fun p₁ ↦ logAvg (almostPrimeSet a b) (fun p₂ ↦
        logAvg (intervalIcc N) (fun n ↦ unifAvg (intervalIcc T_step ×ˢ intervalIcc T_step)
          (fun t ↦
            f₁ ((n : ℤ) + (lam : ℤ) * (t.1 : ℤ) * (Q.factorial : ℤ) *
                ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)) *
              starRingEnd ℂ
                (f₁ ((n : ℤ) + (lam : ℤ) * (t.2 : ℤ) * (Q.factorial : ℤ) *
                  ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)))))))).re := by
  let mcP' := almostPrimeSet a b
  have hprod_b : ∏ ℓ : Fin k, (b ℓ : ℝ) < P'₂ ^ 2 :=
    prod_b_lt_sq_of_disjoint_loglog hk hδ0 hδ hdisj (fun ℓ ↦ hP'₁_ee.trans (ha_lo ℓ)) hP'₂ hloglog
  have hP'₁_ge1 : 1 ≤ P'₁ := (Real.one_le_exp (Real.exp_pos 1).le).trans hP'₁_ee
  have hmcP'_pos : ∀ p ∈ mcP', 1 ≤ p := fun p hp ↦ by
    have hlo := (almostPrimeSet_mem_bounds hk ha_lo hprod_b hP'₁_ge1 hp).1
    exact_mod_cast (by linarith only [hP'₁_ge1, hlo] : (1 : ℝ) ≤ (p : ℝ))
  have hIccN_pos : ∀ n ∈ intervalIcc N, 1 ≤ n := fun _ hn ↦ (mem_intervalIcc.mp hn).1
  let J_sh : ℤ → ℕ → ℕ → ℂ := fun x p₁ p₂ ↦
    logAvg (intervalIcc N) (fun n ↦ unifAvg (intervalIcc T_step ×ˢ intervalIcc T_step) (fun t ↦
      f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * x * (p₁ : ℤ) +
          (lam : ℤ) * (t.1 : ℤ) * (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)) *
        starRingEnd ℂ (f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * x * (p₁ : ℤ) +
          (lam : ℤ) * (t.2 : ℤ) * (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)))))
  have hJ_sq : ∀ x p₁ p₂, J_sh x p₁ p₂ =
      logAvg (intervalIcc N) (fun n ↦ ((‖unifAvg (intervalIcc T_step) (fun t ↦
        f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * x * (p₁ : ℤ) +
          (lam : ℤ) * (t : ℤ) * (Q.factorial : ℤ) *
            ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)))‖ ^ 2 : ℝ) : ℂ)) := fun x p₁ p₂ ↦ by
    dsimp [J_sh]
    refine congrArg (logAvg (intervalIcc N)) (funext fun n ↦ ?_)
    exact (unifAvg_sq_eq_prod (intervalIcc T_step) (fun t ↦
      f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * x * (p₁ : ℤ) +
        (lam : ℤ) * (t : ℤ) * (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)))).symm
  have hJ_real : ∀ x p₁ p₂,
      0 ≤ (J_sh x p₁ p₂).re ∧ (J_sh x p₁ p₂).re ≤ 1 ∧ ‖J_sh x p₁ p₂‖ ≤ 1 := fun x p₁ p₂ ↦ by
    have hnorm : ‖J_sh x p₁ p₂‖ ≤ 1 := by
      refine norm_logAvg_le _ hIccN_pos _ zero_le_one fun n _ ↦ ?_
      refine norm_unifAvg_le _ _ zero_le_one fun t _ ↦ ?_
      exact norm_mul_conj_le_one (hf₁ _) (hf₁ _)
    have hnn : 0 ≤ (J_sh x p₁ p₂).re := by
      rw [hJ_sq]
      exact logAvg_ofReal_re_nonneg _ _ fun _ _ ↦ sq_nonneg _
    exact ⟨hnn, (Complex.re_le_norm _).trans hnorm, hnorm⟩
  let F_cop : ℤ → ℝ := fun x ↦
    (logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
      if Nat.gcd p₁ p₂ = 1 then J_sh x p₁ p₂ else 0))).re
  have hF_bd : ∀ x : ℤ, 0 ≤ F_cop x ∧ F_cop x ≤ 1 := fun x ↦ by
    have hrew : logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
          if Nat.gcd p₁ p₂ = 1 then J_sh x p₁ p₂ else 0)) =
        logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
          ((if Nat.gcd p₁ p₂ = 1 then (J_sh x p₁ p₂).re else 0 : ℝ) : ℂ))) := by
      refine congrArg (logAvg mcP') (funext fun p₁ ↦ congrArg (logAvg mcP') (funext fun p₂ ↦ ?_))
      split_ifs
      · rw [hJ_sq, logAvg_ofReal, Complex.ofReal_re]
      · simp only [Complex.ofReal_zero]
    have hnn : 0 ≤ F_cop x := by
      dsimp [F_cop]; rw [hrew]
      refine logAvg_double_re_nonneg mcP' _ fun p₁ p₂ ↦ ?_
      split_ifs
      · exact (hJ_real x p₁ p₂).1
      · exact le_rfl
    have hnorm : ‖logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
        if Nat.gcd p₁ p₂ = 1 then J_sh x p₁ p₂ else 0))‖ ≤ 1 := by
      refine norm_logAvg_le mcP' hmcP'_pos _ zero_le_one fun p₁ _ ↦ ?_
      refine norm_logAvg_le mcP' hmcP'_pos _ zero_le_one fun p₂ _ ↦ ?_
      split_ifs
      · exact (hJ_real x p₁ p₂).2.2
      · rw [norm_zero]; exact zero_le_one
    exact ⟨hnn, (Complex.re_le_norm _).trans hnorm⟩
  have hstep3 : (15 / 4 : ℝ) * δ ^ (403 / 100 : ℝ) ≤
      (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| * F_cop (h : ℤ) : ℝ) : ℂ))).re := by
    let err3 : ℝ :=
      (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ) *
        logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦ J_sh (h : ℤ) p₁ p₂)))).re -
      (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| * F_cop (h : ℤ) : ℝ) : ℂ))).re
    have hF_eq : (unifAvg (dyadicInterval X) (fun h ↦
          ((|lamPer (h : ℤ)| * F_cop (h : ℤ) : ℝ) : ℂ))).re =
        (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ) *
          logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
            if Nat.gcd p₁ p₂ = 1 then J_sh (h : ℤ) p₁ p₂ else 0)))).re := by
      have hrew : (fun h : ℕ ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ) *
            logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
              if Nat.gcd p₁ p₂ = 1 then J_sh (h : ℤ) p₁ p₂ else 0))) =
          fun h : ℕ ↦ ((|lamPer (h : ℤ)| * F_cop (h : ℤ) : ℝ) : ℂ) := by
        ext h; dsimp [F_cop]
        have hc : logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
              if Nat.gcd p₁ p₂ = 1 then J_sh (h : ℤ) p₁ p₂ else 0)) =
            (((logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
              if Nat.gcd p₁ p₂ = 1 then J_sh (h : ℤ) p₁ p₂ else 0))).re : ℝ) : ℂ) := by
          refine logAvg_double_eq_ofReal_re mcP' mcP' fun p₁ p₂ ↦ ?_
          split_ifs
          · rw [hJ_sq, logAvg_ofReal, Complex.ofReal_re]
          · simp only [Complex.zero_re, Complex.ofReal_zero]
        conv_lhs => rw [hc, ← Complex.ofReal_mul]
      rw [hrew]
    have herr3_le : err3 ≤ (1 / 4 : ℝ) * δ ^ (403 / 100 : ℝ) := by
      dsimp [err3]
      rw [hF_eq, ← Complex.sub_re, unifAvg_def, unifAvg_def, ← mul_sub, ← Finset.sum_sub_distrib]
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hsum_le :
          ‖∑ h ∈ dyadicInterval X, (((|lamPer (h : ℤ)| : ℝ) : ℂ) *
              logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦ J_sh (h : ℤ) p₁ p₂)) -
            ((|lamPer (h : ℤ)| : ℝ) : ℂ) *
              logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
                if Nat.gcd p₁ p₂ = 1 then J_sh (h : ℤ) p₁ p₂ else 0)))‖ ≤
            (∑ h ∈ dyadicInterval X, |lamPer (h : ℤ)|) * δ ^ (81 / 20 : ℝ) := by
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ ↦ ?_)
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hdiff_log : logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦ J_sh (h : ℤ) p₁ p₂)) -
            logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
              if Nat.gcd p₁ p₂ = 1 then J_sh (h : ℤ) p₁ p₂ else 0)) =
            logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
              if Nat.gcd p₁ p₂ ≠ 1 then J_sh (h : ℤ) p₁ p₂ else 0)) := by
          rw [← logAvg_sub]
          refine congrArg (logAvg mcP') (funext fun p₁ ↦ ?_)
          rw [← logAvg_sub]
          refine congrArg (logAvg mcP') (funext fun p₂ ↦ ?_)
          by_cases hgcd : Nat.gcd p₁ p₂ = 1 <;> simp [hgcd]
        rw [hdiff_log]
        exact (norm_logAvg_gcd_ne_one_le hmcP'_pos fun p₁ _ p₂ _ ↦
          (hJ_real (h : ℤ) p₁ p₂).2.2).trans hcop_defect.2
      have hcard_pos : 0 ≤ ((dyadicInterval X).card : ℝ)⁻¹ := by positivity
      calc ((dyadicInterval X).card : ℝ)⁻¹ * ‖∑ h ∈ dyadicInterval X, _‖
          ≤ ((dyadicInterval X).card : ℝ)⁻¹ *
              ((∑ h ∈ dyadicInterval X, |lamPer (h : ℤ)|) * δ ^ (81 / 20 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_le hcard_pos
        _ = (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ))).re *
              δ ^ (81 / 20 : ℝ) := by rw [unifAvg_ofReal, Complex.ofReal_re, mul_assoc]
        _ ≤ δ ^ (-(1 / 100 : ℝ)) * δ ^ (81 / 20 : ℝ) := by
            gcongr; exact hlam_dyad.trans hCper_le
        _ = δ ^ (1 / 100 : ℝ) * δ ^ (403 / 100 : ℝ) := by
            rw [← Real.rpow_add hδ0, ← Real.rpow_add hδ0]; congr 1; norm_num
        _ ≤ (1 / 4 : ℝ) * δ ^ (403 / 100 : ℝ) := by gcongr
    have hstep2' : 4 * δ ^ (403 / 100 : ℝ) ≤
        (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ) *
          logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦ J_sh (h : ℤ) p₁ p₂)))).re := hstep2
    dsimp [err3] at herr3_le
    linarith only [hstep2', herr3_le]
  have hstep4 : (7 / 2 : ℝ) * δ ^ (403 / 100 : ℝ) ≤
      (unifAvg (intervalIcc X') (fun h' ↦ unifAvg (dyadicInterval X) (fun h ↦
        ((|lamPer (h : ℤ)| * F_cop ((h : ℤ) + (Q.factorial : ℤ) * (h' : ℤ)) : ℝ) : ℂ)))).re := by
    have hper_err : ∀ h' ∈ intervalIcc X',
        (7 / 2 : ℝ) * δ ^ (403 / 100 : ℝ) ≤
          (unifAvg (dyadicInterval X) (fun h ↦
            ((|lamPer (h : ℤ)| * F_cop ((h : ℤ) + (Q.factorial : ℤ) * (h' : ℤ)) : ℝ) : ℂ))).re := by
      intro h' hh'
      have hsh := unifAvg_dyadic_shift_periodic_abs_le hX4 hQ1 hper hlam_block
        (fun x ↦ (hF_bd x).1) (fun x ↦ (hF_bd x).2) h'
      have herr_bd :
          2 * ((Q.factorial * h' : ℕ) : ℝ) * (C_per * (Real.log (Q : ℝ)) ^ B_per) /
              ((dyadicInterval X).card : ℝ) ≤ (1 / 4 : ℝ) * δ ^ (403 / 100 : ℝ) := by
        have hh'le : (h' : ℝ) ≤ (X' : ℝ) := by exact_mod_cast (mem_intervalIcc.mp hh').2
        have hnum : ((Q.factorial * h' : ℕ) : ℝ) ≤ δ ^ 5 * X := by
          rw [Nat.cast_mul]
          exact (mul_le_mul_of_nonneg_left hh'le (Nat.cast_nonneg _)).trans hX'_le
        have hcard_ge : X / 2 ≤ ((dyadicInterval X).card : ℝ) := card_dyadicInterval_ge_half hX4
        have hX_pos : (0 : ℝ) < X := by linarith only [hX4]
        have hCper_nn : 0 ≤ C_per * (Real.log (Q : ℝ)) ^ B_per := by
          have h1 : 0 ≤ (unifAvg (dyadicInterval X) (fun x ↦ ((|lamPer (x : ℤ)| : ℝ) : ℂ))).re := by
            rw [unifAvg_ofReal, Complex.ofReal_re]
            exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          exact h1.trans hlam_dyad
        calc 2 * ((Q.factorial * h' : ℕ) : ℝ) * (C_per * (Real.log (Q : ℝ)) ^ B_per) /
                ((dyadicInterval X).card : ℝ)
            ≤ 2 * (δ ^ 5 * X) * (C_per * (Real.log (Q : ℝ)) ^ B_per) / (X / 2) := by gcongr
          _ = 4 * δ ^ 5 * (C_per * (Real.log (Q : ℝ)) ^ B_per) := by
              field_simp [hX_pos.ne']; ring
          _ ≤ (1 / 4 : ℝ) * δ ^ (403 / 100 : ℝ) := herr_per
      have habs := (abs_le.mp (hsh.trans herr_bd)).2
      linarith only [hstep3, habs]
    have hre_avg :
        (unifAvg (intervalIcc X') (fun h' ↦ unifAvg (dyadicInterval X) (fun h ↦
          ((|lamPer (h : ℤ)| *
            F_cop ((h : ℤ) + (Q.factorial : ℤ) * (h' : ℤ)) : ℝ) : ℂ)))).re =
          (X' : ℝ)⁻¹ * ∑ h' ∈ intervalIcc X',
            (unifAvg (dyadicInterval X) (fun h ↦
              ((|lamPer (h : ℤ)| *
                F_cop ((h : ℤ) + (Q.factorial : ℤ) * (h' : ℤ)) : ℝ) : ℂ))).re := by
      have hrew : (fun h' : ℕ ↦ unifAvg (dyadicInterval X) (fun h ↦
            ((|lamPer (h : ℤ)| *
              F_cop ((h : ℤ) + (Q.factorial : ℤ) * (h' : ℤ)) : ℝ) : ℂ))) =
          fun h' : ℕ ↦ (((unifAvg (dyadicInterval X) (fun h ↦
            ((|lamPer (h : ℤ)| *
              F_cop ((h : ℤ) + (Q.factorial : ℤ) * (h' : ℤ)) : ℝ) : ℂ))).re : ℝ) : ℂ) := by
        ext h'; rw [unifAvg_ofReal, Complex.ofReal_re]
      rw [hrew, unifAvg_ofReal, card_intervalIcc, Complex.ofReal_re]
    rw [hre_avg]
    have hX'_pos : (0 : ℝ) < X' := Nat.cast_pos.mpr hX'1
    calc (7 / 2 : ℝ) * δ ^ (403 / 100 : ℝ)
        = (X' : ℝ)⁻¹ * ∑ _h' ∈ intervalIcc X', ((7 / 2 : ℝ) * δ ^ (403 / 100 : ℝ)) := by
          rw [Finset.sum_const, card_intervalIcc, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hX'_pos.ne', one_mul]
      _ ≤ (X' : ℝ)⁻¹ * ∑ h' ∈ intervalIcc X', _ := by gcongr; exact hper_err _ ‹_›
  let J_frob : ℕ → ℕ → ℕ → ℂ := fun h p₁ p₂ ↦
    logAvg (intervalIcc N) (fun n ↦ unifAvg (intervalIcc T_step ×ˢ intervalIcc T_step) (fun t ↦
      f₁ ((n : ℤ) + (lam : ℤ) * (h : ℤ) * (p₁ : ℤ) +
          (lam : ℤ) * (t.1 : ℤ) * (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)) *
        starRingEnd ℂ (f₁ ((n : ℤ) + (lam : ℤ) * (h : ℤ) * (p₁ : ℤ) +
          (lam : ℤ) * (t.2 : ℤ) * (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)))))
  have hstep5 : (27 / 8 : ℝ) * δ ^ (403 / 100 : ℝ) ≤
      (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ) *
        logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
          if Nat.gcd p₁ p₂ = 1 then J_frob h p₁ p₂ else 0)))).re := by
    have hrew4 : unifAvg (intervalIcc X') (fun h' ↦ unifAvg (dyadicInterval X) (fun h ↦
          ((|lamPer (h : ℤ)| * F_cop ((h : ℤ) + (Q.factorial : ℤ) * (h' : ℤ)) : ℝ) : ℂ))) =
        unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ) *
          logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
            if Nat.gcd p₁ p₂ = 1 then
              unifAvg (intervalIcc X')
                (fun h' ↦ J_sh ((h : ℤ) + (Q.factorial : ℤ) * (h' : ℤ)) p₁ p₂)
            else 0))) := by
      rw [unifAvg_comm]
      refine congrArg (unifAvg (dyadicInterval X)) (funext fun h ↦ ?_)
      have h1 : (fun h' : ℕ ↦ ((|lamPer (h : ℤ)| *
            F_cop ((h : ℤ) + (Q.factorial : ℤ) * (h' : ℤ)) : ℝ) : ℂ)) =
          fun h' : ℕ ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ) *
            logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
              if Nat.gcd p₁ p₂ = 1 then
                J_sh ((h : ℤ) + (Q.factorial : ℤ) * (h' : ℤ)) p₁ p₂
              else 0)) := by
        ext h'; dsimp [F_cop]
        have hc : logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
              if Nat.gcd p₁ p₂ = 1 then
                J_sh ((h : ℤ) + (Q.factorial : ℤ) * (h' : ℤ)) p₁ p₂ else 0)) =
            (((logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
              if Nat.gcd p₁ p₂ = 1 then
                J_sh ((h : ℤ) + (Q.factorial : ℤ) * (h' : ℤ)) p₁ p₂ else 0))).re : ℝ) : ℂ) := by
          refine logAvg_double_eq_ofReal_re mcP' mcP' fun p₁ p₂ ↦ ?_
          split_ifs
          · rw [hJ_sq, logAvg_ofReal, Complex.ofReal_re]
          · simp only [Complex.zero_re, Complex.ofReal_zero]
        conv_rhs => rw [hc, ← Complex.ofReal_mul]
      rw [h1, unifAvg_const_mul]
      congr 1
      rw [logAvg_unifAvg_triple_comm]
      refine congrArg (logAvg mcP') (funext fun p₁ ↦ congrArg (logAvg mcP') (funext fun p₂ ↦ ?_))
      by_cases hgcd : Nat.gcd p₁ p₂ = 1
      · simp only [hgcd, ↓reduceIte]
      · simp only [hgcd, ↓reduceIte, unifAvg_def, Finset.sum_const_zero, mul_zero]
    have hdiff_le :
        (unifAvg (intervalIcc X') (fun h' ↦ unifAvg (dyadicInterval X) (fun h ↦
          ((|lamPer (h : ℤ)| * F_cop ((h : ℤ) + (Q.factorial : ℤ) * (h' : ℤ)) : ℝ) : ℂ)))).re -
        (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ) *
          logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
            if Nat.gcd p₁ p₂ = 1 then J_frob h p₁ p₂ else 0)))).re ≤
        (1 / 8 : ℝ) * δ ^ (403 / 100 : ℝ) := by
      rw [hrew4, ← Complex.sub_re]
      refine (Complex.re_le_norm _).trans ?_
      rw [unifAvg_def, unifAvg_def, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv,
        Complex.norm_natCast]
      have hpt : ∀ h ∈ dyadicInterval X, ∀ p₁ ∈ mcP', ∀ p₂ ∈ mcP',
          Nat.gcd p₁ p₂ = 1 →
          ‖unifAvg (intervalIcc X') (fun h' ↦
              J_sh ((h : ℤ) + (Q.factorial : ℤ) * (h' : ℤ)) p₁ p₂) - J_frob h p₁ p₂‖ ≤
            C_frob * ((1 + Real.log (P'₂ ^ 2) +
              Real.log (((lam * Q.factorial : ℕ) : ℝ) * P'₂ ^ 2 * (X' : ℝ))) /
                Real.log (N : ℝ) + P'₂ ^ 2 / (X' : ℝ)) := by
        intro h _ p₁ hp₁ p₂ hp₂ hgcd
        have hp1_bd := almostPrimeSet_mem_bounds hk ha_lo hprod_b hP'₁_ge1 hp₁
        have hp2_bd := almostPrimeSet_mem_bounds hk ha_lo hprod_b hP'₁_ge1 hp₂
        have hcop := coprime_almostPrime_mul_lam_fac hk ha_lo hprod_b hP'₁_ge1
          hlam_prime hQfac_lt hp₂ hgcd
        let g_clean : ℤ → ℂ := fun y ↦
          unifAvg (intervalIcc T_step ×ˢ intervalIcc T_step) (fun t ↦
            f₁ (y + (lam : ℤ) * (h : ℤ) * (p₁ : ℤ) +
                (lam : ℤ) * (t.1 : ℤ) * (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)) *
              starRingEnd ℂ (f₁ (y + (lam : ℤ) * (h : ℤ) * (p₁ : ℤ) +
                (lam : ℤ) * (t.2 : ℤ) * (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2))))
        have hg_clean : IsOneBounded g_clean := fun y ↦
          norm_unifAvg_le _ _ zero_le_one fun _ _ ↦ norm_mul_conj_le_one (hf₁ _) (hf₁ _)
        have hswap_n : unifAvg (intervalIcc X') (fun h' ↦
              J_sh ((h : ℤ) + (Q.factorial : ℤ) * (h' : ℤ)) p₁ p₂) =
            logAvg (intervalIcc N) (fun n ↦ unifAvg (intervalIcc X') (fun h' ↦
              g_clean ((p₂ : ℤ) * (n : ℤ) + ((lam * Q.factorial * p₁ : ℕ) : ℤ) * (h' : ℤ)))) := by
          rw [unifAvg_logAvg_comm]
          refine congrArg (logAvg (intervalIcc N)) (funext fun n ↦
            congrArg (unifAvg (intervalIcc X')) (funext fun h' ↦ ?_))
          dsimp [J_sh, g_clean]
          refine congrArg (unifAvg _) (funext fun t ↦ ?_)
          refine congrArg₂ (· * starRingEnd ℂ ·) (congrArg f₁ ?_) (congrArg f₁ ?_) <;> ring
        have hJ_frob_eq : J_frob h p₁ p₂ = logAvg (intervalIcc N) (fun n ↦ g_clean (n : ℤ)) := rfl
        rw [hswap_n, hJ_frob_eq]
        have hf_bd := hfrob hN2 (hmcP'_pos p₂ hp₂)
          (Nat.mul_pos (Nat.mul_pos hlam1 hQ1) (hmcP'_pos p₁ hp₁)) hX'1 hcop hg_clean
        refine hf_bd.trans ?_
        have hp2_lt : (p₂ : ℝ) ≤ P'₂ ^ 2 := hp2_bd.2.1.le
        have hprod_le : (((lam * Q.factorial * p₁) * X' : ℕ) : ℝ) ≤
            ((lam * Q.factorial : ℕ) : ℝ) * P'₂ ^ 2 * (X' : ℝ) := by
          calc (((lam * Q.factorial * p₁) * X' : ℕ) : ℝ)
              = ((lam * Q.factorial : ℕ) : ℝ) * (p₁ : ℝ) * (X' : ℝ) := by
                rw [Nat.cast_mul, Nat.cast_mul]
            _ ≤ ((lam * Q.factorial : ℕ) : ℝ) * P'₂ ^ 2 * (X' : ℝ) := by
                gcongr; exact hp1_bd.2.1.le
        have hlogN_pos : 0 < Real.log (N : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < N))
        have hp2_pos : 0 < (p₂ : ℝ) := Nat.cast_pos.mpr (hmcP'_pos p₂ hp₂)
        have hprod_pos : 0 < (((lam * Q.factorial * p₁) * X' : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hlam1 hQ1) (hmcP'_pos p₁ hp₁)) hX'1
        have hX'_pos : (0 : ℝ) < X' := Nat.cast_pos.mpr hX'1
        gcongr
      have hfrob_nn : 0 ≤ C_frob * ((1 + Real.log (P'₂ ^ 2) +
            Real.log (((lam * Q.factorial : ℕ) : ℝ) * P'₂ ^ 2 * (X' : ℝ))) /
              Real.log (N : ℝ) + P'₂ ^ 2 / (X' : ℝ)) := by
        obtain ⟨p₀, hp₀⟩ := hcop_defect.1
        have hp₀_bd := almostPrimeSet_mem_bounds hk ha_lo hprod_b hP'₁_ge1 hp₀
        have hP2_sq_ge1 : (1 : ℝ) ≤ P'₂ ^ 2 := by linarith only [hP'₁_ge1, hp₀_bd.1, hp₀_bd.2.1]
        have hlamQ_ge1 : (1 : ℝ) ≤ ((lam * Q.factorial : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos hlam1 hQ1
        have hX'_ge1 : (1 : ℝ) ≤ (X' : ℝ) := by exact_mod_cast hX'1
        have hprod_ge1 : (1 : ℝ) ≤ ((lam * Q.factorial : ℕ) : ℝ) * P'₂ ^ 2 * (X' : ℝ) := by
          calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
            _ ≤ ((lam * Q.factorial : ℕ) : ℝ) * P'₂ ^ 2 * (X' : ℝ) := by gcongr
        have hlog1 : 0 ≤ Real.log (P'₂ ^ 2) := Real.log_nonneg hP2_sq_ge1
        have hlog2 : 0 ≤ Real.log (((lam * Q.factorial : ℕ) : ℝ) * P'₂ ^ 2 * (X' : ℝ)) :=
          Real.log_nonneg hprod_ge1
        have hlogN_pos : 0 < Real.log (N : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < N))
        positivity
      have hsum_le :
          ‖∑ h ∈ dyadicInterval X, (((|lamPer (h : ℤ)| : ℝ) : ℂ) *
              logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦ if Nat.gcd p₁ p₂ = 1 then
                unifAvg (intervalIcc X') (fun h' ↦
                  J_sh ((h : ℤ) + (Q.factorial : ℤ) * (h' : ℤ)) p₁ p₂) else 0)) -
            ((|lamPer (h : ℤ)| : ℝ) : ℂ) *
              logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
                if Nat.gcd p₁ p₂ = 1 then J_frob h p₁ p₂ else 0)))‖ ≤
            (∑ h ∈ dyadicInterval X, |lamPer (h : ℤ)|) * (C_frob * ((1 + Real.log (P'₂ ^ 2) +
              Real.log (((lam * Q.factorial : ℕ) : ℝ) * P'₂ ^ 2 * (X' : ℝ))) /
                Real.log (N : ℝ) + P'₂ ^ 2 / (X' : ℝ))) := by
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh ↦ ?_)
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← logAvg_sub]
        refine norm_logAvg_le mcP' hmcP'_pos _ hfrob_nn fun p₁ hp₁ ↦ ?_
        rw [← logAvg_sub]
        refine norm_logAvg_le mcP' hmcP'_pos _ hfrob_nn fun p₂ hp₂ ↦ ?_
        by_cases hgcd : Nat.gcd p₁ p₂ = 1
        · simp only [hgcd, ↓reduceIte]; exact hpt h hh p₁ hp₁ p₂ hp₂ hgcd
        · simp only [hgcd, ↓reduceIte, sub_self, norm_zero]; exact hfrob_nn
      calc ((dyadicInterval X).card : ℝ)⁻¹ * ‖∑ h ∈ dyadicInterval X, _‖
          ≤ ((dyadicInterval X).card : ℝ)⁻¹ * ((∑ h ∈ dyadicInterval X, |lamPer (h : ℤ)|) * _) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ))).re * _ := by
            rw [unifAvg_ofReal, Complex.ofReal_re, ← mul_assoc]
        _ ≤ δ ^ (-(1 / 100 : ℝ)) * _ :=
            mul_le_mul_of_nonneg_right (hlam_dyad.trans hCper_le) hfrob_nn
        _ ≤ (1 / 8 : ℝ) * δ ^ (403 / 100 : ℝ) := herr_frob
    linarith only [hstep4, hdiff_le]
  let J_clean : ℕ → ℕ → ℂ := fun p₁ p₂ ↦
    logAvg (intervalIcc N) (fun n ↦ unifAvg (intervalIcc T_step ×ˢ intervalIcc T_step) (fun t ↦
      f₁ ((n : ℤ) + (lam : ℤ) * (t.1 : ℤ) * (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)) *
        starRingEnd ℂ (f₁ ((n : ℤ) + (lam : ℤ) * (t.2 : ℤ) * (Q.factorial : ℤ) *
          ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)))))
  have hJ_clean_sq : ∀ p₁ p₂, J_clean p₁ p₂ = logAvg (intervalIcc N) (fun n ↦
      ((‖unifAvg (intervalIcc T_step) (fun t ↦ f₁ ((n : ℤ) + (lam : ℤ) * (t : ℤ) *
        (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)))‖ ^ 2 : ℝ) : ℂ)) := fun p₁ p₂ ↦ by
    dsimp [J_clean]; refine congrArg (logAvg (intervalIcc N)) (funext fun n ↦ ?_)
    exact (unifAvg_sq_eq_prod (intervalIcc T_step) (fun t ↦ f₁ ((n : ℤ) + (lam : ℤ) *
      (t : ℤ) * (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)))).symm
  have hJ_clean_nn : ∀ p₁ p₂, 0 ≤ (J_clean p₁ p₂).re := fun p₁ p₂ ↦ by
    rw [hJ_clean_sq]
    exact logAvg_ofReal_re_nonneg _ _ fun _ _ ↦ sq_nonneg _
  let E_cop : ℝ := (logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
    if Nat.gcd p₁ p₂ = 1 then J_clean p₁ p₂ else 0))).re
  have hstep6_prod : (13 / 4 : ℝ) * δ ^ (403 / 100 : ℝ) ≤
      (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ))).re * E_cop := by
    have hRHS_eq :
        (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ))).re * E_cop =
        (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ) *
          logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
            if Nat.gcd p₁ p₂ = 1 then J_clean p₁ p₂ else 0)))).re := by
      have hc : logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
            if Nat.gcd p₁ p₂ = 1 then J_clean p₁ p₂ else 0)) = (E_cop : ℂ) := by
        dsimp [E_cop]
        refine logAvg_double_eq_ofReal_re mcP' mcP' fun p₁ p₂ ↦ ?_
        split_ifs
        · rw [hJ_clean_sq, logAvg_ofReal, Complex.ofReal_re]
        · simp only [Complex.zero_re, Complex.ofReal_zero]
      rw [hc]
      have hmul_cast : (fun h : ℕ ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ) * (E_cop : ℂ)) =
          fun h : ℕ ↦ ((|lamPer (h : ℤ)| * E_cop : ℝ) : ℂ) := funext fun h ↦ by push_cast; rfl
      rw [hmul_cast, unifAvg_ofReal, unifAvg_ofReal, Complex.ofReal_re, Complex.ofReal_re,
        ← Finset.sum_mul]
      ring
    have hdiff_le :
        (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ) *
          logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
            if Nat.gcd p₁ p₂ = 1 then J_frob h p₁ p₂ else 0)))).re -
        (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ) *
          logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
            if Nat.gcd p₁ p₂ = 1 then J_clean p₁ p₂ else 0)))).re ≤
        (1 / 8 : ℝ) * δ ^ (403 / 100 : ℝ) := by
      rw [← Complex.sub_re]
      refine (Complex.re_le_norm _).trans ?_
      rw [unifAvg_def, unifAvg_def, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv,
        Complex.norm_natCast]
      have hpt : ∀ h ∈ dyadicInterval X, ∀ p₁ ∈ mcP', ∀ p₂ ∈ mcP',
          ‖J_frob h p₁ p₂ - J_clean p₁ p₂‖ ≤
            C_sh * (1 + Real.log ((lam : ℝ) * (2 * X) * P'₂ ^ 2)) / Real.log (N : ℝ) := by
        intro h hh p₁ hp₁ p₂ _
        have hp1_bd := almostPrimeSet_mem_bounds hk ha_lo hprod_b hP'₁_ge1 hp₁
        have hh_mem := mem_dyadicInterval.mp hh
        let g : ℤ → ℂ := fun m ↦
          unifAvg (intervalIcc T_step ×ˢ intervalIcc T_step) (fun t ↦
            f₁ (m + (lam : ℤ) * (t.1 : ℤ) * (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)) *
              starRingEnd ℂ (f₁ (m + (lam : ℤ) * (t.2 : ℤ) * (Q.factorial : ℤ) *
                ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2))))
        have hg : IsOneBounded g := fun m ↦ norm_unifAvg_le _ _ zero_le_one fun _ _ ↦
          norm_mul_conj_le_one (hf₁ _) (hf₁ _)
        let sh : ℤ := (lam : ℤ) * (h : ℤ) * (p₁ : ℤ)
        have hsh_ne : sh ≠ 0 := by
          have hh_ge1 : 1 ≤ h := by
            have hlt : (1 : ℝ) < (h : ℝ) := (by linarith only [hX4] : (1 : ℝ) < X).trans_le hh_mem.1
            exact Nat.le_of_lt (by exact_mod_cast hlt)
          have hpos : 0 < lam * h * p₁ := Nat.mul_pos (Nat.mul_pos hlam1 hh_ge1) (hmcP'_pos p₁ hp₁)
          dsimp [sh]; exact_mod_cast hpos.ne'
        have hJ_frob_g : J_frob h p₁ p₂ = logAvg (intervalIcc N) (fun n ↦ g ((n : ℤ) + sh)) := rfl
        have hJ_clean_g : J_clean p₁ p₂ = logAvg (intervalIcc N) (fun n ↦ g (n : ℤ)) := rfl
        rw [hJ_frob_g, hJ_clean_g, norm_sub_rev]
        have hs := hlog_shift hN2 hg hsh_ne
        have hnat_le : (sh.natAbs : ℝ) ≤ (lam : ℝ) * (2 * X) * P'₂ ^ 2 := by
          dsimp [sh]
          rw [← Nat.cast_mul, ← Nat.cast_mul, Int.natAbs_natCast, Nat.cast_mul, Nat.cast_mul]
          have h1 : (h : ℝ) ≤ 2 * X := hh_mem.2.le
          have h2 : (p₁ : ℝ) ≤ P'₂ ^ 2 := hp1_bd.2.1.le
          gcongr
        have hsh_pos : 0 < (sh.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hsh_ne)
        have hlogN_pos : 0 < Real.log (N : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < N))
        exact hs.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.log_le_log hsh_pos hnat_le))
            hC_sh.le)
          hlogN_pos.le)
      have hsh_nn :
          0 ≤ C_sh * (1 + Real.log ((lam : ℝ) * (2 * X) * P'₂ ^ 2)) / Real.log (N : ℝ) := by
        obtain ⟨p₀, hp₀⟩ := hcop_defect.1
        have hp₀_bd := almostPrimeSet_mem_bounds hk ha_lo hprod_b hP'₁_ge1 hp₀
        have hP2_sq_ge1 : (1 : ℝ) ≤ P'₂ ^ 2 := by linarith only [hP'₁_ge1, hp₀_bd.1, hp₀_bd.2.1]
        have hlam_ge1 : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam1
        have h2X_ge1 : (1 : ℝ) ≤ 2 * X := by linarith only [hX4]
        have hprod_ge1 : (1 : ℝ) ≤ (lam : ℝ) * (2 * X) * P'₂ ^ 2 := by
          calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
            _ ≤ (lam : ℝ) * (2 * X) * P'₂ ^ 2 := by gcongr
        have hlog_nn : 0 ≤ Real.log ((lam : ℝ) * (2 * X) * P'₂ ^ 2) := Real.log_nonneg hprod_ge1
        have hlogN_pos : 0 < Real.log (N : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < N))
        positivity
      have hsum_le :
          ‖∑ h ∈ dyadicInterval X, (((|lamPer (h : ℤ)| : ℝ) : ℂ) *
              logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
                if Nat.gcd p₁ p₂ = 1 then J_frob h p₁ p₂ else 0)) -
            ((|lamPer (h : ℤ)| : ℝ) : ℂ) *
              logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
                if Nat.gcd p₁ p₂ = 1 then J_clean p₁ p₂ else 0)))‖ ≤
            (∑ h ∈ dyadicInterval X, |lamPer (h : ℤ)|) *
              (C_sh * (1 + Real.log ((lam : ℝ) * (2 * X) * P'₂ ^ 2)) / Real.log (N : ℝ)) := by
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh ↦ ?_)
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← logAvg_sub]
        refine norm_logAvg_le mcP' hmcP'_pos _ hsh_nn fun p₁ hp₁ ↦ ?_
        rw [← logAvg_sub]
        refine norm_logAvg_le mcP' hmcP'_pos _ hsh_nn fun p₂ hp₂ ↦ ?_
        by_cases hgcd : Nat.gcd p₁ p₂ = 1
        · simp only [hgcd, ↓reduceIte]; exact hpt h hh p₁ hp₁ p₂ hp₂
        · simp only [hgcd, ↓reduceIte, sub_self, norm_zero]; exact hsh_nn
      calc ((dyadicInterval X).card : ℝ)⁻¹ * ‖∑ h ∈ dyadicInterval X, _‖
          ≤ ((dyadicInterval X).card : ℝ)⁻¹ * ((∑ h ∈ dyadicInterval X, |lamPer (h : ℤ)|) * _) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ))).re * _ := by
            rw [unifAvg_ofReal, Complex.ofReal_re, ← mul_assoc]
        _ ≤ δ ^ (-(1 / 100 : ℝ)) * _ :=
            mul_le_mul_of_nonneg_right (hlam_dyad.trans hCper_le) hsh_nn
        _ ≤ (1 / 8 : ℝ) * δ ^ (403 / 100 : ℝ) := herr_sh2
    rw [hRHS_eq]; linarith only [hstep5, hdiff_le]
  have hE_cop_ge : 3 * δ ^ (404 / 100 : ℝ) ≤ E_cop := by
    have hlam_pos : 0 < (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ))).re := by
      by_contra! hle
      have hnn : 0 ≤ (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ))).re := by
        rw [unifAvg_ofReal, Complex.ofReal_re]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      have h0 : (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ))).re = 0 :=
        le_antisymm hle hnn
      rw [h0, zero_mul] at hstep6_prod
      have hpos : 0 < (13 / 4 : ℝ) * δ ^ (403 / 100 : ℝ) := by positivity
      linarith only [hstep6_prod, hpos]
    have hE_nn : 0 ≤ E_cop := by
      have h1 : 0 < (13 / 4 : ℝ) * δ ^ (403 / 100 : ℝ) := by positivity
      nlinarith only [hstep6_prod, hlam_pos, h1]
    have hle : 3 * δ ^ (403 / 100 : ℝ) ≤ δ ^ (-(1 / 100 : ℝ)) * E_cop := by
      have h1 : 3 * δ ^ (403 / 100 : ℝ) ≤ (13 / 4 : ℝ) * δ ^ (403 / 100 : ℝ) := by
        have : 0 ≤ δ ^ (403 / 100 : ℝ) := by positivity
        linarith only [this]
      calc 3 * δ ^ (403 / 100 : ℝ)
          ≤ (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| : ℝ) : ℂ))).re * E_cop :=
            h1.trans hstep6_prod
        _ ≤ δ ^ (-(1 / 100 : ℝ)) * E_cop := by gcongr; exact hlam_dyad.trans hCper_le
    calc 3 * δ ^ (404 / 100 : ℝ)
        = (3 * δ ^ (403 / 100 : ℝ)) * δ ^ (1 / 100 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hδ0]; congr 2; norm_num
      _ ≤ (δ ^ (-(1 / 100 : ℝ)) * E_cop) * δ ^ (1 / 100 : ℝ) := by gcongr
      _ = E_cop := by
          rw [mul_comm (δ ^ (-(1 / 100 : ℝ))) E_cop, mul_assoc, ← Real.rpow_add hδ0]
          simp
  have hE_full : E_cop ≤
      (logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦ J_clean p₁ p₂))).re := by
    have hrew_cop : E_cop =
        (logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦
          ((if Nat.gcd p₁ p₂ = 1 then (J_clean p₁ p₂).re else 0 : ℝ) : ℂ)))).re := by
      dsimp [E_cop]; congr 2; ext p₁; congr 1; ext p₂; split_ifs
      · rw [hJ_clean_sq, logAvg_ofReal, Complex.ofReal_re]
      · simp only [Complex.ofReal_zero]
    have hrew_full : (logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦ J_clean p₁ p₂))).re =
        (logAvg mcP' (fun p₁ ↦ logAvg mcP' (fun p₂ ↦ ((J_clean p₁ p₂).re : ℂ)))).re := by
      congr 2; ext p₁; congr 1; ext p₂
      rw [hJ_clean_sq, logAvg_ofReal, Complex.ofReal_re]
    rw [hrew_cop, hrew_full]
    refine logAvg_double_re_mono mcP' fun p₁ _ p₂ _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact hJ_clean_nn p₁ p₂
  have hle_final : 8 * δ ^ (5 : ℕ) ≤ 3 * δ ^ (404 / 100 : ℝ) := by
    have : 0 ≤ δ ^ (404 / 100 : ℝ) := by positivity
    linarith only [h4δ5, this]
  exact hle_final.trans (hE_cop_ge.trans hE_full)

end Papers.arxiv_2511_09365
