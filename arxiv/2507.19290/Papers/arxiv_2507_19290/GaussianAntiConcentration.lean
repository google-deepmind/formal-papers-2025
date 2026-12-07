module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Amsel, Pratyush Avi, Tyler Chen, Feyza
   Duman Keles, Chinmay Hegde, Cameron Musco, Christopher Musco, David Persson, "Query Efficient
   Structured Matrix Learning", arXiv:2507.19290 (v2), https://arxiv.org/abs/2507.19290.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Gaussian Ball Anti-Concentration

Formalizes the Stirling and Gaussian ball anti-concentration lemma of Appendix A.2 of
`arXiv:2507.19290v2`:

1. **Stirling lower bounds (`gamma_half_succ_ge_stirling`, `gamma_half_succ_ge_paper_stirling`)**:
   - Proves the universal Stirling lower bound
     `√(2π (n / 2)) * ((n / 2) / e)^(n / 2) ≤ Γ(n / 2 + 1)` for all `1 ≤ n`.
   - Deduces the paper's `√(2π / (n / 2))` variant for all `n ≥ 2`.
2. **Gaussian ball anti-concentration (`\label{lem:other_anti_concentration}`, L1048–1063)**:
   - Proves `gaussian_closedBall_measureReal_le_of_pos`:
     `Pr[‖g - a‖₂ ≤ ε] ≤ √((1 / (π n)) * (e ε^2 / n)^n)` for all `1 ≤ n`.
   - Proves `gaussian_closedBall_measureReal_le`:
     `Pr[‖g - a‖₂ ≤ ε] ≤ √((n / (4π)) * (e ε^2 / n)^n)` for all `2 ≤ n`.
   - Exhibits explicit `n = 1` counterexamples (`exists_not_paper_stirling_one` and
     `exists_not_other_anti_concentration_one`) showing the unguarded `n > 0` claims fail at
     `n = 1`.

## Formalization Notes

- `\label{lem:other_anti_concentration}` (L1051, L1055): the proof writes `√(2π / (n/2))` instead of
  `√(2π * (n/2))` in Stirling's lower bound, which holds for all `n ≥ 2` but fails at `n = 1`
  (`exists_not_paper_stirling_one`), and the resulting closed-ball bound also fails at `n = 1`
  (`exists_not_other_anti_concentration_one`). Using the true Stirling factor `√(π n)` gives the
  sharper bound `√((1 / (π n)) * (e ε^2 / n)^n)` for all `n ≥ 1`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2507_19290

section AntiConcentration

private lemma two_mul_le_log_one_add_div_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * u ≤ Real.log ((1 + u) / (1 - u)) := by
  let f : ℝ → ℝ := fun x ↦ 2 * x
  let B : ℝ → ℝ := fun x ↦ Real.log ((1 + x) / (1 - x))
  have hf_cont : ContinuousOn f (Icc 0 u) := by fun_prop
  have hf_deriv : ∀ x ∈ Ico 0 u, HasDerivWithinAt f 2 (Ici x) x := fun x _ ↦ by
    simpa [f] using ((hasDerivAt_id x).const_mul 2).hasDerivWithinAt
  have hB_cont : ContinuousOn B (Icc 0 u) := by
    refine ContinuousOn.log ?_ fun x hx ↦ ?_
    · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ by linarith [hx.2]
    · exact (div_pos (by linarith [hx.1]) (by linarith [hx.2])).ne'
  have hB_deriv : ∀ x ∈ Ico 0 u, HasDerivWithinAt B (2 / (1 - x ^ 2)) (Ici x) x := by
    intro x hx
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hx2 : 0 < 1 - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
    have hd2 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
    have hlog : HasDerivAt B (2 / (1 - x ^ 2)) x :=
      ((hd1.div hd2 hx2.ne').log (div_pos hx1 hx2).ne').congr_deriv (by
        have hx12 : 1 - x ^ 2 ≠ 0 := by nlinarith
        simp only [Pi.div_apply]
        field_simp [hx1.ne', hx2.ne', hx12]
        ring)
    exact hlog.hasDerivWithinAt
  have hbd : ∀ x ∈ Ico 0 u, (2 : ℝ) ≤ 2 / (1 - x ^ 2) := by
    intro x hx
    rw [le_div_iff₀ (by nlinarith [hx.1, hx.2])]
    nlinarith [sq_nonneg x]
  exact image_le_of_deriv_right_le_deriv_boundary hf_cont hf_deriv (by simp [f, B])
    hB_cont hB_deriv hbd ⟨hu0, le_rfl⟩

private lemma stirlingSeq_le_sqrt_pi_mul_exp {k : ℕ} (hk : 1 ≤ k) :
    Stirling.stirlingSeq k ≤ √Real.pi * Real.exp (1 / (12 * (k : ℝ))) := by
  let f : ℕ → ℝ := fun m ↦ Real.log (Stirling.stirlingSeq (k + m))
  let g : ℕ → ℝ := fun m ↦ 1 / (12 * ((k + m : ℕ) : ℝ))
  have hdiff (N : ℕ) : f 0 - f N ≤ g 0 - g N := by
    have hterm : ∀ m ∈ Finset.range N, f m - f (m + 1) ≤ g m - g (m + 1) := by
      intro m _
      have hstep := Stirling.log_stirlingSeq_sdiff_le (k + m)
      have hpos1 : (0 : ℝ) < (k + m : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < (k + m : ℝ) + 1 := by positivity
      have hcalc : (1 : ℝ) / (12 * ((k + m : ℕ) : ℝ) * (((k + m : ℕ) : ℝ) + 1)) =
          g m - g (m + 1) := by
        simp only [g, Nat.cast_add]
        field_simp [hpos1.ne', hpos2.ne']
        ring
      have hstep' : f m - f (m + 1) ≤
          (1 : ℝ) / (12 * ((k + m : ℕ) : ℝ) * (((k + m : ℕ) : ℝ) + 1)) := by
        simpa [f, add_assoc] using hstep
      exact hstep'.trans_eq hcalc
    have hsum := Finset.sum_le_sum hterm
    rwa [Finset.sum_range_sub' f N, Finset.sum_range_sub' g N] at hsum
  have hbound : ∀ N : ℕ, f 0 - 1 / (12 * (k : ℝ)) ≤ f N := fun N ↦ by
    have hN : 0 ≤ g N := by simp only [g]; positivity
    have h0 : g 0 = 1 / (12 * (k : ℝ)) := by simp [g]
    linarith [hdiff N]
  have htend : Tendsto f atTop (𝓝 (Real.log √Real.pi)) := by
    have hadd : Tendsto (fun m : ℕ ↦ k + m) atTop atTop := by
      simpa [add_comm] using tendsto_add_atTop_nat k
    exact (Real.continuousAt_log (Real.sqrt_ne_zero'.mpr Real.pi_pos)).tendsto.comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hadd)
  have hle_lim : f 0 - 1 / (12 * (k : ℝ)) ≤ Real.log √Real.pi :=
    ge_of_tendsto htend (Eventually.of_forall hbound)
  have hk_pos : 0 < Stirling.stirlingSeq k := by
    simpa [Nat.sub_add_cancel hk] using Stirling.stirlingSeq'_pos (k - 1)
  have hlog_le : Real.log (Stirling.stirlingSeq k) ≤
      Real.log (√Real.pi * Real.exp (1 / (12 * k))) := by
    have hf0 : f 0 = Real.log (Stirling.stirlingSeq k) := by simp [f]
    rw [Real.log_mul (Real.sqrt_ne_zero'.mpr Real.pi_pos) (Real.exp_ne_zero _), Real.log_exp]
    linarith
  exact (Real.log_le_log_iff hk_pos (by positivity)).mp hlog_le

private lemma factorial_le_stirling_upper {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ) ≤ √(2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k *
      Real.exp (1 / (12 * (k : ℝ))) := by
  have hden : 0 < √(2 * k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by positivity
  have hseq := stirlingSeq_le_sqrt_pi_mul_exp hk
  rw [Stirling.stirlingSeq, div_le_iff₀ hden] at hseq
  refine hseq.trans_eq ?_
  have hsq : √Real.pi * √(2 * (k : ℝ)) = √(2 * Real.pi * k) := by
    rw [← Real.sqrt_mul Real.pi_pos.le]
    ring_nf
  calc √Real.pi * Real.exp (1 / (12 * (k : ℝ))) * (√(2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k)
      = (√Real.pi * √(2 * (k : ℝ))) * ((k : ℝ) / Real.exp 1) ^ k *
          Real.exp (1 / (12 * (k : ℝ))) := by ring
    _ = √(2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k * Real.exp (1 / (12 * (k : ℝ))) := by
        rw [hsq]

/-- Universal Stirling lower bound for half-integer and integer Gamma arguments:
`√(2π (n / 2)) * ((n / 2) / e)^(n / 2) ≤ Γ(n / 2 + 1)` for all `1 ≤ n`. -/
theorem gamma_half_succ_ge_stirling {n : ℕ} (hn : 1 ≤ n) :
    √(2 * Real.pi * ((n : ℝ) / 2)) * (((n : ℝ) / 2) / Real.exp 1) ^ ((n : ℝ) / 2) ≤
      Real.Gamma ((n : ℝ) / 2 + 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hhalf : ((k + k : ℕ) : ℝ) / 2 = (k : ℝ) := by push_cast; ring
    rw [hhalf, Real.rpow_natCast, show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring]
    simpa [Real.Gamma_nat_eq_factorial k] using Stirling.le_factorial_stirling k
  · rcases eq_or_ne k 0 with rfl | hk0
    · rw [show ((2 * 0 + 1 : ℕ) : ℝ) / 2 = (1 / 2 : ℝ) by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      have hsq : 2 < √(2 * Real.exp 1) := by
        rw [Real.lt_sqrt (by norm_num)]
        linarith [Real.exp_one_gt_two]
      have hdiv : √Real.pi / √(2 * Real.exp 1) ≤ √Real.pi / 2 :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) zero_lt_two hsq.le
      calc √(2 * Real.pi * (1 / 2 : ℝ)) * ((1 / 2 : ℝ) / Real.exp 1) ^ (1 / 2 : ℝ)
          = √Real.pi * (1 / √(2 * Real.exp 1)) := by
            rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, ← Real.sqrt_eq_rpow]
            congr 1
            rw [show (1 / 2 : ℝ) / Real.exp 1 = (2 * Real.exp 1)⁻¹ by ring, Real.sqrt_inv, one_div]
        _ = √Real.pi / √(2 * Real.exp 1) := by ring
        _ ≤ √Real.pi / 2 := hdiv
        _ = 1 / 2 * √Real.pi := by ring
    · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hhalf : ((2 * k + 1 : ℕ) : ℝ) / 2 = (k : ℝ) + 1 / 2 := by push_cast; ring
      rw [hhalf]
      have hdup := Real.Gamma_mul_Gamma_add_half ((k : ℝ) + 1)
      have h2k : 2 * ((k : ℝ) + 1) = ((2 * k + 1 + 1 : ℕ) : ℝ) := by push_cast; ring
      have hGamma_k : Real.Gamma ((k : ℝ) + 1) = (k.factorial : ℝ) := by
        simpa using Real.Gamma_nat_eq_factorial k
      have hGamma_2k : Real.Gamma (2 * ((k : ℝ) + 1)) = ((2 * k + 1).factorial : ℝ) := by
        rw [h2k]
        simpa using Real.Gamma_nat_eq_factorial (2 * k + 1)
      rw [hGamma_k, hGamma_2k, show ((k : ℝ) + 1) + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 by ring] at hdup
      have hlow := Stirling.le_factorial_stirling (2 * k + 1)
      have hupp := factorial_le_stirling_upper hk
      have hu0 : (0 : ℝ) ≤ 1 / (4 * (k : ℝ) + 1) := by positivity
      have hu1 : (1 : ℝ) / (4 * (k : ℝ) + 1) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      have hlog_u := two_mul_le_log_one_add_div_one_sub hu0 hu1
      have hratio_eq : (1 + 1 / (4 * (k : ℝ) + 1)) / (1 - 1 / (4 * (k : ℝ) + 1)) =
          ((k : ℝ) + 1 / 2) / (k : ℝ) := by
        field_simp [hk_pos.ne', show (4 * (k : ℝ) + 1) ≠ 0 by positivity]
        ring
      rw [hratio_eq] at hlog_u
      have hexp_u : Real.exp (1 / 2 + 1 / (12 * (k : ℝ))) ≤
          (((k : ℝ) + 1 / 2) / (k : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
        have hmul_log : 1 / 2 + 1 / (12 * (k : ℝ)) ≤
            ((k : ℝ) + 1 / 2) * Real.log (((k : ℝ) + 1 / 2) / (k : ℝ)) := by
          have h1 : ((k : ℝ) + 1 / 2) * (2 * (1 / (4 * (k : ℝ) + 1))) ≤
              ((k : ℝ) + 1 / 2) * Real.log (((k : ℝ) + 1 / 2) / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_u (by positivity)
          have h2 : 1 / 2 + 1 / (12 * (k : ℝ)) ≤
              ((k : ℝ) + 1 / 2) * (2 * (1 / (4 * (k : ℝ) + 1))) := by
            rw [← sub_nonneg]
            have hid : ((k : ℝ) + 1 / 2) * (2 * (1 / (4 * (k : ℝ) + 1))) -
                (1 / 2 + 1 / (12 * (k : ℝ))) =
                (4 * (k : ℝ) - 2) / (24 * (k : ℝ) * (4 * (k : ℝ) + 1)) := by
              field_simp [hk_pos.ne', show (4 * (k : ℝ) + 1) ≠ 0 by positivity]
              ring
            rw [hid]
            have h1k : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
            exact div_nonneg (by linarith) (by positivity)
          exact h2.trans h1
        rw [← Real.log_rpow (by positivity)] at hmul_log
        exact (Real.exp_le_exp.mpr hmul_log).trans_eq
          (Real.exp_log (Real.rpow_pos_of_pos (by positivity) _))
      have hk_fact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hprod_lb : √(2 * Real.pi * ((k : ℝ) + 1 / 2)) *
            (((k : ℝ) + 1 / 2) / Real.exp 1) ^ ((k : ℝ) + 1 / 2) *
            (√(2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k *
              Real.exp (1 / (12 * (k : ℝ)))) ≤
          ((2 * k + 1).factorial : ℝ) * (2 : ℝ) ^ (1 - 2 * ((k : ℝ) + 1)) * √Real.pi := by
        have hpow2 : (2 : ℝ) ^ (1 - 2 * ((k : ℝ) + 1)) = ((2 : ℝ) ^ (2 * k + 1))⁻¹ := by
          rw [show 1 - 2 * ((k : ℝ) + 1) = -((2 * k + 1 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_neg zero_le_two, Real.rpow_natCast]
        have hsqrt_eq : √(2 * Real.pi * ((2 * k + 1 : ℕ) : ℝ)) * √Real.pi =
            2 * Real.pi * √((k : ℝ) + 1 / 2) := by
          rw [← Real.sqrt_mul (by positivity)]
          have harg : 2 * Real.pi * ((2 * k + 1 : ℕ) : ℝ) * Real.pi =
              (2 * Real.pi) ^ 2 * ((k : ℝ) + 1 / 2) := by
            push_cast; ring
          rw [harg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        have hpow_base : (((2 * k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (2 * k + 1) *
            ((2 : ℝ) ^ (2 * k + 1))⁻¹ =
            (((k : ℝ) + 1 / 2) / Real.exp 1) ^ (2 * k + 1) := by
          rw [← inv_pow, ← mul_pow]
          congr 1; push_cast; ring
        have hrhs_ge : 2 * Real.pi * √((k : ℝ) + 1 / 2) *
              (((k : ℝ) + 1 / 2) / Real.exp 1) ^ (2 * k + 1) ≤
            ((2 * k + 1).factorial : ℝ) * (2 : ℝ) ^ (1 - 2 * ((k : ℝ) + 1)) * √Real.pi := by
          rw [hpow2]
          calc 2 * Real.pi * √((k : ℝ) + 1 / 2) *
                (((k : ℝ) + 1 / 2) / Real.exp 1) ^ (2 * k + 1)
              = (√(2 * Real.pi * ((2 * k + 1 : ℕ) : ℝ)) *
                  (((2 * k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (2 * k + 1)) *
                  ((2 : ℝ) ^ (2 * k + 1))⁻¹ * √Real.pi := by
                rw [← hpow_base]
                calc 2 * Real.pi * √((k : ℝ) + 1 / 2) *
                      ((((2 * k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (2 * k + 1) *
                        ((2 : ℝ) ^ (2 * k + 1))⁻¹)
                    = (√(2 * Real.pi * ((2 * k + 1 : ℕ) : ℝ)) * √Real.pi) *
                        ((((2 * k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (2 * k + 1) *
                          ((2 : ℝ) ^ (2 * k + 1))⁻¹) := by rw [hsqrt_eq]
                  _ = _ := by ring
            _ ≤ ((2 * k + 1).factorial : ℝ) * ((2 : ℝ) ^ (2 * k + 1))⁻¹ * √Real.pi := by gcongr
        refine le_trans ?_ hrhs_ge
        have hsplit1 : (((k : ℝ) + 1 / 2) / Real.exp 1) ^ (2 * k + 1) =
            (((k : ℝ) + 1 / 2) / Real.exp 1) ^ ((k : ℝ) + 1 / 2) *
              (((k : ℝ) + 1 / 2) / Real.exp 1) ^ ((k : ℝ) + 1 / 2) := by
          rw [← Real.rpow_natCast (((k : ℝ) + 1 / 2) / Real.exp 1) (2 * k + 1),
            ← Real.rpow_add (by positivity)]
          congr 1; push_cast; ring
        have hpow_k_half : (k : ℝ) ^ ((k : ℝ) + 1 / 2) = (k : ℝ) ^ k * √(k : ℝ) := by
          rw [Real.rpow_add hk_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
        have hpow_e_half : (Real.exp 1) ^ ((k : ℝ) + 1 / 2) =
            (Real.exp 1) ^ k * Real.exp (1 / 2 : ℝ) := by
          rw [Real.rpow_add (Real.exp_pos 1), Real.rpow_natCast, Real.exp_one_rpow]
        have hsplit2 : √(k : ℝ) *
            (((k : ℝ) / Real.exp 1) ^ k *
              (Real.exp (-(1 / 2 : ℝ)) * (((k : ℝ) + 1 / 2) / (k : ℝ)) ^ ((k : ℝ) + 1 / 2))) =
            (((k : ℝ) + 1 / 2) / Real.exp 1) ^ ((k : ℝ) + 1 / 2) := by
          rw [Real.div_rpow (by positivity) hk_pos.le,
            Real.div_rpow (by positivity) (Real.exp_pos 1).le,
            div_pow, hpow_k_half, hpow_e_half, Real.exp_neg]
          field_simp [hk_pos.ne', (Real.sqrt_pos.mpr hk_pos).ne', (Real.exp_pos 1).ne',
            (Real.exp_pos (1 / 2 : ℝ)).ne']
        have hsqrt_k : √(2 * Real.pi * ((k : ℝ) + 1 / 2)) * √(2 * Real.pi * (k : ℝ)) =
            2 * Real.pi * √((k : ℝ) + 1 / 2) * √(k : ℝ) := by
          rw [← Real.sqrt_mul (by positivity)]
          have : 2 * Real.pi * ((k : ℝ) + 1 / 2) * (2 * Real.pi * (k : ℝ)) =
              (2 * Real.pi) ^ 2 * (((k : ℝ) + 1 / 2) * (k : ℝ)) := by ring
          rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
            Real.sqrt_mul (by positivity)]
          ring
        have hmul_exp : Real.exp (-(1 / 2 : ℝ)) *
            (((k : ℝ) + 1 / 2) / (k : ℝ)) ^ ((k : ℝ) + 1 / 2) ≥
            Real.exp (1 / (12 * (k : ℝ))) := by
          rw [ge_iff_le, ← div_le_iff₀' (Real.exp_pos _), ← Real.exp_sub,
            sub_neg_eq_add, add_comm]
          exact hexp_u
        calc √(2 * Real.pi * ((k : ℝ) + 1 / 2)) *
                (((k : ℝ) + 1 / 2) / Real.exp 1) ^ ((k : ℝ) + 1 / 2) *
                (√(2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k *
                  Real.exp (1 / (12 * (k : ℝ))))
            = (√(2 * Real.pi * ((k : ℝ) + 1 / 2)) * √(2 * Real.pi * (k : ℝ))) *
                (((k : ℝ) + 1 / 2) / Real.exp 1) ^ ((k : ℝ) + 1 / 2) *
                (((k : ℝ) / Real.exp 1) ^ k * Real.exp (1 / (12 * (k : ℝ)))) := by ring
          _ = 2 * Real.pi * √((k : ℝ) + 1 / 2) *
                (((k : ℝ) + 1 / 2) / Real.exp 1) ^ ((k : ℝ) + 1 / 2) *
                (√(k : ℝ) * (((k : ℝ) / Real.exp 1) ^ k * Real.exp (1 / (12 * (k : ℝ))))) := by
              rw [hsqrt_k]; ring
          _ ≤ 2 * Real.pi * √((k : ℝ) + 1 / 2) *
                (((k : ℝ) + 1 / 2) / Real.exp 1) ^ ((k : ℝ) + 1 / 2) *
                (√(k : ℝ) * (((k : ℝ) / Real.exp 1) ^ k *
                  (Real.exp (-(1 / 2 : ℝ)) *
                    (((k : ℝ) + 1 / 2) / (k : ℝ)) ^ ((k : ℝ) + 1 / 2)))) := by
              gcongr
          _ = 2 * Real.pi * √((k : ℝ) + 1 / 2) *
                (((k : ℝ) + 1 / 2) / Real.exp 1) ^ (2 * k + 1) := by
              rw [hsplit2, hsplit1]
              ring
      have hcomb : √(2 * Real.pi * ((k : ℝ) + 1 / 2)) *
            (((k : ℝ) + 1 / 2) / Real.exp 1) ^ ((k : ℝ) + 1 / 2) * (k.factorial : ℝ) ≤
          (k.factorial : ℝ) * Real.Gamma ((k : ℝ) + 1 / 2 + 1) := by
        rw [hdup]
        exact (mul_le_mul_of_nonneg_left hupp (by positivity)).trans hprod_lb
      exact le_of_mul_le_mul_right (hcomb.trans_eq (mul_comm _ _)) hk_fact_pos

/-- The paper's Stirling inequality variant `√(2π / (n / 2)) * ((n / 2) / e)^(n / 2) ≤ Γ(n / 2 + 1)`
holds for all `n ≥ 2`. -/
theorem gamma_half_succ_ge_paper_stirling {n : ℕ} (hn : 2 ≤ n) :
    √(2 * Real.pi / ((n : ℝ) / 2)) * (((n : ℝ) / 2) / Real.exp 1) ^ ((n : ℝ) / 2) ≤
      Real.Gamma ((n : ℝ) / 2 + 1) := by
  have hn1 : 1 ≤ (n : ℝ) / 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hsq : (1 : ℝ) ≤ ((n : ℝ) / 2) * ((n : ℝ) / 2) := by nlinarith
  have hsqrt : √(2 * Real.pi / ((n : ℝ) / 2)) ≤ √(2 * Real.pi * ((n : ℝ) / 2)) := by
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, hsq]
  exact (mul_le_mul_of_nonneg_right hsqrt (by positivity)).trans
    (gamma_half_succ_ge_stirling (by omega))

/-- Sharpened `\label{lem:other_anti_concentration}` valid for ALL `n ≥ 1`:
`(stdGaussian (ℝ^n)).real (closedBall a ε) ≤ √((1 / (π * n)) * (e * ε^2 / n)^n)`. -/
theorem gaussian_closedBall_measureReal_le_of_pos {n : ℕ} (hn : 1 ≤ n)
    (a : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 ≤ ε) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall a ε) ≤
      Real.sqrt ((1 / (Real.pi * (n : ℝ))) * (Real.exp 1 * ε ^ 2 / (n : ℝ)) ^ n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let c : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2)
  have hc_nn : 0 ≤ c := by positivity
  have hdensity :
      (stdGaussian (EuclideanSpace ℝ (Fin n))) (Metric.closedBall a ε) ≤
        ENNReal.ofReal c * volume (Metric.closedBall a ε) := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity,
      withDensity_apply _ measurableSet_closedBall]
    simp only [Fintype.card_fin]
    have hpt : ∀ x ∈ Metric.closedBall a ε,
        ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)) ≤
          ENNReal.ofReal c := fun x _ ↦ ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right hc_nn
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          zero_le_two)))
    exact (setLIntegral_mono' measurableSet_closedBall hpt).trans_eq
      (setLIntegral_const (Metric.closedBall a ε) (ENNReal.ofReal c))
  have hvol := EuclideanSpace.volume_closedBall (Fin n) a ε
  simp only [Fintype.card_fin] at hvol
  have hfin : ENNReal.ofReal c * volume (Metric.closedBall a ε) ≠ ⊤ := by
    rw [hvol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
  have hreal : (stdGaussian (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall a ε) ≤
      c * (ε ^ n * (√Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1))) := by
    rw [measureReal_def]
    have hmono := ENNReal.toReal_mono hfin hdensity
    rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hc_nn, ENNReal.toReal_ofReal hε,
      ENNReal.toReal_ofReal (by positivity)] at hmono
    exact hmono
  have hpi_cancel : c * √Real.pi ^ n = (2 : ℝ) ^ (-(n : ℝ) / 2) := by
    simp only [c]
    rw [Real.mul_rpow zero_le_two Real.pi_pos.le,
      show √Real.pi ^ n = Real.pi ^ ((n : ℝ) * 2⁻¹) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.pi ^ (1 / 2 : ℝ)) n,
          ← Real.rpow_mul Real.pi_pos.le]; ring_nf,
      mul_assoc, ← Real.rpow_add Real.pi_pos,
      show -(n : ℝ) / 2 + (n : ℝ) * 2⁻¹ = 0 by ring, Real.rpow_zero, mul_one]
  have h2_eq : (2 : ℝ) ^ (-(n : ℝ) / 2) = ((2 : ℝ) ^ ((n : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_neg zero_le_two]
    congr 1; ring
  have hdenom : √(Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ ((n : ℝ) / 2) ≤
      (2 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1) := by
    have hst := gamma_half_succ_ge_stirling hn
    have hmul := mul_le_mul_of_nonneg_left hst (Real.rpow_nonneg zero_le_two ((n : ℝ) / 2))
    have h1 : 2 * Real.pi * ((n : ℝ) / 2) = Real.pi * (n : ℝ) := by ring
    have h2 : (2 : ℝ) ^ ((n : ℝ) / 2) * (((n : ℝ) / 2) / Real.exp 1) ^ ((n : ℝ) / 2) =
        ((n : ℝ) / Real.exp 1) ^ ((n : ℝ) / 2) := by
      rw [← Real.mul_rpow zero_le_two (by positivity)]
      congr 1; ring
    refine le_trans ?_ hmul
    rw [h1, ← h2]
    ring_nf; rfl
  have hprod_eq : c * (ε ^ n * (√Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1))) =
      ε ^ n / ((2 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1)) := by
    calc c * (ε ^ n * (√Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)))
        = (c * √Real.pi ^ n) * ε ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := by ring
      _ = ((2 : ℝ) ^ ((n : ℝ) / 2))⁻¹ * ε ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := by
          rw [hpi_cancel, h2_eq]
      _ = ε ^ n / ((2 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1)) := by ring
  have hrhs_eq : ε ^ n / (√(Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ ((n : ℝ) / 2)) =
      Real.sqrt ((1 / (Real.pi * (n : ℝ))) * (Real.exp 1 * ε ^ 2 / (n : ℝ)) ^ n) := by
    have hpow_eps : ε ^ n = √((ε ^ 2) ^ n) := by
      rw [← pow_mul, mul_comm 2 n, pow_mul, Real.sqrt_sq (pow_nonneg hε n)]
    have hpow_ne : ((n : ℝ) / Real.exp 1) ^ ((n : ℝ) / 2) =
        √(((n : ℝ) / Real.exp 1) ^ n) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((n : ℝ) / Real.exp 1) n,
        ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [hpow_eps, hpow_ne, ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_div (pow_nonneg (sq_nonneg ε) n)]
    congr 1
    rw [div_pow, div_pow, mul_pow]
    field_simp [Real.pi_pos.ne', (Nat.cast_pos.mpr hn).ne', Real.exp_ne_zero]
  refine hreal.trans (hprod_eq ▸ ?_)
  rw [← hrhs_eq]
  exact div_le_div_of_nonneg_left (pow_nonneg hε n) (by positivity) hdenom

/-- **Appendix A.2**: For `n ≥ 2`, `g ~ 𝒩(0, I_n)`,
`a ∈ ℝ^n`, and `ε ≥ 0`, `Pr[‖g - a‖₂ ≤ ε] ≤ √((n / (4π)) * (e ε^2 / n)^n)`. -/
theorem gaussian_closedBall_measureReal_le {n : ℕ} (hn : 2 ≤ n)
    (a : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 ≤ ε) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall a ε) ≤
      Real.sqrt (((n : ℝ) / (4 * Real.pi)) * (Real.exp 1 * ε ^ 2 / (n : ℝ)) ^ n) := by
  refine (gaussian_closedBall_measureReal_le_of_pos (by omega) a hε).trans ?_
  apply Real.sqrt_le_sqrt
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnsq : (4 : ℝ) ≤ (n : ℝ) * (n : ℝ) := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.pi_pos, hnsq]

/-- Erratum witness for `\label{lem:other_anti_concentration}` L1055: the paper's Stirling formula
with `√(2π / (n / 2))` fails at `n = 1`. -/
theorem exists_not_paper_stirling_one :
    Real.Gamma ((1 : ℝ) / 2 + 1) <
      √(2 * Real.pi / ((1 : ℝ) / 2)) * (((1 : ℝ) / 2) / Real.exp 1) ^ ((1 : ℝ) / 2) := by
  rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have h1 : √(2 * Real.pi / ((1 : ℝ) / 2)) = 2 * √Real.pi := by
    rw [show 2 * Real.pi / ((1 : ℝ) / 2) = 2 ^ 2 * Real.pi by ring,
      Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]
  have h2 : (((1 : ℝ) / 2) / Real.exp 1) ^ ((1 : ℝ) / 2) = 1 / √(2 * Real.exp 1) := by
    rw [← Real.sqrt_eq_rpow, show (1 / 2 : ℝ) / Real.exp 1 = (2 * Real.exp 1)⁻¹ by ring,
      Real.sqrt_inv, one_div]
  rw [h1, h2]
  have hsqrt_e : √(2 * Real.exp 1) < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [Real.exp_one_lt_three]
  have hgt : 1 / 2 < 2 / √(2 * Real.exp 1) := by
    rw [div_lt_div_iff₀ zero_lt_two (by positivity)]
    linarith
  calc 1 / 2 * √Real.pi
      < 2 / √(2 * Real.exp 1) * √Real.pi :=
        mul_lt_mul_of_pos_right hgt (Real.sqrt_pos.mpr Real.pi_pos)
    _ = 2 * √Real.pi * (1 / √(2 * Real.exp 1)) := by ring

/-- Erratum witness for `\label{lem:other_anti_concentration}` L1051: the stated ball bound fails
at `n = 1`, `a = 0`, `ε = 1 / 2`. -/
theorem exists_not_other_anti_concentration_one :
    ∃ (a : EuclideanSpace ℝ (Fin 1)) (ε : ℝ), 0 < ε ∧
      Real.sqrt (((1 : ℝ) / (4 * Real.pi)) * (Real.exp 1 * ε ^ 2 / 1) ^ 1) <
        (stdGaussian (EuclideanSpace ℝ (Fin 1))).real (Metric.closedBall a ε) := by
  refine ⟨0, 1 / 2, by norm_num, ?_⟩
  have hlow : ENNReal.ofReal ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * (7 / 8)) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) (Metric.closedBall 0 (1 / 2)) := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity,
      withDensity_apply _ measurableSet_closedBall]
    simp only [Fintype.card_fin, Nat.cast_one]
    have hpt : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2),
        ENNReal.ofReal ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * (7 / 8)) ≤
          ENNReal.ofReal ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)) := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hxsq : -(1 / 8 : ℝ) ≤ -‖x‖ ^ 2 / 2 := by nlinarith [norm_nonneg x]
      calc (7 / 8 : ℝ)
          = -(1 / 8 : ℝ) + 1 := by norm_num
        _ ≤ Real.exp (-(1 / 8 : ℝ)) := Real.add_one_le_exp _
        _ ≤ Real.exp (-‖x‖ ^ 2 / 2) := Real.exp_le_exp.mpr hxsq
    exact (setLIntegral_const (Metric.closedBall 0 (1 / 2)) _).symm.le.trans
      (setLIntegral_mono' measurableSet_closedBall hpt)
  have hvol : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)) = 1 := by
    rw [EuclideanSpace.volume_closedBall]
    simp only [Fintype.card_fin, Nat.cast_one, pow_one]
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    have hval : (1 / 2 : ℝ) * (√Real.pi / (1 / 2 * √Real.pi)) = 1 := by
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
    rw [← ENNReal.ofReal_mul (by positivity), hval, ENNReal.ofReal_one]
  rw [hvol, mul_one] at hlow
  have hmeas_ge : (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (7 / 8 : ℝ) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin 1))).real (Metric.closedBall 0 (1 / 2)) := by
    rw [measureReal_def]
    have := ENNReal.toReal_mono (measure_ne_top _ _) hlow
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hlt : Real.sqrt (((1 : ℝ) / (4 * Real.pi)) * (Real.exp 1 * (1 / 2) ^ 2 / 1) ^ 1) <
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (7 / 8 : ℝ) := by
    have h78 : (7 / 8 : ℝ) = Real.sqrt (49 / 64) :=
      ((Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)).symm
    have hrhs : (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (7 / 8 : ℝ) =
        Real.sqrt (49 / (128 * Real.pi)) := by
      rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
        ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, h78, ← Real.sqrt_mul (by positivity)]
      congr 1; ring
    rw [hrhs]
    apply Real.sqrt_lt_sqrt (by positivity)
    have hdiff : 49 / (128 * Real.pi) -
        (1 / (4 * Real.pi)) * (Real.exp 1 * (1 / 2) ^ 2 / 1) ^ 1 =
        (49 - 8 * Real.exp 1) / (128 * Real.pi) := by
      field_simp [Real.pi_pos.ne']
      ring
    rw [← sub_pos, hdiff]
    exact div_pos (by linarith [Real.exp_one_lt_three]) (by positivity)
  exact lt_of_lt_of_le hlt hmeas_ge

end AntiConcentration

end Papers.arxiv_2507_19290

end
