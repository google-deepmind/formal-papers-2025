module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younghun Hong, Stephen Pankavich, "The
   non-relativistic limit of scattering states for the Vlasov equation with short-range
   interaction potentials", arXiv:2509.08072, https://arxiv.org/abs/2509.08072. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08072.GlobalExistence
public import Papers.arxiv_2509_08072.Scattering
public import Papers.arxiv_2509_08072.TwoBumpInitialData

import PaperLib.Analysis.KineticTransport.KernelInterpolation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Counterexample to Literal `(1 + t)^{-α}` Scattering Rate in Theorem 1.2 (`arXiv:2509.08072v1`)

Explicit Lean 4 counterexample (under standard Lean axioms) refuting the literal
`O((1 + t)^{-\alpha})` $L^1(\mathbb{R}^6)$ scattering convergence rate stated in Theorem 1.2:
for $c = \infty$, $\beta = 1$, short-range potential
$w(x) = \langle x \rangle^{-3/2}$ ($\alpha = 3/2$), and arbitrarily small smooth compactly
supported two-bump initial data $f^0_{\varepsilon, \delta} \in C^\infty_c(\mathbb{R}^6)$, the
unique global classical Vlasov solution satisfies a sharp $\Omega((1 + t)^{-1/2})$ scattering
lower bound for all $t \ge 10$, contradicting any $O((1 + t)^{-3/2})$ rate.

## Main declarations

- `scattering_lower_bound_twoBumpData`: sharp $(1 + t)^{-1/2}$ $L^1$ lower bound on the forward
  free-flow discrepancy `‖f(t, x + t p, p) - f^+(x, p)‖_{L^1}` for $t \ge 10$.
- `not_T2_literal_alpha_rate`: refutation of the literal $(1 + t)^{-3/2}$ $L^1$ scattering rate
  in Theorem 1.2 for arbitrarily small smooth compactly supported initial data.

## Source correspondence

Specification file `relativistic_Vlasov_equation.tex`:
- Section 1.2 (Theorem 1.2), lines 233--243: literal $(1 + t)^{-\alpha}$ scattering rate.

## Formalization notes

Refutes the literal $(1 + t)^{-\alpha}$ exponent in Theorem 1.2; the sharp
repaired convergence rate $(1 + t)^{-(\alpha - 1)}$ is proved in `Scattering.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_08072

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace NNReal RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Amplitude Upgrade and Attractive Bulk-on-Probe Force Bound -/

section ForceLowerBound

private def potentialSR (x : E3) : ℝ :=
  TauCeti.PDE.japaneseBracket x ^ (-(3 / 2 : ℝ))

private lemma six_hundred_twenty_le_waveOpDerivConst :
    (620 : ℝ) ≤ waveOpDerivConst (3 / 2) := by
  rw [waveOpDerivConst_apply]
  have hexp : (31 : ℝ) ≤ Real.exp (10 * (3 / 2 : ℝ) / (3 / 2 - 1)) := by
    rw [show (10 : ℝ) * (3 / 2 : ℝ) / (3 / 2 - 1) = 30 by norm_num]
    linarith [Real.add_one_le_exp (30 : ℝ)]
  have hfac : (10 : ℝ) / (3 / 2 - 1) = 20 := by norm_num
  rw [hfac]
  linarith

private lemma eta_bounds_of_hsmall {η₀' : ℝ} (hsmall : waveOpDerivConst (3 / 2) * η₀' ≤ 1 / 2) :
    η₀' ≤ 1 / 100 ∧ η₀' ≤ 3 / 2 := by
  have h620 := six_hundred_twenty_le_waveOpDerivConst
  have hle : η₀' ≤ 1 / 1240 := by
    by_cases h0 : 0 ≤ η₀'
    · have := (mul_le_mul_of_nonneg_right h620 h0).trans hsmall
      linarith
    · linarith
  exact ⟨hle.trans (by norm_num), hle.trans (by norm_num)⟩

private lemma one_lt_forceBootstrapConst :
    1 < forceBootstrapConst (3 / 2) (3 / 2) 4 := by
  have hvol : (4 * Real.pi / 3 : ℝ) = volume.real (Metric.ball (0 : E3) 1) := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  have hI4_ge : (1 : ℝ) < ∫ x : E3, TauCeti.PDE.japaneseBracket x ^ (-4 : ℝ) := by
    have hball : (1 : ℝ) < (1 / 4 : ℝ) * volume.real (Metric.ball (0 : E3) 1) := by
      rw [← hvol]; nlinarith [Real.pi_gt_three]
    have hmono : (1 / 4 : ℝ) * volume.real (Metric.ball (0 : E3) 1) ≤
        ∫ x : E3, TauCeti.PDE.japaneseBracket x ^ (-4 : ℝ) := by
      calc (1 / 4 : ℝ) * volume.real (Metric.ball (0 : E3) 1)
          = ∫ _ in Metric.ball (0 : E3) 1, (1 / 4 : ℝ) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in Metric.ball (0 : E3) 1, TauCeti.PDE.japaneseBracket x ^ (-4 : ℝ) :=
            setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
              (integrable_jb_neg_rpow_E3 (r := 4) (by norm_num)).integrableOn
              measurableSet_ball fun x hx ↦ by
                rw [Metric.mem_ball, dist_zero_right] at hx
                have hjb : TauCeti.PDE.japaneseBracket x ≤ Real.sqrt 2 := by
                  rw [TauCeti.PDE.japaneseBracket_apply]
                  exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg x])
                have hsq2 : TauCeti.PDE.japaneseBracket x ^ 4 ≤ 4 := by
                  calc TauCeti.PDE.japaneseBracket x ^ 4
                      ≤ Real.sqrt 2 ^ 4 := pow_le_pow_left₀
                          (TauCeti.PDE.japaneseBracket_nonneg x) hjb 4
                    _ = 4 := by
                        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]
                        norm_num
                rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num,
                  Real.rpow_neg (TauCeti.PDE.japaneseBracket_nonneg x), Real.rpow_natCast,
                  ← one_div]
                have hdiv := (one_div_le_one_div (by norm_num : (0 : ℝ) < 4)
                  (pow_pos (TauCeti.PDE.japaneseBracket_pos x) 4)).mpr hsq2
                linarith
        _ ≤ ∫ x : E3, TauCeti.PDE.japaneseBracket x ^ (-4 : ℝ) :=
            setIntegral_le_integral (integrable_jb_neg_rpow_E3 (r := 4) (by norm_num))
              (ae_of_all _ fun x ↦ Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg x) _)
    exact lt_of_lt_of_le hball hmono
  have hJ5_ge : (1 / 8 : ℝ) ≤ ∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ) := by
    have hball : (1 / 8 : ℝ) ≤ (1 / 32 : ℝ) * volume.real (Metric.ball (0 : E3) 1) := by
      rw [← hvol]; nlinarith [Real.pi_gt_three]
    calc (1 / 8 : ℝ) ≤ (1 / 32 : ℝ) * volume.real (Metric.ball (0 : E3) 1) := hball
      _ = ∫ _ in Metric.ball (0 : E3) 1, (1 / 32 : ℝ) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ p in Metric.ball (0 : E3) 1, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ) :=
          setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
            (integrable_jb_neg_rpow_E3 (r := 5) (by norm_num)).integrableOn
            measurableSet_ball fun p hp ↦ by
              rw [Metric.mem_ball, dist_zero_right] at hp
              have hjb : TauCeti.PDE.japaneseBracket p ≤ 2 := by
                rw [TauCeti.PDE.japaneseBracket_apply, Real.sqrt_le_left (by norm_num)]
                nlinarith [norm_nonneg p]
              have hp5 : TauCeti.PDE.japaneseBracket p ^ 5 ≤ 32 :=
                (pow_le_pow_left₀ (TauCeti.PDE.japaneseBracket_nonneg p) hjb 5).trans
                  (by norm_num)
              rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num,
                Real.rpow_neg (TauCeti.PDE.japaneseBracket_nonneg p), Real.rpow_natCast,
                ← one_div]
              have hdiv := (one_div_le_one_div (by norm_num : (0 : ℝ) < 32)
                (pow_pos (TauCeti.PDE.japaneseBracket_pos p) 5)).mpr hp5
              linarith
      _ ≤ ∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ) :=
          setIntegral_le_integral (integrable_jb_neg_rpow_E3 (r := 5) (by norm_num))
            (ae_of_all _ fun p ↦ Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg p) _)
  have hd_ge : (8 : ℝ) ^ 6 ≤ densitySupConst (3 / 2) 4 := by
    rw [densitySupConst_apply]
    have hmax : (1 : ℝ) ≤ max (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ))
        (∫ y : E3, TauCeti.PDE.japaneseBracket y ^ (-4 : ℝ)) :=
      hI4_ge.le.trans (le_max_right _ _)
    have hbase : (14 : ℝ) = 2 + 4 * (3 / 2 : ℝ) / ((3 / 2 : ℝ) - 1) := by norm_num
    rw [← hbase, show (4 : ℝ) + 5 = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc (8 : ℝ) ^ 6 ≤ 8 * 1 * (14 : ℝ) ^ 9 := by norm_num
      _ ≤ _ := by gcongr
  have hK_ge : 3 ≤ 2 * (3 / 2 : ℝ) *
      max (3 * volume.real (Metric.ball (0 : E3) 1) / (2 - (3 / 2 : ℝ))) 1 := by
    have := le_max_right (3 * volume.real (Metric.ball (0 : E3) 1) / (2 - (3 / 2 : ℝ))) 1
    linarith
  have h1 : (1 / 8 : ℝ) ≤ ((∫ x : E3, TauCeti.PDE.japaneseBracket x ^ (-4 : ℝ)) *
      (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ))) ^ ((2 - (3 / 2 : ℝ)) / 3) := by
    have hprod : (1 / 8 : ℝ) ≤ (∫ x : E3, TauCeti.PDE.japaneseBracket x ^ (-4 : ℝ)) *
        (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ)) := by nlinarith
    calc (1 / 8 : ℝ) = (1 / 8 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 / 8 : ℝ) ^ ((2 - (3 / 2 : ℝ)) / 3) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) hprod (by norm_num)
  have h2 : (8 ^ 5 : ℝ) ≤ densitySupConst (3 / 2) 4 ^ (((3 / 2 : ℝ) + 1) / 3) := by
    have hexp : ((8 : ℝ) ^ (6 : ℝ)) ^ (5 / 6 : ℝ) = 8 ^ (5 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    calc (8 : ℝ) ^ 5 = ((8 : ℝ) ^ (6 : ℝ)) ^ (5 / 6 : ℝ) := by
          rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hexp; exact hexp.symm
      _ ≤ densitySupConst (3 / 2) 4 ^ (((3 / 2 : ℝ) + 1) / 3) := by
          rw [show ((3 / 2 : ℝ) + 1) / 3 = 5 / 6 by norm_num,
            show ((8 : ℝ) ^ (6 : ℝ)) = (8 : ℝ) ^ (6 : ℕ) by norm_cast]
          exact Real.rpow_le_rpow (by norm_num) hd_ge (by norm_num)
  have hsecond_nn : 0 ≤ (80 * (∫ x : E3, TauCeti.PDE.japaneseBracket x ^ (-4 : ℝ)) *
      (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ))) ^ ((2 - (3 / 2 : ℝ)) / 3) *
      (2 * gradDensitySupConst (3 / 2) 4) ^ (((3 / 2 : ℝ) + 1) / 3) := by
    have := (gradDensitySupConst_pos (s := 4) (by norm_num : (1 : ℝ) < 3 / 2)).le
    have := (integral_japaneseBracket_neg_rpow_pos (s := 4) (by norm_num)).le
    have := (integral_japaneseBracket_neg_rpow_pos (s := 5) (by norm_num)).le
    positivity
  rw [forceBootstrapConst_apply]
  have hterm1 : 4096 ≤ ((∫ x : E3, TauCeti.PDE.japaneseBracket x ^ (-4 : ℝ)) *
      (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ))) ^ ((2 - (3 / 2 : ℝ)) / 3) *
      densitySupConst (3 / 2) 4 ^ (((3 / 2 : ℝ) + 1) / 3) :=
    calc (4096 : ℝ) = (1 / 8 : ℝ) * (8 ^ 5 : ℝ) := by norm_num
      _ ≤ _ := mul_le_mul h1 h2 (by norm_num) (by positivity)
  nlinarith

private lemma isDecayingForceField_upgrade {η₀_raw η' : ℝ}
    {f₀ : E3 → E3 → ℝ} {f : ℝ → E3 → E3 → ℝ}
    (hf : IsClassicalVlasovSol ⊤ 1 potentialSR f₀ f)
    (hE_raw : IsDecayingForceField (3 / 2) η₀_raw (selfForceField 1 potentialSR f))
    (hη₀_le : η₀_raw ≤ 3 / 2)
    (hsmall : waveOpDerivConst (3 / 2) * η₀_raw ≤ 1 / 2)
    (hf₀ : IsSmallInitialData 4 η' f₀) :
    IsDecayingForceField (3 / 2) (forceBootstrapConst (3 / 2) (3 / 2) 4 * η')
      (selfForceField 1 potentialSR f) := by
  have hw := shortRangePotential_japaneseBracket_neg_rpow (by norm_num : (1 : ℝ) < 3 / 2)
    (by norm_num : (3 / 2 : ℝ) < 2)
  have hboot := isDecayingForceField_selfForceField_perturbedFlowDist (c := (⊤ : WithTop ℝ))
    le_top (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num : (3 : ℝ) < 4) hη₀_le hsmall
    hw.shortRangeKernel hE_raw hf₀ 1
  rw [abs_one, mul_one] at hboot
  refine ⟨hE_raw.continuous, hE_raw.contDiff, hE_raw.continuous_fderiv, fun t ht x y ↦ ?_⟩
  have hft : f t = perturbedFlowDist ⊤ (selfForceField 1 potentialSR f) f₀ t := by
    ext a b
    exact eq_charFlow_of_isClassicalVlasovSol hf ht a b
  have hEt : selfForceField 1 potentialSR f t =
      selfForceField 1 potentialSR
        (perturbedFlowDist ⊤ (selfForceField 1 potentialSR f) f₀) t := by
    ext z i
    simp [selfForceField_apply, hft]
  rw [hEt]
  exact hboot.2.2.2 t ht x y

private lemma charX_top_eq_add_integral {E : ℝ → E3 → E3} (hE : IsCompactBoundedForceField E)
    (τ : ℝ) (x₀ p₀ : E3) :
    charX ⊤ E τ 0 x₀ p₀ = x₀ + ∫ r in (0 : ℝ)..τ, charP ⊤ E r 0 x₀ p₀ := by
  rw [charX_eq_integral hE ⊤ x₀ p₀, intervalIntegral.integral_symm, sub_neg_eq_add]
  congr 1
  exact intervalIntegral.integral_congr fun r _ ↦ KineticTransport.relativisticVelocity_top _

private lemma charX_top_norm_le_of_decay {η₀' : ℝ} {E : ℝ → E3 → E3}
    (hE : IsDecayingForceField (3 / 2) η₀' E) {τ : ℝ} (hτ : 0 ≤ τ) (x₀ p₀ : E3) :
    ‖charX ⊤ E τ 0 x₀ p₀‖ ≤ ‖x₀‖ + τ * (‖p₀‖ + η₀' / (3 / 2)) := by
  have hE_cb := hE.isCompactBoundedForceField
  rw [charX_top_eq_add_integral hE_cb τ x₀ p₀]
  have hint : ‖∫ r in (0 : ℝ)..τ, charP ⊤ E r 0 x₀ p₀‖ ≤
      (‖p₀‖ + η₀' / (3 / 2)) * |τ - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ by
      rw [Set.uIoc_of_le hτ] at hr
      have hP := norm_charP_sub_le (by norm_num : (1 : ℝ) < 3 / 2) hE ⊤ hr.1.le le_rfl x₀ p₀
      calc ‖charP ⊤ E r 0 x₀ p₀‖
          = ‖p₀ + (charP ⊤ E r 0 x₀ p₀ - p₀)‖ := by rw [add_sub_cancel]
        _ ≤ ‖p₀‖ + ‖charP ⊤ E r 0 x₀ p₀ - p₀‖ := norm_add_le _ _
        _ ≤ ‖p₀‖ + η₀' / (3 / 2) := add_le_add le_rfl hP
  rw [sub_zero, abs_of_nonneg hτ, mul_comm] at hint
  exact (norm_add_le _ _).trans (add_le_add le_rfl hint)

private lemma charX_top_zero_coord_ge_of_decay {η₀' : ℝ} {E : ℝ → E3 → E3}
    (hE : IsDecayingForceField (3 / 2) η₀' E) {τ : ℝ} (hτ : 0 ≤ τ) (x₀ p₀ : E3) :
    x₀ 0 + τ * (p₀ 0 - η₀' / (3 / 2)) ≤ (charX ⊤ E τ 0 x₀ p₀) 0 := by
  have hE_cb := hE.isCompactBoundedForceField
  rw [charX_top_eq_add_integral hE_cb τ x₀ p₀]
  have hcont_P : Continuous (fun r ↦ charP ⊤ E r 0 x₀ p₀) :=
    continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_charP hE_cb ⊤ r 0 x₀ p₀).continuousAt
  have hproj : ((∫ r in (0 : ℝ)..τ, charP ⊤ E r 0 x₀ p₀) 0) =
      ∫ r in (0 : ℝ)..τ, (charP ⊤ E r 0 x₀ p₀) 0 := by
    rw [intervalIntegral.integral_of_le hτ, intervalIntegral.integral_of_le hτ]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).integral_comp_comm
      ((hcont_P.intervalIntegrable 0 τ).1.mono_set Subset.rfl)).symm
  change x₀ 0 + τ * (p₀ 0 - η₀' / (3 / 2)) ≤
    x₀ 0 + (∫ r in (0 : ℝ)..τ, charP ⊤ E r 0 x₀ p₀) 0
  rw [hproj]
  have hmono : τ * (p₀ 0 - η₀' / (3 / 2)) ≤ ∫ r in (0 : ℝ)..τ, (charP ⊤ E r 0 x₀ p₀) 0 := by
    have hcon : ∫ _ in (0 : ℝ)..τ, (p₀ 0 - η₀' / (3 / 2)) = τ * (p₀ 0 - η₀' / (3 / 2)) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [← hcon]
    refine intervalIntegral.integral_mono_on hτ intervalIntegrable_const
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hcont_P).intervalIntegrable
        0 τ) fun r hr ↦ ?_
    have hP := norm_charP_sub_le (by norm_num : (1 : ℝ) < 3 / 2) hE ⊤ hr.1 le_rfl x₀ p₀
    have hcoord : |p₀ 0 - (charP ⊤ E r 0 x₀ p₀) 0| ≤ ‖charP ⊤ E r 0 x₀ p₀ - p₀‖ := by
      rw [norm_sub_rev]
      exact PiLp.norm_apply_le (p₀ - charP ⊤ E r 0 x₀ p₀) 0
    linarith [(abs_le.mp (hcoord.trans hP)).2]
  linarith

private lemma charX_top_bulk_norm_le {η₀' : ℝ} {E : ℝ → E3 → E3}
    (hE : IsDecayingForceField (3 / 2) η₀' E) (hη₀ : η₀' ≤ 1 / 100)
    {τ : ℝ} (hτ : 10 ≤ τ) {x₀ p₀ : E3} (hb : bulkBump x₀ p₀ ≠ 0) :
    ‖charX ⊤ E τ 0 x₀ p₀‖ ≤ (3 / 5 : ℝ) * τ := by
  obtain ⟨_, _, hx, hp⟩ := bulkBump_support_bounds hb
  have h1 : ‖charX ⊤ E τ 0 x₀ p₀‖ ≤ ‖x₀‖ + τ * (‖p₀‖ + η₀' / (3 / 2)) :=
    charX_top_norm_le_of_decay hE (by linarith) x₀ p₀
  have h2 : η₀' / (3 / 2) ≤ 1 / 150 := by linarith
  have h3 : (7 / 16 : ℝ) ≤ (7 / 160 : ℝ) * τ := by linarith
  nlinarith

private lemma charX_top_probe_bounds {η₀' : ℝ} {E : ℝ → E3 → E3}
    (hE : IsDecayingForceField (3 / 2) η₀' E) (hη₀ : η₀' ≤ 1 / 100)
    {τ : ℝ} (hτ : 10 ≤ τ) {q : E3 × E3} (hq : q ∈ probeOuterBox) :
    (8 / 5 : ℝ) * τ ≤ (charX ⊤ E τ 0 q.1 q.2) 0 ∧
      ‖charX ⊤ E τ 0 q.1 q.2‖ ≤ (5 / 2 : ℝ) * τ := by
  obtain ⟨hx, hp, hp0⟩ := norm_probeOuterBox_le hq
  have hx0 : -(1 / 4 : ℝ) ≤ q.1 0 := (abs_le.mp (hq.1 0)).1
  have h1 : q.1 0 + τ * (q.2 0 - η₀' / (3 / 2)) ≤ (charX ⊤ E τ 0 q.1 q.2) 0 :=
    charX_top_zero_coord_ge_of_decay hE (by linarith) q.1 q.2
  have h2 : ‖charX ⊤ E τ 0 q.1 q.2‖ ≤ ‖q.1‖ + τ * (‖q.2‖ + η₀' / (3 / 2)) :=
    charX_top_norm_le_of_decay hE (by linarith) q.1 q.2
  have hη_div : η₀' / (3 / 2) ≤ 1 / 150 := by linarith
  constructor
  · have hq0 : -(1 / 40 : ℝ) * τ ≤ q.1 0 := by linarith
    nlinarith
  · have hq_n : (7 / 16 : ℝ) ≤ (7 / 160 : ℝ) * τ := by linarith
    nlinarith

private lemma gradient_potentialSR_probe_bulk_le {τ : ℝ} (hτ : 10 ≤ τ) {x_p y : E3}
    (hy : ‖y‖ ≤ (3 / 5 : ℝ) * τ) (hx0 : (8 / 5 : ℝ) * τ ≤ x_p 0)
    (hx_norm : ‖x_p‖ ≤ (5 / 2 : ℝ) * τ) :
    (gradient potentialSR (x_p - y)) 0 ≤ -(15 / 1408 : ℝ) * (1 + τ) ^ (-(5 / 2 : ℝ)) := by
  have hgrad :=
    (KineticTransport.hasGradientAt_japaneseBracket_neg_rpow (3 / 2 : ℝ) (x_p - y)).gradient
  change gradient potentialSR (x_p - y) = _ at hgrad
  rw [hgrad, KineticTransport.smoothPotentialGradKernel_apply]
  simp only [PiLp.smul_apply, smul_eq_mul]
  have h1τ : 0 < 1 + τ := by linarith
  have hy0 : y 0 ≤ (3 / 5 : ℝ) * τ := ((PiLp.norm_apply_le y 0).trans hy).trans'
    (by simp only [Real.norm_eq_abs]; exact le_abs_self _)
  have hdiff0 : (10 / 11 : ℝ) * (1 + τ) ≤ (x_p - y) 0 := by
    change (10 / 11 : ℝ) * (1 + τ) ≤ x_p 0 - y 0
    linarith
  have hdiff_norm : ‖x_p - y‖ ≤ (31 / 10 : ℝ) * (1 + τ) := by
    calc ‖x_p - y‖ ≤ ‖x_p‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ (5 / 2 : ℝ) * τ + (3 / 5 : ℝ) * τ := add_le_add hx_norm hy
      _ ≤ (31 / 10 : ℝ) * (1 + τ) := by linarith
  have hsq_le : 1 + ‖x_p - y‖ ^ 2 ≤ 16 * (1 + τ) ^ 2 := by
    have hnsq : ‖x_p - y‖ ^ 2 ≤ ((31 / 10 : ℝ) * (1 + τ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdiff_norm 2
    nlinarith [sq_nonneg (1 + τ)]
  have hrpow_ge : (1 / 128 : ℝ) * (1 + τ) ^ (-(7 / 2 : ℝ)) ≤
      (1 + ‖x_p - y‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2 - 1) := by
    rw [show -(3 / 2 : ℝ) / 2 - 1 = -(7 / 4 : ℝ) by norm_num]
    have h16 : (16 * (1 + τ) ^ 2) ^ (-(7 / 4 : ℝ)) =
        (1 / 128 : ℝ) * (1 + τ) ^ (-(7 / 2 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _),
        show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num), show (4 : ℝ) * -(7 / 4 : ℝ) = -((7 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by norm_num), Real.rpow_natCast,
        show ((2 : ℝ) ^ 7)⁻¹ = (1 / 128 : ℝ) by norm_num,
        show (1 + τ) ^ 2 = (1 + τ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul h1τ.le, show (2 : ℝ) * -(7 / 4 : ℝ) = -(7 / 2 : ℝ) by norm_num]
    rw [← h16]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hsq_le (by norm_num)
  have hcomb : (1 + τ) ^ (-(7 / 2 : ℝ)) * (1 + τ) = (1 + τ) ^ (-(5 / 2 : ℝ)) := by
    conv_rhs => rw [show -(5 / 2 : ℝ) = -(7 / 2 : ℝ) + 1 by norm_num]
    rw [Real.rpow_add h1τ, Real.rpow_one]
  have hmul : (1 / 128 : ℝ) * (1 + τ) ^ (-(7 / 2 : ℝ)) * ((10 / 11 : ℝ) * (1 + τ)) ≤
      (1 + ‖x_p - y‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2 - 1) * (x_p - y) 0 :=
    mul_le_mul hrpow_ge hdiff0 (by positivity) (by positivity)
  calc -(3 / 2 : ℝ) * (1 + ‖x_p - y‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2 - 1) * (x_p - y) 0
      = -(3 / 2 : ℝ) * ((1 + ‖x_p - y‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2 - 1) * (x_p - y) 0) := by ring
    _ ≤ -(3 / 2 : ℝ) * ((1 / 128 : ℝ) * (1 + τ) ^ (-(7 / 2 : ℝ)) * ((10 / 11 : ℝ) * (1 + τ))) :=
        mul_le_mul_of_nonpos_left hmul (by norm_num)
    _ = -(15 / 1408 : ℝ) * ((1 + τ) ^ (-(7 / 2 : ℝ)) * (1 + τ)) := by ring
    _ = -(15 / 1408 : ℝ) * (1 + τ) ^ (-(5 / 2 : ℝ)) := by rw [hcomb]

private lemma integrable_perturbedFlowDist_compact {E : ℝ → E3 → E3}
    (hE : IsCompactBoundedForceField E) {η₀' : ℝ} (hE_dec : IsDecayingForceField (3 / 2) η₀' E)
    (hη₀ : η₀' ≤ 1 / 100) {g : E3 → E3 → ℝ} (hg_cd : ContDiff ℝ 1 (Function.uncurry g))
    {R_p : ℝ} (hsupp : ∀ x p : E3, g x p ≠ 0 → ‖p‖ ≤ R_p) (t : ℝ) (ht : 0 ≤ t) (y : E3) :
    Integrable (fun p : E3 ↦ perturbedFlowDist ⊤ E g t y p) volume := by
  have hcont : Continuous (fun p : E3 ↦ perturbedFlowDist ⊤ E g t y p) :=
    hg_cd.continuous.comp ((contDiff_charFlow hE ⊤ 0 t).continuous.comp
      (continuous_const.prodMk continuous_id))
  refine hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (R_p + 1))
      fun p hp ↦ ?_)
  rw [Function.mem_support, perturbedFlowDist_apply] at hp
  have hP := norm_charP_sub_le (by norm_num : (1 : ℝ) < 3 / 2) hE_dec ⊤ le_rfl ht y p
  have hp_le := hsupp _ _ hp
  rw [Metric.mem_closedBall, dist_zero_right]
  have htri : ‖p‖ ≤ ‖charP ⊤ E 0 t y p‖ + ‖p - charP ⊤ E 0 t y p‖ := by
    simpa only [add_sub_cancel] using norm_add_le (charP ⊤ E 0 t y p) (p - charP ⊤ E 0 t y p)
  rw [norm_sub_rev] at htri
  linarith

private lemma integrable_momentumAverage_mul_grad_potential {E : ℝ → E3 → E3}
    (hE : IsCompactBoundedForceField E) {s η : ℝ} (hs : 3 < s)
    {g : E3 → E3 → ℝ} (hg : IsSmallInitialData s η g) (t : ℝ) (x : E3) :
    Integrable
      (fun y : E3 ↦ momentumAverage (perturbedFlowDist ⊤ E g t) y • gradient potentialSR (x - y))
      volume := by
  have hw := shortRangePotential_japaneseBracket_neg_rpow (by norm_num : (1 : ℝ) < 3 / 2)
    (by norm_num : (3 / 2 : ℝ) < 2)
  have hK := hw.shortRangeKernel
  have hg_int : Integrable (Function.uncurry g) volume := integrable_isSmallInitialData hs hg
  have hρ_int := integrable_momentumAverage_perturbedFlowDist hE ⊤ hg_int t
  have hB₅ := hg.five_bounds (by linarith)
  obtain ⟨R₀, _, hR₀_nn, _, hRD₀⟩ := exists_compact_finiteWaveOpInv_bounds hE ⊤ (abs_nonneg t)
  have ht_m : t ∈ Set.Icc (-|t|) |t| := ⟨neg_abs_le t, le_abs_self t⟩
  have hp5 := integrable_jb_neg_rpow_E3 (r := 5) (by norm_num)
  have hpt : ∀ y p : E3, ‖perturbedFlowDist ⊤ E g t y p‖ ≤
      ((1 + R₀) ^ (5 : ℝ) * max hB₅.choose 0) * TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ) :=
    fun y p ↦ by
      rw [perturbedFlowDist_eq_wavePullbackDist, wavePullbackDist_apply]
      exact norm_comp_waveOp_le_japaneseBracket_neg_five hR₀_nn (hRD₀ t ht_m _).1 (H := g)
        (by rw [Real.norm_eq_abs]; exact (hB₅.choose_spec _ _).1)
  have hint_y : ∀ y : E3, Integrable (fun p : E3 ↦ perturbedFlowDist ⊤ E g t y p) volume :=
    fun y ↦ (hp5.const_mul ((1 + R₀) ^ (5 : ℝ) * max hB₅.choose 0)).mono'
      (hg.contDiff.continuous.comp ((contDiff_charFlow hE ⊤ 0 t).continuous.comp
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable (ae_of_all _ (hpt y))
  have hρ_bd : ∀ y : E3, |momentumAverage (perturbedFlowDist ⊤ E g t) y| ≤
      (1 + R₀) ^ (5 : ℝ) * max hB₅.choose 0 *
        ∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ) := fun y ↦ by
    rw [momentumAverage_apply, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans ((integral_mono (hint_y y).norm
      (hp5.const_mul _) (hpt y)).trans_eq (integral_const_mul _ _))
  exact KineticTransport.integrable_smul_kernel_sub_of_norm_le (by norm_num : (0 : ℝ) < 3 / 2)
    (by rw [finrank_euclideanSpace_fin]; norm_num) hK.2.2.1.le hK.2.2.2.1 hK.2.2.2.2
    hρ_int hρ_bd x

private lemma force_zero_coord_le_probe {M_bulk M_probe ε δ η₀' : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hsmall : waveOpDerivConst (3 / 2) * η₀' ≤ 1 / 2)
    (hMb : ∀ {r : ℝ}, 0 ≤ r → IsSmallInitialData 4 (r * M_bulk) (fun x p ↦ r * bulkBump x p))
    (hMp : ∀ {r s : ℝ}, 0 ≤ r → 0 ≤ s →
      IsSmallInitialData 4 (r * s * M_probe) (fun x p ↦ r * s * probeBump x p))
    (hprobe_small : forceBootstrapConst (3 / 2) (3 / 2) 4 * (δ * M_probe) ≤
      ((15 / 1408 : ℝ) * (1 / 4 : ℝ) ^ 6) / 4)
    {f : ℝ → E3 → E3 → ℝ} (hf : IsClassicalVlasovSol ⊤ 1 potentialSR (twoBumpData ε δ) f)
    (hE : IsDecayingForceField (3 / 2) η₀' (selfForceField 1 potentialSR f))
    {τ : ℝ} (hτ : 10 ≤ τ) {q₀ : E3 × E3} (hq₀ : q₀ ∈ probeOuterBox) :
    (selfForceField 1 potentialSR f τ
        (charX ⊤ (selfForceField 1 potentialSR f) τ 0 q₀.1 q₀.2)) 0 ≤
      -(3 * ((15 / 1408 : ℝ) * (1 / 4 : ℝ) ^ 6) / 4) * ε * (1 + τ) ^ (-(5 / 2 : ℝ)) := by
  let E := selfForceField 1 potentialSR f
  have hE_cb := hE.isCompactBoundedForceField
  have hw := shortRangePotential_japaneseBracket_neg_rpow (by norm_num : (1 : ℝ) < 3 / 2)
    (by norm_num : (3 / 2 : ℝ) < 2)
  have hK := hw.shortRangeKernel
  obtain ⟨hη₀, hη₀_le⟩ := eta_bounds_of_hsmall hsmall
  let f₀_bulk : E3 → E3 → ℝ := fun x p ↦ ε * bulkBump x p
  let f₀_probe : E3 → E3 → ℝ := fun x p ↦ ε * δ * probeBump x p
  have hf₀_bulk := hMb hε.le
  have hf₀_probe := hMp hε.le hδ.le
  have hf₀_b_int : Integrable (Function.uncurry f₀_bulk) volume :=
    integrable_isSmallInitialData (by norm_num : (3 : ℝ) < 4) hf₀_bulk
  let f_bulk := perturbedFlowDist ⊤ E f₀_bulk
  let f_probe := perturbedFlowDist ⊤ E f₀_probe
  let E_bulk := selfForceField 1 potentialSR f_bulk
  let E_probe := selfForceField 1 potentialSR f_probe
  have hτ0 : 0 ≤ τ := by linarith
  have hsplit_E : E τ = fun x ↦ E_bulk τ x + E_probe τ x := by
    ext x i
    have hfp : ∀ y p : E3, f τ y p = f_bulk τ y p + f_probe τ y p := fun y p ↦ by
      rw [eq_charFlow_of_isClassicalVlasovSol hf hτ0 y p]
      dsimp only [f_bulk, f_probe, perturbedFlowDist_apply, f₀_bulk, f₀_probe, E]
      rw [twoBumpData_apply]; ring
    have hmom : ∀ y : E3, momentumAverage (f τ) y =
        momentumAverage (f_bulk τ) y + momentumAverage (f_probe τ) y := fun y ↦ by
      simp only [momentumAverage_apply, hfp]
      exact integral_add
        (integrable_perturbedFlowDist_compact hE_cb hE hη₀ hf₀_bulk.contDiff (R_p := 3)
          (fun _ _ hb ↦ (bulkBump_support_bounds (right_ne_zero_of_mul hb)).2.2.2.trans
            (by norm_num)) τ hτ0 y)
        (integrable_perturbedFlowDist_compact hE_cb hE hη₀ hf₀_probe.contDiff (R_p := 3)
          (fun _ _ hp ↦ (norm_probeOuterBox_le
            (probeBump_support_bounds (right_ne_zero_of_mul hp))).2.1.trans (by norm_num))
          τ hτ0 y)
    have hi1 := integrable_momentumAverage_mul_grad_potential hE_cb (by norm_num : (3 : ℝ) < 4)
      hf₀_bulk τ x
    have hi2 := integrable_momentumAverage_mul_grad_potential hE_cb (by norm_num : (3 : ℝ) < 4)
      hf₀_probe τ x
    change (selfForceField 1 potentialSR f τ x) i = (E_bulk τ x + E_probe τ x) i
    simp only [E_bulk, E_probe, selfForceField_apply, one_smul, PiLp.add_apply]
    have hcongr : (fun y : E3 ↦ momentumAverage (f τ) y • gradient potentialSR (x - y)) =
        fun y ↦ momentumAverage (f_bulk τ) y • gradient potentialSR (x - y) +
          momentumAverage (f_probe τ) y • gradient potentialSR (x - y) := funext fun y ↦ by
      rw [hmom y, add_smul]
    rw [hcongr, integral_add hi1 hi2, PiLp.add_apply]
  let x_p := charX ⊤ E τ 0 q₀.1 q₀.2
  obtain ⟨hx_p0, hx_pn⟩ := charX_top_probe_bounds hE hη₀ hτ hq₀
  have hbulk_supp : ∀ y : E3, (3 / 5 : ℝ) * τ < ‖y‖ → momentumAverage (f_bulk τ) y = 0 :=
    fun y hy ↦ by
      rw [momentumAverage_apply]
      have hzero : (fun p : E3 ↦ f_bulk τ y p) = 0 := funext fun p ↦ by
        dsimp only [f_bulk, perturbedFlowDist_apply, f₀_bulk]
        by_contra hne
        have hbnz : bulkBump (charX ⊤ E 0 τ y p) (charP ⊤ E 0 τ y p) ≠ 0 :=
          right_ne_zero_of_mul hne
        have hinv : charFlow ⊤ E τ 0 (charX ⊤ E 0 τ y p) (charP ⊤ E 0 τ y p) = (y, p) :=
          charFlow_inv hE_cb ⊤ τ 0 y p
        have hy_eq : charX ⊤ E τ 0 (charX ⊤ E 0 τ y p) (charP ⊤ E 0 τ y p) = y :=
          congrArg Prod.fst hinv
        have hbd := charX_top_bulk_norm_le hE hη₀ hτ hbnz
        rw [hy_eq] at hbd
        linarith
      simp [hzero]
  have hbulk_nn : ∀ y : E3, 0 ≤ momentumAverage (f_bulk τ) y := fun y ↦
    momentumAverage_nonneg fun p ↦ mul_nonneg hε.le (bulkBump_nonneg _ _)
  have hbulk_int : Integrable (momentumAverage (f_bulk τ)) volume :=
    integrable_momentumAverage_perturbedFlowDist hE_cb ⊤ hf₀_b_int τ
  have hbulk_mass : ε * (1 / 4 : ℝ) ^ 6 ≤ ∫ y : E3, momentumAverage (f_bulk τ) y := by
    rw [integral_momentumAverage_perturbedFlowDist hE_cb ⊤ hf₀_b_int τ]
    change ε * (1 / 4 : ℝ) ^ 6 ≤ ∫ q : E3 × E3, ε * bulkBump q.1 q.2
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left bulkBump_mass_ge hε.le
  have hEbulk_le : (E_bulk τ x_p) 0 ≤
      -((15 / 1408 : ℝ) * (1 / 4 : ℝ) ^ 6) * ε * (1 + τ) ^ (-(5 / 2 : ℝ)) := by
    have hint_g := integrable_momentumAverage_mul_grad_potential hE_cb (by norm_num : (3 : ℝ) < 4)
      hf₀_bulk τ x_p
    have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).integral_comp_comm hint_g
    have hcoord_eq : (E_bulk τ x_p) 0 =
        ∫ y : E3, momentumAverage (f_bulk τ) y * (gradient potentialSR (x_p - y)) 0 := by
      dsimp only [E_bulk]; rw [selfForceField_apply, one_smul]
      change (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))
        (∫ y : E3, momentumAverage (f_bulk τ) y • gradient potentialSR (x_p - y)) = _
      rw [← hcomm]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by
        simp only [ContinuousLinearMap.map_smul, smul_eq_mul]; rfl)
    have hpt_le : ∀ y : E3,
        momentumAverage (f_bulk τ) y * (gradient potentialSR (x_p - y)) 0 ≤
          (-(15 / 1408 : ℝ) * (1 + τ) ^ (-(5 / 2 : ℝ))) * momentumAverage (f_bulk τ) y :=
      fun y ↦ by
        rcases le_or_gt ‖y‖ ((3 / 5 : ℝ) * τ) with hy | hy
        · have hg_le := gradient_potentialSR_probe_bulk_le hτ hy hx_p0 hx_pn
          exact (mul_le_mul_of_nonneg_left hg_le (hbulk_nn y)).trans_eq (mul_comm _ _)
        · rw [hbulk_supp y hy, zero_mul, mul_zero]
    rw [hcoord_eq]
    have hmono := integral_mono ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).integrable_comp hint_g)
      (hbulk_int.const_mul _) hpt_le
    rw [integral_const_mul] at hmono
    have h1τ_nn : 0 ≤ (1 + τ) ^ (-(5 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
    have hcoef_np : -(15 / 1408 : ℝ) * (1 + τ) ^ (-(5 / 2 : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by norm_num) h1τ_nn
    calc ∫ y : E3, momentumAverage (f_bulk τ) y * (gradient potentialSR (x_p - y)) 0
        ≤ -(15 / 1408 : ℝ) * (1 + τ) ^ (-(5 / 2 : ℝ)) *
            ∫ y : E3, momentumAverage (f_bulk τ) y := hmono
      _ ≤ -(15 / 1408 : ℝ) * (1 + τ) ^ (-(5 / 2 : ℝ)) * (ε * (1 / 4 : ℝ) ^ 6) :=
          mul_le_mul_of_nonpos_left hbulk_mass hcoef_np
      _ = -((15 / 1408 : ℝ) * (1 / 4 : ℝ) ^ 6) * ε * (1 + τ) ^ (-(5 / 2 : ℝ)) := by ring
  have hEprobe_le : |(E_probe τ x_p) 0| ≤
      ((15 / 1408 : ℝ) * (1 / 4 : ℝ) ^ 6) / 4 * ε * (1 + τ) ^ (-(5 / 2 : ℝ)) := by
    have hb := isDecayingForceField_selfForceField_perturbedFlowDist (c := (⊤ : WithTop ℝ))
      le_top (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num : (3 : ℝ) < 4)
      hη₀_le hsmall hK hE hf₀_probe 1
    rw [abs_one, mul_one] at hb
    have hnorm := hb.norm_le hτ0 x_p
    change ‖E_probe τ x_p‖ ≤
      forceBootstrapConst (3 / 2) (3 / 2) 4 * (ε * δ * M_probe) *
        (1 + τ) ^ (-(3 / 2 + 1 : ℝ)) at hnorm
    have hcoord : |(E_probe τ x_p) 0| ≤ ‖E_probe τ x_p‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (E_probe τ x_p) 0
    have hpow_eq : (1 + τ) ^ (-(3 / 2 + 1 : ℝ)) = (1 + τ) ^ (-(5 / 2 : ℝ)) := by norm_num
    have h1τ_nn : 0 ≤ (1 + τ) ^ (-(5 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
    have hamp : forceBootstrapConst (3 / 2) (3 / 2) 4 * (ε * δ * M_probe) ≤
        ((15 / 1408 : ℝ) * (1 / 4 : ℝ) ^ 6) / 4 * ε := by
      calc forceBootstrapConst (3 / 2) (3 / 2) 4 * (ε * δ * M_probe)
          = ε * (forceBootstrapConst (3 / 2) (3 / 2) 4 * (δ * M_probe)) := by ring
        _ ≤ ε * (((15 / 1408 : ℝ) * (1 / 4 : ℝ) ^ 6) / 4) :=
            mul_le_mul_of_nonneg_left hprobe_small hε.le
        _ = ((15 / 1408 : ℝ) * (1 / 4 : ℝ) ^ 6) / 4 * ε := by ring
    calc |(E_probe τ x_p) 0| ≤ ‖E_probe τ x_p‖ := hcoord
      _ ≤ forceBootstrapConst (3 / 2) (3 / 2) 4 * (ε * δ * M_probe) *
            (1 + τ) ^ (-(5 / 2 : ℝ)) := by rwa [hpow_eq] at hnorm
      _ ≤ ((15 / 1408 : ℝ) * (1 / 4 : ℝ) ^ 6) / 4 * ε * (1 + τ) ^ (-(5 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hamp h1τ_nn
  change (E τ x_p) 0 ≤ _
  rw [hsplit_E, PiLp.add_apply]
  linarith [le_abs_self ((E_probe τ x_p) 0), (abs_le.mp hEprobe_le).2]

end ForceLowerBound

/-! ### 2. Sharp $(1 + t)^{-1/2}$ Lower Bound and Refutation of Literal Theorem 1.2 -/

section ScatteringLowerBound

private lemma hasDerivAt_neg_two_inv_sqrt {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivAt (fun r : ℝ ↦ -(2 * (1 + r) ^ (-(1 / 2 : ℝ)))) ((1 + τ) ^ (-(3 / 2 : ℝ))) τ := by
  have h1τ : (0 : ℝ) < 1 + τ := by linarith
  have hd := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ))
    (Or.inl h1τ.ne')).comp τ ((hasDerivAt_id τ).const_add 1)
  refine ((hd.const_mul 2).neg).congr_deriv ?_
  simp only [mul_one, show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
  ring

private lemma tendsto_neg_two_inv_sqrt :
    Tendsto (fun r : ℝ ↦ -(2 * (1 + r) ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop tendsto_id)
  simpa using (h.const_mul 2).neg

private lemma integrableOn_Ioi_neg_three_halves {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun τ : ℝ ↦ (1 + τ) ^ (-(3 / 2 : ℝ))) (Set.Ioi t) volume :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun τ hτ ↦ hasDerivAt_neg_two_inv_sqrt (ht.trans (Set.mem_Ici.mp hτ)))
    (fun τ hτ ↦ Real.rpow_nonneg (by linarith [(Set.mem_Ioi.mp hτ).le]) _)
    tendsto_neg_two_inv_sqrt

private lemma setIntegral_Ioi_neg_three_halves {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ in Set.Ioi t, (1 + τ) ^ (-(3 / 2 : ℝ)) = 2 * (1 + t) ^ (-(1 / 2 : ℝ)) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun τ hτ ↦ hasDerivAt_neg_two_inv_sqrt (ht.trans (Set.mem_Ici.mp hτ)))
    (fun τ hτ ↦ Real.rpow_nonneg (by linarith [(Set.mem_Ioi.mp hτ).le]) _)
    tendsto_neg_two_inv_sqrt]
  ring

private lemma limitingWaveOpInv_finiteWaveOp_probeInner {M_bulk M_probe ε δ η₀' : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hsmall : waveOpDerivConst (3 / 2) * η₀' ≤ 1 / 2)
    (hquad : (52 / 3 : ℝ) * waveOpDerivConst (3 / 2) * η₀' ^ 2 ≤
      (4 * ((15 / 1408 : ℝ) * (1 / 4 : ℝ) ^ 6) / 11) * ε)
    (hMb : ∀ {r : ℝ}, 0 ≤ r → IsSmallInitialData 4 (r * M_bulk) (fun x p ↦ r * bulkBump x p))
    (hMp : ∀ {r s : ℝ}, 0 ≤ r → 0 ≤ s →
      IsSmallInitialData 4 (r * s * M_probe) (fun x p ↦ r * s * probeBump x p))
    (hprobe_small : forceBootstrapConst (3 / 2) (3 / 2) 4 * (δ * M_probe) ≤
      ((15 / 1408 : ℝ) * (1 / 4 : ℝ) ^ 6) / 4)
    {f : ℝ → E3 → E3 → ℝ} (hf : IsClassicalVlasovSol ⊤ 1 potentialSR (twoBumpData ε δ) f)
    (hE : IsDecayingForceField (3 / 2) η₀' (selfForceField 1 potentialSR f))
    {t : ℝ} (ht : 10 ≤ t) {q₀ : E3 × E3} (hq₀ : q₀ ∈ probeInnerBox) :
    let E := selfForceField 1 potentialSR f
    let z' := limitingWaveOpInv ⊤ E (finiteWaveOp ⊤ E t q₀)
    z' ∈ probeBox ∧
      ((15 / 1408 : ℝ) * (1 / 4 : ℝ) ^ 6) * ε * (1 + t) ^ (-(1 / 2 : ℝ)) ≤
        |z'.1 0 - q₀.1 0| := by
  intro E z'
  have hE_cb := hE.isCompactBoundedForceField
  obtain ⟨_, hη₀_le⟩ := eta_bounds_of_hsmall hsmall
  have ht0 : 0 ≤ t := by linarith
  have hzf_inv : finiteWaveOpInv ⊤ E t (finiteWaveOp ⊤ E t q₀) = q₀ :=
    finiteWaveOpInv_finiteWaveOp hE_cb ⊤ t q₀
  have hdiff_raw := norm_finiteWaveOpInv_sub_limitingWaveOpInv_le le_top
    (by norm_num : (1 : ℝ) < 3 / 2) hη₀_le hsmall hE ht0 (finiteWaveOp ⊤ E t q₀)
  rw [hzf_inv, norm_sub_rev] at hdiff_raw
  have hconst_eq : 2 * (4 / ((3 / 2 : ℝ) - 1) + 1 / (3 / 2 : ℝ)) = 52 / 3 := by norm_num
  have hexp_eq : -((3 / 2 : ℝ) - 1) = -(1 / 2 : ℝ) := by norm_num
  rw [hconst_eq, hexp_eq] at hdiff_raw
  have hdiff_le : ‖z' - q₀‖ ≤ (52 / 3 : ℝ) * η₀' * (1 + t) ^ (-(1 / 2 : ℝ)) := hdiff_raw
  have hrpow_le_one : (1 + t) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hη_le_1240 : η₀' ≤ 1 / 1240 := by
    have h620 := six_hundred_twenty_le_waveOpDerivConst
    by_cases h0 : 0 ≤ η₀'
    · have := (mul_le_mul_of_nonneg_right h620 h0).trans hsmall; linarith
    · linarith
  have hdist_box : ‖z' - q₀‖ ≤ 1 / 16 := by
    have h1 : (52 / 3 : ℝ) * η₀' * (1 + t) ^ (-(1 / 2 : ℝ)) ≤ (52 / 3 : ℝ) * η₀' := by
      have hη0_nn := hE.nonneg
      exact mul_le_of_le_one_right (by positivity) hrpow_le_one
    linarith [hdiff_le.trans h1]
  have hz'_box : z' ∈ probeBox := probeBox_of_dist_probeInnerBox hq₀ hdist_box
  refine ⟨hz'_box, ?_⟩
  let R : E3 × E3 → E3 × E3 := fun w ↦ limitingWaveOp ⊤ E w - w
  have hR_cd : ContDiff ℝ 1 R := (contDiff_limitingWaveOp le_top (by norm_num) hE).sub contDiff_id
  have hR_lip : ‖R z' - R q₀‖ ≤ (waveOpDerivConst (3 / 2) * η₀') * ‖z' - q₀‖ := by
    refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ hR_cd.differentiable one_ne_zero w) (fun w _ ↦ ?_) (mem_univ q₀) (mem_univ z')
    have hfd : fderiv ℝ R w =
        fderiv ℝ (limitingWaveOp ⊤ E) w - ContinuousLinearMap.id ℝ (E3 × E3) :=
      (((contDiff_limitingWaveOp le_top (by norm_num) hE).differentiable one_ne_zero
        w).hasFDerivAt.sub (hasFDerivAt_id w)).fderiv
    rw [hfd]
    exact norm_fderiv_limitingWaveOp_sub_id_le le_top (by norm_num : (1 : ℝ) < 3 / 2) hη₀_le hE w
  have hR_err : |(R z' - R q₀).1 0| ≤
      (4 * ((15 / 1408 : ℝ) * (1 / 4 : ℝ) ^ 6) / 11) * ε * (1 + t) ^ (-(1 / 2 : ℝ)) := by
    have hc : |(R z' - R q₀).1 0| ≤ ‖R z' - R q₀‖ := by
      have h0 : |(R z' - R q₀).1 0| ≤ ‖(R z' - R q₀).1‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (R z' - R q₀).1 0
      exact h0.trans (norm_fst_le _)
    have hWC_nn : 0 ≤ waveOpDerivConst (3 / 2) * η₀' :=
      mul_nonneg (waveOpDerivConst_pos (by norm_num)).le hE.nonneg
    calc |(R z' - R q₀).1 0| ≤ ‖R z' - R q₀‖ := hc
      _ ≤ (waveOpDerivConst (3 / 2) * η₀') * ‖z' - q₀‖ := hR_lip
      _ ≤ (waveOpDerivConst (3 / 2) * η₀') *
            ((52 / 3 : ℝ) * η₀' * (1 + t) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiff_le hWC_nn
      _ = ((52 / 3 : ℝ) * waveOpDerivConst (3 / 2) * η₀' ^ 2) * (1 + t) ^ (-(1 / 2 : ℝ)) := by
          ring
      _ ≤ (4 * ((15 / 1408 : ℝ) * (1 / 4 : ℝ) ^ 6) / 11) * ε * (1 + t) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hquad (Real.rpow_nonneg (by linarith) _)
  have htail_eq : (finiteWaveOp ⊤ E t q₀ - limitingWaveOp ⊤ E q₀).1 =
      ∫ τ in Set.Ioi t, τ • E τ (charX ⊤ E τ 0 q₀.1 q₀.2) := by
    have hint0 := integrableOn_limitingWaveOp_fst (by norm_num : (1 : ℝ) < 3 / 2) hE ⊤ q₀
    have hsplit := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint0.mono_set Set.Ioc_subset_Ioi_self) (hint0.mono_set (Set.Ioi_subset_Ioi ht0))
    rw [Set.Ioc_union_Ioi_eq_Ioi ht0, ← intervalIntegral.integral_of_le ht0] at hsplit
    rw [Prod.fst_sub, finiteWaveOp_fst_eq hE_cb ⊤ ht0 q₀, limitingWaveOp_apply,
      sub_sub_sub_cancel_left, (eq_sub_of_add_eq' hsplit.symm).symm]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    rw [KineticTransport.relativisticJacobian_top, ContinuousLinearMap.id_apply]
  have hint_tail : IntegrableOn (fun τ : ℝ ↦ τ • E τ (charX ⊤ E τ 0 q₀.1 q₀.2))
      (Set.Ioi t) volume := by
    have hint0 := (integrableOn_limitingWaveOp_fst (by norm_num : (1 : ℝ) < 3 / 2) hE ⊤
      q₀).mono_set (Set.Ioi_subset_Ioi ht0)
    refine hint0.congr_fun (fun τ _ ↦ ?_) measurableSet_Ioi
    dsimp only [E]
    rw [KineticTransport.relativisticJacobian_top, ContinuousLinearMap.id_apply]
  have hproj_tail : (finiteWaveOp ⊤ E t q₀ - limitingWaveOp ⊤ E q₀).1 0 =
      ∫ τ in Set.Ioi t, τ * (E τ (charX ⊤ E τ 0 q₀.1 q₀.2)) 0 := by
    rw [htail_eq]
    have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).integral_comp_comm hint_tail
    change (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))
      (∫ τ in Set.Ioi t, τ • E τ (charX ⊤ E τ 0 q₀.1 q₀.2)) = _
    rw [← hcomm]
    exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by
      simp only [ContinuousLinearMap.map_smul, smul_eq_mul]; rfl
  have hmain_le : (finiteWaveOp ⊤ E t q₀ - limitingWaveOp ⊤ E q₀).1 0 ≤
      -(15 * ((15 / 1408 : ℝ) * (1 / 4 : ℝ) ^ 6) / 11) * ε * (1 + t) ^ (-(1 / 2 : ℝ)) := by
    rw [hproj_tail]
    let c_bulk := (15 / 1408 : ℝ) * (1 / 4 : ℝ) ^ 6
    have hint_proj : IntegrableOn (fun τ : ℝ ↦ τ * (E τ (charX ⊤ E τ 0 q₀.1 q₀.2)) 0)
        (Set.Ioi t) volume :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).integrable_comp hint_tail).congr
        (ae_of_all _ fun τ ↦ by
          simp only [ContinuousLinearMap.map_smul, smul_eq_mul]; rfl)
    have hmono := setIntegral_mono_on hint_proj
      ((integrableOn_Ioi_neg_three_halves ht0).const_mul (-(15 * c_bulk / 22) * ε))
      measurableSet_Ioi fun τ hτ ↦ ?_
    · rw [MeasureTheory.integral_const_mul, setIntegral_Ioi_neg_three_halves ht0] at hmono
      calc ∫ τ in Set.Ioi t, τ * (E τ (charX ⊤ E τ 0 q₀.1 q₀.2)) 0
          ≤ -(15 * c_bulk / 22) * ε * (2 * (1 + t) ^ (-(1 / 2 : ℝ))) := hmono
        _ = -(15 * c_bulk / 11) * ε * (1 + t) ^ (-(1 / 2 : ℝ)) := by ring
    · have hτ10 : 10 ≤ τ := ht.trans (Set.mem_Ioi.mp hτ).le
      have hE_le := force_zero_coord_le_probe hε hδ hsmall hMb hMp hprobe_small hf hE hτ10
        (probeBox_subset_probeOuterBox (probeInnerBox_subset_probeBox hq₀))
      have h1τ : 0 < 1 + τ := by linarith
      have hτ_ge : (10 / 11 : ℝ) * (1 + τ) ≤ τ := by linarith
      have hneg : -(3 * c_bulk / 4) * ε * (1 + τ) ^ (-(5 / 2 : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num [c_bulk]) hε.le)
          (Real.rpow_nonneg h1τ.le _)
      have hpow : (1 + τ) * (1 + τ) ^ (-(5 / 2 : ℝ)) = (1 + τ) ^ (-(3 / 2 : ℝ)) := by
        conv_lhs => lhs; rw [← Real.rpow_one (1 + τ)]
        rw [← Real.rpow_add h1τ]
        norm_num
      calc τ * (E τ (charX ⊤ E τ 0 q₀.1 q₀.2)) 0
          ≤ τ * (-(3 * c_bulk / 4) * ε * (1 + τ) ^ (-(5 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hE_le (by linarith)
        _ ≤ ((10 / 11 : ℝ) * (1 + τ)) * (-(3 * c_bulk / 4) * ε * (1 + τ) ^ (-(5 / 2 : ℝ))) :=
            mul_le_mul_of_nonpos_right hτ_ge hneg
        _ = -(15 * c_bulk / 22) * ε * ((1 + τ) * (1 + τ) ^ (-(5 / 2 : ℝ))) := by ring
        _ = -(15 * c_bulk / 22) * ε * (1 + τ) ^ (-(3 / 2 : ℝ)) := by rw [hpow]
  have hz_eq : z' - q₀ = (finiteWaveOp ⊤ E t q₀ - limitingWaveOp ⊤ E q₀) - (R z' - R q₀) := by
    have hz' : limitingWaveOp ⊤ E z' = finiteWaveOp ⊤ E t q₀ :=
      limitingWaveOp_limitingWaveOpInv le_top (by norm_num : (1 : ℝ) < 3 / 2) hη₀_le hsmall hE
        (finiteWaveOp ⊤ E t q₀)
    dsimp only [R]; rw [hz']; abel
  have hdiff0 : (z'.1 0 - q₀.1 0) ≤
      -((15 / 1408 : ℝ) * (1 / 4 : ℝ) ^ 6) * ε * (1 + t) ^ (-(1 / 2 : ℝ)) := by
    have hc : z'.1 0 - q₀.1 0 =
        (finiteWaveOp ⊤ E t q₀ - limitingWaveOp ⊤ E q₀).1 0 - (R z' - R q₀).1 0 := by
      simpa using congrArg (fun w : E3 × E3 ↦ w.1 0) hz_eq
    rw [hc]
    linarith [(abs_le.mp hR_err).1]
  exact le_trans (by linarith) (neg_le_abs (z'.1 0 - q₀.1 0))

/-- Sharp $\Omega((1 + t)^{-1/2})$ $L^1(\mathbb{R}^6)$ scattering lower bound for the
two-bump solution $f$ of `twoBumpData ε δ` for all $t \ge 10$. -/
theorem scattering_lower_bound_twoBumpData {M_bulk M_probe ε δ η₀' : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hsmall : waveOpDerivConst (3 / 2) * η₀' ≤ 1 / 2)
    (hquad : (52 / 3 : ℝ) * waveOpDerivConst (3 / 2) * η₀' ^ 2 ≤
      (4 * ((15 / 1408 : ℝ) * (1 / 4 : ℝ) ^ 6) / 11) * ε)
    (hMb : ∀ {r : ℝ}, 0 ≤ r → IsSmallInitialData 4 (r * M_bulk) (fun x p ↦ r * bulkBump x p))
    (hMp : ∀ {r s : ℝ}, 0 ≤ r → 0 ≤ s →
      IsSmallInitialData 4 (r * s * M_probe) (fun x p ↦ r * s * probeBump x p))
    (hprobe_small : forceBootstrapConst (3 / 2) (3 / 2) 4 * (δ * M_probe) ≤
      ((15 / 1408 : ℝ) * (1 / 4 : ℝ) ^ 6) / 4)
    {f : ℝ → E3 → E3 → ℝ}
    (hf : IsClassicalVlasovSol ⊤ 1
      (fun x : E3 ↦ TauCeti.PDE.japaneseBracket x ^ (-(3 / 2 : ℝ))) (twoBumpData ε δ) f)
    (hE : IsDecayingForceField (3 / 2) η₀'
      (selfForceField 1 (fun x : E3 ↦ TauCeti.PDE.japaneseBracket x ^ (-(3 / 2 : ℝ))) f))
    {t : ℝ} (ht : 10 ≤ t) :
    Integrable (fun z : E3 × E3 ↦
      |f t (z.1 + t • z.2) z.2 -
        scatteringProfile ⊤
          (selfForceField 1 (fun x : E3 ↦ TauCeti.PDE.japaneseBracket x ^ (-(3 / 2 : ℝ))) f)
          (twoBumpData ε δ) z|) volume ∧
    (1 / 8 : ℝ) ^ 6 * ((15 / 1408 : ℝ) * (1 / 4 : ℝ) ^ 6) * ε ^ 2 * δ *
        (1 + t) ^ (-(1 / 2 : ℝ)) ≤
      ∫ z : E3 × E3,
        |f t (z.1 + t • z.2) z.2 -
          scatteringProfile ⊤
            (selfForceField 1 (fun x : E3 ↦ TauCeti.PDE.japaneseBracket x ^ (-(3 / 2 : ℝ))) f)
            (twoBumpData ε δ) z| := by
  let E := selfForceField 1 (fun x : E3 ↦ TauCeti.PDE.japaneseBracket x ^ (-(3 / 2 : ℝ))) f
  have hE_cb : IsCompactBoundedForceField E := hE.isCompactBoundedForceField
  obtain ⟨_, hη₀_le⟩ := eta_bounds_of_hsmall hsmall
  have ht0 : 0 ≤ t := by linarith
  have hf₀_int : Integrable (Function.uncurry (twoBumpData ε δ)) volume :=
    (contDiff_twoBumpData ε δ).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_twoBumpData ε δ)
  have hscat_int : Integrable (fun z : E3 × E3 ↦
      |f t (z.1 + t • z.2) z.2 - scatteringProfile ⊤ E (twoBumpData ε δ) z|) volume := by
    have h1 := integrable_scatteredDist hf hf₀_int ht0
    have h1' : Integrable (fun z : E3 × E3 ↦ f t (z.1 + t • z.2) z.2) volume := by
      simpa only [KineticTransport.relativisticVelocity_top] using h1
    have h2 := integrable_scatteringProfile le_top (by norm_num : (1 : ℝ) < 3 / 2)
      hη₀_le hsmall hE hf₀_int
    exact (h1'.sub h2).abs
  refine ⟨hscat_int, ?_⟩
  let g : E3 × E3 → ℝ := fun w ↦
    |twoBumpData ε δ w.1 w.2 -
      twoBumpData ε δ (limitingWaveOpInv ⊤ E (finiteWaveOp ⊤ E t w)).1
        (limitingWaveOpInv ⊤ E (finiteWaveOp ⊤ E t w)).2|
  have hcov : ∫ z : E3 × E3,
      |f t (z.1 + t • z.2) z.2 - scatteringProfile ⊤ E (twoBumpData ε δ) z| =
      ∫ w : E3 × E3, g w := by
    have hcomp : (fun z : E3 × E3 ↦ g (finiteWaveOpInv ⊤ E t z)) =
        fun z : E3 × E3 ↦
          |f t (z.1 + t • z.2) z.2 - scatteringProfile ⊤ E (twoBumpData ε δ) z| := by
      ext z
      dsimp only [g]
      rw [finiteWaveOp_finiteWaveOpInv hE_cb ⊤ t z, scatteringProfile_apply]
      congr 2
      rw [eq_charFlow_of_isClassicalVlasovSol hf ht0, finiteWaveOpInv_apply, freeFlow_apply,
        KineticTransport.relativisticVelocity_top, charX_apply, charP_apply]
    rw [← hcomp]
    exact integral_comp_finiteWaveOpInv hE_cb ⊤ t g
  have hg_int : Integrable g volume := by
    refine (integrable_comp_finiteWaveOpInv_iff hE_cb ⊤ t g).mp ?_
    refine hscat_int.congr (ae_of_all _ fun z ↦ ?_)
    dsimp only [g]
    rw [finiteWaveOp_finiteWaveOpInv hE_cb ⊤ t z, scatteringProfile_apply]
    congr 2
    rw [eq_charFlow_of_isClassicalVlasovSol hf ht0, finiteWaveOpInv_apply, freeFlow_apply,
      KineticTransport.relativisticVelocity_top, charX_apply, charP_apply]
  let c_low : ℝ := ((15 / 1408 : ℝ) * (1 / 4 : ℝ) ^ 6) * ε ^ 2 * δ * (1 + t) ^ (-(1 / 2 : ℝ))
  have hpt : ∀ w ∈ probeInnerBox, c_low ≤ g w := fun w hw ↦ by
    obtain ⟨hz'_box, hdiff⟩ := limitingWaveOpInv_finiteWaveOp_probeInner hε hδ hsmall hquad
      hMb hMp hprobe_small hf hE ht hw
    change limitingWaveOpInv ⊤ E (finiteWaveOp ⊤ E t w) ∈ probeBox at hz'_box
    change ((15 / 1408 : ℝ) * (1 / 4 : ℝ) ^ 6) * ε * (1 + t) ^ (-(1 / 2 : ℝ)) ≤
      |(limitingWaveOpInv ⊤ E (finiteWaveOp ⊤ E t w)).1 0 - w.1 0| at hdiff
    have hw_box := probeInnerBox_subset_probeBox hw
    dsimp only [g]
    rw [twoBumpData_eq_on_probeBox hw_box, twoBumpData_eq_on_probeBox hz'_box]
    have hsub : ε * δ * (w.1 0 + 1 / 4) -
        ε * δ * ((limitingWaveOpInv ⊤ E (finiteWaveOp ⊤ E t w)).1 0 + 1 / 4) =
        -(ε * δ * ((limitingWaveOpInv ⊤ E (finiteWaveOp ⊤ E t w)).1 0 - w.1 0)) := by ring
    rw [hsub, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg hε.le hδ.le)]
    calc c_low = (ε * δ) * (((15 / 1408 : ℝ) * (1 / 4 : ℝ) ^ 6) * ε *
            (1 + t) ^ (-(1 / 2 : ℝ))) := by dsimp [c_low]; ring
      _ ≤ (ε * δ) * |(limitingWaveOpInv ⊤ E (finiteWaveOp ⊤ E t w)).1 0 - w.1 0| :=
          mul_le_mul_of_nonneg_left hdiff (mul_nonneg hε.le hδ.le)
  calc (1 / 8 : ℝ) ^ 6 * ((15 / 1408 : ℝ) * (1 / 4 : ℝ) ^ 6) * ε ^ 2 * δ *
          (1 + t) ^ (-(1 / 2 : ℝ))
      = volume.real probeInnerBox * c_low := by
        rw [volume_real_probeInnerBox]; dsimp [c_low]; ring
    _ = ∫ _ in probeInnerBox, c_low := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ w in probeInnerBox, g w := setIntegral_mono_on
          (integrableOn_const probeInnerBox_measure_ne_top) hg_int.integrableOn
          measurableSet_probeInnerBox hpt
    _ ≤ ∫ w : E3 × E3, g w :=
          setIntegral_le_integral hg_int (ae_of_all _ fun _ ↦ abs_nonneg _)
    _ = _ := hcov.symm

private lemma integral_fderiv_twoBumpData_pos {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    0 < ∫ q : E3 × E3, ‖fderiv ℝ (Function.uncurry (twoBumpData ε δ)) q‖ := by
  let g : E3 × E3 → ℝ := fun q ↦ ‖fderiv ℝ (Function.uncurry (twoBumpData ε δ)) q‖
  have hg_cd : ContDiff ℝ ∞ (Function.uncurry (twoBumpData ε δ)) := contDiff_twoBumpData ε δ
  have htsupp : tsupport (Function.uncurry (twoBumpData ε δ)) ⊆ Metric.closedBall (0 : E3 × E3) 3 :=
    closure_minimal twoBumpData_support_subset Metric.isClosed_closedBall
  have hg_csupp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3 × E3) 3)
      fun q hq ↦ ?_
    rw [Function.mem_support] at hq
    by_contra hnot
    exact hq (by simp [g,
      show fderiv ℝ (Function.uncurry (twoBumpData ε δ)) q = 0 by
        by_contra hne
        exact hnot (htsupp (support_fderiv_subset ℝ (Function.mem_support.mpr hne)))])
  have hg_int : Integrable g volume :=
    (hg_cd.continuous_fderiv (by simp)).norm.integrable_of_hasCompactSupport hg_csupp
  have hpt : ∀ q ∈ probeInnerBox, ε * δ ≤ g q := fun q hq ↦ by
    let lin : E3 × E3 →L[ℝ] ℝ :=
      (ε * δ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ E3 E3))
    have heq : Function.uncurry (twoBumpData ε δ) =ᶠ[𝓝 q]
        fun w : E3 × E3 ↦ ε * δ * (w.1 0 + 1 / 4) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds q (by norm_num : (0 : ℝ) < 1 / 16))
        fun w hw ↦ ?_
      rw [Metric.mem_ball, dist_eq_norm] at hw
      exact twoBumpData_eq_on_probeBox (probeBox_of_dist_probeInnerBox hq hw.le)
    have hfd_eq : HasFDerivAt (fun w : E3 × E3 ↦ ε * δ * (w.1 0 + 1 / 4)) lin q := by
      have hcoord := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ E3 E3)).hasFDerivAt (x := q)
      refine ((hcoord.add_const (1 / 4 : ℝ)).const_smul (ε * δ)).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ ?_)
      simp [smul_eq_mul]
    have hfd : fderiv ℝ (Function.uncurry (twoBumpData ε δ)) q = lin :=
      (hfd_eq.congr_of_eventuallyEq heq).fderiv
    let v : E3 × E3 := (EuclideanSpace.single 0 1, 0)
    have hv_norm : ‖v‖ = 1 := by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), PiLp.norm_single, norm_one]
    have hval : ‖lin v‖ = ε * δ := by
      simp [lin, v, abs_of_pos hε, abs_of_pos hδ]
    calc ε * δ = ‖lin v‖ := hval.symm
      _ ≤ ‖lin‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ = g q := by simp [g, hfd, hv_norm]
  have hpos : 0 < (1 / 8 : ℝ) ^ 6 * (ε * δ) := by positivity
  calc 0 < (1 / 8 : ℝ) ^ 6 * (ε * δ) := hpos
    _ = volume.real probeInnerBox * (ε * δ) := by rw [volume_real_probeInnerBox]
    _ = ∫ _ in probeInnerBox, (ε * δ) := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ q in probeInnerBox, g q := setIntegral_mono_on
          (integrableOn_const probeInnerBox_measure_ne_top) hg_int.integrableOn
          measurableSet_probeInnerBox hpt
    _ ≤ ∫ q : E3 × E3, g q := setIntegral_le_integral hg_int (ae_of_all _ fun _ ↦ norm_nonneg _)

/-- Refutation of the literal $(1 + t)^{-\alpha}$ scattering rate for $c = \infty$, $\beta = 1$,
$w(x) = \langle x \rangle^{-3/2}$ ($\alpha = 3/2$), and arbitrarily small smooth compactly supported
initial data satisfying `IsSmallInitialData 4 η f₀` below
`globalExistenceThreshold (3/2) (3/2) 4 1`. -/
theorem not_T2_literal_alpha_rate {η_req : ℝ} (hη_req : 0 < η_req) :
    let w : E3 → ℝ := fun x ↦ TauCeti.PDE.japaneseBracket x ^ (-(3 / 2 : ℝ))
    ∃ (η η₀ : ℝ) (f₀ : E3 → E3 → ℝ) (f : ℝ → E3 → E3 → ℝ),
      ShortRangePotential (3 / 2) (3 / 2) w ∧
      ContDiff ℝ ∞ (Function.uncurry f₀) ∧
      HasCompactSupport (Function.uncurry f₀) ∧
      (∀ x p : E3, 0 ≤ f₀ x p) ∧
      0 < ∫ q : E3 × E3, ‖fderiv ℝ (Function.uncurry f₀) q‖ ∧
      0 < η ∧
      η ≤ min η_req (globalExistenceThreshold (3 / 2) (3 / 2) 4 1) ∧
      IsSmallInitialData 4 η f₀ ∧
      0 < η₀ ∧ η₀ ≤ 3 / 2 ∧ waveOpDerivConst (3 / 2) * η₀ ≤ 1 / 2 ∧
      IsClassicalVlasovSol ⊤ 1 w f₀ f ∧
      IsDecayingForceField (3 / 2) η₀ (selfForceField 1 w f) ∧
      (∀ g : ℝ → E3 → E3 → ℝ, IsClassicalVlasovSol ⊤ 1 w f₀ g →
        ∀ t : ℝ, 0 ≤ t → ∀ x p : E3, f t x p = g t x p) ∧
      ¬ ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
        ∫ z : E3 × E3,
          |f t (z.1 + t • z.2) z.2 - scatteringProfile ⊤ (selfForceField 1 w f) f₀ z| ≤
          C * (1 + t) ^ (-(3 / 2 : ℝ)) * ∫ q : E3 × E3, ‖fderiv ℝ (Function.uncurry f₀) q‖ := by
  intro w
  have hw : ShortRangePotential (3 / 2) (3 / 2) w :=
    shortRangePotential_japaneseBracket_neg_rpow (by norm_num : (1 : ℝ) < 3 / 2)
      (by norm_num : (3 / 2 : ℝ) < 2)
  obtain ⟨M_bulk, M_probe, hMb1, hMp1, hMb, hMp, hBoth⟩ := exists_smallData_weights
  let c_bulk : ℝ := (15 / 1408 : ℝ) * (1 / 4 : ℝ) ^ 6
  have hc_bulk_pos : 0 < c_bulk := by norm_num [c_bulk]
  have hFB_pos : 0 < forceBootstrapConst (3 / 2) (3 / 2) 4 :=
    forceBootstrapConst_pos (by norm_num) (by norm_num) (by norm_num)
  have hWC_pos : 0 < waveOpDerivConst (3 / 2) := waveOpDerivConst_pos (by norm_num)
  let δ : ℝ := min (1 / 10 : ℝ) (c_bulk / (4 * forceBootstrapConst (3 / 2) (3 / 2) 4 * M_probe))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hprobe_small : forceBootstrapConst (3 / 2) (3 / 2) 4 * (δ * M_probe) ≤ c_bulk / 4 := by
    have hδ_le : δ ≤ c_bulk / (4 * forceBootstrapConst (3 / 2) (3 / 2) 4 * M_probe) :=
      min_le_right _ _
    calc forceBootstrapConst (3 / 2) (3 / 2) 4 * (δ * M_probe)
        ≤ forceBootstrapConst (3 / 2) (3 / 2) 4 *
            (c_bulk / (4 * forceBootstrapConst (3 / 2) (3 / 2) 4 * M_probe) * M_probe) := by
          gcongr
      _ = c_bulk / 4 := by field_simp
  let M_tot : ℝ := M_bulk + δ * M_probe
  have hM_tot_pos : 0 < M_tot := by positivity
  let K_boot : ℝ := forceBootstrapConst (3 / 2) (3 / 2) 4 * M_tot
  have hK_boot_pos : 0 < K_boot := by positivity
  let η_cap : ℝ := min η_req (globalExistenceThreshold (3 / 2) (3 / 2) 4 1)
  have hη_cap_pos : 0 < η_cap := lt_min hη_req (globalExistenceThreshold_pos (by norm_num))
  let ε : ℝ := min (η_cap / M_tot)
    (min (1 / (2 * waveOpDerivConst (3 / 2) * K_boot))
      ((4 * c_bulk / 11) / ((52 / 3 : ℝ) * waveOpDerivConst (3 / 2) * K_boot ^ 2)))
  have hε_pos : 0 < ε :=
    lt_min (div_pos hη_cap_pos hM_tot_pos) (lt_min (by positivity) (by positivity))
  let η : ℝ := ε * M_tot
  have hη_pos : 0 < η := mul_pos hε_pos hM_tot_pos
  have hη_le_cap : η ≤ η_cap := by
    have hε_le : ε ≤ η_cap / M_tot := min_le_left _ _
    exact (mul_le_mul_of_nonneg_right hε_le hM_tot_pos.le).trans_eq
      (div_mul_cancel₀ _ hM_tot_pos.ne')
  have hη_thresh : η ≤ globalExistenceThreshold (3 / 2) (3 / 2) 4 1 :=
    hη_le_cap.trans (min_le_right _ _)
  let f₀ : E3 → E3 → ℝ := twoBumpData ε δ
  have hf₀_small : IsSmallInitialData 4 η f₀ := hBoth hε_pos.le hδ_pos.le
  obtain ⟨η₀_raw, _, _, hη₀_raw_le, hsmall_raw, hsol⟩ :=
    exists_unique_global_classicalVlasovSol (by norm_num : (1 : ℝ) < 3 / 2)
      (by norm_num : (3 : ℝ) < 4) hw.shortRangeKernel hf₀_small hη_thresh
  obtain ⟨f, hf_sol, hE_raw, hf_uniq⟩ := hsol ⊤ le_top
  let η₀ : ℝ := forceBootstrapConst (3 / 2) (3 / 2) 4 * η
  have hη₀_eq : η₀ = K_boot * ε := by dsimp [η₀, K_boot, η]; ring
  have hη₀_pos : 0 < η₀ := mul_pos hFB_pos hη_pos
  have hsmall_η₀ : waveOpDerivConst (3 / 2) * η₀ ≤ 1 / 2 := by
    have hε_le : ε ≤ 1 / (2 * waveOpDerivConst (3 / 2) * K_boot) :=
      (min_le_right _ _).trans (min_le_left _ _)
    calc waveOpDerivConst (3 / 2) * η₀
        = (waveOpDerivConst (3 / 2) * K_boot) * ε := by rw [hη₀_eq]; ring
      _ ≤ (waveOpDerivConst (3 / 2) * K_boot) *
            (1 / (2 * waveOpDerivConst (3 / 2) * K_boot)) := by gcongr
      _ = 1 / 2 := by field_simp
  obtain ⟨_, hη₀_le⟩ := eta_bounds_of_hsmall hsmall_η₀
  have hquad : (52 / 3 : ℝ) * waveOpDerivConst (3 / 2) * η₀ ^ 2 ≤
      (4 * c_bulk / 11) * ε := by
    have hε_le : ε ≤ (4 * c_bulk / 11) /
        ((52 / 3 : ℝ) * waveOpDerivConst (3 / 2) * K_boot ^ 2) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc (52 / 3 : ℝ) * waveOpDerivConst (3 / 2) * η₀ ^ 2
        = ((52 / 3 : ℝ) * waveOpDerivConst (3 / 2) * K_boot ^ 2 * ε) * ε := by
          rw [hη₀_eq]; ring
      _ ≤ ((52 / 3 : ℝ) * waveOpDerivConst (3 / 2) * K_boot ^ 2 *
            ((4 * c_bulk / 11) /
              ((52 / 3 : ℝ) * waveOpDerivConst (3 / 2) * K_boot ^ 2))) * ε := by gcongr
      _ = (4 * c_bulk / 11) * ε := by field_simp
  have hE_up : IsDecayingForceField (3 / 2) η₀ (selfForceField 1 w f) :=
    isDecayingForceField_upgrade hf_sol hE_raw hη₀_raw_le hsmall_raw hf₀_small
  refine ⟨η, η₀, f₀, f, hw, contDiff_twoBumpData ε δ, hasCompactSupport_twoBumpData ε δ,
    hf₀_small.init_nonneg, integral_fderiv_twoBumpData_pos hε_pos hδ_pos, hη_pos, hη_le_cap,
    hf₀_small, hη₀_pos, hη₀_le, hsmall_η₀, hf_sol, hE_up, hf_uniq, ?_⟩
  rintro ⟨C, hC⟩
  let A : ℝ := (1 / 8 : ℝ) ^ 6 * c_bulk * ε ^ 2 * δ
  let G₀ : ℝ := ∫ q : E3 × E3, ‖fderiv ℝ (Function.uncurry f₀) q‖
  have hA_pos : 0 < A := by positivity
  let t : ℝ := max 10 (|C * G₀| / A + 1)
  have ht10 : 10 ≤ t := le_max_left _ _
  have ht0 : 0 ≤ t := by linarith
  have h1t : 0 < 1 + t := by linarith
  have hlow := (scattering_lower_bound_twoBumpData hε_pos hδ_pos hsmall_η₀ hquad hMb hMp
    hprobe_small hf_sol hE_up ht10).2
  have hup := hC t ht0
  have hle : A * (1 + t) ^ (-(1 / 2 : ℝ)) ≤ C * (1 + t) ^ (-(3 / 2 : ℝ)) * G₀ :=
    hlow.trans hup
  have hmul := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg h1t.le (3 / 2 : ℝ))
  have hlhs : A * (1 + t) ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (3 / 2 : ℝ) = A * (1 + t) := by
    rw [mul_assoc, ← Real.rpow_add h1t]
    norm_num
  have hrhs : C * (1 + t) ^ (-(3 / 2 : ℝ)) * G₀ * (1 + t) ^ (3 / 2 : ℝ) = C * G₀ := by
    calc C * (1 + t) ^ (-(3 / 2 : ℝ)) * G₀ * (1 + t) ^ (3 / 2 : ℝ)
        = C * G₀ * ((1 + t) ^ (-(3 / 2 : ℝ)) * (1 + t) ^ (3 / 2 : ℝ)) := by ring
      _ = C * G₀ * (1 + t) ^ (-(3 / 2 : ℝ) + (3 / 2 : ℝ)) := by rw [← Real.rpow_add h1t]
      _ = C * G₀ := by norm_num
  rw [hlhs, hrhs] at hmul
  have ht_ge : |C * G₀| / A + 1 ≤ t := le_max_right _ _
  have hbig : C * G₀ < A * (1 + t) := by
    have hmulA := mul_le_mul_of_nonneg_left ht_ge hA_pos.le
    rw [mul_add, mul_div_cancel₀ _ hA_pos.ne'] at hmulA
    linarith [le_abs_self (C * G₀)]
  linarith

end ScatteringLowerBound

end Papers.arxiv_2509_08072
