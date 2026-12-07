module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Mastrilli, "Asymptotic fluctuations
   of smooth linear statistics of independently perturbed lattices", arXiv:2503.02627,
   https://arxiv.org/abs/2503.02627. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02627.AlphaStableLimits
public import Papers.arxiv_2503_02627.GaussianDimThreeHeavyTail
public import Papers.arxiv_2503_02627.StationaryL2Bound

import Mathlib.Probability.Moments.Variance

/-!
# Stationary $L^2$ Coupling Asymptotics and $\alpha$-Stable Negligibility

Formalizes the asymptotic $L^2$-coupling negligibility lemma, non-degeneracy under radial
characteristic-function asymptotics, and quantitative $O(r^{d - 2 - \alpha})$ and
$O(r^{-1 - \alpha})$ coupling bounds from the stationary-lattice section of
Gabriel Mastrilli, *Asymptotic fluctuations of smooth linear statistics of independently perturbed
lattices*, `arXiv:2503.02627v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_02627.lemma_diff_non_stat_stat`: $L^2$ negligibility
  $\mathbb{E}[(T_r^0 - T_r^1)^2] / \mathrm{Var}[T_r^0] \to 0$ as $r \to \infty$.
- `Papers.arxiv_2503_02627.hasCharFunRadialAsymptotic_nonconst`: non-degeneracy of perturbations
  satisfying `HasCharFunRadialAsymptotic`.
- `sq_diff_nonStatLinearStat_statLinearStat_le_of_hasCharFunRadialAsymptotic_const`:
  quantitative $O(r^{d - 2 - \alpha})$ bound on $\mathbb{E}[(T_r^0 - T_r^1)^2]$ under
  $1 - \varphi(k) \sim c \|k\|^\alpha$.
- `sq_diff_nonStatLinearStat1D_statLinearStat1D_le_of_hasCharFun1DAsymptotic`:
  quantitative $O(r^{-1 - \alpha})$ bound on $\mathbb{E}[(T_r^0 - T_r^1)^2]$ in dimension $1$
  under $1 - \varphi(t) \sim c |t|^\alpha$ ($\alpha \in (1, 2]$).

## Source correspondence

- `main.tex`:
  - Lemma 5.2, Eq. (44): `lemma_diff_non_stat_stat`.
  - Theorem 5.1, Remark 8:
    `sq_diff_nonStatLinearStat_statLinearStat_le_of_hasCharFunRadialAsymptotic_const`,
    `sq_diff_nonStatLinearStat1D_statLinearStat1D_le_of_hasCharFun1DAsymptotic`.
-/

public section

namespace Papers.arxiv_2503_02627

open Asymptotics Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal FourierTransform NNReal Real RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Asymptotic $L^2$-Negligibility Relative to Variance -/

/-- Stationary-to-non-stationary $L^2$-coupling lemma: for $d \ge 1$, non-null Schwartz $f$,
i.i.d. non-degenerate perturbations
$\xi$, and any square-integrable shift $U$ independent of $\xi$ (covering both
$U \sim \mathrm{Unif}([-1/2, 1/2]^d)$ and constant shifts $U \equiv \mu$ from
Remark 8), $\mathbb{E}[(T_r^0 - T_r^1)^2] / \mathrm{Var}[T_r^0] \to 0$ as
$r \to \infty$. -/
theorem lemma_diff_non_stat_stat {d : ℕ} (hd : 1 ≤ d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (hf : ∃ x₀, f x₀ ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    (hξ_nonconst : ¬ ∃ c : EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂P, ξ 0 ω = c)
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hU_meas : AEMeasurable U P)
    (hU_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2) P)
    (hU_indep : IndepFun U (fun ω x ↦ ξ x ω) P) :
    Tendsto (fun r : ℝ ↦
        (∫ ω, (nonStatLinearStat f ξ r ω - statLinearStat f ξ U r ω) ^ 2 ∂P) /
          variance (nonStatLinearStat f ξ r) P)
      atTop (𝓝 0) := by
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun k ↦ ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ 2
  have hw_cont : Continuous w :=
    ((continuous_fourierPaperReal_schwartz f).norm.pow 2).mul (continuous_norm.pow 2)
  have hw_int : Integrable w volume := stat_integrable_norm_sq_fourierPaperReal_mul_norm_sq f
  have hw_pos : ∃ k₁ : EuclideanSpace ℝ (Fin d), ∃ ρ > 0, ∀ k ∈ Metric.ball k₁ ρ, 0 < w k := by
    have hpos_int :
        0 < ∫ k : EuclideanSpace ℝ (Fin d), ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ (2 : ℝ) :=
      integral_norm_sq_fourierPaperReal_mul_rpow_pos hd f hf zero_lt_two
    have hex : ∃ k₁, 0 < w k₁ := by
      by_contra! hle
      have h0 : ∀ k, ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ (2 : ℝ) = 0 := fun k ↦ by
        rw [Real.rpow_two]
        exact le_antisymm (hle k) (by positivity)
      simp_rw [h0, integral_zero] at hpos_int; exact lt_irrefl 0 hpos_int
    rcases hex with ⟨k₁, hk₁⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.mp hw_cont.continuousAt (w k₁ / 2)
      (half_pos hk₁)
    exact ⟨k₁, ρ, hρ, fun k hk ↦ by
      have hd_lt := hball hk; rw [Real.dist_eq] at hd_lt; linarith [(abs_lt.mp hd_lt).1]⟩
  obtain ⟨c₀, hc₀_pos, r₁, _, h_lb⟩ := lower_bound_weighted_charFun_integral
    (fun _ ↦ by dsimp [w]; positivity) hw_int hw_pos (hξ_id 0).aemeasurable_snd hξ_nonconst
  let H : ℝ → ℝ := fun r ↦ ∫ k, w k * (1 - ‖perturbationCharFun (ξ 0) P (r⁻¹ • k)‖ ^ 2)
  have hH_lim : Tendsto H atTop (𝓝 0) :=
    tendsto_weighted_fourier_integral_zero f (hξ_id 0).aemeasurable_snd
  let h : ℝ → ℝ := fun r ↦ if 0 < H r then Real.sqrt (H r) else r⁻¹
  have hh_pos : ∀ r > 0, 0 < h r := fun r hr ↦ by
    dsimp only [h]; split_ifs with hH
    · exact Real.sqrt_pos.mpr hH
    · exact inv_pos.mpr hr
  have hh_lim : Tendsto h atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun r ↦ Real.sqrt (H r)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hH_lim
    refine hsqrt.congr' ?_
    filter_upwards [eventually_gt_atTop (max r₁ 0)] with r hr
    have hr_pos : 0 < r := (le_max_right r₁ 0).trans_lt hr
    have hH_pos : 0 < H r := by
      have h1 := h_lb r ((le_max_left r₁ 0).trans_lt hr)
      have hsq_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
      nlinarith
    dsimp only [h]
    exact (ite_eq_left_iff.mpr fun hn ↦ absurd hH_pos hn).symm
  obtain ⟨C_v, hC_v_pos, r₂, _, hvar_lb⟩ := lemma_var_d3 hd f hf hξ_indep hξ_id hξ_nonconst
    hh_pos hh_lim
  rcases integral_sq_sub_nonStat_stat_le f hξ_indep hξ_id (by norm_num : (0 : ℝ) < 3) with
    ⟨C_rem, hC_rem0, hsq_ub⟩
  let A_U : ℝ := 4 * Real.pi ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂P)
  have hA_U0 : 0 ≤ A_U := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hupper : Tendsto (fun r : ℝ ↦
      (A_U / C_v) * h r + (C_rem / (C_v * Real.sqrt c₀)) * r ^ (-(d : ℝ))) atTop (𝓝 0) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    simpa using (hh_lim.const_mul (A_U / C_v)).add
      ((tendsto_rpow_neg_atTop hd_pos).const_mul (C_rem / (C_v * Real.sqrt c₀)))
  refine squeeze_zero' (Filter.Eventually.of_forall fun r ↦
      div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (variance_nonneg _ _)) ?_ hupper
  filter_upwards [eventually_gt_atTop (max (max r₁ r₂) 1)] with r hr
  have hr1 : 1 ≤ r := ((le_max_right _ _).trans hr.le)
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hr_r1 : r₁ < r := ((le_max_left r₁ r₂).trans (le_max_left _ _)).trans_lt hr
  have hr_r2 : r₂ < r := ((le_max_right r₁ r₂).trans (le_max_left _ _)).trans_lt hr
  have hH_lb : c₀ / r ^ 2 ≤ H r := (div_le_iff₀' (sq_pos_of_pos hr_pos)).mpr (h_lb r hr_r1)
  have hH_pos : 0 < H r := lt_of_lt_of_le (div_pos hc₀_pos (sq_pos_of_pos hr_pos)) hH_lb
  have hh_eq : h r = Real.sqrt (H r) := ite_eq_left_iff.mpr fun hn ↦ absurd hH_pos hn
  have hh_sq : h r ^ 2 = H r := by rw [hh_eq, Real.sq_sqrt hH_pos.le]
  have hh_lb : Real.sqrt c₀ / r ≤ h r := by
    rw [hh_eq, show Real.sqrt c₀ / r = Real.sqrt (c₀ / r ^ 2) by
      rw [Real.sqrt_div hc₀_pos.le, Real.sqrt_sq hr_pos.le]]
    exact Real.sqrt_le_sqrt hH_lb
  have hv_lb : C_v * r ^ ((d : ℝ) - 2) * h r ≤ variance (nonStatLinearStat f ξ r) P :=
    hvar_lb r hr_r2
  have hv_pos : 0 < C_v * r ^ ((d : ℝ) - 2) * h r :=
    mul_pos (mul_pos hC_v_pos (Real.rpow_pos_of_pos hr_pos _)) (hh_pos r hr_pos)
  have hnum_le : ∫ ω, (nonStatLinearStat f ξ r ω - statLinearStat f ξ U r ω) ^ 2 ∂P ≤
      A_U * r ^ ((d : ℝ) - 2) * h r ^ 2 + C_rem * r ^ (-(3 : ℝ)) := by
    have h1 := (hsq_ub hU_meas hU_int hU_indep hr1).2
    simpa only [A_U, H, w, ← hh_sq] using h1
  calc (∫ ω, (nonStatLinearStat f ξ r ω - statLinearStat f ξ U r ω) ^ 2 ∂P) /
        variance (nonStatLinearStat f ξ r) P
      ≤ (A_U * r ^ ((d : ℝ) - 2) * h r ^ 2 + C_rem * r ^ (-(3 : ℝ))) /
          (C_v * r ^ ((d : ℝ) - 2) * h r) :=
        div_le_div₀ (by positivity) hnum_le hv_pos hv_lb
    _ = (A_U / C_v) * h r + C_rem * r ^ (-(3 : ℝ)) / (C_v * r ^ ((d : ℝ) - 2) * h r) := by
        rw [add_div]
        congr 1
        have hrpow_ne : r ^ ((d : ℝ) - 2) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
        have hh_ne : h r ≠ 0 := (hh_pos r hr_pos).ne'
        field_simp [hC_v_pos.ne', hrpow_ne, hh_ne]
    _ ≤ (A_U / C_v) * h r + (C_rem / (C_v * Real.sqrt c₀)) * r ^ (-(d : ℝ)) := by
        gcongr
        have hden_lb : C_v * r ^ ((d : ℝ) - 2) * (Real.sqrt c₀ / r) ≤
            C_v * r ^ ((d : ℝ) - 2) * h r :=
          mul_le_mul_of_nonneg_left hh_lb (by positivity)
        have hden_pos : 0 < C_v * r ^ ((d : ℝ) - 2) * (Real.sqrt c₀ / r) :=
          mul_pos (mul_pos hC_v_pos (Real.rpow_pos_of_pos hr_pos _))
            (div_pos (Real.sqrt_pos.mpr hc₀_pos) hr_pos)
        refine (div_le_div_of_nonneg_left (by positivity) hden_pos hden_lb).trans_eq ?_
        have hpow_eq : r ^ (-(3 : ℝ)) / (r ^ ((d : ℝ) - 2) / r) = r ^ (-(d : ℝ)) := by
          rw [div_div_eq_mul_div, ← Real.rpow_add_one hr_pos.ne', ← Real.rpow_sub hr_pos]
          congr 1; ring
        have hsc0 : Real.sqrt c₀ ≠ 0 := (Real.sqrt_pos.mpr hc₀_pos).ne'
        calc C_rem * r ^ (-(3 : ℝ)) / (C_v * r ^ ((d : ℝ) - 2) * (Real.sqrt c₀ / r))
            = (C_rem / (C_v * Real.sqrt c₀)) * (r ^ (-(3 : ℝ)) / (r ^ ((d : ℝ) - 2) / r)) := by
              field_simp [hC_v_pos.ne', hsc0, hr_pos.ne', (Real.rpow_pos_of_pos hr_pos _).ne']
          _ = (C_rem / (C_v * Real.sqrt c₀)) * r ^ (-(d : ℝ)) := by rw [hpow_eq]

/-! ### 2. Quantitative $\alpha$-Stable $L^2$-Difference Bounds and Non-Degeneracy -/

/-- Any random vector in $\mathbb{R}^d$ ($d \ge 1$) whose characteristic function satisfies
`HasCharFunRadialAsymptotic` with slowly varying $L$ is not almost surely constant. -/
theorem hasCharFunRadialAsymptotic_nonconst {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)}
    {α : ℝ} {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun X P) α L) :
    ¬ ∃ c : EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂P, X ω = c := by
  rintro ⟨c, hc⟩
  have hφ_eq : ∀ k : EuclideanSpace ℝ (Fin d),
      perturbationCharFun X P k = Complex.exp (2 * Real.pi * Complex.I * ⟪k, c⟫) := fun k ↦ by
    rw [perturbationCharFun_def]
    calc ∫ ω, Complex.exp (2 * Real.pi * Complex.I * ⟪k, X ω⟫) ∂P
        = ∫ _ω, Complex.exp (2 * Real.pi * Complex.I * ⟪k, c⟫) ∂P :=
          integral_congr_ae (hc.mono fun ω hω ↦ by dsimp only; rw [hω])
      _ = Complex.exp (2 * Real.pi * Complex.I * ⟪k, c⟫) := by simp
  have hnorm_one : ∀ k, ‖perturbationCharFun X P k‖ = 1 := fun k ↦ by
    rw [hφ_eq k, show 2 * Real.pi * Complex.I * (⟪k, c⟫ : ℂ) =
      ((2 * Real.pi * ⟪k, c⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hre_eq : ∀ k, (1 - perturbationCharFun X P k).re =
      ‖1 - perturbationCharFun X P k‖ ^ 2 / 2 := fun k ↦ by
    have hnsq : ‖1 - perturbationCharFun X P k‖ ^ 2 =
        1 - 2 * (perturbationCharFun X P k).re + ‖perturbationCharFun X P k‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]; ring
    rw [hnsq, hnorm_one k]; simp; ring
  have hφ_lim : Tendsto (fun k : EuclideanSpace ℝ (Fin d) ↦ 1 - perturbationCharFun X P k)
      (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous (fun k : EuclideanSpace ℝ (Fin d) ↦
        1 - Complex.exp (2 * Real.pi * Complex.I * ⟪k, c⟫)) :=
      continuous_const.sub (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))))
    have h0 : Tendsto (fun k : EuclideanSpace ℝ (Fin d) ↦
        1 - Complex.exp (2 * Real.pi * Complex.I * ⟪k, c⟫)) (𝓝[≠] 0)
        (𝓝 (1 - Complex.exp (2 * Real.pi * Complex.I * ⟪(0 : EuclideanSpace ℝ (Fin d)), c⟫))) :=
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self] using
      h0.congr fun k ↦ by rw [hφ_eq k]
  have hratio_re : Tendsto (fun k : EuclideanSpace ℝ (Fin d) ↦
      ((1 - perturbationCharFun X P k) / ((L ‖k‖ * ‖k‖ ^ α : ℝ) : ℂ)).re) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [Function.comp_def, Complex.one_re] using
      (Complex.continuous_re.tendsto 1).comp (hasCharFunRadialAsymptotic_iff.mp hφ)
  have hratio_norm : Tendsto (fun k : EuclideanSpace ℝ (Fin d) ↦
      ‖(1 - perturbationCharFun X P k) / ((L ‖k‖ * ‖k‖ ^ α : ℝ) : ℂ)‖) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [Function.comp_def, norm_one] using
      (continuous_norm.tendsto (1 : ℂ)).comp (hasCharFunRadialAsymptotic_iff.mp hφ)
  have hprod_zero : Tendsto (fun k : EuclideanSpace ℝ (Fin d) ↦
      (‖1 - perturbationCharFun X P k‖ / 2) *
        ‖(1 - perturbationCharFun X P k) / ((L ‖k‖ * ‖k‖ ^ α : ℝ) : ℂ)‖) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun k : EuclideanSpace ℝ (Fin d) ↦ ‖1 - perturbationCharFun X P k‖ / 2)
        (𝓝[≠] 0) (𝓝 0) := by simpa using (hφ_lim.norm).div_const 2
    simpa using h1.mul hratio_norm
  have hnorm_nhds : Tendsto (fun k : EuclideanSpace ℝ (Fin d) ↦ ‖k‖) (𝓝[≠] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin d))),
      eventually_mem_nhdsWithin.mono fun _ hk ↦ norm_pos_iff.mpr hk⟩
  have hcongr : (fun k : EuclideanSpace ℝ (Fin d) ↦
      ((1 - perturbationCharFun X P k) / ((L ‖k‖ * ‖k‖ ^ α : ℝ) : ℂ)).re) =ᶠ[𝓝[≠] 0]
      fun k ↦ (‖1 - perturbationCharFun X P k‖ / 2) *
        ‖(1 - perturbationCharFun X P k) / ((L ‖k‖ * ‖k‖ ^ α : ℝ) : ℂ)‖ := by
    filter_upwards [hnorm_nhds.eventually hL.eventually_pos, eventually_mem_nhdsWithin]
      with k hLk hk
    have hs_pos : 0 < L ‖k‖ * ‖k‖ ^ α :=
      mul_pos hLk (Real.rpow_pos_of_pos (norm_pos_iff.mpr hk) α)
    rw [Complex.div_ofReal_re, norm_div, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
      hre_eq k]
    ring
  have hneBot : (𝓝[≠] (0 : EuclideanSpace ℝ (Fin d))).NeBot := by
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    have he₀ : e₀ ≠ 0 := by
      intro h0; have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h0
      simp [e₀] at this
    have ht0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have ht : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • e₀) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa only [zero_smul] using ht0.smul_const e₀,
        Filter.Eventually.of_forall fun n ↦ smul_ne_zero (by positivity) he₀⟩
    exact ht.neBot
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique (hratio_re.congr' hcongr) hprod_zero
  norm_num at h10

/-- Quantitative $O(r^{d - 2 - \alpha})$ bound on $\mathbb{E}[(T_r^0 - T_r^1)^2]$ under constant-
coefficient radial characteristic-function asymptotics $1 - \varphi(k) \sim c \|k\|^\alpha$. -/
theorem sq_diff_nonStatLinearStat_statLinearStat_le_of_hasCharFunRadialAsymptotic_const {d : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) α (fun _ ↦ c))
    {U : Ω → EuclideanSpace ℝ (Fin d)} (hU_meas : AEMeasurable U P)
    (hU_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2) P)
    (hU_indep : IndepFun U (fun ω x ↦ ξ x ω) P) :
    ∃ C ≥ 0, ∀ {r : ℝ}, 1 ≤ r →
      ∫ ω, (nonStatLinearStat f ξ r ω - statLinearStat f ξ U r ω) ^ 2 ∂P ≤
        C * r ^ ((d : ℝ) - 2 - α) := by
  let φ := perturbationCharFun (ξ 0) P
  have hratio_norm : Tendsto (fun t : EuclideanSpace ℝ (Fin d) ↦
      ‖(1 - φ t) / ((c * ‖t‖ ^ α : ℝ) : ℂ)‖) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [Function.comp_def, norm_one] using
      (continuous_norm.tendsto (1 : ℂ)).comp (hasCharFunRadialAsymptotic_iff.mp hφ)
  have hev_lt : ∀ᶠ t : EuclideanSpace ℝ (Fin d) in 𝓝[≠] 0,
      ‖(1 - φ t) / ((c * ‖t‖ ^ α : ℝ) : ℂ)‖ < 2 :=
    hratio_norm.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_lt
  rcases hev_lt with ⟨δ, hδ_pos, hδ⟩
  let K : ℝ := max (4 * c) (δ ^ (-α))
  have hK0 : 0 ≤ K := le_trans (by positivity) (le_max_left _ _)
  have hφ_le : ∀ t : EuclideanSpace ℝ (Fin d), 1 - ‖φ t‖ ^ 2 ≤ K * ‖t‖ ^ α := fun t ↦ by
    by_cases ht0 : t = 0
    · subst ht0; simp [φ, perturbationCharFun_zero, Real.zero_rpow hα.ne']
    · have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
      by_cases htδ : ‖t‖ < δ
      · have h2 := hδ (by simpa [dist_zero_right] using htδ) ht0
        have hcs_pos : 0 < c * ‖t‖ ^ α := mul_pos hc (Real.rpow_pos_of_pos ht_pos α)
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hcs_pos.le,
          div_lt_iff₀ hcs_pos] at h2
        have h1sub : 1 - ‖φ t‖ ^ 2 ≤ 2 * ‖1 - φ t‖ := by
          have hnorm1 : ‖φ t‖ ≤ 1 := norm_perturbationCharFun_le (ξ 0) P t
          have hrev : 1 - ‖φ t‖ ≤ ‖1 - φ t‖ := by
            simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) (φ t)
          have hfac : 1 - ‖φ t‖ ^ 2 = (1 + ‖φ t‖) * (1 - ‖φ t‖) := by ring
          rw [hfac]
          exact (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans
            (mul_le_mul_of_nonneg_left hrev zero_le_two)
        calc 1 - ‖φ t‖ ^ 2 ≤ 2 * ‖1 - φ t‖ := h1sub
          _ ≤ 2 * (2 * (c * ‖t‖ ^ α)) := by linarith
          _ = (4 * c) * ‖t‖ ^ α := by ring
          _ ≤ K * ‖t‖ ^ α :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht_pos.le α)
      · push Not at htδ
        have hle1 : 1 - ‖φ t‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖φ t‖]
        have hrpow : 1 ≤ δ ^ (-α) * ‖t‖ ^ α := by
          rw [Real.rpow_neg hδ_pos.le, ← div_eq_inv_mul,
            one_le_div (Real.rpow_pos_of_pos hδ_pos α)]
          exact Real.rpow_le_rpow hδ_pos.le htδ hα.le
        exact hle1.trans (hrpow.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg ht_pos.le α)))
  let N : ℕ := ⌈2 + α⌉₊
  have hN : 2 + α ≤ (N : ℝ) := Nat.le_ceil _
  rcases exists_pow_mul_norm_fourierPaperReal_schwartz_le f 0 with ⟨M₀, hM₀_nn, hM₀⟩
  rcases exists_pow_mul_norm_fourierPaperReal_schwartz_le f N with ⟨M_N, hM_N_nn, hM_N⟩
  have hint_dom : Integrable (fun k : EuclideanSpace ℝ (Fin d) ↦
      ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ (2 + α)) volume := by
    refine ((integrable_fourierPaperReal_schwartz f).norm.mul_const (M₀ + M_N)).mono'
      (((continuous_fourierPaperReal_schwartz f).norm.pow 2).mul
        (continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun k ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg k) _))]
        rcases le_total ‖k‖ 1 with hk | hk
        · have hk1 : ‖k‖ ^ (2 + α) ≤ 1 := Real.rpow_le_one (norm_nonneg k) hk (by linarith)
          calc ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ (2 + α)
              ≤ ‖fourierPaperReal f k‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hk1 (sq_nonneg _)
            _ = ‖fourierPaperReal f k‖ * ‖fourierPaperReal f k‖ := by ring
            _ ≤ ‖fourierPaperReal f k‖ * M₀ :=
                mul_le_mul_of_nonneg_left (by simpa using hM₀ k) (norm_nonneg _)
            _ ≤ ‖fourierPaperReal f k‖ * (M₀ + M_N) :=
                mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        · have hkN : ‖k‖ ^ (2 + α) ≤ ‖k‖ ^ N := by
            rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hk hN
          calc ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ (2 + α)
              ≤ ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ N :=
                mul_le_mul_of_nonneg_left hkN (sq_nonneg _)
            _ = ‖fourierPaperReal f k‖ * (‖k‖ ^ N * ‖fourierPaperReal f k‖) := by ring
            _ ≤ ‖fourierPaperReal f k‖ * M_N := mul_le_mul_of_nonneg_left (hM_N k) (norm_nonneg _)
            _ ≤ ‖fourierPaperReal f k‖ * (M₀ + M_N) :=
                mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
  let β : ℝ := max (2 + α - (d : ℝ)) 1
  have hβ : 0 < β := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rcases integral_sq_sub_nonStat_stat_le f hξ_indep hξ_id hβ with ⟨C_rem, hC_rem0, hsq_ub⟩
  let I_f : ℝ := ∫ k : EuclideanSpace ℝ (Fin d), ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ (2 + α)
  have hI_f0 : 0 ≤ I_f := integral_nonneg fun k ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg k) _)
  let C : ℝ := 4 * Real.pi ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂P) * K * I_f + C_rem
  have hC0 : 0 ≤ C := add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (integral_nonneg fun _ ↦ sq_nonneg _)) hK0) hI_f0) hC_rem0
  refine ⟨C, hC0, fun {r} hr1 ↦ ?_⟩
  have hr : 0 < r := zero_lt_one.trans_le hr1
  have hH_le : (∫ k, ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ 2 * (1 - ‖φ (r⁻¹ • k)‖ ^ 2)) ≤
      K * r ^ (-α) * I_f := by
    have hint_lhs := integrable_fourier_sq_mul_norm_sq_mul_one_sub_charFun_stat f
      (hξ_id 0).aemeasurable_snd r
    have hpt : ∀ k : EuclideanSpace ℝ (Fin d),
        ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ 2 * (1 - ‖φ (r⁻¹ • k)‖ ^ 2) ≤
        (K * r ^ (-α)) * (‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ (2 + α)) := fun k ↦ by
      have h1 := hφ_le (r⁻¹ • k)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        Real.mul_rpow (inv_nonneg.mpr hr.le) (norm_nonneg k),
        Real.inv_rpow hr.le, ← Real.rpow_neg hr.le] at h1
      have hpow_k : ‖k‖ ^ 2 * ‖k‖ ^ α = ‖k‖ ^ (2 + α) := by
        by_cases hk0 : k = 0
        · subst hk0
          simp [Real.zero_rpow hα.ne', Real.zero_rpow (by linarith : (2 : ℝ) + α ≠ 0)]
        · rw [← Real.rpow_natCast ‖k‖ 2, ← Real.rpow_add (norm_pos_iff.mpr hk0)]; norm_cast
      calc ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ 2 * (1 - ‖φ (r⁻¹ • k)‖ ^ 2)
          ≤ ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ 2 * (K * (r ^ (-α) * ‖k‖ ^ α)) := by gcongr
        _ = (K * r ^ (-α)) * (‖fourierPaperReal f k‖ ^ 2 * (‖k‖ ^ 2 * ‖k‖ ^ α)) := by ring
        _ = (K * r ^ (-α)) * (‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ (2 + α)) := by rw [hpow_k]
    simpa [I_f, integral_const_mul] using
      integral_mono hint_lhs (hint_dom.const_mul (K * r ^ (-α))) hpt
  have hrem_exp : r ^ (-β) ≤ r ^ ((d : ℝ) - 2 - α) :=
    Real.rpow_le_rpow_of_exponent_le hr1
      (by dsimp [β]; linarith [le_max_left (2 + α - (d : ℝ)) 1])
  have hrpow_mul : r ^ ((d : ℝ) - 2) * r ^ (-α) = r ^ ((d : ℝ) - 2 - α) := by
    rw [← Real.rpow_add hr, ← sub_eq_add_neg ((d : ℝ) - 2) α]
  have hU_nn : 0 ≤ ∫ ω, ‖U ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  calc ∫ ω, (nonStatLinearStat f ξ r ω - statLinearStat f ξ U r ω) ^ 2 ∂P
      ≤ 4 * Real.pi ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂P) * r ^ ((d : ℝ) - 2) *
          (∫ k, ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ 2 * (1 - ‖φ (r⁻¹ • k)‖ ^ 2)) +
        C_rem * r ^ (-β) := (hsq_ub hU_meas hU_int hU_indep hr1).2
    _ ≤ 4 * Real.pi ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂P) * r ^ ((d : ℝ) - 2) * (K * r ^ (-α) * I_f) +
        C_rem * r ^ ((d : ℝ) - 2 - α) := by gcongr
    _ = 4 * Real.pi ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂P) * K * I_f * (r ^ ((d : ℝ) - 2) * r ^ (-α)) +
        C_rem * r ^ ((d : ℝ) - 2 - α) := by ring
    _ = C * r ^ ((d : ℝ) - 2 - α) := by rw [hrpow_mul]; dsimp only [C]; ring

/-- One-dimensional quantitative $O(r^{-1 - \alpha})$ bound on $\mathbb{E}[(T_r^0 - T_r^1)^2]$
under $1 - \varphi(t) \sim c |t|^\alpha$ ($\alpha \in (1, 2]$, $c > 0$) for any square-integrable
shift $U$ independent of $\xi$. -/
theorem sq_diff_nonStatLinearStat1D_statLinearStat1D_le_of_hasCharFun1DAsymptotic
    (f : 𝓢(ℝ, ℝ)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℤ → Ω → ℝ} (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x : ℤ, IdentDistrib (ξ x) (ξ 0) P P)
    {α c : ℝ} (hα : α ∈ Ioc 1 2) (hc : 0 < c)
    (hφ : HasCharFun1DAsymptotic (perturbationCharFun1D (ξ 0) P) α c)
    {U : Ω → ℝ} (hU_meas : AEMeasurable U P)
    (hU_int : Integrable (fun ω ↦ U ω ^ 2) P)
    (hU_indep : IndepFun U (fun ω x ↦ ξ x ω) P) :
    ∃ C ≥ 0, ∀ {r : ℝ}, 1 ≤ r →
      ∫ ω, (nonStatLinearStat1D f ξ r ω - statLinearStat1D f ξ U r ω) ^ 2 ∂P ≤
        C * r ^ (-1 - α) := by
  let f₁ : 𝓢(EuclideanSpace ℝ (Fin 1), ℝ) := schwartzOneEquiv.symm f
  let ξ₁ : (Fin 1 → ℤ) → Ω → EuclideanSpace ℝ (Fin 1) :=
    fun x ω ↦ euclideanOneEquiv.symm (ξ (x 0) ω)
  let U₁ : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦ euclideanOneEquiv.symm (U ω)
  have hξ₁_indep : iIndepFun ξ₁ P :=
    (hξ_indep.precomp (g := fun x : Fin 1 → ℤ ↦ x 0) (fun x y (h : x 0 = y 0) ↦ funext fun i ↦ by
      have hi : i = 0 := Subsingleton.elim i 0; rw [hi, h])).comp
      (fun _ t ↦ euclideanOneEquiv.symm t) fun _ ↦ euclideanOneEquiv.symm.continuous.measurable
  have hξ₁_id : ∀ x, IdentDistrib (ξ₁ x) (ξ₁ 0) P P := fun x ↦
    (hξ_id (x 0)).comp euclideanOneEquiv.symm.continuous.measurable
  have hφ₁ : HasCharFunRadialAsymptotic (perturbationCharFun (ξ₁ 0) P) α (fun _ ↦ c) := by
    have hcoord : (fun ω ↦ ξ₁ 0 ω 0) = ξ 0 := funext fun ω ↦ by
      dsimp only [ξ₁]; rw [euclideanOneEquiv_symm_apply]; rfl
    exact hasCharFun1DAsymptotic_coord_iff_radial.mp (by rwa [hcoord])
  have hU₁_meas : AEMeasurable U₁ P :=
    euclideanOneEquiv.symm.continuous.measurable.comp_aemeasurable hU_meas
  have hU₁_int : Integrable (fun ω ↦ ‖U₁ ω‖ ^ 2) P :=
    hU_int.congr (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [U₁]; rw [euclideanOneEquiv.symm.norm_map, Real.norm_eq_abs, sq_abs])
  have hU₁_indep : IndepFun U₁ (fun ω x ↦ ξ₁ x ω) P := by
    let ψ : (ℤ → ℝ) → ((Fin 1 → ℤ) → EuclideanSpace ℝ (Fin 1)) :=
      fun η x ↦ euclideanOneEquiv.symm (η (x 0))
    have hψ_m : Measurable ψ := Measurable.of_eval fun x ↦
      euclideanOneEquiv.symm.continuous.measurable.comp (measurable_pi_apply (x 0))
    exact hU_indep.comp euclideanOneEquiv.symm.continuous.measurable hψ_m
  rcases sq_diff_nonStatLinearStat_statLinearStat_le_of_hasCharFunRadialAsymptotic_const f₁
    hξ₁_indep hξ₁_id (zero_lt_one.trans hα.1) hc hφ₁ hU₁_meas hU₁_int hU₁_indep with ⟨C, hC0, hC⟩
  refine ⟨C, hC0, fun {r} hr1 ↦ ?_⟩
  have hstat0 : ∀ ω, nonStatLinearStat f₁ ξ₁ r ω = nonStatLinearStat1D f ξ r ω := fun ω ↦ by
    have h := nonStatLinearStat_dim_one_eq f₁ ξ₁ r ω
    simpa [f₁, ξ₁, euclideanOneEquiv_symm_apply] using h
  have hstat1 : ∀ ω, statLinearStat f₁ ξ₁ U₁ r ω = statLinearStat1D f ξ U r ω := fun ω ↦ by
    have h := statLinearStat_dim_one_eq f₁ ξ₁ U₁ r ω
    simpa [f₁, ξ₁, U₁, euclideanOneEquiv_symm_apply] using h
  have h1 := hC hr1
  simp_rw [hstat0, hstat1] at h1
  simpa only [Nat.cast_one, show (1 : ℝ) - 2 - α = -1 - α by ring] using h1

end Papers.arxiv_2503_02627
