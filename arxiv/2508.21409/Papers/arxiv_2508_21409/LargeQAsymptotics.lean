module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. J. E. M. Janssen, "Analysis of
   quantities determining the critical inverse temperature in the annealed Potts model with
   Pareto vertex weights", arXiv:2508.21409 (v3), https://arxiv.org/abs/2508.21409. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21409.ParetoRoots
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Large-$q$ Asymptotics and Convergence Rates for Pareto Vertex Weights

Formalization of Section 6 (`\ref{e29}`, `\ref{e79}`–`\ref{e109}`) and Appendix B
(`\ref{e85+1}`, `\ref{b1}`–`\ref{b25}`) of A. J. E. M. Janssen, *Analysis of quantities
determining the critical inverse temperature in the annealed Potts model with Pareto vertex
weights* (`arXiv:2508.21409v3`), together with the upper bound
$t_c < 2\frac{\tau - 2}{\tau - 1}\ln(q - 1)$ (`\ref{e22}`, `\ref{e60}`–`\ref{e65}`).

## Main declarations

* `paretoTc_lt_two_log`, `paretoTc_lt_two_mul_log`: upper bounds on $t_c$
  (`\ref{e20}`, `\ref{e22}`).
* `paretoD_mul_bounds`: two-sided master-integral bounds (`\ref{b10}`–`\ref{b12}`).
* `paretoR`, `paretoR_bounds`, `paretoLog_eq_r`, `paretoK_at_mul_log`, `paretoXc_eq`,
  `paretoGammac_eq_elem`: elementary formulas in terms of $x_c = t_c / \ln(q - 1)$
  (`\ref{b5}`–`\ref{b9}`, `\ref{e91+1}`–`\ref{e91+6}`).
* `paretoTc_div_log_lt`, `tendsto_paretoTc_div_log`, `paretoTc_div_log_isBigO`: limit
  $t_c / \ln(q - 1) \to 2(\tau - 2)/(\tau - 1)$ (`\ref{e29}`) with rate
  $O(p^{-(\tau - 3)/(\tau - 1)})$ (`\ref{e85+1}`, `\ref{b1}`).
* `paretoTc_gt_conjectured_lower_eventually`, `paretoTc_six_gt_log_eventually`: asymptotic
  verification of the conjectured lower bound (`\ref{e83}`).
* `paretoF0_bounds`, `paretoGammac_bounds`, `paretoGammac_div_paretoTc_tendsto`: bounds and
  large-$q$ asymptotics for $\mathcal{F}_0$ and $\gamma_c$ (`\ref{e88}`–`\ref{e91+8}`).
* `paretoTcPrime_gt_log_eventually`, `paretoTcPrime_four_lt_log`: threshold dichotomy for
  $t_c'$ vs $\ln(q - 1)$ (`\ref{e95}`–`\ref{e104}`).
* `tendsto_paretoTcDoublePrime_div_log`, `tendsto_paretoTcPrime_div_log`: limits
  $t_c'' / \ln(q - 1) \to 1$ and $t_c' / \ln(q - 1) \to 1$ (`\ref{e29}`).
-/

@[expose] public section

open scoped ENNReal NNReal Topology Asymptotics
open MeasureTheory ProbabilityTheory Real Set Filter

namespace Papers.arxiv_2508_21409

/-! ### Helper Calculus, Power Identities, and Integrals -/

private lemma exp_mul_log {p a : ℝ} (hp : 0 < p) : Real.exp (a * Real.log p) = p ^ a := by
  rw [mul_comm, Real.exp_mul, Real.exp_log hp]

private lemma rpow_eq_mul_rpow_sub_one {p a : ℝ} (hp : 0 < p) : p ^ a = p * p ^ (a - 1) := by
  rw [show p ^ a = p ^ (1 + (a - 1)) by congr 1; ring, Real.rpow_add hp, Real.rpow_one]

private lemma rpow_mul_self_eq {w a : ℝ} (hw : 0 < w) : w ^ a * w = w ^ (a + 1) := by
  have h1 : w ^ a * w ^ (1 : ℝ) = w ^ (a + 1) := by rw [← Real.rpow_add hw]
  simpa using h1

private lemma tendsto_sub_one : Tendsto (fun q : ℝ ↦ q - 1) atTop atTop :=
  tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))

private lemma setIntegral_Ioi_lt_of_lt_ne {f g : ℝ → ℝ} {c : ℝ}
    (hf : IntegrableOn f (Ioi (1 : ℝ))) (hg : IntegrableOn g (Ioi (1 : ℝ)))
    (hle : ∀ w ∈ Ioi (1 : ℝ), f w ≤ g w) (hlt : ∀ w ∈ Ioi (1 : ℝ), w ≠ c → f w < g w) :
    ∫ w in Ioi (1 : ℝ), f w < ∫ w in Ioi (1 : ℝ), g w := by
  rw [← sub_pos, ← integral_sub hg hf, setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (1 : ℝ) \ {c} ⊆ Function.support (fun w ↦ g w - f w) := fun w hw ↦
      (sub_pos.mpr (hlt w hw.1 hw.2)).ne'
    have hvol : (0 : ℝ≥0∞) < volume (Ioi (1 : ℝ) \ {c}) := by
      rw [measure_sdiff_null (measure_singleton c)]; simp
    exact lt_of_lt_of_le hvol (measure_mono (subset_inter hsub sdiff_subset))
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with w hw; exact sub_nonneg.mpr (hle w hw)
  · exact hg.sub hf

private lemma strictMonoOn_neg_exp_div_sq :
    StrictMonoOn (fun z : ℝ ↦ -(Real.exp z / (Real.exp z + 1) ^ 2)) (Ici (0 : ℝ)) := by
  have hcont : Continuous (fun z : ℝ ↦ -(Real.exp z / (Real.exp z + 1) ^ 2)) :=
    Continuous.neg (Real.continuous_exp.div ((Real.continuous_exp.add continuous_const).pow 2)
      fun z ↦ pow_ne_zero 2 (by linarith [Real.exp_pos z]))
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn fun z hz ↦ ?_
  rw [interior_Ici] at hz
  have hden : Real.exp z + 1 ≠ 0 := by linarith [Real.exp_pos z]
  have hd : HasDerivAt (fun x : ℝ ↦ -(Real.exp x / (Real.exp x + 1) ^ 2))
      (Real.exp z * (Real.exp z - 1) / (Real.exp z + 1) ^ 3) z := by
    convert ((Real.hasDerivAt_exp z).div (((Real.hasDerivAt_exp z).add_const 1).pow 2)
      (pow_ne_zero 2 hden)).neg using 1
    dsimp; field_simp; ring
  rw [hd.deriv]
  have h1 : 1 < Real.exp z := Real.one_lt_exp_iff.mpr (mem_Ioi.mp hz)
  have hexp : 0 < Real.exp z := Real.exp_pos z
  positivity

private lemma hasDerivAt_neg_inv_exp_sub {c w : ℝ} (hc : 0 < c) :
    HasDerivAt (fun x : ℝ ↦ -(c⁻¹ * Real.exp (-c * (x - 1)))) (Real.exp (-c * (w - 1))) w := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -c * (x - 1)) (-c) w := by
    simpa using ((hasDerivAt_id w).sub_const 1).const_mul (-c)
  convert h1.exp.const_mul (-c⁻¹) using 1
  · ext x; ring
  · have hrew : -c⁻¹ * (Real.exp (-c * (w - 1)) * -c) = c⁻¹ * (c * Real.exp (-c * (w - 1))) := by
      ring
    rw [hrew, inv_mul_cancel_left₀ hc.ne']

private lemma tendsto_neg_inv_exp_sub {c : ℝ} (hc : 0 < c) :
    Tendsto (fun w : ℝ ↦ -(c⁻¹ * Real.exp (-c * (w - 1)))) atTop (𝓝 0) := by
  have hlin : Tendsto (fun w : ℝ ↦ -c * (w - 1)) atTop atBot := by
    simpa [Function.comp_def, neg_mul] using
      tendsto_neg_atTop_atBot.comp (tendsto_sub_one.const_mul_atTop hc)
  simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (-c⁻¹)

private lemma integrableOn_and_integral_exp_neg_sub {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun w : ℝ ↦ Real.exp (-c * (w - 1))) (Ioi (1 : ℝ)) ∧
      ∫ w in Ioi (1 : ℝ), Real.exp (-c * (w - 1)) = 1 / c := by
  let g : ℝ → ℝ := fun w ↦ -(c⁻¹ * Real.exp (-c * (w - 1)))
  have hcont : Continuous (fun w : ℝ ↦ Real.exp (-c * (w - 1))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hint : IntegrableOn (fun w : ℝ ↦ Real.exp (-c * (w - 1))) (Ioi (1 : ℝ)) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto c⁻¹ 1
      (fun b ↦ (hcont.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self) tendsto_id ?_
    have heq : (fun b : ℝ ↦ ∫ w in (1 : ℝ)..b, ‖Real.exp (-c * (w - 1))‖) =
        fun b ↦ g b - g 1 := by
      ext b; simp_rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun w _ ↦ hasDerivAt_neg_inv_exp_sub hc) (hcont.intervalIntegrable 1 b)
    change Tendsto (fun b : ℝ ↦ ∫ w in (1 : ℝ)..b, ‖Real.exp (-c * (w - 1))‖) atTop (𝓝 c⁻¹)
    rw [heq]; have hg1 : g 1 = -c⁻¹ := by simp [g]
    rw [hg1]
    simpa [g] using (tendsto_neg_inv_exp_sub hc).add (tendsto_const_nhds (x := c⁻¹))
  refine ⟨hint, ?_⟩
  have hibp := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 1)
    (fun w _ ↦ hasDerivAt_neg_inv_exp_sub hc) hint (tendsto_neg_inv_exp_sub hc)
  change ∫ w in Ioi (1 : ℝ), Real.exp (-c * (w - 1)) = 0 - g 1 at hibp
  have hg1 : g 1 = -c⁻¹ := by simp [g]
  rw [hibp, hg1, one_div]; ring

/-! ### Sharpened Upper Bound $t_c < 2\frac{\tau - 2}{\tau - 1}\ln(q - 1)$ (`\ref{e22}`) -/

private lemma paretoK_two_log_eq {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    annealedK (paretoWeightMeasure τ) q (2 * Real.log (q - 1)) =
      (Real.log (q - 1) / (τ - 1)) *
        (1 - (τ - 1) / q + (τ - 2) * (τ - 3) * (q - 1) * paretoD τ q (2 * Real.log (q - 1))) := by
  have hq1 : 0 < q - 1 := by linarith
  rw [paretoK_eq hτ hq (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))]
  have hexp : Real.exp (2 * Real.log (q - 1)) = (q - 1) ^ 2 := by
    rw [exp_mul_log hq1, Real.rpow_two]
  have hq0 : q ≠ 0 := by linarith
  have hτ1 : τ - 1 ≠ 0 := by linarith
  have hlog : Real.log ((Real.exp (2 * Real.log (q - 1)) + q - 1) / q) = Real.log (q - 1) := by
    rw [hexp]; congr 1; field_simp; ring
  rw [hlog]; field_simp; ring

/-- Simple upper bound $t_c < 2\ln(q - 1)$ for $\tau \ge 4$, $q > 2$ (`\ref{e20}`, `\ref{e48}`). -/
private theorem paretoTc_lt_two_log {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    paretoTc τ q < 2 * Real.log (q - 1) := by
  let p : ℝ := q - 1
  have hp : 1 < p := by dsimp [p]; linarith
  have hp0 : 0 < p := by linarith
  have hlogp : 0 < Real.log p := Real.log_pos hp
  have ht : 0 < 2 * Real.log p := by positivity
  let f : ℝ → ℝ := fun w ↦ 1 / (Real.exp ((2 * w - 1) * Real.log p) + 1)
  let l : ℝ → ℝ := fun w ↦ 1 / q - (2 * p * Real.log p / q ^ 2) * (w - 1)
  have hfl_mono : StrictMonoOn (fun w ↦ f w - l w) (Ici (1 : ℝ)) := by
    have hcont : Continuous (fun w ↦ f w - l w) :=
      (continuous_const.div ((Real.continuous_exp.comp
        (((continuous_const.mul continuous_id).sub continuous_const).mul continuous_const)).add
        continuous_const)
        fun w ↦ by dsimp [f]; linarith [Real.exp_pos ((2 * w - 1) * Real.log p)]).sub
        (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const)))
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) hcont.continuousOn fun w hw ↦ ?_
    rw [interior_Ici] at hw; have hw1 : 1 < w := mem_Ioi.mp hw
    have hden : Real.exp ((2 * w - 1) * Real.log p) + 1 ≠ 0 := by
      linarith [Real.exp_pos ((2 * w - 1) * Real.log p)]
    have hdf : HasDerivAt f (-(Real.exp ((2 * w - 1) * Real.log p) /
        (Real.exp ((2 * w - 1) * Real.log p) + 1) ^ 2) * (2 * Real.log p)) w := by
      have hlin : HasDerivAt (fun x : ℝ ↦ (2 * x - 1) * Real.log p) (2 * Real.log p) w := by
        simpa using (((hasDerivAt_id w).const_mul 2).sub_const 1).mul_const (Real.log p)
      convert (hlin.exp.add_const 1).inv hden using 1
      · ext x; simp [f, one_div]
      · field_simp
    have hdl : HasDerivAt l (-(2 * p * Real.log p / q ^ 2)) w := by
      convert (((hasDerivAt_id w).sub_const 1).const_mul (2 * p * Real.log p / q ^ 2)).const_sub
        (1 / q) using 1
      · ext x; simp [l]
      · ring
    have hsub : HasDerivAt (fun x ↦ f x - l x)
        (-(Real.exp ((2 * w - 1) * Real.log p) /
          (Real.exp ((2 * w - 1) * Real.log p) + 1) ^ 2) * (2 * Real.log p) -
          -(2 * p * Real.log p / q ^ 2)) w := hdf.sub hdl
    rw [hsub.deriv]
    have hzw : Real.log p < (2 * w - 1) * Real.log p := by nlinarith
    have hphi := strictMonoOn_neg_exp_div_sq hlogp.le (mul_pos (by linarith) hlogp).le hzw
    have hphi0 : -(Real.exp (Real.log p) / (Real.exp (Real.log p) + 1) ^ 2) * (2 * Real.log p) =
        -(2 * p * Real.log p / q ^ 2) := by
      rw [Real.exp_log hp0, show p + 1 = q by dsimp [p]; ring]; ring
    nlinarith
  have hfl1 : f 1 - l 1 = 0 := by
    dsimp [f, l]; rw [show (2 * (1 : ℝ) - 1) * Real.log p = Real.log p by ring,
      Real.exp_log hp0, show p + 1 = q by dsimp [p]; ring]; ring
  have hfw_eq : ∀ w : ℝ, w ^ (-τ + 1) / (Real.exp (2 * Real.log p * w) + q - 1) =
      p⁻¹ * (w ^ (-τ + 1) * f w) := by
    intro w; dsimp [f]
    have hexp : Real.exp (2 * Real.log p * w) + q - 1 =
        p * (Real.exp ((2 * w - 1) * Real.log p) + 1) := by
      rw [show 2 * Real.log p * w = Real.log p + (2 * w - 1) * Real.log p by ring,
        Real.exp_add, Real.exp_log hp0, show q = p + 1 by dsimp [p]; ring]; ring
    rw [hexp, one_div, div_eq_mul_inv, mul_inv_rev]; ring
  have h1 : IntegrableOn
      (fun w : ℝ ↦ (p⁻¹ * (1 / q + 2 * p * Real.log p / q ^ 2)) * w ^ (-τ + 1))
      (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (a := -τ + 1) (by linarith) zero_lt_one).const_mul _
  have h2 : IntegrableOn
      (fun w : ℝ ↦ (p⁻¹ * (2 * p * Real.log p / q ^ 2)) * w ^ (-τ + 2))
      (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (a := -τ + 2) (by linarith) zero_lt_one).const_mul _
  have hcongr : EqOn (fun w : ℝ ↦ p⁻¹ * (w ^ (-τ + 1) * l w))
      (fun w ↦ (p⁻¹ * (1 / q + 2 * p * Real.log p / q ^ 2)) * w ^ (-τ + 1) -
        (p⁻¹ * (2 * p * Real.log p / q ^ 2)) * w ^ (-τ + 2)) (Ioi (1 : ℝ)) := by
    intro w hw; have hw0 : 0 < w := by linarith [mem_Ioi.mp hw]
    have hpow : w ^ (-τ + 1) * w = w ^ (-τ + 2) := by rw [rpow_mul_self_eq hw0]; congr 1; ring
    dsimp [l]; linear_combination -(p⁻¹ * (2 * p * Real.log p / q ^ 2)) * hpow
  have hlow_int : IntegrableOn (fun w : ℝ ↦ p⁻¹ * (w ^ (-τ + 1) * l w)) (Ioi (1 : ℝ)) :=
    (h1.sub h2).congr_fun hcongr.symm measurableSet_Ioi
  have hD_low : p⁻¹ * (1 / (q * (τ - 2)) - 2 * p * Real.log p / (q ^ 2 * (τ - 2) * (τ - 3))) <
      paretoD τ q (2 * Real.log p) := by
    have hval_low : ∫ w in Ioi (1 : ℝ), p⁻¹ * (w ^ (-τ + 1) * l w) =
        p⁻¹ * (1 / (q * (τ - 2)) - 2 * p * Real.log p / (q ^ 2 * (τ - 2) * (τ - 3))) := by
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub h1 h2,
        integral_const_mul, integral_const_mul,
        integral_Ioi_rpow_of_lt (a := -τ + 1) (by linarith) zero_lt_one,
        integral_Ioi_rpow_of_lt (a := -τ + 2) (by linarith) zero_lt_one, one_rpow, one_rpow]
      have hτ2 : τ - 2 ≠ 0 := by linarith
      have hτ3 : τ - 3 ≠ 0 := by linarith
      have hq_ne : q ≠ 0 := by linarith
      have hd1 : -τ + 1 + 1 ≠ 0 := by linarith
      have hd2 : -τ + 2 + 1 ≠ 0 := by linarith
      field_simp; ring
    rw [← hval_low, paretoD_def]
    refine setIntegral_Ioi_lt_of_lt_ne (c := 1) hlow_int
      (integrableOn_paretoD (by linarith) hq ht.le) ?_ ?_
    · intro w hw; have hw1 : 1 < w := mem_Ioi.mp hw
      have hfl := hfl_mono le_rfl hw1.le hw1
      rw [hfw_eq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by linarith) _))
        (inv_nonneg.mpr hp0.le)
    · intro w hw _; have hw1 : 1 < w := mem_Ioi.mp hw
      have hfl := hfl_mono le_rfl hw1.le hw1
      rw [hfw_eq]
      exact mul_lt_mul_of_pos_left
        (mul_lt_mul_of_pos_left (by linarith) (Real.rpow_pos_of_pos (by linarith) _))
        (inv_pos.mpr hp0)
  have hpoly : 0 < p ^ 2 - 1 - 2 * p * Real.log p := by
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ 2 - 1 - 2 * x * Real.log x) (Ici (1 : ℝ)) :=
      (ContinuousOn.sub (by fun_prop) (ContinuousOn.mul (by fun_prop)
        (ContinuousOn.log continuousOn_id fun x hx ↦ by linarith [mem_Ici.mp hx])))
    have hmono : StrictMonoOn (fun x : ℝ ↦ x ^ 2 - 1 - 2 * x * Real.log x) (Ici (1 : ℝ)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 1) hcont fun x hx ↦ ?_
      rw [interior_Ici] at hx; have hx1 : 1 < x := mem_Ioi.mp hx; have hx0 : 0 < x := by linarith
      have hd : HasDerivAt (fun u : ℝ ↦ u ^ 2 - 1 - 2 * u * Real.log u)
          (2 * x - 2 * Real.log x - 2) x := by
        convert ((hasDerivAt_pow 2 x).sub_const 1).sub
          (((hasDerivAt_id x).const_mul 2).mul (Real.hasDerivAt_log hx0.ne')) using 1
        · ext u; simp
        · simp [hx0.ne']; ring
      rw [hd.deriv]; linarith [Real.log_lt_sub_one_of_pos hx0 hx1.ne']
    simpa using hmono le_rfl hp.le hp
  have hK_pos : 0 < annealedK (paretoWeightMeasure τ) q (2 * Real.log (q - 1)) := by
    rw [paretoK_two_log_eq hτ hq]
    have hτ1 : 0 < τ - 1 := by linarith
    have hτ2 : 0 < τ - 2 := by linarith
    have hτ3 : 0 < τ - 3 := by linarith
    have hq0 : 0 < q := by linarith
    have hmul : (τ - 2) * (τ - 3) * p *
        (p⁻¹ * (1 / (q * (τ - 2)) - 2 * p * Real.log p / (q ^ 2 * (τ - 2) * (τ - 3)))) <
        (τ - 2) * (τ - 3) * p * paretoD τ q (2 * Real.log p) := by gcongr
    have hid : 1 - (τ - 1) / q + (τ - 2) * (τ - 3) * p *
        (p⁻¹ * (1 / (q * (τ - 2)) - 2 * p * Real.log p / (q ^ 2 * (τ - 2) * (τ - 3)))) =
        (p ^ 2 - 1 - 2 * p * Real.log p) / q ^ 2 := by
      have hp_ne : p ≠ 0 := hp0.ne'
      have hq_ne : q ≠ 0 := hq0.ne'
      have hτ2_ne : τ - 2 ≠ 0 := hτ2.ne'
      have hτ3_ne : τ - 3 ≠ 0 := hτ3.ne'
      have hqp : q = p + 1 := by dsimp [p]; ring
      rw [hqp]; field_simp; ring
    have hbr_pos : 0 < 1 - (τ - 1) / q +
        (τ - 2) * (τ - 3) * (q - 1) * paretoD τ q (2 * Real.log (q - 1)) := by
      have hnum_pos : 0 < (p ^ 2 - 1 - 2 * p * Real.log p) / q ^ 2 :=
        div_pos hpoly (sq_pos_of_pos hq0)
      change 0 < 1 - (τ - 1) / q + (τ - 2) * (τ - 3) * p * paretoD τ q (2 * Real.log p)
      linarith
    exact mul_pos (div_pos hlogp hτ1) hbr_pos
  exact (paretoK_pos_iff hτ hq ht).mp hK_pos

/-- Sharpened upper bound $t_c < 2\frac{\tau - 2}{\tau - 1}\ln(q - 1)$ for all $\tau \ge 4$,
$q > 2$ (`\ref{e22}`, `\ref{e60}`–`\ref{e65}`). -/
theorem paretoTc_lt_two_mul_log {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    paretoTc τ q < 2 * ((τ - 2) / (τ - 1)) * Real.log (q - 1) := by
  let T : ℝ := 2 * Real.log (q - 1)
  have hq1 : 0 < q - 1 := by linarith
  have htc_lt_T : paretoTc τ q < T := paretoTc_lt_two_log hτ hq
  obtain ⟨htc_pos, htc_zero, htc'_lt_tc, _⟩ := paretoTc_spec hτ hq
  have hT_pos : 0 < T := lt_trans htc_pos htc_lt_T
  have hK'_T_pos : 0 < deriv (annealedK (paretoWeightMeasure τ) q) T :=
    (deriv_paretoK_pos_iff hτ hq hT_pos).mpr (lt_trans htc'_lt_tc htc_lt_T)
  have hK_eq_K' : annealedK (paretoWeightMeasure τ) q T =
      (T / (τ - 1)) * deriv (annealedK (paretoWeightMeasure τ) q) T := by
    rw [paretoK_two_log_eq hτ hq, (hasDerivAt_paretoK hτ hq hT_pos).deriv]
    have hexp : Real.exp T = (q - 1) ^ 2 := by
      dsimp [T]; rw [exp_mul_log hq1, Real.rpow_two]
    rw [hexp]
    have hq0 : q ≠ 0 := by linarith
    have hq1_ne : q - 1 ≠ 0 := hq1.ne'
    have hτ1 : τ - 1 ≠ 0 := by linarith
    have hden : (q - 1) ^ 2 + q - 1 ≠ 0 := by
      rw [show (q - 1) ^ 2 + q - 1 = q * (q - 1) by ring]; exact mul_ne_zero hq0 hq1_ne
    dsimp [T]; field_simp; ring
  have hK'_mono : StrictMonoOn (deriv (annealedK (paretoWeightMeasure τ) q))
      (Icc (paretoTc τ q) T) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (paretoTc τ q) T)
      (fun s hs ↦ (hasDerivAt_deriv_paretoK hτ hq
        (lt_of_lt_of_le htc_pos hs.1)).continuousAt.continuousWithinAt) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    exact (deriv_deriv_paretoK_pos_iff hτ hq (lt_trans htc_pos hs.1)).mpr
      (lt_trans (paretoTcDoublePrime_lt_paretoTcPrime hτ hq) (lt_trans htc'_lt_tc hs.1))
  have hK_diff : ∀ s ∈ Icc (paretoTc τ q) T,
      HasDerivAt (annealedK (paretoWeightMeasure τ) q)
        (deriv (annealedK (paretoWeightMeasure τ) q) s) s := fun s hs ↦ by
    have hd := hasDerivAt_paretoK hτ hq (lt_of_lt_of_le htc_pos hs.1); rwa [hd.deriv]
  obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope (annealedK (paretoWeightMeasure τ) q)
    (deriv (annealedK (paretoWeightMeasure τ) q)) htc_lt_T
    (fun s hs ↦ (hK_diff s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hK_diff s (Ioo_subset_Icc_self hs))
  have hξ_lt : deriv (annealedK (paretoWeightMeasure τ) q) ξ <
      deriv (annealedK (paretoWeightMeasure τ) q) T :=
    hK'_mono ⟨hξ_mem.1.le, hξ_mem.2.le⟩ ⟨htc_lt_T.le, le_rfl⟩ hξ_mem.2
  rw [htc_zero, sub_zero, eq_div_iff (sub_ne_zero.mpr htc_lt_T.ne')] at hξ_slope
  have hstep : T / (τ - 1) < T - paretoTc τ q := by nlinarith [sub_pos.mpr htc_lt_T]
  have hτ1 : τ - 1 ≠ 0 := by linarith
  have halg : T - T / (τ - 1) = 2 * ((τ - 2) / (τ - 1)) * Real.log (q - 1) := by
    dsimp [T]; field_simp; ring
  linarith

/-! ### Master-Integral Bounds (`\ref{b10}`–`\ref{b12}`) -/

private lemma paretoD_integrand_mul_p {τ p x w : ℝ} (hp : 1 < p) :
    p * (w ^ (-τ + 1) / (Real.exp (x * Real.log p * w) + (p + 1) - 1)) =
      w ^ (-τ + 1) / (p ^ (x * w - 1) + 1) := by
  have hp0 : 0 < p := by linarith
  have hexp : Real.exp (x * Real.log p * w) + (p + 1) - 1 = p * (p ^ (x * w - 1) + 1) := by
    rw [show x * Real.log p * w = (x * w) * Real.log p by ring, exp_mul_log hp0,
      rpow_eq_mul_rpow_sub_one hp0]; ring
  rw [hexp]; have hp_ne : p ≠ 0 := hp0.ne'
  have hden_ne : p ^ (x * w - 1) + 1 ≠ 0 := by linarith [Real.rpow_pos_of_pos hp0 (x * w - 1)]
  field_simp

/-- Two-sided master-integral bounds (`\ref{b10}`–`\ref{b12}`) for $x \ge 0$, $p > 1$, $\tau \ge 4$,
and $t = x \ln p$:
$$\frac{1}{p^{x-1}+1} \frac{1}{\tau - 1 + x \ln p} < p D(\tau, p+1, x \ln p) <
\frac{1}{p^{x-1}} \frac{1}{\tau - 2 + x \ln p}.$$ -/
theorem paretoD_mul_bounds {τ p x : ℝ} (hτ : 4 ≤ τ) (hp : 1 < p) (hx : 0 ≤ x) :
    (1 / (p ^ (x - 1) + 1)) * (1 / (τ - 1 + x * Real.log p)) <
      p * paretoD τ (p + 1) (x * Real.log p) ∧
    p * paretoD τ (p + 1) (x * Real.log p) <
      (1 / p ^ (x - 1)) * (1 / (τ - 2 + x * Real.log p)) := by
  have hp0 : 0 < p := by linarith
  have hlogp : 0 < Real.log p := Real.log_pos hp
  have ht : 0 ≤ x * Real.log p := mul_nonneg hx hlogp.le
  have hD_int0 : IntegrableOn
      (fun w ↦ p * (w ^ (-τ + 1) / (Real.exp (x * Real.log p * w) + (p + 1) - 1)))
      (Ioi (1 : ℝ)) :=
    (integrableOn_paretoD (by linarith : 2 < τ) (by linarith : 2 < p + 1) ht).const_mul p
  have hD_int : IntegrableOn (fun w ↦ w ^ (-τ + 1) / (p ^ (x * w - 1) + 1)) (Ioi (1 : ℝ)) :=
    hD_int0.congr_fun (fun w _ ↦ paretoD_integrand_mul_p hp) measurableSet_Ioi
  have hpD_eq : p * paretoD τ (p + 1) (x * Real.log p) =
      ∫ w in Ioi (1 : ℝ), w ^ (-τ + 1) / (p ^ (x * w - 1) + 1) := by
    rw [paretoD_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ paretoD_integrand_mul_p hp
  have hexp_ident : ∀ w : ℝ,
      p ^ (x * w - 1) = p ^ (x - 1) * Real.exp (x * Real.log p * (w - 1)) := by
    intro w; rw [show x * w - 1 = (x - 1) + x * (w - 1) by ring, Real.rpow_add hp0]
    congr 1; rw [Real.rpow_def_of_pos hp0]; congr 1; ring
  constructor
  · have hc : 0 < τ - 1 + x * Real.log p := by linarith
    let low : ℝ → ℝ := fun w ↦
      (1 / (p ^ (x - 1) + 1)) * Real.exp (-(τ - 1 + x * Real.log p) * (w - 1))
    obtain ⟨hexp_int, hexp_val⟩ := integrableOn_and_integral_exp_neg_sub hc
    have hpt : ∀ w ∈ Ioi (1 : ℝ), low w < w ^ (-τ + 1) / (p ^ (x * w - 1) + 1) := by
      intro w hw; have hw1 : 1 < w := mem_Ioi.mp hw; have hw0 : 0 < w := by linarith
      have hlogw := Real.log_lt_sub_one_of_pos hw0 hw1.ne'
      have h1 : Real.exp (-(τ - 1) * (w - 1)) < w ^ (-τ + 1) := by
        rw [Real.rpow_def_of_pos hw0, Real.exp_lt_exp]; nlinarith
      have hpx : 0 < p ^ (x - 1) := Real.rpow_pos_of_pos hp0 _
      have hexp_ge : 1 ≤ Real.exp (x * Real.log p * (w - 1)) :=
        Real.one_le_exp (mul_nonneg ht (by linarith))
      have h2 : p ^ (x * w - 1) + 1 ≤ (p ^ (x - 1) + 1) * Real.exp (x * Real.log p * (w - 1)) := by
        rw [hexp_ident w]; nlinarith
      have hden1 : 0 < p ^ (x * w - 1) + 1 := by linarith [Real.rpow_pos_of_pos hp0 (x * w - 1)]
      have hden2 : 0 < (p ^ (x - 1) + 1) * Real.exp (x * Real.log p * (w - 1)) := by positivity
      have hlow_eq : low w * ((p ^ (x - 1) + 1) * Real.exp (x * Real.log p * (w - 1))) =
          Real.exp (-(τ - 1) * (w - 1)) := by
        dsimp [low]; have hpx1 : p ^ (x - 1) + 1 ≠ 0 := by linarith
        have hexp_ne : Real.exp (x * Real.log p * (w - 1)) ≠ 0 := Real.exp_ne_zero _
        rw [show -(τ - 1 + x * Real.log p) * (w - 1) =
          -(τ - 1) * (w - 1) + -(x * Real.log p * (w - 1)) by ring, Real.exp_add, Real.exp_neg]
        field_simp
      rw [lt_div_iff₀ hden1]; nlinarith [show 0 < low w by dsimp [low]; positivity]
    rw [hpD_eq, ← hexp_val, ← integral_const_mul]
    exact setIntegral_Ioi_lt_of_lt_ne (c := 1) (hexp_int.const_mul _) hD_int
      (fun w hw ↦ (hpt w hw).le) (fun w hw _ ↦ hpt w hw)
  · let hi : ℝ → ℝ := fun w ↦ (1 / p ^ (x - 1)) * w ^ (-(τ - 1 + x * Real.log p))
    have hhi_int : IntegrableOn hi (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (a := -(τ - 1 + x * Real.log p)) (by linarith)
        zero_lt_one).const_mul _
    have hhi_val : ∫ w in Ioi (1 : ℝ), hi w =
        (1 / p ^ (x - 1)) * (1 / (τ - 2 + x * Real.log p)) := by
      rw [integral_const_mul,
        integral_Ioi_rpow_of_lt (a := -(τ - 1 + x * Real.log p)) (by linarith) zero_lt_one,
        one_rpow]
      have hd1 : -(τ - 1 + x * Real.log p) + 1 ≠ 0 := by linarith
      have hd2 : τ - 2 + x * Real.log p ≠ 0 := by linarith
      field_simp; ring
    have hpt : ∀ w ∈ Ioi (1 : ℝ), w ^ (-τ + 1) / (p ^ (x * w - 1) + 1) < hi w := by
      intro w hw; have hw0 : 0 < w := by linarith [mem_Ioi.mp hw]
      have hlogw := Real.log_le_sub_one_of_pos hw0
      have hden1 : 0 < p ^ (x * w - 1) + 1 := by linarith [Real.rpow_pos_of_pos hp0 (x * w - 1)]
      have hpx : 0 < p ^ (x - 1) := Real.rpow_pos_of_pos hp0 (x - 1)
      have hexp_ge : w ^ (x * Real.log p) ≤ Real.exp (x * Real.log p * (w - 1)) := by
        rw [Real.rpow_def_of_pos hw0, Real.exp_le_exp]; nlinarith
      have hden_lt : p ^ (x - 1) * w ^ (x * Real.log p) < p ^ (x * w - 1) + 1 := by
        rw [hexp_ident w]; nlinarith
      have hpow_eq : w ^ (-τ + 1) = w ^ (-(τ - 1 + x * Real.log p)) * w ^ (x * Real.log p) := by
        rw [← Real.rpow_add hw0]; congr 1; ring
      have hhi_eq : hi w * (p ^ (x - 1) * w ^ (x * Real.log p)) = w ^ (-τ + 1) := by
        dsimp [hi]; rw [hpow_eq]; have hpx_ne : p ^ (x - 1) ≠ 0 := hpx.ne'; field_simp
      have hhi_pos : 0 < hi w := by
        dsimp [hi]; have := Real.rpow_pos_of_pos hw0 (-(τ - 1 + x * Real.log p)); positivity
      rw [div_lt_iff₀ hden1]; nlinarith
    rw [hpD_eq, ← hhi_val]
    exact setIntegral_Ioi_lt_of_lt_ne (c := 1) hD_int hhi_int
      (fun w hw ↦ (hpt w hw).le) (fun w hw _ ↦ hpt w hw)

/-! ### Elementary Algebraic Representations in Terms of $x_c = t_c / \ln(q - 1)$
(`\ref{b5}`–`\ref{b8}`, `\ref{e91+1}`–`\ref{e91+6}`) -/

/-- Logarithmic remainder $r(x) = \ln\frac{1 + p^{-(x-1)}}{1 + p^{-1}}$ (`\ref{e91+2}`,
`\ref{b6}`). -/
noncomputable def paretoR (p x : ℝ) : ℝ :=
  Real.log ((1 + p ^ (-(x - 1))) / (1 + p⁻¹))

/-- Bounds $0 < r(x) < 1 / p^{x - 1}$ for $p > 1$ and $1 < x < 2$ (`\ref{b9}`). -/
theorem paretoR_bounds {p x : ℝ} (hp : 1 < p) (hx1 : 1 < x) (hx2 : x < 2) :
    0 < paretoR p x ∧ paretoR p x < 1 / p ^ (x - 1) := by
  have hp0 : 0 < p := by linarith
  have hpx1 : 0 < p ^ (x - 1) := Real.rpow_pos_of_pos hp0 (x - 1)
  have hpx_neg : p ^ (-(x - 1)) = (p ^ (x - 1))⁻¹ := Real.rpow_neg hp0.le (x - 1)
  have hpx_lt_p : p ^ (x - 1) < p := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt hp (by linarith : x - 1 < 1)
  have hnum_gt : 1 + p⁻¹ < 1 + p ^ (-(x - 1)) := by
    rw [hpx_neg]
    have hle := inv_anti₀ hpx1 hpx_lt_p.le
    have hne : (p ^ (x - 1))⁻¹ ≠ p⁻¹ := inv_inj.ne.mpr hpx_lt_p.ne
    linarith [lt_of_le_of_ne hle hne.symm]
  have hden_gt : 1 < 1 + p⁻¹ := by linarith [inv_pos.mpr hp0]
  constructor
  · dsimp [paretoR]; exact Real.log_pos ((one_lt_div (by linarith)).mpr hnum_gt)
  · dsimp [paretoR]
    have hpos : 0 < 1 + p ^ (-(x - 1)) := by linarith [Real.rpow_pos_of_pos hp0 (-(x - 1))]
    have hlog_lt := Real.log_lt_log (div_pos hpos (by linarith)) (div_lt_self hpos hden_gt)
    have hlog_le : Real.log (1 + p ^ (-(x - 1))) ≤ p ^ (-(x - 1)) := by
      linarith [Real.log_le_sub_one_of_pos hpos]
    rw [hpx_neg] at hlog_lt hlog_le ⊢
    rw [one_div]
    exact lt_of_lt_of_le hlog_lt hlog_le

/-- Decomposition $\ln\frac{e^{x \ln p} + p}{p + 1} = (x - 1)\ln p + r(x)$ (`\ref{e91+1}`,
`\ref{b5}`). -/
theorem paretoLog_eq_r {p x : ℝ} (hp : 1 < p) :
    Real.log ((Real.exp (x * Real.log p) + (p + 1) - 1) / (p + 1)) =
      (x - 1) * Real.log p + paretoR p x := by
  have hp0 : 0 < p := by linarith
  have hp_ne : p ≠ 0 := hp0.ne'
  have hnum : Real.exp (x * Real.log p) + (p + 1) - 1 =
      p ^ (x - 1) * (p * (1 + p ^ (-(x - 1)))) := by
    rw [exp_mul_log hp0, rpow_eq_mul_rpow_sub_one hp0, Real.rpow_neg hp0.le (x - 1)]
    have hpx_ne : p ^ (x - 1) ≠ 0 := (Real.rpow_pos_of_pos hp0 _).ne'
    field_simp; ring
  have hden : p + 1 = p * (1 + p⁻¹) := by field_simp
  rw [hnum, hden]
  have hfrac : p ^ (x - 1) * (p * (1 + p ^ (-(x - 1)))) / (p * (1 + p⁻¹)) =
      p ^ (x - 1) * ((1 + p ^ (-(x - 1))) / (1 + p⁻¹)) := by field_simp
  rw [hfrac, Real.log_mul (Real.rpow_pos_of_pos hp0 _).ne'
    (div_ne_zero (by linarith [Real.rpow_pos_of_pos hp0 (-(x - 1))])
      (by linarith [inv_pos.mpr hp0])), Real.log_rpow hp0]
  rfl

/-- Master representation of $\mathcal{K}(x \ln p)$ (`\ref{b15}`). -/
theorem paretoK_at_mul_log {τ p x : ℝ} (hτ : 4 ≤ τ) (hp : 1 < p) (hx : 0 ≤ x) :
    annealedK (paretoWeightMeasure τ) (p + 1) (x * Real.log p) =
      (1 / 2) * Real.log p *
        (x - 2 * ((τ - 2) / (τ - 1)) +
          2 * ((τ - 2) / (τ - 1)) * (paretoR p x / Real.log p) +
          ((τ - 2) * (τ - 3) / (τ - 1)) * x * (p * paretoD τ (p + 1) (x * Real.log p)) -
          x / (p + 1)) := by
  have hlogp : 0 < Real.log p := Real.log_pos hp
  rw [paretoK_eq hτ (by linarith) (mul_nonneg hx hlogp.le), paretoLog_eq_r hp]
  have hlog_ne : Real.log p ≠ 0 := hlogp.ne'
  have hτ1 : τ - 1 ≠ 0 := by linarith
  have hp1 : p + 1 ≠ 0 := by linarith
  field_simp; ring

/-- Fixed-point equation satisfied by $x_c = t_c / \ln p$ (`\ref{b8}`). -/
theorem paretoXc_eq {τ p : ℝ} (hτ : 4 ≤ τ) (hp : 1 < p) :
    let x_c : ℝ := paretoTc τ (p + 1) / Real.log p
    x_c = 2 * ((τ - 2) / (τ - 1)) *
      ((1 - paretoR p x_c / Real.log p) /
        (1 - 1 / (p + 1) +
          ((τ - 2) * (τ - 3) / (τ - 1)) * (p * paretoD τ (p + 1) (paretoTc τ (p + 1))))) := by
  intro x_c
  have hp0 : 0 < p := by linarith
  have hlogp : 0 < Real.log p := Real.log_pos hp
  have hq : 2 < p + 1 := by linarith
  obtain ⟨htc_pos, htc_zero, _, _⟩ := paretoTc_spec hτ hq
  have hx_pos : 0 < x_c := div_pos htc_pos hlogp
  have hK0 := paretoK_at_mul_log hτ hp hx_pos.le
  rw [div_mul_cancel₀ _ hlogp.ne', htc_zero] at hK0
  have hD := paretoD_pos (by linarith : 2 < τ) hq htc_pos.le
  have hτ1 : 0 < τ - 1 := by linarith
  have hτ2 : 0 < τ - 2 := by linarith
  have hτ3 : 0 < τ - 3 := by linarith
  have hden_pos : 0 < 1 - 1 / (p + 1) +
      ((τ - 2) * (τ - 3) / (τ - 1)) * (p * paretoD τ (p + 1) (paretoTc τ (p + 1))) := by
    have : 1 / (p + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have : 0 ≤ ((τ - 2) * (τ - 3) / (τ - 1)) * (p * paretoD τ (p + 1) (paretoTc τ (p + 1))) := by
      positivity
    linarith
  have hbr : x_c - 2 * ((τ - 2) / (τ - 1)) +
      2 * ((τ - 2) / (τ - 1)) * (paretoR p x_c / Real.log p) +
      ((τ - 2) * (τ - 3) / (τ - 1)) * x_c * (p * paretoD τ (p + 1) (paretoTc τ (p + 1))) -
      x_c / (p + 1) = 0 :=
    (mul_eq_zero.mp hK0.symm).resolve_left (by positivity)
  rw [mul_div_assoc', eq_div_iff hden_pos.ne']
  have hτ1' : τ - 1 ≠ 0 := hτ1.ne'
  have hp1 : p + 1 ≠ 0 := by linarith
  field_simp at hbr ⊢; linarith

/-- Elementary representation of $\gamma_c$ in terms of $x_c = t_c / \ln(q - 1)$
(`\ref{e91+4}`–`\ref{e91+6}`). -/
theorem paretoGammac_eq_elem {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    let p : ℝ := q - 1
    let x_c : ℝ := paretoTc τ q / Real.log p
    paretoGammac τ q =
      (1 / 2) * ((τ - 3) / (τ - 2)) *
        (x_c / (x_c - ((p + 1) / p) * (1 - paretoR p x_c / Real.log p))) *
        paretoTc τ q := by
  intro p x_c
  have hp : 1 < p := by dsimp [p]; linarith
  have hp0 : 0 < p := by linarith
  have hlogp : 0 < Real.log p := Real.log_pos hp
  have hp1 : p + 1 = q := by dsimp [p]; ring
  obtain ⟨htc_pos, _, _, _⟩ := paretoTc_spec hτ hq
  have hx_pos : 0 < x_c := div_pos htc_pos hlogp
  have hxc := paretoXc_eq hτ hp; dsimp only at hxc; rw [hp1] at hxc
  change x_c = 2 * ((τ - 2) / (τ - 1)) *
    ((1 - paretoR p x_c / Real.log p) /
      (1 - 1 / q + ((τ - 2) * (τ - 3) / (τ - 1)) * (p * paretoD τ q (paretoTc τ q)))) at hxc
  have hD := paretoD_pos (by linarith : 2 < τ) hq htc_pos.le
  have hτ1 : 0 < τ - 1 := by linarith
  have hτ2 : 0 < τ - 2 := by linarith
  have hτ3 : 0 < τ - 3 := by linarith
  have hden_pos : 0 < 1 - 1 / q +
      ((τ - 2) * (τ - 3) / (τ - 1)) * (p * paretoD τ q (paretoTc τ q)) := by
    have : 1 / q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have : 0 ≤ ((τ - 2) * (τ - 3) / (τ - 1)) * (p * paretoD τ q (paretoTc τ q)) := by positivity
    linarith
  have hD_elem : (τ - 2) * p * paretoD τ q (paretoTc τ q) =
      -((τ - 1) / (τ - 3)) * (p / (p + 1)) +
        2 * ((τ - 2) / (τ - 3)) * (1 / x_c) * (1 - paretoR p x_c / Real.log p) := by
    rw [mul_div_assoc', eq_div_iff hden_pos.ne'] at hxc
    have hτ1' : τ - 1 ≠ 0 := hτ1.ne'
    have hτ3' : τ - 3 ≠ 0 := hτ3.ne'
    have hq0 : q ≠ 0 := by linarith
    have hp_ne : p ≠ 0 := hp0.ne'
    have hx_ne : x_c ≠ 0 := hx_pos.ne'
    rw [hp1]; field_simp at hxc ⊢; linarith
  have hF0_elem : annealedF0 (paretoWeightMeasure τ) q (paretoTc τ q) =
      2 * ((τ - 2) / (τ - 3)) *
        (1 - ((p + 1) / p) * (1 / x_c) * (1 - paretoR p x_c / Real.log p)) := by
    rw [paretoF0_eq (by linarith : 2 < τ) hq htc_pos.le]
    have hq_eq : q * (τ - 2) * paretoD τ q (paretoTc τ q) =
        ((p + 1) / p) * ((τ - 2) * p * paretoD τ q (paretoTc τ q)) := by
      have hp_ne : p ≠ 0 := hp0.ne'; rw [hp1]; field_simp
    rw [hq_eq, hD_elem]
    have hτ1' : τ - 1 ≠ 0 := hτ1.ne'
    have hτ3' : τ - 3 ≠ 0 := hτ3.ne'
    have hp_ne : p ≠ 0 := hp0.ne'
    have hp1_ne : p + 1 ≠ 0 := by linarith
    have hx_ne : x_c ≠ 0 := hx_pos.ne'
    field_simp; ring
  have hF0_pos := paretoF0_pos (by linarith : 2 < τ) hq htc_pos
  have hsub_ne : x_c - ((p + 1) / p) * (1 - paretoR p x_c / Real.log p) ≠ 0 := by
    intro h0; rw [hF0_elem] at hF0_pos
    have hzero : 1 - ((p + 1) / p) * (1 / x_c) * (1 - paretoR p x_c / Real.log p) = 0 := by
      have hx_ne : x_c ≠ 0 := hx_pos.ne'; field_simp at h0 ⊢; linarith
    rw [hzero, mul_zero] at hF0_pos; exact lt_irrefl 0 hF0_pos
  rw [paretoGammac_def, hF0_elem]
  have hτ2' : τ - 2 ≠ 0 := hτ2.ne'
  have hτ3' : τ - 3 ≠ 0 := hτ3.ne'
  have hx_ne : x_c ≠ 0 := hx_pos.ne'
  field_simp

/-! ### Rapid Convergence of $x_c = t_c / \ln(q - 1)$ to $2(\tau - 2)/(\tau - 1)$
(`\ref{e29}`, `\ref{e85+1}`, `\ref{b1}`, `\ref{b14}`–`\ref{b25}`) -/

private lemma eventually_lt_paretoTc_div_log {τ ε : ℝ} (hτ : 4 ≤ τ)
    (hε0 : 0 < ε) (hε1 : ε < (τ - 3) / (τ - 1)) :
    ∀ᶠ p in atTop, 2 * ((τ - 2) / (τ - 1)) - ε < paretoTc τ (p + 1) / Real.log p := by
  let x : ℝ := 2 * ((τ - 2) / (τ - 1)) - ε
  have hτ1 : 0 < τ - 1 := by linarith
  have hτ2 : 0 < τ - 2 := by linarith
  have hτ3 : 0 < τ - 3 := by linarith
  have hx_gt : 1 < x := by
    have : 2 * ((τ - 2) / (τ - 1)) - (τ - 3) / (τ - 1) = 1 := by
      have hτ1' : τ - 1 ≠ 0 := hτ1.ne'
      field_simp; ring
    dsimp [x]; linarith
  have hx_lt : x < 2 := by
    have : (τ - 2) / (τ - 1) < 1 := (div_lt_one hτ1).mpr (by linarith)
    dsimp [x]; linarith
  have hx_pos : 0 < x := by linarith
  have hlim_lhs : Tendsto (fun p : ℝ ↦ 2 / Real.log p + (τ - 3) * x / (τ - 2 + x * Real.log p))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add
      (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_left atTop (τ - 2)
          (Real.tendsto_log_atTop.const_mul_atTop hx_pos)))
  have hlim_rhs : Tendsto (fun p : ℝ ↦ ((τ - 1) / (τ - 2)) * ε * p ^ (x - 1)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < x - 1)).const_mul_atTop (by positivity)
  have hev_ineq : ∀ᶠ p in atTop,
      2 / Real.log p + (τ - 3) * x / (τ - 2 + x * Real.log p) <
        ((τ - 1) / (τ - 2)) * ε * p ^ (x - 1) :=
    (hlim_lhs.eventually (gt_mem_nhds zero_lt_one)).and
      (hlim_rhs.eventually (eventually_gt_atTop (1 : ℝ))) |>.mono fun p hp ↦ lt_trans hp.1 hp.2
  filter_upwards [eventually_gt_atTop (1 : ℝ), hev_ineq] with p hp hcrit
  have hp0 : 0 < p := by linarith
  have hlogp : 0 < Real.log p := Real.log_pos hp
  have hr := (paretoR_bounds hp hx_gt hx_lt).2
  have hD := (paretoD_mul_bounds hτ hp hx_pos.le).2
  have hK_neg : annealedK (paretoWeightMeasure τ) (p + 1) (x * Real.log p) < 0 := by
    rw [paretoK_at_mul_log hτ hp hx_pos.le]
    have hpx_pos : 0 < p ^ (x - 1) := Real.rpow_pos_of_pos hp0 (x - 1)
    have h1 : 2 * ((τ - 2) / (τ - 1)) * (paretoR p x / Real.log p) <
        ((τ - 2) / (τ - 1)) * (2 / Real.log p) * (1 / p ^ (x - 1)) := by
      have : paretoR p x / Real.log p < (1 / p ^ (x - 1)) / Real.log p := by gcongr
      calc
        2 * ((τ - 2) / (τ - 1)) * (paretoR p x / Real.log p)
          < 2 * ((τ - 2) / (τ - 1)) * ((1 / p ^ (x - 1)) / Real.log p) := by gcongr
        _ = ((τ - 2) / (τ - 1)) * (2 / Real.log p) * (1 / p ^ (x - 1)) := by ring
    have h2 : ((τ - 2) * (τ - 3) / (τ - 1)) * x * (p * paretoD τ (p + 1) (x * Real.log p)) <
        ((τ - 2) / (τ - 1)) * ((τ - 3) * x / (τ - 2 + x * Real.log p)) * (1 / p ^ (x - 1)) := by
      calc
        ((τ - 2) * (τ - 3) / (τ - 1)) * x * (p * paretoD τ (p + 1) (x * Real.log p))
          < ((τ - 2) * (τ - 3) / (τ - 1)) * x *
              ((1 / p ^ (x - 1)) * (1 / (τ - 2 + x * Real.log p))) := by gcongr
        _ = ((τ - 2) / (τ - 1)) * ((τ - 3) * x / (τ - 2 + x * Real.log p)) *
              (1 / p ^ (x - 1)) := by ring
    have h3 : 0 < x / (p + 1) := by positivity
    have hmul : (2 / Real.log p + (τ - 3) * x / (τ - 2 + x * Real.log p)) * (1 / p ^ (x - 1)) <
        ((τ - 1) / (τ - 2)) * ε := by rw [mul_one_div, div_lt_iff₀ hpx_pos]; exact hcrit
    have h4 : ((τ - 2) / (τ - 1)) *
        (2 / Real.log p + (τ - 3) * x / (τ - 2 + x * Real.log p)) * (1 / p ^ (x - 1)) < ε := by
      have hfac : 0 < (τ - 2) / (τ - 1) := by positivity
      calc
        ((τ - 2) / (τ - 1)) *
            (2 / Real.log p + (τ - 3) * x / (τ - 2 + x * Real.log p)) * (1 / p ^ (x - 1))
          = ((τ - 2) / (τ - 1)) *
              ((2 / Real.log p + (τ - 3) * x / (τ - 2 + x * Real.log p)) * (1 / p ^ (x - 1))) := by
              ring
        _ < ((τ - 2) / (τ - 1)) * (((τ - 1) / (τ - 2)) * ε) := by gcongr
        _ = ε := by have hτ1' : τ - 1 ≠ 0 := hτ1.ne'; have hτ2' : τ - 2 ≠ 0 := hτ2.ne'; field_simp
    have hx_sub : x - 2 * ((τ - 2) / (τ - 1)) = -ε := by dsimp [x]; ring
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have hlt := (paretoK_neg_iff hτ (by linarith) (mul_pos hx_pos hlogp)).mp hK_neg
  exact (lt_div_iff₀ hlogp).mpr hlt

/-- Strict positivity of the gap $2\frac{\tau - 2}{\tau - 1} - \frac{t_c}{\ln p} > 0$ for
$\tau \ge 4$, $p > 1$ (`\ref{e22}`, `\ref{b14}`). -/
theorem paretoTc_div_log_lt {τ p : ℝ} (hτ : 4 ≤ τ) (hp : 1 < p) :
    0 < 2 * ((τ - 2) / (τ - 1)) - paretoTc τ (p + 1) / Real.log p := by
  have hlt := paretoTc_lt_two_mul_log hτ (by linarith : 2 < p + 1)
  rw [show p + 1 - 1 = p by ring] at hlt
  linarith [(div_lt_iff₀ (Real.log_pos hp)).mpr hlt]

/-- First limit in (`\ref{e29}`): $\lim_{q \to \infty} \frac{t_c}{\ln(q - 1)} =
2\frac{\tau - 2}{\tau - 1}$ for all $\tau \ge 4$. -/
theorem tendsto_paretoTc_div_log {τ : ℝ} (hτ : 4 ≤ τ) :
    Tendsto (fun q ↦ paretoTc τ q / Real.log (q - 1)) atTop (𝓝 (2 * (τ - 2) / (τ - 1))) := by
  have hτ1 : 0 < τ - 1 := by linarith
  have hτ3 : 0 < τ - 3 := by linarith
  have hp_lim : Tendsto (fun p : ℝ ↦ paretoTc τ (p + 1) / Real.log p) atTop
      (𝓝 (2 * ((τ - 2) / (τ - 1)))) := by
    rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · let ε : ℝ := min (2 * ((τ - 2) / (τ - 1)) - a) (((τ - 3) / (τ - 1)) / 2)
      have hε0 : 0 < ε := lt_min (by linarith) (by positivity)
      have hε1 : ε < (τ - 3) / (τ - 1) :=
        lt_of_le_of_lt (min_le_right _ _) (half_lt_self (by positivity))
      filter_upwards [eventually_lt_paretoTc_div_log hτ hε0 hε1] with p hp
      linarith [min_le_left (2 * ((τ - 2) / (τ - 1)) - a) (((τ - 3) / (τ - 1)) / 2)]
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
      linarith [paretoTc_div_log_lt hτ hp]
  have hcomp := hp_lim.comp tendsto_sub_one
  rw [show (2 * ((τ - 2) / (τ - 1))) = 2 * (τ - 2) / (τ - 1) by ring] at hcomp
  exact hcomp.congr fun q ↦ by simp

/-- Convergence rate (`\ref{e85+1}`, `\ref{b1}`, `\ref{b20}`–`\ref{b25}`):
$\frac{t_c(\tau, p + 1)}{\ln p} - 2\frac{\tau - 2}{\tau - 1} = O(p^{-(\tau - 3)/(\tau - 1)})$
as $p \to \infty$. -/
theorem paretoTc_div_log_isBigO {τ : ℝ} (hτ : 4 ≤ τ) :
    (fun p ↦ paretoTc τ (p + 1) / Real.log p - 2 * (τ - 2) / (τ - 1)) =O[atTop]
      fun p ↦ p ^ (-((τ - 3) / (τ - 1))) := by
  let L : ℝ := 2 * ((τ - 2) / (τ - 1))
  let R : ℝ := (τ - 3) / (τ - 1)
  have hτ1 : 0 < τ - 1 := by linarith
  have hτ2 : 0 < τ - 2 := by linarith
  have hτ3 : 0 < τ - 3 := by linarith
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hLR : L - 1 = R := by dsimp [L, R]; have hτ1' : τ - 1 ≠ 0 := hτ1.ne'; field_simp; ring
  have hboot_lim : Tendsto (fun p : ℝ ↦ Real.exp (2 * L * (τ - 2) * Real.log p / p ^ (R / 2)))
      atTop (𝓝 1) := by
    have hlog_pow : Tendsto (fun p : ℝ ↦ Real.log p / p ^ (R / 2)) atTop (𝓝 0) := by
      simpa [Real.rpow_neg_eq_inv_rpow, div_eq_mul_inv] using
        (isLittleO_log_rpow_atTop (half_pos hR_pos)).tendsto_div_nhds_zero
    have hmul : Tendsto (fun p : ℝ ↦ 2 * L * (τ - 2) * Real.log p / p ^ (R / 2)) atTop (𝓝 0) := by
      simpa [mul_div_assoc] using hlog_pow.const_mul (2 * L * (τ - 2))
    have hexp0 : Tendsto Real.exp (𝓝 0) (𝓝 1) := by
      simpa [Real.exp_zero] using Real.continuous_exp.tendsto 0
    exact hexp0.comp hmul
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 * L * (τ - 2), ?_⟩
  filter_upwards [eventually_gt_atTop (Real.exp 1),
    eventually_lt_paretoTc_div_log hτ (half_pos hR_pos) (half_lt_self hR_pos),
    hboot_lim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with p hp_e hxc_low hboot
  have hp : 1 < p := lt_trans (Real.one_lt_exp_iff.mpr zero_lt_one) hp_e
  have hp0 : 0 < p := by linarith
  have hq : 2 < p + 1 := by linarith
  have hlogp : 1 < Real.log p := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hp_e
  have hlogp0 : 0 < Real.log p := by linarith
  let x_c : ℝ := paretoTc τ (p + 1) / Real.log p
  have hxc_gt1 : 1 < x_c := lt_trans (by linarith : 1 < L - R / 2) hxc_low
  have hxc_lt_L : x_c < L := by linarith [paretoTc_div_log_lt hτ hp]
  have hxc_lt2 : x_c < 2 := by
    have : (τ - 2) / (τ - 1) < 1 := (div_lt_one hτ1).mpr (by linarith)
    dsimp [L] at hxc_lt_L; linarith
  let D_p : ℝ := p * paretoD τ (p + 1) (paretoTc τ (p + 1))
  let r_c : ℝ := paretoR p x_c
  have hpx_pos : 0 < p ^ (x_c - 1) := Real.rpow_pos_of_pos hp0 (x_c - 1)
  have hxt : x_c * Real.log p = paretoTc τ (p + 1) := div_mul_cancel₀ _ hlogp0.ne'
  have hD_bound : D_p < (1 / p ^ (x_c - 1)) * (1 / (τ - 1)) := by
    have hD := (paretoD_mul_bounds hτ hp (by linarith : 0 ≤ x_c)).2
    have hinv : 1 / (τ - 2 + x_c * Real.log p) < 1 / (τ - 1) :=
      one_div_lt_one_div_of_lt hτ1 (by nlinarith)
    have hD' : p * paretoD τ (p + 1) (x_c * Real.log p) <
        (1 / p ^ (x_c - 1)) * (1 / (τ - 1)) :=
      lt_trans hD (mul_lt_mul_of_pos_left hinv (by positivity))
    dsimp [D_p]; rwa [← hxt]
  have hr_bound : r_c / Real.log p < 1 / p ^ (x_c - 1) := by
    have hr := paretoR_bounds hp hxc_gt1 hxc_lt2; exact lt_trans (div_lt_self hr.1 hlogp) hr.2
  have hD_pos : 0 < D_p := mul_pos hp0 (paretoD_pos (by linarith) hq (paretoTc_spec hτ hq).1.le)
  have hxc_eq := paretoXc_eq hτ hp
  change x_c = L * ((1 - r_c / Real.log p) /
    (1 - 1 / (p + 1) + ((τ - 2) * (τ - 3) / (τ - 1)) * D_p)) at hxc_eq
  let den : ℝ := 1 - 1 / (p + 1) + ((τ - 2) * (τ - 3) / (τ - 1)) * D_p
  have hden_gt : (1 : ℝ) / 2 < den := by
    have : 1 / (p + 1) < 1 / 2 := one_div_lt_one_div_of_lt zero_lt_two (by linarith)
    have : 0 < ((τ - 2) * (τ - 3) / (τ - 1)) * D_p := by positivity
    dsimp [den]; linarith
  have hL_sub_xc : L - x_c < 2 * L * (τ - 2) / p ^ (x_c - 1) := by
    have hxc_den : x_c * den = L * (1 - r_c / Real.log p) := by
      rw [hxc_eq, mul_div_assoc', div_mul_cancel₀ _ (by linarith : den ≠ 0)]
    have hmul_den : (L - x_c) * den =
        L * (((τ - 2) * (τ - 3) / (τ - 1)) * D_p + r_c / Real.log p - 1 / (p + 1)) := by
      calc
        (L - x_c) * den = L * den - x_c * den := by ring
        _ = L * den - L * (1 - r_c / Real.log p) := by rw [hxc_den]
        _ = L * (((τ - 2) * (τ - 3) / (τ - 1)) * D_p + r_c / Real.log p - 1 / (p + 1)) := by
              dsimp [den]; ring
    have hnum_lt : ((τ - 2) * (τ - 3) / (τ - 1)) * D_p + r_c / Real.log p - 1 / (p + 1) <
        (τ - 2) / p ^ (x_c - 1) := by
      have h1 : ((τ - 2) * (τ - 3) / (τ - 1)) * D_p < (τ - 3) / p ^ (x_c - 1) := by
        have hfac : ((τ - 2) * (τ - 3) / (τ - 1)) * (1 / (τ - 1)) ≤ τ - 3 := by
          rw [div_mul_div_comm, div_le_iff₀ (mul_pos hτ1 hτ1)]
          nlinarith
        calc
          ((τ - 2) * (τ - 3) / (τ - 1)) * D_p
            < ((τ - 2) * (τ - 3) / (τ - 1)) * ((1 / p ^ (x_c - 1)) * (1 / (τ - 1))) := by gcongr
          _ = (((τ - 2) * (τ - 3) / (τ - 1)) * (1 / (τ - 1))) * (1 / p ^ (x_c - 1)) := by ring
          _ ≤ (τ - 3) * (1 / p ^ (x_c - 1)) := by gcongr
          _ = (τ - 3) / p ^ (x_c - 1) := by ring
      have h2 : 0 < 1 / (p + 1) := by positivity
      have h3 : (τ - 3) / p ^ (x_c - 1) + 1 / p ^ (x_c - 1) = (τ - 2) / p ^ (x_c - 1) := by ring
      linarith
    have hquot : (((τ - 2) * (τ - 3) / (τ - 1)) * D_p + r_c / Real.log p - 1 / (p + 1)) / den <
        2 * (τ - 2) / p ^ (x_c - 1) := by
      rw [div_lt_iff₀ (by linarith : 0 < den)]
      have hpos : 0 < (τ - 2) / p ^ (x_c - 1) := by positivity
      have hhalf : (1 / 2) * (2 * (τ - 2) / p ^ (x_c - 1)) = (τ - 2) / p ^ (x_c - 1) := by ring
      nlinarith
    have hid : L - x_c =
        L * ((((τ - 2) * (τ - 3) / (τ - 1)) * D_p + r_c / Real.log p - 1 / (p + 1)) / den) := by
      rw [mul_div_assoc', eq_div_iff (by linarith : den ≠ 0)]; exact hmul_den
    rw [hid]
    calc
      L * ((((τ - 2) * (τ - 3) / (τ - 1)) * D_p + r_c / Real.log p - 1 / (p + 1)) / den)
        < L * (2 * (τ - 2) / p ^ (x_c - 1)) := by gcongr
      _ = 2 * L * (τ - 2) / p ^ (x_c - 1) := by ring
  have hpx_lower : p ^ (R / 2) < p ^ (x_c - 1) :=
    Real.rpow_lt_rpow_of_exponent_lt hp (by linarith : R / 2 < x_c - 1)
  have hxc_sub1 : R - 2 * L * (τ - 2) / p ^ (R / 2) < x_c - 1 := by
    have hdiv : 2 * L * (τ - 2) / p ^ (x_c - 1) < 2 * L * (τ - 2) / p ^ (R / 2) :=
      div_lt_div_of_pos_left (by positivity) (Real.rpow_pos_of_pos hp0 _) hpx_lower
    linarith
  have hinv_px : 1 / p ^ (x_c - 1) ≤ 2 * p ^ (-R) := by
    rw [one_div, ← Real.rpow_neg hp0.le (x_c - 1), Real.rpow_def_of_pos hp0,
      Real.rpow_def_of_pos hp0]
    have hexp_le : Real.exp (Real.log p * -(x_c - 1)) ≤
        Real.exp (Real.log p * -R) * Real.exp (2 * L * (τ - 2) * Real.log p / p ^ (R / 2)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hmul := mul_le_mul_of_nonneg_right hxc_sub1.le hlogp0.le
      have hid : Real.log p * -R + 2 * L * (τ - 2) * Real.log p / p ^ (R / 2) =
          -(R - 2 * L * (τ - 2) / p ^ (R / 2)) * Real.log p := by ring
      linarith
    nlinarith [Real.exp_nonneg (Real.log p * -R)]
  have hL_rew : 2 * (τ - 2) / (τ - 1) = L := by dsimp [L]; ring
  rw [hL_rew, Real.norm_of_nonpos (sub_nonpos.mpr hxc_lt_L.le), neg_sub,
    Real.norm_of_nonneg (Real.rpow_nonneg hp0.le _)]
  calc
    L - x_c ≤ 2 * L * (τ - 2) / p ^ (x_c - 1) := hL_sub_xc.le
    _ = 2 * L * (τ - 2) * (1 / p ^ (x_c - 1)) := by ring
    _ ≤ 2 * L * (τ - 2) * (2 * p ^ (-R)) := by gcongr
    _ = 4 * L * (τ - 2) * p ^ (-R) := by ring

/-! ### Conjectured Lower Bound (`\ref{e83}`) for Large $q$ -/

/-- Asymptotic verification of the conjectured lower bound (`\ref{e83}`): for $\tau > 4$,
eventually as $q \to \infty$, $2\frac{\tau - 5}{\tau - 4}\ln(q - 1) < t_c(\tau, q)$. -/
theorem paretoTc_gt_conjectured_lower_eventually {τ : ℝ} (hτ : 4 < τ) :
    ∀ᶠ q in atTop, 2 * ((τ - 5) / (τ - 4)) * Real.log (q - 1) < paretoTc τ q := by
  have hτ1 : 0 < τ - 1 := by linarith
  have hτ4' : 0 < τ - 4 := by linarith
  have hlt : 2 * ((τ - 5) / (τ - 4)) < 2 * (τ - 2) / (τ - 1) := by
    rw [← sub_pos]
    have hid : 2 * (τ - 2) / (τ - 1) - 2 * ((τ - 5) / (τ - 4)) =
        6 / ((τ - 1) * (τ - 4)) := by
      have h1 : τ - 1 ≠ 0 := hτ1.ne'; have h4 : τ - 4 ≠ 0 := hτ4'.ne'; field_simp; ring
    rw [hid]; positivity
  filter_upwards [eventually_gt_atTop (2 : ℝ),
    (tendsto_paretoTc_div_log hτ.le).eventually (lt_mem_nhds hlt)] with q hq hdiv
  exact (lt_div_iff₀ (Real.log_pos (by linarith))).mp hdiv

/-- Special case $\tau = 6$ of (`\ref{e83}`) for large $q$: eventually $\ln(q - 1) < t_c(6, q)$. -/
theorem paretoTc_six_gt_log_eventually :
    ∀ᶠ q in atTop, Real.log (q - 1) < paretoTc 6 q := by
  filter_upwards [paretoTc_gt_conjectured_lower_eventually (by norm_num : (4 : ℝ) < 6)] with q hq
  convert hq using 1; norm_num

/-! ### Bounds and Large-$q$ Asymptotics for $\mathcal{F}_0$ and $\gamma_c$
(`\ref{e88}`–`\ref{e91+8}`) -/

/-- Two-sided bounds on $\mathcal{F}_0(t)$ in the Pareto case (`\ref{e88}`):
$$1 - \frac{q}{e^t + q - 1} < \mathcal{F}_0(t) < 1, \qquad t > 0.$$ -/
theorem paretoF0_bounds {τ q t : ℝ} (hτ : 2 < τ) (hq : 2 < q) (ht : 0 < t) :
    1 - q / (Real.exp t + q - 1) < annealedF0 (paretoWeightMeasure τ) q t ∧
      annealedF0 (paretoWeightMeasure τ) q t < 1 := by
  rw [paretoF0_eq hτ hq ht.le]
  have hD_pos := paretoD_pos hτ hq ht.le
  have hD_lt := paretoD_lt_inv hτ hq ht
  have hq0 : 0 < q := by linarith
  have hτ2 : 0 < τ - 2 := by linarith
  have hden : 0 < Real.exp t + q - 1 := by linarith [Real.exp_pos t]
  constructor
  · have hmul : q * (τ - 2) * paretoD τ q t < q / (Real.exp t + q - 1) := by
      calc
        q * (τ - 2) * paretoD τ q t
          < q * (τ - 2) * (1 / ((Real.exp t + q - 1) * (τ - 2))) := by gcongr
        _ = q / (Real.exp t + q - 1) := by have hτ2' : τ - 2 ≠ 0 := hτ2.ne'; field_simp
    linarith
  · have : 0 < q * (τ - 2) * paretoD τ q t := by positivity
    linarith

/-- Two-sided bounds on $\gamma_c$ (`\ref{e89}`):
$$t_c < \gamma_c < t_c\left(1 + \frac{q}{e^{t_c} - 1}\right).$$ -/
theorem paretoGammac_bounds {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    paretoTc τ q < paretoGammac τ q ∧
      paretoGammac τ q < paretoTc τ q * (1 + q / (Real.exp (paretoTc τ q) - 1)) := by
  have htc := (paretoTc_spec hτ hq).1
  have hF0_pos := paretoF0_pos (by linarith : 2 < τ) hq htc
  obtain ⟨hF0_low, hF0_hi⟩ := paretoF0_bounds (by linarith : 2 < τ) hq htc
  have hexp : 1 < Real.exp (paretoTc τ q) := Real.one_lt_exp_iff.mpr htc
  have hden : 0 < Real.exp (paretoTc τ q) + q - 1 := by linarith
  constructor
  · rw [paretoGammac_def]; exact (lt_div_iff₀ hF0_pos).mpr (by nlinarith)
  · rw [paretoGammac_def, div_lt_iff₀ hF0_pos]
    have hq0 : 0 < q := by linarith
    have hexp1 : 0 < Real.exp (paretoTc τ q) - 1 := by linarith
    have hid : (1 + q / (Real.exp (paretoTc τ q) - 1)) *
        (1 - q / (Real.exp (paretoTc τ q) + q - 1)) = 1 := by
      have h1 : Real.exp (paretoTc τ q) - 1 ≠ 0 := hexp1.ne'
      have h2 : Real.exp (paretoTc τ q) + q - 1 ≠ 0 := hden.ne'; field_simp; ring
    have hfac_pos : 0 < 1 + q / (Real.exp (paretoTc τ q) - 1) := by positivity
    have hgt1 : 1 < (1 + q / (Real.exp (paretoTc τ q) - 1)) *
        annealedF0 (paretoWeightMeasure τ) q (paretoTc τ q) := by nlinarith
    calc
      paretoTc τ q = paretoTc τ q * 1 := (mul_one _).symm
      _ < paretoTc τ q * ((1 + q / (Real.exp (paretoTc τ q) - 1)) *
          annealedF0 (paretoWeightMeasure τ) q (paretoTc τ q)) :=
        mul_lt_mul_of_pos_left hgt1 htc
      _ = paretoTc τ q * (1 + q / (Real.exp (paretoTc τ q) - 1)) *
          annealedF0 (paretoWeightMeasure τ) q (paretoTc τ q) := by ring

/-- Asymptotic ratio $\lim_{q \to \infty} \gamma_c / t_c = 1$ (`\ref{e91+8}`). -/
theorem paretoGammac_div_paretoTc_tendsto {τ : ℝ} (hτ : 4 ≤ τ) :
    Tendsto (fun q ↦ paretoGammac τ q / paretoTc τ q) atTop (𝓝 1) := by
  have hlim_ratio : (5 : ℝ) / 4 < 2 * (τ - 2) / (τ - 1) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hupper : Tendsto (fun q : ℝ ↦ 1 + q / ((q - 1) ^ ((5 : ℝ) / 4) - 1)) atTop (𝓝 1) := by
    have hp_lim : Tendsto (fun p : ℝ ↦ (p + 1) / (p ^ ((5 : ℝ) / 4) - 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun p : ℝ ↦ p ^ (-(1 / 4 : ℝ)) + p ^ (-(5 / 4 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).add
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 4))
      have h2 : Tendsto (fun p : ℝ ↦ 1 - p ^ (-(5 / 4 : ℝ))) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 4))
      have hdiv : Tendsto (fun p : ℝ ↦
          (p ^ (-(1 / 4 : ℝ)) + p ^ (-(5 / 4 : ℝ))) / (1 - p ^ (-(5 / 4 : ℝ))))
          atTop (𝓝 (0 / 1)) := h1.div h2 one_ne_zero
      rw [zero_div] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
      have hp0 : 0 < p := by linarith
      have hp54 : p ^ ((5 : ℝ) / 4) - 1 ≠ 0 := by
        have : 1 < p ^ ((5 : ℝ) / 4) := Real.one_lt_rpow hp (by norm_num); linarith
      have hp_neg54 : 1 - p ^ (-(5 / 4 : ℝ)) ≠ 0 := by
        have : p ^ (-(5 / 4 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp (by norm_num)
        linarith
      rw [div_eq_div_iff hp_neg54 hp54]
      have hpow1 : p ^ ((5 : ℝ) / 4) * p ^ (-(1 / 4 : ℝ)) = p := by
        rw [← Real.rpow_add hp0]; norm_num
      have hpow2 : p ^ ((5 : ℝ) / 4) * p ^ (-(5 / 4 : ℝ)) = 1 := by
        rw [← Real.rpow_add hp0, add_neg_cancel, Real.rpow_zero]
      have hpow3 : p * p ^ (-(5 / 4 : ℝ)) = p ^ (-(1 / 4 : ℝ)) := by
        have h1 : p ^ (1 : ℝ) * p ^ (-(5 / 4 : ℝ)) = p ^ (-(1 / 4 : ℝ)) := by
          rw [← Real.rpow_add hp0]; norm_num
        simpa using h1
      calc
        (p ^ (-(1 / 4 : ℝ)) + p ^ (-(5 / 4 : ℝ))) * (p ^ ((5 : ℝ) / 4) - 1)
          = p ^ ((5 : ℝ) / 4) * p ^ (-(1 / 4 : ℝ)) +
              p ^ ((5 : ℝ) / 4) * p ^ (-(5 / 4 : ℝ)) -
              p ^ (-(1 / 4 : ℝ)) - p ^ (-(5 / 4 : ℝ)) := by ring
        _ = p + 1 - p ^ (-(1 / 4 : ℝ)) - p ^ (-(5 / 4 : ℝ)) := by rw [hpow1, hpow2]
        _ = (p + 1) - (p * p ^ (-(5 / 4 : ℝ)) + p ^ (-(5 / 4 : ℝ))) := by rw [hpow3]; ring
        _ = (p + 1) * (1 - p ^ (-(5 / 4 : ℝ))) := by ring
    have hq_lim : Tendsto (fun q : ℝ ↦ q / ((q - 1) ^ ((5 : ℝ) / 4) - 1)) atTop (𝓝 0) :=
      (hp_lim.comp tendsto_sub_one).congr fun q ↦ by simp
    simpa using tendsto_const_nhds.add hq_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with q hq
    exact ((one_lt_div (paretoTc_spec hτ hq).1).mpr (paretoGammac_bounds hτ hq).1).le
  · filter_upwards [eventually_gt_atTop (2 : ℝ),
      (tendsto_paretoTc_div_log hτ).eventually (lt_mem_nhds hlim_ratio)] with q hq hdiv
    have hq1 : 1 < q - 1 := by linarith
    have hlog : 0 < Real.log (q - 1) := Real.log_pos hq1
    have htc := (paretoTc_spec hτ hq).1
    have hexp_gt : (q - 1) ^ ((5 : ℝ) / 4) < Real.exp (paretoTc τ q) := by
      rw [← exp_mul_log (by linarith)]
      exact Real.exp_lt_exp.mpr ((lt_div_iff₀ hlog).mp hdiv)
    have hdiv_gam : paretoGammac τ q / paretoTc τ q < 1 + q / (Real.exp (paretoTc τ q) - 1) :=
      (div_lt_iff₀ htc).mpr (by linarith [(paretoGammac_bounds hτ hq).2])
    have hden_pos : 0 < (q - 1) ^ ((5 : ℝ) / 4) - 1 := by
      have : 1 < (q - 1) ^ ((5 : ℝ) / 4) := Real.one_lt_rpow hq1 (by norm_num); linarith
    have hq0 : 0 < q := by linarith
    have hfrac : q / (Real.exp (paretoTc τ q) - 1) ≤ q / ((q - 1) ^ ((5 : ℝ) / 4) - 1) := by gcongr
    linarith

/-- Asymptotic rate $\gamma_c = t_c (1 + O(p^{-(\tau - 3) / (\tau - 1)}))$ as $p = q - 1 \to \infty$
(`\ref{e91+8}`). -/
theorem paretoGammac_div_paretoTc_isBigO {τ : ℝ} (hτ : 4 ≤ τ) :
    (fun p : ℝ ↦ paretoGammac τ (p + 1) / paretoTc τ (p + 1) - 1)
      =O[atTop] fun p : ℝ ↦ p ^ (-((τ - 3) / (τ - 1))) := by
  set R : ℝ := (τ - 3) / (τ - 1); set L : ℝ := 2 * (τ - 2) / (τ - 1)
  have hτ1 : 0 < τ - 1 := by linarith
  have hR_pos : 0 < R := by dsimp [R]; exact div_pos (by linarith) hτ1
  have hLR : L = 1 + R := by
    dsimp [L, R]; have hτ1' : τ - 1 ≠ 0 := hτ1.ne'; field_simp; ring
  obtain ⟨C, hC_bound⟩ := Asymptotics.isBigO_iff.mp (paretoTc_div_log_isBigO hτ)
  let C0 : ℝ := |C| + 1
  have hC0_pos : 0 < C0 := by positivity
  have hlog_pow : Tendsto (fun p : ℝ ↦ C0 * (Real.log p / p ^ R)) atTop (𝓝 0) := by
    simpa using ((isLittleO_log_rpow_atTop hR_pos).tendsto_div_nhds_zero).const_mul C0
  have hp1R : Tendsto (fun p : ℝ ↦ p ^ (1 + R)) atTop atTop :=
    tendsto_rpow_atTop (by linarith : 0 < 1 + R)
  rw [Asymptotics.isBigO_iff]; refine ⟨8, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), hC_bound,
    hlog_pow.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hp1R.eventually_ge_atTop (4 : ℝ)] with p hp htc_err hsmall hp1R_ge
  have hp0 : 0 < p := by linarith
  have hq : 2 < p + 1 := by linarith
  have hlogp : 0 < Real.log p := Real.log_pos hp
  have htc : 0 < paretoTc τ (p + 1) := (paretoTc_spec hτ hq).1
  have hpR_pos : 0 < p ^ R := Real.rpow_pos_of_pos hp0 R
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hp0.le (-R))] at htc_err
  have hxc_low : L - C0 * p ^ (-R) ≤ paretoTc τ (p + 1) / Real.log p := by
    have habs := (abs_le.mp htc_err).1
    have : C * p ^ (-R) ≤ C0 * p ^ (-R) := by
      have : C ≤ C0 := le_trans (le_abs_self C) (by dsimp [C0]; linarith); gcongr
    linarith
  have htc_low : (1 + R) * Real.log p - 1 / 2 ≤ paretoTc τ (p + 1) := by
    have hmul := mul_le_mul_of_nonneg_right hxc_low hlogp.le
    rw [div_mul_cancel₀ _ hlogp.ne'] at hmul
    have hprod : C0 * p ^ (-R) * Real.log p ≤ 1 / 2 := by
      have heq : C0 * p ^ (-R) * Real.log p = C0 * (Real.log p / p ^ R) := by
        rw [Real.rpow_neg hp0.le, div_eq_mul_inv]; ring
      rw [heq]; exact hsmall.le
    calc (1 + R) * Real.log p - 1 / 2
        ≤ (1 + R) * Real.log p - C0 * p ^ (-R) * Real.log p := by linarith
      _ = (L - C0 * p ^ (-R)) * Real.log p := by rw [hLR]; ring
      _ ≤ paretoTc τ (p + 1) := hmul
  have hexp_low : (1 / 2) * p ^ (1 + R) ≤ Real.exp (paretoTc τ (p + 1)) := by
    have he1 : Real.exp ((1 + R) * Real.log p - 1 / 2) = p ^ (1 + R) * Real.exp (-(1 / 2)) := by
      rw [sub_eq_add_neg, Real.exp_add, mul_comm (1 + R), Real.rpow_def_of_pos hp0]
    have he2 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
      have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
    have hp1R_pos : 0 < p ^ (1 + R) := Real.rpow_pos_of_pos hp0 (1 + R)
    calc (1 / 2) * p ^ (1 + R) = p ^ (1 + R) * (1 / 2) := by ring
      _ ≤ p ^ (1 + R) * Real.exp (-(1 / 2)) := by gcongr
      _ = Real.exp ((1 + R) * Real.log p - 1 / 2) := he1.symm
      _ ≤ Real.exp (paretoTc τ (p + 1)) := Real.exp_le_exp.mpr htc_low
  obtain ⟨hgam_low, hgam_hi⟩ := paretoGammac_bounds hτ hq
  have hratio_pos : 0 < paretoGammac τ (p + 1) / paretoTc τ (p + 1) - 1 :=
    sub_pos.mpr ((one_lt_div htc).mpr hgam_low)
  have hratio_lt : paretoGammac τ (p + 1) / paretoTc τ (p + 1) - 1 <
      (p + 1) / (Real.exp (paretoTc τ (p + 1)) - 1) := by
    have h1 := (div_lt_iff₀ htc).mpr (by linarith : paretoGammac τ (p + 1) <
      (1 + (p + 1) / (Real.exp (paretoTc τ (p + 1)) - 1)) * paretoTc τ (p + 1))
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hratio_pos,
    abs_of_nonneg (Real.rpow_nonneg hp0.le (-R))]
  calc paretoGammac τ (p + 1) / paretoTc τ (p + 1) - 1
      ≤ (p + 1) / (Real.exp (paretoTc τ (p + 1)) - 1) := hratio_lt.le
    _ ≤ (2 * p) / ((1 / 4) * p ^ (1 + R)) := by gcongr <;> linarith
    _ = 8 * (p / p ^ (1 + R)) := by ring
    _ = 8 * p ^ (-R) := by
        congr 1; rw [Real.rpow_add hp0, Real.rpow_one, Real.rpow_neg hp0.le, div_eq_mul_inv,
          mul_inv, ← mul_assoc, mul_inv_cancel₀ hp0.ne', one_mul]

/-! ### Threshold Dichotomy for $t_c'$ vs $\ln(q - 1)$ (`\ref{e95}`–`\ref{e104}`) -/

/-- For $\tau > 4$, eventually as $q \to \infty$, $\ln(q - 1) < t_c'(\tau, q)$ (`\ref{e95}`). -/
theorem paretoTcPrime_gt_log_eventually {τ : ℝ} (hτ : 4 < τ) :
    ∀ᶠ q in atTop, Real.log (q - 1) < paretoTcPrime τ q := by
  have hlim : Tendsto (fun p : ℝ ↦
      (1 / 2) * (2 - 1 / (p + 1) - τ / 2 +
        (τ - 2) * (τ - 3) * (p * paretoD τ (p + 1) (Real.log p))))
      atTop (𝓝 ((1 / 2) * (2 - τ / 2))) := by
    have h1 : Tendsto (fun p : ℝ ↦ 1 / (p + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
    have hD_lim : Tendsto (fun p : ℝ ↦ p * paretoD τ (p + 1) (Real.log p)) atTop (𝓝 0) := by
      have hup : Tendsto (fun p : ℝ ↦ 1 / (τ - 2 + Real.log p)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_left atTop (τ - 2) Real.tendsto_log_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
        exact mul_nonneg (by linarith)
          (paretoD_pos (by linarith) (by linarith) (Real.log_pos hp).le).le
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
        simpa using ((paretoD_mul_bounds hτ.le hp zero_le_one).2).le
    have hsub := ((tendsto_const_nhds (x := (2 : ℝ))).sub h1).sub (tendsto_const_nhds (x := τ / 2))
    convert (hsub.add (hD_lim.const_mul ((τ - 2) * (τ - 3)))).const_mul (1 / 2) using 2; ring
  have hcomp := hlim.comp tendsto_sub_one
  filter_upwards [eventually_gt_atTop (2 : ℝ),
    hcomp.eventually (gt_mem_nhds (by linarith : (1 / 2) * (2 - τ / 2) < 0))] with q hq hK'
  have hq1 : 1 < q - 1 := by linarith
  have hlog : 0 < Real.log (q - 1) := Real.log_pos hq1
  refine (deriv_paretoK_neg_iff hτ.le hq hlog).mp ?_
  rw [(hasDerivAt_paretoK hτ.le hq hlog).deriv, Real.exp_log (by linarith)]
  have hq0 : q ≠ 0 := by linarith
  have hq1' : q - 1 ≠ 0 := by linarith
  have hq_eq : q - 1 + 1 = q := by ring
  have hrew : (1 / 2) * (q - 1) * (1 / q - (τ - 2) / (q - 1 + q - 1) +
      (τ - 2) * (τ - 3) * paretoD τ q (Real.log (q - 1))) =
      (1 / 2) * (2 - 1 / (q - 1 + 1) - τ / 2 +
        (τ - 2) * (τ - 3) * ((q - 1) * paretoD τ (q - 1 + 1) (Real.log (q - 1)))) := by
    rw [show q - 1 + q - 1 = 2 * (q - 1) by ring, hq_eq]
    field_simp; ring
  rw [hrew]; simpa [sub_eq_add_neg] using hK'

/-- At the threshold $\tau = 4$, $t_c'(4, q) < \ln(q - 1)$ for all $q > 2$
(`\ref{e96}`, `\ref{e100}`–`\ref{e104}`). -/
theorem paretoTcPrime_four_lt_log {q : ℝ} (hq : 2 < q) :
    paretoTcPrime 4 q < Real.log (q - 1) := by
  let t : ℝ := Real.log (q - 1)
  have hq1 : 1 < q - 1 := by linarith
  have ht : 0 < t := Real.log_pos hq1
  have hexpt : Real.exp t = q - 1 := Real.exp_log (by linarith)
  have hq_eq : q = Real.exp t + 1 := by linarith
  let g : ℝ → ℝ := fun w ↦ (Real.exp t + 1) / (Real.exp (t * (w - 1)) + 1)
  let l : ℝ → ℝ := fun w ↦ 1 - (t * Real.exp t / (Real.exp t + 1)) * (w - 2)
  have hgl_deriv : ∀ w : ℝ, HasDerivAt (fun x ↦ g x - l x)
      ((Real.exp t + 1) * t * (-(Real.exp (t * (w - 1)) / (Real.exp (t * (w - 1)) + 1) ^ 2)) -
        -(t * Real.exp t / (Real.exp t + 1))) w := by
    intro w
    have hden : Real.exp (t * (w - 1)) + 1 ≠ 0 := by linarith [Real.exp_pos (t * (w - 1))]
    have hdg : HasDerivAt g ((Real.exp t + 1) * t *
        (-(Real.exp (t * (w - 1)) / (Real.exp (t * (w - 1)) + 1) ^ 2))) w := by
      have hlin : HasDerivAt (fun x : ℝ ↦ t * (x - 1)) t w := by
        simpa using ((hasDerivAt_id w).sub_const 1).const_mul t
      convert ((hlin.exp.add_const 1).inv hden).const_mul (Real.exp t + 1) using 1
      · ext x; simp [g, div_eq_mul_inv]
      · field_simp
    have hdl : HasDerivAt l (-(t * Real.exp t / (Real.exp t + 1))) w := by
      convert (((hasDerivAt_id w).sub_const 2).const_mul
        (t * Real.exp t / (Real.exp t + 1))).const_sub 1 using 1
      · ext x; simp [l]
      · ring
    exact hdg.sub hdl
  have hgl_cont : Continuous (fun w ↦ g w - l w) :=
    (continuous_const.div ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).add continuous_const)
      fun w ↦ by dsimp [g]; linarith [Real.exp_pos (t * (w - 1))]).sub
      (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const)))
  have hgl_mono_ge2 : StrictMonoOn (fun w ↦ g w - l w) (Ici (2 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 2) hgl_cont.continuousOn fun w hw ↦ ?_
    rw [interior_Ici] at hw; have hw2 : 2 < w := mem_Ioi.mp hw
    rw [(hgl_deriv w).deriv]
    have hphi := strictMonoOn_neg_exp_div_sq ht.le (mul_pos ht (by linarith)).le
      (by nlinarith : t < t * (w - 1))
    have hphi_at_t : -(Real.exp t / (Real.exp t + 1) ^ 2) * ((Real.exp t + 1) * t) =
        -(t * Real.exp t / (Real.exp t + 1)) := by
      have : Real.exp t + 1 ≠ 0 := by linarith [Real.exp_pos t]
      field_simp
    have hfac_pos : 0 < (Real.exp t + 1) * t := mul_pos (by linarith [Real.exp_pos t]) ht
    nlinarith
  have hgl_mono_le2 : StrictMonoOn (fun w ↦ l w - g w) (Icc (1 : ℝ) 2) := by
    have hcont_neg : ContinuousOn (fun w ↦ l w - g w) (Icc (1 : ℝ) 2) := by
      convert hgl_cont.neg.continuousOn using 1
      ext w; simp [neg_sub]
    refine strictMonoOn_of_deriv_pos (convex_Icc 1 2) hcont_neg fun w hw ↦ ?_
    rw [interior_Icc] at hw; obtain ⟨hw1, hw2⟩ := mem_Ioo.mp hw
    have hd_neg : HasDerivAt (fun x ↦ l x - g x)
        (-((Real.exp t + 1) * t * (-(Real.exp (t * (w - 1)) / (Real.exp (t * (w - 1)) + 1) ^ 2)) -
          -(t * Real.exp t / (Real.exp t + 1)))) w := by
      convert (hgl_deriv w).neg using 1
      ext x; simp
    rw [hd_neg.deriv]
    have hphi := strictMonoOn_neg_exp_div_sq (mul_pos ht (by linarith)).le ht.le
      (by nlinarith : t * (w - 1) < t)
    have hphi_at_t : -(Real.exp t / (Real.exp t + 1) ^ 2) * ((Real.exp t + 1) * t) =
        -(t * Real.exp t / (Real.exp t + 1)) := by
      have : Real.exp t + 1 ≠ 0 := by linarith [Real.exp_pos t]
      field_simp
    have hfac_pos : 0 < (Real.exp t + 1) * t := mul_pos (by linarith [Real.exp_pos t]) ht
    nlinarith
  have hgl2 : g 2 - l 2 = 0 := by
    dsimp [g, l]; rw [show t * ((2 : ℝ) - 1) = t by ring, div_self (by linarith [Real.exp_pos t])]
    ring
  have hgl_pos : ∀ w ∈ Ioi (1 : ℝ), w ≠ 2 → 0 < g w - l w := by
    intro w hw hw2; have hw1 : 1 < w := mem_Ioi.mp hw
    rcases lt_or_gt_of_ne hw2 with hlt | hgt
    · have h : l w - g w < l 2 - g 2 :=
        hgl_mono_le2 ⟨hw1.le, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt
      linarith
    · have h : g 2 - l 2 < g w - l w := hgl_mono_ge2 le_rfl hgt.le hgt
      rwa [hgl2] at h
  have hgw_eq : ∀ w : ℝ, g w * (2 * w ^ (-3 : ℝ)) =
      (2 * q * (q - 1)) * (w ^ (-(4 : ℝ) + 1) / (Real.exp (t * w) + q - 1)) := by
    intro w; dsimp [g]
    have hexp_w : Real.exp (t * w) + q - 1 = Real.exp t * (Real.exp (t * (w - 1)) + 1) := by
      rw [show t * w = t + t * (w - 1) by ring, Real.exp_add, hq_eq]; ring
    rw [hexp_w, show -(4 : ℝ) + 1 = -3 by norm_num, hq_eq]
    have hexp0 : Real.exp t ≠ 0 := Real.exp_ne_zero t
    have hden0 : Real.exp (t * (w - 1)) + 1 ≠ 0 := by linarith [Real.exp_pos (t * (w - 1))]
    field_simp; ring
  let c : ℝ := t * Real.exp t / (Real.exp t + 1)
  have h1_int : IntegrableOn (fun w : ℝ ↦ (2 + 4 * c) * w ^ (-3 : ℝ)) (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (a := -3) (by norm_num) zero_lt_one).const_mul _
  have h2_int : IntegrableOn (fun w : ℝ ↦ (2 * c) * w ^ (-2 : ℝ)) (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) zero_lt_one).const_mul _
  have hcongr_l : EqOn (fun w : ℝ ↦ l w * (2 * w ^ (-3 : ℝ)))
      (fun w ↦ (2 + 4 * c) * w ^ (-3 : ℝ) - (2 * c) * w ^ (-2 : ℝ)) (Ioi (1 : ℝ)) := by
    intro w hw; have hw0 : 0 < w := by linarith [mem_Ioi.mp hw]
    have hpow : w ^ (-3 : ℝ) * w = w ^ (-2 : ℝ) := by rw [rpow_mul_self_eq hw0]; norm_num
    dsimp [l, c]; linear_combination -(2 * (t * Real.exp t / (Real.exp t + 1))) * hpow
  have hint_l : IntegrableOn (fun w : ℝ ↦ l w * (2 * w ^ (-3 : ℝ))) (Ioi (1 : ℝ)) :=
    (h1_int.sub h2_int).congr_fun hcongr_l.symm measurableSet_Ioi
  have hval_l : ∫ w in Ioi (1 : ℝ), l w * (2 * w ^ (-3 : ℝ)) = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr_l, integral_sub h1_int h2_int,
      integral_const_mul, integral_const_mul,
      integral_Ioi_rpow_of_lt (a := -3) (by norm_num) zero_lt_one,
      integral_Ioi_rpow_of_lt (a := -2) (by norm_num) zero_lt_one, one_rpow, one_rpow]
    norm_num; ring
  have hD_int0 : IntegrableOn
      (fun w : ℝ ↦ (2 * q * (q - 1)) * (w ^ (-(4 : ℝ) + 1) / (Real.exp (t * w) + q - 1)))
      (Ioi (1 : ℝ)) :=
    (integrableOn_paretoD (by norm_num : (2 : ℝ) < 4) hq ht.le).const_mul (2 * q * (q - 1))
  have hD_int : IntegrableOn (fun w : ℝ ↦ g w * (2 * w ^ (-3 : ℝ))) (Ioi (1 : ℝ)) :=
    hD_int0.congr_fun (fun w _ ↦ (hgw_eq w).symm) measurableSet_Ioi
  have hgt_one : 1 < 2 * q * (q - 1) * paretoD 4 q t := by
    have hD_eq : 2 * q * (q - 1) * paretoD 4 q t =
        ∫ w in Ioi (1 : ℝ), g w * (2 * w ^ (-3 : ℝ)) := by
      rw [paretoD_def, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ (hgw_eq w).symm
    have hlt_int : ∫ w in Ioi (1 : ℝ), l w * (2 * w ^ (-3 : ℝ)) <
        ∫ w in Ioi (1 : ℝ), g w * (2 * w ^ (-3 : ℝ)) := by
      refine setIntegral_Ioi_lt_of_lt_ne (c := 2) hint_l hD_int (fun w hw ↦ ?_) (fun w hw hw2 ↦ ?_)
      · have hw0 : 0 < w := by linarith [mem_Ioi.mp hw]
        have hgl : 0 ≤ g w - l w := by
          by_cases hw2 : w = 2
          · subst hw2; exact hgl2.ge
          · exact (hgl_pos w hw hw2).le
        have : 0 ≤ 2 * w ^ (-3 : ℝ) := mul_nonneg zero_le_two (Real.rpow_nonneg hw0.le _)
        nlinarith
      · have hw0 : 0 < w := by linarith [mem_Ioi.mp hw]
        have hgl := hgl_pos w hw hw2
        have : 0 < 2 * w ^ (-3 : ℝ) := mul_pos zero_lt_two (Real.rpow_pos_of_pos hw0 _)
        nlinarith
    linarith
  refine (deriv_paretoK_pos_iff le_rfl hq ht).mp ?_
  rw [(hasDerivAt_paretoK le_rfl hq ht).deriv, hexpt, show q - 1 + q - 1 = 2 * (q - 1) by ring]
  have hq0 : q ≠ 0 := by linarith
  have hq1' : q - 1 ≠ 0 := by linarith
  have hid : (1 / 2) * (q - 1) *
      (1 / q - (4 - 2) / (2 * (q - 1)) + (4 - 2) * (4 - 3) * paretoD 4 q t) =
      (2 * q * (q - 1) * paretoD 4 q t - 1) / (2 * q) := by field_simp; ring
  rw [hid]; exact div_pos (by linarith) (by positivity)

/-! ### Limits $\lim_{q \to \infty} t_c' / \ln(q - 1) = 1$ and
$\lim_{q \to \infty} t_c'' / \ln(q - 1) = 1$ (`\ref{e29}`, `\ref{e92}`–`\ref{e94}`,
`\ref{e105}`–`\ref{e109}`) -/

/-- Third limit in (`\ref{e29}`): $\lim_{q \to \infty} \frac{t_c''}{\ln(q - 1)} = 1$ for all
$\tau \ge 4$ (`\ref{e105}`–`\ref{e109}`). -/
theorem tendsto_paretoTcDoublePrime_div_log {τ : ℝ} (hτ : 4 ≤ τ) :
    Tendsto (fun q ↦ paretoTcDoublePrime τ q / Real.log (q - 1)) atTop (𝓝 1) := by
  have hτ2 : 0 < τ - 2 := by linarith
  have hτ3 : 0 < τ - 3 := by linarith
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let α : ℝ := max a (1 / 2)
    have hα0 : 0 < α := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hα1 : α < 1 := max_lt ha (by norm_num)
    let w₁ : ℝ := 1 / α + 1
    have hw₁ : 1 < w₁ := by have : 1 < 1 / α := (one_lt_div hα0).mpr hα1; linarith
    have hp_lim : Tendsto (fun p : ℝ ↦ p ^ (α - 1)) atTop (𝓝 0) := by
      rw [show α - 1 = -(1 - α) by ring]; exact tendsto_rpow_neg_atTop (sub_pos.mpr hα1)
    have hterm1 : Tendsto (fun p : ℝ ↦ α * p ^ (α - 1) * Real.log p / (p ^ (α - 1) + 1) ^ 2)
        atTop (𝓝 0) := by
      have hlog_pow : Tendsto (fun p : ℝ ↦ Real.log p / p ^ (1 - α)) atTop (𝓝 0) := by
        simpa [Real.rpow_neg_eq_inv_rpow, div_eq_mul_inv] using
          (isLittleO_log_rpow_atTop (sub_pos.mpr hα1)).tendsto_div_nhds_zero
      have hnum : Tendsto (fun p : ℝ ↦ α * p ^ (α - 1) * Real.log p) atTop (𝓝 0) := by
        have hrew : (fun p : ℝ ↦ α * p ^ (α - 1) * Real.log p) =ᶠ[atTop]
            fun p ↦ α * (Real.log p / p ^ (1 - α)) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
          rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg hp.le]; ring
        rw [tendsto_congr' hrew]; simpa using hlog_pow.const_mul α
      have hden1 : Tendsto (fun p : ℝ ↦ p ^ (α - 1) + 1) atTop (𝓝 1) := by
        simpa using hp_lim.add (tendsto_const_nhds (x := (1 : ℝ)))
      have hden : Tendsto (fun p : ℝ ↦ (p ^ (α - 1) + 1) ^ 2) atTop (𝓝 1) := by
        simpa using hden1.pow 2
      have hdiv : Tendsto (fun p : ℝ ↦
          (α * p ^ (α - 1) * Real.log p) / (p ^ (α - 1) + 1) ^ 2) atTop (𝓝 (0 / 1)) :=
        hnum.div hden one_ne_zero
      rwa [zero_div] at hdiv
    have hterm2 : Tendsto (fun p : ℝ ↦ 1 / (p ^ (α - 1) + 1) - 1 + w₁ ^ (-(τ - 2)) - p ^ (-α))
        atTop (𝓝 (w₁ ^ (-(τ - 2)))) := by
      have hp1_den : Tendsto (fun p : ℝ ↦ p ^ (α - 1) + 1) atTop (𝓝 1) := by
        simpa using hp_lim.add (tendsto_const_nhds (x := (1 : ℝ)))
      have hp1 : Tendsto (fun p : ℝ ↦ 1 / (p ^ (α - 1) + 1)) atTop (𝓝 1) := by
        simpa [one_div] using hp1_den.inv₀ one_ne_zero
      have hsub := ((hp1.sub (tendsto_const_nhds (x := (1 : ℝ)))).add
        (tendsto_const_nhds (x := w₁ ^ (-(τ - 2))))).sub (tendsto_rpow_neg_atTop hα0)
      convert hsub using 2; ring
    have hrem_pos : 0 < w₁ ^ (-(τ - 2)) := Real.rpow_pos_of_pos (by linarith) _
    have hcomp1 := hterm1.comp tendsto_sub_one
    have hcomp2 := hterm2.comp tendsto_sub_one
    filter_upwards [eventually_gt_atTop (2 : ℝ),
      hcomp1.eventually (gt_mem_nhds (mul_pos hτ3 (half_pos hrem_pos))),
      hcomp2.eventually (lt_mem_nhds (half_lt_self hrem_pos))] with q hq h1 h2
    let p : ℝ := q - 1
    have hp0 : 0 < p := by dsimp [p]; linarith
    have hq1 : 1 < p := by dsimp [p]; linarith
    have hlogp : 0 < Real.log p := Real.log_pos hq1
    have ht : 0 < α * Real.log p := mul_pos hα0 hlogp
    have hD_split : (τ - 2) * (p * paretoD τ q (α * Real.log p)) ≤
        1 - w₁ ^ (-(τ - 2)) + p ^ (-α) := by
      have hsplit : Ioi (1 : ℝ) = Ioc 1 w₁ ∪ Ioi w₁ := (Ioc_union_Ioi_eq_Ioi hw₁.le).symm
      have hint_all := integrableOn_paretoD (by linarith : 2 < τ) hq ht.le
      rw [hsplit] at hint_all
      have hunion := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_all.mono_set subset_union_left) (hint_all.mono_set subset_union_right)
      rw [← hsplit] at hunion
      have hpart1 : (τ - 2) * p *
          ∫ w in Ioc 1 w₁, w ^ (-τ + 1) / (Real.exp (α * Real.log p * w) + q - 1) ≤
          1 - w₁ ^ (-(τ - 2)) := by
        have hint_rpow : IntegrableOn (fun w : ℝ ↦ w ^ (-τ + 1)) (Ioi (1 : ℝ)) :=
          integrableOn_Ioi_rpow_of_lt (a := -τ + 1) (by linarith) zero_lt_one
        have hint_all2 := hint_rpow; rw [hsplit] at hint_all2
        have hunion2 := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint_all2.mono_set subset_union_left) (hint_all2.mono_set subset_union_right)
        rw [← hsplit] at hunion2
        have hval_rpow : (τ - 2) * ∫ w in Ioc 1 w₁, w ^ (-τ + 1) = 1 - w₁ ^ (-(τ - 2)) := by
          rw [integral_Ioi_rpow_of_lt (a := -τ + 1) (by linarith) zero_lt_one,
            integral_Ioi_rpow_of_lt (a := -τ + 1) (by linarith) (by linarith), one_rpow] at hunion2
          have hd : -τ + 1 + 1 ≠ 0 := by linarith
          have hτ2' : τ - 2 ≠ 0 := hτ2.ne'
          rw [show -τ + 1 + 1 = -(τ - 2) by ring] at hunion2; field_simp at hunion2 ⊢; linarith
        rw [← hval_rpow, ← integral_const_mul, ← integral_const_mul]
        refine setIntegral_mono_on
          ((hint_all.mono_set subset_union_left).const_mul ((τ - 2) * p))
          ((hint_all2.mono_set subset_union_left).const_mul (τ - 2)) measurableSet_Ioc fun w hw ↦ ?_
        have hw0 : 0 < w := by linarith [hw.1]
        have hexp_ge : p ≤ Real.exp (α * Real.log p * w) + q - 1 := by
          have : 1 ≤ Real.exp (α * Real.log p * w) := Real.one_le_exp (mul_nonneg ht.le hw0.le)
          have : q - 1 = p := rfl; linarith
        have hdiv_le : p * (w ^ (-τ + 1) / (Real.exp (α * Real.log p * w) + q - 1)) ≤
            w ^ (-τ + 1) := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith), mul_comm p]
          exact mul_le_mul_of_nonneg_left hexp_ge (Real.rpow_nonneg hw0.le (-τ + 1))
        calc
          (τ - 2) * p * (w ^ (-τ + 1) / (Real.exp (α * Real.log p * w) + q - 1))
            = (τ - 2) * (p * (w ^ (-τ + 1) / (Real.exp (α * Real.log p * w) + q - 1))) := by ring
          _ ≤ (τ - 2) * w ^ (-τ + 1) := by gcongr
      have hpart2 : (τ - 2) * p *
          ∫ w in Ioi w₁, w ^ (-τ + 1) / (Real.exp (α * Real.log p * w) + q - 1) ≤
          p ^ (-α) := by
        have hint_dom : IntegrableOn (fun w : ℝ ↦ (τ - 2) * p ^ (-α) * w ^ (-τ + 1)) (Ioi w₁) :=
          (integrableOn_Ioi_rpow_of_lt (a := -τ + 1) (by linarith) (by linarith)).const_mul _
        have hval_dom : ∫ w in Ioi w₁, (τ - 2) * p ^ (-α) * w ^ (-τ + 1) ≤ p ^ (-α) := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (a := -τ + 1) (by linarith) (by linarith)]
          have hd : -τ + 1 + 1 ≠ 0 := by linarith
          have hτ2' : τ - 2 ≠ 0 := hτ2.ne'
          rw [show -τ + 1 + 1 = -(τ - 2) by ring]
          have hw_le : w₁ ^ (-(τ - 2)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hw₁.le (by linarith)
          have h1 : (τ - 2) * p ^ (-α) * (-w₁ ^ (-(τ - 2)) / -(τ - 2)) =
              p ^ (-α) * w₁ ^ (-(τ - 2)) := by field_simp
          rw [h1]
          nlinarith [Real.rpow_pos_of_pos hp0 (-α),
            Real.rpow_pos_of_pos (by linarith : 0 < w₁) (-(τ - 2))]
        rw [← integral_const_mul]
        refine le_trans (setIntegral_mono_on
          ((hint_all.mono_set subset_union_right).const_mul ((τ - 2) * p))
          hint_dom measurableSet_Ioi fun w hw ↦ ?_) hval_dom
        have hw_gt : w₁ < w := mem_Ioi.mp hw
        have hw0 : 0 < w := by linarith
        have hexp_ge : p * p ^ α ≤ Real.exp (α * Real.log p * w) + q - 1 := by
          have h1 : Real.exp (α * Real.log p * w) = p ^ (α * w) := by
            rw [show α * Real.log p * w = (α * w) * Real.log p by ring, exp_mul_log hp0]
          have h2 : 1 + α < α * w := by
            have hα' : α ≠ 0 := hα0.ne'
            have : α * (1 / α + 1) = 1 + α := by field_simp
            nlinarith
          have h3 : p ^ (1 + α) ≤ p ^ (α * w) := Real.rpow_le_rpow_of_exponent_le hq1.le h2.le
          rw [Real.rpow_add hp0, Real.rpow_one] at h3
          have hqp : q - 1 = p := rfl
          linarith
        have hdiv_le : p * (w ^ (-τ + 1) / (Real.exp (α * Real.log p * w) + q - 1)) ≤
            p ^ (-α) * w ^ (-τ + 1) := by
          rw [mul_div_assoc', div_le_iff₀ (by have := Real.exp_pos (α * Real.log p * w); linarith)]
          calc
            p * w ^ (-τ + 1) = (p ^ (-α) * p ^ α) * p * w ^ (-τ + 1) := by
                rw [← Real.rpow_add hp0, neg_add_cancel, Real.rpow_zero, one_mul]
            _ = (p ^ (-α) * w ^ (-τ + 1)) * (p * p ^ α) := by ring
            _ ≤ (p ^ (-α) * w ^ (-τ + 1)) * (Real.exp (α * Real.log p * w) + q - 1) := by
                gcongr
        calc
          (τ - 2) * p * (w ^ (-τ + 1) / (Real.exp (α * Real.log p * w) + q - 1))
            = (τ - 2) * (p * (w ^ (-τ + 1) / (Real.exp (α * Real.log p * w) + q - 1))) := by ring
          _ ≤ (τ - 2) * (p ^ (-α) * w ^ (-τ + 1)) := by gcongr
          _ = (τ - 2) * p ^ (-α) * w ^ (-τ + 1) := by ring
      rw [paretoD_def, hunion]; linarith
    have hK2_neg : deriv (deriv (annealedK (paretoWeightMeasure τ) q)) (α * Real.log p) < 0 := by
      rw [(hasDerivAt_deriv_paretoK hτ hq ht).deriv]
      have hrew : (α * Real.log p) * Real.exp (α * Real.log p) /
          (Real.exp (α * Real.log p) + q - 1) ^ 2 -
          (τ - 3) / (Real.exp (α * Real.log p) + q - 1) +
          (τ - 2) * (τ - 3) * paretoD τ q (α * Real.log p) =
          (α * p ^ (α - 1) * Real.log p / (p ^ (α - 1) + 1) ^ 2 -
            (τ - 3) * (1 / (p ^ (α - 1) + 1) -
              (τ - 2) * (p * paretoD τ q (α * Real.log p)))) / p := by
        rw [exp_mul_log hp0, rpow_eq_mul_rpow_sub_one hp0, add_sub_assoc]
        have hpq : q - 1 = p := rfl
        rw [hpq, show p * p ^ (α - 1) + p = p * (p ^ (α - 1) + 1) by ring]
        have hp' : p ≠ 0 := hp0.ne'
        have hden' : p ^ (α - 1) + 1 ≠ 0 := by linarith [Real.rpow_pos_of_pos hp0 (α - 1)]
        field_simp; ring
      rw [hrew]
      have h1' : α * p ^ (α - 1) * Real.log p / (p ^ (α - 1) + 1) ^ 2 <
          (τ - 3) * (w₁ ^ (-(τ - 2)) / 2) := by simpa [p, sub_eq_add_neg] using h1
      have h2' : w₁ ^ (-(τ - 2)) / 2 <
          1 / (p ^ (α - 1) + 1) - 1 + w₁ ^ (-(τ - 2)) - p ^ (-α) := by
        simpa [p, sub_eq_add_neg] using h2
      have hbr_neg : α * p ^ (α - 1) * Real.log p / (p ^ (α - 1) + 1) ^ 2 -
          (τ - 3) * (1 / (p ^ (α - 1) + 1) - (τ - 2) * (p * paretoD τ q (α * Real.log p))) < 0 := by
        nlinarith
      exact mul_neg_of_pos_of_neg
        (div_pos (mul_pos (by linarith) hτ2) (by positivity))
        (div_neg_of_neg_of_pos hbr_neg hp0)
    have hlt := (deriv_deriv_paretoK_neg_iff hτ hq ht).mp hK2_neg
    have hdiv : α < paretoTcDoublePrime τ q / Real.log p := (lt_div_iff₀ hlogp).mpr hlt
    exact lt_of_le_of_lt (le_max_left a (1 / 2)) hdiv
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with q hq
    have hlog : 0 < Real.log (q - 1) := Real.log_pos (by linarith)
    linarith [(div_lt_one hlog).mpr (paretoTcDoublePrime_spec hτ hq).2.2.1]

/-- Second limit in (`\ref{e29}`): $\lim_{q \to \infty} \frac{t_c'}{\ln(q - 1)} = 1$ for all
$\tau \ge 4$ (`\ref{e92}`–`\ref{e94}`). -/
theorem tendsto_paretoTcPrime_div_log {τ : ℝ} (hτ : 4 ≤ τ) :
    Tendsto (fun q ↦ paretoTcPrime τ q / Real.log (q - 1)) atTop (𝓝 1) := by
  have hτ2 : 0 < τ - 2 := by linarith
  have hτ3 : 0 < τ - 3 := by linarith
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop (2 : ℝ),
      (tendsto_paretoTcDoublePrime_div_log hτ).eventually (lt_mem_nhds ha)] with q hq hdiv
    have hlog : 0 < Real.log (q - 1) := Real.log_pos (by linarith)
    have hlt := paretoTcDoublePrime_lt_paretoTcPrime hτ hq
    have hdiv2 : paretoTcDoublePrime τ q / Real.log (q - 1) <
        paretoTcPrime τ q / Real.log (q - 1) := by gcongr
    linarith
  · let α : ℝ := min b 2
    have hα_gt1 : 1 < α := lt_min hb (by norm_num)
    have hlim : Tendsto (fun p : ℝ ↦
        (1 / 2) * (p / (p + 1) - (τ - 2) / (p ^ (α - 1) + 1))) atTop (𝓝 (1 / 2)) := by
      have h1 : Tendsto (fun p : ℝ ↦ p / (p + 1)) atTop (𝓝 1) := by
        have hrew : (fun p : ℝ ↦ p / (p + 1)) =ᶠ[atTop] fun p ↦ 1 / (1 + 1 / p) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
          have hp0 : p ≠ 0 := hp.ne'
          have hp1 : p + 1 ≠ 0 := by linarith
          field_simp
        rw [tendsto_congr' hrew]
        have h1_den : Tendsto (fun p : ℝ ↦ 1 + 1 / p) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
        simpa [one_div] using h1_den.inv₀ one_ne_zero
      have h2 : Tendsto (fun p : ℝ ↦ (τ - 2) / (p ^ (α - 1) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_rpow_atTop (sub_pos.mpr hα_gt1)).atTop_add tendsto_const_nhds)
      convert (h1.sub h2).const_mul (1 / 2) using 2; ring
    have hcomp := hlim.comp tendsto_sub_one
    filter_upwards [eventually_gt_atTop (2 : ℝ),
      hcomp.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with q hq hpos
    let p : ℝ := q - 1
    have hp0 : 0 < p := by dsimp [p]; linarith
    have hq1 : 1 < p := by dsimp [p]; linarith
    have hlogp : 0 < Real.log p := Real.log_pos hq1
    have ht : 0 < α * Real.log p := mul_pos (by linarith) hlogp
    have hD_pos := paretoD_pos (by linarith : 2 < τ) hq ht.le
    have hK'_pos : 0 < deriv (annealedK (paretoWeightMeasure τ) q) (α * Real.log p) := by
      rw [(hasDerivAt_paretoK hτ hq ht).deriv]
      have hpos' : 0 < (1 / 2) * (p / (p + 1) - (τ - 2) / (p ^ (α - 1) + 1)) := by
        simpa [p, sub_eq_add_neg] using hpos
      have hrew : (1 / 2) * (q - 1) * (1 / q - (τ - 2) / (Real.exp (α * Real.log p) + q - 1) +
          (τ - 2) * (τ - 3) * paretoD τ q (α * Real.log p)) =
          (1 / 2) * (p / (p + 1) - (τ - 2) / (p ^ (α - 1) + 1)) +
          (1 / 2) * p * (τ - 2) * (τ - 3) * paretoD τ q (α * Real.log p) := by
        rw [exp_mul_log hp0, rpow_eq_mul_rpow_sub_one hp0, add_sub_assoc]
        have hpq : q - 1 = p := rfl
        have hp1 : p + 1 = q := by dsimp [p]; ring
        rw [hpq, ← hp1, show p * p ^ (α - 1) + p = p * (p ^ (α - 1) + 1) by ring]
        have hp' : p ≠ 0 := hp0.ne'
        have hp1' : p + 1 ≠ 0 := by linarith
        have hden' : p ^ (α - 1) + 1 ≠ 0 := by linarith [Real.rpow_pos_of_pos hp0 (α - 1)]
        field_simp
      rw [hrew]
      have : 0 ≤ (1 / 2) * p * (τ - 2) * (τ - 3) * paretoD τ q (α * Real.log p) := by positivity
      linarith
    have hlt := (deriv_paretoK_pos_iff hτ hq ht).mp hK'_pos
    exact lt_of_lt_of_le ((div_lt_iff₀ hlogp).mpr hlt) (min_le_left b 2)

end Papers.arxiv_2508_21409
