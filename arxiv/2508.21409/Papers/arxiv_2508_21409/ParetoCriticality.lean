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
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Criticality, Equal-Area Relation, and Newton Monotonicity for Pareto Weights

Formalization of the Section 1 structural properties of $\mathcal{F}_0$ and $\mathcal{K}$
(`\ref{e1}`–`\ref{e11+2}`), the uniqueness of the critical pair $(t_c, \gamma_c)$
(`\ref{e3}`–`\ref{e4}`), and the monotonicity of Newton's method above $t_c$
(`\ref{e24}`, `\ref{e61}`) for the annealed Potts model with Pareto vertex weights.

All results are proved under standard Lean axioms.

## Main declarations

* `hasDerivAt_paretoF0`, `deriv_paretoF0_pos`, `continuousOn_paretoF0`, `paretoF0_strictMonoOn`,
  `tendsto_paretoF0_atTop`: differentiability, strict monotonicity, continuity on $[0, \infty)$,
  and limiting value $1$ of $\mathcal{F}_0(t)$ (`\ref{sec1}`).
* `hasDerivAt_deriv_paretoF0`: second derivative of $\mathcal{F}_0(t)$ in terms of $\Phi(t)$.
* `deriv_paretoK_eq_F0`, `deriv_deriv_paretoK_eq_F0`: Pareto specializations of `\ref{e8}` and
  `\ref{e9}`.
* `paretoTcPrime_eq_tb`, `paretoTcDoublePrime_eq_tstar`: characterizations of $t_c' = t_b$ and
  $t_c'' = t_\ast$ via $\mathcal{F}_0$ (`\ref{e10}`, `\ref{e11}`).
* `paretoK_eq_integral_F0`, `pareto_equal_area_at_critical`: integral representation `\ref{e11+1}`
  and Maxwell equal-area rule `\ref{e11+2}` at $t_c$.
* `pareto_critical_pair_unique`: existence and uniqueness of the positive critical pair
  $(t_c, \gamma_c)$ solving `\ref{e3}` and `\ref{e4}`.
* `paretoTc_lt_newton_step`: monotone convergence step of Newton's method for $T > t_c$
  (`\ref{e24}`, `\ref{e61}`).
-/

public section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Real Set Filter

namespace Papers.arxiv_2508_21409

/-! ### Continuity and Derivatives of $\mathcal{F}_0(t)$ (`\ref{sec1}`) -/

private lemma continuousOn_paretoD {τ q : ℝ} (hτ : 2 < τ) (hq : 2 < q) :
    ContinuousOn (paretoD τ q) (Ici (0 : ℝ)) := by
  have hcont : Continuous (fun t : ℝ ↦ ∫ w in Ioi (1 : ℝ),
      w ^ (-τ + 1) / (Real.exp (max t 0 * w) + q - 1)) := by
    refine continuous_of_dominated (bound := fun w ↦ (1 / (q - 1)) * w ^ (-(τ - 1))) ?_ ?_ ?_ ?_
    · intro t
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · intro t
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with w hw
      have hw0 : 0 < w := by linarith [mem_Ioi.mp hw]
      have hexp1 : 1 ≤ Real.exp (max t 0 * w) :=
        Real.one_le_exp (mul_nonneg (le_max_right t 0) hw0.le)
      have hden : q - 1 ≤ Real.exp (max t 0 * w) + q - 1 := by linarith
      have hq1 : 0 < q - 1 := by linarith
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hw0.le _) (by linarith))]
      have hpow : w ^ (-τ + 1) = w ^ (-(τ - 1)) := by congr 1; ring
      rw [hpow, div_eq_mul_inv, mul_comm (1 / (q - 1))]
      gcongr
      simpa [one_div] using inv_anti₀ hq1 hden
    · exact (integrableOn_Ioi_rpow_of_lt (a := -(τ - 1)) (by linarith) zero_lt_one).const_mul _
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with w _
      refine Continuous.div continuous_const ?_ ?_
      · fun_prop
      · intro t
        have hexp : 0 < Real.exp (max t 0 * w) := Real.exp_pos _
        linarith
  refine hcont.continuousOn.congr fun t ht ↦ ?_
  rw [paretoD_def]
  dsimp only
  rw [max_eq_left (mem_Ici.mp ht)]

private lemma continuousOn_paretoK {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    ContinuousOn (annealedK (paretoWeightMeasure τ) q) (Ici (0 : ℝ)) := by
  let R : ℝ → ℝ := fun t ↦ ((τ - 2) / (τ - 1)) * Real.log ((Real.exp t + q - 1) / q) +
    (1 / (τ - 1) - (q + 1) / (2 * q)) * t +
    ((τ - 2) * (τ - 3) / (2 * (τ - 1))) * t * (q - 1) * paretoD τ q t
  have hR_cont : ContinuousOn R (Ici (0 : ℝ)) := by
    refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
    · refine continuousOn_const.mul (ContinuousOn.log ?_ ?_)
      · refine ContinuousOn.div ?_ continuousOn_const fun _ _ ↦ by linarith
        fun_prop
      · intro t _
        have hexp : 0 < Real.exp t := Real.exp_pos t
        exact div_ne_zero (by linarith) (by linarith)
    · fun_prop
    · exact (((continuousOn_const.mul continuousOn_id).mul continuousOn_const).mul
        (continuousOn_paretoD (by linarith) hq))
  exact hR_cont.congr fun t ht ↦ paretoK_eq hτ hq (mem_Ici.mp ht)

/-- Continuity of $\mathcal{F}_0(t)$ on $[0, \infty)$ for $\tau > 2$, $q > 2$ (`\ref{sec1}`). -/
theorem continuousOn_paretoF0 {τ q : ℝ} (hτ : 2 < τ) (hq : 2 < q) :
    ContinuousOn (annealedF0 (paretoWeightMeasure τ) q) (Ici (0 : ℝ)) := by
  have hcont : ContinuousOn (fun t ↦ 1 - q * (τ - 2) * paretoD τ q t) (Ici (0 : ℝ)) :=
    continuousOn_const.sub (continuousOn_const.mul (continuousOn_paretoD hτ hq))
  exact hcont.congr fun t ht ↦ paretoF0_eq hτ hq (mem_Ici.mp ht)

/-- Derivative of $\mathcal{F}_0(t)$ for $t > 0$ in the Pareto case (`\ref{e35}`, `\ref{e36}`):
$$\mathcal{F}_0'(t) = \frac{q(\tau - 2)}{t}\left(\frac{1}{e^t + q - 1} -
(\tau - 2) D(t)\right).$$ -/
theorem hasDerivAt_paretoF0 {τ q t : ℝ} (hτ : 3 < τ) (hq : 2 < q) (ht : 0 < t) :
    HasDerivAt (annealedF0 (paretoWeightMeasure τ) q)
      (q * (τ - 2) / t * (1 / (Real.exp t + q - 1) - (τ - 2) * paretoD τ q t)) t := by
  have heq : annealedF0 (paretoWeightMeasure τ) q =ᶠ[𝓝 t]
      fun s ↦ 1 - q * (τ - 2) * paretoD τ q s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact paretoF0_eq (by linarith) hq (le_of_lt hs)
  have hd := ((hasDerivAt_const t (1 : ℝ)).sub
    ((hasDerivAt_paretoD hτ hq ht).const_mul (q * (τ - 2)))).congr_of_eventuallyEq heq
  convert hd using 1
  have ht0 : t ≠ 0 := ht.ne'
  have hden : Real.exp t + q - 1 ≠ 0 := by linarith [Real.exp_pos t]
  field_simp
  ring

/-- Positivity of $\mathcal{F}_0'(t)$ for $t > 0$ (`\ref{sec1}`). -/
theorem deriv_paretoF0_pos {τ q t : ℝ} (hτ : 3 < τ) (hq : 2 < q) (ht : 0 < t) :
    0 < deriv (annealedF0 (paretoWeightMeasure τ) q) t := by
  rw [(hasDerivAt_paretoF0 hτ hq ht).deriv]
  have hD := paretoD_lt_inv (by linarith : 2 < τ) hq ht
  have hτ2 : 0 < τ - 2 := by linarith
  have hden : 0 < Real.exp t + q - 1 := by linarith [Real.exp_pos t]
  have hfac : 0 < q * (τ - 2) / t := by positivity
  have hdiff : 0 < 1 / (Real.exp t + q - 1) - (τ - 2) * paretoD τ q t := by
    have hmul : (τ - 2) * paretoD τ q t < 1 / (Real.exp t + q - 1) := by
      calc
        (τ - 2) * paretoD τ q t
          < (τ - 2) * (1 / ((Real.exp t + q - 1) * (τ - 2))) := by gcongr
        _ = 1 / (Real.exp t + q - 1) := by
            have hτ2_ne : τ - 2 ≠ 0 := hτ2.ne'
            field_simp
    linarith
  exact mul_pos hfac hdiff

/-- Strict monotonicity of $\mathcal{F}_0(t)$ on $[0, \infty)$ (`\ref{sec1}`). -/
theorem paretoF0_strictMonoOn {τ q : ℝ} (hτ : 3 < τ) (hq : 2 < q) :
    StrictMonoOn (annealedF0 (paretoWeightMeasure τ) q) (Ici (0 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
    (continuousOn_paretoF0 (by linarith) hq) fun t ht ↦ ?_
  rw [interior_Ici] at ht
  exact deriv_paretoF0_pos hτ hq ht

/-- Limiting value $\lim_{t \to \infty} \mathcal{F}_0(t) = 1$ (`\ref{sec1}`). -/
theorem tendsto_paretoF0_atTop {τ q : ℝ} (hτ : 2 < τ) (hq : 2 < q) :
    Tendsto (annealedF0 (paretoWeightMeasure τ) q) atTop (𝓝 1) := by
  have hlow_lim : Tendsto (fun t : ℝ ↦ 1 - q / (Real.exp t + q - 1)) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun t : ℝ ↦ q / (Real.exp t + q - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((Real.tendsto_exp_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [paretoF0_eq hτ hq ht.le]
    have hD := paretoD_lt_inv hτ hq ht
    have hq_pos : 0 < q := by linarith
    have hτ2 : 0 < τ - 2 := by linarith
    have hmul : q * (τ - 2) * paretoD τ q t ≤ q / (Real.exp t + q - 1) := by
      calc
        q * (τ - 2) * paretoD τ q t
          ≤ q * (τ - 2) * (1 / ((Real.exp t + q - 1) * (τ - 2))) := by gcongr
        _ = q / (Real.exp t + q - 1) := by
            have hτ2_ne : τ - 2 ≠ 0 := hτ2.ne'
            field_simp
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [paretoF0_eq hτ hq ht.le]
    have hD := paretoD_pos hτ hq ht.le
    have hq_pos : 0 < q := by linarith
    have hτ2 : 0 < τ - 2 := by linarith
    have hprod : 0 < q * (τ - 2) * paretoD τ q t := by positivity
    linarith

/-- Second derivative of $\mathcal{F}_0(t)$ in terms of $\Phi(t)$ for $t > 0$
(`\ref{e9}`, `\ref{e31}`). -/
theorem hasDerivAt_deriv_paretoF0 {τ q t : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) (ht : 0 < t) :
    HasDerivAt (deriv (annealedF0 (paretoWeightMeasure τ) q))
      (q * (τ - 2) * t ^ (τ - 4) * paretoPhi τ q t) t := by
  have heq : deriv (annealedF0 (paretoWeightMeasure τ) q) =ᶠ[𝓝 t]
      fun s ↦ (q * (τ - 2) / s) * (1 / (Real.exp s + q - 1) - (τ - 2) * paretoD τ q s) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hasDerivAt_paretoF0 (by linarith) hq hs).deriv
  have ht0 : t ≠ 0 := ht.ne'
  have hexp : 0 < Real.exp t := Real.exp_pos t
  have hden : Real.exp t + q - 1 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun s ↦ q * (τ - 2) / s) (-(q * (τ - 2) / t ^ 2)) t := by
    have hd := ((hasDerivAt_id t).inv ht0).const_mul (q * (τ - 2))
    convert hd using 1
    · ext s
      simp [div_eq_mul_inv]
    · simp only [id_eq]
      ring
  have h2 : HasDerivAt (fun s ↦ 1 / (Real.exp s + q - 1) - (τ - 2) * paretoD τ q s)
      (-(Real.exp t / (Real.exp t + q - 1) ^ 2) -
        (τ - 2) * (((τ - 2) / t) * paretoD τ q t - 1 / (t * (Real.exp t + q - 1)))) t := by
    have h_in : HasDerivAt (fun s ↦ Real.exp s + q - 1) (Real.exp t) t := by
      convert (Real.hasDerivAt_exp t).add_const (q - 1) using 1
      ext s
      ring
    have h_inv : HasDerivAt (fun s ↦ 1 / (Real.exp s + q - 1))
        (-(Real.exp t / (Real.exp t + q - 1) ^ 2)) t := by
      convert h_in.inv hden using 1
      · ext s
        simp [one_div]
      · ring
    exact h_inv.sub ((hasDerivAt_paretoD (by linarith) hq ht).const_mul (τ - 2))
  have htot := (h1.mul h2).congr_of_eventuallyEq heq
  have hK2_eq : ((q - 1) * (τ - 2) / (2 * t)) *
      (t * Real.exp t / (Real.exp t + q - 1) ^ 2 - (τ - 3) / (Real.exp t + q - 1) +
        (τ - 2) * (τ - 3) * paretoD τ q t) =
      -(1 / 2) * (q - 1) * (τ - 2) * t ^ (τ - 3) * paretoPhi τ q t := by
    rw [← (hasDerivAt_deriv_paretoK hτ hq ht).deriv,
      (hasDerivAt_deriv_paretoK_eq_paretoPhi hτ hq ht).deriv]
  have hbracket : t * Real.exp t / (Real.exp t + q - 1) ^ 2 - (τ - 3) / (Real.exp t + q - 1) +
      (τ - 2) * (τ - 3) * paretoD τ q t = -(t ^ (τ - 2) * paretoPhi τ q t) := by
    have hq1 : q - 1 ≠ 0 := by linarith
    have hτ2 : τ - 2 ≠ 0 := by linarith
    have hpow : t ^ (τ - 3) * t = t ^ (τ - 2) := by
      calc
        t ^ (τ - 3) * t = t ^ (τ - 3) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = t ^ (τ - 2) := by rw [← Real.rpow_add ht]; congr 1; ring
    have hmul : (q - 1) * (τ - 2) *
        (t * Real.exp t / (Real.exp t + q - 1) ^ 2 - (τ - 3) / (Real.exp t + q - 1) +
          (τ - 2) * (τ - 3) * paretoD τ q t) =
        (q - 1) * (τ - 2) * (-(t ^ (τ - 2) * paretoPhi τ q t)) := by
      have h1' : (2 * t) * (((q - 1) * (τ - 2) / (2 * t)) *
          (t * Real.exp t / (Real.exp t + q - 1) ^ 2 - (τ - 3) / (Real.exp t + q - 1) +
            (τ - 2) * (τ - 3) * paretoD τ q t)) =
          (2 * t) * (-(1 / 2) * (q - 1) * (τ - 2) * t ^ (τ - 3) * paretoPhi τ q t) :=
        congr_arg ((2 * t) * ·) hK2_eq
      calc
        (q - 1) * (τ - 2) *
            (t * Real.exp t / (Real.exp t + q - 1) ^ 2 - (τ - 3) / (Real.exp t + q - 1) +
              (τ - 2) * (τ - 3) * paretoD τ q t)
          = (2 * t) * (((q - 1) * (τ - 2) / (2 * t)) *
              (t * Real.exp t / (Real.exp t + q - 1) ^ 2 - (τ - 3) / (Real.exp t + q - 1) +
                (τ - 2) * (τ - 3) * paretoD τ q t)) := by field_simp
        _ = (2 * t) * (-(1 / 2) * (q - 1) * (τ - 2) * t ^ (τ - 3) * paretoPhi τ q t) := h1'
        _ = (q - 1) * (τ - 2) * (-(t ^ (τ - 3) * t * paretoPhi τ q t)) := by ring
        _ = (q - 1) * (τ - 2) * (-(t ^ (τ - 2) * paretoPhi τ q t)) := by rw [hpow]
    exact mul_left_cancel₀ (mul_ne_zero hq1 hτ2) hmul
  convert htot using 1
  have hpow4 : t ^ (τ - 4) * t ^ 2 = t ^ (τ - 2) := by
    calc
      t ^ (τ - 4) * t ^ 2 = t ^ (τ - 4) * t ^ (2 : ℝ) := by rw [Real.rpow_two]
      _ = t ^ (τ - 2) := by rw [← Real.rpow_add ht]; congr 1; ring
  have halg : -(q * (τ - 2) / t ^ 2) * (1 / (Real.exp t + q - 1) - (τ - 2) * paretoD τ q t) +
      q * (τ - 2) / t * (-(Real.exp t / (Real.exp t + q - 1) ^ 2) -
        (τ - 2) * (((τ - 2) / t) * paretoD τ q t - 1 / (t * (Real.exp t + q - 1)))) =
      -(q * (τ - 2) / t ^ 2) *
        (t * Real.exp t / (Real.exp t + q - 1) ^ 2 - (τ - 3) / (Real.exp t + q - 1) +
          (τ - 2) * (τ - 3) * paretoD τ q t) := by
    field_simp
    ring
  rw [halg, hbracket]
  calc
    q * (τ - 2) * t ^ (τ - 4) * paretoPhi τ q t
      = q * (τ - 2) * (t ^ (τ - 4) * t ^ 2) / t ^ 2 * paretoPhi τ q t := by field_simp
    _ = q * (τ - 2) * t ^ (τ - 2) / t ^ 2 * paretoPhi τ q t := by rw [hpow4]
    _ = -(q * (τ - 2) / t ^ 2) * -(t ^ (τ - 2) * paretoPhi τ q t) := by ring

/-! ### Identities Linking $\mathcal{K}', \mathcal{K}''$ and $\mathcal{F}_0', \mathcal{F}_0''$
(`\ref{e8}`–`\ref{e11}`) -/

/-- First derivative identity (`\ref{e8}`) in the Pareto case:
$$\mathcal{K}'(t) = \frac{q - 1}{2q}\left(\mathcal{F}_0(t) - t \mathcal{F}_0'(t)\right),
\qquad t > 0.$$ -/
theorem deriv_paretoK_eq_F0 {τ q t : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) (ht : 0 < t) :
    deriv (annealedK (paretoWeightMeasure τ) q) t =
      ((q - 1) / (2 * q)) * (annealedF0 (paretoWeightMeasure τ) q t -
        t * deriv (annealedF0 (paretoWeightMeasure τ) q) t) := by
  rw [(hasDerivAt_paretoK hτ hq ht).deriv, paretoF0_eq (by linarith) hq ht.le,
    (hasDerivAt_paretoF0 (by linarith) hq ht).deriv]
  have hq0 : q ≠ 0 := by linarith
  have ht0 : t ≠ 0 := ht.ne'
  have hden : Real.exp t + q - 1 ≠ 0 := by linarith [Real.exp_pos t]
  field_simp
  ring

/-- Second derivative identity (`\ref{e9}`) in the Pareto case:
$$\mathcal{K}''(t) = -\frac{q - 1}{2q} t \mathcal{F}_0''(t), \qquad t > 0.$$ -/
theorem deriv_deriv_paretoK_eq_F0 {τ q t : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) (ht : 0 < t) :
    deriv (deriv (annealedK (paretoWeightMeasure τ) q)) t =
      -((q - 1) / (2 * q)) * t * deriv (deriv (annealedF0 (paretoWeightMeasure τ) q)) t := by
  have hK' : ∀ᶠ s in 𝓝 t, deriv (annealedK (paretoWeightMeasure τ) q) s =
      ((q - 1) / (2 * q)) * (annealedF0 (paretoWeightMeasure τ) q s -
        s * deriv (annealedF0 (paretoWeightMeasure τ) q) s) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact deriv_paretoK_eq_F0 hτ hq hs
  have hf0 := hasDerivAt_paretoF0 (by linarith : 3 < τ) hq ht
  have hf0' := hasDerivAt_deriv_paretoF0 hτ hq ht
  rw [(hasDerivAt_deriv_annealedK_of_hasDerivAt hK' hf0 hf0').deriv, hf0'.deriv]

/-- Characterization of $t_c' = t_b$ as the unique positive root of
$\mathcal{F}_0(t) - t \mathcal{F}_0'(t) = 0$ (`\ref{e10}`, `\ref{e11}`). -/
theorem paretoTcPrime_eq_tb {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    0 < paretoTcPrime τ q ∧
      annealedF0 (paretoWeightMeasure τ) q (paretoTcPrime τ q) -
        paretoTcPrime τ q * deriv (annealedF0 (paretoWeightMeasure τ) q) (paretoTcPrime τ q) = 0 ∧
      ∀ t : ℝ, 0 < t →
        annealedF0 (paretoWeightMeasure τ) q t -
          t * deriv (annealedF0 (paretoWeightMeasure τ) q) t = 0 →
        t = paretoTcPrime τ q := by
  obtain ⟨ht1_pos, ht1_zero, _, huniq⟩ := paretoTcPrime_spec hτ hq
  have hfac : (q - 1) / (2 * q) ≠ 0 := by
    have : 0 < q - 1 := by linarith
    have : 0 < q := by linarith
    positivity
  refine ⟨ht1_pos, ?_, ?_⟩
  · rw [deriv_paretoK_eq_F0 hτ hq ht1_pos] at ht1_zero
    exact (mul_eq_zero.mp ht1_zero).resolve_left hfac
  · intro t ht hzero
    refine huniq t ht ?_
    rw [deriv_paretoK_eq_F0 hτ hq ht, hzero, mul_zero]

/-- Characterization of $t_c'' = t_\ast$ as the unique inflection point of $\mathcal{F}_0$ on
$(0, \infty)$ (`\ref{e10}`, `\ref{e11}`, `\ref{sec1}`). -/
theorem paretoTcDoublePrime_eq_tstar {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    0 < paretoTcDoublePrime τ q ∧
      deriv (deriv (annealedF0 (paretoWeightMeasure τ) q)) (paretoTcDoublePrime τ q) = 0 ∧
      (∀ t : ℝ, 0 < t → t < paretoTcDoublePrime τ q →
        0 < deriv (deriv (annealedF0 (paretoWeightMeasure τ) q)) t) ∧
      (∀ t : ℝ, paretoTcDoublePrime τ q < t →
        deriv (deriv (annealedF0 (paretoWeightMeasure τ) q)) t < 0) ∧
      ∀ t : ℝ, 0 < t →
        deriv (deriv (annealedF0 (paretoWeightMeasure τ) q)) t = 0 →
        t = paretoTcDoublePrime τ q := by
  obtain ⟨ht2_pos, ht2_phi, _, huniq⟩ := paretoTcDoublePrime_spec hτ hq
  have hfac_pos : ∀ {t : ℝ}, 0 < t → 0 < q * (τ - 2) * t ^ (τ - 4) := fun {t} ht ↦ by
    have : 0 < q := by linarith
    have : 0 < τ - 2 := by linarith
    have : 0 < t ^ (τ - 4) := Real.rpow_pos_of_pos ht _
    positivity
  refine ⟨ht2_pos, ?_, ?_, ?_, ?_⟩
  · rw [(hasDerivAt_deriv_paretoF0 hτ hq ht2_pos).deriv, ht2_phi, mul_zero]
  · intro t ht hlt
    rw [(hasDerivAt_deriv_paretoF0 hτ hq ht).deriv]
    exact mul_pos (hfac_pos ht) ((paretoPhi_pos_iff hτ hq ht).mpr hlt)
  · intro t hgt
    have ht : 0 < t := lt_trans ht2_pos hgt
    rw [(hasDerivAt_deriv_paretoF0 hτ hq ht).deriv]
    exact mul_neg_of_pos_of_neg (hfac_pos ht) ((paretoPhi_neg_iff hτ hq ht).mpr hgt)
  · intro t ht hzero
    rw [(hasDerivAt_deriv_paretoF0 hτ hq ht).deriv] at hzero
    exact huniq t ht ((mul_eq_zero.mp hzero).resolve_left (hfac_pos ht).ne')

/-! ### Integral Representation, Equal-Area Rule, and Uniqueness of $(t_c, \gamma_c)$
(`\ref{e3}`, `\ref{e4}`, `\ref{e11+1}`, `\ref{e11+2}`) -/

/-- Integration-by-parts representation of $\mathcal{K}(t)$ (`\ref{e11+1}`) for Pareto weights:
$$\mathcal{K}(t) = \frac{q - 1}{q}\left(\int_0^t \mathcal{F}_0(s)\,ds -
\frac{1}{2} t \mathcal{F}_0(t)\right), \qquad t \ge 0.$$ -/
theorem paretoK_eq_integral_F0 {τ q t : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) (ht : 0 ≤ t) :
    annealedK (paretoWeightMeasure τ) q t =
      ((q - 1) / q) * ((∫ s in (0 : ℝ)..t, annealedF0 (paretoWeightMeasure τ) q s) -
        (1 / 2) * t * annealedF0 (paretoWeightMeasure τ) q t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  let F0 := annealedF0 (paretoWeightMeasure τ) q
  let K := annealedK (paretoWeightMeasure τ) q
  let G : ℝ → ℝ := fun x ↦ ((q - 1) / q) * ((∫ s in (0 : ℝ)..x, F0 s) - (1 / 2) * x * F0 x)
  have hF0_cont : ContinuousOn F0 (Ici (0 : ℝ)) := continuousOn_paretoF0 (by linarith) hq
  have hF0_int : IntegrableOn F0 (uIcc 0 t) volume := by
    rw [uIcc_of_le ht]
    exact (hF0_cont.mono Icc_subset_Ici_self).integrableOn_Icc
  have hprim_cont : ContinuousOn (fun x ↦ ∫ s in (0 : ℝ)..x, F0 s) (Icc 0 t) := by
    have h := intervalIntegral.continuousOn_primitive_interval hF0_int
    rwa [uIcc_of_le ht] at h
  have hG_cont : ContinuousOn G (Icc 0 t) :=
    continuousOn_const.mul (hprim_cont.sub
      ((continuousOn_const.mul continuousOn_id).mul (hF0_cont.mono Icc_subset_Ici_self)))
  have hf_cont : ContinuousOn (fun x ↦ K x - G x) (Icc 0 t) :=
    ((continuousOn_paretoK hτ hq).mono Icc_subset_Ici_self).sub hG_cont
  have hf_deriv : ∀ x ∈ Ioo 0 t, HasDerivAt (fun y ↦ K y - G y) 0 x := by
    intro x hx
    have hx_pos : 0 < x := hx.1
    have hF0_int_x : IntervalIntegrable F0 volume 0 x :=
      (hF0_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx_pos.le
    have hF0_contAt : ContinuousAt F0 x := hF0_cont.continuousAt (Ici_mem_nhds hx_pos)
    have hF0_meas : StronglyMeasurableAtFilter F0 (𝓝 x) :=
      (hF0_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi x hx_pos
    have h_int : HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..y, F0 s) (F0 x) x :=
      intervalIntegral.integral_hasDerivAt_right hF0_int_x hF0_meas hF0_contAt
    have hF0_hd : HasDerivAt F0 (deriv F0 x) x := by
      have hd := hasDerivAt_paretoF0 (by linarith : 3 < τ) hq hx_pos
      exact hd.congr_deriv hd.deriv.symm
    have h_prod : HasDerivAt (fun y ↦ (1 / 2) * y * F0 y)
        ((1 / 2) * 1 * F0 x + (1 / 2) * x * deriv F0 x) x :=
      ((hasDerivAt_id x).const_mul (1 / 2)).mul hF0_hd
    have hGx : HasDerivAt G (((q - 1) / (2 * q)) * (F0 x - x * deriv F0 x)) x := by
      convert (h_int.sub h_prod).const_mul ((q - 1) / q) using 1
      ring
    have hKx : HasDerivAt K (((q - 1) / (2 * q)) * (F0 x - x * deriv F0 x)) x := by
      have hd := hasDerivAt_paretoK hτ hq hx_pos
      exact hd.congr_deriv (hd.deriv.symm.trans (deriv_paretoK_eq_F0 hτ hq hx_pos))
    convert hKx.sub hGx using 1
    ring
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun x ↦ K x - G x) (fun _ ↦ 0)
    ht_pos hf_cont hf_deriv
  have hG0 : G 0 = 0 := by simp [G]
  have hK0 : K 0 = 0 := annealedK_zero (paretoWeightMeasure τ) q
  have hsub0 : K t - G t = 0 := by
    have hnum : (K t - G t - (K 0 - G 0)) / (t - 0) = 0 := hc.symm
    rw [hK0, hG0, sub_self, sub_zero, sub_zero] at hnum
    exact (div_eq_zero_iff.mp hnum).resolve_right ht_pos.ne'
  exact sub_eq_zero.mp hsub0

/-- Maxwell equal-area condition (`\ref{e11+2}`) at the critical root $t_c$ for Pareto weights:
$$\int_0^{t_c} \left(\mathcal{F}_0(s) - \frac{s}{\gamma_c}\right) ds = 0.$$ -/
theorem pareto_equal_area_at_critical {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    ∫ s in (0 : ℝ)..(paretoTc τ q),
      (annealedF0 (paretoWeightMeasure τ) q s - s / paretoGammac τ q) = 0 := by
  obtain ⟨htc_pos, htc_zero, _, _⟩ := paretoTc_spec hτ hq
  have hf0_int : IntervalIntegrable (annealedF0 (paretoWeightMeasure τ) q) volume 0
      (paretoTc τ q) :=
    ((continuousOn_paretoF0 (by linarith) hq).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
      htc_pos.le
  exact equal_area_at_critical (by linarith) htc_pos htc_zero (paretoGammac_def τ q)
    (paretoF0_pos (by linarith) hq htc_pos).ne' hf0_int
    (paretoK_eq_integral_F0 hτ hq htc_pos.le)

private lemma integrable_log_paretoWeightMeasure {τ q t : ℝ} (hτ : 2 < τ) (hq : 2 < q)
    (ht : 0 ≤ t) :
    Integrable (fun w ↦ Real.log (Real.exp (t * w) + q - 1)) (paretoWeightMeasure τ) := by
  have hint_id : Integrable (fun w : ℝ ↦ w) (paretoWeightMeasure τ) := by
    simpa using integrable_rpow_paretoWeightMeasure (by linarith) (p := 1) (by linarith)
  refine (hint_id.const_mul (t + Real.log q)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  have hae : ∀ᵐ w ∂(paretoWeightMeasure τ), (1 : ℝ) ≤ w := by
    rw [paretoWeightMeasure_def, ProbabilityTheory.paretoMeasure]
    unfold ProbabilityTheory.paretoPDF
    rw [ae_withDensity_iff
      (ProbabilityTheory.measurable_paretoPDFReal 1 (τ - 1)).ennreal_ofReal]
    filter_upwards with w hw
    by_contra hlt
    push Not at hlt
    simp [ProbabilityTheory.paretoPDFReal, not_le.mpr hlt] at hw
  filter_upwards [hae] with w hw
  have hw0 : 0 < w := by linarith
  have hexp : 0 < Real.exp (t * w) := Real.exp_pos (t * w)
  have hexp1 : 1 ≤ Real.exp (t * w) := Real.one_le_exp (mul_nonneg ht hw0.le)
  have hden1 : 1 ≤ Real.exp (t * w) + q - 1 := by linarith
  rw [Real.norm_of_nonneg (Real.log_nonneg hden1)]
  have h1 : Real.exp (t * w) + q - 1 ≤ Real.exp (t * w) * q := by nlinarith
  calc
    Real.log (Real.exp (t * w) + q - 1) ≤ Real.log (Real.exp (t * w) * q) :=
      Real.log_le_log (by linarith) h1
    _ = t * w + Real.log q := by
      rw [Real.log_mul hexp.ne' (by linarith), Real.log_exp]
    _ ≤ (t + Real.log q) * w := by
      have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
      nlinarith

/-- Existence and uniqueness of the positive critical pair $(t_c, \gamma_c)$ solving the
stationarity equation `\ref{e3}` and criticality equation `\ref{e4}` for Pareto weights. -/
theorem pareto_critical_pair_unique {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    annealedF0 (paretoWeightMeasure τ) q (paretoTc τ q) = paretoTc τ q / paretoGammac τ q ∧
      annealedPressure (paretoWeightMeasure τ) q (paretoTc τ q) (paretoGammac τ q) =
        annealedPressure (paretoWeightMeasure τ) q 0 (paretoGammac τ q) ∧
      ∀ t γ : ℝ, 0 < t → 0 < γ →
        annealedF0 (paretoWeightMeasure τ) q t = t / γ →
        annealedPressure (paretoWeightMeasure τ) q t γ =
          annealedPressure (paretoWeightMeasure τ) q 0 γ →
        t = paretoTc τ q ∧ γ = paretoGammac τ q := by
  have hprob : IsProbabilityMeasure (paretoWeightMeasure τ) :=
    isProbabilityMeasure_paretoWeightMeasure (by linarith)
  have hW_pos : 0 < ∫ w, w ∂(paretoWeightMeasure τ) := by
    rw [integral_id_paretoWeightMeasure (by linarith)]
    have : 0 < τ - 1 := by linarith
    have : 0 < τ - 2 := by linarith
    positivity
  obtain ⟨htc_pos, htc_zero, _, htc_uniq⟩ := paretoTc_spec hτ hq
  have hF0_pos : 0 < annealedF0 (paretoWeightMeasure τ) q (paretoTc τ q) :=
    paretoF0_pos (by linarith) hq htc_pos
  have hγ_pos : 0 < paretoGammac τ q := paretoGammac_pos hτ hq
  have hstat_tc : annealedF0 (paretoWeightMeasure τ) q (paretoTc τ q) =
      paretoTc τ q / paretoGammac τ q := by
    rw [paretoGammac_def]
    have h1 : paretoTc τ q ≠ 0 := htc_pos.ne'
    have h2 : annealedF0 (paretoWeightMeasure τ) q (paretoTc τ q) ≠ 0 := hF0_pos.ne'
    field_simp
  refine ⟨hstat_tc, ?_, ?_⟩
  · exact (criticality_iff_annealedK_eq_zero hW_pos (by linarith) hγ_pos.ne'
      (integrable_log_paretoWeightMeasure (by linarith) hq htc_pos.le) hstat_tc).mpr htc_zero
  · intro t γ ht hγ hstat hcrit
    have hKt : annealedK (paretoWeightMeasure τ) q t = 0 :=
      (criticality_iff_annealedK_eq_zero hW_pos (by linarith) hγ.ne'
        (integrable_log_paretoWeightMeasure (by linarith) hq ht.le) hstat).mp hcrit
    have ht_eq : t = paretoTc τ q := htc_uniq t ht hKt
    refine ⟨ht_eq, ?_⟩
    rw [ht_eq] at hstat
    rw [paretoGammac_def]
    have hF0_ne : annealedF0 (paretoWeightMeasure τ) q (paretoTc τ q) ≠ 0 := hF0_pos.ne'
    have hγ_ne : γ ≠ 0 := hγ.ne'
    exact (eq_div_iff hF0_ne).mpr (by
      have hmul := congr_arg (· * γ) hstat
      field_simp at hmul
      linarith)

/-! ### Monotone Newton Iteration Above $t_c$ (`\ref{e24}`, `\ref{e61}`) -/

/-- Strict monotone contraction of a Newton step for $\mathcal{K}$ starting at any $T > t_c$
(`\ref{e24}`, `\ref{e61}`):
$$t_c < T - \frac{\mathcal{K}(T)}{\mathcal{K}'(T)} < T.$$ -/
theorem paretoTc_lt_newton_step {τ q T : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) (hT : paretoTc τ q < T) :
    paretoTc τ q < T - annealedK (paretoWeightMeasure τ) q T /
        deriv (annealedK (paretoWeightMeasure τ) q) T ∧
      T - annealedK (paretoWeightMeasure τ) q T /
        deriv (annealedK (paretoWeightMeasure τ) q) T < T := by
  obtain ⟨htc_pos, htc_zero, ht1_lt_htc, _⟩ := paretoTc_spec hτ hq
  have ht2_lt_ht1 : paretoTcDoublePrime τ q < paretoTcPrime τ q :=
    paretoTcDoublePrime_lt_paretoTcPrime hτ hq
  have hT_pos : 0 < T := lt_trans htc_pos hT
  have hKT_pos : 0 < annealedK (paretoWeightMeasure τ) q T :=
    (paretoK_pos_iff hτ hq hT_pos).mpr hT
  have hK'T_pos : 0 < deriv (annealedK (paretoWeightMeasure τ) q) T :=
    (deriv_paretoK_pos_iff hτ hq hT_pos).mpr (lt_trans ht1_lt_htc hT)
  have hstep_pos : 0 < annealedK (paretoWeightMeasure τ) q T /
      deriv (annealedK (paretoWeightMeasure τ) q) T :=
    div_pos hKT_pos hK'T_pos
  refine ⟨?_, by linarith⟩
  have hK_cont : ContinuousOn (annealedK (paretoWeightMeasure τ) q) (Icc (paretoTc τ q) T) :=
    (continuousOn_paretoK hτ hq).mono fun s hs ↦ le_trans htc_pos.le hs.1
  have hK_deriv : ∀ x ∈ Ioo (paretoTc τ q) T,
      HasDerivAt (annealedK (paretoWeightMeasure τ) q)
        (deriv (annealedK (paretoWeightMeasure τ) q) x) x := by
    intro x hx
    have hd := hasDerivAt_paretoK hτ hq (lt_trans htc_pos hx.1)
    exact hd.congr_deriv hd.deriv.symm
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (annealedK (paretoWeightMeasure τ) q)
    (deriv (annealedK (paretoWeightMeasure τ) q)) hT hK_cont hK_deriv
  have hK'_cont : ContinuousOn (deriv (annealedK (paretoWeightMeasure τ) q))
      (Icc (paretoTc τ q) T) := by
    intro x hx
    exact (hasDerivAt_deriv_paretoK hτ hq
      (lt_of_lt_of_le htc_pos hx.1)).continuousAt.continuousWithinAt
  have hK'_mono : StrictMonoOn (deriv (annealedK (paretoWeightMeasure τ) q))
      (Icc (paretoTc τ q) T) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (paretoTc τ q) T) hK'_cont fun x hx ↦ ?_
    rw [interior_Icc] at hx
    exact (deriv_deriv_paretoK_pos_iff hτ hq (lt_trans htc_pos hx.1)).mpr
      (lt_trans (lt_trans ht2_lt_ht1 ht1_lt_htc) hx.1)
  have hK'ξ_lt : deriv (annealedK (paretoWeightMeasure τ) q) ξ <
      deriv (annealedK (paretoWeightMeasure τ) q) T :=
    hK'_mono ⟨hξ_mem.1.le, hξ_mem.2.le⟩ ⟨hT.le, le_rfl⟩ hξ_mem.2
  rw [htc_zero, sub_zero] at hξ_eq
  have hKT_eq : annealedK (paretoWeightMeasure τ) q T =
      deriv (annealedK (paretoWeightMeasure τ) q) ξ * (T - paretoTc τ q) := by
    have hdiff_ne : T - paretoTc τ q ≠ 0 := (sub_pos.mpr hT).ne'
    exact ((eq_div_iff hdiff_ne).mp hξ_eq).symm
  have hdiv_lt : annealedK (paretoWeightMeasure τ) q T /
      deriv (annealedK (paretoWeightMeasure τ) q) T < T - paretoTc τ q := by
    rw [div_lt_iff₀ hK'T_pos, hKT_eq, mul_comm (T - paretoTc τ q)]
    exact mul_lt_mul_of_pos_right hK'ξ_lt (sub_pos.mpr hT)
  linarith

end Papers.arxiv_2508_21409
