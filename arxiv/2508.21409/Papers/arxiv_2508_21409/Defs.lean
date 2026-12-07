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

public import Mathlib.Probability.Distributions.Pareto
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Definitions and General Identities for the Annealed Potts Model

Formalization of Section 1 and the core definitions of Sections 2, 3, and 7 of
A. J. E. M. Janssen, *Analysis of quantities determining the critical inverse temperature in
the annealed Potts model with Pareto vertex weights* (`arXiv:2508.21409v3`).

## Main declarations

* `annealedF0`: normalized expected magnetization response $\mathcal{F}_0(t)$ (`\ref{e1}`).
* `annealedPressure`: annealed pressure $p(t, \gamma)$ at external field $B = 0$ (`\ref{e2}`).
* `annealedK`: criticality potential $\mathcal{K}(t)$ (`\ref{e6}`).
* `criticalInverseTemp`: critical inverse temperature $\beta_c = \ln(1 + \gamma_c)$ (`\ref{e7}`).
* `paretoWeightMeasure`: Pareto vertex weight probability measure on $[1, \infty)$ (`\ref{e15}`).
* `paretoD`: master Pareto integral
  $D(t) = \int_1^\infty w^{-\tau+1}(e^{tw}+q-1)^{-1}\,dw$ (`\ref{e19}`).
* `paretoPhi`: inflection-point integral
  $\Phi(t) = \int_t^\infty x^{-\tau+3} a(x)\,dx$ (`\ref{e31}`).
* `paretoTc`, `paretoTcPrime`, `paretoTcDoublePrime`, `paretoGammac`, `paretoBetac`: unique
  positive zeros $t_c, t_c', t_c''$ of $\mathcal{K}, \mathcal{K}', \mathcal{K}''$ and associated
  critical quantities $\gamma_c, \beta_c$.

## Source correspondence

* `2026juliArxiv.tex` (`arXiv:2508.21409v3`), Section 1
  (`\ref{sec1}`, equations `\ref{e1}`–`\ref{e14}`), Section 2 (`\ref{sec2}`, equations
  `\ref{e15}`–`\ref{e19}`), and Section 7 (`\ref{e31}`, `\ref{e110}`–`\ref{e112}`).
-/

@[expose] public section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Real Set Filter

namespace Papers.arxiv_2508_21409

/-! ### Section 1: General Annealed Potts Model Setup (`\ref{e1}`–`\ref{e14}`) -/

/-- Normalized expected response function $\mathcal{F}_0(t)$ for a vertex-weight measure $\mu$
and number of Potts states $q$ (`\ref{e1}`). -/
noncomputable def annealedF0 (μ : Measure ℝ) (q t : ℝ) : ℝ :=
  ∫ w, (w / ∫ u, u ∂μ) * ((Real.exp (t * w) - 1) / (Real.exp (t * w) + q - 1)) ∂μ

/-- Annealed pressure $p(t, \gamma)$ at zero external field $B = 0$ (`\ref{e2}`). -/
noncomputable def annealedPressure (μ : Measure ℝ) (q t γ : ℝ) : ℝ :=
  ∫ w, Real.log (Real.exp (t * w) + q - 1) ∂μ -
    (∫ w, w ∂μ) * (γ / (2 * q)) * ((q - 1) * (t / γ) ^ 2 + 2 * (t / γ) - 1)

/-- Criticality function $\mathcal{K}(t)$ obtained by substituting the stationarity relation
$\mathcal{F}_0(t) = t / \gamma$ into the criticality equation $p(t, \gamma) = p(0, \gamma)$
(`\ref{e6}`). -/
noncomputable def annealedK (μ : Measure ℝ) (q t : ℝ) : ℝ :=
  (1 / ∫ w, w ∂μ) * ∫ w, Real.log ((Real.exp (t * w) + q - 1) / q) ∂μ -
    ((q - 1) / (2 * q)) * t * annealedF0 μ q t - t / q

/-- Critical inverse temperature $\beta_c = \ln(1 + \gamma_c)$ (`\ref{e7}`). -/
noncomputable def criticalInverseTemp (γ : ℝ) : ℝ :=
  Real.log (1 + γ)

/-- Unfolding lemma for `annealedF0`. -/
theorem annealedF0_def (μ : Measure ℝ) (q t : ℝ) :
    annealedF0 μ q t =
      ∫ w, (w / ∫ u, u ∂μ) * ((Real.exp (t * w) - 1) / (Real.exp (t * w) + q - 1)) ∂μ :=
  rfl

/-- Unfolding lemma for `annealedK`. -/
theorem annealedK_def (μ : Measure ℝ) (q t : ℝ) :
    annealedK μ q t =
      (1 / ∫ w, w ∂μ) * ∫ w, Real.log ((Real.exp (t * w) + q - 1) / q) ∂μ -
        ((q - 1) / (2 * q)) * t * annealedF0 μ q t - t / q :=
  rfl

@[simp]
theorem annealedF0_zero (μ : Measure ℝ) (q : ℝ) : annealedF0 μ q 0 = 0 := by
  simp [annealedF0]

@[simp]
theorem annealedPressure_zero (μ : Measure ℝ) (q γ : ℝ) [IsProbabilityMeasure μ] :
    annealedPressure μ q 0 γ = Real.log q + (∫ w, w ∂μ) * (γ / (2 * q)) := by
  simp only [annealedPressure, zero_mul, Real.exp_zero, zero_div, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_sub, mul_neg]
  have h1 : (1 : ℝ) + q - 1 = q := by ring
  rw [h1, integral_const]
  simp only [probReal_univ, one_smul]
  ring

@[simp]
theorem annealedK_zero (μ : Measure ℝ) (q : ℝ) : annealedK μ q 0 = 0 := by
  simp [annealedK]

/-- Equivalence between the criticality equation $p(t, \gamma) = p(0, \gamma)$ under the
stationarity condition $\mathcal{F}_0(t) = t / \gamma$ and the vanishing $\mathcal{K}(t) = 0$
(`\ref{e3}`–`\ref{e6}`). -/
theorem criticality_iff_annealedK_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {q t γ : ℝ} (hW : 0 < ∫ w, w ∂μ) (hq : 1 ≤ q) (hγ : γ ≠ 0)
    (hint : Integrable (fun w ↦ Real.log (Real.exp (t * w) + q - 1)) μ)
    (hstat : annealedF0 μ q t = t / γ) :
    annealedPressure μ q t γ = annealedPressure μ q 0 γ ↔ annealedK μ q t = 0 := by
  rw [annealedPressure_zero μ q γ]
  have hq_pos : 0 < q := by linarith
  have hlog : ∀ w : ℝ, Real.log ((Real.exp (t * w) + q - 1) / q) =
      Real.log (Real.exp (t * w) + q - 1) - Real.log q := by
    intro w
    have hexp_pos : 0 < Real.exp (t * w) := Real.exp_pos (t * w)
    have hexp : 0 < Real.exp (t * w) + q - 1 := by linarith
    exact Real.log_div hexp.ne' hq_pos.ne'
  have hint_sub : ∫ w, Real.log ((Real.exp (t * w) + q - 1) / q) ∂μ =
      (∫ w, Real.log (Real.exp (t * w) + q - 1) ∂μ) - Real.log q := by
    simp_rw [hlog]
    rw [integral_sub hint (integrable_const (Real.log q))]
    simp [probReal_univ]
  rw [annealedK, hint_sub, hstat, annealedPressure]
  have hW0 : (∫ w, w ∂μ) ≠ 0 := hW.ne'
  have hq0 : q ≠ 0 := hq_pos.ne'
  have halg : (∫ w, w ∂μ) * (γ / (2 * q)) * ((q - 1) * (t / γ) ^ 2 + 2 * (t / γ) - 1) +
      (∫ w, w ∂μ) * (γ / (2 * q)) =
      (∫ w, w ∂μ) * (((q - 1) / (2 * q)) * t * (t / γ) + t / q) := by
    field_simp
    ring
  constructor
  · intro h
    have h1 : (∫ w, Real.log (Real.exp (t * w) + q - 1) ∂μ) - Real.log q =
        (∫ w, w ∂μ) * (((q - 1) / (2 * q)) * t * (t / γ) + t / q) := by
      linarith
    rw [h1]
    field_simp
    ring
  · intro h
    have hmul : (∫ w, w ∂μ) * ((1 / ∫ w, w ∂μ) *
        ((∫ w, log (rexp (t * w) + q - 1) ∂μ) - log q) -
        (q - 1) / (2 * q) * t * (t / γ) - t / q) = 0 := by
      rw [h, mul_zero]
    have h2 : (∫ w, log (rexp (t * w) + q - 1) ∂μ) - log q =
        (∫ w, w ∂μ) * (((q - 1) / (2 * q)) * t * (t / γ) + t / q) := by
      have hmul' : ((∫ w, log (rexp (t * w) + q - 1) ∂μ) - log q) -
          (∫ w, w ∂μ) * (((q - 1) / (2 * q)) * t * (t / γ) + t / q) = 0 := by
        calc
          ((∫ w, log (rexp (t * w) + q - 1) ∂μ) - log q) -
              (∫ w, w ∂μ) * (((q - 1) / (2 * q)) * t * (t / γ) + t / q)
            = (∫ w, w ∂μ) * ((1 / ∫ w, w ∂μ) *
                ((∫ w, log (rexp (t * w) + q - 1) ∂μ) - log q) -
                (q - 1) / (2 * q) * t * (t / γ) - t / q) := by
              field_simp
              ring
          _ = 0 := hmul
      linarith
    linarith

/-- Differentiability and derivative identity (`\ref{e8}`):
$\mathcal{K}'(t) = \frac{q-1}{2q} [\mathcal{F}_0(t) - t \mathcal{F}_0'(t)]$, derived whenever
the log-partition expectation differentiates under the integral sign and $\mathcal{F}_0$ has
derivative $f_0'$ at $t$. -/
theorem hasDerivAt_annealedK_of_hasDerivAt {μ : Measure ℝ} {q t l0 f0' : ℝ}
    (hW : (∫ w, w ∂μ) ≠ 0) (hq : q ≠ 0)
    (hlog : HasDerivAt (fun s ↦ ∫ w, Real.log ((Real.exp (s * w) + q - 1) / q) ∂μ) l0 t)
    (hl0 : l0 = (∫ w, w ∂μ) * (1 / q + ((q - 1) / q) * annealedF0 μ q t))
    (hf0 : HasDerivAt (annealedF0 μ q) f0' t) :
    HasDerivAt (annealedK μ q) (((q - 1) / (2 * q)) * (annealedF0 μ q t - t * f0')) t := by
  have h1 : HasDerivAt (fun s ↦ (1 / ∫ w, w ∂μ) *
      ∫ w, Real.log ((Real.exp (s * w) + q - 1) / q) ∂μ) ((1 / ∫ w, w ∂μ) * l0) t :=
    hlog.const_mul (1 / ∫ w, w ∂μ)
  have h2 : HasDerivAt (fun s ↦ ((q - 1) / (2 * q)) * s * annealedF0 μ q s)
      (((q - 1) / (2 * q)) * 1 * annealedF0 μ q t + ((q - 1) / (2 * q)) * t * f0') t :=
    ((hasDerivAt_id t).const_mul ((q - 1) / (2 * q))).mul hf0
  have h3 : HasDerivAt (fun s ↦ s / q) (1 / q) t := (hasDerivAt_id t).div_const q
  have htot : HasDerivAt (annealedK μ q)
      ((1 / ∫ w, w ∂μ) * l0 - (((q - 1) / (2 * q)) * 1 * annealedF0 μ q t +
        ((q - 1) / (2 * q)) * t * f0') - 1 / q) t :=
    (h1.sub h2).sub h3
  convert htot using 1
  rw [hl0]
  field_simp
  ring

/-- Second derivative identity (`\ref{e9}`):
$\mathcal{K}''(t) = -\frac{q-1}{2q} t \mathcal{F}_0''(t)$ obtained by differentiating
`\ref{e8}`. -/
theorem hasDerivAt_deriv_annealedK_of_hasDerivAt {μ : Measure ℝ} {q t f0' f0'' : ℝ}
    (hK' : ∀ᶠ s in 𝓝 t, deriv (annealedK μ q) s =
      ((q - 1) / (2 * q)) * (annealedF0 μ q s - s * deriv (annealedF0 μ q) s))
    (hf0 : HasDerivAt (annealedF0 μ q) f0' t)
    (hf0' : HasDerivAt (deriv (annealedF0 μ q)) f0'' t) :
    HasDerivAt (deriv (annealedK μ q)) (-((q - 1) / (2 * q)) * t * f0'') t := by
  have hd : HasDerivAt (fun s ↦ ((q - 1) / (2 * q)) *
      (annealedF0 μ q s - s * deriv (annealedF0 μ q) s))
      (((q - 1) / (2 * q)) * (f0' - (1 * deriv (annealedF0 μ q) t + t * f0''))) t :=
    (hf0.sub ((hasDerivAt_id t).mul hf0')).const_mul ((q - 1) / (2 * q))
  have hd' := hd.congr_of_eventuallyEq hK'
  convert hd' using 1
  rw [hf0.deriv]
  ring

/-- Integration-by-parts representation (`\ref{e11+1}`):
$\mathcal{K}(t) = \frac{q-1}{q}\left(\int_0^t \mathcal{F}_0(s)\,ds -
\frac{1}{2} t \mathcal{F}_0(t)\right)$ for $t \ge 0$. -/
theorem annealedK_eq_integral_F0 {μ : Measure ℝ} {q t : ℝ} (ht : 0 ≤ t)
    (hf0_cont : Continuous (annealedF0 μ q))
    (hf0_diff : ∀ s ∈ Icc 0 t, HasDerivAt (annealedF0 μ q) (deriv (annealedF0 μ q) s) s)
    (hK_diff : ∀ s ∈ Icc 0 t, HasDerivAt (annealedK μ q)
      (((q - 1) / (2 * q)) * (annealedF0 μ q s - s * deriv (annealedF0 μ q) s)) s) :
    annealedK μ q t = ((q - 1) / q) * ((∫ s in (0 : ℝ)..t, annealedF0 μ q s) -
      (1 / 2) * t * annealedF0 μ q t) := by
  let G : ℝ → ℝ := fun x ↦ ((q - 1) / q) * ((∫ s in (0 : ℝ)..x, annealedF0 μ q s) -
    (1 / 2) * x * annealedF0 μ q x)
  have hG0 : G 0 = 0 := by simp [G]
  have hG_diff : ∀ x ∈ uIcc (0 : ℝ) t, HasDerivAt (annealedK μ q - G) 0 x := by
    intro x hx
    rw [uIcc_of_le ht] at hx
    have h_int : HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..y, annealedF0 μ q s)
        (annealedF0 μ q x) x :=
      intervalIntegral.integral_hasDerivAt_right (hf0_cont.intervalIntegrable 0 x)
        (hf0_cont.aestronglyMeasurable.stronglyMeasurableAtFilter)
        hf0_cont.continuousAt
    have h_prod : HasDerivAt (fun y ↦ (1 / 2) * y * annealedF0 μ q y)
        ((1 / 2) * 1 * annealedF0 μ q x + (1 / 2) * x * deriv (annealedF0 μ q) x) x :=
      ((hasDerivAt_id x).const_mul (1 / 2)).mul (hf0_diff x hx)
    have hGx : HasDerivAt G (((q - 1) / (2 * q)) *
        (annealedF0 μ q x - x * deriv (annealedF0 μ q) x)) x := by
      convert (h_int.sub h_prod).const_mul ((q - 1) / q) using 1
      ring
    simpa [Pi.sub_apply] using (hK_diff x hx).sub hGx
  have hint0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_diff
    (intervalIntegrable_const (c := (0 : ℝ)))
  rw [intervalIntegral.integral_zero] at hint0
  simp only [Pi.sub_apply, annealedK_zero, hG0, sub_self, sub_zero] at hint0
  exact sub_eq_zero.mp hint0.symm

/-- Equal-area condition (`\ref{e11+2}`) at a critical root $t_c > 0$ where $\mathcal{K}(t_c) = 0$
and $\gamma_c = t_c / \mathcal{F}_0(t_c)$. -/
theorem equal_area_at_critical {μ : Measure ℝ} {q t_c γ_c : ℝ}
    (hq : 1 < q) (htc : 0 < t_c) (hKc : annealedK μ q t_c = 0)
    (hγc : γ_c = t_c / annealedF0 μ q t_c) (hF0 : annealedF0 μ q t_c ≠ 0)
    (hf0_int : IntervalIntegrable (annealedF0 μ q) volume 0 t_c)
    (hK_int : annealedK μ q t_c = ((q - 1) / q) * ((∫ s in (0 : ℝ)..t_c, annealedF0 μ q s) -
      (1 / 2) * t_c * annealedF0 μ q t_c)) :
    ∫ s in (0 : ℝ)..t_c, (annealedF0 μ q s - s / γ_c) = 0 := by
  have hq1 : (q - 1) / q ≠ 0 := by
    have : q - 1 ≠ 0 := by linarith
    have : q ≠ 0 := by linarith
    positivity
  rw [hKc] at hK_int
  have harea : ∫ s in (0 : ℝ)..t_c, annealedF0 μ q s = (1 / 2) * t_c * annealedF0 μ q t_c := by
    rcases mul_eq_zero.mp hK_int.symm with h | h
    · exact absurd h hq1
    · linarith
  have hline : ∫ s in (0 : ℝ)..t_c, (s / γ_c) = (1 / 2) * t_c * annealedF0 μ q t_c := by
    have hlin : (∫ s in (0 : ℝ)..t_c, (s / γ_c)) = (∫ s in (0 : ℝ)..t_c, s) / γ_c :=
      intervalIntegral.integral_div γ_c _
    rw [hlin, integral_id, zero_pow two_ne_zero, sub_zero, hγc]
    field_simp
  rw [intervalIntegral.integral_sub hf0_int
    (Continuous.intervalIntegrable (continuous_id'.div_const γ_c) 0 t_c), harea, hline, sub_self]

/-! ### Section 2 & 3: Pareto Vertex Weights and Master Integral Definitions
(`\ref{e15}`–`\ref{e36}`) -/

/-- Pareto vertex weight probability measure on $[1, \infty)$ with tail exponent $\tau > 1$,
having density $(\tau - 1) w^{-\tau} \mathbf{1}_{[1,\infty)}(w)$ (`\ref{e15}`). -/
noncomputable def paretoWeightMeasure (τ : ℝ) : Measure ℝ :=
  ProbabilityTheory.paretoMeasure 1 (τ - 1)

/-- For $\tau > 1$, `paretoWeightMeasure τ` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_paretoWeightMeasure {τ : ℝ} (hτ : 1 < τ) :
    IsProbabilityMeasure (paretoWeightMeasure τ) :=
  ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one (sub_pos.mpr hτ)

/-- Master Pareto integral (`\ref{e19}`):
$$D(t) = \int_1^\infty \frac{w^{-\tau + 1}}{e^{tw} + q - 1}\,dw.$$ -/
noncomputable def paretoD (τ q t : ℝ) : ℝ :=
  ∫ w in Ioi (1 : ℝ), w ^ (-τ + 1) / (Real.exp (t * w) + q - 1)

/-- Integrand of the inflection-point integral $\Phi(t)$ (`\ref{e31}`, `\ref{e111}`):
$$a(x) = \frac{(q - 1) e^x - e^{2x}}{(e^x + q - 1)^3}.$$ -/
noncomputable def phiIntegrand (q x : ℝ) : ℝ :=
  ((q - 1) * Real.exp x - Real.exp (2 * x)) / (Real.exp x + q - 1) ^ 3

/-- Inflection-point integral $\Phi(t)$ (`\ref{e31}`, `\ref{e110}`):
$$\Phi(t) = \int_t^\infty x^{-\tau + 3} a(x)\,dx.$$ -/
noncomputable def paretoPhi (τ q t : ℝ) : ℝ :=
  ∫ x in Ioi t, x ^ (-τ + 3) * phiIntegrand q x

/-- Unique positive zero $t_c$ of $\mathcal{K}$ for the Pareto weight distribution with
parameters $\tau \ge 4$ and $q > 2$ (`\ref{e12}`). -/
noncomputable def paretoTc (τ q : ℝ) : ℝ :=
  Classical.epsilon (fun t ↦ 0 < t ∧ annealedK (paretoWeightMeasure τ) q t = 0)

/-- Unique positive zero $t_c'$ of $\mathcal{K}'$ for the Pareto weight distribution with
parameters $\tau \ge 4$ and $q > 2$ (`\ref{e13}`). -/
noncomputable def paretoTcPrime (τ q : ℝ) : ℝ :=
  Classical.epsilon (fun t ↦ 0 < t ∧ deriv (annealedK (paretoWeightMeasure τ) q) t = 0)

/-- Unique positive zero $t_c'' = t_\ast$ of $\mathcal{K}''$ (and of $\Phi$) for the Pareto
weight distribution with parameters $\tau \ge 4$ and $q > 2$ (`\ref{e14}`, `\ref{e31}`). -/
noncomputable def paretoTcDoublePrime (τ q : ℝ) : ℝ :=
  Classical.epsilon (fun t ↦ 0 < t ∧ paretoPhi τ q t = 0)

/-- Critical parameter $\gamma_c = t_c / \mathcal{F}_0(t_c) = e^{\beta_c} - 1$ for the Pareto
weight distribution (`\ref{e3}`, `\ref{e86}`). -/
noncomputable def paretoGammac (τ q : ℝ) : ℝ :=
  paretoTc τ q / annealedF0 (paretoWeightMeasure τ) q (paretoTc τ q)

/-- Critical inverse temperature $\beta_c = \ln(1 + \gamma_c)$ for the Pareto weight distribution
(`\ref{e7}`). -/
noncomputable def paretoBetac (τ q : ℝ) : ℝ :=
  criticalInverseTemp (paretoGammac τ q)

/-- Unfolding lemma for `paretoWeightMeasure`. -/
theorem paretoWeightMeasure_def (τ : ℝ) :
    paretoWeightMeasure τ = ProbabilityTheory.paretoMeasure 1 (τ - 1) :=
  rfl

/-- Unfolding lemma for `paretoD`. -/
theorem paretoD_def (τ q t : ℝ) :
    paretoD τ q t = ∫ w in Ioi (1 : ℝ), w ^ (-τ + 1) / (Real.exp (t * w) + q - 1) :=
  rfl

/-- Unfolding lemma for `phiIntegrand`. -/
theorem phiIntegrand_def (q x : ℝ) :
    phiIntegrand q x = ((q - 1) * Real.exp x - Real.exp (2 * x)) / (Real.exp x + q - 1) ^ 3 :=
  rfl

/-- Unfolding lemma for `paretoPhi`. -/
theorem paretoPhi_def (τ q t : ℝ) :
    paretoPhi τ q t = ∫ x in Ioi t, x ^ (-τ + 3) * phiIntegrand q x :=
  rfl

/-- Unfolding lemma for `paretoGammac`. -/
theorem paretoGammac_def (τ q : ℝ) :
    paretoGammac τ q = paretoTc τ q / annealedF0 (paretoWeightMeasure τ) q (paretoTc τ q) :=
  rfl

/-- Integrating an integrable function against `paretoWeightMeasure τ` reduces to the Lebesgue
integral on `(1, ∞)` against $(\tau - 1) w^{-\tau}$. -/
theorem pareto_weight_integral_eq {τ : ℝ} (hτ : 1 < τ) {g : ℝ → ℝ}
    (hg : Integrable g (paretoWeightMeasure τ)) :
    ∫ w, g w ∂(paretoWeightMeasure τ) =
      ∫ w in Ioi (1 : ℝ), ((τ - 1) * w ^ (-τ)) * g w := by
  have hmeas : Measurable (ProbabilityTheory.paretoPDF 1 (τ - 1)) :=
    (ProbabilityTheory.measurable_paretoPDFReal 1 (τ - 1)).ennreal_ofReal
  have hint_vol : Integrable
      (fun w ↦ (ProbabilityTheory.paretoPDF 1 (τ - 1) w).toReal • g w) volume := by
    have h1 := (integrable_withDensity_iff hmeas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hg
    simpa [smul_eq_mul, mul_comm] using h1
  have hcompl : ∫ w in (Ioi (1 : ℝ))ᶜ,
      (ProbabilityTheory.paretoPDF 1 (τ - 1) w).toReal • g w = 0 := by
    refine integral_eq_zero_of_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi.compl]
    have hae : ∀ᵐ w ∂volume, w ≠ (1 : ℝ) := by
      rw [ae_iff]
      simp [measure_singleton]
    filter_upwards [hae] with w hw1 hmem
    have hlt : w < 1 := lt_of_le_of_ne (not_lt.mp hmem) hw1
    simp [ProbabilityTheory.paretoPDF_of_lt hlt]
  rw [paretoWeightMeasure, ProbabilityTheory.paretoMeasure,
    integral_withDensity_eq_integral_toReal_smul hmeas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_add_compl measurableSet_Ioi hint_vol, hcompl, add_zero]
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
  have h1w : (1 : ℝ) ≤ w := le_of_lt hw
  have hnonneg : 0 ≤ (τ - 1) * (1 : ℝ) ^ (τ - 1) * w ^ (-((τ - 1) + 1)) := by
    have : 0 < w := by linarith
    positivity [sub_pos.mpr hτ]
  rw [ProbabilityTheory.paretoPDF_of_le h1w, ENNReal.toReal_ofReal hnonneg, smul_eq_mul]
  congr 1
  have hpow : -((τ - 1) + 1) = -τ := by ring
  rw [one_rpow, mul_one, hpow]

end Papers.arxiv_2508_21409
